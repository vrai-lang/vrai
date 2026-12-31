"""PID 1 for the fixed, trusted Linux controls. Never accepts a command or foreign proof."""
import ctypes
import errno
import os
from pathlib import Path
import resource
import signal
import socket
import stat
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from contract import (Incomplete, Rejected, MODULE, OBJECT, THEOREM, TOOL, authenticate,
                      collect, decode, digest, encode, exact_file, file_hash, frame, require)

CG = Path("/sys/fs/cgroup")
GATE = Path("/gate")
LIBC = ctypes.CDLL(None, use_errno=True)


class PathBeneath(ctypes.Structure):
    _pack_ = 1
    _fields_ = [("allowed_access", ctypes.c_uint64), ("parent_fd", ctypes.c_int32)]


def restricted_devices():
    """Landlock v3 on amd64. Deny opening devices beyond three explicit leaves."""
    execute, write, read, listing = 1, 2, 4, 8
    rights = (1 << 15) - 1  # through TRUNCATE
    roots = {"/tmp": rights & ~(execute | 64 | 2048)}
    for root in ("/usr", TOOL, "/etc", "/proc", "/sys/fs/cgroup", "/gate", "/input"):
        roots[root] = execute | read | listing
    for device in ("null", "zero", "urandom"):
        roots["/dev/" + device] = read | write
    roots["/dev/null"] |= 1 << 14  # TRUNCATE
    apply_landlock(rights, roots)


def apply_landlock(rights, roots):
    mask = ctypes.c_uint64(rights)
    rules = LIBC.syscall(444, ctypes.byref(mask), ctypes.sizeof(mask), 0)
    require(rules >= 0, "Landlock unavailable")
    try:
        for root, allowed in roots.items():
            fd = os.open(root, os.O_PATH | os.O_CLOEXEC)
            try:
                rule = PathBeneath(allowed, fd)
                require(LIBC.syscall(445, rules, 1, ctypes.byref(rule), 0) == 0, "Landlock rule")
            finally:
                os.close(fd)
        require(LIBC.syscall(446, rules, 0) == 0, "Landlock restrict")
    finally:
        os.close(rules)


def denied(operation, number, label):
    try:
        operation()
    except OSError as exc:
        require(exc.errno == number, label + " unexpected errno")
        return errno.errorcode[number]
    raise Rejected(label + " allowed")


def readonly_probe(directory):
    """Require the mount's refusal before Landlock. Existing file modes can mask it."""
    marker = Path(directory) / ".write-probe"

    try:
        fd = os.open(marker, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
    except OSError as exc:
        require(exc.errno == errno.EROFS, "write unexpected errno")
        return errno.errorcode[exc.errno]
    os.close(fd)
    marker.unlink()
    raise Rejected("write allowed")


def read_limits():
    def field(name):
        return (CG / name).read_text().strip()
    quota, period = map(int, field("cpu.max").split())
    require(quota == 2 * period and period > 0, "CPU quota")
    require(field("memory.swap.max") == "0", "swap enabled")
    return int(field("pids.max")), int(field("memory.max"))


def events(key, item):
    return int(dict(line.split() for line in (CG / key).read_text().splitlines())[item])


def check_namespace_state():
    # A seccomp refusal alone says nothing about interfaces or existing IPC objects.
    devices = Path("/proc/net/dev").read_text().splitlines()
    require([line.partition(":")[0].strip() for line in devices[2:]] == ["lo"],
            "network interfaces")
    for table, column in (("shm", "shmid"), ("msg", "msqid"), ("sem", "semid")):
        rows = (Path("/proc/sysvipc") / table).read_text().splitlines()
        require(len(rows) == 1 and rows[0].split()[:2] == ["key", column], "IPC objects")


def boundary(cfg):
    if os.getsid(0) != os.getpid():
        os.setsid()
    require(os.getpid() == 1 and os.geteuid() != 0 and os.getsid(0) == 1, "process identity")
    require(os.readlink("/proc/self") == "1" and
            os.path.samefile("/proc/self/exe", "/usr/bin/python3"), "proc executable")
    require([x for x in os.listdir("/proc") if x.isdigit()] == ["1"], "outer processes")
    status = dict(x.split(":", 1) for x in Path("/proc/self/status").read_text().splitlines())
    require(all(int(status[k], 16) == 0 for k in ("CapEff", "CapPrm", "CapBnd")) and
            int(status["NoNewPrivs"]) == 1 and int(status["Seccomp"]) == 2, "sandbox flags")
    require(os.getegid() != 0 and not os.getgroups(), "supplementary groups")
    for key, limit in ((resource.RLIMIT_NOFILE, 1024), (resource.RLIMIT_FSIZE, 16 << 20),
                       (resource.RLIMIT_CORE, 0)):
        require(resource.getrlimit(key) == (limit, limit), "resource limits")
    check_namespace_state()
    require(read_limits() == (cfg["tasks"], cfg["memory"]), "cgroup limits")
    fs = os.statvfs("/tmp")
    require(fs.f_frsize * fs.f_blocks == cfg["scratch"], "scratch quota")
    flags = os.ST_NOEXEC | os.ST_NODEV | os.ST_NOSUID
    require(fs.f_flag & flags == flags, "scratch mount flags")
    write = readonly_probe("/input")
    readonly_probe("/gate")
    for root in ("/", "/gate", "/input"):
        require(os.statvfs(root).f_flag & os.ST_RDONLY, "writable mount")
    require(os.path.samestat(os.stat("/dev/null"), os.fstat(0)), "stdin")
    require(not any(key.startswith(("LD_", "LEAN", "ELAN", "PYTHON", "GITHUB_"))
                    for key in os.environ), "inherited environment")
    # listdir itself holds one transient directory descriptor.
    for fd in map(int, os.listdir("/proc/self/fd")):
        if fd > 2:
            denied(lambda: os.fstat(fd), errno.EBADF, "inherited descriptor")
    denied(lambda: os.lstat("/etc/ld.so.preload"), errno.ENOENT, "loader preload")
    denied(lambda: os.lstat("/var/run/docker.sock"), errno.ENOENT, "Docker socket")
    # Establish availability before attributing the refusal to Landlock.
    os.close(os.open("/dev/full", os.O_RDONLY))
    restricted_devices()
    os.close(os.open("/dev/null", os.O_WRONLY | os.O_TRUNC))
    denied(lambda: os.open("/dev/full", os.O_RDONLY), errno.EACCES, "extra device")
    namespaces = ("user", "mnt", "pid", "net", "ipc", "uts")
    return write, {k: os.readlink("/proc/self/ns/" + k) for k in namespaces}


def verify_mounts(cfg):
    require(set(os.listdir("/input")) == set(cfg["inputs"]), "input entries")
    require(set(os.listdir(GATE)) == set(cfg["helpers"]) | {"request"}, "helper entries")
    for path, expected in cfg["inputs"].items():
        authenticate((Path("/input") / path).read_bytes(), expected)
    for path, expected in cfg["helpers"].items():
        authenticate((GATE / path).read_bytes(), expected)
    verify_runtime(cfg["runtime"])


def verify_runtime(runtime):
    children = {}
    for name in runtime:
        parent, _, leaf = name.rpartition("/")
        children.setdefault(parent, set()).add(leaf)
    for name, row in runtime.items():
        path = Path("/") / name
        info = path.lstat()
        require(stat.S_IMODE(info.st_mode) == row["mode"], "mounted mode")
        require((info.st_uid, info.st_gid) == (row["uid"], row["gid"]), "mounted ownership")
        if row["kind"] == "symlink":
            require(stat.S_ISLNK(info.st_mode) and os.readlink(path) == row["target"], "mounted link")
        elif row["kind"] == "dir":
            require(stat.S_ISDIR(info.st_mode), "mounted directory")
            require(set(os.listdir(path)) == children.get(name, set()), "mounted entries")
        else:
            require(stat.S_ISREG(info.st_mode), "mounted type")
            with path.open("rb") as f:
                require(file_hash(f) == row["sha256"], "mounted bytes")
            if row["kind"] == "hardlink":
                require(path.samefile(Path("/") / row["target"]), "mounted hardlink")


def environment(checking):
    search = TOOL + "/lib/lean" + (":/input" if checking else "")
    return {"PATH": TOOL + "/bin", "HOME": "/tmp/home", "TMPDIR": "/tmp",
            "LEAN_PATH": search, "LEAN_NUM_THREADS": "2", "LANG": "C.UTF-8"}


def run_tool(args, checking):
    with open("/tmp/tool.out", "wb") as out, open("/tmp/tool.err", "wb") as err:
        rc = subprocess.run(args, cwd="/tmp", env=environment(checking), close_fds=True,
                            stdin=subprocess.DEVNULL, stdout=out, stderr=err).returncode
    require(rc == 0, "tool did not complete")
    require([x for x in os.listdir("/proc") if x.isdigit()] == ["1"], "tool descendants")
    require(events("memory.events", "oom") == 0 and events("pids.events", "max") == 0,
            "tool resource failure")


def build():
    Path("/tmp/builder-only").touch()
    out = Path("/tmp/output")
    out.mkdir()
    run_tool([TOOL + "/bin/lean", "-j1", "-R", "/input", "-o", str(out / OBJECT),
              "/input/" + MODULE + ".lean"], False)
    return {"object": frame(collect(out))}


def replay():
    obj = Path("/input") / OBJECT
    original = digest(obj.read_bytes())
    run_tool([TOOL + "/bin/leanchecker", "--fresh", MODULE], True)
    authenticate(obj.read_bytes(), original)
    check = Path("/tmp/check")
    check.mkdir()
    source = check / "SpecFreeze.lean"
    source.write_bytes((GATE / source.name).read_bytes())
    (check / "targets").write_text(MODULE + "\n" + THEOREM + "\n")
    run_tool([TOOL + "/bin/lean", "-j1", "-s", "32768", "-R", str(check), str(source)], True)
    authenticate(obj.read_bytes(), original)
    audit = exact_file(check, "audit")
    verify_audit(audit)
    return {"object_sha256": original, "audit": "ok", "records": frame(exact_file(check, "records"))}


def verify_audit(audit):
    if audit != b"ok":
        if audit == b"sorryAx" or audit.startswith((b"unapproved axiom:", b"cannot replay ",
                                                    b"untrusted axiom:", b"conflicting trusted declaration:")):
            raise Rejected("dependency audit")
        raise Incomplete("audit did not complete")


def controls(cfg, write):
    seen = {"write": write}
    for key, path in (("external", cfg["sentinel"]), ("scratch", "/tmp/builder-only"),
                      ("source", "/input/" + MODULE + ".lean"), ("host-proc", cfg["host_proc"])):
        seen[key] = denied(lambda: os.stat(path), errno.ENOENT, key)
    # Offer hostile ambient values and a real inheritable FD to the same launcher as Lean.
    read_fd, write_fd = os.pipe()
    os.set_inheritable(read_fd, True)
    poison = {"LD_PRELOAD": "/outside/fixture.so", "LD_LIBRARY_PATH": "/outside",
              "LEAN_PATH": "/outside", "LEAN_SRC_PATH": "/outside", "ELAN_HOME": "/outside"}
    # Independent expectation, including the exact order and absence of extra paths.
    expected = {"PATH": TOOL + "/bin", "HOME": "/tmp/home", "TMPDIR": "/tmp",
                "LEAN_PATH": TOOL + "/lib/lean:/input", "LEAN_NUM_THREADS": "2", "LANG": "C.UTF-8"}
    probe = f"""
import errno, os, sys
try:
    os.fstat({read_fd})
except OSError as exc:
    if exc.errno != errno.EBADF:
        sys.exit(3)
else:
    sys.exit(4)
if dict(os.environ) != {expected!r}:
    sys.exit(5)
print('EBADF clean-loader exact-lean-path')
"""
    os.environ.update(poison)
    try:
        run_tool(["/usr/bin/python3", "-ISB", "-c", probe], True)
        require(Path("/tmp/tool.out").read_bytes() == b"EBADF clean-loader exact-lean-path\n",
                "child environment")
    finally:
        os.close(read_fd)
        os.close(write_fd)
        for key in poison:
            os.environ.pop(key, None)
    seen.update(fd="EBADF", loader="absent", lean_path="fixed")
    for kind, domain, style in (("network", socket.AF_INET, socket.SOCK_STREAM),
                                ("ipv6", socket.AF_INET6, socket.SOCK_STREAM),
                                ("netlink", socket.AF_NETLINK, socket.SOCK_RAW),
                                ("abstract-unix", socket.AF_UNIX, socket.SOCK_STREAM)):
        seen[kind] = denied(lambda: socket.socket(domain, style), errno.EPERM, kind)
    ctypes.set_errno(0)
    result = LIBC.shmget(0, 4096, 0o1600)
    if result >= 0:
        LIBC.shmctl(result, 0, None)
        raise Rejected("IPC allowed")
    require(ctypes.get_errno() == errno.EPERM, "IPC unexpected errno")
    seen["ipc"] = "EPERM"
    return seen


def stress(case):
    if case == "timeout":
        worker = subprocess.Popen(["/usr/bin/python3", "-ISB", "-c",
                                   "import time; print('ready', flush=True); time.sleep(60)"],
                                  start_new_session=True, stdin=subprocess.DEVNULL,
                                  stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        require(worker.stdout.readline() == b"ready\n" and worker.poll() is None and
                os.getsid(worker.pid) == worker.pid, "child session")
        print("child ready", flush=True)
        time.sleep(90)
    if case == "tasks":
        before = events("pids.events", "max")
        children = []
        try:
            for _ in range(8):
                try:
                    children.append(subprocess.Popen(["/usr/bin/sleep", "20"]))
                except OSError as exc:
                    require(exc.errno == errno.EAGAIN and len(children) + 1 == read_limits()[0]
                            and all(child.poll() is None for child in children)
                            and events("pids.events", "max") > before,
                            "unexpected fork failure")
                    raise Incomplete("task limit") from exc
        finally:
            for child in children:
                child.kill()
                child.wait()
    if case == "memory":
        before = events("memory.events", "oom_kill")
        rc = subprocess.run(["/usr/bin/python3", "-ISB", "-c",
                             "a=[bytearray(1048576) for _ in range(576)]"]).returncode
        if rc == -signal.SIGKILL and events("memory.events", "oom_kill") > before:
            raise Incomplete("memory limit")
    if case == "scratch":
        with open("/tmp/fill", "xb", buffering=0) as f:
            fs = os.fstatvfs(f.fileno())
            require(fs.f_bavail == fs.f_blocks > 0, "scratch already used")
            block = bytes(fs.f_frsize)
            for _ in range(fs.f_blocks):
                require(f.write(block) == len(block), "short write")
            try:
                f.write(block)
            except OSError as exc:
                require(exc.errno == errno.ENOSPC and os.fstatvfs(f.fileno()).f_bavail == 0,
                        "unexpected scratch failure")
                raise Incomplete("scratch limit") from exc
    raise Rejected("limit not demonstrated")


def main():
    require(sys.platform == "linux" and os.uname().machine == "x86_64", "platform")
    require(os.read(0, 1) == b"G", "missing supervisor")
    with open("/dev/null", "rb") as null:
        os.dup2(null.fileno(), 0)
    os.closerange(3, 65536)
    os.umask(0o077)
    raw = (GATE / "request").read_bytes()
    authenticate(raw, sys.argv[1])
    cfg = decode(raw)
    write, ids = boundary(cfg)
    verify_mounts(cfg)
    Path("/tmp/home").mkdir()
    phase = cfg["phase"]
    if phase == "build":
        payload = build()
    elif phase == "check":
        payload = {"controls": controls(cfg, write), **replay()}
    else:
        stress(phase)
    print(encode({"request": digest(raw), "namespaces": ids, **payload}).decode())


if __name__ == "__main__":
    try:
        main()
    except (Incomplete, Rejected) as exc:
        print(encode({"reason": str(exc)}).decode())
        sys.exit(2 if isinstance(exc, Incomplete) else 1)
    except Exception:
        print('{"reason":"guest setup"}')
        sys.exit(2)
