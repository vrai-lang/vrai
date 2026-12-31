"""Experimental Docker supervisor for built-in isolation controls only."""
from dataclasses import dataclass
import os
from pathlib import Path
import secrets
import selectors
import subprocess
import tempfile
import time

from contract import (Incomplete, Rejected, MAX_BYTES, MODULE, OBJECT, THEOREM, TOOL,
                      authenticate, collect, decode, digest, encode, require, unframe)
from runtime import EXTRACTOR, HERE, IMAGE, PIN, checked, files, match_image

SOURCE = b"theorem AuditFixture.closed : True := True.intro\n"
REFUSALS = {"timeout": "phase deadline", "memory": "memory limit",
            "tasks": "task limit", "scratch": "scratch limit"}
DENIALS = {"external": "ENOENT", "scratch": "ENOENT", "source": "ENOENT",
           "host-proc": "ENOENT", "write": "EROFS", "network": "EPERM",
           "ipv6": "EPERM", "netlink": "EPERM", "abstract-unix": "EPERM", "ipc": "EPERM", "fd": "EBADF",
           "loader": "absent", "lean_path": "fixed"}
# Only these fixed guest errors may be surfaced. Never include a control success marker.
GUEST_ERRORS = frozenset({
    "guest setup", "process identity", "proc executable", "outer processes", "sandbox flags",
    "supplementary groups", "resource limits", "CPU quota", "swap enabled", "cgroup limits",
    "scratch quota", "scratch mount flags", "scratch already used", "writable mount",
    "write unexpected errno", "Landlock unavailable", "Landlock rule", "Landlock restrict",
    "input entries", "helper entries", "mounted mode", "mounted ownership", "mounted entries",
    "mounted bytes", "mounted type", "child environment", "tool did not complete",
    "tool descendants", "tool resource failure", "audit did not complete", "child session",
    "unexpected fork failure", "unexpected scratch failure", "file size", "mounted link",
    "mounted directory", "mounted hardlink", "stdin", "inherited environment",
    "network interfaces", "IPC objects", "IPC unexpected errno", "platform", "missing supervisor",
    "short write", "file changed", "missing object", "pin mismatch",
    *(label + " unexpected errno" for label in
      ("loader preload", "Docker socket", "extra device", "inherited descriptor",
       "external", "scratch", "source", "host-proc", "network", "ipv6", "netlink", "abstract-unix")),
})
NAMESPACES = ("mnt", "pid", "net", "ipc", "uts")


@dataclass(frozen=True)
class Result:
    code: int
    reason: str
    payload: dict | None = None


def approved(raw, pin):
    authenticate(raw, pin)
    report = decode(raw)
    require(report["version"] == 1 and report["image"] == IMAGE and
            report["identity"]["index"] == PIN and report["trusted"] == files(), "runtime identity")
    return report


def runtime_subset(tree):
    roots = (TOOL[1:] + "/", "usr/lib/x86_64-linux-gnu/", "usr/lib/python3.12/",
             "usr/lib64/", "usr/lib/locale/")
    paths = {"usr/bin/python3", "usr/bin/python3.12", "usr/bin/env", "usr/bin/sleep",
             "lib", "lib64", "etc/ld.so.cache"}
    paths.update(root.rstrip("/") for root in roots)
    selected = {k: v for k, v in tree.items() if k.startswith(roots) or k in paths}
    require(paths <= selected.keys() and all(TOOL[1:] + "/bin/" + n in selected
                                            for n in ("lean", "leanchecker")), "runtime closure")
    return selected


def plan(phase):
    require(phase in {"build", "check", *REFUSALS}, "unknown phase")
    return {"phase": phase, "tasks": 4 if phase == "tasks" else 512,
            "memory": (512 if phase == "memory" else 4096) << 20,
            "scratch": (1 if phase == "scratch" else 512) << 20}


def command(name, gate, inputs, cfg, request, uid, gid):
    require(uid > 0 and gid > 0, "non-root required")
    args = ["docker", "create", "--name", name, "--pull=never", "--interactive",
            "--network=none", "--ipc=none", "--cgroupns=private", "--read-only",
            "--cap-drop=ALL", "--security-opt=no-new-privileges",
            "--security-opt=seccomp=" + str(HERE / "seccomp.json"),
            "--user", f"{uid}:{gid}", "--pids-limit=" + str(cfg["tasks"]),
            "--memory=" + str(cfg["memory"]), "--memory-swap=" + str(cfg["memory"]),
            "--cpus=2", "--ulimit=nofile=1024:1024", "--ulimit=fsize=16777216:16777216",
            "--ulimit=core=0:0", "--log-driver=none", "--workdir=/tmp",
            "--tmpfs", f"/tmp:rw,noexec,nosuid,nodev,size={cfg['scratch']},mode=1777"]
    for path, dest in ((gate, "/gate"), (inputs, "/input")):
        require(path.is_absolute() and "," not in str(path), "mount path")
        args.extend(["--mount", f"type=bind,src={path},dst={dest},readonly"])
    return args + ["--entrypoint=/usr/bin/env", IMAGE, "-i", "LANG=C.UTF-8", "HOME=/tmp",
                   "PATH=/usr/bin:/bin", "/usr/bin/python3", "-ISB", "/gate/guest.py", request]


def running_group(pid, container):
    lines = Path(f"/proc/{pid}/cgroup").read_text().splitlines()
    require(len(lines) == 1 and lines[0].startswith("0::/"), "cgroup v2 required")
    rel = Path(lines[0][4:])
    require(not rel.is_absolute() and ".." not in rel.parts and
            rel.name in (container, f"docker-{container}.scope"), "unidentified cgroup")
    group = Path("/sys/fs/cgroup") / rel
    require(str(pid) in (group / "cgroup.procs").read_text().splitlines(), "missing leader")
    return group


def state(container):
    return decode(checked(["docker", "inspect", "--format", "{{json .State}}", container], 10))


def drain(job, seconds):
    """Bound both pipes. Only an exact, isolated control message can reach the caller."""
    deadline = time.monotonic() + seconds
    data = [bytearray(), bytearray()]
    with selectors.DefaultSelector() as selector:
        for index, stream in enumerate((job.stdout, job.stderr)):
            selector.register(stream, selectors.EVENT_READ, index)
        while selector.get_map():
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise Incomplete("phase deadline" if data == [b"child ready\n", b""]
                                 else "supervisor deadline")
            for key, _ in selector.select(remaining):
                chunk = os.read(key.fd, 65536)
                if not chunk:
                    selector.unregister(key.fileobj)
                    continue
                data[key.data].extend(chunk)
                if data[0] == b"child ready\n":
                    deadline = min(deadline, time.monotonic() + 2)
                require(len(data[key.data]) <= (65536 if key.data else 2 * MAX_BYTES), "output quota")
    require(not data[1], "unexpected stderr")
    return bytes(data[0])


def empty(group):
    try:
        events = (group / "cgroup.events").read_text()
    except FileNotFoundError:
        # A removed v2 group cannot contain live processes.
        try:
            group.stat()
        except FileNotFoundError:
            return True
        return False
    return dict(line.split() for line in events.splitlines()).get("populated") == "0"


def cleanup(container, group):
    # Teardown errors override even a precise expected refusal.
    try:
        if state(container)["Running"]:
            checked(["docker", "kill", "--signal=KILL", container], 15)
        checked(["docker", "wait", container], 20)
        end = state(container)
        require(end["Status"] == "exited" and not end["Running"] and end["Pid"] == 0,
                "leader still running")
    finally:
        checked(["docker", "rm", "--force", "-v", container], 20)
    require(group is not None and empty(group), "unverified cleanup")
    require(not checked(["docker", "ps", "-aq", "--no-trunc", "--filter", "id=" + container],
                        15).strip(), "container remains")


def outcome(status, raw, request):
    if status["OOMKilled"] and not (status["ExitCode"] == 2 and
                                    raw == encode({"reason": "memory limit"}) + b"\n"):
        return Result(2, "container OOM")
    require(not status["Error"] and status["Status"] == "exited", "container status")
    payload = decode(raw)
    require(type(payload) is dict, "result frame")
    if status["ExitCode"] == 1:
        require(payload == {"reason": "dependency audit"}, "guest incomplete")
        return Result(1, "dependency audit")
    if status["ExitCode"] == 2 and payload in [{"reason": v} for v in
                                               ("memory limit", "task limit", "scratch limit")]:
        return Result(2, payload["reason"])
    if status["ExitCode"] == 2 and set(payload) == {"reason"}:
        reason = payload["reason"]
        if isinstance(reason, str) and reason in GUEST_ERRORS:
            raise Incomplete(reason)
    require(status["ExitCode"] == 0 and payload.get("request") == request, "guest incomplete")
    return Result(0, "completed", payload)


def execute(args, seconds, request):
    container = checked(args).decode().strip()
    require(len(container) == 64 and all(c in "0123456789abcdef" for c in container), "container ID")
    group = None
    job = None
    try:
        job = subprocess.Popen(["docker", "start", "-a", "-i", container], stdin=subprocess.PIPE,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        # PID 1 blocks on a single byte until we own evidence of its cgroup.
        until = time.monotonic() + 20
        while True:
            info = state(container)
            if info["Running"] and info["Pid"] > 0:
                break
            require(job.poll() is None and time.monotonic() < until, "container startup")
            time.sleep(.05)
        group = running_group(info["Pid"], container)
        job.stdin.write(b"G")
        job.stdin.close()
        raw = drain(job, seconds)
        rc = job.wait(timeout=10)
        info = state(container)
        require(rc == info["ExitCode"] or info["OOMKilled"], "attach mismatch")
        return outcome(info, raw, request)
    finally:
        try:
            cleanup(container, group)
        except Exception as exc:
            raise Incomplete("cleanup failed") from exc
        finally:
            if job:
                if job.poll() is None:
                    job.kill()
                job.wait(timeout=10)
                for stream in (job.stdin, job.stdout, job.stderr):
                    stream.close()


def inputs_for(phase, directory, obj):
    if phase == "check":
        require(obj, "missing builder handoff")
        path = directory / OBJECT
        with path.open("xb") as f:
            f.write(obj)
        path.chmod(0o400)
        require(collect(directory) == obj, "handoff mutation")
        return {OBJECT: digest(obj)}
    if phase == "build":
        (directory / (MODULE + ".lean")).write_bytes(SOURCE)
        return {MODULE + ".lean": digest(SOURCE)}
    return {}


def phase_run(phase, manifest, obj=None):
    cfg = plan(phase)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        gate, inputs = root / "gate", root / "input"
        gate.mkdir()
        inputs.mkdir()
        sentinel = root / "outside"
        sentinel.touch()
        cfg.update(inputs=inputs_for(phase, inputs, obj), sentinel=str(sentinel),
                   host_proc=f"/proc/{os.getpid()}", helpers={},
                   runtime=runtime_subset(manifest["tree"]))
        helpers = [HERE / "contract.py", HERE / "guest.py"]
        if phase == "check":
            helpers.append(EXTRACTOR)
        for file in helpers:
            content = file.read_bytes()
            authenticate(content, manifest["trusted"][file.name])
            (gate / file.name).write_bytes(content)
            cfg["helpers"][file.name] = digest(content)
        raw = encode(cfg)
        (gate / "request").write_bytes(raw)
        args = command("vrai-" + secrets.token_hex(12), gate, inputs, cfg,
                       digest(raw), os.getuid(), os.getgid())
        print("starting trusted phase", phase, flush=True)
        try:
            result = execute(args, 240, digest(raw))
            print("cleanup confirmed", phase, "status", result.code)
        except Incomplete as exc:
            if str(exc) != "phase deadline":
                raise
            print("cleanup confirmed", phase, "status", 2)
            return Result(2, "phase deadline")
        if phase == "check":
            require(collect(inputs) == obj, "object changed")
        return result


def validate_records(raw):
    lines = raw.splitlines()
    require(lines and lines[0] == b"4.37.0", "record version")
    rows = [decode(line) for line in lines[1:]]
    require(all(type(row) is list and len(row) in (4, 6) for row in rows), "record shape")
    modules = [r for r in rows if len(r) == 4 and r[0] == [MODULE]]
    targets = [r for r in rows if len(r) == 6 and r[1] == THEOREM.split(".")]
    require(len(modules) == 1 and len(targets) == 1, "record binding")
    # A non-prelude Lean 4.37 file implicitly imports Init and meta Init.
    imports = [[["Init"], False, True, meta] for meta in (False, True)]
    expected_module = [[MODULE], False, imports, []]
    expected_target = [[MODULE], THEOREM.split("."), [], False, [["const", ["True"], []]], "theorem"]
    # Compare canonical JSON so 0/1 cannot stand in for Boolean flags.
    if encode(modules[0]) != encode(expected_module) or encode(targets[0]) != encode(expected_target):
        raise Rejected("unexpected fixture declaration")
    return digest(raw)


def check_namespaces(builder, checker, host):
    for key in NAMESPACES:
        values = (builder[key], checker[key], host[key])
        require(all(isinstance(v, str) and v for v in values) and len(set(values)) == 3,
                "shared namespace")


def check_pair(build, check, obj):
    require(build.code == check.code == 0, "incomplete positive control")
    result = check.payload
    require(result["controls"] == DENIALS and result["audit"] == "ok", "missing controls")
    require(result["object_sha256"] == digest(obj), "different object")
    check_namespaces(build.payload["namespaces"], result["namespaces"],
                     {key: os.readlink("/proc/self/ns/" + key) for key in NAMESPACES})
    return validate_records(unframe(result["records"]))


def exercise(raw, pin):
    manifest = approved(raw, pin)
    match_image(manifest["identity"])
    build = phase_run("build", manifest)
    require(build.code == 0, "missing build")
    obj = unframe(build.payload["object"])
    check = phase_run("check", manifest, obj)
    if check.code:
        return check
    records = check_pair(build, check, obj)
    print("denials", DENIALS)
    print("distinct namespaces verified", *NAMESPACES)
    print("checked", MODULE, THEOREM, "object", digest(obj), "records", records)
    return Result(0, "fixture checked")
