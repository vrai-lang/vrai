"""Portable tests and opt-in Linux kernel checks. No Docker, registry or foreign inputs."""
import errno
import io
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from contract import (Incomplete, MODULE, OBJECT, Rejected, TOOL, collect, decode, digest,
                      encode, frame, unframe)
from controls import diagnostic, exact, handoff_controls
from guest import denied, environment, readonly_probe, verify_audit, verify_runtime
from runner import (NAMESPACES, Result, approved, check_namespaces, command, drain, empty, inputs_for, outcome, plan,
                    runtime_subset, validate_records)
from runtime import HERE, IMAGE, PIN, chain, files, inventory


def desc(blob):
    return {"digest": "sha256:" + digest(blob), "size": len(blob)}


class Isolation(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.data = b"trusted inert fixture"
        self.layer = desc(self.data)
        config = encode({"os": "linux", "architecture": "amd64", "config": {},
                         "rootfs": {"type": "layers", "diff_ids": [self.layer["digest"]]}})
        for blob in (self.data, config):
            (self.root / digest(blob)).write_bytes(blob)
        self.manifest = encode({"schemaVersion": 2, "config": desc(config), "layers": [self.layer]})
        (self.root / "manifest.json").write_bytes(self.manifest)
        self.platform = dict(desc(self.manifest), platform={"os": "linux", "architecture": "amd64"})
        self.index = encode({"schemaVersion": 2, "manifests": [self.platform]})
        self.status = {"Status": "exited", "ExitCode": 0, "OOMKilled": False, "Error": ""}

    def verify(self, raw):
        return chain(raw, self.root, desc(raw)["digest"])

    def test_manifest_and_index(self):
        optional = encode({"schemaVersion": 2, "manifests": [self.layer, self.platform]})
        for raw in (self.index, self.manifest, optional):
            self.assertEqual(self.verify(raw)["layers"], [self.layer["digest"]])
        with self.assertRaisesRegex(Incomplete, "index digest"):
            chain(self.index, self.root, PIN)
        for platforms in ([], [self.platform, self.platform]):
            with self.assertRaisesRegex(Incomplete, "ambiguous platform"):
                self.verify(encode({"schemaVersion": 2, "manifests": platforms}))

    def test_manifest_substitution(self):
        (self.root / "manifest.json").write_bytes(self.manifest + b" ")
        with self.assertRaisesRegex(Incomplete, "descriptor digest"):
            self.verify(self.index)

    def test_changed_layer(self):
        (self.root / digest(self.data)).write_bytes(b"x" * len(self.data))
        with self.assertRaisesRegex(Incomplete, "descriptor digest"):
            self.verify(self.index)

    def test_descriptor_size(self):
        self.platform["size"] += 1
        with self.assertRaisesRegex(Incomplete, "descriptor size"):
            self.verify(encode({"schemaVersion": 2, "manifests": [self.platform]}))

    def test_config_substitution(self):
        config = decode(self.manifest)["config"]
        (self.root / config["digest"][7:]).write_bytes(b"{}")
        with self.assertRaisesRegex(Incomplete, "descriptor digest"):
            self.verify(self.index)

    def tar(self, entries):
        buffer = io.BytesIO()
        with tarfile.open(fileobj=buffer, mode="w") as archive:
            for name, kind, link in entries:
                info = tarfile.TarInfo(name)
                info.type, info.mode, info.linkname = kind, 0o751, link
                info.size = len(self.data) if kind == tarfile.REGTYPE else 0
                archive.addfile(info, io.BytesIO(self.data))
        buffer.seek(0)
        return inventory(buffer)

    def test_inventory_links_and_modes(self):
        tree = self.tar([("lib", tarfile.DIRTYPE, ""), ("lib/a", tarfile.REGTYPE, ""),
                         ("so", tarfile.SYMTYPE, "lib/a"), ("hard", tarfile.LNKTYPE, "lib/a")])
        self.assertEqual(tree["so"]["target"], "lib/a")
        self.assertEqual(tree["so"]["sha256"], digest(b"lib/a"))
        self.assertEqual(tree["hard"]["sha256"], digest(self.data))
        self.assertEqual(tree["lib/a"]["mode"], 0o751)
        self.assertEqual(tree["lib"]["kind"], "dir")

    def test_bad_archive(self):
        for bad in ("../x", "/abs", "a/../x", "x"):
            with self.assertRaisesRegex(Incomplete, "unsafe or duplicate member"):
                self.tar([("x", tarfile.REGTYPE, ""), (bad, tarfile.REGTYPE, "")])
        with self.assertRaisesRegex(Incomplete, "special image member"):
            self.tar([("pipe", tarfile.FIFOTYPE, "")])
        with self.assertRaisesRegex(Incomplete, "unresolved hardlink"):
            self.tar([("link", tarfile.LNKTYPE, "missing")])

    def test_reviewed_digest(self):
        self.assertTrue({"spec_freeze.py", "spec_freeze_isolated.py"} <= files().keys())
        report = {"version": 1, "image": IMAGE, "identity": {"index": PIN}, "trusted": files()}
        raw = encode(report)
        self.assertEqual(approved(raw, digest(raw)), report)
        with self.assertRaisesRegex(Incomplete, "missing reviewed pin"):
            approved(raw, None)
        with self.assertRaisesRegex(Incomplete, "pin mismatch"):
            approved(raw + b" ", digest(raw))
        report["trusted"]["SpecFreeze.lean"] = "0" * 64
        changed = encode(report)
        with self.assertRaisesRegex(Incomplete, "runtime identity"):
            approved(changed, digest(changed))
        with self.assertRaisesRegex(Incomplete, "runtime closure"):
            runtime_subset({})

    def test_no_pin_cli(self):
        run = subprocess.run([sys.executable, "-IB", str(HERE / "controls.py"),
                              str(self.root / "manifest.json")], env={}, capture_output=True)
        self.assertEqual(run.returncode, 2)
        self.assertIn(b"requires independent review", run.stdout)

    def test_frame_rehash(self):
        payload = frame(self.data)
        self.assertEqual(unframe(payload), self.data)
        with self.assertRaisesRegex(Incomplete, "pin mismatch"):
            unframe(dict(payload, sha256="0" * 64))
        with self.assertRaisesRegex(Incomplete, "bad base64"):
            unframe(dict(payload, data="!"))
        with self.assertRaisesRegex(Incomplete, "duplicate key"):
            decode(b'{"a":1,"a":2}')

    def test_phase_inputs(self):
        src, chk = self.root / "src", self.root / "obj"
        src.mkdir()
        chk.mkdir()
        self.assertEqual(list(inputs_for("build", src, None)), [MODULE + ".lean"])
        self.assertEqual(inputs_for("check", chk, self.data), {OBJECT: digest(self.data)})
        self.assertEqual(collect(chk), self.data)
        self.assertEqual(list(chk.iterdir()), [chk / OBJECT])
        self.assertEqual((chk / OBJECT).stat().st_mode & 0o777, 0o400)
        with self.assertRaises(FileExistsError):
            inputs_for("check", chk, b"different")
        self.assertEqual(collect(chk), self.data)

    def test_absent_handoff_leaves_checker_empty(self):
        chk = self.root / "check"
        chk.mkdir()
        for missing in (None, b""):
            with self.assertRaisesRegex(Incomplete, "^missing builder handoff$"):
                inputs_for("check", chk, missing)
            self.assertEqual(list(chk.iterdir()), [])
            with self.assertRaisesRegex(Incomplete, "^missing object$"):
                collect(chk)

    def test_extra_output(self):
        folder = self.root / "handoff"
        folder.mkdir()
        with self.assertRaisesRegex(Incomplete, "missing object"):
            collect(folder)
        (folder / OBJECT).write_bytes(self.data)
        (folder / "extra").touch()
        with self.assertRaisesRegex(Rejected, "extra output"):
            collect(folder)

    def test_handoff_controls(self):
        handoff_controls()

    def test_wrong_refusal(self):
        with self.assertRaisesRegex(Incomplete, "wrong control result"):
            exact("timeout", (2, "phase deadline"), lambda: Result(2, "cleanup failed"))
        with self.assertRaisesRegex(Incomplete, "wrong control result"):
            exact("timeout", (2, "phase deadline"), lambda: Result(1, "phase deadline"))
        with self.assertRaisesRegex(Incomplete, "unexpected errno"):
            denied(lambda: (_ for _ in ()).throw(PermissionError(errno.EACCES, "wrong")),
                   errno.EROFS, "write")
        with self.assertRaisesRegex(Rejected, "write allowed"):
            denied(lambda: None, errno.EROFS, "write")

    def test_writable_input_is_not_readonly(self):
        folder = self.root / "input"
        folder.mkdir()
        inputs_for("check", folder, self.data)
        with self.assertRaisesRegex(Rejected, "^write allowed$"):
            readonly_probe(folder)
        self.assertEqual(collect(folder), self.data)
        (folder / ".write-probe").touch()
        with self.assertRaisesRegex(Incomplete, "^write unexpected errno$"):
            readonly_probe(folder)

    def test_cleanup_error_cannot_prove_readonly(self):
        from unittest.mock import patch
        with patch.object(Path, "unlink", side_effect=OSError(errno.EROFS, "cleanup")):
            with self.assertRaises(OSError) as exc:
                readonly_probe(self.root)
        self.assertEqual(exc.exception.errno, errno.EROFS)
        self.assertTrue((self.root / ".write-probe").is_file())

    def test_no_host_mounts(self):
        for name in ("build", "check", "tasks", "memory", "scratch", "timeout"):
            cfg = plan(name)
            args = command("control", self.root / "gate", self.root / "inputs",
                           cfg, "abc", 1000, 1000)
            mounts = [args[i + 1] for i, value in enumerate(args) if value == "--mount"]
            self.assertEqual(len(mounts), 2)
            self.assertTrue(all(x.endswith(",readonly") for x in mounts))
            for required in ("--network=none", "--ipc=none", "--read-only", "--cpus=2",
                             "--cap-drop=ALL", "--security-opt=no-new-privileges",
                             "--memory=" + str(cfg["memory"]), "--pids-limit=" + str(cfg["tasks"]),
                             "--security-opt=seccomp=" + str(HERE / "seccomp.json")):
                self.assertIn(required, args)
            self.assertEqual(args[args.index(IMAGE) + 1], "-i")
            self.assertNotIn("docker.sock", str(args))
            self.assertNotIn("--privileged", args)
        with self.assertRaisesRegex(Incomplete, "non-root"):
            command("control", self.root, self.root, plan("build"), "a", 0, 0)
        with self.assertRaisesRegex(Incomplete, "unknown phase"):
            plan("untrusted")

    def test_explicit_policy(self):
        policy = decode((HERE / "seccomp.json").read_bytes())
        self.assertEqual(policy["defaultAction"], "SCMP_ACT_ERRNO")
        allowed = {n for row in policy["syscalls"] if row["action"] == "SCMP_ACT_ALLOW"
                   and not row.get("args") for n in row["names"]}
        self.assertFalse(allowed.intersection({"socket", "shmget", "clone", "clone3", "mount",
                                               "ptrace", "unshare", "setns", "bpf"}))
        for name in ("getpeername", "mincore", "link", "linkat", "symlink", "symlinkat",
                     "chmod", "fchmod", "fchmodat"):
            self.assertFalse(any(name in row["names"] for row in policy["syscalls"]))
        for name in ("clone3", "epoll_pwait2"):
            rows = [r for r in policy["syscalls"] if name in r["names"]]
            self.assertEqual([(r["action"], r["errnoRet"]) for r in rows], [("SCMP_ACT_ERRNO", 38)])
        clone, = (r for r in policy["syscalls"] if "clone" in r["names"])
        self.assertEqual(clone["args"], [{"index": 0, "op": "SCMP_CMP_MASKED_EQ",
                                           "value": 0x7e020080, "valueTwo": 0}])
        for name, index, values in (("prctl", 0, {15, 16}),
                                    ("ioctl", 1, {0x5401, 0x5413, 0x541b, 0x5421, 21584, 21585})):
            rows = [r for r in policy["syscalls"] if name in r["names"]]
            self.assertEqual(len(rows), len(values))
            self.assertTrue(all(r["action"] == "SCMP_ACT_ALLOW" for r in rows))
            self.assertEqual({r["args"][0]["value"] for r in rows}, values)
            for row in rows:
                arg, = row["args"]
                self.assertEqual((arg["index"], arg["op"]), (index, "SCMP_CMP_EQ"))
        self.assertEqual(environment(True)["LEAN_PATH"], TOOL + "/lib/lean:/input")
        self.assertEqual(environment(False)["LEAN_PATH"], TOOL + "/lib/lean")
        self.assertFalse({"LD_PRELOAD", "LD_LIBRARY_PATH", "ELAN_HOME"} & environment(True).keys())

    def test_result_mapping(self):
        good = encode({"request": "job"})
        self.assertEqual(outcome(self.status, good, "job").code, 0)
        self.assertEqual(outcome(dict(self.status, OOMKilled=True), good, "job").code, 2)
        failure = dict(self.status, ExitCode=1)
        self.assertEqual(outcome(failure, encode({"reason": "dependency audit"}), "job").code, 1)
        for status, value in ((failure, good), (self.status, b"{}"), (dict(self.status, ExitCode=137), good)):
            with self.assertRaisesRegex(Incomplete, "guest incomplete"):
                outcome(status, value, "job")
        with self.assertRaisesRegex(Incomplete, "invalid JSON"):
            outcome(self.status, b"::warning::text\n", "job")

    def test_only_known_diagnostics_reach_logs(self):
        failure = dict(self.status, ExitCode=2)
        for reason, message in (("Landlock unavailable", "Landlock unavailable"),
                                ("mounted link", "mounted link"),
                                ("extra device unexpected errno", "extra device unexpected errno"),
                                ("attach mismatch", "guest incomplete"),
                                ("phase deadline", "guest incomplete"),
                                ("::warning::injected", "guest incomplete")):
            with self.assertRaises(Incomplete) as exc:
                outcome(failure, encode({"reason": reason}), "job")
            self.assertEqual(diagnostic(exc.exception), message)
        for reason in ("attach mismatch", "Docker image identity", "invalid JSON", "missing leader"):
            self.assertEqual(diagnostic(Incomplete(reason)), reason)
        self.assertEqual(diagnostic(Incomplete("::warning::injected")), "unclassified failure")
        self.assertEqual(diagnostic(OSError("pin mismatch")), "unclassified failure")

    def test_oom_before_control_is_not_accepted(self):
        early = outcome(dict(self.status, OOMKilled=True), b"", "job")
        with self.assertRaisesRegex(Incomplete, "wrong control result"):
            exact("memory", (2, "memory limit"), lambda: early)
        pressure = outcome(dict(self.status, ExitCode=2), b'{"reason":"memory limit"}', "job")
        self.assertEqual(pressure, Result(2, "memory limit"))
        notified = outcome(dict(self.status, ExitCode=2, OOMKilled=True),
                           encode({"reason": "memory limit"}) + b"\n", "job")
        self.assertEqual(notified, pressure)

    def test_dependency_audit(self):
        self.assertIsNone(verify_audit(b"ok"))
        for failure in (b"sorryAx", b"cannot replay M.f", b"unapproved axiom: M.x",
                        b"untrusted axiom: M.x", b"conflicting trusted declaration: M.x"):
            with self.assertRaisesRegex(Rejected, "dependency audit"):
                verify_audit(failure)
        for bad in (b"", b"ok\\n", b"OK", b"missing"):
            with self.assertRaisesRegex(Incomplete, "audit did not complete"):
                verify_audit(bad)

    def test_separate_namespaces(self):
        a, b, host = ({k: str(i) for k in NAMESPACES} for i in range(3))
        check_namespaces(a, b, host)
        for key in NAMESPACES:
            for same in [a, host]:
                with self.assertRaisesRegex(Incomplete, "shared namespace"):
                    check_namespaces(a, dict(b, **{key: same[key]}), host)

    def test_actual_mounted_bytes(self):
        f = self.root / "tool"
        f.write_bytes(self.data)
        f.chmod(0o500)
        row = {"kind": "file", "mode": 0o500, "sha256": digest(self.data),
               "uid": f.stat().st_uid, "gid": f.stat().st_gid}
        runtime = {str(f)[1:]: row}
        verify_runtime(runtime)
        for field in ("uid", "gid"):
            with self.assertRaisesRegex(Incomplete, "mounted ownership"):
                verify_runtime({str(f)[1:]: dict(row, **{field: row[field] + 1})})
        f.chmod(0o700)
        with self.assertRaisesRegex(Incomplete, "mounted mode"):
            verify_runtime(runtime)
        f.write_bytes(b"changed")
        f.chmod(0o500)
        with self.assertRaisesRegex(Incomplete, "mounted bytes"):
            verify_runtime(runtime)

    def test_extra_runtime_entry(self):
        folder = self.root / "lib"
        folder.mkdir(mode=0o700)
        info = folder.stat()
        runtime = {str(folder)[1:]: {"kind": "dir", "mode": 0o700,
                                    "uid": info.st_uid, "gid": info.st_gid}}
        verify_runtime(runtime)
        (folder / "extra").touch()
        with self.assertRaisesRegex(Incomplete, "mounted entries"):
            verify_runtime(runtime)

    def test_record_binding(self):
        mod = [[MODULE], False, [[["Init"], False, True, False], [["Init"], False, True, True]], []]
        row = [[MODULE], [MODULE, "closed"], [], False, [["const", ["True"], []]], "theorem"]
        def records(*rows):
            return b"4.37.0\n" + b"\n".join(map(encode, rows))
        good = records(mod, row)
        self.assertEqual(validate_records(good), digest(good))
        for data in (records(mod), records(mod, row, row), records(row)):
            with self.assertRaisesRegex(Incomplete, "record binding"):
                validate_records(data)
        for changed in (records(mod, row[:4] + [[["const", ["False"], []]], "theorem"]),
                        records(mod[:2] + [mod[2][:1], []], row),
                        records(mod[:2] + [mod[2] + [[["Extra"], False, True, False]], []], row),
                        records(mod, row[:3] + [0] + row[4:])):
            with self.assertRaisesRegex(Rejected, "unexpected fixture declaration"):
                validate_records(changed)
        mod[-1] = [["Extra"]]
        with self.assertRaisesRegex(Rejected, "unexpected fixture declaration"):
            validate_records(records(mod, row))

    def test_process_output(self):
        for code, error in (("print('ok')", None),
                            ("import sys;print('unexpected',file=sys.stderr)", "unexpected stderr"),
                            ("import sys;sys.stderr.write('x'*65537)", "output quota")):
            with subprocess.Popen([sys.executable, "-ISB", "-c", code],
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE) as job:
                if error:
                    with self.assertRaisesRegex(Incomplete, error):
                        drain(job, 5)
                else:
                    self.assertEqual(drain(job, 5), b"ok\n")

    def test_deadline_needs_child_evidence(self):
        for message, expected in (("child ready", "phase deadline"), ("", "supervisor deadline")):
            with subprocess.Popen([sys.executable, "-ISB", "-c",
                                   f"import time; print({message!r},flush=True); time.sleep(15)"],
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE) as job:
                try:
                    with self.assertRaisesRegex(Incomplete, expected):
                        drain(job, 3)
                finally:
                    job.kill()
                    job.wait(timeout=5)

    def test_cleanup_evidence(self):
        group = self.root / "group"
        self.assertTrue(empty(group))
        group.mkdir()
        self.assertFalse(empty(group))
        for n in [0, 1]:
            (group / "cgroup.events").write_text(f"populated {n}\nfrozen 0\n")
            self.assertEqual(empty(group), n == 0)


def load_profile(raw):
    """Apply the complete checked-in x86_64 profile to this test process only."""
    import ctypes as c
    from contract import require

    class Comparison(c.Structure):
        _fields_ = [("arg", c.c_uint), ("op", c.c_int),
                    ("first", c.c_uint64), ("second", c.c_uint64)]

    policy = decode(raw)
    require(os.uname().machine == "x86_64" and policy["architectures"] == ["SCMP_ARCH_X86_64"]
            and policy["defaultAction"] == "SCMP_ACT_ERRNO", "test profile architecture or action")
    lib = c.CDLL("libseccomp.so.2")
    lib.seccomp_init.restype = c.c_void_p
    lib.seccomp_release.restype = None
    errno_action = 0x00050000
    ctx = c.c_void_p(lib.seccomp_init(errno_action | policy["defaultErrnoRet"]))
    require(ctx.value, "seccomp init")
    try:
        for rule in policy["syscalls"]:
            action = {"SCMP_ACT_ALLOW": 0x7fff0000, "SCMP_ACT_ERRNO": errno_action}[rule["action"]]
            if action == errno_action:
                action |= rule["errnoRet"]
            args = rule.get("args", [])
            terms = (Comparison * len(args))()
            for i, arg in enumerate(args):
                op = {"SCMP_CMP_EQ": 4, "SCMP_CMP_MASKED_EQ": 7}[arg["op"]]
                terms[i] = Comparison(arg["index"], op, arg["value"], arg.get("valueTwo", 0))
            for name in rule["names"]:
                nr = lib.seccomp_syscall_resolve_name(name.encode())
                require(nr >= 0, "unresolved syscall " + name)
                rc = lib.seccomp_rule_add_array(ctx, action, nr, len(args), terms)
                require(rc == 0, f"seccomp rule {name} ({rc})")
        require(lib.seccomp_load(ctx) == 0, "seccomp load")
    finally:
        lib.seccomp_release(ctx)
    print("loaded", digest(raw), "default EPERM, native x86_64")


def descriptor_calls(old):
    import fcntl
    from contract import require
    fd, other = os.pipe()
    try:
        results = []
        for state, request in ((True, 0x5450), (False, 0x5451)):
            for api in ("os.set_inheritable", "ioctl"):
                fcntl.fcntl(fd, fcntl.F_SETFD, fcntl.FD_CLOEXEC if state else 0)
                require(os.get_inheritable(fd) != state, "initial inheritance")
                try:
                    if api == "os.set_inheritable":
                        os.set_inheritable(fd, state)
                    else:
                        fcntl.ioctl(fd, request)
                except OSError as exc:
                    result = errno.errorcode[exc.errno]
                else:
                    result = "ok"
                print(api, state, request, result, "inheritable", os.get_inheritable(fd))
                results.append((result, os.get_inheritable(fd) == state))
        require(results == ([("EPERM", False)] if old else [("ok", True)]) * 4,
                "unexpected descriptor result")
        print("RED descriptor refusal reproduced" if old else "GREEN descriptor changes verified")
    finally:
        os.close(fd)
        os.close(other)


def filtered_runner():
    # Exercise the real supervisor's portable paths. Host staging deliberately
    # uses chmod and links outside the guest profile, and Docker is never run.
    cases = ("no_host_mounts", "result_mapping", "only_known_diagnostics_reach_logs",
             "oom_before_control_is_not_accepted", "dependency_audit", "separate_namespaces",
             "record_binding", "process_output", "deadline_needs_child_evidence", "cleanup_evidence",
             "reviewed_digest", "manifest_and_index", "extra_output", "frame_rehash", "wrong_refusal")
    suite = unittest.TestSuite(Isolation("test_" + case) for case in cases)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    if not result.wasSuccessful() or result.skipped:
        raise SystemExit(1)


def filtered_guest(write, outer_pid):
    import ctypes
    import resource
    import guest
    from contract import require
    from runner import DENIALS

    require(os.getpid() == 1 and os.readlink("/proc/self") == "1", "private proc")
    require(os.path.samefile("/proc/self/exe", sys.executable), "interpreter")
    for name in ("pid", "mnt", "uts", "user", "ipc", "net"):
        os.readlink("/proc/self/ns/" + name)
    for key in (resource.RLIMIT_NOFILE, resource.RLIMIT_CORE, resource.RLIMIT_FSIZE):
        resource.getrlimit(key)
    os.getgroups()
    os.closerange(3, 65536)
    os.umask(0o077)
    with open("/dev/null", "rb") as null:
        os.dup2(null.fileno(), 0)
    require(os.path.samestat(os.stat("/dev/null"), os.fstat(0)), "null stdin")
    os.close(os.open("/dev/null", os.O_WRONLY | os.O_TRUNC))
    name = ctypes.create_string_buffer(16)
    require(guest.LIBC.prctl(16, name, 0, 0, 0) == 0 and
            guest.LIBC.prctl(15, name, 0, 0, 0) == 0, "thread name")
    guest.check_namespace_state()
    print("proc, descriptors, rlimits, groups, prctl, loopback and empty IPC tables checked")

    # Boat exposes the job's actual cgroup below the hierarchy root.
    rel = Path("/proc/self/cgroup").read_text().strip().removeprefix("0::/")
    require(rel and ".." not in Path(rel).parts and not Path(rel).is_absolute(), "job cgroup")
    guest.CG = Path("/sys/fs/cgroup") / rel
    require(str(os.getpid()) in (guest.CG / "cgroup.procs").read_text().splitlines(), "membership")
    Path("/tmp/home").mkdir()
    cfg = {"sentinel": "/tmp/absent", "host_proc": f"/proc/{outer_pid}"}
    require(guest.controls(cfg, write) == DENIALS, "filtered guest controls")
    print("guest.controls verified including EBADF, clean environment, sockets and shmget")
    with subprocess.Popen(["/usr/bin/sleep", "20"], start_new_session=True) as child:
        try:
            require(os.getsid(child.pid) == child.pid and child.poll() is None, "child session")
        finally:
            child.kill()
            child.wait(timeout=5)
    print("session, kill and wait complete")


def seccomp_test():
    from contract import require
    before = bytes.fromhex(sys.stdin.read())
    require(digest(before) == "bec979b4f2cd31e6b2277fb6cbaa5fad7fc9f7277d619a6027e8b6ae3eae5c24",
            "wrong predecessor profile")
    current = (HERE / "seccomp.json").read_bytes()
    print(sys.version, os.uname().release)
    failures = []
    for mode in ("before", "after", "guest", "runner"):
        with tempfile.TemporaryDirectory() as tmp:
            result = subprocess.run([sys.executable, "-IBu", str(Path(__file__).resolve()),
                                     "--filtered", mode], cwd=tmp,
                                    input=before if mode == "before" else current, timeout=60)
        print(mode, "exit", result.returncode)
        if result.returncode:
            failures.append(mode)
    require(not failures, "failed stages " + str(failures))


def linux_bind(root, profile=None):
    """In a disposable child's private mount namespace only. No Docker or sudo."""
    import ctypes
    from contract import require
    libc = ctypes.CDLL(None, use_errno=True)

    def call(fn, *args):
        if fn(*args) != 0:
            err = ctypes.get_errno()
            raise OSError(err, fn.__name__ + ": " + os.strerror(err))

    uid, gid = os.getuid(), os.getgid()
    require(sys.platform == "linux" and uid > 0 and gid > 0, "ordinary Linux user required")
    call(libc.unshare, 0x10000000)  # CLONE_NEWUSER
    Path("/proc/self/uid_map").write_text(f"{uid} {uid} 1\n")
    Path("/proc/self/setgroups").write_text("deny\n")
    Path("/proc/self/gid_map").write_text(f"{gid} {gid} 1\n")
    call(libc.unshare, 0x20000)  # CLONE_NEWNS
    call(libc.mount, None, b"/", None, ctypes.c_ulong(16384 | 262144), None)  # REC | PRIVATE
    if profile is not None:
        outer_pid = os.getpid()
        for flag in (0x40000000, 0x08000000, 0x04000000, 0x20000000):  # NET IPC UTS PID
            call(libc.unshare, flag)
        child = os.fork()
        if child:
            require(os.waitpid(child, 0)[1] == 0, "filtered PID 1 failed")
            return
        call(libc.mount, b"proc", b"/proc", b"proc", ctypes.c_ulong(14), None)
        call(libc.mount, b"tmpfs", b"/tmp", b"tmpfs", ctypes.c_ulong(14), b"size=1m,mode=1777")
        root = Path("/tmp")
        os.chdir(root)
    source, ro, rw = (root / name for name in ("source", "ro", "rw"))
    for folder in (source, ro, rw):
        folder.mkdir(mode=0o700)
    inputs_for("check", source, b"trusted inert fixture")
    (source / "writable").touch(mode=0o600)
    bind = 4096
    for folder in (ro, rw):
        call(libc.mount, os.fsencode(source), os.fsencode(folder), None, ctypes.c_ulong(bind), None)
    call(libc.mount, None, os.fsencode(ro), None,
         ctypes.c_ulong(bind | 32 | 1 | 2 | 4 | 8), None)  # REMOUNT RO NOSUID NODEV NOEXEC
    # Namespace setup privileges must not override ordinary file permissions.
    header = (ctypes.c_uint32 * 2)(0x20080522, 0)
    call(libc.capset, header, (ctypes.c_uint32 * 6)())
    status = dict(line.split(":", 1) for line in Path("/proc/self/status").read_text().splitlines())
    require(all(int(status[k], 16) == 0 for k in ("CapEff", "CapPrm")), "capabilities remain")
    require(os.geteuid() == uid and os.getegid() == gid, "identity drift")
    print(os.uname().release, "uid", uid, "gid", gid, "effective and permitted caps zero")

    if profile is not None:
        load_profile(profile)
        os.setsid()

    def original(path):
        try:
            fd = os.open(path, os.O_WRONLY)
        except OSError as exc:
            return errno.errorcode[exc.errno]
        os.close(fd)
        return "allowed"

    for folder in (rw, ro):
        require(bool(os.statvfs(folder).f_flag & os.ST_RDONLY) == (folder == ro), "mount mode")
        require((folder / OBJECT).samefile(source / OBJECT), "different fixture")
        require((folder / OBJECT).stat().st_mode & 0o777 == 0o400, "fixture mode")
        print(folder.name, "old O_WRONLY 0400", original(folder / OBJECT),
              "O_WRONLY 0600", original(folder / "writable"))
        try:
            observed = readonly_probe(folder)
        except Rejected as exc:
            observed = str(exc)
        print(folder.name, "new exclusive create", observed)
        require(observed == ("EROFS" if folder == ro else "write allowed"), "incorrect mount verdict")
    if profile is not None:
        import guest
        (source / "writable").unlink()
        require(collect(ro) == b"trusted inert fixture", "filtered handoff")
        filtered_guest(observed, outer_pid)
        for path in (source / OBJECT, root / "tool.out", root / "tool.err"):
            path.unlink()
        with unittest.TestCase().assertRaisesRegex(Incomplete, "^scratch limit$"):
            guest.stress("scratch")
        print("guest scratch refusal after filling private 1 MiB tmpfs")
        # Use just the device leaves in this disposable process. The full set of
        # image and input roots exists only on the hosted runner.
        os.close(os.open("/dev/full", os.O_RDONLY))
        guest.apply_landlock((1 << 15) - 1, {"/dev/null": 6 | (1 << 14),
                                             "/dev/zero": 6, "/dev/urandom": 6})
        os.close(os.open("/dev/null", os.O_WRONLY | os.O_TRUNC))
        denied(lambda: os.open("/dev/full", os.O_RDONLY), errno.EACCES, "extra device")
        print("Landlock device rules applied, null truncate ok, full EACCES")


if __name__ == "__main__":
    if sys.argv[1:] == ["--seccomp"]:
        seccomp_test()
    elif sys.argv[1:2] == ["--filtered"]:
        mode = sys.argv[2]
        raw = sys.stdin.buffer.read()
        if mode == "guest":
            linux_bind(Path.cwd(), raw)
        else:
            load_profile(raw)
            if mode == "runner":
                filtered_runner()
            elif mode in ("before", "after"):
                descriptor_calls(mode == "before")
            else:
                raise SystemExit(2)
    elif sys.argv[1:] == ["--linux-bind"]:
        with tempfile.TemporaryDirectory() as tmp:
            # The parent removes scratch only after the child and both mounts are gone.
            subprocess.run([sys.executable, "-IB", str(Path(__file__).resolve()), "--bind-child"],
                           cwd=tmp, check=True)
    elif sys.argv[1:] == ["--bind-child"]:
        linux_bind(Path.cwd())
    else:
        unittest.main(verbosity=2)
