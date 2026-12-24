"""Exercise real encryption, ZIP and offline checks with synthetic bytes and host responses."""

from base64 import b64encode
from contextlib import redirect_stdout
from io import StringIO
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from compare import collect, compare, main, retain
from provenance import Pins, canonical, sha
from rebuild import (
    BASE,
    BUILD,
    LABEL,
    LOCK,
    MARKER,
    PARENT,
    POST,
    ROOT,
    SUBJECT,
    TREE,
    WORK,
    certificate,
    check_source,
    label,
    seal,
)
from test_provenance import bundle, host

TOOLS = """rustc 1.100.1 (20ddd0171 2026-11-25)
binary: rustc
commit-hash: 20ddd01716a87c0fcf06ae4752d85a4abc15bcdf
commit-date: 2026-11-25
host: x86_64-unknown-linux-gnu
release: 1.100.1
LLVM version: 23.1.5
cargo 1.100.1 (3acc79c0c 2026-11-05)
"""
SAMPLE = b"synthetic\x00\xff\n"
DRIVER = "a" * 40


class BuildTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.vault = Path(tmp.name) / "vault"
        sp.run(["just", "recipient", cls.vault], cwd=Path(__file__).parent, check=True, stderr=sp.PIPE)

    def setUp(self) -> None:
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.out = self.work / "retained"
        self.out.mkdir(mode=0o700)
        self.patch = Path(__file__).with_name("observe.patch").read_bytes()
        self.source = dict(
            subject=SUBJECT,
            parent=PARENT,
            base=BASE,
            observer=sha(self.patch),
            tree=TREE,
            lock=LOCK,
            files=POST,
            short="9053209",
            status=[" M " + p for p in POST],
        )
        self.record = dict(
            driver=DRIVER,
            run=15,
            attempt=2,
            job="rebuild",
            source=self.source,
            recipient=certificate(
                (self.vault / "recipient.b64").read_text(), self.work / "recipient.pem"
            ),
            revision="9053209-dirty",
            cwd=str(ROOT / "spock"),
            target=str(WORK / "target"),
            argv=BUILD,
            flags={},
            tools=TOOLS,
            image="synthetic",
            linker="ld",
            git="git",
        )

    def archive(self, data: bytes = SAMPLE, *, corrupt: bool = False, extra: bool = False) -> None:
        binary = self.work / "sample"
        binary.write_bytes(data)
        seal(self.work, binary, self.record)
        cms = (self.work / "spock.cms").read_bytes()
        if corrupt:
            cms = cms[:-1] + bytes([cms[-1] ^ 1])
        members = {"spock.cms": cms}
        if extra:
            members["spock"] = data
        archive = bundle(members)
        (self.work / "artifact.zip").write_bytes(archive)
        p = Pins(DRIVER, 15, 2, 31, 41, sha(archive), sha(cms))
        run, job, artifact, log = host(p, len(archive))
        job["name"] = "rebuild"
        artifact["name"] = "rebuild-273-15-2"
        for name, value in (("run", run), ("job", job), ("artifact", artifact)):
            (self.work / (name + ".json")).write_bytes(canonical(value))
        (self.work / "job.log").write_bytes(
            log.replace(b"invocation-273-", b"rebuild-273-").replace(
                b"One observed check. Request matches baseline only. Manifest SHA256 ", MARKER.encode()
            )
        )

    def measure(self, job: int = 31) -> str:
        p = collect(self.work, self.out, DRIVER, 15, 2, job, 41)
        return compare(retain(self.vault, self.out, p), sha(SAMPLE))

    def arguments(self) -> list[str]:
        """The compare command line for the archive, with a vault it has not written to."""
        vault = self.work / "vault"
        vault.mkdir(mode=0o700)
        for name in ("recipient.pem", "recipient.key"):
            shutil.copy(self.vault / name, vault / name)
        return [str(vault), str(self.work), DRIVER, "15", "2", "31", "41"]

    def test_retains_exact_nonexecutable_bytes(self) -> None:
        self.archive()
        self.assertEqual(self.measure(), sha(SAMPLE))
        self.assertEqual((self.out / "spock").read_bytes(), SAMPLE)
        self.assertFalse((self.out / "spock").stat().st_mode & 0o111)

    def test_resealed_binary_byte_still_fails_external_digest(self) -> None:
        self.archive(SAMPLE[:-1] + b"!")
        with self.assertRaisesRegex(ValueError, "executable mismatch"):
            self.measure()
        self.assertTrue((self.out / "spock").exists())

    def test_resealed_observer_byte_at_same_revision(self) -> None:
        changed = self.patch.replace(b"#273 input {}", b"#274 input {}")
        self.assertEqual(sum(a != b for a, b in zip(self.patch, changed, strict=True)), 1)
        self.source.update(observer=sha(changed), tree="7ecaf27d92e80e7754992f0187d00f4df3cfec5c")
        self.archive()
        with self.assertRaisesRegex(ValueError, "observer"):
            self.measure()

    def test_wrong_tree_even_with_original_patch_pin(self) -> None:
        self.source["tree"] = "7ecaf27d92e80e7754992f0187d00f4df3cfec5c"
        with self.assertRaisesRegex(ValueError, "tree"):
            check_source(self.source)

    def test_resealed_successor_revision_at_same_tree(self) -> None:
        # Cargo 1.100: one hash directory per unit, and only the build script run has run/stdout.
        units = self.work / "release/build/spock-cli"
        for out in ("2b39c61df6bd7b20/out/spock", "4c20d65ef20aeab6/out/build_script_build"):
            (units / out).parent.mkdir(parents=True)
            (units / out).write_bytes(b"")
        path = units / "c393437338309f0f/run/stdout"
        path.parent.mkdir(parents=True)
        path.write_text("cargo:rustc-env=SPOCK_COMMIT=0389f42-dirty\n")
        self.record["revision"] = label(self.work)
        self.archive()
        with self.assertRaisesRegex(ValueError, "revision"):
            self.measure()
        path.write_text("cargo:rustc-env=SPOCK_COMMIT=9053209-dirty\n")
        self.assertEqual(label(self.work), LABEL)

    def test_requires_one_build_script_run(self) -> None:
        units = self.work / "release/build/spock-cli"
        with self.assertRaisesRegex(ValueError, "build script output"):
            label(self.work)
        for unit in ("c393437338309f0f", "0000000000000000"):
            path = units / unit / "run/stdout"
            path.parent.mkdir(parents=True)
            path.write_text("cargo:rustc-env=SPOCK_COMMIT=9053209-dirty\n")
        with self.assertRaisesRegex(ValueError, "build script output"):
            label(self.work)

    def test_crossed_job(self) -> None:
        self.archive()
        with self.assertRaisesRegex(ValueError, "mismatched id"):
            self.measure(job=32)

    def test_missing_upload_marker(self) -> None:
        self.archive()
        log = self.work / "job.log"
        log.write_bytes(log.read_bytes().replace(MARKER.encode(), b"missing "))
        with self.assertRaisesRegex(ValueError, "job upload evidence"):
            self.measure()
        self.assertFalse((self.out / "spock").exists())

    def test_repacked_zip_without_host_update(self) -> None:
        self.archive()
        with (self.work / "artifact.zip").open("ab") as archive:
            archive.write(b"!")
        with self.assertRaisesRegex(ValueError, "digest"):
            self.measure()

    def test_crossed_driver(self) -> None:
        self.record["driver"] = SUBJECT
        self.archive()
        with self.assertRaisesRegex(ValueError, "driver"):
            self.measure()

    def test_tag_failure_even_with_new_host_digests(self) -> None:
        self.archive(corrupt=True)
        with self.assertRaises(sp.CalledProcessError):
            self.measure()
        self.assertFalse((self.out / "spock").exists())

    def test_rejects_other_archive_members(self) -> None:
        self.archive(extra=True)
        with self.assertRaisesRegex(ValueError, "inventory"):
            self.measure()

    def test_recipe_expects_recorded_rebuild_digest_without_a_plan(self) -> None:
        self.archive()
        result = sp.run(
            ["just", "compare", *self.arguments()],
            cwd=Path(__file__).parent,
            capture_output=True,
            text=True,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(
            f"executable mismatch, measured {sha(SAMPLE)}, expected "
            "4839e40ac0f1a1049e6b2de9d2acc980920859ee1d81f83ae9249ecd6d8f9bd3",
            result.stderr,
        )

    def test_match_claims_only_a_reproduced_rebuild(self) -> None:
        self.archive()
        self.addCleanup(os.umask, os.umask(0o077))
        # No synthetic bytes have the recorded digest, so substitute the sample's.
        with (
            patch("compare.EXPECTED", sha(SAMPLE)),
            patch.object(sys, "argv", ["compare.py", *self.arguments()]),
            redirect_stdout(StringIO()) as out,
        ):
            main()
        self.assertIn(f"reproduces the recorded rebuild SHA256 {sha(SAMPLE)}", out.getvalue())
        self.assertIn("does not show it is the binary that ran historically", out.getvalue())

    def test_invalid_public_input(self) -> None:
        for value in ("", "!", b64encode(b"junk").decode()):
            with self.subTest(value=value), self.assertRaises((ValueError, sp.CalledProcessError)):
                certificate(value, self.work / "invalid.pem")
