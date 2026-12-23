"""Refusal probes use copies of packet artifacts, never the original pins."""
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

import packet


def controls(out: Path, tools: Path) -> None:
    with TemporaryDirectory() as scratch:
        job = Path(scratch)
        shutil.copyfile(out / "Inspect.lean", job / "Inspect.lean")
        policy = (out / "statement.modules").read_text()
        for change, expected in (
            (policy.replace("Canonical\n", ""), "in Canonical"),
            (policy.replace("CanonicalEval\n", ""), "in CanonicalEval"),
            (policy + "CanonicalEngines\n", "proof-side statement allowlist"),
        ):
            (job / "statement.modules").write_text(change)
            try:
                packet.bench.build(packet.LEAN, out / "lib", job, "Inspect")
            except subprocess.CalledProcessError:
                if expected not in (job / "Inspect.log").read_text():
                    raise
                print("Rejected allowlist change:", expected)
            else:
                raise ValueError("accepted changed allowlist")

        for name in ("candidate.inventory", "sources.json", "roots.json", "Inspect.lean",
                     "Refusals.lean", "statement.modules", "profile.conf", "b0-legacy.list",
                     "d1/inventory.txt", "d1/run/report.txt", "d1/run/legacy.txt"):
            (job / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(out / name, job / name)
        packet.freeze(job, tools)
        # Change the printed Claim type without touching the inventory.
        report = job / "d1/run/report.txt"
        marker = "statement\tSourceDraft.Claim\t"
        report.write_text(report.read_text().replace(marker, marker + "True → ", 1))
        try:
            packet.freeze(job, tools)
        except ValueError as error:
            if "unsigned profile changed" not in str(error):
                raise
            print("Rejected conditional statement drift")
        else:
            raise ValueError("accepted a changed Claim type")
        shutil.copyfile(out / "d1/run/report.txt", report)

        for names in (("candidate.inventory", "d1/inventory.txt"), ("d1/run/legacy.txt",),
                      ("profile.conf",), ("b0-legacy.list",)):
            for name in names:
                with (job / name).open("ab") as stream:
                    stream.write(b"# changed\n")
            try:
                packet.freeze(job, tools)
            except ValueError as error:
                if "unsigned profile changed" not in str(error):
                    raise
                print("Rejected drift:", names)
            else:
                raise ValueError(f"accepted drift {names}")
            for name in names:
                shutil.copyfile(out / name, job / name)


if __name__ == "__main__":
    controls(*(Path(arg).resolve() for arg in sys.argv[1:]))
