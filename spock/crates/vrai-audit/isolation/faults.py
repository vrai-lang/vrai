"""Prove specific assertions fire against seeded defects, without modifying a checkout."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
# Alter exactly one guard. A crash, import error, skip or unrelated failure is not evidence.
CASES = [
    ("guest", 'set(os.listdir(path)) == children.get(name, set())', 'True',
     "extra_runtime_entry", "Incomplete not raised"),
    ("guest", 'marker = Path(directory) / ".write-probe"', 'return "EROFS"',
     "writable_input_is_not_readonly", "Rejected not raised"),
    ("seccomp.json", '"errnoRet": 38', '"errnoRet": 1', "explicit_policy", "Lists differ"),
    ("runner", 'encode(targets[0]) != encode(expected_target)', 'False',
     "record_binding", "Rejected not raised"),
    ("runner", 'and len(set(values)) == 3', '', "separate_namespaces", "Incomplete not raised"),
    ("guest", 'if audit != b"ok":', 'if audit not in (b"ok", b"sorryAx"):',
     "dependency_audit", "Rejected not raised"),
    ("runtime", '"sha256:" + file_hash(stream) == desc["digest"]', "bool(file_hash(stream))",
     "changed_layer", "Incomplete not raised"),
    ("runtime", "and name not in tree", "", "bad_archive", "Incomplete not raised"),
    ("contract", "if names - {OBJECT}:", "if False:", "extra_output", "Rejected not raised"),
    ("contract", 'authenticate(data, value["sha256"])', 'pass', "frame_rehash", "Incomplete not raised"),
    ("runner", '"--network=none", ', "", "no_host_mounts", "'--network=none' not found"),
    ("runner", 'if status["OOMKilled"] and not', "if False and not", "result_mapping", "0 != 2"),
    ("runner", 'len(targets) == 1', 'len(targets) >= 1', "record_binding", "Incomplete not raised"),
    ("runner", '== "0"\n\n\ndef cleanup', 'in ("0", "1")\n\n\ndef cleanup',
     "cleanup_evidence", "True != False"),
    ("controls", "(outcome.code, outcome.reason) != expected", "outcome.code != expected[0]",
     "wrong_refusal", "Incomplete not raised"),
]


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        dest = root / HERE.relative_to(ROOT)
        dest.mkdir(parents=True)
        for path in [ROOT / "ci/spec_freeze.py", ROOT / "ci/spec_freeze_isolated.py",
                     ROOT / "formal/SpecFreeze.lean", *HERE.glob("*.py"), HERE / "seccomp.json"]:
            copy = root / path.relative_to(ROOT)
            copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, copy)
        for module, old, new, test, reason in CASES:
            name = module if module.endswith(".json") else module + ".py"
            text = (HERE / name).read_text()
            if text.count(old) != 1:
                raise SystemExit("mutation site changed " + test)
            (dest / name).write_text(text.replace(old, new))
            run = subprocess.run([sys.executable, "-IB", str(dest / "test_isolation.py"),
                                  "Isolation.test_" + test], cwd=dest, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            (dest / name).write_text(text)
            if (run.returncode != 1 or "Ran 1 test" not in run.stdout or
                    "FAILED (failures=1)" not in run.stdout or
                    not any(line.startswith("AssertionError: ") and reason in line
                            for line in run.stdout.splitlines())):
                print(run.stdout)
                raise SystemExit("wrong mutant failure " + test)
            print("RED", test, reason)


if __name__ == "__main__":
    main()
