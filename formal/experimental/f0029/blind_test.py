"""Controls only. Use existing corpus selections, never write a challenge model."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

from tempfile import TemporaryDirectory
from unittest.mock import patch

from blind import capture, check_lock, disclose, freeze, public, retained, score
from blind_evidence import damage, matches
from blind_review import review
from driver import decode, digest, encode, require
from finite_cases import SPECS


def examples() -> list[dict]:
    cases = []
    for name, model in (("asynch_interface", "three_data"), ("channel", "three_data"),
                        ("consensus", "inductive"), ("dining_philosophers", "anim"),
                        ("hanoi", "five_disks"), ("lost_update", "one_proc"),
                        ("missionaries_and_cannibals", "three_each"), ("queens", "four"),
                        ("simple", "five"), ("tcommit", "three_rms")):
        entry = name + ".spock"
        cases.append(dict(id=name, entry=entry, model=model,
                          files={entry: digest((SPECS / entry).read_bytes())}))
    return cases


def manifest() -> dict:
    return dict(track="finite", author="controls", freeze_sha256="a" * 64,
                answers_sha256="b" * 64, cases=examples())


class BlindTests(unittest.TestCase):
    def test_freeze_binds_measurement_and_review_code(self):
        with TemporaryDirectory() as tmp, patch("blind.installed_tools", return_value={}), \
                patch("blind.git", return_value=b""):
            root = Path(tmp).resolve()
            directory = root / "proof-only"
            directory.mkdir()
            (directory / "driver.py").touch()
            pin = root / "freeze.json"
            freeze(root, "0" * 40, pin)
            lock = encode(dict(decode(pin.read_bytes()), harness="0" * 64))
            with self.assertRaisesRegex(ValueError, "installation drift"):
                check_lock(root, lock, dict(freeze_sha256=digest(lock)))

    def test_exact_occurrence_and_obligation(self):
        goals = ["State::no_lost_update"] * 2
        expected = dict(verdict="violation", invariants=goals, occurrence=1)
        observed = dict(status="violation", strategy="finite", invariants=goals, occurrence=1)
        self.assertTrue(matches(observed, expected, "finite"))
        self.assertFalse(matches(dict(observed, occurrence=0), expected, "finite"))
        self.assertFalse(matches(dict(observed, status="unsupported"), expected, "finite"))
        for track, phase in (("parametric", "ParametricStep"), ("inductive", "InductionAdvance")):
            answer = dict(verdict="inconclusive", invariants=goals, phase=phase)
            opened = dict(status="inconclusive", strategy=track, invariants=goals,
                          inductive=["State::phases"], reason=phase + ": open obligation")
            self.assertTrue(matches(opened, answer, track))
            for change in (dict(strategy="finite"), dict(reason="initialization: failed"),
                           dict(status="violation"), dict(status="unsupported")):
                self.assertFalse(matches(dict(opened, **change), answer, track))

    def test_disclosure_requires_all_cases_in_order_both_outcomes_and_features(self):
        suite = manifest()
        answers = [dict(id=c["id"], verdict="safe", invariants=[], features=[]) for c in suite["cases"]]
        for problem in ("no_violations", "missing", "features", "swapped"):
            rows = deepcopy(answers)
            if problem == "missing":
                rows.pop()
            if problem == "swapped":
                rows.reverse()
            if problem != "no_violations":
                rows[-1].update(verdict="violation", invariants=["State::no_lost_update"], occurrence=0)
            if problem != "features":
                rows[0]["features"] = ["concurrency", "collections", "generics", "multiple_starts",
                                        "conversions", "generated"]
            raw = encode(rows)
            with self.subTest(problem=problem), self.assertRaises(ValueError):
                disclose(dict(suite, answers_sha256=digest(raw)), raw)

    def test_changed_last_source_stops_before_first_call(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            suite = manifest()
            (root / "freeze.json").write_bytes(b"lock")
            raw = encode(suite)
            (root / "inputs.json").write_bytes(raw)
            for c in suite["cases"]:
                directory = root / c["id"]
                directory.mkdir()
                entry = c["entry"]
                (directory / entry).write_bytes((SPECS / entry).read_bytes())
            (directory / entry).write_bytes((SPECS / "lost_update.spock").read_bytes())
            with patch("blind.check_lock"), patch("blind.invoke") as process:
                with self.assertRaisesRegex(ValueError, "source hash mismatch"):
                    capture(root, root, digest(raw), root / "output")
                process.assert_not_called()
                self.assertFalse((root / "output").exists())

    def test_public_only(self):
        suite = manifest()
        raw = encode(suite)
        self.assertEqual(public(raw, digest(raw)), suite)
        with self.assertRaisesRegex(ValueError, "changed public"):
            public(raw + b" ", digest(raw))

    def test_refuse_short_duplicate_escaping_or_unblinded_suite(self):
        original = manifest()
        for problem in ("short", "duplicate", "selection", "escape", "answer", "hash", "family"):
            suite = deepcopy(original)
            cases = suite["cases"]
            if problem == "short":
                cases.pop()
            elif problem == "duplicate":
                cases[0]["id"] = cases[1]["id"]
            elif problem == "selection":
                cases[1] = dict(cases[0], id=cases[1]["id"])
            elif problem == "escape":
                cases[0]["files"]["../outside.spock"] = "0" * 64
            elif problem == "answer":
                cases[1]["verdict"] = "safe"
            elif problem == "hash":
                suite["answers_sha256"] = "g" * 64
            else:
                cases[0]["carrier"] = "RM"
            raw = encode(suite)
            with self.subTest(problem=problem), self.assertRaises(ValueError):
                public(raw, digest(raw))


def rehearse(installation: Path, previous: Path, root: Path, revision: str = "") -> None:
    """Use historical expectations. Feature labels are synthetic, no G3 credit."""
    inventory = decode((previous / "inventory.json").read_bytes())
    suite = manifest()
    suite["freeze_sha256"] = freeze(installation, revision or inventory["revision"], root / "freeze.json")
    ledger = [json.loads(line) for line in (previous / "results.jsonl").read_bytes().splitlines()]
    by_model = {(Path(row["entry"]).name, row["model"]): (i, row)
                for i, row in enumerate(ledger, 1)}
    answers = []
    for case in suite["cases"]:
        folder = root / case["id"]
        folder.mkdir()
        entry = case["entry"]
        (folder / entry).write_bytes((SPECS / entry).read_bytes())
        index, row = by_model[entry, case["model"]]
        report = json.loads((previous / f"{index:02}.stdout").read_bytes())["evidence"]
        answer = dict(id=case["id"], verdict=row["status"], features=[],
                      invariants=[r["subject"]["key"]["name"] for r in report["claims"]])
        if row["status"] == "violation":
            answer["occurrence"] = report["conclusion"]["key"]["occurrence"]
        answers.append(answer)
    answers[0]["features"] = ["concurrency", "collections", "generics", "multiple_starts",
                               "conversions", "generated"]
    suite["answers_sha256"] = digest(encode(answers))
    raw = encode(suite)
    (root / "inputs.json").write_bytes(raw)
    key = root / "answers.json"

    def replay(args: list[str], source: Path, work: Path) -> dict:
        require(not key.exists() and args[-1] == "--experimental-certify", "answer leak or pinned strategy")
        index, old = by_model[Path(args[2]).name, args[4]]
        require(Path(args[2]).parent == source, "wrong source directory")
        record = dict(command=args, exit=old["exit"], wall_ns=1, peak_bytes=1)
        for stream in ("stdout", "stderr"):
            data = (previous / f"{index:02}.{stream}").read_bytes()
            (work / stream).write_bytes(data)
            record[stream] = digest(data)
        return record

    archive = root / "archive"
    if revision:
        seal = capture(installation, root, digest(raw), archive)
    else:
        with patch("blind.invoke", replay):
            seal = capture(installation, root, digest(raw), archive)
    with unittest.TestCase().assertRaisesRegex(ValueError, "changed capture index"):
        score(installation, archive, "0" * 64, key, root / "unsealed")
    key.write_bytes(encode(answers))
    valid = root / "valid"
    totals = score(installation, archive, seal, key, valid)
    require(totals["cases"] == totals["matched"] == 10, "lost historical evidence")
    if revision:
        suite, lock, records = retained(installation, archive, seal)
        review(installation, archive, seal, root / "review", suite, lock["tools"], records)
        retained(installation, archive, seal)
        print("Installed smoke test only. No blind credit or independent review.")
        return
    for stem, kind in (("lost_update", "closure"), ("hanoi", "failure")):
        packet = decode((valid / (stem + ".packet.json")).read_bytes())
        bad = damage(packet)
        require(bad["surface"] == packet["request"]["surface"] and
                bad["evidence"][kind] != packet["artifact"]["evidence"][kind], "wrong mutation")
    key.write_bytes(encode(answers[::-1]))
    with unittest.TestCase().assertRaisesRegex(ValueError, "answer commitment"):
        score(installation, archive, seal, key, root / "bad-key")
    key.write_bytes(encode(answers))
    target = archive / "cases" / "lost_update" / "stdout"
    row = json.loads(target.read_bytes())
    row["artifact"]["evidence"]["closure"]["states"].pop()
    target.write_bytes(encode(row))
    with unittest.TestCase().assertRaisesRegex(ValueError, "changed stdout"):
        score(installation, archive, seal, key, root / "bad-output")
    # Even an updated index and new outer seal cannot repair a stale packet receipt.
    index = decode((archive / "capture.json").read_bytes())
    next(r for r in index["runs"] if r["id"] == "lost_update")["stdout"] = digest(target.read_bytes())
    (archive / "capture.json").write_bytes(encode(index))
    wrong = score(installation, archive, digest(encode(index)), key, root / "bad-packet")
    require(wrong["cases"] == 10 and wrong["matched"] == 9 and wrong["outcomes"]["invalid_report"] == 1,
            "corrupted packet credited or sibling dropped")
    print("Historical controls passed. No blind cases or new certifications.")


if __name__ == "__main__":
    if sys.argv[1:2] == ["smoke"]:
        _, _, installation, revision, historical, output = sys.argv
        destination = Path(output).resolve()
        destination.mkdir(mode=0o700)
        rehearse(Path(installation).resolve(), Path(historical).resolve(), destination, revision)
    elif sys.argv[1:2] == ["rehearse"]:
        with TemporaryDirectory(dir="/private/tmp") as tmp:
            rehearse(Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve(), Path(tmp).resolve())
    else:
        unittest.main()
