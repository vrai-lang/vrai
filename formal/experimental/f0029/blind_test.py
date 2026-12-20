"""Controls only. Use existing corpus selections, never write a challenge model."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

from tempfile import TemporaryDirectory
from unittest.mock import patch

from blind import capture, check_installation, check_lock, disclose, freeze, public, retained, score
from blind_evidence import Snapshot, damage, export, matches
from blind_regression import rerun, restore
from blind_review import review
from cohort_sources import ROOT, git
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
    def test_disclosed_rerun_keeps_inputs_and_key_but_replaces_old_evidence(self):
        with TemporaryDirectory() as tmp, patch("blind.installed_tools", return_value={}):
            work = Path(tmp).resolve()
            root = work / "archive"
            root.mkdir()
            installed = work / "proof-only"
            installed.mkdir()
            (installed / "driver.py").write_bytes(Path(__file__).with_name("driver.py").read_bytes())
            cases = examples()[:2]
            answers = [dict(id=c["id"], invariants=["State::inv"], verdict="safe") for c in cases]
            answers[1].update(verdict="inconclusive", phase="InductionAdvance")
            key = work / "key.json"
            key.write_bytes(encode(answers))
            old = b"disclosed freeze"
            suite = dict(manifest(), track="inductive", cases=cases, freeze_sha256=digest(old),
                         answers_sha256=digest(key.read_bytes()))
            (root / "inputs.json").write_bytes(encode(suite))
            (root / "freeze.json").write_bytes(old)
            index = encode(dict(inputs_sha256=digest(encode(suite)), freeze_sha256=digest(old)))
            (root / "capture.json").write_bytes(index)
            for c in cases:
                folder = root / "cases" / c["id"] / "source"
                folder.mkdir(parents=True)
                path = folder / c["entry"]
                path.write_bytes((SPECS / c["entry"]).read_bytes())
            with self.assertRaisesRegex(ValueError, "wrong historical capture"):
                restore(root, key, "inductive", "0" * 64, digest(old))
            with self.assertRaisesRegex(ValueError, "wrong track or freeze"):
                restore(root, key, "inductive", digest(index), digest(b"other round"))
            historical = restore(root, key, "inductive", digest(index), digest(old))
            key.write_bytes(encode(answers[::-1]))
            with self.assertRaisesRegex(ValueError, "answer commitment"):
                restore(root, key, "inductive", digest(index), digest(old))
            path.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "source hash mismatch"):
                restore(root, key, "inductive", digest(index), digest(old))

            # The only process boundary here is a failed installed CLI.
            def failed(args: list[str], source: Path, out: Path) -> dict:
                self.assertEqual(args[-1], "--experimental-certify")
                self.assertFalse((source / "answers.json").exists())
                (out / "stdout").write_bytes(b"")
                (out / "stderr").write_bytes(b"stopped")
                return dict(command=args, exit=2, wall_ns=1, peak_bytes=0,
                            stdout=digest(b""), stderr=digest(b"stopped"))

            pin = work / "lock.json"
            revision = git("rev-parse", "HEAD").decode().strip()
            published = freeze(work, revision, pin)
            output = work / "output"
            with patch("blind.invoke", failed):
                result = rerun(work, pin.read_bytes(), historical, output)
            self.assertEqual(result["outcomes"], {"process_failure": 2})
            self.assertEqual(result["matched"], 0)
            self.assertEqual(result["original_capture_sha256"], digest(index))
            self.assertEqual((output / "original-inputs.json").read_bytes(), encode(suite))
            self.assertEqual((output / "score/answers.json").read_bytes(), encode(answers))
            derived = decode((output / "capture/inputs.json").read_bytes())
            self.assertEqual(derived, dict(suite, freeze_sha256=published))

    def test_missing_control_packets_are_reported_without_credit(self):
        case = examples()[0]
        failure = encode(dict(exit=150, verdict="evidence_failure", error="missing selection",
                              policy="proof_only", requested_strategy="auto", attempts=[]))
        snapshot = Snapshot({"exit": 150}, {}, failure)
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for track in ("finite", "inductive", "parametric"):
                with self.subTest(track=track):
                    out = root / track
                    review(root, "a" * 64, out, dict(track=track, cases=[case]), {}, [snapshot])
                    result = decode((out / "review.json").read_bytes())
                    self.assertEqual(result["checks"], [dict(id=case["id"], status="evidence_failure",
                                                            reason="missing selection")])
                    self.assertEqual(result["failures"], [])
                    self.assertEqual(result["rejected"], [])
                    self.assertEqual(result["unavailable"], ["safe", "violation"] if track == "finite" else [])

    def test_freeze_binds_revisions_documents_and_harness(self):
        with TemporaryDirectory() as tmp, patch("blind.installed_tools", return_value={}):
            root = Path(tmp).resolve()
            directory = root / "proof-only"
            directory.mkdir()
            (directory / "driver.py").write_bytes(Path(__file__).with_name("driver.py").read_bytes())
            pin = root / "freeze.json"
            head = git("rev-parse", "HEAD").decode().strip()
            published = freeze(root, head, pin)
            lock = check_lock(root, pin.read_bytes(), dict(freeze_sha256=published), published)
            self.assertEqual(lock["revision"], head)
            self.assertEqual(lock["protocol_revision"], head)
            docs = ("docs/F0029-evidence-producing-elaboration.md", "docs/research/f0029-g3.md",
                    "docs/research/f0029-unified-driver.md")
            self.assertEqual(lock["documents"], {p: digest((ROOT / p).read_bytes()) for p in docs})
            for field in ("revision", "protocol_revision", "harness", *docs):
                altered = deepcopy(lock)
                if field in docs:
                    altered["documents"][field] = "0" * 64
                elif field == "harness":
                    altered[field] = "0" * 64
                else:
                    del altered[field]
                raw = encode(altered)
                with self.subTest(field=field), self.assertRaises(ValueError):
                    check_lock(root, raw, dict(freeze_sha256=digest(raw)), digest(raw))

    def test_coordinator_freeze_is_independent_of_submission(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            published = digest(b"coordinator")
            (root / "freeze.json").write_bytes(b"replacement")
            raw = encode(dict(manifest(), freeze_sha256=digest(b"replacement")))
            (root / "inputs.json").write_bytes(raw)
            with self.assertRaisesRegex(ValueError, "coordinator freeze mismatch"):
                capture(root, root, digest(raw), published, root / "output")
            self.assertFalse((root / "output").exists())

    def test_export_checks_snapshot_bytes_against_author_manifest(self):
        case = examples()[0]
        files = {case["entry"]: (SPECS / "channel.spock").read_bytes()}
        with self.assertRaisesRegex(ValueError, "author manifest"):
            export(SPECS, files, case, "0" * 64)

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
                    capture(root, root, digest(raw), suite["freeze_sha256"], root / "output")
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


def substitution(installation: Path, archive: Path, key: Path, original: bytes) -> None:
    """Seal two bad rows, then put good historical files back only after validation."""
    index = decode((archive / "capture.json").read_bytes())
    suite = decode((archive / "inputs.json").read_bytes())
    # lost_update already has a truncated closure with a stale receipt.
    stdout = archive / "cases/lost_update/stdout"
    source = archive / "cases/simple/source/simple.spock"
    good_source = source.read_bytes()
    source.write_bytes((SPECS / "channel.spock").read_bytes())
    next(c for c in suite["cases"] if c["id"] == "simple")["files"][source.name] = digest(source.read_bytes())
    (archive / "inputs.json").write_bytes(encode(suite))
    index["inputs_sha256"] = digest(encode(suite))
    (archive / "capture.json").write_bytes(encode(index))
    seal = digest(encode(index))
    suite, lock, records = retained(installation, archive, seal)

    def swap_after_validation(public_inputs: dict, answers: bytes) -> list[dict]:
        stdout.write_bytes(original)
        source.write_bytes(good_source)
        return disclose(public_inputs, answers)

    with patch("blind.disclose", swap_after_validation):
        scored = score(installation, archive, seal, key, archive.parent / "swapped")
    # Inspect which packets reach the verifier boundary, without running Lean.
    output = archive.parent / "review-swapped"
    with patch("blind_review.recheck") as verifier, patch("blind_review.reject"):
        with unittest.TestCase().assertRaisesRegex(ValueError, "review failures:"):
            review(installation, seal, output, suite, lock["tools"], records)
    failed = {r["id"] for r in decode((output / "review.json").read_bytes())["failures"]}
    rows = (archive.parent / "swapped/results.jsonl").read_bytes().splitlines()
    invalid = {row["id"] for row in map(json.loads, rows) if row["status"] == "invalid_report"}
    require(scored["matched"] == 8 and verifier.call_count == 8 and failed == invalid == {"lost_update", "simple"},
            f"substitution credited: matched {scored['matched']}, sent {verifier.call_count}, rejected {failed}")


def rehearse(installation: Path, previous: Path, root: Path, revision: str = "") -> None:
    """Use historical expectations. Feature labels are synthetic, no G3 credit."""
    inventory = decode((previous / "inventory.json").read_bytes())
    suite = manifest()
    published = freeze(installation, revision or inventory["revision"], root / "freeze.json")
    suite["freeze_sha256"] = published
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
        seal = capture(installation, root, digest(raw), published, archive)
    else:
        with patch("blind.invoke", replay):
            seal = capture(installation, root, digest(raw), published, archive)
    require(decode((archive / "capture.json").read_bytes())["freeze_sha256"] == published,
            "seal does not bind published freeze")
    with unittest.TestCase().assertRaisesRegex(ValueError, "changed capture index"):
        score(installation, archive, "0" * 64, key, root / "unsealed")
    key.write_bytes(encode(answers))
    valid = root / "valid"
    totals = score(installation, archive, seal, key, valid)
    require(totals["cases"] == totals["matched"] == 10, "lost historical evidence")
    if revision:
        suite, lock, records = retained(installation, archive, seal)
        review(installation, seal, root / "review", suite, lock["tools"], records)
        summary = decode((root / "review/review.json").read_bytes())
        require(not summary["unavailable"] and [r["kind"] for r in summary["rejected"]] ==
                ["safe", "violation"], "missing smoke corruption controls")
        check_installation(installation, lock)
        print("Installed smoke test only. No blind credit or independent review.")
        return
    # A missing sibling must neither suppress the available control nor
    # hide a failed rejection. Substitute only the external proof checks.
    suite, lock, records = retained(installation, archive, seal)
    for kind, other in (("safe", "violation"), ("violation", "safe")):
        index = next(i for i, answer in enumerate(answers) if answer["verdict"] == kind)
        case = suite["cases"][index]
        partial = dict(suite, cases=[case])
        out = root / ("only-" + kind)
        with patch("blind_review.recheck"), patch("blind_review.reject"):
            review(installation, seal, out, partial, lock["tools"], [records[index]])
        result = decode((out / "review.json").read_bytes())
        require(result["unavailable"] == [other] and
                result["rejected"] == [dict(id=case["id"], kind=kind)], "wrong partial controls")
        with patch("blind_review.recheck"), patch("blind_review.reject", side_effect=ValueError("accepted")):
            with unittest.TestCase().assertRaisesRegex(ValueError, "review failures:"):
                review(installation, seal, root / ("failed-" + kind), partial, lock["tools"], [records[index]])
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
    original = target.read_bytes()
    row = json.loads(original)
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
    substitution(installation, archive, key, original)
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
