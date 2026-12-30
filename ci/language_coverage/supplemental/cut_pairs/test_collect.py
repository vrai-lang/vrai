"""Synthetic packet contracts only. The temporary checkout has no real producers."""
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import collect
from collect import EMPTY, FAIR, STATE, MANIFEST, PINS, encode


def hashed(raw: bytes) -> str:
    return sha256(raw).hexdigest()


def empty_side(model: str, request: str, bad: bool) -> dict:
    target = dict(kind="empty_init", name=None)
    grade = dict(position=2, expected=target, actual=target if bad else dict(kind="ok", name=None),
                 matched=bad, setting=None, occurrence=None)
    proof = dict(statement="GradeStatementV11.Claim", request=request, slot=None, grade=grade)
    result = dict(status="unverified") if bad else dict(status="verified-projected", receipt=dict(request=request))
    answer = dict(model=model, result=result)
    raw = dict(code=15 if bad else 0, answer=answer)
    graded = dict(raw, answer=dict(answer, test_grade=proof))
    return dict(raw=raw, raw_second=deepcopy(raw), graded=graded, graded_first=deepcopy(graded))


def fair_side(model: str, request: str, bad: bool) -> dict:
    receipt = dict(model=model, request=request)
    if bad:
        receipt.update(prefix=[{"n": 0}, {"n": 2}], at=1, lasso=dict(states=[{"n": 0}, {"n": 2}], back=None))
    result = dict(status="refuted" if bad else "verified-full", receipt=receipt, ordinary=dict(seconds=0.25))
    return dict(installed=dict(report=dict(model=model, result=result)), attempt=dict(model=model, request=request))


def state_side(model: str, request: str, bad: bool, files: dict) -> dict:
    occurrence = dict(position=1, index=0, name="positive")
    case = dict(request=request, files=files, occurrences=[occurrence], command=["never-execute"])
    if bad:
        case["precondition"] = dict(statement="StatefulAssumptionStatementV11.Claim", model=model,
                                    request=request, assumptions=[dict(occurrence, function=0)], **occurrence)
        result = dict(status="unverified", scope={}, reason="assumption 0 is false")
    else:
        result = dict(status="verified-full", receipt=dict(statement="SourceStatementV11.Claim", request=request))
    case["installed"] = [15 if bad else 0, dict(model=model, result=result)]
    return case


def receipt(side: dict) -> dict:
    return side["installed"]["report"]["result"]["receipt"]


def pins(packet: dict) -> dict:
    return dict(revision=packet["revision"], sha256=hashed(encode(packet)), tools=packet["tools"],
                requests={k: receipt(v)["request"] for k, v in packet["sides"].items()})


def stable(packet: dict) -> bytes:
    # Only the stand-in for the external fair recipe sees these fresh results.
    for side in packet["sides"].values():
        if receipt(side).pop("request") != side["attempt"].pop("request"):
            raise ValueError("audit mismatch")
        del side["installed"]["report"]["result"]["ordinary"]["seconds"]
    return encode(packet)


# Real just argument boundaries, with fixture files in the parent of the Git
# checkout. cmp models the two producers that require exact fresh results.
PAIR_RECIPE = """
@collect revision:
    test "{{revision}}" = "$(git rev-parse HEAD)"
    cat "$FIXTURES/NAME.json"

@verify revision packet:
    test "{{revision}}" = "$(git rev-parse HEAD)"
    cmp -s {{quote(packet)}} "$FIXTURES/NAME.fresh"
"""
FAIR_RECIPE = """
@collect revision pins:
    test "{{revision}}" = "$(git rev-parse HEAD)"
    cp "$FIXTURES/fair_past.pins.json" {{quote(pins)}}
    cat "$FIXTURES/fair_past.json"

@verify revision packet pins:
    test "{{revision}}" = "$(git rev-parse HEAD)"
    cmp -s {{quote(pins)}} "$FIXTURES/fair_past.pins.json"
    "$TEST_PYTHON" -B "$FAIR_STUB" --compare {{quote(packet)}} "$FIXTURES/fair_past.fresh"
"""


class Contracts(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.home = Path(temp.name).resolve()
        self.root = self.home / "source"
        self.output = self.home / "pair evidence"
        self.root.mkdir()
        env = patch.dict(os.environ, FIXTURES=str(self.home), FAIR_STUB=str(Path(__file__).resolve()),
                         TEST_PYTHON=sys.executable)
        env.start()
        self.addCleanup(env.stop)
        for producer in collect.PRODUCERS:
            source = self.root / producer.source
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_text(producer.source)
            folder = self.root / collect.SUPPLEMENTAL / producer.folder
            folder.mkdir(parents=True)
            recipe = FAIR_RECIPE if producer == FAIR else PAIR_RECIPE.replace("NAME", producer.folder)
            (folder / "justfile").write_text(recipe)
        self.git("init", "-q")
        self.git("add", ".")
        self.git("-c", "user.name=Fixture", "-c", "user.email=test@example.invalid", "commit", "-qm", "fixture")
        self.revision = self.git("rev-parse", "HEAD")
        self.tree = self.git("rev-parse", "HEAD^{tree}")
        self.empty, self.fair, self.state = [self.fixture(p) for p in collect.PRODUCERS]
        for producer, packet in zip(collect.PRODUCERS, (self.empty, self.fair, self.state)):
            self.save(producer, packet)
            fresh = deepcopy(packet)
            if producer == FAIR:
                for model, side in fresh["sides"].items():
                    side["attempt"]["request"] = receipt(side)["request"] = hashed(("new " + model).encode())
                    side["installed"]["report"]["result"]["ordinary"]["seconds"] = 0.75
            (self.home / (producer.folder + ".fresh")).write_bytes(encode(fresh))

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

    def fixture(self, producer):
        tools = {key: hashed((producer.folder + key).encode()) for key in producer.tools}
        packet = dict(revision=self.revision, tools=tools, profile=collect.PROFILE)
        source = producer.source
        files = {source: hashed((self.root / source).read_bytes())}
        sides = {}
        for i, model in enumerate(producer.models):
            args = (model, hashed(model.encode()), bool(i))
            if producer == STATE:
                sides[model] = state_side(*args, files)
            else:
                sides[model] = (fair_side if producer == FAIR else empty_side)(*args)
        if producer == STATE:
            return dict(packet, id="setting.assumptions", diagnostic="precondition", tree=self.tree,
                        entry=source, cases=sides)
        if producer == FAIR:
            packet["profile"] = ["experimental-ghost-carriers"]
        return dict(packet, diagnostic=producer.diagnostic, source=source, sha256=files[source], imports={}, sides=sides)

    def save(self, producer, packet):
        (self.home / producer.packet).write_bytes(encode(packet))
        if producer == FAIR:
            (self.home / PINS).write_bytes(encode(pins(packet)))

    def collect(self):
        return collect.run(self.root, self.revision, self.output)

    def reject(self, producer, packet, reason):
        self.save(producer, packet)
        with self.assertRaisesRegex(ValueError, reason):
            collect.describe(self.root, self.revision, self.tree, self.home, producer)

    def test_round_trip_with_different_fresh_fair_requests(self):
        digest = self.collect()
        raw = (self.output / MANIFEST).read_bytes()
        self.assertEqual(hashed(raw), digest)
        records = json.loads(raw)["producers"]
        self.assertEqual(set(records), {"expect.empty_init", "past.fair", "setting.assumptions"})
        self.assertEqual(len({r for row in records.values() for r in row["requests"].values()}), 6)
        for producer in collect.PRODUCERS:
            record = records[producer.diagnostic]
            self.assertEqual(record["inputs"], {producer.source: hashed((self.root / producer.source).read_bytes())})
            for name, value in record["outputs"].items():
                self.assertEqual(hashed((self.home / name).read_bytes()), value)
        self.assertNotEqual(records[EMPTY.diagnostic]["tools"]["lean"], records[FAIR.diagnostic]["tools"]["lean"])
        self.assertEqual((self.output / PINS).read_bytes(), (self.home / PINS).read_bytes())
        self.assertEqual(collect.run(self.root, self.revision, self.output, digest), digest)

    def test_missing_duplicate_and_crossed_sides(self):
        for producer, packet in zip(collect.PRODUCERS, (self.empty, self.fair, self.state)):
            key = "cases" if producer == STATE else "sides"
            good, bad = producer.models
            sides = packet[key]
            with self.subTest(producer=producer.folder):
                missing = dict(packet, **{key: {bad: sides[bad]}})
                (self.home / producer.packet).write_bytes(encode(missing))
                with self.assertRaisesRegex(ValueError, "expected both"):
                    collect.describe(self.root, self.revision, self.tree, self.home, producer)
                duplicate = encode(packet).replace(f'"{good}":'.encode(), f'"{good}":null,"{good}":'.encode(), 1)
                (self.home / producer.packet).write_bytes(duplicate)
                with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
                    collect.describe(self.root, self.revision, self.tree, self.home, producer)
                self.reject(producer, dict(packet, **{key: {good: sides[bad], bad: sides[bad]}}), "wrong|grade")

    def test_crossed_revision_tree_and_producer(self):
        for producer, packet in zip(collect.PRODUCERS, (self.empty, self.fair, self.state)):
            self.reject(producer, dict(packet, revision="b" * 40), "crossed revision")
        self.reject(STATE, dict(self.state, tree="c" * 40), "wrong precondition input")
        self.reject(STATE, dict(self.state, id=EMPTY.diagnostic), "wrong precondition input")
        self.reject(EMPTY, dict(self.empty, diagnostic=FAIR.diagnostic), "wrong pair input")

    def test_profile_tools_and_source_pins(self):
        self.reject(EMPTY, dict(self.empty, sha256="c" * 64), "wrong pair input")
        self.reject(FAIR, dict(self.fair, imports={"extra": "d" * 64}), "wrong pair input")
        self.reject(FAIR, dict(self.fair, profile=collect.PROFILE), "profile or tools")
        self.reject(EMPTY, dict(self.empty, tools=self.fair["tools"]), "profile or tools")
        self.reject(STATE, dict(self.state, tools=dict(self.state["tools"], lean="0" * 64)), "profile or tools")
        self.state["cases"]["admitted_bad"]["files"] = {}
        self.reject(STATE, self.state, "wrong state input")

    def test_reused_requests_with_consistent_pins(self):
        old = receipt(self.fair["sides"]["history_bad"])["request"]
        for other in (hashed(b"history_ok"), hashed(b"empty_bad"), hashed(b"admitted_ok")):
            changed = json.loads(encode(self.fair).replace(old.encode(), other.encode()))
            self.save(FAIR, changed)
            with self.subTest(request=other), self.assertRaisesRegex(ValueError, "reused request"):
                self.collect()
            self.assertFalse((self.output / MANIFEST).exists())
            self.output = self.home / other

    def test_stale_independent_fair_pins(self):
        for change in (dict(revision="a" * 40), dict(tools={}), dict(sha256="1" * 64), dict(requests={})):
            (self.home / PINS).write_bytes(encode(dict(pins(self.fair), **change)))
            with self.assertRaisesRegex(ValueError, "stale fair pins"):
                collect.describe(self.root, self.revision, self.tree, self.home, FAIR)
        self.fair["sides"]["history_ok"]["attempt"]["request"] = "e" * 64
        self.reject(FAIR, self.fair, "wrong fair audit")

    def test_empty_grade_exact_types_and_both_orders(self):
        for field, value in (("matched", 1), ("matched", False), ("position", 3), ("actual", None)):
            packet = deepcopy(self.empty)
            for name in ("graded", "graded_first"):
                packet["sides"]["empty_bad"][name]["answer"]["test_grade"]["grade"][field] = value
            self.reject(EMPTY, packet, "wrong empty grade")
        self.empty["sides"]["empty_bad"]["raw_second"]["code"] = 0
        self.reject(EMPTY, self.empty, "order changed")

    def test_no_promotion_of_raw_exit_15(self):
        for name in ("raw", "raw_second", "graded", "graded_first"):
            self.empty["sides"]["empty_bad"][name]["code"] = 0
        self.reject(EMPTY, self.empty, "raw verdict")
        bad = self.state["cases"]["admitted_bad"]
        for change in (dict(status="assumptions-refuted"), dict(receipt=bad["precondition"])):
            changed = deepcopy(self.state)
            changed["cases"]["admitted_bad"]["installed"][1]["result"].update(change)
            self.reject(STATE, changed, "not a state verdict")
        bad["installed"][0] = 15.0
        self.reject(STATE, self.state, "not a state verdict")

    def test_reordered_occurrence_even_if_rewritten_together(self):
        for key, value in (("index", 1), ("index", False), ("position", 2)):
            packet = deepcopy(self.state)
            bad = packet["cases"]["admitted_bad"]
            for item in (bad["occurrences"][0], bad["precondition"], bad["precondition"]["assumptions"][0]):
                item[key] = value
            self.reject(STATE, packet, "wrong precondition occurrence")
        self.state["cases"]["admitted_bad"]["precondition"]["assumptions"][0]["index"] = 1
        self.reject(STATE, self.state, "wrong precondition occurrence")

    def test_native_rejects_changed_lasso_even_with_refreshed_pins(self):
        receipt(self.fair["sides"]["history_bad"])["lasso"]["states"].append({"n": 2})
        self.save(FAIR, self.fair)
        with self.assertRaises(subprocess.CalledProcessError) as failure:
            self.collect()
        self.assertEqual(failure.exception.cmd[3], "verify")
        self.assertIn("fair_past", failure.exception.cmd[2])
        self.assertFalse((self.output / MANIFEST).exists())

    def test_verify_repeats_each_native_check(self):
        digest = self.collect()
        for producer in collect.PRODUCERS:
            fresh = self.home / (producer.folder + ".fresh")
            original = fresh.read_bytes()
            changed = json.loads(original)
            changed["unexpected"] = True
            fresh.write_bytes(encode(changed))
            with self.subTest(producer=producer.folder), self.assertRaises(subprocess.CalledProcessError) as failure:
                collect.run(self.root, self.revision, self.output, digest)
            self.assertIn(producer.folder, failure.exception.cmd[2])
            fresh.write_bytes(original)

    def test_manifest_required_complete_and_independently_pinned(self):
        digest = self.collect()
        path = self.output / MANIFEST
        partial = json.loads(path.read_bytes())
        del partial["producers"][STATE.diagnostic]
        path.write_bytes(encode(partial))
        with self.assertRaisesRegex(ValueError, "wrong manifest digest"):
            collect.run(self.root, self.revision, self.output, digest)
        with self.assertRaisesRegex(ValueError, "manifest differs"):
            collect.run(self.root, self.revision, self.output, hashed(path.read_bytes()))
        path.unlink()
        with self.assertRaisesRegex(ValueError, "missing"):
            collect.run(self.root, self.revision, self.output, digest)

    def test_changed_packet_bytes_or_missing_pins(self):
        digest = self.collect()
        path = self.output / EMPTY.packet
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "manifest differs"):
            collect.run(self.root, self.revision, self.output, digest)
        (self.output / PINS).unlink()
        with self.assertRaisesRegex(ValueError, "incomplete"):
            collect.run(self.root, self.revision, self.output, digest)

    def test_dirty_checkout_and_wrong_head(self):
        with self.assertRaisesRegex(ValueError, "wrong revision"):
            collect.run(self.root, "f" * 40, self.output)
        (self.root / "untracked").touch()
        with self.assertRaisesRegex(ValueError, "dirty checkout"):
            self.collect()
        self.assertFalse(self.output.exists())

    def test_output_outside_source_and_exclusive(self):
        link = self.home / "link"
        link.symlink_to(self.root, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "outside source"):
            collect.run(self.root, self.revision, link / "evidence")
        self.output.mkdir()
        with self.assertRaises(FileExistsError):
            self.collect()


if __name__ == "__main__":
    if sys.argv[1:2] == ["--compare"]:
        saved, fresh = [json.loads(Path(arg).read_bytes()) for arg in sys.argv[2:]]
        sys.exit(0 if stable(saved) == stable(fresh) else 1)
    print("Synthetic contracts only, optimization", sys.flags.optimize, flush=True)
    unittest.main()
