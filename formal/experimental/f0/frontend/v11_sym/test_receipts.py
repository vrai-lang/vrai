"""Controls of the receipts: what must miss, what must be refused, and what a group does at the memory limit.

Real Lean and the real `Model` of prove.py, over a library with one small checker instead of this lane's.
Only GitHub's signature has a double, because a run on main has to make a real one.
"""
import functools
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import prove
from receipts import CacheError, Receipts, Trust, cache_build

CHECKER = """import Lean
open Lean Elab Term

macro "kernel_rfl%" : term => `(by decide)

/-- The number in a file, as a term. -/
elab "number% " path:str : term => do
  let some n := (← IO.FS.readFile path.getString).trimAscii.toString.toNat? | throwError "no number"
  return mkNatLit n

inductive Tree | leaf (n : Nat) | node (l r : Tree)

partial def big (depth place : Nat) : Lean.Expr :=
  if depth = 0 then mkApp (mkConst ``Tree.leaf) (mkRawNatLit place)
  else mkApp2 (mkConst ``Tree.node) (big (depth - 1) (2 * place)) (big (depth - 1) (2 * place + 1))

/-- A large term without shared parts, which the environment keeps. -/
elab "big% " depth:num place:num : term => return big depth.getNat place.getNat

def known : Tree → Bool | _ => true

namespace F0.V11.Sym
def below (limit n : Nat) : Bool := Nat.ble n limit
end F0.V11.Sym
namespace F0.V11.Loads
end F0.V11.Loads
namespace SourceStatementV11
end SourceStatementV11
"""
DATA = f'import Checker\n{prove.HEADER}\ndef limit : Nat := number% "cert.json"\n'
CLAIMS = [f"below limit {n}" for n in range(3)]
LEAN = cache_build.resolve_lean()


class ReceiptControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.root = Path(tempfile.mkdtemp(prefix="vrai-receipts-")).resolve()
        # Every strict run reads the whole toolchain, 1.8 GB. Once is enough here.
        whole = cache_build.toolchain_sha256
        digest = functools.cache(lambda lean: whole(lean))
        cls.patch = mock.patch.object(cache_build, "toolchain_sha256", lambda lean, memo_dir=None: digest(lean))
        cls.patch.start()
        cls.build = cls.library("build", CHECKER)

    @classmethod
    def tearDownClass(cls) -> None:
        cls.patch.stop()
        shutil.rmtree(cls.root)

    @classmethod
    def library(cls, name: str, text: str, lean: Path = LEAN, trust: str = "off") -> Path:
        source = cls.root / f"{name}-src"
        source.mkdir()
        (source / "Checker.lean").write_text(text)
        cache_build.build_layer(out=cls.root / name, layer="base", lean=lean, goals=["Checker"], verbose=False,
                                extra_dirs=[str(source)], cache_dir=cls.root / f"{name}-cache", trust=Trust(trust))
        return cls.root / name

    def setUp(self) -> None:
        self.work = Path(tempfile.mkdtemp(dir=self.root))
        self.cache = self.work / "cache"
        self.count = 0

    def prove(self, trust: Trust | None = None, cert: str = "5", build: Path | None = None, lean: Path = LEAN,
              claims: list[str] = CLAIMS, each: int = 8) -> tuple[prove.Model, dict[str, str]]:
        """Prove the claims over this certificate. Returns how each module was come by."""
        self.count += 1
        out = self.work / f"out{self.count}"
        out.mkdir()
        receipts = Receipts(build or self.build, lean, trust or Trust("lane"), self.cache)
        row = dict(entry="toy.spock", model="toy", exclusions="-", constraints="-", states="-", each=str(each))
        model = prove.Model(row, dict(build=build or self.build, out=out, lean=lean, receipts=receipts))
        (model.dir / "cert.json").write_text(cert)
        model.module("Data", DATA)
        model.theorems("step", claims)
        imports = model.imports()
        model.module("Proof", f"{imports}{prove.HEADER}\ntheorem result : below limit 0 = true := step0\n")
        lines = (line.split("\t") for line in (model.dir / "receipts.tsv").read_text().splitlines())
        return model, {name: how for name, how, *_ in lines}

    def entries(self) -> dict[str, dict]:
        return {p.name: json.loads((p / "meta.json").read_text()) for p in self.cache.iterdir()
                if cache_build.KEY_RE.fullmatch(p.name)}

    ALL_PROVED = {"Data": "proved", "Step0": "proved", "Proof": "proved"}
    ALL_REUSED = {"Data": "proved", "Step0": "reused", "Proof": "reused"}

    def test_the_same_inputs_are_reused_byte_for_byte(self) -> None:
        first, how = self.prove()
        self.assertEqual(how, self.ALL_PROVED)
        second, how = self.prove()
        self.assertEqual(how, self.ALL_REUSED)
        for name in ("Step0.olean", "Proof.olean"):
            self.assertEqual((first.dir / name).read_bytes(), (second.dir / name).read_bytes())

    def test_a_changed_certificate_misses(self) -> None:
        self.prove()
        self.assertEqual(self.prove(cert="6")[1], self.ALL_PROVED)
        # One that is too small must fail, whatever receipts there are.
        with self.assertRaisesRegex(RuntimeError, "Step0"):
            self.prove(cert="1")

    def test_a_changed_checker_misses(self) -> None:
        self.prove()
        other = self.library("commented", CHECKER + "-- no change of meaning\n")
        self.assertEqual(self.prove(build=other)[1], self.ALL_PROVED)
        strict = self.library("strict", CHECKER.replace("Nat.ble n limit", "Nat.ble n limit && false"))
        with self.assertRaisesRegex(RuntimeError, "Step0"):
            self.prove(build=strict)

    def test_a_changed_compiler_misses(self) -> None:
        self.prove()
        clone = self.root / "toolchain"
        clone.mkdir()
        copy = ["cp", "-cR"] if sys.platform == "darwin" else ["cp", "-R", "--reflink=auto"]
        for part in ("bin", "lib"):
            subprocess.run([*copy, LEAN.parent.parent / part, clone / part], check=True)
        lean = clone / "bin/lean"
        # A module that no proof loads, so that this compiler still runs. The launcher does not change.
        with (clone / "lib/lean/LeanChecker.olean").open("ab") as f:
            f.write(b"x")
        self.assertEqual(cache_build.sha256_file(lean), cache_build.sha256_file(LEAN))
        self.assertNotEqual(cache_build.toolchain_sha256(lean), cache_build.toolchain_sha256(LEAN))
        with self.assertRaisesRegex(CacheError, "another compiler"):
            self.prove(lean=lean)
        self.assertEqual(self.prove(lean=lean, build=self.library("other-lean", CHECKER, lean))[1], self.ALL_PROVED)

    def test_changed_flags_miss(self) -> None:
        self.prove()
        old, prove.MEMORY = prove.MEMORY, prove.MEMORY + 1
        try:
            self.assertEqual(self.prove()[1], self.ALL_PROVED)
        finally:
            prove.MEMORY = old

    def test_an_input_outside_the_key_is_an_error(self) -> None:
        model, _ = self.prove()
        (model.dir / "notes.txt").write_text("7")
        with self.assertRaisesRegex(RuntimeError, "notes.txt"):
            model.module("Sly", 'import Checker\ndef sly : Nat := number% "notes.txt"\n')
        with self.assertRaisesRegex(CacheError, "which has no key"):
            model.module("Stray", "import Nowhere\n")

    def test_merge_refuses_a_receipt_that_main_did_not_write(self) -> None:
        fresh = self.library("fresh", CHECKER, trust="fresh")
        with self.assertRaisesRegex(CacheError, "does not do for merge"):
            self.prove(Trust("merge"), build=self.library("lane", CHECKER, trust="lane"))
        self.prove(build=fresh)
        foreign = Trust("merge", {"0" * 64: "0" * 64})
        model, how = self.prove(foreign, build=fresh)
        self.assertEqual(how, self.ALL_PROVED)
        self.assertEqual(model.receipts.refused, ["Step0", "Proof"])

    def test_merge_refuses_a_forged_receipt_and_takes_a_vouched_one(self) -> None:
        fresh = self.library("fresh2", CHECKER, trust="fresh")
        self.prove(Trust("fresh"), build=fresh)
        manifest = self.work / "manifest.json"
        cache_build.write_manifest(self.cache, manifest)
        vouched = cache_build.merge_trust(manifest, attested=lambda path: None)
        self.assertEqual(self.prove(vouched, build=fresh)[1], self.ALL_REUSED)
        # Another .olean under the right key, with metadata that agrees. A lane takes it, a merge must not.
        key = next(k for k, meta in self.entries().items() if meta["module"] == "Step0")
        entry = self.cache / key
        olean = (entry / "module.olean").read_bytes() + b"x"
        (entry / "module.olean").write_bytes(olean)
        with self.assertRaisesRegex(CacheError, "digest mismatch"):
            self.prove(build=fresh)
        meta = json.loads((entry / "meta.json").read_text())
        meta["olean_sha256"] = cache_build.sha256_file(entry / "module.olean")
        (entry / "meta.json").write_text(json.dumps(meta))
        self.assertEqual(self.prove(build=fresh)[1]["Step0"], "reused")
        model, how = self.prove(vouched, build=fresh)
        self.assertEqual((how["Step0"], model.receipts.refused), ("proved", ["Step0"]))
        with self.assertRaisesRegex(CacheError, "is not what this run built"):
            self.prove(Trust("fresh"), build=fresh)

    def test_a_merge_build_takes_only_vouched_library_modules(self) -> None:
        def built(name: str, trust: Trust) -> cache_build.BuildSummary:
            return cache_build.build_layer(out=self.work / name, layer="base", lean=LEAN, goals=["Checker"], trust=trust,
                                           extra_dirs=[str(self.root / "build-src")], cache_dir=self.cache, verbose=False)

        self.assertEqual(built("one", Trust("lane")).misses, 1)
        foreign = built("two", Trust("merge"))
        self.assertEqual((foreign.hits, foreign.misses, foreign.refused), (0, 1, 1))
        manifest = self.work / "manifest.json"
        self.assertEqual(cache_build.write_manifest(self.cache, manifest), 1)
        vouched = cache_build.merge_trust(manifest, attested=lambda path: None)
        self.assertEqual(built("three", vouched).hits, 1)

    @unittest.skipUnless(shutil.which("gh"), "needs gh")
    def test_a_manifest_without_provenance_is_refused(self) -> None:
        manifest = self.work / "manifest.json"
        manifest.write_text(json.dumps(dict(schema=cache_build.CACHE_SCHEMA, entries={})))
        with self.assertRaisesRegex(CacheError, "no provenance"):
            cache_build.merge_trust(manifest)

    def test_fresh_and_off_read_nothing(self) -> None:
        self.prove()
        self.assertEqual(self.prove(Trust("off"))[1], self.ALL_PROVED)
        fresh = self.library("fresh3", CHECKER, trust="fresh")
        self.assertEqual(self.prove(Trust("fresh"), build=fresh)[1], self.ALL_PROVED)

    def test_ci_must_ask_for_trust(self) -> None:
        old = {k: os.environ.pop(k, None) for k in ("CI", "RECEIPTS", "RECEIPTS_MANIFEST")}
        try:
            self.assertEqual(prove.asked_trust().mode, "lane")
            os.environ["CI"] = "true"
            self.assertEqual(prove.asked_trust().mode, "off")
            os.environ["RECEIPTS"] = "merge"
            with self.assertRaisesRegex(CacheError, "needs the manifest"):
                prove.asked_trust()
        finally:
            for k, v in old.items():
                os.environ.pop(k, None)
                if v is not None:
                    os.environ[k] = v

    def test_a_group_at_the_memory_limit_goes_piece_by_piece(self) -> None:
        claims = [f"known (big% 16 {n})" for n in range(6)]
        # Importing Lean takes about 1,030 MB, one piece 1,140 in all, and the six together about 1,480.
        old, prove.MEMORY = prove.MEMORY, 1250
        try:
            model, how = self.prove(claims=[*claims], each=6)
            alone = {f"Step0Alone{i}" for i in range(6)}
            self.assertEqual({k for k in how if k.startswith("Step")}, alone)
            # The group made no part of the proof, so its peak is not the proof's.
            self.assertEqual(model.peak, max(peak for name, (_, peak) in model.costs.items() if name != "Step0"))
            self.assertGreater(model.costs["Step0"][1], model.peak)
            # The next run does not try the group again.
            model, how = self.prove(claims=[*claims], each=6)
            self.assertEqual({how[k] for k in alone}, {"reused"})
            self.assertNotIn("Step0\t", (model.dir / "stages.tsv").read_text())
            with self.assertRaises(prove.OverMemory):
                self.prove(claims=["known (big% 20 0)"])
        finally:
            prove.MEMORY = old


class Grouping(unittest.TestCase):
    def test_light_neighbors_share_a_process_and_heavy_ones_do_not(self) -> None:
        third = prove.GROUP // 3
        self.assertEqual(prove.grouped([third] * 4, 1), [range(0, 3), range(3, 4)])
        self.assertEqual(prove.grouped([prove.GROUP + 1, 1, prove.GROUP], 1), [range(0, 1), range(1, 2), range(2, 3)])

    def test_never_more_processes_than_a_count_alone_would_make(self) -> None:
        self.assertEqual(prove.grouped([prove.GROUP] * 5, 2), [range(0, 2), range(2, 4), range(4, 5)])
        self.assertEqual(prove.grouped([], 8), [])

    def test_weights_follow_the_theorems(self) -> None:
        groups = [[7, [1, [2, 3], 4]], [[8, 9], []]]
        ranges = [[0, [1, [[0, 1], [1, 3]]]], [1, [2, [[0, 3]]]]]
        self.assertEqual(prove.piece_weights([0], groups, ranges), [3, 6, 4])
        self.assertEqual(prove.piece_weights([5, [6]], [], [[0, [0, [[0, 0]]]]]), [4])


if __name__ == "__main__":
    unittest.main(verbosity=2)
