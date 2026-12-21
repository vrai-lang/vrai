"""Controls for the B0 dependency audit: each fixture under Fixtures/ is built
against a build that has the legacy modules, audited, and its verdict
checked. Run with `dep_audit.py controls RUNNER LEGACY_PATH OUT`."""
from __future__ import annotations

import shutil
from dataclasses import dataclass
from pathlib import Path

import dep_audit as da

FIX = da.HERE / "Fixtures"
FORBID = ["Pipeline.Surface.Tr", "Pipeline.Surface.Verify"]
LEGACY_LIST = FIX / "legacy-m82.list"


@dataclass
class Control:
    name: str
    module: str
    root: str
    # Each must appear in some failure line; none means the run must pass.
    expect: list[str]


CONTROLS = [
    Control("direct use in the statement", "B0Fix.Direct", "B0Fix.Direct.direct",
            ["forbidden Pipeline.Surface.Tr.accept from Pipeline.Surface.Tr.Accept (kernel)"]),
    Control("legacy use only in a proof", "B0Fix.ProofOnly", "B0Fix.ProofOnly.proofOnly",
            ["forbidden Pipeline.Surface.Tr.accept from Pipeline.Surface.Tr.Accept (kernel): "
             "B0Fix.ProofOnly.proofOnly -> Pipeline.Surface.Tr.accept"]),
    Control("re-export", "B0Fix.ReExport", "B0Fix.ReExportUse.reExport",
            ["forbidden Pipeline.Surface.Tr.accept from Pipeline.Surface.Tr.Accept (kernel)"]),
    Control("abbrev wrapper", "B0Fix.Abbrev", "B0Fix.Abbrev.wrapped",
            ["forbidden Pipeline.Surface.Tr.accept from Pipeline.Surface.Tr.Accept (kernel): "
             "B0Fix.Abbrev.wrapped -> B0Fix.Abbrev.translate -> Pipeline.Surface.Tr.accept"]),
    Control("instance field", "B0Fix.Instance", "B0Fix.Instance.viaInstance",
            ["forbidden Pipeline.Surface.Tr.accept from Pipeline.Surface.Tr.Accept (kernel)"]),
    Control("implemented_by a legacy-using function", "B0Fix.Compiled", "B0Fix.Compiled.checked",
            ["forbidden Pipeline.Surface.Tr.accept from Pipeline.Surface.Tr.Accept (compiled): "
             "B0Fix.Compiled.checked -> B0Fix.Compiled.check -> B0Fix.Compiled.viaLegacy -> "
             "Pipeline.Surface.Tr.accept"]),
    Control("unused legacy import", "B0Fix.ImportOnly", "B0Fix.ImportOnly.importOnly",
            ["forbidden import Pipeline.Surface.Verify of B0Fix.ImportOnly.importOnly (import-only)"]),
    Control("copied and renamed legacy definition", "B0Fix.Copy", "B0Fix.Copy.copied",
            ["copy B0Fix.Copy.Tm.and of legacy Pipeline.Surface.Tr.Tm.and",
             "copy B0Fix.Copy.Tm of legacy Pipeline.Surface.Tr.Tm"]),
    Control("copied and renamed Verify definition", "B0Fix.VerifyCopy", "B0Fix.VerifyCopy.copied",
            ["copy B0Fix.VerifyCopy.Elaborates of legacy Pipeline.Surface.OfElab"]),
]

# Variants of B0Fix.Contract, each audited against the base variant's
# reviewed inventory. Each keeps a receipt that says `ok`.
VARIANTS = {
    "or_true": ["~ root\tB0Fix.Contract.contract"],
    "false_premise": ["~ root\tB0Fix.Contract.contract"],
    "def_weakened": ["~ root\tB0Fix.Contract.contract", "~ const\tB0Fix.Contract.Good"],
    "axiom": ["axiom B0Fix.Contract.contract is not allowed"],
    "sorry": ["axiom sorryAx is not allowed"],
    "copied": ["+ const\tB0Fix.Contract.Tm.and\tB0Fix.Contract", "copy B0Fix.Contract.Tm.and of legacy"],
}


def build(runner: Path, legacy_path: str, src: Path, dest: Path, strict: bool = True) -> list[str]:
    """Copy src (a directory with B0Fix/*.lean) to dest and compile every module."""
    shutil.copytree(src, dest)
    modules = []
    for f in sorted((dest / "B0Fix").glob("*.lean")):
        rel = f.relative_to(dest)
        da.run_lean(runner, f"{dest}:{legacy_path}", dest, str(rel), str(rel.with_suffix(".olean")),
                    strict=strict)
        modules.append(".".join(rel.with_suffix("").parts))
    return modules


def config(module: str, root: str, inventory: Path | None, legacy: bool = True) -> da.Config:
    return da.Config(imports=[module], roots=[root], forbid=FORBID,
                     legacy=FORBID if legacy else [],
                     axioms=list(da.DEFAULT_AXIOMS), inventory=inventory,
                     legacy_list=LEGACY_LIST if legacy else None)


def verdict(name: str, result: da.Result, expect: list[str]) -> bool:
    lines = result.failures + result.changes
    missing = [e for e in expect if not any(e in line for line in lines)]
    ok = (result.ok if not expect else not result.ok) and not missing
    print(f"{'ok  ' if ok else 'BAD '} {name}: {len(result.failures)} failures, "
          f"{len(result.changes)} changes" + (f"; missing {missing}" if missing else ""), flush=True)
    if not ok:
        for line in lines[:40]:
            print(f"      {line}")
    return ok


def refusal(name: str, runner: Path, lp: str, c: da.Config, out: Path, reason: str) -> bool:
    try:
        da.audit(runner, lp, c, out, False)
        refused = False
    except da.AuditError as e:
        refused = reason in str(e)
    print(f"{'ok  ' if refused else 'BAD '} {name}: refused={refused}", flush=True)
    return refused


def alias_controls(runner: Path, legacy_path: str, out: Path) -> bool:
    """Compare separate environments, with aliases first on one side, then the other."""
    dest = out / "alias"
    shutil.copytree(FIX / "alias", dest)
    lp = f"{dest}:{legacy_path}"
    for rel in ("LegacyFix/TypeAlias.lean", "B0Fix/TypeAlias.lean"):
        da.run_lean(runner, lp, dest, rel, str(Path(rel).with_suffix(".olean")))
    listed = out / "alias.list"
    listed.write_text("LegacyFix.TypeAlias\n")
    names = ["pair", "triple"]
    roots = [f"B0Fix.TypeAlias.{n}" for n in [*names, "different"]]
    c = da.Config(imports=["B0Fix.TypeAlias"], roots=roots, forbid=["LegacyFix"],
                  legacy=["LegacyFix"], axioms=list(da.DEFAULT_AXIOMS),
                  inventory=out / "alias.inventory", legacy_list=listed)
    result = da.audit(runner, lp, c, out / "alias-run", True)
    expected = {(f"B0Fix.TypeAlias.{n}", f"LegacyFix.TypeAlias.{n}") for n in names}
    good = verdict("type aliases on either side", result,
                   [f"copy {s} of legacy {l}" for s, l in sorted(expected)])
    if not set(roots) <= result.report.candidates or result.report.copies != expected:
        print(f"BAD alias candidates {set(roots) & result.report.candidates}, "
              f"copies {sorted(result.report.copies)}")
        return False
    return good


def derived_controls(runner: Path, legacy_path: str, out: Path) -> bool:
    """What Lean's stock deriving handlers generate for a fieldless
    enumeration, the `_sizeOf` function and the other constructions of every
    inductive, and a matcher, match the legacy stand-in's by construction and
    pass, each with an `exempt` line; copies of legacy functions still fail
    however they are written or tagged, each refused by one rebuild."""
    derived = out / "derived"
    shutil.copytree(FIX / "derived", derived)
    for rel in ("LegacyFix/Derived.lean", "B0Fix/Derived.lean", "B0Fix/DerivedOther.lean",
                "B0Fix/DerivedForge.lean"):
        da.run_lean(runner, f"{derived}:{legacy_path}", derived, rel, str(Path(rel).with_suffix(".olean")))
    listed = out / "derived.list"
    listed.write_text(LEGACY_LIST.read_text() + "LegacyFix.Derived\n")
    lp = f"{derived}:{legacy_path}"

    def cfg(root: str, inventory: Path | None) -> da.Config:
        c = config("B0Fix.Derived", root, inventory)
        c.forbid = c.legacy = [*FORBID, "LegacyFix"]
        c.legacy_list = listed
        return c
    first = da.audit(runner, lp, cfg("B0Fix.Derived.derived", out / "derived.inventory"),
                     out / "derived0", True)
    good = verdict("derived enumeration instances", first, [])
    # Each exemption is visible, with how it was rebuilt and the legacy match it hides.
    want = {
        "B0Fix.Derived.Pair.ofNat": ("derived", "B0Fix.Derived.Pair", "LegacyFix.Derived.Kind.ofNat"),
        "B0Fix.Derived.instDecidableEqPair":
            ("derived", "B0Fix.Derived.Pair", "LegacyFix.Derived.instDecidableEqKind"),
        "B0Fix.Derived.instBEqQuad.beq":
            ("derived", "B0Fix.Derived.Quad", "LegacyFix.Derived.instBEqRole.beq"),
        "B0Fix.Derived.Quad._sizeOf_1": ("sizeOf", "B0Fix.Derived.Quad.rec", "LegacyFix.Derived.Role._sizeOf_1"),
        "B0Fix.Derived.Quad.ctorIdx": ("construction", "B0Fix.Derived.Quad", "LegacyFix.Derived.Role.ctorIdx"),
        "B0Fix.Derived.Quad.casesOn":
            ("construction", "B0Fix.Derived.Quad", "LegacyFix.Derived.Role.casesOn,LegacyFix.Derived.Role.recOn"),
        "B0Fix.Derived.Quad.pick.match_1":
            ("matcher", "B0Fix.Derived.Quad.pick", "Pipeline.Surface.Tr.trTemp.match_10"),
    }
    missing = {n: e for n, e in want.items() if first.report.exempt.get(n) != e}
    print(f"{'ok  ' if not missing else 'BAD '} derived exemptions are listed: "
          f"{len(first.report.exempt)} exempt" + (f"; missing {missing} in {first.report.exempt}" if missing else ""),
          flush=True)
    good &= not missing
    hand = da.audit(runner, lp, cfg("B0Fix.Derived.handCopy", None), out / "derived1", False)
    kept = "B0Fix.Derived.Quad.match_88" not in hand.report.exempt
    print(f"{'ok  ' if kept else 'BAD '} a matcher of another value is not exempt: {kept}", flush=True)
    good &= kept
    good &= verdict("copies on an enumeration, however written", hand,
                    ["copy B0Fix.Derived.Quad.same of legacy LegacyFix.Derived.instBEqRole.beq",
                     "copy B0Fix.Derived.Quad.rank of legacy LegacyFix.Derived.Role.rank",
                     "copy _private.B0Fix.Derived.0.B0Fix.Derived.Quad.hidden of legacy "
                     "LegacyFix.Derived.Role.rank",
                     "copy B0Fix.Derived.Quad.weight of legacy "
                     "_private.LegacyFix.Derived.0.LegacyFix.Derived.Role.weight",
                     "copy B0Fix.Derived.Quad.viaElab of legacy LegacyFix.Derived.Role.rank",
                     "copy B0Fix.Derived.Quad.tagged of legacy LegacyFix.Derived.Role.rank",
                     "copy B0Fix.Derived.Quint.rank of legacy LegacyFix.Derived.Role.rank",
                     "copy B0Fix.Derived.Quint.bump of legacy LegacyFix.Derived.Role.bump",
                     # One recursor, as a `_sizeOf` function has: only the sizeOf rebuild refuses it.
                     "copy B0Fix.Derived.Quad.viaRec of legacy LegacyFix.Derived.Role.viaRec",
                     # Names Lean leaves free for a `Prop` inductive.
                     "copy B0Fix.Derived.PQ.ctorIdx of legacy LegacyFix.Derived.Role.rank",
                     "copy B0Fix.Derived.PQ.noConfusionType of legacy LegacyFix.Derived.Role.rank",
                     # A name Lean leaves free with `genCtorIdx` off: only the fingerprint refuses it.
                     "copy B0Fix.Derived.Tri.ctorIdx of legacy LegacyFix.Derived.Role.rank",
                     # A splitter's name: only the splitter rebuild refuses it.
                     "copy _private.B0Fix.Derived.0.B0Fix.Derived.Quad.pick.match_1.splitter of legacy "
                     "LegacyFix.Derived.Role.rank",
                     # Registry tags any `elab` may set: only a rebuild refuses each.
                     "copy B0Fix.Derived.Quad.match_77 of legacy LegacyFix.Derived.Role.rank",
                     "copy B0Fix.Derived.Quad.auxRec of legacy LegacyFix.Derived.Role.rank",
                     "copy B0Fix.Derived.Quad.noConf of legacy LegacyFix.Derived.Role.rank",
                     "copy B0Fix.Derived.Quad.match_on_same_ctor of legacy LegacyFix.Derived.Role.rank",
                     # A matcher of the real one's type and `MatcherInfo` whose rebuild succeeds but
                     # prints differently from its value: only the fingerprint comparison refuses it.
                     "copy B0Fix.Derived.Quad.match_88 of legacy LegacyFix.Derived.Role.wild"])
    # A sparse `casesOn` tag with a forged `SparseCasesOnInfo`: only its rebuild refuses it.
    forge = cfg("B0Fix.DerivedForge.forgedUse", None)
    forge.imports = ["B0Fix.DerivedForge"]
    good &= verdict("a forged sparse casesOn registry entry",
                    da.audit(runner, lp, forge, out / "derived3", False),
                    ["copy B0Fix.DerivedForge.Six.forged of legacy LegacyFix.Derived.Role.rank"])
    # A hand copy of stock code in another module, on lines inside the enumeration's range there.
    other = cfg("B0Fix.DerivedOther.otherCopy", None)
    other.imports = ["B0Fix.DerivedOther"]
    good &= verdict("stock code by hand in another module, on the enumeration's lines",
                    da.audit(runner, lp, other, out / "derived2", False),
                    ["copy B0Fix.DerivedOther.same of legacy LegacyFix.Derived.instBEqRole.beq"])
    return good


def run(runner: Path, legacy_path: str, out: Path) -> int:
    da.require(not out.exists(), f"{out} exists")
    out.mkdir(parents=True)
    build(runner, legacy_path, FIX, out / "fixtures")
    lp = f"{out / 'fixtures'}:{legacy_path}"
    good = True
    # The clean contract passes against its own inventory, written by a first run.
    inv = out / "clean.inventory"
    first = da.audit(runner, lp, config("B0Fix.Clean", "B0Fix.Clean.clean", inv), out / "clean0", True)
    good &= verdict("clean: inventory written", first, [])
    good &= verdict("clean: matches its inventory",
                    da.audit(runner, lp, config("B0Fix.Clean", "B0Fix.Clean.clean", inv), out / "clean1",
                             False), [])
    for i, c in enumerate(CONTROLS):
        r = da.audit(runner, lp, config(c.module, c.root, None), out / f"control{i}", False)
        good &= verdict(c.name, r, c.expect)
    # Weakenings beside a successful receipt.
    base = out / "contract_base"
    build(runner, legacy_path, FIX / "contract/base", base)
    inv = out / "contract.inventory"
    first = da.audit(runner, f"{base}:{legacy_path}",
                     config("B0Fix.Contract", "B0Fix.Contract.contract", inv), out / "contract0", True)
    good &= verdict("contract base: inventory written", first, [])
    good &= verdict("contract base: matches its inventory",
                    da.audit(runner, f"{base}:{legacy_path}",
                             config("B0Fix.Contract", "B0Fix.Contract.contract", inv),
                             out / "contract1", False), [])
    for name, expect in VARIANTS.items():
        d = out / f"contract_{name}"
        build(runner, legacy_path, FIX / f"contract/{name}", d, strict=name != "sorry")
        r = da.audit(runner, f"{d}:{legacy_path}",
                     config("B0Fix.Contract", "B0Fix.Contract.contract", inv), out / f"variant_{name}",
                     False)
        good &= verdict(f"contract {name}", r, expect)
    # A definition pointed at a structurally identical twin changes only its identity.
    pick = out / "pick_base"
    build(runner, legacy_path, FIX / "pick/base", pick)
    inv = out / "pick.inventory"
    first = da.audit(runner, f"{pick}:{legacy_path}",
                     config("B0Fix.Pick", "B0Fix.Pick.contract", inv), out / "pick0", True)
    good &= verdict("pick base: inventory written", first, [])
    d = out / "pick_swapped"
    build(runner, legacy_path, FIX / "pick/swapped", d)
    r = da.audit(runner, f"{d}:{legacy_path}", config("B0Fix.Pick", "B0Fix.Pick.contract", inv),
                 out / "pick1", False)
    good &= verdict("pick pointed at the identical twin", r, ["~ const\tB0Fix.Pick.pick"])
    # A listed legacy module the build lacks, and a prefix with no listed
    # module, each fail closed.
    unbuilt = out / "unbuilt.list"
    unbuilt.write_text(LEGACY_LIST.read_text() + "Pipeline.Surface.Tr.NotBuilt\n")
    missing = config("B0Fix.Clean", "B0Fix.Clean.clean", None)
    missing.legacy_list = unbuilt
    good &= refusal("listed legacy module not compiled", runner, lp, missing, out / "unbuilt",
                    "listed legacy modules not compiled on the Lean path: "
                    "['Pipeline.Surface.Tr.NotBuilt']")
    missing = config("B0Fix.Clean", "B0Fix.Clean.clean", None)
    missing.legacy = [*missing.legacy, "Pipeline.Surface.NoSuchLegacy"]
    good &= refusal("legacy prefix with no listed module", runner, lp, missing, out / "noprefix",
                    "legacy prefix Pipeline.Surface.NoSuchLegacy lists no module")
    good &= alias_controls(runner, legacy_path, out)
    good &= derived_controls(runner, legacy_path, out)
    # Without legacy fingerprints the copy is still refused, by the inventory diff alone.
    d = out / "contract_copied"
    r = da.audit(runner, f"{d}:{legacy_path}",
                 config("B0Fix.Contract", "B0Fix.Contract.contract", inv, legacy=False),
                 out / "variant_copied_nolegacy", False)
    good &= verdict("contract copied, no legacy fingerprints", r,
                    ["+ const\tB0Fix.Contract.Tm.and\tB0Fix.Contract"])
    print("CONTROLS PASS" if good else "CONTROLS FAIL")
    return 0 if good else 1
