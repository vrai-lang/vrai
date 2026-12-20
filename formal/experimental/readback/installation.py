"""Source plan for the isolated keyed B3 installation. No retained input modules."""
from __future__ import annotations

from graphlib import TopologicalSorter
import json
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
LIVE = HERE / "live"
PIN = "23ac8124dffd20f9fd30ef437a40b4b414eb6a05357b00fd1bd489a59a9ca3d1"
SNAP = runpy.run_path(str(HERE / "snapshot.py"))
PARSER = runpy.run_path(str(SNAP["SEM"] / "firewall.py"))
PARSER["COMMANDS"].add("run_cmd")
AUDIT = runpy.run_path(str(SNAP["FRONT"] / "rust_imports.py"))


def templates(role: str) -> dict[str, str]:
    result = {
        "ReadBackLiveQuote": (LIVE / "ReadBackLiveQuote.lean").read_text(),
        "ReadBackProposals": SNAP["proposals"]("ReadBackLiveQuote", "Live",
                                              "do return (← readWire).1.graph"),
        "ReadBack" + role: (LIVE / f"ReadBack{role}.lean").read_text(),
    }
    if role == "Tail":
        result["ReadBackSubstitute"] = SNAP["substitution"](
            "ReadBackPlan", "F0029.RustSearch.ReadBack.Live")
    for name in ("ReadBackPlan", "ReadBackProposal", "ReadBackLowering",
                 "ReadBackLink", "RustSearchVerify"):
        result[name] = ((LIVE / f"{name}.lean.in").read_text()
                        .replace("@ROLE@", role).replace("@MODEL@", role.lower()))
    result.update(SNAP["checker_modules"](role, "Live"))
    result["ReadBackSelect"] = (LIVE / "ReadBackSelect.lean").read_text()
    expected, wrong = (("(.closure 13)", "(.closure 12)") if role == "Tail" else
                       ('(.invariant "State::read_back" 0 0 2)', '(.invariant "State::read_back" 0 1 2)'))
    result["ReadBackLiveAudit"] = ((LIVE / "ReadBackLiveAudit.lean.in").read_text()
                                   .replace("@RESULT@", expected).replace("@WRONG@", wrong))
    return result


def plan(role: str) -> tuple[dict[str, str], dict[str, list[str]]]:
    sources, _ = SNAP["snapshot"]()
    if SNAP["manifest"](sources) != (HERE / "snapshot.sha256").read_text():
        raise ValueError("read-back source inventory mismatch")
    selected = templates(role)
    sources.update(selected)
    edges: dict[str, list[str]] = {}

    def visit(name: str) -> None:
        if name in edges:
            return
        edges[name] = sorted(AUDIT["project"](PARSER["imports"](sources[name])))
        for dep in edges[name]:
            visit(dep)

    for root in ("ReadBackSelect", "ReadBackLiveAudit"):
        visit(root)
    if selected.keys() - edges.keys():
        raise ValueError(f"unreferenced template: {selected.keys() - edges.keys()}")
    return {n: sources[n] for n in edges}, {
        n: edges[n] for n in TopologicalSorter(edges).static_order()}


def parents(root: str, edges: dict[str, list[str]]) -> dict[str, list[str]]:
    seen: set[str] = set()

    def visit(name: str) -> None:
        for dep in edges[name]:
            if dep not in seen:
                seen.add(dep)
                visit(dep)

    visit(root)
    return {k: v for k, v in edges.items() if k in seen}


def firewall(role: str, edges: dict[str, list[str]]) -> None:
    base = set((HERE / "receipt.modules").read_text().splitlines())
    more = set((LIVE / "issuer.modules").read_text().replace("@ROLE@", role).splitlines())
    if role == "Tail":
        more.add("ReadBackSubstitute")
    AUDIT["check"]({"RustSearchVerify"}, edges, base | more)
    for leaf in ("ReadBackSelect", "ReadBackLiveAudit"):
        audit = {"ReadBackIntake", "ReadBackReferences", "StatementAudit"}
        if parents(leaf, edges).keys() - (base | more | audit):
            raise ValueError(f"unexpected {leaf} imports")
    planted = {**edges, "ReadBackRules": [*edges["ReadBackRules"], "ReadBackIndependent"]}
    try:
        AUDIT["check"]({"RustSearchVerify"}, planted, base | more)
    except ValueError as exc:
        if "ReadBackIndependent" not in str(exc):
            raise
    else:
        raise ValueError("fixture entered the issuance proof")


def extend(work: Path, shared: dict[str, list[str]]) -> None:
    """Only packet-independent sources enter the common module directory."""
    root = work / "front/keyed"
    root.mkdir()
    shutil.copyfile(LIVE / "dispatch.py", root / "dispatch.py")
    for role in ("Tail", "Zero"):
        sources, edges = plan(role)
        firewall(role, edges)
        folder = root / role.lower()
        folder.mkdir()
        local: list[str] = []
        for n, deps in edges.items():
            if n == "ReadBackSelect":
                continue
            if n == "ReadBackPlan" or any(d in local for d in deps):
                local.append(n)
                dest = folder / (n + ".lean")
            else:
                dest = work / "src" / (n.replace(".", "/") + ".lean")
                if n in shared:
                    if shared[n] != deps or dest.read_text() != sources[n]:
                        raise ValueError(f"conflicting shared parent {n}")
                    continue
                shared[n] = deps
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("x") as out:
                out.write(sources[n])
        if local[-2:] != ["RustSearchVerify", "ReadBackLiveAudit"]:
            raise ValueError("wrong issuance order")
        data = {"local": local, "imports": parents("ReadBackLiveAudit", edges)}
        (folder / "plan.json").write_text(json.dumps(data, sort_keys=True))
        route = json.dumps(parents("ReadBackSelect", edges), sort_keys=True)
        for name, text in {"route.json": route, "ReadBackSelect.lean": sources["ReadBackSelect"]}.items():
            path = root / name
            if path.exists() and path.read_text() != text:
                raise ValueError("route depends on requested proof")
            path.write_text(text)
        print(f"{role}: {len(local)} packet modules, {len(data['imports'])} audited parents")


def preflight() -> None:
    """Test the build-time seals and refusal paths before compiling anything."""
    from tempfile import TemporaryDirectory

    stage = runpy.run_path(str(SNAP["FRONT"] / "rust_search_stage.py"))
    with TemporaryDirectory() as folder:
        work = Path(folder)
        edges = stage["sources"](work, work)
        extend(work, edges)
        stage["reviewed"](work, PIN)
        if len(edges) != 374:
            raise ValueError("unexpected module count")
        for name in ("dispatch.py", "zero/RustSearchVerify.lean", "tail/ReadBackSubstitute.lean"):
            path = work / "front/keyed" / name
            saved = path.read_bytes()
            path.write_bytes(saved + b"\n")
            try:
                stage["reviewed"](work, PIN)
            except ValueError as exc:
                if "reviewed consumer sources differ" not in str(exc):
                    raise
            else:
                raise AssertionError(f"unsealed input {name}")
            path.write_bytes(saved)
        stage["reviewed"](work, PIN)
        print(f"source firewall and pin controls passed for {len(edges)} shared modules, {PIN}")


if __name__ == "__main__":
    import sys

    if sys.argv[1:] == ["--preflight"]:
        preflight()
    elif len(sys.argv) == 3:
        builder = runpy.run_path(str(SNAP["FRONT"] / "rust_search_stage.py"))
        builder["install"](Path(sys.argv[1]).resolve(), read_back_guard=Path(sys.argv[2]).resolve(strict=True))
    else:
        sys.exit("expected --preflight or NEW_INSTALL LANE_LEAN")
