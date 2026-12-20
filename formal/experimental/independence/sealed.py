"""Source-only SI-05 experiment. Invoked through SpecializationDiscovery.just."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import platform
import shutil
import subprocess
import sys

from plan import DELIVERY, HERE, LEAN, VERSION, emit

LEAF = "SpecializationDiscoverySealed"
RECIPE = HERE / "SpecializationDiscovery.just"
LABELS = ("original", "reordered", "nested")


def require(test: object, message: str) -> None:
    if not test:
        raise SystemExit(message)


def revision() -> str:
    return subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()


def plan(source: Path, name: str, out: Path) -> None:
    require(source.is_absolute() and source.is_dir() and name.isidentifier(), "need submission and model name")
    require(out.is_absolute() and out.resolve().is_relative_to("/private/tmp")
            and not out.exists() and not out.is_symlink(), "use fresh absolute output under /private/tmp")
    require(not out.resolve().is_relative_to(source.resolve()), "output inside submission")
    base = out / "baseline"
    baseline = subprocess.check_output(["just", "--justfile", RECIPE, "plan", base], text=True)
    print("set -euo pipefail")
    emit("just", "--justfile", RECIPE, "sealed-stage", source, name, out, revision())
    print(baseline, end="")
    emit("just", "--justfile", RECIPE, "sealed-export", out)
    for label in LABELS:
        emit("echo", "Assessing", label)
        emit("cd", out / label)
        emit("python3", "-B", DELIVERY / "lane_lean.py", "--lean-path", base / "lib",
             LEAN, "-j1", "-M16384", "-DwarningAsError=true", "-R", HERE, HERE / f"{LEAF}.lean")
    emit("just", "--justfile", RECIPE, "sealed-judge", out)


def digest(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()


def stage(source: Path, name: str, out: Path, head: str) -> None:
    require(revision() == head and not subprocess.check_output(["git", "status", "--porcelain"]),
            "checkout changed or dirty")
    out.mkdir()
    require({p.name for p in source.iterdir()} == set(LABELS), "expected exactly three versions")
    files = {}
    for label in LABELS:
        folder = source / label
        require(folder.is_dir() and not folder.is_symlink(), f"invalid directory {label}")
        dest = out / label / "source"
        dest.mkdir(parents=True)
        for path in sorted(folder.iterdir()):
            require(not path.is_symlink() and path.is_file() and path.suffix == ".spock",
                    f"expected sibling source files only: {path}")
            copy = dest / path.name
            shutil.copyfile(path, copy)
            files[str(copy.relative_to(out))] = digest(copy)
        require((dest / "entry.spock").is_file(), f"missing {label}/entry.spock")
        (dest.parent / "model.txt").write_text(name)
    manifest = dict(head=head, submission=str(source), model=name, budget=100000, fuel=1000,
                    files=files, lean=VERSION, python=platform.python_version(),
                    just=subprocess.check_output(["just", "--version"], text=True).strip(),
                    tools={p.name: digest(p) for p in [RECIPE, HERE / f"{LEAF}.lean",
                           HERE / "sealed.py", HERE / "plan.py", DELIVERY / "lane_lean.py",
                           DELIVERY / "lean_guard.py", DELIVERY / "cargo_guard.py"]})
    (out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"Recorded {head}, {len(files)} source files for {name} in {out}")


def export(out: Path) -> None:
    for label in LABELS:
        folder = out / label
        with (folder / "graph.json").open("xb") as stream:
            subprocess.run([out / "baseline/ast_dump", folder / "source/entry.spock"],
                           stdout=stream, check=True, timeout=60)
        graph = json.loads((folder / "graph.json").read_bytes())
        print(label, graph.get("lowered", graph.get("error")))


def canonical(value: object) -> str:
    return json.dumps(value, sort_keys=True)


def unlocated(value):
    if isinstance(value, dict):
        return {k: unlocated(v) for k, v in value.items() if k != "span"}
    if isinstance(value, list):
        return list(map(unlocated, value))
    return value


def items(folder: Path, graph: dict) -> dict:
    result = {}
    for file in graph["files"]:
        path = Path(file["path"])
        require(path.parent == folder / "source" and path.name not in result, f"unexpected module {path}")
        result[path.name] = unlocated(file["ast"]["items"])
    require(set(result) == {p.name for p in (folder / "source").iterdir()}, "unloaded source")
    return result


def calls(tree):
    if isinstance(tree, dict):
        if "Call" in tree and "GenericPath" in tree["Call"]["callee"]["kind"]:
            yield tree["Call"]
        for child in tree.values():
            yield from calls(child)
    elif isinstance(tree, list):
        for child in tree:
            yield from calls(child)


def variants(original: dict, reordered: dict, nested: dict) -> None:
    require(original.keys() == reordered.keys() == nested.keys(), "module sets changed")
    require(any([i for i in original[k] if "Use" not in i] !=
                [i for i in reordered[k] if "Use" not in i] for k in original),
            "no declarations reordered")
    for name, before in original.items():
        after = reordered[name]
        require(Counter(map(canonical, before)) == Counter(map(canonical, after)),
                f"declarations changed in {name}")
        require([i for i in before if "Use" in i] == [i for i in after if "Use" in i],
                f"imports changed in {name}")
    # Recover the original by undoing exactly one direct argument wrapper.
    wrappers = [(arg, inner) for outer in calls(nested) for arg in outer["args"]
                for inner in calls(arg["value"]) if arg["value"]["kind"] == {"Call": inner}]
    require(len(wrappers) == 1, "expected one direct nested generic call")
    arg, inner = wrappers[0]
    for child in inner["args"]:
        arg["value"] = child["value"]
        if nested == original:
            return
    raise SystemExit("nested must wrap one original argument and preserve all other declarations")


def rust(out: Path, label: str, model: str, observed: dict) -> None:
    if observed["outcome"] not in ("observed", "fault", "stepFault"):
        return
    folder = out / label
    with (folder / "rust.json").open("xb") as stream:
        result = subprocess.run([out / "baseline/spock", "check", folder / "source/entry.spock",
                                 "--model", model, "--json", "--workers", "1"],
                                stdout=stream, timeout=30)
    require(result.returncode in (0, 1, 150), f"{label}: Rust execution failed")
    report = json.loads((folder / "rust.json").read_bytes())
    outcome = report["outcome"]
    if observed["outcome"] != "observed":
        require(outcome.get("cause") == "undefined", f"{label}: Rust fault mismatch")
    elif observed["result"]["verdict"] == "safe":
        require(outcome["kind"] == "ok" and report["distinct"] == 1
                and report["generated"] == (1 if observed["refused"] else 2),
                f"{label}: Rust verdict or refusal mismatch")
    else:
        require(outcome["kind"] in ("invariant", "deadlock"), f"{label}: Rust violation mismatch")


def positive(out: Path, label: str, model: str, counts: dict) -> dict:
    data = json.loads((out / label / "observations.json").read_bytes())
    jobs, sites = data["jobs"], data["sites"]
    require(len(jobs) == counts["jobs"] == counts["first"] - 1 and counts["second"] == 1
            and len(sites) == counts["occurrences"], f"{label}: incomplete result")
    require(any(s["selected"] for s in sites) and any(s["uncalled"] for s in sites),
            f"{label}: need both a model caller and an unused free function")
    callers = defaultdict(list)
    methods = defaultdict(set)
    allocations = set()
    for s in sites:
        args = tuple(s["arguments"])
        allocations.add((s["owner"], args))
        methods[s["owner"], s["method"]].add(args)
        scalar = s["scalar"]
        require(scalar["outcome"] != "error", f"{label}: scalar evaluation error {s}")
        if scalar["outcome"] == "evaluated":
            require(scalar["production"] == scalar["provider"], f"{label}: scalar disagreement {s}")
        # Preserve order within a caller, with multiplicity. Only positions can move.
        callers[s["caller"]].append({k: v for k, v in s.items() if k not in ("lo", "hi", "unit")})
    require(any(len(a) >= 2 for a in methods.values()), f"{label}: missing second specialization")
    require(len(allocations) == counts["allocations"] < len(sites), f"{label}: missing shared allocation")
    translations = {j["key"]: j["translation"] for j in jobs}
    require(len(translations) == len(jobs), f"{label}: duplicate queued key")
    rust(out, label, model, data["model"])
    return dict(callers=callers, translations=translations, model=data["model"])


def judge(out: Path) -> None:
    manifest = json.loads((out / "manifest.json").read_bytes())
    model = manifest["model"]
    require(revision() == manifest["head"], "checkout changed")
    require(all(digest(out / path) == value for path, value in manifest["files"].items()),
            "snapshot changed")
    sources, results = [], []
    for label in LABELS:
        folder = out / label
        require((folder / "model.txt").read_text() == model, f"{label}: selected model changed")
        graph = json.loads((folder / "graph.json").read_bytes())
        assessment = json.loads((folder / "assessment.json").read_bytes())
        answer = assessment["discovery"]
        print(label, assessment)
        require(graph.get("lowered", {}).get(model, False) is None, f"{label}: Rust did not accept")
        require(assessment["production"]["outcome"] == "accepted", f"{label}: production did not accept")
        require(assessment["budget"] == manifest["budget"], f"{label}: budget changed")
        sources.append(items(folder, graph))
        if label == "nested":
            require(answer["outcome"] == "unsupported" and not (folder / "observations.json").exists(),
                    "expected only an unsupported nesting refusal")
        else:
            require(answer["outcome"] == "accepted", f"{label}: discovery failed: {answer}")
            results.append(positive(out, label, model, answer))
    variants(*sources)
    require(results[0] == results[1], "caller occurrences, translations or observations disagree")
    print("Sealed checks passed: both orders agree, nested refused without evidence")


if __name__ == "__main__":
    action, *args = sys.argv[1:]
    if action in ("plan", "stage"):
        source, name, out, *rest = args
        (plan if action == "plan" else stage)(Path(source), name, Path(out), *rest)
    else:
        {"export": export, "judge": judge}[action](Path(*args))
