"""Identity inventories of the Spock corpus for the #586 certification baseline.

An identity is one entry file under spock/examples or spock/specs and one model the
exporter lists for it. Each snapshot is read from `git archive` of one revision (with
replacement refs disabled), so the working tree never leaks in. For every identity the
inventory records its import graph with the bytes' digests, the model's base chain, its
effective settings after `..base;` inheritance, and its ordered request identities.

    inventory.py snapshot NAME REVISION DUMP OUT
    inventory.py changes PINNED CURRENT OUT
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
PIN = "8fa28feb63178f2a4ad68dd500343afe10a7ba20"
HISTORICAL = ROOT / "research/translation-gaps/inventory.jsonl"
SCRATCH = "/private/tmp" if sys.platform == "darwin" else "/tmp"
CORPUS = ("spock/examples", "spock/specs")
# Settings whose entries are requests: each item is something a checker must answer.
REQUEST_KEYS = ("assumptions", "invariants", "step_properties", "properties", "inductive", "rankings")


class InventoryError(Exception):
    """The snapshot cannot be enumerated as a consistent set of identities."""


def require(ok: bool, message: str) -> None:
    if not ok:
        raise InventoryError(message)


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical(value: Any) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


@dataclass(frozen=True)
class GraphFile:
    path: str
    module: str
    sha256: str
    imports: tuple[str, ...]


@dataclass(frozen=True)
class Setting:
    entry: str  # Set, Const, Atoms, Type, Spec or Refines
    name: str
    value: str
    items: tuple[str, ...]  # the rendered elements of a list value, in order
    origin: str  # the model that set it: this one or a base


@dataclass(frozen=True)
class Identity:
    entry: str
    model: str
    base_chain: tuple[str, ...]
    settings: tuple[Setting, ...]
    requests: tuple[str, ...]
    graph: tuple[GraphFile, ...]
    source_sha256: str

    @property
    def key(self) -> str:
        return f"{self.entry} {self.model}"


@dataclass(frozen=True)
class Inventory:
    snapshot: str
    revision: str
    dump_sha256: str
    entries: tuple[str, ...]
    identities: tuple[Identity, ...]

    def digest(self) -> str:
        return sha256(canonical(asdict(self)))

    def to_json(self) -> dict[str, Any]:
        return {"inventory_sha256": self.digest(), **asdict(self)}


def strip(node: Any) -> Any:
    if isinstance(node, dict):
        return {k: strip(v) for k, v in node.items() if k != "span"}
    if isinstance(node, list):
        return [strip(v) for v in node]
    return node


def path_text(path: dict) -> str:
    return "::".join(s["text"] for s in path["segments"])


def render(expr: dict) -> str:
    """Readable text for paths and literals, a digest of the span-free AST otherwise."""
    kind = expr["kind"]
    if "Path" in kind and isinstance(kind["Path"], dict):
        return path_text(kind["Path"])
    if "Int" in kind or "Bool" in kind:
        return json.dumps(next(iter(kind.values())))
    if "Seq" in kind:
        return "[" + ", ".join(render(item) for item in kind["Seq"]) + "]"
    return "ast:" + sha256(canonical(strip(expr)))[:16]


def entry_setting(entry: dict, origin: str) -> Setting:
    (kind, body), = entry.items()
    if kind == "Set":
        value = body["value"]
        items = tuple(render(i) for i in value["kind"]["Seq"]) if "Seq" in value["kind"] else (render(value),)
        return Setting(kind, body["key"]["text"], render(value), items, origin)
    if kind == "Const":
        return Setting(kind, body["name"]["text"], render(body["value"]), (), origin)
    if kind == "Atoms":
        atoms = tuple(a["text"] for a in body["atoms"])
        return Setting(kind, body["ty"]["text"], "{" + ", ".join(atoms) + "}", atoms, origin)
    if kind == "Type":
        return Setting(kind, path_text(body["ty"]), "ast:" + sha256(canonical(strip(body)))[:16], (), origin)
    if kind == "Spec":
        return Setting(kind, "spec", path_text(body["spec"]), (), origin)
    if kind == "Refines":
        items = tuple(f"{path_text(r['spec'])} via {path_text(r['map'])}" for r in body["refinements"])
        return Setting(kind, "refines", "[" + ", ".join(items) + "]", items, origin)
    raise InventoryError(f"unknown model entry {kind} in {origin}")


def requests(model: str, settings: tuple[Setting, ...]) -> tuple[str, ...]:
    """Ordered request identities: KEY[i]:ITEM for each request setting, in setting order."""
    found = [f"{s.name}[{i}]:{item}" for s in settings
             if (s.entry == "Set" and s.name in REQUEST_KEYS) or s.entry == "Refines"
             for i, item in enumerate(s.items)]
    require(len(set(found)) == len(found), f"repeated request identity in {model}")
    return tuple(found)


def setting_key(setting: Setting) -> tuple[str, str]:
    return setting.entry, setting.name


def effective(models: dict[str, dict], name: str, seen: tuple[str, ...] = ()) -> tuple[tuple[str, ...], tuple[Setting, ...]]:
    """Base chain (outermost base first) and settings after `..base;` replacement."""
    require(name in models, f"unknown model or base {name}")
    require(name not in seen, f"cyclic model base through {name}")
    model = models[name]
    chain: tuple[str, ...] = ()
    inherited: list[Setting] = []
    if model["base"] is not None:
        chain, base_settings = effective(models, model["base"]["text"], (*seen, name))
        chain = (*chain, model["base"]["text"])
        inherited = list(base_settings)
    for entry in model["entries"]:
        setting = entry_setting(entry, name)
        slots = [i for i, s in enumerate(inherited) if setting_key(s) == setting_key(setting)]
        if slots:
            inherited[slots[0]] = setting
        else:
            inherited.append(setting)
    return chain, tuple(inherited)


def graph_files(graph: dict, root: Path) -> tuple[GraphFile, ...]:
    files = []
    for f in graph["files"]:
        imports = tuple("/".join([*(d["text"] for d in item["Use"]["module"]["dirs"]),
                                  item["Use"]["module"]["file"]["text"]])
                        for item in f["ast"]["items"] if "Use" in item)
        files.append(GraphFile(f["path"], f["module"], sha256((root / f["path"]).read_bytes()), imports))
    return tuple(files)


def identities_of(graph: dict, root: Path) -> list[Identity]:
    entry = graph["entry"]
    require("error" not in graph, f"unreadable entry {entry}: {graph.get('error')}")
    require(graph["files"][0]["path"] == entry, f"exporter reordered {entry}")
    files = graph_files(graph, root)
    source = sha256(canonical([[f.path, f.sha256] for f in files]))
    # The first file that defines a name wins, entry first, like the exporter's listing.
    models: dict[str, dict] = {}
    for f in graph["files"]:
        for item in f["ast"]["items"]:
            if "Model" in item:
                models.setdefault(item["Model"]["name"]["text"], item["Model"])
    found = []
    for name in graph["models"]:
        chain, settings = effective(models, name)
        found.append(Identity(entry, name, chain, settings, requests(name, settings), files, source))
    return found


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", "--no-replace-objects", *args], cwd=ROOT)


def snapshot(name: str, revision: str, dump: Path) -> Inventory:
    commit = git("rev-parse", "--verify", f"{revision}^{{commit}}").decode().strip()
    with tempfile.TemporaryDirectory(dir=SCRATCH) as tmp:
        folder = Path(tmp)
        subprocess.run(["tar", "-xf", "-"], input=git("archive", commit, *CORPUS), cwd=folder, check=True)
        root = folder / "spock"
        entries = sorted(str(p.relative_to(root)) for p in root.rglob("*.spock"))
        require(len(entries) > 0, f"no entries at {commit}")
        out = subprocess.run([str(dump), *entries], cwd=root, capture_output=True, check=True).stdout
        lines = out.splitlines()
        require(len(lines) == len(entries), "exporter returned a different number of graphs")
        found: list[Identity] = []
        for entry, line in zip(entries, lines, strict=True):
            graph = json.loads(line)
            require(graph["entry"] == entry, f"exporter answered {graph['entry']} for {entry}")
            found += identities_of(graph, root)
    keys = [i.key for i in found]
    require(len(set(keys)) == len(keys), "duplicate identity")
    return Inventory(name, commit, sha256(dump.read_bytes()), tuple(entries), tuple(found))


def check_historical(inv: Inventory) -> None:
    """The pinned snapshot must reproduce the 264 identities of research/translation-gaps."""
    index = [json.loads(line)["model"] for line in HISTORICAL.read_text().splitlines()[1:]]
    keys = {i.key for i in inv.identities}
    require(len(index) == len(set(index)) == 264, "historical index is not 264 distinct identities")
    require(keys == set(index), f"pinned identities differ: missing {sorted(set(index) - keys)[:5]}, "
                                f"extra {sorted(keys - set(index))[:5]}")


def load(path: Path) -> Inventory:
    data = json.loads(path.read_text())
    inv = Inventory(
        data["snapshot"], data["revision"], data["dump_sha256"], tuple(data["entries"]),
        tuple(Identity(
            i["entry"], i["model"], tuple(i["base_chain"]),
            tuple(Setting(**{**s, "items": tuple(s["items"])}) for s in i["settings"]), tuple(i["requests"]),
            tuple(GraphFile(g["path"], g["module"], g["sha256"], tuple(g["imports"])) for g in i["graph"]),
            i["source_sha256"]) for i in data["identities"]))
    require(inv.digest() == data["inventory_sha256"], f"{path} does not match its own digest")
    return inv


def changes(pinned: Inventory, current: Inventory) -> dict[str, Any]:
    """Additions, removals and source changes. Same-named identities never share answers."""
    old = {i.key: i for i in pinned.identities}
    new = {i.key: i for i in current.identities}
    both = sorted(old.keys() & new.keys())

    def changed(key: str) -> dict[str, Any]:
        a, b = old[key], new[key]
        files_a = {f.path: f.sha256 for f in a.graph}
        files_b = {f.path: f.sha256 for f in b.graph}
        return {"identity": key,
                "files": sorted(p for p in files_a.keys() | files_b.keys() if files_a.get(p) != files_b.get(p)),
                "settings": a.settings != b.settings, "requests": a.requests != b.requests}

    return {
        "pinned": {"revision": pinned.revision, "inventory_sha256": pinned.digest(),
                   "entries": len(pinned.entries), "identities": len(old)},
        "current": {"revision": current.revision, "inventory_sha256": current.digest(),
                    "entries": len(current.entries), "identities": len(new)},
        "added_entries": sorted(set(current.entries) - set(pinned.entries)),
        "removed_entries": sorted(set(pinned.entries) - set(current.entries)),
        "added": sorted(new.keys() - old.keys()),
        "removed": sorted(old.keys() - new.keys()),
        "source_changed": [changed(k) for k in both if old[k].source_sha256 != new[k].source_sha256],
        "unchanged": sum(1 for k in both if old[k].source_sha256 == new[k].source_sha256),
    }


def write(path: Path, value: Any) -> None:
    require(not path.exists(), f"{path} exists")
    path.write_text(json.dumps(value, indent=1, sort_keys=True) + "\n")


def main(argv: list[str]) -> None:
    if argv[:1] == ["snapshot"] and len(argv) == 5:
        _, name, revision, dump, out = argv
        inv = snapshot(name, revision, Path(dump).resolve())
        if inv.revision == PIN:
            check_historical(inv)
        write(Path(out), inv.to_json())
        print(f"{name} {inv.revision}: {len(inv.entries)} entries, {len(inv.identities)} identities, "
              f"inventory {inv.digest()[:16]}")
    elif argv[:1] == ["changes"] and len(argv) == 4:
        _, pinned, current, out = argv
        result = changes(load(Path(pinned)), load(Path(current)))
        write(Path(out), result)
        print(f"added {len(result['added'])}, removed {len(result['removed'])}, "
              f"source changed {len(result['source_changed'])}, unchanged {result['unchanged']}")
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    if sys.version_info < (3, 10):
        sys.exit("needs Python 3.10 or later; set PYTHON")
    try:
        main(sys.argv[1:])
    except InventoryError as error:
        sys.exit(f"inventory: {error}")
