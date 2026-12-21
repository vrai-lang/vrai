#!/usr/bin/env python3
"""B0 dependency audit (#605): run DepAudit.lean against a build, turn its
report into a reviewed inventory, and compare with the reviewed copy.

  dep_audit.py audit RUNNER LEAN_PATH CONFIG OUT [--inventory]
  dep_audit.py controls RUNNER LEGACY_PATH OUT

`audit` fails (exit 1) on any forbidden dependency, forbidden import, copy of
a legacy definition, disallowed axiom or unsafe kernel constant, and, unless
`--inventory` is given, on any difference from the config's reviewed
inventory. `controls` builds the fixtures against a build that has the
legacy modules and checks each verdict. The design is
docs/research/605-b0-dependency-audit.md.
"""
from __future__ import annotations

import hashlib
import json
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_VERSION = "v4.37.0"
LEAN = Path.home() / f".elan/toolchains/leanprover--lean4---{LEAN_VERSION}/bin/lean"
DEFAULT_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
# How DepAudit.lean says Lean's own machinery made a subject definition.
EXEMPT_KINDS = ("derived", "sparseCasesOn", "sizeOf", "splitter", "matcher", "sameCtor", "construction")
HEADER = [
    "# b0-dep-audit inventory v2. Rewritten only by dep_audit.py audit --inventory; review every change.",
    "# trust: the Lean kernel and the core library (Init, Std, Lean), its compiled code included.",
    "# fingerprints: 64-bit name-free Merkle hashes; statements are also pinned by SHA-256.",
    "# const: name, module, kind, fingerprint, 64-bit identity of its own body by qualified references, via.",
]


class AuditError(SystemExit):
    pass


def require(ok: bool, why: str) -> None:
    if not ok:
        raise AuditError(f"dep audit: {why}")


@dataclass
class Config:
    imports: list[str] = field(default_factory=list)
    roots: list[str] = field(default_factory=list)
    forbid: list[str] = field(default_factory=list)
    legacy: list[str] = field(default_factory=list)
    axioms: list[str] = field(default_factory=list)
    inventory: Path | None = None
    # Every legacy module of the audited revision, one per line, taken from
    # its source tree and not from the Lean path.
    legacy_list: Path | None = None
    # Reviewed fingerprint matches whose common shape is not legacy's own: a
    # subject definition, the one legacy definition it matches, and the
    # subject's 64-bit identity. The identity hashes the subject's own body
    # with every constant it references by qualified name, so an edit to that
    # body, or pointing it at another constant, is a new copy line again. It
    # does not see inside the referenced constants, and for an inductive it
    # covers the type, constructor names and counts but not field names or
    # field types; those reach it only through the fingerprint, which a
    # changed field type changes. A pin covers that one legacy name: every
    # other legacy definition of the same fingerprint is a copy line of its own.
    shared: dict[tuple[str, str], str] = field(default_factory=dict)

    @staticmethod
    def parse(path: Path) -> "Config":
        c = Config()
        for n, raw in enumerate(path.read_text().splitlines(), 1):
            line = raw.split("#", 1)[0].strip()
            if not line:
                continue
            key, _, value = line.partition(" ")
            value = value.strip()
            require(bool(value), f"{path}:{n}: {key} needs a value")
            if key == "import":
                c.imports.append(value)
            elif key == "root":
                c.roots.append(value)
            elif key == "forbid":
                c.forbid.append(value)
            elif key == "legacy":
                c.legacy.append(value)
            elif key == "axiom":
                c.axioms.append(value)
            elif key == "inventory":
                c.inventory = (path.parent / value).resolve()
            elif key == "legacy-list":
                c.legacy_list = (path.parent / value).resolve()
            elif key == "shared":
                f = value.split()
                require(len(f) == 3, f"{path}:{n}: shared needs NAME LEGACY IDENTITY")
                require((f[0], f[1]) not in c.shared, f"{path}:{n}: {f[0]} of {f[1]} is shared twice")
                c.shared[(f[0], f[1])] = f[2]
            else:
                raise AuditError(f"dep audit: {path}:{n}: unknown directive {key}")
        require(bool(c.roots), f"{path}: no root")
        require(bool(c.forbid), f"{path}: no forbid")
        require(bool(c.legacy) == (c.legacy_list is not None),
                f"{path}: legacy and legacy-list go together")
        if not c.axioms:
            c.axioms = list(DEFAULT_AXIOMS)
        return c


def lean_name(s: str) -> str:
    return f'"{s}".toName'


def under(module: str, prefixes: list[str]) -> bool:
    return any(module == p or module.startswith(p + ".") for p in prefixes)


def run_lean(runner: Path, lean_path: str, work: Path, file: str, out: str | None = None,
             strict: bool = True) -> str:
    args = [sys.executable, "-B", str(runner), "--lean-path", lean_path, str(LEAN), "-j1", "-M16384"]
    if strict:
        args.append("-DwarningAsError=true")
    if out:
        args += ["-o", out]
    proc = subprocess.run([*args, file], cwd=work, capture_output=True)
    text = proc.stdout.decode(errors="replace")
    (work / f"{Path(file).name}.stderr").write_bytes(proc.stderr)
    if proc.returncode:
        raise AuditError(f"dep audit: {work}/{file} exit {proc.returncode}:\n{text[-4000:]}"
                         + proc.stderr.decode(errors="replace")[-1200:])
    status = json.loads(proc.stderr.splitlines()[-1])
    require(status["exit"] == 0 and status["stop_reason"] is None, f"guard stopped {file}")
    return text


def build_tool(runner: Path, out: Path) -> Path:
    tool = out / "tool"
    tool.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / "DepAudit.lean", tool / "DepAudit.lean")
    run_lean(runner, str(tool), tool, "DepAudit.lean", "DepAudit.olean")
    return tool


def lean_source(c: Config, imports: list[str], entry: str) -> str:
    lines = "".join(f"import {m}\n" for m in dict.fromkeys(imports))
    names = lambda xs: "#[" + ", ".join(lean_name(x) for x in xs) + "]"
    return (f"import DepAudit\n{lines}\nopen Lean Elab Command in\n"
            f"run_cmd liftTermElabM do\n  B0Dep.{entry} {{ roots := {names(c.roots)}, "
            f"forbid := {names(c.forbid)}, legacy := {names(c.legacy)} }}\n")


def audit_source(c: Config) -> str:
    """The walk sees the subject's imports only."""
    return lean_source(c, c.imports, "report")


def legacy_modules(lean_path: str, prefixes: list[str]) -> dict[str, list[str]]:
    """Every compiled module under each legacy prefix on the Lean path."""
    out: dict[str, list[str]] = {p: [] for p in prefixes}
    for root in (Path(d) for d in lean_path.split(":") if d):
        for p in prefixes:
            rel = Path(*p.split("."))
            found = [root / rel.with_suffix(".olean")] if (root / rel.with_suffix(".olean")).is_file() else []
            if (root / rel).is_dir():
                found += sorted((root / rel).rglob("*.olean"))
            for f in found:
                name = ".".join(f.relative_to(root).with_suffix("").parts)
                if name not in out[p]:
                    out[p].append(name)
    return {p: sorted(ms) for p, ms in out.items()}


def read_legacy_list(c: Config) -> list[str]:
    """The reviewed legacy modules. Each is under a legacy prefix, and each
    prefix has at least one."""
    require(c.legacy_list is not None and c.legacy_list.is_file(), "no legacy list")
    names = [l.split("#", 1)[0].strip() for l in c.legacy_list.read_text().splitlines()]
    names = [n for n in names if n]
    require(len(names) == len(set(names)), f"{c.legacy_list}: a module is listed twice")
    for n in names:
        require(under(n, c.legacy), f"{c.legacy_list}: {n} is under no legacy prefix")
    for p in c.legacy:
        require(any(under(n, [p]) for n in names), f"legacy prefix {p} lists no module")
    return sorted(names)


def legacy_source(c: Config, modules: list[str]) -> str:
    """Legacy fingerprints come from a separate environment that loads every
    module of the reviewed legacy list."""
    return lean_source(c, modules, "legacyPrints")


def is_fingerprint(value: str) -> bool:
    return re.fullmatch("[0-9a-f]{16}", value) is not None


def legacy_prints(text: str, modules: list[str] | None = None) -> dict[str, list[str]]:
    """Index raw and alias-expanded fingerprints separately. With `modules`,
    fail unless the run loaded exactly those legacy modules."""
    out: dict[str, list[str]] = {}
    loaded: set[str] = set()
    for line in text.splitlines():
        tag, _, rest = line.partition("\t")
        if tag == "legacy":
            fields = rest.split("\t")
            require(len(fields) == 3 and is_fingerprint(fields[0]) and is_fingerprint(fields[2]),
                    f"bad legacy line {line!r}")
            fp, name, expanded = fields
            out.setdefault(fp, []).append(name)
            out.setdefault("alias:" + expanded, []).append(name)
        elif tag == "legacymodule":
            loaded.add(rest)
    if modules is not None:
        require(loaded == set(modules), f"legacy fingerprints cover {sorted(loaded)}, "
                                        f"not every configured legacy module {sorted(modules)}")
    return {fp: sorted(set(ns)) for fp, ns in out.items()}


@dataclass
class Report:
    roots: dict[str, tuple[str, str, str]] = field(default_factory=dict)  # fp, sha, module
    imports: set[tuple[str, str]] = field(default_factory=set)
    consts: dict[str, tuple[str, str, str, str, str]] = field(default_factory=dict)  # module kind fp id via
    trust: set[tuple[str, str]] = field(default_factory=set)
    axioms: set[str] = field(default_factory=set)
    candidates: set[str] = field(default_factory=set)
    copies: set[tuple[str, str]] = field(default_factory=set)
    # Subject definitions Lean's own machinery made, which are not copy
    # candidates: name to how (EXEMPT_KINDS), what anchors it (an enumeration,
    # a recursor, a matcher, the definition whose `match` it compiles, or an
    # inductive), and the
    # legacy names of the same fingerprint (- for none).
    exempt: dict[str, tuple[str, str, str]] = field(default_factory=dict)
    forbidden: set[tuple[str, str, str, str]] = field(default_factory=set)
    toolchain: str = ""

    @staticmethod
    def parse(text: str, legacy: dict[str, list[str]] | None = None) -> "Report":
        """Parse a report; `legacy` maps fingerprints to legacy names. A
        candidate is a copy of every legacy name matching either comparison."""
        r = Report()
        expanded: dict[str, str] = {}
        statements: dict[str, str] = {}
        pending: dict[str, tuple[str, str]] = {}
        for line in text.splitlines():
            tag, _, rest = line.partition("\t")
            f = rest.split("\t")
            if tag == "toolchain":
                r.toolchain = rest
            elif tag == "root":
                pending[f[0]] = (f[1], f[2])
            elif tag == "statement":
                statements[f[0]] = rest.split("\t", 1)[1]
            elif tag == "import":
                r.imports.add((f[0], f[1]))
            elif tag == "const":
                r.consts[f[0]] = (f[1], f[2], f[3], f[4], f[5])
            elif tag == "trust":
                r.trust.add((f[0], f[1]))
            elif tag == "axiom":
                r.axioms.add(f[0])
            elif tag == "candidate":
                require(len(f) == 2 and is_fingerprint(f[1]), f"bad candidate line {line!r}")
                r.candidates.add(f[0])
                expanded[f[0]] = f[1]
            elif tag == "exempt":
                require(f[0] in EXEMPT_KINDS and len(f) == 4 and is_fingerprint(f[3]),
                        f"bad exempt line {line!r}")
                expanded[f[1]] = f[3]
                r.exempt[f[1]] = (f[0], f[2], "")
            elif tag == "forbidden":
                r.forbidden.add((f[0], f[1], f[2], f[3]))
        for name, (fp, module) in pending.items():
            require(name in statements, f"no statement printed for {name}")
            sha = hashlib.sha256(statements[name].encode()).hexdigest()
            r.roots[name] = (fp, sha, module)
        require(bool(r.toolchain) and bool(r.roots), "DepAudit printed no report")

        def matches(n: str) -> list[str]:
            index = legacy or {}
            return sorted(set(index.get(r.consts[n][2], [])) | set(index.get("alias:" + expanded[n], [])))

        for n in r.candidates:
            for match in matches(n):
                r.copies.add((n, match))
        for n, (kind, anchor, _) in r.exempt.items():
            r.exempt[n] = (kind, anchor, ",".join(matches(n)) or "-")
        return r

    def modules(self) -> dict[str, str]:
        out: dict[str, str] = {}
        for module, _, _, _, via in self.consts.values():
            if out.get(module) != "kernel":
                out[module] = via
        return out

    def inventory(self) -> list[str]:
        mods = self.modules()
        lines = [*HEADER, f"toolchain\t{self.toolchain}"]
        lines += sorted(f"root\t{n}\t{fp}\t{sha}\t{m}" for n, (fp, sha, m) in self.roots.items())
        lines += sorted(f"import\t{r}\t{m}" for r, m in self.imports)
        lines += sorted(f"module\t{m}\t{v}" for m, v in mods.items())
        lines += sorted(f"const\t{n}\t{m}\t{k}\t{fp}\t{i}\t{v}"
                        for n, (m, k, fp, i, v) in self.consts.items())
        lines += sorted(f"trust\t{n}\t{t}" for n, t in self.trust)
        lines += sorted(f"axiom\t{n}" for n in self.axioms)
        lines += sorted(f"copy\t{n}\t{l}" for n, l in self.copies)
        lines += sorted(f"exempt\t{k}\t{n}\t{a}\t{l}" for n, (k, a, l) in self.exempt.items())
        lines += sorted(f"forbidden\t{n}\t{m}\t{v}\t{p}" for n, m, v, p in self.forbidden)
        return lines


def failures(r: Report, c: Config) -> list[str]:
    """Verdicts that fail whatever the reviewed inventory says."""
    out = [f"forbidden {n} from {m} ({v}): {p}" for n, m, v, p in sorted(r.forbidden)]
    used = set(r.modules())
    for root, m in sorted(r.imports):
        if under(m, c.forbid) and m not in used:
            out.append(f"forbidden import {m} of {root} (import-only)")
    for n, l in sorted(r.copies):
        if c.shared.get((n, l)) != r.consts[n][3]:
            out.append(f"copy {n} of legacy {l}")
    # A reviewed match that is gone or whose subject changed fails closed:
    # the review no longer covers it. A further legacy definition of the
    # pinned fingerprint is a copy line the pin does not cover.
    for (n, l), ident in sorted(c.shared.items()):
        if (n, l) not in r.copies or r.consts[n][3] != ident:
            out.append(f"stale shared {n} of legacy {l} {ident}")
    out += [f"axiom {a} is not allowed" for a in sorted(r.axioms) if a not in c.axioms]
    for n, t in sorted(r.trust):
        if t == "unsafe" and r.consts.get(n, ("", "", "", "", ""))[4] == "kernel":
            out.append(f"unsafe {n} in the kernel closure")
    return out


def diff(reviewed: list[str], current: list[str]) -> list[str]:
    """Per-key changes: `+` new, `-` gone, `~` changed. A line's key is its
    tag and first field."""
    def keyed(lines: list[str]) -> dict[tuple[str, ...], str]:
        out = {}
        for line in lines:
            if line.startswith("#"):
                continue
            f = line.split("\t")
            key = tuple(f[:3]) if f[0] in ("import", "trust", "copy", "exempt") else tuple(f[:2])
            out[key] = line
        return out
    a, b = keyed(reviewed), keyed(current)
    out = [f"- {a[k]}" for k in sorted(a.keys() - b.keys())]
    out += [f"+ {b[k]}" for k in sorted(b.keys() - a.keys())]
    out += [f"~ {a[k]}\n  -> {b[k]}" for k in sorted(a.keys() & b.keys()) if a[k] != b[k]]
    return out


@dataclass
class Result:
    report: Report
    failures: list[str]
    changes: list[str]

    @property
    def ok(self) -> bool:
        return not self.failures and not self.changes


def audit(runner: Path, lean_path: str, c: Config, out: Path, write_inventory: bool) -> Result:
    require(not out.exists(), f"{out} exists")
    modules: list[str] = []
    if c.legacy:
        # Coverage is decided before any Lean run, from the reviewed list.
        modules = read_legacy_list(c)
        compiled = {m for ms in legacy_modules(lean_path, c.legacy).values() for m in ms}
        missing = sorted(set(modules) - compiled)
        require(not missing, f"listed legacy modules not compiled on the Lean path: {missing[:20]} "
                             f"({len(missing)} in all)")
        stale = sorted(compiled - set(modules))
        require(not stale, f"compiled legacy modules missing from the list: {stale[:20]}")
    out.mkdir(parents=True)
    tool = build_tool(runner, out)
    work = out / "run"
    work.mkdir()
    (work / "Audit.lean").write_text(audit_source(c))
    text = run_lean(runner, f"{tool}:{lean_path}", work, "Audit.lean")
    (work / "report.txt").write_text(text)
    legacy: dict[str, list[str]] = {}
    if c.legacy:
        (work / "Legacy.lean").write_text(legacy_source(c, modules))
        prints = run_lean(runner, f"{tool}:{lean_path}", work, "Legacy.lean")
        (work / "legacy.txt").write_text(prints)
        legacy = legacy_prints(prints, modules)
    report = Report.parse(text, legacy)
    lines = report.inventory()
    (out / "inventory.txt").write_text("\n".join(lines) + "\n")
    changes: list[str] = []
    if write_inventory:
        require(c.inventory is not None, "no inventory path in the config")
        c.inventory.write_text("\n".join(lines) + "\n")
    elif c.inventory is None or not c.inventory.exists():
        changes = ["no reviewed inventory"]
    else:
        changes = diff(c.inventory.read_text().splitlines(), lines)
    return Result(report, failures(report, c), changes)


def show(result: Result) -> None:
    for f in result.failures:
        print(f"FAIL {f}")
    for ch in result.changes:
        print(ch)
    print("PASS" if result.ok else "FAIL")


def main(argv: list[str]) -> int:
    if len(argv) >= 5 and argv[0] == "audit":
        runner, lean_path, config, out = Path(argv[1]), argv[2], Path(argv[3]), Path(argv[4])
        result = audit(runner, lean_path, Config.parse(config), out, "--inventory" in argv[5:])
        show(result)
        return 0 if result.ok else 1
    if len(argv) == 4 and argv[0] == "controls":
        import dep_audit_controls
        return dep_audit_controls.run(Path(argv[1]), argv[2], Path(argv[3]))
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
