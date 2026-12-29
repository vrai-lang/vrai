"""Fail on drift in Rust declarations and in the manually classified lowering surface."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

from cases import HERE

CRATES = Path("spock/crates")
TYPES = CRATES / "spock_types"
IR = CRATES / "spock_ir/src"
SYNTAX = CRATES / "spock_syntax/src"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def variants(source):
    # In these files declarations end at column zero. Split only top-level
    # commas, so struct fields, generics and inline tuple variants stay intact.
    source = re.sub(r"//[^\n]*|/\*.*?\*/|#\[[^]]*\]", "", source, flags=re.S)
    for match in re.finditer(r"^pub enum (\w+)[^{]*\{", source, re.M):
        depth = 0
        start = match.end()
        for i in range(start, len(source)):
            char = source[i]
            if depth == 0 and char in ",}":
                item = source[start:i].strip()
                if item:
                    name = re.match(r"\w+", item)
                    require(name, item)
                    yield match[1] + "." + name[0]
                if char == "}":
                    break
                start = i + 1
            elif char in "{(<[":
                depth += 1
            elif char in "})>]" and source[i-1:i+1] != "->":
                depth -= 1
        else:
            raise ValueError(match[1])


def setting_keys(source):
    header = re.search(r"^const SETTINGS:\s*&\[&str\]\s*=\s*&\[", source, re.M)
    require(header, "unsupported SETTINGS declaration")
    pos = header.end()

    def take(pattern):
        nonlocal pos
        while True:
            space = re.compile(r"\s+|//[^\n]*").match(source, pos)
            if space:
                pos = space.end()
            elif source.startswith("/*", pos):
                # Rust block comments nest and may contain the array terminator.
                depth = 1
                for marker in re.compile(r"/\*|\*/").finditer(source, pos + 2):
                    depth += 1 if marker[0] == "/*" else -1
                    if not depth:
                        pos = marker.end()
                        break
                else:
                    raise ValueError("unterminated SETTINGS comment")
            else:
                break
        match = re.compile(pattern).match(source, pos)
        if match:
            pos = match.end()
        return match

    seen = set()
    while not take(r"\]"):
        # Inventory all feature combinations. Attribute strings are not keys.
        while take(r'#\s*\[\s*cfg\s*\([\w\s(),"=-]+\)\s*\]'):
            pass
        key = take(r'"([^"\\\n]+)"')
        require(key, f"unsupported SETTINGS entry near {source[pos:pos+40]!r}")
        require(key[1] not in seen, f"duplicate setting {key[1]}")
        seen.add(key[1])
        yield key[1]
        if not take(","):
            require(take(r"\]"), "expected comma or ] in SETTINGS")
            break
    require(take(";"), "expected ; after SETTINGS")


def symbols():
    for path in [SYNTAX / "ast.rs", *sorted(IR.rglob("*.rs"))]:
        prefix = "ast" if path.name == "ast.rs" else "ir"
        for name in variants(path.read_text()):
            yield prefix + "." + name
    model = (IR / "lib.rs").read_text().split("pub struct Model {", 1)[1].split("\n}", 1)[0]
    for field in re.findall(r"^    pub (\w+):", model, re.M):
        yield "model." + field
    lower = (TYPES / "src/lower.rs").read_text()
    for key in setting_keys(lower):
        yield "setting." + key
    for flag in re.findall(r"^(experimental-[\w-]+) =", (TYPES / "Cargo.toml").read_text(), re.M):
        yield "flag." + flag
    methods = lower.split("fn method_expr(", 1)[1].split("\n    }", 1)[0]
    for receivers, names in re.findall(r'^ +\((Type::.+?), ("\w+"(?: \| "\w+")*)\)', methods, re.M):
        for receiver in re.findall(r"Type::(\w+)", receivers):
            for method in re.findall(r'"(\w+)"', names):
                yield f"overload.{receiver}.{method}"
    hofs = (TYPES / "src/lower/hofs.rs").read_text()
    for name, body in re.findall(r"fn (\w+)_method\(.*?\n(.*?)^    }", hofs, re.S | re.M):
        for arm in re.findall(r'^ +("[a-z_]+"(?: \| "[a-z_]+")*) =>', body, re.M):
            for key in re.findall(r'"(\w+)"', arm):
                yield "method." + name.split("_")[0] + "." + key


def fingerprints():
    paths = [TYPES / "Cargo.toml", CRATES / "spock/Cargo.toml"]
    for root in (SYNTAX, IR, TYPES / "src"):
        paths.extend(sorted(p for p in root.rglob("*.rs")
                            if not {"formatter", "formatter.rs", "tests.rs", "tests_check.rs"} & set(p.parts)))
    return "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p}\n" for p in paths)


def load_catalog(entries, observed):
    rows = {}
    mapped = []
    for line in entries.splitlines():
        area, key, context, sources = line.split("\t")
        require(key not in rows, f"duplicate row {key}")
        rows[key] = (area, context, sources)
        if sources != "-":
            origins = [s.rsplit(".", 1)[0] for s in sources.split()]
            require(len(origins) == len(set(origins)) or
                    sources == "ast.ClosureStyle.Fn ast.ClosureStyle.Pipe", f"merged variants in {key}")
            mapped.extend(sources.split())
    require(Counter(mapped) == Counter(observed), f"unmapped {Counter(observed) - Counter(mapped)}, "
            f"stale or repeated {Counter(mapped) - Counter(observed)}")
    require(len(mapped) == len(set(mapped)), "duplicate symbol")
    return rows


def inventory():
    entries = (HERE / "catalog.tsv").read_text()
    rows = load_catalog(entries, list(symbols()))
    require(fingerprints() == (HERE / "sources.sha256").read_text(),
            "source drift, reconcile lowering, flags and imports")
    require(sha256(entries.encode()).hexdigest() == (HERE / "version.txt").read_text().split()[1],
            "catalog changed, version and explain additions, mergers and retirements")
    return rows
