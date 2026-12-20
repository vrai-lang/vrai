"""Check that the core semantics modules import only the source vocabulary.

Usage: python3 -B firewall.py MODULE...

Comments are removed (block comments nest), then every `import` keyword anywhere in the
file, indented or not, contributes the module names that follow it. Any name outside the
allowed set fails the check.
"""
import re
import sys
from pathlib import Path

ALLOWED = {
    "Surface.Syntax",
    "ScopeIdentity",
    "SemObservation",
    "SemValue",
    "SemFrame",
    "SemEval",
    "SemSystem",
}
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*")
MODIFIERS = {"public", "meta", "all"}
# A module name list ends at the next command.
COMMANDS = {
    "import", "prelude", "namespace", "open", "section", "end", "def", "theorem", "lemma",
    "abbrev", "structure", "inductive", "class", "instance", "mutual", "set_option",
    "universe", "variable", "noncomputable", "private", "protected", "partial", "unsafe",
    "example", "axiom", "opaque", "deriving", "attribute", "macro", "syntax", "notation",
    "elab", "initialize", "export", "omit", "include",
}


def strip_comments(text: str) -> str:
    out = []
    i = depth = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def imports(text: str) -> list[str]:
    tokens = strip_comments(text).split()
    found = []
    for i, tok in enumerate(tokens):
        if tok != "import":
            continue
        j = i + 1
        while j < len(tokens) and tokens[j] in MODIFIERS:
            j += 1
        while j < len(tokens) and NAME.fullmatch(tokens[j]) and tokens[j] not in COMMANDS:
            found.append(tokens[j])
            j += 1
    return found


def main() -> int:
    bad = False
    for module in sys.argv[1:]:
        for name in imports(Path(f"{module}.lean").read_text()):
            if name not in ALLOWED:
                print(f"firewall: {module} imports {name}", file=sys.stderr)
                bad = True
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
