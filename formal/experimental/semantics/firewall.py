"""Check that the core semantics modules import only the source vocabulary.

Usage: python3 -B firewall.py MODULE...
       python3 -B firewall.py --generic MODULE...
       python3 -B firewall.py --domain MODULE...
       python3 -B firewall.py --self-test

`--generic` checks the generic #581 modules, which may import only the semantics'
`SemSystem`, `SemCheck`, `SemVerdict` and `SemDomain`, the classifier's `ScopeClassify` and
`ScopeReceipt`, and the production checker: no fixture, control or joint module.
`--domain` checks the instance modules, which may also import `SemOutcome`,
`SemVerdictControls` and the classifier's `ScopeReceiptJoint`.

Comments are removed (block comments nest), then every `import` keyword anywhere in the
file, indented or not and with or without `public` or `meta` before it, contributes the
module names that follow it, `«»` quoting removed. Any name outside the allowed set fails
the check.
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
    "SemCheck",
}
# The generic domain modules: no fixture, control or joint module, directly or through
# these imports.
GENERIC_ALLOWED = {
    "SemSystem", "SemCheck", "SemVerdict", "SemEngine", "SemDomain", "SemOutcome", "ScopeClassify",
    "ScopeReceipt", "Surface.Check.Model",
}
# The instances and controls on top of them.
DOMAIN_ALLOWED = GENERIC_ALLOWED | {"SemCorrupt", "SemVerdictControls", "ScopeReceiptJoint"}
NAME = re.compile(r"(?:[^\W\d]|«)\S*")
# Words that may follow `import` before the module names.
AFTER_IMPORT = {"all"}
# A module name list ends at the next command.
COMMANDS = {
    "import", "prelude", "namespace", "open", "section", "end", "def", "theorem", "lemma",
    "abbrev", "structure", "inductive", "class", "instance", "mutual", "set_option",
    "universe", "variable", "noncomputable", "private", "protected", "partial", "unsafe",
    "example", "axiom", "opaque", "deriving", "attribute", "macro", "syntax", "notation",
    "elab", "initialize", "export", "omit", "include", "public", "meta",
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
        while j < len(tokens) and tokens[j] in AFTER_IMPORT:
            j += 1
        while j < len(tokens) and NAME.fullmatch(tokens[j]) and tokens[j] not in COMMANDS:
            found.append(tokens[j].replace("«", "").replace("»", ""))
            j += 1
    return found


SELF_TEST = [
    ("import Surface.Syntax\nimport ScopeIdentity\nnamespace X", []),
    ("import «Checker».Y\nnamespace X", ["Checker.Y"]),
    ("public meta import SemValue\nnamespace X", []),
    ("  import Foo\nnamespace X", ["Foo"]),
    ("/- import Foo /- nested -/ -/ import SemValue\nopen X", []),
    ("-- import Foo\nimport SemValue", []),
    ("import SemValue Foo\nnamespace X", ["Foo"]),
    ("import all SemValue\nnamespace X", []),
    ("import SemValue\npublic import Foo\nnamespace X", ["Foo"]),
    ("import αChecker\nnamespace X", ["αChecker"]),
]


def self_test() -> int:
    bad = 0
    for text, want in SELF_TEST:
        got = [name for name in imports(text) if name not in ALLOWED]
        if got != want:
            print(f"firewall self-test: {text!r} gave {got}, expected {want}", file=sys.stderr)
            bad += 1
    return 1 if bad else 0


def main() -> int:
    if sys.argv[1:] == ["--self-test"]:
        return self_test()
    allowed, modules = ALLOWED, sys.argv[1:]
    if modules[:1] == ["--domain"]:
        allowed, modules = DOMAIN_ALLOWED, modules[1:]
    elif modules[:1] == ["--generic"]:
        allowed, modules = GENERIC_ALLOWED, modules[1:]
    bad = False
    for module in modules:
        for name in imports(Path(f"{module}.lean").read_text()):
            if name not in allowed:
                print(f"firewall: {module} imports {name}", file=sys.stderr)
                bad = True
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
