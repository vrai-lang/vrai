"""Compile the B1 action rules against the pinned scalar library, and audit their axioms."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent / "b1provider"))
import build  # noqa: E402
from library import compiler  # noqa: E402

# The modules in the order in which they compile, each with every theorem that is written in it.
THEOREMS = json.loads((HERE / "theorems.json").read_text(encoding="utf-8"))
P2: dict[str, list[str]] = THEOREMS["p2"]
RULES: dict[str, list[str]] = THEOREMS["b1rules"]
# Names that Lean derives from a definition. Their axioms are audited like all others.
DERIVED = re.compile(r"\.match_\d+\.|\.eq_def$")
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
# It imports the objects as data, so nothing that a module defines or prints can change the answer.
AUDIT = """import Lean
open Lean
def main (args : List String) : IO Unit := do
  let some cut := args.idxOf? "--" | throw (.userError "usage: axioms -- modules")
  let allowed := args.take cut |>.map String.toName
  let modules := args.drop (cut + 1) |>.map String.toName
  initSearchPath (← findSysroot)
  let env ← importModules (modules.toArray.map fun m => { module := m }) {}
  let mut seen : NameSet := {}
  for module in modules do
    let some index := env.getModuleIdx? module | throw (.userError s!"no module {module}")
    let names := env.header.moduleData[index]!.constNames
    let mut todo := names.toList
    repeat
      let name :: rest := todo | break
      todo := rest
      if seen.contains name then continue
      seen := seen.insert name
      let some info := env.find? name | throw (.userError s!"no constant {name}")
      if info.isAxiom && !allowed.contains name then
        throw (.userError s!"{module}: unexpected axiom {name}")
      todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in names do
      let user := (privateToUserName? name).getD name
      if (env.find? name matches some (.thmInfo _)) && !user.isInternalDetail then
        IO.println s!"{module} {user}"
"""

SPECS = ROOT / "spock/specs"
CALLS = "any { self.bump(), self.bump(), self.flip() }"
# Graph name, source file, and the one exact change of a control.
GRAPHS: tuple[tuple[str, Path, tuple[str, str] | None], ...] = (
    ("die_hard", SPECS / "die_hard.spock", None),
    ("die_hard_guard", SPECS / "die_hard.spock", ("m < n", "n < m")),
    ("handshake", SPECS / "two_phase_handshake.spock", None),
    (
        "handshake_guard",
        SPECS / "two_phase_handshake.spock",
        ("self.p != self.c", "self.p == self.c"),
    ),
    ("hour_clock", SPECS / "hour_clock.spock", None),
    ("toggle", HERE / "toggle.spock", None),
    (
        "emptyDraw",
        HERE / "toggle.spock",
        ("Self { ..self, on: self.on }", "any d in 0..-9223372036854775808 { self }"),
    ),
    (
        "exclusiveMin",
        HERE / "toggle.spock",
        ("Self { ..self, on: self.on }", "any d: 0..-9223372036854775808 { self }"),
    ),
    (
        "intChoice",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any d in {2, 0} { require self.on || 7 / d > 1; Self { ..self, on: d > 0 } }",
        ),
    ),
    (
        "flagDraw",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any allow in {true} { require self.on && allow || 7 / 0 < 1; self }",
        ),
    ),
    (
        "inclusiveDraw",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any d in 0..=2 { require self.on || 7 / d > 1; Self { ..self, on: d > 0 } }",
        ),
    ),
    (
        "typedDraw",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any d: 0..=1 { require self.on || 7 / d > 1; Self { ..self, on: d > 0 } }",
        ),
    ),
    (
        "exclusiveType",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any d: 0..2 { require self.on || 7 / d > 1; Self { ..self, on: d > 0 } }",
        ),
    ),
    (
        "exclusiveDraw",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any d in 0..2 { require self.on || 7 / d > 1; Self { ..self, on: d > 0 } }",
        ),
    ),
    (
        "boundArms",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any b in {true, false} { { require !b || self.on || 7 / 0 < 1; self }, Self { ..self, on: b } }",
        ),
    ),
    (
        "rangeArms",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any d in 0..2 { Self { ..self, on: d > 0 }, { require self.on || 7 / d > 1; self } }",
        ),
    ),
    (
        "computedDraw",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any d in {7 / (if self.on { 1 } else { 0 })} { require d > 0; self }",
        ),
    ),
    (
        "computedRange",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any d in (1 - 1)..=(1 / (if self.on { 1 } else { 0 })) { Self { ..self, on: d > 0 } }",
        ),
    ),
    (
        "computedPair",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any d in {1 + 0, 0 / (if self.on { 1 } else { 0 })} { Self { ..self, on: d > 0 } }",
        ),
    ),
    (
        "computedFlags",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any d in {self.on, self.on || 7 / 0 > 0} { Self { ..self, on: d } }",
        ),
    ),
    (
        "flagMembership",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require (self.on in {true, true}) || 7 / 0 > 0; self",
        ),
    ),
    (
        "allFlags",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require all d in {true, false} { if d { 7 / 0 > 0 } else { !self.on } }; self",
        ),
    ),
    (
        "existsFlags",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require exists d in {true, false} { if d { 7 / 0 > 0 } else { self.on } }; self",
        ),
    ),
    (
        "quantSingleton",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require all d in {if self.on { 1 } else { 0 }} { 7 / d > 0 }; self",
        ),
    ),
    (
        "quantIntegers",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require exists d in {1, 0} { (d == 0 && self.on) || 7 / (1 - d) < 0 }; self",
        ),
    ),
    (
        "quantRanges",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require exists d in 0..3 { (d == 1 && self.on) || 7 / (2 - d) < 0 }; self",
        ),
    ),
    (
        "quantTyped",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require all d: 0..=2 { self.on || 7 / (2 - d) > 0 }; self",
        ),
    ),
    (
        "computedFlagMember",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require self.on in {self.on, self.on || 7 / 0 > 0}; self",
        ),
    ),
    (
        "computedIntMember",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require 1 in {2 - 1, 1 / (if self.on { 1 } else { 0 })}; self",
        ),
    ),
    (
        "quantComputedFlags",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require exists d in {true, self.on || 7 / 0 > 0} { d }; self",
        ),
    ),
    (
        "quantComputedInts",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require exists d in {2 - 1, 1 / (if self.on { 1 } else { 0 })} { d == 1 }; self",
        ),
    ),
    (
        "quantEndpoints",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require exists d in (1 - 1)..=(1 / (if self.on { 1 } else { 0 })) { d == 0 }; self",
        ),
    ),
    (
        "quantNot",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require !(exists d in {0, 1} { !self.on && 7 / d < 1 }); self",
        ),
    ),
    (
        "quantOr",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require self.on || (exists d in {0} { 7 / d < 1 }); self",
        ),
    ),
    (
        "quantAnd",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require !self.on && (exists d in {0} { 7 / d < 1 }); self",
        ),
    ),
    (
        "quantImplies",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require (exists d in {false} { d == self.on }) ==> 7 / 0 < 1; self",
        ),
    ),
    (
        "quantEq",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require (exists f in {true} { f == self.on }) == (all d in {0} { self.on || 7 / d < 1 }); self",
        ),
    ),
    (
        "quantNe",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require (all d in {0} { self.on || 7 / d < 1 }) != (exists f in {false} { f }); self",
        ),
    ),
    (
        "quantNested",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require !(!self.on && (exists d in {0} { 7 / d < 1 })); self",
        ),
    ),
    (
        "quantSingleMember",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require (exists d in {0} { self.on || 7 / d < 1 }) in {self.on}; self",
        ),
    ),
    (
        "quantPairMember",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require (exists d in {true} { d }) in {true, self.on || 7 / 0 < 1}; self",
        ),
    ),
    (
        "quantSingleItem",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require true in {(all d in {0} { self.on || 7 / d < 1 })}; self",
        ),
    ),
    (
        "quantPairItems",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require true in {(exists f in {true} { f }), (all d in {0} { self.on || 7 / d < 1 })}; self",
        ),
    ),
    (
        "quantIf",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require if (exists d in {true} { d == self.on }) { true } else { 7 / 0 < 1 }; self",
        ),
    ),
    (
        "quantElse",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require if self.on { true } else { all d in {0} { 7 / d < 1 } }; self",
        ),
    ),
    (
        "quantThen",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require if !self.on { exists d in {0} { 7 / d < 1 } } else { true }; self",
        ),
    ),
    (
        "quantLt",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require (if (exists f in {true} { f == self.on }) { 2 } else { 7 / 0 }) < 3; self",
        ),
    ),
    (
        "quantGt",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require (if (exists f in {true} { f == self.on }) { 2 } else { 7 / 0 }) > 1; self",
        ),
    ),
    (
        "quantGe",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require 2 >= (if (all f in {true} { f == self.on }) { 2 } else { 7 / 0 }); self",
        ),
    ),
    (
        "quantLe",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require (if (all f in {false} { f != self.on }) { 2 } else { 7 / 0 }) <= 2; self",
        ),
    ),
    (
        "quantDiv",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require 7 / (if (exists f in {true} { f == self.on }) { 2 } else { 0 }) < 4; self",
        ),
    ),
    (
        "quantRem",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require (-7) % (if (exists f in {true} { f == self.on }) { 2 } else { 0 }) < 0; self",
        ),
    ),
    (
        "quantMul",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require 9223372036854775807 * (if (exists f in {true} { f == self.on }) { 1 } else { 2 }) > 0; self",
        ),
    ),
    (
        "quantAdd",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require (if (all f in {true} { f == self.on }) { 0 } else { 1 }) + 9223372036854775807 > 0; self",
        ),
    ),
    (
        "quantSub",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require (-9223372036854775807) - (if (exists f in {true} { f == self.on }) { 1 } else { 2 }) < 0; self",
        ),
    ),
    (
        "quantIntEq",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require (if (all f in {true} { f == self.on }) { 3 } else { 7 / 0 }) == 3; self",
        ),
    ),
    (
        "quantIntNe",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require 2 != (if (exists f in {true} { f == self.on }) { 3 } else { 7 / 0 }); self",
        ),
    ),
    (
        "quantBody",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require all d in {1, 2} { exists e in {d} { self.on || 7 / (e - d) < 1 } }; self",
        ),
    ),
    (
        "quantDomainOne",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require exists f in {(all d in {0} { self.on || 7 / d < 1 })} { f }; self",
        ),
    ),
    (
        "quantDomainPair",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require exists f in {(exists e in {true} { e }), (all d in {0} { self.on || 7 / d < 1 })} { f }; self",
        ),
    ),
    (
        "quantDomainRange",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require exists i in 0..=(if (exists f in {true} { f == self.on }) { 2 } else { 7 / 0 }) { i == 2 }; self",
        ),
    ),
    (
        "quantChoiceRange",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any i in 0..=(if (exists f in {true} { f == self.on }) { 1 } else { 7 / 0 }) { Self { ..self, on: i == 0 } }",
        ),
    ),
    (
        "quantChoiceOne",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any flag in {(exists d in {0} { self.on || 7 / d < 1 })} { Self { ..self, on: flag } }",
        ),
    ),
    (
        "quantChoicePair",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any flag in {(exists f in {true} { f }), (all d in {0} { !self.on && 7 / d < 1 })} { Self { ..self, on: flag } }",
        ),
    ),
    (
        "conditionalPair",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any i in {2, if self.on { 1 } else { 7 / 0 }} { Self { ..self, on: i == 1 } }",
        ),
    ),
    (
        "nestedFirst",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require if (exists f in {true} { f }) { if self.on { true } else { 7 / 0 < 1 } } else { false }; self",
        ),
    ),
    (
        "nestedSelect",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "require if true { if self.on { true } else { 7 / 0 < 1 } } else { false }; self",
        ),
    ),
    (
        "conditionalJoin",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any d: 1..=1 { any i in {2, if self.on { d } else { 7 / 0 }} { Self { ..self, on: i == 1 } } }",
        ),
    ),
    (
        "intDraw",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any divisor in {0} { require self.on || 7 / divisor < 1; self }",
        ),
    ),
    (
        "sameFlag",
        HERE / "toggle.spock",
        ("Self { ..self, on: self.on }", "any chosen in {true, true} { Self { ..self, on: chosen } }"),
    ),
    (
        "flagChoice",
        HERE / "toggle.spock",
        (
            "require self.on || 7 / 0 < 1;\n                Self { ..self, on: self.on }",
            "any chosen in {true, false} { require !chosen || self.on || 7 / 0 < 1; "
            "Self { ..self, on: chosen } }",
        ),
    ),
    (
        "stutter",
        HERE / "toggle.spock",
        ("Self { ..self, on: self.on }", "self"),
    ),
    (
        "flagSet",
        HERE / "toggle.spock",
        ("self.on || 7 / 0 < 1", "self.on in {self.on || 7 / 0 < 1}"),
    ),
    ("calls", HERE / "calls.spock", None),
    (
        "actionIf",
        HERE / "calls.spock",
        (
            CALLS,
            "if 7 / self.b > 1 { let n = self.b; require n == 3; "
            "any { self.bump(), self.bump() } } else { self.flip() }",
        ),
    ),
    (
        "division",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "self.b in {0, 1} && 7 / self.a in {0, 1}"),
    ),
    (
        "comparison",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "7 / self.a < 7 % self.b"),
    ),
    (
        "disjunction",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "self.b < 1 || 7 / self.a < 1"),
    ),
    (
        "greater",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "7 / self.a > 7 % self.b"),
    ),
    (
        "atLeastGuard",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "7 / self.a >= 7 % self.b"),
    ),
    (
        "atMostGuard",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "7 / self.a <= 7 % self.b"),
    ),
    (
        "equalGuard",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "7 / self.a == 7 % self.b"),
    ),
    (
        "unequalGuard",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "7 / self.a != 7 % self.b"),
    ),
    (
        "negatedGuard",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "!(7 / self.a < 1)"),
    ),
    (
        "implication",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "self.b < 1 ==> 7 / self.a < 1"),
    ),
    (
        "productGuard",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "self.a * 9223372036854775807 > 0"),
    ),
    (
        "sumGuard",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "9223372036854775807 + 1 / self.a > 0"),
    ),
    (
        "differenceGuard",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "9223372036854775807 - 1 / self.a > 0"),
    ),
    (
        "localGuard",
        HERE / "calls.spock",
        ("require 7 % self.a in {0, 1}", "let divisor = self.a; require 7 / divisor > 1"),
    ),
    (
        "literalGuard",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "(false && 7 / 0 < 1) || (true && 7 / self.a < 1)"),
    ),
    (
        "branchGuard",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "if self.b < 1 { 7 / self.a > 1 } else { 7 % self.b == 1 }"),
    ),
    (
        "flagEq",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "(7 / self.a > 1) == self.on"),
    ),
    (
        "flagNe",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "(7 / self.a > 1) != self.on"),
    ),
    (
        "negativeGuard",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "self.a / -1 > -3"),
    ),
    (
        "singletonGuard",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "7 % self.a in {1}"),
    ),
    (
        "computedSetGuard",
        HERE / "calls.spock",
        ("7 % self.a in {0, 1}", "6 / self.a in {6 / self.b}"),
    ),
    (
        "calls_order",
        HERE / "calls.spock",
        (CALLS, "any { self.flip(), self.bump(), self.bump() }"),
    ),
    ("calls_once", HERE / "calls.spock", (CALLS, "any { self.bump(), self.flip() }")),
    ("calls_fault", HERE / "calls.spock", ("7 % self.a in", "7 % 2 in")),
    (
        "calls_forward",
        HERE / "calls.spock",
        ("Self { ..self, on: !self.on }", "self.divide()"),
    ),
    (
        "calls_recursive",
        HERE / "calls.spock",
        (CALLS, "any { self.bump(), self.some() }"),
    ),
)


def export(exporter: Path, work: Path) -> None:
    """Write each graph from the file as it is, or from a copy with one change."""
    for name, source, change in GRAPHS:
        text = source.read_text(encoding="utf-8")
        if change:
            if text.count(change[0]) != 1:
                raise ValueError(f"{name}: expected one {change[0]!r} in {source}")
            text = text.replace(*change)
        folder = work / f"{name}-source"
        folder.mkdir()
        (folder / source.name).write_text(text, encoding="utf-8")
        graph = subprocess.check_output(
            [exporter, "--inventory", source.name], cwd=folder
        )
        (work / f"{name}.json").write_bytes(graph)


def run(command: list[str | Path], work: Path, env: dict[str, str]) -> str:
    """The output of a Lean tool that succeeds and reports nothing on stderr."""
    done = subprocess.run(command, cwd=work, env=env, capture_output=True, text=True)
    if done.returncode or done.stderr:
        raise ValueError(f"{command[-1]} failed\n{done.stdout}{done.stderr}")
    return done.stdout


def check_modules(
    lean: Path, expected: dict[str, list[str]], work: Path, path: str
) -> None:
    """Compile the modules in `work`, replay them in the kernel and audit every constant."""
    # The two tools without a compiler look for the objects of Lean at LEAN_SYSROOT.
    env = {"LEAN_PATH": path, "LEAN_SYSROOT": str(lean.parents[1])}
    flags = ["-j1", "-M4096", "-s65536", "-DwarningAsError=true"]
    for name in expected:
        source = f"{name}.lean"
        # Lean keeps no `example`, so nothing could audit one.
        if re.search(r"\bexample\b", (work / source).read_text(encoding="utf-8")):
            raise ValueError(f"{name}: an example is not audited, name it")
        # A module can turn a warning on, off, or into no error, but a sound one prints nothing.
        if output := run([lean, *flags, "-o", f"{name}.olean", source], work, env):
            raise ValueError(f"{name}: unexpected output\n{output}")
        # A module can also skip the kernel.
        run([lean.with_name("leanchecker"), name], work, env)
        print(f"checked {name}", flush=True)
    (work / "audit.lean").write_text(AUDIT, encoding="utf-8")
    command = [lean, "--run", "audit.lean", *AXIOMS, "--", *expected]
    found: dict[str, set[str]] = {name: set() for name in expected}
    for line in run(command, work, env).splitlines():
        name, theorem = line.split(" ", 1)
        if not DERIVED.search(theorem):
            found[name].add(theorem)
    for name, theorems in expected.items():
        if missing_or_new := found[name] ^ set(theorems):
            missing, new = missing_or_new - found[name], missing_or_new & found[name]
            raise ValueError(
                f"{name}: missing {sorted(missing)}, not listed {sorted(new)}"
            )
    print(f"audited {sum(map(len, found.values()))} theorems", flush=True)


def check_list(folder: Path, names: set[str], library: set[str]) -> None:
    """Every module of the folder is compiled, and none has a name of the library."""
    present = {p.relative_to(folder).as_posix() for p in folder.rglob("*.lean")}
    if present != (listed := {f"{name}.lean" for name in names}):
        raise ValueError(f"modules not listed or not there: {present ^ listed}")
    # Lean takes the first match on its path, so a clash can make an import cycle.
    if clash := names & library:
        raise ValueError(f"names of the pinned library: {sorted(clash)}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path, help="output of b1provider/build.py")
    parser.add_argument("lean", type=Path)
    parser.add_argument("exporter", type=Path, help="surface_ast_dump")
    args = parser.parse_args()
    library, lean = args.library.absolute(), args.lean.absolute()
    compiler(lean)
    modules = build.inventory()
    check_list(HERE, set(RULES), {m.stem for m in modules})
    pins = {m.stem + ".olean": m.object for m in modules}
    build.check_tree(library, pins)
    with TemporaryDirectory(prefix="b1rules-") as scratch:
        work = Path(scratch)
        export(args.exporter.absolute(), work)
        for folder, names in ((HERE.parent / "p2", P2), (HERE, RULES)):
            for name in names:
                source = f"{name}.lean"
                (work / source).write_bytes((folder / source).read_bytes())
        check_modules(lean, {**P2, **RULES}, work, f"{work}:{library}")
    build.check_tree(library, pins)


if __name__ == "__main__":
    main()
