#!/usr/bin/env python3
"""Seeded generator of small spock models aimed at the F0029-supported fragment.

ci/fuzz/gen.py writes match-heavy programs over one `State` record that the finite driver
refuses, so the general fuzz suite never reaches F0029. These programs instead combine what
the driver's recent rules cover: an atom carrier bound by the model, actor choices whose
bound arms call several actions, helper actions, generic helpers, checked Int and Nat
arithmetic, range types and range binders, maps keyed by atoms or ranges, sets, enums,
initial choices, invariants over quantifiers, state constraints and the deadlock policy.

Each program has one model `m`. State spaces stay far below the driver's 1,024-state cap.
Several knobs deliberately produce failures: a missing upper guard writes outside a range
type, a Nat debit larger than the balance faults, an Int near 2^63 overflows, a tight
invariant is violated, and guarded actions can deadlock. The generator is not an oracle;
the three checkers are compared with each other.

usage: gen.py SEED          (prints the program and, on stderr, its feature tags)
"""
from __future__ import annotations

import random
import sys
from dataclasses import dataclass, field

MAX_I64 = 9223372036854775807
CARRIER = "Port"


@dataclass
class Field:
    name: str
    ty: str
    init: list[str]                     # candidate initial values, the first is the default
    actions: list[tuple[str, str, str]]  # (name, parameter or "", body)
    preds: list[str]                    # Boolean predicates over self
    tags: set[str] = field(default_factory=set)
    atoms: bool = False                 # needs the carrier
    ranged: str = ""                    # range binder domain of the parameter, if any


@dataclass
class Program:
    seed: int
    source: str
    models: list[str]
    tags: set[str]


class Gen:
    def __init__(self, seed: int):
        self.rng = random.Random(seed)
        self.seed = seed
        self.tags: set[str] = set()
        self.record = self.rng.choice(("S", "Node", "Rack", "Meter"))

    def chance(self, p: float) -> bool:
        return self.rng.random() < p

    def pick(self, xs):
        return self.rng.choice(xs)

    # -- fields -------------------------------------------------------------------------------
    def write(self, f: str, expr: str, fields: list[str]) -> str:
        """A successor that changes one field: spread, `Self` or a full literal in any order."""
        style = self.pick(("spread", "spread", "self", "literal"))
        if style == "spread" or len(fields) == 1 and style == "literal":
            self.tags.add("spread")
            return f"{self.record} {{ ..self, {f}: {expr} }}"
        if style == "self":
            self.tags.add("self_constructor")
            return f"Self {{ ..self, {f}: {expr} }}"
        order = fields[:]
        self.rng.shuffle(order)
        self.tags.add("record_literal")
        return f"{self.record} {{ " + ", ".join(f"{g}: {expr if g == f else 'self.' + g}" for g in order) + " }"

    def generic(self, ty: str, expr: str, other: str) -> str:
        """Route a value through a generic helper; selecting `expr` either way."""
        if not self.chance(0.35):
            return expr
        self.tags.add("generic_helper")
        if self.chance(0.5):
            return f"Choice::<{ty}>::pick(true, {expr}, {other})"
        return f"Choice::<{ty}>::pick(false, {other}, {expr})"

    def counter(self, fields: list[str]) -> Field:
        k = self.pick((1, 2, 3))
        overflow = self.chance(0.25)
        if overflow:
            self.tags.add("int_overflow")
            start = MAX_I64 - self.pick((0, 1))
            body = f"{self.write('count', self.generic('Int', 'self.count + 1', 'self.count'), fields)}"
            guard = "        require self.count > 0;\n"
            return Field("count", "Int", [str(start)], [("inc", "", guard + "        " + body)],
                         ["self.count > 0", "self.count >= 9223372036854775806"], {"int_field"})
        guard = f"        require self.count < {k};\n"
        bumped = "self.count + 1"
        if self.chance(0.25):
            self.tags.add("plain_function")
            bumped = "clamp(self.count + 1)"
        inc = self.write("count", self.generic("Int", bumped, "self.count"), fields)
        actions = [("inc", "", guard + "        " + inc)]
        if self.chance(0.4):
            actions.append(("reset", "", "        " + self.write("count", "0", fields)))
        if self.chance(0.3):
            self.tags.add("int_negative")
            actions.append(("dec", "", f"        require self.count > 0 - {k};\n        "
                            + self.write("count", "self.count - 1", fields)))
        preds = [f"self.count <= {k}", f"self.count < {k}", "self.count >= 0", f"self.count != {k}",
                 f"self.count * 2 <= {2 * k}"]
        return Field("count", "Int", ["0", "1"], actions, preds, {"int_field"})

    def credit(self, fields: list[str]) -> Field:
        n = self.pick((1, 2))
        debit = self.pick((1, 1, 1, 2))
        if debit > 1:
            self.tags.add("nat_underflow_risk")
        expr = self.generic("Nat", f"self.credit - {debit}", "self.credit")
        if self.chance(0.6):
            self.tags.add("if_else")
            body = (f"        if self.credit > 0 {{ {self.write('credit', expr, fields)} }}"
                    " else { self }")
        else:
            body = f"        require self.credit >= 1;\n        {self.write('credit', expr, fields)}"
        actions = [("spend", "", body)]
        if self.chance(0.35):
            # An Int offset added to a Nat: the sum is Int and is checked when stored as Nat.
            self.tags.add("int_to_nat")
            offset = self.pick((0, 1, 2))
            actions.append(("adjust", "", f"        require self.credit < {n};\n        let d = 1 - {offset};\n        "
                            + self.write("credit", "self.credit + d", fields)))
        if self.chance(0.4):
            actions.append(("refill", "", f"        require self.credit < {n};\n        "
                            + self.write("credit", "self.credit + 1", fields)))
        preds = [f"self.credit <= {n}", "self.credit > 0", "self.credit >= 0"]
        return Field("credit", "Nat", [str(n), "0"], actions, preds, {"nat_field", "nat_arith"})

    def flag(self, fields: list[str]) -> Field:
        actions = [("toggle", "", "        " + self.write("flag", "!self.flag", fields))]
        if self.chance(0.4):
            actions.append(("raise_flag", "", "        require !self.flag;\n        "
                            + self.write("flag", "true", fields)))
        return Field("flag", "Bool", ["false", "true"], actions, ["!self.flag", "self.flag || !self.flag"],
                     {"bool_field"})

    def fill(self, fields: list[str]) -> Field:
        limit = self.pick((1, 2))
        guard = f"        require self.fill[p] < {limit};\n" if self.chance(0.85) else ""
        add = self.write("fill", f"self.fill.update(p, self.fill[p] + 1)", fields)
        actions = [("add", "p", guard + "        " + add)]
        if self.chance(0.6):
            actions.append(("clear", "p", "        " + self.write("fill", "self.fill.update(p, 0)", fields)))
        preds = [f"all q: {CARRIER} {{ self.fill[q] <= {limit} }}",
                 f"exists q: {CARRIER} {{ self.fill[q] == 0 }}",
                 f"all q: {CARRIER} {{ self.fill[q] >= 0 }}"]
        init = f"{{ i -> 0 for i: {CARRIER} }}"
        return Field("fill", f"Map<{CARRIER}, 0..={limit}>", [init], actions, preds,
                     {"map_atom_key", "map_comprehension", "map_update", "range_type"}, atoms=True)

    def level(self, fields: list[str]) -> Field:
        lo = self.pick((0, 2))
        hi = lo + 1
        domain = f"{lo}..={hi}"
        binder = self.pick((f"{lo}..={hi}", f"{lo}..{hi + 1}"))
        cap = self.pick((1, 2))
        init = self.pick((f"{{ i -> 0 for i in {domain} }}", f"{{ j -> 0 for j: {domain} }}"))
        bump = self.write("level", f"self.level.update(i, self.level[i] + 1)", fields)
        actions = [("bump", "i", f"        require self.level[i] < {cap};\n        {bump}")]
        if self.chance(0.4):
            other = lo + hi
            move = self.write("level", f"self.level.update(i, self.level[i] - 1).update({other} - i, "
                                       f"self.level[{other} - i] + 1)", fields)
            actions.append(("shift", "i", f"        require self.level[i] > 0;\n"
                            f"        require self.level[{other} - i] < {cap};\n        {move}"))
            self.tags.add("update_chain")
        preds = [f"self.level[{lo}] + self.level[{hi}] <= {2 * cap}",
                 f"self.level[{lo}] + self.level[{hi}] < {cap}",
                 f"all i: {domain} {{ self.level[i] >= 0 }}"]
        return Field("level", f"Map<{domain}, Int>", [init], actions, preds,
                     {"map_range_key", "range_binder", "map_comprehension", "map_update"},
                     ranged=binder)

    def mode(self, fields: list[str]) -> Field:
        actions = [("start", "", "        require self.mode == Fresh;\n        "
                    + self.write("mode", "Used", fields)),
                   ("finish", "", "        if self.mode == Used { "
                    + self.write("mode", "Done", fields) + " } else { self }")]
        return Field("mode", "Mode", ["Fresh", "Used"], actions,
                     ["self.mode != Done", "self.mode == Fresh || self.mode == Used || self.mode == Done"],
                     {"enum_field", "if_else"})

    def slot(self, fields: list[str]) -> Field:
        guard = "        require self.slot < 2;\n" if self.chance(0.8) else ""
        actions = [("step", "", guard + "        " + self.write("slot", "self.slot + 1", fields))]
        return Field("slot", "0..=2", ["0", "1"], actions, ["self.slot <= 1", "self.slot >= 0"],
                     {"range_type", "range_scalar"})

    def seen(self, fields: list[str]) -> Field:
        # Finite union, sometimes with operands that repeat an element.
        union = self.pick(("self.seen | {p}", "self.seen | {p} | {p}", "{p, p} | self.seen",
                           "self.seen | self.seen | {p}"))
        tags = {"set_field", "union_duplicates"} if union != "self.seen | {p}" else {"set_field"}
        actions = [("see", "p", "        require !(p in self.seen);\n        "
                    + self.write("seen", union, fields))]
        # Difference stays outside the first graduation; F0029 is expected to refuse it.
        if self.chance(0.25):
            actions.append(("forget", "p", "        require p in self.seen;\n        "
                            + self.write("seen", "self.seen - {p}", fields)))
        preds = [f"exists q: {CARRIER} {{ !(q in self.seen) }}", f"all q: {CARRIER} {{ q in self.seen || true }}"]
        return Field("seen", f"Set<{CARRIER}>", ["{}"], actions, preds, tags, atoms=True)

    def tier(self, fields: list[str]) -> Field:
        """A field of the literal range alias `Tier = 0..=TOP`, used as a binder too."""
        self.alias_top = top = self.pick((1, 2))
        guard = f"        require self.tier < {top};\n" if self.chance(0.75) else ""
        actions = [("raise", "", guard + "        " + self.write("tier", "self.tier + 1", fields))]
        if self.chance(0.5):
            actions.append(("settle", "t", "        require t < self.tier;\n        "
                            + self.write("tier", "t", fields)))
        preds = [f"self.tier <= {top}", f"self.tier < {top}", "all t: Tier { t <= self.tier || t > self.tier }"]
        return Field("tier", "Tier", ["0", str(top)], actions, preds, {"range_alias"})

    def log(self, fields: list[str]) -> Field:
        cap = self.pick((1, 2))
        actions = [("record", "", f"        require self.log.len() < {cap};\n        "
                    + self.write("log", "self.log.push(self.log.len())", fields))]
        preds = [f"self.log.len() <= {cap}", "self.log.len() < 1"]
        return Field("log", "Seq<Int>", ["[]", "[0]"], actions, preds, {"seq_field"})

    def owner(self, fields: list[str]) -> Field:
        actions = [("grab", "p", "        require p != self.owner;\n        "
                    + self.write("owner", "p", fields))]
        preds = [f"exists q: {CARRIER} {{ q == self.owner }}", f"all q: {CARRIER} {{ q == self.owner }}"]
        return Field("owner", CARRIER, ["p"], actions, preds, {"atom_field"}, atoms=True)

    # -- program ------------------------------------------------------------------------------
    def program(self) -> Program:
        kinds = ["counter", "credit", "flag", "fill", "level", "mode", "slot", "seen", "owner", "log", "tier"]
        chosen = self.rng.sample(kinds, self.pick((1, 2, 2, 3)))
        if "fill" in chosen and "level" in chosen and len(chosen) == 3:
            chosen.remove("level")
        names = {"counter": "count", "credit": "credit", "flag": "flag", "fill": "fill",
                 "level": "level", "mode": "mode", "slot": "slot", "seen": "seen", "owner": "owner", "log": "log",
                 "tier": "tier"}
        fields = [names[k] for k in chosen]
        built = [getattr(self, k)(fields) for k in chosen]
        for f in built:
            self.tags |= f.tags
        carrier = any(f.atoms for f in built) or self.chance(0.3)
        size = self.pick((1, 2, 2)) if carrier else 0
        r = self.record

        # Initial state: a literal, or a choice among literals.
        def literal(values: dict[str, str]) -> str:
            return f"{r} {{ " + ", ".join(f"{f.name}: {values[f.name]}" for f in built) + " }"

        defaults = {f.name: f.init[0] for f in built}
        choosable = [f for f in built if len(f.init) > 1]
        if choosable and self.chance(0.4):
            f = self.pick(choosable)
            self.tags.add("initial_choice")
            if self.chance(0.5):
                values = ", ".join(f.init)
                self.tags.add("set_binder")
                init = f"any k in {{{values}}} {{ {literal({**defaults, f.name: 'k'})} }}"
            else:
                init = "any {\n            " + ",\n            ".join(
                    literal({**defaults, f.name: v}) for v in f.init) + ",\n        }"
        else:
            init = literal(defaults)
        if any(f.init == ["p"] for f in built):
            # An atom-valued field starts at every atom: one initial state per atom.
            self.tags |= {"initial_choice", "atom_start"}
            init = f"any p: {CARRIER} {{ {init} }}"

        # Actions and the choice among them.
        lines = []
        atom_arms, plain_arms, range_arms = [], [], []
        for f in built:
            for name, param, body in f.actions:
                if param == "p":
                    sig, call = f"(self, p: {CARRIER})", f"self.{name}(p)"
                    atom_arms.append(call)
                elif param == "i":
                    lo, hi = f.ranged.replace("..=", " ").replace("..", " ").split()
                    hi_incl = int(hi) if "..=" in f.ranged else int(hi) - 1
                    sig, call = f"(self, i: {lo}..={hi_incl})", f"self.{name}(i)"
                    range_arms.append((call, f.ranged))
                elif param == "t":
                    sig, call = "(self, t: Tier)", f"self.{name}(t)"
                    range_arms.append((call, "Tier"))
                else:
                    sig, call = "(self)", f"self.{name}()"
                    plain_arms.append(call)
                lines.append(f"    action {name}{sig} -> {r} {{\n{body}\n    }}")
        groups = []
        if atom_arms:
            arms = atom_arms + ([self.pick(plain_arms)] if plain_arms and self.chance(0.5) else [])
            self.rng.shuffle(arms)
            self.tags.add("actor_choice")
            if len(arms) > 1:
                self.tags.add("bound_multi_arm")
            choice = f"any p: {CARRIER} {{ " + ", ".join(arms) + " }"
            if self.chance(0.4):
                self.tags.add("helper_action")
                lines.append(f"    action route(self) -> {r} {{ {choice} }}")
                choice = "self.route()"
            groups.append(choice)
            plain_arms = [a for a in plain_arms if a not in arms]
        for call, binder in range_arms:
            self.tags.add("range_binder")
            var = "t" if binder == "Tier" else "i"
            groups.append(f"any {var}: {binder} {{ {call} }}")
        groups += plain_arms
        if self.chance(0.15):
            groups.append("self")
            self.tags.add("stutter_arm")
        self.rng.shuffle(groups)
        nxt = groups[0] if len(groups) == 1 else "any { " + ", ".join(groups) + " }"
        if len(groups) > 1:
            self.tags.add("any_arms")

        # Predicates: invariants, maybe a constraint, maybe a mixed Int/Nat predicate.
        preds = []
        for f in built:
            preds.append((f"{f.name}_ok", f.preds[0] if self.chance(0.55) else self.pick(f.preds)))
        names_ = {f.name for f in built}
        if {"count", "credit"} <= names_ and self.chance(0.5):
            self.tags.add("mixed_int_nat")
            preds.append(("mixed", self.pick(("self.credit + self.count <= 5",
                                               "self.count - self.credit < 3"))))
        if self.chance(0.25):
            self.tags.add("generic_predicate")
            p = preds[0]
            preds.append(("chosen", f"Choice::<Bool>::pick(true, {p[1]}, false)"))
        constraint = None
        if self.chance(0.2):
            f = self.pick(built)
            constraint = ("admits", self.pick(f.preds))
            self.tags.add("constraint")
        invariants = self.rng.sample(preds, self.pick((1, len(preds))) if len(preds) > 1 else 1)
        for name, body in preds + ([constraint] if constraint else []):
            lines.append(f"    fn {name}(self) -> Bool {{ {body} }}")

        inductive = None
        if self.chance(0.12):
            inductive = self.pick(preds)[0]
            self.tags.add("inductive")
        deadlock = self.pick((None, "false", "true"))
        if deadlock:
            self.tags.add(f"deadlock_{deadlock}")
        if len(invariants) > 1:
            self.tags.add("several_invariants")

        out = []
        if carrier:
            out.append(f"type {CARRIER};")
            self.tags.add("atom_carrier")
        if "mode" in names_:
            out.append("type Mode = | Fresh | Used | Done")
        if "tier" in names_:
            out.append(f"type Tier = 0..={self.alias_top};")
        uses_generic = "Choice::<" in "\n".join(lines) or "Choice::<" in nxt
        if uses_generic:
            out.append("struct Choice<T> { value: T }\nimpl<T> Choice<T> {\n"
                       "    fn pick(test: Bool, a: T, b: T) -> T { if test { a } else { b } }\n}")
        if "clamp(" in "\n".join(lines):
            out.append("fn clamp(x: Int) -> Int { if x < 0 { 0 } else { x } }")
        out.append(f"struct {r} {{ " + ", ".join(f"{f.name}: {f.ty}" for f in built) + " }")
        out.append(f"impl {r} {{\n    action init() -> {r} {{\n        {init}\n    }}\n"
                   + "\n".join(lines)
                   + f"\n    action next(self) -> {r} {{ {nxt} }}\n}}")
        model = ["model m {"]
        if carrier:
            atoms = ", ".join(f"p{i}" for i in range(1, size + 1))
            model.append(f"    type {CARRIER} = {{{atoms}}};")
        model += [f"    init = {r}::init;", f"    next = {r}::next;",
                  "    invariants = [" + ", ".join(f"{r}::{n}" for n, _ in invariants) + "];"]
        if inductive:
            model.append(f"    inductive = [{r}::{inductive}];")
        if deadlock:
            model.append(f"    deadlock = {deadlock};")
        # The driver reads state constraints only as the model's final entry.
        if constraint:
            model.append(f"    constraints = [{r}::admits];")
        model.append("}")
        out.append("\n".join(model))
        if carrier and size < 3 and self.chance(0.3):
            # The same declarations at another carrier size: a changed domain.
            self.tags.add("second_model")
            other = "\n".join(model).replace("model m {", "model m2 {")
            atoms = ", ".join(f"p{i}" for i in range(1, size + 1))
            more = ", ".join(f"p{i}" for i in range(1, size + 2))
            out.append(other.replace(f"{{{atoms}}}", f"{{{more}}}", 1))
        models = ["m", "m2"] if "second_model" in self.tags else ["m"]
        return Program(self.seed, "\n".join(out) + "\n", models, set(self.tags))


def generate(seed: int) -> Program:
    return Gen(seed).program()


if __name__ == "__main__":
    p = generate(int(sys.argv[1]))
    sys.stdout.write(p.source)
    sys.stderr.write(" ".join(sorted(p.tags)) + "\n")
