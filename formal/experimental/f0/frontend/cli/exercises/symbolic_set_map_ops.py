"""Prove symbolic set intersection, subset, map key removal and set maximum, and reject unsafe updates."""

from __future__ import annotations

import shutil
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


SLOTS = """type Slot = 1..=15;

struct State { held: Set<Slot>, free: Set<Slot> }

impl State {
    action init() -> State {
        State { held: {}, free: {s for s: Slot} }
    }

    action acquire(self, s: Slot) -> State {
        require s in self.free;
        State { held: self.held | {s}, free: self.free - {s} }
    }

    action release(self, s: Slot) -> State {
        require s in self.held;
        State { held: self.held - {s}, free: self.free | {s} }
    }

    action next(self) -> State {
        any {
            any s: Slot { self.acquire(s) },
            any s: Slot { self.release(s) },
        }
    }

    fn disjoint(self) -> Bool {
        (self.held & self.free).is_empty()
    }

    fn disjoint_eq(self) -> Bool {
        (self.held & self.free) == {}
    }
}

model slots {
    init = State::init;
    next = State::next;
    invariants = [State::disjoint];
    deadlock = false;
}

model slots_eq {
    init = State::init;
    next = State::next;
    invariants = [State::disjoint_eq];
    deadlock = false;
}
"""

PERMS = """type Slot = 1..=15;

struct State { allowed: Set<Slot>, active: Set<Slot> }

impl State {
    action init() -> State {
        State { allowed: {}, active: {} }
    }

    action allow(self, s: Slot) -> State {
        State { ..self, allowed: self.allowed | {s} }
    }

    action enable(self, s: Slot) -> State {
        require s in self.allowed;
        State { ..self, active: self.active | {s} }
    }

    action revoke(self, s: Slot) -> State {
        State { allowed: self.allowed - {s}, active: self.active - {s} }
    }

    action next(self) -> State {
        any {
            any s: Slot { self.allow(s) },
            any s: Slot { self.enable(s) },
            any s: Slot { self.revoke(s) },
        }
    }

    fn only_allowed(self) -> Bool {
        self.active <= self.allowed
    }
}

model perms {
    init = State::init;
    next = State::next;
    invariants = [State::only_allowed];
}
"""

COUNTERS = """type Key = 1..=3;

struct State { counts: Map<Key, Int> }

impl State {
    action init() -> State {
        State { counts: {k -> 0 for k: Key} }
    }

    action inc(self, k: Key) -> State {
        require self.counts[k] < 10000;
        State { counts: self.counts.update(k, self.counts[k] + 1) }
    }

    action reset(self, k: Key) -> State {
        State { counts: self.counts.remove(k).update(k, 0) }
    }

    action next(self) -> State {
        any {
            any k: Key { self.inc(k) },
            any k: Key { self.reset(k) },
        }
    }

    fn nonneg(self) -> Bool {
        all k: Key { self.counts[k] >= 0 }
    }
}

model counters {
    init = State::init;
    next = State::next;
    invariants = [State::nonneg];
}
"""

PEAKS = """type Timer = 1..=8;

struct State { ticks: Map<Timer, Int> }

impl State {
    action init() -> State {
        State { ticks: {i -> i for i: Timer} }
    }

    action invert(self) -> State {
        let peak = {self.ticks[i] for i: Timer}.max();
        State { ticks: {i -> peak - self.ticks[i] for i: Timer} }
    }

    action next(self) -> State { any { self, self.invert() } }

    fn bounded(self) -> Bool {
        all i: Timer { 0 <= self.ticks[i] && self.ticks[i] <= 8 }
    }
}

model peaks {
    init = State::init;
    next = State::next;
    invariants = [State::bounded];
}
"""


def _prove_and_attack(exercise: Exercise, name: str, source: str, model: str, old: str, new: str) -> None:
    assert source.count(old) == 1, (name, old)
    large = {"large": True}
    exercise.place(f"{name}.spock", source)
    good, inputs = exercise.job(name, f"{name}.spock", model, exercise.home, engine=large)
    check.prove(exercise.lean, exercise.lib, good, inputs)
    result = check.inspect_job(exercise.lean, exercise.lib, good, inputs)
    assert (result["status"], result["engine"]) == ("verified-full", "induction"), (name, result)

    # Reuse the certificate against a source mutation that breaks the invariant on a step.
    bad_name = f"{name}_bad"
    exercise.place(f"{bad_name}.spock", source.replace(old, new, 1))
    bad, inputs = exercise.job(bad_name, f"{bad_name}.spock", model, exercise.home, propose=False, engine=large)
    for file in ("plan.json", "packet.json", "sym.json", "costs.jsonl"):
        shutil.copyfile(good / file, bad / file)
    try:
        check.prove(exercise.lean, exercise.lib, bad, inputs)
    except check.Refusal as error:
        part = str(error).removesuffix(" failed")
        assert "stepRun" in (bad / f"{part}.lean").read_text(), (name, error)
        assert "(kernel)" in (bad / f"{part}.log").read_text(), (name, error)
        assert not (bad / "Verify.olean").exists(), name
    else:
        raise AssertionError(f"{name}: accepted the same proof after breaking the step")


def symbolic_set_map_ops(exercise: Exercise) -> None:
    _prove_and_attack(
        exercise, "slots_inter", SLOTS, "slots",
        "free: self.free - {s}", "free: self.free",
    )
    _prove_and_attack(
        exercise, "slots_inter_eq", SLOTS, "slots_eq",
        "free: self.free - {s}", "free: self.free",
    )
    _prove_and_attack(
        exercise, "perms_subset", PERMS, "perms",
        "require s in self.allowed;\n", "",
    )
    _prove_and_attack(
        exercise, "counters_remove", COUNTERS, "counters",
        ".update(k, 0)", ".update(k, -1)",
    )
    _prove_and_attack(
        exercise, "peaks_max", PEAKS, "peaks",
        "peak - self.ticks[i]", "peak - self.ticks[i] - 1",
    )
