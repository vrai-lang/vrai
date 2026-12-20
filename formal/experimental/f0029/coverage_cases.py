"""Small Surface regressions for automatic certification after the first blind round."""

from pathlib import Path
from typing import Literal


def helper_choice(root: Path, limit: int, *, forward: bool = False, bound: bool = False) -> Path:
    stem = "bound" if bound else "bins"
    path = root / ("forward.spock" if forward else f"{stem}-{limit}.spock")
    add = """    action add(self, bin: Bin) -> Rack {
        require self.fill[bin] < LIMIT;
        Rack { fill: self.fill.update(bin, self.fill[bin] + 1) }
    }
"""
    route = """    action route(self, target: Bin) -> Rack {
        any { self.clear(target), self, self.add(target) }
    }
"""
    dispatch = "any k: Bin { self.route(k) }"
    if bound:
        route = """    action route(self) -> Rack {
        any target: Bin { self.clear(target), self.add(target) }
    }
"""
        dispatch = "self.route()"
    path.write_text("""type Bin;
struct Rack { fill: Map<Bin, 0..=1> }
impl Rack {
    action init() -> Rack { Rack { fill: { i -> 0 for i: Bin } } }
    action clear(self, bin: Bin) -> Rack {
        Rack { fill: self.fill.update(bin, 0) }
    }
HELPERS    action next(self) -> Rack { DISPATCH }
    fn stocked(self) -> Bool { all b: Bin { self.fill[b] >= 0 } }
}
model bins {
    type Bin = {left, right};
    init = Rack::init;
    next = Rack::next;
    invariants = [Rack::stocked];
    deadlock = DEADLOCK;
}
""".replace("HELPERS", route + add if forward else add + route).replace("LIMIT", str(limit))
        .replace("DISPATCH", dispatch).replace("DEADLOCK", str(bound).lower()))
    return path


def family(root: Path, collision: Literal["method", "function", "parameter"] | None = None) -> Path:
    path = root / (f"conflict-{collision}.spock" if collision else "ports.spock")
    # The anchor has two labels. A collision first appears at size three.
    function = "pin3" if collision == "function" else "copy3"
    parameter = "pin3" if collision == "parameter" else "v"
    path.write_text("""type Port;
type Signal = | Idle | Low | High | Lost
struct Bus { signals: Map<Port, Signal> }
fn FUNCTION(ARG: Bool) -> Bool { ARG }
impl Bus {
    action init() -> Bus { Bus { signals: { p -> Idle for p: Port } } }
    action toggle(self, p: Port) -> Bus {
        if self.signals[p] == Idle {
            Bus { signals: self.signals.update(p, Low) }
        } else if self.signals[p] == Low {
            Bus { signals: self.signals.update(p, High) }
        } else { self }
    }
    action next(self) -> Bus { any p: Port { self.toggle(p) } }
    fn healthy(self) -> Bool {
        all x: Port { all y: Port { !(self.signals[x] == Lost) || self.signals[y] == Lost } }
    }
}
model bus {
    type Port = {pin1, pin2};
    init = Bus::init;
    next = Bus::next;
    invariants = [Bus::healthy];
    deadlock = false;
}
""".replace("FUNCTION", function).replace("ARG", parameter)
       .replace("healthy", "pin3" if collision == "method" else "healthy"))
    return path


def fixed(root: Path) -> Path:
    path = root / "fixed.spock"
    path.write_text("""struct Pool { level: Map<0..=1, Int> }
impl Pool {
    action init() -> Pool { Pool { level: { i -> 0 for i in 0..=1 } } }
    action bump(self) -> Pool {
        require self.level[0] < 2;
        Self { level: self.level.update(0, self.level[0] + 1) }
    }
    action next(self) -> Pool { self.bump() }
    fn capped(self) -> Bool { self.level[0] <= 2 }
    fn positive(self) -> Bool { self.level[0] >= 0 }
}
model pool {
    init = Pool::init;
    next = Pool::next;
    invariants = [Pool::capped];
    inductive = [Pool::positive];
    deadlock = false;
}
""")
    return path


def scalar_helper(root: Path, fault: bool) -> Path:
    path = root / ("bad_actual.spock" if fault else "choose.spock")
    path.write_text("""type Mode = | Fresh | Used
struct Pair<T> { item: T }
impl<U> Pair<U> {
    fn first(a: U, b: U) -> U { a }
}
struct Token { mode: Mode, stamp: Nat, delta: Int }
impl Token {
    action start() -> Token { Token { mode: Fresh, stamp: 1, delta: 0 } }
    action mark(self) -> Token {
        require self.mode == Fresh;
        Token { mode: Used, stamp: Pair::<Nat>::first(0, self.stamp - OFFSET),
                delta: Pair::<Int>::first(0 - self.stamp, 2) }
    }
    action next(self) -> Token { self.mark() }
    fn consistent(self) -> Bool { self.stamp == self.delta + 1 }
}
model token {
    init = Token::start;
    next = Token::next;
    invariants = [Token::consistent];
    deadlock = false;
}
""".replace("OFFSET", "2" if fault else "1"))
    return path


def range_writes(root: Path, mode: Literal["exchange", "overwrite", "repeat"]) -> Path:
    path = root / f"{mode}.spock"
    writes = {
        "exchange": "self.v.update(i, self.v[i] - 1).update(5 - i, self.v[5 - i] + 1)",
        "overwrite": "self.v.update(i, self.v[i] + 9223372036854775807).update(i, 0)",
        "repeat": "self.v.update(i, self.v[i] + 0).update(i, self.v[i] + 0)",
    }[mode]
    path.write_text("""struct Slots { v: Map<2..=3, Int> }
impl Slots {
    action init() -> Slots { Slots { v: { j -> 1 for j: 2..=3 } } }
    action exchange(self, i: 2..=3) -> Slots {
        require self.v[i] > 0;
        Slots { v: WRITES }
    }
    action next(self) -> Slots { any i: 2..4 { self.exchange(i) } }
    fn total(self) -> Bool { self.v[2] + self.v[3] == 2 }
    fn positive(self) -> Bool { all i: 2..=3 { self.v[i] >= 0 } }
}
model slots {
    init = Slots::init;
    next = Slots::next;
    invariants = [Slots::total];
    inductive = [Slots::positive];
    deadlock = false;
}
""".replace("WRITES", writes))
    return path


def ordered(root: Path) -> Path:
    path = root / "ordered.spock"
    path.write_text("""type Port;
struct Wire { bytes: Seq<Int> }
impl Wire {
    action init() -> Wire { Wire { bytes: [7, 1, 4] } }
    action keep(self) -> Wire { self }
    action next(self) -> Wire { self.keep() }
    fn in_order(self) -> Bool {
        self.bytes[0] == 7 && self.bytes[1] == 1 && self.bytes[2] == 4
    }
}
model wire {
    type Port = {p1};
    init = Wire::init;
    next = Wire::next;
    invariants = [Wire::in_order];
}
""")
    return path


def naturals(root: Path, debit: int, probe: int) -> Path:
    path = root / f"credits{debit}{probe}.spock"
    path.write_text("""type Slot;
struct Choice<T> { value: T }
impl<T> Choice<T> {
    fn pick(test: Bool, a: T, b: T) -> T { if test { a } else { b } }
}
struct Credits { total: Nat, credit: Map<Slot, Nat> }
impl Credits {
    action init() -> Credits {
        Credits { total: 1, credit: { s -> 1 for s: Slot } }
    }
    action take(self, s: Slot) -> Credits {
        if self.credit[s] > 0 {
            Credits { total: self.total - 1,
                      credit: self.credit.update(s, self.credit[s] - DEBIT) }
        } else { self }
    }
    action next(self) -> Credits { any s: Slot { self.take(s) } }
    fn valid(self) -> Bool {
        Choice::<Nat>::pick(false, self.total - PROBE, self.total) >= 0
    }
}
model credits {
    type Slot = {s1};
    init = Credits::init;
    next = Credits::next;
    invariants = [Credits::valid];
}
""".replace("DEBIT", str(debit)).replace("PROBE", str(probe)))
    return path


def choices(root: Path) -> Path:
    path = root / "choices.spock"
    path.write_text("""type Port;
struct Panel { busy: Map<Port, Bool>, pulse: Bool }
impl Panel {
    action init() -> Panel {
        Panel { busy: { p -> false for p: Port }, pulse: false }
    }
    action mark(self, p: Port) -> Panel {
        Self { pulse: self.pulse, busy: self.busy.update(p, true) }
    }
    action tick(self) -> Panel {
        Panel { busy: self.busy, pulse: !self.pulse }
    }
    action next(self) -> Panel {
        any p: Port { self.mark(p), self.tick() }
    }
    fn quiet(self) -> Bool { !self.pulse }
}
model panel {
    type Port = {left, right};
    init = Panel::init;
    next = Panel::next;
}
model noisy {
    type Port = {left, right};
    init = Panel::init;
    next = Panel::next;
    invariants = [Panel::quiet];
}
""")
    return path


def guarded_spread(root: Path, *, atom: bool, lock: bool) -> Path:
    """The second guard overflows on the next visit unless the first disables it."""
    path = root / f"meter-{atom}-{lock}.spock"
    path.write_text(("type Port;\n" if atom else "") + """struct Meter {
    count: Int, locked: Bool, retained: Int,
}
impl Meter {
    action init() -> Meter {
        Meter { count: 9223372036854775806, locked: false, retained: 7 }
    }
    action bump(self) -> Meter {
        require !self.locked;
        require self.count + 1 > self.count;
        require self.count < 9223372036854775807;
        Meter { ..self, count: self.count + 1, locked: LOCK }
    }
    action next(self) -> Meter { self.bump() }
    fn kept(self) -> Bool { self.retained == 7 }
}
model meter {
    DOMAIN
    init = Meter::init;
    next = Meter::next;
    invariants = [Meter::kept];
    deadlock = false;
}
""".replace("LOCK", str(lock).lower()).replace("DOMAIN", "type Port = {p1};" if atom else ""))
    return path


def arithmetic(root: Path, mode: Literal["safe", "negative", "overflow", "guard", "product"]) -> Path:
    path = root / f"arithmetic-{mode}.spock"
    # The algebraic result is used + 1 in both versions. The intermediate
    # sum must still fit, and the conversion to Nat must still succeed.
    used = ("(self.used + 9223372036854775807) - 9223372036854775806"
            if mode == "overflow" else "self.used + 1")
    if mode == "product":
        used = "self.left * self.used"
    path.write_text("""struct Budget { left: Nat, used: Int }
impl Budget {
    action init() -> Budget { Budget { left: 3, used: 0 } }
    action spend(self) -> Budget {
        require self.used >= FLOOR || self.used + 9223372036854775807 > self.used;
        require self.used + 1 <= LIMIT;
        Budget { left: self.left - 1, used: USED }
    }
    action next(self) -> Budget { self.spend() }
    fn balanced(self) -> Bool { self.left + self.used == 3 }
    fn nonnegative(self) -> Bool { self.used >= 0 }
}
model budget {
    init = Budget::init;
    next = Budget::next;
    invariants = [Budget::balanced];
    inductive = [Budget::nonnegative];
    deadlock = false;
}
""".replace("LIMIT", "4" if mode == "negative" else "3").replace("USED", used)
       .replace("FLOOR", "2" if mode == "guard" else "0"))
    return path


def starts(root: Path) -> Path:
    path = root / "starts.spock"
    path.write_text("""type Lane;
struct Gate { count: Int }
impl Gate {
    action init() -> Gate {
        any {
            any k in {0, 2} { Gate { count: k } },
            Gate { count: 0 },
        }
    }
    action tick(self) -> Gate {
        if self.count == 0 { Gate { count: 1 } }
        else if self.count == 2 { Self { count: 3 } }
        else { self }
    }
    action next(self) -> Gate { self.tick() }
    fn bounded(self) -> Bool { self.count <= 3 }
}
model bounded {
    type Lane = {ln1};
    init = Gate::init;
    next = Gate::next;
    invariants = [Gate::bounded];
}
""")
    return path
