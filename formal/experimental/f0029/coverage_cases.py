"""Small Surface regressions for automatic certification after the first blind round."""

from pathlib import Path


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
