"""Controls of the automatic proposer: what must not decide a proposal, and what must not pass as a proof.

    python3 -B controls.py BUILD OUT LEAN DUMP NATIVE [NAME ...]

The models are those of `development/`, which were written for this lane. No model of the corpus is read.
"""
import json
import re
import sys
from pathlib import Path
from typing import Any, Callable
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import propose  # noqa: E402
from propose import Auto, Proposal, Request, attempt, final, graph_of  # noqa: E402

MODELS = HERE / "development"
# What each model of `development/` has to come to: the outcome, and what the claim leaves out.
WANT = {"lease::six": ("safe", "full"), "purses::four": ("safe", "full"), "belt::three": ("safe", "full"),
        "bulletin::three": ("safe", "full"), "kiln::tall": ("safe", "full"), "semaphore::eight": ("safe", "full"),
        "courier::four": ("safe", "full"), "committee::six": ("safe", "full"), "replica::five": ("safe", "full"),
        "tanks::ninety": ("safe", "full"), "tanks::leaky": ("violation", "-"), "lease::careless": ("violation", "-")}
COUNT = 0


def need(ok: bool, what: str) -> None:
    global COUNT
    if not ok:
        raise SystemExit(f"FAILED {what}")
    COUNT += 1
    print(f"passed\t{what}", flush=True)


def source(name: str) -> str:
    return (MODELS / f"{name}.spock").read_text()


class Bench:
    def __init__(self, paths: dict[str, Path]) -> None:
        self.paths = paths

    def request(self, at: str, files: dict[str, str], model: str) -> Request:
        """A request for the first of these files, in a directory of its own."""
        place = self.paths["out"] / "sources" / at
        place.mkdir(parents=True)
        for name, text in files.items():
            (place / f"{name}.spock").write_text(text)
        return Request(graph_of(self.paths["dump"], place / f"{next(iter(files))}.spock"), model)

    def proposed(self, at: str, request: Request) -> dict[str, Any]:
        """The strategy for a request, without its proof."""
        receipt = attempt(request, self.paths, at, prove_it=False)
        need(receipt["outcome"] == "proposed", f"{at}: a proposal is made ({receipt['kind']}, {receipt['detail']})")
        return json.loads((self.paths["out"] / at / "strategy.json").read_text())


def settles(b: Bench) -> None:
    """Every development model, from its source to the audit of its proof or to a run that the kernel replays."""
    receipts = []
    for name, (outcome, scope) in WANT.items():
        file, model = name.split("::")
        receipts.append(attempt(Request(graph_of(b.paths["dump"], MODELS / f"{file}.spock"), model), b.paths, name.replace("::", "_")))
        propose.table(b.paths["out"] / "results.tsv", receipts)
        r = receipts[-1]
        need((r["outcome"], r.get("scope", "-")) == (outcome, scope),
             f"{name}: {r['outcome']} {r.get('scope', '-')} {r.get('covers', '-')} {r['kind']} {r['detail']}")


def renamed(text: str, names: dict[str, str]) -> str:
    return re.sub(r"\b[A-Za-z_]\w*\b", lambda m: names.get(m[0], m[0]), text)


NAMES = {"Client": "Zebra", "Stage": "Apex", "Resting": "Zz", "Asking": "Yy", "Holding": "Bb", "Finished": "Aa", "stage": "zone",
         "lease": "about", "exclusive": "unshared", "six": "alpha", "ask": "t9", "grant": "t8", "release": "t1", "again": "t0"}


def invariance(b: Bench) -> None:
    """Names, places and layout decide nothing."""
    text = source("lease")
    first = b.proposed("as_written", b.request("as_written", {"lease": text}, "six"))
    laid = re.sub(r"\n\s*", "\n\n   ", re.sub(r"//.*", "", text))
    for what, request in (
            ("another place and file name", b.request("moved/far/away", {"ewd998": text}, "six")),
            ("another layout, without comments", b.request("laid_out", {"lease": laid}, "six")),
            ("other names", b.request("renamed", {"lease": renamed(text, NAMES)}, NAMES["six"]))):
        need(b.proposed(what.replace(" ", "_").replace(",", ""), request) == first, f"{what}: the same strategy")


def keyed(b: Bench) -> None:
    """A policy that knows a name is caught by the control above."""
    honest = propose.splits

    def cheat(auto: list[str]) -> Any:
        return lambda shape, sample, policy: [{**x, "guards": 7} if "six" in auto else x for x in honest(shape, sample, policy)]

    def strategy(at: str, model: str, text: str) -> dict[str, Any]:
        with mock.patch.object(propose, "splits", cheat([model])):
            return b.proposed(at, b.request(at, {"lease": text}, model))

    text = source("lease")
    need(strategy("keyed", "six", text) != strategy("keyed_renamed", NAMES["six"], renamed(text, NAMES)),
         "a shortcut for one name shows as another strategy")


def withheld(b: Bench) -> None:
    """A proposal opens nothing of the repository, whoever asks."""
    honest, sym = Auto.read, propose.SYM
    for path in (sym / "targets.tsv", sym / "open.tsv", next((sym / "hints").glob("*.spock")), next((sym / "templates").iterdir()),
                 MODELS / "lease.spock", propose.synth.HERE / "receipts.tsv"):
        def peek(auto: Auto, path: Path = path) -> None:
            path.read_text()
            honest(auto)

        at = f"peek_{path.stem}_{path.parent.name}"
        with mock.patch.object(Auto, "read", peek):
            try:
                attempt(b.request(at, {"lease": source("lease")}, "six"), b.paths, at, prove_it=False)
            except PermissionError as e:
                need("withheld from a proposal" in str(e), f"{path.name} cannot be opened while a proposal is made")
            else:
                need(False, f"{path.name} was opened")


def broken(b: Bench) -> None:
    """A part of a request that is false is left out of the claim, and the claim says so."""
    text, spec = source("bulletin"), source("bulletin_spec")
    for at, old, new, left in (
            ("backward", "self.read[r] <= next.read[r]", "self.read[r] >= next.read[r]", "step_properties"),
            ("misread", "bulletin_spec::State { edition: self.edition }", "bulletin_spec::State { edition: 30 - self.edition }",
             "refines")):
        need(text.count(old) == 1, f"{at}: the part is there once")
        receipt = attempt(b.request(at, {"bulletin": text.replace(old, new), "bulletin_spec": spec}, "three"), b.paths, at,
                          prove_it=False)
        scope = receipt.get("scope", "-")
        need(receipt["outcome"] == "proposed" and scope.startswith("projected ") and left in scope,
             f"{at}: the claim leaves out {left} ({receipt['outcome']}, {scope}, {receipt['detail']})")


def forged(b: Bench) -> None:
    """Whatever a proposal says of itself, only the kernel and the audit make a result."""
    text = source("lease")
    request = b.request("forged", {"lease": text}, "six")
    made = attempt(request, b.paths, "forged", prove_it=False)
    need(made["outcome"] == "proposed", "there is a proposal to change")
    honest = Proposal(**json.loads((b.paths["out"] / "forged/proposal.json").read_text()))
    weak = json.loads(json.dumps(honest.__dict__))
    weak["hint_graph"] = json.loads(request.graph)
    weak["hint"] = "six"
    record, _ = final(request, Proposal(**weak), b.paths, b.paths["out"] / "weak")
    need(record["outcome"] == "open", f"without its clauses it proves nothing: {record['detail'][:120]}")
    wrong = b.request("wrong", {"lease": text}, "careless")
    record, _ = final(wrong, Proposal(**{**honest.__dict__, "model": "careless"}), b.paths, b.paths["out"] / "wrong")
    need(record["outcome"] == "open", f"given to the broken model it proves nothing: {record['detail'][:120]}")
    text, spec = source("bulletin").replace("self.read[r] <= next.read[r]", "self.read[r] >= next.read[r]"), source("bulletin_spec")
    request = b.request("over", {"bulletin": text, "bulletin_spec": spec}, "three")
    need(attempt(request, b.paths, "over", prove_it=False)["outcome"] == "proposed", "a projected proposal is made")
    over = json.loads((b.paths["out"] / "over/proposal.json").read_text())
    need(over["exclusions"] != "-", "it leaves something out")
    record, _ = final(request, Proposal(**{**over, "exclusions": "-", "open": "-"}), b.paths, b.paths["out"] / "overclaimed")
    need(record["outcome"] == "open", f"called full it proves nothing: {record['detail'][:120]}")


ALL: dict[str, Callable[[Bench], None]] = {f.__name__: f for f in (withheld, invariance, keyed, broken, forged, settles)}


def main() -> None:
    paths = propose.setting(sys.argv[1:6])
    paths["out"].mkdir(parents=True)
    for name in sys.argv[6:] or ALL:
        (paths["out"] / name).mkdir()
        ALL[name](Bench({**paths, "out": paths["out"] / name}))
    print(f"{COUNT} controls passed, policy {propose.DIGEST[:16]}")


if __name__ == "__main__":
    main()
