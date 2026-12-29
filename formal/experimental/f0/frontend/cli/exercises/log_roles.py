"""A log binding is independent of the decoder's execution and of model safety."""
from __future__ import annotations

from typing import TYPE_CHECKING

import check
from exercise import CONSENT_REQUIRED, ROOT, SLOT

if TYPE_CHECKING:
    from exercise import Exercise


def log_roles(exercise: Exercise) -> None:
    roles = ROOT / "formal/experimental/f0/frontend/cli/trace_roles.spock"
    source = exercise.home / "log-roles.spock"
    source.write_text(roles.read_text() + """
impl State {
    action decode(self, line: Int) -> State { self.send() }
    action chained(self, line: Int) -> State {
        let sent = self.send();
        let again = line == 1;
        if again { sent.deliver() } else { sent }
    }
    action fork(self, line: Int) -> State {
        let sent = self.send();
        if line == 1 { self.deliver() } else { sent }
    }
}
model logged { ..network; log = State::decode; }
model delivered { ..logged; invariants = [State::pending]; }
model swapped { ..logged; log = State::chained; }
model malformed { ..logged; log = State::send; }
model disconnected { ..logged; log = State::fork; }
""")
    path = str(source)
    for model, status, decoder in [("logged", "verified-full", "decode"), ("delivered", "refuted", "decode"),
                                   ("swapped", "verified-full", "chained")]:
        ordinary = exercise.report(path, model)
        result = exercise.run(path, model, status, room=(), keep_receipt=True)
        trace = result["trace"]
        if (result["status"] != status or result["receipt"]["trace"] != trace
                or trace["evidence"] != "declaration only" or trace["log"] != dict(position=6, names=[decoder])
                or result["hidden"] != dict(position=4, names=["deliver"])):
            raise AssertionError((model, result))
        if status == "verified-full":
            if ordinary["outcome"] != dict(kind="ok"):
                raise AssertionError(ordinary)
        elif (ordinary["outcome"] != dict(kind="invariant", name="State::pending")
              or result["states"] != 3 or len(ordinary["trace"]) != 3 or result["failure"] != SLOT):
            raise AssertionError((ordinary, result))

    for model, reason in [("malformed", "log names an action"), ("disconnected", "another state")]:
        refused = exercise.run(path, model, "unverified", room=())
        if reason not in refused["reason"]:
            raise AssertionError(refused)
        behind = exercise.finite(dict(graph=exercise.graph(path), model=model, consent=False, limit=100))
        if behind["status"] != "unverified" or not behind["reason"].startswith(CONSENT_REQUIRED):
            raise AssertionError((model, behind))

    # Keep the new request, outcome and proof. Substituting just the old decoder must fail.
    job, _ = exercise.full_job("swapped-decoder", path, "swapped")
    packet = (job / "packet.json").read_bytes()
    if packet.count(b'"chained"') != 1:
        raise AssertionError(packet)
    (job / "packet.json").write_bytes(packet.replace(b'"chained"', b'"decode"'))
    exercise.rejected("stale decoder", "Audit failed", check.compile_module, exercise.lean, exercise.lib, job, "Audit")
    if "evidence drift" not in (job / "Audit.log").read_text():
        raise AssertionError((job / "Audit.log").read_text())

    # A DELTA-only mutation changes safety but cannot exercise a decoder swap.
    pair = "ci/language_pairs/last/trace.spock"
    good = exercise.run(pair, "log_ok", "verified-full", keep_receipt=True)
    bad = exercise.run(pair, "log_bad", "refuted", keep_receipt=True)
    if (good["status"] != "verified-full" or bad["status"] != "refuted" or bad["failure"] != SLOT
            or good["receipt"]["trace"] != bad["receipt"]["trace"]
            or good["trace"]["log"]["names"] != ["line"]):
        raise AssertionError((good, bad))

    # Bind the unused decoder directly, without exploring the channel state space.
    job, _ = exercise.job("channel-decoder", "spock/specs/ewd998_chan.spock", "trace", propose=False)
    (job / "Decoder.lean").write_text("""
import Release
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
example : (HiddenStatementV11.listing (inputGraph% "graph.json") modelName%).bind
    (·.log) = some ⟨6, ["from_log"]⟩ := kernel_rfl%
""")
    check.compile_module(exercise.lean, exercise.lib, job, "Decoder")
