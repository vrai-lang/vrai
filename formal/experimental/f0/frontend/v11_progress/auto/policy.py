"""Every number of the automatic measures, the same for each request. `DIGEST` binds all files that decide a proposal, and a result
counts for one digest."""
import hashlib
from dataclasses import asdict, dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
DECIDES = ("auto/policy.py", "auto/syntax.py", "auto/terms.py", "auto/propose.py", "auto/proposer.py", "ProgressHint.lean",
           "ProgressGuardHint.lean", "ProgressGuard.lean", "ProgressSym.lean",
           "ProgressSplit.lean", "ProgressWindowSym.lean", "../v11_sym/SymHint.lean", "../v11_sym/SymSpan.lean")


@dataclass(frozen=True)
class Policy:
    # How a state is split. These are the options of the writers, and no request gets others.
    cap: int = 16  # values of a part that is listed
    span: int = 16  # values of a range that is listed
    seq: int = 8  # the longest sequence
    ints: int = 8  # the greatest integer in a sequence of integers
    marks: int = 128  # indicator cells for counts
    guards: int = 256  # cases of a guard
    own: int = 4096  # cases of a clause at the source state
    limit: int = 4000  # cases of a refutation
    piece: int = 1000  # weight of one theorem
    each: int = 4  # theorems in a process
    # Guesses.
    terms: int = 12  # quantities that the source suggests, in the order of the source
    weights: tuple[int, ...] = (1, 16)  # of the first of two quantities in a rank
    # Limits, in CPU seconds and MB.
    safety: float = 120.0  # to find the certificate for the declared invariants
    guess: float = 60.0  # for one guess
    search: float = 300.0  # for all guesses of a request
    proof: float = 1800.0  # for the kernel and the audits
    memory: int = 8000

    def options(self) -> list[str]:
        named = ("cap", "span", "seq", "ints", "marks", "guards", "own", "limit", "piece")
        return [f"{k}={getattr(self, k)}" for k in named] + ["sets=1"]


POLICY = Policy()


def digest() -> str:
    h = hashlib.sha256(repr(asdict(POLICY)).encode())
    for name in DECIDES:
        h.update(f"{name}\0".encode() + (HERE.parent / name).read_bytes() + b"\0")
    return h.hexdigest()


DIGEST = digest()
