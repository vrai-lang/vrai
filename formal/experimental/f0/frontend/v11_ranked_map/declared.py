"""Present the source's own declarations as clauses to the symbolic writers."""
from pathlib import Path
import sys

AUTO = str(Path(__file__).resolve().parents[1] / "v11_sym/auto")
if AUTO not in sys.path:
    sys.path.insert(0, AUTO)
from clausal import Clausal  # noqa: E402
from policy import POLICY  # noqa: E402
from syntax import extended, fresh, taken  # noqa: E402


def split(graph: dict, model: str, asserted: dict, name: str) -> tuple[dict, str]:
    """Split conjunctions under disjunctions before looking for linear comparisons.
    The CLI's asserted model contains exactly the effective constraints, invariants
    and inductive list. Leave expressions other than local method paths alone.
    """
    if name == model:
        return asserted, name
    added = asserted["files"][0]["ast"]["items"][-1]["Model"]
    items = added["entries"][0]["Set"]["value"]["kind"]["Seq"]
    paths = []
    for expr in items:
        kind = expr["kind"]
        if not isinstance(kind, dict) or "Path" not in kind:
            return asserted, name
        parts = kind["Path"]["segments"]
        if len(parts) != 2:
            return asserted, name
        paths.append("::".join(x["text"] for x in parts))
    owners = {p.rpartition("::")[0] for p in paths}
    if len(owners) != 1:
        return asserted, name
    owner, = owners
    if "#" in owner:
        return asserted, name
    clauses = Clausal(graph, owner, POLICY.parts)
    pieces = [piece for path in dict.fromkeys(paths) for piece in clauses.of(path) or [path]]
    names = taken(graph)
    other = fresh("split", names)
    return extended(graph, model, other, owner, pieces, names), other
