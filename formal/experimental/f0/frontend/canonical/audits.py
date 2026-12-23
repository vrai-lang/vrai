"""Audit the compiled API, consumer proofs, controls and every closed job."""
import csv
from pathlib import Path
import sys

ROOTS = """read Rules.tableSlot Rules.nested Rules.receiverOrder Rules.collections Rules.domains
agreeReach agreeSafe agreeViolation
Context.transition Context.diagnostic completed edges_completed preserveSafe preservePath identity initialized safe_iff violation_iff unambiguous compatible inductionSafe
finiteSafe finiteViolation checked Controls.positive Controls.crossed
Controls.changedGraph Controls.missingFiles Controls.missingModel Controls.missingEntry Controls.bounds PCR.size PCR.verified
Names.noVerdict Names.typesRefused Names.typesNone Names.needed Names.linkedRefused
Names.linkedNone Names.constantRefused Names.constantNone Names.typed Names.holds
PCR.truncated PCR.fullRejected PCR.shifted PCR.omitted""".split()


def names(out: Path) -> dict[str, list[str]]:
    groups = {"Core": ["F0.Canonical." + name for name in ROOTS]}
    with (out / "jobs.tsv").open() as file:
        for batch, index, _, _, outcome, _, _ in csv.reader(file, delimiter="\t"):
            group = groups.setdefault(batch, [])
            if outcome == "compatible":
                group.append(f"{batch}.initialized{index}")
            group.append(f"{batch}.{outcome}{index}")
    return groups


if __name__ == "__main__":
    out = Path(sys.argv[1])
    for batch, roots in names(out).items():
        imports = "import CanonicalAudit\n"
        if batch == "Core":
            imports += "import CanonicalAgreement\n"
        else:
            imports += f"import {batch}\n"
        checks = "".join(f"run_cmd CanonicalAudit.audit ``{n}\n" for n in roots)
        (out / f"Inspect{batch}.lean").write_text(
            imports + "set_option maxRecDepth 65536\nset_option maxHeartbeats 24000000\n" + checks)
