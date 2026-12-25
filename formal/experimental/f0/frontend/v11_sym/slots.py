"""The memory cap of one Lean process, and how many capped processes run at once on one machine.

The pools of a control suite and of prove.py start Lean on their own, one inside another. Each capped
process takes a slot here first, so that the caps of those that run together fit in the memory of the
machine, whatever JOBS says. A standard GitHub runner of this repository has 16 GB, which is one slot.
Outside GitHub Actions there are four at most: the count is for one script, and other work runs beside it.
The certificate writer and the searches have no cap and take no slot.
"""
import os
import threading

MEMORY = 8000  # MB, Lean's -M
SHARED = 4  # the most at once outside GitHub Actions, where other work shares the machine


def fitting(physical_mb: int) -> int:
    """How many processes at the cap fit. At least one, or nothing would run on a small machine."""
    return max(1, physical_mb // MEMORY)


def allowed(physical_mb: int, hosted: bool) -> int:
    """A runner of GitHub Actions is the job's own and takes what fits. Another machine takes SHARED at most."""
    return fitting(physical_mb) if hosted else min(fitting(physical_mb), SHARED)


LEAN = threading.BoundedSemaphore(allowed(os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") >> 20,
                                          os.environ.get("GITHUB_ACTIONS") == "true"))
