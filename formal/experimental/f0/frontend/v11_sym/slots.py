"""The memory cap of one Lean process, and how many capped processes run at once on one machine.

The pools of a control suite and of prove.py start Lean on their own, one inside another. Each capped
process takes a slot here first, so that the caps of those that run together fit in the memory of the
machine, whatever JOBS says. A standard GitHub runner of this repository has 16 GB, which is one slot.
The certificate writer and the searches have no cap and take no slot.
"""
import os
import threading

MEMORY = 8000  # MB, Lean's -M


def fitting(physical_mb: int) -> int:
    """How many processes at the cap fit. At least one, or nothing would run on a small machine."""
    return max(1, physical_mb // MEMORY)


LEAN = threading.BoundedSemaphore(fitting(os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") >> 20))
