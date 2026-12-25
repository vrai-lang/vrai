"""How many workers a script starts. Every pool in formal/experimental/f0 asks `limited`.

JOBS in the environment is an upper limit. Unset, each script has the number that is written there. It cannot raise one.
How much memory the Lean processes of `v11_sym` may take together is another question, which `v11_sym/slots.py` answers.
"""
import os
import threading


def limited(most: int) -> int:
    """`most` workers, or JOBS if that is set and lower.

    A worker of one pool that opens another waits for it, and the workers beside it go on. The first pool is already at the
    limit, so with JOBS set the second gets one worker.
    """
    text = os.environ.get("JOBS")
    if text is None:
        return most
    if not text.isdecimal() or int(text) < 1:
        raise SystemExit(f"JOBS must be a whole number from 1, not {text!r}")
    return min(most, int(text)) if threading.current_thread() is threading.main_thread() else 1
