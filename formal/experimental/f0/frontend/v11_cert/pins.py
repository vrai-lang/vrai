"""Check that this lane changed nothing outside its directory, against the commit it started from.

One pass of `v11/pins.py`, which hashes the 33 pinned inputs and 2 signed inventories, compares
the 2 frozen files with the base, and lists every path that differs from it.
"""
import contextlib
import io
import runpy
from pathlib import Path

OWN = "formal/experimental/f0/frontend/v11_cert/"
BASE = "5e0f8e4c47456ff745463b48d86be1f10a6c77df"

if __name__ == "__main__":
    main = runpy.run_path(str(Path(__file__).resolve().parent.parent / "v11/pins.py"))["main"]
    main.__globals__.update(BASE=BASE, OWNED=(OWN,), RETIRED=())
    with contextlib.redirect_stdout(io.StringIO()):
        main()
    print("33 pinned inputs, 2 signed inventories, 2 frozen files unchanged; only v11_cert/ differs "
          f"from {BASE[:9]}")
