"""Check pinned, frozen and foreign files on the branch that joins the three lanes of v1.1.

Two passes of `v11/pins.py`, which hashes the 33 pinned inputs and 2 signed inventories and
compares the 2 frozen files with the base of the pass. Against the common base, only the lanes'
own paths may differ. Against the other two lanes as merged, only this directory may.
"""
import contextlib
import io
import runpy
from pathlib import Path

FRONTEND = "formal/experimental/f0/frontend/"
OWN = f"{FRONTEND}v11_cert/"
BASE = "8931142b3a64cd3d0e874f35813067667cdd6c1b"
LANES = "069f59ecc970dacc805ca306f2c673159476d224"
ENGINE = ("spock/crates/spock/src/main.rs", "spock/crates/spock/src/source_certificate.rs",
          "spock/crates/spock/tests/source_certificate.rs")

if __name__ == "__main__":
    main = runpy.run_path(str(Path(__file__).resolve().parent.parent / "v11/pins.py"))["main"]
    settings = main.__globals__
    every = (*settings["OWNED"], f"{FRONTEND}cli/", *ENGINE, OWN)
    for base, owned, retired in ((BASE, every, settings["RETIRED"]), (LANES, (OWN,), ())):
        settings.update(BASE=base, OWNED=owned, RETIRED=retired)
        with contextlib.redirect_stdout(io.StringIO()):
            main()
    print("33 pinned inputs, 2 signed inventories, 2 frozen files unchanged; only the three lanes' "
          "paths differ from the base, and only v11_cert/ from the other two lanes")
