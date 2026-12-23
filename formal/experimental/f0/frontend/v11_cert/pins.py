"""Check that this lane changed nothing outside its own directory, pinned and frozen files included."""
import contextlib
import io
import runpy
from pathlib import Path

BASE = "8931142b3a64cd3d0e874f35813067667cdd6c1b"

if __name__ == "__main__":
    main = runpy.run_path(str(Path(__file__).resolve().parent.parent / "v11/pins.py"))["main"]
    main.__globals__.update(BASE=BASE, V11="formal/experimental/f0/frontend/v11_cert/")
    said = io.StringIO()
    with contextlib.redirect_stdout(said):
        main()
    print(said.getvalue().strip().replace("under v11/", "under v11_cert/"))
