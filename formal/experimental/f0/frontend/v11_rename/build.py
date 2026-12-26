"""Build the experimental symbolic renaming checker and its dependencies."""
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
v11 = runpy.run_path(str(HERE.parent / "v11/build.py"))
v11["ROOTS"].insert(0, HERE)
v11["build"](Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), sys.argv[3:] or ["RenameQuote", "RenameCounter", "V11OrbitAudit", "CanonicalQuote",
    "V11RefineQuote", "V11RefineSearch"])
