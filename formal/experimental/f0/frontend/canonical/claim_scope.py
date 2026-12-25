"""How the exclusions of a lane's row read as the coverage of a claim. It stands apart from `jobs.py`, which has models
by name: the automatic proposer loads this when it starts, and may open no file while it proposes."""
import json


def coverage(text: str) -> str:
    if text == "-":
        return ".full"
    omitted, pending = [], []
    for item in text.split(","):
        key, value = item.split("@")
        if key == "refines":
            i, target, method = value.split(":", 2)
            pending.append(f"({int(i)}, {json.dumps(target.split('::'))}, {json.dumps(method.split('::'))})")
        else:
            omitted.append(f"({json.dumps(key)}, {int(value)})")
    return f"(.projected [{', '.join(omitted)}] [{', '.join(pending)}])"
