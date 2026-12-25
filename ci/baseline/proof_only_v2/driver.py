"""The three reader helpers from the #586 driver at 9cd3e578f. No verifier is installed here."""

import hashlib


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise ValueError(reason)


def distinct(pairs: list) -> dict:
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate field")
    return obj


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()
