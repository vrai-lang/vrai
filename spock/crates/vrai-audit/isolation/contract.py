"""Shared wire contract. Only fixed trusted fixtures are supported."""
import base64
from hashlib import sha256
import json
import os
import re
import stat

TOOL = "/opt/elan/toolchains/leanprover--lean4---v4.37.0"
MODULE = "AuditFixture"
THEOREM = "AuditFixture.closed"
OBJECT = MODULE + ".olean"
MAX_BYTES = 8 << 20


class Incomplete(Exception):
    """An infrastructure or containment requirement was not proved (exit 2)."""


class Rejected(Exception):
    """An observed violation of a fixture check (exit 1)."""


def require(condition, reason):
    if not condition:
        raise Incomplete(reason)


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def decode(raw):
    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), "duplicate key")
        return obj

    try:
        return json.loads(raw, object_pairs_hook=unique,
                          parse_constant=lambda _: require(False, "nonfinite number"))
    except (ValueError, RecursionError) as exc:
        raise Incomplete("invalid JSON") from exc


def digest(data):
    return sha256(data).hexdigest()


def file_hash(stream):
    result = sha256()
    for chunk in iter(lambda: stream.read(1 << 20), b""):
        result.update(chunk)
    return result.hexdigest()


def authenticate(data, expected):
    require(bool(re.fullmatch("[0-9a-f]{64}", expected or "")), "missing reviewed pin")
    require(digest(data) == expected, "pin mismatch")


def exact_file(directory, expected):
    """Hold the directory and leaf while checking identity and copying bytes."""
    require(expected in (OBJECT, "audit", "records"), "unexpected leaf")
    parent = os.open(directory, os.O_DIRECTORY | os.O_NOFOLLOW | os.O_RDONLY)
    try:
        if expected == OBJECT:
            check_names(parent)
        info = os.stat(expected, dir_fd=parent, follow_symlinks=False)
        if stat.S_ISLNK(info.st_mode):
            raise Rejected("symbolic link")
        if not stat.S_ISREG(info.st_mode):
            raise Rejected("nonregular file")
        if info.st_nlink != 1:
            raise Rejected("hard link")
        fd = os.open(expected, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=parent)
        with os.fdopen(fd, "rb") as f:
            data = f.read(MAX_BYTES + 1)
            after = os.fstat(fd)
            current = os.stat(expected, dir_fd=parent, follow_symlinks=False)
        for check in (after, current):
            require(os.path.samestat(info, check) and check.st_nlink == 1 and
                    (info.st_size, info.st_ctime_ns) == (check.st_size, check.st_ctime_ns),
                    "file changed")
        require(0 < len(data) == info.st_size <= MAX_BYTES, "file size")
        if expected == OBJECT:
            check_names(parent)
        return data
    finally:
        os.close(parent)


def check_names(parent):
    names = set(os.listdir(parent))
    if any(n.endswith((".so", ".dylib", ".dll")) for n in names):
        raise Rejected("plugin")
    if any(n != OBJECT and n.endswith(".olean") for n in names):
        raise Rejected("shadow module")
    if names - {OBJECT}:
        raise Rejected("extra output")
    require(OBJECT in names, "missing object")


def collect(directory):
    return exact_file(directory, OBJECT)


def frame(data):
    return {"sha256": digest(data), "data": base64.b64encode(data).decode("ascii")}


def unframe(value):
    require(type(value) is dict and set(value) == {"sha256", "data"} and
            isinstance(value["data"], str) and isinstance(value["sha256"], str), "frame")
    try:
        data = base64.b64decode(value["data"], validate=True)
    except ValueError as exc:
        raise Incomplete("bad base64") from exc
    require(0 < len(data) <= MAX_BYTES, "frame size")
    authenticate(data, value["sha256"])
    return data
