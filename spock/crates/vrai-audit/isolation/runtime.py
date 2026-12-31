"""Propose an inventory from a pinned OCI distribution and an unstarted Docker export."""
import os
from pathlib import Path, PurePosixPath
import re
import secrets
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "ci"))
import spec_freeze_isolated as freeze
from contract import TOOL, Incomplete, decode, digest, encode, file_hash, require

IMAGE = freeze.IMAGE
PIN = IMAGE.split("@")[1]
EXTRACTOR = ROOT / "formal/SpecFreeze.lean"
FILES = ("contract.py", "guest.py", "runner.py", "runtime.py", "controls.py", "seccomp.json")


def files():
    trusted = [EXTRACTOR, ROOT / "ci/spec_freeze_isolated.py", ROOT / "ci/spec_freeze.py"]
    return {p.name: digest(p.read_bytes()) for p in [*trusted, *(HERE / f for f in FILES)]}


def checked(args, timeout=120):
    return subprocess.run(args, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.DEVNULL, check=True, timeout=timeout).stdout


def descriptor(desc, stream):
    require(type(desc.get("size")) is int and desc["size"] >= 0, "descriptor size")
    require("sha256:" + file_hash(stream) == desc["digest"], "descriptor digest")
    require(stream.tell() == desc["size"], "descriptor size")


def chain(raw, folder, pin):
    require("sha256:" + digest(raw) == pin, "index digest")
    root = decode(raw)
    require(root["schemaVersion"] == 2, "schema")
    manifest = (folder / "manifest.json").read_bytes()
    if "manifests" in root:
        selected = [item for item in root["manifests"]
                    if (item.get("platform") or {}).get("os") == "linux" and
                    item["platform"].get("architecture") == "amd64"]
        require(len(selected) == 1, "ambiguous platform")
        with (folder / "manifest.json").open("rb") as f:
            descriptor(selected[0], f)
    else:
        require(raw == manifest, "manifest digest")
    image = decode(manifest)
    require(image["schemaVersion"] == 2 and image["layers"], "empty image")
    config = image["config"]
    for entry in [config, *image["layers"]]:
        require(re.fullmatch("sha256:[0-9a-f]{64}", entry["digest"]), "digest syntax")
        path = folder / entry["digest"][7:]
        with path.open("rb") as f:
            descriptor(entry, f)
    body = decode((folder / config["digest"][7:]).read_bytes())
    require((body["os"], body["architecture"]) == ("linux", "amd64"), "platform")
    require(not body["config"].get("Volumes"), "image volumes")
    ids = body["rootfs"]["diff_ids"]
    require(body["rootfs"]["type"] == "layers" and len(ids) == len(image["layers"]) and
            all(re.fullmatch("sha256:[0-9a-f]{64}", item) for item in ids), "layer identities")
    return {"index": pin, "manifest": "sha256:" + digest(manifest), "config": config["digest"],
            "layers": [item["digest"] for item in image["layers"]], "uncompressed": ids}


def inventory(stream):
    """No tar member is ever extracted to the host filesystem."""
    tree = {}
    with tarfile.open(fileobj=stream, mode="r|") as tar:
        for member in tar:
            name = member.name.removeprefix("./")
            if name in ("", ".") and member.isdir():
                continue
            path = PurePosixPath(name)
            require(name and not path.is_absolute() and ".." not in path.parts and
                    str(path) == name and name not in tree, "unsafe or duplicate member")
            row = {"mode": member.mode, "uid": member.uid, "gid": member.gid}
            if member.isfile():
                row.update(kind="file", sha256=file_hash(tar.extractfile(member)))
            elif member.isdir():
                row.update(kind="dir")
            elif member.issym():
                row.update(kind="symlink", target=member.linkname,
                           sha256=digest(os.fsencode(member.linkname)))
            elif member.islnk():
                row.update(kind="hardlink", target=member.linkname.removeprefix("./"))
            else:
                raise Incomplete("special image member")
            tree[name] = row
    for row in tree.values():
        if row["kind"] == "hardlink":
            link = tree.get(row["target"])
            require(link and link["kind"] == "file", "unresolved hardlink")
            row["sha256"] = link["sha256"]
    require(tree, "empty export")
    return tree


def match_image(identity):
    info, = decode(checked(["docker", "image", "inspect", IMAGE]))
    require(info["Id"] == identity["config"] and
            info["RootFS"]["Layers"] == identity["uncompressed"] and
            (info["Os"], info["Architecture"]) == ("linux", "amd64"), "Docker image identity")


def export():
    name = "inventory-" + secrets.token_hex(12)
    checked(["docker", "create", "--name", name, "--pull=never", "--network=none",
             "--read-only", "--entrypoint=/bin/true", IMAGE])
    try:
        with subprocess.Popen(["docker", "export", name], stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.DEVNULL) as job:
            try:
                tree = inventory(job.stdout)
                # Drain trailing tar blocking records before waiting for the producer.
                while job.stdout.read(65536):
                    pass
                require(job.wait(timeout=30) == 0, "export failed")
            finally:
                if job.poll() is None:
                    job.kill()
        return tree
    finally:
        checked(["docker", "rm", "-v", name])


def propose():
    source = "docker://" + IMAGE
    opts = ["skopeo", "--override-os", "linux", "--override-arch", "amd64"]
    auth = Path(os.environ.get("DOCKER_CONFIG", Path.home() / ".docker")) / "config.json"
    raw = checked(opts + ["inspect", "--raw", "--authfile", str(auth), source])
    with tempfile.TemporaryDirectory() as tmp:
        checked(opts + ["copy", "--authfile", str(auth), "--preserve-digests",
                        source, "dir:" + tmp], 900)
        identity = chain(raw, Path(tmp), PIN)
    freeze.pull_image()
    match_image(identity)
    tree = export()
    for binary in ("lean", "leanchecker"):
        require(TOOL[1:] + "/bin/" + binary in tree, "missing tool")
    return encode({"version": 1, "image": IMAGE, "identity": identity,
                   "trusted": files(), "tree": tree}) + b"\n"


if __name__ == "__main__":
    try:
        os.umask(0o077)
        content = propose()
        with Path(sys.argv[1]).open("xb") as out:
            out.write(content)
        print("PROPOSAL ONLY sha256", digest(content))
    except Exception as exc:
        print("incomplete runtime proposal", type(exc).__name__)
        sys.exit(2)
