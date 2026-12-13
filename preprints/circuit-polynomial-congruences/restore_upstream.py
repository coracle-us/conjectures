"""Restore only the pinned Lean modules from the cited upstream source archive."""
from hashlib import sha256
from pathlib import Path
import re
import sys
import tarfile


def main(archive):
    root = Path(__file__).resolve().parent
    project = root / "lean"
    expected = {}
    for line in (root / "upstream.sha256").read_text(encoding="ascii").splitlines():
        digest, name = line.split("  ")
        if not re.fullmatch(r"(?:Common|AlonTarsiOrders)(?:/[A-Za-z0-9_]+)?\.lean", name):
            raise ValueError("Unexpected module name " + name)
        expected[name] = digest
    if len(expected) != 51 or project.is_symlink() or not project.is_dir():
        raise ValueError("Unexpected project or dependency manifest")
    modules = {}
    with tarfile.open(archive, "r:gz") as src:
        for entry in src:
            name = entry.name.partition("/")[2]
            if name not in expected:
                continue
            if not entry.isfile() or name in modules or entry.size > 2_000_000:
                raise ValueError("Unexpected archive entry " + name)
            data = src.extractfile(entry).read()
            if sha256(data).hexdigest() != expected[name]:
                raise ValueError("Source hash mismatch for " + name)
            modules[name] = data
    if set(expected) != set(modules):
        raise ValueError("Missing modules " + str(sorted(set(expected) - set(modules))))
    for name, data in modules.items():
        target = project / name
        if target.is_symlink() or target.parent.is_symlink():
            raise ValueError("Unexpected link " + name)
        if target.exists() and target.read_bytes() != data:
            raise ValueError("Refusing to overwrite changed file " + name)
    for name, data in modules.items():
        target = project / name
        target.parent.mkdir(exist_ok=True)
        if not target.exists():
            with target.open("xb") as output:
                output.write(data)
    print("Verified 51 upstream Lean modules.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Provide the path to the upstream tar.gz archive.")
    main(sys.argv[1])
