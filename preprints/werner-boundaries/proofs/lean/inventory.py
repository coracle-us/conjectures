"""Verify that every recorded replay matches its sources. No Lean process is run."""
from hashlib import sha256
from pathlib import Path
from re import findall, MULTILINE


def require(test, context):
    if not test:
        raise RuntimeError(context)


def main():
    root = Path(__file__).resolve().parent
    expected = {}
    modules = set()
    constants = theorems = full = 0
    path = root
    layers = ". physical kernel twirl lift production projection classification designs attainment marginals rational intervals"
    for name in layers.split():
        path = path / name
        local = {f.stem for f in path.glob("*.lean")}
        require(local and not (local & modules), (name, local & modules))
        modules.update(local)
        for f in path.iterdir():
            if f.is_file() and (f.name in {"check.py", "lean-toolchain"}
                                or f.suffix in {".lean", ".json", ".toml"}):
                expected[str(f.relative_to(root))] = sha256(f.read_bytes()).hexdigest()
        text = (path / "AUDIT.log").read_text()
        records = findall(r"^SHA256 ([a-f0-9]{64}) (.+)$", text, MULTILINE)
        recorded = {p: digest for digest, p in records}
        require(len(records) == len(recorded) and recorded == expected,
                (name, "source inventory", set(recorded.items()) ^ set(expected.items())))
        rows = findall(r"^MODULE (\w+) CONSTANTS (\d+) THEOREMS (\d+) FULL (\d+)$", text, MULTILINE)
        require(sorted(row[0] for row in rows) == sorted(local), (name, "declaration counts"))
        c, t, a = [sum(int(row[j]) for row in rows) for j in range(1, 4)]
        require(f"AXIOM REPORT {len(local)} modules {c} constants, {t} theorem constants, {a} using all three axioms." in text,
                (name, "counts mismatch"))
        constants += c
        theorems += t
        full += a
        require("lake build EXIT 0" in text and "AXIOM UNION OK" in text and
                "Exact union [propext, Classical.choice, Quot.sound]." in text,
                (name, "axiom union"))
        replay = findall(r"^replaying (\w+)$", text, MULTILINE)
        require(sorted(replay) == sorted(local), (name, "module replay"))
        require(text.rstrip().endswith(f"KERNEL REPLAY {len(local)} modules\nleanchecker EXIT 0"),
                (name, "replay completion"))
        print(f"{name:16} {len(local):3} modules  {c:4} constants  {t:4} theorems")
    print(f"{len(modules)} modules, {constants} constants, {theorems} theorem constants, {full} using all three axioms.")
    print(f"All {len(expected)} hashed inputs match the recorded kernel replays.")


if __name__ == "__main__":
    main()
