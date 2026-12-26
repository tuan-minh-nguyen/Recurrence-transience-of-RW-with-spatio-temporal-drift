#!/usr/bin/env python3
"""Guard on the roots `SpatioTemporalDrift.lean` and `StatementCheck.lean`.

Lake builds every module of the two libraries because of the globs, but the
axiom scan starts from the imports of the roots.  A module that a root cannot
reach, directly or transitively, is built but never inspected by the scan.
This script fails if such a module exists, and keeps the import lists of the
roots sorted and free of repetitions.

    python3 scripts/check_library_root.py
"""
from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIBRARIES = ("SpatioTemporalDrift", "StatementCheck")
IMPORT = re.compile(
    r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.]*)\s*$")


def module_path(module: str) -> pathlib.Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def check(library: str, failures: list[str]) -> int:
    modules = sorted(".".join(path.relative_to(ROOT).with_suffix("").parts)
                     for path in (ROOT / library).rglob("*.lean"))
    root_file = ROOT / f"{library}.lean"
    listed = [name for name in IMPORT.findall(root_file.read_text(encoding="utf-8"))
              if name.startswith(library)]
    if listed != sorted(listed):
        failures.append(f"{library}: the import list of the root is not sorted")
    if len(listed) != len(set(listed)):
        failures.append(f"{library}: the import list of the root repeats a module")
    for name in listed:
        if not module_path(name).is_file():
            failures.append(f"{name}: imported by the root but missing on disk")

    reached: set[str] = set()

    def walk(module: str) -> None:
        path = module_path(module)
        if module in reached or not path.is_file():
            return
        reached.add(module)
        for name in IMPORT.findall(path.read_text(encoding="utf-8")):
            if name.startswith(library):
                walk(name)

    walk(library)
    for module in modules:
        if module not in reached:
            failures.append(f"{module}: built by the glob but unreachable from {library}.lean")
    return len(modules)


def main() -> int:
    failures: list[str] = []
    counts = [f"{library}: {check(library, failures)} modules" for library in LIBRARIES]
    for failure in failures:
        print(f"library-root: {failure}", file=sys.stderr)
    if failures:
        return 1
    print(f"LIBRARY-ROOT GUARD OK ({', '.join(counts)}, all reachable)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
