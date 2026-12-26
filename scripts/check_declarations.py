#!/usr/bin/env python3
"""Every Lean declaration named in the documents must exist in the linked file.

README.md and docs/ refer to declarations by links such as
[`recurrence`](SpatioTemporalDrift/Recurrence/MainTheorem.lean).  This script
collects these links and asks Lean whether the declaration, in the namespace
`SpatioTemporalDrift` or `StatementCheck`, belongs to the module of that file.
Both libraries must have been built.

    python3 scripts/check_declarations.py
"""
from __future__ import annotations

import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
LINK = re.compile(r"\[`([^`\s]+)`\]\(([^)\s#]+)\.lean(?:#[^)]*)?\)")

LEAN = """import Lean
import SpatioTemporalDrift
import StatementCheck
open Lean Elab Command

def links : List (String × String) := [
{links}]

run_cmd do
  let env ← getEnv
  let mut failures : Array MessageData := #[]
  for (name, module) in links do
    let found := [`SpatioTemporalDrift, `StatementCheck].any fun ns ↦
      match env.getModuleIdxFor? (ns ++ name.toName) with
      | some i => (env.header.moduleNames[i.toNat]!).toString == module
      | none => false
    unless found do failures := failures.push m!"{{name}} is not declared in {{module}}"
  if failures.isEmpty then logInfo m!"DECLARATION GUARD OK ({{links.length}} declarations)"
  else throwError MessageData.joinSep failures.toList "\\n"
"""


def main() -> int:
    links: set[tuple[str, str]] = set()
    for path in [ROOT / "README.md", *sorted((ROOT / "docs").glob("*.md"))]:
        for name, target in LINK.findall(path.read_text(encoding="utf-8")):
            module = (path.parent / target).resolve().relative_to(ROOT)
            links.add((name, ".".join(module.parts)))
    if not links:
        print("DECLARATION GUARD FAILED: no links to declarations found", file=sys.stderr)
        return 1
    rows = ",\n".join(f'  ("{name}", "{module}")' for name, module in sorted(links))
    with tempfile.TemporaryDirectory() as directory:
        source = pathlib.Path(directory) / "Links.lean"
        source.write_text(LEAN.format(links=rows), encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", str(source)], cwd=ROOT, text=True,
                                capture_output=True, check=False)
    sys.stdout.write(result.stdout)
    sys.stderr.write(result.stderr)
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
