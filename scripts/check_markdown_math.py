#!/usr/bin/env python3
"""Check that the inline mathematics of the documents survives GitHub's Markdown.

GitHub applies the CommonMark rules for escapes, emphasis and tables before it
extracts inline mathematics.  Hence some characters that are harmless in LaTeX
change a formula, or cut off the table row that contains it:

* a raw `|` ends the table cell;
* `\\,` `\\{` `\\}` lose their backslash;
* `*` pairs with another `*` and becomes emphasis;
* `<` and `>` are escaped;
* `_` directly after `}` or `)` can open emphasis.

Fenced ```math blocks are not affected.
"""
from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
INLINE = re.compile(r"(?<!\$)\$(?!\$)((?:[^$\n])+?)\$(?!\$)")
FENCE = re.compile(r"^```.*?^```", re.S | re.M)


def check(path: pathlib.Path) -> tuple[int, list[str]]:
    name = path.relative_to(ROOT)
    text = path.read_text(encoding="utf-8")
    problems: list[str] = []
    if len(re.findall(r"^```", text, re.M)) % 2:
        problems.append(f"{name}: an unbalanced ``` fence")
    # blank out fenced blocks, but keep the line numbers
    text = FENCE.sub(lambda match: re.sub(r"[^\n]", " ", match.group(0)), text)
    count = 0
    header_cells = None
    for number, line in enumerate(text.split("\n"), 1):
        in_table = line.startswith("|")
        for match in INLINE.finditer(line):
            count += 1
            formula = match.group(1)
            if in_table and "|" in formula:
                problems.append(f"{name}:{number}: `|` ends the table cell: {formula}")
            if re.search(r"\\[^A-Za-z]", formula):
                problems.append(f"{name}:{number}: a backslash before a non-letter is lost: {formula}")
            if "*" in formula:
                problems.append(f"{name}:{number}: `*` becomes emphasis: {formula}")
            if "<" in formula or ">" in formula:
                problems.append(f"{name}:{number}: `<` or `>` is escaped: {formula}")
            if re.search(r"[})]_", formula):
                problems.append(f"{name}:{number}: `_` after a bracket opens emphasis: {formula}")
        if not in_table:
            header_cells = None
            continue
        cells = len(line.split("|")) - 2
        if header_cells is None:
            header_cells = cells
        elif cells != header_cells:
            problems.append(f"{name}:{number}: {cells} cells, but the header has {header_cells}")
    return count, problems


def main() -> int:
    total = 0
    problems: list[str] = []
    for path in [ROOT / "README.md", *sorted((ROOT / "docs").glob("*.md"))]:
        count, found = check(path)
        total += count
        problems += found
    if problems:
        print("MARKDOWN MATH GUARD FAILED", file=sys.stderr)
        for problem in problems:
            print("  " + problem, file=sys.stderr)
        return 1
    print(f"MARKDOWN MATH GUARD OK ({total} inline formulas)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
