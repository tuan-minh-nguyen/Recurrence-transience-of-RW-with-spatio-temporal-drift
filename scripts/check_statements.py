#!/usr/bin/env python3
"""Check that the statements that were compared have not changed.

`docs/statements.json` contains, for every definition, hypothesis, lemma and
theorem of the paper that was compared with Lean, its LaTeX text in
`paper/main.tex` with the line numbers, and the text of the Lean restatement in
`StatementCheck/`.  This script fails if one of these texts is different now,
because the comparison recorded in `docs/STATEMENT.md` then no longer applies.
It also checks that the Lean code quoted in `docs/STATEMENT.md` is that of the
library.  It does not compare the mathematics.

    python3 scripts/check_statements.py             # compare with the current files
    python3 scripts/check_statements.py --record    # after a new comparison
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEX = ROOT / "paper" / "main.tex"
RECORD = ROOT / "docs" / "statements.json"
DOCUMENT = ROOT / "docs" / "STATEMENT.md"

# Name, first line, last line (the first one after the first line), restatement.
ITEMS: list[tuple[str, str, str, tuple[str, str] | None]] = [
    ("The process, recurrence and transience",
     r"^Let \$\(X_t\)_\{t\\in \\mathbb Z_\+\}\$ be a discrete-time", r"\\end\{itemize\}", None),
    ("Hypotheses (H1) and (H2)", r"^\\item\[\(H1\)\]", r"\\end\{itemize\}", None),
    ("Theorem 1.1", r"\\begin\{theorem\}\\label\{thm:main\}", r"\\end\{theorem\}",
     ("StatementCheck/Theorems.lean", "theorem_1_1")),
    ("The entrance and exit times, and hypothesis (H3)",
     r"^Let \$\\sigma_0:=\\zeta_0:=0\$", r"\\end\{itemize\}", None),
    ("Theorem 1.2", r"\\begin\{theorem\}\\label\{thm:transience\}", r"\\end\{theorem\}",
     ("StatementCheck/Theorems.lean", "theorem_1_2")),
    ("Lemma 2.1", r"\\begin\{lemma\}\\label\{lem:Y-drift\}", r"\\end\{lemma\}",
     ("StatementCheck/Lemmas.lean", "lemma_2_1")),
    ("Lemma 2.2", r"\\begin\{lemma\}\\label\{lem:interval-exit\}", r"\\end\{lemma\}",
     ("StatementCheck/Lemmas.lean", "lemma_2_2")),
    ("Lemma 3.1", r"\\begin\{lemma\}\\label\{lem:one-trial\}", r"\\end\{lemma\}",
     ("StatementCheck/Lemmas.lean", "lemma_3_1")),
    ("Lemma 3.2", r"\\begin\{lemma\}\\label\{lem:escape-scale\}", r"\\end\{lemma\}",
     ("StatementCheck/Lemmas.lean", "lemma_3_2")),
]


def extract_tex(lines: list[str], first: str, last: str, name: str) -> dict:
    """The lines from the only match of `first` to the next match of `last`."""
    starts = [i for i, line in enumerate(lines) if re.search(first, line)]
    if len(starts) != 1:
        raise SystemExit(f"statement-check: {name}: {len(starts)} places in paper/main.tex "
                         "look like this statement, expected exactly one")
    end = next((i for i in range(starts[0], len(lines)) if re.search(last, lines[i])), None)
    if end is None:
        raise SystemExit(f"statement-check: {name}: the end of the statement was not found")
    return {"file": "paper/main.tex", "first_line": starts[0] + 1, "last_line": end + 1,
            "text": "\n".join(lines[starts[0]:end + 1])}


def extract_lean(path: str, theorem: str) -> dict:
    """The statement of a theorem: from the keyword to the `:=` before its proof."""
    lines = (ROOT / path).read_text(encoding="utf-8").split("\n")
    starts = [i for i, line in enumerate(lines) if re.match(rf"theorem {theorem}\b", line)]
    if len(starts) != 1:
        raise SystemExit(f"statement-check: {path}: {len(starts)} theorems named {theorem}")
    end = next(i for i in range(starts[0], len(lines)) if lines[i].endswith(":= by"))
    return {"file": path, "theorem": theorem, "text": "\n".join(lines[starts[0]:end + 1])}


def current() -> list[dict]:
    lines = TEX.read_text(encoding="utf-8").split("\n")
    items = []
    for name, first, last, lean in ITEMS:
        items.append({"name": name, "paper": extract_tex(lines, first, last, name),
                      "lean": extract_lean(*lean) if lean else None})
    return items


def normalise(text: str) -> str:
    return " ".join(text.split())


def quoted_declarations() -> tuple[int, list[str]]:
    """Compare the Lean code in the document with the sources of the library."""
    library = normalise("\n".join(path.read_text(encoding="utf-8") for path in
                                  sorted((ROOT / "SpatioTemporalDrift").rglob("*.lean"))))
    blocks = re.findall(r"^```lean\n(.*?)^```", DOCUMENT.read_text(encoding="utf-8"), re.S | re.M)
    quoted = [code for block in blocks for code in block.strip().split("\n\n")]
    changed = [code.split("\n")[0] for code in quoted if normalise(code) not in library]
    return len(quoted), [f"docs/STATEMENT.md quotes Lean code that is not in the library: {line}"
                         for line in changed]


def main() -> int:
    parser = argparse.ArgumentParser(allow_abbrev=False, description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--record", action="store_true",
                        help="store the current texts; only after a new comparison")
    args = parser.parse_args()
    items = current()
    if args.record:
        RECORD.write_text(json.dumps(items, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"recorded {len(items)} statements in {RECORD.relative_to(ROOT)}")
        return 0

    recorded = json.loads(RECORD.read_text(encoding="utf-8"))
    failures = []
    if [item["name"] for item in recorded] != [item["name"] for item in items]:
        failures.append("the list of statements is different from the recorded one")
    for old, new in zip(recorded, items):
        name = new["name"]
        if normalise(old["paper"]["text"]) != normalise(new["paper"]["text"]):
            failures.append(f"{name}: the text in paper/main.tex has changed since the comparison")
        elif (old["paper"]["first_line"], old["paper"]["last_line"]) != (
                new["paper"]["first_line"], new["paper"]["last_line"]):
            failures.append(f"{name}: the text is unchanged but has moved to lines "
                            f"{new['paper']['first_line']}-{new['paper']['last_line']}; update the "
                            "links and run this script with --record")
        if (old["lean"] is None) != (new["lean"] is None):
            failures.append(f"{name}: a Lean restatement was added or removed")
        elif new["lean"] and normalise(old["lean"]["text"]) != normalise(new["lean"]["text"]):
            failures.append(f"{name}: the Lean restatement has changed since the comparison")
    quoted, changed = quoted_declarations()
    failures += changed
    if quoted == 0:
        failures.append("docs/STATEMENT.md quotes no Lean code")
    if failures:
        for failure in failures:
            print(f"statement-check: {failure}", file=sys.stderr)
        print("Compare the statements again, update docs/STATEMENT.md, and record the new texts "
              "with --record.", file=sys.stderr)
        return 1
    restated = sum(1 for item in items if item["lean"])
    print(f"STATEMENT TEXTS OK ({len(items)} passages of the paper and {restated} Lean "
          f"restatements are those that were compared, {quoted} quoted declarations are current)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
