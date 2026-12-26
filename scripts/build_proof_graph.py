#!/usr/bin/env python3
"""Extract the dependency graph of the proofs from `paper/main.tex`.

Nodes are the theorems, the lemmas and the numbered equations.  An edge A -> B
records that the proof of A cites B with `\\ref` or `\\eqref`.  The graph is read
off the source and can be rebuilt after a change of the manuscript.  It records
textual dependencies, not the status of the Lean proofs.

    python3 scripts/build_proof_graph.py            # compare with docs/
    python3 scripts/build_proof_graph.py --write    # rebuild docs/PROOF-GRAPH.md
                                                    # and docs/proof-graph.json
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEX = ROOT / "paper" / "main.tex"
JSON_OUT = ROOT / "docs" / "proof-graph.json"
MD_OUT = ROOT / "docs" / "PROOF-GRAPH.md"

RESULTS = ("theorem", "lemma")
EQUATIONS = ("equation", "align")
LABEL = re.compile(r"\\label\{([^}]*)\}")
REF = re.compile(r"\\(?:eq)?ref\{([^}]*)\}")


def source() -> str:
    """The text of the manuscript without comments; the line numbers are kept."""
    text = TEX.read_text(encoding="utf-8")
    blank = lambda match: re.sub(r"[^\n]", "", match.group(0))
    text = re.sub(r"\\begin\{comment\}.*?\\end\{comment\}", blank, text, flags=re.S)
    return re.sub(r"(?<!\\)%.*", "", text)


def environments(text: str, names: tuple[str, ...]) -> list[dict]:
    """All environments with the given names, in the order of the text."""
    found = []
    for match in re.finditer(r"\\begin\{(" + "|".join(names) + r")\}(.*?)\\end\{\1\}", text, re.S):
        found.append({"kind": match.group(1), "body": match.group(2),
                      "start": match.start(), "end": match.end(),
                      "first_line": text.count("\n", 0, match.start()) + 1,
                      "last_line": text.count("\n", 0, match.end()) + 1})
    return found


def parse() -> dict:
    text = source()
    sections = [(match.start(), match.group(1))
                for match in re.finditer(r"\\section\{([^}]*)\}", text)]

    def section(position: int) -> tuple[int, str]:
        before = [entry for entry in sections if entry[0] <= position]
        return len(before), before[-1][1] if before else ""

    nodes: dict[str, dict] = {}
    # theorems and lemmas are numbered together within each section
    counters: dict[int, int] = {}
    results = environments(text, RESULTS)
    for env in results:
        number, title = section(env["start"])
        counters[number] = counters.get(number, 0) + 1
        label = LABEL.search(env["body"]).group(1)
        env["label"] = label
        nodes[label] = {"kind": env["kind"], "section": title,
                        "name": f"{env['kind'].capitalize()} {number}.{counters[number]}",
                        "lines": [env["first_line"], env["last_line"]], "proof": None, "refs": []}
    # numbered equations: every row of `align` without \notag or \nonumber has a number
    count = 0
    for env in environments(text, EQUATIONS):
        rows = [env["body"]] if env["kind"] == "equation" else re.split(r"\\\\(?!\w)", env["body"])
        for row in rows:
            if not row.strip() or re.search(r"\\notag|\\nonumber", row):
                continue
            count += 1
            label = LABEL.search(row)
            if label is None:
                continue
            line = text.count("\n", 0, text.index("\\label{" + label.group(1) + "}")) + 1
            inside = next((result["label"] for result in results
                           if result["start"] <= env["start"] < result["end"]), None)
            nodes[label.group(1)] = {"kind": "equation", "section": section(env["start"])[1],
                                     "name": f"({count})", "lines": [line, line],
                                     "stated_in": inside, "proved_in": None}
    # a proof belongs to the result named in its heading, or to the preceding result
    for env in environments(text, ("proof",)):
        heading = re.match(r"\[[^\]]*\\ref\{([^}]*)\}[^\]]*\]", env["body"])
        owner = heading.group(1) if heading else max(
            (result for result in results if result["start"] < env["start"]),
            key=lambda result: result["start"])["label"]
        nodes[owner]["proof"] = [env["first_line"], env["last_line"]]
        body = env["body"][heading.end():] if heading else env["body"]
        cited = [ref for ref in REF.findall(body) if ref in nodes and ref != owner]
        nodes[owner]["refs"] = sorted(set(cited), key=lambda ref: nodes[ref]["lines"][0])
        for node in nodes.values():
            if node["kind"] == "equation" and node["stated_in"] is None \
                    and env["first_line"] <= node["lines"][0] <= env["last_line"]:
                node["proved_in"] = owner
    defined = set(LABEL.findall(text))
    cited_anywhere = set(REF.findall(text))
    return {"nodes": nodes, "equations": count,
            "unresolved": sorted(cited_anywhere - defined),
            "never_cited": sorted((label for label in nodes if label not in cited_anywhere),
                                  key=lambda label: nodes[label]["lines"][0])}


def result_needs(nodes: dict[str, dict], key: str) -> list[str]:
    """The other results whose statement or equations are cited in the proof of `key`."""
    needs = []
    for ref in nodes[key]["refs"]:
        node = nodes[ref]
        target = ref if node["kind"] in RESULTS else (node["stated_in"] or node["proved_in"])
        # the drift conditions (1) and (2) are hypotheses that are stated in the theorems
        if node["kind"] == "equation" and node["stated_in"] is not None \
                and nodes[node["stated_in"]]["kind"] == "theorem":
            continue
        if target not in (None, key) and target not in needs:
            needs.append(target)
    return needs


def markdown(graph: dict) -> str:
    nodes = graph["nodes"]
    results = [key for key, node in nodes.items() if node["kind"] in RESULTS]
    link = lambda name, line: f"[{name}](../paper/main.tex#L{line})"
    edges = sum(len(nodes[key]["refs"]) for key in results)
    out = ["# The proof graph of the manuscript", "",
           "This file is generated from `paper/main.tex` by `scripts/build_proof_graph.py`. An entry "
           "records that the proof of a result cites another result or a numbered equation. It "
           "describes the text of the manuscript and is not a verification of the proofs.", "",
           f"* {len(results)} numbered results and {graph['equations']} numbered equations.",
           f"* {edges} citations of a result or an equation in the proofs, each counted once per proof.",
           f"* Unresolved references: {len(graph['unresolved'])}.", "",
           "## Dependencies between the results", "",
           "| Result | Section | Proof | Uses |", "| --- | --- | --- | --- |"]
    for key in results:
        node = nodes[key]
        first, last = node["proof"]
        needs = ", ".join(nodes[ref]["name"] for ref in result_needs(nodes, key)) or "—"
        out.append(f"| {link(node['name'], node['lines'][0])} | {node['section']} | "
                   f"{link(f'lines {first}–{last}', first)} | {needs} |")
    out += ["", "The drift conditions (1) and (2) are hypotheses and are not counted as uses of the "
            "theorems that contain them.", "",
            "## Citations in the proofs", "",
            "| Proof of | Cites |", "| --- | --- |"]
    for key in results:
        cited = ", ".join(nodes[ref]["name"] for ref in nodes[key]["refs"]) or "—"
        out.append(f"| {nodes[key]['name']} | {cited} |")
    never = [nodes[key]["name"] for key in graph["never_cited"]]
    out += ["", "## Labels that are never cited", "",
            (", ".join(never) if never else "None") + "."]
    return "\n".join(out) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(allow_abbrev=False, description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    graph = parse()
    payload = json.dumps(graph, indent=2, ensure_ascii=False) + "\n"
    text = markdown(graph)
    if args.write:
        JSON_OUT.write_text(payload, encoding="utf-8")
        MD_OUT.write_text(text, encoding="utf-8")
        print(f"wrote {JSON_OUT.relative_to(ROOT)} and {MD_OUT.relative_to(ROOT)}")
    failures = [f"unresolved reference: {ref}" for ref in graph["unresolved"]]
    if not JSON_OUT.is_file() or JSON_OUT.read_text(encoding="utf-8") != payload:
        failures.append("docs/proof-graph.json is out of date (run with --write)")
    if not MD_OUT.is_file() or MD_OUT.read_text(encoding="utf-8") != text:
        failures.append("docs/PROOF-GRAPH.md is out of date (run with --write)")
    for failure in failures:
        print(f"proof-graph: {failure}", file=sys.stderr)
    if failures:
        return 1
    results = sum(1 for node in graph["nodes"].values() if node["kind"] in RESULTS)
    print(f"PROOF-GRAPH OK ({results} results, {graph['equations']} numbered equations)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
