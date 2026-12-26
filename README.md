# Recurrence and transience of random walks with drift $\rho x^\alpha/t^\beta$

[![Lean verification](https://github.com/tuan-minh-nguyen/Recurrence-transience-of-RW-with-spatio-temporal-drift/actions/workflows/verification.yml/badge.svg?branch=main)](https://github.com/tuan-minh-nguyen/Recurrence-transience-of-RW-with-spatio-temporal-drift/actions/workflows/verification.yml)
[![Statement check](https://github.com/tuan-minh-nguyen/Recurrence-transience-of-RW-with-spatio-temporal-drift/actions/workflows/statements.yml/badge.svg?branch=main)](https://github.com/tuan-minh-nguyen/Recurrence-transience-of-RW-with-spatio-temporal-drift/actions/workflows/statements.yml)

Lean formalisation of Theorems 1.1 and 1.2 of the manuscript
*Recurrence and transience of random walks with drift* $\rho x^\alpha/t^\beta$ by
Ngo P. N. Ngoc and [Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/).

[LaTeX](paper/main.tex) · [PDF](paper/main.pdf)

The verification table follows the manuscript in `paper/main.tex`, added on 26 December 2026.

## Model

Let $X_0,X_1,X_2,\dots$ be a process with values in $[0,\infty)$ that is adapted to
a filtration $\mathcal F_0\subseteq\mathcal F_1\subseteq\cdots$ and has a
deterministic initial state $X_0$. We write $\Delta_{t+1}=X_{t+1}-X_t$ for its
increments and fix $a\gt0$. The Markov property is not assumed. The process is

* *recurrent* if $\mathbb P(X_t\lt a\text{ infinitely often})=1$;
* *transient* if $\mathbb P(X_t\to\infty)=1$.

The increments satisfy the following two hypotheses.

**(H1)** For every $\varepsilon\gt0$ there is a deterministic $L\lt\infty$ such that, for every $t\ge0$,

```math
\mathbb E\left(\Delta_{t+1}^2\,\mathbf 1_{\{|\Delta_{t+1}|>L\}}\,\middle|\,\mathcal F_t\right)\le\varepsilon\quad\text{a.s.}
```

**(H2)** There is $B\gt0$ such that, for every $t\ge0$,

```math
\mathbb E\left(\Delta_{t+1}^2\,\middle|\,\mathcal F_t\right)\ge B\quad\text{a.s. on }\{X_t\ge a\}.
```

For transience we also control the time that the process spends in $[0,a]$. Let
$\sigma_0=\zeta_0=0$, and let

```math
\sigma_{j+1}=\inf\{t>\zeta_j:X_t\le a\},\qquad\zeta_{j+1}=\inf\{t\ge\sigma_{j+1}:X_t>a\}
```

be the successive entrance and exit times of $[0,a]$.

**(H3)** There is a deterministic $C\lt\infty$ such that, for every $j\ge1$,

```math
\mathbb E\left(\zeta_j-\sigma_j\,\middle|\,\mathcal F_{\sigma_j}\right)\le C\quad\text{a.s. on }\{\sigma_j<\infty\}.
```

## Theorem 1.1 — Recurrence

Let $\alpha\in(-1,1)$, $\beta\ge(1+\alpha)/2$ and $\rho\gt0$. Suppose that the
process satisfies (H1) and (H2), and that there is a deterministic integer
$t_0\ge1$ such that, for every $t\ge t_0$,

```math
\mathbb E\left(\Delta_{t+1}\,\middle|\,\mathcal F_t\right)\le\rho\,\frac{X_t^\alpha}{t^\beta}\quad\text{a.s. on }\{X_t\ge a\}.
```

Then $\mathbb P(X_t\lt a\text{ infinitely often})=1$.

## Theorem 1.2 — Transience

Let $\alpha\in(-1,1)$ and $0\le\beta\lt(1+\alpha)/2$. Suppose that the process
satisfies (H1), (H2) and (H3), and that there are $\rho\gt0$ and a deterministic
integer $t_0\ge1$ such that, for every $t\ge t_0$,

```math
\mathbb E\left(\Delta_{t+1}\,\middle|\,\mathcal F_t\right)\ge\rho\,\frac{X_t^\alpha}{t^\beta}\quad\text{a.s. on }\{X_t\ge a\}.
```

Then $\mathbb P(X_t\to\infty)=1$.

## Verification

We use Lean 4.33.1 with the dependencies pinned in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

[Theorem 1.1](SpatioTemporalDrift/Recurrence/MainTheorem.lean) and
[Theorem 1.2](SpatioTemporalDrift/Transience/MainTheorem.lean) are formalised
in full. The Lean proofs follow the arguments of the manuscript, and
[docs/PROOF.md](docs/PROOF.md) lists the Lean declarations for the individual
steps and for the numbered equations.

The library contains no `sorry`, project-defined axioms or `native_decide`.

For the exact theorems and their comparison with the manuscript, see
[docs/STATEMENT.md](docs/STATEMENT.md). The [proof graph](docs/PROOF-GRAPH.md)
records textual dependencies in the manuscript, not verification of the proofs.

### Verification status

**Formalised** denotes a verified Lean proof. The correspondence between the manuscript and Lean is an agent review, not a machine check of the manuscript prose.

| Manuscript statement | Lean status |
| --- | --- |
| [Theorem 1.1 · Recurrence](paper/main.tex#L131) | **Formalised**. [Theorem](SpatioTemporalDrift/Recurrence/MainTheorem.lean) · [Statement in terms of Mathlib](StatementCheck/Theorems.lean) |
| [Theorem 1.2 · Transience](paper/main.tex#L161) | **Formalised**. [Theorem](SpatioTemporalDrift/Transience/MainTheorem.lean) · [Statement in terms of Mathlib](StatementCheck/Theorems.lean) |
| [Section 1.1 · The process and the hypotheses](paper/main.tex#L79) | **Formalised**. [Definitions](SpatioTemporalDrift/Model.lean) · [Moments of the increments](SpatioTemporalDrift/Moments.lean) · [Usual forms of the hypotheses](StatementCheck/Hypotheses.lean) |
| [Lemma 2.1 · Return to the diffusive scale](paper/main.tex#L210) | **Formalised**. [Lemma and proof](SpatioTemporalDrift/Recurrence/DiffusiveScale.lean) |
| [Lemma 2.2 · Exit from an interval](paper/main.tex#L311) | **Formalised**. [Concave functions](SpatioTemporalDrift/Recurrence/ConcaveFunction.lean) · [Supermartingale and exit time](SpatioTemporalDrift/Recurrence/ExitSupermartingale.lean) · [Lemma](SpatioTemporalDrift/Recurrence/IntervalExit.lean) |
| [Proof of Theorem 1.1](paper/main.tex#L440) | **Formalised**. [Successive trials](SpatioTemporalDrift/Recurrence/MainTheorem.lean) |
| [Lemma 3.1 · One trial](paper/main.tex#L521) | **Formalised**. [Upward jumps](SpatioTemporalDrift/Transience/UpwardJump.lean) · [Growth up to the level N](SpatioTemporalDrift/Transience/Growth.lean) · [Lemma](SpatioTemporalDrift/Transience/OneTrial.lean) |
| [Lemma 3.2 · Escape to infinity](paper/main.tex#L618) | **Formalised**. [Conditional Doob inequality](SpatioTemporalDrift/Transience/MaximalInequality.lean) · [One stage](SpatioTemporalDrift/Transience/EscapeStep.lean) · [Bound for the horizon](SpatioTemporalDrift/Transience/Horizon.lean) · [Growth of the levels](SpatioTemporalDrift/Transience/LevelGrowth.lean) · [Stages](SpatioTemporalDrift/Transience/EscapeStages.lean) · [Lemma](SpatioTemporalDrift/Transience/Escape.lean) |
| [Proof of Theorem 1.2, Step 1](paper/main.tex#L683) | **Formalised**. [Visits below the level a](SpatioTemporalDrift/Transience/VisitsBelow.lean) · [Lévy's theorem along random times](SpatioTemporalDrift/StoppingConditional.lean) |
| [Proof of Theorem 1.2, Step 2](paper/main.tex#L700) | **Formalised**. [Entrance times and (H3)](SpatioTemporalDrift/Transience/Entrance.lean) · [Successive trials](SpatioTemporalDrift/Transience/Trials.lean) |
| [Proof of Theorem 1.2, Step 3](paper/main.tex#L720) | **Formalised**. [Divergence of the conditional probabilities](SpatioTemporalDrift/Transience/Divergence.lean) |
| [Proof of Theorem 1.2, Step 4](paper/main.tex#L744) | **Formalised**. [Timely trials and conclusion](SpatioTemporalDrift/Transience/MainTheorem.lean) |

### External inputs

There are none. Doob's maximal inequality, Lévy's upward theorem and the conditional Borel–Cantelli lemma are theorems of [Mathlib](https://github.com/leanprover-community/mathlib4). The conditional forms that the manuscript uses are derived from them in this repository.

### What the badges report

| Badge | Confirmed by the workflow | Not confirmed |
| --- | --- | --- |
| [Lean verification](.github/workflows/verification.yml) | From a fresh checkout, Lean accepts every proof in the repository, and the proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. | That the theorems say the same as the manuscript. |
| [Statement check](.github/workflows/statements.yml) | The theorems and lemmas, written out in terms of Mathlib in [StatementCheck](StatementCheck/Theorems.lean), follow from the library. The passages of the manuscript and the Lean statements are the ones that were compared in [docs/STATEMENT.md](docs/STATEMENT.md). | The comparison itself. It was made by AI agents and can be repeated by reading the two texts. |

The second badge fails as soon as one of the compared statements changes in the manuscript or in Lean.

### Reproducing the checks

With the pinned Lean toolchain installed, we run the following commands from the
repository root.

```bash
lake exe cache get
bash scripts/check_all.sh
bash scripts/check_statements.sh
```

```text
scripts/check_all.sh
  lake build --wfail                    both libraries, with warnings as errors
                                        check for placeholders and changed resource limits
  scripts/check_library_root.py         every module is reachable from the roots
  scripts/axioms.lean                   an axiom scan over the whole repository
  leanchecker                           a second pass of the kernel over all compiled proofs
  scripts/build_proof_graph.py          the proof graph against the manuscript
  scripts/check_doc_links.py            links to files and to lines of the manuscript
  scripts/check_markdown_math.py        formulas in the documents
  scripts/check_declarations.py         the declarations named in the documents exist

scripts/check_statements.sh
  scripts/statement_check.lean          the restatements use Mathlib only and follow from the library
  scripts/check_statements.py           the compared texts are unchanged
```

The axiom scan is the gate against an unnoticed `sorry`: it imports the library
in a fresh process and reports every constant whose closure uses an axiom other
than `propext`, `Classical.choice` and `Quot.sound`.

Both workflows run on pushes and pull requests to `main` and can be started manually.

## Repository layout

| | |
| --- | --- |
| `paper/` | the manuscript: `main.tex`, `refs.bib` and `main.pdf` |
| `SpatioTemporalDrift/` | the Lean library: the model, general facts on conditional expectations and stopping times, and the proofs of the two theorems in `Recurrence/` and `Transience/` |
| `StatementCheck/` | the statements of the manuscript in terms of Mathlib, the usual forms of the hypotheses, and an example |
| `docs/` | the statements and their comparison, the correspondence of the proofs, and the proof graph |
| `scripts/` | the checks |

## Licence

Apache-2.0; see [LICENSE](LICENSE).
