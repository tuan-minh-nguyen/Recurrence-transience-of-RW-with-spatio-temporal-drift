# Theorems 1.1 and 1.2 in Lean

Source: [paper/main.tex](../paper/main.tex), [Theorem 1.1](../paper/main.tex#L131) and [Theorem 1.2](../paper/main.tex#L161). The Lean theorems are [`recurrence`](../SpatioTemporalDrift/Recurrence/MainTheorem.lean) and [`transience`](../SpatioTemporalDrift/Transience/MainTheorem.lean).

## The statements

```lean
theorem recurrence [IsProbabilityMeasure μ] (hX : Adapted ℱ X) (hnonneg : ∀ t ω, 0 ≤ X t ω)
    {x₀ : ℝ} (hx₀ : ∀ ω, X 0 ω = x₀) (ha : 0 < a) {α β ρ : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ici ((1 + α) / 2)) (hρ : 0 < ρ) (h1 : HypothesisH1 μ ℱ X)
    (h2 : HypothesisH2 μ ℱ X a) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (hdrift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω →
      (μ[increment X t | ℱ t]) ω ≤ ρ * (X t ω ^ α / (t : ℝ) ^ β)) :
    IsRecurrent μ X a

theorem transience [IsProbabilityMeasure μ] (hX : Adapted ℱ X) (hnonneg : ∀ t ω, 0 ≤ X t ω)
    {x₀ : ℝ} (_hx₀ : ∀ ω, X 0 ω = x₀) (ha : 0 < a) {α β ρ : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ico 0 ((α + 1) / 2)) (hρ : 0 < ρ) (h1 : HypothesisH1 μ ℱ X)
    (h2 : HypothesisH2 μ ℱ X a) (h3 : HypothesisH3 μ hX a) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (hdrift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω →
      ρ * (X t ω ^ α / (t : ℝ) ^ β) ≤ (μ[increment X t | ℱ t]) ω) :
    IsTransient μ X
```

Here `Ω` is a measurable space with a measure `μ`, `ℱ : Filtration ℕ m0` is the filtration, `X : ℕ → Ω → ℝ` is the process and `a : ℝ` is the level. The definitions are in [Model.lean](../SpatioTemporalDrift/Model.lean):

```lean
def increment (X : ℕ → Ω → ℝ) (t : ℕ) : Ω → ℝ :=
  fun ω ↦ X (t + 1) ω - X t ω

def IsRecurrent (μ : Measure Ω) (X : ℕ → Ω → ℝ) (a : ℝ) : Prop :=
  μ {ω | ∃ᶠ t in atTop, X t ω < a} = 1

def IsTransient (μ : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  μ {ω | Tendsto (fun t ↦ X t ω) atTop atTop} = 1

def HypothesisH1 (μ : Measure Ω) (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ t : ℕ, ∀ᵐ ω ∂μ,
    (μ⁻[{ω | L < |increment X t ω|}.indicator
      (fun ω ↦ ENNReal.ofReal (increment X t ω ^ 2)) | ℱ t]) ω ≤ ENNReal.ofReal ε

def HypothesisH2 (μ : Measure Ω) (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (a : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, ∀ᵐ ω ∂μ, a ≤ X t ω →
    ENNReal.ofReal B ≤ (μ⁻[fun ω ↦ ENNReal.ofReal (increment X t ω ^ 2) | ℱ t]) ω

def HypothesisH3 (μ : Measure Ω) (hX : Adapted ℱ X) (a : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ j : ℕ, 1 ≤ j → ∀ᵐ ω ∂μ, entranceTime X a j ω < ⊤ →
    (μ⁻[fun ω ↦ (sojournTime X a j ω : ℝ≥0∞) |
      (isStoppingTime_entranceTime hX a j).measurableSpace]) ω ≤ C
```

`entranceTime X a j`, `exitTime X a j` and `sojournTime X a j` are the times $\sigma_j$, $\zeta_j$ and the durations $R_j=\zeta_j-\sigma_j$. The notation `μ[f | m]` is the conditional expectation of an integrable random variable, and `μ⁻[f | m]` is the conditional expectation of a random variable with values in $[0,\infty]$.

## The same statements in terms of Mathlib

[Theorems.lean](../StatementCheck/Theorems.lean) contains Theorems 1.1 and 1.2 without any definition of this repository: [`theorem_1_1`](../StatementCheck/Theorems.lean) and [`theorem_1_2`](../StatementCheck/Theorems.lean). The hypotheses, the times $\sigma_j$ and $\zeta_j$, and the $\sigma$-algebras $\mathcal F_{\sigma_j}$ are written out there, so that the theorems can be read next to the manuscript. [Lemmas.lean](../StatementCheck/Lemmas.lean) contains Lemmas 2.1, 2.2, 3.1 and 3.2 in the same form. Lean checks that each of these six statements follows from the corresponding theorem of the library.

## Comparison with the manuscript

### Premises

Every variable, hypothesis and instance argument of the two Lean theorems belongs to one of the following classes. *Standing* means a standing assumption of Section 1.1 of the manuscript, *stated* means a premise that is stated in the theorem, and *typing* means a declaration of the objects without mathematical content. No argument is left over.

| Argument in Lean | Class | Manuscript |
| --- | --- | --- |
| `Ω`, `m0 : MeasurableSpace Ω`, `μ : Measure Ω` | typing | the probability space |
| `[IsProbabilityMeasure μ]` | standing | $\mathbb P$ is a probability measure |
| `ℱ : Filtration ℕ m0` | standing | the filtration, [line 81](../paper/main.tex#L81) |
| `X : ℕ → Ω → ℝ`, `hX : Adapted ℱ X` | standing | the process is adapted |
| `hnonneg` | standing | $X_t$ has values in $[0,\infty)$ |
| `x₀`, `hx₀` | standing | the initial state is deterministic |
| `a`, `ha` | standing | $a\gt0$ is fixed |
| `α`, `β`, `ρ` with `hα`, `hβ`, `hρ` | stated | the ranges of the parameters |
| `h1`, `h2` | stated | (H1) and (H2), [line 117](../paper/main.tex#L117) |
| `h3` (Theorem 1.2 only) | stated | (H3), [line 156](../paper/main.tex#L156) |
| `t₀`, `ht₀` | stated | the deterministic integer $t_0\ge1$ |
| `hdrift` | stated | (1) in Theorem 1.1, (2) in Theorem 1.2 |

In the manuscript the premise of Theorem 1.2 is that $\rho\gt0$ and $t_0\ge1$ exist. In Lean they are variables of the theorem, which is the same. The proof of Theorem 1.2 does not use that the initial state is deterministic.

### Conventions

* **Conditional expectations.** (H1), (H2) and (H3) are stated with the conditional expectation of a random variable with values in $[0,\infty]$, which exists without any integrability assumption. Lean proves in [Hypotheses.lean](../StatementCheck/Hypotheses.lean) that (H1) is equivalent to the same inequality for the usual conditional expectation together with the integrability of $\Delta_{t+1}^2$ ([`hypothesisH1_iff`](../StatementCheck/Hypotheses.lean)), and that (H2) is equivalent to the usual inequality if these squares are integrable ([`hypothesisH2_iff`](../StatementCheck/Hypotheses.lean)).
* **Drift.** Mathlib assigns the value $0$ to the usual conditional expectation of a random variable that is not integrable. This does not occur here, since (H1) implies that the increments are integrable ([`HypothesisH1.integrable_increment`](../SpatioTemporalDrift/Moments.lean)).
* **The constant in (H1)** is a real number `L` in Lean. A negative value is allowed, but it gives the same condition as $L=0$, so that the hypothesis does not change.
* **Powers.** The powers with real exponents and the quotient in (1) and (2) only occur where $X_t\ge a\gt0$ and $t\ge1$. The conventions of Lean for the base $0$ and for division by $0$ are not used.
* **Infinite times.** The times $\sigma_j$ and $\zeta_j$ have values in $\lbrace0,1,2,\dots\rbrace\cup\lbrace\infty\rbrace$, and the infimum of the empty set is $\infty$. If $\sigma_j\lt\infty$ and $\zeta_j=\infty$, then $R_j=\infty$. Where $\sigma_j=\infty$, Lean assigns the value $0$ to $R_j$, but (H3) concerns the event $\lbrace\sigma_j\lt\infty\rbrace$ only. The times and durations are described by [`entranceTime_eq_iff`](../StatementCheck/Hypotheses.lean), [`exitTime_eq_iff`](../StatementCheck/Hypotheses.lean) and [`sojournTime_of_eq`](../StatementCheck/Hypotheses.lean).
* **The $\sigma$-algebra $\mathcal F_\tau$** consists of the events $A$ with $A\cap\lbrace\tau\le n\rbrace\in\mathcal F_n$ for every $n$. Mathlib also requires that $A$ belongs to the $\sigma$-algebra generated by all $\mathcal F_n$. On $\lbrace\tau\lt\infty\rbrace$ the two definitions give the same conditional expectations ([`condLExp_stoppedSigmaAlgebra`](../StatementCheck/Hypotheses.lean)), and `theorem_1_2` is stated with the first one.
* **Infinitely often** is written as `∃ᶠ t in atTop`. This means that the set of these $t$ is infinite, as stated in `theorem_1_1`; see also [`isRecurrent_iff`](../StatementCheck/Hypotheses.lean) and [`isTransient_iff`](../StatementCheck/Hypotheses.lean).

### The lemmas

| Manuscript | Lean | Differences |
| --- | --- | --- |
| [Lemma 2.1](../paper/main.tex#L210) | [`exists_diffusiveTime_lt_top`](../SpatioTemporalDrift/Recurrence/DiffusiveScale.lean) | none |
| [Lemma 2.2](../paper/main.tex#L311) | [`exists_interval_exit`](../SpatioTemporalDrift/Recurrence/IntervalExit.lean) | $N$ is real-valued instead of almost surely finite |
| [Lemma 3.1](../paper/main.tex#L521) | [`exists_one_trial`](../SpatioTemporalDrift/Transience/OneTrial.lean) | $N$ is real-valued instead of almost surely finite; $t_0\ge1$ is not required, and $\alpha$ and $\beta$ may be any real numbers |
| [Lemma 3.2](../paper/main.tex#L618) | [`exists_escape`](../SpatioTemporalDrift/Transience/Escape.lean) | the stopping time may be infinite with positive probability, and the conclusion holds where it is finite |

The conditions $s\ge t_0$, $X_s\gt a$, $N\ge N_0$ and $X_s\in[a,\gamma N]$ are required almost surely, not for every $\omega$. The value $X_s$ at a random time is [`valueAt`](../SpatioTemporalDrift/StoppingTimes.lean) in the library. It is defined as $0$ where $s=\infty$. It occurs in the statements of Lemmas 2.2 and 3.1, where all times are almost surely finite, and the restatements in [Lemmas.lean](../StatementCheck/Lemmas.lean) avoid it.

### The hypotheses can be satisfied

[Examples.lean](../StatementCheck/Examples.lean) contains a process that satisfies the hypotheses. Let $-1\lt\alpha\lt1$, $\beta\ge\max\lbrace\alpha,0\rbrace$ and $0\lt\rho\le1$, and let $a=1/2$. We consider the nearest-neighbour walk on $\lbrace0,1,2,\dots\rbrace$ with $X_0=0$ that moves from $0$ to $1$, and at the time $t$ from $x\ge1$ to $x\pm1$ with probabilities $\frac12(1\pm\rho x^\alpha/t^\beta)$. It satisfies (H1), (H2) and (H3), and it satisfies (1) and (2) with equality ([`exists_walk`](../StatementCheck/Examples.lean)). By the two theorems it is recurrent if $\beta\ge(1+\alpha)/2$ and transient if $\beta\lt(1+\alpha)/2$ ([`exists_walk_recurrent_or_transient`](../StatementCheck/Examples.lean)).

This covers all $\alpha$ and $\beta$ of Theorem 1.1, and those of Theorem 1.2 with $\beta\ge\alpha$. The parameters $0\le\beta\lt\alpha$ of Theorem 1.2 are not covered.

### How the comparison was made

The comparison was made on 26 December 2026 by two AI agents, both of them instances of Claude. It is a reading of the two texts and not a machine check, and it does not replace a comparison by the reader.

* The first agent wrote the Lean code, the restatements in `StatementCheck/` and this document.
* The second agent had not taken part in the formalisation and was asked to refute the correspondence. It wrote down the two theorems and the four lemmas from the manuscript before it opened any Lean file of this repository. In its version the conditional expectations are characterised by their integrals over the events of the $\sigma$-algebra. It then proved in Lean that its version of each statement follows from the library, and that the types of `recurrence` and `transience` follow from its versions of Theorems 1.1 and 1.2.

The second agent classified all arguments of the two Lean theorems and found none that is not a premise or a standing assumption of the manuscript. It listed twenty differences in the formulation. None of them makes a Lean statement weaker than that of the manuscript. In two places the manuscript leaves the reading open, namely the definition of $\mathcal F_\tau$ and the question whether the conditions on $s$ and $N$ hold surely or almost surely. Lean covers both readings. The differences that concern the meaning are described above.

The compared texts are stored in [statements.json](statements.json). The workflow [Statement check](../.github/workflows/statements.yml) fails if one of them changes, and the comparison then has to be repeated.
