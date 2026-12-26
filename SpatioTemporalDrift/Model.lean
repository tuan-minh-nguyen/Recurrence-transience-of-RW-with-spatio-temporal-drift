module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Real.ENatENNReal
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.Probability.Process.Stopping

/-! # Random walks with drift `ρ x ^ α / t ^ β`: the model

We fix a probability space `(Ω, μ)`, a filtration `(ℱ_t)` indexed by `ℕ` and a process
`X : ℕ → Ω → ℝ` with nonnegative values. This file contains the definitions that occur in the
statements of the two main theorems:

* `increment X t`, the increment `Δ_{t+1} = X_{t+1} - X_t`;
* `IsRecurrent` and `IsTransient`;
* the hypotheses `HypothesisH1`, `HypothesisH2` and `HypothesisH3` of the manuscript;
* `entranceTime X a j` and `exitTime X a j`, the successive entrance and exit times `σ_j` and `ζ_j`
  of the interval `[0, a]`, and `sojournTime X a j = ζ_j - σ_j`.

The conditional expectation of a nonnegative random variable is the `[0, ∞]`-valued one,
`μ⁻[· | m]`. Hence the three hypotheses do not presuppose any integrability; in particular
`HypothesisH1` implies that the increments are square integrable. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- The increment `Δ_{t+1} = X_{t+1} - X_t`. -/
def increment (X : ℕ → Ω → ℝ) (t : ℕ) : Ω → ℝ :=
  fun ω ↦ X (t + 1) ω - X t ω

/-- The process is recurrent if `ℙ(X_t < a infinitely often) = 1`. -/
def IsRecurrent (μ : Measure Ω) (X : ℕ → Ω → ℝ) (a : ℝ) : Prop :=
  μ {ω | ∃ᶠ t in atTop, X t ω < a} = 1

/-- The process is transient if `ℙ(X_t → ∞) = 1`. -/
def IsTransient (μ : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  μ {ω | Tendsto (fun t ↦ X t ω) atTop atTop} = 1

/-- An event that holds almost surely has probability one. -/
theorem measure_setOf_eq_one_of_ae {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Ω → Prop}
    (h : ∀ᵐ ω ∂μ, P ω) : μ {ω | P ω} = 1 :=
  (measure_congr (eventuallyEq_univ.2 h)).trans measure_univ

/-- Hypothesis (H1): for every `ε > 0` there is a deterministic `L < ∞` such that, for every
`t ≥ 0`, `𝔼(Δ_{t+1}² 𝟙{|Δ_{t+1}| > L} | ℱ_t) ≤ ε` almost surely. -/
def HypothesisH1 (μ : Measure Ω) (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ t : ℕ, ∀ᵐ ω ∂μ,
    (μ⁻[{ω | L < |increment X t ω|}.indicator
      (fun ω ↦ ENNReal.ofReal (increment X t ω ^ 2)) | ℱ t]) ω ≤ ENNReal.ofReal ε

/-- Hypothesis (H2): there is `B > 0` such that, for every `t ≥ 0`,
`𝔼(Δ_{t+1}² | ℱ_t) ≥ B` almost surely on `{X_t ≥ a}`. -/
def HypothesisH2 (μ : Measure Ω) (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (a : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, ∀ᵐ ω ∂μ, a ≤ X t ω →
    ENNReal.ofReal B ≤ (μ⁻[fun ω ↦ ENNReal.ofReal (increment X t ω ^ 2) | ℱ t]) ω

/-- `inf {t > s : X_t ≤ a}`, with the convention `inf ∅ = ∞`. -/
noncomputable def nextEntrance (X : ℕ → Ω → ℝ) (a : ℝ) (s : ℕ∞) (ω : Ω) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : s < t ∧ X t ω ≤ a), (t : ℕ∞)

/-- `inf {t ≥ s : X_t > a}`, with the convention `inf ∅ = ∞`. -/
noncomputable def nextExit (X : ℕ → Ω → ℝ) (a : ℝ) (s : ℕ∞) (ω : Ω) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : s ≤ t ∧ a < X t ω), (t : ℕ∞)

/-- The exit times `ζ_j` of `[0, a]`: `ζ_0 = 0` and `ζ_{j+1} = inf {t ≥ σ_{j+1} : X_t > a}`, where
`σ_{j+1} = inf {t > ζ_j : X_t ≤ a}`. -/
noncomputable def exitTime (X : ℕ → Ω → ℝ) (a : ℝ) : ℕ → Ω → ℕ∞
  | 0, _ => 0
  | j + 1, ω => nextExit X a (nextEntrance X a (exitTime X a j ω) ω) ω

/-- The entrance times `σ_j` of `[0, a]`: `σ_0 = 0` and `σ_{j+1} = inf {t > ζ_j : X_t ≤ a}`. -/
noncomputable def entranceTime (X : ℕ → Ω → ℝ) (a : ℝ) : ℕ → Ω → ℕ∞
  | 0, _ => 0
  | j + 1, ω => nextEntrance X a (exitTime X a j ω) ω

/-- The `j`-th sojourn duration `R_j = ζ_j - σ_j` of the process in `[0, a]`. It is only used on the
event `{σ_j < ∞}`. -/
noncomputable def sojournTime (X : ℕ → Ω → ℝ) (a : ℝ) (j : ℕ) (ω : Ω) : ℕ∞ :=
  exitTime X a j ω - entranceTime X a j ω

/-- `ζ_{j+1} = inf {t ≥ σ_{j+1} : X_t > a}`. -/
theorem exitTime_succ (X : ℕ → Ω → ℝ) (a : ℝ) (j : ℕ) (ω : Ω) :
    exitTime X a (j + 1) ω = nextExit X a (entranceTime X a (j + 1) ω) ω :=
  rfl

/-- `σ_{j+1} = inf {t > ζ_j : X_t ≤ a}`. -/
theorem entranceTime_succ (X : ℕ → Ω → ℝ) (a : ℝ) (j : ℕ) (ω : Ω) :
    entranceTime X a (j + 1) ω = nextEntrance X a (exitTime X a j ω) ω :=
  rfl

theorem iInf_natCast_le_iff {P : ℕ → Prop} {n : ℕ} :
    (⨅ (t : ℕ) (_ : P t), (t : ℕ∞)) ≤ n ↔ ∃ t ≤ n, P t := by
  refine ⟨fun h ↦ ?_, fun ⟨t, htn, ht⟩ ↦ (iInf₂_le t ht).trans (by exact_mod_cast htn)⟩
  by_contra! hP
  have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ ⨅ (t : ℕ) (_ : P t), (t : ℕ∞) := by
    refine le_iInf₂ fun t ht ↦ ?_
    by_contra! hlt
    have : t < n + 1 := by exact_mod_cast hlt
    exact hP t (by omega) ht
  have h2 : ((n + 1 : ℕ) : ℕ∞) ≤ n := h1.trans h
  have h3 : n + 1 ≤ n := by exact_mod_cast h2
  omega

theorem nextEntrance_le_iff {X : ℕ → Ω → ℝ} {a : ℝ} {s : ℕ∞} {ω : Ω} {n : ℕ} :
    nextEntrance X a s ω ≤ n ↔ ∃ t ≤ n, s < t ∧ X t ω ≤ a :=
  iInf_natCast_le_iff

theorem nextExit_le_iff {X : ℕ → Ω → ℝ} {a : ℝ} {s : ℕ∞} {ω : Ω} {n : ℕ} :
    nextExit X a s ω ≤ n ↔ ∃ t ≤ n, s ≤ t ∧ a < X t ω :=
  iInf_natCast_le_iff

variable {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}

theorem isStoppingTime_nextEntrance (hX : Adapted ℱ X) (a : ℝ) {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ) : IsStoppingTime ℱ (fun ω ↦ nextEntrance X a (τ ω) ω) := by
  intro n
  have h : {ω | nextEntrance X a (τ ω) ω ≤ n} =
      ⋃ t ∈ Set.Iic n, {ω | τ ω < t} ∩ {ω | X t ω ≤ a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, nextEntrance_le_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_Iic, exists_prop]
  change MeasurableSet[ℱ n] {ω | nextEntrance X a (τ ω) ω ≤ n}
  rw [h]
  refine MeasurableSet.biUnion (Set.to_countable _) fun t ht ↦ ?_
  exact ℱ.mono ht _ ((hτ.measurableSet_lt t).inter (hX t measurableSet_Iic))

theorem isStoppingTime_nextExit (hX : Adapted ℱ X) (a : ℝ) {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ) : IsStoppingTime ℱ (fun ω ↦ nextExit X a (τ ω) ω) := by
  intro n
  have h : {ω | nextExit X a (τ ω) ω ≤ n} = ⋃ t ∈ Set.Iic n, {ω | τ ω ≤ t} ∩ {ω | a < X t ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, nextExit_le_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_Iic, exists_prop]
  change MeasurableSet[ℱ n] {ω | nextExit X a (τ ω) ω ≤ n}
  rw [h]
  refine MeasurableSet.biUnion (Set.to_countable _) fun t ht ↦ ?_
  exact ℱ.mono ht _ ((hτ.measurableSet_le t).inter (hX t measurableSet_Ioi))

/-- The exit times `ζ_j` are stopping times. -/
theorem isStoppingTime_exitTime (hX : Adapted ℱ X) (a : ℝ) :
    ∀ j, IsStoppingTime ℱ (exitTime X a j)
  | 0 => isStoppingTime_const ℱ 0
  | j + 1 => isStoppingTime_nextExit hX a
      (isStoppingTime_nextEntrance hX a (isStoppingTime_exitTime hX a j))

/-- The entrance times `σ_j` are stopping times. -/
theorem isStoppingTime_entranceTime (hX : Adapted ℱ X) (a : ℝ) :
    ∀ j, IsStoppingTime ℱ (entranceTime X a j)
  | 0 => isStoppingTime_const ℱ 0
  | j + 1 => isStoppingTime_nextEntrance hX a (isStoppingTime_exitTime hX a j)

/-- Hypothesis (H3): there is a deterministic `C < ∞` such that, for every `j ≥ 1`,
`𝔼(R_j | ℱ_{σ_j}) ≤ C` almost surely on `{σ_j < ∞}`. -/
def HypothesisH3 (μ : Measure Ω) (hX : Adapted ℱ X) (a : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ j : ℕ, 1 ≤ j → ∀ᵐ ω ∂μ, entranceTime X a j ω < ⊤ →
    (μ⁻[fun ω ↦ (sojournTime X a j ω : ℝ≥0∞) |
      (isStoppingTime_entranceTime hX a j).measurableSpace]) ω ≤ C

end SpatioTemporalDrift
