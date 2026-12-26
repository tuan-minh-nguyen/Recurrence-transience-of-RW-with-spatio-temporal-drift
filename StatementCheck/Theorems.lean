module

public import StatementCheck.Hypotheses

/-! # Theorems 1.1 and 1.2 in terms of Mathlib

The two main theorems are stated here without any definition of this project, so that they can be
compared with the paper line by line. Each proof is an application of the theorem in the library,
`SpatioTemporalDrift.recurrence` or `SpatioTemporalDrift.transience`.

Notation. `ℙ[Z | 𝒢]` is the conditional expectation of an integrable random variable `Z`, and
`ℙ⁻[Z | 𝒢]` the conditional expectation of a random variable `Z` with values in `[0, ∞]`. The
increment `Δ_{t+1}` is `X (t + 1) ω - X t ω`. Times that may be infinite have values in
`ℕ∞ = ℕ ∪ {∞}`, and `⨅ (t : ℕ) (_ : p t), (t : ℕ∞)` is `inf {t ∈ ℕ : p t}` with `inf ∅ = ∞`. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace StatementCheck

/-- **Theorem 1.1** of the paper. -/
theorem theorem_1_1
    -- the probability space, the filtration and the process with values in `[0, ∞)`
    {Ω : Type*} {𝒜 : MeasurableSpace Ω} (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (ℱ : Filtration ℕ 𝒜) (X : ℕ → Ω → ℝ)
    (adapted : ∀ t, Measurable[ℱ t] (X t)) (nonneg : ∀ t ω, 0 ≤ X t ω)
    (initial : ∃ x₀ : ℝ, ∀ ω, X 0 ω = x₀)
    (a : ℝ) (a_pos : 0 < a)
    -- the parameters
    (α β ρ : ℝ) (hα : -1 < α ∧ α < 1) (hβ : (1 + α) / 2 ≤ β) (hρ : 0 < ρ)
    -- (H1)
    (H1 : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ t : ℕ, ∀ᵐ ω ∂ℙ,
      (ℙ⁻[{ω | L < |X (t + 1) ω - X t ω|}.indicator
        (fun ω ↦ ENNReal.ofReal ((X (t + 1) ω - X t ω) ^ 2)) | ℱ t]) ω ≤ ENNReal.ofReal ε)
    -- (H2)
    (H2 : ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, ∀ᵐ ω ∂ℙ, a ≤ X t ω →
      ENNReal.ofReal B ≤ (ℙ⁻[fun ω ↦ ENNReal.ofReal ((X (t + 1) ω - X t ω) ^ 2) | ℱ t]) ω)
    -- (1)
    (drift : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂ℙ, a ≤ X t ω →
      (ℙ[fun ω ↦ X (t + 1) ω - X t ω | ℱ t]) ω ≤ ρ * (X t ω ^ α / (t : ℝ) ^ β)) :
    -- `ℙ(X_t < a infinitely often) = 1`
    ℙ {ω | {t : ℕ | X t ω < a}.Infinite} = 1 := by
  obtain ⟨x₀, hx₀⟩ := initial
  obtain ⟨t₀, ht₀, hdrift⟩ := drift
  have h : ℙ {ω | ∃ᶠ t in atTop, X t ω < a} = 1 :=
    SpatioTemporalDrift.recurrence adapted nonneg hx₀ a_pos hα hβ hρ H1 H2 ht₀ hdrift
  simpa only [Nat.frequently_atTop_iff_infinite] using h

/-- **Theorem 1.2** of the paper. -/
theorem theorem_1_2
    -- the probability space, the filtration and the process with values in `[0, ∞)`
    {Ω : Type*} {𝒜 : MeasurableSpace Ω} (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (ℱ : Filtration ℕ 𝒜) (X : ℕ → Ω → ℝ)
    (adapted : ∀ t, Measurable[ℱ t] (X t)) (nonneg : ∀ t ω, 0 ≤ X t ω)
    (initial : ∃ x₀ : ℝ, ∀ ω, X 0 ω = x₀)
    (a : ℝ) (a_pos : 0 < a)
    -- the parameters
    (α β : ℝ) (hα : -1 < α ∧ α < 1) (hβ : 0 ≤ β ∧ β < (α + 1) / 2)
    -- (H1)
    (H1 : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ t : ℕ, ∀ᵐ ω ∂ℙ,
      (ℙ⁻[{ω | L < |X (t + 1) ω - X t ω|}.indicator
        (fun ω ↦ ENNReal.ofReal ((X (t + 1) ω - X t ω) ^ 2)) | ℱ t]) ω ≤ ENNReal.ofReal ε)
    -- (H2)
    (H2 : ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, ∀ᵐ ω ∂ℙ, a ≤ X t ω →
      ENNReal.ofReal B ≤ (ℙ⁻[fun ω ↦ ENNReal.ofReal ((X (t + 1) ω - X t ω) ^ 2) | ℱ t]) ω)
    -- the successive entrance and exit times of `[0, a]`
    (σ ζ : ℕ → Ω → ℕ∞) (σ_zero : ∀ ω, σ 0 ω = 0) (ζ_zero : ∀ ω, ζ 0 ω = 0)
    (σ_succ : ∀ j ω, σ (j + 1) ω = ⨅ (t : ℕ) (_ : ζ j ω < t ∧ X t ω ≤ a), (t : ℕ∞))
    (ζ_succ : ∀ j ω, ζ (j + 1) ω = ⨅ (t : ℕ) (_ : σ (j + 1) ω ≤ t ∧ a < X t ω), (t : ℕ∞))
    -- the σ-algebras `ℱ_{σ_j}`
    (ℱσ : ℕ → MeasurableSpace Ω)
    (ℱσ_def : ∀ j A, MeasurableSet[ℱσ j] A ↔
      MeasurableSet[𝒜] A ∧ ∀ n : ℕ, MeasurableSet[ℱ n] (A ∩ {ω | σ j ω ≤ n}))
    -- (H3)
    (H3 : ∃ C : ℝ≥0, ∀ j : ℕ, 1 ≤ j → ∀ᵐ ω ∂ℙ, σ j ω < ⊤ →
      (ℙ⁻[fun ω ↦ ((ζ j ω - σ j ω : ℕ∞) : ℝ≥0∞) | ℱσ j]) ω ≤ C)
    -- (2)
    (drift : ∃ ρ : ℝ, 0 < ρ ∧ ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂ℙ, a ≤ X t ω →
      ρ * (X t ω ^ α / (t : ℝ) ^ β) ≤ (ℙ[fun ω ↦ X (t + 1) ω - X t ω | ℱ t]) ω) :
    -- `ℙ(X_t → ∞) = 1`
    ℙ {ω | Tendsto (fun t ↦ X t ω) atTop atTop} = 1 := by
  obtain ⟨x₀, hx₀⟩ := initial
  obtain ⟨ρ, hρ, t₀, ht₀, hdrift⟩ := drift
  -- `σ` and `ζ` are the times defined in the library
  have hσζ : ∀ j, σ j = SpatioTemporalDrift.entranceTime X a j ∧
      ζ j = SpatioTemporalDrift.exitTime X a j := by
    intro j
    induction j with
    | zero => exact ⟨funext σ_zero, funext ζ_zero⟩
    | succ j ih =>
      have h1 : σ (j + 1) = SpatioTemporalDrift.entranceTime X a (j + 1) := by
        funext ω
        rw [σ_succ, ih.2]
        rfl
      refine ⟨h1, ?_⟩
      funext ω
      rw [ζ_succ, h1]
      rfl
  obtain ⟨C, hC⟩ := H3
  refine SpatioTemporalDrift.transience adapted nonneg hx₀ a_pos hα hβ hρ H1 H2 ⟨C, fun j hj ↦ ?_⟩
    ht₀ hdrift
  have hst := SpatioTemporalDrift.isStoppingTime_entranceTime adapted a j
  have h1 := condLExp_stoppedSigmaAlgebra (μ := ℙ) hst (𝒢 := ℱσ j)
    (by simpa only [(hσζ j).1] using ℱσ_def j)
    (fun ω ↦ (SpatioTemporalDrift.sojournTime X a j ω : ℝ≥0∞))
  have h2 := hC j hj
  simp only [(hσζ j).1, (hσζ j).2] at h2
  filter_upwards [h1, h2] with ω hω1 hω2 hω
  rw [← hω1 hω]
  exact hω2 hω

end StatementCheck
