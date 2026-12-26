module

public import SpatioTemporalDrift

/-! # Lemmas 2.1, 2.2, 3.1 and 3.2 in terms of Mathlib

The four lemmas of the paper are stated here without any definition of this project. Each proof is
an application of the corresponding theorem in the library: `exists_diffusiveTime_lt_top`,
`exists_interval_exit`, `exists_one_trial` and `exists_escape`.

The notation is explained in `StatementCheck/Theorems.lean`. For a stopping time `s` with values in
`ℕ∞`, `hs.measurableSpace` is `ℱ_s`, and a statement about `X_s` on `{s < ∞}` is written as a
statement about `X n` for every `n : ℕ` with `s ω = n`. For an event `E`, the conditional
probability `ℙ(E | 𝒢)` is `ℙ[E.indicator (fun _ ↦ 1) | 𝒢]`. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace StatementCheck

/-- **Lemma 2.1** of the paper. As stated there, `σ_s = inf {t ≥ s : Y_t ≤ r}` with
`Y_t = X_t² / t` is almost surely finite. -/
theorem lemma_2_1
    {Ω : Type*} {𝒜 : MeasurableSpace Ω} (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (ℱ : Filtration ℕ 𝒜) (X : ℕ → Ω → ℝ)
    (adapted : ∀ t, Measurable[ℱ t] (X t)) (nonneg : ∀ t ω, 0 ≤ X t ω)
    (initial : ∃ x₀ : ℝ, ∀ ω, X 0 ω = x₀)
    (a : ℝ) (a_pos : 0 < a) (α β ρ : ℝ) (hα : α < 1) (hβ : (1 + α) / 2 ≤ β) (hρ : 0 < ρ)
    -- (H1)
    (H1 : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ t : ℕ, ∀ᵐ ω ∂ℙ,
      (ℙ⁻[{ω | L < |X (t + 1) ω - X t ω|}.indicator
        (fun ω ↦ ENNReal.ofReal ((X (t + 1) ω - X t ω) ^ 2)) | ℱ t]) ω ≤ ENNReal.ofReal ε)
    -- (1)
    (t₀ : ℕ) (ht₀ : 1 ≤ t₀) (drift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂ℙ, a ≤ X t ω →
      (ℙ[fun ω ↦ X (t + 1) ω - X t ω | ℱ t]) ω ≤ ρ * (X t ω ^ α / (t : ℝ) ^ β)) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ s : Ω → ℕ∞, IsStoppingTime ℱ s → (∀ᵐ ω ∂ℙ, s ω < ⊤) →
      (∀ᵐ ω ∂ℙ, (t₀ : ℕ∞) ≤ s ω) →
        ∀ᵐ ω ∂ℙ, (⨅ (t : ℕ) (_ : s ω ≤ t ∧ X t ω ^ 2 / t ≤ r), (t : ℕ∞)) < ⊤ := by
  obtain ⟨x₀, hx₀⟩ := initial
  exact SpatioTemporalDrift.exists_diffusiveTime_lt_top adapted nonneg hx₀ a_pos hα hβ hρ H1 ht₀
    drift

/-- **Lemma 2.2** of the paper. -/
theorem lemma_2_2
    {Ω : Type*} {𝒜 : MeasurableSpace Ω} (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (ℱ : Filtration ℕ 𝒜) (X : ℕ → Ω → ℝ)
    (adapted : ∀ t, Measurable[ℱ t] (X t)) (nonneg : ∀ t ω, 0 ≤ X t ω)
    (a : ℝ) (a_pos : 0 < a)
    (θ c γ : ℝ) (hθ : -1 < θ ∧ θ ≤ 0) (hc : 0 < c) (hγ : 0 < γ ∧ γ < 1)
    -- (H1)
    (H1 : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ t : ℕ, ∀ᵐ ω ∂ℙ,
      (ℙ⁻[{ω | L < |X (t + 1) ω - X t ω|}.indicator
        (fun ω ↦ ENNReal.ofReal ((X (t + 1) ω - X t ω) ^ 2)) | ℱ t]) ω ≤ ENNReal.ofReal ε)
    -- (H2)
    (H2 : ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, ∀ᵐ ω ∂ℙ, a ≤ X t ω →
      ENNReal.ofReal B ≤ (ℙ⁻[fun ω ↦ ENNReal.ofReal ((X (t + 1) ω - X t ω) ^ 2) | ℱ t]) ω) :
    ∃ N₀ ν : ℝ, 0 < ν ∧ ∀ (s : Ω → ℕ∞) (hs : IsStoppingTime ℱ s) (N : Ω → ℝ) (τ : Ω → ℕ∞),
      (∀ᵐ ω ∂ℙ, s ω < ⊤) → Measurable[hs.measurableSpace] N →
      -- `N ≥ N₀` and `X_s ∈ [a, γ N]`
      (∀ᵐ ω ∂ℙ, N₀ ≤ N ω ∧ ∀ n : ℕ, s ω = n → a ≤ X n ω ∧ X n ω ≤ γ * N ω) →
      -- `τ = inf {u > s : X_u < a or X_u > N}`
      (∀ ω, τ ω = ⨅ (u : ℕ) (_ : s ω < u ∧ (X u ω < a ∨ N ω < X u ω)), (u : ℕ∞)) →
      -- (7)
      (∀ t : ℕ, ∀ᵐ ω ∂ℙ, s ω ≤ t → (t : ℕ∞) < τ ω →
        (ℙ[fun ω ↦ X (t + 1) ω - X t ω | ℱ t]) ω ≤ c * X t ω ^ θ * N ω ^ (-(1 + θ))) →
      (∀ᵐ ω ∂ℙ, τ ω < ⊤) ∧
      ∀ᵐ ω ∂ℙ, ν ≤ (ℙ[{ω | ∃ n : ℕ, τ ω = n ∧ X n ω < a}.indicator (fun _ ↦ (1 : ℝ)) |
        hs.measurableSpace]) ω := by
  obtain ⟨N₀, ν, hν, h⟩ := SpatioTemporalDrift.exists_interval_exit adapted nonneg a_pos H1 H2
    hθ hc hγ
  refine ⟨N₀, ν, hν, fun s hs N τ hfin hN hNs hτ hdrift ↦ ?_⟩
  obtain rfl : τ = SpatioTemporalDrift.intervalExit X a N s := funext hτ
  have h1 := h s hs N hfin hN (by
    filter_upwards [hNs, hfin] with ω hω1 hω2
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hω2.ne
    rw [SpatioTemporalDrift.valueAt_of_eq X hn.symm]
    exact ⟨hω1.1, hω1.2 n hn.symm⟩) hdrift
  refine ⟨h1.1, ?_⟩
  have h2 : {ω | SpatioTemporalDrift.intervalExit X a N s ω < ⊤ ∧
      SpatioTemporalDrift.valueAt X (SpatioTemporalDrift.intervalExit X a N s) ω < a} =
      {ω | ∃ n : ℕ, SpatioTemporalDrift.intervalExit X a N s ω = n ∧ X n ω < a} := by
    ext ω
    constructor
    · rintro ⟨h3, h4⟩
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h3.ne
      rw [SpatioTemporalDrift.valueAt_of_eq X hn.symm] at h4
      exact ⟨n, hn.symm, h4⟩
    · rintro ⟨n, hn, h4⟩
      refine ⟨by rw [hn]; exact ENat.natCast_lt_top n, ?_⟩
      rwa [SpatioTemporalDrift.valueAt_of_eq X hn]
  rw [← h2]
  exact h1.2

/-- **Lemma 3.1** of the paper. -/
theorem lemma_3_1
    {Ω : Type*} {𝒜 : MeasurableSpace Ω} (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (ℱ : Filtration ℕ 𝒜) (X : ℕ → Ω → ℝ)
    (adapted : ∀ t, Measurable[ℱ t] (X t)) (nonneg : ∀ t ω, 0 ≤ X t ω)
    (a : ℝ) (a_pos : 0 < a) (α β ρ : ℝ) (hρ : 0 < ρ)
    -- (H1)
    (H1 : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ t : ℕ, ∀ᵐ ω ∂ℙ,
      (ℙ⁻[{ω | L < |X (t + 1) ω - X t ω|}.indicator
        (fun ω ↦ ENNReal.ofReal ((X (t + 1) ω - X t ω) ^ 2)) | ℱ t]) ω ≤ ENNReal.ofReal ε)
    -- (H2)
    (H2 : ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, ∀ᵐ ω ∂ℙ, a ≤ X t ω →
      ENNReal.ofReal B ≤ (ℙ⁻[fun ω ↦ ENNReal.ofReal ((X (t + 1) ω - X t ω) ^ 2) | ℱ t]) ω)
    -- (2)
    (t₀ : ℕ) (drift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂ℙ, a ≤ X t ω →
      ρ * (X t ω ^ α / (t : ℝ) ^ β) ≤ (ℙ[fun ω ↦ X (t + 1) ω - X t ω | ℱ t]) ω) :
    ∃ N₀ c C : ℝ, 0 < c ∧ ∀ (s : Ω → ℕ∞) (hs : IsStoppingTime ℱ s) (N : Ω → ℝ),
      (∀ᵐ ω ∂ℙ, s ω < ⊤) → (∀ᵐ ω ∂ℙ, (t₀ : ℕ∞) ≤ s ω) →
      (∀ᵐ ω ∂ℙ, ∀ n : ℕ, s ω = n → a < X n ω) →
      Measurable[hs.measurableSpace] N → (∀ᵐ ω ∂ℙ, N₀ ≤ N ω) →
      ∃ (τ : Ω → ℕ∞) (hτ : IsStoppingTime ℱ τ) (G : Set Ω),
        (∀ᵐ ω ∂ℙ, τ ω < ⊤) ∧ (∀ ω, s ω ≤ τ ω) ∧ MeasurableSet[hτ.measurableSpace] G ∧
        -- (23)
        (∀ᵐ ω ∂ℙ, ∀ t : ℕ, s ω ≤ t → (t : ℕ∞) < τ ω → a < X t ω) ∧
        -- (24)
        (∀ᵐ ω ∂ℙ, ∀ n : ℕ, τ ω = n → (ω ∈ G → N ω < X n ω) ∧ (ω ∉ G → X n ω ≤ a)) ∧
        -- (25)
        (∀ᵐ ω ∂ℙ, c / N ω ≤ (ℙ[G.indicator (fun _ ↦ (1 : ℝ)) | hs.measurableSpace]) ω) ∧
        -- (26)
        ∀ᵐ ω ∂ℙ, (ℙ⁻[fun ω ↦ ((τ ω - s ω : ℕ∞) : ℝ≥0∞) | hs.measurableSpace]) ω ≤
          ENNReal.ofReal (C * (1 + N ω ^ 2 *
            (ℙ[G.indicator (fun _ ↦ (1 : ℝ)) | hs.measurableSpace]) ω)) := by
  obtain ⟨N₀, c, C, hc, -, h⟩ := SpatioTemporalDrift.exists_one_trial adapted nonneg a_pos H1 H2
    hρ drift
  refine ⟨N₀, c, C, hc, fun s hs N hfin hst₀ hXs hN hNN₀ ↦ ?_⟩
  obtain ⟨τ, hτ, G, h1, h2, h3, h4, h5, h6, h7⟩ := h s hs N hfin hst₀ (by
    filter_upwards [hXs, hfin] with ω hω1 hω2
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hω2.ne
    rw [SpatioTemporalDrift.valueAt_of_eq X hn.symm]
    exact hω1 n hn.symm) hN hNN₀
  refine ⟨τ, hτ, G, h1, h2, h3, h4, ?_, h6, h7⟩
  filter_upwards [h5] with ω hω n hn
  rwa [SpatioTemporalDrift.valueAt_of_eq X hn] at hω

/-- **Lemma 3.2** of the paper. -/
theorem lemma_3_2
    {Ω : Type*} {𝒜 : MeasurableSpace Ω} (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (ℱ : Filtration ℕ 𝒜) (X : ℕ → Ω → ℝ)
    (adapted : ∀ t, Measurable[ℱ t] (X t)) (nonneg : ∀ t ω, 0 ≤ X t ω)
    (a : ℝ) (a_pos : 0 < a) (α β ρ : ℝ) (hα : -1 < α ∧ α < 1) (hβ : 0 ≤ β ∧ β < (α + 1) / 2)
    (hρ : 0 < ρ)
    -- (H1)
    (H1 : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ t : ℕ, ∀ᵐ ω ∂ℙ,
      (ℙ⁻[{ω | L < |X (t + 1) ω - X t ω|}.indicator
        (fun ω ↦ ENNReal.ofReal ((X (t + 1) ω - X t ω) ^ 2)) | ℱ t]) ω ≤ ENNReal.ofReal ε)
    -- (2)
    (t₀ : ℕ) (ht₀ : 1 ≤ t₀) (drift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂ℙ, a ≤ X t ω →
      ρ * (X t ω ^ α / (t : ℝ) ^ β) ≤ (ℙ[fun ω ↦ X (t + 1) ω - X t ω | ℱ t]) ω) :
    ∃ R : ℝ, ∀ (s : Ω → ℕ∞) (hs : IsStoppingTime ℱ s), (∀ᵐ ω ∂ℙ, s ω < ⊤) →
      (∀ᵐ ω ∂ℙ, (t₀ : ℕ∞) ≤ s ω) →
        ∀ᵐ ω ∂ℙ, (∀ n : ℕ, s ω = n → R * (1 + (n : ℝ)) ^ (β / (1 + α)) ≤ X n ω) →
          1 / 2 ≤ (ℙ[{ω | Tendsto (fun t ↦ X t ω) atTop atTop}.indicator (fun _ ↦ (1 : ℝ)) |
            hs.measurableSpace]) ω := by
  obtain ⟨R, -, h⟩ := SpatioTemporalDrift.exists_escape adapted nonneg a_pos H1 hα hβ hρ ht₀ drift
  refine ⟨R, fun s hs hfin hst₀ ↦ ?_⟩
  filter_upwards [h s hs hst₀, hfin] with ω hω1 hω2 hω3
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hω2.ne
  exact hω1 ⟨n, hn.symm, hω3 n hn.symm⟩

end StatementCheck
