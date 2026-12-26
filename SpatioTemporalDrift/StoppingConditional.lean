module

public import Mathlib.Probability.Notation
public import SpatioTemporalDrift.ConditionalBounds
public import SpatioTemporalDrift.StoppingTimes
import Mathlib.Probability.Martingale.Convergence

/-! # Conditioning on `ℱ_s`

* `condLExp_stoppingTime_eq`: on `{s = n}` the `[0, ∞]`-valued conditional expectation given `ℱ_s`
  is the one given `ℱ_n`;
* `lintegral_mul_condLExp`: `𝔼(g f) = 𝔼(g 𝔼(f | m))` for `m`-measurable `g`, with values in
  `[0, ∞]`;
* `ae_mem_of_unbounded_condExp`: Lévy's upward theorem along random times. If `ℙ(D | ℱ_u) ≥ ν > 0`
  at arbitrarily late times `u` of a sequence of stopping times, then `D` occurs. -/

public section

open Filter MeasureTheory
open scoped ENNReal ProbabilityTheory Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- Two `σ`-algebras with the same trace on `S` have the same conditional expectations on `S`. -/
theorem condLExp_ae_eq_of_trace [IsFiniteMeasure μ] {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ m0)
    (hm₂ : m₂ ≤ m0) {S : Set Ω} (hS₁ : MeasurableSet[m₁] S) (hS₂ : MeasurableSet[m₂] S)
    (h : ∀ B, MeasurableSet[m₁] (B ∩ S) ↔ MeasurableSet[m₂] (B ∩ S)) (f : Ω → ℝ≥0∞) :
    ∀ᵐ ω ∂μ, ω ∈ S → (μ⁻[f | m₁]) ω = (μ⁻[f | m₂]) ω := by
  have hSm := hm₂ S hS₂
  have hY : Measurable[m₂] (S.indicator (μ⁻[f | m₁])) := by
    intro B hB
    rw [Set.indicator_preimage]
    refine MeasurableSet.union ?_ ?_
    · exact (h _).1 ((measurable_condLExp m₁ μ f hB).inter hS₁)
    · exact ((measurable_const : Measurable[m₂] fun _ : Ω ↦ (0 : ℝ≥0∞)) hB).diff hS₂
  have h1 : S.indicator (μ⁻[f | m₁]) =ᵐ[μ] μ⁻[S.indicator f | m₂] := by
    refine ae_eq_condLExp hm₂ μ _ hY fun B hB ↦ ?_
    rw [setLIntegral_indicator hSm, setLIntegral_indicator hSm, Set.inter_comm]
    exact setLIntegral_condLExp hm₁ μ f ((h B).2 (hB.inter hS₂))
  have h2 := condLExp_congr_on (μ := μ) hm₂ hS₂ (f := S.indicator f) (g := f)
    fun ω hω ↦ Set.indicator_of_mem hω f
  filter_upwards [h1, h2] with ω hω1 hω2 hω
  rw [← hω2 hω, ← hω1, Set.indicator_of_mem hω]

/-- On `{s = n}` the `[0, ∞]`-valued conditional expectation given `ℱ_s` is the one given `ℱ_n`. -/
theorem condLExp_stoppingTime_eq [IsFiniteMeasure μ] {s : Ω → ℕ∞} (hs : IsStoppingTime ℱ s)
    (f : Ω → ℝ≥0∞) : ∀ᵐ ω ∂μ, ∀ n : ℕ, s ω = (n : ℕ∞) →
      (μ⁻[f | hs.measurableSpace]) ω = (μ⁻[f | ℱ n]) ω :=
  ae_all_iff.2 fun n ↦ condLExp_ae_eq_of_trace hs.measurableSpace_le (ℱ.le n)
    (hs.measurableSet_eq' n) (measurableSet_eq_natCast hs n)
    (fun B ↦ hs.measurableSet_inter_eq_iff B n) f

/-- `𝔼(g f) = 𝔼(g 𝔼(f | m))` for an `m`-measurable `g` with values in `[0, ∞]`. -/
theorem lintegral_mul_condLExp [IsFiniteMeasure μ] (hm : m ≤ m0) {g f : Ω → ℝ≥0∞}
    (hg : Measurable[m] g) (hf : Measurable f) :
    ∫⁻ ω, g ω * (μ⁻[f | m]) ω ∂μ = ∫⁻ ω, g ω * f ω ∂μ := by
  have he : Measurable (μ⁻[f | m]) := (measurable_condLExp m μ f).mono hm le_rfl
  refine Measurable.ennreal_induction (motive := fun g ↦ Measurable[m] g →
    ∫⁻ ω, g ω * (μ⁻[f | m]) ω ∂μ = ∫⁻ ω, g ω * f ω ∂μ) ?_ ?_ ?_ hg hg
  · intro c S hS _
    have h1 : ∀ F : Ω → ℝ≥0∞, (fun ω ↦ S.indicator (fun _ ↦ c) ω * F ω) =
        S.indicator fun ω ↦ c * F ω := by
      intro F
      ext ω
      by_cases hω : ω ∈ S <;> simp [hω]
    have hSm := hm S hS
    rw [h1, h1, lintegral_indicator hSm, lintegral_indicator hSm, lintegral_const_mul _ he,
      lintegral_const_mul _ hf, setLIntegral_condLExp hm μ f hS]
  · intro g₁ g₂ _ hg₁ _ h₁ h₂ _
    have hg₂ : Measurable[m] g₂ := by assumption
    simp only [Pi.add_apply, add_mul]
    have h3 : ∀ F : Ω → ℝ≥0∞, Measurable F → ∫⁻ ω, g₁ ω * F ω + g₂ ω * F ω ∂μ =
        ∫⁻ ω, g₁ ω * F ω ∂μ + ∫⁻ ω, g₂ ω * F ω ∂μ := fun F hF ↦
      lintegral_add_left (f := fun ω ↦ g₁ ω * F ω) ((hg₁.mono hm le_rfl).mul hF) _
    rw [h3 _ he, h3 _ hf, h₁ hg₁, h₂ hg₂]
  · intro g' hg' hmono h _
    have h1 : ∀ F : Ω → ℝ≥0∞, Measurable F →
        ∫⁻ ω, (⨆ n, g' n ω) * F ω ∂μ = ⨆ n, ∫⁻ ω, g' n ω * F ω ∂μ := by
      intro F hF
      simp only [ENNReal.iSup_mul]
      exact lintegral_iSup (fun n ↦ ((hg' n).mono hm le_rfl).mul hF)
        fun i j hij ω ↦ mul_le_mul_left (hmono hij ω) _
    rw [h1 _ he, h1 _ hf]
    exact iSup_congr fun n ↦ h n (hg' n)

/-- Lévy's upward theorem along random times. -/
theorem ae_mem_of_unbounded_condExp [IsFiniteMeasure μ] {D : Set Ω}
    (hD : MeasurableSet[⨆ n, ℱ n] D) {u : ℕ → Ω → ℕ∞} (hu : ∀ k, IsStoppingTime ℱ (u k)) {ν : ℝ}
    (hν : 0 < ν) :
    ∀ᵐ ω ∂μ, (∀ M : ℕ, ∃ k n : ℕ, M ≤ n ∧ u k ω = n ∧
      ν ≤ (μ⟦D | (hu k).measurableSpace⟧) ω) → ω ∈ D := by
  have hD0 : MeasurableSet D := (iSup_le fun n ↦ ℱ.le n : (⨆ n, ℱ n) ≤ m0) D hD
  have hlim := Integrable.tendsto_ae_condExp (ℱ := ℱ) (μ := μ)
    (g := D.indicator fun _ ↦ (1 : ℝ)) ((integrable_const _).indicator hD0)
    (stronglyMeasurable_const.indicator hD)
  have h1 : ∀ᵐ ω ∂μ, ∀ k n : ℕ, u k ω = n →
      (μ⟦D | (hu k).measurableSpace⟧) ω = (μ⟦D | ℱ n⟧) ω :=
    ae_all_iff.2 fun k ↦ condExp_stoppingTime_eq (hu k) _
  filter_upwards [hlim, h1] with ω hω1 hω2 hω
  have h2 : ∃ᶠ n in atTop, ν ≤ (μ⟦D | ℱ n⟧) ω := by
    rw [frequently_atTop]
    intro M
    obtain ⟨k, n, hMn, hn, h3⟩ := hω M
    exact ⟨n, hMn, by rwa [← hω2 k n hn]⟩
  have h3 : ν ≤ D.indicator (fun _ ↦ (1 : ℝ)) ω := ge_of_tendsto_of_frequently hω1 h2
  by_contra hne
  rw [Set.indicator_of_notMem hne] at h3
  linarith

end SpatioTemporalDrift
