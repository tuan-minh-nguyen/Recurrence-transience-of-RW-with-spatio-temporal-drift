module

public import SpatioTemporalDrift.ConditionalStep
public import SpatioTemporalDrift.Exit
public import SpatioTemporalDrift.Moments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SpatioTemporalDrift.Transience.EscapeFunction

/-! # Escape to infinity from a high level

This file contains the content of Lemma 3.2 of the manuscript for a deterministic starting time `n`:
if `X_n ≥ R τ₀ ^ (β / (1 + α))` and, `k` steps later, the conditional drift is at least
`ρ X ^ α / (τ₀ + k) ^ β` on `{X ≥ a}`, then the process tends to infinity with conditional
probability at least `1 / 2`. The constant `R` depends neither on `n` nor on `τ₀`; the freedom in
the choice of `τ₀ ≥ 1` is used for the case `β = 0` of the manuscript's statement. -/

public section

open Filter MeasureTheory
open scoped Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a : ℝ}

/-- The event that `ω ∈ A` and `φ < 1` at the times `n, …, n + k`. -/
private def staysHigh (X : ℕ → Ω → ℝ) (φ : ℝ → ℝ → ℝ) (n : ℕ) (τ₀ : ℝ) (A : Set Ω) (k : ℕ) :
    Set Ω :=
  A ∩ {ω | ∀ j ≤ k, φ (τ₀ + j) (X (n + j) ω) < 1}

private theorem measurableSet_staysHigh (hX : Adapted ℱ X) {φ : ℝ → ℝ → ℝ}
    (hφ : ∀ τ, Measurable (φ τ)) {n : ℕ} {τ₀ : ℝ} {A : Set Ω} (hA : MeasurableSet[ℱ n] A) (k : ℕ) :
    MeasurableSet[ℱ (n + k)] (staysHigh X φ n τ₀ A k) := by
  have h1 : {ω | ∀ j ≤ k, φ (τ₀ + j) (X (n + j) ω) < 1} =
      ⋂ j ∈ Set.Iic k, {ω | φ (τ₀ + j) (X (n + j) ω) < 1} := by
    ext ω
    simp
  refine (ℱ.mono (Nat.le_add_right n k) _ hA).inter ?_
  rw [h1]
  refine MeasurableSet.biInter (Set.to_countable _) fun j hj ↦ ?_
  exact ℱ.mono (Nat.add_le_add_left hj n) _
    (((hφ (τ₀ + j)).comp (hX (n + j))) measurableSet_Iio)

private theorem staysHigh_succ_subset (X : ℕ → Ω → ℝ) (φ : ℝ → ℝ → ℝ) (n : ℕ) (τ₀ : ℝ)
    (A : Set Ω) (k : ℕ) : staysHigh X φ n τ₀ A (k + 1) ⊆ staysHigh X φ n τ₀ A k :=
  fun _ hω ↦ ⟨hω.1, fun j hj ↦ hω.2 j (hj.trans (Nat.le_succ k))⟩

private theorem subset_iInter_union_staysHigh {φ : ℝ → ℝ → ℝ} {n : ℕ} {τ₀ : ℝ} {A : Set Ω}
    (hstart : ∀ ω ∈ A, φ τ₀ (X n ω) < 1) :
    A ⊆ (⋂ k, staysHigh X φ n τ₀ A k) ∪
      ⋃ k, (staysHigh X φ n τ₀ A k \ staysHigh X φ n τ₀ A (k + 1)) := by
  intro ω hω
  by_cases hall : ∀ k, ω ∈ staysHigh X φ n τ₀ A k
  · exact Or.inl (Set.mem_iInter.2 hall)
  · refine Or.inr ?_
    push Not at hall
    classical
    have hspec := Nat.find_spec hall
    have hmin := fun i hi ↦ Nat.find_min hall (m := i) hi
    set j := Nat.find hall
    have hj0 : j ≠ 0 := by
      intro h0
      rw [h0] at hspec
      refine hspec ⟨hω, fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := Nat.le_zero.1 hi
      simpa using hstart ω hω
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    refine Set.mem_iUnion.2 ⟨k, not_not.1 (hmin k (by omega)), ?_⟩
    rw [hk] at hspec
    exact hspec

/-- **Lemma 3.2** for a deterministic starting time. -/
theorem exists_escape [IsProbabilityMeasure μ] (hX : Adapted ℱ X) (hnonneg : ∀ t ω, 0 ≤ X t ω)
    (ha : 0 < a) (h1 : HypothesisH1 μ ℱ X) {α β ρ : ℝ} (hα : α < 1) (hβ0 : 0 < β)
    (hβ : β < (1 + α) / 2) (hρ : 0 < ρ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (n : ℕ) (τ₀ : ℝ) (A : Set Ω), 1 ≤ τ₀ → MeasurableSet[ℱ n] A →
      (∀ ω ∈ A, R * τ₀ ^ (β / (1 + α)) ≤ X n ω) →
      (∀ k : ℕ, ∀ᵐ ω ∂μ, a ≤ X (n + k) ω → ρ * (X (n + k) ω ^ α / (τ₀ + k) ^ β) ≤
        (μ[increment X (n + k) | ℱ (n + k)]) ω) →
      1 / 2 * μ.real A ≤ μ.real (A ∩ {ω | Tendsto (fun t ↦ X t ω) atTop atTop}) := by
  obtain ⟨K₀, hK₀, hK⟩ := h1.exists_condExp_sq_le hX
  obtain ⟨φ, φ₀, φ₁, φ₂, D, R, hR1, hφ⟩ := exists_isEscapeFunction ha hα hβ0 hβ hρ hK₀
  refine ⟨R, hR1, fun n τ₀ A hτ₀ hA hstart hdrift ↦ ?_⟩
  have hτ : ∀ k : ℕ, 1 ≤ τ₀ + k := fun k ↦ by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hXm : ∀ t, Measurable (X t) := fun t ↦ (hX t).mono (ℱ.le t) le_rfl
  have hstart' : ∀ ω ∈ A, φ τ₀ (X n ω) ≤ 1 / 2 := fun ω hω ↦ hφ.start τ₀ _ hτ₀ (hstart ω hω)
  have hAm : MeasurableSet A := ℱ.le n A hA
  have hSF := measurableSet_staysHigh hX hφ.measurable (τ₀ := τ₀) hA
  have hSm : ∀ k, MeasurableSet (staysHigh X φ n τ₀ A k) := fun k ↦ ℱ.le _ _ (hSF k)
  have hSanti := staysHigh_succ_subset X φ n τ₀ A
  have hfm : ∀ k : ℕ, Measurable fun ω ↦ φ (τ₀ + k) (X (n + k) ω) := fun k ↦
    (hφ.measurable _).comp (hXm _)
  have hf0 : ∀ (k : ℕ) ω, 0 ≤ φ (τ₀ + k) (X (n + k) ω) := fun k ω ↦
    hφ.nonneg _ _ (hτ k) (hnonneg _ _)
  have hf1 : ∀ (k : ℕ) ω, φ (τ₀ + k) (X (n + k) ω) ≤ 1 := fun k ω ↦ hφ.le_one _ _ (hnonneg _ _)
  have hf : ∀ k : ℕ, Integrable (fun ω ↦ φ (τ₀ + k) (X (n + k) ω)) μ := fun k ↦
    (integrable_const (1 : ℝ)).mono' (hfm k).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hf0 k ω)]; exact hf1 k ω)
  have hstep : ∀ k : ℕ,
      ∫ ω in staysHigh X φ n τ₀ A k, φ (τ₀ + (k + 1 : ℕ)) (X (n + (k + 1)) ω) ∂μ + 0 ≤
        ∫ ω in staysHigh X φ n τ₀ A k, φ (τ₀ + k) (X (n + k) ω) ∂μ := by
    intro k
    rw [add_zero]
    have halive : ∀ ω ∈ staysHigh X φ n τ₀ A k, φ (τ₀ + k) (X (n + k) ω) < 1 :=
      fun ω hω ↦ hω.2 k le_rfl
    have hu : IntegrableOn (fun ω ↦ φ₀ (τ₀ + k) (X (n + k) ω)) (staysHigh X φ n τ₀ A k) μ := by
      have := integrableOn_mul_of_abs_le (μ := μ) (hSm k)
        (((hφ.measurable₀ (τ₀ + k)).comp (hXm (n + k)))) (integrable_const (1 : ℝ)) (C := D)
        fun ω hω ↦ hφ.abs_le₀ _ _ (hτ k) (hnonneg _ _) (halive ω hω)
      simpa using this
    refine setIntegral_le_of_le_linear (ℱ.le (n + k)) (hSF k)
      ((hφ.measurable₁ (τ₀ + k)).comp (hX (n + k))).stronglyMeasurable
      ((hφ.measurable₂ (τ₀ + k)).comp (hX (n + k))).stronglyMeasurable
      (h1.integrable_increment hX (n + k)) (h1.integrable_sq_increment hX (n + k))
      (hf (k + 1)).integrableOn hu (hf k).integrableOn ?_ ?_ ?_ ?_
    · exact integrableOn_mul_of_abs_le (hSm k) ((hφ.measurable₁ (τ₀ + k)).comp (hXm (n + k)))
        (h1.integrable_increment hX (n + k)) (C := D)
        fun ω hω ↦ hφ.abs_le₁ _ _ (hτ k) (hnonneg _ _) (halive ω hω)
    · exact integrableOn_mul_of_abs_le (hSm k) ((hφ.measurable₂ (τ₀ + k)).comp (hXm (n + k)))
        (h1.integrable_sq_increment hX (n + k)) (C := D)
        fun ω hω ↦ hφ.abs_le₂ _ _ (hτ k) (hnonneg _ _) (halive ω hω)
    · refine Eventually.of_forall fun ω hω ↦ ?_
      have h2 := hφ.step (τ₀ + k) (X (n + k) ω) (X (n + (k + 1)) ω) (hτ k) (hnonneg _ _)
        (halive ω hω) (hnonneg _ _)
      have h3 : τ₀ + ((k + 1 : ℕ) : ℝ) = τ₀ + k + 1 := by push_cast; ring
      rw [h3]
      exact h2
    · filter_upwards [hdrift k, hK (n + k)] with ω hω hωK hωS
      have h4 := halive ω hωS
      exact hφ.drift _ _ _ _ (hτ k) (hnonneg _ _) h4
        (hω (hφ.level _ _ (hτ k) (hnonneg _ _) h4)) hωK
  -- the process leaves the region with conditional probability at most `1 / 2`
  have hexit : ∀ K, ∑ k ∈ Finset.range K,
      μ.real (staysHigh X φ n τ₀ A k \ staysHigh X φ n τ₀ A (k + 1)) ≤ 1 / 2 * μ.real A := by
    intro K
    have h2 := exit_estimate hSm hSanti hf hstep K
    have h3 : 0 ≤ ∫ ω in staysHigh X φ n τ₀ A K, φ (τ₀ + K) (X (n + K) ω) ∂μ :=
      integral_nonneg fun ω ↦ hf0 K ω
    have h4 : ∀ k : ℕ, ∫ ω in staysHigh X φ n τ₀ A k \ staysHigh X φ n τ₀ A (k + 1),
        φ (τ₀ + (k + 1 : ℕ)) (X (n + (k + 1)) ω) ∂μ =
          μ.real (staysHigh X φ n τ₀ A k \ staysHigh X φ n τ₀ A (k + 1)) := by
      intro k
      rw [setIntegral_congr_fun ((hSm k).diff (hSm (k + 1))) (g := fun _ ↦ (1 : ℝ))]
      · rw [setIntegral_const, smul_eq_mul, mul_one]
      · rintro ω ⟨hω, hω'⟩
        refine le_antisymm (hf1 (k + 1) ω) (not_lt.1 fun hlt ↦ hω' ⟨hω.1, fun j hj ↦ ?_⟩)
        rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
        · exact hω.2 j (Nat.lt_succ_iff.1 hjk)
        · obtain rfl : j = k + 1 := le_antisymm hj hjk
          exact hlt
    have h5 : ∫ ω in staysHigh X φ n τ₀ A 0, φ (τ₀ + (0 : ℕ)) (X (n + 0) ω) ∂μ ≤
        1 / 2 * μ.real A := by
      calc ∫ ω in staysHigh X φ n τ₀ A 0, φ (τ₀ + (0 : ℕ)) (X (n + 0) ω) ∂μ
          ≤ ∫ ω in A, φ (τ₀ + (0 : ℕ)) (X (n + 0) ω) ∂μ :=
            setIntegral_mono_set (hf 0).integrableOn (Eventually.of_forall fun ω ↦ hf0 0 ω)
              (Set.inter_subset_left : staysHigh X φ n τ₀ A 0 ⊆ A).eventuallyLE
        _ ≤ ∫ _ in A, (1 / 2 : ℝ) ∂μ := by
            refine setIntegral_mono_on (hf 0).integrableOn (integrable_const _).integrableOn hAm
              fun ω hω ↦ ?_
            simpa using hstart' ω hω
        _ = 1 / 2 * μ.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [add_zero, h4 k]] at h2
    exact (le_add_of_nonneg_left h3).trans (h2.trans h5)
  have h6 := measureReal_iUnion_le_of_sum_le hexit
  have h7 := measureReal_mono (μ := μ)
    (subset_iInter_union_staysHigh fun ω hω ↦ (hstart' ω hω).trans_lt (by norm_num))
  have h8 := measureReal_union_le (μ := μ) (⋂ k, staysHigh X φ n τ₀ A k)
    (⋃ k, (staysHigh X φ n τ₀ A k \ staysHigh X φ n τ₀ A (k + 1)))
  -- if the process never leaves the region, then it tends to infinity
  have h9 : (⋂ k, staysHigh X φ n τ₀ A k) ⊆
      A ∩ {ω | Tendsto (fun t ↦ X t ω) atTop atTop} := by
    intro ω hω
    rw [Set.mem_iInter] at hω
    refine ⟨(hω 0).1, ?_⟩
    have hδ : 0 < 1 + α := by linarith
    have h10 : ∀ k : ℕ, (τ₀ + k) ^ (β / (1 + α)) ≤ X (n + k) ω := fun k ↦ by
      have h11 := hφ.escape _ _ (hτ k) (hnonneg _ _) ((hω k).2 k le_rfl)
      have h12 : (0 : ℝ) ≤ τ₀ + k := by linarith [hτ k]
      rw [← Real.rpow_le_rpow_iff (by positivity) (hnonneg _ _) hδ, ← Real.rpow_mul h12,
        div_mul_cancel₀ _ hδ.ne']
      exact h11
    have h13 : Tendsto (fun k : ℕ ↦ (τ₀ + (k : ℝ)) ^ (β / (1 + α))) atTop atTop :=
      (tendsto_rpow_atTop (div_pos hβ0 hδ)).comp
        (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    have h14 : Tendsto (fun k ↦ X (k + n) ω) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ by rw [add_comm k n]; exact h10 k) h13
    exact (tendsto_add_atTop_iff_nat (f := fun t ↦ X t ω) n).1 h14
  have h15 := measureReal_mono (μ := μ) h9
  linarith

end SpatioTemporalDrift
