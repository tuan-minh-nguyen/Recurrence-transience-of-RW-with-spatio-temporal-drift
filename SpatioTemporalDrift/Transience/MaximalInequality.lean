module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Notation
public import SpatioTemporalDrift.ConditionalBounds
import Mathlib.Probability.CondVar
import Mathlib.Probability.Martingale.OptionalStopping

/-! # The compensated sums of Lemma 3.2 and Doob's inequality

For square integrable `D_ℓ`, measurable with respect to `𝒢_{ℓ+1}`, and events `S_ℓ ∈ 𝒢_ℓ` we
consider

  `M_n = ∑_{ℓ < n} 𝟙_{S_ℓ} (D_ℓ - 𝔼(D_ℓ | 𝒢_ℓ))`.

* `CompensatedSum.martingale`: `(M_n)` is a martingale with respect to `(𝒢_n)`;
* `CompensatedSum.condExp_max_le`: the conditional form of Doob's inequality used in Lemma 3.2. If
  `𝔼(D_ℓ² | 𝒢_ℓ) ≤ K₀`, and `v ≥ 1` and `H ∈ ℕ` are `𝒢_0`-measurable, then
  `ℙ(max_{n ≤ H} |M_n| ≥ v / 2 | 𝒢_0) ≤ 4 K₀ H / v²`. As in the manuscript, the inequality is
  applied on each event `{H = m}`. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  {S : ℕ → Set Ω} {D : ℕ → Ω → ℝ} {K₀ : ℝ}

/-- The compensated sum `M_n = ∑_{ℓ < n} 𝟙_{S_ℓ} (D_ℓ - 𝔼(D_ℓ | 𝒢_ℓ))`. -/
@[expose] noncomputable def compSum (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (S : ℕ → Set Ω)
    (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ ℓ ∈ Finset.range n, (S ℓ).indicator (fun ω ↦ D ℓ ω - (μ[D ℓ | 𝒢 ℓ]) ω) ω

theorem compSum_succ (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (S : ℕ → Set Ω) (D : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : compSum μ 𝒢 S D (n + 1) ω =
      compSum μ 𝒢 S D n ω + (S n).indicator (fun ω ↦ D n ω - (μ[D n | 𝒢 n]) ω) ω :=
  Finset.sum_range_succ _ _

theorem compSum_zero (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (S : ℕ → Set Ω) (D : ℕ → Ω → ℝ) :
    compSum μ 𝒢 S D 0 = 0 := by
  ext ω
  simp [compSum]

/-- The assumptions on the summands. -/
structure CompensatedSum (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (S : ℕ → Set Ω) (D : ℕ → Ω → ℝ)
    (K₀ : ℝ) : Prop where
  measurableSet : ∀ ℓ, MeasurableSet[𝒢 ℓ] (S ℓ)
  measurable : ∀ ℓ, Measurable[𝒢 (ℓ + 1)] (D ℓ)
  memLp : ∀ ℓ, MemLp (D ℓ) 2 μ
  condExp_sq_le : ∀ ℓ, ∀ᵐ ω ∂μ, (μ[fun ω ↦ D ℓ ω ^ 2 | 𝒢 ℓ]) ω ≤ K₀

theorem integrable_weight_mul {w f : Ω → ℝ} (hw : Measurable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∀ ω, w ω ≤ 1) (hf : Integrable f μ) : Integrable (fun ω ↦ w ω * f ω) μ :=
  hf.bdd_mul (c := 1) hw.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hw0 ω)]
    exact hw1 ω)

namespace CompensatedSum

variable [IsProbabilityMeasure μ] (h : CompensatedSum μ 𝒢 S D K₀)

include h

omit [IsProbabilityMeasure μ] in
theorem memLp_summand (ℓ : ℕ) :
    MemLp ((S ℓ).indicator fun ω ↦ D ℓ ω - (μ[D ℓ | 𝒢 ℓ]) ω) 2 μ :=
  ((h.memLp ℓ).sub ((h.memLp ℓ).condExp one_le_two)).indicator (𝒢.le ℓ _ (h.measurableSet ℓ))

/-- The summands are centred given the past. -/
theorem condExp_summand (ℓ : ℕ) :
    μ[(S ℓ).indicator fun ω ↦ D ℓ ω - (μ[D ℓ | 𝒢 ℓ]) ω | 𝒢 ℓ] =ᵐ[μ] 0 := by
  have hi := (h.memLp ℓ).integrable one_le_two
  have h1 := condExp_indicator (hi.sub (integrable_condExp (m := 𝒢 ℓ) (f := D ℓ)))
    (h.measurableSet ℓ)
  have h2 := condExp_sub hi (integrable_condExp (m := 𝒢 ℓ) (f := D ℓ)) (𝒢 ℓ)
  have h3 : μ[μ[D ℓ | 𝒢 ℓ] | 𝒢 ℓ] = μ[D ℓ | 𝒢 ℓ] :=
    condExp_of_stronglyMeasurable (𝒢.le ℓ) stronglyMeasurable_condExp integrable_condExp
  filter_upwards [h1, h2] with ω hω1 hω2
  refine hω1.trans ?_
  by_cases hω : ω ∈ S ℓ
  · rw [Set.indicator_of_mem hω, hω2, Pi.sub_apply, h3, sub_self]
    rfl
  · rw [Set.indicator_of_notMem hω]
    rfl

/-- The conditional second moments of the summands are at most `K₀`. -/
theorem condExp_sq_summand_le (ℓ : ℕ) :
    ∀ᵐ ω ∂μ, (μ[fun ω ↦ (S ℓ).indicator (fun ω ↦ D ℓ ω - (μ[D ℓ | 𝒢 ℓ]) ω) ω ^ 2 | 𝒢 ℓ]) ω ≤
      K₀ := by
  have h1 : MemLp (D ℓ - μ[D ℓ | 𝒢 ℓ]) 2 μ := (h.memLp ℓ).sub ((h.memLp ℓ).condExp one_le_two)
  have h2 := condExp_mono (m := 𝒢 ℓ) (h.memLp_summand ℓ).integrable_sq h1.integrable_sq
    (Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ S ℓ
      · simp [hω]
      · have h4 := sq_nonneg ((D ℓ - μ[D ℓ | 𝒢 ℓ]) ω)
        simpa [Set.indicator_of_notMem hω] using h4)
  have h3 := ProbabilityTheory.condVar_ae_le_condExp_sq (μ := μ) (𝒢.le ℓ) (h.memLp ℓ)
  filter_upwards [h2, h3, h.condExp_sq_le ℓ] with ω hω2 hω3 hω4
  exact (hω2.trans hω3).trans hω4

omit [IsProbabilityMeasure μ] in
theorem memLp_compSum (n : ℕ) : MemLp (compSum μ 𝒢 S D n) 2 μ :=
  memLp_finsetSum _ fun ℓ _ ↦ h.memLp_summand ℓ

omit [IsProbabilityMeasure μ] in
theorem measurable_compSum (n : ℕ) : Measurable[𝒢 n] (compSum μ 𝒢 S D n) := by
  refine Finset.measurable_fun_sum _ fun ℓ hℓ ↦ ?_
  have hℓn : ℓ < n := Finset.mem_range.1 hℓ
  exact (((h.measurable ℓ).mono (𝒢.mono hℓn) le_rfl).sub
    (stronglyMeasurable_condExp.measurable.mono (𝒢.mono hℓn.le) le_rfl)).indicator
    (𝒢.mono hℓn.le _ (h.measurableSet ℓ))

/-- `(M_n)` is a martingale with respect to `(𝒢_n)`. -/
theorem martingale : Martingale (compSum μ 𝒢 S D) 𝒢 μ := by
  refine martingale_nat (fun n ↦ (h.measurable_compSum n).stronglyMeasurable)
    (fun n ↦ (h.memLp_compSum n).integrable one_le_two) fun n ↦ ?_
  have h1 := condExp_add ((h.memLp_compSum n).integrable one_le_two)
    ((h.memLp_summand n).integrable one_le_two) (𝒢 n)
  have h2 : μ[compSum μ 𝒢 S D n | 𝒢 n] = compSum μ 𝒢 S D n :=
    condExp_of_stronglyMeasurable (𝒢.le n) (h.measurable_compSum n).stronglyMeasurable
      ((h.memLp_compSum n).integrable one_le_two)
  have h3 : compSum μ 𝒢 S D (n + 1) =
      compSum μ 𝒢 S D n + (S n).indicator fun ω ↦ D n ω - (μ[D n | 𝒢 n]) ω :=
    funext (compSum_succ μ 𝒢 S D n)
  rw [h3]
  filter_upwards [h1, h.condExp_summand n] with ω hω1 hω2
  rw [hω1, Pi.add_apply, h2, hω2, Pi.zero_apply, add_zero]

section Weighted

variable {w : Ω → ℝ} (hw : Measurable[𝒢 0] w) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∀ ω, w ω ≤ 1)

include hw hw0 hw1

/-- `𝔼(w M_{n+1}² | 𝒢_n)` lies between `w M_n²` and `w M_n² + K₀ w`, for a `𝒢_0`-measurable weight
`w ∈ [0, 1]`. -/
theorem condExp_weight_mul_sq (n : ℕ) :
    ∀ᵐ ω ∂μ, w ω * compSum μ 𝒢 S D n ω ^ 2 ≤
        (μ[fun ω ↦ w ω * compSum μ 𝒢 S D (n + 1) ω ^ 2 | 𝒢 n]) ω ∧
      (μ[fun ω ↦ w ω * compSum μ 𝒢 S D (n + 1) ω ^ 2 | 𝒢 n]) ω ≤
        w ω * compSum μ 𝒢 S D n ω ^ 2 + K₀ * w ω := by
  have hwn : Measurable[𝒢 n] w := hw.mono (𝒢.mono (Nat.zero_le n)) le_rfl
  have hM := h.memLp_compSum n
  have hξ := h.memLp_summand n
  have hprod : Integrable (fun ω ↦ compSum μ 𝒢 S D n ω *
      (S n).indicator (fun ω ↦ D n ω - (μ[D n | 𝒢 n]) ω) ω) μ := hM.integrable_mul hξ
  have h1 := condExp_add_mul_add_mul (μ := μ) (𝒢.le n)
    (u := fun ω ↦ w ω * compSum μ 𝒢 S D n ω ^ 2)
    (p := fun ω ↦ 2 * (w ω * compSum μ 𝒢 S D n ω)) (q := w)
    (D := (S n).indicator fun ω ↦ D n ω - (μ[D n | 𝒢 n]) ω)
    (V := fun ω ↦ (S n).indicator (fun ω ↦ D n ω - (μ[D n | 𝒢 n]) ω) ω ^ 2)
    (hwn.mul ((h.measurable_compSum n).pow_const 2)).stronglyMeasurable
    ((hwn.mul (h.measurable_compSum n)).const_mul 2).stronglyMeasurable hwn.stronglyMeasurable
    (integrable_weight_mul (hw.mono (𝒢.le 0) le_rfl) hw0 hw1 hM.integrable_sq)
    (hξ.integrable one_le_two) hξ.integrable_sq
    (((integrable_weight_mul (hw.mono (𝒢.le 0) le_rfl) hw0 hw1 hprod).const_mul 2).congr
      (Eventually.of_forall fun ω ↦ by ring))
    (integrable_weight_mul (hw.mono (𝒢.le 0) le_rfl) hw0 hw1 hξ.integrable_sq)
  have h2 : (fun ω ↦ w ω * compSum μ 𝒢 S D (n + 1) ω ^ 2) = fun ω ↦
      w ω * compSum μ 𝒢 S D n ω ^ 2 + 2 * (w ω * compSum μ 𝒢 S D n ω) *
        (S n).indicator (fun ω ↦ D n ω - (μ[D n | 𝒢 n]) ω) ω +
      w ω * (S n).indicator (fun ω ↦ D n ω - (μ[D n | 𝒢 n]) ω) ω ^ 2 := by
    ext ω
    rw [compSum_succ]
    ring
  have h3 : ∀ᵐ ω ∂μ, 0 ≤ (μ[fun ω ↦
      (S n).indicator (fun ω ↦ D n ω - (μ[D n | 𝒢 n]) ω) ω ^ 2 | 𝒢 n]) ω :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg _)
  rw [h2]
  filter_upwards [h1, h.condExp_summand n, h.condExp_sq_summand_le n, h3]
    with ω hω1 hω2 hω3 hω4
  rw [hω1, hω2, Pi.zero_apply, mul_zero, add_zero]
  refine ⟨by linarith [mul_nonneg (hw0 ω) hω4], ?_⟩
  have h5 := mul_le_mul_of_nonneg_left hω3 (hw0 ω)
  linarith

omit [IsProbabilityMeasure μ] in
theorem integrable_weight_mul_sq (n : ℕ) :
    Integrable (fun ω ↦ w ω * compSum μ 𝒢 S D n ω ^ 2) μ :=
  integrable_weight_mul (hw.mono (𝒢.le 0) le_rfl) hw0 hw1 (h.memLp_compSum n).integrable_sq

/-- `(w M_n²)` is a submartingale. -/
theorem submartingale_weight_mul_sq :
    Submartingale (fun n ω ↦ w ω * compSum μ 𝒢 S D n ω ^ 2) 𝒢 μ :=
  submartingale_nat (fun n ↦ ((hw.mono (𝒢.mono (Nat.zero_le n)) le_rfl).mul
      ((h.measurable_compSum n).pow_const 2)).stronglyMeasurable)
    (h.integrable_weight_mul_sq hw hw0 hw1) fun n ↦ by
      filter_upwards [h.condExp_weight_mul_sq hw hw0 hw1 n] with ω hω using hω.1

/-- `𝔼(w M_n²) ≤ n K₀ 𝔼(w)`. -/
theorem integral_weight_mul_sq_le (n : ℕ) :
    ∫ ω, w ω * compSum μ 𝒢 S D n ω ^ 2 ∂μ ≤ n * K₀ * ∫ ω, w ω ∂μ := by
  have hwi : Integrable w μ := by
    simpa using integrable_weight_mul (hw.mono (𝒢.le 0) le_rfl) hw0 hw1 (integrable_const (1 : ℝ))
  induction n with
  | zero => simp [compSum_zero]
  | succ n ih =>
    have hi := h.integrable_weight_mul_sq hw hw0 hw1
    calc ∫ ω, w ω * compSum μ 𝒢 S D (n + 1) ω ^ 2 ∂μ
        = ∫ ω, (μ[fun ω ↦ w ω * compSum μ 𝒢 S D (n + 1) ω ^ 2 | 𝒢 n]) ω ∂μ :=
          (integral_condExp (𝒢.le n)).symm
      _ ≤ ∫ ω, (w ω * compSum μ 𝒢 S D n ω ^ 2 + K₀ * w ω) ∂μ := by
          refine integral_mono_ae integrable_condExp ((hi n).add (hwi.const_mul K₀)) ?_
          filter_upwards [h.condExp_weight_mul_sq hw hw0 hw1 n] with ω hω using hω.2
      _ = ∫ ω, w ω * compSum μ 𝒢 S D n ω ^ 2 ∂μ + K₀ * ∫ ω, w ω ∂μ := by
          rw [integral_add (hi n) (hwi.const_mul K₀), integral_const_mul]
      _ ≤ ((n + 1 : ℕ) : ℝ) * K₀ * ∫ ω, w ω ∂μ := by
          push_cast
          linarith

/-- Doob's maximal inequality for the submartingale `w M_n²`. -/
theorem measureReal_exists_le (m : ℕ) :
    μ.real {ω | ∃ n ≤ m, 1 / 4 ≤ w ω * compSum μ 𝒢 S D n ω ^ 2} ≤
      4 * (m * K₀ * ∫ ω, w ω ∂μ) := by
  have h1 := maximal_ineq (h.submartingale_weight_mul_sq hw hw0 hw1)
    (fun n ω ↦ mul_nonneg (hw0 ω) (sq_nonneg _)) (ε := 1 / 4) m
  have h2 : {ω | ∃ n ≤ m, 1 / 4 ≤ w ω * compSum μ 𝒢 S D n ω ^ 2} =
      {ω | ((1 / 4 : ℝ≥0) : ℝ) ≤ (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ w ω * compSum μ 𝒢 S D k ω ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    exact ⟨fun ⟨n, hn, hn'⟩ ↦ ⟨n, by omega, hn'⟩, fun ⟨n, hn, hn'⟩ ↦ ⟨n, by omega, hn'⟩⟩
  rw [← h2] at h1
  have hi := h.integrable_weight_mul_sq hw hw0 hw1 m
  have h3 : ∫ ω in {ω | ∃ n ≤ m, 1 / 4 ≤ w ω * compSum μ 𝒢 S D n ω ^ 2},
      w ω * compSum μ 𝒢 S D m ω ^ 2 ∂μ ≤ m * K₀ * ∫ ω, w ω ∂μ :=
    (setIntegral_le_integral hi (Eventually.of_forall fun ω ↦
      mul_nonneg (hw0 ω) (sq_nonneg _))).trans (h.integral_weight_mul_sq_le hw hw0 hw1 m)
  have h4 : 0 ≤ ∫ ω in {ω | ∃ n ≤ m, 1 / 4 ≤ w ω * compSum μ 𝒢 S D n ω ^ 2},
      w ω * compSum μ 𝒢 S D m ω ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ mul_nonneg (hw0 ω) (sq_nonneg _)
  have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h4] at h5
  have h6 : ((1 / 4 : ℝ≥0) : ℝ≥0∞).toReal = 1 / 4 := by simp
  rw [h6] at h5
  have h7 : μ.real {ω | ∃ n ≤ m, 1 / 4 ≤ w ω * compSum μ 𝒢 S D n ω ^ 2} =
      (μ {ω | ∃ n ≤ m, 1 / 4 ≤ w ω * compSum μ 𝒢 S D n ω ^ 2}).toReal := rfl
  rw [h7]
  linarith

end Weighted

/-- The conditional Doob inequality: `ℙ(max_{n ≤ H} |M_n| ≥ v / 2 | 𝒢_0) ≤ 4 K₀ H / v²` on an event
`E ∈ 𝒢_0` on which `v ≥ 1`. -/
theorem condExp_max_le {E : Set Ω} (hE : MeasurableSet[𝒢 0] E) {v : Ω → ℝ}
    (hv : Measurable[𝒢 0] v) (hv1 : ∀ ω ∈ E, 1 ≤ v ω) {H : Ω → ℕ} (hH : Measurable[𝒢 0] H) :
    MeasurableSet {ω | ∃ n ≤ H ω, v ω / 2 ≤ |compSum μ 𝒢 S D n ω|} ∧
    ∀ᵐ ω ∂μ, ω ∈ E → (μ⟦{ω | ∃ n ≤ H ω, v ω / 2 ≤ |compSum μ 𝒢 S D n ω|} | 𝒢 0⟧) ω ≤
      4 * K₀ * H ω / v ω ^ 2 := by
  have hF : MeasurableSet {ω | ∃ n ≤ H ω, v ω / 2 ≤ |compSum μ 𝒢 S D n ω|} := by
    have h1 : {ω | ∃ n ≤ H ω, v ω / 2 ≤ |compSum μ 𝒢 S D n ω|} =
        ⋃ n : ℕ, {ω | n ≤ H ω} ∩ {ω | v ω / 2 ≤ |compSum μ 𝒢 S D n ω|} := by
      ext ω
      simp
    rw [h1]
    refine MeasurableSet.iUnion fun n ↦ MeasurableSet.inter ?_ ?_
    · exact (hH.mono (𝒢.le 0) le_rfl) (MeasurableSet.of_discrete (s := Set.Ici n))
    · exact measurableSet_le ((hv.mono (𝒢.le 0) le_rfl).div_const 2)
        (continuous_abs.measurable.comp ((h.measurable_compSum n).mono (𝒢.le n) le_rfl))
  refine ⟨hF, ?_⟩
  -- the inequality on the event `{H = m}`
  have h1 : ∀ m : ℕ, ∀ᵐ ω ∂μ, ω ∈ E ∩ {ω | H ω = m} →
      (μ⟦{ω | ∃ n ≤ H ω, v ω / 2 ≤ |compSum μ 𝒢 S D n ω|} | 𝒢 0⟧) ω ≤ 4 * K₀ * m / v ω ^ 2 := by
    intro m
    have hEm : MeasurableSet[𝒢 0] (E ∩ {ω | H ω = m}) :=
      hE.inter (hH (MeasurableSet.of_discrete (s := {m})))
    have hvm := hv.mono (𝒢.le 0) le_rfl
    refine condExp_le_of_forall_setIntegral_le (𝒢.le 0) hEm ((integrable_const _).indicator hF) ?_
      ((hv.pow_const 2).const_div _).stronglyMeasurable fun B hB hBE ↦ ?_
    · refine ((integrable_const |4 * K₀ * m|).integrableOn).mono'
        ((hvm.pow_const 2).const_div _).aestronglyMeasurable
        ((ae_restrict_iff' (𝒢.le 0 _ hEm)).2 (Eventually.of_forall fun ω hω ↦ ?_))
      have h2 : 1 ≤ v ω ^ 2 := one_le_pow₀ (hv1 ω hω.1)
      rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ v ω ^ 2)]
      exact div_le_self (abs_nonneg _) h2
    · have hBm := 𝒢.le 0 _ hB
      -- the weight `𝟙_B / v²`
      have hw : Measurable[𝒢 0] (B.indicator fun ω ↦ 1 / v ω ^ 2) :=
        ((hv.pow_const 2).const_div 1).indicator hB
      have hw0 : ∀ ω, 0 ≤ B.indicator (fun ω ↦ 1 / v ω ^ 2) ω := fun ω ↦
        Set.indicator_nonneg (fun ω _ ↦ by positivity) ω
      have hw1 : ∀ ω, B.indicator (fun ω ↦ 1 / v ω ^ 2) ω ≤ 1 := fun ω ↦ by
        by_cases hω : ω ∈ B
        · rw [Set.indicator_of_mem hω]
          exact div_le_one_of_le₀ (one_le_pow₀ (hv1 ω (hBE hω).1)) (by positivity)
        · rw [Set.indicator_of_notMem hω]
          exact zero_le_one
      have h2 := h.measureReal_exists_le hw hw0 hw1 m
      have h3 : B ∩ {ω | ∃ n ≤ H ω, v ω / 2 ≤ |compSum μ 𝒢 S D n ω|} ⊆
          {ω | ∃ n ≤ m, 1 / 4 ≤ B.indicator (fun ω ↦ 1 / v ω ^ 2) ω *
            compSum μ 𝒢 S D n ω ^ 2} := by
        rintro ω ⟨hωB, n, hn, hn'⟩
        have h4 : H ω = m := (hBE hωB).2
        refine ⟨n, h4 ▸ hn, ?_⟩
        have hv0 : 0 < v ω := lt_of_lt_of_le one_pos (hv1 ω (hBE hωB).1)
        rw [Set.indicator_of_mem hωB, one_div_mul_eq_div, le_div_iff₀ (by positivity),
          ← sq_abs (compSum μ 𝒢 S D n ω)]
        have h5 := pow_le_pow_left₀ (by positivity) hn' 2
        calc 1 / 4 * v ω ^ 2 = (v ω / 2) ^ 2 := by ring
          _ ≤ _ := h5
      calc ∫ ω in B, {ω | ∃ n ≤ H ω, v ω / 2 ≤ |compSum μ 𝒢 S D n ω|}.indicator
            (fun _ ↦ (1 : ℝ)) ω ∂μ
          = μ.real (B ∩ {ω | ∃ n ≤ H ω, v ω / 2 ≤ |compSum μ 𝒢 S D n ω|}) := by
            rw [setIntegral_indicator hF, setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ 4 * (m * K₀ * ∫ ω, B.indicator (fun ω ↦ 1 / v ω ^ 2) ω ∂μ) :=
            (measureReal_mono h3 (measure_ne_top μ _)).trans h2
        _ = ∫ ω in B, 4 * K₀ * m / v ω ^ 2 ∂μ := by
            rw [integral_indicator hBm, ← integral_const_mul, ← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
            simp only
            ring
  filter_upwards [ae_all_iff.2 h1] with ω hω hωE
  exact hω (H ω) ⟨hωE, rfl⟩

end CompensatedSum

end SpatioTemporalDrift
