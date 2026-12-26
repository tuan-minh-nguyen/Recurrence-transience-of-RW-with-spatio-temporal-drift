module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exit estimates

Let `S_0 ⊇ S_1 ⊇ ⋯` be events; we think of `S_k` as the event that a process has not left a given
region up to time `k`. For functions `f_k` with `∫_{S_k} f_{k+1} + e_k ≤ ∫_{S_k} f_k`, that is, for a
supermartingale up to the exit time, we control the values of `f` at the exit and the sum of the
losses `e_k`. No stopping time is needed. -/

public section

open Filter MeasureTheory
open scoped Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- The exit estimate for a supermartingale up to the exit time. -/
theorem exit_estimate {S : ℕ → Set Ω} (hSm : ∀ k, MeasurableSet (S k))
    (hS : ∀ k, S (k + 1) ⊆ S k) {f : ℕ → Ω → ℝ} (hf : ∀ k, Integrable (f k) μ) {e : ℕ → ℝ}
    (hstep : ∀ k, ∫ ω in S k, f (k + 1) ω ∂μ + e k ≤ ∫ ω in S k, f k ω ∂μ) (K : ℕ) :
    ∫ ω in S K, f K ω ∂μ +
        ∑ k ∈ Finset.range K, (∫ ω in S k \ S (k + 1), f (k + 1) ω ∂μ + e k) ≤
      ∫ ω in S 0, f 0 ω ∂μ := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit := integral_inter_add_sdiff (μ := μ) (s := S K) (hSm (K + 1))
      (hf (K + 1)).integrableOn
    rw [Set.inter_eq_self_of_subset_right (hS K)] at hsplit
    rw [Finset.sum_range_succ]
    linarith [hstep K]

/-- If the losses are at least `c_k ∫_{S_k} h` with `h > 0` on `S_0` and `∑ c_k = ∞`, then the
process leaves the region almost surely. -/
theorem measure_iInter_eq_zero {S : ℕ → Set Ω} (hSm : ∀ k, MeasurableSet (S k))
    (hS : ∀ k, S (k + 1) ⊆ S k) {f : ℕ → Ω → ℝ} (hf : ∀ k, Integrable (f k) μ)
    (hf0 : ∀ k ω, 0 ≤ f k ω) {h : Ω → ℝ} (hh : Integrable h μ) (hhpos : ∀ ω ∈ S 0, 0 < h ω)
    {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hcsum : Tendsto (fun K ↦ ∑ k ∈ Finset.range K, c k) atTop atTop)
    (hstep : ∀ k, ∫ ω in S k, f (k + 1) ω ∂μ + c k * ∫ ω in S k, h ω ∂μ ≤
      ∫ ω in S k, f k ω ∂μ) :
    μ (⋂ k, S k) = 0 := by
  have hanti : Antitone S := antitone_nat_of_succ_le hS
  have hIm : MeasurableSet (⋂ k, S k) := MeasurableSet.iInter hSm
  set I : ℝ := ∫ ω in ⋂ k, S k, h ω ∂μ with hI
  have hIle : ∀ k, I ≤ ∫ ω in S k, h ω ∂μ := fun k ↦
    setIntegral_mono_set hh.integrableOn
      ((ae_restrict_iff' (hSm k)).2 (Eventually.of_forall fun ω hω ↦
        (hhpos ω (hanti (Nat.zero_le k) hω)).le))
      (Set.iInter_subset _ _).eventuallyLE
  have hsum : ∀ K, (∑ k ∈ Finset.range K, c k) * I ≤ ∫ ω in S 0, f 0 ω ∂μ := by
    intro K
    have h1 := exit_estimate hSm hS hf hstep K
    have h2 : 0 ≤ ∫ ω in S K, f K ω ∂μ := integral_nonneg fun ω ↦ hf0 K ω
    have h3 : (∑ k ∈ Finset.range K, c k) * I ≤
        ∑ k ∈ Finset.range K,
          (∫ ω in S k \ S (k + 1), f (k + 1) ω ∂μ + c k * ∫ ω in S k, h ω ∂μ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h4 : 0 ≤ ∫ ω in S k \ S (k + 1), f (k + 1) ω ∂μ := integral_nonneg fun ω ↦ hf0 _ ω
      have h5 := mul_le_mul_of_nonneg_left (hIle k) (hc k)
      linarith
    linarith
  by_contra hne
  have hIpos : 0 < I := by
    rw [hI, setIntegral_pos_iff_support_of_nonneg_ae]
    · refine lt_of_lt_of_le (pos_iff_ne_zero.2 hne) (measure_mono fun ω hω ↦ ⟨?_, hω⟩)
      exact (hhpos ω (Set.mem_iInter.1 hω 0)).ne'
    · exact (ae_restrict_iff' hIm).2 (Eventually.of_forall fun ω hω ↦
        (hhpos ω (Set.mem_iInter.1 hω 0)).le)
    · exact hh.integrableOn
  obtain ⟨K, hK⟩ := (hcsum.eventually_gt_atTop ((∫ ω in S 0, f 0 ω ∂μ) / I)).exists
  have := hsum K
  rw [div_lt_iff₀ hIpos] at hK
  linarith

/-- A bounded factor preserves integrability on a set. -/
theorem integrableOn_mul_of_abs_le {S : Set Ω} (hS : MeasurableSet S) {p D : Ω → ℝ}
    (hp : Measurable p) (hD : Integrable D μ) {C : ℝ} (hC : ∀ ω ∈ S, |p ω| ≤ C) :
    IntegrableOn (fun ω ↦ p ω * D ω) S μ := by
  refine Integrable.mono' (hD.norm.const_mul C).integrableOn
    (hp.aestronglyMeasurable.mul hD.aestronglyMeasurable).restrict
    ((ae_restrict_iff' hS).2 (Eventually.of_forall fun ω hω ↦ ?_))
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC ω hω) (norm_nonneg _)

/-- If the partial sums of the probabilities of `U_k` are bounded by `c`, so is the probability of
the union. -/
theorem measureReal_iUnion_le_of_sum_le [IsFiniteMeasure μ] {U : ℕ → Set Ω} {c : ℝ}
    (h : ∀ K, ∑ k ∈ Finset.range K, μ.real (U k) ≤ c) : μ.real (⋃ k, U k) ≤ c := by
  have hc : 0 ≤ c := by simpa using h 0
  refine ENNReal.toReal_le_of_le_ofReal hc ((measure_iUnion_le U).trans ?_)
  refine ENNReal.tsum_le_of_sum_range_le fun K ↦ ?_
  have h1 : ∑ k ∈ Finset.range K, μ (U k) =
      ENNReal.ofReal (∑ k ∈ Finset.range K, μ.real (U k)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
    exact Finset.sum_congr rfl fun k _ ↦ (ofReal_measureReal (measure_ne_top μ _)).symm
  rw [h1]
  exact ENNReal.ofReal_le_ofReal (h K)

end SpatioTemporalDrift
