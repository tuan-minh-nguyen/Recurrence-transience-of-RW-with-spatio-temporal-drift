module

public import SpatioTemporalDrift.Transience.Trials
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Martingale.BorelCantelli

/-! # Theorem 1.2, Step 3: the success probabilities are not summable

For the trials of Step 2 we prove (44): `∑_j ℙ(G_j | ℱ_{T_j}) = ∞` almost surely on `{X_t ↛ ∞}`.

* `TrialSequence.ae_frequently_iff`: the conditional Borel–Cantelli lemma for events
  `A_j ∈ ℱ_{T_{j+1}}`, conditioned on `ℱ_{T_j}`;
* `TrialSequence.ae_tsum_lt_top`: the normalised durations are summable up to the index `ν_m`, see
  (46). Here `{j ≤ ν_m} = {∑_{i < j} ℙ(G_i | ℱ_{T_i}) ≤ m}`;
* `TrialSequence.ae_eventually_S_eq`: `S_j = τ_j` for all large `j` if the probabilities are
  summable, see (45);
* `TrialSequence.ae_tendsto_sum`: (44).

The manuscript treats the case `β = 0` separately. The argument for `β > 0` also covers this case.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a δ R c C : ℝ} {t₀ T₀ : ℕ}

/-! ### Two deterministic facts -/

/-- For `p_j ∈ [0, 1]`, the sum of the `p_j` with `∑_{i < j} p_i ≤ m` is at most `m + 1`. -/
theorem sum_ite_le {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) {m : ℝ} (hm : 0 ≤ m)
    (n : ℕ) : ∑ j ∈ Finset.range n, (if ∑ i ∈ Finset.range j, p i ≤ m then p j else 0) ≤ m + 1 := by
  have h1 : ∀ n : ℕ,
      ∑ j ∈ Finset.range n, (if ∑ i ∈ Finset.range j, p i ≤ m then p j else 0) ≤
        ∑ j ∈ Finset.range n, p j := fun n ↦ Finset.sum_le_sum fun j _ ↦ by
    split_ifs
    · exact le_rfl
    · exact hp0 j
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    split_ifs with h2
    · linarith [h1 n, hp1 n]
    · linarith

/-- If the integers `n_j ≥ j` increase and `∑_j (n_{j+1} - n_j) (1 + n_j) ^ (-2 δ)` converges, then
`(1 + n_j) ^ (1 - 2 δ)` is bounded, which is impossible for `δ < 1 / 2`. -/
theorem not_bounded_sum_div (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) {n : ℕ → ℕ} (hn : ∀ j, j ≤ n j)
    (hmono : ∀ j, n j ≤ n (j + 1)) (J : ℕ) (M : ℝ)
    (hM : ∀ k, ∑ j ∈ Finset.range k, ((n (J + j + 1) : ℝ) - n (J + j)) *
      (1 + (n (J + j) : ℝ)) ^ (-(2 * δ)) ≤ M) : False := by
  -- the concavity of `u ↦ u ^ (1 - 2 δ)`
  have h1 : ∀ j, (1 + (n (j + 1) : ℝ)) ^ (1 - 2 * δ) ≤ (1 + (n j : ℝ)) ^ (1 - 2 * δ) +
      ((n (j + 1) : ℝ) - n j) * (1 + (n j : ℝ)) ^ (-(2 * δ)) := by
    intro j
    have hu : (0 : ℝ) < 1 + n j := by positivity
    have hd : (0 : ℝ) ≤ (n (j + 1) : ℝ) - n j := by
      have : (n j : ℝ) ≤ n (j + 1) := by exact_mod_cast hmono j
      linarith
    have h2 : 1 + (n (j + 1) : ℝ) = (1 + n j) * (1 + ((n (j + 1) : ℝ) - n j) / (1 + n j)) := by
      field_simp
      ring
    have h3 : (1 + ((n (j + 1) : ℝ) - n j) / (1 + n j)) ^ (1 - 2 * δ) ≤
        1 + (1 - 2 * δ) * (((n (j + 1) : ℝ) - n j) / (1 + n j)) :=
      rpow_one_add_le_one_add_mul_self (by linarith [div_nonneg hd hu.le]) (by linarith)
        (by linarith)
    have h4 : (1 + (n j : ℝ)) ^ (1 - 2 * δ) = (1 + (n j : ℝ)) * (1 + (n j : ℝ)) ^ (-(2 * δ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hu, Real.rpow_one]
    have h5 : 0 ≤ (1 + (n j : ℝ)) ^ (-(2 * δ)) := by positivity
    have h6 : 0 ≤ ((n (j + 1) : ℝ) - n j) * (1 + (n j : ℝ)) ^ (-(2 * δ)) := by positivity
    calc (1 + (n (j + 1) : ℝ)) ^ (1 - 2 * δ)
        = (1 + (n j : ℝ)) ^ (1 - 2 * δ) *
            (1 + ((n (j + 1) : ℝ) - n j) / (1 + n j)) ^ (1 - 2 * δ) := by
          rw [h2, Real.mul_rpow hu.le (by positivity)]
      _ ≤ (1 + (n j : ℝ)) ^ (1 - 2 * δ) *
            (1 + (1 - 2 * δ) * (((n (j + 1) : ℝ) - n j) / (1 + n j))) := by gcongr
      _ = (1 + (n j : ℝ)) ^ (1 - 2 * δ) + (1 - 2 * δ) *
            (((n (j + 1) : ℝ) - n j) * (1 + (n j : ℝ)) ^ (-(2 * δ))) := by
          rw [h4]
          field_simp
      _ ≤ _ := by
          have h7 : (1 - 2 * δ) * (((n (j + 1) : ℝ) - n j) * (1 + (n j : ℝ)) ^ (-(2 * δ))) ≤
              1 * (((n (j + 1) : ℝ) - n j) * (1 + (n j : ℝ)) ^ (-(2 * δ))) :=
            mul_le_mul_of_nonneg_right (by linarith) h6
          linarith
  have h2 : ∀ k, (1 + (n (J + k) : ℝ)) ^ (1 - 2 * δ) ≤ (1 + (n J : ℝ)) ^ (1 - 2 * δ) +
      ∑ j ∈ Finset.range k, ((n (J + j + 1) : ℝ) - n (J + j)) *
        (1 + (n (J + j) : ℝ)) ^ (-(2 * δ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h3 := h1 (J + k)
      rw [show J + (k + 1) = J + k + 1 by ring]
      linarith
  -- the left-hand side tends to infinity
  have h3 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 - 2 * δ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk⟩ := (h3.eventually_gt_atTop ((1 + (n J : ℝ)) ^ (1 - 2 * δ) + M)).exists
  have h4 : (k : ℝ) ^ (1 - 2 * δ) ≤ (1 + (n (J + k) : ℝ)) ^ (1 - 2 * δ) := by
    have h5 : (k : ℝ) ≤ n (J + k) := by exact_mod_cast (Nat.le_add_left k J).trans (hn (J + k))
    exact Real.rpow_le_rpow (Nat.cast_nonneg k) (by linarith) (by linarith)
  linarith [h2 k, hM k]

namespace TrialSequence

variable (Q : TrialSequence μ ℱ X a δ R c C T₀)

/-- The `σ`-algebras `ℱ_{T_j}` form a filtration. -/
@[expose] noncomputable def trialFiltration : Filtration ℕ m0 where
  seq j := (Q.isStoppingTime_T j).measurableSpace
  mono' := monotone_nat_of_le_succ fun j ↦
    (Q.isStoppingTime_T j).measurableSpace_mono (Q.isStoppingTime_T (j + 1)) (Q.T_le_succ j)
  le' j := (Q.isStoppingTime_T j).measurableSpace_le

theorem trialFiltration_apply (j : ℕ) :
    Q.trialFiltration j = (Q.isStoppingTime_T j).measurableSpace := rfl

/-- `ℱ_{τ_j} ⊆ ℱ_{T_{j+1}}`. -/
theorem measurableSpace_τ_le (j : ℕ) : (Q.isStoppingTime_τ j).measurableSpace ≤
    (Q.isStoppingTime_T (j + 1)).measurableSpace :=
  (Q.isStoppingTime_τ j).measurableSpace_mono (Q.isStoppingTime_T (j + 1)) fun ω ↦
    (Q.τ_le_S j ω).trans (Q.S_le_T_succ j ω)

/-- The conditional Borel–Cantelli lemma for events `A_j ∈ ℱ_{T_{j+1}}`: almost surely, infinitely
many of them occur if and only if `∑_j ℙ(A_j | ℱ_{T_j}) = ∞`. -/
theorem ae_frequently_iff [IsProbabilityMeasure μ] {A : ℕ → Set Ω}
    (hA : ∀ j, MeasurableSet[(Q.isStoppingTime_T (j + 1)).measurableSpace] (A j)) :
    ∀ᵐ ω ∂μ, (∃ᶠ j in atTop, ω ∈ A j) ↔ Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
      (μ⟦A j | (Q.isStoppingTime_T j).measurableSpace⟧) ω) atTop atTop := by
  set B : ℕ → Set Ω := fun k ↦ Nat.casesOn k ∅ A with hB
  have hBm : ∀ k, MeasurableSet[Q.trialFiltration k] (B k) := by
    intro k
    cases k with
    | zero => exact @MeasurableSet.empty _ (Q.trialFiltration 0)
    | succ k => exact hA k
  filter_upwards [ae_mem_limsup_atTop_iff μ hBm] with ω hω
  rw [mem_limsup_iff_frequently_mem] at hω
  refine Iff.trans ?_ hω
  rw [frequently_atTop, frequently_atTop]
  constructor
  · intro h1 n
    obtain ⟨j, hj, hωj⟩ := h1 n
    exact ⟨j + 1, by omega, hωj⟩
  · intro h1 n
    obtain ⟨k, hk, hωk⟩ := h1 (n + 1)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact ⟨j, by omega, hωk⟩

/-- The success probability `ℙ(G_j | ℱ_{T_j})`. -/
@[expose] noncomputable def prob (j : ℕ) : Ω → ℝ :=
  μ⟦Q.G j | (Q.isStoppingTime_T j).measurableSpace⟧

theorem ae_prob_mem_Icc [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ, ∀ j, 0 ≤ Q.prob j ω ∧ Q.prob j ω ≤ 1 := by
  refine ae_all_iff.2 fun j ↦ ?_
  have h1 : ∀ᵐ ω ∂μ, 0 ≤ Q.prob j ω :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h2 := condExp_mono (μ := μ) (m := (Q.isStoppingTime_T j).measurableSpace)
    ((integrable_const (1 : ℝ)).indicator
      ((Q.isStoppingTime_τ j).measurableSpace_le _ (Q.measurableSet_G j))) (integrable_const 1)
    (Eventually.of_forall fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
  rw [condExp_const (Q.isStoppingTime_T j).measurableSpace_le] at h2
  filter_upwards [h1, h2] with ω hω1 hω2 using ⟨hω1, hω2⟩

theorem measurable_prob (j : ℕ) :
    Measurable[(Q.isStoppingTime_T j).measurableSpace] (Q.prob j) :=
  stronglyMeasurable_condExp.measurable

/-- The weight `(1 + T_j) ^ (-2 δ)`, which is set to `0` on `{T_j = ∞}`. -/
@[expose] noncomputable def weight (j : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if Q.T j ω = ⊤ then 0 else ENNReal.ofReal ((1 + ((Q.T j ω).toNat : ℝ)) ^ (-(2 * δ)))

theorem measurable_weight (j : ℕ) :
    Measurable[(Q.isStoppingTime_T j).measurableSpace] (Q.weight j) :=
  (measurable_of_countable fun n : ℕ∞ ↦
    if n = ⊤ then (0 : ℝ≥0∞) else ENNReal.ofReal ((1 + (n.toNat : ℝ)) ^ (-(2 * δ)))).comp
      (measurable_self_of_isStoppingTime (Q.isStoppingTime_T j))

/-- By (41), `(1 + T_j) ^ (-2 δ) ≤ ℙ(G_j | ℱ_{T_j})² / c² ≤ ℙ(G_j | ℱ_{T_j}) / c²`. -/
theorem ae_weight_le [IsProbabilityMeasure μ] (hc : 0 < c) :
    ∀ᵐ ω ∂μ, ∀ j, Q.T j ω < ⊤ →
      (1 + ((Q.T j ω).toNat : ℝ)) ^ (-(2 * δ)) ≤ 1 / c ^ 2 * Q.prob j ω := by
  filter_upwards [Q.ae_prob_mem_Icc, ae_all_iff.2 Q.le_prob] with ω hω1 hω2 j hj
  obtain ⟨h1, h2⟩ := hω1 j
  have h3 : c * (1 + ((Q.T j ω).toNat : ℝ)) ^ (-δ) ≤ Q.prob j ω := hω2 j hj
  have hu : (0 : ℝ) < 1 + ((Q.T j ω).toNat : ℝ) := by positivity
  have h4 : (1 + ((Q.T j ω).toNat : ℝ)) ^ (-(2 * δ)) =
      ((1 + ((Q.T j ω).toNat : ℝ)) ^ (-δ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    congr 1
    push_cast
    ring
  have h5 : 0 ≤ (1 + ((Q.T j ω).toNat : ℝ)) ^ (-δ) := by positivity
  have h6 := pow_le_pow_left₀ (by positivity) h3 2
  rw [h4, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  calc ((1 + ((Q.T j ω).toNat : ℝ)) ^ (-δ)) ^ 2 * c ^ 2 =
        (c * (1 + ((Q.T j ω).toNat : ℝ)) ^ (-δ)) ^ 2 := by ring
    _ ≤ Q.prob j ω ^ 2 := h6
    _ ≤ Q.prob j ω := by nlinarith

/-- The event `{j ≤ ν_m} = {∑_{i < j} ℙ(G_i | ℱ_{T_i}) ≤ m}`. -/
@[expose] noncomputable def beforeLevel (m : ℕ) (j : ℕ) : Set Ω :=
  {ω | ∑ i ∈ Finset.range j, Q.prob i ω ≤ m}

/-- `{j ≤ ν_m} ∈ ℱ_{T_j}`. -/
theorem measurableSet_beforeLevel (m j : ℕ) :
    MeasurableSet[(Q.isStoppingTime_T j).measurableSpace] (Q.beforeLevel m j) := by
  refine measurableSet_le (Finset.measurable_fun_sum _ fun i hi ↦ ?_) measurable_const
  exact (Q.measurable_prob i).mono (Q.trialFiltration.mono (Finset.mem_range.1 hi).le) le_rfl

/-- `∑_j 𝔼(𝟙{j ≤ ν_m} ℙ(G_j | ℱ_{T_j})) ≤ m + 1`. -/
theorem tsum_lintegral_prob_le [IsProbabilityMeasure μ] (m : ℕ) :
    ∑' j, ∫⁻ ω, (Q.beforeLevel m j).indicator (fun ω ↦ ENNReal.ofReal (Q.prob j ω)) ω ∂μ ≤
      ENNReal.ofReal (m + 1) := by
  have hm : ∀ j, Measurable ((Q.beforeLevel m j).indicator fun ω ↦ ENNReal.ofReal (Q.prob j ω)) :=
    fun j ↦ ((Q.measurable_prob j).mono (Q.isStoppingTime_T j).measurableSpace_le
      le_rfl).ennreal_ofReal.indicator ((Q.isStoppingTime_T j).measurableSpace_le _
        (Q.measurableSet_beforeLevel m j))
  rw [← lintegral_tsum fun j ↦ (hm j).aemeasurable]
  calc ∫⁻ ω, ∑' j, (Q.beforeLevel m j).indicator (fun ω ↦ ENNReal.ofReal (Q.prob j ω)) ω ∂μ
      ≤ ∫⁻ _, ENNReal.ofReal (m + 1) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [Q.ae_prob_mem_Icc] with ω hω
        refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
        have h1 : ∀ j, (Q.beforeLevel m j).indicator (fun ω ↦ ENNReal.ofReal (Q.prob j ω)) ω =
            ENNReal.ofReal (if ∑ i ∈ Finset.range j, Q.prob i ω ≤ m then Q.prob j ω else 0) := by
          intro j
          by_cases h2 : ω ∈ Q.beforeLevel m j
          · rw [Set.indicator_of_mem h2,
              if_pos (show ∑ i ∈ Finset.range j, Q.prob i ω ≤ m from h2)]
          · rw [Set.indicator_of_notMem h2,
              if_neg (show ¬∑ i ∈ Finset.range j, Q.prob i ω ≤ m from h2), ENNReal.ofReal_zero]
        simp_rw [h1]
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by
          split_ifs
          · exact (hω j).1
          · exact le_rfl]
        exact ENNReal.ofReal_le_ofReal
          (sum_ite_le (fun j ↦ (hω j).1) (fun j ↦ (hω j).2) (Nat.cast_nonneg m) n)
    _ = ENNReal.ofReal (m + 1) := by simp

/-- The normalised durations of the trials: `𝔼(𝟙{j ≤ ν_m} (τ_j - T_j) / (1 + T_j) ^ (2 δ))` is at
most a constant times `𝔼(𝟙{j ≤ ν_m} ℙ(G_j | ℱ_{T_j}))`, by (42) and (41). -/
theorem lintegral_trial_le [IsProbabilityMeasure μ] (hc : 0 < c) (hC : 0 < C) (m j : ℕ) :
    ∫⁻ ω, (Q.beforeLevel m j).indicator (Q.weight j) ω *
        ((Q.τ j ω - Q.T j ω : ℕ∞) : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (C * (1 / c ^ 2 + 1)) *
        ∫⁻ ω, (Q.beforeLevel m j).indicator (fun ω ↦ ENNReal.ofReal (Q.prob j ω)) ω ∂μ := by
  have hT := Q.isStoppingTime_T j
  have hg : Measurable[hT.measurableSpace] ((Q.beforeLevel m j).indicator (Q.weight j)) :=
    (Q.measurable_weight j).indicator (Q.measurableSet_beforeLevel m j)
  have hf : Measurable fun ω ↦ ((Q.τ j ω - Q.T j ω : ℕ∞) : ℝ≥0∞) :=
    measurable_from_top.comp (measurable_sub_of_isStoppingTime (Q.isStoppingTime_τ j) hT)
  rw [← lintegral_mul_condLExp hT.measurableSpace_le hg hf, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [Q.duration_le j, Q.ae_weight_le hc, Q.ae_prob_mem_Icc] with ω hω1 hω2 hω3
  by_cases h1 : ω ∈ Q.beforeLevel m j
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1]
    by_cases h2 : Q.T j ω = ⊤
    · simp [weight, h2]
    · have h3 := hω1 (lt_top_iff_ne_top.2 h2)
      have h4 := hω2 j (lt_top_iff_ne_top.2 h2)
      have hu : (0 : ℝ) < 1 + ((Q.T j ω).toNat : ℝ) := by positivity
      have hP := (hω3 j).1
      have h5 : (1 + ((Q.T j ω).toNat : ℝ)) ^ (-(2 * δ)) *
          (1 + ((Q.T j ω).toNat : ℝ)) ^ (2 * δ) = 1 := by
        rw [← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero]
      have h6 : 0 ≤ (1 + ((Q.T j ω).toNat : ℝ)) ^ (-(2 * δ)) := by positivity
      simp only [weight, h2, if_false]
      refine (mul_le_mul_right h3 _).trans ?_
      rw [← ENNReal.ofReal_mul h6, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      change _ * (C * (1 + (1 + ((Q.T j ω).toNat : ℝ)) ^ (2 * δ) * Q.prob j ω)) ≤ _
      calc (1 + ((Q.T j ω).toNat : ℝ)) ^ (-(2 * δ)) *
            (C * (1 + (1 + ((Q.T j ω).toNat : ℝ)) ^ (2 * δ) * Q.prob j ω))
          = C * ((1 + ((Q.T j ω).toNat : ℝ)) ^ (-(2 * δ)) +
              (1 + ((Q.T j ω).toNat : ℝ)) ^ (-(2 * δ)) *
                (1 + ((Q.T j ω).toNat : ℝ)) ^ (2 * δ) * Q.prob j ω) := by ring
        _ = C * ((1 + ((Q.T j ω).toNat : ℝ)) ^ (-(2 * δ)) + Q.prob j ω) := by rw [h5, one_mul]
        _ ≤ C * (1 / c ^ 2 * Q.prob j ω + Q.prob j ω) := by gcongr
        _ = C * (1 / c ^ 2 + 1) * Q.prob j ω := by ring
  · rw [Set.indicator_of_notMem h1, zero_mul]
    exact bot_le

/-- The normalised waiting times: `𝔼(𝟙{j ≤ ν_m} (T_{j+1} - S_j) / (1 + T_j) ^ (2 δ))` is at most a
constant times `𝔼(𝟙{j ≤ ν_m} ℙ(G_j | ℱ_{T_j}))`, by (43) and (41). -/
theorem lintegral_wait_le [IsProbabilityMeasure μ] (hX : Adapted ℱ X) (hc : 0 < c) {C₃ : ℝ≥0}
    (h3 : SojournBound μ hX a C₃) (m j : ℕ) :
    ∫⁻ ω, (Q.beforeLevel m j).indicator (Q.weight j) ω *
        ((Q.T (j + 1) ω - Q.S j ω : ℕ∞) : ℝ≥0∞) ∂μ ≤
      C₃ * ENNReal.ofReal (1 / c ^ 2) *
        ∫⁻ ω, (Q.beforeLevel m j).indicator (fun ω ↦ ENNReal.ofReal (Q.prob j ω)) ω ∂μ := by
  have hS := Q.isStoppingTime_S hX j
  have hTS : (Q.isStoppingTime_T j).measurableSpace ≤ hS.measurableSpace :=
    (Q.isStoppingTime_T j).measurableSpace_mono hS fun ω ↦ (Q.T_le_τ j ω).trans (Q.τ_le_S j ω)
  -- `T_{j+1} - S_j` vanishes on `{S_j = ∞}`
  set g : Ω → ℝ≥0∞ := (Q.beforeLevel m j ∩ {ω | Q.S j ω < ⊤}).indicator (Q.weight j) with hg'
  have hg : Measurable[hS.measurableSpace] g :=
    ((Q.measurable_weight j).mono hTS le_rfl).indicator
      ((hTS _ (Q.measurableSet_beforeLevel m j)).inter
        (measurable_self_of_isStoppingTime hS (MeasurableSet.of_discrete (s := Set.Iio ⊤))))
  have hf : Measurable fun ω ↦ ((Q.T (j + 1) ω - Q.S j ω : ℕ∞) : ℝ≥0∞) :=
    measurable_from_top.comp (measurable_sub_of_isStoppingTime (Q.isStoppingTime_T (j + 1)) hS)
  have h1 : ∀ ω, (Q.beforeLevel m j).indicator (Q.weight j) ω *
      ((Q.T (j + 1) ω - Q.S j ω : ℕ∞) : ℝ≥0∞) =
        g ω * ((Q.T (j + 1) ω - Q.S j ω : ℕ∞) : ℝ≥0∞) := by
    intro ω
    by_cases h2 : Q.S j ω < ⊤
    · by_cases h4 : ω ∈ Q.beforeLevel m j <;> simp [hg', h2, h4]
    · have h4 : Q.T (j + 1) ω - Q.S j ω = 0 :=
        tsub_eq_zero_of_le (by rw [not_lt_top_iff.1 h2]; exact le_top)
      rw [h4]
      simp
  simp_rw [h1]
  rw [← lintegral_mul_condLExp hS.measurableSpace_le hg hf, ← lintegral_const_mul' _ _
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_mono_ae ?_
  filter_upwards [Q.condLExp_wait_le hX h3 j, Q.ae_weight_le hc] with ω hω1 hω2
  by_cases h2 : ω ∈ Q.beforeLevel m j ∩ {ω | Q.S j ω < ⊤}
  · have h4 : Q.T j ω < ⊤ := ((Q.T_le_τ j ω).trans (Q.τ_le_S j ω)).trans_lt h2.2
    rw [hg', Set.indicator_of_mem h2, Set.indicator_of_mem h2.1]
    simp only [weight, h4.ne, if_false]
    calc ENNReal.ofReal ((1 + ((Q.T j ω).toNat : ℝ)) ^ (-(2 * δ))) * _
        ≤ ENNReal.ofReal (1 / c ^ 2 * Q.prob j ω) * C₃ :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (hω2 j h4)) (hω1 h2.2)
      _ = C₃ * ENNReal.ofReal (1 / c ^ 2) * ENNReal.ofReal (Q.prob j ω) := by
          rw [ENNReal.ofReal_mul (by positivity)]
          ring
  · rw [hg', Set.indicator_of_notMem h2, zero_mul]
    exact bot_le

/-- (46): almost surely `∑_{j ≤ ν_m} ((τ_j - T_j) + (T_{j+1} - S_j)) / (1 + T_j) ^ (2 δ) < ∞`. -/
theorem ae_tsum_lt_top [IsProbabilityMeasure μ] (hX : Adapted ℱ X) (hc : 0 < c) (hC : 0 < C)
    {C₃ : ℝ≥0} (h3 : SojournBound μ hX a C₃) (m : ℕ) :
    ∀ᵐ ω ∂μ, ∑' j, (Q.beforeLevel m j).indicator (Q.weight j) ω *
      (((Q.τ j ω - Q.T j ω : ℕ∞) : ℝ≥0∞) + ((Q.T (j + 1) ω - Q.S j ω : ℕ∞) : ℝ≥0∞)) < ⊤ := by
  have hw : ∀ j, Measurable ((Q.beforeLevel m j).indicator (Q.weight j)) := fun j ↦
    ((Q.measurable_weight j).mono (Q.isStoppingTime_T j).measurableSpace_le le_rfl).indicator
      ((Q.isStoppingTime_T j).measurableSpace_le _ (Q.measurableSet_beforeLevel m j))
  have h1m : ∀ j, Measurable fun ω ↦ ((Q.τ j ω - Q.T j ω : ℕ∞) : ℝ≥0∞) := fun j ↦
    measurable_from_top.comp
      (measurable_sub_of_isStoppingTime (Q.isStoppingTime_τ j) (Q.isStoppingTime_T j))
  have h2m : ∀ j, Measurable fun ω ↦ ((Q.T (j + 1) ω - Q.S j ω : ℕ∞) : ℝ≥0∞) := fun j ↦
    measurable_from_top.comp
      (measurable_sub_of_isStoppingTime (Q.isStoppingTime_T (j + 1)) (Q.isStoppingTime_S hX j))
  have hm : ∀ j, Measurable fun ω ↦ (Q.beforeLevel m j).indicator (Q.weight j) ω *
      (((Q.τ j ω - Q.T j ω : ℕ∞) : ℝ≥0∞) + ((Q.T (j + 1) ω - Q.S j ω : ℕ∞) : ℝ≥0∞)) := fun j ↦
    (hw j).mul ((h1m j).add (h2m j))
  refine MeasureTheory.ae_lt_top (Measurable.tsum hm) ?_
  rw [lintegral_tsum fun j ↦ (hm j).aemeasurable]
  set K : ℝ≥0∞ := ENNReal.ofReal (C * (1 / c ^ 2 + 1)) + C₃ * ENNReal.ofReal (1 / c ^ 2) with hK
  have hKtop : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top⟩
  have h4 : ∀ j, ∫⁻ ω, (Q.beforeLevel m j).indicator (Q.weight j) ω *
      (((Q.τ j ω - Q.T j ω : ℕ∞) : ℝ≥0∞) + ((Q.T (j + 1) ω - Q.S j ω : ℕ∞) : ℝ≥0∞)) ∂μ ≤
        K * ∫⁻ ω, (Q.beforeLevel m j).indicator (fun ω ↦ ENNReal.ofReal (Q.prob j ω)) ω ∂μ := by
    intro j
    have h5 : Measurable fun ω ↦ (Q.beforeLevel m j).indicator (Q.weight j) ω *
        ((Q.τ j ω - Q.T j ω : ℕ∞) : ℝ≥0∞) := (hw j).mul (h1m j)
    simp_rw [mul_add]
    rw [lintegral_add_left h5, hK, add_mul]
    exact add_le_add (Q.lintegral_trial_le hc hC m j) (Q.lintegral_wait_le hX hc h3 m j)
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hKtop (ENNReal.ofReal_ne_top (r := (m : ℝ) + 1))) ?_
  calc _ ≤ ∑' j, K * ∫⁻ ω, (Q.beforeLevel m j).indicator
        (fun ω ↦ ENNReal.ofReal (Q.prob j ω)) ω ∂μ := ENNReal.tsum_le_tsum h4
    _ = K * ∑' j, ∫⁻ ω, (Q.beforeLevel m j).indicator
        (fun ω ↦ ENNReal.ofReal (Q.prob j ω)) ω ∂μ := ENNReal.tsum_mul_left
    _ ≤ K * ENNReal.ofReal (m + 1) := by gcongr; exact Q.tsum_lintegral_prob_le m

/-- (45): if `∑_j ℙ(G_j | ℱ_{T_j}) < ∞`, then `S_j = τ_j` for all large `j`. -/
theorem ae_eventually_S_eq [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ, (∀ j, Q.T j ω < ⊤ ∧ Q.τ j ω < ⊤ ∧ Q.S j ω < ⊤) →
      ¬Tendsto (fun n ↦ ∑ j ∈ Finset.range n, Q.prob j ω) atTop atTop →
        ∀ᶠ j in atTop, Q.S j ω = Q.τ j ω := by
  filter_upwards [Q.ae_frequently_iff fun j ↦ Q.measurableSpace_τ_le j _ (Q.measurableSet_G j),
    ae_all_iff.2 Q.le_of_notMem_G] with ω hω1 hω2 hfin hsum
  -- by the conditional Borel–Cantelli lemma only finitely many `G_j` occur
  have h1 : ∀ᶠ j in atTop, ω ∉ Q.G j := by
    have h2 : ¬∃ᶠ j in atTop, ω ∈ Q.G j := fun h ↦ hsum (hω1.1 h)
    exact not_frequently.1 h2
  filter_upwards [h1] with j hj
  -- on `G_jᶜ` we have `X_{τ_j} ≤ a`
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hfin j).2.1.ne
  have h2 := hω2 j (hfin j).1 hj
  rw [valueAt_of_eq X hn.symm] at h2
  rw [← hn]
  exact firstAfter_eq_natCast hn.symm.le h2 fun t ht hτt ↦ by
    rw [← hn] at hτt
    exact absurd (by exact_mod_cast hτt : n ≤ t) (not_le.2 ht)

/-- **Step 3** of the proof of Theorem 1.2, (44): `∑_j ℙ(G_j | ℱ_{T_j}) = ∞` almost surely on
`{X_t ↛ ∞}`. -/
theorem ae_tendsto_sum [IsProbabilityMeasure μ] {c' C' : ℝ} (h : EscapeData μ ℱ X a δ R c' C' t₀)
    (hT₀ : 1 ≤ T₀) (hc : 0 < c) (hC : 0 < C) {C₃ : ℝ≥0} (h3 : SojournBound μ h.adapted a C₃) :
    ∀ᵐ ω ∂μ, ¬Tendsto (fun t ↦ X t ω) atTop atTop →
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n, Q.prob j ω) atTop atTop := by
  filter_upwards [Q.ae_lt_top h hT₀ h3, Q.ae_eventually_S_eq, Q.ae_prob_mem_Icc,
    ae_all_iff.2 (Q.ae_tsum_lt_top h.adapted hc hC h3)] with ω hω1 hω2 hω3 hω4 hωD
  have hfin := hω1 hωD
  by_contra hsum
  -- the sums are bounded by some `m`, so that `ν_m = ∞`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ n, ∑ j ∈ Finset.range n, Q.prob j ω ≤ m := by
    have hmono : Monotone fun n ↦ ∑ j ∈ Finset.range n, Q.prob j ω :=
      monotone_nat_of_le_succ fun n ↦ by
        rw [Finset.sum_range_succ]
        linarith [(hω3 n).1]
    rcases tendsto_atTop_of_monotone hmono with h4 | ⟨l, hl⟩
    · exact absurd h4 hsum
    · obtain ⟨m, hm⟩ := exists_nat_ge l
      exact ⟨m, fun n ↦ (hmono.ge_of_tendsto hl n).trans hm⟩
  -- the times `T_j` as natural numbers
  set n : ℕ → ℕ := fun j ↦ (Q.T j ω).toNat with hn
  have hTn : ∀ j, Q.T j ω = n j := fun j ↦ (ENat.natCast_toNat (hfin j).1.ne).symm
  have hnj : ∀ j, j ≤ n j := by
    intro j
    have h4 := Q.add_le_T j ω
    rw [hTn] at h4
    exact (Nat.le_add_left j T₀).trans (by exact_mod_cast h4)
  have hmono : ∀ j, n j ≤ n (j + 1) := by
    intro j
    have h4 := Q.T_le_succ j ω
    rw [hTn, hTn] at h4
    exact_mod_cast h4
  -- for large `j`, `T_{j+1} - T_j = (τ_j - T_j) + (T_{j+1} - S_j)`
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hω2 hfin hsum)
  have h5 := hω4 m
  refine not_bounded_sum_div h.delta_nonneg h.delta_lt hnj hmono J
    (∑' j, (Q.beforeLevel m j).indicator (Q.weight j) ω *
      (((Q.τ j ω - Q.T j ω : ℕ∞) : ℝ≥0∞) +
        ((Q.T (j + 1) ω - Q.S j ω : ℕ∞) : ℝ≥0∞))).toReal fun k ↦ ?_
  rw [← ENNReal.ofReal_le_iff_le_toReal h5.ne]
  have hterm : ∀ j, 0 ≤ ((n (J + j + 1) : ℝ) - n (J + j)) *
      (1 + (n (J + j) : ℝ)) ^ (-(2 * δ)) := by
    intro j
    have h6 : (n (J + j) : ℝ) ≤ n (J + j + 1) := by exact_mod_cast hmono (J + j)
    have h7 : 0 ≤ (n (J + j + 1) : ℝ) - n (J + j) := by linarith
    positivity
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hterm j]
  -- compare term by term with the series of (46)
  have hcomp : ∀ j, ENNReal.ofReal (((n (J + j + 1) : ℝ) - n (J + j)) *
      (1 + (n (J + j) : ℝ)) ^ (-(2 * δ))) ≤
        (Q.beforeLevel m (J + j)).indicator (Q.weight (J + j)) ω *
          (((Q.τ (J + j) ω - Q.T (J + j) ω : ℕ∞) : ℝ≥0∞) +
            ((Q.T (J + j + 1) ω - Q.S (J + j) ω : ℕ∞) : ℝ≥0∞)) := by
    intro j
    have hB : ω ∈ Q.beforeLevel m (J + j) := hm (J + j)
    have h6 : (n (J + j) : ℝ) ≤ n (J + j + 1) := by exact_mod_cast hmono (J + j)
    obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.1 (hfin (J + j)).2.1.ne
    have hSq : Q.S (J + j) ω = q := by rw [hJ (J + j) (Nat.le_add_right J j), hq]
    have h7 : n (J + j) ≤ q := by
      have h8 := Q.T_le_τ (J + j) ω
      rw [hTn, ← hq] at h8
      exact_mod_cast h8
    have h8 : q ≤ n (J + j + 1) := by
      have h9 := Q.S_le_T_succ (J + j) ω
      rw [hTn, hSq] at h9
      exact_mod_cast h9
    rw [Set.indicator_of_mem hB, hTn (J + j), hTn (J + j + 1), hSq, ← hq]
    have h9 : ((q : ℕ∞) - (n (J + j) : ℕ∞)) = ((q - n (J + j) : ℕ) : ℕ∞) := by push_cast; rfl
    have h10 : ((n (J + j + 1) : ℕ∞) - (q : ℕ∞)) = ((n (J + j + 1) - q : ℕ) : ℕ∞) := by
      push_cast
      rfl
    have h11 : Q.weight (J + j) ω = ENNReal.ofReal ((1 + (n (J + j) : ℝ)) ^ (-(2 * δ))) := by
      simp only [weight, (hfin (J + j)).1.ne, if_false, hn]
    rw [h9, h10, h11, mul_comm ((n (J + j + 1) : ℝ) - n (J + j)),
      ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right (le_of_eq ?_) _
    have h12 : (n (J + j + 1) : ℝ) - n (J + j) =
        ((q - n (J + j) + (n (J + j + 1) - q) : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub h7, Nat.cast_sub h8]
      ring
    rw [h12, ENNReal.ofReal_natCast]
    push_cast
    rfl
  calc ∑ j ∈ Finset.range k, ENNReal.ofReal (((n (J + j + 1) : ℝ) - n (J + j)) *
        (1 + (n (J + j) : ℝ)) ^ (-(2 * δ)))
      ≤ ∑ j ∈ Finset.range k, (Q.beforeLevel m (J + j)).indicator (Q.weight (J + j)) ω *
          (((Q.τ (J + j) ω - Q.T (J + j) ω : ℕ∞) : ℝ≥0∞) +
            ((Q.T (J + j + 1) ω - Q.S (J + j) ω : ℕ∞) : ℝ≥0∞)) :=
        Finset.sum_le_sum fun j _ ↦ hcomp j
    _ ≤ ∑' j, (Q.beforeLevel m (J + j)).indicator (Q.weight (J + j)) ω *
          (((Q.τ (J + j) ω - Q.T (J + j) ω : ℕ∞) : ℝ≥0∞) +
            ((Q.T (J + j + 1) ω - Q.S (J + j) ω : ℕ∞) : ℝ≥0∞)) :=
        ENNReal.sum_le_tsum _
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective J)
        fun j ↦ (Q.beforeLevel m j).indicator (Q.weight j) ω *
          (((Q.τ j ω - Q.T j ω : ℕ∞) : ℝ≥0∞) + ((Q.T (j + 1) ω - Q.S j ω : ℕ∞) : ℝ≥0∞))

end TrialSequence

end SpatioTemporalDrift
