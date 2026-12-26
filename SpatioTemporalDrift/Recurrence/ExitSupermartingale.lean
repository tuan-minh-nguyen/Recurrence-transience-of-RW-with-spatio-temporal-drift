module

public import Mathlib.Probability.Martingale.Basic
public import SpatioTemporalDrift.ConditionalBounds
public import SpatioTemporalDrift.Recurrence.ConcaveFunction
public import SpatioTemporalDrift.StoppingTimes

/-! # Lemma 2.2, Steps 1 and 2: the supermartingale and the exit time

We follow the proof of Lemma 2.2 of the manuscript for a process `x` that is observed from time `0`
and is adapted to an arbitrary filtration `𝒢`; the lemma itself concerns `x_k = X_{s+k}` and
`𝒢_k = ℱ_{s+k}`. Let `N` be `𝒢_0`-measurable, let `τ` be the first index `k` with `x_k < a` or
`x_k > N`, and let `E ∈ 𝒢_0` be an event on which `N ≤ M`, such as `{N ≤ m}`.

* Step 1, `supermartingale_exitZ`: the process `Z_k = 𝟙_E h_N(x_{k ∧ τ})` is a bounded
  supermartingale.
* Step 2, `condLExp_exitIndex_le`: the process `U_k = 𝟙_E g_N(N + L) - Z_k` satisfies (17), and
  therefore `𝔼(τ | 𝒢_0) ≤ 2 e ^ (4C) (M + L)² / B` on `E`. -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  {x : ℕ → Ω → ℝ} {a B K₀ c θ C M : ℝ} {L : ℝ → ℝ} {N : Ω → ℝ} {A E : Set Ω}

/-- The first index `k ≥ 0` with `x_k < a` or `x_k > N`. -/
@[expose] noncomputable def exitIndex (x : ℕ → Ω → ℝ) (a : ℝ) (N : Ω → ℝ) : Ω → ℕ∞ :=
  firstAfter (fun k ↦ {ω | x k ω < a ∨ N ω < x k ω}) fun _ ↦ 0

theorem mem_Icc_of_lt_exitIndex {k : ℕ} {ω : Ω} (h : (k : ℕ∞) < exitIndex x a N ω) :
    x k ω ∈ Set.Icc a (N ω) := by
  have h1 := lt_firstAfter_iff.1 h k le_rfl bot_le
  simp only [Set.mem_ofPred_eq, not_or, not_lt] at h1
  exact h1

theorem isStoppingTime_exitIndex (hx : Adapted 𝒢 x) (a : ℝ) (hN : Measurable[𝒢 0] N) :
    IsStoppingTime 𝒢 (exitIndex x a N) :=
  isStoppingTime_firstAfter fun t ↦ by
    have h1 : {ω : Ω | (0 : ℕ∞) ≤ t} = Set.univ := by simp
    rw [h1, Set.univ_inter]
    exact (measurableSet_lt (hx t) measurable_const).union
      (measurableSet_lt (hN.mono (𝒢.mono (Nat.zero_le t)) le_rfl) (hx t))

/-- The hypotheses of Lemma 2.2 on an event `A ∈ 𝒢_0`, for a process observed from time `0`. The
constant `L (B / 2)` is the truncation level of (8), and `C` is the constant of (10). -/
structure ExitHypotheses (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (x : ℕ → Ω → ℝ) (a B K₀ : ℝ)
    (L : ℝ → ℝ) (c θ C : ℝ) (N : Ω → ℝ) (A : Set Ω) : Prop where
  bounds : HasMomentBounds μ 𝒢 x a B K₀ L
  a_pos : 0 < a
  B_pos : 0 < B
  c_pos : 0 < c
  neg_one_lt : -1 < θ
  nonpos : θ ≤ 0
  one_le_L : 1 ≤ L (B / 2)
  C_eq : C = 8 * c / ((1 + θ) * (1 + L (B / 2) / a) ^ θ * B)
  measurable_N : Measurable[𝒢 0] N
  measurableSet : MeasurableSet[𝒢 0] A
  L_le_N : ∀ ω ∈ A, L (B / 2) ≤ N ω
  log_two : ∀ ω ∈ A, C * (L (B / 2) / N ω) ^ (1 + θ) ≤ Real.log 2
  drift : ∀ k : ℕ, ∀ᵐ ω ∂μ, ω ∈ A → (k : ℕ∞) < exitIndex x a N ω →
    (μ[increment x k | 𝒢 k]) ω ≤ c * x k ω ^ θ * N ω ^ (-(1 + θ))

/-- The process `Z_k = 𝟙_E h_N(x_{k ∧ τ})` of Step 1, with truncation level `ℓ`. -/
noncomputable def exitZ (C θ ℓ : ℝ) (x : ℕ → Ω → ℝ) (a : ℝ) (N : Ω → ℝ) (E : Set Ω) (k : ℕ) :
    Ω → ℝ :=
  E.indicator fun ω ↦ truncFn C θ ℓ (N ω) (stopAt x (exitIndex x a N) k ω)

/-- The process `U_k = 𝟙_E g_N(N + L) - Z_k` of Step 2. -/
noncomputable def exitU (C θ ℓ : ℝ) (x : ℕ → Ω → ℝ) (a : ℝ) (N : Ω → ℝ) (E : Set Ω) (k : ℕ) :
    Ω → ℝ :=
  fun ω ↦ E.indicator (fun ω ↦ concaveFn C θ (N ω) (N ω + ℓ)) ω - exitZ C θ ℓ x a N E k ω

section Pathwise

variable {ℓ : ℝ} {k : ℕ} {ω : Ω}

theorem exitZ_of_notMem (hω : ω ∉ E) : exitZ C θ ℓ x a N E k ω = 0 :=
  Set.indicator_of_notMem hω _

theorem exitZ_of_mem (hω : ω ∈ E) :
    exitZ C θ ℓ x a N E k ω = truncFn C θ ℓ (N ω) (stopAt x (exitIndex x a N) k ω) :=
  Set.indicator_of_mem hω _

/-- Before the exit time the process `Z` equals `h_N(x_k)`. -/
theorem exitZ_of_lt (hω : ω ∈ E) (h : (k : ℕ∞) < exitIndex x a N ω) :
    exitZ C θ ℓ x a N E k ω = truncFn C θ ℓ (N ω) (x k ω) := by
  rw [exitZ_of_mem hω, stopAt_of_le h.le]

theorem exitZ_succ_of_lt (hω : ω ∈ E) (h : (k : ℕ∞) < exitIndex x a N ω) :
    exitZ C θ ℓ x a N E (k + 1) ω = truncFn C θ ℓ (N ω) (x (k + 1) ω) := by
  rw [exitZ_of_mem hω, stopAt_succ_of_lt h]

/-- The process `Z` does not change outside `E ∩ {k < τ}`. -/
theorem exitZ_succ_eq (h : ¬(ω ∈ E ∧ (k : ℕ∞) < exitIndex x a N ω)) :
    exitZ C θ ℓ x a N E (k + 1) ω = exitZ C θ ℓ x a N E k ω := by
  by_cases hω : ω ∈ E
  · rw [exitZ_of_mem hω, exitZ_of_mem hω, stopAt_succ_of_ge (not_lt.1 fun h' ↦ h ⟨hω, h'⟩)]
  · rw [exitZ_of_notMem hω, exitZ_of_notMem hω]

end Pathwise

namespace ExitHypotheses

variable (h : ExitHypotheses μ 𝒢 x a B K₀ L c θ C N A)

include h

theorem C_pos : 0 < C := by
  have h1 : 0 < 1 + θ := by linarith [h.neg_one_lt]
  have h2 : 0 < (1 + L (B / 2) / a) ^ θ :=
    Real.rpow_pos_of_pos
      (by linarith [div_pos (by linarith [h.one_le_L] : 0 < L (B / 2)) h.a_pos]) θ
  rw [h.C_eq]
  have := h.c_pos
  have := h.B_pos
  positivity

theorem N_pos {ω : Ω} (hω : ω ∈ A) : 0 < N ω := by
  linarith [h.L_le_N ω hω, h.one_le_L]

theorem isStoppingTime : IsStoppingTime 𝒢 (exitIndex x a N) :=
  isStoppingTime_exitIndex h.bounds.adapted a h.measurable_N

theorem stopAt_nonneg (k : ℕ) (ω : Ω) : 0 ≤ stopAt x (exitIndex x a N) k ω :=
  h.bounds.nonneg _ ω

variable (hE : MeasurableSet[𝒢 0] E) (hEA : E ⊆ A) (hM : ∀ ω ∈ E, N ω ≤ M) (hM0 : 0 ≤ M)

include hEA in
theorem exitZ_nonneg (k : ℕ) (ω : Ω) : 0 ≤ exitZ C θ (L (B / 2)) x a N E k ω :=
  Set.indicator_nonneg (fun ω hω ↦ truncFn_nonneg C h.neg_one_lt (h.N_pos (hEA hω))
    (by linarith [h.one_le_L]) (h.stopAt_nonneg k ω)) ω

include hEA in
theorem exitU_nonneg (k : ℕ) (ω : Ω) : 0 ≤ exitU C θ (L (B / 2)) x a N E k ω := by
  unfold exitU
  by_cases hω : ω ∈ E
  · rw [Set.indicator_of_mem hω, exitZ_of_mem hω, sub_nonneg]
    exact truncFn_le_concaveFn_add C h.neg_one_lt (h.N_pos (hEA hω)) _
  · rw [Set.indicator_of_notMem hω, exitZ_of_notMem hω, sub_zero]

include hEA hM hM0 in
/-- `𝟙_E g_N(N + L) ≤ M + L`. -/
theorem indicator_concaveFn_le (ω : Ω) :
    E.indicator (fun ω ↦ concaveFn C θ (N ω) (N ω + L (B / 2))) ω ≤ M + L (B / 2) := by
  have h1 := h.one_le_L
  by_cases hω : ω ∈ E
  · rw [Set.indicator_of_mem hω]
    have h2 := h.N_pos (hEA hω)
    have h3 := concaveFn_le_self h.C_pos.le h.neg_one_lt h2
      (by linarith : 0 ≤ N ω + L (B / 2)) (θ := θ)
    linarith [hM ω hω]
  · rw [Set.indicator_of_notMem hω]
    linarith

include hEA hM hM0 in
theorem exitZ_le (k : ℕ) (ω : Ω) : exitZ C θ (L (B / 2)) x a N E k ω ≤ M + L (B / 2) := by
  have h1 := h.exitU_nonneg hEA k ω
  have h2 := h.indicator_concaveFn_le hEA hM hM0 ω
  unfold exitU at h1
  linarith

include hEA hM hM0 in
theorem exitU_le (k : ℕ) (ω : Ω) : exitU C θ (L (B / 2)) x a N E k ω ≤ M + L (B / 2) := by
  have h1 := h.exitZ_nonneg hEA k ω
  have h2 := h.indicator_concaveFn_le hEA hM hM0 ω
  unfold exitU
  linarith

include hE in
theorem measurable_exitZ (k : ℕ) : Measurable[𝒢 k] (exitZ C θ (L (B / 2)) x a N E k) :=
  (measurable_truncFn C h.neg_one_lt _ (h.measurable_N.mono (𝒢.mono (Nat.zero_le k)) le_rfl)
    (measurable_stopAt h.bounds.adapted h.isStoppingTime k)).indicator
      (𝒢.mono (Nat.zero_le k) _ hE)

include hE in
theorem measurable_exitU (k : ℕ) : Measurable[𝒢 k] (exitU C θ (L (B / 2)) x a N E k) := by
  have h1 : Measurable[𝒢 k] N := h.measurable_N.mono (𝒢.mono (Nat.zero_le k)) le_rfl
  exact ((measurable_concaveFn C h.neg_one_lt h1 (h1.add_const _)).indicator
    (𝒢.mono (Nat.zero_le k) _ hE)).sub (h.measurable_exitZ hE k)

include hE hEA hM hM0 in
theorem integrable_exitZ [IsProbabilityMeasure μ] (k : ℕ) :
    Integrable (exitZ C θ (L (B / 2)) x a N E k) μ := by
  refine (integrable_const (M + L (B / 2))).mono'
    ((h.measurable_exitZ hE k).mono (𝒢.le k) le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (h.exitZ_nonneg hEA k ω)]
  exact h.exitZ_le hEA hM hM0 k ω

include hE in
/-- The event `E ∩ {k < τ}`. -/
theorem measurableSet_inter_lt (k : ℕ) :
    MeasurableSet[𝒢 k] (E ∩ {ω | (k : ℕ∞) < exitIndex x a N ω}) :=
  (𝒢.mono (Nat.zero_le k) _ hE).inter (h.isStoppingTime.measurableSet_gt k)

include hEA in
/-- Inequality (15) on `E ∩ {k < τ}`. -/
theorem exitZ_succ_le {k : ℕ} {ω : Ω} (hω : ω ∈ E) (hk : (k : ℕ∞) < exitIndex x a N ω) :
    exitZ C θ (L (B / 2)) x a N E (k + 1) ω ≤ exitZ C θ (L (B / 2)) x a N E k ω +
      concaveDeriv C θ (N ω) (x k ω) * increment x k ω +
      -(1 / 2 * |concaveDeriv2 C θ (N ω) (x k ω + L (B / 2))|) * truncSq x (L (B / 2)) k ω := by
  rw [exitZ_of_lt hω hk, exitZ_succ_of_lt hω hk]
  have h1 := mem_Icc_of_lt_exitIndex hk
  refine truncFn_le h.C_pos.le h.neg_one_lt h.nonpos (h.N_pos (hEA hω))
    (by linarith [h.one_le_L]) (h.a_pos.trans_le h1.1) h1.2 (h.bounds.nonneg _ ω) ⟨fun h2 ↦ ?_,
      fun h2 ↦ ?_⟩
  · exact Set.indicator_of_mem (show ω ∈ {ω | |increment x k ω| ≤ L (B / 2)} from h2) _
  · exact Set.indicator_of_notMem
      (show ω ∉ {ω | |increment x k ω| ≤ L (B / 2)} from not_le.2 h2) _

include hE hEA hM hM0 in
/-- The conditional mean of the increment of `Z` is nonpositive on `E ∩ {k < τ}`. -/
theorem condExp_exitZ_succ_le_of_lt [IsProbabilityMeasure μ] (k : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ E ∩ {ω | (k : ℕ∞) < exitIndex x a N ω} →
      (μ[exitZ C θ (L (B / 2)) x a N E (k + 1) | 𝒢 k]) ω ≤ exitZ C θ (L (B / 2)) x a N E k ω := by
  have hL := h.one_le_L
  have hNk : Measurable[𝒢 k] N := h.measurable_N.mono (𝒢.mono (Nat.zero_le k)) le_rfl
  have hS := h.measurableSet_inter_lt hE k
  have hSm := 𝒢.le k _ hS
  have hp : Measurable[𝒢 k] fun ω ↦ concaveDeriv C θ (N ω) (x k ω) :=
    measurable_concaveDeriv C θ hNk (h.bounds.adapted k)
  have hq : Measurable[𝒢 k] fun ω ↦
      -(1 / 2 * |concaveDeriv2 C θ (N ω) (x k ω + L (B / 2))|) :=
    ((continuous_abs.measurable.comp (measurable_concaveDeriv2 C θ hNk
      ((h.bounds.adapted k).add_const _))).const_mul _).neg
  refine condExp_le_of_le_linear (𝒢.le k) hS (h.measurable_exitZ hE k).stronglyMeasurable
    hp.stronglyMeasurable hq.stronglyMeasurable (h.bounds.integrable_increment k)
    (h.bounds.integrable_truncSq (L (B / 2)) k) (h.integrable_exitZ hE hEA hM hM0 (k + 1))
    (h.integrable_exitZ hE hEA hM hM0 k).integrableOn ?_ ?_
    (Eventually.of_forall fun ω hω ↦ h.exitZ_succ_le hEA hω.1 hω.2) ?_
  · -- `g_N'` is bounded by `1`
    refine ((h.bounds.integrable_increment k).norm.integrableOn).mono'
      ((hp.mono (𝒢.le k) le_rfl).mul
        (measurable_increment h.bounds.adapted k)).aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' hSm).2 (Eventually.of_forall fun ω hω ↦ ?_)
    have h1 := mem_Icc_of_lt_exitIndex hω.2
    have h2 := (concaveDeriv_pos C θ (N ω) (x k ω)).le
    have h3 := concaveDeriv_le_one (θ := θ) h.C_pos.le (h.N_pos (hEA hω.1)).le
      (h.bounds.nonneg k ω)
    rw [norm_mul, Real.norm_of_nonneg h2]
    exact mul_le_of_le_one_left (norm_nonneg _) h3
  · -- `|g_N''(x + L)|` is bounded by `C (1 + θ)`
    refine (((h.bounds.integrable_truncSq (L (B / 2)) k).const_mul
      (C * (1 + θ))).integrableOn).mono' ((hq.mono (𝒢.le k) le_rfl).mul
        (measurable_truncSq h.bounds.adapted _ k)).aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' hSm).2 (Eventually.of_forall fun ω hω ↦ ?_)
    have h2 := abs_concaveDeriv2_le h.C_pos.le h.neg_one_lt h.nonpos
      (hL.trans (h.L_le_N ω (hEA hω.1)))
      (by linarith [h.bounds.nonneg k ω] : 1 ≤ x k ω + L (B / 2))
    have h3 := truncSq_nonneg x (L (B / 2)) k ω
    have h4 := abs_nonneg (concaveDeriv2 C θ (N ω) (x k ω + L (B / 2)))
    rw [norm_mul, Real.norm_of_nonneg h3, norm_neg, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) h3
  · -- the choice of `C`
    filter_upwards [h.drift k, h.bounds.le_condExp_truncSq (half_pos h.B_pos) k]
      with ω hω1 hω2 hω
    have h1 := mem_Icc_of_lt_exitIndex hω.2
    have h2 : B / 2 ≤ (μ[truncSq x (L (B / 2)) k | 𝒢 k]) ω := by linarith [hω2 h1.1]
    have h3 := concaveDeriv_mul_add_le h.a_pos h.B_pos h.c_pos h.neg_one_lt h.nonpos
      (h.N_pos (hEA hω.1)) (by linarith : 0 ≤ L (B / 2)) h.C_eq (h.log_two ω (hEA hω.1)) h1.1
      (hω1 (hEA hω.1) hω.2) h2
    linarith

include hE hEA hM hM0 in
/-- **Step 1** of the proof of Lemma 2.2: `(Z_k)` is a bounded supermartingale. -/
theorem supermartingale_exitZ [IsProbabilityMeasure μ] :
    Supermartingale (exitZ C θ (L (B / 2)) x a N E) 𝒢 μ := by
  refine supermartingale_nat (fun k ↦ (h.measurable_exitZ hE k).stronglyMeasurable)
    (h.integrable_exitZ hE hEA hM hM0) fun k ↦ ?_
  have hS := h.measurableSet_inter_lt hE k
  -- outside `E ∩ {k < τ}` the process does not change
  have h2 := condExp_eq_of_eq_on (𝒢.le k) hS.compl (h.integrable_exitZ hE hEA hM hM0 (k + 1))
    (h.integrable_exitZ hE hEA hM hM0 k) (h.measurable_exitZ hE k).stronglyMeasurable
    fun ω hω ↦ exitZ_succ_eq hω
  filter_upwards [h.condExp_exitZ_succ_le_of_lt hE hEA hM hM0 k, h2] with ω hω1 hω2
  by_cases hω : ω ∈ E ∩ {ω | (k : ℕ∞) < exitIndex x a N ω}
  · exact hω1 hω
  · exact (hω2 hω).le

/-! ### Step 2 -/

include hEA in
/-- By the mean value theorem, `(Z_{k+1} - Z_k)² ≥ e ^ (-4C) Δ² 𝟙{|Δ| ≤ L}` on `E ∩ {k < τ}`. -/
theorem exp_mul_truncSq_le {k : ℕ} {ω : Ω} (hω : ω ∈ E) (hk : (k : ℕ∞) < exitIndex x a N ω) :
    Real.exp (-(4 * C)) * truncSq x (L (B / 2)) k ω ≤
      (exitZ C θ (L (B / 2)) x a N E (k + 1) ω - exitZ C θ (L (B / 2)) x a N E k ω) ^ 2 := by
  have hL := h.one_le_L
  by_cases hΔ : |increment x k ω| ≤ L (B / 2)
  · have h1 := mem_Icc_of_lt_exitIndex hk
    have h2 : x (k + 1) ω = x k ω + increment x k ω := by simp [increment]
    have h3 : x (k + 1) ω ≤ N ω + L (B / 2) := by
      rw [h2]
      linarith [le_abs_self (increment x k ω), h1.2]
    have h4 : x k ω ≤ N ω + L (B / 2) := by linarith [h1.2]
    have h5 := exp_mul_abs_sub_le (θ := θ) h.C_pos.le h.neg_one_lt h.nonpos (h.N_pos (hEA hω))
      (h.L_le_N ω (hEA hω)) (h.bounds.nonneg k ω) h4 (h.bounds.nonneg (k + 1) ω) h3
    have h6 : truncSq x (L (B / 2)) k ω = increment x k ω ^ 2 :=
      Set.indicator_of_mem (show ω ∈ {ω | |increment x k ω| ≤ L (B / 2)} from hΔ) _
    rw [exitZ_of_lt hω hk, exitZ_succ_of_lt hω hk, truncFn_of_le h3, truncFn_of_le h4, h6,
      ← sq_abs (concaveFn C θ (N ω) (x (k + 1) ω) - concaveFn C θ (N ω) (x k ω))]
    have h7 : Real.exp (-(4 * C)) * increment x k ω ^ 2 =
        (Real.exp (-(2 * C)) * |x (k + 1) ω - x k ω|) ^ 2 := by
      rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [h7]
    exact pow_le_pow_left₀ (by positivity) h5 2
  · have h6 : truncSq x (L (B / 2)) k ω = 0 :=
      Set.indicator_of_notMem (show ω ∉ {ω | |increment x k ω| ≤ L (B / 2)} from hΔ) _
    rw [h6, mul_zero]
    positivity

include hE hEA hM hM0 in
theorem integrable_exitU_sq [IsProbabilityMeasure μ] (k : ℕ) :
    Integrable (fun ω ↦ exitU C θ (L (B / 2)) x a N E k ω ^ 2) μ := by
  refine (integrable_const ((M + L (B / 2)) ^ 2)).mono'
    (((h.measurable_exitU hE k).mono (𝒢.le k) le_rfl).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (h.exitU_nonneg hEA k ω) (h.exitU_le hEA hM hM0 k ω) 2

include hE hEA hM hM0 in
/-- Inequality (17) of the manuscript. -/
theorem sq_add_le_condExp_exitU_sq [IsProbabilityMeasure μ] (k : ℕ) :
    ∀ᵐ ω ∂μ, exitU C θ (L (B / 2)) x a N E k ω ^ 2 + B / 2 * Real.exp (-(4 * C)) *
        (E ∩ {ω | (k : ℕ∞) < exitIndex x a N ω}).indicator (fun _ ↦ (1 : ℝ)) ω ≤
      (μ[fun ω ↦ exitU C θ (L (B / 2)) x a N E (k + 1) ω ^ 2 | 𝒢 k]) ω := by
  have hS := h.measurableSet_inter_lt hE k
  have hUk := h.measurable_exitU hE k
  have hZ := h.integrable_exitZ hE hEA hM hM0
  have hU2 := h.integrable_exitU_sq hE hEA hM hM0
  have hD : Integrable (fun ω ↦ exitZ C θ (L (B / 2)) x a N E (k + 1) ω -
      exitZ C θ (L (B / 2)) x a N E k ω) μ := (hZ (k + 1)).sub (hZ k)
  -- the conditional mean of `Z_{k+1} - Z_k` is nonpositive
  have hD0 : ∀ᵐ ω ∂μ, (μ[fun ω ↦ exitZ C θ (L (B / 2)) x a N E (k + 1) ω -
      exitZ C θ (L (B / 2)) x a N E k ω | 𝒢 k]) ω ≤ 0 := by
    have h1 := condExp_sub (hZ (k + 1)) (hZ k) (𝒢 k)
    have h2 : μ[exitZ C θ (L (B / 2)) x a N E k | 𝒢 k] = exitZ C θ (L (B / 2)) x a N E k :=
      condExp_of_stronglyMeasurable (𝒢.le k) (h.measurable_exitZ hE k).stronglyMeasurable (hZ k)
    have h3 := (h.supermartingale_exitZ hE hEA hM hM0).condExp_ae_le (Nat.le_succ k)
    filter_upwards [h1, h3] with ω hω1 hω3
    have h4 : (μ[fun ω ↦ exitZ C θ (L (B / 2)) x a N E (k + 1) ω -
        exitZ C θ (L (B / 2)) x a N E k ω | 𝒢 k]) ω =
          (μ[exitZ C θ (L (B / 2)) x a N E (k + 1) | 𝒢 k]) ω -
            exitZ C θ (L (B / 2)) x a N E k ω := by
      rw [h2] at hω1
      exact hω1
    rw [h4]
    linarith
  -- on `E ∩ {k < τ}`
  have h1 : ∀ᵐ ω ∂μ, ω ∈ E ∩ {ω | (k : ℕ∞) < exitIndex x a N ω} →
      (μ[fun ω ↦ -exitU C θ (L (B / 2)) x a N E (k + 1) ω ^ 2 | 𝒢 k]) ω ≤
        -(exitU C θ (L (B / 2)) x a N E k ω ^ 2 + B / 2 * Real.exp (-(4 * C))) := by
    refine condExp_le_of_le_linear (𝒢.le k) hS
      (u := fun ω ↦ -exitU C θ (L (B / 2)) x a N E k ω ^ 2)
      (p := fun ω ↦ 2 * exitU C θ (L (B / 2)) x a N E k ω) (q := fun _ ↦ -Real.exp (-(4 * C)))
      (hUk.pow_const 2).neg.stronglyMeasurable (hUk.const_mul 2).stronglyMeasurable
      stronglyMeasurable_const hD (h.bounds.integrable_truncSq (L (B / 2)) k) (hU2 (k + 1)).neg
      (hU2 k).neg.integrableOn ?_ ((h.bounds.integrable_truncSq _ k).const_mul _).integrableOn
      (Eventually.of_forall fun ω hω ↦ ?_) ?_
    · refine Integrable.integrableOn ?_
      refine (hD.norm.const_mul (2 * (M + L (B / 2)))).mono'
        (((hUk.const_mul 2).mono (𝒢.le k) le_rfl).aestronglyMeasurable.mul
          hD.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
      have h2 := h.exitU_nonneg hEA k ω
      have h3 := h.exitU_le hEA hM hM0 k ω
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      gcongr
    · have h2 := h.exp_mul_truncSq_le hEA hω.1 hω.2
      unfold exitU
      nlinarith
    · filter_upwards [hD0, h.bounds.le_condExp_truncSq (half_pos h.B_pos) k] with ω hω1 hω2 hω
      have h2 := hω2 (mem_Icc_of_lt_exitIndex hω.2).1
      have h3 := h.exitU_nonneg hEA k ω
      have h4 : 2 * exitU C θ (L (B / 2)) x a N E k ω *
          (μ[fun ω ↦ exitZ C θ (L (B / 2)) x a N E (k + 1) ω -
            exitZ C θ (L (B / 2)) x a N E k ω | 𝒢 k]) ω ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hω1
      have h5 : B / 2 * Real.exp (-(4 * C)) ≤
          Real.exp (-(4 * C)) * (μ[truncSq x (L (B / 2)) k | 𝒢 k]) ω := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      linarith
  -- outside this event the process does not change
  have h2 := condExp_eq_of_eq_on (𝒢.le k) hS.compl (hU2 (k + 1)) (hU2 k)
    (hUk.pow_const 2).stronglyMeasurable fun ω hω ↦ by
      have h3 : exitU C θ (L (B / 2)) x a N E (k + 1) ω = exitU C θ (L (B / 2)) x a N E k ω := by
        unfold exitU
        rw [exitZ_succ_eq hω]
      rw [h3]
  have h3 := condExp_neg (μ := μ) (fun ω ↦ exitU C θ (L (B / 2)) x a N E (k + 1) ω ^ 2) (𝒢 k)
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  by_cases hω : ω ∈ E ∩ {ω | (k : ℕ∞) < exitIndex x a N ω}
  · have h4 : (μ[fun ω ↦ -exitU C θ (L (B / 2)) x a N E (k + 1) ω ^ 2 | 𝒢 k]) ω =
        -(μ[fun ω ↦ exitU C θ (L (B / 2)) x a N E (k + 1) ω ^ 2 | 𝒢 k]) ω := hω3
    have h5 := hω1 hω
    rw [h4] at h5
    rw [Set.indicator_of_mem hω]
    linarith
  · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
    exact (hω2 hω).ge

include hE hEA hM hM0 in
/-- **Step 2** of the proof of Lemma 2.2: `𝔼(n ∧ τ | 𝒢_0) ≤ 2 e ^ (4C) (M + L)² / B` on `E`. -/
theorem condExp_sum_lt_exitIndex_le [IsProbabilityMeasure μ] (n : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ E → (μ[fun ω ↦ ∑ k ∈ Finset.range n,
      {ω | (k : ℕ∞) < exitIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω ≤
        2 * Real.exp (4 * C) * (M + L (B / 2)) ^ 2 / B := by
  have hτ := fun k : ℕ ↦ 𝒢.le k _ (h.isStoppingTime.measurableSet_gt k)
  have h1 := add_mul_condExp_sum_le (h.measurableSet_inter_lt hE)
    (h.integrable_exitU_sq hE hEA hM hM0)
    ((h.measurable_exitU hE 0).pow_const 2).stronglyMeasurable
    (h.sq_add_le_condExp_exitU_sq hE hEA hM hM0) n
  have h2 := condExp_mono (m := 𝒢 0) (h.integrable_exitU_sq hE hEA hM hM0 n)
    (integrable_const ((M + L (B / 2)) ^ 2)) (Eventually.of_forall fun ω ↦
      pow_le_pow_left₀ (h.exitU_nonneg hEA n ω) (h.exitU_le hEA hM hM0 n ω) 2)
  rw [condExp_const (𝒢.le 0)] at h2
  have h3 := condExp_ae_eq_on (μ := μ) hE
    (f := fun ω ↦ ∑ k ∈ Finset.range n,
      {ω | (k : ℕ∞) < exitIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω)
    (g := fun ω ↦ ∑ k ∈ Finset.range n,
      (E ∩ {ω | (k : ℕ∞) < exitIndex x a N ω}).indicator (fun _ ↦ (1 : ℝ)) ω)
    (integrable_finsetSum _ fun k _ ↦ (integrable_const _).indicator (hτ k))
    (integrable_finsetSum _ fun k _ ↦ (integrable_const _).indicator ((𝒢.le 0 _ hE).inter (hτ k)))
    fun ω hω ↦ Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : (k : ℕ∞) < exitIndex x a N ω <;> simp [hk, hω]
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3 hω
  rw [hω3 hω]
  have h4 : 0 ≤ exitU C θ (L (B / 2)) x a N E 0 ω ^ 2 := sq_nonneg _
  have h6 : (μ[fun ω ↦ exitU C θ (L (B / 2)) x a N E n ω ^ 2 | 𝒢 0]) ω ≤
      (M + L (B / 2)) ^ 2 := hω2
  have h7 : B / 2 * Real.exp (-(4 * C)) * (μ[fun ω ↦ ∑ k ∈ Finset.range n,
      (E ∩ {ω | (k : ℕ∞) < exitIndex x a N ω}).indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω ≤
        (M + L (B / 2)) ^ 2 := by linarith
  have hB := h.B_pos
  rw [le_div_iff₀ hB]
  have h8 : Real.exp (4 * C) * Real.exp (-(4 * C)) = 1 := by rw [← Real.exp_add]; simp
  have h9 := mul_le_mul_of_nonneg_left h7 (Real.exp_pos (4 * C)).le
  calc _ = 2 * (Real.exp (4 * C) * (B / 2 * Real.exp (-(4 * C)) * (μ[fun ω ↦ ∑ k ∈ Finset.range n,
      (E ∩ {ω | (k : ℕ∞) < exitIndex x a N ω}).indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω)) := by
        linear_combination (-(B * (μ[fun ω ↦ ∑ k ∈ Finset.range n,
          (E ∩ {ω | (k : ℕ∞) < exitIndex x a N ω}).indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω)) * h8
    _ ≤ 2 * (Real.exp (4 * C) * (M + L (B / 2)) ^ 2) := by linarith
    _ = 2 * Real.exp (4 * C) * (M + L (B / 2)) ^ 2 := by ring

include hE hEA hM hM0 in
/-- `𝔼(τ | 𝒢_0) ≤ 2 e ^ (4C) (M + L)² / B` on `E`. -/
theorem condLExp_exitIndex_le [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ, ω ∈ E → (μ⁻[fun ω ↦ (exitIndex x a N ω : ℝ≥0∞) | 𝒢 0]) ω ≤
      ENNReal.ofReal (2 * Real.exp (4 * C) * (M + L (B / 2)) ^ 2 / B) :=
  condLExp_natCast_le (fun k ↦ 𝒢.le k _ (h.isStoppingTime.measurableSet_gt k))
    (h.condExp_sum_lt_exitIndex_le hE hEA hM hM0)

end ExitHypotheses

end SpatioTemporalDrift
