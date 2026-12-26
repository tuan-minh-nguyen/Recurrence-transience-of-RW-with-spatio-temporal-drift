module

public import SpatioTemporalDrift.Transience.UpwardJump
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Lemma 3.1: from the launch to the level `N`

We continue with a process `x` observed from time `0` whose drift is nonnegative on `{x_k ≥ a}`.
Here the time origin is the time `λ` of the manuscript: `x_k = X_{λ+k}` and `𝒢_k = ℱ_{λ+k}`. Let `τ`
be the first index `k` with `x_k ≤ a` or `x_k > N`, where `N` is `𝒢_0`-measurable. On the event
`{a < x_0 ≤ N}` we prove, for `Q = ℙ(x_τ > N | 𝒢_0)`,

* `𝔼(n ∧ τ | 𝒢_0) ≤ 5 N² Q / B`, see (30)-(33);
* `x_0 - a ≤ (3 / 2 + 3 / 10) N Q`, see Step 3 of the proof.

Both statements are contained in `UpwardDrift.growth`. -/

public section

open Filter MeasureTheory
open scoped ENNReal ProbabilityTheory Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  {x : ℕ → Ω → ℝ} {a B K₀ ℓ M : ℝ} {L : ℝ → ℝ} {N : Ω → ℝ} {E : Set Ω}

/-- The first index `k ≥ 0` with `x_k ≤ a` or `x_k > N`. -/
@[expose] noncomputable def growthIndex (x : ℕ → Ω → ℝ) (a : ℝ) (N : Ω → ℝ) : Ω → ℕ∞ :=
  firstAfter (fun k ↦ {ω | x k ω ≤ a ∨ N ω < x k ω}) fun _ ↦ 0

theorem mem_Ioc_of_lt_growthIndex {k : ℕ} {ω : Ω} (hk : (k : ℕ∞) < growthIndex x a N ω) :
    x k ω ∈ Set.Ioc a (N ω) := by
  have h1 := lt_firstAfter_iff.1 hk k le_rfl bot_le
  simp only [Set.mem_ofPred_eq, not_or, not_le, not_lt] at h1
  exact h1

theorem isStoppingTime_growthIndex (hx : Adapted 𝒢 x) (a : ℝ) (hN : Measurable[𝒢 0] N) :
    IsStoppingTime 𝒢 (growthIndex x a N) :=
  isStoppingTime_firstAfter fun t ↦ by
    have h1 : {ω : Ω | (0 : ℕ∞) ≤ t} = Set.univ := by simp
    rw [h1, Set.univ_inter]
    exact (measurableSet_le (hx t) measurable_const).union
      (measurableSet_lt (hN.mono (𝒢.mono (Nat.zero_le t)) le_rfl) (hx t))

/-- The sum of the squares of the increments larger than `ℓ` before the time `n ∧ τ`. -/
noncomputable def growthTail (x : ℕ → Ω → ℝ) (a : ℝ) (N : Ω → ℝ) (ℓ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, {ω | (k : ℕ∞) < growthIndex x a N ω}.indicator (tailSq x ℓ k) ω

theorem growthTail_nonneg (x : ℕ → Ω → ℝ) (a : ℝ) (N : Ω → ℝ) (ℓ : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ growthTail x a N ℓ n ω :=
  Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun ω _ ↦ tailSq_nonneg x ℓ k ω) ω

/-- The position at the time `n ∧ τ`. Either `n < τ`, or `τ ≤ n` and the last increment is at most
`N / 2`, or `τ ≤ n` and the last increment is larger than `N / 2`; in the last case its square is
at most `growthTail`. -/
theorem stopAt_growthIndex_cases {n : ℕ} {ω : Ω} (hx0 : x 0 ω ∈ Set.Ioc a (N ω))
    (hℓ : 2 * ℓ ≤ N ω) :
    (n < growthIndex x a N ω ∧ stopAt x (growthIndex x a N) n ω ≤ N ω) ∨
    (stopAt x (growthIndex x a N) n ω ≤ a) ∨
    (N ω < valueAt x (growthIndex x a N) ω ∧
      stopAt x (growthIndex x a N) n ω ≤ 3 / 2 * N ω) ∨
    ∃ d : ℝ, N ω / 2 < |d| ∧ stopAt x (growthIndex x a N) n ω ≤ N ω + |d| ∧
      d ^ 2 ≤ growthTail x a N ℓ n ω := by
  by_cases h1 : (n : ℕ∞) < growthIndex x a N ω
  · left
    rw [stopAt_of_le h1.le]
    exact ⟨h1, (mem_Ioc_of_lt_growthIndex h1).2⟩
  right
  have h2 : growthIndex x a N ω ≤ n := not_lt.1 h1
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h2)
  have hjn : j ≤ n := by
    rw [← hj] at h2
    exact_mod_cast h2
  have h3 : stopAt x (growthIndex x a N) n ω = x j ω := by
    rw [stopAt_of_ge h2, ← hj, ENat.toNat_natCast]
  have h4 : valueAt x (growthIndex x a N) ω = x j ω := valueAt_of_eq x hj.symm
  obtain ⟨-, h5, -⟩ := of_firstAfter_eq hj.symm
  rw [h3, h4]
  rcases h5 with h5 | h5
  · exact Or.inl h5
  right
  -- `τ ≥ 1`, and the process is below `N` at time `τ - 1`
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact absurd hx0.2 (not_le.2 h5)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hi : (i : ℕ∞) < growthIndex x a N ω := by
    rw [← hj]
    exact_mod_cast Nat.lt_succ_self i
  have h6 := mem_Ioc_of_lt_growthIndex hi
  have h7 : x (i + 1) ω = x i ω + increment x i ω := by simp [increment]
  have h8 := le_abs_self (increment x i ω)
  by_cases h9 : |increment x i ω| ≤ N ω / 2
  · left
    refine ⟨h5, ?_⟩
    change x (i + 1) ω ≤ _
    rw [h7]
    linarith [h6.2]
  · right
    refine ⟨increment x i ω, not_le.1 h9, ?_, ?_⟩
    · change x (i + 1) ω ≤ _
      rw [h7]
      linarith [h6.2]
    · have h10 : {ω | (i : ℕ∞) < growthIndex x a N ω}.indicator (tailSq x ℓ i) ω =
          increment x i ω ^ 2 := by
        rw [Set.indicator_of_mem (show ω ∈ {ω | (i : ℕ∞) < growthIndex x a N ω} from hi)]
        refine Set.indicator_of_mem (show ω ∈ {ω | ℓ < |increment x i ω|} from ?_) _
        exact lt_of_le_of_lt (by linarith) (not_le.1 h9)
      rw [← h10]
      exact Finset.single_le_sum (f := fun k : ℕ ↦
        {ω | (k : ℕ∞) < growthIndex x a N ω}.indicator (tailSq x ℓ k) ω)
        (fun k _ ↦ Set.indicator_nonneg (fun ω _ ↦ tailSq_nonneg x ℓ k ω) ω)
        (Finset.mem_range.2 (by omega))

/-- The pointwise form of (31). -/
theorem sq_stopAt_growthIndex_le (hnonneg : ∀ k ω, 0 ≤ x k ω) (ha : 0 < a) {n : ℕ} {ω : Ω}
    (hx0 : x 0 ω ∈ Set.Ioc a (N ω)) (hℓ : 2 * ℓ ≤ N ω) :
    stopAt x (growthIndex x a N) n ω ^ 2 ≤ a ^ 2 +
      9 / 4 * N ω ^ 2 * {ω | N ω < valueAt x (growthIndex x a N) ω}.indicator
        (fun _ ↦ (1 : ℝ)) ω +
      N ω ^ 2 * {ω | (n : ℕ∞) < growthIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω +
      10 * growthTail x a N ℓ n ω := by
  have h0 : 0 ≤ stopAt x (growthIndex x a N) n ω := hnonneg _ ω
  have hN : 0 < N ω := ha.trans (hx0.1.trans_le hx0.2)
  have h1 := growthTail_nonneg x a N ℓ n ω
  have h2 : 0 ≤ 9 / 4 * N ω ^ 2 * {ω | N ω < valueAt x (growthIndex x a N) ω}.indicator
      (fun _ ↦ (1 : ℝ)) ω :=
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h3 : 0 ≤ N ω ^ 2 * {ω | (n : ℕ∞) < growthIndex x a N ω}.indicator
      (fun _ ↦ (1 : ℝ)) ω :=
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h4 : 0 ≤ a ^ 2 := sq_nonneg a
  rcases stopAt_growthIndex_cases (n := n) hx0 hℓ with ⟨h5, h6⟩ | h5 | ⟨h5, h6⟩ | ⟨d, h5, h6, h7⟩
  · rw [Set.indicator_of_mem (show ω ∈ {ω | (n : ℕ∞) < growthIndex x a N ω} from h5)]
    nlinarith
  · nlinarith
  · rw [Set.indicator_of_mem
      (show ω ∈ {ω | N ω < valueAt x (growthIndex x a N) ω} from h5)] at h2 ⊢
    nlinarith
  · -- `x_τ² ≤ 2 N² + 2 Δ² ≤ 10 Δ²`
    have h8 : stopAt x (growthIndex x a N) n ω ^ 2 ≤ 10 * d ^ 2 := by
      have h9 : stopAt x (growthIndex x a N) n ω ≤ 3 * |d| := by linarith
      have h10 : stopAt x (growthIndex x a N) n ω ^ 2 ≤ (3 * |d|) ^ 2 :=
        pow_le_pow_left₀ h0 h9 2
      rw [mul_pow, sq_abs] at h10
      nlinarith [sq_nonneg d]
    linarith

/-- The pointwise form of the second estimate in Step 3. -/
theorem stopAt_growthIndex_le (ha : 0 < a) {n : ℕ} {ω : Ω}
    (hx0 : x 0 ω ∈ Set.Ioc a (N ω)) (hℓ : 2 * ℓ ≤ N ω) :
    stopAt x (growthIndex x a N) n ω ≤ a +
      3 / 2 * N ω * {ω | N ω < valueAt x (growthIndex x a N) ω}.indicator (fun _ ↦ (1 : ℝ)) ω +
      N ω * {ω | (n : ℕ∞) < growthIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω +
      6 / N ω * growthTail x a N ℓ n ω := by
  have hN : 0 < N ω := ha.trans (hx0.1.trans_le hx0.2)
  have h1 : 0 ≤ 6 / N ω * growthTail x a N ℓ n ω :=
    mul_nonneg (by positivity) (growthTail_nonneg x a N ℓ n ω)
  have h2 : 0 ≤ 3 / 2 * N ω * {ω | N ω < valueAt x (growthIndex x a N) ω}.indicator
      (fun _ ↦ (1 : ℝ)) ω :=
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h3 : 0 ≤ N ω * {ω | (n : ℕ∞) < growthIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω :=
    mul_nonneg hN.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  rcases stopAt_growthIndex_cases (n := n) hx0 hℓ with ⟨h5, h6⟩ | h5 | ⟨h5, h6⟩ | ⟨d, h5, h6, h7⟩
  · rw [Set.indicator_of_mem (show ω ∈ {ω | (n : ℕ∞) < growthIndex x a N ω} from h5)]
    linarith
  · linarith
  · rw [Set.indicator_of_mem
      (show ω ∈ {ω | N ω < valueAt x (growthIndex x a N) ω} from h5)] at h2 ⊢
    linarith
  · -- `x_τ ≤ 3 |Δ| ≤ 6 Δ² / N`
    have h8 : 3 * |d| ≤ 6 / N ω * d ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hN, ← sq_abs d]
      nlinarith [abs_nonneg d]
    have h9 : 6 / N ω * d ^ 2 ≤ 6 / N ω * growthTail x a N ℓ n ω := by gcongr
    linarith

/-- `n 𝟙{n < τ} ≤ n ∧ τ`. -/
theorem mul_indicator_lt_le_sum (τ : Ω → ℕ∞) (n : ℕ) (ω : Ω) :
    (n : ℝ) * {ω | (n : ℕ∞) < τ ω}.indicator (fun _ ↦ (1 : ℝ)) ω ≤
      ∑ k ∈ Finset.range n, {ω | (k : ℕ∞) < τ ω}.indicator (fun _ ↦ (1 : ℝ)) ω := by
  rw [sum_indicator_lt_eq]
  by_cases h : (n : ℕ∞) < τ ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | (n : ℕ∞) < τ ω} from h), min_eq_left h.le]
    simp
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | (n : ℕ∞) < τ ω} from h), mul_zero]
    positivity

/-! ### Conditional expectations

The event `E ∈ 𝒢_0` is contained in `{a < x_0 ≤ N, 2 ℓ ≤ N ≤ M}`, where `ℓ` is a truncation level
with `𝔼(Δ² 𝟙{|Δ| > ℓ} | 𝒢_k) ≤ B / 100`, see (28). -/

/-- The process `𝟙_E x_{k ∧ τ}`. -/
noncomputable def growthProcess (x : ℕ → Ω → ℝ) (a : ℝ) (N : Ω → ℝ) (E : Set Ω) (k : ℕ) : Ω → ℝ :=
  E.indicator (stopAt x (growthIndex x a N) k)

theorem growthProcess_succ_of_lt {k : ℕ} {ω : Ω} (hω : ω ∈ E)
    (hk : (k : ℕ∞) < growthIndex x a N ω) :
    growthProcess x a N E (k + 1) ω = x k ω + increment x k ω ∧
      growthProcess x a N E k ω = x k ω := by
  unfold growthProcess
  rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, stopAt_succ_of_lt hk, stopAt_of_le hk.le]
  simp [increment]

theorem growthProcess_succ_eq {k : ℕ} {ω : Ω}
    (h : ¬(ω ∈ E ∧ (k : ℕ∞) < growthIndex x a N ω)) :
    growthProcess x a N E (k + 1) ω = growthProcess x a N E k ω := by
  unfold growthProcess
  by_cases hω : ω ∈ E
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω,
      stopAt_succ_of_ge (not_lt.1 fun h' ↦ h ⟨hω, h'⟩)]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]

/-- The passage to the limit `n → ∞` in (32) and in Step 3. -/
theorem growth_limit {N Q x₀ : ℝ} {T P : ℕ → ℝ} (hB : 0 < B) (hN : 0 < N)
    (hT : Monotone T) (hT0 : ∀ n, 0 ≤ T n)
    (h1 : ∀ n, 9 / 10 * B * T n ≤ 9 / 4 * N ^ 2 * Q + N ^ 2 * P n)
    (h2 : ∀ n, x₀ ≤ a + 3 / 2 * N * Q + N * P n + 3 * B / (50 * N) * T n)
    (h3 : ∀ n : ℕ, n * P n ≤ T n) :
    (∀ n, T n ≤ 5 / B * N ^ 2 * Q) ∧ x₀ - a ≤ (3 / 2 + 3 / 10) * N * Q := by
  have hT5 : ∀ n, T n ≤ 5 / B * N ^ 2 * Q := by
    intro n
    -- for `m ≥ 20 N² / (9 B)` the term `N² P_m` is at most `9 B T_m / 20`
    obtain ⟨m, hm⟩ := exists_nat_ge (max (max (n : ℝ) 1) (20 * N ^ 2 / (9 * B)))
    have hm1 : (1 : ℝ) ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
    have hnm : n ≤ m := by exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans hm
    have hm2 : 20 * N ^ 2 / (9 * B) ≤ m := (le_max_right _ _).trans hm
    rw [div_le_iff₀ (by positivity)] at hm2
    have h4 : N ^ 2 * P m ≤ 9 / 20 * B * T m := by
      have h5 := h3 m
      have h6 : 0 ≤ T m := hT0 m
      have h7 : 20 * N ^ 2 * P m ≤ 9 * B * T m := by
        rcases le_or_gt (P m) 0 with h8 | h8
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h8).trans (by positivity)
        · calc 20 * N ^ 2 * P m ≤ m * (9 * B) * P m := by gcongr
            _ = 9 * B * (m * P m) := by ring
            _ ≤ 9 * B * T m := by gcongr
      linarith
    have h5 : T m ≤ 5 / B * N ^ 2 * Q := by
      have h6 := h1 m
      have h7 : 5 / B * N ^ 2 * Q = 5 * N ^ 2 * Q / B := by ring
      rw [h7, le_div_iff₀ hB]
      linarith
    exact (hT hnm).trans h5
  refine ⟨hT5, ?_⟩
  -- `P_n → 0`
  have h4 : ∀ n : ℕ, 1 ≤ n →
      x₀ - a ≤ (3 / 2 + 3 / 10) * N * Q + N * (5 / B * N ^ 2 * Q) / n := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h5 : N * P n ≤ N * (5 / B * N ^ 2 * Q) / n := by
      rw [le_div_iff₀ hn0]
      have h6 := (h3 n).trans (hT5 n)
      calc N * P n * n = N * (n * P n) := by ring
        _ ≤ N * (5 / B * N ^ 2 * Q) := by gcongr
    have h6 : 3 * B / (50 * N) * T n ≤ 3 / 10 * N * Q := by
      calc 3 * B / (50 * N) * T n ≤ 3 * B / (50 * N) * (5 / B * N ^ 2 * Q) := by
            have := hT5 n
            gcongr
        _ = 3 / 10 * N * Q := by field_simp; ring
    linarith [h2 n]
  have h5 : Tendsto (fun n : ℕ ↦ (3 / 2 + 3 / 10) * N * Q + N * (5 / B * N ^ 2 * Q) / n) atTop
      (𝓝 ((3 / 2 + 3 / 10) * N * Q + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at h5
  exact ge_of_tendsto h5 (eventually_atTop.2 ⟨1, h4⟩)

namespace UpwardDrift

variable [IsProbabilityMeasure μ] (hu : UpwardDrift μ 𝒢 x a B K₀ L)

include hu

omit [IsProbabilityMeasure μ] in
theorem measurable_growthProcess (hN : Measurable[𝒢 0] N) (hE : MeasurableSet[𝒢 0] E) (k : ℕ) :
    Measurable[𝒢 k] (growthProcess x a N E k) :=
  (measurable_stopAt hu.bounds.adapted (isStoppingTime_growthIndex hu.bounds.adapted a hN)
    k).indicator (𝒢.mono (Nat.zero_le k) _ hE)

/-- `𝟙_E x_{k ∧ τ}` is square integrable. -/
theorem memLp_growthProcess (hN : Measurable[𝒢 0] N) (hE : MeasurableSet[𝒢 0] E)
    (hEx : ∀ ω ∈ E, x 0 ω ≤ M) (k : ℕ) : MemLp (growthProcess x a N E k) 2 μ := by
  have h0 : ∀ j ∈ Finset.range k, MemLp (fun ω ↦ ‖increment x j ω‖) 2 μ := fun j _ ↦
    (hu.bounds.memLp_increment j).norm
  have h1 : MemLp ((fun _ ↦ |M|) + ∑ j ∈ Finset.range k, fun ω ↦ ‖increment x j ω‖) 2 μ :=
    MemLp.add (memLp_const _) (memLp_finsetSum' _ h0)
  have h2 : ∀ k ω, ω ∈ E → stopAt x (growthIndex x a N) k ω ≤
      M + ∑ j ∈ Finset.range k, |increment x j ω| := by
    intro k ω hω
    induction k with
    | zero => simpa [stopAt_zero] using hEx ω hω
    | succ k ih =>
      rw [Finset.sum_range_succ]
      by_cases hk : (k : ℕ∞) < growthIndex x a N ω
      · have h3 : x (k + 1) ω = x k ω + increment x k ω := by simp [increment]
        rw [stopAt_of_le hk.le] at ih
        rw [stopAt_succ_of_lt hk, h3]
        linarith [le_abs_self (increment x k ω)]
      · rw [stopAt_succ_of_ge (not_lt.1 hk)]
        linarith [abs_nonneg (increment x k ω)]
  refine h1.mono' ((hu.measurable_growthProcess hN hE k).mono
    (𝒢.le k) le_rfl).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have h4 : 0 ≤ ∑ j ∈ Finset.range k, |increment x j ω| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [Pi.add_apply, Finset.sum_apply]
  simp only [Real.norm_eq_abs (increment x _ ω)]
  unfold growthProcess
  by_cases hω : ω ∈ E
  · have h5 : 0 ≤ stopAt x (growthIndex x a N) k ω := hu.bounds.nonneg _ ω
    rw [Set.indicator_of_mem hω, Real.norm_of_nonneg h5]
    linarith [h2 k ω hω, le_abs_self M]
  · rw [Set.indicator_of_notMem hω, norm_zero]
    positivity

omit [IsProbabilityMeasure μ] in
theorem measurableSet_inter_lt_growthIndex (hN : Measurable[𝒢 0] N) (hE : MeasurableSet[𝒢 0] E)
    (k : ℕ) : MeasurableSet[𝒢 k] (E ∩ {ω | (k : ℕ∞) < growthIndex x a N ω}) :=
  (𝒢.mono (Nat.zero_le k) _ hE).inter
    ((isStoppingTime_growthIndex hu.bounds.adapted a hN).measurableSet_gt k)

/-- On `{k < τ}` we have `𝔼(x_{k+1}² - x_k² | 𝒢_k) = 2 x_k 𝔼(Δ | 𝒢_k) + 𝔼(Δ² | 𝒢_k) ≥ B`. -/
theorem sq_add_le_condExp_growthProcess (hN : Measurable[𝒢 0] N) (hE : MeasurableSet[𝒢 0] E)
    (hEx : ∀ ω ∈ E, x 0 ω ≤ M) (hNM : ∀ ω ∈ E, N ω ≤ M) (k : ℕ) :
    ∀ᵐ ω ∂μ, growthProcess x a N E k ω ^ 2 +
        B * (E ∩ {ω | (k : ℕ∞) < growthIndex x a N ω}).indicator (fun _ ↦ (1 : ℝ)) ω ≤
      (μ[fun ω ↦ growthProcess x a N E (k + 1) ω ^ 2 | 𝒢 k]) ω := by
  have hS := hu.measurableSet_inter_lt_growthIndex hN hE k
  have hy := hu.measurable_growthProcess hN hE k
  have hi := fun k ↦ (hu.memLp_growthProcess hN hE hEx k).integrable_sq
  have hbd : ∀ ω ∈ E ∩ {ω | (k : ℕ∞) < growthIndex x a N ω}, 0 ≤ x k ω ∧ x k ω ≤ M :=
    fun ω hω ↦ ⟨hu.bounds.nonneg k ω, (mem_Ioc_of_lt_growthIndex hω.2).2.trans (hNM ω hω.1)⟩
  have h1 := condExp_le_linear₃ (μ := μ) (𝒢.le k) hS
    (f := fun ω ↦ -growthProcess x a N E (k + 1) ω ^ 2)
    (u := fun ω ↦ -x k ω ^ 2) (p₁ := fun ω ↦ -(2 * x k ω)) (D₁ := increment x k)
    (p₂ := fun _ ↦ -1) (D₂ := fun ω ↦ increment x k ω ^ 2) (p₃ := fun _ ↦ 0) (D₃ := fun _ ↦ 0)
    (M := M ^ 2 + 2 * M + 1)
    ((hu.bounds.adapted k).pow_const 2).neg ((hu.bounds.adapted k).const_mul 2).neg
    measurable_const measurable_const
    (fun ω hω ↦ by
      obtain ⟨h2, h3⟩ := hbd ω hω
      rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
      nlinarith)
    (fun ω hω ↦ by
      obtain ⟨h2, h3⟩ := hbd ω hω
      rw [abs_neg, abs_of_nonneg (by positivity)]
      nlinarith)
    (fun ω hω ↦ by
      obtain ⟨h2, h3⟩ := hbd ω hω
      simp only [abs_neg, abs_one]
      nlinarith)
    (fun ω hω ↦ by
      obtain ⟨h2, h3⟩ := hbd ω hω
      simp only [abs_zero]
      nlinarith)
    (hi (k + 1)).neg (hu.bounds.integrable_increment k) (hu.bounds.integrable_sq k)
    (integrable_const _) (Eventually.of_forall fun ω hω ↦ by
      rw [(growthProcess_succ_of_lt hω.1 hω.2).1]
      nlinarith)
  have h2 := condExp_eq_of_eq_on (μ := μ) (𝒢.le k) hS.compl (hi (k + 1)) (hi k)
    (hy.pow_const 2).stronglyMeasurable fun ω hω ↦ by rw [growthProcess_succ_eq hω]
  have h3 := condExp_neg (μ := μ) (fun ω ↦ growthProcess x a N E (k + 1) ω ^ 2) (𝒢 k)
  filter_upwards [h1, h2, h3, hu.drift_nonneg k, hu.bounds.le_condExp_sq k]
    with ω hω1 hω2 hω3 hω4 hω5
  by_cases hω : ω ∈ E ∩ {ω | (k : ℕ∞) < growthIndex x a N ω}
  · have h4 : (μ[fun ω ↦ -growthProcess x a N E (k + 1) ω ^ 2 | 𝒢 k]) ω =
        -(μ[fun ω ↦ growthProcess x a N E (k + 1) ω ^ 2 | 𝒢 k]) ω := hω3
    have h5 := hω1 hω
    have h6 := (mem_Ioc_of_lt_growthIndex hω.2).1.le
    have h7 : 0 ≤ 2 * x k ω * (μ[increment x k | 𝒢 k]) ω :=
      mul_nonneg (by linarith [(hbd ω hω).1]) (hω4 h6)
    have h8 := hω5 h6
    rw [h4] at h5
    rw [Set.indicator_of_mem hω, (growthProcess_succ_of_lt hω.1 hω.2).2]
    linarith
  · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
    exact (hω2 hω).ge

/-- On `{k < τ}` the drift is nonnegative. -/
theorem le_condExp_growthProcess (hN : Measurable[𝒢 0] N) (hE : MeasurableSet[𝒢 0] E)
    (hEx : ∀ ω ∈ E, x 0 ω ≤ M) (hNM : ∀ ω ∈ E, N ω ≤ M) (k : ℕ) :
    ∀ᵐ ω ∂μ, growthProcess x a N E k ω +
        0 * (E ∩ {ω | (k : ℕ∞) < growthIndex x a N ω}).indicator (fun _ ↦ (1 : ℝ)) ω ≤
      (μ[growthProcess x a N E (k + 1) | 𝒢 k]) ω := by
  have hS := hu.measurableSet_inter_lt_growthIndex hN hE k
  have hy := hu.measurable_growthProcess hN hE k
  have hi := fun k ↦ (hu.memLp_growthProcess hN hE hEx k).integrable one_le_two
  have hbd : ∀ ω ∈ E ∩ {ω | (k : ℕ∞) < growthIndex x a N ω}, 0 ≤ x k ω ∧ x k ω ≤ M :=
    fun ω hω ↦ ⟨hu.bounds.nonneg k ω, (mem_Ioc_of_lt_growthIndex hω.2).2.trans (hNM ω hω.1)⟩
  have h1 := condExp_le_linear₃ (μ := μ) (𝒢.le k) hS
    (f := fun ω ↦ -growthProcess x a N E (k + 1) ω)
    (u := fun ω ↦ -x k ω) (p₁ := fun _ ↦ -1) (D₁ := increment x k)
    (p₂ := fun _ ↦ 0) (D₂ := fun _ ↦ 0) (p₃ := fun _ ↦ 0) (D₃ := fun _ ↦ 0) (M := M + 1)
    (hu.bounds.adapted k).neg measurable_const measurable_const measurable_const
    (fun ω hω ↦ by
      obtain ⟨h2, h3⟩ := hbd ω hω
      rw [abs_neg, abs_of_nonneg h2]
      linarith)
    (fun ω hω ↦ by
      obtain ⟨h2, h3⟩ := hbd ω hω
      simp only [abs_neg, abs_one]
      linarith)
    (fun ω hω ↦ by
      obtain ⟨h2, h3⟩ := hbd ω hω
      simp only [abs_zero]
      linarith)
    (fun ω hω ↦ by
      obtain ⟨h2, h3⟩ := hbd ω hω
      simp only [abs_zero]
      linarith)
    (hi (k + 1)).neg (hu.bounds.integrable_increment k) (integrable_const _)
    (integrable_const _) (Eventually.of_forall fun ω hω ↦ by
      rw [(growthProcess_succ_of_lt hω.1 hω.2).1]
      linarith)
  have h2 := condExp_eq_of_eq_on (μ := μ) (𝒢.le k) hS.compl (hi (k + 1)) (hi k)
    hy.stronglyMeasurable fun ω hω ↦ growthProcess_succ_eq hω
  have h3 := condExp_neg (μ := μ) (growthProcess x a N E (k + 1)) (𝒢 k)
  filter_upwards [h1, h2, h3, hu.drift_nonneg k] with ω hω1 hω2 hω3 hω4
  rw [zero_mul, add_zero]
  by_cases hω : ω ∈ E ∩ {ω | (k : ℕ∞) < growthIndex x a N ω}
  · have h4 : (μ[fun ω ↦ -growthProcess x a N E (k + 1) ω | 𝒢 k]) ω =
        -(μ[growthProcess x a N E (k + 1) | 𝒢 k]) ω := hω3
    have h5 := hω1 hω
    have h6 := hω4 (mem_Ioc_of_lt_growthIndex hω.2).1.le
    rw [h4] at h5
    rw [(growthProcess_succ_of_lt hω.1 hω.2).2]
    linarith
  · exact (hω2 hω).ge

omit [IsProbabilityMeasure μ] in
theorem integrable_growthTail (hN : Measurable[𝒢 0] N) (ℓ : ℝ) (n : ℕ) :
    Integrable (growthTail x a N ℓ n) μ :=
  integrable_finsetSum _ fun k _ ↦ (hu.bounds.integrable_tailSq ℓ k).indicator
    (𝒢.le k _ ((isStoppingTime_growthIndex hu.bounds.adapted a hN).measurableSet_gt k))

omit [IsProbabilityMeasure μ] in
theorem measurableSet_lt_valueAt_growthIndex (hN : Measurable[𝒢 0] N) :
    MeasurableSet {ω | N ω < valueAt x (growthIndex x a N) ω} := by
  have hst := isStoppingTime_growthIndex hu.bounds.adapted a hN
  exact measurableSet_lt (hN.mono (𝒢.le 0) le_rfl)
    ((measurable_valueAt hst hu.bounds.adapted).mono hst.measurableSpace_le le_rfl)

/-- The estimates (30)-(32) and their analogues in Step 3, for a fixed `n`. Here
`T = 𝔼(n ∧ τ | 𝒢_0)`, `Q = ℙ(x_τ > N | 𝒢_0)` and `P = ℙ(τ > n | 𝒢_0)`:
* `9 B T / 10 ≤ 9 N² Q / 4 + N² P`, which is (32);
* `x_0 ≤ a + 3 N Q / 2 + N P + 3 B T / (50 N)`;
* `n P ≤ T`. -/
theorem growth_estimates (hℓ : ℓ = L (B / 100)) (hN : Measurable[𝒢 0] N)
    (hE : MeasurableSet[𝒢 0] E)
    (hEx : ∀ ω ∈ E, x 0 ω ∈ Set.Ioc a (N ω) ∧ 2 * ℓ ≤ N ω ∧ N ω ≤ M) (n : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ E →
      9 / 10 * B * (μ[fun ω ↦ ∑ k ∈ Finset.range n,
          {ω | (k : ℕ∞) < growthIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω ≤
        9 / 4 * N ω ^ 2 * (μ⟦{ω | N ω < valueAt x (growthIndex x a N) ω} | 𝒢 0⟧) ω +
          N ω ^ 2 * (μ⟦{ω | (n : ℕ∞) < growthIndex x a N ω} | 𝒢 0⟧) ω ∧
      x 0 ω ≤ a + 3 / 2 * N ω *
          (μ⟦{ω | N ω < valueAt x (growthIndex x a N) ω} | 𝒢 0⟧) ω +
        N ω * (μ⟦{ω | (n : ℕ∞) < growthIndex x a N ω} | 𝒢 0⟧) ω +
        3 * B / (50 * N ω) * (μ[fun ω ↦ ∑ k ∈ Finset.range n,
          {ω | (k : ℕ∞) < growthIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω ∧
      n * (μ⟦{ω | (n : ℕ∞) < growthIndex x a N ω} | 𝒢 0⟧) ω ≤
        (μ[fun ω ↦ ∑ k ∈ Finset.range n,
          {ω | (k : ℕ∞) < growthIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω := by
  have ha := hu.a_pos
  have hB := hu.B_pos
  have hℓ1 : 1 ≤ ℓ := hℓ ▸ hu.one_le_L _
  have hst := isStoppingTime_growthIndex hu.bounds.adapted a hN
  have hτ := fun k : ℕ ↦ hst.measurableSet_gt k
  have hEx' : ∀ ω ∈ E, x 0 ω ≤ M := fun ω hω ↦ (hEx ω hω).1.2.trans (hEx ω hω).2.2
  have hNM : ∀ ω ∈ E, N ω ≤ M := fun ω hω ↦ (hEx ω hω).2.2
  have hNpos : ∀ ω ∈ E, 1 ≤ N ω := fun ω hω ↦ by linarith [(hEx ω hω).2.1]
  have hS := hu.measurableSet_inter_lt_growthIndex hN hE
  have hy := hu.memLp_growthProcess hN hE hEx'
  have hy0 := hu.measurable_growthProcess hN hE 0
  have hQi : Integrable ({ω | N ω < valueAt x (growthIndex x a N) ω}.indicator
      fun _ ↦ (1 : ℝ)) μ :=
    (integrable_const _).indicator (hu.measurableSet_lt_valueAt_growthIndex hN)
  have hPi : ∀ k : ℕ, Integrable ({ω | (k : ℕ∞) < growthIndex x a N ω}.indicator
      fun _ ↦ (1 : ℝ)) μ := fun k ↦ (integrable_const _).indicator (𝒢.le k _ (hτ k))
  have hTi : Integrable (fun ω ↦ ∑ k ∈ Finset.range n,
      {ω | (k : ℕ∞) < growthIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    integrable_finsetSum _ fun k _ ↦ hPi k
  have hVi := hu.integrable_growthTail hN ℓ n
  -- the lower bounds (30)
  have h1 := add_mul_condExp_sum_le (μ := μ) hS (fun k ↦ (hy k).integrable_sq)
    (hy0.pow_const 2).stronglyMeasurable (hu.sq_add_le_condExp_growthProcess hN hE hEx' hNM) n
  have h2 := add_mul_condExp_sum_le (μ := μ) hS (fun k ↦ (hy k).integrable one_le_two)
    hy0.stronglyMeasurable (hu.le_condExp_growthProcess hN hE hEx' hNM) n
  have h3 := condExp_ae_eq_on (μ := μ) hE hTi
    (g := fun ω ↦ ∑ k ∈ Finset.range n,
      (E ∩ {ω | (k : ℕ∞) < growthIndex x a N ω}).indicator (fun _ ↦ (1 : ℝ)) ω)
    (integrable_finsetSum _ fun k _ ↦ (integrable_const _).indicator (𝒢.le k _ (hS k)))
    fun ω hω ↦ Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : (k : ℕ∞) < growthIndex x a N ω <;> simp [hk, hω]
  -- the upper bounds (31)
  have h4 := condExp_le_linear₃ (μ := μ) (𝒢.le 0) hE
    (f := fun ω ↦ growthProcess x a N E n ω ^ 2) (u := fun _ ↦ a ^ 2)
    (p₁ := fun ω ↦ 9 / 4 * N ω ^ 2)
    (D₁ := {ω | N ω < valueAt x (growthIndex x a N) ω}.indicator fun _ ↦ (1 : ℝ))
    (p₂ := fun ω ↦ N ω ^ 2)
    (D₂ := {ω | (n : ℕ∞) < growthIndex x a N ω}.indicator fun _ ↦ (1 : ℝ))
    (p₃ := fun _ ↦ 10) (D₃ := growthTail x a N ℓ n) (M := a ^ 2 + 9 / 4 * M ^ 2 + 10)
    measurable_const ((hN.pow_const 2).const_mul _) (hN.pow_const 2) measurable_const
    (fun ω _ ↦ by rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg M])
    (fun ω hω ↦ by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [hNM ω hω, hNpos ω hω, sq_nonneg a])
    (fun ω hω ↦ by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [hNM ω hω, hNpos ω hω, sq_nonneg a])
    (fun ω _ ↦ by rw [abs_of_nonneg (by norm_num)]; nlinarith [sq_nonneg M, sq_nonneg a])
    (hy n).integrable_sq hQi (hPi n) hVi (Eventually.of_forall fun ω hω ↦ by
      have h5 : growthProcess x a N E n ω = stopAt x (growthIndex x a N) n ω :=
        Set.indicator_of_mem hω _
      rw [h5]
      exact sq_stopAt_growthIndex_le hu.bounds.nonneg ha (hEx ω hω).1 (hEx ω hω).2.1)
  have h5 := condExp_le_linear₃ (μ := μ) (𝒢.le 0) hE
    (f := growthProcess x a N E n) (u := fun _ ↦ a)
    (p₁ := fun ω ↦ 3 / 2 * N ω)
    (D₁ := {ω | N ω < valueAt x (growthIndex x a N) ω}.indicator fun _ ↦ (1 : ℝ))
    (p₂ := N) (D₂ := {ω | (n : ℕ∞) < growthIndex x a N ω}.indicator fun _ ↦ (1 : ℝ))
    (p₃ := fun ω ↦ 6 / N ω) (D₃ := growthTail x a N ℓ n) (M := a + 3 / 2 * M + 6)
    measurable_const (hN.const_mul _) hN (hN.const_div 6)
    (fun ω hω ↦ by rw [abs_of_nonneg ha.le]; linarith [hNM ω hω, hNpos ω hω])
    (fun ω hω ↦ by
      rw [abs_of_nonneg (by linarith [hNpos ω hω])]
      linarith [hNM ω hω])
    (fun ω hω ↦ by
      rw [abs_of_nonneg (by linarith [hNpos ω hω])]
      linarith [hNM ω hω, hNpos ω hω])
    (fun ω hω ↦ by
      have h6 := hNpos ω hω
      rw [abs_of_nonneg (by positivity)]
      have h7 : 6 / N ω ≤ 6 := div_le_self (by norm_num) h6
      linarith [hNM ω hω])
    ((hy n).integrable one_le_two) hQi (hPi n) hVi (Eventually.of_forall fun ω hω ↦ by
      have h5 : growthProcess x a N E n ω = stopAt x (growthIndex x a N) n ω :=
        Set.indicator_of_mem hω _
      rw [h5]
      exact stopAt_growthIndex_le ha (hEx ω hω).1 (hEx ω hω).2.1)
  -- the contribution of the large jumps, by (28)
  have h6 : ∀ᵐ ω ∂μ, (μ[growthTail x a N ℓ n | 𝒢 0]) ω ≤ B / 100 *
      (μ[fun ω ↦ ∑ k ∈ Finset.range n,
        {ω | (k : ℕ∞) < growthIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω :=
    condExp_sum_indicator_le hτ (hu.bounds.integrable_tailSq ℓ)
      (fun k ↦ hℓ ▸ hu.bounds.condExp_tailSq_le _ (by positivity) k) n
  -- `n ℙ(τ > n) ≤ 𝔼(n ∧ τ)`
  have h7 := condExp_mono (m := 𝒢 0) ((hPi n).const_mul (n : ℝ)) hTi
    (Eventually.of_forall (mul_indicator_lt_le_sum (growthIndex x a N) n))
  have h8 := condExp_smul (μ := μ) (n : ℝ)
    ({ω | (n : ℕ∞) < growthIndex x a N ω}.indicator fun _ ↦ (1 : ℝ)) (𝒢 0)
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with ω hω1 hω2 hω3 hω4 hω5 hω6 hω7 hω8 hω
  have h9 : growthProcess x a N E 0 ω = x 0 ω := by
    unfold growthProcess
    rw [Set.indicator_of_mem hω, stopAt_zero]
  rw [← hω3 hω, h9] at hω1 hω2
  have hN0 : 0 < N ω := by linarith [hNpos ω hω]
  refine ⟨?_, ?_, ?_⟩
  · have h10 := hω1.trans (hω4 hω)
    have h11 : a ^ 2 ≤ x 0 ω ^ 2 := pow_le_pow_left₀ ha.le (hEx ω hω).1.1.le 2
    linarith
  · have h10 := hω2.trans (hω5 hω)
    have h11 : 6 / N ω * (μ[growthTail x a N ℓ n | 𝒢 0]) ω ≤ 6 / N ω * (B / 100 *
        (μ[fun ω ↦ ∑ k ∈ Finset.range n,
          {ω | (k : ℕ∞) < growthIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω) :=
      mul_le_mul_of_nonneg_left hω6 (by positivity)
    have h12 : 6 / N ω * (B / 100 * (μ[fun ω ↦ ∑ k ∈ Finset.range n,
        {ω | (k : ℕ∞) < growthIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω) =
        3 * B / (50 * N ω) * (μ[fun ω ↦ ∑ k ∈ Finset.range n,
          {ω | (k : ℕ∞) < growthIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω := by
      field_simp
      ring
    linarith
  · exact hω8.symm.le.trans hω7

/-- The conclusions of the growth stage. Let `ℓ` be a truncation level with
`𝔼(Δ² 𝟙{|Δ| > ℓ} | 𝒢_k) ≤ B / 100`, and let `Q = ℙ(x_τ > N | 𝒢_0)`. On `E ⊆ {a < x_0 ≤ N, N ≥ 2 ℓ}`,

* `𝔼(n ∧ τ | 𝒢_0) ≤ 5 N² Q / B` for every `n`, which yields (33);
* `x_0 - a ≤ (3 / 2 + 3 / 10) N Q`. -/
theorem growth (hℓ : ℓ = L (B / 100)) (hN : Measurable[𝒢 0] N) (hE : MeasurableSet[𝒢 0] E)
    (hEx : ∀ ω ∈ E, x 0 ω ∈ Set.Ioc a (N ω) ∧ 2 * ℓ ≤ N ω) :
    ∀ᵐ ω ∂μ, ω ∈ E →
      (∀ n : ℕ, (μ[fun ω ↦ ∑ k ∈ Finset.range n,
          {ω | (k : ℕ∞) < growthIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω ≤
        5 / B * N ω ^ 2 * (μ⟦{ω | N ω < valueAt x (growthIndex x a N) ω} | 𝒢 0⟧) ω) ∧
      x 0 ω - a ≤ (3 / 2 + 3 / 10) * N ω *
        (μ⟦{ω | N ω < valueAt x (growthIndex x a N) ω} | 𝒢 0⟧) ω := by
  have hst := isStoppingTime_growthIndex hu.bounds.adapted a hN
  have hTi : ∀ n : ℕ, Integrable (fun ω ↦ ∑ k ∈ Finset.range n,
      {ω | (k : ℕ∞) < growthIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω) μ := fun n ↦
    integrable_finsetSum _ fun k _ ↦ (integrable_const _).indicator
      (𝒢.le k _ (hst.measurableSet_gt k))
  -- the estimates on the events `E ∩ {N ≤ M}`
  have h1 : ∀ᵐ ω ∂μ, ∀ M n : ℕ, _ := ae_all_iff.2 fun M : ℕ ↦ ae_all_iff.2 fun n ↦
    hu.growth_estimates (M := M) hℓ hN (hE.inter (hN measurableSet_Iic) :
      MeasurableSet[𝒢 0] (E ∩ {ω | N ω ≤ M}))
      (fun ω hω ↦ ⟨(hEx ω hω.1).1, (hEx ω hω.1).2, hω.2⟩) n
  have h2 : ∀ᵐ ω ∂μ, ∀ n : ℕ, (μ[fun ω ↦ ∑ k ∈ Finset.range n,
      {ω | (k : ℕ∞) < growthIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω ≤
        (μ[fun ω ↦ ∑ k ∈ Finset.range (n + 1),
          {ω | (k : ℕ∞) < growthIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω :=
    ae_all_iff.2 fun n ↦ condExp_mono (hTi n) (hTi (n + 1)) (Eventually.of_forall fun ω ↦ by
      simp only [Finset.sum_range_succ]
      linarith [Set.indicator_nonneg (s := {ω | (n : ℕ∞) < growthIndex x a N ω})
        (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) ω])
  have h3 : ∀ᵐ ω ∂μ, ∀ n : ℕ, 0 ≤ (μ[fun ω ↦ ∑ k ∈ Finset.range n,
      {ω | (k : ℕ∞) < growthIndex x a N ω}.indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω :=
    ae_all_iff.2 fun n ↦ condExp_nonneg (Eventually.of_forall fun ω ↦
      Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3 hω
  obtain ⟨M, hM⟩ := exists_nat_ge (N ω)
  have hN0 : 0 < N ω := hu.a_pos.trans ((hEx ω hω).1.1.trans_le (hEx ω hω).1.2)
  exact growth_limit hu.B_pos hN0 (monotone_nat_of_le_succ hω2) hω3
    (fun n ↦ (hω1 M n ⟨hω, hM⟩).1) (fun n ↦ (hω1 M n ⟨hω, hM⟩).2.1)
    fun n ↦ (hω1 M n ⟨hω, hM⟩).2.2

/-- `τ < ∞` almost surely on `E`. -/
theorem ae_growthIndex_lt_top (hℓ : ℓ = L (B / 100)) (hN : Measurable[𝒢 0] N)
    (hE : MeasurableSet[𝒢 0] E)
    (hEx : ∀ ω ∈ E, x 0 ω ∈ Set.Ioc a (N ω) ∧ 2 * ℓ ≤ N ω) :
    ∀ᵐ ω ∂μ, ω ∈ E → growthIndex x a N ω < ⊤ := by
  have hst := isStoppingTime_growthIndex hu.bounds.adapted a hN
  refine ae_lt_top_of_condLExp_lt_top (𝒢.le 0) (measurable_of_isStoppingTime hst) hE ?_
  have h1 := condLExp_natCast_le (μ := μ) (m := 𝒢 0) (S := E)
    (K := fun ω ↦ 5 / B * N ω ^ 2 *
      (μ⟦{ω | N ω < valueAt x (growthIndex x a N) ω} | 𝒢 0⟧) ω)
    (fun k ↦ 𝒢.le k _ (hst.measurableSet_gt k)) fun n ↦ by
      filter_upwards [hu.growth hℓ hN hE hEx] with ω hω hωE using (hω hωE).1 n
  filter_upwards [h1] with ω hω hωE
  exact (hω hωE).trans_lt ENNReal.ofReal_lt_top

end UpwardDrift

end SpatioTemporalDrift
