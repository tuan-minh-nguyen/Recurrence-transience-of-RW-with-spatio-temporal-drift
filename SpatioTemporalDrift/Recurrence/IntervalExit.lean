module

public import Mathlib.Probability.Notation
public import SpatioTemporalDrift.Recurrence.ExitSupermartingale

/-! # Lemma 2.2: exit from an interval

* `ExitHypotheses.le_condExp_exit` is Step 3 of the proof of Lemma 2.2 of the manuscript, for a
  process observed from time `0`: the exit time `τ` is almost surely finite, and
  `ℙ(x_τ < a | 𝒢_0) ≥ ν = 1 - G(γ) / G(1)`, inequality (18).
* `exists_interval_exit` is **Lemma 2.2**. It is the special case `A = Ω` of
  `exists_interval_exit_on`, where the hypotheses are only required on an event `A ∈ ℱ_s`. The proof
  of Theorem 1.1 applies the lemma on the event `A = {X_{s_j} ≥ a}`. -/

public section

open Filter MeasureTheory
open scoped ENNReal ProbabilityTheory Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  {x : ℕ → Ω → ℝ} {a B K₀ c θ C : ℝ} {L : ℝ → ℝ} {N : Ω → ℝ} {A E : Set Ω}

namespace ExitHypotheses

variable [IsProbabilityMeasure μ] (h : ExitHypotheses μ 𝒢 x a B K₀ L c θ C N A)

include h

omit [IsProbabilityMeasure μ] in
/-- The event `{τ < ∞, x_τ > N}` that the process leaves the interval at the top. -/
theorem measurableSet_exit_above :
    MeasurableSet {ω | exitIndex x a N ω < ⊤ ∧ N ω < valueAt x (exitIndex x a N) ω} := by
  have h2 : Measurable (valueAt x (exitIndex x a N)) :=
    (measurable_valueAt h.isStoppingTime h.bounds.adapted).mono
      h.isStoppingTime.measurableSpace_le le_rfl
  exact (measurableSet_lt_top h.isStoppingTime).inter
    (measurableSet_lt (h.measurable_N.mono (𝒢.le 0) le_rfl) h2)

omit [IsProbabilityMeasure μ] in
/-- The event `{τ < ∞, x_τ < a}` that the process leaves the interval at the bottom. -/
theorem measurableSet_exit_below :
    MeasurableSet {ω | exitIndex x a N ω < ⊤ ∧ valueAt x (exitIndex x a N) ω < a} := by
  have h2 : Measurable (valueAt x (exitIndex x a N)) :=
    (measurable_valueAt h.isStoppingTime h.bounds.adapted).mono
      h.isStoppingTime.measurableSpace_le le_rfl
  exact (measurableSet_lt_top h.isStoppingTime).inter (measurableSet_lt h2 measurable_const)

/-- `τ < ∞` almost surely on `A`: this is Step 2 on the events `{N ≤ m}`. -/
theorem ae_exitIndex_lt_top : ∀ᵐ ω ∂μ, ω ∈ A → exitIndex x a N ω < ⊤ := by
  have h1 : ∀ M : ℕ, ∀ᵐ ω ∂μ, ω ∈ A ∩ {ω | N ω ≤ M} → exitIndex x a N ω < ⊤ := by
    intro M
    have hE : MeasurableSet[𝒢 0] (A ∩ {ω | N ω ≤ M}) :=
      h.measurableSet.inter (h.measurable_N measurableSet_Iic)
    refine ae_lt_top_of_condLExp_lt_top (𝒢.le 0) (measurable_of_isStoppingTime h.isStoppingTime)
      hE ?_
    filter_upwards [h.condLExp_exitIndex_le hE Set.inter_subset_left (fun ω hω ↦ hω.2)
      (Nat.cast_nonneg M)] with ω hω hωE
    exact (hω hωE).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [ae_all_iff.2 h1] with ω hω hωA
  obtain ⟨M, hM⟩ := exists_nat_ge (N ω)
  exact hω M ⟨hωA, hM⟩

/-- By bounded convergence, the supermartingale property gives
`𝔼(h_N(x_τ) | 𝒢_0) ≤ h_N(x_0)` on `{N ≤ M}`. -/
theorem condExp_truncFn_valueAt_le {M : ℝ} (hE : MeasurableSet[𝒢 0] E) (hEA : E ⊆ A)
    (hM : ∀ ω ∈ E, N ω ≤ M) (hM0 : 0 ≤ M) :
    Integrable (E.indicator fun ω ↦
      truncFn C θ (L (B / 2)) (N ω) (valueAt x (exitIndex x a N) ω)) μ ∧
    ∀ᵐ ω ∂μ, ω ∈ E → (μ[E.indicator fun ω ↦
      truncFn C θ (L (B / 2)) (N ω) (valueAt x (exitIndex x a N) ω) | 𝒢 0]) ω ≤
        truncFn C θ (L (B / 2)) (N ω) (x 0 ω) := by
  have hL := h.one_le_L
  have hsuper := h.supermartingale_exitZ hE hEA hM hM0
  have hv : Measurable (valueAt x (exitIndex x a N)) :=
    (measurable_valueAt h.isStoppingTime h.bounds.adapted).mono
      h.isStoppingTime.measurableSpace_le le_rfl
  have hFm : Measurable (E.indicator fun ω ↦
      truncFn C θ (L (B / 2)) (N ω) (valueAt x (exitIndex x a N) ω)) :=
    (measurable_truncFn C h.neg_one_lt _ (h.measurable_N.mono (𝒢.le 0) le_rfl) hv).indicator
      (𝒢.le 0 _ hE)
  have hFi : Integrable (E.indicator fun ω ↦
      truncFn C θ (L (B / 2)) (N ω) (valueAt x (exitIndex x a N) ω)) μ := by
    refine (integrable_const (M + L (B / 2))).mono' hFm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have h1 := h.indicator_concaveFn_le hEA hM hM0 ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω] at h1 ⊢
      have h2 : 0 ≤ truncFn C θ (L (B / 2)) (N ω) (valueAt x (exitIndex x a N) ω) :=
        truncFn_nonneg C h.neg_one_lt (h.N_pos (hEA hω)) (by linarith)
          (valueAt_nonneg h.bounds.nonneg _ ω)
      rw [Real.norm_of_nonneg h2]
      exact (truncFn_le_concaveFn_add C h.neg_one_lt (h.N_pos (hEA hω)) _).trans h1
    · rw [Set.indicator_of_notMem hω, norm_zero]
      linarith
  refine ⟨hFi, ?_⟩
  have h1 := condExp_le_of_tendsto (μ := μ) (𝒢.le 0) hE (f := exitZ C θ (L (B / 2)) x a N E)
    (g := exitZ C θ (L (B / 2)) x a N E 0) (M := M + L (B / 2))
    (fun n ↦ (hsuper.integrable n).aestronglyMeasurable) hFi
    (fun n ↦ Eventually.of_forall fun ω ↦ by
      rw [abs_of_nonneg (h.exitZ_nonneg hEA n ω)]
      exact h.exitZ_le hEA hM hM0 n ω) ?_ (hsuper.integrable 0).integrableOn
    (h.measurable_exitZ hE 0).stronglyMeasurable fun n ↦ by
      filter_upwards [hsuper.condExp_ae_le (Nat.zero_le n)] with ω hω _ using hω
  · filter_upwards [h1] with ω hω hωE
    have h2 := hω hωE
    rwa [exitZ_of_mem hωE, stopAt_zero] at h2
  · -- `Z_k` is eventually equal to `h_N(x_τ)`
    filter_upwards [h.ae_exitIndex_lt_top] with ω hω hωE
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_stopAt_eq (x := x) (hω (hEA hωE))] with k hk
    rw [exitZ_of_mem hωE, hk, Set.indicator_of_mem hωE]

/-- `ℙ(x_τ > N | 𝒢_0) ≤ G(γ) / G(1)` on `A`, if `x_0 ≤ γ N` on `A`. -/
theorem condExp_exit_above_le {γ : ℝ} (hγ : ∀ ω ∈ A, x 0 ω ≤ γ * N ω) (hγ1 : γ < 1) :
    ∀ᵐ ω ∂μ, ω ∈ A →
      (μ⟦{ω | exitIndex x a N ω < ⊤ ∧ N ω < valueAt x (exitIndex x a N) ω} | 𝒢 0⟧) ω ≤
        expPrimitive C θ γ / expPrimitive C θ 1 := by
  have hL := h.one_le_L
  have hG1 := expPrimitive_one_pos C h.neg_one_lt
  have hT := h.measurableSet_exit_above
  have h1 : ∀ M : ℕ, ∀ᵐ ω ∂μ, ω ∈ A ∩ {ω | N ω ≤ M} →
      (μ⟦{ω | exitIndex x a N ω < ⊤ ∧ N ω < valueAt x (exitIndex x a N) ω} | 𝒢 0⟧) ω ≤
        expPrimitive C θ γ / expPrimitive C θ 1 := by
    intro M
    have hE : MeasurableSet[𝒢 0] (A ∩ {ω | N ω ≤ M}) :=
      h.measurableSet.inter (h.measurable_N measurableSet_Iic)
    have hEm := 𝒢.le 0 _ hE
    obtain ⟨hFi, hF⟩ := h.condExp_truncFn_valueAt_le hE Set.inter_subset_left (fun ω hω ↦ hω.2)
      (Nat.cast_nonneg M)
    have hp : Measurable[𝒢 0] fun ω ↦ (N ω * expPrimitive C θ 1)⁻¹ :=
      (h.measurable_N.mul_const _).inv
    refine condExp_le_of_le_linear (𝒢.le 0) hE (u := fun _ ↦ 0)
      (p := fun ω ↦ (N ω * expPrimitive C θ 1)⁻¹) (q := fun _ ↦ 0) (V := fun _ ↦ 0)
      stronglyMeasurable_const hp.stronglyMeasurable stronglyMeasurable_const hFi
      (integrable_const _) ((integrable_const _).indicator hT) (integrable_const _).integrableOn
      ?_ (by simp) (Eventually.of_forall fun ω hω ↦ ?_) ?_
    · refine ((hFi.norm.const_mul (expPrimitive C θ 1)⁻¹).integrableOn).mono'
        ((hp.mono (𝒢.le 0) le_rfl).aestronglyMeasurable.mul
          hFi.aestronglyMeasurable).restrict ?_
      refine (ae_restrict_iff' hEm).2 (Eventually.of_forall fun ω hω ↦ ?_)
      have h2 := h.N_pos hω.1
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      gcongr
      have h3 := h.L_le_N ω hω.1
      nlinarith
    · -- on `{x_τ > N}` we have `h_N(x_τ) ≥ h_N(N) = N G(1)`
      have h2 := h.N_pos hω.1
      have h3 : 0 ≤ truncFn C θ (L (B / 2)) (N ω) (valueAt x (exitIndex x a N) ω) :=
        truncFn_nonneg C h.neg_one_lt h2 (by linarith) (valueAt_nonneg h.bounds.nonneg _ ω)
      rw [zero_add, zero_mul, add_zero, Set.indicator_of_mem hω]
      by_cases hωT : ω ∈ {ω | exitIndex x a N ω < ⊤ ∧ N ω < valueAt x (exitIndex x a N) ω}
      · rw [Set.indicator_of_mem hωT]
        have h4 : N ω * expPrimitive C θ 1 ≤
            truncFn C θ (L (B / 2)) (N ω) (valueAt x (exitIndex x a N) ω) := by
          rw [← concaveFn_mul C θ h2 1, one_mul,
            ← truncFn_of_le (by linarith : N ω ≤ N ω + L (B / 2))]
          exact truncFn_mono C h.neg_one_lt h2 hωT.2.le
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
        exact h4
      · rw [Set.indicator_of_notMem hωT]
        positivity
    · -- `h_N(x_0) ≤ g_N(γ N) = N G(γ)`
      filter_upwards [hF] with ω hω hωE
      have h2 := h.N_pos hωE.1
      have h3 := hγ ω hωE.1
      have h4 : truncFn C θ (L (B / 2)) (N ω) (x 0 ω) ≤ N ω * expPrimitive C θ γ := by
        rw [← concaveFn_mul C θ h2 γ, truncFn_of_le (by nlinarith)]
        exact concaveFn_mono C h.neg_one_lt h2 h3
      rw [zero_add, zero_mul, add_zero, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hG1]
      have h5 := (hω hωE).trans h4
      calc _ ≤ N ω * expPrimitive C θ γ * expPrimitive C θ 1 :=
            mul_le_mul_of_nonneg_right h5 hG1.le
        _ = expPrimitive C θ γ * (N ω * expPrimitive C θ 1) := by ring
  filter_upwards [ae_all_iff.2 h1] with ω hω hωA
  obtain ⟨M, hM⟩ := exists_nat_ge (N ω)
  exact hω M ⟨hωA, hM⟩

/-- **Step 3** of the proof of Lemma 2.2, inequality (18): `ℙ(x_τ < a | 𝒢_0) ≥ 1 - G(γ) / G(1)`
on `A`. -/
theorem le_condExp_exit {γ : ℝ} (hγ : ∀ ω ∈ A, x 0 ω ≤ γ * N ω) (hγ1 : γ < 1) :
    ∀ᵐ ω ∂μ, ω ∈ A → 1 - expPrimitive C θ γ / expPrimitive C θ 1 ≤
      (μ⟦{ω | exitIndex x a N ω < ⊤ ∧ valueAt x (exitIndex x a N) ω < a} | 𝒢 0⟧) ω := by
  have hT := h.measurableSet_exit_above
  have hT' := h.measurableSet_exit_below
  -- the union of the two exit events has probability one on `A`
  have h1 := condExp_le_of_le_linear (μ := μ) (𝒢.le 0) h.measurableSet
    (f' := fun ω ↦ -{ω | exitIndex x a N ω < ⊤ ∧
      valueAt x (exitIndex x a N) ω < a}.indicator (fun _ ↦ (1 : ℝ)) ω)
    (u := fun _ ↦ -1) (p := fun _ ↦ 1) (q := fun _ ↦ 0) (V := fun _ ↦ 0)
    (D := {ω | exitIndex x a N ω < ⊤ ∧ N ω < valueAt x (exitIndex x a N) ω}.indicator
      fun _ ↦ (1 : ℝ))
    (g := fun _ ↦ -(1 - expPrimitive C θ γ / expPrimitive C θ 1))
    stronglyMeasurable_const stronglyMeasurable_const stronglyMeasurable_const
    ((integrable_const _).indicator hT) (integrable_const _)
    ((integrable_const _).indicator hT').neg (integrable_const _).integrableOn
    (by simpa using ((integrable_const (1 : ℝ)).indicator hT).integrableOn) (by simp) ?_ ?_
  · have h2 := condExp_neg (μ := μ) ({ω | exitIndex x a N ω < ⊤ ∧
      valueAt x (exitIndex x a N) ω < a}.indicator fun _ ↦ (1 : ℝ)) (𝒢 0)
    filter_upwards [h1, h2] with ω hω hω2 hωA
    have h3 : (μ[fun ω ↦ -{ω | exitIndex x a N ω < ⊤ ∧
      valueAt x (exitIndex x a N) ω < a}.indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω =
        -(μ⟦{ω | exitIndex x a N ω < ⊤ ∧ valueAt x (exitIndex x a N) ω < a} | 𝒢 0⟧) ω := hω2
    have h4 := hω hωA
    rw [h3] at h4
    linarith
  · filter_upwards [h.ae_exitIndex_lt_top] with ω hω hωA
    have h2 := hω hωA
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h2.ne
    obtain ⟨-, h3, -⟩ := of_firstAfter_eq hn.symm
    have h4 : valueAt x (exitIndex x a N) ω = x n ω := valueAt_of_eq x hn.symm
    rcases h3 with h3 | h3
    · have h5 : ω ∈ {ω | exitIndex x a N ω < ⊤ ∧ valueAt x (exitIndex x a N) ω < a} :=
        ⟨h2, h4 ▸ h3⟩
      rw [Set.indicator_of_mem h5]
      have : 0 ≤ {ω | exitIndex x a N ω < ⊤ ∧ N ω < valueAt x (exitIndex x a N) ω}.indicator
        (fun _ ↦ (1 : ℝ)) ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
      linarith
    · have h5 : ω ∈ {ω | exitIndex x a N ω < ⊤ ∧ N ω < valueAt x (exitIndex x a N) ω} :=
        ⟨h2, h4 ▸ h3⟩
      rw [Set.indicator_of_mem h5]
      have : 0 ≤ {ω | exitIndex x a N ω < ⊤ ∧ valueAt x (exitIndex x a N) ω < a}.indicator
        (fun _ ↦ (1 : ℝ)) ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
      linarith
  · filter_upwards [h.condExp_exit_above_le hγ hγ1] with ω hω hωA
    linarith [hω hωA]

end ExitHypotheses

/-! ### The lemma for a stopping time `s` -/

variable {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} {s : Ω → ℕ∞}

/-- `inf {u > s : X_u < a or X_u > N}`, with the convention `inf ∅ = ∞`. -/
@[expose] noncomputable def intervalExit (X : ℕ → Ω → ℝ) (a : ℝ) (N : Ω → ℝ) (s : Ω → ℕ∞)
    (ω : Ω) : ℕ∞ :=
  ⨅ (u : ℕ) (_ : s ω < u ∧ (X u ω < a ∨ N ω < X u ω)), (u : ℕ∞)

theorem intervalExit_le_iff {n : ℕ} {ω : Ω} :
    intervalExit X a N s ω ≤ n ↔ ∃ u ≤ n, s ω < u ∧ (X u ω < a ∨ N ω < X u ω) :=
  iInf_natCast_le_iff

theorem isStoppingTime_intervalExit (hX : Adapted ℱ X) (a : ℝ) (hs : IsStoppingTime ℱ s)
    (hN : Measurable[hs.measurableSpace] N) : IsStoppingTime ℱ (intervalExit X a N s) := by
  have h1 : intervalExit X a N s =
      firstAfter (fun u ↦ {ω | s ω < u ∧ (X u ω < a ∨ N ω < X u ω)}) s := by
    ext1 ω
    refine iInf_congr fun u ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
    exact ⟨fun h ↦ ⟨h.1.le, h⟩, fun h ↦ h.2⟩
  rw [h1]
  refine isStoppingTime_firstAfter_of_eq fun n u hnu ↦ ?_
  have hsn : MeasurableSet[ℱ u] {ω | s ω = (n : ℕ∞)} :=
    ℱ.mono hnu _ (measurableSet_eq_natCast hs n)
  by_cases h2 : n < u
  · have h3 : {ω | s ω = (n : ℕ∞)} ∩ {ω | s ω < u ∧ (X u ω < a ∨ N ω < X u ω)} =
        {ω | s ω = (n : ℕ∞)} ∩ ({ω | X u ω < a} ∪
          {ω | {ω | s ω = (n : ℕ∞)}.indicator N ω < X u ω}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
      refine and_congr_right fun h4 ↦ ?_
      have h5 : {ω | s ω = (n : ℕ∞)}.indicator N ω = N ω :=
        Set.indicator_of_mem (show ω ∈ {ω | s ω = (n : ℕ∞)} from h4) N
      rw [h5, h4]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by exact_mod_cast h2, h⟩⟩
    rw [h3]
    exact hsn.inter ((measurableSet_lt (hX u) measurable_const).union
      (measurableSet_lt ((measurable_indicator_eq_natCast hs hN n).mono (ℱ.mono hnu) le_rfl)
        (hX u)))
  · have h3 : {ω | s ω = (n : ℕ∞)} ∩ {ω | s ω < u ∧ (X u ω < a ∨ N ω < X u ω)} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h4 h5
      rw [h4] at h5
      exact absurd (by exact_mod_cast h5) h2
    rw [h3]
    exact @MeasurableSet.empty _ (ℱ u)

/-- If `X_s ∈ [a, N]`, then the exit time may be computed over all `u ≥ s`. -/
theorem intervalExit_eq_firstAfter {ω : Ω} (hs : s ω < ⊤)
    (h : valueAt X s ω ∈ Set.Icc a (N ω)) :
    intervalExit X a N s ω = firstAfter (fun u ↦ {ω | X u ω < a ∨ N ω < X u ω}) s ω := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hs.ne
  rw [valueAt_of_eq X hn.symm] at h
  unfold intervalExit firstAfter
  refine iInf_congr fun u ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
  refine ⟨fun h1 ↦ ⟨h1.1.le, h1.2⟩, fun h1 ↦ ⟨lt_of_le_of_ne h1.1 fun h2 ↦ ?_, h1.2⟩⟩
  have h3 : n = u := by
    rw [← hn] at h2
    exact_mod_cast h2
  subst h3
  rcases h1.2 with h4 | h4
  · exact absurd h.1 (not_le.2 h4)
  · exact absurd h.2 (not_le.2 h4)

/-- The duration `τ - s` is the exit index of the shifted process. -/
theorem intervalExit_eq_add {ω : Ω} (hs : s ω < ⊤) (h : valueAt X s ω ∈ Set.Icc a (N ω)) :
    intervalExit X a N s ω = s ω + exitIndex (shift X s) a N ω := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hs.ne
  rw [intervalExit_eq_firstAfter hs h, firstAfter_eq_add hs]
  congr 1
  refine firstAfter_congr rfl fun k _ ↦ ?_
  simp only [Set.mem_ofPred_eq, shift_of_eq X hn.symm, ← hn, ENat.toNat_natCast]

theorem valueAt_add {Y : ℕ → Ω → ℝ} {σ : Ω → ℕ∞} {τ : Ω → ℕ∞} {ω : Ω} (hs : s ω < ⊤)
    (hσ : σ ω < ⊤) (hτ : τ ω = s ω + σ ω) : valueAt Y τ ω = valueAt (shift Y s) σ ω := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hs.ne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hσ.ne
  have h1 : τ ω = ((n + k : ℕ) : ℕ∞) := by
    rw [hτ, ← hn, ← hk]
    push_cast
    rfl
  rw [valueAt_of_eq Y h1, valueAt_of_eq (shift Y s) hk.symm, shift_of_eq Y hn.symm]

/-- **Lemma 2.2 on an event.** Fix `θ ∈ (-1, 0]`, `c > 0` and `γ < 1`, and suppose that (H1) and
(H2) hold. There are deterministic constants `N₀` and `ν > 0` such that the following holds for
every almost surely finite stopping time `s`, every `ℱ_s`-measurable `N` and every event `A ∈ ℱ_s`.
If, almost surely on `A`, `N ≥ N₀`, `X_s ∈ [a, γ N]` and, for every `t`, the drift is at most
`c X_t ^ θ N ^ (-(1 + θ))` on `{s ≤ t < τ}`, where `τ = inf {u > s : X_u < a or X_u > N}`, then
almost surely on `A` we have `τ < ∞` and `ℙ(X_τ < a | ℱ_s) ≥ ν`. -/
theorem exists_interval_exit_on [IsProbabilityMeasure μ] (hX : Adapted ℱ X)
    (hnonneg : ∀ t ω, 0 ≤ X t ω) (ha : 0 < a) (h1 : HypothesisH1 μ ℱ X)
    (h2 : HypothesisH2 μ ℱ X a) {θ c γ : ℝ} (hθ : θ ∈ Set.Ioc (-1) 0) (hc : 0 < c) (hγ : γ < 1) :
    ∃ N₀ ν : ℝ, 0 < ν ∧ ∀ (s : Ω → ℕ∞) (hs : IsStoppingTime ℱ s) (N : Ω → ℝ) (A : Set Ω),
      (∀ᵐ ω ∂μ, s ω < ⊤) → Measurable[hs.measurableSpace] N →
      MeasurableSet[hs.measurableSpace] A →
      (∀ᵐ ω ∂μ, ω ∈ A → N₀ ≤ N ω ∧ valueAt X s ω ∈ Set.Icc a (γ * N ω)) →
      (∀ t : ℕ, ∀ᵐ ω ∂μ, ω ∈ A → s ω ≤ t → (t : ℕ∞) < intervalExit X a N s ω →
        (μ[increment X t | ℱ t]) ω ≤ c * X t ω ^ θ * N ω ^ (-(1 + θ))) →
      (∀ᵐ ω ∂μ, ω ∈ A → intervalExit X a N s ω < ⊤) ∧
      ∀ᵐ ω ∂μ, ω ∈ A → ν ≤ (μ⟦{ω | intervalExit X a N s ω < ⊤ ∧
        valueAt X (intervalExit X a N s) ω < a} | hs.measurableSpace⟧) ω := by
  obtain ⟨B, K₀, L, hB, hK₀, hL, hb⟩ := exists_hasMomentBounds hX hnonneg h1 h2
  obtain ⟨hθ1, hθ0⟩ := hθ
  -- the constants of (10) and (11)
  set C : ℝ := 8 * c / ((1 + θ) * (1 + L (B / 2) / a) ^ θ * B) with hC
  obtain ⟨N₀, hN₀L, hN₀⟩ := exists_forall_mul_rpow_le_log_two C (L (B / 2)) hθ1
  refine ⟨N₀, 1 - expPrimitive C θ γ / expPrimitive C θ 1, one_sub_expPrimitive_div_pos C hθ1 hγ,
    fun s hs N A hfin hN hA hNA hdrift ↦ ?_⟩
  -- the event on which the first condition holds
  set A' : Set Ω := A ∩ {ω | N₀ ≤ N ω ∧ valueAt X s ω ∈ Set.Icc a (γ * N ω)} with hA'
  have hXs := measurable_valueAt hs hX
  have hA'm : MeasurableSet[hs.measurableSpace] A' := by
    refine hA.inter (MeasurableSet.inter (measurableSet_le measurable_const hN) ?_)
    exact (measurableSet_le measurable_const hXs).inter (measurableSet_le hXs (hN.const_mul γ))
  have hAA' : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ A' := by
    filter_upwards [hNA] with ω hω hωA using ⟨hωA, hω hωA⟩
  have hNpos : ∀ ω ∈ A', 0 < N ω := fun ω hω ↦ by linarith [hω.2.1, hL (B / 2)]
  have hIcc : ∀ ω ∈ A', valueAt X s ω ∈ Set.Icc a (N ω) := fun ω hω ↦
    ⟨hω.2.2.1, hω.2.2.2.trans (by nlinarith [hNpos ω hω])⟩
  have hexit : ExitHypotheses μ (shiftFiltration hs) (shift X s) a B K₀ L c θ C N A' := by
    refine ⟨hb.shift ha hs, ha, hB, hc, hθ1, hθ0, hL _, hC, ?_, ?_,
      fun ω hω ↦ hN₀L.trans hω.2.1, fun ω hω ↦ hN₀ _ hω.2.1, fun k ↦ ?_⟩
    · rwa [shiftFiltration_zero]
    · rwa [shiftFiltration_zero]
    · filter_upwards [hb.condExp_increment_shift hs k, ae_all_iff.2 hdrift, hfin]
        with ω hω1 hω2 hω3 hω4 hω5
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hω3.ne
      rw [hω1, shift_of_eq _ hn.symm, shift_of_eq _ hn.symm]
      refine hω2 (n + k) hω4.1 (by rw [← hn]; exact_mod_cast Nat.le_add_right n k) ?_
      rw [intervalExit_eq_add hω3 (hIcc ω hω4), ← hn]
      push_cast
      exact (ENat.add_lt_add_iff_left (ENat.natCast_ne_top n)).2 hω5
  have h3 := hexit.ae_exitIndex_lt_top
  have h4 := hexit.le_condExp_exit (γ := γ) (fun ω hω ↦ hω.2.2.2) hγ
  rw [shiftFiltration_zero] at h4
  have h5 : ∀ᵐ ω ∂μ, ω ∈ A → intervalExit X a N s ω < ⊤ := by
    filter_upwards [hAA', h3, hfin] with ω hω1 hω2 hω3 hωA
    rw [intervalExit_eq_add hω3 (hIcc ω (hω1 hωA))]
    exact ENat.add_lt_top.2 ⟨hω3, hω2 (hω1 hωA)⟩
  refine ⟨h5, ?_⟩
  -- the exit event of the shifted process is the exit event of the original one
  have hτ := isStoppingTime_intervalExit hX a hs hN
  have h6 : MeasurableSet {ω | intervalExit X a N s ω < ⊤ ∧
      valueAt X (intervalExit X a N s) ω < a} :=
    (measurableSet_lt_top hτ).inter (hτ.measurableSpace_le _
      (measurableSet_lt (measurable_valueAt hτ hX) measurable_const))
  have h7 := condExp_congr_on (μ := μ) hA'm
    ((integrable_const (1 : ℝ)).indicator hexit.measurableSet_exit_below)
    ((integrable_const (1 : ℝ)).indicator h6) (by
      filter_upwards [hfin, h3] with ω hω1 hω2 hω
      have h8 := intervalExit_eq_add hω1 (hIcc ω hω)
      have h9 := valueAt_add (Y := X) hω1 (hω2 hω) h8
      refine Set.indicator_eq_indicator ?_ rfl
      simp only [Set.mem_ofPred_eq, h9, h8, ENat.add_lt_top, hω1, true_and])
  filter_upwards [hAA', h4, h7] with ω hω1 hω2 hω3 hωA
  rw [← hω3 (hω1 hωA)]
  exact hω2 (hω1 hωA)

/-- **Lemma 2.2.** Fix `θ ∈ (-1, 0]`, `c > 0` and `γ ∈ (0, 1)`. Suppose that (H1) and (H2) hold.
There are deterministic constants `N₀` and `ν > 0` such that, if `s` is an almost surely finite
stopping time and `N` is an `ℱ_s`-measurable random variable with

* `N ≥ N₀` and `X_s ∈ [a, γ N]` almost surely,
* for every `t`, `𝔼(Δ_{t+1} | ℱ_t) ≤ c X_t ^ θ N ^ (-(1 + θ))` almost surely on `{s ≤ t < τ}`, where
  `τ = inf {u > s : X_u < a or X_u > N}`,

then almost surely `τ < ∞` and `ℙ(X_τ < a | ℱ_s) ≥ ν`. -/
theorem exists_interval_exit [IsProbabilityMeasure μ] (hX : Adapted ℱ X)
    (hnonneg : ∀ t ω, 0 ≤ X t ω) (ha : 0 < a) (h1 : HypothesisH1 μ ℱ X)
    (h2 : HypothesisH2 μ ℱ X a) {θ c γ : ℝ} (hθ : θ ∈ Set.Ioc (-1) 0) (hc : 0 < c)
    (hγ : γ ∈ Set.Ioo 0 1) :
    ∃ N₀ ν : ℝ, 0 < ν ∧ ∀ (s : Ω → ℕ∞) (hs : IsStoppingTime ℱ s) (N : Ω → ℝ),
      (∀ᵐ ω ∂μ, s ω < ⊤) → Measurable[hs.measurableSpace] N →
      (∀ᵐ ω ∂μ, N₀ ≤ N ω ∧ valueAt X s ω ∈ Set.Icc a (γ * N ω)) →
      (∀ t : ℕ, ∀ᵐ ω ∂μ, s ω ≤ t → (t : ℕ∞) < intervalExit X a N s ω →
        (μ[increment X t | ℱ t]) ω ≤ c * X t ω ^ θ * N ω ^ (-(1 + θ))) →
      (∀ᵐ ω ∂μ, intervalExit X a N s ω < ⊤) ∧
      ∀ᵐ ω ∂μ, ν ≤ (μ⟦{ω | intervalExit X a N s ω < ⊤ ∧
        valueAt X (intervalExit X a N s) ω < a} | hs.measurableSpace⟧) ω := by
  obtain ⟨N₀, ν, hν, h⟩ := exists_interval_exit_on hX hnonneg ha h1 h2 hθ hc hγ.2
  refine ⟨N₀, ν, hν, fun s hs N hfin hN hNA hdrift ↦ ?_⟩
  have h3 := h s hs N Set.univ hfin hN MeasurableSet.univ (by simpa using hNA)
    (by simpa using hdrift)
  simpa using h3

end SpatioTemporalDrift
