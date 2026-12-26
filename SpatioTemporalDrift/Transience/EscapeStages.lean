module

public import SpatioTemporalDrift.Transience.EscapeStep
public import SpatioTemporalDrift.Transience.LevelGrowth

/-! # Lemma 3.2: the stages

Let `s` be a stopping time and let `E ∈ ℱ_s`. As in the manuscript we define recursively the stopping
times `S_k` and the events `E_{k-1} ∈ ℱ_{S_k}`; write `x_k = X_{S_k}`:

* `S_0 = s` and `E_{-1} = E`;
* `H_k = inf {m ≥ 1 : ∑_{ℓ < m} (1 + S_k + ℓ) ^ (-β) ≥ κ x_k ^ (1 - α)}` with
  `κ = ρ⁻¹ 2 ^ (|α| + 2)` (`stageHorizon`);
* on `E_{k-1}`, `S_{k+1} = inf {t ≥ S_k : X_t ≤ x_k / 2 or X_t ≥ 2 x_k} ∧ (S_k + H_k)`, which is the
  first `t ≥ S_k` with `X_t ≤ x_k / 2`, or `X_t ≥ 2 x_k`, or `t ≥ S_k + H_k` (`stageEnd`); and
  `S_{k+1} = S_k` outside `E_{k-1}`;
* `E_k = E_{k-1} ∩ {X_{S_{k+1}} ≥ 2 x_k}`.

In Lean `stageTime k` is `S_k` and `stageEvent k` is `E_{k-1}`. -/

public section

open Filter MeasureTheory
open scoped ProbabilityTheory Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a B K₀ α β κ ρ : ℝ} {L : ℝ → ℝ} {S s : Ω → ℕ∞} {E : Set Ω}

/-- The horizon `H_k` of the stage that begins at `S = S_k`. -/
@[expose] noncomputable def stageHorizon (X : ℕ → Ω → ℝ) (α β κ : ℝ) (S : Ω → ℕ∞) (ω : Ω) : ℕ :=
  horizon β (S ω).toNat (κ * valueAt X S ω ^ (1 - α))

/-- The end of the stage that begins at `S = S_k`: the first `t ≥ S` with `X_t ≤ X_S / 2`, or
`X_t ≥ 2 X_S`, or `t ≥ S + H`. -/
@[expose] noncomputable def stageEnd (X : ℕ → Ω → ℝ) (α β κ : ℝ) (S : Ω → ℕ∞) : Ω → ℕ∞ :=
  firstAfter (fun t ↦ {ω | X t ω ≤ valueAt X S ω / 2 ∨ 2 * valueAt X S ω ≤ X t ω ∨
    (S ω).toNat + stageHorizon X α β κ S ω ≤ t}) S

open scoped Classical in
/-- The pairs `(S_k, E_{k-1})`. -/
@[expose] noncomputable def stage (X : ℕ → Ω → ℝ) (α β κ : ℝ) (s : Ω → ℕ∞) (E : Set Ω) :
    ℕ → (Ω → ℕ∞) × Set Ω
  | 0 => (s, E)
  | k + 1 =>
    ((stage X α β κ s E k).2.piecewise (stageEnd X α β κ (stage X α β κ s E k).1)
        (stage X α β κ s E k).1,
      (stage X α β κ s E k).2 ∩ {ω | 2 * valueAt X (stage X α β κ s E k).1 ω ≤
        valueAt X (stageEnd X α β κ (stage X α β κ s E k).1) ω})

/-- The stopping time `S_k`. -/
@[expose] noncomputable def stageTime (X : ℕ → Ω → ℝ) (α β κ : ℝ) (s : Ω → ℕ∞) (E : Set Ω)
    (k : ℕ) : Ω → ℕ∞ :=
  (stage X α β κ s E k).1

/-- The event `E_{k-1}`. -/
@[expose] noncomputable def stageEvent (X : ℕ → Ω → ℝ) (α β κ : ℝ) (s : Ω → ℕ∞) (E : Set Ω)
    (k : ℕ) : Set Ω :=
  (stage X α β κ s E k).2

section Pathwise

variable {k : ℕ} {ω : Ω}

theorem stageTime_zero : stageTime X α β κ s E 0 = s := rfl

theorem stageEvent_zero : stageEvent X α β κ s E 0 = E := rfl

open scoped Classical in
theorem stageTime_succ_of_mem (hω : ω ∈ stageEvent X α β κ s E k) :
    stageTime X α β κ s E (k + 1) ω = stageEnd X α β κ (stageTime X α β κ s E k) ω :=
  Set.piecewise_eq_of_mem _ _ _ hω

open scoped Classical in
theorem stageTime_succ_of_notMem (hω : ω ∉ stageEvent X α β κ s E k) :
    stageTime X α β κ s E (k + 1) ω = stageTime X α β κ s E k ω :=
  Set.piecewise_eq_of_notMem _ _ _ hω

/-- `E_k = E_{k-1} ∩ {X_{S_{k+1}} ≥ 2 x_k}`. -/
theorem mem_stageEvent_succ : ω ∈ stageEvent X α β κ s E (k + 1) ↔
    ω ∈ stageEvent X α β κ s E k ∧ 2 * valueAt X (stageTime X α β κ s E k) ω ≤
      valueAt X (stageTime X α β κ s E (k + 1)) ω := by
  change ω ∈ stageEvent X α β κ s E k ∩ {ω | 2 * valueAt X (stageTime X α β κ s E k) ω ≤
    valueAt X (stageEnd X α β κ (stageTime X α β κ s E k)) ω} ↔ _
  refine and_congr_right fun hω ↦ ?_
  rw [Set.mem_ofPred_eq, valueAt_congr X (stageTime_succ_of_mem hω)]

theorem stageEvent_anti {i : ℕ} (hik : i ≤ k) :
    stageEvent X α β κ s E k ⊆ stageEvent X α β κ s E i := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact fun ω hω ↦ ih (mem_stageEvent_succ.1 hω).1

theorem stageTime_le_succ (k : ℕ) (ω : Ω) :
    stageTime X α β κ s E k ω ≤ stageTime X α β κ s E (k + 1) ω := by
  by_cases hω : ω ∈ stageEvent X α β κ s E k
  · rw [stageTime_succ_of_mem hω]
    exact le_firstAfter
  · rw [stageTime_succ_of_notMem hω]

theorem le_stageTime (k : ℕ) (ω : Ω) : s ω ≤ stageTime X α β κ s E k ω := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (stageTime_le_succ k ω)

/-- The end of a stage in terms of the shifted process. -/
theorem stageEnd_eq_add (X : ℕ → Ω → ℝ) (α β κ : ℝ) (S : Ω → ℕ∞) (ω : Ω) :
    stageEnd X α β κ S ω =
      S ω + escapeIndex (shift X S) (stageHorizon X α β κ S) ω := by
  have h1 := firstAfter_eq_add_shift X (fun ω t y ↦ y ≤ valueAt X S ω / 2 ∨
    2 * valueAt X S ω ≤ y ∨ (S ω).toNat + stageHorizon X α β κ S ω ≤ t) S ω
  refine h1.trans ?_
  congr 1
  refine firstAfter_congr rfl fun k _ ↦ ?_
  simp only [Set.mem_ofPred_eq, shift_zero, Nat.add_le_add_iff_left]

/-- During a stage that begins at `S = n` the process stays between `X_n / 2` and `2 X_n`. -/
theorem lt_of_lt_stageEnd {n t : ℕ} (hn : S ω = n) (hnt : n ≤ t)
    (ht : (t : ℕ∞) < stageEnd X α β κ S ω) : X n ω / 2 < X t ω ∧ X t ω < 2 * X n ω := by
  have h1 := lt_firstAfter_iff.1 ht t le_rfl (by rw [hn]; exact_mod_cast hnt)
  rw [Set.mem_ofPred_eq, valueAt_of_eq X hn] at h1
  simp only [not_or, not_le] at h1
  exact ⟨h1.1, h1.2.1⟩

/-- A stage that begins at `S = n` with `X_n > 0` ends at a time in `(n, n + H]`. -/
theorem exists_stageEnd_eq (hβ : 0 ≤ β) (hβ1 : β < 1) {n : ℕ} (hn : S ω = n) (hX0 : 0 < X n ω) :
    ∃ n' : ℕ, stageEnd X α β κ S ω = n' ∧ n < n' ∧
      n' ≤ n + horizon β n (κ * X n ω ^ (1 - α)) := by
  have hH : stageHorizon X α β κ S ω = horizon β n (κ * X n ω ^ (1 - α)) := by
    unfold stageHorizon
    rw [valueAt_of_eq X hn, hn, ENat.toNat_natCast]
  have h1 : stageEnd X α β κ S ω ≤ ((n + horizon β n (κ * X n ω ^ (1 - α)) : ℕ) : ℕ∞) := by
    refine firstAfter_le_iff.2 ⟨_, le_rfl, ?_, Or.inr (Or.inr ?_)⟩
    · rw [hn]
      exact_mod_cast Nat.le_add_right _ _
    · rw [hn, hH, ENat.toNat_natCast]
  obtain ⟨n', hn'⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1)
  refine ⟨n', hn'.symm, ?_, ?_⟩
  · obtain ⟨h2, h3, -⟩ := of_firstAfter_eq hn'.symm
    rw [hn] at h2
    refine lt_of_le_of_ne (by exact_mod_cast h2) ?_
    rintro rfl
    have h4 := (horizon_mem hβ hβ1 n (κ * X n ω ^ (1 - α))).1
    rw [Set.mem_ofPred_eq, valueAt_of_eq X hn, hn, hH, ENat.toNat_natCast] at h3
    rcases h3 with h3 | h3 | h3
    · linarith
    · linarith
    · omega
  · rw [← hn'] at h1
    exact_mod_cast h1

end Pathwise

/-! ### Measurability -/

theorem measurable_horizon (hβ : 0 ≤ β) (hβ1 : β < 1) :
    Measurable fun p : ℕ × ℝ ↦ horizon β p.1 p.2 :=
  measurable_from_prod_countable_right fun n ↦ (horizon_mono hβ hβ1 n).measurable

/-- `H_k` is `ℱ_{S_k}`-measurable. -/
theorem measurable_stageHorizon (hX : Adapted ℱ X) (α κ : ℝ) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hS : IsStoppingTime ℱ S) : Measurable[hS.measurableSpace] (stageHorizon X α β κ S) := by
  have h1 : Measurable[hS.measurableSpace] fun ω ↦ (S ω).toNat :=
    (measurable_of_countable (fun n : ℕ∞ ↦ n.toNat)).comp (measurable_self_of_isStoppingTime hS)
  have h2 : Measurable[hS.measurableSpace] fun ω ↦ κ * valueAt X S ω ^ (1 - α) :=
    ((measurable_valueAt hS hX).pow_const _).const_mul κ
  exact (measurable_horizon hβ hβ1).comp (h1.prodMk h2)

theorem isStoppingTime_stageEnd (hX : Adapted ℱ X) (α κ : ℝ) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hS : IsStoppingTime ℱ S) : IsStoppingTime ℱ (stageEnd X α β κ S) := by
  refine isStoppingTime_firstAfter_of_eq fun n t hnt ↦ ?_
  have h1 : {ω | S ω = (n : ℕ∞)} ∩ {ω | X t ω ≤ valueAt X S ω / 2 ∨ 2 * valueAt X S ω ≤ X t ω ∨
      (S ω).toNat + stageHorizon X α β κ S ω ≤ t} =
      {ω | S ω = (n : ℕ∞)} ∩ ({ω | X t ω ≤ X n ω / 2} ∪ ({ω | 2 * X n ω ≤ X t ω} ∪
        {ω | horizon β n (κ * X n ω ^ (1 - α)) ≤ t - n})) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
    refine and_congr_right fun h2 ↦ ?_
    have h3 : stageHorizon X α β κ S ω = horizon β n (κ * X n ω ^ (1 - α)) := by
      unfold stageHorizon
      rw [valueAt_of_eq X h2, h2, ENat.toNat_natCast]
    rw [valueAt_of_eq X h2, h3, h2, ENat.toNat_natCast]
    have h4 : n + horizon β n (κ * X n ω ^ (1 - α)) ≤ t ↔
        horizon β n (κ * X n ω ^ (1 - α)) ≤ t - n := by omega
    rw [h4]
  have hXn : Measurable[ℱ t] (X n) := (hX n).mono (ℱ.mono hnt) le_rfl
  rw [h1]
  refine (ℱ.mono hnt _ (measurableSet_eq_natCast hS n)).inter
    ((measurableSet_le (hX t) (hXn.div_const 2)).union
      ((measurableSet_le (hXn.const_mul 2) (hX t)).union ?_))
  exact ((horizon_mono hβ hβ1 n).measurable.comp ((hXn.pow_const _).const_mul κ))
    (MeasurableSet.of_discrete (s := Set.Iic (t - n)))

/-- `S_k` is a stopping time, and `E_{k-1} ∈ ℱ_{S_k}`. -/
theorem isStoppingTime_stageTime (hX : Adapted ℱ X) (α κ : ℝ) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hs : IsStoppingTime ℱ s) (hE : MeasurableSet[hs.measurableSpace] E) (k : ℕ) :
    ∃ h : IsStoppingTime ℱ (stageTime X α β κ s E k),
      MeasurableSet[h.measurableSpace] (stageEvent X α β κ s E k) := by
  classical
  induction k with
  | zero => exact ⟨hs, hE⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := isStoppingTime_stageEnd hX α κ hβ hβ1 h1
    have h4 : stageTime X α β κ s E (k + 1) = (stageEvent X α β κ s E k).piecewise
        (stageEnd X α β κ (stageTime X α β κ s E k)) (stageTime X α β κ s E k) := by
      ext1 ω
      by_cases hω : ω ∈ stageEvent X α β κ s E k
      · rw [stageTime_succ_of_mem hω, Set.piecewise_eq_of_mem _ _ _ hω]
      · rw [stageTime_succ_of_notMem hω, Set.piecewise_eq_of_notMem _ _ _ hω]
    have h5 : IsStoppingTime ℱ (stageTime X α β κ s E (k + 1)) := by
      rw [h4]
      exact isStoppingTime_piecewise h1 h3 h1 (fun ω ↦ le_firstAfter) (fun ω ↦ le_rfl) h2
    refine ⟨h5, ?_⟩
    have h6 : stageEvent X α β κ s E (k + 1) = stageEvent X α β κ s E k ∩
        {ω | 2 * valueAt X (stageTime X α β κ s E k) ω ≤
          valueAt X (stageTime X α β κ s E (k + 1)) ω} :=
      Set.ext fun ω ↦ mem_stageEvent_succ
    have h7 := h1.measurableSpace_mono h5 (stageTime_le_succ k)
    rw [h6]
    exact (h7 _ h2).inter (measurableSet_le
      (((measurable_valueAt h1 hX).mono h7 le_rfl).const_mul 2) (measurable_valueAt h5 hX))

end SpatioTemporalDrift
