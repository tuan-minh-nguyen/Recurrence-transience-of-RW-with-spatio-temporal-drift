module

public import SpatioTemporalDrift.StoppingConditional

/-! # Entrance times and the waiting times of Theorem 1.2

* `exists_phase`, `exists_entranceTime_eq`: a time `v + 1` with `X_{v+1} ≤ a`, and `X_v > a` or
  `v = 0`, is one of the entrance times `σ_j`, `j ≥ 1`;
* `ae_exists_above`: by (H3) every sojourn in `[0, a]` that begins at a finite `σ_i` ends almost
  surely;
* `condLExp_wait_le`: (43). If a stopping time `S` is almost surely an entrance time whenever it is
  finite, then `𝔼(T - S | ℱ_S) ≤ C` on `{S < ∞}` for `T = inf {t ≥ S : X_t > a}`. Indeed, on
  `{S = σ_i < ∞}` we have `T = ζ_i`. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a : ℝ}

/-- The process enters `[0, a]` at time `v + 1`. -/
@[expose] def entersAt (X : ℕ → Ω → ℝ) (a : ℝ) (v : ℕ) : Set Ω :=
  {ω | X (v + 1) ω ≤ a ∧ (v = 0 ∨ a < X v ω)}

theorem lt_nextEntrance_iff {s : ℕ∞} {ω : Ω} {n : ℕ} :
    (n : ℕ∞) < nextEntrance X a s ω ↔ ∀ t ≤ n, s < t → a < X t ω := by
  rw [← not_le, nextEntrance_le_iff]
  push Not
  rfl

theorem lt_nextExit_iff {s : ℕ∞} {ω : Ω} {n : ℕ} :
    (n : ℕ∞) < nextExit X a s ω ↔ ∀ t ≤ n, s ≤ t → X t ω ≤ a := by
  rw [← not_le, nextExit_le_iff]
  push Not
  rfl

/-- At every time `u` the process is either between `ζ_j` and `σ_{j+1}` for some `j`, or between
`σ_{j+1}` and `ζ_{j+1}` for some `j`. -/
theorem exists_phase (X : ℕ → Ω → ℝ) (a : ℝ) (ω : Ω) (u : ℕ) :
    (∃ j, exitTime X a j ω ≤ u ∧ (u : ℕ∞) < entranceTime X a (j + 1) ω) ∨
      ∃ j, entranceTime X a (j + 1) ω ≤ u ∧ (u : ℕ∞) < exitTime X a (j + 1) ω := by
  induction u with
  | zero =>
    refine Or.inl ⟨0, le_rfl, ?_⟩
    rw [entranceTime_succ, lt_nextEntrance_iff]
    intro t ht h0
    obtain rfl : t = 0 := Nat.le_zero.1 ht
    exact absurd h0 (by simp [exitTime])
  | succ u ih =>
    have hcast : ∀ {x : ℕ∞}, x ≤ (u : ℕ∞) → x < ((u + 1 : ℕ) : ℕ∞) := fun {x} hx ↦
      lt_of_le_of_lt hx (by exact_mod_cast Nat.lt_succ_self u)
    have hle : ∀ {x : ℕ∞}, (u : ℕ∞) < x → ((u + 1 : ℕ) : ℕ∞) ≤ x := fun {x} hx ↦ by
      have := Order.add_one_le_of_lt hx
      exact_mod_cast this
    rcases ih with ⟨j, hj1, hj2⟩ | ⟨j, hj1, hj2⟩
    · rcases le_or_gt (X (u + 1) ω) a with hX | hX
      · refine Or.inr ⟨j, ?_, ?_⟩
        · rw [entranceTime_succ, nextEntrance_le_iff]
          exact ⟨u + 1, le_rfl, hcast hj1, hX⟩
        · rw [exitTime_succ, lt_nextExit_iff]
          intro t ht htσ
          have h1 : ((u + 1 : ℕ) : ℕ∞) ≤ t := (hle hj2).trans htσ
          have h2 : u + 1 ≤ t := by exact_mod_cast h1
          obtain rfl : t = u + 1 := le_antisymm ht h2
          exact hX
      · refine Or.inl ⟨j, (hcast hj1).le, ?_⟩
        rw [entranceTime_succ, lt_nextEntrance_iff] at hj2 ⊢
        intro t ht htζ
        rcases Nat.lt_or_ge t (u + 1) with h | h
        · exact hj2 t (Nat.lt_succ_iff.1 h) htζ
        · obtain rfl : t = u + 1 := le_antisymm ht h
          exact hX
    · rcases le_or_gt (X (u + 1) ω) a with hX | hX
      · refine Or.inr ⟨j, (hcast hj1).le, ?_⟩
        rw [exitTime_succ, lt_nextExit_iff] at hj2 ⊢
        intro t ht htσ
        rcases Nat.lt_or_ge t (u + 1) with h | h
        · exact hj2 t (Nat.lt_succ_iff.1 h) htσ
        · obtain rfl : t = u + 1 := le_antisymm ht h
          exact hX
      · refine Or.inl ⟨j + 1, ?_, ?_⟩
        · rw [exitTime_succ, nextExit_le_iff]
          exact ⟨u + 1, le_rfl, (hcast hj1).le, hX⟩
        · rw [entranceTime_succ, lt_nextEntrance_iff]
          intro t ht htζ
          have h1 : ((u + 1 : ℕ) : ℕ∞) < t := (hle hj2).trans_lt htζ
          have h2 : u + 1 < t := by exact_mod_cast h1
          omega

/-- If the process enters `[0, a]` at time `v + 1`, then `v + 1 = σ_{j+1}` for some `j`. -/
theorem exists_entranceTime_eq {ω : Ω} {v : ℕ} (hω : ω ∈ entersAt X a v) :
    ∃ j, entranceTime X a (j + 1) ω = ((v + 1 : ℕ) : ℕ∞) := by
  obtain ⟨hX, hv⟩ := hω
  have hlt : ((v : ℕ) : ℕ∞) < ((v + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self v
  rcases exists_phase X a ω v with ⟨j, hj1, hj2⟩ | ⟨j, hj1, hj2⟩
  · refine ⟨j, le_antisymm ?_ ?_⟩
    · rw [entranceTime_succ, nextEntrance_le_iff]
      exact ⟨v + 1, le_rfl, hj1.trans_lt hlt, hX⟩
    · have := Order.add_one_le_of_lt hj2
      exact_mod_cast this
  · exfalso
    rw [exitTime_succ, lt_nextExit_iff] at hj2
    have h1 := hj2 v le_rfl hj1
    rcases hv with rfl | hv
    · rw [entranceTime_succ, nextEntrance_le_iff] at hj1
      obtain ⟨t, ht, h0, -⟩ := hj1
      obtain rfl : t = 0 := Nat.le_zero.1 ht
      exact absurd h0 (by simp)
    · linarith

/-- `inf {t ≥ U : X_t ≤ a}`. -/
@[expose] noncomputable def nextBelow (X : ℕ → Ω → ℝ) (a : ℝ) (U : Ω → ℕ∞) : Ω → ℕ∞ :=
  firstAfter (fun t ↦ {ω | X t ω ≤ a}) U

/-- `inf {t ≥ S : X_t > a}`. -/
@[expose] noncomputable def nextAbove (X : ℕ → Ω → ℝ) (a : ℝ) (S : Ω → ℕ∞) : Ω → ℕ∞ :=
  firstAfter (fun t ↦ {ω | a < X t ω}) S

theorem isStoppingTime_nextBelow (hX : Adapted ℱ X) (a : ℝ) {U : Ω → ℕ∞}
    (hU : IsStoppingTime ℱ U) : IsStoppingTime ℱ (nextBelow X a U) :=
  isStoppingTime_firstAfter fun t ↦ (hU.measurableSet_le t).inter
    (measurableSet_le (hX t) measurable_const)

theorem isStoppingTime_nextAbove (hX : Adapted ℱ X) (a : ℝ) {S : Ω → ℕ∞}
    (hS : IsStoppingTime ℱ S) : IsStoppingTime ℱ (nextAbove X a S) :=
  isStoppingTime_firstAfter fun t ↦ (hS.measurableSet_le t).inter
    (measurableSet_lt measurable_const (hX t))

/-- (38): the mean duration of the `i`-th sojourn is at most `C`, given `ℱ_{σ_i}`. -/
@[expose] def SojournBound (μ : Measure Ω) (hX : Adapted ℱ X) (a : ℝ) (C : ℝ≥0) : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∀ᵐ ω ∂μ, entranceTime X a i ω < ⊤ →
    (μ⁻[fun ω ↦ (sojournTime X a i ω : ℝ≥0∞) |
      (isStoppingTime_entranceTime hX a i).measurableSpace]) ω ≤ C

theorem measurable_sojournTime (hX : Adapted ℱ X) (a : ℝ) (i : ℕ) :
    Measurable (sojournTime X a i) :=
  measurable_sub_of_isStoppingTime (isStoppingTime_exitTime hX a i)
    (isStoppingTime_entranceTime hX a i)

/-- By (H3) every sojourn ends almost surely: if `X_n ≤ a` for some `n ≥ 1`, then `X_t > a` for some
`t ≥ n`. -/
theorem ae_exists_above [IsProbabilityMeasure μ] (hX : Adapted ℱ X) {C : ℝ≥0}
    (h3 : SojournBound μ hX a C) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → X n ω ≤ a → ∃ t, n ≤ t ∧ a < X t ω := by
  have h1 : ∀ᵐ ω ∂μ, ∀ i : ℕ, entranceTime X a (i + 1) ω < ⊤ →
      sojournTime X a (i + 1) ω < ⊤ := by
    refine ae_all_iff.2 fun i ↦ ?_
    have hσ := isStoppingTime_entranceTime hX a (i + 1)
    refine ae_lt_top_of_condLExp_lt_top (μ := μ) hσ.measurableSpace_le
      (measurable_sojournTime hX a (i + 1))
      (measurable_self_of_isStoppingTime hσ (MeasurableSet.of_discrete (s := Set.Iio ⊤))) ?_
    filter_upwards [h3 (i + 1) (Nat.le_add_left 1 i)] with ω hω hωσ
    exact (hω hωσ).trans_lt ENNReal.coe_lt_top
  filter_upwards [h1] with ω hω n hn hXn
  rcases exists_phase X a ω n with ⟨j, hj1, hj2⟩ | ⟨j, hj1, hj2⟩
  · -- between `ζ_j` and `σ_{j+1}` the process is above `a`
    exfalso
    rw [entranceTime_succ, lt_nextEntrance_iff] at hj2
    rcases hj1.lt_or_eq with h2 | h2
    · exact absurd (hj2 n le_rfl h2) (not_lt.2 hXn)
    · cases j with
      | zero =>
        have h4 : (n : ℕ∞) = 0 := h2.symm
        have h5 : n = 0 := by exact_mod_cast h4
        omega
      | succ j =>
        rw [exitTime_succ] at h2
        have h4 : nextExit X a (entranceTime X a (j + 1) ω) ω =
            firstAfter (fun t ↦ {ω | a < X t ω}) (entranceTime X a (j + 1)) ω := rfl
        rw [h4] at h2
        exact absurd (of_firstAfter_eq h2).2.1 (not_lt.2 hXn)
  · -- the sojourn that begins at `σ_{j+1}` ends
    have h2 := hω j (hj1.trans_lt (ENat.natCast_lt_top n))
    obtain ⟨p, hp⟩ := ENat.ne_top_iff_exists.1 (hj1.trans_lt (ENat.natCast_lt_top n)).ne
    have h4 : exitTime X a (j + 1) ω < ⊤ := by
      by_contra h5
      unfold sojournTime at h2
      rw [not_lt_top_iff.1 h5, ← hp] at h2
      simp at h2
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 h4.ne
    refine ⟨t, ?_, ?_⟩
    · rw [← ht] at hj2
      exact_mod_cast hj2.le
    · have h5 : firstAfter (fun t ↦ {ω | a < X t ω}) (entranceTime X a (j + 1)) ω = t := ht.symm
      exact (of_firstAfter_eq h5).2.1

/-- (43): if `S` is almost surely one of the entrance times `σ_i`, `i ≥ 1`, whenever it is finite,
then the waiting time until the process exceeds `a` has conditional mean at most `C` given `ℱ_S`. -/
theorem condLExp_wait_le [IsProbabilityMeasure μ] (hX : Adapted ℱ X) {C : ℝ≥0}
    (h3 : SojournBound μ hX a C) {S : Ω → ℕ∞} (hS : IsStoppingTime ℱ S)
    (hent : ∀ᵐ ω ∂μ, ∀ n : ℕ, S ω = n → ∃ i, entranceTime X a (i + 1) ω = n) :
    ∀ᵐ ω ∂μ, S ω < ⊤ →
      (μ⁻[fun ω ↦ ((nextAbove X a S ω - S ω : ℕ∞) : ℝ≥0∞) | hS.measurableSpace]) ω ≤ C := by
  have hσ := isStoppingTime_entranceTime hX a
  -- on `{S = n}` and on `{σ_i = n}` we may condition on `ℱ_n`
  have h1 := condLExp_stoppingTime_eq (μ := μ) hS
    fun ω ↦ ((nextAbove X a S ω - S ω : ℕ∞) : ℝ≥0∞)
  have h2 : ∀ᵐ ω ∂μ, ∀ i n : ℕ, entranceTime X a (i + 1) ω = n →
      (μ⁻[fun ω ↦ (sojournTime X a (i + 1) ω : ℝ≥0∞) | (hσ (i + 1)).measurableSpace]) ω =
        (μ⁻[fun ω ↦ (sojournTime X a (i + 1) ω : ℝ≥0∞) | ℱ n]) ω :=
    ae_all_iff.2 fun i ↦ condLExp_stoppingTime_eq (hσ (i + 1)) _
  -- on `{S = n = σ_i}` the waiting time is the sojourn time `R_i`
  have h4 : ∀ᵐ ω ∂μ, ∀ i n : ℕ, ω ∈ {ω | S ω = n} ∩ {ω | entranceTime X a (i + 1) ω = n} →
      (μ⁻[fun ω ↦ ((nextAbove X a S ω - S ω : ℕ∞) : ℝ≥0∞) | ℱ n]) ω =
        (μ⁻[fun ω ↦ (sojournTime X a (i + 1) ω : ℝ≥0∞) | ℱ n]) ω := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun n ↦ ?_
    refine condLExp_congr_on (ℱ.le n) ((measurableSet_eq_natCast hS n).inter
      (measurableSet_eq_natCast (hσ (i + 1)) n)) fun ω hω ↦ ?_
    have h5 : nextAbove X a S ω = exitTime X a (i + 1) ω := by
      rw [exitTime_succ, hω.2.out]
      change firstAfter (fun t ↦ {ω | a < X t ω}) S ω =
        firstAfter (fun t ↦ {ω | a < X t ω}) (fun _ ↦ (n : ℕ∞)) ω
      exact firstAfter_congr hω.1 fun t _ ↦ Iff.rfl
    unfold sojournTime
    rw [h5, hω.1.out, hω.2.out]
  have h5 : ∀ᵐ ω ∂μ, ∀ i : ℕ, entranceTime X a (i + 1) ω < ⊤ →
      (μ⁻[fun ω ↦ (sojournTime X a (i + 1) ω : ℝ≥0∞) | (hσ (i + 1)).measurableSpace]) ω ≤ C :=
    ae_all_iff.2 fun i ↦ h3 (i + 1) (Nat.le_add_left 1 i)
  filter_upwards [h1, h2, h4, h5, hent] with ω hω1 hω2 hω4 hω5 hω6 hωS
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hωS.ne
  obtain ⟨i, hi⟩ := hω6 n hn.symm
  rw [hω1 n hn.symm, hω4 i n ⟨hn.symm, hi⟩, ← hω2 i n hi]
  exact hω5 i (by rw [hi]; exact ENat.natCast_lt_top n)

end SpatioTemporalDrift
