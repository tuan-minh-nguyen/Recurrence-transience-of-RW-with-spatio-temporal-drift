module

public import SpatioTemporalDrift.Model

/-! # Entrance times, exit times and sojourns

We relate the entrance times `σ_j` and exit times `ζ_j` of `[0, a]` to the times at which the process
enters `[0, a]`: a time `v + 1` with `X_{v+1} ≤ a`, and `X_v > a` or `v = 0`, is one of the entrance
times `σ_j` with `j ≥ 1`. Integrating (H3) then shows that the expected length of the sojourn that
starts at time `v + 1` is at most `C` times the probability that it starts, also after conditioning
on an event in `ℱ_{v+1}`. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a : ℝ}

/-- The process enters `[0, a]` at time `v + 1`. -/
@[expose] def entersAt (X : ℕ → Ω → ℝ) (a : ℝ) (v : ℕ) : Set Ω :=
  {ω | X (v + 1) ω ≤ a ∧ (v = 0 ∨ a < X v ω)}

/-- The process stays in `[0, a]` during the times `v + 1, …, v + 1 + i`. -/
@[expose] def staysBelow (X : ℕ → Ω → ℝ) (a : ℝ) (v i : ℕ) : Set Ω :=
  {ω | ∀ s ≤ i, X (v + 1 + s) ω ≤ a}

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

/-- If `σ_{j+1} = v + 1` and the process stays in `[0, a]` during the times `v + 1, …, v + 1 + i`, then
the sojourn has length at least `i + 1`. -/
theorem add_one_le_sojournTime {ω : Ω} {v i j : ℕ}
    (hj : entranceTime X a (j + 1) ω = ((v + 1 : ℕ) : ℕ∞)) (hω : ω ∈ staysBelow X a v i) :
    ((i + 1 : ℕ) : ℕ∞) ≤ sojournTime X a (j + 1) ω := by
  have h1 : ((v + 1 + i : ℕ) : ℕ∞) < exitTime X a (j + 1) ω := by
    rw [exitTime_succ, lt_nextExit_iff, hj]
    intro t ht hvt
    have h2 : v + 1 ≤ t := by exact_mod_cast hvt
    have := hω (t - (v + 1)) (by omega)
    rwa [Nat.add_sub_cancel' h2] at this
  have h3 : ((v + 1 + i + 1 : ℕ) : ℕ∞) ≤ exitTime X a (j + 1) ω := by
    have := Order.add_one_le_of_lt h1
    exact_mod_cast this
  unfold sojournTime
  rw [hj]
  refine ENat.le_sub_of_add_le_left (ENat.natCast_ne_top _) (le_trans (le_of_eq ?_) h3)
  push_cast
  ring

end SpatioTemporalDrift
