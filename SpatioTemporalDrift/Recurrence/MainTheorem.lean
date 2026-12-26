module

public import SpatioTemporalDrift.Recurrence.DiffusiveScale
public import SpatioTemporalDrift.Recurrence.IntervalExit

/-! # Theorem 1.1: recurrence

We follow the proof of Theorem 1.1 of the manuscript. Let `r` be the constant of Lemma 2.1, and let
`N₀` and `ν` be the constants of Lemma 2.2 for `c = ρ (4 r) ^ β`, `θ = min α 0` and `γ = 1 / 2`.

* `trialStart` and `trialExit` are the stopping times `s_j` and `τ_j` of (19);
* `drift_le_of_sq_le` is the comparison of drifts that follows from (21);
* `exists_trial` is the estimate (22): `ℙ(H_j | ℱ_{s_j}) ≥ ν` for `H_j = {τ_j < ∞, X_{τ_j} < a}`;
* `recurrence` is **Theorem 1.1**. -/

public section

open Filter MeasureTheory
open scoped ENNReal ProbabilityTheory Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a : ℝ}

/-- An event that holds almost surely has probability one. -/
theorem measure_setOf_eq_one_of_ae [IsProbabilityMeasure μ] {P : Ω → Prop}
    (h : ∀ᵐ ω ∂μ, P ω) : μ {ω | P ω} = 1 :=
  (measure_congr (eventuallyEq_univ.2 h)).trans measure_univ

/-! ### The stopping times -/

/-- The level `N_j` of the trial that begins at `s = s_j`: `N_0` on `{X_s < a}` and
`max {N_0, 2 X_s}` on `{X_s ≥ a}`. -/
noncomputable def trialLevel (X : ℕ → Ω → ℝ) (a N₀ : ℝ) (s : Ω → ℕ∞) (ω : Ω) : ℝ :=
  if valueAt X s ω < a then N₀ else max N₀ (2 * valueAt X s ω)

/-- The end `τ_j` of the trial that begins at `s = s_j`: `s` on `{X_s < a}` and
`inf {t > s : X_t < a or X_t > N_j}` on `{X_s ≥ a}`. -/
noncomputable def trialExit (X : ℕ → Ω → ℝ) (a N₀ : ℝ) (s : Ω → ℕ∞) (ω : Ω) : ℕ∞ :=
  if valueAt X s ω < a then s ω else intervalExit X a (trialLevel X a N₀ s) s ω

/-- The times `s_j` (with the index shifted by one): the first time after `T₀` with `Y_t ≤ r`, and
then the first time after `τ_j + 1` with `Y_t ≤ r`. -/
noncomputable def trialStart (X : ℕ → Ω → ℝ) (a r N₀ : ℝ) (T₀ : ℕ) : ℕ → Ω → ℕ∞
  | 0 => diffusiveTime X r fun _ ↦ (T₀ : ℕ∞)
  | j + 1 => diffusiveTime X r fun ω ↦ trialExit X a N₀ (trialStart X a r N₀ T₀ j) ω + (1 : ℕ)

section StoppingTimes

variable {s : Ω → ℕ∞} {N₀ r : ℝ} {T₀ : ℕ}

theorem le_intervalExit (X : ℕ → Ω → ℝ) (a : ℝ) (N : Ω → ℝ) (s : Ω → ℕ∞) (ω : Ω) :
    s ω ≤ intervalExit X a N s ω :=
  le_iInf₂ fun _ h ↦ h.1.le

theorem le_trialExit (X : ℕ → Ω → ℝ) (a N₀ : ℝ) (s : Ω → ℕ∞) (ω : Ω) :
    s ω ≤ trialExit X a N₀ s ω := by
  unfold trialExit
  split_ifs
  · exact le_rfl
  · exact le_intervalExit _ _ _ _ ω

theorem measurable_trialLevel (hX : Adapted ℱ X) (a N₀ : ℝ) (hs : IsStoppingTime ℱ s) :
    Measurable[hs.measurableSpace] (trialLevel X a N₀ s) := by
  have hXs := measurable_valueAt hs hX
  exact Measurable.ite (measurableSet_lt hXs measurable_const) measurable_const
    (measurable_const.max (hXs.const_mul 2))

theorem isStoppingTime_trialExit (hX : Adapted ℱ X) (a N₀ : ℝ) (hs : IsStoppingTime ℱ s) :
    IsStoppingTime ℱ (trialExit X a N₀ s) := by
  classical
  have hA : MeasurableSet[hs.measurableSpace] {ω | valueAt X s ω < a} :=
    measurableSet_lt (measurable_valueAt hs hX) measurable_const
  have h := isStoppingTime_piecewise hs hs
    (isStoppingTime_intervalExit hX a hs (measurable_trialLevel hX a N₀ hs)) (fun ω ↦ le_rfl)
    (le_intervalExit X a _ s) hA
  have h2 : trialExit X a N₀ s = {ω | valueAt X s ω < a}.piecewise s
      (intervalExit X a (trialLevel X a N₀ s) s) := by
    ext1 ω
    unfold trialExit Set.piecewise
    rfl
  rw [h2]
  exact h

theorem isStoppingTime_trialStart (hX : Adapted ℱ X) (a r N₀ : ℝ) (T₀ : ℕ) :
    ∀ j, IsStoppingTime ℱ (trialStart X a r N₀ T₀ j)
  | 0 => isStoppingTime_diffusiveTime hX r (isStoppingTime_const ℱ T₀)
  | j + 1 => isStoppingTime_diffusiveTime hX r (isStoppingTime_add_natCast
      (isStoppingTime_trialExit hX a N₀ (isStoppingTime_trialStart hX a r N₀ T₀ j)) 1)

theorem trialExit_add_one_le (X : ℕ → Ω → ℝ) (a r N₀ : ℝ) (T₀ j : ℕ) (ω : Ω) :
    trialExit X a N₀ (trialStart X a r N₀ T₀ j) ω + (1 : ℕ) ≤ trialStart X a r N₀ T₀ (j + 1) ω :=
  le_diffusiveTime X r (fun ω ↦ trialExit X a N₀ (trialStart X a r N₀ T₀ j) ω + (1 : ℕ)) ω

theorem add_le_trialStart (X : ℕ → Ω → ℝ) (a r N₀ : ℝ) (T₀ j : ℕ) (ω : Ω) :
    ((T₀ + j : ℕ) : ℕ∞) ≤ trialStart X a r N₀ T₀ j ω := by
  induction j with
  | zero => exact le_diffusiveTime X r (fun _ ↦ (T₀ : ℕ∞)) ω
  | succ j ih =>
    refine le_trans ?_ (trialExit_add_one_le X a r N₀ T₀ j ω)
    have h1 := ih.trans (le_trialExit X a N₀ _ ω)
    calc ((T₀ + (j + 1) : ℕ) : ℕ∞) = ((T₀ + j : ℕ) : ℕ∞) + (1 : ℕ) := by push_cast; ring
      _ ≤ _ := by gcongr

theorem trialExit_le_trialStart (X : ℕ → Ω → ℝ) (a r N₀ : ℝ) (T₀ : ℕ) {i j : ℕ} (hij : i < j)
    (ω : Ω) : trialExit X a N₀ (trialStart X a r N₀ T₀ i) ω ≤ trialStart X a r N₀ T₀ j ω := by
  induction j, hij using Nat.le_induction with
  | base => exact le_self_add.trans (trialExit_add_one_le X a r N₀ T₀ i ω)
  | succ j _ ih =>
    exact (ih.trans (le_trialExit X a N₀ _ ω)).trans
      (le_self_add.trans (trialExit_add_one_le X a r N₀ T₀ j ω))

/-- `Y ≤ r` at every finite time `s_j`. -/
theorem sq_le_of_diffusiveTime_eq {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (h : diffusiveTime X r s ω = n) : X n ω ^ 2 ≤ r * n := by
  have h1 : scaledSq X n ω ≤ r := (of_firstAfter_eq h).2.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rwa [scaledSq, div_le_iff₀ hn0] at h1

end StoppingTimes

/-! ### One trial -/

/-- If `N² / t ≤ 4 r`, see (21), and `0 < x ≤ N`, then the drift `ρ x ^ α / t ^ β` is at most
`ρ (4 r) ^ β x ^ θ N ^ (-(1 + θ))` with `θ = min α 0`. -/
theorem drift_le_of_sq_le {α β ρ r x t N : ℝ} (hα : -1 < α) (hβ : (1 + α) / 2 ≤ β) (hρ : 0 < ρ)
    (hr : 0 < r) (hx : 0 < x) (ht : 0 < t) (hN : 1 ≤ N) (hNt : N ^ 2 ≤ 4 * r * t) (hxN : x ≤ N) :
    ρ * (x ^ α / t ^ β) ≤ ρ * (4 * r) ^ β * x ^ min α 0 * N ^ (-(1 + min α 0)) := by
  have hβ0 : 0 < β := by linarith
  have hN0 : 0 < N := by linarith
  -- `x ^ α / t ^ β = (N² / t) ^ β x ^ α N ^ (-2β) ≤ (4 r) ^ β x ^ α N ^ (-2β)`
  have h1 : x ^ α / t ^ β = (N ^ 2 / t) ^ β * (x ^ α * N ^ (-(2 * β))) := by
    rw [Real.div_rpow (by positivity) ht.le, Real.rpow_neg hN0.le,
      ← Real.rpow_natCast N 2, ← Real.rpow_mul hN0.le]
    push_cast
    have : N ^ (2 * β) ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
    field_simp
  have h2 : (N ^ 2 / t) ^ β ≤ (4 * r) ^ β :=
    Real.rpow_le_rpow (by positivity) ((div_le_iff₀ ht).2 hNt) hβ0.le
  have h3 : N ^ (-(2 * β)) ≤ N ^ (-(1 + α)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  -- if `α ≥ 0`, then `x ^ α N ^ (-(1 + α)) ≤ N⁻¹`
  have h4 : x ^ α * N ^ (-(1 + α)) ≤ x ^ min α 0 * N ^ (-(1 + min α 0)) := by
    rcases le_total α 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, Real.rpow_zero, one_mul]
      calc x ^ α * N ^ (-(1 + α)) ≤ N ^ α * N ^ (-(1 + α)) := by gcongr
        _ = N ^ (-(1 + (0 : ℝ))) := by rw [← Real.rpow_add hN0]; congr 1; ring
  have h5 : 0 ≤ x ^ α := Real.rpow_nonneg hx.le α
  have h6 : 0 ≤ (4 * r) ^ β := Real.rpow_nonneg (by positivity) β
  have h7 : 0 ≤ N ^ (-(2 * β)) := Real.rpow_nonneg hN0.le _
  calc ρ * (x ^ α / t ^ β) = ρ * ((N ^ 2 / t) ^ β * (x ^ α * N ^ (-(2 * β)))) := by rw [h1]
    _ ≤ ρ * ((4 * r) ^ β * (x ^ min α 0 * N ^ (-(1 + min α 0)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 ((mul_le_mul_of_nonneg_left h3 h5).trans h4)
          (by positivity) h6) hρ.le
    _ = _ := by ring

/-- One trial. For suitable constants `N₀`, `ν > 0` and `T₀ ≥ t₀`, every trial that begins at an almost
surely finite stopping time `s ≥ T₀` with `Y_s ≤ r` ends almost surely at a finite time `τ`, and
`ℙ(τ < ∞, X_τ < a | ℱ_s) ≥ ν`. This is (22). -/
theorem exists_trial [IsProbabilityMeasure μ] (hX : Adapted ℱ X) (hnonneg : ∀ t ω, 0 ≤ X t ω)
    (ha : 0 < a) {α β ρ r : ℝ} (hα : -1 < α) (hβ : (1 + α) / 2 ≤ β) (hρ : 0 < ρ)
    (h1 : HypothesisH1 μ ℱ X) (h2 : HypothesisH2 μ ℱ X a) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (hdrift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω →
      (μ[increment X t | ℱ t]) ω ≤ ρ * (X t ω ^ α / (t : ℝ) ^ β)) (hr : 1 ≤ r) :
    ∃ (N₀ ν : ℝ) (T₀ : ℕ), t₀ ≤ T₀ ∧ 0 < ν ∧ ∀ (s : Ω → ℕ∞) (hs : IsStoppingTime ℱ s),
      (∀ᵐ ω ∂μ, s ω < ⊤) → (∀ ω, (T₀ : ℕ∞) ≤ s ω) →
      (∀ᵐ ω ∂μ, ∀ n : ℕ, s ω = n → X n ω ^ 2 ≤ r * n) →
      (∀ᵐ ω ∂μ, trialExit X a N₀ s ω < ⊤) ∧
      ∀ᵐ ω ∂μ, ν ≤ (μ⟦{ω | trialExit X a N₀ s ω < ⊤ ∧
        valueAt X (trialExit X a N₀ s) ω < a} | hs.measurableSpace⟧) ω := by
  have hr0 : 0 < r := by linarith
  obtain ⟨M, ν, hν, hexit⟩ := exists_interval_exit_on hX hnonneg ha h1 h2
    (θ := min α 0) (c := ρ * (4 * r) ^ β) (γ := 1 / 2)
    ⟨lt_min hα (by norm_num), min_le_right _ _⟩ (by positivity) (by norm_num)
  -- we may assume that `N₀ ≥ 1` and `ν ≤ 1`
  set N₀ : ℝ := max M 1 with hN₀
  refine ⟨N₀, min ν 1, max t₀ ⌈N₀ ^ 2⌉₊, le_max_left _ _, lt_min hν one_pos,
    fun s hs hfin hT₀ hY ↦ ?_⟩
  have hτs := isStoppingTime_trialExit hX a N₀ hs
  have hXs := measurable_valueAt hs hX
  have hA : MeasurableSet[hs.measurableSpace] {ω | a ≤ valueAt X s ω} :=
    measurableSet_le measurable_const hXs
  -- on `{X_s ≥ a}` we apply Lemma 2.2
  have hN : ∀ ω ∈ {ω | a ≤ valueAt X s ω}, trialLevel X a N₀ s ω = max N₀ (2 * valueAt X s ω) :=
    fun ω hω ↦ if_neg (not_lt.2 hω)
  have hτ : ∀ ω ∈ {ω | a ≤ valueAt X s ω},
      trialExit X a N₀ s ω = intervalExit X a (trialLevel X a N₀ s) s ω :=
    fun ω hω ↦ if_neg (not_lt.2 hω)
  obtain ⟨h3, h4⟩ := hexit s hs (trialLevel X a N₀ s) {ω | a ≤ valueAt X s ω} hfin
    (measurable_trialLevel hX a N₀ hs) hA
    (Eventually.of_forall fun ω hω ↦ by
      rw [hN ω hω]
      refine ⟨(le_max_left _ _).trans (le_max_left _ _), hω, ?_⟩
      linarith [le_max_right N₀ (2 * valueAt X s ω)]) (fun t ↦ by
      by_cases ht : t₀ ≤ t
      · filter_upwards [hdrift t ht, hY] with ω hω hωY hωA hst hsτ
        have ht0 : (0 : ℝ) < t := by exact_mod_cast ht₀.trans ht
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top t) hst)
        have hnt : n ≤ t := by rw [← hn] at hst; exact_mod_cast hst
        have hTn : max t₀ ⌈N₀ ^ 2⌉₊ ≤ n := by
          have h5 := hT₀ ω
          rw [← hn] at h5
          exact_mod_cast h5
        have hnt' : (n : ℝ) ≤ t := by exact_mod_cast hnt
        have hXn : valueAt X s ω = X n ω := valueAt_of_eq X hn.symm
        have hωA' : a ≤ X n ω := hXn ▸ hωA
        -- `X_t ∈ [a, N]` for `s ≤ t < τ`
        have hIcc : X t ω ∈ Set.Icc a (trialLevel X a N₀ s ω) := by
          rcases hnt.eq_or_lt with h5 | h5
          · rw [← h5, hN ω hωA, hXn]
            exact ⟨hωA', by linarith [le_max_right N₀ (2 * X n ω)]⟩
          · by_contra h6
            have h7 : intervalExit X a (trialLevel X a N₀ s) s ω ≤ t := by
              refine intervalExit_le_iff.2 ⟨t, le_rfl, by rw [← hn]; exact_mod_cast h5, ?_⟩
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at h6
              exact h6
            exact absurd h7 (not_le.2 hsτ)
        -- the time comparison (21)
        have hNt : trialLevel X a N₀ s ω ^ 2 ≤ 4 * r * t := by
          rw [hN ω hωA, hXn]
          have h5 : N₀ ^ 2 ≤ n := by
            have h6 : ((⌈N₀ ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hTn
            exact (Nat.le_ceil _).trans h6
          have h6 := hωY n hn.symm
          have h7 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have h8 : (n : ℝ) ≤ r * n := le_mul_of_one_le_left h7 hr
          have h9 : r * n ≤ r * t := mul_le_mul_of_nonneg_left hnt' hr0.le
          rcases max_choice N₀ (2 * X n ω) with h10 | h10
          · rw [h10]
            nlinarith
          · rw [h10]
            nlinarith
        have h5 : 1 ≤ trialLevel X a N₀ s ω := by
          rw [hN ω hωA]
          exact (le_max_right _ _).trans (le_max_left _ _)
        exact (hω hIcc.1).trans
          (drift_le_of_sq_le hα hβ hρ hr0 (ha.trans_le hIcc.1) ht0 h5 hNt hIcc.2)
      · refine Eventually.of_forall fun ω _ hst _ ↦ absurd ?_ ht
        have h5 : ((max t₀ ⌈N₀ ^ 2⌉₊ : ℕ) : ℕ∞) ≤ t := (hT₀ ω).trans hst
        exact (le_max_left _ _).trans (by exact_mod_cast h5))
  have hfin' : ∀ᵐ ω ∂μ, trialExit X a N₀ s ω < ⊤ := by
    filter_upwards [h3, hfin] with ω hω hω2
    by_cases hωA : a ≤ valueAt X s ω
    · rw [hτ ω hωA]
      exact hω hωA
    · have h5 : trialExit X a N₀ s ω = s ω := if_pos (not_le.1 hωA)
      rwa [h5]
  refine ⟨hfin', ?_⟩
  have hHm : MeasurableSet {ω | trialExit X a N₀ s ω < ⊤ ∧
      valueAt X (trialExit X a N₀ s) ω < a} :=
    (measurableSet_lt_top hτs).inter (hτs.measurableSpace_le _
      (measurableSet_lt (measurable_valueAt hτs hX) measurable_const))
  have hτi := isStoppingTime_intervalExit hX a hs (measurable_trialLevel hX a N₀ hs)
  have hHm' : MeasurableSet {ω | intervalExit X a (trialLevel X a N₀ s) s ω < ⊤ ∧
      valueAt X (intervalExit X a (trialLevel X a N₀ s) s) ω < a} :=
    (measurableSet_lt_top hτi).inter (hτi.measurableSpace_le _
      (measurableSet_lt (measurable_valueAt hτi hX) measurable_const))
  have h5 := condExp_ae_eq_on (μ := μ) hA ((integrable_const (1 : ℝ)).indicator hHm)
    ((integrable_const (1 : ℝ)).indicator hHm') fun ω hω ↦ by
      refine Set.indicator_eq_indicator ?_ rfl
      simp only [Set.mem_ofPred_eq, valueAt, hτ ω hω]
  -- on `{X_s < a}` the event `H` occurs
  have h6 := condExp_congr_on (μ := μ) hA.compl ((integrable_const (1 : ℝ)).indicator hHm)
    (integrable_const (1 : ℝ)) (by
      filter_upwards [hfin'] with ω hω hωA
      have h7 : valueAt X s ω < a := not_le.1 hωA
      have h8 : trialExit X a N₀ s ω = s ω := if_pos h7
      refine Set.indicator_of_mem (s := {ω | trialExit X a N₀ s ω < ⊤ ∧
        valueAt X (trialExit X a N₀ s) ω < a}) ⟨hω, ?_⟩ _
      have h9 : valueAt X (trialExit X a N₀ s) ω = valueAt X s ω := by simp only [valueAt, h8]
      rwa [h9])
  filter_upwards [h4, h5, h6] with ω hω4 hω5 hω6
  by_cases hωA : ω ∈ {ω | a ≤ valueAt X s ω}
  · rw [hω5 hωA]
    exact (min_le_left _ _).trans (hω4 hωA)
  · rw [hω6 hωA, condExp_const hs.measurableSpace_le]
    exact min_le_right _ _

/-! ### The theorem -/

/-- **Theorem 1.1.** Let `α ∈ (-1, 1)`, `β ≥ (1 + α) / 2` and `ρ > 0`. If the process satisfies (H1)
and (H2), and if for every `t ≥ t₀` its conditional drift is at most `ρ X_t ^ α / t ^ β` almost
surely on `{X_t ≥ a}`, then `ℙ(X_t < a infinitely often) = 1`. -/
theorem recurrence [IsProbabilityMeasure μ] (hX : Adapted ℱ X) (hnonneg : ∀ t ω, 0 ≤ X t ω)
    {x₀ : ℝ} (hx₀ : ∀ ω, X 0 ω = x₀) (ha : 0 < a) {α β ρ : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ici ((1 + α) / 2)) (hρ : 0 < ρ) (h1 : HypothesisH1 μ ℱ X)
    (h2 : HypothesisH2 μ ℱ X a) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (hdrift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω →
      (μ[increment X t | ℱ t]) ω ≤ ρ * (X t ω ^ α / (t : ℝ) ^ β)) :
    IsRecurrent μ X a := by
  -- the constants of Lemmas 2.1 and 2.2
  obtain ⟨r, hr1, hdiff⟩ :=
    exists_diffusiveTime_lt_top hX hnonneg hx₀ ha hα.2 hβ hρ h1 ht₀ hdrift
  obtain ⟨N₀, ν, T₀, hT₀, hν, htrial⟩ := exists_trial hX hnonneg ha hα.1 hβ hρ h1 h2 ht₀ hdrift hr1
  -- the stopping times `s_j` and `τ_j`
  set S := trialStart X a r N₀ T₀ with hS
  have hSst : ∀ j, IsStoppingTime ℱ (S j) := isStoppingTime_trialStart hX a r N₀ T₀
  have hτst : ∀ j, IsStoppingTime ℱ (trialExit X a N₀ (S j)) := fun j ↦
    isStoppingTime_trialExit hX a N₀ (hSst j)
  have hST₀ : ∀ j ω, (T₀ : ℕ∞) ≤ S j ω := fun j ω ↦
    le_trans (by exact_mod_cast Nat.le_add_right T₀ j) (add_le_trialStart X a r N₀ T₀ j ω)
  have hSY : ∀ j ω, ∀ n : ℕ, S j ω = n → X n ω ^ 2 ≤ r * n := by
    intro j ω n hn
    have h3 : 1 ≤ n := by
      have h4 := hST₀ j ω
      rw [hn] at h4
      exact (ht₀.trans hT₀).trans (by exact_mod_cast h4)
    cases j with
    | zero => exact sq_le_of_diffusiveTime_eq h3 hn
    | succ j => exact sq_le_of_diffusiveTime_eq h3 hn
  have hT₀' : (t₀ : ℕ∞) ≤ T₀ := by exact_mod_cast hT₀
  -- by induction, all these times are almost surely finite
  have hSfin : ∀ j, ∀ᵐ ω ∂μ, S j ω < ⊤ := by
    intro j
    induction j with
    | zero =>
      exact hdiff _ (isStoppingTime_const ℱ T₀) (Eventually.of_forall fun _ ↦ ENat.natCast_lt_top T₀)
        (Eventually.of_forall fun _ ↦ hT₀')
    | succ j ih =>
      have h3 := (htrial (S j) (hSst j) ih (hST₀ j) (Eventually.of_forall (hSY j))).1
      refine hdiff _ (isStoppingTime_add_natCast (hτst j) 1) ?_ (Eventually.of_forall fun ω ↦ ?_)
      · filter_upwards [h3] with ω hω
        exact ENat.add_lt_top.2 ⟨hω, ENat.natCast_lt_top 1⟩
      · exact ((hT₀'.trans (hST₀ j ω)).trans (le_trialExit X a N₀ _ ω)).trans le_self_add
  -- the events `H_j` occur infinitely often almost surely
  have hH := ae_frequently_of_le_condExp (μ := μ) (m := fun j ↦ (hSst j).measurableSpace)
    (fun j ↦ (hSst j).measurableSpace_le)
    (H := fun j ↦ {ω | trialExit X a N₀ (S j) ω < ⊤ ∧ valueAt X (trialExit X a N₀ (S j)) ω < a})
    (fun j ↦ (measurableSet_lt_top (hτst j)).inter ((hτst j).measurableSpace_le _
      (measurableSet_lt (measurable_valueAt (hτst j) hX) measurable_const)))
    (fun i j hij ↦ by
      refine (hτst i).measurableSpace_mono (hSst j)
        (trialExit_le_trialStart X a r N₀ T₀ hij) _ (MeasurableSet.inter ?_
          (measurableSet_lt (measurable_valueAt (hτst i) hX) measurable_const))
      exact (hτst i).measurable (MeasurableSet.of_discrete (s := Set.Iio ⊤))) hν
    fun j ↦ (htrial (S j) (hSst j) (hSfin j) (hST₀ j) (Eventually.of_forall (hSY j))).2
  refine measure_setOf_eq_one_of_ae ?_
  filter_upwards [hH] with ω hω
  rw [frequently_atTop] at hω ⊢
  intro m
  obtain ⟨j, hmj, hj1, hj2⟩ := hω m
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hj1.ne
  refine ⟨n, ?_, ?_⟩
  · have h3 := (add_le_trialStart X a r N₀ T₀ j ω).trans (le_trialExit X a N₀ _ ω)
    rw [← hS, ← hn] at h3
    have h4 : T₀ + j ≤ n := by exact_mod_cast h3
    omega
  · rwa [valueAt_of_eq X hn.symm] at hj2

end SpatioTemporalDrift
