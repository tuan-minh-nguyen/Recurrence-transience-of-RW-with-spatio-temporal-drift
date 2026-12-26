module

public import SpatioTemporalDrift.Model
import SpatioTemporalDrift.Recurrence.IntervalExit
import SpatioTemporalDrift.Recurrence.Return

/-! # Theorem 1.1: recurrence

We prove that a random walk whose conditional drift is at most `ρ X_t ^ α / t ^ β` on `{X_t ≥ a}`,
with `-1 < α < 1` and `β ≥ (1 + α) / 2`, is recurrent under (H1) and (H2).

By Lemma 2.1 the process satisfies `X_n² ≤ r n` for infinitely many `n`. At such a time, Lemma 2.2
with the level `N = 2 √(r n)` shows that the process visits `[0, a)` after time `n` with conditional
probability at least `ν`. Lévy's zero-one law concludes. -/

public section

open Filter MeasureTheory
open scoped Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a : ℝ}

/-- An event that holds almost surely has probability one. -/
theorem measure_setOf_eq_one_of_ae [IsProbabilityMeasure μ] {P : Ω → Prop}
    (h : ∀ᵐ ω ∂μ, P ω) : μ {ω | P ω} = 1 :=
  (measure_congr (eventuallyEq_univ.2 h)).trans measure_univ

/-- Below the level `N = 2 √(r n)` and after time `n`, the drift `ρ x ^ α / t ^ β` is at most
`ρ (4 r) ^ β x ^ θ N ^ (-(1 + θ))` with `θ = min α 0`. -/
private theorem drift_le_of_le_level {α β ρ r x n t N : ℝ} (hα : -1 < α) (hβ : (1 + α) / 2 ≤ β)
    (hρ : 0 < ρ) (hr : 0 < r) (hx : 0 < x) (hn : 0 < n) (hnt : n ≤ t) (hN : 1 ≤ N)
    (hNn : N ^ 2 = 4 * r * n) (hxN : x ≤ N) :
    ρ * (x ^ α / t ^ β) ≤ ρ * (4 * r) ^ β * (x ^ min α 0 * N ^ (-(1 + min α 0))) := by
  have hβ0 : 0 < β := by linarith
  have hN0 : 0 < N := by linarith
  have h1 : x ^ α / t ^ β ≤ x ^ α / n ^ β := by gcongr
  have h2 : n ^ β = N ^ (2 * β) / (4 * r) ^ β := by
    have h3 : n = N ^ 2 / (4 * r) := by rw [hNn]; field_simp
    rw [h3, Real.div_rpow (by positivity) (by positivity), Real.rpow_mul hN0.le]
    norm_num
  have h4 : x ^ α / n ^ β = (4 * r) ^ β * (x ^ α * N ^ (-(2 * β))) := by
    rw [h2, Real.rpow_neg hN0.le]
    field_simp
  have h5 : N ^ (-(2 * β)) ≤ N ^ (-(1 + α)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have h6 : x ^ α * N ^ (-(1 + α)) ≤ x ^ min α 0 * N ^ (-(1 + min α 0)) := by
    rcases le_total α 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, Real.rpow_zero, one_mul]
      calc x ^ α * N ^ (-(1 + α)) ≤ N ^ α * N ^ (-(1 + α)) := by gcongr
        _ = N ^ (-(1 + (0 : ℝ))) := by rw [← Real.rpow_add hN0]; congr 1; ring
  calc ρ * (x ^ α / t ^ β) ≤ ρ * ((4 * r) ^ β * (x ^ α * N ^ (-(2 * β)))) := by
        rw [← h4]; gcongr
    _ ≤ ρ * ((4 * r) ^ β * (x ^ min α 0 * N ^ (-(1 + min α 0)))) := by
        have h7 := (mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hx.le α)).trans h6
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h7 (Real.rpow_nonneg (by positivity) β)) hρ.le
    _ = _ := by ring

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
  obtain ⟨hα1, hα2⟩ := hα
  rw [Set.mem_Ici] at hβ
  obtain ⟨r, hr1, hr⟩ := exists_ae_forall_exists_sq_le hX hnonneg hx₀ ha hα2 hβ hρ h1 ht₀ hdrift
  have hr0 : 0 < r := by linarith
  obtain ⟨N₀, ν, hN₀1, hν, hexit⟩ := exists_interval_exit hX hnonneg ha h1 h2
    (θ := min α 0) (c := ρ * (4 * r) ^ β) (γ := 1 / 2)
    ⟨lt_min hα1 (by norm_num), min_le_right _ _⟩ (by positivity) ⟨by norm_num, by norm_num⟩
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (N₀ ^ 2)
  -- the events on which the process is at the diffusive scale
  set G : ℕ → Set Ω := fun n ↦ {ω | X n ω ^ 2 ≤ r * n} with hG
  have hGm : ∀ n, MeasurableSet[ℱ n] (G n) := fun n ↦
    measurableSet_le ((hX n).pow_const 2) measurable_const
  have hfreq : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ω ∈ G n := by
    filter_upwards [hr] with ω hω
    rw [frequently_atTop]
    intro m
    obtain ⟨t, hmt, ht⟩ := hω (max m t₀) (le_max_right _ _)
    exact ⟨t, (le_max_left _ _).trans hmt, ht⟩
  have hvisit : ∀ m, ∀ᵐ ω ∂μ, ω ∈ {ω | ∃ t, m ≤ t ∧ X t ω < a} := by
    intro m
    set E : Set Ω := {ω | ∃ t, m ≤ t ∧ X t ω < a} with hE
    have hEm : MeasurableSet[⨆ n, ℱ n] E := by
      have : E = ⋃ t ∈ Set.Ici m, {ω | X t ω < a} := by
        ext ω
        simp [hE]
      rw [this]
      exact MeasurableSet.biUnion (Set.to_countable _) fun t _ ↦
        le_iSup (fun n ↦ (ℱ n : MeasurableSpace Ω)) t _ (hX t measurableSet_Iio)
    refine ae_mem_of_frequently hEm hGm (lt_min hν one_pos) (n₀ := max m (max t₀ n₁)) ?_ hfreq
    intro n hn A hA hAG
    have hmn : m ≤ n := (le_max_left _ _).trans hn
    have ht₀n : t₀ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hn₁n : n₁ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le ht₀ ht₀n
    have hAm : MeasurableSet A := ℱ.le n A hA
    -- the level `N = 2 √(r n)`
    set N : ℝ := 2 * √(r * n) with hN
    have hNsq : N ^ 2 = 4 * r * n := by
      rw [hN, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hNN₀ : N₀ ≤ N := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [hNsq]
      have : (n₁ : ℝ) ≤ n := by exact_mod_cast hn₁n
      nlinarith
    -- the part of `A` on which the process is above `a`
    have hA₂ : MeasurableSet[ℱ n] (A ∩ {ω | a ≤ X n ω}) :=
      hA.inter (measurableSet_le measurable_const (hX n))
    have h3 := (hexit n (fun _ ↦ N) (A ∩ {ω | a ≤ X n ω}) measurable_const hA₂ ?_ ?_).2
    · have h4 : (A ∩ {ω | a ≤ X n ω}) ∩ exitsBelow X a n (fun _ ↦ N) ⊆
          (A ∩ E) ∩ {ω | a ≤ X n ω} := by
        rintro ω ⟨⟨hωA, hωa⟩, t, hnt, htX, -⟩
        exact ⟨⟨hωA, t, hmn.trans hnt.le, htX⟩, hωa⟩
      have h5 : A \ {ω | a ≤ X n ω} ⊆ (A ∩ E) \ {ω | a ≤ X n ω} := by
        rintro ω ⟨hωA, hωa⟩
        exact ⟨⟨hωA, n, hmn, not_le.1 hωa⟩, hωa⟩
      have hcm : MeasurableSet {ω | a ≤ X n ω} :=
        ℱ.le n _ (measurableSet_le measurable_const (hX n))
      have h6 := measureReal_inter_add_sdiff (μ := μ) (s := A) hcm
      have h7 := measureReal_inter_add_sdiff (μ := μ) (s := A ∩ E) hcm
      have h8 := measureReal_mono (μ := μ) h4
      have h9 := measureReal_mono (μ := μ) h5
      have h10 : min ν 1 * μ.real (A ∩ {ω | a ≤ X n ω}) ≤ ν * μ.real (A ∩ {ω | a ≤ X n ω}) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) measureReal_nonneg
      have h11 : min ν 1 * μ.real (A \ {ω | a ≤ X n ω}) ≤ 1 * μ.real (A \ {ω | a ≤ X n ω}) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) measureReal_nonneg
      rw [← h6, mul_add, ← h7]
      linarith
    · rintro ω ⟨hωA, hωa⟩
      refine ⟨hNN₀, hωa, ?_⟩
      have h4 : X n ω ^ 2 ≤ r * n := hAG hωA
      have h5 : X n ω ≤ √(r * n) := Real.le_sqrt_of_sq_le h4
      rw [hN]
      linarith
    · intro t hnt
      filter_upwards [hdrift t (ht₀n.trans hnt)] with ω hω hωA hωX
      obtain ⟨h4, h5⟩ := hωX t hnt le_rfl
      exact (hω h4).trans (drift_le_of_le_level hα1 hβ hρ hr0 (ha.trans_le h4) hn0
        (by exact_mod_cast hnt) (hN₀1.trans hNN₀) hNsq h5)
  refine measure_setOf_eq_one_of_ae ?_
  filter_upwards [ae_all_iff.2 hvisit] with ω hω
  rw [frequently_atTop]
  intro m
  obtain ⟨t, hmt, ht⟩ := hω m
  exact ⟨t, hmt, ht⟩

end SpatioTemporalDrift
