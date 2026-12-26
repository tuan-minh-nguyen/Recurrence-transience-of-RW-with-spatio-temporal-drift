module

public import SpatioTemporalDrift.ConditionalStep
public import SpatioTemporalDrift.Exit
public import SpatioTemporalDrift.Moments
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Return to the diffusive scale

This file contains the content of Lemma 2.1 of the manuscript: when `2 β ≥ 1 + α`, there is a
deterministic `r ≥ 1` such that, almost surely, after every time `m ≥ t₀` there is a time `t ≥ m`
with `X_t² ≤ r t`. -/

public section

open Filter MeasureTheory
open scoped Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a : ℝ}

/-- The choice of the constant `r`. -/
theorem exists_forall_add_rpow_le {s : ℝ} (hs : s < 1) (K ρ R : ℝ) (hρ : 0 < ρ) :
    ∃ r : ℝ, 1 ≤ r ∧ R ≤ r ∧ ∀ y, r ≤ y → K + 2 * ρ * y ^ s ≤ y / 2 := by
  have h1 : Tendsto (fun y : ℝ ↦ y ^ (-(1 - s))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have h2 : ∀ᶠ y : ℝ in atTop, K + 2 * ρ * y ^ s ≤ y / 2 := by
    filter_upwards [h1.eventually_le_const (show (0 : ℝ) < 1 / (8 * ρ) by positivity),
      eventually_ge_atTop (4 * K), eventually_gt_atTop 0] with y hy hyK hy0
    have hs' : y ^ s = y ^ (-(1 - s)) * y := by
      rw [← Real.rpow_add_one hy0.ne']
      congr 1
      ring
    have h3 : 2 * ρ * y ^ s ≤ 2 * ρ * (1 / (8 * ρ) * y) := by
      rw [hs']
      gcongr
    have h4 : 2 * ρ * (1 / (8 * ρ) * y) = y / 4 := by field_simp; ring
    linarith
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 h2
  exact ⟨max r₀ (max 1 R), (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), fun y hy ↦ hr₀ y ((le_max_left _ _).trans hy)⟩

/-- The scalar estimate behind the supermartingale property of `X_t² / t` above the level `r`. -/
theorem sq_div_step_le {α β ρ x t d v K r : ℝ} (hx : 0 < x) (ht : 1 ≤ t) (hβ : (1 + α) / 2 ≤ β)
    (hρ : 0 < ρ) (hd : d ≤ ρ * (x ^ α / t ^ β)) (hv : v ≤ K)
    (hr : ∀ y, r ≤ y → K + 2 * ρ * y ^ ((1 + α) / 2) ≤ y / 2) (hxr : r * t < x ^ 2) :
    x ^ 2 / (t + 1) + 2 * x / (t + 1) * d + 1 / (t + 1) * v ≤ x ^ 2 / t - r / 2 / (t + 1) := by
  have ht0 : 0 < t := by linarith
  set y := x ^ 2 / t with hy
  have hy0 : 0 < y := by positivity
  have hyr : r < y := by rwa [hy, lt_div_iff₀ ht0]
  have hxy : x ^ 2 = t * y := by rw [hy]; field_simp
  have h1 : x * (x ^ α / t ^ β) ≤ y ^ ((1 + α) / 2) := by
    have h2 : x * x ^ α = t ^ ((1 + α) / 2) * y ^ ((1 + α) / 2) := by
      rw [← Real.mul_rpow ht0.le hy0.le, ← hxy, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
      rw [show ((2 : ℕ) : ℝ) * ((1 + α) / 2) = 1 + α by push_cast; ring, Real.rpow_add hx,
        Real.rpow_one]
    have h3 : t ^ ((1 + α) / 2) ≤ t ^ β := Real.rpow_le_rpow_of_exponent_le ht hβ
    have h4 : 0 < t ^ β := Real.rpow_pos_of_pos ht0 β
    have h5 : 0 ≤ y ^ ((1 + α) / 2) := Real.rpow_nonneg hy0.le _
    rw [← mul_div_assoc, h2, div_le_iff₀ h4, mul_comm]
    gcongr
  have h6 : 2 * x * d ≤ 2 * ρ * y ^ ((1 + α) / 2) := by
    calc 2 * x * d ≤ 2 * x * (ρ * (x ^ α / t ^ β)) := by gcongr
      _ = 2 * ρ * (x * (x ^ α / t ^ β)) := by ring
      _ ≤ 2 * ρ * y ^ ((1 + α) / 2) := by gcongr
  have h7 := hr y hyr.le
  have h8 : x ^ 2 + 2 * x * d + v ≤ x ^ 2 + y - r / 2 := by linarith
  calc x ^ 2 / (t + 1) + 2 * x / (t + 1) * d + 1 / (t + 1) * v
      = (x ^ 2 + 2 * x * d + v) / (t + 1) := by ring
    _ ≤ (x ^ 2 + y - r / 2) / (t + 1) := by gcongr
    _ = y - r / 2 / (t + 1) := by rw [hxy]; field_simp

/-- **Lemma 2.1**, in the form used below. There is a deterministic `r ≥ 1` such that, almost surely,
for every `m ≥ t₀` there is a time `t ≥ m` with `X_t² ≤ r t`. -/
theorem exists_ae_forall_exists_sq_le [IsProbabilityMeasure μ] (hX : Adapted ℱ X)
    (hnonneg : ∀ t ω, 0 ≤ X t ω) {x₀ : ℝ} (hx₀ : ∀ ω, X 0 ω = x₀) (ha : 0 < a) {α β ρ : ℝ}
    (hα : α < 1) (hβ : (1 + α) / 2 ≤ β) (hρ : 0 < ρ) (h1 : HypothesisH1 μ ℱ X) {t₀ : ℕ}
    (ht₀ : 1 ≤ t₀)
    (hdrift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω →
      (μ[increment X t | ℱ t]) ω ≤ ρ * (X t ω ^ α / (t : ℝ) ^ β)) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ᵐ ω ∂μ, ∀ m, t₀ ≤ m → ∃ t, m ≤ t ∧ X t ω ^ 2 ≤ r * t := by
  obtain ⟨K, hK0, hK⟩ := h1.exists_condExp_sq_le hX
  obtain ⟨r, hr1, hra, hr⟩ :=
    exists_forall_add_rpow_le (s := (1 + α) / 2) (by linarith) K ρ (a ^ 2) hρ
  have hr0 : 0 < r := by linarith
  refine ⟨r, hr1, ae_all_iff.2 fun m ↦ ?_⟩
  by_cases hm : t₀ ≤ m
  swap
  · exact Eventually.of_forall fun ω h ↦ absurd h hm
  have hsq : ∀ t, Integrable (fun ω ↦ X t ω ^ 2) μ := fun t ↦ (h1.memLp hX hx₀ t).integrable_sq
  -- the event that the process stays above the parabola up to time `m + k`
  set S : ℕ → Set Ω := fun k ↦ {ω | ∀ j ≤ k, r * ((m + j : ℕ) : ℝ) < X (m + j) ω ^ 2} with hSdef
  have hSF : ∀ k, MeasurableSet[ℱ (m + k)] (S k) := by
    intro k
    have : S k = ⋂ j ∈ Set.Iic k, {ω | r * ((m + j : ℕ) : ℝ) < X (m + j) ω ^ 2} := by
      ext ω
      simp [hSdef]
    rw [this]
    refine MeasurableSet.biInter (Set.to_countable _) fun j hj ↦ ?_
    exact ℱ.mono (Nat.add_le_add_left hj m) _
      (measurableSet_lt measurable_const ((hX (m + j)).pow_const 2))
  have hSm : ∀ k, MeasurableSet (S k) := fun k ↦ ℱ.le _ _ (hSF k)
  have hSanti : ∀ k, S (k + 1) ⊆ S k := fun k ω hω j hj ↦ hω j (hj.trans (Nat.le_succ k))
  have hzero : μ (⋂ k, S k) = 0 := by
    refine measure_iInter_eq_zero hSm hSanti
      (f := fun k ω ↦ X (m + k) ω ^ 2 / ((m + k : ℕ) : ℝ)) (fun k ↦ (hsq _).div_const _)
      (fun k ω ↦ by positivity) (h := fun _ ↦ r / 2) (integrable_const _) (fun _ _ ↦ by positivity)
      (c := fun k ↦ 1 / (((m + k : ℕ) : ℝ) + 1)) (fun k ↦ by positivity) ?_ fun k ↦ ?_
    · have h2 := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
        (show (0 : ℝ) < 1 / (m + 1) by positivity)
      refine tendsto_atTop_mono (fun n ↦ ?_) h2
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [div_mul_div_comm, one_mul]
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · set t := m + k with ht
      have htt₀ : t₀ ≤ t := hm.trans (Nat.le_add_right m k)
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht₀.trans htt₀
      have hstep := setIntegral_le_of_le_linear (μ := μ) (ℱ.le t) (hSF k)
        (f' := fun ω ↦ X (t + 1) ω ^ 2 / ((t + 1 : ℕ) : ℝ))
        (u := fun ω ↦ X t ω ^ 2 / ((t : ℝ) + 1)) (p := fun ω ↦ 2 * X t ω / ((t : ℝ) + 1))
        (q := fun _ ↦ 1 / ((t : ℝ) + 1)) (D := increment X t)
        (V := fun ω ↦ increment X t ω ^ 2)
        (g := fun ω ↦ X t ω ^ 2 / (t : ℝ) - r / 2 / ((t : ℝ) + 1))
        (((hX t).const_mul 2).div_const _).stronglyMeasurable stronglyMeasurable_const (h1.integrable_increment hX t)
        (h1.integrable_sq_increment hX t) ((hsq _).div_const _).integrableOn
        ((hsq _).div_const _).integrableOn
        (((hsq _).div_const _).sub (integrable_const _)).integrableOn ?_
        ((h1.integrable_sq_increment hX t).const_mul _).integrableOn ?_ ?_
      · have h3 : ∫ ω in S k, (X t ω ^ 2 / (t : ℝ) - r / 2 / ((t : ℝ) + 1)) ∂μ =
            ∫ ω in S k, X t ω ^ 2 / (t : ℝ) ∂μ - 1 / ((t : ℝ) + 1) * ∫ _ in S k, r / 2 ∂μ := by
          rw [integral_sub ((hsq _).div_const _).integrableOn (integrable_const _),
            setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
          ring
        rw [h3] at hstep
        have h4 : (fun ω ↦ X (m + (k + 1)) ω ^ 2 / ((m + (k + 1) : ℕ) : ℝ)) =
            fun ω ↦ X (t + 1) ω ^ 2 / ((t + 1 : ℕ) : ℝ) := rfl
        simp only [h4]
        linarith
      · have h5 : Integrable (fun ω ↦ X t ω * increment X t ω) μ :=
          (h1.memLp hX hx₀ t).integrable_mul (h1.memLp_increment hX t)
        refine ((h5.const_mul (2 / ((t : ℝ) + 1))).congr (Eventually.of_forall fun ω ↦ ?_)).integrableOn
        simp only
        ring
      · refine Eventually.of_forall fun ω _ ↦ le_of_eq ?_
        have h6 : X (t + 1) ω = X t ω + increment X t ω := by simp [increment]
        rw [h6]
        push_cast
        ring
      · filter_upwards [hdrift t htt₀, hK t] with ω hω hωK hωS
        have h7 : r * (t : ℝ) < X t ω ^ 2 := hωS k le_rfl
        have h8 : a < X t ω := by
          refine lt_of_pow_lt_pow_left₀ 2 (hnonneg t ω) (lt_of_le_of_lt ?_ h7)
          nlinarith
        exact sq_div_step_le (ha.trans h8) ht1 hβ hρ (hω h8.le) hωK hr h7
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with ω hω _
  simp only [Set.mem_iInter, not_forall] at hω
  obtain ⟨k, hk⟩ := hω
  simp only [hSdef, Set.mem_ofPred_eq, not_forall, not_lt] at hk
  obtain ⟨j, -, hj⟩ := hk
  exact ⟨m + j, Nat.le_add_right m j, hj⟩

end SpatioTemporalDrift
