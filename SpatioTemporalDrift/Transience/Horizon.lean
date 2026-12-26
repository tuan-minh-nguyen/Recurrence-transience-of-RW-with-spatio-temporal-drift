module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The horizons `H_k` of Lemma 3.2

For `β ∈ [0, 1)`, a time `S` and a number `y` let `H` be the least `m ≥ 1` with
`∑_{ℓ < m} (1 + S + ℓ) ^ (-β) ≥ y` (`horizon β S y`). In Lemma 3.2 this is used with `S = S_k` and
`y = ρ⁻¹ 2 ^ (|α| + 2) x_k ^ (1 - α)`.

* `powSum_horizon_le`: by minimality, `∑_{ℓ < H} (1 + S + ℓ) ^ (-β) ≤ y + 1`;
* `horizon_le`: the bound (37) for `H`;
* `rpow_add_sub_le`: `(1 + S + m) ^ (1 - β) - (1 + S) ^ (1 - β) ≤ ∑_{ℓ < m} (1 + S + ℓ) ^ (-β)`. -/

public section

open Filter
open scoped Topology

namespace SpatioTemporalDrift

/-- `∑_{ℓ < m} (1 + S + ℓ) ^ (-β)`. -/
@[expose] noncomputable def powSum (β : ℝ) (S m : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range m, (1 + (S : ℝ) + ℓ) ^ (-β)

/-- The least `m ≥ 1` with `∑_{ℓ < m} (1 + S + ℓ) ^ (-β) ≥ y`. -/
@[expose] noncomputable def horizon (β : ℝ) (S : ℕ) (y : ℝ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ y ≤ powSum β S m}

variable {β y : ℝ} {S m : ℕ}

/-- Every term of the sum is at least the last one. -/
theorem mul_rpow_neg_le_powSum (hβ : 0 ≤ β) (S : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    m * ((S : ℝ) + m) ^ (-β) ≤ powSum β S m := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc (m : ℝ) * ((S : ℝ) + m) ^ (-β) = ∑ _ℓ ∈ Finset.range m, ((S : ℝ) + m) ^ (-β) := by simp
    _ ≤ powSum β S m := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have h1 : (ℓ : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hℓ
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- Since `β < 1`, the sums diverge. -/
theorem exists_le_powSum (hβ : 0 ≤ β) (hβ1 : β < 1) (S : ℕ) (y : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ y ≤ powSum β S m := by
  have h1 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-β) * (m : ℝ) ^ (1 - β)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (Real.rpow_pos_of_pos two_pos _)
  obtain ⟨m, hm1, hm2⟩ := (h1.eventually_ge_atTop y |>.and
    (eventually_ge_atTop (max 1 S))).exists
  have hm3 : 1 ≤ m := (le_max_left _ _).trans hm2
  have hm4 : (S : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm3
  refine ⟨m, hm3, hm1.trans (le_trans ?_ (mul_rpow_neg_le_powSum hβ S hm3))⟩
  calc (2 : ℝ) ^ (-β) * (m : ℝ) ^ (1 - β) = m * (2 * (m : ℝ)) ^ (-β) := by
        rw [Real.mul_rpow two_pos.le hm0.le, sub_eq_add_neg, Real.rpow_add hm0, Real.rpow_one]
        ring
    _ ≤ m * ((S : ℝ) + m) ^ (-β) := by
        refine mul_le_mul_of_nonneg_left ?_ hm0.le
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

theorem horizon_mem (hβ : 0 ≤ β) (hβ1 : β < 1) (S : ℕ) (y : ℝ) :
    1 ≤ horizon β S y ∧ y ≤ powSum β S (horizon β S y) :=
  Nat.sInf_mem (exists_le_powSum hβ hβ1 S y)

theorem horizon_mono (hβ : 0 ≤ β) (hβ1 : β < 1) (S : ℕ) : Monotone (horizon β S) := by
  intro y y' hy
  have h := horizon_mem hβ hβ1 S y'
  exact Nat.sInf_le ⟨h.1, hy.trans h.2⟩

theorem powSum_succ (β : ℝ) (S m : ℕ) :
    powSum β S (m + 1) = powSum β S m + (1 + (S : ℝ) + m) ^ (-β) :=
  Finset.sum_range_succ _ _

/-- By the minimality of the horizon the sum exceeds `y` by at most `1`. -/
theorem powSum_horizon_le (hβ : 0 ≤ β) (hβ1 : β < 1) (S : ℕ) (hy : 0 ≤ y) :
    powSum β S (horizon β S y) ≤ y + 1 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.one_le_iff_ne_zero.1 (horizon_mem hβ hβ1 S y).1)
  have h1 : powSum β S n ≤ y := by
    rcases Nat.eq_zero_or_pos n with h2 | h2
    · simp [h2, powSum, hy]
    · by_contra! h3
      have h4 : horizon β S y ≤ n := Nat.sInf_le ⟨h2, h3.le⟩
      omega
  rw [hn, powSum_succ]
  have h2 : (1 + (S : ℝ) + n) ^ (-β) ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg S
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  linarith

/-- The bound (37): `H ≤ 2 (y + 1) (1 + S) ^ β + (2 (y + 1)) ^ (1 / (1 - β))`. -/
theorem horizon_le (hβ : 0 ≤ β) (hβ1 : β < 1) (S : ℕ) (hy : 0 ≤ y) :
    (horizon β S y : ℝ) ≤ 2 * (y + 1) * (1 + (S : ℝ)) ^ β + (2 * (y + 1)) ^ (1 / (1 - β)) := by
  set H := horizon β S y with hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast (horizon_mem hβ hβ1 S y).1
  have hH0 : (0 : ℝ) < H := by linarith
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  -- `H (S + H) ^ (-β) ≤ y + 1`
  have h1 : (H : ℝ) ≤ (y + 1) * ((S : ℝ) + H) ^ β := by
    have h2 := (mul_rpow_neg_le_powSum hβ S (horizon_mem hβ hβ1 S y).1).trans
      (powSum_horizon_le hβ hβ1 S hy)
    rw [← hH, Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h2
    exact h2
  have h2 : ((S : ℝ) + H) ^ β ≤ (1 + (S : ℝ)) ^ β + (H : ℝ) ^ β :=
    (Real.rpow_le_rpow (by positivity) (by linarith) hβ).trans
      (Real.rpow_add_le_add_rpow (by positivity) hH0.le hβ hβ1.le)
  have h3 : 0 ≤ (1 + (S : ℝ)) ^ β := by positivity
  have h4 : 0 ≤ (2 * (y + 1)) ^ (1 / (1 - β)) := by positivity
  rcases le_total ((H : ℝ) ^ β) ((1 + (S : ℝ)) ^ β) with h5 | h5
  · calc (H : ℝ) ≤ (y + 1) * ((1 + (S : ℝ)) ^ β + (H : ℝ) ^ β) := h1.trans (by gcongr)
      _ ≤ (y + 1) * ((1 + (S : ℝ)) ^ β + (1 + (S : ℝ)) ^ β) := by gcongr
      _ = 2 * (y + 1) * (1 + (S : ℝ)) ^ β := by ring
      _ ≤ _ := le_add_of_nonneg_right h4
  · -- here `H ^ (1 - β) ≤ 2 (y + 1)`
    have h6 : (H : ℝ) ≤ 2 * (y + 1) * (H : ℝ) ^ β := by
      calc (H : ℝ) ≤ (y + 1) * ((1 + (S : ℝ)) ^ β + (H : ℝ) ^ β) := h1.trans (by gcongr)
        _ ≤ (y + 1) * ((H : ℝ) ^ β + (H : ℝ) ^ β) := by gcongr
        _ = 2 * (y + 1) * (H : ℝ) ^ β := by ring
    have h7 : (H : ℝ) ^ (1 - β) ≤ 2 * (y + 1) := by
      rw [Real.rpow_sub hH0, Real.rpow_one, div_le_iff₀ (by positivity)]
      exact h6
    have h8 : (H : ℝ) ≤ (2 * (y + 1)) ^ (1 / (1 - β)) := by
      calc (H : ℝ) = ((H : ℝ) ^ (1 - β)) ^ (1 / (1 - β)) := by
            rw [← Real.rpow_mul hH0.le, mul_one_div_cancel (by linarith), Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h7 (by
            have : 0 < 1 - β := by linarith
            positivity)
    exact h8.trans (le_add_of_nonneg_left (by positivity))

/-- The comparison of the clock `t ^ (1 - β)` with the sums `∑ (1 + S + ℓ) ^ (-β)`. -/
theorem rpow_add_sub_le (hβ : 0 ≤ β) (hβ1 : β < 1) (S m : ℕ) :
    (1 + (S : ℝ) + m) ^ (1 - β) - (1 + (S : ℝ)) ^ (1 - β) ≤ powSum β S m := by
  induction m with
  | zero => simp [powSum]
  | succ m ih =>
    have hu : (0 : ℝ) < 1 + S + m := by positivity
    have h1 : (1 + (S : ℝ) + (m + 1 : ℕ)) ^ (1 - β) - (1 + (S : ℝ) + m) ^ (1 - β) ≤
        (1 + (S : ℝ) + m) ^ (-β) := by
      have h2 : 1 + (S : ℝ) + (m + 1 : ℕ) = (1 + (S : ℝ) + m) * (1 + 1 / (1 + (S : ℝ) + m)) := by
        push_cast
        field_simp
        ring
      have h3 : (1 + 1 / (1 + (S : ℝ) + m)) ^ (1 - β) ≤ 1 + (1 - β) * (1 / (1 + (S : ℝ) + m)) :=
        rpow_one_add_le_one_add_mul_self (by linarith [one_div_pos.2 hu]) (by linarith)
          (by linarith)
      have h4 : (1 + (S : ℝ) + m) ^ (1 - β) = (1 + (S : ℝ) + m) * (1 + (S : ℝ) + m) ^ (-β) := by
        rw [sub_eq_add_neg, Real.rpow_add hu, Real.rpow_one]
      have h5 : 0 ≤ (1 + (S : ℝ) + m) ^ (-β) := Real.rpow_nonneg hu.le _
      have h6 : 0 ≤ (1 + (S : ℝ) + m) ^ (1 - β) := Real.rpow_nonneg hu.le _
      rw [h2, Real.mul_rpow hu.le (by positivity)]
      calc (1 + (S : ℝ) + m) ^ (1 - β) * (1 + 1 / (1 + (S : ℝ) + m)) ^ (1 - β) -
            (1 + (S : ℝ) + m) ^ (1 - β)
          ≤ (1 + (S : ℝ) + m) ^ (1 - β) * (1 + (1 - β) * (1 / (1 + (S : ℝ) + m))) -
            (1 + (S : ℝ) + m) ^ (1 - β) := by gcongr
        _ = (1 - β) * (1 + (S : ℝ) + m) ^ (-β) := by
            rw [h4]
            field_simp
            ring
        _ ≤ (1 + (S : ℝ) + m) ^ (-β) := mul_le_of_le_one_left h5 (by linarith)
    rw [powSum_succ]
    linarith

end SpatioTemporalDrift
