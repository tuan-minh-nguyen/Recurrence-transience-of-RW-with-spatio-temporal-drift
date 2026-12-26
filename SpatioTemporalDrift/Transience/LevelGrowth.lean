module

public import SpatioTemporalDrift.Transience.Horizon
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The failure probabilities of Lemma 3.2 along a path

The estimates of Lemma 3.2 that follow (36) concern the values of the times `S_k` and the levels
`x_k` along one path. Let `S_{i+1} ≤ S_i + H_i` and `x_{i+1} ≥ 2 x_i` for `i < k`, where `H_i` is
the horizon for `S_i` and `x_i`, and let `x_0 ≥ R (1 + S_0) ^ (β / (1 + α))` with `R ≥ 1`. We show

* `one_add_rpow_le`: `(1 + S_k) ^ (1 - β) ≤ (1 + S_0) ^ (1 - β) + C x_k ^ (1 - α)`;
* `exists_failure_bound`: the bound `K H_k / x_k²` of (36) is at most `C (2 ^ k R) ^ (-ε)`;
* `exists_sum_failure_le`: the sum over `k` of these bounds is at most `1 / 2` for large `R`. -/

public section

open Filter
open scoped Topology

namespace SpatioTemporalDrift

variable {α β κ K R : ℝ} {k : ℕ} {S : ℕ → ℕ} {v : ℕ → ℝ}

/-- `(A + B) ^ q ≤ 2 ^ q (A ^ q + B ^ q)` for `q ≥ 0`. -/
theorem add_rpow_le_two_rpow_mul {A B q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : 0 ≤ q) :
    (A + B) ^ q ≤ 2 ^ q * (A ^ q + B ^ q) := by
  have h1 : 0 ≤ A ^ q := Real.rpow_nonneg hA q
  have h2 : 0 ≤ B ^ q := Real.rpow_nonneg hB q
  have h3 : (0 : ℝ) ≤ 2 ^ q := by positivity
  rcases le_total A B with h | h
  · calc (A + B) ^ q ≤ (2 * B) ^ q := Real.rpow_le_rpow (by positivity) (by linarith) hq
      _ = 2 ^ q * B ^ q := Real.mul_rpow two_pos.le hB
      _ ≤ _ := by gcongr; linarith
  · calc (A + B) ^ q ≤ (2 * A) ^ q := Real.rpow_le_rpow (by positivity) (by linarith) hq
      _ = 2 ^ q * A ^ q := Real.mul_rpow two_pos.le hA
      _ ≤ _ := by gcongr; linarith

/-- By (34) the levels at least double: `x_i ≥ 2 ^ i x_0`. -/
theorem two_pow_mul_le (hv : ∀ i < k, 2 * v i ≤ v (i + 1)) : ∀ i ≤ k, 2 ^ i * v 0 ≤ v i := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := hv i (by omega)
    calc 2 ^ (i + 1) * v 0 = 2 * (2 ^ i * v 0) := by ring
      _ ≤ 2 * v i := by linarith
      _ ≤ v (i + 1) := h2

theorem one_le_level (hv0 : 1 ≤ v 0) (hv : ∀ i < k, 2 * v i ≤ v (i + 1)) (i : ℕ) (hi : i ≤ k) :
    1 ≤ v i := by
  refine le_trans ?_ (two_pow_mul_le hv i hi)
  have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
  nlinarith

/-- The time comparison: `(1 + S_i) ^ (1 - β) ≤ (1 + S_0) ^ (1 - β) + C₁ x_i ^ (1 - α)` with
`C₁ = (κ + 1) / (2 ^ (1 - α) - 1)`. -/
theorem one_add_rpow_le (hα : α < 1) (hβ : 0 ≤ β) (hβ1 : β < 1) (hκ : 0 ≤ κ) (hv0 : 1 ≤ v 0)
    (hv : ∀ i < k, 2 * v i ≤ v (i + 1))
    (hS : ∀ i < k, S (i + 1) ≤ S i + horizon β (S i) (κ * v i ^ (1 - α))) :
    ∀ i ≤ k, (1 + (S i : ℝ)) ^ (1 - β) ≤
      (1 + (S 0 : ℝ)) ^ (1 - β) + (κ + 1) / (2 ^ (1 - α) - 1) * v i ^ (1 - α) := by
  have hθ : 0 < 1 - α := by linarith
  have h2θ : (1 : ℝ) < 2 ^ (1 - α) := Real.one_lt_rpow one_lt_two hθ
  have hC : 0 ≤ (κ + 1) / (2 ^ (1 - α) - 1) := div_nonneg (by linarith) (by linarith)
  intro i hi
  induction i with
  | zero =>
    have h1 : 0 ≤ v 0 ^ (1 - α) := Real.rpow_nonneg (by linarith) _
    nlinarith [mul_nonneg hC h1]
  | succ i ih =>
    have h1 := ih (by omega)
    have hvi := one_le_level hv0 hv i (by omega)
    have hvi0 : 0 < v i := by linarith
    have h2 : 1 ≤ v i ^ (1 - α) := Real.one_le_rpow hvi hθ.le
    have h3 : 0 ≤ κ * v i ^ (1 - α) := by positivity
    have h4 : (S (i + 1) : ℝ) ≤ S i + horizon β (S i) (κ * v i ^ (1 - α)) := by
      exact_mod_cast hS i (by omega)
    have h5 : (1 + (S (i + 1) : ℝ)) ^ (1 - β) ≤
        (1 + (S i : ℝ) + horizon β (S i) (κ * v i ^ (1 - α))) ^ (1 - β) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have h6 := rpow_add_sub_le hβ hβ1 (S i) (horizon β (S i) (κ * v i ^ (1 - α)))
    have h7 := powSum_horizon_le hβ hβ1 (S i) h3
    -- `C₁ + κ + 1 = 2 ^ (1 - α) C₁`
    have h8 : (κ + 1) / (2 ^ (1 - α) - 1) + (κ + 1) =
        (κ + 1) / (2 ^ (1 - α) - 1) * 2 ^ (1 - α) := by
      have : (2 : ℝ) ^ (1 - α) - 1 ≠ 0 := by linarith
      field_simp
      ring
    have h9 : 2 ^ (1 - α) * v i ^ (1 - α) ≤ v (i + 1) ^ (1 - α) := by
      rw [← Real.mul_rpow two_pos.le hvi0.le]
      exact Real.rpow_le_rpow (by positivity) (hv i (by omega)) hθ.le
    calc (1 + (S (i + 1) : ℝ)) ^ (1 - β)
        ≤ (1 + (S i : ℝ)) ^ (1 - β) + (κ + 1) * v i ^ (1 - α) := by nlinarith
      _ ≤ (1 + (S 0 : ℝ)) ^ (1 - β) + (κ + 1) / (2 ^ (1 - α) - 1) * v i ^ (1 - α) +
            (κ + 1) * v i ^ (1 - α) := by linarith
      _ = (1 + (S 0 : ℝ)) ^ (1 - β) +
            ((κ + 1) / (2 ^ (1 - α) - 1) + (κ + 1)) * v i ^ (1 - α) := by ring
      _ = (1 + (S 0 : ℝ)) ^ (1 - β) +
            (κ + 1) / (2 ^ (1 - α) - 1) * (2 ^ (1 - α) * v i ^ (1 - α)) := by rw [h8]; ring
      _ ≤ _ := by gcongr

/-- The bound for the horizon at stage `k`:
`H_k / x_k² ≤ C ((1 + S_0) ^ β x_k ^ (-(1 + α)) + x_k ^ (-(1 + α - 2β) / (1 - β)))`. -/
theorem exists_horizon_div_sq_le (hα : α < 1) (hβ : 0 ≤ β) (hβ1 : β < 1) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (S : ℕ → ℕ) (v : ℕ → ℝ), 1 ≤ v 0 →
      (∀ i < k, 2 * v i ≤ v (i + 1)) →
      (∀ i < k, S (i + 1) ≤ S i + horizon β (S i) (κ * v i ^ (1 - α))) →
      horizon β (S k) (κ * v k ^ (1 - α)) / v k ^ 2 ≤
        C * ((1 + (S 0 : ℝ)) ^ β * v k ^ (-(1 + α)) + v k ^ (-((1 + α - 2 * β) / (1 - β)))) := by
  have hθ : 0 < 1 - α := by linarith
  have hη : 0 < 1 - β := by linarith
  have hq : 0 ≤ β / (1 - β) := by positivity
  have h2θ : (1 : ℝ) < 2 ^ (1 - α) := Real.one_lt_rpow one_lt_two hθ
  set C₁ := (κ + 1) / (2 ^ (1 - α) - 1) with hC₁
  have hC₁0 : 0 ≤ C₁ := div_nonneg (by linarith) (by linarith)
  set a₁ := 2 * (κ + 1) * 2 ^ (β / (1 - β)) with ha₁
  set a₂ := (2 * (κ + 1)) ^ (1 / (1 - β)) with ha₂
  have ha₁0 : 0 < a₁ := by positivity
  have ha₂0 : 0 < a₂ := by positivity
  refine ⟨a₁ * (1 + C₁ ^ (β / (1 - β))) + a₂, by positivity, fun k S v hv0 hv hS ↦ ?_⟩
  have hvk := one_le_level hv0 hv k le_rfl
  have hvk0 : 0 < v k := by linarith
  have hS0 : (0 : ℝ) < 1 + S 0 := by positivity
  have hSk : (0 : ℝ) < 1 + S k := by positivity
  -- `(1 + S_k) ^ β ≤ 2 ^ q ((1 + S_0) ^ β + C₁ ^ q x_k ^ ((1 - α) q))` with `q = β / (1 - β)`
  have h1 : (1 + (S k : ℝ)) ^ β ≤ 2 ^ (β / (1 - β)) * ((1 + (S 0 : ℝ)) ^ β +
      C₁ ^ (β / (1 - β)) * v k ^ ((1 - α) * (β / (1 - β)))) := by
    have h2 := one_add_rpow_le hα hβ hβ1 hκ hv0 hv hS k le_rfl
    have h3 : ∀ u : ℝ, 0 < u → u ^ β = (u ^ (1 - β)) ^ (β / (1 - β)) := by
      intro u hu
      rw [← Real.rpow_mul hu.le, mul_div_cancel₀ _ hη.ne']
    calc (1 + (S k : ℝ)) ^ β = ((1 + (S k : ℝ)) ^ (1 - β)) ^ (β / (1 - β)) := h3 _ hSk
      _ ≤ ((1 + (S 0 : ℝ)) ^ (1 - β) + C₁ * v k ^ (1 - α)) ^ (β / (1 - β)) :=
          Real.rpow_le_rpow (by positivity) h2 hq
      _ ≤ 2 ^ (β / (1 - β)) * (((1 + (S 0 : ℝ)) ^ (1 - β)) ^ (β / (1 - β)) +
            (C₁ * v k ^ (1 - α)) ^ (β / (1 - β))) :=
          add_rpow_le_two_rpow_mul (by positivity) (by positivity) hq
      _ = _ := by
          rw [← h3 _ hS0, Real.mul_rpow hC₁0 (by positivity), ← Real.rpow_mul hvk0.le]
  -- `κ x_k ^ (1 - α) + 1 ≤ (κ + 1) x_k ^ (1 - α)`
  have h2 : 1 ≤ v k ^ (1 - α) := Real.one_le_rpow hvk hθ.le
  have h3 : κ * v k ^ (1 - α) + 1 ≤ (κ + 1) * v k ^ (1 - α) := by nlinarith
  have h4 := horizon_le hβ hβ1 (S k) (by positivity : 0 ≤ κ * v k ^ (1 - α))
  have h5 : (horizon β (S k) (κ * v k ^ (1 - α)) : ℝ) ≤
      a₁ * v k ^ (1 - α) * ((1 + (S 0 : ℝ)) ^ β +
        C₁ ^ (β / (1 - β)) * v k ^ ((1 - α) * (β / (1 - β)))) +
      a₂ * v k ^ ((1 - α) / (1 - β)) := by
    refine h4.trans (add_le_add ?_ ?_)
    · calc 2 * (κ * v k ^ (1 - α) + 1) * (1 + (S k : ℝ)) ^ β
          ≤ 2 * ((κ + 1) * v k ^ (1 - α)) * (2 ^ (β / (1 - β)) * ((1 + (S 0 : ℝ)) ^ β +
              C₁ ^ (β / (1 - β)) * v k ^ ((1 - α) * (β / (1 - β))))) := by gcongr
        _ = _ := by rw [ha₁]; ring
    · calc (2 * (κ * v k ^ (1 - α) + 1)) ^ (1 / (1 - β))
          ≤ (2 * (κ + 1) * v k ^ (1 - α)) ^ (1 / (1 - β)) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            linarith
        _ = _ := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hvk0.le,
              mul_one_div]
  -- division by `x_k²`
  have h6 : ∀ p : ℝ, v k ^ p / v k ^ 2 = v k ^ (p - 2) := by
    intro p
    rw [Real.rpow_sub hvk0]
    norm_num
  have h7 : 1 - α - 2 = -(1 + α) := by ring
  have h8 : (1 - α) / (1 - β) - 2 = -((1 + α - 2 * β) / (1 - β)) := by
    field_simp
    ring
  have h9 : (1 - α) + (1 - α) * (β / (1 - β)) = (1 - α) / (1 - β) := by
    field_simp
    ring
  have h10 : 0 ≤ (1 + (S 0 : ℝ)) ^ β * v k ^ (-(1 + α)) := by positivity
  have h11 : 0 ≤ v k ^ (-((1 + α - 2 * β) / (1 - β))) := by positivity
  have h12 : 0 ≤ C₁ ^ (β / (1 - β)) := by positivity
  calc (horizon β (S k) (κ * v k ^ (1 - α)) : ℝ) / v k ^ 2
      ≤ (a₁ * v k ^ (1 - α) * ((1 + (S 0 : ℝ)) ^ β +
          C₁ ^ (β / (1 - β)) * v k ^ ((1 - α) * (β / (1 - β)))) +
        a₂ * v k ^ ((1 - α) / (1 - β))) / v k ^ 2 := by gcongr
    _ = a₁ * ((1 + (S 0 : ℝ)) ^ β * (v k ^ (1 - α) / v k ^ 2)) +
        a₁ * C₁ ^ (β / (1 - β)) * ((v k ^ (1 - α) * v k ^ ((1 - α) * (β / (1 - β)))) / v k ^ 2) +
        a₂ * (v k ^ ((1 - α) / (1 - β)) / v k ^ 2) := by ring
    _ = a₁ * ((1 + (S 0 : ℝ)) ^ β * v k ^ (-(1 + α))) +
        a₁ * C₁ ^ (β / (1 - β)) * v k ^ (-((1 + α - 2 * β) / (1 - β))) +
        a₂ * v k ^ (-((1 + α - 2 * β) / (1 - β))) := by
        rw [← Real.rpow_add hvk0, h9, h6, h6, h7, h8]
    _ ≤ (a₁ * (1 + C₁ ^ (β / (1 - β))) + a₂) * ((1 + (S 0 : ℝ)) ^ β * v k ^ (-(1 + α)) +
        v k ^ (-((1 + α - 2 * β) / (1 - β)))) := by
        have h13 : 0 ≤ a₁ * C₁ ^ (β / (1 - β)) * ((1 + (S 0 : ℝ)) ^ β * v k ^ (-(1 + α))) := by
          positivity
        have h14 : 0 ≤ a₂ * ((1 + (S 0 : ℝ)) ^ β * v k ^ (-(1 + α))) := by positivity
        have h15 : 0 ≤ a₁ * v k ^ (-((1 + α - 2 * β) / (1 - β))) := by positivity
        linarith

/-- If `x_0 ≥ R (1 + S_0) ^ (β / (1 + α))` with `R ≥ 1`, then the bound `K H_k / x_k²` of (36) is at
most `C (2 ^ k R) ^ (-ε)`, where `ε = min (1 + α, (1 + α - 2β) / (1 - β)) > 0`. -/
theorem exists_failure_bound (hα : α ∈ Set.Ioo (-1) 1) (hβ : 0 ≤ β) (hβ' : β < (α + 1) / 2)
    (hκ : 0 ≤ κ) (hK : 0 ≤ K) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (R : ℝ) (k : ℕ) (S : ℕ → ℕ) (v : ℕ → ℝ), 1 ≤ R →
      R * (1 + (S 0 : ℝ)) ^ (β / (1 + α)) ≤ v 0 → (∀ i < k, 2 * v i ≤ v (i + 1)) →
      (∀ i < k, S (i + 1) ≤ S i + horizon β (S i) (κ * v i ^ (1 - α))) →
      K * horizon β (S k) (κ * v k ^ (1 - α)) / v k ^ 2 ≤ C * (2 ^ k * R) ^ (-ε) := by
  obtain ⟨hα1, hα2⟩ := hα
  have hβ1 : β < 1 := by linarith
  have h1α : 0 < 1 + α := by linarith
  have hδ : 0 < (1 + α - 2 * β) / (1 - β) := div_pos (by linarith) (by linarith)
  obtain ⟨C, hC, h⟩ := exists_horizon_div_sq_le hα2 hβ hβ1 hκ
  refine ⟨2 * K * C + 1, min (1 + α) ((1 + α - 2 * β) / (1 - β)), by positivity, lt_min h1α hδ,
    fun R k S v hR hRv hv hS ↦ ?_⟩
  have hS0 : (0 : ℝ) < 1 + S 0 := by positivity
  have h1 : 1 ≤ (1 + (S 0 : ℝ)) ^ (β / (1 + α)) :=
    Real.one_le_rpow (by linarith [(Nat.cast_nonneg (S 0) : (0 : ℝ) ≤ S 0)]) (by positivity)
  have hv0 : 1 ≤ v 0 := by nlinarith
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hkR : 1 ≤ 2 ^ k * R := by nlinarith
  have hkR0 : 0 < 2 ^ k * R := by linarith
  have h2 := h k S v hv0 hv hS
  -- `x_k ≥ 2 ^ k R (1 + S_0) ^ (β / (1 + α))`
  have h3 : 2 ^ k * R * (1 + (S 0 : ℝ)) ^ (β / (1 + α)) ≤ v k := by
    calc 2 ^ k * R * (1 + (S 0 : ℝ)) ^ (β / (1 + α))
        = 2 ^ k * (R * (1 + (S 0 : ℝ)) ^ (β / (1 + α))) := by ring
      _ ≤ 2 ^ k * v 0 := by gcongr
      _ ≤ v k := two_pow_mul_le hv k le_rfl
  have h4 : 2 ^ k * R ≤ v k := le_trans (le_mul_of_one_le_right hkR0.le h1) h3
  have hexp : ∀ p, min (1 + α) ((1 + α - 2 * β) / (1 - β)) ≤ p →
      (2 ^ k * R) ^ (-p) ≤ (2 ^ k * R) ^ (-min (1 + α) ((1 + α - 2 * β) / (1 - β))) :=
    fun p hp ↦ Real.rpow_le_rpow_of_exponent_le hkR (by linarith)
  have h5 : (1 + (S 0 : ℝ)) ^ β * v k ^ (-(1 + α)) ≤
      (2 ^ k * R) ^ (-min (1 + α) ((1 + α - 2 * β) / (1 - β))) := by
    refine le_trans ?_ (hexp _ (min_le_left _ _))
    calc (1 + (S 0 : ℝ)) ^ β * v k ^ (-(1 + α))
        ≤ (1 + (S 0 : ℝ)) ^ β *
            (2 ^ k * R * (1 + (S 0 : ℝ)) ^ (β / (1 + α))) ^ (-(1 + α)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
      _ = (2 ^ k * R) ^ (-(1 + α)) := by
          rw [Real.mul_rpow hkR0.le (by positivity), ← Real.rpow_mul hS0.le,
            show β / (1 + α) * -(1 + α) = -β by field_simp, Real.rpow_neg hS0.le]
          field_simp
  have h6 : v k ^ (-((1 + α - 2 * β) / (1 - β))) ≤
      (2 ^ k * R) ^ (-min (1 + α) ((1 + α - 2 * β) / (1 - β))) :=
    (Real.rpow_le_rpow_of_nonpos hkR0 h4 (by linarith)).trans (hexp _ (min_le_right _ _))
  have h7 : 0 ≤ (2 ^ k * R) ^ (-min (1 + α) ((1 + α - 2 * β) / (1 - β))) := by positivity
  calc K * horizon β (S k) (κ * v k ^ (1 - α)) / v k ^ 2
      = K * (horizon β (S k) (κ * v k ^ (1 - α)) / v k ^ 2) := by ring
    _ ≤ K * (C * ((2 ^ k * R) ^ (-min (1 + α) ((1 + α - 2 * β) / (1 - β))) +
          (2 ^ k * R) ^ (-min (1 + α) ((1 + α - 2 * β) / (1 - β))))) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) hK
        exact mul_le_mul_of_nonneg_left (add_le_add h5 h6) hC.le
    _ ≤ _ := by nlinarith

/-- For large `R` the geometric series of the bounds `C (2 ^ k R) ^ (-ε)` is at most `1 / 2`. -/
theorem exists_sum_failure_le {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (R₁ : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ R₁ ≤ R ∧ ∀ m : ℕ, ∑ k ∈ Finset.range m, C * (2 ^ k * R) ^ (-ε) ≤ 1 / 2 := by
  have hq0 : (0 : ℝ) < 2 ^ (-ε) := by positivity
  have hq1 : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1 : Tendsto (fun R : ℝ ↦ C / (1 - 2 ^ (-ε)) * R ^ (-ε)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hε).const_mul (C / (1 - (2 : ℝ) ^ (-ε)))
  obtain ⟨R, hR1, hR2⟩ := ((h1.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)).and
    (eventually_ge_atTop (max 1 R₁))).exists
  have hR : 1 ≤ R := (le_max_left _ _).trans hR2
  have hR0 : 0 < R := by linarith
  refine ⟨R, hR, (le_max_right _ _).trans hR2, fun m ↦ ?_⟩
  have h2 : ∀ k : ℕ, C * (2 ^ k * R) ^ (-ε) = C * R ^ (-ε) * (2 ^ (-ε)) ^ k := by
    intro k
    rw [Real.mul_rpow (by positivity) hR0.le, ← Real.rpow_natCast 2 k, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) k, ← Real.rpow_mul two_pos.le, mul_comm (k : ℝ)]
    ring
  simp_rw [h2]
  rw [← Finset.mul_sum]
  have h3 : ∑ k ∈ Finset.range m, ((2 : ℝ) ^ (-ε)) ^ k ≤ 1 / (1 - 2 ^ (-ε)) := by
    rw [one_div, ← tsum_geometric_of_lt_one hq0.le hq1]
    exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ fun k _ ↦ by positivity
  calc C * R ^ (-ε) * ∑ k ∈ Finset.range m, ((2 : ℝ) ^ (-ε)) ^ k
      ≤ C * R ^ (-ε) * (1 / (1 - 2 ^ (-ε))) := by gcongr
    _ = C / (1 - 2 ^ (-ε)) * R ^ (-ε) := by ring
    _ ≤ 1 / 2 := hR1

end SpatioTemporalDrift
