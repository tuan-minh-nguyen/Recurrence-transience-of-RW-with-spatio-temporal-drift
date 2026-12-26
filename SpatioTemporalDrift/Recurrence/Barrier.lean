module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The barrier function for the exit from an interval

For `K > 0` and `0 < p ≤ 1` we use the bounded concave function
`barrier K p N x = 1 - exp (-K (x / N) ^ p)` on `[0, ∞)`. It replaces the function `G` of the
manuscript, which is defined by an integral. The one-step estimate only needs the concavity of
`x ↦ x ^ p` and the inequality `1 - exp (-s) ≤ s - s² / 4` for `s ≤ 2`. -/

public section

open Filter MeasureTheory
open scoped Topology

namespace SpatioTemporalDrift

/-- The barrier function `x ↦ 1 - exp (-K (x / N) ^ p)`. -/
noncomputable def barrier (K p N x : ℝ) : ℝ :=
  1 - Real.exp (-(K * (x / N) ^ p))

/-- The slope of `x ↦ K (x / N) ^ p`. -/
noncomputable def barrierSlope (K p N x : ℝ) : ℝ :=
  K * p * ((x / N) ^ p / x)

/-- The coefficient of the increment in the one-step estimate: the derivative of the barrier
function. -/
noncomputable def barrierLin (K p N x : ℝ) : ℝ :=
  Real.exp (-(K * (x / N) ^ p)) * barrierSlope K p N x

/-- The coefficient of the squared truncated increment in the one-step estimate. -/
noncomputable def barrierQuad (K p N x : ℝ) : ℝ :=
  -(Real.exp (-(K * (x / N) ^ p)) * barrierSlope K p N x ^ 2 / 4)

variable {Ω : Type*} {m : MeasurableSpace Ω} {N Y : Ω → ℝ}

theorem measurable_barrier (K p : ℝ) (hN : Measurable[m] N) (hY : Measurable[m] Y) :
    Measurable[m] fun ω ↦ barrier K p (N ω) (Y ω) := by
  unfold barrier
  fun_prop

theorem measurable_barrierLin (K p : ℝ) (hN : Measurable[m] N) (hY : Measurable[m] Y) :
    Measurable[m] fun ω ↦ barrierLin K p (N ω) (Y ω) := by
  unfold barrierLin barrierSlope
  fun_prop

theorem measurable_barrierQuad (K p : ℝ) (hN : Measurable[m] N) (hY : Measurable[m] Y) :
    Measurable[m] fun ω ↦ barrierQuad K p (N ω) (Y ω) := by
  unfold barrierQuad barrierSlope
  fun_prop

variable {K p L N x a : ℝ}

theorem barrier_nonneg (hK : 0 ≤ K) (hN : 0 ≤ N) (hx : 0 ≤ x) : 0 ≤ barrier K p N x := by
  have : 0 ≤ K * (x / N) ^ p := by positivity
  simp only [barrier, sub_nonneg, Real.exp_le_one_iff]
  linarith

theorem barrier_le_one (K p N x : ℝ) : barrier K p N x ≤ 1 := by
  simp only [barrier]
  linarith [Real.exp_pos (-(K * (x / N) ^ p))]

theorem barrier_le_of_le {γ : ℝ} (hK : 0 ≤ K) (hp : 0 ≤ p) (hN : 0 < N) (hx : 0 ≤ x)
    (h : x ≤ γ * N) : barrier K p N x ≤ 1 - Real.exp (-(K * γ ^ p)) := by
  have h1 : x / N ≤ γ := by rwa [div_le_iff₀ hN]
  have h2 : (x / N) ^ p ≤ γ ^ p := Real.rpow_le_rpow (by positivity) h1 hp
  simp only [barrier]
  gcongr

theorem le_barrier_of_le (hK : 0 ≤ K) (hp : 0 ≤ p) (hN : 0 < N) (h : N ≤ x) :
    1 - Real.exp (-K) ≤ barrier K p N x := by
  have h1 : 1 ≤ x / N := by rwa [le_div_iff₀ hN, one_mul]
  have h2 : 1 ≤ (x / N) ^ p := Real.one_le_rpow h1 hp
  simp only [barrier]
  gcongr
  nlinarith

theorem barrierSlope_nonneg (hK : 0 ≤ K) (hp : 0 ≤ p) (hN : 0 ≤ N) (hx : 0 ≤ x) :
    0 ≤ barrierSlope K p N x := by
  unfold barrierSlope
  positivity

theorem barrierSlope_le {N₀ : ℝ} (hK : 0 ≤ K) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hN₀ : 0 < N₀)
    (hN : N₀ ≤ N) (ha : 0 < a) (hx : a ≤ x) : barrierSlope K p N x ≤ barrierSlope K p N₀ a := by
  have hx0 : 0 < x := ha.trans_le hx
  have hN0 : 0 < N := hN₀.trans_le hN
  have h1 : ∀ {y M : ℝ}, 0 < y → 0 < M → (y / M) ^ p / y = y ^ (p - 1) / M ^ p := by
    intro y M hy hM
    rw [Real.div_rpow hy.le hM.le, Real.rpow_sub_one hy.ne']
    ring
  unfold barrierSlope
  rw [h1 hx0 hN0, h1 ha hN₀]
  have h2 : x ^ (p - 1) ≤ a ^ (p - 1) := Real.rpow_le_rpow_of_nonpos ha hx (by linarith)
  have h3 : N₀ ^ p ≤ N ^ p := Real.rpow_le_rpow hN₀.le hN hp
  have h4 : 0 < N₀ ^ p := Real.rpow_pos_of_pos hN₀ p
  gcongr

/-- For large `N₀` the slope of the barrier function is small on `[a, ∞)`. -/
theorem exists_barrierSlope_mul_le (K L : ℝ) (hp : 0 < p) (ha : 0 < a) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ barrierSlope K p N₀ a * L ≤ 2 := by
  have h1 : Tendsto (fun N : ℝ ↦ K * p * (a ^ p * N ^ (-p) / a) * L) atTop
      (𝓝 (K * p * (a ^ p * 0 / a) * L)) :=
    ((((tendsto_rpow_neg_atTop hp).const_mul _).div_const _).const_mul _).mul_const _
  have h2 : K * p * (a ^ p * 0 / a) * L < 2 := by simp
  obtain ⟨N₀, hN₀, hN₀1⟩ := ((h1.eventually_lt_const h2).and (eventually_ge_atTop 1)).exists
  refine ⟨N₀, hN₀1, ?_⟩
  have h3 : (a / N₀) ^ p = a ^ p * N₀ ^ (-p) := by
    rw [Real.div_rpow ha.le (by linarith), Real.rpow_neg (by linarith)]
    rfl
  unfold barrierSlope
  rw [h3]
  exact hN₀.le

theorem exp_barrier_le_one (hK : 0 ≤ K) (hN : 0 ≤ N) (hx : 0 ≤ x) :
    Real.exp (-(K * (x / N) ^ p)) ≤ 1 := by
  have : 0 ≤ K * (x / N) ^ p := by positivity
  rw [Real.exp_le_one_iff]
  linarith

theorem abs_barrierLin_le {N₀ : ℝ} (hK : 0 ≤ K) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hN₀ : 0 < N₀)
    (hN : N₀ ≤ N) (ha : 0 < a) (hx : a ≤ x) : |barrierLin K p N x| ≤ barrierSlope K p N₀ a := by
  have hx0 : 0 ≤ x := ha.le.trans hx
  have hN0 : 0 ≤ N := hN₀.le.trans hN
  have h1 := barrierSlope_nonneg hK hp hN0 hx0
  unfold barrierLin
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h1)]
  exact (mul_le_of_le_one_left h1 (exp_barrier_le_one hK hN0 hx0)).trans
    (barrierSlope_le hK hp hp1 hN₀ hN ha hx)

theorem abs_barrierQuad_le {N₀ : ℝ} (hK : 0 ≤ K) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hN₀ : 0 < N₀)
    (hN : N₀ ≤ N) (ha : 0 < a) (hx : a ≤ x) :
    |barrierQuad K p N x| ≤ barrierSlope K p N₀ a ^ 2 / 4 := by
  have hx0 : 0 ≤ x := ha.le.trans hx
  have hN0 : 0 ≤ N := hN₀.le.trans hN
  have h1 := barrierSlope_nonneg hK hp hN0 hx0
  have h2 := pow_le_pow_left₀ h1 (barrierSlope_le hK hp hp1 hN₀ hN ha hx) 2
  have h3 := mul_le_of_le_one_left (sq_nonneg (barrierSlope K p N x))
    (exp_barrier_le_one (p := p) hK hN0 hx0)
  have h4 := mul_nonneg (Real.exp_pos (-(K * (x / N) ^ p))).le
    (sq_nonneg (barrierSlope K p N x))
  unfold barrierQuad
  rw [abs_neg, abs_of_nonneg (by linarith)]
  linarith

/-- `1 - exp (-s) ≤ s - s² / 4` for `s ≤ 2`. -/
theorem one_sub_exp_neg_le {s : ℝ} (hs : s ≤ 2) : 1 - Real.exp (-s) ≤ s - s ^ 2 / 4 := by
  have h1 : 1 - s / 2 ≤ Real.exp (-(s / 2)) := by linarith [Real.add_one_le_exp (-(s / 2))]
  have h2 : (1 - s / 2) ^ 2 ≤ Real.exp (-(s / 2)) ^ 2 := by gcongr; linarith
  have h3 : Real.exp (-(s / 2)) ^ 2 = Real.exp (-s) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h3] at h2
  nlinarith

/-- The tangent inequality for `x ↦ (x / N) ^ p`. -/
theorem rpow_div_add_le {δ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hN : 0 < N) (hx : 0 < x)
    (hδ : 0 ≤ x + δ) : ((x + δ) / N) ^ p ≤ (x / N) ^ p + p * ((x / N) ^ p / x) * δ := by
  have h1 : -1 ≤ δ / x := by rw [le_div_iff₀ hx]; linarith
  have h2 : (x + δ) / N = x / N * (1 + δ / x) := by field_simp
  have h3 : (1 + δ / x) ^ p ≤ 1 + p * (δ / x) := rpow_one_add_le_one_add_mul_self h1 hp hp1
  rw [h2, Real.mul_rpow (by positivity) (by linarith)]
  calc (x / N) ^ p * (1 + δ / x) ^ p ≤ (x / N) ^ p * (1 + p * (δ / x)) := by gcongr
    _ = (x / N) ^ p + p * ((x / N) ^ p / x) * δ := by ring

/-- The one-step estimate for the barrier function. The quadratic gain is kept for the increments
`δ` with `|δ| ≤ L` only; here `v` is `δ²` if `|δ| ≤ L` and `0` otherwise. -/
theorem barrier_add_le {N₀ δ v : ℝ} (hK : 0 ≤ K) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hN₀ : 0 < N₀)
    (hN : N₀ ≤ N) (ha : 0 < a) (hx : a ≤ x) (hδ : 0 ≤ x + δ)
    (hL : barrierSlope K p N₀ a * L ≤ 2) (hv : |δ| ≤ L ∧ v = δ ^ 2 ∨ v = 0) :
    barrier K p N (x + δ) ≤
      barrier K p N x + barrierLin K p N x * δ + barrierQuad K p N x * v := by
  have hx0 : 0 < x := ha.trans_le hx
  have hN0 : 0 < N := hN₀.trans_le hN
  set E := Real.exp (-(K * (x / N) ^ p)) with hE
  set s := barrierSlope K p N x * δ with hs
  have hE0 : 0 < E := Real.exp_pos _
  have h1 : K * ((x + δ) / N) ^ p ≤ K * (x / N) ^ p + s := by
    have := mul_le_mul_of_nonneg_left (rpow_div_add_le hp hp1 hN0 hx0 hδ) hK
    calc K * ((x + δ) / N) ^ p ≤ K * ((x / N) ^ p + p * ((x / N) ^ p / x) * δ) := this
      _ = K * (x / N) ^ p + s := by rw [hs, barrierSlope]; ring
  have h2 : barrier K p N (x + δ) ≤ barrier K p N x + E * (1 - Real.exp (-s)) := by
    have h3 : E * Real.exp (-s) ≤ Real.exp (-(K * ((x + δ) / N) ^ p)) := by
      rw [hE, ← Real.exp_add]
      gcongr
      linarith
    simp only [barrier]
    rw [mul_sub, mul_one, ← hE]
    linarith
  rcases hv with ⟨hδL, rfl⟩ | rfl
  · have hs2 : s ≤ 2 := by
      have h4 := barrierSlope_nonneg hK hp hN0.le hx0.le
      have h5 := barrierSlope_le hK hp hp1 hN₀ hN ha hx
      have hL0 : 0 ≤ L := (abs_nonneg _).trans hδL
      calc s ≤ barrierSlope K p N x * L :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hδL) h4
        _ ≤ barrierSlope K p N₀ a * L := mul_le_mul_of_nonneg_right h5 hL0
        _ ≤ 2 := hL
    calc barrier K p N (x + δ) ≤ barrier K p N x + E * (1 - Real.exp (-s)) := h2
      _ ≤ barrier K p N x + E * (s - s ^ 2 / 4) := by
          linarith [mul_le_mul_of_nonneg_left (one_sub_exp_neg_le hs2) hE0.le]
      _ = _ := by rw [hs, barrierLin, barrierQuad]; ring
  · have h4 : 1 - Real.exp (-s) ≤ s := by linarith [Real.add_one_le_exp (-s)]
    calc barrier K p N (x + δ) ≤ barrier K p N x + E * (1 - Real.exp (-s)) := h2
      _ ≤ barrier K p N x + E * s := by gcongr
      _ = _ := by rw [hs, barrierLin]; ring

/-- The drift of the barrier function is negative inside the interval: the quadratic gain beats a
drift of order `c x ^ (p - 1) N ^ (-p)`. -/
theorem barrier_drift_le {c B d v : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hc : 0 < c) (hB : 0 < B)
    (hK : K = 8 * c / (p * B)) (hx : 0 < x) (hxN : x ≤ N) (hd : d ≤ c * ((x / N) ^ p / x))
    (hv : B ≤ v) :
    barrier K p N x + barrierLin K p N x * d + barrierQuad K p N x * v ≤
      barrier K p N x - Real.exp (-K) * (K * p) ^ 2 * B / 8 / N ^ 2 := by
  have hN : 0 < N := hx.trans_le hxN
  have hK0 : 0 < K := by rw [hK]; positivity
  unfold barrierLin barrierQuad
  set E := Real.exp (-(K * (x / N) ^ p)) with hE
  set w := (x / N) ^ p / x with hw
  have hxN1 : x / N ≤ 1 := by rwa [div_le_one hN]
  have hw0 : 0 < w := by positivity
  have hE0 : 0 < E := Real.exp_pos _
  have hEK : Real.exp (-K) ≤ E := by
    rw [hE]
    gcongr
    have : (x / N) ^ p ≤ 1 := Real.rpow_le_one (by positivity) hxN1 hp.le
    nlinarith
  have hwN : 1 / N ≤ w := by
    have h1 : x / N ≤ (x / N) ^ p := by
      calc x / N = (x / N) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (x / N) ^ p := Real.rpow_le_rpow_of_exponent_ge (by positivity) hxN1 hp1
    rw [hw, le_div_iff₀ hx]
    calc 1 / N * x = x / N := by ring
      _ ≤ (x / N) ^ p := h1
  have hslope : barrierSlope K p N x = K * p * w := rfl
  rw [hslope]
  have h2 : E * (K * p * w) * d ≤ E * (K * p * w) * (c * w) := by gcongr
  have h3 : E * (K * p * w) ^ 2 / 4 * B ≤ E * (K * p * w) ^ 2 / 4 * v := by gcongr
  have h4 : E * (K * p * w) * (c * w) = E * (K * p * w) ^ 2 / 8 * B := by
    have : c = K * p * B / 8 := by rw [hK]; field_simp
    rw [this]
    ring
  have h5 : Real.exp (-K) * (K * p) ^ 2 * B / 8 / N ^ 2 ≤ E * (K * p * w) ^ 2 / 8 * B := by
    calc Real.exp (-K) * (K * p) ^ 2 * B / 8 / N ^ 2
        = Real.exp (-K) * (K * p * (1 / N)) ^ 2 / 8 * B := by ring
      _ ≤ E * (K * p * w) ^ 2 / 8 * B := by gcongr
  linarith

end SpatioTemporalDrift
