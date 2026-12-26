module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SpatioTemporalDrift.Taylor

/-! # The concave functions of Lemma 2.2

With the constants of (10) in the manuscript we define

* `expPrimitive C θ v`, the function `G(v) = ∫_0^v exp (-C w ^ (1 + θ)) dw`;
* `concaveFn C θ n y`, the function `g_n(y) = n G(y / n)`;
* `concaveDeriv C θ n y` and `concaveDeriv2 C θ n y`, its first two derivatives, see (12);
* `truncFn C θ L n y`, the function `h_n(y) = g_n(y ∧ (n + L))`.

The one-step estimates (13), (14), (15) and (16) are `concaveFn_le_tangent`, `concaveFn_taylor`,
`truncFn_add_le` and `le_abs_concaveDeriv2_add`. -/

public section

open Filter MeasureTheory
open scoped Topology

namespace SpatioTemporalDrift

/-- `G(v) = ∫_0^v exp (-C w ^ (1 + θ)) dw`. -/
noncomputable def expPrimitive (C θ v : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..v, Real.exp (-(C * w ^ (1 + θ)))

/-- `g_n(y) = n G(y / n)`. -/
noncomputable def concaveFn (C θ n y : ℝ) : ℝ :=
  n * expPrimitive C θ (y / n)

/-- `g_n'(y) = exp (-C (y / n) ^ (1 + θ))`. -/
noncomputable def concaveDeriv (C θ n y : ℝ) : ℝ :=
  Real.exp (-(C * (y / n) ^ (1 + θ)))

/-- `g_n''(y) = -C (1 + θ) y ^ θ n ^ (-(1 + θ)) g_n'(y)`. -/
noncomputable def concaveDeriv2 (C θ n y : ℝ) : ℝ :=
  -(C * (1 + θ) * y ^ θ * n ^ (-(1 + θ)) * concaveDeriv C θ n y)

/-- `h_n(y) = g_n(y ∧ (n + L))`. -/
noncomputable def truncFn (C θ L n y : ℝ) : ℝ :=
  concaveFn C θ n (min y (n + L))

section Basic

variable {C θ n x y : ℝ}

theorem continuous_exp_neg_mul_rpow (C : ℝ) (hθ : -1 < θ) :
    Continuous fun w : ℝ ↦ Real.exp (-(C * w ^ (1 + θ))) := by
  have h : (0 : ℝ) ≤ 1 + θ := by linarith
  exact Real.continuous_exp.comp ((Real.continuous_rpow_const h).const_mul C).neg

theorem hasDerivAt_expPrimitive (C : ℝ) (hθ : -1 < θ) (v : ℝ) :
    HasDerivAt (expPrimitive C θ) (Real.exp (-(C * v ^ (1 + θ)))) v :=
  ((continuous_exp_neg_mul_rpow C hθ).integral_hasStrictDerivAt 0 v).hasDerivAt

/-- The first derivative in (12). -/
theorem hasDerivAt_concaveFn (C : ℝ) (hθ : -1 < θ) (hn : 0 < n) (y : ℝ) :
    HasDerivAt (concaveFn C θ n) (concaveDeriv C θ n y) y := by
  have h1 := ((hasDerivAt_expPrimitive C hθ (y / n)).comp y
    ((hasDerivAt_id' y).div_const n)).const_mul n
  refine h1.congr_deriv ?_
  unfold concaveDeriv
  field_simp

/-- The second derivative in (12). -/
theorem hasDerivAt_concaveDeriv (C : ℝ) (hn : 0 < n) (hy : 0 < y) :
    HasDerivAt (concaveDeriv C θ n) (concaveDeriv2 C θ n y) y := by
  have h1 : HasDerivAt (fun y ↦ (y / n) ^ (1 + θ)) ((1 + θ) * (y / n) ^ (1 + θ - 1) * (1 / n)) y :=
    (Real.hasDerivAt_rpow_const (Or.inl (by positivity))).comp y ((hasDerivAt_id' y).div_const n)
  have h2 := ((h1.const_mul C).fun_neg).exp
  refine h2.congr_deriv ?_
  unfold concaveDeriv2 concaveDeriv
  have h3 : (y / n) ^ (1 + θ - 1) * (1 / n) = y ^ θ * n ^ (-(1 + θ)) := by
    rw [show 1 + θ - 1 = θ by ring, Real.div_rpow hy.le hn.le, neg_add, Real.rpow_add hn,
      Real.rpow_neg_one, Real.rpow_neg hn.le]
    ring
  calc _ = -(C * (1 + θ) * ((y / n) ^ (1 + θ - 1) * (1 / n)) *
        Real.exp (-(C * (y / n) ^ (1 + θ)))) := by ring
    _ = _ := by rw [h3]; ring

theorem concaveDeriv_pos (C θ n y : ℝ) : 0 < concaveDeriv C θ n y :=
  Real.exp_pos _

theorem concaveDeriv_le_one (hC : 0 ≤ C) (hn : 0 ≤ n) (hy : 0 ≤ y) :
    concaveDeriv C θ n y ≤ 1 := by
  have : 0 ≤ C * (y / n) ^ (1 + θ) := by positivity
  unfold concaveDeriv
  rw [Real.exp_le_one_iff]
  linarith

theorem concaveDeriv_anti (hC : 0 ≤ C) (hθ : -1 < θ) (hn : 0 < n) (hx : 0 ≤ x) (hxy : x ≤ y) :
    concaveDeriv C θ n y ≤ concaveDeriv C θ n x := by
  unfold concaveDeriv
  have h1 : (x / n) ^ (1 + θ) ≤ (y / n) ^ (1 + θ) :=
    Real.rpow_le_rpow (by positivity) (by gcongr) (by linarith)
  gcongr

theorem concaveFn_zero (C θ n : ℝ) : concaveFn C θ n 0 = 0 := by
  simp [concaveFn, expPrimitive]

theorem concaveFn_mul (C θ : ℝ) (hn : 0 < n) (γ : ℝ) :
    concaveFn C θ n (γ * n) = n * expPrimitive C θ γ := by
  rw [concaveFn, mul_div_cancel_right₀ _ hn.ne']

theorem concaveFn_mono (C : ℝ) (hθ : -1 < θ) (hn : 0 < n) : Monotone (concaveFn C θ n) :=
  monotone_of_deriv_nonneg (fun y ↦ (hasDerivAt_concaveFn C hθ hn y).differentiableAt) fun y ↦ by
    rw [(hasDerivAt_concaveFn C hθ hn y).deriv]
    exact (concaveDeriv_pos C θ n y).le

theorem concaveFn_nonneg (C : ℝ) (hθ : -1 < θ) (hn : 0 < n) (hy : 0 ≤ y) :
    0 ≤ concaveFn C θ n y := by
  rw [← concaveFn_zero C θ n]
  exact concaveFn_mono C hθ hn hy

/-- The tangent inequality for `g_n` on `[0, ∞)`. -/
theorem concaveFn_le_tangent (hC : 0 ≤ C) (hθ : -1 < θ) (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    concaveFn C θ n y ≤ concaveFn C θ n x + concaveDeriv C θ n x * (y - x) := by
  have hd := hasDerivAt_concaveFn C hθ hn (θ := θ)
  rcases le_total x y with hxy | hxy
  · have h1 := (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le
      (f := concaveFn C θ n) (C := concaveDeriv C θ n x)
      (fun z _ ↦ (hd z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [(hd z).deriv]
        exact concaveDeriv_anti hC hθ hn hx (interior_subset hz).1)
      x (Set.left_mem_Icc.2 hxy) y (Set.right_mem_Icc.2 hxy) hxy
    linarith
  · have h1 := (convex_Icc y x).mul_sub_le_image_sub_of_le_deriv
      (f := concaveFn C θ n) (C := concaveDeriv C θ n x)
      (fun z _ ↦ (hd z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [(hd z).deriv]
        have hz' := interior_subset hz
        exact concaveDeriv_anti hC hθ hn (hy.trans hz'.1) hz'.2)
      y (Set.left_mem_Icc.2 hxy) x (Set.right_mem_Icc.2 hxy) hxy
    nlinarith

theorem concaveFn_le_self (hC : 0 ≤ C) (hθ : -1 < θ) (hn : 0 < n) (hy : 0 ≤ y) :
    concaveFn C θ n y ≤ y := by
  have h1 := concaveFn_le_tangent hC hθ hn le_rfl hy (θ := θ)
  rw [concaveFn_zero, zero_add, sub_zero] at h1
  exact h1.trans (mul_le_of_le_one_left hy (concaveDeriv_le_one hC hn.le le_rfl))

/-- `|g_n''|` is non-increasing on `(0, ∞)`. -/
theorem concaveDeriv2_mono (hC : 0 ≤ C) (hθ : -1 < θ) (hθ0 : θ ≤ 0) (hn : 0 < n) (hx : 0 < x)
    (hxy : x ≤ y) : concaveDeriv2 C θ n x ≤ concaveDeriv2 C θ n y := by
  unfold concaveDeriv2
  have h1 : y ^ θ ≤ x ^ θ := Real.rpow_le_rpow_of_nonpos hx hxy hθ0
  have h2 := concaveDeriv_anti hC hθ hn hx.le hxy (θ := θ)
  have h3 : 0 ≤ y ^ θ := Real.rpow_nonneg (hx.le.trans hxy) θ
  have h4 : 0 ≤ n ^ (-(1 + θ)) := Real.rpow_nonneg hn.le _
  have h5 := (concaveDeriv_pos C θ n y).le
  have h6 : 0 ≤ 1 + θ := by linarith
  have h7 : 0 ≤ x ^ θ := h3.trans h1
  gcongr

/-- Taylor's formula (14) with the bound `g_n'' ≤ g_n''(x + L)` on `(0, x + L]`: for
`0 ≤ y ≤ x + L` we have `g_n(y) - g_n(x) ≤ g_n'(x) (y - x) - (y - x)² |g_n''(x + L)| / 2`. -/
theorem concaveFn_taylor {L : ℝ} (hC : 0 ≤ C) (hθ : -1 < θ) (hθ0 : θ ≤ 0) (hn : 0 < n)
    (hx : 0 < x) (hL : 0 ≤ L) (hy : 0 ≤ y) (hyL : y ≤ x + L) :
    concaveFn C θ n y ≤ concaveFn C θ n x + concaveDeriv C θ n x * (y - x) -
      |concaveDeriv2 C θ n (x + L)| / 2 * (y - x) ^ 2 := by
  have hcont : Continuous (concaveDeriv C θ n) := by
    unfold concaveDeriv
    exact (continuous_exp_neg_mul_rpow C hθ).comp (continuous_id.div_const n)
  have h1 := le_quadratic_of_deriv2_le (convex_Icc 0 (x + L)) (f := concaveFn C θ n)
    (f' := concaveDeriv C θ n) (f'' := concaveDeriv2 C θ n) (M := concaveDeriv2 C θ n (x + L))
    (fun z _ ↦ hasDerivAt_concaveFn C hθ hn z) hcont.continuousOn
    (fun z hz ↦ by
      rw [interior_Icc] at hz
      exact hasDerivAt_concaveDeriv C hn hz.1)
    (fun z hz ↦ by
      rw [interior_Icc] at hz
      exact concaveDeriv2_mono hC hθ hθ0 hn hz.1 hz.2.le)
    (x := x) (y := y) ⟨hx.le, by linarith⟩ ⟨hy, hyL⟩
  have h2 : concaveDeriv2 C θ n (x + L) ≤ 0 := by
    unfold concaveDeriv2
    have h3 : 0 ≤ (x + L) ^ θ := Real.rpow_nonneg (by linarith) θ
    have h4 : 0 ≤ n ^ (-(1 + θ)) := Real.rpow_nonneg hn.le _
    have h5 := (concaveDeriv_pos C θ n (x + L)).le
    have h6 : 0 ≤ 1 + θ := by linarith
    have : 0 ≤ C * (1 + θ) * (x + L) ^ θ * n ^ (-(1 + θ)) * concaveDeriv C θ n (x + L) := by
      positivity
    linarith
  rw [abs_of_nonpos h2]
  linarith

end Basic

/-! ### The function `h_n` -/

section Truncated

variable {C θ L n x y : ℝ}

theorem truncFn_of_le (h : x ≤ n + L) : truncFn C θ L n x = concaveFn C θ n x := by
  rw [truncFn, min_eq_left h]

theorem truncFn_mono (C : ℝ) (hθ : -1 < θ) (hn : 0 < n) : Monotone (truncFn C θ L n) :=
  fun _ _ h ↦ concaveFn_mono C hθ hn (min_le_min_right _ h)

theorem truncFn_nonneg (C : ℝ) (hθ : -1 < θ) (hn : 0 < n) (hL : 0 ≤ L) (hy : 0 ≤ y) :
    0 ≤ truncFn C θ L n y :=
  concaveFn_nonneg C hθ hn (le_min hy (by linarith))

theorem truncFn_le_concaveFn_add (C : ℝ) (hθ : -1 < θ) (hn : 0 < n) (y : ℝ) :
    truncFn C θ L n y ≤ concaveFn C θ n (n + L) :=
  concaveFn_mono C hθ hn (min_le_right _ _)

/-- Inequality (13): `h_n(y) - h_n(x) ≤ g_n'(x) (y - x)` for `x ≤ n + L`. -/
theorem truncFn_le_tangent (hC : 0 ≤ C) (hθ : -1 < θ) (hn : 0 < n) (hL : 0 ≤ L) (hx : 0 ≤ x)
    (hxn : x ≤ n + L) (hy : 0 ≤ y) :
    truncFn C θ L n y ≤ truncFn C θ L n x + concaveDeriv C θ n x * (y - x) := by
  rw [truncFn_of_le hxn]
  have h1 := concaveFn_le_tangent hC hθ hn hx (le_min hy (by linarith) : 0 ≤ min y (n + L))
  have h2 : concaveDeriv C θ n x * (min y (n + L) - x) ≤ concaveDeriv C θ n x * (y - x) :=
    mul_le_mul_of_nonneg_left (by linarith [min_le_left y (n + L)]) (concaveDeriv_pos C θ n x).le
  rw [truncFn]
  linarith

/-- Inequality (15): for `0 < x ≤ n` and `y ≥ 0`, the increment `h_n(y) - h_n(x)` is at most
`g_n'(x) (y - x) - (y - x)² 𝟙{|y - x| ≤ L} |g_n''(x + L)| / 2`. -/
theorem truncFn_le (hC : 0 ≤ C) (hθ : -1 < θ) (hθ0 : θ ≤ 0) (hn : 0 < n) (hL : 0 ≤ L)
    (hx : 0 < x) (hxn : x ≤ n) (hy : 0 ≤ y) {v : ℝ}
    (hv : (|y - x| ≤ L → v = (y - x) ^ 2) ∧ (L < |y - x| → v = 0)) :
    truncFn C θ L n y ≤ truncFn C θ L n x + concaveDeriv C θ n x * (y - x) +
      -(1 / 2 * |concaveDeriv2 C θ n (x + L)|) * v := by
  rcases le_or_gt |y - x| L with h | h
  · -- both points lie in `[0, n + L]`, where `h_n = g_n`; use Taylor's formula (14)
    have h1 : y ≤ x + L := by linarith [le_abs_self (y - x)]
    rw [truncFn_of_le (by linarith : x ≤ n + L), truncFn_of_le (by linarith : y ≤ n + L), hv.1 h]
    have h2 := concaveFn_taylor hC hθ hθ0 hn hx hL hy h1
    linarith
  · -- large increments are estimated by concavity (13)
    rw [hv.2 h, mul_zero, add_zero]
    exact truncFn_le_tangent hC hθ hn hL hx.le (by linarith) hy

/-- Inequality (16):
`|g_n''(x + L)| ≥ C (1 + θ) λ x ^ θ n ^ (-(1 + θ)) g_n'(x) / 2` with `λ = (1 + L / a) ^ θ`, provided
`x ≥ a` and `C (L / n) ^ (1 + θ) ≤ log 2`. -/
theorem le_abs_concaveDeriv2_add {a : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hθ : -1 < θ) (hθ0 : θ ≤ 0)
    (hn : 0 < n) (hL : 0 ≤ L) (hlog : C * (L / n) ^ (1 + θ) ≤ Real.log 2) (hx : a ≤ x) :
    1 / 2 * C * (1 + θ) * (1 + L / a) ^ θ * x ^ θ * n ^ (-(1 + θ)) * concaveDeriv C θ n x ≤
      |concaveDeriv2 C θ n (x + L)| := by
  have hx0 : 0 < x := ha.trans_le hx
  have h1θ : 0 < 1 + θ := by linarith
  -- `(x + L) ^ θ ≥ λ x ^ θ`
  have h1 : (1 + L / a) ^ θ * x ^ θ ≤ (x + L) ^ θ := by
    rw [← Real.mul_rpow (by positivity) hx0.le]
    refine Real.rpow_le_rpow_of_nonpos (by linarith) ?_ hθ0
    have h2 : L ≤ L / a * x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      gcongr
    linarith
  -- `g_n'(x + L) ≥ g_n'(x) / 2`
  have h2 : 1 / 2 * concaveDeriv C θ n x ≤ concaveDeriv C θ n (x + L) := by
    unfold concaveDeriv
    have h3 : ((x + L) / n) ^ (1 + θ) ≤ (x / n) ^ (1 + θ) + (L / n) ^ (1 + θ) := by
      rw [add_div]
      exact Real.rpow_add_le_add_rpow (by positivity) (by positivity) h1θ.le (by linarith)
    have h4 : C * ((x + L) / n) ^ (1 + θ) ≤ C * (x / n) ^ (1 + θ) + Real.log 2 := by
      have := mul_le_mul_of_nonneg_left h3 hC
      linarith
    calc 1 / 2 * Real.exp (-(C * (x / n) ^ (1 + θ)))
        = Real.exp (-(C * (x / n) ^ (1 + θ)) - Real.log 2) := by
          rw [Real.exp_sub, Real.exp_log two_pos]
          ring
      _ ≤ Real.exp (-(C * ((x + L) / n) ^ (1 + θ))) := Real.exp_le_exp.2 (by linarith)
  have h3 : 0 ≤ (x + L) ^ θ := Real.rpow_nonneg (by linarith) θ
  have h4 : 0 ≤ n ^ (-(1 + θ)) := Real.rpow_nonneg hn.le _
  have h5 := (concaveDeriv_pos C θ n (x + L)).le
  have h6 := (concaveDeriv_pos C θ n x).le
  have h7 : 0 ≤ (1 + L / a) ^ θ * x ^ θ := by positivity
  unfold concaveDeriv2
  rw [abs_neg, abs_of_nonneg (by positivity)]
  calc 1 / 2 * C * (1 + θ) * (1 + L / a) ^ θ * x ^ θ * n ^ (-(1 + θ)) * concaveDeriv C θ n x
      = C * (1 + θ) * ((1 + L / a) ^ θ * x ^ θ) * n ^ (-(1 + θ)) *
          (1 / 2 * concaveDeriv C θ n x) := by ring
    _ ≤ C * (1 + θ) * (x + L) ^ θ * n ^ (-(1 + θ)) * concaveDeriv C θ n (x + L) := by gcongr

/-- The choice of `C` in (10) makes the conditional mean of the right-hand side of (15) nonpositive:
if the drift `d` is at most `c x ^ θ n ^ (-(1 + θ))` and the truncated second moment `v` is at least
`B / 2`, then `g_n'(x) d - v |g_n''(x + L)| / 2 ≤ 0`. -/
theorem concaveDeriv_mul_add_le {a B c d v : ℝ} (ha : 0 < a) (hB : 0 < B) (hc : 0 < c)
    (hθ : -1 < θ) (hθ0 : θ ≤ 0) (hn : 0 < n) (hL : 0 ≤ L)
    (hCdef : C = 8 * c / ((1 + θ) * (1 + L / a) ^ θ * B))
    (hlog : C * (L / n) ^ (1 + θ) ≤ Real.log 2) (hx : a ≤ x)
    (hd : d ≤ c * x ^ θ * n ^ (-(1 + θ))) (hv : B / 2 ≤ v) :
    concaveDeriv C θ n x * d + -(1 / 2 * |concaveDeriv2 C θ n (x + L)|) * v ≤ 0 := by
  have h1θ : 0 < 1 + θ := by linarith
  have hlam : 0 < (1 + L / a) ^ θ := Real.rpow_pos_of_pos (by positivity) θ
  have hC : 0 < C := by rw [hCdef]; positivity
  have h1 := le_abs_concaveDeriv2_add ha hC.le hθ hθ0 hn hL hlog hx
  have h2 := concaveDeriv_pos C θ n x
  have hC' : C * (1 + θ) * (1 + L / a) ^ θ * B = 8 * c := by
    rw [hCdef]
    field_simp
  have h3 : 1 / 2 * |concaveDeriv2 C θ n (x + L)| * v ≥
      concaveDeriv C θ n x * (c * x ^ θ * n ^ (-(1 + θ))) := by
    have hx0 : 0 < x := ha.trans_le hx
    calc 1 / 2 * |concaveDeriv2 C θ n (x + L)| * v
        ≥ 1 / 2 * (1 / 2 * C * (1 + θ) * (1 + L / a) ^ θ * x ^ θ * n ^ (-(1 + θ)) *
            concaveDeriv C θ n x) * (B / 2) := by gcongr
      _ = C * (1 + θ) * (1 + L / a) ^ θ * B *
            (x ^ θ * n ^ (-(1 + θ)) * concaveDeriv C θ n x) / 8 := by
          ring
      _ = concaveDeriv C θ n x * (c * x ^ θ * n ^ (-(1 + θ))) := by rw [hC']; ring
  have h4 : concaveDeriv C θ n x * d ≤ concaveDeriv C θ n x * (c * x ^ θ * n ^ (-(1 + θ))) :=
    mul_le_mul_of_nonneg_left hd h2.le
  linarith

/-- By the mean value theorem `|g_n(y) - g_n(x)| ≥ e ^ (-2C) |y - x|` on `[0, n + L]` if `L ≤ n`. -/
theorem exp_mul_abs_sub_le (hC : 0 ≤ C) (hθ : -1 < θ) (hθ0 : θ ≤ 0) (hn : 0 < n) (hLn : L ≤ n)
    (hx : 0 ≤ x) (hxn : x ≤ n + L) (hy : 0 ≤ y) (hyn : y ≤ n + L) :
    Real.exp (-(2 * C)) * |y - x| ≤ |concaveFn C θ n y - concaveFn C θ n x| := by
  have hd := hasDerivAt_concaveFn C hθ hn (θ := θ)
  -- the smallest value of `g_n'` on `[0, n + L]` is `g_n'(n + L) ≥ e ^ (-2C)`
  have h1 : ∀ z, 0 ≤ z → z ≤ n + L → Real.exp (-(2 * C)) ≤ concaveDeriv C θ n z := by
    intro z hz hzn
    refine le_trans ?_ (concaveDeriv_anti hC hθ hn hz hzn)
    unfold concaveDeriv
    have h2 : ((n + L) / n) ^ (1 + θ) ≤ 2 := by
      have h3 : (n + L) / n ≤ 2 := by
        rw [div_le_iff₀ hn]
        linarith
      have h4 : 0 ≤ (n + L) / n := div_nonneg (hz.trans hzn) hn.le
      calc ((n + L) / n) ^ (1 + θ) ≤ 2 ^ (1 + θ) :=
            Real.rpow_le_rpow h4 h3 (by linarith)
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = 2 := Real.rpow_one 2
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have h2 : ∀ u v, 0 ≤ u → v ≤ n + L → u ≤ v →
      Real.exp (-(2 * C)) * (v - u) ≤ concaveFn C θ n v - concaveFn C θ n u := by
    intro u v hu hv huv
    exact (convex_Icc u v).mul_sub_le_image_sub_of_le_deriv
      (fun z _ ↦ (hd z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [(hd z).deriv]
        have hz' := interior_subset hz
        exact h1 z (hu.trans hz'.1) (hz'.2.trans hv))
      u (Set.left_mem_Icc.2 huv) v (Set.right_mem_Icc.2 huv) huv
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonneg (sub_nonneg.2 hxy),
      abs_of_nonneg (sub_nonneg.2 (concaveFn_mono C hθ hn hxy))]
    exact h2 x y hx hyn hxy
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (concaveFn_mono C hθ hn hxy))]
    exact h2 y x hy hxn hxy

end Truncated

/-- The factor `|g_n''(y)|` is bounded by `C (1 + θ)` for `y ≥ 1` and `n ≥ 1`. -/
theorem abs_concaveDeriv2_le {C θ n y : ℝ} (hC : 0 ≤ C) (hθ : -1 < θ) (hθ0 : θ ≤ 0) (hn : 1 ≤ n)
    (hy : 1 ≤ y) : |concaveDeriv2 C θ n y| ≤ C * (1 + θ) := by
  have h1θ : 0 ≤ 1 + θ := by linarith
  have h1 : y ^ θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy hθ0
  have h2 : n ^ (-(1 + θ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have h3 : concaveDeriv C θ n y ≤ 1 := concaveDeriv_le_one hC (by linarith) (by linarith)
  have h4 : 0 ≤ y ^ θ := Real.rpow_nonneg (by linarith) θ
  have h5 : 0 ≤ n ^ (-(1 + θ)) := Real.rpow_nonneg (by linarith) _
  have h6 := (concaveDeriv_pos C θ n y).le
  unfold concaveDeriv2
  rw [abs_neg, abs_of_nonneg (by positivity)]
  calc C * (1 + θ) * y ^ θ * n ^ (-(1 + θ)) * concaveDeriv C θ n y
      ≤ C * (1 + θ) * 1 * 1 * 1 := by gcongr
    _ = C * (1 + θ) := by ring

/-! ### Measurability -/

section Measurability

variable {Ω : Type*} {m : MeasurableSpace Ω} {θ : ℝ} {N x : Ω → ℝ}

theorem measurable_concaveFn (C : ℝ) (hθ : -1 < θ) (hN : Measurable N) (hx : Measurable x) :
    Measurable fun ω ↦ concaveFn C θ (N ω) (x ω) := by
  have h : Measurable (expPrimitive C θ) :=
    (continuous_iff_continuousAt.2 fun v ↦ (hasDerivAt_expPrimitive C hθ v).continuousAt).measurable
  unfold concaveFn
  exact hN.mul (h.comp (hx.div hN))

theorem measurable_truncFn (C : ℝ) (hθ : -1 < θ) (L : ℝ) (hN : Measurable N) (hx : Measurable x) :
    Measurable fun ω ↦ truncFn C θ L (N ω) (x ω) :=
  measurable_concaveFn C hθ hN (hx.min (hN.add_const L))

theorem measurable_concaveDeriv (C θ : ℝ) (hN : Measurable N) (hx : Measurable x) :
    Measurable fun ω ↦ concaveDeriv C θ (N ω) (x ω) := by
  unfold concaveDeriv
  exact Real.measurable_exp.comp (((hx.div hN).pow_const _).const_mul C).neg

theorem measurable_concaveDeriv2 (C θ : ℝ) (hN : Measurable N) (hx : Measurable x) :
    Measurable fun ω ↦ concaveDeriv2 C θ (N ω) (x ω) := by
  unfold concaveDeriv2
  exact (((((hx.pow_const θ).const_mul _)).mul (hN.pow_const _)).mul
    (measurable_concaveDeriv C θ hN hx)).neg

end Measurability

/-! ### The constants -/

theorem expPrimitive_strictMono (C : ℝ) {θ : ℝ} (hθ : -1 < θ) : StrictMono (expPrimitive C θ) :=
  strictMono_of_deriv_pos fun v ↦ by
    rw [(hasDerivAt_expPrimitive C hθ v).deriv]
    exact Real.exp_pos _

theorem expPrimitive_zero (C θ : ℝ) : expPrimitive C θ 0 = 0 := by
  simp [expPrimitive]

theorem expPrimitive_one_pos (C : ℝ) {θ : ℝ} (hθ : -1 < θ) : 0 < expPrimitive C θ 1 := by
  rw [← expPrimitive_zero C θ]
  exact expPrimitive_strictMono C hθ one_pos

/-- The constant `ν = 1 - G(γ) / G(1)` is positive for `γ < 1`. -/
theorem one_sub_expPrimitive_div_pos (C : ℝ) {θ γ : ℝ} (hθ : -1 < θ) (hγ : γ < 1) :
    0 < 1 - expPrimitive C θ γ / expPrimitive C θ 1 := by
  rw [sub_pos, div_lt_one (expPrimitive_one_pos C hθ)]
  exact expPrimitive_strictMono C hθ hγ

/-- The choice (11) of `N₀`. -/
theorem exists_forall_mul_rpow_le_log_two (C L : ℝ) {θ : ℝ} (hθ : -1 < θ) :
    ∃ N₀ : ℝ, L ≤ N₀ ∧ ∀ n, N₀ ≤ n → C * (L / n) ^ (1 + θ) ≤ Real.log 2 := by
  have h1θ : 0 < 1 + θ := by linarith
  have h1 : Tendsto (fun n : ℝ ↦ C * (L / n) ^ (1 + θ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℝ ↦ L / n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h3 :=
      ((Real.continuousAt_rpow_const 0 (1 + θ) (Or.inr h1θ.le)).tendsto.comp h2).const_mul C
    simpa [Real.zero_rpow h1θ.ne'] using h3
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h1.eventually_le_const (Real.log_pos one_lt_two))
  exact ⟨max L n₀, le_max_left _ _, fun n hn ↦ hn₀ n ((le_max_right _ _).trans hn)⟩

end SpatioTemporalDrift
