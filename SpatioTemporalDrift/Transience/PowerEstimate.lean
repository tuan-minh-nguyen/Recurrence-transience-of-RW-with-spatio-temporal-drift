module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Quadratic upper bounds for powers

* `le_quadratic_of_deriv2_le`: Taylor's inequality for a function with `f'' ≤ M`.
* `exists_rpow_le_quadratic`: for `e ≤ 2` we have `z ^ e ≤ 1 + e (z - 1) + C (z - 1)²` for all
  `z ≥ 1 / 2`.
* `exists_add_rpow_mul_rpow_le`: the resulting bound for `(τ + 1 + c y ^ q) ^ β / y ^ δ` in terms
  of `(τ + c x ^ q) ^ β / x ^ δ`. -/

public section

namespace SpatioTemporalDrift

/-- Taylor's inequality for a function whose second derivative is at most `M` on a convex set. -/
theorem le_quadratic_of_deriv2_le {s : Set ℝ} (hs : Convex ℝ s) {f f' f'' : ℝ → ℝ} {M : ℝ}
    (hf : ∀ z ∈ s, HasDerivAt f (f' z) z) (hf' : ∀ z ∈ s, HasDerivAt f' (f'' z) z)
    (hM : ∀ z ∈ s, f'' z ≤ M) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f y ≤ f x + f' x * (y - x) + M / 2 * (y - x) ^ 2 := by
  -- the derivative of `f - M / 2 (· - x)²` is antitone
  have hg : ∀ z ∈ s, HasDerivAt (fun z ↦ f' z - M * z) (f'' z - M) z := fun z hz ↦ by
    simpa using (hf' z hz).fun_sub ((hasDerivAt_id z).const_mul M)
  have hganti : AntitoneOn (fun z ↦ f' z - M * z) s := by
    refine antitoneOn_of_deriv_nonpos hs (fun z hz ↦ (hg z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hg z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      fun z hz ↦ ?_
    rw [(hg z (interior_subset hz)).deriv]
    linarith [hM z (interior_subset hz)]
  have hh : ∀ z ∈ s, HasDerivAt (fun z ↦ f z - f' x * z - M / 2 * (z - x) ^ 2)
      (f' z - f' x - M * (z - x)) z := fun z hz ↦ by
    have h1 : HasDerivAt (fun z ↦ f' x * z) (f' x) z := by
      simpa using (hasDerivAt_id z).const_mul (f' x)
    have h2 : HasDerivAt (fun z ↦ M / 2 * (z - x) ^ 2) (M * (z - x)) z := by
      have h3 := (((hasDerivAt_id' z).sub_const x).fun_pow 2).const_mul (M / 2)
      refine h3.congr_deriv ?_
      push_cast
      ring
    exact ((hf z hz).fun_sub h1).fun_sub h2
  rcases le_total x y with hxy | hxy
  · have hsub : Set.Icc x y ⊆ s := hs.ordConnected.out hx hy
    have hanti : AntitoneOn (fun z ↦ f z - f' x * z - M / 2 * (z - x) ^ 2) (Set.Icc x y) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x y)
        (fun z hz ↦ (hh z (hsub hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hh z (hsub (interior_subset hz))).differentiableAt.differentiableWithinAt)
        fun z hz ↦ ?_
      have hz' := interior_subset hz
      rw [(hh z (hsub hz')).deriv]
      have := hganti hx (hsub hz') hz'.1
      simp only at this
      linarith
    have := hanti (Set.left_mem_Icc.2 hxy) (Set.right_mem_Icc.2 hxy) hxy
    simp only at this
    nlinarith
  · have hsub : Set.Icc y x ⊆ s := hs.ordConnected.out hy hx
    have hmono : MonotoneOn (fun z ↦ f z - f' x * z - M / 2 * (z - x) ^ 2) (Set.Icc y x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc y x)
        (fun z hz ↦ (hh z (hsub hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hh z (hsub (interior_subset hz))).differentiableAt.differentiableWithinAt)
        fun z hz ↦ ?_
      have hz' := interior_subset hz
      rw [(hh z (hsub hz')).deriv]
      have := hganti (hsub hz') hx hz'.2
      simp only at this
      linarith
    have := hmono (Set.left_mem_Icc.2 hxy) (Set.right_mem_Icc.2 hxy) hxy
    simp only at this
    nlinarith

/-- For `e ≤ 2` the function `z ↦ z ^ e` lies below a parabola that touches it at `z = 1`, for all
`z ≥ 1 / 2`. -/
theorem exists_rpow_le_quadratic {e : ℝ} (he : e ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 1 / 2 ≤ z → z ^ e ≤ 1 + e * (z - 1) + C * (z - 1) ^ 2 := by
  refine ⟨|e * (e - 1)| * (1 / 2 : ℝ) ^ (e - 2) / 2, by positivity, fun z hz ↦ ?_⟩
  have hpos : ∀ w ∈ Set.Ici (1 / 2 : ℝ), 0 < w := fun w hw ↦
    lt_of_lt_of_le (by norm_num) (Set.mem_Ici.1 hw)
  have h := le_quadratic_of_deriv2_le (convex_Ici (1 / 2 : ℝ)) (f := fun w ↦ w ^ e)
    (f' := fun w ↦ e * w ^ (e - 1)) (f'' := fun w ↦ e * ((e - 1) * w ^ (e - 1 - 1)))
    (M := |e * (e - 1)| * (1 / 2 : ℝ) ^ (e - 2))
    (fun w hw ↦ Real.hasDerivAt_rpow_const (Or.inl (hpos w hw).ne'))
    (fun w hw ↦ (Real.hasDerivAt_rpow_const (Or.inl (hpos w hw).ne')).const_mul e)
    (fun w hw ↦ ?_) (x := 1) (y := z) (by norm_num) hz
  · simpa using h
  · have h1 : w ^ (e - 1 - 1) ≤ (1 / 2 : ℝ) ^ (e - 2) := by
      rw [show e - 1 - 1 = e - 2 by ring]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hw (by linarith)
    have h2 : 0 ≤ w ^ (e - 1 - 1) := Real.rpow_nonneg (hpos w hw).le _
    calc e * ((e - 1) * w ^ (e - 1 - 1)) = e * (e - 1) * w ^ (e - 1 - 1) := by ring
      _ ≤ |e * (e - 1)| * w ^ (e - 1 - 1) := by
          gcongr
          exact le_abs_self _
      _ ≤ |e * (e - 1)| * (1 / 2 : ℝ) ^ (e - 2) := by gcongr

/-- The one-step bound for `(τ + c x ^ q) ^ β / x ^ δ` when `x` is replaced by `y ≥ x / 2` and `τ` by
`τ + 1`. Here `u = τ + c x ^ q`. -/
theorem exists_add_rpow_div_rpow_le {β δ q : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hδ : 0 ≤ δ)
    (hqδ : q - δ ≤ 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {c τ x y u : ℝ}, 0 ≤ c → 1 ≤ τ → 0 < x → x / 2 ≤ y →
      u = τ + c * x ^ q →
      (τ + 1 + c * y ^ q) ^ β / y ^ δ ≤ u ^ β / x ^ δ *
        (1 + β / u - (δ + δ * β / u - q * β * (c * x ^ q / u)) * ((y - x) / x) +
          C * ((y - x) / x) ^ 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_rpow_le_quadratic (e := -δ) (by linarith)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_rpow_le_quadratic (e := q - δ) hqδ
  refine ⟨2 * (C₁ + C₂), by positivity, fun {c τ x y u} hc hτ hx hy hu ↦ ?_⟩
  have hcx : 0 ≤ c * x ^ q := by positivity
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  set z := y / x with hz
  have hz2 : 1 / 2 ≤ z := by rw [hz, le_div_iff₀ hx]; linarith
  have hz0 : 0 < z := by linarith
  have hyz : y = x * z := by rw [hz]; field_simp
  have hzx : (y - x) / x = z - 1 := by rw [hz]; field_simp
  set w := c * x ^ q / u with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by rw [hw, div_le_one hu0]; linarith
  have hβu : 0 ≤ β / u := by positivity
  have hβu1 : β / u ≤ 1 := by rw [div_le_one hu0]; linarith
  have h3 : τ + 1 + c * y ^ q = u * (1 + (1 / u + w * (z ^ q - 1))) := by
    rw [hyz, Real.mul_rpow hx.le hz0.le, hw]
    field_simp
    rw [hu]
    ring
  have h4 : -1 ≤ 1 / u + w * (z ^ q - 1) := by
    have h5 : 0 ≤ z ^ q := Real.rpow_nonneg hz0.le q
    have h6 : 0 ≤ 1 / u := by positivity
    nlinarith
  have h7 : (τ + 1 + c * y ^ q) ^ β ≤ u ^ β * (1 + β * (1 / u + w * (z ^ q - 1))) := by
    rw [h3, Real.mul_rpow hu0.le (by linarith)]
    gcongr
    exact rpow_one_add_le_one_add_mul_self h4 hβ0 hβ1
  have h8 : (1 + β * (1 / u + w * (z ^ q - 1))) * z ^ (-δ) =
      (1 + β / u - β * w) * z ^ (-δ) + β * w * z ^ (q - δ) := by
    rw [show q - δ = q + -δ by ring, Real.rpow_add hz0]
    ring
  have hβw : β * w ≤ 1 := by nlinarith
  have h9 := h₁ z hz2
  have h10 := h₂ z hz2
  have h11 : (1 + β * (1 / u + w * (z ^ q - 1))) * z ^ (-δ) ≤
      1 + β / u - (δ + δ * β / u - q * β * w) * (z - 1) + 2 * (C₁ + C₂) * (z - 1) ^ 2 := by
    rw [h8]
    calc (1 + β / u - β * w) * z ^ (-δ) + β * w * z ^ (q - δ)
        ≤ (1 + β / u - β * w) * (1 + -δ * (z - 1) + C₁ * (z - 1) ^ 2) +
          β * w * (1 + (q - δ) * (z - 1) + C₂ * (z - 1) ^ 2) := by
          refine add_le_add (mul_le_mul_of_nonneg_left h9 (by linarith))
            (mul_le_mul_of_nonneg_left h10 (by positivity))
      _ = 1 + β / u - (δ + δ * β / u - q * β * w) * (z - 1) +
          ((1 + β / u - β * w) * C₁ + β * w * C₂) * (z - 1) ^ 2 := by ring
      _ ≤ _ := by
          have h12 : (1 + β / u - β * w) * C₁ + β * w * C₂ ≤ 2 * (C₁ + C₂) := by
            have h13 : (1 + β / u - β * w) * C₁ ≤ 2 * C₁ :=
              mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hβ0 hw0]) hC₁
            have h14 : β * w * C₂ ≤ 2 * C₂ := mul_le_mul_of_nonneg_right (by linarith) hC₂
            linarith
          have := mul_le_mul_of_nonneg_right h12 (sq_nonneg (z - 1))
          linarith
  have h15 : y ^ δ = x ^ δ * z ^ δ := by rw [hyz, Real.mul_rpow hx.le hz0.le]
  have hzδ : 0 < z ^ δ := Real.rpow_pos_of_pos hz0 δ
  have hxδ : 0 < x ^ δ := Real.rpow_pos_of_pos hx δ
  rw [hzx, h15]
  calc (τ + 1 + c * y ^ q) ^ β / (x ^ δ * z ^ δ)
      ≤ u ^ β * (1 + β * (1 / u + w * (z ^ q - 1))) / (x ^ δ * z ^ δ) := by gcongr
    _ = u ^ β / x ^ δ * ((1 + β * (1 / u + w * (z ^ q - 1))) * z ^ (-δ)) := by
        rw [Real.rpow_neg hz0.le]
        field_simp
    _ ≤ _ := by gcongr

end SpatioTemporalDrift
