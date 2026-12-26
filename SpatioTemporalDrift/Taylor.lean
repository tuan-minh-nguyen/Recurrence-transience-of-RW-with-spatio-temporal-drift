module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Taylor's inequality with an upper bound for the second derivative -/

public section

namespace SpatioTemporalDrift

/-- Taylor's inequality for a function whose second derivative is at most `M` in the interior of a
convex set. -/
theorem le_quadratic_of_deriv2_le {s : Set ℝ} (hs : Convex ℝ s) {f f' f'' : ℝ → ℝ} {M : ℝ}
    (hf : ∀ z ∈ s, HasDerivAt f (f' z) z) (hf'c : ContinuousOn f' s)
    (hf' : ∀ z ∈ interior s, HasDerivAt f' (f'' z) z) (hM : ∀ z ∈ interior s, f'' z ≤ M) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) : f y ≤ f x + f' x * (y - x) + M / 2 * (y - x) ^ 2 := by
  -- the derivative of `f - M / 2 (· - x)²` is antitone
  have hg : ∀ z ∈ interior s, HasDerivAt (fun z ↦ f' z - M * z) (f'' z - M) z := fun z hz ↦ by
    simpa using (hf' z hz).fun_sub ((hasDerivAt_id z).const_mul M)
  have hganti : AntitoneOn (fun z ↦ f' z - M * z) s := by
    refine antitoneOn_of_deriv_nonpos hs (hf'c.sub (by fun_prop))
      (fun z hz ↦ (hg z hz).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
    rw [(hg z hz).deriv]
    linarith [hM z hz]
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

end SpatioTemporalDrift
