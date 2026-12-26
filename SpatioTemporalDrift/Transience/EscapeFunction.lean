module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SpatioTemporalDrift.Transience.PowerEstimate

/-! # The escape function

Let `-1 < α < 1` and `0 < β < (1 + α) / 2`. With `q = (1 - α) / (1 - β)` and suitable constants
`M` and `c` we consider
`φ(τ, x) = M (τ + c x ^ q) ^ β / x ^ (1 + α)`, replaced by `1` where this ratio is at least `1`.
Along a process whose increments have conditional drift at least `ρ x ^ α / τ ^ β` and conditional
second moment at most `K₀`, it is a supermartingale as long as `φ < 1`, that is, above a multiple of
the critical curve `x = τ ^ (β / (1 + α))`. It is at most `1 / 2` for `x ≥ R τ ^ (β / (1 + α))`.

The function replaces the successive doublings in the proof of Lemma 3.2 of the manuscript. -/

public section

open Filter
open scoped Topology

namespace SpatioTemporalDrift

/-- The properties of the escape function `φ` that are used along the process: the functions
`φ₀`, `φ₁` and `φ₂` are the coefficients in the one-step estimate. -/
structure IsEscapeFunction (a α β ρ K₀ : ℝ) (φ φ₀ φ₁ φ₂ : ℝ → ℝ → ℝ) (D R : ℝ) : Prop where
  measurable : ∀ τ, Measurable (φ τ)
  measurable₀ : ∀ τ, Measurable (φ₀ τ)
  measurable₁ : ∀ τ, Measurable (φ₁ τ)
  measurable₂ : ∀ τ, Measurable (φ₂ τ)
  nonneg : ∀ τ x, 1 ≤ τ → 0 ≤ x → 0 ≤ φ τ x
  le_one : ∀ τ x, 0 ≤ x → φ τ x ≤ 1
  abs_le₀ : ∀ τ x, 1 ≤ τ → 0 ≤ x → φ τ x < 1 → |φ₀ τ x| ≤ D
  abs_le₁ : ∀ τ x, 1 ≤ τ → 0 ≤ x → φ τ x < 1 → |φ₁ τ x| ≤ D
  abs_le₂ : ∀ τ x, 1 ≤ τ → 0 ≤ x → φ τ x < 1 → |φ₂ τ x| ≤ D
  /-- The pointwise estimate for one step `x ↦ y`. -/
  step : ∀ τ x y, 1 ≤ τ → 0 ≤ x → φ τ x < 1 → 0 ≤ y →
    φ (τ + 1) y ≤ φ₀ τ x + φ₁ τ x * (y - x) + φ₂ τ x * (y - x) ^ 2
  /-- The drift dominates the time derivative and the second-order terms. -/
  drift : ∀ τ x d v, 1 ≤ τ → 0 ≤ x → φ τ x < 1 → ρ * (x ^ α / τ ^ β) ≤ d → v ≤ K₀ →
    φ₀ τ x + φ₁ τ x * d + φ₂ τ x * v ≤ φ τ x
  start : ∀ τ x, 1 ≤ τ → R * τ ^ (β / (1 + α)) ≤ x → φ τ x ≤ 1 / 2
  level : ∀ τ x, 1 ≤ τ → 0 ≤ x → φ τ x < 1 → a ≤ x
  escape : ∀ τ x, 1 ≤ τ → 0 ≤ x → φ τ x < 1 → τ ^ β ≤ x ^ (1 + α)

section Construction

variable {M c β δ q C τ x y : ℝ}

/-- The ratio `M (τ + c x ^ q) ^ β / x ^ δ`. -/
private noncomputable def ratio (M c β δ q τ x : ℝ) : ℝ :=
  M * ((τ + c * x ^ q) ^ β / x ^ δ)

/-- The escape function. -/
private noncomputable def phi (M c β δ q τ x : ℝ) : ℝ :=
  if x ^ δ ≤ M * (τ + c * x ^ q) ^ β then 1 else ratio M c β δ q τ x

private theorem phi_le_ratio (hx : 0 < x) : phi M c β δ q τ x ≤ ratio M c β δ q τ x := by
  unfold phi
  split_ifs with h
  · have hxδ : 0 < x ^ δ := Real.rpow_pos_of_pos hx δ
    unfold ratio
    rwa [← mul_div_assoc, le_div_iff₀ hxδ, one_mul]
  · exact le_rfl

private theorem phi_le_one (hx : 0 ≤ x) : phi M c β δ q τ x ≤ 1 := by
  unfold phi
  split_ifs with h
  · exact le_rfl
  · unfold ratio
    rw [← mul_div_assoc]
    exact div_le_one_of_le₀ (not_le.1 h).le (Real.rpow_nonneg hx δ)

private theorem ratio_nonneg (hM : 0 ≤ M) (hc : 0 ≤ c) (hτ : 0 ≤ τ) (hx : 0 ≤ x) :
    0 ≤ ratio M c β δ q τ x := by
  unfold ratio
  positivity

/-- What `φ(τ, x) < 1` means. -/
private theorem of_phi_lt_one (hM : 1 ≤ M) (hc : 0 ≤ c) (hβ : 0 ≤ β) (hδ : 0 < δ) (hτ : 1 ≤ τ)
    (hx : 0 ≤ x) (h : phi M c β δ q τ x < 1) :
    1 < x ∧ M * (τ + c * x ^ q) ^ β < x ^ δ ∧ phi M c β δ q τ x = ratio M c β δ q τ x ∧
      ratio M c β δ q τ x < 1 := by
  have h1 : ¬x ^ δ ≤ M * (τ + c * x ^ q) ^ β := by
    intro h2
    rw [phi, if_pos h2] at h
    exact lt_irrefl _ h
  have h2 : phi M c β δ q τ x = ratio M c β δ q τ x := by rw [phi, if_neg h1]
  rw [not_le] at h1
  refine ⟨?_, h1, h2, h2 ▸ h⟩
  by_contra! hx1
  have h3 : x ^ δ ≤ 1 := Real.rpow_le_one hx hx1 hδ.le
  have h4 : 1 ≤ (τ + c * x ^ q) ^ β := by
    refine Real.one_le_rpow ?_ hβ
    have : 0 ≤ c * x ^ q := by positivity
    linarith
  nlinarith

/-- The pointwise one-step estimate. -/
private theorem phi_step (hM : 1 ≤ M) (hc : 0 ≤ c) (hβ : 0 ≤ β) (hδ : 0 < δ) (hq : 0 ≤ q)
    (hqβ : q * β ≤ δ) (hC : 0 ≤ C)
    (hstep : ∀ {c τ x y u : ℝ}, 0 ≤ c → 1 ≤ τ → 0 < x → x / 2 ≤ y → u = τ + c * x ^ q →
      (τ + 1 + c * y ^ q) ^ β / y ^ δ ≤ u ^ β / x ^ δ *
        (1 + β / u - (δ + δ * β / u - q * β * (c * x ^ q / u)) * ((y - x) / x) +
          C * ((y - x) / x) ^ 2))
    (hτ : 1 ≤ τ) (hx : 0 ≤ x) (h : phi M c β δ q τ x < 1) (hy : 0 ≤ y) :
    phi M c β δ q (τ + 1) y ≤ ratio M c β δ q τ x * (1 + β / (τ + c * x ^ q)) +
      -(ratio M c β δ q τ x * (δ + δ * β / (τ + c * x ^ q) -
        q * β * (c * x ^ q / (τ + c * x ^ q))) / x) * (y - x) +
      (ratio M c β δ q τ x * C + 4) / x ^ 2 * (y - x) ^ 2 := by
  obtain ⟨hx1, -, -, -⟩ := of_phi_lt_one hM hc hβ hδ hτ hx h
  have hx0 : 0 < x := by linarith
  have hA : 0 ≤ ratio M c β δ q τ x := ratio_nonneg (by linarith) hc (by linarith) hx
  set A := ratio M c β δ q τ x with hAdef
  set u := τ + c * x ^ q with hu
  have hcx : 0 ≤ c * x ^ q := by positivity
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hw1 : c * x ^ q / u ≤ 1 := by rw [div_le_one hu0]; linarith
  have hw0 : 0 ≤ c * x ^ q / u := by positivity
  set P := δ + δ * β / u - q * β * (c * x ^ q / u) with hP
  have hP0 : 0 ≤ P := by
    have h1 : q * β * (c * x ^ q / u) ≤ q * β * 1 := by gcongr
    have h2 : 0 ≤ δ * β / u := by positivity
    linarith
  have hform : A * (1 + β / u) + -(A * P / x) * (y - x) + (A * C + 4) / x ^ 2 * (y - x) ^ 2 =
      A * (1 + β / u - P * ((y - x) / x) + C * ((y - x) / x) ^ 2) + 4 * ((y - x) / x) ^ 2 := by
    field_simp
    ring
  rw [hform]
  rcases le_or_gt (x / 2) y with hxy | hxy
  · have hy0 : 0 < y := by linarith
    have h1 := hstep hc hτ hx0 hxy hu
    have h2 : phi M c β δ q (τ + 1) y ≤ M * ((τ + 1 + c * y ^ q) ^ β / y ^ δ) :=
      phi_le_ratio hy0
    have h3 : M * ((τ + 1 + c * y ^ q) ^ β / y ^ δ) ≤
        A * (1 + β / u - P * ((y - x) / x) + C * ((y - x) / x) ^ 2) := by
      calc M * ((τ + 1 + c * y ^ q) ^ β / y ^ δ)
          ≤ M * (u ^ β / x ^ δ * (1 + β / u - P * ((y - x) / x) + C * ((y - x) / x) ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = _ := by rw [hAdef, ratio]; ring
    have h4 : 0 ≤ 4 * ((y - x) / x) ^ 2 := by positivity
    linarith
  · have h1 : (y - x) / x ≤ -(1 / 2) := by rw [div_le_iff₀ hx0]; linarith
    have h2 : 1 ≤ 4 * ((y - x) / x) ^ 2 := by nlinarith
    have h3 : 0 ≤ 1 + β / u - P * ((y - x) / x) + C * ((y - x) / x) ^ 2 := by
      have h4 : 0 ≤ β / u := by positivity
      have h5 : 0 ≤ C * ((y - x) / x) ^ 2 := by positivity
      have h6 : 0 ≤ P * -((y - x) / x) := mul_nonneg hP0 (by linarith)
      linarith
    have h4 : 0 ≤ A * (1 + β / u - P * ((y - x) / x) + C * ((y - x) / x) ^ 2) :=
      mul_nonneg hA h3
    linarith [phi_le_one (M := M) (c := c) (β := β) (δ := δ) (q := q) (τ := τ + 1) hy]

/-- The drift dominates the time derivative and the second-order terms. -/
private theorem phi_drift {α ρ K₀ p₀ d v : ℝ} (hM : 1 ≤ M) (hc : 0 < c) (hβ : 0 ≤ β)
    (hβ1 : β < 1) (hδ : 0 < δ) (hq : 0 ≤ q) (hC : 0 ≤ C) (hρ : 0 < ρ) (hK₀ : 0 < K₀)
    (hδα : δ = 1 + α) (hqβ : q * (1 - β) = 1 - α) (hp₀ : p₀ = δ - q * β) (hp₀0 : 0 < p₀)
    (hcβ : c ^ (1 - β) = 3 * β / (p₀ * ρ)) (hMK : 3 * (C + 4) * K₀ ≤ p₀ * ρ * M)
    (hτ : 1 ≤ τ) (hx : 0 ≤ x) (h : phi M c β δ q τ x < 1) (hd : ρ * (x ^ α / τ ^ β) ≤ d)
    (hv : v ≤ K₀) :
    ratio M c β δ q τ x * (1 + β / (τ + c * x ^ q)) +
      -(ratio M c β δ q τ x * (δ + δ * β / (τ + c * x ^ q) -
        q * β * (c * x ^ q / (τ + c * x ^ q))) / x) * d +
      (ratio M c β δ q τ x * C + 4) / x ^ 2 * v ≤ phi M c β δ q τ x := by
  obtain ⟨hx1, hMx, hphi, hA1⟩ := of_phi_lt_one hM hc.le hβ hδ hτ hx h
  have hx0 : 0 < x := by linarith
  have hτ0 : 0 < τ := by linarith
  have hA : 0 ≤ ratio M c β δ q τ x := ratio_nonneg (by linarith) hc.le (by linarith) hx
  rw [hphi]
  have hAval : ratio M c β δ q τ x = M * ((τ + c * x ^ q) ^ β / x ^ δ) := rfl
  set A := ratio M c β δ q τ x with hAdef
  set u := τ + c * x ^ q with hu
  have hcx : 0 < c * x ^ q := by positivity
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hw1 : c * x ^ q / u ≤ 1 := by rw [div_le_one hu0]; linarith
  set P := δ + δ * β / u - q * β * (c * x ^ q / u) with hP
  have hPp : p₀ ≤ P := by
    have h1 : q * β * (c * x ^ q / u) ≤ q * β * 1 := by gcongr
    have h2 : 0 ≤ δ * β / u := by positivity
    linarith
  -- the normalised drift `D = ρ x ^ (α - 1) / τ ^ β`
  set D := ρ * (x ^ α / τ ^ β) / x with hD
  have hτβ : 0 < τ ^ β := Real.rpow_pos_of_pos hτ0 β
  have hxδ : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
  have hD0 : 0 < D := by positivity
  have hτu : τ ^ β ≤ u ^ β := Real.rpow_le_rpow hτ0.le (by linarith) hβ
  have hx2D : x ^ 2 * D = ρ * x ^ δ / τ ^ β := by
    have h1 : x ^ δ = x * x ^ α := by rw [hδα, Real.rpow_add hx0, Real.rpow_one]
    rw [hD, h1]
    field_simp
  -- the time derivative
  have h1 : β / u ≤ p₀ * D / 3 := by
    have h2 : (c * x ^ q) ^ (1 - β) * τ ^ β ≤ u := by
      calc (c * x ^ q) ^ (1 - β) * τ ^ β ≤ u ^ (1 - β) * u ^ β := by
            gcongr
            linarith
        _ = u := by rw [← Real.rpow_add hu0]; simp
    have h3 : (c * x ^ q) ^ (1 - β) = 3 * β / (p₀ * ρ) * (x / x ^ α) := by
      rw [Real.mul_rpow hc.le (by positivity), hcβ, ← Real.rpow_mul hx0.le, hqβ,
        Real.rpow_sub hx0, Real.rpow_one]
    rw [h3] at h2
    have h4 : 3 * β * (x / x ^ α) * τ ^ β ≤ p₀ * ρ * u := by
      calc 3 * β * (x / x ^ α) * τ ^ β
          = p₀ * ρ * (3 * β / (p₀ * ρ) * (x / x ^ α) * τ ^ β) := by field_simp
        _ ≤ p₀ * ρ * u := by gcongr
    have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
    rw [hD, div_le_iff₀ hu0]
    calc β = 3 * β * (x / x ^ α) * τ ^ β * (x ^ α / (x * τ ^ β)) / 3 := by field_simp
      _ ≤ p₀ * ρ * u * (x ^ α / (x * τ ^ β)) / 3 := by gcongr
      _ = _ := by field_simp
  -- the second-order term
  have h5 : C * K₀ / x ^ 2 ≤ p₀ * D / 3 := by
    rw [div_le_iff₀ (by positivity)]
    calc C * K₀ ≤ p₀ * ρ * M / 3 := by nlinarith
      _ ≤ p₀ * (ρ * x ^ δ / τ ^ β) / 3 := by
          have h6 : M ≤ x ^ δ / τ ^ β := by
            rw [le_div_iff₀ hτβ]
            exact (mul_le_mul_of_nonneg_left hτu (by linarith)).trans hMx.le
          calc p₀ * ρ * M / 3 ≤ p₀ * ρ * (x ^ δ / τ ^ β) / 3 := by gcongr
            _ = _ := by ring
      _ = p₀ * D / 3 * x ^ 2 := by rw [← hx2D]; ring
  -- the large jumps
  have h7 : 4 * K₀ / x ^ 2 ≤ A * (p₀ * D / 3) := by
    rw [div_le_iff₀ (by positivity)]
    calc 4 * K₀ ≤ p₀ * ρ * M / 3 := by nlinarith
      _ ≤ p₀ * ρ * (M * (u ^ β / τ ^ β)) / 3 := by
          have h8 : 1 ≤ u ^ β / τ ^ β := by rwa [le_div_iff₀ hτβ, one_mul]
          have h9 : M ≤ M * (u ^ β / τ ^ β) := le_mul_of_one_le_right (by linarith) h8
          gcongr
      _ = A * (p₀ * (x ^ 2 * D) / 3) := by
          rw [hx2D, hAval]
          field_simp
      _ = A * (p₀ * D / 3) * x ^ 2 := by ring
  have h10 : A * P / x * (ρ * (x ^ α / τ ^ β)) ≤ A * P / x * d := by
    have : 0 ≤ A * P / x := by
      have : 0 ≤ P := by linarith
      positivity
    gcongr
  have h11 : A * p₀ * D ≤ A * P / x * (ρ * (x ^ α / τ ^ β)) := by
    calc A * p₀ * D ≤ A * P * D := by gcongr
      _ = A * P / x * (ρ * (x ^ α / τ ^ β)) := by rw [hD]; ring
  have h12 : (A * C + 4) / x ^ 2 * v ≤ A * (C * K₀ / x ^ 2) + 4 * K₀ / x ^ 2 := by
    calc (A * C + 4) / x ^ 2 * v ≤ (A * C + 4) / x ^ 2 * K₀ := by gcongr
      _ = _ := by ring
  have h13 : A * (C * K₀ / x ^ 2) ≤ A * (p₀ * D / 3) := by gcongr
  have h14 : A * (β / u) ≤ A * (p₀ * D / 3) := by gcongr
  linarith

/-- The escape function is at most `1 / 2` above a large multiple of the critical curve. -/
private theorem exists_phi_le_half {p₀ : ℝ} (hM : 1 ≤ M) (hc : 0 ≤ c) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hδ : 0 < δ) (hp₀ : p₀ = δ - q * β) (hp₀0 : 0 < p₀) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ τ x, 1 ≤ τ → R * τ ^ (β / δ) ≤ x → phi M c β δ q τ x ≤ 1 / 2 := by
  have hlim : Tendsto (fun R : ℝ ↦ M * (R ^ (-δ) + c ^ β * R ^ (-p₀))) atTop
      (𝓝 (M * (0 + c ^ β * 0))) :=
    ((tendsto_rpow_neg_atTop hδ).add ((tendsto_rpow_neg_atTop hp₀0).const_mul _)).const_mul _
  have h0 : M * (0 + c ^ β * 0) < 1 / 2 := by simp
  obtain ⟨R, hR, hR1⟩ := ((hlim.eventually_lt_const h0).and (eventually_ge_atTop 1)).exists
  refine ⟨R, hR1, fun τ x hτ hx ↦ ?_⟩
  have hτ0 : 0 < τ := by linarith
  have hR0 : 0 < R := by linarith
  have hτκ : 1 ≤ τ ^ (β / δ) := Real.one_le_rpow hτ (by positivity)
  have hxR : R ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hxδ : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
  have h1 : R ^ δ * τ ^ β ≤ x ^ δ := by
    calc R ^ δ * τ ^ β = (R * τ ^ (β / δ)) ^ δ := by
          rw [Real.mul_rpow hR0.le (by positivity), ← Real.rpow_mul hτ0.le,
            div_mul_cancel₀ _ hδ.ne']
      _ ≤ x ^ δ := by gcongr
  have h2 : τ ^ β / x ^ δ ≤ R ^ (-δ) := by
    have hRδ : 0 < R ^ δ := Real.rpow_pos_of_pos hR0 δ
    rw [Real.rpow_neg hR0.le, div_le_iff₀ hxδ, inv_mul_eq_div, le_div_iff₀ hRδ, mul_comm]
    exact h1
  have h3 : (c * x ^ q) ^ β / x ^ δ ≤ c ^ β * R ^ (-p₀) := by
    have h4 : (c * x ^ q) ^ β / x ^ δ = c ^ β * x ^ (-p₀) := by
      rw [Real.mul_rpow hc (by positivity), ← Real.rpow_mul hx0.le, mul_div_assoc,
        ← Real.rpow_sub hx0]
      congr 2
      rw [hp₀]
      ring
    rw [h4]
    have h5 : x ^ (-p₀) ≤ R ^ (-p₀) := Real.rpow_le_rpow_of_nonpos hR0 hxR (by linarith)
    gcongr
  have h6 : (τ + c * x ^ q) ^ β ≤ τ ^ β + (c * x ^ q) ^ β :=
    Real.rpow_add_le_add_rpow hτ0.le (by positivity) hβ hβ1
  refine (phi_le_ratio hx0).trans ?_
  unfold ratio
  calc M * ((τ + c * x ^ q) ^ β / x ^ δ) ≤ M * ((τ ^ β + (c * x ^ q) ^ β) / x ^ δ) := by gcongr
    _ = M * (τ ^ β / x ^ δ + (c * x ^ q) ^ β / x ^ δ) := by rw [add_div]
    _ ≤ M * (R ^ (-δ) + c ^ β * R ^ (-p₀)) := by gcongr
    _ ≤ 1 / 2 := hR.le

/-- Bounds for the coefficients of the one-step estimate. -/
private theorem abs_coeff_le (hM : 1 ≤ M) (hc : 0 ≤ c) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hδ : 0 < δ)
    (hδ2 : δ ≤ 2) (hq : 0 ≤ q) (hqβ : q * β ≤ δ) (hC : 0 ≤ C) (hτ : 1 ≤ τ) (hx : 0 ≤ x)
    (h : phi M c β δ q τ x < 1) :
    |ratio M c β δ q τ x * (1 + β / (τ + c * x ^ q))| ≤ C + 4 ∧
      |-(ratio M c β δ q τ x * (δ + δ * β / (τ + c * x ^ q) -
        q * β * (c * x ^ q / (τ + c * x ^ q))) / x)| ≤ C + 4 ∧
      |(ratio M c β δ q τ x * C + 4) / x ^ 2| ≤ C + 4 := by
  obtain ⟨hx1, -, -, hA1⟩ := of_phi_lt_one hM hc hβ hδ hτ hx h
  have hx0 : 0 < x := by linarith
  have hA : 0 ≤ ratio M c β δ q τ x := ratio_nonneg (by linarith) hc (by linarith) hx
  set A := ratio M c β δ q τ x
  set u := τ + c * x ^ q with hu
  have hcx : 0 ≤ c * x ^ q := by positivity
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hβu0 : 0 ≤ β / u := by positivity
  have hβu : β / u ≤ 1 := by rw [div_le_one hu0]; linarith
  have hw1 : c * x ^ q / u ≤ 1 := by rw [div_le_one hu0]; linarith
  have hw0 : 0 ≤ c * x ^ q / u := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    nlinarith
  · have h1 : q * β * (c * x ^ q / u) ≤ q * β * 1 := by gcongr
    have h2 : 0 ≤ q * β * (c * x ^ q / u) := by positivity
    have h3 : δ * β / u = δ * (β / u) := by ring
    have h4 : δ * (β / u) ≤ δ * 1 := by gcongr
    have h5 : 0 ≤ δ * (β / u) := by positivity
    set P := δ + δ * β / u - q * β * (c * x ^ q / u) with hP
    have hP0 : 0 ≤ P := by rw [hP, h3]; linarith
    have hP4 : P ≤ 4 := by rw [hP, h3]; linarith
    rw [abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hx0]
    calc A * P ≤ 1 * 4 := by gcongr
      _ ≤ (C + 4) * x := by nlinarith
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ x ^ 2 := by nlinarith
    calc A * C + 4 ≤ 1 * C + 4 := by gcongr
      _ ≤ (C + 4) * x ^ 2 := by nlinarith

end Construction

/-- Existence of the escape function. -/
theorem exists_isEscapeFunction {a α β ρ K₀ : ℝ} (ha : 0 < a) (hα : α < 1) (hβ0 : 0 < β)
    (hβ : β < (1 + α) / 2) (hρ : 0 < ρ) (hK₀ : 0 < K₀) :
    ∃ (φ φ₀ φ₁ φ₂ : ℝ → ℝ → ℝ) (D R : ℝ), 1 ≤ R ∧
      IsEscapeFunction a α β ρ K₀ φ φ₀ φ₁ φ₂ D R := by
  have hβ1 : β < 1 := by linarith
  have h1β : 0 < 1 - β := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 + α := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by linarith
  have hδ2 : δ < 2 := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1 - α) / (1 - β) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact div_pos (by linarith) h1β
  have hqβ : q * (1 - β) = 1 - α := by rw [hq]; field_simp
  have hq2 : q < 2 := by rw [hq, div_lt_iff₀ h1β]; linarith
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℝ, p₀ = δ - q * β := ⟨_, rfl⟩
  have hqδ : q * β < δ := by
    rw [hq, hδ, div_mul_eq_mul_div, div_lt_iff₀ h1β]
    nlinarith
  have hp₀0 : 0 < p₀ := by linarith
  obtain ⟨C, hC, hstep⟩ := exists_add_rpow_div_rpow_le (β := β) (δ := δ) (q := q) hβ0.le hβ1.le
    hδ0.le (by linarith)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (3 * β / (p₀ * ρ)) ^ (1 / (1 - β)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcβ : c ^ (1 - β) = 3 * β / (p₀ * ρ) := by
    rw [hc, ← Real.rpow_mul (by positivity), one_div_mul_cancel h1β.ne', Real.rpow_one]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + a ^ δ + 3 * (C + 4) * K₀ / (p₀ * ρ) := ⟨_, rfl⟩
  have haδ : 0 < a ^ δ := Real.rpow_pos_of_pos ha δ
  have hM0 : 0 ≤ 3 * (C + 4) * K₀ / (p₀ * ρ) := by positivity
  have hM1 : 1 ≤ M := by linarith
  have hMK : 3 * (C + 4) * K₀ ≤ p₀ * ρ * M := by
    have h1 : p₀ * ρ * M = p₀ * ρ * (1 + a ^ δ) + 3 * (C + 4) * K₀ := by rw [hM]; field_simp
    rw [h1]
    have : 0 < p₀ * ρ * (1 + a ^ δ) := by positivity
    linarith
  obtain ⟨R, hR1, hR⟩ := exists_phi_le_half (M := M) (c := c) (β := β) (δ := δ) (q := q)
    hM1 hc0.le hβ0.le hβ1.le hδ0 hp₀ hp₀0
  refine ⟨phi M c β δ q, fun τ x ↦ ratio M c β δ q τ x * (1 + β / (τ + c * x ^ q)),
    fun τ x ↦ -(ratio M c β δ q τ x * (δ + δ * β / (τ + c * x ^ q) -
      q * β * (c * x ^ q / (τ + c * x ^ q))) / x),
    fun τ x ↦ (ratio M c β δ q τ x * C + 4) / x ^ 2, C + 4, R, hR1, ?_⟩
  exact
    { measurable := fun τ ↦ by
        unfold phi ratio
        exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop)
          (by fun_prop)
      measurable₀ := fun τ ↦ by unfold ratio; fun_prop
      measurable₁ := fun τ ↦ by unfold ratio; fun_prop
      measurable₂ := fun τ ↦ by unfold ratio; fun_prop
      nonneg := fun τ x hτ hx ↦ by
        unfold phi
        split_ifs
        · exact zero_le_one
        · exact ratio_nonneg (by linarith) hc0.le (by linarith) hx
      le_one := fun τ x hx ↦ phi_le_one hx
      abs_le₀ := fun τ x hτ hx h ↦
        (abs_coeff_le hM1 hc0.le hβ0.le hβ1.le hδ0 hδ2.le hq0.le hqδ.le hC hτ hx h).1
      abs_le₁ := fun τ x hτ hx h ↦
        (abs_coeff_le hM1 hc0.le hβ0.le hβ1.le hδ0 hδ2.le hq0.le hqδ.le hC hτ hx h).2.1
      abs_le₂ := fun τ x hτ hx h ↦
        (abs_coeff_le hM1 hc0.le hβ0.le hβ1.le hδ0 hδ2.le hq0.le hqδ.le hC hτ hx h).2.2
      step := fun τ x y hτ hx h hy ↦
        phi_step hM1 hc0.le hβ0.le hδ0 hq0.le hqδ.le hC hstep hτ hx h hy
      drift := fun τ x d v hτ hx h hd hv ↦
        phi_drift hM1 hc0 hβ0.le hβ1 hδ0 hq0.le hC hρ hK₀ hδ hqβ hp₀ hp₀0 hcβ hMK hτ hx h hd hv
      start := fun τ x hτ hx ↦ hR τ x hτ (by rwa [← hδ] at hx)
      level := fun τ x hτ hx h ↦ by
        obtain ⟨-, h1, -, -⟩ := of_phi_lt_one hM1 hc0.le hβ0.le hδ0 hτ hx h
        have h2 : 0 ≤ c * x ^ q := by positivity
        have h3 : 1 ≤ (τ + c * x ^ q) ^ β := Real.one_le_rpow (by linarith) hβ0.le
        have h4 : a ^ δ ≤ x ^ δ := by nlinarith
        exact (Real.rpow_le_rpow_iff ha.le hx hδ0).1 h4
      escape := fun τ x hτ hx h ↦ by
        obtain ⟨-, h1, -, -⟩ := of_phi_lt_one hM1 hc0.le hβ0.le hδ0 hτ hx h
        have hτ0 : 0 ≤ τ := by linarith
        have h2 : 0 ≤ c * x ^ q := by positivity
        have h3 : τ ^ β ≤ (τ + c * x ^ q) ^ β :=
          Real.rpow_le_rpow hτ0 (by linarith) hβ0.le
        have h4 : 0 ≤ τ ^ β := Real.rpow_nonneg hτ0 β
        rw [← hδ]
        nlinarith }

end SpatioTemporalDrift
