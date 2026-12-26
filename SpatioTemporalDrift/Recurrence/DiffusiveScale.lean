module

public import SpatioTemporalDrift.ConditionalStep
public import SpatioTemporalDrift.StoppingTimes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Lemma 2.1: return to the diffusive scale

Let `Y_t = X_t² / t`. We follow the proof of Lemma 2.1 of the manuscript:

* `condExp_scaledSq_sub` is the identity (4) for `𝔼(Y_{t+1} - Y_t | ℱ_t)`;
* `exists_forall_add_rpow_le` is the choice (5) of `r`;
* `condExp_scaledSq_sub_le` is the estimate (6): on `{Y_t > r}` this is at most
  `-Y_t / (2 (t + 1))`;
* `aboveScale r m` is the process `V_t = Y_t 𝟙{σ_m > t}`, where `σ_m = inf {t ≥ m : Y_t ≤ r}`, and
  `condExp_aboveScale_le` iterates `𝔼(V_{t+1} | ℱ_t) ≤ (1 - 1 / (2 (t + 1))) V_t`;
* `exists_diffusiveTime_lt_top` is **Lemma 2.1**. -/

public section

open Filter MeasureTheory
open scoped Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a : ℝ}

/-- The process `Y_t = X_t² / t`. -/
@[expose] noncomputable def scaledSq (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  X t ω ^ 2 / t

/-- `inf {t ≥ s : Y_t ≤ r}`. For a deterministic time `s = m` this is `σ_m`. -/
@[expose] noncomputable def diffusiveTime (X : ℕ → Ω → ℝ) (r : ℝ) (s : Ω → ℕ∞) : Ω → ℕ∞ :=
  firstAfter (fun t ↦ {ω | scaledSq X t ω ≤ r}) s

theorem le_diffusiveTime (X : ℕ → Ω → ℝ) (r : ℝ) (s : Ω → ℕ∞) (ω : Ω) :
    s ω ≤ diffusiveTime X r s ω :=
  le_firstAfter

theorem scaledSq_nonneg (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : 0 ≤ scaledSq X t ω := by
  unfold scaledSq
  positivity

theorem measurable_scaledSq (hX : Adapted ℱ X) (t : ℕ) : Measurable[ℱ t] (scaledSq X t) :=
  ((hX t).pow_const 2).div_const _

theorem isStoppingTime_diffusiveTime (hX : Adapted ℱ X) (r : ℝ) {s : Ω → ℕ∞}
    (hs : IsStoppingTime ℱ s) : IsStoppingTime ℱ (diffusiveTime X r s) :=
  isStoppingTime_firstAfter fun t ↦
    (hs.measurableSet_le t).inter (measurableSet_le (measurable_scaledSq hX t) measurable_const)

/-- Identity (4) of the manuscript. -/
theorem condExp_scaledSq_sub [IsProbabilityMeasure μ] (hX : Adapted ℱ X) {x₀ : ℝ}
    (hx₀ : ∀ ω, X 0 ω = x₀) (h1 : HypothesisH1 μ ℱ X) {t : ℕ} (ht : 1 ≤ t) :
    μ[fun ω ↦ scaledSq X (t + 1) ω - scaledSq X t ω | ℱ t] =ᵐ[μ] fun ω ↦
      ((μ[fun ω ↦ increment X t ω ^ 2 | ℱ t]) ω + 2 * X t ω * (μ[increment X t | ℱ t]) ω -
        X t ω ^ 2 / t) / (t + 1) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hsq : Integrable (fun ω ↦ X t ω ^ 2) μ := (h1.memLp hX hx₀ t).integrable_sq
  have hprod : Integrable (fun ω ↦ X t ω * increment X t ω) μ :=
    (h1.memLp hX hx₀ t).integrable_mul (h1.memLp_increment hX t)
  have h2 := condExp_add_mul_add_mul (μ := μ) (ℱ.le t)
    (u := fun ω ↦ -(X t ω ^ 2 / t) / (t + 1)) (p := fun ω ↦ 2 * X t ω / ((t : ℝ) + 1))
    (q := fun _ ↦ 1 / ((t : ℝ) + 1)) (D := increment X t) (V := fun ω ↦ increment X t ω ^ 2)
    ((((hX t).pow_const 2).div_const _).neg.div_const _).stronglyMeasurable
    (((hX t).const_mul 2).div_const _).stronglyMeasurable stronglyMeasurable_const
    ((hsq.div_const _).neg.div_const _) (h1.integrable_increment hX t)
    (h1.integrable_sq_increment hX t)
    ((hprod.const_mul (2 / ((t : ℝ) + 1))).congr (Eventually.of_forall fun ω ↦ by ring))
    ((h1.integrable_sq_increment hX t).const_mul _)
  have h3 : (fun ω ↦ scaledSq X (t + 1) ω - scaledSq X t ω) = fun ω ↦
      -(X t ω ^ 2 / t) / (t + 1) + 2 * X t ω / ((t : ℝ) + 1) * increment X t ω +
        1 / ((t : ℝ) + 1) * increment X t ω ^ 2 := by
    ext ω
    have h4 : X (t + 1) ω = X t ω + increment X t ω := by simp [increment]
    simp only [scaledSq, h4]
    push_cast
    field_simp
    ring
  rw [h3]
  filter_upwards [h2] with ω hω
  rw [hω]
  ring

/-- The choice (5) of the constant `r`. -/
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

/-- `X_t ^ (α + 1) t ^ (-β) ≤ Y_t ^ ((1 + α) / 2)` for `t ≥ 1` and `β ≥ (1 + α) / 2`. -/
theorem mul_rpow_div_rpow_le {α β x t : ℝ} (hx : 0 < x) (ht : 1 ≤ t) (hβ : (1 + α) / 2 ≤ β) :
    x * (x ^ α / t ^ β) ≤ (x ^ 2 / t) ^ ((1 + α) / 2) := by
  have ht0 : 0 < t := by linarith
  have h2 : x * x ^ α = (x ^ 2) ^ ((1 + α) / 2) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le,
      show ((2 : ℕ) : ℝ) * ((1 + α) / 2) = 1 + α by push_cast; ring, Real.rpow_add hx,
      Real.rpow_one]
  have h3 : t ^ ((1 + α) / 2) ≤ t ^ β := Real.rpow_le_rpow_of_exponent_le ht hβ
  have h4 : 0 < t ^ ((1 + α) / 2) := Real.rpow_pos_of_pos ht0 _
  rw [← mul_div_assoc, h2, Real.div_rpow (by positivity) ht0.le]
  gcongr

/-- The estimate (6) of the manuscript: above the level `r` the process `Y` decreases in conditional
mean by at least `Y_t / (2 (t + 1))`. -/
theorem condExp_scaledSq_sub_le [IsProbabilityMeasure μ] (hX : Adapted ℱ X)
    (hnonneg : ∀ t ω, 0 ≤ X t ω) {x₀ : ℝ} (hx₀ : ∀ ω, X 0 ω = x₀) (ha : 0 < a) {α β ρ K r : ℝ}
    (hβ : (1 + α) / 2 ≤ β) (hρ : 0 < ρ) (h1 : HypothesisH1 μ ℱ X) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (hdrift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω →
      (μ[increment X t | ℱ t]) ω ≤ ρ * (X t ω ^ α / (t : ℝ) ^ β))
    (hK : ∀ t, ∀ᵐ ω ∂μ, (μ[fun ω ↦ increment X t ω ^ 2 | ℱ t]) ω ≤ K) (hra : a ^ 2 ≤ r)
    (hr : ∀ y, r ≤ y → K + 2 * ρ * y ^ ((1 + α) / 2) ≤ y / 2) {t : ℕ} (ht : t₀ ≤ t) :
    ∀ᵐ ω ∂μ, r < scaledSq X t ω →
      (μ[fun ω ↦ scaledSq X (t + 1) ω - scaledSq X t ω | ℱ t]) ω ≤
        -(scaledSq X t ω / (2 * (t + 1))) := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht₀.trans ht
  have ht0 : (0 : ℝ) < t := by linarith
  filter_upwards [condExp_scaledSq_sub hX hx₀ h1 (ht₀.trans ht), hdrift t ht, hK t]
    with ω hω hωd hωK hr'
  -- on `{Y_t > r}` we have `X_t ≥ a`, so that the drift condition (1) applies
  have h2 : r * t < X t ω ^ 2 := by rwa [scaledSq, lt_div_iff₀ ht0] at hr'
  have h3 : a < X t ω := by
    refine lt_of_pow_lt_pow_left₀ 2 (hnonneg t ω) (lt_of_le_of_lt ?_ h2)
    nlinarith [sq_nonneg a]
  have hx0 : 0 < X t ω := ha.trans h3
  have h4 : 2 * X t ω * (μ[increment X t | ℱ t]) ω ≤
      2 * ρ * scaledSq X t ω ^ ((1 + α) / 2) := by
    calc 2 * X t ω * (μ[increment X t | ℱ t]) ω
        ≤ 2 * X t ω * (ρ * (X t ω ^ α / (t : ℝ) ^ β)) := by
          have := hωd h3.le
          gcongr
      _ = 2 * ρ * (X t ω * (X t ω ^ α / (t : ℝ) ^ β)) := by ring
      _ ≤ 2 * ρ * scaledSq X t ω ^ ((1 + α) / 2) := by
          have := mul_rpow_div_rpow_le hx0 ht1 hβ
          unfold scaledSq
          gcongr
  have h5 := hr _ hr'.le
  have h6 : X t ω ^ 2 / t = scaledSq X t ω := rfl
  rw [hω, h6]
  calc ((μ[fun ω ↦ increment X t ω ^ 2 | ℱ t]) ω + 2 * X t ω * (μ[increment X t | ℱ t]) ω -
        scaledSq X t ω) / (t + 1) ≤ -(scaledSq X t ω / 2) / (t + 1) := by gcongr; linarith
    _ = -(scaledSq X t ω / (2 * (t + 1))) := by field_simp

theorem integrable_scaledSq [IsProbabilityMeasure μ] (hX : Adapted ℱ X) {x₀ : ℝ}
    (hx₀ : ∀ ω, X 0 ω = x₀) (h1 : HypothesisH1 μ ℱ X) (t : ℕ) : Integrable (scaledSq X t) μ :=
  (h1.memLp hX hx₀ t).integrable_sq.div_const _

/-- The event `{σ_m > t}`. -/
theorem lt_diffusiveTime_iff {r : ℝ} {m t : ℕ} {ω : Ω} :
    (t : ℕ∞) < diffusiveTime X r (fun _ ↦ (m : ℕ∞)) ω ↔ ∀ u ≤ t, m ≤ u → r < scaledSq X u ω := by
  unfold diffusiveTime
  rw [lt_firstAfter_iff]
  simp

theorem measurableSet_lt_diffusiveTime (hX : Adapted ℱ X) (r : ℝ) (m t : ℕ) :
    MeasurableSet[ℱ t] {ω | (t : ℕ∞) < diffusiveTime X r (fun _ ↦ (m : ℕ∞)) ω} := by
  have h := isStoppingTime_diffusiveTime hX r (isStoppingTime_const ℱ m) t
  have h2 : {ω | (t : ℕ∞) < diffusiveTime X r (fun _ ↦ (m : ℕ∞)) ω} =
      {ω | diffusiveTime X r (fun _ ↦ (m : ℕ∞)) ω ≤ t}ᶜ := by
    ext ω
    simp
  rw [h2]
  exact h.compl

/-- The process `V_t = Y_t 𝟙{σ_m > t}`. -/
@[expose] noncomputable def aboveScale (X : ℕ → Ω → ℝ) (r : ℝ) (m t : ℕ) : Ω → ℝ :=
  {ω | (t : ℕ∞) < diffusiveTime X r (fun _ ↦ (m : ℕ∞)) ω}.indicator (scaledSq X t)

section AboveScale

variable [IsProbabilityMeasure μ] {x₀ α β ρ K r : ℝ} {t₀ m t : ℕ}

theorem integrable_aboveScale (hX : Adapted ℱ X) (hx₀ : ∀ ω, X 0 ω = x₀)
    (h1 : HypothesisH1 μ ℱ X) (r : ℝ) (m t : ℕ) : Integrable (aboveScale X r m t) μ :=
  (integrable_scaledSq hX hx₀ h1 t).indicator (ℱ.le t _ (measurableSet_lt_diffusiveTime hX r m t))

/-- `𝔼(V_{t+1} | ℱ_t) ≤ (1 - 1 / (2 (t + 1))) V_t` for `t ≥ m`. -/
theorem condExp_aboveScale_succ_le (hX : Adapted ℱ X) (hx₀ : ∀ ω, X 0 ω = x₀)
    (h1 : HypothesisH1 μ ℱ X) (hmt : m ≤ t)
    (h6 : ∀ᵐ ω ∂μ, r < scaledSq X t ω →
      (μ[fun ω ↦ scaledSq X (t + 1) ω - scaledSq X t ω | ℱ t]) ω ≤
        -(scaledSq X t ω / (2 * (t + 1)))) :
    ∀ᵐ ω ∂μ, (μ[aboveScale X r m (t + 1) | ℱ t]) ω ≤
      (1 - 1 / (2 * ((t : ℝ) + 1))) * aboveScale X r m t ω := by
  set S := {ω | (t : ℕ∞) < diffusiveTime X r (fun _ ↦ (m : ℕ∞)) ω} with hS
  have hSF : MeasurableSet[ℱ t] S := measurableSet_lt_diffusiveTime hX r m t
  have hY := integrable_scaledSq hX hx₀ h1
  have h2 : aboveScale X r m (t + 1) ≤ᵐ[μ] S.indicator (scaledSq X (t + 1)) := by
    refine Eventually.of_forall fun ω ↦ ?_
    refine Set.indicator_le_indicator_of_subset (fun ω hω ↦ ?_) (scaledSq_nonneg X (t + 1)) ω
    have h : ((t : ℕ) : ℕ∞) < ((t + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self t
    exact h.trans hω
  have h3 := condExp_mono (m := ℱ t) (integrable_aboveScale hX hx₀ h1 r m (t + 1))
    ((hY (t + 1)).indicator (ℱ.le t _ hSF)) h2
  have h4 := condExp_indicator (hY (t + 1)) hSF
  have h5 := condExp_sub (hY (t + 1)) (hY t) (ℱ t)
  have h7 : μ[scaledSq X t | ℱ t] = scaledSq X t :=
    condExp_of_stronglyMeasurable (ℱ.le t) (measurable_scaledSq hX t).stronglyMeasurable (hY t)
  filter_upwards [h3, h4, h5, h6] with ω hω3 hω4 hω5 hω6
  refine hω3.trans (hω4.trans_le ?_)
  by_cases hω : ω ∈ S
  · have h8 : r < scaledSq X t ω := lt_diffusiveTime_iff.1 hω t le_rfl hmt
    have h9 : aboveScale X r m t ω = scaledSq X t ω := Set.indicator_of_mem hω _
    rw [Set.indicator_of_mem hω, h9]
    have h10 := hω6 h8
    have h11 : (μ[fun ω ↦ scaledSq X (t + 1) ω - scaledSq X t ω | ℱ t]) ω =
        (μ[scaledSq X (t + 1) | ℱ t]) ω - scaledSq X t ω := by
      have h12 : (fun ω ↦ scaledSq X (t + 1) ω - scaledSq X t ω) =
          scaledSq X (t + 1) - scaledSq X t := rfl
      rw [h12, hω5, Pi.sub_apply, h7]
    rw [h11] at h10
    have h13 : scaledSq X t ω / (2 * ((t : ℝ) + 1)) = 1 / (2 * ((t : ℝ) + 1)) * scaledSq X t ω := by
      ring
    linarith
  · have h9 : aboveScale X r m t ω = 0 := Set.indicator_of_notMem hω _
    rw [Set.indicator_of_notMem hω, h9, mul_zero]

theorem one_sub_nonneg (t : ℕ) : (0 : ℝ) ≤ 1 - 1 / (2 * ((t : ℝ) + 1)) := by
  have h : 1 / (2 * ((t : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  linarith

/-- Iterating the one-step estimate: `𝔼(V_t | ℱ_m) ≤ Y_m ∏_{k=m}^{t-1} (1 - 1 / (2 (k + 1)))`. -/
theorem condExp_aboveScale_le (hX : Adapted ℱ X) (hx₀ : ∀ ω, X 0 ω = x₀)
    (h1 : HypothesisH1 μ ℱ X)
    (h6 : ∀ t, m ≤ t → ∀ᵐ ω ∂μ, r < scaledSq X t ω →
      (μ[fun ω ↦ scaledSq X (t + 1) ω - scaledSq X t ω | ℱ t]) ω ≤
        -(scaledSq X t ω / (2 * (t + 1)))) (hmt : m ≤ t) :
    ∀ᵐ ω ∂μ, (μ[aboveScale X r m t | ℱ m]) ω ≤
      (∏ k ∈ Finset.Ico m t, (1 - 1 / (2 * ((k : ℝ) + 1)))) * scaledSq X m ω := by
  have hV := integrable_aboveScale hX hx₀ h1 (μ := μ) r m
  induction t, hmt using Nat.le_induction with
  | base =>
    have h2 : aboveScale X r m m ≤ᵐ[μ] scaledSq X m := by
      refine Eventually.of_forall fun ω ↦ ?_
      exact Set.indicator_le_self' (fun ω _ ↦ scaledSq_nonneg X m ω) ω
    have h3 := condExp_mono (m := ℱ m) (hV m) (integrable_scaledSq hX hx₀ h1 m) h2
    have h7 : μ[scaledSq X m | ℱ m] = scaledSq X m :=
      condExp_of_stronglyMeasurable (ℱ.le m) (measurable_scaledSq hX m).stronglyMeasurable
        (integrable_scaledSq hX hx₀ h1 m)
    rw [h7] at h3
    filter_upwards [h3] with ω hω
    simpa using hω
  | succ t hmt ih =>
    -- the tower property and the one-step estimate
    have h2 := condExp_condExp_of_le (μ := μ) (f := aboveScale X r m (t + 1)) (ℱ.mono hmt)
      (ℱ.le t)
    have h3 := condExp_mono (m := ℱ m) integrable_condExp ((hV t).const_mul _)
      (condExp_aboveScale_succ_le hX hx₀ h1 hmt (h6 t hmt))
    have h4 := condExp_smul (μ := μ) (1 - 1 / (2 * ((t : ℝ) + 1))) (aboveScale X r m t) (ℱ m)
    filter_upwards [ih, h2, h3, h4] with ω hω hω2 hω3 hω4
    rw [← hω2, Finset.prod_Ico_succ_top hmt]
    refine hω3.trans ?_
    have h5 : (μ[fun ω ↦ (1 - 1 / (2 * ((t : ℝ) + 1))) * aboveScale X r m t ω | ℱ m]) ω =
        (1 - 1 / (2 * ((t : ℝ) + 1))) * (μ[aboveScale X r m t | ℱ m]) ω := hω4
    rw [h5]
    calc (1 - 1 / (2 * ((t : ℝ) + 1))) * (μ[aboveScale X r m t | ℱ m]) ω
        ≤ (1 - 1 / (2 * ((t : ℝ) + 1))) *
            ((∏ k ∈ Finset.Ico m t, (1 - 1 / (2 * ((k : ℝ) + 1)))) * scaledSq X m ω) :=
          mul_le_mul_of_nonneg_left hω (one_sub_nonneg t)
      _ = _ := by ring

/-- `∏_{k=m}^{t-1} (1 - 1 / (2 (k + 1))) ≤ √2 (m / t) ^ (1 / 2)`. -/
theorem prod_one_sub_le (hm : 1 ≤ m) (hmt : m ≤ t) :
    ∏ k ∈ Finset.Ico m t, (1 - 1 / (2 * ((k : ℝ) + 1))) ≤ √2 * √((m : ℝ) / t) := by
  have h1 : ∏ k ∈ Finset.Ico m t, (1 - 1 / (2 * ((k : ℝ) + 1))) ≤
      √(((m : ℝ) + 1) / (t + 1)) := by
    induction t, hmt using Nat.le_induction with
    | base => simp [div_self (by positivity : (m : ℝ) + 1 ≠ 0)]
    | succ t hmt ih =>
      rw [Finset.prod_Ico_succ_top hmt]
      have h2 : 1 - 1 / (2 * ((t : ℝ) + 1)) ≤ √(((t : ℝ) + 1) / (t + 2)) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [le_div_iff₀ (by positivity)]
        have h3 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        have h4 : (1 - 1 / (2 * ((t : ℝ) + 1))) ^ 2 * (t + 2) =
            (2 * t + 1) ^ 2 * (t + 2) / (4 * (t + 1) ^ 2) := by field_simp; ring
        rw [h4, div_le_iff₀ (by positivity)]
        nlinarith
      calc (∏ k ∈ Finset.Ico m t, (1 - 1 / (2 * ((k : ℝ) + 1)))) * (1 - 1 / (2 * ((t : ℝ) + 1)))
          ≤ √(((m : ℝ) + 1) / (t + 1)) * √(((t : ℝ) + 1) / (t + 2)) :=
            mul_le_mul ih h2 (one_sub_nonneg t) (Real.sqrt_nonneg _)
        _ = √(((m : ℝ) + 1) / (((t + 1 : ℕ) : ℝ) + 1)) := by
            rw [← Real.sqrt_mul (by positivity)]
            congr 1
            push_cast
            field_simp
            ring
  refine h1.trans ?_
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ht0 : (0 : ℝ) < t := by exact_mod_cast lt_of_lt_of_le hm hmt
  rw [← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) ht0]
  nlinarith

/-- `ℙ(σ_m > t | ℱ_m) ≤ √2 (Y_m / r) (m / t) ^ (1 / 2)`. -/
theorem condExp_lt_diffusiveTime_le (hX : Adapted ℱ X) (hx₀ : ∀ ω, X 0 ω = x₀)
    (h1 : HypothesisH1 μ ℱ X) (hr0 : 0 < r)
    (h6 : ∀ t, m ≤ t → ∀ᵐ ω ∂μ, r < scaledSq X t ω →
      (μ[fun ω ↦ scaledSq X (t + 1) ω - scaledSq X t ω | ℱ t]) ω ≤
        -(scaledSq X t ω / (2 * (t + 1)))) (hm : 1 ≤ m) (hmt : m ≤ t) :
    ∀ᵐ ω ∂μ, (μ[{ω | (t : ℕ∞) < diffusiveTime X r (fun _ ↦ (m : ℕ∞)) ω}.indicator
      (fun _ ↦ (1 : ℝ)) | ℱ m]) ω ≤ √2 * (scaledSq X m ω / r) * √((m : ℝ) / t) := by
  set S := {ω | (t : ℕ∞) < diffusiveTime X r (fun _ ↦ (m : ℕ∞)) ω} with hS
  have hSm : MeasurableSet S := ℱ.le t _ (measurableSet_lt_diffusiveTime hX r m t)
  -- on `{σ_m > t}` we have `V_t ≥ r`
  have h2 : S.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[μ] fun ω ↦ r⁻¹ * aboveScale X r m t ω := by
    refine Eventually.of_forall fun ω ↦ ?_
    by_cases hω : ω ∈ S
    · have h9 : aboveScale X r m t ω = scaledSq X t ω := Set.indicator_of_mem hω _
      have h8 : r < scaledSq X t ω := lt_diffusiveTime_iff.1 hω t le_rfl hmt
      simp only [Set.indicator_of_mem hω, h9]
      rw [inv_mul_eq_div, le_div_iff₀ hr0, one_mul]
      exact h8.le
    · have h9 : aboveScale X r m t ω = 0 := Set.indicator_of_notMem hω _
      simp [Set.indicator_of_notMem hω, h9]
  have h3 := condExp_mono (m := ℱ m) ((integrable_const (1 : ℝ)).indicator hSm)
    ((integrable_aboveScale hX hx₀ h1 r m t).const_mul r⁻¹) h2
  have h4 := condExp_smul (μ := μ) r⁻¹ (aboveScale X r m t) (ℱ m)
  filter_upwards [h3, h4, condExp_aboveScale_le hX hx₀ h1 h6 hmt] with ω hω3 hω4 hω5
  have h5 : (μ[fun ω ↦ r⁻¹ * aboveScale X r m t ω | ℱ m]) ω =
      r⁻¹ * (μ[aboveScale X r m t | ℱ m]) ω := hω4
  rw [h5] at hω3
  refine hω3.trans ?_
  have h7 := scaledSq_nonneg X m ω
  calc r⁻¹ * (μ[aboveScale X r m t | ℱ m]) ω
      ≤ r⁻¹ * ((∏ k ∈ Finset.Ico m t, (1 - 1 / (2 * ((k : ℝ) + 1)))) * scaledSq X m ω) := by gcongr
    _ ≤ r⁻¹ * (√2 * √((m : ℝ) / t) * scaledSq X m ω) := by
        have := prod_one_sub_le hm hmt
        gcongr
    _ = √2 * (scaledSq X m ω / r) * √((m : ℝ) / t) := by ring

/-- `ℙ(σ_m = ∞) = 0`. -/
theorem ae_diffusiveTime_const_lt_top (hX : Adapted ℱ X) (hx₀ : ∀ ω, X 0 ω = x₀)
    (h1 : HypothesisH1 μ ℱ X) (hr0 : 0 < r)
    (h6 : ∀ t, m ≤ t → ∀ᵐ ω ∂μ, r < scaledSq X t ω →
      (μ[fun ω ↦ scaledSq X (t + 1) ω - scaledSq X t ω | ℱ t]) ω ≤
        -(scaledSq X t ω / (2 * (t + 1)))) (hm : 1 ≤ m) :
    ∀ᵐ ω ∂μ, diffusiveTime X r (fun _ ↦ (m : ℕ∞)) ω < ⊤ := by
  set σ := diffusiveTime X r (fun _ ↦ (m : ℕ∞)) with hσ
  have hStop : MeasurableSet {ω | σ ω = ⊤} := by
    have h2 : {ω | σ ω = ⊤} = ⋂ t : ℕ, {ω | (t : ℕ∞) < σ ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h t ↦ h ▸ ENat.natCast_lt_top t, fun h ↦ ?_⟩
      by_contra hne
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
      exact absurd (h n) (by rw [← hn]; exact lt_irrefl _)
    rw [h2]
    exact MeasurableSet.iInter fun t ↦ ℱ.le t _ (measurableSet_lt_diffusiveTime hX r m t)
  -- the conditional probability of `{σ_m = ∞}` is at most every term of a null sequence
  have h3 : ∀ᵐ ω ∂μ, ∀ t, m ≤ t → (μ[{ω | σ ω = ⊤}.indicator (fun _ ↦ (1 : ℝ)) | ℱ m]) ω ≤
      √2 * (scaledSq X m ω / r) * √((m : ℝ) / t) := by
    refine ae_all_iff.2 fun t ↦ ?_
    by_cases hmt : m ≤ t
    · have h4 : {ω | σ ω = ⊤}.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[μ]
          {ω | (t : ℕ∞) < σ ω}.indicator (fun _ ↦ (1 : ℝ)) :=
        Eventually.of_forall fun ω ↦ Set.indicator_le_indicator_of_subset
          (fun ω (hω : σ ω = ⊤) ↦ show (t : ℕ∞) < σ ω from hω ▸ ENat.natCast_lt_top t)
          (fun _ ↦ zero_le_one) ω
      have h5 := condExp_mono (m := ℱ m) ((integrable_const (1 : ℝ)).indicator hStop)
        ((integrable_const (1 : ℝ)).indicator
          (ℱ.le t _ (measurableSet_lt_diffusiveTime hX r m t))) h4
      filter_upwards [h5, condExp_lt_diffusiveTime_le hX hx₀ h1 hr0 h6 hm hmt] with ω hω hω2 _
      exact hω.trans hω2
    · exact Eventually.of_forall fun ω h ↦ absurd h hmt
  have h4 : ∀ᵐ ω ∂μ, (μ[{ω | σ ω = ⊤}.indicator (fun _ ↦ (1 : ℝ)) | ℱ m]) ω ≤ 0 := by
    filter_upwards [h3] with ω hω
    have h5 : Tendsto (fun t : ℕ ↦ √2 * (scaledSq X m ω / r) * √((m : ℝ) / t)) atTop
        (𝓝 (√2 * (scaledSq X m ω / r) * √0)) :=
      ((Real.continuous_sqrt.tendsto 0).comp
        (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))).const_mul _
    rw [Real.sqrt_zero, mul_zero] at h5
    exact ge_of_tendsto h5 (eventually_atTop.2 ⟨m, fun t ht ↦ hω t ht⟩)
  have h5 : μ.real {ω | σ ω = ⊤} ≤ 0 := by
    calc μ.real {ω | σ ω = ⊤}
        = ∫ ω, {ω | σ ω = ⊤}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
          rw [integral_indicator hStop, setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ ω, (μ[{ω | σ ω = ⊤}.indicator (fun _ ↦ (1 : ℝ)) | ℱ m]) ω ∂μ :=
          (integral_condExp (ℱ.le m)).symm
      _ ≤ ∫ _, (0 : ℝ) ∂μ := integral_mono_ae integrable_condExp (integrable_zero _ _ _) h4
      _ = 0 := by simp
  have h7 : μ {ω | σ ω = ⊤} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top μ _)).1 (le_antisymm h5 measureReal_nonneg)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h7] with ω hω
  exact lt_top_iff_ne_top.2 hω

end AboveScale

/-- **Lemma 2.1.** Assume `α < 1`, `β ≥ (1 + α) / 2`, `ρ > 0` and `a > 0`. Suppose that (H1) holds
and that the drift condition (1) is satisfied for every `t ≥ t₀`. Then there is a deterministic
`r ≥ 1` such that, for every almost surely finite stopping time `s ≥ t₀`, almost surely
`inf {t ≥ s : Y_t ≤ r} < ∞`. -/
theorem exists_diffusiveTime_lt_top [IsProbabilityMeasure μ] (hX : Adapted ℱ X)
    (hnonneg : ∀ t ω, 0 ≤ X t ω) {x₀ : ℝ} (hx₀ : ∀ ω, X 0 ω = x₀) (ha : 0 < a) {α β ρ : ℝ}
    (hα : α < 1) (hβ : (1 + α) / 2 ≤ β) (hρ : 0 < ρ) (h1 : HypothesisH1 μ ℱ X) {t₀ : ℕ}
    (ht₀ : 1 ≤ t₀)
    (hdrift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω →
      (μ[increment X t | ℱ t]) ω ≤ ρ * (X t ω ^ α / (t : ℝ) ^ β)) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ s : Ω → ℕ∞, IsStoppingTime ℱ s → (∀ᵐ ω ∂μ, s ω < ⊤) →
      (∀ᵐ ω ∂μ, (t₀ : ℕ∞) ≤ s ω) → ∀ᵐ ω ∂μ, diffusiveTime X r s ω < ⊤ := by
  obtain ⟨K, -, hK⟩ := h1.exists_condExp_sq_le hX
  obtain ⟨r, hr1, hra, hr⟩ :=
    exists_forall_add_rpow_le (s := (1 + α) / 2) (by linarith) K ρ (a ^ 2) hρ
  refine ⟨r, hr1, fun s _ hfin hst₀ ↦ ?_⟩
  -- the deterministic times `m ≥ t₀`
  have h2 : ∀ᵐ ω ∂μ, ∀ m : ℕ, t₀ ≤ m → diffusiveTime X r (fun _ ↦ (m : ℕ∞)) ω < ⊤ := by
    refine ae_all_iff.2 fun m ↦ ?_
    by_cases hm : t₀ ≤ m
    · filter_upwards [ae_diffusiveTime_const_lt_top hX hx₀ h1 (by linarith)
        (fun t ht ↦ condExp_scaledSq_sub_le hX hnonneg hx₀ ha hβ hρ h1 ht₀ hdrift hK hra hr
          (hm.trans ht)) (ht₀.trans hm)] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h ↦ absurd h hm
  -- apply the result on each event `{s = m}`
  filter_upwards [h2, hfin, hst₀] with ω hω hω2 hω3
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hω2.ne
  rw [← hm] at hω3
  have h3 := hω m (by exact_mod_cast hω3)
  unfold diffusiveTime at h3 ⊢
  rw [firstAfter_lt_top_iff] at h3 ⊢
  rwa [← hm]

end SpatioTemporalDrift
