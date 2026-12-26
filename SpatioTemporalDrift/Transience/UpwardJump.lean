module

public import Mathlib.Probability.Notation
public import SpatioTemporalDrift.ConditionalBounds
public import SpatioTemporalDrift.StoppingTimes

/-! # Lemma 3.1: Step 1 and the launch

As for Lemma 2.2 we consider a process `x` observed from time `0` and adapted to a filtration `𝒢`;
Lemma 3.1 concerns `x_k = X_{s+k}` and `𝒢_k = ℱ_{s+k}`. The drift of `x` is nonnegative on
`{x_k ≥ a}`. With the constants `h` and `p` of the manuscript (`jumpSize` and `jumpProb`):

* `UpwardDrift.le_condExp_jump` is Step 1, inequality (27): `ℙ(Δ_{k+1} ≥ h | 𝒢_k) ≥ p` on
  `{a < x_k < a + 1}`, which contains `{a < x_k < a + 2h}`;
* `UpwardDrift.le_condExp_launch` and `UpwardDrift.condExp_sum_launchIndex_le` are the two
  inequalities of (29), for the first index `λ` with `x_λ ≤ a` or `x_λ ≥ a + h`. -/

public section

open Filter MeasureTheory
open scoped ENNReal ProbabilityTheory Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  {x : ℕ → Ω → ℝ} {a B K₀ ℓ : ℝ} {L : ℝ → ℝ}

/-- `h = min {1 / 4, B / (4 (L + a + 1))}`. -/
@[expose] noncomputable def jumpSize (a B ℓ : ℝ) : ℝ :=
  min (1 / 4) (B / (4 * (ℓ + a + 1)))

/-- `p = B / (4 L (L + a + 1))`. -/
@[expose] noncomputable def jumpProb (a B ℓ : ℝ) : ℝ :=
  B / (4 * ℓ * (ℓ + a + 1))

theorem jumpSize_pos (ha : 0 < a) (hB : 0 < B) (hℓ : 1 ≤ ℓ) : 0 < jumpSize a B ℓ :=
  lt_min (by norm_num) (by positivity)

theorem jumpSize_le : jumpSize a B ℓ ≤ 1 / 4 :=
  min_le_left _ _

theorem jumpProb_pos (ha : 0 < a) (hB : 0 < B) (hℓ : 1 ≤ ℓ) : 0 < jumpProb a B ℓ := by
  unfold jumpProb
  positivity

theorem jumpProb_le_one (ha : 0 < a) (hB : B ≤ 1) (hℓ : 1 ≤ ℓ) : jumpProb a B ℓ ≤ 1 := by
  unfold jumpProb
  rw [div_le_one (by positivity)]
  nlinarith

/-- The standing assumptions of Lemma 3.1 for a process observed from time `0`: the conditional
moment bounds that follow from (H1) and (H2), and a nonnegative drift on `{x_k ≥ a}`. We may assume
that `B ≤ 1`. -/
structure UpwardDrift (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (x : ℕ → Ω → ℝ) (a B K₀ : ℝ)
    (L : ℝ → ℝ) : Prop where
  bounds : HasMomentBounds μ 𝒢 x a B K₀ L
  a_pos : 0 < a
  B_pos : 0 < B
  B_le_one : B ≤ 1
  one_le_L : ∀ ε, 1 ≤ L ε
  drift_nonneg : ∀ k, ∀ᵐ ω ∂μ, a ≤ x k ω → 0 ≤ (μ[increment x k | 𝒢 k]) ω

/-- The first index `k ≥ 0` with `x_k ≤ a` or `x_k ≥ a + h`. -/
@[expose] noncomputable def launchIndex (x : ℕ → Ω → ℝ) (a h : ℝ) : Ω → ℕ∞ :=
  firstAfter (fun k ↦ {ω | x k ω ≤ a ∨ a + h ≤ x k ω}) fun _ ↦ 0

theorem mem_Ioo_of_lt_launchIndex {h : ℝ} {k : ℕ} {ω : Ω}
    (hk : (k : ℕ∞) < launchIndex x a h ω) : x k ω ∈ Set.Ioo a (a + h) := by
  have h1 := lt_firstAfter_iff.1 hk k le_rfl bot_le
  simp only [Set.mem_ofPred_eq, not_or, not_le] at h1
  exact h1

theorem isStoppingTime_launchIndex (hx : Adapted 𝒢 x) (a h : ℝ) :
    IsStoppingTime 𝒢 (launchIndex x a h) :=
  isStoppingTime_firstAfter fun t ↦ by
    have h1 : {ω : Ω | (0 : ℕ∞) ≤ t} = Set.univ := by simp
    rw [h1, Set.univ_inter]
    exact (measurableSet_le (hx t) measurable_const).union
      (measurableSet_le measurable_const (hx t))

/-- The pointwise inequality behind (27). If `a < y < a + 1` and `y + d ≥ 0`, then
`d² 𝟙{|d| ≤ ℓ} ≤ (ℓ + a + 1) d 𝟙{0 < d ≤ ℓ} + (a + 1) d² 𝟙{|d| > ℓ} / ℓ - (a + 1) d`, and
`d 𝟙{0 < d ≤ ℓ} ≤ h + ℓ 𝟙{d ≥ h}`. -/
theorem truncSq_le_of_lt {k : ℕ} {ω : Ω} {h : ℝ} (ha : 0 < a) (hℓ : 1 ≤ ℓ) (hh : 0 < h)
    (hx0 : 0 ≤ x (k + 1) ω) (hx1 : x k ω < a + 1) :
    truncSq x ℓ k ω ≤ (ℓ + a + 1) * h +
      (ℓ + a + 1) * ℓ * {ω | h ≤ increment x k ω}.indicator (fun _ ↦ (1 : ℝ)) ω +
      (a + 1) / ℓ * tailSq x ℓ k ω + -(a + 1) * increment x k ω := by
  have h1 : -(a + 1) ≤ increment x k ω := by
    unfold increment
    linarith
  have h2 : 0 ≤ (a + 1) / ℓ * tailSq x ℓ k ω :=
    mul_nonneg (by positivity) (tailSq_nonneg _ _ _ _)
  have h3 : 0 ≤ (ℓ + a + 1) * ℓ * {ω | h ≤ increment x k ω}.indicator (fun _ ↦ (1 : ℝ)) ω :=
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h4 : 0 ≤ (ℓ + a + 1) * h := by positivity
  set d := increment x k ω with hd
  by_cases hdℓ : |d| ≤ ℓ
  · have h5 : truncSq x ℓ k ω = d ^ 2 :=
      Set.indicator_of_mem (show ω ∈ {ω | |increment x k ω| ≤ ℓ} from hdℓ) _
    rw [h5]
    rcases le_or_gt d 0 with h6 | h6
    · nlinarith
    · have h7 : d ≤ ℓ := (le_abs_self d).trans hdℓ
      by_cases h8 : h ≤ d
      · have h9 : {ω | h ≤ increment x k ω}.indicator (fun _ ↦ (1 : ℝ)) ω = 1 :=
          Set.indicator_of_mem (show ω ∈ {ω | h ≤ increment x k ω} from h8) _
        rw [h9] at h3 ⊢
        have h10 : d ^ 2 ≤ ℓ * d := by nlinarith
        have h11 : ℓ * d + (a + 1) * d ≤ (ℓ + a + 1) * ℓ := by nlinarith
        linarith
      · have h10 : d ^ 2 ≤ ℓ * d := by nlinarith
        have h11 : ℓ * d + (a + 1) * d ≤ (ℓ + a + 1) * h := by nlinarith [not_le.1 h8]
        linarith
  · have h5 : truncSq x ℓ k ω = 0 :=
      Set.indicator_of_notMem (show ω ∉ {ω | |increment x k ω| ≤ ℓ} from hdℓ) _
    have h6 : tailSq x ℓ k ω = d ^ 2 :=
      Set.indicator_of_mem (show ω ∈ {ω | ℓ < |increment x k ω|} from not_le.1 hdℓ) _
    rw [h5, h6]
    have h7 : d ≤ d ^ 2 / ℓ := by
      rw [le_div_iff₀ (by linarith)]
      have h8 : ℓ ≤ |d| := (not_le.1 hdℓ).le
      calc d * ℓ ≤ |d| * ℓ := mul_le_mul_of_nonneg_right (le_abs_self d) (by linarith)
        _ ≤ |d| * |d| := mul_le_mul_of_nonneg_left h8 (abs_nonneg d)
        _ = d ^ 2 := by rw [abs_mul_abs_self]; ring
    have h8 : (a + 1) * d ≤ (a + 1) / ℓ * d ^ 2 := by
      calc (a + 1) * d ≤ (a + 1) * (d ^ 2 / ℓ) := by gcongr
        _ = (a + 1) / ℓ * d ^ 2 := by ring
    linarith

namespace UpwardDrift

variable [IsProbabilityMeasure μ] (hu : UpwardDrift μ 𝒢 x a B K₀ L)

include hu

/-- **Step 1** of the proof of Lemma 3.1, inequality (27). The truncation level is
`ℓ = L (B / (4 (a + 1)))`. -/
theorem le_condExp_jump (hℓ : ℓ = L (B / (4 * (a + 1)))) (k : ℕ) :
    ∀ᵐ ω ∂μ, a < x k ω → x k ω < a + 1 →
      jumpProb a B ℓ ≤ (μ⟦{ω | jumpSize a B ℓ ≤ increment x k ω} | 𝒢 k⟧) ω := by
  have ha := hu.a_pos
  have hB := hu.B_pos
  have hℓ1 : 1 ≤ ℓ := hℓ ▸ hu.one_le_L _
  have hh := jumpSize_pos ha hB hℓ1
  have hε : 0 < B / (4 * (a + 1)) := by positivity
  have hS : MeasurableSet[𝒢 k] {ω | a < x k ω ∧ x k ω < a + 1} :=
    (measurableSet_lt measurable_const (hu.bounds.adapted k)).inter
      (measurableSet_lt (hu.bounds.adapted k) measurable_const)
  have hJ : MeasurableSet {ω | jumpSize a B ℓ ≤ increment x k ω} :=
    measurableSet_le measurable_const (measurable_increment hu.bounds.adapted k)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ c ∈ ({(ℓ + a + 1) * jumpSize a B ℓ, (ℓ + a + 1) * ℓ, (a + 1) / ℓ,
      -(a + 1)} : Finset ℝ), |c| ≤ M := by
    refine ⟨∑ c ∈ ({(ℓ + a + 1) * jumpSize a B ℓ, (ℓ + a + 1) * ℓ, (a + 1) / ℓ,
      -(a + 1)} : Finset ℝ), |c|, fun c hc ↦ ?_⟩
    exact Finset.single_le_sum (f := fun c : ℝ ↦ |c|) (fun _ _ ↦ abs_nonneg _) hc
  have h1 := condExp_le_linear₃ (μ := μ) (𝒢.le k) hS (f := truncSq x ℓ k)
    (u := fun _ ↦ (ℓ + a + 1) * jumpSize a B ℓ) (p₁ := fun _ ↦ (ℓ + a + 1) * ℓ)
    (p₂ := fun _ ↦ (a + 1) / ℓ) (p₃ := fun _ ↦ -(a + 1))
    (D₁ := {ω | jumpSize a B ℓ ≤ increment x k ω}.indicator fun _ ↦ (1 : ℝ))
    (D₂ := tailSq x ℓ k) (D₃ := increment x k) (M := M)
    measurable_const measurable_const measurable_const measurable_const
    (fun _ _ ↦ hM _ (by simp)) (fun _ _ ↦ hM _ (by simp)) (fun _ _ ↦ hM _ (by simp))
    (fun _ _ ↦ hM _ (by simp)) (hu.bounds.integrable_truncSq ℓ k)
    ((integrable_const _).indicator hJ) (hu.bounds.integrable_tailSq ℓ k)
    (hu.bounds.integrable_increment k)
    (Eventually.of_forall fun ω hω ↦
      truncSq_le_of_lt ha hℓ1 hh (hu.bounds.nonneg (k + 1) ω) hω.2)
  have h2 := hu.bounds.le_condExp_truncSq hε k
  have h3 := hu.bounds.condExp_tailSq_le _ hε k
  rw [← hℓ] at h2 h3
  filter_upwards [h1, h2, h3, hu.drift_nonneg k] with ω hω1 hω2 hω3 hω4 hxa hxa1
  have h4 := hω1 ⟨hxa, hxa1⟩
  have h5 := hω2 hxa.le
  have h6 := hω4 hxa.le
  -- the tail contributes at most `B / 4`
  have h7 : (a + 1) / ℓ * (μ[tailSq x ℓ k | 𝒢 k]) ω ≤ B / 4 := by
    calc (a + 1) / ℓ * (μ[tailSq x ℓ k | 𝒢 k]) ω ≤ (a + 1) / ℓ * (B / (4 * (a + 1))) := by gcongr
      _ = B / 4 / ℓ := by field_simp
      _ ≤ B / 4 := div_le_self (by positivity) hℓ1
  have h8 : B / (4 * (a + 1)) ≤ B / 4 := by
    apply div_le_div_of_nonneg_left hB.le (by norm_num)
    linarith
  have h9 : (ℓ + a + 1) * jumpSize a B ℓ ≤ B / 4 := by
    calc (ℓ + a + 1) * jumpSize a B ℓ ≤ (ℓ + a + 1) * (B / (4 * (ℓ + a + 1))) := by
          have : jumpSize a B ℓ ≤ B / (4 * (ℓ + a + 1)) := min_le_right _ _
          gcongr
      _ = B / 4 := by field_simp
  have h10 : 0 ≤ (a + 1) * (μ[increment x k | 𝒢 k]) ω := mul_nonneg (by linarith) h6
  unfold jumpProb
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- By repeated conditioning, `ℙ(λ > n | 𝒢_0) ≤ (1 - p) ^ n`. -/
theorem condExp_lt_launchIndex_le (hℓ : ℓ = L (B / (4 * (a + 1)))) (n : ℕ) :
    ∀ᵐ ω ∂μ, (μ⟦{ω | (n : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω} | 𝒢 0⟧) ω ≤
      (1 - jumpProb a B ℓ) ^ n := by
  have ha := hu.a_pos
  have hB := hu.B_pos
  have hℓ1 : 1 ≤ ℓ := hℓ ▸ hu.one_le_L _
  have hh := jumpSize_pos ha hB hℓ1
  have hp1 := jumpProb_le_one ha hu.B_le_one hℓ1
  have hst := isStoppingTime_launchIndex hu.bounds.adapted a (jumpSize a B ℓ)
  have hm : ∀ n : ℕ, MeasurableSet[𝒢 n] {ω | (n : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω} :=
    fun n ↦ hst.measurableSet_gt n
  have hi : ∀ n : ℕ, Integrable ({ω | (n : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω}.indicator
      fun _ ↦ (1 : ℝ)) μ := fun n ↦ (integrable_const _).indicator (𝒢.le n _ (hm n))
  induction n with
  | zero =>
    have h1 := condExp_mono (m := 𝒢 0) (hi 0) (integrable_const (1 : ℝ))
      (Eventually.of_forall fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
    rw [condExp_const (𝒢.le 0)] at h1
    filter_upwards [h1] with ω hω
    simpa using hω
  | succ n ih =>
    have hJ : MeasurableSet {ω | jumpSize a B ℓ ≤ increment x n ω} :=
      measurableSet_le measurable_const (measurable_increment hu.bounds.adapted n)
    -- one step: a jump of size at least `h` ends the launch
    have h1 : ∀ᵐ ω ∂μ, (μ⟦{ω | ((n + 1 : ℕ) : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω} |
        𝒢 n⟧) ω ≤ (1 - jumpProb a B ℓ) *
          {ω | (n : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω}.indicator (fun _ ↦ (1 : ℝ)) ω := by
      have h2 := condExp_le_linear₃ (μ := μ) (𝒢.le n) (hm n)
        (f := {ω | ((n + 1 : ℕ) : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω}.indicator
          fun _ ↦ (1 : ℝ))
        (u := fun _ ↦ 1) (p₁ := fun _ ↦ -1) (p₂ := fun _ ↦ 0) (p₃ := fun _ ↦ 0)
        (D₁ := {ω | jumpSize a B ℓ ≤ increment x n ω}.indicator fun _ ↦ (1 : ℝ))
        (D₂ := fun _ ↦ 0) (D₃ := fun _ ↦ 0) (M := 1)
        measurable_const measurable_const measurable_const measurable_const (by simp) (by simp)
        (by simp) (by simp) (hi (n + 1)) ((integrable_const _).indicator hJ) (integrable_const _)
        (integrable_const _) (Eventually.of_forall fun ω hω ↦ by
          have h3 := mem_Ioo_of_lt_launchIndex hω
          by_cases h4 : ω ∈ {ω | ((n + 1 : ℕ) : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω}
          · have h5 := mem_Ioo_of_lt_launchIndex h4
            have h6 : ω ∉ {ω | jumpSize a B ℓ ≤ increment x n ω} := by
              simp only [Set.mem_ofPred_eq, not_le, increment]
              linarith [h3.1, h5.2]
            rw [Set.indicator_of_mem h4, Set.indicator_of_notMem h6]
            simp
          · rw [Set.indicator_of_notMem h4]
            have h7 : {ω | jumpSize a B ℓ ≤ increment x n ω}.indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1 :=
              Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω
            linarith)
      have h3 := condExp_ae_eq_on (μ := μ) (hm n).compl (hi (n + 1)) (integrable_zero Ω ℝ μ)
        fun ω hω ↦ by
          have h4 : ω ∉ {ω | ((n + 1 : ℕ) : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω} := by
            intro h5
            refine hω (lt_trans ?_ (Set.mem_ofPred_eq ▸ h5))
            exact_mod_cast Nat.lt_succ_self n
          exact Set.indicator_of_notMem h4 _
      filter_upwards [h2, h3, hu.le_condExp_jump hℓ n] with ω hω2 hω3 hω4
      by_cases hω : ω ∈ {ω | (n : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω}
      · have h4 := mem_Ioo_of_lt_launchIndex hω
        have h5 := hω4 h4.1 (by linarith [h4.2, jumpSize_le (a := a) (B := B) (ℓ := ℓ)])
        have h6 := hω2 hω
        rw [Set.indicator_of_mem hω]
        linarith
      · rw [hω3 hω, Set.indicator_of_notMem hω, mul_zero]
        have h4 : μ[(fun _ ↦ 0 : Ω → ℝ) | 𝒢 n] = 0 := condExp_zero
        exact (congr_fun h4 ω).le
    -- the tower property
    have h2 := condExp_condExp_of_le (μ := μ)
      (f := {ω | ((n + 1 : ℕ) : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω}.indicator
        fun _ ↦ (1 : ℝ)) (𝒢.mono (Nat.zero_le n)) (𝒢.le n)
    have h3 := condExp_mono (m := 𝒢 0) integrable_condExp ((hi n).const_mul _) h1
    have h4 := condExp_smul (μ := μ) (1 - jumpProb a B ℓ)
      ({ω | (n : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω}.indicator fun _ ↦ (1 : ℝ)) (𝒢 0)
    filter_upwards [ih, h2, h3, h4] with ω hω1 hω2 hω3 hω4
    rw [← hω2]
    have h5 : (μ[fun ω ↦ (1 - jumpProb a B ℓ) *
        {ω | (n : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω}.indicator (fun _ ↦ (1 : ℝ)) ω |
          𝒢 0]) ω = (1 - jumpProb a B ℓ) *
        (μ⟦{ω | (n : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω} | 𝒢 0⟧) ω := hω4
    refine hω3.trans ?_
    rw [h5, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hω1 (by linarith)

/-- The duration of the launch, the second inequality of (29): `𝔼(n ∧ λ | 𝒢_0) ≤ 1 / p`. -/
theorem condExp_sum_launchIndex_le (hℓ : ℓ = L (B / (4 * (a + 1)))) (n : ℕ) :
    ∀ᵐ ω ∂μ, (μ[fun ω ↦ ∑ k ∈ Finset.range n,
      {ω | (k : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω}.indicator (fun _ ↦ (1 : ℝ)) ω |
        𝒢 0]) ω ≤ 1 / jumpProb a B ℓ := by
  have ha := hu.a_pos
  have hℓ1 : 1 ≤ ℓ := hℓ ▸ hu.one_le_L _
  have hp := jumpProb_pos ha hu.B_pos hℓ1
  have hp1 := jumpProb_le_one ha hu.B_le_one hℓ1
  have hst := isStoppingTime_launchIndex hu.bounds.adapted a (jumpSize a B ℓ)
  have hi : ∀ n : ℕ, Integrable ({ω | (n : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω}.indicator
      fun _ ↦ (1 : ℝ)) μ := fun n ↦ (integrable_const _).indicator
        (𝒢.le n _ (hst.measurableSet_gt n))
  have h1 := condExp_finsetSum (s := Finset.range n) (f := fun k : ℕ ↦
    {ω | (k : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω}.indicator fun _ ↦ (1 : ℝ))
    (fun k _ ↦ hi k) (𝒢 0)
  have h2 : (fun ω ↦ ∑ k ∈ Finset.range n,
      {ω | (k : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω}.indicator (fun _ ↦ (1 : ℝ)) ω) =
      ∑ k ∈ Finset.range n,
        {ω | (k : ℕ∞) < launchIndex x a (jumpSize a B ℓ) ω}.indicator fun _ ↦ (1 : ℝ) := by
    ext ω
    simp
  rw [h2]
  filter_upwards [h1, ae_all_iff.2 (hu.condExp_lt_launchIndex_le hℓ)] with ω hω1 hω2
  rw [hω1, Finset.sum_apply]
  refine (Finset.sum_le_sum fun k _ ↦ hω2 k).trans ?_
  have h3 : ∑ k ∈ Finset.range n, (1 - jumpProb a B ℓ) ^ k ≤
      ∑' k : ℕ, (1 - jumpProb a B ℓ) ^ k :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).sum_le_tsum _
      fun k _ ↦ pow_nonneg (by linarith) k
  rw [tsum_geometric_of_lt_one (by linarith) (by linarith), sub_sub_cancel] at h3
  rw [one_div]
  exact h3

/-- The first inequality of (29): `ℙ(x_λ ≥ a + h | 𝒢_0) ≥ p` on `{x_0 > a}`. -/
theorem le_condExp_launch (hℓ : ℓ = L (B / (4 * (a + 1)))) :
    ∀ᵐ ω ∂μ, a < x 0 ω → jumpProb a B ℓ ≤ (μ⟦{ω | a + jumpSize a B ℓ ≤
      valueAt x (launchIndex x a (jumpSize a B ℓ)) ω} | 𝒢 0⟧) ω := by
  have ha := hu.a_pos
  have hℓ1 : 1 ≤ ℓ := hℓ ▸ hu.one_le_L _
  have hh := jumpSize_pos ha hu.B_pos hℓ1
  have hst := isStoppingTime_launchIndex hu.bounds.adapted a (jumpSize a B ℓ)
  have hJ : MeasurableSet {ω | jumpSize a B ℓ ≤ increment x 0 ω} :=
    measurableSet_le measurable_const (measurable_increment hu.bounds.adapted 0)
  have hG : MeasurableSet {ω | a + jumpSize a B ℓ ≤
      valueAt x (launchIndex x a (jumpSize a B ℓ)) ω} :=
    hst.measurableSpace_le _ (measurableSet_le measurable_const
      (measurable_valueAt hst hu.bounds.adapted))
  have hx0 := hu.bounds.adapted 0
  -- on `{a < x_0 < a + h}` a first jump of size at least `h` leads to `x_λ ≥ a + h`
  have h1 := condExp_mono_on (μ := μ) (𝒢.le 0)
    ((measurableSet_lt measurable_const hx0).inter (measurableSet_lt hx0 measurable_const) :
      MeasurableSet[𝒢 0] ({ω | a < x 0 ω} ∩ {ω | x 0 ω < a + jumpSize a B ℓ}))
    ((integrable_const (1 : ℝ)).indicator hJ) ((integrable_const (1 : ℝ)).indicator hG)
    (Eventually.of_forall fun ω hω ↦ by
      by_cases h2 : ω ∈ {ω | jumpSize a B ℓ ≤ increment x 0 ω}
      · have h3 : a + jumpSize a B ℓ ≤ x 1 ω := by
          have h4 : jumpSize a B ℓ ≤ x 1 ω - x 0 ω := h2
          linarith [hω.1.out]
        have h4 : launchIndex x a (jumpSize a B ℓ) ω = (1 : ℕ) := by
          refine firstAfter_eq_natCast bot_le (Or.inr h3) fun t ht _ ↦ ?_
          have h5 : t = 0 := by omega
          subst h5
          simp only [Set.mem_ofPred_eq, not_or, not_le]
          exact hω
        have h5 : ω ∈ {ω | a + jumpSize a B ℓ ≤
            valueAt x (launchIndex x a (jumpSize a B ℓ)) ω} := by
          rw [Set.mem_ofPred_eq, valueAt_of_eq x h4]
          exact h3
        rw [Set.indicator_of_mem h2, Set.indicator_of_mem h5]
      · rw [Set.indicator_of_notMem h2]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  -- on `{x_0 ≥ a + h}` we have `λ = 0`
  have h2 := condExp_ae_eq_on (μ := μ)
    (measurableSet_le measurable_const hx0 : MeasurableSet[𝒢 0]
      {ω | a + jumpSize a B ℓ ≤ x 0 ω})
    ((integrable_const (1 : ℝ)).indicator hG) (integrable_const (1 : ℝ)) fun ω hω ↦ by
      have h4 : launchIndex x a (jumpSize a B ℓ) ω = (0 : ℕ) :=
        firstAfter_eq_natCast bot_le (Or.inr hω) fun t ht ↦ absurd ht (Nat.not_lt_zero t)
      refine Set.indicator_of_mem (show ω ∈ {ω | a + jumpSize a B ℓ ≤
        valueAt x (launchIndex x a (jumpSize a B ℓ)) ω} from ?_) _
      rw [Set.mem_ofPred_eq, valueAt_of_eq x h4]
      exact hω
  filter_upwards [h1, h2, hu.le_condExp_jump hℓ 0] with ω hω1 hω2 hω3 hωa
  by_cases hω : x 0 ω < a + jumpSize a B ℓ
  · exact (hω3 hωa (by linarith [jumpSize_le (a := a) (B := B) (ℓ := ℓ)])).trans (hω1 ⟨hωa, hω⟩)
  · rw [hω2 (not_lt.1 hω), condExp_const (𝒢.le 0)]
    exact jumpProb_le_one ha hu.B_le_one hℓ1

end UpwardDrift

end SpatioTemporalDrift
