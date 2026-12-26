module

public import SpatioTemporalDrift.Model
public import Mathlib.MeasureTheory.Function.L2Space

/-! # First consequences of the hypotheses (H1) and (H2)

Hypothesis (H1) implies that the increments, and hence the process itself, are square integrable.
We then rewrite (H1) and (H2) for the real-valued conditional expectation `μ[· | ℱ t]`, and record
the uniform bound on the conditional second moments and the lower bound for the truncated ones. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a : ℝ}

/-- The part `Δ_{t+1}² 𝟙{|Δ_{t+1}| > L}` of the squared increment. -/
noncomputable def tailSq (X : ℕ → Ω → ℝ) (L : ℝ) (t : ℕ) : Ω → ℝ :=
  {ω | L < |increment X t ω|}.indicator fun ω ↦ increment X t ω ^ 2

/-- The truncated squared increment `Δ_{t+1}² 𝟙{|Δ_{t+1}| ≤ L}`. -/
noncomputable def truncSq (X : ℕ → Ω → ℝ) (L : ℝ) (t : ℕ) : Ω → ℝ :=
  {ω | |increment X t ω| ≤ L}.indicator fun ω ↦ increment X t ω ^ 2

theorem tailSq_nonneg (X : ℕ → Ω → ℝ) (L : ℝ) (t : ℕ) (ω : Ω) : 0 ≤ tailSq X L t ω :=
  Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω

theorem truncSq_nonneg (X : ℕ → Ω → ℝ) (L : ℝ) (t : ℕ) (ω : Ω) : 0 ≤ truncSq X L t ω :=
  Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω

theorem truncSq_add_tailSq (X : ℕ → Ω → ℝ) (L : ℝ) (t : ℕ) (ω : Ω) :
    truncSq X L t ω + tailSq X L t ω = increment X t ω ^ 2 := by
  by_cases h : |increment X t ω| ≤ L
  · simp [truncSq, tailSq, h]
  · simp [truncSq, tailSq, h, not_le.1 h]

theorem tailSq_le (X : ℕ → Ω → ℝ) (L : ℝ) (t : ℕ) (ω : Ω) :
    tailSq X L t ω ≤ increment X t ω ^ 2 := by
  linarith [truncSq_add_tailSq X L t ω, truncSq_nonneg X L t ω]

theorem truncSq_le (X : ℕ → Ω → ℝ) (L : ℝ) (t : ℕ) (ω : Ω) :
    truncSq X L t ω ≤ increment X t ω ^ 2 := by
  linarith [truncSq_add_tailSq X L t ω, tailSq_nonneg X L t ω]

theorem tailSq_anti (X : ℕ → Ω → ℝ) {L L' : ℝ} (hL : L ≤ L') (t : ℕ) (ω : Ω) :
    tailSq X L' t ω ≤ tailSq X L t ω :=
  Set.indicator_le_indicator_of_subset (fun _ h ↦ lt_of_le_of_lt hL h) (fun _ ↦ sq_nonneg _) ω

theorem sq_increment_le (X : ℕ → Ω → ℝ) (L : ℝ) (t : ℕ) (ω : Ω) :
    increment X t ω ^ 2 ≤ L ^ 2 + tailSq X L t ω := by
  by_cases h : |increment X t ω| ≤ L
  · have := sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
    linarith [tailSq_nonneg X L t ω]
  · have : tailSq X L t ω = increment X t ω ^ 2 := by simp [tailSq, not_le.1 h]
    rw [this]
    linarith [sq_nonneg L]

theorem measurable_increment (hX : Adapted ℱ X) (t : ℕ) : Measurable (increment X t) :=
  ((hX (t + 1)).mono (ℱ.le _) le_rfl).sub ((hX t).mono (ℱ.le _) le_rfl)

theorem measurable_tailSq (hX : Adapted ℱ X) (L : ℝ) (t : ℕ) : Measurable (tailSq X L t) :=
  ((measurable_increment hX t).pow_const 2).indicator
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_increment hX t)))

theorem measurable_truncSq (hX : Adapted ℱ X) (L : ℝ) (t : ℕ) : Measurable (truncSq X L t) :=
  ((measurable_increment hX t).pow_const 2).indicator
    (measurableSet_le (continuous_abs.measurable.comp (measurable_increment hX t)) measurable_const)

theorem indicator_ofReal_eq_tailSq (X : ℕ → Ω → ℝ) (L : ℝ) (t : ℕ) :
    ({ω | L < |increment X t ω|}.indicator fun ω ↦ ENNReal.ofReal (increment X t ω ^ 2)) =
      fun ω ↦ ENNReal.ofReal (tailSq X L t ω) := by
  ext ω
  by_cases h : L < |increment X t ω| <;> simp [tailSq, h]

/-- Under (H1) the squared increments are integrable. -/
theorem HypothesisH1.integrable_sq_increment [IsProbabilityMeasure μ] (h1 : HypothesisH1 μ ℱ X)
    (hX : Adapted ℱ X) (t : ℕ) : Integrable (fun ω ↦ increment X t ω ^ 2) μ := by
  obtain ⟨L, hL⟩ := h1 1 one_pos
  have htail : Integrable (tailSq X L t) μ := by
    rw [← lintegral_ofReal_ne_top_iff_integrable (measurable_tailSq hX L t).aestronglyMeasurable
      (Eventually.of_forall (tailSq_nonneg X L t))]
    have h := hL t
    rw [indicator_ofReal_eq_tailSq] at h
    refine ne_top_of_le_ne_top (b := (1 : ℝ≥0∞)) ENNReal.one_ne_top ?_
    calc ∫⁻ ω, ENNReal.ofReal (tailSq X L t ω) ∂μ
        = ∫⁻ ω, (μ⁻[fun ω ↦ ENNReal.ofReal (tailSq X L t ω) | ℱ t]) ω ∂μ :=
          (lintegral_condLExp (ℱ.le t) μ _).symm
      _ ≤ ∫⁻ _, ENNReal.ofReal 1 ∂μ := lintegral_mono_ae h
      _ = 1 := by simp
  refine Integrable.mono' ((integrable_const (L ^ 2)).add htail)
    ((measurable_increment hX t).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_increment_le X L t ω

theorem HypothesisH1.integrable_tailSq [IsProbabilityMeasure μ] (h1 : HypothesisH1 μ ℱ X)
    (hX : Adapted ℱ X) (L : ℝ) (t : ℕ) : Integrable (tailSq X L t) μ := by
  refine (h1.integrable_sq_increment hX t).mono' (measurable_tailSq hX L t).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (tailSq_nonneg X L t ω)]
  exact tailSq_le X L t ω

theorem HypothesisH1.integrable_truncSq [IsProbabilityMeasure μ] (h1 : HypothesisH1 μ ℱ X)
    (hX : Adapted ℱ X) (L : ℝ) (t : ℕ) : Integrable (truncSq X L t) μ := by
  refine (h1.integrable_sq_increment hX t).mono' (measurable_truncSq hX L t).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (truncSq_nonneg X L t ω)]
  exact truncSq_le X L t ω

/-- Under (H1) the increments are square integrable. -/
theorem HypothesisH1.memLp_increment [IsProbabilityMeasure μ] (h1 : HypothesisH1 μ ℱ X)
    (hX : Adapted ℱ X) (t : ℕ) : MemLp (increment X t) 2 μ :=
  (memLp_two_iff_integrable_sq (measurable_increment hX t).aestronglyMeasurable).2
    (h1.integrable_sq_increment hX t)

theorem HypothesisH1.integrable_increment [IsProbabilityMeasure μ] (h1 : HypothesisH1 μ ℱ X)
    (hX : Adapted ℱ X) (t : ℕ) : Integrable (increment X t) μ :=
  (h1.memLp_increment hX t).integrable one_le_two

/-- Under (H1) a process with deterministic initial state is square integrable. -/
theorem HypothesisH1.memLp [IsProbabilityMeasure μ] (h1 : HypothesisH1 μ ℱ X) (hX : Adapted ℱ X)
    {x₀ : ℝ} (hx₀ : ∀ ω, X 0 ω = x₀) (t : ℕ) : MemLp (X t) 2 μ := by
  induction t with
  | zero =>
    have : X 0 = fun _ ↦ x₀ := funext hx₀
    rw [this]
    exact memLp_const x₀
  | succ t ih =>
    have : X (t + 1) = X t + increment X t := by
      ext ω
      simp [increment]
    rw [this]
    exact ih.add (h1.memLp_increment hX t)

/-- (H1) for the real-valued conditional expectation; the truncation level can be taken above any
prescribed value. -/
theorem HypothesisH1.exists_condExp_tailSq_le [IsProbabilityMeasure μ] (h1 : HypothesisH1 μ ℱ X)
    (hX : Adapted ℱ X) {ε : ℝ} (hε : 0 < ε) (L₁ : ℝ) :
    ∃ L, L₁ ≤ L ∧ ∀ t, ∀ᵐ ω ∂μ, (μ[tailSq X L t | ℱ t]) ω ≤ ε := by
  obtain ⟨L, hL⟩ := h1 ε hε
  refine ⟨max L₁ L, le_max_left _ _, fun t ↦ ?_⟩
  have h := hL t
  rw [indicator_ofReal_eq_tailSq] at h
  have h2 := condLExp_ofReal (ℱ t) (h1.integrable_tailSq hX L t)
    (Eventually.of_forall (tailSq_nonneg X L t))
  have h3 : μ[tailSq X (max L₁ L) t | ℱ t] ≤ᵐ[μ] μ[tailSq X L t | ℱ t] :=
    condExp_mono (h1.integrable_tailSq hX _ t) (h1.integrable_tailSq hX _ t)
      (Eventually.of_forall (tailSq_anti X (le_max_right _ _) t))
  filter_upwards [h, h2, h3] with ω hω hω2 hω3
  rw [hω2, ENNReal.ofReal_le_ofReal_iff hε.le] at hω
  exact hω3.trans hω

/-- The expectation of the tail part of the squared increments is uniformly small. -/
theorem HypothesisH1.exists_integral_tailSq_le [IsProbabilityMeasure μ] (h1 : HypothesisH1 μ ℱ X)
    (hX : Adapted ℱ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ L, 0 ≤ L ∧ ∀ t, ∫ ω, tailSq X L t ω ∂μ ≤ ε := by
  obtain ⟨L, hL0, hL⟩ := h1.exists_condExp_tailSq_le hX hε 0
  refine ⟨L, hL0, fun t ↦ ?_⟩
  rw [← integral_condExp (ℱ.le t)]
  calc ∫ ω, (μ[tailSq X L t | ℱ t]) ω ∂μ ≤ ∫ _, ε ∂μ :=
        integral_mono_ae integrable_condExp (integrable_const _) (hL t)
    _ = ε := by simp

/-- Under (H1) the conditional second moments of the increments are uniformly bounded. -/
theorem HypothesisH1.exists_condExp_sq_le [IsProbabilityMeasure μ] (h1 : HypothesisH1 μ ℱ X)
    (hX : Adapted ℱ X) :
    ∃ K, 0 < K ∧ ∀ t, ∀ᵐ ω ∂μ, (μ[fun ω ↦ increment X t ω ^ 2 | ℱ t]) ω ≤ K := by
  obtain ⟨L, -, hL⟩ := h1.exists_condExp_tailSq_le hX one_pos 0
  refine ⟨L ^ 2 + 1, by positivity, fun t ↦ ?_⟩
  have h2 : μ[fun ω ↦ increment X t ω ^ 2 | ℱ t] ≤ᵐ[μ]
      μ[(fun _ ↦ L ^ 2) + tailSq X L t | ℱ t] :=
    condExp_mono (h1.integrable_sq_increment hX t)
      ((integrable_const _).add (h1.integrable_tailSq hX L t))
      (Eventually.of_forall (sq_increment_le X L t))
  have h3 := condExp_add (integrable_const (L ^ 2)) (h1.integrable_tailSq hX L t) (ℱ t)
  filter_upwards [hL t, h2, h3] with ω hω hω2 hω3
  rw [hω3, Pi.add_apply, condExp_const (ℱ.le t)] at hω2
  linarith

/-- (H2) for the real-valued conditional expectation. -/
theorem HypothesisH2.exists_le_condExp_sq [IsProbabilityMeasure μ] (h2 : HypothesisH2 μ ℱ X a)
    (h1 : HypothesisH1 μ ℱ X) (hX : Adapted ℱ X) :
    ∃ B, 0 < B ∧ ∀ t, ∀ᵐ ω ∂μ, a ≤ X t ω →
      B ≤ (μ[fun ω ↦ increment X t ω ^ 2 | ℱ t]) ω := by
  obtain ⟨B, hB, h⟩ := h2
  refine ⟨B, hB, fun t ↦ ?_⟩
  filter_upwards [h t, condLExp_ofReal (ℱ t) (h1.integrable_sq_increment hX t)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)] with ω hω hω2 hωa
  have h3 := hω hωa
  rw [hω2, ENNReal.ofReal_le_ofReal_iff'] at h3
  rcases h3 with h3 | h3
  · exact h3
  · linarith

/-- Under (H1) and (H2) the conditional second moments of the truncated increments are bounded below
on `{X_t ≥ a}`, for all large truncation levels. -/
theorem HypothesisH2.exists_le_condExp_truncSq [IsProbabilityMeasure μ]
    (h2 : HypothesisH2 μ ℱ X a) (h1 : HypothesisH1 μ ℱ X) (hX : Adapted ℱ X) :
    ∃ B L, 0 < B ∧ 0 < L ∧ ∀ t, ∀ᵐ ω ∂μ, a ≤ X t ω →
      B ≤ (μ[truncSq X L t | ℱ t]) ω := by
  obtain ⟨B, hB, h⟩ := h2.exists_le_condExp_sq h1 hX
  obtain ⟨L, hL1, hL⟩ := h1.exists_condExp_tailSq_le hX (half_pos hB) 1
  refine ⟨B / 2, L, half_pos hB, by linarith, fun t ↦ ?_⟩
  have h3 := condExp_add (h1.integrable_truncSq hX L t) (h1.integrable_tailSq hX L t) (ℱ t)
  have h4 : truncSq X L t + tailSq X L t = fun ω ↦ increment X t ω ^ 2 :=
    funext (truncSq_add_tailSq X L t)
  rw [h4] at h3
  filter_upwards [h t, hL t, h3] with ω hω hω2 hω3 hωa
  have h5 := hω hωa
  rw [hω3, Pi.add_apply] at h5
  linarith

end SpatioTemporalDrift
