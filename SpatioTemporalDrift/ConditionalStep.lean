module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # One-step estimates for conditional expectations

If a random variable is bounded on an event `S ∈ m` by a linear expression in random variables
`D₁, D₂, …` whose coefficients are `m`-measurable, then its conditional expectation given `m` is
bounded on `S` by the same expression in `𝔼(D₁ | m), 𝔼(D₂ | m), …`. The drift estimates of the paper
are instances of this fact: `D` is an increment, its square, or the tail part of its square.

* `condExp_add_mul_add_mul`: the conditional expectation of `u + p D + q V`;
* `condExp_le_of_le_linear`, `condExp_le_linear₃`: the estimate on an event `S ∈ m`;
* `condExp_mono_on`: monotonicity on an event `S ∈ m`. -/

public section

open Filter MeasureTheory

namespace SpatioTemporalDrift

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- The conditional expectation of `u + p D + q V` for `m`-measurable `u`, `p` and `q`. -/
theorem condExp_add_mul_add_mul [IsFiniteMeasure μ] (hm : m ≤ m0) {u p q D V : Ω → ℝ}
    (hu : StronglyMeasurable[m] u) (hp : StronglyMeasurable[m] p) (hq : StronglyMeasurable[m] q)
    (hui : Integrable u μ) (hD : Integrable D μ) (hV : Integrable V μ)
    (hpD : Integrable (fun ω ↦ p ω * D ω) μ) (hqV : Integrable (fun ω ↦ q ω * V ω) μ) :
    μ[fun ω ↦ u ω + p ω * D ω + q ω * V ω | m] =ᵐ[μ]
      fun ω ↦ u ω + p ω * (μ[D | m]) ω + q ω * (μ[V | m]) ω := by
  have h1 : μ[(u + fun ω ↦ p ω * D ω) + fun ω ↦ q ω * V ω | m] =ᵐ[μ]
      μ[u + fun ω ↦ p ω * D ω | m] + μ[fun ω ↦ q ω * V ω | m] := condExp_add (hui.add hpD) hqV m
  have h2 : μ[u + fun ω ↦ p ω * D ω | m] =ᵐ[μ] μ[u | m] + μ[fun ω ↦ p ω * D ω | m] :=
    condExp_add hui hpD m
  have h3 : μ[fun ω ↦ p ω * D ω | m] =ᵐ[μ] p * μ[D | m] :=
    condExp_mul_of_stronglyMeasurable_left hp hpD hD
  have h4 : μ[fun ω ↦ q ω * V ω | m] =ᵐ[μ] q * μ[V | m] :=
    condExp_mul_of_stronglyMeasurable_left hq hqV hV
  have h5 : μ[u | m] = u := condExp_of_stronglyMeasurable hm hu hui
  have h6 : (fun ω ↦ u ω + p ω * D ω + q ω * V ω) =
      (u + fun ω ↦ p ω * D ω) + fun ω ↦ q ω * V ω := rfl
  rw [h6]
  filter_upwards [h1, h2, h3, h4] with ω hω1 hω2 hω3 hω4
  rw [hω1, Pi.add_apply, hω2, Pi.add_apply, hω3, hω4, h5]
  rfl

/-- The one-step estimate on an event `S ∈ m`, for conditional expectations. If
`f' ≤ u + p D + q V` on `S`, and `u + p 𝔼(D | m) + q 𝔼(V | m) ≤ g` on `S`, then `𝔼(f' | m) ≤ g`
on `S`. -/
theorem condExp_le_of_le_linear [IsFiniteMeasure μ] (hm : m ≤ m0) {S : Set Ω}
    (hS : MeasurableSet[m] S) {f' u p q D V g : Ω → ℝ} (hu : StronglyMeasurable[m] u)
    (hp : StronglyMeasurable[m] p) (hq : StronglyMeasurable[m] q)
    (hD : Integrable D μ) (hV : Integrable V μ) (hf' : Integrable f' μ)
    (hui : IntegrableOn u S μ) (hpD : IntegrableOn (fun ω ↦ p ω * D ω) S μ)
    (hqV : IntegrableOn (fun ω ↦ q ω * V ω) S μ)
    (h₁ : ∀ᵐ ω ∂μ, ω ∈ S → f' ω ≤ u ω + p ω * D ω + q ω * V ω)
    (h₂ : ∀ᵐ ω ∂μ, ω ∈ S → u ω + p ω * (μ[D | m]) ω + q ω * (μ[V | m]) ω ≤ g ω) :
    ∀ᵐ ω ∂μ, ω ∈ S → (μ[f' | m]) ω ≤ g ω := by
  have hSm := hm S hS
  have hind : ∀ {v W : Ω → ℝ}, IntegrableOn (fun ω ↦ v ω * W ω) S μ →
      Integrable (fun ω ↦ S.indicator v ω * W ω) μ := by
    intro v W h
    refine (h.integrable_indicator hSm).congr (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ S <;> simp [hω]
  have h3 := condExp_add_mul_add_mul hm (hu.indicator hS) (hp.indicator hS) (hq.indicator hS)
    (hui.integrable_indicator hSm) hD hV (hind hpD) (hind hqV)
  have h4 : S.indicator f' ≤ᵐ[μ]
      fun ω ↦ S.indicator u ω + S.indicator p ω * D ω + S.indicator q ω * V ω := by
    filter_upwards [h₁] with ω hω
    by_cases hωS : ω ∈ S
    · simpa [hωS] using hω hωS
    · simp [hωS]
  have h5 := condExp_mono (m := m) (hf'.indicator hSm)
    (((hui.integrable_indicator hSm).add (hind hpD)).add (hind hqV)) h4
  have h6 := condExp_indicator hf' hS
  filter_upwards [h₂, h3, h5, h6] with ω hω2 hω3 hω5 hω6 hωS
  have h7 : (μ[f' | m]) ω = (μ[S.indicator f' | m]) ω := by
    rw [hω6, Set.indicator_of_mem hωS]
  rw [h7]
  refine hω5.trans ((le_of_eq hω3).trans ?_)
  simpa [hωS] using hω2 hωS

/-- Monotonicity of the conditional expectation on an event `S ∈ m`. -/
theorem condExp_mono_on [IsFiniteMeasure μ] {S : Set Ω} (hm : m ≤ m0) (hS : MeasurableSet[m] S)
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ ω ∂μ, ω ∈ S → f ω ≤ g ω) : ∀ᵐ ω ∂μ, ω ∈ S → (μ[f | m]) ω ≤ (μ[g | m]) ω := by
  have h1 : S.indicator f ≤ᵐ[μ] S.indicator g := by
    filter_upwards [h] with ω hω
    by_cases hωS : ω ∈ S
    · simpa [hωS] using hω hωS
    · simp [hωS]
  have h2 := condExp_mono (m := m) (hf.indicator (hm S hS)) (hg.indicator (hm S hS)) h1
  filter_upwards [h2, condExp_indicator hf hS, condExp_indicator hg hS] with ω hω2 hω3 hω4 hω
  rwa [hω3, hω4, Set.indicator_of_mem hω, Set.indicator_of_mem hω] at hω2

/-- Taking conditional expectations given `m` in a linear inequality that holds on an event `S ∈ m`
and whose coefficients are `m`-measurable and bounded on `S`. -/
theorem condExp_le_linear₃ [IsFiniteMeasure μ] (hm : m ≤ m0) {S : Set Ω} (hS : MeasurableSet[m] S)
    {f u p₁ D₁ p₂ D₂ p₃ D₃ : Ω → ℝ} {M : ℝ} (hu : Measurable[m] u) (hp₁ : Measurable[m] p₁)
    (hp₂ : Measurable[m] p₂) (hp₃ : Measurable[m] p₃) (huM : ∀ ω ∈ S, |u ω| ≤ M)
    (hM₁ : ∀ ω ∈ S, |p₁ ω| ≤ M) (hM₂ : ∀ ω ∈ S, |p₂ ω| ≤ M) (hM₃ : ∀ ω ∈ S, |p₃ ω| ≤ M)
    (hf : Integrable f μ) (hD₁ : Integrable D₁ μ) (hD₂ : Integrable D₂ μ) (hD₃ : Integrable D₃ μ)
    (h : ∀ᵐ ω ∂μ, ω ∈ S → f ω ≤ u ω + p₁ ω * D₁ ω + p₂ ω * D₂ ω + p₃ ω * D₃ ω) :
    ∀ᵐ ω ∂μ, ω ∈ S → (μ[f | m]) ω ≤ u ω + p₁ ω * (μ[D₁ | m]) ω + p₂ ω * (μ[D₂ | m]) ω +
      p₃ ω * (μ[D₃ | m]) ω := by
  -- the coefficients, set to zero outside `S`, are bounded
  have hbd : ∀ {p : Ω → ℝ}, (∀ ω ∈ S, |p ω| ≤ M) → ∀ ω, ‖S.indicator p ω‖ ≤ |M| := by
    intro p hpM ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      exact (hpM ω hω).trans (le_abs_self M)
    · simp [hω]
  have hsm : ∀ {p : Ω → ℝ}, Measurable[m] p → StronglyMeasurable[m] (S.indicator p) :=
    fun hp ↦ (hp.indicator hS).stronglyMeasurable
  have hint : ∀ {p D : Ω → ℝ}, Measurable[m] p → (∀ ω ∈ S, |p ω| ≤ M) → Integrable D μ →
      Integrable (S.indicator p * D) μ := by
    intro p D hp hpM hD
    exact hD.bdd_mul ((hsm hp).mono hm).aestronglyMeasurable (Eventually.of_forall (hbd hpM))
  have hpull : ∀ {p D : Ω → ℝ}, Measurable[m] p → (∀ ω ∈ S, |p ω| ≤ M) → Integrable D μ →
      μ[S.indicator p * D | m] =ᵐ[μ] S.indicator p * μ[D | m] := fun hp hpM hD ↦
    condExp_mul_of_stronglyMeasurable_left (hsm hp) (hint hp hpM hD) hD
  have hui : Integrable (S.indicator u) μ :=
    (integrable_const |M|).mono' ((hsm hu).mono hm).aestronglyMeasurable
      (Eventually.of_forall (hbd huM))
  have h1 := condExp_mono_on (m := m) hm hS hf
    (((hui.add (hint hp₁ hM₁ hD₁)).add (hint hp₂ hM₂ hD₂)).add (hint hp₃ hM₃ hD₃)) (by
      filter_upwards [h] with ω hω hωS
      simpa [hωS] using hω hωS)
  have h2 := condExp_add ((hui.add (hint hp₁ hM₁ hD₁)).add (hint hp₂ hM₂ hD₂))
    (hint hp₃ hM₃ hD₃) m
  have h3 := condExp_add (hui.add (hint hp₁ hM₁ hD₁)) (hint hp₂ hM₂ hD₂) m
  have h4 := condExp_add hui (hint hp₁ hM₁ hD₁) m
  have h5 : μ[S.indicator u | m] = S.indicator u :=
    condExp_of_stronglyMeasurable hm (hsm hu) hui
  filter_upwards [h1, h2, h3, h4, hpull hp₁ hM₁ hD₁, hpull hp₂ hM₂ hD₂, hpull hp₃ hM₃ hD₃]
    with ω hω1 hω2 hω3 hω4 hω5 hω6 hω7 hωS
  have h6 := hω1 hωS
  rw [hω2, Pi.add_apply, hω3, Pi.add_apply, hω4, Pi.add_apply, hω5, hω6, hω7, h5] at h6
  simpa [hωS] using h6

end SpatioTemporalDrift
