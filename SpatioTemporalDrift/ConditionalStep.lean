module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Martingale.Convergence

/-! # Conditional expectation: a one-step estimate and a zero-one criterion

* `setIntegral_le_of_le_linear`: if a random variable is bounded on `S ∈ m` by `u + p D + q V` with
  `m`-measurable `p` and `q`, then its integral over `S` is estimated through the conditional
  expectations of `D` and `V`. Every one-step estimate of the project is an instance of it.
* `ae_mem_of_frequently`: an event whose conditional probability given `ℱ_n` is bounded below by a
  positive constant on `G_n`, for events `G_n` that occur infinitely often almost surely, has
  probability one. This is Lévy's zero-one law. -/

public section

open Filter MeasureTheory
open scoped Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- Pulling out an `m`-measurable factor on a set `S ∈ m`. -/
theorem setIntegral_mul_condExp [IsFiniteMeasure μ] (hm : m ≤ m0) {S : Set Ω}
    (hS : MeasurableSet[m] S) {p D : Ω → ℝ} (hp : StronglyMeasurable[m] p) (hD : Integrable D μ)
    (hpD : IntegrableOn (fun ω ↦ p ω * D ω) S μ) :
    IntegrableOn (fun ω ↦ p ω * (μ[D | m]) ω) S μ ∧
      ∫ ω in S, p ω * (μ[D | m]) ω ∂μ = ∫ ω in S, p ω * D ω ∂μ := by
  have hind : ∀ g : Ω → ℝ, S.indicator p * g = S.indicator fun ω ↦ p ω * g ω := by
    intro g
    ext ω
    by_cases hω : ω ∈ S <;> simp [hω]
  have hint : Integrable (S.indicator p * D) μ := by
    rw [hind]
    exact hpD.integrable_indicator (hm S hS)
  have hpull : μ[S.indicator p * D | m] =ᵐ[μ] S.indicator p * μ[D | m] :=
    condExp_mul_of_stronglyMeasurable_left (hp.indicator hS) hint hD
  have hint' : Integrable (S.indicator p * μ[D | m]) μ := integrable_condExp.congr hpull
  constructor
  · rw [hind] at hint'
    exact (integrable_indicator_iff (hm S hS)).1 hint'
  · rw [← integral_indicator (hm S hS), ← integral_indicator (hm S hS), ← hind, ← hind,
      ← integral_congr_ae hpull, integral_condExp hm]

/-- The one-step estimate. If `f' ≤ u + p D + q V` on `S ∈ m`, with `p` and `q` measurable for `m`,
and `u + p 𝔼(D | m) + q 𝔼(V | m) ≤ g` on `S`, then `∫_S f' ≤ ∫_S g`. -/
theorem setIntegral_le_of_le_linear [IsFiniteMeasure μ] (hm : m ≤ m0) {S : Set Ω}
    (hS : MeasurableSet[m] S) {f' u p q D V g : Ω → ℝ}
    (hp : StronglyMeasurable[m] p) (hq : StronglyMeasurable[m] q)
    (hD : Integrable D μ) (hV : Integrable V μ)
    (hf' : IntegrableOn f' S μ) (hu : IntegrableOn u S μ) (hg : IntegrableOn g S μ)
    (hpD : IntegrableOn (fun ω ↦ p ω * D ω) S μ) (hqV : IntegrableOn (fun ω ↦ q ω * V ω) S μ)
    (h₁ : ∀ᵐ ω ∂μ, ω ∈ S → f' ω ≤ u ω + p ω * D ω + q ω * V ω)
    (h₂ : ∀ᵐ ω ∂μ, ω ∈ S → u ω + p ω * (μ[D | m]) ω + q ω * (μ[V | m]) ω ≤ g ω) :
    ∫ ω in S, f' ω ∂μ ≤ ∫ ω in S, g ω ∂μ := by
  obtain ⟨hpi, hpe⟩ := setIntegral_mul_condExp hm hS hp hD hpD
  obtain ⟨hqi, hqe⟩ := setIntegral_mul_condExp hm hS hq hV hqV
  have hsplit : ∀ {v w : Ω → ℝ}, IntegrableOn v S μ → IntegrableOn w S μ →
      ∫ ω in S, (u ω + v ω + w ω) ∂μ =
        ∫ ω in S, u ω ∂μ + ∫ ω in S, v ω ∂μ + ∫ ω in S, w ω ∂μ := by
    intro v w hv hw
    rw [← integral_add hu hv]
    exact integral_add (hu.add hv) hw
  calc ∫ ω in S, f' ω ∂μ ≤ ∫ ω in S, (u ω + p ω * D ω + q ω * V ω) ∂μ :=
        setIntegral_mono_on_ae hf' ((hu.add hpD).add hqV) (hm S hS) h₁
    _ = ∫ ω in S, (u ω + p ω * (μ[D | m]) ω + q ω * (μ[V | m]) ω) ∂μ := by
        rw [hsplit hpD hqV, hsplit hpi hqi, hpe, hqe]
    _ ≤ ∫ ω in S, g ω ∂μ :=
        setIntegral_mono_on_ae ((hu.add hpi).add hqi) hg (hm S hS) h₂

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

/-- If `ν μ(B) ≤ μ(B ∩ E)` for every `m`-measurable `B ⊆ G`, then the conditional probability of `E`
given `m` is at least `ν` almost surely on `G`. -/
theorem le_condExp_indicator [IsFiniteMeasure μ] (hm : m ≤ m0) {E G : Set Ω}
    (hE : MeasurableSet E) (hG : MeasurableSet[m] G) {ν : ℝ}
    (h : ∀ B, MeasurableSet[m] B → B ⊆ G → ν * μ.real B ≤ μ.real (B ∩ E)) :
    ∀ᵐ ω ∂μ, ω ∈ G → ν ≤ (μ[E.indicator (fun _ ↦ (1 : ℝ)) | m]) ω := by
  set g : Ω → ℝ := μ[E.indicator (fun _ ↦ (1 : ℝ)) | m] with hg
  have hgm : StronglyMeasurable[m] g := stronglyMeasurable_condExp
  have hgi : Integrable g μ := integrable_condExp
  have hEi : Integrable (E.indicator fun _ ↦ (1 : ℝ)) μ := (integrable_const _).indicator hE
  have hB : MeasurableSet[m] (G ∩ {ω | g ω < ν}) :=
    hG.inter (hgm.measurable measurableSet_Iio)
  have h1 : ∫ ω in G ∩ {ω | g ω < ν}, (ν - g ω) ∂μ ≤ 0 := by
    rw [integral_sub (integrable_const _) hgi.integrableOn, setIntegral_const, smul_eq_mul, hg,
      setIntegral_condExp hm hEi hB, setIntegral_indicator hE, setIntegral_const, smul_eq_mul,
      mul_one, mul_comm]
    linarith [h _ hB Set.inter_subset_left]
  have h2 : μ (G ∩ {ω | g ω < ν}) = 0 := by
    by_contra hne
    have hpos : 0 < ∫ ω in G ∩ {ω | g ω < ν}, (ν - g ω) ∂μ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · refine lt_of_lt_of_le (pos_iff_ne_zero.2 hne) (measure_mono fun ω hω ↦ ⟨?_, hω⟩)
        have : g ω < ν := hω.2
        simp only [Function.mem_support]
        linarith
      · refine (ae_restrict_iff' (hm _ hB)).2 (Eventually.of_forall fun ω hω ↦ ?_)
        have : g ω < ν := hω.2
        simp only [Pi.zero_apply]
        linarith
      · exact (integrable_const _).sub hgi.integrableOn
    linarith
  have h3 : ∀ᵐ ω ∂μ, ω ∉ G ∩ {ω | g ω < ν} := measure_eq_zero_iff_ae_notMem.1 h2
  filter_upwards [h3] with ω hω hωG
  by_contra! hlt
  exact hω ⟨hωG, hlt⟩

/-- A consequence of Lévy's zero-one law. Let `E` be an event such that, for all large `n`, its
conditional probability given `ℱ_n` is at least `ν > 0` on the event `G_n ∈ ℱ_n`. If almost surely
infinitely many of the events `G_n` occur, then `E` has probability one. -/
theorem ae_mem_of_frequently [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {E : Set Ω}
    (hE : MeasurableSet[⨆ n, ℱ n] E) {G : ℕ → Set Ω} (hG : ∀ n, MeasurableSet[ℱ n] (G n))
    {ν : ℝ} (hν : 0 < ν) {n₀ : ℕ}
    (h : ∀ n, n₀ ≤ n → ∀ B, MeasurableSet[ℱ n] B → B ⊆ G n → ν * μ.real B ≤ μ.real (B ∩ E))
    (hfreq : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ω ∈ G n) : ∀ᵐ ω ∂μ, ω ∈ E := by
  have hE0 : MeasurableSet E := (iSup_le fun n ↦ ℱ.le n : (⨆ n, ℱ n) ≤ m0) E hE
  have hlim := Integrable.tendsto_ae_condExp (ℱ := ℱ) (μ := μ)
    (g := E.indicator fun _ ↦ (1 : ℝ)) ((integrable_const _).indicator hE0)
    (stronglyMeasurable_const.indicator hE)
  have hlow : ∀ᵐ ω ∂μ, ∀ n, n₀ ≤ n → ω ∈ G n →
      ν ≤ (μ[E.indicator (fun _ ↦ (1 : ℝ)) | ℱ n]) ω := by
    refine ae_all_iff.2 fun n ↦ ?_
    by_cases hn : n₀ ≤ n
    · filter_upwards [le_condExp_indicator (ℱ.le n) hE0 (hG n) (h n hn)] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h' ↦ absurd h' hn
  filter_upwards [hlim, hlow, hfreq] with ω hω₁ hω₂ hω₃
  have hν1 : ν ≤ E.indicator (fun _ ↦ (1 : ℝ)) ω := by
    refine ge_of_tendsto_of_frequently hω₁ ?_
    exact (hω₃.and_eventually (eventually_ge_atTop n₀)).mono fun n hn ↦ hω₂ n hn.2 hn.1
  by_contra hne
  rw [Set.indicator_of_notMem hne] at hν1
  linarith

end SpatioTemporalDrift
