module

public import SpatioTemporalDrift

/-! # The definitions of the project and their usual forms

The theorems of this file are not used in the proofs of the main results. They confirm that the
definitions in `SpatioTemporalDrift/Model.lean` have the intended meaning.

* `hypothesisH1_iff` and `hypothesisH2_iff`: (H1) and (H2) are stated with the `[0, ∞]`-valued
  conditional expectation. They are equivalent to the inequalities for the usual conditional
  expectations of integrable random variables; in the case of (H1) this includes the integrability
  of `Δ_{t+1}²`.
* `isRecurrent_iff` and `isTransient_iff`: recurrence and transience as almost sure statements.
* `entranceTime_eq_iff` and `exitTime_eq_iff`: the times `σ_j` and `ζ_j` as least elements.
* `sojournTime_of_eq`: `R_j = ζ_j - σ_j`, with the value `∞` if the process does not leave `[0, a]`.
* `condLExp_stoppedSigmaAlgebra`: the `σ`-algebra `ℱ_τ` consists of the events `A` with
  `A ∩ {τ ≤ n} ∈ ℱ_n` for every `n`. In Mathlib these events are also required to belong to
  `ℱ_∞ = σ(⋃_n ℱ_n)`; some authors only require that they are events. On `{τ < ∞}` this makes no
  difference for conditional expectations, and hence none for (H3). -/

public section

open Filter MeasureTheory SpatioTemporalDrift
open scoped ENNReal NNReal

namespace StatementCheck

variable {Ω : Type*} {𝒜 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ 𝒜}
  {X : ℕ → Ω → ℝ} {a : ℝ}

/-- (H1) in terms of the usual conditional expectation. -/
theorem hypothesisH1_iff [IsProbabilityMeasure μ] (hX : Adapted ℱ X) :
    HypothesisH1 μ ℱ X ↔
      (∀ t, Integrable (fun ω ↦ (X (t + 1) ω - X t ω) ^ 2) μ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ t, ∀ᵐ ω ∂μ,
        (μ[{ω | L < |X (t + 1) ω - X t ω|}.indicator fun ω ↦ (X (t + 1) ω - X t ω) ^ 2 | ℱ t]) ω ≤
          ε := by
  have key : ∀ (L : ℝ) (t : ℕ), Integrable (tailSq X L t) μ → ∀ ε : ℝ, 0 < ε →
      ((∀ᵐ ω ∂μ, (μ⁻[{ω | L < |increment X t ω|}.indicator
        (fun ω ↦ ENNReal.ofReal (increment X t ω ^ 2)) | ℱ t]) ω ≤ ENNReal.ofReal ε) ↔
      ∀ᵐ ω ∂μ, (μ[tailSq X L t | ℱ t]) ω ≤ ε) := by
    intro L t hL ε hε
    rw [indicator_ofReal_eq_tailSq]
    have h1 := condLExp_ofReal (ℱ t) hL (Eventually.of_forall (tailSq_nonneg X L t))
    constructor <;> intro h <;> filter_upwards [h, h1] with ω hω hω1
    · rwa [hω1, ENNReal.ofReal_le_ofReal_iff hε.le] at hω
    · rwa [hω1, ENNReal.ofReal_le_ofReal_iff hε.le]
  constructor
  · intro h
    refine ⟨h.integrable_sq_increment hX, fun ε hε ↦ ?_⟩
    obtain ⟨L, hL⟩ := h ε hε
    exact ⟨L, fun t ↦ (key L t (h.integrable_tailSq hX L t) ε hε).1 (hL t)⟩
  · rintro ⟨hint, h⟩ ε hε
    obtain ⟨L, hL⟩ := h ε hε
    refine ⟨L, fun t ↦ (key L t ?_ ε hε).2 (hL t)⟩
    exact (hint t).mono' (measurable_tailSq hX L t).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (tailSq_nonneg X L t ω)]
        exact tailSq_le X L t ω)

/-- (H2) in terms of the usual conditional expectation, for square integrable increments. -/
theorem hypothesisH2_iff [IsProbabilityMeasure μ]
    (hint : ∀ t, Integrable (fun ω ↦ (X (t + 1) ω - X t ω) ^ 2) μ) :
    HypothesisH2 μ ℱ X a ↔
      ∃ B : ℝ, 0 < B ∧ ∀ t, ∀ᵐ ω ∂μ, a ≤ X t ω →
        B ≤ (μ[fun ω ↦ (X (t + 1) ω - X t ω) ^ 2 | ℱ t]) ω := by
  refine exists_congr fun B ↦ and_congr_right fun hB ↦ forall_congr' fun t ↦ ?_
  have h1 := condLExp_ofReal (ℱ t) (hint t) (Eventually.of_forall fun ω ↦ sq_nonneg _)
  constructor <;> intro h <;> filter_upwards [h, h1] with ω hω hω1 hωa
  · have h2 := hω hωa
    change ENNReal.ofReal B ≤ (μ⁻[fun ω ↦ ENNReal.ofReal ((X (t + 1) ω - X t ω) ^ 2) | ℱ t]) ω at h2
    rw [hω1, ENNReal.ofReal_le_ofReal_iff'] at h2
    exact h2.resolve_right (not_le.2 hB)
  · change ENNReal.ofReal B ≤ (μ⁻[fun ω ↦ ENNReal.ofReal ((X (t + 1) ω - X t ω) ^ 2) | ℱ t]) ω
    rw [hω1]
    exact ENNReal.ofReal_le_ofReal (hω hωa)

/-- Recurrence: almost surely `X_t < a` for infinitely many `t`. -/
theorem isRecurrent_iff [IsProbabilityMeasure μ] (hX : Adapted ℱ X) :
    IsRecurrent μ X a ↔ ∀ᵐ ω ∂μ, {t : ℕ | X t ω < a}.Infinite := by
  have h1 : {ω | ∃ᶠ t in atTop, X t ω < a} = {ω | {t : ℕ | X t ω < a}.Infinite} := by
    ext ω
    exact Nat.frequently_atTop_iff_infinite
  have hm : ∀ t, Measurable (X t) := fun t ↦ (hX t).mono (ℱ.le t) le_rfl
  have h2 : MeasurableSet {ω | ∃ᶠ t in atTop, X t ω < a} := by
    simp only [frequently_atTop, Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun t ↦
      (MeasurableSet.const _).inter (measurableSet_lt (hm t) measurable_const)
  unfold IsRecurrent
  rw [h1] at h2 ⊢
  exact (prob_compl_eq_zero_iff h2).symm

/-- Transience: almost surely `X_t` is eventually larger than any given level. -/
theorem isTransient_iff [IsProbabilityMeasure μ] (hX : Adapted ℱ X) :
    IsTransient μ X ↔ ∀ᵐ ω ∂μ, ∀ M : ℝ, ∃ T : ℕ, ∀ t ≥ T, M ≤ X t ω := by
  have h1 : MeasurableSet {ω | Tendsto (fun t ↦ X t ω) atTop atTop} :=
    measurableSet_tendsto atTop fun t ↦ (hX t).mono (ℱ.le t) le_rfl
  unfold IsTransient
  rw [← prob_compl_eq_zero_iff h1]
  simp only [tendsto_atTop, eventually_atTop]
  rfl

/-- `σ_{j+1} = n` if and only if `n` is the first time `t > ζ_j` with `X_t ≤ a`. -/
theorem entranceTime_eq_iff {j n : ℕ} {ω : Ω} :
    entranceTime X a (j + 1) ω = n ↔ IsLeast {t : ℕ | exitTime X a j ω < t ∧ X t ω ≤ a} n := by
  rw [entranceTime_succ]
  constructor
  · intro h
    obtain ⟨t, htn, ht1, ht2⟩ := nextEntrance_le_iff.1 h.le
    have h1 : ∀ t : ℕ, exitTime X a j ω < t ∧ X t ω ≤ a → n ≤ t := by
      intro t ht
      have h2 := nextEntrance_le_iff.2 ⟨t, le_rfl, ht.1, ht.2⟩
      rw [h] at h2
      exact_mod_cast h2
    obtain rfl : t = n := le_antisymm htn (h1 t ⟨ht1, ht2⟩)
    exact ⟨⟨ht1, ht2⟩, fun t ht ↦ h1 t ht⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine le_antisymm (nextEntrance_le_iff.2 ⟨n, le_rfl, h1, h2⟩) (le_iInf₂ fun t ht ↦ ?_)
    exact_mod_cast h3 ht

/-- `ζ_{j+1} = n` if and only if `n` is the first time `t ≥ σ_{j+1}` with `X_t > a`. -/
theorem exitTime_eq_iff {j n : ℕ} {ω : Ω} :
    exitTime X a (j + 1) ω = n ↔
      IsLeast {t : ℕ | entranceTime X a (j + 1) ω ≤ t ∧ a < X t ω} n := by
  rw [exitTime_succ]
  constructor
  · intro h
    obtain ⟨t, htn, ht1, ht2⟩ := nextExit_le_iff.1 h.le
    have h1 : ∀ t : ℕ, entranceTime X a (j + 1) ω ≤ t ∧ a < X t ω → n ≤ t := by
      intro t ht
      have h2 := nextExit_le_iff.2 ⟨t, le_rfl, ht.1, ht.2⟩
      rw [h] at h2
      exact_mod_cast h2
    obtain rfl : t = n := le_antisymm htn (h1 t ⟨ht1, ht2⟩)
    exact ⟨⟨ht1, ht2⟩, fun t ht ↦ h1 t ht⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine le_antisymm (nextExit_le_iff.2 ⟨n, le_rfl, h1, h2⟩) (le_iInf₂ fun t ht ↦ ?_)
    exact_mod_cast h3 ht

/-- The sojourn duration: `R_j = n - m` if `σ_j = m` and `ζ_j = n`, and `R_j = ∞` if `σ_j = m` and
the process does not leave `[0, a]` after the time `m`. -/
theorem sojournTime_of_eq {j m : ℕ} {ω : Ω} (hσ : entranceTime X a j ω = m) :
    (∀ n : ℕ, exitTime X a j ω = n → sojournTime X a j ω = ((n - m : ℕ) : ℕ∞)) ∧
      (exitTime X a j ω = ⊤ → sojournTime X a j ω = ⊤) := by
  refine ⟨fun n hn ↦ ?_, fun h ↦ ?_⟩
  · rw [sojournTime, hσ, hn, ENat.natCast_sub]
  · rw [sojournTime, hσ, h, ENat.top_sub_natCast]

/-- The conditional expectation given `ℱ_τ` on `{τ < ∞}` is the same for the two usual definitions
of `ℱ_τ`. -/
theorem condLExp_stoppedSigmaAlgebra [IsProbabilityMeasure μ] {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ) {𝒢 : MeasurableSpace Ω}
    (h𝒢 : ∀ A, MeasurableSet[𝒢] A ↔
      MeasurableSet[𝒜] A ∧ ∀ n : ℕ, MeasurableSet[ℱ n] (A ∩ {ω | τ ω ≤ n}))
    (f : Ω → ℝ≥0∞) :
    ∀ᵐ ω ∂μ, τ ω < ⊤ → (μ⁻[f | 𝒢]) ω = (μ⁻[f | hτ.measurableSpace]) ω := by
  classical
  have hsup : (⨆ n, (ℱ n : MeasurableSpace Ω)) ≤ 𝒜 := iSup_le ℱ.le
  have h𝒢𝒜 : 𝒢 ≤ 𝒜 := fun A hA ↦ ((h𝒢 A).1 hA).1
  have hle : hτ.measurableSpace ≤ 𝒢 := fun A hA ↦
    (h𝒢 A).2 ⟨hsup _ ((hτ.measurableSet A).1 hA).1, ((hτ.measurableSet A).1 hA).2⟩
  -- an event of `𝒢` that is contained in `{τ < ∞}` belongs to `ℱ_τ`
  have hS : ∀ A, MeasurableSet[𝒢] A → MeasurableSet[hτ.measurableSpace] (A ∩ {ω | τ ω < ⊤}) := by
    intro A hA
    have h1 : A ∩ {ω | τ ω < ⊤} = ⋃ n : ℕ, A ∩ {ω | τ ω ≤ n} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_and_left]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (ENat.natCast_lt_top n)⟩
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h.ne
      exact ⟨n, hn.symm.le⟩
    refine (hτ.measurableSet _).2 ⟨?_, fun n ↦ ?_⟩
    · rw [h1]
      exact MeasurableSet.iUnion fun n ↦
        le_iSup (fun n ↦ (ℱ n : MeasurableSpace Ω)) n _ (((h𝒢 A).1 hA).2 n)
    · have h2 : A ∩ {ω | τ ω < ⊤} ∩ {ω | τ ω ≤ n} = A ∩ {ω | τ ω ≤ n} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_lt (ENat.natCast_lt_top n)⟩, h.2⟩⟩
      exact h2 ▸ ((h𝒢 A).1 hA).2 n
  set S : Set Ω := {ω | τ ω < ⊤} with hSdef
  have hSm : MeasurableSet[hτ.measurableSpace] S := by simpa using hS Set.univ MeasurableSet.univ
  have hY : Measurable[hτ.measurableSpace]
      (S.piecewise (μ⁻[f | 𝒢]) (μ⁻[f | hτ.measurableSpace])) := by
    intro B hB
    rw [Set.piecewise_preimage, Set.ite]
    refine (hS _ (measurable_condLExp 𝒢 μ f hB)).union ?_
    exact (measurable_condLExp hτ.measurableSpace μ f hB).diff hSm
  have h1 : S.piecewise (μ⁻[f | 𝒢]) (μ⁻[f | hτ.measurableSpace]) =ᵐ[μ]
      μ⁻[f | hτ.measurableSpace] := by
    refine ae_eq_condLExp hτ.measurableSpace_le μ f hY fun B hB ↦ ?_
    have hBm := hτ.measurableSpace_le B hB
    have hSm' := hτ.measurableSpace_le S hSm
    rw [← lintegral_inter_add_sdiff _ B hSm', ← lintegral_inter_add_sdiff f B hSm']
    congr 1
    · rw [← setLIntegral_condLExp h𝒢𝒜 μ f (hle _ (hB.inter hSm))]
      exact setLIntegral_congr_fun (hBm.inter hSm') fun ω hω ↦ Set.piecewise_eq_of_mem _ _ _ hω.2
    · rw [← setLIntegral_condLExp hτ.measurableSpace_le μ f (hB.diff hSm)]
      exact setLIntegral_congr_fun (hBm.diff hSm') fun ω hω ↦
        Set.piecewise_eq_of_notMem _ _ _ hω.2
  filter_upwards [h1] with ω hω hωS
  rwa [Set.piecewise_eq_of_mem _ _ _ (show ω ∈ S from hωS)] at hω

end StatementCheck
