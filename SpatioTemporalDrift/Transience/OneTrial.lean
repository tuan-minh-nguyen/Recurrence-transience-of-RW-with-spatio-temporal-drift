module

public import SpatioTemporalDrift.Transience.Growth

/-! # Lemma 3.1: one trial

Let `s` be a stopping time with `X_s > a`, and let `N` be `ℱ_s`-measurable. As in the manuscript,

* `launchTime X a h s` is `λ = inf {t ≥ s : X_t ≤ a or X_t ≥ a + h}`, which equals `s` on
  `{X_s ≥ a + h}`;
* `growthTime X a h N s` is `τ = inf {t ≥ λ : X_t ≤ a or X_t > N}`. Since `N ≥ a + 2h`, it equals
  `λ` on `{X_λ > N} ∪ {X_λ < a + h}`;
* `G = {τ < ∞, X_τ > N}`.

`exists_one_trial` is **Lemma 3.1**. It is the special case `A = Ω` of `exists_one_trial_on`, where
the hypotheses are only required on an event `A ∈ ℱ_s`, and `τ = s` outside `A`. The proof of
Theorem 1.2 applies the lemma on the events `{a < X_u ≤ N}` and `{T_j < ∞}`. -/

public section

open Filter MeasureTheory
open scoped ENNReal ProbabilityTheory Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a B K₀ : ℝ} {L : ℝ → ℝ} {N : Ω → ℝ} {s : Ω → ℕ∞}

/-- `λ = inf {t ≥ s : X_t ≤ a or X_t ≥ a + h}`. -/
@[expose] noncomputable def launchTime (X : ℕ → Ω → ℝ) (a h : ℝ) (s : Ω → ℕ∞) : Ω → ℕ∞ :=
  firstAfter (fun t ↦ {ω | X t ω ≤ a ∨ a + h ≤ X t ω}) s

/-- `τ = inf {t ≥ λ : X_t ≤ a or X_t > N}`. -/
@[expose] noncomputable def growthTime (X : ℕ → Ω → ℝ) (a h : ℝ) (N : Ω → ℝ) (s : Ω → ℕ∞) :
    Ω → ℕ∞ :=
  firstAfter (fun t ↦ {ω | X t ω ≤ a ∨ N ω < X t ω}) (launchTime X a h s)

theorem launchTime_eq_add (X : ℕ → Ω → ℝ) (a h : ℝ) (s : Ω → ℕ∞) (ω : Ω) :
    launchTime X a h s ω = s ω + launchIndex (shift X s) a h ω :=
  firstAfter_eq_add_shift X (fun _ _ y ↦ y ≤ a ∨ a + h ≤ y) s ω

theorem growthTime_eq_add (X : ℕ → Ω → ℝ) (a h : ℝ) (N : Ω → ℝ) (s : Ω → ℕ∞) (ω : Ω) :
    growthTime X a h N s ω =
      launchTime X a h s ω + growthIndex (shift X (launchTime X a h s)) a N ω :=
  firstAfter_eq_add_shift X (fun ω _ y ↦ y ≤ a ∨ N ω < y) (launchTime X a h s) ω

theorem isStoppingTime_launchTime (hX : Adapted ℱ X) (a h : ℝ) (hs : IsStoppingTime ℱ s) :
    IsStoppingTime ℱ (launchTime X a h s) :=
  isStoppingTime_firstAfter fun t ↦ (hs.measurableSet_le t).inter
    ((measurableSet_le (hX t) measurable_const).union (measurableSet_le measurable_const (hX t)))

theorem isStoppingTime_growthTime (hX : Adapted ℱ X) (a h : ℝ) (hs : IsStoppingTime ℱ s)
    (hN : Measurable[hs.measurableSpace] N) : IsStoppingTime ℱ (growthTime X a h N s) := by
  have hl := isStoppingTime_launchTime hX a h hs
  have hN' : Measurable[hl.measurableSpace] N :=
    hN.mono (hs.measurableSpace_mono hl fun ω ↦ le_firstAfter) le_rfl
  refine isStoppingTime_firstAfter_of_eq fun n t hnt ↦ ?_
  have h1 : {ω | launchTime X a h s ω = (n : ℕ∞)} ∩ {ω | X t ω ≤ a ∨ N ω < X t ω} =
      {ω | launchTime X a h s ω = (n : ℕ∞)} ∩ ({ω | X t ω ≤ a} ∪
        {ω | {ω | launchTime X a h s ω = (n : ℕ∞)}.indicator N ω < X t ω}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
    refine and_congr_right fun h2 ↦ ?_
    rw [Set.indicator_of_mem (show ω ∈ {ω | launchTime X a h s ω = (n : ℕ∞)} from h2)]
  rw [h1]
  exact (ℱ.mono hnt _ (measurableSet_eq_natCast hl n)).inter
    ((measurableSet_le (hX t) measurable_const).union (measurableSet_lt
      ((measurable_indicator_eq_natCast hl hN' n).mono (ℱ.mono hnt) le_rfl) (hX t)))

/-- The process after a stopping time `s ≥ t₀` satisfies the assumptions of Lemma 3.1. -/
theorem upwardDrift_shift [IsProbabilityMeasure μ]
    (hb : HasMomentBounds μ ℱ X a B K₀ L) (ha : 0 < a) (hB : 0 < B) (hB1 : B ≤ 1)
    (hL : ∀ ε, 1 ≤ L ε) {t₀ : ℕ}
    (hdrift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω → 0 ≤ (μ[increment X t | ℱ t]) ω)
    (hs : IsStoppingTime ℱ s) (hst₀ : ∀ᵐ ω ∂μ, (t₀ : ℕ∞) ≤ s ω) :
    UpwardDrift μ (shiftFiltration hs) (shift X s) a B K₀ L := by
  refine ⟨hb.shift ha hs, ha, hB, hB1, hL, fun k ↦ ?_⟩
  have h1 : ∀ᵐ ω ∂μ, ∀ t : ℕ, t₀ ≤ t → a ≤ X t ω → 0 ≤ (μ[increment X t | ℱ t]) ω := by
    refine ae_all_iff.2 fun t ↦ ?_
    by_cases ht : t₀ ≤ t
    · filter_upwards [hdrift t ht] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h ↦ absurd h ht
  filter_upwards [hb.condExp_increment_shift hs k, h1, hst₀] with ω hω1 hω2 h2 hωa
  rw [hω1]
  cases hn : s ω with
  | top => rw [shift_of_eq_top _ hn]
  | coe n =>
    rw [shift_of_eq _ hn] at hωa ⊢
    rw [hn] at h2
    exact hω2 _ ((by exact_mod_cast h2 : t₀ ≤ n).trans (Nat.le_add_right n k)) hωa

/-- (H1) and (H2) with a normalised constant `B ≤ 1`. -/
theorem exists_hasMomentBounds_le_one [IsProbabilityMeasure μ] (hX : Adapted ℱ X)
    (hnonneg : ∀ t ω, 0 ≤ X t ω) (h1 : HypothesisH1 μ ℱ X) (h2 : HypothesisH2 μ ℱ X a) :
    ∃ (B K₀ : ℝ) (L : ℝ → ℝ), 0 < B ∧ B ≤ 1 ∧ 0 < K₀ ∧ (∀ ε, 1 ≤ L ε) ∧
      HasMomentBounds μ ℱ X a B K₀ L := by
  obtain ⟨B, K₀, L, hB, hK₀, hL, hb⟩ := exists_hasMomentBounds hX hnonneg h1 h2
  refine ⟨min B 1, K₀, L, lt_min hB one_pos, min_le_right _ _, hK₀, hL, hb.adapted, hb.nonneg,
    hb.integrable_sq, hb.condExp_sq_le, fun k ↦ ?_, hb.condExp_tailSq_le⟩
  filter_upwards [hb.le_condExp_sq k] with ω hω hωa using (min_le_left _ _).trans (hω hωa)

section Trial

variable [IsProbabilityMeasure μ] {t₀ : ℕ} {A : Set Ω} {h p ℓ : ℝ}

/-- The data of one trial on an event `A ∈ ℱ_s`: `s ≥ t₀`, `X_s > a` and `N ≥ N₀` on `A`, where
`N₀ = max {2 ℓ, a + 1}` for the truncation level `ℓ` of (28). -/
structure TrialHypotheses (μ : Measure Ω) (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (a B K₀ : ℝ)
    (L : ℝ → ℝ) (t₀ : ℕ) (s : Ω → ℕ∞) (hs : IsStoppingTime ℱ s) (N : Ω → ℝ) (A : Set Ω) :
    Prop where
  bounds : HasMomentBounds μ ℱ X a B K₀ L
  a_pos : 0 < a
  B_pos : 0 < B
  B_le_one : B ≤ 1
  one_le_L : ∀ ε, 1 ≤ L ε
  drift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω → 0 ≤ (μ[increment X t | ℱ t]) ω
  le_s : ∀ᵐ ω ∂μ, (t₀ : ℕ∞) ≤ s ω
  measurable_N : Measurable[hs.measurableSpace] N
  measurableSet : MeasurableSet[hs.measurableSpace] A
  lt_valueAt : ∀ ω ∈ A, a < valueAt X s ω
  le_N : ∀ ω ∈ A, 2 * L (B / 100) ≤ N ω ∧ a + 1 ≤ N ω

namespace TrialHypotheses

variable {hs : IsStoppingTime ℱ s} (H : TrialHypotheses μ ℱ X a B K₀ L t₀ s hs N A)

include H

omit [IsProbabilityMeasure μ] in
/-- The event `{X_τ > N}`. -/
theorem measurableSet_success (h : ℝ) :
    MeasurableSet {ω | N ω < valueAt X (growthTime X a h N s) ω} := by
  have hτ := isStoppingTime_growthTime H.bounds.adapted a h hs H.measurable_N
  exact measurableSet_lt (H.measurable_N.mono hs.measurableSpace_le le_rfl)
    ((measurable_valueAt hτ H.bounds.adapted).mono hτ.measurableSpace_le le_rfl)

/-- The estimates for the second stage, given `ℱ_λ`. On `A`:
* `𝔼(n ∧ (τ - λ) | ℱ_λ) ≤ 5 N² ℙ(X_τ > N | ℱ_λ) / B`, see (33);
* `ℙ(X_τ > N | ℱ_λ) ≥ h / (2 N)` on `{X_λ ≥ a + h}`. -/
theorem second_stage (hp : 0 < h) (hh1 : h ≤ 1 / 4)
    (hl : IsStoppingTime ℱ (launchTime X a h s)) :
    ∀ᵐ ω ∂μ, ω ∈ A →
      (∀ n : ℕ, (μ[fun ω ↦ ∑ k ∈ Finset.range n,
          {ω | (k : ℕ∞) < growthIndex (shift X (launchTime X a h s)) a N ω}.indicator
            (fun _ ↦ (1 : ℝ)) ω | hl.measurableSpace]) ω ≤
        5 / B * N ω ^ 2 * (μ⟦{ω | N ω < valueAt X (growthTime X a h N s) ω} |
          hl.measurableSpace⟧) ω) ∧
      (a + h ≤ valueAt X (launchTime X a h s) ω →
        h / (2 * N ω) ≤ (μ⟦{ω | N ω < valueAt X (growthTime X a h N s) ω} |
          hl.measurableSpace⟧) ω) := by
  have ha := H.a_pos
  have hB := H.B_pos
  have hsl : hs.measurableSpace ≤ hl.measurableSpace :=
    hs.measurableSpace_mono hl fun ω ↦ le_firstAfter
  have hu := upwardDrift_shift H.bounds ha hB H.B_le_one H.one_le_L H.drift hl
    (H.le_s.mono fun ω hω ↦ hω.trans le_firstAfter)
  have hXl := measurable_valueAt hl H.bounds.adapted
  have hNl : Measurable[hl.measurableSpace] N := H.measurable_N.mono hsl le_rfl
  have hNl0 : Measurable[shiftFiltration hl 0] N := by rwa [shiftFiltration_zero]
  have hst := isStoppingTime_growthIndex hu.bounds.adapted a hNl0
  have hGm := H.measurableSet_success h
  have hTi : ∀ n : ℕ, Integrable (fun ω ↦ ∑ k ∈ Finset.range n,
      {ω | (k : ℕ∞) < growthIndex (shift X (launchTime X a h s)) a N ω}.indicator
        (fun _ ↦ (1 : ℝ)) ω) μ := fun n ↦
    integrable_finsetSum _ fun k _ ↦ (integrable_const _).indicator
      ((shiftFiltration hl).le k _ (hst.measurableSet_gt k))
  -- the event `{X_τ > N}` in terms of the shifted process
  have hG : {ω | N ω < valueAt (shift X (launchTime X a h s))
      (growthIndex (shift X (launchTime X a h s)) a N) ω} =
      {ω | N ω < valueAt X (growthTime X a h N s) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [valueAt_shift, valueAt_congr X (s := growthTime X a h N s) (σ := fun ω ↦
      launchTime X a h s ω + growthIndex (shift X (launchTime X a h s)) a N ω)
      (growthTime_eq_add X a h N s ω)]
  -- on `{a + h ≤ X_λ ≤ N}` we apply the estimates for the growth stage
  have hE : MeasurableSet[hl.measurableSpace] (A ∩
      {ω | a + h ≤ valueAt X (launchTime X a h s) ω ∧
        valueAt X (launchTime X a h s) ω ≤ N ω}) :=
    (hsl _ H.measurableSet).inter
      ((measurableSet_le measurable_const hXl).inter (measurableSet_le hXl hNl))
  have h1 := hu.growth (ℓ := L (B / 100)) rfl hNl0
    (E := A ∩ {ω | a + h ≤ valueAt X (launchTime X a h s) ω ∧
      valueAt X (launchTime X a h s) ω ≤ N ω}) (by rwa [shiftFiltration_zero])
    fun ω hω ↦ by
      rw [shift_zero]
      exact ⟨⟨by linarith [hω.2.1], hω.2.2⟩, (H.le_N ω hω.1).1⟩
  rw [hG, shift_zero, shiftFiltration_zero] at h1
  -- on `{X_λ > N}` the event `{X_τ > N}` occurs
  have h2 := condExp_ae_eq_on (μ := μ) ((hsl _ H.measurableSet).inter (measurableSet_lt hNl hXl) :
      MeasurableSet[hl.measurableSpace] (A ∩
        {ω | N ω < valueAt X (launchTime X a h s) ω}))
    ((integrable_const (1 : ℝ)).indicator hGm) (integrable_const (1 : ℝ)) fun ω hω ↦ by
      have h3 : growthIndex (shift X (launchTime X a h s)) a N ω = (0 : ℕ) :=
        firstAfter_eq_natCast bot_le (Or.inr (by rw [shift_zero]; exact hω.2))
          fun t ht ↦ absurd ht (Nat.not_lt_zero t)
      refine Set.indicator_of_mem
        (show ω ∈ {ω | N ω < valueAt X (growthTime X a h N s) ω} from ?_) _
      have h4 : growthTime X a h N s ω = launchTime X a h s ω := by
        rw [growthTime_eq_add, h3]
        simp
      rw [Set.mem_ofPred_eq, valueAt_congr X h4]
      exact hω.2
  -- outside `{a + h ≤ X_λ ≤ N}` we have `τ = λ`
  have h3 : ∀ᵐ ω ∂μ, ∀ n : ℕ, ω ∈ A ∩ (A ∩ {ω | a + h ≤ valueAt X (launchTime X a h s) ω ∧
      valueAt X (launchTime X a h s) ω ≤ N ω})ᶜ →
        (μ[fun ω ↦ ∑ k ∈ Finset.range n,
          {ω | (k : ℕ∞) < growthIndex (shift X (launchTime X a h s)) a N ω}.indicator
            (fun _ ↦ (1 : ℝ)) ω | hl.measurableSpace]) ω = 0 := by
    refine ae_all_iff.2 fun n ↦ ?_
    have h4 := condExp_ae_eq_on (μ := μ) ((hsl _ H.measurableSet).inter hE.compl) (hTi n)
      (integrable_zero Ω ℝ μ) fun ω hω ↦ by
        have h5 : growthIndex (shift X (launchTime X a h s)) a N ω = (0 : ℕ) := by
          refine firstAfter_eq_natCast bot_le ?_ fun t ht ↦ absurd ht (Nat.not_lt_zero t)
          rw [Set.mem_ofPred_eq, shift_zero]
          by_contra! h6
          -- if `λ < ∞`, then `X_λ > a` implies `X_λ ≥ a + h`
          have h7 := lt_top_of_valueAt_pos (ha.trans h6.1)
          obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h7.ne
          obtain ⟨-, h8, -⟩ := of_firstAfter_eq hn.symm
          rw [valueAt_of_eq X hn.symm] at h6
          have h9 : a + h ≤ X n ω := h8.resolve_left (not_le.2 h6.1)
          refine hω.2 ⟨hω.1, ?_⟩
          rw [Set.mem_ofPred_eq, valueAt_of_eq X hn.symm]
          exact ⟨h9, h6.2⟩
        refine Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem ?_ _
        rw [Set.mem_ofPred_eq, h5]
        simp
    filter_upwards [h4] with ω hω hωS
    rw [hω hωS]
    have h5 : μ[(fun _ ↦ 0 : Ω → ℝ) | hl.measurableSpace] = 0 := condExp_zero
    exact congr_fun h5 ω
  have h4 : ∀ᵐ ω ∂μ, 0 ≤ (μ⟦{ω | N ω < valueAt X (growthTime X a h N s) ω} |
      hl.measurableSpace⟧) ω :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  filter_upwards [h1, h2, h3, h4] with ω hω1 hω2 hω3 hω4 hωA
  have hN1 : a + 1 ≤ N ω := (H.le_N ω hωA).2
  have hN0 : 0 < N ω := by linarith
  refine ⟨fun n ↦ ?_, fun h5 ↦ ?_⟩
  · by_cases hω : ω ∈ A ∩ {ω | a + h ≤ valueAt X (launchTime X a h s) ω ∧
        valueAt X (launchTime X a h s) ω ≤ N ω}
    · exact (hω1 hω).1 n
    · rw [hω3 n ⟨hωA, hω⟩]
      positivity
  · by_cases h6 : valueAt X (launchTime X a h s) ω ≤ N ω
    · have h7 := (hω1 ⟨hωA, h5, h6⟩).2
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    · rw [hω2 ⟨hωA, not_le.1 h6⟩, condExp_const hl.measurableSpace_le, div_le_one (by positivity)]
      linarith

/-- The estimates for the launch, given `ℱ_s`, see (29). -/
theorem first_stage (hℓ : ℓ = L (B / (4 * (a + 1)))) (hh : h = jumpSize a B ℓ) :
    ∀ᵐ ω ∂μ, ω ∈ A →
      (∀ n : ℕ, (μ[fun ω ↦ ∑ k ∈ Finset.range n,
          {ω | (k : ℕ∞) < launchIndex (shift X s) a h ω}.indicator (fun _ ↦ (1 : ℝ)) ω |
            hs.measurableSpace]) ω ≤ 1 / jumpProb a B ℓ) ∧
      jumpProb a B ℓ ≤ (μ⟦{ω | a + h ≤ valueAt X (launchTime X a h s) ω} |
        hs.measurableSpace⟧) ω := by
  have hu := upwardDrift_shift H.bounds H.a_pos H.B_pos H.B_le_one H.one_le_L H.drift hs H.le_s
  have h1 := hu.condExp_sum_launchIndex_le hℓ
  have h2 := hu.le_condExp_launch hℓ
  rw [← hh, shiftFiltration_zero] at h2
  rw [← hh] at h1
  simp only [shiftFiltration_zero] at h1
  have hG : {ω | a + h ≤ valueAt (shift X s) (launchIndex (shift X s) a h) ω} =
      {ω | a + h ≤ valueAt X (launchTime X a h s) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [valueAt_shift, valueAt_congr X (s := launchTime X a h s) (σ := fun ω ↦
      s ω + launchIndex (shift X s) a h ω) (launchTime_eq_add X a h s ω)]
  rw [hG] at h2
  filter_upwards [ae_all_iff.2 h1, h2] with ω hω1 hω2 hωA
  refine ⟨hω1, hω2 ?_⟩
  rw [shift_zero]
  exact H.lt_valueAt ω hωA

/-- **Step 3** of the proof of Lemma 3.1, given `ℱ_s`. On `A`:
* `ℙ(X_τ > N | ℱ_s) ≥ p h / (2 N)`, which is (25);
* `𝔼(n ∧ (τ - s) | ℱ_s) ≤ 1 / p + 5 N² ℙ(X_τ > N | ℱ_s) / B` for every `n`, which yields (26). -/
theorem combine (hℓ : ℓ = L (B / (4 * (a + 1)))) (hh : h = jumpSize a B ℓ) :
    ∀ᵐ ω ∂μ, ω ∈ A →
      jumpProb a B ℓ * h / (2 * N ω) ≤
        (μ⟦{ω | N ω < valueAt X (growthTime X a h N s) ω} | hs.measurableSpace⟧) ω ∧
      ∀ n : ℕ, (μ[fun ω ↦ ∑ k ∈ Finset.range n,
          {ω | (k : ℕ∞) < growthTime X a h N s ω - s ω}.indicator (fun _ ↦ (1 : ℝ)) ω |
            hs.measurableSpace]) ω ≤ 1 / jumpProb a B ℓ + 5 / B * N ω ^ 2 *
        (μ⟦{ω | N ω < valueAt X (growthTime X a h N s) ω} | hs.measurableSpace⟧) ω := by
  have ha := H.a_pos
  have hB := H.B_pos
  have hℓ1 : 1 ≤ ℓ := hℓ ▸ H.one_le_L _
  have hh0 : 0 < h := hh ▸ jumpSize_pos ha hB hℓ1
  have hh1 : h ≤ 1 / 4 := hh ▸ jumpSize_le
  have hl := isStoppingTime_launchTime H.bounds.adapted a h hs
  have hτ := isStoppingTime_growthTime H.bounds.adapted a h hs H.measurable_N
  have hsl : hs.measurableSpace ≤ hl.measurableSpace :=
    hs.measurableSpace_mono hl fun ω ↦ le_firstAfter
  have hsm := hs.measurableSpace_le
  have hGi : Integrable ({ω | N ω < valueAt X (growthTime X a h N s) ω}.indicator
      fun _ ↦ (1 : ℝ)) μ := (integrable_const _).indicator (H.measurableSet_success h)
  have hJi : Integrable ({ω | a + h ≤ valueAt X (launchTime X a h s) ω}.indicator
      fun _ ↦ (1 : ℝ)) μ := (integrable_const _).indicator (hl.measurableSpace_le _
    (measurableSet_le measurable_const (measurable_valueAt hl H.bounds.adapted)))
  have hN1 : ∀ ω ∈ A, 1 ≤ N ω := fun ω hω ↦ by linarith [(H.le_N ω hω).2]
  -- integrability of the truncated durations
  have hi : ∀ {σ : Ω → ℕ∞}, Measurable σ → ∀ n : ℕ, Integrable (fun ω ↦ ∑ k ∈ Finset.range n,
      {ω | (k : ℕ∞) < σ ω}.indicator (fun _ ↦ (1 : ℝ)) ω) μ := fun hσ n ↦
    integrable_finsetSum _ fun k _ ↦ (integrable_const _).indicator
      (hσ (MeasurableSet.of_discrete (s := Set.Ioi (k : ℕ∞))))
  have hu₁ := H.bounds.shift ha hs
  have hu₂ := H.bounds.shift ha hl
  have hlm := measurable_of_isStoppingTime (isStoppingTime_launchIndex hu₁.adapted a h)
  have hgm := measurable_of_isStoppingTime (isStoppingTime_growthIndex hu₂.adapted a
    (by rw [shiftFiltration_zero]; exact H.measurable_N.mono hsl le_rfl :
      Measurable[shiftFiltration hl 0] N))
  have hd := measurable_sub_of_isStoppingTime hτ hs
  have h2 := H.second_stage hh0 hh1 hl
  -- the tower property for the event `{X_τ > N}`
  have h3 := condExp_condExp_of_le (μ := μ)
    (f := {ω | N ω < valueAt X (growthTime X a h N s) ω}.indicator fun _ ↦ (1 : ℝ)) hsl
    hl.measurableSpace_le
  have h4 : ∀ᵐ ω ∂μ, 0 ≤ (μ⟦{ω | N ω < valueAt X (growthTime X a h N s) ω} |
      hl.measurableSpace⟧) ω :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  -- the lower bound for the success probability
  have h5 := condExp_le_linear₃ (μ := μ) hsm H.measurableSet
    (f := fun ω ↦ -(μ⟦{ω | N ω < valueAt X (growthTime X a h N s) ω} |
      hl.measurableSpace⟧) ω) (u := fun _ ↦ 0) (p₁ := fun ω ↦ -(h / (2 * N ω)))
    (D₁ := {ω | a + h ≤ valueAt X (launchTime X a h s) ω}.indicator fun _ ↦ (1 : ℝ))
    (p₂ := fun _ ↦ 0) (D₂ := fun _ ↦ 0) (p₃ := fun _ ↦ 0) (D₃ := fun _ ↦ 0) (M := 1)
    measurable_const ((H.measurable_N.const_mul 2).const_div h).neg measurable_const
    measurable_const (by simp) (fun ω hω ↦ by
      have h6 := hN1 ω hω
      rw [abs_neg, abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith) (by simp) (by simp) integrable_condExp.neg hJi (integrable_const _)
    (integrable_const _) (by
      filter_upwards [h2, h4] with ω hω2 hω4 hωA
      by_cases h6 : ω ∈ {ω | a + h ≤ valueAt X (launchTime X a h s) ω}
      · rw [Set.indicator_of_mem h6]
        linarith [(hω2 hωA).2 h6]
      · rw [Set.indicator_of_notMem h6]
        linarith)
  have h6 := condExp_neg (μ := μ) (μ⟦{ω | N ω < valueAt X (growthTime X a h N s) ω} |
      hl.measurableSpace⟧) hs.measurableSpace
  -- the duration of the second stage, on the events `{N ≤ M}`
  have h7 : ∀ᵐ ω ∂μ, ∀ M n : ℕ, ω ∈ A ∩ {ω | N ω ≤ M} →
      (μ[fun ω ↦ ∑ k ∈ Finset.range n,
        {ω | (k : ℕ∞) < growthIndex (shift X (launchTime X a h s)) a N ω}.indicator
          (fun _ ↦ (1 : ℝ)) ω | hs.measurableSpace]) ω ≤ 5 / B * N ω ^ 2 *
        (μ⟦{ω | N ω < valueAt X (growthTime X a h N s) ω} | hs.measurableSpace⟧) ω := by
    refine ae_all_iff.2 fun M ↦ ae_all_iff.2 fun n ↦ ?_
    have h8 := condExp_le_linear₃ (μ := μ) hsm
      (H.measurableSet.inter (H.measurable_N measurableSet_Iic) :
        MeasurableSet[hs.measurableSpace] (A ∩ {ω | N ω ≤ M}))
      (f := μ[fun ω ↦ ∑ k ∈ Finset.range n,
        {ω | (k : ℕ∞) < growthIndex (shift X (launchTime X a h s)) a N ω}.indicator
          (fun _ ↦ (1 : ℝ)) ω | hl.measurableSpace]) (u := fun _ ↦ 0)
      (p₁ := fun ω ↦ 5 / B * N ω ^ 2)
      (D₁ := μ⟦{ω | N ω < valueAt X (growthTime X a h N s) ω} | hl.measurableSpace⟧)
      (p₂ := fun _ ↦ 0) (D₂ := fun _ ↦ 0) (p₃ := fun _ ↦ 0) (D₃ := fun _ ↦ 0)
      (M := 5 / B * (M : ℝ) ^ 2) measurable_const ((H.measurable_N.pow_const 2).const_mul _)
      measurable_const measurable_const (fun _ _ ↦ by rw [abs_zero]; positivity) (fun ω hω ↦ by
        have h9 : 0 ≤ N ω := by linarith [hN1 ω hω.1]
        have h10 : N ω ≤ M := hω.2
        rw [abs_of_nonneg (by positivity)]
        gcongr) (fun _ _ ↦ by rw [abs_zero]; positivity) (fun _ _ ↦ by rw [abs_zero]; positivity)
      integrable_condExp integrable_condExp (integrable_const _) (integrable_const _) (by
        filter_upwards [h2] with ω hω2 hωA
        have h9 := (hω2 hωA.1).1 n
        linarith)
    have h9 := condExp_condExp_of_le (μ := μ) (f := fun ω ↦ ∑ k ∈ Finset.range n,
        {ω | (k : ℕ∞) < growthIndex (shift X (launchTime X a h s)) a N ω}.indicator
          (fun _ ↦ (1 : ℝ)) ω) hsl hl.measurableSpace_le
    filter_upwards [h8, h9, h3] with ω hω8 hω9 hω3 hω
    have h10 := hω8 hω
    rw [hω9, hω3] at h10
    linarith
  -- `τ - s = (λ - s) + (τ - λ)`
  have h8 : ∀ᵐ ω ∂μ, ∀ n : ℕ, ω ∈ A → (μ[fun ω ↦ ∑ k ∈ Finset.range n,
      {ω | (k : ℕ∞) < growthTime X a h N s ω - s ω}.indicator (fun _ ↦ (1 : ℝ)) ω |
        hs.measurableSpace]) ω ≤ 0 + 1 * (μ[fun ω ↦ ∑ k ∈ Finset.range n,
      {ω | (k : ℕ∞) < launchIndex (shift X s) a h ω}.indicator (fun _ ↦ (1 : ℝ)) ω |
        hs.measurableSpace]) ω + 1 * (μ[fun ω ↦ ∑ k ∈ Finset.range n,
      {ω | (k : ℕ∞) < growthIndex (shift X (launchTime X a h s)) a N ω}.indicator
        (fun _ ↦ (1 : ℝ)) ω | hs.measurableSpace]) ω +
          0 * (μ[fun _ ↦ 0 | hs.measurableSpace]) ω :=
    ae_all_iff.2 fun n ↦ condExp_le_linear₃ (μ := μ) hsm H.measurableSet (M := 1)
      measurable_const measurable_const measurable_const measurable_const (by simp) (by simp)
      (by simp) (by simp) (hi hd n) (hi hlm n) (hi hgm n) (integrable_const _)
      (Eventually.of_forall fun ω hω ↦ by
        have h9 := (lt_top_of_valueAt_pos (ha.trans (H.lt_valueAt ω hω))).ne
        have h10 : growthTime X a h N s ω - s ω = launchIndex (shift X s) a h ω +
            growthIndex (shift X (launchTime X a h s)) a N ω := by
          rw [growthTime_eq_add, launchTime_eq_add, add_assoc]
          exact (ENat.addLECancellable_of_ne_top h9).add_tsub_cancel_left
        have h11 := sum_indicator_lt_add_le (launchIndex (shift X s) a h)
          (growthIndex (shift X (launchTime X a h s)) a N)
          (fun ω ↦ growthTime X a h N s ω - s ω) h10 n
        linarith)
  filter_upwards [H.first_stage hℓ hh, h3, h5, h6, h7, h8] with ω hω1 hω3 hω5 hω6 hω7 hω8 hωA
  obtain ⟨M, hM⟩ := exists_nat_ge (N ω)
  have hN0 : 0 < N ω := by linarith [hN1 ω hωA]
  refine ⟨?_, fun n ↦ ?_⟩
  · have h9 := hω5 hωA
    have h10 : (μ[fun ω ↦ -(μ⟦{ω | N ω < valueAt X (growthTime X a h N s) ω} |
        hl.measurableSpace⟧) ω | hs.measurableSpace]) ω =
        -(μ⟦{ω | N ω < valueAt X (growthTime X a h N s) ω} | hs.measurableSpace⟧) ω := by
      rw [← hω3]
      exact hω6
    rw [h10] at h9
    have h11 : jumpProb a B ℓ * h / (2 * N ω) = h / (2 * N ω) * jumpProb a B ℓ := by ring
    have h12 : h / (2 * N ω) * jumpProb a B ℓ ≤ h / (2 * N ω) *
        (μ⟦{ω | a + h ≤ valueAt X (launchTime X a h s) ω} | hs.measurableSpace⟧) ω :=
      mul_le_mul_of_nonneg_left (hω1 hωA).2 (by positivity)
    linarith
  · have h9 := hω8 n hωA
    have h10 := (hω1 hωA).1 n
    have h11 := hω7 M n ⟨hωA, hM⟩
    linarith

/-- The conditional mean duration (26), and the almost sure finiteness of `τ` on `A`. -/
theorem duration (hℓ : ℓ = L (B / (4 * (a + 1)))) (hh : h = jumpSize a B ℓ) :
    ∀ᵐ ω ∂μ, ω ∈ A →
      (μ⁻[fun ω ↦ ((growthTime X a h N s ω - s ω : ℕ∞) : ℝ≥0∞) | hs.measurableSpace]) ω ≤
        ENNReal.ofReal (1 / jumpProb a B ℓ + 5 / B * N ω ^ 2 *
          (μ⟦{ω | N ω < valueAt X (growthTime X a h N s) ω} | hs.measurableSpace⟧) ω) ∧
      growthTime X a h N s ω < ⊤ := by
  have hτ := isStoppingTime_growthTime H.bounds.adapted a h hs H.measurable_N
  have hd := measurable_sub_of_isStoppingTime hτ hs
  have h1 := condLExp_natCast_le (μ := μ) (m := hs.measurableSpace) (S := A)
    (K := fun ω ↦ 1 / jumpProb a B ℓ + 5 / B * N ω ^ 2 *
      (μ⟦{ω | N ω < valueAt X (growthTime X a h N s) ω} | hs.measurableSpace⟧) ω)
    (fun k ↦ hd (MeasurableSet.of_discrete (s := Set.Ioi (k : ℕ∞)))) fun n ↦ by
      filter_upwards [H.combine hℓ hh] with ω hω hωA using (hω hωA).2 n
  have h2 := ae_lt_top_of_condLExp_lt_top (μ := μ) hs.measurableSpace_le hd H.measurableSet (by
    filter_upwards [h1] with ω hω hωA
    exact (hω hωA).trans_lt ENNReal.ofReal_lt_top)
  filter_upwards [h1, h2] with ω hω1 hω2 hωA
  refine ⟨hω1 hωA, ?_⟩
  have h3 := (lt_top_of_valueAt_pos (H.a_pos.trans (H.lt_valueAt ω hωA))).ne
  have h4 := hω2 hωA
  by_contra h5
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h3
  rw [not_lt_top_iff.1 h5, ← hn] at h4
  simp at h4

end TrialHypotheses

end Trial

/-- **Lemma 3.1 on an event.** Suppose that (H1), (H2) and (2) hold. There are deterministic
constants `N₀`, `c > 0` and `C` such that the following holds for every stopping time `s` with
`s ≥ t₀` almost surely, every `ℱ_s`-measurable `N` and every event `A ∈ ℱ_s` with `X_s > a` and
`N ≥ N₀` almost surely on `A`. (On `{X_s > a}` the time `s` is finite, by the convention `X_∞ = 0`.)
There are a stopping time `τ ≥ s`, with `τ = s` outside `A`, and an event `G ∈ ℱ_τ`, `G ⊆ A`, such
that almost surely on `A`

* `τ < ∞` and `X_t > a` for `s ≤ t < τ`, see (23);
* `G ⊆ {X_τ > N}` and `Gᶜ ⊆ {X_τ ≤ a}`, see (24);
* `ℙ(G | ℱ_s) ≥ c / N`, see (25);
* `𝔼(τ - s | ℱ_s) ≤ C (1 + N² ℙ(G | ℱ_s))`, see (26). -/
theorem exists_one_trial_on [IsProbabilityMeasure μ] (hX : Adapted ℱ X)
    (hnonneg : ∀ t ω, 0 ≤ X t ω) (ha : 0 < a) (h1 : HypothesisH1 μ ℱ X)
    (h2 : HypothesisH2 μ ℱ X a) {α β ρ : ℝ} (hρ : 0 < ρ) {t₀ : ℕ}
    (hdrift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω →
      ρ * (X t ω ^ α / (t : ℝ) ^ β) ≤ (μ[increment X t | ℱ t]) ω) :
    ∃ N₀ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (s : Ω → ℕ∞) (hs : IsStoppingTime ℱ s) (N : Ω → ℝ) (A : Set Ω),
      (∀ᵐ ω ∂μ, (t₀ : ℕ∞) ≤ s ω) → Measurable[hs.measurableSpace] N →
      MeasurableSet[hs.measurableSpace] A →
      (∀ᵐ ω ∂μ, ω ∈ A → a < valueAt X s ω ∧ N₀ ≤ N ω) →
      ∃ (τ : Ω → ℕ∞) (hτ : IsStoppingTime ℱ τ) (G : Set Ω),
        MeasurableSet[hτ.measurableSpace] G ∧ G ⊆ A ∧ (∀ ω, s ω ≤ τ ω) ∧
        (∀ ω, ω ∉ A → τ ω = s ω) ∧
        ∀ᵐ ω ∂μ, ω ∈ A →
          τ ω < ⊤ ∧
          (∀ t : ℕ, s ω ≤ t → (t : ℕ∞) < τ ω → a < X t ω) ∧
          ((ω ∈ G → N ω < valueAt X τ ω) ∧ (ω ∉ G → valueAt X τ ω ≤ a)) ∧
          c / N ω ≤ (μ⟦G | hs.measurableSpace⟧) ω ∧
          (μ⁻[fun ω ↦ ((τ ω - s ω : ℕ∞) : ℝ≥0∞) | hs.measurableSpace]) ω ≤
            ENNReal.ofReal (C * (1 + N ω ^ 2 * (μ⟦G | hs.measurableSpace⟧) ω)) := by
  classical
  obtain ⟨B, K₀, L, hB, hB1, hK₀, hL, hb⟩ := exists_hasMomentBounds_le_one hX hnonneg h1 h2
  set ℓ := L (B / (4 * (a + 1))) with hℓ
  set h := jumpSize a B ℓ with hh
  have hp := jumpProb_pos ha hB (hL _ : 1 ≤ ℓ)
  have hh0 : 0 < h := jumpSize_pos ha hB (hL _ : 1 ≤ ℓ)
  have hdrift0 : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω → 0 ≤ (μ[increment X t | ℱ t]) ω := by
    intro t ht
    filter_upwards [hdrift t ht] with ω hω hωa
    refine le_trans ?_ (hω hωa)
    have := hnonneg t ω
    positivity
  refine ⟨max (2 * L (B / 100)) (a + 1), jumpProb a B ℓ * h / 2, max (1 / jumpProb a B ℓ) (5 / B),
    by positivity, by positivity, fun s hs N A hst₀ hN hA hAN ↦ ?_⟩
  -- the event on which the conditions hold
  set A' : Set Ω := A ∩ {ω | a < valueAt X s ω ∧ max (2 * L (B / 100)) (a + 1) ≤ N ω} with hA'
  have hXs := measurable_valueAt hs hX
  have hA'm : MeasurableSet[hs.measurableSpace] A' :=
    hA.inter ((measurableSet_lt measurable_const hXs).inter (measurableSet_le measurable_const hN))
  have H : TrialHypotheses μ ℱ X a B K₀ L t₀ s hs N A' :=
    ⟨hb, ha, hB, hB1, hL, hdrift0, hst₀, hN, hA'm, fun ω hω ↦ hω.2.1, fun ω hω ↦
      ⟨(le_max_left _ _).trans hω.2.2, (le_max_right _ _).trans hω.2.2⟩⟩
  have hτ₀ := isStoppingTime_growthTime hX a h hs hN
  have hsτ₀ : ∀ ω, s ω ≤ growthTime X a h N s ω := fun ω ↦
    (le_firstAfter (P := fun t ↦ {ω | X t ω ≤ a ∨ a + h ≤ X t ω})).trans le_firstAfter
  have hτ := isStoppingTime_piecewise hs hτ₀ hs hsτ₀ (fun _ ↦ le_rfl) hA'm
  have hsτ : ∀ ω, s ω ≤ A'.piecewise (growthTime X a h N s) s ω := by
    intro ω
    by_cases hω : ω ∈ A'
    · rw [Set.piecewise_eq_of_mem _ _ _ hω]
      exact hsτ₀ ω
    · rw [Set.piecewise_eq_of_notMem _ _ _ hω]
  have hGm : MeasurableSet[hτ.measurableSpace]
      (A' ∩ {ω | N ω < valueAt X (A'.piecewise (growthTime X a h N s) s) ω}) :=
    ((hs.measurableSpace_mono hτ hsτ) _ hA'm).inter (measurableSet_lt
      (hN.mono (hs.measurableSpace_mono hτ hsτ) le_rfl) (measurable_valueAt hτ hX))
  refine ⟨A'.piecewise (growthTime X a h N s) s, hτ,
    A' ∩ {ω | N ω < valueAt X (A'.piecewise (growthTime X a h N s) s) ω}, hGm,
    fun ω hω ↦ hω.1.1, hsτ, fun ω hω ↦ Set.piecewise_eq_of_notMem _ _ _ fun h3 ↦ hω h3.1, ?_⟩
  -- on `A'` the time `τ` is `growthTime`, and `G` is the event `{X_τ > N}`
  have h3 : ∀ ω ∈ A', A'.piecewise (growthTime X a h N s) s ω = growthTime X a h N s ω :=
    fun ω hω ↦ Set.piecewise_eq_of_mem _ _ _ hω
  have h4 := condExp_ae_eq_on (μ := μ) hA'm
    ((integrable_const (1 : ℝ)).indicator (hτ.measurableSpace_le _ hGm))
    ((integrable_const (1 : ℝ)).indicator (H.measurableSet_success h)) fun ω hω ↦ by
      refine Set.indicator_eq_indicator ?_ rfl
      rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, valueAt_congr X (h3 ω hω)]
      exact and_iff_right hω
  have h5 : ∀ᵐ ω ∂μ, ω ∈ A' →
      (μ⁻[fun ω ↦ ((A'.piecewise (growthTime X a h N s) s ω - s ω : ℕ∞) : ℝ≥0∞) |
        hs.measurableSpace]) ω =
      (μ⁻[fun ω ↦ ((growthTime X a h N s ω - s ω : ℕ∞) : ℝ≥0∞) | hs.measurableSpace]) ω :=
    condLExp_congr_on hs.measurableSpace_le hA'm fun ω hω ↦ by rw [h3 ω hω]
  filter_upwards [hAN, h4, h5, H.combine hℓ hh, H.duration hℓ hh] with ω hω1 hω4 hω5 hω6 hω7 hωA
  have hω : ω ∈ A' := ⟨hωA, hω1 hωA⟩
  have hN0 : 0 < N ω := by linarith [(H.le_N ω hω).2]
  have h6 : valueAt X (A'.piecewise (growthTime X a h N s) s) ω =
      valueAt X (growthTime X a h N s) ω := valueAt_congr X (h3 ω hω)
  rw [h3 ω hω, h6, hω4 hω, hω5 hω]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hω7 hω).2.ne
  obtain ⟨-, h7, h8⟩ := of_firstAfter_eq hn.symm
  have hQ : 0 ≤ (μ⟦{ω | N ω < valueAt X (growthTime X a h N s) ω} | hs.measurableSpace⟧) ω :=
    le_trans (by positivity) (hω6 hω).1
  refine ⟨(hω7 hω).2, fun t hst htτ ↦ ?_, ⟨fun h9 ↦ ?_, fun h9 ↦ ?_⟩, ?_, ?_⟩
  · -- before `λ`, and between `λ` and `τ`
    by_cases h9 : (t : ℕ∞) < launchTime X a h s ω
    · have h10 := lt_firstAfter_iff.1 h9 t le_rfl hst
      rw [Set.mem_ofPred_eq, not_or, not_le] at h10
      exact h10.1
    · have h10 := lt_firstAfter_iff.1 htτ t le_rfl (not_lt.1 h9)
      rw [Set.mem_ofPred_eq, not_or, not_le] at h10
      exact h10.1
  · have h10 := h9.2
    rwa [Set.mem_ofPred_eq, h6] at h10
  · rw [valueAt_of_eq X hn.symm]
    refine h7.resolve_right fun h10 ↦ h9 ⟨hω, ?_⟩
    rw [Set.mem_ofPred_eq, h6, valueAt_of_eq X hn.symm]
    exact h10
  · calc jumpProb a B ℓ * h / 2 / N ω = jumpProb a B ℓ * h / (2 * N ω) := by field_simp
      _ ≤ _ := (hω6 hω).1
  · refine (hω7 hω).1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_add, mul_one]
    have h9 : 0 ≤ N ω ^ 2 * (μ⟦{ω | N ω < valueAt X (growthTime X a h N s) ω} |
        hs.measurableSpace⟧) ω := by positivity
    have h10 := mul_le_mul_of_nonneg_right (le_max_right (1 / jumpProb a B ℓ) (5 / B)) h9
    have h11 := le_max_left (1 / jumpProb a B ℓ) (5 / B)
    linarith

/-- **Lemma 3.1.** Suppose that (H1), (H2) and (2) hold. There are deterministic constants `N₀`,
`c > 0` and `C` such that the following holds. Let `s` be a stopping time with `t₀ ≤ s < ∞` and
`X_s > a` almost surely, and let `N` be `ℱ_s`-measurable with `N ≥ N₀` almost surely. Then there are
an almost surely finite stopping time `τ ≥ s` and an event `G ∈ ℱ_τ` such that, almost surely,

* `X_t > a` for every `s ≤ t < τ`;
* `G ⊆ {X_τ > N}` and `Gᶜ ⊆ {X_τ ≤ a}`;
* `ℙ(G | ℱ_s) ≥ c / N`;
* `𝔼(τ - s | ℱ_s) ≤ C (1 + N² ℙ(G | ℱ_s))`. -/
theorem exists_one_trial [IsProbabilityMeasure μ] (hX : Adapted ℱ X)
    (hnonneg : ∀ t ω, 0 ≤ X t ω) (ha : 0 < a) (h1 : HypothesisH1 μ ℱ X)
    (h2 : HypothesisH2 μ ℱ X a) {α β ρ : ℝ} (hρ : 0 < ρ) {t₀ : ℕ}
    (hdrift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω →
      ρ * (X t ω ^ α / (t : ℝ) ^ β) ≤ (μ[increment X t | ℱ t]) ω) :
    ∃ N₀ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (s : Ω → ℕ∞) (hs : IsStoppingTime ℱ s) (N : Ω → ℝ),
      (∀ᵐ ω ∂μ, s ω < ⊤) → (∀ᵐ ω ∂μ, (t₀ : ℕ∞) ≤ s ω) → (∀ᵐ ω ∂μ, a < valueAt X s ω) →
      Measurable[hs.measurableSpace] N → (∀ᵐ ω ∂μ, N₀ ≤ N ω) →
      ∃ (τ : Ω → ℕ∞) (hτ : IsStoppingTime ℱ τ) (G : Set Ω),
        (∀ᵐ ω ∂μ, τ ω < ⊤) ∧ (∀ ω, s ω ≤ τ ω) ∧ MeasurableSet[hτ.measurableSpace] G ∧
        (∀ᵐ ω ∂μ, ∀ t : ℕ, s ω ≤ t → (t : ℕ∞) < τ ω → a < X t ω) ∧
        (∀ᵐ ω ∂μ, (ω ∈ G → N ω < valueAt X τ ω) ∧ (ω ∉ G → valueAt X τ ω ≤ a)) ∧
        (∀ᵐ ω ∂μ, c / N ω ≤ (μ⟦G | hs.measurableSpace⟧) ω) ∧
        ∀ᵐ ω ∂μ, (μ⁻[fun ω ↦ ((τ ω - s ω : ℕ∞) : ℝ≥0∞) | hs.measurableSpace]) ω ≤
          ENNReal.ofReal (C * (1 + N ω ^ 2 * (μ⟦G | hs.measurableSpace⟧) ω)) := by
  obtain ⟨N₀, c, C, hc, hC, h⟩ := exists_one_trial_on hX hnonneg ha h1 h2 hρ hdrift
  refine ⟨N₀, c, C, hc, hC, fun s hs N _ hst₀ hXs hN hNN₀ ↦ ?_⟩
  obtain ⟨τ, hτ, G, hG, -, hsτ, -, h3⟩ := h s hs N Set.univ hst₀ hN MeasurableSet.univ (by
    filter_upwards [hXs, hNN₀] with ω hω1 hω2 _ using ⟨hω1, hω2⟩)
  refine ⟨τ, hτ, G, ?_, hsτ, hG, ?_, ?_, ?_, ?_⟩ <;>
    filter_upwards [h3] with ω hω
  exacts [(hω (Set.mem_univ ω)).1, (hω (Set.mem_univ ω)).2.1, (hω (Set.mem_univ ω)).2.2.1,
    (hω (Set.mem_univ ω)).2.2.2.1, (hω (Set.mem_univ ω)).2.2.2.2]

end SpatioTemporalDrift
