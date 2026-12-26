module

public import SpatioTemporalDrift.StoppingConditional
public import SpatioTemporalDrift.Transience.Escape
public import SpatioTemporalDrift.Transience.OneTrial

/-! # Theorem 1.2, Step 1: visits to `[0, a]` on `{X_t ↛ ∞}`

Let `δ = β / (1 + α) ∈ [0, 1 / 2)`, and let `R` be a constant that is suitable for Lemma 3.2 and not
smaller than the constant `N₀` of Lemma 3.1 (`EscapeData`).

* `EscapeData.ae_exists_leave`: at every stopping time `u ≥ t₀` with `X_u > a` there is almost
  surely a later time `t ≥ u` with `X_t ≤ a` or `X_t > R (1 + t) ^ δ`. This is an application of
  Lemma 3.1 with `N = R (1 + u + n) ^ δ` and of the conditional Markov inequality, followed by
  `n → ∞`;
* `EscapeData.ae_frequently_le`: (39), `X_t ≤ a` infinitely often almost surely on `{X_t ↛ ∞}`. -/

public section

open Filter MeasureTheory
open scoped ENNReal ProbabilityTheory Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a δ R c C : ℝ} {t₀ : ℕ}

/-- The conclusions of Lemmas 3.1 and 3.2 that are used in the proof of Theorem 1.2, with
`δ = β / (1 + α)` and a common constant `R`. -/
structure EscapeData (μ : Measure Ω) (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (a δ R c C : ℝ)
    (t₀ : ℕ) : Prop where
  adapted : Adapted ℱ X
  R_pos : 1 ≤ R
  c_pos : 0 < c
  C_pos : 0 < C
  delta_nonneg : 0 ≤ δ
  delta_lt : δ < 1 / 2
  one_le_t₀ : 1 ≤ t₀
  /-- Lemma 3.2 -/
  escape : ∀ (s : Ω → ℕ∞) (hs : IsStoppingTime ℱ s), (∀ ω, (t₀ : ℕ∞) ≤ s ω) →
    ∀ᵐ ω ∂μ, (∃ n : ℕ, s ω = n ∧ R * (1 + (n : ℝ)) ^ δ ≤ X n ω) →
      1 / 2 ≤ (μ⟦{ω | Tendsto (fun t ↦ X t ω) atTop atTop} | hs.measurableSpace⟧) ω
  /-- Lemma 3.1 on an event `A ∈ ℱ_s`; the lower bound for `N` is `R`. -/
  trial : ∀ (s : Ω → ℕ∞) (hs : IsStoppingTime ℱ s) (N : Ω → ℝ) (A : Set Ω),
    (∀ ω, (t₀ : ℕ∞) ≤ s ω) → Measurable[hs.measurableSpace] N →
    MeasurableSet[hs.measurableSpace] A →
    (∀ᵐ ω ∂μ, ω ∈ A → a < valueAt X s ω ∧ R ≤ N ω) →
    ∃ (τ : Ω → ℕ∞) (hτ : IsStoppingTime ℱ τ) (G : Set Ω),
      MeasurableSet[hτ.measurableSpace] G ∧ G ⊆ A ∧ (∀ ω, s ω ≤ τ ω) ∧
      (∀ ω, ω ∉ A → τ ω = s ω) ∧
      ∀ᵐ ω ∂μ, ω ∈ A →
        τ ω < ⊤ ∧
        (∀ t : ℕ, s ω ≤ t → (t : ℕ∞) < τ ω → a < X t ω) ∧
        ((ω ∈ G → N ω < valueAt X τ ω) ∧ (ω ∉ G → valueAt X τ ω ≤ a)) ∧
        c / N ω ≤ (μ⟦G | hs.measurableSpace⟧) ω ∧
        (μ⁻[fun ω ↦ ((τ ω - s ω : ℕ∞) : ℝ≥0∞) | hs.measurableSpace]) ω ≤
          ENNReal.ofReal (C * (1 + N ω ^ 2 * (μ⟦G | hs.measurableSpace⟧) ω))

/-- Lemmas 3.1 and 3.2 provide the constants. -/
theorem exists_escapeData [IsProbabilityMeasure μ] (hX : Adapted ℱ X) (hnonneg : ∀ t ω, 0 ≤ X t ω)
    (ha : 0 < a) (h1 : HypothesisH1 μ ℱ X) (h2 : HypothesisH2 μ ℱ X a) {α β ρ : ℝ}
    (hα : α ∈ Set.Ioo (-1) 1) (hβ : β ∈ Set.Ico 0 ((α + 1) / 2)) (hρ : 0 < ρ) (ht₀ : 1 ≤ t₀)
    (hdrift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω →
      ρ * (X t ω ^ α / (t : ℝ) ^ β) ≤ (μ[increment X t | ℱ t]) ω) :
    ∃ R c C : ℝ, EscapeData μ ℱ X a (β / (1 + α)) R c C t₀ := by
  have h1α : 0 < 1 + α := by linarith [hα.1]
  obtain ⟨R, hR, hescape⟩ := exists_escape hX hnonneg ha h1 hα hβ hρ ht₀ hdrift
  obtain ⟨N₀, c, C, hc, hC, htrial⟩ := exists_one_trial_on hX hnonneg ha h1 h2 hρ hdrift
  refine ⟨max R N₀, c, C, hX, hR.trans (le_max_left _ _), hc, hC,
    div_nonneg hβ.1 h1α.le, ?_, ht₀, fun s hs hst₀ ↦ ?_, fun s hs N A hst₀ hN hA hAN ↦ ?_⟩
  · rw [div_lt_iff₀ h1α]
    linarith [hβ.2]
  · filter_upwards [hescape s hs (Eventually.of_forall hst₀)] with ω hω
    rintro ⟨n, hn, hXn⟩
    refine hω ⟨n, hn, le_trans ?_ hXn⟩
    gcongr
    exact le_max_left _ _
  · refine htrial s hs N A (Eventually.of_forall hst₀) hN hA ?_
    filter_upwards [hAN] with ω hω hωA
    exact ⟨(hω hωA).1, (le_max_right _ _).trans (hω hωA).2⟩

/-- Since `2 δ < 1`, `(1 + R² (1 + j + n) ^ (2 δ)) / n → 0` as `n → ∞`. -/
theorem tendsto_scale_div (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (C R : ℝ) (hC : 0 ≤ C) (j : ℕ) :
    Tendsto (fun n : ℕ ↦ C * (1 + (R * (1 + (j : ℝ) + n) ^ δ) ^ 2) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ C * ((n : ℝ)⁻¹ + R ^ 2 * (2 + (j : ℝ)) ^ (2 * δ) *
      (n : ℝ) ^ (-(1 - 2 * δ)))) atTop (𝓝 (C * (0 + R ^ 2 * (2 + (j : ℝ)) ^ (2 * δ) * 0))) := by
    refine (tendsto_inv_atTop_nhds_zero_nat.add (Tendsto.const_mul _ ?_)).const_mul C
    exact (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  simp only [mul_zero, add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h2 : ((1 + (j : ℝ) + n) ^ δ) ^ 2 ≤ (2 + (j : ℝ)) ^ (2 * δ) * (n : ℝ) ^ (2 * δ) := by
    have h3 : ((1 + (j : ℝ) + n) ^ δ) ^ 2 = (1 + (j : ℝ) + n) ^ (2 * δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    rw [h3, ← Real.mul_rpow (by positivity) hn0.le]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
  have h4 : (n : ℝ) ^ (-(1 - 2 * δ)) = (n : ℝ) ^ (2 * δ) / n := by
    rw [show -(1 - 2 * δ) = 2 * δ - 1 by ring, Real.rpow_sub hn0, Real.rpow_one]
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [h4, mul_pow, add_div, one_div]
  refine add_le_add le_rfl ?_
  calc R ^ 2 * ((1 + (j : ℝ) + n) ^ δ) ^ 2 / n
      ≤ R ^ 2 * ((2 + (j : ℝ)) ^ (2 * δ) * (n : ℝ) ^ (2 * δ)) / n := by gcongr
    _ = _ := by ring

namespace EscapeData

variable [IsProbabilityMeasure μ] (h : EscapeData μ ℱ X a δ R c C t₀)

include h

omit [IsProbabilityMeasure μ] in
theorem one_le_scale (n : ℕ) : 1 ≤ (1 + (n : ℝ)) ^ δ :=
  Real.one_le_rpow (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) h.delta_nonneg

/-- At a stopping time `u ≥ t₀` with `X_u > a` there is almost surely a later time `t ≥ u` with
`X_t ≤ a` or `X_t > R (1 + t) ^ δ`. -/
theorem ae_exists_leave {u : Ω → ℕ∞} (hu : IsStoppingTime ℱ u) (hut₀ : ∀ ω, (t₀ : ℕ∞) ≤ u ω) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, u ω = n → a < X n ω →
      ∃ t, n ≤ t ∧ (X t ω ≤ a ∨ R * (1 + (t : ℝ)) ^ δ < X t ω) := by
  have hR0 : 0 < R := by linarith [h.R_pos]
  have hum := measurable_self_of_isStoppingTime hu
  have hXu := measurable_valueAt hu h.adapted
  have hXm : ∀ t, Measurable (X t) := fun t ↦ (h.adapted t).mono (ℱ.le t) le_rfl
  -- the event that there is no such time
  set W : Set Ω := {ω | ∃ n : ℕ, u ω = n ∧
    ∀ t, n ≤ t → a < X t ω ∧ X t ω ≤ R * (1 + (t : ℝ)) ^ δ} with hW
  have hWm : MeasurableSet W := by
    have h1 : W = ⋃ n : ℕ, {ω | u ω = n} ∩ ⋂ t ∈ Set.Ici n,
        {ω | a < X t ω ∧ X t ω ≤ R * (1 + (t : ℝ)) ^ δ} := by
      ext ω
      simp only [hW, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_Ici]
    rw [h1]
    exact MeasurableSet.iUnion fun n ↦ (ℱ.le n _ (measurableSet_eq_natCast hu n)).inter
      (MeasurableSet.biInter (Set.to_countable _) fun t _ ↦
        (measurableSet_lt measurable_const (hXm t)).inter
          (measurableSet_le (hXm t) measurable_const))
  -- the conditional probability of `W` is at most `C (1 + N²) / n` with `N = R (1 + u + n) ^ δ`
  have hbound : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂μ, ∀ j : ℕ, u ω = j →
      (μ⁻[W.indicator (fun _ ↦ (1 : ℝ≥0∞)) | hu.measurableSpace]) ω ≤
        ENNReal.ofReal (C * (1 + (R * (1 + (j : ℝ) + n) ^ δ) ^ 2) / n) := by
    intro n hn
    set N : Ω → ℝ := fun ω ↦ R * (1 + ((u ω).toNat : ℝ) + n) ^ δ with hN
    have hNm : Measurable[hu.measurableSpace] N :=
      (measurable_of_countable fun k : ℕ∞ ↦ R * (1 + (k.toNat : ℝ) + n) ^ δ).comp hum
    have hNR : ∀ ω, R ≤ N ω := by
      intro ω
      have h1 : 1 ≤ (1 + ((u ω).toNat : ℝ) + n) ^ δ :=
        Real.one_le_rpow (by
          have : (0 : ℝ) ≤ (u ω).toNat := Nat.cast_nonneg _
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith) h.delta_nonneg
      exact le_mul_of_one_le_right hR0.le h1
    have hA : MeasurableSet[hu.measurableSpace] {ω | a < valueAt X u ω ∧ valueAt X u ω ≤ N ω} :=
      (measurableSet_lt measurable_const hXu).inter (measurableSet_le hXu hNm)
    obtain ⟨τ, hτ, G, hG, -, huτ, -, hτG⟩ := h.trial u hu N
      {ω | a < valueAt X u ω ∧ valueAt X u ω ≤ N ω} hut₀ hNm hA
      (Eventually.of_forall fun ω hω ↦ ⟨hω.1, hNR ω⟩)
    -- on `W` we have `X_u ≤ N` and `τ - u > n`
    have hWA : W ⊆ {ω | a < valueAt X u ω ∧ valueAt X u ω ≤ N ω} := by
      rintro ω ⟨j, hj, hωW⟩
      have h1 := hωW j le_rfl
      rw [Set.mem_ofPred_eq, valueAt_of_eq X hj]
      refine ⟨h1.1, h1.2.trans ?_⟩
      simp only [hN, hj, ENat.toNat_natCast]
      have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h3 : (1 + (j : ℝ)) ^ δ ≤ (1 + (j : ℝ) + n) ^ δ :=
        Real.rpow_le_rpow (by positivity) (by linarith) h.delta_nonneg
      gcongr
    have hWτ : ∀ᵐ ω ∂μ, (n : ℝ≥0∞) * W.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤
        ((τ ω - u ω : ℕ∞) : ℝ≥0∞) := by
      filter_upwards [hτG] with ω hω
      by_cases hωW : ω ∈ W
      · obtain ⟨hτfin, -, ⟨hG1, hG2⟩, -, -⟩ := hω (hWA hωW)
        obtain ⟨j, hj, hωW'⟩ := hωW
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hτfin.ne
        have hjk : j ≤ k := by
          have h1 := huτ ω
          rw [hj, ← hk] at h1
          exact_mod_cast h1
        rw [valueAt_of_eq X hk.symm] at hG1 hG2
        have h2 := hωW' k hjk
        have h3 : j + n < k := by
          by_contra! h4
          by_cases h5 : ω ∈ G
          · have h6 := hG1 h5
            simp only [hN, hj, ENat.toNat_natCast] at h6
            have h7 : (k : ℝ) ≤ j + n := by exact_mod_cast h4
            have h8 : (1 + (k : ℝ)) ^ δ ≤ (1 + (j : ℝ) + n) ^ δ :=
              Real.rpow_le_rpow (by positivity) (by linarith) h.delta_nonneg
            have h9 : R * (1 + (k : ℝ)) ^ δ ≤ R * (1 + (j : ℝ) + n) ^ δ := by gcongr
            linarith [h2.2]
          · linarith [hG2 h5, h2.1]
        rw [Set.indicator_of_mem (show ω ∈ W from ⟨j, hj, hωW'⟩), mul_one, ← hk, hj]
        have h4 : ((k : ℕ∞) - (j : ℕ∞)) = ((k - j : ℕ) : ℕ∞) := by push_cast; rfl
        have h5 : n ≤ k - j := by omega
        rw [h4]
        exact_mod_cast h5
      · rw [Set.indicator_of_notMem hωW, mul_zero]
        exact bot_le
    -- the conditional Markov inequality
    have h1 := condLExp_mono (mΩ := hu.measurableSpace) hWτ
    have h2 := condLExp_smul (P := μ) (mΩ := hu.measurableSpace)
      (W.indicator fun _ ↦ (1 : ℝ≥0∞)) ((measurable_const.indicator hWm).aemeasurable) (n : ℝ≥0∞)
    have h3 := condLExp_congr_on (μ := μ) hu.measurableSpace_le hA.compl
      (f := W.indicator fun _ ↦ (1 : ℝ≥0∞)) (g := 0)
      fun ω hω ↦ Set.indicator_of_notMem (fun h4 ↦ hω (hWA h4)) _
    have h4 : ∀ᵐ ω ∂μ, (μ⟦G | hu.measurableSpace⟧) ω ≤ 1 := by
      have h5 := condExp_mono (μ := μ) (m := hu.measurableSpace)
        ((integrable_const (1 : ℝ)).indicator (hτ.measurableSpace_le _ hG)) (integrable_const 1)
        (Eventually.of_forall fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
      rw [condExp_const hu.measurableSpace_le] at h5
      exact h5
    filter_upwards [h1, h2, h3, h4, hτG] with ω hω1 hω2 hω3 hω4 hω5 j hj
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    by_cases hωA : ω ∈ {ω | a < valueAt X u ω ∧ valueAt X u ω ≤ N ω}
    · have h5 := (hω5 hωA).2.2.2.2
      have h6 : N ω = R * (1 + (j : ℝ) + n) ^ δ := by simp only [hN, hj, ENat.toNat_natCast]
      have h7 : (n : ℝ≥0∞) * (μ⁻[W.indicator (fun _ ↦ (1 : ℝ≥0∞)) | hu.measurableSpace]) ω ≤
          ENNReal.ofReal (C * (1 + (R * (1 + (j : ℝ) + n) ^ δ) ^ 2)) := by
        have h8 : (n : ℝ≥0∞) * (μ⁻[W.indicator (fun _ ↦ (1 : ℝ≥0∞)) | hu.measurableSpace]) ω =
            (μ⁻[(n : ℝ≥0∞) • W.indicator (fun _ ↦ (1 : ℝ≥0∞)) | hu.measurableSpace]) ω := by
          rw [hω2]
          rfl
        rw [h8]
        refine (hω1.trans h5).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [← h6]
        have h9 : N ω ^ 2 * (μ⟦G | hu.measurableSpace⟧) ω ≤ N ω ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg _) hω4
        have := h.C_pos
        gcongr
      rw [ENNReal.ofReal_div_of_pos hn0, ENNReal.ofReal_natCast,
        ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hn0.ne')) (Or.inl
          (ENNReal.natCast_ne_top n)), mul_comm]
      exact h7
    · rw [hω3 hωA, condLExp_zero]
      exact bot_le
  -- let `n → ∞`
  have hzero : ∀ᵐ ω ∂μ, (μ⁻[W.indicator (fun _ ↦ (1 : ℝ≥0∞)) | hu.measurableSpace]) ω = 0 := by
    have htop : MeasurableSet[hu.measurableSpace] {ω | u ω = ⊤} :=
      hum (MeasurableSet.of_discrete (s := {⊤}))
    have h1 := condLExp_congr_on (μ := μ) hu.measurableSpace_le htop
      (f := W.indicator fun _ ↦ (1 : ℝ≥0∞)) (g := 0) fun ω hω ↦ by
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨n, hn, -⟩
        rw [Set.mem_ofPred_eq, hn] at hω
        exact ENat.natCast_ne_top n hω
    have h2 : ∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, u ω = j →
        (μ⁻[W.indicator (fun _ ↦ (1 : ℝ≥0∞)) | hu.measurableSpace]) ω ≤
          ENNReal.ofReal (C * (1 + (R * (1 + (j : ℝ) + n) ^ δ) ^ 2) / n) := by
      refine ae_all_iff.2 fun n ↦ ?_
      by_cases hn : 1 ≤ n
      · filter_upwards [hbound n hn] with ω hω _ using hω
      · exact Eventually.of_forall fun ω h' ↦ absurd h' hn
    filter_upwards [h1, h2] with ω hω1 hω2
    cases hj : u ω with
    | top => rw [hω1 hj, condLExp_zero]; rfl
    | coe j =>
      have h3 := ENNReal.tendsto_ofReal
        (tendsto_scale_div h.delta_nonneg h.delta_lt C R h.C_pos.le j)
      rw [ENNReal.ofReal_zero] at h3
      exact le_antisymm (ge_of_tendsto h3 (eventually_atTop.2 ⟨1, fun n hn ↦ hω2 n hn j hj⟩)) bot_le
  have hW0 : μ W = 0 := by
    rw [← lintegral_indicator_one hWm, ← lintegral_condLExp hu.measurableSpace_le μ (W.indicator 1)]
    exact (lintegral_congr_ae hzero).trans lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hW0] with ω hω n hn _
  by_contra! h1
  exact hω ⟨n, hn, fun t ht ↦ h1 t ht⟩

/-- **Step 1** of the proof of Theorem 1.2, (39): `X_t ≤ a` infinitely often, almost surely on
`{X_t ↛ ∞}`. -/
theorem ae_frequently_le :
    ∀ᵐ ω ∂μ, ¬Tendsto (fun t ↦ X t ω) atTop atTop → ∃ᶠ t in atTop, X t ω ≤ a := by
  have hXm : ∀ t, Measurable (X t) := fun t ↦ (h.adapted t).mono (ℱ.le t) le_rfl
  have hXs : ∀ t, Measurable[⨆ n, ℱ n] (X t) := fun t ↦
    (h.adapted t).mono (le_iSup (fun n ↦ (ℱ n : MeasurableSpace Ω)) t) le_rfl
  have hD : MeasurableSet[⨆ n, ℱ n] {ω | Tendsto (fun t ↦ X t ω) atTop atTop} :=
    measurableSet_tendsto atTop hXs
  -- it suffices to consider `{X_t > a for every t ≥ m}` for a deterministic `m ≥ t₀`
  suffices hm : ∀ m : ℕ, t₀ ≤ m → ∀ᵐ ω ∂μ, (∀ t, m ≤ t → a < X t ω) →
      ω ∈ {ω | Tendsto (fun t ↦ X t ω) atTop atTop} by
    have h1 : ∀ᵐ ω ∂μ, ∀ m : ℕ, t₀ ≤ m → (∀ t, m ≤ t → a < X t ω) →
        ω ∈ {ω | Tendsto (fun t ↦ X t ω) atTop atTop} := by
      refine ae_all_iff.2 fun m ↦ ?_
      by_cases h2 : t₀ ≤ m
      · filter_upwards [hm m h2] with ω hω _ using hω
      · exact Eventually.of_forall fun ω h' ↦ absurd h' h2
    filter_upwards [h1] with ω hω hωD
    rw [frequently_atTop]
    intro m
    by_contra! h2
    exact hωD (hω (max m t₀) (le_max_right _ _) fun t ht ↦ h2 t ((le_max_left _ _).trans ht))
  intro m hm
  -- the times `u_0 = m` and `u_{k+1} = inf {t ≥ u_k + 1 : X_t ≤ a or X_t > R (1 + t) ^ δ}`
  set P : ℕ → Set Ω := fun t ↦ {ω | X t ω ≤ a ∨ R * (1 + (t : ℝ)) ^ δ < X t ω} with hP
  set u : ℕ → Ω → ℕ∞ := fun k ↦ Nat.rec (fun _ ↦ (m : ℕ∞))
    (fun _ v ↦ firstAfter P fun ω ↦ v ω + (1 : ℕ)) k with hu
  have hu0 : u 0 = fun _ ↦ (m : ℕ∞) := rfl
  have hus : ∀ k, u (k + 1) = firstAfter P fun ω ↦ u k ω + (1 : ℕ) := fun k ↦ rfl
  have hust : ∀ k, IsStoppingTime ℱ (u k) := by
    intro k
    induction k with
    | zero => exact isStoppingTime_const ℱ m
    | succ k ih =>
      rw [hus]
      exact isStoppingTime_firstAfter fun t ↦
        ((isStoppingTime_add_natCast ih 1).measurableSet_le t).inter
          ((measurableSet_le (h.adapted t) measurable_const).union
            (measurableSet_lt measurable_const (h.adapted t)))
  have hum : ∀ k ω, ((m + k : ℕ) : ℕ∞) ≤ u k ω := by
    intro k ω
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [hus]
      refine le_trans ?_ le_firstAfter
      calc ((m + (k + 1) : ℕ) : ℕ∞) = ((m + k : ℕ) : ℕ∞) + (1 : ℕ) := by push_cast; ring
        _ ≤ _ := by gcongr
  have hut₀ : ∀ k ω, (t₀ : ℕ∞) ≤ u k ω := fun k ω ↦
    le_trans (by exact_mod_cast hm.trans (Nat.le_add_right m k)) (hum k ω)
  have h1 : ∀ᵐ ω ∂μ, ∀ k n : ℕ, u k ω + (1 : ℕ) = n → a < X n ω →
      ∃ t, n ≤ t ∧ (X t ω ≤ a ∨ R * (1 + (t : ℝ)) ^ δ < X t ω) :=
    ae_all_iff.2 fun k ↦ h.ae_exists_leave (isStoppingTime_add_natCast (hust k) 1)
      fun ω ↦ (hut₀ k ω).trans le_self_add
  have h2 : ∀ᵐ ω ∂μ, ∀ k : ℕ, (∃ n : ℕ, u k ω = n ∧ R * (1 + (n : ℝ)) ^ δ ≤ X n ω) →
      1 / 2 ≤ (μ⟦{ω | Tendsto (fun t ↦ X t ω) atTop atTop} | (hust k).measurableSpace⟧) ω :=
    ae_all_iff.2 fun k ↦ h.escape (u k) (hust k) (hut₀ k)
  filter_upwards [h1, h2, ae_mem_of_unbounded_condExp (μ := μ) hD hust
    (show (0 : ℝ) < 1 / 2 by norm_num)] with ω hω1 hω2 hω3 hωa
  -- all the times `u_k` are finite
  have hfin : ∀ k, u k ω < ⊤ := by
    intro k
    induction k with
    | zero => exact ENat.natCast_lt_top m
    | succ k ih =>
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ih.ne
      have h3 : u k ω + (1 : ℕ) = ((n + 1 : ℕ) : ℕ∞) := by
        rw [← hn]
        push_cast
        rfl
      have h4 : m ≤ n + 1 := by
        have h5 := hum k ω
        rw [← hn] at h5
        have h6 : m + k ≤ n := by exact_mod_cast h5
        omega
      obtain ⟨t, ht, ht'⟩ := hω1 k (n + 1) h3 (hωa _ h4)
      rw [hus]
      refine firstAfter_lt_top_iff.2 ⟨t, ?_, ht'⟩
      rw [h3]
      exact_mod_cast ht
  -- at the times `u_k`, `k ≥ 1`, Lemma 3.2 applies
  refine hω3 fun M ↦ ?_
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hfin (M + 1)).ne
  have h3 : m + (M + 1) ≤ n := by
    have h5 := hum (M + 1) ω
    rw [← hn] at h5
    exact_mod_cast h5
  refine ⟨M + 1, n, by omega, hn.symm, hω2 (M + 1) ⟨n, hn.symm, ?_⟩⟩
  have h4 := hn.symm
  rw [hus] at h4
  obtain ⟨-, h5, -⟩ := of_firstAfter_eq h4
  exact (h5.resolve_left (not_le.2 (hωa n (by omega)))).le

end EscapeData

end SpatioTemporalDrift
