module

public import SpatioTemporalDrift.Transience.Divergence

/-! # Theorem 1.2: transience

We carry out Step 4 of the proof of Theorem 1.2 and conclude. With `ε = 1 / 2` let

  `Ĝ_j = G_j ∩ {T_j < ∞, τ_j - T_j ≤ ⌊ε (1 + T_j)⌋}`

be the event that the `j`-th trial succeeds in time.

* `condLExp_markov`: the conditional Markov inequality;
* `TrialSequence.ae_prob_timely`: `ℙ(Ĝ_j | ℱ_{T_j}) ≥ ℙ(G_j | ℱ_{T_j}) / 2` on `{T_j < ∞}`, if `T₀`
  is large. With (44) this gives (47);
* `transience` is **Theorem 1.2**. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a δ R c C : ℝ} {t₀ T₀ : ℕ}

/-- The conditional Markov inequality given `ℱ_T`, with a bound `b_n` on `{T = n}`: if `d ≥ b_n` on
`A ∩ {T = n}`, then `b_n ℙ(A | ℱ_T) ≤ 𝔼(d | ℱ_T)` on `{T = n}`. -/
theorem condLExp_markov [IsProbabilityMeasure μ] {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    {d : Ω → ℕ∞} {A : Set Ω} (hA : MeasurableSet A) {b : ℕ → ℕ}
    (h : ∀ ω ∈ A, ∀ n : ℕ, T ω = n → (b n : ℕ∞) ≤ d ω) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, T ω = n → b n * ENNReal.ofReal ((μ⟦A | hT.measurableSpace⟧) ω) ≤
      (μ⁻[fun ω ↦ (d ω : ℝ≥0∞) | hT.measurableSpace]) ω := by
  refine ae_all_iff.2 fun n ↦ ?_
  have hS : MeasurableSet[hT.measurableSpace] {ω | T ω = (n : ℕ∞)} := hT.measurableSet_eq' n
  have hASm : MeasurableSet (A ∩ {ω | T ω = (n : ℕ∞)}) :=
    hA.inter (hT.measurableSpace_le _ hS)
  have h1 := condLExp_mono (P := μ) (mΩ := hT.measurableSpace)
    (X := (b n : ℝ≥0∞) • (A ∩ {ω | T ω = (n : ℕ∞)}).indicator fun _ ↦ (1 : ℝ≥0∞))
    (Y := fun ω ↦ (d ω : ℝ≥0∞)) (Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ A ∩ {ω | T ω = (n : ℕ∞)}
      · have h2 : ((b n : ℕ∞) : ℝ≥0∞) ≤ (d ω : ℝ≥0∞) :=
          ENat.toENNReal_le.2 (h ω hω.1 n hω.2)
        simpa [hω] using h2
      · simp [hω])
  have h2 := condLExp_smul (P := μ) (mΩ := hT.measurableSpace)
    ((A ∩ {ω | T ω = (n : ℕ∞)}).indicator fun _ ↦ (1 : ℝ≥0∞))
    (measurable_const.indicator hASm).aemeasurable (b n : ℝ≥0∞)
  have h3 := condLExp_congr_on (μ := μ) hT.measurableSpace_le hS
    (f := (A ∩ {ω | T ω = (n : ℕ∞)}).indicator fun _ ↦ (1 : ℝ≥0∞))
    (g := fun ω ↦ ENNReal.ofReal (A.indicator (fun _ ↦ (1 : ℝ)) ω)) fun ω hω ↦ by
      by_cases hωA : ω ∈ A
      · rw [Set.indicator_of_mem (show ω ∈ A ∩ {ω | T ω = (n : ℕ∞)} from ⟨hωA, hω⟩),
          Set.indicator_of_mem hωA, ENNReal.ofReal_one]
      · rw [Set.indicator_of_notMem (fun h4 ↦ hωA h4.1), Set.indicator_of_notMem hωA,
          ENNReal.ofReal_zero]
  have h4 := condLExp_ofReal (μ := μ) hT.measurableSpace
    ((integrable_const (1 : ℝ)).indicator hA)
    (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  filter_upwards [h1, h2, h3, h4] with ω hω1 hω2 hω3 hω4 hω
  rw [← hω4, ← hω3 hω]
  exact hω2.symm.le.trans hω1

/-- The constant `T₀` of Step 4: for `n ≥ T₀` the length `⌊(1 + n) / 2⌋` is large compared with
`K (1 + n) ^ (2 δ)`. -/
theorem exists_forall_mul_rpow_le_half (hδ : δ < 1 / 2) (K : ℝ) (m : ℕ) :
    ∃ T₀ : ℕ, m ≤ T₀ ∧ ∀ n : ℕ, T₀ ≤ n → K * (1 + (n : ℝ)) ^ (2 * δ) ≤ (((1 + n) / 2 : ℕ) : ℝ) ∧
      1 ≤ (1 + n) / 2 := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)) ^ (1 - 2 * δ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp
      (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h1.eventually_ge_atTop (4 * K))
  refine ⟨max m (max n₀ 3), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : n₀ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : 3 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  refine ⟨?_, by omega⟩
  have hu : (0 : ℝ) < 1 + n := by positivity
  have h2 : (1 + (n : ℝ)) ^ (1 - 2 * δ) * (1 + (n : ℝ)) ^ (2 * δ) = 1 + n := by
    rw [← Real.rpow_add hu, sub_add_cancel, Real.rpow_one]
  have h3 : 0 ≤ (1 + (n : ℝ)) ^ (2 * δ) := by positivity
  have h4 : 4 * (K * (1 + (n : ℝ)) ^ (2 * δ)) ≤ 1 + n := by
    calc 4 * (K * (1 + (n : ℝ)) ^ (2 * δ)) = 4 * K * (1 + (n : ℝ)) ^ (2 * δ) := by ring
      _ ≤ (1 + (n : ℝ)) ^ (1 - 2 * δ) * (1 + (n : ℝ)) ^ (2 * δ) := by
          have := hn₀ n hn1
          gcongr
      _ = 1 + n := h2
  -- `⌊(1 + n) / 2⌋ ≥ (1 + n) / 4` for `n ≥ 3`
  have h5 : 1 + n ≤ 4 * ((1 + n) / 2) := by omega
  have h6 : (1 : ℝ) + n ≤ 4 * (((1 + n) / 2 : ℕ) : ℝ) := by exact_mod_cast h5
  linarith

namespace TrialSequence

variable (Q : TrialSequence μ ℱ X a δ R c C T₀)

/-- The event `Ĝ_j` that the `j`-th trial succeeds within the time `⌊(1 + T_j) / 2⌋`. -/
@[expose] def timely (j : ℕ) : Set Ω :=
  Q.G j ∩ {ω | Q.τ j ω - Q.T j ω ≤ (((1 + (Q.T j ω).toNat) / 2 : ℕ) : ℕ∞)}

/-- `Ĝ_j ∈ ℱ_{τ_j}`. -/
theorem measurableSet_timely (j : ℕ) :
    MeasurableSet[(Q.isStoppingTime_τ j).measurableSpace] (Q.timely j) := by
  have hT : Measurable[(Q.isStoppingTime_τ j).measurableSpace] (Q.T j) :=
    (measurable_self_of_isStoppingTime (Q.isStoppingTime_T j)).mono
      ((Q.isStoppingTime_T j).measurableSpace_mono (Q.isStoppingTime_τ j) (Q.T_le_τ j)) le_rfl
  have hτ := measurable_self_of_isStoppingTime (Q.isStoppingTime_τ j)
  refine (Q.measurableSet_G j).inter ?_
  exact (hτ.prodMk hT) (MeasurableSet.of_discrete
    (s := {p : ℕ∞ × ℕ∞ | p.1 - p.2 ≤ (((1 + p.2.toNat) / 2 : ℕ) : ℕ∞)}))

/-- `ℙ(Ĝ_j | ℱ_{T_j}) ≥ ℙ(G_j | ℱ_{T_j}) / 2` on `{T_j < ∞}`, by the conditional Markov inequality,
(42) and (41), if `T₀` is sufficiently large. -/
theorem ae_prob_timely [IsProbabilityMeasure μ] (hc : 0 < c) (hC : 0 < C) (hδ0 : 0 ≤ δ)
    (hT₀ : ∀ n : ℕ, T₀ ≤ n → 2 * (C * (1 / c + 1)) * (1 + (n : ℝ)) ^ (2 * δ) ≤
      (((1 + n) / 2 : ℕ) : ℝ) ∧ 1 ≤ (1 + n) / 2) (j : ℕ) :
    ∀ᵐ ω ∂μ, Q.T j ω < ⊤ → Q.prob j ω / 2 ≤
      (μ⟦Q.timely j | (Q.isStoppingTime_T j).measurableSpace⟧) ω := by
  have hT := Q.isStoppingTime_T j
  have hGm := (Q.isStoppingTime_τ j).measurableSpace_le _ (Q.measurableSet_G j)
  have hGm' := (Q.isStoppingTime_τ j).measurableSpace_le _ (Q.measurableSet_timely j)
  -- on `G_j ∖ Ĝ_j` the duration exceeds `⌊(1 + T_j) / 2⌋`
  have h1 := condLExp_markov (μ := μ) hT (hGm.diff hGm') (b := fun n ↦ (1 + n) / 2)
    (d := fun ω ↦ Q.τ j ω - Q.T j ω) fun ω hω n hn ↦ by
      have h2 : ¬Q.τ j ω - Q.T j ω ≤ (((1 + (Q.T j ω).toNat) / 2 : ℕ) : ℕ∞) :=
        fun h3 ↦ hω.2 ⟨hω.1, h3⟩
      rw [show (Q.T j ω).toNat = n by rw [hn, ENat.toNat_natCast]] at h2
      exact (not_le.1 h2).le
  have h2 := condExp_add (μ := μ) ((integrable_const (1 : ℝ)).indicator hGm')
    ((integrable_const (1 : ℝ)).indicator (hGm.diff hGm')) hT.measurableSpace
  have h3 : (Q.timely j).indicator (fun _ ↦ (1 : ℝ)) +
      (Q.G j \ Q.timely j).indicator (fun _ ↦ (1 : ℝ)) = (Q.G j).indicator fun _ ↦ (1 : ℝ) := by
    ext ω
    by_cases h4 : ω ∈ Q.timely j
    · have h5 : ω ∈ Q.G j := h4.1
      simp [h4, h5]
    · by_cases h5 : ω ∈ Q.G j <;> simp [h4, h5]
  rw [h3] at h2
  filter_upwards [h1, h2, Q.duration_le j, Q.le_prob j, Q.ae_prob_mem_Icc]
    with ω hω1 hω2 hω3 hω4 hω5 hωT
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hωT.ne
  have hTn : (Q.T j ω).toNat = n := by rw [← hn, ENat.toNat_natCast]
  have hnT₀ : T₀ ≤ n := by
    have h4 := Q.natCast_le_T j ω
    rw [← hn] at h4
    exact_mod_cast h4
  obtain ⟨h6, h7⟩ := hT₀ n hnT₀
  have hb0 : (0 : ℝ) < (((1 + n) / 2 : ℕ) : ℝ) := by exact_mod_cast h7
  have hP := (hω5 j).1
  have h8 : c * (1 + (n : ℝ)) ^ (-δ) ≤ Q.prob j ω := by
    have h9 := hω4 hωT
    rwa [hTn] at h9
  have hu : (1 : ℝ) ≤ 1 + n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hu0 : (0 : ℝ) < 1 + n := by linarith
  -- `1 ≤ (1 + T_j) ^ (2 δ) ℙ(G_j | ℱ_{T_j}) / c`
  have h9 : 1 ≤ 1 / c * ((1 + (n : ℝ)) ^ (2 * δ) * Q.prob j ω) := by
    have h10 : (1 + (n : ℝ)) ^ (2 * δ) * (1 + (n : ℝ)) ^ (-δ) = (1 + (n : ℝ)) ^ δ := by
      rw [← Real.rpow_add hu0]
      congr 1
      ring
    have h11 : 1 ≤ (1 + (n : ℝ)) ^ δ := Real.one_le_rpow hu hδ0
    calc (1 : ℝ) ≤ (1 + (n : ℝ)) ^ δ := h11
      _ = 1 / c * ((1 + (n : ℝ)) ^ (2 * δ) * (c * (1 + (n : ℝ)) ^ (-δ))) := by
          rw [← h10]
          field_simp
      _ ≤ _ := by gcongr
  -- the failure to be timely has conditional probability at most `ℙ(G_j | ℱ_{T_j}) / 2`
  have h10 : (((1 + n) / 2 : ℕ) : ℝ) *
      (μ⟦Q.G j \ Q.timely j | hT.measurableSpace⟧) ω ≤
        C * (1 + (1 + (n : ℝ)) ^ (2 * δ) * Q.prob j ω) := by
    have h11 := (hω1 n hn.symm).trans (hω3 hωT)
    rw [hTn] at h11
    have h12 : 0 ≤ C * (1 + (1 + (n : ℝ)) ^ (2 * δ) * Q.prob j ω) := by positivity
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hb0.le] at h11
    exact (ENNReal.ofReal_le_ofReal_iff h12).1 h11
  have h11 : C * (1 + (1 + (n : ℝ)) ^ (2 * δ) * Q.prob j ω) ≤
      (((1 + n) / 2 : ℕ) : ℝ) * (Q.prob j ω / 2) := by
    calc C * (1 + (1 + (n : ℝ)) ^ (2 * δ) * Q.prob j ω)
        ≤ C * (1 / c * ((1 + (n : ℝ)) ^ (2 * δ) * Q.prob j ω) +
            (1 + (n : ℝ)) ^ (2 * δ) * Q.prob j ω) := by gcongr
      _ = 2 * (C * (1 / c + 1)) * (1 + (n : ℝ)) ^ (2 * δ) * (Q.prob j ω / 2) := by ring
      _ ≤ _ := by gcongr
  have h12 : (μ⟦Q.G j \ Q.timely j | hT.measurableSpace⟧) ω ≤ Q.prob j ω / 2 :=
    le_of_mul_le_mul_left (h10.trans h11) hb0
  have h13 : Q.prob j ω = (μ⟦Q.timely j | hT.measurableSpace⟧) ω +
      (μ⟦Q.G j \ Q.timely j | hT.measurableSpace⟧) ω := hω2
  linarith

include Q in
/-- **Step 4** of the proof of Theorem 1.2: `X_t → ∞` almost surely. -/
theorem ae_tendsto [IsProbabilityMeasure μ] {c' C' : ℝ} (h : EscapeData μ ℱ X a δ R c' C' t₀)
    (hT₀t₀ : t₀ ≤ T₀) (hc : 0 < c) (hC : 0 < C)
    (hT₀ : ∀ n : ℕ, T₀ ≤ n → 2 * (C * (1 / c + 1)) * (1 + (n : ℝ)) ^ (2 * δ) ≤
      (((1 + n) / 2 : ℕ) : ℝ) ∧ 1 ≤ (1 + n) / 2) {C₃ : ℝ≥0}
    (h3 : SojournBound μ h.adapted a C₃) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ X t ω) atTop atTop := by
  have h1T₀ : 1 ≤ T₀ := h.one_le_t₀.trans hT₀t₀
  have hR0 : 0 < R := by linarith [h.R_pos]
  have hD : MeasurableSet[⨆ n, ℱ n] {ω | Tendsto (fun t ↦ X t ω) atTop atTop} :=
    measurableSet_tendsto atTop fun t ↦
      (h.adapted t).mono (le_iSup (fun n ↦ (ℱ n : MeasurableSpace Ω)) t) le_rfl
  have hescape : ∀ᵐ ω ∂μ, ∀ j,
      (∃ n : ℕ, Q.τ j ω = n ∧ R * (1 + (n : ℝ)) ^ δ ≤ X n ω) →
        1 / 2 ≤ (μ⟦{ω | Tendsto (fun t ↦ X t ω) atTop atTop} |
          (Q.isStoppingTime_τ j).measurableSpace⟧) ω :=
    ae_all_iff.2 fun j ↦ h.escape (Q.τ j) (Q.isStoppingTime_τ j) fun ω ↦
      ((by exact_mod_cast hT₀t₀ : (t₀ : ℕ∞) ≤ T₀).trans (Q.natCast_le_T j ω)).trans (Q.T_le_τ j ω)
  filter_upwards [Q.ae_lt_top h h1T₀ h3, Q.ae_tendsto_sum h h1T₀ hc hC h3,
    ae_all_iff.2 (Q.ae_prob_timely hc hC h.delta_nonneg hT₀),
    Q.ae_frequently_iff fun j ↦ Q.measurableSpace_τ_le j _ (Q.measurableSet_timely j),
    ae_all_iff.2 Q.lt_of_mem_G, hescape,
    ae_mem_of_unbounded_condExp (μ := μ) hD Q.isStoppingTime_τ (show (0 : ℝ) < 1 / 2 by norm_num)]
    with ω hω1 hω2 hω3 hω4 hω5 hω6 hω7
  by_contra hωD
  have hfin := hω1 hωD
  -- (47), and the timely successes occur infinitely often
  have h4 : Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
      (μ⟦Q.timely j | (Q.isStoppingTime_T j).measurableSpace⟧) ω) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) ((hω2 hωD).atTop_div_const two_pos)
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j _ ↦ hω3 j (hfin j).1
  have h5 := hω4.2 h4
  rw [frequently_atTop] at h5
  -- Lemma 3.2 applies at these times
  refine hωD (hω7 fun M ↦ ?_)
  obtain ⟨j, hj, hjG, hjτ⟩ := h5 M
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hfin j).1.ne
  obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.1 (hfin j).2.1.ne
  have hTn : (Q.T j ω).toNat = n := by rw [← hn, ENat.toNat_natCast]
  have hnq : n ≤ q := by
    have h6 := Q.T_le_τ j ω
    rw [← hn, ← hq] at h6
    exact_mod_cast h6
  have hqn : q ≤ n + (1 + n) / 2 := by
    rw [Set.mem_ofPred_eq, hTn, ← hn, ← hq] at hjτ
    have h6 : q - n ≤ (1 + n) / 2 := by exact_mod_cast hjτ
    omega
  have hMn : M ≤ q := by
    have h6 := Q.add_le_T j ω
    rw [← hn] at h6
    have h7 : T₀ + j ≤ n := by exact_mod_cast h6
    omega
  refine ⟨j, q, hMn, hq.symm, hω6 j ⟨q, hq.symm, ?_⟩⟩
  -- `R (1 + τ_j) ^ δ ≤ R (3 / 2) ^ δ (1 + T_j) ^ δ ≤ 2 R (1 + T_j) ^ δ < X_{τ_j}`
  have h6 := hω5 j hjG
  rw [hTn, valueAt_of_eq X hq.symm] at h6
  refine le_trans ?_ h6.le
  have h7 : (1 : ℝ) + q ≤ 3 / 2 * (1 + n) := by
    have h8 : 2 * (1 + q) ≤ 3 * (1 + n) := by omega
    have h9 : (2 : ℝ) * (1 + q) ≤ 3 * (1 + n) := by exact_mod_cast h8
    linarith
  have h8 : (3 / 2 : ℝ) ^ δ ≤ 2 := by
    calc (3 / 2 : ℝ) ^ δ ≤ (3 / 2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [h.delta_lt])
      _ ≤ 2 := by rw [Real.rpow_one]; norm_num
  calc R * (1 + (q : ℝ)) ^ δ ≤ R * (3 / 2 * (1 + (n : ℝ))) ^ δ := by
        have := Real.rpow_le_rpow (by positivity) h7 h.delta_nonneg
        gcongr
    _ = R * ((3 / 2 : ℝ) ^ δ * (1 + (n : ℝ)) ^ δ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ ≤ R * (2 * (1 + (n : ℝ)) ^ δ) := by gcongr
    _ = 2 * R * (1 + (n : ℝ)) ^ δ := by ring

end TrialSequence

/-- **Theorem 1.2.** Let `α ∈ (-1, 1)`, `0 ≤ β < (α + 1) / 2` and `ρ > 0`. If the process satisfies
(H1), (H2) and (H3), and if for every `t ≥ t₀` its conditional drift is at least `ρ X_t ^ α / t ^ β`
almost surely on `{X_t ≥ a}`, then `ℙ(X_t → ∞) = 1`.

As in the paper the initial state is deterministic; the proof does not use this hypothesis. -/
theorem transience [IsProbabilityMeasure μ] (hX : Adapted ℱ X) (hnonneg : ∀ t ω, 0 ≤ X t ω)
    {x₀ : ℝ} (_hx₀ : ∀ ω, X 0 ω = x₀) (ha : 0 < a) {α β ρ : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ico 0 ((α + 1) / 2)) (hρ : 0 < ρ) (h1 : HypothesisH1 μ ℱ X)
    (h2 : HypothesisH2 μ ℱ X a) (h3 : HypothesisH3 μ hX a) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (hdrift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω →
      ρ * (X t ω ^ α / (t : ℝ) ^ β) ≤ (μ[increment X t | ℱ t]) ω) :
    IsTransient μ X := by
  -- the constants of Lemmas 3.1 and 3.2, and of (38)
  obtain ⟨R, c, C, h⟩ := exists_escapeData hX hnonneg ha h1 h2 hα hβ hρ ht₀ hdrift
  obtain ⟨C₃, hC₃⟩ := h3
  have hR0 : 0 < R := by linarith [h.R_pos]
  have hc := h.c_pos
  have hC := h.C_pos
  -- the trials of Step 2, with a large `T₀`
  obtain ⟨T₀, ht₀T₀, hT₀⟩ := exists_forall_mul_rpow_le_half h.delta_lt
    (2 * (C * (4 * R ^ 2) * (1 / (c / (2 * R)) + 1))) t₀
  obtain ⟨Q⟩ := h.exists_trialSequence ht₀T₀
  exact measure_setOf_eq_one_of_ae
    (Q.ae_tendsto h ht₀T₀ (by positivity) (by positivity) hT₀ hC₃)

end SpatioTemporalDrift
