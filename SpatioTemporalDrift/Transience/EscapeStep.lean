module

public import SpatioTemporalDrift.StoppingTimes
public import SpatioTemporalDrift.Transience.MaximalInequality

/-! # Lemma 3.2: the failure probability of one stage

We consider a process `x` observed from time `0` and adapted to `𝒢`. In Lemma 3.2 the time origin is
`S_k`: `x_ℓ = X_{S_k+ℓ}` and `𝒢_ℓ = ℱ_{S_k+ℓ}`. Let `v = x_0`, let `H` be a `𝒢_0`-measurable
horizon, and let `σ` be the first index `ℓ` with `x_ℓ ≤ v / 2`, or `x_ℓ ≥ 2 v`, or `ℓ ≥ H`.

`HasMomentBounds.condExp_failure_le` is the estimate (36): if before `σ` the conditional drift is at
least `d_ℓ ≥ 0` with `∑_{ℓ < H} d_ℓ ≥ 4 v`, then `ℙ(x_σ < 2 v | 𝒢_0) ≤ 4 K₀ H / v²`. As in the
manuscript, the event `{x_σ < 2 v}` is contained in `{max_{n ≤ H} |M_n| ≥ v / 2}` for the martingale
`M_n = ∑_{ℓ < n} 𝟙{ℓ < σ} (Δ_{ℓ+1} - 𝔼(Δ_{ℓ+1} | 𝒢_ℓ))`, to which Doob's inequality is applied. -/

public section

open Filter MeasureTheory
open scoped ProbabilityTheory Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  {x : ℕ → Ω → ℝ} {a B K₀ : ℝ} {L : ℝ → ℝ} {E : Set Ω} {H : Ω → ℕ} {d : ℕ → Ω → ℝ}

/-- The first index `ℓ` with `x_ℓ ≤ x_0 / 2`, or `x_ℓ ≥ 2 x_0`, or `ℓ ≥ H`. -/
@[expose] noncomputable def escapeIndex (x : ℕ → Ω → ℝ) (H : Ω → ℕ) : Ω → ℕ∞ :=
  firstAfter (fun ℓ ↦ {ω | x ℓ ω ≤ x 0 ω / 2 ∨ 2 * x 0 ω ≤ x ℓ ω ∨ H ω ≤ ℓ}) fun _ ↦ 0

theorem isStoppingTime_escapeIndex (hx : Adapted 𝒢 x) (hH : Measurable[𝒢 0] H) :
    IsStoppingTime 𝒢 (escapeIndex x H) :=
  isStoppingTime_firstAfter fun t ↦ by
    have h1 : {ω : Ω | (0 : ℕ∞) ≤ t} = Set.univ := by simp
    have h0 : Measurable[𝒢 t] (x 0) := (hx 0).mono (𝒢.mono (Nat.zero_le t)) le_rfl
    rw [h1, Set.univ_inter]
    exact (measurableSet_le (hx t) (h0.div_const 2)).union
      ((measurableSet_le (h0.const_mul 2) (hx t)).union
        ((hH.mono (𝒢.mono (Nat.zero_le t)) le_rfl) (MeasurableSet.of_discrete (s := Set.Iic t))))

theorem mem_of_lt_escapeIndex {ℓ : ℕ} {ω : Ω} (h : (ℓ : ℕ∞) < escapeIndex x H ω) :
    x 0 ω / 2 < x ℓ ω ∧ x ℓ ω < 2 * x 0 ω ∧ ℓ < H ω := by
  have h1 := lt_firstAfter_iff.1 h ℓ le_rfl bot_le
  simpa only [Set.mem_ofPred_eq, not_or, not_le] using h1

theorem escapeIndex_le (x : ℕ → Ω → ℝ) (H : Ω → ℕ) (ω : Ω) : escapeIndex x H ω ≤ H ω :=
  firstAfter_le_iff.2 ⟨H ω, le_rfl, bot_le, Or.inr (Or.inr le_rfl)⟩

/-- On `{n ≤ σ} ∩ E` the martingale is `x_n - x_0` minus the accumulated conditional drift. -/
theorem compSum_eq {n : ℕ} {ω : Ω} (hω : ω ∈ E) (hn : (n : ℕ∞) ≤ escapeIndex x H ω) :
    compSum μ 𝒢 (fun ℓ ↦ E ∩ {ω | (ℓ : ℕ∞) < escapeIndex x H ω}) (increment x) n ω =
      x n ω - x 0 ω - ∑ ℓ ∈ Finset.range n, (μ[increment x ℓ | 𝒢 ℓ]) ω := by
  unfold compSum
  have h1 : ∑ ℓ ∈ Finset.range n, increment x ℓ ω = x n ω - x 0 ω :=
    Finset.sum_range_sub (fun ℓ ↦ x ℓ ω) n
  rw [← h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have h2 : (ℓ : ℕ∞) < escapeIndex x H ω :=
    lt_of_lt_of_le (by exact_mod_cast Finset.mem_range.1 hℓ) hn
  exact Set.indicator_of_mem (show ω ∈ E ∩ {ω | (ℓ : ℕ∞) < escapeIndex x H ω} from ⟨hω, h2⟩) _

/-- If the stage fails, `x_σ < 2 x_0`, then `|M_n| ≥ x_0 / 2` for some `n ≤ H`. -/
theorem exists_le_abs_compSum {ω : Ω} (hω : ω ∈ E) (hx0 : 0 < x 0 ω)
    (hd0 : ∀ ℓ, 0 ≤ d ℓ ω)
    (hdrift : ∀ ℓ : ℕ, (ℓ : ℕ∞) < escapeIndex x H ω → d ℓ ω ≤ (μ[increment x ℓ | 𝒢 ℓ]) ω)
    (hsum : 4 * x 0 ω ≤ ∑ ℓ ∈ Finset.range (H ω), d ℓ ω)
    (hfail : valueAt x (escapeIndex x H) ω < 2 * x 0 ω) :
    ∃ n ≤ H ω, x 0 ω / 2 ≤
      |compSum μ 𝒢 (fun ℓ ↦ E ∩ {ω | (ℓ : ℕ∞) < escapeIndex x H ω}) (increment x) n ω| := by
  have h1 := escapeIndex_le x H ω
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1)
  have hjH : j ≤ H ω := by
    rw [← hj] at h1
    exact_mod_cast h1
  rw [valueAt_of_eq x hj.symm] at hfail
  have h2 := compSum_eq (μ := μ) (𝒢 := 𝒢) hω hj.le
  -- the accumulated drift is at least `∑_{ℓ < j} d_ℓ`
  have h3 : ∑ ℓ ∈ Finset.range j, d ℓ ω ≤
      ∑ ℓ ∈ Finset.range j, (μ[increment x ℓ | 𝒢 ℓ]) ω :=
    Finset.sum_le_sum fun ℓ hℓ ↦ hdrift ℓ (by
      rw [← hj]
      exact_mod_cast Finset.mem_range.1 hℓ)
  have h4 : 0 ≤ ∑ ℓ ∈ Finset.range j, d ℓ ω := Finset.sum_nonneg fun ℓ _ ↦ hd0 ℓ
  refine ⟨j, hjH, ?_⟩
  rw [h2]
  obtain ⟨-, h5, -⟩ := of_firstAfter_eq hj.symm
  rcases h5 with h5 | h5 | h5
  · -- `x_σ ≤ x_0 / 2`: then `M_σ ≤ -x_0 / 2`
    rw [abs_of_nonpos (by linarith)]
    linarith
  · exact absurd hfail (not_lt.2 h5)
  · -- `σ = H` and `x_H < 2 x_0`: then `M_H ≤ -3 x_0`
    have h6 : j = H ω := le_antisymm hjH h5
    rw [← h6] at hsum
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- The estimate (36) for a process observed from time `0`. -/
theorem HasMomentBounds.condExp_failure_le [IsProbabilityMeasure μ]
    (hb : HasMomentBounds μ 𝒢 x a B K₀ L) (hE : MeasurableSet[𝒢 0] E) (hE1 : ∀ ω ∈ E, 1 ≤ x 0 ω)
    (hH : Measurable[𝒢 0] H) (hd0 : ∀ ω ∈ E, ∀ ℓ, 0 ≤ d ℓ ω)
    (hdrift : ∀ ℓ : ℕ, ∀ᵐ ω ∂μ, ω ∈ E → (ℓ : ℕ∞) < escapeIndex x H ω →
      d ℓ ω ≤ (μ[increment x ℓ | 𝒢 ℓ]) ω)
    (hsum : ∀ ω ∈ E, 4 * x 0 ω ≤ ∑ ℓ ∈ Finset.range (H ω), d ℓ ω) :
    ∀ᵐ ω ∂μ, ω ∈ E → (μ⟦{ω | valueAt x (escapeIndex x H) ω < 2 * x 0 ω} | 𝒢 0⟧) ω ≤
      4 * K₀ * H ω / x 0 ω ^ 2 := by
  have hst := isStoppingTime_escapeIndex hb.adapted hH
  have hM : CompensatedSum μ 𝒢 (fun ℓ ↦ E ∩ {ω | (ℓ : ℕ∞) < escapeIndex x H ω})
      (increment x) K₀ :=
    ⟨fun ℓ ↦ (𝒢.mono (Nat.zero_le ℓ) _ hE).inter (hst.measurableSet_gt ℓ),
      fun ℓ ↦ (hb.adapted (ℓ + 1)).sub ((hb.adapted ℓ).mono (𝒢.mono (Nat.le_succ ℓ)) le_rfl),
      hb.memLp_increment, hb.condExp_sq_le⟩
  obtain ⟨hF, hdoob⟩ := hM.condExp_max_le hE (hb.adapted 0) hE1 hH
  have hG : MeasurableSet {ω | valueAt x (escapeIndex x H) ω < 2 * x 0 ω} :=
    measurableSet_lt ((measurable_valueAt hst hb.adapted).mono hst.measurableSpace_le le_rfl)
      ((hb.measurable 0).const_mul 2)
  have h1 := condExp_mono_on (μ := μ) (𝒢.le 0) hE ((integrable_const (1 : ℝ)).indicator hG)
    ((integrable_const (1 : ℝ)).indicator hF) (by
      filter_upwards [ae_all_iff.2 hdrift] with ω hω hωE
      by_cases h2 : ω ∈ {ω | valueAt x (escapeIndex x H) ω < 2 * x 0 ω}
      · have h3 := exists_le_abs_compSum (μ := μ) (𝒢 := 𝒢) hωE
          (lt_of_lt_of_le one_pos (hE1 ω hωE)) (hd0 ω hωE) (fun ℓ hℓ ↦ hω ℓ hωE hℓ) (hsum ω hωE) h2
        rw [Set.indicator_of_mem h2, Set.indicator_of_mem (show ω ∈ {ω | ∃ n ≤ H ω, x 0 ω / 2 ≤
          |compSum μ 𝒢 (fun ℓ ↦ E ∩ {ω | (ℓ : ℕ∞) < escapeIndex x H ω}) (increment x) n ω|}
          from h3)]
      · rw [Set.indicator_of_notMem h2]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  filter_upwards [h1, hdoob] with ω hω1 hω2 hωE
  exact (hω1 hωE).trans (hω2 hωE)

end SpatioTemporalDrift
