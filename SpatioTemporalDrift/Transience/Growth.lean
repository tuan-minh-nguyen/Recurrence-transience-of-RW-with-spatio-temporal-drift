module

public import SpatioTemporalDrift.ConditionalStep
public import SpatioTemporalDrift.Moments
import SpatioTemporalDrift.Transience.Occupation

/-! # The process reaches every subdiffusive level

Under (H1), (H2) and (H3), if the conditional drift is nonnegative on `{X_t ≥ a}` for `t ≥ t₀`, then
for every function `H` with `H(T)² = o(T)` the process satisfies `X_t ≥ H(t)` infinitely often almost
surely.

The function `max (X_t, a)²` is a submartingale that gains at least `B` in expectation whenever
`X_t > a`. If the process stayed below `H` up to time `T`, the expected time spent above `a` would be
`o(T)`, by (H1) and `H(T)² = o(T)`; by (H3) so would be the time spent in `[0, a]`. This argument
replaces Lemma 3.1 and the steps 1 to 4 of the proof of Theorem 1.2 in the manuscript. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a : ℝ}

/-- The event that the process stays below the level `H` during the times `m, …, t`. -/
private def staysUnder (X : ℕ → Ω → ℝ) (H : ℕ → ℝ) (m t : ℕ) : Set Ω :=
  {ω | ∀ u, m ≤ u → u ≤ t → X u ω < H u}

private theorem measurableSet_staysUnder (hX : Adapted ℱ X) (H : ℕ → ℝ) (m t : ℕ) :
    MeasurableSet[ℱ t] (staysUnder X H m t) := by
  have h : staysUnder X H m t = ⋂ u ∈ Set.Icc m t, {ω | X u ω < H u} := by
    ext ω
    simp [staysUnder]
  rw [h]
  exact MeasurableSet.biInter (Set.to_countable _) fun u hu ↦
    ℱ.mono hu.2 _ (hX u measurableSet_Iio)

private theorem antitone_staysUnder (X : ℕ → Ω → ℝ) (H : ℕ → ℝ) (m : ℕ) :
    Antitone (staysUnder X H m) :=
  fun _ _ hst _ hω u hmu hus ↦ hω u hmu (hus.trans hst)

/-- The squared process, truncated from below at `a²`. -/
private noncomputable def maxSq (X : ℕ → Ω → ℝ) (a : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  max (X t ω) a ^ 2

private theorem maxSq_succ_le {H : ℕ → ℝ} (hnonneg : ∀ t ω, 0 ≤ X t ω) (ha : 0 < a) {t : ℕ} {ω : Ω}
    (h : X t ω < H t) (M : ℝ) :
    maxSq X a (t + 1) ω ≤ 2 * (a + H t) ^ 2 + 2 * M ^ 2 + 2 * tailSq X M t ω := by
  have h1 : X (t + 1) ω = X t ω + increment X t ω := by simp [increment]
  have hH : 0 ≤ H t := (hnonneg t ω).trans h.le
  have h2 : max (X (t + 1) ω) a ≤ a + H t + |increment X t ω| := by
    refine max_le ?_ ?_
    · rw [h1]
      linarith [le_abs_self (increment X t ω)]
    · linarith [abs_nonneg (increment X t ω)]
  have h3 : 0 ≤ max (X (t + 1) ω) a := ha.le.trans (le_max_right _ _)
  have h4 := sq_increment_le X M t ω
  calc maxSq X a (t + 1) ω ≤ (a + H t + |increment X t ω|) ^ 2 := pow_le_pow_left₀ h3 h2 2
    _ ≤ 2 * (a + H t) ^ 2 + 2 * |increment X t ω| ^ 2 := by
        nlinarith [sq_nonneg (a + H t - |increment X t ω|)]
    _ ≤ _ := by rw [sq_abs]; linarith

/-- The pathwise bound for the increments of `maxSq` before the process exceeds the level `H`. -/
private theorem sum_indicator_maxSq_le {H : ℕ → ℝ} (hH : Monotone H) (hH0 : ∀ t, 0 ≤ H t)
    (hnonneg : ∀ t ω, 0 ≤ X t ω) (ha : 0 < a) (M : ℝ) (m : ℕ) (ω : Ω) (T : ℕ) (hT : m ≤ T) :
    ∑ t ∈ Finset.Ico m T,
        (staysUnder X H m t).indicator (fun ω ↦ maxSq X a (t + 1) ω - maxSq X a t ω) ω ≤
      2 * (a + H T) ^ 2 + 2 * M ^ 2 + 2 * ∑ t ∈ Finset.Ico m T, tailSq X M t ω := by
  induction T, hT using Nat.le_induction with
  | base => simp only [Finset.Ico_self, Finset.sum_empty]; positivity
  | succ T hT ih =>
    have hsum : 0 ≤ ∑ t ∈ Finset.Ico m T, tailSq X M t ω :=
      Finset.sum_nonneg fun t _ ↦ tailSq_nonneg X M t ω
    have hmono : (a + H T) ^ 2 ≤ (a + H (T + 1)) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hH0 T]) (by linarith [hH (Nat.le_succ T)]) 2
    rw [Finset.sum_Ico_succ_top hT (tailSq X M · ω)]
    by_cases hω : ω ∈ staysUnder X H m T
    · have h1 : ∑ t ∈ Finset.Ico m (T + 1),
          (staysUnder X H m t).indicator (fun ω ↦ maxSq X a (t + 1) ω - maxSq X a t ω) ω =
            maxSq X a (T + 1) ω - maxSq X a m ω := by
        rw [← Finset.sum_Ico_sub (fun t ↦ maxSq X a t ω) (hT.trans (Nat.le_succ T))]
        refine Finset.sum_congr rfl fun t ht ↦ Set.indicator_of_mem ?_ _
        exact antitone_staysUnder X H m (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 ht).2) hω
      have h2 := maxSq_succ_le hnonneg ha (hω T hT le_rfl) M
      have h3 : 0 ≤ maxSq X a m ω := sq_nonneg _
      rw [h1]
      linarith
    · rw [Finset.sum_Ico_succ_top hT, Set.indicator_of_notMem hω, add_zero]
      linarith [tailSq_nonneg X M T ω]

private theorem integrable_maxSq [IsProbabilityMeasure μ] (hXL : ∀ t, MemLp (X t) 2 μ)
    (hXm : ∀ t, Measurable (X t)) (a : ℝ) (t : ℕ) : Integrable (maxSq X a t) μ := by
  refine Integrable.mono' ((hXL t).integrable_sq.add (integrable_const (a ^ 2)))
    (((hXm t).max measurable_const).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  simp only [maxSq, Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases max_cases (X t ω) a with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith [sq_nonneg a]
  · linarith [sq_nonneg (X t ω)]

/-- On every event `S ∈ ℱ_t` the truncated square gains at least `B μ(S ∩ {X_t > a})` in one step. -/
private theorem mul_measureReal_le_setIntegral_maxSq [IsProbabilityMeasure μ] (hX : Adapted ℱ X)
    (hnonneg : ∀ t ω, 0 ≤ X t ω) (hXL : ∀ t, MemLp (X t) 2 μ) (ha : 0 < a)
    (h1 : HypothesisH1 μ ℱ X) {B : ℝ} {t : ℕ}
    (hB : ∀ᵐ ω ∂μ, a ≤ X t ω → B ≤ (μ[fun ω ↦ increment X t ω ^ 2 | ℱ t]) ω)
    (hdrift : ∀ᵐ ω ∂μ, a ≤ X t ω → 0 ≤ (μ[increment X t | ℱ t]) ω) {S : Set Ω}
    (hS : MeasurableSet[ℱ t] S) :
    B * μ.real (S ∩ {ω | a < X t ω}) ≤
      ∫ ω in S, (maxSq X a (t + 1) ω - maxSq X a t ω) ∂μ := by
  have hXm : ∀ t, Measurable (X t) := fun t ↦ (hX t).mono (ℱ.le t) le_rfl
  have hΦ := integrable_maxSq hXL hXm a
  have hSm : MeasurableSet S := ℱ.le t S hS
  have hcF : MeasurableSet[ℱ t] {ω | a < X t ω} := hX t measurableSet_Ioi
  have hcm : MeasurableSet {ω | a < X t ω} := ℱ.le t _ hcF
  have hsq := (hXL t).integrable_sq
  -- above `a`
  have habove : ∫ ω in S ∩ {ω | a < X t ω}, -maxSq X a (t + 1) ω ∂μ ≤
      ∫ ω in S ∩ {ω | a < X t ω}, (-X t ω ^ 2 - B) ∂μ := by
    refine setIntegral_le_of_le_linear (ℱ.le t) (hS.inter hcF) (u := fun ω ↦ -X t ω ^ 2)
      (p := fun ω ↦ -2 * X t ω) (q := fun _ ↦ -1) (D := increment X t)
      (V := fun ω ↦ increment X t ω ^ 2) ((hX t).const_mul (-2)).stronglyMeasurable
      stronglyMeasurable_const (h1.integrable_increment hX t) (h1.integrable_sq_increment hX t)
      (hΦ (t + 1)).neg.integrableOn hsq.neg.integrableOn
      (hsq.neg.sub (integrable_const B)).integrableOn ?_
      ((h1.integrable_sq_increment hX t).const_mul _).integrableOn ?_ ?_
    · have h5 := (hXL t).integrable_mul (h1.memLp_increment hX t)
      refine ((h5.const_mul (-2)).congr (Eventually.of_forall fun ω ↦ ?_)).integrableOn
      simp only [Pi.mul_apply]
      ring
    · refine Eventually.of_forall fun ω _ ↦ ?_
      have h6 : X (t + 1) ω = X t ω + increment X t ω := by simp [increment]
      have h7 : X (t + 1) ω ^ 2 ≤ maxSq X a (t + 1) ω :=
        pow_le_pow_left₀ (hnonneg _ _) (le_max_left _ _) 2
      calc -maxSq X a (t + 1) ω ≤ -X (t + 1) ω ^ 2 := by linarith
        _ = _ := by rw [h6]; ring
    · filter_upwards [hB, hdrift] with ω hωB hωd hω
      have hωa : a < X t ω := hω.2
      have h8 := hωB hωa.le
      have h9 := mul_nonneg (hnonneg t ω) (hωd hωa.le)
      linarith
  have habove' : B * μ.real (S ∩ {ω | a < X t ω}) ≤
      ∫ ω in S ∩ {ω | a < X t ω}, (maxSq X a (t + 1) ω - maxSq X a t ω) ∂μ := by
    have h10 : ∫ ω in S ∩ {ω | a < X t ω}, maxSq X a t ω ∂μ =
        ∫ ω in S ∩ {ω | a < X t ω}, X t ω ^ 2 ∂μ := by
      refine setIntegral_congr_fun (hSm.inter hcm) fun ω hω ↦ ?_
      simp only [maxSq]
      rw [max_eq_left (le_of_lt hω.2)]
    have h11 : ∫ ω in S ∩ {ω | a < X t ω}, (-X t ω ^ 2 - B) ∂μ =
        -∫ ω in S ∩ {ω | a < X t ω}, X t ω ^ 2 ∂μ - B * μ.real (S ∩ {ω | a < X t ω}) := by
      rw [integral_sub (f := fun ω ↦ -X t ω ^ 2) (g := fun _ ↦ B) hsq.neg.integrableOn
        (integrable_const B), integral_neg, setIntegral_const, smul_eq_mul, mul_comm]
    rw [integral_neg, h11] at habove
    rw [integral_sub (hΦ (t + 1)).integrableOn (hΦ t).integrableOn, h10]
    linarith
  -- below `a`
  have hbelow : 0 ≤ ∫ ω in S \ {ω | a < X t ω}, (maxSq X a (t + 1) ω - maxSq X a t ω) ∂μ := by
    refine setIntegral_nonneg (hSm.diff hcm) fun ω hω ↦ ?_
    have h11 : X t ω ≤ a := not_lt.1 hω.2
    simp only [maxSq]
    rw [max_eq_right h11, sub_nonneg]
    exact pow_le_pow_left₀ ha.le (le_max_right _ _) 2
  have hsplit := integral_inter_add_sdiff (μ := μ) (s := S)
    (f := fun ω ↦ maxSq X a (t + 1) ω - maxSq X a t ω) hcm
    ((hΦ (t + 1)).sub (hΦ t)).integrableOn
  linarith

/-- **Growth of the process.** For every nonnegative monotone `H` with `H(T)² = o(T)`, almost surely
`X_t ≥ H(t)` for infinitely many `t`. -/
theorem ae_frequently_le [IsProbabilityMeasure μ] (hX : Adapted ℱ X) (hnonneg : ∀ t ω, 0 ≤ X t ω)
    {x₀ : ℝ} (hx₀ : ∀ ω, X 0 ω = x₀) (ha : 0 < a) (h1 : HypothesisH1 μ ℱ X)
    (h2 : HypothesisH2 μ ℱ X a) (h3 : HypothesisH3 μ hX a) {t₀ : ℕ}
    (hdrift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω → 0 ≤ (μ[increment X t | ℱ t]) ω)
    {H : ℕ → ℝ} (hH : Monotone H) (hH0 : ∀ t, 0 ≤ H t)
    (hHo : Tendsto (fun T : ℕ ↦ H T ^ 2 / (T : ℝ)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, H t ≤ X t ω := by
  obtain ⟨B, hB0, hB⟩ := h2.exists_le_condExp_sq h1 hX
  obtain ⟨C, hC⟩ := h3
  have hC0 : (0 : ℝ) ≤ C := C.coe_nonneg
  have hXL : ∀ t, MemLp (X t) 2 μ := h1.memLp hX hx₀
  have hXm : ∀ t, Measurable (X t) := fun t ↦ (hX t).mono (ℱ.le t) le_rfl
  have hΦ := integrable_maxSq hXL hXm a
  -- it suffices to show that the process does not stay below `H` after a deterministic time
  suffices hmain : ∀ m : ℕ, max t₀ 1 ≤ m → μ (⋂ t, staysUnder X H m t) = 0 by
    have h4 : ∀ᵐ ω ∂μ, ∀ m : ℕ, max t₀ 1 ≤ m → ω ∉ ⋂ t, staysUnder X H m t := by
      refine ae_all_iff.2 fun m ↦ ?_
      by_cases hm : max t₀ 1 ≤ m
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hmain m hm)] with ω hω _ using hω
      · exact Eventually.of_forall fun ω h ↦ absurd h hm
    filter_upwards [h4] with ω hω
    rw [frequently_atTop]
    intro m
    have h5 := hω (max m (max t₀ 1)) (le_max_right _ _)
    rw [Set.mem_iInter, not_forall] at h5
    obtain ⟨t, ht⟩ := h5
    simp only [staysUnder, Set.mem_ofPred_eq, not_forall, not_lt] at ht
    obtain ⟨u, hmu, -, hu⟩ := ht
    exact ⟨u, (le_max_left _ _).trans hmu, hu⟩
  intro m hm
  have hmt₀ : t₀ ≤ m := (le_max_left _ _).trans hm
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  have hSF := measurableSet_staysUnder hX H m
  have hSm : ∀ t, MeasurableSet (staysUnder X H m t) := fun t ↦ ℱ.le t _ (hSF t)
  have hS := antitone_staysUnder X H m
  set π := μ.real (⋂ t, staysUnder X H m t) with hπ
  -- the expected time spent above `a`
  set A : ℕ → ℝ := fun T ↦
    ∑ t ∈ Finset.Ico m T, μ.real (staysUnder X H m t ∩ {ω | a < X t ω}) with hA
  have hAbound : ∀ ε, 0 < ε → ∃ M, ∀ T, m ≤ T →
      B * A T ≤ 2 * (a + H T) ^ 2 + 2 * M ^ 2 + 2 * (ε * T) := by
    intro ε hε
    obtain ⟨M, -, hM⟩ := h1.exists_integral_tailSq_le hX hε
    refine ⟨M, fun T hT ↦ ?_⟩
    have hind : ∀ t, Integrable ((staysUnder X H m t).indicator
        fun ω ↦ maxSq X a (t + 1) ω - maxSq X a t ω) μ := fun t ↦
      ((hΦ (t + 1)).sub (hΦ t)).indicator (hSm t)
    calc B * A T = ∑ t ∈ Finset.Ico m T,
          B * μ.real (staysUnder X H m t ∩ {ω | a < X t ω}) := by rw [hA, Finset.mul_sum]
      _ ≤ ∑ t ∈ Finset.Ico m T, ∫ ω, (staysUnder X H m t).indicator
            (fun ω ↦ maxSq X a (t + 1) ω - maxSq X a t ω) ω ∂μ := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [integral_indicator (hSm t)]
          exact mul_measureReal_le_setIntegral_maxSq hX hnonneg hXL ha h1 (hB t)
            (hdrift t (hmt₀.trans (Finset.mem_Ico.1 ht).1)) (hSF t)
      _ = ∫ ω, ∑ t ∈ Finset.Ico m T, (staysUnder X H m t).indicator
            (fun ω ↦ maxSq X a (t + 1) ω - maxSq X a t ω) ω ∂μ :=
          (integral_finsetSum _ fun t _ ↦ hind t).symm
      _ ≤ ∫ ω, (2 * (a + H T) ^ 2 + 2 * M ^ 2 +
            2 * ∑ t ∈ Finset.Ico m T, tailSq X M t ω) ∂μ := by
          refine integral_mono (integrable_finsetSum _ fun t _ ↦ hind t)
            ((integrable_const _).add ((integrable_finsetSum _ fun t _ ↦
              h1.integrable_tailSq hX M t).const_mul 2))
            fun ω ↦ sum_indicator_maxSq_le hH hH0 hnonneg ha M m ω T hT
      _ = 2 * (a + H T) ^ 2 + 2 * M ^ 2 +
            2 * ∑ t ∈ Finset.Ico m T, ∫ ω, tailSq X M t ω ∂μ := by
          rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun t _ ↦
              h1.integrable_tailSq hX M t).const_mul 2), integral_const, integral_const_mul,
            integral_finsetSum _ fun t _ ↦ h1.integrable_tailSq hX M t]
          simp
      _ ≤ 2 * (a + H T) ^ 2 + 2 * M ^ 2 + 2 * (ε * T) := by
          have h6 : ∑ t ∈ Finset.Ico m T, ∫ ω, tailSq X M t ω ∂μ ≤ ε * T := by
            calc ∑ t ∈ Finset.Ico m T, ∫ ω, tailSq X M t ω ∂μ
                ≤ ∑ _t ∈ Finset.Ico m T, ε := Finset.sum_le_sum fun t _ ↦ hM t
              _ = ((T - m : ℕ) : ℝ) * ε := by simp
              _ ≤ T * ε := by
                  have : ((T - m : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T m
                  gcongr
              _ = ε * T := mul_comm _ _
          linarith
  -- the total time is bounded through the time spent above `a`
  have hocc : ∀ T, m ≤ T → π * ((T : ℝ) - m) ≤ C * m + (C + 1) * A T := by
    intro T hT
    have h6 := sum_measureReal_le_occupation hX hC hSF hS hm1 T
    have h7 : ∀ t, π ≤ μ.real (staysUnder X H m t ∩ {ω | X t ω ≤ a}) +
        μ.real (staysUnder X H m t ∩ {ω | a < X t ω}) := by
      intro t
      have hcm : MeasurableSet {ω | a < X t ω} := hXm t measurableSet_Ioi
      have h8 := measureReal_inter_add_sdiff (μ := μ) (s := staysUnder X H m t) hcm
      have h9 : staysUnder X H m t \ {ω | a < X t ω} =
          staysUnder X H m t ∩ {ω | X t ω ≤ a} := by
        ext ω
        simp
      rw [h9] at h8
      have h10 : π ≤ μ.real (staysUnder X H m t) := measureReal_mono (Set.iInter_subset _ t)
      linarith
    have h11 : π * ((T : ℝ) - m) ≤
        ∑ t ∈ Finset.Ico m T, μ.real (staysUnder X H m t ∩ {ω | X t ω ≤ a}) + A T := by
      calc π * ((T : ℝ) - m) = ∑ _t ∈ Finset.Ico m T, π := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hT, mul_comm]
        _ ≤ _ := by
            rw [hA, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun t _ ↦ h7 t
    linarith
  -- divide by `T` and let `T → ∞`
  have hlim : ∀ ε, 0 < ε → π ≤ (C + 1) / B * (2 * ε) := by
    intro ε hε
    obtain ⟨M, hM⟩ := hAbound ε hε
    set c₁ : ℝ := C * m + (C + 1) / B * (4 * a ^ 2 + 2 * M ^ 2) with hc₁
    have hleft : Tendsto (fun T : ℕ ↦ π - π * m / (T : ℝ)) atTop (𝓝 (π - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    have hright : Tendsto (fun T : ℕ ↦ c₁ / (T : ℝ) + (C + 1) / B * (4 * (H T ^ 2 / (T : ℝ))) +
        (C + 1) / B * (2 * ε)) atTop (𝓝 (0 + (C + 1) / B * (4 * 0) + (C + 1) / B * (2 * ε))) :=
      ((tendsto_const_div_atTop_nhds_zero_nat _).add ((hHo.const_mul 4).const_mul _)).add
        tendsto_const_nhds
    have hle : ∀ᶠ T : ℕ in atTop, π - π * m / (T : ℝ) ≤
        c₁ / (T : ℝ) + (C + 1) / B * (4 * (H T ^ 2 / (T : ℝ))) + (C + 1) / B * (2 * ε) := by
      filter_upwards [eventually_ge_atTop m] with T hT
      have hT0 : (0 : ℝ) < T := by exact_mod_cast lt_of_lt_of_le hm1 hT
      have h12 := hocc T hT
      have h13 := hM T hT
      have h14 : A T ≤ (4 * a ^ 2 + 4 * H T ^ 2 + 2 * M ^ 2 + 2 * (ε * T)) / B := by
        rw [le_div_iff₀ hB0]
        nlinarith [sq_nonneg (a - H T)]
      have h15 : (C + 1) * A T ≤
          (C + 1) * ((4 * a ^ 2 + 4 * H T ^ 2 + 2 * M ^ 2 + 2 * (ε * T)) / B) := by gcongr
      have h16 : π * ((T : ℝ) - m) ≤ C * m +
          (C + 1) * ((4 * a ^ 2 + 4 * H T ^ 2 + 2 * M ^ 2 + 2 * (ε * T)) / B) := by linarith
      calc π - π * m / (T : ℝ) = π * ((T : ℝ) - m) / T := by field_simp
        _ ≤ (C * m +
              (C + 1) * ((4 * a ^ 2 + 4 * H T ^ 2 + 2 * M ^ 2 + 2 * (ε * T)) / B)) / T := by gcongr
        _ = _ := by rw [hc₁]; field_simp; ring
    have := le_of_tendsto_of_tendsto hleft hright hle
    simpa using this
  have hπ0 : 0 ≤ π := measureReal_nonneg
  have hπ1 : π ≤ 0 := by
    by_contra! hpos
    have h17 := hlim (π * B / (4 * (C + 1))) (by positivity)
    have h18 : (C + 1) / B * (2 * (π * B / (4 * (C + 1)))) = π / 2 := by
      have : (C : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [h18] at h17
    linarith
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).1 (le_antisymm hπ1 hπ0)

end SpatioTemporalDrift
