module

public import SpatioTemporalDrift.Model
public import SpatioTemporalDrift.Transience.Sojourn
import Mathlib.Algebra.BigOperators.Intervals

/-! # The time spent in `[0, a]`

Under (H3) the expected time that the process spends in `[0, a]` is bounded by a constant times the
expected time that it spends above `a`: every sojourn in `[0, a]` that starts after time `m` is
preceded by a time at which the process is above `a`, and has conditional expected length at
most `C`. The estimate is localised by a decreasing sequence of events `S_t ∈ ℱ_t`. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a : ℝ}

theorem measurableSet_entersAt (hX : Adapted ℱ X) (a : ℝ) (v : ℕ) :
    MeasurableSet[ℱ (v + 1)] (entersAt X a v) := by
  have h : entersAt X a v = {ω | X (v + 1) ω ≤ a} ∩ ({_ω : Ω | v = 0} ∪ {ω | a < X v ω}) := by
    ext ω
    simp [entersAt]
  rw [h]
  refine (hX (v + 1) measurableSet_Iic).inter (MeasurableSet.union (MeasurableSet.const _) ?_)
  exact ℱ.mono (Nat.le_succ v) _ (hX v measurableSet_Ioi)

theorem measurableSet_staysBelow (hXm : ∀ t, Measurable (X t)) (a : ℝ) (v i : ℕ) :
    MeasurableSet (staysBelow X a v i) := by
  have h : staysBelow X a v i = ⋂ s ∈ Set.Iic i, {ω | X (v + 1 + s) ω ≤ a} := by
    ext ω
    simp [staysBelow]
  rw [h]
  exact MeasurableSet.biInter (Set.to_countable _) fun s _ ↦ hXm _ measurableSet_Iic

/-- The number of `i < K` for which the process stays in `[0, a]` during `v + 1, …, v + 1 + i` is at
most the length of the sojourn. -/
theorem sum_indicator_staysBelow_le {ω : Ω} {v j : ℕ}
    (hj : entranceTime X a (j + 1) ω = ((v + 1 : ℕ) : ℕ∞)) (K : ℕ) :
    ∑ i ∈ Finset.range K, (staysBelow X a v i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤
      (sojournTime X a (j + 1) ω : ℝ≥0∞) := by
  induction K with
  | zero => simp
  | succ K ih =>
    by_cases hω : ω ∈ staysBelow X a v K
    · calc ∑ i ∈ Finset.range (K + 1), (staysBelow X a v i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
          ≤ ∑ _i ∈ Finset.range (K + 1), (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun i _ ↦ Set.indicator_le_self' (fun _ _ ↦ bot_le) ω
        _ = (((K + 1 : ℕ) : ℕ∞) : ℝ≥0∞) := by simp
        _ ≤ (sojournTime X a (j + 1) ω : ℝ≥0∞) := by
            exact_mod_cast add_one_le_sojournTime hj hω
    · rw [Finset.sum_range_succ, Set.indicator_of_notMem hω, add_zero]
      exact ih

/-- The integrated form of (H3): on an event `A ∈ ℱ_{v+1}` on which the process enters `[0, a]` at
time `v + 1`, the expected length of the sojourn is at most `C μ(A)`. -/
theorem sum_measure_inter_staysBelow_le [IsProbabilityMeasure μ] (hX : Adapted ℱ X) {C : ℝ≥0}
    (hC : ∀ j : ℕ, 1 ≤ j → ∀ᵐ ω ∂μ, entranceTime X a j ω < ⊤ →
      (μ⁻[fun ω ↦ (sojournTime X a j ω : ℝ≥0∞) |
        (isStoppingTime_entranceTime hX a j).measurableSpace]) ω ≤ C)
    {v : ℕ} {A : Set Ω} (hA : MeasurableSet[ℱ (v + 1)] A) (hAv : A ⊆ entersAt X a v) (K : ℕ) :
    ∑ i ∈ Finset.range K, μ (A ∩ staysBelow X a v i) ≤ C * μ A := by
  have hXm : ∀ t, Measurable (X t) := fun t ↦ (hX t).mono (ℱ.le t) le_rfl
  have hstop := fun j ↦ isStoppingTime_entranceTime hX a (j + 1)
  -- split `A` according to the index of the entrance time
  set B : ℕ → Set Ω := disjointed fun j ↦
    A ∩ {ω | entranceTime X a (j + 1) ω = ((v + 1 : ℕ) : ℕ∞)} with hB
  have hBF : ∀ j, MeasurableSet[ℱ (v + 1)] (B j) := by
    refine MeasurableSet.disjointed fun j ↦ hA.inter ?_
    exact (hstop j).measurableSet_eq (v + 1)
  have hBm : ∀ j, MeasurableSet (B j) := fun j ↦ ℱ.le _ _ (hBF j)
  have hBsub : ∀ j, B j ⊆ A ∩ {ω | entranceTime X a (j + 1) ω = ((v + 1 : ℕ) : ℕ∞)} :=
    disjointed_subset _
  have hBunion : ⋃ j, B j = A := by
    rw [hB, iUnion_disjointed, ← Set.inter_iUnion, Set.inter_eq_left]
    intro ω hω
    exact Set.mem_iUnion.2 (exists_entranceTime_eq (hAv hω))
  have hBdisj : Pairwise (Function.onFun Disjoint B) := disjoint_disjointed _
  -- each piece is controlled by (H3)
  have hpiece : ∀ j, ∫⁻ ω in B j,
      ∑ i ∈ Finset.range K, (staysBelow X a v i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ ≤
        C * μ (B j) := by
    intro j
    have hBσ : MeasurableSet[(hstop j).measurableSpace] (B j) := by
      have h1 : B j ∩ {ω | entranceTime X a (j + 1) ω = ((v + 1 : ℕ) : ℕ∞)} = B j :=
        Set.inter_eq_left.2 fun ω hω ↦ (hBsub j hω).2
      have h2 := (hstop j).measurableSet_inter_eq_iff (B j) (v + 1)
      change MeasurableSet[(hstop j).measurableSpace]
          (B j ∩ {ω | entranceTime X a (j + 1) ω = ((v + 1 : ℕ) : ℕ∞)}) ↔
        MeasurableSet[ℱ (v + 1)]
          (B j ∩ {ω | entranceTime X a (j + 1) ω = ((v + 1 : ℕ) : ℕ∞)}) at h2
      rw [h1] at h2
      exact h2.2 (hBF j)
    calc ∫⁻ ω in B j,
          ∑ i ∈ Finset.range K, (staysBelow X a v i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ
        ≤ ∫⁻ ω in B j, (sojournTime X a (j + 1) ω : ℝ≥0∞) ∂μ :=
          setLIntegral_mono' (hBm j) fun ω hω ↦ sum_indicator_staysBelow_le (hBsub j hω).2 K
      _ = ∫⁻ ω in B j, (μ⁻[fun ω ↦ (sojournTime X a (j + 1) ω : ℝ≥0∞) |
            (hstop j).measurableSpace]) ω ∂μ :=
          (setLIntegral_condLExp (hstop j).measurableSpace_le μ _ hBσ).symm
      _ ≤ ∫⁻ _ in B j, (C : ℝ≥0∞) ∂μ := by
          refine setLIntegral_mono_ae' (hBm j) ?_
          filter_upwards [hC (j + 1) (Nat.le_add_left 1 j)] with ω hω hωB
          refine hω ?_
          rw [(hBsub j hωB).2]
          exact WithTop.coe_lt_top _
      _ = C * μ (B j) := by rw [setLIntegral_const]
  calc ∑ i ∈ Finset.range K, μ (A ∩ staysBelow X a v i)
      = ∫⁻ ω in A, ∑ i ∈ Finset.range K,
          (staysBelow X a v i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ := by
        rw [lintegral_finsetSum _ fun i _ ↦
          measurable_const.indicator (measurableSet_staysBelow hXm a v i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [lintegral_indicator (measurableSet_staysBelow hXm a v i), lintegral_const, one_mul,
          Measure.restrict_apply_univ, Measure.restrict_apply (measurableSet_staysBelow hXm a v i),
          Set.inter_comm]
    _ = ∑' j, ∫⁻ ω in B j, ∑ i ∈ Finset.range K,
          (staysBelow X a v i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ := by
        rw [← hBunion, lintegral_iUnion hBm hBdisj]
    _ ≤ ∑' j, C * μ (B j) := ENNReal.tsum_le_tsum hpiece
    _ = C * μ A := by rw [ENNReal.tsum_mul_left, ← measure_iUnion hBdisj hBm, hBunion]

/-- A time `t + 1` with `X_{t+1} ≤ a` belongs to a sojourn that started at some time `v + 1`. -/
theorem exists_mem_entersAt_inter_staysBelow {ω : Ω} {t : ℕ} (h : X (t + 1) ω ≤ a) :
    ∃ v ≤ t, ω ∈ entersAt X a v ∩ staysBelow X a v (t - v) := by
  induction t with
  | zero => exact ⟨0, le_rfl, ⟨h, Or.inl rfl⟩, fun s hs ↦ by
      obtain rfl : s = 0 := Nat.le_zero.1 hs
      exact h⟩
  | succ t ih =>
    rcases le_or_gt (X (t + 1) ω) a with hX | hX
    · obtain ⟨v, hvt, hv, hs⟩ := ih hX
      refine ⟨v, hvt.trans (Nat.le_succ t), hv, fun s hst ↦ ?_⟩
      rcases Nat.lt_or_ge s (t + 1 - v) with h1 | h1
      · exact hs s (by omega)
      · obtain rfl : s = t + 1 - v := le_antisymm hst h1
        have h2 : v + 1 + (t + 1 - v) = t + 1 + 1 := by omega
        rw [h2]
        exact h
    · refine ⟨t + 1, le_rfl, ⟨h, Or.inr hX⟩, fun s hs ↦ ?_⟩
      obtain rfl : s = 0 := by omega
      exact h

/-- The expected time spent in `[0, a]` between the times `m` and `T`, on a decreasing sequence of
events `S_t ∈ ℱ_t`, is at most `C (m + A)`, where `A` is the expected time spent above `a`. -/
theorem sum_measureReal_le_occupation [IsProbabilityMeasure μ] (hX : Adapted ℱ X) {C : ℝ≥0}
    (hC : ∀ j : ℕ, 1 ≤ j → ∀ᵐ ω ∂μ, entranceTime X a j ω < ⊤ →
      (μ⁻[fun ω ↦ (sojournTime X a j ω : ℝ≥0∞) |
        (isStoppingTime_entranceTime hX a j).measurableSpace]) ω ≤ C)
    {S : ℕ → Set Ω} (hSF : ∀ t, MeasurableSet[ℱ t] (S t)) (hS : Antitone S) {m : ℕ} (hm : 1 ≤ m)
    (T : ℕ) :
    ∑ t ∈ Finset.Ico m T, μ.real (S t ∩ {ω | X t ω ≤ a}) ≤
      C * (m + ∑ t ∈ Finset.Ico m T, μ.real (S t ∩ {ω | a < X t ω})) := by
  set n := T - 1 with hn
  set g : ℕ → ℕ → ℝ := fun v i ↦ μ.real (S (v + 1) ∩ entersAt X a v ∩ staysBelow X a v i) with hg
  have h1 : ∑ t ∈ Finset.Ico m T, μ.real (S t ∩ {ω | X t ω ≤ a}) ≤
      ∑ w ∈ Finset.range n, ∑ v ∈ Finset.range (w + 1), g v (w - v) := by
    calc ∑ t ∈ Finset.Ico m T, μ.real (S t ∩ {ω | X t ω ≤ a})
        ≤ ∑ t ∈ Finset.Ico 1 T, μ.real (S t ∩ {ω | X t ω ≤ a}) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hm)
            fun _ _ _ ↦ measureReal_nonneg
      _ = ∑ w ∈ Finset.range n, μ.real (S (1 + w) ∩ {ω | X (1 + w) ω ≤ a}) :=
          Finset.sum_Ico_eq_sum_range _ 1 T
      _ ≤ _ := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          refine (measureReal_mono (μ := μ) (s₂ := ⋃ v ∈ Finset.range (w + 1),
            (S (v + 1) ∩ entersAt X a v ∩ staysBelow X a v (w - v))) ?_ (measure_ne_top μ _)).trans
            (measureReal_biUnion_finset_le _ _)
          rintro ω ⟨hωS, hωX⟩
          rw [Set.mem_ofPred_eq, add_comm] at hωX
          obtain ⟨v, hvw, hv, hs⟩ := exists_mem_entersAt_inter_staysBelow hωX
          exact Set.mem_iUnion₂.2 ⟨v, Finset.mem_range.2 (Nat.lt_succ_of_le hvw),
            ⟨hS (by omega : v + 1 ≤ 1 + w) hωS, hv⟩, hs⟩
  have h2 : ∑ w ∈ Finset.range n, ∑ v ∈ Finset.range (w + 1), g v (w - v) ≤
      C * ∑ v ∈ Finset.range n, μ.real (S (v + 1) ∩ entersAt X a v) := by
    rw [Finset.sum_range_diag_flip n g, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have h3 := sum_measure_inter_staysBelow_le hX hC
      ((hSF (v + 1)).inter (measurableSet_entersAt hX a v)) Set.inter_subset_right (n - v)
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ _)) h3
    rwa [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _, ENNReal.toReal_mul,
      ENNReal.coe_toReal] at h4
  have h5 : ∑ v ∈ Finset.range n, μ.real (S (v + 1) ∩ entersAt X a v) ≤
      m + ∑ t ∈ Finset.Ico m T, μ.real (S t ∩ {ω | a < X t ω}) := by
    have h6 : ∀ k, ∑ v ∈ Finset.range k, μ.real (S (v + 1) ∩ entersAt X a v) ≤ k := fun k ↦ by
      calc ∑ v ∈ Finset.range k, μ.real (S (v + 1) ∩ entersAt X a v)
          ≤ ∑ _v ∈ Finset.range k, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
        _ = k := by simp
    have h7 : 0 ≤ ∑ t ∈ Finset.Ico m T, μ.real (S t ∩ {ω | a < X t ω}) :=
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    rcases le_total n m with hnm | hnm
    · have h8 : (n : ℝ) ≤ m := by exact_mod_cast hnm
      linarith [h6 n]
    · rw [← Finset.sum_range_add_sum_Ico _ hnm]
      refine add_le_add (h6 m) ?_
      calc ∑ v ∈ Finset.Ico m n, μ.real (S (v + 1) ∩ entersAt X a v)
          ≤ ∑ v ∈ Finset.Ico m n, μ.real (S v ∩ {ω | a < X v ω}) := by
            refine Finset.sum_le_sum fun v hv ↦ measureReal_mono ?_
            rintro ω ⟨hωS, -, hωv⟩
            have hmv : m ≤ v := (Finset.mem_Ico.1 hv).1
            exact ⟨hS (Nat.le_succ v) hωS, hωv.resolve_left (by omega)⟩
        _ ≤ ∑ t ∈ Finset.Ico m T, μ.real (S t ∩ {ω | a < X t ω}) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
              fun _ _ _ ↦ measureReal_nonneg
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h5 C.coe_nonneg))

end SpatioTemporalDrift
