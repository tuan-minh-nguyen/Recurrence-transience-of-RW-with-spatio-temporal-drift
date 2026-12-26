module

public import SpatioTemporalDrift.Moments

/-! # The process after a stopping time

For a stopping time `s` we consider the filtration `(ℱ_{s+k})_{k ≥ 0}` and the process
`(X_{s+k})_{k ≥ 0}`. The conditional expectation given `ℱ_{s+k}` of a quantity at time `s + k`
is the conditional expectation given `ℱ_t` of the quantity at time `t`, evaluated at `t = s + k`
(`condExp_shift`). Consequently all conditional moment bounds of the original process hold for the
shifted one with the same constants (`HasMomentBounds.shift`).

The times are `ℕ∞`-valued. On `{s = ∞}` we use the convention `X_{s+k} = 0`; since `a > 0`, the
hypotheses of the paper, which concern the event `{X_t ≥ a}`, are then void on `{s = ∞}`. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

section Basic

variable {s : Ω → ℕ∞}

/-- `Y_{s+k}`, the family `Y` evaluated `k` steps after the random time `s`. By convention it is
`0` on `{s = ∞}`. -/
def shift (Y : ℕ → Ω → ℝ) (s : Ω → ℕ∞) (k : ℕ) (ω : Ω) : ℝ :=
  if s ω = ⊤ then 0 else Y ((s ω).toNat + k) ω

theorem shift_of_eq (Y : ℕ → Ω → ℝ) {ω : Ω} {n : ℕ} (h : s ω = n) (k : ℕ) :
    shift Y s k ω = Y (n + k) ω := by
  simp [shift, h]

theorem shift_of_eq_top (Y : ℕ → Ω → ℝ) {ω : Ω} (h : s ω = ⊤) (k : ℕ) : shift Y s k ω = 0 := by
  simp [shift, h]

/-- The value `X_s` at a random time `s`. By convention it is `0` on `{s = ∞}`. -/
def valueAt (Y : ℕ → Ω → ℝ) (s : Ω → ℕ∞) (ω : Ω) : ℝ :=
  if s ω = ⊤ then 0 else Y (s ω).toNat ω

theorem valueAt_of_eq (Y : ℕ → Ω → ℝ) {ω : Ω} {n : ℕ} (h : s ω = n) :
    valueAt Y s ω = Y n ω := by
  simp [valueAt, h]

theorem valueAt_of_eq_top (Y : ℕ → Ω → ℝ) {ω : Ω} (h : s ω = ⊤) : valueAt Y s ω = 0 := by
  simp [valueAt, h]

theorem valueAt_congr (Y : ℕ → Ω → ℝ) {σ : Ω → ℕ∞} {ω : Ω} (h : s ω = σ ω) :
    valueAt Y s ω = valueAt Y σ ω := by
  simp only [valueAt, h]

theorem valueAt_nonneg {Y : ℕ → Ω → ℝ} (h : ∀ t ω, 0 ≤ Y t ω) (s : Ω → ℕ∞) (ω : Ω) :
    0 ≤ valueAt Y s ω := by
  unfold valueAt
  split_ifs
  · exact le_rfl
  · exact h _ _

theorem shift_zero (Y : ℕ → Ω → ℝ) (s : Ω → ℕ∞) : shift Y s 0 = valueAt Y s :=
  rfl

/-- The value of the shifted process at a random time. -/
theorem valueAt_shift (Y : ℕ → Ω → ℝ) (s σ : Ω → ℕ∞) (ω : Ω) :
    valueAt (shift Y s) σ ω = valueAt Y (fun ω ↦ s ω + σ ω) ω := by
  cases hs : s ω with
  | top =>
    have h1 : s ω + σ ω = ⊤ := by rw [hs, top_add]
    rw [valueAt_of_eq_top Y (s := fun ω ↦ s ω + σ ω) h1]
    cases hσ : σ ω with
    | top => exact valueAt_of_eq_top _ hσ
    | coe k => rw [valueAt_of_eq _ hσ, shift_of_eq_top Y hs]
  | coe n =>
    cases hσ : σ ω with
    | top =>
      have h1 : s ω + σ ω = ⊤ := by rw [hσ, add_top]
      rw [valueAt_of_eq_top Y (s := fun ω ↦ s ω + σ ω) h1, valueAt_of_eq_top _ hσ]
    | coe k =>
      have h1 : s ω + σ ω = ((n + k : ℕ) : ℕ∞) := by
        rw [hs, hσ]
        push_cast
        rfl
      rw [valueAt_of_eq Y (s := fun ω ↦ s ω + σ ω) h1, valueAt_of_eq _ hσ, shift_of_eq Y hs]

/-- If `X_s > 0`, then `s` is finite. -/
theorem lt_top_of_valueAt_pos {Y : ℕ → Ω → ℝ} {ω : Ω} (h : 0 < valueAt Y s ω) : s ω < ⊤ := by
  by_contra hne
  rw [valueAt_of_eq_top Y (not_lt_top_iff.1 hne)] at h
  exact lt_irrefl _ h

theorem measurable_of_isStoppingTime (hs : IsStoppingTime ℱ s) : Measurable s := by
  refine measurable_to_countable' fun n ↦ ?_
  have h1 : ∀ n : ℕ, MeasurableSet {ω | s ω = (n : ℕ∞)} := fun n ↦
    ℱ.le n _ (hs.measurableSet_eq n)
  cases n with
  | top =>
    have h2 : s ⁻¹' {⊤} = (⋃ n : ℕ, {ω | s ω = (n : ℕ∞)})ᶜ := by
      ext ω
      cases h : s ω with
      | top => simp [h]
      | coe n => simp [h]
    rw [h2]
    exact (MeasurableSet.iUnion h1).compl
  | coe n => exact h1 n

/-- A stopping time `s` is `ℱ_s`-measurable. -/
theorem measurable_self_of_isStoppingTime (hs : IsStoppingTime ℱ s) :
    Measurable[hs.measurableSpace] s :=
  fun B _ ↦ hs.measurable (@MeasurableSet.of_discrete (WithTop ℕ) _ _ B)

theorem measurable_sub_of_isStoppingTime {σ : Ω → ℕ∞} (hσ : IsStoppingTime ℱ σ)
    (hs : IsStoppingTime ℱ s) : Measurable fun ω ↦ σ ω - s ω :=
  (measurable_of_countable fun p : ℕ∞ × ℕ∞ ↦ p.1 - p.2).comp
    ((measurable_of_isStoppingTime hσ).prodMk (measurable_of_isStoppingTime hs))

theorem measurableSet_lt_top (hs : IsStoppingTime ℱ s) : MeasurableSet {ω | s ω < ⊤} :=
  measurable_of_isStoppingTime hs (MeasurableSet.of_discrete (s := Set.Iio ⊤))

theorem isStoppingTime_add_natCast (hs : IsStoppingTime ℱ s) (k : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ s ω + (k : ℕ∞)) :=
  hs.add_const' k

/-- The filtration `(ℱ_{s+k})_{k ≥ 0}`. -/
def shiftFiltration (hs : IsStoppingTime ℱ s) : Filtration ℕ m0 where
  seq k := (isStoppingTime_add_natCast hs k).measurableSpace
  mono' j k hjk := (isStoppingTime_add_natCast hs j).measurableSpace_mono
    (isStoppingTime_add_natCast hs k) fun ω ↦
      show (s ω + (j : ℕ∞) : ℕ∞) ≤ s ω + (k : ℕ∞) from
        add_le_add le_rfl (by exact_mod_cast hjk)
  le' k := (isStoppingTime_add_natCast hs k).measurableSpace_le

theorem shiftFiltration_apply (hs : IsStoppingTime ℱ s) (k : ℕ) :
    shiftFiltration hs k = (isStoppingTime_add_natCast hs k).measurableSpace :=
  rfl

theorem shiftFiltration_zero (hs : IsStoppingTime ℱ s) :
    shiftFiltration hs 0 = hs.measurableSpace := by
  refine le_antisymm ?_ ?_
  · exact (isStoppingTime_add_natCast hs 0).measurableSpace_mono hs fun ω ↦
      show (s ω + ((0 : ℕ) : ℕ∞) : ℕ∞) ≤ s ω by simp
  · exact hs.measurableSpace_mono (isStoppingTime_add_natCast hs 0) fun ω ↦
      show (s ω : ℕ∞) ≤ s ω + ((0 : ℕ) : ℕ∞) by simp

/-- A set belongs to `ℱ_s` if its intersection with every event `{s = n}` belongs to `ℱ_n`. -/
theorem measurableSet_of_forall_inter_eq (hs : IsStoppingTime ℱ s) {A : Set Ω}
    (hA : MeasurableSet[⨆ n, ℱ n] A)
    (h : ∀ n : ℕ, MeasurableSet[ℱ n] (A ∩ {ω | s ω = (n : ℕ∞)})) :
    MeasurableSet[hs.measurableSpace] A := by
  refine ⟨hA, fun i ↦ ?_⟩
  have h1 : A ∩ {ω | s ω ≤ (i : ℕ∞)} = ⋃ n ∈ Set.Iic i, A ∩ {ω | s ω = (n : ℕ∞)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Iic, exists_prop]
    constructor
    · rintro ⟨hω, hs'⟩
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top i) hs')
      rw [← hn] at hs'
      exact ⟨n, by exact_mod_cast hs', hω, hn.symm⟩
    · rintro ⟨n, hn, hω, hs'⟩
      exact ⟨hω, by rw [hs']; exact_mod_cast hn⟩
  change MeasurableSet[ℱ i] (A ∩ {ω | s ω ≤ (i : ℕ∞)})
  rw [h1]
  exact MeasurableSet.biUnion (Set.to_countable _) fun n hn ↦ ℱ.mono hn _ (h n)

theorem measurableSet_eq_natCast (hs : IsStoppingTime ℱ s) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | s ω = (n : ℕ∞)} :=
  hs.measurableSet_eq n

theorem measurableSet_inter_eq_natCast (hs : IsStoppingTime ℱ s) {A : Set Ω}
    (hA : MeasurableSet[hs.measurableSpace] A) (n : ℕ) :
    MeasurableSet[ℱ n] (A ∩ {ω | s ω = (n : ℕ∞)}) := by
  have h1 := (hs.measurableSet_inter_eq_iff A n).1 (hA.inter (hs.measurableSet_eq' n))
  exact h1

/-- An `ℱ_s`-measurable random variable is `ℱ_n`-measurable on `{s = n}`. -/
theorem measurable_indicator_eq_natCast (hs : IsStoppingTime ℱ s) {N : Ω → ℝ}
    (hN : Measurable[hs.measurableSpace] N) (n : ℕ) :
    Measurable[ℱ n] ({ω | s ω = (n : ℕ∞)}.indicator N) := by
  intro B hB
  rw [Set.indicator_preimage]
  have h1 : MeasurableSet[ℱ n] ((fun _ : Ω ↦ (0 : ℝ)) ⁻¹' B) :=
    (measurable_const : Measurable[ℱ n] fun _ : Ω ↦ (0 : ℝ)) hB
  exact (measurableSet_inter_eq_natCast hs (hN hB) n).union
    (h1.diff (measurableSet_eq_natCast hs n))

/-- If `σ` and `τ` are stopping times with `s ≤ σ` and `s ≤ τ`, and `A ∈ ℱ_s`, then the random time
that is `σ` on `A` and `τ` on `Aᶜ` is a stopping time. -/
theorem isStoppingTime_piecewise {σ τ : Ω → ℕ∞} {A : Set Ω} [DecidablePred (· ∈ A)]
    (hs : IsStoppingTime ℱ s) (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    (hsσ : ∀ ω, s ω ≤ σ ω) (hsτ : ∀ ω, s ω ≤ τ ω) (hA : MeasurableSet[hs.measurableSpace] A) :
    IsStoppingTime ℱ (A.piecewise σ τ) := by
  intro n
  have h1 : {ω | A.piecewise σ τ ω ≤ (n : ℕ∞)} =
      ((A ∩ {ω | s ω ≤ (n : ℕ∞)}) ∩ {ω | σ ω ≤ (n : ℕ∞)}) ∪
        ((Aᶜ ∩ {ω | s ω ≤ (n : ℕ∞)}) ∩ {ω | τ ω ≤ (n : ℕ∞)}) := by
    ext ω
    by_cases hω : ω ∈ A
    · have h2 : A.piecewise σ τ ω = σ ω := Set.piecewise_eq_of_mem _ _ _ hω
      simp only [Set.mem_ofPred_eq, h2, Set.mem_union, Set.mem_inter_iff, hω, Set.mem_compl_iff,
        not_true_eq_false, false_and, or_false, true_and]
      exact ⟨fun h ↦ ⟨(hsσ ω).trans h, h⟩, fun h ↦ h.2⟩
    · have h2 : A.piecewise σ τ ω = τ ω := Set.piecewise_eq_of_notMem _ _ _ hω
      simp only [Set.mem_ofPred_eq, h2, Set.mem_union, Set.mem_inter_iff, hω, Set.mem_compl_iff,
        not_false_eq_true, false_and, false_or, true_and]
      exact ⟨fun h ↦ ⟨(hsτ ω).trans h, h⟩, fun h ↦ h.2⟩
  change MeasurableSet[ℱ n] {ω | A.piecewise σ τ ω ≤ (n : ℕ∞)}
  rw [h1]
  exact ((hA.2 n).inter (hσ n)).union ((hA.compl.2 n).inter (hτ n))

theorem setOf_eq_top (s : Ω → ℕ∞) :
    {ω | s ω = ⊤} = (⋃ n : ℕ, {ω | s ω = (n : ℕ∞)})ᶜ := by
  ext ω
  cases h : s ω with
  | top => simp [h]
  | coe n => simp [h]

theorem shift_preimage_eq (Y : ℕ → Ω → ℝ) (s : Ω → ℕ∞) (k : ℕ) (B : Set ℝ) :
    shift Y s k ⁻¹' B = (⋃ n : ℕ, {ω | s ω = (n : ℕ∞)} ∩ Y (n + k) ⁻¹' B) ∪
      ({ω | s ω = ⊤} ∩ (fun _ ↦ (0 : ℝ)) ⁻¹' B) := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  cases h : s ω with
  | top => simp [shift, h]
  | coe n => simp [shift, h]

/-- If `Y_t` is `ℱ_t`-measurable for every `t`, then `Y_{s+k}` is `ℱ_{s+k}`-measurable. -/
theorem measurable_shift (hs : IsStoppingTime ℱ s) {Y : ℕ → Ω → ℝ}
    (hY : ∀ t, Measurable[ℱ t] (Y t)) (k : ℕ) :
    Measurable[shiftFiltration hs k] (shift Y s k) := by
  intro B hB
  have hle : ∀ n, ℱ n ≤ ⨆ n, ℱ n := fun n ↦ le_iSup (fun n ↦ (ℱ n : MeasurableSpace Ω)) n
  refine measurableSet_of_forall_inter_eq (isStoppingTime_add_natCast hs k) ?_ fun n ↦ ?_
  · rw [shift_preimage_eq]
    refine MeasurableSet.union (MeasurableSet.iUnion fun n ↦ ?_) ?_
    · exact (hle n _ (measurableSet_eq_natCast hs n)).inter (hle _ _ (hY (n + k) hB))
    · refine MeasurableSet.inter ?_ (measurable_const hB)
      rw [setOf_eq_top]
      exact (MeasurableSet.iUnion fun n ↦ hle n _ (measurableSet_eq_natCast hs n)).compl
  · by_cases hkn : k ≤ n
    · have h2 : shift Y s k ⁻¹' B ∩ {ω | s ω + (k : ℕ∞) = (n : ℕ∞)} =
          Y n ⁻¹' B ∩ {ω | s ω = ((n - k : ℕ) : ℕ∞)} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        have h3 : s ω + (k : ℕ∞) = (n : ℕ∞) ↔ s ω = ((n - k : ℕ) : ℕ∞) := by
          cases h : s ω with
          | top => exact iff_of_false (by simp) (ENat.natCast_ne_top _).symm
          | coe j =>
            norm_cast
            omega
        rw [h3]
        refine and_congr_left fun h4 ↦ ?_
        rw [shift_of_eq Y h4, Nat.sub_add_cancel hkn]
      rw [h2]
      exact (hY n hB).inter (ℱ.mono (Nat.sub_le n k) _ (measurableSet_eq_natCast hs _))
    · have h2 : shift Y s k ⁻¹' B ∩ {ω | s ω + (k : ℕ∞) = (n : ℕ∞)} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro _ h
        cases h' : s ω with
        | top => simp [h'] at h
        | coe j =>
          rw [h'] at h
          norm_cast at h
          omega
      rw [h2]
      exact @MeasurableSet.empty _ (ℱ n)

theorem measurable_shift' (hs : IsStoppingTime ℱ s) {Y : ℕ → Ω → ℝ} (hY : ∀ t, Measurable (Y t))
    (k : ℕ) : Measurable (shift Y s k) := by
  intro B hB
  rw [shift_preimage_eq]
  refine MeasurableSet.union (MeasurableSet.iUnion fun n ↦ ?_) ?_
  · exact (ℱ.le n _ (measurableSet_eq_natCast hs n)).inter (hY (n + k) hB)
  · refine MeasurableSet.inter ?_ (measurable_const hB)
    rw [setOf_eq_top]
    exact (MeasurableSet.iUnion fun n ↦ ℱ.le n _ (measurableSet_eq_natCast hs n)).compl

/-- If `Y_t` is `ℱ_t`-measurable for every `t`, then `Y_s` is `ℱ_s`-measurable. -/
theorem measurable_valueAt (hs : IsStoppingTime ℱ s) {Y : ℕ → Ω → ℝ}
    (hY : ∀ t, Measurable[ℱ t] (Y t)) :
    Measurable[hs.measurableSpace] (valueAt Y s) := by
  have h := measurable_shift hs hY 0
  rwa [shift_zero, shiftFiltration_zero] at h

theorem pairwise_disjoint_eq_natCast (s : Ω → ℕ∞) :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦ {ω | s ω = (n : ℕ∞)}) := by
  intro i j hij
  refine Set.disjoint_left.2 fun ω hi hj ↦ hij ?_
  have h : (i : ℕ∞) = j := hi.symm.trans hj
  exact_mod_cast h

/-- `Y_{s+k}` is integrable if the conditional means `𝔼(|Y_t| | ℱ_t)` are uniformly bounded. -/
theorem integrable_shift [IsFiniteMeasure μ] (hs : IsStoppingTime ℱ s) {f : ℕ → Ω → ℝ}
    (hfm : ∀ t, Measurable (f t))
    (hf : ∀ t, Integrable (f t) μ) {C : ℝ}
    (hC : ∀ t, ∀ᵐ ω ∂μ, (μ[fun ω ↦ |f t ω| | ℱ t]) ω ≤ C) (k : ℕ) :
    Integrable (shift f s k) μ := by
  refine ⟨(measurable_shift' hs hfm k).aestronglyMeasurable, ?_⟩
  have hAF : ∀ n : ℕ, MeasurableSet[ℱ n] {ω | s ω = (n : ℕ∞)} := measurableSet_eq_natCast hs
  have hAm : ∀ n : ℕ, MeasurableSet {ω | s ω = (n : ℕ∞)} := fun n ↦ ℱ.le n _ (hAF n)
  have hpiece : ∀ n : ℕ, ∫⁻ ω in {ω | s ω = (n : ℕ∞)}, ‖shift f s k ω‖ₑ ∂μ ≤
      ENNReal.ofReal |C| * μ {ω | s ω = (n : ℕ∞)} := by
    intro n
    have h1 : ∫⁻ ω in {ω | s ω = (n : ℕ∞)}, ‖shift f s k ω‖ₑ ∂μ =
        ∫⁻ ω in {ω | s ω = (n : ℕ∞)}, ‖f (n + k) ω‖ₑ ∂μ :=
      setLIntegral_congr_fun (hAm n) fun ω hω ↦ by rw [shift_of_eq f hω]
    rw [h1, ← ofReal_integral_norm_eq_lintegral_enorm (hf (n + k)).integrableOn]
    have h2 : ∫ ω in {ω | s ω = (n : ℕ∞)}, ‖f (n + k) ω‖ ∂μ ≤
        |C| * μ.real {ω | s ω = (n : ℕ∞)} := by
      have h3 : MeasurableSet[ℱ (n + k)] {ω | s ω = (n : ℕ∞)} :=
        ℱ.mono (Nat.le_add_right n k) _ (hAF n)
      calc ∫ ω in {ω | s ω = (n : ℕ∞)}, ‖f (n + k) ω‖ ∂μ
          = ∫ ω in {ω | s ω = (n : ℕ∞)}, (μ[fun ω ↦ |f (n + k) ω| | ℱ (n + k)]) ω ∂μ :=
            (setIntegral_condExp (ℱ.le _) (hf (n + k)).abs h3).symm
        _ ≤ ∫ _ in {ω | s ω = (n : ℕ∞)}, |C| ∂μ := by
            refine setIntegral_mono_ae integrable_condExp.integrableOn
              (integrable_const _).integrableOn ?_
            filter_upwards [hC (n + k)] with ω hω using hω.trans (le_abs_self C)
        _ = |C| * μ.real {ω | s ω = (n : ℕ∞)} := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    calc ENNReal.ofReal (∫ ω in {ω | s ω = (n : ℕ∞)}, ‖f (n + k) ω‖ ∂μ)
        ≤ ENNReal.ofReal (|C| * μ.real {ω | s ω = (n : ℕ∞)}) := ENNReal.ofReal_le_ofReal h2
      _ = ENNReal.ofReal |C| * μ {ω | s ω = (n : ℕ∞)} := by
          rw [ENNReal.ofReal_mul (abs_nonneg C), ofReal_measureReal (measure_ne_top μ _)]
  calc ∫⁻ ω, ‖shift f s k ω‖ₑ ∂μ
      = ∫⁻ ω in ⋃ n : ℕ, {ω | s ω = (n : ℕ∞)}, ‖shift f s k ω‖ₑ ∂μ := by
        have h1 : ∫⁻ ω in (⋃ n : ℕ, {ω | s ω = (n : ℕ∞)})ᶜ, ‖shift f s k ω‖ₑ ∂μ = 0 := by
          rw [setLIntegral_congr_fun (g := fun _ ↦ 0) (MeasurableSet.iUnion hAm).compl]
          · simp
          · intro ω hω
            rw [← setOf_eq_top] at hω
            simp [shift_of_eq_top f hω]
        rw [← lintegral_add_compl _ (MeasurableSet.iUnion hAm), h1, add_zero]
    _ = ∑' n : ℕ, ∫⁻ ω in {ω | s ω = (n : ℕ∞)}, ‖shift f s k ω‖ₑ ∂μ :=
        lintegral_iUnion hAm (pairwise_disjoint_eq_natCast s) _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal |C| * μ {ω | s ω = (n : ℕ∞)} := ENNReal.tsum_le_tsum hpiece
    _ = ENNReal.ofReal |C| * μ (⋃ n : ℕ, {ω | s ω = (n : ℕ∞)}) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion (pairwise_disjoint_eq_natCast s) hAm]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)

/-- Conditional expectations given `m` of random variables that agree almost surely on an event
`S ∈ m` agree almost surely on `S`. -/
theorem condExp_congr_on [IsFiniteMeasure μ] {m : MeasurableSpace Ω} {S : Set Ω}
    (hS : MeasurableSet[m] S) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ᵐ ω ∂μ, ω ∈ S → f ω = g ω) : ∀ᵐ ω ∂μ, ω ∈ S → (μ[f | m]) ω = (μ[g | m]) ω := by
  have h1 : S.indicator f =ᵐ[μ] S.indicator g := by
    filter_upwards [hfg] with ω hω
    by_cases hωS : ω ∈ S
    · rw [Set.indicator_of_mem hωS, Set.indicator_of_mem hωS, hω hωS]
    · rw [Set.indicator_of_notMem hωS, Set.indicator_of_notMem hωS]
  have h2 := condExp_indicator hf hS
  have h3 := condExp_indicator hg hS
  filter_upwards [h2, h3, condExp_congr_ae (m := m) h1] with ω hω2 hω3 hω4 hω
  rw [hω2, hω3, Set.indicator_of_mem hω, Set.indicator_of_mem hω] at hω4
  exact hω4

/-- Conditional expectations given `m` of functions that agree on an event `S ∈ m` agree on `S`. -/
theorem condExp_ae_eq_on [IsFiniteMeasure μ] {m : MeasurableSpace Ω} {S : Set Ω}
    (hS : MeasurableSet[m] S) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ ω ∈ S, f ω = g ω) : ∀ᵐ ω ∂μ, ω ∈ S → (μ[f | m]) ω = (μ[g | m]) ω :=
  condExp_congr_on hS hf hg (Eventually.of_forall hfg)

/-- On `{s = n}` the conditional expectation given `ℱ_s` is the one given `ℱ_n`. -/
theorem condExp_stoppingTime_eq [IsFiniteMeasure μ] (hs : IsStoppingTime ℱ s) (f : Ω → ℝ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, s ω = (n : ℕ∞) → (μ[f | hs.measurableSpace]) ω = (μ[f | ℱ n]) ω := by
  refine ae_all_iff.2 fun n ↦ ?_
  have h1 := condExp_stopping_time_ae_eq_restrict_eq (μ := μ) (f := f) hs n
  exact (ae_restrict_iff' (ℱ.le n _ (measurableSet_eq_natCast hs n))).1 h1

/-- The conditional expectation given `ℱ_{s+k}` of `Y_{s+k}` is `𝔼(Y_t | ℱ_t)` at `t = s + k`. -/
theorem condExp_shift [IsFiniteMeasure μ] (hs : IsStoppingTime ℱ s) {f : ℕ → Ω → ℝ}
    (hf : ∀ t, Integrable (f t) μ) (k : ℕ) (hfs : Integrable (shift f s k) μ) :
    μ[shift f s k | shiftFiltration hs k] =ᵐ[μ] shift (fun t ↦ μ[f t | ℱ t]) s k := by
  have h1 := condExp_stoppingTime_eq (μ := μ) (isStoppingTime_add_natCast hs k) (shift f s k)
  have h2 : ∀ᵐ ω ∂μ, ∀ n : ℕ, s ω = (n : ℕ∞) →
      (μ[shift f s k | ℱ (n + k)]) ω = (μ[f (n + k) | ℱ (n + k)]) ω := by
    refine ae_all_iff.2 fun n ↦ ?_
    exact condExp_ae_eq_on (S := {ω | s ω = (n : ℕ∞)})
      (ℱ.mono (Nat.le_add_right n k) _ (measurableSet_eq_natCast hs n)) hfs (hf (n + k))
      fun ω hω ↦ shift_of_eq f hω k
  -- on `{s = ∞}` both sides vanish
  have htop : MeasurableSet[shiftFiltration hs k] {ω | s ω = ⊤} := by
    refine (shiftFiltration hs).mono (Nat.zero_le k) _ ?_
    rw [shiftFiltration_zero]
    exact hs.measurable (MeasurableSet.of_discrete (s := {⊤}))
  have h3 := condExp_ae_eq_on (μ := μ) htop hfs (integrable_zero Ω ℝ μ)
    fun ω hω ↦ shift_of_eq_top f hω k
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  cases hn : s ω with
  | top =>
    rw [hω3 hn, shift_of_eq_top _ hn]
    have h4 : μ[(fun _ ↦ 0 : Ω → ℝ) | shiftFiltration hs k] = 0 := condExp_zero
    exact congr_fun h4 ω
  | coe n =>
    have h4 := hω1 (n + k) (by rw [hn]; push_cast; rfl)
    rw [shift_of_eq _ hn, ← hω2 n hn, ← h4]
    rfl

end Basic

/-! ### Conditional moment bounds -/

/-- The conditional moment bounds for the increments of a process `x` with respect to a filtration
`𝒢` that follow from (H1) and (H2), with explicit constants: `K₀` bounds the conditional second
moments, `B` bounds them from below on `{x_k ≥ a}`, and `L ε` is the truncation level of (H1). -/
structure HasMomentBounds (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (x : ℕ → Ω → ℝ) (a B K₀ : ℝ)
    (L : ℝ → ℝ) : Prop where
  adapted : Adapted 𝒢 x
  nonneg : ∀ k ω, 0 ≤ x k ω
  integrable_sq : ∀ k, Integrable (fun ω ↦ increment x k ω ^ 2) μ
  condExp_sq_le : ∀ k, ∀ᵐ ω ∂μ, (μ[fun ω ↦ increment x k ω ^ 2 | 𝒢 k]) ω ≤ K₀
  le_condExp_sq : ∀ k, ∀ᵐ ω ∂μ, a ≤ x k ω → B ≤ (μ[fun ω ↦ increment x k ω ^ 2 | 𝒢 k]) ω
  condExp_tailSq_le : ∀ ε, 0 < ε → ∀ k, ∀ᵐ ω ∂μ, (μ[tailSq x (L ε) k | 𝒢 k]) ω ≤ ε

variable {X : ℕ → Ω → ℝ} {a : ℝ}

/-- (H1) provides the constants for the upper bounds; the lower bound holds with `B = 0`. -/
theorem exists_hasMomentBounds_zero [IsProbabilityMeasure μ] (hX : Adapted ℱ X)
    (hnonneg : ∀ t ω, 0 ≤ X t ω) (h1 : HypothesisH1 μ ℱ X) (a : ℝ) :
    ∃ (K₀ : ℝ) (L : ℝ → ℝ), 0 < K₀ ∧ (∀ ε, 1 ≤ L ε) ∧ HasMomentBounds μ ℱ X a 0 K₀ L := by
  obtain ⟨K₀, hK₀, hK₀'⟩ := h1.exists_condExp_sq_le hX
  have hL : ∀ ε : ℝ, ∃ L : ℝ, 1 ≤ L ∧ (0 < ε → ∀ t, ∀ᵐ ω ∂μ, (μ[tailSq X L t | ℱ t]) ω ≤ ε) := by
    intro ε
    by_cases hε : 0 < ε
    · obtain ⟨L, hL1, hL⟩ := h1.exists_condExp_tailSq_le hX hε 1
      exact ⟨L, hL1, fun _ ↦ hL⟩
    · exact ⟨1, le_rfl, fun h ↦ absurd h hε⟩
  choose L hL1 hL using hL
  refine ⟨K₀, L, hK₀, hL1, hX, hnonneg, h1.integrable_sq_increment hX, hK₀', fun t ↦ ?_,
    fun ε hε t ↦ hL ε hε t⟩
  have h2 : 0 ≤ᵐ[μ] μ[fun ω ↦ increment X t ω ^ 2 | ℱ t] :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg (increment X t ω))
  filter_upwards [h2] with ω hω _ using hω

/-- (H1) and (H2) provide the constants. -/
theorem exists_hasMomentBounds [IsProbabilityMeasure μ] (hX : Adapted ℱ X)
    (hnonneg : ∀ t ω, 0 ≤ X t ω) (h1 : HypothesisH1 μ ℱ X) (h2 : HypothesisH2 μ ℱ X a) :
    ∃ (B K₀ : ℝ) (L : ℝ → ℝ), 0 < B ∧ 0 < K₀ ∧ (∀ ε, 1 ≤ L ε) ∧
      HasMomentBounds μ ℱ X a B K₀ L := by
  obtain ⟨B, hB, hB'⟩ := h2.exists_le_condExp_sq h1 hX
  obtain ⟨K₀, L, hK₀, hL, hb⟩ := exists_hasMomentBounds_zero hX hnonneg h1 a
  exact ⟨B, K₀, L, hB, hK₀, hL, hb.adapted, hb.nonneg, hb.integrable_sq, hb.condExp_sq_le, hB',
    hb.condExp_tailSq_le⟩

namespace HasMomentBounds

variable {𝒢 : Filtration ℕ m0} {x : ℕ → Ω → ℝ} {B K₀ : ℝ} {L : ℝ → ℝ}

theorem measurable (h : HasMomentBounds μ 𝒢 x a B K₀ L) (k : ℕ) : Measurable (x k) :=
  (h.adapted k).mono (𝒢.le k) le_rfl

theorem integrable_tailSq (h : HasMomentBounds μ 𝒢 x a B K₀ L) (M : ℝ) (k : ℕ) :
    Integrable (tailSq x M k) μ := by
  refine (h.integrable_sq k).mono' (measurable_tailSq h.adapted M k).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (tailSq_nonneg x M k ω)]
  exact tailSq_le x M k ω

theorem integrable_truncSq (h : HasMomentBounds μ 𝒢 x a B K₀ L) (M : ℝ) (k : ℕ) :
    Integrable (truncSq x M k) μ := by
  refine (h.integrable_sq k).mono' (measurable_truncSq h.adapted M k).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (truncSq_nonneg x M k ω)]
  exact truncSq_le x M k ω

theorem memLp_increment (h : HasMomentBounds μ 𝒢 x a B K₀ L) (k : ℕ) :
    MemLp (increment x k) 2 μ :=
  (memLp_two_iff_integrable_sq (measurable_increment h.adapted k).aestronglyMeasurable).2
    (h.integrable_sq k)

theorem integrable_increment [IsProbabilityMeasure μ] (h : HasMomentBounds μ 𝒢 x a B K₀ L)
    (k : ℕ) : Integrable (increment x k) μ :=
  (h.memLp_increment k).integrable one_le_two

/-- The truncated second moment, inequality (9) of the manuscript with `ε` in place of `B / 2`. -/
theorem le_condExp_truncSq (h : HasMomentBounds μ 𝒢 x a B K₀ L) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∀ᵐ ω ∂μ, a ≤ x k ω → B - ε ≤ (μ[truncSq x (L ε) k | 𝒢 k]) ω := by
  have h3 := condExp_add (h.integrable_truncSq (L ε) k) (h.integrable_tailSq (L ε) k) (𝒢 k)
  have h4 : truncSq x (L ε) k + tailSq x (L ε) k = fun ω ↦ increment x k ω ^ 2 :=
    funext (truncSq_add_tailSq x (L ε) k)
  rw [h4] at h3
  filter_upwards [h.le_condExp_sq k, h.condExp_tailSq_le ε hε k, h3] with ω hω hω2 hω3 hωa
  have h5 := hω hωa
  rw [hω3, Pi.add_apply] at h5
  linarith

theorem increment_shift (X : ℕ → Ω → ℝ) (s : Ω → ℕ∞) (k : ℕ) :
    increment (SpatioTemporalDrift.shift X s) k =
      SpatioTemporalDrift.shift (increment X) s k := by
  ext ω
  cases h : s ω with
  | top => simp [increment, shift_of_eq_top _ h]
  | coe n => simp [increment, shift_of_eq _ h, add_assoc]

theorem sq_increment_shift (X : ℕ → Ω → ℝ) (s : Ω → ℕ∞) (k : ℕ) :
    (fun ω ↦ increment (SpatioTemporalDrift.shift X s) k ω ^ 2) =
      SpatioTemporalDrift.shift (fun t ω ↦ increment X t ω ^ 2) s k := by
  ext ω
  rw [increment_shift]
  cases h : s ω with
  | top => simp [shift_of_eq_top _ h]
  | coe n => simp [shift_of_eq _ h]

theorem tailSq_shift (X : ℕ → Ω → ℝ) (s : Ω → ℕ∞) (M : ℝ) (k : ℕ) :
    tailSq (SpatioTemporalDrift.shift X s) M k =
      SpatioTemporalDrift.shift (tailSq X M) s k := by
  ext ω
  simp only [tailSq, Set.indicator_apply, Set.mem_ofPred_eq, increment_shift]
  cases h : s ω with
  | top => simp [shift_of_eq_top _ h]
  | coe n => simp [shift_of_eq _ h, tailSq, Set.indicator_apply]

variable [IsProbabilityMeasure μ] {s : Ω → ℕ∞}

theorem const_nonneg (h : HasMomentBounds μ 𝒢 x a B K₀ L) : 0 ≤ K₀ := by
  have h1 : 0 ≤ᵐ[μ] μ[fun ω ↦ increment x 0 ω ^ 2 | 𝒢 0] :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg (increment x 0 ω))
  obtain ⟨ω, hω1, hω2⟩ := (h1.and (h.condExp_sq_le 0)).exists
  exact le_trans hω1 hω2

theorem integrable_shift_sq (h : HasMomentBounds μ ℱ X a B K₀ L) (hs : IsStoppingTime ℱ s)
    (k : ℕ) : Integrable (SpatioTemporalDrift.shift (fun t ω ↦ increment X t ω ^ 2) s k) μ := by
  refine integrable_shift hs (fun t ↦ (measurable_increment h.adapted t).pow_const 2)
    h.integrable_sq (C := K₀) (fun t ↦ ?_) k
  simp only [abs_sq]
  exact h.condExp_sq_le t

theorem integrable_shift_increment (h : HasMomentBounds μ ℱ X a B K₀ L)
    (hs : IsStoppingTime ℱ s) (k : ℕ) :
    Integrable (SpatioTemporalDrift.shift (increment X) s k) μ := by
  have h1 : MemLp (SpatioTemporalDrift.shift (increment X) s k) 2 μ := by
    refine (memLp_two_iff_integrable_sq (measurable_shift' hs
      (fun t ↦ measurable_increment h.adapted t) k).aestronglyMeasurable).2 ?_
    have h2 := h.integrable_shift_sq hs k
    rw [← sq_increment_shift] at h2
    simpa only [increment_shift] using h2
  exact h1.integrable one_le_two

/-- The process after a stopping time satisfies the same bounds. -/
theorem shift (h : HasMomentBounds μ ℱ X a B K₀ L) (ha : 0 < a) (hs : IsStoppingTime ℱ s) :
    HasMomentBounds μ (shiftFiltration hs) (SpatioTemporalDrift.shift X s) a B K₀ L where
  adapted k := measurable_shift hs h.adapted k
  nonneg k ω := by
    unfold SpatioTemporalDrift.shift
    split_ifs
    · exact le_rfl
    · exact h.nonneg _ _
  integrable_sq k := by
    rw [sq_increment_shift]
    exact h.integrable_shift_sq hs k
  condExp_sq_le k := by
    have h1 := condExp_shift hs h.integrable_sq k (h.integrable_shift_sq hs k)
    rw [sq_increment_shift]
    filter_upwards [h1, ae_all_iff.2 h.condExp_sq_le] with ω hω hω2
    rw [hω]
    cases hn : s ω with
    | top => rw [shift_of_eq_top _ hn]; exact h.const_nonneg
    | coe n => rw [shift_of_eq _ hn]; exact hω2 _
  le_condExp_sq k := by
    have h1 := condExp_shift hs h.integrable_sq k (h.integrable_shift_sq hs k)
    rw [sq_increment_shift]
    filter_upwards [h1, ae_all_iff.2 h.le_condExp_sq] with ω hω hω2 hωa
    rw [hω]
    cases hn : s ω with
    | top =>
      rw [shift_of_eq_top _ hn] at hωa
      exact absurd ha (not_lt.2 hωa)
    | coe n =>
      rw [shift_of_eq _ hn] at hωa ⊢
      exact hω2 _ hωa
  condExp_tailSq_le ε hε k := by
    rw [tailSq_shift]
    have h2 : Integrable (SpatioTemporalDrift.shift (tailSq X (L ε)) s k) μ := by
      refine (h.integrable_shift_sq hs k).mono'
        (measurable_shift' hs (measurable_tailSq h.adapted _) k).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      cases hn : s ω with
      | top => simp [shift_of_eq_top _ hn]
      | coe n =>
        rw [shift_of_eq _ hn, shift_of_eq _ hn, Real.norm_of_nonneg (tailSq_nonneg _ _ _ _)]
        exact tailSq_le _ _ _ _
    have h1 := condExp_shift hs (h.integrable_tailSq (L ε)) k h2
    filter_upwards [h1, ae_all_iff.2 (h.condExp_tailSq_le ε hε)] with ω hω hω2
    rw [hω]
    cases hn : s ω with
    | top => rw [shift_of_eq_top _ hn]; exact hε.le
    | coe n => rw [shift_of_eq _ hn]; exact hω2 _

/-- The conditional drift at time `s + k`. -/
theorem condExp_increment_shift (h : HasMomentBounds μ ℱ X a B K₀ L) (hs : IsStoppingTime ℱ s)
    (k : ℕ) : μ[increment (SpatioTemporalDrift.shift X s) k | shiftFiltration hs k] =ᵐ[μ]
      SpatioTemporalDrift.shift (fun t ↦ μ[increment X t | ℱ t]) s k := by
  rw [increment_shift]
  exact condExp_shift hs h.integrable_increment k (h.integrable_shift_increment hs k)

end HasMomentBounds

/-! ### First times after a random time -/

/-- `inf {t ≥ s(ω) : ω ∈ P_t}`, with `inf ∅ = ∞`. -/
noncomputable def firstAfter (P : ℕ → Set Ω) (s : Ω → ℕ∞) (ω : Ω) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : s ω ≤ t ∧ ω ∈ P t), (t : ℕ∞)

section FirstAfter

variable {P : ℕ → Set Ω} {s : Ω → ℕ∞} {ω : Ω} {n : ℕ}

theorem firstAfter_le_iff : firstAfter P s ω ≤ n ↔ ∃ t ≤ n, s ω ≤ t ∧ ω ∈ P t :=
  iInf_natCast_le_iff

theorem lt_firstAfter_iff : (n : ℕ∞) < firstAfter P s ω ↔ ∀ t ≤ n, s ω ≤ t → ω ∉ P t := by
  rw [← not_le, firstAfter_le_iff]
  push Not
  rfl

theorem le_firstAfter : s ω ≤ firstAfter P s ω :=
  le_iInf₂ fun _ ht ↦ ht.1

theorem firstAfter_lt_top_iff : firstAfter P s ω < ⊤ ↔ ∃ t : ℕ, s ω ≤ t ∧ ω ∈ P t := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h.ne
    obtain ⟨t, -, ht⟩ := firstAfter_le_iff.1 hn.symm.le
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact (firstAfter_le_iff.2 ⟨t, le_rfl, ht⟩).trans_lt (ENat.natCast_lt_top t)

/-- At a finite first time `n` the event `P_n` occurs, and it has not occurred before. -/
theorem of_firstAfter_eq (h : firstAfter P s ω = n) :
    s ω ≤ n ∧ ω ∈ P n ∧ ∀ t < n, s ω ≤ t → ω ∉ P t := by
  obtain ⟨t, htn, hst, ht⟩ := firstAfter_le_iff.1 h.le
  have h1 : ∀ t < n, s ω ≤ t → ω ∉ P t := fun u hun hsu hu ↦ by
    have h2 : firstAfter P s ω ≤ u := firstAfter_le_iff.2 ⟨u, le_rfl, hsu, hu⟩
    rw [h] at h2
    exact absurd (by exact_mod_cast h2 : n ≤ u) (not_le.2 hun)
  have h3 : t = n := by
    by_contra hne
    exact h1 t (lt_of_le_of_ne htn hne) hst ht
  subst h3
  exact ⟨hst, ht, h1⟩

theorem firstAfter_eq_natCast (h : s ω ≤ n) (hn : ω ∈ P n) (hlt : ∀ t < n, s ω ≤ t → ω ∉ P t) :
    firstAfter P s ω = n := by
  refine le_antisymm (firstAfter_le_iff.2 ⟨n, le_rfl, h, hn⟩) ?_
  refine le_iInf₂ fun t ht ↦ ?_
  by_contra! h1
  exact hlt t (by exact_mod_cast h1) ht.1 ht.2

theorem firstAfter_congr {P Q : ℕ → Set Ω} {s σ : Ω → ℕ∞} {ω : Ω} (hs : s ω = σ ω)
    (h : ∀ t : ℕ, s ω ≤ t → (ω ∈ P t ↔ ω ∈ Q t)) : firstAfter P s ω = firstAfter Q σ ω := by
  unfold firstAfter
  refine iInf_congr fun t ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
  rw [← hs]
  exact and_congr_right fun h1 ↦ h t h1

theorem isStoppingTime_firstAfter (h : ∀ t : ℕ, MeasurableSet[ℱ t] ({ω | s ω ≤ t} ∩ P t)) :
    IsStoppingTime ℱ (firstAfter P s) := by
  intro n
  have h1 : {ω | firstAfter P s ω ≤ n} = ⋃ t ∈ Set.Iic n, {ω | s ω ≤ t} ∩ P t := by
    ext ω
    simp only [Set.mem_ofPred_eq, firstAfter_le_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_Iic, exists_prop]
  change MeasurableSet[ℱ n] {ω | firstAfter P s ω ≤ n}
  rw [h1]
  exact MeasurableSet.biUnion (Set.to_countable _) fun t ht ↦ ℱ.mono ht _ (h t)

/-- A version of `isStoppingTime_firstAfter` for events that depend on `ℱ_s`-measurable data. -/
theorem isStoppingTime_firstAfter_of_eq
    (h : ∀ n t : ℕ, n ≤ t → MeasurableSet[ℱ t] ({ω | s ω = (n : ℕ∞)} ∩ P t)) :
    IsStoppingTime ℱ (firstAfter P s) := by
  refine isStoppingTime_firstAfter fun t ↦ ?_
  have h1 : {ω | s ω ≤ t} ∩ P t = ⋃ n ∈ Set.Iic t, {ω | s ω = (n : ℕ∞)} ∩ P t := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Iic, exists_prop]
    constructor
    · rintro ⟨h2, h3⟩
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top t) h2)
      rw [← hn] at h2
      exact ⟨n, by exact_mod_cast h2, hn.symm, h3⟩
    · rintro ⟨n, hn, h2, h3⟩
      exact ⟨by rw [h2]; exact_mod_cast hn, h3⟩
  rw [h1]
  exact MeasurableSet.biUnion (Set.to_countable _) fun n hn ↦ h n t hn

theorem firstAfter_of_eq_top (hs : s ω = ⊤) : firstAfter P s ω = ⊤ :=
  top_le_iff.1 (hs ▸ le_firstAfter)

/-- First times relative to the origin `s`. -/
theorem firstAfter_eq_add {P : ℕ → Set Ω} {s : Ω → ℕ∞} {ω : Ω} (hs : s ω < ⊤) :
    firstAfter P s ω =
      s ω + firstAfter (fun k ↦ {ω | ω ∈ P ((s ω).toNat + k)}) (fun _ ↦ 0) ω := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hs.ne
  have hm' : (s ω).toNat = m := by rw [← hm]; simp
  cases h : firstAfter (fun k ↦ {ω | ω ∈ P ((s ω).toNat + k)}) (fun _ ↦ 0) ω with
  | top =>
    rw [add_top]
    by_contra hne
    obtain ⟨t, hst, ht⟩ := firstAfter_lt_top_iff.1 (lt_top_iff_ne_top.2 hne)
    rw [← hm] at hst
    have hmt : m ≤ t := by exact_mod_cast hst
    have h1 : firstAfter (fun k ↦ {ω | ω ∈ P ((s ω).toNat + k)}) (fun _ ↦ 0) ω < ⊤ := by
      refine firstAfter_lt_top_iff.2 ⟨t - m, by simp, ?_⟩
      simp only [Set.mem_ofPred_eq, hm']
      rwa [Nat.add_sub_cancel' hmt]
    exact h1.ne h
  | coe k =>
    obtain ⟨-, h1, h2⟩ := of_firstAfter_eq h
    simp only [Set.mem_ofPred_eq, hm'] at h1 h2
    have h3 : firstAfter P s ω = ((m + k : ℕ) : ℕ∞) := by
      refine firstAfter_eq_natCast (by rw [← hm]; exact_mod_cast Nat.le_add_right m k) h1 ?_
      intro t ht hst
      rw [← hm] at hst
      have hmt : m ≤ t := by exact_mod_cast hst
      have := h2 (t - m) (by omega) (by simp)
      rwa [Nat.add_sub_cancel' hmt] at this
    rw [h3, ← hm]
    push_cast
    rfl

/-- A first time after `s` that is defined through the values of `X` is `s` plus the corresponding
first index of the shifted process. -/
theorem firstAfter_eq_add_shift (X : ℕ → Ω → ℝ) (p : Ω → ℕ → ℝ → Prop) (s : Ω → ℕ∞) (ω : Ω) :
    firstAfter (fun t ↦ {ω | p ω t (X t ω)}) s ω =
      s ω + firstAfter (fun k ↦ {ω | p ω ((s ω).toNat + k) (shift X s k ω)}) (fun _ ↦ 0) ω := by
  cases hn : s ω with
  | top => rw [firstAfter_of_eq_top hn, top_add]
  | coe n =>
    rw [← hn, firstAfter_eq_add (hn ▸ ENat.natCast_lt_top n)]
    congr 1
    refine firstAfter_congr rfl fun k _ ↦ ?_
    simp only [Set.mem_ofPred_eq, shift_of_eq X hn, hn, ENat.toNat_natCast]

end FirstAfter

/-! ### Stopped processes -/

/-- The stopped process `x_{k ∧ τ}`. -/
noncomputable def stopAt {E : Type*} (x : ℕ → Ω → E) (τ : Ω → ℕ∞) (k : ℕ) (ω : Ω) : E :=
  x (min (k : ℕ∞) (τ ω)).toNat ω

section StopAt

variable {E : Type*} {x : ℕ → Ω → E} {τ : Ω → ℕ∞} {k : ℕ} {ω : Ω}

theorem stopAt_of_le (h : (k : ℕ∞) ≤ τ ω) : stopAt x τ k ω = x k ω := by
  simp [stopAt, min_eq_left h]

theorem stopAt_of_ge (h : τ ω ≤ k) : stopAt x τ k ω = x (τ ω).toNat ω := by
  simp [stopAt, min_eq_right h]

theorem stopAt_zero (x : ℕ → Ω → E) (τ : Ω → ℕ∞) : stopAt x τ 0 = x 0 := by
  ext ω
  exact stopAt_of_le (by simp)

theorem stopAt_succ_of_lt (h : (k : ℕ∞) < τ ω) : stopAt x τ (k + 1) ω = x (k + 1) ω := by
  refine stopAt_of_le ?_
  have := Order.add_one_le_of_lt h
  exact_mod_cast this

theorem stopAt_succ_of_ge (h : τ ω ≤ k) : stopAt x τ (k + 1) ω = stopAt x τ k ω := by
  rw [stopAt_of_ge h, stopAt_of_ge (h.trans (by exact_mod_cast Nat.le_succ k))]

theorem measurable_stopAt [MeasurableSpace E] {𝒢 : Filtration ℕ m0}
    (hx : ∀ k, Measurable[𝒢 k] (x k)) (hτ : IsStoppingTime 𝒢 τ) (k : ℕ) :
    Measurable[𝒢 k] (stopAt x τ k) := by
  induction k with
  | zero =>
    rw [stopAt_zero]
    exact hx 0
  | succ k ih =>
    classical
    have h1 : stopAt x τ (k + 1) = fun ω ↦ if τ ω ≤ k then stopAt x τ k ω else x (k + 1) ω := by
      ext ω
      split_ifs with h
      · exact stopAt_succ_of_ge h
      · exact stopAt_succ_of_lt (not_le.1 h)
    rw [h1]
    exact Measurable.ite (𝒢.mono (Nat.le_succ k) _ (hτ k)) (ih.mono (𝒢.mono (Nat.le_succ k)) le_rfl)
      (hx (k + 1))

/-- The stopped process is eventually equal to `x_τ` on `{τ < ∞}`. -/
theorem eventually_stopAt_eq {x : ℕ → Ω → ℝ} (h : τ ω < ⊤) :
    ∀ᶠ k in atTop, stopAt x τ k ω = valueAt x τ ω := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h.ne
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [stopAt_of_ge (by rw [← hn]; exact_mod_cast hk), valueAt_of_eq x hn.symm, ← hn,
    ENat.toNat_natCast]

end StopAt

end SpatioTemporalDrift
