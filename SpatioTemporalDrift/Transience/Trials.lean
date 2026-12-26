module

public import SpatioTemporalDrift.Transience.Entrance
public import SpatioTemporalDrift.Transience.VisitsBelow

/-! # Theorem 1.2, Step 2: the successive trials

Let `T₀ ≥ t₀` be deterministic. As in the manuscript we construct recursively, starting from
`S_0 = inf {r ≥ T₀ : X_r ≤ a}`,

* `T_j = inf {t ≥ S_{j-1} : X_t > a}`;
* a stopping time `τ_j ≥ T_j` and an event `G_j ∈ ℱ_{τ_j}`, by Lemma 3.1 at the time `T_j` with
  `N = 2 R (1 + T_j) ^ δ` on `{T_j < ∞}`;
* `S_j = inf {r ≥ τ_j : X_r ≤ a}`.

In Lean the index is shifted by one: `T 0`, `τ 0`, `G 0` are `T_1`, `τ_1`, `G_1`.

* `TrialSequence` contains the times and events with the properties (40), (41) and (42);
* `TrialSequence.condLExp_wait_le` is (43);
* `TrialSequence.ae_lt_top`: all these times are finite almost surely on `{X_t ↛ ∞}`. -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a δ R c C : ℝ} {t₀ T₀ : ℕ}

/-- The successive trials. The constants `c` and `C` are those of (41) and (42). -/
structure TrialSequence (μ : Measure Ω) (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (a δ R c C : ℝ)
    (T₀ : ℕ) where
  /-- The time `T_{j+1}`. -/
  T : ℕ → Ω → ℕ∞
  /-- The time `τ_{j+1}`. -/
  τ : ℕ → Ω → ℕ∞
  /-- The event `G_{j+1}`. -/
  G : ℕ → Set Ω
  isStoppingTime_T : ∀ j, IsStoppingTime ℱ (T j)
  isStoppingTime_τ : ∀ j, IsStoppingTime ℱ (τ j)
  T_zero : T 0 = nextAbove X a (nextBelow X a fun _ ↦ (T₀ : ℕ∞))
  T_succ : ∀ j, T (j + 1) = nextAbove X a (nextBelow X a (τ j))
  measurableSet_G : ∀ j, MeasurableSet[(isStoppingTime_τ j).measurableSpace] (G j)
  T_lt_top_of_mem_G : ∀ j, ∀ ω ∈ G j, T j ω < ⊤
  T_le_τ : ∀ j ω, T j ω ≤ τ j ω
  /-- On `{T_j < ∞}` the time `τ_j` is almost surely finite. -/
  τ_lt_top : ∀ j, ∀ᵐ ω ∂μ, T j ω < ⊤ → τ j ω < ⊤
  /-- (23) at the time `T_j`. -/
  lt_of_lt_τ : ∀ j, ∀ᵐ ω ∂μ, ∀ t : ℕ, T j ω ≤ t → (t : ℕ∞) < τ j ω → a < X t ω
  /-- The first inclusion of (40). -/
  lt_of_mem_G : ∀ j, ∀ᵐ ω ∂μ, ω ∈ G j →
    2 * R * (1 + ((T j ω).toNat : ℝ)) ^ δ < valueAt X (τ j) ω
  /-- The second inclusion of (40). -/
  le_of_notMem_G : ∀ j, ∀ᵐ ω ∂μ, T j ω < ⊤ → ω ∉ G j → valueAt X (τ j) ω ≤ a
  /-- (41). -/
  le_prob : ∀ j, ∀ᵐ ω ∂μ, T j ω < ⊤ → c * (1 + ((T j ω).toNat : ℝ)) ^ (-δ) ≤
    (μ⟦G j | (isStoppingTime_T j).measurableSpace⟧) ω
  /-- (42). -/
  duration_le : ∀ j, ∀ᵐ ω ∂μ, T j ω < ⊤ →
    (μ⁻[fun ω ↦ ((τ j ω - T j ω : ℕ∞) : ℝ≥0∞) | (isStoppingTime_T j).measurableSpace]) ω ≤
      ENNReal.ofReal (C * (1 + (1 + ((T j ω).toNat : ℝ)) ^ (2 * δ) *
        (μ⟦G j | (isStoppingTime_T j).measurableSpace⟧) ω))

theorem natCast_le_nextAbove {S : Ω → ℕ∞} {n : ℕ} (h : ∀ ω, (n : ℕ∞) ≤ S ω) (ω : Ω) :
    (n : ℕ∞) ≤ nextAbove X a (nextBelow X a S) ω :=
  ((h ω).trans le_firstAfter).trans le_firstAfter

/-- At a finite time `T = inf {t ≥ S : X_t > a}` the process exceeds `a`. -/
theorem lt_valueAt_nextAbove {S : Ω → ℕ∞} {ω : Ω} (h : nextAbove X a S ω < ⊤) :
    a < valueAt X (nextAbove X a S) ω := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h.ne
  rw [valueAt_of_eq X hn.symm]
  exact (of_firstAfter_eq hn.symm).2.1

/-- Lemma 3.1 at a stopping time `T ≥ t₀` with `X_T > a` on `{T < ∞}`, with
`N = 2 R (1 + T) ^ δ`. -/
theorem EscapeData.exists_trial_at [IsProbabilityMeasure μ] (h : EscapeData μ ℱ X a δ R c C t₀)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T) (hTt₀ : ∀ ω, (t₀ : ℕ∞) ≤ T ω)
    (hXT : ∀ ω, T ω < ⊤ → a < valueAt X T ω) :
    ∃ (τ : Ω → ℕ∞) (hτ : IsStoppingTime ℱ τ) (G : Set Ω),
      MeasurableSet[hτ.measurableSpace] G ∧ (∀ ω ∈ G, T ω < ⊤) ∧ (∀ ω, T ω ≤ τ ω) ∧
      ∀ᵐ ω ∂μ, T ω < ⊤ →
        τ ω < ⊤ ∧
        (∀ t : ℕ, T ω ≤ t → (t : ℕ∞) < τ ω → a < X t ω) ∧
        ((ω ∈ G → 2 * R * (1 + ((T ω).toNat : ℝ)) ^ δ < valueAt X τ ω) ∧
          (ω ∉ G → valueAt X τ ω ≤ a)) ∧
        c / (2 * R) * (1 + ((T ω).toNat : ℝ)) ^ (-δ) ≤ (μ⟦G | hT.measurableSpace⟧) ω ∧
        (μ⁻[fun ω ↦ ((τ ω - T ω : ℕ∞) : ℝ≥0∞) | hT.measurableSpace]) ω ≤
          ENNReal.ofReal (C * (4 * R ^ 2) * (1 + (1 + ((T ω).toNat : ℝ)) ^ (2 * δ) *
            (μ⟦G | hT.measurableSpace⟧) ω)) := by
  have hR0 : 0 < R := by linarith [h.R_pos]
  have hTm := measurable_self_of_isStoppingTime hT
  have hN : Measurable[hT.measurableSpace]
      fun ω ↦ 2 * R * (1 + ((T ω).toNat : ℝ)) ^ δ :=
    (measurable_of_countable fun k : ℕ∞ ↦ 2 * R * (1 + (k.toNat : ℝ)) ^ δ).comp hTm
  have hNR : ∀ ω, R ≤ 2 * R * (1 + ((T ω).toNat : ℝ)) ^ δ := by
    intro ω
    have := h.one_le_scale (T ω).toNat
    nlinarith
  obtain ⟨τ, hτ, G, hG, hGA, hTτ, -, hτG⟩ := h.trial T hT _ {ω | T ω < ⊤} hTt₀ hN
    (hTm (MeasurableSet.of_discrete (s := Set.Iio ⊤)))
    (Eventually.of_forall fun ω hω ↦ ⟨hXT ω hω, hNR ω⟩)
  refine ⟨τ, hτ, G, hG, fun ω hω ↦ hGA hω, hTτ, ?_⟩
  have hP0 : ∀ᵐ ω ∂μ, 0 ≤ (μ⟦G | hT.measurableSpace⟧) ω :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  filter_upwards [hτG, hP0] with ω hω hω0 hωT
  obtain ⟨h1, h2, h3, h4, h5⟩ := hω hωT
  have hT0 : (0 : ℝ) < 1 + ((T ω).toNat : ℝ) := by positivity
  refine ⟨h1, h2, h3, ?_, h5.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · refine le_trans (le_of_eq ?_) h4
    rw [Real.rpow_neg hT0.le]
    field_simp
  · have h6 : (2 * R * (1 + ((T ω).toNat : ℝ)) ^ δ) ^ 2 =
        4 * R ^ 2 * (1 + ((T ω).toNat : ℝ)) ^ (2 * δ) := by
      rw [mul_pow, ← Real.rpow_natCast ((1 + ((T ω).toNat : ℝ)) ^ δ), ← Real.rpow_mul hT0.le]
      rw [show δ * ((2 : ℕ) : ℝ) = 2 * δ by push_cast; ring]
      ring
    have h7 : (1 : ℝ) ≤ 4 * R ^ 2 := by nlinarith [h.R_pos]
    have h8 : 0 ≤ (1 + ((T ω).toNat : ℝ)) ^ (2 * δ) * (μ⟦G | hT.measurableSpace⟧) ω := by
      positivity
    have := h.C_pos
    rw [h6]
    calc C * (1 + 4 * R ^ 2 * (1 + ((T ω).toNat : ℝ)) ^ (2 * δ) * (μ⟦G | hT.measurableSpace⟧) ω)
        ≤ C * (4 * R ^ 2 + 4 * R ^ 2 * (1 + ((T ω).toNat : ℝ)) ^ (2 * δ) *
            (μ⟦G | hT.measurableSpace⟧) ω) := by gcongr
      _ = _ := by ring

/-- **Step 2** of the proof of Theorem 1.2: the construction of the trials. -/
theorem EscapeData.exists_trialSequence [IsProbabilityMeasure μ]
    (h : EscapeData μ ℱ X a δ R c C t₀) (hT₀ : t₀ ≤ T₀) :
    Nonempty (TrialSequence μ ℱ X a δ R (c / (2 * R)) (C * (4 * R ^ 2)) T₀) := by
  have hT₀' : (t₀ : ℕ∞) ≤ T₀ := by exact_mod_cast hT₀
  -- the times at which a trial may begin
  set 𝒯 := {T : Ω → ℕ∞ // IsStoppingTime ℱ T ∧ (∀ ω, (t₀ : ℕ∞) ≤ T ω) ∧
    ∀ ω, T ω < ⊤ → a < valueAt X T ω} with h𝒯
  have htrial := fun T : 𝒯 ↦ h.exists_trial_at T.2.1 T.2.2.1 T.2.2.2
  choose τ hτ G hG hGT hTτ hprop using htrial
  -- the recursion
  have hnext : ∀ {U : Ω → ℕ∞}, IsStoppingTime ℱ U → (∀ ω, (t₀ : ℕ∞) ≤ U ω) →
      IsStoppingTime ℱ (nextAbove X a (nextBelow X a U)) ∧
        (∀ ω, (t₀ : ℕ∞) ≤ nextAbove X a (nextBelow X a U) ω) ∧
        ∀ ω, nextAbove X a (nextBelow X a U) ω < ⊤ →
          a < valueAt X (nextAbove X a (nextBelow X a U)) ω := fun hU hUt₀ ↦
    ⟨isStoppingTime_nextAbove h.adapted a (isStoppingTime_nextBelow h.adapted a hU),
      natCast_le_nextAbove hUt₀, fun ω ↦ lt_valueAt_nextAbove⟩
  let T : ℕ → 𝒯 := fun j ↦ Nat.rec
    ⟨nextAbove X a (nextBelow X a fun _ ↦ (T₀ : ℕ∞)),
      hnext (isStoppingTime_const ℱ T₀) fun _ ↦ hT₀'⟩
    (fun _ T ↦ ⟨nextAbove X a (nextBelow X a (τ T)),
      hnext (hτ T) fun ω ↦ (T.2.2.1 ω).trans (hTτ T ω)⟩) j
  refine ⟨⟨fun j ↦ (T j).1, fun j ↦ τ (T j), fun j ↦ G (T j), fun j ↦ (T j).2.1,
    fun j ↦ hτ (T j), rfl, fun j ↦ rfl, fun j ↦ hG (T j), fun j ↦ hGT (T j), fun j ↦ hTτ (T j),
    fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · filter_upwards [hprop (T j)] with ω hω hωT using (hω hωT).1
  · filter_upwards [hprop (T j)] with ω hω t ht
    exact (hω (ht.trans_lt (ENat.natCast_lt_top t))).2.1 t ht
  · filter_upwards [hprop (T j)] with ω hω hωG using (hω (hGT (T j) ω hωG)).2.2.1.1 hωG
  · filter_upwards [hprop (T j)] with ω hω hωT using (hω hωT).2.2.1.2
  · filter_upwards [hprop (T j)] with ω hω hωT using (hω hωT).2.2.2.1
  · filter_upwards [hprop (T j)] with ω hω hωT using (hω hωT).2.2.2.2

namespace TrialSequence

variable (Q : TrialSequence μ ℱ X a δ R c C T₀)

/-- The time `S_{j+1} = inf {r ≥ τ_{j+1} : X_r ≤ a}`. -/
@[expose] noncomputable def S (j : ℕ) : Ω → ℕ∞ :=
  nextBelow X a (Q.τ j)

theorem isStoppingTime_S (hX : Adapted ℱ X) (j : ℕ) : IsStoppingTime ℱ (Q.S j) :=
  isStoppingTime_nextBelow hX a (Q.isStoppingTime_τ j)

theorem τ_le_S (j : ℕ) (ω : Ω) : Q.τ j ω ≤ Q.S j ω :=
  le_firstAfter

theorem T_succ_eq (j : ℕ) : Q.T (j + 1) = nextAbove X a (Q.S j) :=
  Q.T_succ j

theorem S_le_T_succ (j : ℕ) (ω : Ω) : Q.S j ω ≤ Q.T (j + 1) ω := by
  rw [T_succ_eq]
  exact le_firstAfter

theorem T_le_succ (j : ℕ) (ω : Ω) : Q.T j ω ≤ Q.T (j + 1) ω :=
  ((Q.T_le_τ j ω).trans (Q.τ_le_S j ω)).trans (Q.S_le_T_succ j ω)

theorem lt_valueAt_T (j : ℕ) {ω : Ω} (h : Q.T j ω < ⊤) : a < valueAt X (Q.T j) ω := by
  cases j with
  | zero =>
    rw [Q.T_zero] at h ⊢
    exact lt_valueAt_nextAbove h
  | succ j =>
    rw [Q.T_succ] at h ⊢
    exact lt_valueAt_nextAbove h

theorem natCast_le_T (j : ℕ) (ω : Ω) : (T₀ : ℕ∞) ≤ Q.T j ω := by
  induction j with
  | zero =>
    rw [Q.T_zero]
    exact natCast_le_nextAbove (fun _ ↦ le_rfl) ω
  | succ j ih => exact ih.trans (Q.T_le_succ j ω)

/-- `S_j > T_j`: at the time `T_j` the process exceeds `a`. -/
theorem T_lt_S (j : ℕ) {ω : Ω} (h : Q.T j ω < ⊤) : Q.T j ω < Q.S j ω := by
  refine lt_of_le_of_ne ((Q.T_le_τ j ω).trans (Q.τ_le_S j ω)) fun h1 ↦ ?_
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h.ne
  have h2 := Q.lt_valueAt_T j h
  rw [valueAt_of_eq X hn.symm] at h2
  rw [← hn] at h1
  exact absurd (of_firstAfter_eq h1.symm).2.1 (not_le.2 h2)

/-- `T_{j+1} ≥ T_j + 1` if `T_{j+1}` is finite; hence `T_{j+1} ≥ T₀ + j` in the notation of Lean. -/
theorem add_le_T (j : ℕ) (ω : Ω) : ((T₀ + j : ℕ) : ℕ∞) ≤ Q.T j ω := by
  induction j with
  | zero => exact Q.natCast_le_T 0 ω
  | succ j ih =>
    by_cases h : Q.T j ω < ⊤
    · have h1 := (Q.T_lt_S j h).trans_le (Q.S_le_T_succ j ω)
      have h2 := Order.add_one_le_of_lt (ih.trans_lt h1)
      refine le_trans (le_of_eq ?_) h2
      push_cast
      ring
    · rw [top_le_iff.1 ((not_lt_top_iff.1 h).symm.le.trans (Q.T_le_succ j ω))]
      exact le_top

/-- (43): `𝔼(T_{j+1} - S_j | ℱ_{S_j}) ≤ C` almost surely on `{S_j < ∞}`. -/
theorem condLExp_wait_le [IsProbabilityMeasure μ] (hX : Adapted ℱ X) {C₃ : ℝ≥0}
    (h3 : SojournBound μ hX a C₃) (j : ℕ) :
    ∀ᵐ ω ∂μ, Q.S j ω < ⊤ →
      (μ⁻[fun ω ↦ ((Q.T (j + 1) ω - Q.S j ω : ℕ∞) : ℝ≥0∞) |
        (Q.isStoppingTime_S hX j).measurableSpace]) ω ≤ C₃ := by
  rw [T_succ_eq]
  refine SpatioTemporalDrift.condLExp_wait_le hX h3 (Q.isStoppingTime_S hX j) ?_
  -- a finite `S_j` is one of the entrance times `σ_i`
  filter_upwards [Q.lt_of_lt_τ j] with ω hω n hn
  have h1 : Q.T j ω < ⊤ := ((Q.T_le_τ j ω).trans (Q.τ_le_S j ω)).trans_lt
    (hn ▸ ENat.natCast_lt_top n)
  have h2 := Q.T_lt_S j h1
  obtain ⟨p, hp⟩ := ENat.ne_top_iff_exists.1 h1.ne
  rw [hn, ← hp] at h2
  have hpn : p < n := by exact_mod_cast h2
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨-, h3, h4⟩ := of_firstAfter_eq hn
  refine exists_entranceTime_eq ⟨h3, Or.inr ?_⟩
  -- the process exceeds `a` at the time `S_j - 1`
  by_cases h5 : (v : ℕ∞) < Q.τ j ω
  · exact hω v (by rw [← hp]; exact_mod_cast Nat.lt_succ_iff.1 hpn) h5
  · exact not_le.1 (h4 v (Nat.lt_succ_self v) (not_lt.1 h5))

/-- On `{X_t ↛ ∞}` all the times `T_j`, `τ_j` and `S_j` are almost surely finite. -/
theorem ae_lt_top [IsProbabilityMeasure μ] {c' C' : ℝ} (h : EscapeData μ ℱ X a δ R c' C' t₀)
    (hT₀ : 1 ≤ T₀) {C₃ : ℝ≥0} (h3 : SojournBound μ h.adapted a C₃) :
    ∀ᵐ ω ∂μ, ¬Tendsto (fun t ↦ X t ω) atTop atTop → ∀ j, Q.T j ω < ⊤ ∧ Q.τ j ω < ⊤ ∧
      Q.S j ω < ⊤ := by
  filter_upwards [h.ae_frequently_le, ae_exists_above h.adapted h3, ae_all_iff.2 Q.τ_lt_top]
    with ω hω1 hω2 hω3 hωD
  have hbelow := hω1 hωD
  rw [frequently_atTop] at hbelow
  -- after every finite time the process visits `[0, a]`, and then it exceeds `a` again
  have h4 : ∀ U : Ω → ℕ∞, U ω < ⊤ → nextBelow X a U ω < ⊤ := by
    intro U hU
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hU.ne
    obtain ⟨t, ht, hXt⟩ := hbelow n
    exact firstAfter_lt_top_iff.2 ⟨t, by rw [← hn]; exact_mod_cast ht, hXt⟩
  have h5 : ∀ U : Ω → ℕ∞, (1 : ℕ) ≤ U ω → U ω < ⊤ →
      nextAbove X a (nextBelow X a U) ω < ⊤ := by
    intro U hU1 hU
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (h4 U hU).ne
    have h6 : 1 ≤ n := by
      have h7 : ((1 : ℕ) : ℕ∞) ≤ nextBelow X a U ω := hU1.trans le_firstAfter
      rw [← hn] at h7
      exact_mod_cast h7
    obtain ⟨t, ht, hXt⟩ := hω2 n h6 (of_firstAfter_eq hn.symm).2.1
    exact firstAfter_lt_top_iff.2 ⟨t, by rw [← hn]; exact_mod_cast ht, hXt⟩
  have h1T₀ : ((1 : ℕ) : ℕ∞) ≤ T₀ := by exact_mod_cast hT₀
  have hT : ∀ j, Q.T j ω < ⊤ := by
    intro j
    induction j with
    | zero =>
      rw [Q.T_zero]
      exact h5 _ h1T₀ (ENat.natCast_lt_top T₀)
    | succ j ih =>
      rw [Q.T_succ]
      exact h5 _ ((h1T₀.trans (Q.natCast_le_T j ω)).trans (Q.T_le_τ j ω)) (hω3 j ih)
  exact fun j ↦ ⟨hT j, hω3 j (hT j), h4 _ (hω3 j (hT j))⟩

end TrialSequence

end SpatioTemporalDrift
