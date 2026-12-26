module

public import SpatioTemporalDrift.ConditionalStep
public import SpatioTemporalDrift.Exit
public import SpatioTemporalDrift.Moments
import SpatioTemporalDrift.Recurrence.Barrier

/-! # Exit from an interval

This file contains the content of Lemma 2.2 of the manuscript for a deterministic starting time `n`
and an `ℱ_n`-measurable level `N`: if the conditional drift is at most `c X_t ^ θ N ^ (-(1 + θ))`
as long as the process stays in `[a, N]`, then it leaves this interval almost surely, and with
conditional probability at least `ν > 0` it does so by going below `a`. -/

public section

open Filter MeasureTheory
open scoped Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a : ℝ}

/-- The event that the process leaves `[a, N]` after time `n` by going below `a`. -/
@[expose] def exitsBelow (X : ℕ → Ω → ℝ) (a : ℝ) (n : ℕ) (N : Ω → ℝ) : Set Ω :=
  {ω | ∃ t, n < t ∧ X t ω < a ∧ ∀ u, n < u → u < t → a ≤ X u ω ∧ X u ω ≤ N ω}

private theorem integrable_barrier [IsProbabilityMeasure μ] (hnonneg : ∀ t ω, 0 ≤ X t ω)
    (hXm : ∀ t, Measurable (X t)) {K p : ℝ} (hK : 0 ≤ K) {N : Ω → ℝ} (hN : Measurable N)
    (hN0 : ∀ ω, 0 ≤ N ω) (t : ℕ) : Integrable (fun ω ↦ barrier K p (N ω) (X t ω)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_barrier K p hN (hXm t)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (barrier_nonneg hK (hN0 ω) (hnonneg t ω))]
  exact barrier_le_one _ _ _ _

private theorem integrable_loss [IsProbabilityMeasure μ] {C N₀ : ℝ} (hC : 0 ≤ C) (hN₀ : 0 < N₀)
    {N : Ω → ℝ} (hN : Measurable N) (hN₀N : ∀ ω, N₀ ≤ N ω) :
    Integrable (fun ω ↦ C / N ω ^ 2) μ := by
  refine (integrable_const (C / N₀ ^ 2)).mono'
    (measurable_const.div (hN.pow_const 2)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have := hN₀N ω
  have : 0 < N ω := hN₀.trans_le this
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr

/-- One step of the barrier function along the process, on an event `S ∈ ℱ_t` on which
`a ≤ X_t ≤ N`. -/
private theorem setIntegral_barrier_step [IsProbabilityMeasure μ] (hX : Adapted ℱ X)
    (hnonneg : ∀ t ω, 0 ≤ X t ω) (ha : 0 < a) (h1 : HypothesisH1 μ ℱ X) {K p c B L N₀ : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hc : 0 < c) (hB : 0 < B) (hK : K = 8 * c / (p * B)) (hN₀ : 0 < N₀)
    (hL : barrierSlope K p N₀ a * L ≤ 2) {t : ℕ}
    (hBL : ∀ᵐ ω ∂μ, a ≤ X t ω → B ≤ (μ[truncSq X L t | ℱ t]) ω)
    {N : Ω → ℝ} (hN : Measurable[ℱ t] N) (hN₀N : ∀ ω, N₀ ≤ N ω) {S : Set Ω}
    (hS : MeasurableSet[ℱ t] S) (hSX : ∀ ω ∈ S, a ≤ X t ω ∧ X t ω ≤ N ω)
    (hdrift : ∀ᵐ ω ∂μ, ω ∈ S →
      (μ[increment X t | ℱ t]) ω ≤ c * ((X t ω / N ω) ^ p / X t ω)) :
    ∫ ω in S, barrier K p (N ω) (X (t + 1) ω) ∂μ +
        ∫ ω in S, Real.exp (-K) * (K * p) ^ 2 * B / 8 / N ω ^ 2 ∂μ ≤
      ∫ ω in S, barrier K p (N ω) (X t ω) ∂μ := by
  have hK0 : 0 < K := by rw [hK]; positivity
  have hXm : ∀ t, Measurable (X t) := fun t ↦ (hX t).mono (ℱ.le t) le_rfl
  have hNm : Measurable N := hN.mono (ℱ.le t) le_rfl
  have hSm : MeasurableSet S := ℱ.le t S hS
  have hNpos : ∀ ω, 0 < N ω := fun ω ↦ hN₀.trans_le (hN₀N ω)
  have hf := fun t ↦ integrable_barrier (μ := μ) hnonneg hXm (K := K) (p := p) hK0.le hNm
    (fun ω ↦ (hNpos ω).le) t
  have hloss : Integrable (fun ω ↦ Real.exp (-K) * (K * p) ^ 2 * B / 8 / N ω ^ 2) μ :=
    integrable_loss (by positivity) hN₀ hNm hN₀N
  have hpD : IntegrableOn (fun ω ↦ barrierLin K p (N ω) (X t ω) * increment X t ω) S μ :=
    integrableOn_mul_of_abs_le hSm (measurable_barrierLin K p hNm (hXm t))
      (h1.integrable_increment hX t)
      fun ω hω ↦ abs_barrierLin_le hK0.le hp.le hp1 hN₀ (hN₀N ω) ha (hSX ω hω).1
  have hqV : IntegrableOn (fun ω ↦ barrierQuad K p (N ω) (X t ω) * truncSq X L t ω) S μ :=
    integrableOn_mul_of_abs_le hSm (measurable_barrierQuad K p hNm (hXm t))
      (h1.integrable_truncSq hX L t)
      fun ω hω ↦ abs_barrierQuad_le hK0.le hp.le hp1 hN₀ (hN₀N ω) ha (hSX ω hω).1
  have hpt : ∀ᵐ ω ∂μ, ω ∈ S → barrier K p (N ω) (X (t + 1) ω) ≤ barrier K p (N ω) (X t ω) +
      barrierLin K p (N ω) (X t ω) * increment X t ω +
      barrierQuad K p (N ω) (X t ω) * truncSq X L t ω := by
    refine Eventually.of_forall fun ω hω ↦ ?_
    have h5 : X (t + 1) ω = X t ω + increment X t ω := by simp [increment]
    rw [h5]
    refine barrier_add_le hK0.le hp.le hp1 hN₀ (hN₀N ω) ha (hSX ω hω).1
      (by rw [← h5]; exact hnonneg _ _) hL ?_
    by_cases hL' : |increment X t ω| ≤ L
    · exact Or.inl ⟨hL', by simp [truncSq, hL']⟩
    · exact Or.inr (by simp [truncSq, hL'])
  have hcond : ∀ᵐ ω ∂μ, ω ∈ S → barrier K p (N ω) (X t ω) +
      barrierLin K p (N ω) (X t ω) * (μ[increment X t | ℱ t]) ω +
      barrierQuad K p (N ω) (X t ω) * (μ[truncSq X L t | ℱ t]) ω ≤
        barrier K p (N ω) (X t ω) - Real.exp (-K) * (K * p) ^ 2 * B / 8 / N ω ^ 2 := by
    filter_upwards [hdrift, hBL] with ω hω hωB hωS
    exact barrier_drift_le hp hp1 hc hB hK (ha.trans_le (hSX ω hωS).1) (hSX ω hωS).2 (hω hωS)
      (hωB (hSX ω hωS).1)
  have hmain := setIntegral_le_of_le_linear (ℱ.le t) hS
    (measurable_barrierLin K p hN (hX t)).stronglyMeasurable
    (measurable_barrierQuad K p hN (hX t)).stronglyMeasurable
    (h1.integrable_increment hX t) (h1.integrable_truncSq hX L t) (hf (t + 1)).integrableOn
    (hf t).integrableOn ((hf t).sub hloss).integrableOn hpD hqV hpt hcond
  simp only [Pi.sub_apply] at hmain
  rw [integral_sub (hf t).integrableOn hloss.integrableOn] at hmain
  linarith

/-- The event that the process stays in `[a, N]` at the times `n, …, n + k`. -/
private def staysIn (X : ℕ → Ω → ℝ) (a : ℝ) (n : ℕ) (N : Ω → ℝ) (A : Set Ω) (k : ℕ) : Set Ω :=
  A ∩ {ω | ∀ j ≤ k, a ≤ X (n + j) ω ∧ X (n + j) ω ≤ N ω}

private theorem measurableSet_staysIn (hX : Adapted ℱ X) {n : ℕ} {N : Ω → ℝ}
    (hN : Measurable[ℱ n] N) {A : Set Ω} (hA : MeasurableSet[ℱ n] A) (k : ℕ) :
    MeasurableSet[ℱ (n + k)] (staysIn X a n N A k) := by
  have h3 : {ω | ∀ j ≤ k, a ≤ X (n + j) ω ∧ X (n + j) ω ≤ N ω} =
      ⋂ j ∈ Set.Iic k, ({ω | a ≤ X (n + j) ω} ∩ {ω | X (n + j) ω ≤ N ω}) := by
    ext ω
    simp
  refine (ℱ.mono (Nat.le_add_right n k) _ hA).inter ?_
  rw [h3]
  refine MeasurableSet.biInter (Set.to_countable _) fun j hj ↦ ?_
  exact ℱ.mono (Nat.add_le_add_left hj n) _
    ((measurableSet_le measurable_const (hX (n + j))).inter
      (measurableSet_le (hX (n + j)) (hN.mono (ℱ.mono (Nat.le_add_right n j)) le_rfl)))

private theorem staysIn_succ_subset (X : ℕ → Ω → ℝ) (a : ℝ) (n : ℕ) (N : Ω → ℝ) (A : Set Ω)
    (k : ℕ) : staysIn X a n N A (k + 1) ⊆ staysIn X a n N A k :=
  fun _ hω ↦ ⟨hω.1, fun j hj ↦ hω.2 j (hj.trans (Nat.le_succ k))⟩

/-- On `A`, the process stays in `[a, N]` forever, or leaves it below `a`, or leaves it above `N`. -/
private theorem subset_union_staysIn {n : ℕ} {N : Ω → ℝ} {A : Set Ω}
    (hstart : ∀ ω ∈ A, a ≤ X n ω ∧ X n ω ≤ N ω) :
    A ⊆ (A ∩ exitsBelow X a n N) ∪ ((⋂ k, staysIn X a n N A k) ∪
      ⋃ k, (staysIn X a n N A k ∩ {ω | N ω < X (n + (k + 1)) ω})) := by
  intro ω hω
  by_cases hall : ∀ j, a ≤ X (n + j) ω ∧ X (n + j) ω ≤ N ω
  · exact Or.inr (Or.inl (Set.mem_iInter.2 fun k ↦ ⟨hω, fun j _ ↦ hall j⟩))
  · push Not at hall
    classical
    have hex : ∃ j, ¬(a ≤ X (n + j) ω ∧ X (n + j) ω ≤ N ω) := by
      obtain ⟨j, hj⟩ := hall
      exact ⟨j, fun h ↦ absurd h.2 (not_le.2 (hj h.1))⟩
    set j := Nat.find hex with hj
    have hjs : ¬(a ≤ X (n + j) ω ∧ X (n + j) ω ≤ N ω) := Nat.find_spec hex
    have hjm : ∀ i < j, a ≤ X (n + i) ω ∧ X (n + i) ω ≤ N ω := fun i hi ↦
      not_not.1 (Nat.find_min hex hi)
    have hj0 : j ≠ 0 := by
      intro h0
      rw [h0] at hjs
      exact hjs (hstart ω hω)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    by_cases hbelow : X (n + j) ω < a
    · refine Or.inl ⟨hω, n + j, by omega, hbelow, fun u hnu hut ↦ ?_⟩
      have := hjm (u - n) (by omega)
      rwa [Nat.add_sub_cancel' hnu.le] at this
    · refine Or.inr (Or.inr (Set.mem_iUnion.2 ⟨k, ⟨hω, fun i hi ↦ hjm i (by omega)⟩, ?_⟩))
      have : N ω < X (n + j) ω := by
        by_contra! hle
        exact hjs ⟨not_lt.1 hbelow, hle⟩
      rwa [hk] at this

/-- **Lemma 2.2** for a deterministic starting time `n`, a level `N` and an event `A` in `ℱ_n`. -/
theorem exists_interval_exit [IsProbabilityMeasure μ] (hX : Adapted ℱ X)
    (hnonneg : ∀ t ω, 0 ≤ X t ω) (ha : 0 < a) (h1 : HypothesisH1 μ ℱ X)
    (h2 : HypothesisH2 μ ℱ X a) {θ c γ : ℝ} (hθ : θ ∈ Set.Ioc (-1) 0) (hc : 0 < c)
    (hγ : γ ∈ Set.Ioo 0 1) :
    ∃ N₀ ν : ℝ, 1 ≤ N₀ ∧ 0 < ν ∧ ∀ (n : ℕ) (N : Ω → ℝ) (A : Set Ω), Measurable[ℱ n] N →
      MeasurableSet[ℱ n] A → (∀ ω ∈ A, N₀ ≤ N ω ∧ a ≤ X n ω ∧ X n ω ≤ γ * N ω) →
      (∀ t, n ≤ t → ∀ᵐ ω ∂μ, ω ∈ A → (∀ u, n ≤ u → u ≤ t → a ≤ X u ω ∧ X u ω ≤ N ω) →
        (μ[increment X t | ℱ t]) ω ≤ c * (X t ω ^ θ * N ω ^ (-(1 + θ)))) →
      (∀ᵐ ω ∂μ, ω ∈ A → ∃ t, n < t ∧ ¬(a ≤ X t ω ∧ X t ω ≤ N ω)) ∧
        ν * μ.real A ≤ μ.real (A ∩ exitsBelow X a n N) := by
  obtain ⟨hθ1, hθ0⟩ := hθ
  obtain ⟨hγ0, hγ1⟩ := hγ
  set p : ℝ := 1 + θ with hp
  have hp0 : 0 < p := by linarith
  have hp1 : p ≤ 1 := by linarith
  obtain ⟨B, L, hB, hL, hBL⟩ := h2.exists_le_condExp_truncSq h1 hX
  set K : ℝ := 8 * c / (p * B) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨N₀, hN₀1, hN₀⟩ := exists_barrierSlope_mul_le K L hp0 ha
  have hN₀0 : 0 < N₀ := by linarith
  have hγp : γ ^ p < 1 := Real.rpow_lt_one hγ0.le hγ1 hp0
  have hden : 0 < 1 - Real.exp (-K) := by
    have : Real.exp (-K) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hnum : 1 - Real.exp (-(K * γ ^ p)) < 1 - Real.exp (-K) := by
    have : Real.exp (-K) < Real.exp (-(K * γ ^ p)) := by
      rw [Real.exp_lt_exp]
      nlinarith
    linarith
  set ratio : ℝ := (1 - Real.exp (-(K * γ ^ p))) / (1 - Real.exp (-K)) with hratio
  have hratio1 : ratio < 1 := by rwa [hratio, div_lt_one hden]
  refine ⟨N₀, 1 - ratio, hN₀1, by linarith, fun n N A hN hA hstart hdrift ↦ ?_⟩
  -- replace `N` by a level that is at least `N₀` everywhere
  set N' : Ω → ℝ := fun ω ↦ max (N ω) N₀ with hN'def
  have hN'm : Measurable[ℱ n] N' := hN.max measurable_const
  have hN'0 : ∀ ω, N₀ ≤ N' ω := fun ω ↦ le_max_right _ _
  have hN'pos : ∀ ω, 0 < N' ω := fun ω ↦ hN₀0.trans_le (hN'0 ω)
  have hN'A : ∀ ω ∈ A, N' ω = N ω := fun ω hω ↦ max_eq_left (hstart ω hω).1
  have hXm : ∀ t, Measurable (X t) := fun t ↦ (hX t).mono (ℱ.le t) le_rfl
  have hN'm0 : Measurable N' := hN'm.mono (ℱ.le n) le_rfl
  have hstart' : ∀ ω ∈ A, a ≤ X n ω ∧ X n ω ≤ N' ω := fun ω hω ↦ by
    obtain ⟨h3, h4, h5⟩ := hstart ω hω
    refine ⟨h4, h5.trans ?_⟩
    rw [hN'A ω hω]
    nlinarith
  have hSF := measurableSet_staysIn (a := a) hX hN'm hA
  have hSm : ∀ k, MeasurableSet (staysIn X a n N' A k) := fun k ↦ ℱ.le _ _ (hSF k)
  have hSanti := staysIn_succ_subset X a n N' A
  have hf0 : ∀ k ω, 0 ≤ barrier K p (N' ω) (X (n + k) ω) := fun k ω ↦
    barrier_nonneg hK0.le (hN'pos ω).le (hnonneg _ _)
  have hf := fun k ↦ integrable_barrier (μ := μ) hnonneg hXm (K := K) (p := p) hK0.le hN'm0
    (fun ω ↦ (hN'pos ω).le) (n + k)
  have hloss : Integrable (fun ω ↦ Real.exp (-K) * (K * p) ^ 2 * B / 8 / N' ω ^ 2) μ :=
    integrable_loss (by positivity) hN₀0 hN'm0 hN'0
  have hstep : ∀ k, ∫ ω in staysIn X a n N' A k, barrier K p (N' ω) (X (n + (k + 1)) ω) ∂μ +
      1 * ∫ ω in staysIn X a n N' A k, Real.exp (-K) * (K * p) ^ 2 * B / 8 / N' ω ^ 2 ∂μ ≤
        ∫ ω in staysIn X a n N' A k, barrier K p (N' ω) (X (n + k) ω) ∂μ := by
    intro k
    rw [one_mul]
    refine setIntegral_barrier_step hX hnonneg ha h1 hp0 hp1 hc hB hK hN₀0 hN₀ (hBL _)
      (hN'm.mono (ℱ.mono (Nat.le_add_right n k)) le_rfl) hN'0 (hSF k)
      (fun ω hω ↦ hω.2 k le_rfl) ?_
    filter_upwards [hdrift (n + k) (Nat.le_add_right n k)] with ω hω hωS
    have hx0 : 0 < X (n + k) ω := ha.trans_le (hωS.2 k le_rfl).1
    have hNN := hN'A ω hωS.1
    refine (hω hωS.1 fun u hnu hut ↦ ?_).trans_eq ?_
    · have := hωS.2 (u - n) (by omega)
      rwa [Nat.add_sub_cancel' hnu, hNN] at this
    · rw [← hNN, Real.div_rpow hx0.le (hN'pos ω).le, Real.rpow_neg (hN'pos ω).le,
        show θ = p - 1 by rw [hp]; ring, Real.rpow_sub_one hx0.ne']
      ring
  have hzero : μ (⋂ k, staysIn X a n N' A k) = 0 := by
    refine measure_iInter_eq_zero hSm hSanti hf hf0 hloss (fun ω _ ↦ ?_) (c := fun _ ↦ 1)
      (fun _ ↦ zero_le_one) ?_ hstep
    · have := hN'pos ω
      positivity
    · simpa using tendsto_natCast_atTop_atTop (R := ℝ)
  constructor
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with ω hω hωA
    simp only [Set.mem_iInter, not_forall] at hω
    obtain ⟨k, hk⟩ := hω
    have hk' : ¬∀ j ≤ k, a ≤ X (n + j) ω ∧ X (n + j) ω ≤ N' ω := fun h ↦ hk ⟨hωA, h⟩
    push Not at hk'
    obtain ⟨j, -, hj⟩ := hk'
    have hj0 : j ≠ 0 := by
      rintro rfl
      exact absurd (hstart' ω hωA).2 (not_le.2 (hj (hstart' ω hωA).1))
    refine ⟨n + j, by omega, fun h ↦ ?_⟩
    rw [← hN'A ω hωA] at h
    exact absurd h.2 (not_le.2 (hj h.1))
  · -- the process leaves the interval above `N` with conditional probability at most `ratio`
    set U : ℕ → Set Ω := fun k ↦
      staysIn X a n N' A k ∩ {ω | N' ω < X (n + (k + 1)) ω} with hU
    have hUm : ∀ k, MeasurableSet (U k) := fun k ↦
      (hSm k).inter (measurableSet_lt hN'm0 (hXm _))
    have hUsub : ∀ k, U k ⊆ staysIn X a n N' A k \ staysIn X a n N' A (k + 1) := fun k ω hω ↦
      ⟨hω.1, fun h ↦ absurd (h.2 (k + 1) le_rfl).2 (not_le.2 hω.2)⟩
    have hUle : ∀ k, (1 - Real.exp (-K)) * μ.real (U k) ≤
        ∫ ω in staysIn X a n N' A k \ staysIn X a n N' A (k + 1),
          barrier K p (N' ω) (X (n + (k + 1)) ω) ∂μ := by
      intro k
      calc (1 - Real.exp (-K)) * μ.real (U k) = ∫ _ in U k, (1 - Real.exp (-K)) ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in U k, barrier K p (N' ω) (X (n + (k + 1)) ω) ∂μ :=
            setIntegral_mono_on (integrable_const _).integrableOn (hf (k + 1)).integrableOn (hUm k)
              fun ω hω ↦ le_barrier_of_le hK0.le hp0.le (hN'pos ω) (le_of_lt hω.2)
        _ ≤ _ := setIntegral_mono_set (hf (k + 1)).integrableOn
            (Eventually.of_forall fun ω ↦ hf0 (k + 1) ω) (hUsub k).eventuallyLE
    have hA0 : ∫ ω in staysIn X a n N' A 0, barrier K p (N' ω) (X (n + 0) ω) ∂μ ≤
        (1 - Real.exp (-(K * γ ^ p))) * μ.real A := by
      have hAm : MeasurableSet A := ℱ.le n A hA
      calc ∫ ω in staysIn X a n N' A 0, barrier K p (N' ω) (X (n + 0) ω) ∂μ
          ≤ ∫ ω in A, barrier K p (N' ω) (X (n + 0) ω) ∂μ :=
            setIntegral_mono_set (hf 0).integrableOn (Eventually.of_forall fun ω ↦ hf0 0 ω)
              (Set.inter_subset_left : staysIn X a n N' A 0 ⊆ A).eventuallyLE
        _ ≤ ∫ _ in A, (1 - Real.exp (-(K * γ ^ p))) ∂μ := by
            refine setIntegral_mono_on (hf 0).integrableOn (integrable_const _).integrableOn hAm
              fun ω hω ↦ barrier_le_of_le hK0.le hp0.le (hN'pos ω) (hnonneg _ _) ?_
            rw [hN'A ω hω]
            exact (hstart ω hω).2.2
        _ = (1 - Real.exp (-(K * γ ^ p))) * μ.real A := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hUsum : ∀ k, ∑ i ∈ Finset.range k, μ.real (U i) ≤ ratio * μ.real A := by
      intro k
      have h3 := exit_estimate hSm hSanti hf hstep k
      have h4 : 0 ≤ ∫ ω in staysIn X a n N' A k, barrier K p (N' ω) (X (n + k) ω) ∂μ :=
        integral_nonneg fun ω ↦ hf0 k ω
      have h5 : (1 - Real.exp (-K)) * ∑ i ∈ Finset.range k, μ.real (U i) ≤
          ∑ i ∈ Finset.range k,
            (∫ ω in staysIn X a n N' A i \ staysIn X a n N' A (i + 1),
                barrier K p (N' ω) (X (n + (i + 1)) ω) ∂μ +
              1 * ∫ ω in staysIn X a n N' A i,
                Real.exp (-K) * (K * p) ^ 2 * B / 8 / N' ω ^ 2 ∂μ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h6 : 0 ≤ ∫ ω in staysIn X a n N' A i,
            Real.exp (-K) * (K * p) ^ 2 * B / 8 / N' ω ^ 2 ∂μ :=
          integral_nonneg fun ω ↦ by
            have := hN'pos ω
            positivity
        linarith [hUle i]
      have h7 : (1 - Real.exp (-K)) * ∑ i ∈ Finset.range k, μ.real (U i) ≤
          (1 - Real.exp (-(K * γ ^ p))) * μ.real A := by linarith
      rw [hratio, div_mul_eq_mul_div, le_div_iff₀ hden]
      linarith
    have hcover := measureReal_mono (μ := μ) (subset_union_staysIn hstart')
    have h8 := measureReal_iUnion_le_of_sum_le hUsum
    have h9 : μ.real (⋂ k, staysIn X a n N' A k) = 0 := by
      rw [measureReal_def, hzero, ENNReal.toReal_zero]
    have h10 : A ∩ exitsBelow X a n N' = A ∩ exitsBelow X a n N := by
      ext ω
      refine and_congr_right fun hω ↦ ?_
      simp only [exitsBelow, Set.mem_ofPred_eq, hN'A ω hω]
    rw [h10] at hcover
    have h11 := measureReal_union_le (μ := μ) (A ∩ exitsBelow X a n N)
      ((⋂ k, staysIn X a n N' A k) ∪ ⋃ k, U k)
    have h12 := measureReal_union_le (μ := μ) (⋂ k, staysIn X a n N' A k) (⋃ k, U k)
    linarith

end SpatioTemporalDrift
