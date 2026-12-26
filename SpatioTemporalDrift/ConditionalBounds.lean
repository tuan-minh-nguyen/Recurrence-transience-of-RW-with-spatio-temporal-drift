module

public import Mathlib.Data.Real.ENatENNReal
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.Probability.Process.Filtration
public import SpatioTemporalDrift.ConditionalStep
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Conditional expectations: comparison, limits and additive functionals

* `condExp_le_of_forall_setIntegral_le`: comparison of a conditional expectation with a measurable
  function on an event, through integrals over smaller events;
* `condExp_le_of_tendsto`: the bounded convergence theorem for upper bounds of conditional
  expectations;
* `add_mul_condExp_sum_le`: if `W_k + κ 𝟙_{S_k} ≤ 𝔼(W_{k+1} | 𝒢_k)` for every `k`, then
  `W_0 + κ 𝔼(∑_{k < n} 𝟙_{S_k} | 𝒢_0) ≤ 𝔼(W_n | 𝒢_0)`;
* `condExp_sum_indicator_le`: a bound for the conditional mean of `∑_{k < n} 𝟙_{S_k} f_k`;
* `ae_frequently_of_le_condExp`: repeated trials;
* `condLExp_natCast_le` and `ae_lt_top_of_condLExp_lt_top`: conditional means of random times. -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- If `∫_B f ≤ ∫_B g` for all `B ∈ m` contained in `S ∈ m`, and `g` is `m`-measurable, then
`𝔼(f | m) ≤ g` on `S`. -/
theorem condExp_le_of_forall_setIntegral_le [IsFiniteMeasure μ] (hm : m ≤ m0) {S : Set Ω}
    (hS : MeasurableSet[m] S) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : IntegrableOn g S μ)
    (hgm : StronglyMeasurable[m] g)
    (h : ∀ B, MeasurableSet[m] B → B ⊆ S → ∫ ω in B, f ω ∂μ ≤ ∫ ω in B, g ω ∂μ) :
    ∀ᵐ ω ∂μ, ω ∈ S → (μ[f | m]) ω ≤ g ω := by
  set e : Ω → ℝ := μ[f | m] with he
  have hem : StronglyMeasurable[m] e := stronglyMeasurable_condExp
  have hei : Integrable e μ := integrable_condExp
  have hB : MeasurableSet[m] (S ∩ {ω | g ω < e ω}) :=
    hS.inter (hgm.measurableSet_lt hem)
  have hgB : IntegrableOn g (S ∩ {ω | g ω < e ω}) μ := hg.mono_set Set.inter_subset_left
  have h1 : ∫ ω in S ∩ {ω | g ω < e ω}, (e ω - g ω) ∂μ ≤ 0 := by
    rw [integral_sub hei.integrableOn hgB, he, setIntegral_condExp hm hf hB]
    linarith [h _ hB Set.inter_subset_left]
  have h2 : μ (S ∩ {ω | g ω < e ω}) = 0 := by
    by_contra hne
    have hpos : 0 < ∫ ω in S ∩ {ω | g ω < e ω}, (e ω - g ω) ∂μ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · refine lt_of_lt_of_le (pos_iff_ne_zero.2 hne) (measure_mono fun ω hω ↦ ⟨?_, hω⟩)
        have : g ω < e ω := hω.2
        simp only [Function.mem_support]
        linarith
      · refine (ae_restrict_iff' (hm _ hB)).2 (Eventually.of_forall fun ω hω ↦ ?_)
        have : g ω < e ω := hω.2
        simp only [Pi.zero_apply]
        linarith
      · exact hei.integrableOn.sub hgB
    linarith
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with ω hω hωS
  by_contra! hlt
  exact hω ⟨hωS, hlt⟩

/-- If `f = g` on `S ∈ m` and `g` is `m`-measurable, then `𝔼(f | m) = g` on `S`. -/
theorem condExp_eq_of_eq_on [IsFiniteMeasure μ] (hm : m ≤ m0) {S : Set Ω}
    (hS : MeasurableSet[m] S) {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hgm : StronglyMeasurable[m] g) (hfg : ∀ ω ∈ S, f ω = g ω) :
    ∀ᵐ ω ∂μ, ω ∈ S → (μ[f | m]) ω = g ω := by
  have h1 : S.indicator f = S.indicator g := Set.indicator_congr hfg
  have h2 := condExp_indicator hf hS
  have h3 := condExp_indicator hg hS
  rw [h1] at h2
  filter_upwards [h2, h3] with ω hω2 hω3 hω
  rw [hω2, Set.indicator_of_mem hω, Set.indicator_of_mem hω,
    condExp_of_stronglyMeasurable hm hgm hg] at hω3
  exact hω3

/-- Bounded convergence for upper bounds of conditional expectations: if `f_n → F` almost surely
on `S`, the `f_n` are uniformly bounded, and `𝔼(f_n | m) ≤ g` on `S` for every `n`, then
`𝔼(F | m) ≤ g` on `S`. -/
theorem condExp_le_of_tendsto [IsFiniteMeasure μ] (hm : m ≤ m0) {S : Set Ω}
    (hS : MeasurableSet[m] S) {f : ℕ → Ω → ℝ} {F g : Ω → ℝ} {M : ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hF : Integrable F μ)
    (hbound : ∀ n, ∀ᵐ ω ∂μ, |f n ω| ≤ M)
    (hlim : ∀ᵐ ω ∂μ, ω ∈ S → Tendsto (fun n ↦ f n ω) atTop (𝓝 (F ω)))
    (hg : IntegrableOn g S μ) (hgm : StronglyMeasurable[m] g)
    (h : ∀ n, ∀ᵐ ω ∂μ, ω ∈ S → (μ[f n | m]) ω ≤ g ω) :
    ∀ᵐ ω ∂μ, ω ∈ S → (μ[F | m]) ω ≤ g ω := by
  refine condExp_le_of_forall_setIntegral_le hm hS hF hg hgm fun B hB hBS ↦ ?_
  have hBm := hm B hB
  have hfi : ∀ n, Integrable (f n) μ := fun n ↦ (integrable_const M).mono' (hf n) (hbound n)
  have h1 : Tendsto (fun n ↦ ∫ ω in B, f n ω ∂μ) atTop (𝓝 (∫ ω in B, F ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) (fun n ↦ (hf n).restrict)
      (integrable_const M) (fun n ↦ ae_restrict_of_ae (hbound n)) ?_
    rw [ae_restrict_iff' hBm]
    filter_upwards [hlim] with ω hω hωB using hω (hBS hωB)
  refine le_of_tendsto' h1 fun n ↦ ?_
  rw [← setIntegral_condExp hm (hfi n) hB]
  refine setIntegral_mono_on_ae integrable_condExp.integrableOn (hg.mono_set hBS) hBm ?_
  filter_upwards [h n] with ω hω hωB using hω (hBS hωB)

/-- If `W_k + κ 𝟙_{S_k} ≤ 𝔼(W_{k+1} | 𝒢_k)` for every `k`, then, by the tower property,
`W_0 + κ 𝔼(∑_{k < n} 𝟙_{S_k} | 𝒢_0) ≤ 𝔼(W_n | 𝒢_0)` for every `n`. -/
theorem add_mul_condExp_sum_le [IsFiniteMeasure μ] {𝒢 : Filtration ℕ m0} {W : ℕ → Ω → ℝ}
    {S : ℕ → Set Ω} (hS : ∀ k, MeasurableSet[𝒢 k] (S k)) (hW : ∀ k, Integrable (W k) μ)
    (hW0 : StronglyMeasurable[𝒢 0] (W 0)) {κ : ℝ}
    (h : ∀ k, ∀ᵐ ω ∂μ,
      W k ω + κ * (S k).indicator (fun _ ↦ (1 : ℝ)) ω ≤ (μ[W (k + 1) | 𝒢 k]) ω) (n : ℕ) :
    ∀ᵐ ω ∂μ, W 0 ω + κ * (μ[fun ω ↦ ∑ k ∈ Finset.range n,
      (S k).indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω ≤ (μ[W n | 𝒢 0]) ω := by
  have hSi : ∀ k, Integrable ((S k).indicator fun _ ↦ (1 : ℝ)) μ := fun k ↦
    (integrable_const _).indicator (𝒢.le k _ (hS k))
  induction n with
  | zero =>
    have h1 : μ[W 0 | 𝒢 0] = W 0 := condExp_of_stronglyMeasurable (𝒢.le 0) hW0 (hW 0)
    have h2 : (fun ω ↦ ∑ k ∈ Finset.range 0, (S k).indicator (fun _ ↦ (1 : ℝ)) ω) =
        fun _ : Ω ↦ (0 : ℝ) := by simp
    rw [h1, h2, condExp_const (𝒢.le 0)]
    simp
  | succ n ih =>
    have h1 := condExp_condExp_of_le (μ := μ) (f := W (n + 1)) (𝒢.mono (Nat.zero_le n)) (𝒢.le n)
    have h2 := condExp_mono (m := 𝒢 0) ((hW n).add ((hSi n).const_mul κ))
      (integrable_condExp (m := 𝒢 n) (f := W (n + 1))) (h n)
    have h3 := condExp_add (hW n) ((hSi n).const_mul κ) (𝒢 0)
    have h4 := condExp_smul (μ := μ) κ ((S n).indicator fun _ ↦ (1 : ℝ)) (𝒢 0)
    have hsum : Integrable (fun ω ↦ ∑ k ∈ Finset.range n,
        (S k).indicator (fun _ ↦ (1 : ℝ)) ω) μ := integrable_finsetSum _ fun k _ ↦ hSi k
    have h5 := condExp_add hsum (hSi n) (𝒢 0)
    have h6 : (fun ω ↦ ∑ k ∈ Finset.range (n + 1), (S k).indicator (fun _ ↦ (1 : ℝ)) ω) =
        (fun ω ↦ ∑ k ∈ Finset.range n, (S k).indicator (fun _ ↦ (1 : ℝ)) ω) +
          (S n).indicator fun _ ↦ (1 : ℝ) := by
      ext ω
      simp [Finset.sum_range_succ]
    rw [h6]
    filter_upwards [ih, h1, h2, h3, h4, h5] with ω hω hω1 hω2 hω3 hω4 hω5
    rw [← hω1, hω5]
    have hω4' : (μ[fun ω ↦ κ * (S n).indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω =
        κ * (μ[(S n).indicator (fun _ ↦ (1 : ℝ)) | 𝒢 0]) ω := hω4
    have hω2' : (μ[W n | 𝒢 0]) ω + (μ[fun ω ↦ κ * (S n).indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω ≤
        (μ[μ[W (n + 1) | 𝒢 n] | 𝒢 0]) ω := (hω3.symm.le).trans hω2
    rw [hω4'] at hω2'
    rw [Pi.add_apply, mul_add]
    linarith

/-- If `𝔼(f_k | 𝒢_k) ≤ ε` for every `k` and `S_k ∈ 𝒢_k`, then
`𝔼(∑_{k < n} 𝟙_{S_k} f_k | 𝒢_0) ≤ ε 𝔼(∑_{k < n} 𝟙_{S_k} | 𝒢_0)`. -/
theorem condExp_sum_indicator_le [IsFiniteMeasure μ] {𝒢 : Filtration ℕ m0} {S : ℕ → Set Ω}
    (hS : ∀ k, MeasurableSet[𝒢 k] (S k)) {f : ℕ → Ω → ℝ} (hf : ∀ k, Integrable (f k) μ) {ε : ℝ}
    (h : ∀ k, ∀ᵐ ω ∂μ, (μ[f k | 𝒢 k]) ω ≤ ε) (n : ℕ) :
    ∀ᵐ ω ∂μ, (μ[fun ω ↦ ∑ k ∈ Finset.range n, (S k).indicator (f k) ω | 𝒢 0]) ω ≤
      ε * (μ[fun ω ↦ ∑ k ∈ Finset.range n, (S k).indicator (fun _ ↦ (1 : ℝ)) ω | 𝒢 0]) ω := by
  have h1i : ∀ k, Integrable ((S k).indicator fun _ ↦ (1 : ℝ)) μ := fun k ↦
    (integrable_const _).indicator (𝒢.le k _ (hS k))
  have hfi : ∀ k, Integrable ((S k).indicator (f k)) μ := fun k ↦
    (hf k).indicator (𝒢.le k _ (hS k))
  -- each term is estimated by conditioning on `𝒢_k`
  have h1 : ∀ k, ∀ᵐ ω ∂μ, (μ[(S k).indicator (f k) | 𝒢 0]) ω ≤
      ε * (μ[(S k).indicator (fun _ ↦ (1 : ℝ)) | 𝒢 0]) ω := by
    intro k
    have h2 : μ[(S k).indicator (f k) | 𝒢 k] ≤ᵐ[μ]
        fun ω ↦ ε * (S k).indicator (fun _ ↦ (1 : ℝ)) ω := by
      filter_upwards [h k, condExp_indicator (hf k) (hS k)] with ω hω hω2
      rw [hω2]
      by_cases hωS : ω ∈ S k <;> simp [hωS, hω]
    have h3 := condExp_condExp_of_le (μ := μ) (f := (S k).indicator (f k))
      (𝒢.mono (Nat.zero_le k)) (𝒢.le k)
    have h4 := condExp_mono (m := 𝒢 0) integrable_condExp ((h1i k).const_mul ε) h2
    have h5 := condExp_smul (μ := μ) ε ((S k).indicator fun _ ↦ (1 : ℝ)) (𝒢 0)
    filter_upwards [h3, h4, h5] with ω hω3 hω4 hω5
    rw [← hω3]
    exact hω4.trans_eq hω5
  have hsum : ∀ g : ℕ → Ω → ℝ, (fun ω ↦ ∑ k ∈ Finset.range n, (S k).indicator (g k) ω) =
      ∑ k ∈ Finset.range n, (S k).indicator (g k) := by
    intro g
    ext ω
    simp
  have h2 := condExp_finsetSum (s := Finset.range n) (fun k _ ↦ hfi k) (𝒢 0)
  have h3 := condExp_finsetSum (s := Finset.range n) (fun k _ ↦ h1i k) (𝒢 0)
  rw [hsum f, hsum fun _ _ ↦ 1]
  filter_upwards [ae_all_iff.2 h1, h2, h3] with ω hω1 hω2 hω3
  rw [hω2, hω3, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ hω1 k

/-! ### Repeated trials -/

/-- If `ℙ(H | m) ≥ ν`, then `ℙ(B ∩ Hᶜ) ≤ (1 - ν) ℙ(B)` for every `B ∈ m`. -/
theorem measureReal_inter_compl_le [IsFiniteMeasure μ] (hm : m ≤ m0) {B H : Set Ω}
    (hB : MeasurableSet[m] B) (hH : MeasurableSet H) {ν : ℝ}
    (h : ∀ᵐ ω ∂μ, ν ≤ (μ[H.indicator (fun _ ↦ (1 : ℝ)) | m]) ω) :
    μ.real (B ∩ Hᶜ) ≤ (1 - ν) * μ.real B := by
  have hi : Integrable (H.indicator fun _ ↦ (1 : ℝ)) μ := (integrable_const _).indicator hH
  have h1 : ν * μ.real B ≤ μ.real (B ∩ H) := by
    calc ν * μ.real B = ∫ _ in B, ν ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in B, (μ[H.indicator (fun _ ↦ (1 : ℝ)) | m]) ω ∂μ :=
          setIntegral_mono_ae (integrable_const _).integrableOn integrable_condExp.integrableOn h
      _ = μ.real (B ∩ H) := by
          rw [setIntegral_condExp hm hi hB, setIntegral_indicator hH, setIntegral_const,
            smul_eq_mul, mul_one]
  have h2 := measureReal_inter_add_sdiff (μ := μ) (s := B) hH
  have h3 : B ∩ Hᶜ = B \ H := rfl
  rw [h3]
  linarith

/-- Repeated trials: if `H_i ∈ m_j` for `i < j` and `ℙ(H_j | m_j) ≥ ν > 0` for every `j`, then
`ℙ(⋂_{j = J}^{J + k} H_jᶜ) ≤ (1 - ν) ^ (k + 1)`, and hence almost surely infinitely many of the
events `H_j` occur. -/
theorem ae_frequently_of_le_condExp [IsProbabilityMeasure μ] {m : ℕ → MeasurableSpace Ω}
    (hm : ∀ j, m j ≤ m0) {H : ℕ → Set Ω} (hH : ∀ j, MeasurableSet (H j))
    (hHm : ∀ i j, i < j → MeasurableSet[m j] (H i)) {ν : ℝ} (hν : 0 < ν)
    (h : ∀ j, ∀ᵐ ω ∂μ, ν ≤ (μ[(H j).indicator (fun _ ↦ (1 : ℝ)) | m j]) ω) :
    ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, ω ∈ H j := by
  have hν1 : ν ≤ 1 := by
    have h1 := measureReal_inter_compl_le (hm 0) MeasurableSet.univ (hH 0) (h 0)
    have h2 : 0 ≤ μ.real (Set.univ ∩ (H 0)ᶜ) := measureReal_nonneg
    rw [probReal_univ] at h1
    linarith
  have h1 : ∀ J k, μ.real (⋂ i ∈ Finset.range k, (H (J + i))ᶜ) ≤ (1 - ν) ^ k := by
    intro J k
    induction k with
    | zero => simp
    | succ k ih =>
      have hB : MeasurableSet[m (J + k)] (⋂ i ∈ Finset.range k, (H (J + i))ᶜ) :=
        MeasurableSet.biInter (Set.to_countable _) fun i hi ↦
          (hHm _ _ (by have := Finset.mem_range.1 hi; omega)).compl
      have h2 : (⋂ i ∈ Finset.range (k + 1), (H (J + i))ᶜ) =
          (⋂ i ∈ Finset.range k, (H (J + i))ᶜ) ∩ (H (J + k))ᶜ := by
        rw [Finset.range_add_one, Finset.set_biInter_insert, Set.inter_comm]
      rw [h2, pow_succ, mul_comm]
      exact (measureReal_inter_compl_le (hm _) hB (hH _) (h _)).trans
        (mul_le_mul_of_nonneg_left ih (by linarith))
  have h2 : ∀ J, ∀ᵐ ω ∂μ, ∃ i, ω ∈ H (J + i) := by
    intro J
    have h3 : μ.real (⋂ i, (H (J + i))ᶜ) = 0 := by
      refine le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by linarith : 0 ≤ 1 - ν) (by linarith)) fun k ↦ ?_) measureReal_nonneg
      refine (measureReal_mono ?_ (measure_ne_top μ _)).trans (h1 J k)
      exact Set.subset_iInter₂ fun i _ ↦ Set.iInter_subset _ i
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      ((measureReal_eq_zero_iff (measure_ne_top μ _)).1 h3)] with ω hω
    simpa using hω
  filter_upwards [ae_all_iff.2 h2] with ω hω
  rw [frequently_atTop]
  intro J
  obtain ⟨i, hi⟩ := hω J
  exact ⟨J + i, Nat.le_add_right J i, hi⟩

/-! ### Random times -/

/-- `∑_{k < n} 𝟙{k < τ} = n ∧ τ`. -/
theorem sum_indicator_lt_eq (τ : Ω → ℕ∞) (n : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.range n, {ω | (k : ℕ∞) < τ ω}.indicator (fun _ ↦ (1 : ℝ)) ω =
      ((min (n : ℕ∞) (τ ω)).toNat : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : (n : ℕ∞) < τ ω
    · have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ τ ω := by
        push_cast
        exact Order.add_one_le_of_lt h
      have h2 : ω ∈ {ω | (n : ℕ∞) < τ ω} := h
      rw [min_eq_left h.le, min_eq_left h1, Set.indicator_of_mem h2, ENat.toNat_natCast,
        ENat.toNat_natCast]
      push_cast
      rfl
    · have h1 : τ ω ≤ n := not_lt.1 h
      have h2 : τ ω ≤ ((n + 1 : ℕ) : ℕ∞) := h1.trans (by exact_mod_cast Nat.le_succ n)
      have h3 : ω ∉ {ω | (n : ℕ∞) < τ ω} := h
      rw [min_eq_right h1, min_eq_right h2, Set.indicator_of_notMem h3, add_zero]

/-- `n ∧ (σ + τ) ≤ n ∧ σ + n ∧ τ`. -/
theorem sum_indicator_lt_add_le (σ τ ρ : Ω → ℕ∞) {ω : Ω} (h : ρ ω = σ ω + τ ω) (n : ℕ) :
    ∑ k ∈ Finset.range n, {ω | (k : ℕ∞) < ρ ω}.indicator (fun _ ↦ (1 : ℝ)) ω ≤
      ∑ k ∈ Finset.range n, {ω | (k : ℕ∞) < σ ω}.indicator (fun _ ↦ (1 : ℝ)) ω +
        ∑ k ∈ Finset.range n, {ω | (k : ℕ∞) < τ ω}.indicator (fun _ ↦ (1 : ℝ)) ω := by
  rw [sum_indicator_lt_eq, sum_indicator_lt_eq, sum_indicator_lt_eq, h]
  cases hσ : σ ω with
  | top => simp
  | coe i =>
    cases hτ : τ ω with
    | top => simp
    | coe j =>
      have h1 : ((i : ℕ∞) + (j : ℕ∞)) = ((i + j : ℕ) : ℕ∞) := by push_cast; rfl
      have h2 : ∀ u v : ℕ, (min (u : ℕ∞) (v : ℕ∞)).toNat = min u v := by
        intro u v
        have h3 : min (u : ℕ∞) (v : ℕ∞) = ((min u v : ℕ) : ℕ∞) := rfl
        rw [h3, ENat.toNat_natCast]
      rw [h1, h2, h2, h2]
      have h3 : min n (i + j) ≤ min n i + min n j := by omega
      exact_mod_cast h3

/-- `τ = ∑_k 𝟙{k < τ}` in `[0, ∞]`. -/
theorem natCast_eq_tsum_indicator (τ : Ω → ℕ∞) :
    (fun ω ↦ (τ ω : ℝ≥0∞)) = ∑' k : ℕ, fun ω ↦
      ENNReal.ofReal ({ω | (k : ℕ∞) < τ ω}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
  ext ω
  rw [ENNReal.tsum_apply]
  have h1 : ∀ k : ℕ, ENNReal.ofReal ({ω | (k : ℕ∞) < τ ω}.indicator (fun _ ↦ (1 : ℝ)) ω) =
      if (k : ℕ∞) < τ ω then 1 else 0 := by
    intro k
    by_cases h : (k : ℕ∞) < τ ω <;> simp [h]
  simp_rw [h1]
  cases h : τ ω with
  | top => simp
  | coe n =>
    have h2 : ∀ k : ℕ, (if (k : ℕ∞) < (n : ℕ∞) then (1 : ℝ≥0∞) else 0) =
        if k ∈ Finset.range n then 1 else 0 := by
      intro k
      simp
    simp_rw [h2]
    rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ if_neg hk,
      Finset.sum_congr rfl fun k hk ↦ if_pos hk]
    simp

/-- Conditional monotone convergence for a random time: if `𝔼(n ∧ τ | m) ≤ K` on `S` for every `n`,
then `𝔼(τ | m) ≤ K` on `S`. -/
theorem condLExp_natCast_le [IsFiniteMeasure μ] {τ : Ω → ℕ∞}
    (hτ : ∀ k : ℕ, MeasurableSet {ω | (k : ℕ∞) < τ ω}) {S : Set Ω} {K : Ω → ℝ}
    (h : ∀ n, ∀ᵐ ω ∂μ, ω ∈ S → (μ[fun ω ↦ ∑ k ∈ Finset.range n,
      {ω | (k : ℕ∞) < τ ω}.indicator (fun _ ↦ (1 : ℝ)) ω | m]) ω ≤ K ω) :
    ∀ᵐ ω ∂μ, ω ∈ S → (μ⁻[fun ω ↦ (τ ω : ℝ≥0∞) | m]) ω ≤ ENNReal.ofReal (K ω) := by
  have hi : ∀ k : ℕ, Integrable ({ω | (k : ℕ∞) < τ ω}.indicator fun _ ↦ (1 : ℝ)) μ := fun k ↦
    (integrable_const _).indicator (hτ k)
  have h1 := condLExp_tsum (P := μ) m (X := fun (k : ℕ) ω ↦
    ENNReal.ofReal ({ω | (k : ℕ∞) < τ ω}.indicator (fun _ ↦ (1 : ℝ)) ω))
    fun k ↦ (hi k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [← natCast_eq_tsum_indicator] at h1
  have h2 : ∀ᵐ ω ∂μ, ∀ k : ℕ, (μ⁻[fun ω ↦
      ENNReal.ofReal ({ω | (k : ℕ∞) < τ ω}.indicator (fun _ ↦ (1 : ℝ)) ω) | m]) ω =
        ENNReal.ofReal ((μ[{ω | (k : ℕ∞) < τ ω}.indicator (fun _ ↦ (1 : ℝ)) | m]) ω) :=
    ae_all_iff.2 fun k ↦ (condLExp_ofReal m (hi k)
      (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))
  have h3 : ∀ᵐ ω ∂μ, ∀ n : ℕ, (μ[fun ω ↦ ∑ k ∈ Finset.range n,
      {ω | (k : ℕ∞) < τ ω}.indicator (fun _ ↦ (1 : ℝ)) ω | m]) ω =
        ∑ k ∈ Finset.range n, (μ[{ω | (k : ℕ∞) < τ ω}.indicator (fun _ ↦ (1 : ℝ)) | m]) ω := by
    refine ae_all_iff.2 fun n ↦ ?_
    have h4 := condExp_finsetSum (s := Finset.range n)
      (f := fun (k : ℕ) ↦ {ω | (k : ℕ∞) < τ ω}.indicator fun _ ↦ (1 : ℝ)) (fun k _ ↦ hi k) m
    have h5 : (fun ω ↦ ∑ k ∈ Finset.range n,
        {ω | (k : ℕ∞) < τ ω}.indicator (fun _ ↦ (1 : ℝ)) ω) =
        ∑ k ∈ Finset.range n, {ω | (k : ℕ∞) < τ ω}.indicator fun _ ↦ (1 : ℝ) := by
      ext ω
      simp
    rw [h5]
    filter_upwards [h4] with ω hω
    rw [hω, Finset.sum_apply]
  have h6 : ∀ᵐ ω ∂μ, ∀ k : ℕ,
      0 ≤ (μ[{ω | (k : ℕ∞) < τ ω}.indicator (fun _ ↦ (1 : ℝ)) | m]) ω :=
    ae_all_iff.2 fun k ↦ condExp_nonneg
      (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  filter_upwards [h1, h2, h3, h6, ae_all_iff.2 h] with ω hω1 hω2 hω3 hω6 hω hωS
  rw [hω1, ENNReal.tsum_apply]
  refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
  simp_rw [hω2]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hω6 k, ← hω3 n]
  exact ENNReal.ofReal_le_ofReal (hω n hωS)

/-- `[0, ∞]`-valued conditional expectations given `m` of functions that agree on an event `S ∈ m`
agree almost surely on `S`. -/
theorem condLExp_congr_on [IsFiniteMeasure μ] (hm : m ≤ m0) {S : Set Ω} (hS : MeasurableSet[m] S)
    {f g : Ω → ℝ≥0∞} (h : ∀ ω ∈ S, f ω = g ω) :
    ∀ᵐ ω ∂μ, ω ∈ S → (μ⁻[f | m]) ω = (μ⁻[g | m]) ω := by
  classical
  have hY : Measurable[m] (S.piecewise (μ⁻[f | m]) (μ⁻[g | m])) :=
    Measurable.piecewise hS (measurable_condLExp m μ f) (measurable_condLExp m μ g)
  have h1 : S.piecewise (μ⁻[f | m]) (μ⁻[g | m]) =ᵐ[μ] μ⁻[g | m] := by
    refine ae_eq_condLExp hm μ g hY fun B hB ↦ ?_
    have hBm := hm B hB
    have hSm := hm S hS
    have h2 : ∀ F : Ω → ℝ≥0∞, ∫⁻ ω in B, F ω ∂μ =
        ∫⁻ ω in B ∩ S, F ω ∂μ + ∫⁻ ω in B \ S, F ω ∂μ := fun F ↦
      (lintegral_inter_add_sdiff F B hSm).symm
    rw [h2, h2 g]
    congr 1
    · calc ∫⁻ ω in B ∩ S, S.piecewise (μ⁻[f | m]) (μ⁻[g | m]) ω ∂μ
          = ∫⁻ ω in B ∩ S, (μ⁻[f | m]) ω ∂μ :=
            setLIntegral_congr_fun (hBm.inter hSm) fun ω hω ↦ Set.piecewise_eq_of_mem _ _ _ hω.2
        _ = ∫⁻ ω in B ∩ S, f ω ∂μ := setLIntegral_condLExp hm μ f (hB.inter hS)
        _ = ∫⁻ ω in B ∩ S, g ω ∂μ :=
            setLIntegral_congr_fun (hBm.inter hSm) fun ω hω ↦ h ω hω.2
    · calc ∫⁻ ω in B \ S, S.piecewise (μ⁻[f | m]) (μ⁻[g | m]) ω ∂μ
          = ∫⁻ ω in B \ S, (μ⁻[g | m]) ω ∂μ :=
            setLIntegral_congr_fun (hBm.diff hSm) fun ω hω ↦
              Set.piecewise_eq_of_notMem _ _ _ hω.2
        _ = ∫⁻ ω in B \ S, g ω ∂μ := setLIntegral_condLExp hm μ g (hB.diff hS)
  filter_upwards [h1] with ω hω hωS
  rwa [Set.piecewise_eq_of_mem _ _ _ hωS] at hω

/-- A random time with a finite conditional mean is almost surely finite. -/
theorem ae_lt_top_of_condLExp_lt_top [IsFiniteMeasure μ] (hm : m ≤ m0) {τ : Ω → ℕ∞}
    (hτ : Measurable τ) {S : Set Ω} (hS : MeasurableSet[m] S)
    (h : ∀ᵐ ω ∂μ, ω ∈ S → (μ⁻[fun ω ↦ (τ ω : ℝ≥0∞) | m]) ω < ⊤) :
    ∀ᵐ ω ∂μ, ω ∈ S → τ ω < ⊤ := by
  have hem := measurable_condLExp m μ fun ω ↦ (τ ω : ℝ≥0∞)
  have hτm : Measurable fun ω ↦ (τ ω : ℝ≥0∞) := measurable_from_top.comp hτ
  have h1 : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      ω ∈ S ∩ {ω | (μ⁻[fun ω ↦ (τ ω : ℝ≥0∞) | m]) ω ≤ n} → τ ω < ⊤ := by
    intro n
    have hB : MeasurableSet[m] (S ∩ {ω | (μ⁻[fun ω ↦ (τ ω : ℝ≥0∞) | m]) ω ≤ n}) :=
      hS.inter (hem measurableSet_Iic)
    have h2 : ∫⁻ ω in S ∩ {ω | (μ⁻[fun ω ↦ (τ ω : ℝ≥0∞) | m]) ω ≤ n}, (τ ω : ℝ≥0∞) ∂μ ≠ ⊤ := by
      rw [← setLIntegral_condLExp hm μ _ hB]
      refine ne_top_of_le_ne_top (b := ∫⁻ _ in S ∩ _, (n : ℝ≥0∞) ∂μ) ?_
        (setLIntegral_mono measurable_const fun ω hω ↦ hω.2)
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_ne_top μ _)
    have h3 := ae_lt_top hτm h2
    rw [ae_restrict_iff' (hm _ hB)] at h3
    filter_upwards [h3] with ω hω hωB
    have h4 := hω hωB
    simpa using h4
  filter_upwards [ae_all_iff.2 h1, h] with ω hω hω2 hωS
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hω2 hωS).ne
  exact hω n ⟨hωS, hn.le⟩

end SpatioTemporalDrift
