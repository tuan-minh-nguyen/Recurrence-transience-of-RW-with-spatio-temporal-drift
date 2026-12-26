module

public import SpatioTemporalDrift.Transience.EscapeStages

/-! # Lemma 3.2: escape to infinity

`exists_escape` is **Lemma 3.2**: if `X_s ≥ R (1 + s) ^ (β / (1 + α))` at a stopping time `s ≥ t₀`,
then the process tends to infinity with conditional probability at least `1 / 2` given `ℱ_s`.

* `stage_path`: along a path in `E_{k-1}` the times `S_i` are finite and strictly increasing, and
  the levels `x_i` at least double, see (34);
* `condExp_failure_stage_le`: `ℙ(E_{k-1} ∖ E_k | ℱ_{S_k}) ≤ 4 K₀ H_k / x_k²`, see (35) and (36);
* `tendsto_of_mem_stageEvent`: `X_t → ∞` on `⋂_k E_k`. -/

public section

open Filter MeasureTheory
open scoped ProbabilityTheory Topology

namespace SpatioTemporalDrift

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  {X : ℕ → Ω → ℝ} {a B K₀ α β κ ρ R : ℝ} {L : ℝ → ℝ} {s : Ω → ℕ∞}

/-- The event `{s < ∞, X_s ≥ R (1 + s) ^ (β / (1 + α))}`. -/
@[expose] def escapeEvent (X : ℕ → Ω → ℝ) (α β R : ℝ) (s : Ω → ℕ∞) : Set Ω :=
  {ω | ∃ n : ℕ, s ω = n ∧ R * (1 + (n : ℝ)) ^ (β / (1 + α)) ≤ X n ω}

theorem measurableSet_escapeEvent (hX : Adapted ℱ X) (α β R : ℝ) (hs : IsStoppingTime ℱ s) :
    MeasurableSet[hs.measurableSpace] (escapeEvent X α β R s) := by
  have h1 : escapeEvent X α β R s = {ω | s ω < ⊤} ∩
      {ω | R * (1 + ((s ω).toNat : ℝ)) ^ (β / (1 + α)) ≤ valueAt X s ω} := by
    ext ω
    constructor
    · rintro ⟨n, hn, h⟩
      refine ⟨by rw [Set.mem_ofPred_eq, hn]; exact ENat.natCast_lt_top n, ?_⟩
      rw [Set.mem_ofPred_eq, valueAt_of_eq X hn, hn, ENat.toNat_natCast]
      exact h
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt h1)
      rw [Set.mem_ofPred_eq, valueAt_of_eq X hn.symm, ← hn, ENat.toNat_natCast] at h2
      exact ⟨n, hn.symm, h2⟩
  have hsm := measurable_self_of_isStoppingTime hs
  have h2 : Measurable[hs.measurableSpace] fun ω ↦ R * (1 + ((s ω).toNat : ℝ)) ^ (β / (1 + α)) :=
    (measurable_of_countable fun n : ℕ∞ ↦ R * (1 + (n.toNat : ℝ)) ^ (β / (1 + α))).comp hsm
  rw [h1]
  exact (hsm (MeasurableSet.of_discrete (s := Set.Iio ⊤))).inter
    (measurableSet_le h2 (measurable_valueAt hs hX))

section Pathwise

variable {k : ℕ} {ω : Ω}

/-- Along a path in `E_{k-1}`, the times `S_0 < S_1 < ⋯ < S_k` are finite with
`S_{i+1} ≤ S_i + H_i`, and the levels satisfy `x_{i+1} ≥ 2 x_i`, which is (34). -/
theorem stage_path (hα : -1 < α) (hβ : 0 ≤ β) (hβ1 : β < 1) (hR : 1 ≤ R)
    (hω : ω ∈ stageEvent X α β κ s (escapeEvent X α β R s) k) :
    ∃ n : ℕ → ℕ, (∀ i ≤ k, stageTime X α β κ s (escapeEvent X α β R s) i ω = n i) ∧
      R * (1 + (n 0 : ℝ)) ^ (β / (1 + α)) ≤ X (n 0) ω ∧
      (∀ i < k, 2 * X (n i) ω ≤ X (n (i + 1)) ω) ∧
      (∀ i < k, n i < n (i + 1)) ∧
      ∀ i < k, n (i + 1) ≤ n i + horizon β (n i) (κ * X (n i) ω ^ (1 - α)) := by
  set E := escapeEvent X α β R s with hE
  refine ⟨fun i ↦ (stageTime X α β κ s E i ω).toNat, ?_⟩
  obtain ⟨n₀, hn₀, hn₀'⟩ := stageEvent_anti (Nat.zero_le k) hω
  have h0 : stageTime X α β κ s E 0 ω = n₀ := hn₀
  have h1α : 0 < 1 + α := by linarith
  have hX0 : 0 < X n₀ ω := by
    refine lt_of_lt_of_le ?_ hn₀'
    positivity
  -- one stage
  have hstep : ∀ i < k, ∀ n : ℕ, stageTime X α β κ s E i ω = n → 0 < X n ω →
      ∃ n' : ℕ, stageTime X α β κ s E (i + 1) ω = n' ∧ n < n' ∧
        n' ≤ n + horizon β n (κ * X n ω ^ (1 - α)) ∧ 2 * X n ω ≤ X n' ω := by
    intro i hi n hn hXn
    have hωi := stageEvent_anti hi.le hω
    obtain ⟨n', hn', h2, h3⟩ := exists_stageEnd_eq (κ := κ) (α := α) hβ hβ1 hn hXn
    have h4 : stageTime X α β κ s E (i + 1) ω = n' := by rw [stageTime_succ_of_mem hωi, hn']
    have h5 := (mem_stageEvent_succ.1 (stageEvent_anti (Nat.succ_le_of_lt hi) hω)).2
    rw [valueAt_of_eq X hn, valueAt_of_eq X h4] at h5
    exact ⟨n', h4, h2, h3, h5⟩
  have hfin : ∀ i ≤ k, ∃ n : ℕ, stageTime X α β κ s E i ω = n ∧ 0 < X n ω := by
    intro i hi
    induction i with
    | zero => exact ⟨n₀, h0, hX0⟩
    | succ i ih =>
      obtain ⟨n, hn, hXn⟩ := ih (by omega)
      obtain ⟨n', hn', -, -, h2⟩ := hstep i (by omega) n hn hXn
      exact ⟨n', hn', by linarith⟩
  have hval : ∀ i ≤ k, stageTime X α β κ s E i ω =
      ((stageTime X α β κ s E i ω).toNat : ℕ∞) := by
    intro i hi
    obtain ⟨n, hn, -⟩ := hfin i hi
    rw [hn, ENat.toNat_natCast]
  have hall : ∀ i < k, (stageTime X α β κ s E i ω).toNat < (stageTime X α β κ s E (i + 1) ω).toNat ∧
      (stageTime X α β κ s E (i + 1) ω).toNat ≤ (stageTime X α β κ s E i ω).toNat +
        horizon β (stageTime X α β κ s E i ω).toNat
          (κ * X (stageTime X α β κ s E i ω).toNat ω ^ (1 - α)) ∧
      2 * X (stageTime X α β κ s E i ω).toNat ω ≤
        X (stageTime X α β κ s E (i + 1) ω).toNat ω := by
    intro i hi
    obtain ⟨n, hn, hXn⟩ := hfin i hi.le
    obtain ⟨n', hn', h2, h3, h4⟩ := hstep i hi n hn hXn
    rw [hn, hn', ENat.toNat_natCast, ENat.toNat_natCast]
    exact ⟨h2, h3, h4⟩
  refine ⟨hval, ?_, fun i hi ↦ (hall i hi).2.2, fun i hi ↦ (hall i hi).1,
    fun i hi ↦ (hall i hi).2.1⟩
  simp only [h0, ENat.toNat_natCast]
  exact hn₀'

/-- `X_t → ∞` on `⋂_k E_k`. -/
theorem tendsto_of_mem_stageEvent (hα : -1 < α) (hβ : 0 ≤ β) (hβ1 : β < 1) (hR : 1 ≤ R)
    (hω : ∀ k, ω ∈ stageEvent X α β κ s (escapeEvent X α β R s) k) :
    Tendsto (fun t ↦ X t ω) atTop atTop := by
  set E := escapeEvent X α β R s with hE
  have h1α : 0 < 1 + α := by linarith
  set n : ℕ → ℕ := fun i ↦ (stageTime X α β κ s E i ω).toNat with hn
  have hpath : ∀ k, stageTime X α β κ s E k ω = n k ∧ n k < n (k + 1) ∧
      2 ^ k ≤ X (n k) ω := by
    intro k
    obtain ⟨n', h1, h2, h3, h4, -⟩ := stage_path hα hβ hβ1 hR (hω (k + 1))
    have h5 : ∀ i ≤ k + 1, n i = n' i := by
      intro i hi
      have h6 : stageTime X α β κ s E i ω = n' i := h1 i hi
      simp only [hn, h6, ENat.toNat_natCast]
    have h6 : 1 ≤ X (n' 0) ω := by
      refine le_trans ?_ h2
      have : 1 ≤ (1 + (n' 0 : ℝ)) ^ (β / (1 + α)) :=
        Real.one_le_rpow (by linarith [(Nat.cast_nonneg (n' 0) : (0 : ℝ) ≤ n' 0)]) (by positivity)
      nlinarith
    have h7 := two_pow_mul_le (v := fun i ↦ X (n' i) ω) (k := k + 1) h3 k (by omega)
    refine ⟨by rw [h5 k (by omega)]; exact h1 k (by omega), ?_, ?_⟩
    · rw [h5 k (by omega), h5 (k + 1) le_rfl]
      exact h4 k (by omega)
    · rw [h5 k (by omega)]
      have : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
  have hmono : StrictMono n := strictMono_nat_of_lt_succ fun k ↦ (hpath k).2.1
  -- after the time `S_k` the process stays above `2 ^ k / 2`
  have hlow : ∀ k d t : ℕ, n k ≤ t → t < n (k + d) → (2 : ℝ) ^ k / 2 ≤ X t ω := by
    intro k d
    induction d with
    | zero => exact fun t h1 h2 ↦ absurd h2 (not_lt.2 h1)
    | succ d ih =>
      intro t h1 h2
      by_cases h3 : t < n (k + d)
      · exact ih t h1 h3
      · have h4 : (t : ℕ∞) < stageEnd X α β κ (stageTime X α β κ s E (k + d)) ω := by
          rw [← stageTime_succ_of_mem (hω (k + d)), (hpath (k + d + 1)).1]
          exact_mod_cast h2
        have h5 := (lt_of_lt_stageEnd (hpath (k + d)).1 (not_lt.1 h3) h4).1
        have h6 := (hpath (k + d)).2.2
        have h7 : (2 : ℝ) ^ k ≤ 2 ^ (k + d) := pow_le_pow_right₀ one_le_two (Nat.le_add_right k d)
        linarith
  refine tendsto_atTop.2 fun M ↦ ?_
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * M) (one_lt_two : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop (n k)] with t ht
  have h1 : t < n (k + (t + 1)) := by
    have := hmono.id_le (k + (t + 1))
    simp only [id] at this
    omega
  linarith [hlow k (t + 1) t ht h1]

end Pathwise

/-- The lower bound (35) for the drift: if `v / 2 < y < 2 v`, then
`y ^ α / t ^ β ≥ 2 ^ (-|α|) v ^ α (1 + t) ^ (-β)`. -/
theorem escape_drift_le {v y t : ℝ} (hβ : 0 ≤ β) (hv : 0 < v) (ht : 0 < t) (hy1 : v / 2 < y)
    (hy2 : y < 2 * v) : 2 ^ (-|α|) * v ^ α * (1 + t) ^ (-β) ≤ y ^ α / t ^ β := by
  have hy : 0 < y := by linarith
  have h1 : 2 ^ (-|α|) * v ^ α ≤ y ^ α := by
    rcases le_total 0 α with h | h
    · rw [abs_of_nonneg h, Real.rpow_neg two_pos.le, inv_mul_eq_div,
        ← Real.div_rpow hv.le two_pos.le]
      exact Real.rpow_le_rpow (by positivity) hy1.le h
    · rw [abs_of_nonpos h, neg_neg, ← Real.mul_rpow two_pos.le hv.le]
      exact Real.rpow_le_rpow_of_nonpos hy hy2.le h
  have h2 : (1 + t) ^ (-β) ≤ t ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith)
  rw [div_eq_mul_inv, ← Real.rpow_neg ht.le]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- The estimate (36) for the stage that begins at `S = S_k`. On an event `E ∈ ℱ_S` on which `S` is
finite and `x_k = X_S ≥ 2 a`, `x_k ≥ 1`, the conditional probability of `{X_{S_{k+1}} < 2 x_k}`
given `ℱ_S` is at most `4 K₀ H_k / x_k²`. -/
theorem condExp_failure_stage_le [IsProbabilityMeasure μ] (hb : HasMomentBounds μ ℱ X a B K₀ L)
    (ha : 0 < a) (hβ : 0 ≤ β) (hβ1 : β < 1) (hρ : 0 < ρ) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (hdrift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω →
      ρ * (X t ω ^ α / (t : ℝ) ^ β) ≤ (μ[increment X t | ℱ t]) ω)
    (hκ : κ = ρ⁻¹ * 2 ^ (|α| + 2)) {S : Ω → ℕ∞} (hS : IsStoppingTime ℱ S)
    (hSt₀ : ∀ᵐ ω ∂μ, (t₀ : ℕ∞) ≤ S ω) {E : Set Ω} (hE : MeasurableSet[hS.measurableSpace] E)
    (hE1 : ∀ ω ∈ E, 1 ≤ valueAt X S ω ∧ 2 * a ≤ valueAt X S ω) :
    ∀ᵐ ω ∂μ, ω ∈ E →
      (μ⟦{ω | valueAt X (stageEnd X α β κ S) ω < 2 * valueAt X S ω} | hS.measurableSpace⟧) ω ≤
        4 * K₀ * stageHorizon X α β κ S ω / valueAt X S ω ^ 2 := by
  have hbS := hb.shift ha hS
  have hH := measurable_stageHorizon hb.adapted α κ hβ hβ1 hS
  -- the lower bound `d_ℓ` for the drift
  have h1 := hbS.condExp_failure_le (E := E) (H := stageHorizon X α β κ S)
    (d := fun ℓ ω ↦ ρ * (2 ^ (-|α|) * valueAt X S ω ^ α *
      (1 + (((S ω).toNat + ℓ : ℕ) : ℝ)) ^ (-β)))
    (by rwa [shiftFiltration_zero]) (fun ω hω ↦ by rw [shift_zero]; exact (hE1 ω hω).1)
    (by rwa [shiftFiltration_zero]) (fun ω hω ℓ ↦ by
      have := (hE1 ω hω).1
      positivity) (fun ℓ ↦ ?_) fun ω hω ↦ ?_
  · -- the events agree
    have h2 : {ω | valueAt (shift X S) (escapeIndex (shift X S) (stageHorizon X α β κ S)) ω <
        2 * shift X S 0 ω} =
        {ω | valueAt X (stageEnd X α β κ S) ω < 2 * valueAt X S ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [shift_zero, valueAt_shift, valueAt_congr X (s := stageEnd X α β κ S) (σ := fun ω ↦
        S ω + escapeIndex (shift X S) (stageHorizon X α β κ S) ω) (stageEnd_eq_add X α β κ S ω)]
    rw [h2, shift_zero, shiftFiltration_zero] at h1
    exact h1
  · -- the drift condition (2) before the end of the stage, see (35)
    have h2 : ∀ᵐ ω ∂μ, ∀ t : ℕ, t₀ ≤ t → a ≤ X t ω →
        ρ * (X t ω ^ α / (t : ℝ) ^ β) ≤ (μ[increment X t | ℱ t]) ω := by
      refine ae_all_iff.2 fun t ↦ ?_
      by_cases ht : t₀ ≤ t
      · filter_upwards [hdrift t ht] with ω hω _ using hω
      · exact Eventually.of_forall fun ω h ↦ absurd h ht
    filter_upwards [hb.condExp_increment_shift hS ℓ, h2, hSt₀] with ω hω1 hω2 h7 hωE hℓ
    obtain ⟨h3, h4⟩ := hE1 ω hωE
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (lt_top_of_valueAt_pos (by linarith :
      0 < valueAt X S ω)).ne
    have h5 := mem_of_lt_escapeIndex hℓ
    rw [shift_zero, shift_of_eq X hn.symm] at h5
    have h6 : t₀ ≤ n + ℓ := by
      rw [← hn] at h7
      exact (by exact_mod_cast h7 : t₀ ≤ n).trans (Nat.le_add_right n ℓ)
    have h8 : (0 : ℝ) < ((n + ℓ : ℕ) : ℝ) := by exact_mod_cast ht₀.trans h6
    rw [hω1, shift_of_eq _ hn.symm, ← hn, ENat.toNat_natCast]
    refine le_trans ?_ (hω2 (n + ℓ) h6 (by linarith [h5.1]))
    exact mul_le_mul_of_nonneg_left (escape_drift_le hβ (by linarith) h8 h5.1 h5.2.1) hρ.le
  · -- the accumulated drift is at least `4 x_k`
    have h3 := (hE1 ω hω).1
    have hv : 0 < valueAt X S ω := by linarith
    rw [shift_zero]
    have h4 := (horizon_mem hβ hβ1 (S ω).toNat (κ * valueAt X S ω ^ (1 - α))).2
    have h5 : ∑ ℓ ∈ Finset.range (stageHorizon X α β κ S ω),
        ρ * (2 ^ (-|α|) * valueAt X S ω ^ α * (1 + (((S ω).toNat + ℓ : ℕ) : ℝ)) ^ (-β)) =
        ρ * (2 ^ (-|α|) * valueAt X S ω ^ α) *
          powSum β (S ω).toNat (horizon β (S ω).toNat (κ * valueAt X S ω ^ (1 - α))) := by
      unfold powSum stageHorizon
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      push_cast
      ring_nf
    rw [h5]
    calc 4 * valueAt X S ω
        = ρ * (2 ^ (-|α|) * valueAt X S ω ^ α) * (κ * valueAt X S ω ^ (1 - α)) := by
          have h6 : valueAt X S ω ^ α * valueAt X S ω ^ (1 - α) = valueAt X S ω := by
            rw [← Real.rpow_add hv, add_sub_cancel, Real.rpow_one]
          have h7 : (2 : ℝ) ^ (-|α|) * 2 ^ (|α| + 2) = 4 := by
            rw [← Real.rpow_add two_pos, neg_add_cancel_left]
            norm_num
          calc 4 * valueAt X S ω = (ρ * ρ⁻¹) * ((2 : ℝ) ^ (-|α|) * 2 ^ (|α| + 2)) *
                (valueAt X S ω ^ α * valueAt X S ω ^ (1 - α)) := by
                rw [h6, h7, mul_inv_cancel₀ hρ.ne', one_mul]
            _ = _ := by rw [hκ]; ring
      _ ≤ _ := by gcongr

/-- **Lemma 3.2.** Let `α ∈ (-1, 1)` and `0 ≤ β < (α + 1) / 2`, and suppose that (H1) and (2) hold.
There is a deterministic constant `R` such that, for every stopping time `s` with `s ≥ t₀` almost
surely, `ℙ(X_t → ∞ | ℱ_s) ≥ 1 / 2` almost surely on
`{s < ∞, X_s ≥ R (1 + s) ^ (β / (1 + α))}`. -/
theorem exists_escape [IsProbabilityMeasure μ] (hX : Adapted ℱ X) (hnonneg : ∀ t ω, 0 ≤ X t ω)
    (ha : 0 < a) (h1 : HypothesisH1 μ ℱ X) {α β ρ : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ico 0 ((α + 1) / 2)) (hρ : 0 < ρ) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (hdrift : ∀ t : ℕ, t₀ ≤ t → ∀ᵐ ω ∂μ, a ≤ X t ω →
      ρ * (X t ω ^ α / (t : ℝ) ^ β) ≤ (μ[increment X t | ℱ t]) ω) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (s : Ω → ℕ∞) (hs : IsStoppingTime ℱ s), (∀ᵐ ω ∂μ, (t₀ : ℕ∞) ≤ s ω) →
      ∀ᵐ ω ∂μ, (∃ n : ℕ, s ω = n ∧ R * (1 + (n : ℝ)) ^ (β / (1 + α)) ≤ X n ω) →
        1 / 2 ≤ (μ⟦{ω | Tendsto (fun t ↦ X t ω) atTop atTop} | hs.measurableSpace⟧) ω := by
  obtain ⟨hβ0, hβ1'⟩ := hβ
  have hβ1 : β < 1 := by linarith [hα.2]
  have h1α : 0 < 1 + α := by linarith [hα.1]
  obtain ⟨K₀, L, hK₀, -, hb⟩ := exists_hasMomentBounds_zero hX hnonneg h1 a
  set κ : ℝ := ρ⁻¹ * 2 ^ (|α| + 2) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  obtain ⟨C, ε, hC, hε, hbound⟩ := exists_failure_bound (K := 4 * K₀) hα hβ0 hβ1' hκ0
    (by positivity)
  obtain ⟨R, hR1, hRa, hsum⟩ := exists_sum_failure_le hC hε (2 * a)
  refine ⟨R, hR1, fun s hs hst₀ ↦ ?_⟩
  -- the stopping times `S_k` and the events `E_{k-1}`
  set E := escapeEvent X α β R s with hE
  have hEm : MeasurableSet[hs.measurableSpace] E := measurableSet_escapeEvent hX α β R hs
  have hst := isStoppingTime_stageTime hX α κ hβ0 hβ1 hs hEm
  choose hS hSE using hst
  have hSm : ∀ k, MeasurableSet (stageEvent X α β κ s E k) := fun k ↦
    (hS k).measurableSpace_le _ (hSE k)
  have hsS : ∀ k, hs.measurableSpace ≤ (hS k).measurableSpace := fun k ↦
    hs.measurableSpace_mono (hS k) (le_stageTime k)
  have hi : ∀ k, Integrable ((stageEvent X α β κ s E k).indicator fun _ ↦ (1 : ℝ)) μ := fun k ↦
    (integrable_const _).indicator (hSm k)
  -- on `E_{k-1}` the time `S_k` is finite and `x_k ≥ R`
  have hlevel : ∀ k, ∀ ω ∈ stageEvent X α β κ s E k,
      R ≤ valueAt X (stageTime X α β κ s E k) ω := by
    intro k ω hω
    obtain ⟨n, h2, h3, h4, -, -⟩ := stage_path hα.1 hβ0 hβ1 hR1 hω
    have h5 := two_pow_mul_le (v := fun i ↦ X (n i) ω) h4 k le_rfl
    have h6 : 1 ≤ (1 + (n 0 : ℝ)) ^ (β / (1 + α)) :=
      Real.one_le_rpow (by linarith [(Nat.cast_nonneg (n 0) : (0 : ℝ) ≤ n 0)]) (by positivity)
    have h7 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    have h8 : R ≤ X (n 0) ω := by nlinarith
    rw [valueAt_of_eq X (h2 k le_rfl)]
    have h9 : 1 * X (n 0) ω ≤ 2 ^ k * X (n 0) ω :=
      mul_le_mul_of_nonneg_right h7 (by linarith)
    linarith
  -- the failure probability of stage `k`, given `ℱ_{S_k}`
  have hfail : ∀ k, ∀ᵐ ω ∂μ, (μ⟦stageEvent X α β κ s E k \ stageEvent X α β κ s E (k + 1) |
      (hS k).measurableSpace⟧) ω ≤ C * (2 ^ k * R) ^ (-ε) := by
    intro k
    have h2 := condExp_failure_stage_le hb ha hβ0 hβ1 hρ ht₀ hdrift hκ (hS k)
      (hst₀.mono fun ω hω ↦ hω.trans (le_stageTime k ω)) (hSE k)
      (fun ω hω ↦ ⟨hR1.trans (hlevel k ω hω), hRa.trans (hlevel k ω hω)⟩)
    have hGm : MeasurableSet {ω | valueAt X (stageEnd X α β κ (stageTime X α β κ s E k)) ω <
        2 * valueAt X (stageTime X α β κ s E k) ω} := by
      have h3 := isStoppingTime_stageEnd hX α κ hβ0 hβ1 (hS k)
      exact measurableSet_lt ((measurable_valueAt h3 hX).mono h3.measurableSpace_le le_rfl)
        (((measurable_valueAt (hS k) hX).mono (hS k).measurableSpace_le le_rfl).const_mul 2)
    have hdiffi : Integrable ((stageEvent X α β κ s E k \ stageEvent X α β κ s E (k + 1)).indicator
        fun _ ↦ (1 : ℝ)) μ := (integrable_const _).indicator ((hSm k).diff (hSm (k + 1)))
    -- on `E_{k-1}` the event `E_{k-1} ∖ E_k` is `{X_{S_{k+1}} < 2 x_k}`
    have h3 := condExp_ae_eq_on (μ := μ) (hSE k) hdiffi
      ((integrable_const (1 : ℝ)).indicator hGm) fun ω hω ↦ by
        refine Set.indicator_eq_indicator ?_ rfl
        rw [Set.mem_sdiff, mem_stageEvent_succ, Set.mem_ofPred_eq,
          valueAt_congr X (stageTime_succ_of_mem hω)]
        simp only [hω, true_and, not_le]
    have h4 := condExp_ae_eq_on (μ := μ) (hSE k).compl hdiffi (integrable_zero Ω ℝ μ)
      fun ω hω ↦ Set.indicator_of_notMem (s := stageEvent X α β κ s E k \
        stageEvent X α β κ s E (k + 1)) (fun h5 ↦ hω h5.1) _
    filter_upwards [h2, h3, h4] with ω hω2 hω3 hω4
    by_cases hω : ω ∈ stageEvent X α β κ s E k
    · rw [hω3 hω]
      refine (hω2 hω).trans ?_
      -- the bound for the horizon along the path
      obtain ⟨n, h5, h6, h7, -, h8⟩ := stage_path hα.1 hβ0 hβ1 hR1 hω
      have h9 := hbound R k n (fun i ↦ X (n i) ω) hR1 h6 h7 h8
      unfold stageHorizon
      rw [valueAt_of_eq X (h5 k le_rfl), h5 k le_rfl, ENat.toNat_natCast]
      exact h9
    · have h5 : μ[(0 : Ω → ℝ) | (hS k).measurableSpace] = 0 := condExp_zero
      refine (hω4 hω).trans_le ((congr_fun h5 ω).trans_le ?_)
      change (0 : ℝ) ≤ _
      positivity
  -- by the tower property, `ℙ(E_{m-1} | ℱ_s) ≥ 𝟙_E - ∑_{k < m} ℙ(E_{k-1} ∖ E_k | ℱ_s)`
  have hstep : ∀ k, ∀ᵐ ω ∂μ, (μ⟦stageEvent X α β κ s E k | hs.measurableSpace⟧) ω -
      C * (2 ^ k * R) ^ (-ε) ≤ (μ⟦stageEvent X α β κ s E (k + 1) | hs.measurableSpace⟧) ω := by
    intro k
    have hdiffi : Integrable ((stageEvent X α β κ s E k \ stageEvent X α β κ s E (k + 1)).indicator
        fun _ ↦ (1 : ℝ)) μ := (integrable_const _).indicator ((hSm k).diff (hSm (k + 1)))
    have h2 := condExp_condExp_of_le (μ := μ) (f := (stageEvent X α β κ s E k \
      stageEvent X α β κ s E (k + 1)).indicator fun _ ↦ (1 : ℝ)) (hsS k) (hS k).measurableSpace_le
    have h3 := condExp_mono (m := hs.measurableSpace) integrable_condExp
      (integrable_const (C * (2 ^ k * R) ^ (-ε))) (hfail k)
    rw [condExp_const hs.measurableSpace_le] at h3
    have h4 := condExp_add (hi (k + 1)) hdiffi hs.measurableSpace
    have h5 : (stageEvent X α β κ s E (k + 1)).indicator (fun _ ↦ (1 : ℝ)) +
        (stageEvent X α β κ s E k \ stageEvent X α β κ s E (k + 1)).indicator (fun _ ↦ (1 : ℝ)) =
        (stageEvent X α β κ s E k).indicator fun _ ↦ (1 : ℝ) := by
      ext ω
      by_cases h6 : ω ∈ stageEvent X α β κ s E (k + 1)
      · simp [h6, stageEvent_anti (Nat.le_succ k) h6]
      · by_cases h7 : ω ∈ stageEvent X α β κ s E k <;> simp [h6, h7]
    rw [h5] at h4
    filter_upwards [h2, h3, h4] with ω hω2 hω3 hω4
    rw [hω4, Pi.add_apply, ← hω2]
    linarith
  have hprob : ∀ᵐ ω ∂μ, ∀ m : ℕ, ω ∈ E → 1 / 2 ≤
      (μ⟦stageEvent X α β κ s E m | hs.measurableSpace⟧) ω := by
    have h2 : μ⟦stageEvent X α β κ s E 0 | hs.measurableSpace⟧ =
        E.indicator fun _ ↦ (1 : ℝ) :=
      condExp_of_stronglyMeasurable hs.measurableSpace_le
        (stronglyMeasurable_const.indicator hEm) (hi 0)
    filter_upwards [ae_all_iff.2 hstep] with ω hω m hωE
    have h3 : ∀ m : ℕ, 1 - ∑ k ∈ Finset.range m, C * (2 ^ k * R) ^ (-ε) ≤
        (μ⟦stageEvent X α β κ s E m | hs.measurableSpace⟧) ω := by
      intro m
      induction m with
      | zero => rw [h2, Set.indicator_of_mem hωE]; simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        linarith [hω m]
    linarith [h3 m, hsum m]
  -- `X_t → ∞` on `⋂_k E_k`
  have hT : MeasurableSet {ω | Tendsto (fun t ↦ X t ω) atTop atTop} :=
    measurableSet_tendsto atTop fun t ↦ (hX t).mono (ℱ.le t) le_rfl
  have hinter : Integrable (fun ω ↦ -(⋂ k, stageEvent X α β κ s E k).indicator
      (fun _ ↦ (1 : ℝ)) ω) μ :=
    ((integrable_const _).indicator (MeasurableSet.iInter hSm)).neg
  have h2 := condExp_le_of_tendsto (μ := μ) hs.measurableSpace_le hEm
    (f := fun m ω ↦ -(stageEvent X α β κ s E m).indicator (fun _ ↦ (1 : ℝ)) ω)
    (g := fun _ ↦ -(1 / 2)) (M := 1) (fun m ↦ (hi m).neg.aestronglyMeasurable) hinter
    (fun m ↦ Eventually.of_forall fun ω ↦ by
      rw [abs_neg, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)]
      exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
    (Eventually.of_forall fun ω _ ↦ ?_)
    (integrable_const (μ := μ) (-(1 / 2) : ℝ)).integrableOn stronglyMeasurable_const fun m ↦ ?_
  · have h3 := condExp_neg (μ := μ) ((⋂ k, stageEvent X α β κ s E k).indicator
      fun _ ↦ (1 : ℝ)) hs.measurableSpace
    have h4 := condExp_mono (μ := μ) (m := hs.measurableSpace)
      ((integrable_const (1 : ℝ)).indicator (MeasurableSet.iInter hSm))
      ((integrable_const (1 : ℝ)).indicator hT) (Eventually.of_forall fun ω ↦
        Set.indicator_le_indicator_of_subset (fun ω hω ↦ tendsto_of_mem_stageEvent hα.1 hβ0 hβ1
          hR1 (Set.mem_iInter.1 hω)) (fun _ ↦ zero_le_one) ω)
    filter_upwards [h2, h3, h4] with ω hω2 hω3 hω4 hωE
    have h5 := hω2 hωE
    have h6 : (μ[fun ω ↦ -(⋂ k, stageEvent X α β κ s E k).indicator (fun _ ↦ (1 : ℝ)) ω |
        hs.measurableSpace]) ω =
        -(μ⟦⋂ k, stageEvent X α β κ s E k | hs.measurableSpace⟧) ω := hω3
    rw [h6] at h5
    linarith [hω4]
  · -- the events decrease to their intersection
    by_cases hω : ω ∈ ⋂ k, stageEvent X α β κ s E k
    · rw [Set.indicator_of_mem hω]
      refine tendsto_const_nhds.congr fun m ↦ ?_
      rw [Set.indicator_of_mem (Set.mem_iInter.1 hω m)]
    · rw [Set.indicator_of_notMem hω]
      rw [Set.mem_iInter, not_forall] at hω
      obtain ⟨k, hk⟩ := hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k] with m hm
      rw [Set.indicator_of_notMem fun h3 ↦ hk (stageEvent_anti hm h3)]
  · have h3 := condExp_neg (μ := μ) ((stageEvent X α β κ s E m).indicator fun _ ↦ (1 : ℝ))
      hs.measurableSpace
    filter_upwards [hprob, h3] with ω hω hω3 hωE
    have h6 : (μ[fun ω ↦ -(stageEvent X α β κ s E m).indicator (fun _ ↦ (1 : ℝ)) ω |
        hs.measurableSpace]) ω =
        -(μ⟦stageEvent X α β κ s E m | hs.measurableSpace⟧) ω := hω3
    rw [h6]
    linarith [hω m hωE]

end SpatioTemporalDrift
