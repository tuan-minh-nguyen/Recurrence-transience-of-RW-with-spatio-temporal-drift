# The proofs of the manuscript in Lean

The Lean proofs of Theorems 1.1 and 1.2 follow the arguments of [paper/main.tex](../paper/main.tex). The tables below list, for each step of these arguments, the Lean declaration that contains it. The numbers (1)–(47) are the equation numbers in [paper/main.pdf](../paper/main.pdf). The names are relative to the namespace `SpatioTemporalDrift`.

`scripts/check_declarations.py` checks that each declaration exists in the linked file. That it corresponds to the step in the first column is a reading of the two texts, not a machine check.

## Conventions

| Manuscript | Lean |
| --- | --- |
| Random times with values in $\lbrace0,1,2,\dots\rbrace\cup\lbrace\infty\rbrace$ | functions `Ω → ℕ∞` with `IsStoppingTime ℱ` |
| $\mathcal F_s$ | `IsStoppingTime.measurableSpace` |
| $X_s$ | [`valueAt`](../SpatioTemporalDrift/StoppingTimes.lean), with the value $0$ where $s=\infty$ |
| $X_{s+k}$ and $\mathcal F_{s+k}$ for $k\ge0$ | [`shift`](../SpatioTemporalDrift/StoppingTimes.lean) and [`shiftFiltration`](../SpatioTemporalDrift/StoppingTimes.lean) |
| First time $t\ge s$ with a given property | [`firstAfter`](../SpatioTemporalDrift/StoppingTimes.lean) |
| The stopped process $x_{k\wedge\tau}$ | [`stopAt`](../SpatioTemporalDrift/StoppingTimes.lean) |
| Consequences of (H1) and (H2) for a process and its shifts | [`HasMomentBounds`](../SpatioTemporalDrift/StoppingTimes.lean), [`exists_hasMomentBounds`](../SpatioTemporalDrift/StoppingTimes.lean), [`HasMomentBounds.shift`](../SpatioTemporalDrift/StoppingTimes.lean) |

## Lemma 2.1

[Statement](../paper/main.tex#L210) · [Proof](../paper/main.tex#L216)

| Manuscript | Lean |
| --- | --- |
| $Y_t=X_t^2/t$ and $\sigma_s=\inf\lbrace t\ge s:Y_t\le r\rbrace$ | [`scaledSq`](../SpatioTemporalDrift/Recurrence/DiffusiveScale.lean), [`diffusiveTime`](../SpatioTemporalDrift/Recurrence/DiffusiveScale.lean) |
| (3), bound for the conditional second moments | [`HypothesisH1.exists_condExp_sq_le`](../SpatioTemporalDrift/Moments.lean) |
| (4), conditional drift of $Y_t$ | [`condExp_scaledSq_sub`](../SpatioTemporalDrift/Recurrence/DiffusiveScale.lean) |
| (5), choice of $r$ | [`exists_forall_add_rpow_le`](../SpatioTemporalDrift/Recurrence/DiffusiveScale.lean) |
| (6), the drift of $Y_t$ is at most $-Y_t/(2(t+1))$ where $Y_t\gt r$ | [`condExp_scaledSq_sub_le`](../SpatioTemporalDrift/Recurrence/DiffusiveScale.lean) |
| $V_t$, the process $Y_t$ before the time $\sigma_m$, and its conditional decrease | [`aboveScale`](../SpatioTemporalDrift/Recurrence/DiffusiveScale.lean), [`condExp_aboveScale_succ_le`](../SpatioTemporalDrift/Recurrence/DiffusiveScale.lean) |
| Iteration, and the estimate of the product by $C(m/t)^{1/2}$ | [`condExp_aboveScale_le`](../SpatioTemporalDrift/Recurrence/DiffusiveScale.lean), [`prod_one_sub_le`](../SpatioTemporalDrift/Recurrence/DiffusiveScale.lean) |
| Bound for the conditional probability of $\lbrace\sigma_m\gt t\rbrace$, and $\sigma_m\lt\infty$ almost surely | [`condExp_lt_diffusiveTime_le`](../SpatioTemporalDrift/Recurrence/DiffusiveScale.lean), [`ae_diffusiveTime_const_lt_top`](../SpatioTemporalDrift/Recurrence/DiffusiveScale.lean) |
| **Lemma 2.1**, by the decomposition over $\lbrace s=m\rbrace$ | [`exists_diffusiveTime_lt_top`](../SpatioTemporalDrift/Recurrence/DiffusiveScale.lean) |

## Lemma 2.2

[Statement](../paper/main.tex#L311) · [Proof](../paper/main.tex#L327)

| Manuscript | Lean |
| --- | --- |
| (8), (9), truncated second moments | [`HypothesisH1.exists_condExp_tailSq_le`](../SpatioTemporalDrift/Moments.lean), [`HasMomentBounds.le_condExp_truncSq`](../SpatioTemporalDrift/StoppingTimes.lean) |
| (10), the function $G$, and $g_n(y)=nG(y/n)$ | [`expPrimitive`](../SpatioTemporalDrift/Recurrence/ConcaveFunction.lean), [`concaveFn`](../SpatioTemporalDrift/Recurrence/ConcaveFunction.lean) |
| (11), choice of $N_0$ | [`exists_forall_mul_rpow_le_log_two`](../SpatioTemporalDrift/Recurrence/ConcaveFunction.lean) |
| (12), the derivatives of $g_n$ | [`hasDerivAt_concaveFn`](../SpatioTemporalDrift/Recurrence/ConcaveFunction.lean), [`hasDerivAt_concaveDeriv`](../SpatioTemporalDrift/Recurrence/ConcaveFunction.lean) |
| The truncated function $h_n(y)=g_n(y\wedge(n+L))$ | [`truncFn`](../SpatioTemporalDrift/Recurrence/ConcaveFunction.lean) |
| (13), concavity | [`truncFn_le_tangent`](../SpatioTemporalDrift/Recurrence/ConcaveFunction.lean) |
| (14), second order estimate for small increments | [`concaveFn_taylor`](../SpatioTemporalDrift/Recurrence/ConcaveFunction.lean), [`le_quadratic_of_deriv2_le`](../SpatioTemporalDrift/Taylor.lean) |
| (15), the two estimates combined | [`truncFn_le`](../SpatioTemporalDrift/Recurrence/ConcaveFunction.lean) |
| (16), lower bound for the second derivative | [`le_abs_concaveDeriv2_add`](../SpatioTemporalDrift/Recurrence/ConcaveFunction.lean) |
| Step 1, $Z^{(m)}$ is a bounded supermartingale | [`exitZ`](../SpatioTemporalDrift/Recurrence/ExitSupermartingale.lean), [`ExitHypotheses.supermartingale_exitZ`](../SpatioTemporalDrift/Recurrence/ExitSupermartingale.lean) |
| (17), conditional increase of $(U^{(m)})^2$ | [`exitU`](../SpatioTemporalDrift/Recurrence/ExitSupermartingale.lean), [`ExitHypotheses.sq_add_le_condExp_exitU_sq`](../SpatioTemporalDrift/Recurrence/ExitSupermartingale.lean) |
| Step 2, the conditional mean of $\tau-s$ is finite | [`ExitHypotheses.condExp_sum_lt_exitIndex_le`](../SpatioTemporalDrift/Recurrence/ExitSupermartingale.lean), [`ExitHypotheses.condLExp_exitIndex_le`](../SpatioTemporalDrift/Recurrence/ExitSupermartingale.lean), [`ExitHypotheses.ae_exitIndex_lt_top`](../SpatioTemporalDrift/Recurrence/IntervalExit.lean) |
| Step 3, bounded convergence and the probability of leaving above $N$ | [`ExitHypotheses.condExp_truncFn_valueAt_le`](../SpatioTemporalDrift/Recurrence/IntervalExit.lean), [`ExitHypotheses.condExp_exit_above_le`](../SpatioTemporalDrift/Recurrence/IntervalExit.lean) |
| (18), the lower bound $\nu=1-G(\gamma)/G(1)$ | [`ExitHypotheses.le_condExp_exit`](../SpatioTemporalDrift/Recurrence/IntervalExit.lean), [`one_sub_expPrimitive_div_pos`](../SpatioTemporalDrift/Recurrence/ConcaveFunction.lean) |
| **Lemma 2.2** | [`exists_interval_exit`](../SpatioTemporalDrift/Recurrence/IntervalExit.lean); on an event of $\mathcal F_s$: [`exists_interval_exit_on`](../SpatioTemporalDrift/Recurrence/IntervalExit.lean) |

## Theorem 1.1

[Statement](../paper/main.tex#L131) · [Proof](../paper/main.tex#L440)

| Manuscript | Lean |
| --- | --- |
| (19), the times $s_j$, $\tau_j$ and the levels $N_j$ | [`trialStart`](../SpatioTemporalDrift/Recurrence/MainTheorem.lean), [`trialExit`](../SpatioTemporalDrift/Recurrence/MainTheorem.lean), [`trialLevel`](../SpatioTemporalDrift/Recurrence/MainTheorem.lean) |
| (21) and the resulting bound $cX_t^\theta N_j^{-(1+\theta)}$ for the drift | [`drift_le_of_sq_le`](../SpatioTemporalDrift/Recurrence/MainTheorem.lean) |
| (20), (22), the events $H_j$ and the lower bound $\nu$ for their conditional probabilities | [`exists_trial`](../SpatioTemporalDrift/Recurrence/MainTheorem.lean) |
| The bound $(1-\nu)^{k+1}$, and infinitely many $H_j$ occur | [`measureReal_inter_compl_le`](../SpatioTemporalDrift/ConditionalBounds.lean), [`ae_frequently_of_le_condExp`](../SpatioTemporalDrift/ConditionalBounds.lean) |
| **Theorem 1.1** | [`recurrence`](../SpatioTemporalDrift/Recurrence/MainTheorem.lean) |

## Lemma 3.1

[Statement](../paper/main.tex#L521) · [Proof](../paper/main.tex#L532)

| Manuscript | Lean |
| --- | --- |
| The constants $h$ and $p$ | [`jumpSize`](../SpatioTemporalDrift/Transience/UpwardJump.lean), [`jumpProb`](../SpatioTemporalDrift/Transience/UpwardJump.lean) |
| Step 1 and (27), upward jumps near $a$ | [`truncSq_le_of_lt`](../SpatioTemporalDrift/Transience/UpwardJump.lean), [`UpwardDrift.le_condExp_jump`](../SpatioTemporalDrift/Transience/UpwardJump.lean) |
| The time $\lambda$, and $\mathbb P(\lambda\gt s+n\mid\mathcal F_s)\le(1-p)^n$ | [`launchTime`](../SpatioTemporalDrift/Transience/OneTrial.lean), [`launchIndex`](../SpatioTemporalDrift/Transience/UpwardJump.lean), [`UpwardDrift.condExp_lt_launchIndex_le`](../SpatioTemporalDrift/Transience/UpwardJump.lean) |
| (29) | [`UpwardDrift.condExp_sum_launchIndex_le`](../SpatioTemporalDrift/Transience/UpwardJump.lean), [`UpwardDrift.le_condExp_launch`](../SpatioTemporalDrift/Transience/UpwardJump.lean) |
| The time $\tau$ | [`growthTime`](../SpatioTemporalDrift/Transience/OneTrial.lean), [`growthIndex`](../SpatioTemporalDrift/Transience/Growth.lean) |
| (30), conditional increase of $X_t^2$ | [`UpwardDrift.sq_add_le_condExp_growthProcess`](../SpatioTemporalDrift/Transience/Growth.lean) |
| (31), upper bound for $X_{\tau_n}^2$, and (28) for the last increment | [`stopAt_growthIndex_cases`](../SpatioTemporalDrift/Transience/Growth.lean), [`sq_stopAt_growthIndex_le`](../SpatioTemporalDrift/Transience/Growth.lean), [`condExp_sum_indicator_le`](../SpatioTemporalDrift/ConditionalBounds.lean) |
| (32) and the corresponding estimate for $X_{\tau_n}$ in Step 3 | [`UpwardDrift.growth_estimates`](../SpatioTemporalDrift/Transience/Growth.lean) |
| (33) and $X_\lambda-a\le(3/2+3/10)N\mathbb P(X_\tau\gt N\mid\mathcal F_\lambda)$, by $n\to\infty$ | [`growth_limit`](../SpatioTemporalDrift/Transience/Growth.lean), [`UpwardDrift.growth`](../SpatioTemporalDrift/Transience/Growth.lean) |
| Step 3, combination of the two stages, (25) and (26) | [`TrialHypotheses.second_stage`](../SpatioTemporalDrift/Transience/OneTrial.lean), [`TrialHypotheses.combine`](../SpatioTemporalDrift/Transience/OneTrial.lean), [`TrialHypotheses.duration`](../SpatioTemporalDrift/Transience/OneTrial.lean) |
| **Lemma 3.1**, with (23)–(26) | [`exists_one_trial`](../SpatioTemporalDrift/Transience/OneTrial.lean); on an event of $\mathcal F_s$: [`exists_one_trial_on`](../SpatioTemporalDrift/Transience/OneTrial.lean) |

## Lemma 3.2

[Statement](../paper/main.tex#L618) · [Proof](../paper/main.tex#L624)

| Manuscript | Lean |
| --- | --- |
| $H_k$, $S_k$ and $E_{k-1}$ | [`stageHorizon`](../SpatioTemporalDrift/Transience/EscapeStages.lean), [`stageTime`](../SpatioTemporalDrift/Transience/EscapeStages.lean), [`stageEvent`](../SpatioTemporalDrift/Transience/EscapeStages.lean) |
| (34), and $S_{k+1}\le S_k+H_k$ along a path in $E_{k-1}$ | [`stage_path`](../SpatioTemporalDrift/Transience/Escape.lean) |
| (35), lower bound for the drift before $S_{k+1}$ | [`escape_drift_le`](../SpatioTemporalDrift/Transience/Escape.lean) |
| The martingale $M^{(k)}$ | [`compSum`](../SpatioTemporalDrift/Transience/MaximalInequality.lean), [`CompensatedSum.martingale`](../SpatioTemporalDrift/Transience/MaximalInequality.lean), [`CompensatedSum.condExp_sq_summand_le`](../SpatioTemporalDrift/Transience/MaximalInequality.lean) |
| On $E_{k-1}\setminus E_k$ the maximum of $\lvert M^{(k)}\rvert$ is at least $x_k/2$ | [`exists_le_abs_compSum`](../SpatioTemporalDrift/Transience/EscapeStep.lean) |
| The conditional Doob inequality on the events $\lbrace H_k=m\rbrace$ | [`CompensatedSum.condExp_max_le`](../SpatioTemporalDrift/Transience/MaximalInequality.lean) |
| (36) | [`HasMomentBounds.condExp_failure_le`](../SpatioTemporalDrift/Transience/EscapeStep.lean), [`condExp_failure_stage_le`](../SpatioTemporalDrift/Transience/Escape.lean) |
| (37), estimate of $H_k$ | [`powSum_horizon_le`](../SpatioTemporalDrift/Transience/Horizon.lean), [`horizon_le`](../SpatioTemporalDrift/Transience/Horizon.lean) |
| Estimate of $(1+S_k)^\beta$ | [`rpow_add_sub_le`](../SpatioTemporalDrift/Transience/Horizon.lean), [`one_add_rpow_le`](../SpatioTemporalDrift/Transience/LevelGrowth.lean) |
| The sum of the failure probabilities, and the choice of $R$ | [`exists_horizon_div_sq_le`](../SpatioTemporalDrift/Transience/LevelGrowth.lean), [`exists_failure_bound`](../SpatioTemporalDrift/Transience/LevelGrowth.lean), [`exists_sum_failure_le`](../SpatioTemporalDrift/Transience/LevelGrowth.lean) |
| $X_t\to\infty$ on the intersection of the events $E_k$ | [`tendsto_of_mem_stageEvent`](../SpatioTemporalDrift/Transience/Escape.lean) |
| **Lemma 3.2** | [`exists_escape`](../SpatioTemporalDrift/Transience/Escape.lean) |

## Theorem 1.2

[Statement](../paper/main.tex#L161) · [Proof](../paper/main.tex#L679)

| Manuscript | Lean |
| --- | --- |
| The constants of Lemmas 3.1 and 3.2, with $R\ge N_0$ | [`EscapeData`](../SpatioTemporalDrift/Transience/VisitsBelow.lean), [`exists_escapeData`](../SpatioTemporalDrift/Transience/VisitsBelow.lean) |
| Step 1, after a time $u$ with $X_u\gt a$ there is a time $t\ge u$ with $X_t\le a$ or $X_t\gt R(1+t)^{\beta/(1+\alpha)}$ | [`EscapeData.ae_exists_leave`](../SpatioTemporalDrift/Transience/VisitsBelow.lean) |
| Lévy's upward theorem along the times $u_k$ | [`ae_mem_of_unbounded_condExp`](../SpatioTemporalDrift/StoppingConditional.lean) |
| (39), $X_t\le a$ infinitely often on $D^c$ | [`EscapeData.ae_frequently_le`](../SpatioTemporalDrift/Transience/VisitsBelow.lean) |
| (38), and every sojourn that begins at a finite time ends | [`SojournBound`](../SpatioTemporalDrift/Transience/Entrance.lean), [`ae_exists_above`](../SpatioTemporalDrift/Transience/Entrance.lean) |
| Step 2, the times $T_j$, $\tau_j$, $S_j$ and the events $G_j$, with (40), (41) and (42) | [`TrialSequence`](../SpatioTemporalDrift/Transience/Trials.lean), [`EscapeData.exists_trialSequence`](../SpatioTemporalDrift/Transience/Trials.lean) |
| A finite $S_j$ is one of the times $\sigma_i$ | [`exists_entranceTime_eq`](../SpatioTemporalDrift/Transience/Entrance.lean) |
| (43) | [`condLExp_wait_le`](../SpatioTemporalDrift/Transience/Entrance.lean), [`TrialSequence.condLExp_wait_le`](../SpatioTemporalDrift/Transience/Trials.lean) |
| The times of Step 2 are finite on $D^c$, and $T_{j+1}\ge T_j+1$ | [`TrialSequence.ae_lt_top`](../SpatioTemporalDrift/Transience/Trials.lean), [`TrialSequence.add_le_T`](../SpatioTemporalDrift/Transience/Trials.lean) |
| The conditional Borel–Cantelli lemma for events of $\mathcal F_{T_{j+1}}$ | [`TrialSequence.ae_frequently_iff`](../SpatioTemporalDrift/Transience/Divergence.lean) |
| (45), $S_j=\tau_j$ for all large $j$ on $\mathcal E$ | [`TrialSequence.ae_eventually_S_eq`](../SpatioTemporalDrift/Transience/Divergence.lean) |
| (46), the normalised durations | [`TrialSequence.lintegral_trial_le`](../SpatioTemporalDrift/Transience/Divergence.lean), [`TrialSequence.lintegral_wait_le`](../SpatioTemporalDrift/Transience/Divergence.lean), [`TrialSequence.ae_tsum_lt_top`](../SpatioTemporalDrift/Transience/Divergence.lean) |
| The contradiction with $T_j\to\infty$ | [`not_bounded_sum_div`](../SpatioTemporalDrift/Transience/Divergence.lean) |
| (44) | [`TrialSequence.ae_tendsto_sum`](../SpatioTemporalDrift/Transience/Divergence.lean) |
| Step 4, the events $\widehat G_j$ and the conditional Markov inequality | [`TrialSequence.timely`](../SpatioTemporalDrift/Transience/MainTheorem.lean), [`condLExp_markov`](../SpatioTemporalDrift/Transience/MainTheorem.lean) |
| (47), from $\mathbb P(\widehat G_j\mid\mathcal F_{T_j})\ge\frac12\mathbb P(G_j\mid\mathcal F_{T_j})$ | [`exists_forall_mul_rpow_le_half`](../SpatioTemporalDrift/Transience/MainTheorem.lean), [`TrialSequence.ae_prob_timely`](../SpatioTemporalDrift/Transience/MainTheorem.lean) |
| Conclusion of Step 4 | [`TrialSequence.ae_tendsto`](../SpatioTemporalDrift/Transience/MainTheorem.lean) |
| **Theorem 1.2** | [`transience`](../SpatioTemporalDrift/Transience/MainTheorem.lean) |

## Differences in the presentation

The arguments are those of the manuscript. The following details are arranged differently in Lean.

* **Shifted processes.** The estimates of the four lemmas are first proved for a process $(x_k)$ that is observed from the time $0$ and adapted to an arbitrary filtration $(\mathcal G_k)$, and then applied to $x_k=X_{s+k}$ and $\mathcal G_k=\mathcal F_{s+k}$. Where $s=\infty$, we set $X_{s+k}=0$. Since $a\gt0$, this value never satisfies $X_s\ge a$.
* **Lemmas on events.** The proofs of the theorems apply Lemma 2.2 on $\lbrace X_{s_j}\ge a\rbrace$, and Lemma 3.1 on $\lbrace a\lt X_u\le N\rbrace$ and on $\lbrace T_j\lt\infty\rbrace$. For this purpose both lemmas are proved for an event $A\in\mathcal F_s$ on which the hypotheses hold. The lemmas of the manuscript are the case $A=\Omega$.
* **Normalisations.** We take $N_0\ge1$ and $\nu\le1$ in the proof of Theorem 1.1, and $B\le1$ and $N_0\ge a+1$ in the proof of Lemma 3.1. None of this restricts generality.
* **Definitions by cases.** In Lemma 3.1 the times $\lambda$ and $\tau$ are defined by one formula each, which agrees with the two cases of the manuscript. For example, $\inf\lbrace t\ge s:X_t\le a\text{ or }X_t\ge a+h\rbrace=s$ if $X_s\ge a+h$. The same applies to $S_{k+1}$ in Lemma 3.2.
* **Estimate (27)** is proved on $\lbrace a\lt X_t\lt a+1\rbrace$, as in the text of Step 1. This event contains $\lbrace a\lt X_t\lt a+2h\rbrace$.
* **Estimate (37)** follows from a comparison of the terms of the sum instead of a comparison with an integral.
* **Step 3 of Theorem 1.2.** The case $\beta=0$ is not treated separately, since the computation for $\beta\gt0$ also applies to it. The event $\lbrace j\le\nu_m\rbrace$ is written as $\lbrace\sum_{i\lt j}\mathbb P(G_i\mid\mathcal F_{T_i})\le m\rbrace$, and the sums over $j$ are integrated term by term with values in $[0,\infty]$. This replaces the truncation at $n$ and the limit $n\to\infty$.
* **Step 4 of Theorem 1.2** uses $\varepsilon=1/2$.
* **Indices.** The sequences $(s_j)$, $(T_j)$, $(\tau_j)$ and $(G_j)$ begin with $j=0$ in Lean.
