# Self-sustained oscillations in discrete-time relay feedback systems (`arXiv:2504.05941`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Kang Tong, Christian Grussler, and Michelle S. Chong, *Self-sustained oscillations in discrete-time relay feedback systems* (`arXiv:2504.05941`, Publication Date: 2025-08-16).

## Formalization Notes

This document records mathematical discrepancies identified while formalizing Kang Tong, Christian Grussler, and Michelle S. Chong, *Self-sustained oscillations in discrete-time relay feedback systems* (`arXiv:2504.05941`, Publication Date: 2025-08-16; `main.tex`). Every counterexample and amended theorem below is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Summary of Statement and Figure Discrepancies

### 1. Appendix Lemma `lem:VB_2` (`main.tex:607-614`)

- **Compiled statement**: Lemma `lem:VB_2` (citing Grussler 2025) states that if $v \in \mathbb{R}^n$ ($n > 3$) satisfies (1) $S_c^-(\Delta_c v) \le 2$ and (2) $(\Delta_c v_t)^2 \ge \Delta_c v_{t-1} \Delta_c v_{t+1}$ for all $t \in (1:n)$ (indices taken modulo $n$), then $S_c^-(\Delta_c H_v w) \le 2$ for every $w \in \mathbb{R}^n$ with $S_c^-(\Delta_c w) \le 2$.
- **Note**: As literally stated without further cyclic sign-pattern hypotheses on $v$ or $\Delta_c v$, the conclusion fails.
- **Formalized counterexample**: `Papers.arxiv_2504_05941.lem_VB_2_counterexample` in [`VariationLemma.lean`](Papers/arxiv_2504_05941/VariationLemma.lean) exhibits $n = 5$,
  $$v = [1, 1, 1, -2, 2]^\top, \qquad w = [-3, 4, 3, 0, 0]^\top.$$
  Here $\Delta_c v = [0, 0, -3, 4, -1]^\top$ satisfies $S_c^-(\Delta_c v) = 2$ and $(\Delta_c v_t)^2 \ge \Delta_c v_{t-1}\Delta_c v_{t+1}$ at every cyclic index ($0 \ge 0$, $0 \ge 0$, $9 \ge 0$, $16 \ge 3$, $1 \ge 0$), and $S_c^-(\Delta_c w) = 2$, yet $\Delta_c(H_v w) = [8, -3, 9, -24, 10]^\top$ has $S_c^-(\Delta_c(H_v w)) \ge 4$.
- **Resolution**: Lemma `lem:sign_PM` (`Papers.arxiv_2504_05941.lem_sign_PM`) and all downstream results in Section 5 remain true and are proved directly from the cyclic unimodal sign-pattern classification of $S_c^+(v) \le 2$ and `Matrix.IsCyclicUnimodal.cyclicWeakSignChanges_adjSum_sub_le_two`, without invoking `lem:VB_2`.

### 2. Omitted Unimodality Hypothesis in Corollary `cor:max_per_to_other` (`main.tex:346-352`)

- **Compiled statement**: Corollary `cor:max_per_to_other` states that if $P_d \ge 1$, $g_0$ satisfies Assumption `ass:mono_dec_g`, and "there exists a self-oscillation with period $2P_d$", then square-wave self-oscillations exist for all positive integer periods $P = 2P_d / (2n + 1)$ ($n \in \mathbb{Z}_{\ge 0}$).
- **Note**: The statement omits Assumption `ass:osci_constr_1` (`IsUnimodalOscillationPattern`) on the given period-$2P_d$ self-oscillation, even though the proof (`main.tex:802`) immediately applies Theorem `thm:bound_max_osc` (which explicitly requires `ass:osci_constr_1`) to conclude $\sign(u^{2P_d}) = [\boldsymbol{1}_{P_d}^\top, -\boldsymbol{1}_{P_d}^\top]^\top$. Without `ass:osci_constr_1`, a non-unimodal $2P_d$-periodic self-oscillation (specifically, a higher-frequency square wave of period dividing $2P_d$, which is $2P_d$-periodic under `main.tex:93`) can exist when no period-$2P_d$ square-wave oscillation exists.
- **Formalized counterexample**: `Papers.arxiv_2504_05941.cor_max_per_to_other_without_unimodal_counterexample` in [`DelayedCorollaries.lean`](Papers/arxiv_2504_05941/DelayedCorollaries.lean) takes $P_d = 3$ and $g_0(t) = 0.9^t$ (satisfying `IsMonoDecImpulse` and $g_0(0) > 0$): the period-$2$ square wave produces a $6$-periodic delayed self-oscillation $u_0$ satisfying `IsDelayedSelfOscillation (2 * 3) 3 g₀ u₀`, yet for $n = 0, P = 6$ no delayed self-oscillation $u$ of period $6$ has sign pattern $[1, 1, 1, -1, -1, -1]^\top$ (because $\mathcal{C}_{g_0}(s_3)(0) < 0$ yields $u(3) > 0$, contradicting $\sign(u(3)) = -1$).
- **Formalization**: `Papers.arxiv_2504_05941.cor_max_per_to_other` includes `IsUnimodalOscillationPattern (2 * P_d) u₀` in the period-$2P_d$ hypothesis `hex`, under which the conclusion (including unimodality of the subharmonic solutions) holds for all $P_d \ge 1$ and $n \ge 0$.

### 3. Red Curve in Example 2 / Figure 4 (`main.tex:520-595`, `fig:plot_osci_max`)

- **Compiled statement / plot**: For $G_{0,2}(z) = z / (z - 0.9)$ ($g_{0,2}(t) = 0.9^t$), Example 2 and the red markers in Figure 4 (`main.tex:564-580`) plot the largest realized unimodal delayed self-oscillation periods with $P \ge P_d$ for $1 \le P_d \le 8$ as $(1, 2), (2, 6), (3, 10), (4, 14), (5, 18), (6, 22), (7, 26), (8, 30)$, i.e., $P = 4P_d - 2$.
- **Note**: The first three pairs $(1, 2)$, $(2, 6)$, and $(3, 10)$ hold (`Papers.arxiv_2504_05941.example2_g2_four_mul_sub_two_le_three`), whereas for $P_d \in \{4, 5, 6, 7, 8\}$ the plotted periods $P = 4P_d - 2 \in \{14, 18, 22, 26, 30\}$ do not admit any unimodal delayed self-oscillation for $g_{0,2}(t) = 0.9^t$ (the threshold condition $1 + 0.9^{2P_d - 1} > 2 \cdot 0.9^{P_d - 1}$ violates positivity after $P_d$ steps for the square-wave pattern, and no zero-padded four-block sign pattern satisfies the fixed-point signs either).
- **Formalized disproof and correction**: In [`Examples.lean`](Papers/arxiv_2504_05941/Examples.lean):
  - `Papers.arxiv_2504_05941.example2_g2_fig4_disproof` disproves existence of any unimodal delayed self-oscillation of period $4P_d - 2$ for $P_d \in \{4, 5, 6, 7, 8\}$.
  - `Papers.arxiv_2504_05941.example2_g2_fig4_actual_largest_periods` proves that the true largest realized periods with $P \ge P_d$ for $1 \le P_d \le 8$ are
    $$(1, 2),\ (2, 6),\ (3, 10),\ (4, 12),\ (5, 16),\ (6, 18),\ (7, 20),\ (8, 24),$$
    all of which satisfy Corollary `cor:convex_bound` ($2P_d \le P \le 4P_d + 2$).
  - `Papers.arxiv_2504_05941.example2_g2_fig4_all_realized_periods` lists and proves every realized pair $(P_d, P)$ for $1 \le P_d \le 8$.

### Minor Exposition Notes (Proof Text Only)

The theorem statements below hold as written; only the proof text in `main.tex` contains typographical slips:

1. **Proof of `thm:bound_max_osc` (`main.tex:797`)**: Writes $\mathcal{C}_{g_0}(\sign(u))(0) = u^{2P_d}_{P_d+1} < 0$; since $u(t) = -\mathcal{C}_{g_0}(\sign(u))(t - P_d)$, the signs are $\mathcal{C}_{g_0}(\sign(u))(0) = -u^{2P_d}_{P_d+1} > 0$ and $u^{2P_d}_{P_d+1} < 0$.
2. **Proof of `cor:convex_bound` (`main.tex:866, 879, 885`)**: `main.tex:866` omits a minus sign before $\sum_{i=1}^{\lceil P/4\rceil} \overline{g}^P_{0,i}$; `main.tex:879` writes $\lceil P/4\rceil$ in place of $\lceil (P-1)/4\rceil$ (and drops the $0$-entry index $i = \lceil (P-1)/4\rceil + (P+1)/2$); and `main.tex:883-885` shifts from $\lceil P/4\rceil$ to $\lceil (P-1)/4\rceil$. Our proof of `cor_convex_bound` avoids case-wise ceiling arithmetic via `circulant_fourBlockSign_convex_pos` in [`DelayedCorollaries.lean`](Papers/arxiv_2504_05941/DelayedCorollaries.lean).

## Source & Attribution

- **Title**: *Self-sustained oscillations in discrete-time relay feedback systems*
- **Author(s)**: Kang Tong, Christian Grussler, Michelle S. Chong
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2504.05941 (`arXiv:2504.05941v3`); arXiv math.OC
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, assumptions, lemmas, theorems, remarks, corollaries, and numerical examples compiled in `main.tex` (Sections 1–5 and Appendix) are formalized in `namespace Papers.arxiv_2504_05941` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 6 (`sec:conclusion`, `main.tex:600-603`) consists of prose-only concluding commentary.
- General paper-independent cyclic sign-variation and cyclic unimodality theory (`S_c^-`, `S_c^+`, cyclic forward difference $\Delta_c$, cyclic back-shift $Q_n$, and cyclic unimodal characterizations) is placed in reusable library modules [`CyclicSignVariations.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SignRegularity/CyclicSignVariations.lean) and [`CyclicUnimodal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SignRegularity/CyclicUnimodal.lean) on top of `PaperLib.Analysis.SignRegularity.SignVariations`, `Mathlib.LinearAlgebra.Matrix.Circulant`, `Mathlib.Analysis.Normed.Lp.lpSpace`, and `Mathlib.Algebra.Ring.Periodic`.
- Non-vacuity of the joint standing assumptions (`IsMonoDecImpulse g` and `IsUnimodalOscillationPattern P u`) is established in `Papers.arxiv_2504_05941.standing_hypotheses_nonvacuous`.
- Three statement/figure discrepancies discovered in the compiled preprint—Appendix Lemma `lem:VB_2`, the omitted `ass:osci_constr_1` hypothesis in Corollary `cor:max_per_to_other`, and the red curve for $G_{0,2}(z) = z/(z-0.9)$ in Example 2 / Figure 4—are formally refuted/repaired in Lean under standard Lean axioms and documented in [Formalization Notes](#formalization-notes).

## Module Map

| File | Contents |
|:--- |:--- |
| [`Papers/arxiv_2504_05941.lean`](Papers/arxiv_2504_05941/) | Top-level public export module |
| [`Defs.lean`](Papers/arxiv_2504_05941/Defs.lean) | Relay `relay`, sign counts (`posCount`, `negCount`, `zeroCount`), `IsPeriodicBounded`, `conv`, `periodicSum`, `transferFun`, circulant bridges, `IsMonoDecImpulse`, `IsConvexImpulse`, `IsSelfOscillation`, `IsUnimodalOscillationPattern`, `IsDelayedSelfOscillation`, block patterns (`twoBlockSign`, `fourBlockSign`), `geomImpulse`, and `standing_hypotheses_nonvacuous` |
| [`VariationLemma.lean`](Papers/arxiv_2504_05941/VariationLemma.lean) | Direct proof of `lem_sign_PM` (`lem:sign_PM`) bypassing `lem:VB_2`, plus explicit counterexample `lem_VB_2_counterexample` |
| [`OpenLoopAndNonOscillation.lean`](Papers/arxiv_2504_05941/OpenLoopAndNonOscillation.lean) | Open-loop operator `openLoop`, `lem_Mickey_pres` (`lem:Mickey_pres`), `thm_osci_pres_open_loop` (`thm:osci_pres_open_loop`), and `thm_non_oscillation` (`thm:non_oscillation`) |
| [`DelayedOscillations.lean`](Papers/arxiv_2504_05941/DelayedOscillations.lean) | Settling time `settlingTime`, normalized block lemmas, `thm_bound_max_osc` (`thm:bound_max_osc`), `P = 2 * P_d` characterizations (`thm_bound_max_osc_two_mul_shift`, `thm_bound_max_osc_two_mul_iff`), and `rem_no_oscillation_between_delay_and_two_delay` |
| [`DelayedCorollaries.lean`](Papers/arxiv_2504_05941/DelayedCorollaries.lean) | Repaired `cor_max_per_to_other` (`cor:max_per_to_other`), unimodality-necessity counterexample `cor_max_per_to_other_without_unimodal_counterexample`, and convex period bound `cor_convex_bound` (`cor:convex_bound`) |
| [`Examples.lean`](Papers/arxiv_2504_05941/Examples.lean) | Parallel first-order lags (`firstOrderLagSumImpulse_non_oscillation`), closed-form geometric sums/convolutions, Example 1 (`example1_fig3a_pairs`, `example1_Pd9_periods`), and Example 2 / Figure 4 (`example2_g1_unique_period`, `example2_g2_fig4_disproof`, `example2_g2_fig4_actual_largest_periods`, `example2_g2_fig4_all_realized_periods`) |
| [`CyclicSignVariations.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SignRegularity/CyclicSignVariations.lean) | Cyclic back-shift `Matrix.cyclicBackShiftMatrix`, `cyclicForwardDiff`, `cyclicWeakSignChanges` ($S_c^-$), and `cyclicStrongSignChanges` ($S_c^+$) |
| [`CyclicUnimodal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SignRegularity/CyclicUnimodal.lean) | `Matrix.IsCyclicUnimodal` characterization (`S_c^-(Δ_c x) ≤ 2`), block-sign classification for `S_c^+(v) ≤ 2`, and variation bounds |

## Key Paper-to-Lean Correspondence

| Source Label (`main.tex`) | Lean Declaration (`Papers.arxiv_2504_05941`) | Notes |
|:--- |:--- |:--- |
| Section 2 (`sec:prelim`, `84-168`) | `relay`, `posCount`, `negCount`, `zeroCount`, `truncation`, `IsPeriodicBounded`, `conv`, `periodicSum`, `transferFun`, `truncation_conv_eq_circulant` | Shared cyclic variation/unimodality operators live in `PaperLib.Analysis.SignRegularity` |
| Assumption `ass:mono_dec_g` (`178-180`) | `IsMonoDecImpulse` | Connected support $\{t_1 + i\}_{i \ge 0}$, strictly decreasing on support, $\ell_1$ |
| Definition `def:osci_orig` (`200-202`) | `IsSelfOscillation` | Bounded $P$-periodic fixed point with $S_c^-(\Delta_c u^P) \ge 2$ |
| Assumption `ass:osci_constr_1` (`206-211`) | `IsUnimodalOscillationPattern` | $S_c^-(\Delta_c u^P) = 2$ and $S_c^+(u^P) = 2$ |
| Lemma `lem:sign_PM` (`218-223`) | `lem_sign_PM` | Proved directly without `lem:VB_2` |
| Lemma `lem:Mickey_pres` (`230-240`) | `lem_Mickey_pres` | Degenerate $P = 2, 3$ cases also proved |
| Theorem `thm:osci_pres_open_loop` (`246-259`) | `thm_osci_pres_open_loop` | Includes $P_z(u^P) = 0$ even-period conclusion |
| Theorem `thm:non_oscillation` (`265-267`) | `thm_non_oscillation` | Absence of unimodal self-oscillations when $g(0) > 0$ |
| Parallel first-order lags (`268-272`) | `firstOrderLagSumImpulse_non_oscillation` | $G(z) = \sum_{i=1}^n k_i z / (z - p_i)$ |
| Delay system (`278-290`) | `IsDelayedSelfOscillation`, `truncation_eq_of_isDelayedSelfOscillation` | $u^P = -Q_P^{P_d} H_{\overline{g}_0^P} \sign(u^P)$ |
| Theorem `thm:bound_max_osc` (`325-340`) | `thm_bound_max_osc`, `thm_bound_max_osc_two_mul_shift`, `thm_bound_max_osc_two_mul_iff` | $2P_d \le P \le 2(P_d + P_s)$ and $P = 2P_d$ characterization |
| Remark (`341-343`) | `rem_no_oscillation_between_delay_and_two_delay` | Nonexistence on $P_d \le P < 2P_d$ |
| Corollary `cor:max_per_to_other` (`346-352`) | `cor_max_per_to_other`, `cor_max_per_to_other_without_unimodal_counterexample` | Repaired with `IsUnimodalOscillationPattern (2 * P_d) u₀` (`## Formalization Notes`) |
| Example 1 (`356-506`, Fig. 3a–b) | `example1_transferFun`, `example1_two_mul_exists`, `example1_fig3a_pairs`, `example1_Pd9_periods` | Verifies Figure 3a pairs and $P_d = 9$ periods $2, 6, 18$ |
| Corollary `cor:convex_bound` (`509-515`) | `cor_convex_bound` | $2P_d \le P \le 4P_d + 2$ for convex impulse responses ($P_d > 1$) |
| Example 2 (`520-595`, Fig. 4) | `example2_g1_unique_period`, `example2_g2_four_mul_sub_two_le_three`, `example2_g2_fig4_disproof`, `example2_g2_fig4_actual_largest_periods`, `example2_g2_fig4_all_realized_periods` | Refutes Fig. 4 red points for $4 \le P_d \le 8$ and proves exact largest periods (`## Formalization Notes`) |
| Appendix Lemma `lem:VB_2` (`607-614`) | `lem_VB_2_counterexample` | Explicit $n = 5$ counterexample (`## Formalization Notes`) |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2504_05941'
```
