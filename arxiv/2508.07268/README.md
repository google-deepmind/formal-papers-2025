# Formalization of `arXiv:2508.07268v2` in Lean 4

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two minor typographical/domain slips in the compiled `arXiv:2508.07268v2` source (`beta-control-v5_arxiv.tex`) are documented below and formally verified in `Papers/arxiv_2508_07268/BlowUp.lean` (`erratum_sec4_branch_mismatch`, `erratum_sec4_branch_mismatch_witness`, `erratum_prop53_blowup_domain_counterexample`, and `erratum_prop53_unconditional_counterexample`).

---

### 1. Section 4, Equation Display Before Eq. (4.2) (Line 485): Denominator Typo $\ell$ vs. $\ell_1$

- **Source Location**: `beta-control-v5_arxiv.tex` (`arXiv:2508.07268v2`), Section 4, line 485, unnumbered piecewise display immediately preceding Eq. (4.2).
- **Original Text**: For $\ell > \ell_1 := \tau v_{\max} / G$, the paper displays
  $$V(X) = \begin{cases} v_{\max} & \text{if } \ell_1 < \ell - X, \\ v_{\max} \left\lvert \dfrac{\ell - X}{\ell} \right\rvert^\beta & \text{if } \ell_1 \ge \ell - X, \end{cases}$$
  and then writes in Eq. (4.2):
  $$V(X) = v_0 \left\lvert \frac{\min\{\ell_1, \ell - X\}}{\min\{\ell_1, \ell\}} \right\rvert^\beta, \qquad v_0 := \min\left\{\frac{\ell G}{\tau}, v_{\max}\right\}.$$
- **Note**: When $\ell > \ell_1 > 0$, one has $v_0 = v_{\max}$ and $\min\{\ell_1, \ell\} = \ell_1$, so Eq. (4.2) evaluates in the second branch ($\ell_1 \ge \ell - X$) to $v_{\max} \lvert (\ell - X) / \ell_1 \rvert^\beta$ (which equals $v_{\max}$ continuously at the switching threshold $\ell - X = \ell_1$), whereas the unnumbered display on line 485 prints $\ell$ instead of $\ell_1$ in the denominator, producing a jump discontinuity of $v_{\max} (1 - (\ell_1 / \ell)^\beta) > 0$ at $X = \ell - \ell_1$.
- **Resolution in Formalization**: Formalized using the canonical formula Eq. (4.2) (`constrainedPressVelocity`), proved the exact piecewise branch identity `constrainedPressVelocity_of_gt_thresholdStroke_of_le`, and verified the discrepancy at $X = \ell - \ell_1$ in `erratum_sec4_branch_mismatch` together with the concrete parameter witness `erratum_sec4_branch_mismatch_witness` (`Papers/arxiv_2508_07268/BlowUp.lean`).

---

### 2. Section 5, Proposition 5.3(iii) (Line 667): Unqualified Time Domain $(t > 0)$

- **Source Location**: `beta-control-v5_arxiv.tex` (`arXiv:2508.07268v2`), Section 5, Proposition 5.3(iii), lines 664–668.
- **Original Text**: Proposition 5.3(iii) states without qualification on $w_0, \tilde{w}_0 \in (0, 1)$:
  $$w_0 < \tilde{w}_0 \implies z(t; \beta, w_0) < z(t; \beta, \tilde{w}_0) \quad (t > 0).$$
- **Note**: By Proposition 5.3(i), whenever $\tilde{w}_0 \in (g(\beta), 1)$, the transformed solution $z(t; \beta, \tilde{w}_0) = (1 - u(t; \beta, \tilde{w}_0))^{-1}$ blows up in finite time at $T_*(\beta, \tilde{w}_0) > 1$ (where $u(T_*; \beta, \tilde{w}_0) = 1$) and does not exist as a positive blow-up solution of Eq. (5.1) for $t \ge T_*(\beta, \tilde{w}_0)$; moreover, for $t > T_*(\beta, \tilde{w}_0)$ one has $u(t; \beta, \tilde{w}_0) > 1$ so $(1 - u(t; \beta, \tilde{w}_0))^{-1} < 0 < z(t; \beta, w_0)$ whenever $w_0 \in (0, g(\beta)]$. Thus the comparison $z(t; \beta, w_0) < z(t; \beta, \tilde{w}_0)$ holds on the common existence interval $\{t > 0 \mid u(t; \beta, \tilde{w}_0) < 1\} = (0, T_*(\beta, \tilde{w}_0))$ (which equals $(0, \infty)$ when $\tilde{w}_0 \le g(\beta)$), rather than for all $t > 0$.
- **Resolution in Formalization**: Formalized Proposition 5.3(iii) (`blowup_dichotomy_of_conjecture` in `Papers/arxiv_2508_07268/BlowUp.lean`) with the explicit pre-blow-up domain hypothesis `nondimSol β w₁ t < 1` (while keeping the threshold comparison $z(t; \beta, g(\beta)) < z(t; \tilde{\beta}, g(\tilde{\beta}))$ unconditional for all $t > 0$), proved the post-blow-up sign reversal under Conjecture 3.3 in `erratum_prop53_blowup_domain_counterexample`, and proved the conjecture-free counterexample and nonexistence of a global positive solution at $\beta = 1, w_0 = 1/4, \tilde{w}_0 = 3/4, t = 2$ in `erratum_prop53_unconditional_counterexample`.

## Source & Attribution

- **Title**: *Threshold dynamics in time-delay systems: polynomial $\beta$-control in a pressing process and connections to blow-up*
- **Author(s)**: Masato Kimura, Hirotaka Kuma, Yikan Liu, Kazunori Matsui, Masahiro Yamamoto, Zhenxing Yang
- **Copyright**: Copyright © 2025 Masato Kimura, Hirotaka Kuma, Yikan Liu, Kazunori Matsui, Masahiro Yamamoto, Zhenxing Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.07268 (`arXiv:2508.07268v2`, compiled source `beta-control-v5_arxiv.tex`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode); see `SOURCE_LICENSE.txt`.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean Namespace & Axiom Footprint**: All declarations live in `Papers.arxiv_2508_07268` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Open Conjecture 3.3 is formalized as an explicit `Prop` hypothesis `OvershootThresholdConjecture` passed as an argument where assumed by the paper.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2508_07268.OvershootThresholdConjecture` (Conjecture 3.3, passed as an explicit `Prop` hypothesis to `thresholdVel`, `blowup_dichotomy_of_conjecture`, and `erratum_prop53_blowup_domain_counterexample`).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2508_07268.lean` | Root re-export umbrella for the entire formalization. |
| `Papers/arxiv_2508_07268/Model.lean` | Dimensional velocity law Eq. (2.1), DDE systems Eq. (3.1) and Eqs. (2.3)–(2.4), nondimensional system Eq. (3.3), regularity/monotonicity lemmas, and scaling equivalence Eq. (3.2). |
| `Papers/arxiv_2508_07268/NondimDynamics.lean` | Stepwise construction `nondimSol`, global existence and uniqueness (Theorem 3.1, plus dimensional corollaries), closed-form integration on $[1, 2]$, strict crossing / non-plateau behavior at threshold $u = 1$ (Theorem 3.2), and unconditional crossing witness `exists_nondimSol_crossing_beta_one`. |
| `Papers/arxiv_2508_07268/ConjectureAndControl.lean` | Explicit Euler scheme Eq. (3.6), Conjecture 3.3 (`OvershootThresholdConjecture`), initial-velocity monotonicity on $(0, 2]$ (Proposition 3.4), constrained $\beta$-control Eq. (4.2), Problems 4.1 and 4.2 (with difference-quotient identities), and Remark 4.3 travel-time bounds and examples. |
| `Papers/arxiv_2508_07268/BlowUp.lean` | Reciprocal transform $z = (1 - u)^{-1}$, local and global existence/uniqueness for Eq. (5.1), exact blow-up rate Eq. (5.2) (Theorem 5.1), Remark 5.2, threshold dichotomy and comparison (Proposition 5.3), unconditional non-vacuity witness, and counterexamples documenting the two formalization notes. |

## Paper-to-Lean Fidelity Table

| Paper Item | Source Location | Lean Declaration | Module | Status | Axioms | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Velocity feedback Eq. (2.1) | Sec. 2, Eq. (2.1) | `pressVelocity` | `Model.lean` | Formalized | Standard Lean axioms | $V(X) = v_0 \lvert (\ell - X)/\ell \rvert^\beta$ |
| Dimensional press DDE Eq. (3.1) | Sec. 3.1, Eq. (3.1) | `IsDimensionalPressSol`, `existsUnique_isDimensionalPressSol_on_Ici` | `Model.lean`, `NondimDynamics.lean` | Formalized | Standard Lean axioms | Classical $C^1([0, \infty))$ formulation, existence & uniqueness |
| Velocity DDE Eqs. (2.3)–(2.4) | Sec. 2, Eqs. (2.3)–(2.4) | `IsVelocityEquationSol`, `isVelocityEquationSol_iff_isDimensionalPressSol`, `exists_isVelocityEquationSol` | `Model.lean`, `NondimDynamics.lean` | Formalized | Standard Lean axioms | Exact equivalence with Eq. (3.1) and existence |
| Nondimensional DDE Eq. (3.3) | Sec. 3.1, Eq. (3.3) | `IsNondimSol`, `IsNondimSol.monotoneOn` | `Model.lean` | Formalized | Standard Lean axioms | Includes $C^1([0, \infty))$ and monotonicity |
| Rescaling Eq. (3.2) | Sec. 3.1, Eq. (3.2) | `nondimOfDim`, `dimOfNondim`, `isDimensionalPressSol_iff_isNondimSol` | `Model.lean` | Formalized | Standard Lean axioms | Exact $x(t) = \ell u(t/\tau)$, $w_0 = \tau v_0/\ell$ |
| Theorem 3.1 (Global existence & uniqueness) | Sec. 3.1, Theorem 3.1 | `nondimSol`, `existsUnique_isNondimSol_on_Ici` | `NondimDynamics.lean` | Formalized | Standard Lean axioms | Method of steps on $[0, n]$ for all $n \in \mathbb{N}$ |
| Closed-form solution on $[1, 2]$ | Sec. 3.3, proof of Prop. 3.4 | `nondimSol_eq_closed_form_Icc_one_two` | `NondimDynamics.lean` | Formalized | Standard Lean axioms | Exact integral evaluation on $[1, 2]$ |
| Theorem 3.2 | Sec. 3.1, Theorem 3.2 | `strict_crossing_of_threshold`, `IsNondimSol.strict_crossing`, `exists_nondimSol_crossing_beta_one` | `NondimDynamics.lean` | Formalized | Standard Lean axioms | $u < 1$ on $[a, a+1]$ and $u(t_*) = 1 \implies u'(t_*) > 0$, $u < 1$ on $[a, t_*)$, $u > 1$ on $(t_*, b]$; unconditional witness at $\beta = 1, w_0 = 3/4$ |
| Explicit Euler scheme Eq. (3.6) | Sec. 3.2, Eq. (3.6) | `eulerStepNondim`, `eulerStepNondim_diff_quot`, `eulerStepNondim_monotone` | `ConjectureAndControl.lean` | Formalized | Standard Lean axioms | Step size $\Delta t = 1/N$ |
| Conjecture 3.3 | Sec. 3.3, Conjecture 3.3 | `IsOvershootThreshold`, `OvershootThresholdConjecture`, `thresholdVel` | `ConjectureAndControl.lean` | Formalized as `Prop` | Standard Lean axioms | Unproved conjecture stated as explicit `Prop` hypothesis |
| Proposition 3.4 (Monotonicity on $(0, 2]$) | Sec. 3.3, Proposition 3.4 | `nondimSol_strictMono_w₀_Ioc_zero_two`, `isNondimSol_strictMono_w₀_Ioc_zero_two` | `ConjectureAndControl.lean` | Formalized | Standard Lean axioms | Proved via closed form on $[1, 2]$ and MVT |
| Constrained velocity Eq. (4.2) | Sec. 4, Eq. (4.2) | `thresholdStroke`, `constrainedInitVel`, `constrainedPressVelocity` | `ConjectureAndControl.lean` | Formalized | Standard Lean axioms | Piecewise branch theorems included |
| Problem 4.1 (Eq. (4.3)) | Sec. 4, Problem 4.1 | `eulerStepOldPress`, `eulerStepOldPress_diff_quot`, `eulerStepOldPress_monotone` | `ConjectureAndControl.lean` | Formalized | Standard Lean axioms | Linear control Euler recurrence |
| Problem 4.2 (Eq. (4.4)) | Sec. 4, Problem 4.2 | `eulerStepNewPress`, `eulerStepNewPress_diff_quot`, `eulerStepNewPress_eq_dim_eulerStepNondim` | `ConjectureAndControl.lean` | Formalized | Standard Lean axioms | Constrained $\beta$-control Euler recurrence |
| Remark 4.3 (Ideal reach & stop times) | Sec. 4, Remark 4.3 | `idealReachTime`, `idealStopTime`, `idealReachTime_le_of_constrained_reach`, `idealStopTime_example_100`, `idealStopTime_example_1000` | `ConjectureAndControl.lean` | Formalized | Standard Lean axioms | $\max\{\tau, \ell/v_{\max}\}$ lower bound, $+\tau$ delay bound, and numerical instances |
| Blow-up DDE Eq. (5.1) | Sec. 5, Eq. (5.1) | `invTransform`, `uninvTransform`, `IsBlowupDdeSol`, `IsGlobalBlowupDdeSol`, `blowupSol`, `isBlowupDdeSol_eqOn`, `isGlobalBlowupDdeSol_eqOn` | `BlowUp.lean` | Formalized | Standard Lean axioms | Existence and uniqueness via $z = (1 - u)^{-1}$ |
| Theorem 5.1 (Eq. (5.2)) | Sec. 5, Theorem 5.1 | `blowup_asymptotics`, `nonvacuity_blowup_asymptotics_and_remark52` | `BlowUp.lean` | Formalized | Standard Lean axioms | $z(t) = c/(t_* - t) + o(1/(t_* - t))$ as $t \to t_*^-$; unconditional witness |
| Remark 5.2 (Reduction back to Eq. (3.4)) | Sec. 5, Remark 5.2 | `blowup_to_nondim_near_blowup`, `nonvacuity_blowup_asymptotics_and_remark52` | `BlowUp.lean` | Formalized | Standard Lean axioms | Recovers $u(t) = 1 - z(t)^{-1} \in (0, 1)$ near $t_*^-$ |
| Proposition 5.3 | Sec. 5, Proposition 5.3 | `blowup_dichotomy_of_conjecture` | `BlowUp.lean` | Formalized | Standard Lean axioms | Conditional on `OvershootThresholdConjecture` |
