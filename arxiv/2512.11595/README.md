# On a tree of rational functions related to continued fractions (`arXiv:2512.11595v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This formalization establishes all sound definitions, propositions, lemmas, and main theorems (Theorems 1.1, 1.2, and 3.1, plus repaired Proposition 2.1) of Niels Langeveld and David Ralston, *On a tree of rational functions related to continued fractions* (`arXiv:2512.11595v1`), **under standard Lean axioms**, while **refuting Lemma 2.9** (`FirstDraft.tex:668–696`) with a compiling counterexample and non-vacuity witness under standard Lean axioms (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *On a tree of rational functions related to continued fractions*
- **Author(s)**: Niels Langeveld, David Ralston
- **Copyright**: Copyright © 2025 Niels Langeveld, David Ralston (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.11595 (`arXiv:2512.11595v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the sound results of Niels Langeveld and David Ralston, *On a tree of rational functions related to continued fractions* (`arXiv:2512.11595v1`, `FirstDraft.tex`), **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero `sorry`s.

All sound definitions, propositions, lemmas, main theorems (Theorems 1.1, 1.2, and 3.1), and explicit irrational examples ($x = \sqrt{2}$ and $x = 1 + \frac{1}{2}\sqrt{14}$) are formalized on canonical shared carriers (`ℤ[X]`, `ℚ[X]`, `RatFunc ℚ`, `GenContFract.genGaussMeasure`, `TauCeti.Polylog.polylog`, `MeasureTheory.kolmogorovSinaiEntropy`, `MeasureTheory.BilateralExtension`, `MeasureTheory.IsMeasurablyIsomorphic`), with all declarations strictly inside `namespace Papers.arxiv_2512_11595`. Verified discrepancies in `arXiv:2512.11595v1`—including the refutation of Lemma 2.9 and the Case 1 repairs of Proposition 2.1(2) and the proof of Proposition 3.4—are documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Coverage | Main Formalized Results |
| :--- | :--- | :--- |
| [`Papers.arxiv_2512_11595`](Papers/arxiv_2512_11595/) | Full paper | Public re-export of all 16 modules |
| [`ForwardTree.lean`](Papers/arxiv_2512_11595/ForwardTree.lean) | Sec. 1, Sec. 2.1, Fig. 1, Lemma 2.2, Prop. 2.5 | `forwardPhi0`, `forwardPhi1`, `forwardVertex`, `forwardBracket`, `IsReducedFareyPair`, `forwardVertex_props`, `forwardFareyMap`, `forwardGaussMap`, `forwardGaussMap_eq_farey_iter` |
| [`ForwardWronskian.lean`](Papers/arxiv_2512_11595/ForwardWronskian.lean) | Sec. 2.3, Prop. 2.6 | `fareyWronskian`, `IsFareyWronskianPair`, `deriv_evalForwardTree_pos`, `mul_deriv_evalForwardTree_le`, `mul_deriv_evalForwardTree_eq_iff_eval` |
| [`ForwardRootOrdering.lean`](Papers/arxiv_2512_11595/ForwardRootOrdering.lean) | Sec. 2.3, Prop. 2.7 | `IsAlternatingRootOrdering`, `forwardVertex_rootOrdering`, `vertexPoles`, `vertexRoots`, `evalForwardTree_eq_prod_div`, monotonicity of $x + v(x)$ |
| [`ForwardContinuedFractions.lean`](Papers/arxiv_2512_11595/ForwardContinuedFractions.lean) | Sec. 2.2, Prop. 2.3, Prop. 2.4, Thm. 1.1, $x = \sqrt{2}$ | `tendsto_forwardNum_div_forwardDen_of_lt_one`, `tendsto_forwardConvergent`, `finite_expansion_rat_iff_pnat`, `forwardTree_thm1_part1`, `forwardTree_thm1_part2`, `forwardTree_nonintersect`, `forwardBracket_two_three_sqrt_two` |
| [`ForwardInvariantMeasure.lean`](Papers/arxiv_2512_11595/ForwardInvariantMeasure.lean) | Sec. 2.1, Prop. 2.1(1) | `measurePreserving_forwardGaussMap` ($x > 0$), `IsExactEndomorphism`, inverse branches `forwardBranch`, `forwardBranchIter` |
| [`ForwardCylinders.lean`](Papers/arxiv_2512_11595/ForwardCylinders.lean) | Sec. 2.1, Prop. 2.1(1) | `forwardContinuants`, `forwardCylinder`, chain-rule product derivative, $1/F_{n+1}^2$ diameter decay |
| [`ForwardErgodic.lean`](Papers/arxiv_2512_11595/ForwardErgodic.lean) | Sec. 2.1, Prop. 2.1(1) ($x \ge 1$) | `bounded_distortion_forwardCylinder`, `isExactEndomorphism_forwardGaussMap`, `ergodic_forwardGaussMap` |
| [`ForwardEntropyIntegral.lean`](Papers/arxiv_2512_11595/ForwardEntropyIntegral.lean) | Sec. 2.1, Prop. 2.1(2) integral/$\mathrm{Li}_2$ | `paperLi2`, `forwardEntropy`, `integral_log_div_sq_div_add_eq`, `forwardEntropy_pos`, `printed_entropy_formula_false_at_one` |
| [`ForwardEntropy.lean`](Papers/arxiv_2512_11595/ForwardEntropy.lean) | Sec. 2.1, Prop. 2.1(2) upper bound | `forwardTruncPartition`, `forwardLogObs`, `kolmogorovSinaiEntropy_forwardGaussMap_le` ($x \ge 1$) |
| [`ForwardNaturalExtension.lean`](Papers/arxiv_2512_11595/ForwardNaturalExtension.lean) | Sec. 2.1, Prop. 2.1(3) | `ForwardNatExtSpace`, `natExtMeasure`, marginals, `forwardNatExtMap`, `backwardNatExtMap`, `measurePreserving_forwardNatExtMap`, `measurePreserving_backwardNatExtMap` |
| [`ForwardNaturalExtensionIsomorphism.lean`](Papers/arxiv_2512_11595/ForwardNaturalExtensionIsomorphism.lean) | Sec. 2.1, Prop. 2.1(1) & (3) | `isMeasurablyIsomorphic_forwardNatExtMap` ($x > 0$), `ergodic_forwardNatExtMap`, `ergodic_backwardNatExtMap` ($x \ge 1$), `[0, 1]`-subtype bridge `forwardGaussMapIcc`, `genGaussMeasureIcc`, `isExactEndomorphism_forwardGaussMapIcc`, `ergodic_forwardGaussMapIcc` |
| [`ForwardEntropyLower.lean`](Papers/arxiv_2512_11595/ForwardEntropyLower.lean) | Sec. 2.1, Prop. 2.1(2) equality | `le_kolmogorovSinaiEntropy_forwardGaussMap`, `kolmogorovSinaiEntropy_forwardGaussMap`, `kolmogorovSinaiEntropy_forwardGaussMapIcc`, `kolmogorovSinaiEntropy_forwardGaussMap_eq_integral`, `kolmogorovSinaiEntropy_forwardGaussMap_eq_dilogarithm` |
| [`ForwardSubtreePoles.lean`](Papers/arxiv_2512_11595/ForwardSubtreePoles.lean) | Sec. 2.3, Lemma 2.8, Lemma 2.9 | `subtreeRightPoles`, `tendsto_subtreeRightPoles_zero`, `tendsto_subtreeRightPoles_succ`, `not_tendsto_twoRepeat_largestPole_zero`, `lemma2_9_statement_false`, `lemma2_9_standing_hypotheses_nonvacuous` |
| [`ForwardPoleDensity.lean`](Papers/arxiv_2512_11595/ForwardPoleDensity.lean) | Sec. 2.3, Lemmas 2.10–2.11, Thm. 1.2, $x = 1 + \frac{1}{2}\sqrt{14}$ | `nextPoleDigit`, `poleInInterval`, `nextPoleDigit_pole_isGreatest`, `two_le_nextPoleDigit_wSeq`, `Iic_neg_one_subset_closure_subtree_poles`, `forwardBracket_six_two_sqrt_fourteen` |
| [`BackwardTree.lean`](Papers/arxiv_2512_11595/BackwardTree.lean) | Sec. 3, Prop. 3.4 | `backwardGaussMap`, `backwardFareyMap`, `backwardTreeRatFunc`, `evalBackwardTree`, `eval_backwardTreeRatFunc_eq`, `evalBackwardTree_injective`, `thm_backwardcf_part1_lt_one`, `dense_backwardDenominatorRoots_unitCircle`, `printed_rightSpine_root_formula_false` |
| [`BackwardContinuedFractions.lean`](Papers/arxiv_2512_11595/BackwardContinuedFractions.lean) | Sec. 3, Props. 3.2–3.3, Thm. 3.1 | `backwardContinuantPair`, `tendsto_backwardNum_div_backwardDen_iff`, `finite_backwardExpansion_rat_iff_pnat`, `backwardTree_thm3_1_part1`, `backwardTree_thm3_1_part2` |

## Formalization Notes

The following three statement/proof discrepancies were identified and verified in `arXiv:2512.11595v1` (`FirstDraft.tex`) during formalization. Each discrepancy has a compiling counterexample theorem in Lean 4 under the paper's standing assumptions, together with the corrected theorem where applicable. Two minor notation clarifications are also recorded below.

### 1. Proposition 2.1(2): Leading Constant in the Rokhlin Entropy Formula (`FirstDraft.tex:300–310`)

- **Printed statement (`arXiv:2512.11595v1`)**: Proposition 2.1(2) states that for $x \ge 1$, the entropy of $T_x$ is
  $$h(T_x) = \frac{\frac{\pi^2}{3} + 2\,\mathrm{Li}_2(x+1) + \ln(x+1)\ln(x)}{\ln\bigl(\frac{x+1}{x}\bigr)},$$
  where $\mathrm{Li}_2(x) = \int_0^x \frac{\log t}{1 - t}\,dt$.
- **Discrepancy**: With the normalization $\mathrm{Li}_2(y) = \int_0^y \frac{\log t}{1 - t}\,dt$ (`paperLi2`), evaluating at $x = 1$ gives $\mathrm{Li}_2(2) = -\frac{\pi^2}{4}$, so the printed numerator evaluates to $\frac{\pi^2}{3} + 2\bigl(-\frac{\pi^2}{4}\bigr) + \log 2 \cdot \log 1 = -\frac{\pi^2}{6} < 0$, producing $-\frac{\pi^2}{6 \log 2} < 0$ instead of the positive Rokhlin entropy $\frac{\pi^2}{6 \log 2}$ of the classical Gauss map. The constant $\frac{\pi^2}{3}$ matches replacing $\int_0^{x+1}$ by $\int_1^{x+1}$, because $2 \int_0^1 \frac{\log t}{1 - t}\,dt = -\frac{\pi^2}{3}$.
- **Counterexample (`ForwardEntropyIntegral.lean`)**: `Papers.arxiv_2512_11595.printed_entropy_formula_false_at_one` proves at $x = 1$ that the printed expression equals $-\frac{\pi^2}{6 \log 2} < 0$, whereas the true Rokhlin integral equals $+\frac{\pi^2}{6 \log 2} > 0$.
- **Repaired formalization (`ForwardEntropyIntegral.lean`, `ForwardEntropyLower.lean`)**: `forwardEntropy`, `kolmogorovSinaiEntropy_forwardGaussMap`, `kolmogorovSinaiEntropy_forwardGaussMapIcc`, and `kolmogorovSinaiEntropy_forwardGaussMap_eq_dilogarithm` establish the exact equality using $\frac{2\pi^2}{3} + 2\,\mathrm{Li}_2(x+1) + \log(x+1)\log x$ (equivalently $\frac{\pi^2}{3} + 2\int_1^{x+1} \frac{\log t}{1-t}\,dt + \log(x+1)\log x$ in `integral_log_div_sq_div_add_eq_Icc_one`).

### 2. Section 2.3, Lemma 2.9 (`FirstDraft.tex:668–696`)

- **Printed statement (`arXiv:2512.11595v1`)**: Lemma 2.9 asserts that for any vertex $v = [a_1, \ldots, a_k]_x$, the largest pole $\hat{s}_1(N)$ of $(\Phi_1 \circ \Phi_0)^N(v) = [2, \ldots, 2, a_1, \ldots, a_k]_x$ satisfies $\lim_{N \to \infty} \hat{s}_1(N) = 0$.
- **Discrepancy**: For the root vertex $v = [2]_x = x / (x + 1)$ (`forwardRoot`), every pole of $(\Phi_1 \circ \Phi_0)^N(v)$ remains bounded strictly below $-1/6$ for all $N \in \mathbb{N}$ (in fact, $\hat{s}_1(N)$ converges to $-3 + 2\sqrt{2} \approx -0.17157$). In the proof (`FirstDraft.tex:677`), the step
  $$-(x+1) = \frac{x - r_1}{x - s_1} \cdot \frac{(x - r_2)\cdots(x - r_n)}{(x - s_2)\cdots(x - s_n)} < \frac{x - r_1}{x - s_1}$$
  replaces $(x - r_i)/(x - s_i) \in (0, 1)$ by $1$, which reverses the inequality because the remaining factor $(x - r_1)/(x - s_1) = x / (x - s_1)$ is negative on $(s_1, 0)$.
- **Counterexample (`ForwardSubtreePoles.lean`)**: `Papers.arxiv_2512_11595.twoRepeat_den_pos_and_rat_mem_Icc` shows inductively that on $[-1/6, 0]$ the denominator of $(\Phi_1 \circ \Phi_0)^N(x / (x + 1))$ is bounded below by $\frac{5}{6}(1/2)^N > 0$; `Papers.arxiv_2512_11595.twoRepeat_largestPole_lt` shows the largest pole stays strictly below $-1/6$; `Papers.arxiv_2512_11595.not_tendsto_twoRepeat_largestPole_zero` and `Papers.arxiv_2512_11595.lemma2_9_statement_false` directly refute $\lim_{N \to \infty} \hat{s}_1(N) = 0$ under standard Lean axioms; and `Papers.arxiv_2512_11595.lemma2_9_standing_hypotheses_nonvacuous` verifies that all Section 2.3 standing hypotheses hold jointly on both $[2]_x$ and $[2, 2]_x$.
- **Downstream impact**: None—no downstream theorems were omitted. Theorem 1.2 does not depend on Lemma 2.9 and is formalized in full (`Iic_neg_one_subset_closure_subtree_poles` in [`ForwardPoleDensity.lean`](Papers/arxiv_2512_11595/ForwardPoleDensity.lean)); only the heuristic remark at `FirstDraft.tex:781–783` references Lemma 2.9 as motivation for a speculative extension of Theorem 1.2 to $(-1, 0]$.

### 3. Section 3, Proposition 3.4 Proof: Root Formula on the Unit Circle (`FirstDraft.tex:974`)

- **Printed proof (`arXiv:2512.11595v1`)**: While Proposition 3.4 itself (density of backward-tree denominator roots on the unit circle) holds, the proof computes $\Phi_1^n(1/(x+1)) = 1 / \sum_{j=0}^{n+1} x^j$ and writes its roots as $\{x = e^{k \pi i / n} : k \in \{1, \ldots, n + 1\}\}$.
- **Discrepancy**: Because $(x - 1)\sum_{j=0}^{n+1} x^j = x^{n+2} - 1$, the roots of $\sum_{j=0}^{n+1} x^j$ are the nontrivial $(n + 2)$-th roots of unity $e^{2 \pi i k / (n + 2)}$ for $k \in \{1, \ldots, n + 1\}$, not $e^{k \pi i / n}$. At $n = 1, k = 1$, $e^{\pi i} = -1$ evaluates $1 + x + x^2$ to $1 \ne 0$.
- **Counterexample (`BackwardTree.lean`)**: `Papers.arxiv_2512_11595.printed_rightSpine_root_formula_false` proves at $n = 1, k = 1$ that $\zeta = e^{\pi i} = -1$ evaluates the denominator $1 + x + x^2$ of `backwardTreeRatFunc [true]` to $1 \ne 0$.
- **Repaired formalization (`BackwardTree.lean`)**: `isRoot_rightSpineDenom_rootOfUnity` and `dense_backwardDenominatorRoots_unitCircle` verify the $(n+2)$-th roots of unity $e^{2\pi i k / (n + 2)}$ and deduce density on `Metric.sphere (0 : ℂ) 1`.

### Minor Notation Clarifications

- **Section 2.3, Lemma 2.8 (`FirstDraft.tex:651–656`)**: The statement writes $\lim_{N \to \infty} \hat{s}'_i(N) = s_i$ for `i < n` (and $-\infty$ for `i = n + 1`) using reverse indexing $1 \le i \le n$; the limit $s_i$ holds for every $1 \le i \le n$ (`tendsto_subtreeRightPoles_succ` in `ForwardSubtreePoles.lean`, alongside `tendsto_subtreeRightPoles_zero` for the leftmost pole).
- **Section 2.1, Proposition 2.1(3) (`FirstDraft.tex:311`)**: The expression $\mathcal{T}_x(t, y) = (T_x(t), x/(d_1(t) + y))$ leaves $d_1(t)$ implicit in the statement; from the recursion $t = x / (x + a_1(t) - 1 + T_x(t))$ (`FirstDraft.tex:275`), $d_1(t) = x + a_1(t) - 1$ (`natExtD1` in `ForwardNaturalExtension.lean`).
