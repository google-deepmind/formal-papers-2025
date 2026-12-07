# On the $L^p$ Norms of Random Exponential Sums and the Metric Domination Principle over the Simple Random Walk

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yunfan Zhao, *On the $L^p$ Norms of Random Exponential Sums and the Metric Domination Principle over the Simple Random Walk* (`arXiv:2512.16124v2`, dated 2026-10-12), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All numbered definitions, lemmas, propositions, and theorems in `Lp_norm.tex` (`arXiv:2512.16124v2`, Definitions 2.1–3.2, Lemmas 2.3–5.6, Propositions 2.6–5.5, and Theorem 6.1) hold verbatim as stated. Three minor intermediate proof-step / prose inaccuracies in the exposition are noted and repaired in the formalization:

1. **Missing constant in intermediate step of Theorem 6.1's proof (`Lp_norm.tex:1372-1375`, `arXiv:2512.16124v2`):**
   When invoking Proposition 5.5 (`prop:The strict metric domination principle`), the displayed inequality
   $$\mathbb{E}[\|S_A(\mathbf{1}, y)\|_2^2] \le \mathbb{E}[\|S_{I_M}(\mathbf{1}, y)\|_2^2]$$
   omits the universal constant $C > 0$. Without a factor $C > 1$, the inequality fails already for $A = \{1, 3\}$ and $I_2 = \{1, 2\}$, where $\mathbb{E}[\|S_A(\mathbf{1}, \cdot)\|_2^2] = 2 + 2K(2) = 3 > 2 = 2 + 2K(1) = \mathbb{E}[\|S_{I_2}(\mathbf{1}, \cdot)\|_2^2]$ (`Papers.arxiv_2512_16124.expected_torusL2Energy_pair_one_three_gt_interval`).
   **Repair:** Retain the explicit constant $C = \max(9, 4\sqrt{2}(\tfrac{1}{2} + 4 C_{RW}))$ from Proposition 5.5 (`metricDominationConst`), which yields Theorem 6.1 verbatim with $C_p = 5 C$ (`main_randomExpSum_Lp_estimate_uniform`).

2. **Collision-ignoring Parseval identity in Theorem 6.1's proof (`Lp_norm.tex:1364`, `arXiv:2512.16124v2`):**
   The proof remark states that orthogonality on $\mathbb{T}$ gives $\|S_A(a, y)\|_2^2 = \sum_{j \in A} |a_j|^2$. Because the simple random walk can backtrack and produce frequency collisions $R(j, \omega) = R(k, \omega)$ for $j \ne k$, this identity fails in general: for $A = \{1, 3\}$, $a \equiv 1$, and any realization $\omega$ with $\omega_2 = 1$ and $\omega_3 = -1$, we have $R(1, \omega) = R(3, \omega)$ and $\|S_A(1, \cdot, \omega)\|_2^2 = 4 \ne 2 = \sum_{j \in A} |a_j|^2$ (`Papers.arxiv_2512_16124.exists_torusL2Energy_ne_sum_norm_sq`).
   **Repair:** The required majorization $\|S_A(a, \cdot, \omega)\|_2^2 \le \|S_A(1, \cdot, \omega)\|_2^2$ holds unconditionally by Lemma 3.4 (`torusL2Energy_le_one`), which already accounts for collisions via $\delta(j, k) = \mathbf{1}_{R(j,\omega) = R(k,\omega)}$.

3. **Non-monotonicity of the discrete collision kernel $K(d)$ (`Lp_norm.tex:96, 1419`, `arXiv:2512.16124v2`):**
   The Introduction and Conclusion describe $K(d) = \mathbb{P}(R_d = 0)$ informally as decaying monotonically / non-increasing, whereas $K(d)$ vanishes at odd integers and is positive at even integers: $K(1) = 0 < \tfrac{1}{2} = K(2)$ (`Papers.arxiv_2512_16124.not_antitone_collisionKernel`).
   **Repair:** As in the paper's actual proof of Proposition 5.5 (`Lp_norm.tex:1132-1153`), the formalization majorizes $K(d) \le \Psi(d) = d^{-1/2}$ on $(0, \infty)$ before applying Proposition 4.3 (`pairwise_interaction_domination`).

## Source & Attribution

- **Title**: *On the $L^p$ Norms of Random Exponential Sums and the Metric Domination Principle over the Simple Random Walk*
- **Author(s)**: Yunfan Zhao
- **Copyright**: Copyright © 2026 Yunfan Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.16124 (`arXiv:2512.16124v2`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, and theorems in Sections 2–6 of `Lp_norm.tex` (`arXiv:2512.16124v2`, 2026-10-12) under standard Lean axioms. All numbered statements (Definitions 2.1–3.2, Lemmas 2.3–5.6, Propositions 2.6–5.5, and Theorem 6.1) hold verbatim as stated; minor intermediate proof-step slips inside the proof of Theorem 6.1 and informal monotonicity prose are recorded with formal witnesses and repairs in `## Formalization Notes`.

- **Probability Space & Simple Random Walk** (`Papers/arxiv_2512_16124/RandomWalk.lean`): models the Rademacher product space $\Omega = \{-1, 1\}^{\mathbb{N}}$ via `MeasureTheory.Measure.infinitePi`, constructs $R_n = \sum_{i=1}^n X_i$, evaluates $|A_d|$ and the collision kernel $K(d) = \mathbb{P}(R_d = 0)$ in terms of central binomial coefficients, and establishes the inductive upper bound $\binom{2n}{n} 4^{-n} \le (2n+1)^{-1/2}$ and decay $K(d) \le C_{RW} d^{-1/2}$ for $d \ge 1$.
- **Torus Harmonic Analysis & $L^p$ Interpolation** (`Papers/arxiv_2512_16124/TorusInterpolation.lean`): models $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ via `AddCircle (1 : ℝ)` with normalized Haar probability measure `AddCircle.haarAddCircle`, bridges `torusLpEnergy` to Mathlib's `MeasureTheory.eLpNorm` (`torusLpEnergy_eq_eLpNorm_rpow`), establishes measurability of $\omega \mapsto \sup_{a \in D} \|S_A(a, \cdot, \omega)\|_{L^p(\mathbb{T})}^p$ via compactness and separability of the unit polydisc $D$, proves strict $L^2$ energy majorization by $a \equiv 1$ via character orthogonality, and proves the $L^\infty$–$L^2$ interpolation inequality for $p \in [2, \infty)$.
- **Combinatorial Order & Pairwise Interaction Domination** (`Papers/arxiv_2512_16124/CombinatorialDomination.lean`): establishes existence and uniqueness of the strictly order-preserving bijection $\phi : I_M \simeq_o A$, index distance majorization $\phi(k) - \phi(j) \ge k - j$, and domination of pairwise interaction sums for any antitone kernel on $(0, \infty)$ over arbitrary finite $A \subset \mathbb{N}$ by those over $I_{|A|} = \{1, \dots, |A|\}$.
- **Metric Domination Principle & Main $L^p$ Estimate** (`Papers/arxiv_2512_16124/MetricDomination.lean`): establishes the discrete harmonic sum bound $\sum_{d=1}^{M-1} d^{-1/2} \le 2M^{1/2}$, exact expected $L^2$ energy expansion, inductive central binomial minorization $\binom{2n}{n} 4^{-n} \ge \frac{1}{2\sqrt{n}}$, lower and upper bounds of order $M^{3/2}$ on $\mathbb{E}[\|S_{I_M}(1, \cdot)\|_{L^2(\mathbb{T})}^2]$, the strict metric domination principle $\mathbb{E}[\|S_A(1, \cdot)\|_{L^2(\mathbb{T})}^2] \le C\,\mathbb{E}[\|S_{I_{|A|}}(1, \cdot)\|_{L^2(\mathbb{T})}^2]$, and the main universal estimate $\mathbb{E}[\sup_{|a_j| \le 1} \|S_A(a, \cdot)\|_{L^p(\mathbb{T})}^p] \le C_p |A|^{p - 1/2}$ for all $p \in [2, \infty)$ (both via `supTorusLpEnergy` and directly via `MeasureTheory.eLpNorm`), together with explicit sharpness witnesses for the proof-step remarks in `## Formalization Notes`.

## Source-to-Lean Correspondence

| Paper Item (`Lp_norm.tex`) | Lean Declaration (`namespace Papers.arxiv_2512_16124`) | Module |
|:--- |:--- |:--- |
| Definition 2.1 (Cylinder sets on $\{-1,1\}^{\mathbb{N}}$) | `RademacherStep`, `WalkSpace`, `cylinderSet`, `walkMeasure` | `RandomWalk.lean` |
| Definition 2.2 (Simple Random Walk) | `walkStep`, `simpleRandomWalk` | `RandomWalk.lean` |
| Lemma 2.3 (`lem:Measure of Finite Sum Projections`) | `walkMeasure_finiteSum_eq_zero` | `RandomWalk.lean` |
| Lemma 2.4 (`lem:Cardinality of Balanced Sequences`) | `card_balancedSequences_odd`, `card_balancedSequences_even` | `RandomWalk.lean` |
| Lemma 2.5 (`lem:Strict Inductive Majorization of the Central Binomial Coefficient`) | `centralBinom_mul_four_pow_le` | `RandomWalk.lean` |
| Proposition 2.6 (`prop:Strict Evaluation of the Collision Probability Kernel`) | `collisionKernel_odd`, `collisionKernel_even`, `collisionKernel_le_rpow`, `collisionKernel_le_decay` | `RandomWalk.lean` |
| Definition 3.1 (Random exponential sum) | `randomExpSum`, `randomExpSumOn`, `randomExpSumOn_restrict` | `TorusInterpolation.lean` |
| Definition 3.2 (Torus and Haar measure) | `Torus`, `torusHaar`, `integral_torusHaar_eq_intervalIntegral`, `torusLpEnergy_eq_eLpNorm_rpow` | `TorusInterpolation.lean` |
| Lemma 3.3 (`lem:Measurability of the Supremum`) | `measurable_supTorusLpEnergy` | `TorusInterpolation.lean` |
| Lemma 3.4 (`lem:strict majorization of the energy`) | `torusL2Energy_le_one` | `TorusInterpolation.lean` |
| Proposition 3.5 (`prop:Interpolation and Bound on the Torus`) | `expected_supTorusLpEnergy_le` | `TorusInterpolation.lean` |
| Lemma 4.1 (`lem:Unique Strictly Order-Preserving Bijection`) | `orderPreservingEnum`, `existsUnique_strictMono_bijection` | `CombinatorialDomination.lean` |
| Lemma 4.2 (`lem:Distance Majorization by Indices`) | `orderPreservingEnum_sub_ge`, `orderPreservingEnum_sub_ge_real` | `CombinatorialDomination.lean` |
| Proposition 4.3 (`prop:Pairwise Interaction Domination`) | `pairwise_interaction_domination`, `pairwise_interaction_domination_indexed` | `CombinatorialDomination.lean` |
| Lemma 5.1 (`lem:Lebesgue majorization of the discrete collision kernel`) | `sum_rpow_neg_half_le`, `sum_rpow_neg_half_le_all` | `MetricDomination.lean` |
| Lemma 5.2 (`lem:expected energy identity`) | `expected_torusL2Energy_eq`, `expected_torusL2Energy_eq_indexed`, `expected_torusL2Energy_eq_collisionKernel`, `expected_interval_torusL2Energy_eq` | `MetricDomination.lean` |
| Lemma 5.3 (`lem:Strict inductive minorization of the central binomial coefficient`) | `centralBinom_mul_four_pow_ge` | `MetricDomination.lean` |
| Lemma 5.4 (`lem:Strict lower bound for the interval energy`) | `expected_interval_torusL2Energy_ge` | `MetricDomination.lean` |
| Proposition 5.5 (`prop:The strict metric domination principle`) | `metricDominationConst`, `metric_domination_principle` | `MetricDomination.lean` |
| Lemma 5.6 (`lem:ExpectedUpper Bound for Intervals`) | `expected_interval_torusL2Energy_le` | `MetricDomination.lean` |
| Theorem 6.1 (`thm:Main Estimate for Random Exponential Sums`) | `main_randomExpSum_Lp_estimate_uniform`, `main_randomExpSum_Lp_estimate`, `main_randomExpSum_Lp_estimate_eLpNorm` | `MetricDomination.lean` |
| Proof-step sharpness notes (see `## Formalization Notes`) | `not_antitone_collisionKernel`, `expected_torusL2Energy_pair_one_three_gt_interval`, `exists_torusL2Energy_ne_sum_norm_sq` | `MetricDomination.lean` |
