# T-SKM-Net: Trainable Neural Network Framework for Linear Constraint Satisfaction via Sampling Kaczmarz-Motzkin Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical theory of **T-SKM-Net** from `arXiv:2512.10461v1`.

## Formalization Notes

The notes below record statement discrepancies identified during the Lean 4 formalization of:

> Haoyu Zhu, Yao Zhang, Jiashen Ren, Qingchun Hou, *"T-SKM-Net: Trainable Neural Network Framework for Linear Constraint Satisfaction via Sampling Kaczmarz-Motzkin Method"*, `arXiv:2512.10461v1` (2025).

### 1. Assumption 5 (Open Non-Vanishing) Does Not Imply Zero Lebesgue Measure of Tie Events (Lemma 3)

#### Source Location (`arXiv:2512.10461v1`)

- `appendix/appendix.tex`, Appendix A.2.1, Assumption 5 (`\label{assump:tie}`, lines 251–254).
- `appendix/appendix.tex`, Appendix A.2, Lemma 3 (`\label{lem:tie}`, lines 294–307).
- `paper.tex`, Section 4.3, Assumption 1(5) (`\label{assump:regularity}`, line 334).

#### Note

In `arXiv:2512.10461v1`, Assumption 5 requires that for every fixed sampling path $\omega$, iteration step $k$, and distinct constraint indices $i \neq j$, the pairwise residual difference
$$(a_i(x) - a_j(x))^\top W_k(x, \omega) - (b_i(x) - b_j(x))$$
and the single-constraint residual
$$a_i(x)^\top W_k(x, \omega) - b_i(x)$$
do not vanish identically on any nonempty open subset of $\mathbb{R}^{n_{\mathrm{in}}}$.

In the proof of Lemma 3 (`\label{lem:tie}`, lines 301–307), the manuscript infers directly from this condition that each zero set defines a hypersurface of zero Lebesgue measure in $\mathbb{R}^{n_{\mathrm{in}}}$, concluding that the tie event $T_k(\omega)$ has Lebesgue measure zero. Under Assumptions 1–4 ($C^1$ regularity with uniformly bounded derivatives, uniform row-norm lower bounds, uniform norm bounds on $A$ and $b$, and $0 < \delta < 2$), however, a $C^1$ function with bounded derivative can be strictly positive on a dense set (such as $\mathbb{Q}$, hence never vanishing identically on any nonempty open set) while vanishing on a closed nowhere-dense set of positive Lebesgue measure (a fat-Cantor-type set). Consequently, literal Assumptions 1–5 do not by themselves imply Lemma 3.

#### Lean Counterexample

Module `Papers/arxiv_2512_10461/TrainabilityErrata.lean` constructs an explicit counterexample in dimension $n_{\mathrm{in}} = 1$, $p = m = 2$, $\delta = 1/2$ with $A(x) = I_2$ and $b(x) = (-(1 + g(x_0)), -1)^\top$, where $g \in C^1(\mathbb{R})$ is given by
$$g(t) = \sum_{n=0}^{\infty} 4^{-(n+3)}\,\psi\!\left(\frac{t - q_n}{2^{-(n+3)}}\right), \qquad \psi(s) = \max(0, 1 - s^2)^2,$$
for a surjection $n \mapsto q_n$ onto $\mathbb{Q}$:

- `counter_assumptions_1_to_4` proves that `(counterA, counterB, 1 / 2)` satisfies Assumptions 1–4 with `c = 1`, `L_A = 1`, `L_b = 1`, and `M = 2`.
- `counter_literal_assumption_5` proves that `(counterA, counterB, 1 / 2)` satisfies literal Assumption 5 (`HasOpenNonVanishingTieEvents counterA counterB (1 / 2)`).
- `counter_tieEventAt_volume_pos` proves that at step $k = 0$ and $\omega \equiv \{0, 1\}$, the tie event $T_0(\omega)$ contains $[0, 1] \setminus \bigcup_{n=0}^{\infty} B(q_n, 2^{-(n+3)})$ and therefore satisfies
  $$\mu(T_0(\omega)) \ge \frac{1}{2} > 0.$$
- `not_lemma3_from_literal_assumptions` states the formal refutation showing that Assumptions 1–4 together with `HasOpenNonVanishingTieEvents` do not imply `volume (tieEventAt A b δ ω k) = 0`.

#### Amended Statement

In `Papers/arxiv_2512_10461/Trainability.lean`:

- `HasOpenNonVanishingTieEvents` formalizes literal Assumption 5.
- `HasNonDegenerateTieEvents` extends `HasOpenNonVanishingTieEvents` with the condition that each pairwise tie locus $\{x : r_i(x, W_k(x, \omega)) = r_j(x, W_k(x, \omega))\}$ ($i \neq j$) and each activation-boundary locus $\{x : r_i(x, W_k(x, \omega)) = 0\}$ has Lebesgue measure zero (which holds automatically when $A$ and $b$ are real-analytic or satisfy regular-value transversality).
- Under `RegularityConditions` (incorporating `HasNonDegenerateTieEvents`), Lemma 3 (`volume_tieEventAt_eq_zero`, `volume_tieEventUnion_eq_zero`), Theorem 3 (`skm_trainability`, `skm_trainability_with_bound`), and Corollary 1 (`skm_composite_loss_unbiased_gradient`) are proved in full.
- `Papers/arxiv_2512_10461/TrainabilityWitness.lean` (`witness_regularityConditions`, `witness_trainability`) exhibits a multi-dimensional non-constant parameterized system jointly satisfying Assumptions 1–5 (both literal and repaired) and feasibility.

## Source & Attribution

- **Title**: *T-SKM-Net: Trainable Neural Network Framework for Linear Constraint Satisfaction via Sampling Kaczmarz-Motzkin Method*
- **Author(s)**: Haoyu Zhu, Yao Zhang, Jiashen Ren, Qingchun Hou
- **Copyright**: Copyright © 2025 Haoyu Zhu, Yao Zhang, Jiashen Ren, Qingchun Hou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.10461 (`arXiv:2512.10461v1`); DOI: https://doi.org/10.1609/aaai.v40i17.38459; arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical definitions, algorithm constructions, lemmas, theorems, and corollaries of the paper (Sections 3–4 and Appendix A) are mechanized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 3 & Theorem 1** (SKM iteration and $L_2$ projection bound $\mathbb{E}[d(z_k, z_0)] \le 2\,d(z_0, \mathcal{P})$).
- **Section 4.1–4.2, Algorithm 1, & Theorem 2** (Moore–Penrose equality projection, nullspace transformation, SKM subspace iteration, and $\mathbb{E}[d(z_k, y_0)] \le \sqrt{1 + 4\kappa(N)^2}\,d(y_0, P(y_0))$, reducing to $\sqrt{5}\,d(y_0, P(y_0))$ for SVD orthonormal bases).
- **Section 4.3, Appendix A.2, Assumptions 1–5, Lemmas 1–3, Theorem 3, & Corollary 1** (Fejér monotonicity and uniform bounds, exact Fréchet Jacobians and operator norm bounds, Lebesgue-nullness of tie/boundary events under amended Assumption 5, almost-everywhere differentiability, finite gradient variance, unbiased pathwise gradient estimation, and composite loss differentiation).
- **Source clarification / discrepancy witness & joint non-vacuity witness** (`TrainabilityErrata.lean` and `TrainabilityWitness.lean`; see `## Formalization Notes`).

Empirical benchmark experiments in Section 5 and Appendices B–C (L2 projection timing tables, synthetic QP benchmarks, IEEE 118-bus DCOPF, S\&P 500 portfolio allocation, and ablation plots) are computational evaluations rather than formal mathematical theorems and are not formalized here.

## Section-to-Module Map

| Paper Location (`arXiv:2512.10461v1`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 3.1–3.2; Sec. 4.3 Thm. 1; App. A.1.1 Thm. 1 | `Papers/arxiv_2512_10461/SKMProjection.lean` | `polyhedron`, `feasibleRegion`, `skmStep`, `skmIter`, `skmLyapunov_skmStep_le`, `skm_expected_dist_le_two_mul_infDist`, `integral_dist_skmIter_le_two_mul_infDist` |
| Sec. 4.1–4.2 Alg. 1; Sec. 4.3 Thm. 2; App. A.1.2 Thm. 2 | `Papers/arxiv_2512_10461/TSKMFramework.lean` | `equalityProj`, `transformedMatrix`, `transformedRhs`, `tskmIter`, `nullspaceCondNumber`, `tskm_expected_dist_le_sqrt_one_add_four_mul_cond_sq`, `tskm_expected_dist_le_sqrt_five_of_orthonormal` |
| Sec. 4.3 Assump. 1, Thm. 3; App. A.2 Assump. 1–5, Lem. 1–3, Thm. 3, Cor. 1 | `Papers/arxiv_2512_10461/Trainability.lean` | `HasOpenNonVanishingTieEvents`, `HasNonDegenerateTieEvents`, `RegularityConditions`, `norm_paramSkmIter_le_two_mul_of_mem_polyhedron`, `hasFDerivAt_skmActiveRowStep_param`, `volume_tieEventAt_eq_zero`, `skm_trainability`, `skm_trainability_with_bound`, `skm_composite_loss_unbiased_gradient` |
| Intended-domain witnesses for Thm. 2 & Assump. 1–5 / Thm. 3 | `Papers/arxiv_2512_10461/TrainabilityWitness.lean` | `witness_isOrthonormalNullspaceBasis`, `witness_tskm_bound`, `witnessA`, `witnessB`, `witnessWStar`, `witness_regularityConditions`, `witness_mem_polyhedron`, `witness_trainability` |
| Counterexample for literal Assump. 5 vs. Lem. 3 | `Papers/arxiv_2512_10461/TrainabilityErrata.lean` | `counterGap`, `counterA`, `counterB`, `counter_assumptions_1_to_4`, `counter_literal_assumption_5`, `counter_tieEventAt_volume_pos`, `not_lemma3_from_literal_assumptions` |
| Umbrella export | `Papers/arxiv_2512_10461.lean` | Re-exports all five modules above |
