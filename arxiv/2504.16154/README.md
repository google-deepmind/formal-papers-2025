# Formalization of *On the convergence of a perturbed one dimensional Mann's process* (`arXiv:2504.16154v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the convergence of a perturbed one dimensional Mann's process*
- **Author(s)**: Ramzi May
- **Copyright**: Copyright © 2026 Ramzi May (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.16154 (`arXiv:2504.16154v2`); Graduate J. Math. 11, Issue (2026), 77-86
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete formalization of the mathematical definitions, lemmas, propositions, and convergence theorems in Ramzi May's paper *On the convergence of a perturbed one dimensional Mann's process* (`arXiv:2504.16154v2`), verified in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. All declarations live inside `namespace Papers.arxiv_2504_16154` and are exported via `Papers/arxiv_2504_16154.lean`.

## Module Structure

| Module | Source correspondence | Main declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2504_16154/DiscreteOmegaLimit.lean` | Section 1 (IVT fixed point), Section 2 (Definition 2.1, Lemma 2.1) | `seqOmegaLimit`, `seqOmegaLimit_eq_iInter_closure`, `isCompact_seqOmegaLimit_of_isBounded`, `tendsto_iff_seqOmegaLimit_eq_singleton`, `isPreconnected_seqOmegaLimit_of_tendsto_succ_sub`, `exists_Icc_eq_seqOmegaLimit_of_isBounded_of_tendsto_succ_sub`, `exists_isFixedPt_Icc` |
| `Papers/arxiv_2504_16154/ContinuousOmegaLimit.lean` | Section 3 (Definition 3.1, Lemma 3.1, Lemma 3.2) | `mem_odeOmegaLimitSet_iff_exists_pos_seq`, `odeOmegaLimitSet_eq_iInter_nat_closure`, `exists_Icc_eq_odeOmegaLimitSet_of_isBounded`, `tendsto_iff_odeOmegaLimitSet_eq_singleton`, `exists_crossing_times_of_odeOmegaLimitSet_eq_Icc` |
| `Papers/arxiv_2504_16154/DiscreteMann.lean` | Section 1 (Theorems 1.1, 1.2, 1.3), Section 2 (Proof of Theorem 1.3), Section 5 Appendix (Proof of Theorem 1.1) | `mannSeq`, `mannPerturbed_tendsto_fixedPoint`, `mann_tendsto_fixedPoint`, `mann_tendsto_unique_fixedPoint_direct`, `mann_tendsto_unique_fixedPoint`, `mann_tendsto_unique_fixedPoint_of_th02`, `mannPerturbed_witness`, `mann_unique_fixedPoint_witness` |
| `Papers/arxiv_2504_16154/ContinuousMann.lean` | Section 1 (Theorem 1.4), Section 3 (Proof of Theorem 1.4) | `continuousMann_tendsto_fixedPoint`, `continuousMann_witness` |
| `Papers/arxiv_2504_16154/ProjectedMannExample.lean` | Section 4 (Interval projection $\Pi$, piecewise-linear benchmark map $f$, discrete projected iteration and error bound, continuous projected system and Proposition 4.1, Lipschitz uniqueness and convergence) | `unitIntervalProj`, `sec4PiecewiseMap`, `fixedPointsOn_sec4PiecewiseMap`, `projectedMannPerturbedSeq`, `abs_projectedMannPerturbedError_le`, `projectedMannPerturbed_tendsto_fixedPoint`, `sec4ProjectedMann_tendsto_fixedPoint`, `exists_continuousProjectedMann_solution`, `continuousProjectedMann_tendsto_fixedPoint`, `sec4ContinuousProjectedMann_existsUnique_tendsto_fixedPoint` |

## Statement Notes

- **Generalizations**: Both `mannPerturbed_tendsto_fixedPoint` (Theorem 1.3) and `continuousMann_tendsto_fixedPoint` (Theorem 1.4) omit the redundant pointwise quotient limits $r_n / \theta_n \to 0$ and $r(t) / \theta(t) \to 0$, as conditional convergence of $\sum_{n=0}^\infty r_n$ and $\int_0^\infty r(t)\,dt$ already provides uniform Cauchy tail bounds over crossing intervals. Theorem 1.4 (`continuousMann_tendsto_fixedPoint`) also omits the redundant self-map assumption $f([0, 1]) \subseteq [0, 1]$ (since $x([0, \infty)) \subseteq [0, 1]$ is already assumed) and relaxes $x \in C^1([0, \infty))$ to `DifferentiableOn ℝ x (Ici 0)`. Proposition 4.1 (`exists_continuousProjectedMann_solution`) holds for every $\alpha \ge 0$ and $A \ge 0$, generalizing the paper's $0 < \alpha \le 1$ and $A > 0$.
- **Numerical Experiments**: Section 4 reports Monte Carlo iteration counts $N(A, \alpha, \epsilon)$ for uniform noise $M_n \sim U([-1, 1])$ compared against bisection, together with numerical trajectory plots for the continuous projected system; the formalization in `ProjectedMannExample.lean` covers all deterministic mathematical definitions, fixed-point calculations, global existence, Lipschitz uniqueness, error estimates, and convergence guarantees in Section 4.
