# Multispecies TASEP with Long-Range Swap (`arXiv:2509.00830v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eunghyun Lee, *Multispecies totally asymmetric simple exclusion process with
long-range swap* (`arXiv:2509.00830v1`), formalized completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2509_00830`.

## Formalization Notes

All notes below refer strictly to the compiled LaTeX source of Eunghyun Lee, *Multispecies totally
asymmetric simple exclusion process with long-range swap*, `arXiv:2509.00830v1`
(`Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex`).

### 1. Missing index lower/upper bounds in Corollary 3.7 (`\label{1104pm815}`, lines 1433–1453)

- **Compiled statement**: Corollary 3.7 asserts that for every $k, l$ with $l \le k + 1$ (implicit
  $1 \le l$),
  $$
  (\mathbf{B}_{k+1}\cdots\mathbf{B}_l)(\mathbf{B}'_{l-1}\cdots\mathbf{B}'_k)(\mathbf{B}_{k+1}\cdots\mathbf{B}_l)
  = (\mathbf{B}'_{l-1}\cdots\mathbf{B}'_k)(\mathbf{B}_{k+1}\cdots\mathbf{B}_l)(\mathbf{B}'_{l-1}\cdots\mathbf{B}'_k)
  = (\mathbf{B}'_{k+1}\cdots\mathbf{B}'_l)(\mathbf{B}_{l-1}\cdots\mathbf{B}_k)(\mathbf{B}'_{k+1}\cdots\mathbf{B}'_l)
  = (\mathbf{B}_{l-1}\cdots\mathbf{B}_k)(\mathbf{B}'_{k+1}\cdots\mathbf{B}'_l)(\mathbf{B}_{l-1}\cdots\mathbf{B}_k)
  = \mathbf{0}.
  $$
- **Note**: The proof references Lemma 3.6, which acts on pairs
  $(l-1, l)$ through $(k, k+1)$ and therefore requires $2 \le l$ (so that $\mathbf{B}'_{l-1}$ and
  $\mathbf{B}_{l-1}$ are two-particle operators rather than an empty product at $l = 1$), as well as
  $k + 1 \le n - 1$ for $n$ particles. When $l = 1$ (with empty interval products equal to
  $\mathbb{I}$), the first, second, and fourth triple products are nonzero.
- **Formal counterexample**: [`cor_3_7_counterexample_l_eq_one`](Papers/arxiv_2509_00830/ClusterReducibility.lean) proves for
  $n = 3$, $N = 2$, $l = 1$, and $k = 1$ (acting on kets $\ket{010}$ and $\ket{100}$) that
  $(\mathbf{B}_2\mathbf{B}_1)\mathbf{B}'_1(\mathbf{B}_2\mathbf{B}_1) \ne \mathbf{0}$,
  $\mathbf{B}'_1(\mathbf{B}_2\mathbf{B}_1)\mathbf{B}'_1 \ne \mathbf{0}$, and
  $\mathbf{B}_1(\mathbf{B}'_2\mathbf{B}'_1)\mathbf{B}_1 \ne \mathbf{0}$.
- **Formalization**: [`cor_3_7_triple_vanish`](Papers/arxiv_2509_00830/ClusterReducibility.lean) establishes all four
  triple-vanishing identities under the sharp hypotheses $2 \le l \le k + 1 \le n - 1$, matching
  every downstream application in Lemma 3.8.

### 2. Unpermuted integrand exponent in the proof sketch of Theorem 3.14 (`\label{352pm830}`, line 1931)

- **Compiled statement**: In the proof sketch verifying the $t = 0$ initial condition for Theorem
  3.14, the display equation at line 1931 writes the non-identity permutation contribution as
  $$
  \dashint_{C}\cdots\dashint_{C} \sum_{\sigma \neq \mathrm{id}} \mathbf{A}_{\sigma}
  \prod_{i=1}^{n} \xi_i^{\,x_i - y_i - 1}\, d\xi_1\cdots d\xi_n = \mathbf{0}.
  $$
- **Note**: In `\eqref{1227pm824}` (line 1892) and in Appendix A Proposition A.1
  (`\label{105pm824}`, line 2095), the $t = 0$ integrand for permutation $\sigma$ has exponent factor
  $\xi_{\sigma(i)}^{\,x_i - y_{\sigma(i)} - 1}$ rather than $\xi_i^{\,x_i - y_i - 1}$. With the
  unpermuted exponent $\xi_i^{\,x_i - y_i - 1}$ from line 1931, the non-identity integral does not in
  general vanish.
- **Formal counterexample**: [`theorem_3_15_proof_sketch_typo_counterexample`](Papers/arxiv_2509_00830/TransitionProbability.lean)
  proves that for $n = 2$, $N = 1$, $X = Y = (0, 1)$, and any contour radius $R > 1$, the
  non-identity integral using the line-1931 exponent $\xi_i^{x_i - y_i - 1}$ equals $-1 \ne 0$,
  whereas using the true Theorem 3.14 / Proposition A.1 exponent $\xi_{\sigma(i)}^{x_i - y_{\sigma(i)} - 1}$
  yields $0$.
- **Formalization**: [`prop_A_2_contour_vanish`](Papers/arxiv_2509_00830/ContourVanishing.lean) and
  [`contourMatrix_zero`](Papers/arxiv_2509_00830/ContourVanishing.lean) verify the vanishing of every non-identity
  permutation term and the $t = 0$ initial condition using the exact integrand
  $\xi_{\sigma(i)}^{\,x_i - y_{\sigma(i)} - 1}$ of `\eqref{1227pm824}` and Proposition A.1.

## Source & Attribution

- **Title**: *Multispecies totally asymmetric simple exclusion process with long-range swap*
- **Author(s)**: Eunghyun Lee
- **Copyright**: Copyright © 2025 Eunghyun Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00830 (`arXiv:2509.00830v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every compiled mathematical definition, example, remark, lemma, proposition, corollary, and theorem
of `arXiv:2509.00830v1` (Sections 2–4 and Appendix A) is formalized faithfully in Lean 4 under
standard Lean axioms:

1. **Lattice Dynamics & Markov Process (Section 2)**: ordered particle configurations (`OrderedPos`),
   species words (`Word`), site occupancy on `ℤ → WithBot (Fin N)`, single-particle long-range swap
   (`jumpStep`), local hidden-state updates (`hiddenStep`, Example 2.1, Remark 2.1), uniformized
   continuous-time transition probabilities (`transitionProb`, `transitionMatrix`), probability
   conservation, Chapman–Kolmogorov semigroup, forward master equation, and uniqueness of master ODE
   solutions (`transitionMatrix_eq_of_masterODE`).
2. **Interaction Matrix Algebra & Two-Particle Reducibility (Sections 2.3, 3.1.1, 3.1.2)**:
   interaction matrices $\mathbf{B}, \mathbf{B}'$ and Kronecker embeddings $\mathbf{B}_i, \mathbf{B}'_i$,
   three-particle braid/nilpotency/triple-vanishing identities (Lemmas 3.1–3.2, Corollary 3.3,
   Proposition 3.4), general-$n$ noncommutative interval products $\mathbf{M}_i, \mathbf{M}_{ij},
   \mathbf{M}_0$, cluster braid and nilpotency lemmas (Lemmas 3.6–3.11, Corollaries 3.7 and 3.9,
   with sharp $2 \le l \le k+1 \le n-1$ bounds and $l = 1$ counterexample), Proposition 3.5
   deriving all general-$n$ master equations from free evolution and pairwise boundary conditions,
   and exact agreement with the Markov forward generator.
3. **Scattering Matrices, Yang–Baxter Equation, Bethe Ansatz & Transition Probabilities (Sections 3.2–3.3, Appendix A)**:
   closed-form and matrix-inverse scattering matrices $\mathbf{R}_{\beta\alpha}$ and
   $\mathbf{T}_{i,\beta\alpha}$ with exact invertibility characterization (Definition 3.1),
   Yang–Baxter relations `(C1)`–`(C3)` and multi-particle scattering matrices $\mathbf{A}_\sigma$ via
   `TauCeti.permCoxeterSystem` and `Finset.inversions` (Proposition 3.12), Bethe ansatz solution and
   pairwise boundary verification (Proposition 3.13), Cauchy contour-vanishing proof of the $t = 0$
   initial condition (Proposition A.1), and Theorem 3.14 (`transitionProb_eq_contourIntegral`) with a
   concrete three-species non-vacuity witness and a counterexample for the index typo in the paper's
   proof sketch.
4. **Symmetries & Alternative Long-Range Swap Models (Sections 2.2, 2.4, 4)**:
   sum decomposition $\mathbf{B} + \mathbf{B}' = \mathbf{S}$ (`\eqref{813pm810}`), left–right
   boundary symmetry (Section 2.4), species-reversal equivalence with the integrable TASEP-type
   long-range swap model, its three-particle reducibility, Yang–Baxter equation, and $N = 1$ reduction,
   plus the non-integrable reversed-priority alternative (`\eqref{4201000pm819}`), its hidden-state
   2-cycle, singular cluster denominator, and failure of reducibility for all $n \ge 3$.

Two minor compiled-source statement discrepancies are documented with compiling Lean counterexamples
and verified repairs in `## Formalization Notes`.

## Module Map

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2509_00830.lean](Papers/arxiv_2509_00830/) | Umbrella entry module exporting all 14 leaves | Imports all modules below |
| [Defs.lean](Papers/arxiv_2509_00830/Defs.lean) | Configurations, $\mathbf{B}/\mathbf{B}'$, Kronecker operators, kets, 2-particle adjacent reducibility | `OrderedPos`, `Word`, `Config`, `matB`, `matB'`, `matBOp`, `ket`, `twoParticle_reducibility_adjacent` |
| [ThreeParticle.lean](Papers/arxiv_2509_00830/ThreeParticle.lean) | Two- and three-particle master equations, braid/nilpotency laws, Lemmas 3.1–3.2, Cor 3.3, Prop 3.4 | `threeParticle_braid_matB_matB'`, `threeParticle_triple_vanish`, `threeParticle_reducibility` |
| [Reducibility.lean](Papers/arxiv_2509_00830/Reducibility.lean) | Ordered products `descProd`/`ascProd`, rotations, $\mathbf{M}_i$, $\mathbf{M}_{ij}$, $\mathbf{M}_0$, `\eqref{1216am815}` | `descProd_matBNat_mulVec_ket`, `matMForward`, `matMSwap`, `matMZero`, `matB_mul_matMSwap_mul_matB'` |
| [ClusterReducibility.lean](Papers/arxiv_2509_00830/ClusterReducibility.lean) | Lemmas 3.6–3.11, Corollaries 3.7 & 3.9, `freeEvolODE`, `pairwiseBC` | `lemma_3_6_nilpotent_sq`, `cor_3_7_triple_vanish`, `cor_3_7_counterexample_l_eq_one`, `lemma_3_11_cluster_bc` |
| [Dynamics.lean](Papers/arxiv_2509_00830/Dynamics.lean) | Microscopic long-range swap, hidden-state updates, Example 2.1, Remark 2.1 | `siteOccupancy`, `blockEnd`, `nearestWeakerIdx`, `jumpStep`, `hiddenStep`, `example_2_1` |
| [MarkovProcess.lean](Papers/arxiv_2509_00830/MarkovProcess.lean) | Uniformized Markov process, semigroup, forward master ODE, uniqueness | `jumpRate`, `stepCount`, `transitionProb`, `tsum_transitionProb_eq_one`, `transitionMatrix_eq_of_masterODE` |
| [Scattering.lean](Papers/arxiv_2509_00830/Scattering.lean) | Two-particle scattering matrices $\mathbf{R}_{\beta\alpha}$ and $\mathbf{T}_{i,\beta\alpha}$ (Def 3.1) | `scatterFactor`, `matR`, `scatteringDenom`, `isUnit_scatteringDenom_iff`, `matRInv_eq_matR`, `matT` |
| [YangBaxter.lean](Papers/arxiv_2509_00830/YangBaxter.lean) | Yang–Baxter relations, Coxeter lift $\mathbf{A}_\sigma$, Bethe ansatz (Props 3.12 & 3.13) | `matT_ybe`, `matR_ybe`, `scatterA`, `scatterA_mulVec_ket`, `betheAnsatz`, `betheAnsatz_boundary` |
| [ContourVanishing.lean](Papers/arxiv_2509_00830/ContourVanishing.lean) | Normalized iterated contour integrals, Prop A.1 contour vanishing, $t = 0$ IC | `iteratedContourIntegral`, `contourMatrix`, `prop_A_2_contour_vanish`, `contourMatrix_zero` |
| [MasterEquation.lean](Papers/arxiv_2509_00830/MasterEquation.lean) | Prop 3.5 general-$n$ master equations & equivalence with Markov forward generator | `blockStart`, `clusterMasterRHS`, `prop_3_5_block_masterEq`, `prop_3_5_masterEq`, `transitionMatrix_hasDerivAt_block` |
| [TransitionProbability.lean](Papers/arxiv_2509_00830/TransitionProbability.lean) | Differentiation under contour integrals, Theorem 3.14, proof-sketch counterexample, non-vacuity witness | `hasDerivAt_iteratedContourIntegral`, `transitionMatrix_eq_contourIntegral`, `transitionProb_eq_contourIntegral`, `transitionProbability_nonvacuity_witness` |
| [AlternativeModels.lean](Papers/arxiv_2509_00830/AlternativeModels.lean) | Swap sum `\eqref{813pm810}`, left–right symmetry, integrable TASEP-type model, $N = 1$ reduction | `matB_add_matB'_eq_swap`, `leftMoving_boundary_symmetry`, `matBTasep`, `speciesRev_symmetry_bc`, `matRTasep_ybe`, `singleSpecies_reduction` |
| [NonIntegrableModel.lean](Papers/arxiv_2509_00830/NonIntegrableModel.lean) | Non-integrable reversed-priority model `\eqref{4201000pm819}` & 3-particle breakdown | `matBNonInt`, `nonInt_hiddenStep_loop`, `matRNonInt_ybe`, `nonInt_not_isUnit_cluster_denom`, `nonInt_reducibility_fails` |
| [MasterEquationCorollaries.lean](Papers/arxiv_2509_00830/MasterEquationCorollaries.lean) | Three-particle transition master equations & general-$n \ge 3$ non-integrable breakdown | `transitionMatrix_threeParticle_masterEq`, `pairwiseBCNonInt`, `nonInt_reducibility_fails_ge_three` |
