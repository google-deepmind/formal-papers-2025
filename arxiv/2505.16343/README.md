# Formalization of *Neural Field Equations with random data* (`arXiv:2505.16343`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of every compiled mathematical definition, assumption, problem, proposition, lemma, theorem, and corollary in Daniele Avitabile, Francesca Cavallini, Svetlana Dubinkina, and Gabriel J. Lord, *Neural Field Equations with random data* (`arXiv:2505.16343`, compiled `manuscript.tex`, Sections 2–6 and Appendix A). All results are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The motivating Monte Carlo illustration in Section 1 and the prose-only Conclusions (Section 7) contain no theorem statements; commented-out draft material in `manuscript.tex` (lines 3058–4768) is not part of the compiled manuscript.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2505_16343` and are exported through `Papers/arxiv_2505_16343.lean`.

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| `FunctionSpaces.lean` | §2 | `ContDiffOneIcc` ($C^1(J, Y)$), `BoundedContDiffOne` ($BC^1(\mathbb{R})$), `IsRandomVariable` (Definition 2.1), `IsStrongRandomVariable` (Definition 2.2), Pettis equivalence on separable spaces (Remark 2.3), sub-$\sigma$-algebra trim and product $L^p$ lemmas. |
| `PhaseSpace.lean` | §3 | Compact domain $D \subseteq \mathbb{R}^d$, `PhaseChoice` and `PhaseSpace` ($C(D)$, $L^2(D)$), `KernelSpace` ($\mathcal{W}$), compact integral operator `kernelOp` ($H$; Proposition 3.1), Nemytskii operator `nemytskiiOp` ($F$), vector field `vectorField` ($N$). |
| `RandomData.lean` | §3 | Product probability spaces `EventOmega` and `eventMeasure` (independence hypothesis), `IsNRNFSolution` (Random Neural Field problem, Eq. (3.7)), random-data hypotheses, and all six statements of Proposition 3.2 (including Eqs. (3.10)–(3.11)). |
| `VolterraOperator.lean` | §4 | Volterra integral operator `volterraPhi` ($\varphi$) and auxiliary continuous operator `volterraPsi` ($\psi$), proving Properties 1–4 of Theorem 4.1. |
| `WellPosedness.lean` | §4 | Picard iteration (`picardIter`), convergence to `nrnfSolC0` and `nrnfSol`, strong $C^1$-measurability, existence (`isNRNFSolution_nrnfSol`), and $\mathbb{P}$-a.s. uniqueness (`nrnfSol_ae_unique`) for Theorem 4.2 (Steps 1–4). |
| `SolutionBounds.lean` | §4 | Strongly measurable random bounds `solPointBound` ($M$), `solC0Bound` ($M_0$), `solC1Bound` ($M_1$), and full theorem `exists_unique_nrnfSolution` (Theorem 4.2). |
| `KernelHypotheses.lean` | §4.1 | $w \in L^p \implies W \in L^p$ (Lemma 4.3: `memLp_randW`, `memLp_randWRange`), bounded-kernel estimates, uniform criteria (Lemma 4.4: `kernelContOfContinuousCLM`, `kernelL2OfLinftyCLM`), and `HasExponentialKernelMoments` implied by boundedness (Lemma 4.5). |
| `Regularity.lean` | §4.2 | Theorem 4.6 (`lpRegularity_linear`, `lpRegularity_nonlinear`, `lpRegularity_nonlinear_of_memLp`), exponential-moment linear refinement (`memLp_nrnfSol_linear_of_hasExponentialKernelMoments`), and Corollary 4.7 (`subSigma_linear`, `subSigma_nonlinear`). |
| `FiniteDimensionalNoise.lean` | §5 | `IsFinDimNoise`, `IsFinDimNoiseF` / `IsFinDimNoiseHyp`, joint parameter vector and pushforward `jointNoiseMeasure`, Doob–Dynkin reduction `finDimNoise_linear` / `finDimNoise_nonlinear` (Lemma 5.2), `IsFiniteDimNRNFSolution`, and `cor_uLRho_linear` / `cor_uLRho_nonlinear` (Corollary 5.3). |
| `SpatialProjection.lean` | §6 | Spatial projectors $P_n$ lifted to $C^1(J, X)$ (`projC1`), projected operator estimates (Proposition 6.1), projected Volterra and Picard construction (`nrnfProjSol`), well-posedness and sharp bounds (`exists_unique_nrnfProjSolution`), and Banach–Steinhaus uniform bounds (`exists_uniform_bounds_nrnfProjSolution`, Theorem 6.2). |
| `ProjectedRegularity.lean` | §6 | Subspace trajectory lifts (`projC1Sub`, `inclC1Sub`), projected kernel moments, and Theorem 6.3 (`lpRegularity_proj_linear`, `lpRegularity_proj_nonlinear`, `lpRegularity_proj_nonlinear_of_memLp`). |
| `ProjectedSubSigma.lean` | §6 | Corollary 6.4 (`subSigma_proj_linear`, `subSigma_proj_nonlinear`) producing a $\mathcal{G}$-measurable $C^1(J, X_n)$-valued representative. |
| `ProjectedFiniteDimNoise.lean` | §6 | `IsFiniteDimNRNFProjSolution` (projected parametric problem), Lemma 6.5 (`finDimNoise_proj_linear`, `finDimNoise_proj_nonlinear`), and Corollary 6.6 (`cor_uLRho_proj_linear`, `cor_uLRho_proj_nonlinear`). |
| `NonVacuity.lean` | §3–§6 | Non-degenerate intended-domain witnesses on $D = \overline{B}(0, 1) \subseteq \mathbb{R}^1$ and $J = [0, 1]$ with a two-point uniform probability space, sigmoidal `arctan` firing rate, and nontrivial spatial projector across both $C(D)$ and $L^2(D)$ and both linear and nonlinear models. |

## Verification

- **Axioms**: Every declaration depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization notes**: See [Formalization Notes](#formalization-notes).

## Formalization Notes

Source: Daniele Avitabile, Francesca Cavallini, Svetlana Dubinkina, Gabriel J. Lord,
*Neural Field Equations with random data*, `arXiv:2505.16343` (`manuscript.tex`).

The formalization follows the manuscript closely while incorporating a few minor typo repairs and explicit conventions:

- **Parametric indexing typos in Section 5 (Corollary 5.3 and Corollary 6.6)**: In the manuscript's finite-dimensional noise hypothesis, the forcing space is printed as $\Omega_f$ instead of $\Omega_g$, and in the parametric problem statement the parametric firing rate and initial condition are printed as $\hat{f}(y) := \tilde{f}(y_w)$ and $\hat{v}(y) := \tilde{v}(y_g)$. In the formalization, the forcing hypothesis uses $\Omega_g$, and `paramF` and `paramV` index the intended parameter blocks $y_f$ and $y_v$, respectively.
- **Cross-reference typos in Section 6 (Lemma 6.5 and Corollary 6.6)**: In the statements of Lemma 6.5 and Corollary 6.6, the manuscript's cross-references point to the unprojected equation and unprojected Section 5 results rather than their spatially-projected counterparts. The formalization (`finDimNoise_proj_linear`, `finDimNoise_proj_nonlinear`, `cor_uLRho_proj_linear`, `cor_uLRho_proj_nonlinear`) states these results for the spatially-projected operator equation (`IsNRNFProjSolution`) and projected parametric problem (`IsFiniteDimNRNFProjSolution`), building on Lemma 6.5 as intended.
- **Explicit projection idempotence in Section 6 (Theorem 6.2)**: The formalization makes explicit the standard idempotence hypothesis $P_n \circ P_n = P_n$ for the spatial projectors $P_n : X \to X_n \subseteq X$ in `exists_unique_nrnfProjSolution` and `exists_uniform_bounds_nrnfProjSolution`.
- **Automatic modulus-of-continuity decay for $C(D, L^1(D))$ kernels (Proposition 3.1)**: On a compact domain $D \subseteq \mathbb{R}^d$, uniform continuity of $k \in C(D, L^1(D))$ implies $\lim_{h \to 0} \nu(h; k) = 0$ automatically (proved in `tendsto_kernelModulus_zero`), so `KernelSpace D .cont` is realized directly as $C(D, L^1(D))$.

## Source & Attribution

- **Title**: *Neural Field Equations with random data*
- **Author(s)**: Daniele Avitabile, Francesca Cavallini, Svetlana Dubinkina, Gabriel J. Lord
- **Copyright**: Copyright © 2025 Daniele Avitabile, Francesca Cavallini, Svetlana Dubinkina, Gabriel J. Lord (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.16343 (`arXiv:2505.16343v3`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
