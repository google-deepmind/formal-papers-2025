# Formalization of `arXiv:2510.16509v1`: A Bayesian Framework for Symmetry Inference in Chaotic Attractors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Bayesian Framework for Symmetry Inference in Chaotic Attractors*
- **Author(s)**: Ziad Ghanem, Chang Hyunwoong, Preskella Mrad
- **Copyright**: Copyright © 2025 Ziad Ghanem, Chang Hyunwoong, Preskella Mrad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16509 (`arXiv:2510.16509v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Provenance files**: `SOURCE_LICENSE.txt` and `arxiv_metadata.json`.

## Module Architecture

1. [`WassersteinSymmetry.lean`](Papers/arxiv_2510_16509/WassersteinSymmetry.lean) (Sections 2–3.1, `main.tex:50-89`):
   - Equivariant maps (`isEquivariantMap`), attractor isotropy subgroup (`attractorIsotropy`, `attractorIsotropy_eq_stabilizer`), and $H$-invariance characterization (`subgroup_le_attractorIsotropy_iff`).
   - Empirical probability measure (`empiricalMeasure`, defined directly via `TauCeti.Probability.empiricalMeasureOfFintype`, `empiricalMeasure_toMeasure`, `empiricalMeasure_apply`).
   - Transport plan polytope (`transportPlanPolytope`), Birkhoff doubly-stochastic and discrete-coupling equivalences (`mem_transportPlanPolytope_iff_exists_doublyStochastic`, `mem_transportPlanPolytope_iff_isDiscreteCoupling`), compactness (`isCompact_transportPlanPolytope`), and existence of optimal transport plans (`exists_optimal_transportPlan`).
   - Empirical $p$-Wasserstein distance (`empiricalWassersteinDist`) and symmetrized 2-Wasserstein distance (`symmWassersteinDist`), bridged directly to canonical `TauCeti.wassersteinEDist` on `empiricalMeasure` (`empiricalWassersteinDist_eq_wassersteinEDist_toReal`, `symmWassersteinDist_eq_wassersteinEDist_toReal`) via `PaperLib.MeasureTheory.OptimalTransport.{DiscreteCoupling,BirkhoffMatching}`, including metric axioms (`symmWassersteinDist_self`, `symmWassersteinDist_comm`, `symmWassersteinDist_triangle`), isometry invariance (`symmWassersteinDist_smul_smul`), and Birkhoff-von Neumann permutation reduction (`symmWassersteinDist_sq_eq_iInf_perm`).

2. [`BayesianCost.lean`](Papers/arxiv_2510_16509/BayesianCost.lean) (Sections 3.1–3.3, `main.tex:90-186`):
   - Group-orbit cost functional $\mathcal{C}(\Sigma, X) = \frac{1}{|\Sigma|}\sum_{\sigma \in \Sigma} d(X, \sigma X)^2$ (`orbitCost`, Eq. (2)).
   - **Proposition 3.1 (`occams_razor`, Eq. (3))**: Finite-sum subgroup cost decomposition and strict inequality $\mathcal{C}(\Sigma_S, X) < \mathcal{C}(\Sigma_L, X)$ for $\Sigma_S < \Sigma_L$.
   - **Proposition 3.2 (`conjugation_equivariance`, Eq. (4))**: $\mathcal{C}(\Sigma, gX) = \mathcal{C}(g^{-1}\Sigma g, X)$ and normal-subgroup invariance (`orbitCost_smul_eq_of_normal`).
   - **Proposition 3.3 (`stability_to_perturbations`)**: Perturbation bound $|\mathcal{C}(\Sigma, X) - \mathcal{C}(\Sigma, Y)| \le 4 M d(X, Y) + 4 d(X, Y)^2$.
   - Uniform-prior Gibbs posterior (`gibbsWeight`, `gibbsPosterior`, Eq. (5)), Bayesian Occam's razor (`occams_razor_posterior`), and Metropolis-Hastings acceptance ratio (`mhAcceptanceProb`, Eq. (6)) bridged to canonical `Matrix.metropolisHastings` (`mhTransitionMatrix`, `mhTransitionMatrix_apply_of_ne`, `mhTransitionMatrix_mem_rowStochastic`, `mhTransitionMatrix_detailed_balance`, `mhTransitionMatrix_stationary`).

3. [`TransformationGroups.lean`](Papers/arxiv_2510_16509/TransformationGroups.lean) (Appendix A & A.1.1, `main.tex:319-384`):
   - One-step subgroup criterion (`subgroup_iff_mul_inv_mem`), fundamental domains (`IsFundamentalDomain`), and orthogonal matrix isometry invariance (`orthogonalGroup_dist_mulVec`).
   - Planar matrix representation of $D_n$ in $O(2)$ (`dihedralRotMatrix`, `dihedralReflMatrix`, `dihedralRotMatrix_mul`, `dihedralRotMatrix_one_pow`, `dihedralRotMatrix_one_pow_n`, `dihedralReflMatrix_sq`, `dihedralReflMatrix_mul_rot_mul_refl`, `dihedralMatrixHom`, `dihedralMatrixHom_injective`) and complex-plane representation via $\zeta_n = e^{2\pi i / n}$ (`dihedralRoot`, `dihedralComplexMap`, `instMulActionDihedralComplex`, `dihedralComplex_faithful`, `dihedralMatrixHom_equiv_dihedralComplex`), plus faithful isometry embedding `dihedralIsometryHom : DihedralGroup n →* (ℂ ≃ᵢ ℂ)`.

4. [`DihedralGeometry.lean`](Papers/arxiv_2510_16509/DihedralGeometry.lean) (Appendix A.1.2–A.1.4 & Section 4.2 subgroup lattice, `main.tex:231, 385-419`):
   - Wasserstein invariance (`dihedralComplex_wasserstein_invariant`), orbit-stabilizer classification (`dihedralComplex_stabilizer_zero`, `dihedralComplex_orbit_zero`, `dihedralComplex_stabilizer_eq_zpowers_of_reflection`, `dihedralComplex_stabilizer_eq_bot_of_no_reflection`), closed-sector fundamental-domain coverage and uniqueness (`dihedralComplex_sector_coverage`, `dihedralComplex_closed_sector_unique`, `dihedralComplex_open_sector_stabilizer_eq_bot`), half-open sector non-surjectivity counterexample (`dihedralComplex_halfOpen_sector_not_surjective`), $D_n$-equivariance characterization (`dihedralComplex_isEquivariantMap_iff`), and canonical nested dihedral subgroup embeddings $D_d \le D_n$ for $d \mid n$ (`dihedralEmbedOfDvd`, `dihedralSubgroupOfDvd`, `card_dihedralSubgroupOfDvd`).

5. [`DynamicalValidation.lean`](Papers/arxiv_2510_16509/DynamicalValidation.lean) (Section 4, `main.tex:187-317`):
   - Chossat-Golubitsky map (`chossatGolubitskyMap`, Eq. (7)) and its $D_n$-equivariance for all real parameters (`chossatGolubitsky_isEquivariantMap`, specialized to $D_3$ in `chossatGolubitsky_benchmark_d3_equivariant`).
   - Orbit-replicated $G$-invariant point clouds (`orbitReplicatedCloud`, `card_orbitReplicatedCloud_d12`), vanishing orbit cost on all subgroups (`orbitCost_orbitReplicatedCloud_eq_zero`, instantiated on the $D_{12}$ divisor subgroup lattice in `orbitCost_orbitReplicatedCloud_d12_subgroups`), and uniform posterior across subgroups (`gibbsPosterior_orbitReplicatedCloud_eq`).
   - Compound local-plus-jump MCMC proposal (`compoundProposal`, `compoundProposalMatrix`) with symmetry, strict positivity, row stochasticity, detailed balance, and Gibbs stationarity (`compoundProposalMatrix_mh_stationary`).
   - Principal-value Hilbert transform quadrature (`hilbertQuadrature`, wired to `Complex.hilbertTransformPV`), analytic signal (`analyticSignal`, `analyticSignal_eq_add_I_mul_hilbertTransformPV`), instantaneous phase (`instantaneousPhase`), unit-circle embedding (`unitCircleEmbedding`, `norm_unitCircleEmbedding`, `unitCircleEmbedding_eq_div_norm`), non-triviality witness (`exists_analyticSignal_quadrature_ne_zero`), and Parallel Tempering ($\mathrm{MC}^3$) swap detailed balance (`parallelTemperingSwapProb`, `parallelTemperingSwap_detailed_balance`).
   - Explicit non-degenerate `Fin 2 → ℂ` joint-hypothesis witnesses for Propositions 3.1–3.3 (`occams_razor_witness`, `conjugation_order_matters_for_nonnormal_subgroup`, `stability_to_perturbations_witness`).

Note: Section 4 also reports empirical numerical simulations and plots (Chossat-Golubitsky noisy trajectories, synthetic noisy $D_{12}$ clouds, and UCI biomechanical gait datasets); all mathematical definitions, equivariance properties, sampling kernels, Hilbert-phase embeddings, and theoretical guarantees underlying Section 4 are formalized above.

## Formalization Notes

All items below refer specifically to the compiled LaTeX source of **`arXiv:2510.16509v1`** (`main.tex`).

1. **Conjugation order in prose before Proposition 3.2 (`arXiv:2510.16509v1`, `main.tex:119` vs. `main.tex:125`)**:
   - **Issue**: Line 119 states in prose that $\mathcal{C}(\Sigma, gX) = \mathcal{C}(g\Sigma g^{-1}, X)$, whereas Proposition 3.2 (Eq. (4), `main.tex:125`) and its proof (`main.tex:135-145`) state and prove $\mathcal{C}(\Sigma, gX) = \mathcal{C}(g^{-1}\Sigma g, X)$.
   - **Resolution**: Formalized the true identity $\mathcal{C}(\Sigma, gX) = \mathcal{C}(g^{-1}\Sigma g, X)$ in `Papers.arxiv_2510_16509.conjugation_equivariance`, proved equality with $\mathcal{C}(g\Sigma g^{-1}, X)$ when $\Sigma \trianglelefteq G$ is normal (`orbitCost_smul_eq_of_normal`), and proved via an explicit non-normal counterexample in $D_3$ (`Papers.arxiv_2510_16509.conjugation_order_matters_for_nonnormal_subgroup` on the distinct 2-point cloud `![1, 2]`) that $\mathcal{C}(\Sigma, gX) = \mathcal{C}(g^{-1}\Sigma g, X) = 0 < \mathcal{C}(g\Sigma g^{-1}, X)$ in general.

2. **Ambient dimension symbol mismatch and subgroup wording in Appendix A Remark (`arXiv:2510.16509v1`, `main.tex:343`)**:
   - **Issue**: The Remark writes that "any subset of $GL(n, \mathbb{R})$ acts on $\mathbb{R}^d$ and that any subgroup of $O(n)$ acts on $\mathbb{R}^d$ isometrically", mixing $n$ and $d$ for the ambient Euclidean dimension and writing "subset" rather than "subgroup" for $GL(d, \mathbb{R})$.
   - **Resolution**: Formalized with matching dimension $d$ (`Matrix.orthogonalGroup (Fin d) ℝ` acting on `EuclideanSpace ℝ (Fin d)`) in `Papers.arxiv_2510_16509.orthogonalGroup_dist_mulVec`.

3. **Swapped orbit and isotropy notation in Appendix A.1.2 (`arXiv:2510.16509v1`, `main.tex:392`)**:
   - **Issue**: For a generic point $z \neq 0$ not lying on any reflection axis, line 392 writes "$G(z)$ is trivial and $|G_z| = 2n$", swapping the orbit $G(z)$ and the isotropy subgroup $G_z$.
   - **Resolution**: Formalized the true orbit-stabilizer counts $|G_z| = 1$ (`MulAction.stabilizer (DihedralGroup n) z = ⊥`) and $|G(z)| = 2n$ (`Nat.card (MulAction.orbit (DihedralGroup n) z) = 2 * n`) in `Papers.arxiv_2510_16509.dihedralComplex_stabilizer_eq_bot_of_no_reflection`.

4. **Half-open vs. closed fundamental sector in Appendix A.1.2 (`arXiv:2510.16509v1`, `main.tex:394-398`)**:
   - **Issue**: Line 394-396 describes "the closed sector" for the action of $D_n$ on $\mathbb{C}\setminus\{0\}$ yet defines $\mathcal{F} := \{ r e^{i\theta} : r \ge 0,\; \theta \in [0, \pi/n) \}$, which includes the origin $r = 0$ (not in $\mathbb{C}\setminus\{0\}$) and omits the upper boundary ray $\theta = \pi/n$. Points on the ray $\theta = \pi/n$ have orbits consisting solely of odd multiples of $\pi/n$ and therefore have no representative with $\theta \in [0, \pi/n)$.
   - **Resolution**: Proved the standard-Lean-axioms counterexample `Papers.arxiv_2510_16509.dihedralComplex_halfOpen_sector_not_surjective` showing that $\exp(i\pi/n)$ lies outside the $D_n$-saturation of the half-open sector $[0, \pi/n)$, and proved the sharp closed-sector coverage (`dihedralComplex_sector_coverage`), full closed-sector uniqueness with exact boundary stabilizers (`dihedralComplex_closed_sector_unique`), and trivial open-interior stabilizers (`dihedralComplex_open_sector_stabilizer_eq_bot`).

5. **Fundamental domain definition in Appendix A (`arXiv:2510.16509v1`, `main.tex:336-340`)**:
   - **Issue**: Appendix A defines a fundamental domain $D \subset X$ by requiring coverage ($X = G \cdot D$) and trivial stabilizers for every $d \in D$ ($gd = d \iff g = e$), while omitting orbit uniqueness (that distinct points of $D$ lie in distinct $G$-orbits).
   - **Resolution**: `Papers.arxiv_2510_16509.IsFundamentalDomain` in `TransformationGroups.lean` records the Appendix A definition verbatim for reference, while the dihedral fundamental-sector theorems in `DihedralGeometry.lean` (`dihedralComplex_sector_coverage`, `dihedralComplex_closed_sector_unique`, `dihedralComplex_sector_unique`) establish both coverage and sharp orbit uniqueness (accounting for the exact reflection-axis boundary stabilizers).
