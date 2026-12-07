# HYCO: Hybrid-Cooperative Learning for Data-Driven PDE Modeling

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **HYCO: Hybrid-Cooperative Learning for Data-Driven PDE Modeling** by Lorenzo Liverani and Enrique Zuazua (`arXiv:2509.14123`).

## Formalization Notes

Lorenzo Liverani and Enrique Zuazua, *HYCO: Hybrid-Cooperative Learning for Data-Driven PDE Modeling*, `arXiv:2509.14123`.

None.

## Source & Attribution

- **Title**: *HYCO: Hybrid-Cooperative Learning for Data-Driven PDE Modeling*
- **Author(s)**: Lorenzo Liverani, Enrique Zuazua
- **Copyright**: Copyright © 2025 Lorenzo Liverani, Enrique Zuazua (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.14123 (`arXiv:2509.14123v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, and theorems in `arXiv:2509.14123` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external axiomatized pillars and zero open-conjecture hypotheses:

- **Formalized in full**: the cooperative two-player optimization formulation (Section 1.2, Eq. (1.1)), deep neural network architectures with and without residual skip connections (Eq. (2.1)), empirical data-discrepancy, relative $L^2$, and relative Euclidean parameter error metrics (Eqs. (2.2)–(2.4)), the moving-window parameter stabilization stopping criterion (Eq. (2.5)), abstract continuous and ghost-point HYCO loss functionals (Eqs. (5.2)–(5.4)), idealized Gauss–Seidel block-coordinate descent (Algorithm 1), continuous benchmark coefficients and fluxes (Eqs. (6.2), (7.1)), Nash equilibrium definitions (Definition 8.1), exact potential-game structure and partial Fréchet derivative identities, convex two-player Nash equilibrium existence on compact metrizable subsets of locally convex Hausdorff topological vector spaces (Proposition 8.2), homogeneous-Dirichlet Poisson $H^2(\Omega) \cap H^1_0(\Omega) \Subset C^0(\overline{\Omega})$ solution operators on bounded $C^{1,1}$ domains ($1 \le d \le 3$), Radon signed-measure relaxation of shallow ReLU networks (Eqs. (8.2)–(8.5)), and Nash equilibrium existence for the relaxed HYCO Poisson–measure game (Theorem 8.3).
- **Outside formal theorem scope**: numerical PDE discretizations (finite-difference Gray–Scott in Section 3, Gmsh $P_1$ finite-element Helmholtz in Section 6, and finite-volume Godunov Lighthill–Whitham–Richards in Section 7), stochastic optimizer benchmarks (Adam, L-BFGS-B, PINN, SA-PINN, Gauss–Newton, Ensemble Kalman Inversion), and narrative survey or hyperparameter guidance in Sections 4, 9, and Appendix A.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Section 1.2 (Eq. (1.1)) | Cooperative physical, synthetic, and joint HYCO loss functionals | `Papers/arxiv_2509_14123/PotentialGame.lean` |
| Section 2 | Residual and feedforward DNNs (Eq. (2.1)), error metrics (Eqs. (2.2)–(2.4)), moving-window stopping criterion (Eq. (2.5)) | `Papers/arxiv_2509_14123/Preliminaries.lean` |
| Section 5 | Abstract empirical and space-time/ghost-point interaction losses (Eqs. (5.2)–(5.4)); idealized Gauss–Seidel block-coordinate descent (Algorithm 1) | `Papers/arxiv_2509_14123/Preliminaries.lean`, `Papers/arxiv_2509_14123/PotentialGame.lean` |
| Sections 6–7 | Continuous Gaussian Helmholtz coefficients and forcing (Eq. (6.2)), uniform ellipticity; Greenshields traffic flux (Eq. (7.1)) and strict concavity | `Papers/arxiv_2509_14123/Preliminaries.lean` |
| Section 8 (Definition 8.1, Proposition 8.2) | Pure Nash equilibria, exact potential-game structure, partial Fréchet derivative identities, and convex two-player Nash equilibrium existence via Kakutani–Fan–Glicksberg | `Papers/arxiv_2509_14123/PotentialGame.lean` |
| Section 8 (Poisson Dirichlet model) | Strong $H^2(\Omega) \cap H^1_0(\Omega)$ Poisson solver on bounded $C^{1,1}$ domains, compact Morrey embedding $H^2(\Omega) \Subset C^0(\overline{\Omega})$ ($1 \le d \le 3$), weak compactness/metrizability of $\mathcal{B}_C$, and physical loss $\mathsf{L}_{\mathrm{phy}}$ | `Papers/arxiv_2509_14123/PoissonDirichlet.lean` |
| Section 8 (Eqs. (8.2)–(8.5)) | Shallow $P$-neuron ReLU network, non-convexity of $\ell^1$-regularized empirical loss, Radon signed-measure predictor $\tilde{u}_\mu$, Dirac atomic embedding, weak-$*$ compactness/metrizability of $\mathcal{A}_R$, weak-$*$ to strong-$L^2(\Omega)$ continuity, and convex synthetic loss $\mathsf{L}_{\mathrm{syn}}$ | `Papers/arxiv_2509_14123/MeasureRelaxedNetwork.lean` |
| Section 8 (Theorem 8.3) | Coupled Poisson–measure HYCO game, pure Nash equilibrium existence on $\mathcal{B}_C \times \mathcal{A}_R$, and active nonzero equilibrium witness on the unit ball ($1 \le d \le 3$) | `Papers/arxiv_2509_14123/PoissonRelaxedGame.lean` |

## Key Formalized Declarations

- **Exact potential-game & convex Nash equilibrium theory** (`PotentialGame.lean`):
  - `Papers.arxiv_2509_14123.IsHYCONashEquilibriumOn` and `Papers.arxiv_2509_14123.IsMinNashEquilibriumOn`
  - `Papers.arxiv_2509_14123.isExactPotentialOn_neg_hycoJointLoss`, `Papers.arxiv_2509_14123.fderiv_hycoJointLoss_right_eq`, and `Papers.arxiv_2509_14123.fderiv_hycoJointLoss_left_eq`
  - `Papers.arxiv_2509_14123.antitone_hycoJointLoss_of_forall_isExactGaussSeidelStep` and `Papers.arxiv_2509_14123.isHYCONashEquilibriumOn_of_isFixedPt_gaussSeidel`
  - `Papers.arxiv_2509_14123.exists_isMinNashEquilibriumOn_of_convex_seqLowerSemicontinuousOn` and `Papers.arxiv_2509_14123.exists_isHYCONashEquilibriumOn_of_convex_seqLowerSemicontinuousOn`
- **Elliptic PDE & Radon measure relaxation** (`PoissonDirichlet.lean`, `MeasureRelaxedNetwork.lean`):
  - `Papers.arxiv_2509_14123.poissonDirichletH2Op`, `Papers.arxiv_2509_14123.sobolevH2ToContinuousOp`, `Papers.arxiv_2509_14123.poissonDirichletContOp`, and `Papers.arxiv_2509_14123.poissonDirichletL2Op`
  - `Papers.arxiv_2509_14123.not_convexOn_shallowSparsityRegLoss`, `Papers.arxiv_2509_14123.relaxedReLUPredictor`, `Papers.arxiv_2509_14123.atomicNeuronMeasure`, and `Papers.arxiv_2509_14123.continuousOn_relaxedReLUPredictorL2_weakStar`
- **Relaxed HYCO Nash equilibrium existence** (`PoissonRelaxedGame.lean`):
  - `Papers.arxiv_2509_14123.exists_relaxedHYCO_isMinNashEquilibriumOn` and `Papers.arxiv_2509_14123.exists_relaxedHYCO_isHYCONashEquilibriumOn`
  - `Papers.arxiv_2509_14123.exists_unitBall_relaxedHYCO_nonzero_nashEquilibrium`
