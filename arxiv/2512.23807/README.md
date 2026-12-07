# Space-Time Variational Formulation for the Wave Equation with Source Term in $L^2(Q)$ (`arXiv:2512.23807`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization, verified under standard Lean axioms, of Marco Zank's paper *"A note on the space-time variational formulation for the wave equation with source term in $L^2(Q)$"* (`arXiv:2512.23807v2`, `zank.tex`).

## Source & Attribution

- **Title**: *A note on the space-time variational formulation for the wave equation with source term in $L^2(Q)$*
- **Author(s)**: Marco Zank
- **Copyright**: Copyright © 2026 Marco Zank (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.23807 (`arXiv:2512.23807v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalization Notes

- **Axioms**: Every theorem in `Papers/arxiv-2512.23807/` and `PaperLib/Analysis/Spectral/DirichletMaxMin/WeylBounds.lean` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Geometric & Dimensional Generality**: Let $d \ge 1$ (`[NeZero d]`), let $\Omega \subset \mathbb{R}^d$ be a bounded nonempty open domain (`Bornology.IsBounded`, `Set.Nonempty`), and let $T > 0$ define the space-time cylinder $Q = \Omega \times (0, T) \subset \mathbb{R}^{d+1}$. Because Courant–Fischer variational max–min Dirichlet Laplacian eigenvalues and two-sided polynomial Weyl bounds $c_1 (j+1)^{2/d} \le \kappa_j \le c_2 (j+1)^{2/d}$ hold on arbitrary bounded nonempty open domains $\Omega \subset \mathbb{R}^d$ (`PaperLib.Analysis.Spectral.DirichletMaxMin.WeylBounds`), the entire variational well-posedness and counterexample theory holds without restricting $d$ to $\{1, 2, 3\}$ or requiring boundary Lipschitz smoothness.
- **Unconditional Foundations & Explicit Hypotheses**: The space-time Sobolev spaces (`H11InitZero`, `H11TermZero`), Lions–Magenes homogeneous uniqueness (`eq_zero_of_hasZeroLateralTrace_hasZeroInitTrace_hasZeroInitVelocity_zero`), `H1BoxSpace`, `H1BoxWaveNormSpace`, `aWave`, `abs_aWave_le`, `aWaveCLM`, `norm_squareOp_le_norm_h1BoxSpace`, `infSup_aWave_eq`, and `l2ToH11TermZeroDual` are formulated completely unconditionally without `[Fact ...]` domain binders or unnecessary `[NeZero d]` hypotheses; spectral existence, stability, and counterexample theorems take explicit `[NeZero d]`, `Bornology.IsBounded`, `Set.Nonempty`, and `0 < T` hypotheses directly matching `zank.tex`.

## Statement & Proof Correspondence (`arXiv:2512.23807v2`)

| Source item (`zank.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Bilinear form $a_{H^1}$ (`zank:einf:aH1`, lines 57–63) | `aH1`, `aH1Bilin` | `WaveHilbert.lean` |
| Standard $H^1(Q)$ variational problem (`zank:einf:VFH1`, lines 64–67) | `IsWaveH1Solution`, `existsUnique_isWaveH1Solution` | `WaveHilbert.lean`, `WaveH1WellPosedness.lean` |
| Stability estimate (`zank:einf:stab`, lines 68–71) | `isWaveH1Solution_stability` | `WaveH1WellPosedness.lean` |
| Temporal regularity $u \in C([0,T]; H^1_0(\Omega))$, $\partial_t u \in C([0,T]; L^2(\Omega))$ (line 73) | `waveSpectralTrajectory`, `continuousOn_waveSpectralTrajectory`, `waveSpectralVelocity`, `continuousOn_waveSpectralVelocity`, `waveSpectralTrajectory_ae_eq_cylVal`, `waveSpectralVelocity_ae_eq_cylDt` | `WaveH1WellPosedness.lean` |
| Theorem 1 (`zank:einf:thm:InfSupH1`, lines 79–94): failure of dual stability and inf-sup for $a_{H^1}$ | `l2ToH11TermZeroDual`, `not_exists_aH1_dual_stability`, `not_exists_aH1_infSup` | `H1InfSupCounterexample.lean` |
| Section 2 (`zank:sec:FS`, lines 102–118): spaces $L^2(Q)$, $H^1(Q)$, $H^1_0(\Omega)$, $H^{1,1}_{0;0,}(Q)$, $H^{1,1}_{0;,0}(Q)$ | `L2Spatial`, `H10Spatial`, `L2Cylinder`, `H1Cylinder`, `H2Cylinder`, `h11InitZeroSubmodule`, `h11TermZeroSubmodule`, `H11InitZero`, `H11TermZero` | `FunctionSpaces.lean`, `WaveHilbert.lean` |
| Solution space $H^1_{0;0,}(Q;\square)$ and graph norm (lines 124–139) | `HasDistributionalWaveOp`, `HasZeroInitVelocity`, `h1BoxSubmodule`, `H1BoxSpace`, `squareOp`, `norm_sq_h1BoxSpace_eq`, `mem_h1BoxSubmodule_of_isWaveH1Solution` | `WaveInitVelocity.lean`, `WaveBoxSpace.lean`, `WaveH1WellPosedness.lean` |
| Lemma 2 (lines 141–154): norm equivalence on $H^1_{0;0,}(Q;\square)$ | `norm_squareOp_le_norm_h1BoxSpace`, `norm_h1BoxSpace_le_mul_norm_squareOp` | `WaveWellPosedness.lean` |
| Wave-operator inner product, uniqueness, and bilinear form $a(\cdot, \cdot)$ (`zank:VF:VF_0`, lines 156–168) | `eq_zero_of_hasZeroLateralTrace_hasZeroInitTrace_hasZeroInitVelocity_zero`, `H1BoxWaveNormSpace`, `aWave`, `abs_aWave_le`, `aWaveCLM` | `WaveUniqueness.lean`, `WaveBoxSpace.lean` |
| Theorem 3 & line 97 (lines 170–211): inf-sup conditions, unique solvability, exact stability $\|\square u\|_{L^2(Q)} = \|f\|_{L^2(Q)}$, and solution isomorphism | `infSup_aWave_eq`, `exists_aWave_ne_zero`, `existsUnique_waveBoxVariational`, `norm_squareOp_eq_of_waveBoxVariational`, `waveBoxSolutionEquiv`, `waveBoxGraphSolutionEquiv` | `WaveWellPosedness.lean` |
| Remark 4 (lines 213–215): superposition for inhomogeneous boundary/initial data | `existsUnique_inhomogeneous_waveBoxVariational`, `waveBoxSuperposition_variational_eq` | `WaveWellPosedness.lean` |
| Weyl asymptotic bounds (`zank:VF:Weyl`, lines 217–225) | `TauCeti.PDE.exists_weyl_bounds_dirichletVariationalEigenvalue`, `TauCeti.PDE.exists_dirichletEigenbasis_laplacian_with_weyl_bounds` | `PaperLib/Analysis/Spectral/DirichletMaxMin/WeylBounds.lean` |
| Theorem 5 (lines 227–284): $H^1_{0;0,}(Q;\square) \not\subset H^2(0, T; L^2(\Omega))$ and $H^1_{0;0,}(Q;\square) \not\subset H^2(Q)$ | `zankMode`, `integral_zankMode_sq`, `integral_deriv_zankMode_sq`, `integral_two_sin_sqrt_mul_sq`, `integral_deriv_deriv_zankMode_sq`, `HasSecondWeakTimeDeriv`, `hasSecondWeakTimeDeriv_of_mem_h2Cylinder`, `zankCounterexampleBox`, `not_hasSecondWeakTimeDeriv_zankCounterexample`, `exists_h1BoxSpace_not_hasSecondWeakTimeDeriv`, `exists_h1BoxSpace_not_mem_h2Cylinder` | `SpectralModes.lean`, `Counterexamples.lean` |

## Module Structure

- `Papers/arxiv-2512.23807.lean`: root umbrella importing all modules below.
- `Papers/arxiv-2512.23807/SpectralModes.lean`: 1D Duhamel harmonic-oscillator modes, resonant modes, Zank's Fourier modes, and Weyl series summability/divergence.
- `Papers/arxiv-2512.23807/FunctionSpaces.lean`: space-time cylinder coordinates, Lebesgue and Sobolev function spaces, and trace predicates.
- `Papers/arxiv-2512.23807/WaveFormulation.lean`: smooth test-function and modal tensor-product embeddings into $H^1(Q)$.
- `Papers/arxiv-2512.23807/WaveSpaces.lean`: cylinder Fubini identities, slice-wise traces, fundamental theorem of calculus, and sharp Poincaré inequalities.
- `Papers/arxiv-2512.23807/WaveHilbert.lean`: Hilbert space structures on $H^{1,1}_{0;0,}(Q)$ and $H^{1,1}_{0;,0}(Q)$ and bilinear form $a_{H^1}$.
- `Papers/arxiv-2512.23807/WaveInitVelocity.lean`: weak initial velocity trace $\partial_t v(\cdot, 0) = 0$, $L^2(0, T)$ backward-primitive test extension, and Fubini triangular symmetry identities.
- `Papers/arxiv-2512.23807/WaveUniqueness.lean`: unconditional Lions–Magenes time-integrated uniqueness in $H^1_{0;0,}(Q;\square)$.
- `Papers/arxiv-2512.23807/WaveBoxSpace.lean`: solution space $H^1_{0;0,}(Q;\square)$ with graph and wave-operator norms and bilinear form $a(\cdot,\cdot)$.
- `Papers/arxiv-2512.23807/WaveModalCalculus.lean`: global $C^1(\mathbb{R})$ zero-extended Duhamel modes and orthogonal modal $L^2(Q)$ projections `modalRhs` with Parseval convergence.
- `Papers/arxiv-2512.23807/WaveModalSynthesis.lean`: modal synthesis of Duhamel solutions and distributional wave-operator identities.
- `Papers/arxiv-2512.23807/WaveH1WellPosedness.lean`: well-posedness, stability, $H^1_{0;0,}(Q;\square)$ regularity, and continuous trajectories in $H^1_0(\Omega)$ and $L^2(\Omega)$.
- `Papers/arxiv-2512.23807/WaveWellPosedness.lean`: norm equivalence, inf-sup conditions, unique solvability, isometric solution isomorphism, and superposition.
- `Papers/arxiv-2512.23807/H1InfSupCounterexample.lean`: dual embedding into $[H^{1,1}_{0;,0}(Q)]'$ and failure of $H^1$ dual stability and inf-sup (`zank:einf:thm:InfSupH1`).
- `Papers/arxiv-2512.23807/Counterexamples.lean`: non-inclusion $H^1_{0;0,}(Q;\square) \not\subset H^2(0, T; L^2(\Omega))$ and $H^1_{0;0,}(Q;\square) \not\subset H^2(Q)$.
- `PaperLib/Analysis/Spectral/DirichletMaxMin/WeylBounds.lean`: reusable library development of eigenbasis Parseval energy identities, Courant–Fischer eigenvalue identification, and two-sided Weyl bounds on $W^{1,2}_0(\Omega)$.

## Formalization Notes

Source: Marco Zank, *"A note on the space-time variational formulation for the wave equation with source term in $L^2(Q)$"*, `arXiv:2512.23807v2` (`zank.tex`).
