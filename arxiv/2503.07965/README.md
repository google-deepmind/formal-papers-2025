# On Minimizing Phase Space Energies (`arXiv:2503.07965v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On Minimizing Phase Space Energies* by Michael Updike, Nicholas Bohlsen, Hong Qin, and Nathaniel Fisch (`arXiv:2503.07965v1`, staged from `2nd_draft.tex`).

## Formalization Notes

All references below are to the compiled preprint `2nd_draft.tex` (`arXiv:2503.07965v1`). Every item below has both a compiling Lean 4 disproof under standard Lean axioms and a verified formalization of the intended sharp statement.

### 1. Theorem `\ref{main}`: Symplectic Eigenvalue Count and Index Pairing

- **Source location**: Section 2.6, Theorem `\ref{main}` (`2nd_draft.tex`, lines 248–253).
- **Note**: The theorem statement lists $2n$ symplectic eigenvalues $\lambda_1^V \geq \dots \geq \lambda_{2n}^V > 0$ and $\lambda_1^H \geq \dots \geq \lambda_{2n}^H > 0$, and writes
  $$\inf_{S \in Sp(2n)} \mathrm{tr}(S V S^T H) = 2 \sum_{i=1}^n \lambda_i^H \lambda_{n+i-1}^V.$$
  In $2n$ dimensions, a symmetric positive-definite matrix has $n$ (not $2n$) symplectic eigenvalues $\lambda_1 \geq \dots \geq \lambda_n > 0$ (matching Section 2.2, line 150, where $\pm i \lambda_i$ are the $2n$ eigenvalues of $J M$), and the anti-monotonic pairing in the infimum is $\lambda_i^H \lambda_{n+1-i}^V$ rather than $\lambda_i^H \lambda_{n+i-1}^V$ (as written in Eq. `\ref{gromov}` on line 161 and Eq. `\ref{18}` on line 256).
- **Lean counterexample**: `Papers.arxiv_2503_07965.main_erratum_fin_two_ne` ([`GromovEnergy.lean`](Papers/arxiv_2503_07965/GromovEnergy.lean)) constructs $V = H = \mathrm{diag}(2, 1, 2, 1)$ in dimension $2n = 4$, where the true trace infimum is $8$, whereas the $n + i - 1$ indexing on the descending $4$-tuple $[2, 2, 1, 1]$ yields $10 \neq 8$ (and $12 \neq 8$ if applied to both factors).
- **Amended formalization**: `Papers.arxiv_2503_07965.iInf_trace_symplecticGroup_eq` and `Papers.arxiv_2503_07965.iInf_trace_mul_transpose_symplecticGroup_eq` ([`GromovEnergy.lean`](Papers/arxiv_2503_07965/GromovEnergy.lean)).

### 2. Section 2.3, Example 1: Normalization and Prefactor Discrepancies

- **Source location**: Section 2.3, Example 1 (`2nd_draft.tex`, lines 173–193).
- **Note**: For $f_0(\mathbf{z}, R) = \frac{6}{R^2 |B(R)|} \chi_{B(R)}$ and $\mathcal{E}(\mathbf{z}, \varepsilon) = x^2 + \varepsilon^2 y^2 + p_x^2 + p_y^2$:
  - Line 175 writes $N = 1$ and $E[f_0] = 3 + \varepsilon$, whereas direct integration yields $N = \frac{6}{R^2}$ ($\neq 1$ whenever $R \neq \sqrt{6}$, while $H = \mathbb{I}_4$ holds as stated) and $E[f_0] = 3 + \varepsilon^2$ ($\neq 3 + \varepsilon$ whenever $\varepsilon \neq 1$).
  - Lines 177 and 187 write $E_{SL(4)} = \varepsilon^{1/2}$ and $E_{Sp(4)} = \frac{1}{2}(1 + \varepsilon)$, omitting an overall factor of $4$; the actual values are $E_{SL(4)} = 4 \varepsilon^{1/2}$ and $E_{Sp(4)} = 2(1 + \varepsilon)$, consistent with the reported inaccessible fractions $F_{SL(4)} = \frac{4 \varepsilon^{1/2}}{3 + \varepsilon^2}$ (line 181) and $F_{Sp(4)} = \frac{2 + 2\varepsilon}{3 + \varepsilon^2}$ (line 191).
  - Line 183 writes the optimal $SL(4)$ pushforward prefactor as $\frac{1}{|B(R)|}$, omitting the factor $\frac{6}{R^2}$ retained in the $Sp(4)$ pushforward on line 193.
- **Lean counterexamples**: `Papers.arxiv_2503_07965.example1_erratum_particleNumber_ne_one`, `example1_erratum_initialEnergy_ne`, `example1_erratum_linearGardner_ne`, `example1_erratum_linearGromov_ne`, and `example1_erratum_pushed_prefactor_ne` ([`Examples12.lean`](Papers/arxiv_2503_07965/Examples12.lean)).
- **Amended formalization**: `particleNumber_example1Dist`, `distributionEnergy_example1Dist`, `linearGardnerEnergy_example1Dist`, `linearGromovEnergy_example1Dist`, and `linearTransformDist_example1MinimizerSL_apply` ([`Examples12.lean`](Papers/arxiv_2503_07965/Examples12.lean)).

### 3. Section 2.6, Example 4: Parenthesization and Image Ellipsoid

- **Source location**: Section 2.6, Example 4 (`2nd_draft.tex`, lines 237 and 247).
- **Discrepancies**:
  1. Line 237 writes $H = \frac{R^{2n+2}}{2n+2(2n)} |S^{2n-1}| \mathbb{I}_{2n}$ and $E_{Sp(2n)} = \frac{R^{2n+2}}{n+1(2n)} |S^{2n-1}|$, omitting parentheses around $(2n + 2)$ and $(n + 1)$ in the denominators $2n(2n+2)$ and $2n(n+1)$ (written in full on lines 241 and 245).
  2. Line 247 writes "Since the areas of $B(R)$ and $El(M)$ necessarily agree", whereas the transformed ball is $\mathbf{z}_0 + El(M^{-1})$ (lines 239–243). Consequently $|M| = R^{4n}$ equates $\mathrm{vol}(B(R))$ with $\mathrm{vol}(El(M^{-1}))$ rather than $\mathrm{vol}(El(M))$.
- **Lean counterexamples**: `Papers.arxiv_2503_07965.example4_erratum_unparenthesized_coeff_ne` and `Papers.arxiv_2503_07965.example4_erratum_volume_ellipsoid_ne` ([`Example4.lean`](Papers/arxiv_2503_07965/Example4.lean)).
- **Amended formalization**: `covarianceMatrix_openBallIndicator`, `linearGromovEnergy_example4Potential_eq`, and `affine_gromov_nonSqueezing` ([`Example4.lean`](Papers/arxiv_2503_07965/Example4.lean)).

### 4. Appendix Section 4.2: Dyadic Volume Factor and Trimmed Collar Width

- **Source location**: Appendix Section 4.2 (`2nd_draft.tex`, lines 309 and 315).
- **Discrepancies**:
  1. Line 309 defines the discrete restacking energy $E^{(n)} = \sum_{i=1}^{\infty} f(\lambda_{i,f}) \mathcal{E}(\lambda_{i,\mathcal{E}})$ without the dyadic cell volume factor $h^{2n}$ ($h = 2^{-k}$); without $h^{2n}$, the sum diverges to $+\infty$ as $h \to 0^+$ even for continuous compactly supported $f_0 \geq 0$ and $\mathcal{E} \geq 1$.
  2. Line 315 chooses the collar width $\delta = \exp(1/h)$ before taking $h \to 0^+$. Because $1 < \exp(1/h) \to +\infty$ for $h > 0$, removing width $\delta$ from cells of side length $h \leq 1$ makes every trimmed cell empty. Taking $\delta = \exp(-1/h)$ yields $0 < \delta \to 0^+$ with $2\delta < h$ for small $h$.
- **Lean counterexamples**: `Papers.arxiv_2503_07965.tendsto_unscaledDyadicDiscreteEnergy_atTop`, `one_lt_exp_one_div_of_pos`, `tendsto_exp_one_div_dyadicStep_atTop`, and `trimmedDyadicCell_exp_one_div_eq_empty` ([`AppendixRestackingGrid.lean`](Papers/arxiv_2503_07965/AppendixRestackingGrid.lean)).
- **Amended formalization**: `dyadicDiscreteEnergy`, `tendsto_exp_neg_one_div_dyadicStep_zero` ([`AppendixRestackingGrid.lean`](Papers/arxiv_2503_07965/AppendixRestackingGrid.lean)), `exists_hamDiff_permute_trimmedBoxes` ([`AppendixRestackingBoxes.lean`](Papers/arxiv_2503_07965/AppendixRestackingBoxes.lean)), and `exists_radius_tendsto_dyadicDiscreteEnergy_gardnerEnergy`, `hamGromovEnergy_eq_gardnerEnergy` ([`AppendixRestacking.lean`](Papers/arxiv_2503_07965/AppendixRestacking.lean)).

### 5. Appendix Section 4.3: 1D Bump-on-Tail Extracted Energy and Shift Typo

- **Source location**: Appendix Section 4.3 (`2nd_draft.tex`, lines 323 and 329).
- **Discrepancies**:
  1. Line 323 states that moving the bump $n_1 \delta(p - p_0)$ to $p = 0$ under $\mathcal{E}(p) = \frac{p^2}{2}$ extracts an energy per unit volume of $p_0^2 n_1$. Consistent with $\mathcal{E}(p) = \frac{p^2}{2}$ and Eq. (19) on line 327 at $\delta p = 0$, the initial energy density is $\frac{n_0 T}{2} + \frac{n_1 p_0^2}{2}$, so the extracted energy density is $\frac{n_1 p_0^2}{2}$.
  2. Line 329 writes $\delta p = -\frac{n_1 p_1}{n_0 + n_1}$, where $p_1$ is a typographical slip for $p_0$.
- **Counterexample and formalization**: `Papers.arxiv_2503_07965.bumpOnTail1D_extracted_energy_ne_unhalved`, `bumpOnTail1D_extracted_energy_eq`, and `integral_momentum1D_map_shift_eq_zero_iff` ([`AppendixBumpOnTail.lean`](Papers/arxiv_2503_07965/AppendixBumpOnTail.lean)).

## Source & Attribution

- **Title**: *On Minimizing Phase Space Energies*
- **Author(s)**: Michael Updike, Nicholas Bohlsen, Hong Qin, Nathaniel Fisch
- **Copyright**: Copyright © 2025 Michael Updike, Nicholas Bohlsen, Hong Qin, Nathaniel Fisch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.07965 (`arXiv:2503.07965v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2503_07965.lean` and `Papers/arxiv_2503_07965/*.lean` live inside `namespace Papers.arxiv_2503_07965` and are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, external pillar axioms, or open-conjecture hypotheses.

- **Formalized mathematical content**: Every definition, construction, equation, theorem, example, and appendix proof in Sections 1–2 (including Theorems `\ref{main}` and `\ref{GTM}` and Examples 1–4) and Appendix Sections 4.1–4.4 of `2nd_draft.tex` (`arXiv:2503.07965v1`), including constructive proofs of both the Liang–Bai–Li indefinite pencil trace minimization theorem (`PencilTrace.lean`) and the Hamiltonian restacking equality `hamGromovEnergy = gardnerEnergy` (`AppendixRestacking.lean`).
- **Expository discussion and figures**: Section 3 (*Discussion*) contains qualitative physics remarks and future numerical outlook without formal theorem claims; Figures 1 and 2 (`example1.pdf`, `example2.pdf`) plot the closed-form energy functions and inaccessible fractions whose exact values, tangencies, asymptotics, and non-differentiability at $\varepsilon = 1$ are proved in `Examples12.lean`.
- **Statement discrepancies**: Five compiled indexing, prefactor, sign, and grouping discrepancies in `arXiv:2503.07965v1` are paired with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| File | Source Section(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2503_07965.lean`](Papers/arxiv_2503_07965/) | Umbrella re-export | Re-exports all 15 modules in `Papers.arxiv_2503_07965`. |
| [`Basic.lean`](Papers/arxiv_2503_07965/Basic.lean) | §1 (`lines 101–107`), §2 (`lines 110–130`) | `PhaseSpace`, `QuadraticPotential`, `CenteredQuadraticPotential`, `distributionEnergy`, `linearGromovEnergy`, `linearGardnerEnergy`, moments `(N, c, H)`, `posDef_covarianceMatrix`, and `iInf_translate_distributionEnergy`. |
| [`GardnerEnergy.lean`](Papers/arxiv_2503_07965/GardnerEnergy.lean) | §2.1 (`lines 132–144`) | `SO(2n)` diagonalization, AM-GM trace-determinant bound `trace_specialLinearGroup_ge`, `SO(2n)` minimizer characterization, and `linearGardnerEnergy_eq`. |
| [`Williamson.lean`](Papers/arxiv_2503_07965/Williamson.lean) | §2.2 (`lines 146–166`) | Descending symplectic spectrum `symplecticEigenvaluesDesc`, `J M` imaginary eigenvalues, trace congruence, reversal bound `iInf_trace_symplecticGroup_le`, and `SO(2)ⁿ` minimizer family `symplecticRotation`. |
| [`PencilSpectrum.lean`](Papers/arxiv_2503_07965/PencilSpectrum.lean) | §2.6 (`lines 259–268`) | Indefinite signature matrix `indefiniteJ`, simultaneous congruence diagonalization, and ordered Hermitian pencil eigenvalues `pencilEigenvaluesPos`, `pencilEigenvaluesNeg`. |
| [`PencilTrace.lean`](Papers/arxiv_2503_07965/PencilTrace.lean) | §2.6 (`lines 259–268`, Theorem `\ref{GTM}`) | Constructive proof of the Liang–Bai–Li indefinite pencil trace minimization theorem for definite (`iInf_trace_indefinite_pencil_of_posDef`) and semidefinite (`iInf_trace_indefinite_pencil_of_posSemidef`) pencils. |
| [`GromovEnergy.lean`](Papers/arxiv_2503_07965/GromovEnergy.lean) | §2.2 (`lines 155–172`), §2.6 (`lines 248–282`) | Doubled `4n × 4n` pencil embedding (`doubledSymplecticEmbed`), Theorem `\ref{main}` (`iInf_trace_symplecticGroup_eq`), `main_erratum_fin_two_ne`, `linearGromovEnergy_eq`, `gromovMinimizerSp`, AM-GM comparison `linearGardnerEnergy_le_linearGromovEnergy_explicit`, and `n = 1` equality. |
| [`Examples12.lean`](Papers/arxiv_2503_07965/Examples12.lean) | §2.3–§2.4 (`lines 173–226`) | Example 1 uniform ball `linearGardnerEnergy_example1Dist` (`4 √ε`), `linearGromovEnergy_example1Dist` (`2 (1 + ε)`), `gardnerEnergy_example1Dist`, asymptotic divergence, Example 1 formalization notes disproofs; Example 2 anisotropic Gaussian, `linearGromovEnergy_example2Dist_lt`/`ge`, tangency at `1/2` and `2`, and `not_differentiableAt_linearGromovEnergy_example2Dist_one`. |
| [`Example3.lean`](Papers/arxiv_2503_07965/Example3.lean) | §2.5 (`lines 228–233`) | `ellipsoid`, `volume_ellipsoid`, `exists_specialLinear_map_ellipsoid`, `gardnerEnergy_ellipsoidIndicator_eq_linearGardnerEnergy`, `image_ellipsoid_eq_of_homeomorph_eq_gardnerEnergy`, and `ellipsoid_linearlySymplectomorphic_iff`. |
| [`Example4.lean`](Papers/arxiv_2503_07965/Example4.lean) | §2.6 (`lines 234–247`) | Symplectic balls/cylinders, `linearGromovEnergy_example4Potential_eq`, `affine_gromov_nonSqueezing`, `affine_gromov_nonSqueezing_isAffineSymplectomorphism`, and Example 4 formalization notes disproofs. |
| [`AppendixDegenerate.lean`](Papers/arxiv_2503_07965/AppendixDegenerate.lean) | §4.1 (`lines 294–302`) | Extension of `linearGromovEnergy` and `linearGardnerEnergy` to positive-semidefinite potentials and `ε → 0⁺` regularization limits `tendsto_linearGromovEnergy_regularize`, `tendsto_linearGardnerEnergy_regularize`. |
| [`AppendixRestackingGrid.lean`](Papers/arxiv_2503_07965/AppendixRestackingGrid.lean) | §1 (`lines 90–96`), §4.2 (`lines 303–315`) | `gardnerEnergy`, `IsCompactlySupportedHamDiff`, `hamGromovEnergy`, Liouville volume preservation, dyadic cells, `dyadicDiscreteEnergy`, 1D Schwarz rearrangement, and Section 4.2 formalization notes witnesses. |
| [`AppendixRestackingBoxes.lean`](Papers/arxiv_2503_07965/AppendixRestackingBoxes.lean) | §1, §4.2 (`lines 309–317`) | Constructive compactly supported Hamiltonian box permutations `exists_hamDiff_permute_trimmedBoxes` and discontinuous cell permutation `dyadicPermEquiv`. |
| [`AppendixRestacking.lean`](Papers/arxiv_2503_07965/AppendixRestacking.lean) | §1 (`lines 92–95`), §4.2 (`lines 309–317`) | Discrete-to-continuous restacking convergence `exists_radius_tendsto_dyadicDiscreteEnergy_gardnerEnergy` and `hamGromovEnergy_eq_gardnerEnergy` (`1 ≤ n`). |
| [`AppendixBumpOnTail.lean`](Papers/arxiv_2503_07965/AppendixBumpOnTail.lean) | §4.3 (`lines 318–337`) | 1D and 3D bump-on-tail measures, global rearrangement bound `le_integral_kineticEnergy1D_rearrangement`, shift minimizers `iInf_kineticEnergy1D_map_shift`, `SL(3)` squeezing `iInf_kineticEnergy3D_affine_specialLinear`, and Section 4.3 formalization notes checks. |
| [`AppendixHamiltonianFlows.lean`](Papers/arxiv_2503_07965/AppendixHamiltonianFlows.lean) | §4.4 (`lines 338–354`) | Quadratic/linear Hamiltonian flows, `exists_mem_symplecticGroup_not_mem_range_exp`, Wüstner two-exponential decomposition `exists_mul_exp_symplecticJ_mul_eq`, `mem_symplecticGroup_iff_exists_timeDependentQuadraticFlow`, and `isAffineSymplectomorphism_iff_exists_inhomogeneousQuadraticFlow`. |

## Canonical Upstream Carriers

The formalization builds directly on canonical types and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:
- Symplectic and special linear matrix groups: `Matrix.symplecticGroup (Fin n) ℝ`, `Matrix.symplecticJ n`, `Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ`, `Matrix.orthogonalGroup`, `Matrix.specialOrthogonalGroup`, `Matrix.unitaryGroup`, and `Matrix.PosDef`/`Matrix.PosSemidef`.
- Matrix analysis and Williamson normal form: `PaperLib.Analysis.Matrix.{WeightedGeometricMean,SymplecticEigenvalues,CongruenceDiag,VonNeumannTrace}`, `PaperLib.Analysis.Convex.Majorization`, `TauCeti.Analysis.Matrix.{Sqrt,Rpow,HermitianSignature.Basic,Polar.Symplectic,UnitaryGroup.Connected,Eigenvalues.Basic}`, and `TauCeti.Analysis.InnerProductSpace.CourantFischer`.
- Symplectic geometry, flows, and rearrangement: `PaperLib.Geometry.SymplecticFloer.NonSqueezing` (`TauCeti.symplecticBall`, `TauCeti.symplecticCylinder`), `TauCeti.Geometry.Symplectic.{Hamiltonian.TimeDependent,Hamiltonian.Standard,StandardCompatible,Darboux.Basis}`, `TauCeti.Geometry.Lie.Exponential.Matrix.Symplectic`, `TauCeti.MeasureTheory.Function.SchwarzRearrangement`, and `TauCeti.Analysis.Calculus.BumpFunction.Cutoff`.

## Verification

Build the full target and verify module axioms with:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2503_07965'
```
