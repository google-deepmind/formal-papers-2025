# Every expansive $m$-concave operator has $m$-isometric dilation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Michał Buchała**, *"Every expansive $m$-concave operator has
$m$-isometric dilation"*, `arXiv:2507.07252v1` (`2025-07-09`, `arXiv:2507.07252v1`).

## Formalization Notes

- **Title**: *Every expansive $m$-concave operator has $m$-isometric dilation*
- **Author**: Michał Buchała
- **Source**: `arXiv:2507.07252v1` (`2025-07-09`), https://arxiv.org/abs/2507.07252

None.

## Source & Attribution

- **Title**: *Every expansive $ m $-concave operator has $ m $-isometric dilation*
- **Author(s)**: Michał Buchała
- **Copyright**: Copyright © 2025 Michał Buchała (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.07252 (`arXiv:2507.07252v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the compiled paper `arXiv:2507.07252v1` (`2025-07-09`):

- **Carriers**: Complex Hilbert spaces (`[NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]`), bounded linear operators `H →L[ℂ] H`, closed subspaces
  `ClosedSubmodule ℂ H`, orthogonal direct sums `WithLp 2 (H × lp (fun _ : ℕ ↦ H') 2)`, vector
  sequence spaces `lp (fun _ : ℕ ↦ H') 2`, and operator-valued polynomials
  `Polynomial (H' →L[ℂ] H')`, built on general operator-dilation foundations in
  `PaperLib.Analysis.OperatorDilation.{ConcaveOperator,MonotoneLimit,QIsometry,WeightedShift}`.
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Architecture

| Module | Contents |
| --- | --- |
| [`Papers/arxiv_2507_07252.lean`](Papers/arxiv_2507_07252/) | Top-level umbrella re-exporting all modules of the formalization. |
| [`Papers/arxiv_2507_07252/RieszSesquilinear.lean`](Papers/arxiv_2507_07252/RieszSesquilinear.lean) | Closed-range codomain restriction `codRestrictClosureRange`, dense-range Fréchet–Riesz sesquilinear representation `riesz_bounded_sesquilinear_of_dense_range`, transfer of self-adjointness and Loewner nonpositivity, intertwining contraction `contraction_on_closure_range_of_mConcave`, and Lemma 3.4 (`LemMConcaveAreQIsometries`). |
| [`Papers/arxiv_2507_07252/DilationMatrix.lean`](Papers/arxiv_2507_07252/DilationMatrix.lean) | Coordinate-zero inclusion `singleZeroCLM`, block dilation matrix `dilationMatrixOp` `(3.1)`, power formulas `LemMatrixRepresentationOfPowers` `(3.2)`, dilation property `isDilation_dilationMatrixOp`, orthogonal norm-squared splitting `norm_sq_pow_dilationMatrixOp`, and Lemma 3.3 (`LemMIsometricityOfDilation`, `isMIsometric_dilationMatrixOp_iff_re`). |
| [`Papers/arxiv_2507_07252/ExpansiveDilation.lean`](Papers/arxiv_2507_07252/ExpansiveDilation.lean) | Operator-valued polynomial `buchalaWeightPoly`, unilateral shift realization `exists_polynomial_shift_of_nonpos`, Theorem 3.1 (`ThmDilationOfMConcave`), Remark 3.5 (`exists_mConcave_dilation_of_qIsometry`, `degree_buchalaWeightPoly_of_ne_zero`, `natDegree_buchalaWeightPoly_of_ne_zero`), and Theorem 3.6 (`ThmDilationOf3ConcaveWithoutExpansivity`, `threeConcaveDilation_spec`). |
| [`Papers/arxiv_2507_07252/MinimalityAndExample.lean`](Papers/arxiv_2507_07252/MinimalityAndExample.lean) | Minimality Lemma 3.7 (`isMinimalSingleDilation_dilationMatrixOp`, `LemMinimalDilations`) and closed-join formula `(3.9)`, Corollary 3.8 (`CorMinimalDilations`, `CorMinimalDilations_threeConcave`), Example 3.9 (`badeaSuciuDefect`, `badeaSuciuDilationOp`, `not_areDilationsIsomorphic_buchala_badeaSuciu`, `exists_nonisomorphic_minimal_twoIsometric_dilations`), and concrete Hilbert-space witnesses. |

## Main Declarations

All paper-specific declarations reside in `namespace Papers.arxiv_2507_07252`.

| Paper Reference (`arXiv:2507.07252v1`) | Lean Declaration(s) |
| --- | --- |
| Preliminaries (`§2`): $\beta_m(T)$, expansivity, $m$-concavity, $m$-isometry, strict $m$-isometry, dilation, minimality, dilation isomorphism, unilateral weighted shift | `ContinuousLinearMap.betaOp`, `ContinuousLinearMap.IsExpansive`, `ContinuousLinearMap.IsMConcave`, `ContinuousLinearMap.IsMIsometric`, `ContinuousLinearMap.IsStrictMIsometric`, `OperatorDilation.IsDilation`, `OperatorDilation.IsMinimalSingleDilation`, `OperatorDilation.AreDilationsIsomorphic`, `OperatorDilation.weightedShift` |
| Block dilation matrix `(3.1)` (`FormDilationMatrix`) | `dilationMatrixOp`, `isDilation_dilationMatrixOp` |
| Theorem 3.1 (`ThmDilationOfMConcave`): $m$-isometric dilation of every expansive $m$-concave operator ($m \ge 2$) | `ThmDilationOfMConcave`, `exists_mConcave_dilation_of_qIsometry`, `buchalaWeightPoly`, `exists_polynomial_shift_of_nonpos` |
| Lemma 3.2 (`LemMatrixRepresentationOfPowers`, `(3.2)`): coordinate representation of $W^m$ | `LemMatrixRepresentationOfPowers`, `pow_dilationMatrixOp_fst`, `pow_dilationMatrixOp_snd_lt`, `pow_dilationMatrixOp_snd_ge`, `pow_dilationMatrixOp_inrLi` |
| Lemma 3.3 (`LemMIsometricityOfDilation`, `(3.3)`): characterization of $m$-isometricity of $W$ | `LemMIsometricityOfDilation`, `isMIsometric_dilationMatrixOp_iff_re`, `norm_sq_pow_dilationMatrixOp` |
| Lemma 3.4 (`LemMConcaveAreQIsometries`): $Q$-isometric majorant $Q \ge \beta_{m-1}(T)$ for expansive $m$-concave $T$ | `LemMConcaveAreQIsometries`, `contraction_on_closure_range_of_mConcave`, `riesz_bounded_sesquilinear_of_dense_range` |
| Remark 3.5: $S_{m-1} = I \iff T$ is $m$-isometric, strict $m$-isometricity of $S$, and exact degree $m - 1$ of $p(z)$ | `exists_mConcave_dilation_of_qIsometry`, `degree_buchalaWeightPoly_of_ne_zero`, `natDegree_buchalaWeightPoly_of_ne_zero` |
| Theorem 3.6 (`ThmDilationOf3ConcaveWithoutExpansivity`): $3$-isometric dilation of any $3$-concave operator without expansivity | `ThmDilationOf3ConcaveWithoutExpansivity`, `threeConcaveDilation_spec` |
| Lemma 3.7 (`LemMinimalDilations`, `(3.9)`): minimality $H \oplus \ell^2(\mathbb{N}, \overline{\mathcal{R}(U)}) = \bigvee_{n=0}^\infty W^n H$ | `LemMinimalDilations`, `isMinimalSingleDilation_dilationMatrixOp` |
| Corollary 3.8 (`CorMinimalDilations`): minimal $m$-isometric and minimal $3$-isometric dilations | `CorMinimalDilations`, `CorMinimalDilations_threeConcave` |
| Example 3.9: Badea–Suciu minimal $2$-isometric dilation $W'$ is not isomorphic to $W$ when $T$ is $2$-concave and non-isometric | `badeaSuciuDefect`, `badeaSuciuDilationOp`, `isDilation_badeaSuciuDilationOp`, `isMinimalSingleDilation_badeaSuciuDilationOp`, `isMIsometric_badeaSuciuDilationOp`, `not_areDilationsIsomorphic_buchala_badeaSuciu`, `exists_nonisomorphic_minimal_twoIsometric_dilations` |
| Concrete witnesses on $\ell^2(\mathbb{N}, \mathbb{C})$ and $\mathbb{C}^2$ | `perturbedShiftLp_nonisomorphic_minimal_twoIsometric_dilations`, `one_add_jordanNilpotent_minimal_threeIsometric_dilation` |
