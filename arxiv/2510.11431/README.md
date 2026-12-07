# Formalization of `arXiv:2510.11431v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A minimal and universal representation of fermionic wavefunctions (fermions = bosons + one)*
- **Author(s)**: Liang Fu
- **Copyright**: Copyright © 2025 Liang Fu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.11431 (`arXiv:2510.11431v1`); arXiv cond-mat.str-el (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This project formalizes the mathematical definitions, constructions, examples, and theorems of Liang Fu, *"A minimal and universal representation of fermionic wavefunctions (fermions = bosons + one)"* (`arXiv:2510.11431v1`, `main.tex`). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Module Map

| Module | Source section | Main formalized results |
|:--- |:--- |:--- |
| `Papers.arxiv_2510_11431.SymmetryAndLifting` | Section 1 (`main.tex` lines 54–163, 264–271) | `IsSymmetricOn`, `IsAntisymmetricOn`, `IsSignatureEncoderOn` (Properties 1 & 2), `twoSheetGraph`, `sheetLiftedFun`, `fermion_boson_lifting` (continuous two-sheeted Tietze lifting + $S_N$-averaging), and `restrict_lifted_isAntisymmetric`. |
| `Papers.arxiv_2510_11431.SignatureEncoders` | Section 2 (`main.tex` lines 164–259) | `pairProductEncoder`, `isSignatureEncoder_pairProductEncoder`, `IsSignatureEncoderOn.mul_symmetric_factor`, $d=1,2$ Vandermonde encoders (`realVandermondeEncoder`, `complexVandermondeEncoder`, `planarVandermondeEncoder`), $d=2$ quantum Hall LLL encoders (`quantumHallEncoder`, `lllSlaterMatrix_det_eq`), $d=4$ quaternion noncommutativity counterexample (`not_isAntisymmetric_quaternionVandermonde`), and all-dimension periodic reciprocal-lattice encoder (`ReciprocalBasis`, `IsIncommensurate`, `reciprocalSignatureEncoder`). |
| `Papers.arxiv_2510_11431.MultisymmetricPowerSums` | Section 3 Part A (`main.tex` lines 275–290) | `IsSetEmbeddingOn`, `continuous_factor_through_setEmbedding`, `MultiIndex`, `multisymmetricPowerSumMap`, `card_multiIndex` ($\binom{N+d}{d} - 1$), and `multisymmetricPowerSumMap_separates_orbits` (orbit separation over $\mathbb{R}^d$). |
| `Papers.arxiv_2510_11431.UniversalRepresentation` | Section 3 Part B (`main.tex` lines 261–317) | `parityGradedEval`, `parityGradedEval_isAntisymmetricOn`, `universal_parity_graded_representation`, `universal_parity_graded_representation_explicit`, `universal_parity_graded_representation_twoDim`, `universal_parity_graded_representation_reciprocal`, `hankel_det_eq_vandermonde_sq`, and `laughlin_wavefunction_parity_graded` ($\nu = 1/3$ Laughlin wavefunction). |
| `Papers.arxiv_2510_11431.RegularityAndExamples` | Section 4 (`main.tex` lines 322–344) | `naiveRatio_no_continuous_extension`, `twoBodyFeatureMap_mem_and_recovers`, `continuousOn_twoBodyFeatureRep`, `not_differentiableAt_twoBodyFeatureRep`, `contDiff_twoBodySmoothApprox`, and `twoBodySmoothApprox_uniform_bound` ($|f_\varepsilon - f| \le 2\varepsilon^{1/4}$ on $\Sigma$). |
