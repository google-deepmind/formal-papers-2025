# Positivity of GCD Tensors and Their Determinants (`arXiv:2506.24053v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Projesh Nath Choudhury
and Krushnachandra Panigrahy, *Positivity of GCD tensors and their determinants*
(`GCD-tensor-v9.tex`, `arXiv:2506.24053v2`), proved under standard
Lean axioms.

## Source & Attribution

- **Title**: *Positivity of GCD tensors and their determinants*
- **Author(s)**: Projesh Nath Choudhury, Krushnachandra Panigrahy
- **Copyright**: Copyright © 2026 Projesh Nath Choudhury, Krushnachandra Panigrahy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.24053 (`arXiv:2506.24053v2`); DOI: https://doi.org/10.1016/j.laa.2025.11.007; Linear Algebra and its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

- **Reusable `PaperLib` foundations** (under standard Lean axioms):
  - `PaperLib.LinearAlgebra.StructuredTensor` (`Basic`, `Positivity`, `Dominance`, `Eigenvalue`,
    `CompletelyPositive`, `GeneralProduct`, `Determinant`): cubic tensors `CubicTensor m n R`,
    Kolda–Bader mode products, positive definiteness/semidefiniteness, Qi's Z- and H-eigenvalues,
    Qi–Xu–Xu complete positivity and strong complete positivity, Luo–Qi Hadamard closure and infinite
    divisibility, Shao's associative general tensor product, and Hu–Huang–Ling–Qi resultant tensor
    determinants.
  - `PaperLib.RingTheory.MacaulayResultant` (`Basic`, `ZeroLocus`, `Composition`): Macaulay
    multivariate resultants over `ℤ` and arbitrary commutative rings.
  - `PaperLib.NumberTheory.ArithmeticFunction.SmithDeterminant`: factor-closed subsets of `ℕ`,
    GCD/LCM matrices, and Smith–Mansion–Apostol determinants.
- **Paper formalization (`namespace Papers.arxiv_2506_24053`)** (under standard Lean axioms):
  - `Papers/arxiv_2506_24053/Defs.lean`: integer and real GCD tensors (`natGcdTensor`,
    `gcdTensor`), order-2 bridge (`toMatrix_gcdTensor`) to `Matrix.gcdMatrix`, rectangular
    divisibility incidence matrices (`dvdRectMatrix`), full column span
    (`span_cols_dvdRectMatrix_eq_top`), GCD-closed finite sets (`IsGcdClosed`), and Bhat's
    generalized Euler totient (`genTotient`).
  - `Papers/arxiv_2506_24053/CompletelyPositive.lean`: Gauss's totient sum recall
    (`sum_totient_eq`, Lemma 2.1), rank-1 outer-power decompositions (Eq. (2.2) and
    Eq. (2.4)), strong complete positivity of GCD tensors (Theorem 1.3), positivity of all
    real H-eigenvalues (Corollary 2.2), GCD-closed decomposition (Theorem 2.5), algebraic proof of
    Example 2.6 (`example_posDef_not_isPosSemidef_hadamardPow_two`, verifying positive definiteness
    of $\mathcal{A}$ and non-PSD / existence of a negative real $H$-eigenvalue for
    $\mathcal{A}^{\circ 2}$ directly without relying on the numerical MATLAB `TenEig 2.0`
    approximations cited in the paper), Hadamard product/power closure (Corollary 2.7),
    multiplicative arithmetic lifts (Theorem 2.9), fractional Hadamard powers for `0 < r`
    (Theorem 1.5), the $r = 0$ outer-power identity and complete positivity (Remark 1.6,
    `hadamardRpow_gcdTensor_zero`, `isCompletelyPositive_hadamardRpow_gcdTensor_zero`) together with
    sharpness witnesses showing strong CP fails at $r = 0$ for $m, n \ge 2$
    (`not_isStronglyCompletelyPositive_hadamardRpow_gcdTensor_zero`,
    `not_isStronglyCompletelyPositive_hadamardRpow_gcdTensor_two_fin_two_zero`), complete
    positivity for all `0 ≤ r`, and infinite divisibility.
  - `Papers/arxiv_2506_24053/Factorization.lean`: Lemma 3.5 recall
    (`allModeMatrixProd_eq_genProd_recall`), permutational congruence of rearranged GCD tensors
    (Theorem 3.6 part 1), mode-product and Shao general-product factorizations (Lemma 3.7 and
    generalizations), and unconditional proof of Conjecture 1 at order $m = 2$ via Plücker /
    Cauchy–Binet expansion.
  - `Papers/arxiv_2506_24053/MeetSemilattice.lean`: meet-closed sets (`IsMeetClosed`), poset
    generalized Euler totient (`genMeetTotient`), topological-sort triangularity of poset incidence
    matrices (`leRectMatrix`), meet tensors (`meetTensor`), rank-1 outer-power decomposition
    (Theorem 4.4), mode-product and general-product factorizations (Lemma 4.5), and specialization
    bridge to `(ℕ+, ∣)` (`DivisibilityPosNat`).
  - `Papers/arxiv_2506_24053/Determinant.lean`: Theorem 3.2 and Lemmas 3.3–3.4 recalls
    (`det_genProd_recall`, `det_ofMatrix_genProd_ofMatrix_recall`, `det_diagonal_recall`),
    permutational determinant invariance (Theorem 3.6 part 2), resultant determinants of GCD
    tensors on factor-closed sets (Theorem 1.9, formerly Theorem 1.8 in `v1`), entrywise
    arithmetic-function lifts (Theorem 3.8), GCD-closed sets (Theorem 3.9), meet-closed sets in
    general meet semilattices (Theorem 4.6), and canonical `Prop` statement of open Conjecture 1
    (`GcdTensorDetConjecture`, `GcdTensorDetConjectureAt`) with unconditional $m = 2$ and $n \le 1$
    proofs.
  - `Papers/arxiv_2506_24053.lean`: entry module re-exporting all five paper modules.

## Formalization Notes

None.

## Conditional Hypotheses

- **Open conjecture (not a kernel axiom):** Conjecture 1 (`GCD-tensor-v9.tex`, lines 515–521) is
  formalized as the pure `Prop` predicate `Papers.arxiv_2506_24053.GcdTensorDetConjecture` (and
  `Papers.arxiv_2506_24053.GcdTensorDetConjectureAt`), proved unconditionally for $m = 2$
  (`Papers.arxiv_2506_24053.gcdTensorDetConjectureAt_two`) and $n \le 1$
  (`Papers.arxiv_2506_24053.gcdTensorDetConjectureAt_of_n_le_one`).
