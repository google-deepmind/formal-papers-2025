# The Covering Radius of Butson Hadamard Codes for the Homogeneous Metric

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xingxing Xu, Minjia Shi, and Patrick Solé, *"The covering radius of Butson Hadamard codes for the homogeneous metric"* (`arXiv:2508.12859v1`).

All definitions, lemmas, propositions, theorems, examples, and Table 1 computations in `main.tex` (`arXiv:2508.12859v1`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero megatheorems, including exact repairs and compiling counterexamples for three minor discrepancies in the source preprint (documented in `## Formalization Notes` below).

## Source & Attribution

- **Title**: *The covering radius of Butson Hadamard codes for the homogeneous metric*
- **Author(s)**: Xingxing Xu, Minjia Shi, Patrick Solé
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2508.12859v1 (`arXiv:2508.12859v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- `PaperLib.LinearAlgebra.Matrix.ButsonHadamard`: `Matrix.IsButsonHadamard`, `Matrix.butsonLog`, `Matrix.IsDephasedAt`, `Matrix.IsBentVector`, `Matrix.IsSelfDualBentVector`, `Matrix.IsConjSelfDualBentVector`, `Matrix.fourierButsonMatrix`, `Complex.zetaRoot`, `Complex.rootLog`, `Complex.vecRootLog`.
- `PaperLib.InformationTheory.Coding.SpherePacking`: `TauCeti.coveringRadius`.
- `Mathlib`: `ZMod.stdAddChar`, `ArithmeticFunction.moebius`, `IsCyclotomicExtension`, `Algebra.trace`, `Matrix.kronecker`, `hammingDist`.

## Module Structure

- `Papers/arxiv_2508_12859.lean`: Package umbrella exporting all four submodules.
- `Papers/arxiv_2508_12859/Defs.lean`: Butson Hadamard codes `butsonCode`, self-complementary codes `IsSelfComplementaryCode`, orthogonal-array strength `HasStrength` / `IsStrengthTwoCode`, Constantinescu–Heise–Honold homogeneous weights (`IsHomogeneousWeight`, `homogeneousWeight`, existence, uniqueness, and agreement with the Heng–Yue prime-power formula `primePowerHomogeneousWeight`), homogeneous distance `homogeneousDist`, and homogeneous covering radius `homogeneousCoveringRadius`.
- `Papers/arxiv_2508_12859/LowerBound.lean`: Honold's character-sum identity, Kluyver's Ramanujan-sum identity, repaired Theorem 1 (and literal counterexample at `q = 4`), cyclotomic trace `cyclotomicTrace`, Lemma 1, Galois-conjugate modulus preservation, and Theorem 2 (general and prime-power scalings).
- `Papers/arxiv_2508_12859/UpperBound.lean`: Lemma 2, Theorem 3, Proposition 1 (`F_p ⊗ F_p ∈ BH(p^2, p)` of strength `2`), Lemma 3, and repaired Theorem 4 (real form, ceiling form, and literal counterexample on `F_2 ⊗ F_2`).
- `Papers/arxiv_2508_12859/Examples.lean`: Examples 1–4, exact Table 1 covering radii and repaired upper bounds for all five rows, and unconditional non-degenerate joint-hypothesis witnesses.

## Correspondence with `main.tex`

All declarations live in `namespace Papers.arxiv_2508_12859`.

| Paper item (`main.tex`) | Lean declaration |
| --- | --- |
| Butson Hadamard matrix (`L93–99`) | `IsButsonHadamard` (recall of `PaperLib.Matrix.IsButsonHadamard`) |
| Example 1 (`L100–108`) | `example1Matrix`, `example1_isButsonHadamard`, `example1_isDephased`, `example1_butsonLog` |
| Definition 1 (`L113–117`) | `IsBentVector`, `IsSelfDualBentVector`, `IsConjSelfDualBentVector` |
| BH-codes `R_H`, `C_H` (`L120–123`) | `butsonRowCode`, `butsonCode`, `ncard_butsonCode_eq` |
| Prime-power homogeneous weight (`L125–130`) | `primePowerHomogeneousWeight`, `homogeneousWeight`, `isHomogeneousWeight_homogeneousWeight`, `IsHomogeneousWeight.eq_homogeneousWeight`, `homogeneousWeight_primePow_eq` |
| Definition 2 (`L132–134`) | `homogeneousCoveringRadius` |
| Theorem 1 (`L138–146`, repaired + witness) | `homogeneousWeight_eq_honold_sum`, `homogeneousWeight_eq_crt_primePow_sum`, `homogeneousWeight_eq_literalTheoremOneExpr_of_squarefree`, `theorem_one_literal_counterexample` |
| Lemma 1 (`L147–163`) | `cyclotomicSubfield`, `cyclotomicTrace`, `homogeneousDist_vecRootLog_eq_sub_trace` |
| Theorem 2 (`L167–172`) | `abs_cyclotomicTrace_le_of_norm_eq_sqrt`, `coveringRadius_butsonCode_ge_of_isBentVector`, `coveringRadius_butsonCode_primePow_ge_of_isBentVector` |
| Example 2 (`L174–182`) | `example2_butsonLog_and_ncard`, `example2BentVec`, `example2BentVec_isBentVector`, `example2_coveringRadius_eq_two` |
| Definition 3 (`L187–189`) | `HasStrength`, `IsStrengthTwoCode`, `hasStrength_two_iff_isStrengthTwoCode` |
| Lemma 2 (`L192–202`) | `sum_vecHomogeneousWeight_translate_butsonCode`, `sum_vecHomogeneousWeight_translate_butsonCode_primePow` |
| Theorem 3 (`L203–208`) | `coveringRadius_butsonCode_le_strength_one`, `coveringRadius_butsonCode_primePow_le_strength_one` |
| Proposition 1 (`L212–223`) | `fourierKronecker_isButsonHadamard`, `fourierKronecker_block_apply`, `fourierKronecker_last_block`, `isStrengthTwoCode_butsonCode_fourierKronecker`, `hasStrength_two_butsonCode_fourierKronecker` |
| Example 3 (`L224–254`) | `example3LogMatrix`, `example3_butsonLog_and_strength_two` |
| Lemma 3 (`L255–269`) | `sum_sq_vecHomogeneousWeight_translate_of_isStrengthTwoCode`, `sum_sq_vecHomogeneousWeight_translate_butsonCode_prime` |
| Definition 4 (`L270–272`) | `IsSelfComplementaryCode`, `isSelfComplementaryCode_butsonCode` |
| Theorem 4 (`L275–299`, repaired + witness) | `coveringRadius_butsonCode_prime_le_real`, `coveringRadius_butsonCode_prime_le`, `theorem_five_literal_counterexample` |
| Example 4 / Table 1 (`L301–319`) | `table1_row1_exact`, `table1_row2_exact`, `table1_row3_exact`, `table1_row4_exact`, `table1_row5_exact` |
| Non-vacuity witnesses | `nonvacuity_section3`, `nonvacuity_section4` |

## Formalization Notes

Three minor discrepancies in the compiled source (`arXiv:2508.12859v1`) were identified and resolved with formal counterexamples and sharp repairs under standard Lean axioms:

1. **Theorem 1 (`main.tex:138–146`, `arXiv:2508.12859v1`)**: The displayed CRT factorization writes $\prod_{i=1}^s \zeta_{p_i}^{a_i x_i}$ ("where $\zeta_{p_i}$ is a $p_i$-th root of unity", `main.tex:145`) instead of using the prime-power roots $\zeta_{p_i^{e_i}}$. Whenever $q$ is not squarefree, this product is not a generating character of $\mathbb{Z}_q$. For $q = 4 = 2^2$, $x = 2 \in \mathbb{Z}_4$, and any $\lambda > 0$, the literal expression evaluates to $0$ while the true homogeneous weight is $2\lambda \neq 0$, formalized in `Papers.arxiv_2508_12859.theorem_one_literal_counterexample`. Replacing $\zeta_{p_i}$ by $\zeta_{p_i^{e_i}}$ yields the exact identity `Papers.arxiv_2508_12859.homogeneousWeight_eq_crt_primePow_sum` (and the literal expression agrees whenever `Squarefree q`, proved in `Papers.arxiv_2508_12859.homogeneousWeight_eq_literalTheoremOneExpr_of_squarefree`). All downstream results (Lemma 1, Theorem 2, Lemma 2, Theorem 3) depend only on Honold's character-sum identity and hold unconditionally.

2. **Theorem 4 (`main.tex:275–299`, `arXiv:2508.12859v1`)**: The displayed inequality at `main.tex:276` and `main.tex:298` writes $r(C_H) \le n(p - 1 - \lceil \sqrt{p/|C_H|} \rceil)$, placing the factor $n$ outside the ceiling. Since $|C_H| = pn$ gives $\sqrt{p/|C_H|} = 1/\sqrt{n} \in (0, 1]$, this collapses the ceiling to $1$ and produces $n(p - 2)$, which fails on $p = 2, n = 4, H = F_2 \otimes F_2$ (`r(C_H) = 2 > 0`, formalized in `Papers.arxiv_2508_12859.theorem_five_literal_counterexample`) and on $p = 3, n = 9, H = F_3 \otimes F_3$ (`r(C_H) = 15 > 9`, formalized in `Papers.arxiv_2508_12859.table1_row3_exact`). The proof's penultimate inequality $\rho^2 \ge p n^2 / |C_H|$ (`main.tex:297`) for $\rho = n(p - 1) - r \in \mathbb{N}$ directly gives the sharp bound $r(C_H) \le n(p - 1) - \lceil n\sqrt{p/|C_H|} \rceil$, formalized in `Papers.arxiv_2508_12859.coveringRadius_butsonCode_prime_le`. This repaired bound reproduces all five upper bounds `(2, 4, 15, 17, 95)` in Table 1.

3. **Example 4 / Table 1 (`main.tex:301–319`, `arXiv:2508.12859v1`)**: Under the paper's normalization $\lambda = \phi(p) = p - 1$ used in Lemma 3 and Theorem 4 (`main.tex:165, 255–299`), each nonzero coordinate of $\mathbb{Z}_p$ has homogeneous weight $p$, so $r_{\phi(p)}(C_H) = p \cdot r_{\mathrm{Hamming}}(C_H)$. For the five rows $(p, n) \in \{(2, 4), (3, 3), (3, 9), (5, 5), (5, 25)\}$, the exact $\phi(p)$-scaled homogeneous covering radii are `(2, 3, 15, 15, 95)` (formalized in `Papers.arxiv_2508_12859.table1_row1_exact` through `Papers.arxiv_2508_12859.table1_row5_exact`, also completing the blank `(5, 25)` entry with `95`), matching the repaired upper bounds `(2, 4, 15, 17, 95)`. The printed "Covering radius" column lists `(1, 2, 10, 12, blank)`, which corresponds to $(p - 1) \cdot r_{\mathrm{Hamming}}(C_H)$ (the $\lambda = (p - 1)^2 / p$ rescaling) rather than $p \cdot r_{\mathrm{Hamming}}(C_H)$; explicit inequality witnesses (`≠ 1`, `≠ 2`, `≠ 10`, `≠ 12`) are verified in `table1_row1_exact`–`table1_row4_exact`.
