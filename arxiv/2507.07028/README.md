# Formalization of `arXiv:2507.07028`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *"On Construction of Approximate Real Mutually Unbiased Bases for an infinite class of dimensions $d \not\equiv 0 \bmod 4$"* (`arXiv:2507.07028`). Every definition, construction, lemma, theorem, and worked example of the paper is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with an optional conditional corollary explicitly taking the classical Real Hadamard Conjecture as a `Prop` hypothesis.

## Source & Attribution

- **Title**: *On Construction of Approximate Real Mutually Unbiased Bases for an infinite class of dimensions $d \not\equiv 0 \bmod 4$*
- **Author(s)**: Ajeet Kumar, Rakesh Kumar, Subhamoy Maitra, Uddipto Mandal
- **Copyright**: Copyright © 2025 Ajeet Kumar, Rakesh Kumar, Subhamoy Maitra, Uddipto Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.07028 (`arXiv:2507.07028v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2507_07028.HadamardConjecture` (the classical Real Hadamard Conjecture, passed as an explicit `Prop` hypothesis only to the optional `t = 1` asymptotic corollary `Papers.arxiv_2507_07028.exists_infinite_t1_armub_of_hadamardConjecture`). All main results of the paper — including Lemma 1, Lemma 2, Theorem 1, Theorem 2, Construction 1, the affine-plane RBD, Paley Type I Hadamard matrices, the unconditional infinite odd-dimension and $d \equiv 2 \pmod 4$ classes of Theorem 3, the unconditional `t = 1` Sylvester + Bertrand family, and all worked examples — are proved unconditionally under standard Lean axioms.

## Module Structure & Main Results

All declarations live inside `namespace Papers.arxiv_2507_07028` and are exported through `Papers/arxiv_2507_07028.lean`.

| Module | Paper Section(s) | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Sections 1–2 | `AreMutuallyUnbiased`, `IsMUBFamily`, `IsBetaARMUB`, `innerProductSpectrum`, `IsAPMUB`, `IsAPRMUB`, `ResolvableBlockDesign`, `hadamardDeviation`, `IsEpsHadamard`, `HadamardConjecture`, `orthonormalBasisOfUnitary`, `isMUBFamily_mul_inv_zero`, `not_exists_real_mub_pair_of_not_four_dvd` |
| `Reduction.lean` | Section 3.1 (Lemmas 1–2, Theorem 1) | `orthogonal_schur_add_of_isUnit`, `orthogonal_schur_sub_of_isUnit`, `isUnit_one_add_inv_smul_of_sq`, `inv_one_add_inv_smul_of_sq`, `isUnit_one_add_inv_smul_of_cube`, `inv_one_add_inv_smul_of_cube`, `hadamardReductionY₁`, `hadamardReductionY₂`, `epsHadamard_reduction_Y₁`, `epsHadamard_reduction_Y₂` |
| `SmallCases.lean` | Section 3.2.1–3.2.2 (`t = 1, 2`) | `exists_normalized_hadamard`, `exists_hadamard_topLeft_one`, `exists_hadamard_topLeft_two`, `case1_Y₁_formula`, `case1_Y₁_epsHadamard`, `case2_pos_formulas`, `case2_neg_formulas`, `case2_pos_Y₁_epsHadamard`, `case2_pos_Y₂_epsHadamard` |
| `CaseThree.lean` | Section 3.2.3 (`t = 3`) & Theorem 2 | `u3NegMatrices` (12 matrices), `u3PosMatrices` (8 matrices), `u3NegMatrices_cube`, `u3PosMatrices_cube`, `exists_hadamard_topLeft_three`, `case3_neg_formulas`, `case3_pos_formulas`, `case3_triangle_bound_lt`, `case3_neg_Y₁_epsHadamard`, `rhoCoeff`, `exists_epsHadamard_four_mul_sub` |
| `RBDConstruction.lean` | Section 2.2 (Construction 1) & Section 3.3 (Theorem 3) | `rbdMatrix`, `rbdMatrix_mem_unitaryGroup`, `rbdBasis`, `rbdBasis_inner_le`, `rbdBasis_isBetaARMUB_of_epsHadamard`, `affinePlaneRBD`, `paleyMatrix`, `paleyMatrix_isHadamard`, `exists_paley_hadamard`, `armub_of_epsHadamard`, `armub_beta_asymptotic`, `exists_infinite_odd_armub_not_dvd_four`, `exists_infinite_two_mod_four_armub`, `exists_infinite_t1_armub_lt_two`, `exists_infinite_t1_armub_of_hadamardConjecture` |
| `Examples.lean` | Sections 2.1, 2.2, 3.3 | `example_d2_complex_mub`, `example_d2_real_mub`, `example_d3_complex_mub_and_no_real`, `example_d4_complex_mub`, `example_d4_real_mub_and_transform`, `rbd4`, `example_d4_rbd_mub`, `example_d_79_81`, `example_d_43_81`, `example_d_43_81_exceeds_1697`, `theorem1_nonvacuity_witness` |

### Upstream Library Reuse

- **Mathlib**: `Matrix.IsHadamard` (`Matrix.IsHadamard.four_dvd_card`, `Matrix.isHadamard_submatrix_equiv_iff`, `Matrix.isHadamard_iff_mul_conjTranspose`), `Matrix.unitaryGroup` / `Matrix.orthogonalGroup`, `OrthonormalBasis` / `EuclideanSpace`, `IncidenceSystem` / `IncidenceSystem.IsUniform`, `GaloisField` (`GaloisField.card`), `quadraticChar` (`quadraticChar_sum_zero`, `quadraticChar_neg_one`, `quadraticChar_dichotomy`), `ZMod.χ₄_nat_three_mod_four`, `IsPrimePow`, and Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`).
- **CslibFrontier**: `Matrix.mem_unitaryGroup_iff_orthonormal_cols` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup`) and Sylvester Hadamard matrices `Matrix.sylvesterHadamard` / `Matrix.isHadamard_sylvesterHadamard` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Hadamard`).

## Formalization Notes

All main theorems of `arXiv:2507.07028` hold and are formalized in full. During formalization we noted and documented the following minor precision details in the compiled preprint (`main.tex`), each paired with a compiling Lean witness proved under standard Lean axioms:

1. **Lemma 1 (`ch6:Lem:Reduc`, `main.tex:410`):** The statement reads that if *either* $I + U$ or $I - U$ is nonsingular, then *both* $Y_1$ and $Y_2$ are orthogonal. In general, only the branch whose Schur denominator is invertible is defined and orthogonal; for $O = I_2$ with $U = [1]$, $I + U = [2]$ is invertible while $I - U = [0]$ is singular. We separate the two sharp branches (`Papers.arxiv_2507_07028.orthogonal_schur_add_of_isUnit` and `Papers.arxiv_2507_07028.orthogonal_schur_sub_of_isUnit`) and record the witness in `Papers.arxiv_2507_07028.not_both_schur_invertible_counterexample`.
2. **Lemma 2 (`ch6:lemma:inverse`, `main.tex:460–462`):** The displayed factored inverse formulas additionally divide by $\alpha + \gamma$ (quadratic case) and $\alpha(\alpha + \vartheta) - \gamma$ (cubic case), which can vanish even when $\alpha \neq 0$ and the characteristic denominator is nonzero (so $I + \alpha^{-1} A$ is still invertible). The unfactored formulas from the paper's proof (`main.tex:467–472`) hold unconditionally whenever the characteristic denominator is nonzero (`Papers.arxiv_2507_07028.inv_one_add_inv_smul_of_sq`, `Papers.arxiv_2507_07028.inv_one_add_inv_smul_of_cube`), while the factored forms hold under the explicit nonvanishing side conditions (`*_factored`), with vanishing-factor witnesses in `Papers.arxiv_2507_07028.lemma_inverse_sq_factored_vanishing_witness` and `Papers.arxiv_2507_07028.lemma_inverse_cube_factored_vanishing_witness`.
3. **Section 3.2.2 (`t = 2`, `main.tex:568` & `main.tex:597`):** The prose remarks that $Y_2$ is closer to a Hadamard matrix than $Y_1$ when $U^2 = 2U - 2I$. Both $Y_1$ and $Y_2$ satisfy $\varepsilon < 2 / \sqrt{n}$ (`Papers.arxiv_2507_07028.case2_pos_Y₁_epsHadamard` and `Papers.arxiv_2507_07028.case2_pos_Y₂_epsHadamard`), and on the $4 \times 4$ Sylvester Hadamard matrix with column $1$ negated ($n = 1$, $U = \begin{smallmatrix} 1 & -1 \\ 1 & 1 \end{smallmatrix}$), $Y_1$ has strictly smaller Hadamard deviation than $Y_2$ (indeed $Y_2$ has a zero entry, giving deviation $\ge 1 > \mathrm{dev}(Y_1)$), witnessed by `Papers.arxiv_2507_07028.case2_Y₁_better_than_Y₂_counterexample`.
4. **Section 3.2.3 (`t = 3`, `main.tex:786–790`) & Theorem 2 (`ch6:epsathm`, `main.tex:795–798`):** The Schur-complement construction for $t = 3$ requires $n \ge 2$ (at $n = 1$, $4n - 3 = 1$ is handled trivially by the $1 \times 1$ identity matrix with $\varepsilon = 0$), and every constructed matrix satisfies the strict bound $\mathrm{dev}(Y) < \rho_t / \sqrt{n}$ for all $n \ge 1$ (`Papers.arxiv_2507_07028.exists_epsHadamard_four_mul_sub`, taking an explicit $4n \times 4n$ real Hadamard matrix $H$ as input). For $t = 3$, the strict condition $\varepsilon < 1$ of Definition `ch6:defH` holds for all $n \ge 6$ (and $n = 1$); at $n = 4$ ($4n = 16$, $k = 13$) on the Sylvester Hadamard matrix $H_{16}$, both $Y_1$ and $Y_2$ have Hadamard deviation strictly greater than $1$, witnessed by `Papers.arxiv_2507_07028.case3_n4_deviation_gt_one_witness`.
5. **Section 3.3 Example (`k = 43, s = 3^4`, `main.tex:817–822`):** For $k = 79, s = 81$ ($n = 20$), the paper's bound $\beta < 1.252$ holds unconditionally via Paley $H_{80}$ (`Papers.arxiv_2507_07028.example_d_79_81`). For $k = 43, s = 81$ ($43 = 4 \cdot 11 - 1$, $n = 11$), the stated value $\beta \le 1.697$ (`main.tex:821`) matches $\sqrt{81/43}\,(1 + 1/(2\sqrt{20}))^2 \approx 1.6965$ from keeping $n = 20$; with the actual $n = 11$, Paley $H_{44}$ yields $\beta < 1.818$ via Theorem 2 and sharp $\beta < 1.716$ via the exact $t = 1$ entry bound (`Papers.arxiv_2507_07028.example_d_43_81`), and `Papers.arxiv_2507_07028.example_d_43_81_exceeds_1697` proves that for every normalized $44 \times 44$ real Hadamard matrix and every $\mu = 1$ RBD with $(r, s, k) = (81, 81, 43)$, the $t = 1$ Construction-1 ARMUB family satisfies $\neg\,\mathrm{IsBetaARMUB}\;1.697\;M$.
6. **Section 2.1 matrix orientation (`main.tex:165–264`):** The displayed $d = 2$ (`main.tex:165–188`) and $d = 4$ complex (`main.tex:212–242`) MUB matrices list basis vectors as rows (so their transposes give column-unitary MUBs), while the $d = 3$ complex (`main.tex:189–208`) and $d = 4$ real (`main.tex:246–305`, `360–377`) matrices list basis vectors as columns; all four examples are verified in `Examples.lean`.

## Building & Checking

```bash
lake build
lake exe module-system Papers.arxiv_2507_07028
lake exe axioms --module Papers.arxiv_2507_07028
lake exe runLinter --no-build
```
