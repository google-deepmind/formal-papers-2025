# Weingarten Calculus with Virtual Isometries (`arXiv:2510.21186v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Benoît Collins and Sho Matsumoto,
*Weingarten Calculus with Virtual Isometries* (`arXiv:2510.21186v4`, *SIGMA* 22 (2026), 077, 23
pages, DOI `10.3842/SIGMA.2026.077`).

## Formalization Notes

All definitions, theorems, propositions, lemmas, and worked examples of `sigma26-077.tex`
(`arXiv:2510.21186v4`, *SIGMA* 22 (2026), 077) are formalized faithfully on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers using only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

- **Complex-valued rising factorials in Proposition 2.7 (`ReflectionMoments.lean`)**:
  `reflectionDiagPow_moment` uses complex-valued rising factorials `risingFactorial` so the
  exponents $n + m - \alpha_s - 1$ and $m - \alpha_n$ are handled uniformly without natural-number
  truncation.
- **Default value for `kummerConfluentHypergeometric` (`ReflectionMoments.lean`)**:
  `kummerConfluentHypergeometric` is defined via `tsum` (defaulting to `0` outside summability) and
  is accompanied by `summable_kummerConfluentHypergeometric` establishing summability in the
  paper's regime.
- **Sharpness checks in `AscensionProperties.lean`**:
  `ascensionFun_char_expansion_paper_minus_sign_counterexample` verifies at $k = 2, n = 3,
  \sigma = 1$ that replacing $+ (\lambda_i - i)$ by $- (\lambda_i - i)$ in the Durfee
  denominator of the character expansion of $\mathrm{as}_{k,n}$ yields $2/3 \ne 5/12 =
  \mathrm{as}_{2,3}(1)$, and `not_isUnit_gramFun_two_neg_one` verifies the singularity of
  $G_{2,-1}$ noted in the proof of Proposition 3.7.

## Source & Attribution

- **Title**: *Weingarten Calculus with Virtual Isometries*
- **Author(s)**: Benoît Collins, Sho Matsumoto
- **Copyright**: Copyright © 2026 Benoît Collins, Sho Matsumoto (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2510.21186> (`arXiv:2510.21186v4`); DOI:
  <https://doi.org/10.3842/SIGMA.2026.077>; *SIGMA* 22 (2026), 077, 23 pages.
- **Source Provenance**: The formalized source is the staged manuscript `sigma26-077.tex`
  (`arXiv:2510.21186v4`, published in *SIGMA* 22 (2026), 077; publication date 2026-08-18);
  `SOURCE_LICENSE.txt` records `arXiv ID: 2510.21186` together with the published journal version.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source manuscript.
  Statements and proofs are translated and formalized in Lean 4 on canonical `Mathlib`, `TauCeti`,
  and `PaperLib` carriers. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Formalization Scope and Canonical Carriers

- Package modules: [`Papers/arxiv_2510_21186/`](Papers/arxiv_2510_21186/)
  (`Papers.arxiv_2510_21186`, all declarations strictly inside `namespace Papers.arxiv_2510_21186`).
- **Standard Lean axioms only**: every declaration in `Papers.arxiv_2510_21186` and its
  imported `PaperLib` prerequisites depends strictly on standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- Canonical shared carriers reused from `Mathlib`, `TauCeti`, and `PaperLib`:
  - `Matrix.unitaryGroup (Fin n) ℂ` with normalized Haar probability measure `TauCeti.haarProb`;
  - `Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1` with `TauCeti.Probability.uniformSphereMeasure`;
  - `Equiv.Perm (Fin k)` with symmetric-group convolution `Weingarten.permConv`, Gram function
    `Weingarten.gramFun`, algebraic Weingarten function `Weingarten.weingartenFun`, and Specht
    modules/characters (`TauCeti.spechtModule`, `TauCeti.spechtChar`).
- Reusable prerequisite theory added under `PaperLib/Probability/RandomMatrix/UnitaryWeingarten/`:
  - [`ComplexSphere.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomMatrix/UnitaryWeingarten/ComplexSphere.lean):
    complex sphere `Dir(1, ..., 1)` squared-modulus pushforward, phase and unitary invariance,
    monomial moments, null-singleton property, and almost-sure coordinate bounds.
  - [`ComplexReflection.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomMatrix/UnitaryWeingarten/ComplexReflection.lean):
    unitary complex reflections, uniqueness, $R_n(x)$ and $P_n(x)$ entrywise formulas, Neretin's
    projection $\pi_n$, and the measurable equivalence $S^{2n+1} \times \mathrm{U}(n) \simeq^m \mathrm{U}(n + 1)$.
  - [`GroupAlgebra.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomMatrix/UnitaryWeingarten/GroupAlgebra.lean):
    symmetric-group convolution, content polynomials, Frobenius hook cancellation, character
    expansions, and Moore–Penrose Weingarten uniqueness.
  - [`HaarFactorization.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomMatrix/UnitaryWeingarten/HaarFactorization.lean):
    Bourgade–Najnudel–Nikeghbali Haar factorization and iterated virtual isometry product on $\mathrm{U}(n)$.
  - [`WeingartenFormula.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomMatrix/UnitaryWeingarten/WeingartenFormula.lean):
    degree-mismatch vanishing and general unitary Weingarten integration formula for all dimensions
    and degrees.

## Module Structure

| Module | Source section (`sigma26-077.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2510_21186/Defs.lean) | Intro, §§1.1, 1.3, 2.2, 3.1–3.3 | `risingFactorial`, `fallingFactorial`, `paperInner`, `unitaryWeingarten_formula`, `VirtualIsometry`, `virtualIsometryFromSpheres`, `seqMult`, `IsSeqPerm`, `rowSum`, `colSum`, `matSum`, `ascensionFun`, `complexAscensionFun`, `descensionFun`, `equalDegreeKernel` |
| [`ComplexReflections.lean`](Papers/arxiv_2510_21186/ComplexReflections.lean) | §2.1 (Eqs. (2.1)–(2.2), Lemmas 2.1–2.2) | `existsUnique_isComplexReflection_paperInner`, `reflectionMatrix`, `rankOneDiffMatrix`, `unitaryBlockPred`, `haar_factorization_reflection`, `sphere_monomial_moment_eq_zero_of_ne`, `sphere_monomial_norm_sq_moment`, `sum_weingartenFun_eq_inv_risingFactorial` |
| [`HypergeometricSum.lean`](Papers/arxiv_2510_21186/HypergeometricSum.lean) | §2.3 analytic series (proof of Theorem 2.6) | `risingFactorial_neg_natCast_of_lt`, `risingFactorial_neg_natCast_div_factorial`, `sum_choose_risingFactorial_div`, `hasSum_risingFactorial_neg_int_zpow`, `gauss_hypergeometric_one_int`, `tendsto_tsum_sphere_moment_rankOneDiffMatrix` |
| [`RankOneMoments.lean`](Papers/arxiv_2510_21186/RankOneMoments.lean) | §1.4, §§2.2–2.3 (Theorems 2.4, 2.6, Example 2.5) | `rankOneDiffMatrix_moment_matrix`, `tupleExpMatrix`, `exists_tupleExpMatrix_eq`, `forall_sequence_moment_iff_forall_matrix_moment`, `rankOneDiffMatrix_moment`, `rankOneDiffMatrix_diag_prefix_norm_sq_moment`, `rankOneDiffMatrix_example_one`, `_two`, `_three` |
| [`ReflectionMoments.lean`](Papers/arxiv_2510_21186/ReflectionMoments.lean) | §2.4 (Propositions 2.7, 2.10, 2.12, Eq. (2.5)) | `reflectionDiagPow_moment`, `reflectionMatrix_diag_pow_moment`, `reflectionMatrix_example_2_9_first`, `_second`, `reflectionDiagNormSq_moment`, `reflectionMatrix_example_2_11`, `reflectionRowDistinct_moment`, `reflectionMatrix_perm_moment`, `kummerConfluentHypergeometric`, `ascention_proto_eq_kummerConfluentHypergeometric` |
| [`HaarFromReflections.lean`](Papers/arxiv_2510_21186/HaarFromReflections.lean) | §2.5 (Lemma 2.15, degree-2 worked moments) | `embeddedReflectionFactor`, `descendingReflectionProduct`, `descendingReflectionTailProduct`, `haar_eq_map_descendingReflectionProduct`, `haar_last_cols_eq_map_descendingReflectionTailProduct`, `reflection_penult_last_cross_moment`, `reflection_penult_last_norm_sq_moment`, `haar_penult_last_swap_moment_via_reflections`, `haar_penult_last_diag_moment_via_reflections` |
| [`U2HighDegreeExample.lean`](Papers/arxiv_2510_21186/U2HighDegreeExample.lean) | §2.5 (Example 2.16) | `rankOneDiffMatrix_u2_topLeft_pow_moment`, `haar_u2_topLeft_norm_pow_moment_via_reflections` |
| [`AscensionRecursion.lean`](Papers/arxiv_2510_21186/AscensionRecursion.lean) | §3.1 (Example 3.2, Theorem 3.3, Lemma 3.5) | `permConv_eq_sum_mul_of_isClassFun`, `permConv_comm_of_isClassFun_paper`, `ascensionFun_one`, `ascensionFun_of_fixedCount_eq_zero`, `ascensionFun_eq_sphere_moment`, `weingartenFun_eq_permConv_ascensionFun` |
| [`AscensionProperties.lean`](Papers/arxiv_2510_21186/AscensionProperties.lean) | §3.2 (Eqs. (3.1)–(3.3), Proposition 3.7) | `ascensionFun_eq_permConv_gramFun_weingartenFun`, `gramFun_char_expansion`, `weingartenFun_char_expansion`, `partitionContentProd_ratio_durfee`, `ascensionFun_char_expansion`, `ascensionFun_char_expansion_paper_minus_sign_counterexample`, `isUnit_gramFun_complex_iff`, `not_isUnit_gramFun_two_neg_one`, `permConv_ascensionFun_descensionFun`, `weingartenFun_eq_permConv_descensionFun` |
| [`LowDimension.lean`](Papers/arxiv_2510_21186/LowDimension.lean) | §3.3 (Eqs. (3.4)–(3.6), Remark 3.9, Theorem 3.10, Proposition 3.11, Example 3.12) | `unitaryWeingarten_formula_generalized`, `generalized_weingarten_unique_of_le`, `generalized_weingarten_nonunique_of_gt`, `weingartenFun_is_moorePenrose_inverse`, `moorePenrose_weingarten_unique`, `moorePenrose_weingarten_char_sum`, `ascension_recursion_fails_at_two`, `equalDegreeKernel_eq_sphere_moment`, `weingarten_dim_eq_degree`, `weingarten_two_two_one_via_equalDegree`, `weingarten_three_three_one_via_equalDegree`, `weingarten_sequential_expansion`, `weingartenFun_three_four_eq_sum`, `weingarten_three_four_example_3_12`, `nonvacuity_weingarten_virtual_isometry_summary` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2510_21186
lake exe axioms --module Papers.arxiv_2510_21186
```
