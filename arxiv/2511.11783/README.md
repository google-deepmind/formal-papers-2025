# On the effective Pourchet's Theorem (`arXiv:2511.11783`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *On the effective Pourchet's Theorem* by Teresa Cortadellas Benítez, Carlos D'Andrea, Ana Belén de Felipe, Joel Hurtado Moreno, and M. Eulàlia Montoro (`arXiv:2511.11783`, 2025).

## Source & Attribution

- **Title**: *On the effective Pourchet's Theorem*
- **Author(s)**: Teresa Cortadellas Benítez, Carlos D'Andrea, Ana Belén de Felipe, Joel Hurtado Moreno, M. Eulàlia Montoro
- **Copyright**: Copyright © 2025 Teresa Cortadellas Benítez, Carlos D'Andrea, Ana Belén de Felipe, Joel Hurtado Moreno, M. Eulàlia Montoro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11783 (`arXiv:2511.11783v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, propositions, theorems, corollaries, and examples from the compiled paper (`2025_11_14_pourchet_submitted_arxiv.tex`, `arXiv:2511.11783`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom axioms. Every declaration is isolated inside `namespace Papers.arxiv_2511_11783`.

## Section-to-Module Mapping

| Source Location | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 1, (1.1) | Sums of 4 and 5 squares in $\mathbb{Q}[x]$ and affine invariance | `PourchetCriterion.lean`: `sumSqBounded_four_mul`, `sub_sq_mem_sumSqBounded_four_imp_five`, `rat_nonneg_mem_sumSqBounded_four`, `sumSqBounded_four_comp_affine` |
| Section 1 & Section 3, Theorem 1.1 | Non-termination of Algorithm 2.16 on $f_{k,N}(x)$ for odd $N > 64$ | `AlgorithmsAndCounterexamples.lean`: `fknPoly`, `alg9Init`, `alg9Step`, `six_le_alg9Init_of_lt_fknPoly`, `theorem_ct1` |
| Section 1 & Section 3, Proposition 1.2 | Failure of Algorithm 2.15 when $\mathrm{ord}_2(\mathrm{lc}(f))$ is even ($f(x) = g(x)^2 + 8a - 1$) | `AlgorithmsAndCounterexamples.lean`: `dosPoly`, `dosPoly_pos_real`, `dosPoly_even_padicValRat_leadingCoeff`, `dosPoly_notMem_sumSqBounded_four`, `proposition_dos` |
| Section 1 & Section 3, Theorem 1.3 | Termination and correctness of Algorithm 2.17 when $4 \mid \deg f$ | `AlgorithmsAndCounterexamples.lean`: `algnStep`, `algnOutput`, `exists_algnStep_odd`, `exists_algnStep_even`, `theorem_uno` |
| Section 1 & Section 3, Theorem 1.4 & shifted corollary | Newton-polygon decomposition for $f(0) = 2^{2a}(4k+3)$ and application to $N^2 f_{k,N}(x - 1)$ | `EffectiveDecompositions.lean`: `theorem_nos`, `theorem_nos_cor_shifted`, `fknPoly_mem_sumSqBounded_five` |
| Section 1 & Section 3, Theorem 1.5 | Hensel-based sum-of-four-squares reduction in degree $d = 4k$ | `EffectiveDecompositions.lean`: `theorem_gr4` |
| Section 1 & Section 3, Theorem 1.6 | Hensel dichotomy in degree $d = 2(2k+1)$ according to whether $f(0) = 2^{2a}(8b+1)$ | `CyclotomicPickyCriterion.lean`: `theorem_picky_pos`, `theorem_picky_neg`, `theorem_picky` |
| Section 1, (1.2) | Koprowski's example $4x^6 + 4x^3 + 9 = (1 + 2x^3)^2 + 8$ | `CyclotomicPickyCriterion.lean`: `koprowskiPoly`, `koprowskiPoly_eq`, `not_isSquare_koprowskiPoly`, `isSquare_koprowskiPoly_eval_padicTwo` |
| Section 2, Theorem 2.1 | Newton–Hankel matrix $S_f$ and Jacobi–Hermite root counting | `HankelDiscriminant.lean`: `newtonPowerSum`, `newtonHankelMatrix`, `rank_newtonHankelMatrix_eq_card_rootSet`, `signature_newtonHankelMatrix_eq_card_real_roots`, `squarefree_no_real_roots_iff_newtonHankel` |
| Section 2, Proposition 2.2 & Remark 2.3 | Positivity under small real and dyadic perturbations | `HankelDiscriminant.lean`: `pos_add_smul_of_squarefree_pos`, `exists_dyadic_bound_pos_sub` |
| Section 2, Proposition 2.4 | Non-vanishing of the linear pencil discriminant $\mathrm{disc}_x(\lambda f(x) + g(x))$ | `HankelDiscriminant.lean`: `paramDiscrPoly`, `paramDiscrPoly_coeff_top`, `paramDiscrPoly_ne_zero`, `exists_bound_paramDiscrPoly_pow_two_ne_zero` |
| Section 2, Theorem 2.5 | $p$-adic Newton's method for lifting approximate roots | `PadicPolynomials.lean`: `padic_newton_simple_root`, `padic_newton_root` |
| Section 2, Proposition 2.6 & Corollary 2.7 | Gauss's Lemma for $\mathbb{Z}_p[x]$ and integrality of roots of monic polynomials | `PadicPolynomials.lean`: `gauss_lemma_padicInt`, `monic_factors_mem_padicInt`, `isInt_of_monic_root` |
| Section 2, Theorem 2.8 | Hensel's factorization lemma over $\mathbb{Z}_p[x]$ | `PadicPolynomials.lean`: `padic_hensel_factorization` |
| Section 2, Proposition 2.11 | Pure Newton diagrams and the Generalized Eisenstein Criterion | `PadicPolynomials.lean`: `IsPureNewton`, `isPureNewton_of_endpoints`, `generalized_eisenstein_irreducible`, `even_natDegree_dvd_of_pure_even_den` |
| Section 2, Proposition 2.12 | Characterization of squares in $\mathbb{Q}_2$ | `PadicPolynomials.lean`: `padicTwo_isSquare_unit_iff`, `padicTwo_isSquare_int_iff` |
| Section 2, Theorem 2.13 | Pourchet's sum-of-four-squares theorem (Theorem 2.13, citing Pourchet 1971, Proposition 10) | `PourchetCriterion.lean`: `pourchet_sumFourSquares_tfae`, `mem_sumSqBounded_four_of_pos_of_even_natDegree_padicTwo`, `notMem_sumSqBounded_four_of_odd_natDegree_odd_mult_padicTwo` |
| Section 2, Algorithms 2.14, 2.15, 2.16, 2.17 | Effective $2$-adic reduction algorithms and 4-squares oracle | `AlgorithmsAndCounterexamples.lean`: `algcInit`, `algcStep`, `algcCandidate`, `alg9Init`, `alg9Step`, `algnStep`, `algnOutput` (`Ring.sumSqBounded ℚ[X] 4`) |
| Section 3, Remark 3.1 | Sharpness of the constant-term condition on $f(x) = x^2 + 1$ | `CyclotomicPickyCriterion.lean`: `sharpness_remark_X_sq_add_one` |
