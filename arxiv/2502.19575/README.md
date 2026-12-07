# Formalization of *Polynomial Continued Fractions for Algebraic Numbers* (`arXiv:2502.19575v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 formalization of Henri Cohen's *Polynomial Continued Fractions for Algebraic Numbers* (`arXiv:2502.19575v1`, 2025-02-26). Every compiled definition, lemma, proposition, theorem, corollary, and worked example in `main.tex` is formalized inside `namespace Papers.arxiv_2502_19575` and proved **solely under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.

Minor typographical discrepancies and one intermediate inequality in the proof of Theorem 3.1(1) in the source preprint (`arXiv:2502.19575v1`) are repaired directly in the proofs and documented with formal counterexamples under [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Polynomial Continued Fractions for Algebraic Numbers*
- **Author(s)**: Henri Cohen
- **Copyright**: Copyright © 2025 Henri Cohen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.19575 (`arXiv:2502.19575v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results & Module Map

All public declarations are exported by [`Papers/arxiv_2502_19575.lean`](Papers/arxiv_2502_19575/) inside `namespace Papers.arxiv_2502_19575`.

| Source Item (`main.tex`) | Module | Key Lean 4 Declarations |
|---|---|---|
| Definition 1.1 (`67–75`) | [`Defs.lean`](Papers/arxiv_2502_19575/Defs.lean) | `ofCohenSeq`, `IsGeneralizedCF`, `IsPolynomialType` |
| Theorem 1.2 (`94–97`) | [`MainTheorem.lean`](Papers/arxiv_2502_19575/MainTheorem.lean) | `cubic_algNum_isOfContinuedFractionType` |
| Definition 2.1 (`110–114`), $\mathbb{Q} \subset \mathcal{C}$ | [`Defs.lean`](Papers/arxiv_2502_19575/Defs.lean) | `IsOfContinuedFractionType`, `continuedFractionTypeSet`, `ratCast_isOfContinuedFractionType` |
| Lemma 2.2 (`116–126`) | [`Defs.lean`](Papers/arxiv_2502_19575/Defs.lean) | `mobius_mem_continuedFractionType`, `mobius_den_ne_zero_of_not_rat` |
| Lemma 2.3 (`128–134`) | [`Defs.lean`](Papers/arxiv_2502_19575/Defs.lean) | `exists_mobius_eq_of_cubicField`, `cubicField_exists_mobius_eq` |
| Definition 2.4 (`142–154`) | [`CubicRatio.lean`](Papers/arxiv_2502_19575/CubicRatio.lean) | `cubicRatio`, `polyToCubic`, `polyRatio`, `algNumRatio`, `fieldElemRatio`, `algNumRatio_affine`, `cubicRatio_trinomial` |
| Lemma 2.5 (`158–163`) | [`CubicRatio.lean`](Papers/arxiv_2502_19575/CubicRatio.lean) | `cubicRatio_add_one_eq`, `cubicRatio_lt_neg_one_of_discr_pos`, `neg_one_lt_cubicRatio_of_discr_neg` |
| Lemma 2.6 (`165–176`) | [`CubicRatio.lean`](Papers/arxiv_2502_19575/CubicRatio.lean) | `exists_cubicRatio_gt`, `numberField_exists_cubicRatio_gt` |
| Corollary 2.7 (`178–187`) | [`CubicRatio.lean`](Papers/arxiv_2502_19575/CubicRatio.lean) | `exists_trinomial_generator`, `exists_middle_trinomial_generator`, `discr_pos_iff_isTotallyReal`, `exists_trinomial_generator_isTotallyReal`, `numberField_exists_trinomial_generator` |
| Lemma 2.8 (`189–194`) | [`CubicRoots.lean`](Papers/arxiv_2502_19575/CubicRoots.lean) | `trinomialCubicPoly`, `exists_three_roots_trinomial` |
| Lemma 2.9 (`196–209`) | [`CubicRoots.lean`](Papers/arxiv_2502_19575/CubicRoots.lean) | `phiTransform`, `phiMatrix`, `phiGL`, `phiParam`, `phiTransform_roots_of_lt_half`, `phiTransform_roots_of_gt_half` |
| Lemma 2.10 (`215–249`) | [`HypergeometricCF.lean`](Papers/arxiv_2502_19575/HypergeometricCF.lean) | `cubicHypergeomTerm`, `cubicHypergeomSeries`, `summable_cubicHypergeomSeries`, `cubicHypergeomSeries_is_root`, `cubicHypergeomSeries_unique_real_root_of_lt`, `cubicHypergeomSeries_mem_Ioo_of_gt`, `cubicHypergeomSeries_eq_middle_root`, `depressedCubic_hypergeom_root` |
| Corollary 2.11 (`251–263`) | [`HypergeometricCF.lean`](Papers/arxiv_2502_19575/HypergeometricCF.lean) | `cubicEulerCF`, `cubicEulerCF_isPolynomialType`, `cubicEulerCF_convs_eq_partialSum`, `tendsto_cubicEulerCF_convs`, `cubicHypergeomSeries_isOfContinuedFractionType`, `depressedCubic_hypergeom_root_isOfContinuedFractionType` |
| Theorem 3.1(1) (`269–270, 278–303`) | [`MainTheorem.lean`](Papers/arxiv_2502_19575/MainTheorem.lean) | `trinomial_root_isOfContinuedFractionType`, `cubic_algNum_isOfContinuedFractionType` |
| Theorem 3.1(2) (`271–275, 307–314`) | [`MainTheorem.lean`](Papers/arxiv_2502_19575/MainTheorem.lean) | `cubicHypergeomSeries_eulerCF_asymptotic`, `cubic_algNum_exists_asymptotic_cf` |
| Section 4 explicit formulas (`318–332`, repaired) | [`Examples.lean`](Papers/arxiv_2502_19575/Examples.lean) | `mobiusLinearCF`, `mobiusLinearCF_isPolynomialType`, `tendsto_mobiusLinearCF_convs`, `mobiusFracCF`, `mobiusFracCF_isPolynomialType`, `tendsto_mobiusFracCF_convs`, `gl2OfRat`, `mobiusEval` |
| Section 4 worked examples (`336–414`) | [`Examples.lean`](Papers/arxiv_2502_19575/Examples.lean) | `discNeg23_example`, `discNeg31_example`, `discPos49_example`, `discPos148_example`, `cbrtTwo_mobius_example` |
| Proposition 5.1 (`418–430`) | [`MainTheorem.lean`](Papers/arxiv_2502_19575/MainTheorem.lean) | `rat_rpow_rat_isHypergeometricSum`, `rat_rpow_rat_isOfContinuedFractionType` |
| Section 5 $\sqrt[3]{2}$ formulas & CF (`435–439`) | [`Examples.lean`](Papers/arxiv_2502_19575/Examples.lean) | `cbrtTwo_hasSum_neg_half`, `cbrtTwo_hasSum_five_div_27`, `cbrtTwo_hasSum_three_div_125`, `cbrtTwo_hasSum_neg_three_div_128`, `cbrtTwoCF`, `cbrtTwoCF_isPolynomialType`, `tendsto_cbrtTwoCF_convs`, `cbrtTwo_isOfContinuedFractionType` |
| Proposition 6.1 (`454–457`) | [`HypergeometricCF.lean`](Papers/arxiv_2502_19575/HypergeometricCF.lean) | `trinomial_hypergeom_root` |
| Non-vacuity & source-discrepancy counterexamples | [`Examples.lean`](Papers/arxiv_2502_19575/Examples.lean) | `cubic_algNum_nonvacuity`, `erratum_phiParam_gt_self_counterexample`, `erratum_sec4_printed_cf_counterexample`, `erratum_disc_neg31_counterexample`, `erratum_sec5_derivative_coeff_counterexample` |

Section 6 (`main.tex:443–462`) proves Proposition 6.1 and remarks that it remains open whether all algebraic numbers of degree $\ge 4$ belong to $\mathcal{C}$; there are no further theorem statements in Section 6.

## Formalization Notes

Four minor discrepancies in `main.tex` (`arXiv:2502.19575v1`) do not affect any main theorem statement; each has a formally verified counterexample and sharp repair in `Papers/arxiv_2502_19575/` proved solely under standard Lean axioms:

1. **Intermediate inequality $C > c > 27/2$ in the proof of Theorem 3.1(1) (`main.tex:300`, `arXiv:2502.19575v1`)**:
   For $c > 27/4$ ($c \ne 27/2$) and $C = 27c^2/(2c - 27)^2$, one has $C - c = -c(c - 27)(4c - 27)/(2c - 27)^2$, so $C > c$ holds only for $27/4 < c < 27$, whereas $C = 27$ at $c = 27$ and $C < c$ for $c > 27$ (and $C < 27/2$ for $c > 27(1 + 1/\sqrt{2})$, as already occurs in the paper's discriminant-$148$ example at `main.tex:395–397`).
   - *Counterexample*: `Papers.arxiv_2502_19575.erratum_phiParam_gt_self_counterexample` (`Examples.lean`: $27/2 < 54$ with $\phi_{\mathrm{param}}(54) = 12 < 27/2 < 54$, and $\phi_{\mathrm{param}}(27) = 27$).
   - *Repair*: `Papers.arxiv_2502_19575.trinomial_root_isOfContinuedFractionType` (`MainTheorem.lean`) handles both $27/4 < C < 27/2$ and $C > 27/2$ uniformly via $t(c) = (4/27)c - 1$.

2. **Printed continued-fraction coefficients in Section 4 (`main.tex:322,326,327,329`, `arXiv:2502.19575v1`)**:
   In `main.tex:322,326`, $S(c)$ and $(A S(c) + B)/D$ print $b(0) = 6c$ / $b'(0) = 6(A/D)c$ and $a(n) = (4c+27)n^2 - (27c-2)n + 6c$, whereas Corollary 2.11 (`main.tex:259,262–263`) gives $b(0) = 6$, $b'(0) = 6(A/D)$, and $a(n) = (4c+27)n^2 + (2c-27)n + 6$ ($n \ge 2$). In `main.tex:327,329`, the fractional Möbius split prints $-(AD - BC)/C$ instead of $-(AD - BC)/C^2$ and $b'(1) = 6c$ instead of $6$.
   - *Counterexample*: `Papers.arxiv_2502_19575.erratum_sec4_printed_cf_counterexample` (`Examples.lean`, verified at $c = 27$ and $(A, B, C, D) = (1, 0, 2, 1)$).
   - *Repair*: `Papers.arxiv_2502_19575.mobiusLinearCF`, `tendsto_mobiusLinearCF_convs`, `mobiusFracCF`, and `tendsto_mobiusFracCF_convs` (`Examples.lean`).

3. **Discriminant and sign in the discriminant $-31$ example (`main.tex:351,358`, `arXiv:2502.19575v1`)**:
   Under **Discriminant $-31$** (`main.tex:347`), `main.tex:351` prints *"discriminant $-23$"* for $x^3 + x + 1 = 0$ (whose discriminant is $-31$), and `main.tex:358` prints $\alpha = (3u - 5)/(3u + 4)$ whereas $(3u - 5)/(3u + 4) = \beta = -\alpha$.
   - *Counterexample*: `Papers.arxiv_2502_19575.erratum_disc_neg31_counterexample` (`Examples.lean`).
   - *Repair*: `Papers.arxiv_2502_19575.discNeg31_discr`, `discNeg31_intermediate`, and `discNeg31_example` (`Examples.lean`).

4. **Linear term in the proof of Proposition 5.1 (`main.tex:426–427`, `arXiv:2502.19575v1`)**:
   With $u\alpha^d = 1$, `main.tex:426` writes $u(\alpha^d + \varepsilon d \alpha^{d-1} + O(\varepsilon^2)) - 1 = \varepsilon \alpha d + O(\varepsilon^2)$ (and `427` writes $\varepsilon < 1/(2\alpha d)$), whereas $u d \alpha^{d-1}\varepsilon = \varepsilon d / \alpha$ and the corresponding threshold is $\alpha/(2d)$.
   - *Counterexample*: `Papers.arxiv_2502_19575.erratum_sec5_derivative_coeff_counterexample` (`Examples.lean`, verified at $u = 2, d = 3, \alpha = 2^{-1/3}$).
   - *Repair*: `Papers.arxiv_2502_19575.rat_rpow_rat_isHypergeometricSum` (`MainTheorem.lean`) chooses $f \in \mathbb{Q} \cap (u^{-1/d}, (2/u)^{1/d})$ directly by density of $\mathbb{Q}$ in $\mathbb{R}$.

## Proof Notes

- **Canonical carriers**: Generalized continued fractions use Mathlib's `GenContFract` together with `GenContFract.euler`, `GenContFract.equivTransform`, and the Raney Fuss–Catalan inversion identity `PowerSeries.raneyCatalanSeries_eq_one_add_X_mul_pow`. Cubic algebraic numbers use `IsIntegral ℚ u`, `minpoly ℚ u`, `IntermediateField.adjoin`, `Cubic`, and `NumberField.IsTotallyReal`.
- **Closure of the $\phi_c$ recursion (Theorem 3.1(1))**: On `main.tex:300`, the proof states $C > c > 27/2$ for $C = 27c^2/(2c-27)^2$, which does not hold when $c \ge 27$. `trinomial_root_isOfContinuedFractionType` closes the recursion unconditionally for all $c > 27/4$, $c \ne 27/2$ by tracking $t(c) = (4/27)c - 1 > 0$: in the regime $27/4 < c < 27/2$, one step gives $t(C) = 4 t(c) / (1 - t(c))^2 > 4 t(c)$, reaching $C > 27/2$ in finitely many steps, where $\phi_C$ sends the smallest root to a root $> 3/2$ and then into $(1, 3/2)$.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2502_19575
```

All declarations in `Papers.arxiv_2502_19575` depend solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
