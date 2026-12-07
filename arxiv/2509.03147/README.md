# Formalization of `arXiv:2509.03147` — *Colored base-3 partitions, sequences of polynomials, and perfect numbers*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Karl Dilcher and Larry Ericksen, *Colored base-3 partitions, sequences of polynomials, and perfect numbers* ([arXiv:2509.03147](https://arxiv.org/abs/2509.03147), 2025-09-03)
- **Umbrella module**: `Papers/arxiv_2509_03147.lean` (`Papers.arxiv_2509_03147`)
- **Supporting libraries**: `Mathlib`, `TauCeti`, and reusable modules in `PaperLib` (`Combinatorics.Enumerative.ColoredPartition`, `Algebra.LinearRecurrence.Horadam`, `Algebra.Polynomial.{ReciprocalSeries,SelfReciprocal}`, `NumberTheory.Mersenne.EuclidEuler`)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry` and zero custom axioms
- **Build**: `lake build`

## Formalization Notes

Two mathematical discrepancies in `perfect7.tex` (concerning `\eqref{4.1}` and Proposition 5.3) are documented with Lean counterexamples and amended theorems in [Formalization Notes](#formalization-notes).

During the formalization of Karl Dilcher and Larry Ericksen, *Colored base-3 partitions, sequences of polynomials, and perfect numbers* ([arXiv:2509.03147](https://arxiv.org/abs/2509.03147), 2025-09-03; compiled source at `perfect7.tex`), two mathematical statement discrepancies were identified and verified with Lean 4 counterexamples and amended theorems.

---

### 1. Constant-term typo in `W₂^{(1)}(z)` in Equation `\eqref{4.1}`

1. **Source location**: `perfect7.tex` (`arXiv:2509.03147`, 2025-09-03), Section 4, Equation `\eqref{4.1}`, line 481:
   $$W_1^{(1)}(z) := W_1(Z_1) = 2(z + 2), \qquad W_2^{(1)}(z) := W_2(Z_1) = (z + 1)(z + 2).$$
2. **Mathematical explanation**: Substituting $Z_1 = (1, 1, z, 1)$ into the defining formula `\eqref{3.3}` ($W_2(Z) = w^2 x y + w^2 z + w x^2 y + w x y^2 + w x z + w y z + x^2 z + x y z$, line 290) yields
   $$W_2(1, 1, z, 1) = z + 1 + z + z^2 + 1 + z + 1 + z = z^2 + 4z + 3 = (z + 1)(z + 3),$$
   rather than $(z + 1)(z + 2) = z^2 + 3z + 2$. Later formulas in Section 4 (`\eqref{4.4}`, `\eqref{4.5}`, and `\eqref{4.7}`) use the intended factor $(z + 1)(z + 3)$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2509_03147/SingleVariableCaseOne.lean`, `Papers.arxiv_2509_03147`):
   - `base3W2_caseOne_zero_ne_printed`:
     ```lean
     base3W2 (1 : ℤ) 1 0 1 ≠ (0 + 1) * (0 + 2)
     ```
     (evaluating `base3W2 1 1 0 1 = 3 ≠ 2`).
   - `base3W2_caseOne_ne_printed`:
     ```lean
     base3W2 (1 : ℤ[X]) 1 Polynomial.X 1 ≠ (Polynomial.X + 1) * (Polynomial.X + 2)
     ```
4. **Amended theorems** (`Papers/arxiv_2509_03147/SingleVariableCaseOne.lean`):
   - `base3W2_caseOne_eval {R : Type*} [CommSemiring R] (z : R) : base3W2 1 1 z 1 = (z + 1) * (z + 3)`
   - `base3W2_caseOne {R : Type*} [CommSemiring R] : base3W2 (1 : R[X]) 1 Polynomial.X 1 = (Polynomial.X + 1) * (Polynomial.X + 3)`

---

### 2. Omission of the zero root `z = 0` in Proposition 5.3

1. **Source location**: `perfect7.tex` (`arXiv:2509.03147`, 2025-09-03), Subsection 5.1, Proposition 5.3, lines 830–852 (and the corresponding description in Subsection 6.2, lines 1067–1070):
   > The zeros of all polynomials $Q_n^{(2)}(z)$, $n \ge 2$, lie on the two segments of the unit circle that satisfy $|\mathrm{Im}(z)| > \frac{1}{3}$.
   In addition, the norm-squared verification inside the proof (line 846) prints
   $$|z|^2 = \left(\tfrac{2\sqrt{2}}{3} v\right)^2 + 1 - \tfrac{8}{9}\sqrt{2} v^2 = 1$$
   with an extra factor of $\sqrt{2}$ in the third term in place of $1 - \frac{8}{9}v^2$.
2. **Mathematical explanation**: By Proposition 5.1, for every $n \ge 2$ the lowest-degree term of $Q_n^{(2)}(z)$ has degree $n - 1 \ge 1$ (equivalently $Q_n^{(2)}(z) = z^{n - 1} \widetilde{Q}_n^{(2)}(z)$ in `\eqref{5.4}`). Consequently, $z = 0$ is a root of $Q_n^{(2)}(z)$ for every $n \ge 2$, satisfying $|0| = 0 \neq 1$ and $|\mathrm{Im}(0)| = 0 \not> 1/3$. When passing from `\eqref{5.2}` ($Q_{n+1}^{(2)}(z) = (2\sqrt{2}z^2)^n U_n(\dots)$) to `\eqref{5.7}` in the proof of Proposition 5.3, the prefactor $(2\sqrt{2}z^2)^n$ vanishes at $z = 0$. All **nonzero** roots of $Q_n^{(2)}(z)$ ($n \ge 2$), and unconditionally all roots of the stripped palindromic polynomial $\widetilde{Q}_{n+1}^{(2)}(z)$, do satisfy $|z| = 1$ and $|\mathrm{Im}(z)| > 1/3$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2509_03147/SingleVariableCaseTwo.lean`, `Papers.arxiv_2509_03147`):
   - `isRoot_polyQ2_zero_of_two_le {n : ℕ} (hn : 2 ≤ n)`:
     ```lean
     (polyQ2 ℂ n).IsRoot 0 ∧ ‖(0 : ℂ)‖ ≠ 1 ∧ ¬ ((1 / 3 : ℝ) < |(0 : ℂ).im|)
     ```
   - `isRoot_polyQ2_two_zero`: concrete witness for $Q_2^{(2)}(z) = 3z^3 + 3z$ at $n = 2$.
   - `not_literal_prop_5_3`:
     ```lean
     ¬ (∀ n ≥ 2, ∀ z : ℂ, (polyQ2 ℂ n).IsRoot z → ‖z‖ = 1 ∧ (1 / 3 : ℝ) < |z.im|)
     ```
4. **Amended theorems** (`Papers/arxiv_2509_03147/SingleVariableCaseTwo.lean`):
   - `norm_eq_one_and_im_gt_of_isRoot_polyQ2 {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz0 : z ≠ 0) (hz : (polyQ2 ℂ n).IsRoot z) : ‖z‖ = 1 ∧ (1 / 3 : ℝ) < |z.im|`
   - `norm_eq_one_and_im_gt_of_isRoot_tildeQ2 (n : ℕ) {z : ℂ} (hz : (tildeQ2 ℂ (n + 1)).IsRoot z) : ‖z‖ = 1 ∧ (1 / 3 : ℝ) < |z.im|`
   - `isRoot_polyQ2_succ_iff_of_ne_zero` and `isRoot_tildeQ2_succ_iff`: exact Section 6.2 root characterizations, paired with non-vacuity witnesses `isRoot_polyQ2_two_I` and `exists_ne_zero_isRoot_polyQ2`.

## Source & Attribution

- **Title**: *Colored base-3 partitions, sequences of polynomials, and perfect numbers*
- **Author(s)**: Karl Dilcher, Larry Ericksen
- **Source**: [https://arxiv.org/abs/2509.03147](https://arxiv.org/abs/2509.03147) (`arXiv:2509.03147v1`, 2025-09-03; compiled LaTeX source staged at `perfect7.tex`)
- **Copyright**: Copyright © 2025 Karl Dilcher, Larry Ericksen (retained by the original authors under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2509_03147.lean` and `Papers/arxiv_2509_03147/**/*.lean`) and accompanying [Formalization Notes](#formalization-notes) files are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and statement discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

1. **Restricted 3-colored base-3 partitions and 4-variable polynomials (`ColoredBase3Partitions.lean`)**:
   - Models 3-colored base-3 partitions of type $(1, 1, 2)$ directly on `Combinatorics.ColoredPartition` via `base3ColorMult` (color `0` = overlined, `1` = tilded, `2` = unmarked), `IsRestrictedBase3`, `restrictedBase3Partitions`, and `restrictedBase3Count`.
   - Defines `base3Seq w x y z n` and `base3Poly n : MvPolynomial (Fin 4) ℤ`, proves the infinite-product generating function in `PowerSeries.WithPiTopology` (`hasProd_base3GenFun`, `tprod_base3Factor_eq`), establishes the combinatorial expansion (`base3Seq_eq_sum_restrictedBase3Partitions`), verifies Table 1 ($0 \le n \le 6$) and Examples 1–3, and proves Propositions 2.2–2.4 and Corollary 2.5 ($4^n$ restricted partitions of $3^n - 1$).
2. **Chebyshev subsequences, Horadam/Lucas recurrences, and perfect numbers (`ChebyshevSubsequences.lean`)**:
   - Defines the subsequences `base3Q` ($S((3^n - 3)/2; Z)$ for $n \ge 1$, $0$ at $n = 0$) and `base3R` ($S((3^n - 1)/2; Z)$) together with recurrence parameters `base3W1`, `base3W2` and their multivariate integer polynomial counterparts.
   - Identifies `base3Q` with `LinearRecurrence.lucasU` and `base3R` with `LinearRecurrence.horadam` (Proposition 3.1), proving universal divisibility `m ∣ n → base3Q w x y z m ∣ base3Q w x y z n`.
   - Specializes to $Z_0 = (1, 1, 1, 1)$ and connects `restrictedBase3Count ((3^n - 3)/2)` to even perfect numbers via the Euclid–Euler theorem (`PaperLib.NumberTheory.Mersenne.EuclidEuler`) in Corollaries 3.2 and 3.3.
   - Proves the rational generating functions (Proposition 3.4), algebraic/complex/real Chebyshev $U_n$ and $T_n$ representations (Proposition 3.5, with sharpness counterexample at $W_2 = 0$), and the coupled difference equations and telescoping sums of Section 6.1 (Proposition 6.1 and Corollary 6.2).
3. **Single-variable polynomial specializations (`SingleVariableCaseOne.lean`, `SingleVariableCaseTwo.lean`, `SingleVariableCaseThree.lean`, `FurtherCases.lean`)**:
   - **$Z_1 = (1, 1, z, 1)$ (`SingleVariableCaseOne.lean`)**: formalizes `polyQ1` and `polyR1`, Table 2, Proposition 4.1, Chebyshev representations, Proposition 4.2, Corollaries 4.3–4.5, Example 4, full complex zero distribution on $\mathrm{Re}(z) = -2$ and explicit cosine root formulas (Proposition 4.6 and Section 6.2), and divisibility / non-divisibility for $R_6^{(1)}$ (Section 6.3).
   - **$Z_2 = (z, z, z, z^2)$ (`SingleVariableCaseTwo.lean`)**: formalizes `polyQ2` and its stripped palindromic partner `tildeQ2`, Table 3, Proposition 5.1 (degree, trailing degree, palindromicity, parity), Proposition 5.2 and Example 5, explicit nonzero zeros and unit-circle arc localization $|\mathrm{Im}(z)| > 1/3$ (amended Proposition 5.3 and Section 6.2), and Corollary 6.3 ($j = 2$).
   - **$Z_3 = (1, 1, z, z)$ (`SingleVariableCaseThree.lean`)**: formalizes `polyQ3`, Table 4, Proposition 5.4, Proposition 5.5 and Example 6, explicit zeros on $|z - 3/8| = 7/8$ with $\mathrm{Re}(z) < 1/2$ (Proposition 5.6 and Section 6.2), and Example 7 (`polyQ3_six_factorization`).
   - **Further cases (`FurtherCases.lean`)**: establishes $(w, x)$-symmetry and formalizes all six families `polyCase1`–`polyCase6` from Section 5.3, including recurrences, degrees, combinatorial coefficient counts, self-reciprocity (`Polynomial.IsSelfReciprocal`) for cases (1), (3), (5), and (6), zero-locus theorems for cases (3), (5), and (6), and universal divisibility.

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2509.03147`) | Primary Lean Module | Key Declarations (`Papers.arxiv_2509_03147.*`) |
|:--- |:--- |:--- |
| Sec. 1, `\eqref{1.1}`, Examples 1–2 | `ColoredBase3Partitions.lean` | `base3ColorMult`, `IsRestrictedBase3`, `restrictedBase3Partitions`, `restrictedBase3Count`, `restrictedBase3Count_three`, `restrictedBase3Count_twelve` |
| Sec. 2, `\eqref{2.1}`, Table 1 | `ColoredBase3Partitions.lean` | `base3Factor`, `base3Seq`, `base3Poly`, `hasProd_base3GenFun`, `tprod_base3Factor_eq`, `base3Poly_zero` .. `base3Poly_six` |
| Sec. 2, `\eqref{2.2}`, Prop. 2.2 | `ColoredBase3Partitions.lean` | `restrictedBase3Count_eq_base3Seq`, `restrictedBase3Count_values_lt_sixteen` |
| Sec. 2, `\eqref{2.3}`, Prop. 2.3, Example 3 | `ColoredBase3Partitions.lean` | `base3Seq_eq_sum_restrictedBase3Partitions`, `coeff_base3Poly_eq`, `coeff_base3Poly_twelve_w_sq_x_y_z`, `coeff_base3Poly_twelve_w_x_z` |
| Sec. 2, Prop. 2.4 (`\eqref{2.4}`–`\eqref{2.6}`), Cor. 2.5 | `ColoredBase3Partitions.lean` | `base3Seq_three_mul`, `base3Seq_three_mul_add_one`, `base3Seq_three_mul_add_two`, `base3Seq_mul_three_pow_sub_one`, `base3Seq_three_pow_sub_one`, `restrictedBase3Count_three_pow_sub_one` |
| Sec. 3, `\eqref{3.1}`–`\eqref{3.6}`, Prop. 3.1 | `ChebyshevSubsequences.lean` | `base3W1`, `base3W2`, `base3Q`, `base3R`, `base3Q_recurrence`, `base3R_recurrence`, `base3Q_eq_lucasU`, `base3R_eq_horadam` |
| Sec. 3, `\eqref{3.7}`–`\eqref{3.10}`, Cors. 3.2–3.3 | `ChebyshevSubsequences.lean` | `base3Q_ones_eq_two_pow_mul`, `base3R_ones_eq_two_pow_mul`, `perfect_restrictedBase3Count_of_prime`, `exists_restrictedBase3Count_eq_of_even_perfect`, `restrictedBase3Count_three_pow_sub_one_div_two` |
| Sec. 3, Props. 3.4–3.5 (`\eqref{3.11}`–`\eqref{3.16}`) | `ChebyshevSubsequences.lean` | `mk_base3Q_eq_X_mul_inv`, `mk_base3R_eq_mul_inv`, `base3Q_succ_eq_mul_chebyshevU`, `base3R_eq_mul_chebyshevT_add`, `base3Q_succ_complex`, `base3R_complex` |
| Sec. 4, `\eqref{4.1}`–`\eqref{4.5}`, Table 2, Prop. 4.1 | `SingleVariableCaseOne.lean` | `base3W1_caseOne`, `base3W2_caseOne`, `polyQ1`, `polyR1`, `coeff_polyQ1_eq_card`, `coeff_polyR1_eq_card`, `eval_polyQ1_succ_complex`, `eval_polyR1_complex` |
| Sec. 4, Prop. 4.2, Cors. 4.3–4.5, Example 4 | `SingleVariableCaseOne.lean` | `polyR1_sub_polyQ1`, `polyR1_sq_sub_polyQ1_sq`, `polyR1_add_polyQ1`, `polyQ1_eq_sum`, `polyR1_eq_sum`, `card_restrictedBase3Partitions_singleUnmarkedCount_Q1`, `polyQ1_comp_X_sub_two` |
| Sec. 4 & 6.2, Prop. 4.6, `\eqref{4.15}`, `\eqref{6.5}` | `SingleVariableCaseOne.lean` | `re_eq_neg_two_of_isRoot_polyQ1`, `re_eq_neg_two_of_isRoot_polyR1`, `roots_polyQ1_complex`, `roots_polyR1_complex`, `isRoot_polyQ1_iff_exists_cos`, `isRoot_polyR1_iff_exists_cos` |
| Sec. 5.1 & 6.2, `\eqref{5.1}`–`\eqref{5.8}`, Table 3, Props. 5.1–5.3, Ex. 5 | `SingleVariableCaseTwo.lean` | `polyQ2`, `tildeQ2`, `isSelfReciprocal_tildeQ2_succ`, `natDegree_polyQ2_succ`, `natTrailingDegree_polyQ2_succ`, `coeff_polyQ2_eq_card`, `norm_eq_one_and_im_gt_of_isRoot_polyQ2`, `isRoot_polyQ2_succ_iff_of_ne_zero` |
| Sec. 5.2 & 6.2, `\eqref{5.1a}`–`\eqref{5.4a}`, Table 4, Props. 5.4–5.6, Ex. 6 | `SingleVariableCaseThree.lean` | `polyQ3`, `natDegree_polyQ3`, `leadingCoeff_polyQ3`, `coeff_zero_polyQ3`, `coeff_polyQ3_eq_card`, `norm_sub_eq_and_re_lt_of_isRoot_polyQ3`, `isRoot_polyQ3_succ_iff` |
| Sec. 5.3, Cases (1)–(6) | `FurtherCases.lean` | `base3Q_swap_w_x`, `polyCase1` .. `polyCase6`, `coeff_polyCase1_eq_card` .. `coeff_polyCase6_eq_card`, `isSelfReciprocal_polyCase1`, `isSelfReciprocal_polyCase3`, `isSelfReciprocal_polyCase5`, `norm_eq_one_of_isRoot_polyCase3`, `isRoot_polyCase5_locus`, `isRoot_polyCase6_locus` |
| Sec. 6.1, Prop. 6.1, Cor. 6.2 (`\eqref{6.1}`–`\eqref{6.4}`) | `ChebyshevSubsequences.lean` | `mul_base3Q_eq_base3R_succ_sub`, `base3R_eq_base3Q_succ_sub`, `base3R_eq_sum_base3Q`, `base3Q_eq_sum_base3R` |
| Sec. 6.3, Cor. 6.3, Example 7, `R₆^{(1)}` | `ChebyshevSubsequences.lean`, `SingleVariableCaseOne.lean`, `SingleVariableCaseTwo.lean`, `SingleVariableCaseThree.lean`, `FurtherCases.lean` | `base3Q_dvd_of_dvd`, `polyQ1_dvd_of_dvd`, `polyR1_six`, `polyR1_two_dvd_polyR1_six`, `not_polyR1_one_dvd_polyR1_six`, `not_polyR1_three_dvd_polyR1_six`, `polyQ2_dvd_of_dvd`, `polyQ3_dvd_of_dvd`, `polyQ3_six_factorization`, `polyCase1_dvd_of_dvd` .. `polyCase6_dvd_of_dvd` |

## Building

```bash
lake build
```
