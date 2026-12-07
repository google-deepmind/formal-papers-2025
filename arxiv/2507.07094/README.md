# Numbers with Three Close Factorizations and Central Lattice Points on Hyperbolas (`arXiv:2507.07094v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tsz Ho Chan, *"Numbers with three close factorizations and central lattice points on hyperbolas"*, `arXiv:2507.07094v1`. All Lean declarations are scoped inside `namespace Papers.arxiv_2507_07094`.

## Formalization Notes

Source inspected: Tsz Ho Chan, *"Numbers with three close factorizations and central lattice points on hyperbolas"*, `arXiv:2507.07094v1` (submitted 2025-07-09; `New3CloseFactor.tex`).

All main theorems of `arXiv:2507.07094v1` (Theorems 2, 3, 4, and 5) hold unconditionally as stated. One minor hypothesis omission in an auxiliary real-variable lemma is noted below.

### 1. Implicit nonnegativity `0 ≤ d` in Section 7, Lemma 2

* **Source location**: `New3CloseFactor.tex`, Section 7, Lemma 2 (lines 458–471 of `arXiv:2507.07094v1`).
* **Statement note**: Lemma 2 writes:
  > If two real numbers $0 < x \le y$ have difference $y - x \ge d$, then $x + y \ge 2 \sqrt{x y} + \frac{d^2}{4 y}$.

  In the accompanying proof, the inequality $\sqrt{y} - \sqrt{x} = \frac{y - x}{\sqrt{y} + \sqrt{x}} \ge \frac{d}{2 \sqrt{y}}$ is squared directly to obtain $\frac{d^2}{4 y}$ on the right-hand side. That squaring step implicitly assumes $d \ge 0$; when $d < -2 \sqrt{y}(\sqrt{y} - \sqrt{x})$, the inequality $y - x \ge d$ remains satisfied while $\frac{d^2}{4 y}$ becomes arbitrarily large. In the paper's application of Lemma 2 at Eq. (22) in Section 7 (lines 509–518), $d = \frac{b_2^2 - 2 b_1^2 + 2 b_1}{2 b_1 - b_2} > 0$, so the proof of Theorem 5 is unaffected.
* **Lean counterexample**: `Papers.arxiv_2507_07094.exists_pos_le_sub_ge_lt_two_mul_sqrt_mul_add_sq_div_four_mul_real` in `Papers/arxiv_2507_07094/OneSidedLatticePoints.lean` exhibits $(x, y, d) = (1, 2, -4) \in \mathbb{R}^3$, satisfying $0 < x < y$ and $y - x = 1 \ge -4 = d$, for which
  $$x + y = 3 < 2\sqrt{2} + 2 = 2\sqrt{x y} + \frac{d^2}{4 y}.$$
* **Formalized statement**: `Papers.arxiv_2507_07094.two_mul_sqrt_mul_add_sq_div_four_mul_le_add_real` in `Papers/arxiv_2507_07094/OneSidedLatticePoints.lean` proves $2 \sqrt{x y} + \frac{d^2}{4 y} \le x + y$ under $0 < x \le y$ and $0 \le d \le y - x$. Notice also that Theorem 1 (Section 1, lines 39–50) is cited by the author from an earlier paper specifically to illustrate its failure at $\max(a_2, b_2) = 4$ via $N = 72 = 6 \cdot 12 = 8 \cdot 9 = 9 \cdot 8$ before stating the corrected Theorem 2; that refutation is formalized faithfully as `Papers.arxiv_2507_07094.not_forall_le_quarter_max_mul_sub_one_sq_of_four_le` in `Papers/arxiv_2507_07094/CloseFactorizations.lean` rather than treated as a formalization note of `arXiv:2507.07094v1`.

## Source & Attribution

* **Title**: *Numbers with three close factorizations and central lattice points on hyperbolas*
* **Author**: Tsz Ho Chan (Department of Mathematics, Kennesaw State University)
* **Copyright**: Copyright © 2025 Tsz Ho Chan (retained under the Creative Commons Attribution 4.0 International license)
* **Source**: https://arxiv.org/abs/2507.07094 (`arXiv:2507.07094v1`, submitted 2025-07-09; LaTeX source `New3CloseFactor.tex`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original work is provided "as-is" and without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: `Papers/arxiv_2507_07094.lean`, the Lean 4 modules under `Papers/arxiv_2507_07094/`, and `Papers/arxiv_2507_07094/README.md` are an AI-generated formalization adapted from `arXiv:2507.07094v1`, translating and mechanically verifying the paper's mathematical definitions, statements, concrete examples, and proofs in Lean 4. No endorsement by or affiliation with the original author is implied.

## Scope

This formalization covers all compiled definitions, main theorems, auxiliary lemmas, questions, concrete numerical examples, polynomial constructions, Pell-equation families, and remarks in Sections 1–7 of `arXiv:2507.07094v1`.

One minor hypothesis note on Section 7, Lemma 2 — making `0 ≤ d` explicit before squaring $\sqrt{y} - \sqrt{x} \ge \frac{d}{2\sqrt{y}}$ — is recorded in `## Formalization Notes`.

## Section-to-Module Mapping

* **Umbrella module**: `Papers/arxiv_2507_07094.lean` (`Papers.arxiv_2507_07094`)
* **`Papers/arxiv_2507_07094/Defs.lean`** — Shared definitions:
  * Section 1, Eq. (1) (general $k$-close factorizations and $k = 3$ specialization): `Papers.arxiv_2507_07094.IsCloseFactorization`, `Papers.arxiv_2507_07094.isCloseFactorization_def`, `Papers.arxiv_2507_07094.isCloseFactorization_iff`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization`, `Papers.arxiv_2507_07094.isThreeCloseFactorization_def`, `Papers.arxiv_2507_07094.isThreeCloseFactorization_iff`.
  * Section 7, Eq. (24): canonical `Pell.Solution₁ 2` carrier `Papers.arxiv_2507_07094.pellThreeTwoSol` for $(3 + 2\sqrt{2})^n$, projection lemmas `pellThreeTwoSol_x`, `pellThreeTwoSol_y`, and sequence definitions `pellThreeTwoX`, `pellThreeTwoY`, `pellThreeTwoB1`, `pellThreeTwoB2`, `pellThreeTwoA1`, `pellThreeTwoA2`, `pellThreeTwoB`, `pellThreeTwoA`, `pellThreeTwoN`.
* **`Papers/arxiv_2507_07094/CloseFactorizations.lean`** — Sections 1 and 2:
  * Close-factorization equivalences: `Papers.arxiv_2507_07094.isCloseFactorization_iff_nat`, `Papers.arxiv_2507_07094.isThreeCloseFactorization_iff_isCloseFactorization`, `Papers.arxiv_2507_07094.isThreeCloseFactorization_iff_nat`.
  * Section 1 concrete examples and refutation of Theorem 1 at $\max(a_2, b_2) = 4$: `Papers.arxiv_2507_07094.isThreeCloseFactorization_3950100`, `Papers.arxiv_2507_07094.isThreeCloseFactorization_72`, `Papers.arxiv_2507_07094.not_forall_le_quarter_max_mul_sub_one_sq_of_four_le`.
  * Section 1, Theorem 3 and Eq. (2), and Section 2, Eqs. (5)–(7) ($D = a_2 b_1 - b_2 a_1 > 0$): `Papers.arxiv_2507_07094.IsThreeCloseFactorization.det_eq_and_pos`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.A_eq_div_det`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.B_eq_div_det`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.A_le_quarter`, `Papers.arxiv_2507_07094.le_quarter_mul_sub_three_mul_add_one`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.A_eq_quarter_iff`, `Papers.arxiv_2507_07094.eq_quarter_mul_sub_three_mul_add_one_iff`, `Papers.arxiv_2507_07094.isThreeCloseFactorization_extremal`, `Papers.arxiv_2507_07094.exists_isThreeCloseFactorization_eq_quarter_of_odd`.
  * Section 1, Eq. (4) and center-distance gap for $a_2 > 8$: `Papers.arxiv_2507_07094.extremal_cube_root_and_sixth_root_bounds`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.cube_root_and_sixth_root_bounds_of_eq`, `Papers.arxiv_2507_07094.infinite_isThreeCloseFactorization_sixth_root_bounds`, `Papers.arxiv_2507_07094.extremal_sub_eq_and_lt`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.extremal_center_gap`.
* **`Papers/arxiv_2507_07094/GeneralCloseFactorizations.lean`** — Sections 1, 3, and 4:
  * Unconditional standalone equality equivalence for Theorem 3: `Papers.arxiv_2507_07094.isThreeCloseFactorization_and_eq_quarter_iff`.
  * Section 3 (Theorem 2 for $\max(a_2, b_2) \ge 7$ and Eq. (8)): `Papers.arxiv_2507_07094.IsThreeCloseFactorization.le_quarter_max_of_le`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.swap_of_add_le_sub`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.le_quarter_max_of_add_le_sub`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.floor_two_sqrt_le_max_of_lt_of_sub_lt_add`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.A_le_max_sq_sub_one_of_lt_of_sub_lt_add`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.le_quarter_max_of_seven_le`.
  * Section 4 and headline Theorem 2 for $\max(a_2, b_2) \ge 5$: `Papers.arxiv_2507_07094.IsThreeCloseFactorization.B_lt_quarter_b₂_of_lt_sub_b₁`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.B_lt_quarter_sq_add_of_sub_b₁_lt`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.B_le_quarter_sq_add_of_le_add_of_lt`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.sub_b₂_eq_and_mul_eq_of_sub_b₁_eq`, `Papers.arxiv_2507_07094.isThreeCloseFactorization_consec_prod`, `Papers.arxiv_2507_07094.isThreeCloseFactorization_240`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.four_mul_le_max_mul_sub_one_sq`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.le_quarter_max_mul_sub_one_sq`, `Papers.arxiv_2507_07094.le_quarter_max_mul_sub_one_sq`.
  * Section 4 Remark ($\max(a_2, b_2) = 4$ classification and $N = 90$ example): `Papers.arxiv_2507_07094.isThreeCloseFactorization_90`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.le_quarter_max_iff_of_four_le`.
  * Section 1, Eq. (3) (unconditional hyperbola lattice-point bound): `Papers.arxiv_2507_07094.IsThreeCloseFactorization.three_le_max`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.four_mul_max_lt_max_cube`, `Papers.arxiv_2507_07094.IsThreeCloseFactorization.sixth_root_le_cube_root_and_lt_max`, `Papers.arxiv_2507_07094.two_rpow_two_thirds_mul_rpow_sixth_le_and_lt_max`.
* **`Papers/arxiv_2507_07094/CentralLatticePoints.lean`** — Sections 1 and 5:
  * Hyperbola $L^1$-distance identity (Question 1): `Papers.arxiv_2507_07094.abs_sub_sqrt_add_abs_sub_sqrt_real`, `Papers.arxiv_2507_07094.max_abs_sub_sqrt_add_abs_sub_sqrt_real`, `Papers.arxiv_2507_07094.max_abs_sub_sqrt_add_abs_sub_sqrt_int`, `Papers.arxiv_2507_07094.max_abs_sub_sqrt_add_abs_sub_sqrt_nat`.
  * Theorem 4 and Section 5 proof (Eqs. (10), (11), and (14)): `Papers.arxiv_2507_07094.one_sub_div_four_sub_sq_div_four_lt_rpow_one_quarter`, `Papers.arxiv_2507_07094.one_add_div_four_le_sqrt_one_add`, `Papers.arxiv_2507_07094.floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_int`, `Papers.arxiv_2507_07094.floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_of_lt_int`, `Papers.arxiv_2507_07094.floor_two_mul_rpow_quarter_add_inv_le_max_abs_sub_nat`, `Papers.arxiv_2507_07094.floor_two_mul_rpow_quarter_le_max_abs_sub_nat`.
  * Optimality (Eqs. (12)–(13)), $K = 99$ example ($N = 99990000$), and second polynomial family: `Papers.arxiv_2507_07094.optimal_poly_lattice_points_int`, `Papers.arxiv_2507_07094.optimal_poly_max_abs_sub_eq_floor_int`, `Papers.arxiv_2507_07094.exists_ge_floor_two_mul_rpow_quarter_add_inv_eq_max_abs_sub_int`, `Papers.arxiv_2507_07094.floor_two_mul_rpow_quarter_add_inv_99990000_int`, `Papers.arxiv_2507_07094.nonoptimal_poly_lattice_points_int`, `Papers.arxiv_2507_07094.nonoptimal_poly_max_abs_sub_int`.
* **`Papers/arxiv_2507_07094/OneSidedLatticePoints.lean`** — Sections 1, 6, and 7:
  * Section 6 weaker bound ($2\sqrt{2} N^{1/4} - 2$ for $N \ge 1024$) and coordinate ordering: `Papers.arxiv_2507_07094.max_abs_sub_eq_of_sqrt_le_int`, `Papers.arxiv_2507_07094.two_mul_sqrt_two_mul_rpow_quarter_sub_two_lt_max_abs_sub_int`.
  * Section 7 (Lemmas 1 and 2) and Theorem 5 ($\max_i |x_i - y_i| \ge \lfloor 2\sqrt{2} N^{1/4} + 1/2 \rfloor$ for $N \ge 2^{20}$ and generalized to all $N \ge 1$): `Papers.arxiv_2507_07094.one_sub_div_le_div_of_sub_le_real`, `Papers.arxiv_2507_07094.two_mul_sqrt_mul_add_sq_div_four_mul_le_add_real`, `Papers.arxiv_2507_07094.exists_pos_le_sub_ge_lt_two_mul_sqrt_mul_add_sq_div_four_mul_real`, `Papers.arxiv_2507_07094.floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_max_abs_sub_int`, `Papers.arxiv_2507_07094.floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_max_abs_sub_of_pos_int`, `Papers.arxiv_2507_07094.floor_two_mul_sqrt_two_mul_rpow_quarter_add_half_le_max_abs_sub_nat`.
  * Pell-equation construction $(3 + 2\sqrt{2})^n$ (Eq. (24)), optimality, $n = 3$ example ($N = 5997600$), and Section 7 Remark polynomial family: `Papers.arxiv_2507_07094.pellThreeTwoX`, `Papers.arxiv_2507_07094.pellThreeTwoY`, `Papers.arxiv_2507_07094.pellThreeTwo_max_abs_sub_eq_floor`, `Papers.arxiv_2507_07094.exists_ge_max_abs_sub_eq_floor_int`, `Papers.arxiv_2507_07094.concrete_5997600_witness_int`, `Papers.arxiv_2507_07094.one_sided_poly_lattice_points_int`.
