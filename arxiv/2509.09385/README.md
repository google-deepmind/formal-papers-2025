# Formalization of `arXiv:2509.09385v1` — *Symmetric Toeplitz determinants of some classes of univalent functions*

## Formalization Notes

One statement discrepancy (Theorem 2(iv) bound `3/16` vs. sharp `1/4`) is shown not to hold as stated by a compiling Lean counterexample (`Papers.arxiv_2509_09385.extremalFunFour`) and repaired in [`ClassUBounds.lean`](Papers/arxiv_2509_09385/ClassUBounds.lean), together with minor typographical/arithmetic notes below.

Formalization of Milutin Obradović and Nikola Tuneski, *Symmetric Toeplitz determinants of some
classes of univalent functions* (`arXiv:2509.09385v1`,
`MN_2025_3_v1.tex`), identified one statement discrepancy in
Section 2 together with several minor typographical and arithmetic notes below.

---

### Statement Discrepancy 1: Theorem 2(iv) Bound for $T_{3,2}(f)$ ($f \in \mathcal{U}$, $a_2 = 0$)

1. **Source location**: `MN_2025_3_v1.tex` (`MN_2025_3_v1.tex:299`,
   `arXiv:2509.09385v1`), Section 2, Theorem 2(iv) (line 299) and its proof (lines 320 and 328–330):
   > Let $f \in \mathcal{U}$ be of the form `(1)` with $a_2 = 0$. Then (iv) $|T_{3,2}(f)| \le \frac{3}{16}$.
   >
   > Proof (line 320): $|T_{3,2}(f)| = 2 |a_3|^2 |a_4| \le 2 |c_1|^2 |c_2| \le 2 |c_1|^2 \cdot \frac{1}{2}(1 - |c_1|^2) \le \frac{3}{16}$.
   >
   > Sharpness remark (lines 328–330): In the estimate (iv), equality is attained for $|c_1|^2 = \frac{1}{2}$, i.e., for $|c_1| = \frac{1}{\sqrt{2}}$. The result is sharp with extremal function $f_4$ such that $\frac{z}{f_4(z)} = 1 - z \int_0^z \frac{1/\sqrt{2} + t}{1 + 1/\sqrt{2}\, t}\,dt$.

2. **Mathematical explanation**:
   Setting $t := |c_1|^2 \in [0, 1]$, the upper bound $2 |c_1|^2 \cdot \frac{1}{2}(1 - |c_1|^2) = t(1 - t)$
   attains its maximum on $[0, 1]$ at $t = \frac{1}{2}$ (precisely the parameter $|c_1|^2 = \frac{1}{2}$
   identified in the sharpness remark), where
   $$t(1 - t) = \frac{1}{2}\left(1 - \frac{1}{2}\right) = \frac{1}{4} = 0.25 > \frac{3}{16} = 0.1875.$$
   On the extremal function $f_4$ constructed in lines 328–330 (`Papers.arxiv_2509_09385.extremalFunFour`), we have
   $a_2(f_4) = 0$, $a_3(f_4) = \frac{1}{\sqrt{2}}$, and $a_4(f_4) = \frac{1}{4}$, giving
   $$|T_{3,2}(f_4)| = 2 |a_3(f_4)|^2 |a_4(f_4)| = 2 \cdot \frac{1}{2} \cdot \frac{1}{4} = \frac{1}{4} > \frac{3}{16}.$$

3. **Compiling Lean counterexample** (proved under standard Lean axioms alone):
   - `Papers.arxiv_2509_09385.exists_isAksentievClassU_taylorCoeffZero_two_eq_zero`
     (`Papers/arxiv_2509_09385/ClassUBounds.lean`): standing-hypothesis non-vacuity witness
     showing `∃ f, PaperLib.Complex.IsAksentievClassU f ∧ Complex.taylorCoeffZero f 2 = 0`.
   - `Papers.arxiv_2509_09385.extremalFunFour` (`Papers/arxiv_2509_09385/Extremals.lean`):
     - `Papers.arxiv_2509_09385.isAksentievClassU_extremalFunFour`
     - `Papers.arxiv_2509_09385.taylorCoeffZero_extremalFunFour_two` (`a_2(f_4) = 0`)
     - `Papers.arxiv_2509_09385.norm_taylorSymmToeplitzDet_three_two_extremalFunFour` (`= 1 / 4`)
   - `Papers.arxiv_2509_09385.not_forall_isAksentievClassU_taylorSymmToeplitzDet_three_two_le_three_div_sixteen`
     (`Papers/arxiv_2509_09385/ClassUBounds.lean`): formally refutes
     `∀ f, PaperLib.Complex.IsAksentievClassU f → Complex.taylorCoeffZero f 2 = 0 → ‖PaperLib.Complex.taylorSymmToeplitzDet f 3 2‖ ≤ 3 / 16`.

4. **Sharp amended Lean theorem** (proved under standard Lean axioms alone):
   - `Papers.arxiv_2509_09385.norm_taylorSymmToeplitzDet_three_two_le_of_two_eq_zero_of_isAksentievClassU`
     (`Papers/arxiv_2509_09385/ClassUBounds.lean`): proves
     `‖PaperLib.Complex.taylorSymmToeplitzDet f 3 2‖ ≤ 1 / 4` for every `f ∈ PaperLib.Complex.IsAksentievClassU`
     with `a_2(f) = 0`, sharp on `extremalFunFour`.

---

### Typographical and Arithmetic Notes

1. **Section 1 displayed $q \times q$ Hankel matrix (`MN_2025_3_v1.tex`, `arXiv:2509.09385v1`, lines 109–118)**:
   The bottom-right entry of the general $q \times q$ Hankel determinant display prints $a_{n+q-2}$
   instead of $a_{n+2q-2}$ (whereas `\eqref{e10}` at $q = 2, n = 2$ uses $H_{2,2}(f) = a_2 a_4 - a_3^2$
   with bottom-right entry $a_4 = a_{2+2\cdot 2-2}$). The formalization reuses
   `Complex.coeffHankelMatrix` and `Complex.taylorHankelDet` (`a_{n+i+j}` for `0 ≤ i, j < q`), and
   `Papers.arxiv_2509_09385.coeffHankelMatrix_two_two_koebeFun_bottomRight_ne` witnesses on
   `Complex.koebeFun` that the $(1, 1)$ entry equals $a_4 = 4 \neq 2 = a_{2+2-2}$.

2. **Lemma 2(b) and Theorem 1(v) proof arithmetic (`MN_2025_3_v1.tex`, `arXiv:2509.09385v1`, lines 218, 244, and 281–282)**:
   - Line 218 (Lemma 2(b)) prints $|H_{2,3}(f)| \le 1.4946575\ldots$, while the proof of Theorem 1(v)
     (line 282) uses $1.4846575\ldots$ (from the cited reference `[tartu]`, verified as
     `≤ 14846576 / 10000000` in `Papers.arxiv_2509_09385.norm_taylorHankelDet_two_three_le_of_isAksentievClassU`).
   - Line 282 computes $8 \cdot (25 + 1.4846575\ldots) = 211.4846575\ldots$, whereas
     $8 \cdot (25 + 1.4846575) = 211.87726$ (exceeding the stated Theorem 1(v) bound $211.8771\ldots$
     on line 244). The Theorem 1(v) statement $|T_{3,3}(f)| \le 211.8771$ remains valid because
     $|a_3| = |a_2^2 + c_1| \le 3$ prevents $|a_2| = 2$ from occurring simultaneously with the
     maximizing $c_1$; `Papers.arxiv_2509_09385.norm_taylorSymmToeplitzDet_three_three_le_of_isAksentievClassU`
     proves `‖PaperLib.Complex.taylorSymmToeplitzDet f 3 3‖ ≤ 2118771 / 10000` rigorously from this coupling.

3. **Theorem 3(i) proof rounding (`MN_2025_3_v1.tex`, `arXiv:2509.09385v1`, lines 142, 337, and 348)**:
   Line 348 computes $6 \cdot (13 + 1.3614\ldots) = 86.1684\ldots$ by truncating the Lemma 3(a)
   bound before multiplying by $6$; using the upper bound $1.3614356$ cited on line 142 gives
   $6 \cdot (13 + 1.3614356) = 86.1686136 > 86.1684$. The stated Theorem 3(i) bound
   $|T_{3,2}(f)| \le 86.1684$ on line 337 nevertheless holds unconditionally by coupling $|a_2|$ via
   the odd-lift area inequality, as proved in
   `Papers.arxiv_2509_09385.norm_taylorSymmToeplitzDet_three_two_le_of_isSchlicht`.

4. **Theorem 3(ii) and Theorem 4(ii) index typos (`MN_2025_3_v1.tex`, `arXiv:2509.09385v1`, lines 338 and 370)**:
   Line 338 (Theorem 3(ii)) prints $|T_{2,3}(f)| \le 239.1895\ldots$ and line 370 (Theorem 4(ii))
   prints $|T_{2,3}(f)| \le 7.3883\ldots$, while their proofs (lines 356 and 376) bound $|T_{3,3}(f)|$.
   Since $|T_{2,3}(f)| \le 25$ (Theorem A) and $|T_{2,3}(f)| \le 1$ when $a_2 = 0$, both the
   literal $T_{2,3}$ statements and the intended $T_{3,3}$ statements hold and are formalized in
   `Papers/arxiv_2509_09385/SchlichtBounds.lean`.

## Source & Attribution

- **Title**: *Symmetric Toeplitz determinants of some classes of univalent functions*
- **Authors**: Milutin Obradović and Nikola Tuneski
- **Copyright**: Copyright © 2025 Milutin Obradović and Nikola Tuneski (retained under CC BY 4.0)
- **Source**: [arXiv:2509.09385v1](https://arxiv.org/abs/2509.09385) (`arXiv:2509.09385v1`, `MN_2025_3_v1.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source paper and this derivative formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2509_09385/Defs.lean`, `Papers/arxiv_2509_09385/ClassULemmas.lean`, `Papers/arxiv_2509_09385/Extremals.lean`, `Papers/arxiv_2509_09385/SchlichtBounds.lean`, `Papers/arxiv_2509_09385/ClassUBounds.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint. Mathematical definitions, lemmas, and theorems have been translated into Lean 4, with one statement repair in Theorem 2(iv) (from `3/16` to the sharp bound `1/4`) documented in [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Lean library**: `Papers_arxiv_2509_09385` (`Papers/arxiv_2509_09385/*.lean`, namespace `Papers.arxiv_2509_09385`)
- **Covered sections**: Sections 1 and 2 of `MN_2025_3_v1.tex` (`arXiv:2509.09385v1`), including all definitions (on canonical `PaperLib.Complex.IsAksentievClassU`, `Complex.IsSchlicht`, `Complex.taylorHankelDet`, `PaperLib.Matrix.symmToeplitzSubmatrix`, and `PaperLib.Complex.taylorSymmToeplitzDet`), Theorem A, Lemmas 1–3, Theorems 1–4, all sharpness extremals ($f_1, f_2, f_3, f_4$), and the counterexample/repair for Theorem 2(iv).

## Refuted Key Results

- `Theorem 2(iv) (MN_2025_3_v1.tex:299, arXiv:2509.09385v1)`: asserts $|T_{3,2}(f)| \le \frac{3}{16}$ for $f \in \mathcal{U}$ with $a_2 = 0$. Formally refuted under standard Lean axioms in `Papers.arxiv_2509_09385.not_forall_isAksentievClassU_taylorSymmToeplitzDet_three_two_le_three_div_sixteen` (with standing-hypothesis non-vacuity witness `Papers.arxiv_2509_09385.exists_isAksentievClassU_taylorCoeffZero_two_eq_zero`, realized on `Papers.arxiv_2509_09385.extremalFunFour` where `‖taylorSymmToeplitzDet extremalFunFour 3 2‖ = 1 / 4 > 3 / 16`), and amended to `≤ 1 / 4` in `Papers.arxiv_2509_09385.norm_taylorSymmToeplitzDet_three_two_le_of_two_eq_zero_of_isAksentievClassU`. See [Formalization Notes](#formalization-notes). No subsequent lemma or theorem in `MN_2025_3_v1.tex` depends on the `3/16` bound; every definition, lemma, and theorem in Sections 1 and 2 is formalized in full.

---

## Mathematical Overview

1. **Determinant Expansions and Holomorphic Characterization of Class $\mathcal{U}$ ([`Defs.lean`](Papers/arxiv_2509_09385/Defs.lean))**:
   - Exposes `taylorHankelDet_two_two` and `taylorHankelDet_two_three` on canonical `Complex.taylorHankelDet`, bridges `PaperLib.Matrix.symmToeplitzSubmatrix` to `Matrix.toeplitz` (`symmToeplitzSubmatrix_taylorCoeffZero_eq_toeplitz`, `isToeplitz_symmToeplitzSubmatrix_taylorCoeffZero`), specializes `PaperLib.Complex.taylorSymmToeplitzDet` at `(2, 2)`, `(2, 3)`, `(3, 1)`, `(3, 2)`, and `(3, 3)` with the triangle bound `norm_taylorSymmToeplitzDet_three_le`, and records `coeffHankelMatrix_two_two_koebeFun_bottomRight_ne`.
   - Proves the Lemma 1 holomorphic characterization `isAksentievClassU_iff_exists_omega` / `isAksentievClassU_iff_exists_omega_div` and `norm_taylorCoeffZero_two_le_of_isAksentievClassU` on canonical `PaperLib.Complex.IsAksentievClassU` (reusing `PaperLib.Complex.IsAksentievClassU.isSchlicht`, `PaperLib.Complex.isAksentievClassU_iff_punctured`, and `PaperLib.Complex.isAksentievClassU_koebe` from `PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses`).
2. **Lemma 1 Coefficient Bounds and Lemma 2 Hankel Bounds ([`ClassULemmas.lean`](Papers/arxiv_2509_09385/ClassULemmas.lean))**:
   - Proves exact `\eqref{eq-3}` formulas (`taylorCoeffZero_{three,four,five}_eq_of_dslope_inv_eq`, `taylorCoeffZero_three_four_five_eq_of_div_eq`), Schur-type derivative coefficient inequalities `\eqref{eq-5}` (`norm_taylorCoeffZero_{one,two,three}_le_of_norm_deriv_le`, via `PaperLib.Complex.schwarzPick_norm_deriv_zero_le_one_sub_sq` and `PaperLib.Complex.carlson_norm_taylorCoeffZero_two_le`), and the bundled `exists_omega_coeff_bounds_of_isAksentievClassU`.
   - Proves Lemma 2(a) (`|H_{2,2}(f)| ≤ 1`), Lemma 2(c) (`|H_{2,3}(f)| ≤ 1` when `a_2 = 0`), and conditional Lemma 2(b) under `‖a_3‖ ≤ 3` (`≤ 1.4846576`).
3. **Extremals $f_1, f_2, f_3, f_4$ ([`Extremals.lean`](Papers/arxiv_2509_09385/Extremals.lean))**:
   - Places `Complex.rotatedKoebeFun` in `PaperLib.Complex.IsAksentievClassU` (complementing `PaperLib.Complex.isAksentievClassU_koebe`, and verifying sharpness of Lemma 2(a) on `koebeFun`), constructs `rotatedOddKoebeFun u` (verifying sharpness of Lemma 2(c) on `rotatedOddKoebeFun 1`), and evaluates `extremalFunOne` ($f_1$), `extremalFunTwo` ($f_2$), and `extremalFunThree` ($f_3$).
   - Constructs `omegaFour` (with integral identity `omegaFour_eq_integral`) and `extremalFunFour` ($f_4$, with `div_extremalFunFour_eq_integral`), verifying `IsAksentievClassU extremalFunFour`, `a_2 = 0`, and `‖taylorSymmToeplitzDet extremalFunFour 3 2‖ = 1 / 4`.
4. **Class $\mathcal{S}$ Bounds, Theorem A, Theorems 3–4, and Unconditional Lemma 2(b) ([`SchlichtBounds.lean`](Papers/arxiv_2509_09385/SchlichtBounds.lean))**:
   - Proves unconditional Lemma 2(b), Lemma 3 (`norm_taylorHankelDet_*_of_isSchlicht`) under standard Lean axioms via Gronwall area inequalities in `PaperLib.Analysis.UnivalentFunctions.SchlichtCoefficients`, Theorem A (`|T_{2,2}| ≤ 13`, `|T_{2,3}| ≤ 25`, `|T_{3,1}| ≤ 24`, sharp via `exists_isSchlicht_sharp_theorem_A`), Theorem 3 (`|T_{3,2}| ≤ 86.1684`, literal `|T_{2,3}| ≤ 239.1895`, intended `|T_{3,3}| ≤ 224 ≤ 239.1895`), and Theorem 4 under standard Lean axioms (`|T_{3,2}| ≤ 4/3`, literal `|T_{2,3}| ≤ 1 ≤ 7.3883`, intended `|T_{3,3}| ≤ 7.3883`).
5. **Class $\mathcal{U}$ Bounds, Theorems 1–2, and Note 1 Counterexample/Repair ([`ClassUBounds.lean`](Papers/arxiv_2509_09385/ClassUBounds.lean))**:
   - Proves Theorem 1 (`|T_{2,2}| ≤ 13`, `|T_{2,3}| ≤ 25`, `|T_{3,1}| ≤ 24`, `|T_{3,2}| ≤ 84`, `|T_{3,3}| ≤ 211.8771`, sharp via `exists_isAksentievClassU_sharp_theorem_one`).
   - Proves Theorem 2 under standard Lean axioms (`|T_{2,2}| ≤ 1`, `|T_{2,3}| ≤ 1`, `|T_{3,1}| ≤ 2`, sharp repaired `|T_{3,2}| ≤ 1/4`, `|T_{3,3}| ≤ 9/2`, sharp via `exists_isAksentievClassU_two_eq_zero_sharp_theorem_two`) and provides a formal counterexample to `|T_{3,2}(f)| ≤ 3/16` in `not_forall_isAksentievClassU_taylorSymmToeplitzDet_three_two_le_three_div_sixteen`.

---

## Source-to-Lean Correspondence

All paper declarations live in `namespace Papers.arxiv_2509_09385`.

| Source Item (`MN_2025_3_v1.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, $\mathcal{A}, \mathcal{S}$ (`\eqref{e1}`, lines 100–104) | `PaperLib` | `Complex.IsNormalizedAnalytic`, `Complex.IsSchlicht`, `Complex.taylorCoeffZero` |
| Sec. 1, $H_{q,n}$ & `\eqref{e10}` (lines 108–136) | `Defs.lean` | `Complex.coeffHankelMatrix`, `Complex.taylorHankelDet`, `taylorHankelDet_two_two`, `taylorHankelDet_two_three`, `coeffHankelMatrix_two_two_koebeFun_bottomRight_ne` |
| Sec. 1, $T_{q,n}$ & `\eqref{e3}` (lines 147–167) | `PaperLib`, `Defs.lean` | `PaperLib.Matrix.symmToeplitzSubmatrix`, `PaperLib.Complex.taylorSymmToeplitzDet`, `taylorSymmToeplitzDet_{two_two,two_three,three_one,three_two,three_three}`, `norm_taylorSymmToeplitzDet_three_le` |
| Sec. 1, Theorem A (lines 176–180) | `SchlichtBounds.lean`, `Extremals.lean` | `norm_taylorSymmToeplitzDet_{two_two,two_three,three_one}_le_of_isSchlicht`, `extremalFunOne`, `exists_isSchlicht_sharp_theorem_A` |
| Sec. 1, class $\mathcal{U} \subset \mathcal{S}$ (lines 188–190) | `PaperLib` | `PaperLib.Complex.IsAksentievClassU`, `PaperLib.Complex.isAksentievClassU_iff_punctured`, `PaperLib.Complex.IsAksentievClassU.isSchlicht` |
| Sec. 1, Lemma 1 (`\label{lem-1}`, `\eqref{star}`, `\eqref{eq-3}`, `\eqref{eq-5}`, lines 196–209) | `Defs.lean`, `ClassULemmas.lean` | `isAksentievClassU_iff_exists_omega`, `isAksentievClassU_iff_exists_omega_div`, `taylorCoeffZero_{three,four,five}_eq_of_dslope_inv_eq`, `taylorCoeffZero_three_four_five_eq_of_div_eq`, `norm_taylorCoeffZero_{one,two,three}_le_of_norm_deriv_le`, `exists_omega_coeff_bounds_of_isAksentievClassU` |
| Sec. 1, Lemma 2 (`\label{lem-2}`, lines 214–222) | `ClassULemmas.lean`, `Extremals.lean`, `SchlichtBounds.lean` | `norm_taylorHankelDet_two_two_le_of_isAksentievClassU`, `norm_taylorHankelDet_two_three_le_of_isAksentievClassU`, `norm_taylorHankelDet_two_three_le_paper_of_isAksentievClassU`, `norm_taylorHankelDet_two_three_le_of_two_eq_zero_of_isAksentievClassU`, `norm_taylorHankelDet_two_two_koebeFun`, `norm_taylorHankelDet_two_three_rotatedOddKoebeFun_one`, `exists_isAksentievClassU_norm_taylorHankelDet_two_two_eq`, `exists_isAksentievClassU_two_eq_zero_norm_taylorHankelDet_two_three_eq` |
| Sec. 1, Lemma 3 (`\label{lem-3}`, lines 224–231) | `SchlichtBounds.lean` | `norm_taylorHankelDet_two_two_le_of_isSchlicht`, `norm_taylorHankelDet_two_three_le_three_of_isSchlicht`, `norm_taylorHankelDet_two_three_le_of_isSchlicht`, `norm_taylorHankelDet_two_three_le_two_of_two_eq_zero_of_isSchlicht`, `norm_taylorHankelDet_two_three_le_of_two_eq_zero_of_isSchlicht` |
| Sec. 2, Theorem 1 (`\label{th-1}`, lines 237–291) | `ClassUBounds.lean`, `Extremals.lean` | `norm_taylorSymmToeplitzDet_{two_two,two_three,three_one,three_two,three_three}_le_of_isAksentievClassU`, `norm_taylorSymmToeplitzDet_*_extremalFunOne`, `exists_isAksentievClassU_sharp_theorem_one` |
| Sec. 2, Theorem 2 (lines 293–331) | `Extremals.lean`, `ClassUBounds.lean` | `norm_taylorSymmToeplitzDet_*_le_of_two_eq_zero_of_isAksentievClassU`, `extremalFunTwo`, `extremalFunThree`, `extremalFunFour`, `omegaFour_eq_integral`, `div_extremalFunFour_eq_integral`, `exists_isAksentievClassU_taylorCoeffZero_two_eq_zero`, `not_forall_isAksentievClassU_taylorSymmToeplitzDet_three_two_le_three_div_sixteen`, `exists_isAksentievClassU_two_eq_zero_sharp_theorem_two` |
| Sec. 2, Theorem 3 (`\label{th-3}`, lines 334–362) | `SchlichtBounds.lean` | `norm_taylorSymmToeplitzDet_three_two_le_of_isSchlicht`, `norm_taylorSymmToeplitzDet_two_three_le_paper_of_isSchlicht`, `norm_taylorSymmToeplitzDet_three_three_le_of_isSchlicht` |
| Sec. 2, Theorem 4 (lines 366–377) | `SchlichtBounds.lean` | `norm_taylorSymmToeplitzDet_three_two_le_of_two_eq_zero_of_isSchlicht`, `norm_taylorSymmToeplitzDet_two_three_le_paper_of_two_eq_zero_of_isSchlicht`, `norm_taylorSymmToeplitzDet_three_three_le_of_two_eq_zero_of_isSchlicht` |

---
