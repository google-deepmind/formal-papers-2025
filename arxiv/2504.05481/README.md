# Formalization of arXiv:2504.05481 — *Describing the Numerical Range and $C$-Numerical Range of Matrices via Their Unitary Orbits and the Joukowsky Transform*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Ryan O'Loughlin, *Describing the Numerical Range and $C$-Numerical Range of Matrices via Their Unitary Orbits and the Joukowsky Transform* ([arXiv:2504.05481](https://arxiv.org/abs/2504.05481))
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv_2504_05481.lean` (`Papers.arxiv_2504_05481`)
- **Verification**: Builds cleanly with `0` `sorry`s and depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All differences from the source statements discovered in `main.tex`
(*Describing the Numerical Range and $C$-Numerical Range of Matrices via Their Unitary Orbits and
the Joukowsky Transform*, Ryan O'Loughlin) are documented below using the compiled LaTeX counters
of `main.tex`: (1) exact source location, (2) mathematical explanation of the counterexample,
(3) compiling Lean 4 disproof satisfying all original hypotheses, and (4) sharp amended
theorem(s). All paper declarations live inside `namespace Papers.arxiv_2504_05481`.

---

### 1. Extraneous factor of $1/2$ in Theorem 0.7(b) and Examples 0.8–0.9 (lines 476, 547, 566, 746, 756)

1. **Source location**: `main.tex`, Theorem 0.7(b) (line 476), proof equations on lines 547 and 566, Example 0.8 (line 746), and Example 0.9 (line 756).
2. **Counterexample explanation**:
   - Theorem 0.7(b) assumes that $\begin{pmatrix} 0 & a_{12} \\ a_{21} & 0 \end{pmatrix}$ and $\begin{pmatrix} 0 & a_{13} \\ a_{31} & 0 \end{pmatrix}$ have numerical-range boundaries $E_1^{\mathrm{rot}} = \{e^{i\alpha}(X_1\cos t + i Y_1\sin t)\}$ and $E_2^{\mathrm{rot}} = \{e^{i\beta}(X_2\cos s + i Y_2\sin s)\}$ ($X_1, Y_1, X_2, Y_2 \ge 0$, $\alpha, \beta \in [0, 2\pi]$), and asserts that for $M = \begin{pmatrix} 0 & a_{12} & a_{13} \\ a_{21} & 0 & 0 \\ a_{31} & 0 & 0 \end{pmatrix}$ the boundary of $W(M)$ is parametrised by $t \mapsto \frac{e^{i\gamma}}{2}(\sqrt{\lambda_1}\cos t + i\sqrt{\lambda_2}\sin t)$.
   - By the preceding $2 \times 2$ section (line 327), $\partial W\begin{pmatrix} 0 & a_{1k} \\ a_{k1} & 0 \end{pmatrix} = \frac{1}{2}\mathrm{ran}\, J_{a_{1k}, a_{k1}}$, so $\mathrm{ran}\, J_{a_{1k}, a_{k1}} = 2 E_k^{\mathrm{rot}}$. Substituting this into Theorem 0.7(a) yields
     $$W(M) = \left\{\sin(2\theta_1)\big(\cos\theta_2\, E_1^{\mathrm{rot}} + \sin\theta_2\, E_2^{\mathrm{rot}}\big) : \theta_1, \theta_2 \in \left[0, \frac{\pi}{2}\right]\right\}$$
     rather than the halved formula on line 547 with prefactor $\frac{\sin(2\theta_1)}{2}$. Consequently $h_{W(M)}(\varphi) = \sqrt{h_{E_1^{\mathrm{rot}}}(\varphi)^2 + h_{E_2^{\mathrm{rot}}}(\varphi)^2}$ (without the $\frac{1}{2}$ prefactor on line 566), and the boundary of $W(M)$ is $t \mapsto e^{i\gamma}(\sqrt{\lambda_1}\cos t + i\sqrt{\lambda_2}\sin t)$ (without the $\frac{1}{2}$ prefactor).
   - **Concrete counterexamples**:
     - On Example 0.8's matrix $M = \begin{pmatrix} 0 & 2 & 0 \\ 0 & 0 & 0 \\ 2 & 0 & 0 \end{pmatrix}$ ($X_1 = Y_1 = X_2 = Y_2 = 1$, $\alpha = \beta = 0$), $\lambda_1 = \lambda_2 = 2$ and $\gamma = 0$. The unit vector $h = (1/\sqrt{2}, 1/2, 1/2)^T$ gives $\langle h, M h \rangle = \sqrt{2} \in W(M)$, giving a counterexample to the halved disk of radius $\sqrt{2}/2$ claimed on line 746.
     - On Example 0.9's matrix $M = \begin{pmatrix} 0 & 8 & 2i \\ 4 & 0 & 0 \\ 4i & 0 & 0 \end{pmatrix}$ ($X_1 = 6, Y_1 = 2, \alpha = 0$, $X_2 = 3, Y_2 = 1, \beta = \pi/2$), $\lambda_1 = 37, \lambda_2 = 13, \gamma = 0$. Even the embedded unit vector $(1/\sqrt{2}, 1/\sqrt{2}, 0)^T$ yields $6 \in W(M)$, exceeding the halved major semi-axis $\sqrt{37}/2 \approx 3.041$; the true semi-axes are $\sqrt{37}$ and $\sqrt{13}$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2504_05481/ThreeByThree.lean`):
   - `Papers.arxiv_2504_05481.Matrix.exists_counterexample_halved_ellipse_fin_three` (verifies all original hypotheses of Theorem 0.7(b) on `zeroDiagThree 2 0 0 0 2 0` and disproves both the halved `ellipseSet` and halved `frontier = ellipseBoundary` conclusions)
   - `Papers.arxiv_2504_05481.Matrix.numericalRange_zeroDiagThree_two_zero_zero_zero_two_zero_ne_halved`
   - `Papers.arxiv_2504_05481.Matrix.numericalRange_zeroDiagThree_eight_two_I_four_four_I_ne_halved`.
4. **Sharp amended theorems** (`Papers/arxiv_2504_05481/ThreeByThree.lean`):
   - `Papers.arxiv_2504_05481.Matrix.numericalRange_fin_three_eq_ellipseSet`
   - `Papers.arxiv_2504_05481.Matrix.frontier_numericalRange_fin_three_eq_ellipseBoundary`
   - `Papers.arxiv_2504_05481.Matrix.numericalRange_zeroDiagThree_eq_ellipseSet`
   - `Papers.arxiv_2504_05481.Matrix.frontier_numericalRange_zeroDiagThree_eq_ellipseBoundary`
   - `Papers.arxiv_2504_05481.Matrix.numericalRange_zeroDiagThree_two_zero_zero_zero_two_zero` and `Papers.arxiv_2504_05481.Matrix.frontier_numericalRange_zeroDiagThree_two_zero_zero_zero_two_zero`
   - `Papers.arxiv_2504_05481.Matrix.numericalRange_zeroDiagThree_eight_two_I_four_four_I` and `Papers.arxiv_2504_05481.Matrix.frontier_numericalRange_zeroDiagThree_eight_two_I_four_four_I`.

---

### 2. Missing division by $2$ in $K_1^2$ and $K_2^2$ in Theorem 1.7 / Eq. (1.14) (lines 1003–1014 and 1076)

1. **Source location**: `main.tex`, Theorem 1.7 / Eq. (1.14) (lines 1002–1014) and proof line 1076.
2. **Counterexample explanation**:
   - In the proof of Theorem 1.7, $W_{C_0}(A_0) = \mathrm{conv}(\mathrm{ran}\, J_{c_1 c_2, b_1 b_2})$ has semi-axes $K_1 = b_1 b_2 + c_1 c_2$ and $K_2 = |c_1 c_2 - b_1 b_2| = b_1 b_2 - c_1 c_2$. The preceding proof equations correctly establish
     $$K_1^2 + K_2^2 = \|A_0\|_{HS}^2 \|C_0\|_{HS}^2 + \sqrt{\|A_0\|_{HS}^4 - 4(\det A_0)^2}\sqrt{\|C_0\|_{HS}^4 - 4(\det C_0)^2}, \qquad K_1^2 - K_2^2 = 4\det(A_0)\det(C_0).$$
   - Adding and subtracting these two identities yields $2 K_1^2$ and $2 K_2^2$, not $K_1^2$ and $K_2^2$. Line 1076 omits dividing by $2$, inflating $K_1$ and $K_2$ in lines 1004–1014 by a factor of $\sqrt{2}$.
   - **Concrete counterexample**: For $C = E_{12} = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ and $A = E_{21} = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$, $\mathrm{tr}(A) = \mathrm{tr}(C) = 0$, $\det(A_0) = \det(C_0) = 0$, and $\|A_0\|_{HS}^2 = \|C_0\|_{HS}^2 = 1$. The true $C$-numerical range is the closed unit disk $\{z \in \mathbb{C} : |z| \le 1\}$ (`K₁² = K₂² = 1`), whereas the unhalved formulas in lines 1004–1014 give $K_1^2 = K_2^2 = 1 + 1 = 2$ (disk of radius $\sqrt{2}$).
3. **Compiling Lean counterexample** (`Papers/arxiv_2504_05481/CNumericalRange.lean`):
   - `Papers.arxiv_2504_05481.Matrix.exists_counterexample_unhalved_cNumericalRange_fin_two` (counterexample to both the unhalved `ellipseSet` and unhalved `frontier = ellipseBoundary` conclusions on `A = Matrix.single 1 0 1` and `C = Matrix.single 0 1 1`).
4. **Sharp amended theorems** (`Papers/arxiv_2504_05481/CNumericalRange.lean`):
   - `Papers.arxiv_2504_05481.Matrix.cNumericalRange_fin_two_eq_ellipseSet`
   - `Papers.arxiv_2504_05481.Matrix.frontier_cNumericalRange_fin_two_eq_ellipseBoundary`.

---

### Minor Expository / Proof-Line Slips (No Hypothesis or Theorem Repair Needed)

- **Eq. (0.1) (line 244)**: Pointwise for $a, b, t \in \mathbb{R}$, $J_{a,b}(e^{it}) = (a + b)\cos t + i(a - b)\sin t$ (`Papers.arxiv_2504_05481.Complex.weightedJoukowsky_ofReal_exp_mul_I`), whereas its range over $t \in [0, 2\pi]$ equals $\{(a + b)\cos t + i|a - b|\sin t : t \in [0, 2\pi]\}$ (`Papers.arxiv_2504_05481.Complex.image_weightedJoukowsky_ofReal_exp_Icc`).
- **Theorem 0.1(b) (line 264)**: Prose writes "trace inequalities" for the seven Sibirskii trace equalities (and similarly in Remark 1.6, line 972).
- **Proof of Corollary 1.5 (line 966)**: Writes $W(A_0) = e^{i\theta} W(A) - e^{i\theta}\mathrm{tr}(A)$ in place of $e^{i\theta} W(A) - e^{i\theta}\frac{\mathrm{tr}(A)}{2}$ (`Papers.arxiv_2504_05481.Matrix.eq_exp_neg_smul_spechtNormalizedTwo_add`); the statement of Corollary 1.5 itself is exact as written.
- **Proof of Theorem 1.7 (line 1025)**: Displays $-e^{i(\phi_1 + \phi_2)}\sin(\theta)$ instead of $-e^{i(\phi_1 + \phi_2)}\cos(\theta)$ in the $(2, 2)$-entry of the $2 \times 2$ unitary matrix parameterization.

## Source & Attribution

- **Title**: *Describing the Numerical Range and $C$-Numerical Range of Matrices via Their Unitary Orbits and the Joukowsky Transform*
- **Author(s)**: Ryan O'Loughlin
- **Copyright**: Copyright © 2025 Ryan O'Loughlin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.05481 (`arXiv:2504.05481v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Layer 3 `PaperLib` Foundations Added

1. **`PaperLib/Analysis/Matrix/SibirskiiThree.lean`** (`PaperLib/Analysis/UnitarySimilarity`):
   - Polarized multilinear $3 \times 3$ Cayley–Hamilton identity over any commutative ring (`Matrix.multilinearCayleyHamilton_fin_three`, `Matrix.cayleyHamilton_fin_three`).
   - Sibirskii's minimal seven-trace criterion (1968) characterizing unitary similarity of $3 \times 3$ complex matrices (`Matrix.exists_mem_unitaryGroup_conj_eq_fin_three_iff`, `Matrix.exists_mem_unitaryGroup_conjTranspose_mul_mul_eq_fin_three_iff`), together with positive and six-trace sharpness witnesses.
2. **`PaperLib/Analysis/Matrix/CNumericalRange.lean`** (`PaperLib/Analysis/MatrixCNumericalRange`):
   - Unitary orbit `Matrix.unitaryOrbit`, Goldberg–Straus $C$-numerical range `Matrix.cNumericalRange`, compactness, symmetry, bi-unitary invariance, and affine covariance.
   - Horn–Johnson equal-diagonal unitary reduction (`Matrix.exists_mem_unitaryOrbit_diag_eq_trace_div`, `Matrix.exists_mem_unitaryOrbit_diag_eq_zero_iff_trace_eq_zero`) and unitary single-row reduction for rank-at-most-$1$ matrices (`Matrix.exists_mem_unitaryOrbit_eq_zero_of_ne_of_rank_le_one`).

## Source-to-Lean Correspondence

All paper declarations below live under `namespace Papers.arxiv_2504_05481` (e.g., `Complex.weightedJoukowsky` denotes `Papers.arxiv_2504_05481.Complex.weightedJoukowsky` and `Matrix.offDiagTwo` denotes `Papers.arxiv_2504_05481.Matrix.offDiagTwo`). Theorem and equation numbers follow the compiled LaTeX counters of `main.tex`.

| Paper Item (`main.tex`) | Module | Key Declarations (in `Papers.arxiv_2504_05481`) |
|:--- |:--- |:--- |
| Eq. (0.1) & ellipses (lines 234–245) | `Defs.lean` | `Complex.weightedJoukowsky`, `Complex.weightedJoukowsky_ofReal_exp_mul_I`, `Complex.image_weightedJoukowsky_ofReal_exp_Icc`, `Complex.image_weightedJoukowsky_sphere_one`, `Complex.ellipseCurve`, `Complex.ellipseBoundary`, `Complex.ellipseSet`, `Complex.frontier_ellipseSet` |
| Theorem 0.1 (Specht's Theorem, lines 261–269) | `Defs.lean` | `Matrix.mem_unitaryOrbit_fin_two_iff`, `Matrix.mem_unitaryOrbit_fin_three_iff` |
| Theorem 0.2 (Elliptical Range via Joukowsky, lines 283–331) | `Defs.lean`, `JoukowskyTwo.lean` | `Matrix.tracelessPhaseAngle`, `Matrix.phaseNormalizedTwo`, `Matrix.phase_normalized_fin_two_spec`, `Matrix.numericalRange_offDiagTwo_eq_iUnion`, `Matrix.numericalRange_offDiagTwo`, `Matrix.numericalRange_fin_two_eq_ellipseSet`, `Matrix.frontier_numericalRange_fin_two_eq_ellipseBoundary` |
| Corollary 0.3 (lines 334–336) | `JoukowskyTwo.lean` | `Complex.image_weightedJoukowsky_eq_ellipseBoundary`, `Complex.image_weightedJoukowsky_eq_frontier_ellipseSet` |
| Question 0.4 & Example 0.5 (lines 340–363) | `JoukowskyTwo.lean` | `Matrix.joukowskyUnitVec`, `Matrix.exists_angles_joukowskyUnitVec_of_mem_numericalRange_offDiagTwo`, `Matrix.exists_unit_inner_eq_of_mem_numericalRange_fin_two`, `Matrix.numericalRange_offDiagTwo_eight_four`, `Matrix.one_add_I_mem_radial_frontier_offDiagTwo_eight_four`, `Matrix.inner_offDiagTwo_eight_four_eq_one_add_I`, `Matrix.exists_angles_offDiagTwo_eight_four_one_add_I` |
| Zero-diagonal reduction & Lemma 0.6 (lines 369–430) | `Defs.lean`, `ThreeByThree.lean` | `Matrix.zeroDiagThree`, `Matrix.exists_zero_diag_mem_unitaryOrbit_sub_trace_div_three`, `Complex.planarSupportFun`, `Complex.eq_of_planarSupportFun_eq`, `Complex.planarSupportFun_ellipseSet_pos` |
| Theorem 0.7(a) (lines 436–456) | `ThreeByThree.lean` | `Matrix.numericalRange_fin_three_of_diag_eq_zero`, `Matrix.numericalRange_zeroDiagThree` |
| Theorem 0.7(b) (lines 460–488) | `ThreeByThree.lean` | `Complex.combinedEllipseAngle`, `Complex.combinedEllipseEigPlus`, `Complex.combinedEllipseEigMinus`, `Matrix.exists_counterexample_halved_ellipse_fin_three` (Note 1 disproof), `Matrix.numericalRange_fin_three_eq_ellipseSet`, `Matrix.frontier_numericalRange_fin_three_eq_ellipseBoundary` |
| Block-diagonal obstruction & Examples 0.8–0.9 (lines 705–758) | `ThreeByThree.lean` | `Matrix.blockDiagTwoOne`, `Matrix.numericalRange_blockDiagTwoOne`, `Matrix.det_conjTranspose_mul_sub_eq_zero_of_mem_unitaryOrbit_blockDiagTwoOne`, `Matrix.conjTranspose_mul_sub_zeroDiagThree`, `Matrix.exists_zeroDiagThree_notMem_unitaryOrbit_blockDiagTwoOne`, `Matrix.numericalRange_zeroDiagThree_two_zero_zero_zero_two_zero`, `Matrix.numericalRange_zeroDiagThree_eight_two_I_four_four_I` |
| Lemma 1.1 & Theorem 1.2 (lines 816–894) | `SpechtElliptical.lean` | `Matrix.matTwo`, `Matrix.mem_numericalRange_fin_two_iff_exists_matTwo`, `Matrix.numericalRange_fin_two_eq_specht_locus`, `Matrix.numericalRange_eq_foci_locus_of_trace_eq_zero` |
| Lemma 1.3, Remark 1.4, Corollary 1.5 & Remark 1.6 (lines 901–974) | `SpechtElliptical.lean` | `Matrix.neg_mem_numericalRange_iff_of_trace_eq_zero`, `Matrix.frontier_numericalRange_eq_ellipseBoundary_iff_sq_image`, `Complex.foci_locus_eq_ellipseSet`, `Matrix.spechtPhaseAngle`, `Matrix.spechtNormalizedTwo`, `Matrix.numericalRange_fin_two_eq_ellipseSet_via_specht`, `Matrix.frontier_numericalRange_fin_two_eq_ellipseBoundary_via_specht`, `Matrix.mem_numericalRange_fin_three_iff_exists_sibirskii_traces` |
| Theorem 1.7 / Eq. (1.14) (lines 997–1084) | `CNumericalRange.lean` | `Matrix.cNumericalRange_offDiagTwo_ofReal_eq_ellipseSet`, `Matrix.cNumericalAxisSqPlus`, `Matrix.cNumericalAxisSqMinus`, `Matrix.exists_counterexample_unhalved_cNumericalRange_fin_two` (Note 2 disproof), `Matrix.cNumericalRange_fin_two_eq_ellipseSet`, `Matrix.frontier_cNumericalRange_fin_two_eq_ellipseBoundary`, `Matrix.convex_cNumericalRange_fin_two` |
| Theorem 1.8 & Corollary 1.9 (lines 1109–1213) | `CNumericalRange.lean` | `Matrix.cNumericalRange_eq_sphere_of_eq_zero_of_ne`, `Matrix.cNumericalRange_eq_union_disks_of_eq_zero_of_ne`, `Matrix.cNumericalRange_fin_add_three_eq_union_disks`, `Matrix.cNumericalRange_eq_of_row_norm_sq_eq`, `Matrix.cNumericalRange_fin_add_three_eq_of_row_norm_sq_eq`, `Matrix.exists_distinct_row_matrices_cNumericalRange_eq_fin_three` |

## Module Breakdown

| Module | Description |
|:--- |:--- |
| `Papers/arxiv_2504_05481.lean` | Root umbrella importing all five paper modules |
| `Papers/arxiv_2504_05481/Defs.lean` | Weighted Joukowsky transform, planar ellipses, support functions, Specht criteria, phase normalization |
| `Papers/arxiv_2504_05481/JoukowskyTwo.lean` | Elliptical Range Theorem via Joukowsky transforms and $2 \times 2$ inverse numerical range |
| `Papers/arxiv_2504_05481/ThreeByThree.lean` | $3 \times 3$ zero-diagonal Joukowsky description, elliptical subspace, obstruction, and worked examples |
| `Papers/arxiv_2504_05481/SpechtElliptical.lean` | Elliptical Range Theorem via Specht's Theorem and $3 \times 3$ seven-trace characterization |
| `Papers/arxiv_2504_05481/CNumericalRange.lean` | Explicit $2 \times 2$ and rank-one / single-row $C$-numerical range descriptions |
| `PaperLib/Analysis/Matrix/SibirskiiThree.lean` | Multilinear $3 \times 3$ Cayley–Hamilton identity and Sibirskii's seven-trace criterion |
| `PaperLib/Analysis/Matrix/CNumericalRange.lean` | Unitary orbits, $C$-numerical ranges, equal-diagonal and single-row unitary reductions |
