# Cowen-Douglas Operators on Quaternionic Hilbert Spaces (`arXiv:2510.19523`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line references below refer to the compiled LaTeX source
`sn-article.tex` of Xiaoqi Feng, Bingzhe Hou, and Kui Ji,
*"Cowen-Douglas operators on quaternionic Hilbert spaces"* (`arXiv:2510.19523v1`, submitted
2025-10-22, updated 2025-10-23).

### Note

#### 1. Proposition 3.15, Part 2 (`sn-article.tex`, lines 994–1005 and 1029–1037)

- **Source statement**: For a backward unilateral weighted shift $T \in L_r(\mathcal{H}_q)$ with
  bounded positive weights $\{w_n\}_{n=1}^\infty$, the first part of Proposition 3.15 states
  correctly that the $S$-point spectral radius is
  $r_{sp}(T) = \liminf_{n \to \infty} (w_1 w_2 \cdots w_n)^{1/n}$. The second part asserts that if
  $r_{sp}(T) > 0$, then $T \in B_2^s(\Omega)$ for
  $\Omega = \{s \in \mathbb{H} \setminus \mathbb{R} \mid |s| < r_{sp}(T)\}$.
- **Note**: In the proof (line 1029), surjectivity of
  $Q_s(T) = T^2 - 2\mathrm{Re}(s) T + |s|^2$ is asserted for all $|s| < r_{sp}(T)$. However,
  $r_{sp}(T) > 0$ controls only initial products $w_1 \cdots w_n$ and does not control arbitrarily
  long late blocks of small weights; consequently, $(T_{\mathbb{C}} - z I)$ (and hence $Q_s(T)$)
  need not be surjective for $|s| < r_{sp}(T)$.
- **Formalized counterexample**: In `Papers/arxiv_2510_19523/WeightedShift.lean`,
  `Papers.arxiv_2510_19523.exists_backwardWeightedShift_not_isQuatCowenDouglas_of_sPointSpectralRadius`
  exhibits the bounded positive weight sequence (`prop314CounterexampleWeight`) given by
  $w_n = 1/2$ when $4^k \le n < 4^k + k$ for some $k \ge 1$ and $w_n = 1$ otherwise. For this
  operator $T$:
  1. $r_{sp}(T) = 1 > 0$ (`sPointSpectralRadius_prop314Counterexample`), because the number of
     weight-$1/2$ indices below $n$ is $O((\log n)^2)$, so $(w_1 \cdots w_n)^{1/n} \to 1$.
  2. At $s = \mathbf{i}/2 \in \Omega$ (where $|s| = 1/2 < 1 = r_{sp}(T)$), the operator
     $T_{\mathbb{C}} - (\mathbf{i}/2) I$ is not bounded below on its adjoint (tested on
     approximate eigenvectors supported on the blocks $[4^k, 4^k + k)$), so $Q_{\mathbf{i}/2}(T)$
     is not surjective and $T \notin B_2^s(\Omega)$.
- **Formalization**: Replacing $r_{sp}(T)$ with the lower shift radius
  $$r_{\mathrm{low}}(w) := \sup_{N \ge 1} \inf_{k \ge 0} \Bigl(\prod_{j=0}^{N-1} w_{k+j}\Bigr)^{1/N}$$
  (`Papers.arxiv_2510_19523.lowerShiftRadius`), we prove
  $r_{\mathrm{low}}(w) \le r_{sp}(T)$ (`lowerShiftRadius_le_sPointSpectralRadius`), and whenever
  $r_{\mathrm{low}}(w) > 0$, we prove $T \in B_2^s(\{s \in \mathbb{H} \setminus \mathbb{R} \mid
  |s| < r_{\mathrm{low}}(w)\})$ (`backwardWeightedShift_isQuatCowenDouglas_lowerRadius`). In
  particular, for the standard backward unilateral shift ($w_n \equiv 1$), $r_{\mathrm{low}} = 1$
  and `standardBackwardShift_isQuatCowenDouglas` recovers $S^* \in B_2^s(\{s \in \mathbb{H}
  \setminus \mathbb{R} \mid |s| < 1\})$.

### Minor Proof-Text and Notational Discrepancies

The following slips occur in intermediate proof expressions or display formulas and do not affect
the truth of the corresponding theorem statements; all formalized statements and proofs use the
corrected expressions.

1. **Lemma 3.11 proof (`sn-article.tex`, lines 868 and 877)**: Line 868 prints
   $(\omega - \overline{\omega})^k$ in place of $(\omega_0 - \overline{\omega}_0)^{k-1}$, and
   line 877 prints $\dim \ker(T^2 - 2\mathrm{Re}(\omega_0)T + |\omega_0|^2) = nk$ without the
   exponent $k$ on the quadratic pencil. Formalized in `CowenDouglas.lean`
   (`RightHolomorphicFrame.linearIndependent_iteratedRightHolomDeriv`,
   `IsQuatCowenDouglasRed.rank_ker_sQuadraticPencil_pow`).
2. **Example 3.16 proof (`sn-article.tex`, line 1079)**: The eigenvector
   $\boldsymbol{v}_3$ omits the left factor $\mathbf{j}$; the actual right $\omega$-eigenvector is
   $n \mapsto \mathbf{j}(\omega + i/2)^n$. Formalized in `WeightedShift.lean`
   (`shiftedStandardBackwardShift_isQuatCowenDouglasRed_two`).
3. **Theorem 4.3 proof (`sn-article.tex`, lines 1172 and 1216)**: Equation (4.1) on
   line 1172 prints $\langle \widetilde{\gamma_i}^{(m)}, \widetilde{\gamma_i}^{(k)}
   \rangle_{\mathbb{H}}$ instead of $\langle \widetilde{\gamma_i}^{(m)},
   \widetilde{\gamma_j}^{(k)} \rangle_{\mathbb{H}}$, and line 1216 omits the evaluation point
   $(\omega_0)$ on the right-hand side of $U \gamma_i^{(m)}(\omega_0) =
   \widetilde{\gamma_i}^{(m)}(\omega_0)$. Formalized in `Rigidity.lean` (`rigidity_theorem`,
   without requiring a global frame over $\Delta$).
4. **Section 5.1 Gram–Schmidt and canonical matrix displays (`sn-article.tex`, lines 1272,
   1290–1298, and 1304–1310)**: Equation (5.1) on line 1272 prints $\sum_{k=1}^{i-1}$ instead of
   the $0$-indexed sum $\sum_{k=0}^{i-1}$ matching $P_{i-1}$ on line 1282; lines 1290–1298 print
   $T P_i(\gamma^{(i)}(\omega_0))$ for $T P_i(\gamma^{(i+1)}(\omega_0))$ and $k$ for $i + 1$;
   lines 1304–1310 omit the subscript $\omega_0$ on diagonal entries and repeat $e_2$ for $e_3$ in
   entry $(1, 3)$. Formalized in `CanonicalMatrix.lean` (`quatGramSchmidtNormed`,
   `apply_jetOrthonormalBasis_succ`, `canonicalMatrix_diag`).
5. **Example 5.5 matrix entry display (`sn-article.tex`, line 1467)**: Line 1467
   prints $\langle (T\widetilde{e_1}(\mathbf{i}), \widetilde{e_0}(\mathbf{i}) \rangle_{\mathbb{H}} =
   \frac{\sqrt{2}}{2}$ (omitting the tilde on $T$ and with an unmatched opening parenthesis); the
   identity is $\langle \widetilde{T}\widetilde{e}_1(\mathbf{i}), \widetilde{e}_0(\mathbf{i})
   \rangle_{\mathbb{H}} = \frac{\sqrt{2}}{2}$, proved in `CurvatureExample.lean`
   (`example55TTilde_canonicalMatrix_01`).
6. **Theorem 5.7 proof (`sn-article.tex`, lines 1558–1566, 1584–1587, 1618–1628, 1717–1745, and
   1779–1838)**: Lines 1558–1566 write $(T_{\mathbb{C}} - \mathbf{I}\overline{\omega})$ and
   $(T - \overline{\omega})_{\mathbb{C}}$ in place of $(T_{\mathbb{C}} - \overline{\omega} I)$ and
   $(T - \mathbf{I}\overline{\omega})_{\mathbb{C}}$. In lines 1584–1587 versus 1717–1728 and
   1779–1791, substituting $f(\omega) = e^{\mathbf{i}\theta_0}$ into
   $-\overline{\widetilde{\beta}(\omega) f(\omega)}$ and
   $\overline{\widetilde{\alpha}(\omega) f(\omega)}$ produces the conjugated phase
   $e^{-\mathbf{i}\theta_0}$ rather than $e^{\mathbf{i}\theta_0}$, so the matching right scaling on
   $\widetilde{\gamma}$ is $u = e^{\mathbf{i}\theta_0 / 2}$ (rather than
   $e^{-\mathbf{i}\theta_0 / 2}$ in lines 1618–1628 and 1814–1838). Line 1736–1745 also drops the
   antiunitary conjugation on the final inner product, and line 1808 prints $\bigvee_{\mathbb{C}}$
   instead of $\bigvee_{\mathbb{H}}$. The proof in `ComplexUnitaryEquiv.lean`
   (`isQuatUnitarilyEquiv_iff_toComplexCLM_unitarilyEquiv`) uses the exact phase
   $u = e^{\mathbf{i}\theta_0 / 2}$.

## Source & Attribution

- **Title**: *Cowen-Douglas operators on quaternionic Hilbert spaces*
- **Author(s)**: Xiaoqi Feng, Bingzhe Hou, Kui Ji
- **Copyright**: Copyright © 2025 Xiaoqi Feng, Bingzhe Hou, Kui Ji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.19523 (`arXiv:2510.19523v1`, submitted 2025-10-22, updated 2025-10-23); arXiv math.FA, math.OA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (Apache-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete Lean 4 formalization of every definition, lemma, proposition,
theorem, corollary, remark, and example in `sn-article.tex`
(`arXiv:2510.19523v1`, submitted 2025-10-22, updated 2025-10-23), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

- All paper declarations live inside `namespace Papers.arxiv_2510_19523` and are exported through
  the umbrella module `Papers/arxiv_2510_19523.lean`.
- All statements are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, including
  `Quaternion`, `Quaternion.sQuadraticPencil`, `Quaternion.sSpectrum`, `Quaternion.sAxialSphere`,
  `Quaternion.IsAxiallySymmetric`, `Quaternion.stdUpperHalfRep`, `Quaternion.IsQuatSimilar`,
  `ContinuousLinearMap.IsCowenDouglas`, `gelfandRadius`, `ContinuousLinearMap.HasRightInverse`,
  `Submodule.ClosedComplemented`, and `lp (fun _ : ℕ ↦ ℍ) 2`.
- One statement discrepancy in Proposition 3.15 (Part 2) is documented with a compiling
  counterexample and adjusted formulation (`lowerShiftRadius`) in
  `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2510_19523.lean` | Umbrella module exporting all twelve formalization leaves |
| `Papers/arxiv_2510_19523/Preliminaries.lean` | Operator Banach algebra on `E →L[ℍᵐᵒᵖ] E`, complex slice commutants, and axially reduced domains (Def. 2.1) |
| `Papers/arxiv_2510_19523/QuatInner.lean` | Quaternionic inner product, closed right span, adjoint, unitary/similarity equivalences (Defs. 2.2–2.5), and `QuatL2` |
| `Papers/arxiv_2510_19523/ComplexRep.lean` | Complex Hilbert-space representation $(E)_{\mathbb{C}}$ with antiunitary $J$, $T_{\mathbb{C}}$, $S$-spectrum bridge, and block matrix calculus |
| `Papers/arxiv_2510_19523/RightHolomorphic.lean` | Right holomorphic functions, Wirtinger calculus, Taylor series and component criteria (Def. 2.9, Rem. 2.10), identity theorems, and inner-product differentials |
| `Papers/arxiv_2510_19523/Spectra.lean` | Quaternionic Cowen–Douglas class $B_n^s(\Omega_q)$ (Defs. 1.1, 1.3), right/left eigenvalues and $S$-point spectrum (Defs. 2.6, 2.8), $S$-spectral radius formula (Thm. 2.7), Lemmas 3.1–3.2, Theorem 3.3, and complex-to-quaternionic eigenspace bridge |
| `Papers/arxiv_2510_19523/CowenDouglas.lean` | Right holomorphic frames/curves/bundles (Def. 3.4), Banach right invertibility and local frames (Lemmas 3.5–3.6), domain restriction and accumulation-point span (Lemma 3.7, Cor. 3.8), derivative/generalized-kernel bases (Lemmas 3.9, 3.11; Rems. 3.10, 3.12), and unitary extension |
| `Papers/arxiv_2510_19523/WeightedShift.lean` | Backward unilateral weighted shifts, Lemmas 3.13–3.14, Proposition 3.15 (including counterexample and adjusted formulation), and Example 3.16 |
| `Papers/arxiv_2510_19523/Rigidity.lean` | Curve congruence and strong Hermitian bundle equivalence (Defs. 4.1–4.2), geometric rigidity (Thm. 4.3), and unitary classification of $B_n^s(\Omega_q)$ (Thm. 4.4) |
| `Papers/arxiv_2510_19523/CanonicalMatrix.lean` | Quaternionic Gram–Schmidt jet basis and canonical upper-triangular matrix, Lemma 5.1, Lemma 5.2, Remark 5.3, and canonical matrix classification (Thm. 5.4) |
| `Papers/arxiv_2510_19523/Curvature.lean` | Wirtinger–Laplacian, rank-1 bundle curvature, complex inner-product curvature formula, nonpositivity, and frame/unitary invariance (§5.2) |
| `Papers/arxiv_2510_19523/CurvatureExample.lean` | Banded equal-curvature non-unitarily-equivalent operators in $B_1^s(\Omega_q)$ (Example 5.5, Remark 5.6) |
| `Papers/arxiv_2510_19523/ComplexUnitaryEquiv.lean` | Unitary classification of $B_1^s(\Omega_q)$ via complex representations $T_{\mathbb{C}}$ (Theorem 5.7) |

## Source Correspondence

| Source item (`sn-article.tex`) | Lean declaration(s) |
|:--- |:--- |
| Definition 1.1 (lines 177–191) | `ContinuousLinearMap.IsCowenDouglas` (upstream canonical carrier) |
| Definition 1.2 (lines 203–209) | `Quaternion.sSpectrum`, `Quaternion.sQuadraticPencil` (upstream canonical carriers) |
| Definition 1.3 (lines 221–229) | `IsQuatCowenDouglas`, `IsQuatCowenDouglasRed`, `isQuatCowenDouglas_iff_red` |
| Definition 2.1 (lines 274–277) | `axiallyReducedSet`, `axialCompletion`, `isOpen_axiallyReducedSet`, `isConnected_axiallyReducedSet` |
| Definitions 2.2–2.4 (lines 288–334) | `quatInner`, `quatInnerCLM`, `QuatL2`, `quatL2Basis` |
| Definition 2.5 (lines 424–427) | `IsQuatUnitary`, `IsQuatSimilarOp`, `IsQuatUnitarilyEquiv` |
| Definition 2.6 (lines 430–441) | `rightEigenspace`, `rightEigenvalues`, `leftEigenvalues` |
| Theorem 2.7 (lines 468–473) | `sSpectralRadius_eq_gelfandRadius`, `tendsto_norm_pow_rpow_inv_sSpectralRadius` |
| Definition 2.8 (lines 477–485) | `sPointSpectrum`, `sSpectralRadius`, `sPointSpectralRadius` |
| Definition 2.9 & Remark 2.10 (lines 488–510) | `HasRightHolomDerivAt`, `IsRightHolomorphicOn`, `wirtingerDbar`, `isRightHolomorphicOn_iff_wirtingerDbar_eq_zero`, `isRightHolomorphicOn_iff_hasTaylorSeries`, `isRightHolomorphicOn_quat_iff_components` |
| Lemma 3.1 (lines 519–525) | `isAxiallySymmetric_sSpectrum_clm`, `isAxiallySymmetric_sPointSpectrum`, `isAxiallySymmetric_rightEigenvalues`, `rightEigenspace_smul_complexSlice`, `rightEigenspace_conj` |
| Lemma 3.2 (lines 563–566) | `IsQuatSimilarOp.sSpectrum_eq`, `IsQuatSimilarOp.sPointSpectrum_eq`, `IsQuatSimilarOp.rightEigenvalues_eq` |
| Theorem 3.3 (lines 597–606) | `sQuadraticPencil_apply_eq_rightShift_comp`, `rightEigenvalues_eq_sPointSpectrum`, `ker_sQuadraticPencil_eq_quatClosedSpan_rightEigenspace` |
| Definition 3.4 (lines 681–689) | `RightHolomorphicFrame`, `IsRightHolomorphicCurve`, `IsRightHolomorphicSection`, `QuatVectorBundle`, `cowenDouglasCurve`, `cowenDouglasBundle` |
| Lemma 3.5 (lines 703–705) | `hasRightInverse_iff_surjective_and_closedComplemented_ker` |
| Lemma 3.6 (lines 707–709) | `IsQuatCowenDouglasRed.exists_rightHolomorphicFrame_ball`, `IsQuatCowenDouglasRed.isRightHolomorphicCurve` |
| Lemma 3.7 (lines 751–754) | `IsRightHolomorphicCurve.quatClosedSpan_eq_top_of_subset`, `IsQuatCowenDouglasRed.mono_subset` |
| Corollary 3.8 (lines 775–781) | `IsQuatCowenDouglasRed.quatClosedSpan_ker_seq_eq_top` |
| Lemma 3.9 (lines 784–796) | `IsRightHolomorphicSection.mem_rightEigenspace`, `IsRightHolomorphicSection.apply_iteratedRightHolomDeriv_succ`, `IsRightHolomorphicSection.sQuadraticPencil_iteratedRightHolomDeriv_one`, `IsRightHolomorphicSection.sQuadraticPencil_iteratedRightHolomDeriv_add_two` |
| Remark 3.10 (lines 827–846) | `IsRightHolomorphicSection.sQuadraticPencil_pow_iteratedRightHolomDeriv_eq_zero`, `IsQuatCowenDouglasRed.quatClosedSpan_iUnion_ker_pow_eq_top`, `isQuatCowenDouglasRed_iff_ker_pow_span` |
| Lemma 3.11 (lines 848–854) | `RightHolomorphicFrame.linearIndependent_iteratedRightHolomDeriv`, `IsQuatCowenDouglasRed.rank_ker_sQuadraticPencil_pow`, `RightHolomorphicFrame.span_iteratedRightHolomDeriv_eq_ker_pow` |
| Remark 3.12 (lines 891–908) | `sQuadraticPencil_rankOne_basis_repr` |
| Lemma 3.13 (lines 931–933) | `backwardWeightedShift_unitarilyEquiv_norm` |
| Lemma 3.14 (lines 951–957) | `backwardWeightedShift_sEigenvector_coord` |
| Proposition 3.15 (lines 994–1005) | `sPointSpectralRadius_backwardWeightedShift`; counterexample `exists_backwardWeightedShift_not_isQuatCowenDouglas_of_sPointSpectralRadius`; repair `backwardWeightedShift_isQuatCowenDouglas_lowerRadius` and `standardBackwardShift_isQuatCowenDouglas` (see `## Formalization Notes`) |
| Example 3.16 (lines 1044–1054) | `shiftedStandardBackwardShift_isQuatCowenDouglasRed_one`, `shiftedStandardBackwardShift_isQuatCowenDouglasRed_two` |
| Definition 4.1 (lines 1093–1096) | `AreCongruentCurves`, `areCongruentCurves_equivalence` |
| Definition 4.2 (lines 1098–1109) | `QuatBundleEquiv`, `AreQuatBundleEquiv` |
| Theorem 4.3 (lines 1161–1164) | `QuatBundleEquiv.existsUnique_quatUnitary`, `rigidity_theorem` |
| Theorem 4.4 (lines 1237–1239) | `isQuatUnitarilyEquiv_iff_areQuatBundleEquiv_red`, `isQuatUnitarilyEquiv_iff_areQuatBundleEquiv` |
| Lemma 5.1 (lines 1314–1316) | `exists_holomorphic_scale_of_rankOne_frames` |
| Lemma 5.2 (lines 1325–1334) & Remark 5.3 | `adPhase`, `exists_phase_jetOrthonormalBasis_and_canonicalMatrix` |
| Theorem 5.4 (lines 1376–1380) | `isQuatUnitarilyEquiv_iff_canonicalMatrix_phase_red`, `isQuatUnitarilyEquiv_iff_canonicalMatrix_phase` |
| Section 5.2 curvature (lines 1387–1404) | `wirtingerDzDbar`, `complexBundleCurvature_eq_inner_formula`, `quatBundleCurvature`, `quatBundleCurvature_eq_complex_formula`, `quatBundleCurvature_nonpos`, `quatBundleCurvature_op_smul_holom`, `IsQuatUnitarilyEquiv.quatBundleCurvature_eq` |
| Example 5.5 (lines 1405–1471) & Remark 5.6 | `example55T_isQuatCowenDouglasRed`, `example55TTilde_isQuatCowenDouglasRed`, `example55_curvature_eq`, `example55_not_unitarilyEquiv`, `exists_equalCurvature_not_unitarilyEquiv` |
| Theorem 5.7 (lines 1480–1484) | `isQuatUnitarilyEquiv_iff_toComplexCLM_unitarilyEquiv_red`, `isQuatUnitarilyEquiv_iff_toComplexCLM_unitarilyEquiv` |
