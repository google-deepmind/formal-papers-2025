# Left Invariant Complex Finsler Metrics on a Complex Lie Group (`arXiv:2512.19353v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiyun Xu and Ming Xu, *Left invariant complex Finsler metrics on a complex Lie group* ([arXiv:2512.19353v2](https://arxiv.org/abs/2512.19353v2)).

All results in this package are formalized inside `namespace Papers.arxiv_2512_19353` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Modules

- [`Papers/arxiv_2512_19353.lean`](Papers/arxiv_2512_19353/) — root umbrella module re-exporting the entire formalization.
- [`Papers/arxiv_2512_19353/Defs.lean`](Papers/arxiv_2512_19353/Defs.lean) — $(1,0)$-directional derivatives (`holoDirDeriv`), left/right-invariant $(1,0)$-vector fields (`IsLeftInvariantVectorField`, `IsRightInvariantVectorField`), left-invariant complex Finsler metrics (`IsLeftInvariantComplexFinsler`, `leftInvariantComplexFinsler`), invariant frames (`leftFrameVec`, `rightFrameVec`, `leftFrameCoord`, `rightFrameCoord`, `leftFrameVert`, `rightFrameVert`, `bracketCoeff`), adjoint and chart transition matrices (`adMat`, `adInvMat`, `leftFrameMat`, `leftFrameInvMat`, `rightFrameMat`, `rightFrameInvMat`), invariant frame metric tensors (`frameSqNorm`, `frameMetricTensor`, `frameInvMetricTensor`), and the canonical bi-invariant spray (`canonicalBiInvariantSpray`).
- [`Papers/arxiv_2512_19353/HolomorphicFrames.lean`](Papers/arxiv_2512_19353/HolomorphicFrames.lean) — Sections 2.1–2.2 (complexified $+i$-eigenspace correspondence, Lemma 2.1, Lemma 2.2, Lemma 2.3, Lemma 2.4, Lemma 2.5) and Section 5 Appendix (Lemma 5.1, Lemma 5.2).
- [`Papers/arxiv_2512_19353/InvariantVectors.lean`](Papers/arxiv_2512_19353/InvariantVectors.lean) — Section 3.1 (Lemma 3.1, Lemma 3.2, Lemma 3.3, complex Finsler metric construction) and Section 3.2 (Lemma 3.4(1)–(3)).
- [`Papers/arxiv_2512_19353/InvariantFrames.lean`](Papers/arxiv_2512_19353/InvariantFrames.lean) — Section 3.2 (holomorphicity of vertical frame fields, annihilation along right-invariant complete lifts, Lemma 3.4(4)–(6)).
- [`Papers/arxiv_2512_19353/ChartFrameTensor.lean`](Papers/arxiv_2512_19353/ChartFrameTensor.lean) — Section 3.2 (Equation (3.9) and Lemma 3.5).
- [`Papers/arxiv_2512_19353/FrameMetricTensor.lean`](Papers/arxiv_2512_19353/FrameMetricTensor.lean) — Section 3.2 (Lemma 3.6, smoothness, positive definiteness, Cartan homogeneity identities, and vertical derivative bridges).
- [`Papers/arxiv_2512_19353/BerwaldSpray.lean`](Papers/arxiv_2512_19353/BerwaldSpray.lean) — Section 4.1 (Equations (4.10)–(4.11), Theorem 1.1, Theorem 1.2).
- [`Papers/arxiv_2512_19353/KahlerAbelian.lean`](Papers/arxiv_2512_19353/KahlerAbelian.lean) — Section 4.2 (Equation (4.12), Theorem 1.3, connectedness-free `NormedSpace.exp` + Liouville rigidity) and the Section 2.3 line 515 counterexample on $\mathbb{C}^\times$.
- [`Papers/arxiv_2512_19353/CurvatureVanishing.lean`](Papers/arxiv_2512_19353/CurvatureVanishing.lean) — Section 4.3 (Equations (4.13)–(4.16), Theorem 1.4) and explicit non-Hermitian intended-domain witnesses on $\mathrm{GL}(2, \mathbb{C})$ (non-abelian) and $(\mathbb{C} \times \mathbb{C})^\times$ (abelian).

## Source-to-Lean Correspondence

| Paper statement (`manuscript-20251126.tex`) | Lean declaration(s) in `Papers.arxiv_2512_19353` |
| :--- | :--- |
| Theorem 1.1 (L101) | `isComplexBerwald_of_isLeftInvariant` |
| Theorem 1.2 (L109) | `complexSpray_eq_complexSprayRight`, `complexSpray_eq_complexSprayLeft`, `tangentBundleComplexToReal_complexSpray` |
| Theorem 1.3 (L119) | `kahler_equivalences_of_isLeftInvariant`, `isKahler_iff_isStronglyKahler`, `isStronglyKahler_iff_isLieAbelian`, `isKahler_iff_isLieAbelian`, `isWeaklyKahler_iff_isLieAbelian` |
| Theorem 1.4 (L127) | `holomorphicSectionalCurvature_eq_zero_of_isLeftInvariant` (with witnesses `metricGL_holomorphicSectionalCurvature_eq_zero`, `metricAb_holomorphicSectionalCurvature_eq_zero`) |
| Lemma 2.1 (L197) | `lemma1_realBracket`, `lemma1_bracket_J_left`, `lemma1_bracket_J_right` |
| Lemma 2.2 (L279) | `lemma2_completeLift_holomorphic`, `lemma2_completeLift_inChart`, `lemma2_completeLift_inExtChartAt` |
| Lemma 2.3 (L318) | `lemma3_completeLift_J_comm`, `lemma3_tangentBundleJ_completeLift` |
| Lemma 2.4 (L358) | `lemma4_completeLift_frame` |
| Lemma 2.5 (L382) | `lemma5_completeLift_mlieBracket` |
| Lemma 3.1 (L544) | `contMDiff_of_isLeftInvariantVectorField`, `contMDiff_of_isRightInvariantVectorField` |
| Lemma 3.2 (L568) | `IsLeftInvariantVectorField.smul_I`, `IsRightInvariantVectorField.smul_I`, `isLeftInvariantVectorField_ofReal_complexStructure`, `isRightInvariantVectorField_ofReal_complexStructure` |
| Lemma 3.3 (L583) | `holoDirDeriv_completeLift_sqNorm_eq_zero_of_isRightInvariant` |
| Lemma 3.4(1)–(6) (L608) | `leftFrameVec_eq_sum_rightFrameVec`, `rightFrameVec_eq_sum_leftFrameVec`, `leftFrameCoord_eq_sum_rightFrameCoord`, `rightFrameCoord_eq_sum_leftFrameCoord`, `leftFrameVert_eq_sum_rightFrameVert`, `rightFrameVert_eq_sum_leftFrameVert`, `mlieBracket_leftFrameVec`, `mlieBracket_rightFrameVec`, `mlieBracket_leftFrameVec_rightFrameVec`, `mlieBracket_completeLift_left_right`, `mlieBracket_completeLift_left`, `mlieBracket_completeLift_right`, `holoDirDeriv_leftFrameVec_adInvMat_eq₁`, `holoDirDeriv_leftFrameVec_adInvMat_eq₂`, `holoDirDeriv_rightFrameVec_adMat_eq₁`, `holoDirDeriv_rightFrameVec_adMat_eq₂`, `completeLift_rightFrameVec_eq`, `completeLift_leftFrameVec_eq`, `holoDirDeriv_completeLift_rightFrameVec_leftFrameCoord`, `holoDirDeriv_completeLift_rightFrameVec_rightFrameCoord`, `holoDirDeriv_completeLift_leftFrameVec_rightFrameCoord`, `holoDirDeriv_completeLift_leftFrameVec_leftFrameCoord`, `mlieBracket_completeLift_left_leftVert`, `mlieBracket_completeLift_left_rightVert`, `mlieBracket_completeLift_right_leftVert`, `mlieBracket_completeLift_right_rightVert` |
| Lemma 3.5 (L717) | `chartBasisVec_eq_completeLift_leftFrame`, `chartBasisVec_eq_completeLift_rightFrame`, `partialZ_eq_completeLift_leftFrame`, `partialZ_eq_completeLift_rightFrame` |
| Lemma 3.6 (L735) | `metricTensor_eq_frameMetricTensor`, `invMetricTensor_eq_frameInvMetricTensor`, `sum_mul_partialW_frameMetricTensor_snd`, `sum_mul_partialW_frameMetricTensor_fst`, `sum_conj_mul_partialWBar_frameMetricTensor_snd`, `sum_conj_mul_partialWBar_frameMetricTensor_fst`, `holoDirDeriv_completeLift_rightFrameVec_frameMetricTensor`, `holoDirDeriv_completeLift_rightFrameVec_frameInvMetricTensor` |
| Lemma 5.1 (L977) | `appendix_completeLiftReal_inChart`, `appendix_completeLiftReal_inExtChartAt` |
| Lemma 5.2 (L1005) | `appendix_completeLiftReal_mlieBracket` |

## Formalization Notes

- **Section 2.3 weakly Kähler formula (`manuscript-20251126.tex:515`, `arXiv:2512.19353v2`)**: In Section 2.3 (line 515), the definition of a weakly Kähler complex Finsler metric is written with an extra factor $\mathrm{G}_i$ inside the parentheses:
  $$w^k(\Gamma^i_{j;k} - \mathrm{G}_i \Gamma^i_{k;j})\mathrm{G}_i = 0.$$
  Even on the $1$-dimensional complex Lie group $\mathbb{C}^\times$ equipped with the standard left-invariant Hermitian metric `stdNormCX` ($F(z, w) = \|w\|/\|z\|$), which is strongly Kähler and satisfies the intended Abate–Patrizio weakly Kähler condition `ComplexFinsler.IsWeaklyKahler` ($w^k(\Gamma^i_{j;k} - \Gamma^i_{k;j})\mathrm{G}_i = 0$, as used in Equation (4.12) at `manuscript-20251126.tex:839`), the literal line-515 expression evaluates to `4 ≠ 0` at $(z, w) = (1, 2)$ in `chartAt ℂ (1 : ℂˣ)`. This is formalized and refuted under standard Lean axioms in `Papers.arxiv_2512_19353.errata_sec23_weaklyKahler_typo_counterexample` (`Papers/arxiv_2512_19353/KahlerAbelian.lean`), and the formalization uses the intended Equation (4.12) definition `ComplexFinsler.IsWeaklyKahler` (`PaperLib.Geometry.Finsler.Complex.ChernConnection`).
- **Connectedness assumption in Section 4.2 (`manuscript-20251126.tex:819`, `arXiv:2512.19353v2`)**: Section 4.2 assumes $G$ is connected "without loss of generality" when passing from infinitesimal $\mathfrak{g}$-invariance of $F_0$ to $\mathrm{Ad}(G)$-invariance. In `Papers.arxiv_2512_19353.isLieAbelian_of_ad_deriv_sqNorm_zero` and `isWeaklyKahler_iff_isLieAbelian` (`Papers/arxiv_2512_19353/KahlerAbelian.lean`), Lie algebra Abelianness is proved directly from the infinitesimal derivative condition using `NormedSpace.exp (z • adC X)` and Liouville's theorem (`Differentiable.apply_eq_apply_of_bounded`), avoiding any connectedness hypothesis on $G$.

## Source & Attribution

- **Title:** Left invariant complex Finsler metrics on a complex Lie group
- **Authors:** Xiyun Xu, Ming Xu
- **Original copyright:** Copyright (c) 2025 the author(s)
- **Source:** [https://arxiv.org/abs/2512.19353v2](https://arxiv.org/abs/2512.19353v2) (`arXiv:2512.19353v2`)
- **License:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer:** The original work is provided "as is", without warranties of any kind (CC BY 4.0 Section 5).
- **Modification notice:** Adapted (AI-generated Lean 4 formalization) by translating and formalizing the mathematical definitions, statements, and proofs in Lean 4; the Lean 4 formalization code is released under the Apache-2.0 license.
- **Non-endorsement notice:** No endorsement by the original authors is implied.
