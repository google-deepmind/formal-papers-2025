# The Momentum Light Ray Transform (`arXiv:2510.18450v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The Momentum Light Ray Transform* by Sombuddha Bhattacharyya, Tuhin Mondal, and Suman Kumar Sahoo (`arXiv:2510.18450v1`), compiled from `main_mlrt_final.tex`. All declarations live strictly inside `namespace Papers.arxiv_2510_18450` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s.

## Formalization Notes

This document records the mathematical statement and proof-formula discrepancies encountered in `main_mlrt_final.tex` (`arXiv:2510.18450v1`, *The Momentum Light Ray Transform*; staged source dated `2025-10-21` in `SOURCE_LICENSE.txt`) while formalizing it in Lean 4 under standard Lean axioms. Every item below includes a compiling Lean counterexample satisfying all standing assumptions of the paper together with the amended theorem proved in `Papers.arxiv_2510_18450`.

### 1. Prefactor in Lemma 2.1 (`main_mlrt_final.tex:236-241`)

- **Compiled source statement**: Lemma 2.1 states for general $c > 0$ that $\hat{f}(\zeta) = \sqrt{2}\, \mathcal{F}_{(c,\omega)^{\perp}}(\tilde{L}^{0,0} f(-, \omega))(\zeta)$ whenever $\zeta \perp (c, \omega)$.
- **Discrepancy and repair**: On the Euclidean hyperplane $(c, \omega)^{\perp}$ with unit normal $|(c, \omega)|^{-1}(c, \omega)$, Fubini slicing along the direction vector $(c, \omega)$ introduces the Euclidean norm $|(c, \omega)| = \sqrt{c^2 + 1}$ rather than $\sqrt{2}$ (which coincides only when $c = 1$).
- **Counterexample**: `Papers.arxiv_2510_18450.fst_literal_false` in [`FourierSlice.lean`](Papers/arxiv_2510_18450/FourierSlice.lean) exhibits a smooth compactly supported scalar field on `Spacetime 2`, unit vector `ω = EuclideanSpace.single 0 1`, speed $c = 2$, and $\zeta = 0 \perp (2, \omega)$ for which the literal $\sqrt{2}$ prefactor fails.
- **Formalized statement**: `Papers.arxiv_2510_18450.fourier_slice_thm` in [`FourierSlice.lean`](Papers/arxiv_2510_18450/FourierSlice.lean).

### 2. Diagonal Coefficient in Lemma 2.4 (`main_mlrt_final.tex:281-288`)

- **Compiled source statement**: Lemma 2.4 states $J i_{g_{1/c}} f^{(m-2)} = \binom{m}{2}^{-1}\binom{m-2}{2} i_{g_{1/c}} J f^{(m-2)} + C_m f^{(m-2)}$ with $C_m = \binom{m}{2}^{-1}(n + m - 1)$ (for $m \ge 2$, $n \ge 2$, where $J := j_{g_c}$ contracts with $g_c = \mathrm{diag}(-c^2, 1, \dots, 1)$).
- **Discrepancy and repair**: Contracting two slots of the symmetrized inverse-metric product $i_{g_{1/c}} f^{(r)}$ (where $r = m - 2$) via $J = j_{g_c}$ sums the $(n + 1)$ same-slot contractions $(-c^2)(-c^{-2}) + \sum_{k=1}^n 1\cdot 1 = n + 1$ plus two cross-contractions along each of the $r$ symmetric slots of $f^{(r)}$, giving numerator $n + 2r + 1 = n + 2m - 3$ instead of $n + m - 1$ (which agrees only at $m = 2$). Moreover, for $m = 3$ ($r = 1$), $J f^{(m-2)}$ is absent and the exact identity reduces to $J i_{g_{1/c}} f^{(1)} = \binom{3}{2}^{-1}(n + 3) f^{(1)}$ (with $J = j_{g_c}$; note $j_{g_{1/c}} \ne J$ when $c^2 \ne 1$, as verified by `JOp_ne_contractPair_inv` in [`TensorAlgebraBase.lean`](Papers/arxiv_2510_18450/TensorAlgebraBase.lean)).
- **Counterexamples**: `Papers.arxiv_2510_18450.lem_commutator_literal_false` ($n = 2, m = 3, c = 1$) and `Papers.arxiv_2510_18450.lem_commutator_literal_false_four` ($n = 2, m = 4, c = 1$) in [`TensorAlgebraCommutator.lean`](Papers/arxiv_2510_18450/TensorAlgebraCommutator.lean).
- **Amended theorems**: `Papers.arxiv_2510_18450.JOp_symProd_minkowski_zero_one` ($m - 2 \le 1$) and `Papers.arxiv_2510_18450.JOp_symProd_minkowski_commutator` ($m = r + 4$) in [`TensorAlgebraCommutator.lean`](Papers/arxiv_2510_18450/TensorAlgebraCommutator.lean).

### 3. Trace-Free Decomposition Coefficient in Step 2 of Theorem 3 (`main_mlrt_final.tex:723-724`)

- **Compiled source proof**: Line 723 sets $f^{(0)} = (n - c^{-2})^{-1} J f^{(2)}$ and $A^{(2)} = f^{(2)} - i_{g_{1/c}} f^{(0)}$ to obtain $J A^{(2)} = 0$ (where $J = j_{g_c}$). (Line 724 also omits $i_{g_{1/c}}$ when writing $A^{(2)} = f^{(2)} - (n - 1/c^2)^{-1} J f^{(2)}$.)
- **Discrepancy and repair**: Since $g_c = \mathrm{diag}(-c^2, 1, \dots, 1)$ and $g_{1/c} = \mathrm{diag}(-c^{-2}, 1, \dots, 1)$, contracting $i_{g_{1/c}} f^{(0)} = f^{(0)} g_{1/c}$ via $J = j_{g_c}$ gives $J(i_{g_{1/c}} f^{(0)}) = ((-c^2)(-c^{-2}) + n) f^{(0)} = (1 + n) f^{(0)}$ for every $c \ne 0$ (whereas contracting with $j_{g_{1/c}}$ would instead yield $(c^{-4} + n) f^{(0)}$), so the unique trace-free scaling factor is $(n + 1)^{-1}$.
- **Counterexample**: `Papers.arxiv_2510_18450.step2_decomp_literal_coeff_false` in [`InjectivityPartial.lean`](Papers/arxiv_2510_18450/InjectivityPartial.lean) ($n = 3, c = 1$).
- **Amended theorems**: `Papers.arxiv_2510_18450.decompose_tensor` in [`TensorAlgebra.lean`](Papers/arxiv_2510_18450/TensorAlgebra.lean) and `Papers.arxiv_2510_18450.mlrtSphere_partial_ker` in [`InjectivityPartial.lean`](Papers/arxiv_2510_18450/InjectivityPartial.lean).

### 4. Missing Factor $-\mathrm{i}$ in Lemma 4.1 (`eq_2`, `main_mlrt_final.tex:786-788`)

- **Compiled source statement**: Lemma 4.1 (`eq_2`) states $((1, \omega) \cdot \nabla_\zeta)((1, \omega) \cdot \hat{f}(\zeta)) = \Phi_2(\omega, \zeta)$ for $\zeta \perp (1, \omega)$.
- **Discrepancy and repair**: Differentiating the Fourier kernel $e^{-\mathrm{i}\langle (t,x), \zeta\rangle}$ along $(1, \omega)$ produces a factor of $-\mathrm{i}$ in front of $(t + x \cdot \omega)$, so the right-hand side is $-\mathrm{i}\, \Phi_2(\omega, \zeta)$.
- **Counterexample**: `Papers.arxiv_2510_18450.eq2_literal_false` in [`FourierSlice.lean`](Papers/arxiv_2510_18450/FourierSlice.lean) ($n = 2$, $\omega = e_0$, $\zeta = 0$).
- **Formalized statement**: `Papers.arxiv_2510_18450.fourier_slice_vec_eq2` in [`FourierSlice.lean`](Papers/arxiv_2510_18450/FourierSlice.lean).

### 5. Sign, Factor $-\mathrm{i}$, and Index Range in Theorem 4 and Proposition 4.2 (`main_mlrt_final.tex:202, 851, 857, 904, 910, 914, 973, 978, 981`)

- **Compiled source statements and proofs**:
  1. The stated reconstruction identity displays $\hat{f}(\zeta) = \frac{1}{2}[\Phi_2 - \Phi_4]\zeta - M^{-1}\Phi_3$ (lines 202, 857, 914, 981), flipping the sign of $M^{-1}\Phi_3$ after lines 904 and 973 first derived $\hat{f}(\zeta) = c_0\zeta + M^{-1}\Phi_3$.
  2. $\Phi_2$ enters the radial term without the $-\mathrm{i}$ factor required by the corrected identity (`eq_2`) in Lemma 4.1.
  3. For $\Phi_4(\omega, \zeta)$, line 851 writes $\sum_{i,j=1}^n \omega_i \omega_j \partial_j [M^{-1}\Phi_3(\zeta)]_i$ and line 978 writes $\sum_{p,i=1}^n \tilde{\omega}_p \tilde{\omega}_i \partial_p [M^{-1}\Phi_3]_i$, restricting the sums to spatial indices $1,\dots,n$ and omitting the $0$ coordinate (whereas differentiating $\tilde{\omega}\cdot P(\zeta)$ along $\tilde{\omega} = (1, \omega)$ requires summing over all $p, i \in \{0, \dots, n\}$, written without explicit lower bound at line 910).
- **Discrepancy and repair**: Setting $P(\zeta) = M^{-1}\Phi_3(\zeta)$ and $\tilde{\omega} = (1, \omega)$, the exact reconstruction identity is $\hat{f}(\zeta) = \frac{1}{2}[-\mathrm{i}\,\Phi_2(\omega,\zeta) - \Phi_4(\omega,\zeta)]\zeta + P(\zeta)$ where $\Phi_4(\omega,\zeta) = \sum_{p,i=0}^n \tilde{\omega}_p \tilde{\omega}_i \partial_p P_i(\zeta)$ (`vecPhi4`).
- **Counterexamples**: `Papers.arxiv_2510_18450.rec_roof_fn_literal_sign_false`, `Papers.arxiv_2510_18450.rec_roof_fn_literal_phi2_false`, and `Papers.arxiv_2510_18450.rec_roof_fn_literal_phi4_range_false` in [`ReconstructionVec.lean`](Papers/arxiv_2510_18450/ReconstructionVec.lean) ($n = 3$).
- **Amended theorems**: `Papers.arxiv_2510_18450.rec_roof_fn` and `Papers.arxiv_2510_18450.rec_roof_f3` in [`ReconstructionVec.lean`](Papers/arxiv_2510_18450/ReconstructionVec.lean).

### 6. Sign in `rec_1` / $\Psi_1^{(0),(i)}$ in Proof of Proposition 4.5 (`main_mlrt_final.tex:1007-1009`)

- **Compiled source proof**: Line 1007 writes $\tilde{L}^{1,0}(f^{(2)})_i = -\omega_i \tilde{L}^{1,0}(f^{(2)})_0 - \Psi_1^{(0),(i)}$, while line 1009 defines $\Psi_1^{(0),(i)}$ ending with $+\omega_i \tilde{L}^{2,0} f^{(2)}$, which makes the right-hand side of `rec_1` contain $-\omega_i \tilde{L}^{2,0} f^{(2)}$ instead of $+\omega_i \tilde{L}^{2,0} f^{(2)}$.
- **Discrepancy and repair**: With the sign $-\Psi_1^{(0),(i)}$ in `rec_1`, the $\omega_i \tilde{L}^{2,0} f^{(2)}$ term inside $\Psi_1^{(0),(i)}$ must carry a minus sign (equivalently $+\omega_i \tilde{L}^{2,0} f^{(2)}$ added directly as in `mlrt_slice_eq_neg_zero_slice_add_rem`).
- **Counterexample**: `Papers.arxiv_2510_18450.rec_1_literal_false` in [`ReconstructionTensor/TwoTensor.lean`](Papers/arxiv_2510_18450/ReconstructionTensor/TwoTensor.lean) ($n = 3$).
- **Amended theorems**: `Papers.arxiv_2510_18450.twoTensorRemData_mlrt_eq` and `Papers.arxiv_2510_18450.rec_2t` in [`ReconstructionTensor/TwoTensor.lean`](Papers/arxiv_2510_18450/ReconstructionTensor/TwoTensor.lean).

### 7. Signs and Omitted Term in `rec_1_m`, $\Psi_1^{(m),(k),(i)}$, and $\Psi_2^{(m),(k)}$ in Proof of Theorem 5 (`main_mlrt_final.tex:1072-1090`)

- **Compiled source proof**:
  1. Line 1072 writes `rec_1_m` as $\tilde{L}^{m-1,k}(f^{(m)})_i = -\omega_i \tilde{L}^{m-1,k}(f^{(m)})_0 + \Psi_1^{(m),(k),(i)}$, while line 1076 defines $\Psi_1^{(m),(k),(i)} := \frac{1}{m}[\partial_{x_i} \tilde{L}^{m,k+1} f^{(m)} - \omega_i \sum_j \omega_j \partial_{x_j} \tilde{L}^{m,k+1} f^{(m)} - (\nabla_S \tilde{L}^{m,k} f^{(m)})_i] + \omega_i \tilde{L}^{m,k} f^{(m)}$, negating all three terms inside $\frac{1}{m}[\dots]$.
  2. Line 1088 omits the $+(m - 1)\tilde{L}^{m,k} f^{(m)}$ numerator term inside $\Psi_2^{(m),(k)}$ produced by expanding $\sum_i \tilde{L}^{m-2,k}(f^{(m)})_{ii} - \sum_{i,j}\omega_i\omega_j \tilde{L}^{m-2,k}(f^{(m)})_{ij}$ with $j_g f^{(m)} = 0$, and relies on the wrong $\Psi_1^{(m),(k),(i)}$.
- **Discrepancy and repair**: The true identity `mlrt_slice_eq_neg_zero_slice_add_rem` has $+\frac{1}{m}[(\nabla_S \tilde{L}^{m,k} f^{(m)})_i - \partial_{x_i} \tilde{L}^{m,k+1} f^{(m)} + \omega_i \sum_j \omega_j \partial_{x_j} \tilde{L}^{m,k+1} f^{(m)}] + \omega_i \tilde{L}^{m,k} f^{(m)}$, and our global constructive reconstruction `reconstructTensor` proves Theorem 5 directly via time-moment extraction, great-circle Lagrange continuation, hyperplane Paley–Wiener inversion, parity-operator inversion, and 1D time Fourier inversion.
- **Counterexamples**: `Papers.arxiv_2510_18450.rec_mt_psi1_literal_false` and `Papers.arxiv_2510_18450.rec_mt_psi2_literal_false` in [`ReconstructionTensor.lean`](Papers/arxiv_2510_18450/ReconstructionTensor.lean) ($n = 3, m = 3, k = 0$).
- **Amended theorems**: `Papers.arxiv_2510_18450.mlrt_slice_eq_neg_zero_slice_add_rem` in [`TransformCalculus.lean`](Papers/arxiv_2510_18450/TransformCalculus.lean) and `Papers.arxiv_2510_18450.rec_mt` in [`ReconstructionTensor.lean`](Papers/arxiv_2510_18450/ReconstructionTensor.lean).

## Source & Attribution

- **Title**: *The Momentum Light Ray Transform*
- **Author(s)**: Sombuddha Bhattacharyya, Tuhin Mondal, Suman Kumar Sahoo
- **Copyright**: Copyright © 2025 Sombuddha Bhattacharyya, Tuhin Mondal, Suman Kumar Sahoo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.18450v1 (`arXiv:2510.18450v1`); arXiv math.AP (2025), staged snapshot dated `2025-10-21` in `SOURCE_LICENSE.txt`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

Every compiled definition, lemma, proposition, and theorem in `main_mlrt_final.tex` is formalized in full generality (`m ≥ 0`, `n ≥ 2` or `n ≥ 3`, `c > 0` for injectivity results, and `c = 1` for the Section 4 reconstruction theorems), built on canonical Mathlib/TauCeti Euclidean and Bochner Fourier spaces together with the hyperplane Lebesgue slicing isomorphism in [`PaperLib/Analysis/RadonTransform/HyperplaneSlice.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/RadonTransform/HyperplaneSlice.lean). Seven literal formula discrepancies discovered in the preprint statements and proofs are amended to their exact mathematical forms and paired with compiling counterexamples under the paper's standing assumptions in [Formalization Notes](#formalization-notes). Where informal derivative steps in `preresult_1` (`n = 2, k = 1`), Step 3 of `thm_partsph` (`k = m - 1`), `rec_2t`, and `rec_mt` invoked unavailable `k = m + 1` or intermediate moments, the proofs are completed constructively via Paley–Wiener analytic continuation, great-circle trigonometric-polynomial Lagrange continuation, and spatial/time-moment inversion while preserving every theorem conclusion verbatim.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2510.18450.lean`](Papers/arxiv_2510_18450/) | Root export module importing all paper components |
| [`Defs.lean`](Papers/arxiv_2510_18450/Defs.lean) | Spacetime `Spacetime n`, `SymmetricTensorSpace`, `minkowskiTensor`, `symProd`, `contractPair`, `mlrt`, `mlrtSphere`, `sphereBall`, `spacelikeSliceCone`, `hyperplaneFourier` |
| [`FourierSlice/Analytic.lean`](Papers/arxiv_2510_18450/FourierSlice/Analytic.lean) | `unnormFourier` inversion, multi-dimensional Paley–Wiener real-analyticity, open-set uniqueness, iterated Fréchet moment identities |
| [`FourierSlice.lean`](Papers/arxiv_2510_18450/FourierSlice.lean) | Repaired Fourier slice theorem `fourier_slice_thm` (`FST`) + `fst_literal_false`, scalar partial-sphere injectivity `scalar_mlrt_partial_sphere_inj`, `fourier_slice_vec_eq1`/`fourier_slice_vec_eq2` (`eq_1`, `eq_2`) + `eq2_literal_false` |
| [`TransformSupport.lean`](Papers/arxiv_2510_18450/TransformSupport.lean) | Ray compact support, `C^∞` smoothness, differentiation under the integral sign, `mlrt_eq_zero_of_top_moment_eq_zero` (`lem:lower_mlrt_detremination`) |
| [`TransformCalculus.lean`](Papers/arxiv_2510_18450/TransformCalculus.lean) | `mlrt_rank_reducer` (`gen1`), `mlrt_succ_eq_linear_slices`, `mlrtSphere_symProdSub_minkowski_eq_zero` (`backward`), `tangGradSphere` (`tanggrad`), `lemma2_7_slice_relation`, `preresult_1_zero`, `mlrt_slice_eq_neg_zero_slice_add_rem` |
| [`TensorAlgebraBase.lean`](Papers/arxiv_2510_18450/TensorAlgebraBase.lean) | `JOp`, `symProdSub`/`JOpSub`, basis expansion, Minkowski-contraction base cases |
| [`TensorAlgebraPairs.lean`](Papers/arxiv_2510_18450/TensorAlgebraPairs.lean) | Symmetric pair-contraction expansion for `JOp (symProd (minkowskiTensor n (1/c)) f)` |
| [`TensorAlgebraCommutator.lean`](Papers/arxiv_2510_18450/TensorAlgebraCommutator.lean) | Repaired commutator `JOp_symProd_minkowski_commutator` (`lem_commutator`), counterexamples `lem_commutator_literal_false` & `lem_commutator_literal_false_four`, injectivity of `i_{g_{1/c}}` |
| [`TensorAlgebra.lean`](Papers/arxiv_2510_18450/TensorAlgebra.lean) | `invComboCLM`, `decompPotCLM`, `decompTraceFreeCLM`, `decompose_tensor` (`decompose`), `IsSmoothCompactSymTensor.decompose`, `spacetimeToSpatialSlice` |
| [`InjectivityFull/SpatialMRT.lean`](Papers/arxiv_2510_18450/InjectivityFull/SpatialMRT.lean) | Spatial MRT `spatialMRT`, smoothness, compact support, slice rank reduction `spatialMRT_rank_reducer`, `spatialMRT_inj_sphere` |
| [`InjectivityFull.lean`](Papers/arxiv_2510_18450/InjectivityFull.lean) | `mlrt_inj_full_dir` (`thm:whole_inj_MLRT2`), `mlrtSphere_ker` (`thm_fullsph`) |
| [`InjectivityPartial/TimeMoments.lean`](Papers/arxiv_2510_18450/InjectivityPartial/TimeMoments.lean) | `timeMomentTensor`, `partialConeVecs`, orthogonality vanishing, great-circle continuation `spatialMomentFourier_eq_zero_of_sphere_orth` |
| [`InjectivityPartial.lean`](Papers/arxiv_2510_18450/InjectivityPartial.lean) | `mlrtSphere_partial_ker` (`thm_partsph`) for `n ≥ 3, m ≥ 0`, `m = 0,1,2` specializations, `step2_decomp_literal_coeff_false` |
| [`InjectivityPartial/Preresult1.lean`](Papers/arxiv_2510_18450/InjectivityPartial/Preresult1.lean) | `preresult_1` (Lemma 3.7) for all `n` and `k ≤ 1` |
| [`ReconstructionVec/Frame.lean`](Papers/arxiv_2510_18450/ReconstructionVec/Frame.lean) | Block spacetime isometry `spacetimeBlockIso`, special orthogonal rotation `vecRecRotation`, unit-direction frames `vecRecFrame3`, `vecRecFrameN`, `vecRecFrame` |
| [`ReconstructionVec.lean`](Papers/arxiv_2510_18450/ReconstructionVec.lean) | `reconVecOrthoData`, `vecPhi4`, `rec_roof_fn`, `rec_roof_f3`, plus counterexamples `rec_roof_fn_literal_sign_false`, `rec_roof_fn_literal_phi2_false`, `rec_roof_fn_literal_phi4_range_false` |
| [`ReconstructionTensor/SpatialMRTInversion.lean`](Papers/arxiv_2510_18450/ReconstructionTensor/SpatialMRTInversion.lean) | Constructive full-sphere inversion `reconstructSpatialMRT` for `spatialMRT m m` (`2 ≤ n`) |
| [`ReconstructionTensor/TwoTensor.lean`](Papers/arxiv_2510_18450/ReconstructionTensor/TwoTensor.lean) | Intrinsic spherical gradient `sphereTangGrad`, `reconTwoSlice`, `reconTwoOnCone`, `reconstructTwo`, `rec_2t`, `rec_1_literal_false` |
| [`ReconstructionTensor/MomentExtension.lean`](Papers/arxiv_2510_18450/ReconstructionTensor/MomentExtension.lean) | Time-moment data extraction `mlrtMomentData` and great-circle Lagrange Fourier continuation `reconMomentFourier` |
| [`ReconstructionTensor/SpatialLift.lean`](Papers/arxiv_2510_18450/ReconstructionTensor/SpatialLift.lean) | Constructive `parityOp` inversion (`reconBFromParity`), hyperplane Paley–Wiener lift `reconParityTensor`, strong recursion `reconTimeMomentTensor` |
| [`ReconstructionTensor.lean`](Papers/arxiv_2510_18450/ReconstructionTensor.lean) | Global tensor reconstruction `reconstructTensor`, `rec_mt` (Theorem 5), counterexamples `rec_mt_psi1_literal_false` & `rec_mt_psi2_literal_false` |

## Theorem Index

| Source Item (`main_mlrt_final.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Definition 1.1 (`def_lrt_1`), Definition 1.2 (`def_mlrt`) | `mlrt`, `mlrtSphere`, `sphereBall`, `spacelikeSliceCone` |
| Theorem 1 (`thm:whole_inj_MLRT2`) | `mlrt_inj_full_dir` |
| Theorem 2 (`thm_fullsph`) | `mlrtSphere_ker` |
| Theorem 3 (`thm_partsph`) | `mlrtSphere_partial_ker`, `mlrtSphere_partial_inj_zero`, `mlrtSphere_partial_inj_one`, `mlrtSphere_partial_inj_two` |
| Theorem 4 (`rec_roof_fn`) & Proposition 4.2 (`rec_roof_f3`) | `rec_roof_fn`, `rec_roof_f3` (repaired; see `## Formalization Notes`) |
| Theorem 5 (`rec_mt`) | `reconstructTensor`, `reconstructTensor_eq_of_eqOn_sphereBall`, `rec_mt` |
| Lemma 2.1 (`FST`) | `fourier_slice_thm` (repaired; see `## Formalization Notes`) |
| Lemma 2.2 (`lem:lower_mlrt_detremination`) | `mlrt_eq_zero_of_top_moment_eq_zero` |
| Proposition 2.3 (`decompose`) | `decompose_tensor`, `IsSmoothCompactSymTensor.decompose` |
| Lemma 2.4 (`lem_commutator`) | `JOp_symProd_minkowski_zero_one`, `JOp_symProd_minkowski_commutator` (repaired; see `## Formalization Notes`) |
| Lemma 3.1 (`gen1`) | `mlrt_rank_reducer` |
| Lemma 3.2 (`backward`) | `mlrtSphere_symProdSub_minkowski_eq_zero` |
| Definition 3.3 (`tanggrad`) | `tangGradSphere`, `sphereTangGrad` |
| Lemma 3.5 (`lemma2.7`) | `lemma2_7_slice_relation_gen`, `lemma2_7_slice_relation` |
| Lemma 3.7 (`preresult_1`) | `preresult_1_zero`, `preresult_1_of_top_moment`, `preresult_1` |
| Lemma 4.1 (`eq_1`, `eq_2`) | `fourier_slice_vec_eq1`, `fourier_slice_vec_eq2` (repaired; see `## Formalization Notes`) |
| Proposition 4.5 (`rec_2t`) | `reconTwoOnCone`, `reconstructTwo`, `reconstructTwo_eq_of_eqOn_sphereBall`, `rec_2t` |
