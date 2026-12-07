# Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition (`arXiv:2512.04707v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition*
- **Author(s)**: Qinghai Huo, Guangbin Ren, Irene Sabadini
- **Copyright**: Copyright © 2025 Qinghai Huo, Guangbin Ren, Irene Sabadini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.04707 (`arXiv:2512.04707v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Qinghai Huo, Guangbin Ren, and Irene Sabadini, *Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition* (`arXiv:2512.04707v1`, submitted `2025-12-04`, source file `251103Oselfadjoint.tex`), formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or megatheorems. All declarations live strictly inside `namespace Papers.arxiv_2512_04707` and are exported via [`Papers/arxiv-2512.04707.lean`](Papers/arxiv_2512_04707/).

## Canonical Carriers & Architecture

All constructions reuse canonical upstream types cleanly:
- **Real octonions**: `TauCeti.DivisionOctonionReal` (`𝕆`, with Cayley–Dickson `star` involution, `octBasis` from `DivisionOctonionReal.linearIsometryEquivTuple`, Moufang/Artin identities from `TauCeti.Algebra.CayleyDickson.*`).
- **Finite & infinite Hilbert `𝕆`-bimodules**: `EuclideanOctSpace n` (`PiLp 2 (fun _ : Fin n ↦ DivisionOctonionReal)`) and `lp (fun _ : ι ↦ DivisionOctonionReal) 2` (`PreHilbertRightOctModule` instances in [`HilbertBimodule.lean`](Papers/arxiv_2512_04707/HilbertBimodule.lean)).
- **Bounded para-linear & real-Hilbert operators**: `RightParaLinearMap`, `ContinuousRightParaLinearMap` (`H →L[ℝ] H` + `IsRightParaLinear`), Mathlib's `IsCompactOperator`, `Submodule.starProjection`, `IsStarProjection`, `IsSelfAdjoint`, and `IsIdempotentElem`.
- **Spectral domain algebra `ℛ`**: `BoundedOctFun S` (`lp (fun _ : S ↦ DivisionOctonionReal) ∞`) on `spectralSet lam := insert 0 (Set.range lam)` ([`SpectrumAlgebra.lean`](Papers/arxiv_2512_04707/SpectrumAlgebra.lean)).

## Module Inventory & TeX Correspondence (`251103Oselfadjoint.tex`)

| Module | LOC | Source Sections / Results | Main Formalized Declarations (`Papers.arxiv_2512_04707`) |
|---|---|---|---|
| [`Basic.lean`](Papers/arxiv_2512_04707/Basic.lean) | 648 | Sec 2.1–2.2 (`L271–L330`) | `octRe`, `octBasis`, `octBasis_mul_fano`, `RightOctModule`, `LeftOctModule`, `OctBimodule`, Kleinfeld Theorem 2.1 (`kleinfeld_octBimodule`), `oct_five_term` |
| [`RealPart.lean`](Papers/arxiv_2512_04707/RealPart.lean) | 867 | Sec 2.2, Prop 2.3 (`L332–L349`) | `reSubmodule`, `commCenterSubmodule`, `reSubmodule_eq_commCenterSubmodule`, `reProj`, `reProj_mem`, `eq_sum_reProj_octBasis`, `octBimoduleTensorEquiv` |
| [`ParaLinear.lean`](Papers/arxiv_2512_04707/ParaLinear.lean) | 1354 | Sec 2.3 & 5.1 (`L350–L409`, `L804–L839`) | `secondRightAssoc`, `secondLeftAssoc`, `RightParaLinearMap`, `isRightParaLinear_tfae` (Thm 2.5), `RightParaLinearMap.paraCompRe_eq_zero_iff` (Lem 2.6), `instOctBimoduleRightParaLinearMap` (Thm 2.7), `mem_reSubmodule_rightParaLinearMap_iff` (Eq. (5.2)), identities (5.3)–(5.7) & Lem 5.1 |
| [`RegularComposition.lean`](Papers/arxiv_2512_04707/RegularComposition.lean) | 898 | Sec 3 & 5.2 (`L552–L680`, `L935–L992`) | `leftMulParaMap`, `regComp`, `compAssoc`, `compAssoc_eq_sum` (Lem 3.3 + Erratum #4), `compAssoc_vanishing` (Lem 3.5), `reProj_regComp_assoc_eq_zero` (Eq. (5.9)), `regComp_leftMulParaMap_right` (Lem 3.6 + Erratum #5), `isRightParaLinear_regCompParaLinear_left` / `isLeftParaLinear_regCompParaLinear_right` |
| [`HilbertBimodule.lean`](Papers/arxiv_2512_04707/HilbertBimodule.lean) | 1237 | Sec 2.4–2.5 (`L411–L550`) | `PreHilbertRightOctModule`, `DivisionOctonionReal`/`EuclideanOctSpace`/`lp 2` instances, `octInnerAssoc` (Lem 2.9 + Erratum #1), `riesz_representation_rightParaLinear` (Thm 2.10 + Erratum #2), `octInner_eq_sum_reSubmodule` (Thm 2.11), `octInner_octSMulLeft_right` (Lem 2.12 + Erratum #3), Lem 2.13 |
| [`Adjoint.lean`](Papers/arxiv_2512_04707/Adjoint.lean) | 1110 | Sec 4 (`L682–L798`) | `ContinuousRightParaLinearMap`, `tripleAssoc`, `paraAdjoint`, `octInner_paraAdjoint_right` (Eq. (4.1) + Erratum #6), `paraAdjoint_eq_adjoint` (Rem 4.2), `tripleAssoc_symm` (Lem 4.4), `isRightParaLinear_paraAdjoint` (Thm 4.5) |
| [`Polarization.lean`](Papers/arxiv_2512_04707/Polarization.lean) | 1135 | Sec 6 & Lem 7.7 (`L1140–L1378`, `L1444–L1512`) | `octIm`, `unitImaginarySphere`, `sliceSubspace`, `sliceCone`, `octonionic_polarization` (Thm 6.2), `polarSym_id_of_mem_reSubmodule` / `polarA_id_of_mem_reSubmodule` / `polarB_id_of_mem_reSubmodule` / `polarC_id_of_mem_reSubmodule` (Ex 6.3), `general_polarization_decomp` / `quadForm_eq_zero_on_sliceCone_iff` (Cor 6.5), `polarSym_octSMulRight_add_swap` (Lem 7.7) |
| [`WeakAssocBasis.lean`](Papers/arxiv_2512_04707/WeakAssocBasis.lean) | 1406 | Sec 8.3 (`L1578–L1606`) | `octSpan`, `IsOctOrthonormal`, `IsWeakAssocOrthonormal`, `IsWeakAssocOrthonormalBasis`, `IsWeakAssocOrthonormalBasis.hasSum_octInner` & `IsWeakAssocOrthonormalBasis.hasSum_norm_octInner_sq` (Thm 8.6 Parseval's identity), `maximal_weakAssocOrthonormal_not_parseval_counterexample` (Erratum #7) |
| [`BanachAlgebra.lean`](Papers/arxiv_2512_04707/BanachAlgebra.lean) | 1466 | Sec 5 (`L799–L1139`) | `instCompleteSpaceContinuousRightParaLinearMap` (Thm 5.2), `instNormedOctBimoduleContinuousRightParaLinearMap` (Thm 5.3), `OctAlgebra` (Def 5.4), `instOctAlgebraContinuousRightParaLinearMap` (Thm 5.6), `ContinuousRightParaLinearMap.norm_regComp_le` (`8‖S‖‖T‖`) & `RescaledParaAlg.norm_octMul_le` (Thm 5.7), `OctInvolutiveAlgebra` (Def 5.8, Thm 5.9), `real_inner_compAssoc_adjoint_duality` (Cor 5.10) |
| [`SelfAdjoint.lean`](Papers/arxiv_2512_04707/SelfAdjoint.lean) | 1467 | Sec 7 & 8.1–8.2 (`L1379–L1577`, `L1607–L1686`) | `IsParaSelfAdjoint` (Def 7.1), `isRightOctLinear_selfAdjoint_tfae` (Lem 7.3), `paraSelfAdjoint_octLinear_tfae` (Lem 7.4), `isParaSelfAdjoint_iff_sliceCone_real` (Thm 7.6), `IsStrongEigenpair` (Def 8.1), `hermitianMat2Op` (Ex 8.3), `strongEigenvalue_eq_octRe_smul_one` (Cor 8.4), `eigenpair_octInner_eq_zero` / `eigenpair_unit_orthonormal` (Thm 8.7 + Erratum #8) |
| [`Projections.lean`](Papers/arxiv_2512_04707/Projections.lean) | 630 | Sec 9 & Eq. (10.1) (`L1687–L1793`, `L1919–L1921`) | `sliceProj`, `isRightParaLinear_sliceProjRaw`, `isParaSelfAdjoint_sliceProj`, `isStarProjection_sliceProj`, `sliceProj_regComp_self`, `sliceProj_ker_eq`, `sliceProj_range_eq` (Thm 9.1), `sliceProj_necessity_counterexample` (Rem 9.2), `IsParaSelfAdjoint.regComp_sliceProj_eq` (Thm 9.3), `sliceProj_regComp_of_octInner_eq_zero` (Eq. (10.1)) |
| [`SpectralDecomposition.lean`](Papers/arxiv_2512_04707/SpectralDecomposition.lean) | 1222 | Sec 10.1–10.2 (`L1794–L1883`) | `octEigenspace`, `IsStandardStrongEigenvalue` (Def 10.1 + Erratum #9a), `AllEigenvaluesStandardStrong`, `hilbert_schmidt_spectral_decomp` (Thm 10.2 Hilbert–Schmidt theorem), `isStrongEigenpair_of_hasSum_sliceProj` (Rem 10.3), `isStandardStrongEigenvalue_zero_closure_counterexample` |
| [`FiniteRankSpectral.lean`](Papers/arxiv_2512_04707/FiniteRankSpectral.lean) | 779 | Sec 10.3 (`L1884–L1928`) | `IsRightOctClosedRange`, `IsFiniteRank`, `finrank_range_eq_eight_mul`, `IsFiniteRank.isCompactOperator`, `finiteRank_spectral_decomp` (Thm 10.5), `finiteRank_spectral_decomp_distinct` (Cor 10.6), Erratum #9b counterexamples, `isFiniteRank_hermitianMat2Op` |
| [`SpectrumAlgebra.lean`](Papers/arxiv_2512_04707/SpectrumAlgebra.lean) | 634 | Sec 11.1 (`L1935–L1960`) | `spectralSet`, `isCompact_spectralSet`, `BoundedOctFun`, `instOctAlgebraBoundedOctFun`, `instOctInvolutiveAlgebraBoundedOctFun`, `norm_octMul_le` (`C = 1`), `BoundedOctFun.coord`, `BoundedOctFun.powVar` |
| [`FunctionalCalculus.lean`](Papers/arxiv_2512_04707/FunctionalCalculus.lean) | 1461 | Sec 11.2 & 11.3(5) (`L1962–L1982`, `L2010–L2017`) | `kerProj` (`P_0`), `kerProj_add_tsum_sliceProj`, `rightFuncCalc` (`Φ`), `leftFuncCalc` (`Ψ`), `hasSum_rightFuncCalc`, `hasSum_leftFuncCalc`, `norm_rightFuncCalc_le`, `norm_leftFuncCalc_le` (Thm 11.2(5)) |
| [`FunctionalCalculusProperties.lean`](Papers/arxiv_2512_04707/FunctionalCalculusProperties.lean) | 1047 | Sec 11.3(1)–(4) (`L1988–L2088`) | `rightFuncCalc_powVar`, `leftFuncCalc_powVar` (Thm 11.2(1)), `rightFuncCalc_add`, `reProj_rightFuncCalc_octSMulRight_sub`, `leftFuncCalc_add`, `reProj_octSMulLeft_sub_leftFuncCalc` (Thm 11.2(2)), `reProj_rightFuncCalc_octMul`, `reProj_leftFuncCalc_octMul` (Thm 11.2(3)), `rightFuncCalc_octInv`, `leftFuncCalc_octInv` (Thm 11.2(4)) |
| [`FunctionalCalculusUniqueness.lean`](Papers/arxiv_2512_04707/FunctionalCalculusUniqueness.lean) | 1498 | Sec 11.4 (`L2090–L2113`) | `reProj_leftFuncCalc_octMul_left`, `rightFuncCalc_eq_of_spectralDecomp_continuousOn` (Stone–Weierstrass), `rightFuncCalc_eq_of_spectralDecomp`, `leftFuncCalc_eq_of_spectralDecomp` (Thm 11.3 basis-independence for all `f ∈ ℛ`) |
| [`FunctionalCalculusCounterexamples.lean`](Papers/arxiv_2512_04707/FunctionalCalculusCounterexamples.lean) | 958 | Sec 11.5 (`L2115–L2125`) & Sec 11 Errata | `rightFuncCalc_not_homomorphism_witness`, `leftFuncCalc_non_commuting_without_reProj_witness`, `rightFuncCalc_ne_leftFuncCalc_witness`, `rightFuncCalc_norm_gt_witness` (Rem 11.4), `not_hasSum_sliceProj_opNorm_kerProj` (Erratum #10), `indicator_zero_not_approx_by_polynomial` (Erratum #11) |

## Non-Vacuity & Witness Checks

Every non-trivial operator hypothesis and theorem family is witnessed by explicit concrete inhabitants rather than vacuous assumptions:
- `EuclideanOctSpace 2` with `hermitianMat2Op t s p` witnesses `IsParaSelfAdjoint`, `IsCompactOperator`, `IsFiniteRank`, and `AllEigenvaluesStandardStrong` ([`SelfAdjoint.lean`](Papers/arxiv_2512_04707/SelfAdjoint.lean), [`SpectralDecomposition.lean`](Papers/arxiv_2512_04707/SpectralDecomposition.lean), [`FiniteRankSpectral.lean`](Papers/arxiv_2512_04707/FiniteRankSpectral.lean)).
- `EuclideanOctSpace 2` with orthonormal basis `{cexZPos (), cexZKer ()}` (`λ = 1, 0`) witnesses `IsWeakAssocOrthonormalBasis`, `rightFuncCalc_not_homomorphism_witness`, `leftFuncCalc_non_commuting_without_reProj_witness`, `rightFuncCalc_ne_leftFuncCalc_witness`, and `rightFuncCalc_norm_gt_witness` ([`FunctionalCalculusCounterexamples.lean`](Papers/arxiv_2512_04707/FunctionalCalculusCounterexamples.lean)).
- `lp (fun _ : ℕ ↦ DivisionOctonionReal) 2` witnesses infinite-dimensional slice projections (`allEigenvaluesStandardStrong_sliceProj` in [`SpectralDecomposition.lean`](Papers/arxiv_2512_04707/SpectralDecomposition.lean), and `not_hasSum_sliceProj_opNorm_kerProj` in [`FunctionalCalculusCounterexamples.lean`](Papers/arxiv_2512_04707/FunctionalCalculusCounterexamples.lean)).

## Formalization Notes

While faithfully formalizing every definition and theorem of `arXiv:2512.04707v1`, 11 minor sign, operand-order, or hypothesis-omission discrepancies (`Errata #1`–`#11`) were identified and resolved, each accompanied by an explicit Lean disproof of the verbatim text formulation in [Formalization Notes](#formalization-notes).

All notes below pertain strictly to the staged version `arXiv:2512.04707v1` (`251103Oselfadjoint.tex`, submitted `2025-12-04`). In every case, the formalization proves both the corrected statement and an explicit Lean counterexample documenting the discrepancy in the source formulation.

### Erratum #1: Sign of the Inner-Product Associator `B_p(u, v)` (Lemma 2.9(1))
- **Source location**: `251103Oselfadjoint.tex:443` (Lemma 2.9)
- **Source statement**: Writes $B_p(u, v) = +\sum_{i=1}^7 \langle u, [v, e_i, p] \rangle_{\mathbb{R}} e_i$.
- **Correction**: Direct evaluation on orthogonal unit vectors gives
  $$B_p(u, v) = -\sum_{i=1}^7 \langle u, [v, e_i, p] \rangle_{\mathbb{R}} e_i,$$
  preserving skew-symmetry $B_p(u, v) = -B_p(v, u)$ (`251103Oselfadjoint.tex:446`).
- **Lean theorems**: Corrected formula `octInnerAssoc_eq_neg_sum` and explicit counterexample `octInnerAssoc_paper_sign_counterexample` (`(u, v, p) = (e_1, e_2, e_4)` in `DivisionOctonionReal`) in [`HilbertBimodule.lean`](Papers/arxiv_2512_04707/HilbertBimodule.lean).

### Erratum #2: Inner-Product Order in the Riesz Representation Theorem (Theorem 2.10)
- **Source location**: `251103Oselfadjoint.tex:460` (Theorem 2.10)
- **Source statement**: Writes $f(x) = \langle x, z \rangle$ for all $x \in H$.
- **Correction**: Because $\langle x, z \rangle$ is conjugate-linear (anti-right-para-linear) in $x$ while $\langle z, x \rangle$ is right para-linear in $x$, the Riesz representation of a bounded right para-linear functional $f : H \to \mathbb{O}$ satisfies $f(x) = \langle z, x \rangle$.
- **Lean theorems**: Corrected theorem `riesz_representation_rightParaLinear` and explicit counterexample `riesz_paper_order_counterexample` in [`HilbertBimodule.lean`](Papers/arxiv_2512_04707/HilbertBimodule.lean).

### Erratum #3: Sign in the Adjoint Formula for Left Scalar Multiplication (Lemma 2.12(2))
- **Source location**: `251103Oselfadjoint.tex:491` (Lemma 2.12)
- **Source statement**: Writes $\langle u, \bar{p} v \rangle = \langle p u, v \rangle + B_p(u, v)$.
- **Correction**: Moving $\bar{p}$ from the right slot of the octonionic inner product to the left slot subtracts the inner-product associator:
  $$\langle u, \bar{p} v \rangle = \langle p u, v \rangle - B_p(u, v).$$
- **Lean theorems**: Corrected identity `octInner_octSMulLeft_right` and explicit counterexample `octInner_octSMulLeft_paper_sign_counterexample` (`(u, v, p) = (e_1, e_2, e_4)`) in [`HilbertBimodule.lean`](Papers/arxiv_2512_04707/HilbertBimodule.lean).

### Erratum #4: Right Para-Linearity Hypothesis in the Composition Associator Formula (Lemma 3.3)
- **Source location**: `251103Oselfadjoint.tex:603` (Lemma 3.3)
- **Source statement**: States $[f, g, x] = \sum_{i=0}^7 e_i \operatorname{Re}(f(B_{e_i}(g, x)))$ without restricting $f$ to be right para-linear.
- **Correction**: The identity relies on `f` being right para-linear (`f ∈ RightParaLinearMap M' M''`); when `f` is merely $\mathbb{R}$-linear (for instance `f = reProj` on $\mathbb{O}$ and `g = LinearMap.id`), no right para-linear map $h$ satisfies $\operatorname{Re} h(x) = \operatorname{Re}(f(g(x)))$ with $(h - f \circ g)(e_1) = \sum_{i=0}^7 e_i \operatorname{Re} f(B_{e_i}(g, e_1))$.
- **Lean theorems**: Corrected identity `compAssoc_eq_sum` and explicit counterexample `compAssoc_formula_counterexample_non_paraLinear` in [`RegularComposition.lean`](Papers/arxiv_2512_04707/RegularComposition.lean).

### Erratum #5: Left vs. Right Action Order for `f ⊚ L_p` (Lemma 3.6, Eq. (3.5))
- **Source location**: `251103Oselfadjoint.tex:673` (Lemma 3.6)
- **Source statement**: Writes $f \circledcirc L_p = p \odot f$.
- **Correction**: On $u \in \operatorname{Re} M$, $(f \circledcirc L_p)(u) = f(p u) = f(u p) = f(u) p = (f \odot p)(u)$, whereas $(p \odot f)(u) = p f(u) \neq f(u) p$ when $p$ and $f(u)$ do not commute; thus
  $$f \circledcirc L_p = f \odot p \quad (\text{while } L_p \circledcirc f = p \odot f).$$
- **Lean theorems**: Corrected identity `regComp_leftMulParaMap_right` and explicit counterexample `regComp_leftMulParaMap_right_counterexample` in [`RegularComposition.lean`](Papers/arxiv_2512_04707/RegularComposition.lean).

### Erratum #6: Sign of `[y, T, x]` in the Adjoint Operator Identity (Eq. (4.1))
- **Source location**: `251103Oselfadjoint.tex:694,704` (Eq. (4.1))
- **Source statement**: Writes $\langle x, T^* y \rangle = \langle T x, y \rangle + [y, T, x]$.
- **Correction**: Consistency with $\langle x, T^* y \rangle_{\mathbb{R}} = \langle T x, y \rangle_{\mathbb{R}}$ and $[y, T, x] = \sum_{i=1}^7 \langle y, (T x) e_i - T(x e_i) \rangle_{\mathbb{R}} e_i = -\sum_{i=1}^7 \langle T(x e_i) - (T x) e_i, y \rangle_{\mathbb{R}} e_i$ fixes the minus sign:
  $$\langle x, T^* y \rangle = \langle T x, y \rangle - [y, T, x].$$
- **Lean theorems**: Corrected identity `octInner_paraAdjoint_right` and explicit counterexample `adjoint_def_paper_sign_counterexample` in [`Adjoint.lean`](Papers/arxiv_2512_04707/Adjoint.lean).

### Erratum #7: Inclusion-Maximality vs. Completeness for Weak Associative Orthonormal Sets (Definition 8.5 & Theorem 8.6)
- **Source location**: `251103Oselfadjoint.tex:1589,1598-1603` (Definition 8.5 & Theorem 8.6)
- **Source statement**: Defines a weak associative orthonormal *basis* via inclusion-maximality as a weak associative orthonormal set and asserts Parseval's identity for any such basis.
- **Correction**: Inclusion-maximality among weak associative orthonormal sets does not imply orthogonal completeness (`∀ y, (∀ i, ⟨v i, y⟩ = 0) → y = 0`) or Parseval's identity: in `EuclideanOctSpace 9` ($\mathbb{O}^9$, real dimension $72$), extending the $5$-element non-associative seed family `seedVec` yields a finite maximal weak associative orthonormal set `s` of cardinality `s.card ≤ 7` ($< 9$), together with a nonzero unit vector `x ∈ EuclideanOctSpace 9` satisfying `octInner u x = 0` for all `u ∈ s`, so both Parseval expansion and Parseval's norm-squared identity fail. Completeness (`IsWeakAssocOrthonormalBasis`) must therefore be stated via vanishing orthogonal complement (`∀ y, (∀ i, octInner (v i) y = 0) → y = 0`), under which Parseval's identity holds unconditionally.
- **Lean theorems**: Definition `IsWeakAssocOrthonormalBasis`, Parseval theorems `IsWeakAssocOrthonormalBasis.hasSum_octInner` / `IsWeakAssocOrthonormalBasis.hasSum_norm_octInner_sq`, and counterexample `maximal_weakAssocOrthonormal_not_parseval_counterexample` in [`WeakAssocBasis.lean`](Papers/arxiv_2512_04707/WeakAssocBasis.lean).

### Erratum #8: Unit-Norm Normalization in Eigenvector Orthonormality (Theorem 8.7(3))
- **Source location**: `251103Oselfadjoint.tex:1608,1612` (Theorem 8.7)
- **Source statement**: Asserts that distinct strong eigenvectors $z_1, z_2$ form a weak associative *orthonormal* set without requiring $\|z_k\| = 1$.
- **Correction**: Distinct strong eigenvectors satisfy $\langle z_1, z_2 \rangle = 0$ and vanishing cross-associator $[p, z_1, z_2] = 0$, while unit-norm normalization $\|z_k\| = 1$ is required for weak associative *orthonormality*.
- **Lean theorems**: Corrected theorem `eigenpair_unit_orthonormal` and counterexample `eigenpair_unnormalized_not_unit_counterexample` in [`SelfAdjoint.lean`](Papers/arxiv_2512_04707/SelfAdjoint.lean).

### Erratum #9: Infinite-Dimensional Kernel Closure (Def 10.1) and Unit/Nonzero Hypotheses (Thm 10.5 & Cor 10.6)
- **Source location**:
  - **#9a**: `251103Oselfadjoint.tex:1810` (Definition 10.1)
  - **#9b**: `251103Oselfadjoint.tex:1893,1908` (Theorem 10.5 & Corollary 10.6)
- **Source statements & corrections**:
  - **#9a**: Definition 10.1 writes $\operatorname{Ker}(T - \lambda I) = \operatorname{span}_{\mathbb{O}}\{z\}$ algebraically rather than topologically closed. When $\dim \operatorname{Ker}(T - \lambda I) = \infty$ (e.g., $\lambda = 0$ for an infinite-dimensional compact operator), algebraic `octSpan z` is strictly smaller than `(octSpan z).topologicalClosure`; the faithful completeness statement uses `(octSpan z).topologicalClosure`.
  - **#9b**: Theorem 10.5 and Corollary 10.6 omit explicit $\|z_k\| = 1$ normalization for the basis of slice projections $P_{z_k}$ and omit $\lambda_k \neq 0$ in the $n$-dimensional distinct-eigenvalue formulation (if rank $T = n$ and $\lambda_k = 0$ is included among the $n$ eigenvalues, at most $n - 1$ nonzero eigenvalues remain).
- **Lean theorems**:
  - **#9a**: `IsStandardStrongEigenvalue` and `isStandardStrongEigenvalue_zero_closure_counterexample` in [`SpectralDecomposition.lean`](Papers/arxiv_2512_04707/SpectralDecomposition.lean).
  - **#9b**: `finiteRank_spectral_decomp`, `finiteRank_spectral_decomp_distinct`, `finiteRank_unnormalized_counterexample`, and `finiteRank_zero_eigenvalue_counterexample` in [`FiniteRankSpectral.lean`](Papers/arxiv_2512_04707/FiniteRankSpectral.lean).

### Erratum #10: Strong Pointwise Convergence vs. Operator-Norm Convergence in Section 11.2
- **Source location**: `251103Oselfadjoint.tex:1965,1974` (Definition 11.1)
- **Source statement**: States that the projection series $P_0 = \sum_{\alpha \in \Lambda} P_{z_\alpha}$ and $\Phi(f) = (P_0 \odot f(0)) + \sum_{i=1}^\infty (P_{z_i} \odot f(\lambda_i))$ converge uniformly in norm.
- **Correction**: Since each nonzero rank-one slice projection $P_{e_n}$ satisfies $\|P_{e_n}\| = 1$ in operator norm, the series do not converge in $\mathscr{B}_{\mathcal{RO}}(H)$ operator norm whenever $\dim H = \infty$; rather, they converge unconditionally strongly (pointwise in $H$, via Parseval's Theorem), giving well-defined bounded para-linear operators `kerProj`, `rightFuncCalc`, and `leftFuncCalc`.
- **Lean theorems**: Strong series theorems `hasSum_kerProj_apply`, `hasSum_rightFuncCalc`, `hasSum_leftFuncCalc` in [`FunctionalCalculus.lean`](Papers/arxiv_2512_04707/FunctionalCalculus.lean) and operator-norm non-summability witness `not_hasSum_sliceProj_opNorm_kerProj` in [`FunctionalCalculusCounterexamples.lean`](Papers/arxiv_2512_04707/FunctionalCalculusCounterexamples.lean).

### Erratum #11: Polynomial Approximation Domain in Theorem 11.3
- **Source location**: `251103Oselfadjoint.tex:2101` (Theorem 11.3)
- **Source statement**: Proves basis independence of $\Phi(f)$ for arbitrary $f \in \operatorname{Re}\mathcal{R}$ by uniformly approximating $f$ on $\sigma(T)$ by real polynomials.
- **Correction**: On an infinite compact spectrum such as $\sigma(T) = \{0\} \cup \{(n+1)^{-1} : n \in \mathbb{N}\}$, discontinuous bounded functions like $\mathbf{1}_{\{0\}} \in \operatorname{Re}\mathcal{R}$ cannot be uniformly approximated by real polynomials. Uniform Stone–Weierstrass polynomial approximation proves basis independence on $C(\sigma(T), \mathbb{O})$ (`rightFuncCalc_eq_of_spectralDecomp_continuousOn`), whereas full basis independence for all bounded functions $f \in \mathcal{R}$ holds via orthogonal spectral eigenspace projections.
- **Lean theorems**: Both `rightFuncCalc_eq_of_spectralDecomp_continuousOn` and unconditional `rightFuncCalc_eq_of_spectralDecomp` / `leftFuncCalc_eq_of_spectralDecomp` in [`FunctionalCalculusUniqueness.lean`](Papers/arxiv_2512_04707/FunctionalCalculusUniqueness.lean), and the polynomial non-approximability counterexample `indicator_zero_not_approx_by_polynomial` in [`FunctionalCalculusCounterexamples.lean`](Papers/arxiv_2512_04707/FunctionalCalculusCounterexamples.lean).
