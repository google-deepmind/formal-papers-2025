module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anum Fatima, Gesine Reinert, "A Pure
   Hypothesis Test for Inhomogeneous Random Graph Models Based on a Kernelised Stein
   Discrepancy", arXiv:2505.21580 (v3), https://arxiv.org/abs/2505.21580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21580.KernelStatistic

import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Product Graph RKHSs, Gaussian Histogram Kernels, and Stein Kernel Factorization

This module formalizes product graph reproducing kernel Hilbert spaces (RKHSs), the concrete
Moore–Aronszajn construction of product and Gaussian vertex-edge histogram graph RKHSs, and the
exact off-diagonal and diagonal factorizations of the IRG Stein kernel Gram matrix
`irgSteinKernelMatrix` from Anum Fatima and Gesine Reinert, *A Pure Hypothesis Test for
Inhomogeneous Random Graph Models Based on a Kernelised Stein Discrepancy* (`arXiv:2505.21580v3`).

## Main declarations

- **Product and Gaussian graph RKHSs**:
  `siteKernel_symm`, `IsProductGraphRKHS`, `IsProductGraphRKHS.of_unit_diag`,
  `IsProductGraphRKHS.norm_siteKerFun_sub_sq`, `IsProductGraphRKHS.neg_one_le_siteKernel`,
  `IsProductGraphRKHS.siteKernel_lt_one`, `ProductGraphRKHS`, `productGraphRKHS_kernel_apply`,
  `isProductGraphRKHS_productGraphRKHS`, `IsProductGraphRKHS.equivProductGraphRKHS`,
  `GaussianSiteRKHS`, `GaussianGraphRKHS`, `gaussianGraphRKHS_kernel_apply`,
  `isProductGraphRKHS_gaussianGraphRKHS`.
- **Stein kernel Gram matrix factorization**:
  `siteKernelDiff`, `irgSiteFactor`, `irgSiteFactor_eq_sub_indicator_mul`, `irgSiteMean`,
  `irgSiteCentered`, `irgSiteFactor_eq_mean_add_centered`, `irgSteinKernelMatrix_eq_mul_of_ne`,
  `irgSteinKernelMatrix_diag`, `irgSteinKernelMatrix_diag_eq_cases`,
  `irgSteinKernelMatrix_diag_eq_neg_mean_sub_two_centered`,
  `exists_gaussianGraphRKHS_diag_ne_sub_formula`.

## Source correspondence

`Paper_arXiv.tex` (`arXiv:2505.21580v3`):
- Section 5 (`\label{ass:kernel}`, lines 405–419): `IsProductGraphRKHS`, `ProductGraphRKHS`,
  `GaussianGraphRKHS`, `gaussianGraphRKHS_kernel_apply`, `isProductGraphRKHS_gaussianGraphRKHS`.
- Section A (`\eqref{eq:hss}`, `\eqref{eq:f}`, `\eqref{eq:equals}`, `\eqref{eq:norms}`,
  `\eqref{eq:fexpression}`, lines 683–782): `siteKernelDiff`, `irgSiteFactor`,
  `irgSiteFactor_eq_sub_indicator_mul`, `irgSiteMean`, `irgSiteCentered`,
  `irgSteinKernelMatrix_eq_mul_of_ne`, `irgSteinKernelMatrix_diag`,
  `irgSteinKernelMatrix_diag_eq_cases`, `irgSteinKernelMatrix_diag_eq_neg_mean_sub_two_centered`.

## Formalization Notes

In `arXiv:2505.21580v3` Section A `\eqref{eq:equals}`–`\eqref{eq:norms}` (p. 14, lines 743–753),
the `x_s = 1` diagonal branch carries a minus sign (`-x_s (1 - p_s)^2 g_s(1)`) and an extra factor
`l_s(x_s, ·)` inside the site norm. Because `irgSteinKernelMatrix H p G s s` is a squared norm in
`H`, it is nonnegative for every graph and strictly positive on `GaussianGraphRKHS (Fin 2) 1` at
`G = ⊤` (`x_s = 1`) and `p ≡ 1/4` (`exists_gaussianGraphRKHS_diag_ne_sub_formula`). The exact
evaluation `2 (1 - l_s(1, 0)) (p_s - x_s)^2` is proved in `irgSteinKernelMatrix_diag` and
`irgSteinKernelMatrix_diag_eq_cases`.
-/

@[expose] public section

namespace Papers.arxiv_2505_21580

open SimpleGraph
open scoped Finset InnerProductSpace ComplexOrder

/-! ### 1. Product Graph RKHSs and Gaussian Vertex-Edge Histogram Kernels -/

section ProductRKHS

private lemma inner_kerFun_one_eq_kernel {X : Type*}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (x y : X) :
    ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ = RKHS.kernel H x y 1 := by
  rw [RKHS.kerFun_inner, RKHS.kerFun_apply]
  simp

private lemma scalar_rkhs_kernel_symm {X : Type*}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (x y : X) :
    RKHS.kernel H x y 1 = RKHS.kernel H y x 1 := by
  rw [← inner_kerFun_one_eq_kernel, real_inner_comm, inner_kerFun_one_eq_kernel]

/-- Symmetry `l_s(1, 0) = l_s(0, 1)` of any real-valued site reproducing kernel on `Bool`. -/
theorem siteKernel_symm {V : Type*}
    (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (s : Sym2 V) :
    RKHS.kernel (H_s s) true false 1 = RKHS.kernel (H_s s) false true 1 :=
  scalar_rkhs_kernel_symm (H_s s) true false

/-- Product-kernel structural hypotheses on a graph RKHS `H` over `SimpleGraph V` associated with a
family of site RKHSs `H_s` on `Bool` indexed by unordered vertex pairs: product kernel
factorization over `nonDiagSym2Finset V`, unit site diagonals, non-zero site feature differences,
and uniform off-diagonal sign across sites. -/
structure IsProductGraphRKHS {V : Type*} [Fintype V] [DecidableEq V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] : Prop where
  /-- Product kernel factorization over all non-diagonal unordered pairs `s ∈ E`. -/
  kernel_eq_prod :
    ∀ (G G' : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] [DecidablePred (· ∈ G'.edgeSet)],
      RKHS.kernel H G G' 1 =
        ∏ s ∈ nonDiagSym2Finset V,
          RKHS.kernel (H_s s) (decide (s ∈ G.edgeSet)) (decide (s ∈ G'.edgeSet)) 1
  /-- Unit site diagonal `l_s(b, b) = 1` on every non-diagonal pair `s`. -/
  siteKernel_diag :
    ∀ s ∈ nonDiagSym2Finset V, ∀ b : Bool, RKHS.kernel (H_s s) b b 1 = 1
  /-- Non-degenerate site feature difference `l_s(1, ·) ≠ l_s(0, ·)` on every non-diagonal pair. -/
  siteKerFun_ne :
    ∀ s ∈ nonDiagSym2Finset V, RKHS.kerFun (H_s s) true 1 ≠ RKHS.kerFun (H_s s) false 1
  /-- Uniform strict sign of `l_s(1, 0) - l_s(0, 0)` across all non-diagonal pairs `s, s'`. -/
  siteKernel_diff_same_sign :
    ∀ s ∈ nonDiagSym2Finset V, ∀ s' ∈ nonDiagSym2Finset V,
      0 < (RKHS.kernel (H_s s) true false 1 - RKHS.kernel (H_s s) false false 1) *
        (RKHS.kernel (H_s s') true false 1 - RKHS.kernel (H_s s') false false 1)

private lemma norm_kerFun_true_sub_false_sq_of_unit_diag
    {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℝ K₀] [CompleteSpace K₀]
    [RKHS ℝ K₀ Bool ℝ] (hdiag : ∀ b : Bool, RKHS.kernel K₀ b b 1 = 1) :
    ‖RKHS.kerFun K₀ true 1 - RKHS.kerFun K₀ false 1‖ ^ 2 =
      2 * (1 - RKHS.kernel K₀ true false 1) := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [inner_kerFun_one_eq_kernel, hdiag true, hdiag false,
    scalar_rkhs_kernel_symm K₀ false true]
  ring

section Consequences

variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (SimpleGraph V) ℝ]
  {H_s : Sym2 V → Type*} [∀ s, NormedAddCommGroup (H_s s)]
  [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
  [∀ s, RKHS ℝ (H_s s) Bool ℝ]

/-- Smart constructor for `IsProductGraphRKHS`: uniform off-diagonal sign follows automatically
from unit site diagonals and non-zero site feature differences. -/
theorem IsProductGraphRKHS.of_unit_diag
    (hprod : ∀ (G G' : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)]
      [DecidablePred (· ∈ G'.edgeSet)],
      RKHS.kernel H G G' 1 =
        ∏ s ∈ nonDiagSym2Finset V,
          RKHS.kernel (H_s s) (decide (s ∈ G.edgeSet)) (decide (s ∈ G'.edgeSet)) 1)
    (hdiag : ∀ s ∈ nonDiagSym2Finset V, ∀ b : Bool, RKHS.kernel (H_s s) b b 1 = 1)
    (hne : ∀ s ∈ nonDiagSym2Finset V, RKHS.kerFun (H_s s) true 1 ≠ RKHS.kerFun (H_s s) false 1) :
    IsProductGraphRKHS H H_s := by
  refine ⟨hprod, hdiag, hne, fun s hs s' hs' ↦ ?_⟩
  have hneg : ∀ t ∈ nonDiagSym2Finset V,
      RKHS.kernel (H_s t) true false 1 - RKHS.kernel (H_s t) false false 1 < 0 := fun t ht ↦ by
    have hpos : 0 < ‖RKHS.kerFun (H_s t) true 1 - RKHS.kerFun (H_s t) false 1‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne t ht)))
    rw [norm_kerFun_true_sub_false_sq_of_unit_diag (hdiag t ht)] at hpos
    rw [hdiag t ht false]
    linarith
  exact mul_pos_of_neg_of_neg (hneg s hs) (hneg s' hs')

/-- Norm-squared identity `‖l_s(1, ·) - l_s(0, ·)‖² = 2 (1 - l_s(1, 0))`. -/
theorem IsProductGraphRKHS.norm_siteKerFun_sub_sq
    (hH : IsProductGraphRKHS H H_s) {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) :
    ‖RKHS.kerFun (H_s s) true 1 - RKHS.kerFun (H_s s) false 1‖ ^ 2 =
      2 * (1 - RKHS.kernel (H_s s) true false 1) :=
  norm_kerFun_true_sub_false_sq_of_unit_diag (hH.siteKernel_diag s hs)

/-- Lower bound `-1 ≤ l_s(1, 0)` for every `s ∈ nonDiagSym2Finset V` under `IsProductGraphRKHS`. -/
theorem IsProductGraphRKHS.neg_one_le_siteKernel
    (hH : IsProductGraphRKHS H H_s) {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) :
    -1 ≤ RKHS.kernel (H_s s) true false 1 := by
  have hnn : 0 ≤ ‖RKHS.kerFun (H_s s) true 1 + RKHS.kerFun (H_s s) false 1‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right] at hnn
  simp only [inner_kerFun_one_eq_kernel, hH.siteKernel_diag s hs true,
    hH.siteKernel_diag s hs false, (siteKernel_symm H_s s).symm] at hnn
  linarith

/-- Strict upper bound `l_s(1, 0) < 1` for `s ∈ nonDiagSym2Finset V` under `IsProductGraphRKHS`. -/
theorem IsProductGraphRKHS.siteKernel_lt_one
    (hH : IsProductGraphRKHS H H_s) {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) :
    RKHS.kernel (H_s s) true false 1 < 1 := by
  have hpos : 0 < ‖RKHS.kerFun (H_s s) true 1 - RKHS.kerFun (H_s s) false 1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hH.siteKerFun_ne s hs)))
  rw [hH.norm_siteKerFun_sub_sq hs] at hpos
  linarith

/-- Unit graph diagonal `K(G, G) = 1` for every `G : SimpleGraph V` under `IsProductGraphRKHS`. -/
theorem IsProductGraphRKHS.graphKernel_diag (hH : IsProductGraphRKHS H H_s) (G : SimpleGraph V) :
    RKHS.kernel H G G 1 = 1 := by
  classical
  rw [hH.kernel_eq_prod G G]
  exact Finset.prod_eq_one fun s hs ↦ hH.siteKernel_diag s hs _

end Consequences

/-- Operator-valued `(ℝ →L[ℝ] ℝ)` matrix associated with a scalar kernel `k : X → X → ℝ`. -/
def scalarKernelMatrix {X : Type*} (k : X → X → ℝ) : Matrix X X (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun x y ↦ k x y • ContinuousLinearMap.id ℝ ℝ

private lemma posSemidef_scalarKernelMatrix {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) :
    (scalarKernelMatrix k).PosSemidef := by
  obtain ⟨hsymm, hquad⟩ := TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mp hk
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y
    have hxy : k y x = k x y := by simpa using hsymm y x
    simp [scalarKernelMatrix, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id,
      hxy]
  · classical
    let e := Fintype.equivFin vv.support
    have hq := hquad (fun i : Fin (Fintype.card vv.support) ↦ (e.symm i).1)
      (fun i ↦ vv (e.symm i).1)
    refine hq.trans_eq ?_
    rw [Finsupp.sum_comm]
    simp only [RCLike.re_to_real, Finsupp.sum, scalarKernelMatrix, Matrix.of_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, smul_eq_mul]
    refine (Fintype.sum_equiv e.symm _ (fun x : vv.support ↦
      ∑ y : vv.support, vv x.1 * (k x.1 y.1 * vv y.1)) fun i ↦ ?_).trans ?_
    · exact Fintype.sum_equiv e.symm _ (fun y : vv.support ↦ vv (e.symm i).1 *
        (k (e.symm i).1 y.1 * vv y.1)) fun j ↦ by ring
    · simp only [Finset.univ_eq_attach]
      rw [Finset.sum_attach vv.support (fun x ↦ ∑ y ∈ vv.support.attach, vv x * (k x y.1 * vv y.1))]
      exact Finset.sum_congr rfl fun x _ ↦
        Finset.sum_attach vv.support (fun y ↦ vv x * (k x y * vv y))

private lemma posSemidef_scalar_rkhs_kernel {X : Type*}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] :
    Matrix.PosSemidef (fun x y : X ↦ RKHS.kernel H x y 1) := by
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun a b ↦ ?_, fun {ι : Type} _ v x ↦ ?_⟩
  · simpa using scalar_rkhs_kernel_symm H a b
  · have hnorm : 0 ≤ ‖∑ i : ι, x i • RKHS.kerFun H (v i) 1‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq, sum_inner] at hnorm
    refine hnorm.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, inner_kerFun_one_eq_kernel, star_trivial]
    ring

section ConstructProduct

variable (V : Type*) [Fintype V] [DecidableEq V]
  (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
  [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
  [∀ s, RKHS ℝ (H_s s) Bool ℝ]

/-- Scalar product reproducing kernel `(G, G') ↦ ∏_{s ∈ E} l_s(1_{s ∈ G}, 1_{s ∈ G'})`. -/
noncomputable def productGraphKernel (G G' : SimpleGraph V) : ℝ :=
  ∏ s ∈ nonDiagSym2Finset V,
    RKHS.kernel (H_s s) (@decide (s ∈ G.edgeSet) (Classical.propDecidable _))
      (@decide (s ∈ G'.edgeSet) (Classical.propDecidable _)) 1

/-- Definitional evaluation of `productGraphKernel` with arbitrary decidability instances. -/
@[simp]
theorem productGraphKernel_apply (G G' : SimpleGraph V)
    [DecidablePred (· ∈ G.edgeSet)] [DecidablePred (· ∈ G'.edgeSet)] :
    productGraphKernel V H_s G G' =
      ∏ s ∈ nonDiagSym2Finset V,
        RKHS.kernel (H_s s) (decide (s ∈ G.edgeSet)) (decide (s ∈ G'.edgeSet)) 1 := by
  unfold productGraphKernel
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  by_cases h1 : s ∈ G.edgeSet <;> by_cases h2 : s ∈ G'.edgeSet <;> simp [h1, h2]

/-- `productGraphKernel V H_s` is positive semidefinite via Schur product stability. -/
theorem posSemidef_productGraphKernel :
    Matrix.PosSemidef (productGraphKernel V H_s) :=
  TauCeti.posSemidef_schur_finset_prod fun s _ ↦
    (posSemidef_scalar_rkhs_kernel (H_s s)).submatrix
      (fun G : SimpleGraph V ↦ @decide (s ∈ G.edgeSet) (Classical.propDecidable _))

/-- Operator-valued kernel matrix wrapping `productGraphKernel V H_s` for `RKHS.OfKernel`. -/
noncomputable def productGraphKernelMatrix :
    Matrix (SimpleGraph V) (SimpleGraph V) (ℝ →L[ℝ] ℝ) :=
  scalarKernelMatrix (productGraphKernel V H_s)

/-- Positive-semidefinite `Fact` instance for `productGraphKernelMatrix V H_s`. -/
instance instFactPosSemidefProductGraphKernelMatrix :
    Fact (productGraphKernelMatrix V H_s).PosSemidef :=
  ⟨posSemidef_scalarKernelMatrix (posSemidef_productGraphKernel V H_s)⟩

/-- Canonical tensor-product graph RKHS on `SimpleGraph V` generated by `H_s` via `RKHS.OfKernel`.
-/
abbrev ProductGraphRKHS : Type _ :=
  RKHS.OfKernel (productGraphKernelMatrix V H_s)

/-- Evaluating `productGraphKernelMatrix V H_s G G'` at `1` returns `productGraphKernel V H_s G G'`.
-/
@[simp]
theorem productGraphKernelMatrix_apply_one (G G' : SimpleGraph V) :
    productGraphKernelMatrix V H_s G G' 1 = productGraphKernel V H_s G G' := by
  simp [productGraphKernelMatrix, scalarKernelMatrix]

/-- Exact reproducing-kernel evaluation of `ProductGraphRKHS V H_s`. -/
theorem productGraphRKHS_kernel_apply (G G' : SimpleGraph V)
    [DecidablePred (· ∈ G.edgeSet)] [DecidablePred (· ∈ G'.edgeSet)] :
    RKHS.kernel (ProductGraphRKHS V H_s) G G' 1 =
      ∏ s ∈ nonDiagSym2Finset V,
        RKHS.kernel (H_s s) (decide (s ∈ G.edgeSet)) (decide (s ∈ G'.edgeSet)) 1 := by
  rw [RKHS.OfKernel.kernel_ofKernel, productGraphKernelMatrix_apply_one,
    productGraphKernel_apply]

/-- `ProductGraphRKHS V H_s` satisfies `IsProductGraphRKHS` whenever each site RKHS on
`nonDiagSym2Finset V` has unit diagonal and non-zero feature difference. -/
theorem isProductGraphRKHS_productGraphRKHS
    (hdiag : ∀ s ∈ nonDiagSym2Finset V, ∀ b : Bool, RKHS.kernel (H_s s) b b 1 = 1)
    (hne : ∀ s ∈ nonDiagSym2Finset V, RKHS.kerFun (H_s s) true 1 ≠ RKHS.kerFun (H_s s) false 1) :
    IsProductGraphRKHS (ProductGraphRKHS V H_s) H_s :=
  .of_unit_diag (fun G G' _ _ ↦ productGraphRKHS_kernel_apply V H_s G G') hdiag hne

end ConstructProduct

/-- Any RKHS `H` satisfying `IsProductGraphRKHS H H_s` is canonically linearly isometrically
isomorphic to `ProductGraphRKHS V H_s` via `RKHS.equiv`. -/
noncomputable def IsProductGraphRKHS.equivProductGraphRKHS {V : Type*} [Fintype V] [DecidableEq V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (SimpleGraph V) ℝ]
    {H_s : Sym2 V → Type*} [∀ s, NormedAddCommGroup (H_s s)]
    [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
    [∀ s, RKHS ℝ (H_s s) Bool ℝ] (hH : IsProductGraphRKHS H H_s) :
    H ≃ₗᵢ[ℝ] ProductGraphRKHS V H_s :=
  RKHS.equiv <| by
    classical
    ext G G'
    rw [hH.kernel_eq_prod G G', productGraphRKHS_kernel_apply]

/-- Single-site Gaussian kernel `l_σ(a, b) = exp (-(a - b)² / (2 σ²))` on `Bool`. -/
noncomputable def gaussianSiteKernel (σ : ℝ) (a b : Bool) : ℝ :=
  Real.exp (-(((if a then (1 : ℝ) else 0) - (if b then (1 : ℝ) else 0)) ^ 2 / (2 * σ ^ 2)))

/-- `gaussianSiteKernel σ` is positive semidefinite via `TauCeti.posSemidef_cexp_neg_mul_sq_norm`.
-/
theorem posSemidef_gaussianSiteKernel (σ : ℝ) :
    Matrix.PosSemidef (gaussianSiteKernel σ) := by
  have hc : 0 ≤ 1 / (2 * σ ^ 2) := by positivity
  obtain ⟨_, hquad⟩ := TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mp
    (TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := ℝ) hc)
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun a b ↦ ?_, fun {ι : Type} _ v x ↦ ?_⟩
  · simp only [star_trivial, gaussianSiteKernel]
    ring_nf
  · have hq := hquad (fun i : ι ↦ if v i then (1 : ℝ) else 0) (fun i ↦ (x i : ℂ))
    have hcast : (∑ i : ι, ∑ j : ι, star (x i : ℂ) *
        Complex.exp (-((1 / (2 * σ ^ 2)) *
          ‖(if v i then (1 : ℝ) else 0) - (if v j then (1 : ℝ) else 0)‖ ^ 2 : ℝ)) * (x j : ℂ)) =
        ((∑ i : ι, ∑ j : ι, star (x i) * gaussianSiteKernel σ (v i) (v j) * x j : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [star_trivial, RCLike.star_def, Complex.conj_ofReal]
      congr 2
      unfold gaussianSiteKernel
      rw [Complex.ofReal_exp]
      congr 1
      by_cases h1 : v i = true <;> by_cases h2 : v j = true <;> simp [h1, h2]
    rw [hcast] at hq
    exact RCLike.ofReal_nonneg.mp hq

/-- Operator-valued site kernel matrix for `GaussianSiteRKHS σ`. -/
noncomputable def gaussianSiteKernelMatrix (σ : ℝ) : Matrix Bool Bool (ℝ →L[ℝ] ℝ) :=
  scalarKernelMatrix (gaussianSiteKernel σ)

/-- Positive-semidefinite `Fact` instance for `gaussianSiteKernelMatrix σ`. -/
instance instFactPosSemidefGaussianSiteKernelMatrix (σ : ℝ) :
    Fact (gaussianSiteKernelMatrix σ).PosSemidef :=
  ⟨posSemidef_scalarKernelMatrix (posSemidef_gaussianSiteKernel σ)⟩

/-- Reproducing kernel Hilbert space on `Bool` for `gaussianSiteKernel σ`. -/
abbrev GaussianSiteRKHS (σ : ℝ) : Type :=
  RKHS.OfKernel (gaussianSiteKernelMatrix σ)

/-- Evaluating `gaussianSiteKernelMatrix σ a b` at `1` returns `gaussianSiteKernel σ a b`. -/
@[simp]
theorem gaussianSiteKernelMatrix_apply_one (σ : ℝ) (a b : Bool) :
    gaussianSiteKernelMatrix σ a b 1 = gaussianSiteKernel σ a b := by
  simp [gaussianSiteKernelMatrix, scalarKernelMatrix]

/-- Kernel evaluation of `GaussianSiteRKHS σ` on `Bool`. -/
theorem gaussianSiteRKHS_kernel_apply (σ : ℝ) (a b : Bool) :
    RKHS.kernel (GaussianSiteRKHS σ) a b 1 = gaussianSiteKernel σ a b := by
  rw [RKHS.OfKernel.kernel_ofKernel, gaussianSiteKernelMatrix_apply_one]

/-- Gaussian vertex-edge histogram kernel RKHS on `SimpleGraph V` with bandwidth `σ : ℝ`. -/
abbrev GaussianGraphRKHS (V : Type*) [Fintype V] [DecidableEq V] (σ : ℝ) : Type _ :=
  ProductGraphRKHS V (fun _ ↦ GaussianSiteRKHS σ)

/-- Closed-form reproducing kernel of `GaussianGraphRKHS V σ`. -/
theorem gaussianGraphRKHS_kernel_apply (V : Type*) [Fintype V] [DecidableEq V] (σ : ℝ)
    (G G' : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] [DecidablePred (· ∈ G'.edgeSet)] :
    RKHS.kernel (GaussianGraphRKHS V σ) G G' 1 =
      Real.exp (-((2 * σ ^ 2)⁻¹ *
        ∑ s ∈ nonDiagSym2Finset V,
          ((if s ∈ G.edgeSet then (1 : ℝ) else 0) -
            (if s ∈ G'.edgeSet then (1 : ℝ) else 0)) ^ 2)) := by
  rw [productGraphRKHS_kernel_apply]
  simp only [gaussianSiteRKHS_kernel_apply, gaussianSiteKernel, ← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h1 : s ∈ G.edgeSet <;> by_cases h2 : s ∈ G'.edgeSet <;>
    simp only [h1, h2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> ring

/-- For any non-zero bandwidth `σ ≠ 0`, `GaussianGraphRKHS V σ` satisfies `IsProductGraphRKHS`. -/
theorem isProductGraphRKHS_gaussianGraphRKHS (V : Type*) [Fintype V] [DecidableEq V]
    {σ : ℝ} (hσ : σ ≠ 0) :
    IsProductGraphRKHS (GaussianGraphRKHS V σ) (fun _ ↦ GaussianSiteRKHS σ) := by
  refine isProductGraphRKHS_productGraphRKHS V (fun _ ↦ GaussianSiteRKHS σ)
    (fun _ _ b ↦ ?_) (fun _ _ hEq ↦ ?_)
  · rw [gaussianSiteRKHS_kernel_apply]
    cases b <;> simp [gaussianSiteKernel]
  · have hval := congrArg (fun f : GaussianSiteRKHS σ ↦ f false) hEq
    simp only [RKHS.kerFun_apply, gaussianSiteRKHS_kernel_apply, gaussianSiteKernel,
      ↓reduceIte, Bool.false_eq_true, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, Real.exp_zero,
      Real.exp_eq_one_iff, neg_eq_zero, div_eq_zero_iff,
      mul_eq_zero, sq_eq_zero_iff] at hval
    norm_num at hval
    exact hσ hval

end ProductRKHS

/-! ### 2. Exact Factorization of the IRG Stein Kernel Gram Matrix -/

section SiteDefs

variable {V : Type*} (H_s : Sym2 V → Type*) [∀ s, NormedAddCommGroup (H_s s)]
  [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
  [∀ s, RKHS ℝ (H_s s) Bool ℝ]

/-- Off-diagonal site kernel offset `d_s := l_s(1, 0) - 1`. -/
noncomputable def siteKernelDiff (s : Sym2 V) : ℝ :=
  RKHS.kernel (H_s s) true false 1 - 1

/-- Definitional unfolding of `siteKernelDiff`. -/
theorem siteKernelDiff_def (s : Sym2 V) :
    siteKernelDiff H_s s = RKHS.kernel (H_s s) true false 1 - 1 := rfl

/-- Single-site Stein factor `f_s(G) = (l_s(1, 0) - 1) (p_s + 1_{s ∈ E(G)} (1 - 2 p_s))`. -/
noncomputable def irgSiteFactor (p : Sym2 V → unitInterval) (s : Sym2 V) (G : SimpleGraph V) : ℝ :=
  let _ := Classical.propDecidable (s ∈ G.edgeSet)
  siteKernelDiff H_s s * ((p s : ℝ) + (if s ∈ G.edgeSet then 1 else 0) * (1 - 2 * (p s : ℝ)))

/-- Definitional formula for `irgSiteFactor` under `[Decidable (s ∈ G.edgeSet)]`. -/
theorem irgSiteFactor_def (p : Sym2 V → unitInterval) (s : Sym2 V) (G : SimpleGraph V)
    [Decidable (s ∈ G.edgeSet)] :
    irgSiteFactor H_s p s G =
      siteKernelDiff H_s s *
        ((p s : ℝ) + (if s ∈ G.edgeSet then 1 else 0) * (1 - 2 * (p s : ℝ))) := by
  unfold irgSiteFactor
  by_cases hs : s ∈ G.edgeSet <;> simp [hs]

/-- Expected value parameter `μ_s = 2 (l_s(1, 0) - 1) p_s (1 - p_s)` of `irgSiteFactor H_s p s`. -/
noncomputable def irgSiteMean (p : Sym2 V → unitInterval) (s : Sym2 V) : ℝ :=
  2 * siteKernelDiff H_s s * (p s : ℝ) * (1 - (p s : ℝ))

/-- Definitional unfolding of `irgSiteMean`. -/
theorem irgSiteMean_def (p : Sym2 V → unitInterval) (s : Sym2 V) :
    irgSiteMean H_s p s = 2 * siteKernelDiff H_s s * (p s : ℝ) * (1 - (p s : ℝ)) := rfl

/-- Centered single-site variable `Z_s(G) = (l_s(1, 0) - 1) (1 - 2 p_s) (1_{s ∈ E(G)} - p_s)`. -/
noncomputable def irgSiteCentered (p : Sym2 V → unitInterval) (s : Sym2 V)
    (G : SimpleGraph V) : ℝ :=
  let _ := Classical.propDecidable (s ∈ G.edgeSet)
  siteKernelDiff H_s s * (1 - 2 * (p s : ℝ)) * ((if s ∈ G.edgeSet then 1 else 0) - (p s : ℝ))

/-- Definitional formula for `irgSiteCentered` under `[Decidable (s ∈ G.edgeSet)]`. -/
theorem irgSiteCentered_def (p : Sym2 V → unitInterval) (s : Sym2 V) (G : SimpleGraph V)
    [Decidable (s ∈ G.edgeSet)] :
    irgSiteCentered H_s p s G =
      siteKernelDiff H_s s * (1 - 2 * (p s : ℝ)) *
        ((if s ∈ G.edgeSet then 1 else 0) - (p s : ℝ)) := by
  unfold irgSiteCentered
  by_cases hs : s ∈ G.edgeSet <;> simp [hs]

/-- Exact affine decomposition `irgSiteFactor H_s p s G = μ_s + Z_s(G)`. -/
theorem irgSiteFactor_eq_mean_add_centered (p : Sym2 V → unitInterval) (s : Sym2 V)
    (G : SimpleGraph V) :
    irgSiteFactor H_s p s G = irgSiteMean H_s p s + irgSiteCentered H_s p s G := by
  classical
  rw [irgSiteFactor_def, irgSiteMean_def, irgSiteCentered_def]
  ring

end SiteDefs

section Factorization

variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (SimpleGraph V) ℝ]
  {H_s : Sym2 V → Type*} [∀ s, NormedAddCommGroup (H_s s)]
  [∀ s, InnerProductSpace ℝ (H_s s)] [∀ s, CompleteSpace (H_s s)]
  [∀ s, RKHS ℝ (H_s s) Bool ℝ]

/-- Under `IsProductGraphRKHS`, `siteKernelDiff H_s s < 0` on `nonDiagSym2Finset V`. -/
theorem IsProductGraphRKHS.siteKernelDiff_neg
    (hH : IsProductGraphRKHS H H_s) {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) :
    siteKernelDiff H_s s < 0 :=
  sub_neg.mpr (hH.siteKernel_lt_one hs)

/-- Under `IsProductGraphRKHS`, `|siteKernelDiff H_s s| = 1 - l_s(1, 0)` on `nonDiagSym2Finset V`.
-/
theorem IsProductGraphRKHS.abs_siteKernelDiff
    (hH : IsProductGraphRKHS H H_s) {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) :
    |siteKernelDiff H_s s| = 1 - RKHS.kernel (H_s s) true false 1 := by
  rw [abs_of_neg (hH.siteKernelDiff_neg hs), siteKernelDiff_def, neg_sub]

/-- Under `IsProductGraphRKHS`, `0 < |siteKernelDiff H_s s| ≤ 2` on `nonDiagSym2Finset V`. -/
theorem IsProductGraphRKHS.abs_siteKernelDiff_bounds
    (hH : IsProductGraphRKHS H H_s) {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) :
    0 < |siteKernelDiff H_s s| ∧ |siteKernelDiff H_s s| ≤ 2 := by
  rw [hH.abs_siteKernelDiff hs]
  exact ⟨by linarith [hH.siteKernel_lt_one hs], by linarith [hH.neg_one_le_siteKernel hs]⟩

/-- Centered-indicator kernel-difference representation of `irgSiteFactor` under
`IsProductGraphRKHS`. -/
theorem irgSiteFactor_eq_sub_indicator_mul
    (hH : IsProductGraphRKHS H H_s) (p : Sym2 V → unitInterval)
    {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) (G : SimpleGraph V)
    [Decidable (s ∈ G.edgeSet)] :
    irgSiteFactor H_s p s G =
      ((p s : ℝ) - if s ∈ G.edgeSet then 1 else 0) *
        (RKHS.kernel (H_s s) true (decide (s ∈ G.edgeSet)) 1 -
          RKHS.kernel (H_s s) false (decide (s ∈ G.edgeSet)) 1) := by
  rw [irgSiteFactor_def, siteKernelDiff_def]
  by_cases hsG : s ∈ G.edgeSet
  · simp only [hsG, ↓reduceIte, decide_true, hH.siteKernel_diag s hs true,
      (siteKernel_symm H_s s).symm]
    ring
  · simp only [hsG, ↓reduceIte, decide_false, hH.siteKernel_diag s hs false]
    ring

private lemma kernel_setEdge_of_ne (hH : IsProductGraphRKHS H H_s) (G : SimpleGraph V)
    {s s' : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) (hs' : s' ∈ nonDiagSym2Finset V)
    (hne : s ≠ s') (b b' : Bool) [Decidable (s ∈ G.edgeSet)] [Decidable (s' ∈ G.edgeSet)] :
    RKHS.kernel H (setEdge G s b) (setEdge G s' b') 1 =
      RKHS.kernel (H_s s) b (decide (s ∈ G.edgeSet)) 1 *
        RKHS.kernel (H_s s') (decide (s' ∈ G.edgeSet)) b' 1 := by
  classical
  rw [hH.kernel_eq_prod, ← Finset.mul_prod_erase (nonDiagSym2Finset V) _ hs,
    ← Finset.mul_prod_erase ((nonDiagSym2Finset V).erase s) _
      (Finset.mem_erase.mpr ⟨hne.symm, hs'⟩)]
  have hnd_s : ¬ s.IsDiag := mem_nonDiagSym2Finset_iff.mp hs
  have hnd_s' : ¬ s'.IsDiag := mem_nonDiagSym2Finset_iff.mp hs'
  have hrest : ∏ t ∈ ((nonDiagSym2Finset V).erase s).erase s',
      RKHS.kernel (H_s t) (decide (t ∈ (setEdge G s b).edgeSet))
        (decide (t ∈ (setEdge G s' b').edgeSet)) 1 = 1 := by
    refine Finset.prod_eq_one fun t ht ↦ ?_
    have hts' : t ≠ s' := (Finset.mem_erase.mp ht).1
    have hts : t ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    have htE : t ∈ nonDiagSym2Finset V := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2
    rw [decide_mem_edgeSet_setEdge_of_ne G hts b, decide_mem_edgeSet_setEdge_of_ne G hts' b',
      hH.siteKernel_diag t htE]
  rw [hrest, mul_one, decide_mem_edgeSet_setEdge_self G hnd_s b,
    decide_mem_edgeSet_setEdge_of_ne G hne b', decide_mem_edgeSet_setEdge_of_ne G hne.symm b,
    decide_mem_edgeSet_setEdge_self G hnd_s' b']

/-- Off-diagonal factorization `h_G(s, s') = f_s(G) * f_{s'}(G)` for distinct non-diagonal pairs
`s ≠ s'` under `IsProductGraphRKHS`. -/
theorem irgSteinKernelMatrix_eq_mul_of_ne (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) (G : SimpleGraph V)
    {s s' : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) (hs' : s' ∈ nonDiagSym2Finset V)
    (hne : s ≠ s') :
    irgSteinKernelMatrix H p G s s' = irgSiteFactor H_s p s G * irgSiteFactor H_s p s' G := by
  classical
  have hsymm_t : RKHS.kernel (H_s s') (decide (s' ∈ G.edgeSet)) true 1 =
      RKHS.kernel (H_s s') true (decide (s' ∈ G.edgeSet)) 1 := scalar_rkhs_kernel_symm (H_s s') _ _
  have hsymm_f : RKHS.kernel (H_s s') (decide (s' ∈ G.edgeSet)) false 1 =
      RKHS.kernel (H_s s') false (decide (s' ∈ G.edgeSet)) 1 := scalar_rkhs_kernel_symm (H_s s') _ _
  rw [irgSteinKernelMatrix_eq_kernel_eval H p G s s',
    kernel_setEdge_of_ne hH G hs hs' hne true true,
    kernel_setEdge_of_ne hH G hs hs' hne true false,
    kernel_setEdge_of_ne hH G hs hs' hne false true,
    kernel_setEdge_of_ne hH G hs hs' hne false false,
    hsymm_t, hsymm_f, irgSiteFactor_eq_sub_indicator_mul hH p hs G,
    irgSiteFactor_eq_sub_indicator_mul hH p hs' G]
  ring

/-- Exact diagonal evaluation `h_G(s, s) = 2 (1 - l_s(1, 0)) (p_s - 1_{s ∈ E(G)})²` for
`s ∈ nonDiagSym2Finset V` under `IsProductGraphRKHS`. -/
theorem irgSteinKernelMatrix_diag (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) (G : SimpleGraph V)
    {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) [Decidable (s ∈ G.edgeSet)] :
    irgSteinKernelMatrix H p G s s =
      2 * (1 - RKHS.kernel (H_s s) true false 1) *
        ((p s : ℝ) - if s ∈ G.edgeSet then 1 else 0) ^ 2 := by
  have h10 : RKHS.kernel H (setEdge G s true) (setEdge G s false) 1 =
      RKHS.kernel (H_s s) true false 1 := by
    classical
    rw [hH.kernel_eq_prod, ← Finset.mul_prod_erase (nonDiagSym2Finset V) _ hs]
    have hnd : ¬ s.IsDiag := mem_nonDiagSym2Finset_iff.mp hs
    have hrest : ∏ t ∈ (nonDiagSym2Finset V).erase s,
        RKHS.kernel (H_s t) (decide (t ∈ (setEdge G s true).edgeSet))
          (decide (t ∈ (setEdge G s false).edgeSet)) 1 = 1 := by
      refine Finset.prod_eq_one fun t ht ↦ ?_
      have hts : t ≠ s := (Finset.mem_erase.mp ht).1
      rw [decide_mem_edgeSet_setEdge_of_ne G hts true,
        decide_mem_edgeSet_setEdge_of_ne G hts false,
        hH.siteKernel_diag t (Finset.mem_erase.mp ht).2]
    rw [hrest, mul_one, decide_mem_edgeSet_setEdge_self G hnd true,
      decide_mem_edgeSet_setEdge_self G hnd false]
  have h01 : RKHS.kernel H (setEdge G s false) (setEdge G s true) 1 =
      RKHS.kernel (H_s s) true false 1 := by
    rw [scalar_rkhs_kernel_symm H, h10]
  rw [irgSteinKernelMatrix_eq_kernel_eval H p G s s,
    hH.graphKernel_diag (setEdge G s true), hH.graphKernel_diag (setEdge G s false), h10, h01]
  ring

/-- Nonnegative two-branch indicator expansion of `irgSteinKernelMatrix H p G s s` under
`IsProductGraphRKHS`. -/
theorem irgSteinKernelMatrix_diag_eq_cases (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) (G : SimpleGraph V)
    {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) [Decidable (s ∈ G.edgeSet)] :
    irgSteinKernelMatrix H p G s s =
      2 * (1 - RKHS.kernel (H_s s) true false 1) *
        ((1 - if s ∈ G.edgeSet then 1 else 0) * (p s : ℝ) ^ 2 +
          (if s ∈ G.edgeSet then 1 else 0) * (1 - (p s : ℝ)) ^ 2) := by
  rw [irgSteinKernelMatrix_diag hH p G hs]
  by_cases hsG : s ∈ G.edgeSet <;> simp only [hsG, ↓reduceIte] <;> ring

/-- Linear representation `irgSteinKernelMatrix H p G s s = -μ_s - 2 Z_s(G)` on
`nonDiagSym2Finset V` under `IsProductGraphRKHS`. -/
theorem irgSteinKernelMatrix_diag_eq_neg_mean_sub_two_centered (hH : IsProductGraphRKHS H H_s)
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) {s : Sym2 V} (hs : s ∈ nonDiagSym2Finset V) :
    irgSteinKernelMatrix H p G s s =
      -irgSiteMean H_s p s - 2 * irgSiteCentered H_s p s G := by
  classical
  rw [irgSteinKernelMatrix_diag hH p G hs, irgSiteMean_def, irgSiteCentered_def, siteKernelDiff_def]
  by_cases hsG : s ∈ G.edgeSet <;> simp only [hsG, ↓reduceIte] <;> ring

end Factorization

/-- Concrete counterexample on `GaussianGraphRKHS (Fin 2) 1` showing that on the complete graph
`⊤` (`s(0, 1) ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet`) at `p ≡ 1 / 4`, the diagonal entry
`irgSteinKernelMatrix (GaussianGraphRKHS (Fin 2) 1) p ⊤ s(0, 1) s(0, 1)` is strictly positive, so
it cannot equal `(1 - 1_{s ∈ G}) p_s² g_0 - 1_{s ∈ G} (1 - p_s)² g_1` for any `g_0, g_1 ≥ 0`. -/
theorem exists_gaussianGraphRKHS_diag_ne_sub_formula :
    let p : Sym2 (Fin 2) → unitInterval := fun _ ↦ ⟨1 / 4, by norm_num, by norm_num⟩
    let s : Sym2 (Fin 2) := s(0, 1)
    0 < irgSteinKernelMatrix (GaussianGraphRKHS (Fin 2) 1) p ⊤ s s ∧
      ∀ {g₀ g₁ : ℝ}, 0 ≤ g₀ → 0 ≤ g₁ →
        irgSteinKernelMatrix (GaussianGraphRKHS (Fin 2) 1) p ⊤ s s ≠
          (1 - if s ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet then (1 : ℝ) else 0) * (p s : ℝ) ^ 2 * g₀ -
            (if s ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet then (1 : ℝ) else 0) *
              (1 - (p s : ℝ)) ^ 2 * g₁ := by
  intro p s
  have hH := isProductGraphRKHS_gaussianGraphRKHS (Fin 2) (σ := 1) one_ne_zero
  have hs : s ∈ nonDiagSym2Finset (Fin 2) := by decide
  have hsG : s ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet := by decide
  have hpos : 0 < irgSteinKernelMatrix (GaussianGraphRKHS (Fin 2) 1) p ⊤ s s := by
    classical
    rw [irgSteinKernelMatrix_diag hH p ⊤ hs]
    have hlt := hH.siteKernel_lt_one hs
    have hsub : 0 < 1 - RKHS.kernel (GaussianSiteRKHS 1) true false 1 := sub_pos.mpr hlt
    simp only [hsG, ↓reduceIte, p]
    positivity
  refine ⟨hpos, fun {g₀ g₁} _ hg₁ hEq ↦ ?_⟩
  simp only [hsG, ↓reduceIte, sub_self, zero_mul, one_mul, zero_sub, p] at hEq
  have hnonpos : -((1 - (1 / 4 : ℝ)) ^ 2 * g₁) ≤ 0 := neg_nonpos.mpr (by positivity)
  linarith

end Papers.arxiv_2505_21580
