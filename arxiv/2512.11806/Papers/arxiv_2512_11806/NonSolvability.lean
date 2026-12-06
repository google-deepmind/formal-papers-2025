module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. E. Egwe, "Invariant Differential
   Operators on the Heisenberg Group", arXiv:2512.11806, https://arxiv.org/abs/2512.11806.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11806.NonSolvabilityBasics

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Distribution.Regularization
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Convolution
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Topology.Algebra.Monoid

/-!
# Formalization Notes, Coordinate Expansions, and Constructive Lewy Non-Solvability

This module proves:
1. The source discrepancies in `Invariant_DOP_Hn.tex` (`L94`, `L138`, `L140`, `L154–161`) and the
   explicit second-order coordinate expansion `(3.2)` (`L148–152`) of `heisenbergLaplacian`.
2. Cauchy–Riemann analytic continuation on `rectAB a b` via `Distribution.translatePairing` and
   `TestFunction.mollify`.
3. Constructive non-solvability of the homogeneous degree-2 Lewy factor
   `lewyFactorP n = -(X_1 - i Y_1) X_1` at `1 ∈ CRHeisenberg n` for all `n ≥ 1`.

## Main declarations

- `pdoZ_mul_pdoZBar_sub_ne_neg_two_pdoT`, `paperSubLaplacian_L138_ne_pdoZ`,
  `paperSubLaplacian_L138_ne_pdoZBar`, `paperSubLaplacian_L140_ne_subLaplacian`,
  `lewyFactor_prod_eq`, `lewyFactor_prod_ne_heisenbergLaplacian`: verified source discrepancies.
- `coordPull_heisenbergLaplacian`: coordinate expansion `(3.2)` of $\Delta_{\mathbb{H}_n}$.
- `eq_zero_on_L_of_cauchyRiemann`, `eq_zero_on_RPos_of_cauchyRiemann`: Cauchy–Riemann unique
  continuation lemmas on `rectAB a b`.
- `exists_not_isLocallySolvableAt_lewyFactorP`, `not_isLocallySolvableAt_lewyFactorP`:
  constructive Lewy non-solvability of `lewyFactorP n` at `1` (`n ≥ 1`).
-/

noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped Convolution Distributions ContDiff LineDeriv Pointwise Topology

public section

namespace Papers.arxiv_2512_11806

/-! ### Source Discrepancies and Coordinate Expansion `(3.2)` -/

section SourceErrataAndExpansion

private lemma isSmoothHn_vertC (n : ℕ) :
    IsSmoothHn n (fun p : CRHeisenberg n ↦ (p.vert : ℂ)) := by
  rw [isSmoothHn_iff]
  have hfn : (fun p : CRHeisenberg n ↦ (p.vert : ℂ)) ∘ (CRHeisenberg.euclidCoords n).symm =
      fun w ↦ (tCoord w : ℂ) := by
    ext w
    have ht := tCoord_euclidCoords ((CRHeisenberg.euclidCoords n).symm w)
    rw [(CRHeisenberg.euclidCoords n).apply_symm_apply w] at ht
    exact congrArg Complex.ofReal ht.symm
  rw [hfn]
  exact (Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp contDiff_tCoord

private lemma apply_pdoT_vertC_one (n : ℕ) :
    (pdoT n).apply (fun p : CRHeisenberg n ↦ (p.vert : ℂ)) 1 = 1 := by
  rw [apply_pdoT (isSmoothHn_vertC n), vertTC_def]
  simp only [CRHeisenberg.mul_vertBasis, CRHeisenberg.one_vert, zero_add]
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).deriv.trans
    Complex.ofReal_one

private lemma isSmoothHn_yCoordC {n : ℕ} (j : Fin n) :
    IsSmoothHn n (fun p : CRHeisenberg n ↦ ((p.horiz j).im : ℂ)) := by
  rw [isSmoothHn_iff]
  have hfn : (fun p : CRHeisenberg n ↦ ((p.horiz j).im : ℂ)) ∘
      (CRHeisenberg.euclidCoords n).symm = fun w ↦ (yCoord j w : ℂ) := by
    ext w
    have hy := yCoord_euclidCoords j ((CRHeisenberg.euclidCoords n).symm w)
    rw [(CRHeisenberg.euclidCoords n).apply_symm_apply w] at hy
    exact congrArg Complex.ofReal hy.symm
  rw [hfn]
  exact (Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp (contDiff_yCoord j)

private lemma apply_pdoX_yCoordC_one {n : ℕ} (j : Fin n) :
    (pdoX j).apply (fun p : CRHeisenberg n ↦ ((p.horiz j).im : ℂ)) 1 = 0 := by
  rw [apply_pdoX j (isSmoothHn_yCoordC j), leftXC_def, show
      (fun s : ℝ ↦ ((((1 : CRHeisenberg n) * CRHeisenberg.horizBasisRe j s).horiz j).im : ℂ)) =
        fun _ : ℝ ↦ (0 : ℂ) from funext fun s ↦ by
    rw [CRHeisenberg.mul_horizBasisRe, CRHeisenberg.one_horiz, zero_add]; simp, deriv_const]

private lemma apply_pdoY_yCoordC_one {n : ℕ} (j : Fin n) :
    (pdoY j).apply (fun p : CRHeisenberg n ↦ ((p.horiz j).im : ℂ)) 1 = 1 := by
  rw [apply_pdoY j (isSmoothHn_yCoordC j), leftYC_def, show
      (fun s : ℝ ↦ ((((1 : CRHeisenberg n) * CRHeisenberg.horizBasisIm j s).horiz j).im : ℂ)) =
        fun s : ℝ ↦ (s : ℂ) from funext fun s ↦ by
    rw [CRHeisenberg.mul_horizBasisIm, CRHeisenberg.one_horiz, zero_add]; simp]
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).deriv.trans
    Complex.ofReal_one

/-- Source erratum (`Invariant_DOP_Hn.tex`, `L94`): $[Z_j, \bar Z_j] = -2 i T \neq -2 T$. -/
theorem pdoZ_mul_pdoZBar_sub_ne_neg_two_pdoT {n : ℕ} (j : Fin n) :
    pdoZ j * pdoZBar j - pdoZBar j * pdoZ j ≠ (-2 : ℂ) • pdoT n := by
  intro h
  rw [pdoZ_mul_pdoZBar_sub j j] at h
  simp only [↓reduceIte] at h
  have hval := congrArg (fun P : LeftInvariantPDO n ↦
    P.apply (fun p : CRHeisenberg n ↦ (p.vert : ℂ)) 1) h
  simp only [LeftInvariantPDO.apply_smul _ _ (isSmoothHn_vertC n),
    apply_pdoT_vertC_one n] at hval
  have him := congrArg Complex.im hval; norm_num at him

/-- Source erratum (`Invariant_DOP_Hn.tex`, `L138`): $\frac{1}{2}(X_j + Y_j) \neq Z_j$. -/
theorem paperSubLaplacian_L138_ne_pdoZ {n : ℕ} (j : Fin n) :
    (1 / 2 : ℂ) • (pdoX j + pdoY j) ≠ pdoZ j := by
  intro h
  have hval := congrArg (fun P : LeftInvariantPDO n ↦
    P.apply (fun p : CRHeisenberg n ↦ ((p.horiz j).im : ℂ)) 1) h
  simp only [pdoZ_def, LeftInvariantPDO.apply_smul, LeftInvariantPDO.apply_add,
    LeftInvariantPDO.apply_sub, isSmoothHn_yCoordC j, Pi.add_apply, Pi.sub_apply,
    apply_pdoX_yCoordC_one j, apply_pdoY_yCoordC_one j] at hval
  have him := congrArg Complex.im hval; norm_num at him

/-- Source erratum (`Invariant_DOP_Hn.tex`, `L138`): $\frac{1}{2}(X_j - Y_j) \neq \bar Z_j$. -/
theorem paperSubLaplacian_L138_ne_pdoZBar {n : ℕ} (j : Fin n) :
    (1 / 2 : ℂ) • (pdoX j - pdoY j) ≠ pdoZBar j := by
  intro h
  have hval := congrArg (fun P : LeftInvariantPDO n ↦
    P.apply (fun p : CRHeisenberg n ↦ ((p.horiz j).im : ℂ)) 1) h
  simp only [pdoZBar_def, LeftInvariantPDO.apply_smul, LeftInvariantPDO.apply_add,
    LeftInvariantPDO.apply_sub, isSmoothHn_yCoordC j, Pi.add_apply, Pi.sub_apply,
    apply_pdoX_yCoordC_one j, apply_pdoY_yCoordC_one j] at hval
  have him := congrArg Complex.im hval; norm_num at him

private lemma fderiv_coordPull_snd_symm' {n : ℕ} {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f)
    (w v₁ v₂ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fderiv ℝ (fderiv ℝ (coordPull f)) w v₁ v₂ =
      fderiv ℝ (fderiv ℝ (coordPull f)) w v₂ v₁ := by
  have h2 : ContDiffAt ℝ (2 : ℕ∞) (coordPull f) w :=
    ((isSmoothHn_iff f).mp hf).contDiffAt.of_le (by exact_mod_cast le_top)
  exact (h2.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; rfl)).eq v₁ v₂

private lemma hasFDerivAt_coord_fderiv {n : ℕ} {g : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v_dir w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    HasFDerivAt (fun u ↦ fderiv ℝ g u v_dir)
      ((ContinuousLinearMap.apply ℝ ℂ v_dir).comp (fderiv ℝ (fderiv ℝ g) w)) w :=
  (ContinuousLinearMap.apply ℝ ℂ v_dir).hasFDerivAt.comp w
    ((hg.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp) w).hasFDerivAt

private lemma hasFDerivAt_twoMul_coord_fderiv {n : ℕ} {g : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (idx : Fin (2 * n + 1))
    (v_dir w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    HasFDerivAt (fun u ↦ ((2 * u idx : ℝ) : ℂ) * fderiv ℝ g u v_dir)
      ((Complex.ofRealCLM.comp ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) idx)).smulRight
          (fderiv ℝ g w v_dir) +
        ((2 * w idx : ℝ) : ℂ) •
          ((ContinuousLinearMap.apply ℝ ℂ v_dir).comp (fderiv ℝ (fderiv ℝ g) w)))
      w := by
  have hc : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ ((2 * u idx : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) idx)) w :=
    Complex.ofRealCLM.hasFDerivAt.comp w
      ((EuclideanSpace.proj (𝕜 := ℝ) idx).hasFDerivAt.const_mul 2)
  refine (hc.mul (hasFDerivAt_coord_fderiv hg v_dir w)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  have hp : (EuclideanSpace.proj (𝕜 := ℝ) idx) v = v idx := rfl
  rw [hp]; push_cast; ring

private lemma fderiv_coordPull_leftXC' {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (w v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fderiv ℝ (coordPull (leftXC j f)) w v =
      fderiv ℝ (fderiv ℝ (coordPull f)) w v (exVec j) +
        ((2 * v (yIdx j) : ℝ) : ℂ) * fderiv ℝ (coordPull f) w (etVec n) +
        ((2 * yCoord j w : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ (coordPull f)) w v (etVec n) := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (coordPull f) := (isSmoothHn_iff f).mp hf
  have hsum := (hasFDerivAt_coord_fderiv hg (exVec j) w).add
    (hasFDerivAt_twoMul_coord_fderiv hg (yIdx j) (etVec n) w)
  rw [show (fun u ↦ fderiv ℝ (coordPull f) u (exVec j)) +
      (fun u ↦ ((2 * u (yIdx j) : ℝ) : ℂ) * fderiv ℝ (coordPull f) u (etVec n)) =
      coordPull (leftXC j f) from by rw [coordPull_leftXC j hf]; rfl] at hsum
  rw [hsum.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, Complex.ofRealCLM_apply]
  have hp : (EuclideanSpace.proj (𝕜 := ℝ) (yIdx j)) v = v (yIdx j) := rfl
  have hy : w (yIdx j) = yCoord j w := rfl
  rw [hp, hy]; push_cast; ring

private lemma fderiv_coordPull_leftYC' {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (w v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    fderiv ℝ (coordPull (leftYC j f)) w v =
      fderiv ℝ (fderiv ℝ (coordPull f)) w v (eyVec j) -
        (((2 * v (xIdx j) : ℝ) : ℂ) * fderiv ℝ (coordPull f) w (etVec n) +
          ((2 * xCoord j w : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ (coordPull f)) w v (etVec n)) := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (coordPull f) := (isSmoothHn_iff f).mp hf
  have hdiff := (hasFDerivAt_coord_fderiv hg (eyVec j) w).sub
    (hasFDerivAt_twoMul_coord_fderiv hg (xIdx j) (etVec n) w)
  rw [show (fun u ↦ fderiv ℝ (coordPull f) u (eyVec j)) -
      (fun u ↦ ((2 * u (xIdx j) : ℝ) : ℂ) * fderiv ℝ (coordPull f) u (etVec n)) =
      coordPull (leftYC j f) from by rw [coordPull_leftYC j hf]; rfl] at hdiff
  rw [hdiff.fderiv]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, Complex.ofRealCLM_apply]
  have hp : (EuclideanSpace.proj (𝕜 := ℝ) (xIdx j)) v = v (xIdx j) := rfl
  have hx : w (xIdx j) = xCoord j w := rfl
  rw [hp, hx]

private lemma coordPull_pdoX_sq_add_pdoY_sq {n : ℕ} (j : Fin n) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    coordPull ((pdoX j ^ 2 + pdoY j ^ 2).apply f) w =
      fderiv ℝ (fderiv ℝ (coordPull f)) w (exVec j) (exVec j) +
        fderiv ℝ (fderiv ℝ (coordPull f)) w (eyVec j) (eyVec j) +
        4 * (yCoord j w : ℂ) * fderiv ℝ (fderiv ℝ (coordPull f)) w (exVec j) (etVec n) -
        4 * (xCoord j w : ℂ) * fderiv ℝ (fderiv ℝ (coordPull f)) w (eyVec j) (etVec n) +
        4 * ((xCoord j w ^ 2 + yCoord j w ^ 2 : ℝ) : ℂ) *
          fderiv ℝ (fderiv ℝ (coordPull f)) w (etVec n) (etVec n) := by
  have hx_sm : IsSmoothHn n (leftXC j f) := hf.leftXC j
  have hy_sm : IsSmoothHn n (leftYC j f) := hf.leftYC j
  have hx2 : coordPull ((pdoX j ^ 2).apply f) w =
      fderiv ℝ (fderiv ℝ (coordPull f)) w (exVec j) (exVec j) +
        4 * (yCoord j w : ℂ) * fderiv ℝ (fderiv ℝ (coordPull f)) w (exVec j) (etVec n) +
        4 * ((yCoord j w ^ 2 : ℝ) : ℂ) *
          fderiv ℝ (fderiv ℝ (coordPull f)) w (etVec n) (etVec n) := by
    rw [sq, LeftInvariantPDO.apply_mul _ _ hf, apply_pdoX j hf, apply_pdoX j hx_sm]
    have h1 := congrFun (coordPull_leftXC j hx_sm) w
    rw [h1, fderiv_coordPull_leftXC' j hf w (exVec j),
      fderiv_coordPull_leftXC' j hf w (etVec n),
      fderiv_coordPull_snd_symm' hf w (etVec n) (exVec j)]
    simp only [exVec_yIdx, etVec_yIdx, mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
    push_cast; ring
  have hy2 : coordPull ((pdoY j ^ 2).apply f) w =
      fderiv ℝ (fderiv ℝ (coordPull f)) w (eyVec j) (eyVec j) -
        4 * (xCoord j w : ℂ) * fderiv ℝ (fderiv ℝ (coordPull f)) w (eyVec j) (etVec n) +
        4 * ((xCoord j w ^ 2 : ℝ) : ℂ) *
          fderiv ℝ (fderiv ℝ (coordPull f)) w (etVec n) (etVec n) := by
    rw [sq, LeftInvariantPDO.apply_mul _ _ hf, apply_pdoY j hf, apply_pdoY j hy_sm]
    have h1 := congrFun (coordPull_leftYC j hy_sm) w
    rw [h1, fderiv_coordPull_leftYC' j hf w (eyVec j),
      fderiv_coordPull_leftYC' j hf w (etVec n),
      fderiv_coordPull_snd_symm' hf w (etVec n) (eyVec j)]
    simp only [eyVec_xIdx, etVec_xIdx, mul_zero, Complex.ofReal_zero]; push_cast; ring
  rw [LeftInvariantPDO.apply_add _ _ hf, coordPull_apply, Pi.add_apply,
    ← coordPull_apply ((pdoX j ^ 2).apply f), ← coordPull_apply ((pdoY j ^ 2).apply f), hx2, hy2]
  push_cast; ring

private lemma apply_sum_pdo {n : ℕ} {ι : Type*} (s : Finset ι) (P : ι → LeftInvariantPDO n)
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    (∑ i ∈ s, P i).apply f = ∑ i ∈ s, (P i).apply f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LeftInvariantPDO.apply_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LeftInvariantPDO.apply_add _ _ hf, ih]

/-- Equation `(3.2)` (`Invariant_DOP_Hn.tex`, `L148–152`): full second-order coordinate expansion
of $\Delta_{\mathbb{H}_n}$. -/
theorem coordPull_heisenbergLaplacian {n : ℕ} {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f)
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    coordPull ((heisenbergLaplacian n).apply f) w =
      ∑ j : Fin n,
        (fderiv ℝ (fderiv ℝ (coordPull f)) w (exVec j) (exVec j) +
          fderiv ℝ (fderiv ℝ (coordPull f)) w (eyVec j) (eyVec j) +
          4 * (yCoord j w : ℂ) * fderiv ℝ (fderiv ℝ (coordPull f)) w (exVec j) (etVec n) -
          4 * (xCoord j w : ℂ) * fderiv ℝ (fderiv ℝ (coordPull f)) w (eyVec j) (etVec n) +
          4 * ((xCoord j w ^ 2 + yCoord j w ^ 2 : ℝ) : ℂ) *
            fderiv ℝ (fderiv ℝ (coordPull f)) w (etVec n) (etVec n)) := by
  rw [heisenbergLaplacian_def, apply_sum_pdo _ _ hf, coordPull_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← coordPull_apply ((pdoX j ^ 2 + pdoY j ^ 2).apply f), coordPull_pdoX_sq_add_pdoY_sq j hf w]

/-- Source erratum (`Invariant_DOP_Hn.tex`, `L140`): missing minus sign in $\mathcal{L}_\alpha$. -/
theorem paperSubLaplacian_L140_ne_subLaplacian {n : ℕ} [NeZero n] (α : ℂ) :
    (1 / 4 : ℂ) • heisenbergLaplacian n + (Complex.I * α) • pdoT n ≠ subLaplacian n α := by
  intro h
  rw [subLaplacian_eq α] at h
  have h0 : (1 / 2 : ℂ) • heisenbergLaplacian n = 0 := by
    calc (1 / 2 : ℂ) • heisenbergLaplacian n
        = ((1 / 4 : ℂ) • heisenbergLaplacian n + (Complex.I * α) • pdoT n) -
            (-(1 / 4 : ℂ) • heisenbergLaplacian n + (Complex.I * α) • pdoT n) := by module
      _ = 0 := by rw [h, sub_self]
  have hHL : heisenbergLaplacian n = 0 := by
    have h2 := congrArg (fun P : LeftInvariantPDO n ↦ (2 : ℂ) • P) h0
    rw [smul_smul, smul_zero] at h2
    simpa using h2
  let f : CRHeisenberg n → ℂ := fun p ↦ (((p.horiz 0).re ^ 2 : ℝ) : ℂ)
  have hf : IsSmoothHn n f := by
    rw [isSmoothHn_iff]
    have hfn : f ∘ (CRHeisenberg.euclidCoords n).symm = fun w ↦ ((xCoord 0 w ^ 2 : ℝ) : ℂ) := by
      ext w
      have hx := xCoord_euclidCoords (n := n) 0 ((CRHeisenberg.euclidCoords n).symm w)
      rw [(CRHeisenberg.euclidCoords n).apply_symm_apply w] at hx
      dsimp only [Function.comp_apply, f]
      rw [← hx]
    rw [hfn]
    exact (Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
      ((contDiff_xCoord (n := n) 0).pow 2)
  have hleftX : ∀ j : Fin n, leftXC j f =
      if j = 0 then (fun p ↦ ((2 * (p.horiz 0).re : ℝ) : ℂ)) else (0 : CRHeisenberg n → ℂ) :=
    fun j ↦ by
    ext p
    rw [leftXC_def]
    by_cases hj : j = 0
    · subst hj
      have hfun : (fun s : ℝ ↦ f (p * CRHeisenberg.horizBasisRe 0 s)) =
          fun s : ℝ ↦ ((((p.horiz 0).re + s) ^ 2 : ℝ) : ℂ) := by
        ext s
        simp [f, CRHeisenberg.mul_horizBasisRe]
      have hd : HasDerivAt (fun s : ℝ ↦ ((((p.horiz 0).re + s) ^ 2 : ℝ) : ℂ))
          ((2 * (p.horiz 0).re : ℝ) : ℂ) 0 := by
        have hr : HasDerivAt (fun s : ℝ ↦ ((p.horiz 0).re + s) ^ 2)
            (2 * (p.horiz 0).re) 0 :=
          (((hasDerivAt_id (0 : ℝ)).const_add (p.horiz 0).re).pow 2).congr_deriv (by simp)
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr).congr_deriv (by simp)
      rw [hfun, hd.deriv]
      simp
    · have hfun : (fun s : ℝ ↦ f (p * CRHeisenberg.horizBasisRe j s)) = fun _ : ℝ ↦ f p := by
        ext s
        simp [f, CRHeisenberg.mul_horizBasisRe, Ne.symm hj]
      rw [hfun, deriv_const]
      simp [hj]
  have hleftY : ∀ j : Fin n, leftYC j f = 0 := fun j ↦ by
    ext p
    rw [leftYC_def]
    have hfun : (fun s : ℝ ↦ f (p * CRHeisenberg.horizBasisIm j s)) = fun _ : ℝ ↦ f p := by
      ext s
      simp [f, CRHeisenberg.mul_horizBasisIm, PiLp.single_apply]
      split_ifs <;> simp
    rw [hfun, deriv_const, Pi.zero_apply]
  have heval := congrArg (fun P : LeftInvariantPDO n ↦ P.apply f 1) hHL
  rw [heisenbergLaplacian_def, apply_sum_pdo _ _ hf, LeftInvariantPDO.apply_zero, Finset.sum_apply,
    Pi.zero_apply] at heval
  have hsm0 : IsSmoothHn n (0 : CRHeisenberg n → ℂ) := IsSmoothHn.const 0
  have hterm : ∀ j : Fin n,
      (pdoX j ^ 2 + pdoY j ^ 2).apply f 1 = if j = 0 then (2 : ℂ) else 0 := fun j ↦ by
    rw [LeftInvariantPDO.apply_add _ _ hf, Pi.add_apply, sq, sq,
      LeftInvariantPDO.apply_mul _ _ hf, LeftInvariantPDO.apply_mul _ _ hf,
      apply_pdoX j hf, apply_pdoY j hf, hleftY j, apply_pdoY j hsm0, leftYC_def]
    simp only [Pi.zero_apply, deriv_const, add_zero]
    rw [apply_pdoX j (hf.leftXC j), hleftX j]
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte]
      rw [leftXC_def]
      have hfun : (fun s : ℝ ↦ ((2 * (((1 : CRHeisenberg n) *
            CRHeisenberg.horizBasisRe 0 s).horiz 0).re : ℝ) : ℂ)) =
          fun s : ℝ ↦ ((2 * s : ℝ) : ℂ) := by
        ext s
        rw [CRHeisenberg.mul_horizBasisRe, CRHeisenberg.one_horiz, zero_add]
        simp
      rw [hfun]
      have hd : HasDerivAt (fun s : ℝ ↦ ((2 * s : ℝ) : ℂ)) (2 : ℂ) 0 :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_id (0 : ℝ)).const_mul 2)).congr_deriv (by simp)
      exact hd.deriv
    · simp only [hj, ↓reduceIte, leftXC_def, Pi.zero_apply, deriv_const]
  simp_rw [hterm] at heval
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
  norm_num at heval

/-- Exact product $(X_j - i Y_j)(X_j + i Y_j) = X_j^2 + Y_j^2 - 4i T$. -/
theorem lewyFactor_prod_eq {n : ℕ} (j : Fin n) :
    (pdoX j - Complex.I • pdoY j) * (pdoX j + Complex.I • pdoY j) =
      pdoX j ^ 2 + pdoY j ^ 2 - (4 * Complex.I) • pdoT n := by
  have hXY : pdoX j * pdoY j - pdoY j * pdoX j = -((4 : ℂ) • pdoT n) := by
    have hYX := pdoY_mul_pdoX_sub j j
    simp only [↓reduceIte] at hYX
    rw [← hYX]
    abel
  have hII : Complex.I • (Complex.I • (pdoY j * pdoY j)) = -(pdoY j * pdoY j) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  calc (pdoX j - Complex.I • pdoY j) * (pdoX j + Complex.I • pdoY j)
      = (pdoX j ^ 2 + pdoY j ^ 2) + Complex.I • (pdoX j * pdoY j - pdoY j * pdoX j) := by
        simp only [sq, sub_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
        rw [hII]
        module
    _ = pdoX j ^ 2 + pdoY j ^ 2 - (4 * Complex.I) • pdoT n := by
        rw [hXY, smul_neg, smul_smul]
        module

/-- Source erratum (`Invariant_DOP_Hn.tex`, `L154–161`):
$A A^\dagger \neq \Delta_{\mathbb{H}_1}$ because $A A^\dagger = \Delta_{\mathbb{H}_1} - 4 i T$. -/
theorem lewyFactor_prod_ne_heisenbergLaplacian :
    (pdoX (0 : Fin 1) - Complex.I • pdoY (0 : Fin 1)) *
        (pdoX (0 : Fin 1) + Complex.I • pdoY (0 : Fin 1)) ≠
      heisenbergLaplacian 1 := by
  intro h
  rw [lewyFactor_prod_eq (0 : Fin 1), heisenbergLaplacian_def, Fin.sum_univ_one] at h
  have h4T : (4 * Complex.I) • pdoT 1 = 0 := by
    calc (4 * Complex.I) • pdoT 1
        = (pdoX 0 ^ 2 + pdoY 0 ^ 2) -
            (pdoX 0 ^ 2 + pdoY 0 ^ 2 - (4 * Complex.I) • pdoT 1) := by abel
      _ = 0 := by rw [h, sub_self]
  have hval := congrArg (fun P : LeftInvariantPDO 1 ↦
    P.apply (fun p : CRHeisenberg 1 ↦ (p.vert : ℂ)) 1) h4T
  simp only [LeftInvariantPDO.apply_smul _ _ (isSmoothHn_vertC 1), apply_pdoT_vertC_one 1,
    LeftInvariantPDO.apply_zero, Pi.zero_apply, mul_one] at hval
  have him := congrArg Complex.im hval
  norm_num at him

end SourceErrataAndExpansion

/-! ### Cauchy–Riemann Analytic Continuation on `rectAB a b` -/

section AnalyticContinuation

private lemma eq_zero_of_cauchyRiemann_on {U : Opens ℂ} {S V : Set ℂ} (hSo : IsOpen S)
    (hSU : S ⊆ (U : Set ℂ)) (hVo : IsOpen V) (hVS : V ⊆ S) {z₀ : ℂ} (hz₀ : z₀ ∈ V)
    (hS_shrunk : ∃ δ₀ > 0, ∀ ε, 0 < ε → ε < δ₀ →
      IsPreconnected {z : ℂ | MapsTo (· + z) (Metric.closedBall (0 : ℂ) ε) S})
    (F : 𝓓'(U, ℂ))
    (hCR : ∀ η : 𝓓(U, ℂ), tsupport η ⊆ S →
      (∂_{(1 : ℂ)} F + Complex.I • ∂_{Complex.I} F).complexPairing η = 0)
    (hFV : Distribution.IsVanishingOn F V) :
    Distribution.IsVanishingOn F S := by
  intro φ hφ
  obtain ⟨δ₁, hδ₁, hδ₁S⟩ :=
    φ.hasCompactSupport.isCompact.exists_cthickening_subset_open hSo hφ
  obtain ⟨r₂, hr₂, hr₂V⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds hz₀)
  let δ₂ : ℝ := r₂ / 2
  have hδ₂ : 0 < δ₂ := half_pos hr₂
  have hball₂ : Metric.closedBall z₀ δ₂ ⊆ V :=
    (Metric.closedBall_subset_ball (half_lt_self hr₂)).trans hr₂V
  obtain ⟨δ₀, hδ₀, hS_pre⟩ := hS_shrunk
  let δ : ℝ := min (min δ₁ δ₂) δ₀ / 2
  have hδ : 0 < δ := half_pos (lt_min (lt_min hδ₁ hδ₂) hδ₀)
  let ρ : ℕ → ContDiffBump (0 : ℂ) := fun k ↦
    { rIn := δ / (2 * ((k : ℝ) + 1))
      rOut := δ / ((k : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := div_lt_div_of_pos_left hδ (by positivity) (by linarith) }
  have hρ_le_δ (k : ℕ) : (ρ k).rOut ≤ δ :=
    div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hρ_enlarge (k : ℕ) : Metric.closedBall (0 : ℂ) (ρ k).rOut + tsupport φ ⊆ S := by
    rintro w ⟨u, hu, y, hy, rfl⟩
    refine hδ₁S (Metric.mem_cthickening_of_dist_le (u + y) y δ₁ (tsupport φ) hy ?_)
    rw [dist_eq_norm, add_sub_cancel_right]
    exact (mem_closedBall_zero_iff.mp hu).trans ((hρ_le_δ k).trans
      ((half_le_self (by positivity)).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hρ_enlarge_U (k : ℕ) :
      Metric.closedBall (0 : ℂ) (ρ k).rOut + tsupport φ ⊆ (U : Set ℂ) :=
    (hρ_enlarge k).trans hSU
  have hρ_zero (k : ℕ) :
      F (TestFunction.mollify φ volume (ρ k) (hρ_enlarge_U k)) = 0 := by
    let ε := (ρ k).rOut
    have hε_pos : 0 < ε := (ρ k).rOut_pos
    have hε_lt_δ₀ : ε < δ₀ := (hρ_le_δ k).trans_lt
      ((half_lt_self (lt_min (lt_min hδ₁ hδ₂) hδ₀)).trans_le (min_le_right _ _))
    let ρ_test : 𝓓((⊤ : Opens ℂ), ℝ) :=
      ⟨(ρ k).normed volume, (ρ k).contDiff_normed, (ρ k).hasCompactSupport_normed,
        fun _ _ ↦ trivial⟩
    have htsupp_ρ : tsupport ρ_test = Metric.closedBall (0 : ℂ) ε := (ρ k).tsupport_normed_eq
    let S_ε : Set ℂ := {z : ℂ | MapsTo (· + z) (tsupport ρ_test) S}
    have hS_ε_open : IsOpen S_ε := ρ_test.hasCompactSupport.isCompact.isOpen_setOf_mapsTo_add hSo
    have hS_ε_pre : IsPreconnected S_ε := by
      simpa only [S_ε, htsupp_ρ] using hS_pre ε hε_pos hε_lt_δ₀
    have hz₀_mem : z₀ ∈ S_ε := fun w hw ↦ by
      rw [htsupp_ρ, Metric.mem_closedBall, dist_zero_right] at hw
      refine hVS (hball₂ (Metric.mem_closedBall.mpr ?_))
      rw [dist_eq_norm, add_sub_cancel_right]
      exact hw.trans ((hρ_le_δ k).trans ((half_le_self (by positivity)).trans
        ((min_le_left _ _).trans (min_le_right _ _))))
    have htrans_sub (z : ℂ) :
        tsupport (fun u : ℂ ↦ ρ_test (u - z)) ⊆ (· + z) '' tsupport ρ_test :=
      closure_minimal (fun u hu ↦ ⟨u - z, subset_tsupport _ hu, sub_add_cancel u z⟩)
        (ρ_test.hasCompactSupport.isCompact.image (continuous_add_const z)).isClosed
    let transTest (z : ℂ) (hz : MapsTo (· + z) (tsupport ρ_test) S) : 𝓓(U, ℝ) :=
      { toFun y := ρ_test (y - z)
        contDiff' := ρ_test.contDiff.comp (contDiff_id.sub contDiff_const)
        hasCompactSupport' := ρ_test.hasCompactSupport.comp_homeomorph (Homeomorph.subRight z)
        tsupport_subset' := fun y hy ↦ by
          rcases htrans_sub z hy with ⟨w, hw, rfl⟩; exact hSU (hz hw) }
    have hdiff_on : DifferentiableOn ℂ (F.translatePairing ρ_test) S_ε := fun z hz ↦ by
      have hzU : MapsTo (· + z) (tsupport ρ_test) (U : Set ℂ) := hz.mono_right hSU
      have hdR : DifferentiableAt ℝ (F.translatePairing ρ_test) z :=
        Distribution.differentiableAt_translatePairing F ρ_test hzU
      have hcr_sum : fderiv ℝ (F.translatePairing ρ_test) z 1 +
          Complex.I * fderiv ℝ (F.translatePairing ρ_test) z Complex.I = 0 := by
        rw [Distribution.fderiv_translatePairing_apply F ρ_test hzU 1,
          Distribution.fderiv_translatePairing_apply F ρ_test hzU Complex.I,
          Distribution.translatePairing_eq (∂_{(1 : ℂ)} F) (φ := transTest z hz) (fun _ ↦ rfl),
          Distribution.translatePairing_eq (∂_{Complex.I} F) (φ := transTest z hz) (fun _ ↦ rfl)]
        have hcp := hCR (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (transTest z hz))
          ((tsupport_comp_subset (map_zero Complex.ofRealCLM) (transTest z hz)).trans
            fun y hy ↦ by rcases htrans_sub z hy with ⟨w, hw, rfl⟩; exact hz hw)
        rw [Distribution.complexPairing_postcompCLM_ofRealCLM] at hcp
        simpa using hcp
      have hcr : fderiv ℝ (F.translatePairing ρ_test) z Complex.I =
          Complex.I • fderiv ℝ (F.translatePairing ρ_test) z 1 := by
        rw [smul_eq_mul]
        calc fderiv ℝ (F.translatePairing ρ_test) z Complex.I
            = -(Complex.I * Complex.I) * fderiv ℝ (F.translatePairing ρ_test) z Complex.I := by
              simp
          _ = -Complex.I * (0 - fderiv ℝ (F.translatePairing ρ_test) z 1) := by
              rw [← hcr_sum]; ring
          _ = Complex.I * fderiv ℝ (F.translatePairing ρ_test) z 1 := by ring
      exact (differentiableAt_complex_iff_differentiableAt_real.mpr
        ⟨hdR, hcr⟩).differentiableWithinAt
    have hvan_near : F.translatePairing ρ_test =ᶠ[𝓝 z₀] 0 := by
      filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
      have hzV : MapsTo (· + z) (tsupport ρ_test) V := fun w hw ↦ by
        rw [htsupp_ρ, Metric.mem_closedBall, dist_zero_right] at hw
        refine hball₂ (Metric.mem_closedBall.mpr ?_)
        rw [dist_eq_norm]
        calc ‖w + z - z₀‖ = ‖w + (z - z₀)‖ := by ring_nf
          _ ≤ ‖w‖ + ‖z - z₀‖ := norm_add_le _ _
          _ ≤ ε + δ := add_le_add hw (mem_ball_iff_norm.mp hz).le
          _ ≤ δ + δ := add_le_add (hρ_le_δ k) le_rfl
          _ = min (min δ₁ δ₂) δ₀ := by dsimp [δ]; ring
          _ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
      have hψV : tsupport (transTest z (hzV.mono_right hVS)) ⊆ V := fun y hy ↦ by
        rcases htrans_sub z hy with ⟨w, hw, rfl⟩
        exact hzV hw
      rw [Distribution.translatePairing_eq F (φ := transTest z (hzV.mono_right hVS))
        (fun _ ↦ rfl)]
      exact hFV _ hψV
    have h_eq0 : EqOn (F.translatePairing ρ_test) 0 S_ε :=
      (hdiff_on.analyticOnNhd hS_ε_open).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hS_ε_pre hz₀_mem hvan_near
    have hconv_swap : ⇑(TestFunction.mollify φ volume (ρ k) (hρ_enlarge_U k)) =
        (φ : ℂ → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ρ_test : ℂ → ℝ) := by
      ext x
      rw [TestFunction.mollify_apply, convolution_def, convolution_def]
      calc ∫ y : ℂ, (ρ k).normed volume y * φ (x - y)
          = ∫ u : ℂ, (ρ k).normed volume (x - u) * φ (x - (x - u)) :=
            (MeasureTheory.integral_sub_left_eq_self
              (fun y ↦ (ρ k).normed volume y * φ (x - y)) volume x).symm
        _ = ∫ u : ℂ, φ u * ρ_test (x - u) := integral_congr_ae (.of_forall fun u ↦ by
              dsimp only; rw [sub_sub_cancel, mul_comm]; rfl)
    have hφ_Sε : ∀ y ∈ tsupport φ, MapsTo (· + y) (tsupport ρ_test) (U : Set ℂ) := by
      intro y hy w hw
      rw [htsupp_ρ] at hw
      exact hρ_enlarge_U k (Set.add_mem_add hw hy)
    rw [F.apply_eq_integral_smul_translatePairing ρ_test
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport) φ.hasCompactSupport
      hφ_Sε hconv_swap]
    have hintegrand : ∀ y : ℂ, φ y • F.translatePairing ρ_test y = 0 := fun y ↦ by
      by_cases hy : y ∈ tsupport φ
      · have hySε : y ∈ S_ε := fun w hw ↦ by
          rw [htsupp_ρ] at hw
          exact hρ_enlarge k (Set.add_mem_add hw hy)
        rw [h_eq0 hySε, Pi.zero_apply, smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    simp_rw [hintegrand]
    exact integral_zero ℂ ℂ
  have htend_rOut : Tendsto (fun k : ℕ ↦ (ρ k).rOut) atTop (𝓝 0) := by
    simpa [ρ] using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact (tendsto_const_nhds_iff.mp (((F.continuous.tendsto φ).comp
    (TestFunction.tendsto_mollify φ volume htend_rOut hρ_enlarge_U)).congr hρ_zero)).symm

private lemma add_smul_comb {u x y : ℂ} {c d : ℝ} (hcd : c + d = 1) :
    u + (c • x + d • y) = c • (u + x) + d • (u + y) := by
  calc u + (c • x + d • y) = (c + d) • u + (c • x + d • y) := by rw [hcd, one_smul]
    _ = c • (u + x) + d • (u + y) := by simp only [smul_add, add_smul]; module

private lemma convex_rectAB (a b : ℝ) : Convex ℝ (rectAB a b : Set ℂ) := by
  intro x hx y hy c d hc hd hcd
  rw [SetLike.mem_coe, mem_rectAB_iff] at hx hy ⊢
  simp only [Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
  have hcomb {u v l r : ℝ} (hu : u ∈ Set.Ioo l r) (hv : v ∈ Set.Ioo l r) :
      c * u + d * v ∈ Set.Ioo l r := by
    rcases eq_or_lt_of_le hc with rfl | hc'
    · rw [zero_add] at hcd; subst hcd; simpa using hv
    · have hl : (c + d) * l = l := by rw [hcd, one_mul]
      have hr : (c + d) * r = r := by rw [hcd, one_mul]
      have h1 := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu.1 hc')
        (mul_le_mul_of_nonneg_left hv.1.le hd)
      have h2 := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu.2 hc')
        (mul_le_mul_of_nonneg_left hv.2.le hd)
      exact ⟨by linarith, by linarith⟩
  exact ⟨hcomb hx.1 hy.1, hcomb hx.2 hy.2⟩

theorem eq_zero_on_L_of_cauchyRiemann {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (F : 𝓓'(rectAB a b, ℂ))
    (hCR : ∀ η : 𝓓(rectAB a b, ℂ),
      tsupport η ⊆ {z : ℂ | z ∈ rectAB a b ∧ (z.re < 0 ∨ z.im < 0)} →
      (∂_{(1 : ℂ)} F + Complex.I • ∂_{Complex.I} F).complexPairing η = 0)
    (hV : Distribution.IsVanishingOn F {z : ℂ | z ∈ rectAB a b ∧ z.re < 0}) :
    Distribution.IsVanishingOn F {z : ℂ | z ∈ rectAB a b ∧ (z.re < 0 ∨ z.im < 0)} := by
  let S : Set ℂ := {z : ℂ | z ∈ rectAB a b ∧ (z.re < 0 ∨ z.im < 0)}
  let V : Set ℂ := {z : ℂ | z ∈ rectAB a b ∧ z.re < 0}
  have hSo : IsOpen S := (rectAB a b).isOpen.inter
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt Complex.continuous_im continuous_const))
  have hVo : IsOpen V :=
    (rectAB a b).isOpen.inter (isOpen_lt Complex.continuous_re continuous_const)
  let z₀ : ℂ := ⟨-(a / 2), -(b / 2)⟩
  have hz₀ : z₀ ∈ V := ⟨mem_rectAB_iff.mpr ⟨⟨by simp [z₀]; linarith, by simp [z₀]; linarith⟩,
    ⟨by simp [z₀]; linarith, by simp [z₀]; linarith⟩⟩, by simp [z₀, ha]⟩
  refine eq_zero_of_cauchyRiemann_on hSo (fun _ hz ↦ hz.1) hVo (fun _ hz ↦ ⟨hz.1, Or.inl hz.2⟩)
    hz₀ ⟨min (a / 2) (b / 2), lt_min (half_pos ha) (half_pos hb), fun ε _ hε_lt ↦ ?_⟩ F hCR hV
  let S_ε : Set ℂ := {z : ℂ | MapsTo (· + z) (Metric.closedBall (0 : ℂ) ε) S}
  have hball_z₀ : ∀ w ∈ Metric.closedBall (0 : ℂ) ε,
      w + z₀ ∈ rectAB a b ∧ (w + z₀).re < 0 ∧ (w + z₀).im < 0 := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    obtain ⟨hre1, hre2⟩ := abs_le.mp ((Complex.abs_re_le_norm w).trans hw)
    obtain ⟨him1, him2⟩ := abs_le.mp ((Complex.abs_im_le_norm w).trans hw)
    have hre : -a < (w + z₀).re ∧ (w + z₀).re < 0 := by
      simp [z₀]; constructor <;> linarith [hε_lt.trans_le (min_le_left _ _)]
    have him : -b < (w + z₀).im ∧ (w + z₀).im < 0 := by
      simp [z₀]; constructor <;> linarith [hε_lt.trans_le (min_le_right _ _)]
    exact ⟨mem_rectAB_iff.mpr ⟨⟨hre.1, hre.2.trans ha⟩, ⟨him.1, him.2.trans hb⟩⟩, hre.2, him.2⟩
  have hz₀_mem : z₀ ∈ S_ε := fun w hw ↦ ⟨(hball_z₀ w hw).1, Or.inl (hball_z₀ w hw).2.1⟩
  have hstar : StarConvex ℝ z₀ S_ε := fun y hy c d hc hd hcd u hu ↦ by
    change u + (c • z₀ + d • y) ∈ S; rw [add_smul_comb hcd]
    have hyu := hy hu
    refine ⟨convex_rectAB a b (hball_z₀ u hu).1 hyu.1 hc hd hcd, ?_⟩
    rcases hyu.2 with hyre | hyim
    · left
      have h1 : u.re + z₀.re < 0 := by simpa [Complex.add_re] using (hball_z₀ u hu).2.1
      have h2 : u.re + y.re < 0 := by simpa [Complex.add_re] using hyre
      simp only [Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le hc with rfl | _
      · rw [zero_add] at hcd; subst hcd; simpa using h2
      · nlinarith
    · right
      have h1 : u.im + z₀.im < 0 := by simpa [Complex.add_im] using (hball_z₀ u hu).2.2
      have h2 : u.im + y.im < 0 := by simpa [Complex.add_im] using hyim
      simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le hc with rfl | _
      · rw [zero_add] at hcd; subst hcd; simpa using h2
      · nlinarith
  exact (hstar.isPathConnected hz₀_mem).isConnected.isPreconnected

theorem eq_zero_on_RPos_of_cauchyRiemann {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (F : 𝓓'(rectAB a b, ℂ))
    (hCR : ∀ η : 𝓓(rectAB a b, ℂ),
      tsupport η ⊆ {z : ℂ | z ∈ rectAB a b ∧ 0 < z.re} →
      (∂_{(1 : ℂ)} F + Complex.I • ∂_{Complex.I} F).complexPairing η = 0)
    (hV : Distribution.IsVanishingOn F {z : ℂ | z ∈ rectAB a b ∧ 0 < z.re ∧ z.im < 0}) :
    Distribution.IsVanishingOn F {z : ℂ | z ∈ rectAB a b ∧ 0 < z.re} := by
  let S : Set ℂ := {z : ℂ | z ∈ rectAB a b ∧ 0 < z.re}
  let V : Set ℂ := {z : ℂ | z ∈ rectAB a b ∧ 0 < z.re ∧ z.im < 0}
  have hSo : IsOpen S :=
    (rectAB a b).isOpen.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hVo : IsOpen V := (rectAB a b).isOpen.inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_im continuous_const))
  let z₀ : ℂ := ⟨a / 2, -(b / 2)⟩
  have hz₀ : z₀ ∈ V := ⟨mem_rectAB_iff.mpr ⟨⟨by simp [z₀]; linarith, by simp [z₀]; linarith⟩,
    ⟨by simp [z₀]; linarith, by simp [z₀]; linarith⟩⟩, by simp [z₀, ha], by simp [z₀, hb]⟩
  refine eq_zero_of_cauchyRiemann_on hSo (fun _ hz ↦ hz.1) hVo (fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
    hz₀ ⟨1, zero_lt_one, fun ε _ _ ↦ ?_⟩ F hCR hV
  have hconv_S : Convex ℝ S := fun x hx y hy c d hc hd hcd ↦ by
    refine ⟨convex_rectAB a b hx.1 hy.1 hc hd hcd, ?_⟩
    simp only [Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le hc with rfl | _
    · rw [zero_add] at hcd; subst hcd; simpa using hy.2
    · nlinarith [hx.2, hy.2]
  have hconv_shrunk : Convex ℝ {z : ℂ | MapsTo (· + z) (Metric.closedBall (0 : ℂ) ε) S} :=
    fun x hx y hy c d hc hd hcd u hu ↦ by
      change u + (c • x + d • y) ∈ S; rw [add_smul_comb hcd]
      exact hconv_S (hx hu) (hy hu) hc hd hcd
  exact hconv_shrunk.isPreconnected

end AnalyticContinuation

/-! ### Constructive Lewy Non-Solvability of `lewyFactorP n` at `1` -/

section LewyNonSolvability

private def lewyGExt (z : ℂ) : ℂ :=
  if 0 < z.re then Complex.I * (Real.pi : ℂ) * (lewyGInt z.im : ℂ) else 0

private lemma locallyIntegrable_lewyGExt : LocallyIntegrable lewyGExt volume := by
  have hm : AEStronglyMeasurable lewyGExt volume :=
    (Measurable.ite (measurableSet_lt measurable_const Complex.continuous_re.measurable)
      (measurable_const.mul (Complex.continuous_ofReal.comp
        (contDiff_lewyGInt.continuous.comp Complex.continuous_im)).measurable)
      measurable_const).aestronglyMeasurable
  have hmaj : LocallyIntegrable (fun z : ℂ ↦ Real.pi * |lewyGInt z.im|) volume :=
    (continuous_const.mul
      ((contDiff_lewyGInt.continuous.comp Complex.continuous_im).abs)).locallyIntegrable
  refine hmaj.mono hm (.of_forall fun z ↦ ?_)
  dsimp only [lewyGExt]
  split_ifs
  · exact le_of_eq (by
      rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg _))])
  · rw [norm_zero]; positivity

private lemma lewyDG_vanish_L (a b : ℝ) :
    Distribution.IsVanishingOn (Distribution.ofFun (rectAB a b) lewyGExt volume ⊤)
      {z : ℂ | z ∈ rectAB a b ∧ (z.re < 0 ∨ z.im < 0)} := by
  intro φ hφ
  rw [Distribution.ofFun_apply (locallyIntegrable_lewyGExt.locallyIntegrableOn _)]
  have hint0 : ∀ z : ℂ, φ z • lewyGExt z = 0 := fun z ↦ by
    by_cases hz : z ∈ tsupport φ
    · obtain ⟨_, hre | him⟩ := hφ hz
      · simp [lewyGExt, hre.not_gt]
      · simp [lewyGExt, lewyGInt_eq_zero_of_nonpos him.le]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  simp_rw [hint0]; exact integral_zero ℂ ℂ

private lemma deriv_testFun_re {a b : ℝ} (η : 𝓓(rectAB a b, ℂ)) (s t : ℝ) :
    deriv (fun x : ℝ ↦ η ((x : ℂ) + (t : ℂ) * Complex.I)) s =
      (∂_{(1 : ℂ)} η) ((s : ℂ) + (t : ℂ) * Complex.I) := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ) s := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_id s)).add_const ((t : ℂ) * Complex.I)
  rw [TestFunction.lineDerivOp_apply_eq_fderiv]
  exact ((η.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h1).deriv

private lemma deriv_testFun_im {a b : ℝ} (η : 𝓓(rectAB a b, ℂ)) (s t : ℝ) :
    deriv (fun y : ℝ ↦ η ((s : ℂ) + (y : ℂ) * Complex.I)) t =
      (∂_{Complex.I} η) ((s : ℂ) + (t : ℂ) * Complex.I) := by
  have hI : HasDerivAt (fun y : ℝ ↦ (s : ℂ) + (y : ℂ) * Complex.I) Complex.I t := by
    have hmul : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_id t)).mul_const Complex.I
    simpa using hmul.const_add (s : ℂ)
  rw [TestFunction.lineDerivOp_apply_eq_fderiv]
  exact ((η.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hI).deriv

private lemma integrable_lineDeriv_mul_lewyGExt {a b : ℝ} (v : ℂ) (η : 𝓓(rectAB a b, ℂ)) :
    Integrable (fun z : ℂ ↦ (∂_{v} η) z * lewyGExt z) volume := by
  have hm : AEStronglyMeasurable (fun z : ℂ ↦ (∂_{v} η) z * lewyGExt z) volume :=
    (∂_{v} η).continuous.aestronglyMeasurable.mul locallyIntegrable_lewyGExt.aestronglyMeasurable
  have hmaj : Integrable (fun z : ℂ ↦ ‖(∂_{v} η) z‖ * (Real.pi * |lewyGInt z.im|)) volume :=
    Continuous.integrable_of_hasCompactSupport ((∂_{v} η).continuous.norm.mul
      (continuous_const.mul ((contDiff_lewyGInt.continuous.comp Complex.continuous_im).abs)))
      (∂_{v} η).hasCompactSupport.norm.mul_right
  refine hmaj.mono' hm (.of_forall fun z ↦ ?_)
  rw [norm_mul]; dsimp only [lewyGExt]
  split_ifs
  · exact le_of_eq (by
      rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos])
  · rw [norm_zero, mul_zero]; positivity

private lemma integrable_eta_lewyG {a b : ℝ} (η : 𝓓(rectAB a b, ℂ)) :
    Integrable (fun z : ℂ ↦ η z * if 0 < z.re then (lewyG z.im : ℂ) else 0) volume := by
  have hm : AEStronglyMeasurable
      (fun z : ℂ ↦ η z * if 0 < z.re then (lewyG z.im : ℂ) else 0) volume :=
    (η.continuous.measurable.mul (Measurable.ite
      (measurableSet_lt measurable_const Complex.continuous_re.measurable)
      (Complex.continuous_ofReal.comp
        (contDiff_lewyG.continuous.comp Complex.continuous_im)).measurable
      measurable_const)).aestronglyMeasurable
  have hmaj : Integrable (fun z : ℂ ↦ ‖η z‖ * ‖(lewyG z.im : ℂ)‖) volume :=
    Continuous.integrable_of_hasCompactSupport (η.continuous.norm.mul
      (Complex.continuous_ofReal.comp (contDiff_lewyG.continuous.comp Complex.continuous_im)).norm)
      η.hasCompactSupport.norm.mul_right
  refine hmaj.mono' hm (.of_forall fun z ↦ ?_)
  rw [norm_mul]; split_ifs
  · simp only [Complex.norm_real, Real.norm_eq_abs, le_refl]
  · rw [norm_zero, mul_zero]; positivity

private lemma integrable_realProd_of_complex {f : ℂ → ℂ} (hf : Integrable f volume) :
    Integrable (fun p : ℝ × ℝ ↦ f (Complex.measurableEquivRealProd.symm p))
      (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding).2 hf

private lemma testFun_eq_zero_of_notMem_rectAB {a b : ℝ} (η : 𝓓(rectAB a b, ℂ)) {z : ℂ}
    (hz : z ∉ rectAB a b) : η z = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (η.tsupport_subset hmem)

private lemma lewyDG_cauchyRiemann {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (η : 𝓓(rectAB a b, ℂ)) :
    (∂_{(1 : ℂ)} (Distribution.ofFun (rectAB a b) lewyGExt volume ⊤) +
        Complex.I • ∂_{Complex.I}
          (Distribution.ofFun (rectAB a b) lewyGExt volume ⊤)).complexPairing η =
      Complex.I * (Real.pi : ℂ) * (∫ t : ℝ, η ((t : ℂ) * Complex.I) * (lewyGInt t : ℂ)) -
        (Real.pi : ℂ) * ∫ z : ℂ, η z * if 0 < z.re then (lewyG z.im : ℂ) else 0 := by
  let DG : 𝓓'(rectAB a b, ℂ) := Distribution.ofFun (rectAB a b) lewyGExt volume ⊤
  have hloc := locallyIntegrable_lewyGExt.locallyIntegrableOn (rectAB a b : Set ℂ)
  change (∂_{(1 : ℂ)} DG + Complex.I • ∂_{Complex.I} DG).complexPairing η = _
  rw [Distribution.complexPairing_add, Distribution.complexPairing_smul,
    Distribution.complexPairing_lineDerivOp, Distribution.complexPairing_lineDerivOp,
    Distribution.complexPairing_ofFun hloc, Distribution.complexPairing_ofFun hloc]
  have hsymm : ∀ s t : ℝ, Complex.measurableEquivRealProd.symm (s, t) =
      (s : ℂ) + (t : ℂ) * Complex.I := fun s t ↦ by apply Complex.ext <;> simp
  have hre_term :
      (∫ z : ℂ, (∂_{(1 : ℂ)} η) z * lewyGExt z) =
        -(Complex.I * (Real.pi : ℂ) *
          ∫ t : ℝ, η ((t : ℂ) * Complex.I) * (lewyGInt t : ℂ)) := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp',
      Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _
        (integrable_realProd_of_complex (integrable_lineDeriv_mul_lewyGExt 1 η))]
    have hinner : ∀ t : ℝ,
        (∫ s : ℝ, (∂_{(1 : ℂ)} η) (Complex.measurableEquivRealProd.symm (s, t)) *
            lewyGExt (Complex.measurableEquivRealProd.symm (s, t))) =
          -(Complex.I * (Real.pi : ℂ) * (η ((t : ℂ) * Complex.I) * (lewyGInt t : ℂ))) := by
      intro t
      let f : ℝ → ℂ := fun x ↦ η ((x : ℂ) + (t : ℂ) * Complex.I)
      have hcont_df : Continuous (deriv f) := by
        have hdf : deriv f = fun x ↦ (∂_{(1 : ℂ)} η) ((x : ℂ) + (t : ℂ) * Complex.I) :=
          funext fun x ↦ deriv_testFun_re η x t
        rw [hdf]
        exact (∂_{(1 : ℂ)} η).continuous.comp (Complex.continuous_ofReal.add continuous_const)
      have hcut : (fun s : ℝ ↦ (∂_{(1 : ℂ)} η) (Complex.measurableEquivRealProd.symm (s, t)) *
            lewyGExt (Complex.measurableEquivRealProd.symm (s, t))) =
          Set.indicator (Set.Ioc 0 a)
            (fun s : ℝ ↦ Complex.I * (Real.pi : ℂ) * (lewyGInt t : ℂ) * deriv f s) := by
        ext s
        rw [hsymm s t, ← deriv_testFun_re η s t]
        have hre : ((s : ℂ) + (t : ℂ) * Complex.I).re = s := by simp
        have him : ((s : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
        dsimp only [lewyGExt]
        rw [hre, him]
        by_cases h0 : 0 < s
        · by_cases hsa : s ≤ a
          · have hs_mem : s ∈ Set.Ioc 0 a := ⟨h0, hsa⟩
            simp only [h0, ↓reduceIte, Set.indicator_of_mem hs_mem]
            dsimp only [f]
            ring
          · have hs_not : s ∉ Set.Ioc 0 a := fun h ↦ hsa h.2
            have hvan : f =ᶠ[𝓝 s] 0 := by
              filter_upwards [isOpen_Ioi.mem_nhds (lt_of_not_ge hsa)] with x hx
              exact testFun_eq_zero_of_notMem_rectAB η (by rw [mem_rectAB_iff]; simp [hx.not_gt])
            simp only [h0, ↓reduceIte, Set.indicator_of_notMem hs_not]
            dsimp only [f] at hvan ⊢
            simp [hvan.deriv_eq]
        · have hs_not : s ∉ Set.Ioc 0 a := fun h ↦ h0 h.1
          simp only [h0, ↓reduceIte, mul_zero, Set.indicator_of_notMem hs_not]
      rw [hcut, MeasureTheory.integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_deriv_eq_sub (f := f)
          (fun x _ ↦ (η.contDiff.differentiable (by simp) _).comp x
            ((Complex.ofRealCLM.differentiableAt).add_const _))
          (hcont_df.intervalIntegrable 0 a)]
      have ha_zero : f a = 0 := testFun_eq_zero_of_notMem_rectAB η (by rw [mem_rectAB_iff]; simp)
      dsimp only [f] at ha_zero ⊢
      rw [ha_zero]
      simp only [Complex.ofReal_zero, zero_add, zero_sub]
      ring
    simp_rw [hinner]
    rw [integral_neg, integral_const_mul]
  have him_term :
      (∫ z : ℂ, (∂_{Complex.I} η) z * lewyGExt z) =
        -(Complex.I * (Real.pi : ℂ) *
          ∫ z : ℂ, η z * if 0 < z.re then (lewyG z.im : ℂ) else 0) := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp',
      Measure.volume_eq_prod, MeasureTheory.integral_prod _
        (integrable_realProd_of_complex (integrable_lineDeriv_mul_lewyGExt Complex.I η)),
      ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp',
      Measure.volume_eq_prod, MeasureTheory.integral_prod _
        (integrable_realProd_of_complex (integrable_eta_lewyG η))]
    have hslice : ∀ s : ℝ,
        (∫ t : ℝ, (∂_{Complex.I} η) (Complex.measurableEquivRealProd.symm (s, t)) *
            lewyGExt (Complex.measurableEquivRealProd.symm (s, t))) =
          -(Complex.I * (Real.pi : ℂ) *
            ∫ t : ℝ, η (Complex.measurableEquivRealProd.symm (s, t)) *
              if 0 < (Complex.measurableEquivRealProd.symm (s, t)).re then
                (lewyG (Complex.measurableEquivRealProd.symm (s, t)).im : ℂ) else 0) := by
      intro s
      simp_rw [hsymm s]
      have hre_s : ∀ t : ℝ, ((s : ℂ) + (t : ℂ) * Complex.I).re = s := fun _ ↦ by simp
      have him_t : ∀ t : ℝ, ((s : ℂ) + (t : ℂ) * Complex.I).im = t := fun _ ↦ by simp
      by_cases hs : 0 < s
      · let φ : ℝ → ℂ := fun y ↦ η ((s : ℂ) + (y : ℂ) * Complex.I)
        have hφ_deriv : ∀ y : ℝ, HasDerivAt φ (deriv φ y) y := fun y ↦
          ((η.contDiff.differentiable (by simp) _).comp y
            (((Complex.ofRealCLM.differentiableAt).mul_const Complex.I).const_add _)).hasDerivAt
        have hcont_dφ : Continuous (deriv φ) := by
          have hd : deriv φ = fun y ↦ (∂_{Complex.I} η) ((s : ℂ) + (y : ℂ) * Complex.I) :=
            funext fun y ↦ deriv_testFun_im η s y
          rw [hd]
          exact (∂_{Complex.I} η).continuous.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        have hibp := intervalIntegral.integral_deriv_mul_eq_sub
          (fun y _ ↦ hφ_deriv y)
          (fun y _ ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_lewyGInt y))
          (hcont_dφ.intervalIntegrable (-b) b)
          ((Complex.ofRealCLM.continuous.comp contDiff_lewyG.continuous).intervalIntegrable (-b) b)
        have hφ_b : φ b = 0 := testFun_eq_zero_of_notMem_rectAB η (by rw [mem_rectAB_iff]; simp)
        have hφ_negb : φ (-b) = 0 :=
          testFun_eq_zero_of_notMem_rectAB η (by rw [mem_rectAB_iff]; simp)
        rw [hφ_b, hφ_negb, zero_mul, zero_mul, sub_self] at hibp
        have hint_neg : (∫ t in (-b)..b, deriv φ t * (lewyGInt t : ℂ)) =
            -∫ t in (-b)..b, φ t * (lewyG t : ℂ) := eq_neg_of_add_eq_zero_left
          ((intervalIntegral.integral_add
            ((hcont_dφ.mul (Complex.ofRealCLM.continuous.comp
              contDiff_lewyGInt.continuous)).intervalIntegrable (-b) b)
            (((η.continuous.comp (continuous_const.add
              (Complex.continuous_ofReal.mul continuous_const))).mul
              (Complex.ofRealCLM.continuous.comp
                contDiff_lewyG.continuous)).intervalIntegrable (-b) b)).symm.trans hibp)
        have hlhs_cut : (∫ t : ℝ, (∂_{Complex.I} η) ((s : ℂ) + (t : ℂ) * Complex.I) *
              lewyGExt ((s : ℂ) + (t : ℂ) * Complex.I)) =
            (Complex.I * (Real.pi : ℂ)) * ∫ t in (-b)..b, deriv φ t * (lewyGInt t : ℂ) := by
          rw [intervalIntegral.integral_of_le (by linarith),
            ← MeasureTheory.integral_indicator measurableSet_Ioc, ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only
          rw [← deriv_testFun_im η s t]
          dsimp only [lewyGExt]
          simp only [hre_s t, him_t t, hs, ↓reduceIte]
          by_cases ht : t ∈ Set.Ioc (-b) b
          · rw [Set.indicator_of_mem ht]; ring
          · have hnotin : (s : ℂ) + (t : ℂ) * Complex.I ∉ tsupport η := fun hmem ↦ by
              have hrect := η.tsupport_subset hmem
              rw [SetLike.mem_coe, mem_rectAB_iff, hre_s t, him_t t] at hrect
              exact ht ⟨hrect.2.1, hrect.2.2.le⟩
            have hvan : φ =ᶠ[𝓝 t] 0 := by
              filter_upwards [((continuous_const.add
                (Complex.continuous_ofReal.mul continuous_const)).continuousAt).preimage_mem_nhds
                ((isClosed_tsupport _).isOpen_compl.mem_nhds hnotin)] with y hy
              have hy' : (s : ℂ) + (y : ℂ) * Complex.I ∉ tsupport η := hy
              dsimp only [φ]
              exact image_eq_zero_of_notMem_tsupport hy'
            dsimp only [φ] at hvan
            simp [Set.indicator_of_notMem ht, hvan.deriv_eq]
        have hrhs_cut : (∫ t : ℝ, η ((s : ℂ) + (t : ℂ) * Complex.I) *
              if 0 < ((s : ℂ) + (t : ℂ) * Complex.I).re then
                (lewyG ((s : ℂ) + (t : ℂ) * Complex.I).im : ℂ) else 0) =
            ∫ t in (-b)..b, φ t * (lewyG t : ℂ) := by
          rw [intervalIntegral.integral_of_le (by linarith),
            ← MeasureTheory.integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          simp only [hre_s t, him_t t, hs, ↓reduceIte]
          by_cases ht : t ∈ Set.Ioc (-b) b
          · rw [Set.indicator_of_mem ht]
          · have hout : (s : ℂ) + (t : ℂ) * Complex.I ∉ rectAB a b := fun hmem ↦ by
              rw [mem_rectAB_iff, hre_s t, him_t t] at hmem
              exact ht ⟨hmem.2.1, hmem.2.2.le⟩
            rw [Set.indicator_of_notMem ht, testFun_eq_zero_of_notMem_rectAB η hout, zero_mul]
        rw [hlhs_cut, hrhs_cut, hint_neg]
        ring
      · simp [lewyGExt, hre_s, hs]
    simp_rw [hslice]; rw [integral_neg, integral_const_mul]
  rw [hre_term, him_term]
  calc -(-(Complex.I * (Real.pi : ℂ) *
          (∫ t : ℝ, η ((t : ℂ) * Complex.I) * (lewyGInt t : ℂ)))) +
        Complex.I * -(-(Complex.I * (Real.pi : ℂ) *
          ∫ z : ℂ, η z * if 0 < z.re then (lewyG z.im : ℂ) else 0))
      = Complex.I * (Real.pi : ℂ) * (∫ t : ℝ, η ((t : ℂ) * Complex.I) * (lewyGInt t : ℂ)) +
          (Complex.I * Complex.I) * (Real.pi : ℂ) *
            ∫ z : ℂ, η z * if 0 < z.re then (lewyG z.im : ℂ) else 0 := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

private lemma complexPairing_eq_zero_of_isVanishingOn {U : Opens ℂ} {F : 𝓓'(U, ℂ)}
    {S : Set ℂ} (hF : Distribution.IsVanishingOn F S) {η : 𝓓(U, ℂ)} (hη : tsupport η ⊆ S) :
    F.complexPairing η = 0 := by
  rw [Distribution.complexPairing_apply,
    hF _ ((tsupport_comp_subset (map_zero Complex.reCLM) η).trans hη),
    hF _ ((tsupport_comp_subset (map_zero Complex.imCLM) η).trans hη), mul_zero, add_zero]

private def cutoffBase (u : ℝ) : ℝ :=
  Real.smoothTransition (2 - 4 * u ^ 2)

private lemma contDiff_cutoffBase : ContDiff ℝ (⊤ : ℕ∞) cutoffBase := by
  have hfn : cutoffBase = fun u : ℝ ↦ Real.smoothTransition (2 - 4 * u ^ 2) := rfl
  rw [hfn]
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

private lemma cutoffBase_nonneg (u : ℝ) : 0 ≤ cutoffBase u :=
  Real.smoothTransition.nonneg _

private lemma cutoffBase_eq_one {u : ℝ} (hu : |u| ≤ 1 / 2) : cutoffBase u = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : u ^ 2 ≤ 1 / 4 := by rw [← sq_abs u]; nlinarith [abs_nonneg u]
  linarith

private lemma cutoffBase_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : cutoffBase u = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : 1 ≤ u ^ 2 := by rw [← sq_abs u]; nlinarith [abs_nonneg u]
  linarith

private lemma exists_bound_iteratedFDeriv_cutoffBase (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k ≤ N, ∀ u : ℝ, ‖iteratedFDeriv ℝ k cutoffBase u‖ ≤ B := by
  have hbdd : ∀ k : ℕ, ∃ B_k : ℝ, 0 ≤ B_k ∧ ∀ u : ℝ,
      ‖iteratedFDeriv ℝ k cutoffBase u‖ ≤ B_k := fun k ↦ by
    have hcont : Continuous fun u : ℝ ↦ iteratedFDeriv ℝ k cutoffBase u :=
      contDiff_cutoffBase.continuous_iteratedFDeriv (by simp)
    obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max C₀ 0, le_max_right _ _, fun u ↦ ?_⟩
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · exact (hC₀ u hu).trans (le_max_left _ _)
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
      have hgt : 1 < |u| := by
        rcases hu with hlt | hgt <;> [exact lt_abs.mpr (Or.inr (by linarith));
          exact lt_abs.mpr (Or.inl hgt)]
      have hvan : cutoffBase =ᶠ[𝓝 u] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with x hx
        exact cutoffBase_eq_zero hx.le
      rw [(hvan.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact le_max_right _ _
  choose B_k hB_nonneg hB_le using hbdd
  refine ⟨1 + (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one B_k, ?_, fun k hk u ↦ ?_⟩
  · have h0 := (hB_nonneg 0).trans
      (Finset.le_sup' B_k (Finset.mem_range_succ_iff.mpr (Nat.zero_le N)))
    linarith
  · have h1 := (hB_le k u).trans (Finset.le_sup' B_k (Finset.mem_range_succ_iff.mpr hk)); linarith

private lemma rePow_cutoffEps_bound {a b : ℝ} (N : ℕ) (η : 𝓓(rectAB a b, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ i ≤ N, ∀ z : ℂ,
      ‖iteratedFDeriv ℝ i
          (fun w : ℂ ↦ (cutoffBase (w.re / ε) * w.re ^ (N + 1) : ℝ) • η w) z‖ ≤
        C * ε := by
  obtain ⟨B, hB1, hB⟩ := exists_bound_iteratedFDeriv_cutoffBase N
  have hη_bdd : ∃ Mη : ℝ, 0 ≤ Mη ∧ ∀ l ≤ N, ∀ w : ℂ, ‖iteratedFDeriv ℝ l η w‖ ≤ Mη := by
    obtain ⟨C₀, hC₀⟩ := η.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      (Continuous.finset_sup'_apply Finset.nonempty_range_add_one fun l _ ↦
        (η.contDiff.continuous_iteratedFDeriv (by simp)).norm).continuousOn
    refine ⟨max C₀ 0, le_max_right _ _, fun l hl w ↦ ?_⟩
    by_cases hw : w ∈ tsupport η
    · have hle := Finset.le_sup' (fun m ↦ ‖iteratedFDeriv ℝ m (η : ℂ → ℂ) w‖)
        (Finset.mem_range_succ_iff.mpr hl)
      have hnn : 0 ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun m ↦ ‖iteratedFDeriv ℝ m (η : ℂ → ℂ) w‖) := (norm_nonneg _).trans hle
      have hC := hC₀ w hw
      rw [Real.norm_of_nonneg hnn] at hC; exact (hle.trans hC).trans (le_max_left _ _)
    · have hvan : (η : ℂ → ℂ) =ᶠ[𝓝 w] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hw] with _ hx
        exact image_eq_zero_of_notMem_tsupport hx
      rw [(hvan.iteratedFDeriv ℝ l).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact le_max_right _ _
  obtain ⟨Mη, hMη_nn, hMη⟩ := hη_bdd
  let C_re : ℝ := ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (j + 1),
    (j.choose k : ℝ) * B * ((N + 1).descFactorial (j - k) : ℝ)
  have hCre_nn : 0 ≤ C_re :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  let Ctot : ℝ := ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * C_re * Mη
  refine ⟨Ctot, Finset.sum_nonneg fun _ _ ↦ by positivity, fun ε hε0 hε1 i hi z ↦ ?_⟩
  let gε : ℝ → ℝ := fun u ↦ cutoffBase (u / ε) * u ^ (N + 1)
  have hgε_sm : ContDiff ℝ (⊤ : ℕ∞) gε :=
    (contDiff_cutoffBase.comp (contDiff_id.div_const ε)).mul (contDiff_id.pow (N + 1))
  have hgε_1d : ∀ j ≤ N, ∀ u : ℝ, ‖iteratedFDeriv ℝ j gε u‖ ≤ C_re * ε := fun j hj u ↦ by
    by_cases hu : |u| ≤ ε
    · have hg_cut (k : ℕ) (hk : k ≤ N) :
          ‖iteratedFDeriv ℝ k (fun x : ℝ ↦ cutoffBase (x / ε)) u‖ ≤ B * (ε⁻¹) ^ k := by
        let L : ℝ →L[ℝ] ℝ := ε⁻¹ • ContinuousLinearMap.id ℝ ℝ
        have hL_norm : ‖L‖ ≤ ε⁻¹ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε0),
            ContinuousLinearMap.norm_id, mul_one]
        rw [show (fun x : ℝ ↦ cutoffBase (x / ε)) = cutoffBase ∘ L from
          funext fun x ↦ by simp [L, div_eq_mul_inv, mul_comm]]
        exact (L.norm_iteratedFDeriv_comp_right_le contDiff_cutoffBase u (by simp)).trans
          (mul_le_mul (hB k hk (L u)) (pow_le_pow_left₀ (norm_nonneg L) hL_norm k)
            (by positivity) (by positivity))
      have hpow (m : ℕ) : ‖iteratedFDeriv ℝ m (fun x : ℝ ↦ x ^ (N + 1)) u‖ ≤
          ((N + 1).descFactorial m : ℝ) * ε ^ (N + 1 - m) := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_pow, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
        gcongr
      refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ)
        (contDiff_cutoffBase.comp (contDiff_id.div_const ε)) (contDiff_id.pow (N + 1))
        u (n := j) (mod_cast le_top)).trans ((?_: _ ≤ _).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun m ↦ ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℝ) * B * ((N + 1).descFactorial (m - k) : ℝ))
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Finset.mem_range_succ_iff.mpr hj)) hε0.le))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkj : k ≤ j := Finset.mem_range_succ_iff.mp hk
      have hε_pow : (ε⁻¹) ^ k * ε ^ (N + 1 - (j - k)) ≤ ε := by
        have hexp : N + 1 - (j - k) = (N + 1 - j) + k := by omega
        rw [hexp, pow_add, ← mul_assoc, mul_comm ((ε⁻¹) ^ k), mul_assoc,
          ← mul_pow, inv_mul_cancel₀ hε0.ne', one_pow, mul_one]
        exact pow_le_of_le_one hε0.le hε1 (by omega)
      calc (j.choose k : ℝ) * ‖iteratedFDeriv ℝ k (fun x : ℝ ↦ cutoffBase (x / ε)) u‖ *
            ‖iteratedFDeriv ℝ (j - k) (fun x : ℝ ↦ x ^ (N + 1)) u‖
          ≤ (j.choose k : ℝ) * (B * (ε⁻¹) ^ k) *
              (((N + 1).descFactorial (j - k) : ℝ) * ε ^ (N + 1 - (j - k))) := by
            gcongr; exacts [hg_cut k (hkj.trans hj), hpow (j - k)]
        _ = (j.choose k : ℝ) * B * ((N + 1).descFactorial (j - k) : ℝ) *
              ((ε⁻¹) ^ k * ε ^ (N + 1 - (j - k))) := by ring
        _ ≤ (j.choose k : ℝ) * B * ((N + 1).descFactorial (j - k) : ℝ) * ε := by gcongr
    · rw [not_le] at hu
      have hvan : gε =ᶠ[𝓝 u] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with x hx
        have h1 : 1 ≤ |x / ε| := by rw [abs_div, abs_of_pos hε0, one_le_div hε0]; exact hx.le
        simp [gε, cutoffBase_eq_zero h1]
      rw [(hvan.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      positivity
  have hre_ℂ (j : ℕ) (hj : j ≤ N) (w : ℂ) :
      ‖iteratedFDeriv ℝ j (fun u : ℂ ↦ (gε u.re : ℂ)) w‖ ≤ C_re * ε := by
    have hof_norm : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    have hre_norm : ‖Complex.reCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
        simpa using Complex.abs_re_le_norm u
    change ‖iteratedFDeriv ℝ j (Complex.ofRealCLM ∘ (gε ∘ Complex.reCLM)) w‖ ≤ _
    calc ‖iteratedFDeriv ℝ j (Complex.ofRealCLM ∘ (gε ∘ Complex.reCLM)) w‖
        ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ j (gε ∘ Complex.reCLM) w‖ :=
          Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
            (hgε_sm.comp (Complex.reCLM.contDiff.of_le (by exact_mod_cast le_top)) |>.contDiffAt)
            (by exact_mod_cast le_top) (n := j)
      _ ≤ 1 * (‖iteratedFDeriv ℝ j gε w.re‖ * ‖Complex.reCLM‖ ^ j) := by
          gcongr
          exact Complex.reCLM.norm_iteratedFDeriv_comp_right_le hgε_sm w (i := j) (by simp)
      _ ≤ 1 * ((C_re * ε) * 1 ^ j) := by gcongr; exact hgε_1d j hj w.re
      _ = C_re * ε := by ring
  rw [show (fun w : ℂ ↦ (cutoffBase (w.re / ε) * w.re ^ (N + 1) : ℝ) • η w) =
      (fun w : ℂ ↦ (gε w.re : ℂ)) * (η : ℂ → ℂ) from funext fun w ↦ by
    simp [gε, Complex.real_smul]]
  refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ)
    ((Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
      (hgε_sm.comp (Complex.reCLM.contDiff.of_le (by exact_mod_cast le_top))))
    η.contDiff z (n := i) (mod_cast le_top)).trans ?_
  calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j (fun u : ℂ ↦ (gε u.re : ℂ)) z‖ * ‖iteratedFDeriv ℝ (i - j) η z‖
      ≤ ∑ j ∈ Finset.range (i + 1), (N.choose j : ℝ) * (C_re * ε) * Mη := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hji : j ≤ i := Finset.mem_range_succ_iff.mp hj
        exact mul_le_mul (mul_le_mul (by exact_mod_cast Nat.choose_le_choose j hi)
          (hre_ℂ j (hji.trans hi) z) (norm_nonneg _) (by positivity))
          (hMη (i - j) ((Nat.sub_le i j).trans hi) z) (norm_nonneg _) (by positivity)
    _ ≤ ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (C_re * ε) * Mη :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hi))
          fun _ _ _ ↦ by positivity
    _ = Ctot * ε := by
        simp only [Ctot, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma contDiff_rePow (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ z.re ^ m) :=
  (Complex.reCLM.contDiff.of_le (by exact_mod_cast le_top)).pow m

private lemma lewyT_rePow_step {a b : ℝ} (T : 𝓓'(rectAB a b, ℂ))
    (hTCR : ∀ η : 𝓓(rectAB a b, ℂ),
      (∂_{(1 : ℂ)} T + Complex.I • ∂_{Complex.I} T).complexPairing η =
        -Complex.I * (Real.pi : ℂ) * ∫ t : ℝ, η ((t : ℂ) * Complex.I) * (lewyGInt t : ℂ))
    (m : ℕ) (η : 𝓓(rectAB a b, ℂ)) :
    ((m + 1 : ℕ) : ℂ) * T.complexPairing (TestFunction.smulLeftCLM (contDiff_rePow m) η) =
      -T.complexPairing (TestFunction.smulLeftCLM (contDiff_rePow (m + 1))
        (∂_{(1 : ℂ)} η + Complex.I • ∂_{Complex.I} η)) := by
  let S_m1 := TestFunction.smulLeftCLM (contDiff_rePow (m + 1)) η
  have hleib :
      ∂_{(1 : ℂ)} S_m1 + Complex.I • ∂_{Complex.I} S_m1 =
        ((m + 1 : ℕ) : ℂ) • TestFunction.smulLeftCLM (contDiff_rePow m) η +
          TestFunction.smulLeftCLM (contDiff_rePow (m + 1))
            (∂_{(1 : ℂ)} η + Complex.I • ∂_{Complex.I} η) := by
    ext z
    simp only [add_apply, smul_apply, smul_eq_mul,
      TestFunction.lineDerivOp_apply_eq_fderiv, TestFunction.smulLeftCLM_apply]
    have hpow : HasFDerivAt (fun w : ℂ ↦ w.re ^ (m + 1))
        (((m + 1 : ℕ) * z.re ^ m) • Complex.reCLM) z := by
      refine ((Complex.reCLM.hasFDerivAt (x := z)).pow (m + 1)).congr_fderiv ?_
      ext v
      simp [smul_eq_mul]
    have hsm : HasFDerivAt ((fun w : ℂ ↦ w.re ^ (m + 1)) • (η : ℂ → ℂ))
        ((z.re ^ (m + 1) : ℝ) • fderiv ℝ (η : ℂ → ℂ) z +
          (((m + 1 : ℕ) * z.re ^ m) • Complex.reCLM).smulRight (η z)) z :=
      hpow.smul (η.contDiff.differentiable (by simp) z).hasFDerivAt
    have hfun : (S_m1 : ℂ → ℂ) = (fun w : ℂ ↦ w.re ^ (m + 1)) • (η : ℂ → ℂ) :=
      funext fun w ↦ TestFunction.smulLeftCLM_apply (contDiff_rePow (m + 1)) η w
    rw [hfun, hsm.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, Complex.reCLM_apply,
      Complex.one_re, Complex.I_re, mul_zero, zero_smul, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_one, smul_eq_mul]
    ring
  have hpair := congrArg T.complexPairing hleib
  have hlhs : T.complexPairing (∂_{(1 : ℂ)} S_m1 + Complex.I • ∂_{Complex.I} S_m1) = 0 := by
    rw [map_add, map_smul, smul_eq_mul]
    have hcr := hTCR S_m1
    rw [Distribution.complexPairing_add, Distribution.complexPairing_smul,
      Distribution.complexPairing_lineDerivOp, Distribution.complexPairing_lineDerivOp] at hcr
    have hint0 : ∀ t : ℝ, S_m1 ((t : ℂ) * Complex.I) * (lewyGInt t : ℂ) = 0 := fun t ↦ by
      have hre : ((t : ℂ) * Complex.I).re = 0 := by simp
      simp [S_m1, TestFunction.smulLeftCLM_apply, hre]
    simp_rw [hint0] at hcr; rw [integral_zero, mul_zero] at hcr; linear_combination -hcr
  rw [hlhs, map_add, map_smul, smul_eq_mul] at hpair; linear_combination -hpair

/-- Main constructive theorem (`Invariant_DOP_Hn.tex`, §2): for every $n \ge 1$, there exists a
smooth compactly supported $f_0 \in C_c^\infty(\mathbb{H}_n)$ such that
`lewyFactorP n u = f₀` has no distributional solution $u \in \mathcal{D}'(U)$ on any open
neighborhood $U \ni 1$. -/
theorem exists_not_isLocallySolvableAt_lewyFactorP (n : ℕ) [NeZero n] :
    ∃ f₀ : CRHeisenberg n → ℂ, IsSmoothHn n f₀ ∧ HasCompactSupport f₀ ∧
      ∀ (U : Opens (CRHeisenberg n)), (1 : CRHeisenberg n) ∈ U →
        ∀ u : 𝓓'(toCoordOpens U, ℂ),
          distribEval (toCoordOpens U) (lewyFactorP n) u ≠ ofHnFun (toCoordOpens U) f₀ := by
  refine ⟨lewyF0 n, isSmoothHn_lewyF0 n, hasCompactSupport_lewyF0 n, fun U h1U u hu ↦ ?_⟩
  let Ω := toCoordOpens U
  let v : 𝓓'(Ω, ℂ) := -distribEval Ω (pdoX (0 : Fin n)) u
  have hv : distribEval Ω (pdoX (0 : Fin n) - Complex.I • pdoY (0 : Fin n)) v =
      ofHnFun Ω (lewyF0 n) := by
    calc distribEval Ω (pdoX (0 : Fin n) - Complex.I • pdoY (0 : Fin n)) v
        = -distribEval Ω (pdoX (0 : Fin n) - Complex.I • pdoY (0 : Fin n))
            (distribEval Ω (pdoX (0 : Fin n)) u) := map_neg _ _
      _ = distribEval Ω (-((pdoX (0 : Fin n) - Complex.I • pdoY (0 : Fin n)) *
            pdoX (0 : Fin n))) u := by rw [← distribEval_mul, distribEval_neg]
      _ = ofHnFun Ω (lewyF0 n) := by rw [← lewyFactorP_def n, hu]
  have h0_coord : (CRHeisenberg.euclidCoords n) 1 = 0 := by
    ext i
    obtain ⟨(j | j) | u, rfl⟩ := (CRHeisenberg.coordIdxEquiv n).surjective i
    · simp
    · simp
    · cases u; simp
  have h0Ω : (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) ∈ Ω := by
    rw [← h0_coord]; exact (mem_toCoordOpens_iff U 1).mpr h1U
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds h0Ω)
  let eps : ℝ := min (δ / (2 * (2 * n + 1 : ℝ))) (1 / (4 * (n + 1 : ℝ)))
  have heps_pos : 0 < eps := by positivity
  let a : ℝ := eps ^ 2
  let b : ℝ := eps
  let r : ℝ := eps
  have ⟨ha, hb, hr⟩ : 0 < a ∧ 0 < b ∧ 0 < r :=
    ⟨sq_pos_of_pos heps_pos, heps_pos, heps_pos⟩
  have har : a + (n : ℝ) * r ^ 2 ≤ 1 := by
    calc a + (n : ℝ) * r ^ 2 = ((n : ℝ) + 1) * eps ^ 2 := by dsimp [a, r]; ring
      _ ≤ ((n : ℝ) + 1) * (1 / (4 * ((n : ℝ) + 1))) ^ 2 := by gcongr; exact min_le_right _ _
      _ = 1 / (16 * ((n : ℝ) + 1)) := by field_simp; norm_num
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hKΩ : (boxCompact n a b r : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))) ⊆ Ω := fun w hw ↦ by
    rw [SetLike.mem_coe, mem_boxCompact_iff] at hw
    have hsq_abs {u : ℝ} (hu : |u| ≤ eps) : u ^ 2 ≤ eps ^ 2 := by
      rw [← sq_abs u]; exact sq_le_sq' (by linarith [abs_nonneg u, heps_pos]) hu
    have hcoord_sq : ∀ i : Fin (2 * n + 1), w i ^ 2 ≤ eps ^ 2 := fun i ↦ by
      obtain ⟨(j | j) | ⟨⟩, rfl⟩ := (CRHeisenberg.coordIdxEquiv n).surjective i
      · by_cases hj : j = 0
        · subst hj; exact (by linarith [hw.1, sq_nonneg (yCoord 0 w)] : xCoord 0 w ^ 2 ≤ a)
        · exact hsq_abs ((hw.2.2 ⟨j, hj⟩).1.trans (by linarith))
      · by_cases hj : j = 0
        · subst hj; exact (by linarith [hw.1, sq_nonneg (xCoord 0 w)] : yCoord 0 w ^ 2 ≤ a)
        · exact hsq_abs ((hw.2.2 ⟨j, hj⟩).2.trans (by linarith))
      · exact hsq_abs hw.2.1
    have hnorm_sq : ‖w‖ ^ 2 < δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin (2 * n + 1), ‖w i‖ ^ 2
          = ∑ i : Fin (2 * n + 1), w i ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ _i : Fin (2 * n + 1), eps ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord_sq i
        _ = (2 * n + 1 : ℝ) * eps ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * n + 1 : ℝ) * (δ / (2 * (2 * n + 1 : ℝ))) ^ 2 := by gcongr; exact min_le_left _ _
        _ = δ ^ 2 / (4 * (2 * n + 1 : ℝ)) := by field_simp; ring
        _ < δ ^ 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos hδ]
    exact hball (Metric.mem_ball.mpr (by rw [dist_zero_right]; nlinarith [norm_nonneg w]))
  let W : 𝓓'(rectAB a b, ℂ) := lewyW hr hKΩ v
  let DG : 𝓓'(rectAB a b, ℂ) := Distribution.ofFun (rectAB a b) lewyGExt volume ⊤
  let T : 𝓓'(rectAB a b, ℂ) := W - DG
  have hW_L : Distribution.IsVanishingOn W {z : ℂ | z ∈ rectAB a b ∧ (z.re < 0 ∨ z.im < 0)} := by
    refine eq_zero_on_L_of_cauchyRiemann ha hb W (fun η hη ↦ ?_)
      ((lewyW_vanish_re_neg hr hKΩ v).mono fun _ hz ↦ hz.2)
    rw [lewyW_cauchyRiemann ha hr har hKΩ hv η]
    have hint0 : ∀ z : ℂ, η z * (if 0 < z.re then (lewyG z.im : ℂ) else 0) = 0 := fun z ↦ by
      by_cases hz : z ∈ tsupport η
      · rcases (hη hz).2 with hre | him
        · simp [hre.not_gt]
        · simp [lewyG_eq_zero_of_nonpos him.le]
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    simp_rw [hint0]; rw [integral_zero, mul_zero]
  have hT_L : Distribution.IsVanishingOn T {z : ℂ | z ∈ rectAB a b ∧ (z.re < 0 ∨ z.im < 0)} :=
    fun φ hφ ↦ by change W φ - DG φ = 0; rw [hW_L φ hφ, lewyDG_vanish_L a b φ hφ, sub_zero]
  have hT_CR : ∀ η : 𝓓(rectAB a b, ℂ),
      (∂_{(1 : ℂ)} T + Complex.I • ∂_{Complex.I} T).complexPairing η =
        -Complex.I * (Real.pi : ℂ) * ∫ t : ℝ, η ((t : ℂ) * Complex.I) * (lewyGInt t : ℂ) := by
    intro η
    have hlin : ∂_{(1 : ℂ)} T + Complex.I • ∂_{Complex.I} T =
        (∂_{(1 : ℂ)} W + Complex.I • ∂_{Complex.I} W) -
          (∂_{(1 : ℂ)} DG + Complex.I • ∂_{Complex.I} DG) := by
      change ∂_{(1 : ℂ)} (W - DG) + Complex.I • ∂_{Complex.I} (W - DG) = _
      rw [sub_eq_add_neg, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_add,
        LineDeriv.lineDerivOp_neg, LineDeriv.lineDerivOp_neg, smul_add, smul_neg]
      abel
    rw [hlin, sub_eq_add_neg, Distribution.complexPairing_add]
    have hneg : (-(∂_{(1 : ℂ)} DG + Complex.I • ∂_{Complex.I} DG)).complexPairing η =
        -(∂_{(1 : ℂ)} DG + Complex.I • ∂_{Complex.I} DG).complexPairing η := by
      rw [← neg_one_smul ℂ, Distribution.complexPairing_smul, neg_one_mul]
    rw [hneg, lewyW_cauchyRiemann ha hr har hKΩ hv η, lewyDG_cauchyRiemann ha hb η]
    ring
  have hT_RPos : Distribution.IsVanishingOn T {z : ℂ | z ∈ rectAB a b ∧ 0 < z.re} := by
    refine eq_zero_on_RPos_of_cauchyRiemann ha hb T (fun η hη ↦ ?_) ?_
    · rw [hT_CR η]
      have hint0 : ∀ t : ℝ, η ((t : ℂ) * Complex.I) * (lewyGInt t : ℂ) = 0 := fun t ↦ by
        have hnot : (t : ℂ) * Complex.I ∉ tsupport η := fun hmem ↦ by
          have hre := (hη hmem).2; simp at hre
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
      simp_rw [hint0]; rw [integral_zero, mul_zero]
    · refine hT_L.mono ?_; intro _ hz; exact ⟨hz.1, Or.inr hz.2.2⟩
  have hT_re_ne0 : Distribution.IsVanishingOn T {z : ℂ | z ∈ rectAB a b ∧ z.re ≠ 0} := by
    let U2 : Bool → Set ℂ := fun b0 ↦
      if b0 then {z : ℂ | z ∈ rectAB a b ∧ z.re < 0} else {z : ℂ | z ∈ rectAB a b ∧ 0 < z.re}
    have hU2_open : ∀ b0 : Bool, IsOpen (U2 b0) := fun b0 ↦ by
      cases b0
      · exact (rectAB a b).isOpen.inter (isOpen_lt continuous_const Complex.continuous_re)
      · exact (rectAB a b).isOpen.inter (isOpen_lt Complex.continuous_re continuous_const)
    have hU2_van : ∀ b0 : Bool, Distribution.IsVanishingOn T (U2 b0) := fun b0 ↦ by
      cases b0
      · exact hT_RPos
      · refine hT_L.mono ?_; intro _ hz; exact ⟨hz.1, Or.inl hz.2⟩
    refine (Distribution.isVanishingOn_iUnion T hU2_open hU2_van).mono fun z hz ↦ ?_
    simp only [Set.mem_iUnion]
    rcases lt_or_gt_of_ne hz.2 with hlt | hgt <;>
      [exact ⟨true, ⟨hz.1, hlt⟩⟩; exact ⟨false, ⟨hz.1, hgt⟩⟩]
  let Krect : Compacts ℂ :=
    { carrier := Complex.equivRealProdCLM.symm ''
        (Set.Icc (-(a / 2)) (a / 2) ×ˢ Set.Icc (-(b / 2)) (b / 2))
      isCompact' :=
        (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous }
  have hKrect_sub : (Krect : Set ℂ) ⊆ (rectAB a b : Set ℂ) := by
    rintro z ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hre : (Complex.equivRealProdCLM.symm (x, y)).re = x := rfl
    have him : (Complex.equivRealProdCLM.symm (x, y)).im = y := rfl
    rw [SetLike.mem_coe, mem_rectAB_iff, hre, him]
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  obtain ⟨N, C_ord, hC_nn, hT_est⟩ := Distribution.exists_norm_complexPairing_le T hKrect_sub
  have h_top : ∀ η : 𝓓(rectAB a b, ℂ), tsupport η ⊆ Krect →
      T.complexPairing (TestFunction.smulLeftCLM (contDiff_rePow (N + 1)) η) = 0 := by
    intro η hηK
    obtain ⟨Cη, hCη_nn, hCη⟩ := rePow_cutoffEps_bound N η
    refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ' hδ' ↦ ?_) (norm_nonneg _))
    let ε : ℝ := min 1 (δ' / (C_ord * Cη + 1))
    have hε0 : 0 < ε := by positivity
    let χε : ℂ → ℝ := fun z ↦ cutoffBase (z.re / ε)
    have hχε : ContDiff ℝ (⊤ : ℕ∞) χε := contDiff_cutoffBase.comp
      ((Complex.reCLM.contDiff.of_le (by exact_mod_cast le_top)).div_const ε)
    let ηN : 𝓓(rectAB a b, ℂ) := TestFunction.smulLeftCLM (contDiff_rePow (N + 1)) η
    let φε : 𝓓(rectAB a b, ℂ) := TestFunction.smulLeftCLM hχε ηN
    let ψε : 𝓓(rectAB a b, ℂ) :=
      TestFunction.smulLeftCLM ((contDiff_const (c := (1 : ℝ))).sub hχε) ηN
    have hsum : φε + ψε = ηN := by
      ext z
      simp only [add_apply, φε, ψε, TestFunction.smulLeftCLM_apply, Complex.real_smul,
        Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hψε_0 : T.complexPairing ψε = 0 :=
      complexPairing_eq_zero_of_isVanishingOn hT_re_ne0 fun z hz ↦ ⟨ψε.tsupport_subset hz, by
        have hge := closure_minimal (support_subset_iff'.mpr fun w hw ↦ by
          change ¬ (ε / 2 ≤ |w.re|) at hw
          have h1 : |w.re / ε| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos hε0, div_le_iff₀ hε0]; linarith [not_le.mp hw]
          simp [ψε, TestFunction.smulLeftCLM_apply, χε, cutoffBase_eq_one h1])
          (isClosed_le continuous_const (continuous_abs.comp Complex.continuous_re)) hz
        intro hz0; change ε / 2 ≤ |z.re| at hge; rw [hz0, abs_zero] at hge; linarith⟩
    have hφεK : tsupport φε ⊆ Krect :=
      (TestFunction.tsupport_smulLeftCLM_subset _ _).trans (Set.inter_subset_right.trans
        ((TestFunction.tsupport_smulLeftCLM_subset _ _).trans (Set.inter_subset_right.trans hηK)))
    have hφε_est : ‖T.complexPairing φε‖ ≤ C_ord * (Cη * ε) :=
      hT_est φε hφεK (Cη * ε) (mul_nonneg hCη_nn hε0.le) fun i hi z ↦ by
        rw [show (φε : ℂ → ℂ) = fun w ↦ (cutoffBase (w.re / ε) * w.re ^ (N + 1) : ℝ) • η w from
          funext fun w ↦ by simp [φε, ηN, χε, TestFunction.smulLeftCLM_apply, mul_smul]]
        exact hCη ε hε0 (min_le_left _ _) i hi z
    rw [show T.complexPairing ηN = T.complexPairing φε by rw [← hsum, map_add, hψε_0, add_zero]]
    calc ‖T.complexPairing φε‖ ≤ (C_ord * Cη) * ε := by simpa only [mul_assoc] using hφε_est
      _ ≤ (C_ord * Cη) * (δ' / (C_ord * Cη + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hC_nn hCη_nn)
      _ ≤ (C_ord * Cη + 1) * (δ' / (C_ord * Cη + 1)) := by gcongr; linarith
      _ = 0 + δ' := by rw [mul_div_cancel₀ _ (by positivity), zero_add]
  have h_tsupp_CR : ∀ η : 𝓓(rectAB a b, ℂ),
      tsupport (∂_{(1 : ℂ)} η + Complex.I • ∂_{Complex.I} η) ⊆ tsupport η := fun η ↦
    closure_minimal (fun z hz ↦ by
      by_contra hnot
      have h1 := image_eq_zero_of_notMem_tsupport
        (fun h ↦ hnot (TestFunction.tsupport_lineDerivOp_subset η 1 h))
      have h2 := image_eq_zero_of_notMem_tsupport
        (fun h ↦ hnot (TestFunction.tsupport_lineDerivOp_subset η Complex.I h))
      apply hz; change (∂_{(1 : ℂ)} η) z + Complex.I • (∂_{Complex.I} η) z = 0
      rw [h1, h2, smul_zero, add_zero]) (isClosed_tsupport η)
  have h_down : ∀ k : ℕ, k ≤ N + 1 → ∀ η : 𝓓(rectAB a b, ℂ), tsupport η ⊆ Krect →
      T.complexPairing (TestFunction.smulLeftCLM (contDiff_rePow (N + 1 - k)) η) = 0 := fun k ↦ by
    induction k with
    | zero => exact fun _ η hηK ↦ h_top η hηK
    | succ k ih =>
      intro hk η hηK
      let m : ℕ := N + 1 - (k + 1)
      have hm1 : m + 1 = N + 1 - k := by omega
      have hstep := lewyT_rePow_step T hT_CR m η
      have hih := ih (Nat.le_of_succ_le hk) (∂_{(1 : ℂ)} η + Complex.I • ∂_{Complex.I} η)
        ((h_tsupp_CR η).trans hηK)
      rw [show TestFunction.smulLeftCLM (contDiff_rePow (m + 1))
            (∂_{(1 : ℂ)} η + Complex.I • ∂_{Complex.I} η) =
          TestFunction.smulLeftCLM (contDiff_rePow (N + 1 - k))
            (∂_{(1 : ℂ)} η + Complex.I • ∂_{Complex.I} η) from
        TestFunction.ext fun z ↦ by simp only [TestFunction.smulLeftCLM_apply, hm1],
        hih, neg_zero] at hstep
      exact (mul_eq_zero.mp hstep).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  have h_vanish_K : ∀ η : 𝓓(rectAB a b, ℂ), tsupport η ⊆ Krect → T.complexPairing η = 0 :=
    fun η hηK ↦ by
      have h0 := h_down (N + 1) le_rfl η hηK
      rwa [show TestFunction.smulLeftCLM (contDiff_rePow (N + 1 - (N + 1))) η = η from
        TestFunction.ext fun z ↦ by simp [TestFunction.smulLeftCLM_apply]] at h0
  let β₁ : ℝ → ℝ := fun s ↦ cutoffBase (s / (a / 2))
  let β₂ : ℝ → ℝ := fun t ↦ cutoffBase ((t - b / 4) / (b / 8))
  have hβ₁_sm : ContDiff ℝ (⊤ : ℕ∞) β₁ := contDiff_cutoffBase.comp (contDiff_id.div_const (a / 2))
  have hβ₂_sm : ContDiff ℝ (⊤ : ℕ∞) β₂ :=
    contDiff_cutoffBase.comp ((contDiff_id.sub contDiff_const).div_const (b / 8))
  have hβ₁_supp : ∀ s : ℝ, a / 2 ≤ |s| → β₁ s = 0 := fun s hs ↦
    cutoffBase_eq_zero (by rwa [abs_div, abs_of_pos (half_pos ha), one_le_div (half_pos ha)])
  have hβ₂_supp : ∀ t : ℝ, b / 8 ≤ |t - b / 4| → β₂ t = 0 := fun t ht ↦ cutoffBase_eq_zero
    (by rwa [abs_div, abs_of_pos (by positivity : 0 < b / 8), one_le_div (by positivity)])
  have hβ₂_out : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) b → β₂ t = 0 := fun t ht ↦ by
    simp only [Set.mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht0 | htb <;>
      [exact hβ₂_supp t (by rw [abs_of_neg (by linarith)]; linarith);
       exact hβ₂_supp t (by rw [abs_of_pos (by linarith)]; linarith)]
  have hψ₀_out : ∀ z : ℂ, z ∉ Krect → ((β₁ z.re * β₂ z.im : ℝ) : ℂ) = 0 := fun z hz ↦ by
    have hnot : ¬ (z.re ∈ Set.Icc (-(a / 2)) (a / 2) ∧ z.im ∈ Set.Icc (-(b / 2)) (b / 2)) :=
      fun hmem ↦ hz ⟨(z.re, z.im), hmem, by apply Complex.ext <;> simp⟩
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with (hre | hre) | (him | him)
    · rw [hβ₁_supp z.re (by rw [abs_of_neg (by linarith)]; linarith), zero_mul, Complex.ofReal_zero]
    · rw [hβ₁_supp z.re (by rw [abs_of_pos (by linarith)]; linarith), zero_mul, Complex.ofReal_zero]
    · rw [hβ₂_supp z.im (by rw [abs_of_neg (by linarith)]; linarith), mul_zero, Complex.ofReal_zero]
    · rw [hβ₂_supp z.im (by rw [abs_of_pos (by linarith)]; linarith), mul_zero, Complex.ofReal_zero]
  let ψ₀ : 𝓓(rectAB a b, ℂ) :=
    { toFun z := ((β₁ z.re * β₂ z.im : ℝ) : ℂ)
      contDiff' := (Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
        ((hβ₁_sm.comp (Complex.reCLM.contDiff.of_le (by exact_mod_cast le_top))).mul
          (hβ₂_sm.comp (Complex.imCLM.contDiff.of_le (by exact_mod_cast le_top))))
      hasCompactSupport' := HasCompactSupport.intro Krect.isCompact hψ₀_out
      tsupport_subset' := (closure_minimal (support_subset_iff'.mpr hψ₀_out)
        Krect.isCompact.isClosed).trans hKrect_sub }
  have hTη₀ : T.complexPairing (∂_{(1 : ℂ)} ψ₀ + Complex.I • ∂_{Complex.I} ψ₀) = 0 :=
    h_vanish_K _ ((h_tsupp_CR ψ₀).trans (closure_minimal (support_subset_iff'.mpr hψ₀_out)
      Krect.isCompact.isClosed))
  have hCR₀ := hT_CR ψ₀
  rw [Distribution.complexPairing_add, Distribution.complexPairing_smul,
    Distribution.complexPairing_lineDerivOp, Distribution.complexPairing_lineDerivOp] at hCR₀
  have hCR_lhs : -(T.complexPairing (∂_{(1 : ℂ)} ψ₀)) +
      Complex.I * -(T.complexPairing (∂_{Complex.I} ψ₀)) = 0 := by
    simp only [map_add, map_smul, smul_eq_mul] at hTη₀; linear_combination -hTη₀
  rw [hCR_lhs] at hCR₀
  have hψ₀_slice : ∀ t : ℝ, ψ₀ ((t : ℂ) * Complex.I) * (lewyGInt t : ℂ) =
      ((β₂ t * lewyGInt t : ℝ) : ℂ) := fun t ↦ by
    have hre : ((t : ℂ) * Complex.I).re = 0 := by simp
    have him : ((t : ℂ) * Complex.I).im = t := by simp
    change ((β₁ ((t : ℂ) * Complex.I).re * β₂ ((t : ℂ) * Complex.I).im : ℝ) : ℂ) *
      (lewyGInt t : ℂ) = _
    rw [hre, him, show β₁ 0 = 1 from cutoffBase_eq_one (by simp), one_mul, Complex.ofReal_mul]
  have hint_real_0 : ∫ t : ℝ, β₂ t * lewyGInt t = 0 := by
    have hint_r : Integrable (fun t : ℝ ↦ β₂ t * lewyGInt t) volume :=
      (hβ₂_sm.continuous.mul contDiff_lewyGInt.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := b)) fun t ht ↦ by
          dsimp only [Pi.mul_apply]; rw [hβ₂_out t ht, zero_mul])
    have h_int_eq : (∫ t : ℝ, ψ₀ ((t : ℂ) * Complex.I) * (lewyGInt t : ℂ)) =
        ((∫ t : ℝ, β₂ t * lewyGInt t : ℝ) : ℂ) := by
      simp_rw [hψ₀_slice, ← Complex.ofRealCLM_apply]
      exact Complex.ofRealCLM.integral_comp_comm hint_r
    rw [h_int_eq] at hCR₀
    have hpi : -Complex.I * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hCR₀.symm).resolve_left hpi)
  have hint_pos : 0 < ∫ t : ℝ, β₂ t * lewyGInt t := by
    have hcut : (∫ t : ℝ, β₂ t * lewyGInt t) = ∫ t in (0 : ℝ)..b, β₂ t * lewyGInt t := by
      rw [intervalIntegral.integral_of_le hb.le,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1; ext t
      by_cases ht : t ∈ Set.Ioc 0 b
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        rcases le_or_gt t 0 with ht0 | ht0
        · rw [lewyGInt_eq_zero_of_nonpos ht0, mul_zero]
        · rw [hβ₂_out t fun h ↦ ht ⟨ht0, h.2⟩, zero_mul]
    rw [hcut]
    refine intervalIntegral.integral_pos hb
      (hβ₂_sm.continuous.mul contDiff_lewyGInt.continuous).continuousOn
      (fun t _ ↦ mul_nonneg (cutoffBase_nonneg _) (lewyGInt_nonneg t))
      ⟨b / 4, ⟨by linarith, by linarith⟩, ?_⟩
    rw [show β₂ (b / 4) = 1 from cutoffBase_eq_one (by simp), one_mul]
    exact lewyGInt_pos (by positivity)
  linarith

theorem not_isLocallySolvableAt_lewyFactorP (n : ℕ) [NeZero n] :
    ¬ IsLocallySolvableAt (lewyFactorP n) 1 := by
  rw [isLocallySolvableAt_def]
  obtain ⟨f₀, hf₀_sm, hf₀_supp, hne⟩ := exists_not_isLocallySolvableAt_lewyFactorP n
  intro hsolv
  obtain ⟨U, u, h1U, hu⟩ := hsolv f₀ hf₀_sm hf₀_supp
  exact hne U h1U u hu

end LewyNonSolvability

end Papers.arxiv_2512_11806

end
