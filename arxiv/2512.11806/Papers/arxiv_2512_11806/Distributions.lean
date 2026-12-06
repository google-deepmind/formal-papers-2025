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

public import Papers.arxiv_2512_11806.PDOAlgebra
public import Mathlib.Analysis.Distribution.Distribution
public import TauCeti.Analysis.Distribution.ComplexPairing

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft

/-!
# Formal Transpose, Adjoint, and Distributional Local Solvability on $\mathbb{H}_n$

This module defines the test-function action of `PDOExpr n`, proves integration by parts for
`PDOExpr.transpose`, establishes `transposePDO` and `formalAdjointPDO` on `LeftInvariantPDO n`,
defines the continuous distributional action `distribEval` on `𝓓'(Ω, ℂ)` and function distributions
`ofHnFun`, and formalizes `IsLocallySolvableAt`.

## Main declarations

- `testPDOExpr`, `testPDOExpr_apply_eq_eval`, `integral_mul_eval_transpose`: continuous action on
  test functions `𝓓(Ω, ℂ)` and Euclidean integration-by-parts duality.
- `transposePDO`, `formalAdjointPDO`: `ℂ`-linear formal transpose $P^\tau$ and conjugate-linear
  formal adjoint $P^*$ on `LeftInvariantPDO n`.
- `distribEval`, `toCoordOpens`, `ofHnFun`, `complexPairing_ofHnFun`, `distribEval_ofHnFun`:
  distributional differential operators and compatibility with smooth functions.
- `IsLocallySolvableAt`: local solvability at $g_0 \in \mathbb{H}_n$ in the sense of
  distributions (`Invariant_DOP_Hn.tex` §2, L145–146).

## Source correspondence

- `Invariant_DOP_Hn.tex` §§2–3 (`arXiv:2512.11806`, L145–165, L277–278): local solvability in the
  sense of distributions and formal transpose $P^\tau$.
-/

noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped Distributions ContDiff Topology

public section

namespace Papers.arxiv_2512_11806

/-! ### Test Function Action and Integration by Parts -/

section TestAndIBP

private def twoMulY {n : ℕ} (j : Fin n) (w : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  2 * yCoord j w

private def twoMulX {n : ℕ} (j : Fin n) (w : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  2 * xCoord j w

private lemma contDiff_twoMulY {n : ℕ} (j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (twoMulY (n := n) j) :=
  (contDiff_const (c := (2 : ℝ))).mul (contDiff_yCoord j)

private lemma contDiff_twoMulX {n : ℕ} (j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (twoMulX (n := n) j) :=
  (contDiff_const (c := (2 : ℝ))).mul (contDiff_xCoord j)

private def complexMulCLM (c : ℂ) : ℂ →L[ℂ] ℂ where
  toFun z := c * z
  map_add' x y := mul_add c x y
  map_smul' a x := by
    simp only [RingHom.id_apply, smul_eq_mul]
    ring
  cont := continuous_const_mul c

private def testScaleCCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Opens E) (c : ℂ) : 𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ) :=
  TestFunction.postcompCLM (𝕜 := ℂ) (complexMulCLM c)

private lemma testScaleCCLM_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Opens E) (c : ℂ) (ψ : 𝓓(Ω, ℂ)) :
    testScaleCCLM Ω c ψ = c • ψ := by
  ext w
  simp [testScaleCCLM, complexMulCLM]

private def smulLeftCCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Opens E) {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) : 𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ) where
  toFun := TestFunction.smulLeftCLM hg
  map_add' φ ψ := (TestFunction.smulLeftCLM hg).map_add φ ψ
  map_smul' c φ := by
    ext w
    simp [TestFunction.smulLeftCLM_apply, Complex.real_smul]
    ring
  cont := (TestFunction.smulLeftCLM hg).continuous

private lemma smulLeftCCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Opens E) {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (ψ : 𝓓(Ω, ℂ)) (w : E) :
    smulLeftCCLM Ω hg ψ w = g w • ψ w :=
  TestFunction.smulLeftCLM_apply hg ψ w

/-- A Euclidean test function `ψ : 𝓓(Ω, ℂ)` pulls back to a smooth function on `CRHeisenberg n`. -/
theorem isSmoothHn_comp_euclidCoords {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))} (ψ : 𝓓(Ω, ℂ)) :
    IsSmoothHn n (fun p ↦ ψ (CRHeisenberg.euclidCoords n p)) := by
  rw [isSmoothHn_iff]
  have h : (fun p ↦ ψ (CRHeisenberg.euclidCoords n p)) ∘
      (CRHeisenberg.euclidCoords n).symm = ψ := by
    ext w
    dsimp only [Function.comp_apply]
    rw [(CRHeisenberg.euclidCoords n).apply_symm_apply w]
  rw [h]
  exact ψ.contDiff

private lemma hasCompactSupport_fderiv_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → F} (hφ : HasCompactSupport φ) (v : E) :
    HasCompactSupport (fun w ↦ fderiv ℝ φ w v) :=
  (hφ.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] F ↦ L v) rfl

/-- Continuous `ℂ`-linear action of a `PDOExpr` on complex test functions `𝓓(Ω, ℂ)`. -/
def testPDOExpr {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) :
    PDOExpr n → (𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ℂ))
  | .zero => 0
  | .const c => testScaleCCLM Ω c
  | .genX j =>
      TestFunction.lineDerivCLM ℂ (exVec j) +
        (smulLeftCCLM Ω (contDiff_twoMulY j)).comp (TestFunction.lineDerivCLM ℂ (etVec n))
  | .genY j =>
      TestFunction.lineDerivCLM ℂ (eyVec j) -
        (smulLeftCCLM Ω (contDiff_twoMulX j)).comp (TestFunction.lineDerivCLM ℂ (etVec n))
  | .genT => TestFunction.lineDerivCLM ℂ (etVec n)
  | .add a b => testPDOExpr Ω a + testPDOExpr Ω b
  | .smul c a => (testScaleCCLM Ω c).comp (testPDOExpr Ω a)
  | .mul a b => (testPDOExpr Ω a).comp (testPDOExpr Ω b)

private lemma testPDOExpr_zero_apply_aux {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) (ψ : 𝓓(Ω, ℂ)) :
    testPDOExpr Ω .zero ψ = 0 := rfl

private lemma testPDOExpr_const_apply_aux {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) (c : ℂ) (ψ : 𝓓(Ω, ℂ)) :
    testPDOExpr Ω (.const c) ψ = c • ψ :=
  testScaleCCLM_eq_smul Ω c ψ

private lemma testPDOExpr_add_apply_aux {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) (a b : PDOExpr n) (ψ : 𝓓(Ω, ℂ)) :
    testPDOExpr Ω (.add a b) ψ = testPDOExpr Ω a ψ + testPDOExpr Ω b ψ := rfl

private lemma testPDOExpr_smul_apply_aux {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) (c : ℂ) (a : PDOExpr n) (ψ : 𝓓(Ω, ℂ)) :
    testPDOExpr Ω (.smul c a) ψ = c • testPDOExpr Ω a ψ :=
  testScaleCCLM_eq_smul Ω c (testPDOExpr Ω a ψ)

private lemma testPDOExpr_mul_apply_aux {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) (a b : PDOExpr n) (ψ : 𝓓(Ω, ℂ)) :
    testPDOExpr Ω (.mul a b) ψ = testPDOExpr Ω a (testPDOExpr Ω b ψ) := rfl

@[simp] theorem testPDOExpr_zero_apply {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) (ψ : 𝓓(Ω, ℂ)) :
    testPDOExpr Ω .zero ψ = 0 :=
  testPDOExpr_zero_apply_aux Ω ψ

@[simp] theorem testPDOExpr_const_apply {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) (c : ℂ) (ψ : 𝓓(Ω, ℂ)) :
    testPDOExpr Ω (.const c) ψ = c • ψ :=
  testPDOExpr_const_apply_aux Ω c ψ

@[simp] theorem testPDOExpr_add_apply {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) (a b : PDOExpr n) (ψ : 𝓓(Ω, ℂ)) :
    testPDOExpr Ω (.add a b) ψ = testPDOExpr Ω a ψ + testPDOExpr Ω b ψ :=
  testPDOExpr_add_apply_aux Ω a b ψ

@[simp] theorem testPDOExpr_smul_apply {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) (c : ℂ) (a : PDOExpr n) (ψ : 𝓓(Ω, ℂ)) :
    testPDOExpr Ω (.smul c a) ψ = c • testPDOExpr Ω a ψ :=
  testPDOExpr_smul_apply_aux Ω c a ψ

@[simp] theorem testPDOExpr_mul_apply {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) (a b : PDOExpr n) (ψ : 𝓓(Ω, ℂ)) :
    testPDOExpr Ω (.mul a b) ψ = testPDOExpr Ω a (testPDOExpr Ω b ψ) :=
  testPDOExpr_mul_apply_aux Ω a b ψ

private lemma testPDOExpr_apply_eq_eval_aux {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) (e : PDOExpr n) (ψ : 𝓓(Ω, ℂ))
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    testPDOExpr Ω e ψ w =
      e.eval (fun p ↦ ψ (CRHeisenberg.euclidCoords n p))
        ((CRHeisenberg.euclidCoords n).symm w) := by
  induction e generalizing ψ w with
  | zero => simp
  | const c =>
    rw [testPDOExpr_const_apply, PDOExpr.eval_const, (CRHeisenberg.euclidCoords n).apply_symm_apply]
    rfl
  | genX j =>
    have hsm := isSmoothHn_comp_euclidCoords ψ
    have h1 := congrFun (coordPull_leftXC j hsm) w
    rw [coordPull_apply] at h1
    have hcoord : coordPull (fun p ↦ ψ (CRHeisenberg.euclidCoords n p)) = ψ := by
      ext u
      rw [coordPull_apply, (CRHeisenberg.euclidCoords n).apply_symm_apply u]
    change (TestFunction.lineDerivCLM ℂ (exVec j) ψ w +
        (TestFunction.smulLeftCLM (contDiff_twoMulY j)
          (TestFunction.lineDerivCLM ℂ (etVec n) ψ)) w) =
      leftXC j (fun p ↦ ψ (CRHeisenberg.euclidCoords n p))
        ((CRHeisenberg.euclidCoords n).symm w)
    rw [h1, hcoord, TestFunction.smulLeftCLM_apply,
      TestFunction.lineDerivCLM_apply_of_le (by simp),
      TestFunction.lineDerivCLM_apply_of_le (by simp),
      (ψ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv,
      (ψ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv]
    simp [twoMulY, Complex.real_smul]
  | genY j =>
    have hsm := isSmoothHn_comp_euclidCoords ψ
    have h1 := congrFun (coordPull_leftYC j hsm) w
    rw [coordPull_apply] at h1
    have hcoord : coordPull (fun p ↦ ψ (CRHeisenberg.euclidCoords n p)) = ψ := by
      ext u
      rw [coordPull_apply, (CRHeisenberg.euclidCoords n).apply_symm_apply u]
    change (TestFunction.lineDerivCLM ℂ (eyVec j) ψ w -
        (TestFunction.smulLeftCLM (contDiff_twoMulX j)
          (TestFunction.lineDerivCLM ℂ (etVec n) ψ)) w) =
      leftYC j (fun p ↦ ψ (CRHeisenberg.euclidCoords n p))
        ((CRHeisenberg.euclidCoords n).symm w)
    rw [h1, hcoord, TestFunction.smulLeftCLM_apply,
      TestFunction.lineDerivCLM_apply_of_le (by simp),
      TestFunction.lineDerivCLM_apply_of_le (by simp),
      (ψ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv,
      (ψ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv]
    simp [twoMulX, Complex.real_smul]
  | genT =>
    have hsm := isSmoothHn_comp_euclidCoords ψ
    have h1 := congrFun (coordPull_vertTC hsm) w
    rw [coordPull_apply] at h1
    have hcoord : coordPull (fun p ↦ ψ (CRHeisenberg.euclidCoords n p)) = ψ := by
      ext u
      rw [coordPull_apply, (CRHeisenberg.euclidCoords n).apply_symm_apply u]
    change TestFunction.lineDerivCLM ℂ (etVec n) ψ w =
      vertTC (fun p ↦ ψ (CRHeisenberg.euclidCoords n p))
        ((CRHeisenberg.euclidCoords n).symm w)
    rw [h1, hcoord, TestFunction.lineDerivCLM_apply_of_le (by simp),
      (ψ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv]
  | add a b iha ihb =>
    simp [iha ψ w, ihb ψ w]
  | smul c a iha =>
    simp [iha ψ w]
  | mul a b iha ihb =>
    simp only [testPDOExpr_mul_apply, PDOExpr.eval_mul]
    rw [iha (testPDOExpr Ω b ψ) w]
    have hfun : (fun p ↦ (testPDOExpr Ω b ψ) (CRHeisenberg.euclidCoords n p)) =
        PDOExpr.eval b (fun p ↦ ψ (CRHeisenberg.euclidCoords n p)) := by
      ext p
      simpa using ihb ψ (CRHeisenberg.euclidCoords n p)
    rw [hfun]

/-- Pointwise evaluation of `testPDOExpr Ω e ψ` matches `e.eval` on smooth pullbacks. -/
theorem testPDOExpr_apply_eq_eval {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (e : PDOExpr n) (ψ : 𝓓(Ω, ℂ)) (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    testPDOExpr Ω e ψ w =
      e.eval (fun p ↦ ψ (CRHeisenberg.euclidCoords n p))
        ((CRHeisenberg.euclidCoords n).symm w) :=
  testPDOExpr_apply_eq_eval_aux Ω e ψ w

/-- `testPDOExpr` respects `evalSetoid`. -/
theorem testPDOExpr_congr {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    {e₁ e₂ : PDOExpr n} (h : evalSetoid n e₁ e₂) (ψ : 𝓓(Ω, ℂ)) :
    testPDOExpr Ω e₁ ψ = testPDOExpr Ω e₂ ψ := by
  ext w
  rw [testPDOExpr_apply_eq_eval, testPDOExpr_apply_eq_eval, h _ (isSmoothHn_comp_euclidCoords ψ)]

private lemma lineDeriv_smulLeftCCLM_etVec_y {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) (j : Fin n) (ψ : 𝓓(Ω, ℂ)) :
    TestFunction.lineDerivCLM ℂ (etVec n) (smulLeftCCLM Ω (contDiff_twoMulY j) ψ) =
      smulLeftCCLM Ω (contDiff_twoMulY j) (TestFunction.lineDerivCLM ℂ (etVec n) ψ) := by
  ext w
  have hfun : ⇑(smulLeftCCLM Ω (contDiff_twoMulY j) ψ) = fun u ↦ twoMulY j u • ψ u :=
    funext fun u ↦ TestFunction.smulLeftCLM_apply (contDiff_twoMulY j) ψ u
  have hd_sm := (smulLeftCCLM Ω (contDiff_twoMulY j) ψ).contDiff.differentiable (by simp) w
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp), hd_sm.lineDeriv_eq_fderiv, hfun]
  change fderiv ℝ (fun u ↦ twoMulY j u • ψ u) w (etVec n) =
    (TestFunction.smulLeftCLM (contDiff_twoMulY j) (TestFunction.lineDerivCLM ℂ (etVec n) ψ)) w
  rw [TestFunction.smulLeftCLM_apply, TestFunction.lineDerivCLM_apply_of_le (by simp),
    (ψ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv]
  have h1 : HasFDerivAt (twoMulY (n := n) j)
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (yIdx j)) w :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (yIdx j)).hasFDerivAt).const_mul 2
  have h2 : HasFDerivAt ψ (fderiv ℝ ψ w) w :=
    (ψ.contDiff.differentiable (by simp) w).hasFDerivAt
  have hsm := h1.smul h2
  rw [show (fun u ↦ twoMulY j u • ψ u) = (twoMulY j) • (ψ : _ → ℂ) from rfl, hsm.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.proj]
  change twoMulY j w • fderiv ℝ ψ w (etVec n) + (2 * (etVec n) (yIdx j)) • ψ w =
    twoMulY j w • fderiv ℝ ψ w (etVec n)
  simp [etVec_yIdx]

private lemma lineDeriv_smulLeftCCLM_etVec_x {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) (j : Fin n) (ψ : 𝓓(Ω, ℂ)) :
    TestFunction.lineDerivCLM ℂ (etVec n) (smulLeftCCLM Ω (contDiff_twoMulX j) ψ) =
      smulLeftCCLM Ω (contDiff_twoMulX j) (TestFunction.lineDerivCLM ℂ (etVec n) ψ) := by
  ext w
  have hfun : ⇑(smulLeftCCLM Ω (contDiff_twoMulX j) ψ) = fun u ↦ twoMulX j u • ψ u :=
    funext fun u ↦ TestFunction.smulLeftCLM_apply (contDiff_twoMulX j) ψ u
  have hd_sm := (smulLeftCCLM Ω (contDiff_twoMulX j) ψ).contDiff.differentiable (by simp) w
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp), hd_sm.lineDeriv_eq_fderiv, hfun]
  change fderiv ℝ (fun u ↦ twoMulX j u • ψ u) w (etVec n) =
    (TestFunction.smulLeftCLM (contDiff_twoMulX j) (TestFunction.lineDerivCLM ℂ (etVec n) ψ)) w
  rw [TestFunction.smulLeftCLM_apply, TestFunction.lineDerivCLM_apply_of_le (by simp),
    (ψ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv]
  have h1 : HasFDerivAt (twoMulX (n := n) j)
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (xIdx j)) w :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (xIdx j)).hasFDerivAt).const_mul 2
  have h2 : HasFDerivAt ψ (fderiv ℝ ψ w) w :=
    (ψ.contDiff.differentiable (by simp) w).hasFDerivAt
  have hsm := h1.smul h2
  rw [show (fun u ↦ twoMulX j u • ψ u) = (twoMulX j) • (ψ : _ → ℂ) from rfl, hsm.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.proj]
  change twoMulX j w • fderiv ℝ ψ w (etVec n) + (2 * (etVec n) (xIdx j)) • ψ w =
    twoMulX j w • fderiv ℝ ψ w (etVec n)
  simp [etVec_xIdx]

private lemma integral_fderiv_mul_test {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))} (ψ : 𝓓(Ω, ℂ))
    {g : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    ∫ w, ψ w * fderiv ℝ g w v = -∫ w, fderiv ℝ ψ w v * g w := by
  have hg1 : Continuous (fun w ↦ fderiv ℝ g w v) :=
    (contDiff_fderiv_apply hg v).continuous
  have hψ1 : Continuous (fun w ↦ fderiv ℝ ψ w v) :=
    (contDiff_fderiv_apply ψ.contDiff v).continuous
  have hsupp1 : HasCompactSupport (fun w ↦ fderiv ℝ g w v * ψ w) :=
    ψ.hasCompactSupport.mul_left
  have hsupp2 : HasCompactSupport (fun w ↦ g w * fderiv ℝ ψ w v) :=
    (hasCompactSupport_fderiv_apply ψ.hasCompactSupport v).mul_left
  have hsupp3 : HasCompactSupport (fun w ↦ g w * ψ w) :=
    ψ.hasCompactSupport.mul_left
  have hi1 : Integrable (fun w ↦ fderiv ℝ g w v * ψ w) :=
    (hg1.mul ψ.continuous).integrable_of_hasCompactSupport hsupp1
  have hi2 : Integrable (fun w ↦ g w * fderiv ℝ ψ w v) :=
    ((ContDiff.continuous hg).mul hψ1).integrable_of_hasCompactSupport hsupp2
  have hi3 : Integrable (fun w ↦ g w * ψ w) :=
    ((ContDiff.continuous hg).mul ψ.continuous).integrable_of_hasCompactSupport hsupp3
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi1 hi2 hi3
    (fun w _ ↦ hg.differentiable (by simp) w) (fun w _ ↦ ψ.contDiff.differentiable (by simp) w)
  have hlhs : (fun w ↦ ψ w * fderiv ℝ g w v) = fun w ↦ fderiv ℝ g w v * ψ w := by
    ext w; ring
  have hrhs : (fun w ↦ fderiv ℝ ψ w v * g w) = fun w ↦ g w * fderiv ℝ ψ w v := by
    ext w; ring
  rw [hlhs, hrhs]
  calc
    ∫ w, fderiv ℝ g w v * ψ w = - -∫ w, fderiv ℝ g w v * ψ w := (neg_neg _).symm
    _ = -∫ w, g w * fderiv ℝ ψ w v := by rw [← hibp]

private lemma integral_mul_eval_transpose_aux {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))} (e : PDOExpr n) (ψ : 𝓓(Ω, ℂ))
    {g : CRHeisenberg n → ℂ} (hg : IsSmoothHn n g) :
    ∫ w, ψ w * coordPull (e.transpose.eval g) w =
      ∫ w, testPDOExpr Ω e ψ w * coordPull g w := by
  induction e generalizing ψ g with
  | zero =>
    simp [coordPull_apply]
  | const c =>
    simp only [PDOExpr.transpose_const, testPDOExpr_const_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, PDOExpr.eval_const, coordPull_apply]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    ring
  | genX j =>
    have hψ_int : Integrable (fun w ↦ ψ w * fderiv ℝ (coordPull g) w (exVec j)) :=
      (ψ.continuous.mul
        (contDiff_fderiv_apply hg (exVec j)).continuous).integrable_of_hasCompactSupport
          ψ.hasCompactSupport.mul_right
    let hψ2 : 𝓓(Ω, ℂ) := smulLeftCCLM Ω (contDiff_twoMulY j) ψ
    have hψ2_w (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
        hψ2 w = ((2 * yCoord j w : ℝ) : ℂ) * ψ w := by
      dsimp only [hψ2]
      rw [smulLeftCCLM_apply]
      simp [twoMulY, Complex.real_smul]
    have hψ2_int : Integrable (fun w ↦ hψ2 w * fderiv ℝ (coordPull g) w (etVec n)) :=
      (hψ2.continuous.mul
        (contDiff_fderiv_apply hg (etVec n)).continuous).integrable_of_hasCompactSupport
          hψ2.hasCompactSupport.mul_right
    have h1 := integral_fderiv_mul_test ψ hg (exVec j)
    have h2 := integral_fderiv_mul_test hψ2 hg (etVec n)
    have hlhs : (fun w ↦ ψ w * coordPull ((PDOExpr.genX j).transpose.eval g) w) =
        fun w ↦ -(ψ w * fderiv ℝ (coordPull g) w (exVec j) +
          hψ2 w * fderiv ℝ (coordPull g) w (etVec n)) := by
      ext w
      have hcoord := congrFun (coordPull_leftXC j hg) w
      simp only [PDOExpr.transpose_genX, PDOExpr.eval_smul, PDOExpr.eval_genX,
        coordPull_apply] at hcoord ⊢
      rw [hcoord, hψ2_w w]
      ring
    have hrhs : (fun w ↦ testPDOExpr Ω (PDOExpr.genX j) ψ w * coordPull g w) =
        fun w ↦ fderiv ℝ ψ w (exVec j) * coordPull g w +
          fderiv ℝ hψ2 w (etVec n) * coordPull g w := by
      ext w
      have hline := lineDeriv_smulLeftCCLM_etVec_y Ω j ψ
      have hlw := congrArg (fun f : 𝓓(Ω, ℂ) ↦ f w) hline
      dsimp only [testPDOExpr]
      rw [add_apply, ContinuousLinearMap.comp_apply]
      change (TestFunction.lineDerivCLM ℂ (exVec j) ψ w +
          smulLeftCCLM Ω (contDiff_twoMulY j) (TestFunction.lineDerivCLM ℂ (etVec n) ψ) w) *
        coordPull g w = _
      rw [← hlw, TestFunction.lineDerivCLM_apply_of_le (by simp),
        TestFunction.lineDerivCLM_apply_of_le (by simp),
        (ψ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv,
        (hψ2.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv, add_mul]
    have hri1 : Integrable (fun w ↦ fderiv ℝ ψ w (exVec j) * coordPull g w) :=
      ((contDiff_fderiv_apply ψ.contDiff (exVec j)).continuous.mul
        (ContDiff.continuous hg)).integrable_of_hasCompactSupport
          (hasCompactSupport_fderiv_apply ψ.hasCompactSupport (exVec j)).mul_right
    have hri2 : Integrable (fun w ↦ fderiv ℝ hψ2 w (etVec n) * coordPull g w) :=
      ((contDiff_fderiv_apply hψ2.contDiff (etVec n)).continuous.mul
        (ContDiff.continuous hg)).integrable_of_hasCompactSupport
          (hasCompactSupport_fderiv_apply hψ2.hasCompactSupport (etVec n)).mul_right
    rw [hlhs, hrhs, integral_neg, integral_add hψ_int hψ2_int, integral_add hri1 hri2, h1, h2]
    ring
  | genY j =>
    have hψ_int : Integrable (fun w ↦ ψ w * fderiv ℝ (coordPull g) w (eyVec j)) :=
      (ψ.continuous.mul
        (contDiff_fderiv_apply hg (eyVec j)).continuous).integrable_of_hasCompactSupport
          ψ.hasCompactSupport.mul_right
    let hψ2 : 𝓓(Ω, ℂ) := smulLeftCCLM Ω (contDiff_twoMulX j) ψ
    have hψ2_w (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
        hψ2 w = ((2 * xCoord j w : ℝ) : ℂ) * ψ w := by
      dsimp only [hψ2]
      rw [smulLeftCCLM_apply]
      simp [twoMulX, Complex.real_smul]
    have hψ2_int : Integrable (fun w ↦ hψ2 w * fderiv ℝ (coordPull g) w (etVec n)) :=
      (hψ2.continuous.mul
        (contDiff_fderiv_apply hg (etVec n)).continuous).integrable_of_hasCompactSupport
          hψ2.hasCompactSupport.mul_right
    have h1 := integral_fderiv_mul_test ψ hg (eyVec j)
    have h2 := integral_fderiv_mul_test hψ2 hg (etVec n)
    have hlhs : (fun w ↦ ψ w * coordPull ((PDOExpr.genY j).transpose.eval g) w) =
        fun w ↦ -(ψ w * fderiv ℝ (coordPull g) w (eyVec j) -
          hψ2 w * fderiv ℝ (coordPull g) w (etVec n)) := by
      ext w
      have hcoord := congrFun (coordPull_leftYC j hg) w
      simp only [PDOExpr.transpose_genY, PDOExpr.eval_smul, PDOExpr.eval_genY,
        coordPull_apply] at hcoord ⊢
      rw [hcoord, hψ2_w w]
      ring
    have hrhs : (fun w ↦ testPDOExpr Ω (PDOExpr.genY j) ψ w * coordPull g w) =
        fun w ↦ fderiv ℝ ψ w (eyVec j) * coordPull g w -
          fderiv ℝ hψ2 w (etVec n) * coordPull g w := by
      ext w
      have hline := lineDeriv_smulLeftCCLM_etVec_x Ω j ψ
      have hlw := congrArg (fun f : 𝓓(Ω, ℂ) ↦ f w) hline
      dsimp only [testPDOExpr]
      rw [sub_apply, ContinuousLinearMap.comp_apply]
      change (TestFunction.lineDerivCLM ℂ (eyVec j) ψ w -
          smulLeftCCLM Ω (contDiff_twoMulX j) (TestFunction.lineDerivCLM ℂ (etVec n) ψ) w) *
        coordPull g w = _
      rw [← hlw, TestFunction.lineDerivCLM_apply_of_le (by simp),
        TestFunction.lineDerivCLM_apply_of_le (by simp),
        (ψ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv,
        (hψ2.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv, sub_mul]
    have hri1 : Integrable (fun w ↦ fderiv ℝ ψ w (eyVec j) * coordPull g w) :=
      ((contDiff_fderiv_apply ψ.contDiff (eyVec j)).continuous.mul
        (ContDiff.continuous hg)).integrable_of_hasCompactSupport
          (hasCompactSupport_fderiv_apply ψ.hasCompactSupport (eyVec j)).mul_right
    have hri2 : Integrable (fun w ↦ fderiv ℝ hψ2 w (etVec n) * coordPull g w) :=
      ((contDiff_fderiv_apply hψ2.contDiff (etVec n)).continuous.mul
        (ContDiff.continuous hg)).integrable_of_hasCompactSupport
          (hasCompactSupport_fderiv_apply hψ2.hasCompactSupport (etVec n)).mul_right
    rw [hlhs, hrhs, integral_neg, integral_sub hψ_int hψ2_int, integral_sub hri1 hri2, h1, h2]
    ring
  | genT =>
    have h1 := integral_fderiv_mul_test ψ hg (etVec n)
    have hlhs : (fun w ↦ ψ w * coordPull (PDOExpr.genT.transpose.eval g) w) =
        fun w ↦ -(ψ w * fderiv ℝ (coordPull g) w (etVec n)) := by
      ext w
      have hcoord := congrFun (coordPull_vertTC hg) w
      simp only [PDOExpr.transpose_genT, PDOExpr.eval_smul, PDOExpr.eval_genT,
        coordPull_apply] at hcoord ⊢
      rw [hcoord]
      ring
    have hrhs : (fun w ↦ testPDOExpr Ω PDOExpr.genT ψ w * coordPull g w) =
        fun w ↦ fderiv ℝ ψ w (etVec n) * coordPull g w := by
      ext w
      dsimp only [testPDOExpr]
      rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
        (ψ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv]
    rw [hlhs, hrhs, integral_neg, h1]
    ring
  | add a b iha ihb =>
    have ha_int : Integrable (fun w ↦ ψ w * coordPull (a.transpose.eval g) w) :=
      (ψ.continuous.mul
        (ContDiff.continuous (a.transpose.isSmoothHn_eval hg))).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_right
    have hb_int : Integrable (fun w ↦ ψ w * coordPull (b.transpose.eval g) w) :=
      (ψ.continuous.mul
        (ContDiff.continuous (b.transpose.isSmoothHn_eval hg))).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_right
    have ha_int' : Integrable (fun w ↦ testPDOExpr Ω a ψ w * coordPull g w) :=
      ((testPDOExpr Ω a ψ).continuous.mul
        (ContDiff.continuous hg)).integrable_of_hasCompactSupport
        (testPDOExpr Ω a ψ).hasCompactSupport.mul_right
    have hb_int' : Integrable (fun w ↦ testPDOExpr Ω b ψ w * coordPull g w) :=
      ((testPDOExpr Ω b ψ).continuous.mul
        (ContDiff.continuous hg)).integrable_of_hasCompactSupport
        (testPDOExpr Ω b ψ).hasCompactSupport.mul_right
    have hlhs : (fun w ↦ ψ w * coordPull ((a.add b).transpose.eval g) w) =
        fun w ↦ ψ w * coordPull (a.transpose.eval g) w +
          ψ w * coordPull (b.transpose.eval g) w := by
      ext w; simp [PDOExpr.transpose_add, coordPull_apply, mul_add]
    have hrhs : (fun w ↦ testPDOExpr Ω (a.add b) ψ w * coordPull g w) =
        fun w ↦ testPDOExpr Ω a ψ w * coordPull g w +
          testPDOExpr Ω b ψ w * coordPull g w := by
      ext w; simp [add_mul]
    rw [hlhs, hrhs, integral_add ha_int hb_int, integral_add ha_int' hb_int', iha ψ hg, ihb ψ hg]
  | smul c a iha =>
    have hlhs : (fun w ↦ ψ w * coordPull ((PDOExpr.smul c a).transpose.eval g) w) =
        fun w ↦ c * (ψ w * coordPull (a.transpose.eval g) w) := by
      ext w; simp [PDOExpr.transpose_smul, coordPull_apply]; ring
    have hrhs : (fun w ↦ testPDOExpr Ω (PDOExpr.smul c a) ψ w * coordPull g w) =
        fun w ↦ c * (testPDOExpr Ω a ψ w * coordPull g w) := by
      ext w; simp [smul_eq_mul]; ring
    rw [hlhs, hrhs, integral_const_mul, integral_const_mul, iha ψ hg]
  | mul a b iha ihb =>
    simp only [PDOExpr.transpose_mul, PDOExpr.eval_mul, testPDOExpr_mul_apply]
    rw [ihb ψ (a.transpose.isSmoothHn_eval hg), iha (testPDOExpr Ω b ψ) hg]

/-- Integration by parts for `PDOExpr.transpose` against a complex test function `ψ : 𝓓(Ω, ℂ)`. -/
theorem integral_mul_eval_transpose {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))} (e : PDOExpr n) (ψ : 𝓓(Ω, ℂ))
    {g : CRHeisenberg n → ℂ} (hg : IsSmoothHn n g) :
    ∫ w, ψ w * coordPull (e.transpose.eval g) w =
      ∫ w, testPDOExpr Ω e ψ w * coordPull g w :=
  integral_mul_eval_transpose_aux e ψ hg

end TestAndIBP

/-! ### Formal Transpose and Formal Adjoint on `LeftInvariantPDO` -/

section FormalAdjoints

namespace PDOExpr

/-- Taking formal transpose preserves `evalSetoid`. -/
theorem transpose_congr {n : ℕ} {e₁ e₂ : PDOExpr n} (h : evalSetoid n e₁ e₂) :
    evalSetoid n e₁.transpose e₂.transpose := by
  intro g hg
  have hint : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))), ℝ),
      ∫ w, (φ w : ℝ) • coordPull (e₁.transpose.eval g) w =
        ∫ w, (φ w : ℝ) • coordPull (e₂.transpose.eval g) w := by
    intro φ
    let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))), ℂ) :=
      φ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
    have hψ_sm := isSmoothHn_comp_euclidCoords ψ
    have htest : testPDOExpr ⊤ e₁ ψ = testPDOExpr ⊤ e₂ ψ := by
      ext w
      rw [testPDOExpr_apply_eq_eval, testPDOExpr_apply_eq_eval, h _ hψ_sm]
    simpa [ψ, Complex.real_smul] using
      (integral_mul_eval_transpose e₁ ψ hg).trans
        ((congrArg (fun T ↦ ∫ w, T w * coordPull g w) htest).trans
          (integral_mul_eval_transpose e₂ ψ hg).symm)
  have hae : coordPull (e₁.transpose.eval g) =ᵐ[volume] coordPull (e₂.transpose.eval g) :=
    ae_eq_of_integral_contDiff_smul_eq
      (ContDiff.continuous (e₁.transpose.isSmoothHn_eval hg)).locallyIntegrable
      (ContDiff.continuous (e₂.transpose.isSmoothHn_eval hg)).locallyIntegrable
      fun φ hφ hc ↦ hint ⟨φ, hφ, hc, fun _ _ ↦ trivial⟩
  have heq : coordPull (e₁.transpose.eval g) = coordPull (e₂.transpose.eval g) :=
    Measure.eq_of_ae_eq hae (ContDiff.continuous (e₁.transpose.isSmoothHn_eval hg))
      (ContDiff.continuous (e₂.transpose.isSmoothHn_eval hg))
  ext p
  have hw := congrFun heq (CRHeisenberg.euclidCoords n p)
  simpa [coordPull_apply] using hw

/-- Taking coefficient complex conjugation preserves `evalSetoid`. -/
theorem conjCoeffs_congr {n : ℕ} {e₁ e₂ : PDOExpr n} (h : evalSetoid n e₁ e₂) :
    evalSetoid n e₁.conjCoeffs e₂.conjCoeffs := by
  intro f hf
  have h1 := eval_conjCoeffs_conj e₁ hf.conj
  have h2 := eval_conjCoeffs_conj e₂ hf.conj
  have hcc : (fun q ↦ starRingEnd ℂ (starRingEnd ℂ (f q))) = f := by
    ext q; simp
  rw [hcc] at h1 h2
  rw [h1, h2, h _ hf.conj]

/-- Taking formal Hilbert-space adjoint preserves `evalSetoid`. -/
theorem formalAdjoint_congr {n : ℕ} {e₁ e₂ : PDOExpr n} (h : evalSetoid n e₁ e₂) :
    evalSetoid n e₁.formalAdjoint e₂.formalAdjoint :=
  transpose_congr (conjCoeffs_congr h)

end PDOExpr

/-- `ℂ`-linear formal transpose $P^\tau$ on `LeftInvariantPDO n`. -/
def transposePDO {n : ℕ} : LeftInvariantPDO n → LeftInvariantPDO n :=
  Quotient.lift (fun e ↦ toPDO e.transpose) fun _ _ h ↦
    Quotient.sound (PDOExpr.transpose_congr h)

/-- Formal Hilbert-space adjoint $P^*$ on `LeftInvariantPDO n`. -/
def formalAdjointPDO {n : ℕ} : LeftInvariantPDO n → LeftInvariantPDO n :=
  Quotient.lift (fun e ↦ toPDO e.formalAdjoint) fun _ _ h ↦
    Quotient.sound (PDOExpr.formalAdjoint_congr h)

private lemma transposePDO_toPDO_aux {n : ℕ} (e : PDOExpr n) :
    transposePDO (toPDO e) = toPDO e.transpose := rfl

private lemma formalAdjointPDO_toPDO_aux {n : ℕ} (e : PDOExpr n) :
    formalAdjointPDO (toPDO e) = toPDO e.formalAdjoint := rfl

@[simp] theorem transposePDO_toPDO {n : ℕ} (e : PDOExpr n) :
    transposePDO (toPDO e) = toPDO e.transpose :=
  transposePDO_toPDO_aux e

@[simp] theorem formalAdjointPDO_toPDO {n : ℕ} (e : PDOExpr n) :
    formalAdjointPDO (toPDO e) = toPDO e.formalAdjoint :=
  formalAdjointPDO_toPDO_aux e

@[simp] theorem transposePDO_transposePDO {n : ℕ} (P : LeftInvariantPDO n) :
    transposePDO (transposePDO P) = P := by
  induction P using Quotient.inductionOn with
  | h e =>
    change transposePDO (transposePDO (toPDO e)) = toPDO e
    rw [transposePDO_toPDO, transposePDO_toPDO]
    exact Quotient.sound fun _ hf ↦ PDOExpr.transpose_transpose e hf

@[simp] theorem transposePDO_zero {n : ℕ} : transposePDO (0 : LeftInvariantPDO n) = 0 := by
  rw [← LeftInvariantPDO.toPDO_zero, transposePDO_toPDO]
  rfl

@[simp] theorem transposePDO_one {n : ℕ} : transposePDO (1 : LeftInvariantPDO n) = 1 := by
  rw [← LeftInvariantPDO.toPDO_const_one, transposePDO_toPDO]
  rfl

@[simp] theorem transposePDO_add {n : ℕ} (P Q : LeftInvariantPDO n) :
    transposePDO (P + Q) = transposePDO P + transposePDO Q := by
  induction P using Quotient.inductionOn with
  | h e₁ =>
    induction Q using Quotient.inductionOn with
    | h e₂ =>
      change transposePDO (toPDO e₁ + toPDO e₂) = transposePDO (toPDO e₁) + transposePDO (toPDO e₂)
      rw [← LeftInvariantPDO.toPDO_add, transposePDO_toPDO, PDOExpr.transpose_add,
        LeftInvariantPDO.toPDO_add, transposePDO_toPDO, transposePDO_toPDO]

@[simp] theorem transposePDO_smul {n : ℕ} (c : ℂ) (P : LeftInvariantPDO n) :
    transposePDO (c • P) = c • transposePDO P := by
  induction P using Quotient.inductionOn with
  | h e =>
    change transposePDO (c • toPDO e) = c • transposePDO (toPDO e)
    rw [← LeftInvariantPDO.toPDO_smul, transposePDO_toPDO, PDOExpr.transpose_smul,
      LeftInvariantPDO.toPDO_smul, transposePDO_toPDO]

@[simp] theorem transposePDO_neg {n : ℕ} (P : LeftInvariantPDO n) :
    transposePDO (-P) = -transposePDO P := by
  rw [← neg_one_smul ℂ P, transposePDO_smul, neg_one_smul]

@[simp] theorem transposePDO_sub {n : ℕ} (P Q : LeftInvariantPDO n) :
    transposePDO (P - Q) = transposePDO P - transposePDO Q := by
  rw [sub_eq_add_neg, transposePDO_add, transposePDO_neg, ← sub_eq_add_neg]

@[simp] theorem transposePDO_mul {n : ℕ} (P Q : LeftInvariantPDO n) :
    transposePDO (P * Q) = transposePDO Q * transposePDO P := by
  induction P using Quotient.inductionOn with
  | h e₁ =>
    induction Q using Quotient.inductionOn with
    | h e₂ =>
      change transposePDO (toPDO e₁ * toPDO e₂) = transposePDO (toPDO e₂) * transposePDO (toPDO e₁)
      rw [← LeftInvariantPDO.toPDO_mul, transposePDO_toPDO, PDOExpr.transpose_mul,
        LeftInvariantPDO.toPDO_mul, transposePDO_toPDO, transposePDO_toPDO]

@[simp] theorem transposePDO_pdoX {n : ℕ} (j : Fin n) :
    transposePDO (pdoX j) = -pdoX j := by
  rw [pdoX_def, transposePDO_toPDO, PDOExpr.transpose_genX, LeftInvariantPDO.toPDO_smul,
    neg_one_smul]

@[simp] theorem transposePDO_pdoY {n : ℕ} (j : Fin n) :
    transposePDO (pdoY j) = -pdoY j := by
  rw [pdoY_def, transposePDO_toPDO, PDOExpr.transpose_genY, LeftInvariantPDO.toPDO_smul,
    neg_one_smul]

@[simp] theorem transposePDO_pdoT (n : ℕ) :
    transposePDO (pdoT n) = -pdoT n := by
  rw [pdoT_def, transposePDO_toPDO, PDOExpr.transpose_genT, LeftInvariantPDO.toPDO_smul,
    neg_one_smul]

@[simp] theorem transposePDO_pdoZ {n : ℕ} (j : Fin n) :
    transposePDO (pdoZ j) = -pdoZ j := by
  simp only [pdoZ_def, transposePDO_smul, transposePDO_sub, transposePDO_pdoX, transposePDO_pdoY]
  module

@[simp] theorem transposePDO_pdoZBar {n : ℕ} (j : Fin n) :
    transposePDO (pdoZBar j) = -pdoZBar j := by
  simp only [pdoZBar_def, transposePDO_smul, transposePDO_add, transposePDO_pdoX,
    transposePDO_pdoY]
  module

@[simp] theorem formalAdjointPDO_zero {n : ℕ} :
    formalAdjointPDO (0 : LeftInvariantPDO n) = 0 := by
  rw [← LeftInvariantPDO.toPDO_zero, formalAdjointPDO_toPDO]
  rfl

@[simp] theorem formalAdjointPDO_one {n : ℕ} :
    formalAdjointPDO (1 : LeftInvariantPDO n) = 1 := by
  rw [← LeftInvariantPDO.toPDO_const_one, formalAdjointPDO_toPDO]
  simp [PDOExpr.formalAdjoint_def, LeftInvariantPDO.toPDO_const_one]

@[simp] theorem formalAdjointPDO_add {n : ℕ} (P Q : LeftInvariantPDO n) :
    formalAdjointPDO (P + Q) = formalAdjointPDO P + formalAdjointPDO Q := by
  induction P using Quotient.inductionOn with
  | h e₁ =>
    induction Q using Quotient.inductionOn with
    | h e₂ =>
      change formalAdjointPDO (toPDO e₁ + toPDO e₂) =
        formalAdjointPDO (toPDO e₁) + formalAdjointPDO (toPDO e₂)
      rw [← LeftInvariantPDO.toPDO_add, formalAdjointPDO_toPDO, PDOExpr.formalAdjoint_def,
        PDOExpr.conjCoeffs_add, PDOExpr.transpose_add, LeftInvariantPDO.toPDO_add,
        formalAdjointPDO_toPDO, formalAdjointPDO_toPDO]
      rfl

@[simp] theorem formalAdjointPDO_smul {n : ℕ} (c : ℂ) (P : LeftInvariantPDO n) :
    formalAdjointPDO (c • P) = starRingEnd ℂ c • formalAdjointPDO P := by
  induction P using Quotient.inductionOn with
  | h e =>
    change formalAdjointPDO (c • toPDO e) = starRingEnd ℂ c • formalAdjointPDO (toPDO e)
    rw [← LeftInvariantPDO.toPDO_smul, formalAdjointPDO_toPDO, PDOExpr.formalAdjoint_def,
      PDOExpr.conjCoeffs_smul, PDOExpr.transpose_smul, LeftInvariantPDO.toPDO_smul,
      formalAdjointPDO_toPDO]
    rfl

@[simp] theorem formalAdjointPDO_neg {n : ℕ} (P : LeftInvariantPDO n) :
    formalAdjointPDO (-P) = -formalAdjointPDO P := by
  rw [← neg_one_smul ℂ P, formalAdjointPDO_smul, map_neg, map_one, neg_one_smul]

@[simp] theorem formalAdjointPDO_sub {n : ℕ} (P Q : LeftInvariantPDO n) :
    formalAdjointPDO (P - Q) = formalAdjointPDO P - formalAdjointPDO Q := by
  rw [sub_eq_add_neg, formalAdjointPDO_add, formalAdjointPDO_neg, ← sub_eq_add_neg]

@[simp] theorem formalAdjointPDO_mul {n : ℕ} (P Q : LeftInvariantPDO n) :
    formalAdjointPDO (P * Q) = formalAdjointPDO Q * formalAdjointPDO P := by
  induction P using Quotient.inductionOn with
  | h e₁ =>
    induction Q using Quotient.inductionOn with
    | h e₂ =>
      change formalAdjointPDO (toPDO e₁ * toPDO e₂) =
        formalAdjointPDO (toPDO e₂) * formalAdjointPDO (toPDO e₁)
      rw [← LeftInvariantPDO.toPDO_mul, formalAdjointPDO_toPDO, PDOExpr.formalAdjoint_def,
        PDOExpr.conjCoeffs_mul, PDOExpr.transpose_mul, LeftInvariantPDO.toPDO_mul,
        formalAdjointPDO_toPDO, formalAdjointPDO_toPDO]
      rfl

@[simp] theorem formalAdjointPDO_pdoX {n : ℕ} (j : Fin n) :
    formalAdjointPDO (pdoX j) = -pdoX j := by
  rw [pdoX_def, formalAdjointPDO_toPDO, PDOExpr.formalAdjoint_def, PDOExpr.conjCoeffs_genX,
    PDOExpr.transpose_genX, LeftInvariantPDO.toPDO_smul, neg_one_smul]

@[simp] theorem formalAdjointPDO_pdoY {n : ℕ} (j : Fin n) :
    formalAdjointPDO (pdoY j) = -pdoY j := by
  rw [pdoY_def, formalAdjointPDO_toPDO, PDOExpr.formalAdjoint_def, PDOExpr.conjCoeffs_genY,
    PDOExpr.transpose_genY, LeftInvariantPDO.toPDO_smul, neg_one_smul]

@[simp] theorem formalAdjointPDO_pdoT (n : ℕ) :
    formalAdjointPDO (pdoT n) = -pdoT n := by
  rw [pdoT_def, formalAdjointPDO_toPDO, PDOExpr.formalAdjoint_def, PDOExpr.conjCoeffs_genT,
    PDOExpr.transpose_genT, LeftInvariantPDO.toPDO_smul, neg_one_smul]

@[simp] theorem formalAdjointPDO_pdoZ {n : ℕ} (j : Fin n) :
    formalAdjointPDO (pdoZ j) = -pdoZBar j := by
  simp only [pdoZ_def, pdoZBar_def, formalAdjointPDO_smul, formalAdjointPDO_sub,
    formalAdjointPDO_pdoX, formalAdjointPDO_pdoY, map_div₀, map_one, map_ofNat, Complex.conj_I]
  module

@[simp] theorem formalAdjointPDO_pdoZBar {n : ℕ} (j : Fin n) :
    formalAdjointPDO (pdoZBar j) = -pdoZ j := by
  simp only [pdoZ_def, pdoZBar_def, formalAdjointPDO_smul, formalAdjointPDO_add,
    formalAdjointPDO_pdoX, formalAdjointPDO_pdoY, map_div₀, map_one, map_ofNat, Complex.conj_I]
  module

end FormalAdjoints

/-! ### Distributional Differential Operators and Local Solvability -/

section DistributionalOperators

private def distribSmulLeftCCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Opens E) {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    𝓓'(Ω, ℂ) →L[ℂ] 𝓓'(Ω, ℂ) where
  toFun := Distribution.smulLeftCLM hg
  map_add' u v := (Distribution.smulLeftCLM hg).map_add u v
  map_smul' c u := by
    ext φ
    simp [Distribution.smulLeftCLM_apply]
  cont := (Distribution.smulLeftCLM hg).continuous

private def distribLineDerivCCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Opens E) (v : E) : 𝓓'(Ω, ℂ) →L[ℂ] 𝓓'(Ω, ℂ) where
  toFun := Distribution.lineDerivCLM v
  map_add' u w := (Distribution.lineDerivCLM v).map_add u w
  map_smul' c u := by
    ext φ
    simp [Distribution.lineDerivCLM_apply]
  cont := (Distribution.lineDerivCLM v).continuous

private def distribExpr {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) :
    PDOExpr n → (𝓓'(Ω, ℂ) →L[ℂ] 𝓓'(Ω, ℂ))
  | .zero => 0
  | .const c => c • ContinuousLinearMap.id ℂ 𝓓'(Ω, ℂ)
  | .genX j =>
      distribLineDerivCCLM Ω (exVec j) +
        (distribSmulLeftCCLM Ω (contDiff_twoMulY j)).comp (distribLineDerivCCLM Ω (etVec n))
  | .genY j =>
      distribLineDerivCCLM Ω (eyVec j) -
        (distribSmulLeftCCLM Ω (contDiff_twoMulX j)).comp (distribLineDerivCCLM Ω (etVec n))
  | .genT => distribLineDerivCCLM Ω (etVec n)
  | .add a b => distribExpr Ω a + distribExpr Ω b
  | .smul c a => c • distribExpr Ω a
  | .mul a b => (distribExpr Ω a).comp (distribExpr Ω b)

private lemma complexPairing_distribExpr {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) (e : PDOExpr n) (u : 𝓓'(Ω, ℂ))
    (ψ : 𝓓(Ω, ℂ)) :
    (distribExpr Ω e u).complexPairing ψ = u.complexPairing (testPDOExpr Ω e.transpose ψ) := by
  induction e generalizing u ψ with
  | zero => simp [distribExpr, PDOExpr.transpose_zero, Distribution.complexPairing_apply]
  | const c => simp [distribExpr, PDOExpr.transpose_const, Distribution.complexPairing_smul]
  | genX j =>
    have h1 : (distribLineDerivCCLM Ω (exVec j) u).complexPairing ψ =
        -u.complexPairing (TestFunction.lineDerivCLM ℂ (exVec j) ψ) := by
      have hld := Distribution.complexPairing_lineDerivOp u (exVec j) ψ
      rw [Distribution.lineDerivOp_eq_lineDerivCLM,
        TestFunction.lineDerivOp_eq_lineDerivCLM ℂ] at hld
      exact hld
    have h2 : ((distribSmulLeftCCLM Ω (contDiff_twoMulY j))
          (distribLineDerivCCLM Ω (etVec n) u)).complexPairing ψ =
        -u.complexPairing (smulLeftCCLM Ω (contDiff_twoMulY j)
          (TestFunction.lineDerivCLM ℂ (etVec n) ψ)) := by
      change (Distribution.smulLeftCLM (contDiff_twoMulY j)
          (distribLineDerivCCLM Ω (etVec n) u)).complexPairing ψ = _
      rw [Distribution.complexPairing_smulLeftCLM]
      change (distribLineDerivCCLM Ω (etVec n) u).complexPairing
          (smulLeftCCLM Ω (contDiff_twoMulY j) ψ) = _
      have hld := Distribution.complexPairing_lineDerivOp u (etVec n)
        (smulLeftCCLM Ω (contDiff_twoMulY j) ψ)
      rw [Distribution.lineDerivOp_eq_lineDerivCLM,
        TestFunction.lineDerivOp_eq_lineDerivCLM ℂ] at hld
      change (distribLineDerivCCLM Ω (etVec n) u).complexPairing
          (smulLeftCCLM Ω (contDiff_twoMulY j) ψ) =
        -u.complexPairing (TestFunction.lineDerivCLM ℂ (etVec n)
          (smulLeftCCLM Ω (contDiff_twoMulY j) ψ)) at hld
      rw [hld, lineDeriv_smulLeftCCLM_etVec_y Ω j ψ]
    have ht : testPDOExpr Ω (PDOExpr.genX j).transpose ψ =
        -(TestFunction.lineDerivCLM ℂ (exVec j) ψ +
          smulLeftCCLM Ω (contDiff_twoMulY j) (TestFunction.lineDerivCLM ℂ (etVec n) ψ)) := by
      simp only [PDOExpr.transpose_genX, testPDOExpr_smul_apply, neg_one_smul]
      rfl
    simp only [distribExpr, add_apply, ContinuousLinearMap.comp_apply,
      Distribution.complexPairing_add, h1, h2, ht, map_neg, map_add]
    ring
  | genY j =>
    have h1 : (distribLineDerivCCLM Ω (eyVec j) u).complexPairing ψ =
        -u.complexPairing (TestFunction.lineDerivCLM ℂ (eyVec j) ψ) := by
      have hld := Distribution.complexPairing_lineDerivOp u (eyVec j) ψ
      rw [Distribution.lineDerivOp_eq_lineDerivCLM,
        TestFunction.lineDerivOp_eq_lineDerivCLM ℂ] at hld
      exact hld
    have h2 : ((distribSmulLeftCCLM Ω (contDiff_twoMulX j))
          (distribLineDerivCCLM Ω (etVec n) u)).complexPairing ψ =
        -u.complexPairing (smulLeftCCLM Ω (contDiff_twoMulX j)
          (TestFunction.lineDerivCLM ℂ (etVec n) ψ)) := by
      change (Distribution.smulLeftCLM (contDiff_twoMulX j)
          (distribLineDerivCCLM Ω (etVec n) u)).complexPairing ψ = _
      rw [Distribution.complexPairing_smulLeftCLM]
      change (distribLineDerivCCLM Ω (etVec n) u).complexPairing
          (smulLeftCCLM Ω (contDiff_twoMulX j) ψ) = _
      have hld := Distribution.complexPairing_lineDerivOp u (etVec n)
        (smulLeftCCLM Ω (contDiff_twoMulX j) ψ)
      rw [Distribution.lineDerivOp_eq_lineDerivCLM,
        TestFunction.lineDerivOp_eq_lineDerivCLM ℂ] at hld
      change (distribLineDerivCCLM Ω (etVec n) u).complexPairing
          (smulLeftCCLM Ω (contDiff_twoMulX j) ψ) =
        -u.complexPairing (TestFunction.lineDerivCLM ℂ (etVec n)
          (smulLeftCCLM Ω (contDiff_twoMulX j) ψ)) at hld
      rw [hld, lineDeriv_smulLeftCCLM_etVec_x Ω j ψ]
    have ht : testPDOExpr Ω (PDOExpr.genY j).transpose ψ =
        -(TestFunction.lineDerivCLM ℂ (eyVec j) ψ -
          smulLeftCCLM Ω (contDiff_twoMulX j) (TestFunction.lineDerivCLM ℂ (etVec n) ψ)) := by
      simp only [PDOExpr.transpose_genY, testPDOExpr_smul_apply, neg_one_smul]
      rfl
    have hsub : (distribExpr Ω (PDOExpr.genY j) u).complexPairing ψ =
        (distribLineDerivCCLM Ω (eyVec j) u).complexPairing ψ -
          ((distribSmulLeftCCLM Ω (contDiff_twoMulX j))
            (distribLineDerivCCLM Ω (etVec n) u)).complexPairing ψ := by
      simp only [distribExpr, Distribution.complexPairing_apply, sub_apply,
        ContinuousLinearMap.comp_apply]
      ring
    rw [hsub, h1, h2, ht, map_neg, map_sub]
    ring
  | genT =>
    have h1 : (distribLineDerivCCLM Ω (etVec n) u).complexPairing ψ =
        -u.complexPairing (TestFunction.lineDerivCLM ℂ (etVec n) ψ) := by
      have hld := Distribution.complexPairing_lineDerivOp u (etVec n) ψ
      rw [Distribution.lineDerivOp_eq_lineDerivCLM,
        TestFunction.lineDerivOp_eq_lineDerivCLM ℂ] at hld
      exact hld
    have ht : testPDOExpr Ω PDOExpr.genT.transpose ψ =
        -TestFunction.lineDerivCLM ℂ (etVec n) ψ := by
      simp only [PDOExpr.transpose_genT, testPDOExpr_smul_apply, neg_one_smul]
      rfl
    simp only [distribExpr, h1, ht, map_neg]
  | add a b iha ihb =>
    simp only [distribExpr, add_apply, Distribution.complexPairing_add,
      PDOExpr.transpose_add, testPDOExpr_add_apply, map_add, iha u ψ, ihb u ψ]
  | smul c a iha =>
    simp only [distribExpr, smul_apply, Distribution.complexPairing_smul,
      PDOExpr.transpose_smul, testPDOExpr_smul_apply, map_smul, smul_eq_mul, iha u ψ]
  | mul a b iha ihb =>
    simp only [distribExpr, ContinuousLinearMap.comp_apply, PDOExpr.transpose_mul,
      testPDOExpr_mul_apply]
    rw [iha (distribExpr Ω b u) ψ, ihb u (testPDOExpr Ω a.transpose ψ)]

/-- Distributional action of `LeftInvariantPDO n` on `𝓓'(Ω, ℂ)` for open
`Ω ⊆ EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
def distribEval {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) :
    LeftInvariantPDO n → (𝓓'(Ω, ℂ) →L[ℂ] 𝓓'(Ω, ℂ)) :=
  Quotient.lift (distribExpr Ω) fun e₁ e₂ h ↦ by
    ext1 u
    ext φ
    let ψ : 𝓓(Ω, ℂ) := φ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
    have hψ := isSmoothHn_comp_euclidCoords ψ
    have ht : testPDOExpr Ω e₁.transpose ψ = testPDOExpr Ω e₂.transpose ψ :=
      testPDOExpr_congr Ω (PDOExpr.transpose_congr h) ψ
    rw [← Distribution.complexPairing_postcompCLM_ofRealCLM (distribExpr Ω e₁ u) φ,
      ← Distribution.complexPairing_postcompCLM_ofRealCLM (distribExpr Ω e₂ u) φ]
    change (distribExpr Ω e₁ u).complexPairing ψ = (distribExpr Ω e₂ u).complexPairing ψ
    rw [complexPairing_distribExpr, complexPairing_distribExpr, ht]

private lemma distribEval_toPDO_aux {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (e : PDOExpr n) : distribEval Ω (toPDO e) = distribExpr Ω e := rfl

private lemma complexPairing_distribEval_toPDO_aux {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) (e : PDOExpr n) (u : 𝓓'(Ω, ℂ))
    (ψ : 𝓓(Ω, ℂ)) :
    (distribEval Ω (toPDO e) u).complexPairing ψ =
      u.complexPairing (testPDOExpr Ω e.transpose ψ) := by
  rw [distribEval_toPDO_aux, complexPairing_distribExpr]

/-- Pairing `(distribEval Ω (toPDO e) u).complexPairing ψ` via `testPDOExpr Ω e.transpose ψ`. -/
theorem complexPairing_distribEval_toPDO {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) (e : PDOExpr n) (u : 𝓓'(Ω, ℂ))
    (ψ : 𝓓(Ω, ℂ)) :
    (distribEval Ω (toPDO e) u).complexPairing ψ =
      u.complexPairing (testPDOExpr Ω e.transpose ψ) :=
  complexPairing_distribEval_toPDO_aux Ω e u ψ

/-- Distributional duality `(P u)(ψ) = u(P^\tau ψ)` against any symbolic representative `e` of
`transposePDO P`. -/
theorem complexPairing_distribEval_eq {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    {P : LeftInvariantPDO n} {e : PDOExpr n} (he : transposePDO P = toPDO e)
    (u : 𝓓'(Ω, ℂ)) (ψ : 𝓓(Ω, ℂ)) :
    (distribEval Ω P u).complexPairing ψ = u.complexPairing (testPDOExpr Ω e ψ) := by
  induction P using Quotient.inductionOn with
  | h e₀ =>
    change (distribEval Ω (toPDO e₀) u).complexPairing ψ = u.complexPairing (testPDOExpr Ω e ψ)
    change transposePDO (toPDO e₀) = toPDO e at he
    rw [transposePDO_toPDO] at he
    rw [complexPairing_distribEval_toPDO, testPDOExpr_congr Ω (Quotient.exact he) ψ]

/-- Distributional duality `(P u)(ψ) = u((transposePDO P) ψ)`. -/
theorem complexPairing_distribEval {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (P : LeftInvariantPDO n) (u : 𝓓'(Ω, ℂ)) (ψ : 𝓓(Ω, ℂ)) :
    (distribEval Ω P u).complexPairing ψ =
      u.complexPairing (testPDOExpr Ω (Quotient.out (transposePDO P)) ψ) :=
  complexPairing_distribEval_eq Ω (Quotient.out_eq (transposePDO P)).symm u ψ

private lemma distribEval_zero_aux {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (u : 𝓓'(Ω, ℂ)) : distribEval Ω 0 u = 0 := by
  rw [← LeftInvariantPDO.toPDO_zero, distribEval_toPDO_aux]
  rfl

private lemma distribEval_one_aux {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (u : 𝓓'(Ω, ℂ)) : distribEval Ω 1 u = u := by
  rw [← LeftInvariantPDO.toPDO_const_one, distribEval_toPDO_aux]
  simp [distribExpr]

private lemma distribEval_add_aux {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (P Q : LeftInvariantPDO n) (u : 𝓓'(Ω, ℂ)) :
    distribEval Ω (P + Q) u = distribEval Ω P u + distribEval Ω Q u := by
  induction P using Quotient.inductionOn with
  | h e₁ =>
    induction Q using Quotient.inductionOn with
    | h e₂ =>
      change distribEval Ω (toPDO e₁ + toPDO e₂) u =
        distribEval Ω (toPDO e₁) u + distribEval Ω (toPDO e₂) u
      rw [← LeftInvariantPDO.toPDO_add, distribEval_toPDO_aux, distribEval_toPDO_aux,
        distribEval_toPDO_aux]
      rfl

private lemma distribEval_smul_aux {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (c : ℂ) (P : LeftInvariantPDO n) (u : 𝓓'(Ω, ℂ)) :
    distribEval Ω (c • P) u = c • distribEval Ω P u := by
  induction P using Quotient.inductionOn with
  | h e =>
    change distribEval Ω (c • toPDO e) u = c • distribEval Ω (toPDO e) u
    rw [← LeftInvariantPDO.toPDO_smul, distribEval_toPDO_aux, distribEval_toPDO_aux]
    rfl

private lemma distribEval_mul_aux {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (P Q : LeftInvariantPDO n) (u : 𝓓'(Ω, ℂ)) :
    distribEval Ω (P * Q) u = distribEval Ω P (distribEval Ω Q u) := by
  induction P using Quotient.inductionOn with
  | h e₁ =>
    induction Q using Quotient.inductionOn with
    | h e₂ =>
      change distribEval Ω (toPDO e₁ * toPDO e₂) u =
        distribEval Ω (toPDO e₁) (distribEval Ω (toPDO e₂) u)
      rw [← LeftInvariantPDO.toPDO_mul, distribEval_toPDO_aux, distribEval_toPDO_aux,
        distribEval_toPDO_aux]
      rfl

@[simp] theorem distribEval_zero {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (u : 𝓓'(Ω, ℂ)) : distribEval Ω 0 u = 0 :=
  distribEval_zero_aux Ω u

@[simp] theorem distribEval_one {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (u : 𝓓'(Ω, ℂ)) : distribEval Ω 1 u = u :=
  distribEval_one_aux Ω u

@[simp] theorem distribEval_add {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (P Q : LeftInvariantPDO n) (u : 𝓓'(Ω, ℂ)) :
    distribEval Ω (P + Q) u = distribEval Ω P u + distribEval Ω Q u :=
  distribEval_add_aux Ω P Q u

@[simp] theorem distribEval_smul {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (c : ℂ) (P : LeftInvariantPDO n) (u : 𝓓'(Ω, ℂ)) :
    distribEval Ω (c • P) u = c • distribEval Ω P u :=
  distribEval_smul_aux Ω c P u

@[simp] theorem distribEval_neg {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (P : LeftInvariantPDO n) (u : 𝓓'(Ω, ℂ)) :
    distribEval Ω (-P) u = -distribEval Ω P u := by
  rw [← neg_one_smul ℂ P, distribEval_smul, neg_one_smul]

@[simp] theorem distribEval_sub {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (P Q : LeftInvariantPDO n) (u : 𝓓'(Ω, ℂ)) :
    distribEval Ω (P - Q) u = distribEval Ω P u - distribEval Ω Q u := by
  rw [sub_eq_add_neg, distribEval_add, distribEval_neg, ← sub_eq_add_neg]

@[simp] theorem distribEval_mul {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (P Q : LeftInvariantPDO n) (u : 𝓓'(Ω, ℂ)) :
    distribEval Ω (P * Q) u = distribEval Ω P (distribEval Ω Q u) :=
  distribEval_mul_aux Ω P Q u

/-- Transport an open set `U ⊆ CRHeisenberg n` to `EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
def toCoordOpens {n : ℕ} (U : Opens (CRHeisenberg n)) :
    Opens (EuclideanSpace ℝ (Fin (2 * n + 1))) :=
  ⟨(CRHeisenberg.euclidCoords n).symm ⁻¹' (U : Set (CRHeisenberg n)),
    U.isOpen.preimage (CRHeisenberg.euclidCoords n).symm.continuous⟩

private lemma mem_toCoordOpens_iff_aux {n : ℕ} (U : Opens (CRHeisenberg n))
    (p : CRHeisenberg n) :
    CRHeisenberg.euclidCoords n p ∈ toCoordOpens U ↔ p ∈ U := by
  simp [toCoordOpens]

private lemma mem_toCoordOpens_iff_symm_aux {n : ℕ} (U : Opens (CRHeisenberg n))
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    w ∈ toCoordOpens U ↔ (CRHeisenberg.euclidCoords n).symm w ∈ U :=
  Iff.rfl

theorem mem_toCoordOpens_iff {n : ℕ} (U : Opens (CRHeisenberg n)) (p : CRHeisenberg n) :
    CRHeisenberg.euclidCoords n p ∈ toCoordOpens U ↔ p ∈ U :=
  mem_toCoordOpens_iff_aux U p

@[simp] theorem mem_toCoordOpens_iff_symm {n : ℕ} (U : Opens (CRHeisenberg n))
    (w : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    w ∈ toCoordOpens U ↔ (CRHeisenberg.euclidCoords n).symm w ∈ U :=
  mem_toCoordOpens_iff_symm_aux U w

/-- Distribution on `Ω` induced by a locally integrable function `f : CRHeisenberg n → ℂ`. -/
def ofHnFun {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (f : CRHeisenberg n → ℂ) : 𝓓'(Ω, ℂ) :=
  Distribution.ofFun Ω (coordPull f) volume ⊤

private lemma complexPairing_ofHnFun_aux {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1)))) {f : CRHeisenberg n → ℂ}
    (hf : LocallyIntegrableOn (coordPull f) Ω volume) (ψ : 𝓓(Ω, ℂ)) :
    (ofHnFun Ω f).complexPairing ψ = ∫ w, ψ w * coordPull f w :=
  Distribution.complexPairing_ofFun hf ψ

/-- Complex pairing of `ofHnFun Ω f` against `ψ : 𝓓(Ω, ℂ)`. -/
theorem complexPairing_ofHnFun {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    {f : CRHeisenberg n → ℂ} (hf : LocallyIntegrableOn (coordPull f) Ω volume) (ψ : 𝓓(Ω, ℂ)) :
    (ofHnFun Ω f).complexPairing ψ = ∫ w, ψ w * coordPull f w :=
  complexPairing_ofHnFun_aux Ω hf ψ

/-- Distributional action of `P` on a smooth function coincides with `ofHnFun Ω (P.apply f)`. -/
theorem distribEval_ofHnFun {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin (2 * n + 1))))
    (P : LeftInvariantPDO n) {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    distribEval Ω P (ofHnFun Ω f) = ofHnFun Ω (P.apply f) := by
  induction P using Quotient.inductionOn with
  | h e =>
    ext φ
    let ψ : 𝓓(Ω, ℂ) := φ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
    have heval_sm : IsSmoothHn n (e.eval f) := e.isSmoothHn_eval hf
    change (distribEval Ω (toPDO e) (ofHnFun Ω f)) φ = ofHnFun Ω ((toPDO e).apply f) φ
    rw [← Distribution.complexPairing_postcompCLM_ofRealCLM
        (distribEval Ω (toPDO e) (ofHnFun Ω f)) φ,
      ← Distribution.complexPairing_postcompCLM_ofRealCLM (ofHnFun Ω ((toPDO e).apply f)) φ,
      complexPairing_distribEval_toPDO,
      complexPairing_ofHnFun Ω
        ((ContDiff.continuous hf).locallyIntegrable.locallyIntegrableOn (Ω : Set _)),
      LeftInvariantPDO.apply_toPDO e hf,
      complexPairing_ofHnFun Ω
        ((ContDiff.continuous heval_sm).locallyIntegrable.locallyIntegrableOn (Ω : Set _))]
    change ∫ w, testPDOExpr Ω e.transpose ψ w * coordPull f w =
      ∫ w, ψ w * coordPull (e.eval f) w
    rw [← integral_mul_eval_transpose e.transpose ψ hf]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    have htt := congrFun (PDOExpr.transpose_transpose e hf)
      ((CRHeisenberg.euclidCoords n).symm w)
    dsimp only
    rw [coordPull_apply, coordPull_apply, htt]

/-- Local solvability of `P : LeftInvariantPDO n` at `g₀ : CRHeisenberg n`:
for every $f \in C_c^\infty(\mathbb{H}_n)$, there exist an open neighborhood $U \ni g_0$
and a distribution $u \in \mathcal{D}'(U)$ satisfying $Pu = f$ on $U$. -/
def IsLocallySolvableAt {n : ℕ} (P : LeftInvariantPDO n) (g₀ : CRHeisenberg n) : Prop :=
  ∀ f : CRHeisenberg n → ℂ, IsSmoothHn n f → HasCompactSupport f →
    ∃ (U : Opens (CRHeisenberg n)) (u : 𝓓'(toCoordOpens U, ℂ)),
      g₀ ∈ U ∧ distribEval (toCoordOpens U) P u = ofHnFun (toCoordOpens U) f

private lemma isLocallySolvableAt_def_aux {n : ℕ} (P : LeftInvariantPDO n) (g₀ : CRHeisenberg n) :
    IsLocallySolvableAt P g₀ ↔
      ∀ f : CRHeisenberg n → ℂ, IsSmoothHn n f → HasCompactSupport f →
        ∃ (U : Opens (CRHeisenberg n)) (u : 𝓓'(toCoordOpens U, ℂ)),
          g₀ ∈ U ∧ distribEval (toCoordOpens U) P u = ofHnFun (toCoordOpens U) f := Iff.rfl

theorem isLocallySolvableAt_def {n : ℕ} (P : LeftInvariantPDO n) (g₀ : CRHeisenberg n) :
    IsLocallySolvableAt P g₀ ↔
      ∀ f : CRHeisenberg n → ℂ, IsSmoothHn n f → HasCompactSupport f →
        ∃ (U : Opens (CRHeisenberg n)) (u : 𝓓'(toCoordOpens U, ℂ)),
          g₀ ∈ U ∧ distribEval (toCoordOpens U) P u = ofHnFun (toCoordOpens U) f :=
  isLocallySolvableAt_def_aux P g₀

end DistributionalOperators

end Papers.arxiv_2512_11806

end
