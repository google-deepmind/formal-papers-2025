module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Convergence rates for an inexact linearized ADMM for nonsmooth nonconvex optimization with
   nonlinear equality constraints", arXiv:2503.01060v1, https://arxiv.org/abs/2503.01060v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Papers.arxiv_2503_01060.AsymptoticConvergence
public import Papers.arxiv_2503_01060.Defs
public import Papers.arxiv_2503_01060.LipschitzNormalCones

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Source Discrepancy Counterexample: Eq. (36) `llambda` (`arXiv:2503.01060v1`)

Compiling counterexample for the omitted `κ` normal-cone Lipschitz constant in eq. (36)
(`llambda`, `revision1.tex:958–961`) in Section 4.3 of `arXiv:2503.01060v1`
(`revision1.tex`):

- **`ceLProblem` (Erratum 4a — eq. (36) `llambda`, `revision1.tex:958–961`)**:
  Unit-circle constraint `Y = S¹ ⊆ ℝ²` (`κ = 40 > L_h = 1`) with `f = 0`, `g = 0`,
  `h(y) = -24 y₁`, `F = 0`, `G = [1, 0]`, `σ = 1/2`, `β = θ = 1`, `ρ = 250000 ≥ rhoThreshold`,
  bounded iterates `(x_k, y_k, λ_k)`, and Remark 2 (`θ ≤ 2 L_h`) satisfied, yet at `k = 1`,
  `‖Δλ₂‖² ≥ 81` strictly exceeds both eq. (36) bounds (`8 ‖Δy₂‖² + 18 ‖Δy₁‖² < 2` and
  `32 (‖Δy₂‖² + ‖Δy₁‖²) < 8`).

## Main declarations

- `ceLProblem`, `ceLSy`, `ceLState`, `ceLX`, `ceLY`, `ceLLam`,
  `ceLProblem_isILADMMSeq`, `ceLProblem_satisfiesSmoothAssump`,
  `ceLProblem_hasLipschitzNormalCone`, `ceLProblem_hasUniformTransversality`,
  `ceL_rhoThreshold_le`, `ceL_mem_compact`, `ceL_lam_bounded`, `ceL_hNBar_mem`,
  `counterexample_eq25_llambda`.

## Source correspondence

Corresponds to equation (36) (`llambda`, `revision1.tex:958–961`) of `arXiv:2503.01060v1`
(`revision1.tex`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_01060

open Filter Set
open scoped RealInnerProductSpace Topology

public section

/-! ### Private Linear-Algebra, Coordinate, and Calculus Helpers -/

private lemma eucl1_ext_sc {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i; fin_cases i; exact h

private lemma eucl1_norm_sc (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private lemma eucl1_norm_sq_sc (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [eucl1_norm_sc, sq_abs]

private lemma eucl2_norm_sq_sc (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma eucl2_inner_sc (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma gradient_const_zero_sc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    gradient (fun _ : E ↦ (0 : ℝ)) x = 0 :=
  ((hasGradientAt_iff_hasFDerivAt.2 (by simpa using hasFDerivAt_const (0 : ℝ) x)) :
    HasGradientAt (fun _ : E ↦ (0 : ℝ)) (0 : E) x).gradient

private lemma fderiv_const_zero_sc {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) :
    fderiv ℝ (fun _ : E ↦ (0 : F)) x = 0 :=
  (hasFDerivAt_const (0 : F) x).fderiv

private lemma zero_mem_innerLimitingSubdiff_of_isLocalMin_sc {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {x : H}
    (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤) (hmin : IsLocalMin φ x) :
    (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff φ x := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
  exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin hbot htop hmin

private lemma minSingularValue_row_e0_sc {p : ℕ} (G : Matrix (Fin 1) (Fin p) ℝ)
    (h1 : ‖matrixCLM G.transpose (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1) :
    G.transpose.minSingularValue = 1 := by
  rw [Matrix.minSingularValue_def, Fintype.card_fin]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp [finrank_euclideanSpace]
  have hunit : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hsing := G.transpose.toEuclideanLin.singularValues_eq_single_of_finrank_eq_one hfin hunit
  have h0 : G.transpose.toEuclideanLin.singularValues 0 =
      ‖G.transpose.toEuclideanLin (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ := by
    rw [hsing, Finsupp.single_eq_same]
  rw [h0]; simpa [matrixCLM_apply] using h1

/-! ### Erratum 4a: Counterexample to Eq. (36) `llambda` (`revision1.tex:958–961`) -/

section CounterexampleEq25

/-- Constrained problem on `ℝ¹ × ℝ²` with `f = 0`, `g = 0`, `h(y) = -24 y₁`, `F = 0`,
`G = [1, 0]`, and curved unit-circle constraint set `Y = {y ∈ ℝ² | ‖y‖² - 1 = 0}`. -/
noncomputable def ceLProblem : ConstrainedOptProblem 1 2 1 where
  f := fun _ ↦ 0
  g := fun _ ↦ (0 : EReal)
  h := fun y ↦ -24 * y 1
  F := fun _ ↦ 0
  G := !![(1 : ℝ), 0]
  Y := {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ^ 2 - 1 = 0}

/-- Compact upper-arc subset `Sy = {y ∈ Y | 12/13 ≤ y₁}` on which uniform normal-cone
transversality holds with `σ = 1/2`. -/
def ceLSy : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y ∈ ceLProblem.Y | (12 / 13 : ℝ) ≤ y 1}

private lemma ceL_G_apply (y : EuclideanSpace ℝ (Fin 2)) :
    matrixCLM ceLProblem.G y = (y 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i; fin_cases i
  simp [matrixCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
    Fin.sum_univ_two, ceLProblem]

private lemma ceL_Gt_apply (lam : EuclideanSpace ℝ (Fin 1)) :
    matrixCLM ceLProblem.G.transpose lam = WithLp.toLp 2 ![lam 0, (0 : ℝ)] := by
  ext i; fin_cases i <;>
    simp [matrixCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      ceLProblem]

private lemma ceLProblem_hasGradientAt_h (y : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ceLProblem.h (WithLp.toLp 2 ![(0 : ℝ), -24]) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  dsimp only [ceLProblem]
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1) y :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  convert hproj.const_mul (-24 : ℝ) using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, eucl2_inner_sc, smul_apply, PiLp.proj_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma ceLProblem_grad_h (y : EuclideanSpace ℝ (Fin 2)) :
    gradient ceLProblem.h y = WithLp.toLp 2 ![(0 : ℝ), -24] :=
  (ceLProblem_hasGradientAt_h y).gradient

private noncomputable def ceLSphereMap (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(‖y‖ ^ 2 - 1) / 2]

private noncomputable def ceLSphereCLM (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (innerSL ℝ y) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma hasFDerivAt_ceLSphereMap (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ceLSphereMap (ceLSphereCLM y) y := by
  have hscal : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ ^ 2 - 1) / 2)
      (innerSL ℝ y) y := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ ^ 2 - 1) / 2) =
        fun z ↦ (1 / 2 : ℝ) * (‖z‖ ^ 2 - 1) := by ext z; ring
    rw [hfun]
    refine (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const 1).const_mul
      (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp [smul_apply, nsmul_eq_mul]
  have heq : ceLSphereMap =
      fun z ↦ ((‖z‖ ^ 2 - 1) / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext z i; fin_cases i; simp [ceLSphereMap]
  rw [heq]; exact hscal.smul_const _

private lemma contDiff_ceLSphereMap : ContDiff ℝ 1 ceLSphereMap := by
  have heq : ceLSphereMap =
      fun z ↦ ((1 / 2 : ℝ) * (⟪z, z⟫ - 1)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext z i; fin_cases i; simp [ceLSphereMap]; ring
  rw [heq]
  exact (contDiff_const.mul ((contDiff_id.inner ℝ contDiff_id).sub contDiff_const)).smul
    contDiff_const

private lemma ceL_Y_normalCone {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ ceLProblem.Y) :
    VariationalAnalysis.innerLimitingNormalCone ceLProblem.Y y =
      Set.range (fun s : ℝ ↦ s • y) := by
  have hset : ceLProblem.Y = {z | ceLSphereMap z = 0} := by
    ext z; constructor
    · intro hz; ext i; fin_cases i
      have hz' : ‖z‖ ^ 2 - 1 = 0 := hz
      simp [ceLSphereMap, hz']
    · intro hz
      have h0 : ceLSphereMap z 0 = 0 := by rw [hz]; rfl
      simp only [ceLSphereMap, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
      change ‖z‖ ^ 2 - 1 = 0; linarith
  have hnorm : ‖y‖ ^ 2 = 1 := sub_eq_zero.1 hy
  have hsurj : Function.Surjective (fderiv ℝ ceLSphereMap y) := fun z ↦ by
    refine ⟨(z 0) • y, ?_⟩
    rw [(hasFDerivAt_ceLSphereMap y).fderiv]
    ext i; fin_cases i
    change (⟪y, (z 0) • y⟫ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = z 0
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hnorm, mul_one]; simp
  have hy0 : ceLSphereMap y = 0 := by have : y ∈ {z | ceLSphereMap z = 0} := hset ▸ hy; exact this
  rw [hset, innerLimitingNormalCone_zeroSet_eq_range_adjoint
    contDiff_ceLSphereMap.contDiffAt hy0 hsurj]
  ext w; constructor
  · rintro ⟨lam, rfl⟩; refine ⟨lam 0, ?_⟩
    apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left, (hasFDerivAt_ceLSphereMap y).fderiv,
      ceLSphereCLM, ContinuousLinearMap.smulRight_apply, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_right]
    simp [mul_comm]
  · rintro ⟨s, rfl⟩; refine ⟨s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), ?_⟩
    apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left, (hasFDerivAt_ceLSphereMap y).fderiv,
      ceLSphereCLM, ContinuousLinearMap.smulRight_apply, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_right]
    simp [inner_smul_left, mul_comm]

private lemma ceL_Y_compact : IsCompact ceLProblem.Y := by
  have hclosed : IsClosed ceLProblem.Y :=
    isClosed_eq ((continuous_norm.pow 2).sub continuous_const) continuous_const
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset hclosed ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖y‖ ^ 2 = 1 := sub_eq_zero.1 hy
  nlinarith [norm_nonneg y]

private noncomputable def ceLStep5Obj (yBar : EuclideanSpace ℝ (Fin 2))
    (lam : EuclideanSpace ℝ (Fin 1)) (y' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -24 * y' 1 + lam 0 * y' 0 + 125000 * (y' 0) ^ 2 + 1 / 2 * ‖y' - yBar‖ ^ 2

private lemma continuous_ceLStep5Obj (yBar : EuclideanSpace ℝ (Fin 2))
    (lam : EuclideanSpace ℝ (Fin 1)) : Continuous (ceLStep5Obj yBar lam) := by
  have hc0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (((continuous_const.mul hc1).add (continuous_const.mul hc0)).add
    (continuous_const.mul (hc0.pow 2))).add
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))

private lemma ceL_linAugLag_eq (x : EuclideanSpace ℝ (Fin 1))
    (y' yBar : EuclideanSpace ℝ (Fin 2)) (lam : EuclideanSpace ℝ (Fin 1))
    (xBar : EuclideanSpace ℝ (Fin 1)) :
    ceLProblem.linAugLag 250000 x y' lam xBar yBar +
        ((1 / 2 * ‖y' - yBar‖ ^ 2 : ℝ) : EReal) =
      ((ceLStep5Obj yBar lam y' : ℝ) : EReal) := by
  rw [ConstrainedOptProblem.linAugLag_def]
  have hgf : gradient ceLProblem.f xBar = 0 := by
    dsimp only [ceLProblem]; exact gradient_const_zero_sc xBar
  have hdF : fderiv ℝ ceLProblem.F xBar = 0 := by
    dsimp only [ceLProblem]; exact fderiv_const_zero_sc xBar
  have hlinf : linearizeScalar ceLProblem.f x xBar = 0 := by
    rw [linearizeScalar_def, hgf]; simp [ceLProblem]
  have hlinh : linearizeScalar ceLProblem.h y' yBar = -24 * y' 1 := by
    rw [linearizeScalar_def, ceLProblem_grad_h, eucl2_inner_sc]
    simp only [ceLProblem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.sub_apply]
    ring
  have hlinF : linearizeMap ceLProblem.F x xBar = 0 := by
    rw [linearizeMap_def, hdF]; simp [ceLProblem]
  have hG : ‖matrixCLM ceLProblem.G y'‖ ^ 2 = (y' 0) ^ 2 := by
    rw [ceL_G_apply, norm_smul, Real.norm_eq_abs, PiLp.norm_single,
      Real.norm_of_nonneg zero_le_one, mul_one, sq_abs]
  have hin : ⟪lam, matrixCLM ceLProblem.G y'⟫ = lam 0 * y' 0 := by
    rw [ceL_G_apply, inner_smul_right, EuclideanSpace.inner_single_right]; simp [mul_comm]
  rw [hlinf, hlinh, hlinF, zero_add, zero_add]
  rw [hG, hin]
  simp only [ceLProblem, zero_add, ceLStep5Obj, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  ring

private noncomputable def ceLY0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(5 / 13 : ℝ), 12 / 13]

private lemma ceLY0_mem_Y : ceLY0 ∈ ceLProblem.Y := by
  change ‖ceLY0‖ ^ 2 - 1 = 0
  rw [eucl2_norm_sq_sc]; simp [ceLY0]; norm_num

private lemma ceLY0_mem_Sy : ceLY0 ∈ ceLSy :=
  ⟨ceLY0_mem_Y, by simp [ceLY0]⟩

private noncomputable def ceLNextState
    (st : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
  let yNext := Classical.choose
    (ceL_Y_compact.exists_isMinOn ⟨ceLY0, ceLY0_mem_Y⟩
      (continuous_ceLStep5Obj st.1 st.2).continuousOn)
  (yNext, st.2 + (250000 : ℝ) • ceLProblem.residual 0 yNext)

/-- Primal-dual trajectory state `(y_k, λ_k)` for `ceLProblem`:
`y₀ = y₁ = (5/13, 12/13)`, `λ₁ = -10 e₀`, and Step 5/6 updates for `k ≥ 1`. -/
noncomputable def ceLState : ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)
  | 0 => (ceLY0, (-10 - 250000 * (5 / 13 : ℝ)) • EuclideanSpace.single 0 1)
  | 1 => (ceLY0, (-10 : ℝ) • EuclideanSpace.single 0 1)
  | k + 2 => ceLNextState (ceLState (k + 1))

/-- First primal sequence `x_k ≡ 0` for `ceLProblem`. -/
def ceLX (_k : ℕ) : EuclideanSpace ℝ (Fin 1) := 0

/-- Second primal sequence `y_k = (ceLState k).1` for `ceLProblem`. -/
noncomputable def ceLY (k : ℕ) : EuclideanSpace ℝ (Fin 2) := (ceLState k).1

/-- Dual multiplier sequence `λ_k = (ceLState k).2` for `ceLProblem`. -/
noncomputable def ceLLam (k : ℕ) : EuclideanSpace ℝ (Fin 1) := (ceLState k).2

private lemma ceLState_mem_Y (k : ℕ) : ceLY k ∈ ceLProblem.Y := by
  cases k with
  | zero => exact ceLY0_mem_Y
  | succ k => cases k with
    | zero => exact ceLY0_mem_Y
    | succ k =>
      exact (Classical.choose_spec
        (ceL_Y_compact.exists_isMinOn ⟨ceLY0, ceLY0_mem_Y⟩
          (continuous_ceLStep5Obj (ceLState (k + 1)).1 (ceLState (k + 1)).2).continuousOn)).1

private lemma ceL_step5_min (k : ℕ) :
    IsMinOn (ceLStep5Obj (ceLY k) (ceLLam k)) ceLProblem.Y (ceLY (k + 1)) := by
  cases k with
  | zero =>
    intro y' hy'
    change ceLStep5Obj (ceLY 0) (ceLLam 0) (ceLY 1) ≤ ceLStep5Obj (ceLY 0) (ceLLam 0) y'
    have hnorm : (y' 0) ^ 2 + (y' 1) ^ 2 = 1 := by
      have h0 : ‖y'‖ ^ 2 - 1 = 0 := hy'
      rw [← eucl2_norm_sq_sc]; linarith
    have hdiff : ceLStep5Obj (ceLY 0) (ceLLam 0) y' -
        ceLStep5Obj (ceLY 0) (ceLLam 0) (ceLY 1) =
        13.5 * ((y' 0 - 5 / 13) ^ 2 + (y' 1 - 12 / 13) ^ 2) +
          125000 * (y' 0 - 5 / 13) ^ 2 := by
      simp only [ceLStep5Obj, ceLY, ceLLam, ceLState, ceLY0, sub_self, norm_zero,
        zero_pow two_ne_zero, eucl2_norm_sq_sc, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.single_apply, ite_true, mul_one, smul_eq_mul, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination -13 * hnorm
    have hnn : 0 ≤ 13.5 * ((y' 0 - 5 / 13) ^ 2 + (y' 1 - 12 / 13) ^ 2) +
        125000 * (y' 0 - 5 / 13) ^ 2 := by positivity
    linarith
  | succ k =>
    exact (Classical.choose_spec
      (ceL_Y_compact.exists_isMinOn ⟨ceLY0, ceLY0_mem_Y⟩
        (continuous_ceLStep5Obj (ceLState (k + 1)).1 (ceLState (k + 1)).2).continuousOn)).2

private lemma ceL_step6_dual (k : ℕ) :
    ceLLam (k + 1) =
      ceLLam k + (250000 : ℝ) • ceLProblem.residual (ceLX (k + 1)) (ceLY (k + 1)) := by
  cases k with
  | zero =>
    apply eucl1_ext_sc
    have hres : ceLProblem.residual 0 ceLY0 =
        (5 / 13 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      rw [ConstrainedOptProblem.residual_def, ceL_G_apply]
      dsimp only [ceLProblem]
      simp [ceLY0]
    change ceLLam 1 0 = ceLLam 0 0 + 250000 * (ceLProblem.residual 0 ceLY0) 0
    rw [hres]
    simp [ceLLam, ceLState]
  | succ k => rfl

/-- The sequence `(ceLX, ceLY, ceLLam)` satisfies all fields of `IsILADMMSeq` for `ceLProblem`
with `ρ = 250000`, `β₀ = βMax = 1`, `θ₀ = θMax = 1`, `α = 1`. -/
theorem ceLProblem_isILADMMSeq :
    ceLProblem.IsILADMMSeq 250000 1 1 1 1 1 ceLX ceLY ceLLam (fun _ ↦ 1) (fun _ ↦ 1) where
  rho_pos := by norm_num
  beta0_pos := one_pos
  theta0_pos := one_pos
  alpha_pos := one_pos
  mem_dom := fun _ ↦ by simp [Convex.mem_effectiveDomain_iff, ceLProblem]
  mem_Y := ceLState_mem_Y
  beta_bounds := fun _ ↦ ⟨le_rfl, le_rfl⟩
  theta_bounds := fun _ ↦ ⟨le_rfl, le_rfl⟩
  step4_inexact := fun k ↦ by
    refine ⟨0, ?_, by simp⟩
    have hmin : ∀ x' : EuclideanSpace ℝ (Fin 1),
        ceLProblem.linAugLag 250000 (ceLX (k + 1)) (ceLY k) (ceLLam k) (ceLX k) (ceLY k) +
          (((1 : ℝ) / 2 * ‖ceLX (k + 1) - ceLX k‖ ^ 2 : ℝ) : EReal) ≤
        ceLProblem.linAugLag 250000 x' (ceLY k) (ceLLam k) (ceLX k) (ceLY k) +
          (((1 : ℝ) / 2 * ‖x' - ceLX k‖ ^ 2 : ℝ) : EReal) := fun x' ↦ by
      rw [ConstrainedOptProblem.linAugLag_def, ConstrainedOptProblem.linAugLag_def]
      simp only [ceLProblem, ceLX, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
        zero_add, add_zero, fderiv_const_zero_sc, gradient_const_zero_sc, linearizeScalar_def,
        linearizeMap_def, zero_apply, inner_zero_left, inner_zero_right,
        map_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg ‖x'‖]
    exact zero_mem_innerLimitingSubdiff_of_isLocalMin_sc
      (by
        rw [ConstrainedOptProblem.linAugLag_def]
        dsimp only [ceLProblem]
        rw [zero_add, ← EReal.coe_add]
        exact EReal.coe_ne_bot _)
      (by
        rw [ConstrainedOptProblem.linAugLag_def]
        dsimp only [ceLProblem]
        rw [zero_add, ← EReal.coe_add]
        exact EReal.coe_ne_top _)
      (Eventually.of_forall hmin)
  step4_curv := fun k ↦ by
    rw [ConstrainedOptProblem.linearizePsi_def, ConstrainedOptProblem.psiRho_def,
      ConstrainedOptProblem.psiRho_def, ConstrainedOptProblem.gradXPsiRho_def]
    dsimp only [ceLProblem]
    rw [gradient_const_zero_sc, fderiv_const_zero_sc]
    simp [ceLX]
  step4_descent := fun k ↦ by
    simp [ceLX]
  step5_min := fun k y' hy' ↦ by
    change ceLProblem.linAugLag 250000 (ceLX (k + 1)) (ceLY (k + 1)) (ceLLam k)
        (ceLX (k + 1)) (ceLY k) + ((1 / 2 * ‖ceLY (k + 1) - ceLY k‖ ^ 2 : ℝ) : EReal) ≤
      ceLProblem.linAugLag 250000 (ceLX (k + 1)) y' (ceLLam k) (ceLX (k + 1)) (ceLY k) +
        ((1 / 2 * ‖y' - ceLY k‖ ^ 2 : ℝ) : EReal)
    rw [ceL_linAugLag_eq, ceL_linAugLag_eq, EReal.coe_le_coe_iff]
    exact ceL_step5_min k hy'
  step5_curv := fun k ↦ by
    rw [linearizeScalar_def, ceLProblem_grad_h, eucl2_inner_sc]
    dsimp only [ceLProblem]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.sub_apply]
    have hnn : 0 ≤ (1 : ℝ) / 4 * ‖ceLY (k + 1) - ceLY k‖ ^ 2 := by positivity
    linarith
  step6_dual := ceL_step6_dual

/-- `ceLProblem` satisfies `SatisfiesSmoothAssump` on `{0} × ceLSy` with
`σ = 1/2` and `Lf = Lh = LF = 1`. -/
theorem ceLProblem_satisfiesSmoothAssump :
    ceLProblem.SatisfiesSmoothAssump {0} ceLSy (1 / 2) 1 1 1 where
  compact_Sx := isCompact_singleton
  Sx_sub_dom := fun _ _ ↦ by simp [Convex.mem_effectiveDomain_iff, ceLProblem]
  compact_Sy := by
    have hc : IsClosed {y : EuclideanSpace ℝ (Fin 2) | (12 / 13 : ℝ) ≤ y 1} :=
      isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
    exact ceL_Y_compact.inter_right hc
  Sy_sub_Y := fun _ hy ↦ hy.1
  sigma_pos := by norm_num
  Lf_pos := one_pos
  Lh_pos := one_pos
  LF_pos := one_pos
  diff_f := fun _ _ ↦ differentiableAt_const _
  diff_h := fun y _ ↦ (ceLProblem_hasGradientAt_h y).differentiableAt
  diff_F := fun _ _ ↦ differentiableAt_const _
  lip_grad_f := fun x _ x' _ ↦ by
    dsimp only [ceLProblem]
    rw [gradient_const_zero_sc x, gradient_const_zero_sc x', sub_self, norm_zero]; positivity
  lip_grad_h := fun y _ y' _ ↦ by
    rw [ceLProblem_grad_h y, ceLProblem_grad_h y', sub_self, norm_zero]; positivity
  lip_fderiv_F := fun x _ x' _ ↦ by
    dsimp only [ceLProblem]
    rw [fderiv_const_zero_sc x, fderiv_const_zero_sc x', sub_self, norm_zero]; positivity
  sigma_le := by
    have h1 : ‖matrixCLM ceLProblem.G.transpose (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ =
        1 := by
      rw [ceL_Gt_apply]
      have hsq : ‖WithLp.toLp 2 ![((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0), (0 : ℝ)]‖ ^ 2 =
          1 := by rw [eucl2_norm_sq_sc]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2
        ![((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0), (0 : ℝ)])]
    rw [minSingularValue_row_e0_sc ceLProblem.G h1]
    norm_num

/-- `ceLProblem.Y = S¹` satisfies `HasLipschitzNormalCone` for `boundedNormalConeBall` with
radius and Lipschitz constant `r = κ = 40`. -/
theorem ceLProblem_hasLipschitzNormalCone :
    HasLipschitzNormalCone ceLProblem.Y (boundedNormalConeBall ceLProblem.Y 40) 40 :=
  hasLipschitzNormalCone_sphere_ball (p := 2) (by norm_num)

/-- `ceLProblem` satisfies uniform normal-cone transversality on `ceLSy` with `σ = 1/2`. -/
theorem ceLProblem_hasUniformTransversality :
    ceLProblem.HasUniformTransversality ceLSy (1 / 2) := by
  rw [ConstrainedOptProblem.hasUniformTransversality_iff]
  refine ⟨by norm_num, fun y hy lam v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  rw [ceL_Y_normalCone hy.1] at hv₁ hv₂
  rcases hv₁ with ⟨s₁, rfl⟩
  rcases hv₂ with ⟨s₂, rfl⟩
  set s : ℝ := s₁ - s₂
  have hdiff : s₁ • y - s₂ • y = s • y := (sub_smul s₁ s₂ y).symm
  rw [hdiff]
  have hy_sq : (y 0) ^ 2 + (y 1) ^ 2 = 1 := by
    have h0 : ‖y‖ ^ 2 - 1 = 0 := hy.1
    rw [← eucl2_norm_sq_sc]; linarith
  have hnorm_sq : ‖matrixCLM ceLProblem.G.transpose lam + s • y‖ ^ 2 =
      (s + lam 0 * y 0) ^ 2 + (lam 0) ^ 2 * (y 1) ^ 2 := by
    rw [ceL_Gt_apply, eucl2_norm_sq_sc]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination s ^ 2 * hy_sq - (lam 0) ^ 2 * hy_sq
  have hy1_sq : (1 / 4 : ℝ) ≤ (y 1) ^ 2 := by
    have h12 : (12 / 13 : ℝ) ≤ y 1 := hy.2
    nlinarith
  have hlam_sq : ((1 / 2 : ℝ) * ‖lam‖) ^ 2 ≤
      ‖matrixCLM ceLProblem.G.transpose lam + s • y‖ ^ 2 := by
    rw [hnorm_sq, mul_pow, eucl1_norm_sq_sc]
    nlinarith [sq_nonneg (s + lam 0 * y 0), sq_nonneg (lam 0)]
  nlinarith [norm_nonneg lam, norm_nonneg (matrixCLM ceLProblem.G.transpose lam + s • y)]

/-- Penalty-threshold satisfaction `rhoThreshold 1 1 40 1 (1 / 2) = 215168 ≤ 250000`. -/
theorem ceL_rhoThreshold_le : rhoThreshold 1 1 40 1 (1 / 2) ≤ 250000 := by
  rw [rhoThreshold_def]; norm_num

private lemma ceL_step_inv (m : ℕ) (hm : 1 ≤ m) :
    ceLY m ∈ ceLSy ∧ |ceLLam m 0| ≤ 10 ∧
      (m = 1 ∨ (|ceLY m 0| ≤ 1 / 100 ∧ (119 / 120 : ℝ) ≤ ceLY m 1)) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨ceLY0_mem_Sy, ?_, Or.inl rfl⟩
      simp [ceLLam, ceLState]
    | succ k =>
      obtain ⟨hyk_Sy, hlk, hk_alt⟩ := ih (by omega)
      have hy01_mem : WithLp.toLp 2 ![(0 : ℝ), 1] ∈ ceLProblem.Y := by
        change ‖WithLp.toLp 2 ![(0 : ℝ), 1]‖ ^ 2 - 1 = 0
        rw [eucl2_norm_sq_sc]; simp
      have hmin : ceLStep5Obj (ceLY (k + 1)) (ceLLam (k + 1)) (ceLY (k + 2)) ≤
          ceLStep5Obj (ceLY (k + 1)) (ceLLam (k + 1)) (WithLp.toLp 2 ![(0 : ℝ), 1]) :=
        ceL_step5_min (k + 1) hy01_mem
      have hval01 : ceLStep5Obj (ceLY (k + 1)) (ceLLam (k + 1)) (WithLp.toLp 2 ![(0 : ℝ), 1]) ≤
          -24 + 1 / 13 := by
        have hyk_sq : (ceLY (k + 1) 0) ^ 2 + (ceLY (k + 1) 1) ^ 2 = 1 := by
          have h0 : ‖ceLY (k + 1)‖ ^ 2 - 1 = 0 := hyk_Sy.1
          rw [← eucl2_norm_sq_sc]; linarith
        have hyk1 : (12 / 13 : ℝ) ≤ ceLY (k + 1) 1 := hyk_Sy.2
        rw [ceLStep5Obj, eucl2_norm_sq_sc]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        linarith
      set a := ceLY (k + 2) 0
      set b := ceLY (k + 2) 1
      have hy_mem := ceLState_mem_Y (k + 2)
      have hab_sq : a ^ 2 + b ^ 2 = 1 := by
        have h0 : ‖ceLY (k + 2)‖ ^ 2 - 1 = 0 := hy_mem
        rw [← eucl2_norm_sq_sc]; linarith
      have hb_abs : |b| ≤ 1 :=
        abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg a]) zero_le_one)
      have hlam_mul : -10 * |a| ≤ ceLLam (k + 1) 0 * a := by
        have h1 := neg_abs_le (ceLLam (k + 1) 0 * a)
        rw [abs_mul] at h1
        nlinarith [abs_nonneg a]
      have hobj_lb : -24 - 10 * |a| + 125000 * a ^ 2 ≤
          ceLStep5Obj (ceLY (k + 1)) (ceLLam (k + 1)) (ceLY (k + 2)) := by
        rw [ceLStep5Obj]
        change -24 - 10 * |a| + 125000 * a ^ 2 ≤
          -24 * b + ceLLam (k + 1) 0 * a + 125000 * a ^ 2 +
            1 / 2 * ‖ceLY (k + 2) - ceLY (k + 1)‖ ^ 2
        have hb_le : b ≤ 1 := (abs_le.1 hb_abs).2
        have hprox : 0 ≤ 1 / 2 * ‖ceLY (k + 2) - ceLY (k + 1)‖ ^ 2 := by positivity
        linarith
      have ha_le : |a| ≤ 1 / 100 := by
        by_contra hgt
        push Not at hgt
        have hquad : 12 ≤ 125000 * |a| ^ 2 - 10 * |a| := by nlinarith
        rw [sq_abs] at hquad
        linarith
      have hb_ge : (119 / 120 : ℝ) ≤ b := by
        have hobj_lb2 : -24 * b - 10 * |a| ≤
            ceLStep5Obj (ceLY (k + 1)) (ceLLam (k + 1)) (ceLY (k + 2)) := by
          rw [ceLStep5Obj]
          change -24 * b - 10 * |a| ≤
            -24 * b + ceLLam (k + 1) 0 * a + 125000 * a ^ 2 +
              1 / 2 * ‖ceLY (k + 2) - ceLY (k + 1)‖ ^ 2
          have h1 : 0 ≤ 125000 * a ^ 2 := by positivity
          have h2 : 0 ≤ 1 / 2 * ‖ceLY (k + 2) - ceLY (k + 1)‖ ^ 2 := by positivity
          linarith
        linarith
      have hy_Sy : ceLY (k + 2) ∈ ceLSy := ⟨hy_mem, by change (12 / 13 : ℝ) ≤ b; linarith⟩
      have hopt := ceLProblem.step5_firstOrder_opt ceLProblem_isILADMMSeq (k + 1)
      rw [ceL_Y_normalCone hy_mem] at hopt
      obtain ⟨s, hs⟩ := hopt
      rw [show k + 1 + 1 = k + 2 from rfl] at hs
      have hs0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hs
      have hs1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hs
      rw [ceLProblem_grad_h, ceL_Gt_apply] at hs0 hs1
      simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
        neg_zero, zero_sub] at hs0 hs1
      have hlam_eq : ceLLam (k + 2) 0 = -(a - ceLY (k + 1) 0) - s * a := by
        dsimp only [a]; linarith [hs0]
      have hs_eq : s * b = 24 - (b - ceLY (k + 1) 1) := by
        dsimp only [b]; linarith [hs1]
      have hyk_b_le : ceLY (k + 1) 1 ≤ 1 := by
        have h0 : ‖ceLY (k + 1)‖ ^ 2 - 1 = 0 := hyk_Sy.1
        rw [eucl2_norm_sq_sc] at h0
        nlinarith [sq_nonneg (ceLY (k + 1) 0)]
      have hs_bounds : 0 ≤ s ∧ s ≤ 26 := by
        have hsb_lo : 23 ≤ s * b := by linarith [hyk_Sy.2, (abs_le.1 hb_abs).2]
        have hsb_hi : s * b ≤ 25 := by linarith
        have hb_pos : 0 < b := by linarith
        refine ⟨?_, ?_⟩
        · by_contra hneg; push Not at hneg
          have : s * b < 0 := mul_neg_of_neg_of_pos hneg hb_pos
          linarith
        · nlinarith
      have hyk_a_abs : |ceLY (k + 1) 0| ≤ 5 / 13 := by
        rcases hk_alt with hk1 | ⟨ha1, _⟩
        · rw [hk1]; simp [ceLY, ceLState, ceLY0]; norm_num
        · linarith
      have hlam_abs : |ceLLam (k + 2) 0| ≤ 1 := by
        rw [hlam_eq]
        have ha_bds := abs_le.1 ha_le
        have hyka_bds := abs_le.1 hyk_a_abs
        have hsa_le : |s * a| ≤ 26 / 100 := by
          rw [abs_mul, abs_of_nonneg hs_bounds.1]; nlinarith
        have h1 := abs_sub_le (ceLY (k + 1) 0 - a) 0 (s * a)
        have h2 := abs_sub (ceLY (k + 1) 0) a
        rw [sub_zero, zero_sub, abs_neg] at h1
        have htri : |-(a - ceLY (k + 1) 0) - s * a| ≤ |ceLY (k + 1) 0| + |a| + |s * a| := by
          have : -(a - ceLY (k + 1) 0) - s * a = (ceLY (k + 1) 0 - a) - s * a := by ring
          rw [this]; linarith
        linarith
      exact ⟨hy_Sy, by linarith, Or.inr ⟨ha_le, hb_ge⟩⟩

/-- Every iterate `(ceLX k, ceLY k)` lies in `{0} × ceLSy`. -/
theorem ceL_mem_compact (k : ℕ) : ceLX k ∈ ({0} : Set _) ∧ ceLY k ∈ ceLSy := by
  refine ⟨rfl, ?_⟩
  cases k with
  | zero => exact ceLY0_mem_Sy
  | succ k => exact (ceL_step_inv (k + 1) (by omega)).1

/-- Uniform dual bound `‖ceLLam k‖ ≤ 10 + 250000 * (5 / 13)` across all `k`. -/
theorem ceL_lam_bounded (k : ℕ) : ‖ceLLam k‖ ≤ 10 + 250000 * (5 / 13 : ℝ) := by
  rw [eucl1_norm_sc]
  cases k with
  | zero =>
    simp only [ceLLam, ceLState, PiLp.smul_apply, PiLp.single_apply, ite_true, mul_one, smul_eq_mul]
    rw [abs_of_neg (by norm_num)]; norm_num
  | succ k => linarith [(ceL_step_inv (k + 1) (by omega)).2.1]

/-- Normal-cone boundedness `hNBar_mem` with radius `r = 40` at every iteration `k`. -/
theorem ceL_hNBar_mem (k : ℕ) :
    -gradient ceLProblem.h (ceLY k) - matrixCLM ceLProblem.G.transpose (ceLLam (k + 1)) -
        (1 : ℝ) • (ceLY (k + 1) - ceLY k) ∈
      boundedNormalConeBall ceLProblem.Y 40 (ceLY (k + 1)) := by
  have hopt := ceLProblem.step5_firstOrder_opt ceLProblem_isILADMMSeq k
  rw [mem_boundedNormalConeBall_iff]
  refine ⟨hopt, ?_⟩
  have hN := hopt
  rw [ceL_Y_normalCone (ceLState_mem_Y (k + 1))] at hN
  obtain ⟨s, hs⟩ := hN
  have hs1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hs
  rw [ceLProblem_grad_h, ceL_Gt_apply] at hs1
  simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hs1
  have hy_norm : ‖ceLY (k + 1)‖ = 1 := by
    have h0 : ‖ceLY (k + 1)‖ ^ 2 - 1 = 0 := ceLState_mem_Y (k + 1)
    nlinarith [norm_nonneg (ceLY (k + 1))]
  have h1_lo : (12 / 13 : ℝ) ≤ ceLY (k + 1) 1 := (ceL_mem_compact (k + 1)).2.2
  have h0_lo : (12 / 13 : ℝ) ≤ ceLY k 1 := (ceL_mem_compact k).2.2
  have h1_le : ceLY (k + 1) 1 ≤ 1 := by
    have h0 : ‖ceLY (k + 1)‖ ^ 2 - 1 = 0 := ceLState_mem_Y (k + 1)
    rw [eucl2_norm_sq_sc] at h0; nlinarith [sq_nonneg (ceLY (k + 1) 0)]
  have h0_le : ceLY k 1 ≤ 1 := by
    have h0 : ‖ceLY k‖ ^ 2 - 1 = 0 := ceLState_mem_Y k
    rw [eucl2_norm_sq_sc] at h0; nlinarith [sq_nonneg (ceLY k 0)]
  have hs_eq : s * ceLY (k + 1) 1 = 24 - (ceLY (k + 1) 1 - ceLY k 1) := by linarith [hs1]
  have hs_abs : |s| ≤ 40 := by
    have hbd1 : 0 ≤ s := by
      by_contra hneg; push Not at hneg
      have : s * ceLY (k + 1) 1 < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      linarith
    have hbd2 : s ≤ 40 := by nlinarith
    rw [abs_of_nonneg hbd1]; exact hbd2
  rw [← hs, norm_smul, Real.norm_eq_abs, hy_norm, mul_one]; exact hs_abs

/-- Disproof of both lines of eq. (36) (`llambda`, `revision1.tex:958–961`) on `ceLProblem`:
at `k = 1`, `‖Δλ₂‖² ≥ 81`, whereas `8 ‖Δy₂‖² + 18 ‖Δy₁‖² < 81` and
`32 (‖Δy₂‖² + ‖Δy₁‖²) < 81`. -/
theorem counterexample_eq25_llambda :
    2 * ((1 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 2) * ‖ceLY 2 - ceLY 1‖ ^ 2 +
        2 * (((1 : ℝ) + 1) ^ 2 / (1 / 2 : ℝ) ^ 2) * ‖ceLY 1 - ceLY 0‖ ^ 2 <
        ‖ceLLam 2 - ceLLam 1‖ ^ 2 ∧
      2 * (((1 : ℝ) + 1) ^ 2 / (1 / 2 : ℝ) ^ 2) *
          (‖ceLY 2 - ceLY 1‖ ^ 2 + ‖ceLY 1 - ceLY 0‖ ^ 2) <
        ‖ceLLam 2 - ceLLam 1‖ ^ 2 := by
  have hy10 : ‖ceLY 1 - ceLY 0‖ ^ 2 = 0 := by simp [ceLY, ceLState]
  have h2_inv := ceL_step_inv 2 (by omega)
  have hy2_alt : |ceLY 2 0| ≤ 1 / 100 ∧ (119 / 120 : ℝ) ≤ ceLY 2 1 := by
    rcases h2_inv.2.2 with h1 | h2
    · omega
    · exact h2
  have hy2_b_le : ceLY 2 1 ≤ 1 := by
    have h0 : ‖ceLY 2‖ ^ 2 - 1 = 0 := ceLState_mem_Y 2
    rw [eucl2_norm_sq_sc] at h0; nlinarith [sq_nonneg (ceLY 2 0)]
  have hy21_sq : ‖ceLY 2 - ceLY 1‖ ^ 2 ≤ 1 / 4 := by
    rw [eucl2_norm_sq_sc, PiLp.sub_apply, PiLp.sub_apply]
    have ha1 : ceLY 1 0 = 5 / 13 := by simp [ceLY, ceLState, ceLY0]
    have hb1 : ceLY 1 1 = 12 / 13 := by simp [ceLY, ceLState, ceLY0]
    have ha_bds := abs_le.1 hy2_alt.1
    have hda : (ceLY 2 0 - ceLY 1 0) ^ 2 ≤ (5 / 13 + 1 / 100 : ℝ) ^ 2 := by
      rw [ha1]; nlinarith
    have hdb : (ceLY 2 1 - ceLY 1 1) ^ 2 ≤ (1 / 13 : ℝ) ^ 2 := by
      rw [hb1]; nlinarith [hy2_alt.2, hy2_b_le]
    nlinarith
  have hdl21_sq : 81 ≤ ‖ceLLam 2 - ceLLam 1‖ ^ 2 := by
    rw [eucl1_norm_sq_sc, PiLp.sub_apply]
    have hl1 : ceLLam 1 0 = -10 := by simp [ceLLam, ceLState]
    have hlam2 : |ceLLam 2 0| ≤ 1 := by
      have hopt := ceLProblem.step5_firstOrder_opt ceLProblem_isILADMMSeq 1
      rw [ceL_Y_normalCone (ceLState_mem_Y 2)] at hopt
      obtain ⟨s, hs⟩ := hopt
      rw [show (1 + 1 : ℕ) = 2 from rfl] at hs
      have hs0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hs
      have hs1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hs
      rw [ceLProblem_grad_h, ceL_Gt_apply] at hs0 hs1
      simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
        neg_zero, zero_sub] at hs0 hs1
      have hs_eq : s * ceLY 2 1 = 24 - (ceLY 2 1 - 12 / 13) := by
        have hb1 : ceLY 1 1 = 12 / 13 := by simp [ceLY, ceLState, ceLY0]
        linarith [hs1]
      have hs_bds : 0 ≤ s ∧ s ≤ 26 := by
        refine ⟨?_, ?_⟩
        · by_contra hneg; push Not at hneg
          have : s * ceLY 2 1 < 0 := mul_neg_of_neg_of_pos hneg (by linarith [hy2_alt.2])
          linarith [hy2_b_le]
        · nlinarith [hy2_alt.2, hy2_b_le]
      have hlam_eq : ceLLam 2 0 = -(ceLY 2 0 - 5 / 13) - s * ceLY 2 0 := by
        have ha1 : ceLY 1 0 = 5 / 13 := by simp [ceLY, ceLState, ceLY0]
        linarith [hs0]
      have ha_bds := abs_le.1 hy2_alt.1
      have hsa : |s * ceLY 2 0| ≤ 26 / 100 := by
        rw [abs_mul, abs_of_nonneg hs_bds.1]; nlinarith
      rw [hlam_eq]
      have htri : |-(ceLY 2 0 - 5 / 13) - s * ceLY 2 0| ≤
          5 / 13 + |ceLY 2 0| + |s * ceLY 2 0| := by
        have h1 := abs_add_le (5 / 13 - ceLY 2 0) (-(s * ceLY 2 0))
        have h2 := abs_sub (5 / 13 : ℝ) (ceLY 2 0)
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 13)] at h2
        rw [abs_neg] at h1
        have heq : -(ceLY 2 0 - 5 / 13) - s * ceLY 2 0 =
            (5 / 13 - ceLY 2 0) + -(s * ceLY 2 0) := by ring
        rw [heq]; linarith
      linarith
    have hl2_ge : -1 ≤ ceLLam 2 0 := (abs_le.1 hlam2).1
    rw [hl1]; nlinarith
  rw [hy10]; constructor <;> linarith

end CounterexampleEq25

end

end Papers.arxiv_2503_01060
