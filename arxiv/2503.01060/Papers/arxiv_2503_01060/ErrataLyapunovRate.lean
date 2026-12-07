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
public import Papers.arxiv_2503_01060.SubdiffBounds

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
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
# Source Discrepancy Counterexample: Eq. (35) `rate` (`arXiv:2503.01060v1`)

Compiling counterexample for the omitted primal-dual step-coupling factor in eq. (35)
(`rate`, `revision1.tex:904–906`) when deduced from Lemma 6 + Lemma 8 with an independent
Lipschitz constant `L_ψ` decoupled from Remark 1 (`psiLipConst`):

- **`ceR26Problem` (Erratum 4b — eq. (35) `rate`, `revision1.tex:904–906`)**:
  Curved manifold `Y = {(a, b, c) ∈ ℝ³ | c = 200 a b}` (`κ = 400`, `σ = 1/801`) with `f = 0`,
  `g = 0`, `h(y) = (1/2) (y₁ + 1/2)² - y₂`, `F = 0`, `G = [1, 0, 0]`, `β = 1`, `θ = 2`,
  `ρ = 2 · 10¹² ≥ rhoThreshold`, bounded iterates `(x_k, y_k, λ_k)`, and Remark 2 satisfied.
  Because `f = 0` and `F = 0`, `∇_x ψ_ρ = 0` admits `L_ψ = 1 < psiLipConst ≈ 2 · 10¹²`, so at
  `k = 1`, every `p ∈ ∂P(u₂)` satisfies `‖p‖² ≥ 3249`, yielding
  `P₂ - P₁ ≥ -0.8 > -(ubarGamma / (4 (2c + θ + D_S)²)) ‖p‖²` (whereas under Remark 1's larger
  `psiLipConst`, eq. (35) holds as written via `lyapunov_decrease_subdiff_sq_of_psiLipConst`).

## Main declarations

- `ceR26H`, `ceR26Problem`, `ceR26Sy`, `ceR26Rho`, `ceR26State`, `ceR26X`, `ceR26Y`,
  `ceR26Lam`, `ceR26Problem_isILADMMSeq`, `ceR26Problem_satisfiesSmoothAssump`,
  `ceR26Problem_hasLipschitzNormalCone`, `ceR26Problem_hasUniformTransversality`,
  `ceR26_rhoThreshold_le`, `ceR26_mem_compact`, `ceR26_lam_bounded`, `ceR26_hNBar_mem`,
  `counterexample_eq26_rate`.

## Source correspondence

Corresponds to equation (35) (`rate`, `revision1.tex:904–906`) of `arXiv:2503.01060v1`
(`revision1.tex`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_01060

open Filter Set
open scoped RealInnerProductSpace Topology

public section

/-! ### Private Linear-Algebra, Coordinate, and Calculus Helpers -/

private lemma eucl1_norm_lr (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private lemma eucl1_norm_sq_lr (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [eucl1_norm_lr, sq_abs]

private lemma eucl3_norm_sq_lr (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [Real.norm_eq_abs]

private lemma eucl3_inner_lr (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

private lemma gradient_const_zero_lr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    gradient (fun _ : E ↦ (0 : ℝ)) x = 0 :=
  ((hasGradientAt_iff_hasFDerivAt.2 (by simpa using hasFDerivAt_const (0 : ℝ) x)) :
    HasGradientAt (fun _ : E ↦ (0 : ℝ)) (0 : E) x).gradient

private lemma fderiv_const_zero_lr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) :
    fderiv ℝ (fun _ : E ↦ (0 : F)) x = 0 :=
  (hasFDerivAt_const (0 : F) x).fderiv

private lemma zero_mem_innerLimitingSubdiff_of_isLocalMin_lr {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {x : H}
    (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤) (hmin : IsLocalMin φ x) :
    (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff φ x := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
  exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin hbot htop hmin

private lemma minSingularValue_row_e0_lr {p : ℕ} (G : Matrix (Fin 1) (Fin p) ℝ)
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

private lemma norm_matrixCLM_row_e0_lr {p : ℕ} [NeZero p] (G : Matrix (Fin 1) (Fin p) ℝ)
    (happly : ∀ y : EuclideanSpace ℝ (Fin p),
      matrixCLM G y = (y 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
    ‖matrixCLM G‖ = 1 := by
  apply le_antisymm
  · rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
    intro y
    rw [happly y, norm_smul, Real.norm_eq_abs, PiLp.norm_single,
      Real.norm_of_nonneg zero_le_one, mul_one, one_mul]
    have hsq : |y 0| ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, sq_abs]
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun i : Fin p ↦ ‖y i‖ ^ (2 : ℕ))
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin p))
    nlinarith [abs_nonneg (y 0), norm_nonneg y]
  · have h := (matrixCLM G).le_opNorm (EuclideanSpace.single (0 : Fin p) (1 : ℝ))
    have he1 : ‖EuclideanSpace.single (0 : Fin p) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
    have he1' : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
    simp only [happly, PiLp.single_apply, ↓reduceIte, one_smul, he1, he1', mul_one] at h
    exact h

/-! ### Erratum 4b: Counterexample to Eq. (35) `rate` (`revision1.tex:904–906`) -/

section CounterexampleEq26

/-- Smooth manifold constraint map `H(y₀, y₁, y₂) = y₂ - 200 y₀ y₁` on `ℝ³`. -/
noncomputable def ceR26H (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![y 2 - 200 * y 0 * y 1]

/-- Constrained problem on `ℝ¹ × ℝ³` with `f = 0`, `g = 0`, `h(y) = 1/2 (y₁ + 1/2)² - y₂`,
`F = 0`, `G = [1, 0, 0]`, and curved manifold `Y = {y ∈ ℝ³ | y₂ - 200 y₀ y₁ = 0}`. -/
noncomputable def ceR26Problem : ConstrainedOptProblem 1 3 1 where
  f := fun _ ↦ 0
  g := fun _ ↦ (0 : EReal)
  h := fun y ↦ 1 / 2 * (y 1 + 1 / 2) ^ 2 - y 2
  F := fun _ ↦ 0
  G := !![(1 : ℝ), 0, 0]
  Y := {y : EuclideanSpace ℝ (Fin 3) | ceR26H y = 0}

/-- Compact subset `ceR26Sy = Y ∩ closedBall 0 4` (`D_S = 8`). -/
noncomputable def ceR26Sy : Set (EuclideanSpace ℝ (Fin 3)) :=
  ceR26Problem.Y ∩ Metric.closedBall 0 4

private lemma ceR26_G_apply (y : EuclideanSpace ℝ (Fin 3)) :
    matrixCLM ceR26Problem.G y = (y 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i; fin_cases i
  simp [matrixCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
    Fin.sum_univ_three, ceR26Problem]

private lemma ceR26_Gt_apply (lam : EuclideanSpace ℝ (Fin 1)) :
    matrixCLM ceR26Problem.G.transpose lam = WithLp.toLp 2 ![lam 0, (0 : ℝ), 0] := by
  ext i; fin_cases i <;>
    simp [matrixCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      ceR26Problem]

private lemma ceR26Problem_hasGradientAt_h (y : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt ceR26Problem.h (WithLp.toLp 2 ![(0 : ℝ), y 1 + 1 / 2, -1]) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  dsimp only [ceR26Problem]
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1)
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1) y :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt
  have hp2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2)
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2) y :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt
  convert ((((hp1.add_const (1 / 2 : ℝ)).pow 2).const_mul (1 / 2 : ℝ)).sub hp2) using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, eucl3_inner_lr, sub_apply, smul_apply,
    nsmul_eq_mul, Nat.cast_ofNat, PiLp.proj_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val]
  ring

private lemma ceR26Problem_grad_h (y : EuclideanSpace ℝ (Fin 3)) :
    gradient ceR26Problem.h y = WithLp.toLp 2 ![(0 : ℝ), y 1 + 1 / 2, -1] :=
  (ceR26Problem_hasGradientAt_h y).gradient

private noncomputable def ceR26HCLM (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight
    (innerSL ℝ (WithLp.toLp 2 ![-200 * y 1, -200 * y 0, (1 : ℝ)]))
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma hasFDerivAt_ceR26H (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt ceR26H (ceR26HCLM y) y := by
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0)
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0) y :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1)
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1) y :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt
  have hp2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2)
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2) y :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt
  have hscal : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2 - 200 * z 0 * z 1)
      (innerSL ℝ (WithLp.toLp 2 ![-200 * y 1, -200 * y 0, (1 : ℝ)])) y := by
    convert hp2.sub ((hp0.const_mul (200 : ℝ)).mul hp1) using 1
    ext v
    simp only [sub_apply, add_apply, smul_apply, PiLp.proj_apply, innerSL_apply_apply,
      eucl3_inner_lr, smul_eq_mul, Fin.isValue, Matrix.cons_val]
    ring
  have heq : ceR26H = fun z ↦
      (z 2 - 200 * z 0 * z 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext z i; fin_cases i; simp [ceR26H]
  rw [heq]; exact hscal.smul_const _

private lemma contDiff_ceR26H : ContDiff ℝ 1 ceR26H := by
  have hc0 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0).contDiff
  have hc1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1).contDiff
  have hc2 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2).contDiff
  have heq : ceR26H = fun z ↦
      (z 2 - 200 * z 0 * z 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext z i; fin_cases i; simp [ceR26H]
  rw [heq]; exact (hc2.sub ((contDiff_const.mul hc0).mul hc1)).smul contDiff_const

private lemma ceR26H_fderiv_lip (y y' : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ ceR26H y - fderiv ℝ ceR26H y'‖ ≤ 200 * ‖y - y'‖ := by
  rw [(hasFDerivAt_ceR26H y).fderiv, (hasFDerivAt_ceR26H y').fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set w : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![-200 * (y 1 - y' 1), -200 * (y 0 - y' 0), 0]
  have happ : (ceR26HCLM y - ceR26HCLM y') v =
      ⟪w, v⟫ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    change ⟪WithLp.toLp 2 ![-200 * y 1, -200 * y 0, (1 : ℝ)], v⟫ •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) -
      ⟪WithLp.toLp 2 ![-200 * y' 1, -200 * y' 0, (1 : ℝ)], v⟫ •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = _
    rw [← sub_smul]; congr 1
    rw [eucl3_inner_lr, eucl3_inner_lr, eucl3_inner_lr]
    simp only [w, Fin.isValue, Matrix.cons_val]
    ring
  have hw_norm : ‖w‖ ≤ 200 * ‖y - y'‖ := by
    have hsq : ‖w‖ ^ 2 ≤ (200 * ‖y - y'‖) ^ 2 := by
      rw [eucl3_norm_sq_lr, mul_pow, eucl3_norm_sq_lr]
      simp only [w, PiLp.sub_apply, Fin.isValue, Matrix.cons_val]
      nlinarith [sq_nonneg (y 2 - y' 2)]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  rw [happ, norm_smul, Real.norm_eq_abs, PiLp.norm_single, Real.norm_of_nonneg zero_le_one, mul_one]
  exact (abs_real_inner_le_norm w v).trans (mul_le_mul_of_nonneg_right hw_norm (norm_nonneg v))

private lemma ceR26H_surj (y : EuclideanSpace ℝ (Fin 3)) :
    Function.Surjective (fderiv ℝ ceR26H y) := fun z ↦ by
  refine ⟨(z 0) • EuclideanSpace.single (2 : Fin 3) 1, ?_⟩
  rw [(hasFDerivAt_ceR26H y).fderiv, ceR26HCLM, ContinuousLinearMap.smulRight_apply]
  ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
  have h1 : ⟪WithLp.toLp 2 ![-200 * y 1, -200 * y 0, (1 : ℝ)],
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫ = 1 := by
    rw [eucl3_inner_lr]
    simp only [PiLp.single_apply, Fin.isValue, Matrix.cons_val]
    norm_num
  rw [PiLp.smul_apply, PiLp.single_apply]
  simp only [↓reduceIte, smul_eq_mul, mul_one, innerSL_apply_apply]
  rw [inner_smul_right, h1, mul_one]

private lemma ceR26_Y_normalCone {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ ceR26Problem.Y) :
    VariationalAnalysis.innerLimitingNormalCone ceR26Problem.Y y =
      Set.range (fun s : ℝ ↦ s • WithLp.toLp 2 ![-200 * y 1, -200 * y 0, (1 : ℝ)]) := by
  change VariationalAnalysis.innerLimitingNormalCone {z | ceR26H z = 0} y = _
  rw [innerLimitingNormalCone_zeroSet_eq_range_adjoint contDiff_ceR26H.contDiffAt hy
    (ceR26H_surj y)]
  ext w; constructor
  · rintro ⟨lam, rfl⟩; refine ⟨lam 0, ?_⟩
    apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left, (hasFDerivAt_ceR26H y).fderiv, ceR26HCLM,
      ContinuousLinearMap.smulRight_apply, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_right]
    simp [mul_comm]
  · rintro ⟨s, rfl⟩; refine ⟨s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), ?_⟩
    apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left, (hasFDerivAt_ceR26H y).fderiv, ceR26HCLM,
      ContinuousLinearMap.smulRight_apply, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_right]
    simp [inner_smul_left, mul_comm]

private lemma ceR26_mem_Y_iff (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ ceR26Problem.Y ↔ y 2 = 200 * y 0 * y 1 := by
  change ceR26H y = 0 ↔ y 2 = 200 * y 0 * y 1
  constructor
  · intro h
    have h0 : ceR26H y 0 = 0 := by rw [h]; rfl
    simp only [ceR26H, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val] at h0
    linarith
  · intro h; ext i; fin_cases i; simp [ceR26H, h]

private lemma ceR26_Y_closed : IsClosed ceR26Problem.Y :=
  isClosed_eq contDiff_ceR26H.continuous continuous_const

private lemma ceR26_Sy_compact : IsCompact ceR26Sy :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4).inter_left ceR26_Y_closed

/-- Penalty parameter `ρ = 2 · 10¹²` for `ceR26Problem`. -/
noncomputable def ceR26Rho : ℝ := 2 * 10 ^ 12

private noncomputable def ceR26Step5Obj (yBar : EuclideanSpace ℝ (Fin 3))
    (lam : EuclideanSpace ℝ (Fin 1)) (y' : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  linearizeScalar ceR26Problem.h y' yBar + lam 0 * y' 0 +
    ceR26Rho / 2 * (y' 0) ^ 2 + ‖y' - yBar‖ ^ 2

private lemma continuous_ceR26Step5Obj (yBar : EuclideanSpace ℝ (Fin 3))
    (lam : EuclideanSpace ℝ (Fin 1)) : Continuous (ceR26Step5Obj yBar lam) := by
  have hc0 : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0
  have hlin : Continuous (fun y' ↦ linearizeScalar ceR26Problem.h y' yBar) := by
    simp_rw [linearizeScalar_def]
    exact continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))
  exact ((hlin.add (continuous_const.mul hc0)).add
    (continuous_const.mul (hc0.pow 2))).add
    ((continuous_id.sub continuous_const).norm.pow 2)

private lemma ceR26_linAugLag_eq (x : EuclideanSpace ℝ (Fin 1))
    (y' yBar : EuclideanSpace ℝ (Fin 3)) (lam : EuclideanSpace ℝ (Fin 1))
    (xBar : EuclideanSpace ℝ (Fin 1)) :
    ceR26Problem.linAugLag ceR26Rho x y' lam xBar yBar +
        (((2 : ℝ) / 2 * ‖y' - yBar‖ ^ 2 : ℝ) : EReal) =
      ((ceR26Step5Obj yBar lam y' : ℝ) : EReal) := by
  rw [ConstrainedOptProblem.linAugLag_def]
  have hgf : gradient ceR26Problem.f xBar = 0 := by
    dsimp only [ceR26Problem]; exact gradient_const_zero_lr xBar
  have hdF : fderiv ℝ ceR26Problem.F xBar = 0 := by
    dsimp only [ceR26Problem]; exact fderiv_const_zero_lr xBar
  have hlinf : linearizeScalar ceR26Problem.f x xBar = 0 := by
    rw [linearizeScalar_def, hgf]; simp [ceR26Problem]
  have hlinF : linearizeMap ceR26Problem.F x xBar = 0 := by
    rw [linearizeMap_def, hdF]; simp [ceR26Problem]
  have hG : ‖matrixCLM ceR26Problem.G y'‖ ^ 2 = (y' 0) ^ 2 := by
    rw [ceR26_G_apply, norm_smul, Real.norm_eq_abs, PiLp.norm_single,
      Real.norm_of_nonneg zero_le_one, mul_one, sq_abs]
  have hin : ⟪lam, matrixCLM ceR26Problem.G y'⟫ = lam 0 * y' 0 := by
    rw [ceR26_G_apply, inner_smul_right, EuclideanSpace.inner_single_right]; simp [mul_comm]
  rw [hlinf, hlinF, zero_add, zero_add, hG, hin]
  simp only [ceR26Problem, zero_add, ceR26Step5Obj, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  ring

private noncomputable def ceR26Y0 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(0 : ℝ), 3 / 2, 0]

private noncomputable def ceR26Y1 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 0]

private lemma ceR26Y0_mem_Sy : ceR26Y0 ∈ ceR26Sy := by
  refine ⟨(ceR26_mem_Y_iff _).2 (by simp [ceR26Y0]), ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖ceR26Y0‖ ^ 2 ≤ 4 ^ 2 := by rw [eucl3_norm_sq_lr]; simp [ceR26Y0]; norm_num
  nlinarith [norm_nonneg ceR26Y0]

private lemma ceR26Y1_mem_Sy : ceR26Y1 ∈ ceR26Sy := by
  refine ⟨(ceR26_mem_Y_iff _).2 (by simp [ceR26Y1]), ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖ceR26Y1‖ ^ 2 ≤ 4 ^ 2 := by rw [eucl3_norm_sq_lr]; simp [ceR26Y1]; norm_num
  nlinarith [norm_nonneg ceR26Y1]

private noncomputable def ceR26NextState
    (st : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) :=
  let yNext := Classical.choose
    (ceR26_Sy_compact.exists_isMinOn ⟨ceR26Y1, ceR26Y1_mem_Sy⟩
      (continuous_ceR26Step5Obj st.1 st.2).continuousOn)
  (yNext, st.2 + ceR26Rho • ceR26Problem.residual 0 yNext)

/-- Primal-dual trajectory state `(y_k, λ_k)` for `ceR26Problem`:
`y₀ = (0, 3/2, 0)`, `y₁ = (0, 1/2, 0)`, `λ₀ = λ₁ = 100 e₀`, and Step 5/6 updates for `k ≥ 1`. -/
noncomputable def ceR26State : ℕ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)
  | 0 => (ceR26Y0, (100 : ℝ) • EuclideanSpace.single 0 1)
  | 1 => (ceR26Y1, (100 : ℝ) • EuclideanSpace.single 0 1)
  | k + 2 => ceR26NextState (ceR26State (k + 1))

/-- First primal sequence `x_k ≡ 0` for `ceR26Problem`. -/
def ceR26X (_k : ℕ) : EuclideanSpace ℝ (Fin 1) := 0

/-- Second primal sequence `y_k = (ceR26State k).1` for `ceR26Problem`. -/
noncomputable def ceR26Y (k : ℕ) : EuclideanSpace ℝ (Fin 3) := (ceR26State k).1

/-- Dual multiplier sequence `λ_k = (ceR26State k).2` for `ceR26Problem`. -/
noncomputable def ceR26Lam (k : ℕ) : EuclideanSpace ℝ (Fin 1) := (ceR26State k).2

private lemma ceR26_mem_Sy (k : ℕ) : ceR26Y k ∈ ceR26Sy := by
  cases k with
  | zero => exact ceR26Y0_mem_Sy
  | succ k => cases k with
    | zero => exact ceR26Y1_mem_Sy
    | succ k =>
      exact (Classical.choose_spec
        (ceR26_Sy_compact.exists_isMinOn ⟨ceR26Y1, ceR26Y1_mem_Sy⟩
          (continuous_ceR26Step5Obj (ceR26State (k + 1)).1 (ceR26State (k + 1)).2).continuousOn)).1

private lemma ceR26_step5_obj_diff (yBar y : EuclideanSpace ℝ (Fin 3))
    (lam : EuclideanSpace ℝ (Fin 1)) :
    ceR26Step5Obj yBar lam y - ceR26Step5Obj yBar lam 0 =
      ((y 1) ^ 2 + (1 / 2 - yBar 1) * y 1) + ((y 2) ^ 2 - (2 * yBar 2 + 1) * y 2) +
        ((ceR26Rho / 2 + 1) * (y 0) ^ 2 + (lam 0 - 2 * yBar 0) * y 0) := by
  rw [ceR26Step5Obj, ceR26Step5Obj, linearizeScalar_def, linearizeScalar_def,
    ceR26Problem_grad_h, eucl3_inner_lr, eucl3_inner_lr, eucl3_norm_sq_lr, eucl3_norm_sq_lr]
  simp only [PiLp.zero_apply, PiLp.sub_apply, PiLp.neg_apply, zero_sub, zero_mul, Fin.isValue,
    Matrix.cons_val]
  ring

private lemma ceR26_inv_and_min (m : ℕ) (hm : 1 ≤ m) :
    ceR26Y m ∈ ceR26Sy ∧ |ceR26Y m 0| ≤ 1 / 400 ∧ |ceR26Y m 1| ≤ 3 / 4 ∧
      |ceR26Y m 2| ≤ 1 / 1000 ∧ |ceR26Lam m 0| ≤ 200 ∧
      (m = 1 ∨ ∀ y' ∈ ceR26Problem.Y,
        ceR26Step5Obj (ceR26Y (m - 1)) (ceR26Lam (m - 1)) (ceR26Y m) ≤
          ceR26Step5Obj (ceR26Y (m - 1)) (ceR26Lam (m - 1)) y') := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨ceR26Y1_mem_Sy, ?_, ?_, ?_, ?_, Or.inl rfl⟩ <;>
        simp [ceR26Y, ceR26Lam, ceR26State, ceR26Y1] <;> norm_num
    | succ k =>
      obtain ⟨hyk_Sy, ha_m, hb_m, hc_m, hl_m, _⟩ := ih (by omega)
      have hmin_Sy := (Classical.choose_spec
        (ceR26_Sy_compact.exists_isMinOn ⟨ceR26Y1, ceR26Y1_mem_Sy⟩
          (continuous_ceR26Step5Obj (ceR26State (k + 1)).1
            (ceR26State (k + 1)).2).continuousOn)).2
      have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ceR26Sy :=
        ⟨(ceR26_mem_Y_iff _).2 (by simp), by simp [Metric.mem_closedBall]⟩
      have hmin_Y : ∀ y' ∈ ceR26Problem.Y,
          ceR26Step5Obj (ceR26Y (k + 1)) (ceR26Lam (k + 1)) (ceR26Y (k + 2)) ≤
            ceR26Step5Obj (ceR26Y (k + 1)) (ceR26Lam (k + 1)) y' := by
        intro y' hy'
        by_cases hy'_ball : y' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4
        · exact hmin_Sy ⟨hy', hy'_ball⟩
        · have hy'_gt : 16 < ‖y'‖ ^ 2 := by
            rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy'_ball
            have hsq4 : (4 : ℝ) ^ 2 < ‖y'‖ ^ 2 :=
              pow_lt_pow_left₀ hy'_ball (by norm_num) two_ne_zero
            linarith
          have h0_ge : ceR26Step5Obj (ceR26Y (k + 1)) (ceR26Lam (k + 1)) (ceR26Y (k + 2)) ≤
              ceR26Step5Obj (ceR26Y (k + 1)) (ceR26Lam (k + 1)) 0 := hmin_Sy h0_mem
          have hdiff := ceR26_step5_obj_diff (ceR26Y (k + 1)) y' (ceR26Lam (k + 1))
          have hc_eq : y' 2 = 200 * y' 0 * y' 1 := (ceR26_mem_Y_iff y').1 hy'
          have hB_lb : -1 ≤ (y' 1) ^ 2 + (1 / 2 - ceR26Y (k + 1) 1) * y' 1 := by
            have h1 := abs_le.1 hb_m
            have hsq_b : (1 / 2 - ceR26Y (k + 1) 1) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
              rw [← sq_abs]
              have hab : |1 / 2 - ceR26Y (k + 1) 1| ≤ 5 / 4 := by
                rw [abs_le]; constructor <;> linarith
              exact pow_le_pow_left₀ (abs_nonneg _) hab 2
            have hnn_b : 0 ≤ (y' 1 + (1 / 2 - ceR26Y (k + 1) 1) / 2) ^ 2 := sq_nonneg _
            linarith
          have hC_lb : -1 ≤ (y' 2) ^ 2 - (2 * ceR26Y (k + 1) 2 + 1) * y' 2 := by
            have h1 := abs_le.1 hc_m
            have hsq_c : (2 * ceR26Y (k + 1) 2 + 1) ^ 2 ≤ (2 : ℝ) ^ 2 := by
              rw [← sq_abs]
              have hac : |2 * ceR26Y (k + 1) 2 + 1| ≤ 2 := by
                rw [abs_le]; constructor <;> linarith
              exact pow_le_pow_left₀ (abs_nonneg _) hac 2
            have hnn_c : 0 ≤ (y' 2 - (2 * ceR26Y (k + 1) 2 + 1) / 2) ^ 2 := sq_nonneg _
            linarith
          have hA_lb : -1 ≤ (ceR26Rho / 2 + 1) * (y' 0) ^ 2 +
              (ceR26Lam (k + 1) 0 - 2 * ceR26Y (k + 1) 0) * y' 0 := by
            have hl1 := abs_le.1 hl_m; have ha1 := abs_le.1 ha_m
            have hlin : -(201 * |y' 0|) ≤
                (ceR26Lam (k + 1) 0 - 2 * ceR26Y (k + 1) 0) * y' 0 := by
              have h2 := neg_abs_le ((ceR26Lam (k + 1) 0 - 2 * ceR26Y (k + 1) 0) * y' 0)
              have h3 : |ceR26Lam (k + 1) 0 - 2 * ceR26Y (k + 1) 0| ≤ 201 := by
                rw [abs_le]; constructor <;> linarith
              rw [abs_mul] at h2
              exact (neg_le_neg (mul_le_mul_of_nonneg_right h3 (abs_nonneg (y' 0)))).trans h2
            rw [ceR26Rho, ← sq_abs (y' 0)]
            have hsq_nn : 0 ≤ 10 ^ 12 * |y' 0| ^ 2 - 2000000 * |y' 0| + 1 := by
              have hsq := sq_nonneg (1000000 * |y' 0| - 1)
              linarith [show (1000000 * |y' 0| - 1) ^ 2 =
                10 ^ 12 * |y' 0| ^ 2 - 2000000 * |y' 0| + 1 by ring]
            linarith [abs_nonneg (y' 0), sq_nonneg |y' 0|]
          have hpos : 0 < ceR26Step5Obj (ceR26Y (k + 1)) (ceR26Lam (k + 1)) y' -
              ceR26Step5Obj (ceR26Y (k + 1)) (ceR26Lam (k + 1)) 0 := by
            rw [hdiff]
            by_cases ha_big : 1 / 400 ≤ |y' 0|
            · have ha_sq : 1 / 160000 ≤ (y' 0) ^ 2 := by
                have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 400) ha_big 2
                rw [sq_abs] at h1; linarith
              have hA_big : 10 ≤ (ceR26Rho / 2 + 1) * (y' 0) ^ 2 +
                  (ceR26Lam (k + 1) 0 - 2 * ceR26Y (k + 1) 0) * y' 0 := by
                have hl1 := abs_le.1 hl_m; have ha1 := abs_le.1 ha_m
                have hcoeff : -(201 * |y' 0|) ≤
                    (ceR26Lam (k + 1) 0 - 2 * ceR26Y (k + 1) 0) * y' 0 := by
                  have h2 := neg_abs_le ((ceR26Lam (k + 1) 0 - 2 * ceR26Y (k + 1) 0) * y' 0)
                  have h3 : |ceR26Lam (k + 1) 0 - 2 * ceR26Y (k + 1) 0| ≤ 201 := by
                    rw [abs_le]; constructor <;> linarith
                  rw [abs_mul] at h2
                  exact (neg_le_neg (mul_le_mul_of_nonneg_right h3 (abs_nonneg (y' 0)))).trans h2
                have h201 : 201 * |y' 0| ≤ 80400 * |y' 0| ^ 2 := by
                  have h1 : (1 : ℝ) ≤ 400 * |y' 0| := by linarith
                  have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (y' 0))
                  linarith
                rw [ceR26Rho, ← sq_abs (y' 0)]
                linarith
              linarith
            · push Not at ha_big
              have ha_sq : (y' 0) ^ 2 ≤ (1 / 400 : ℝ) ^ 2 := by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) ha_big.le 2
              have h200 : 40000 * (y' 0) ^ 2 ≤ 1 / 4 := by linarith
              have hc_le : (y' 2) ^ 2 ≤ 1 / 4 * (y' 1) ^ 2 := by
                calc (y' 2) ^ 2 = 40000 * (y' 0) ^ 2 * (y' 1) ^ 2 := by rw [hc_eq]; ring
                  _ ≤ (1 / 4) * (y' 1) ^ 2 := mul_le_mul_of_nonneg_right h200 (sq_nonneg _)
              have hb_sq : 12 < (y' 1) ^ 2 := by
                rw [eucl3_norm_sq_lr] at hy'_gt; linarith
              have hb_abs : 3 < |y' 1| := by
                by_contra hle; push Not at hle
                have hsq3 : |y' 1| ^ 2 ≤ (3 : ℝ) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hle 2
                rw [sq_abs] at hsq3; linarith
              have hB_big : 5 < (y' 1) ^ 2 + (1 / 2 - ceR26Y (k + 1) 1) * y' 1 := by
                have h1 := abs_le.1 hb_m
                have hlin : -(5 / 4 * |y' 1|) ≤ (1 / 2 - ceR26Y (k + 1) 1) * y' 1 := by
                  have h2 := neg_abs_le ((1 / 2 - ceR26Y (k + 1) 1) * y' 1)
                  have h3 : |1 / 2 - ceR26Y (k + 1) 1| ≤ 5 / 4 := by
                    rw [abs_le]; constructor <;> linarith
                  rw [abs_mul] at h2
                  exact (neg_le_neg (mul_le_mul_of_nonneg_right h3 (abs_nonneg (y' 1)))).trans h2
                have hmul3 : 3 * |y' 1| ≤ |y' 1| ^ 2 := by
                  have h1' := mul_le_mul_of_nonneg_right hb_abs.le (abs_nonneg (y' 1))
                  linarith
                rw [← sq_abs (y' 1)]
                linarith
              linarith
          linarith
      set a2 := ceR26Y (k + 2) 0
      set b2 := ceR26Y (k + 2) 1
      set c2 := ceR26Y (k + 2) 2
      have hy2_Sy := ceR26_mem_Sy (k + 2)
      have hc2_eq : c2 = 200 * a2 * b2 := (ceR26_mem_Y_iff _).1 hy2_Sy.1
      have hb2_ball : |b2| ≤ 4 := by
        have hball : ‖ceR26Y (k + 2)‖ ^ 2 ≤ 16 := by
          have hmem := Metric.mem_closedBall.1 hy2_Sy.2
          rw [dist_zero_right] at hmem
          have hsq4 := pow_le_pow_left₀ (norm_nonneg _) hmem 2
          linarith
        rw [eucl3_norm_sq_lr] at hball
        exact abs_le.2 (abs_le_of_sq_le_sq' (by linarith [sq_nonneg a2, sq_nonneg c2])
          (by norm_num))
      have hc2_abs_le : |c2| ≤ 800 * |a2| := by
        rw [hc2_eq, mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 200)]
        have := mul_le_mul_of_nonneg_left hb2_ball (by positivity : (0 : ℝ) ≤ 200 * |a2|)
        linarith
      let bMid : ℝ := (ceR26Y (k + 1) 1 - 1 / 2) / 2
      let yMid : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ), bMid, 0]
      have hyMid_mem : yMid ∈ ceR26Problem.Y := (ceR26_mem_Y_iff _).2 (by simp [yMid])
      have hcomp := hmin_Y yMid hyMid_mem
      have hdiff_2 := ceR26_step5_obj_diff (ceR26Y (k + 1)) (ceR26Y (k + 2)) (ceR26Lam (k + 1))
      have hdiff_mid := ceR26_step5_obj_diff (ceR26Y (k + 1)) yMid (ceR26Lam (k + 1))
      have hmid_val : ceR26Step5Obj (ceR26Y (k + 1)) (ceR26Lam (k + 1)) yMid -
          ceR26Step5Obj (ceR26Y (k + 1)) (ceR26Lam (k + 1)) 0 = -bMid ^ 2 := by
        rw [hdiff_mid]; simp [yMid, bMid]; ring
      have hcomp_quad :
          (b2 - bMid) ^ 2 + (c2 ^ 2 - (2 * ceR26Y (k + 1) 2 + 1) * c2) +
            ((ceR26Rho / 2 + 1) * a2 ^ 2 + (ceR26Lam (k + 1) 0 - 2 * ceR26Y (k + 1) 0) * a2) ≤
          0 := by
        have h1 : ceR26Step5Obj (ceR26Y (k + 1)) (ceR26Lam (k + 1)) (ceR26Y (k + 2)) -
            ceR26Step5Obj (ceR26Y (k + 1)) (ceR26Lam (k + 1)) yMid ≤ 0 := by linarith
        have h2 : ceR26Step5Obj (ceR26Y (k + 1)) (ceR26Lam (k + 1)) (ceR26Y (k + 2)) -
            ceR26Step5Obj (ceR26Y (k + 1)) (ceR26Lam (k + 1)) yMid =
            (b2 - bMid) ^ 2 + (c2 ^ 2 - (2 * ceR26Y (k + 1) 2 + 1) * c2) +
              ((ceR26Rho / 2 + 1) * a2 ^ 2 +
                (ceR26Lam (k + 1) 0 - 2 * ceR26Y (k + 1) 0) * a2) := by
          have hb_id : (b2 ^ 2 + (1 / 2 - ceR26Y (k + 1) 1) * b2) + bMid ^ 2 =
              (b2 - bMid) ^ 2 := by dsimp [bMid]; ring
          dsimp only [a2, b2, c2] at hdiff_2 ⊢
          linarith
        linarith
      have hlin_bd : -(201 * |a2| + 2 * |c2|) ≤
          (ceR26Lam (k + 1) 0 - 2 * ceR26Y (k + 1) 0) * a2 -
            (2 * ceR26Y (k + 1) 2 + 1) * c2 := by
        have hl1 := abs_le.1 hl_m; have ha1 := abs_le.1 ha_m; have hc1 := abs_le.1 hc_m
        have hp1 : |ceR26Lam (k + 1) 0 - 2 * ceR26Y (k + 1) 0| ≤ 201 := by
          rw [abs_le]; constructor <;> linarith
        have hp2 : |2 * ceR26Y (k + 1) 2 + 1| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith
        have ha_b := neg_abs_le ((ceR26Lam (k + 1) 0 - 2 * ceR26Y (k + 1) 0) * a2)
        have hc_b := neg_abs_le (-((2 * ceR26Y (k + 1) 2 + 1) * c2))
        rw [abs_mul] at ha_b; rw [abs_neg, abs_mul] at hc_b
        have hpa := mul_le_mul_of_nonneg_right hp1 (abs_nonneg a2)
        have hpc := mul_le_mul_of_nonneg_right hp2 (abs_nonneg c2)
        linarith
      have ha2_le : |a2| ≤ 1 / 500000000 := by
        have hsq_le : 10 ^ 12 * a2 ^ 2 ≤ 1801 * |a2| := by
          have ha_nn : 0 ≤ a2 ^ 2 := sq_nonneg a2
          have hb_nn : 0 ≤ (b2 - bMid) ^ 2 := sq_nonneg _
          have hc_nn : 0 ≤ c2 ^ 2 := sq_nonneg _
          rw [ceR26Rho] at hcomp_quad; linarith
        by_contra hgt; push Not at hgt
        rw [← sq_abs] at hsq_le
        have hmul : (1 / 500000000 : ℝ) * |a2| < |a2| ^ 2 := by
          rw [sq]; exact mul_lt_mul_of_pos_right hgt (by linarith)
        have hmul2 : 2000 * |a2| < 10 ^ 12 * |a2| ^ 2 := by
          linarith [mul_lt_mul_of_pos_left hmul (by norm_num : (0 : ℝ) < 10 ^ 12)]
        linarith [abs_nonneg a2]
      have ha2_400 : |a2| ≤ 1 / 400 :=
        ha2_le.trans (by norm_num)
      have hc2_1000 : |c2| ≤ 1 / 1000 := by linarith
      have hb2_diff : |b2 - bMid| ≤ 1 / 500 := by
        have hsq_b : (b2 - bMid) ^ 2 ≤ (1 / 500 : ℝ) ^ 2 := by
          have ha_nn : 0 ≤ (ceR26Rho / 2 + 1) * a2 ^ 2 := by rw [ceR26Rho]; positivity
          have hc_nn : 0 ≤ c2 ^ 2 := sq_nonneg _
          linarith
        exact abs_le.2 (abs_le_of_sq_le_sq' hsq_b (by norm_num))
      have hb2_34 : |b2| ≤ 3 / 4 := by
        have hbMid_le : |bMid| ≤ 5 / 8 := by
          have hb1 := abs_le.1 hb_m
          dsimp [bMid]; rw [abs_le]; constructor <;> linarith
        have htri := abs_add_le (b2 - bMid) bMid
        rw [sub_add_cancel] at htri
        linarith
      have hgrad_quad : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 3) ↦
          ceR26Step5Obj (ceR26Y (k + 1)) (ceR26Lam (k + 1)) y')
          (innerSL ℝ (gradient ceR26Problem.h (ceR26Y (k + 1)) +
            matrixCLM ceR26Problem.G.transpose (ceR26Lam (k + 2)) +
            (2 : ℝ) • (ceR26Y (k + 2) - ceR26Y (k + 1)))) (ceR26Y (k + 2)) := by
        have hlin : HasFDerivAt (fun y' ↦ linearizeScalar ceR26Problem.h y' (ceR26Y (k + 1)))
            (innerSL ℝ (gradient ceR26Problem.h (ceR26Y (k + 1)))) (ceR26Y (k + 2)) := by
          have hsub : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 3) ↦ y' - ceR26Y (k + 1))
              (ContinuousLinearMap.id ℝ _) (ceR26Y (k + 2)) :=
            (hasFDerivAt_id (ceR26Y (k + 2))).sub_const (ceR26Y (k + 1))
          have hc : HasFDerivAt
              (fun _ : EuclideanSpace ℝ (Fin 3) ↦ ceR26Problem.h (ceR26Y (k + 1)))
              (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (ceR26Y (k + 2)) :=
            hasFDerivAt_const (ceR26Problem.h (ceR26Y (k + 1))) (ceR26Y (k + 2))
          have hcomp := (innerSL ℝ (gradient ceR26Problem.h (ceR26Y (k + 1)))).hasFDerivAt.comp
            (ceR26Y (k + 2)) hsub
          have hadd : HasFDerivAt
              (fun y' ↦ ceR26Problem.h (ceR26Y (k + 1)) +
                ((innerSL ℝ (gradient ceR26Problem.h (ceR26Y (k + 1)))) ∘
                  (fun y' ↦ y' - ceR26Y (k + 1))) y')
              (innerSL ℝ (gradient ceR26Problem.h (ceR26Y (k + 1)))) (ceR26Y (k + 2)) :=
            (hc.fun_add hcomp).congr_fderiv (by rw [zero_add, ContinuousLinearMap.comp_id])
          refine hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' ↦ ?_)
          dsimp only [Function.comp_def]; rw [linearizeScalar_def, innerSL_apply_apply]
        have hp0 : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 3) ↦ y' 0)
            (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0) (ceR26Y (k + 2)) :=
          (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
        have hlam : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 3) ↦ ceR26Lam (k + 1) 0 * y' 0)
            (ceR26Lam (k + 1) 0 • PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0)
            (ceR26Y (k + 2)) := hp0.const_mul _
        have hpen : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 3) ↦ ceR26Rho / 2 * (y' 0) ^ 2)
            ((ceR26Rho / 2) • ((2 : ℕ) • a2 • PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0))
            (ceR26Y (k + 2)) := by
          refine ((hp0.pow 2).const_mul (ceR26Rho / 2)).congr_fderiv ?_
          ext v
          simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, PiLp.proj_apply]
          dsimp only [a2]; ring
        have hprox : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 3) ↦ ‖y' - ceR26Y (k + 1)‖ ^ 2)
            ((2 : ℕ) • innerSL ℝ (ceR26Y (k + 2) - ceR26Y (k + 1))) (ceR26Y (k + 2)) := by
          simpa [Function.comp_def] using
            ((hasStrictFDerivAt_norm_sq (ceR26Y (k + 2) - ceR26Y (k + 1))).hasFDerivAt.comp
              (ceR26Y (k + 2)) ((hasFDerivAt_id _).sub_const _))
        refine (((hlin.fun_add hlam).fun_add hpen).fun_add hprox).congr_fderiv ?_
        ext v
        have hdual : ceR26Lam (k + 2) 0 = ceR26Lam (k + 1) 0 + ceR26Rho * a2 := by
          change (ceR26NextState (ceR26State (k + 1))).2 0 = _
          dsimp only [ceR26NextState]
          rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ConstrainedOptProblem.residual_def,
            ceR26_G_apply]
          simp only [ceR26Problem, zero_add, PiLp.smul_apply, PiLp.single_apply, ite_true,
            mul_one, smul_eq_mul]
          rfl
        rw [innerSL_apply_apply, inner_add_left, inner_add_left, ceR26_Gt_apply,
          inner_smul_left, conj_trivial]
        simp only [add_apply, smul_apply, PiLp.proj_apply, innerSL_apply_apply, nsmul_eq_mul,
          smul_eq_mul, Nat.cast_ofNat, Fin.isValue, hdual]
        simp_rw [eucl3_inner_lr]
        simp only [Fin.isValue, Matrix.cons_val]
        ring
      have hnorm_mem : -gradient ceR26Problem.h (ceR26Y (k + 1)) -
          matrixCLM ceR26Problem.G.transpose (ceR26Lam (k + 2)) -
          (2 : ℝ) • (ceR26Y (k + 2) - ceR26Y (k + 1)) ∈
          VariationalAnalysis.innerLimitingNormalCone ceR26Problem.Y (ceR26Y (k + 2)) := by
        rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff]
        have hneg : innerSL ℝ (-gradient ceR26Problem.h (ceR26Y (k + 1)) -
            matrixCLM ceR26Problem.G.transpose (ceR26Lam (k + 2)) -
            (2 : ℝ) • (ceR26Y (k + 2) - ceR26Y (k + 1))) =
            -innerSL ℝ (gradient ceR26Problem.h (ceR26Y (k + 1)) +
              matrixCLM ceR26Problem.G.transpose (ceR26Lam (k + 2)) +
              (2 : ℝ) • (ceR26Y (k + 2) - ceR26Y (k + 1))) := by
          rw [← map_neg]; congr 1; abel
        rw [hneg]
        exact VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone ceR26Problem.Y _
          (VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hy2_Sy.1
            (IsMinOn.isLocalMinOn hmin_Y) hgrad_quad)
      rw [ceR26_Y_normalCone hy2_Sy.1] at hnorm_mem
      obtain ⟨s, hs⟩ := hnorm_mem
      have hs0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hs
      have hs2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hs
      rw [ceR26Problem_grad_h, ceR26_Gt_apply] at hs0 hs2
      simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        Fin.isValue, Matrix.cons_val, neg_zero, zero_sub] at hs0 hs2
      have hs_eq : s = 1 - 2 * (c2 - ceR26Y (k + 1) 2) := by
        dsimp only [c2]; linarith [hs2]
      have hs_abs : |s| ≤ 2 := by
        have hc1 := abs_le.1 hc_m; have hc2 := abs_le.1 hc2_1000
        rw [hs_eq, abs_le]; constructor <;> linarith
      have hlam_eq : ceR26Lam (k + 2) 0 = 200 * b2 * s - 2 * (a2 - ceR26Y (k + 1) 0) := by
        dsimp only [a2, b2]; linarith [hs0]
      have hl2_abs : |ceR26Lam (k + 2) 0| ≤ 200 := by
        rw [hlam_eq]
        have ha1 := abs_le.1 ha_m; have ha2 := abs_le.1 ha2_400
        have h200 : |200 * b2 * s| ≤ 160 := by
          have hc_1 : s ≤ 1.01 := by
            have hc1 := abs_le.1 hc_m; have hc2 := abs_le.1 hc2_1000; linarith
          have hc_2 : 0 ≤ s := by
            have hc1 := abs_le.1 hc_m; have hc2 := abs_le.1 hc2_1000; linarith
          rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 200), abs_mul,
            abs_of_nonneg hc_2]
          have hbs_le : |b2| * s ≤ (3 / 4) * 1.01 :=
            mul_le_mul hb2_34 hc_1 hc_2 (by norm_num)
          linarith
        have htri := abs_sub (200 * b2 * s) (2 * (a2 - ceR26Y (k + 1) 0))
        have ha_d : |2 * (a2 - ceR26Y (k + 1) 0)| ≤ 1 / 100 := by
          rw [abs_le]; constructor <;> linarith only [ha1, ha2]
        linarith only [h200, htri, ha_d]
      have hmin_Y' : ∀ y' ∈ ceR26Problem.Y,
          ceR26Step5Obj (ceR26Y (k + 1 + 1 - 1)) (ceR26Lam (k + 1 + 1 - 1)) (ceR26Y (k + 1 + 1)) ≤
            ceR26Step5Obj (ceR26Y (k + 1 + 1 - 1)) (ceR26Lam (k + 1 + 1 - 1)) y' := by
        simpa only [Nat.add_sub_cancel] using hmin_Y
      exact ⟨hy2_Sy, ha2_400, hb2_34, hc2_1000, hl2_abs, Or.inr hmin_Y'⟩

private lemma ceR26_step5_min_full (k : ℕ) :
    IsMinOn (ceR26Step5Obj (ceR26Y k) (ceR26Lam k)) ceR26Problem.Y (ceR26Y (k + 1)) := by
  cases k with
  | zero =>
    intro y' hy'
    have hc_eq : y' 2 = 200 * y' 0 * y' 1 := (ceR26_mem_Y_iff y').1 hy'
    have hdiff : ceR26Step5Obj (ceR26Y 0) (ceR26Lam 0) y' -
        ceR26Step5Obj (ceR26Y 0) (ceR26Lam 0) (ceR26Y 1) =
        (y' 1 - 1 / 2 - 100 * y' 0) ^ 2 + (ceR26Rho / 2 + 1 - 10000) * (y' 0) ^ 2 +
          (200 * y' 0 * y' 1) ^ 2 := by
      rw [ceR26Step5Obj, ceR26Step5Obj, linearizeScalar_def, linearizeScalar_def,
        ceR26Problem_grad_h, eucl3_inner_lr, eucl3_inner_lr, eucl3_norm_sq_lr, eucl3_norm_sq_lr]
      simp only [ceR26Y, ceR26Lam, ceR26State, ceR26Y0, ceR26Y1, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.single_apply, ite_true, mul_one, smul_eq_mul, Fin.isValue, Matrix.cons_val, sub_self,
        zero_pow two_ne_zero, zero_mul, add_zero, mul_zero]
      rw [hc_eq]; ring
    have hcoeff : 0 ≤ ceR26Rho / 2 + 1 - 10000 := by rw [ceR26Rho]; norm_num
    have hnn : 0 ≤ (y' 1 - 1 / 2 - 100 * y' 0) ^ 2 + (ceR26Rho / 2 + 1 - 10000) * (y' 0) ^ 2 +
        (200 * y' 0 * y' 1) ^ 2 :=
      add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hcoeff (sq_nonneg _))) (sq_nonneg _)
    change ceR26Step5Obj (ceR26Y 0) (ceR26Lam 0) (ceR26Y 1) ≤
      ceR26Step5Obj (ceR26Y 0) (ceR26Lam 0) y'
    linarith
  | succ k =>
    rcases (ceR26_inv_and_min (k + 2) (by omega)).2.2.2.2.2 with h1 | hmin
    · omega
    · intro y' hy'
      have h := hmin y' hy'
      rw [show k + 2 - 1 = k + 1 by omega] at h
      exact h

private lemma ceR26_step6_dual (k : ℕ) :
    ceR26Lam (k + 1) =
      ceR26Lam k + ceR26Rho • ceR26Problem.residual (ceR26X (k + 1)) (ceR26Y (k + 1)) := by
  cases k with
  | zero =>
    have hres : ceR26Problem.residual 0 ceR26Y1 = 0 := by
      rw [ConstrainedOptProblem.residual_def, ceR26_G_apply]
      simp [ceR26Problem, ceR26Y1]
    simp [ceR26Lam, ceR26X, ceR26Y, ceR26State, hres]
  | succ k => rfl

/-- The sequence `(ceR26X, ceR26Y, ceR26Lam)` satisfies all fields of `IsILADMMSeq` for
`ceR26Problem` with `ρ = 2 · 10¹²`, `β₀ = βMax = 1`, `θ₀ = θMax = 2`, `α = 1`. -/
theorem ceR26Problem_isILADMMSeq :
    ceR26Problem.IsILADMMSeq ceR26Rho 1 2 1 2 1 ceR26X ceR26Y ceR26Lam
      (fun _ ↦ 1) (fun _ ↦ 2) where
  rho_pos := by rw [ceR26Rho]; positivity
  beta0_pos := one_pos
  theta0_pos := by norm_num
  alpha_pos := one_pos
  mem_dom := fun _ ↦ by simp [Convex.mem_effectiveDomain_iff, ceR26Problem]
  mem_Y := fun k ↦ (ceR26_mem_Sy k).1
  beta_bounds := fun _ ↦ ⟨le_rfl, le_rfl⟩
  theta_bounds := fun _ ↦ ⟨le_rfl, le_rfl⟩
  step4_inexact := fun k ↦ by
    refine ⟨0, ?_, by simp⟩
    have hmin : ∀ x' : EuclideanSpace ℝ (Fin 1),
        ceR26Problem.linAugLag ceR26Rho (ceR26X (k + 1)) (ceR26Y k) (ceR26Lam k) (ceR26X k)
            (ceR26Y k) + (((1 : ℝ) / 2 * ‖ceR26X (k + 1) - ceR26X k‖ ^ 2 : ℝ) : EReal) ≤
        ceR26Problem.linAugLag ceR26Rho x' (ceR26Y k) (ceR26Lam k) (ceR26X k) (ceR26Y k) +
          (((1 : ℝ) / 2 * ‖x' - ceR26X k‖ ^ 2 : ℝ) : EReal) := fun x' ↦ by
      rw [ConstrainedOptProblem.linAugLag_def, ConstrainedOptProblem.linAugLag_def]
      dsimp only [ceR26Problem]
      simp only [ceR26X, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
        zero_add, add_zero, fderiv_const_zero_lr, gradient_const_zero_lr, linearizeScalar_def,
        linearizeMap_def, inner_zero_left, zero_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg ‖x'‖]
    exact zero_mem_innerLimitingSubdiff_of_isLocalMin_lr
      (by
        rw [ConstrainedOptProblem.linAugLag_def]
        dsimp only [ceR26Problem]
        rw [zero_add, ← EReal.coe_add]
        exact EReal.coe_ne_bot _)
      (by
        rw [ConstrainedOptProblem.linAugLag_def]
        dsimp only [ceR26Problem]
        rw [zero_add, ← EReal.coe_add]
        exact EReal.coe_ne_top _)
      (Eventually.of_forall hmin)
  step4_curv := fun k ↦ by
    rw [ConstrainedOptProblem.linearizePsi_def, ConstrainedOptProblem.psiRho_def,
      ConstrainedOptProblem.psiRho_def, ConstrainedOptProblem.gradXPsiRho_def]
    dsimp only [ceR26Problem]
    rw [gradient_const_zero_lr, fderiv_const_zero_lr]
    simp [ceR26X]
  step4_descent := fun k ↦ by simp [ceR26X]
  step5_min := fun k y' hy' ↦ by
    change ceR26Problem.linAugLag ceR26Rho (ceR26X (k + 1)) (ceR26Y (k + 1)) (ceR26Lam k)
        (ceR26X (k + 1)) (ceR26Y k) + (((2 : ℝ) / 2 * ‖ceR26Y (k + 1) - ceR26Y k‖ ^ 2 : ℝ) :
          EReal) ≤
      ceR26Problem.linAugLag ceR26Rho (ceR26X (k + 1)) y' (ceR26Lam k) (ceR26X (k + 1))
          (ceR26Y k) + (((2 : ℝ) / 2 * ‖y' - ceR26Y k‖ ^ 2 : ℝ) : EReal)
    rw [ceR26_linAugLag_eq, ceR26_linAugLag_eq, EReal.coe_le_coe_iff]
    exact ceR26_step5_min_full k hy'
  step5_curv := fun k ↦ by
    rw [linearizeScalar_def, ceR26Problem_grad_h, eucl3_inner_lr]
    dsimp only [ceR26Problem]
    have hdiff : 1 / 2 * (ceR26Y (k + 1) 1 + 1 / 2) ^ 2 - ceR26Y (k + 1) 2 -
        (1 / 2 * (ceR26Y k 1 + 1 / 2) ^ 2 - ceR26Y k 2 +
          (0 * (ceR26Y (k + 1) 0 - ceR26Y k 0) +
            (ceR26Y k 1 + 1 / 2) * (ceR26Y (k + 1) 1 - ceR26Y k 1) +
            -1 * (ceR26Y (k + 1) 2 - ceR26Y k 2))) =
        1 / 2 * (ceR26Y (k + 1) 1 - ceR26Y k 1) ^ 2 := by ring
    have hsq : (ceR26Y (k + 1) 1 - ceR26Y k 1) ^ 2 ≤ ‖ceR26Y (k + 1) - ceR26Y k‖ ^ 2 := by
      rw [eucl3_norm_sq_lr, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply]
      nlinarith [sq_nonneg (ceR26Y (k + 1) 0 - ceR26Y k 0),
        sq_nonneg (ceR26Y (k + 1) 2 - ceR26Y k 2)]
    simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val] at hdiff ⊢
    linarith
  step6_dual := ceR26_step6_dual

/-- `ceR26Problem` satisfies `SatisfiesSmoothAssump` on `{0} × ceR26Sy` with
`σ = 1/801` and `Lf = Lh = LF = 1`. -/
theorem ceR26Problem_satisfiesSmoothAssump :
    ceR26Problem.SatisfiesSmoothAssump {0} ceR26Sy (1 / 801) 1 1 1 where
  compact_Sx := isCompact_singleton
  Sx_sub_dom := fun _ _ ↦ by simp [Convex.mem_effectiveDomain_iff, ceR26Problem]
  compact_Sy := ceR26_Sy_compact
  Sy_sub_Y := inter_subset_left
  sigma_pos := by norm_num
  Lf_pos := one_pos
  Lh_pos := one_pos
  LF_pos := one_pos
  diff_f := fun _ _ ↦ differentiableAt_const _
  diff_h := fun y _ ↦ (ceR26Problem_hasGradientAt_h y).differentiableAt
  diff_F := fun _ _ ↦ differentiableAt_const _
  lip_grad_f := fun x _ x' _ ↦ by
    dsimp only [ceR26Problem]
    rw [gradient_const_zero_lr x, gradient_const_zero_lr x', sub_self, norm_zero]; positivity
  lip_grad_h := fun y _ y' _ ↦ by
    rw [ceR26Problem_grad_h y, ceR26Problem_grad_h y', one_mul]
    have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), y 1 + 1 / 2, -1] -
        WithLp.toLp 2 ![(0 : ℝ), y' 1 + 1 / 2, -1]‖ ^ 2 ≤ ‖y - y'‖ ^ 2 := by
      rw [eucl3_norm_sq_lr, eucl3_norm_sq_lr]
      simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val]
      nlinarith [sq_nonneg (y 0 - y' 0), sq_nonneg (y 2 - y' 2)]
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
  lip_fderiv_F := fun x _ x' _ ↦ by
    dsimp only [ceR26Problem]
    rw [fderiv_const_zero_lr x, fderiv_const_zero_lr x', sub_self, norm_zero]; positivity
  sigma_le := by
    have h1 : ‖matrixCLM ceR26Problem.G.transpose (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ =
        1 := by
      rw [ceR26_Gt_apply]
      have hsq : ‖WithLp.toLp 2 ![((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0),
          (0 : ℝ), 0]‖ ^ 2 = 1 := by rw [eucl3_norm_sq_lr]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2
        ![((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0), (0 : ℝ), 0])]
    rw [minSingularValue_row_e0_lr ceR26Problem.G h1]; norm_num

/-- `ceR26Problem.Y` satisfies `HasLipschitzNormalCone` for `boundedNormalConeManifold` with
`r = 2`, `LH = 200`, and `κ = 400`. -/
theorem ceR26Problem_hasLipschitzNormalCone :
    HasLipschitzNormalCone ceR26Problem.Y (boundedNormalConeManifold ceR26H 2) 400 := by
  have hman := hasLipschitzNormalCone_manifold (H := ceR26H) (LH := 200) (r := 2)
    contDiff_ceR26H (by norm_num) ceR26H_fderiv_lip (fun y _ ↦ ceR26H_surj y) (by norm_num)
  rw [show ceR26Problem.Y = {z | ceR26H z = 0} from rfl,
    show (400 : ℝ) = 200 * 2 by norm_num]
  exact hman

/-- `ceR26Problem` satisfies uniform normal-cone transversality on `ceR26Sy` with
`σ = 1 / 801`. -/
theorem ceR26Problem_hasUniformTransversality :
    ceR26Problem.HasUniformTransversality ceR26Sy (1 / 801) := by
  rw [ConstrainedOptProblem.hasUniformTransversality_iff]
  refine ⟨by norm_num, fun y hy lam v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  rw [ceR26_Y_normalCone hy.1] at hv₁ hv₂
  rcases hv₁ with ⟨s₁, rfl⟩
  rcases hv₂ with ⟨s₂, rfl⟩
  set s : ℝ := s₁ - s₂
  have hdiff : s₁ • WithLp.toLp 2 ![-200 * y 1, -200 * y 0, (1 : ℝ)] -
      s₂ • WithLp.toLp 2 ![-200 * y 1, -200 * y 0, (1 : ℝ)] =
      s • WithLp.toLp 2 ![-200 * y 1, -200 * y 0, (1 : ℝ)] := (sub_smul s₁ s₂ _).symm
  rw [hdiff]
  have hy1_sq : (y 1) ^ 2 ≤ 16 := by
    have hball : ‖y‖ ^ 2 ≤ 16 := by
      have hmem := Metric.mem_closedBall.1 hy.2
      rw [dist_zero_right] at hmem; nlinarith [norm_nonneg y]
    rw [eucl3_norm_sq_lr] at hball
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 2)]
  set w : ℝ := 200 * y 1
  have hw_sq : 1 + w ^ 2 ≤ 801 ^ 2 := by dsimp [w]; nlinarith
  have hnorm_ge : (lam 0 - w * s) ^ 2 + s ^ 2 ≤
      ‖matrixCLM ceR26Problem.G.transpose lam +
        s • WithLp.toLp 2 ![-200 * y 1, -200 * y 0, (1 : ℝ)]‖ ^ 2 := by
    rw [ceR26_Gt_apply, eucl3_norm_sq_lr]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val]
    have heq : lam 0 + s * (-200 * y 1) = lam 0 - w * s := by dsimp [w]; ring
    rw [heq]
    nlinarith [sq_nonneg (0 + s * (-200 * y 0))]
  have hsos : (lam 0) ^ 2 ≤ (1 + w ^ 2) * ((lam 0 - w * s) ^ 2 + s ^ 2) := by
    have hid : (1 + w ^ 2) * ((lam 0 - w * s) ^ 2 + s ^ 2) - (lam 0) ^ 2 =
        (w * lam 0 - (1 + w ^ 2) * s) ^ 2 := by ring
    nlinarith [sq_nonneg (w * lam 0 - (1 + w ^ 2) * s)]
  have hsq : ((1 / 801 : ℝ) * ‖lam‖) ^ 2 ≤
      ‖matrixCLM ceR26Problem.G.transpose lam +
        s • WithLp.toLp 2 ![-200 * y 1, -200 * y 0, (1 : ℝ)]‖ ^ 2 := by
    rw [mul_pow, eucl1_norm_sq_lr]
    have hnn : 0 ≤ (lam 0 - w * s) ^ 2 + s ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hw_sq hnn
    have h2 : (lam 0) ^ 2 ≤ 801 ^ 2 *
        ‖matrixCLM ceR26Problem.G.transpose lam +
          s • WithLp.toLp 2 ![-200 * y 1, -200 * y 0, (1 : ℝ)]‖ ^ 2 := by
      nlinarith
    nlinarith
  nlinarith [norm_nonneg lam, norm_nonneg (matrixCLM ceR26Problem.G.transpose lam +
    s • WithLp.toLp 2 ![-200 * y 1, -200 * y 0, (1 : ℝ)])]

/-- Penalty-threshold satisfaction `rhoThreshold 2 1 400 2 (1 / 801) ≤ 2 · 10¹²`. -/
theorem ceR26_rhoThreshold_le : rhoThreshold 2 1 400 2 (1 / 801) ≤ ceR26Rho := by
  rw [rhoThreshold_def, ceR26Rho]; norm_num

/-- Every iterate `(ceR26X k, ceR26Y k)` lies in `{0} × ceR26Sy`. -/
theorem ceR26_mem_compact (k : ℕ) : ceR26X k ∈ ({0} : Set _) ∧ ceR26Y k ∈ ceR26Sy :=
  ⟨rfl, ceR26_mem_Sy k⟩

/-- Uniform dual bound `‖ceR26Lam k‖ ≤ 200` across all `k`. -/
theorem ceR26_lam_bounded (k : ℕ) : ‖ceR26Lam k‖ ≤ 200 := by
  rw [eucl1_norm_lr]
  cases k with
  | zero => simp [ceR26Lam, ceR26State]; norm_num
  | succ k => exact (ceR26_inv_and_min (k + 1) (by omega)).2.2.2.2.1

/-- Manifold normal-cone boundedness `hNBar_mem` with `r = 2` at every iteration `k`. -/
theorem ceR26_hNBar_mem (k : ℕ) :
    -gradient ceR26Problem.h (ceR26Y k) - matrixCLM ceR26Problem.G.transpose (ceR26Lam (k + 1)) -
        (2 : ℝ) • (ceR26Y (k + 1) - ceR26Y k) ∈
      boundedNormalConeManifold ceR26H 2 (ceR26Y (k + 1)) := by
  have hopt := ceR26Problem.step5_firstOrder_opt ceR26Problem_isILADMMSeq k
  rw [ceR26_Y_normalCone (ceR26_mem_Sy (k + 1)).1] at hopt
  obtain ⟨s, hs⟩ := hopt
  rw [mem_boundedNormalConeManifold_iff]
  refine ⟨s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), ?_, ?_⟩
  · have hs2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hs
    rw [ceR26Problem_grad_h, ceR26_Gt_apply] at hs2
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val] at hs2
    have hs_eq : s = 1 - 2 * (ceR26Y (k + 1) 2 - ceR26Y k 2) := by linarith [hs2]
    have hk0 : |ceR26Y k 2| ≤ 1 / 1000 := by
      cases k with
      | zero => simp [ceR26Y, ceR26State, ceR26Y0]
      | succ k => exact (ceR26_inv_and_min (k + 1) (by omega)).2.2.2.1
    have hk1 : |ceR26Y (k + 1) 2| ≤ 1 / 1000 :=
      (ceR26_inv_and_min (k + 1) (by omega)).2.2.2.1
    have h0 := abs_le.1 hk0; have h1 := abs_le.1 hk1
    rw [norm_smul, PiLp.norm_single, Real.norm_of_nonneg zero_le_one, mul_one, Real.norm_eq_abs,
      hs_eq, abs_le]
    constructor <;> linarith
  · rw [← hs]
    apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left, (hasFDerivAt_ceR26H (ceR26Y (k + 1))).fderiv,
      ceR26HCLM, ContinuousLinearMap.smulRight_apply, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_right]
    simp [inner_smul_left, mul_comm]

private noncomputable def ceR26PdProdEquiv : PrimalDualSpace 1 3 1 ≃L[ℝ]
    (EuclideanSpace ℝ (Fin 1) × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1))) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1)) _).trans
    ((ContinuousLinearEquiv.refl ℝ _).prodCongr (WithLp.prodContinuousLinearEquiv 2 ℝ _ _))

private noncomputable def ceR26PdYCLM : PrimalDualSpace 1 3 1 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) _).comp
      ceR26PdProdEquiv.toContinuousLinearMap)

private noncomputable def ceR26LyapZCLM : LyapunovSpace 1 3 1 →L[ℝ] PrimalDualSpace 1 3 1 :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PrimalDualSpace 1 3 1)
      (WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ))).toContinuousLinearMap

private noncomputable def ceR26LyapTailCLM :
    LyapunovSpace 1 3 1 →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PrimalDualSpace 1 3 1)
      (WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ))).toContinuousLinearMap

private noncomputable def ceR26LyapYBarCLM :
    LyapunovSpace 1 3 1 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3))
      ℝ).toContinuousLinearMap.comp ceR26LyapTailCLM)

private noncomputable def ceR26LyapGammaCLM : LyapunovSpace 1 3 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3))
      ℝ).toContinuousLinearMap.comp ceR26LyapTailCLM)

private noncomputable def ceR26LyapDiffCLM :
    LyapunovSpace 1 3 1 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ceR26PdYCLM.comp ceR26LyapZCLM - ceR26LyapYBarCLM

private noncomputable def ceR26LyapQuad (w : LyapunovSpace 1 3 1) : ℝ :=
  lyapGamma w / 2 * ‖pdY (lyapZ w) - lyapYBar w‖ ^ 2

private noncomputable def ceR26LyapQuadGrad
    (u : LyapunovSpace 1 3 1) : LyapunovSpace 1 3 1 :=
  lyapMk (pdMk 0 (lyapGamma u • (pdY (lyapZ u) - lyapYBar u)) 0)
    (-(lyapGamma u • (pdY (lyapZ u) - lyapYBar u))) (‖pdY (lyapZ u) - lyapYBar u‖ ^ 2 / 2)

private lemma ceR26LyapQuad_eq :
    ceR26LyapQuad = fun w ↦ (1 / 2 : ℝ) * ceR26LyapGammaCLM w * ‖ceR26LyapDiffCLM w‖ ^ 2 := by
  ext w; change lyapGamma w / 2 * ‖pdY (lyapZ w) - lyapYBar w‖ ^ 2 =
    1 / 2 * lyapGamma w * ‖pdY (lyapZ w) - lyapYBar w‖ ^ 2; ring

private lemma contDiff_ceR26LyapQuad : ContDiff ℝ 1 ceR26LyapQuad := by
  rw [ceR26LyapQuad_eq]
  exact (contDiff_const.mul ceR26LyapGammaCLM.contDiff).mul
    (ceR26LyapDiffCLM.contDiff.norm_sq ℝ)

private lemma hasFDerivAt_ceR26LyapQuad (u : LyapunovSpace 1 3 1) :
    HasFDerivAt ceR26LyapQuad (innerSL ℝ (ceR26LyapQuadGrad u)) u := by
  rw [ceR26LyapQuad_eq]
  have h1 := ceR26LyapGammaCLM.hasFDerivAt (x := u) |>.const_mul (1 / 2 : ℝ)
  have h2 :=
    (hasStrictFDerivAt_norm_sq (ceR26LyapDiffCLM u)).hasFDerivAt.comp u ceR26LyapDiffCLM.hasFDerivAt
  refine (h1.mul h2).congr_fderiv ?_; ext dw
  have hD : ∀ w : LyapunovSpace 1 3 1, ceR26LyapDiffCLM w = pdY (lyapZ w) - lyapYBar w :=
    fun _ ↦ rfl
  have hG : ∀ w : LyapunovSpace 1 3 1, ceR26LyapGammaCLM w = lyapGamma w := fun _ ↦ rfl
  conv_rhs => rw [← lyapMk_eta dw, ← pdMk_eta (lyapZ dw)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, hD, hG, ceR26LyapQuadGrad,
    inner_lyapMk, inner_pdMk, inner_zero_left, zero_add, add_zero]
  rw [inner_sub_right, inner_smul_left, inner_neg_left, inner_smul_left, conj_trivial]; ring

private lemma ceR26_lyap_subdiff_z {u q : LyapunovSpace 1 3 1}
    (hq : q ∈ VariationalAnalysis.innerLimitingSubdiff (ceR26Problem.lyapunovFun ceR26Rho) u) :
    lyapZ q - lyapZ (ceR26LyapQuadGrad u) ∈
      VariationalAnalysis.innerLimitingSubdiff (ceR26Problem.augLag ceR26Rho) (lyapZ u) := by
  have hfun : ceR26Problem.lyapunovFun ceR26Rho =
      fun w : LyapunovSpace 1 3 1 ↦
        ceR26Problem.augLag ceR26Rho w.fst + (ceR26LyapQuad w : EReal) := by
    ext w; rw [ConstrainedOptProblem.lyapunovFun_def]; rfl
  have hinl : ∀ w : LyapunovSpace 1 3 1,
      (innerSL ℝ w).comp (((WithLp.prodContinuousLinearEquiv 2 ℝ (PrimalDualSpace 1 3 1)
        (WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ))).symm :
          (PrimalDualSpace 1 3 1 × WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ)) →L[ℝ]
            LyapunovSpace 1 3 1).comp
        (ContinuousLinearMap.inl ℝ (PrimalDualSpace 1 3 1) _)) = innerSL ℝ (lyapZ w) := fun w ↦ by
    ext dz; change ⟪w, lyapMk dz 0 0⟫ = ⟪lyapZ w, dz⟫
    rw [← lyapMk_eta w, inner_lyapMk, lyapZ_lyapMk]; simp
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, hfun,
    VariationalAnalysis.mem_limitingSubdiff_withLp_fst_add_coe_iff
      contDiff_ceR26LyapQuad.contDiffAt,
    (hasFDerivAt_ceR26LyapQuad u).fderiv, ← map_sub, hinl (q - ceR26LyapQuadGrad u),
    ← VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hq
  have hsub : lyapZ (q - ceR26LyapQuadGrad u) = lyapZ q - lyapZ (ceR26LyapQuadGrad u) := rfl
  have hfst : u.fst = lyapZ u := rfl
  rw [hsub, hfst] at hq
  exact hq.1

/-- Counterexample to eq. (35) (`rate`, `revision1.tex:904–906`) when `L_ψ` is decoupled from
Remark 1's formula `psiLipConst`: here `∇_x ψ_ρ = 0` allows `L_ψ = 1` (and `MF = ρ⁻¹`), so at
`k = 1`, `P₂ - P₁ ≥ -0.8`, whereas every `p ∈ ∂P(u₂)` satisfies `‖p‖² ≥ 3249`, giving
`-(ubarGamma 1 2 / (4 * (2 c + θMax + D_S)²)) ‖p‖² < P₂ - P₁` with `c = subdiffBoundConst`. -/
theorem counterexample_eq26_rate :
    ∀ p ∈ VariationalAnalysis.innerLimitingSubdiff (ceR26Problem.lyapunovFun ceR26Rho)
        (lyapMk (pdMk (ceR26X 2) (ceR26Y 2) (ceR26Lam 2)) (ceR26Y 1) (2 / 4)),
      -(ubarGamma 1 2 /
          (4 * (2 * ceR26Problem.subdiffBoundConst 1 1 1 ceR26Rho ceR26Rho⁻¹ 1 2 + 2 + 8) ^ 2)) *
          ‖p‖ ^ 2 <
        ceR26Problem.lyapunovReal ceR26Rho (ceR26X 2) (ceR26Y 2) (ceR26Lam 2) (ceR26Y 1) (2 / 4) -
          ceR26Problem.lyapunovReal ceR26Rho (ceR26X 1) (ceR26Y 1) (ceR26Lam 1) (ceR26Y 0)
            (2 / 4) := by
  intro p hp
  have hinv2 := ceR26_inv_and_min 2 (by omega)
  set a2 : ℝ := ceR26Y 2 0
  set b2 : ℝ := ceR26Y 2 1
  set c2 : ℝ := ceR26Y 2 2
  have ha2_abs : |a2| ≤ 1 / 400 := hinv2.2.1
  have hc2_abs : |c2| ≤ 1 / 1000 := hinv2.2.2.2.1
  have hb2_abs : |b2| ≤ 1 / 500 := by
    have hmin2 := ceR26_step5_min_full 1
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ceR26Problem.Y :=
      (ceR26_mem_Y_iff _).2 (by simp)
    have hle0 : ceR26Step5Obj (ceR26Y 1) (ceR26Lam 1) (ceR26Y 2) ≤
        ceR26Step5Obj (ceR26Y 1) (ceR26Lam 1) 0 := hmin2 h0_mem
    have hdiff := ceR26_step5_obj_diff (ceR26Y 1) (ceR26Y 2) (ceR26Lam 1)
    change ceR26Step5Obj (ceR26Y 1) (ceR26Lam 1) (ceR26Y 2) -
        ceR26Step5Obj (ceR26Y 1) (ceR26Lam 1) 0 =
      ((b2 ^ 2 + (1 / 2 - ceR26Y 1 1) * b2) + (c2 ^ 2 - (2 * ceR26Y 1 2 + 1) * c2) +
        ((ceR26Rho / 2 + 1) * a2 ^ 2 + (ceR26Lam 1 0 - 2 * ceR26Y 1 0) * a2)) at hdiff
    have hy1_vals : ceR26Y 1 0 = 0 ∧ ceR26Y 1 1 = 1 / 2 ∧
        ceR26Y 1 2 = 0 ∧ ceR26Lam 1 0 = 100 :=
      ⟨by simp [ceR26Y, ceR26State, ceR26Y1], by simp [ceR26Y, ceR26State, ceR26Y1],
        by simp [ceR26Y, ceR26State, ceR26Y1], by simp [ceR26Lam, ceR26State]⟩
    rw [hy1_vals.1, hy1_vals.2.1, hy1_vals.2.2.1, hy1_vals.2.2.2] at hdiff
    have hc2_800 : |c2| ≤ 800 * |a2| := by
      have hc2_eq : c2 = 200 * a2 * b2 := (ceR26_mem_Y_iff _).1 hinv2.1.1
      have hb2_le : |b2| ≤ 3 / 4 := hinv2.2.2.1
      rw [hc2_eq, mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 200)]
      have hmul := mul_le_mul_of_nonneg_left hb2_le (by positivity : (0 : ℝ) ≤ 200 * |a2|)
      linarith [abs_nonneg a2]
    have hlin : -(100 * |a2| + |c2|) ≤ 100 * a2 - c2 := by
      have h1 := neg_abs_le (100 * a2); have h2 := neg_abs_le (-c2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)] at h1; rw [abs_neg] at h2
      linarith
    have ha2_tiny : |a2| ≤ 1 / 500000000 := by
      have hsq : 10 ^ 12 * a2 ^ 2 ≤ 900 * |a2| := by
        have h1 : (ceR26Rho / 2 + 1) * a2 ^ 2 + 100 * a2 + (b2 ^ 2 + (c2 ^ 2 - c2)) ≤ 0 := by
          linarith
        rw [ceR26Rho] at h1
        have han : 0 ≤ a2 ^ 2 := sq_nonneg a2
        have hbn : 0 ≤ b2 ^ 2 := sq_nonneg b2
        have hcn : 0 ≤ c2 ^ 2 := sq_nonneg c2
        linarith
      by_contra hgt; push Not at hgt
      rw [← sq_abs] at hsq
      have hmul : (1 / 500000000 : ℝ) * |a2| < |a2| ^ 2 := by
        rw [sq]; exact mul_lt_mul_of_pos_right hgt (by linarith)
      have hmul2 : 2000 * |a2| < 10 ^ 12 * |a2| ^ 2 := by
        linarith [mul_lt_mul_of_pos_left hmul (by norm_num : (0 : ℝ) < 10 ^ 12)]
      linarith [abs_nonneg a2]
    have hsq_b2 : b2 ^ 2 ≤ (1 / 500 : ℝ) ^ 2 := by
      have h1 : (ceR26Rho / 2 + 1) * a2 ^ 2 + 100 * a2 + (b2 ^ 2 + (c2 ^ 2 - c2)) ≤ 0 := by
        linarith
      have ha_nn : 0 ≤ (ceR26Rho / 2 + 1) * a2 ^ 2 := by rw [ceR26Rho]; positivity
      have hc_nn : 0 ≤ c2 ^ 2 := sq_nonneg c2
      linarith
    exact abs_le.2 (abs_le_of_sq_le_sq' hsq_b2 (by norm_num))
  have hP1 : ceR26Problem.lyapunovReal ceR26Rho (ceR26X 1) (ceR26Y 1) (ceR26Lam 1) (ceR26Y 0)
      (2 / 4) = 3 / 4 := by
    rw [ConstrainedOptProblem.lyapunovReal_def, ConstrainedOptProblem.augLagReal_def,
      ConstrainedOptProblem.psiRho_def, ConstrainedOptProblem.residual_def]
    have hnorm : ‖ceR26Y 1 - ceR26Y 0‖ ^ 2 = 1 := by
      rw [eucl3_norm_sq_lr]; simp [ceR26Y, ceR26State, ceR26Y0, ceR26Y1]; norm_num
    have hres : ceR26Problem.F (ceR26X 1) + matrixCLM ceR26Problem.G (ceR26Y 1) = 0 := by
      rw [ceR26_G_apply]; simp [ceR26Problem, ceR26Y, ceR26State, ceR26Y1]
    rw [hnorm, hres]
    simp only [ceR26Problem, ceR26X, ceR26Y, ceR26State, ceR26Y1, EReal.toReal_zero,
      inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, zero_add,
      Fin.isValue, Matrix.cons_val]
    norm_num
  have hlam2_bd : |ceR26Lam 2 0| ≤ 1 := by
    have hopt := ceR26Problem.step5_firstOrder_opt ceR26Problem_isILADMMSeq 1
    rw [ceR26_Y_normalCone hinv2.1.1] at hopt
    obtain ⟨s, hs⟩ := hopt
    rw [show (1 + 1 : ℕ) = 2 from rfl] at hs
    have hs0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hs
    have hs2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hs
    rw [ceR26Problem_grad_h, ceR26_Gt_apply] at hs0 hs2
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val, neg_zero, zero_sub] at hs0 hs2
    have hc10 : ceR26Y 1 2 = 0 := by simp [ceR26Y, ceR26State, ceR26Y1]
    have ha10 : ceR26Y 1 0 = 0 := by simp [ceR26Y, ceR26State, ceR26Y1]
    have hs_eq : s = 1 - 2 * c2 := by
      dsimp only [c2]; rw [hc10] at hs2; linarith [hs2]
    have hs_abs : |s| ≤ 2 := by
      have hc := abs_le.1 hc2_abs; rw [hs_eq, abs_le]; constructor <;> linarith
    have hlam_eq : ceR26Lam 2 0 = 200 * b2 * s - 2 * a2 := by
      dsimp only [a2, b2]; rw [ha10] at hs0; linarith [hs0]
    have hbs : |200 * b2 * s| ≤ 4 / 5 := by
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 200), abs_mul]
      have hbs_le : |b2| * |s| ≤ (1 / 500) * 2 :=
        mul_le_mul hb2_abs hs_abs (abs_nonneg s) (by norm_num)
      linarith
    have htri := abs_sub (200 * b2 * s) (2 * a2)
    have ha2' : |2 * a2| ≤ 1 / 200 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    rw [hlam_eq]; linarith
  have hP2_lb : -(1 / 20 : ℝ) ≤
      ceR26Problem.lyapunovReal ceR26Rho (ceR26X 2) (ceR26Y 2) (ceR26Lam 2) (ceR26Y 1) (2 / 4) := by
    rw [ConstrainedOptProblem.lyapunovReal_def, ConstrainedOptProblem.augLagReal_def,
      ConstrainedOptProblem.psiRho_def, ConstrainedOptProblem.residual_def]
    have hres : ceR26Problem.F (ceR26X 2) + matrixCLM ceR26Problem.G (ceR26Y 2) =
        a2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      rw [ceR26_G_apply]; simp [ceR26Problem, a2]
    rw [hres, inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
      norm_smul, PiLp.norm_single, Real.norm_of_nonneg zero_le_one, mul_one, Real.norm_eq_abs,
      sq_abs]
    simp only [ceR26Problem, ceR26X, EReal.toReal_zero, zero_add]
    have hq1 : 0 ≤ 1 / 2 * (b2 + 1 / 2) ^ 2 := by positivity
    have hq2 : 0 ≤ ceR26Rho / 2 * a2 ^ 2 := by rw [ceR26Rho]; positivity
    have hq3 : 0 ≤ 2 / 4 / 2 * ‖ceR26Y 2 - ceR26Y 1‖ ^ 2 := by positivity
    have hcross : -(1 / 400 : ℝ) ≤ ceR26Lam 2 0 * a2 := by
      have h1 := neg_abs_le (ceR26Lam 2 0 * a2)
      rw [abs_mul] at h1
      have hmul := mul_le_mul hlam2_bd ha2_abs (abs_nonneg a2) (by norm_num)
      linarith
    have hc2_le : c2 ≤ 1 / 1000 := (abs_le.1 hc2_abs).2
    dsimp only [b2, c2] at hq1 hc2_le
    rw [mul_comm a2 (ceR26Lam 2 0)]
    linarith only [hq1, hq2, hq3, hcross, hc2_le]
  have hP_diff : ceR26Problem.lyapunovReal ceR26Rho (ceR26X 2) (ceR26Y 2) (ceR26Lam 2) (ceR26Y 1)
      (2 / 4) -
      ceR26Problem.lyapunovReal ceR26Rho (ceR26X 1) (ceR26Y 1) (ceR26Lam 1) (ceR26Y 0) (2 / 4) ≥
      -(4 / 5 : ℝ) := by linarith
  have hp_sq : (3249 : ℝ) ≤ ‖p‖ ^ 2 := by
    have hv := ceR26_lyap_subdiff_z hp
    rw [← pdMk_eta (lyapZ p - lyapZ (ceR26LyapQuadGrad
      (lyapMk (pdMk (ceR26X 2) (ceR26Y 2) (ceR26Lam 2)) (ceR26Y 1) (2 / 4))))] at hv
    have hh_c1 : ContDiffAt ℝ 1 ceR26Problem.h (ceR26Y 2) := by
      have hp1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) :=
        (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1).contDiff
      have hp2 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) :=
        (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2).contDiff
      exact ((contDiff_const.mul ((hp1.add contDiff_const).pow 2)).sub hp2).contDiffAt
    have haug := (ceR26Problem.mem_innerLimitingSubdiff_augLag_iff ceR26Rho
      (by simp [Convex.mem_effectiveDomain_iff, ceR26Problem]) hinv2.1.1
      contDiff_const.contDiffAt hh_c1 contDiff_const.contDiffAt).1 hv
    have hnormal := haug.2.1
    rw [ceR26_Y_normalCone hinv2.1.1] at hnormal
    obtain ⟨s, hs⟩ := hnormal
    have hs0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hs
    have hs2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hs
    have hgradY : ceR26Problem.gradYPsiRho ceR26Rho (ceR26X 2) (ceR26Y 2) (ceR26Lam 2) =
        WithLp.toLp 2 ![ceR26Lam 2 0 + ceR26Rho * a2, (0 : ℝ), 0] := by
      rw [ConstrainedOptProblem.gradYPsiRho_def, ConstrainedOptProblem.residual_def,
        ceR26_G_apply]
      have hF0 : ceR26Problem.F (ceR26X 2) = 0 := rfl
      rw [hF0, zero_add, ceR26_Gt_apply]
      ext i; fin_cases i <;> simp [a2]
    have hquadY : pdY (lyapZ (ceR26LyapQuadGrad
        (lyapMk (pdMk (ceR26X 2) (ceR26Y 2) (ceR26Lam 2)) (ceR26Y 1) (2 / 4)))) =
        (2 / 4 : ℝ) • (ceR26Y 2 - ceR26Y 1) := by
      simp [ceR26LyapQuadGrad]
    rw [pdY_sub, hquadY, ceR26Problem_grad_h, hgradY] at hs0 hs2
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val] at hs0 hs2
    have hy1_vals : ceR26Y 1 0 = 0 ∧ ceR26Y 1 2 = 0 :=
      ⟨by simp [ceR26Y, ceR26State, ceR26Y1], by simp [ceR26Y, ceR26State, ceR26Y1]⟩
    have hstep6 := ceR26_step6_dual 1
    have hlam2_eq : ceR26Lam 2 0 = 100 + ceR26Rho * a2 := by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hstep6
      rw [ConstrainedOptProblem.residual_def, ceR26_G_apply] at h0
      dsimp only [ceR26Problem] at h0
      have hl1 : ceR26Lam 1 0 = 100 := by simp [ceR26Lam, ceR26State]
      simp only [zero_add, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true,
        mul_one, smul_eq_mul, hl1] at h0
      exact h0
    have hrho_a2 : ceR26Lam 2 0 + ceR26Rho * a2 = 2 * ceR26Lam 2 0 - 100 := by linarith
    have hq0 : pdY (lyapZ p) 0 = 2 * ceR26Lam 2 0 - 100 + (2 / 4) * a2 - 200 * b2 * s := by
      dsimp only [a2, b2] at hs0; rw [hy1_vals.1, hrho_a2] at hs0; linarith [hs0]
    have hq2 : pdY (lyapZ p) 2 = s - 1 + (2 / 4) * c2 := by
      dsimp only [c2]; rw [hy1_vals.2] at hs2; linarith [hs2]
    have hp_ge_q : (pdY (lyapZ p) 0) ^ 2 + (pdY (lyapZ p) 2) ^ 2 ≤ ‖p‖ ^ 2 := by
      have h1 : (pdY (lyapZ p) 0) ^ 2 + (pdY (lyapZ p) 2) ^ 2 ≤ ‖pdY (lyapZ p)‖ ^ 2 := by
        rw [eucl3_norm_sq_lr]; nlinarith [sq_nonneg (pdY (lyapZ p) 1)]
      have h2 : ‖pdY (lyapZ p)‖ ^ 2 ≤ ‖lyapZ p‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (pdY (lyapZ p)), norm_nonneg (lyapZ p)])
          (norm_pdY_le (lyapZ p))
      have h3 : ‖lyapZ p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        conv_rhs => rw [← lyapMk_eta p, norm_lyapMk_sq]
        linarith only [sq_nonneg ‖lyapYBar p‖, sq_nonneg ‖lyapGamma p‖]
      linarith
    by_cases hs100 : |s| ≤ 100
    · have hbs_bd : |200 * b2 * s| ≤ 40 := by
        rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 200), abs_mul]
        have hmul := mul_le_mul hb2_abs hs100 (abs_nonneg s) (by norm_num)
        linarith
      have hl_b := abs_le.1 hlam2_bd
      have ha_b := abs_le.1 ha2_abs
      have hbs_b := abs_le.1 hbs_bd
      have hq0_le : pdY (lyapZ p) 0 ≤ -57 := by rw [hq0]; linarith
      have hsq0 : (57 : ℝ) ^ 2 ≤ (pdY (lyapZ p) 0) ^ 2 := by nlinarith only [hq0_le]
      linarith only [hp_ge_q, hsq0, sq_nonneg (pdY (lyapZ p) 2)]
    · push Not at hs100
      have hc_b := abs_le.1 hc2_abs
      have hs_ne : s ≠ 0 := by intro h0; rw [h0, abs_zero] at hs100; linarith
      rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
      · have hs_lt : s < -100 := by
          rw [abs_of_neg hs_neg] at hs100; linarith
        have hq2_le : pdY (lyapZ p) 2 ≤ -98 := by rw [hq2]; linarith
        have hsq2 : (98 : ℝ) ^ 2 ≤ (pdY (lyapZ p) 2) ^ 2 := by nlinarith only [hq2_le]
        linarith only [hp_ge_q, hsq2, sq_nonneg (pdY (lyapZ p) 0)]
      · have hs_gt : 100 < s := by
          rw [abs_of_pos hs_pos] at hs100; exact hs100
        have hq2_ge : 98 ≤ pdY (lyapZ p) 2 := by rw [hq2]; linarith
        have hsq2 : (98 : ℝ) ^ 2 ≤ (pdY (lyapZ p) 2) ^ 2 := by nlinarith only [hq2_ge]
        linarith only [hp_ge_q, hsq2, sq_nonneg (pdY (lyapZ p) 0)]
  have hnormG : ‖matrixCLM ceR26Problem.G‖ = 1 :=
    norm_matrixCLM_row_e0_lr ceR26Problem.G ceR26_G_apply
  have hc_le : ceR26Problem.subdiffBoundConst 1 1 1 ceR26Rho ceR26Rho⁻¹ 1 2 ≤ 8 := by
    rw [ConstrainedOptProblem.subdiffBoundConst_def, hnormG, ceR26Rho]
    norm_num
  have hc_pos : 0 ≤ ceR26Problem.subdiffBoundConst 1 1 1 ceR26Rho ceR26Rho⁻¹ 1 2 := by
    rw [ConstrainedOptProblem.subdiffBoundConst_def, hnormG, ceR26Rho]; positivity
  have hden_le :
      4 * (2 * ceR26Problem.subdiffBoundConst 1 1 1 ceR26Rho ceR26Rho⁻¹ 1 2 + 2 + 8) ^ 2 ≤
        2704 := by
    nlinarith only [hc_le, hc_pos]
  have hubar : ubarGamma 1 2 = 2 := by rw [ubarGamma_def]; norm_num
  have hconst_ge : 2 / 2704 ≤
      ubarGamma 1 2 /
        (4 * (2 * ceR26Problem.subdiffBoundConst 1 1 1 ceR26Rho ceR26Rho⁻¹ 1 2 + 2 + 8) ^ 2) := by
    rw [hubar]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
  have hprod : 2 / 2704 * 3249 ≤
      ubarGamma 1 2 /
          (4 * (2 * ceR26Problem.subdiffBoundConst 1 1 1 ceR26Rho ceR26Rho⁻¹ 1 2 + 2 + 8) ^ 2) *
        ‖p‖ ^ 2 :=
    mul_le_mul hconst_ge hp_sq (by norm_num) (by positivity)
  linarith

end CounterexampleEq26

end

end Papers.arxiv_2503_01060
