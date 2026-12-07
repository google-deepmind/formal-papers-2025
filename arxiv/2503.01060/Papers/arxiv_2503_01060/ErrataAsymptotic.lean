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

public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2503_01060.Defs
public import Papers.arxiv_2503_01060.SmoothMajorization

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Counterexamples: KKT Necessity and Asymptotic Convergence (`arXiv:2503.01060v1`)

Compiling counterexamples for the verified source discrepancies in the smoothness remarks, KKT
necessity, and asymptotic convergence sections of `arXiv:2503.01060v1`:

1. **`ce0Problem` (Erratum 0 — omitted constraint qualification / surjectivity for KKT
   necessity)**: `f(x) = x₀`, `g = 0`, `h = 0`, `F(x) = x₀²`, `G = 0`, `Y = ℝ`. Every standing
   assumption holds at `(0, 0)`, including `IsMinOn`, `IsLocalMinOn`, and `SatisfiesCQ`, yet
   `¬ ce0Problem.IsKKTPoint 0 0`.
2. **`ceRProblem` (Erratum R1/R2 — nonconvex compact `Sx`, `Sy` in Remark 1 and Remark 2)**:
   `f = 0`, `g = δ_{ceRS}`, `h(y) = 3 y₀² - 2 y₀³`, `F(x) = (x₀ + 99 (3 x₀² - 2 x₀³)) e₀`,
   `G = [1]`, `Y = ℝ` on the compact nonconvex set `ceRS = {0, e₀}`. All standing assumptions
   hold (`g` is proper, lower semicontinuous, and prox-bounded, the feasible set is nonempty,
   and the optimal value is finite), `SatisfiesSmoothAssump` holds with `L_f = L_h = L_F = 1/10`,
   `M_F = 1`, `M_w = 102`, yet Remark 1's `psiLipConst` fails and Remark 2's bounds `θ ≤ 2 L_h`
   and `β ≤ 2 L_ψ` fail.
3. **`ce1Problem` (Erratum 1 — unguarded Hausdorff-distance dual step & Lyapunov decrease)**:
   `f = g = h = 0`, `F(x) = x`, `G = 1`, `Y = {0}`. Every standing assumption and the penalty
   threshold hold, the iterates converge to `0`, yet the unguarded dual-step bound and Lyapunov
   decrease fail.
4. **`ce2Problem` (Erratum 2 — missing continuity of `g` at limit points)**:
   `f(x) = (1/2)‖x‖²`, `g(x) = x` (`x ≤ 0`) and `1` (`x > 0`), `h = 0`, `F = 0`, `G = 1`, `Y = ℝ`.
   The function `g` is lower semicontinuous and prox-bounded, all standing assumptions hold,
   `(ce2X k, ce2Y k, ce2Lam k) → (0, 0, 0)`, yet `¬ ce2Problem.IsKKTPoint 0 0`.

## Main declarations

- **Erratum 0**: `ce0Problem`, `ce0Problem_isFeasible_zero`, `ce0Problem_Y_nonempty`,
  `ce0Problem_Y_closed`, `ce0Problem_contDiff_f`, `ce0Problem_contDiff_h`,
  `ce0Problem_contDiff_F`, `ce0Problem_g_lowerSemicontinuous`, `ce0Problem_g_proxBounded`,
  `ce0Problem_isMinOn`, `ce0Problem_isLocalMinOn`, `ce0Problem_satisfiesCQ`,
  `counterexample_lemma1_kkt`.
- **Erratum R1/R2**: `ceRProblem`, `ceRS`, `ceRProblem_compact`,
  `ceRProblem_g_lowerSemicontinuous`, `ceRProblem_g_proxBounded`,
  `ceRProblem_feasible_nonempty`, `ceRProblem_optVal_bddBelow`,
  `ceRProblem_satisfiesSmoothAssump`, `ceRProblem_fderiv_F_bound`, `ceRProblem_mw_bound`,
  `counterexample_remark1_psiLipConst`, `counterexample_remark2_theta_bound`,
  `counterexample_remark2_beta_bound`.
- **Erratum 1**: `ce1Problem`, `ce1X`, `ce1Y`, `ce1Lam`, `ce1Problem_isILADMMSeq`,
  `ce1X_mem_closedBall`, `ce1_tendsto_zero`, `ce1_bounded`, `ce1Problem_satisfiesSmoothAssump`,
  `ce1Problem_hasLipschitzNormalCone`, `ce1_rhoThreshold_le`,
  `counterexample_lemma5_lambda_bound`, `counterexample_lemma6_decrease`.
- **Erratum 2**: `ce2Problem`, `ce2X`, `ce2Y`, `ce2Lam`, `ce2Problem_g_lowerSemicontinuous`,
  `ce2Problem_g_proxBounded`, `ce2Problem_g_isHighOrderProxBounded`, `ce2Problem_isILADMMSeq`,
  `ce2Problem_satisfiesSmoothAssump`, `ce2Problem_hasLipschitzNormalCone`,
  `ce2Problem_hasUniformTransversality`, `ce2_rhoThreshold_le`, `ce2_mem_closedBall`,
  `ce2_tendsto_zero`, `ce2Problem_limitingSubdiff_zero_ge_one`,
  `counterexample_theorem1_lsc_noncontinuous`.

## Source correspondence

Corresponds to Remark 1, Remark 2 (`bounds_beta_theta`), Lemma 1 (`lemma_KKT`), Lemma 5
(`lambda_bound`), Lemma 6 (`decrease`), and Theorem 1 (`unused_lemma`) of `arXiv:2503.01060v1`
(`revision1.tex`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_01060

open Filter Set
open scoped RealInnerProductSpace Topology

public section

/-! ### Private Linear-Algebra and Calculus Helpers -/

private lemma matrixCLM_one_one_smul (c : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    matrixCLM !![c] y = c • y := by
  ext i
  fin_cases i
  simp [matrixCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]

private lemma matrix_one_one_transpose (c : ℝ) : (!![c]).transpose = !![c] := by
  ext i j
  fin_cases i; fin_cases j
  rfl

private lemma minSingularValue_one_one :
    (!![(1 : ℝ)]).transpose.minSingularValue = 1 := by
  rw [matrix_one_one_transpose, Matrix.minSingularValue_def, Fintype.card_fin]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by
    simp [finrank_euclideanSpace]
  have hunit : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  have hsing := (!![(1 : ℝ)]).toEuclideanLin.singularValues_eq_single_of_finrank_eq_one hfin hunit
  have h0 : (!![(1 : ℝ)]).toEuclideanLin.singularValues 0 =
      ‖(!![(1 : ℝ)]).toEuclideanLin (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ := by
    rw [hsing, Finsupp.single_eq_same]
  have happ : (!![(1 : ℝ)]).toEuclideanLin (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    simpa [matrixCLM_apply] using matrixCLM_one_one_smul 1 (EuclideanSpace.single 0 1)
  simpa [happ, hunit] using h0

private lemma gradient_const_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) :
    gradient (fun _ : E ↦ (0 : ℝ)) x = 0 := by
  have h : HasGradientAt (fun _ : E ↦ (0 : ℝ)) (0 : E) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const (0 : ℝ) x
  exact h.gradient

private lemma gradient_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) :
    gradient (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := by
  have h : HasGradientAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
    convert hsq using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  exact h.gradient

private lemma fderiv_const_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) :
    fderiv ℝ (fun _ : E ↦ (0 : F)) x = 0 :=
  (hasFDerivAt_const (0 : F) x).fderiv

private lemma eucl1_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i
  fin_cases i
  exact h

private lemma eucl1_norm (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private lemma eucl1_norm_sq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [eucl1_norm, sq_abs]

private lemma eucl1_inner (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫ = x 0 * y 0 := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

private lemma zero_mem_innerLimitingSubdiff_of_isLocalMin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} {x : H} (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤)
    (hmin : IsLocalMin φ x) :
    (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff φ x := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
  exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin hbot htop hmin

private lemma hasLipschitzNormalCone_univ {p : ℕ} :
    HasLipschitzNormalCone (Set.univ : Set (EuclideanSpace ℝ (Fin p)))
      (boundedNormalConeBall Set.univ 1) 1 := by
  have hball : ∀ y : EuclideanSpace ℝ (Fin p),
      boundedNormalConeBall Set.univ 1 y = {0} := by
    intro y
    ext v
    simp only [mem_boundedNormalConeBall_iff,
      VariationalAnalysis.innerLimitingNormalCone_univ, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
  rw [hasLipschitzNormalCone_iff]
  refine ⟨one_pos, fun y _ ↦ ?_, fun y _ y' _ ↦ ?_⟩
  · rw [hball y]
    refine ⟨⟨0, rfl⟩, Bornology.isBounded_singleton, ?_⟩
    simp [VariationalAnalysis.innerLimitingNormalCone_univ]
  · rw [hball y, hball y', Metric.hausdorffDist_self_zero]
    positivity

private lemma hasUniformTransversality_univ_one_one {n : ℕ}
    (P : ConstrainedOptProblem n 1 1) (hG : P.G = !![(1 : ℝ)]) (hY : P.Y = Set.univ)
    (Sy : Set (EuclideanSpace ℝ (Fin 1))) :
    P.HasUniformTransversality Sy 1 := by
  rw [ConstrainedOptProblem.hasUniformTransversality_iff]
  refine ⟨one_pos, fun y _ lam v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  rw [hY, VariationalAnalysis.innerLimitingNormalCone_univ] at hv₁ hv₂
  rw [Set.mem_singleton_iff] at hv₁ hv₂
  subst hv₁ hv₂
  rw [hG, matrix_one_one_transpose, matrixCLM_one_one_smul]
  simp

/-! ### Erratum 0: Counterexample to Unqualified KKT Necessity (`lemma_KKT`) -/

section Counterexample0

/-- One-dimensional constrained problem with `f(x) = x₀`, `g = 0`, `h = 0`, `F(x) = x₀²`,
`G = [0]`, and `Y = ℝ`. Every standing assumption including `SatisfiesCQ` holds at `(0, 0)`,
while the combined constraint Jacobian vanishes at `(0, 0)`. -/
noncomputable def ce0Problem : ConstrainedOptProblem 1 1 1 where
  f := fun x ↦ x 0
  g := fun _ ↦ (0 : EReal)
  h := fun _ ↦ 0
  F := fun x ↦ WithLp.toLp 2 ![(x 0) ^ 2]
  G := !![(0 : ℝ)]
  Y := Set.univ

private lemma ce0Problem_F_eq :
    ce0Problem.F = fun x ↦ ((x 0) ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext x i
  fin_cases i
  simp [ce0Problem]

private lemma ce0Problem_fderiv_F_zero : fderiv ℝ ce0Problem.F 0 = 0 := by
  rw [ce0Problem_F_eq]
  have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
    convert hproj.pow 2 using 1
    simp
  simpa using (hsq.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).fderiv

private lemma ce0Problem_grad_f_zero :
    gradient ce0Problem.f 0 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  have h : HasGradientAt ce0Problem.f (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfd : HasFDerivAt ce0Problem.f
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
    convert hfd using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply, eucl1_inner]
  exact h.gradient

/-- The origin `(0, 0)` is feasible for `ce0Problem`. -/
theorem ce0Problem_isFeasible_zero : ce0Problem.IsFeasible 0 0 := by
  rw [ConstrainedOptProblem.isFeasible_iff]
  refine ⟨by simp [Convex.mem_effectiveDomain_iff, ce0Problem], trivial, ?_⟩
  rw [ConstrainedOptProblem.residual_def]
  apply eucl1_ext
  simp [ce0Problem]

/-- The second-block constraint set `ce0Problem.Y` is nonempty. -/
theorem ce0Problem_Y_nonempty : ce0Problem.Y.Nonempty := ⟨0, trivial⟩

/-- The second-block constraint set `ce0Problem.Y` is closed. -/
theorem ce0Problem_Y_closed : IsClosed ce0Problem.Y := isClosed_univ

/-- The smooth objective block `ce0Problem.f` is continuously differentiable. -/
theorem ce0Problem_contDiff_f : ContDiff ℝ 1 ce0Problem.f :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff

/-- The second-block objective `ce0Problem.h` is continuously differentiable. -/
theorem ce0Problem_contDiff_h : ContDiff ℝ 1 ce0Problem.h := contDiff_const

/-- The nonlinear constraint map `ce0Problem.F` is continuously differentiable. -/
theorem ce0Problem_contDiff_F : ContDiff ℝ 1 ce0Problem.F := by
  rw [ce0Problem_F_eq]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.pow 2).smul contDiff_const)

/-- The nonsmooth objective `ce0Problem.g` is lower semicontinuous. -/
theorem ce0Problem_g_lowerSemicontinuous : LowerSemicontinuous ce0Problem.g :=
  continuous_const.lowerSemicontinuous

/-- The nonsmooth objective `ce0Problem.g` is prox-bounded (of order `2`). -/
theorem ce0Problem_g_proxBounded : VariationalAnalysis.IsHighOrderProxBounded ce0Problem.g 2 := by
  dsimp only [ce0Problem]
  rw [VariationalAnalysis.isHighOrderProxBounded_iff_pos_threshold,
    VariationalAnalysis.highOrderProxThreshold_eq_top_of_bddBelow (c := 0) two_pos
      (fun _ ↦ by simp)]
  exact ENNReal.zero_lt_top

/-- The origin `(0, 0)` is a global minimizer of `ce0Problem.objVal` on `ce0Problem.feasibleSet`.
-/
theorem ce0Problem_isMinOn :
    IsMinOn (fun w ↦ ce0Problem.objVal (WithLp.ofLp w).1 (WithLp.ofLp w).2)
      ce0Problem.feasibleSet (WithLp.toLp 2 (0, 0)) := by
  intro w hw
  rw [ConstrainedOptProblem.mem_feasibleSet_iff, ConstrainedOptProblem.isFeasible_iff] at hw
  have hres := hw.2.2
  rw [ConstrainedOptProblem.residual_def, ce0Problem_F_eq] at hres
  have h0 : ((WithLp.ofLp w).1 0) ^ 2 = 0 := by
    have hv := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hres
    simpa [ce0Problem, matrixCLM_one_one_smul] using hv
  have hx0 : (WithLp.ofLp w).1 0 = 0 := sq_eq_zero_iff.1 h0
  change ce0Problem.objVal 0 0 ≤ ce0Problem.objVal (WithLp.ofLp w).1 (WithLp.ofLp w).2
  rw [ConstrainedOptProblem.objVal_def, ConstrainedOptProblem.objVal_def]
  dsimp only [ce0Problem]
  rw [hx0]
  simp

/-- The origin `(0, 0)` is a local minimizer of `ce0Problem.objVal` on `ce0Problem.feasibleSet`.
-/
theorem ce0Problem_isLocalMinOn :
    IsLocalMinOn (fun w ↦ ce0Problem.objVal (WithLp.ofLp w).1 (WithLp.ofLp w).2)
      ce0Problem.feasibleSet (WithLp.toLp 2 (0, 0)) :=
  ce0Problem_isMinOn.isLocalMinOn

/-- Constraint qualification holds at `(0, 0)` for `ce0Problem`. -/
theorem ce0Problem_satisfiesCQ : ce0Problem.SatisfiesCQ 0 0 := by
  rw [ConstrainedOptProblem.satisfiesCQ_iff]
  refine ⟨ce0Problem_isFeasible_zero, ce0Problem_contDiff_F.differentiable one_ne_zero 0,
    fun v _ hv ↦ ?_, fun w _ hw ↦ ?_⟩
  · obtain ⟨lam, rfl⟩ := hv
    rw [ce0Problem_fderiv_F_zero, map_zero, zero_apply]
  · obtain ⟨lam, rfl⟩ := hw
    change matrixCLM (!![(0 : ℝ)]).transpose lam = 0
    rw [matrix_one_one_transpose, matrixCLM_one_one_smul, zero_smul]

/-- Disproof of unqualified KKT necessity on `ce0Problem`: `(0, 0)` is a global minimizer
satisfying all standing assumptions and constraint qualification, yet `(0, 0)` is not a KKT
point because `-∇f(0) - ∇F(0)ᵀ λ* = -e₀ ∉ {0} = ∂g(0)`. -/
theorem counterexample_lemma1_kkt : ¬ ce0Problem.IsKKTPoint 0 0 := by
  rw [ConstrainedOptProblem.isKKTPoint_iff]
  rintro ⟨lamStar, h⟩
  rw [ConstrainedOptProblem.isKKTWith_iff] at h
  obtain ⟨_, _, _, _, _, hsub, _, _⟩ := h
  rw [ce0Problem_grad_f_zero, ce0Problem_fderiv_F_zero, map_zero,
    zero_apply, sub_zero, VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hsub
  have hg_eq : ce0Problem.g = fun _ : EuclideanSpace ℝ (Fin 1) ↦ ((0 : ℝ) : EReal) := by
    ext x; simp [ce0Problem]
  rw [hg_eq, VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt contDiffAt_const,
    fderiv_const_zero, Set.mem_singleton_iff] at hsub
  have hval := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) ↦
    L (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) hsub
  simp [innerSL_apply_apply] at hval

end Counterexample0

/-! ### Erratum 1: Counterexample to Unguarded Dual-Step Bound and Lyapunov Decrease -/

section Counterexample1

/-- One-dimensional constrained problem with `f = 0`, `g = 0`, `h = 0`, `F = id`, `G = [1]`, and
singleton affine constraint `Y = {0}`. -/
noncomputable def ce1Problem : ConstrainedOptProblem 1 1 1 where
  f := fun _ ↦ 0
  g := fun _ ↦ (0 : EReal)
  h := fun _ ↦ 0
  F := id
  G := !![(1 : ℝ)]
  Y := {(0 : EuclideanSpace ℝ (Fin 1))}

private noncomputable def ce1Pair : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 =>
    let p := ce1Pair k
    ((2 / 3) * p.1 - (1 / 3) * p.2, (2 / 3) * p.1 + (2 / 3) * p.2)

private lemma ce1Pair_zero : ce1Pair 0 = (1, 0) := rfl

private lemma ce1Pair_succ (k : ℕ) :
    ce1Pair (k + 1) =
      ((2 / 3) * (ce1Pair k).1 - (1 / 3) * (ce1Pair k).2,
       (2 / 3) * (ce1Pair k).1 + (2 / 3) * (ce1Pair k).2) := rfl

private lemma ce1Pair_lyap (k : ℕ) :
    2 * (ce1Pair k).1 ^ 2 + (ce1Pair k).2 ^ 2 = 2 * ((2 / 3 : ℝ) ^ k) := by
  induction k with
  | zero => simp [ce1Pair_zero]
  | succ k ih =>
    rw [ce1Pair_succ, pow_succ (2 / 3 : ℝ) k]
    dsimp only
    linarith [ih, show
      2 * ((2 / 3 : ℝ) * (ce1Pair k).1 - (1 / 3 : ℝ) * (ce1Pair k).2) ^ 2 +
        ((2 / 3 : ℝ) * (ce1Pair k).1 + (2 / 3 : ℝ) * (ce1Pair k).2) ^ 2 =
        (2 / 3 : ℝ) * (2 * (ce1Pair k).1 ^ 2 + (ce1Pair k).2 ^ 2) by ring]

/-- First primal iterate sequence `x_k` for `ce1Problem`. -/
noncomputable def ce1X (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  (ce1Pair k).1 • EuclideanSpace.single 0 1

/-- Second primal iterate sequence `y_k = 0` for `ce1Problem`. -/
def ce1Y (_k : ℕ) : EuclideanSpace ℝ (Fin 1) := 0

/-- Dual iterate sequence `λ_k` for `ce1Problem` with penalty parameter `ρ`. -/
noncomputable def ce1Lam (ρ : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  (ρ * (ce1Pair k).2) • EuclideanSpace.single 0 1

private lemma ce1X_apply_zero (k : ℕ) : ce1X k 0 = (ce1Pair k).1 := by simp [ce1X]

private lemma ce1Lam_apply_zero (ρ : ℝ) (k : ℕ) : ce1Lam ρ k 0 = ρ * (ce1Pair k).2 := by
  simp [ce1Lam]

private lemma ce1Problem_psiRho (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (lam : EuclideanSpace ℝ (Fin 1)) :
    ce1Problem.psiRho ρ x 0 lam = ⟪lam, x⟫ + ρ / 2 * ‖x‖ ^ 2 := by
  simp [ConstrainedOptProblem.psiRho_def, ConstrainedOptProblem.residual_def, ce1Problem]

private lemma ce1Problem_gradXPsiRho (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (lam : EuclideanSpace ℝ (Fin 1)) :
    ce1Problem.gradXPsiRho ρ x 0 lam = lam + ρ • x := by
  rw [ConstrainedOptProblem.gradXPsiRho_def]
  have hgf : gradient ce1Problem.f x = 0 := by
    dsimp only [ce1Problem]; exact gradient_const_zero x
  have hdF : fderiv ℝ ce1Problem.F x = ContinuousLinearMap.id ℝ _ := by
    dsimp only [ce1Problem]; exact (hasFDerivAt_id x).fderiv
  have hres : ce1Problem.residual x 0 = x := by
    simp [ConstrainedOptProblem.residual_def, ce1Problem]
  rw [hgf, hdF, hres, zero_add, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

private lemma ce1Problem_linAugLag_zero (ρ : ℝ) (x xBar lam : EuclideanSpace ℝ (Fin 1)) :
    ce1Problem.linAugLag ρ x 0 lam xBar 0 =
      ((⟪lam, x⟫ + ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rw [ConstrainedOptProblem.linAugLag_def]
  have hgf : gradient ce1Problem.f xBar = 0 := by
    dsimp only [ce1Problem]; exact gradient_const_zero xBar
  have hgh : gradient ce1Problem.h (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    dsimp only [ce1Problem]; exact gradient_const_zero 0
  have hdF : fderiv ℝ ce1Problem.F xBar = ContinuousLinearMap.id ℝ _ := by
    dsimp only [ce1Problem]; exact (hasFDerivAt_id xBar).fderiv
  have hlinF : linearizeMap ce1Problem.F x xBar = x := by
    rw [linearizeMap_def, hdF]; simp [ce1Problem]
  have hlinf : linearizeScalar ce1Problem.f x xBar = 0 := by
    rw [linearizeScalar_def, hgf]; simp [ce1Problem]
  have hlinh : linearizeScalar ce1Problem.h 0 0 = 0 := by
    rw [linearizeScalar_def, hgh]; simp [ce1Problem]
  rw [hlinf, hlinh, hlinF]
  simp [ce1Problem]

/-- The sequence `(ce1X, ce1Y, ce1Lam ρ)` satisfies all fields of `IsILADMMSeq` for `ce1Problem`
for every penalty parameter `ρ > 0`. -/
theorem ce1Problem_isILADMMSeq {ρ : ℝ} (hρ : 0 < ρ) :
    ce1Problem.IsILADMMSeq ρ (2 * ρ) 1 (2 * ρ) 1 1
      ce1X ce1Y (ce1Lam ρ) (fun _ ↦ 2 * ρ) (fun _ ↦ 1) where
  rho_pos := hρ
  beta0_pos := by linarith
  theta0_pos := one_pos
  alpha_pos := one_pos
  mem_dom := fun _ ↦ by simp [Convex.mem_effectiveDomain_iff, ce1Problem]
  mem_Y := fun _ ↦ rfl
  beta_bounds := fun _ ↦ ⟨le_rfl, le_rfl⟩
  theta_bounds := fun _ ↦ ⟨le_rfl, le_rfl⟩
  step4_inexact := fun k ↦ by
    refine ⟨0, ?_, by simp⟩
    have hmin : ∀ x' : EuclideanSpace ℝ (Fin 1),
        ce1Problem.linAugLag ρ (ce1X (k + 1)) (ce1Y k) (ce1Lam ρ k) (ce1X k) (ce1Y k) +
          (((2 * ρ) / 2 * ‖ce1X (k + 1) - ce1X k‖ ^ 2 : ℝ) : EReal) ≤
        ce1Problem.linAugLag ρ x' (ce1Y k) (ce1Lam ρ k) (ce1X k) (ce1Y k) +
          (((2 * ρ) / 2 * ‖x' - ce1X k‖ ^ 2 : ℝ) : EReal) := by
      intro x'
      change ce1Problem.linAugLag ρ (ce1X (k + 1)) 0 (ce1Lam ρ k) (ce1X k) 0 + _ ≤
        ce1Problem.linAugLag ρ x' 0 (ce1Lam ρ k) (ce1X k) 0 + _
      rw [ce1Problem_linAugLag_zero, ce1Problem_linAugLag_zero, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff, eucl1_inner, eucl1_inner, eucl1_norm_sq, eucl1_norm_sq,
        eucl1_norm_sq, eucl1_norm_sq]
      simp only [PiLp.sub_apply, ce1X_apply_zero, ce1Lam_apply_zero, ce1Pair_succ]
      set u := (ce1Pair k).1
      set v := (ce1Pair k).2
      set t := x' 0
      have hdiff :
          (ρ * v * t + ρ / 2 * t ^ 2 + 2 * ρ / 2 * (t - u) ^ 2) -
          (ρ * v * (2 / 3 * u - 1 / 3 * v) + ρ / 2 * (2 / 3 * u - 1 / 3 * v) ^ 2 +
            2 * ρ / 2 * (2 / 3 * u - 1 / 3 * v - u) ^ 2) =
          (3 * ρ / 2) * (t - (2 / 3 * u - 1 / 3 * v)) ^ 2 := by ring
      nlinarith [sq_nonneg (t - (2 / 3 * u - 1 / 3 * v))]
    exact zero_mem_innerLimitingSubdiff_of_isLocalMin
      (by
        change ce1Problem.linAugLag ρ (ce1X (k + 1)) 0 (ce1Lam ρ k) (ce1X k) 0 + _ ≠ ⊥
        rw [ce1Problem_linAugLag_zero, ← EReal.coe_add]; exact EReal.coe_ne_bot _)
      (by
        change ce1Problem.linAugLag ρ (ce1X (k + 1)) 0 (ce1Lam ρ k) (ce1X k) 0 + _ ≠ ⊤
        rw [ce1Problem_linAugLag_zero, ← EReal.coe_add]; exact EReal.coe_ne_top _)
      (Eventually.of_forall hmin)
  step4_curv := fun k ↦ by
    change ce1Problem.psiRho ρ (ce1X (k + 1)) 0 (ce1Lam ρ k) -
        ce1Problem.linearizePsi ρ (ce1X (k + 1)) 0 (ce1Lam ρ k) (ce1X k) ≤
      2 * ρ / 4 * ‖ce1X (k + 1) - ce1X k‖ ^ 2
    rw [ConstrainedOptProblem.linearizePsi_def, ce1Problem_psiRho, ce1Problem_psiRho,
      ce1Problem_gradXPsiRho, eucl1_inner, eucl1_inner, eucl1_inner, eucl1_norm_sq, eucl1_norm_sq,
      eucl1_norm_sq]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linarith
  step4_descent := fun k ↦ by
    change ce1Problem.linAugLag ρ (ce1X (k + 1)) 0 (ce1Lam ρ k) (ce1X k) 0 + _ ≤
      ce1Problem.linAugLag ρ (ce1X k) 0 (ce1Lam ρ k) (ce1X k) 0
    rw [ce1Problem_linAugLag_zero, ce1Problem_linAugLag_zero, ← EReal.coe_add,
      EReal.coe_le_coe_iff, eucl1_inner, eucl1_inner, eucl1_norm_sq, eucl1_norm_sq, eucl1_norm_sq]
    simp only [PiLp.sub_apply, ce1X_apply_zero, ce1Lam_apply_zero, ce1Pair_succ]
    set u := (ce1Pair k).1
    set v := (ce1Pair k).2
    have hdiff :
        (ρ * v * u + ρ / 2 * u ^ 2) -
        (ρ * v * (2 / 3 * u - 1 / 3 * v) + ρ / 2 * (2 / 3 * u - 1 / 3 * v) ^ 2 +
          2 * ρ / 2 * (2 / 3 * u - 1 / 3 * v - u) ^ 2) =
        (3 * ρ / 2) * (1 / 3 * u + 1 / 3 * v) ^ 2 := by ring
    nlinarith [sq_nonneg (1 / 3 * u + 1 / 3 * v)]
  step5_min := fun _ y' hy' ↦ by
    have hy0 : y' = 0 := by simpa [ce1Problem] using hy'
    simp [ce1Y, hy0]
  step5_curv := fun _ ↦ by
    simp [ce1Y, ce1Problem, linearizeScalar_self]
  step6_dual := fun k ↦ by
    apply eucl1_ext
    have hres : ce1Problem.residual (ce1X (k + 1)) (ce1Y (k + 1)) = ce1X (k + 1) := by
      simp [ConstrainedOptProblem.residual_def, ce1Problem, ce1Y]
    rw [hres, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ce1Lam_apply_zero, ce1Lam_apply_zero,
      ce1X_apply_zero, ce1Pair_succ]
    dsimp only; ring

/-- Every first-block iterate `ce1X k` lies in `Metric.closedBall 0 2`. -/
theorem ce1X_mem_closedBall (k : ℕ) :
    ce1X k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hlyap := ce1Pair_lyap k
  have hpow : (2 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hu : (ce1Pair k).1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ce1Pair k).2]
  have hnorm_sq : ‖ce1X k‖ ^ 2 ≤ 4 := by rw [eucl1_norm_sq, ce1X_apply_zero]; linarith
  nlinarith [norm_nonneg (ce1X k)]

/-- The primal-dual sequence `(ce1X k, ce1Y k, ce1Lam ρ k)` converges to `0`. -/
theorem ce1_tendsto_zero (ρ : ℝ) :
    Tendsto (fun k ↦ pdMk (ce1X k) (ce1Y k) (ce1Lam ρ k)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ k, ‖pdMk (ce1X k) (ce1Y k) (ce1Lam ρ k)‖ ≤
      (1 + 2 * |ρ|) * Real.sqrt ((2 / 3 : ℝ) ^ k) := by
    intro k
    have hlyap := ce1Pair_lyap k
    have hsq : ‖pdMk (ce1X k) (ce1Y k) (ce1Lam ρ k)‖ ^ 2 ≤
        ((1 + 2 * |ρ|) * Real.sqrt ((2 / 3 : ℝ) ^ k)) ^ 2 := by
      rw [norm_pdMk_sq, ce1Y, norm_zero, zero_pow two_ne_zero, add_zero, eucl1_norm_sq,
        eucl1_norm_sq, ce1X_apply_zero, ce1Lam_apply_zero,
        mul_pow (1 + 2 * |ρ|), Real.sq_sqrt (by positivity)]
      have h1 : (ce1Pair k).1 ^ 2 ≤ (2 / 3 : ℝ) ^ k := by nlinarith [sq_nonneg (ce1Pair k).2]
      have h2 : (ce1Pair k).2 ^ 2 ≤ 2 * (2 / 3 : ℝ) ^ k := by nlinarith [sq_nonneg (ce1Pair k).1]
      have h3 : (ρ * (ce1Pair k).2) ^ 2 = |ρ| ^ 2 * (ce1Pair k).2 ^ 2 := by rw [mul_pow, sq_abs]
      rw [h3]
      have h4 : |ρ| ^ 2 * (ce1Pair k).2 ^ 2 ≤ |ρ| ^ 2 * (2 * (2 / 3 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg |ρ|)
      nlinarith [abs_nonneg ρ, pow_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num) k]
    have hrhs : 0 ≤ (1 + 2 * |ρ|) * Real.sqrt ((2 / 3 : ℝ) ^ k) := by positivity
    nlinarith [norm_nonneg (pdMk (ce1X k) (ce1Y k) (ce1Lam ρ k))]
  have hlim : Tendsto (fun k ↦ (1 + 2 * |ρ|) * Real.sqrt ((2 / 3 : ℝ) ^ k)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (2 / 3 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.tendsto 0 |>.comp hpow).const_mul (1 + 2 * |ρ|)
  exact squeeze_zero (fun k ↦ norm_nonneg _) hbound hlim

/-- The primal-dual sequence `(ce1X k, ce1Y k, ce1Lam ρ k)` is bounded. -/
theorem ce1_bounded (ρ : ℝ) :
    Bornology.IsBounded (Set.range fun k ↦ pdMk (ce1X k) (ce1Y k) (ce1Lam ρ k)) :=
  Metric.isBounded_range_of_tendsto _ (ce1_tendsto_zero ρ)

/-- `ce1Problem` satisfies the smoothness and full-row-rank assumption on `closedBall 0 2 × {0}`
with constants `σ = Lf = Lh = LF = 1`. -/
theorem ce1Problem_satisfiesSmoothAssump :
    ce1Problem.SatisfiesSmoothAssump (Metric.closedBall 0 2) {0} 1 1 1 1 where
  compact_Sx := isCompact_closedBall 0 2
  Sx_sub_dom := fun _ _ ↦ by simp [Convex.mem_effectiveDomain_iff, ce1Problem]
  compact_Sy := isCompact_singleton
  Sy_sub_Y := Subset.rfl
  sigma_pos := one_pos
  Lf_pos := one_pos
  Lh_pos := one_pos
  LF_pos := one_pos
  diff_f := fun _ _ ↦ differentiableAt_const _
  diff_h := fun _ _ ↦ differentiableAt_const _
  diff_F := fun _ _ ↦ differentiableAt_id
  lip_grad_f := fun x _ x' _ ↦ by
    dsimp only [ce1Problem]
    rw [gradient_const_zero x, gradient_const_zero x']
    simp [norm_nonneg]
  lip_grad_h := fun y _ y' _ ↦ by
    dsimp only [ce1Problem]
    rw [gradient_const_zero y, gradient_const_zero y']
    simp [norm_nonneg]
  lip_fderiv_F := fun x _ x' _ ↦ by
    have hd : ∀ z : EuclideanSpace ℝ (Fin 1),
        fderiv ℝ ce1Problem.F z = ContinuousLinearMap.id ℝ _ := fun z ↦ by
      dsimp only [ce1Problem]; exact (hasFDerivAt_id z).fderiv
    rw [hd x, hd x']
    simp [norm_nonneg]
  sigma_le := by
    change 1 ≤ (!![(1 : ℝ)]).transpose.minSingularValue
    rw [minSingularValue_one_one]

/-- The singleton constraint set `ce1Problem.Y = {0}` has a `1`-Lipschitz truncated normal-cone
mapping for every radius `r > 0`. -/
theorem ce1Problem_hasLipschitzNormalCone {r : ℝ} (hr : 0 < r) :
    HasLipschitzNormalCone ce1Problem.Y
      (boundedNormalConeBall ce1Problem.Y r) 1 := by
  rw [hasLipschitzNormalCone_iff]
  refine ⟨one_pos, fun y hy ↦ ?_, fun y hy y' hy' ↦ ?_⟩
  · have hy0 : y = 0 := by simpa [ce1Problem] using hy
    subst hy0
    refine ⟨⟨0, ?_⟩, ?_, fun _ hw ↦ (mem_boundedNormalConeBall_iff.1 hw).1⟩
    · rw [mem_boundedNormalConeBall_iff]
      exact ⟨by simp [ce1Problem, VariationalAnalysis.innerLimitingNormalCone_singleton_self],
        by simp [hr.le]⟩
    · exact (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := r)).subset
        fun _ hw ↦ Metric.mem_closedBall.2 (by
          simpa [dist_zero_right] using
            (mem_boundedNormalConeBall_iff.1 hw).2)
  · have hy0 : y = 0 := by simpa [ce1Problem] using hy
    have hy0' : y' = 0 := by simpa [ce1Problem] using hy'
    subst hy0; subst hy0'
    rw [Metric.hausdorffDist_self_zero]
    simp

/-- Penalty-threshold satisfaction `rhoThreshold 1 1 1 1 1 ≤ ρ` whenever `128 ≤ ρ`. -/
theorem ce1_rhoThreshold_le {ρ : ℝ} (hρ : 128 ≤ ρ) :
    rhoThreshold 1 1 1 1 1 ≤ ρ := by
  rw [rhoThreshold_def]
  norm_num
  linarith

/-- Disproof of the unguarded dual-step bound without uniform normal-cone transversality on
`ce1Problem`: at `k = 1`, `‖λ₂ - λ₁‖² = 4 ρ² / 81 > 0` while `y₂ = y₁ = y₀ = 0`, contradicting
the claimed inequality for every `κ, σ, Lh`. -/
theorem counterexample_lemma5_lambda_bound {ρ : ℝ} (hρ : 0 < ρ) (κ σ Lh : ℝ) :
    ‖ce1Lam ρ 2 - ce1Lam ρ 1‖ ^ 2 = 4 * ρ ^ 2 / 81 ∧
      ¬ (‖ce1Lam ρ 2 - ce1Lam ρ 1‖ ^ 2 ≤
        2 * ((1 + κ) ^ 2 / σ ^ 2) * ‖ce1Y 2 - ce1Y 1‖ ^ 2 +
          2 * ((1 + Lh) ^ 2 / σ ^ 2) * ‖ce1Y 1 - ce1Y 0‖ ^ 2) := by
  have hnorm : ‖ce1Lam ρ 2 - ce1Lam ρ 1‖ ^ 2 = 4 * ρ ^ 2 / 81 := by
    rw [eucl1_norm_sq, PiLp.sub_apply, ce1Lam_apply_zero, ce1Lam_apply_zero]
    simp only [ce1Pair]; ring
  refine ⟨hnorm, fun hle ↦ ?_⟩
  rw [hnorm] at hle
  simp only [ce1Y, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hle
  nlinarith [sq_pos_of_pos hρ]

/-- Disproof of the unguarded Lyapunov descent inequality without uniform normal-cone
transversality on `ce1Problem`: at `k = 4`, `P₄ = -504 / 6561 * ρ < 0 < 3168 / 59049 * ρ = P₅`,
directly violating monotone decrease and the claimed descent bound. -/
theorem counterexample_lemma6_decrease {ρ : ℝ} (hρ : 0 < ρ) :
    ce1Problem.lyapunovReal ρ (ce1X 4) (ce1Y 4) (ce1Lam ρ 4) (ce1Y 3) (1 / 4) =
        -504 / 6561 * ρ ∧
      ce1Problem.lyapunovReal ρ (ce1X 5) (ce1Y 5) (ce1Lam ρ 5) (ce1Y 4) (1 / 4) =
        3168 / 59049 * ρ ∧
      ¬ (ce1Problem.lyapunovReal ρ (ce1X 5) (ce1Y 5) (ce1Lam ρ 5) (ce1Y 4) (1 / 4) -
            ce1Problem.lyapunovReal ρ (ce1X 4) (ce1Y 4) (ce1Lam ρ 4) (ce1Y 3) (1 / 4) ≤
          -((2 * ρ) / 4) * ‖ce1X 5 - ce1X 4‖ ^ 2 -
            (1 / 16) * ‖ce1Y 5 - ce1Y 4‖ ^ 2 - (1 / 16) * ‖ce1Y 4 - ce1Y 3‖ ^ 2) := by
  have hP : ∀ k, ce1Problem.lyapunovReal ρ (ce1X k) (ce1Y k) (ce1Lam ρ k) (ce1Y (k - 1)) (1 / 4) =
      ρ * ((ce1Pair k).2 * (ce1Pair k).1 + 1 / 2 * (ce1Pair k).1 ^ 2) := by
    intro k
    rw [ConstrainedOptProblem.lyapunovReal_def, ConstrainedOptProblem.augLagReal_def, ce1Y,
      ce1Y, ce1Problem_psiRho, eucl1_inner, eucl1_norm_sq, ce1X_apply_zero, ce1Lam_apply_zero]
    simp only [ce1Problem, EReal.toReal_zero, sub_self, norm_zero, zero_pow two_ne_zero,
      mul_zero, add_zero, zero_add]
    ring
  have hP4 : ce1Problem.lyapunovReal ρ (ce1X 4) (ce1Y 4) (ce1Lam ρ 4) (ce1Y 3) (1 / 4) =
      -504 / 6561 * ρ := by rw [hP 4]; simp only [ce1Pair]; ring
  have hP5 : ce1Problem.lyapunovReal ρ (ce1X 5) (ce1Y 5) (ce1Lam ρ 5) (ce1Y 4) (1 / 4) =
      3168 / 59049 * ρ := by rw [hP 5]; simp only [ce1Pair]; ring
  refine ⟨hP4, hP5, fun hle ↦ ?_⟩
  rw [hP4, hP5] at hle
  simp only [ce1Y, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hle
  have hnonpos : -(2 * ρ / 4) * ‖ce1X 5 - ce1X 4‖ ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ‖ce1X 5 - ce1X 4‖]
  linarith

end Counterexample1

/-! ### Erratum 2: Counterexample to Stationarity of Limit Points Without Continuity of `g` -/

section Counterexample2

/-- One-dimensional constrained problem with smooth `f(x) = (1/2)‖x‖²`, lower semicontinuous but
discontinuous `g(x) = x` (`x ≤ 0`) and `1` (`x > 0`), `h = 0`, `F = 0`, `G = [1]`, and
`Y = ℝ`. -/
noncomputable def ce2Problem : ConstrainedOptProblem 1 1 1 where
  f := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  g := fun x ↦ if x 0 ≤ 0 then (x 0 : EReal) else (1 : EReal)
  h := fun _ ↦ 0
  F := fun _ ↦ 0
  G := !![(1 : ℝ)]
  Y := Set.univ

/-- First primal iterate sequence `x_k = 2⁻ᵏ e₀` for `ce2Problem`. -/
noncomputable def ce2X (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  (2 : ℝ) ^ (-(k : ℤ)) • EuclideanSpace.single 0 1

/-- Second primal iterate sequence `y_k = 0` for `ce2Problem`. -/
def ce2Y (_k : ℕ) : EuclideanSpace ℝ (Fin 1) := 0

/-- Dual iterate sequence `λ_k = 0` for `ce2Problem`. -/
def ce2Lam (_k : ℕ) : EuclideanSpace ℝ (Fin 1) := 0

private lemma ce2X_apply_zero (k : ℕ) : ce2X k 0 = (2 : ℝ) ^ (-(k : ℤ)) := by simp [ce2X]

private lemma ce2X_pos (k : ℕ) : 0 < ce2X k 0 := by rw [ce2X_apply_zero]; positivity

private lemma ce2X_succ (k : ℕ) : ce2X (k + 1) = (1 / 2 : ℝ) • ce2X k := by
  apply eucl1_ext
  rw [PiLp.smul_apply, smul_eq_mul, ce2X_apply_zero, ce2X_apply_zero]
  have h1 : (-(↑(k + 1) : ℤ)) = (-(k : ℤ)) - 1 := by push_cast; omega
  rw [h1, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

private lemma ce2Problem_g_ne_bot (x : EuclideanSpace ℝ (Fin 1)) : ce2Problem.g x ≠ ⊥ := by
  dsimp only [ce2Problem]; split_ifs <;> exact EReal.coe_ne_bot _

private lemma ce2Problem_g_ne_top (x : EuclideanSpace ℝ (Fin 1)) : ce2Problem.g x ≠ ⊤ := by
  dsimp only [ce2Problem]; split_ifs <;> exact EReal.coe_ne_top _

private lemma ce2Problem_g_of_pos {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 < x 0) :
    ce2Problem.g x = ((1 : ℝ) : EReal) := by
  simp [ce2Problem, not_le.2 hx]

/-- `ce2Problem.g` is lower semicontinuous everywhere on `ℝ¹`. -/
theorem ce2Problem_g_lowerSemicontinuous : LowerSemicontinuous ce2Problem.g := by
  intro x y hy
  have hcont0 : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
  · have hopen : {z : EuclideanSpace ℝ (Fin 1) | z 0 < 0} ∈ 𝓝 x :=
      (isOpen_lt hcont0 continuous_const).mem_nhds hlt
    have hcont_coe : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0 : EReal)) x :=
      continuous_coe_real_ereal.continuousAt.comp hcont0.continuousAt
    have hy' : y < (x 0 : EReal) := by simpa [ce2Problem, hlt.le] using hy
    filter_upwards [hopen, hcont_coe.eventually (isOpen_Ioi.mem_nhds hy')] with z hz hzy
    simpa [ce2Problem, hz.le] using hzy
  · have hy0 : y < (0 : EReal) := by simpa [ce2Problem, heq] using hy
    induction y with
    | bot => exact Eventually.of_forall fun z ↦ bot_lt_iff_ne_bot.2 (ce2Problem_g_ne_bot z)
    | top => exact absurd hy0 (not_lt_of_ge le_top)
    | coe r =>
      have hr : r < 0 := EReal.coe_lt_coe_iff.1 hy0
      have hopen : {z : EuclideanSpace ℝ (Fin 1) | r < z 0} ∈ 𝓝 x :=
        (isOpen_lt continuous_const hcont0).mem_nhds (by simpa [heq] using hr)
      filter_upwards [hopen] with z hz
      dsimp only [ce2Problem]
      split_ifs with hle
      · exact EReal.coe_lt_coe_iff.2 hz
      · exact EReal.coe_lt_coe_iff.2 (by linarith)
  · have hopen : {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0} ∈ 𝓝 x :=
      (isOpen_lt continuous_const hcont0).mem_nhds hgt
    have hy1 : y < (1 : EReal) := by simpa [ce2Problem, not_le.2 hgt] using hy
    filter_upwards [hopen] with z hz
    simpa [ce2Problem, not_le.2 hz] using hy1

/-- `ce2Problem.g` is globally bounded below by a quadratic (prox-bounded). -/
theorem ce2Problem_g_proxBounded (x : EuclideanSpace ℝ (Fin 1)) :
    ((-(1 / 2 : ℝ) * ‖x‖ ^ 2 - 1 / 2 : ℝ) : EReal) ≤ ce2Problem.g x := by
  dsimp only [ce2Problem]
  split_ifs with hle
  · rw [EReal.coe_le_coe_iff, eucl1_norm_sq]
    nlinarith [sq_nonneg (x 0 + 1)]
  · rw [← EReal.coe_one, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg ‖x‖]

/-- `ce2Problem.g` satisfies `VariationalAnalysis.IsHighOrderProxBounded` of order `2`. -/
theorem ce2Problem_g_isHighOrderProxBounded :
    VariationalAnalysis.IsHighOrderProxBounded ce2Problem.g 2 := by
  rw [VariationalAnalysis.isHighOrderProxBounded_iff_exists_rpow_lower_bound (by norm_num)]
  refine ⟨1 / 2, by norm_num, -1 / 2, fun y ↦ ?_⟩
  have h := ce2Problem_g_proxBounded y
  rw [Real.rpow_two]
  convert h using 2
  ring

private lemma ce2Problem_linAugLag_zero (x xBar : EuclideanSpace ℝ (Fin 1)) :
    ce2Problem.linAugLag 200 x 0 0 xBar 0 =
      ce2Problem.g x + (((1 / 2 : ℝ) * ‖xBar‖ ^ 2 + ⟪xBar, x - xBar⟫ : ℝ) : EReal) := by
  rw [ConstrainedOptProblem.linAugLag_def]
  have hgf : gradient ce2Problem.f xBar = xBar := by
    dsimp only [ce2Problem]; exact gradient_half_norm_sq xBar
  have hgh : gradient ce2Problem.h (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    dsimp only [ce2Problem]; exact gradient_const_zero 0
  have hdF : fderiv ℝ ce2Problem.F xBar = 0 := by
    dsimp only [ce2Problem]; exact fderiv_const_zero xBar
  have hlinf : linearizeScalar ce2Problem.f x xBar =
      (1 / 2 : ℝ) * ‖xBar‖ ^ 2 + ⟪xBar, x - xBar⟫ := by rw [linearizeScalar_def, hgf]; rfl
  have hlinh : linearizeScalar ce2Problem.h 0 0 = 0 := by
    rw [linearizeScalar_def, hgh]; simp [ce2Problem]
  have hlinF : linearizeMap ce2Problem.F x xBar = 0 := by
    rw [linearizeMap_def, hdF]; simp [ce2Problem]
  rw [hlinf, hlinh, hlinF]
  simp

/-- The sequence `(ce2X, ce2Y, ce2Lam)` satisfies all fields of `IsILADMMSeq` for `ce2Problem`. -/
theorem ce2Problem_isILADMMSeq :
    ce2Problem.IsILADMMSeq 200 2 1 2 1 1 ce2X ce2Y ce2Lam (fun _ ↦ 2) (fun _ ↦ 1) where
  rho_pos := by norm_num
  beta0_pos := by norm_num
  theta0_pos := one_pos
  alpha_pos := one_pos
  mem_dom := fun k ↦
    Convex.mem_effectiveDomain_iff.2 ⟨ce2Problem_g_ne_bot (ce2X k), ce2Problem_g_ne_top (ce2X k)⟩
  mem_Y := fun _ ↦ trivial
  beta_bounds := fun _ ↦ ⟨le_rfl, le_rfl⟩
  theta_bounds := fun _ ↦ ⟨le_rfl, le_rfl⟩
  step4_inexact := fun k ↦ by
    refine ⟨0, ?_, by simp⟩
    have hcont0 : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hopen : {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0} ∈ 𝓝 (ce2X (k + 1)) :=
      (isOpen_lt continuous_const hcont0).mem_nhds (ce2X_pos (k + 1))
    have hloc : IsLocalMin
        (fun x' ↦ ce2Problem.linAugLag 200 x' (ce2Y k) (ce2Lam k) (ce2X k) (ce2Y k) +
          (((2 : ℝ) / 2 * ‖x' - ce2X k‖ ^ 2 : ℝ) : EReal)) (ce2X (k + 1)) := by
      filter_upwards [hopen] with x' hx'
      change ce2Problem.linAugLag 200 (ce2X (k + 1)) 0 0 (ce2X k) 0 + _ ≤
        ce2Problem.linAugLag 200 x' 0 0 (ce2X k) 0 + _
      rw [ce2Problem_linAugLag_zero, ce2Problem_linAugLag_zero,
        ce2Problem_g_of_pos (ce2X_pos (k + 1)), ce2Problem_g_of_pos hx',
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        ce2X_succ, eucl1_inner, eucl1_inner, eucl1_norm_sq, eucl1_norm_sq, eucl1_norm_sq]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      set a := ce2X k 0
      set t := x' 0
      nlinarith [sq_nonneg (t - 1 / 2 * a)]
    exact zero_mem_innerLimitingSubdiff_of_isLocalMin
      (by
        change ce2Problem.linAugLag 200 (ce2X (k + 1)) 0 0 (ce2X k) 0 + _ ≠ ⊥
        rw [ce2Problem_linAugLag_zero, ce2Problem_g_of_pos (ce2X_pos (k + 1)),
          ← EReal.coe_add, ← EReal.coe_add]
        exact EReal.coe_ne_bot _)
      (by
        change ce2Problem.linAugLag 200 (ce2X (k + 1)) 0 0 (ce2X k) 0 + _ ≠ ⊤
        rw [ce2Problem_linAugLag_zero, ce2Problem_g_of_pos (ce2X_pos (k + 1)),
          ← EReal.coe_add, ← EReal.coe_add]
        exact EReal.coe_ne_top _)
      hloc
  step4_curv := fun k ↦ by
    have hdF : fderiv ℝ ce2Problem.F (ce2X k) = 0 := by
      dsimp only [ce2Problem]; exact fderiv_const_zero (ce2X k)
    have hgf : gradient ce2Problem.f (ce2X k) = ce2X k := by
      dsimp only [ce2Problem]; exact gradient_half_norm_sq (ce2X k)
    change ce2Problem.psiRho 200 (ce2X (k + 1)) 0 0 -
        ce2Problem.linearizePsi 200 (ce2X (k + 1)) 0 0 (ce2X k) ≤
      2 / 4 * ‖ce2X (k + 1) - ce2X k‖ ^ 2
    rw [ConstrainedOptProblem.linearizePsi_def, ConstrainedOptProblem.psiRho_def,
      ConstrainedOptProblem.psiRho_def, ConstrainedOptProblem.gradXPsiRho_def,
      ConstrainedOptProblem.residual_def, ConstrainedOptProblem.residual_def, hdF, hgf]
    simp only [ce2Problem, map_zero, add_zero, inner_zero_left, norm_zero, zero_pow two_ne_zero,
      mul_zero, zero_apply]
    rw [eucl1_norm_sq, eucl1_norm_sq, eucl1_norm_sq, eucl1_inner, PiLp.sub_apply]
    linarith
  step4_descent := fun k ↦ by
    change ce2Problem.linAugLag 200 (ce2X (k + 1)) 0 0 (ce2X k) 0 + _ ≤
      ce2Problem.linAugLag 200 (ce2X k) 0 0 (ce2X k) 0
    rw [ce2Problem_linAugLag_zero, ce2Problem_linAugLag_zero,
      ce2Problem_g_of_pos (ce2X_pos (k + 1)), ce2Problem_g_of_pos (ce2X_pos k),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      ce2X_succ, eucl1_inner, eucl1_norm_sq, eucl1_norm_sq]
    simp only [sub_self, inner_zero_right, add_zero, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (ce2X k 0)]
  step5_min := fun k y' _ ↦ by
    change ce2Problem.linAugLag 200 (ce2X (k + 1)) 0 0 (ce2X (k + 1)) 0 + _ ≤
      ce2Problem.linAugLag 200 (ce2X (k + 1)) y' 0 (ce2X (k + 1)) 0 + _
    have hdF : fderiv ℝ ce2Problem.F (ce2X (k + 1)) = 0 := by
      dsimp only [ce2Problem]; exact fderiv_const_zero (ce2X (k + 1))
    have hgh : gradient ce2Problem.h (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
      dsimp only [ce2Problem]; exact gradient_const_zero 0
    have hlinF : linearizeMap ce2Problem.F (ce2X (k + 1)) (ce2X (k + 1)) = 0 := by
      rw [linearizeMap_def, hdF]; simp [ce2Problem]
    have hlinh : ∀ y : EuclideanSpace ℝ (Fin 1), linearizeScalar ce2Problem.h y 0 = 0 :=
      fun y ↦ by
      rw [linearizeScalar_def, hgh]; simp [ce2Problem]
    rw [ConstrainedOptProblem.linAugLag_def, ConstrainedOptProblem.linAugLag_def,
      ce2Problem_g_of_pos (ce2X_pos (k + 1)), hlinF, hlinh 0, hlinh y']
    simp only [ce2Problem, ce2Y, zero_add, add_zero, sub_self, inner_zero_left, norm_zero,
      zero_pow two_ne_zero, mul_zero, matrixCLM_one_one_smul, one_smul]
    repeat rw [← EReal.coe_add]
    rw [EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg ‖y'‖]
  step5_curv := fun _ ↦ by
    simp [ce2Y, ce2Problem, linearizeScalar_self]
  step6_dual := fun k ↦ by
    simp [ce2Lam, ce2Y, ConstrainedOptProblem.residual_def, ce2Problem]

/-- `ce2Problem` satisfies the smoothness and full-row-rank assumption on
`closedBall 0 2 × closedBall 0 2` with constants `σ = Lf = Lh = LF = 1`. -/
theorem ce2Problem_satisfiesSmoothAssump :
    ce2Problem.SatisfiesSmoothAssump (Metric.closedBall 0 2) (Metric.closedBall 0 2) 1 1 1 1 where
  compact_Sx := isCompact_closedBall 0 2
  Sx_sub_dom := fun x _ ↦
    Convex.mem_effectiveDomain_iff.2 ⟨ce2Problem_g_ne_bot x, ce2Problem_g_ne_top x⟩
  compact_Sy := isCompact_closedBall 0 2
  Sy_sub_Y := fun _ _ ↦ trivial
  sigma_pos := one_pos
  Lf_pos := one_pos
  Lh_pos := one_pos
  LF_pos := one_pos
  diff_f := fun x _ ↦
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).differentiableAt
  diff_h := fun _ _ ↦ differentiableAt_const _
  diff_F := fun _ _ ↦ differentiableAt_const _
  lip_grad_f := fun x _ x' _ ↦ by
    dsimp only [ce2Problem]
    rw [gradient_half_norm_sq x, gradient_half_norm_sq x', one_mul]
  lip_grad_h := fun y _ y' _ ↦ by
    dsimp only [ce2Problem]
    rw [gradient_const_zero y, gradient_const_zero y']
    simp [norm_nonneg]
  lip_fderiv_F := fun x _ x' _ ↦ by
    dsimp only [ce2Problem]
    rw [fderiv_const_zero x, fderiv_const_zero x']
    simp [norm_nonneg]
  sigma_le := by
    change 1 ≤ (!![(1 : ℝ)]).transpose.minSingularValue
    rw [minSingularValue_one_one]

/-- `ce2Problem.Y = Set.univ` satisfies `HasLipschitzNormalCone` with constant `1`. -/
theorem ce2Problem_hasLipschitzNormalCone :
    HasLipschitzNormalCone ce2Problem.Y
      (boundedNormalConeBall ce2Problem.Y 1) 1 :=
  hasLipschitzNormalCone_univ

/-- `ce2Problem` satisfies uniform normal-cone transversality on `closedBall 0 2` with `σ = 1`. -/
theorem ce2Problem_hasUniformTransversality :
    ce2Problem.HasUniformTransversality (Metric.closedBall 0 2) 1 :=
  hasUniformTransversality_univ_one_one ce2Problem rfl rfl (Metric.closedBall 0 2)

/-- Penalty-threshold satisfaction `rhoThreshold 1 1 1 1 1 ≤ 200`. -/
theorem ce2_rhoThreshold_le : rhoThreshold 1 1 1 1 1 ≤ 200 := by
  rw [rhoThreshold_def]
  norm_num

private lemma two_zpow_neg (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

/-- Every iterate `(ce2X k, ce2Y k)` stays inside `closedBall 0 2 × closedBall 0 2`. -/
theorem ce2_mem_closedBall (k : ℕ) :
    ce2X k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 ∧
      ce2Y k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
  refine ⟨?_, by simp [ce2Y]⟩
  rw [Metric.mem_closedBall, dist_zero_right, eucl1_norm, ce2X_apply_zero,
    abs_of_pos (by positivity), two_zpow_neg]
  have hle : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- The primal-dual sequence `(ce2X k, ce2Y k, ce2Lam k)` converges to `0`. -/
theorem ce2_tendsto_zero :
    Tendsto (fun k ↦ pdMk (ce2X k) (ce2Y k) (ce2Lam k)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun k ↦ ‖pdMk (ce2X k) (ce2Y k) (ce2Lam k)‖) = fun k ↦ (1 / 2 : ℝ) ^ k := by
    ext k
    have hsq : ‖pdMk (ce2X k) (ce2Y k) (ce2Lam k)‖ ^ 2 = ((1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [norm_pdMk_sq, ce2Y, ce2Lam, norm_zero, zero_pow two_ne_zero, add_zero, add_zero,
        eucl1_norm_sq, ce2X_apply_zero, two_zpow_neg]
    nlinarith [norm_nonneg (pdMk (ce2X k) (ce2Y k) (ce2Lam k)),
      pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) k]
  rw [hnorm]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma ce2_frechetSubdiff_ge_one {u d : EuclideanSpace ℝ (Fin 1)} (hu : u 0 ≤ 0)
    (hd : d ∈ VariationalAnalysis.innerFrechetSubdiff ce2Problem.g u) :
    1 ≤ d 0 := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos] at hd
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (1 - d 0) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨δ, hδ, hball⟩ := hd.2.2 ε hε
  set t : ℝ := δ / 2
  have ht : 0 < t := half_pos hδ
  set y : EuclideanSpace ℝ (Fin 1) := u - t • EuclideanSpace.single 0 1
  have hsub : y - u = -(t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by dsimp [y]; abel
  have hynorm : ‖y - u‖ < δ := by
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht.le, PiLp.norm_single]
    simp only [Real.norm_eq_abs, abs_one, mul_one]
    dsimp [t]; linarith
  have hineq := hball y hynorm
  have hy0 : y 0 = u 0 - t := by simp [y]
  have hgu : ce2Problem.g u = (u 0 : EReal) := by simp [ce2Problem, hu]
  have hgy : ce2Problem.g y = ((u 0 - t : ℝ) : EReal) := by
    simp only [ce2Problem, hy0, show u 0 - t ≤ 0 by linarith, ↓reduceIte]
  rw [hgu, hgy, EReal.toReal_coe, EReal.coe_le_coe_iff, hsub, eucl1_inner, norm_neg, norm_smul,
    Real.norm_of_nonneg ht.le, PiLp.norm_single] at hineq
  simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    ite_true, mul_one, Real.norm_eq_abs, abs_one] at hineq
  have : (1 - d 0 - ε) * t ≤ 0 := by linarith
  have : 0 < (1 - d 0 - ε) * t := mul_pos (by dsimp [ε]; linarith) ht
  linarith

/-- Every limiting subgradient `v ∈ ∂g(0)` for `ce2Problem.g` satisfies `1 ≤ v 0`. -/
theorem ce2Problem_limitingSubdiff_zero_ge_one {v : EuclideanSpace ℝ (Fin 1)}
    (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff ce2Problem.g 0) :
    1 ≤ v 0 := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hv
  rcases hv with ⟨_, _, u, d, hmem, _, hval, hd⟩
  have hg0 : (ce2Problem.g 0).toReal = 0 := by simp [ce2Problem]
  rw [hg0] at hval
  have hev_lt : ∀ᶠ n in atTop, (ce2Problem.g (u n)).toReal < 1 / 2 :=
    hval.eventually (Iio_mem_nhds (by norm_num))
  have hev_ge : ∀ᶠ n in atTop, (1 : ℝ) ≤ d n 0 := by
    filter_upwards [hev_lt] with n hn
    have hun : u n 0 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      rw [ce2Problem_g_of_pos hpos, EReal.toReal_coe] at hn
      linarith
    exact ce2_frechetSubdiff_ge_one hun (hmem n)
  have hd0 : Tendsto (fun n ↦ d n 0) atTop (𝓝 (v 0)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto v).comp hd
  exact ge_of_tendsto hd0 hev_ge

/-- Disproof of stationarity of limit points when `g` is merely lower semicontinuous and
discontinuous at the limit point: `0` is the limit of `(ce2X, ce2Y, ce2Lam)`, yet `(0, 0)` is
not a KKT point of `ce2Problem`. -/
theorem counterexample_theorem1_lsc_noncontinuous :
    ¬ ce2Problem.IsKKTPoint 0 0 := by
  rw [ConstrainedOptProblem.isKKTPoint_iff]
  rintro ⟨lamStar, h⟩
  rw [ConstrainedOptProblem.isKKTWith_iff] at h
  obtain ⟨_, _, _, _, _, hsub, _, _⟩ := h
  have hgf : gradient ce2Problem.f (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    dsimp only [ce2Problem]; exact gradient_half_norm_sq 0
  have hdF : fderiv ℝ ce2Problem.F (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    dsimp only [ce2Problem]; exact fderiv_const_zero 0
  rw [hgf, hdF, map_zero, zero_apply, neg_zero, sub_zero] at hsub
  have h1 := ce2Problem_limitingSubdiff_zero_ge_one hsub
  simp only [PiLp.zero_apply] at h1
  linarith

end Counterexample2

/-! ### Erratum R1/R2: Nonconvex Compact Sets in Remark 1 and Remark 2 -/

section CounterexampleRemark12

/-- Nonconvex two-point compact subset `{0, e₀} ⊆ ℝ¹`. -/
noncomputable def ceRS : Set (EuclideanSpace ℝ (Fin 1)) := {0, EuclideanSpace.single 0 1}

private lemma ceRS_mem_iff (z : EuclideanSpace ℝ (Fin 1)) :
    z ∈ ceRS ↔ z = 0 ∨ z = EuclideanSpace.single 0 1 := by
  simp [ceRS]

/-- One-dimensional constrained problem with `f = 0`, `g = δ_{ceRS}`, `h(y) = 3 y₀² - 2 y₀³`,
`F(x) = (x₀ + 99 (3 x₀² - 2 x₀³)) e₀`, `G = [1]`, and `Y = ℝ`. On the nonconvex compact set
`ceRS = {0, e₀}`, `∇h` and `DF` are `0`-Lipschitz (hence `1/10`-Lipschitz), while `ψ_ρ` and `h`
violate Remark 1's `psiLipConst` and Remark 2's `2 L_h`, `2 L_ψ` majorization bounds. -/
noncomputable def ceRProblem : ConstrainedOptProblem 1 1 1 where
  f := fun _ ↦ 0
  g := VariationalAnalysis.charIndicator ceRS
  h := fun y ↦ 3 * (y 0) ^ 2 - 2 * (y 0) ^ 3
  F := fun x ↦ (x 0 + 99 * (3 * (x 0) ^ 2 - 2 * (x 0) ^ 3)) • EuclideanSpace.single 0 1
  G := !![(1 : ℝ)]
  Y := Set.univ

private lemma ceRProblem_grad_h (y : EuclideanSpace ℝ (Fin 1)) :
    gradient ceRProblem.h y = (6 * y 0 - 6 * (y 0) ^ 2) • EuclideanSpace.single 0 1 := by
  have hgrad : HasGradientAt ceRProblem.h
      ((6 * y 0 - 6 * (y 0) ^ 2) • EuclideanSpace.single 0 1) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    dsimp only [ceRProblem]
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
    have hfd := ((hproj.pow 2).const_mul 3).sub ((hproj.pow 3).const_mul 2)
    convert hfd using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply, eucl1_inner]
    ring
  exact hgrad.gradient

private lemma ceRProblem_grad_h_eq_zero {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ ceRS) :
    gradient ceRProblem.h y = 0 := by
  rw [ceRProblem_grad_h]
  rcases (ceRS_mem_iff y).1 hy with rfl | rfl <;> simp

private lemma ceRProblem_fderiv_F (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ ceRProblem.F x =
      (1 + 99 * (6 * x 0 - 6 * (x 0) ^ 2)) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  dsimp only [ceRProblem]
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  have hpoly := hproj.add (((((hproj.pow 2).const_mul 3).sub
    ((hproj.pow 3).const_mul 2))).const_mul 99)
  have hfd := hpoly.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  convert hfd.fderiv using 1
  ext v i
  fin_cases i
  simp [nsmul_eq_mul]
  ring

private lemma ceRProblem_fderiv_F_eq_id {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ ceRS) :
    fderiv ℝ ceRProblem.F x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [ceRProblem_fderiv_F]
  rcases (ceRS_mem_iff x).1 hx with rfl | rfl <;> simp

private lemma ceRProblem_matrixCLM_G :
    matrixCLM ceRProblem.G = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  ext y i
  fin_cases i
  dsimp only [ceRProblem]
  rw [matrixCLM_one_one_smul, one_smul, ContinuousLinearMap.id_apply]

/-- `ceRS` is compact. -/
theorem ceRProblem_compact : IsCompact ceRS := by
  simp [ceRS]

/-- `ceRProblem.g = δ_{ceRS}` is lower semicontinuous. -/
theorem ceRProblem_g_lowerSemicontinuous : LowerSemicontinuous ceRProblem.g := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  rcases le_or_gt (0 : EReal) c with hc0 | hc0
  · rcases eq_or_ne c ⊤ with rfl | htop
    · convert isClosed_univ using 1
      ext x; simp
    · have hsub : ceRProblem.g ⁻¹' Iic c = ceRS := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, ceRProblem]
        by_cases hx : x ∈ ceRS
        · rw [VariationalAnalysis.charIndicator_of_mem hx]
          simp [hc0, hx]
        · rw [VariationalAnalysis.charIndicator_of_notMem hx]
          simp [htop, hx]
      rw [hsub]
      exact ceRProblem_compact.isClosed
  · have hsub : ceRProblem.g ⁻¹' Iic c = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le,
        ceRProblem]
      by_cases hx : x ∈ ceRS
      · rw [VariationalAnalysis.charIndicator_of_mem hx]
        exact hc0
      · rw [VariationalAnalysis.charIndicator_of_notMem hx]
        exact hc0.trans_le le_top
    rw [hsub]
    exact isClosed_empty

/-- `ceRProblem.g = δ_{ceRS}` is prox-bounded (of order `2`). -/
theorem ceRProblem_g_proxBounded : VariationalAnalysis.IsHighOrderProxBounded ceRProblem.g 2 := by
  dsimp only [ceRProblem]
  rw [VariationalAnalysis.isHighOrderProxBounded_iff_pos_threshold,
    VariationalAnalysis.highOrderProxThreshold_eq_top_of_bddBelow (c := 0) two_pos
      (fun y ↦ by simpa using VariationalAnalysis.charIndicator_nonneg ceRS y)]
  exact ENNReal.zero_lt_top

/-- The feasible set of `ceRProblem` is nonempty (`(0, 0)` is feasible). -/
theorem ceRProblem_feasible_nonempty : ∃ x y, ceRProblem.IsFeasible x y := by
  refine ⟨0, 0, ?_⟩
  rw [ConstrainedOptProblem.isFeasible_iff]
  refine ⟨?_, trivial, ?_⟩
  · have hmem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ceRS := by simp [ceRS]
    simp [Convex.mem_effectiveDomain_iff, ceRProblem, VariationalAnalysis.charIndicator_of_mem hmem]
  · simp [ConstrainedOptProblem.residual_def, ceRProblem]

/-- The objective value of `ceRProblem` is bounded below by `0` on the feasible set (hence its
optimal value is finite). -/
theorem ceRProblem_optVal_bddBelow :
    ∀ x y, ceRProblem.IsFeasible x y → ((0 : ℝ) : EReal) ≤ ceRProblem.objVal x y := by
  intro x y hfeas
  rw [ConstrainedOptProblem.isFeasible_iff] at hfeas
  rcases hfeas with ⟨hx_dom, _, hres⟩
  have hx_mem : x ∈ ceRS := by
    by_contra hx
    rw [Convex.mem_effectiveDomain_iff] at hx_dom
    exact hx_dom.2 (by simp [ceRProblem, VariationalAnalysis.charIndicator_of_notMem hx])
  have hy_eq : y = -ceRProblem.F x := by
    rw [ConstrainedOptProblem.residual_def, ceRProblem_matrixCLM_G,
      ContinuousLinearMap.id_apply] at hres
    exact eq_neg_of_add_eq_zero_right hres
  rw [ConstrainedOptProblem.objVal_def]
  simp only [ceRProblem, zero_add, VariationalAnalysis.charIndicator_of_mem hx_mem, add_zero]
  rw [EReal.coe_le_coe_iff, hy_eq]
  rcases (ceRS_mem_iff x).1 hx_mem with rfl | rfl
  · simp [ceRProblem]
  · simp only [ceRProblem, PiLp.neg_apply, PiLp.smul_apply, PiLp.single_apply, ite_true,
      one_pow, mul_one, smul_eq_mul]
    norm_num

/-- Global `C¹` smoothness of `ceRProblem.f`, `ceRProblem.h`, and `ceRProblem.F`. -/
theorem ceRProblem_contDiff :
    ContDiff ℝ 1 ceRProblem.f ∧ ContDiff ℝ 1 ceRProblem.h ∧ ContDiff ℝ 1 ceRProblem.F := by
  have hproj : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have hcubic : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦
      3 * (z 0) ^ 2 - 2 * (z 0) ^ 3) :=
    (contDiff_const.mul (hproj.pow 2)).sub (contDiff_const.mul (hproj.pow 3))
  refine ⟨contDiff_const, hcubic, ?_⟩
  exact (hproj.add (contDiff_const.mul hcubic)).smul contDiff_const

/-- `ceRProblem` satisfies Assumption 1 (`SatisfiesSmoothAssump`) on `ceRS × ceRS` with
`σ = 1` and `L_f = L_h = L_F = 1 / 10`. -/
theorem ceRProblem_satisfiesSmoothAssump :
    ceRProblem.SatisfiesSmoothAssump ceRS ceRS 1 (1 / 10) (1 / 10) (1 / 10) where
  compact_Sx := ceRProblem_compact
  Sx_sub_dom := fun x hx ↦ by
    simp [Convex.mem_effectiveDomain_iff, ceRProblem, VariationalAnalysis.charIndicator_of_mem hx]
  compact_Sy := ceRProblem_compact
  Sy_sub_Y := fun _ _ ↦ trivial
  sigma_pos := one_pos
  Lf_pos := by norm_num
  Lh_pos := by norm_num
  LF_pos := by norm_num
  diff_f := fun x _ ↦ ceRProblem_contDiff.1.differentiable one_ne_zero x
  diff_h := fun y _ ↦ ceRProblem_contDiff.2.1.differentiable one_ne_zero y
  diff_F := fun x _ ↦ ceRProblem_contDiff.2.2.differentiable one_ne_zero x
  lip_grad_f := fun x _ x' _ ↦ by
    dsimp only [ceRProblem]
    rw [gradient_const_zero x, gradient_const_zero x', sub_self, norm_zero]
    positivity
  lip_grad_h := fun y hy y' hy' ↦ by
    rw [ceRProblem_grad_h_eq_zero hy, ceRProblem_grad_h_eq_zero hy', sub_self, norm_zero]
    positivity
  lip_fderiv_F := fun x hx x' hx' ↦ by
    rw [ceRProblem_fderiv_F_eq_id hx, ceRProblem_fderiv_F_eq_id hx', sub_self, norm_zero]
    positivity
  sigma_le := by
    change 1 ≤ (!![(1 : ℝ)]).transpose.minSingularValue
    rw [minSingularValue_one_one]

/-- Uniform Jacobian norm bound `‖DF(x)‖ ≤ 1` (`MF = 1`) on `ceRS`. -/
theorem ceRProblem_fderiv_F_bound {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ ceRS) :
    ‖fderiv ℝ ceRProblem.F x‖ ≤ 1 := by
  rw [ceRProblem_fderiv_F_eq_id hx, ContinuousLinearMap.norm_id]

/-- Uniform multiplier bound `‖λ + 1 • (F(x) + G y)‖ ≤ 102` (`Mw = 102`) on
`ceRS × ceRS × closedBall 0 1`. -/
theorem ceRProblem_mw_bound {x y lam : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ ceRS) (hy : y ∈ ceRS)
    (hlam : lam ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    ‖lam + (1 : ℝ) • ceRProblem.residual x y‖ ≤ 102 := by
  have hFx : ‖ceRProblem.F x‖ ≤ 100 := by
    rcases (ceRS_mem_iff x).1 hx with rfl | rfl
    · simp [ceRProblem]
    · simp only [ceRProblem, PiLp.single_apply, ite_true, one_pow, mul_one]
      rw [show (1 + 99 * (3 - 2) : ℝ) = 100 by norm_num, norm_smul,
        Real.norm_of_nonneg (by norm_num), PiLp.norm_single]
      norm_num
  have hy1 : ‖matrixCLM ceRProblem.G y‖ ≤ 1 := by
    rw [ceRProblem_matrixCLM_G, ContinuousLinearMap.id_apply]
    rcases (ceRS_mem_iff y).1 hy with rfl | rfl
    · simp
    · simp [PiLp.norm_single]
  have hlam1 : ‖lam‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hlam
  rw [one_smul, ConstrainedOptProblem.residual_def]
  have h1 := norm_add_le lam (ceRProblem.F x + matrixCLM ceRProblem.G y)
  have h2 := norm_add_le (ceRProblem.F x) (matrixCLM ceRProblem.G y)
  linarith

/-- Disproof of Remark 1's explicit `psiLipConst` Lipschitz bound without convexity of `Sx`:
on `ceRS × ceRS × closedBall 0 1`, `psiLipConst (1/10) (1/10) 1 102 1 = 183 / 10`, whereas
`‖∇_x ψ₁(e₀, 0, 0) - ∇_x ψ₁(0, 0, 0)‖ = 100 > 183 / 10`. -/
theorem counterexample_remark1_psiLipConst :
    ceRProblem.psiLipConst (1 / 10) (1 / 10) 1 102 1 = 183 / 10 ∧
      ceRProblem.psiLipConst (1 / 10) (1 / 10) 1 102 1 *
          ‖pdMk (n := 1) (p := 1) (m := 1) (EuclideanSpace.single 0 1) 0 0 - pdMk 0 0 0‖ <
        ‖ceRProblem.gradXPsiRho 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 0 -
          ceRProblem.gradXPsiRho 1 0 0 0‖ := by
  have hnormG : ‖matrixCLM ceRProblem.G‖ = 1 := by
    rw [ceRProblem_matrixCLM_G, ContinuousLinearMap.norm_id]
  have hL : ceRProblem.psiLipConst (1 / 10) (1 / 10) 1 102 1 = 183 / 10 := by
    rw [ConstrainedOptProblem.psiLipConst_def, hnormG]
    norm_num
  have hg1 : ceRProblem.gradXPsiRho 1 (EuclideanSpace.single 0 1) 0 0 =
      (100 : ℝ) • EuclideanSpace.single 0 1 := by
    rw [ConstrainedOptProblem.gradXPsiRho_def]
    have hgf : gradient ceRProblem.f (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 0 := by
      dsimp only [ceRProblem]; exact gradient_const_zero _
    have hdF : fderiv ℝ ceRProblem.F (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
        ContinuousLinearMap.id ℝ _ := ceRProblem_fderiv_F_eq_id (by simp [ceRS])
    rw [hgf, hdF, zero_add, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      ConstrainedOptProblem.residual_def, zero_add, one_smul]
    dsimp only [ceRProblem]
    simp only [map_zero, add_zero, PiLp.single_apply, ite_true, one_pow, mul_one]
    rw [show (1 + 99 * (3 - 2) : ℝ) = 100 by norm_num]
  have hg0 : ceRProblem.gradXPsiRho 1 0 0 0 = 0 := by
    rw [ConstrainedOptProblem.gradXPsiRho_def]
    have hgf : gradient ceRProblem.f (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
      dsimp only [ceRProblem]; exact gradient_const_zero _
    rw [hgf, ceRProblem_fderiv_F_eq_id (by simp [ceRS]), zero_add,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      ConstrainedOptProblem.residual_def]
    simp [ceRProblem]
  have hdz : ‖pdMk (n := 1) (p := 1) (m := 1)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 0 - pdMk 0 0 0‖ = 1 := by
    have hsq : ‖pdMk (n := 1) (p := 1) (m := 1)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 0 - pdMk 0 0 0‖ ^ 2 = 1 := by
      rw [pdMk_sub_pdMk, norm_pdMk_sq]
      simp [PiLp.norm_single]
    nlinarith [norm_nonneg (pdMk (n := 1) (p := 1) (m := 1)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 0 - pdMk 0 0 0)]
  have hgx : ‖ceRProblem.gradXPsiRho 1 (EuclideanSpace.single 0 1) 0 0 -
      ceRProblem.gradXPsiRho 1 0 0 0‖ = 100 := by
    rw [hg1, hg0, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num), PiLp.norm_single]
    norm_num
  refine ⟨hL, ?_⟩
  rw [hL, hdz, hgx]
  norm_num

/-- Disproof of Remark 2's quadratic majorization bound `h(y') - l_h(y'; y) ≤ (θ/4)‖y'-y‖²` for
`θ ≤ 2 L_h` on nonconvex compact `ceRS`: at `(0, e₀) ∈ ceRS × ceRS`, LHS is `1 > 1/20`. -/
theorem counterexample_remark2_theta_bound (θ : ℝ) (hθ : θ ≤ 2 * (1 / 10 : ℝ)) :
    θ / 4 * ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - 0‖ ^ 2 <
      ceRProblem.h (EuclideanSpace.single 0 1) -
        linearizeScalar ceRProblem.h (EuclideanSpace.single 0 1) 0 := by
  have h1 : ceRProblem.h (EuclideanSpace.single 0 1) = 1 := by
    dsimp only [ceRProblem]; simp; norm_num
  have h0 : linearizeScalar ceRProblem.h (EuclideanSpace.single 0 1) 0 = 0 := by
    rw [linearizeScalar_def, ceRProblem_grad_h_eq_zero (by simp [ceRS]), inner_zero_left, add_zero]
    dsimp only [ceRProblem]; simp
  have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - 0‖ ^ 2 = 1 := by
    simp [PiLp.norm_single]
  rw [h1, h0, hnorm]
  linarith

/-- Disproof of Remark 2's quadratic majorization bound `ψ_ρ - l_{ψ_ρ} ≤ (β/4)‖x'-x‖²` for
`β ≤ 2 L_ψ` on nonconvex compact `ceRS`: at `(0, e₀) ∈ ceRS × ceRS`, LHS is `5000 > 183/20`. -/
theorem counterexample_remark2_beta_bound (β : ℝ)
    (hβ : β ≤ 2 * ceRProblem.psiLipConst (1 / 10) (1 / 10) 1 102 1) :
    β / 4 * ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - 0‖ ^ 2 <
      ceRProblem.psiRho 1 (EuclideanSpace.single 0 1) 0 0 -
        ceRProblem.linearizePsi 1 (EuclideanSpace.single 0 1) 0 0 0 := by
  have hL := counterexample_remark1_psiLipConst.1
  have hpsi1 : ceRProblem.psiRho 1 (EuclideanSpace.single 0 1) 0 0 = 5000 := by
    rw [ConstrainedOptProblem.psiRho_def, ConstrainedOptProblem.residual_def]
    dsimp only [ceRProblem]
    simp only [map_zero, add_zero, inner_zero_left, zero_add, PiLp.single_apply, ite_true,
      one_pow, mul_one]
    rw [show (1 + 99 * (3 - 2) : ℝ) = 100 by norm_num, norm_smul,
      Real.norm_of_nonneg (by norm_num), PiLp.norm_single]
    norm_num
  have hlin0 : ceRProblem.linearizePsi 1 (EuclideanSpace.single 0 1) 0 0 0 = 0 := by
    rw [ConstrainedOptProblem.linearizePsi_def, ConstrainedOptProblem.psiRho_def,
      ConstrainedOptProblem.gradXPsiRho_def, ConstrainedOptProblem.residual_def]
    have hgf : gradient ceRProblem.f (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
      dsimp only [ceRProblem]; exact gradient_const_zero _
    rw [hgf, ceRProblem_fderiv_F_eq_id (by simp [ceRS])]
    simp [ceRProblem]
  have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - 0‖ ^ 2 = 1 := by
    simp [PiLp.norm_single]
  rw [hpsi1, hlin0, hnorm]
  rw [hL] at hβ
  linarith

end CounterexampleRemark12

end

end Papers.arxiv_2503_01060

