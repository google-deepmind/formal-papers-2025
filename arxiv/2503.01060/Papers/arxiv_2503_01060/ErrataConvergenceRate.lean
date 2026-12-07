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

public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2503_01060.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Source Discrepancy Counterexample: KL Convergence Rates (`arXiv:2503.01060v1`)

Compiling counterexample for the verified source discrepancies in Theorem 3 (`corollary`,
`revision1.tex:1146–1247`) of `arXiv:2503.01060v1` (`revision1.tex`):

- **`ce3Problem` (Erratum 5 — dropped leading constant `C` in the KL rate bound)**:
  `f(x) = 2 x₀²`, `g = 0`, `h = 0`, `F = 0`, `G = [1]`, `Y = ℝ`, with `x_k = (2⁻ᵏ, 10·2⁻ᵏ)`.
  All standing assumptions and the KL property with exponent `ν = 1/2` hold, yet the rate
  inequality without a leading multiplicative constant `C` fails for every `k₁ ≥ 1` and
  `cBar > 0`.

## Main declarations

- `ce3Problem`, `ce3X`, `ce3Y`, `ce3Lam`, `ce3Problem_isILADMMSeq`,
  `ce3Problem_satisfiesSmoothAssump`, `ce3Problem_hasLipschitzNormalCone`,
  `ce3Problem_hasUniformTransversality`, `ce3_rhoThreshold_le`, `ce3_mem_compact`,
  `ce3_tendsto_zero`, `ce3Problem_satisfiesSubdiffKLOn`, `ce3_kl_mem_nhds`,
  `counterexample_theorem3_dropped_const`.

## Source correspondence

Corresponds to Theorem 3 (`corollary`, `revision1.tex:1146–1247`) of `arXiv:2503.01060v1`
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

private lemma minSingularValue_one_one_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    (!![c]).transpose.minSingularValue = c := by
  rw [matrix_one_one_transpose, Matrix.minSingularValue_def, Fintype.card_fin]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by
    simp [finrank_euclideanSpace]
  have hunit : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  have hsing := (!![c]).toEuclideanLin.singularValues_eq_single_of_finrank_eq_one hfin hunit
  have h0 : (!![c]).toEuclideanLin.singularValues 0 =
      ‖(!![c]).toEuclideanLin (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ := by
    rw [hsing, Finsupp.single_eq_same]
  have happ : (!![c]).toEuclideanLin (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    simpa [matrixCLM_apply] using matrixCLM_one_one_smul c (EuclideanSpace.single 0 1)
  rw [h0, happ, norm_smul, Real.norm_of_nonneg hc, hunit, mul_one]

private lemma gradient_const_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) :
    gradient (fun _ : E ↦ (0 : ℝ)) x = 0 := by
  have h : HasGradientAt (fun _ : E ↦ (0 : ℝ)) (0 : E) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const (0 : ℝ) x
  exact h.gradient

private lemma fderiv_const_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) :
    fderiv ℝ (fun _ : E ↦ (0 : F)) x = 0 :=
  (hasFDerivAt_const (0 : F) x).fderiv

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

private lemma eucl2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma eucl2_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma real_rpow_neg_half {t : ℝ} (ht : 0 < t) :
    t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
  rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow]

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
    (P : ConstrainedOptProblem n 1 1) {c : ℝ} (hc : 0 < c) (hG : P.G = !![c])
    (hY : P.Y = Set.univ) (Sy : Set (EuclideanSpace ℝ (Fin 1))) :
    P.HasUniformTransversality Sy c := by
  rw [ConstrainedOptProblem.hasUniformTransversality_iff]
  refine ⟨hc, fun y _ lam v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  rw [hY, VariationalAnalysis.innerLimitingNormalCone_univ] at hv₁ hv₂
  rw [Set.mem_singleton_iff] at hv₁ hv₂
  subst hv₁ hv₂
  rw [hG, matrix_one_one_transpose, matrixCLM_one_one_smul]
  simp [norm_smul, Real.norm_of_nonneg hc.le]

/-! ### Erratum 5: Counterexample to KL Convergence Rate Without Leading Constant `C` -/

section Counterexample3

/-- Two-dimensional first-block problem with `f(x) = 2 (x 0)²`, `g = 0`, `h = 0`, `F = 0`,
`G = [1]`, and `Y = ℝ`. -/
noncomputable def ce3Problem : ConstrainedOptProblem 2 1 1 where
  f := fun x ↦ 2 * (x 0) ^ 2
  g := fun _ ↦ (0 : EReal)
  h := fun _ ↦ 0
  F := fun _ ↦ 0
  G := !![(1 : ℝ)]
  Y := Set.univ

/-- First primal iterate sequence `x_k = (2⁻ᵏ, 10 · 2⁻ᵏ)` for `ce3Problem`. -/
noncomputable def ce3X (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 10 * (2 : ℝ) ^ (-(k : ℤ))]

/-- Second primal iterate sequence `y_k = 0` for `ce3Problem`. -/
def ce3Y (_k : ℕ) : EuclideanSpace ℝ (Fin 1) := 0

/-- Dual iterate sequence `λ_k = 0` for `ce3Problem`. -/
def ce3Lam (_k : ℕ) : EuclideanSpace ℝ (Fin 1) := 0

private lemma ce3X_apply_zero (k : ℕ) : ce3X k 0 = (2 : ℝ) ^ (-(k : ℤ)) := rfl
private lemma ce3X_apply_one (k : ℕ) : ce3X k 1 = 10 * (2 : ℝ) ^ (-(k : ℤ)) := rfl

private lemma ce3X_succ_zero (k : ℕ) : ce3X (k + 1) 0 = (1 / 2 : ℝ) * ce3X k 0 := by
  rw [ce3X_apply_zero, ce3X_apply_zero]
  have h1 : (-(↑(k + 1) : ℤ)) = (-(k : ℤ)) - 1 := by push_cast; omega
  rw [h1, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring

private lemma ce3X_succ_one (k : ℕ) : ce3X (k + 1) 1 = (1 / 2 : ℝ) * ce3X k 1 := by
  rw [ce3X_apply_one, ce3X_apply_one]
  have h1 : (-(↑(k + 1) : ℤ)) = (-(k : ℤ)) - 1 := by push_cast; omega
  rw [h1, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring

private lemma ce3Problem_hasGradientAt_f (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ce3Problem.f (WithLp.toLp 2 ![4 * x 0, 0]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  dsimp only [ce3Problem]
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have hpow := (hproj.pow 2).const_mul (2 : ℝ)
  convert hpow using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, eucl2_inner, smul_apply, PiLp.proj_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma ce3Problem_grad_f (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ce3Problem.f x = WithLp.toLp 2 ![4 * x 0, 0] :=
  (ce3Problem_hasGradientAt_f x).gradient

private lemma ce3Problem_linAugLag_zero (x xBar : EuclideanSpace ℝ (Fin 2)) :
    ce3Problem.linAugLag 2500 x 0 0 xBar 0 =
      ((2 * (xBar 0) ^ 2 + 4 * xBar 0 * (x 0 - xBar 0) : ℝ) : EReal) := by
  rw [ConstrainedOptProblem.linAugLag_def]
  have hgf := ce3Problem_grad_f xBar
  have hgh : gradient ce3Problem.h (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    dsimp only [ce3Problem]; exact gradient_const_zero 0
  have hdF : fderiv ℝ ce3Problem.F xBar = 0 := by
    dsimp only [ce3Problem]; exact fderiv_const_zero xBar
  have hlinf : linearizeScalar ce3Problem.f x xBar =
      2 * (xBar 0) ^ 2 + 4 * xBar 0 * (x 0 - xBar 0) := by
    rw [linearizeScalar_def, hgf, eucl2_inner]
    change 2 * (xBar 0) ^ 2 + (4 * xBar 0 * (x 0 - xBar 0) + 0 * (x 1 - xBar 1)) = _
    ring
  have hlinh : linearizeScalar ce3Problem.h 0 0 = 0 := by
    rw [linearizeScalar_def, hgh]; simp [ce3Problem]
  have hlinF : linearizeMap ce3Problem.F x xBar = 0 := by
    rw [linearizeMap_def, hdF]; simp [ce3Problem]
  rw [hlinf, hlinh, hlinF]
  simp [ce3Problem]

/-- The sequence `(ce3X, ce3Y, ce3Lam)` satisfies all fields of `IsILADMMSeq` for `ce3Problem`. -/
theorem ce3Problem_isILADMMSeq :
    ce3Problem.IsILADMMSeq 2500 (12 / 101) 32 (12 / 101) 32 1
      ce3X ce3Y ce3Lam (fun _ ↦ 12 / 101) (fun _ ↦ 32) where
  rho_pos := by norm_num
  beta0_pos := by norm_num
  theta0_pos := by norm_num
  alpha_pos := one_pos
  mem_dom := fun _ ↦ by simp [Convex.mem_effectiveDomain_iff, ce3Problem]
  mem_Y := fun _ ↦ trivial
  beta_bounds := fun _ ↦ ⟨le_rfl, le_rfl⟩
  theta_bounds := fun _ ↦ ⟨le_rfl, le_rfl⟩
  step4_inexact := fun k ↦ by
    set a : ℝ := (2 : ℝ) ^ (-(k : ℤ))
    set s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![398 / 101 * a, -60 / 101 * a]
    set q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x' ↦
      2 * (ce3X k 0) ^ 2 + 4 * ce3X k 0 * (x' 0 - ce3X k 0) +
        (12 / 101 : ℝ) / 2 * ‖x' - ce3X k‖ ^ 2
    have hfun : (fun x' ↦ ce3Problem.linAugLag 2500 x' (ce3Y k) (ce3Lam k) (ce3X k) (ce3Y k) +
        (((12 / 101 : ℝ) / 2 * ‖x' - ce3X k‖ ^ 2 : ℝ) : EReal)) = fun x' ↦ (q x' : EReal) := by
      ext x'
      change ce3Problem.linAugLag 2500 x' 0 0 (ce3X k) 0 + _ = _
      rw [ce3Problem_linAugLag_zero, ← EReal.coe_add]
    have hder : HasFDerivAt q (innerSL ℝ s) (ce3X (k + 1)) := by
      have hproj : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 2) ↦ x' 0)
          (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) (ce3X (k + 1)) :=
        (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
      have hlin : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 2) ↦
            2 * (ce3X k 0) ^ 2 + 4 * ce3X k 0 * (x' 0 - ce3X k 0))
          ((4 * ce3X k 0) • (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0)) (ce3X (k + 1)) := by
        simpa using ((hproj.sub_const (ce3X k 0)).const_mul (4 * ce3X k 0)).const_add
          (2 * (ce3X k 0) ^ 2)
      have hsub : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 2) ↦ x' - ce3X k)
          (ContinuousLinearMap.id ℝ _) (ce3X (k + 1)) :=
        (hasFDerivAt_id _).sub_const _
      have hsq := ((hasStrictFDerivAt_norm_sq (ce3X (k + 1) - ce3X k)).hasFDerivAt.comp
        (ce3X (k + 1)) hsub).const_mul ((12 / 101 : ℝ) / 2)
      have hsum := hlin.add hsq
      convert hsum using 1
      · rfl
      · ext v
        simp only [innerSL_apply_apply, eucl2_inner, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, PiLp.proj_apply,
          smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, PiLp.sub_apply, ce3X_succ_zero,
          ce3X_succ_one, ce3X_apply_zero, ce3X_apply_one]
        change (398 / 101 * a) * v 0 + (-60 / 101 * a) * v 1 =
          4 * a * v 0 + 12 / 101 / 2 * (2 * ((1 / 2 * a - a) * v 0 +
            (1 / 2 * (10 * a) - 10 * a) * v 1))
        ring
    have hsmem : s ∈ VariationalAnalysis.innerLimitingSubdiff (fun x' ↦ (q x' : EReal))
        (ce3X (k + 1)) := by
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
      refine VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ ?_
      rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff]
      intro ε hε
      filter_upwards [hder.isLittleO.bound hε] with y hy
      rw [Real.norm_eq_abs] at hy
      linarith [(abs_le.1 hy).1]
    refine ⟨s, hfun.symm ▸ hsmem, ?_⟩
    rw [one_mul]
    have hsq : ‖s‖ ^ 2 ≤ ‖ce3X (k + 1) - ce3X k‖ ^ 2 := by
      rw [eucl2_norm_sq, eucl2_norm_sq, PiLp.sub_apply, PiLp.sub_apply,
        ce3X_succ_zero, ce3X_succ_one, ce3X_apply_zero, ce3X_apply_one]
      change (398 / 101 * a) ^ 2 + (-60 / 101 * a) ^ 2 ≤
        (1 / 2 * a - a) ^ 2 + (1 / 2 * (10 * a) - 10 * a) ^ 2
      nlinarith [sq_nonneg a]
    nlinarith [norm_nonneg s, norm_nonneg (ce3X (k + 1) - ce3X k)]
  step4_curv := fun k ↦ by
    have hdF : fderiv ℝ ce3Problem.F (ce3X k) = 0 := by
      dsimp only [ce3Problem]; exact fderiv_const_zero (ce3X k)
    have hgf := ce3Problem_grad_f (ce3X k)
    change ce3Problem.psiRho 2500 (ce3X (k + 1)) 0 0 -
        ce3Problem.linearizePsi 2500 (ce3X (k + 1)) 0 0 (ce3X k) ≤
      12 / 101 / 4 * ‖ce3X (k + 1) - ce3X k‖ ^ 2
    rw [ConstrainedOptProblem.linearizePsi_def, ConstrainedOptProblem.psiRho_def,
      ConstrainedOptProblem.psiRho_def, ConstrainedOptProblem.gradXPsiRho_def,
      ConstrainedOptProblem.residual_def, ConstrainedOptProblem.residual_def, hdF, hgf]
    simp only [ce3Problem, map_zero, add_zero, inner_zero_left, norm_zero, zero_pow two_ne_zero,
      mul_zero, zero_apply]
    rw [eucl2_inner, eucl2_norm_sq, PiLp.sub_apply, PiLp.sub_apply,
      ce3X_succ_zero, ce3X_succ_one, ce3X_apply_zero, ce3X_apply_one]
    set a : ℝ := (2 : ℝ) ^ (-(k : ℤ))
    change 2 * (1 / 2 * a) ^ 2 - (2 * a ^ 2 + (4 * a * (1 / 2 * a - a) +
        0 * (1 / 2 * (10 * a) - 10 * a))) ≤
      12 / 101 / 4 * ((1 / 2 * a - a) ^ 2 + (1 / 2 * (10 * a) - 10 * a) ^ 2)
    nlinarith [sq_nonneg a]
  step4_descent := fun k ↦ by
    change ce3Problem.linAugLag 2500 (ce3X (k + 1)) 0 0 (ce3X k) 0 + _ ≤
      ce3Problem.linAugLag 2500 (ce3X k) 0 0 (ce3X k) 0
    rw [ce3Problem_linAugLag_zero, ce3Problem_linAugLag_zero, ← EReal.coe_add,
      EReal.coe_le_coe_iff, eucl2_norm_sq, PiLp.sub_apply, PiLp.sub_apply,
      ce3X_succ_zero, ce3X_succ_one, ce3X_apply_zero, ce3X_apply_one]
    set a : ℝ := (2 : ℝ) ^ (-(k : ℤ))
    nlinarith [sq_nonneg a]
  step5_min := fun k y' _ ↦ by
    change ce3Problem.linAugLag 2500 (ce3X (k + 1)) 0 0 (ce3X (k + 1)) 0 + _ ≤
      ce3Problem.linAugLag 2500 (ce3X (k + 1)) y' 0 (ce3X (k + 1)) 0 + _
    have hdF : fderiv ℝ ce3Problem.F (ce3X (k + 1)) = 0 := by
      dsimp only [ce3Problem]; exact fderiv_const_zero (ce3X (k + 1))
    have hgh : gradient ce3Problem.h (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
      dsimp only [ce3Problem]; exact gradient_const_zero 0
    have hlinF : linearizeMap ce3Problem.F (ce3X (k + 1)) (ce3X (k + 1)) = 0 := by
      rw [linearizeMap_def, hdF]; simp [ce3Problem]
    have hlinh : ∀ y : EuclideanSpace ℝ (Fin 1), linearizeScalar ce3Problem.h y 0 = 0 :=
      fun y ↦ by
      rw [linearizeScalar_def, hgh]; simp [ce3Problem]
    rw [ConstrainedOptProblem.linAugLag_def, ConstrainedOptProblem.linAugLag_def,
      hlinF, hlinh 0, hlinh y']
    simp only [ce3Problem, ce3Y, zero_add, add_zero, sub_self, inner_zero_left, norm_zero,
      zero_pow two_ne_zero, mul_zero, matrixCLM_one_one_smul, one_smul]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg ‖y'‖]
  step5_curv := fun _ ↦ by simp [ce3Y, ce3Problem, linearizeScalar_self]
  step6_dual := fun k ↦ by simp [ce3Lam, ce3Y, ConstrainedOptProblem.residual_def, ce3Problem]

/-- `ce3Problem` satisfies the smoothness and full-row-rank assumption on
`closedBall 0 20 × closedBall 0 1` with `σ = 1`, `Lf = 4`, `Lh = 16`, `LF = 1`
(compatible with Remark 2's `θ = 32 ≤ 2 L_h`). -/
theorem ce3Problem_satisfiesSmoothAssump :
    ce3Problem.SatisfiesSmoothAssump
      (Metric.closedBall 0 20) (Metric.closedBall 0 1) 1 4 16 1 where
  compact_Sx := isCompact_closedBall 0 20
  Sx_sub_dom := fun _ _ ↦ by simp [Convex.mem_effectiveDomain_iff, ce3Problem]
  compact_Sy := isCompact_closedBall 0 1
  Sy_sub_Y := fun _ _ ↦ trivial
  sigma_pos := one_pos
  Lf_pos := by norm_num
  Lh_pos := by norm_num
  LF_pos := one_pos
  diff_f := fun x _ ↦ (ce3Problem_hasGradientAt_f x).differentiableAt
  diff_h := fun _ _ ↦ differentiableAt_const _
  diff_F := fun _ _ ↦ differentiableAt_const _
  lip_grad_f := fun x _ x' _ ↦ by
    rw [ce3Problem_grad_f x, ce3Problem_grad_f x']
    have hsq : ‖WithLp.toLp 2 ![4 * x 0, (0 : ℝ)] - WithLp.toLp 2 ![4 * x' 0, (0 : ℝ)]‖ ^ 2 ≤
        (4 * ‖x - x'‖) ^ 2 := by
      rw [eucl2_norm_sq, mul_pow, eucl2_norm_sq]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (x 1 - x' 1)]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![4 * x 0, (0 : ℝ)] -
      WithLp.toLp 2 ![4 * x' 0, (0 : ℝ)]), norm_nonneg (x - x')]
  lip_grad_h := fun y _ y' _ ↦ by
    dsimp only [ce3Problem]
    rw [gradient_const_zero y, gradient_const_zero y', sub_self, norm_zero]
    positivity
  lip_fderiv_F := fun x _ x' _ ↦ by
    dsimp only [ce3Problem]; rw [fderiv_const_zero x, fderiv_const_zero x']; simp [norm_nonneg]
  sigma_le := by
    change 1 ≤ (!![(1 : ℝ)]).transpose.minSingularValue
    rw [minSingularValue_one_one_of_nonneg zero_le_one]

/-- `ce3Problem.Y = Set.univ` satisfies `HasLipschitzNormalCone` with constant `1`. -/
theorem ce3Problem_hasLipschitzNormalCone :
    HasLipschitzNormalCone ce3Problem.Y (boundedNormalConeBall ce3Problem.Y 1) 1 :=
  hasLipschitzNormalCone_univ

/-- `ce3Problem` satisfies uniform normal-cone transversality on `closedBall 0 1` with `σ = 1`. -/
theorem ce3Problem_hasUniformTransversality :
    ce3Problem.HasUniformTransversality (Metric.closedBall 0 1) 1 :=
  hasUniformTransversality_univ_one_one ce3Problem one_pos rfl rfl (Metric.closedBall 0 1)

/-- Penalty-threshold satisfaction `rhoThreshold 32 16 1 32 1 = 2304 ≤ 2500`. -/
theorem ce3_rhoThreshold_le : rhoThreshold 32 16 1 32 1 ≤ 2500 := by
  rw [rhoThreshold_def]; norm_num

/-- Every iterate `(ce3X k, ce3Y k)` lies in `closedBall 0 20 × closedBall 0 1`. -/
theorem ce3_mem_compact (k : ℕ) :
    ce3X k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 20 ∧
      ce3Y k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  refine ⟨?_, by simp [ce3Y]⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hpow : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hsq : ‖ce3X k‖ ^ 2 ≤ 20 ^ 2 := by
    rw [eucl2_norm_sq, ce3X_apply_zero, ce3X_apply_one]
    have hnn : 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) := by positivity
    nlinarith
  nlinarith [norm_nonneg (ce3X k)]

private lemma two_zpow_neg (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

/-- The primal-dual sequence `(ce3X k, ce3Y k, ce3Lam k)` converges to `0`. -/
theorem ce3_tendsto_zero :
    Tendsto (fun k ↦ pdMk (ce3X k) (ce3Y k) (ce3Lam k)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun k ↦ ‖pdMk (ce3X k) (ce3Y k) (ce3Lam k)‖) =
      fun k ↦ Real.sqrt 101 * (1 / 2 : ℝ) ^ k := by
    ext k
    have hsq : ‖pdMk (ce3X k) (ce3Y k) (ce3Lam k)‖ ^ 2 =
        (Real.sqrt 101 * (1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [norm_pdMk_sq, ce3Y, ce3Lam, norm_zero, zero_pow two_ne_zero, add_zero, add_zero,
        eucl2_norm_sq, ce3X_apply_zero, ce3X_apply_one, mul_pow (Real.sqrt 101),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 101), two_zpow_neg]
      ring
    nlinarith [norm_nonneg (pdMk (ce3X k) (ce3Y k) (ce3Lam k)),
      mul_nonneg (Real.sqrt_nonneg 101) (pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) k)]
  rw [hnorm]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul (Real.sqrt 101)

private noncomputable def lyapCLM_pd {n p m : ℕ} :
    LyapunovSpace n p m →L[ℝ] PrimalDualSpace n p m :=
  (ContinuousLinearMap.fst ℝ (PrimalDualSpace n p m)
    (WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (PrimalDualSpace n p m)
      (WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) : LyapunovSpace n p m →L[ℝ] _))

private noncomputable def lyapCLM_tail {n p m : ℕ} :
    LyapunovSpace n p m →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) :=
  (ContinuousLinearMap.snd ℝ (PrimalDualSpace n p m)
    (WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ))).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (PrimalDualSpace n p m)
      (WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) : LyapunovSpace n p m →L[ℝ] _))

private noncomputable def lyapCLM_x0 {n p m : ℕ} (i : Fin n) :
    LyapunovSpace n p m →L[ℝ] ℝ :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)))).comp
      (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
          (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))) :
          PrimalDualSpace n p m →L[ℝ] _)).comp lyapCLM_pd))

private noncomputable def lyapCLM_y {n p m : ℕ} (i : Fin p) :
    LyapunovSpace n p m →L[ℝ] ℝ :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin p ↦ ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin m))).comp
      (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin p))
          (EuclideanSpace ℝ (Fin m)) :
          WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) →L[ℝ] _)).comp
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
            (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)))).comp
          (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
              (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))) :
              PrimalDualSpace n p m →L[ℝ] _)).comp lyapCLM_pd))))

private noncomputable def lyapCLM_lam {n p m : ℕ} (i : Fin m) :
    LyapunovSpace n p m →L[ℝ] ℝ :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m ↦ ℝ) i).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin m))).comp
      (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin p))
          (EuclideanSpace ℝ (Fin m)) :
          WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) →L[ℝ] _)).comp
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
            (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)))).comp
          (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
              (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))) :
              PrimalDualSpace n p m →L[ℝ] _)).comp lyapCLM_pd))))

private noncomputable def lyapCLM_yBar {n p m : ℕ} (i : Fin p) :
    LyapunovSpace n p m →L[ℝ] ℝ :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin p ↦ ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin p)) ℝ).comp
      (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin p)) ℝ :
          WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) →L[ℝ] _)).comp lyapCLM_tail))

private noncomputable def lyapCLM_gamma {n p m : ℕ} :
    LyapunovSpace n p m →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin p)) ℝ).comp
    (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin p)) ℝ :
        WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) →L[ℝ] _)).comp lyapCLM_tail)

private lemma lyapCLM_x0_apply {n p m : ℕ} (i : Fin n) (u : LyapunovSpace n p m) :
    lyapCLM_x0 i u = pdX (lyapZ u) i := rfl

private lemma lyapCLM_y_apply {n p m : ℕ} (i : Fin p) (u : LyapunovSpace n p m) :
    lyapCLM_y i u = pdY (lyapZ u) i := rfl

private lemma lyapCLM_lam_apply {n p m : ℕ} (i : Fin m) (u : LyapunovSpace n p m) :
    lyapCLM_lam i u = pdLam (lyapZ u) i := rfl

private lemma lyapCLM_yBar_apply {n p m : ℕ} (i : Fin p) (u : LyapunovSpace n p m) :
    lyapCLM_yBar i u = lyapYBar u i := rfl

private lemma lyapCLM_gamma_apply {n p m : ℕ} (u : LyapunovSpace n p m) :
    lyapCLM_gamma u = lyapGamma u := rfl

private noncomputable def ce3LyapReal (u : LyapunovSpace 2 1 1) : ℝ :=
  2 * (lyapCLM_x0 (0 : Fin 2) u) ^ 2 + lyapCLM_lam 0 u * lyapCLM_y 0 u +
    1250 * (lyapCLM_y 0 u) ^ 2 +
    lyapCLM_gamma u / 2 * (lyapCLM_y 0 u - lyapCLM_yBar 0 u) ^ 2

private lemma ce3Problem_lyapunovFun_eq (u : LyapunovSpace 2 1 1) :
    ce3Problem.lyapunovFun 2500 u = (ce3LyapReal u : EReal) := by
  rw [ConstrainedOptProblem.lyapunovFun_def, ConstrainedOptProblem.augLag_def,
    ConstrainedOptProblem.psiRho_def, ConstrainedOptProblem.residual_def]
  simp only [ce3Problem, VariationalAnalysis.charIndicator_of_mem (Set.mem_univ _),
    zero_add, add_zero, matrixCLM_one_one_smul, one_smul, ← EReal.coe_add]
  congr 1
  rw [ce3LyapReal, eucl1_inner, eucl1_norm_sq, eucl1_norm_sq, PiLp.sub_apply,
    lyapCLM_x0_apply, lyapCLM_lam_apply, lyapCLM_y_apply, lyapCLM_yBar_apply, lyapCLM_gamma_apply]
  ring

private lemma contDiff_ce3LyapReal : ContDiff ℝ 1 ce3LyapReal := by
  unfold ce3LyapReal
  have hx0 : ContDiff ℝ 1 (lyapCLM_x0 (n := 2) (p := 1) (m := 1) 0) := (lyapCLM_x0 0).contDiff
  have hy0 : ContDiff ℝ 1 (lyapCLM_y (n := 2) (p := 1) (m := 1) 0) := (lyapCLM_y 0).contDiff
  have hl0 : ContDiff ℝ 1 (lyapCLM_lam (n := 2) (p := 1) (m := 1) 0) := (lyapCLM_lam 0).contDiff
  have hyb0 : ContDiff ℝ 1 (lyapCLM_yBar (n := 2) (p := 1) (m := 1) 0) :=
    (lyapCLM_yBar 0).contDiff
  have hg : ContDiff ℝ 1 (lyapCLM_gamma (n := 2) (p := 1) (m := 1)) := lyapCLM_gamma.contDiff
  exact (((contDiff_const.mul (hx0.pow 2)).add (hl0.mul hy0)).add
    (contDiff_const.mul (hy0.pow 2))).add ((hg.div_const 2).mul ((hy0.sub hyb0).pow 2))

private lemma ce3LyapReal_gradVec_hasFDerivAt (u : LyapunovSpace 2 1 1) :
    let x0 := pdX (lyapZ u) 0
    let y0 := pdY (lyapZ u) 0
    let l0 := pdLam (lyapZ u) 0
    let yb0 := lyapYBar u 0
    let g0 := lyapGamma u
    let gradVec : LyapunovSpace 2 1 1 :=
      lyapMk (pdMk (WithLp.toLp 2 ![4 * x0, 0])
          ((l0 + 2500 * y0 + g0 * (y0 - yb0)) • EuclideanSpace.single 0 1)
          (y0 • EuclideanSpace.single 0 1))
        ((-g0 * (y0 - yb0)) • EuclideanSpace.single 0 1)
        ((y0 - yb0) ^ 2 / 2)
    HasFDerivAt ce3LyapReal (innerSL ℝ gradVec) u := by
  intro x0 y0 l0 yb0 g0 gradVec
  have hfun : ce3LyapReal = fun v : LyapunovSpace 2 1 1 ↦
      2 * (lyapCLM_x0 (0 : Fin 2) v) ^ 2 + lyapCLM_lam 0 v * lyapCLM_y 0 v +
        1250 * (lyapCLM_y 0 v) ^ 2 +
        (1 / 2 * lyapCLM_gamma v) * (lyapCLM_y 0 v - lyapCLM_yBar 0 v) ^ 2 := by
    ext v; unfold ce3LyapReal; ring
  rw [hfun]
  have hx0 := ((lyapCLM_x0 (n := 2) (p := 1) (m := 1) 0).hasFDerivAt (x := u).pow 2).const_mul 2
  have hly := (lyapCLM_lam (n := 2) (p := 1) (m := 1) 0).hasFDerivAt (x := u) |>.mul
    ((lyapCLM_y (n := 2) (p := 1) (m := 1) 0).hasFDerivAt (x := u))
  have hy0 := ((lyapCLM_y (n := 2) (p := 1) (m := 1) 0).hasFDerivAt (x := u).pow 2).const_mul 1250
  have hsub := ((lyapCLM_y (n := 2) (p := 1) (m := 1) 0).hasFDerivAt (x := u)).sub
    ((lyapCLM_yBar (n := 2) (p := 1) (m := 1) 0).hasFDerivAt (x := u))
  have hterm4 := ((lyapCLM_gamma (n := 2) (p := 1) (m := 1)).hasFDerivAt (x := u).const_mul
    (1 / 2 : ℝ)).mul (hsub.pow 2)
  have hsum := ((hx0.add hly).add hy0).add hterm4
  convert hsum using 1
  ext w
  rw [← lyapMk_eta w, ← pdMk_eta (lyapZ w), innerSL_apply_apply, inner_lyapMk, inner_pdMk,
    eucl2_inner, eucl1_inner, eucl1_inner, eucl1_inner]
  simp only [lyapZ_lyapMk, lyapYBar_lyapMk, lyapGamma_lyapMk, pdX_pdMk, pdY_pdMk,
    pdLam_pdMk, add_apply, smul_apply, sub_apply, Pi.sub_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, lyapCLM_x0_apply, lyapCLM_y_apply, lyapCLM_lam_apply, lyapCLM_yBar_apply,
    lyapCLM_gamma_apply, PiLp.smul_apply, PiLp.single_apply, ite_true, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change 4 * x0 * pdX (lyapZ w) 0 + 0 * pdX (lyapZ w) 1 +
      (l0 + 2500 * y0 + g0 * (y0 - yb0)) * pdY (lyapZ w) 0 + y0 * pdLam (lyapZ w) 0 +
      (-g0 * (y0 - yb0)) * lyapYBar w 0 + (y0 - yb0) ^ 2 / 2 * lyapGamma w =
    2 * (2 * x0 ^ (2 - 1) * pdX (lyapZ w) 0) +
      (l0 * pdY (lyapZ w) 0 + y0 * pdLam (lyapZ w) 0) +
      1250 * (2 * y0 ^ (2 - 1) * pdY (lyapZ w) 0) +
      (1 / 2 * g0 * (2 * (y0 - yb0) ^ (2 - 1) * (pdY (lyapZ w) 0 - lyapYBar w 0)) +
        (y0 - yb0) ^ 2 * (1 / 2 * lyapGamma w))
  ring

private lemma ce3LyapReal_grad_sq_ge {u : LyapunovSpace 2 1 1} (hγ : 4 ≤ lyapGamma u) :
    4 * ce3LyapReal u ≤ ‖fderiv ℝ ce3LyapReal u‖ ^ 2 := by
  set x0 : ℝ := pdX (lyapZ u) 0
  set y0 : ℝ := pdY (lyapZ u) 0
  set l0 : ℝ := pdLam (lyapZ u) 0
  set yb0 : ℝ := lyapYBar u 0
  set g0 : ℝ := lyapGamma u
  set a : ℝ := l0 + 2500 * y0 + g0 * (y0 - yb0)
  set b : ℝ := y0
  set c : ℝ := y0 - yb0
  set gradVec : LyapunovSpace 2 1 1 :=
    lyapMk (pdMk (WithLp.toLp 2 ![4 * x0, 0])
        (a • EuclideanSpace.single 0 1) (b • EuclideanSpace.single 0 1))
      ((-g0 * c) • EuclideanSpace.single 0 1)
      (c ^ 2 / 2)
  have hfderiv : fderiv ℝ ce3LyapReal u = innerSL ℝ gradVec :=
    (ce3LyapReal_gradVec_hasFDerivAt u).fderiv
  have hnorm : ‖fderiv ℝ ce3LyapReal u‖ = ‖gradVec‖ := by
    rw [hfderiv]
    exact (InnerProductSpace.toDual ℝ (LyapunovSpace 2 1 1)).norm_map gradVec
  have hv_sq : (4 * x0) ^ 2 + a ^ 2 + b ^ 2 + (-g0 * c) ^ 2 ≤ ‖fderiv ℝ ce3LyapReal u‖ ^ 2 := by
    rw [hnorm, norm_lyapMk_sq, norm_pdMk_sq, eucl2_norm_sq, eucl1_norm_sq, eucl1_norm_sq,
      eucl1_norm_sq]
    simp only [PiLp.smul_apply, PiLp.single_apply, ite_true, mul_one, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg ‖c ^ 2 / 2‖]
  have hl0_eq : l0 = a - 2500 * b - g0 * c := by dsimp [a, b, c]; ring
  have hval : ce3LyapReal u = 2 * x0 ^ 2 + a * b - 1250 * b ^ 2 - g0 * b * c + g0 / 2 * c ^ 2 := by
    rw [ce3LyapReal, lyapCLM_x0_apply, lyapCLM_lam_apply, lyapCLM_y_apply, lyapCLM_yBar_apply,
      lyapCLM_gamma_apply]
    change 2 * x0 ^ 2 + l0 * y0 + 1250 * y0 ^ 2 + g0 / 2 * (y0 - yb0) ^ 2 = _
    rw [hl0_eq]; dsimp [b, c]; ring
  have hsos :
      ((4 * x0) ^ 2 + a ^ 2 + b ^ 2 + (-g0 * c) ^ 2) -
        4 * (2 * x0 ^ 2 + a * b - 1250 * b ^ 2 - g0 * b * c + g0 / 2 * c ^ 2) =
      8 * x0 ^ 2 + (a - 2 * b) ^ 2 + 2 * (2 * b + g0 / 2 * c) ^ 2 + 4989 * b ^ 2 +
        1 / 2 * g0 * (g0 - 4) * c ^ 2 := by ring
  have hnonneg : 0 ≤ 1 / 2 * g0 * (g0 - 4) * c ^ 2 := by
    have hg0 : 0 ≤ g0 := by dsimp [g0]; linarith
    have hg4 : 0 ≤ g0 - 4 := by dsimp [g0]; linarith
    positivity
  rw [hval]
  nlinarith [hv_sq, hsos, hnonneg, sq_nonneg x0, sq_nonneg (a - 2 * b),
    sq_nonneg (2 * b + g0 / 2 * c), sq_nonneg b]

/-- The Lyapunov potential `ce3Problem.lyapunovFun 2500` satisfies the subdifferential KL
inequality on `{u | 4 ≤ lyapGamma u}` at level `0` with horizon `1` and desingularizing function
`s ↦ √s = TauCeti.lojasiewiczProfile (1/2) (1/2) s` (`ν = 1/2`). -/
theorem ce3Problem_satisfiesSubdiffKLOn :
    VariationalAnalysis.SatisfiesSubdiffKLOn (ce3Problem.lyapunovFun 2500)
      {u | 4 ≤ lyapGamma u} 0 1 (TauCeti.lojasiewiczProfile (1 / 2) (1 / 2)) := by
  refine ⟨TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos (by norm_num)
    ⟨by norm_num, by norm_num⟩, fun u hu _ _ hval ξ hξ ↦ ?_⟩
  have hfun : ce3Problem.lyapunovFun 2500 = fun w ↦ (ce3LyapReal w : EReal) :=
    funext ce3Problem_lyapunovFun_eq
  rw [hfun] at hξ hval ⊢
  rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
    contDiff_ce3LyapReal.contDiffAt, Set.mem_singleton_iff] at hξ
  subst hξ
  rw [EReal.toReal_coe] at hval ⊢
  rw [sub_zero]
  have hpos : 0 < ce3LyapReal u := hval.1
  rw [TauCeti.deriv_lojasiewiczProfile (by norm_num) hpos, real_rpow_neg_half hpos]
  have hgrad := ce3LyapReal_grad_sq_ge hu
  have hrt : 2 * Real.sqrt (ce3LyapReal u) ≤ ‖fderiv ℝ ce3LyapReal u‖ := by
    have hsq : (2 * Real.sqrt (ce3LyapReal u)) ^ 2 ≤ ‖fderiv ℝ ce3LyapReal u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpos.le]; linarith
    nlinarith [Real.sqrt_nonneg (ce3LyapReal u), norm_nonneg (fderiv ℝ ce3LyapReal u)]
  have hsr_pos : 0 < Real.sqrt (ce3LyapReal u) := Real.sqrt_pos.2 hpos
  calc (1 : ℝ) = (1 / 2) * (Real.sqrt (ce3LyapReal u))⁻¹ * (2 * Real.sqrt (ce3LyapReal u)) := by
        field_simp [hsr_pos.ne']
    _ ≤ (1 / 2) * (Real.sqrt (ce3LyapReal u))⁻¹ * ‖fderiv ℝ ce3LyapReal u‖ :=
        mul_le_mul_of_nonneg_left hrt (by positivity)

/-- The KL domain `{u | 4 ≤ lyapGamma u}` is a neighborhood of the limit Lyapunov point
`u* = lyapMk 0 0 8`. -/
theorem ce3_kl_mem_nhds :
    {u : LyapunovSpace 2 1 1 | 4 ≤ lyapGamma u} ∈ 𝓝 (lyapMk 0 0 8) := by
  have hcont : Continuous (fun u : LyapunovSpace 2 1 1 ↦ lyapGamma u) := by
    have heq : (fun u : LyapunovSpace 2 1 1 ↦ lyapGamma u) = lyapCLM_gamma :=
      funext fun u ↦ (lyapCLM_gamma_apply u).symm
    rw [heq]; exact lyapCLM_gamma.continuous
  exact Filter.mem_of_superset
    ((isOpen_lt continuous_const hcont).mem_nhds (by norm_num : (4 : ℝ) < 8))
    fun _ hu ↦ le_of_lt hu

/-- Disproof of the unscaled KL convergence rate bound without a leading constant `C` on
`ce3Problem`: for every `k₁ ≥ 1` and every `cBar > 0`, the claimed bound fails both at
`k = k₁` and at `k = k₁ + 1`. -/
theorem counterexample_theorem3_dropped_const (k₁ : ℕ) (_hk₁ : 1 ≤ k₁) (cBar : ℝ)
    (hcBar : 0 < cBar) :
    ∀ k, (k = k₁ ∨ k = k₁ + 1) →
      Real.sqrt (ce3Problem.lyapunovReal 2500 (ce3X k₁) 0 0 0 8) /
          Real.sqrt ((1 + cBar *
            (ce3Problem.lyapunovReal 2500 (ce3X k₁) 0 0 0 8) ^ (2 * (1 / 2 : ℝ) - 1)) ^
              (k - k₁)) <
        ‖pdMk (ce3X k) (ce3Y k) (ce3Lam k) - 0‖ := by
  set a : ℝ := (2 : ℝ) ^ (-(k₁ : ℤ))
  have ha : 0 < a := by positivity
  have hE : ce3Problem.lyapunovReal 2500 (ce3X k₁) 0 0 0 8 = 2 * a ^ 2 := by
    rw [ConstrainedOptProblem.lyapunovReal_def, ConstrainedOptProblem.augLagReal_def,
      ConstrainedOptProblem.psiRho_def, ConstrainedOptProblem.residual_def]
    simp [ce3Problem, ce3X_apply_zero, a]
  have hsqrtE : Real.sqrt (ce3Problem.lyapunovReal 2500 (ce3X k₁) 0 0 0 8) =
      Real.sqrt 2 * a := by
    rw [hE, Real.sqrt_mul (by norm_num), Real.sqrt_sq ha.le]
  have hexp : (2 * (1 / 2 : ℝ) - 1) = 0 := by norm_num
  have hnorm_k : ∀ m : ℕ, ‖pdMk (ce3X m) (ce3Y m) (ce3Lam m) - 0‖ =
      Real.sqrt 101 * (2 : ℝ) ^ (-(m : ℤ)) := by
    intro m
    rw [sub_zero]
    have hm : 0 < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
    have hsq : ‖pdMk (ce3X m) (ce3Y m) (ce3Lam m)‖ ^ 2 =
        (Real.sqrt 101 * (2 : ℝ) ^ (-(m : ℤ))) ^ 2 := by
      rw [norm_pdMk_sq, ce3Y, ce3Lam, norm_zero, zero_pow two_ne_zero, add_zero, add_zero,
        eucl2_norm_sq, ce3X_apply_zero, ce3X_apply_one, mul_pow (Real.sqrt 101),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 101)]
      ring
    nlinarith [norm_nonneg (pdMk (ce3X m) (ce3Y m) (ce3Lam m)),
      mul_nonneg (Real.sqrt_nonneg 101) hm.le]
  rintro k (hk | rfl)
  · rw [hk, hsqrtE, hnorm_k k₁, Nat.sub_self, pow_zero, Real.sqrt_one, div_one]
    have hlt : Real.sqrt 2 < Real.sqrt 101 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact mul_lt_mul_of_pos_right hlt ha
  · rw [hsqrtE, hnorm_k (k₁ + 1), Nat.add_sub_cancel_left, pow_one, hexp, Real.rpow_zero, mul_one]
    have hpow1 : (2 : ℝ) ^ (-(↑(k₁ + 1) : ℤ)) = a / 2 := by
      have h1 : (-(↑(k₁ + 1) : ℤ)) = (-(k₁ : ℤ)) - 1 := by push_cast; omega
      rw [h1, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; dsimp [a]; ring
    rw [hpow1]
    have hden_gt : (1 : ℝ) < Real.sqrt (1 + cBar) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + cBar) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hdiv_lt : Real.sqrt 2 * a / Real.sqrt (1 + cBar) < Real.sqrt 2 * a := by
      rw [div_lt_iff₀ (by positivity)]
      exact lt_mul_of_one_lt_right (mul_pos (Real.sqrt_pos.2 (by norm_num)) ha) hden_gt
    have hlt2 : Real.sqrt 2 < Real.sqrt 101 / 2 := by
      have hsq : (Real.sqrt 2) ^ 2 < (Real.sqrt 101 / 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 101]
    have hmul : Real.sqrt 2 * a < Real.sqrt 101 * (a / 2) := by
      calc Real.sqrt 2 * a < (Real.sqrt 101 / 2) * a := mul_lt_mul_of_pos_right hlt2 ha
        _ = Real.sqrt 101 * (a / 2) := by ring
    exact hdiv_lt.trans hmul

end Counterexample3

end

end Papers.arxiv_2503_01060
