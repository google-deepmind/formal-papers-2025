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
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2503_01060.ComplexityAndBacktracking
public import Papers.arxiv_2503_01060.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Intended-Domain Joint Non-Vacuity Witness for iL-ADMM (`arXiv:2503.01060v1`)

Intended-domain joint non-vacuity witness for the structured nonsmooth nonconvex iL-ADMM
convergence and rate theory on `ℝ¹ × ℝ²`, combining a nonconvex quadratic equality constraint
`F(x) + G y = (x 0)² - 1 + y 0 + y 1 = 0`, a nonsmooth objective `g(x) = |x 0|`, smooth
quadratics `f(x) = (1/2) (x 0)²` and `h(y) = (1/2) ‖y‖²`, full-row-rank `G = [1, 1]`, and a
proper closed linear subspace `Y = {y ∈ ℝ² | y 0 = 0}`. Verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_01060.witnessProblem`, `witnessKKTX`, `witnessKKTY`, `witnessKKTLam`:
  explicit problem instance and stationary KKT primal-dual triple.
- `Papers.arxiv_2503_01060.witnessProblem_Y_props`,
  `Papers.arxiv_2503_01060.witnessProblem_satisfiesSmoothAssump`,
  `Papers.arxiv_2503_01060.witnessProblem_hasUniformTransversality`,
  `Papers.arxiv_2503_01060.witnessProblem_hasLipschitzNormalCone`:
  properness/closedness of `Y`, smoothness and full row rank on compact `Sx × Sy`, uniform
  normal-cone transversality, and Lipschitz continuity of the truncated normal-cone map.
- `Papers.arxiv_2503_01060.witnessProblem_satisfiesCQ_feasible`,
  `Papers.arxiv_2503_01060.witnessProblem_satisfiesCQ_kkt`,
  `Papers.arxiv_2503_01060.witnessProblem_isKKTWith`,
  `Papers.arxiv_2503_01060.witnessProblem_isILADMMSeq`,
  `Papers.arxiv_2503_01060.witnessProblem_isBacktrackingSeq`:
  constraint qualification, KKT stationarity, and stationary iL-ADMM/backtracking trajectories.
- `Papers.arxiv_2503_01060.witnessProblem_satisfiesSubdiffKLOn`,
  `Papers.arxiv_2503_01060.witnessProblem_hasSubdiffLojasiewiczAt`,
  `Papers.arxiv_2503_01060.witnessProblem_joint_nonvacuity`:
  explicit subdifferential KL and Łojasiewicz exponent `1 / 2` verification and full joint
  non-vacuity summary across all standing and convergence-rate hypotheses.

## Source correspondence

Jointly witnesses the standing, stationarity, asymptotic, and KL convergence hypotheses across
Sections 1–4 of `arXiv:2503.01060v1` (`revision1.tex`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_01060

open Filter Set
open scoped RealInnerProductSpace Topology

public section

/-! ### Private Linear-Algebra, Coordinate, and Variational Helpers -/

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

private lemma eucl2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma eucl2_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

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

private lemma zero_mem_innerLimitingSubdiff_of_isLocalMin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} {x : H} (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤)
    (hmin : IsLocalMin φ x) :
    (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff φ x := by
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
  exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin hbot htop hmin

private lemma real_rpow_neg_half {t : ℝ} (ht : 0 < t) :
    t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
  rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow]

private lemma ereal_add_coe_add_coe (a : EReal) (b c : ℝ) :
    (a + (b : EReal)) + (c : EReal) = a + ((b + c : ℝ) : EReal) := by
  induction a with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, add_assoc]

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
  (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)))).comp
      (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
          (WithLp 2 (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))) :
          PrimalDualSpace n p m →L[ℝ] _)).comp lyapCLM_pd))

private noncomputable def lyapCLM_y {n p m : ℕ} (i : Fin p) :
    LyapunovSpace n p m →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin p ↦ ℝ) i).comp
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
  (PiLp.proj 2 (fun _ : Fin m ↦ ℝ) i).comp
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
  (PiLp.proj 2 (fun _ : Fin p ↦ ℝ) i).comp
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

private lemma frechetSubdiff_apply_zero_of_invariant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → EReal} {u w : E} {η : E →L[ℝ] ℝ}
    (hη : η ∈ VariationalAnalysis.frechetSubdiff φ u)
    (hinv : ∀ t : ℝ, φ (u + t • w) = φ u) : η w = 0 := by
  rw [VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos] at hη
  rcases hη with ⟨hbot, htop, hball⟩
  have hle : ∀ ε > (0 : ℝ), |η w| ≤ ε * ‖w‖ := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hball ε hε
    by_cases hw : w = 0
    · simp [hw]
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    set t : ℝ := δ / (2 * ‖w‖)
    have ht : 0 < t := div_pos hδ (by positivity)
    have htn : ‖t • w‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]; field_simp [hwn.ne']; linarith
    have hcoe : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
    have hp := h (u + t • w) (by simpa using htn)
    have hm := h (u + (-t) • w) (by simpa [norm_neg] using htn)
    rw [hinv t] at hp
    conv_rhs at hp => rw [hcoe]
    rw [EReal.coe_le_coe_iff, add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg ht.le] at hp
    rw [hinv (-t)] at hm
    conv_rhs at hm => rw [hcoe]
    rw [EReal.coe_le_coe_iff, add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos ht] at hm
    have h1 : η w ≤ ε * ‖w‖ := by nlinarith
    have h2 : -(η w) ≤ ε * ‖w‖ := by nlinarith
    exact abs_le.2 ⟨by linarith, h1⟩
  by_contra hne
  have hpos : 0 < |η w| := abs_pos.2 hne
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 fun hw ↦ hne (by simp [hw])
  have := hle (|η w| / (2 * ‖w‖)) (div_pos hpos (by positivity))
  have hsimp : |η w| / (2 * ‖w‖) * ‖w‖ = |η w| / 2 := by field_simp [hwn.ne']
  linarith

private lemma limitingSubdiff_apply_zero_of_invariant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → EReal} {u w : E} {η : E →L[ℝ] ℝ}
    (hη : η ∈ VariationalAnalysis.limitingSubdiff φ u)
    (hinv : ∀ z : E, ∀ t : ℝ, φ (z + t • w) = φ z) : η w = 0 := by
  rcases hη with ⟨_, _, z, ζ, hmem, _, _, hζ⟩
  have hev : ∀ n, ζ n w = 0 := fun n ↦
    frechetSubdiff_apply_zero_of_invariant (hmem n) (hinv (z n))
  have hlim : Tendsto (fun n ↦ ζ n w) atTop (𝓝 (η w)) :=
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto η).comp hζ
  simp_rw [hev] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-! ### Witness Problem, KKT Point, Smoothness, Transversality, and iL-ADMM Sequence -/

section IntendedDomainWitness

private noncomputable def coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i

/-- Non-degenerate constrained optimization problem on `ℝ¹ × ℝ²` with one nonlinear equality
constraint `F(x) + G y = (x 0)² - 1 + y 0 + y 1 = 0`, nonsmooth objective `g(x) = |x 0|`,
smooth quadratics `f(x) = (1/2) (x 0)²` and `h(y) = (1/2) ‖y‖²`, full-row-rank `G = [1, 1]`,
and proper closed linear subspace `Y = {y ∈ ℝ² | y 0 = 0}`. -/
noncomputable def witnessProblem : ConstrainedOptProblem 1 2 1 where
  f := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
  g := fun x ↦ ((|x 0| : ℝ) : EReal)
  h := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  F := fun x ↦ WithLp.toLp 2 ![(x 0) ^ 2 - 1]
  G := !![(1 : ℝ), 1]
  Y := {y : EuclideanSpace ℝ (Fin 2) | y 0 = 0}

/-- Definitional formula for `witnessProblem.f`. -/
theorem witnessProblem_f_def :
    witnessProblem.f = fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (x 0) ^ 2 := by rfl

@[simp] theorem witnessProblem_f_apply (x : EuclideanSpace ℝ (Fin 1)) :
    witnessProblem.f x = (1 / 2 : ℝ) * (x 0) ^ 2 := by rfl

/-- Definitional formula for `witnessProblem.g`. -/
theorem witnessProblem_g_def :
    witnessProblem.g = fun x : EuclideanSpace ℝ (Fin 1) ↦ ((|x 0| : ℝ) : EReal) := by rfl

@[simp] theorem witnessProblem_g_apply (x : EuclideanSpace ℝ (Fin 1)) :
    witnessProblem.g x = ((|x 0| : ℝ) : EReal) := by rfl

/-- Definitional formula for `witnessProblem.h`. -/
theorem witnessProblem_h_def :
    witnessProblem.h = fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by rfl

@[simp] theorem witnessProblem_h_apply (y : EuclideanSpace ℝ (Fin 2)) :
    witnessProblem.h y = (1 / 2 : ℝ) * ‖y‖ ^ 2 := by rfl

/-- Definitional formula for `witnessProblem.F`. -/
theorem witnessProblem_F_def :
    witnessProblem.F = fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![(x 0) ^ 2 - 1] := by
  rfl

@[simp] theorem witnessProblem_F_apply (x : EuclideanSpace ℝ (Fin 1)) :
    witnessProblem.F x = WithLp.toLp 2 ![(x 0) ^ 2 - 1] := by rfl

/-- Definitional formula for `witnessProblem.G`. -/
theorem witnessProblem_G_def : witnessProblem.G = !![(1 : ℝ), 1] := by rfl

/-- Definitional formula for `witnessProblem.Y`. -/
theorem witnessProblem_Y_def :
    witnessProblem.Y = {y : EuclideanSpace ℝ (Fin 2) | y 0 = 0} := by rfl

@[simp] theorem mem_witnessProblem_Y_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ witnessProblem.Y ↔ y 0 = 0 := by exact Iff.rfl

private noncomputable def witnessSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.ker (coordCLM (n := 2) 0).toLinearMap

private lemma witnessSubspace_coe : (witnessSubspace : Set (EuclideanSpace ℝ (Fin 2))) =
    witnessProblem.Y := by
  ext y
  rfl

private lemma witnessProblem_Y_isClosed : IsClosed witnessProblem.Y :=
  isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0) continuous_const

/-- The constraint set `witnessProblem.Y` is closed, proper (`≠ Set.univ`), and nonempty. -/
theorem witnessProblem_Y_props :
    IsClosed witnessProblem.Y ∧ witnessProblem.Y ≠ Set.univ ∧ witnessProblem.Y.Nonempty := by
  refine ⟨witnessProblem_Y_isClosed, fun huniv ↦ ?_, ⟨0, rfl⟩⟩
  have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ witnessProblem.Y := by
    rw [huniv]; trivial
  have h0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 0 := hmem
  simp at h0

private lemma witnessProblem_normalCone_iff {y v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ VariationalAnalysis.innerLimitingNormalCone witnessProblem.Y y ↔ y 0 = 0 ∧ v 1 = 0 := by
  rw [← witnessSubspace_coe,
    VariationalAnalysis.mem_innerLimitingNormalCone_submodule_iff
      (witnessSubspace_coe.symm ▸ witnessProblem_Y_isClosed)]
  constructor
  · rintro ⟨hy, hv⟩
    refine ⟨hy, ?_⟩
    have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ witnessSubspace := by
      change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0
      simp
    have horth := (Submodule.mem_orthogonal witnessSubspace _).1 hv _ he1
    rw [eucl2_inner] at horth
    simp only [PiLp.single_apply, ite_true, one_mul] at horth
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simpa [h01] using horth
  · rintro ⟨hy, hv1⟩
    refine ⟨hy, (Submodule.mem_orthogonal witnessSubspace _).2 fun w hw ↦ ?_⟩
    have hw0 : w 0 = 0 := hw
    rw [eucl2_inner, hw0, hv1]
    ring

private lemma witnessProblem_G_apply (y : EuclideanSpace ℝ (Fin 2)) :
    (matrixCLM witnessProblem.G y) 0 = y 0 + y 1 := by
  simp [matrixCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two,
    witnessProblem]

private lemma witnessProblem_Gt_apply (lam : EuclideanSpace ℝ (Fin 1)) :
    matrixCLM witnessProblem.G.transpose lam = WithLp.toLp 2 ![lam 0, lam 0] := by
  ext i
  fin_cases i <;>
    simp [matrixCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      witnessProblem]

private lemma witnessProblem_minSingularValue :
    witnessProblem.G.transpose.minSingularValue = Real.sqrt 2 := by
  rw [Matrix.minSingularValue_def, Fintype.card_fin]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by
    simp [finrank_euclideanSpace]
  have hunit : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  have hsing := witnessProblem.G.transpose.toEuclideanLin.singularValues_eq_single_of_finrank_eq_one
    hfin hunit
  have h0 : witnessProblem.G.transpose.toEuclideanLin.singularValues 0 =
      ‖witnessProblem.G.transpose.toEuclideanLin (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ := by
    rw [hsing, Finsupp.single_eq_same]
  have happ : witnessProblem.G.transpose.toEuclideanLin
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = WithLp.toLp 2 ![(1 : ℝ), 1] := by
    simpa [matrixCLM_apply] using witnessProblem_Gt_apply (EuclideanSpace.single 0 1)
  have hnorm : ‖WithLp.toLp 2 ![(1 : ℝ), 1]‖ = Real.sqrt 2 := by
    have hsq : ‖WithLp.toLp 2 ![(1 : ℝ), 1]‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [eucl2_norm_sq, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 1]), Real.sqrt_nonneg 2]
  simpa [happ, hnorm] using h0

private lemma witnessProblem_grad_f (x : EuclideanSpace ℝ (Fin 1)) :
    gradient witnessProblem.f x = x := by
  have hfun : witnessProblem.f = fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    ext z
    simp [witnessProblem, eucl1_norm_sq]
  rw [hfun]
  exact gradient_half_norm_sq x

private lemma witnessProblem_fderiv_F (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ witnessProblem.F x = (2 * x 0) • ContinuousLinearMap.id ℝ _ := by
  have hder : HasFDerivAt witnessProblem.F ((2 * x 0) • ContinuousLinearMap.id ℝ _) x := by
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (coordCLM (n := 1) 0) x :=
      (coordCLM (n := 1) 0).hasFDerivAt
    have hscal : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ 2 - 1)
        ((2 * x 0) • coordCLM (n := 1) 0) x := by
      have h1 := (hproj.pow 2).sub_const 1
      convert h1 using 1
      ext v
      simp only [smul_apply, coordCLM, PiLp.proj_apply, smul_eq_mul]
      ring
    have heq : witnessProblem.F =
        fun z ↦ ((z 0) ^ 2 - 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext z i
      fin_cases i
      simp [witnessProblem]
    rw [heq]
    have hsmul := hscal.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    convert hsmul using 1
    ext v i
    fin_cases i
    simp [coordCLM]
  exact hder.fderiv

private lemma witnessProblem_contDiff_f : ContDiff ℝ 1 witnessProblem.f := by
  rw [witnessProblem_f_def]
  exact contDiff_const.mul ((coordCLM (n := 1) 0).contDiff.pow 2)

private lemma witnessProblem_contDiff_h : ContDiff ℝ 1 witnessProblem.h := by
  have hfun : witnessProblem.h =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2) := by
    ext y
    rw [witnessProblem_h_apply, eucl2_norm_sq]
  rw [hfun]
  exact contDiff_const.mul
    (((coordCLM (n := 2) 0).contDiff.pow 2).add ((coordCLM (n := 2) 1).contDiff.pow 2))

private lemma witnessProblem_contDiff_F : ContDiff ℝ 1 witnessProblem.F := by
  have heq : witnessProblem.F =
      fun z : EuclideanSpace ℝ (Fin 1) ↦
        ((z 0) ^ 2 - 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext z i
    fin_cases i
    simp [witnessProblem]
  rw [heq]
  exact (((coordCLM (n := 1) 0).contDiff.pow 2).sub contDiff_const).smul contDiff_const

private lemma witnessProblem_continuousOn_g :
    ContinuousOn witnessProblem.g (Metric.closedBall 0 2) := by
  rw [witnessProblem_g_def]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ ((|x 0| : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).abs
  exact hcont.continuousOn

/-- `witnessProblem` satisfies the smoothness and full-row-rank assumption on
`closedBall 0 2 × (Y ∩ closedBall 0 2)` with `σ = 1`, `Lf = 1`, `Lh = 1`, `LF = 2`. -/
theorem witnessProblem_satisfiesSmoothAssump :
    witnessProblem.SatisfiesSmoothAssump (Metric.closedBall 0 2)
      (witnessProblem.Y ∩ Metric.closedBall 0 2) 1 1 1 2 where
  compact_Sx := isCompact_closedBall 0 2
  Sx_sub_dom := fun x _ ↦
    Convex.mem_effectiveDomain_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  compact_Sy := (isCompact_closedBall 0 2).inter_left witnessProblem_Y_isClosed
  Sy_sub_Y := inter_subset_left
  sigma_pos := one_pos
  Lf_pos := one_pos
  Lh_pos := one_pos
  LF_pos := by norm_num
  diff_f := fun x _ ↦ witnessProblem_contDiff_f.differentiable one_ne_zero x
  diff_h := fun y _ ↦ witnessProblem_contDiff_h.differentiable one_ne_zero y
  diff_F := fun x _ ↦ witnessProblem_contDiff_F.differentiable one_ne_zero x
  lip_grad_f := fun x _ x' _ ↦ by
    rw [witnessProblem_grad_f x, witnessProblem_grad_f x', one_mul]
  lip_grad_h := fun y _ y' _ ↦ by
    rw [witnessProblem_h_def, gradient_half_norm_sq y, gradient_half_norm_sq y', one_mul]
  lip_fderiv_F := fun x _ x' _ ↦ by
    rw [witnessProblem_fderiv_F x, witnessProblem_fderiv_F x', ← sub_smul, norm_smul,
      Real.norm_eq_abs, show 2 * x 0 - 2 * x' 0 = 2 * (x 0 - x' 0) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show |x 0 - x' 0| = ‖x - x'‖ by rw [eucl1_norm, PiLp.sub_apply]]
    have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg (x - x')]
  sigma_le := by
    rw [witnessProblem_minSingularValue]
    have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]

/-- `witnessProblem` satisfies uniform normal-cone transversality on `Y ∩ closedBall 0 2` with
constant `σ = 1`. -/
theorem witnessProblem_hasUniformTransversality :
    witnessProblem.HasUniformTransversality (witnessProblem.Y ∩ Metric.closedBall 0 2) 1 := by
  rw [ConstrainedOptProblem.hasUniformTransversality_iff]
  refine ⟨one_pos, fun y _ lam v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  have h1 : v₁ 1 = 0 := (witnessProblem_normalCone_iff.1 hv₁).2
  have h2 : v₂ 1 = 0 := (witnessProblem_normalCone_iff.1 hv₂).2
  rw [witnessProblem_Gt_apply, one_mul]
  have hsq : ‖lam‖ ^ 2 ≤ ‖WithLp.toLp 2 ![lam 0, lam 0] + (v₁ - v₂)‖ ^ 2 := by
    rw [eucl1_norm_sq, eucl2_norm_sq]
    simp only [PiLp.add_apply, PiLp.sub_apply, h1, h2]
    change (lam 0) ^ 2 ≤ (lam 0 + (v₁ 0 - v₂ 0)) ^ 2 + (lam 0 + (0 - 0)) ^ 2
    nlinarith [sq_nonneg (lam 0 + (v₁ 0 - v₂ 0))]
  nlinarith [norm_nonneg lam, norm_nonneg (WithLp.toLp 2 ![lam 0, lam 0] + (v₁ - v₂))]

/-- `witnessProblem.Y` satisfies `HasLipschitzNormalCone` with radius `1` and Lipschitz constant
`1`. -/
theorem witnessProblem_hasLipschitzNormalCone :
    HasLipschitzNormalCone witnessProblem.Y (boundedNormalConeBall witnessProblem.Y 1) 1 := by
  have hconst : ∀ y ∈ witnessProblem.Y,
      boundedNormalConeBall witnessProblem.Y 1 y =
        {v : EuclideanSpace ℝ (Fin 2) | v 1 = 0} ∩ Metric.closedBall 0 1 := by
    intro y hy
    ext v
    simp only [boundedNormalConeBall_def, Set.mem_inter_iff,
      witnessProblem_normalCone_iff, Set.mem_ofPred_eq]
    have hy0 : y 0 = 0 := hy
    simp [hy0]
  rw [hasLipschitzNormalCone_iff]
  refine ⟨one_pos, fun y hy ↦ ?_, fun y hy y' hy' ↦ ?_⟩
  · rw [hconst y hy]
    refine ⟨⟨0, by simp⟩, Metric.isBounded_closedBall.subset inter_subset_right, fun v hv ↦ ?_⟩
    exact witnessProblem_normalCone_iff.2 ⟨hy, hv.1⟩
  · rw [hconst y hy, hconst y' hy', Metric.hausdorffDist_self_zero]
    positivity

private lemma witnessProblem_cq_of_feasible {x : EuclideanSpace ℝ (Fin 1)}
    {y : EuclideanSpace ℝ (Fin 2)} (hfeas : witnessProblem.IsFeasible x y) :
    witnessProblem.SatisfiesCQ x y := by
  rw [ConstrainedOptProblem.satisfiesCQ_iff]
  refine ⟨hfeas, witnessProblem_contDiff_F.differentiable one_ne_zero x,
    fun v hv _ ↦ ?_, fun w hw hrange ↦ ?_⟩
  · have hlip : VariationalAnalysis.IsLocallyLipschitzAt
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ |z 0|) x := by
      refine ⟨1, zero_le_one, Set.univ, Filter.univ_mem, fun z₁ _ z₂ _ ↦ ?_⟩
      dsimp only
      rw [one_mul, eucl1_norm, PiLp.sub_apply]
      exact abs_abs_sub_abs_le (z₁ 0) (z₂ 0)
    have hhor := VariationalAnalysis.horizonSubdiff_coe_eq_singleton_zero_of_isLocallyLipschitzAt
      hlip
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff] at hv
    have hzero : innerSL ℝ v = 0 := by
      have : innerSL ℝ v ∈ ({0} : Set (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) := hhor ▸ hv
      exact Set.mem_singleton_iff.1 this
    exact (innerSL_inj (𝕜 := ℝ) (x := v) (y := 0)).1 (by simpa using hzero)
  · rcases hrange with ⟨lam, rfl⟩
    have hw1 : (matrixCLM witnessProblem.G.transpose lam) 1 = 0 :=
      (witnessProblem_normalCone_iff.1 hw).2
    rw [witnessProblem_Gt_apply] at hw1 ⊢
    have hl0 : lam 0 = 0 := by simpa using hw1
    ext i
    fin_cases i <;> simp [hl0]

/-- The concrete feasible point `(x*, y*) = (e₀, 0)` satisfies the constraint qualification
`SatisfiesCQ` for `witnessProblem`. -/
theorem witnessProblem_satisfiesCQ_feasible :
    witnessProblem.SatisfiesCQ (EuclideanSpace.single 0 1) 0 := by
  apply witnessProblem_cq_of_feasible
  rw [ConstrainedOptProblem.isFeasible_iff, Convex.mem_effectiveDomain_iff]
  refine ⟨⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, rfl, ?_⟩
  apply eucl1_ext
  rw [ConstrainedOptProblem.residual_def, PiLp.add_apply, witnessProblem_G_apply]
  simp [witnessProblem]

/-- First-block KKT point `x* = 0` for `witnessProblem` (at the nonsmooth kink of
`g(x) = |x 0|`). -/
def witnessKKTX : EuclideanSpace ℝ (Fin 1) := 0

/-- Second-block KKT point `y* = (0, 1) ∈ Y` for `witnessProblem`. -/
noncomputable def witnessKKTY : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- Dual KKT multiplier `λ* = (-1)` for `witnessProblem`. -/
noncomputable def witnessKKTLam : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]

/-- Definitional formula for `witnessKKTX`. -/
theorem witnessKKTX_def : witnessKKTX = (0 : EuclideanSpace ℝ (Fin 1)) := by rfl

/-- Definitional formula for `witnessKKTY`. -/
theorem witnessKKTY_def : witnessKKTY = WithLp.toLp 2 ![(0 : ℝ), 1] := by rfl

/-- Definitional formula for `witnessKKTLam`. -/
theorem witnessKKTLam_def : witnessKKTLam = WithLp.toLp 2 ![(-1 : ℝ)] := by rfl

/-- The KKT point `(witnessKKTX, witnessKKTY)` satisfies the constraint qualification
`SatisfiesCQ`. -/
theorem witnessProblem_satisfiesCQ_kkt :
    witnessProblem.SatisfiesCQ witnessKKTX witnessKKTY := by
  apply witnessProblem_cq_of_feasible
  rw [ConstrainedOptProblem.isFeasible_iff, Convex.mem_effectiveDomain_iff]
  refine ⟨⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, rfl, ?_⟩
  apply eucl1_ext
  rw [ConstrainedOptProblem.residual_def, PiLp.add_apply, witnessProblem_G_apply]
  change ((0 : ℝ) ^ 2 - 1) + (0 + 1) = 0
  ring

/-- The triple `(witnessKKTX, witnessKKTY, witnessKKTLam)` is a KKT point of `witnessProblem`. -/
theorem witnessProblem_isKKTWith :
    witnessProblem.IsKKTWith witnessKKTX witnessKKTY witnessKKTLam := by
  rw [ConstrainedOptProblem.isKKTWith_iff, Convex.mem_effectiveDomain_iff]
  refine ⟨⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, rfl,
    witnessProblem_contDiff_f.differentiable one_ne_zero _,
    witnessProblem_contDiff_h.differentiable one_ne_zero _,
    witnessProblem_contDiff_F.differentiable one_ne_zero _, ?_, ?_, ?_⟩
  · rw [witnessProblem_grad_f, witnessProblem_fderiv_F]
    simp only [witnessKKTX, PiLp.zero_apply, mul_zero, zero_smul, map_zero,
      zero_apply, neg_zero, sub_zero]
    exact zero_mem_innerLimitingSubdiff_of_isLocalMin (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (Eventually.of_forall fun z ↦ by
        change ((|((0 : EuclideanSpace ℝ (Fin 1)) 0)| : ℝ) : EReal) ≤ ((|z 0| : ℝ) : EReal)
        exact EReal.coe_le_coe_iff.2 (by simp [abs_nonneg]))
  · rw [witnessProblem_h_def, gradient_half_norm_sq, witnessProblem_Gt_apply,
      witnessProblem_normalCone_iff]
    refine ⟨rfl, ?_⟩
    simp only [PiLp.sub_apply, PiLp.neg_apply]
    change -(1 : ℝ) - (-1) = 0
    ring
  · apply eucl1_ext
    rw [ConstrainedOptProblem.residual_def, PiLp.add_apply, witnessProblem_G_apply]
    change ((0 : ℝ) ^ 2 - 1) + (0 + 1) = 0
    ring

/-- The stationary KKT sequence `(witnessKKTX, witnessKKTY, witnessKKTLam)` satisfies all fields
of `IsILADMMSeq` for `witnessProblem` at any positive penalty `ρ > 0`. -/
theorem witnessProblem_isILADMMSeq_of_pos {ρ : ℝ} (hρ : 0 < ρ) :
    witnessProblem.IsILADMMSeq ρ 1 1 1 1 1
      (fun _ ↦ witnessKKTX) (fun _ ↦ witnessKKTY) (fun _ ↦ witnessKKTLam)
      (fun _ ↦ 1) (fun _ ↦ 1) where
  rho_pos := hρ
  beta0_pos := one_pos
  theta0_pos := one_pos
  alpha_pos := one_pos
  mem_dom := fun _ ↦ Convex.mem_effectiveDomain_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  mem_Y := fun _ ↦ rfl
  beta_bounds := fun _ ↦ ⟨le_rfl, le_rfl⟩
  theta_bounds := fun _ ↦ ⟨le_rfl, le_rfl⟩
  step4_inexact := fun _ ↦ by
    refine ⟨0, ?_, by simp⟩
    have hlin : ∀ x' : EuclideanSpace ℝ (Fin 1),
        witnessProblem.linAugLag ρ x' witnessKKTY witnessKKTLam witnessKKTX witnessKKTY =
          ((|x' 0| + 1 / 2 : ℝ) : EReal) := by
      intro x'
      rw [ConstrainedOptProblem.linAugLag_def, linearizeScalar_def, linearizeScalar_self,
        linearizeMap_def, witnessProblem_grad_f, witnessProblem_fderiv_F]
      have hres : witnessProblem.F witnessKKTX + matrixCLM witnessProblem.G witnessKKTY = 0 := by
        apply eucl1_ext
        rw [PiLp.add_apply, witnessProblem_G_apply]
        change ((0 : ℝ) ^ 2 - 1) + (0 + 1) = 0
        ring
      have hlinF : witnessProblem.F witnessKKTX +
          ((2 * witnessKKTX 0) • ContinuousLinearMap.id ℝ _) (x' - witnessKKTX) =
          witnessProblem.F witnessKKTX := by
        simp [witnessKKTX]
      rw [hlinF, hres]
      have hh : witnessProblem.h witnessKKTY = 1 / 2 := by
        rw [witnessProblem_h_apply, eucl2_norm_sq]
        change (1 / 2 : ℝ) * (0 ^ 2 + 1 ^ 2) = 1 / 2
        ring
      have hf : witnessProblem.f witnessKKTX = 0 := by simp [witnessProblem, witnessKKTX]
      rw [hf, hh]
      simp only [witnessProblem, witnessKKTX, inner_zero_left, inner_zero_right, norm_zero,
        zero_pow two_ne_zero, mul_zero, add_zero, zero_add, ← EReal.coe_add]
    have hmin : ∀ x' : EuclideanSpace ℝ (Fin 1),
        witnessProblem.linAugLag ρ witnessKKTX witnessKKTY witnessKKTLam witnessKKTX witnessKKTY +
          (((1 : ℝ) / 2 * ‖witnessKKTX - witnessKKTX‖ ^ 2 : ℝ) : EReal) ≤
        witnessProblem.linAugLag ρ x' witnessKKTY witnessKKTLam witnessKKTX witnessKKTY +
          (((1 : ℝ) / 2 * ‖x' - witnessKKTX‖ ^ 2 : ℝ) : EReal) := by
      intro x'
      rw [hlin witnessKKTX, hlin x', ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [witnessKKTX, PiLp.zero_apply, abs_zero, zero_add, sub_self, norm_zero,
        zero_pow two_ne_zero, mul_zero, add_zero]
      nlinarith [abs_nonneg (x' 0), sq_nonneg ‖x' - 0‖]
    exact zero_mem_innerLimitingSubdiff_of_isLocalMin
      (by rw [hlin, ← EReal.coe_add]; exact EReal.coe_ne_bot _)
      (by rw [hlin, ← EReal.coe_add]; exact EReal.coe_ne_top _)
      (Eventually.of_forall hmin)
  step4_curv := fun _ ↦ by
    rw [ConstrainedOptProblem.linearizePsi_self, sub_self, sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero]
  step4_descent := fun _ ↦ by
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, add_zero,
      le_rfl]
  step5_min := fun _ y' hy' ↦ by
    have hy0 : y' 0 = 0 := hy'
    have hlin : ∀ y : EuclideanSpace ℝ (Fin 2), y 0 = 0 →
        witnessProblem.linAugLag ρ witnessKKTX y witnessKKTLam witnessKKTX witnessKKTY =
          ((1 / 2 + ρ / 2 * (y 1 - 1) ^ 2 : ℝ) : EReal) := by
      intro y hy
      have hres0 : (witnessProblem.F witnessKKTX + matrixCLM witnessProblem.G y) 0 = y 1 - 1 := by
        rw [PiLp.add_apply, witnessProblem_G_apply, hy]
        change ((0 : ℝ) ^ 2 - 1) + (0 + y 1) = y 1 - 1
        ring
      have hh : witnessProblem.h witnessKKTY = 1 / 2 := by
        rw [witnessProblem_h_apply, eucl2_norm_sq]
        change (1 / 2 : ℝ) * (0 ^ 2 + 1 ^ 2) = 1 / 2
        ring
      have hf : witnessProblem.f witnessKKTX = 0 := by simp [witnessProblem, witnessKKTX]
      have hg : witnessProblem.g witnessKKTX = 0 := by simp [witnessProblem, witnessKKTX]
      rw [ConstrainedOptProblem.linAugLag_def, linearizeScalar_self, linearizeScalar_def,
        linearizeMap_self, hf, hg, hh, zero_add, witnessProblem_h_def, gradient_half_norm_sq,
        eucl2_inner, eucl1_inner, eucl1_norm_sq, hres0]
      congr 1
      simp only [PiLp.sub_apply, hy]
      change 0 + (1 / 2 + (0 * (0 - 0) + 1 * (y 1 - 1))) + (-1) * (y 1 - 1) +
        ρ / 2 * (y 1 - 1) ^ 2 = 1 / 2 + ρ / 2 * (y 1 - 1) ^ 2
      ring
    dsimp only [Set.mem_ofPred_eq]
    rw [hlin witnessKKTY rfl, hlin y' hy0, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    change 1 / 2 + ρ / 2 * ((1 : ℝ) - 1) ^ 2 + 1 / 2 * ‖witnessKKTY - witnessKKTY‖ ^ 2 ≤
      1 / 2 + ρ / 2 * (y' 1 - 1) ^ 2 + 1 / 2 * ‖y' - witnessKKTY‖ ^ 2
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    nlinarith [mul_nonneg (half_pos hρ).le (sq_nonneg (y' 1 - 1)), sq_nonneg ‖y' - witnessKKTY‖]
  step5_curv := fun _ ↦ by
    rw [linearizeScalar_self, sub_self, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
  step6_dual := fun _ ↦ by
    obtain ⟨_, _, _, _, _, _, _, hres⟩ :=
      (ConstrainedOptProblem.isKKTWith_iff witnessProblem).1 witnessProblem_isKKTWith
    rw [hres, smul_zero, add_zero]

/-- The stationary KKT sequence `(witnessKKTX, witnessKKTY, witnessKKTLam)` satisfies all fields
of `IsILADMMSeq` for `witnessProblem` at penalty `ρ = 130 ≥ rhoThreshold 1 1 1 1 1 = 128`. -/
theorem witnessProblem_isILADMMSeq :
    witnessProblem.IsILADMMSeq 130 1 1 1 1 1
      (fun _ ↦ witnessKKTX) (fun _ ↦ witnessKKTY) (fun _ ↦ witnessKKTLam)
      (fun _ ↦ 1) (fun _ ↦ 1) :=
  witnessProblem_isILADMMSeq_of_pos (by norm_num)

/-- The stationary KKT sequence satisfies Algorithm 2 (`IsBacktrackingSeq`) with `ρ₀ = 130`,
`ζ₁ = 5`, `ζ₂ = 2`, `K₀ = 1`, and constant `βMax t = 1`. -/
theorem witnessProblem_isBacktrackingSeq :
    witnessProblem.IsBacktrackingSeq 130 5 2 1 1 (fun _ ↦ 1) 1 1 1
      (fun _ _ ↦ witnessKKTX) (fun _ _ ↦ witnessKKTY) (fun _ _ ↦ witnessKKTLam)
      (fun _ _ ↦ 1) (fun _ _ ↦ 1) where
  rho0_pos := by norm_num
  zeta1_gt_one := by norm_num
  zeta2_gt_one := by norm_num
  K0_pos := le_rfl
  inner_seq := fun t ↦ witnessProblem_isILADMMSeq_of_pos (by
    rw [trialRho_apply]; positivity)
  warm_x := fun _ ↦ rfl
  warm_y := fun _ ↦ rfl
  warm_lam := fun _ ↦ rfl

/-! ### Local Subdifferential KL and Łojasiewicz Exponent at the Witness KKT Point -/

private noncomputable def witnessPhi0 (u : LyapunovSpace 1 2 1) : EReal :=
  ((|lyapCLM_x0 (0 : Fin 1) u| : ℝ) : EReal) +
    VariationalAnalysis.charIndicator witnessProblem.Y (pdY (lyapZ u))

private noncomputable def witnessSmoothQ (u : LyapunovSpace 1 2 1) : ℝ :=
  1 / 2 * ((lyapCLM_y 0 u) ^ 2 + (lyapCLM_y 1 u) ^ 2) + 1 / 2 * (lyapCLM_x0 0 u) ^ 2 +
    lyapCLM_lam 0 u * ((lyapCLM_x0 0 u) ^ 2 - 1 + lyapCLM_y 0 u + lyapCLM_y 1 u) +
    65 * ((lyapCLM_x0 0 u) ^ 2 - 1 + lyapCLM_y 0 u + lyapCLM_y 1 u) ^ 2 +
    lyapCLM_gamma u / 2 *
      ((lyapCLM_y 0 u - lyapCLM_yBar 0 u) ^ 2 + (lyapCLM_y 1 u - lyapCLM_yBar 1 u) ^ 2)

private lemma witnessProblem_lyapunovFun_eq (u : LyapunovSpace 1 2 1) :
    witnessProblem.lyapunovFun 130 u = witnessPhi0 u + (witnessSmoothQ u : EReal) := by
  rw [ConstrainedOptProblem.lyapunovFun_def, ConstrainedOptProblem.augLag_def,
    ereal_add_coe_add_coe, witnessPhi0]
  congr 1
  rw [ConstrainedOptProblem.psiRho_def, ConstrainedOptProblem.residual_def, witnessSmoothQ]
  have hres0 : (witnessProblem.F (pdX (lyapZ u)) + matrixCLM witnessProblem.G (pdY (lyapZ u))) 0 =
      (lyapCLM_x0 0 u) ^ 2 - 1 + lyapCLM_y 0 u + lyapCLM_y 1 u := by
    rw [PiLp.add_apply, witnessProblem_G_apply]
    change ((pdX (lyapZ u) 0) ^ 2 - 1) + (pdY (lyapZ u) 0 + pdY (lyapZ u) 1) = _
    rw [lyapCLM_x0_apply, lyapCLM_y_apply, lyapCLM_y_apply]
    ring
  rw [eucl1_inner, eucl1_norm_sq, hres0]
  dsimp only [witnessProblem]
  rw [eucl2_norm_sq, eucl2_norm_sq, PiLp.sub_apply, PiLp.sub_apply,
    lyapCLM_x0_apply, lyapCLM_y_apply, lyapCLM_y_apply, lyapCLM_lam_apply,
    lyapCLM_yBar_apply, lyapCLM_yBar_apply, lyapCLM_gamma_apply]
  ring

private lemma contDiff_witnessSmoothQ : ContDiff ℝ 1 witnessSmoothQ := by
  unfold witnessSmoothQ
  have hx : ContDiff ℝ 1 (lyapCLM_x0 (n := 1) (p := 2) (m := 1) 0) := (lyapCLM_x0 0).contDiff
  have hy0 : ContDiff ℝ 1 (lyapCLM_y (n := 1) (p := 2) (m := 1) 0) := (lyapCLM_y 0).contDiff
  have hy1 : ContDiff ℝ 1 (lyapCLM_y (n := 1) (p := 2) (m := 1) 1) := (lyapCLM_y 1).contDiff
  have hl : ContDiff ℝ 1 (lyapCLM_lam (n := 1) (p := 2) (m := 1) 0) := (lyapCLM_lam 0).contDiff
  have hyb0 : ContDiff ℝ 1 (lyapCLM_yBar (n := 1) (p := 2) (m := 1) 0) := (lyapCLM_yBar 0).contDiff
  have hyb1 : ContDiff ℝ 1 (lyapCLM_yBar (n := 1) (p := 2) (m := 1) 1) := (lyapCLM_yBar 1).contDiff
  have hg : ContDiff ℝ 1 (lyapCLM_gamma (n := 1) (p := 2) (m := 1)) := lyapCLM_gamma.contDiff
  have hres : ContDiff ℝ 1 (fun u ↦ (lyapCLM_x0 0 u) ^ 2 - 1 + lyapCLM_y 0 u + lyapCLM_y 1 u) :=
    (((hx.pow 2).sub contDiff_const).add hy0).add hy1
  exact ((((contDiff_const.mul ((hy0.pow 2).add (hy1.pow 2))).add
    (contDiff_const.mul (hx.pow 2))).add (hl.mul hres)).add
    (contDiff_const.mul (hres.pow 2))).add
    ((hg.div_const 2).mul (((hy0.sub hyb0).pow 2).add ((hy1.sub hyb1).pow 2)))

private noncomputable def witnessSmoothQGrad (u : LyapunovSpace 1 2 1) : LyapunovSpace 1 2 1 :=
  let x0 := pdX (lyapZ u) 0
  let y0 := pdY (lyapZ u) 0
  let y1 := pdY (lyapZ u) 1
  let l0 := pdLam (lyapZ u) 0
  let yb0 := lyapYBar u 0
  let yb1 := lyapYBar u 1
  let g0 := lyapGamma u
  let r := x0 ^ 2 - 1 + y0 + y1
  lyapMk
    (pdMk
      ((x0 + 2 * x0 * (l0 + 130 * r)) • EuclideanSpace.single 0 1)
      (WithLp.toLp 2 ![y0 + l0 + 130 * r + g0 * (y0 - yb0),
        y1 + l0 + 130 * r + g0 * (y1 - yb1)])
      (r • EuclideanSpace.single 0 1))
    (WithLp.toLp 2 ![-g0 * (y0 - yb0), -g0 * (y1 - yb1)])
    (1 / 2 * ((y0 - yb0) ^ 2 + (y1 - yb1) ^ 2))

private lemma witnessSmoothQ_hasFDerivAt (u : LyapunovSpace 1 2 1) :
    HasFDerivAt witnessSmoothQ (innerSL ℝ (witnessSmoothQGrad u)) u := by
  have hfun : witnessSmoothQ = fun v : LyapunovSpace 1 2 1 ↦
      1 / 2 * ((lyapCLM_y 0 v) ^ 2 + (lyapCLM_y 1 v) ^ 2) + 1 / 2 * (lyapCLM_x0 0 v) ^ 2 +
        lyapCLM_lam 0 v * ((lyapCLM_x0 0 v) ^ 2 - 1 + lyapCLM_y 0 v + lyapCLM_y 1 v) +
        65 * ((lyapCLM_x0 0 v) ^ 2 - 1 + lyapCLM_y 0 v + lyapCLM_y 1 v) ^ 2 +
        (1 / 2 * lyapCLM_gamma v) *
          ((lyapCLM_y 0 v - lyapCLM_yBar 0 v) ^ 2 + (lyapCLM_y 1 v - lyapCLM_yBar 1 v) ^ 2) := by
    ext v
    unfold witnessSmoothQ
    ring
  rw [hfun]
  have hx0 := (lyapCLM_x0 (n := 1) (p := 2) (m := 1) 0).hasFDerivAt (x := u)
  have hy0 := (lyapCLM_y (n := 1) (p := 2) (m := 1) 0).hasFDerivAt (x := u)
  have hy1 := (lyapCLM_y (n := 1) (p := 2) (m := 1) 1).hasFDerivAt (x := u)
  have hl0 := (lyapCLM_lam (n := 1) (p := 2) (m := 1) 0).hasFDerivAt (x := u)
  have hyb0 := (lyapCLM_yBar (n := 1) (p := 2) (m := 1) 0).hasFDerivAt (x := u)
  have hyb1 := (lyapCLM_yBar (n := 1) (p := 2) (m := 1) 1).hasFDerivAt (x := u)
  have hg0 := (lyapCLM_gamma (n := 1) (p := 2) (m := 1)).hasFDerivAt (x := u)
  have hr := (((hx0.pow 2).sub_const 1).fun_add hy0).fun_add hy1
  have hsum := ((((((hy0.pow 2).fun_add (hy1.pow 2)).const_mul (1 / 2 : ℝ)).fun_add
    ((hx0.pow 2).const_mul (1 / 2 : ℝ))).fun_add (hl0.fun_mul hr)).fun_add
    ((hr.pow 2).const_mul (65 : ℝ))).fun_add
    ((hg0.const_mul (1 / 2 : ℝ)).fun_mul
      (((hy0.fun_sub hyb0).pow 2).fun_add ((hy1.fun_sub hyb1).pow 2)))
  refine hsum.congr_fderiv ?_
  ext w
  dsimp only [witnessSmoothQGrad]
  rw [← lyapMk_eta w, ← pdMk_eta (lyapZ w), innerSL_apply_apply, inner_lyapMk, inner_pdMk,
    eucl1_inner, eucl2_inner, eucl1_inner, eucl2_inner]
  simp only [lyapZ_lyapMk, lyapYBar_lyapMk, lyapGamma_lyapMk, pdX_pdMk, pdY_pdMk, pdLam_pdMk,
    add_apply, sub_apply, smul_apply, smul_eq_mul, lyapCLM_x0_apply, lyapCLM_y_apply,
    lyapCLM_lam_apply, lyapCLM_yBar_apply, lyapCLM_gamma_apply, PiLp.smul_apply,
    PiLp.single_apply, ite_true, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma fderiv_witnessSmoothQ_apply (u w : LyapunovSpace 1 2 1) :
    fderiv ℝ witnessSmoothQ u w = ⟪witnessSmoothQGrad u, w⟫ := by
  rw [(witnessSmoothQ_hasFDerivAt u).fderiv, innerSL_apply_apply]

private lemma witnessPhi0_add_smul_eq (w : LyapunovSpace 1 2 1) (hwx : pdX (lyapZ w) 0 = 0)
    (hwy : pdY (lyapZ w) 0 = 0) (z : LyapunovSpace 1 2 1) (τ : ℝ) :
    witnessPhi0 (z + τ • w) = witnessPhi0 z := by
  have h1 : lyapCLM_x0 (0 : Fin 1) (z + τ • w) = lyapCLM_x0 0 z := by
    change pdX (lyapZ z) 0 + τ * pdX (lyapZ w) 0 = pdX (lyapZ z) 0
    rw [hwx, mul_zero, add_zero]
  have h2 : pdY (lyapZ (z + τ • w)) 0 = pdY (lyapZ z) 0 := by
    change pdY (lyapZ z) 0 + τ * pdY (lyapZ w) 0 = pdY (lyapZ z) 0
    rw [hwy, mul_zero, add_zero]
  simp only [witnessPhi0, h1]
  congr 1
  by_cases hmem : pdY (lyapZ z) ∈ witnessProblem.Y
  · have hmem' : pdY (lyapZ (z + τ • w)) ∈ witnessProblem.Y := by
      change pdY (lyapZ (z + τ • w)) 0 = 0; rw [h2]; exact hmem
    rw [VariationalAnalysis.charIndicator_of_mem hmem',
      VariationalAnalysis.charIndicator_of_mem hmem]
  · have hmem' : pdY (lyapZ (z + τ • w)) ∉ witnessProblem.Y := by
      change pdY (lyapZ (z + τ • w)) 0 ≠ 0; rw [h2]; exact hmem
    rw [VariationalAnalysis.charIndicator_of_notMem hmem',
      VariationalAnalysis.charIndicator_of_notMem hmem]

private lemma witness_inner_eq_smoothQGrad_of_subdiff {u : LyapunovSpace 1 2 1}
    {ξ : LyapunovSpace 1 2 1 →L[ℝ] ℝ}
    (hη : ξ - fderiv ℝ witnessSmoothQ u ∈ VariationalAnalysis.limitingSubdiff witnessPhi0 u)
    (w : LyapunovSpace 1 2 1) (hwx : pdX (lyapZ w) 0 = 0) (hwy : pdY (lyapZ w) 0 = 0) :
    ⟪(InnerProductSpace.toDual ℝ _).symm ξ, w⟫ = ⟪witnessSmoothQGrad u, w⟫ := by
  have h0 := limitingSubdiff_apply_zero_of_invariant hη (witnessPhi0_add_smul_eq w hwx hwy)
  rw [sub_apply, sub_eq_zero] at h0
  change InnerProductSpace.toDual ℝ _ ((InnerProductSpace.toDual ℝ _).symm ξ) w = _
  rw [LinearIsometryEquiv.apply_symm_apply, h0, fderiv_witnessSmoothQ_apply]

private lemma witness_coord_subdiff_eq {u v : LyapunovSpace 1 2 1}
    {ξ : LyapunovSpace 1 2 1 →L[ℝ] ℝ} (hv : v = (InnerProductSpace.toDual ℝ _).symm ξ)
    (hη : ξ - fderiv ℝ witnessSmoothQ u ∈ VariationalAnalysis.limitingSubdiff witnessPhi0 u)
    (dx : EuclideanSpace ℝ (Fin 1)) (dy : EuclideanSpace ℝ (Fin 2)) (dl : EuclideanSpace ℝ (Fin 1))
    (dyb : EuclideanSpace ℝ (Fin 2)) (dg : ℝ) (hdx : dx 0 = 0) (hdy : dy 0 = 0) :
    pdX (lyapZ v) 0 * dx 0 + (pdY (lyapZ v) 0 * dy 0 + pdY (lyapZ v) 1 * dy 1) +
        pdLam (lyapZ v) 0 * dl 0 + (lyapYBar v 0 * dyb 0 + lyapYBar v 1 * dyb 1) +
        lyapGamma v * dg =
      (let x0 := pdX (lyapZ u) 0
      let y0 := pdY (lyapZ u) 0
      let y1 := pdY (lyapZ u) 1
      let l0 := pdLam (lyapZ u) 0
      let yb0 := lyapYBar u 0
      let yb1 := lyapYBar u 1
      let g0 := lyapGamma u
      let r := x0 ^ 2 - 1 + y0 + y1
      (x0 + 2 * x0 * (l0 + 130 * r)) * dx 0 +
        ((y0 + l0 + 130 * r + g0 * (y0 - yb0)) * dy 0 +
          (y1 + l0 + 130 * r + g0 * (y1 - yb1)) * dy 1) +
        r * dl 0 +
        ((-g0 * (y0 - yb0)) * dyb 0 + (-g0 * (y1 - yb1)) * dyb 1) +
        (1 / 2 * ((y0 - yb0) ^ 2 + (y1 - yb1) ^ 2)) * dg) := by
  have h := witness_inner_eq_smoothQGrad_of_subdiff hη (lyapMk (pdMk dx dy dl) dyb dg) hdx hdy
  rw [← hv] at h
  dsimp only [witnessSmoothQGrad] at h
  conv_lhs at h => rw [← lyapMk_eta v, ← pdMk_eta (lyapZ v)]
  rw [inner_lyapMk, inner_pdMk, inner_lyapMk, inner_pdMk, eucl1_inner, eucl2_inner, eucl1_inner,
    eucl2_inner, eucl1_inner, eucl2_inner, eucl1_inner, eucl2_inner] at h
  simp only [PiLp.smul_apply, PiLp.single_apply, ite_true, mul_one, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h

private lemma witnessPhi0_limitingSubdiff_eX_of_ne_zero {u : LyapunovSpace 1 2 1}
    {η : LyapunovSpace 1 2 1 →L[ℝ] ℝ} (hη : η ∈ VariationalAnalysis.limitingSubdiff witnessPhi0 u)
    (hx : pdX (lyapZ u) 0 ≠ 0) :
    |η (lyapMk (pdMk (EuclideanSpace.single 0 1) 0 0) 0 0)| = 1 := by
  set wX : LyapunovSpace 1 2 1 := lyapMk (pdMk (EuclideanSpace.single 0 1) 0 0) 0 0
  have hwX_norm : ‖wX‖ = 1 := by
    have hsq : ‖wX‖ ^ 2 = 1 := by
      rw [norm_lyapMk_sq, norm_pdMk_sq]
      simp [PiLp.norm_single]
    nlinarith [norm_nonneg wX]
  have hlin_val : ∀ z : LyapunovSpace 1 2 1, ∀ t : ℝ,
      pdY (lyapZ (z + t • wX)) = pdY (lyapZ z) ∧
      pdX (lyapZ (z + t • wX)) 0 = pdX (lyapZ z) 0 + t := by
    intro z t
    refine ⟨?_, ?_⟩
    · ext i
      change pdY (lyapZ z) i + t * (0 : EuclideanSpace ℝ (Fin 2)) i = pdY (lyapZ z) i
      simp
    · change pdX (lyapZ z) 0 + t * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0) = _
      simp
  have hfrechet : ∀ z : LyapunovSpace 1 2 1, ∀ ζ ∈ VariationalAnalysis.frechetSubdiff witnessPhi0 z,
      ∀ s : ℝ, (s = 1 ∧ 0 < pdX (lyapZ z) 0 ∨ s = -1 ∧ pdX (lyapZ z) 0 < 0) → ζ wX = s := by
    intro z ζ hζ s hs
    have hyZ : pdY (lyapZ z) ∈ witnessProblem.Y := by
      by_contra hnot
      have htop : witnessPhi0 z = ⊤ := by
        simp [witnessPhi0, VariationalAnalysis.charIndicator_of_notMem hnot]
      exact hζ.2.1 htop
    have hφz : witnessPhi0 z = ((|pdX (lyapZ z) 0| : ℝ) : EReal) := by
      simp [witnessPhi0, VariationalAnalysis.charIndicator_of_mem hyZ, lyapCLM_x0_apply]
    have hle : ∀ ε > (0 : ℝ), |ζ wX - s| ≤ ε := by
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := (VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos.1 hζ).2.2 ε hε
      set r : ℝ := min (δ / 2) (|pdX (lyapZ z) 0| / 2)
      have hr : 0 < r := by
        refine lt_min (half_pos hδ) (half_pos (abs_pos.2 ?_))
        rcases hs with ⟨_, hpos⟩ | ⟨_, hneg⟩
        · exact hpos.ne'
        · exact hneg.ne
      have hr_lt : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hr_x : r < |pdX (lyapZ z) 0| :=
        (min_le_right _ _).trans_lt (half_lt_self (abs_pos.2 (by
          rcases hs with ⟨_, hpos⟩ | ⟨_, hneg⟩ <;> linarith)))
      have hp := hball (z + r • wX) (by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, hwX_norm, mul_one]
        exact hr_lt)
      have hm := hball (z + (-r) • wX) (by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr, hwX_norm,
          mul_one]
        exact hr_lt)
      have hval_t : ∀ t : ℝ, |t| ≤ r →
          witnessPhi0 (z + t • wX) = ((|pdX (lyapZ z) 0| + s * t : ℝ) : EReal) := by
        intro t ht
        have ⟨hy', hx'⟩ := hlin_val z t
        simp only [witnessPhi0, hy', VariationalAnalysis.charIndicator_of_mem hyZ, add_zero,
          lyapCLM_x0_apply, hx']
        congr 1
        rcases hs with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
        · have habs : |pdX (lyapZ z) 0| = pdX (lyapZ z) 0 := abs_of_pos hpos
          rw [habs, abs_of_pos (by linarith [habs ▸ hr_x, (abs_le.1 ht).1])]
          ring
        · have habs : |pdX (lyapZ z) 0| = -pdX (lyapZ z) 0 := abs_of_neg hneg
          rw [habs, abs_of_neg (by linarith [habs ▸ hr_x, (abs_le.1 ht).2])]
          ring
      rw [hφz, hval_t r (by rw [abs_of_pos hr]), EReal.toReal_coe, EReal.coe_le_coe_iff,
        add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le,
        hwX_norm, mul_one] at hp
      rw [hφz, hval_t (-r) (by rw [abs_neg, abs_of_pos hr]), EReal.toReal_coe,
        EReal.coe_le_coe_iff, add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos hr, hwX_norm, mul_one] at hm
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    by_contra hne
    have hpos : 0 < |ζ wX - s| := abs_pos.2 (sub_ne_zero.2 hne)
    linarith [hle (|ζ wX - s| / 2) (half_pos hpos)]
  rcases hη with ⟨_, _, z, ζ, hmem, hz, _, hζ⟩
  have hx_tend : Tendsto (fun n ↦ pdX (lyapZ (z n)) 0) atTop (𝓝 (pdX (lyapZ u) 0)) :=
    ((lyapCLM_x0 (n := 1) (p := 2) (m := 1) 0).continuous.tendsto u).comp hz
  have hζ_tend : Tendsto (fun n ↦ ζ n wX) atTop (𝓝 (η wX)) :=
    ((ContinuousLinearMap.apply ℝ ℝ wX).continuous.tendsto η).comp hζ
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hev : ∀ᶠ n in atTop, ζ n wX = -1 := by
      filter_upwards [hx_tend.eventually (Iio_mem_nhds hneg)] with n hn
      exact hfrechet (z n) (ζ n) (hmem n) (-1) (Or.inr ⟨rfl, hn⟩)
    have heq : η wX = -1 :=
      tendsto_nhds_unique hζ_tend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    rw [heq]; norm_num
  · have hev : ∀ᶠ n in atTop, ζ n wX = 1 := by
      filter_upwards [hx_tend.eventually (Ioi_mem_nhds hpos)] with n hn
      exact hfrechet (z n) (ζ n) (hmem n) 1 (Or.inl ⟨rfl, hn⟩)
    have heq : η wX = 1 :=
      tendsto_nhds_unique hζ_tend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    rw [heq]; norm_num

/-- The Lyapunov potential `witnessProblem.lyapunovFun 130` satisfies the subdifferential KL
inequality on `Metric.ball u* (1/1000)` at critical level `1/2` with horizon `1` and Łojasiewicz
profile `TauCeti.lojasiewiczProfile 2 (1/2)`. -/
theorem witnessProblem_satisfiesSubdiffKLOn :
    VariationalAnalysis.SatisfiesSubdiffKLOn (witnessProblem.lyapunovFun 130)
      (Metric.ball
        (lyapMk (pdMk witnessKKTX witnessKKTY witnessKKTLam) witnessKKTY (1 / 4)) (1 / 1000))
      (1 / 2) 1 (TauCeti.lojasiewiczProfile 2 (1 / 2)) := by
  set uStar : LyapunovSpace 1 2 1 :=
    lyapMk (pdMk witnessKKTX witnessKKTY witnessKKTLam) witnessKKTY (1 / 4)
  refine ⟨TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos (by norm_num)
    ⟨by norm_num, by norm_num⟩, fun u hu _ htop hval ξ hξ ↦ ?_⟩
  have hfun : witnessProblem.lyapunovFun 130 = fun w ↦ witnessPhi0 w + (witnessSmoothQ w : EReal) :=
    funext witnessProblem_lyapunovFun_eq
  rw [hfun] at htop hval hξ ⊢
  have hy0 : pdY (lyapZ u) 0 = 0 := by
    by_contra hnot
    have hY : pdY (lyapZ u) ∉ witnessProblem.Y := by rwa [mem_witnessProblem_Y_iff]
    have htop' : witnessPhi0 u + (witnessSmoothQ u : EReal) = ⊤ := by
      simp [witnessPhi0, VariationalAnalysis.charIndicator_of_notMem hY]
    exact htop htop'
  have hphi0_u : witnessPhi0 u = ((|pdX (lyapZ u) 0| : ℝ) : EReal) := by
    simp [witnessPhi0, VariationalAnalysis.charIndicator_of_mem (mem_witnessProblem_Y_iff.2 hy0),
      lyapCLM_x0_apply]
  have htoReal : (witnessPhi0 u + (witnessSmoothQ u : EReal)).toReal =
      |pdX (lyapZ u) 0| + witnessSmoothQ u := by
    rw [hphi0_u, ← EReal.coe_add, EReal.toReal_coe]
  rw [htoReal] at hval ⊢
  set t : ℝ := |pdX (lyapZ u) 0| + witnessSmoothQ u - 1 / 2
  have ht_pos : 0 < t := sub_pos.2 hval.1
  have ht_lt : t < 1 := by dsimp [t]; linarith only [hval.2]
  rw [TauCeti.deriv_lojasiewiczProfile (by norm_num) ht_pos, real_rpow_neg_half ht_pos]
  have hη : ξ - fderiv ℝ witnessSmoothQ u ∈ VariationalAnalysis.limitingSubdiff witnessPhi0 u :=
    (VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      contDiff_witnessSmoothQ.contDiffAt).1 hξ
  have hdist : ‖u - uStar‖ < 1 / 1000 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hdist_sq : ‖u - uStar‖ ^ 2 < (1 / 1000 : ℝ) ^ 2 :=
    sq_lt_sq' (by linarith only [norm_nonneg (u - uStar)]) hdist
  set x : ℝ := pdX (lyapZ u) 0
  set y1 : ℝ := pdY (lyapZ u) 1
  set l : ℝ := pdLam (lyapZ u) 0
  set yb0 : ℝ := lyapYBar u 0
  set yb1 : ℝ := lyapYBar u 1
  set g : ℝ := lyapGamma u
  have hnorm_expand : ‖u - uStar‖ ^ 2 =
      x ^ 2 + (y1 - 1) ^ 2 + (l + 1) ^ 2 + yb0 ^ 2 + (yb1 - 1) ^ 2 + (g - 1 / 4) ^ 2 := by
    have hsub : u - uStar =
        lyapMk (pdMk (pdX (lyapZ u) - witnessKKTX) (pdY (lyapZ u) - witnessKKTY)
          (pdLam (lyapZ u) - witnessKKTLam)) (lyapYBar u - witnessKKTY) (lyapGamma u - 1 / 4) := rfl
    rw [hsub, norm_lyapMk_sq, norm_pdMk_sq, eucl1_norm_sq, eucl2_norm_sq, eucl1_norm_sq,
      eucl2_norm_sq, Real.norm_eq_abs, sq_abs]
    simp only [PiLp.sub_apply, hy0]
    change (x - 0) ^ 2 + ((0 - 0) ^ 2 + (y1 - 1) ^ 2) + (l - -1) ^ 2 +
      ((yb0 - 0) ^ 2 + (yb1 - 1) ^ 2) + (g - 1 / 4) ^ 2 = _
    ring
  have hx_bd : |x| < 1 / 1000 := by
    have : x ^ 2 < (1 / 1000 : ℝ) ^ 2 := by
      linarith only [hdist_sq, hnorm_expand, sq_nonneg (y1 - 1), sq_nonneg (l + 1), sq_nonneg yb0,
        sq_nonneg (yb1 - 1), sq_nonneg (g - 1 / 4)]
    exact abs_lt.2 ⟨by nlinarith only [this], by nlinarith only [this]⟩
  have hs_bd : |y1 - 1| < 1 / 1000 := by
    have : (y1 - 1) ^ 2 < (1 / 1000 : ℝ) ^ 2 := by
      linarith only [hdist_sq, hnorm_expand, sq_nonneg x, sq_nonneg (l + 1), sq_nonneg yb0,
        sq_nonneg (yb1 - 1), sq_nonneg (g - 1 / 4)]
    exact abs_lt.2 ⟨by nlinarith only [this], by nlinarith only [this]⟩
  have hd_bd : |l + 1| < 1 / 1000 := by
    have : (l + 1) ^ 2 < (1 / 1000 : ℝ) ^ 2 := by
      linarith only [hdist_sq, hnorm_expand, sq_nonneg x, sq_nonneg (y1 - 1), sq_nonneg yb0,
        sq_nonneg (yb1 - 1), sq_nonneg (g - 1 / 4)]
    exact abs_lt.2 ⟨by nlinarith only [this], by nlinarith only [this]⟩
  have hg_ge : 1 / 5 ≤ g := by
    have : (g - 1 / 4) ^ 2 < (1 / 1000 : ℝ) ^ 2 := by
      linarith only [hdist_sq, hnorm_expand, sq_nonneg x, sq_nonneg (y1 - 1), sq_nonneg (l + 1),
        sq_nonneg yb0, sq_nonneg (yb1 - 1)]
    nlinarith only [this]
  have hgoal_suff : Real.sqrt t ≤ 2 * ‖ξ‖ := by
    by_cases hx0 : x ≠ 0
    · set wX : LyapunovSpace 1 2 1 := lyapMk (pdMk (EuclideanSpace.single 0 1) 0 0) 0 0
      have hwX_norm : ‖wX‖ = 1 := by
        have hsq : ‖wX‖ ^ 2 = 1 := by
          rw [norm_lyapMk_sq, norm_pdMk_sq]; simp [PiLp.norm_single]
        nlinarith only [hsq, norm_nonneg wX]
      have hηX : |(ξ - fderiv ℝ witnessSmoothQ u) wX| = 1 :=
        witnessPhi0_limitingSubdiff_eX_of_ne_zero hη hx0
      have hdQX : fderiv ℝ witnessSmoothQ u wX =
          x + 2 * x * l + 260 * x * (x ^ 2 - 1 + y1) := by
        rw [fderiv_witnessSmoothQ_apply]
        dsimp only [witnessSmoothQGrad]
        rw [← lyapMk_eta wX, ← pdMk_eta (lyapZ wX), inner_lyapMk, inner_pdMk, eucl1_inner,
          eucl2_inner, eucl1_inner, eucl2_inner]
        simp only [lyapZ_lyapMk, lyapYBar_lyapMk, lyapGamma_lyapMk, pdX_pdMk, pdY_pdMk, pdLam_pdMk,
          PiLp.smul_apply, PiLp.single_apply, PiLp.zero_apply, ite_true, mul_one, mul_zero,
          add_zero, zero_add, smul_eq_mul, wX, hy0]
        dsimp only [x, y1, l]
        ring
      have hQX_small : |fderiv ℝ witnessSmoothQ u wX| ≤ 1 / 2 := by
        rw [hdQX]
        have hrewrite : x + 2 * x * l + 260 * x * (x ^ 2 - 1 + y1) =
            x * (-1 + 2 * (l + 1) + 260 * (x ^ 2 + (y1 - 1))) := by ring
        rw [hrewrite, abs_mul]
        have hx_sq : x ^ 2 < 1 / 1000 := by
          have h1 := (abs_lt.1 hx_bd).1
          have h2 := (abs_lt.1 hx_bd).2
          nlinarith only [h1, h2]
        have hfactor : |-1 + 2 * (l + 1) + 260 * (x ^ 2 + (y1 - 1))| ≤ 2 := by
          rw [abs_le]
          constructor <;>
            linarith only [hx_sq, sq_nonneg x, (abs_lt.1 hs_bd).1, (abs_lt.1 hs_bd).2,
              (abs_lt.1 hd_bd).1, (abs_lt.1 hd_bd).2]
        calc |x| * |-1 + 2 * (l + 1) + 260 * (x ^ 2 + (y1 - 1))|
            ≤ (1 / 1000 : ℝ) * 2 := mul_le_mul hx_bd.le hfactor (abs_nonneg _) (by norm_num)
          _ ≤ 1 / 2 := by norm_num
      have hξX : 1 / 2 ≤ |ξ wX| := by
        have htri : (1 : ℝ) ≤ |ξ wX| + |fderiv ℝ witnessSmoothQ u wX| := by
          calc (1 : ℝ) = |ξ wX - fderiv ℝ witnessSmoothQ u wX| := hηX.symm
            _ ≤ |ξ wX| + |fderiv ℝ witnessSmoothQ u wX| := abs_sub _ _
        linarith only [htri, hQX_small]
      have hξ_ge : 1 / 2 ≤ ‖ξ‖ := by
        have hle := ξ.le_opNorm wX
        rw [hwX_norm, mul_one, Real.norm_eq_abs] at hle
        linarith only [hξX, hle]
      have hsr_lt : Real.sqrt t < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht_pos.le ht_lt
      linarith only [hξ_ge, hsr_lt]
    · push Not at hx0
      set s : ℝ := y1 - 1
      set d : ℝ := l + 1
      set e1 : ℝ := y1 - yb1
      set v : LyapunovSpace 1 2 1 := (InnerProductSpace.toDual ℝ _).symm ξ
      have hv_norm : ‖ξ‖ = ‖v‖ := by simp [v]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have hvY1 : pdY (lyapZ v) 1 = 131 * s + d + g * e1 := by
        have h := witness_coord_subdiff_eq rfl hη 0 (EuclideanSpace.single 1 1) 0 0 0 rfl
          (by simp [h01])
        dsimp only at h
        simp only [PiLp.zero_apply, PiLp.single_apply, ite_true, h01, ite_false, mul_zero,
          mul_one, add_zero, zero_add, hy0] at h
        change pdY (lyapZ v) 1 = y1 + l + 130 * (x ^ 2 - 1 + y1) + g * (y1 - yb1) at h
        rw [hx0] at h
        dsimp only [s, d, e1]
        linarith only [h]
      have hvL : pdLam (lyapZ v) 0 = s := by
        have h := witness_coord_subdiff_eq rfl hη 0 0 (EuclideanSpace.single 0 1) 0 0 rfl rfl
        dsimp only at h
        simp only [PiLp.zero_apply, PiLp.single_apply, ite_true, mul_zero, mul_one, add_zero,
          zero_add, hy0] at h
        change pdLam (lyapZ v) 0 = x ^ 2 - 1 + y1 at h
        rw [hx0] at h
        dsimp only [s]
        linarith only [h]
      have hvYB0 : lyapYBar v 0 = g * yb0 := by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have h := witness_coord_subdiff_eq rfl hη 0 0 0 (EuclideanSpace.single 0 1) 0 rfl rfl
        dsimp only at h
        simp only [PiLp.zero_apply, PiLp.single_apply, ite_true, h10, ite_false, mul_zero,
          mul_one, add_zero, zero_add, hy0] at h
        change lyapYBar v 0 = -g * (0 - yb0) at h
        linarith only [h]
      have hvYB1 : lyapYBar v 1 = -g * e1 := by
        have h := witness_coord_subdiff_eq rfl hη 0 0 0 (EuclideanSpace.single 1 1) 0 rfl rfl
        dsimp only at h
        simp only [PiLp.zero_apply, PiLp.single_apply, ite_true, h01, ite_false, mul_zero,
          mul_one, add_zero, zero_add] at h
        change lyapYBar v 1 = -g * (y1 - yb1) at h
        dsimp only [e1]
        linarith only [h]
      have hv_sq : (131 * s + d + g * e1) ^ 2 + s ^ 2 + (g * yb0) ^ 2 + (-g * e1) ^ 2 ≤
          ‖ξ‖ ^ 2 := by
        rw [hv_norm, ← lyapMk_eta v, norm_lyapMk_sq, norm_pd_sq, eucl1_norm_sq, eucl2_norm_sq,
          eucl1_norm_sq, eucl2_norm_sq, hvY1, hvL, hvYB0, hvYB1]
        linarith only [sq_nonneg (pdX (lyapZ v) 0), sq_nonneg (pdY (lyapZ v) 0),
          sq_nonneg ‖lyapGamma v‖]
      set A : ℝ := 131 * s + d + g * e1
      have hd_eq : d = A - 131 * s - g * e1 := by dsimp only [A]; ring
      have ht_eq : t = A * s - 131 / 2 * s ^ 2 - g * s * e1 + g / 2 * yb0 ^ 2 + g / 2 * e1 ^ 2 := by
        dsimp only [t]
        rw [witnessSmoothQ, lyapCLM_x0_apply, lyapCLM_y_apply, lyapCLM_y_apply, lyapCLM_lam_apply,
          lyapCLM_yBar_apply, lyapCLM_yBar_apply, lyapCLM_gamma_apply, hy0]
        change |x| + (1 / 2 * (0 ^ 2 + y1 ^ 2) + 1 / 2 * x ^ 2 +
            l * (x ^ 2 - 1 + 0 + y1) + 65 * (x ^ 2 - 1 + 0 + y1) ^ 2 +
            g / 2 * ((0 - yb0) ^ 2 + (y1 - yb1) ^ 2)) - 1 / 2 = _
        rw [hx0, abs_zero]
        have hy1_eq : y1 = 1 + s := by dsimp only [s]; ring
        have hl_eq : l = -1 + d := by dsimp only [d]; ring
        rw [hy1_eq, hl_eq, hd_eq]
        change _ = _
        have he1_eq : 1 + s - yb1 = e1 := by dsimp only [s, e1]; ring
        rw [he1_eq]
        ring
      have hsos :
          4 * (A ^ 2 + s ^ 2 + (g * yb0) ^ 2 + (-g * e1) ^ 2) -
            (A * s - 131 / 2 * s ^ 2 - g * s * e1 + g / 2 * yb0 ^ 2 + g / 2 * e1 ^ 2) =
          3 * A ^ 2 + (A - s / 2) ^ 2 + 69 * s ^ 2 + (s / 2 + g * e1) ^ 2 +
            g * (4 * g - 1 / 2) * yb0 ^ 2 + g * (3 * g - 1 / 2) * e1 ^ 2 := by ring
      have ht_le : t ≤ 4 * ‖ξ‖ ^ 2 := by
        rw [ht_eq]
        have hg1 : 0 ≤ g * (4 * g - 1 / 2) * yb0 ^ 2 := by
          have : 0 ≤ g := by linarith only [hg_ge]
          have : 0 ≤ 4 * g - 1 / 2 := by linarith only [hg_ge]
          positivity
        have hg2 : 0 ≤ g * (3 * g - 1 / 2) * e1 ^ 2 := by
          have : 0 ≤ g := by linarith only [hg_ge]
          have : 0 ≤ 3 * g - 1 / 2 := by linarith only [hg_ge]
          positivity
        linarith only [hv_sq, hsos, hg1, hg2, sq_nonneg A, sq_nonneg (A - s / 2), sq_nonneg s,
          sq_nonneg (s / 2 + g * e1)]
      have hsq : (Real.sqrt t) ^ 2 ≤ (2 * ‖ξ‖) ^ 2 := by
        rw [Real.sq_sqrt ht_pos.le, mul_pow]
        linarith only [ht_le]
      nlinarith only [hsq, Real.sqrt_nonneg t, norm_nonneg ξ]
  have hsr_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht_pos
  calc (1 : ℝ) = (Real.sqrt t)⁻¹ * Real.sqrt t := by field_simp [hsr_pos.ne']
    _ ≤ (Real.sqrt t)⁻¹ * (2 * ‖ξ‖) := mul_le_mul_of_nonneg_left hgoal_suff (by positivity)
    _ = 2 * (Real.sqrt t)⁻¹ * ‖ξ‖ := by ring

private lemma witnessProblem_lyapunovFun_uStar :
    witnessProblem.lyapunovFun 130
      (lyapMk (pdMk witnessKKTX witnessKKTY witnessKKTLam) witnessKKTY (1 / 4)) =
      ((1 / 2 : ℝ) : EReal) := by
  set uStar : LyapunovSpace 1 2 1 :=
    lyapMk (pdMk witnessKKTX witnessKKTY witnessKKTLam) witnessKKTY (1 / 4)
  rw [witnessProblem_lyapunovFun_eq, witnessPhi0, witnessSmoothQ]
  have hY : pdY (lyapZ uStar) ∈ witnessProblem.Y := rfl
  rw [VariationalAnalysis.charIndicator_of_mem hY, add_zero, ← EReal.coe_add]
  congr 1
  simp only [uStar, lyapCLM_x0_apply, lyapCLM_y_apply, lyapCLM_lam_apply, lyapCLM_yBar_apply,
    lyapCLM_gamma_apply, lyapZ_lyapMk, lyapYBar_lyapMk, lyapGamma_lyapMk, pdX_pdMk, pdY_pdMk,
    pdLam_pdMk]
  change |(0 : ℝ)| + (1 / 2 * (0 ^ 2 + 1 ^ 2) + 1 / 2 * 0 ^ 2 +
    (-1) * (0 ^ 2 - 1 + 0 + 1) + 65 * (0 ^ 2 - 1 + 0 + 1) ^ 2 +
    (1 / 4) / 2 * ((0 - 0) ^ 2 + (1 - 1) ^ 2)) = 1 / 2
  norm_num

/-- The Lyapunov potential `witnessProblem.lyapunovFun 130` satisfies the subdifferential
Łojasiewicz property with exponent `1 / 2` at the witness KKT point `u*`. -/
theorem witnessProblem_hasSubdiffLojasiewiczAt :
    VariationalAnalysis.HasSubdiffLojasiewiczAt (witnessProblem.lyapunovFun 130)
      (lyapMk (pdMk witnessKKTX witnessKKTY witnessKKTLam) witnessKKTY (1 / 4)) (1 / 2) := by
  rw [VariationalAnalysis.hasSubdiffLojasiewiczAt_iff, witnessProblem_lyapunovFun_uStar]
  refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
    Metric.ball _ (1 / 1000), Metric.ball_mem_nhds _ (by norm_num),
    1, 2, by norm_num, by simpa only [EReal.toReal_coe] using witnessProblem_satisfiesSubdiffKLOn⟩

/-- Joint non-vacuity summary for `witnessProblem`: simultaneously witnesses closedness and
properness of `Y`, smoothness and full row rank, uniform normal-cone transversality, Lipschitz
truncated normal cone, penalty threshold `rhoThreshold ≤ 130`, constraint qualification at both
`(e₀, 0)` and the KKT point `(0, (0, 1))`, KKT stationarity, a stationary iL-ADMM sequence, `C¹`
smoothness of `f`, `h`, `F`, continuity of `g` and convexity of `closedBall 0 2`, surjectivity of
`G` and the joint constraint Jacobian at `(0, (0, 1))`, and both `HasLocalSubdiffKLAt` and
`HasSubdiffLojasiewiczAt` with exponent `1 / 2` at `u*`. -/
theorem witnessProblem_joint_nonvacuity :
    IsClosed witnessProblem.Y ∧
      witnessProblem.Y ≠ Set.univ ∧
      witnessProblem.Y.Nonempty ∧
      witnessProblem.SatisfiesSmoothAssump (Metric.closedBall 0 2)
        (witnessProblem.Y ∩ Metric.closedBall 0 2) 1 1 1 2 ∧
      witnessProblem.HasUniformTransversality (witnessProblem.Y ∩ Metric.closedBall 0 2) 1 ∧
      HasLipschitzNormalCone witnessProblem.Y (boundedNormalConeBall witnessProblem.Y 1) 1 ∧
      rhoThreshold 1 1 1 1 1 ≤ 130 ∧
      witnessProblem.SatisfiesCQ (EuclideanSpace.single 0 1) 0 ∧
      witnessProblem.SatisfiesCQ witnessKKTX witnessKKTY ∧
      witnessProblem.IsKKTWith witnessKKTX witnessKKTY witnessKKTLam ∧
      witnessProblem.IsILADMMSeq 130 1 1 1 1 1
        (fun _ ↦ witnessKKTX) (fun _ ↦ witnessKKTY) (fun _ ↦ witnessKKTLam)
        (fun _ ↦ 1) (fun _ ↦ 1) ∧
      witnessProblem.IsBacktrackingSeq 130 5 2 1 1 (fun _ ↦ 1) 1 1 1
        (fun _ _ ↦ witnessKKTX) (fun _ _ ↦ witnessKKTY) (fun _ _ ↦ witnessKKTLam)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) ∧
      VariationalAnalysis.HasLocalSubdiffKLAt (witnessProblem.lyapunovFun 130)
        (lyapMk (pdMk witnessKKTX witnessKKTY witnessKKTLam) witnessKKTY (1 / 4)) ∧
      ContDiff ℝ 1 witnessProblem.f ∧
      ContDiff ℝ 1 witnessProblem.h ∧
      ContDiff ℝ 1 witnessProblem.F ∧
      ContinuousOn witnessProblem.g (Metric.closedBall 0 2) ∧
      Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) ∧
      Function.Surjective (matrixCLM witnessProblem.G) ∧
      Function.Surjective (fun w : WithLp 2
          (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) ↦
        fderiv ℝ witnessProblem.F witnessKKTX (WithLp.ofLp w).1 +
          matrixCLM witnessProblem.G (WithLp.ofLp w).2) ∧
      witnessProblem.IsKKTPoint witnessKKTX witnessKKTY ∧
      VariationalAnalysis.HasSubdiffLojasiewiczAt (witnessProblem.lyapunovFun 130)
        (lyapMk (pdMk witnessKKTX witnessKKTY witnessKKTLam) witnessKKTY (1 / 4)) (1 / 2) ∧
      witnessKKTX ∈ Metric.closedBall 0 2 ∧
      witnessKKTY ∈ witnessProblem.Y ∩ Metric.closedBall 0 2 ∧
      (∀ x, witnessProblem.g x ≠ ⊥) := by
  have hG_surj : Function.Surjective (matrixCLM witnessProblem.G) := by
    intro z
    refine ⟨WithLp.toLp 2 ![z 0, 0], ?_⟩
    apply eucl1_ext
    rw [witnessProblem_G_apply]
    simp
  have hJ_surj : Function.Surjective (fun w : WithLp 2
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) ↦
      fderiv ℝ witnessProblem.F witnessKKTX (WithLp.ofLp w).1 +
        matrixCLM witnessProblem.G (WithLp.ofLp w).2) := by
    intro z
    obtain ⟨dy, rfl⟩ := hG_surj z
    refine ⟨WithLp.toLp 2 (0, dy), ?_⟩
    simp
  have hx_mem : witnessKKTX ∈ Metric.closedBall 0 2 := by
    simp [witnessKKTX, Metric.mem_closedBall]
  have hy_mem : witnessKKTY ∈ witnessProblem.Y ∩ Metric.closedBall 0 2 := by
    refine ⟨rfl, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖witnessKKTY‖ ^ 2 ≤ 2 ^ 2 := by
      rw [witnessKKTY, eucl2_norm_sq]
      norm_num
    nlinarith [norm_nonneg witnessKKTY]
  refine ⟨witnessProblem_Y_props.1, witnessProblem_Y_props.2.1, witnessProblem_Y_props.2.2,
    witnessProblem_satisfiesSmoothAssump, witnessProblem_hasUniformTransversality,
    witnessProblem_hasLipschitzNormalCone, by rw [rhoThreshold_def]; norm_num,
    witnessProblem_satisfiesCQ_feasible, witnessProblem_satisfiesCQ_kkt,
    witnessProblem_isKKTWith, witnessProblem_isILADMMSeq, witnessProblem_isBacktrackingSeq,
    witnessProblem_hasSubdiffLojasiewiczAt.hasLocalSubdiffKLAt,
    witnessProblem_contDiff_f, witnessProblem_contDiff_h, witnessProblem_contDiff_F,
    witnessProblem_continuousOn_g, convex_closedBall 0 2, hG_surj, hJ_surj,
    (ConstrainedOptProblem.isKKTPoint_iff witnessProblem).2
      ⟨witnessKKTLam, witnessProblem_isKKTWith⟩,
    witnessProblem_hasSubdiffLojasiewiczAt, hx_mem, hy_mem,
    fun x ↦ by rw [witnessProblem_g_apply]; exact EReal.coe_ne_bot _⟩

end IntendedDomainWitness

end

end Papers.arxiv_2503_01060
