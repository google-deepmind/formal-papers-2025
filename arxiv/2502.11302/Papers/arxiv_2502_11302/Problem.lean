module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank E. Curtis, Shima Dezfulian, Andreas
   Waechter, "An interior-point algorithm for continuous nonlinearly constrained optimization
   with noisy function and derivative evaluations", arXiv:2502.11302 (v1),
   https://arxiv.org/abs/2502.11302, DOI: https://doi.org/10.1007/s10107-026-02433-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2502_11302.BlockLinearAlgebra

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Nonlinear Program, Noisy Oracle, Barrier Subproblem, and KKT Conditions (`arxiv-2502.11302`)

Formalizes Section 2 of Curtis, Dezfulian, and Wächter (*An Interior-Point
Algorithm for Continuous Nonlinearly Constrained Optimization with Noisy Function and Derivative
Evaluations*): positive-part infeasibility calculus, `NlpProblem`, `NoisyOracle`, `NoiseBounds`,
true/noisy barrier formulations, and first-order KKT and infeasibility stationarity predicates.

## Main declarations

- Infeasibility penalty & calculus: `posPartVec`, `halfNormSqPosPart`,
  `hasFDerivAt_halfNormSqPosPart`, `NlpProblem.infeasObj`, `NlpProblem.hasGradientAt_infeasObj`,
  `NlpProblem.continuousOn_gradient_infeasObj`.
- Problem, oracle & barrier subproblem: `NlpProblem`, `NoisyOracle`, `NoiseBounds`,
  `NoiseBounds.IsPos`, `NlpProblem.trueGrad0`, `NlpProblem.trueJacI`,
  `NlpProblem.trueBarrier{Obj,Con,Grad,Jac}`, `NoisyOracle.barrier{Obj,Con,Grad,Jac}`.
- Optimality predicates: `NlpProblem.IsNlpKKT`, `NlpProblem.IsInfeasStationary`,
  `NlpProblem.IsStrictInfeasStationary`, `NlpProblem.IsSlackInfeasStationary`,
  `NlpProblem.IsBarrierKKT`.

## Source correspondence

* `body.tex`, Section 2:
  `(1)`, `(3)`–`(9)`,
  `(7)`, `(8)`, `(10)`,
  `(11)`.

## Formalization notes

* Clarification (`Eq. (6)`, `body.tex:90-93`): for fixed `s ≥ 0` with
  `c̄_I(x) + s ≥ 0`, slack stationarity implies infeasibility stationarity, whereas equivalence
  with `(4)` holds existentially over `s` (choosing `s = max(-c̄_I(x), 0)`).
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

/-! ### 3. Positive-Part Norm and Infeasibility Objective Gradient -/

section PosPartCalculus

variable {q : ℕ}

/-- Componentwise positive part `max(v, 0)` in `EuclideanSpace ℝ (Fin q)`. -/
def posPartVec (v : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun i ↦ max (v i) 0

theorem posPartVec_def (v : EuclideanSpace ℝ (Fin q)) :
    posPartVec v = WithLp.toLp 2 fun i ↦ max (v i) 0 := by rfl

@[simp, grind =]
theorem posPartVec_apply (v : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    posPartVec v i = max (v i) 0 := by rfl

theorem posPartVec_nonneg (v : EuclideanSpace ℝ (Fin q)) (i : Fin q) : 0 ≤ posPartVec v i :=
  le_max_right _ _

theorem posPartVec_eq_zero_iff (v : EuclideanSpace ℝ (Fin q)) :
    posPartVec v = 0 ↔ ∀ i, v i ≤ 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi := congrArg (fun w : EuclideanSpace ℝ (Fin q) ↦ w i) h
    simpa [posPartVec_apply] using hi
  · ext i
    change max (v i) 0 = 0
    exact max_eq_right (h i)

theorem norm_posPartVec_le (v : EuclideanSpace ℝ (Fin q)) : ‖posPartVec v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [posPartVec_apply, Real.norm_eq_abs, sq_abs]
  rcases le_total (v i) 0 with h | h <;> simp [h, sq_nonneg]

/-- Quadratic infeasibility penalty `1/2 * ‖max(v, 0)‖^2`. -/
def halfNormSqPosPart (v : EuclideanSpace ℝ (Fin q)) : ℝ :=
  (1 / 2 : ℝ) * ‖posPartVec v‖ ^ 2

theorem halfNormSqPosPart_def (v : EuclideanSpace ℝ (Fin q)) :
    halfNormSqPosPart v = (1 / 2 : ℝ) * ‖posPartVec v‖ ^ 2 := by rfl

private lemma hasDerivAt_halfSqPosPart_scalar (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * max x 0 ^ 2) (max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hEq : (fun x : ℝ ↦ (1 / 2 : ℝ) * max x 0 ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds ht] with x hx; simp [hx.le]
    simpa [ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, smul_zero, sub_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * c)] with h hh
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hmax : |max h 0| ≤ |h| := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self h) (abs_nonneg h)
    calc ‖(1 / 2 : ℝ) * max h 0 ^ 2‖ = (1 / 2 : ℝ) * |max h 0| * |max h 0| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow, sq]; ring
      _ ≤ (1 / 2 : ℝ) * |h| * |h| := by gcongr
      _ ≤ (1 / 2 : ℝ) * (2 * c) * |h| := by gcongr
      _ = c * ‖h‖ := by rw [Real.norm_eq_abs]; ring
  · have hEq : (fun x : ℝ ↦ (1 / 2 : ℝ) * max x 0 ^ 2) =ᶠ[𝓝 t]
        fun x ↦ (1 / 2 : ℝ) * x ^ 2 := by
      filter_upwards [eventually_gt_nhds ht] with x hx; simp [hx.le]
    have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) t t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
    simpa [ht.le] using hd.congr_of_eventuallyEq hEq

theorem hasFDerivAt_halfNormSqPosPart (v : EuclideanSpace ℝ (Fin q)) :
    HasFDerivAt halfNormSqPosPart
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin q)) (posPartVec v)) v := by
  have hsum_eq : (halfNormSqPosPart : EuclideanSpace ℝ (Fin q) → ℝ) =
      fun w ↦ ∑ i : Fin q, (1 / 2 : ℝ) * max (w i) 0 ^ 2 := by
    ext w
    rw [halfNormSqPosPart_def, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsum_eq]
  have hcoord : ∀ i : Fin q,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin q) ↦ (1 / 2 : ℝ) * max (w i) 0 ^ 2)
        ((max (v i) 0) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ)) v := by
    intro i
    let L : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (hasDerivAt_halfSqPosPart_scalar (v i)).comp_hasFDerivAt (f := L) v L.hasFDerivAt
  convert HasFDerivAt.fun_sum (fun i _ ↦ hcoord i) using 1
  ext h
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    mul_comm]

theorem hasGradientAt_halfNormSqPosPart (v : EuclideanSpace ℝ (Fin q)) :
    HasGradientAt halfNormSqPosPart (posPartVec v) v :=
  hasFDerivAt_halfNormSqPosPart v

end PosPartCalculus

/-! ### 4. Nonlinear Program, Noisy Oracle, Noise Bounds, and Barrier Formulations -/

section ProblemAndOracle

/-- Continuous nonlinear inequality-constrained problem `min f̄_0(x) s.t. c̄_I(x) ≤ 0`. -/
structure NlpProblem (n q : ℕ) where
  /-- True objective function `f̄_0 : ℝ^n → ℝ`. -/
  fBar0 : EuclideanSpace ℝ (Fin n) → ℝ
  /-- True inequality constraint vector `c̄_I : ℝ^n → ℝ^q`. -/
  cBarI : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)

/-- Deterministic noisy oracle returning approximations `(f_0, g_0, c_I, J_I)` of true values. -/
structure NoisyOracle (n q : ℕ) where
  /-- Noisy objective oracle `f_0 : ℝ^n → ℝ`. -/
  f0 : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Noisy objective gradient oracle `g_0 : ℝ^n → ℝ^n`. -/
  g0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Noisy inequality constraint oracle `c_I : ℝ^n → ℝ^q`. -/
  cI : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)
  /-- Noisy inequality constraint Jacobian oracle `J_I : ℝ^n → ℝ^{q × n}`. -/
  JI : EuclideanSpace ℝ (Fin n) → Matrix (Fin q) (Fin n) ℝ

/-- Deterministic noise-level bounds `(ε_f, ε_g, ε_c, ε_J)`. -/
structure NoiseBounds where
  /-- Uniform bound `ε_f > 0` on objective function evaluation noise. -/
  epsF : ℝ
  /-- Uniform Euclidean bound `ε_g > 0` on objective gradient evaluation noise. -/
  epsG : ℝ
  /-- Uniform Euclidean bound `ε_c > 0` on constraint evaluation noise. -/
  epsC : ℝ
  /-- Uniform operator-2-norm bound `ε_J > 0` on constraint Jacobian evaluation noise. -/
  epsJ : ℝ

/-- Strict positivity `(ε_f, ε_g, ε_c, ε_J) ∈ (0, ∞)^4` of noise bounds. -/
@[expose] def NoiseBounds.IsPos (ε : NoiseBounds) : Prop :=
  0 < ε.epsF ∧ 0 < ε.epsG ∧ 0 < ε.epsC ∧ 0 < ε.epsJ

variable {n q : ℕ}

/-- True objective gradient `ḡ_0(x) = ∇ f̄_0(x)`. -/
def NlpProblem.trueGrad0 (P : NlpProblem n q) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  gradient P.fBar0 x

/-- True constraint Jacobian `J̄_I(x) = ∇ c̄_I(x)^T ∈ ℝ^{q × n}`. -/
def NlpProblem.trueJacI (P : NlpProblem n q) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin q) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ P.cBarI x (EuclideanSpace.single j 1)).ofLp i

theorem NlpProblem.trueGrad0_def (P : NlpProblem n q) (x : EuclideanSpace ℝ (Fin n)) :
    P.trueGrad0 x = gradient P.fBar0 x := by rfl

theorem NlpProblem.trueJacI_def (P : NlpProblem n q) (x : EuclideanSpace ℝ (Fin n)) :
    P.trueJacI x = Matrix.of fun i j ↦ (fderiv ℝ P.cBarI x (EuclideanSpace.single j 1)).ofLp i :=
  by rfl

theorem NlpProblem.toContinuousLinearMap_trueJacI (P : NlpProblem n q)
    (x : EuclideanSpace ℝ (Fin n)) :
    LinearMap.toContinuousLinearMap (P.trueJacI x).toEuclideanLin = fderiv ℝ P.cBarI x := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ext i
  change ((P.trueJacI x) *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i =
    (fderiv ℝ P.cBarI x (EuclideanSpace.single j (1 : ℝ))).ofLp i
  have hsingle : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j (1 : ℝ) := by
    ext k; simp [PiLp.single_apply, Pi.single_apply]
  rw [hsingle, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  rfl

theorem NlpProblem.l2_opNorm_trueJacI_eq (P : NlpProblem n q) (x : EuclideanSpace ℝ (Fin n)) :
    ‖P.trueJacI x‖ = ‖fderiv ℝ P.cBarI x‖ := by
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, P.toContinuousLinearMap_trueJacI]

theorem NlpProblem.l2_opNorm_trueJacI_sub_eq (P : NlpProblem n q)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖P.trueJacI x - P.trueJacI y‖ = ‖fderiv ℝ P.cBarI x - fderiv ℝ P.cBarI y‖ := by
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, map_sub, map_sub,
    P.toContinuousLinearMap_trueJacI, P.toContinuousLinearMap_trueJacI]

/-- Infeasibility objective `1/2 * ‖max(c̄_I(x), 0)‖^2` (`(3)`). -/
def NlpProblem.infeasObj (P : NlpProblem n q) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  halfNormSqPosPart (P.cBarI x)

theorem NlpProblem.infeasObj_def (P : NlpProblem n q) (x : EuclideanSpace ℝ (Fin n)) :
    P.infeasObj x = halfNormSqPosPart (P.cBarI x) := by rfl

theorem NlpProblem.hasGradientAt_infeasObj (P : NlpProblem n q) {x : EuclideanSpace ℝ (Fin n)}
    (hc : DifferentiableAt ℝ P.cBarI x) :
    HasGradientAt P.infeasObj
      (WithLp.toLp 2 ((P.trueJacI x)ᵀ *ᵥ (posPartVec (P.cBarI x)).ofLp)) x := by
  have hcomp := (hasFDerivAt_halfNormSqPosPart (P.cBarI x)).comp x hc.hasFDerivAt
  rw [← P.toContinuousLinearMap_trueJacI x] at hcomp
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd_eq :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp.toLp 2 ((P.trueJacI x)ᵀ *ᵥ (posPartVec (P.cBarI x)).ofLp)) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin q))
        (posPartVec (P.cBarI x))).comp
        (LinearMap.toContinuousLinearMap (P.trueJacI x).toEuclideanLin) := by
    ext h
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      LinearMap.coe_toContinuousLinearMap', EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change h.ofLp ⬝ᵥ ((P.trueJacI x)ᵀ *ᵥ (posPartVec (P.cBarI x)).ofLp) =
      ((P.trueJacI x) *ᵥ h.ofLp) ⬝ᵥ (posPartVec (P.cBarI x)).ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose]
  rwa [← hd_eq] at hcomp

theorem NlpProblem.gradient_infeasObj_eq (P : NlpProblem n q) {x : EuclideanSpace ℝ (Fin n)}
    (hc : DifferentiableAt ℝ P.cBarI x) :
    gradient P.infeasObj x =
      WithLp.toLp 2 ((P.trueJacI x)ᵀ *ᵥ (posPartVec (P.cBarI x)).ofLp) :=
  (P.hasGradientAt_infeasObj hc).gradient

theorem NlpProblem.continuousOn_gradient_infeasObj (P : NlpProblem n q)
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsOpen X) (hc : ContDiffOn ℝ 1 P.cBarI X) :
    ContinuousOn (gradient P.infeasObj) X := by
  have hdiff : ∀ x ∈ X, DifferentiableAt ℝ P.cBarI x := fun x hx ↦
    (hc.differentiableOn one_ne_zero x hx).differentiableAt (hX.mem_nhds hx)
  have hcont_pos : Continuous fun v : EuclideanSpace ℝ (Fin q) ↦ posPartVec v :=
    (PiLp.continuous_toLp 2 (fun _ : Fin q ↦ ℝ)).comp
      (continuous_pi fun i ↦ (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).max continuous_const)
  have hcont_fd : ContinuousOn (fun x ↦ fderiv ℝ P.cBarI x) X :=
    (hc.continuousOn_fderivWithin hX.uniqueDiffOn le_rfl).congr fun x hx ↦
      (fderivWithin_eq_fderiv (hX.uniqueDiffOn x hx) (hdiff x hx)).symm
  have hcont_Jij : ∀ i j, ContinuousOn (fun x ↦ P.trueJacI x i j) X := fun i j ↦
    ((continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin q ↦ ℝ)).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin q))
          (EuclideanSpace.single j (1 : ℝ))).continuous)).comp_continuousOn hcont_fd
  refine ContinuousOn.congr ?_ fun x hx ↦ P.gradient_infeasObj_eq (hdiff x hx)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun j ↦ ?_)
  simp only [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
  have hci : ContinuousOn (fun x ↦ (posPartVec (P.cBarI x)).ofLp i) X :=
    (continuous_apply i).comp_continuousOn
      ((PiLp.continuous_ofLp 2 (fun _ : Fin q ↦ ℝ)).comp_continuousOn
        (hcont_pos.comp_continuousOn hc.continuousOn))
  exact hci.mul (hcont_Jij i j)

/-- True barrier objective `f̄(z) = f̄_0(x) - μ ∑ log(s^(i))`. -/
def NlpProblem.trueBarrierObj (P : NlpProblem n q) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : ℝ :=
  P.fBar0 (primalX z) - μ * ∑ i : Fin q, Real.log (primalS z i)

/-- True slack-equality barrier constraint `c̄(z) = c̄_I(x) + s`. -/
def NlpProblem.trueBarrierCon (P : NlpProblem n q)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : EuclideanSpace ℝ (Fin q) :=
  P.cBarI (primalX z) + primalS z

/-- True scaled barrier gradient `ḡ(z) = [ḡ_0(x); -μ e]`. -/
def NlpProblem.trueBarrierGrad (P : NlpProblem n q) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : EuclideanSpace ℝ (Fin n ⊕ Fin q) :=
  combinedGrad (P.trueGrad0 (primalX z)) μ

/-- True scaled barrier Jacobian `J̄(z) = [J̄_I(x)  diag(s)]`. -/
def NlpProblem.trueBarrierJac (P : NlpProblem n q)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ :=
  combinedJac (P.trueJacI (primalX z)) (primalS z)

/-- Noisy barrier objective `f(z) = f_0(x) - μ ∑ log(s^(i))`. -/
def NoisyOracle.barrierObj (O : NoisyOracle n q) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : ℝ :=
  O.f0 (primalX z) - μ * ∑ i : Fin q, Real.log (primalS z i)

/-- Noisy slack-equality barrier constraint `c(z) = c_I(x) + s`. -/
def NoisyOracle.barrierCon (O : NoisyOracle n q)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : EuclideanSpace ℝ (Fin q) :=
  O.cI (primalX z) + primalS z

/-- Noisy scaled barrier gradient `g(z) = [g_0(x); -μ e]`. -/
def NoisyOracle.barrierGrad (O : NoisyOracle n q) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : EuclideanSpace ℝ (Fin n ⊕ Fin q) :=
  combinedGrad (O.g0 (primalX z)) μ

/-- Noisy scaled barrier Jacobian `J(z) = [J_I(x)  diag(s)]`. -/
def NoisyOracle.barrierJac (O : NoisyOracle n q)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ :=
  combinedJac (O.JI (primalX z)) (primalS z)

theorem NlpProblem.trueBarrierObj_def (P : NlpProblem n q) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    P.trueBarrierObj μ z = P.fBar0 (primalX z) - μ * ∑ i : Fin q, Real.log (primalS z i) := by rfl

theorem NlpProblem.trueBarrierCon_def (P : NlpProblem n q)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    P.trueBarrierCon z = P.cBarI (primalX z) + primalS z := by rfl

theorem NlpProblem.trueBarrierGrad_def (P : NlpProblem n q) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    P.trueBarrierGrad μ z = combinedGrad (P.trueGrad0 (primalX z)) μ := by rfl

theorem NlpProblem.trueBarrierJac_def (P : NlpProblem n q)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    P.trueBarrierJac z = combinedJac (P.trueJacI (primalX z)) (primalS z) := by rfl

theorem NoisyOracle.barrierObj_def (O : NoisyOracle n q) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    O.barrierObj μ z = O.f0 (primalX z) - μ * ∑ i : Fin q, Real.log (primalS z i) := by rfl

theorem NoisyOracle.barrierCon_def (O : NoisyOracle n q)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    O.barrierCon z = O.cI (primalX z) + primalS z := by rfl

theorem NoisyOracle.barrierGrad_def (O : NoisyOracle n q) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    O.barrierGrad μ z = combinedGrad (O.g0 (primalX z)) μ := by rfl

theorem NoisyOracle.barrierJac_def (O : NoisyOracle n q)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    O.barrierJac z = combinedJac (O.JI (primalX z)) (primalS z) := by rfl

end ProblemAndOracle

/-! ### 5. KKT Conditions and Infeasibility Stationarity -/

section OptimalityPredicates

variable {n q : ℕ}

/-- First-order KKT conditions for `(1)`. -/
@[expose] def NlpProblem.IsNlpKKT (P : NlpProblem n q) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin q)) : Prop :=
  DifferentiableAt ℝ P.fBar0 x ∧ DifferentiableAt ℝ P.cBarI x ∧
    (P.trueGrad0 x).ofLp + (P.trueJacI x)ᵀ *ᵥ y.ofLp = 0 ∧
    (∀ i, P.cBarI x i ≤ 0) ∧ (∀ i, 0 ≤ y i) ∧ ⟪P.cBarI x, y⟫_ℝ = 0

/-- First-order infeasibility stationarity `(4)`. -/
@[expose] def NlpProblem.IsInfeasStationary (P : NlpProblem n q) (x : EuclideanSpace ℝ (Fin n)) :
    Prop :=
  DifferentiableAt ℝ P.cBarI x ∧ (P.trueJacI x)ᵀ *ᵥ (posPartVec (P.cBarI x)).ofLp = 0

/-- Strictly infeasible stationary point (`(4)` with `c̄_I(x) ≰ 0`). -/
@[expose] def NlpProblem.IsStrictInfeasStationary (P : NlpProblem n q)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsInfeasStationary x ∧ ¬ (∀ i, P.cBarI x i ≤ 0)

/-- Slack-augmented infeasibility stationarity `(6)`. -/
@[expose] def NlpProblem.IsSlackInfeasStationary (P : NlpProblem n q) (x : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin q)) : Prop :=
  DifferentiableAt ℝ P.cBarI x ∧ (P.trueJacI x)ᵀ *ᵥ (P.cBarI x + s).ofLp = 0 ∧
    (diagMat s) *ᵥ (P.cBarI x + s).ofLp = 0

/-- First-order KKT conditions `(8)` for the barrier subproblem. -/
@[expose] def NlpProblem.IsBarrierKKT (P : NlpProblem n q) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (s y : EuclideanSpace ℝ (Fin q)) : Prop :=
  DifferentiableAt ℝ P.fBar0 x ∧ DifferentiableAt ℝ P.cBarI x ∧
    (P.trueGrad0 x).ofLp + (P.trueJacI x)ᵀ *ᵥ y.ofLp = 0 ∧
    (∀ i, -(μ / s i) + y i = 0) ∧ P.cBarI x + s = 0 ∧ ∀ i, 0 < s i

theorem NlpProblem.IsSlackInfeasStationary.compl_add_eq_posPart {P : NlpProblem n q}
    {x : EuclideanSpace ℝ (Fin n)} {s : EuclideanSpace ℝ (Fin q)}
    (hs : ∀ i, 0 ≤ s i) (hc : ∀ i, 0 ≤ (P.cBarI x + s) i)
    (hstat : P.IsSlackInfeasStationary x s) :
    P.cBarI x + s = posPartVec (P.cBarI x) := by
  ext i
  have hprod : s i * (P.cBarI x i + s i) = 0 := by
    simpa [diagMat_def, Matrix.mulVec_diagonal] using congrFun hstat.2.2 i
  rcases mul_eq_zero.mp hprod with hsi | hci
  · have hci_nn : 0 ≤ P.cBarI x i := by have := hc i; change 0 ≤ P.cBarI x i + s i at this; linarith
    change P.cBarI x i + s i = max (P.cBarI x i) 0
    simp [hsi, hci_nn]
  · have hc_le : P.cBarI x i ≤ 0 := by linarith [hs i]
    change P.cBarI x i + s i = max (P.cBarI x i) 0
    rw [hci, max_eq_right hc_le]

theorem NlpProblem.IsSlackInfeasStationary.isInfeasStationary {P : NlpProblem n q}
    {x : EuclideanSpace ℝ (Fin n)} {s : EuclideanSpace ℝ (Fin q)}
    (hs : ∀ i, 0 ≤ s i) (hc : ∀ i, 0 ≤ (P.cBarI x + s) i)
    (hstat : P.IsSlackInfeasStationary x s) : P.IsInfeasStationary x := by
  refine ⟨hstat.1, ?_⟩
  rw [← hstat.compl_add_eq_posPart hs hc]
  exact hstat.2.1

theorem NlpProblem.isInfeasStationary_iff_exists_isSlackInfeasStationary (P : NlpProblem n q)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.IsInfeasStationary x ↔
      ∃ s : EuclideanSpace ℝ (Fin q),
        (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ (P.cBarI x + s) i) ∧ P.IsSlackInfeasStationary x s := by
  refine ⟨fun hstat ↦ ?_, fun ⟨s, hs, hc, hstat⟩ ↦ hstat.isInfeasStationary hs hc⟩
  let s : EuclideanSpace ℝ (Fin q) := posPartVec (-P.cBarI x)
  have hsum : P.cBarI x + s = posPartVec (P.cBarI x) := by
    ext i
    change P.cBarI x i + max (-P.cBarI x i) 0 = max (P.cBarI x i) 0
    rcases le_total (P.cBarI x i) 0 with h | h <;> simp [h]
  refine ⟨s, fun i ↦ posPartVec_nonneg _ i, fun i ↦ ?_, hstat.1, ?_, ?_⟩
  · rw [hsum]; exact posPartVec_nonneg _ i
  · rw [hsum]; exact hstat.2
  · ext i
    simp only [diagMat_def, Matrix.mulVec_diagonal]
    change s i * (P.cBarI x i + s i) = 0
    rcases le_total (P.cBarI x i) 0 with h | h
    · have hc0 : P.cBarI x i + s i = 0 := by
        change P.cBarI x i + max (-P.cBarI x i) 0 = 0; simp [h]
      rw [hc0, mul_zero]
    · have hs0 : s i = 0 := by change max (-P.cBarI x i) 0 = 0; simp [h]
      rw [hs0, zero_mul]

theorem NlpProblem.isSlackInfeasStationary_iff_barrierJac_transpose_mulVec
    (P : NlpProblem n q) (z : EuclideanSpace ℝ (Fin n ⊕ Fin q)) :
    P.IsSlackInfeasStationary (primalX z) (primalS z) ↔
      DifferentiableAt ℝ P.cBarI (primalX z) ∧
        (P.trueBarrierJac z)ᵀ *ᵥ (P.trueBarrierCon z).ofLp = 0 := by
  have hcomp : (P.trueBarrierJac z)ᵀ *ᵥ (P.trueBarrierCon z).ofLp =
      Sum.elim ((P.trueJacI (primalX z))ᵀ *ᵥ (P.cBarI (primalX z) + primalS z).ofLp)
        ((diagMat (primalS z)) *ᵥ (P.cBarI (primalX z) + primalS z).ofLp) := by
    ext (i | i) <;>
      simp [NlpProblem.trueBarrierJac_def, NlpProblem.trueBarrierCon_def, combinedJac_def,
        Matrix.transpose_fromCols, Matrix.fromRows_mulVec]
  rw [hcomp, IsSlackInfeasStationary]
  constructor
  · rintro ⟨hc, h1, h2⟩
    refine ⟨hc, ?_⟩
    ext (i | i)
    · simpa using congrFun h1 i
    · simpa using congrFun h2 i
  · rintro ⟨hc, h⟩
    refine ⟨hc, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simpa using congrFun h (Sum.inl i)
    · simpa using congrFun h (Sum.inr i)

theorem NlpProblem.isBarrierKKT_iff_scaled (P : NlpProblem n q) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s y : EuclideanSpace ℝ (Fin q)) :
    P.IsBarrierKKT μ x s y ↔
      DifferentiableAt ℝ P.fBar0 x ∧ DifferentiableAt ℝ P.cBarI x ∧
        (P.trueBarrierGrad μ (mkPrimal x s)).ofLp +
          (P.trueBarrierJac (mkPrimal x s))ᵀ *ᵥ y.ofLp = 0 ∧
        P.trueBarrierCon (mkPrimal x s) = 0 ∧ ∀ i, 0 < s i := by
  have hdual : (P.trueBarrierGrad μ (mkPrimal x s)).ofLp +
        (P.trueBarrierJac (mkPrimal x s))ᵀ *ᵥ y.ofLp =
      Sum.elim ((P.trueGrad0 x).ofLp + (P.trueJacI x)ᵀ *ᵥ y.ofLp)
        (fun i ↦ -μ + s i * y i) := by
    rw [NlpProblem.trueBarrierGrad_def, NlpProblem.trueBarrierJac_def,
      primalX_mkPrimal, primalS_mkPrimal]
    ext (i | i) <;>
      simp [combinedGrad_def, combinedJac_def, mkPrimal_def, Matrix.transpose_fromCols,
        Matrix.fromRows_mulVec, diagMat_def, Matrix.mulVec_diagonal]
  rw [IsBarrierKKT, hdual, NlpProblem.trueBarrierCon_def, primalX_mkPrimal, primalS_mkPrimal]
  constructor
  · rintro ⟨hf, hc_diff, hg, hy, hc, hs⟩
    refine ⟨hf, hc_diff, funext fun i ↦ ?_, hc, hs⟩
    rcases i with j | j
    · simpa using congrFun hg j
    · have hj := hy j
      have hsj : s j ≠ 0 := (hs j).ne'
      calc -μ + s j * y j = s j * (-(μ / s j) + y j) := by field_simp
        _ = 0 := by rw [hj, mul_zero]
  · rintro ⟨hf, hc_diff, hgrad, hc, hs⟩
    refine ⟨hf, hc_diff, funext fun j ↦ ?_, fun j ↦ ?_, hc, hs⟩
    · simpa using congrFun hgrad (Sum.inl j)
    · have hj : -μ + s j * y j = 0 := by simpa using congrFun hgrad (Sum.inr j)
      have hsj : s j ≠ 0 := (hs j).ne'
      calc -(μ / s j) + y j = (-μ + s j * y j) / s j := by field_simp
        _ = 0 := by rw [hj, zero_div]

end OptimalityPredicates

end

end Papers.arxiv_2502_11302
