module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant A. Joshi, Saviz Mowlavi, Mouhacine
   Benosman, "A Dual Ensemble Kalman Filter Approach to Robust Control of Nonlinear Systems: An
   Application to Partial Differential Equations", arXiv:2508.21684,
   https://arxiv.org/abs/2508.21684v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21684.Helpers

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Control-Affine HJB Verification, Simulator Implementation, and Lyapunov Redesign

Formalization of Section III of:
Anant A. Joshi, Saviz Mowlavi, and Mouhacine Benosman, *A Dual Ensemble Kalman Filter Approach to
Robust Control of Nonlinear Systems: An Application to Partial Differential Equations*,
`arXiv:2508.21684`.

## Main declarations

- `nonlinearOptimalControl_minimizer_le`, `nonlinearOptimalControl_eq_minimizer_iff`,
  `nonlinear_hjb_verification`: global quadratic optimality and uniqueness of
  the HJB feedback law `ū = -R⁻¹ b(x)ᵀ ∇φ` and finite-horizon HJB verification theorem.
- `nonlinearSimHamiltonian_minimizer_le`, `nonlinearSimHamiltonian_eq_minimizer_iff`,
  `nonlinear_system_id_b_from_simulator`,
  `nonlinear_algRobustControl_branches_consistent`: global optimality and
  uniqueness for the nonlinear simulator control Hamiltonian, basis-vector recovery of `b(x)`, and
  consistency of the known-`b` and unknown-`b` branches of nonlinear Algorithm 1.
- `grad_lyapunov_ne_zero_of_assumptions`, `nonlinear_lyapunov_redesign_dissipation`,
  `nonlinear_lyapunov_redesign_local_asymptotic_stability`,
  `nonlinear_lyapunov_redesign_asymptotic_stability` (Assumption 4, Proposition 2):
  nonvanishing gradient, strict instantaneous Lyapunov dissipation, local asymptotic stability
  without radial unboundedness, and global asymptotic stability under radial unboundedness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.21684v1`):
- Section III-A (`main.tex:382-396`): `nonlinearOptimalControl_minimizer_le`,
  `nonlinearOptimalControl_eq_minimizer_iff`, `nonlinear_hjb_verification`.
- Section III-B (`main.tex:400-456`, Proposition 2):
  `grad_lyapunov_ne_zero_of_assumptions`, `nonlinear_lyapunov_redesign_dissipation`,
  `nonlinear_lyapunov_redesign_local_asymptotic_stability`,
  `nonlinear_lyapunov_redesign_asymptotic_stability`.
- Section III-C (`main.tex:462-466`): `nonlinearSimHamiltonian_minimizer_le`,
  `nonlinearSimHamiltonian_eq_minimizer_iff`, `nonlinear_system_id_b_from_simulator`,
  `nonlinear_algRobustControl_branches_consistent`.

## Formalization notes

See `Papers/arxiv_2508_21684/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2508_21684/Counterexamples.lean`.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2508_21684

/-! ### 1. Nonlinear HJB Verification, Simulator Identification, and Algorithm 1 -/

section NonlinearHJB

variable {n m : Type*}

private lemma hjb_quadForm_diff [Fintype n] [Fintype m] [DecidableEq m]
    (a : (n → ℝ) → (n → ℝ)) (b : (n → ℝ) → Matrix n m ℝ)
    (c : (n → ℝ) → ℝ) {R : Matrix m m ℝ} (hR : R.PosDef)
    (g : n → ℝ) (x : n → ℝ) (u : m → ℝ) :
    let ustar := -(R⁻¹ *ᵥ ((b x)ᵀ *ᵥ g))
    (g ⬝ᵥ (a x + b x *ᵥ u) + (1 / 2 : ℝ) * nonlinearRunningCost c R x u) -
      (g ⬝ᵥ (a x + b x *ᵥ ustar) + (1 / 2 : ℝ) * nonlinearRunningCost c R x ustar) =
      (1 / 2 : ℝ) * ((u - ustar) ⬝ᵥ (R *ᵥ (u - ustar))) := by
  intro ustar
  set d := u - ustar
  have hu : u = ustar + d := by simp [d]
  have hRustar : R *ᵥ ustar = -((b x)ᵀ *ᵥ g) := by
    simp only [ustar, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit), Matrix.one_mul]
  have hsymm_term : ustar ⬝ᵥ (R *ᵥ d) = d ⬝ᵥ (R *ᵥ ustar) := by
    have hRsymm : Rᵀ = R := by simpa [Matrix.IsSymm] using hR.1
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hRsymm]
  have hlin_term : g ⬝ᵥ (b x *ᵥ d) = ((b x)ᵀ *ᵥ g) ⬝ᵥ d := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [hu]
  simp only [nonlinearRunningCost_apply, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [hsymm_term, hlin_term, hRustar]
  simp only [dotProduct_neg, dotProduct_comm d ((b x)ᵀ *ᵥ g)]
  ring

/-- For positive definite control weight `R`, the HJB feedback law
`ū(t, x) = -R⁻¹ b(x)ᵀ ∇φ(t, x)` achieves the global minimum of the control Hamiltonian
`u ↦ ∇φ(t, x) ⬝ᵥ (a(x) + b(x) u) + (1/2) (c(x) + u ⬝ᵥ R u)`. -/
theorem nonlinearOptimalControl_minimizer_le [Fintype n] [Fintype m] [DecidableEq m]
    (a : (n → ℝ) → (n → ℝ)) (b : (n → ℝ) → Matrix n m ℝ)
    (c : (n → ℝ) → ℝ) {R : Matrix m m ℝ} (hR : R.PosDef)
    (gradPhi : ℝ → (n → ℝ) → (n → ℝ)) (t : ℝ) (x : n → ℝ) (u : m → ℝ) :
    let ustar := nonlinearOptimalControl b R gradPhi t x
    gradPhi t x ⬝ᵥ (a x + b x *ᵥ ustar) +
        (1 / 2 : ℝ) * nonlinearRunningCost c R x ustar ≤
      gradPhi t x ⬝ᵥ (a x + b x *ᵥ u) +
        (1 / 2 : ℝ) * nonlinearRunningCost c R x u := by
  intro ustar
  dsimp only [ustar]
  rw [nonlinearOptimalControl_def]
  have hdiff := hjb_quadForm_diff a b c hR (gradPhi t x) x u
  dsimp only at hdiff
  have hnonneg :
      0 ≤ (u - -(R⁻¹ *ᵥ ((b x)ᵀ *ᵥ gradPhi t x))) ⬝ᵥ
        (R *ᵥ (u - -(R⁻¹ *ᵥ ((b x)ᵀ *ᵥ gradPhi t x)))) :=
    hR.posSemidef.dotProduct_mulVec_nonneg _
  linarith

/-- Strict positive definiteness of `R` makes `ū(t, x) = -R⁻¹ b(x)ᵀ ∇φ(t, x)` the unique
global minimizer of the nonlinear HJB control Hamiltonian. -/
theorem nonlinearOptimalControl_eq_minimizer_iff [Fintype n] [Fintype m] [DecidableEq m]
    (a : (n → ℝ) → (n → ℝ)) (b : (n → ℝ) → Matrix n m ℝ)
    (c : (n → ℝ) → ℝ) {R : Matrix m m ℝ} (hR : R.PosDef)
    (gradPhi : ℝ → (n → ℝ) → (n → ℝ)) (t : ℝ) (x : n → ℝ) (u : m → ℝ) :
    let ustar := nonlinearOptimalControl b R gradPhi t x
    (gradPhi t x ⬝ᵥ (a x + b x *ᵥ u) +
        (1 / 2 : ℝ) * nonlinearRunningCost c R x u =
      gradPhi t x ⬝ᵥ (a x + b x *ᵥ ustar) +
        (1 / 2 : ℝ) * nonlinearRunningCost c R x ustar) ↔
      u = ustar := by
  intro ustar
  dsimp only [ustar]
  rw [nonlinearOptimalControl_def]
  set u0 : m → ℝ := -(R⁻¹ *ᵥ ((b x)ᵀ *ᵥ gradPhi t x))
  have hdiff := hjb_quadForm_diff a b c hR (gradPhi t x) x u
  change _ - _ = (1 / 2 : ℝ) * ((u - u0) ⬝ᵥ (R *ᵥ (u - u0))) at hdiff
  constructor
  · intro heq
    have hquad : (u - u0) ⬝ᵥ (R *ᵥ (u - u0)) = 0 := by linarith
    by_contra hne
    have hpos := hR.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    simp only [star_trivial] at hpos
    linarith
  · intro heq
    subst heq
    rfl

/-- Finite-horizon nonlinear HJB verification theorem (Eq. (5), `main.tex:384-396`):
along any differentiable trajectory `x'(t) = a(x(t)) + b(x(t)) u(t)` on `[s, T]`, a classical
HJB value function `φ` satisfies
`J(s, x, u) = φ(s, x(s)) + (1/2) ∫_s^T (u(t) - ū(t, x(t)))ᵀ R (u(t) - ū(t, x(t))) dt`,
which is `≥ φ(s, x(s))` with equality whenever `u(t) = ū(t, x(t))` on `[s, T]`. -/
theorem nonlinear_hjb_verification [Fintype n] [Fintype m] [DecidableEq m]
    {a : (n → ℝ) → (n → ℝ)} {b : (n → ℝ) → Matrix n m ℝ}
    {c : (n → ℝ) → ℝ} {R : Matrix m m ℝ} {G : (n → ℝ) → ℝ} {s T : ℝ}
    (hsT : s ≤ T) (hR : R.PosDef)
    {φ : ℝ → (n → ℝ) → ℝ} {dφ_dt : ℝ → (n → ℝ) → ℝ}
    {gradPhi : ℝ → (n → ℝ) → (n → ℝ)}
    (hHJB : IsHJBValueFunction a b c R G s T φ dφ_dt gradPhi)
    {x : ℝ → (n → ℝ)} {u : ℝ → (m → ℝ)}
    (hx : ∀ t ∈ Set.Icc s T, HasDerivAt x (a (x t) + b (x t) *ᵥ u t) t)
    (hint_run :
      IntervalIntegrable (fun t ↦ nonlinearRunningCost c R (x t) (u t)) volume s T)
    (hint_res : IntervalIntegrable
      (fun t ↦ (u t - nonlinearOptimalControl b R gradPhi t (x t)) ⬝ᵥ
        (R *ᵥ (u t - nonlinearOptimalControl b R gradPhi t (x t)))) volume s T) :
    nonlinearFiniteHorizonCost c R G s T x u =
      φ s (x s) + (1 / 2 : ℝ) * ∫ t in s..T,
        (u t - nonlinearOptimalControl b R gradPhi t (x t)) ⬝ᵥ
          (R *ᵥ (u t - nonlinearOptimalControl b R gradPhi t (x t))) ∧
    φ s (x s) ≤ nonlinearFiniteHorizonCost c R G s T x u ∧
    ((∀ t ∈ Set.Icc s T, u t = nonlinearOptimalControl b R gradPhi t (x t)) →
      nonlinearFiniteHorizonCost c R G s T x u = φ s (x s)) := by
  set ustar : ℝ → (n → ℝ) → (m → ℝ) := nonlinearOptimalControl b R gradPhi
  have hderiv : ∀ t ∈ Set.Icc s T,
      HasDerivAt (fun τ ↦ φ τ (x τ))
        ((1 / 2 : ℝ) * ((u t - ustar t (x t)) ⬝ᵥ (R *ᵥ (u t - ustar t (x t)))) -
          (1 / 2 : ℝ) * nonlinearRunningCost c R (x t) (u t)) t := by
    intro t ht
    have hcomp := hHJB.hasDerivAt_comp ht (hx t ht)
    have hpde := hHJB.hjb_pde t ht (x t)
    dsimp only at hpde
    have hquad := hjb_quadForm_diff a b c hR (gradPhi t (x t)) (x t) (u t)
    dsimp only at hquad
    rw [← nonlinearOptimalControl_def] at hquad
    refine hcomp.congr_deriv ?_
    linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsT
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
    ((hint_res.const_mul (1 / 2 : ℝ)).sub (hint_run.const_mul (1 / 2 : ℝ)))
  rw [intervalIntegral.integral_sub (hint_res.const_mul (1 / 2 : ℝ))
    (hint_run.const_mul (1 / 2 : ℝ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hHJB.terminal (x T)] at hftc
  have heq : nonlinearFiniteHorizonCost c R G s T x u =
      φ s (x s) + (1 / 2 : ℝ) * ∫ t in s..T,
        (u t - ustar t (x t)) ⬝ᵥ (R *ᵥ (u t - ustar t (x t))) := by
    rw [nonlinearFiniteHorizonCost_def]
    linarith
  refine ⟨heq, ?_, fun hu_opt ↦ ?_⟩
  · have hint_nonneg : 0 ≤ ∫ t in s..T,
        (u t - ustar t (x t)) ⬝ᵥ (R *ᵥ (u t - ustar t (x t))) :=
      intervalIntegral.integral_nonneg hsT fun t _ ↦ by
        simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg _
    linarith
  · have hint_zero : ∫ t in s..T,
        (u t - ustar t (x t)) ⬝ᵥ (R *ᵥ (u t - ustar t (x t))) = 0 := by
      have hcongr :
          ∫ t in s..T, (u t - ustar t (x t)) ⬝ᵥ (R *ᵥ (u t - ustar t (x t))) =
            ∫ _ in s..T, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hsT] at ht
        simp [ustar, hu_opt t ht]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [heq, hint_zero, mul_zero, add_zero]

/-- Global optimality of `-(R⁻¹ *ᵥ ((b x)ᵀ *ᵥ gradPhi_N x))` for the nonlinear simulator
control Hamiltonian. -/
theorem nonlinearSimHamiltonian_minimizer_le [Fintype n] [Fintype m] [DecidableEq m]
    (a : (n → ℝ) → (n → ℝ)) (b : (n → ℝ) → Matrix n m ℝ)
    (c : (n → ℝ) → ℝ) {R : Matrix m m ℝ} (hR : R.PosDef)
    (gradPhi_N : (n → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) :
    nonlinearSimHamiltonian a b c R gradPhi_N x (-(R⁻¹ *ᵥ ((b x)ᵀ *ᵥ gradPhi_N x))) ≤
      nonlinearSimHamiltonian a b c R gradPhi_N x u := by
  have h := nonlinearOptimalControl_minimizer_le a b c hR (fun _ ↦ gradPhi_N) 0 x u
  dsimp only at h
  rw [nonlinearOptimalControl_def] at h
  simpa only [nonlinearSimHamiltonian_apply, nonlinearSimulator_apply] using h

/-- Uniqueness of the global minimizer `-(R⁻¹ *ᵥ ((b x)ᵀ *ᵥ gradPhi_N x))` for the nonlinear
simulator control Hamiltonian. -/
theorem nonlinearSimHamiltonian_eq_minimizer_iff [Fintype n] [Fintype m] [DecidableEq m]
    (a : (n → ℝ) → (n → ℝ)) (b : (n → ℝ) → Matrix n m ℝ)
    (c : (n → ℝ) → ℝ) {R : Matrix m m ℝ} (hR : R.PosDef)
    (gradPhi_N : (n → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) :
    nonlinearSimHamiltonian a b c R gradPhi_N x u =
        nonlinearSimHamiltonian a b c R gradPhi_N x (-(R⁻¹ *ᵥ ((b x)ᵀ *ᵥ gradPhi_N x))) ↔
      u = -(R⁻¹ *ᵥ ((b x)ᵀ *ᵥ gradPhi_N x)) := by
  have h := nonlinearOptimalControl_eq_minimizer_iff a b c hR (fun _ ↦ gradPhi_N) 0 x u
  dsimp only at h
  rw [nonlinearOptimalControl_def] at h
  simpa only [nonlinearSimHamiltonian_apply, nonlinearSimulator_apply] using h

/-- Nonlinear analog of Remark 3 (`main.tex:466`): evaluating `S(x, e_j) - S(x, 0)` on the
standard basis vectors of `m → ℝ` recovers the columns of the state-dependent input matrix
`b(x)`. -/
theorem nonlinear_system_id_b_from_simulator [Fintype m] [DecidableEq m]
    (a : (n → ℝ) → (n → ℝ)) (b : (n → ℝ) → Matrix n m ℝ) (x : n → ℝ) (j : m) :
    b x *ᵥ Pi.single j 1 =
      nonlinearSimulator a b x (Pi.single j 1) - nonlinearSimulator a b x 0 :=
  by simp [nonlinearSimulator_apply]

/-- Consistency of the known-`b` and unknown-`b` branches of nonlinear Algorithm 1
(`main.tex:466`): when `(b x).rank = Fintype.card n`, the Moore–Penrose candidate
`v := (max (euclidNorm (gradV_N x)) r)⁻¹ • ((b x).pinv *ᵥ gradV_N x)` satisfies the least-norm
simulator optimization condition `IsNonlinearAlgRobustSimMinimizer`, and every minimizer `v'`
satisfies `-lam • v' = nonlinearAlgRobustControlKnownB b gradV_N r lam x`. -/
theorem nonlinear_algRobustControl_branches_consistent [Fintype n] [Fintype m]
    (a : (n → ℝ) → (n → ℝ)) (b : (n → ℝ) → Matrix n m ℝ)
    (gradV_N : (n → ℝ) → (n → ℝ)) (r lam : ℝ) (x : n → ℝ)
    (hbx : (b x).rank = Fintype.card n) :
    let v : m → ℝ := (max (euclidNorm (gradV_N x)) r)⁻¹ • ((b x).pinv *ᵥ gradV_N x)
    IsNonlinearAlgRobustSimMinimizer (nonlinearSimulator a b) gradV_N r x v ∧
      ∀ v' : m → ℝ,
        IsNonlinearAlgRobustSimMinimizer (nonlinearSimulator a b) gradV_N r x v' →
          -lam • v' = nonlinearAlgRobustControlKnownB b gradV_N r lam x := by
  intro v
  set target : n → ℝ := (max (euclidNorm (gradV_N x)) r)⁻¹ • gradV_N x
  have hv_eq_mp : v = (b x).pinv *ᵥ target := by
    dsimp only [v, target]
    rw [Matrix.mulVec_smul]
  have hSv : nonlinearSimulator a b x v - nonlinearSimulator a b x 0 = target := by
    simp only [nonlinearSimulator_apply, Matrix.mulVec_zero, add_zero, add_sub_cancel_left]
    rw [hv_eq_mp, mulVec_pinv_eq_self_of_rank hbx]
  have hSv0 :
      euclidNorm ((nonlinearSimulator a b x v - nonlinearSimulator a b x 0) - target) = 0 := by
    rw [hSv, sub_self, (euclidNorm_eq_zero_iff 0).mpr rfl]
  have hv_min : IsNonlinearAlgRobustSimMinimizer (nonlinearSimulator a b) gradV_N r x v := by
    rw [isNonlinearAlgRobustSimMinimizer_def]
    dsimp only [target] at hSv0 ⊢
    refine ⟨fun w ↦ by rw [hSv0]; exact euclidNorm_nonneg _, fun w hw ↦ ?_⟩
    rw [hSv0, euclidNorm_eq_zero_iff, sub_eq_zero] at hw
    simp only [nonlinearSimulator_apply, Matrix.mulVec_zero, add_zero,
      add_sub_cancel_left] at hw
    have hpyth := pythagoras_pinv_fiber (b x)
      ((max (euclidNorm (gradV_N x)) r)⁻¹ • gradV_N x) hw
    dsimp only at hpyth
    rw [← hv_eq_mp] at hpyth
    nlinarith [euclidNorm_nonneg v, euclidNorm_nonneg w, sq_nonneg (euclidNorm (w - v))]
  refine ⟨hv_min, fun v' hv' ↦ ?_⟩
  rw [isNonlinearAlgRobustSimMinimizer_def] at hv'
  dsimp only [target] at hv' hSv0
  have hSv'_zero :
      euclidNorm ((nonlinearSimulator a b x v' - nonlinearSimulator a b x 0) -
        (max (euclidNorm (gradV_N x)) r)⁻¹ • gradV_N x) = 0 :=
    le_antisymm (hSv0 ▸ hv'.1 v) (euclidNorm_nonneg _)
  have hbv' : b x *ᵥ v' = (max (euclidNorm (gradV_N x)) r)⁻¹ • gradV_N x := by
    have h0 := hSv'_zero
    rw [euclidNorm_eq_zero_iff, sub_eq_zero] at h0
    simpa [nonlinearSimulator_apply] using h0
  have hv'_norm_le : euclidNorm v' ≤ euclidNorm v :=
    hv'.2 v (by rw [hSv0, hSv'_zero])
  have hpyth := pythagoras_pinv_fiber (b x)
    ((max (euclidNorm (gradV_N x)) r)⁻¹ • gradV_N x) hbv'
  dsimp only at hpyth
  rw [← hv_eq_mp] at hpyth
  have hdiff_sq : euclidNorm (v' - v) ^ 2 = 0 := by
    nlinarith [euclidNorm_nonneg v, euclidNorm_nonneg v', sq_nonneg (euclidNorm (v' - v))]
  have hv'_eq_v : v' = v :=
    sub_eq_zero.mp ((euclidNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hdiff_sq))
  rw [hv'_eq_v, nonlinearAlgRobustControlKnownB_def]

end NonlinearHJB

/-! ### 2. Nonlinear Lyapunov Redesign (Proposition 2) -/

section NonlinearRobust

variable {n m : Type*}

/-- Under Assumption 4, the Lyapunov gradient `gradV x` is nonzero at every
nonzero state `x ≠ 0`. -/
theorem grad_lyapunov_ne_zero_of_assumptions [Fintype n] [Fintype m]
    {sys : ControlAffineSystem n m} {ubar : (n → ℝ) → (m → ℝ)}
    {V : (n → ℝ) → ℝ} {gradV : (n → ℝ) → (n → ℝ)} {lam : ℝ → (n → ℝ) → ℝ}
    (hAssn : IsNonlinearRobustAssumptions sys ubar V gradV lam)
    {x : n → ℝ} (hx : x ≠ 0) :
    gradV x ≠ 0 := by
  intro hzero
  have hdec := hAssn.strictDecrease_undist x hx
  rw [hzero, zero_dotProduct] at hdec
  exact lt_irrefl 0 hdec

private lemma nonlinear_lyapunov_redesign_deriv_strong [Fintype n] [Fintype m]
    {sys : ControlAffineSystem n m} {ubar : (n → ℝ) → (m → ℝ)}
    {V : (n → ℝ) → ℝ} {gradV : (n → ℝ) → (n → ℝ)} {lam : ℝ → (n → ℝ) → ℝ}
    (hAssn : IsNonlinearRobustAssumptions sys ubar V gradV lam)
    {x : ℝ → (n → ℝ)}
    (htraj : IsSlidingControlAffineTrajectory sys (nonlinearRobustControl sys.b ubar gradV lam) x)
    {t : ℝ} (ht : 0 ≤ t) (hxt : x t ≠ 0) :
    ∃ dv : ℝ, HasDerivAt (fun τ ↦ V (x τ)) dv t ∧
      dv ≤ gradV (x t) ⬝ᵥ (sys.a (x t) + sys.b (x t) *ᵥ ubar (x t)) +
        (euclidNorm (sys.d t (x t)) - lam t (x t)) * euclidNorm (gradV (x t)) := by
  set dx : ℝ → (n → ℝ) := fun τ ↦
    sys.a (x τ) + sys.b (x τ) *ᵥ nonlinearRobustControl sys.b ubar gradV lam τ (x τ) +
      sys.d τ (x τ)
  refine ⟨gradV (x t) ⬝ᵥ dx t,
    hasDerivAt_of_hasGradientAt hAssn.hasGradientAt_V
      ((isSlidingControlAffineTrajectory_iff.mp htraj).2 t ht hxt), ?_⟩
  have hg : gradV (x t) ≠ 0 := grad_lyapunov_ne_zero_of_assumptions hAssn hxt
  have hgnorm_ne : euclidNorm (gradV (x t)) ≠ 0 := (euclidNorm_eq_zero_iff _).not.mpr hg
  have hbud :
      sys.b (x t) *ᵥ nonlinearRobustTerm sys.b gradV lam t (x t) =
        -(lam t (x t) / euclidNorm (gradV (x t))) • gradV (x t) := by
    rw [nonlinearRobustTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hg), Matrix.mulVec_smul,
      mulVec_pinv_eq_self_of_rank (hAssn.rank_b (x t))]
  have hcs : gradV (x t) ⬝ᵥ sys.d t (x t) ≤
      euclidNorm (gradV (x t)) * euclidNorm (sys.d t (x t)) :=
    dotProduct_le_euclidNorm _ _
  have hcancel :
      (lam t (x t) / euclidNorm (gradV (x t))) * (gradV (x t) ⬝ᵥ gradV (x t)) =
        lam t (x t) * euclidNorm (gradV (x t)) := by
    rw [← euclidNorm_sq]
    field_simp [hgnorm_ne]
  have hexp :
      gradV (x t) ⬝ᵥ dx t =
        gradV (x t) ⬝ᵥ (sys.a (x t) + sys.b (x t) *ᵥ ubar (x t)) -
          (lam t (x t) / euclidNorm (gradV (x t))) * (gradV (x t) ⬝ᵥ gradV (x t)) +
          gradV (x t) ⬝ᵥ sys.d t (x t) := by
    dsimp only [dx]
    rw [nonlinearRobustControl_def, Matrix.mulVec_add, hbud]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  rw [hexp, hcancel]
  linarith

/-- Strict Lyapunov dissipation along closed-loop sliding-mode or classical trajectories of the
nonlinear Lyapunov-redesign controller `u(t, x) = ū(x) + u_d(t, x)`
(Proposition 2, `main.tex:439-456`). -/
theorem nonlinear_lyapunov_redesign_dissipation [Fintype n] [Fintype m]
    {sys : ControlAffineSystem n m} {ubar : (n → ℝ) → (m → ℝ)}
    {V : (n → ℝ) → ℝ} {gradV : (n → ℝ) → (n → ℝ)} {lam : ℝ → (n → ℝ) → ℝ}
    (hAssn : IsNonlinearRobustAssumptions sys ubar V gradV lam)
    {x : ℝ → (n → ℝ)}
    (htraj : IsSlidingControlAffineTrajectory sys (nonlinearRobustControl sys.b ubar gradV lam) x)
    {t : ℝ} (ht : 0 ≤ t) (hxt : x t ≠ 0) :
    ∃ dv : ℝ, HasDerivAt (fun τ ↦ V (x τ)) dv t ∧
      dv ≤ (euclidNorm (sys.d t (x t)) - lam t (x t)) * euclidNorm (gradV (x t)) ∧
      (euclidNorm (sys.d t (x t)) - lam t (x t)) * euclidNorm (gradV (x t)) < 0 := by
  obtain ⟨dv, hderiv, hstrong⟩ :=
    nonlinear_lyapunov_redesign_deriv_strong hAssn htraj ht hxt
  have hundist : gradV (x t) ⬝ᵥ (sys.a (x t) + sys.b (x t) *ᵥ ubar (x t)) < 0 :=
    hAssn.strictDecrease_undist (x t) hxt
  have hg : gradV (x t) ≠ 0 := grad_lyapunov_ne_zero_of_assumptions hAssn hxt
  have hgnorm_pos : 0 < euclidNorm (gradV (x t)) := euclidNorm_pos_of_ne_zero hg
  have hd_lt : euclidNorm (sys.d t (x t)) - lam t (x t) < 0 :=
    sub_neg.mpr (hAssn.disturbance_bound t ht (x t)).2
  exact ⟨dv, hderiv, by linarith, mul_neg_of_neg_of_pos hd_lt hgnorm_pos⟩

private lemma nonneg_of_assn [Fintype n] [Fintype m]
    {sys : ControlAffineSystem n m} {ubar : (n → ℝ) → (m → ℝ)}
    {V : (n → ℝ) → ℝ} {gradV : (n → ℝ) → (n → ℝ)} {lam : ℝ → (n → ℝ) → ℝ}
    (hAssn : IsNonlinearRobustAssumptions sys ubar V gradV lam) (z : n → ℝ) :
    0 ≤ V z := by
  by_cases hz : z = 0
  · rw [hz, hAssn.posDef_V.1]
  · exact le_of_lt (hAssn.posDef_V.2 z hz)

private lemma isCompact_sep_euclidNorm_le [Fintype n] {P : (n → ℝ) → Prop}
    (hP : IsClosed {z | P z}) (R : ℝ) :
    IsCompact {z : n → ℝ | P z ∧ euclidNorm z ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (hP.inter (isClosed_le continuous_euclidNorm continuous_const)) ?_
  exact (Metric.isBounded_closedBall (x := (0 : n → ℝ)) (r := max R 0)).subset fun z hz ↦ by
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_euclidNorm z).trans (hz.2.trans (le_max_left _ _))

private lemma exists_mem_annulus_of_not_lt [Fintype n] [Fintype m]
    {sys : ControlAffineSystem n m} {u : ℝ → (n → ℝ) → (m → ℝ)}
    {x : ℝ → (n → ℝ)} (htraj : IsSlidingControlAffineTrajectory sys u x)
    {ε R_0 : ℝ} (hεR : ε ≤ R_0) (hx0 : euclidNorm (x 0) < ε)
    {t : ℝ} (ht : 0 ≤ t) (hnot : ¬ euclidNorm (x t) < ε) :
    ∃ s ∈ Icc (0 : ℝ) t, x s ∈ {z : n → ℝ | ε ≤ euclidNorm z ∧ euclidNorm z ≤ R_0} := by
  push Not at hnot
  have hnorm_cont : ContinuousOn (fun τ ↦ euclidNorm (x τ)) (Icc 0 t) :=
    continuous_euclidNorm.continuousOn.comp
      ((isSlidingControlAffineTrajectory_iff.mp htraj).1.mono fun _ h ↦ h.1)
      (fun _ _ ↦ Set.mem_univ _)
  obtain ⟨s, hsIcc, hs_norm⟩ := intermediate_value_Icc ht hnorm_cont ⟨hx0.le, hnot⟩
  exact ⟨s, hsIcc, hs_norm.ge, hs_norm.le.trans hεR⟩

private lemma nonlinear_lyapunov_nonincreasing [Fintype n] [Fintype m]
    {sys : ControlAffineSystem n m} {ubar : (n → ℝ) → (m → ℝ)}
    {V : (n → ℝ) → ℝ} {gradV : (n → ℝ) → (n → ℝ)} {lam : ℝ → (n → ℝ) → ℝ}
    (hAssn : IsNonlinearRobustAssumptions sys ubar V gradV lam)
    {x : ℝ → (n → ℝ)}
    (htraj : IsSlidingControlAffineTrajectory sys (nonlinearRobustControl sys.b ubar gradV lam) x) :
    AntitoneOn (fun t ↦ V (x t)) (Ici 0) := by
  have hV_cont : Continuous V := continuous_of_hasGradientAt hAssn.hasGradientAt_V
  refine (antitoneOn_and_absorb_of_pos_hasDerivAt_neg
    (fun t ↦ nonneg_of_assn hAssn (x t))
    (hV_cont.comp_continuousOn (isSlidingControlAffineTrajectory_iff.mp htraj).1)
    fun t ht hvt ↦ ?_).2
  have hxt : x t ≠ 0 := by
    intro hzero
    rw [hzero, hAssn.posDef_V.1] at hvt
    exact lt_irrefl 0 hvt
  obtain ⟨dv, hdv, hdv_le, hdv_neg⟩ := nonlinear_lyapunov_redesign_dissipation hAssn htraj ht hxt
  exact ⟨dv, hdv, hdv_le.trans_lt hdv_neg⟩

private lemma nonlinear_lyapunov_stability [Fintype n] [Fintype m]
    {sys : ControlAffineSystem n m} {ubar : (n → ℝ) → (m → ℝ)}
    {V : (n → ℝ) → ℝ} {gradV : (n → ℝ) → (n → ℝ)} {lam : ℝ → (n → ℝ) → ℝ}
    (hAssn : IsNonlinearRobustAssumptions sys ubar V gradV lam) :
    ∀ ε > 0, ∃ η > 0,
      ∀ x : ℝ → (n → ℝ),
        IsSlidingControlAffineTrajectory sys (nonlinearRobustControl sys.b ubar gradV lam) x →
        euclidNorm (x 0) < η → ∀ t : ℝ, 0 ≤ t → euclidNorm (x t) < ε := by
  have hV_cont : Continuous V := continuous_of_hasGradientAt hAssn.hasGradientAt_V
  intro ε hε
  let R_0 : ℝ := max 1 ε
  let K_ε : Set (n → ℝ) := {z | ε ≤ euclidNorm z ∧ euclidNorm z ≤ R_0}
  have hK_comp : IsCompact K_ε :=
    isCompact_sep_euclidNorm_le (isClosed_le continuous_const continuous_euclidNorm) R_0
  by_cases hK_emp : K_ε.Nonempty
  · obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_comp.exists_isMinOn hK_emp hV_cont.continuousOn
    have hz₀_mem : ε ≤ euclidNorm z₀ ∧ euclidNorm z₀ ≤ R_0 := hz₀K
    have hz₀_ne : z₀ ≠ 0 := by
      intro hzero
      have hnorm0 : euclidNorm z₀ = 0 := (euclidNorm_eq_zero_iff z₀).mpr hzero
      linarith [hz₀_mem.1]
    have hcontE : Continuous (fun w : EuclideanSpace ℝ n ↦ V w.ofLp) :=
      hV_cont.comp (PiLp.continuous_ofLp 2 _)
    obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ :=
      Metric.continuousAt_iff.mp (hcontE.continuousAt (x := 0))
        (V z₀) (hAssn.posDef_V.2 z₀ hz₀_ne)
    refine ⟨min ε δ₀, lt_min hε hδ₀, fun x htraj hx0 t ht ↦ by_contra fun hnot ↦ ?_⟩
    obtain ⟨s, hsIcc, hxsK⟩ := exists_mem_annulus_of_not_lt htraj (le_max_right 1 ε)
      (lt_of_lt_of_le hx0 (min_le_left _ _)) ht hnot
    have hVz₀_le : V z₀ ≤ V (x s) := hz₀_min hxsK
    have hVs_le : V (x s) ≤ V (x 0) :=
      nonlinear_lyapunov_nonincreasing hAssn htraj self_mem_Ici hsIcc.1 hsIcc.1
    have hVx0_lt : V (x 0) < V z₀ := by
      have hdist : dist (WithLp.toLp 2 (x 0)) (0 : EuclideanSpace ℝ n) < δ₀ := by
        rw [dist_zero_right, ← euclidNorm_def]
        exact lt_of_lt_of_le hx0 (min_le_right _ _)
      have hres := hδ₀_ball hdist
      have hV0 : V (0 : EuclideanSpace ℝ n).ofLp = 0 := hAssn.posDef_V.1
      rw [Real.dist_eq, hV0, sub_zero, abs_of_nonneg (nonneg_of_assn hAssn (x 0))] at hres
      exact hres
    linarith
  · refine ⟨ε, hε, fun x htraj hx0 t ht ↦ by_contra fun hnot ↦ ?_⟩
    obtain ⟨s, _, hxsK⟩ := exists_mem_annulus_of_not_lt htraj (le_max_right 1 ε) hx0 ht hnot
    exact hK_emp ⟨x s, hxsK⟩

private lemma tendsto_zero_of_bdd [Fintype n] [Fintype m]
    {sys : ControlAffineSystem n m} {ubar : (n → ℝ) → (m → ℝ)}
    {V : (n → ℝ) → ℝ} {gradV : (n → ℝ) → (n → ℝ)} {lam : ℝ → (n → ℝ) → ℝ}
    (hAssn : IsNonlinearRobustAssumptions sys ubar V gradV lam)
    (hW_cont : Continuous (fun z ↦ gradV z ⬝ᵥ (sys.a z + sys.b z *ᵥ ubar z)))
    {x : ℝ → (n → ℝ)}
    (htraj : IsSlidingControlAffineTrajectory sys (nonlinearRobustControl sys.b ubar gradV lam) x)
    {R_ball : ℝ} (hbdd : ∀ t : ℝ, 0 ≤ t → euclidNorm (x t) ≤ R_ball) :
    Tendsto (fun t ↦ V (x t)) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0) := by
  have hV_cont : Continuous V := continuous_of_hasGradientAt hAssn.hasGradientAt_V
  let W : (n → ℝ) → ℝ := fun z ↦ gradV z ⬝ᵥ (sys.a z + sys.b z *ᵥ ubar z)
  let f : ℝ → ℝ := fun t ↦ V (x t)
  let dx : ℝ → (n → ℝ) := fun τ ↦
    sys.a (x τ) + sys.b (x τ) *ᵥ nonlinearRobustControl sys.b ubar gradV lam τ (x τ) +
      sys.d τ (x τ)
  have hf_cont : ContinuousOn f (Ici 0) :=
    hV_cont.comp_continuousOn (isSlidingControlAffineTrajectory_iff.mp htraj).1
  have hf_anti : AntitoneOn f (Ici 0) := nonlinear_lyapunov_nonincreasing hAssn htraj
  have hf_tendsto : Tendsto f atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K : Set (n → ℝ) := {z | ε ≤ V z ∧ euclidNorm z ≤ R_ball}
    have hK_comp : IsCompact K :=
      isCompact_sep_euclidNorm_le (isClosed_le continuous_const hV_cont) R_ball
    by_cases hK_emp : K.Nonempty
    · obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK_comp.exists_isMaxOn hK_emp hW_cont.continuousOn
      have hz₀_mem : ε ≤ V z₀ ∧ euclidNorm z₀ ≤ R_ball := hz₀K
      have hz₀_ne : z₀ ≠ 0 := by
        intro hzero
        have hVz0 : V z₀ = 0 := by rw [hzero, hAssn.posDef_V.1]
        linarith [hz₀_mem.1]
      set m₀ : ℝ := -W z₀
      have hm₀_pos : 0 < m₀ := neg_pos.mpr (hAssn.strictDecrease_undist z₀ hz₀_ne)
      let T : ℝ := max 0 ((f 0 + 1) / m₀)
      refine ⟨T, fun t ht ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (nonneg_of_assn hAssn (x t))]
      by_contra hnot
      push Not at hnot
      have h_all : ∀ s ∈ Icc (0 : ℝ) t, ε ≤ f s := fun s hs ↦
        le_trans hnot (hf_anti hs.1 (le_trans hs.1 hs.2) hs.2)
      have hxs_ne_all : ∀ s ∈ Icc (0 : ℝ) t, x s ≠ 0 := fun s hs hzero ↦ by
        have hfs0 : f s = 0 := by dsimp [f]; rw [hzero, hAssn.posDef_V.1]
        linarith [h_all s hs]
      have hf_deriv_Icc : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt f (gradV (x s) ⬝ᵥ dx s) s :=
        fun s hs ↦ hasDerivAt_of_hasGradientAt hAssn.hasGradientAt_V
          ((isSlidingControlAffineTrajectory_iff.mp htraj).2 s hs.1 (hxs_ne_all s hs))
      let g : ℝ → ℝ := fun s ↦ f s + m₀ * s
      have hg_cont : ContinuousOn g (Icc (0 : ℝ) t) :=
        (hf_cont.mono (show Icc (0 : ℝ) t ⊆ Ici 0 from fun _ hs ↦ hs.1)).add
          (continuousOn_const.mul continuousOn_id)
      have hg_anti : AntitoneOn g (Icc (0 : ℝ) t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont
          (fun s hs ↦ ((hf_deriv_Icc s (interior_subset hs)).fun_add
            ((hasDerivAt_id s).const_mul m₀)).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ ?_)
        have hsIcc : s ∈ Icc (0 : ℝ) t := interior_subset hs
        have hderiv_g : HasDerivAt g (gradV (x s) ⬝ᵥ dx s + m₀) s := by
          simpa [g, mul_one] using
            (hf_deriv_Icc s hsIcc).fun_add ((hasDerivAt_id s).const_mul m₀)
        rw [hderiv_g.deriv]
        have hxs_ne : x s ≠ 0 := hxs_ne_all s hsIcc
        obtain ⟨dv, hdv, hstrong⟩ :=
          nonlinear_lyapunov_redesign_deriv_strong hAssn htraj hsIcc.1 hxs_ne
        have heq : gradV (x s) ⬝ᵥ dx s = dv := (hf_deriv_Icc s hsIcc).unique hdv
        have hrob_neg :
            (euclidNorm (sys.d s (x s)) - lam s (x s)) * euclidNorm (gradV (x s)) < 0 :=
          mul_neg_of_neg_of_pos
            (sub_neg.mpr (hAssn.disturbance_bound s hsIcc.1 (x s)).2)
            (euclidNorm_pos_of_ne_zero (grad_lyapunov_ne_zero_of_assumptions hAssn hxs_ne))
        have hmax :
            gradV (x s) ⬝ᵥ (sys.a (x s) + sys.b (x s) *ᵥ ubar (x s)) ≤
              gradV z₀ ⬝ᵥ (sys.a z₀ + sys.b z₀ *ᵥ ubar z₀) :=
          isMaxOn_iff.mp hz₀_max (x s) ⟨h_all s hsIcc, hbdd s hsIcc.1⟩
        dsimp only [m₀, W] at hmax ⊢
        linarith
      have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
      have hgt := hg_anti (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
      dsimp [g] at hgt
      have hmul : f 0 + 1 ≤ m₀ * T := by
        linarith [(div_le_iff₀ hm₀_pos).mp (le_max_right (0 : ℝ) ((f 0 + 1) / m₀))]
      have hmul_t : m₀ * T ≤ m₀ * t := mul_le_mul_of_nonneg_left ht hm₀_pos.le
      have hft0 : 0 ≤ f t := nonneg_of_assn hAssn (x t)
      linarith
    · refine ⟨0, fun t ht ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (nonneg_of_assn hAssn (x t))]
      exact by_contra fun hnot ↦ hK_emp ⟨x t, not_lt.mp hnot, hbdd t ht⟩
  refine ⟨hf_tendsto, ?_⟩
  rw [Metric.tendsto_atTop]
  intro r hr
  let K : Set (n → ℝ) := {z | r ≤ ‖z‖ ∧ euclidNorm z ≤ R_ball}
  have hK_comp : IsCompact K := by
    change IsCompact {z : n → ℝ | r ≤ ‖z‖ ∧ euclidNorm z ≤ R_ball}
    exact isCompact_sep_euclidNorm_le (isClosed_le continuous_const continuous_norm) R_ball
  by_cases hK_emp : K.Nonempty
  · obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_comp.exists_isMinOn hK_emp hV_cont.continuousOn
    have hz₀_mem : r ≤ ‖z₀‖ ∧ euclidNorm z₀ ≤ R_ball := hz₀K
    have hz₀_ne : z₀ ≠ 0 := by
      intro hzero
      have hnorm0 : ‖z₀‖ = 0 := by rw [hzero, norm_zero]
      linarith [hz₀_mem.1]
    rw [Metric.tendsto_atTop] at hf_tendsto
    obtain ⟨T₁, hT₁⟩ := hf_tendsto (V z₀) (hAssn.posDef_V.2 z₀ hz₀_ne)
    refine ⟨max 0 T₁, fun t ht ↦ ?_⟩
    rw [dist_zero_right]
    by_contra hnr
    push Not at hnr
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
    have h1 : V z₀ ≤ V (x t) := hz₀_min ⟨hnr, hbdd t ht0⟩
    have h2 := hT₁ t (le_trans (le_max_right _ _) ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (nonneg_of_assn hAssn (x t))] at h2
    linarith
  · refine ⟨0, fun t ht ↦ ?_⟩
    rw [dist_zero_right]
    exact by_contra fun hnr ↦ hK_emp ⟨x t, not_lt.mp hnr, hbdd t ht⟩

/-- **Proposition 2 (Local Lyapunov and Asymptotic Stability, `main.tex:439-456`)**:
Under Assumption 4 and continuity of the undisturbed Lyapunov derivative
`W(z) = ∇V(z) ⬝ᵥ (a(z) + b(z) ū(z))` (without requiring radial unboundedness of `V`), across all
sliding-mode and classical trajectories `IsSlidingControlAffineTrajectory`:
1. Lyapunov stability: for every `ε > 0`, there exists `η > 0` such that `euclidNorm (x 0) < η`
   implies `euclidNorm (x t) < ε` for all `t ≥ 0`.
2. Local asymptotic stability: there exists `r₀ > 0` such that `euclidNorm (x 0) < r₀` implies
   `Tendsto (fun t ↦ V (x t)) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0)`. -/
theorem nonlinear_lyapunov_redesign_local_asymptotic_stability [Fintype n] [Fintype m]
    {sys : ControlAffineSystem n m} {ubar : (n → ℝ) → (m → ℝ)}
    {V : (n → ℝ) → ℝ} {gradV : (n → ℝ) → (n → ℝ)} {lam : ℝ → (n → ℝ) → ℝ}
    (hAssn : IsNonlinearRobustAssumptions sys ubar V gradV lam)
    (hW_cont : Continuous (fun z ↦ gradV z ⬝ᵥ (sys.a z + sys.b z *ᵥ ubar z))) :
    (∀ ε > 0, ∃ η > 0,
      ∀ x : ℝ → (n → ℝ),
        IsSlidingControlAffineTrajectory sys (nonlinearRobustControl sys.b ubar gradV lam) x →
        euclidNorm (x 0) < η → ∀ t : ℝ, 0 ≤ t → euclidNorm (x t) < ε) ∧
    (∃ r₀ > 0,
      ∀ x : ℝ → (n → ℝ),
        IsSlidingControlAffineTrajectory sys (nonlinearRobustControl sys.b ubar gradV lam) x →
        euclidNorm (x 0) < r₀ →
        Tendsto (fun t ↦ V (x t)) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0)) := by
  have hstab := nonlinear_lyapunov_stability hAssn
  obtain ⟨r₀, hr₀, hball⟩ := hstab 1 zero_lt_one
  exact ⟨hstab, r₀, hr₀, fun x htraj hx0 ↦
    tendsto_zero_of_bdd hAssn hW_cont htraj (fun t ht ↦ (hball x htraj hx0 t ht).le)⟩

/-- **Proposition 2 (Global Lyapunov and Asymptotic Stability, `main.tex:439-456`)**:
Under Assumption 4, continuity of the undisturbed Lyapunov derivative
`W(z) = ∇V(z) ⬝ᵥ (a(z) + b(z) ū(z))`, and radial unboundedness of `V`, across all sliding-mode
and classical trajectories `IsSlidingControlAffineTrajectory`:
1. Lyapunov stability: for every `ε > 0`, there exists `η > 0` such that `euclidNorm (x 0) < η`
   implies `euclidNorm (x t) < ε` for all `t ≥ 0`.
2. Global asymptotic stability: `Tendsto (fun t ↦ V (x t)) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0)`
   for every closed-loop trajectory `x`. -/
theorem nonlinear_lyapunov_redesign_asymptotic_stability [Fintype n] [Fintype m]
    {sys : ControlAffineSystem n m} {ubar : (n → ℝ) → (m → ℝ)}
    {V : (n → ℝ) → ℝ} {gradV : (n → ℝ) → (n → ℝ)} {lam : ℝ → (n → ℝ) → ℝ}
    (hAssn : IsNonlinearRobustAssumptions sys ubar V gradV lam)
    (hW_cont : Continuous (fun z ↦ gradV z ⬝ᵥ (sys.a z + sys.b z *ᵥ ubar z)))
    (hRadUnbdd : ∀ M : ℝ, ∃ R_ball : ℝ, ∀ z : n → ℝ, V z ≤ M → euclidNorm z ≤ R_ball) :
    (∀ ε > 0, ∃ η > 0,
      ∀ x : ℝ → (n → ℝ),
        IsSlidingControlAffineTrajectory sys (nonlinearRobustControl sys.b ubar gradV lam) x →
        euclidNorm (x 0) < η → ∀ t : ℝ, 0 ≤ t → euclidNorm (x t) < ε) ∧
    (∀ x : ℝ → (n → ℝ),
      IsSlidingControlAffineTrajectory sys (nonlinearRobustControl sys.b ubar gradV lam) x →
      Tendsto (fun t ↦ V (x t)) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0)) := by
  refine ⟨nonlinear_lyapunov_stability hAssn, fun x htraj ↦ ?_⟩
  obtain ⟨R_ball, hR_ball⟩ := hRadUnbdd (V (x 0))
  have hanti := nonlinear_lyapunov_nonincreasing hAssn htraj
  exact tendsto_zero_of_bdd hAssn hW_cont htraj
    (fun t ht ↦ hR_ball (x t) (hanti self_mem_Ici ht ht))

end NonlinearRobust

end Papers.arxiv_2508_21684
