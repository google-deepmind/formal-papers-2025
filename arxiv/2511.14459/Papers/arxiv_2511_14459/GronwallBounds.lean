module

/- Source paper attribution (adapted work):
Alberto Domínguez Corella and Vladimir M. Veliov, "Hölder Regularity in Bang-Bang Type Affine
Optimal Control Problems", arXiv:2511.14459v1 (2025-11-18; LNCS 13127, 2022, pp. 306-313,
DOI: 10.1007/978-3-030-97549-4_35), https://arxiv.org/abs/2511.14459v1.
Copyright © 2022–2025 Alberto Domínguez Corella and Vladimir M. Veliov.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2511_14459.SwitchingLemmas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Exact State-Adjoint System, Assumption 2, and Grönwall Bounds (`arXiv:2511.14459`)

This module formalizes the exact state-adjoint system `(3)`–`(6)`, Assumption 2,
Hamiltonian state-gradient Lipschitz estimates, and the forward/backward Grönwall perturbation
bounds used in the proof of Theorem 2.1 of Alberto Domínguez Corella and Vladimir M.
Veliov, *Hölder Regularity in Bang-Bang Type Affine Optimal Control Problems* (`arXiv:2511.14459`,
`Sozopol_rev1.tex`), Sections 2 and 3.

## Main declarations

- `Papers.«arxiv-2511.14459».AffineControlProblem.IsStateAdjointSolution`: exact solution
  predicate for equations `(3)`–`(6)` associated to a control `u ∈ 𝒰`.
- `Papers.«arxiv-2511.14459».AffineControlProblem`
  (`isStateAdjointSolution_of_zero_mem_optimalityMap`):
  every solution of `0 ∈ Φ(y)` yields an exact state-adjoint solution.
- `Papers.«arxiv-2511.14459».AffineControlProblem.SatisfiesAssumption2`: Assumption 2
  (lines 332–338), stated over exact state-adjoint solutions `(x, p)` for
  `u ∈ 𝒰` with `‖u - uHat‖₁ ≤ α₀`.
- `Papers.«arxiv-2511.14459».AffineControlProblem.exists_state_adjoint_gronwall_bounds`:
  the uniform Grönwall stability estimates for perturbed vs. exact state-adjoint pairs (providing
  constants `Cx, Cp, Cσ > 0` independent of `y` and `z`).

## Source correspondence

- `Sozopol_rev1.tex` (`arXiv:2511.14459`):
  - Lines 210–217 (Eqs. `(3)`–`(6)`), lines 326–338 (Assumption 2):
    `IsStateAdjointSolution`, `SatisfiesAssumption2`.
  - Lines 471–496: `exists_state_adjoint_gronwall_bounds`.

-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_14459

namespace AffineControlProblem

variable {n m : ℕ} (P : AffineControlProblem n m)

/-! ### 1. Exact State-Adjoint System and Assumption 2 -/

/-- Exact solution predicate for the unperturbed state-adjoint boundary value system
`(3)`–`(6)` corresponding to a control `u`:
1. $\dot x(t) = f(t, x(t), u(t))$ a.e. on $[0, T]$, $x(0) = x_0$,
2. $\dot p(t) = -\nabla_x H(t, x(t), u(t), p(t))$ a.e. on $[0, T]$, $p(T) = \nabla l(x(T))$. -/
@[expose, nolint defsWithUnderscore]
def IsStateAdjointSolution {Z : Set ℝ} (u : AdmissibleControl P.T P.U Z)
    (x p : W11Interval P.T n) : Prop :=
  (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
    deriv x t = P.dynamics t (x t) (u.rep t)) ∧
  x 0 = P.x0 ∧
  (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
    deriv p t = -P.gradXHamiltonian t (x t) (u.rep t) (p t)) ∧
  p P.T = P.gradL (x P.T)

theorem isStateAdjointSolution_def {Z : Set ℝ} (u : AdmissibleControl P.T P.U Z)
    (x p : W11Interval P.T n) :
    P.IsStateAdjointSolution u x p =
      ((∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
          deriv x t = P.dynamics t (x t) (u.rep t)) ∧
        x 0 = P.x0 ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
          deriv p t = -P.gradXHamiltonian t (x t) (u.rep t) (p t)) ∧
        p P.T = P.gradL (x P.T)) := rfl

/-- If `0 ∈ P.optimalityMap y`, then `(y.state, y.adjoint)` is an exact state-adjoint solution for
`y.control`. -/
theorem isStateAdjointSolution_of_zero_mem_optimalityMap {Z : Set ℝ}
    {y : StateAdjointControl P.T n m P.U Z} (h0 : (0 : ResidualSpace P.T n m) ∈ P.optimalityMap y) :
    P.IsStateAdjointSolution y.control y.state y.adjoint := by
  rcases h0 with ⟨hxi, heta, hpi, hzeta, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hxi0 : (0 : ResidualSpace P.T n m).xi =ᵐ[volume.restrict (Icc (0 : ℝ) P.T)] 0 :=
      Lp.coeFn_zero _ _ _
    filter_upwards [hxi, hxi0] with t ht h0t
    rw [h0t, Pi.zero_apply] at ht
    have hsum : -deriv y.state t + P.dynamics t (y.state t) (y.control.rep t) = 0 := ht.symm
    calc deriv y.state t = deriv y.state t + (0 : EuclideanSpace ℝ (Fin n)) := (add_zero _).symm
      _ = deriv y.state t + (-deriv y.state t + P.dynamics t (y.state t) (y.control.rep t)) := by
          rw [hsum]
      _ = P.dynamics t (y.state t) (y.control.rep t) := by abel
  · change (0 : EuclideanSpace ℝ (Fin n)) = y.state 0 - P.x0 at heta
    exact sub_eq_zero.mp heta.symm
  · have hpi0 : (0 : ResidualSpace P.T n m).pi =ᵐ[volume.restrict (Icc (0 : ℝ) P.T)] 0 :=
      Lp.coeFn_zero _ _ _
    filter_upwards [hpi, hpi0] with t ht h0t
    rw [h0t, Pi.zero_apply] at ht
    have hsum : deriv y.adjoint t +
        P.gradXHamiltonian t (y.state t) (y.control.rep t) (y.adjoint t) = 0 := ht.symm
    exact eq_neg_of_add_eq_zero_left hsum
  · change (0 : EuclideanSpace ℝ (Fin n)) = y.adjoint P.T - P.gradL (y.state P.T) at hzeta
    exact sub_eq_zero.mp hzeta.symm

/-- **Assumption 2** (Section 2, lines 332–338): there exist $\gamma_0 > 0$,
$\alpha_0 > 0$, and $\nu \ge 1$ such that for every admissible control $u \in \mathcal{U}$ with
$\|u - \hat u\|_1 \le \alpha_0$, there exists an exact state-adjoint solution $(x_u, p_u)$ of
`(3)`–`(6)` for $u$, and
\[
  \int_0^T \langle \sigma[u](t), u(t) - \hat u(t) \rangle \, dt \ge
    \gamma_0 \|u - \hat u\|_1^{\nu + 1},
\]
where $\sigma[u](t) = B(t, x_u(t))^\top p_u(t) + s(t, x_u(t))$. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesAssumption2 {Z : Set ℝ} (uHat : AdmissibleControl P.T P.U Z) (ν : ℝ) : Prop :=
  1 ≤ ν ∧ ∃ γ₀ > (0 : ℝ), ∃ α₀ > (0 : ℝ),
    ∀ u : AdmissibleControl P.T P.U Z, l1Dist P.T u.rep uHat.rep ≤ α₀ →
      ∃ x p : W11Interval P.T n, P.IsStateAdjointSolution u x p ∧
        γ₀ * (l1Dist P.T u.rep uHat.rep) ^ (ν + 1) ≤
          ∫ t in Icc (0 : ℝ) P.T, ⟪P.switchingFunOfPair x p t, u.rep t - uHat.rep t⟫

theorem satisfiesAssumption2_def {Z : Set ℝ} (uHat : AdmissibleControl P.T P.U Z) (ν : ℝ) :
    P.SatisfiesAssumption2 uHat ν =
      (1 ≤ ν ∧ ∃ γ₀ > (0 : ℝ), ∃ α₀ > (0 : ℝ),
        ∀ u : AdmissibleControl P.T P.U Z, l1Dist P.T u.rep uHat.rep ≤ α₀ →
          ∃ x p : W11Interval P.T n, P.IsStateAdjointSolution u x p ∧
            γ₀ * (l1Dist P.T u.rep uHat.rep) ^ (ν + 1) ≤
              ∫ t in Icc (0 : ℝ) P.T, ⟪P.switchingFunOfPair x p t, u.rep t - uHat.rep t⟫) := rfl

/-! ### 2. Derivative and Lipschitz Bounds for `gradXHamiltonian` -/

/-- Exact formula for `fderiv` of `x ↦ P.hamiltonian t x u p` via the derivatives of `w`, `s`,
`a`, `B` in `x`. -/
private lemma hasFDerivAt_hamiltonian_x {t : ℝ} {x p : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)}
    (ha : DifferentiableAt ℝ (P.a t) x) (hB : DifferentiableAt ℝ (P.B t) x)
    (hw : DifferentiableAt ℝ (P.w t) x) (hs : DifferentiableAt ℝ (P.s t) x) :
    HasFDerivAt (fun y ↦ P.hamiltonian t y u p)
      (fderiv ℝ (P.w t) x +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u).comp (fderiv ℝ (P.s t) x) +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p).comp
          (fderiv ℝ (P.a t) x +
            (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u).comp
              (fderiv ℝ (P.B t) x)))
      x := by
  have heq : (fun y ↦ P.hamiltonian t y u p) =
      fun y ↦ P.w t y + ⟪P.s t y, u⟫ + ⟪p, P.a t y + P.B t y u⟫ := by
    ext y
    simp only [hamiltonian_def, runningCost_def, dynamics_def]
  rw [heq]
  have h1 : HasFDerivAt (P.w t) (fderiv ℝ (P.w t) x) x := hw.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ ⟪P.s t y, u⟫)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u).comp (fderiv ℝ (P.s t) x)) x := by
    have heq2 : (fun y ↦ ⟪P.s t y, u⟫) =
        fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u) (P.s t y) := by
      ext y; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [heq2]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u).hasFDerivAt.comp x
      hs.hasFDerivAt
  let evalU :
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u
  have hBapply : HasFDerivAt (fun y ↦ P.B t y u) (evalU.comp (fderiv ℝ (P.B t) x)) x :=
    evalU.hasFDerivAt.comp x hB.hasFDerivAt
  have hf : HasFDerivAt (fun y ↦ P.a t y + P.B t y u)
      (fderiv ℝ (P.a t) x + evalU.comp (fderiv ℝ (P.B t) x)) x :=
    ha.hasFDerivAt.add hBapply
  have h3 : HasFDerivAt (fun y ↦ ⟪p, P.a t y + P.B t y u⟫)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p).comp
        (fderiv ℝ (P.a t) x + evalU.comp (fderiv ℝ (P.B t) x))) x := by
    have heq3 : (fun y ↦ ⟪p, P.a t y + P.B t y u⟫) =
        fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p)
          (P.a t y + P.B t y u) := by
      ext y; simp [InnerProductSpace.toDual_apply_apply]
    rw [heq3]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p).hasFDerivAt.comp x hf
  exact (h1.add h2).add h3

/-- Under a uniform Lipschitz bound `L` on `g : E → F`, the Fréchet derivative satisfies
`‖fderiv ℝ g x‖ ≤ L`. -/
private lemma norm_fderiv_le_of_lip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ L * ‖x₁ - x₂‖) (x : E) :
    ‖fderiv ℝ g x‖ ≤ L := by
  have hLip : LipschitzWith ⟨L, hL⟩ g := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hg x₁ x₂
  exact norm_fderiv_le_of_lipschitz ℝ hLip (x₀ := x)

/-- Pointwise norm and difference bounds on `P.gradXHamiltonian` from Assumption 1 on a bounded
control set `U ⊆ closedBall 0 R`. -/
private lemma gradXHamiltonian_bounds {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) P.T,
      Differentiable ℝ (P.a t) ∧ Differentiable ℝ (P.B t) ∧
      Differentiable ℝ (P.w t) ∧ Differentiable ℝ (P.s t))
    (hlip : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ x₁ x₂,
      ‖P.a t x₁ - P.a t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖P.B t x₁ - P.B t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      |P.w t x₁ - P.w t x₂| ≤ L * ‖x₁ - x₂‖ ∧
      ‖P.s t x₁ - P.s t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.a t) x₁ - fderiv ℝ (P.a t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.B t) x₁ - fderiv ℝ (P.B t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖gradient (P.w t) x₁ - gradient (P.w t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.s t) x₁ - fderiv ℝ (P.s t) x₂‖ ≤ L * ‖x₁ - x₂‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) P.T) :
    (∀ x u p, ‖u‖ ≤ R →
      ‖P.gradXHamiltonian t x u p‖ ≤ L * (1 + R) * (1 + ‖p‖)) ∧
    (∀ x₁ x₂ u₁ u₂ p₁ p₂, ‖u₁‖ ≤ R → ‖u₂‖ ≤ R →
      ‖P.gradXHamiltonian t x₁ u₁ p₁ - P.gradXHamiltonian t x₂ u₂ p₂‖ ≤
        L * (1 + R) * (1 + ‖p₂‖) * ‖x₁ - x₂‖ +
        L * (1 + ‖p₂‖) * ‖u₁ - u₂‖ +
        L * (1 + R) * ‖p₁ - p₂‖) := by
  have hfd_eq : ∀ x u p,
      fderiv ℝ (fun y ↦ P.hamiltonian t y u p) x =
        fderiv ℝ (P.w t) x +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u).comp (fderiv ℝ (P.s t) x) +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p).comp
          (fderiv ℝ (P.a t) x +
            (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u).comp
              (fderiv ℝ (P.B t) x)) := by
    intro x u p
    exact (P.hasFDerivAt_hamiltonian_x ((hdiff t ht).1 x) ((hdiff t ht).2.1 x)
      ((hdiff t ht).2.2.1 x) ((hdiff t ht).2.2.2 x)).fderiv
  have hnorm_fd_a : ∀ x, ‖fderiv ℝ (P.a t) x‖ ≤ L :=
    norm_fderiv_le_of_lip hL fun x₁ x₂ ↦ (hlip t ht x₁ x₂).1
  have hnorm_fd_B : ∀ x, ‖fderiv ℝ (P.B t) x‖ ≤ L :=
    norm_fderiv_le_of_lip hL fun x₁ x₂ ↦ (hlip t ht x₁ x₂).2.1
  have hnorm_fd_w : ∀ x, ‖fderiv ℝ (P.w t) x‖ ≤ L :=
    norm_fderiv_le_of_lip hL fun x₁ x₂ ↦ by simpa [Real.norm_eq_abs] using (hlip t ht x₁ x₂).2.2.1
  have hnorm_fd_s : ∀ x, ‖fderiv ℝ (P.s t) x‖ ≤ L :=
    norm_fderiv_le_of_lip hL fun x₁ x₂ ↦ (hlip t ht x₁ x₂).2.2.2.1
  have hlip_fd_w : ∀ x₁ x₂, ‖fderiv ℝ (P.w t) x₁ - fderiv ℝ (P.w t) x₂‖ ≤ L * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    have h1 := (hlip t ht x₁ x₂).2.2.2.2.2.2.1
    simpa only [gradient, ← map_sub, LinearIsometryEquiv.norm_map] using h1
  have htoDual_n : ∀ (v : EuclideanSpace ℝ (Fin n)),
      ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖ = ‖v‖ := fun v ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map v
  have htoDual_m : ∀ (v : EuclideanSpace ℝ (Fin m)),
      ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v :
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)‖ = ‖v‖ := fun v ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).norm_map v
  have happly_norm : ∀ (u : EuclideanSpace ℝ (Fin m)),
      ‖(ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u :
        (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
          EuclideanSpace ℝ (Fin n))‖ ≤ ‖u‖ := fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun T ↦ by
      simpa [mul_comm] using T.le_opNorm u
  constructor
  · intro x u p hu
    rw [gradXHamiltonian_def, gradient, LinearIsometryEquiv.norm_map, hfd_eq]
    have h1 : ‖fderiv ℝ (P.w t) x‖ ≤ L := hnorm_fd_w x
    have h2 : ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u).comp
        (fderiv ℝ (P.s t) x)‖ ≤ R * L := by
      calc _ ≤ ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u : _ →L[ℝ] ℝ)‖ *
              ‖fderiv ℝ (P.s t) x‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖u‖ * ‖fderiv ℝ (P.s t) x‖ := by rw [htoDual_m]
        _ ≤ R * L := mul_le_mul hu (hnorm_fd_s x) (norm_nonneg _) hR
    have h3 : ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p).comp
        (fderiv ℝ (P.a t) x +
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u).comp
            (fderiv ℝ (P.B t) x))‖ ≤
        ‖p‖ * (L + R * L) := by
      calc _ ≤ ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p : _ →L[ℝ] ℝ)‖ *
              ‖fderiv ℝ (P.a t) x +
                (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u).comp
                  (fderiv ℝ (P.B t) x)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖p‖ *
              ‖fderiv ℝ (P.a t) x +
                (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u).comp
                  (fderiv ℝ (P.B t) x)‖ := by rw [htoDual_n]
        _ ≤ ‖p‖ * (L + R * L) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg p)
            refine (norm_add_le _ _).trans (add_le_add (hnorm_fd_a x) ?_)
            calc _ ≤ ‖(ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u)‖ *
                    ‖fderiv ℝ (P.B t) x‖ := ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ R * L := mul_le_mul ((happly_norm u).trans hu) (hnorm_fd_B x) (norm_nonneg _) hR
    have htot :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    linarith
  · intro x₁ x₂ u₁ u₂ p₁ p₂ hu₁ hu₂
    rw [gradXHamiltonian_def, gradXHamiltonian_def, gradient, gradient, ← map_sub,
      LinearIsometryEquiv.norm_map, hfd_eq, hfd_eq]
    let Aw₁ := fderiv ℝ (P.w t) x₁
    let Aw₂ := fderiv ℝ (P.w t) x₂
    let As₁ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u₁).comp (fderiv ℝ (P.s t) x₁)
    let As₂ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u₂).comp (fderiv ℝ (P.s t) x₂)
    let F₁ := fderiv ℝ (P.a t) x₁ +
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u₁).comp (fderiv ℝ (P.B t) x₁)
    let F₂ := fderiv ℝ (P.a t) x₂ +
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u₂).comp (fderiv ℝ (P.B t) x₂)
    let Ap₁ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p₁).comp F₁
    let Ap₂ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p₂).comp F₂
    change ‖(Aw₁ + As₁ + Ap₁) - (Aw₂ + As₂ + Ap₂)‖ ≤ _
    have hsplit : (Aw₁ + As₁ + Ap₁) - (Aw₂ + As₂ + Ap₂) =
        (Aw₁ - Aw₂) + (As₁ - As₂) + (Ap₁ - Ap₂) := by abel
    rw [hsplit]
    have hdw : ‖Aw₁ - Aw₂‖ ≤ L * ‖x₁ - x₂‖ := hlip_fd_w x₁ x₂
    have hds : ‖As₁ - As₂‖ ≤ L * ‖u₁ - u₂‖ + R * L * ‖x₁ - x₂‖ := by
      have hs_eq : As₁ - As₂ =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (u₁ - u₂)).comp
            (fderiv ℝ (P.s t) x₁) +
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u₂).comp
            (fderiv ℝ (P.s t) x₁ - fderiv ℝ (P.s t) x₂) := by
        ext v; simp [As₁, As₂, InnerProductSpace.toDual_apply_apply]
      rw [hs_eq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · calc _ ≤ ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (u₁ - u₂) : _ →L[ℝ] ℝ)‖ *
                ‖fderiv ℝ (P.s t) x₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖u₁ - u₂‖ * ‖fderiv ℝ (P.s t) x₁‖ := by rw [htoDual_m]
          _ ≤ ‖u₁ - u₂‖ * L := mul_le_mul_of_nonneg_left (hnorm_fd_s x₁) (norm_nonneg _)
          _ = L * ‖u₁ - u₂‖ := mul_comm _ _
      · calc _ ≤ ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u₂ : _ →L[ℝ] ℝ)‖ *
                ‖fderiv ℝ (P.s t) x₁ - fderiv ℝ (P.s t) x₂‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖u₂‖ * ‖fderiv ℝ (P.s t) x₁ - fderiv ℝ (P.s t) x₂‖ := by rw [htoDual_m]
          _ ≤ R * (L * ‖x₁ - x₂‖) :=
              mul_le_mul hu₂ (hlip t ht x₁ x₂).2.2.2.2.2.2.2 (norm_nonneg _) hR
          _ = R * L * ‖x₁ - x₂‖ := (mul_assoc _ _ _).symm
    have hF₁ : ‖F₁‖ ≤ L * (1 + R) := by
      have : ‖F₁‖ ≤ L + R * L := by
        refine (norm_add_le _ _).trans (add_le_add (hnorm_fd_a x₁) ?_)
        calc _ ≤ ‖(ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u₁)‖ *
                ‖fderiv ℝ (P.B t) x₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ R * L := mul_le_mul ((happly_norm u₁).trans hu₁) (hnorm_fd_B x₁) (norm_nonneg _) hR
      linarith
    have hdF : ‖F₁ - F₂‖ ≤ L * (1 + R) * ‖x₁ - x₂‖ + L * ‖u₁ - u₂‖ := by
      have hFeq : F₁ - F₂ =
          (fderiv ℝ (P.a t) x₁ - fderiv ℝ (P.a t) x₂) +
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (u₁ - u₂)).comp
            (fderiv ℝ (P.B t) x₁) +
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u₂).comp
            (fderiv ℝ (P.B t) x₁ - fderiv ℝ (P.B t) x₂) := by
        ext v; simp [F₁, F₂, sub_eq_add_neg]; abel
      rw [hFeq]
      have h1 : ‖fderiv ℝ (P.a t) x₁ - fderiv ℝ (P.a t) x₂‖ ≤ L * ‖x₁ - x₂‖ :=
        (hlip t ht x₁ x₂).2.2.2.2.1
      have h2 : ‖(ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (u₁ - u₂)).comp
          (fderiv ℝ (P.B t) x₁)‖ ≤ L * ‖u₁ - u₂‖ := by
        calc _ ≤ ‖(ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (u₁ - u₂))‖ *
                ‖fderiv ℝ (P.B t) x₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖u₁ - u₂‖ * L :=
              mul_le_mul (happly_norm _) (hnorm_fd_B x₁) (norm_nonneg _) (norm_nonneg _)
          _ = L * ‖u₁ - u₂‖ := mul_comm _ _
      have h3 : ‖(ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u₂).comp
          (fderiv ℝ (P.B t) x₁ - fderiv ℝ (P.B t) x₂)‖ ≤ R * L * ‖x₁ - x₂‖ := by
        calc _ ≤ ‖(ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) u₂)‖ *
                ‖fderiv ℝ (P.B t) x₁ - fderiv ℝ (P.B t) x₂‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ R * (L * ‖x₁ - x₂‖) :=
              mul_le_mul ((happly_norm u₂).trans hu₂) (hlip t ht x₁ x₂).2.2.2.2.2.1
                (norm_nonneg _) hR
          _ = R * L * ‖x₁ - x₂‖ := (mul_assoc _ _ _).symm
      have := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
      linarith
    have hdp : ‖Ap₁ - Ap₂‖ ≤ ‖p₁ - p₂‖ * (L * (1 + R)) +
        ‖p₂‖ * (L * (1 + R) * ‖x₁ - x₂‖ + L * ‖u₁ - u₂‖) := by
      have hpeq : Ap₁ - Ap₂ =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (p₁ - p₂)).comp F₁ +
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p₂).comp (F₁ - F₂) := by
        ext v; simp [Ap₁, Ap₂, InnerProductSpace.toDual_apply_apply]
      rw [hpeq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · calc _ ≤ ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (p₁ - p₂) : _ →L[ℝ] ℝ)‖ *
                ‖F₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖p₁ - p₂‖ * ‖F₁‖ := by rw [htoDual_n]
          _ ≤ ‖p₁ - p₂‖ * (L * (1 + R)) := mul_le_mul_of_nonneg_left hF₁ (norm_nonneg _)
      · calc _ ≤ ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p₂ : _ →L[ℝ] ℝ)‖ *
                ‖F₁ - F₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖p₂‖ * ‖F₁ - F₂‖ := by rw [htoDual_n]
          _ ≤ ‖p₂‖ * (L * (1 + R) * ‖x₁ - x₂‖ + L * ‖u₁ - u₂‖) :=
              mul_le_mul_of_nonneg_left hdF (norm_nonneg _)
    have htot :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hdw hds)) hdp)
    linarith

/-! ### 3. Forward and Backward Grönwall Stability Estimates -/

/-- Backward continuous integral Grönwall inequality on `[0, T]`: if `φ` is continuous on `[0, T]`
with `0 ≤ K` and `φ(t) ≤ c + K * ∫_t^T φ(s) ds` for all `t ∈ [0, T]`, then
`φ(t) ≤ c * exp(K * (T - t))` for all `t ∈ [0, T]`. -/
private lemma le_mul_exp_of_le_add_mul_integral_backward {φ : ℝ → ℝ} {T c K : ℝ}
    (hφ : ContinuousOn φ (Icc (0 : ℝ) T)) (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Icc (0 : ℝ) T, φ t ≤ c + K * ∫ s in t..T, φ s) :
    ∀ t ∈ Icc (0 : ℝ) T, φ t ≤ c * Real.exp (K * (T - t)) := by
  let ψ : ℝ → ℝ := fun r ↦ φ (T - r)
  have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) T) :=
    hφ.comp (continuousOn_const.sub continuousOn_id)
      fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hψ_bound : ∀ r ∈ Icc (0 : ℝ) T, ψ r ≤ c + K * ∫ u in (0 : ℝ)..r, ψ u := by
    intro r hr
    have hTr : T - r ∈ Icc (0 : ℝ) T := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hchg : ∫ u in (0 : ℝ)..r, φ (T - u) = ∫ s in (T - r)..T, φ s := by
      have := intervalIntegral.integral_comp_sub_left φ T (a := (0 : ℝ)) (b := r)
      simpa only [sub_zero] using this
    simpa only [ψ, hchg] using hbound (T - r) hTr
  intro t ht
  have hTt : T - t ∈ Icc (0 : ℝ) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hres := TauCeti.le_mul_exp_of_le_add_mul_integral hψ_cont hK hψ_bound (T - t) hTt
  simpa only [ψ, sub_sub_cancel, sub_zero] using hres

/-- Uniform a priori `L^∞` bound on any exact state trajectory `x₂` for `u₂ ∈ 𝒰`. -/
private lemma exactState_norm_le {L M R : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hU_bnd : ∀ u ∈ P.U, ‖u‖ ≤ R)
    (hBnd0 : ∀ t ∈ Icc (0 : ℝ) P.T,
      ‖P.a t 0‖ ≤ M ∧ ‖P.B t 0‖ ≤ M ∧ |P.w t 0| ≤ M ∧ ‖P.s t 0‖ ≤ M)
    (hLip : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ x₁ x₂,
      ‖P.a t x₁ - P.a t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖P.B t x₁ - P.B t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      |P.w t x₁ - P.w t x₂| ≤ L * ‖x₁ - x₂‖ ∧
      ‖P.s t x₁ - P.s t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.a t) x₁ - fderiv ℝ (P.a t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.B t) x₁ - fderiv ℝ (P.B t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖gradient (P.w t) x₁ - gradient (P.w t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.s t) x₁ - fderiv ℝ (P.s t) x₂‖ ≤ L * ‖x₁ - x₂‖)
    {Z : Set ℝ} {x₂ : W11Interval P.T n} {u₂ : AdmissibleControl P.T P.U Z}
    (hx₂_ode : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      deriv x₂ t = P.dynamics t (x₂ t) (u₂.rep t))
    (hx₂_0 : x₂ 0 = P.x0) :
    ∀ t ∈ Icc (0 : ℝ) P.T,
      ‖x₂ t‖ ≤ (‖P.x0‖ + P.T * (M * (1 + R))) * Real.exp (L * (1 + R) * P.T) := by
  have hT_nn : 0 ≤ P.T := P.hT.le
  let K : ℝ := L * (1 + R)
  have hK_nn : 0 ≤ K := by positivity
  let Mx0 : ℝ := ‖P.x0‖ + P.T * (M * (1 + R))
  have hMx0_nn : 0 ≤ Mx0 := by positivity
  have hgron : ∀ t ∈ Icc (0 : ℝ) P.T, ‖x₂ t‖ ≤ Mx0 + K * ∫ s in (0 : ℝ)..t, ‖x₂ s‖ := by
    intro t ht
    have hftc := x₂.integral_deriv_eq_sub hT_nn (left_mem_Icc.mpr hT_nn) ht
    have hxt : x₂ t = P.x0 + ∫ s in (0 : ℝ)..t, deriv x₂ s := by
      rw [hftc, hx₂_0]; abel
    have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) P.T :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hder_bnd : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t),
        ‖deriv x₂ s‖ ≤ M * (1 + R) + K * ‖x₂ s‖ := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hsub hx₂_ode
      have h2 := ae_restrict_of_ae_restrict_of_subset hsub u₂.ae_mem_rep
      filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioc] with s hode hu hs
      have hs0T : s ∈ Icc (0 : ℝ) P.T := hsub hs
      rw [hode, P.dynamics_def]
      have ha : ‖P.a s (x₂ s)‖ ≤ M + L * ‖x₂ s‖ := by
        calc ‖P.a s (x₂ s)‖ = ‖P.a s 0 + (P.a s (x₂ s) - P.a s 0)‖ := by abel_nf
          _ ≤ ‖P.a s 0‖ + ‖P.a s (x₂ s) - P.a s 0‖ := norm_add_le _ _
          _ ≤ M + L * ‖x₂ s - 0‖ := add_le_add (hBnd0 s hs0T).1 (hLip s hs0T (x₂ s) 0).1
          _ = M + L * ‖x₂ s‖ := by rw [sub_zero]
      have hB : ‖P.B s (x₂ s)‖ ≤ M + L * ‖x₂ s‖ := by
        calc ‖P.B s (x₂ s)‖ = ‖P.B s 0 + (P.B s (x₂ s) - P.B s 0)‖ := by abel_nf
          _ ≤ ‖P.B s 0‖ + ‖P.B s (x₂ s) - P.B s 0‖ := norm_add_le _ _
          _ ≤ M + L * ‖x₂ s - 0‖ := add_le_add (hBnd0 s hs0T).2.1 (hLip s hs0T (x₂ s) 0).2.1
          _ = M + L * ‖x₂ s‖ := by rw [sub_zero]
      have hBu : ‖P.B s (x₂ s) (u₂.rep s)‖ ≤ (M + L * ‖x₂ s‖) * R :=
        ((P.B s (x₂ s)).le_opNorm _).trans
          (mul_le_mul hB (hU_bnd _ hu) (norm_nonneg _) (by positivity))
      have htot := (norm_add_le _ _).trans (add_le_add ha hBu)
      dsimp only [K]; linarith
    have hx₂_0T : IntegrableOn (fun s ↦ ‖x₂ s‖) (Icc (0 : ℝ) P.T) :=
      ((x₂.integrableOn_val hT_nn).norm)
    have hder_0T : IntegrableOn (fun s ↦ ‖deriv x₂ s‖) (Icc (0 : ℝ) P.T) :=
      ((x₂.integrableOn_deriv hT_nn).norm)
    have hint_x₂ : IntegrableOn (fun s ↦ ‖x₂ s‖) (Ioc (0 : ℝ) t) := hx₂_0T.mono_set hsub
    have hint_der : IntegrableOn (fun s ↦ ‖deriv x₂ s‖) (Ioc (0 : ℝ) t) := hder_0T.mono_set hsub
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ M * (1 + R)) (Ioc (0 : ℝ) t) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hint_rhs : IntegrableOn (fun s ↦ M * (1 + R) + K * ‖x₂ s‖) (Ioc (0 : ℝ) t) :=
      hconst_int.add (hint_x₂.const_mul K)
    calc ‖x₂ t‖ ≤ ‖P.x0‖ + ‖∫ s in (0 : ℝ)..t, deriv x₂ s‖ := by rw [hxt]; exact norm_add_le _ _
      _ ≤ ‖P.x0‖ + ∫ s in (0 : ℝ)..t, ‖deriv x₂ s‖ := by
          gcongr; exact intervalIntegral.norm_integral_le_integral_norm ht.1
      _ = ‖P.x0‖ + ∫ s in Ioc (0 : ℝ) t, ‖deriv x₂ s‖ := by
          rw [intervalIntegral.integral_of_le ht.1]
      _ ≤ ‖P.x0‖ + ∫ s in Ioc (0 : ℝ) t, (M * (1 + R) + K * ‖x₂ s‖) :=
          add_le_add_right (integral_mono_ae hint_der hint_rhs hder_bnd) ‖P.x0‖
      _ = ‖P.x0‖ + ((∫ _ in Ioc (0 : ℝ) t, M * (1 + R)) +
            K * ∫ s in Ioc (0 : ℝ) t, ‖x₂ s‖) := by
          rw [integral_add hconst_int (hint_x₂.const_mul K)]
          congr 2
          exact integral_const_mul K _
      _ = ‖P.x0‖ + (t * (M * (1 + R)) + K * ∫ s in (0 : ℝ)..t, ‖x₂ s‖) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal ht.1, intervalIntegral.integral_of_le ht.1]
      _ ≤ Mx0 + K * ∫ s in (0 : ℝ)..t, ‖x₂ s‖ := by
          dsimp only [Mx0]
          have : t * (M * (1 + R)) ≤ P.T * (M * (1 + R)) :=
            mul_le_mul_of_nonneg_right ht.2 (by positivity)
          linarith
  intro t ht
  have h1 := TauCeti.le_mul_exp_of_le_add_mul_integral
    (x₂.continuousOn hT_nn).norm hK_nn hgron t ht
  rw [sub_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_nn)) hMx0_nn)

/-- Uniform a priori `L^∞` bound on any exact adjoint trajectory `p₂` for `u₂ ∈ 𝒰`. -/
private lemma exactAdjoint_norm_le {L R Mx : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hMx : 0 ≤ Mx)
    (hU_bnd : ∀ u ∈ P.U, ‖u‖ ≤ R)
    (hDiff : ∀ t ∈ Icc (0 : ℝ) P.T,
      Differentiable ℝ (P.a t) ∧ Differentiable ℝ (P.B t) ∧
      Differentiable ℝ (P.w t) ∧ Differentiable ℝ (P.s t))
    (hLip : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ x₁ x₂,
      ‖P.a t x₁ - P.a t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖P.B t x₁ - P.B t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      |P.w t x₁ - P.w t x₂| ≤ L * ‖x₁ - x₂‖ ∧
      ‖P.s t x₁ - P.s t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.a t) x₁ - fderiv ℝ (P.a t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.B t) x₁ - fderiv ℝ (P.B t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖gradient (P.w t) x₁ - gradient (P.w t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.s t) x₁ - fderiv ℝ (P.s t) x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hLipL : ∀ x₁ x₂, |P.l x₁ - P.l x₂| ≤ L * ‖x₁ - x₂‖ ∧ ‖P.gradL x₁ - P.gradL x₂‖ ≤ L * ‖x₁ - x₂‖)
    {Z : Set ℝ} {x₂ p₂ : W11Interval P.T n} {u₂ : AdmissibleControl P.T P.U Z}
    (hx₂_bnd : ∀ t ∈ Icc (0 : ℝ) P.T, ‖x₂ t‖ ≤ Mx)
    (hp₂_ode : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      deriv p₂ t = -P.gradXHamiltonian t (x₂ t) (u₂.rep t) (p₂ t))
    (hp₂_T : p₂ P.T = P.gradL (x₂ P.T)) :
    ∀ t ∈ Icc (0 : ℝ) P.T,
      ‖p₂ t‖ ≤ (‖P.gradL 0‖ + L * Mx + P.T * (L * (1 + R))) * Real.exp (L * (1 + R) * P.T) := by
  have hT_nn : 0 ≤ P.T := P.hT.le
  let K : ℝ := L * (1 + R)
  have hK_nn : 0 ≤ K := by positivity
  let Mp0 : ℝ := ‖P.gradL 0‖ + L * Mx + P.T * K
  have hMp0_nn : 0 ≤ Mp0 := by positivity
  have hgron : ∀ t ∈ Icc (0 : ℝ) P.T, ‖p₂ t‖ ≤ Mp0 + K * ∫ s in t..P.T, ‖p₂ s‖ := by
    intro t ht
    have hftc := p₂.integral_deriv_eq_sub hT_nn ht (right_mem_Icc.mpr hT_nn)
    have hpt : p₂ t = P.gradL (x₂ P.T) - ∫ s in t..P.T, deriv p₂ s := by
      rw [hftc, hp₂_T]; abel
    have hgradL_bnd : ‖P.gradL (x₂ P.T)‖ ≤ ‖P.gradL 0‖ + L * Mx := by
      have h0T : ‖P.gradL (x₂ P.T) - P.gradL 0‖ ≤ L * ‖x₂ P.T - 0‖ :=
        (hLipL (x₂ P.T) 0).2
      have hxT : ‖x₂ P.T‖ ≤ Mx := hx₂_bnd P.T (right_mem_Icc.mpr hT_nn)
      have hsub0 : ‖x₂ P.T - 0‖ = ‖x₂ P.T‖ := by rw [sub_zero]
      have htri : ‖P.gradL (x₂ P.T)‖ ≤ ‖P.gradL 0‖ + ‖P.gradL (x₂ P.T) - P.gradL 0‖ := by
        calc ‖P.gradL (x₂ P.T)‖ = ‖P.gradL 0 + (P.gradL (x₂ P.T) - P.gradL 0)‖ := by abel_nf
          _ ≤ ‖P.gradL 0‖ + ‖P.gradL (x₂ P.T) - P.gradL 0‖ := norm_add_le _ _
      nlinarith
    have hsub : Ioc t P.T ⊆ Icc (0 : ℝ) P.T :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)
    have hder_bnd : ∀ᵐ s ∂volume.restrict (Ioc t P.T),
        ‖deriv p₂ s‖ ≤ K + K * ‖p₂ s‖ := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hsub hp₂_ode
      have h2 := ae_restrict_of_ae_restrict_of_subset hsub u₂.ae_mem_rep
      filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioc] with s hode hu hs
      have hs0T : s ∈ Icc (0 : ℝ) P.T := hsub hs
      rw [hode, norm_neg]
      have hgb := (P.gradXHamiltonian_bounds hL hR hDiff hLip hs0T).1
        (x₂ s) (u₂.rep s) (p₂ s) (hU_bnd _ hu)
      dsimp only [K]; linarith
    have hp₂_0T : IntegrableOn (fun s ↦ ‖p₂ s‖) (Icc (0 : ℝ) P.T) :=
      (p₂.integrableOn_val hT_nn).norm
    have hder_0T : IntegrableOn (fun s ↦ ‖deriv p₂ s‖) (Icc (0 : ℝ) P.T) :=
      (p₂.integrableOn_deriv hT_nn).norm
    have hint_p₂ : IntegrableOn (fun s ↦ ‖p₂ s‖) (Ioc t P.T) := hp₂_0T.mono_set hsub
    have hint_der : IntegrableOn (fun s ↦ ‖deriv p₂ s‖) (Ioc t P.T) := hder_0T.mono_set hsub
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ K) (Ioc t P.T) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hint_rhs : IntegrableOn (fun s ↦ K + K * ‖p₂ s‖) (Ioc t P.T) :=
      hconst_int.add (hint_p₂.const_mul K)
    calc ‖p₂ t‖ ≤ ‖P.gradL (x₂ P.T)‖ + ‖∫ s in t..P.T, deriv p₂ s‖ := by
          rw [hpt]; exact norm_sub_le _ _
      _ ≤ ‖P.gradL (x₂ P.T)‖ + ∫ s in t..P.T, ‖deriv p₂ s‖ := by
          gcongr; exact intervalIntegral.norm_integral_le_integral_norm ht.2
      _ = ‖P.gradL (x₂ P.T)‖ + ∫ s in Ioc t P.T, ‖deriv p₂ s‖ := by
          rw [intervalIntegral.integral_of_le ht.2]
      _ ≤ ‖P.gradL (x₂ P.T)‖ + ∫ s in Ioc t P.T, (K + K * ‖p₂ s‖) :=
          add_le_add_right (integral_mono_ae hint_der hint_rhs hder_bnd) ‖P.gradL (x₂ P.T)‖
      _ = ‖P.gradL (x₂ P.T)‖ + ((∫ _ in Ioc t P.T, K) + K * ∫ s in Ioc t P.T, ‖p₂ s‖) := by
          rw [integral_add hconst_int (hint_p₂.const_mul K)]
          congr 2
          exact integral_const_mul K _
      _ = ‖P.gradL (x₂ P.T)‖ + ((P.T - t) * K + K * ∫ s in t..P.T, ‖p₂ s‖) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), intervalIntegral.integral_of_le ht.2]
      _ ≤ Mp0 + K * ∫ s in t..P.T, ‖p₂ s‖ := by
          dsimp only [Mp0]
          have : (P.T - t) * K ≤ P.T * K :=
            mul_le_mul_of_nonneg_right (by linarith [ht.1]) hK_nn
          linarith
  intro t ht
  have h1 := le_mul_exp_of_le_add_mul_integral_backward
    (p₂.continuousOn hT_nn).norm hK_nn hgron t ht
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hK_nn)) hMp0_nn)

/-- Forward Grönwall estimate for state differences `x₁ - x₂` in both `L^∞` and `W^{1,1}`. -/
private lemma state_diff_gronwall_bound {L R MB : ℝ} (hL : 0 ≤ L) (hMB : 0 ≤ MB)
    (hU_bnd : ∀ u ∈ P.U, ‖u‖ ≤ R)
    (hLip : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ x₁ x₂,
      ‖P.a t x₁ - P.a t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖P.B t x₁ - P.B t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      |P.w t x₁ - P.w t x₂| ≤ L * ‖x₁ - x₂‖ ∧
      ‖P.s t x₁ - P.s t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.a t) x₁ - fderiv ℝ (P.a t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.B t) x₁ - fderiv ℝ (P.B t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖gradient (P.w t) x₁ - gradient (P.w t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.s t) x₁ - fderiv ℝ (P.s t) x₂‖ ≤ L * ‖x₁ - x₂‖)
    {Z : Set ℝ} (x₁ : W11Interval P.T n) (u₁ : AdmissibleControl P.T P.U Z)
    (ξ : Lp (EuclideanSpace ℝ (Fin n)) 1 (volume.restrict (Icc (0 : ℝ) P.T)))
    (η : EuclideanSpace ℝ (Fin n))
    (x₂ : W11Interval P.T n) (u₂ : AdmissibleControl P.T P.U Z)
    (hBx₂_bnd : ∀ s ∈ Icc (0 : ℝ) P.T, ‖P.B s (x₂ s)‖ ≤ MB)
    (hξ : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      ξ t = -deriv x₁ t + P.dynamics t (x₁ t) (u₁.rep t))
    (hη : η = x₁ 0 - P.x0)
    (hx₂_ode : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      deriv x₂ t = P.dynamics t (x₂ t) (u₂.rep t))
    (hx₂_0 : x₂ 0 = P.x0)
    (hu_diff_int : IntegrableOn (fun t ↦ ‖u₁.rep t - u₂.rep t‖) (Icc (0 : ℝ) P.T)) :
    let K := L * (1 + R)
    let Ax := max 1 MB * Real.exp (K * P.T)
    let Cx := P.T * Ax + (1 + K * P.T * Ax + MB)
    let Ex_in := ‖ξ‖ + ‖η‖ + l1Dist P.T u₁.rep u₂.rep
    (∀ t ∈ Icc (0 : ℝ) P.T, ‖x₁ t - x₂ t‖ ≤ Ax * Ex_in) ∧
    (x₁ - x₂).w11Norm ≤ Cx * Ex_in := by
  have hT_nn : 0 ≤ P.T := P.hT.le
  let K : ℝ := L * (1 + R)
  have hK_nn : 0 ≤ K := by
    have hR_nn : 0 ≤ R := by
      have : ∃ u ∈ P.U, True := by
        -- fallback if `u₁` is a.e. in `P.U`: `Icc 0 P.T` has positive measure
        have hpos : volume (Icc (0 : ℝ) P.T) ≠ 0 := by
          rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_ne_zero_iff]; exact P.hT
        have : (ae (volume.restrict (Icc (0 : ℝ) P.T))).NeBot :=
          ae_neBot.mpr (by rwa [Ne, Measure.restrict_eq_zero])
        obtain ⟨t, ht⟩ := u₁.ae_mem_rep.exists
        exact ⟨u₁.rep t, ht, trivial⟩
      obtain ⟨u, hu, _⟩ := this
      exact (norm_nonneg u).trans (hU_bnd u hu)
    positivity
  let Ex : ℝ := Real.exp (K * P.T)
  let Ax : ℝ := max 1 MB * Ex
  let Cx : ℝ := P.T * Ax + (1 + K * P.T * Ax + MB)
  let Ex_in : ℝ := ‖ξ‖ + ‖η‖ + l1Dist P.T u₁.rep u₂.rep
  have hEx_in_nn : 0 ≤ Ex_in := add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (l1Dist_nonneg _ _ _)
  have hξ_int : IntegrableOn (fun t ↦ ‖ξ t‖) (Icc (0 : ℝ) P.T) :=
    (L1.integrable_coeFn ξ).norm
  have hξ_norm_eq : (∫ t in Icc (0 : ℝ) P.T, ‖ξ t‖) = ‖ξ‖ := by
    rw [L1.norm_eq_integral_norm]
  have hdx_der_ae : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) P.T),
      ‖deriv (x₁ - x₂) s‖ ≤ ‖ξ s‖ + K * ‖x₁ s - x₂ s‖ + MB * ‖u₁.rep s - u₂.rep s‖ := by
    filter_upwards [hξ, hx₂_ode, u₁.ae_mem_rep, u₂.ae_mem_rep, x₁.ae_hasDerivAt hT_nn,
      x₂.ae_hasDerivAt hT_nn, ae_restrict_mem measurableSet_Icc] with
      s hξs hode2 hu1 hu2 hd1 hd2 hs
    have hdsub : deriv (x₁ - x₂) s = deriv x₁ s - deriv x₂ s := (hd1.sub hd2).deriv
    rw [hdsub]
    have hdx1 : deriv x₁ s = P.dynamics s (x₁ s) (u₁.rep s) - ξ s := by
      have : -deriv x₁ s + P.dynamics s (x₁ s) (u₁.rep s) = ξ s := hξs.symm
      calc deriv x₁ s = deriv x₁ s + (-deriv x₁ s + P.dynamics s (x₁ s) (u₁.rep s) - ξ s) := by
              rw [this, sub_self, add_zero]
        _ = P.dynamics s (x₁ s) (u₁.rep s) - ξ s := by abel
    rw [hdx1, hode2]
    have hsplit : P.dynamics s (x₁ s) (u₁.rep s) - ξ s - P.dynamics s (x₂ s) (u₂.rep s) =
        (-ξ s) + ((P.a s (x₁ s) - P.a s (x₂ s)) + (P.B s (x₁ s) - P.B s (x₂ s)) (u₁.rep s)) +
        P.B s (x₂ s) (u₁.rep s - u₂.rep s) := by
      simp only [dynamics_def, map_sub, sub_apply]
      abel
    rw [hsplit]
    have h1 : ‖-ξ s‖ = ‖ξ s‖ := norm_neg _
    have h2 : ‖(P.a s (x₁ s) - P.a s (x₂ s)) + (P.B s (x₁ s) - P.B s (x₂ s)) (u₁.rep s)‖ ≤
        K * ‖x₁ s - x₂ s‖ := by
      refine (norm_add_le _ _).trans ?_
      have ha := (hLip s hs (x₁ s) (x₂ s)).1
      have hB : ‖(P.B s (x₁ s) - P.B s (x₂ s)) (u₁.rep s)‖ ≤ (L * ‖x₁ s - x₂ s‖) * R :=
        ((P.B s (x₁ s) - P.B s (x₂ s)).le_opNorm _).trans
          (mul_le_mul (hLip s hs (x₁ s) (x₂ s)).2.1 (hU_bnd _ hu1) (norm_nonneg _) (by positivity))
      dsimp only [K]; linarith
    have h3 : ‖P.B s (x₂ s) (u₁.rep s - u₂.rep s)‖ ≤ MB * ‖u₁.rep s - u₂.rep s‖ :=
      ((P.B s (x₂ s)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hBx₂_bnd s hs) (norm_nonneg _))
    have htot :
        ‖-ξ s + (P.a s (x₁ s) - P.a s (x₂ s) +
            (P.B s (x₁ s) - P.B s (x₂ s)) (u₁.rep s)) +
          (P.B s (x₂ s)) (u₁.rep s - u₂.rep s)‖ ≤
          ‖ξ s‖ + K * ‖x₁ s - x₂ s‖ + MB * ‖u₁.rep s - u₂.rep s‖ := by
      have h12 :
          ‖-ξ s + (P.a s (x₁ s) - P.a s (x₂ s) +
              (P.B s (x₁ s) - P.B s (x₂ s)) (u₁.rep s))‖ ≤
            ‖ξ s‖ + K * ‖x₁ s - x₂ s‖ :=
        (norm_add_le _ _).trans (by linarith [h1, h2])
      exact (norm_add_le _ _).trans (add_le_add h12 h3)
    exact htot
  have hdx_sup : ∀ t ∈ Icc (0 : ℝ) P.T, ‖x₁ t - x₂ t‖ ≤ Ax * Ex_in := by
    have hgron : ∀ t ∈ Icc (0 : ℝ) P.T,
        ‖(x₁ - x₂) t‖ ≤ max 1 MB * Ex_in + K * ∫ s in (0 : ℝ)..t, ‖(x₁ - x₂) s‖ := by
      intro t ht
      have hftc := (x₁ - x₂).integral_deriv_eq_sub hT_nn (left_mem_Icc.mpr hT_nn) ht
      have h0 : (x₁ - x₂) 0 = η := by change x₁ 0 - x₂ 0 = η; rw [hx₂_0, hη]
      have hxt : (x₁ - x₂) t = η + ∫ s in (0 : ℝ)..t, deriv (x₁ - x₂) s := by
        rw [hftc, h0]; abel
      have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) P.T :=
        Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
      have hder_0T : IntegrableOn (fun s ↦ ‖deriv (x₁ - x₂) s‖) (Icc (0 : ℝ) P.T) :=
        ((x₁ - x₂).integrableOn_deriv hT_nn).norm
      have hdx_0T : IntegrableOn (fun s ↦ ‖x₁ s - x₂ s‖) (Icc (0 : ℝ) P.T) :=
        ((x₁ - x₂).integrableOn_val hT_nn).norm
      have hint_der : IntegrableOn (fun s ↦ ‖deriv (x₁ - x₂) s‖) (Ioc (0 : ℝ) t) :=
        hder_0T.mono_set hsub
      have hint_dx : IntegrableOn (fun s ↦ ‖x₁ s - x₂ s‖) (Ioc (0 : ℝ) t) :=
        hdx_0T.mono_set hsub
      have h12 : IntegrableOn (fun s ↦ ‖ξ s‖ + K * ‖x₁ s - x₂ s‖) (Ioc (0 : ℝ) t) :=
        (hξ_int.mono_set hsub).add (hint_dx.const_mul K)
      have hint_rhs : IntegrableOn
          (fun s ↦ ‖ξ s‖ + K * ‖x₁ s - x₂ s‖ + MB * ‖u₁.rep s - u₂.rep s‖) (Ioc (0 : ℝ) t) :=
        h12.add ((hu_diff_int.mono_set hsub).const_mul MB)
      have hξ_le : (∫ s in Ioc (0 : ℝ) t, ‖ξ s‖) ≤ ‖ξ‖ := by
        rw [← hξ_norm_eq]
        exact setIntegral_mono_set hξ_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hsub.eventuallySubset
      have hu_le : (∫ s in Ioc (0 : ℝ) t, ‖u₁.rep s - u₂.rep s‖) ≤ l1Dist P.T u₁.rep u₂.rep := by
        rw [l1Dist_def]
        exact setIntegral_mono_set hu_diff_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hsub.eventuallySubset
      calc ‖(x₁ - x₂) t‖ ≤ ‖η‖ + ‖∫ s in (0 : ℝ)..t, deriv (x₁ - x₂) s‖ := by
            rw [hxt]; exact norm_add_le _ _
        _ ≤ ‖η‖ + ∫ s in (0 : ℝ)..t, ‖deriv (x₁ - x₂) s‖ := by
            gcongr; exact intervalIntegral.norm_integral_le_integral_norm ht.1
        _ = ‖η‖ + ∫ s in Ioc (0 : ℝ) t, ‖deriv (x₁ - x₂) s‖ := by
            rw [intervalIntegral.integral_of_le ht.1]
        _ ≤ ‖η‖ + ∫ s in Ioc (0 : ℝ) t,
              (‖ξ s‖ + K * ‖x₁ s - x₂ s‖ + MB * ‖u₁.rep s - u₂.rep s‖) :=
            add_le_add_right
              (integral_mono_ae hint_der hint_rhs
                (ae_restrict_of_ae_restrict_of_subset hsub hdx_der_ae))
              ‖η‖
        _ = ‖η‖ + ((∫ s in Ioc (0 : ℝ) t, ‖ξ s‖) + K * (∫ s in Ioc (0 : ℝ) t, ‖x₁ s - x₂ s‖) +
              MB * ∫ s in Ioc (0 : ℝ) t, ‖u₁.rep s - u₂.rep s‖) := by
            rw [integral_add h12 ((hu_diff_int.mono_set hsub).const_mul MB),
              integral_add (hξ_int.mono_set hsub) (hint_dx.const_mul K),
              integral_const_mul, integral_const_mul]
        _ ≤ ‖η‖ + (‖ξ‖ + K * (∫ s in (0 : ℝ)..t, ‖(x₁ - x₂) s‖) +
              MB * l1Dist P.T u₁.rep u₂.rep) := by
            rw [intervalIntegral.integral_of_le ht.1]
            simp only [W11Interval.sub_apply]
            have hMBu : MB * ∫ s in Ioc (0 : ℝ) t, ‖u₁.rep s - u₂.rep s‖ ≤
                MB * l1Dist P.T u₁.rep u₂.rep := mul_le_mul_of_nonneg_left hu_le hMB
            linarith
        _ ≤ max 1 MB * Ex_in + K * ∫ s in (0 : ℝ)..t, ‖(x₁ - x₂) s‖ := by
            dsimp only [Ex_in]
            have h1 : 1 ≤ max 1 MB := le_max_left 1 MB
            have h2 : MB ≤ max 1 MB := le_max_right 1 MB
            nlinarith [norm_nonneg ξ, norm_nonneg η, l1Dist_nonneg P.T u₁.rep u₂.rep]
    intro t ht
    have h1 := TauCeti.le_mul_exp_of_le_add_mul_integral
      ((x₁ - x₂).continuousOn hT_nn).norm hK_nn hgron t ht
    rw [sub_zero] at h1
    have h2 : max 1 MB * Ex_in * Real.exp (K * t) ≤ Ax * Ex_in := by
      dsimp only [Ax, Ex]
      have hexp : Real.exp (K * t) ≤ Real.exp (K * P.T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_nn)
      have hnn : 0 ≤ max 1 MB * Ex_in :=
        mul_nonneg (le_trans zero_le_one (le_max_left 1 MB)) hEx_in_nn
      calc max 1 MB * Ex_in * Real.exp (K * t)
          ≤ max 1 MB * Ex_in * Real.exp (K * P.T) := mul_le_mul_of_nonneg_left hexp hnn
        _ = max 1 MB * Real.exp (K * P.T) * Ex_in := by ring
    exact h1.trans h2
  have hdx_w11 : (x₁ - x₂).w11Norm ≤ Cx * Ex_in := by
    rw [W11Interval.w11Norm_def]
    have hval_le : (∫ t in Icc (0 : ℝ) P.T, ‖(x₁ - x₂) t‖) ≤ P.T * Ax * Ex_in := by
      calc ∫ t in Icc (0 : ℝ) P.T, ‖(x₁ - x₂) t‖
          ≤ ∫ _ in Icc (0 : ℝ) P.T, Ax * Ex_in := by
            refine setIntegral_mono_on ((x₁ - x₂).integrableOn_val hT_nn).norm
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc ?_
            intro t ht; exact hdx_sup t ht
        _ = P.T * Ax * Ex_in := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal hT_nn]; ring
    have hdx_int_0T : IntegrableOn (fun s ↦ ‖x₁ s - x₂ s‖) (Icc (0 : ℝ) P.T) :=
      ((x₁ - x₂).integrableOn_val hT_nn).norm
    have h12 : IntegrableOn (fun s ↦ ‖ξ s‖ + K * ‖x₁ s - x₂ s‖) (Icc (0 : ℝ) P.T) :=
      hξ_int.add (hdx_int_0T.const_mul K)
    have hint_rhs : IntegrableOn
        (fun s ↦ ‖ξ s‖ + K * ‖x₁ s - x₂ s‖ + MB * ‖u₁.rep s - u₂.rep s‖) (Icc (0 : ℝ) P.T) :=
      h12.add (hu_diff_int.const_mul MB)
    have hder_le : (∫ t in Icc (0 : ℝ) P.T, ‖deriv (x₁ - x₂) t‖) ≤
        (1 + K * P.T * Ax + MB) * Ex_in := by
      calc ∫ t in Icc (0 : ℝ) P.T, ‖deriv (x₁ - x₂) t‖
          ≤ ∫ s in Icc (0 : ℝ) P.T, (‖ξ s‖ + K * ‖x₁ s - x₂ s‖ + MB * ‖u₁.rep s - u₂.rep s‖) :=
            integral_mono_ae ((x₁ - x₂).integrableOn_deriv hT_nn).norm hint_rhs hdx_der_ae
        _ = (∫ s in Icc (0 : ℝ) P.T, ‖ξ s‖) + K * (∫ s in Icc (0 : ℝ) P.T, ‖x₁ s - x₂ s‖) +
              MB * ∫ s in Icc (0 : ℝ) P.T, ‖u₁.rep s - u₂.rep s‖ := by
            rw [integral_add h12 (hu_diff_int.const_mul MB),
              integral_add hξ_int (hdx_int_0T.const_mul K),
              integral_const_mul, integral_const_mul]
        _ = ‖ξ‖ + K * (∫ s in Icc (0 : ℝ) P.T, ‖(x₁ - x₂) s‖) + MB * l1Dist P.T u₁.rep u₂.rep := by
            rw [hξ_norm_eq, l1Dist_def]; rfl
        _ ≤ ‖ξ‖ + K * (P.T * Ax * Ex_in) + MB * l1Dist P.T u₁.rep u₂.rep := by
            linarith [mul_le_mul_of_nonneg_left hval_le hK_nn]
        _ ≤ (1 + K * P.T * Ax + MB) * Ex_in := by
            dsimp only [Ex_in]
            nlinarith [norm_nonneg ξ, norm_nonneg η, l1Dist_nonneg P.T u₁.rep u₂.rep, hMB]
    dsimp only [Cx]
    linarith
  exact ⟨hdx_sup, hdx_w11⟩

/-- Backward Grönwall estimate for adjoint differences `p₁ - p₂` in both `L^∞` and `W^{1,1}`. -/
private lemma adjoint_diff_gronwall_bound {L R Mp Ax : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hMp : 0 ≤ Mp)
    (hAx : 0 < Ax)
    (hU_bnd : ∀ u ∈ P.U, ‖u‖ ≤ R)
    (hDiff : ∀ t ∈ Icc (0 : ℝ) P.T,
      Differentiable ℝ (P.a t) ∧ Differentiable ℝ (P.B t) ∧
      Differentiable ℝ (P.w t) ∧ Differentiable ℝ (P.s t))
    (hLip : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ x₁ x₂,
      ‖P.a t x₁ - P.a t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖P.B t x₁ - P.B t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      |P.w t x₁ - P.w t x₂| ≤ L * ‖x₁ - x₂‖ ∧
      ‖P.s t x₁ - P.s t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.a t) x₁ - fderiv ℝ (P.a t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.B t) x₁ - fderiv ℝ (P.B t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖gradient (P.w t) x₁ - gradient (P.w t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.s t) x₁ - fderiv ℝ (P.s t) x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hLipL : ∀ x₁ x₂, |P.l x₁ - P.l x₂| ≤ L * ‖x₁ - x₂‖ ∧ ‖P.gradL x₁ - P.gradL x₂‖ ≤ L * ‖x₁ - x₂‖)
    {Z : Set ℝ} (x₁ p₁ : W11Interval P.T n) (u₁ : AdmissibleControl P.T P.U Z)
    (ξ : Lp (EuclideanSpace ℝ (Fin n)) 1 (volume.restrict (Icc (0 : ℝ) P.T)))
    (η : EuclideanSpace ℝ (Fin n))
    (π : Lp (EuclideanSpace ℝ (Fin n)) 1 (volume.restrict (Icc (0 : ℝ) P.T)))
    (ζ : EuclideanSpace ℝ (Fin n))
    (x₂ p₂ : W11Interval P.T n) (u₂ : AdmissibleControl P.T P.U Z)
    (hdx_sup : ∀ t ∈ Icc (0 : ℝ) P.T,
      ‖x₁ t - x₂ t‖ ≤ Ax * (‖ξ‖ + ‖η‖ + l1Dist P.T u₁.rep u₂.rep))
    (hp₂_bnd : ∀ t ∈ Icc (0 : ℝ) P.T, ‖p₂ t‖ ≤ Mp)
    (hπ : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      π t = deriv p₁ t + P.gradXHamiltonian t (x₁ t) (u₁.rep t) (p₁ t))
    (hζ : ζ = p₁ P.T - P.gradL (x₁ P.T))
    (hp₂_ode : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
      deriv p₂ t = -P.gradXHamiltonian t (x₂ t) (u₂.rep t) (p₂ t))
    (hp₂_T : p₂ P.T = P.gradL (x₂ P.T))
    (hu_diff_int : IntegrableOn (fun t ↦ ‖u₁.rep t - u₂.rep t‖) (Icc (0 : ℝ) P.T)) :
    let K := L * (1 + R)
    let Kp1 := K * (1 + Mp)
    let Lp1 := L * (1 + Mp)
    let Ap_base := 1 + L * Ax + P.T * Kp1 * Ax + Lp1
    let Ap := Ap_base * Real.exp (K * P.T)
    let Cp := P.T * Ap + (1 + P.T * Kp1 * Ax + Lp1 + P.T * K * Ap)
    let E_all := ‖ξ‖ + ‖η‖ + ‖π‖ + ‖ζ‖ + l1Dist P.T u₁.rep u₂.rep
    (∀ t ∈ Icc (0 : ℝ) P.T, ‖p₁ t - p₂ t‖ ≤ Ap * E_all) ∧
    (p₁ - p₂).w11Norm ≤ Cp * E_all := by
  have hT_nn : 0 ≤ P.T := P.hT.le
  let K : ℝ := L * (1 + R)
  have hK_nn : 0 ≤ K := by positivity
  let Kp1 : ℝ := K * (1 + Mp)
  let Lp1 : ℝ := L * (1 + Mp)
  let Ap_base : ℝ := 1 + L * Ax + P.T * Kp1 * Ax + Lp1
  have hAp_base_pos : 0 < Ap_base := by
    have : 0 ≤ L * Ax := mul_nonneg hL hAx.le
    have : 0 ≤ P.T * Kp1 * Ax := by positivity
    have : 0 ≤ Lp1 := by positivity
    linarith
  let Ex : ℝ := Real.exp (K * P.T)
  let Ap : ℝ := Ap_base * Ex
  let Cp : ℝ := P.T * Ap + (1 + P.T * Kp1 * Ax + Lp1 + P.T * K * Ap)
  let Ex_in : ℝ := ‖ξ‖ + ‖η‖ + l1Dist P.T u₁.rep u₂.rep
  let E_all : ℝ := ‖ξ‖ + ‖η‖ + ‖π‖ + ‖ζ‖ + l1Dist P.T u₁.rep u₂.rep
  have hEx_in_nn : 0 ≤ Ex_in := add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (l1Dist_nonneg _ _ _)
  have hEx_le_all : Ex_in ≤ E_all := by
    dsimp only [Ex_in, E_all]; linarith [norm_nonneg π, norm_nonneg ζ]
  have hE_all_nn : 0 ≤ E_all := hEx_in_nn.trans hEx_le_all
  have hπ_int : IntegrableOn (fun t ↦ ‖π t‖) (Icc (0 : ℝ) P.T) :=
    (L1.integrable_coeFn π).norm
  have hπ_norm_eq : (∫ t in Icc (0 : ℝ) P.T, ‖π t‖) = ‖π‖ := by
    rw [L1.norm_eq_integral_norm]
  have hdp_der_ae : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) P.T),
      ‖deriv (p₁ - p₂) s‖ ≤
        ‖π s‖ + Kp1 * ‖x₁ s - x₂ s‖ + Lp1 * ‖u₁.rep s - u₂.rep s‖ + K * ‖p₁ s - p₂ s‖ := by
    filter_upwards [hπ, hp₂_ode, u₁.ae_mem_rep, u₂.ae_mem_rep, p₁.ae_hasDerivAt hT_nn,
      p₂.ae_hasDerivAt hT_nn, ae_restrict_mem measurableSet_Icc] with
      s hπs hode2 hu1 hu2 hd1 hd2 hs
    have hdsub : deriv (p₁ - p₂) s = deriv p₁ s - deriv p₂ s := (hd1.sub hd2).deriv
    rw [hdsub]
    have hdp1 : deriv p₁ s =
        π s - P.gradXHamiltonian s (x₁ s) (u₁.rep s) (p₁ s) := by
      have : deriv p₁ s + P.gradXHamiltonian s (x₁ s) (u₁.rep s) (p₁ s) = π s := hπs.symm
      exact eq_sub_of_add_eq this
    rw [hdp1, hode2]
    have hsplit : π s - P.gradXHamiltonian s (x₁ s) (u₁.rep s) (p₁ s) -
        (-P.gradXHamiltonian s (x₂ s) (u₂.rep s) (p₂ s)) =
        π s - (P.gradXHamiltonian s (x₁ s) (u₁.rep s) (p₁ s) -
          P.gradXHamiltonian s (x₂ s) (u₂.rep s) (p₂ s)) := by abel
    rw [hsplit]
    have hgb := (P.gradXHamiltonian_bounds hL hR hDiff hLip hs).2
      (x₁ s) (x₂ s) (u₁.rep s) (u₂.rep s) (p₁ s) (p₂ s) (hU_bnd _ hu1) (hU_bnd _ hu2)
    have hp2_s : ‖p₂ s‖ ≤ Mp := hp₂_bnd s hs
    have h1 : L * (1 + R) * (1 + ‖p₂ s‖) * ‖x₁ s - x₂ s‖ ≤ Kp1 * ‖x₁ s - x₂ s‖ := by
      dsimp only [Kp1, K]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hK_nn) (norm_nonneg _)
    have h2 : L * (1 + ‖p₂ s‖) * ‖u₁.rep s - u₂.rep s‖ ≤ Lp1 * ‖u₁.rep s - u₂.rep s‖ := by
      dsimp only [Lp1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hL) (norm_nonneg _)
    have htot := (norm_sub_le _ _).trans (add_le_add_right hgb ‖π s‖)
    dsimp only [K] at htot ⊢
    linarith
  have hdp_sup : ∀ t ∈ Icc (0 : ℝ) P.T, ‖p₁ t - p₂ t‖ ≤ Ap * E_all := by
    have hgron : ∀ t ∈ Icc (0 : ℝ) P.T,
        ‖(p₁ - p₂) t‖ ≤ Ap_base * E_all + K * ∫ s in t..P.T, ‖(p₁ - p₂) s‖ := by
      intro t ht
      have hftc := (p₁ - p₂).integral_deriv_eq_sub hT_nn ht (right_mem_Icc.mpr hT_nn)
      have hT_diff : ‖(p₁ - p₂) P.T‖ ≤ ‖ζ‖ + L * Ax * E_all := by
        have heq : (p₁ - p₂) P.T = ζ + (P.gradL (x₁ P.T) - P.gradL (x₂ P.T)) := by
          change p₁ P.T - p₂ P.T = _
          rw [hp₂_T, hζ]; abel
        rw [heq]
        calc ‖ζ + (P.gradL (x₁ P.T) - P.gradL (x₂ P.T))‖
            ≤ ‖ζ‖ + ‖P.gradL (x₁ P.T) - P.gradL (x₂ P.T)‖ := norm_add_le _ _
          _ ≤ ‖ζ‖ + L * ‖x₁ P.T - x₂ P.T‖ := add_le_add_right (hLipL (x₁ P.T) (x₂ P.T)).2 _
          _ ≤ ‖ζ‖ + L * (Ax * Ex_in) := by
              have hdxT : ‖x₁ P.T - x₂ P.T‖ ≤ Ax * Ex_in :=
                hdx_sup P.T (right_mem_Icc.mpr hT_nn)
              exact add_le_add_right (mul_le_mul_of_nonneg_left hdxT hL) _
          _ ≤ ‖ζ‖ + L * Ax * E_all := by
              rw [mul_assoc]
              linarith [mul_le_mul_of_nonneg_left hEx_le_all (mul_nonneg hL hAx.le)]
      have hpt : (p₁ - p₂) t = (p₁ - p₂) P.T - ∫ s in t..P.T, deriv (p₁ - p₂) s := by
        rw [hftc]; abel
      have hsub : Ioc t P.T ⊆ Icc (0 : ℝ) P.T :=
        Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)
      have hder_0T : IntegrableOn (fun s ↦ ‖deriv (p₁ - p₂) s‖) (Icc (0 : ℝ) P.T) :=
        ((p₁ - p₂).integrableOn_deriv hT_nn).norm
      have hdx_0T : IntegrableOn (fun s ↦ ‖x₁ s - x₂ s‖) (Icc (0 : ℝ) P.T) :=
        ((x₁ - x₂).integrableOn_val hT_nn).norm
      have hdp_0T : IntegrableOn (fun s ↦ ‖p₁ s - p₂ s‖) (Icc (0 : ℝ) P.T) :=
        ((p₁ - p₂).integrableOn_val hT_nn).norm
      have hint_der : IntegrableOn (fun s ↦ ‖deriv (p₁ - p₂) s‖) (Ioc t P.T) :=
        hder_0T.mono_set hsub
      have hint_dx : IntegrableOn (fun s ↦ ‖x₁ s - x₂ s‖) (Ioc t P.T) :=
        hdx_0T.mono_set hsub
      have hint_dp : IntegrableOn (fun s ↦ ‖p₁ s - p₂ s‖) (Ioc t P.T) :=
        hdp_0T.mono_set hsub
      have hint_rhs : IntegrableOn
          (fun s ↦ ‖π s‖ + Kp1 * ‖x₁ s - x₂ s‖ + Lp1 * ‖u₁.rep s - u₂.rep s‖ +
            K * ‖p₁ s - p₂ s‖) (Ioc t P.T) :=
        (((hπ_int.mono_set hsub).add (hint_dx.const_mul Kp1)).add
          ((hu_diff_int.mono_set hsub).const_mul Lp1)).add (hint_dp.const_mul K)
      have hπ_le : (∫ s in Ioc t P.T, ‖π s‖) ≤ ‖π‖ := by
        rw [← hπ_norm_eq]
        exact setIntegral_mono_set hπ_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hsub.eventuallySubset
      have hu_le : (∫ s in Ioc t P.T, ‖u₁.rep s - u₂.rep s‖) ≤ l1Dist P.T u₁.rep u₂.rep := by
        rw [l1Dist_def]
        exact setIntegral_mono_set hu_diff_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hsub.eventuallySubset
      have hdx_int_le : (∫ s in Ioc t P.T, ‖x₁ s - x₂ s‖) ≤ P.T * Ax * E_all := by
        calc ∫ s in Ioc t P.T, ‖x₁ s - x₂ s‖
            ≤ ∫ s in Icc (0 : ℝ) P.T, ‖x₁ s - x₂ s‖ :=
              setIntegral_mono_set ((x₁ - x₂).integrableOn_val hT_nn).norm
                (Eventually.of_forall fun _ ↦ norm_nonneg _) hsub.eventuallySubset
          _ ≤ ∫ _ in Icc (0 : ℝ) P.T, Ax * Ex_in := by
              refine setIntegral_mono_on ((x₁ - x₂).integrableOn_val hT_nn).norm
                (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc ?_
              intro s hs; exact hdx_sup s hs
          _ = P.T * Ax * Ex_in := by
              rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero,
                ENNReal.toReal_ofReal hT_nn]; ring
          _ ≤ P.T * Ax * E_all :=
              mul_le_mul_of_nonneg_left hEx_le_all (mul_nonneg hT_nn hAx.le)
      calc ‖(p₁ - p₂) t‖ ≤ ‖(p₁ - p₂) P.T‖ + ‖∫ s in t..P.T, deriv (p₁ - p₂) s‖ := by
            rw [hpt]; exact norm_sub_le _ _
        _ ≤ ‖(p₁ - p₂) P.T‖ + ∫ s in t..P.T, ‖deriv (p₁ - p₂) s‖ := by
            gcongr; exact intervalIntegral.norm_integral_le_integral_norm ht.2
        _ = ‖(p₁ - p₂) P.T‖ + ∫ s in Ioc t P.T, ‖deriv (p₁ - p₂) s‖ := by
            rw [intervalIntegral.integral_of_le ht.2]
        _ ≤ ‖(p₁ - p₂) P.T‖ + ∫ s in Ioc t P.T,
              (‖π s‖ + Kp1 * ‖x₁ s - x₂ s‖ + Lp1 * ‖u₁.rep s - u₂.rep s‖ + K * ‖p₁ s - p₂ s‖) :=
            add_le_add_right
              (integral_mono_ae hint_der hint_rhs
                (ae_restrict_of_ae_restrict_of_subset hsub hdp_der_ae))
              ‖(p₁ - p₂) P.T‖
        _ = ‖(p₁ - p₂) P.T‖ + ((∫ s in Ioc t P.T, ‖π s‖) +
              Kp1 * (∫ s in Ioc t P.T, ‖x₁ s - x₂ s‖) +
              Lp1 * (∫ s in Ioc t P.T, ‖u₁.rep s - u₂.rep s‖) +
              K * ∫ s in Ioc t P.T, ‖p₁ s - p₂ s‖) := by
            have h12 : IntegrableOn (fun s ↦ ‖π s‖ + Kp1 * ‖x₁ s - x₂ s‖) (Ioc t P.T) :=
              (hπ_int.mono_set hsub).add (hint_dx.const_mul Kp1)
            have h123 : IntegrableOn
                (fun s ↦ ‖π s‖ + Kp1 * ‖x₁ s - x₂ s‖ + Lp1 * ‖u₁.rep s - u₂.rep s‖)
                (Ioc t P.T) :=
              h12.add ((hu_diff_int.mono_set hsub).const_mul Lp1)
            rw [integral_add h123 (hint_dp.const_mul K),
              integral_add h12 ((hu_diff_int.mono_set hsub).const_mul Lp1),
              integral_add (hπ_int.mono_set hsub) (hint_dx.const_mul Kp1),
              integral_const_mul, integral_const_mul, integral_const_mul]
        _ ≤ (‖ζ‖ + L * Ax * E_all) + (‖π‖ + Kp1 * (P.T * Ax * E_all) +
              Lp1 * l1Dist P.T u₁.rep u₂.rep + K * ∫ s in t..P.T, ‖(p₁ - p₂) s‖) := by
            rw [intervalIntegral.integral_of_le ht.2]
            have h1 : Kp1 * ∫ s in Ioc t P.T, ‖x₁ s - x₂ s‖ ≤ Kp1 * (P.T * Ax * E_all) :=
              mul_le_mul_of_nonneg_left hdx_int_le (by positivity)
            have h2 : Lp1 * ∫ s in Ioc t P.T, ‖u₁.rep s - u₂.rep s‖ ≤
                Lp1 * l1Dist P.T u₁.rep u₂.rep :=
              mul_le_mul_of_nonneg_left hu_le (by positivity)
            have hdp_eq : ∫ s in Ioc t P.T, ‖p₁ s - p₂ s‖ =
                ∫ s in Ioc t P.T, ‖(p₁ - p₂) s‖ := rfl
            rw [hdp_eq] at *
            linarith [hT_diff, hπ_le, h1, h2]
        _ ≤ Ap_base * E_all + K * ∫ s in t..P.T, ‖(p₁ - p₂) s‖ := by
            dsimp only [Ap_base]
            have hπζ : ‖ζ‖ + ‖π‖ ≤ E_all := by
              dsimp only [E_all]
              linarith [norm_nonneg ξ, norm_nonneg η, l1Dist_nonneg P.T u₁.rep u₂.rep]
            have hu_all : l1Dist P.T u₁.rep u₂.rep ≤ E_all := by
              dsimp only [E_all]
              linarith [norm_nonneg ξ, norm_nonneg η, norm_nonneg π, norm_nonneg ζ]
            have h3 : Lp1 * l1Dist P.T u₁.rep u₂.rep ≤ Lp1 * E_all :=
              mul_le_mul_of_nonneg_left hu_all (by positivity)
            linarith
    intro t ht
    have h1 := le_mul_exp_of_le_add_mul_integral_backward
      ((p₁ - p₂).continuousOn hT_nn).norm hK_nn hgron t ht
    have h2 : Ap_base * E_all * Real.exp (K * (P.T - t)) ≤ Ap * E_all := by
      dsimp only [Ap, Ex]
      have hexp : Real.exp (K * (P.T - t)) ≤ Real.exp (K * P.T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hK_nn)
      have hnn : 0 ≤ Ap_base * E_all := mul_nonneg hAp_base_pos.le hE_all_nn
      calc Ap_base * E_all * Real.exp (K * (P.T - t))
          ≤ Ap_base * E_all * Real.exp (K * P.T) := mul_le_mul_of_nonneg_left hexp hnn
        _ = Ap_base * Real.exp (K * P.T) * E_all := by ring
    exact h1.trans h2
  have hdp_w11 : (p₁ - p₂).w11Norm ≤ Cp * E_all := by
    rw [W11Interval.w11Norm_def]
    have hval_le : (∫ t in Icc (0 : ℝ) P.T, ‖(p₁ - p₂) t‖) ≤ P.T * Ap * E_all := by
      calc ∫ t in Icc (0 : ℝ) P.T, ‖(p₁ - p₂) t‖
          ≤ ∫ _ in Icc (0 : ℝ) P.T, Ap * E_all := by
            refine setIntegral_mono_on ((p₁ - p₂).integrableOn_val hT_nn).norm
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc ?_
            intro t ht; exact hdp_sup t ht
        _ = P.T * Ap * E_all := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal hT_nn]; ring
    have hdx_val_le : (∫ t in Icc (0 : ℝ) P.T, ‖x₁ t - x₂ t‖) ≤ P.T * Ax * E_all := by
      calc ∫ t in Icc (0 : ℝ) P.T, ‖x₁ t - x₂ t‖
          ≤ ∫ _ in Icc (0 : ℝ) P.T, Ax * Ex_in := by
            refine setIntegral_mono_on ((x₁ - x₂).integrableOn_val hT_nn).norm
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc ?_
            intro t ht; exact hdx_sup t ht
        _ = P.T * Ax * Ex_in := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal hT_nn]; ring
        _ ≤ P.T * Ax * E_all := mul_le_mul_of_nonneg_left hEx_le_all (mul_nonneg hT_nn hAx.le)
    have hint_rhs : IntegrableOn
        (fun s ↦ ‖π s‖ + Kp1 * ‖x₁ s - x₂ s‖ + Lp1 * ‖u₁.rep s - u₂.rep s‖ +
          K * ‖p₁ s - p₂ s‖) (Icc (0 : ℝ) P.T) :=
      ((hπ_int.add (((x₁ - x₂).integrableOn_val hT_nn).norm.const_mul Kp1)).add
        (hu_diff_int.const_mul Lp1)).add (((p₁ - p₂).integrableOn_val hT_nn).norm.const_mul K)
    have hder_le : (∫ t in Icc (0 : ℝ) P.T, ‖deriv (p₁ - p₂) t‖) ≤
        (1 + P.T * Kp1 * Ax + Lp1 + P.T * K * Ap) * E_all := by
      calc ∫ t in Icc (0 : ℝ) P.T, ‖deriv (p₁ - p₂) t‖
          ≤ ∫ s in Icc (0 : ℝ) P.T,
              (‖π s‖ + Kp1 * ‖x₁ s - x₂ s‖ + Lp1 * ‖u₁.rep s - u₂.rep s‖ + K * ‖p₁ s - p₂ s‖) :=
            integral_mono_ae ((p₁ - p₂).integrableOn_deriv hT_nn).norm hint_rhs hdp_der_ae
        _ = (∫ s in Icc (0 : ℝ) P.T, ‖π s‖) + Kp1 * (∫ s in Icc (0 : ℝ) P.T, ‖x₁ s - x₂ s‖) +
              Lp1 * (∫ s in Icc (0 : ℝ) P.T, ‖u₁.rep s - u₂.rep s‖) +
              K * ∫ s in Icc (0 : ℝ) P.T, ‖p₁ s - p₂ s‖ := by
            have hdx_int_0T : IntegrableOn (fun s ↦ ‖x₁ s - x₂ s‖) (Icc (0 : ℝ) P.T) :=
              ((x₁ - x₂).integrableOn_val hT_nn).norm
            have hdp_int_0T : IntegrableOn (fun s ↦ ‖p₁ s - p₂ s‖) (Icc (0 : ℝ) P.T) :=
              ((p₁ - p₂).integrableOn_val hT_nn).norm
            have h12 : IntegrableOn (fun s ↦ ‖π s‖ + Kp1 * ‖x₁ s - x₂ s‖) (Icc (0 : ℝ) P.T) :=
              hπ_int.add (hdx_int_0T.const_mul Kp1)
            have h123 : IntegrableOn
                (fun s ↦ ‖π s‖ + Kp1 * ‖x₁ s - x₂ s‖ + Lp1 * ‖u₁.rep s - u₂.rep s‖)
                (Icc (0 : ℝ) P.T) :=
              h12.add (hu_diff_int.const_mul Lp1)
            rw [integral_add h123 (hdp_int_0T.const_mul K),
              integral_add h12 (hu_diff_int.const_mul Lp1),
              integral_add hπ_int (hdx_int_0T.const_mul Kp1),
              integral_const_mul, integral_const_mul, integral_const_mul]
        _ = ‖π‖ + Kp1 * (∫ s in Icc (0 : ℝ) P.T, ‖x₁ s - x₂ s‖) +
              Lp1 * l1Dist P.T u₁.rep u₂.rep + K * ∫ s in Icc (0 : ℝ) P.T, ‖(p₁ - p₂) s‖ := by
            rw [hπ_norm_eq, l1Dist_def]; rfl
        _ ≤ ‖π‖ + Kp1 * (P.T * Ax * E_all) + Lp1 * l1Dist P.T u₁.rep u₂.rep +
              K * (P.T * Ap * E_all) := by
            have h1 := mul_le_mul_of_nonneg_left hdx_val_le (by positivity : 0 ≤ Kp1)
            have h2 := mul_le_mul_of_nonneg_left hval_le hK_nn
            linarith
        _ ≤ (1 + P.T * Kp1 * Ax + Lp1 + P.T * K * Ap) * E_all := by
            have hπ_all : ‖π‖ ≤ E_all := by
              dsimp only [E_all]
              linarith [norm_nonneg ξ, norm_nonneg η, norm_nonneg ζ,
                l1Dist_nonneg P.T u₁.rep u₂.rep]
            have hu_all : l1Dist P.T u₁.rep u₂.rep ≤ E_all := by
              dsimp only [E_all]
              linarith [norm_nonneg ξ, norm_nonneg η, norm_nonneg π, norm_nonneg ζ]
            have h3 : Lp1 * l1Dist P.T u₁.rep u₂.rep ≤ Lp1 * E_all :=
              mul_le_mul_of_nonneg_left hu_all (by positivity)
            linarith
    dsimp only [Cp]
    linarith
  exact ⟨hdp_sup, hdp_w11⟩

/-- Pointwise switching-function difference bound from `L^∞` state and adjoint difference bounds. -/
private lemma switchingFun_diff_bound {L MB Mp Ax Ap Emax E_all : ℝ}
    (hL : 0 ≤ L) (hMB : 0 ≤ MB) (hMp : 0 ≤ Mp) (hAp : 0 ≤ Ap)
    (hLip : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ x₁ x₂,
      ‖P.a t x₁ - P.a t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖P.B t x₁ - P.B t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      |P.w t x₁ - P.w t x₂| ≤ L * ‖x₁ - x₂‖ ∧
      ‖P.s t x₁ - P.s t x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.a t) x₁ - fderiv ℝ (P.a t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.B t) x₁ - fderiv ℝ (P.B t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖gradient (P.w t) x₁ - gradient (P.w t) x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
      ‖fderiv ℝ (P.s t) x₁ - fderiv ℝ (P.s t) x₂‖ ≤ L * ‖x₁ - x₂‖)
    (x₁ p₁ x₂ p₂ : W11Interval P.T n)
    (hE_all_nn : 0 ≤ E_all) (hEall_le : E_all ≤ Emax)
    (hBx₂_bnd : ∀ s ∈ Icc (0 : ℝ) P.T, ‖P.B s (x₂ s)‖ ≤ MB)
    (hp₂_bnd : ∀ t ∈ Icc (0 : ℝ) P.T, ‖p₂ t‖ ≤ Mp)
    (hdx_t_all : ∀ t ∈ Icc (0 : ℝ) P.T, ‖x₁ t - x₂ t‖ ≤ Ax * E_all)
    (hdp_sup : ∀ t ∈ Icc (0 : ℝ) P.T, ‖p₁ t - p₂ t‖ ≤ Ap * E_all) :
    ∀ t ∈ Icc (0 : ℝ) P.T,
      ‖P.switchingFunOfPair x₁ p₁ t - P.switchingFunOfPair x₂ p₂ t‖ ≤
        (MB * Ap + L * (Ap * Emax) * Ax + L * (1 + Mp) * Ax + 1) * E_all := by
  intro t ht
  have hsplit : P.switchingFunOfPair x₁ p₁ t - P.switchingFunOfPair x₂ p₂ t =
      (P.B t (x₂ t)).adjoint (p₁ t - p₂ t) +
      (P.B t (x₁ t) - P.B t (x₂ t)).adjoint (p₁ t - p₂ t) +
      (P.B t (x₁ t) - P.B t (x₂ t)).adjoint (p₂ t) +
      (P.s t (x₁ t) - P.s t (x₂ t)) := by
    simp only [switchingFunOfPair_def, gradUHamiltonian_def, map_sub, sub_apply]
    abel
  rw [hsplit]
  have hdx_t : ‖x₁ t - x₂ t‖ ≤ Ax * E_all := hdx_t_all t ht
  have hdp_t : ‖p₁ t - p₂ t‖ ≤ Ap * E_all := hdp_sup t ht
  have hdp_max : ‖p₁ t - p₂ t‖ ≤ Ap * Emax :=
    hdp_t.trans (mul_le_mul_of_nonneg_left hEall_le hAp)
  have hBdiff : ‖(P.B t (x₁ t) - P.B t (x₂ t)).adjoint‖ ≤ L * ‖x₁ t - x₂ t‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact (hLip t ht (x₁ t) (x₂ t)).2.1
  have h1 : ‖(P.B t (x₂ t)).adjoint (p₁ t - p₂ t)‖ ≤ MB * Ap * E_all := by
    calc _ ≤ ‖(P.B t (x₂ t)).adjoint‖ * ‖p₁ t - p₂ t‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖P.B t (x₂ t)‖ * ‖p₁ t - p₂ t‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ MB * (Ap * E_all) := mul_le_mul (hBx₂_bnd t ht) hdp_t (norm_nonneg _) hMB
      _ = MB * Ap * E_all := (mul_assoc _ _ _).symm
  have h2 : ‖(P.B t (x₁ t) - P.B t (x₂ t)).adjoint (p₁ t - p₂ t)‖ ≤
      L * (Ap * Emax) * Ax * E_all := by
    have hEmax_nn : 0 ≤ Emax := hE_all_nn.trans hEall_le
    calc _ ≤ ‖(P.B t (x₁ t) - P.B t (x₂ t)).adjoint‖ * ‖p₁ t - p₂ t‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖x₁ t - x₂ t‖) * (Ap * Emax) :=
          mul_le_mul hBdiff hdp_max (norm_nonneg _) (by positivity)
      _ ≤ (L * (Ax * E_all)) * (Ap * Emax) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdx_t hL) (mul_nonneg hAp hEmax_nn)
      _ = L * (Ap * Emax) * Ax * E_all := by ring
  have h3 : ‖(P.B t (x₁ t) - P.B t (x₂ t)).adjoint (p₂ t)‖ ≤ L * Mp * Ax * E_all := by
    calc _ ≤ ‖(P.B t (x₁ t) - P.B t (x₂ t)).adjoint‖ * ‖p₂ t‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖x₁ t - x₂ t‖) * Mp :=
          mul_le_mul hBdiff (hp₂_bnd t ht) (norm_nonneg _) (by positivity)
      _ ≤ (L * (Ax * E_all)) * Mp :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdx_t hL) hMp
      _ = L * Mp * Ax * E_all := by ring
  have h4 : ‖P.s t (x₁ t) - P.s t (x₂ t)‖ ≤ L * Ax * E_all := by
    calc ‖P.s t (x₁ t) - P.s t (x₂ t)‖ ≤ L * ‖x₁ t - x₂ t‖ := (hLip t ht (x₁ t) (x₂ t)).2.2.2.1
      _ ≤ L * (Ax * E_all) := mul_le_mul_of_nonneg_left hdx_t hL
      _ = L * Ax * E_all := (mul_assoc _ _ _).symm
  have htot := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)
  nlinarith [hE_all_nn]

/-- **Uniform Grönwall stability estimates for perturbed vs. exact state-adjoint solutions**:
given a problem satisfying Assumption 1 and a total error budget `Emax ≥ 0`, there exist constants
`Cx, Cp, Cσ > 0` (independent of `y` and `z`) such that for any perturbed pair `(x₁, p₁, u₁)` with
residuals `(ξ, η, π, ζ)` and any exact state-adjoint solution `(x₂, p₂)` for `u₂ ∈ 𝒰` satisfying
`‖ξ‖ + ‖η‖ + ‖π‖ + ‖ζ‖ + ‖u₁ - u₂‖₁ ≤ Emax`:
1. `‖x₁ - x₂‖_{1,1} ≤ Cx * (‖ξ‖₁ + ‖η‖ + ‖u₁ - u₂‖₁)`,
2. `‖p₁ - p₂‖_{1,1} ≤ Cp * (‖ξ‖₁ + ‖η‖ + ‖π‖₁ + ‖ζ‖ + ‖u₁ - u₂‖₁)`,
3. `∀ t ∈ [0, T], ‖σ(x₁, p₁)(t) - σ(x₂, p₂)(t)‖ ≤ Cσ * (‖ξ‖₁ + ‖η‖ + ‖π‖₁ + ‖ζ‖ + ‖u₁ - u₂‖₁)`. -/
theorem exists_state_adjoint_gronwall_bounds (hA1 : P.SatisfiesAssumption1)
    {Emax : ℝ} (hEmax : 0 ≤ Emax) :
    ∃ Cx > (0 : ℝ), ∃ Cp > (0 : ℝ), ∃ Cσ > (0 : ℝ),
      ∀ {Z : Set ℝ}
        (x₁ p₁ : W11Interval P.T n) (u₁ : AdmissibleControl P.T P.U Z)
        (ξ : Lp (EuclideanSpace ℝ (Fin n)) 1 (volume.restrict (Icc (0 : ℝ) P.T)))
        (η : EuclideanSpace ℝ (Fin n))
        (π : Lp (EuclideanSpace ℝ (Fin n)) 1 (volume.restrict (Icc (0 : ℝ) P.T)))
        (ζ : EuclideanSpace ℝ (Fin n))
        (x₂ p₂ : W11Interval P.T n) (u₂ : AdmissibleControl P.T P.U Z),
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
          ξ t = -deriv x₁ t + P.dynamics t (x₁ t) (u₁.rep t)) →
        η = x₁ 0 - P.x0 →
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) P.T),
          π t = deriv p₁ t + P.gradXHamiltonian t (x₁ t) (u₁.rep t) (p₁ t)) →
        ζ = p₁ P.T - P.gradL (x₁ P.T) →
        P.IsStateAdjointSolution u₂ x₂ p₂ →
        ‖ξ‖ + ‖η‖ + ‖π‖ + ‖ζ‖ + l1Dist P.T u₁.rep u₂.rep ≤ Emax →
        (x₁ - x₂).w11Norm ≤ Cx * (‖ξ‖ + ‖η‖ + l1Dist P.T u₁.rep u₂.rep) ∧
        (p₁ - p₂).w11Norm ≤ Cp * (‖ξ‖ + ‖η‖ + ‖π‖ + ‖ζ‖ + l1Dist P.T u₁.rep u₂.rep) ∧
        (∀ t ∈ Icc (0 : ℝ) P.T,
          ‖P.switchingFunOfPair x₁ p₁ t - P.switchingFunOfPair x₂ p₂ t‖ ≤
            Cσ * (‖ξ‖ + ‖η‖ + ‖π‖ + ‖ζ‖ + l1Dist P.T u₁.rep u₂.rep)) := by
  obtain ⟨R₀, hR₀⟩ :=
    hA1.polytope_U.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hU_bnd : ∀ u ∈ P.U, ‖u‖ ≤ R := fun u hu ↦ by
    have : ‖u‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hu
    exact this.trans (le_max_left R₀ 0)
  obtain ⟨L, hL, M, hM, _, _, _, _, hBnd0, hDiff, _, hLip, hLipL⟩ := hA1.lip_exists
  have hT_nn : 0 ≤ P.T := P.hT.le
  let K : ℝ := L * (1 + R)
  have hK_nn : 0 ≤ K := by positivity
  let Mx : ℝ := (‖P.x0‖ + P.T * (M * (1 + R))) * Real.exp (K * P.T)
  have hMx_nn : 0 ≤ Mx := by positivity
  let Mp : ℝ := (‖P.gradL 0‖ + L * Mx + P.T * K) * Real.exp (K * P.T)
  have hMp_nn : 0 ≤ Mp := by positivity
  let MB : ℝ := M + L * Mx
  have hMB_nn : 0 ≤ MB := by positivity
  let Ex : ℝ := Real.exp (K * P.T)
  have hEx_pos : 0 < Ex := Real.exp_pos _
  let Ax : ℝ := max 1 MB * Ex
  have hAx_pos : 0 < Ax := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 MB)) hEx_pos
  let Cx : ℝ := P.T * Ax + (1 + K * P.T * Ax + MB)
  have hCx_pos : 0 < Cx := by
    have : 0 ≤ P.T * Ax := mul_nonneg hT_nn hAx_pos.le
    have : 0 ≤ K * P.T * Ax := by positivity
    linarith
  let Kp1 : ℝ := K * (1 + Mp)
  let Lp1 : ℝ := L * (1 + Mp)
  let Ap_base : ℝ := 1 + L * Ax + P.T * Kp1 * Ax + Lp1
  have hAp_base_pos : 0 < Ap_base := by
    have : 0 ≤ L * Ax := mul_nonneg hL hAx_pos.le
    have : 0 ≤ P.T * Kp1 * Ax := by positivity
    have : 0 ≤ Lp1 := by positivity
    linarith
  let Ap : ℝ := Ap_base * Ex
  have hAp_pos : 0 < Ap := mul_pos hAp_base_pos hEx_pos
  let Cp : ℝ := P.T * Ap + (1 + P.T * Kp1 * Ax + Lp1 + P.T * K * Ap)
  have hCp_pos : 0 < Cp := by
    have : 0 ≤ P.T * Ap := mul_nonneg hT_nn hAp_pos.le
    have : 0 ≤ P.T * Kp1 * Ax := by positivity
    have : 0 ≤ Lp1 := by positivity
    have : 0 ≤ P.T * K * Ap := by positivity
    linarith
  let Cσ : ℝ := MB * Ap + L * (Ap * Emax) * Ax + L * (1 + Mp) * Ax + 1
  have hCσ_pos : 0 < Cσ := by
    have h1 : 0 ≤ MB * Ap := mul_nonneg hMB_nn hAp_pos.le
    have h2 : 0 ≤ L * (Ap * Emax) * Ax := by positivity
    have h3 : 0 ≤ L * (1 + Mp) * Ax := by positivity
    linarith
  refine ⟨Cx, hCx_pos, Cp, hCp_pos, Cσ, hCσ_pos, ?_⟩
  intro Z x₁ p₁ u₁ ξ η π ζ x₂ p₂ u₂ hξ hη hπ hζ ⟨hx₂_ode, hx₂_0, hp₂_ode, hp₂_T⟩ hEall_le
  have hu_diff_int : IntegrableOn (fun t ↦ ‖u₁.rep t - u₂.rep t‖) (Icc (0 : ℝ) P.T) := by
    refine (integrableOn_const (C := 2 * R) (hs := measure_Icc_lt_top.ne)).mono'
      (u₁.aestronglyMeasurable_rep.sub u₂.aestronglyMeasurable_rep).norm ?_
    filter_upwards [u₁.ae_mem_rep, u₂.ae_mem_rep] with t h1 h2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖u₁.rep t - u₂.rep t‖ ≤ ‖u₁.rep t‖ + ‖u₂.rep t‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (hU_bnd _ h1) (hU_bnd _ h2)
      _ = 2 * R := by ring
  have hx₂_bnd : ∀ t ∈ Icc (0 : ℝ) P.T, ‖x₂ t‖ ≤ Mx :=
    P.exactState_norm_le hL hM hR_nn hU_bnd hBnd0 hLip hx₂_ode hx₂_0
  have hp₂_bnd : ∀ t ∈ Icc (0 : ℝ) P.T, ‖p₂ t‖ ≤ Mp :=
    P.exactAdjoint_norm_le hL hR_nn hMx_nn hU_bnd hDiff hLip hLipL hx₂_bnd hp₂_ode hp₂_T
  have hBx₂_bnd : ∀ s ∈ Icc (0 : ℝ) P.T, ‖P.B s (x₂ s)‖ ≤ MB := fun s hs ↦ by
    calc ‖P.B s (x₂ s)‖ = ‖P.B s 0 + (P.B s (x₂ s) - P.B s 0)‖ := by abel_nf
      _ ≤ ‖P.B s 0‖ + ‖P.B s (x₂ s) - P.B s 0‖ := norm_add_le _ _
      _ ≤ M + L * ‖x₂ s - 0‖ := add_le_add (hBnd0 s hs).2.1 (hLip s hs (x₂ s) 0).2.1
      _ = M + L * ‖x₂ s‖ := by rw [sub_zero]
      _ ≤ MB := add_le_add_right (mul_le_mul_of_nonneg_left (hx₂_bnd s hs) hL) M
  obtain ⟨hdx_sup, hdx_w11⟩ := P.state_diff_gronwall_bound hL hMB_nn hU_bnd hLip
    x₁ u₁ ξ η x₂ u₂ hBx₂_bnd hξ hη hx₂_ode hx₂_0 hu_diff_int
  obtain ⟨hdp_sup, hdp_w11⟩ := P.adjoint_diff_gronwall_bound hL hR_nn hMp_nn hAx_pos hU_bnd
    hDiff hLip hLipL x₁ p₁ u₁ ξ η π ζ x₂ p₂ u₂ hdx_sup hp₂_bnd hπ hζ hp₂_ode hp₂_T hu_diff_int
  have hEx_le_all : ‖ξ‖ + ‖η‖ + l1Dist P.T u₁.rep u₂.rep ≤
      ‖ξ‖ + ‖η‖ + ‖π‖ + ‖ζ‖ + l1Dist P.T u₁.rep u₂.rep := by
    linarith [norm_nonneg π, norm_nonneg ζ]
  have hE_all_nn : 0 ≤ ‖ξ‖ + ‖η‖ + ‖π‖ + ‖ζ‖ + l1Dist P.T u₁.rep u₂.rep := by
    linarith [norm_nonneg ξ, norm_nonneg η, norm_nonneg π, norm_nonneg ζ,
      l1Dist_nonneg P.T u₁.rep u₂.rep]
  have hdx_t_all : ∀ t ∈ Icc (0 : ℝ) P.T,
      ‖x₁ t - x₂ t‖ ≤ Ax * (‖ξ‖ + ‖η‖ + ‖π‖ + ‖ζ‖ + l1Dist P.T u₁.rep u₂.rep) := fun t ht ↦
    (hdx_sup t ht).trans (mul_le_mul_of_nonneg_left hEx_le_all hAx_pos.le)
  have hσ_bnd := P.switchingFun_diff_bound hL hMB_nn hMp_nn hAp_pos.le hLip
    x₁ p₁ x₂ p₂ hE_all_nn hEall_le hBx₂_bnd hp₂_bnd hdx_t_all hdp_sup
  exact ⟨hdx_w11, hdp_w11, hσ_bnd⟩

end AffineControlProblem

end Papers.arxiv_2511_14459
