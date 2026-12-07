module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Kimball Johnston, Thomas Laurent,
   Justin Le, Sébastien Motsch, "Generative diffusion models from a PDE perspective",
   arXiv:2501.17054, https://arxiv.org/abs/2501.17054. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ReversibleDiffusion.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Forward and Reverse Diffusion PDE Operators and Time-Reversal Identities

Formalization in Lean 4 under standard Lean axioms of the forward and reverse differential
operators, logarithmic transport identities, the Fokker--Planck product rule, and the PDE
time-reversal preservation laws on `EuclideanSpace ℝ (Fin d)` from
`reverse_diff.tex` (`arXiv:2501.17054`).

## Scope

This module covers the PDE operator layer on $\mathbb{R}^d$:
1. The forward Ornstein--Uhlenbeck generator `ouGenerator` and its formal $L^2$-adjoint
   Fokker--Planck operator `ouFokkerPlanckOp` (with coordinate expansion, linearity, and
   `ouFokkerPlanckOp_mul`).
2. The reverse-time generator `reverseGenerator`, stable reverse Fokker--Planck operator
   `reverseFokkerPlanckOp`, deterministic probability-flow transport operator
   `reverseTransportOp`, and Brownian reverse Fokker--Planck operator
   `brownianReverseFokkerPlanckOp`.
3. Logarithmic diffusion-to-transport identities for smooth strictly positive densities and
   time-reversal PDE preservation along $q(x, s) = \rho(x, T_* - s)$.
4. Equilibrium verification and non-autonomous non-equilibrium criterion on the canonical
   normalized $d$-dimensional standard Gaussian density
   `TauCeti.Probability.multivariateGaussianPDFReal 0 1`.

## Main declarations

* `Papers.arxiv_2501_17054.ouGenerator`,
  `Papers.arxiv_2501_17054.ouFokkerPlanckOp`,
  `Papers.arxiv_2501_17054.ouFokkerPlanckOp_eq`,
  `Papers.arxiv_2501_17054.ouFokkerPlanckOp_add`,
  `Papers.arxiv_2501_17054.ouFokkerPlanckOp_smul`,
  `Papers.arxiv_2501_17054.ouFokkerPlanckOp_const_mul`.
* `Papers.arxiv_2501_17054.reverseGenerator`,
  `Papers.arxiv_2501_17054.reverseFokkerPlanckOp`,
  `Papers.arxiv_2501_17054.reverseTransportOp`,
  `Papers.arxiv_2501_17054.brownianReverseFokkerPlanckOp`.
* `Papers.arxiv_2501_17054.eucGrad_log`,
  `Papers.arxiv_2501_17054.smul_eucGrad_log`,
  `Papers.arxiv_2501_17054.eucLaplacian_eq_eucDiv_smul_eucGrad_log`,
  `Papers.arxiv_2501_17054.eucLaplacian_eq_two_mul_eucDiv_log_sub`,
  `Papers.arxiv_2501_17054.neg_eucLaplacian_timeReversal_eq`,
  `Papers.arxiv_2501_17054.ouFokkerPlanckOp_mul`.
* `Papers.arxiv_2501_17054.hasDerivAt_timeReversal_eq_neg_ouFokkerPlanckOp`,
  `Papers.arxiv_2501_17054.hasDerivAt_timeReversal_eq_reverseFokkerPlanckOp`,
  `Papers.arxiv_2501_17054.hasDerivAt_timeReversal_eq_reverseTransportOp`,
  `Papers.arxiv_2501_17054.hasDerivAt_timeReversal_eq_brownianReverseFokkerPlanckOp`.
* `Papers.arxiv_2501_17054.ouFokkerPlanckOp_multivariateGaussianPDFReal_zero_one`,
  `Papers.arxiv_2501_17054.reverseFokkerPlanckOp_multivariateGaussianPDFReal_zero_one`,
  `Papers.arxiv_2501_17054.reverseTransportOp_multivariateGaussianPDFReal_zero_one`,
  and the non-equilibrium criterion for `multivariateGaussianPDFReal 0 1`.

## Source correspondence

`reverse_diff.tex`:
* Section 2.1 (PDE approach to reverse diffusion):
  * Eq. (2.1): `ouFokkerPlanckOp`,
    `ouFokkerPlanckOp_multivariateGaussianPDFReal_zero_one`.
  * Eq. (2.2) & Eq. (2.3):
    `hasDerivAt_timeReversal_eq_neg_ouFokkerPlanckOp`.
  * Eq. (2.4): `eucLaplacian_eq_eucDiv_smul_eucGrad_log`.
  * Eq. (2.5): `eucLaplacian_eq_two_mul_eucDiv_log_sub`.
  * Eq. (2.6): `neg_eucLaplacian_timeReversal_eq`.
  * Eq. (2.7) & Figure 3 caption: `reverseFokkerPlanckOp`,
    `hasDerivAt_timeReversal_eq_reverseFokkerPlanckOp`,
    `reverseFokkerPlanckOp_multivariateGaussianPDFReal_zero_one_ne_of_eucLaplacian_log_ne`.
  * Eq. (2.8): `reverseTransportOp`,
    `hasDerivAt_timeReversal_eq_reverseTransportOp`.
  * Eq. (2.9): `brownianReverseFokkerPlanckOp`,
    `hasDerivAt_timeReversal_eq_brownianReverseFokkerPlanckOp`.
* Section 2.2 (SDE generator and adjoint formulation):
  * Eq. (2.13): `ouGenerator`.
  * Eq. (2.16) (Remark 1): `ouFokkerPlanckOp`, `ouFokkerPlanckOp_eq`.
  * Lemma 2.2 (Eq. (2.32)): `ouFokkerPlanckOp_mul`.
  * Eq. (2.35): `reverseGenerator`.
  * Eq. (2.36) & Eq. (2.37): `reverseFokkerPlanckOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter ProbabilityTheory Set TauCeti.Probability Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2501_17054

/-! ### 1. Differential Calculus Helpers -/

section Helpers

variable {d : ℕ}

private lemma eucPartial_const_mul_uncond (i : Fin d) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucPartial i (fun y ↦ c * f y) x = c * eucPartial i f x := by
  by_cases hc : c = 0
  · subst hc
    simp [eucPartial_apply]
  · have hiff : DifferentiableAt ℝ (fun y ↦ c * f y) x ↔ DifferentiableAt ℝ f x :=
      ⟨fun h ↦ by simpa [hc] using h.const_mul c⁻¹, fun h ↦ h.const_mul c⟩
    by_cases hf : DifferentiableAt ℝ f x
    · have hfun : (fun y ↦ c * f y) = c • f := by ext y; simp [smul_eq_mul]
      simp only [eucPartial_apply]
      rw [hfun, (hf.hasFDerivAt.const_smul c).fderiv]
      simp [smul_eq_mul]
    · have hnf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := fun h ↦ hf (hiff.mp h)
      simp [eucPartial_apply, fderiv_zero_of_not_differentiableAt hf,
        fderiv_zero_of_not_differentiableAt hnf]

private lemma eucHessian_const_mul_uncond (i j : Fin d) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (fun y ↦ c * f y) x = c * eucHessian i j f x := by
  have hpj : eucPartial j (fun y ↦ c * f y) = fun y ↦ c * eucPartial j f y := by
    ext y; exact eucPartial_const_mul_uncond j c f y
  rw [eucHessian_apply, hpj, eucPartial_const_mul_uncond i c (eucPartial j f) x,
    ← eucHessian_apply]

private lemma eucLaplacian_const_mul_uncond (c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ c * f y) x = c * eucLaplacian f x := by
  rw [eucLaplacian_apply, eucLaplacian_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ eucHessian_const_mul_uncond i i c f x

private lemma eucDiv_const_smul_uncond (c : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    eucDiv (fun y ↦ c • F y) x = c * eucDiv F x := by
  rw [eucDiv_apply, eucDiv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [PiLp.smul_apply, smul_eq_mul] using eucPartial_const_mul_uncond i c (fun y ↦ F y i) x

private lemma eucDiv_add {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ F y i) x)
    (hG : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ G y i) x) :
    eucDiv (fun y ↦ F y + G y) x = eucDiv F x + eucDiv G x := by
  rw [eucDiv_apply, eucDiv_apply, eucDiv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [PiLp.add_apply] using eucPartial_add i (hF i) (hG i)

private lemma eucHessian_add_euc {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucHessian i j (fun y ↦ u y + v y) x = eucHessian i j u x + eucHessian i j v x := by
  have hpj : eucPartial j (fun y ↦ u y + v y) = fun y ↦ eucPartial j u y + eucPartial j v y := by
    ext y
    exact eucPartial_add j ((hu.contDiffAt (x := y)).differentiableAt (by norm_num))
      ((hv.contDiffAt (x := y)).differentiableAt (by norm_num))
  rw [eucHessian_apply, hpj, eucPartial_add i
    (((contDiff_one_eucPartial hu j).contDiffAt (x := x)).differentiableAt one_ne_zero)
    (((contDiff_one_eucPartial hv j).contDiffAt (x := x)).differentiableAt one_ne_zero),
    ← eucHessian_apply, ← eucHessian_apply]

private lemma eucLaplacian_add_euc {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ u y + v y) x = eucLaplacian u x + eucLaplacian v x := by
  rw [eucLaplacian_apply, eucLaplacian_apply, eucLaplacian_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ eucHessian_add_euc hu hv i i x

private lemma differentiableAt_coord (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) =
      innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
    ext y
    simp [real_inner_comm, EuclideanSpace.inner_single_right]
  rw [heq]
  exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).differentiableAt

private lemma eucPartial_coord (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eucPartial i (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x = 1 := by
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) =
      innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
    ext y
    simp [real_inner_comm, EuclideanSpace.inner_single_right]
  rw [eucPartial_apply, heq, ContinuousLinearMap.fderiv]
  simp

private lemma eucDiv_id (x : EuclideanSpace ℝ (Fin d)) :
    eucDiv (fun y : EuclideanSpace ℝ (Fin d) ↦ y) x = (d : ℝ) := by
  rw [eucDiv_apply]
  have hsum : ∑ i : Fin d, eucPartial i (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x =
      ∑ _i : Fin d, (1 : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ eucPartial_coord i x
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

private lemma eucGrad_add_euc {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    eucGrad (fun y ↦ u y + v y) x = eucGrad u x + eucGrad v x := by
  apply ext_inner_right ℝ; intro w
  rw [inner_eucGrad, (hu.hasFDerivAt.fun_add hv.hasFDerivAt).fderiv, add_apply,
    inner_add_left, inner_eucGrad, inner_eucGrad]

private lemma eucGrad_const_mul_euc {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    eucGrad (fun y ↦ c * u y) x = c • eucGrad u x := by
  have hfun : (fun y ↦ c * u y) = c • u := by ext y; simp [smul_eq_mul]
  apply ext_inner_right ℝ; intro w
  rw [inner_eucGrad, hfun, (hu.hasFDerivAt.const_smul c).fderiv, smul_apply,
    smul_eq_mul, inner_smul_left, RCLike.conj_to_real, inner_eucGrad]

end Helpers

/-! ### 2. Forward and Reverse Diffusion Differential Operators -/

section Operators

variable {d : ℕ}

/-- Infinitesimal generator of the forward Ornstein--Uhlenbeck process on $\mathbb{R}^d$,
$L[\varphi](x) = -\langle x, \nabla \varphi(x) \rangle + \Delta \varphi(x)$. -/
def ouGenerator (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -⟪x, eucGrad φ x⟫ + eucLaplacian φ x

/-- Definitional unfolding of `ouGenerator`. -/
theorem ouGenerator_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ouGenerator φ = fun x ↦ -⟪x, eucGrad φ x⟫ + eucLaplacian φ x := by
  unfold ouGenerator; rfl

/-- Pointwise evaluation of `ouGenerator`. -/
@[simp, grind =]
theorem ouGenerator_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ouGenerator φ x = -⟪x, eucGrad φ x⟫ + eucLaplacian φ x := by
  unfold ouGenerator; rfl

/-- Constant functions belong to the kernel of `ouGenerator`. -/
theorem ouGenerator_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ouGenerator (fun _ ↦ c) x = 0 := by
  simp [ouGenerator_apply]

/-- Additivity of `ouGenerator` on $C^2$ test functions. -/
theorem ouGenerator_add {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (x : EuclideanSpace ℝ (Fin d)) :
    ouGenerator (fun y ↦ φ y + ψ y) x = ouGenerator φ x + ouGenerator ψ x := by
  rw [ouGenerator_apply, ouGenerator_apply, ouGenerator_apply,
    eucGrad_add_euc ((hφ.contDiffAt (x := x)).differentiableAt (by norm_num))
      ((hψ.contDiffAt (x := x)).differentiableAt (by norm_num)),
    eucLaplacian_add_euc hφ hψ x, inner_add_right]
  ring

/-- Scalar-multiplication homogeneity of `ouGenerator` on $C^2$ test functions. -/
theorem ouGenerator_const_mul (c : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (x : EuclideanSpace ℝ (Fin d)) :
    ouGenerator (fun y ↦ c * φ y) x = c * ouGenerator φ x := by
  rw [ouGenerator_apply, ouGenerator_apply,
    eucGrad_const_mul_euc c ((hφ.contDiffAt (x := x)).differentiableAt (by norm_num)),
    eucLaplacian_const_mul_uncond c φ x, inner_smul_right]
  ring

/-- Formal $L^2$-adjoint Fokker--Planck operator of the forward Ornstein--Uhlenbeck process,
$L^*[\varphi](x) = \mathrm{div}(x \varphi(x)) + \Delta \varphi(x)$. -/
def ouFokkerPlanckOp (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  eucDiv (fun y ↦ φ y • y) x + eucLaplacian φ x

/-- Definitional unfolding of `ouFokkerPlanckOp`. -/
theorem ouFokkerPlanckOp_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ouFokkerPlanckOp φ = fun x ↦ eucDiv (fun y ↦ φ y • y) x + eucLaplacian φ x := by
  unfold ouFokkerPlanckOp; rfl

/-- Pointwise evaluation of `ouFokkerPlanckOp`. -/
@[simp, grind =]
theorem ouFokkerPlanckOp_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ouFokkerPlanckOp φ x = eucDiv (fun y ↦ φ y • y) x + eucLaplacian φ x := by
  unfold ouFokkerPlanckOp; rfl

/-- Expanded product-rule representation of `ouFokkerPlanckOp` at a differentiable point:
$L^*[\varphi](x) = d\,\varphi(x) + \langle \nabla \varphi(x), x \rangle + \Delta \varphi(x)$. -/
theorem ouFokkerPlanckOp_eq {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) :
    ouFokkerPlanckOp φ x = (d : ℝ) * φ x + ⟪eucGrad φ x, x⟫ + eucLaplacian φ x := by
  rw [ouFokkerPlanckOp_apply, eucDiv_smul hφ (fun i ↦ differentiableAt_coord i x), eucDiv_id x]
  ring

/-- Additivity of `ouFokkerPlanckOp` on $C^2$ functions. -/
theorem ouFokkerPlanckOp_add {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (x : EuclideanSpace ℝ (Fin d)) :
    ouFokkerPlanckOp (fun y ↦ φ y + ψ y) x =
      ouFokkerPlanckOp φ x + ouFokkerPlanckOp ψ x := by
  have hdiff_mul : ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 2 u →
      ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (u y • y) i) x := fun {u} hu i ↦ by
    have hdu : DifferentiableAt ℝ u x := (hu.contDiffAt (x := x)).differentiableAt (by norm_num)
    simpa [PiLp.smul_apply, smul_eq_mul] using hdu.fun_mul (differentiableAt_coord i x)
  have hsum : (fun y ↦ (φ y + ψ y) • y) = fun y ↦ φ y • y + ψ y • y := by
    funext y; exact add_smul (φ y) (ψ y) y
  rw [ouFokkerPlanckOp_apply, hsum, eucDiv_add (hdiff_mul hφ) (hdiff_mul hψ),
    eucLaplacian_add_euc hφ hψ x, ouFokkerPlanckOp_apply, ouFokkerPlanckOp_apply]
  ring

/-- Scalar-multiplication homogeneity of `ouFokkerPlanckOp` under pointwise scalar action. -/
theorem ouFokkerPlanckOp_smul (c : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ouFokkerPlanckOp (c • φ) x = c • ouFokkerPlanckOp φ x := by
  have hvec : (fun y ↦ (c • φ) y • y) = fun y ↦ c • (φ y • y) := by
    funext y; simp [Pi.smul_apply, smul_eq_mul, mul_smul]
  rw [ouFokkerPlanckOp_apply, hvec, eucDiv_const_smul_uncond c (fun y ↦ φ y • y) x]
  have hfun : (c • φ) = fun y ↦ c * φ y := by ext y; simp [smul_eq_mul]
  rw [hfun, eucLaplacian_const_mul_uncond c φ x, ouFokkerPlanckOp_apply, smul_eq_mul]
  ring

/-- Scalar-multiplication homogeneity of `ouFokkerPlanckOp`. -/
theorem ouFokkerPlanckOp_const_mul (c : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ouFokkerPlanckOp (fun y ↦ c * φ y) x = c * ouFokkerPlanckOp φ x := by
  have h : (fun y ↦ c * φ y) = c • φ := by ext y; simp [smul_eq_mul]
  rw [h, ouFokkerPlanckOp_smul, smul_eq_mul]

/-- Time-dependent generator of the reverse-time Ornstein--Uhlenbeck process,
$R[\varphi, s](x) = \langle x + 2\nabla\log \rho(x, T_* - s), \nabla\varphi(x) \rangle +
\Delta\varphi(x)$. -/
def reverseGenerator (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T_star : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪x + (2 : ℝ) • eucGrad (fun y ↦ Real.log (ρ y (T_star - s))) x, eucGrad φ x⟫ +
    eucLaplacian φ x

/-- Definitional unfolding of `reverseGenerator`. -/
theorem reverseGenerator_def (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T_star : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    reverseGenerator ρ T_star φ s = fun x ↦
      ⟪x + (2 : ℝ) • eucGrad (fun y ↦ Real.log (ρ y (T_star - s))) x, eucGrad φ x⟫ +
        eucLaplacian φ x := by
  unfold reverseGenerator; rfl

/-- Pointwise evaluation of `reverseGenerator`. -/
@[simp, grind =]
theorem reverseGenerator_apply (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T_star : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    reverseGenerator ρ T_star φ s x =
      ⟪x + (2 : ℝ) • eucGrad (fun y ↦ Real.log (ρ y (T_star - s))) x, eucGrad φ x⟫ +
        eucLaplacian φ x := by
  unfold reverseGenerator; rfl

/-- Constant functions belong to the kernel of `reverseGenerator`. -/
theorem reverseGenerator_const (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T_star : ℝ)
    (c s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    reverseGenerator ρ T_star (fun _ ↦ c) s x = 0 := by
  simp [reverseGenerator_apply]

/-- Stable reverse Fokker--Planck operator along reference forward density $\rho$:
$R^*[q, s](x) = \mathrm{div}((-x - 2\nabla\log \rho(\cdot, T_* - s))\,q)(x) + \Delta q(x)$. -/
def reverseFokkerPlanckOp (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T_star : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  eucDiv (fun y ↦ q y • (-y - (2 : ℝ) • eucGrad (fun z ↦ Real.log (ρ z (T_star - s))) y)) x +
    eucLaplacian q x

/-- Definitional unfolding of `reverseFokkerPlanckOp`. -/
theorem reverseFokkerPlanckOp_def (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T_star : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    reverseFokkerPlanckOp ρ T_star q s = fun x ↦
      eucDiv (fun y ↦ q y • (-y - (2 : ℝ) • eucGrad (fun z ↦ Real.log (ρ z (T_star - s))) y)) x +
        eucLaplacian q x := by
  unfold reverseFokkerPlanckOp; rfl

/-- Pointwise evaluation of `reverseFokkerPlanckOp`. -/
@[simp, grind =]
theorem reverseFokkerPlanckOp_apply (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T_star : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    reverseFokkerPlanckOp ρ T_star q s x =
      eucDiv (fun y ↦ q y • (-y - (2 : ℝ) • eucGrad (fun z ↦ Real.log (ρ z (T_star - s))) y)) x +
        eucLaplacian q x := by
  unfold reverseFokkerPlanckOp; rfl

/-- Deterministic probability-flow reverse transport operator:
$\mathrm{div}((-x - \nabla\log \rho(\cdot, T_* - s))\,q)(x)$. -/
def reverseTransportOp (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T_star : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  eucDiv (fun y ↦ q y • (-y - eucGrad (fun z ↦ Real.log (ρ z (T_star - s))) y)) x

/-- Definitional unfolding of `reverseTransportOp`. -/
theorem reverseTransportOp_def (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T_star : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    reverseTransportOp ρ T_star q s = fun x ↦
      eucDiv (fun y ↦ q y • (-y - eucGrad (fun z ↦ Real.log (ρ z (T_star - s))) y)) x := by
  unfold reverseTransportOp; rfl

/-- Pointwise evaluation of `reverseTransportOp`. -/
@[simp, grind =]
theorem reverseTransportOp_apply (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T_star : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    reverseTransportOp ρ T_star q s x =
      eucDiv (fun y ↦ q y • (-y - eucGrad (fun z ↦ Real.log (ρ z (T_star - s))) y)) x := by
  unfold reverseTransportOp; rfl

/-- Reverse Fokker--Planck operator associated with pure Brownian forward diffusion
$\partial_t \rho = \Delta \rho$:
$\mathrm{div}(-2\nabla\log \rho(\cdot, T_* - s)\,q)(x) + \Delta q(x)$. -/
def brownianReverseFokkerPlanckOp (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T_star : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  eucDiv (fun y ↦ q y • (-(2 : ℝ) • eucGrad (fun z ↦ Real.log (ρ z (T_star - s))) y)) x +
    eucLaplacian q x

/-- Definitional unfolding of `brownianReverseFokkerPlanckOp`. -/
theorem brownianReverseFokkerPlanckOp_def (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T_star : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    brownianReverseFokkerPlanckOp ρ T_star q s = fun x ↦
      eucDiv (fun y ↦ q y • (-(2 : ℝ) • eucGrad (fun z ↦ Real.log (ρ z (T_star - s))) y)) x +
        eucLaplacian q x := by
  unfold brownianReverseFokkerPlanckOp; rfl

/-- Pointwise evaluation of `brownianReverseFokkerPlanckOp`. -/
@[simp, grind =]
theorem brownianReverseFokkerPlanckOp_apply (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T_star : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    brownianReverseFokkerPlanckOp ρ T_star q s x =
      eucDiv (fun y ↦ q y • (-(2 : ℝ) • eucGrad (fun z ↦ Real.log (ρ z (T_star - s))) y)) x +
        eucLaplacian q x := by
  unfold brownianReverseFokkerPlanckOp; rfl

end Operators

/-! ### 3. Logarithmic Identities and Fokker--Planck Product Rule -/

section Identities

variable {d : ℕ}

/-- Score-density identity $\nabla \log \varphi(y) = \varphi(y)^{-1} \nabla \varphi(y)$
for differentiable positive $\varphi$. -/
theorem eucGrad_log {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ y) (hpos : 0 < φ y) :
    eucGrad (fun z ↦ Real.log (φ z)) y = (φ y)⁻¹ • eucGrad φ y := by
  rw [eucGrad_comp_scalar (Real.differentiableAt_log hpos.ne') hφ, Real.deriv_log]

/-- Transport form of the gradient $\varphi(y) \nabla \log \varphi(y) = \nabla \varphi(y)$
for differentiable positive $\varphi$. -/
theorem smul_eucGrad_log {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ y) (hpos : 0 < φ y) :
    φ y • eucGrad (fun z ↦ Real.log (φ z)) y = eucGrad φ y := by
  rw [eucGrad_log hφ hpos, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Nonlinear transport rewriting of the Laplacian:
$\Delta \varphi(x) = \mathrm{div}(\varphi \nabla \log \varphi)(x)$ for $C^2$ positive $\varphi$. -/
theorem eucLaplacian_eq_eucDiv_smul_eucGrad_log
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ) (hpos : ∀ y, 0 < φ y)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian φ x = eucDiv (fun y ↦ φ y • eucGrad (fun z ↦ Real.log (φ z)) y) x := by
  have hvec : (fun y ↦ φ y • eucGrad (fun z ↦ Real.log (φ z)) y) = eucGrad φ := by
    ext y i
    have hy : DifferentiableAt ℝ φ y :=
      (hφ.contDiffAt (x := y)).differentiableAt (by norm_num)
    rw [smul_eucGrad_log hy (hpos y)]
  rw [hvec, ← eucLaplacian_eq_eucDiv_eucGrad]

/-- Splitting of the Laplacian into twice the logarithmic transport term minus the Laplacian:
$\Delta \varphi(x) = 2\,\mathrm{div}(\varphi \nabla \log \varphi)(x) - \Delta \varphi(x)$. -/
theorem eucLaplacian_eq_two_mul_eucDiv_log_sub
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ) (hpos : ∀ y, 0 < φ y)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian φ x =
      2 * eucDiv (fun y ↦ φ y • eucGrad (fun z ↦ Real.log (φ z)) y) x - eucLaplacian φ x := by
  rw [← eucLaplacian_eq_eucDiv_smul_eucGrad_log hφ hpos x]
  ring

/-- Anti-diffusion rewriting along $q(y, s) = \rho(y, T_* - s)$:
$-\Delta q(x, s) = -2\,\mathrm{div}(q(\cdot, s) \nabla \log \rho(\cdot, T_* - s))(x) +
\Delta q(x, s)$. -/
theorem neg_eucLaplacian_timeReversal_eq
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {T_star s : ℝ}
    (hcd : ContDiff ℝ 2 (fun y ↦ ρ y (T_star - s)))
    (hpos : ∀ y, 0 < ρ y (T_star - s)) (x : EuclideanSpace ℝ (Fin d)) :
    -eucLaplacian (fun y ↦ ρ y (T_star - s)) x =
      -2 * eucDiv (fun y ↦
        ρ y (T_star - s) • eucGrad (fun z ↦ Real.log (ρ z (T_star - s))) y) x +
        eucLaplacian (fun y ↦ ρ y (T_star - s)) x := by
  rw [← eucLaplacian_eq_eucDiv_smul_eucGrad_log hcd hpos x]
  ring

/-- Divergence-absorbed form of `neg_eucLaplacian_timeReversal_eq`:
$-\Delta q(x, s) = \mathrm{div}(q(\cdot, s)(-2 \nabla \log \rho(\cdot, T_* - s)))(x) +
\Delta q(x, s)$. -/
theorem neg_eucLaplacian_timeReversal_eq_eucDiv_smul
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {T_star s : ℝ}
    (hcd : ContDiff ℝ 2 (fun y ↦ ρ y (T_star - s)))
    (hpos : ∀ y, 0 < ρ y (T_star - s)) (x : EuclideanSpace ℝ (Fin d)) :
    -eucLaplacian (fun y ↦ ρ y (T_star - s)) x =
      eucDiv (fun y ↦
        ρ y (T_star - s) • (-(2 : ℝ) • eucGrad (fun z ↦ Real.log (ρ z (T_star - s))) y)) x +
        eucLaplacian (fun y ↦ ρ y (T_star - s)) x := by
  have hvec :
      (fun y ↦
        ρ y (T_star - s) • (-(2 : ℝ) • eucGrad (fun z ↦ Real.log (ρ z (T_star - s))) y)) =
      fun y ↦
        (-2 : ℝ) • (ρ y (T_star - s) • eucGrad (fun z ↦ Real.log (ρ z (T_star - s))) y) := by
    ext y i
    simp [smul_eq_mul]
    ring
  rw [hvec, eucDiv_const_smul_uncond (-2), neg_eucLaplacian_timeReversal_eq hcd hpos x]

/-- Fokker--Planck product rule for $C^2$ functions $p$ and $\varphi$:
$L^*[p \varphi](x) = L^*[p](x)\,\varphi(x) +
\langle x p(x) + 2\nabla p(x), \nabla \varphi(x) \rangle + p(x)\,\Delta\varphi(x)$. -/
theorem ouFokkerPlanckOp_mul {p φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : ContDiff ℝ 2 p) (hφ : ContDiff ℝ 2 φ) (x : EuclideanSpace ℝ (Fin d)) :
    ouFokkerPlanckOp (fun y ↦ p y * φ y) x =
      ouFokkerPlanckOp p x * φ x + ⟪p x • x + (2 : ℝ) • eucGrad p x, eucGrad φ x⟫ +
        p x * eucLaplacian φ x := by
  have hdp : ∀ y, DifferentiableAt ℝ p y := fun y ↦
    (hp.contDiffAt (x := y)).differentiableAt (by norm_num)
  have hdφ : ∀ y, DifferentiableAt ℝ φ y := fun y ↦
    (hφ.contDiffAt (x := y)).differentiableAt (by norm_num)
  have hdiv_prod :
      eucDiv (fun y ↦ (p y * φ y) • y) x =
        ⟪p x • x, eucGrad φ x⟫ + eucDiv (fun y ↦ p y • y) x * φ x := by
    have hsmul : (fun y ↦ (p y * φ y) • y) = fun y ↦ φ y • (p y • y) := by
      funext y; rw [mul_comm, mul_smul]
    have hdiff_py : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (p y • y) i) x := fun i ↦ by
      simpa [PiLp.smul_apply, smul_eq_mul] using (hdp x).fun_mul (differentiableAt_coord i x)
    rw [hsmul, eucDiv_smul (hdφ x) hdiff_py, real_inner_comm]
    ring
  have hlap_prod :
      eucLaplacian (fun y ↦ p y * φ y) x =
        eucLaplacian p x * φ x + 2 * ⟪eucGrad p x, eucGrad φ x⟫ + p x * eucLaplacian φ x := by
    rw [eucLaplacian_apply, eucLaplacian_apply, eucLaplacian_apply, inner_eucGrad_eq_sum,
      Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpj : eucPartial i (fun y ↦ p y * φ y) =
        fun y ↦ eucPartial i p y * φ y + p y * eucPartial i φ y := by
      ext y; exact eucPartial_mul i (hdp y) (hdφ y)
    have hpi_p : DifferentiableAt ℝ (eucPartial i p) x :=
      ((contDiff_one_eucPartial hp i).contDiffAt (x := x)).differentiableAt one_ne_zero
    have hpi_φ : DifferentiableAt ℝ (eucPartial i φ) x :=
      ((contDiff_one_eucPartial hφ i).contDiffAt (x := x)).differentiableAt one_ne_zero
    rw [eucHessian_apply, hpj, eucPartial_add i (hpi_p.fun_mul (hdφ x)) ((hdp x).fun_mul hpi_φ),
      eucPartial_mul i hpi_p (hdφ x), eucPartial_mul i (hdp x) hpi_φ,
      ← eucHessian_apply, ← eucHessian_apply, eucGrad_coord]
    ring
  rw [ouFokkerPlanckOp_apply, hdiv_prod, hlap_prod, ouFokkerPlanckOp_apply]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Reverse-generator form of `ouFokkerPlanckOp_mul` along a positive density $p = \rho(\cdot,
T_* - s)$:
$L^*[p \varphi](x) = L^*[p](x)\,\varphi(x) + p(x)\,R[\varphi, s](x)$. -/
theorem ouFokkerPlanckOp_mul_eq_add_mul_reverseGenerator
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {T_star s : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (x : EuclideanSpace ℝ (Fin d))
    (hp : ContDiff ℝ 2 (fun y ↦ ρ y (T_star - s)))
    (hpos : 0 < ρ x (T_star - s))
    (hφ : ContDiff ℝ 2 φ) :
    ouFokkerPlanckOp (fun y ↦ ρ y (T_star - s) * φ y) x =
      ouFokkerPlanckOp (fun y ↦ ρ y (T_star - s)) x * φ x +
        ρ x (T_star - s) * reverseGenerator ρ T_star φ s x := by
  have hdp : DifferentiableAt ℝ (fun y ↦ ρ y (T_star - s)) x :=
    (hp.contDiffAt (x := x)).differentiableAt (by norm_num)
  rw [ouFokkerPlanckOp_mul hp hφ x, reverseGenerator_apply,
    ← smul_eucGrad_log hdp hpos, smul_comm (2 : ℝ) (ρ x (T_star - s)),
    ← smul_add, inner_smul_left, RCLike.conj_to_real]
  ring

end Identities

/-! ### 4. Time-Reversal PDE Preservation -/

section TimeReversal

variable {d : ℕ}

/-- Spatial operator identity linking the negated forward OU Fokker--Planck operator to the
stable reverse Fokker--Planck operator along a $C^2$ strictly positive density slice. -/
theorem neg_ouFokkerPlanckOp_eq_reverseFokkerPlanckOp
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {T_star s : ℝ}
    (hcd : ContDiff ℝ 2 (fun y ↦ ρ y (T_star - s)))
    (hpos : ∀ y, 0 < ρ y (T_star - s)) (x : EuclideanSpace ℝ (Fin d)) :
    -ouFokkerPlanckOp (fun y ↦ ρ y (T_star - s)) x =
      reverseFokkerPlanckOp ρ T_star (fun y ↦ ρ y (T_star - s)) s x := by
  set q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ρ y (T_star - s)
  have hqd : ∀ y, DifferentiableAt ℝ q y := fun y ↦
    (hcd.contDiffAt (x := y)).differentiableAt (by norm_num)
  have hvec :
      (fun y ↦ q y • (-y - (2 : ℝ) • eucGrad (fun z ↦ Real.log (q z)) y)) =
        fun y ↦ -(q y • y) + (-2 : ℝ) • eucGrad q y := by
    ext y i
    have hlog := smul_eucGrad_log (hqd y) (hpos y)
    have hlog_i : q y * eucGrad (fun z ↦ Real.log (q z)) y i = eucGrad q y i := by
      simpa [PiLp.smul_apply, smul_eq_mul] using
        congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hlog
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul]
    linear_combination -2 * hlog_i
  have hdiff1 : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (-(q y • y)) i) x := fun i ↦ by
    simpa [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] using
      ((hqd x).fun_mul (differentiableAt_coord i x)).fun_neg
  have hdiff2 : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ ((-2 : ℝ) • eucGrad q y) i) x :=
    fun i ↦ by
      have hcoord : (fun y ↦ ((-2 : ℝ) • eucGrad q y) i) = fun y ↦ -2 * eucPartial i q y := by
        ext y; simp only [PiLp.smul_apply, smul_eq_mul, eucGrad_coord]
      rw [hcoord]
      exact (((contDiff_one_eucPartial hcd i).contDiffAt (x := x)).differentiableAt
        one_ne_zero).const_mul (-2)
  have hneg_div : eucDiv (fun y ↦ -(q y • y)) x = -eucDiv (fun y ↦ q y • y) x := by
    have h : (fun y ↦ -(q y • y)) = fun y ↦ (-1 : ℝ) • (q y • y) := by
      funext y; simp
    rw [h, eucDiv_const_smul_uncond (-1)]
    ring
  rw [reverseFokkerPlanckOp_apply, hvec, eucDiv_add hdiff1 hdiff2, hneg_div,
    eucDiv_const_smul_uncond (-2), ← eucLaplacian_eq_eucDiv_eucGrad, ouFokkerPlanckOp_apply]
  ring

/-- Spatial operator identity linking the negated forward OU Fokker--Planck operator to the
deterministic reverse transport operator along a $C^2$ strictly positive density slice. -/
theorem neg_ouFokkerPlanckOp_eq_reverseTransportOp
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {T_star s : ℝ}
    (hcd : ContDiff ℝ 2 (fun y ↦ ρ y (T_star - s)))
    (hpos : ∀ y, 0 < ρ y (T_star - s)) (x : EuclideanSpace ℝ (Fin d)) :
    -ouFokkerPlanckOp (fun y ↦ ρ y (T_star - s)) x =
      reverseTransportOp ρ T_star (fun y ↦ ρ y (T_star - s)) s x := by
  set q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ρ y (T_star - s)
  have hqd : ∀ y, DifferentiableAt ℝ q y := fun y ↦
    (hcd.contDiffAt (x := y)).differentiableAt (by norm_num)
  have hvec :
      (fun y ↦ q y • (-y - eucGrad (fun z ↦ Real.log (q z)) y)) =
        fun y ↦ -(q y • y) + (-1 : ℝ) • eucGrad q y := by
    ext y i
    have hlog := smul_eucGrad_log (hqd y) (hpos y)
    have hlog_i : q y * eucGrad (fun z ↦ Real.log (q z)) y i = eucGrad q y i := by
      simpa [PiLp.smul_apply, smul_eq_mul] using
        congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hlog
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul]
    linear_combination -hlog_i
  have hdiff1 : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (-(q y • y)) i) x := fun i ↦ by
    simpa [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] using
      ((hqd x).fun_mul (differentiableAt_coord i x)).fun_neg
  have hdiff2 : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ ((-1 : ℝ) • eucGrad q y) i) x :=
    fun i ↦ by
      have hcoord : (fun y ↦ ((-1 : ℝ) • eucGrad q y) i) = fun y ↦ -eucPartial i q y := by
        ext y; simp [eucGrad_coord]
      rw [hcoord]
      exact (((contDiff_one_eucPartial hcd i).contDiffAt (x := x)).differentiableAt
        one_ne_zero).neg
  have hneg_div : eucDiv (fun y ↦ -(q y • y)) x = -eucDiv (fun y ↦ q y • y) x := by
    have h : (fun y ↦ -(q y • y)) = fun y ↦ (-1 : ℝ) • (q y • y) := by
      funext y; simp
    rw [h, eucDiv_const_smul_uncond (-1)]
    ring
  rw [reverseTransportOp_apply, hvec, eucDiv_add hdiff1 hdiff2, hneg_div,
    eucDiv_const_smul_uncond (-1), ← eucLaplacian_eq_eucDiv_eucGrad, ouFokkerPlanckOp_apply]
  ring

/-- Spatial operator identity linking $-\Delta q(\cdot, s)$ to the Brownian reverse
Fokker--Planck operator along a $C^2$ strictly positive density slice. -/
theorem neg_eucLaplacian_eq_brownianReverseFokkerPlanckOp
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {T_star s : ℝ}
    (hcd : ContDiff ℝ 2 (fun y ↦ ρ y (T_star - s)))
    (hpos : ∀ y, 0 < ρ y (T_star - s)) (x : EuclideanSpace ℝ (Fin d)) :
    -eucLaplacian (fun y ↦ ρ y (T_star - s)) x =
      brownianReverseFokkerPlanckOp ρ T_star (fun y ↦ ρ y (T_star - s)) s x := by
  rw [brownianReverseFokkerPlanckOp_apply,
    ← neg_eucLaplacian_timeReversal_eq_eucDiv_smul hcd hpos x]

/-- Time reversal satisfies the naive (anti-diffusive) reverse PDE
$\partial_s q = -L^*[q]$ for $q(x, s) = \rho(x, T_* - s)$. -/
theorem hasDerivAt_timeReversal_eq_neg_ouFokkerPlanckOp
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {T_star : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hderiv : HasDerivAt (fun τ ↦ ρ x τ)
      (ouFokkerPlanckOp (fun y ↦ ρ y (T_star - s)) x) (T_star - s)) :
    HasDerivAt (fun u ↦ ρ x (T_star - u))
      (-ouFokkerPlanckOp (fun y ↦ ρ y (T_star - s)) x) s := by
  have hrev : HasDerivAt (fun u ↦ T_star - u) (-1 : ℝ) s := by
    simpa using (hasDerivAt_const s T_star).fun_sub (hasDerivAt_id s)
  simpa [Function.comp_def, mul_neg_one] using hderiv.comp s hrev

/-- Time reversal preserves the stable reverse diffusion PDE
$\partial_s q = R^*[q, s]$ for $q(x, s) = \rho(x, T_* - s)$. -/
theorem hasDerivAt_timeReversal_eq_reverseFokkerPlanckOp
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {T_star : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hderiv : HasDerivAt (fun τ ↦ ρ x τ)
      (ouFokkerPlanckOp (fun y ↦ ρ y (T_star - s)) x) (T_star - s))
    (hcd : ContDiff ℝ 2 (fun y ↦ ρ y (T_star - s)))
    (hpos : ∀ y, 0 < ρ y (T_star - s)) :
    HasDerivAt (fun u ↦ ρ x (T_star - u))
      (reverseFokkerPlanckOp ρ T_star (fun y ↦ ρ y (T_star - s)) s x) s := by
  rw [← neg_ouFokkerPlanckOp_eq_reverseFokkerPlanckOp hcd hpos x]
  exact hasDerivAt_timeReversal_eq_neg_ouFokkerPlanckOp hderiv

/-- Time reversal solves the deterministic reverse probability-flow transport PDE
$\partial_s q = \mathrm{div}((-x - \nabla \log \rho(\cdot, T_* - s))\,q)$ for
$q(x, s) = \rho(x, T_* - s)$. -/
theorem hasDerivAt_timeReversal_eq_reverseTransportOp
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {T_star : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hderiv : HasDerivAt (fun τ ↦ ρ x τ)
      (ouFokkerPlanckOp (fun y ↦ ρ y (T_star - s)) x) (T_star - s))
    (hcd : ContDiff ℝ 2 (fun y ↦ ρ y (T_star - s)))
    (hpos : ∀ y, 0 < ρ y (T_star - s)) :
    HasDerivAt (fun u ↦ ρ x (T_star - u))
      (reverseTransportOp ρ T_star (fun y ↦ ρ y (T_star - s)) s x) s := by
  rw [← neg_ouFokkerPlanckOp_eq_reverseTransportOp hcd hpos x]
  exact hasDerivAt_timeReversal_eq_neg_ouFokkerPlanckOp hderiv

/-- Time reversal for a pure Brownian forward diffusion $\partial_t \rho = \Delta\rho$ solves
the Brownian reverse Fokker--Planck PDE
$\partial_s q = -\mathrm{div}(2\nabla \log \rho(\cdot, T_* - s)\,q) + \Delta q$. -/
theorem hasDerivAt_timeReversal_eq_brownianReverseFokkerPlanckOp
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {T_star : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hderiv : HasDerivAt (fun τ ↦ ρ x τ)
      (eucLaplacian (fun y ↦ ρ y (T_star - s)) x) (T_star - s))
    (hcd : ContDiff ℝ 2 (fun y ↦ ρ y (T_star - s)))
    (hpos : ∀ y, 0 < ρ y (T_star - s)) :
    HasDerivAt (fun u ↦ ρ x (T_star - u))
      (brownianReverseFokkerPlanckOp ρ T_star (fun y ↦ ρ y (T_star - s)) s x) s := by
  have hrev : HasDerivAt (fun u ↦ T_star - u) (-1 : ℝ) s := by
    simpa using (hasDerivAt_const s T_star).fun_sub (hasDerivAt_id s)
  have hneg : HasDerivAt (fun u ↦ ρ x (T_star - u))
      (-eucLaplacian (fun y ↦ ρ y (T_star - s)) x) s := by
    simpa [Function.comp_def, mul_neg_one] using hderiv.comp s hrev
  rwa [neg_eucLaplacian_eq_brownianReverseFokkerPlanckOp hcd hpos x] at hneg

/-- Interval-restricted time-reversal PDE preservation on `[0, T_*]` for the stable reverse
Fokker--Planck equation. -/
theorem hasDerivWithinAt_timeReversal_eq_reverseFokkerPlanckOp
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {T_star : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hderiv : HasDerivWithinAt (fun τ ↦ ρ x τ)
      (ouFokkerPlanckOp (fun y ↦ ρ y (T_star - s)) x) (Icc 0 T_star) (T_star - s))
    (hcd : ContDiff ℝ 2 (fun y ↦ ρ y (T_star - s)))
    (hpos : ∀ y, 0 < ρ y (T_star - s)) :
    HasDerivWithinAt (fun u ↦ ρ x (T_star - u))
      (reverseFokkerPlanckOp ρ T_star (fun y ↦ ρ y (T_star - s)) s x) (Icc 0 T_star) s := by
  have hrev : HasDerivWithinAt (fun u ↦ T_star - u) (-1 : ℝ) (Icc 0 T_star) s := by
    simpa using ((hasDerivAt_const s T_star).fun_sub (hasDerivAt_id s)).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun u ↦ ρ x (T_star - u))
      (-ouFokkerPlanckOp (fun y ↦ ρ y (T_star - s)) x) (Icc 0 T_star) s := by
    have hmaps : MapsTo (fun u ↦ T_star - u) (Icc 0 T_star) (Icc 0 T_star) := fun u hu ↦
      ⟨sub_nonneg.mpr hu.2, sub_le_self T_star hu.1⟩
    simpa [Function.comp_def, mul_neg_one] using hderiv.comp s hrev hmaps
  rwa [neg_ouFokkerPlanckOp_eq_reverseFokkerPlanckOp hcd hpos x] at hcomp

end TimeReversal

/-! ### 5. Standard Gaussian Equilibrium and Non-Equilibrium Witness -/

section StandardGaussianWitness

/-- Closed-form expansion of the canonical $d$-dimensional standard normal density
`TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
theorem multivariateGaussianPDFReal_zero_one_eq (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1 x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
  rw [multivariateGaussianPDFReal_def]
  simp [Matrix.det_one, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, Fintype.card_fin]

/-- Strict positivity of `multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1`
everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem multivariateGaussianPDFReal_zero_one_pos (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1 x := by
  rw [multivariateGaussianPDFReal_zero_one_eq]
  positivity

/-- Smoothness ($C^2$) of `multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
theorem contDiff_multivariateGaussianPDFReal_zero_one (d : ℕ) :
    ContDiff ℝ 2 (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [show multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1 = fun z ↦
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2) from
    funext (multivariateGaussianPDFReal_zero_one_eq d)]
  exact contDiff_const.mul
    (Real.contDiff_exp.comp
      ((contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin d))).neg.div_const 2))

private lemma eucGrad_neg_half_norm_sq (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (fun y : EuclideanSpace ℝ (Fin d) ↦ -‖y‖ ^ 2 / 2) x = -x := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ -‖y‖ ^ 2 / 2) =
      fun y ↦ (-1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    ext y; ring
  have hsq_grad : eucGrad (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    apply ext_inner_right ℝ; intro v
    rw [inner_eucGrad, fderiv_norm_sq_apply x, smul_apply, real_inner_smul_left]
    simp [nsmul_eq_mul]
  rw [hfun, eucGrad_const_mul_euc (-1 / 2) (hasStrictFDerivAt_norm_sq x).differentiableAt,
    hsq_grad, smul_smul]
  norm_num

/-- Score of the $d$-dimensional standard normal density:
$\nabla \log \mathcal{N}(0, \mathrm{Id})(x) = -x$. -/
theorem eucGrad_log_multivariateGaussianPDFReal_zero_one (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (fun y ↦ Real.log (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1 y)) x =
      -x := by
  have hlog :
      (fun y ↦ Real.log (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1 y)) =
        fun y ↦ Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2)) + -‖y‖ ^ 2 / 2 := by
    ext y
    rw [multivariateGaussianPDFReal_zero_one_eq,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hneg_sq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ -‖y‖ ^ 2 / 2) x := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ -‖y‖ ^ 2 / 2) =
        fun y ↦ (-1 / 2 : ℝ) * ‖y‖ ^ 2 := by ext y; ring
    rw [hfun]; exact (hasStrictFDerivAt_norm_sq x).differentiableAt.const_mul (-1 / 2 : ℝ)
  rw [hlog, eucGrad_add_euc (differentiableAt_const _) hneg_sq,
    eucGrad_const, zero_add, eucGrad_neg_half_norm_sq]

/-- Gradient of the $d$-dimensional standard normal density:
$\nabla \mathcal{N}(0, \mathrm{Id})(x) = -\mathcal{N}(0, \mathrm{Id})(x)\,x$. -/
theorem eucGrad_multivariateGaussianPDFReal_zero_one (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1) x =
      -(multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1 x • x) := by
  have hdiff :
      DifferentiableAt ℝ (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1) x :=
    ((contDiff_multivariateGaussianPDFReal_zero_one d).contDiffAt (x := x)).differentiableAt
      (by norm_num)
  have h := smul_eucGrad_log hdiff (multivariateGaussianPDFReal_zero_one_pos d x)
  rw [eucGrad_log_multivariateGaussianPDFReal_zero_one] at h
  simpa [smul_neg] using h.symm

/-- The canonical $d$-dimensional standard normal density $\mathcal{N}(0, \mathrm{Id})$ is the
stationary equilibrium of `ouFokkerPlanckOp`:
$L^*[\mathcal{N}(0, \mathrm{Id})](x) = 0$ in every dimension $d$. -/
theorem ouFokkerPlanckOp_multivariateGaussianPDFReal_zero_one (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ouFokkerPlanckOp (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1) x = 0 := by
  have hvec :
      (fun y ↦ multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1 y • y) =
      fun y ↦
        (-1 : ℝ) • eucGrad (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1) y := by
    funext y
    rw [eucGrad_multivariateGaussianPDFReal_zero_one]
    simp
  rw [ouFokkerPlanckOp_apply, hvec, eucDiv_const_smul_uncond (-1),
    ← eucLaplacian_eq_eucDiv_eucGrad]
  ring

/-- The standard normal density annihilates `reverseFokkerPlanckOp` when used as the
constant-in-time reference density: $R^*[\mathcal{N}(0, \mathrm{Id}), s](x) = 0$. -/
theorem reverseFokkerPlanckOp_multivariateGaussianPDFReal_zero_one (d : ℕ) (T_star s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    reverseFokkerPlanckOp
      (fun y _ ↦ multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1 y)
      T_star (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1) s x = 0 := by
  rw [← neg_ouFokkerPlanckOp_eq_reverseFokkerPlanckOp
    (contDiff_multivariateGaussianPDFReal_zero_one d)
    (multivariateGaussianPDFReal_zero_one_pos d) x,
    ouFokkerPlanckOp_multivariateGaussianPDFReal_zero_one d x, neg_zero]

/-- The standard normal density annihilates `reverseTransportOp` when used as the
constant-in-time reference density. -/
theorem reverseTransportOp_multivariateGaussianPDFReal_zero_one (d : ℕ) (T_star s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    reverseTransportOp
      (fun y _ ↦ multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1 y)
      T_star (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1) s x = 0 := by
  rw [← neg_ouFokkerPlanckOp_eq_reverseTransportOp
    (contDiff_multivariateGaussianPDFReal_zero_one d)
    (multivariateGaussianPDFReal_zero_one_pos d) x,
    ouFokkerPlanckOp_multivariateGaussianPDFReal_zero_one d x, neg_zero]

/-- Joint satisfiability witness for `hasDerivAt_timeReversal_eq_reverseFokkerPlanckOp`
along the stationary standard normal density in arbitrary dimension $d$. -/
theorem hasDerivAt_timeReversal_multivariateGaussianPDFReal_zero_one (d : ℕ) (T_star s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun _ : ℝ ↦ multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1 x)
      (reverseFokkerPlanckOp
        (fun y _ ↦ multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1 y)
        T_star (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1) s x) s := by
  refine hasDerivAt_timeReversal_eq_reverseFokkerPlanckOp
    (ρ := fun y _ ↦ multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1 y)
    (T_star := T_star) (x := x) (s := s) ?_
    (contDiff_multivariateGaussianPDFReal_zero_one d)
    (multivariateGaussianPDFReal_zero_one_pos d)
  rw [ouFokkerPlanckOp_multivariateGaussianPDFReal_zero_one]
  exact hasDerivAt_const _ _

/-- **Non-equilibrium criterion for the reverse Fokker--Planck operator**:
when the reference forward density $\rho(\cdot, T_* - s)$ is $C^2$ and strictly positive with
$d + \Delta \log \rho(\cdot, T_* - s)(0) \ne 0$, the standard normal density $\mathcal{N}(0,
\mathrm{Id})$ is **not** an equilibrium of $R^*[\cdot, s]$:
$R^*[\mathcal{N}(0, \mathrm{Id}), s](0) = -2\mathcal{N}(0, \mathrm{Id})(0)\,(d + \Delta \log
\rho(\cdot, T_* - s)(0)) \ne 0$. -/
theorem reverseFokkerPlanckOp_multivariateGaussianPDFReal_zero_one_ne_of_eucLaplacian_log_ne
    {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {T_star s : ℝ}
    (hcd : ContDiff ℝ 2 (fun y ↦ ρ y (T_star - s)))
    (hpos : ∀ y, 0 < ρ y (T_star - s))
    (hlap : (d : ℝ) + eucLaplacian (fun y ↦ Real.log (ρ y (T_star - s))) 0 ≠ 0) :
    reverseFokkerPlanckOp ρ T_star
      (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1) s 0 ≠ 0 := by
  let γ := multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) 1
  let logρ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.log (ρ y (T_star - s))
  have hlog_c2 : ContDiff ℝ 2 logρ := ContDiff.log hcd fun y ↦ (hpos y).ne'
  have hγ_c2 : ContDiff ℝ 2 γ := contDiff_multivariateGaussianPDFReal_zero_one d
  have h_split :
      (fun y : EuclideanSpace ℝ (Fin d) ↦ γ y • (-y - (2 : ℝ) • eucGrad logρ y)) =
        fun y ↦ (-(1 : ℝ)) • (γ y • y) + (-(2 : ℝ)) • (γ y • eucGrad logρ y) := by
    ext y i; simp [smul_eq_mul]; ring
  have hF1 : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ ((-(1 : ℝ)) • (γ y • y)) i) 0 := fun i ↦ by
    have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ -(1 : ℝ) * (γ y * y i)) 0 :=
      (((hγ_c2.contDiffAt (x := 0)).differentiableAt (by norm_num)).mul
        (differentiableAt_coord i 0)).const_mul _
    simpa [PiLp.smul_apply, smul_eq_mul] using hd
  have hF2 : ∀ i : Fin d,
      DifferentiableAt ℝ (fun y ↦ ((-(2 : ℝ)) • (γ y • eucGrad logρ y)) i) 0 := fun i ↦ by
    have hd_grad : DifferentiableAt ℝ (fun y ↦ eucGrad logρ y i) 0 := by
      simpa only [eucGrad_coord] using
        ((contDiff_one_eucPartial hlog_c2 i).contDiffAt (x := 0)).differentiableAt one_ne_zero
    have hd : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin d) ↦ -(2 : ℝ) * (γ y * eucGrad logρ y i)) 0 :=
      (((hγ_c2.contDiffAt (x := 0)).differentiableAt (by norm_num)).mul hd_grad).const_mul _
    simpa [PiLp.smul_apply, smul_eq_mul] using hd
  have h_ou0 : ouFokkerPlanckOp γ 0 = 0 :=
    ouFokkerPlanckOp_multivariateGaussianPDFReal_zero_one d 0
  have h_grad0 : eucGrad γ 0 = 0 := by
    rw [eucGrad_multivariateGaussianPDFReal_zero_one, smul_zero, neg_zero]
  have h_div_y : eucDiv (fun y ↦ γ y • y) 0 = (d : ℝ) * γ 0 := by
    rw [eucDiv_smul ((hγ_c2.contDiffAt (x := 0)).differentiableAt (by norm_num))
      (fun i ↦ differentiableAt_coord i 0), eucDiv_id, h_grad0, inner_zero_left, zero_add]
    ring
  have h_div_g : eucDiv (fun y ↦ γ y • eucGrad logρ y) 0 = γ 0 * eucLaplacian logρ 0 := by
    rw [eucDiv_smul ((hγ_c2.contDiffAt (x := 0)).differentiableAt (by norm_num))
      (fun i ↦ by
        simpa only [eucGrad_coord] using
          ((contDiff_one_eucPartial hlog_c2 i).contDiffAt (x := 0)).differentiableAt one_ne_zero),
      h_grad0, inner_zero_left, zero_add, ← eucLaplacian_eq_eucDiv_eucGrad]
  have h_lap_γ : eucLaplacian γ 0 = -(d : ℝ) * γ 0 := by
    rw [ouFokkerPlanckOp_apply, h_div_y] at h_ou0
    linarith
  have h_val : reverseFokkerPlanckOp ρ T_star γ s 0 =
      -(2 : ℝ) * γ 0 * ((d : ℝ) + eucLaplacian logρ 0) := by
    rw [reverseFokkerPlanckOp_apply, h_split, eucDiv_add hF1 hF2,
      eucDiv_const_smul_uncond (-(1 : ℝ)), eucDiv_const_smul_uncond (-(2 : ℝ)),
      h_div_y, h_div_g, h_lap_γ]
    ring
  rw [h_val]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (multivariateGaussianPDFReal_zero_one_pos d 0).ne')
    hlap

end StandardGaussianWitness

end Papers.arxiv_2501_17054

end
