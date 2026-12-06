module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08072.Characteristics

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Classical Finite-Time and Limiting Wave Operators (`arXiv:2509.08072v1`)

Explicit integral representations, global bijectivity, $C^1$ regularity, unit Jacobian determinant,
Liouville phase-space measure preservation, uniform almost-identity $C^1$ perturbation bounds,
improper Bochner integrability, uniform $(1 + t)^{-(\alpha - 1)}$ convergence to the limiting
classical wave operator, and time-anchored intertwining for the short-range relativistic and
non-relativistic Vlasov characteristic flows ($1 \le c \le \infty$).

## Main declarations

- Section 3.1 (`(3.1)`--`(3.5)`): `finiteWaveOp_fst_eq`, `finiteWaveOp_snd_eq`, `finiteWaveOp_eq`,
  `finiteWaveOp_finiteWaveOpInv`, `finiteWaveOpInv_finiteWaveOp`, `bijective_finiteWaveOp`,
  `bijective_finiteWaveOpInv`, `contDiff_freeFlow`, `contDiff_freeFlowInv`,
  `contDiff_finiteWaveOp`, `contDiff_finiteWaveOpInv`, `det_fderiv_freeFlow`,
  `det_fderiv_freeFlowInv`, `det_fderiv_finiteWaveOp`, `det_fderiv_finiteWaveOpInv`,
  `measurePreserving_finiteWaveOp`, `measurePreserving_finiteWaveOpInv`, `waveOpDerivConst`,
  `norm_finiteWaveOp_sub_le`, `norm_fderiv_finiteWaveOp_sub_id_le_min`,
  `norm_fderiv_finiteWaveOp_sub_id_le`,
  `norm_finiteWaveOpInv_sub_le`, `norm_fderiv_finiteWaveOpInv_sub_id_le`,
  `norm_fderiv_finiteWaveOpInv_le`.
- Section 3.2 (`(3.6)`--`(3.10)` and `Lemma 3.6`--`Lemma 3.7`): `integrableOn_limitingWaveOp_fst`,
  `integrableOn_limitingWaveOp_snd`, `norm_finiteWaveOp_sub_limitingWaveOp_le`,
  `tendsto_finiteWaveOp_atTop`, `norm_limitingWaveOp_sub_le`, `contDiff_limitingWaveOp`,
  `norm_fderiv_limitingWaveOp_sub_id_le`, `det_fderiv_limitingWaveOp_eq_one`,
  `bijective_limitingWaveOp`, `limitingWaveOp_limitingWaveOpInv`,
  `limitingWaveOpInv_limitingWaveOp`, `contDiff_limitingWaveOpInv`,
  `norm_limitingWaveOpInv_sub_le`, `norm_fderiv_limitingWaveOpInv_sub_id_le`,
  `measurePreserving_limitingWaveOp`, `measurePreserving_limitingWaveOpInv`,
  `timeAnchoredFiniteWaveOp`, `timeAnchoredLimitingWaveOp`,
  `tendsto_timeAnchoredFiniteWaveOp_atTop`, `timeAnchoredLimitingWaveOp_comp_charFlow`,
  `timeAnchoredLimitingWaveOp_eq_of_autonomous`, `limitingWaveOp_comp_charFlow_of_autonomous`.

## Formalization notes

1. In Lemma 3.6 (eq. `(3.10)`), the tail
   integral $\int_t^\infty \tau \mathbb{A}_c(\mathcal{P}_c(\tau))
   E(\tau, \mathcal{X}_c(\tau))\,d\tau$ under
   $\|E(\tau)\|_{L^\infty_x} \le \eta_0 (1 + \tau)^{-(\alpha+1)}$ decays at sharp rate
   $O((1 + t)^{-(\alpha - 1)})$ rather than $(1 + t)^{-\alpha}$; formalized as
   `norm_finiteWaveOp_sub_limitingWaveOp_le`.
2. In Lemma 3.7 (intertwining property), for a
   general nonautonomous force field $E(t, x)$, $\Phi_c(t)$ is a two-parameter evolution family
   rather than a one-parameter group, so the literal autonomous intertwining identity is repaired
   via `timeAnchoredLimitingWaveOp c E t` in `timeAnchoredLimitingWaveOp_comp_charFlow`, while the
   autonomous specialization `limitingWaveOp_comp_charFlow_of_autonomous` is proved for
   time-independent $C^1_b$ fields along trajectories with integrable wave-operator integrands.
-/

public section
noncomputable section
namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Finite-Time Wave Operator: Integral Formula, Regularity, and Volume Preservation -/

section FiniteTimeWaveOperator

variable {E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

private lemma hasDerivAt_timeAnchoredFiniteWaveOp_fst
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) (t₀ s : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt
      (fun r ↦ charX c E r t₀ z.1 z.2 -
        (r - t₀) • KineticTransport.relativisticVelocity c (charP c E r t₀ z.1 z.2))
      (-((s - t₀) • KineticTransport.relativisticJacobian c (charP c E s t₀ z.1 z.2)
          (E (max s 0) (charX c E s t₀ z.1 z.2)))) s := by
  have hdv := (KineticTransport.hasFDerivAt_relativisticVelocity c _).comp_hasDerivAt s
    (hasDerivAt_charP hE c s t₀ z.1 z.2)
  refine ((hasDerivAt_charX hE c s t₀ z.1 z.2).sub
    (((hasDerivAt_id s).sub_const t₀).smul hdv)).congr_deriv ?_
  dsimp only [Function.comp_apply, id_eq]; rw [one_smul]; abel

private lemma continuous_timeAnchoredIntegrand_fst
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) (t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun τ : ℝ ↦
      (τ - t₀) • KineticTransport.relativisticJacobian c (charP c E τ t₀ z.1 z.2)
        (E (max τ 0) (charX c E τ t₀ z.1 z.2))) := by
  have hX : Continuous (fun τ ↦ charX c E τ t₀ z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charX hE c τ t₀ z.1 z.2).continuousAt
  have hP : Continuous (fun τ ↦ charP c E τ t₀ z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charP hE c τ t₀ z.1 z.2).continuousAt
  have hJ := (KineticTransport.contDiff_relativisticJacobian c).continuous.comp hP
  have hEm := hE.continuous_clamp.comp (continuous_id.prodMk hX)
  exact (continuous_id.sub continuous_const).smul (hJ.clm_apply hEm)

private lemma freeFlowInv_charFlow_eq_integral (hE : IsCompactBoundedForceField E)
    (c : WithTop ℝ) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀) (hT : t₀ ≤ T)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    freeFlowInv c (T - t₀) (charFlow c E T t₀ z.1 z.2) =
      (z.1 - ∫ τ in t₀..T, (τ - t₀) • KineticTransport.relativisticJacobian c
          (charP c E τ t₀ z.1 z.2) (E τ (charX c E τ t₀ z.1 z.2)),
       z.2 + ∫ τ in t₀..T, E τ (charX c E τ t₀ z.1 z.2)) := by
  ext1
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hasDerivAt_timeAnchoredFiniteWaveOp_fst hE c t₀ τ z)
      ((continuous_timeAnchoredIntegrand_fst hE c t₀ z).neg.intervalIntegrable t₀ T)
    simp only [sub_self, charX_init, zero_smul, sub_zero] at hftc
    have hcongr : (∫ τ in t₀..T,
        -((τ - t₀) • KineticTransport.relativisticJacobian c (charP c E τ t₀ z.1 z.2)
          (E (max τ 0) (charX c E τ t₀ z.1 z.2)))) =
        -(∫ τ in t₀..T, (τ - t₀) • KineticTransport.relativisticJacobian c (charP c E τ t₀ z.1 z.2)
          (E τ (charX c E τ t₀ z.1 z.2))) := by
      rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hT] at hτ; rw [max_eq_left (ht₀.trans hτ.1)]
    rw [hcongr] at hftc; rw [freeFlowInv_apply, ← charX_apply, ← charP_apply]; dsimp only
    rw [sub_eq_iff_eq_add.mp hftc.symm]; abel
  · rw [freeFlowInv_apply, ← charP_apply, charP_eq_integral hE c (ht₀.trans hT) ht₀,
      intervalIntegral.integral_symm, sub_neg_eq_add]

/-- Explicit integral formula for the momentum component $\mathcal{W}_{c;2}(t)$ of the
finite-time classical wave operator. -/
theorem finiteWaveOp_snd_eq (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    {t : ℝ} (ht : 0 ≤ t) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (finiteWaveOp c E t z).2 = z.2 + ∫ τ in (0 : ℝ)..t, E τ (charX c E τ 0 z.1 z.2) := by
  simpa [finiteWaveOp_apply] using
    congrArg Prod.snd (freeFlowInv_charFlow_eq_integral hE c le_rfl ht z)

/-- Explicit integral formula for the spatial component $\mathcal{W}_{c;1}(t)$ of the
finite-time classical wave operator. -/
theorem finiteWaveOp_fst_eq (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    {t : ℝ} (ht : 0 ≤ t) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (finiteWaveOp c E t z).1 =
      z.1 - ∫ τ in (0 : ℝ)..t, τ • KineticTransport.relativisticJacobian c
        (charP c E τ 0 z.1 z.2) (E τ (charX c E τ 0 z.1 z.2)) := by
  simpa [finiteWaveOp_apply] using
    congrArg Prod.fst (freeFlowInv_charFlow_eq_integral hE c le_rfl ht z)

/-- Combined explicit integral representation for `finiteWaveOp c E t z`. -/
theorem finiteWaveOp_eq (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    {t : ℝ} (ht : 0 ≤ t) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    finiteWaveOp c E t z =
      (z.1 - ∫ τ in (0 : ℝ)..t, τ • KineticTransport.relativisticJacobian c
          (charP c E τ 0 z.1 z.2) (E τ (charX c E τ 0 z.1 z.2)),
       z.2 + ∫ τ in (0 : ℝ)..t, E τ (charX c E τ 0 z.1 z.2)) :=
  Prod.ext (finiteWaveOp_fst_eq hE c ht z) (finiteWaveOp_snd_eq hE c ht z)

/-- Right-inverse law $\mathcal{W}_c(t)\bigl(\mathcal{W}_c(t)^{-1}(z)\bigr) = z$. -/
@[grind =] theorem finiteWaveOp_finiteWaveOpInv (hE : IsCompactBoundedForceField E)
    (c : WithTop ℝ) (t : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    finiteWaveOp c E t (finiteWaveOpInv c E t z) = z := by
  rw [finiteWaveOp_apply, finiteWaveOpInv_apply, ← charX_apply, ← charP_apply,
    charFlow_inv hE c t 0, Prod.mk.eta, freeFlowInv_freeFlow]

/-- Left-inverse law $\mathcal{W}_c(t)^{-1}\bigl(\mathcal{W}_c(t)(z)\bigr) = z$. -/
@[grind =] theorem finiteWaveOpInv_finiteWaveOp (hE : IsCompactBoundedForceField E)
    (c : WithTop ℝ) (t : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    finiteWaveOpInv c E t (finiteWaveOp c E t z) = z := by
  rw [finiteWaveOpInv_apply, finiteWaveOp_apply, freeFlow_freeFlowInv, ← charX_apply,
    ← charP_apply, charFlow_inv hE c 0 t, Prod.mk.eta]

/-- Global bijectivity of `finiteWaveOp c E t` on $\mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem bijective_finiteWaveOp (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) (t : ℝ) :
    Function.Bijective (finiteWaveOp c E t) :=
  ⟨Function.LeftInverse.injective (finiteWaveOpInv_finiteWaveOp hE c t),
   Function.RightInverse.surjective (finiteWaveOp_finiteWaveOpInv hE c t)⟩

/-- Global bijectivity of `finiteWaveOpInv c E t` on $\mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem bijective_finiteWaveOpInv (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) (t : ℝ) :
    Function.Bijective (finiteWaveOpInv c E t) :=
  ⟨Function.LeftInverse.injective (finiteWaveOp_finiteWaveOpInv hE c t),
   Function.RightInverse.surjective (finiteWaveOpInv_finiteWaveOp hE c t)⟩

/-- Smoothness (`ContDiff ℝ ∞`) of the forward relativistic free flow `freeFlow c t`. -/
theorem contDiff_freeFlow (c : WithTop ℝ) (t : ℝ) : ContDiff ℝ ∞ (freeFlow c t) :=
  (contDiff_fst.add (((KineticTransport.contDiff_relativisticVelocity c).comp
    contDiff_snd).const_smul t)).prodMk contDiff_snd

/-- Smoothness (`ContDiff ℝ ∞`) of the backward relativistic free flow `freeFlowInv c t`. -/
theorem contDiff_freeFlowInv (c : WithTop ℝ) (t : ℝ) : ContDiff ℝ ∞ (freeFlowInv c t) := by
  rw [show freeFlowInv c t = freeFlow c (-t) from funext (freeFlowInv_eq_freeFlow_neg c t)]
  exact contDiff_freeFlow c (-t)

/-- Phase-space $C^1$ regularity of `finiteWaveOp c E t`. -/
theorem contDiff_finiteWaveOp (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) (t : ℝ) :
    ContDiff ℝ 1 (finiteWaveOp c E t) :=
  ((contDiff_freeFlowInv c t).of_le (by simp)).comp (contDiff_charFlow hE c t 0)

/-- Phase-space $C^1$ regularity of `finiteWaveOpInv c E t`. -/
theorem contDiff_finiteWaveOpInv (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) (t : ℝ) :
    ContDiff ℝ 1 (finiteWaveOpInv c E t) :=
  (contDiff_charFlow hE c 0 t).comp ((contDiff_freeFlow c t).of_le (by simp))

private lemma freeFlow_eq_charFlow_zero (c : WithTop ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    freeFlow c t z = charFlow c (fun _ _ ↦ 0) t 0 z.1 z.2 := by
  have hlip : ∀ τ : ℝ, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      ‖charVecField c (fun _ _ ↦ 0) τ w₁ - charVecField c (fun _ _ ↦ 0) τ w₂‖ ≤
        (1 : ℝ) * ‖w₁ - w₂‖ := fun τ w₁ w₂ ↦ by
    simpa [dist_eq_norm] using
      (lipschitzWith_charVecField c (K := 0) (fun _ _ ↦ LipschitzWith.const 0) τ).dist_le_mul w₁ w₂
  have hderiv : ∀ r : ℝ, HasDerivAt (fun s ↦ freeFlow c s z)
      (charVecField c (fun _ _ ↦ 0) r (freeFlow c r z)) r := fun r ↦ by
    have hd1 : HasDerivAt (fun s ↦ z.1 + s • KineticTransport.relativisticVelocity c z.2)
        (KineticTransport.relativisticVelocity c z.2) r := by
      simpa [one_smul] using
        ((hasDerivAt_id r).smul_const (KineticTransport.relativisticVelocity c z.2)).const_add z.1
    exact hd1.prodMk (hasDerivAt_const r z.2)
  exact ODE.eq_nonautFlowGlobal_of_hasDerivAt
    (continuous_uncurry_charVecField c continuousOn_const) hlip (freeFlow_zero c z) hderiv t

/-- Unit Jacobian determinant $\det D\Phi_c^{\mathrm{free}}(t)(z) = 1$. -/
theorem det_fderiv_freeFlow (c : WithTop ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det ((fderiv ℝ (freeFlow c t) z :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) = 1 := by
  rw [show freeFlow c t = fun w ↦ charFlow c (fun _ _ ↦ 0) t 0 w.1 w.2 from
    funext (freeFlow_eq_charFlow_zero c t)]
  exact det_fderiv_charFlow isCompactBoundedForceField_zero c t 0 z

/-- Unit Jacobian determinant $\det D(\Phi_c^{\mathrm{free}}(t)^{-1})(z) = 1$. -/
theorem det_fderiv_freeFlowInv (c : WithTop ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det ((fderiv ℝ (freeFlowInv c t) z :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) = 1 := by
  rw [show freeFlowInv c t = freeFlow c (-t) from funext (freeFlowInv_eq_freeFlow_neg c t)]
  exact det_fderiv_freeFlow c (-t) z

/-- Unit Jacobian determinant $\det D\mathcal{W}_c(t)(z) = 1$. -/
theorem det_fderiv_finiteWaveOp (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det ((fderiv ℝ (finiteWaveOp c E t) z :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) = 1 := by
  rw [show finiteWaveOp c E t = freeFlowInv c t ∘ fun w ↦ charFlow c E t 0 w.1 w.2 from rfl,
    fderiv_comp z ((contDiff_freeFlowInv c t).differentiable (by simp) _)
      ((contDiff_charFlow hE c t 0).differentiable one_ne_zero z),
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_fderiv_freeFlowInv,
    det_fderiv_charFlow hE c t 0 z, mul_one]

/-- Unit Jacobian determinant $\det D(\mathcal{W}_c(t)^{-1})(z) = 1$. -/
theorem det_fderiv_finiteWaveOpInv (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det ((fderiv ℝ (finiteWaveOpInv c E t) z :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) = 1 := by
  rw [show finiteWaveOpInv c E t = (fun w ↦ charFlow c E 0 t w.1 w.2) ∘ freeFlow c t from rfl,
    fderiv_comp z ((contDiff_charFlow hE c 0 t).differentiable one_ne_zero _)
      ((contDiff_freeFlow c t).differentiable (by simp) z),
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_fderiv_charFlow hE c 0 t,
    det_fderiv_freeFlow, mul_one]

/-- Liouville phase-space measure preservation for `finiteWaveOp c E t`. -/
theorem measurePreserving_finiteWaveOp (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (t : ℝ) : MeasurePreserving (finiteWaveOp c E t) volume volume :=
  (measurePreserving_freeFlowInv c t).comp (measurePreserving_charFlow hE c t 0)

/-- Liouville phase-space measure preservation for `finiteWaveOpInv c E t`. -/
theorem measurePreserving_finiteWaveOpInv (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (t : ℝ) : MeasurePreserving (finiteWaveOpInv c E t) volume volume :=
  (measurePreserving_charFlow hE c 0 t).comp (measurePreserving_freeFlow c t)

end FiniteTimeWaveOperator

/-! ### 2. Almost-Identity and Jacobian Bounds for `finiteWaveOp` (`(3.4)`--`(3.5)`) -/

section FiniteWaveOpAlmostIdentity

/-- Explicit $\alpha$-dependent Grönwall constant $C_W(\alpha) = \frac{10}{\alpha - 1}
\exp\bigl(\frac{10 \alpha}{\alpha - 1}\bigr)$ governing the Jacobian perturbation of the
classical wave operators for $1 < \alpha$ and $\eta_0 \le \alpha$. -/
@[expose, nolint defsWithUnderscore] def waveOpDerivConst (α : ℝ) : ℝ :=
  10 / (α - 1) * Real.exp (10 * α / (α - 1))

lemma waveOpDerivConst_def :
    waveOpDerivConst = fun α ↦ 10 / (α - 1) * Real.exp (10 * α / (α - 1)) := rfl

@[simp, grind =] lemma waveOpDerivConst_apply (α : ℝ) :
    waveOpDerivConst α = 10 / (α - 1) * Real.exp (10 * α / (α - 1)) := rfl

/-- Strict positivity `0 < waveOpDerivConst α` for `1 < α`. -/
lemma waveOpDerivConst_pos {α : ℝ} (hα : 1 < α) : 0 < waveOpDerivConst α := by
  rw [waveOpDerivConst_apply]; have hα1 : 0 < α - 1 := sub_pos.mpr hα; positivity

variable {α η₀ : ℝ} {E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

private lemma hasDerivAt_neg_rpow_div {β τ : ℝ} (hβ : 1 < β) (hτ : 0 ≤ τ) :
    HasDerivAt (fun r : ℝ ↦ -((1 + r) ^ (-(β - 1)) / (β - 1))) ((1 + τ) ^ (-β)) τ := by
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hd := (Real.hasDerivAt_rpow_const (p := -(β - 1))
    (Or.inl (by linarith : (0 : ℝ) < 1 + τ).ne')).comp τ ((hasDerivAt_id τ).const_add 1)
  refine ((hd.div_const (β - 1)).neg).congr_deriv ?_
  simp only [mul_one, show -(β - 1) - 1 = -β by ring]
  field_simp [hβ1.ne']

private lemma intervalIntegral_one_add_rpow_neg_le {β a b : ℝ} (hβ : 1 < β) (ha : 0 ≤ a)
    (hab : a ≤ b) : ∫ τ in a..b, (1 + τ) ^ (-β) ≤ (1 + a) ^ (-(β - 1)) / (β - 1) := by
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hcont : ContinuousOn (fun τ : ℝ ↦ (1 + τ) ^ (-β)) (Set.Icc a b) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun τ hτ ↦
      Or.inl (by dsimp; linarith [hτ.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hasDerivAt_neg_rpow_div hβ (ha.trans (uIcc_of_le hab ▸ hτ).1))
    (hcont.intervalIntegrable_of_Icc hab)]
  have hb_nn : 0 ≤ (1 + b) ^ (-(β - 1)) / (β - 1) :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) hβ1.le
  linarith

private lemma norm_relativisticJacobian_le_two (c : WithTop ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : ‖KineticTransport.relativisticJacobian c p‖ ≤ 2 :=
  (KineticTransport.norm_relativisticJacobian_le c p).trans
    (mul_le_of_le_one_right zero_le_two
      (inv_le_one_of_one_le₀ (KineticTransport.one_le_lorentzFactor c p)))

private lemma norm_fderiv_relativisticJacobian_le_six {c : WithTop ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (KineticTransport.relativisticJacobian c) p‖ ≤ 6 := by
  have hs := Real.sqrt_le_one.mpr (KineticTransport.invSpeedSq_le_one hc)
  have hγ : (KineticTransport.lorentzFactor c p)⁻¹ ^ 2 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr (KineticTransport.lorentzFactor_pos c p).le)
      (inv_le_one_of_one_le₀ (KineticTransport.one_le_lorentzFactor c p))
  calc ‖fderiv ℝ (KineticTransport.relativisticJacobian c) p‖
      ≤ 6 * Real.sqrt (KineticTransport.invSpeedSq c) *
          (KineticTransport.lorentzFactor c p)⁻¹ ^ 2 *
          min 1 (Real.sqrt (KineticTransport.invSpeedSq c) * ‖p‖) :=
        KineticTransport.norm_fderiv_relativisticJacobian_le c p
    _ ≤ 6 * 1 * 1 * 1 := by gcongr; exact min_le_left _ _
    _ = 6 := by ring

private lemma norm_timeAnchoredIntegrand_fst_le (hE : IsDecayingForceField α η₀ E)
    (c : WithTop ℝ) {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (hτ : t₀ ≤ τ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖(τ - t₀) • KineticTransport.relativisticJacobian c (charP c E τ t₀ z.1 z.2)
        (E τ (charX c E τ t₀ z.1 z.2))‖ ≤ 2 * η₀ * (1 + τ) ^ (-α) := by
  have h1τ : 0 < 1 + τ := by linarith
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ)]
  calc (τ - t₀) * ‖KineticTransport.relativisticJacobian c (charP c E τ t₀ z.1 z.2)
        (E τ (charX c E τ t₀ z.1 z.2))‖
      ≤ (1 + τ) * (‖KineticTransport.relativisticJacobian c (charP c E τ t₀ z.1 z.2)‖ *
          ‖E τ (charX c E τ t₀ z.1 z.2)‖) :=
        mul_le_mul (by linarith) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) h1τ.le
    _ ≤ (1 + τ) * (2 * (η₀ * (1 + τ) ^ (-(α + 1)))) := by
        gcongr
        · exact norm_relativisticJacobian_le_two c _
        · exact hE.norm_le (ht₀.trans hτ) _
    _ = 2 * η₀ * ((1 + τ) ^ (1 : ℝ) * (1 + τ) ^ (-(α + 1))) := by rw [Real.rpow_one]; ring
    _ = 2 * η₀ * (1 + τ) ^ (-α) := by
        rw [← Real.rpow_add h1τ, show (1 : ℝ) + -(α + 1) = -α by ring]

/-- Uniform value perturbation bound for `finiteWaveOp`:
$\|\mathcal{W}_c(t)(z) - z\| \le \eta_0 \bigl(\frac{4}{\alpha - 1} + \frac{1}{\alpha}\bigr)$
for all $t \ge 0$. -/
theorem norm_finiteWaveOp_sub_le (hα : 1 < α) (hE : IsDecayingForceField α η₀ E)
    (c : WithTop ℝ) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖finiteWaveOp c E t z - z‖ ≤ η₀ * (4 / (α - 1) + 1 / α) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hα0 : 0 < α := by linarith
  have hη0 : 0 ≤ η₀ := hE.nonneg
  have hfst : ‖(finiteWaveOp c E t z).1 - z.1‖ ≤ η₀ * (4 / (α - 1)) := by
    rw [finiteWaveOp_fst_eq hE.isCompactBoundedForceField c ht z, sub_sub_cancel_left, norm_neg]
    have hint_rhs : IntervalIntegrable (fun τ : ℝ ↦ 2 * η₀ * (1 + τ) ^ (-α)) volume 0 t :=
      (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun τ hτ ↦
        Or.inl (by dsimp; linarith [hτ.1]))).intervalIntegrable_of_Icc ht
    calc ‖∫ τ in (0 : ℝ)..t, τ • KineticTransport.relativisticJacobian c
            (charP c E τ 0 z.1 z.2) (E τ (charX c E τ 0 z.1 z.2))‖
        ≤ ∫ τ in (0 : ℝ)..t, 2 * η₀ * (1 + τ) ^ (-α) :=
          intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall fun τ hτ ↦ by
            simpa [sub_zero] using norm_timeAnchoredIntegrand_fst_le hE c le_rfl hτ.1.le z)
            hint_rhs
      _ = 2 * η₀ * ∫ τ in (0 : ℝ)..t, (1 + τ) ^ (-α) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * η₀ * ((1 + (0 : ℝ)) ^ (-(α - 1)) / (α - 1)) :=
          mul_le_mul_of_nonneg_left (intervalIntegral_one_add_rpow_neg_le hα le_rfl ht)
            (by positivity)
      _ = (2 / (α - 1)) * η₀ := by rw [add_zero, Real.one_rpow]; ring
      _ ≤ (4 / (α - 1)) * η₀ := mul_le_mul_of_nonneg_right (by gcongr; norm_num) hη0
      _ = η₀ * (4 / (α - 1)) := by ring
  have hsnd : ‖(finiteWaveOp c E t z).2 - z.2‖ ≤ η₀ / α := by
    rw [finiteWaveOp_apply, freeFlowInv_apply, ← charP_apply]
    exact norm_charP_sub_le hα hE c ht le_rfl z.1 z.2
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  have hsum : η₀ * (4 / (α - 1) + 1 / α) = η₀ * (4 / (α - 1)) + η₀ / α := by ring
  have h1_nn : 0 ≤ η₀ / α := div_nonneg hη0 hα0.le
  have h2_nn : 0 ≤ η₀ * (4 / (α - 1)) := by positivity
  exact max_le (hfst.trans (by linarith)) (hsnd.trans (by linarith))

private lemma hasDerivAt_prod_clm {Z E1 E2 : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    {A : ℝ → Z →L[ℝ] E1} {B : ℝ → Z →L[ℝ] E2} {A' : Z →L[ℝ] E1} {B' : Z →L[ℝ] E2} {τ : ℝ}
    (hA : HasDerivAt A A' τ) (hB : HasDerivAt B B' τ) :
    HasDerivAt (fun r ↦ (A r).prod (B r)) (A'.prod B') τ := by
  have h1 := ((ContinuousLinearMap.compL ℝ Z E1 (E1 × E2))
    (ContinuousLinearMap.inl ℝ E1 E2)).hasFDerivAt.comp_hasDerivAt τ hA
  have h2 := ((ContinuousLinearMap.compL ℝ Z E2 (E1 × E2))
    (ContinuousLinearMap.inr ℝ E1 E2)).hasFDerivAt.comp_hasDerivAt τ hB
  have h12 : HasDerivAt (fun r ↦ (ContinuousLinearMap.inl ℝ E1 E2).comp (A r) +
      (ContinuousLinearMap.inr ℝ E1 E2).comp (B r)) (A'.prod B') τ := by
    refine (h1.add h2).congr_deriv ?_; ext h <;> simp
  refine h12.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
  ext h <;> simp

private lemma continuous_prod_clm {X Z E1 E2 : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    {A : X → Z →L[ℝ] E1} {B : X → Z →L[ℝ] E2} (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x ↦ (A x).prod (B x)) := by
  have heq : (fun x ↦ (A x).prod (B x)) = fun x ↦
      (ContinuousLinearMap.inl ℝ E1 E2).comp (A x) +
        (ContinuousLinearMap.inr ℝ E1 E2).comp (B x) := by
    ext x h <;> simp
  rw [heq]
  exact (((ContinuousLinearMap.compL ℝ Z E1 (E1 × E2))
    (ContinuousLinearMap.inl ℝ E1 E2)).continuous.comp hA).add
    (((ContinuousLinearMap.compL ℝ Z E2 (E1 × E2))
      (ContinuousLinearMap.inr ℝ E1 E2)).continuous.comp hB)

private lemma fderiv_finiteWaveOp_eq (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (τ : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (finiteWaveOp c E τ) z =
      (((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
          (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            charFlow c E τ 0 w.1 w.2) z) -
        τ • (KineticTransport.relativisticJacobian c (charP c E τ 0 z.1 z.2)).comp
          ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
            (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
              charFlow c E τ 0 w.1 w.2) z))).prod
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
          (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            charFlow c E τ 0 w.1 w.2) z))) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let q := charFlow c E τ 0 z.1 z.2
  have h1 := (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt (x := q)
  have h2 := (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt (x := q)
  have hinv : HasFDerivAt (freeFlowInv c τ)
      (((ContinuousLinearMap.fst ℝ E3 E3) -
          τ • (KineticTransport.relativisticJacobian c q.2).comp
            (ContinuousLinearMap.snd ℝ E3 E3)).prod
        (ContinuousLinearMap.snd ℝ E3 E3)) q :=
    ((h1.sub (((KineticTransport.hasFDerivAt_relativisticVelocity c q.2).comp q h2).const_smul
      τ)).prodMk h2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [freeFlowInv_apply])
  have hc := (hinv.comp z
    ((contDiff_charFlow hE c τ 0).differentiable one_ne_zero z).hasFDerivAt).fderiv
  change fderiv ℝ (finiteWaveOp c E τ) z = _ at hc
  rw [hc]; refine ContinuousLinearMap.ext fun _ ↦ rfl

private def waveOpDerivRHS (c : WithTop ℝ)
    (E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  let E3 := EuclideanSpace ℝ (Fin 3)
  let DΦ := fderiv ℝ (fun w : E3 × E3 ↦ charFlow c E r 0 w.1 w.2) z
  let DX := (ContinuousLinearMap.fst ℝ E3 E3).comp DΦ
  let DP := (ContinuousLinearMap.snd ℝ E3 E3).comp DΦ
  ((-(r • (((fderiv ℝ (KineticTransport.relativisticJacobian c) (charP c E r 0 z.1 z.2)
          (E (max r 0) (charX c E r 0 z.1 z.2))).comp DP) +
        (KineticTransport.relativisticJacobian c (charP c E r 0 z.1 z.2)).comp
          ((fderiv ℝ (E (max r 0)) (charX c E r 0 z.1 z.2)).comp DX)))).prod
    ((fderiv ℝ (E (max r 0)) (charX c E r 0 z.1 z.2)).comp DX))

private lemma hasDerivAt_fderiv_finiteWaveOp (hE : IsCompactBoundedForceField E)
    (c : WithTop ℝ) (τ : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun r ↦ fderiv ℝ (finiteWaveOp c E r) z) (waveOpDerivRHS c E τ z) τ := by
  let E3 := EuclideanSpace ℝ (Fin 3); let Z := E3 × E3
  let f1 := ContinuousLinearMap.fst ℝ E3 E3; let f2 := ContinuousLinearMap.snd ℝ E3 E3
  let DΦ : ℝ → Z →L[ℝ] Z := fun r ↦ fderiv ℝ (fun w : Z ↦ charFlow c E r 0 w.1 w.2) z
  let DX : ℝ → Z →L[ℝ] E3 := fun r ↦ f1.comp (DΦ r)
  let DP : ℝ → Z →L[ℝ] E3 := fun r ↦ f2.comp (DΦ r)
  have hdΦ := hasDerivAt_fderiv_charFlow hE c 0 τ z
  have hvf : fderiv ℝ (charVecField c E τ) (charFlow c E τ 0 z.1 z.2) =
      ((KineticTransport.relativisticJacobian c (charP c E τ 0 z.1 z.2)).comp f2).prod
        ((fderiv ℝ (E (max τ 0)) (charX c E τ 0 z.1 z.2)).comp f1) :=
    (((KineticTransport.hasFDerivAt_relativisticVelocity c _).comp _ f2.hasFDerivAt).prodMk
      (((hE.contDiff (le_max_right τ 0)).differentiable one_ne_zero _).hasFDerivAt.comp _
        f1.hasFDerivAt)).fderiv
  have hdDX : HasDerivAt DX
      ((KineticTransport.relativisticJacobian c (charP c E τ 0 z.1 z.2)).comp (DP τ)) τ := by
    refine (((ContinuousLinearMap.compL ℝ Z Z E3) f1).hasFDerivAt.comp_hasDerivAt τ
      hdΦ).congr_deriv ?_
    rw [hvf]; refine ContinuousLinearMap.ext fun _ ↦ rfl
  have hdDP : HasDerivAt DP
      ((fderiv ℝ (E (max τ 0)) (charX c E τ 0 z.1 z.2)).comp (DX τ)) τ := by
    refine (((ContinuousLinearMap.compL ℝ Z Z E3) f2).hasFDerivAt.comp_hasDerivAt τ
      hdΦ).congr_deriv ?_
    rw [hvf]; refine ContinuousLinearMap.ext fun _ ↦ rfl
  have hdJ := (((KineticTransport.contDiff_relativisticJacobian c).differentiable (by simp)
    _).hasFDerivAt).comp_hasDerivAt τ (hasDerivAt_charP hE c τ 0 z.1 z.2)
  have hdJDP := hdJ.clm_comp hdDP
  have hd_fst := hdDX.sub ((hasDerivAt_id τ).smul hdJDP)
  refine (hasDerivAt_prod_clm hd_fst hdDP).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ fderiv_finiteWaveOp_eq hE c r z) |>.congr_deriv ?_
  refine ContinuousLinearMap.ext fun h ↦ Prod.ext ?_ rfl
  dsimp only [waveOpDerivRHS, f1, f2, DX, DP, DΦ, id_eq, Function.comp_apply]
  simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply, neg_apply, smul_apply, one_smul]
  abel

private lemma norm_prod_clm_le {Z E1 E2 : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    (A : Z →L[ℝ] E1) (B : Z →L[ℝ] E2) : ‖A.prod B‖ ≤ max ‖A‖ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg A)) fun h ↦ ?_
  rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
  exact max_le ((ContinuousLinearMap.le_opNorm A h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h)))
    ((ContinuousLinearMap.le_opNorm B h).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg h)))

private lemma norm_waveOpDerivRHS_le {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hE : IsDecayingForceField α η₀ E) {τ : ℝ} (hτ : 0 ≤ τ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖waveOpDerivRHS c E τ z‖ ≤
      10 * η₀ * (1 + τ) ^ (-α) *
        (1 + ‖fderiv ℝ (finiteWaveOp c E τ) z -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))‖) := by
  let E3 := EuclideanSpace ℝ (Fin 3); let Z := E3 × E3
  let DW := fderiv ℝ (finiteWaveOp c E τ) z; let U := DW - ContinuousLinearMap.id ℝ Z
  let DΦ := fderiv ℝ (fun w : Z ↦ charFlow c E τ 0 w.1 w.2) z
  let DX := (ContinuousLinearMap.fst ℝ E3 E3).comp DΦ
  let DP := (ContinuousLinearMap.snd ℝ E3 E3).comp DΦ
  let Xτ := charX c E τ 0 z.1 z.2; let Pτ := charP c E τ 0 z.1 z.2
  have h1τ : 1 ≤ 1 + τ := by linarith
  have h1τ_pos : 0 < 1 + τ := by linarith
  have hη_nn : 0 ≤ η₀ := hE.nonneg
  have hnfst : ‖ContinuousLinearMap.fst ℝ E3 E3‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simpa using norm_fst_le w
  have hnsnd : ‖ContinuousLinearMap.snd ℝ E3 E3‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simpa using norm_snd_le w
  have hDW_norm : ‖DW‖ ≤ 1 + ‖U‖ := by
    calc ‖DW‖ = ‖ContinuousLinearMap.id ℝ Z + U‖ := by simp [U]
      _ ≤ ‖ContinuousLinearMap.id ℝ Z‖ + ‖U‖ := norm_add_le _ _
      _ ≤ 1 + ‖U‖ := add_le_add ContinuousLinearMap.norm_id_le le_rfl
  have hDW_eq := fderiv_finiteWaveOp_eq hE.isCompactBoundedForceField c τ z
  have hDP_eq : DP = (ContinuousLinearMap.snd ℝ E3 E3).comp DW := by
    dsimp [DW]; rw [hDW_eq]; refine ContinuousLinearMap.ext fun _ ↦ rfl
  have hDX_eq : DX = (ContinuousLinearMap.fst ℝ E3 E3).comp DW +
      τ • (KineticTransport.relativisticJacobian c Pτ).comp DP := by
    dsimp [DW, Pτ]; rw [hDW_eq]; refine ContinuousLinearMap.ext fun h ↦ ?_
    change DX h = (DX h - τ • (KineticTransport.relativisticJacobian c (charP c E τ 0 z.1 z.2))
      (DP h)) + τ • (KineticTransport.relativisticJacobian c (charP c E τ 0 z.1 z.2)) (DP h)
    rw [sub_add_cancel]
  have hDP_le : ‖DP‖ ≤ 1 + ‖U‖ := by
    rw [hDP_eq]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hnsnd).trans hDW_norm)
  have hDX_le : ‖DX‖ ≤ 2 * (1 + τ) * (1 + ‖U‖) := by
    rw [hDX_eq]
    have h1 : ‖(ContinuousLinearMap.fst ℝ E3 E3).comp DW‖ ≤ 1 + ‖U‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hnfst).trans hDW_norm)
    have h2 : ‖τ • (KineticTransport.relativisticJacobian c Pτ).comp DP‖ ≤ 2 * τ * (1 + ‖U‖) := by
      rw [norm_smul, Real.norm_of_nonneg hτ]
      calc τ * ‖(KineticTransport.relativisticJacobian c Pτ).comp DP‖
          ≤ τ * (‖KineticTransport.relativisticJacobian c Pτ‖ * ‖DP‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hτ
        _ ≤ τ * (2 * (1 + ‖U‖)) := mul_le_mul_of_nonneg_left
            (mul_le_mul (norm_relativisticJacobian_le_two c Pτ) hDP_le (norm_nonneg _) zero_le_two)
            hτ
        _ = 2 * τ * (1 + ‖U‖) := by ring
    exact (norm_add_le _ _).trans (by nlinarith [norm_nonneg U])
  dsimp only [waveOpDerivRHS]; rw [max_eq_left hτ]
  have hDA_E : ‖fderiv ℝ (KineticTransport.relativisticJacobian c) Pτ (E τ Xτ)‖ ≤
      6 * η₀ * (1 + τ) ^ (-(α + 1)) :=
    (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul
      (norm_fderiv_relativisticJacobian_le_six hc Pτ) (hE.norm_le hτ Xτ)
      (norm_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl))
  have hDE_DX : ‖(fderiv ℝ (E τ) Xτ).comp DX‖ ≤ 2 * η₀ * (1 + τ) ^ (-(α + 1)) * (1 + ‖U‖) := by
    calc ‖(fderiv ℝ (E τ) Xτ).comp DX‖
        ≤ ‖fderiv ℝ (E τ) Xτ‖ * ‖DX‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (η₀ * (1 + τ) ^ (-(α + 2))) * (2 * (1 + τ) * (1 + ‖U‖)) :=
          mul_le_mul (hE.norm_fderiv_le hτ Xτ) hDX_le (norm_nonneg _) (by positivity)
      _ = 2 * η₀ * ((1 + τ) ^ (1 : ℝ) * (1 + τ) ^ (-(α + 2))) * (1 + ‖U‖) := by
          rw [Real.rpow_one]; ring
      _ = 2 * η₀ * (1 + τ) ^ (-(α + 1)) * (1 + ‖U‖) := by
          rw [← Real.rpow_add h1τ_pos, show (1 : ℝ) + -(α + 2) = -(α + 1) by ring]
  have hterm1 : ‖-(τ • (((fderiv ℝ (KineticTransport.relativisticJacobian c) Pτ
          (E τ Xτ)).comp DP) +
        (KineticTransport.relativisticJacobian c Pτ).comp
          ((fderiv ℝ (E τ) Xτ).comp DX)))‖ ≤
      10 * η₀ * (1 + τ) ^ (-α) * (1 + ‖U‖) := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hτ]
    have ha := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hDA_E hDP_le (norm_nonneg _) (by positivity))
    have hb : ‖(KineticTransport.relativisticJacobian c Pτ).comp
        ((fderiv ℝ (E τ) Xτ).comp DX)‖ ≤ 4 * η₀ * (1 + τ) ^ (-(α + 1)) * (1 + ‖U‖) := by
      calc ‖(KineticTransport.relativisticJacobian c Pτ).comp ((fderiv ℝ (E τ) Xτ).comp DX)‖
          ≤ ‖KineticTransport.relativisticJacobian c Pτ‖ * ‖(fderiv ℝ (E τ) Xτ).comp DX‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 2 * (2 * η₀ * (1 + τ) ^ (-(α + 1)) * (1 + ‖U‖)) :=
            mul_le_mul (norm_relativisticJacobian_le_two c Pτ) hDE_DX (norm_nonneg _) zero_le_two
        _ = 4 * η₀ * (1 + τ) ^ (-(α + 1)) * (1 + ‖U‖) := by ring
    calc τ * ‖((fderiv ℝ (KineticTransport.relativisticJacobian c) Pτ (E τ Xτ)).comp DP) +
            (KineticTransport.relativisticJacobian c Pτ).comp ((fderiv ℝ (E τ) Xτ).comp DX)‖
        ≤ (1 + τ) * (10 * η₀ * (1 + τ) ^ (-(α + 1)) * (1 + ‖U‖)) :=
          mul_le_mul (by linarith) ((norm_add_le _ _).trans (by linarith))
            (norm_nonneg _) h1τ_pos.le
      _ = 10 * η₀ * ((1 + τ) ^ (1 : ℝ) * (1 + τ) ^ (-(α + 1))) * (1 + ‖U‖) := by
          rw [Real.rpow_one]; ring
      _ = 10 * η₀ * (1 + τ) ^ (-α) * (1 + ‖U‖) := by
          rw [← Real.rpow_add h1τ_pos, show (1 : ℝ) + -(α + 1) = -α by ring]
  have hterm2 : ‖(fderiv ℝ (E τ) Xτ).comp DX‖ ≤ 10 * η₀ * (1 + τ) ^ (-α) * (1 + ‖U‖) := by
    have hpow := Real.rpow_le_rpow_of_exponent_le h1τ (by linarith : -(α + 1) ≤ -α)
    have hnn : 0 ≤ η₀ * (1 + τ) ^ (-α) * (1 + ‖U‖) := by positivity
    calc ‖(fderiv ℝ (E τ) Xτ).comp DX‖
        ≤ 2 * η₀ * (1 + τ) ^ (-(α + 1)) * (1 + ‖U‖) := hDE_DX
      _ ≤ 2 * η₀ * (1 + τ) ^ (-α) * (1 + ‖U‖) := by gcongr
      _ ≤ 10 * η₀ * (1 + τ) ^ (-α) * (1 + ‖U‖) := by linarith
  exact (norm_prod_clm_le _ _).trans (max_le hterm1 hterm2)

private lemma continuous_waveOpDerivRHS (hE : IsCompactBoundedForceField E) (c : WithTop ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun r : ℝ ↦ waveOpDerivRHS c E r z) := by
  let E3 := EuclideanSpace ℝ (Fin 3); let Z := E3 × E3
  let DΦ : ℝ → Z →L[ℝ] Z := fun r ↦ fderiv ℝ (fun w : Z ↦ charFlow c E r 0 w.1 w.2) z
  have hDΦ_cont : Continuous DΦ :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_fderiv_charFlow hE c 0 r z).continuousAt
  have hDX_cont := ((ContinuousLinearMap.compL ℝ Z Z E3)
    (ContinuousLinearMap.fst ℝ E3 E3)).continuous.comp hDΦ_cont
  have hDP_cont := ((ContinuousLinearMap.compL ℝ Z Z E3)
    (ContinuousLinearMap.snd ℝ E3 E3)).continuous.comp hDΦ_cont
  have hX_cont : Continuous (fun r : ℝ ↦ charX c E r 0 z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_charX hE c r 0 z.1 z.2).continuousAt
  have hP_cont : Continuous (fun r : ℝ ↦ charP c E r 0 z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_charP hE c r 0 z.1 z.2).continuousAt
  have hEm_cont : Continuous (fun r : ℝ ↦ E (max r 0) (charX c E r 0 z.1 z.2)) :=
    hE.continuous_clamp.comp (continuous_id.prodMk hX_cont)
  have hDE_cont : Continuous (fun r : ℝ ↦ fderiv ℝ (E (max r 0)) (charX c E r 0 z.1 z.2)) :=
    hE.continuous_fderiv_clamp.comp (continuous_id.prodMk hX_cont)
  have hJ_cont := (KineticTransport.contDiff_relativisticJacobian c).continuous.comp hP_cont
  have hDJ_cont :=
    ((KineticTransport.contDiff_relativisticJacobian c).continuous_fderiv (by simp)).comp hP_cont
  have h1 := (hDJ_cont.clm_apply hEm_cont).clm_comp hDP_cont
  have h2 := hDE_cont.clm_comp hDX_cont
  exact continuous_prod_clm (continuous_id.smul (h1.add (hJ_cont.clm_comp h2))).neg h2

private lemma norm_fderiv_finiteWaveOp_sub_id_le_raw {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hE : IsDecayingForceField α η₀ E) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (finiteWaveOp c E t) z -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))‖ ≤
      (10 * η₀ * min t (1 / (α - 1))) * Real.exp (10 * η₀ / (α - 1)) := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  have hE_cb := hE.isCompactBoundedForceField
  have hη_nn : 0 ≤ η₀ := hE.nonneg; have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let U : ℝ → Z →L[ℝ] Z := fun r ↦ fderiv ℝ (finiteWaveOp c E r) z - ContinuousLinearMap.id ℝ Z
  have hU0 : U 0 = 0 := by
    dsimp [U]; rw [show finiteWaveOp c E 0 = id from funext (finiteWaveOp_zero c E),
      fderiv_id, sub_self]
  have hU'_cont := continuous_waveOpDerivRHS hE_cb c z
  let k : ℝ → ℝ := fun r ↦ 10 * η₀ * (max (1 + r) 1) ^ (-α)
  have hk_cont : Continuous k :=
    continuous_const.mul (((continuous_const.add continuous_id).max continuous_const).rpow_const
      fun _ ↦ Or.inl (by positivity))
  let K : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, k r
  let φ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, ‖waveOpDerivRHS c E r z‖
  have hU_le_φ : ∀ s : ℝ, 0 ≤ s → ‖U s‖ ≤ φ s := fun s hs ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ (hasDerivAt_fderiv_finiteWaveOp hE_cb c r z).sub_const
        (ContinuousLinearMap.id ℝ Z))
      (hU'_cont.intervalIntegrable 0 s)
    change ∫ y in (0 : ℝ)..s, waveOpDerivRHS c E y z = U s - U 0 at hftc
    rw [hU0, sub_zero] at hftc; rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm hs
  let ψ : ℝ → ℝ := fun s ↦ (1 + φ s) * Real.exp (-K s)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ
      ((‖waveOpDerivRHS c E s z‖ - k s * (1 + φ s)) * Real.exp (-K s)) s := fun s ↦ by
    dsimp only [ψ, φ, K]
    refine (((hasDerivAt_const s (1 : ℝ)).add
      ((hU'_cont.norm.integral_hasStrictDerivAt 0 s).hasDerivAt)).mul
      ((hk_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.neg.exp)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.neg_apply, zero_add]; ring
  have hψ_anti : AntitoneOn ψ (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ_deriv s).hasDerivWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs; have hs1 : 0 ≤ 1 + s := by linarith [hs.le]
    have hk_eq : k s = 10 * η₀ * (1 + s) ^ (-α) := by
      simp only [k, max_eq_left (by linarith [hs.le] : (1 : ℝ) ≤ 1 + s)]
    have hbound : ‖waveOpDerivRHS c E s z‖ ≤ k s * (1 + φ s) := by
      rw [hk_eq]
      exact (norm_waveOpDerivRHS_le hc hE hs.le z).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hU_le_φ s hs.le)) (by positivity))
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbound) (Real.exp_pos _).le
  have hψ_le : ψ t ≤ ψ 0 := hψ_anti (le_rfl : (0 : ℝ) ≤ 0) ht ht
  simp only [ψ, φ, K, intervalIntegral.integral_same, add_zero, neg_zero, Real.exp_zero,
    mul_one] at hψ_le
  have hφ_bound : 1 + φ t ≤ Real.exp (K t) := by
    have hmul := mul_le_mul_of_nonneg_right hψ_le (Real.exp_pos (K t)).le
    dsimp only [φ] at *; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_one, one_mul] at hmul; exact hmul
  have hcongr : K t = 10 * η₀ * ∫ r in (0 : ℝ)..t, (1 + r) ^ (-α) := by
    dsimp [K]; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht] at hr; simp [k, max_eq_left (by linarith [hr.1] : (1 : ℝ) ≤ 1 + r)]
  have hKt_le : K t ≤ 10 * η₀ / (α - 1) := by
    rw [hcongr]
    exact ((mul_le_mul_of_nonneg_left (intervalIntegral_one_add_rpow_neg_le hα le_rfl ht)
      (by positivity)).trans_eq (by rw [add_zero, Real.one_rpow]; ring))
  have hKt_lin : K t ≤ 10 * η₀ * t := by
    rw [hcongr]
    have hcont : ContinuousOn (fun r : ℝ ↦ (1 + r) ^ (-α)) (Set.Icc 0 t) :=
      (continuousOn_const.add continuousOn_id).rpow_const fun r hr ↦
        Or.inl (by dsimp; linarith [hr.1])
    have hint := intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable_of_Icc ht)
      (intervalIntegrable_const (μ := volume)) fun r hr ↦
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hr.1]) (by linarith)
    simpa using mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ 10 * η₀)
  have hKt_min : K t ≤ 10 * η₀ * min t (1 / (α - 1)) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]; exact le_min hKt_lin (hKt_le.trans_eq (by ring))
  have hexp_sub : Real.exp (K t) - 1 ≤ K t * Real.exp (K t) := by
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-K t)) (Real.exp_pos (K t)).le
    rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith
  calc ‖U t‖ ≤ φ t := hU_le_φ t ht
    _ ≤ Real.exp (K t) - 1 := by linarith
    _ ≤ K t * Real.exp (K t) := hexp_sub
    _ ≤ (10 * η₀ * min t (1 / (α - 1))) * Real.exp (10 * η₀ / (α - 1)) :=
        mul_le_mul hKt_min (Real.exp_le_exp.mpr hKt_le) (Real.exp_pos _).le (by positivity)

/-- Refined small-time Jacobian perturbation bound for `finiteWaveOp` when $1 < \alpha \le 2$:
$\|D_{(x, p)}\mathcal{W}_c(t)(z) - I\| \le C_W(\alpha)\,\eta_0\,\min\{t, 1\}$ for all $t \ge 0$. -/
theorem norm_fderiv_finiteWaveOp_sub_id_le_min {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hα2 : α ≤ 2) (hη : η₀ ≤ α) (hE : IsDecayingForceField α η₀ E) {t : ℝ}
    (ht : 0 ≤ t) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (finiteWaveOp c E t) z -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))‖ ≤
      waveOpDerivConst α * η₀ * min t 1 := by
  have hη_nn : 0 ≤ η₀ := hE.nonneg; have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hmin : min t (1 / (α - 1)) ≤ min t 1 / (α - 1) := by
    rcases le_total t 1 with ht1 | ht1
    · rw [min_eq_left ht1]; exact (min_le_left _ _).trans
        ((le_div_iff₀ hα1).mpr (mul_le_of_le_one_right ht (by linarith)))
    · rw [min_eq_right ht1]; exact min_le_right _ _
  calc ‖fderiv ℝ (finiteWaveOp c E t) z - ContinuousLinearMap.id ℝ _‖
      ≤ (10 * η₀ * min t (1 / (α - 1))) * Real.exp (10 * η₀ / (α - 1)) :=
        norm_fderiv_finiteWaveOp_sub_id_le_raw hc hα hE ht z
    _ ≤ (10 * η₀ * (min t 1 / (α - 1))) * Real.exp (10 * α / (α - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmin (by positivity))
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hα1.le))
          (Real.exp_pos _).le (by positivity)
    _ = waveOpDerivConst α * η₀ * min t 1 := by rw [waveOpDerivConst_apply]; ring

/-- Uniform Jacobian perturbation bound for `finiteWaveOp`: for $1 \le c$, $1 < \alpha$,
and $\eta_0 \le \alpha$,
$\|D_{(x, p)}\mathcal{W}_c(t)(z) - I\| \le C_W(\alpha)\,\eta_0$ for all $t \ge 0$ and
$z \in \mathbb{R}^3 \times \mathbb{R}^3$. -/
theorem norm_fderiv_finiteWaveOp_sub_id_le {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hη : η₀ ≤ α) (hE : IsDecayingForceField α η₀ E) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (finiteWaveOp c E t) z -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))‖ ≤
      waveOpDerivConst α * η₀ := by
  have hη_nn : 0 ≤ η₀ := hE.nonneg; have hα1 : 0 < α - 1 := sub_pos.mpr hα
  calc ‖fderiv ℝ (finiteWaveOp c E t) z - ContinuousLinearMap.id ℝ _‖
      ≤ (10 * η₀ * min t (1 / (α - 1))) * Real.exp (10 * η₀ / (α - 1)) :=
        norm_fderiv_finiteWaveOp_sub_id_le_raw hc hα hE ht z
    _ ≤ (10 * η₀ / (α - 1)) * Real.exp (10 * α / (α - 1)) := mul_le_mul
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by ring))
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hα1.le))
        (Real.exp_pos _).le (by positivity)
    _ = waveOpDerivConst α * η₀ := by rw [waveOpDerivConst_apply]; ring

/-- Uniform value perturbation bound for `finiteWaveOpInv`:
$\|\mathcal{W}_c(t)^{-1}(z) - z\| \le \eta_0 \bigl(\frac{4}{\alpha - 1} + \frac{1}{\alpha}\bigr)$
for all $t \ge 0$. -/
theorem norm_finiteWaveOpInv_sub_le (hα : 1 < α) (hE : IsDecayingForceField α η₀ E)
    (c : WithTop ℝ) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖finiteWaveOpInv c E t z - z‖ ≤ η₀ * (4 / (α - 1) + 1 / α) := by
  have hw := finiteWaveOp_finiteWaveOpInv hE.isCompactBoundedForceField c t z
  calc ‖finiteWaveOpInv c E t z - z‖ = ‖finiteWaveOp c E t _ - _‖ := by rw [hw, norm_sub_rev]
    _ ≤ η₀ * (4 / (α - 1) + 1 / α) := norm_finiteWaveOp_sub_le hα hE c ht _

private lemma norm_sub_id_of_comp_eq_id {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A B : Z →L[ℝ] Z} (hAB : A.comp B = ContinuousLinearMap.id ℝ Z)
    (hA : ‖A - ContinuousLinearMap.id ℝ Z‖ ≤ 1 / 2) :
    ‖B - ContinuousLinearMap.id ℝ Z‖ ≤ 2 * ‖A - ContinuousLinearMap.id ℝ Z‖ := by
  have hB_eq : B - ContinuousLinearMap.id ℝ Z = (ContinuousLinearMap.id ℝ Z - A).comp B := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, hAB]
  have hB_norm : ‖B‖ ≤ 2 := by
    have htri : ‖B‖ ≤ 1 + ‖B - ContinuousLinearMap.id ℝ Z‖ :=
      (norm_add_le (ContinuousLinearMap.id ℝ Z) (B - ContinuousLinearMap.id ℝ Z)).trans'
        (by simp) |>.trans (add_le_add ContinuousLinearMap.norm_id_le le_rfl)
    have hstep : ‖B - ContinuousLinearMap.id ℝ Z‖ ≤ (1 / 2) * ‖B‖ := by
      rw [hB_eq]; refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    linarith
  rw [hB_eq]; refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; rw [norm_sub_rev]
  exact (mul_le_mul_of_nonneg_left hB_norm (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- Uniform Jacobian perturbation bound for `finiteWaveOpInv`: when
`waveOpDerivConst α * η₀ ≤ 1 / 2`,
$\|D_{(x, p)}(\mathcal{W}_c(t)^{-1})(z) - I\| \le 2 C_W(\alpha)\,\eta_0$ for all $t \ge 0$. -/
theorem norm_fderiv_finiteWaveOpInv_sub_id_le {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hE : IsDecayingForceField α η₀ E) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (finiteWaveOpInv c E t) z -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))‖ ≤
      2 * waveOpDerivConst α * η₀ := by
  have hE_cb := hE.isCompactBoundedForceField; set w := finiteWaveOpInv c E t z
  have hd_comp : (fderiv ℝ (finiteWaveOp c E t) w).comp (fderiv ℝ (finiteWaveOpInv c E t) z) =
      ContinuousLinearMap.id ℝ _ := by
    have hc' := fderiv_comp z ((contDiff_finiteWaveOp hE_cb c t).differentiable one_ne_zero w)
      ((contDiff_finiteWaveOpInv hE_cb c t).differentiable one_ne_zero z)
    rw [show finiteWaveOp c E t ∘ finiteWaveOpInv c E t = id from
      funext (finiteWaveOp_finiteWaveOpInv hE_cb c t), fderiv_id] at hc'; exact hc'.symm
  exact (norm_sub_id_of_comp_eq_id hd_comp ((norm_fderiv_finiteWaveOp_sub_id_le hc hα hη hE ht
    w).trans hsmall)).trans <| (mul_le_mul_of_nonneg_left (norm_fderiv_finiteWaveOp_sub_id_le hc
    hα hη hE ht w) zero_le_two).trans_eq (by ring)

/-- Uniform operator-norm bound `‖fderiv ℝ (finiteWaveOpInv c E t) z‖ ≤ 2` under
`waveOpDerivConst α * η₀ ≤ 1 / 2`. -/
theorem norm_fderiv_finiteWaveOpInv_le {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hE : IsDecayingForceField α η₀ E) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (finiteWaveOpInv c E t) z‖ ≤ 2 := by
  have hsub : ‖fderiv ℝ (finiteWaveOpInv c E t) z - ContinuousLinearMap.id ℝ _‖ ≤ 1 :=
    (norm_fderiv_finiteWaveOpInv_sub_id_le hc hα hη hsmall hE ht z).trans (by linarith)
  simpa using (norm_add_le (ContinuousLinearMap.id ℝ _)
    (fderiv ℝ (finiteWaveOpInv c E t) z - ContinuousLinearMap.id ℝ _)).trans
    ((add_le_add ContinuousLinearMap.norm_id_le hsub).trans (by norm_num))

end FiniteWaveOpAlmostIdentity

/-! ### 3. Limiting Classical Wave Operator and Its Inverse (`(3.6)`--`(3.10)`) -/

section LimitingWaveOperator

variable {α η₀ : ℝ} {E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

private lemma tendsto_neg_rpow_div {β : ℝ} (hβ : 1 < β) :
    Tendsto (fun r : ℝ ↦ -((1 + r) ^ (-(β - 1)) / (β - 1))) atTop (𝓝 0) := by
  have hrpow := (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).comp
    ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)
  simpa using (hrpow.div_const (β - 1)).neg

private lemma integrableOn_Ioi_one_add_rpow_neg {β a : ℝ} (hβ : 1 < β) (ha : 0 ≤ a) :
    IntegrableOn (fun τ : ℝ ↦ (1 + τ) ^ (-β)) (Set.Ioi a) volume :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun τ hτ ↦ hasDerivAt_neg_rpow_div hβ (ha.trans (Set.mem_Ici.mp hτ)))
    (fun τ hτ ↦ Real.rpow_nonneg (by linarith [(Set.mem_Ioi.mp hτ).le]) _)
    (tendsto_neg_rpow_div hβ)

private lemma setIntegral_Ioi_one_add_rpow_neg {β a : ℝ} (hβ : 1 < β) (ha : 0 ≤ a) :
    ∫ τ in Set.Ioi a, (1 + τ) ^ (-β) = (1 + a) ^ (-(β - 1)) / (β - 1) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun τ hτ ↦ hasDerivAt_neg_rpow_div hβ (ha.trans (Set.mem_Ici.mp hτ)))
    (fun τ hτ ↦ Real.rpow_nonneg (by linarith [(Set.mem_Ioi.mp hτ).le]) _)
    (tendsto_neg_rpow_div hβ)]
  ring

/-- Improper Bochner integrability on $(0, \infty)$ of the spatial integrand
$\tau \mapsto \tau \mathbb{A}_c(\mathcal{P}_c(\tau, 0, x, p)) E(\tau, \mathcal{X}_c(\tau, 0, x, p))$
in `limitingWaveOp`. -/
theorem integrableOn_limitingWaveOp_fst (hα : 1 < α) (hE : IsDecayingForceField α η₀ E)
    (c : WithTop ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun τ : ℝ ↦ τ • KineticTransport.relativisticJacobian c
      (charP c E τ 0 z.1 z.2) (E τ (charX c E τ 0 z.1 z.2))) (Set.Ioi 0) volume := by
  have hE_cb := hE.isCompactBoundedForceField
  have hX : Continuous (fun τ : ℝ ↦ charX c E τ 0 z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charX hE_cb c τ 0 z.1 z.2).continuousAt
  have hP : Continuous (fun τ : ℝ ↦ charP c E τ 0 z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charP hE_cb c τ 0 z.1 z.2).continuousAt
  have hcont : Continuous (fun τ : ℝ ↦ τ • KineticTransport.relativisticJacobian c
      (charP c E τ 0 z.1 z.2) (E τ (charX c E τ 0 z.1 z.2))) :=
    continuous_id.smul (((KineticTransport.contDiff_relativisticJacobian c).continuous.comp
      hP).clm_apply (hE.continuous.comp (continuous_id.prodMk hX)))
  refine ((integrableOn_Ioi_one_add_rpow_neg hα le_rfl).const_mul (2 * η₀)).mono'
    hcont.aestronglyMeasurable.restrict ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun τ hτ ↦ by
        simpa [sub_zero] using
          norm_timeAnchoredIntegrand_fst_le hE c le_rfl (Set.mem_Ioi.mp hτ).le z))

/-- Improper Bochner integrability on $(0, \infty)$ of the momentum integrand
$\tau \mapsto E(\tau, \mathcal{X}_c(\tau, 0, x, p))$ in `limitingWaveOp`. -/
theorem integrableOn_limitingWaveOp_snd (hα : 1 < α) (hE : IsDecayingForceField α η₀ E)
    (c : WithTop ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun τ : ℝ ↦ E τ (charX c E τ 0 z.1 z.2)) (Set.Ioi 0) volume := by
  have hX : Continuous (fun τ : ℝ ↦ charX c E τ 0 z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      (hasDerivAt_charX hE.isCompactBoundedForceField c τ 0 z.1 z.2).continuousAt
  refine ((integrableOn_Ioi_one_add_rpow_neg (by linarith : 1 < α + 1) le_rfl).const_mul
    η₀).mono' (hE.continuous.comp (continuous_id.prodMk hX)).aestronglyMeasurable.restrict ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr
    (ae_of_all _ fun τ hτ ↦ hE.norm_le (Set.mem_Ioi.mp hτ).le _)

private lemma setIntegral_Ioi_zero_sub_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} (hf : IntegrableOn f (Set.Ioi 0) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in Set.Ioi (0 : ℝ), f τ) - (∫ τ in (0 : ℝ)..t, f τ) = ∫ τ in Set.Ioi t, f τ := by
  rw [intervalIntegral.integral_of_le ht]
  have hsplit := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi ht))
  rw [Set.Ioc_union_Ioi_eq_Ioi ht] at hsplit; exact (eq_sub_of_add_eq' hsplit.symm).symm

/-- Sharp uniform convergence rate (repaired exponent $(1 + t)^{-(\alpha - 1)}$) of
$\mathcal{W}_c(t)$ to $\mathcal{W}_c^+$:
$\|\mathcal{W}_c(t)(z) - \mathcal{W}_c^+(z)\| \le
(4 / (\alpha - 1) + 1 / \alpha)\,\eta_0\,(1 + t)^{-(\alpha - 1)}$ for all $t \ge 0$. -/
theorem norm_finiteWaveOp_sub_limitingWaveOp_le (hα : 1 < α) (hE : IsDecayingForceField α η₀ E)
    (c : WithTop ℝ) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖finiteWaveOp c E t z - limitingWaveOp c E z‖ ≤
      (4 / (α - 1) + 1 / α) * η₀ * (1 + t) ^ (-(α - 1)) := by
  have hE_cb := hE.isCompactBoundedForceField
  have hα1 : 0 < α - 1 := sub_pos.mpr hα; have hα0 : 0 < α := by linarith
  have hη0 : 0 ≤ η₀ := hE.nonneg
  have hfst : ‖(finiteWaveOp c E t z).1 - (limitingWaveOp c E z).1‖ ≤
      (4 / (α - 1)) * η₀ * (1 + t) ^ (-(α - 1)) := by
    rw [finiteWaveOp_fst_eq hE_cb c ht z, limitingWaveOp_apply, sub_sub_sub_cancel_left,
      setIntegral_Ioi_zero_sub_intervalIntegral (integrableOn_limitingWaveOp_fst hα hE c z) ht]
    calc ‖∫ τ in Set.Ioi t, τ • KineticTransport.relativisticJacobian c
            (charP c E τ 0 z.1 z.2) (E τ (charX c E τ 0 z.1 z.2))‖
        ≤ ∫ τ in Set.Ioi t, 2 * η₀ * (1 + τ) ^ (-α) :=
          norm_integral_le_of_norm_le ((integrableOn_Ioi_one_add_rpow_neg hα ht).const_mul (2 * η₀))
            ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun τ hτ ↦ by
              simpa [sub_zero] using norm_timeAnchoredIntegrand_fst_le hE c le_rfl
                (ht.trans (Set.mem_Ioi.mp hτ).le) z))
      _ = (2 / (α - 1)) * η₀ * (1 + t) ^ (-(α - 1)) := by
          rw [MeasureTheory.integral_const_mul, setIntegral_Ioi_one_add_rpow_neg hα ht]; ring
      _ ≤ (4 / (α - 1)) * η₀ * (1 + t) ^ (-(α - 1)) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by gcongr; norm_num) hη0) (Real.rpow_nonneg (by linarith) _)
  have hsnd : ‖(finiteWaveOp c E t z).2 - (limitingWaveOp c E z).2‖ ≤
      (1 / α) * η₀ * (1 + t) ^ (-(α - 1)) := by
    rw [finiteWaveOp_snd_eq hE_cb c ht z, limitingWaveOp_apply, add_sub_add_left_eq_sub,
      ← neg_sub, norm_neg,
      setIntegral_Ioi_zero_sub_intervalIntegral (integrableOn_limitingWaveOp_snd hα hE c z) ht]
    have hα_plus : 1 < α + 1 := by linarith
    calc ‖∫ τ in Set.Ioi t, E τ (charX c E τ 0 z.1 z.2)‖
        ≤ ∫ τ in Set.Ioi t, η₀ * (1 + τ) ^ (-(α + 1)) :=
          norm_integral_le_of_norm_le ((integrableOn_Ioi_one_add_rpow_neg hα_plus ht).const_mul η₀)
            ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun τ hτ ↦
              hE.norm_le (ht.trans (Set.mem_Ioi.mp hτ).le) _))
      _ = (1 / α) * η₀ * (1 + t) ^ (-α) := by
          rw [MeasureTheory.integral_const_mul, setIntegral_Ioi_one_add_rpow_neg hα_plus ht,
            show α + 1 - 1 = α by ring]; ring
      _ ≤ (1 / α) * η₀ * (1 + t) ^ (-(α - 1)) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  have h1_nn : 0 ≤ (4 / (α - 1)) * η₀ * (1 + t) ^ (-(α - 1)) := by positivity
  have h2_nn : 0 ≤ (1 / α) * η₀ * (1 + t) ^ (-(α - 1)) := by positivity
  have hsum : (4 / (α - 1) + 1 / α) * η₀ * (1 + t) ^ (-(α - 1)) =
      (4 / (α - 1)) * η₀ * (1 + t) ^ (-(α - 1)) + (1 / α) * η₀ * (1 + t) ^ (-(α - 1)) := by ring
  exact max_le (hfst.trans (by linarith)) (hsnd.trans (by linarith))

/-- Uniform convergence $\mathcal{W}_c(t) \to \mathcal{W}_c^+$ on $\mathbb{R}^3 \times \mathbb{R}^3$
as $t \to \infty$. -/
theorem tendsto_finiteWaveOp_atTop (hα : 1 < α) (hE : IsDecayingForceField α η₀ E)
    (c : WithTop ℝ) : TendstoUniformly (finiteWaveOp c E) (limitingWaveOp c E) atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  have hα1 : 0 < α - 1 := sub_pos.mpr hα; have hα0 : 0 < α := by linarith
  have hη0 : 0 ≤ η₀ := hE.nonneg; let C := (4 / (α - 1) + 1 / α) * η₀
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have htend : Tendsto (fun t : ℝ ↦ C * (1 + t) ^ (-(α - 1))) atTop (𝓝 0) := by
    simpa [C] using ((tendsto_rpow_neg_atTop hα1).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)).const_mul C
  filter_upwards [(tendsto_order.mp htend).2 ε hε, eventually_ge_atTop (0 : ℝ)] with t htε ht0 z
  rw [dist_eq_norm, norm_sub_rev]
  exact (norm_finiteWaveOp_sub_limitingWaveOp_le hα hE c ht0 z).trans_lt htε

/-- Uniform value perturbation bound for `limitingWaveOp`:
$\|\mathcal{W}_c^+(z) - z\| \le \eta_0 (4 / (\alpha - 1) + 1 / \alpha)$. -/
theorem norm_limitingWaveOp_sub_le (hα : 1 < α) (hE : IsDecayingForceField α η₀ E)
    (c : WithTop ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖limitingWaveOp c E z - z‖ ≤ η₀ * (4 / (α - 1) + 1 / α) :=
  le_of_tendsto ((((tendsto_finiteWaveOp_atTop hα hE c).tendsto_at z).sub_const z).norm)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ norm_finiteWaveOp_sub_le hα hE c ht z)

private lemma norm_fderiv_finiteWaveOp_sub_le {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hE : IsDecayingForceField α η₀ E) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (finiteWaveOp c E t₂) z - fderiv ℝ (finiteWaveOp c E t₁) z‖ ≤
      (10 * η₀ * (1 + (10 * η₀ / (α - 1)) * Real.exp (10 * η₀ / (α - 1))) / (α - 1)) *
        (1 + t₁) ^ (-(α - 1)) := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  have hE_cb := hE.isCompactBoundedForceField
  have hη0 : 0 ≤ η₀ := hE.nonneg; have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let M : ℝ := (10 * η₀ / (α - 1)) * Real.exp (10 * η₀ / (α - 1))
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_fderiv_finiteWaveOp hE_cb c r z)
    ((continuous_waveOpDerivRHS hE_cb c z).intervalIntegrable t₁ t₂)]
  have hint_rhs : IntervalIntegrable
      (fun r : ℝ ↦ 10 * η₀ * (1 + M) * (1 + r) ^ (-α)) volume t₁ t₂ :=
    (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun r hr ↦
      Or.inl (by dsimp; linarith [hr.1]))).intervalIntegrable_of_Icc ht₁₂
  calc ‖∫ r in t₁..t₂, waveOpDerivRHS c E r z‖
      ≤ ∫ r in t₁..t₂, 10 * η₀ * (1 + M) * (1 + r) ^ (-α) :=
        intervalIntegral.norm_integral_le_of_norm_le ht₁₂ (Eventually.of_forall fun r hr ↦ by
          have hr0 : 0 ≤ r := ht₁.trans hr.1.le
          calc ‖waveOpDerivRHS c E r z‖
              ≤ 10 * η₀ * (1 + r) ^ (-α) *
                  (1 + ‖fderiv ℝ (finiteWaveOp c E r) z - ContinuousLinearMap.id ℝ Z‖) :=
                norm_waveOpDerivRHS_le hc hE hr0 z
            _ ≤ 10 * η₀ * (1 + r) ^ (-α) * (1 + M) := by
                gcongr
                exact (norm_fderiv_finiteWaveOp_sub_id_le_raw hc hα hE hr0 z).trans <|
                  mul_le_mul_of_nonneg_right
                    ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
                      (by ring)) (Real.exp_pos _).le
            _ = 10 * η₀ * (1 + M) * (1 + r) ^ (-α) := by ring) hint_rhs
    _ ≤ 10 * η₀ * (1 + M) * ((1 + t₁) ^ (-(α - 1)) / (α - 1)) := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (intervalIntegral_one_add_rpow_neg_le hα ht₁ ht₁₂)
          (by positivity)
    _ = (10 * η₀ * (1 + M) / (α - 1)) * (1 + t₁) ^ (-(α - 1)) := by ring

private lemma exists_tendstoUniformly_fderiv_finiteWaveOp {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hE : IsDecayingForceField α η₀ E) :
    ∃ G : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →
      ((EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
        (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))),
      TendstoUniformly (fun t z ↦ fderiv ℝ (finiteWaveOp c E t) z) G atTop := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  have hη0 : 0 ≤ η₀ := hE.nonneg; have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let C : ℝ := 10 * η₀ * (1 + (10 * η₀ / (α - 1)) * Real.exp (10 * η₀ / (α - 1))) / (α - 1)
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hrate : Tendsto (fun t : ℝ ↦ C * (1 + t) ^ (-(α - 1))) atTop (𝓝 0) := by
    simpa [C] using ((tendsto_rpow_neg_atTop hα1).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)).const_mul C
  have hcauchy_pt : ∀ z : Z, CauchySeq (fun n : ℕ ↦ fderiv ℝ (finiteWaveOp c E (n : ℝ)) z) := by
    intro z; rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_order.mp hrate).2 ε hε)
    refine ⟨Nat.ceil (max T 0), fun m hm n hn ↦ ?_⟩
    have hmT : T ≤ m := (le_max_left T 0).trans (Nat.ceil_le.mp hm)
    have hnT : T ≤ n := (le_max_left T 0).trans (Nat.ceil_le.mp hn)
    rcases le_total (m : ℝ) (n : ℝ) with hmn | hnm
    · rw [dist_comm, dist_eq_norm]
      exact (norm_fderiv_finiteWaveOp_sub_le hc hα hE (Nat.cast_nonneg m) hmn z).trans_lt (hT m hmT)
    · rw [dist_eq_norm]
      exact (norm_fderiv_finiteWaveOp_sub_le hc hα hE (Nat.cast_nonneg n) hnm z).trans_lt (hT n hnT)
  choose G hG_lim using fun z : Z ↦ cauchySeq_tendsto_of_complete (hcauchy_pt z)
  refine ⟨G, Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_order.mp hrate).2 (ε / 2) (half_pos hε))
  filter_upwards [eventually_ge_atTop (max T 0)] with t ht z
  have hdist_le : dist (G z) (fderiv ℝ (finiteWaveOp c E t) z) ≤ C * (1 + t) ^ (-(α - 1)) := by
    refine le_of_tendsto ((hG_lim z).dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil t)] with n hn
    rw [dist_eq_norm]
    exact norm_fderiv_finiteWaveOp_sub_le hc hα hE ((le_max_right T 0).trans ht)
      ((Nat.le_ceil t).trans (Nat.cast_le.mpr hn)) z
  exact hdist_le.trans_lt (lt_trans (hT t ((le_max_left T 0).trans ht)) (half_lt_self hε))

/-- Phase-space $C^1$ regularity (`ContDiff ℝ 1`) of the limiting classical wave operator
`limitingWaveOp c E` for $1 \le c$ and $1 < \alpha$. -/
theorem contDiff_limitingWaveOp {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hE : IsDecayingForceField α η₀ E) : ContDiff ℝ 1 (limitingWaveOp c E) := by
  have hE_cb := hE.isCompactBoundedForceField
  obtain ⟨G, hG⟩ := exists_tendstoUniformly_fderiv_finiteWaveOp hc hα hE
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨G, hG.continuous (Eventually.of_forall fun t ↦
      (contDiff_finiteWaveOp hE_cb c t).continuous_fderiv one_ne_zero).frequently,
    fun z ↦ hasFDerivAt_of_tendstoUniformly hG
      (fun t w ↦ ((contDiff_finiteWaveOp hE_cb c t).differentiable one_ne_zero w).hasFDerivAt)
      (fun w ↦ (tendsto_finiteWaveOp_atTop hα hE c).tendsto_at w) z⟩

/-- Uniform Jacobian perturbation bound for `limitingWaveOp`: for $1 \le c$, $1 < \alpha$,
and $\eta_0 \le \alpha$,
$\|D_{(x, p)}\mathcal{W}_c^+(z) - I\| \le C_W(\alpha)\,\eta_0$. -/
theorem norm_fderiv_limitingWaveOp_sub_id_le {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hη : η₀ ≤ α) (hE : IsDecayingForceField α η₀ E)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (limitingWaveOp c E) z -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))‖ ≤
      waveOpDerivConst α * η₀ := by
  have hE_cb := hE.isCompactBoundedForceField
  obtain ⟨G, hG⟩ := exists_tendstoUniformly_fderiv_finiteWaveOp hc hα hE
  rw [(hasFDerivAt_of_tendstoUniformly hG
      (fun t w ↦ ((contDiff_finiteWaveOp hE_cb c t).differentiable one_ne_zero w).hasFDerivAt)
      (fun w ↦ (tendsto_finiteWaveOp_atTop hα hE c).tendsto_at w) z).fderiv]
  exact le_of_tendsto (((hG.tendsto_at z).sub_const _).norm)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact norm_fderiv_finiteWaveOp_sub_id_le hc hα hη hE ht z)

private lemma continuous_det_clm :
    Continuous (fun L : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
        (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
      LinearMap.det ((L :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let bZ := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).prod
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
  change Continuous (fun L : Z →L[ℝ] Z ↦ LinearMap.det ((L : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z))
  rw [show (fun L : Z →L[ℝ] Z ↦ LinearMap.det ((L : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)) = fun L : Z →L[ℝ] Z ↦
      Matrix.det (LinearMap.toMatrix bZ bZ ((L : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)) from
    funext fun L ↦ (LinearMap.det_toMatrix bZ ((L : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)).symm]
  refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  rw [show (fun L : Z →L[ℝ] Z ↦ LinearMap.toMatrix bZ bZ ((L : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z) i j) =
      fun L ↦ bZ.repr (L (bZ j)) i from funext fun L ↦ LinearMap.toMatrix_apply bZ bZ _ i j]
  exact ((bZ.coord i).toContinuousLinearMap).continuous.comp
    ((ContinuousLinearMap.apply ℝ _ (bZ j)).continuous)

/-- Unit Jacobian determinant $\det D\mathcal{W}_c^+(z) = 1$ for $1 \le c$ and $1 < \alpha$. -/
theorem det_fderiv_limitingWaveOp_eq_one {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hE : IsDecayingForceField α η₀ E)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det ((fderiv ℝ (limitingWaveOp c E) z :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) = 1 := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  have hE_cb := hE.isCompactBoundedForceField
  obtain ⟨G, hG⟩ := exists_tendstoUniformly_fderiv_finiteWaveOp hc hα hE
  rw [(hasFDerivAt_of_tendstoUniformly hG
      (fun t w ↦ ((contDiff_finiteWaveOp hE_cb c t).differentiable one_ne_zero w).hasFDerivAt)
      (fun w ↦ (tendsto_finiteWaveOp_atTop hα hE c).tendsto_at w) z).fderiv]
  have htend := (continuous_det_clm.continuousAt).tendsto.comp (hG.tendsto_at z)
  change Tendsto (fun t : ℝ ↦ LinearMap.det ((fderiv ℝ (finiteWaveOp c E t) z : Z →L[ℝ] Z) :
      Z →ₗ[ℝ] Z)) atTop (𝓝 _) at htend
  rw [show (fun t : ℝ ↦ LinearMap.det ((fderiv ℝ (finiteWaveOp c E t) z : Z →L[ℝ] Z) :
      Z →ₗ[ℝ] Z)) = fun _ ↦ 1 from funext fun t ↦ det_fderiv_finiteWaveOp hE_cb c t z] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Global bijectivity of `limitingWaveOp c E` on $\mathbb{R}^3 \times \mathbb{R}^3$ when
$1 \le c$, $1 < \alpha$, $\eta_0 \le \alpha$, and `waveOpDerivConst α * η₀ ≤ 1 / 2`. -/
theorem bijective_limitingWaveOp {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hE : IsDecayingForceField α η₀ E) : Function.Bijective (limitingWaveOp c E) := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let R : Z → Z := fun w ↦ limitingWaveOp c E w - w
  have hR_cd : ContDiff ℝ 1 R := (contDiff_limitingWaveOp hc hα hE).sub contDiff_id
  have hR_lip : LipschitzWith (1 / 2 : ℝ≥0) R := by
    refine lipschitzWith_of_nnNorm_fderiv_le (fun w ↦ hR_cd.differentiable one_ne_zero w) fun w ↦ ?_
    have hfd : fderiv ℝ R w = fderiv ℝ (limitingWaveOp c E) w - ContinuousLinearMap.id ℝ Z :=
      (((contDiff_limitingWaveOp hc hα hE).differentiable one_ne_zero w).hasFDerivAt.sub
        (hasFDerivAt_id w)).fderiv
    rw [← NNReal.coe_le_coe, coe_nnNorm, hfd]; norm_num
    exact (norm_fderiv_limitingWaveOp_sub_id_le hc hα hη hE w).trans hsmall
  constructor
  · intro w₁ w₂ hw
    have hR_eq : R w₁ - R w₂ = -(w₁ - w₂) := by simp only [R, hw]; abel
    have hnorm : ‖w₁ - w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
      calc ‖w₁ - w₂‖ = ‖R w₁ - R w₂‖ := by rw [hR_eq, norm_neg]
        _ ≤ (1 / 2 : ℝ≥0) * ‖w₁ - w₂‖ := by simpa [dist_eq_norm] using hR_lip.dist_le_mul w₁ w₂
        _ = (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (w₁ - w₂)]))
  · intro z
    let T : Z → Z := fun w ↦ z - R w
    have hT_contr : ContractingWith (1 / 2 : ℝ≥0) T := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
      have hsub : T w₁ - T w₂ = -(R w₁ - R w₂) := by simp only [T]; abel
      rw [dist_eq_norm, hsub, norm_neg, ← dist_eq_norm]; exact hR_lip.dist_le_mul w₁ w₂
    refine ⟨hT_contr.fixedPoint T, ?_⟩
    have hfix : z - R (hT_contr.fixedPoint T) = hT_contr.fixedPoint T :=
      hT_contr.fixedPoint_isFixedPt
    dsimp only [R] at hfix
    calc limitingWaveOp c E (hT_contr.fixedPoint T)
        = (hT_contr.fixedPoint T - (z - (limitingWaveOp c E (hT_contr.fixedPoint T) -
            hT_contr.fixedPoint T))) + z := by abel
      _ = z := by rw [hfix]; simp

/-- Right-inverse law $\mathcal{W}_c^+\bigl((\mathcal{W}_c^+)^{-1}(z)\bigr) = z$. -/
theorem limitingWaveOp_limitingWaveOpInv {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hE : IsDecayingForceField α η₀ E)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    limitingWaveOp c E (limitingWaveOpInv c E z) = z := by
  rw [limitingWaveOpInv_apply]
  exact Function.invFun_eq ((bijective_limitingWaveOp hc hα hη hsmall hE).2 z)

/-- Left-inverse law $(\mathcal{W}_c^+)^{-1}\bigl(\mathcal{W}_c^+(z)\bigr) = z$. -/
theorem limitingWaveOpInv_limitingWaveOp {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hE : IsDecayingForceField α η₀ E)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    limitingWaveOpInv c E (limitingWaveOp c E z) = z := by
  rw [limitingWaveOpInv_apply]
  exact Function.leftInverse_invFun (bijective_limitingWaveOp hc hα hη hsmall hE).1 z

/-- Phase-space $C^1$ regularity (`ContDiff ℝ 1`) of `limitingWaveOpInv c E`. -/
theorem contDiff_limitingWaveOpInv {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hE : IsDecayingForceField α η₀ E) : ContDiff ℝ 1 (limitingWaveOpInv c E) := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  rw [contDiff_iff_contDiffAt]; intro z
  set w := limitingWaveOpInv c E z
  have hw_eq := limitingWaveOp_limitingWaveOpInv hc hα hη hsmall hE z
  have hcd : ContDiffAt ℝ 1 (limitingWaveOp c E) w := (contDiff_limitingWaveOp hc hα hE).contDiffAt
  have hdet_ne : LinearMap.det ((fderiv ℝ (limitingWaveOp c E) w : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z) ≠ 0 := by
    rw [det_fderiv_limitingWaveOp_eq_one hc hα hE w]; exact one_ne_zero
  let f' := (fderiv ℝ (limitingWaveOp c E) w).toContinuousLinearEquivOfDetNeZero hdet_ne
  have hf' : HasFDerivAt (limitingWaveOp c E) (f' : Z →L[ℝ] Z) w := by
    rw [show (f' : Z →L[ℝ] Z) = fderiv ℝ (limitingWaveOp c E) w from ContinuousLinearMap.ext fun h ↦
      ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply _ hdet_ne h]
    exact ((contDiff_limitingWaveOp hc hα hE).differentiable one_ne_zero w).hasFDerivAt
  have hloc_cd := hcd.to_localInverse hf' one_ne_zero; rw [hw_eq] at hloc_cd
  refine hloc_cd.congr_of_eventuallyEq ?_
  have h_uniq := (hcd.hasStrictFDerivAt hf' one_ne_zero).localInverse_unique
    (Eventually.of_forall (limitingWaveOpInv_limitingWaveOp hc hα hη hsmall hE))
  rwa [hw_eq] at h_uniq

/-- Uniform value perturbation bound for `limitingWaveOpInv`:
$\|(\mathcal{W}_c^+)^{-1}(z) - z\| \le \eta_0 (4 / (\alpha - 1) + 1 / \alpha)$. -/
theorem norm_limitingWaveOpInv_sub_le {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hE : IsDecayingForceField α η₀ E)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖limitingWaveOpInv c E z - z‖ ≤ η₀ * (4 / (α - 1) + 1 / α) := by
  set w := limitingWaveOpInv c E z
  have hw := limitingWaveOp_limitingWaveOpInv hc hα hη hsmall hE z
  calc ‖w - z‖ = ‖limitingWaveOp c E w - w‖ := by rw [hw, norm_sub_rev]
    _ ≤ η₀ * (4 / (α - 1) + 1 / α) := norm_limitingWaveOp_sub_le hα hE c w

/-- Uniform Jacobian perturbation bound for `limitingWaveOpInv`:
$\|D_{(x, p)}(\mathcal{W}_c^+)^{-1}(z) - I\| \le 2 C_W(\alpha)\,\eta_0$. -/
theorem norm_fderiv_limitingWaveOpInv_sub_id_le {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hE : IsDecayingForceField α η₀ E)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (limitingWaveOpInv c E) z -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))‖ ≤
      2 * waveOpDerivConst α * η₀ := by
  set w := limitingWaveOpInv c E z
  have hd_comp : (fderiv ℝ (limitingWaveOp c E) w).comp (fderiv ℝ (limitingWaveOpInv c E) z) =
      ContinuousLinearMap.id ℝ _ := by
    have hc' := fderiv_comp z ((contDiff_limitingWaveOp hc hα hE).differentiable one_ne_zero w)
      ((contDiff_limitingWaveOpInv hc hα hη hsmall hE).differentiable one_ne_zero z)
    rw [show limitingWaveOp c E ∘ limitingWaveOpInv c E = id from
      funext (limitingWaveOp_limitingWaveOpInv hc hα hη hsmall hE), fderiv_id] at hc'
    exact hc'.symm
  calc ‖fderiv ℝ (limitingWaveOpInv c E) z - ContinuousLinearMap.id ℝ _‖
      ≤ 2 * ‖fderiv ℝ (limitingWaveOp c E) w - ContinuousLinearMap.id ℝ _‖ :=
        norm_sub_id_of_comp_eq_id hd_comp
          ((norm_fderiv_limitingWaveOp_sub_id_le hc hα hη hE w).trans hsmall)
    _ ≤ 2 * (waveOpDerivConst α * η₀) :=
        mul_le_mul_of_nonneg_left (norm_fderiv_limitingWaveOp_sub_id_le hc hα hη hE w) zero_le_two
    _ = 2 * waveOpDerivConst α * η₀ := by ring

/-- Liouville phase-space measure preservation for `limitingWaveOp c E`. -/
theorem measurePreserving_limitingWaveOp {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hE : IsDecayingForceField α η₀ E) :
    MeasurePreserving (limitingWaveOp c E) volume volume := by
  let Z := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let Φ := limitingWaveOp c E
  have hΦ_cont : Continuous Φ := (contDiff_limitingWaveOp hc hα hE).continuous
  refine ⟨hΦ_cont.measurable, ?_⟩; ext A hA
  rw [Measure.map_apply hΦ_cont.measurable hA]
  have hpre_meas : MeasurableSet (Φ ⁻¹' A) := hA.preimage hΦ_cont.measurable
  have hbij := bijective_limitingWaveOp hc hα hη hsmall hE
  have := Measure.prod.instIsAddHaarMeasure
    (volume : Measure (EuclideanSpace ℝ (Fin 3))) (volume : Measure (EuclideanSpace ℝ (Fin 3)))
  have hcov := lintegral_abs_det_fderiv_eq_addHaar_image (μ := (volume : Measure Z)) hpre_meas
    (fun z _ ↦ ((contDiff_limitingWaveOp hc hα hE).differentiable one_ne_zero z).hasFDerivAt
      |>.hasFDerivWithinAt) hbij.1.injOn
  rw [hbij.2.image_preimage A] at hcov; rw [← hcov, ← setLIntegral_one (Φ ⁻¹' A)]
  refine setLIntegral_congr_fun hpre_meas fun z _ ↦ Eq.symm ?_
  change ENNReal.ofReal |LinearMap.det ((fderiv ℝ Φ z : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z)| = 1
  rw [det_fderiv_limitingWaveOp_eq_one hc hα hE z]; simp

/-- Liouville phase-space measure preservation for `limitingWaveOpInv c E`. -/
theorem measurePreserving_limitingWaveOpInv {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hE : IsDecayingForceField α η₀ E) :
    MeasurePreserving (limitingWaveOpInv c E) volume volume := by
  have hmp := measurePreserving_limitingWaveOp hc hα hη hsmall hE
  have hcont : Continuous (limitingWaveOpInv c E) :=
    (contDiff_limitingWaveOpInv hc hα hη hsmall hE).continuous
  refine ⟨hcont.measurable, ?_⟩; ext A hA; rw [Measure.map_apply hcont.measurable hA]
  have hpre : (limitingWaveOpInv c E) ⁻¹' A = limitingWaveOp c E '' A := by
    ext z; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hz ↦ ⟨limitingWaveOpInv c E z, hz,
        limitingWaveOp_limitingWaveOpInv hc hα hη hsmall hE z⟩,
      by rintro ⟨w, hw, rfl⟩; rwa [limitingWaveOpInv_limitingWaveOp hc hα hη hsmall hE]⟩
  calc volume ((limitingWaveOpInv c E) ⁻¹' A) = volume (limitingWaveOp c E '' A) := by rw [hpre]
    _ = Measure.map (limitingWaveOp c E) volume (limitingWaveOp c E '' A) := by rw [hmp.map_eq]
    _ = volume ((limitingWaveOp c E) ⁻¹' (limitingWaveOp c E '' A)) :=
        Measure.map_apply hmp.measurable (by rw [← hpre]; exact hA.preimage hcont.measurable)
    _ = volume A := by rw [Set.preimage_image_eq A (bijective_limitingWaveOp hc hα hη hsmall hE).1]
end LimitingWaveOperator

/-! ### 4. Time-Anchored Wave Operators and Repaired Intertwining (`Lemma 3.7`) -/

section TimeAnchoredIntertwining
variable (c : WithTop ℝ) (E : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))

/-- Time-anchored finite-time wave operator
$\mathcal{W}_{c; t}(T)(z) = \Phi_c^{\mathrm{free}}(T - t)^{-1}\bigl(\Xi_c(T, t, z)\bigr)$. -/
@[expose, nolint defsWithUnderscore] def timeAnchoredFiniteWaveOp (t T : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  freeFlowInv c (T - t) (charFlow c E T t z.1 z.2)

lemma timeAnchoredFiniteWaveOp_def : timeAnchoredFiniteWaveOp c E =
    fun t T z ↦ freeFlowInv c (T - t) (charFlow c E T t z.1 z.2) := rfl

@[simp, grind =] lemma timeAnchoredFiniteWaveOp_apply (t T : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    timeAnchoredFiniteWaveOp c E t T z = freeFlowInv c (T - t) (charFlow c E T t z.1 z.2) := rfl

@[grind =] lemma timeAnchoredFiniteWaveOp_zero (T : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    timeAnchoredFiniteWaveOp c E 0 T z = finiteWaveOp c E T z := by
  simp [timeAnchoredFiniteWaveOp_apply, finiteWaveOp_apply]

/-- Time-anchored limiting wave operator $\mathcal{W}_{c; t}^+(z) = \lim_{T \to \infty}
\mathcal{W}_{c; t}(T)(z)$ defined via improper Bochner integrals on $(t, \infty)$. -/
@[expose, nolint defsWithUnderscore] def timeAnchoredLimitingWaveOp (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.1 - ∫ τ in Set.Ioi t, (τ - t) • KineticTransport.relativisticJacobian c
      (charP c E τ t z.1 z.2) (E τ (charX c E τ t z.1 z.2)),
   z.2 + ∫ τ in Set.Ioi t, E τ (charX c E τ t z.1 z.2))

lemma timeAnchoredLimitingWaveOp_def : timeAnchoredLimitingWaveOp c E = fun t z ↦
    (z.1 - ∫ τ in Set.Ioi t, (τ - t) • KineticTransport.relativisticJacobian c
        (charP c E τ t z.1 z.2) (E τ (charX c E τ t z.1 z.2)),
     z.2 + ∫ τ in Set.Ioi t, E τ (charX c E τ t z.1 z.2)) := rfl

@[simp, grind =] lemma timeAnchoredLimitingWaveOp_apply (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    timeAnchoredLimitingWaveOp c E t z =
      (z.1 - ∫ τ in Set.Ioi t, (τ - t) • KineticTransport.relativisticJacobian c
          (charP c E τ t z.1 z.2) (E τ (charX c E τ t z.1 z.2)),
       z.2 + ∫ τ in Set.Ioi t, E τ (charX c E τ t z.1 z.2)) := rfl

@[grind =] lemma timeAnchoredLimitingWaveOp_zero
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    timeAnchoredLimitingWaveOp c E 0 z = limitingWaveOp c E z := by
  simp [timeAnchoredLimitingWaveOp_apply, limitingWaveOp_apply]

variable {c E}

private lemma tendsto_timeAnchoredFiniteWaveOp_atTop_of_integrableOn
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (hint1 : IntegrableOn (fun τ : ℝ ↦ (τ - t) • KineticTransport.relativisticJacobian c
      (charP c E τ t z.1 z.2) (E τ (charX c E τ t z.1 z.2))) (Set.Ioi t) volume)
    (hint2 : IntegrableOn (fun τ : ℝ ↦ E τ (charX c E τ t z.1 z.2)) (Set.Ioi t) volume) :
    Tendsto (fun T : ℝ ↦ timeAnchoredFiniteWaveOp c E t T z) atTop
      (𝓝 (timeAnchoredLimitingWaveOp c E t z)) := by
  dsimp only [timeAnchoredLimitingWaveOp_apply]; rw [nhds_prod_eq]
  refine (((tendsto_const_nhds (x := z.1)).sub
      (intervalIntegral_tendsto_integral_Ioi t hint1 tendsto_id)).prodMk
    ((tendsto_const_nhds (x := z.2)).add
      (intervalIntegral_tendsto_integral_Ioi t hint2 tendsto_id))).congr' ?_
  filter_upwards [eventually_ge_atTop t] with T hT
  exact (freeFlowInv_charFlow_eq_integral hE c ht hT z).symm

private lemma tendsto_finiteWaveOp_atTop_of_integrableOn (hE : IsCompactBoundedForceField E)
    (c : WithTop ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (hint1 : IntegrableOn (fun τ : ℝ ↦ τ • KineticTransport.relativisticJacobian c
      (charP c E τ 0 z.1 z.2) (E τ (charX c E τ 0 z.1 z.2))) (Set.Ioi 0) volume)
    (hint2 : IntegrableOn (fun τ : ℝ ↦ E τ (charX c E τ 0 z.1 z.2)) (Set.Ioi 0) volume) :
    Tendsto (fun T : ℝ ↦ finiteWaveOp c E T z) atTop (𝓝 (limitingWaveOp c E z)) := by
  simpa only [timeAnchoredFiniteWaveOp_zero, timeAnchoredLimitingWaveOp_zero, sub_zero] using
    tendsto_timeAnchoredFiniteWaveOp_atTop_of_integrableOn hE c le_rfl z
      (by simpa only [sub_zero] using hint1) hint2

/-- Convergence of the time-anchored finite-time wave operator $\mathcal{W}_{c; t}(T)(z) \to
\mathcal{W}_{c; t}^+(z)$ as $T \to \infty$ for $t \ge 0$. -/
theorem tendsto_timeAnchoredFiniteWaveOp_atTop {α η₀ : ℝ} (hα : 1 < α)
    (hE : IsDecayingForceField α η₀ E) (c : WithTop ℝ) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun T : ℝ ↦ timeAnchoredFiniteWaveOp c E t T z) atTop
      (𝓝 (timeAnchoredLimitingWaveOp c E t z)) := by
  have hE_cb := hE.isCompactBoundedForceField
  have hX : Continuous (fun τ : ℝ ↦ charX c E τ t z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charX hE_cb c τ t z.1 z.2).continuousAt
  have hP : Continuous (fun τ : ℝ ↦ charP c E τ t z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charP hE_cb c τ t z.1 z.2).continuousAt
  have hE_cont := hE.continuous.comp (continuous_id.prodMk hX)
  have hf1_cont : Continuous (fun τ : ℝ ↦ (τ - t) • KineticTransport.relativisticJacobian c
      (charP c E τ t z.1 z.2) (E τ (charX c E τ t z.1 z.2))) :=
    (continuous_id.sub continuous_const).smul
      (((KineticTransport.contDiff_relativisticJacobian c).continuous.comp hP).clm_apply hE_cont)
  refine tendsto_timeAnchoredFiniteWaveOp_atTop_of_integrableOn hE_cb c ht z
    (((integrableOn_Ioi_one_add_rpow_neg hα ht).const_mul (2 * η₀)).mono'
      hf1_cont.aestronglyMeasurable.restrict ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun τ hτ ↦
          norm_timeAnchoredIntegrand_fst_le hE c ht (Set.mem_Ioi.mp hτ).le z)))
    (((integrableOn_Ioi_one_add_rpow_neg (by linarith : 1 < α + 1) ht).const_mul η₀).mono'
      hE_cont.aestronglyMeasurable.restrict ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun τ hτ ↦ hE.norm_le (ht.trans (Set.mem_Ioi.mp hτ).le) _)))

/-- Repaired intertwining identity for general nonautonomous force fields:
$\mathcal{W}_{c; t}^+(\Phi_c(t)(z)) = \Phi_c^{\mathrm{free}}(t)(\mathcal{W}_c^+(z))$
for all $t \ge 0$. -/
theorem timeAnchoredLimitingWaveOp_comp_charFlow {α η₀ : ℝ} (hα : 1 < α)
    (hE : IsDecayingForceField α η₀ E) (c : WithTop ℝ) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    timeAnchoredLimitingWaveOp c E t (charFlow c E t 0 z.1 z.2) =
      freeFlow c t (limitingWaveOp c E z) := by
  have heq : (fun T : ℝ ↦ timeAnchoredFiniteWaveOp c E t T (charFlow c E t 0 z.1 z.2)) =
      fun T : ℝ ↦ freeFlow c t (finiteWaveOp c E T z) := funext fun T ↦ by
    rw [timeAnchoredFiniteWaveOp_apply, ← charX_apply, ← charP_apply,
      charFlow_comp hE.isCompactBoundedForceField c T t 0 z.1 z.2, finiteWaveOp_apply,
      freeFlowInv_eq_freeFlow_neg, freeFlowInv_eq_freeFlow_neg, ← freeFlow_add,
      show -(T - t) = t + -T by ring]
  have hlim := tendsto_timeAnchoredFiniteWaveOp_atTop hα hE c ht (charFlow c E t 0 z.1 z.2)
  rw [heq] at hlim
  exact tendsto_nhds_unique hlim (((contDiff_freeFlow c t).continuous.tendsto _).comp
    ((tendsto_finiteWaveOp_atTop hα hE c).tendsto_at z))

/-- Time-translation invariance of `timeAnchoredLimitingWaveOp` for autonomous (time-independent)
force fields along trajectories with integrable wave-operator integrands: when
$E(s, x) = E(\tau, x)$ for all $s, \tau, x$, $\mathcal{W}_{c; t}^+(z) = \mathcal{W}_c^+(z)$ for
all $t \ge 0$. -/
theorem timeAnchoredLimitingWaveOp_eq_of_autonomous (hE : IsCompactBoundedForceField E)
    (haut : ∀ s τ : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), E s x = E τ x)
    (c : WithTop ℝ) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (hint1 : IntegrableOn (fun τ : ℝ ↦ τ • KineticTransport.relativisticJacobian c
      (charP c E τ 0 z.1 z.2) (E τ (charX c E τ 0 z.1 z.2))) (Set.Ioi 0) volume)
    (hint2 : IntegrableOn (fun τ : ℝ ↦ E τ (charX c E τ 0 z.1 z.2)) (Set.Ioi 0) volume) :
    timeAnchoredLimitingWaveOp c E t z = limitingWaveOp c E z := by
  have hshift_int : ∀ {F : Type} [NormedAddCommGroup F] (g : ℝ → F),
      IntegrableOn (fun r : ℝ ↦ g (r + t)) (Set.Ioi 0) volume → IntegrableOn g (Set.Ioi t) volume :=
    fun g hg ↦ ((measurePreserving_add_right volume t).integrableOn_comp_preimage
      (measurableEmbedding_addRight t)).mp
      (by rwa [show (fun r : ℝ ↦ r + t) ⁻¹' Set.Ioi t = Set.Ioi 0 by ext r; simp])
  have hint1_t : IntegrableOn (fun τ : ℝ ↦ (τ - t) • KineticTransport.relativisticJacobian c
      (charP c E τ t z.1 z.2) (E τ (charX c E τ t z.1 z.2))) (Set.Ioi t) volume := by
    refine hshift_int _ (hint1.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi)
    have hs := charFlow_autonomous_shift hE haut c t r z; dsimp only [charX_apply, charP_apply]
    rw [add_sub_cancel_right, haut (r + t) r, congrArg Prod.fst hs, congrArg Prod.snd hs]
  have hint2_t : IntegrableOn (fun τ : ℝ ↦ E τ (charX c E τ t z.1 z.2)) (Set.Ioi t) volume :=
    hshift_int _ (hint2.congr_fun (fun r _ ↦ by
      dsimp only [charX_apply]
      rw [haut (r + t) r, congrArg Prod.fst (charFlow_autonomous_shift hE haut c t r z)])
      measurableSet_Ioi)
  have heq : (fun T : ℝ ↦ timeAnchoredFiniteWaveOp c E t T z) =
      fun T : ℝ ↦ finiteWaveOp c E (T - t) z := funext fun T ↦ by
    rw [timeAnchoredFiniteWaveOp_apply, finiteWaveOp_apply,
      ← charFlow_autonomous_shift hE haut c t (T - t) z, sub_add_cancel]
  have hlim := tendsto_timeAnchoredFiniteWaveOp_atTop_of_integrableOn hE c ht z hint1_t hint2_t
  rw [heq] at hlim
  exact tendsto_nhds_unique hlim ((tendsto_finiteWaveOp_atTop_of_integrableOn hE c z hint1
    hint2).comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -t))))

/-- Exact autonomous intertwining identity for time-independent $C^1_b$ force fields along
trajectories whose wave-operator integrals converge on $(0, \infty)$:
$\mathcal{W}_c^+\bigl(\Phi_c(t)(z)\bigr) = \Phi_c^{\mathrm{free}}(t)\bigl(\mathcal{W}_c^+(z)\bigr)$
for all $t \ge 0$. -/
theorem limitingWaveOp_comp_charFlow_of_autonomous (hE : IsCompactBoundedForceField E)
    (haut : ∀ s τ : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), E s x = E τ x)
    (c : WithTop ℝ) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (hint1 : IntegrableOn (fun τ : ℝ ↦ τ • KineticTransport.relativisticJacobian c
      (charP c E τ 0 z.1 z.2) (E τ (charX c E τ 0 z.1 z.2))) (Set.Ioi 0) volume)
    (hint2 : IntegrableOn (fun τ : ℝ ↦ E τ (charX c E τ 0 z.1 z.2)) (Set.Ioi 0) volume) :
    limitingWaveOp c E (charFlow c E t 0 z.1 z.2) = freeFlow c t (limitingWaveOp c E z) := by
  set z' := charFlow c E t 0 z.1 z.2
  obtain ⟨hint1', hint2'⟩ := integrableOn_autonomous_waveOp_shift hE haut c ht z hint1 hint2
  have heq : (fun T : ℝ ↦ finiteWaveOp c E (T - t) z') =
      fun T : ℝ ↦ freeFlow c t (finiteWaveOp c E T z) := funext fun T ↦ by
    rw [finiteWaveOp_apply, finiteWaveOp_apply, show charFlow c E (T - t) 0 z'.1 z'.2 =
        charFlow c E T 0 z.1 z.2 by
      rw [← charFlow_autonomous_shift hE haut c t (T - t) z', sub_add_cancel]
      exact charFlow_comp hE c T t 0 z.1 z.2,
      freeFlowInv_eq_freeFlow_neg, freeFlowInv_eq_freeFlow_neg, ← freeFlow_add,
      show -(T - t) = t + -T by ring]
  have hlim : Tendsto (fun T : ℝ ↦ finiteWaveOp c E (T - t) z') atTop
      (𝓝 (limitingWaveOp c E z')) :=
    (tendsto_finiteWaveOp_atTop_of_integrableOn hE c z' hint1' hint2').comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -t)))
  rw [heq] at hlim
  exact tendsto_nhds_unique hlim (((contDiff_freeFlow c t).continuous.tendsto _).comp
    (tendsto_finiteWaveOp_atTop_of_integrableOn hE c z hint1 hint2))
end TimeAnchoredIntertwining
end Papers.arxiv_2509_08072
