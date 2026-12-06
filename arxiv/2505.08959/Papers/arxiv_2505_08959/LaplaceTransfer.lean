module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonello Tamburrino, Antonio Corbo
   Esposito, Gianpaolo Piscitelli, "Monotonicity of the Laplace transform for tomography in
   dissipative systems", arXiv:2505.08959, https://arxiv.org/abs/2505.08959, DOI:
   https://doi.org/10.1088/1361-6420/ae4823. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2505_08959.EddyCurrentModes
public import Papers.arxiv_2505_08959.FunctionSpaces
public import Papers.arxiv_2505_08959.TransferExistence
public import Papers.arxiv_2505_08959.WeakFormulation
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Exponential Waveforms, Bochner Laplace Transform, and Complex Transfer Operator

Formalization of Sections 3.1 and 3.2 of `Main_02.tex` (`arXiv:2505.08959`), establishing:
1. Exponential source excitations $\mathbf{j}_S e^{\lambda t}$, the Lax-Milgram forced amplitude
   and its variational/projected characterizations, the exponential forced weak MQS solution,
   reaction observables in terms of $\mathcal{H}_\eta(\lambda)$, solution splitting into transient
   plus forced response, large-$t$ exponential dominance when $\lambda > \lambda_1(\eta)$ and
   $\mathcal{H}_\eta(\lambda)\mathbf{j}_S \ne 0$, and a 3D coaxial-ball non-vacuity witness.
2. Hilbert-space complexifications $H_L(\Omega)_{\mathbb{C}}$ and $L^2(\Omega)_{\mathbb{C}}$, the
   Bochner Laplace transform, integration by parts for weak time derivatives on $(0, \infty)$
   without extra at-infinity decay assumptions, coercivity and invertibility of the complex
   impedance operator for $\mathrm{Re}(p) > \lambda_1(\eta)$, the complex transfer operator
   $\mathcal{H}_\eta(p)$, and the Laplace-transformed MQS system under standard Lean axioms.

## Main declarations

- `expSourceCurrent`, `forcedAmplitude`, `forcedAmplitude_variational_iff`,
  `forcedAmplitude_variational_ambient_iff`, `forwardImpedanceOp_forcedAmplitude`,
  `expInducedCurrent`, `expForcedResponse_isWeakMQSSolution`, `forcedVectorPotentialAmp`,
  `forcedElectricFieldAmp`, `projHL_forcedElectricFieldAmp_eq_transferOp`,
  `projHL_forcedReactionElectricField_eq_transferOp`, `exp_weakMQSSolution_split`,
  `transientReactionElectricFieldProj`, `transientElectricFieldProj_isBigO_exp`,
  `tendsto_norm_transient_div_forced_zero`, `exists_coaxial_balls_exp_dominance`.
- `HLℂ`, `L2Vec3ℂ`, `toComplex`, `toComplexHL`, `toComplexL2`, `reCLM_ℂ`, `imCLM_ℂ`,
  `bochnerLaplace`, `bochnerLaplaceReal`, `bochnerLaplaceReal_exp_smul`,
  `bochnerLaplaceReal_weakTimeDeriv_eq`, `bochnerLaplaceReal_weakTimeDeriv_causal_eq`.
- `complexForwardImpedanceOp`, `complexForwardImpedanceEquiv`, `complexTransferOp`,
  `complexTransferOp_real_eq`, `complexTransferOp_ofReal`,
  `bochnerLaplaceReal_weakMQSSolution_proj_eq`, `bochnerLaplaceReal_weakMQSSolution_causal_eq`,
  `bochnerLaplaceReal_weakMQSSolution_variational`,
  `projHL_bochnerLaplaceReal_reactionElectricField_eq_complexTransferOp`.

## Source correspondence

- Section 3.1 (`Main_02.tex:431–499`, `\label{eq:expJS}`–`\label{eq:ER_larget}`):
  `expSourceCurrent`, `sourcePotential_expSourceCurrent`, `forcedAmplitude`,
  `forcedAmplitude_variational_iff`, `expInducedCurrent`, `expForcedResponse_isWeakMQSSolution`,
  `forcedVectorPotentialAmp`, `forcedElectricFieldAmp`, `exp_weakMQSSolution_split`,
  `transientElectricFieldProj_isBigO_exp`, `tendsto_norm_transient_div_forced_zero`,
  `exists_coaxial_balls_exp_dominance`.
- Section 3.2 (`Main_02.tex:503–534`, `\label{eq:GovWF_Lap}`–`\label{H_eta_def}`):
  `bochnerLaplaceReal`, `bochnerLaplaceReal_weakTimeDeriv_eq`, `complexForwardImpedanceOp`,
  `complexForwardImpedanceEquiv`, `complexTransferOp`, `complexTransferOp_real_eq`,
  `bochnerLaplaceReal_weakMQSSolution_proj_eq`, `bochnerLaplaceReal_weakMQSSolution_causal_eq`,
  `bochnerLaplaceReal_weakMQSSolution_variational`,
  `bochnerLaplaceReal_reactionVectorPotential_variational`,
  `bochnerLaplaceReal_reactionElectricField_causal_variational`,
  `projHL_bochnerLaplaceReal_reactionElectricField_eq_complexTransferOp`.

## Formalization Notes

- Clarifications matching `README.md#formalization-notes` §4 (`Main_02.tex:450–526`): consistent
  test variable
  $\mathbf{w}_c$ in `forcedAmplitude_variational_iff`, explicit
  nondegeneracy hypothesis $\mathcal{H}_\eta(\lambda)\mathbf{j}_S \ne 0$ in
  `tendsto_norm_transient_div_forced_zero`, and corrected test space
  $H_L(\Omega_C)$ plus explicit initial-value vs. causal convention in
  `bochnerLaplaceReal_weakMQSSolution_proj_eq` and `bochnerLaplaceReal_weakMQSSolution_causal_eq`.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_08959

open Asymptotics Bornology ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set
open TopologicalSpace
open scoped ENNReal InnerProduct InnerProductSpace NNReal RealInnerProductSpace Topology

local notation "Vec3" => EuclideanSpace ℝ (Fin 3)
local notation "L2Vec3" Ω:max => Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (SetLike.coe Ω))

section AbstractHelpers
private lemma clm_map_neg_sub_smul_real {H H₂ : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] (P : H →L[ℝ] H₂) (c : ℝ)
    (x y : H) (hy : P y = 0) : P (-(c • x) - y) = -c • P x := by
  rw [P.map_sub, P.map_neg, P.map_smul, hy, sub_zero, neg_smul]
private lemma clm_map_smul_smul_real {H H₂ : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] (P : H →L[ℝ] H₂)
    (a b : ℝ) (x : H) : -(P (a • b • x)) = a • (-b • P x) := by
  simp only [map_smul, smul_neg, neg_smul, smul_comm a b]
private lemma clm_eq_add_smul_real {H H₂ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] (R A : H →L[ℝ] H) (B : H₂ →L[ℝ] H) (a b : ℝ)
    (j : H) (jS : H₂) (hsol : R j + b • A j = -b • B jS) :
    R (a • j) + A (b • (a • j)) = -(B (b • (a • jS))) := by
  simp only [map_smul, smul_comm b a, ← smul_add, hsol, smul_neg, neg_smul]
private lemma clm_map_add_smul_neg_real {H H₂ : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] (P : H →L[ℝ] H₂)
    (a b : ℝ) (x y : H) : -(P (x + a • (b • y))) = -(P x) + b • (-a • P y) := by
  simp only [map_add, map_smul, smul_neg, neg_smul, smul_comm a b]; abel
private lemma add_sub_eq_neg_sub_cancel {V : Type*} [AddCommGroup V] (r a j0 s js0 : V)
    (h : r + (a - j0) = -(s - js0)) : r + a = -s + (j0 + js0) := by
  calc r + a = (r + (a - j0)) + j0 := by abel
    _ = -(s - js0) + j0 := by rw [h]
    _ = -s + (j0 + js0) := by abel
private lemma re_inner_complexify_add_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (R A : E →L[ℝ] E) (hA : IsSelfAdjoint A) (p : ℂ)
    (z : WithLp 2 (TauCeti.Complexification E)) :
    (⟪z, (R.complexifyL2 + p • A.complexifyL2) z⟫_ℂ).re =
      ⟪z.ofLp.re, (R + p.re • A) z.ofLp.re⟫_ℝ + ⟪z.ofLp.im, (R + p.re • A) z.ofLp.im⟫_ℝ := by
  have him : (⟪z, A.complexifyL2 z⟫_ℂ).im = 0 := by
    rw [WithLp.complexification_im_inner, ofLp_complexifyL2_apply, complexify_apply_re,
      complexify_apply_im]
    exact sub_eq_zero.mpr
      ((hA.isSymmetric z.ofLp.re z.ofLp.im).symm.trans (real_inner_comm z.ofLp.im (A z.ofLp.re)))
  rw [add_apply, smul_apply, inner_add_right, Complex.add_re, inner_smul_right, Complex.mul_re,
    him, mul_zero, sub_zero, WithLp.complexification_re_inner, WithLp.complexification_re_inner,
    ofLp_complexifyL2_apply, ofLp_complexifyL2_apply, complexify_apply_re, complexify_apply_im,
    complexify_apply_re, complexify_apply_im, add_apply, add_apply, smul_apply, smul_apply,
    inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring
private lemma complex_bijective_of_re_coercive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (Zℂ : WithLp 2 (TauCeti.Complexification E) →L[ℂ] WithLp 2 (TauCeti.Complexification E))
    {c : ℝ} (hc : 0 < c) (hcoerc : ∀ z, c * ‖z‖ ^ 2 ≤ (⟪z, Zℂ z⟫_ℂ).re) :
    Zℂ.ker = ⊥ ∧ Zℂ.range = ⊤ := by
  refine ⟨?_, ?_⟩
  · rw [LinearMap.ker_eq_bot]; intro z₁ z₂ hz
    have hle := hcoerc (z₁ - z₂)
    have hZ : Zℂ (z₁ - z₂) = 0 := (map_sub Zℂ z₁ z₂).trans (sub_eq_zero.mpr hz)
    rw [hZ, inner_zero_right, Complex.zero_re] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle hc) (sq_nonneg _))))
  · rw [LinearMap.range_eq_top]; intro y
    let eP := (WithLp.complexificationEquivProd E).toContinuousLinearEquiv
    let Zℝ : WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E) :=
      (eP : _ →L[ℝ] _) ∘L (Zℂ.restrictScalars ℝ) ∘L (eP.symm : _ →L[ℝ] _)
    let B : WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E) →L[ℝ] ℝ := (innerSL ℝ).comp Zℝ
    have hcoercB : IsCoercive B := ⟨c, hc, fun u ↦ by
      let z := (WithLp.complexificationEquivProd E).symm u
      have hu : u = WithLp.complexificationEquivProd E z :=
        ((WithLp.complexificationEquivProd E).apply_symm_apply u).symm
      have hinner : B u u = (⟪z, Zℂ z⟫_ℂ).re := by
        change ⟪Zℝ u, u⟫_ℝ = _
        calc ⟪Zℝ u, u⟫_ℝ = ⟪WithLp.complexificationEquivProd E (Zℂ z),
              WithLp.complexificationEquivProd E z⟫_ℝ := by rw [← hu]; rfl
          _ = (⟪z, Zℂ z⟫_ℂ).re := by
              rw [WithLp.prod_inner_apply, WithLp.complexification_re_inner,
                WithLp.complexificationEquivProd_apply, WithLp.complexificationEquivProd_apply,
                WithLp.ofLp_toLp, WithLp.ofLp_toLp, real_inner_comm ((Zℂ z).ofLp.re),
                real_inner_comm ((Zℂ z).ofLp.im)]
      rw [hinner, mul_assoc, ← sq, ← (WithLp.complexificationEquivProd E).symm.norm_map u]
      exact hcoerc z⟩
    let eqB := hcoercB.continuousLinearEquivOfBilin
    refine ⟨eP.symm (eqB.symm (eP y)), eP.injective ?_⟩
    change Zℝ (eqB.symm (eP y)) = eP y
    have heqB : eqB (eqB.symm (eP y)) = Zℝ (eqB.symm (eP y)) :=
      ext_inner_right ℝ fun v ↦ hcoercB.continuousLinearEquivOfBilin_apply _ v
    rw [← heqB, eqB.apply_symm_apply]
end AbstractHelpers

/-! ### Part 1: Section 3.1 — Exponential Waveforms, Forced Response, and Large-$t$ Dominance -/

section ExponentialWaveforms
/-- Exponential source current $\mathbf{J}_S(t) = e^{\lambda t}\mathbf{j}_S$ in $H_L(\Omega_S)$. -/
def expSourceCurrent {ΩS : Opens Vec3} (jS : HL ΩS) (lam t : ℝ) : HL ΩS :=
  Real.exp (lam * t) • jS
theorem expSourceCurrent_def {ΩS : Opens Vec3} (jS : HL ΩS) (lam : ℝ) :
    expSourceCurrent jS lam = fun t ↦ Real.exp (lam * t) • jS := by rfl
@[simp, grind =] theorem expSourceCurrent_apply {ΩS : Opens Vec3} (jS : HL ΩS) (lam t : ℝ) :
    expSourceCurrent jS lam t = Real.exp (lam * t) • jS := by rfl
theorem expSourceCurrent_zero {ΩS : Opens Vec3} (jS : HL ΩS) (lam : ℝ) :
    expSourceCurrent jS lam 0 = jS := by simp
/-- Continuity of the exponential source current $t \mapsto e^{\lambda t}\mathbf{j}_S$. -/
theorem continuous_expSourceCurrent {ΩS : Opens Vec3} (jS : HL ΩS) (lam : ℝ) :
    Continuous (expSourceCurrent jS lam) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const
/-- Classical time derivative of `expSourceCurrent`. -/
theorem hasDerivAt_expSourceCurrent {ΩS : Opens Vec3} (jS : HL ΩS) (lam t : ℝ) :
    HasDerivAt (expSourceCurrent jS lam) (lam • expSourceCurrent jS lam t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul lam
  simpa only [expSourceCurrent_def, expSourceCurrent_apply, smul_smul, mul_comm] using
    hlin.exp.smul_const jS
/-- Weak time derivative of `expSourceCurrent` on $(0, T)$ for every $T \in \mathbb{R}$. -/
theorem hasWeakTimeDerivOn_expSourceCurrent {ΩS : Opens Vec3} (T : ℝ) (jS : HL ΩS) (lam : ℝ) :
    HasWeakTimeDerivOn T (expSourceCurrent jS lam) (fun t ↦ lam • expSourceCurrent jS lam t) :=
  hasWeakTimeDerivOn_of_hasDerivAt
    (((continuous_const_smul lam).comp
      (continuous_expSourceCurrent jS lam)).continuousOn.locallyIntegrableOn
      isOpen_Ioo.measurableSet)
    fun t _ ↦ hasDerivAt_expSourceCurrent jS lam t
/-- Source vector potential generated by `expSourceCurrent`. -/
theorem sourcePotential_expSourceCurrent (μ₀ : ℝ) (ΩC ΩS : Opens Vec3)
    (hΩC : IsBounded (SetLike.coe ΩC)) (hΩS : IsBounded (SetLike.coe ΩS)) (jS : HL ΩS)
    (lam t : ℝ) :
    sourcePotential μ₀ ΩC ΩS hΩC hΩS (expSourceCurrent jS lam) t =
      Real.exp (lam * t) • Acs μ₀ ΩC ΩS hΩC hΩS jS := by
  rw [sourcePotential_apply, expSourceCurrent_apply, (Acs μ₀ ΩC ΩS hΩC hΩS).map_smul]
/-- Pointwise Newtonian integral formula for the source vector potential of `expSourceCurrent`. -/
theorem coeFn_sourcePotential_expSourceCurrent (μ₀ : ℝ) (ΩC ΩS : Opens Vec3)
    (hΩC : IsBounded (SetLike.coe ΩC)) (hΩS : IsBounded (SetLike.coe ΩS)) (jS : HL ΩS)
    (lam t : ℝ) :
    (sourcePotential μ₀ ΩC ΩS hΩC hΩS (expSourceCurrent jS lam) t : Vec3 → Vec3) =ᵐ[
        volume.restrict (SetLike.coe ΩC)]
      fun x ↦ Real.exp (lam * t) •
        ((μ₀ / (4 * Real.pi)) • ∫ y in SetLike.coe ΩS, ‖y - x‖⁻¹ • (inclHL ΩS jS) y) := by
  filter_upwards [Lp.coeFn_smul (Real.exp (lam * t)) (Acs μ₀ ΩC ΩS hΩC hΩS jS),
    coeFn_Acs μ₀ ΩC ΩS hΩC hΩS jS] with x hx₁ hx₂
  rw [sourcePotential_expSourceCurrent, hx₁, Pi.smul_apply, hx₂]
end ExponentialWaveforms

section ForcedResponse
variable (μ₀ : ℝ) (ΩC ΩS : Opens Vec3) (hΩC : IsBounded (SetLike.coe ΩC))
  (hΩS : IsBounded (SetLike.coe ΩS)) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
  (η : Vec3 → ℝ) (hη : IsAdmissibleResistivity ΩC η) (hμ₀ : 0 < μ₀)
local notation "lam1" => poleThreshold μ₀ ΩC hΩC η hη
local notation "fwdImp" => forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp
local notation "fwdEquiv" => forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀
local notation "pAcs" => projAcs μ₀ ΩC ΩS hΩC hΩS
local notation "pAsc" => projAsc μ₀ ΩC ΩS hΩC hΩS
local notation "AscOp" => Asc μ₀ ΩC ΩS hΩC hΩS
local notation "AcsOp" => Acs μ₀ ΩC ΩS hΩC hΩS
local notation "xOp" => transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀
/-- Spatial amplitude $\mathbf{j} \in H_L(\Omega_C)$ of the forced MQS response to
$e^{\lambda t}\mathbf{j}_S$ for $\lambda > \lambda_1(\eta)$. -/
def forcedAmplitude (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam) : HL ΩC :=
  (fwdEquiv lam hlam).symm ((-lam) • pAcs jS)
theorem forcedAmplitude_def (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam) :
    forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam =
      (fwdEquiv lam hlam).symm ((-lam) • pAcs jS) := by rfl
/-- Projected forward impedance operator equation satisfied by `forcedAmplitude`. -/
theorem forwardImpedanceOp_forcedAmplitude (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam) :
    fwdImp lam (forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam) =
      -lam • pAcs jS := by
  rw [forcedAmplitude_def, forwardImpedanceEquiv_apply_symm_apply]
/-- Projected variational characterization of `forcedAmplitude` on $H_L(\Omega_C)$ with a
consistent test function $\mathbf{w}_c \in H_L(\Omega_C)$. -/
theorem forcedAmplitude_variational_iff (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam) (j : HL ΩC) :
    j = forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam ↔
      ∀ wc : HL ΩC, ⟪wc, fwdImp lam j⟫_ℝ = -lam * ⟪wc, pAcs jS⟫_ℝ := by
  refine ⟨fun h wc ↦ ?_, fun h ↦ ?_⟩
  · rw [h, forwardImpedanceOp_forcedAmplitude, real_inner_smul_right]
  · simp only [forcedAmplitude_def]
    have h1 := forwardImpedanceEquiv_apply μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam j
    have h2 : fwdImp lam j = -lam • pAcs jS :=
      ext_inner_left ℝ fun wc ↦ (h wc).trans (real_inner_smul_right wc (pAcs jS) (-lam)).symm
    exact (fwdEquiv lam hlam).injective
      ((h1.trans h2).trans ((fwdEquiv lam hlam).apply_symm_apply (-lam • pAcs jS)).symm)
/-- Ambient $L^2(\Omega_C)$ variational characterization of `forcedAmplitude` with a consistent
test function $\mathbf{w}_c \in H_L(\Omega_C)$. -/
theorem forcedAmplitude_variational_ambient_iff (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam)
    (j : HL ΩC) :
    j = forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam ↔
      ∀ wc : HL ΩC,
        ⟪inclHL ΩC wc, mulResistivity ΩC η hη.memLp (inclHL ΩC j) + lam • Acc μ₀ ΩC hΩC j⟫_ℝ =
          -lam * ⟪inclHL ΩC wc, AcsOp jS⟫_ℝ :=
  (forcedAmplitude_variational_iff μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam j).trans
    (forall_congr' fun wc ↦ iff_of_eq (congr (congr_arg Eq
      (inner_forwardImpedanceOp_eq μ₀ ΩC hΩC η hη.memLp lam wc j))
      (congr_arg (-lam * ·) ((congr_arg (⟪wc, ·⟫_ℝ) (projAcs_apply μ₀ ΩC ΩS hΩC hΩS jS)).trans
        (inner_projHL_right ΩC wc (AcsOp jS))))))
/-- Forced exponential eddy current $\mathbf{J}_F(t) = e^{\lambda t}\mathbf{j}$. -/
def expInducedCurrent (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam) (t : ℝ) : HL ΩC :=
  Real.exp (lam * t) • forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam
theorem expInducedCurrent_def (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam) :
    expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam = fun t ↦
      Real.exp (lam * t) • forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam := by rfl
@[simp, grind =] theorem expInducedCurrent_apply (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam)
    (t : ℝ) : expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam t =
      Real.exp (lam * t) • forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam := by rfl
theorem expInducedCurrent_zero (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam) :
    expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam 0 =
      forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam := by simp
/-- Continuity of the forced exponential current $t \mapsto \mathbf{J}_F(t)$. -/
theorem continuous_expInducedCurrent (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam) :
    Continuous (expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const
/-- Classical time derivative of `expInducedCurrent`. -/
theorem hasDerivAt_expInducedCurrent (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam) (t : ℝ) :
    HasDerivAt (expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam)
      (lam • expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul lam
  simpa only [expInducedCurrent_def, expInducedCurrent_apply, smul_smul, mul_comm] using
    hlin.exp.smul_const (forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam)
/-- Weak time derivative of `expInducedCurrent` on $(0, T)$ for every $T \in \mathbb{R}$. -/
theorem hasWeakTimeDerivOn_expInducedCurrent (T : ℝ) (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam) :
    HasWeakTimeDerivOn T (expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam)
      (fun t ↦ lam • expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam t) :=
  hasWeakTimeDerivOn_of_hasDerivAt
    (((continuous_const_smul lam).comp (continuous_expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη
      hμ₀ jS lam hlam)).continuousOn.locallyIntegrableOn isOpen_Ioo.measurableSet)
    fun t _ ↦ hasDerivAt_expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam t
/-- The exponential forced response solves the weak MQS problem on $(0, T)$ for every $T$. -/
theorem expForcedResponse_isWeakMQSSolution (T : ℝ) (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam) :
    IsWeakMQSSolution μ₀ ΩC hΩC η hη.memLp T
      (expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam)
      (fun t ↦ Acc μ₀ ΩC hΩC
        (lam • expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam t))
      (fun t ↦ AcsOp (lam • expSourceCurrent jS lam t)) := by
  let j := forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam
  refine (proj_governing_eq_of_weakTimeDeriv μ₀ ΩC ΩS hΩC hΩS η hη.memLp
    (fun t ↦ lam • expSourceCurrent jS lam t)
    (hasWeakTimeDerivOn_expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ T jS lam
      hlam)).mpr ⟨?_, Filter.Eventually.of_forall fun t ↦ ?_⟩
  · refine MemLp.of_bound (continuous_expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam
      hlam).aestronglyMeasurable (Real.exp (|lam| * max T 0) * ‖j‖) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    rw [expInducedCurrent_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right
      (le_abs_self lam) ht.1.le).trans (mul_le_mul_of_nonneg_left (ht.2.le.trans (le_max_left T 0))
        (abs_nonneg lam)))) (norm_nonneg _)
  · have hsol : projResistivityOp ΩC η hη.memLp j + lam • projAcc μ₀ ΩC hΩC j = -lam • pAcs jS :=
      (forwardImpedanceOp_apply μ₀ ΩC hΩC η hη.memLp lam j).symm.trans
        (forwardImpedanceOp_forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam)
    simp only [expInducedCurrent_apply, expSourceCurrent_apply]
    exact clm_eq_add_smul_real (projResistivityOp ΩC η hη.memLp) (projAcc μ₀ ΩC hΩC) pAcs
      (Real.exp (lam * t)) lam j jS hsol
/-- Spatial amplitude $\mathbf{a}_R = \mathcal{A}_{sc}\mathbf{j}$ of the forced reaction vector
potential. -/
def forcedVectorPotentialAmp (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam) : L2Vec3 ΩS :=
  AscOp (forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam)
theorem forcedVectorPotentialAmp_def (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam) :
    forcedVectorPotentialAmp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam =
      AscOp (forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam) := by rfl
/-- Sensor projection of `forcedVectorPotentialAmp`. -/
theorem projHL_forcedVectorPotentialAmp (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam) :
    projHL ΩS (forcedVectorPotentialAmp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam) =
      pAsc (forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam) :=
  (projAsc_apply μ₀ ΩC ΩS hΩC hΩS _).symm
/-- Variational pairing for `forcedVectorPotentialAmp` on $H_L(\Omega_S)$. -/
theorem inner_forcedVectorPotentialAmp_eq (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam)
    (ws : HL ΩS) :
    ⟪forcedVectorPotentialAmp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam, inclHL ΩS ws⟫_ℝ =
      ⟪AscOp (forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam),
        inclHL ΩS ws⟫_ℝ := by rfl
/-- Time-domain reaction vector potential of the forced exponential response. -/
theorem reactionVectorPotential_expInducedCurrent (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam)
    (t : ℝ) :
    reactionVectorPotential μ₀ ΩC ΩS hΩC hΩS
        (expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam) t =
      Real.exp (lam * t) •
        forcedVectorPotentialAmp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam := by
  simp only [reactionVectorPotential_apply, expInducedCurrent_apply, ContinuousLinearMap.map_smul,
    forcedVectorPotentialAmp_def]
/-- Spatial amplitude $\mathbf{e}_R = -\lambda\mathcal{A}_{sc}\mathbf{j} - \nabla\varphi_R$ of
the forced reaction electric field. -/
def forcedElectricFieldAmp (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam)
    (φAmp : TauCeti.W1p volume ΩS 2) : L2Vec3 ΩS :=
  -(lam • AscOp (forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam)) -
    TauCeti.W1p.gradient φAmp
theorem forcedElectricFieldAmp_def (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam)
    (φAmp : TauCeti.W1p volume ΩS 2) :
    forcedElectricFieldAmp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam φAmp =
      -(lam • AscOp (forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam)) -
        TauCeti.W1p.gradient φAmp := by rfl
/-- Variational pairing for `forcedElectricFieldAmp` on $H_L(\Omega_S)$. -/
theorem inner_forcedElectricFieldAmp_eq (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam)
    (φAmp : TauCeti.W1p volume ΩS 2) (ws : HL ΩS) :
    ⟪forcedElectricFieldAmp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam φAmp, inclHL ΩS ws⟫_ℝ =
      -lam * ⟪AscOp (forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam),
        inclHL ΩS ws⟫_ℝ := by
  simp only [forcedElectricFieldAmp_def, inner_sub_left (𝕜 := ℝ), inner_neg_left (𝕜 := ℝ),
    real_inner_smul_left, neg_mul, inner_gradient_inclHL_eq_zero, sub_zero]
/-- Compressed forced electric field amplitude equals the transfer operator
$\mathcal{H}_\eta(\lambda)$. -/
theorem projHL_forcedElectricFieldAmp_eq_transferOp (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam)
    (φAmp : TauCeti.W1p volume ΩS 2) :
    projHL ΩS (forcedElectricFieldAmp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam φAmp) =
      xOp lam hlam jS :=
  (congr_arg (projHL ΩS) (forcedElectricFieldAmp_def μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam
    φAmp)).trans
    ((clm_map_neg_sub_smul_real (projHL ΩS) lam _ _ (projHL_gradient_eq_zero ΩS φAmp)).trans
      ((congr_arg (-lam • ·) (projAsc_apply μ₀ ΩC ΩS hΩC hΩS _).symm).trans
        (transferOp_apply_of_forwardImpedanceOp_eq μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam
          (forwardImpedanceOp_forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam
            hlam)).symm))
/-- Compressed time-domain forced reaction electric field equals
$e^{\lambda t}\mathcal{H}_\eta(\lambda)\mathbf{j}_S$. -/
theorem projHL_forcedReactionElectricField_eq_transferOp (jS : HL ΩS) (lam : ℝ)
    (hlam : lam1 < lam) (φR : ℝ → TauCeti.W1p volume ΩS 2) (t : ℝ) :
    projHL ΩS (reactionElectricField ΩS (fun s ↦ Real.exp (lam * s) •
        (lam • AscOp (forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam))) φR t) =
      Real.exp (lam * t) • xOp lam hlam jS :=
  (projHL_reactionElectricField_eq ΩS _ φR t).trans
    ((clm_map_smul_smul_real (projHL ΩS) (Real.exp (lam * t)) lam _).trans
      (congr_arg (Real.exp (lam * t) • ·)
        ((congr_arg (-lam • ·) (projAsc_apply μ₀ ΩC ΩS hΩC hΩS _).symm).trans
          (transferOp_apply_of_forwardImpedanceOp_eq μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam
            (forwardImpedanceOp_forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam
              hlam)).symm)))
/-- Decomposition of any weak MQS solution driven by `expSourceCurrent` into the transient modal
series plus the exponential forced response. -/
theorem exp_weakMQSSolution_split {T : ℝ} (hT : 0 < T) {J : ℝ → HL ΩC} {dtAccJ : ℝ → L2Vec3 ΩC}
    (jS : HL ΩS) (lam : ℝ) (hlam : lam1 < lam)
    (hJ : IsWeakMQSSolution μ₀ ΩC hΩC η hη.memLp T J dtAccJ
      (fun t ↦ AcsOp (lam • expSourceCurrent jS lam t)))
    (hcJ : ContinuousWithinAt J (Ici 0) 0) :
    J =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦
      transientResponse μ₀ ΩC hΩC hΩC_ne η hη hμ₀
          (J 0 - forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam) t +
        expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam t := by
  simpa only [expInducedCurrent_zero] using
    weakMQSSolution_ae_eq_transientResponse_add_forced μ₀ ΩC hΩC hΩC_ne η hη hμ₀ hT hJ
      (expForcedResponse_isWeakMQSSolution μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ T jS lam hlam) hcJ
      (continuous_expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam
        hlam).continuousWithinAt
/-- Projected transient reaction electric field
$-\mathcal{P}_S \mathcal{A}_{sc}[\partial_t \mathbf{J}_{\mathrm{tr}}(t)]$. -/
def transientReactionElectricFieldProj (u₀ : HL ΩC) (t : ℝ) : HL ΩS :=
  -pAsc (transientResponseDeriv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u₀ t)
theorem transientReactionElectricFieldProj_def (u₀ : HL ΩC) :
    transientReactionElectricFieldProj μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ u₀ = fun t ↦
      -pAsc (transientResponseDeriv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u₀ t) := by rfl
@[simp, grind =] theorem transientReactionElectricFieldProj_apply (u₀ : HL ΩC) (t : ℝ) :
    transientReactionElectricFieldProj μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ u₀ t =
      -pAsc (transientResponseDeriv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u₀ t) := by rfl
/-- Projected transient reaction electric field matches `projHL (reactionElectricField ...)`. -/
theorem projHL_transientReactionElectricField_eq (u₀ : HL ΩC)
    (φR : ℝ → TauCeti.W1p volume ΩS 2) (t : ℝ) :
    projHL ΩS (reactionElectricField ΩS (fun s ↦ AscOp
        (transientResponseDeriv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u₀ s)) φR t) =
      transientReactionElectricFieldProj μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ u₀ t :=
  projHL_reactionElectricField_eq_neg_projAsc μ₀ ΩC ΩS hΩC hΩS _ φR t
/-- Splitting of the compressed reaction electric field into transient and forced parts. -/
theorem projHL_splitReactionElectricField_eq (u₀ : HL ΩC) (jS : HL ΩS) (lam : ℝ)
    (hlam : lam1 < lam) (φR : ℝ → TauCeti.W1p volume ΩS 2) (t : ℝ) :
    projHL ΩS (reactionElectricField ΩS (fun s ↦ AscOp
        (transientResponseDeriv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u₀ s +
          lam • expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam s)) φR t) =
      transientReactionElectricFieldProj μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ u₀ t +
        Real.exp (lam * t) • xOp lam hlam jS := by
  have hH := (transferOp_apply_of_forwardImpedanceOp_eq μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀
    lam hlam (forwardImpedanceOp_forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀
      jS lam hlam)).symm
  refine (projHL_reactionElectricField_eq_neg_projAsc μ₀ ΩC ΩS hΩC hΩS _ φR t).trans ?_
  simp only [expInducedCurrent_apply]
  exact (clm_map_add_smul_neg_real pAsc _ _ _ _).trans (congr_arg₂ (· + ·)
    (transientReactionElectricFieldProj_apply μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ u₀ t).symm
    (congr_arg (Real.exp (lam * t) • ·) hH))
/-- Large-time exponential bound $\mathcal{O}(e^{-t/\tau_1(\eta)})$ for the transient reaction
electric field projection. -/
theorem transientElectricFieldProj_isBigO_exp (u₀ : HL ΩC) :
    (fun t ↦ transientReactionElectricFieldProj μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ u₀ t)
      =O[atTop] fun t ↦ Real.exp (-t / tau1 μ₀ ΩC hΩC η hη) := by
  obtain ⟨C, hC⟩ := (transientResponseDeriv_isBigO_exp μ₀ ΩC hΩC hΩC_ne η hη hμ₀ u₀).bound
  refine IsBigO.of_bound (‖pAsc‖ * C) ?_
  filter_upwards [hC] with t ht
  rw [transientReactionElectricFieldProj_apply, norm_neg, mul_assoc]
  exact (le_opNorm pAsc _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
/-- Large-$t$ dominance of the forced reaction electric field over the transient part whenever
$\lambda > \lambda_1(\eta)$ and $\mathcal{H}_\eta(\lambda)\mathbf{j}_S \ne 0$. -/
theorem tendsto_norm_transient_div_forced_zero (u₀ : HL ΩC) (jS : HL ΩS) {lam : ℝ}
    (hlam : lam1 < lam) (hnonzero : xOp lam hlam jS ≠ 0) :
    Tendsto (fun t ↦
      ‖transientReactionElectricFieldProj μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ u₀ t‖ /
        ‖Real.exp (lam * t) • xOp lam hlam jS‖)
      atTop (𝓝 0) := by
  let h := xOp lam hlam jS
  have hh : 0 < ‖h‖ := norm_pos_iff.mpr hnonzero
  have hτ₁ : 0 < tau1 μ₀ ΩC hΩC η hη := tau1_pos hμ₀ ΩC hΩC hΩC_ne η hη
  have hrate : 0 < lam + (tau1 μ₀ ΩC hΩC η hη)⁻¹ := by
    rw [poleThreshold_def, neg_div, one_div] at hlam; linarith
  obtain ⟨C, hC⟩ :=
    (transientElectricFieldProj_isBigO_exp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ u₀).bound
  have hlim : Tendsto
      (fun t : ℝ ↦ (C / ‖h‖) * Real.exp (-(lam + (tau1 μ₀ ΩC hΩC η hη)⁻¹) * t))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, mul_zero] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hC] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at ht
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖transientReactionElectricFieldProj μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ u₀ t‖ /
        (Real.exp (lam * t) * ‖h‖)
      ≤ (C * Real.exp (-t / tau1 μ₀ ΩC hΩC η hη)) / (Real.exp (lam * t) * ‖h‖) :=
        div_le_div_of_nonneg_right ht (mul_pos (Real.exp_pos _) hh).le
    _ = (C / ‖h‖) * Real.exp (-(lam + (tau1 μ₀ ΩC hΩC η hη)⁻¹) * t) := by
        have hexp : Real.exp (-t / tau1 μ₀ ΩC hΩC η hη) / Real.exp (lam * t) =
            Real.exp (-(lam + (tau1 μ₀ ΩC hΩC η hη)⁻¹) * t) := by
          rw [← Real.exp_sub]; congr 1; ring
        rw [← hexp]; ring
end ForcedResponse

private lemma disjoint_closure_coaxial_balls :
    Disjoint (closure (Metric.ball (0 : Vec3) 1))
      (closure (Metric.ball (WithLp.toLp 2 ![0, 0, 3] : Vec3) 1)) := by
  refine (Metric.closedBall_disjoint_closedBall ?_).mono
    closure_ball_subset_closedBall closure_ball_subset_closedBall
  have hdist : dist (0 : Vec3) (WithLp.toLp 2 ![0, 0, 3]) = 3 := by
    rw [dist_zero_left, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]; simp
  linarith

/-- Concrete 3D non-vacuity witness on disjoint coaxial unit balls $\Omega_C = B(0, 1)$ and
$\Omega_S = B((0, 0, 3), 1)$ with $\mu_0 = 1$, $\eta \equiv 1$, and $\lambda = 1 > \lambda_1(\eta)$,
producing a coil current $\mathbf{j}_S \in H_L(\Omega_S)$ with $\mathcal{H}_\eta(1)\mathbf{j}_S
\ne 0$ and vanishing transient-to-forced ratio as $t \to \infty$. -/
theorem exists_coaxial_balls_exp_dominance :
    let ΩC : Opens Vec3 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let ΩS : Opens Vec3 := ⟨Metric.ball (WithLp.toLp 2 ![0, 0, 3]) 1, Metric.isOpen_ball⟩
    let hΩC_ne : (SetLike.coe ΩC).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    let η : Vec3 → ℝ := fun _ ↦ 1
    let hη : IsAdmissibleResistivity ΩC η := isAdmissibleResistivity_const ΩC zero_lt_one
    let hlam : poleThreshold 1 ΩC Metric.isBounded_ball η hη < 1 :=
      (poleThreshold_nonpos 1 ΩC Metric.isBounded_ball η hη).trans_lt zero_lt_one
    Disjoint (closure (SetLike.coe ΩC)) (closure (SetLike.coe ΩS)) ∧
      ∃ jS : HL ΩS,
        transferOp 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne η hη
            zero_lt_one 1 hlam jS ≠ 0 ∧
          ∀ u₀ : HL ΩC,
            Tendsto (fun t ↦
              ‖transientReactionElectricFieldProj 1 ΩC ΩS Metric.isBounded_ball
                  Metric.isBounded_ball hΩC_ne η hη zero_lt_one u₀ t‖ /
                ‖Real.exp (1 * t) • transferOp 1 ΩC ΩS Metric.isBounded_ball
                  Metric.isBounded_ball hΩC_ne η hη zero_lt_one 1 hlam jS‖)
              atTop (𝓝 0) := by
  intro ΩC ΩS hΩC_ne η hη hlam
  obtain ⟨jS, hpos, _⟩ :=
    exists_inner_transferOp_self_pos_coaxial_balls (μ₀ := 1) zero_lt_one η hη 1 hlam one_ne_zero
  have hjS_ne : transferOp 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball hΩC_ne η hη
      zero_lt_one 1 hlam jS ≠ 0 := fun h0 ↦ by
    dsimp only at hpos; rw [h0, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
  exact ⟨disjoint_closure_coaxial_balls, jS, hjS_ne, fun u₀ ↦
    tendsto_norm_transient_div_forced_zero 1 ΩC ΩS Metric.isBounded_ball Metric.isBounded_ball
      hΩC_ne η hη zero_lt_one u₀ jS hlam hjS_ne⟩

/-! ### Part 2: Section 3.2 — Complexification, Bochner Laplace Transform, and Transfer Operator -/

section ComplexSpaces
/-- Hilbert-space complexification $H_L(\Omega)_{\mathbb{C}}$ equipped with its $L^2$ inner
product. -/
abbrev HLℂ (Ω : Opens Vec3) := WithLp 2 (TauCeti.Complexification (HL Ω))
/-- Hilbert-space complexification $L^2(\Omega; \mathbb{R}^3)_{\mathbb{C}}$. -/
abbrev L2Vec3ℂ (Ω : Opens Vec3) := WithLp 2 (TauCeti.Complexification (L2Vec3 Ω))
/-- Isometric real-linear embedding $x \mapsto x + i 0$ into the Hilbert complexification. -/
def toComplex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →ₗᵢ[ℝ] WithLp 2 (TauCeti.Complexification E) where
  toFun x := WithLp.toLp 2 (TauCeti.Complexification.ofReal x)
  map_add' _ _ := by apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext <;> simp
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext <;> simp
  norm_map' x := WithLp.complexification_norm_toLp_ofReal x
@[simp, grind =] theorem toComplex_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    toComplex x = WithLp.toLp 2 (TauCeti.Complexification.ofReal x) := by rfl
/-- Isometric embedding $H_L(\Omega) \to H_L(\Omega)_{\mathbb{C}}$. -/
def toComplexHL (Ω : Opens Vec3) : HL Ω →ₗᵢ[ℝ] HLℂ Ω := toComplex
theorem toComplexHL_def (Ω : Opens Vec3) :
    toComplexHL Ω = (toComplex : HL Ω →ₗᵢ[ℝ] HLℂ Ω) := by rfl
@[simp, grind =] theorem toComplexHL_apply (Ω : Opens Vec3) (u : HL Ω) :
    toComplexHL Ω u = toComplex u := by rfl
/-- Isometric embedding $L^2(\Omega; \mathbb{R}^3) \to L^2(\Omega; \mathbb{R}^3)_{\mathbb{C}}$. -/
def toComplexL2 (Ω : Opens Vec3) : L2Vec3 Ω →ₗᵢ[ℝ] L2Vec3ℂ Ω := toComplex
theorem toComplexL2_def (Ω : Opens Vec3) :
    toComplexL2 Ω = (toComplex : L2Vec3 Ω →ₗᵢ[ℝ] L2Vec3ℂ Ω) := by rfl
@[simp, grind =] theorem toComplexL2_apply (Ω : Opens Vec3) (u : L2Vec3 Ω) :
    toComplexL2 Ω u = toComplex u := by rfl
/-- Continuous real-part projection on the Hilbert-space complexification. -/
def reCLM_ℂ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    WithLp 2 (TauCeti.Complexification E) →L[ℝ] E :=
  (WithLp.fstL 2 ℝ E E).comp
    (WithLp.complexificationEquivProd E).toContinuousLinearEquiv.toContinuousLinearMap
theorem reCLM_ℂ_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    reCLM_ℂ E = (WithLp.fstL 2 ℝ E E).comp
      (WithLp.complexificationEquivProd E).toContinuousLinearEquiv.toContinuousLinearMap := by rfl
@[simp, grind =] theorem reCLM_ℂ_apply (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : WithLp 2 (TauCeti.Complexification E)) :
    reCLM_ℂ E z = z.ofLp.re := by simp [reCLM_ℂ_def]
/-- Continuous imaginary-part projection on the Hilbert-space complexification. -/
def imCLM_ℂ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    WithLp 2 (TauCeti.Complexification E) →L[ℝ] E :=
  (WithLp.sndL 2 ℝ E E).comp
    (WithLp.complexificationEquivProd E).toContinuousLinearEquiv.toContinuousLinearMap
theorem imCLM_ℂ_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    imCLM_ℂ E = (WithLp.sndL 2 ℝ E E).comp
      (WithLp.complexificationEquivProd E).toContinuousLinearEquiv.toContinuousLinearMap := by rfl
@[simp, grind =] theorem imCLM_ℂ_apply (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : WithLp 2 (TauCeti.Complexification E)) :
    imCLM_ℂ E z = z.ofLp.im := by simp [imCLM_ℂ_def]
private def toImag {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →ₗᵢ[ℝ] WithLp 2 (TauCeti.Complexification E) where
  toFun x := Complex.I • toComplex x
  map_add' x y := by rw [toComplex.map_add, smul_add]
  map_smul' r x := by rw [toComplex.map_smul, smul_comm, RingHom.id_apply]
  norm_map' x := by
    change ‖Complex.I • toComplex x‖ = ‖x‖
    rw [norm_smul, Complex.norm_I, one_mul, toComplex.norm_map]
private lemma toImag_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) :
    toImag x = Complex.I • toComplex x := rfl
private lemma toComplex_smul_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℂ) (x : E) :
    c • toComplex x = toComplex (c.re • x) + Complex.I • toComplex (c.im • x) := by
  apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext <;> simp
private lemma complexifyL2_toComplex {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →L[ℝ] F) (x : E) : T.complexifyL2 (toComplex x) = toComplex (T x) :=
  T.complexifyL2_toLp_ofReal x
private lemma integrableOn_complexifyL2_comp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →L[ℝ] F) {u : ℝ → E} {p : ℂ}
    (hu : IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) • toComplex (u t)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) • toComplex (T (u t))) (Ioi 0) :=
  (show (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) • toComplex (T (u t))) = fun t : ℝ ↦
      T.complexifyL2 (Complex.exp (-p * (t : ℂ)) • toComplex (u t)) from
    funext fun t ↦ by rw [T.complexifyL2.map_smul, complexifyL2_toComplex]) ▸
    T.complexifyL2.integrable_comp hu
private lemma integrableOn_neg_toComplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : ℝ → E} {p : ℂ}
    (hu : IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) • toComplex (u t)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) • toComplex (-u t)) (Ioi 0) :=
  (show (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) • toComplex (-u t)) = fun t : ℝ ↦
      -(Complex.exp (-p * (t : ℂ)) • toComplex (u t)) from
    funext fun t ↦ by rw [toComplex.map_neg, smul_neg]) ▸ hu.neg
end ComplexSpaces

section BochnerLaplace
local notation "ExpInt(" u ", " p ")" =>
  IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) • toComplex (u t)) (Ioi (0 : ℝ))
/-- Bochner Laplace transform $\mathcal{L}[f](p) = \int_0^\infty e^{-p t} f(t)\,\mathrm{d}t$
into a complex normed space. -/
def bochnerLaplace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : ℝ → F) (p : ℂ) : F :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-p * (t : ℂ)) • f t
theorem bochnerLaplace_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : ℝ → F)
    (p : ℂ) :
    bochnerLaplace f p = ∫ t in Ioi (0 : ℝ), Complex.exp (-p * (t : ℂ)) • f t := by rfl
/-- Bochner Laplace transform of a real Hilbert-valued signal $u : \mathbb{R} \to E$ into
$E_{\mathbb{C}}$. -/
def bochnerLaplaceReal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℝ → E) (p : ℂ) : WithLp 2 (TauCeti.Complexification E) :=
  ∫ t in Ioi (0 : ℝ),
    Complex.exp (-p * (t : ℂ)) • WithLp.toLp 2 (TauCeti.Complexification.ofReal (u t))
theorem bochnerLaplaceReal_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℝ → E) (p : ℂ) :
    bochnerLaplaceReal u p = ∫ t in Ioi (0 : ℝ),
      Complex.exp (-p * (t : ℂ)) • WithLp.toLp 2 (TauCeti.Complexification.ofReal (u t)) := by rfl
theorem bochnerLaplaceReal_eq_bochnerLaplace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℝ → E) (p : ℂ) :
    bochnerLaplaceReal u p = bochnerLaplace (fun t ↦ toComplex (u t)) p := by rfl
/-- Additivity of `bochnerLaplace`. -/
theorem bochnerLaplace_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f g : ℝ → F}
    {p : ℂ} (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) • f t) (Ioi (0 : ℝ)))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) • g t) (Ioi (0 : ℝ))) :
    bochnerLaplace (f + g) p = bochnerLaplace f p + bochnerLaplace g p := by
  simp only [bochnerLaplace_def, Pi.add_apply, smul_add]; exact integral_add hf hg
/-- Complex scalar homogeneity of `bochnerLaplace`. -/
theorem bochnerLaplace_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (c : ℂ)
    (f : ℝ → F) (p : ℂ) : bochnerLaplace (fun t ↦ c • f t) p = c • bochnerLaplace f p := by
  simp only [bochnerLaplace_def, smul_comm _ c, integral_smul]
/-- Continuous $\mathbb{C}$-linear operators commute with `bochnerLaplace`. -/
theorem bochnerLaplace_clm_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L : F →L[ℂ] G) {f : ℝ → F} {p : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) • f t) (Ioi (0 : ℝ))) :
    L (bochnerLaplace f p) = bochnerLaplace (fun t ↦ L (f t)) p := by
  simpa only [bochnerLaplace_def, map_smul] using (L.integral_comp_comm hf).symm
/-- Additivity of `bochnerLaplaceReal`. -/
theorem bochnerLaplaceReal_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : ℝ → E} {p : ℂ} (hu : ExpInt(u, p)) (hv : ExpInt(v, p)) :
    bochnerLaplaceReal (u + v) p = bochnerLaplaceReal u p + bochnerLaplaceReal v p := by
  rw [bochnerLaplaceReal_eq_bochnerLaplace,
    show (fun t ↦ toComplex ((u + v) t)) = (fun t ↦ toComplex (u t)) + fun t ↦ toComplex (v t)
      from funext fun t ↦ toComplex.map_add (u t) (v t)]
  exact bochnerLaplace_add hu hv
/-- Negation commutes with `bochnerLaplaceReal`. -/
theorem bochnerLaplaceReal_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℝ → E) (p : ℂ) : bochnerLaplaceReal (-u) p = -bochnerLaplaceReal u p := by
  simp only [bochnerLaplaceReal_eq_bochnerLaplace, bochnerLaplace_def, Pi.neg_apply,
    toComplex.map_neg, smul_neg, integral_neg]
/-- Subtraction commutes with `bochnerLaplaceReal`. -/
theorem bochnerLaplaceReal_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : ℝ → E} {p : ℂ} (hu : ExpInt(u, p)) (hv : ExpInt(v, p)) :
    bochnerLaplaceReal (u - v) p = bochnerLaplaceReal u p - bochnerLaplaceReal v p := by
  rw [sub_eq_add_neg]
  refine (bochnerLaplaceReal_add hu (integrableOn_neg_toComplex hv)).trans ?_
  change bochnerLaplaceReal u p + bochnerLaplaceReal (-v) p = _
  rw [bochnerLaplaceReal_neg, ← sub_eq_add_neg]
/-- Real scalar homogeneity of `bochnerLaplaceReal`. -/
theorem bochnerLaplaceReal_const_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (u : ℝ → E) (p : ℂ) :
    bochnerLaplaceReal (fun t ↦ c • u t) p = c • bochnerLaplaceReal u p := by
  have heq : (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) • toComplex (c • u t)) =
      fun t : ℝ ↦ (c : ℂ) • (Complex.exp (-p * (t : ℂ)) • toComplex (u t)) := funext fun t ↦ by
    rw [toComplex.map_smul, ← Complex.coe_smul, smul_comm]
  rw [bochnerLaplaceReal_eq_bochnerLaplace, bochnerLaplace_def, heq, integral_smul,
    Complex.coe_smul, bochnerLaplaceReal_eq_bochnerLaplace, bochnerLaplace_def]
/-- Continuous $\mathbb{C}$-linear complexifications commute with `bochnerLaplaceReal`. -/
theorem complexifyL2_bochnerLaplaceReal {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T : E →L[ℝ] F) {u : ℝ → E} {p : ℂ} (hu : ExpInt(u, p)) :
    T.complexifyL2 (bochnerLaplaceReal u p) = bochnerLaplaceReal (fun t ↦ T (u t)) p := by
  rw [bochnerLaplaceReal_eq_bochnerLaplace, bochnerLaplace_clm_comp T.complexifyL2 hu]
  congr 1; funext t; exact complexifyL2_toComplex T (u t)
/-- At a real parameter $p = \lambda \in \mathbb{R}$, `bochnerLaplaceReal` is the real
embedding of the real Bochner Laplace integral $\int_0^\infty e^{-\lambda t} u(t)\,\mathrm{d}t$. -/
theorem bochnerLaplaceReal_ofReal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : ℝ → E) (lam : ℝ) :
    bochnerLaplaceReal u (lam : ℂ) =
      toComplex (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) • u t) := by
  have heq : (fun t : ℝ ↦ Complex.exp (-(lam : ℂ) * (t : ℂ)) • toComplex (u t)) =
      fun t : ℝ ↦ toComplex (Real.exp (-lam * t) • u t) := funext fun t ↦ by
    rw [toComplex.map_smul, ← Complex.coe_smul]; congr 1; push_cast; rfl
  rw [bochnerLaplaceReal_eq_bochnerLaplace, bochnerLaplace_def, heq]
  exact toComplex.integral_comp_comm (fun t ↦ Real.exp (-lam * t) • u t)
/-- Exponential kernel integrability for $\mathrm{Re}(p) > \lambda$. -/
theorem integrableOn_exp_smul_toComplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) {lam : ℝ} {p : ℂ} (hlam : lam < p.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) • toComplex (Real.exp (lam * t) • x))
      (Ioi (0 : ℝ)) := by
  let q := p - (lam : ℂ)
  have hq : 0 < q.re := by simp [q, hlam]
  have heq : (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) • toComplex (Real.exp (lam * t) • x)) =
      fun t : ℝ ↦ Complex.exp (-q * (t : ℂ)) • toComplex x := funext fun t ↦ by
    rw [toComplex.map_smul, ← Complex.coe_smul, smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast [q]; ring
  rw [heq]
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).smul_const ‖x‖)
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).smul continuous_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul, Complex.norm_exp, toComplex.norm_map, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _); simp
/-- Explicit Laplace transform of an exponential signal $t \mapsto e^{\lambda t} x$ for
$\mathrm{Re}(p) > \lambda$. -/
theorem bochnerLaplaceReal_exp_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) {lam : ℝ} {p : ℂ} (hlam : lam < p.re) :
    bochnerLaplaceReal (fun t ↦ Real.exp (lam * t) • x) p = (p - (lam : ℂ))⁻¹ • toComplex x := by
  let q := p - (lam : ℂ)
  have hq : 0 < q.re := by simp [q, hlam]
  have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq
  have heq : (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) • toComplex (Real.exp (lam * t) • x)) =
      fun t : ℝ ↦ Complex.exp (-q * (t : ℂ)) • toComplex x := funext fun t ↦ by
    rw [toComplex.map_smul, ← Complex.coe_smul, smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast [q]; ring
  rw [bochnerLaplaceReal_eq_bochnerLaplace, bochnerLaplace_def, heq, integral_smul_const]; congr 1
  let F : ℝ → ℂ := fun t ↦ -q⁻¹ * Complex.exp (-q * (t : ℂ))
  have hF_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (Complex.exp (-q * (t : ℂ))) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -q * (s : ℂ)) (-q) t := by
      simpa only [Complex.ofReal_one, mul_one] using (hasDerivAt_id' t).ofReal_comp.const_mul (-q)
    convert hlin.cexp.const_mul (-q⁻¹) using 1; field_simp [hq_ne]
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hnorm : Tendsto (fun t : ℝ ↦ ‖-q⁻¹‖ * Real.exp (-q.re * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, id_eq, mul_zero] using tendsto_const_nhds.mul
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hq)))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (hnorm.congr fun t ↦ by
      dsimp only [F]; rw [norm_mul, Complex.norm_exp]; congr 2; simp)
  have hint_sc : IntegrableOn (fun t : ℝ ↦ Complex.exp (-q * (t : ℂ))) (Ioi (0 : ℝ)) :=
    Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0)
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by rw [Complex.norm_exp]; simp)
  simpa only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub, neg_neg]
    using integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint_sc hF_lim
/-- Explicit Laplace transform of the forced exponential induced current `expInducedCurrent`. -/
theorem bochnerLaplaceReal_expInducedCurrent (μ₀ : ℝ) (ΩC ΩS : Opens Vec3)
    (hΩC : IsBounded (SetLike.coe ΩC)) (hΩS : IsBounded (SetLike.coe ΩS))
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (η : Vec3 → ℝ) (hη : IsAdmissibleResistivity ΩC η)
    (hμ₀ : 0 < μ₀) (jS : HL ΩS) {lam : ℝ} (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) {p : ℂ}
    (hp : lam < p.re) :
    bochnerLaplaceReal (expInducedCurrent μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam) p =
      (p - (lam : ℂ))⁻¹ •
        toComplexHL ΩC (forcedAmplitude μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ jS lam hlam) := by
  rw [expInducedCurrent_def, toComplexHL_apply]; exact bochnerLaplaceReal_exp_smul _ hp
end BochnerLaplace

section WeakTimeLaplaceIBP
local notation "ExpInt(" u ", " p ")" =>
  IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) • toComplex (u t)) (Ioi (0 : ℝ))
private lemma integrableOn_Ioo_of_integrableOn_exp_Ioi {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℝ → E} {p : ℂ} {T : ℝ} (hf : ExpInt(f, p)) :
    IntegrableOn f (Ioo 0 T) := by
  let g : ℝ → WithLp 2 (TauCeti.Complexification E) :=
    fun t ↦ Complex.exp (-p * (t : ℂ)) • toComplex (f t)
  have hg_sub : IntegrableOn g (Ioo 0 T) := hf.mono_set Ioo_subset_Ioi_self
  have hmul : IntegrableOn (fun t : ℝ ↦ Complex.exp (p * (t : ℂ)) • g t) (Ioo 0 T) := by
    refine (hg_sub.norm.const_mul (Real.exp (|p.re| * max T 0))).mono'
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.smul
        hg_sub.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_smul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (mul_le_mul_of_nonneg_right (le_abs_self p.re) ht.1.le).trans
      (mul_le_mul_of_nonneg_left (ht.2.le.trans (le_max_left T 0)) (abs_nonneg p.re))
  refine ((reCLM_ℂ E).integrable_comp hmul).congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [g]
  rw [smul_smul, ← Complex.exp_add, show p * (t : ℂ) + -p * (t : ℂ) = 0 by ring,
    Complex.exp_zero, one_smul, reCLM_ℂ_apply, toComplex_apply]; simp
private lemma Ioi_zero_eq_iUnion_Ioo : Ioi (0 : ℝ) = ⋃ N : ℕ, Ioo (0 : ℝ) ((N : ℝ) + 1) := by
  ext t; simp only [mem_iUnion, mem_Ioi, mem_Ioo]
  exact ⟨fun ht ↦ let ⟨N, hN⟩ := exists_nat_gt t; ⟨N, ht, hN.trans (lt_add_one _)⟩,
    fun ⟨_, ht, _⟩ ↦ ht⟩
private lemma exists_continuousOn_Ici_ae_eq_of_weakTimeDeriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u du : ℝ → E} {p : ℂ}
    (hderiv : ∀ T > 0, HasWeakTimeDerivOn T u du) (hdu_int : ExpInt(du, p)) :
    ∃ v : ℝ → E, ContinuousOn v (Ici (0 : ℝ)) ∧ u =ᵐ[volume.restrict (Ioi (0 : ℝ))] v := by
  have hex (n : ℕ) : ∃ vₙ : ℝ → E, ContinuousOn vₙ (Icc 0 ((n : ℝ) + 1)) ∧
      u =ᵐ[volume.restrict (Ioo 0 ((n : ℝ) + 1))] vₙ := by
    have hd := hasWeakTimeDerivOn_iff.mp (hderiv ((n : ℝ) + 1) (by positivity))
    rw [timeIntervalOpens_def] at hd
    exact TauCeti.HasWeakLineDerivOn.exists_continuousOn_ae_eq hd
      (integrableOn_Ioo_of_integrableOn_exp_Ioi hdu_int)
  choose vn hvn_cont hvn_ae using hex
  have hcompat {m n : ℕ} (hmn : m ≤ n) : EqOn (vn m) (vn n) (Icc 0 ((m : ℝ) + 1)) := by
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hsub_oo : Ioo (0 : ℝ) ((m : ℝ) + 1) ⊆ Ioo 0 ((n : ℝ) + 1) := Ioo_subset_Ioo_right hle
    have hae : vn m =ᵐ[volume.restrict (Ioo 0 ((m : ℝ) + 1))] vn n :=
      (hvn_ae m).symm.trans (ae_restrict_of_ae_restrict_of_subset hsub_oo (hvn_ae n))
    exact (Measure.eqOn_open_of_ae_eq hae isOpen_Ioo ((hvn_cont m).mono Ioo_subset_Icc_self)
      ((hvn_cont n).mono (hsub_oo.trans Ioo_subset_Icc_self))).of_subset_closure
      (hvn_cont m) ((hvn_cont n).mono (Icc_subset_Icc_right hle)) Ioo_subset_Icc_self
      (closure_Ioo (by positivity : (0 : ℝ) ≠ (m : ℝ) + 1)).ge
  let v : ℝ → E := fun t ↦ vn (Nat.floor t) t
  have heq_on (N : ℕ) : EqOn v (vn N) (Icc 0 ((N : ℝ) + 1)) := fun t ht ↦
    (hcompat (le_max_left _ N) ⟨ht.1, (Nat.lt_floor_add_one t).le⟩).trans
      (hcompat (le_max_right _ N) ht).symm
  refine ⟨v, fun t ht ↦ ?_, ?_⟩
  · let N := Nat.floor t
    refine (continuousWithinAt_inter'
      (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds (Nat.lt_floor_add_one t)))).mp ?_
    have hsub : Ici (0 : ℝ) ∩ Iio ((N : ℝ) + 1) ⊆ Icc 0 ((N : ℝ) + 1) :=
      fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩
    exact ((hvn_cont N t ⟨ht, (Nat.lt_floor_add_one t).le⟩).mono hsub).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun _ hs ↦ heq_on N (hsub hs))
      (heq_on N ⟨ht, (Nat.lt_floor_add_one t).le⟩)
  · rw [Ioi_zero_eq_iUnion_Ioo]
    change ∀ᵐ t ∂volume.restrict (⋃ N : ℕ, Ioo (0 : ℝ) ((N : ℝ) + 1)), u t = v t
    rw [ae_restrict_iUnion_iff]; intro N
    filter_upwards [hvn_ae N, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact ht.trans (heq_on N (Ioo_subset_Icc_self hmem)).symm
private lemma eq_of_continuousOn_Ici_tendsto_ae_eq {E : Type*} [NormedAddCommGroup E]
    {u v : ℝ → E} {u₀ : E} (hv : ContinuousOn v (Ici (0 : ℝ)))
    (hae : u =ᵐ[volume.restrict (Ioi (0 : ℝ))] v)
    (hu₀ : Tendsto u (𝓝[Ioi (0 : ℝ)] 0) (𝓝 u₀)) : v 0 = u₀ := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hd₁⟩ :=
    tendsto_nhdsWithin_nhds.mp ((hv 0 self_mem_Ici).mono Ioi_subset_Ici_self) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hd₂⟩ := tendsto_nhdsWithin_nhds.mp hu₀ (ε / 2) (half_pos hε)
  let δ := min δ₁ δ₂
  have hne : (ae (volume.restrict (Ioo 0 δ))).NeBot := ae_restrict_neBot.mpr (by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min hδ₁ hδ₂))).ne')
  obtain ⟨t, ht_eq, ht_mem⟩ := ((ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioi_self : Ioo 0 δ ⊆ Ioi 0) hae).and
      (self_mem_ae_restrict measurableSet_Ioo)).exists
  have hvt := hd₁ ht_mem.1 (by
    rw [Real.dist_0_eq_abs, abs_of_pos ht_mem.1]; exact ht_mem.2.trans_le (min_le_left _ _))
  have hut := hd₂ ht_mem.1 (by
    rw [Real.dist_0_eq_abs, abs_of_pos ht_mem.1]; exact ht_mem.2.trans_le (min_le_right _ _))
  calc dist (v 0) u₀ ≤ dist (v 0) (v t) + dist (u t) u₀ := by
        rw [ht_eq]; exact dist_triangle (v 0) (v t) u₀
    _ ≤ ε / 2 + ε / 2 := add_le_add (by rw [dist_comm]; exact hvt.le) hut.le
    _ = ε := add_halves ε
private lemma intervalIntegral_exp_ibp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u du v : ℝ → E} {p : ℂ} {T : ℝ} (hT : 0 < T)
    (hderiv : HasWeakTimeDerivOn T u du) (hdu_T : IntegrableOn du (Ioo 0 T))
    (hv_T : ContinuousOn v (Icc 0 T)) (hae_T : u =ᵐ[volume.restrict (Ioo 0 T)] v) :
    ∫ t in (0 : ℝ)..T, Complex.exp (-p * (t : ℂ)) • toComplex (du t) =
      Complex.exp (-p * (T : ℂ)) • toComplex (v T) - toComplex (v 0) +
        p • ∫ t in (0 : ℝ)..T, Complex.exp (-p * (t : ℂ)) • toComplex (v t) := by
  have hderiv' := hasWeakTimeDerivOn_iff.mp hderiv
  rw [timeIntervalOpens_def] at hderiv'
  let ψ : ℝ → ℂ := fun t ↦ Complex.exp (-p * (t : ℂ))
  let φ₁ : ℝ → ℝ := fun t ↦ (ψ t).re
  let φ₂ : ℝ → ℝ := fun t ↦ (ψ t).im
  have hψ_deriv (t : ℝ) : HasDerivAt ψ (-p * ψ t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -p * (s : ℂ)) (-p) t := by
      simpa only [Complex.ofReal_one, mul_one] using (hasDerivAt_id' t).ofReal_comp.const_mul (-p)
    convert hlin.cexp using 1; ring
  have hψ_cont : Continuous ψ :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hL_deriv (L : ℂ →L[ℝ] ℝ) (t : ℝ) : HasDerivAt (fun s ↦ L (ψ s)) (L (-p * ψ t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hψ_deriv t)
  have hL_cd (L : ℂ →L[ℝ] ℝ) : ContDiff ℝ 1 (fun t ↦ L (ψ t)) :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hL_deriv L t).differentiableAt, by
      rw [show deriv (fun t ↦ L (ψ t)) = fun t ↦ L (-p * ψ t) from
        funext fun t ↦ (hL_deriv L t).deriv]
      exact L.continuous.comp (continuous_const.mul hψ_cont)⟩
  have hφ₁_deriv (t : ℝ) : deriv φ₁ t = (-p * ψ t).re := (hL_deriv Complex.reCLM t).deriv
  have hφ₂_deriv (t : ℝ) : deriv φ₂ t = (-p * ψ t).im := (hL_deriv Complex.imCLM t).deriv
  have hibp_map (Emap : E →ₗᵢ[ℝ] WithLp 2 (TauCeti.Complexification E)) {φ : ℝ → ℝ}
      (hφ : ContDiff ℝ 1 φ) :
      ∫ t in (0 : ℝ)..T, Emap (deriv φ t • v t) =
        Emap (φ T • v T) - Emap (φ 0 • v 0) - ∫ t in (0 : ℝ)..T, Emap (φ t • du t) := by
    simpa only [Emap.map_sub, ← Emap.intervalIntegral_comp_comm] using congr_arg Emap
      (TauCeti.HasWeakLineDerivOn.integral_deriv_smul_eq_sub hderiv' hdu_T hv_T hae_T hT.le hφ)
  have hdu_ii : IntervalIntegrable du volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hdu_T
  have hdu_ii_map (Emap : E →ₗᵢ[ℝ] WithLp 2 (TauCeti.Complexification E)) {φ : ℝ → ℝ}
      (hφ : ContDiff ℝ 1 φ) : IntervalIntegrable (fun t ↦ Emap (φ t • du t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      (Emap.toContinuousLinearMap.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioo_of_le
        hT.le).mp (hdu_ii.continuousOn_smul hφ.continuous.continuousOn)))
  have hv_ii_map (Emap : E →ₗᵢ[ℝ] WithLp 2 (TauCeti.Complexification E)) {φ : ℝ → ℝ}
      (hφ : ContDiff ℝ 1 φ) : IntervalIntegrable (fun t ↦ Emap (deriv φ t • v t)) volume 0 T :=
    (Emap.continuous.comp_continuousOn
      ((hφ.continuous_deriv le_rfl).continuousOn.smul hv_T)).intervalIntegrable_of_Icc hT.le
  have hφ₁_cd : ContDiff ℝ 1 φ₁ := hL_cd Complex.reCLM
  have hφ₂_cd : ContDiff ℝ 1 φ₂ := hL_cd Complex.imCLM
  have hsum := congr_arg₂ (· + ·) (hibp_map toComplex hφ₁_cd) (hibp_map toImag hφ₂_cd)
  rw [← intervalIntegral.integral_add
    (hv_ii_map toComplex hφ₁_cd) (hv_ii_map toImag hφ₂_cd)] at hsum
  have hlhs_eq : (fun t ↦ toComplex (deriv φ₁ t • v t) + toImag (deriv φ₂ t • v t)) =
      fun t ↦ (-p) • (ψ t • toComplex (v t)) := funext fun t ↦ by
    rw [toImag_apply, hφ₁_deriv t, hφ₂_deriv t, ← toComplex_smul_complex, smul_smul]
  have hrhs_du_eq : (fun t ↦ toComplex (φ₁ t • du t) + toImag (φ₂ t • du t)) =
      fun t ↦ ψ t • toComplex (du t) := funext fun t ↦ by
    rw [toImag_apply, ← toComplex_smul_complex]
  have hbdT : toComplex (φ₁ T • v T) + toImag (φ₂ T • v T) = ψ T • toComplex (v T) := by
    rw [toImag_apply, ← toComplex_smul_complex]
  have hbd0 : toComplex (φ₁ 0 • v 0) + toImag (φ₂ 0 • v 0) = toComplex (v 0) := by
    rw [toImag_apply, ← toComplex_smul_complex]; simp [ψ]
  rw [hlhs_eq, intervalIntegral.integral_smul] at hsum
  calc ∫ t in (0 : ℝ)..T, ψ t • toComplex (du t)
      = (∫ t in (0 : ℝ)..T, toComplex (φ₁ t • du t)) +
          (∫ t in (0 : ℝ)..T, toImag (φ₂ t • du t)) := by
        rw [← intervalIntegral.integral_add
          (hdu_ii_map toComplex hφ₁_cd) (hdu_ii_map toImag hφ₂_cd), hrhs_du_eq]
    _ = ψ T • toComplex (v T) - toComplex (v 0) +
          p • ∫ t in (0 : ℝ)..T, ψ t • toComplex (v t) := by
        rw [neg_smul] at hsum
        rw [← hbdT, ← hbd0, neg_eq_iff_eq_neg.mp hsum]; abel
/-- Laplace integration by parts for a signal with a weak time derivative on every $(0, T)$,
requiring only $L^1(0, \infty)$ exponential integrability of $u$ and $\partial_t u$ (with no
extra at-infinity decay assumption). -/
theorem bochnerLaplaceReal_weakTimeDeriv_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u du : ℝ → E} {u₀ : E} {p : ℂ}
    (hderiv : ∀ T > 0, HasWeakTimeDerivOn T u du) (hu_int : ExpInt(u, p)) (hdu_int : ExpInt(du, p))
    (hu₀ : Tendsto u (𝓝[Ioi (0 : ℝ)] 0) (𝓝 u₀)) :
    bochnerLaplaceReal du p = p • bochnerLaplaceReal u p - toComplex u₀ := by
  obtain ⟨v, hv_cont, huv_ae⟩ := exists_continuousOn_Ici_ae_eq_of_weakTimeDeriv hderiv hdu_int
  have hv0 : v 0 = u₀ := eq_of_continuousOn_Ici_tendsto_ae_eq hv_cont huv_ae hu₀
  let Fv : ℝ → WithLp 2 (TauCeti.Complexification E) :=
    fun t ↦ Complex.exp (-p * (t : ℂ)) • toComplex (v t)
  have hFv_int : IntegrableOn Fv (Ioi (0 : ℝ)) :=
    hu_int.congr (by filter_upwards [huv_ae] with t ht; dsimp only [Fv]; rw [ht])
  have hFv_int_eq : ∫ t in Ioi (0 : ℝ), Fv t = bochnerLaplaceReal u p := by
    rw [bochnerLaplaceReal_eq_bochnerLaplace, bochnerLaplace_def]
    exact integral_congr_ae (huv_ae.symm.mono fun t ht ↦ by dsimp only [Fv]; rw [ht])
  have hFdu_lim : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T,
      Complex.exp (-p * (t : ℂ)) • toComplex (du t)) atTop (𝓝 (bochnerLaplaceReal du p)) := by
    rw [bochnerLaplaceReal_eq_bochnerLaplace, bochnerLaplace_def]
    exact intervalIntegral_tendsto_integral_Ioi 0 hdu_int tendsto_id
  have hFv_lim : Tendsto (fun T : ℝ ↦ p • ∫ t in (0 : ℝ)..T, Fv t) atTop
      (𝓝 (p • bochnerLaplaceReal u p)) :=
    hFv_int_eq ▸
      tendsto_const_nhds.smul (intervalIntegral_tendsto_integral_Ioi 0 hFv_int tendsto_id)
  have hibp_ev : ∀ᶠ T in atTop, Fv T =
      (∫ t in (0 : ℝ)..T, Complex.exp (-p * (t : ℂ)) • toComplex (du t)) -
        p • (∫ t in (0 : ℝ)..T, Fv t) + toComplex u₀ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hibp := intervalIntegral_exp_ibp (p := p) hT (hderiv T hT)
      (integrableOn_Ioo_of_integrableOn_exp_Ioi hdu_int) (hv_cont.mono Icc_subset_Ici_self)
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self huv_ae)
    rw [hv0] at hibp; dsimp only [Fv]; rw [hibp]; abel
  have h_inf : ∀ s ∈ (atTop : Filter ℝ), volume s = ∞ := fun s hs ↦
    let ⟨a, ha⟩ := mem_atTop_sets.mp hs
    top_le_iff.mp (Real.volume_Ici (a := a) ▸ measure_mono fun _ hb ↦ ha _ hb)
  have hzero : bochnerLaplaceReal du p - p • bochnerLaplaceReal u p + toComplex u₀ = 0 :=
    IntegrableAtFilter.eq_zero_of_tendsto ⟨Ioi (0 : ℝ), Ioi_mem_atTop 0, hFv_int⟩ h_inf
      (((hFdu_lim.sub hFv_lim).add tendsto_const_nhds).congr' (hibp_ev.mono fun _ hT ↦ hT.symm))
  exact eq_sub_iff_add_eq.mpr (eq_of_sub_eq_zero (by rw [← hzero]; abel))
/-- Causal Laplace integration by parts ($\mathbf{u}(0^+) = 0$):
$\mathcal{L}[\partial_t \mathbf{u}](p) = p\,\mathcal{L}[\mathbf{u}](p)$. -/
theorem bochnerLaplaceReal_weakTimeDeriv_causal_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u du : ℝ → E} {p : ℂ}
    (hderiv : ∀ T > 0, HasWeakTimeDerivOn T u du) (hu_int : ExpInt(u, p)) (hdu_int : ExpInt(du, p))
    (hu₀ : Tendsto u (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0)) :
    bochnerLaplaceReal du p = p • bochnerLaplaceReal u p := by
  simpa only [map_zero, sub_zero] using
    bochnerLaplaceReal_weakTimeDeriv_eq hderiv hu_int hdu_int hu₀
end WeakTimeLaplaceIBP

section ComplexForwardImpedance
variable (μ₀ : ℝ) (ΩC : Opens Vec3) (hΩC : IsBounded (SetLike.coe ΩC)) (η : Vec3 → ℝ)
/-- Complexified MQS forward impedance operator
$\mathcal{P}_C(\eta \mathcal{I} + p\mathcal{A}_{cc})\mathcal{P}_C$ on
$H_L(\Omega_C)_{\mathbb{C}}$. -/
def complexForwardImpedanceOp (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (p : ℂ) :
    HLℂ ΩC →L[ℂ] HLℂ ΩC :=
  (projResistivityOp ΩC η hη).complexifyL2 + p • (projAcc μ₀ ΩC hΩC).complexifyL2
theorem complexForwardImpedanceOp_def (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC)))
    (p : ℂ) :
    complexForwardImpedanceOp μ₀ ΩC hΩC η hη p =
      (projResistivityOp ΩC η hη).complexifyL2 + p • (projAcc μ₀ ΩC hΩC).complexifyL2 := by rfl
@[simp, grind =] theorem complexForwardImpedanceOp_apply
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (p : ℂ) (z : HLℂ ΩC) :
    complexForwardImpedanceOp μ₀ ΩC hΩC η hη p z =
      (projResistivityOp ΩC η hη).complexifyL2 z + p • (projAcc μ₀ ΩC hΩC).complexifyL2 z := by rfl
/-- At a real parameter $p = \lambda \in \mathbb{R}$, `complexForwardImpedanceOp` is the
complexification of `forwardImpedanceOp`. -/
theorem complexForwardImpedanceOp_ofReal (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC)))
    (lam : ℝ) :
    complexForwardImpedanceOp μ₀ ΩC hΩC η hη (lam : ℂ) =
      (forwardImpedanceOp μ₀ ΩC hΩC η hη lam).complexifyL2 := by
  refine ContinuousLinearMap.ext fun z ↦ WithLp.ofLp_injective 2 ?_
  apply TauCeti.Complexification.ext <;>
    simp [complexForwardImpedanceOp_apply, forwardImpedanceOp_apply]
/-- Real part of the complex quadratic form of `complexForwardImpedanceOp` splits into the
real quadratic forms of `forwardImpedanceOp ... p.re` on real and imaginary parts. -/
theorem re_inner_complexForwardImpedanceOp_eq
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) (p : ℂ) (z : HLℂ ΩC) :
    (⟪z, complexForwardImpedanceOp μ₀ ΩC hΩC η hη p z⟫_ℂ).re =
      ⟪z.ofLp.re, forwardImpedanceOp μ₀ ΩC hΩC η hη p.re z.ofLp.re⟫_ℝ +
        ⟪z.ofLp.im, forwardImpedanceOp μ₀ ΩC hΩC η hη p.re z.ofLp.im⟫_ℝ := by
  simp only [complexForwardImpedanceOp_def, forwardImpedanceOp_def]
  exact re_inner_complexify_add_smul (projResistivityOp ΩC η hη) (projAcc μ₀ ΩC hΩC)
    (isSelfAdjoint_projAcc μ₀ ΩC hΩC) p z
private lemma le_inner_forwardImpedanceOp_norm_sq_real (hμ₀ : 0 < μ₀)
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (hη : IsAdmissibleResistivity ΩC η) {η₀ : ℝ}
    (hη₀ : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), η₀ ≤ η x) {lam : ℝ}
    (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) (w : HL ΩC) :
    η₀ * (1 + min 0 lam * tau1 μ₀ ΩC hΩC η hη) * ‖w‖ ^ 2 ≤
      ⟪w, forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam w⟫_ℝ := by
  have hfac := one_add_min_zero_mul_tau1_pos hμ₀ hΩC_ne hη hlam
  calc η₀ * (1 + min 0 lam * tau1 μ₀ ΩC hΩC η hη) * ‖w‖ ^ 2
      = (1 + min 0 lam * tau1 μ₀ ΩC hΩC η hη) * (η₀ * ‖w‖ ^ 2) := by ring
    _ ≤ (1 + min 0 lam * tau1 μ₀ ΩC hΩC η hη) * ⟪projResistivityOp ΩC η hη.memLp w, w⟫_ℝ :=
        mul_le_mul_of_nonneg_left (le_inner_projResistivityOp_self hη.memLp hη₀ w) hfac.le
    _ ≤ ⟪w, forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam w⟫_ℝ :=
        le_inner_forwardImpedanceOp_self hμ₀.le hη lam w
/-- Coercivity lower bound for the real part of `complexForwardImpedanceOp` when
$\mathrm{Re}(p) > \lambda_1(\eta)$. -/
theorem le_re_inner_complexForwardImpedanceOp_self (hμ₀ : 0 < μ₀)
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (hη : IsAdmissibleResistivity ΩC η) {η₀ : ℝ}
    (hη₀ : ∀ᵐ x ∂volume.restrict (SetLike.coe ΩC), η₀ ≤ η x) {p : ℂ}
    (hp : poleThreshold μ₀ ΩC hΩC η hη < p.re) (z : HLℂ ΩC) :
    η₀ * (1 + min 0 p.re * tau1 μ₀ ΩC hΩC η hη) * ‖z‖ ^ 2 ≤
      (⟪z, complexForwardImpedanceOp μ₀ ΩC hΩC η hη.memLp p z⟫_ℂ).re := by
  rw [re_inner_complexForwardImpedanceOp_eq, WithLp.complexification_norm_sq_eq, mul_add]
  exact add_le_add
    (le_inner_forwardImpedanceOp_norm_sq_real μ₀ ΩC hΩC η hμ₀ hΩC_ne hη hη₀ hp z.ofLp.re)
    (le_inner_forwardImpedanceOp_norm_sq_real μ₀ ΩC hΩC η hμ₀ hΩC_ne hη hη₀ hp z.ofLp.im)
private lemma complexForwardImpedanceOp_ker_and_range (hμ₀ : 0 < μ₀)
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (hη : IsAdmissibleResistivity ΩC η) {p : ℂ}
    (hp : poleThreshold μ₀ ΩC hΩC η hη < p.re) :
    (complexForwardImpedanceOp μ₀ ΩC hΩC η hη.memLp p).ker = ⊥ ∧
      (complexForwardImpedanceOp μ₀ ΩC hΩC η hη.memLp p).range = ⊤ := by
  obtain ⟨η₀, hη₀_pos, hη₀_ae⟩ := (isAdmissibleResistivity_iff.mp hη).2
  exact complex_bijective_of_re_coercive (complexForwardImpedanceOp μ₀ ΩC hΩC η hη.memLp p)
    (mul_pos hη₀_pos (one_add_min_zero_mul_tau1_pos hμ₀ hΩC_ne hη hp))
    (le_re_inner_complexForwardImpedanceOp_self μ₀ ΩC hΩC η hμ₀ hΩC_ne hη hη₀_ae hp)
/-- Trivial kernel of `complexForwardImpedanceOp` for $\mathrm{Re}(p) > \lambda_1(\eta)$. -/
theorem ker_complexForwardImpedanceOp_eq_bot (hμ₀ : 0 < μ₀)
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (hη : IsAdmissibleResistivity ΩC η) {p : ℂ}
    (hp : poleThreshold μ₀ ΩC hΩC η hη < p.re) :
    (complexForwardImpedanceOp μ₀ ΩC hΩC η hη.memLp p).ker = ⊥ :=
  (complexForwardImpedanceOp_ker_and_range μ₀ ΩC hΩC η hμ₀ hΩC_ne hη hp).1
/-- Surjectivity of `complexForwardImpedanceOp` for $\mathrm{Re}(p) > \lambda_1(\eta)$. -/
theorem range_complexForwardImpedanceOp_eq_top (hμ₀ : 0 < μ₀)
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (hη : IsAdmissibleResistivity ΩC η) {p : ℂ}
    (hp : poleThreshold μ₀ ΩC hΩC η hη < p.re) :
    (complexForwardImpedanceOp μ₀ ΩC hΩC η hη.memLp p).range = ⊤ :=
  (complexForwardImpedanceOp_ker_and_range μ₀ ΩC hΩC η hμ₀ hΩC_ne hη hp).2
/-- Complex continuous linear equivalence on $H_L(\Omega_C)_{\mathbb{C}}$ induced by
`complexForwardImpedanceOp` whenever $\mathrm{Re}(p) > \lambda_1(\eta)$. -/
def complexForwardImpedanceEquiv (hμ₀ : 0 < μ₀) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
    (hη : IsAdmissibleResistivity ΩC η) (p : ℂ) (hp : poleThreshold μ₀ ΩC hΩC η hη < p.re) :
    HLℂ ΩC ≃L[ℂ] HLℂ ΩC :=
  ContinuousLinearEquiv.ofBijective (complexForwardImpedanceOp μ₀ ΩC hΩC η hη.memLp p)
    (ker_complexForwardImpedanceOp_eq_bot μ₀ ΩC hΩC η hμ₀ hΩC_ne hη hp)
    (range_complexForwardImpedanceOp_eq_top μ₀ ΩC hΩC η hμ₀ hΩC_ne hη hp)
theorem complexForwardImpedanceEquiv_def (hμ₀ : 0 < μ₀)
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (hη : IsAdmissibleResistivity ΩC η) (p : ℂ)
    (hp : poleThreshold μ₀ ΩC hΩC η hη < p.re) :
    complexForwardImpedanceEquiv μ₀ ΩC hΩC η hμ₀ hΩC_ne hη p hp =
      ContinuousLinearEquiv.ofBijective (complexForwardImpedanceOp μ₀ ΩC hΩC η hη.memLp p)
        (ker_complexForwardImpedanceOp_eq_bot μ₀ ΩC hΩC η hμ₀ hΩC_ne hη hp)
        (range_complexForwardImpedanceOp_eq_top μ₀ ΩC hΩC η hμ₀ hΩC_ne hη hp) := by rfl
@[simp, grind =] theorem complexForwardImpedanceEquiv_apply (hμ₀ : 0 < μ₀)
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (hη : IsAdmissibleResistivity ΩC η) (p : ℂ)
    (hp : poleThreshold μ₀ ΩC hΩC η hη < p.re) (z : HLℂ ΩC) :
    complexForwardImpedanceEquiv μ₀ ΩC hΩC η hμ₀ hΩC_ne hη p hp z =
      complexForwardImpedanceOp μ₀ ΩC hΩC η hη.memLp p z := by rfl
@[grind =] theorem complexForwardImpedanceEquiv_symm_apply_apply (hμ₀ : 0 < μ₀)
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (hη : IsAdmissibleResistivity ΩC η) (p : ℂ)
    (hp : poleThreshold μ₀ ΩC hΩC η hη < p.re) (z : HLℂ ΩC) :
    (complexForwardImpedanceEquiv μ₀ ΩC hΩC η hμ₀ hΩC_ne hη p hp).symm
      (complexForwardImpedanceOp μ₀ ΩC hΩC η hη.memLp p z) = z :=
  (complexForwardImpedanceEquiv μ₀ ΩC hΩC η hμ₀ hΩC_ne hη p hp).symm_apply_apply z
@[grind =] theorem complexForwardImpedanceEquiv_apply_symm_apply (hμ₀ : 0 < μ₀)
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (hη : IsAdmissibleResistivity ΩC η) (p : ℂ)
    (hp : poleThreshold μ₀ ΩC hΩC η hη < p.re) (z : HLℂ ΩC) :
    complexForwardImpedanceOp μ₀ ΩC hΩC η hη.memLp p
      ((complexForwardImpedanceEquiv μ₀ ΩC hΩC η hμ₀ hΩC_ne hη p hp).symm z) = z :=
  (complexForwardImpedanceEquiv μ₀ ΩC hΩC η hμ₀ hΩC_ne hη p hp).apply_symm_apply z
/-- At $p = \lambda \in \mathbb{R}$, the inverse of `complexForwardImpedanceEquiv` equals the
complexification of `(forwardImpedanceEquiv ...).symm`. -/
theorem complexForwardImpedanceEquiv_symm_ofReal_eq (hμ₀ : 0 < μ₀)
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (hη : IsAdmissibleResistivity ΩC η) (lam : ℝ)
    (hlam : poleThreshold μ₀ ΩC hΩC η hη < lam) :
    ((complexForwardImpedanceEquiv μ₀ ΩC hΩC η hμ₀ hΩC_ne hη (lam : ℂ) hlam).symm :
        HLℂ ΩC →L[ℂ] HLℂ ΩC) =
      ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam).symm :
        HL ΩC →L[ℝ] HL ΩC).complexifyL2 := by
  refine (eq_complexifyL2_iff _ _).mpr fun x ↦ ?_
  simp only [← toComplex_apply]
  let eℂ := complexForwardImpedanceEquiv μ₀ ΩC hΩC η hμ₀ hΩC_ne hη (lam : ℂ) hlam
  let eℝ := forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam hlam
  refine eℂ.injective ?_
  calc eℂ ((eℂ.symm : HLℂ ΩC →L[ℂ] HLℂ ΩC) (toComplex x)) = toComplex x := eℂ.apply_symm_apply _
    _ = toComplex (forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam (eℝ.symm x)) :=
        congr_arg toComplex (forwardImpedanceEquiv_apply_symm_apply μ₀ ΩC hΩC hΩC_ne η hη hμ₀
          lam hlam x).symm
    _ = (forwardImpedanceOp μ₀ ΩC hΩC η hη.memLp lam).complexifyL2 (toComplex (eℝ.symm x)) :=
        (complexifyL2_toComplex _ _).symm
    _ = complexForwardImpedanceOp μ₀ ΩC hΩC η hη.memLp (lam : ℂ) (toComplex (eℝ.symm x)) := by
        simp only [complexForwardImpedanceOp_ofReal]
    _ = eℂ (toComplex (eℝ.symm x)) :=
        (complexForwardImpedanceEquiv_apply μ₀ ΩC hΩC η hμ₀ hΩC_ne hη (lam : ℂ) hlam _).symm
end ComplexForwardImpedance

section ComplexTransferOperator
variable (μ₀ : ℝ) (ΩC ΩS : Opens Vec3) (hΩC : IsBounded (SetLike.coe ΩC))
  (hΩS : IsBounded (SetLike.coe ΩS)) (hΩC_ne : (SetLike.coe ΩC).Nonempty)
  (η : Vec3 → ℝ) (hη : IsAdmissibleResistivity ΩC η) (hμ₀ : 0 < μ₀)
local notation "lam1" => poleThreshold μ₀ ΩC hΩC η hη
local notation "cEquiv" => complexForwardImpedanceEquiv μ₀ ΩC hΩC η hμ₀ hΩC_ne hη
local notation "cImp" => complexForwardImpedanceOp μ₀ ΩC hΩC η hη.memLp
local notation "pAcs" => projAcs μ₀ ΩC ΩS hΩC hΩS
local notation "pAsc" => projAsc μ₀ ΩC ΩS hΩC hΩS
local notation "pAcsℂ" => ContinuousLinearMap.complexifyL2 (projAcs μ₀ ΩC ΩS hΩC hΩS)
local notation "pAscℂ" => ContinuousLinearMap.complexifyL2 (projAsc μ₀ ΩC ΩS hΩC hΩS)
/-- Complex MQS transfer operator
$\mathcal{H}_\eta(p) = p\,\mathcal{P}_S\mathcal{A}_{sc} [\mathcal{P}_C(\eta \mathcal{I} +
p\mathcal{A}_{cc})\mathcal{P}_C]^{-1} p\,\mathcal{P}_C\mathcal{A}_{cs}$ on
$H_L(\Omega_S)_{\mathbb{C}}$ for $\mathrm{Re}(p) > \lambda_1(\eta)$. -/
def complexTransferOp (p : ℂ) (hp : lam1 < p.re) : HLℂ ΩS →L[ℂ] HLℂ ΩS :=
  (p • pAscℂ) ∘L ((cEquiv p hp).symm : HLℂ ΩC →L[ℂ] HLℂ ΩC) ∘L (p • pAcsℂ)
theorem complexTransferOp_def (p : ℂ) (hp : lam1 < p.re) :
    complexTransferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ p hp =
      (p • pAscℂ) ∘L ((cEquiv p hp).symm : HLℂ ΩC →L[ℂ] HLℂ ΩC) ∘L (p • pAcsℂ) := by rfl
@[simp, grind =] theorem complexTransferOp_apply (p : ℂ) (hp : lam1 < p.re) (u : HLℂ ΩS) :
    complexTransferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ p hp u =
      p • pAscℂ ((cEquiv p hp).symm (p • pAcsℂ u)) := by rfl
/-- Complex governing input-to-reaction relation satisfied by `complexTransferOp`. -/
theorem complexTransferOp_apply_of_complexForwardImpedanceOp_eq (p : ℂ) (hp : lam1 < p.re)
    {jS : HLℂ ΩS} {j : HLℂ ΩC} (hj : cImp p j = -p • pAcsℂ jS) :
    complexTransferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ p hp jS = -p • pAscℂ j := by
  have hsymm : (cEquiv p hp).symm (p • pAcsℂ jS) = -j :=
    (cEquiv p hp).injective <| by
      simp only [ContinuousLinearEquiv.apply_symm_apply, complexForwardImpedanceEquiv_apply,
        map_neg, hj, neg_smul, neg_neg]
  simp only [complexTransferOp_apply, hsymm, map_neg, smul_neg, neg_smul]
/-- At a real parameter $p = \lambda \in \mathbb{R}$, `complexTransferOp` equals the
complexification of `transferOp`. -/
theorem complexTransferOp_real_eq (lam : ℝ) (hlam : lam1 < lam) :
    complexTransferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ (lam : ℂ) hlam =
      (transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam).complexifyL2 := by
  refine (eq_complexifyL2_iff _ _).mpr fun x ↦ ?_
  simp only [← toComplex_apply]
  have h1 : (lam : ℂ) • pAcsℂ (toComplex x) = toComplex (lam • pAcs x) := by
    simp only [complexifyL2_toComplex, toComplex.map_smul, Complex.coe_smul]
  have hsymm := DFunLike.congr_fun
    (complexForwardImpedanceEquiv_symm_ofReal_eq μ₀ ΩC hΩC η hμ₀ hΩC_ne hη lam hlam)
    (toComplex (lam • pAcs x))
  simp only [ContinuousLinearEquiv.coe_coe] at hsymm
  calc complexTransferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ (lam : ℂ) hlam (toComplex x)
      = (lam : ℂ) • pAscℂ ((cEquiv (lam : ℂ) hlam).symm ((lam : ℂ) • pAcsℂ (toComplex x))) := rfl
    _ = (lam : ℂ) • pAscℂ (toComplex ((forwardImpedanceEquiv μ₀ ΩC hΩC hΩC_ne η hη hμ₀ lam
          hlam).symm (lam • pAcs x))) :=
        congr_arg ((lam : ℂ) • pAscℂ ·) ((congr_arg _ h1).trans (hsymm.trans
          (complexifyL2_toComplex _ _)))
    _ = toComplex (transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam x) := by
        simp only [complexifyL2_toComplex, toComplex.map_smul, Complex.coe_smul, transferOp_apply]
/-- On embedded real coil currents `toComplexHL ΩS jS`, `complexTransferOp` at $p = \lambda$
recovers `toComplexHL ΩS (transferOp ... lam hlam jS)`. -/
theorem complexTransferOp_ofReal (lam : ℝ) (hlam : lam1 < lam) (jS : HL ΩS) :
    complexTransferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ (lam : ℂ) hlam (toComplexHL ΩS jS) =
      toComplexHL ΩS (transferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ lam hlam jS) := by
  simp only [complexTransferOp_real_eq, toComplexHL_apply, complexifyL2_toComplex]
/-- At $p = 0$, the complex transfer operator vanishes identically. -/
@[simp] theorem complexTransferOp_zero (hp : lam1 < (0 : ℂ).re) :
    complexTransferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ 0 hp = 0 :=
  ContinuousLinearMap.ext fun _ ↦ by simp only [complexTransferOp_apply, zero_smul, zero_apply]
end ComplexTransferOperator

section LaplaceWeakMQS
variable (μ₀ : ℝ) (ΩC ΩS : Opens Vec3) (hΩC : IsBounded (SetLike.coe ΩC))
  (hΩS : IsBounded (SetLike.coe ΩS)) (η : Vec3 → ℝ)
local notation "ExpInt(" u ", " p ")" =>
  IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) • toComplex (u t)) (Ioi (0 : ℝ))
local notation "pAcs" => projAcs μ₀ ΩC ΩS hΩC hΩS
local notation "pAsc" => projAsc μ₀ ΩC ΩS hΩC hΩS
local notation "pAcc" => projAcc μ₀ ΩC hΩC
local notation "AcsOp" => Acs μ₀ ΩC ΩS hΩC hΩS
local notation "AscOp" => Asc μ₀ ΩC ΩS hΩC hΩS
local notation "AccOp" => Acc μ₀ ΩC hΩC
local notation "pAcsℂ" => ContinuousLinearMap.complexifyL2 (projAcs μ₀ ΩC ΩS hΩC hΩS)
local notation "pAscℂ" => ContinuousLinearMap.complexifyL2 (projAsc μ₀ ΩC ΩS hΩC hΩS)
local notation "pAccℂ" => ContinuousLinearMap.complexifyL2 (projAcc μ₀ ΩC hΩC)
local notation "Acsℂ" => ContinuousLinearMap.complexifyL2 (Acs μ₀ ΩC ΩS hΩC hΩS)
local notation "Ascℂ" => ContinuousLinearMap.complexifyL2 (Asc μ₀ ΩC ΩS hΩC hΩS)
local notation "Accℂ" => ContinuousLinearMap.complexifyL2 (Acc μ₀ ΩC hΩC)
private lemma inner_complexifyL2_projHL_right {Ω : Opens Vec3} (w : HLℂ Ω) (y : L2Vec3ℂ Ω) :
    ⟪w, (projHL Ω).complexifyL2 y⟫_ℂ = ⟪(inclHL Ω).complexifyL2 w, y⟫_ℂ := by
  apply Complex.ext <;> simp only [WithLp.complexification_re_inner,
    WithLp.complexification_im_inner, ofLp_complexifyL2_apply, complexify_apply_re,
    complexify_apply_im, inner_projHL_right, inclHL_apply]
private lemma complexifyL2_projResistivityOp_comp
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) {z : HLℂ ΩC} :
    (projResistivityOp ΩC η hη).complexifyL2 z =
      (projHL ΩC).complexifyL2 ((mulResistivity ΩC η hη).complexifyL2
        ((inclHL ΩC).complexifyL2 z)) := by
  apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext <;> simp
private lemma complexifyL2_projAcc_comp {z : HLℂ ΩC} :
    pAccℂ z = (projHL ΩC).complexifyL2 (Accℂ z) := by
  apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext <;> simp
private lemma complexifyL2_projAcs_comp {z : HLℂ ΩS} :
    pAcsℂ z = (projHL ΩC).complexifyL2 (Acsℂ z) := by
  apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext <;> simp
private lemma complexifyL2_projAsc_comp {z : HLℂ ΩC} :
    pAscℂ z = (projHL ΩS).complexifyL2 (Ascℂ z) := by
  apply WithLp.ofLp_injective 2; apply TauCeti.Complexification.ext <;> simp
/-- Full initial-value Laplace-domain projected governing equation for a weak MQS solution on
all $(0, T)$ with right-hand initial limits $\mathbf{J}(0^+) = \mathbf{J}_0$ and
$\mathbf{J}_S(0^+) = \mathbf{J}_{S,0}$. -/
theorem bochnerLaplaceReal_weakMQSSolution_proj_eq
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) {J : ℝ → HL ΩC}
    {dtAccJ : ℝ → L2Vec3 ΩC} {JS dtJS : ℝ → HL ΩS} {J₀ : HL ΩC} {JS₀ : HL ΩS} {p : ℂ}
    (hJ : ∀ T > 0, IsWeakMQSSolution μ₀ ΩC hΩC η hη T J dtAccJ (fun t ↦ AcsOp (dtJS t)))
    (hJS_deriv : ∀ T > 0, HasWeakTimeDerivOn T JS dtJS) (hJ_int : ExpInt(J, p))
    (hdtAccJ_int : ExpInt(dtAccJ, p)) (hJS_int : ExpInt(JS, p)) (hdtJS_int : ExpInt(dtJS, p))
    (hJ₀ : Tendsto J (𝓝[Ioi (0 : ℝ)] 0) (𝓝 J₀))
    (hJS₀ : Tendsto JS (𝓝[Ioi (0 : ℝ)] 0) (𝓝 JS₀)) :
    complexForwardImpedanceOp μ₀ ΩC hΩC η hη p (bochnerLaplaceReal J p) =
      -p • pAcsℂ (bochnerLaplaceReal JS p) + toComplexHL ΩC (pAcc J₀ + pAcs JS₀) := by
  have hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      projResistivityOp ΩC η hη (J t) + projHL ΩC (dtAccJ t) = -pAcs (dtJS t) := by
    rw [Ioi_zero_eq_iUnion_Ioo, ae_restrict_iUnion_iff]; intro n
    filter_upwards [((isWeakMQSSolution_iff_proj μ₀ ΩC hΩC η hη ((n : ℝ) + 1) J dtAccJ _).mp
      (hJ ((n : ℝ) + 1) (by positivity))).2.2] with t ht
    exact ht.trans (congr_arg (-·) (projAcs_apply μ₀ ΩC ΩS hΩC hΩS (dtJS t)).symm)
  have hAccJ_int := integrableOn_complexifyL2_comp AccOp hJ_int
  have hlap_eq : bochnerLaplaceReal
      (fun t ↦ projResistivityOp ΩC η hη (J t) + projHL ΩC (dtAccJ t)) p =
      bochnerLaplaceReal (fun t ↦ -pAcs (dtJS t)) p :=
    integral_congr_ae (hae.mono fun t ht ↦
      congr_arg (fun z ↦ Complex.exp (-p * (t : ℂ)) •
        WithLp.toLp 2 (TauCeti.Complexification.ofReal z)) ht)
  have hlap_lhs : bochnerLaplaceReal
      (fun t ↦ projResistivityOp ΩC η hη (J t) + projHL ΩC (dtAccJ t)) p =
      (projResistivityOp ΩC η hη).complexifyL2 (bochnerLaplaceReal J p) +
        (projHL ΩC).complexifyL2 (bochnerLaplaceReal dtAccJ p) :=
    (bochnerLaplaceReal_add (integrableOn_complexifyL2_comp (projResistivityOp ΩC η hη) hJ_int)
      (integrableOn_complexifyL2_comp (projHL ΩC) hdtAccJ_int)).trans
      (congr_arg₂ (· + ·) (complexifyL2_bochnerLaplaceReal (projResistivityOp ΩC η hη) hJ_int).symm
        (complexifyL2_bochnerLaplaceReal (projHL ΩC) hdtAccJ_int).symm)
  have hlap_eq2 := hlap_lhs.symm.trans (hlap_eq.trans ((bochnerLaplaceReal_neg (fun t ↦
    pAcs (dtJS t)) p).trans (congr_arg (-·) (complexifyL2_bochnerLaplaceReal pAcs hdtJS_int).symm)))
  have hibp_AccJ' := (bochnerLaplaceReal_weakTimeDeriv_eq
    (fun T hT ↦ ((isWeakMQSSolution_iff μ₀ ΩC hΩC η hη T J dtAccJ _).mp (hJ T hT)).2.1)
    hAccJ_int hdtAccJ_int ((AccOp).continuous.continuousAt.tendsto.comp hJ₀)).trans
    (congr_arg (fun z ↦ p • z - toComplex (AccOp J₀))
      (complexifyL2_bochnerLaplaceReal AccOp hJ_int).symm)
  have hproj_AccJ : (projHL ΩC).complexifyL2 (bochnerLaplaceReal dtAccJ p) =
      p • pAccℂ (bochnerLaplaceReal J p) - toComplexHL ΩC (pAcc J₀) := by
    simp only [hibp_AccJ', map_sub, map_smul, complexifyL2_toComplex, toComplexHL_apply,
      ← projAcc_apply μ₀ ΩC hΩC J₀, complexifyL2_projAcc_comp]
  have hproj_JS : pAcsℂ (bochnerLaplaceReal dtJS p) =
      p • pAcsℂ (bochnerLaplaceReal JS p) - toComplexHL ΩC (pAcs JS₀) := by
    simp only [bochnerLaplaceReal_weakTimeDeriv_eq hJS_deriv hJS_int hdtJS_int hJS₀,
      map_sub, map_smul, complexifyL2_toComplex, toComplexHL_apply]
  have hres := add_sub_eq_neg_sub_cancel
    ((projResistivityOp ΩC η hη).complexifyL2 (bochnerLaplaceReal J p))
    (p • pAccℂ (bochnerLaplaceReal J p)) (toComplexHL ΩC (pAcc J₀))
    (p • pAcsℂ (bochnerLaplaceReal JS p)) (toComplexHL ΩC (pAcs JS₀))
    ((congr_arg ((projResistivityOp ΩC η hη).complexifyL2 (bochnerLaplaceReal J p) + ·)
      hproj_AccJ.symm).trans (hlap_eq2.trans (congr_arg (-·) hproj_JS)))
  calc complexForwardImpedanceOp μ₀ ΩC hΩC η hη p (bochnerLaplaceReal J p)
      = (projResistivityOp ΩC η hη).complexifyL2 (bochnerLaplaceReal J p) +
          p • pAccℂ (bochnerLaplaceReal J p) :=
        complexForwardImpedanceOp_apply μ₀ ΩC hΩC η hη p (bochnerLaplaceReal J p)
    _ = -(p • pAcsℂ (bochnerLaplaceReal JS p)) +
          (toComplexHL ΩC (pAcc J₀) + toComplexHL ΩC (pAcs JS₀)) := hres
    _ = -p • pAcsℂ (bochnerLaplaceReal JS p) + toComplexHL ΩC (pAcc J₀ + pAcs JS₀) := by
        simp only [neg_smul, toComplexHL_apply, toComplex.map_add]
/-- Causal Laplace-domain projected governing equation ($\mathbf{J}(0^+) = 0$,
$\mathbf{J}_S(0^+) = 0$). -/
theorem bochnerLaplaceReal_weakMQSSolution_causal_eq
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) {J : ℝ → HL ΩC} {dtAccJ : ℝ → L2Vec3 ΩC}
    {JS dtJS : ℝ → HL ΩS} {p : ℂ}
    (hJ : ∀ T > 0, IsWeakMQSSolution μ₀ ΩC hΩC η hη T J dtAccJ (fun t ↦ AcsOp (dtJS t)))
    (hJS_deriv : ∀ T > 0, HasWeakTimeDerivOn T JS dtJS) (hJ_int : ExpInt(J, p))
    (hdtAccJ_int : ExpInt(dtAccJ, p)) (hJS_int : ExpInt(JS, p)) (hdtJS_int : ExpInt(dtJS, p))
    (hJ₀ : Tendsto J (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0))
    (hJS₀ : Tendsto JS (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0)) :
    complexForwardImpedanceOp μ₀ ΩC hΩC η hη p (bochnerLaplaceReal J p) =
      -p • pAcsℂ (bochnerLaplaceReal JS p) := by
  simpa only [map_zero, add_zero] using
    bochnerLaplaceReal_weakMQSSolution_proj_eq μ₀ ΩC ΩS hΩC hΩS η hη hJ hJS_deriv
      hJ_int hdtAccJ_int hJS_int hdtJS_int hJ₀ hJS₀
/-- Projected variational Laplace-domain MQS formulation on $H_L(\Omega_C)_{\mathbb{C}}$
(causal case). -/
theorem bochnerLaplaceReal_weakMQSSolution_variational_proj
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) {J : ℝ → HL ΩC} {dtAccJ : ℝ → L2Vec3 ΩC}
    {JS dtJS : ℝ → HL ΩS} {p : ℂ}
    (hJ : ∀ T > 0, IsWeakMQSSolution μ₀ ΩC hΩC η hη T J dtAccJ (fun t ↦ AcsOp (dtJS t)))
    (hJS_deriv : ∀ T > 0, HasWeakTimeDerivOn T JS dtJS) (hJ_int : ExpInt(J, p))
    (hdtAccJ_int : ExpInt(dtAccJ, p)) (hJS_int : ExpInt(JS, p)) (hdtJS_int : ExpInt(dtJS, p))
    (hJ₀ : Tendsto J (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0))
    (hJS₀ : Tendsto JS (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0)) (wc : HLℂ ΩC) :
    ⟪wc, complexForwardImpedanceOp μ₀ ΩC hΩC η hη p (bochnerLaplaceReal J p)⟫_ℂ =
      -p * ⟪wc, pAcsℂ (bochnerLaplaceReal JS p)⟫_ℂ :=
  (congr_arg (⟪wc, ·⟫_ℂ) (bochnerLaplaceReal_weakMQSSolution_causal_eq μ₀ ΩC ΩS hΩC hΩS η hη hJ
    hJS_deriv hJ_int hdtAccJ_int hJS_int hdtJS_int hJ₀ hJS₀)).trans (inner_smul_right wc _ (-p))
/-- Ambient $L^2(\Omega_C)_{\mathbb{C}}$ variational Laplace-domain MQS formulation
with consistent test space $H_L(\Omega_C)_{\mathbb{C}}$ (causal case). -/
theorem bochnerLaplaceReal_weakMQSSolution_variational
    (hη : MemLp η ⊤ (volume.restrict (SetLike.coe ΩC))) {J : ℝ → HL ΩC} {dtAccJ : ℝ → L2Vec3 ΩC}
    {JS dtJS : ℝ → HL ΩS} {p : ℂ}
    (hJ : ∀ T > 0, IsWeakMQSSolution μ₀ ΩC hΩC η hη T J dtAccJ (fun t ↦ AcsOp (dtJS t)))
    (hJS_deriv : ∀ T > 0, HasWeakTimeDerivOn T JS dtJS) (hJ_int : ExpInt(J, p))
    (hdtAccJ_int : ExpInt(dtAccJ, p)) (hJS_int : ExpInt(JS, p)) (hdtJS_int : ExpInt(dtJS, p))
    (hJ₀ : Tendsto J (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0))
    (hJS₀ : Tendsto JS (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0)) (wc : HLℂ ΩC) :
    ⟪(inclHL ΩC).complexifyL2 wc,
        (mulResistivity ΩC η hη).complexifyL2 ((inclHL ΩC).complexifyL2 (bochnerLaplaceReal J p)) +
          p • Accℂ (bochnerLaplaceReal J p)⟫_ℂ =
      -p * ⟪(inclHL ΩC).complexifyL2 wc, Acsℂ (bochnerLaplaceReal JS p)⟫_ℂ := by
  have hlhs : ⟪wc, complexForwardImpedanceOp μ₀ ΩC hΩC η hη p (bochnerLaplaceReal J p)⟫_ℂ =
      ⟪(inclHL ΩC).complexifyL2 wc,
        (mulResistivity ΩC η hη).complexifyL2 ((inclHL ΩC).complexifyL2 (bochnerLaplaceReal J p)) +
          p • Accℂ (bochnerLaplaceReal J p)⟫_ℂ := by
    simp only [complexForwardImpedanceOp_apply, inner_add_right (𝕜 := ℂ),
      inner_smul_right (𝕜 := ℂ), complexifyL2_projResistivityOp_comp ΩC η hη,
      inner_complexifyL2_projHL_right, complexifyL2_projAcc_comp]
  have hrhs : ⟪wc, pAcsℂ (bochnerLaplaceReal JS p)⟫_ℂ =
      ⟪(inclHL ΩC).complexifyL2 wc, Acsℂ (bochnerLaplaceReal JS p)⟫_ℂ := by
    simp only [complexifyL2_projAcs_comp, inner_complexifyL2_projHL_right]
  exact hlhs.symm.trans ((bochnerLaplaceReal_weakMQSSolution_variational_proj μ₀ ΩC ΩS hΩC hΩS η hη
    hJ hJS_deriv hJ_int hdtAccJ_int hJS_int hdtJS_int hJ₀ hJS₀ wc).trans (congr_arg (-p * ·) hrhs))
/-- Laplace transform of the reaction vector potential
$\mathcal{L}[\mathbf{A}_R](p) = \mathcal{A}_{sc}[\mathcal{L}[\mathbf{J}](p)]$. -/
theorem bochnerLaplaceReal_reactionVectorPotential_eq (J : ℝ → HL ΩC) {p : ℂ}
    (hJ_int : ExpInt(J, p)) :
    bochnerLaplaceReal (reactionVectorPotential μ₀ ΩC ΩS hΩC hΩS J) p =
      Ascℂ (bochnerLaplaceReal J p) :=
  (congr_arg (bochnerLaplaceReal · p) (reactionVectorPotential_def μ₀ ΩC ΩS hΩC hΩS J)).trans
    (complexifyL2_bochnerLaplaceReal AscOp hJ_int).symm
/-- Projected Laplace-domain reaction vector potential identity. -/
theorem bochnerLaplaceReal_reactionVectorPotential_proj_eq (J : ℝ → HL ΩC) {p : ℂ}
    (hJ_int : ExpInt(J, p)) :
    (projHL ΩS).complexifyL2 (bochnerLaplaceReal (reactionVectorPotential μ₀ ΩC ΩS hΩC hΩS J) p) =
      pAscℂ (bochnerLaplaceReal J p) := by
  simp only [bochnerLaplaceReal_reactionVectorPotential_eq μ₀ ΩC ΩS hΩC hΩS J hJ_int,
    complexifyL2_projAsc_comp]
/-- Variational Laplace-domain pairing for the reaction vector potential on $H_L(\Omega_S)$. -/
theorem bochnerLaplaceReal_reactionVectorPotential_variational (J : ℝ → HL ΩC) {p : ℂ}
    (hJ_int : ExpInt(J, p)) (ws : HLℂ ΩS) :
    ⟪(inclHL ΩS).complexifyL2 ws,
        bochnerLaplaceReal (reactionVectorPotential μ₀ ΩC ΩS hΩC hΩS J) p⟫_ℂ =
      ⟪(inclHL ΩS).complexifyL2 ws, Ascℂ (bochnerLaplaceReal J p)⟫_ℂ :=
  congr_arg (⟪(inclHL ΩS).complexifyL2 ws, ·⟫_ℂ)
    (bochnerLaplaceReal_reactionVectorPotential_eq μ₀ ΩC ΩS hΩC hΩS J hJ_int)
/-- Initial-value Laplace-domain projection identity for the reaction electric field
$\mathbf{E}_R = -\partial_t\mathbf{A}_R - \nabla\varphi_R$. -/
theorem bochnerLaplaceReal_reactionElectricField_proj_eq {J : ℝ → HL ΩC} {dtAR : ℝ → L2Vec3 ΩS}
    {φR : ℝ → TauCeti.W1p volume ΩS 2} {J₀ : HL ΩC} {p : ℂ}
    (hAR_deriv : ∀ T > 0, HasWeakTimeDerivOn T (reactionVectorPotential μ₀ ΩC ΩS hΩC hΩS J) dtAR)
    (hJ_int : ExpInt(J, p)) (hdtAR_int : ExpInt(dtAR, p))
    (hgrad_int : ExpInt(fun t ↦ TauCeti.W1p.gradient (φR t), p))
    (hJ₀ : Tendsto J (𝓝[Ioi (0 : ℝ)] 0) (𝓝 J₀)) :
    (projHL ΩS).complexifyL2 (bochnerLaplaceReal (reactionElectricField ΩS dtAR φR) p) =
      -p • pAscℂ (bochnerLaplaceReal J p) + toComplexHL ΩS (pAsc J₀) := by
  have hAR_lim : Tendsto (reactionVectorPotential μ₀ ΩC ΩS hΩC hΩS J) (𝓝[Ioi (0 : ℝ)] 0)
      (𝓝 (AscOp J₀)) :=
    ((AscOp).continuous.continuousAt.tendsto.comp hJ₀).congr
      fun t ↦ (reactionVectorPotential_apply μ₀ ΩC ΩS hΩC hΩS J t).symm
  have hAR_int : ExpInt(reactionVectorPotential μ₀ ΩC ΩS hΩC hΩS J, p) := by
    simpa only [reactionVectorPotential_apply] using integrableOn_complexifyL2_comp AscOp hJ_int
  have hgrad0 : (projHL ΩS).complexifyL2
      (bochnerLaplaceReal (fun t ↦ TauCeti.W1p.gradient (φR t)) p) = 0 :=
    (complexifyL2_bochnerLaplaceReal (projHL ΩS) hgrad_int).trans (by
      simp only [bochnerLaplaceReal_def, projHL_gradient_eq_zero, ← toComplex_apply,
        toComplex.map_zero, smul_zero, integral_zero])
  have hibp := (bochnerLaplaceReal_weakTimeDeriv_eq hAR_deriv hAR_int hdtAR_int hAR_lim).trans
    (congr_arg (fun z ↦ p • z - toComplex (AscOp J₀))
      (bochnerLaplaceReal_reactionVectorPotential_eq μ₀ ΩC ΩS hΩC hΩS J hJ_int))
  have hsplit : bochnerLaplaceReal (reactionElectricField ΩS dtAR φR) p =
      -bochnerLaplaceReal dtAR p -
        bochnerLaplaceReal (fun t ↦ TauCeti.W1p.gradient (φR t)) p :=
    (congr_arg (bochnerLaplaceReal · p) (reactionElectricField_def ΩS dtAR φR)).trans
      ((bochnerLaplaceReal_sub (integrableOn_neg_toComplex hdtAR_int) hgrad_int).trans
        (congr_arg (· - bochnerLaplaceReal (fun t ↦ TauCeti.W1p.gradient (φR t)) p)
          (bochnerLaplaceReal_neg dtAR p)))
  calc (projHL ΩS).complexifyL2 (bochnerLaplaceReal (reactionElectricField ΩS dtAR φR) p)
      = -((projHL ΩS).complexifyL2 (bochnerLaplaceReal dtAR p)) -
          (projHL ΩS).complexifyL2
            (bochnerLaplaceReal (fun t ↦ TauCeti.W1p.gradient (φR t)) p) := by
        simp only [hsplit, map_sub, map_neg]
    _ = -((projHL ΩS).complexifyL2 (p • Ascℂ (bochnerLaplaceReal J p) - toComplex (AscOp J₀))) := by
        simp only [hgrad0, sub_zero, hibp]
    _ = -p • pAscℂ (bochnerLaplaceReal J p) + toComplexHL ΩS (pAsc J₀) := by
        simp only [map_sub, map_smul, complexifyL2_toComplex, toComplexHL_apply,
          ← projAsc_apply μ₀ ΩC ΩS hΩC hΩS J₀, ← complexifyL2_projAsc_comp, neg_sub]
        simp only [sub_eq_add_neg, neg_smul]; exact add_comm _ _
/-- Causal Laplace-domain projection identity for the reaction electric field ($\mathbf{J}(0^+) =
0$). -/
theorem bochnerLaplaceReal_reactionElectricField_causal_proj_eq {J : ℝ → HL ΩC}
    {dtAR : ℝ → L2Vec3 ΩS} {φR : ℝ → TauCeti.W1p volume ΩS 2} {p : ℂ}
    (hAR_deriv : ∀ T > 0, HasWeakTimeDerivOn T (reactionVectorPotential μ₀ ΩC ΩS hΩC hΩS J) dtAR)
    (hJ_int : ExpInt(J, p)) (hdtAR_int : ExpInt(dtAR, p))
    (hgrad_int : ExpInt(fun t ↦ TauCeti.W1p.gradient (φR t), p))
    (hJ₀ : Tendsto J (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0)) :
    (projHL ΩS).complexifyL2 (bochnerLaplaceReal (reactionElectricField ΩS dtAR φR) p) =
      -p • pAscℂ (bochnerLaplaceReal J p) := by
  simpa only [map_zero, add_zero] using
    bochnerLaplaceReal_reactionElectricField_proj_eq μ₀ ΩC ΩS hΩC hΩS hAR_deriv hJ_int hdtAR_int
      hgrad_int hJ₀
/-- Variational Laplace-domain pairing for the causal reaction electric field on
$H_L(\Omega_S)_{\mathbb{C}}$. -/
theorem bochnerLaplaceReal_reactionElectricField_causal_variational {J : ℝ → HL ΩC}
    {dtAR : ℝ → L2Vec3 ΩS} {φR : ℝ → TauCeti.W1p volume ΩS 2} {p : ℂ}
    (hAR_deriv : ∀ T > 0, HasWeakTimeDerivOn T (reactionVectorPotential μ₀ ΩC ΩS hΩC hΩS J) dtAR)
    (hJ_int : ExpInt(J, p)) (hdtAR_int : ExpInt(dtAR, p))
    (hgrad_int : ExpInt(fun t ↦ TauCeti.W1p.gradient (φR t), p))
    (hJ₀ : Tendsto J (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0)) (ws : HLℂ ΩS) :
    ⟪(inclHL ΩS).complexifyL2 ws,
        bochnerLaplaceReal (reactionElectricField ΩS dtAR φR) p⟫_ℂ =
      -p * ⟪(inclHL ΩS).complexifyL2 ws, Ascℂ (bochnerLaplaceReal J p)⟫_ℂ := by
  calc ⟪(inclHL ΩS).complexifyL2 ws, bochnerLaplaceReal (reactionElectricField ΩS dtAR φR) p⟫_ℂ
      = ⟪ws, (projHL ΩS).complexifyL2
          (bochnerLaplaceReal (reactionElectricField ΩS dtAR φR) p)⟫_ℂ :=
        (inner_complexifyL2_projHL_right ws _).symm
    _ = ⟪ws, -p • pAscℂ (bochnerLaplaceReal J p)⟫_ℂ := congr_arg (⟪ws, ·⟫_ℂ)
        (bochnerLaplaceReal_reactionElectricField_causal_proj_eq μ₀ ΩC ΩS hΩC hΩS hAR_deriv hJ_int
          hdtAR_int hgrad_int hJ₀)
    _ = -p * ⟪ws, (projHL ΩS).complexifyL2 (Ascℂ (bochnerLaplaceReal J p))⟫_ℂ :=
        (inner_smul_right ws _ (-p)).trans
          (congr_arg (-p * ⟪ws, ·⟫_ℂ) (complexifyL2_projAsc_comp μ₀ ΩC ΩS hΩC hΩS))
    _ = -p * ⟪(inclHL ΩS).complexifyL2 ws, Ascℂ (bochnerLaplaceReal J p)⟫_ℂ :=
        congr_arg (-p * ·) (inner_complexifyL2_projHL_right ws _)
/-- Identification of the Laplace-transformed projected reaction electric field with
$\mathcal{H}_\eta(p)\,\mathcal{L}[\mathbf{J}_S](p)$ for causal weak MQS solutions and
$\mathrm{Re}(p) > \lambda_1(\eta)$. -/
theorem projHL_bochnerLaplaceReal_reactionElectricField_eq_complexTransferOp
    (hΩC_ne : (SetLike.coe ΩC).Nonempty) (hη : IsAdmissibleResistivity ΩC η) (hμ₀ : 0 < μ₀)
    {J : ℝ → HL ΩC} {dtAccJ : ℝ → L2Vec3 ΩC} {JS dtJS : ℝ → HL ΩS}
    {dtAR : ℝ → L2Vec3 ΩS} {φR : ℝ → TauCeti.W1p volume ΩS 2} {p : ℂ}
    (hp : poleThreshold μ₀ ΩC hΩC η hη < p.re)
    (hJ : ∀ T > 0, IsWeakMQSSolution μ₀ ΩC hΩC η hη.memLp T J dtAccJ (fun t ↦ AcsOp (dtJS t)))
    (hJS_deriv : ∀ T > 0, HasWeakTimeDerivOn T JS dtJS)
    (hAR_deriv : ∀ T > 0, HasWeakTimeDerivOn T (reactionVectorPotential μ₀ ΩC ΩS hΩC hΩS J) dtAR)
    (hJ_int : ExpInt(J, p)) (hdtAccJ_int : ExpInt(dtAccJ, p)) (hJS_int : ExpInt(JS, p))
    (hdtJS_int : ExpInt(dtJS, p)) (hdtAR_int : ExpInt(dtAR, p))
    (hgrad_int : ExpInt(fun t ↦ TauCeti.W1p.gradient (φR t), p))
    (hJ₀ : Tendsto J (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0))
    (hJS₀ : Tendsto JS (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0)) :
    (projHL ΩS).complexifyL2 (bochnerLaplaceReal (reactionElectricField ΩS dtAR φR) p) =
      complexTransferOp μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ p hp (bochnerLaplaceReal JS p) :=
  (bochnerLaplaceReal_reactionElectricField_causal_proj_eq μ₀ ΩC ΩS hΩC hΩS hAR_deriv hJ_int
      hdtAR_int hgrad_int hJ₀).trans
    (complexTransferOp_apply_of_complexForwardImpedanceOp_eq μ₀ ΩC ΩS hΩC hΩS hΩC_ne η hη hμ₀ p
      hp (bochnerLaplaceReal_weakMQSSolution_causal_eq μ₀ ΩC ΩS hΩC hΩS η hη.memLp hJ hJS_deriv
        hJ_int hdtAccJ_int hJS_int hdtJS_int hJ₀ hJS₀)).symm
end LaplaceWeakMQS

end Papers.arxiv_2505_08959

end
