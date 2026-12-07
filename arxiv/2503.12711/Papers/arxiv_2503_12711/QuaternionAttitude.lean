module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Kraisler, Mehran Mesbahi, Behcet
   Acikmese, "Intrinsic Successive Convexification: Trajectory Optimization on Smooth
   Manifolds", arXiv:2503.12711, https://arxiv.org/abs/2503.12711. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Quaternion
public import Papers.arxiv_2503_12711.QuaternionLieGroup

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Constrained Attitude Guidance on Unit Quaternions via iSCvx

This module formalizes Section V-A of Spencer Kraisler, Mehran Mesbahi, and Behcet Açikmese,
*Intrinsic Successive Convexification: Trajectory Optimization on Smooth Manifolds*
(`arXiv:2503.12711v1`):

* Exact penalty `quatPenalty` (Eq. (11)), discrete attitude kinematics `attDynamics`, keep-out cone
  constraint `attKeepOut`, and exact differentials `attLinDynState`, `attLinDynControl`,
  `attLinConState`, `attCurvatureOp` (proved equal to the differential of `quatInvRetract`).
* Squared geodesic distance stage/terminal costs `attStageCost`, `attTerminalCost`, Riemannian
  gradient `attRiemannianGrad` (proved via `hasDerivAt_attTerminalCost`), and repaired symmetric
  Riemannian Hessian `attRiemannianHess` (including the tangential connection term omitted in
  `root.tex:511`, proved via `attRiemannianHess_symmetric` and
  `secondDeriv_attTerminalCost_quatRetract`).
* Concrete intended-domain non-vacuity witness `attitude_guidance_concrete_nonvacuity`.
-/

open scoped InnerProductSpace Quaternion Topology

namespace Papers.arxiv_2503_12711

public section
noncomputable section

section AttitudeGuidance

/-- Exact penalty function on unit quaternions (`eq:quat-penalty`):
`P(v, s') = ‖q⁻¹ * v‖₁ + max(0, s')`. -/
def quatPenalty (q : UnitQuaternion) (v : ℍ) (s' : ℝ) : ℝ :=
  (∑ i : Fin 3, |quatVec ((q : ℍ)⁻¹ * v) i|) + max 0 s'

lemma quatPenalty_def (q : UnitQuaternion) (v : ℍ) (s' : ℝ) :
    quatPenalty q v s' = (∑ i : Fin 3, |quatVec ((q : ℍ)⁻¹ * v) i|) + max 0 s' := by
  rfl

theorem quatPenalty_nonneg (q : UnitQuaternion) (v : ℍ) (s' : ℝ) :
    0 ≤ quatPenalty q v s' := by
  unfold quatPenalty
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (le_max_left 0 s')

/-- Discretized attitude kinematic step `q_{i+1} = f(q_i, ω_i) := q_i * exp(τ ω_i)`
(Section V-A). -/
def attDynamics (τ : ℝ) (p : UnitQuaternion × EuclideanSpace ℝ (Fin 3)) : UnitQuaternion :=
  quatRetract p.1 (τ • p.2)

lemma attDynamics_def (τ : ℝ) (p : UnitQuaternion × EuclideanSpace ℝ (Fin 3)) :
    attDynamics τ p = quatRetract p.1 (τ • p.2) := by
  rfl

/-- Keep-out zone constraint function `s(q) = t_oᵀ (q * y_b * q⁻¹) - cos(θ_max)` (Section V-A). -/
def attKeepOut (t_o y_b : EuclideanSpace ℝ (Fin 3)) (θ_max : ℝ) (q : UnitQuaternion) : ℝ :=
  ⟪pureQuat t_o, quatRotate (pureQuat y_b) (q : ℍ)⟫_ℝ - Real.cos θ_max

lemma attKeepOut_def (t_o y_b : EuclideanSpace ℝ (Fin 3)) (θ_max : ℝ) (q : UnitQuaternion) :
    attKeepOut t_o y_b θ_max q =
      ⟪pureQuat t_o, quatRotate (pureQuat y_b) (q : ℍ)⟫_ℝ - Real.cos θ_max := by
  rfl

/-- State differential of the attitude kinematics (`A_i^k(η_i) = η_i * exp(τ ω_i^k)`,
Section V-A). -/
def attLinDynState (τ : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) (η : ℍ) : ℍ :=
  η * quatExp (τ • ω)

lemma attLinDynState_def (τ : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) (η : ℍ) :
    attLinDynState τ ω η = η * quatExp (τ • ω) := by
  rfl

/-- Control differential of the attitude kinematics
(`B_i^k(ξ_i) = τ q_i^k * d exp_{τ ω_i^k}(ξ_i)`, Section V-A). -/
def attLinDynControl (τ : ℝ) (q : UnitQuaternion)
    (ω ξ : EuclideanSpace ℝ (Fin 3)) : ℍ :=
  τ • ((q : ℍ) * fderiv ℝ quatExp (τ • ω) ξ)

lemma attLinDynControl_def (τ : ℝ) (q : UnitQuaternion)
    (ω ξ : EuclideanSpace ℝ (Fin 3)) :
    attLinDynControl τ q ω ξ = τ • ((q : ℍ) * fderiv ℝ quatExp (τ • ω) ξ) := by
  rfl

/-- State differential of the keep-out constraint
(`S_i^k(η_i) = t_oᵀ (q_i^k * [(q_i^k)⁻¹ * η_i, y_b] * (q_i^k)⁻¹)`, Section V-A). -/
def attLinConState (t_o y_b : EuclideanSpace ℝ (Fin 3)) (q : UnitQuaternion) (η : ℍ) : ℝ :=
  ⟪pureQuat t_o, (q : ℍ) * quatCommutator ((q : ℍ)⁻¹ * η) (pureQuat y_b) * (q : ℍ)⁻¹⟫_ℝ

lemma attLinConState_def (t_o y_b : EuclideanSpace ℝ (Fin 3)) (q : UnitQuaternion) (η : ℍ) :
    attLinConState t_o y_b q η =
      ⟪pureQuat t_o, (q : ℍ) * quatCommutator ((q : ℍ)⁻¹ * η) (pureQuat y_b) * (q : ℍ)⁻¹⟫_ℝ := by
  rfl

/-- Curvature operator for the unit quaternion retraction
(`D_i^k(v) = q_{i+1}^k * d log_{(q_{i+1}^k)⁻¹ * z_i^k}((q_{i+1}^k)⁻¹ * v)`, Section V-A),
with the manifold differential `Proj_{T_{q_next} Q}(v)` at `z = q_next`. -/
def attCurvatureOp (q_next z : UnitQuaternion) (v : ℍ) : ℍ :=
  @ite ℍ (z = q_next) (Classical.propDecidable _)
    (quatTangentProj q_next v)
    ((q_next : ℍ) * pureQuat (fderiv ℝ quatLog ((q_next : ℍ)⁻¹ * (z : ℍ)) ((q_next : ℍ)⁻¹ * v)))

lemma attCurvatureOp_def (q_next z : UnitQuaternion) (v : ℍ) :
    attCurvatureOp q_next z v =
      @ite ℍ (z = q_next) (Classical.propDecidable _)
        (quatTangentProj q_next v)
        ((q_next : ℍ) *
          pureQuat (fderiv ℝ quatLog ((q_next : ℍ)⁻¹ * (z : ℍ)) ((q_next : ℍ)⁻¹ * v))) := by
  rfl

theorem attCurvatureOp_isTangent (q_next z : UnitQuaternion) (v : ℍ) :
    isUnitQuatTangent q_next (attCurvatureOp q_next z v) := by
  classical
  unfold attCurvatureOp
  split_ifs
  · exact quatTangentProj_isTangent q_next v
  · exact quatTangentLeftMul_isTangent q_next _

theorem attCurvatureOp_self_eq_self (q : UnitQuaternion) {v : ℍ}
    (hv : isUnitQuatTangent q v) :
    attCurvatureOp q q v = v := by
  simp only [attCurvatureOp, ↓reduceIte]
  exact quatTangentProj_of_isTangent hv

private lemma isUnitQuatTangent_of_hasDerivAt_curve {γ : ℝ → UnitQuaternion} {z : UnitQuaternion}
    {v : ℍ} (hγ0 : γ 0 = z) (hγd : HasDerivAt (fun t ↦ (γ t : ℍ)) v 0) :
    isUnitQuatTangent z v := by
  have h1 : (fun t : ℝ ↦ ⟪(γ t : ℍ), (γ t : ℍ)⟫_ℝ) = fun _ ↦ 1 := by
    ext t
    rw [real_inner_self_eq_norm_sq, unitQuat_norm (γ t), one_pow]
  have hd : HasDerivAt (fun t : ℝ ↦ ⟪(γ t : ℍ), (γ t : ℍ)⟫_ℝ)
      (⟪v, (z : ℍ)⟫_ℝ + ⟪(z : ℍ), v⟫_ℝ) 0 := by
    have h0 : (γ 0 : ℍ) = (z : ℍ) := by rw [hγ0]
    simpa [h0, add_comm] using hγd.inner ℝ hγd
  have hzero : ⟪v, (z : ℍ)⟫_ℝ + ⟪(z : ℍ), v⟫_ℝ = 0 := by
    have hc : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
    rw [h1] at hd
    exact hd.unique hc
  rw [isUnitQuatTangent_def]
  linarith [real_inner_comm v (z : ℍ)]

private lemma unitQuat_mul_inv_re_lt_one_of_ne {q z : UnitQuaternion} (hne : z ≠ q) :
    ((q : ℍ)⁻¹ * (z : ℍ)).re < 1 := by
  have hnorm : ‖(q : ℍ)⁻¹ * (z : ℍ)‖ = 1 := by simp
  have hsq := normSq_eq_re_sq_add_norm_quatVec_sq ((q : ℍ)⁻¹ * (z : ℍ))
  rw [hnorm, one_pow] at hsq
  have hle : ((q : ℍ)⁻¹ * (z : ℍ)).re ≤ 1 := by
    nlinarith [sq_nonneg ‖quatVec ((q : ℍ)⁻¹ * (z : ℍ))‖]
  refine lt_of_le_of_ne hle ?_
  intro hre
  have hv0 : quatVec ((q : ℍ)⁻¹ * (z : ℍ)) = 0 := by
    have : ‖quatVec ((q : ℍ)⁻¹ * (z : ℍ))‖ ^ 2 = 0 := by rw [hre] at hsq; linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hr1 : (q : ℍ)⁻¹ * (z : ℍ) = 1 := by
    apply QuaternionAlgebra.ext
    · exact hre
    · exact congrFun (congrArg WithLp.ofLp hv0) 0
    · exact congrFun (congrArg WithLp.ofLp hv0) 1
    · exact congrFun (congrArg WithLp.ofLp hv0) 2
  apply hne
  apply Subtype.ext
  calc (z : ℍ) = (q : ℍ) * ((q : ℍ)⁻¹ * (z : ℍ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ (unitQuat_ne_zero q), one_mul]
    _ = (q : ℍ) := by rw [hr1, mul_one]

private lemma hasFDerivAt_quatLog_leftMul (q_next z : UnitQuaternion)
    (hre1 : -1 < ((q_next : ℍ)⁻¹ * (z : ℍ)).re)
    (hre2 : ((q_next : ℍ)⁻¹ * (z : ℍ)).re < 1) :
    HasFDerivAt (fun p : ℍ ↦ quatLog ((q_next : ℍ)⁻¹ * p))
      ((fderiv ℝ quatLog ((q_next : ℍ)⁻¹ * (z : ℍ))).comp
        (ContinuousLinearMap.mul ℝ ℍ (q_next : ℍ)⁻¹)) (z : ℍ) := by
  have hnorm : ‖(q_next : ℍ)⁻¹ * (z : ℍ)‖ = 1 := by simp
  exact (differentiableAt_quatLog hnorm hre1 hre2).hasFDerivAt.comp (z : ℍ)
    (ContinuousLinearMap.mul ℝ ℍ (q_next : ℍ)⁻¹).hasFDerivAt

/-- Exact match between `attCurvatureOp` and the Fréchet derivative of the tangent-valued
inverse retraction `p ↦ q_next * pureQuat (log (q_next⁻¹ * p))` away from `z = ± q_next`. -/
theorem fderiv_quatInvRetract_apply (q_next z : UnitQuaternion)
    (hre1 : -1 < ((q_next : ℍ)⁻¹ * (z : ℍ)).re)
    (hre2 : ((q_next : ℍ)⁻¹ * (z : ℍ)).re < 1) (v : ℍ) :
    fderiv ℝ (fun p : ℍ ↦ (q_next : ℍ) * pureQuat (quatLog ((q_next : ℍ)⁻¹ * p))) (z : ℍ) v =
      attCurvatureOp q_next z v := by
  have hne : z ≠ q_next := by
    intro h
    subst h
    simp [inv_mul_cancel₀ (unitQuat_ne_zero z)] at hre2
  have hcomp : HasFDerivAt
      (fun p : ℍ ↦ (q_next : ℍ) * pureQuat (quatLog ((q_next : ℍ)⁻¹ * p)))
      (((ContinuousLinearMap.mul ℝ ℍ (q_next : ℍ)).comp pureQuatCLM).comp
        ((fderiv ℝ quatLog ((q_next : ℍ)⁻¹ * (z : ℍ))).comp
          (ContinuousLinearMap.mul ℝ ℍ (q_next : ℍ)⁻¹))) (z : ℍ) :=
    ((ContinuousLinearMap.mul ℝ ℍ (q_next : ℍ)).comp pureQuatCLM).hasFDerivAt.comp
      (z : ℍ) (hasFDerivAt_quatLog_leftMul q_next z hre1 hre2)
  rw [hcomp.fderiv]
  simp only [attCurvatureOp, hne, ↓reduceIte, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', pureQuatCLM_apply]

/-- Curve-velocity differential of `quatInvRetract q_next` in `ℝ³` along any curve on
`UnitQuaternion` (valid on the full open hemisphere `-1 < ((q_next : ℍ)⁻¹ * z).re`, including
`z = q_next`). -/
theorem hasDerivAt_quatInvRetract_vec_curve (q_next z : UnitQuaternion)
    (hre : -1 < ((q_next : ℍ)⁻¹ * (z : ℍ)).re)
    {γ : ℝ → UnitQuaternion} {v : ℍ}
    (hγ0 : γ 0 = z) (hγd : HasDerivAt (fun t ↦ (γ t : ℍ)) v 0) :
    HasDerivAt (fun t ↦ quatInvRetract q_next (γ t))
      (quatVec ((q_next : ℍ)⁻¹ * attCurvatureOp q_next z v)) 0 := by
  by_cases hz : z = q_next
  · subst hz
    have htan : isUnitQuatTangent z v := isUnitQuatTangent_of_hasDerivAt_curve hγ0 hγd
    have hatt : quatVec ((z : ℍ)⁻¹ * attCurvatureOp z z v) = quatVec ((z : ℍ)⁻¹ * v) := by
      rw [attCurvatureOp_self_eq_self z htan]
    rw [hatt]
    let r : ℝ → ℍ := fun t ↦ (z : ℍ)⁻¹ * (γ t : ℍ)
    have hr0 : r 0 = 1 := by simp [r, hγ0, inv_mul_cancel₀ (unitQuat_ne_zero z)]
    have hrd : HasDerivAt r ((z : ℍ)⁻¹ * v) 0 := by
      simpa [r, Function.comp_def] using
        (ContinuousLinearMap.mul ℝ ℍ (z : ℍ)⁻¹).hasFDerivAt.comp_hasDerivAt 0 hγd
    have hg : HasDerivAt (fun t ↦ quatVec (r t)) (quatVec ((z : ℍ)⁻¹ * v)) 0 := by
      simpa [Function.comp_def] using quatVecCLM.hasFDerivAt.comp_hasDerivAt 0 hrd
    have hc_tend : Filter.Tendsto
        (fun t : ℝ ↦ (Real.sinc (Real.arccos (r t).re))⁻¹) (𝓝 0) (𝓝 1) := by
      have hre_cont : ContinuousAt (fun t : ℝ ↦ (r t).re) 0 :=
        (quatReCLM.continuous.continuousAt.comp hrd.continuousAt)
      have h_arccos : Filter.Tendsto (fun t : ℝ ↦ Real.arccos (r t).re) (𝓝 0) (𝓝 0) := by
        have h0 : Real.arccos (r 0).re = 0 := by simp [hr0]
        simpa [h0, Function.comp_def] using
          (Real.continuous_arccos.continuousAt.comp hre_cont).tendsto
      have h_sinc : Filter.Tendsto (fun t : ℝ ↦ Real.sinc (Real.arccos (r t).re))
          (𝓝 0) (𝓝 1) := by
        simpa [Real.sinc_zero, Function.comp_def] using
          Real.continuous_sinc.continuousAt.tendsto.comp h_arccos
      simpa using h_sinc.inv₀ one_ne_zero
    have hev_re : ∀ᶠ t : ℝ in 𝓝 0, 0 < (r t).re := by
      have hre_cont : ContinuousAt (fun t : ℝ ↦ (r t).re) 0 :=
        quatReCLM.continuous.continuousAt.comp hrd.continuousAt
      exact hre_cont.tendsto.eventually (isOpen_Ioi.mem_nhds (by simp [hr0]))
    have hev_eq : ∀ᶠ t : ℝ in 𝓝 0,
        quatInvRetract z (γ t) = (Real.sinc (Real.arccos (r t).re))⁻¹ • quatVec (r t) := by
      filter_upwards [hev_re] with t ht
      change quatLog (r t) = _
      have hnorm : ‖r t‖ = 1 := by simp [r]
      have hre_le : (r t).re ≤ 1 := by
        have hsq := normSq_eq_re_sq_add_norm_quatVec_sq (r t)
        rw [hnorm, one_pow] at hsq
        nlinarith [sq_nonneg ‖quatVec (r t)‖]
      by_cases hv0 : quatVec (r t) = 0
      · have hre1 : (r t).re = 1 := by
          have hsq := normSq_eq_re_sq_add_norm_quatVec_sq (r t)
          rw [hnorm, one_pow, hv0, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
          nlinarith
        rw [quatLog_def]
        simp [hv0, hre1]
      · have hv_pos : 0 < ‖quatVec (r t)‖ := norm_pos_iff.mpr hv0
        have hv_sq : ‖quatVec (r t)‖ ^ 2 = 1 - (r t).re ^ 2 := by
          have hsq := normSq_eq_re_sq_add_norm_quatVec_sq (r t)
          rw [hnorm, one_pow] at hsq
          linarith
        have hre_lt : (r t).re < 1 := by
          by_contra hge
          have hre1 : (r t).re = 1 := le_antisymm hre_le (not_lt.mp hge)
          rw [hre1, one_pow, sub_self] at hv_sq
          linarith [sq_pos_iff.mpr hv_pos.ne']
        have harc_pos : 0 < Real.arccos (r t).re := Real.arccos_pos.mpr hre_lt
        have hsin : Real.sin (Real.arccos (r t).re) = ‖quatVec (r t)‖ := by
          rw [Real.sin_arccos, ← hv_sq, Real.sqrt_sq hv_pos.le]
        rw [quatLog_def, Real.sinc_of_ne_zero harc_pos.ne', hsin, inv_div]
    rw [hasDerivAt_iff_tendsto_slope]
    have hv1 : quatVec (1 : ℍ) = 0 := by ext i; fin_cases i <;> simp
    have hsl :
        Filter.Tendsto
          (slope (fun t ↦ (Real.sinc (Real.arccos (r t).re))⁻¹ • quatVec (r t)) 0)
          (𝓝[≠] 0) (𝓝 (quatVec ((z : ℍ)⁻¹ * v))) := by
      have hg_sl := hasDerivAt_iff_tendsto_slope.mp hg
      have h_eq : ∀ t : ℝ, t ≠ 0 →
          slope (fun t ↦ (Real.sinc (Real.arccos (r t).re))⁻¹ • quatVec (r t)) 0 t =
            (Real.sinc (Real.arccos (r t).re))⁻¹ • slope (fun s ↦ quatVec (r s)) 0 t := by
        intro t ht
        simp only [slope, vsub_eq_sub, hr0, hv1, sub_zero, smul_zero]
        rw [smul_comm]
      have hmul := (hc_tend.mono_left nhdsWithin_le_nhds).smul hg_sl
      rw [one_smul] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (h_eq t ht).symm
    refine hsl.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hev_eq, self_mem_nhdsWithin] with t ht htnz
    simp [slope, hγ0, quatInvRetract_self, ht, hr0, hv1]
  · have hre2 : ((q_next : ℍ)⁻¹ * (z : ℍ)).re < 1 := unitQuat_mul_inv_re_lt_one_of_ne hz
    have hfd := (hγ0 ▸ hasFDerivAt_quatLog_leftMul q_next z hre hre2).comp_hasDerivAt 0 hγd
    have hatt : quatVec ((q_next : ℍ)⁻¹ * attCurvatureOp q_next z v) =
        fderiv ℝ quatLog ((q_next : ℍ)⁻¹ * (z : ℍ)) ((q_next : ℍ)⁻¹ * v) := by
      simp [attCurvatureOp, hz, ← mul_assoc, inv_mul_cancel₀ (unitQuat_ne_zero q_next)]
    rw [hatt]
    simpa [quatInvRetract_def, hγ0, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply'] using hfd

/-- Curve-velocity differential of the tangent-valued inverse retraction
`p ↦ q_next * pureQuat (quatInvRetract q_next p)` along any curve on `UnitQuaternion`. -/
theorem hasDerivAt_quatInvRetract_curve (q_next z : UnitQuaternion)
    (hre : -1 < ((q_next : ℍ)⁻¹ * (z : ℍ)).re)
    {γ : ℝ → UnitQuaternion} {v : ℍ}
    (hγ0 : γ 0 = z) (hγd : HasDerivAt (fun t ↦ (γ t : ℍ)) v 0) :
    HasDerivAt (fun t ↦ (q_next : ℍ) * pureQuat (quatInvRetract q_next (γ t)))
      (attCurvatureOp q_next z v) 0 := by
  have hclm := ((ContinuousLinearMap.mul ℝ ℍ (q_next : ℍ)).comp pureQuatCLM).hasFDerivAt
    (x := quatInvRetract q_next (γ 0))
  have hd := hclm.comp_hasDerivAt 0 (hasDerivAt_quatInvRetract_vec_curve q_next z hre hγ0 hγd)
  have htan : isUnitQuatTangent q_next (attCurvatureOp q_next z v) :=
    attCurvatureOp_isTangent q_next z v
  have heq : (q_next : ℍ) * pureQuat (quatVec ((q_next : ℍ)⁻¹ * attCurvatureOp q_next z v)) =
      attCurvatureOp q_next z v := by
    rw [← quatTangentProj_eq_leftMul, quatTangentProj_of_isTangent htan]
  simpa [heq, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', pureQuatCLM_apply] using hd

/-- Exact match between `attLinDynState` and the ambient state derivative of `q ↦ q * exp(τ ω)`. -/
theorem fderiv_attDynamics_state (τ : ℝ) (q : UnitQuaternion)
    (ω : EuclideanSpace ℝ (Fin 3)) (η : ℍ) :
    fderiv ℝ (fun p : ℍ ↦ p * quatExp (τ • ω)) (q : ℍ) η = attLinDynState τ ω η := by
  have hd : HasFDerivAt (fun p : ℍ ↦ p * quatExp (τ • ω))
      ((ContinuousLinearMap.mul ℝ ℍ).flip (quatExp (τ • ω))) (q : ℍ) :=
    ((ContinuousLinearMap.mul ℝ ℍ).flip (quatExp (τ • ω))).hasFDerivAt
  rw [hd.fderiv]
  rfl

/-- Exact match between `attLinDynControl` and the ambient control derivative of
`ω ↦ q * exp(τ ω)`. -/
theorem fderiv_attDynamics_control (τ : ℝ) (q : UnitQuaternion)
    (ω ξ : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ (q : ℍ) * quatExp (τ • w)) ω ξ =
      attLinDynControl τ q ω ξ := by
  have hsmul : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ τ • w)
      (τ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) ω :=
    (hasFDerivAt_id ω).const_smul τ
  have hexp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ quatExp (τ • w))
      ((fderiv ℝ quatExp (τ • ω)).comp
        (τ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) ω :=
    (differentiable_quatExp (τ • ω)).hasFDerivAt.comp ω hsmul
  have hmul : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ (q : ℍ) * quatExp (τ • w))
      ((ContinuousLinearMap.mul ℝ ℍ (q : ℍ)).comp
        ((fderiv ℝ quatExp (τ • ω)).comp
          (τ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))) ω :=
    (ContinuousLinearMap.mul ℝ ℍ (q : ℍ)).hasFDerivAt.comp ω hexp
  rw [hmul.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.coe_id', id_eq, map_smul, ContinuousLinearMap.mul_apply',
    attLinDynControl]

/-- Exact match between `attLinConState` and the ambient derivative of the keep-out constraint. -/
theorem fderiv_attKeepOut (t_o y_b : EuclideanSpace ℝ (Fin 3)) (θ_max : ℝ)
    (q : UnitQuaternion) (η : ℍ) :
    fderiv ℝ (fun p : ℍ ↦ ⟪pureQuat t_o, quatRotate (pureQuat y_b) p⟫_ℝ - Real.cos θ_max)
      (q : ℍ) η = attLinConState t_o y_b q η := by
  have hrot : DifferentiableAt ℝ (quatRotate (pureQuat y_b)) (q : ℍ) :=
    (hasFDerivAt_quatRotate (pureQuat y_b) (unitQuat_ne_zero q)).differentiableAt
  have hd : HasFDerivAt
      (fun p : ℍ ↦ ⟪pureQuat t_o, quatRotate (pureQuat y_b) p⟫_ℝ - Real.cos θ_max)
      ((innerSL ℝ (pureQuat t_o)).comp (fderiv ℝ (quatRotate (pureQuat y_b)) (q : ℍ))) (q : ℍ) :=
    ((innerSL ℝ (pureQuat t_o)).hasFDerivAt.comp (q : ℍ) hrot.hasFDerivAt).sub_const _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [fderiv_quatRotate_apply (pureQuat y_b) (unitQuat_ne_zero q) η]
  rfl

/-- Squared geodesic distance `d_g(q, q_d)² := ‖log(q⁻¹ * q_d)‖²` on `UnitQuaternion`
(Section V-A). -/
@[expose] def attGeodesicDistSq (q q_d : UnitQuaternion) : ℝ :=
  ‖quatLog ((q : ℍ)⁻¹ * (q_d : ℍ))‖ ^ 2

lemma attGeodesicDistSq_def (q q_d : UnitQuaternion) :
    attGeodesicDistSq q q_d = ‖quatLog ((q : ℍ)⁻¹ * (q_d : ℍ))‖ ^ 2 := rfl

/-- Attitude stage cost `φ(q, ω) = ½ ‖ω‖² + ½ d_g(q, q_d)²` (Section V-A). -/
def attStageCost (q_d q : UnitQuaternion) (ω : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ‖ω‖ ^ 2 + (1 / 2 : ℝ) * attGeodesicDistSq q q_d

lemma attStageCost_def (q_d q : UnitQuaternion) (ω : EuclideanSpace ℝ (Fin 3)) :
    attStageCost q_d q ω = (1 / 2 : ℝ) * ‖ω‖ ^ 2 + (1 / 2 : ℝ) * attGeodesicDistSq q q_d := by
  rfl

/-- Attitude terminal cost `h(q) = ½ d_g(q, q_d)²` (Section V-A). -/
def attTerminalCost (q_d q : UnitQuaternion) : ℝ :=
  (1 / 2 : ℝ) * attGeodesicDistSq q q_d

lemma attTerminalCost_def (q_d q : UnitQuaternion) :
    attTerminalCost q_d q = (1 / 2 : ℝ) * attGeodesicDistSq q q_d := by
  rfl

/-- Symmetry of the squared geodesic distance on `UnitQuaternion`:
`‖log(q⁻¹ * q_d)‖² = ‖log(q_d⁻¹ * q)‖²`. -/
theorem attGeodesicDistSq_symm (q q_d : UnitQuaternion) :
    attGeodesicDistSq q q_d = attGeodesicDistSq q_d q := by
  set s : ℍ := (q_d : ℍ)⁻¹ * (q : ℍ)
  have hinv : (q : ℍ)⁻¹ * (q_d : ℍ) = s⁻¹ := by
    dsimp only [s]
    rw [mul_inv_rev, inv_inv]
  have hstar : s⁻¹ = star s := by
    let r : UnitQuaternion := ⟨s, by simp [s]⟩
    exact unitQuat_inv_eq_star r
  have hlog : quatLog s⁻¹ = -quatLog s := by
    rw [hstar]
    have hre : (star s).re = s.re := Quaternion.re_star s
    have hvec : quatVec (star s) = -quatVec s := by
      ext i; fin_cases i <;> simp
    simp only [quatLog_def, hre, hvec, norm_neg, smul_neg]
  simp only [attGeodesicDistSq, hinv, hlog, norm_neg, s]

/-- Riemannian gradient `∇h(q) = q * log(q_d⁻¹ * q) ∈ T_q Q` (Section V-A). -/
def attRiemannianGrad (q_d q : UnitQuaternion) : ℍ :=
  (q : ℍ) * pureQuat (quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)))

lemma attRiemannianGrad_def (q_d q : UnitQuaternion) :
    attRiemannianGrad q_d q = (q : ℍ) * pureQuat (quatLog ((q_d : ℍ)⁻¹ * (q : ℍ))) := by
  rfl

theorem attRiemannianGrad_isTangent (q_d q : UnitQuaternion) :
    isUnitQuatTangent q (attRiemannianGrad q_d q) :=
  quatTangentLeftMul_isTangent q _

@[simp] theorem attRiemannianGrad_self (q : UnitQuaternion) :
    attRiemannianGrad q q = 0 := by
  simp [attRiemannianGrad, inv_mul_cancel₀ (unitQuat_ne_zero q)]

private lemma hasFDerivAt_half_norm_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (u : F) :
    HasFDerivAt (fun x : F ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (innerSL ℝ u) u := by
  have hi : HasFDerivAt (fun x : F ↦ ⟪x, x⟫_ℝ) ((2 : ℝ) • innerSL ℝ u) u := by
    have h := (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
    refine h.congr_fderiv ?_
    ext v
    simp [two_smul, real_inner_comm]
  have hsq : (fun x : F ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun x : F ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ := by
    ext x
    rw [real_inner_self_eq_norm_sq]
  rw [hsq]
  have h' := hi.const_smul (1 / 2 : ℝ)
  rw [one_div, inv_smul_smul₀ (two_ne_zero' ℝ)] at h'
  simpa [Pi.smul_def, smul_eq_mul] using h'

private lemma hasFDerivAt_half_norm_sq_quatLog_leftMul (q_d q : UnitQuaternion)
    (hre1 : -1 < ((q_d : ℍ)⁻¹ * (q : ℍ)).re)
    (hre2 : ((q_d : ℍ)⁻¹ * (q : ℍ)).re < 1) :
    HasFDerivAt (fun p : ℍ ↦ (1 / 2 : ℝ) * ‖quatLog ((q_d : ℍ)⁻¹ * p)‖ ^ 2)
      ((innerSL ℝ (quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)))).comp
        ((fderiv ℝ quatLog ((q_d : ℍ)⁻¹ * (q : ℍ))).comp
          (ContinuousLinearMap.mul ℝ ℍ (q_d : ℍ)⁻¹))) (q : ℍ) := by
  have hlog := hasFDerivAt_quatLog_leftMul q_d q hre1 hre2
  exact (hasFDerivAt_half_norm_sq (quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)))).comp (q : ℍ) hlog

/-- Exact Fréchet derivative of `p ↦ ½ ‖log(q_d⁻¹ * p)‖²` along `v ∈ T_q Q` away from `q = ± q_d`:
it equals `⟪attRiemannianGrad q_d q, v⟫`. -/
theorem fderiv_attTerminalCost_apply (q_d q : UnitQuaternion)
    (hre1 : -1 < ((q_d : ℍ)⁻¹ * (q : ℍ)).re)
    (hre2 : ((q_d : ℍ)⁻¹ * (q : ℍ)).re < 1)
    {v : ℍ} (hv : isUnitQuatTangent q v) :
    fderiv ℝ (fun p : ℍ ↦ (1 / 2 : ℝ) * ‖quatLog ((q_d : ℍ)⁻¹ * p)‖ ^ 2) (q : ℍ) v =
      ⟪attRiemannianGrad q_d q, v⟫_ℝ := by
  have hd := hasFDerivAt_half_norm_sq_quatLog_leftMul q_d q hre1 hre2
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    innerSL_apply_apply]
  set r : ℍ := (q_d : ℍ)⁻¹ * (q : ℍ)
  have hr_norm : ‖r‖ = 1 := by simp [r]
  have hvec_sq : ‖quatVec r‖ ^ 2 = 1 - r.re ^ 2 := by
    have hsq := normSq_eq_re_sq_add_norm_quatVec_sq r
    rw [hr_norm, one_pow] at hsq
    linarith
  have hvec_pos : 0 < ‖quatVec r‖ := by
    have : 0 < 1 - r.re ^ 2 := by nlinarith
    nlinarith [norm_nonneg (quatVec r)]
  have hsqrt : Real.sqrt (1 - r.re ^ 2) = ‖quatVec r‖ := by
    rw [← hvec_sq, Real.sqrt_sq hvec_pos.le]
  set η : EuclideanSpace ℝ (Fin 3) := quatVec ((q : ℍ)⁻¹ * v)
  have hv_eq : v = (q : ℍ) * pureQuat η := by
    exact ((quatTangentLeftMul_eq_iff q η v).mpr ⟨hv, rfl⟩).symm
  have hw_re : ((q_d : ℍ)⁻¹ * v).re = -⟪quatVec r, η⟫_ℝ := by
    have hmul : (q_d : ℍ)⁻¹ * v = r * pureQuat η := by
      dsimp only [r]
      rw [hv_eq, mul_assoc]
    rw [hmul]
    simp only [Quaternion.re_mul, pureQuat_re, mul_zero, pureQuat_imI, pureQuat_imJ,
      pureQuat_imK, zero_sub, PiLp.inner_apply, Fin.sum_univ_three, quatVec_apply,
      RCLike.inner_apply, RCLike.conj_to_real]
    ring
  rw [fderiv_quatLog_apply hr_norm hre1 hre2 ((q_d : ℍ)⁻¹ * v), quatLog_def]
  simp only [inner_add_right, inner_smul_left, inner_smul_right, inner_sub_right,
    RCLike.conj_to_real]
  have hgrad_inner : ⟪attRiemannianGrad q_d q, v⟫_ℝ = ⟪quatLog r, η⟫_ℝ := by
    rw [attRiemannianGrad, hv_eq, inner_unitQuat_mul_left, inner_pureQuat]
  rw [hgrad_inner, quatLog_def, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hw_re, hsqrt]
  field_simp [hvec_pos.ne']
  ring

/-- `attRiemannianGrad q_d q` is the Riemannian gradient of `attTerminalCost q_d` at every `q` in
the open hemisphere `-1 < ((q_d : ℍ)⁻¹ * q).re` (including `q = q_d`). -/
theorem hasDerivAt_attTerminalCost (q_d q : UnitQuaternion)
    (hre : -1 < ((q_d : ℍ)⁻¹ * (q : ℍ)).re)
    {γ : ℝ → UnitQuaternion} {v : ℍ}
    (hγ0 : γ 0 = q) (hγd : HasDerivAt (fun t ↦ (γ t : ℍ)) v 0) :
    HasDerivAt (fun t ↦ attTerminalCost q_d (γ t)) ⟪attRiemannianGrad q_d q, v⟫_ℝ 0 := by
  have hv : isUnitQuatTangent q v := isUnitQuatTangent_of_hasDerivAt_curve hγ0 hγd
  have hfun : (fun t ↦ attTerminalCost q_d (γ t)) =
      fun t ↦ (1 / 2 : ℝ) * ‖quatInvRetract q_d (γ t)‖ ^ 2 := by
    ext t
    rw [attTerminalCost, attGeodesicDistSq_symm, attGeodesicDistSq, quatInvRetract_def]
  rw [hfun]
  by_cases hq : q = q_d
  · subst hq
    have hvec := hasDerivAt_quatInvRetract_vec_curve q q hre hγ0 hγd
    have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
        (innerSL ℝ (quatInvRetract q q)) (quatInvRetract q (γ 0)) := by
      have h0 : quatInvRetract q (γ 0) = quatInvRetract q q := by rw [hγ0]
      rw [h0]
      exact hasFDerivAt_half_norm_sq (quatInvRetract q q)
    have hcomp := hsq.comp_hasDerivAt 0 hvec
    have hzero : ⟪attRiemannianGrad q q, v⟫_ℝ = 0 := by simp [attRiemannianGrad_self]
    rw [hzero]
    convert hcomp using 1
    · funext t; simp
    · simp [quatInvRetract_self]
  · have hre2 : ((q_d : ℍ)⁻¹ * (q : ℍ)).re < 1 := unitQuat_mul_inv_re_lt_one_of_ne hq
    have hd := hasFDerivAt_half_norm_sq_quatLog_leftMul q_d q hre hre2
    have hcomp := (hγ0 ▸ hd).comp_hasDerivAt 0 hγd
    have heq : ((innerSL ℝ (quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)))).comp
        ((fderiv ℝ quatLog ((q_d : ℍ)⁻¹ * (q : ℍ))).comp
          (ContinuousLinearMap.mul ℝ ℍ (q_d : ℍ)⁻¹))) v =
        ⟪attRiemannianGrad q_d q, v⟫_ℝ := by
      rw [← hd.fderiv]
      exact fderiv_attTerminalCost_apply q_d q hre hre2 hv
    simp only [hγ0] at hcomp
    rw [heq] at hcomp
    convert hcomp using 1
    funext t
    simp [quatInvRetract_def]

/-- State Riemannian gradient of `attStageCost q_d · ω` equals `attRiemannianGrad q_d q`. -/
theorem hasDerivAt_attStageCost_state (q_d q : UnitQuaternion)
    (hre : -1 < ((q_d : ℍ)⁻¹ * (q : ℍ)).re)
    (ω : EuclideanSpace ℝ (Fin 3)) {γ : ℝ → UnitQuaternion} {v : ℍ}
    (hγ0 : γ 0 = q) (hγd : HasDerivAt (fun t ↦ (γ t : ℍ)) v 0) :
    HasDerivAt (fun t ↦ attStageCost q_d (γ t) ω) ⟪attRiemannianGrad q_d q, v⟫_ℝ 0 := by
  have hfun : (fun t ↦ attStageCost q_d (γ t) ω) =
      fun t ↦ (1 / 2 : ℝ) * ‖ω‖ ^ 2 + attTerminalCost q_d (γ t) := by
    ext t
    rfl
  rw [hfun]
  convert (hasDerivAt_const 0 ((1 / 2 : ℝ) * ‖ω‖ ^ 2)).add
    (hasDerivAt_attTerminalCost q_d q hre hγ0 hγd) using 1
  simp

/-- Control Riemannian gradient of `attStageCost q_d q` equals `ω` (`∇_ω φ(q, ω) = ω`,
Section V-A). -/
theorem fderiv_attStageCost_control (q_d q : UnitQuaternion)
    (ω ξ : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (attStageCost q_d q) ω ξ = ⟪ω, ξ⟫_ℝ := by
  have hns : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
      (innerSL ℝ ω) ω :=
    hasFDerivAt_half_norm_sq ω
  have hd : HasFDerivAt (attStageCost q_d q) (innerSL ℝ ω) ω := by
    convert hns.add_const ((1 / 2 : ℝ) * attGeodesicDistSq q q_d) using 1
    funext w
    rfl
  rw [hd.fderiv]
  rfl

/-- Riemannian Hessian operator of `h(q) = ½ d_g(q, q_d)²` on `UnitQuaternion` (Section V-A,
repaired to include the tangential connection term `Proj_{T_q Q}(v * log(q_d⁻¹ * q))` omitted in
`root.tex:511` and the identity `Proj_{T_{q_d} Q}(v)` at `q = q_d`):
`∇²h(q)[v] = Proj_{T_q Q}(v * log(q_d⁻¹ * q)) + q * d log_{q_d⁻¹ * q}(q_d⁻¹ * v) ∈ T_q Q`. -/
def attRiemannianHess (q_d q : UnitQuaternion) (v : ℍ) : ℍ :=
  @ite ℍ (q = q_d) (Classical.propDecidable _)
    (quatTangentProj q v)
    (quatTangentProj q (v * pureQuat (quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)))) +
      (q : ℍ) * pureQuat (fderiv ℝ quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)) ((q_d : ℍ)⁻¹ * v)))

lemma attRiemannianHess_def (q_d q : UnitQuaternion) (v : ℍ) :
    attRiemannianHess q_d q v =
      @ite ℍ (q = q_d) (Classical.propDecidable _)
        (quatTangentProj q v)
        (quatTangentProj q (v * pureQuat (quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)))) +
          (q : ℍ) * pureQuat (fderiv ℝ quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)) ((q_d : ℍ)⁻¹ * v))) := by
  rfl

theorem attRiemannianHess_isTangent (q_d q : UnitQuaternion) (v : ℍ) :
    isUnitQuatTangent q (attRiemannianHess q_d q v) := by
  classical
  unfold attRiemannianHess
  split_ifs
  · exact quatTangentProj_isTangent q v
  · have h1 := quatTangentProj_isTangent q (v * pureQuat (quatLog ((q_d : ℍ)⁻¹ * (q : ℍ))))
    have h2 := quatTangentLeftMul_isTangent q
      (fderiv ℝ quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)) ((q_d : ℍ)⁻¹ * v))
    rw [quatTangentLeftMul_def] at h2
    rw [isUnitQuatTangent_def] at h1 h2 ⊢
    rw [inner_add_left, h1, h2, add_zero]

@[simp] theorem attRiemannianHess_self_eq_self (q_d : UnitQuaternion) {v : ℍ}
    (hv : isUnitQuatTangent q_d v) :
    attRiemannianHess q_d q_d v = v := by
  simp only [attRiemannianHess, ↓reduceIte]
  exact quatTangentProj_of_isTangent hv

private lemma hasFDerivAt_gradField_amb (q_d q : UnitQuaternion)
    (hre1 : -1 < ((q_d : ℍ)⁻¹ * (q : ℍ)).re)
    (hre2 : ((q_d : ℍ)⁻¹ * (q : ℍ)).re < 1) :
    HasFDerivAt (fun p : ℍ ↦ p * pureQuat (quatLog ((q_d : ℍ)⁻¹ * p)))
      ((ContinuousLinearMap.mul ℝ ℍ (q : ℍ)).comp
          (pureQuatCLM.comp
            ((fderiv ℝ quatLog ((q_d : ℍ)⁻¹ * (q : ℍ))).comp
              (ContinuousLinearMap.mul ℝ ℍ (q_d : ℍ)⁻¹))) +
        ((ContinuousLinearMap.mul ℝ ℍ).flip
          (pureQuat (quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)))))) (q : ℍ) := by
  have h1 : HasFDerivAt (fun p : ℍ ↦ p) (ContinuousLinearMap.id ℝ ℍ) (q : ℍ) :=
    hasFDerivAt_id (q : ℍ)
  have h2 : HasFDerivAt (fun p : ℍ ↦ pureQuat (quatLog ((q_d : ℍ)⁻¹ * p)))
      (pureQuatCLM.comp
        ((fderiv ℝ quatLog ((q_d : ℍ)⁻¹ * (q : ℍ))).comp
          (ContinuousLinearMap.mul ℝ ℍ (q_d : ℍ)⁻¹))) (q : ℍ) :=
    pureQuatCLM.hasFDerivAt.comp (q : ℍ) (hasFDerivAt_quatLog_leftMul q_d q hre1 hre2)
  have hmul := (ContinuousLinearMap.mul ℝ ℍ).hasFDerivAt_of_bilinear h1 h2
  refine hmul.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_id', id_eq, pureQuatCLM_apply]

/-- Away from `q = ± q_d`, `attRiemannianHess q_d q v` equals the tangential projection
`Proj_{T_q Q}(d(∇h)_q(v))` of the ambient derivative of the gradient vector field. -/
theorem attRiemannianHess_eq_proj_fderiv_grad (q_d q : UnitQuaternion)
    (hre1 : -1 < ((q_d : ℍ)⁻¹ * (q : ℍ)).re)
    (hre2 : ((q_d : ℍ)⁻¹ * (q : ℍ)).re < 1) (v : ℍ) :
    quatTangentProj q
        (fderiv ℝ (fun p : ℍ ↦ p * pureQuat (quatLog ((q_d : ℍ)⁻¹ * p))) (q : ℍ) v) =
      attRiemannianHess q_d q v := by
  have hne : q ≠ q_d := by
    intro h
    subst h
    simp [inv_mul_cancel₀ (unitQuat_ne_zero q)] at hre2
  have hd := hasFDerivAt_gradField_amb q_d q hre1 hre2
  rw [hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, pureQuatCLM_apply]
  have hproj_add : ∀ a b : ℍ,
      quatTangentProj q (a + b) = quatTangentProj q a + quatTangentProj q b := by
    intro a b
    simp only [quatTangentProj_def, inner_add_left, add_smul]
    abel
  have htan : isUnitQuatTangent q
      ((q : ℍ) * pureQuat (fderiv ℝ quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)) ((q_d : ℍ)⁻¹ * v))) :=
    quatTangentLeftMul_isTangent q _
  rw [hproj_add, quatTangentProj_of_isTangent htan]
  simp only [attRiemannianHess, hne, ↓reduceIte]
  abel

/-- Levi-Civita covariant derivative characterization: along any curve `γ` on `UnitQuaternion`
with `γ 0 = q` and velocity `v`, `t ↦ attRiemannianGrad q_d (γ t)` is differentiable at `0` and
its tangential projection `Proj_{T_q Q}(d/dt|_{t=0} ∇h(γ(t)))` equals `attRiemannianHess q_d q v`
(for all `q` in the open hemisphere `-1 < ((q_d : ℍ)⁻¹ * q).re`, including `q = q_d`). -/
theorem attRiemannianHess_eq_proj_deriv_grad (q_d q : UnitQuaternion)
    (hre : -1 < ((q_d : ℍ)⁻¹ * (q : ℍ)).re)
    {γ : ℝ → UnitQuaternion} {v : ℍ}
    (hγ0 : γ 0 = q) (hγd : HasDerivAt (fun t ↦ (γ t : ℍ)) v 0) :
    ∃ w : ℍ, HasDerivAt (fun t ↦ attRiemannianGrad q_d (γ t)) w 0 ∧
      quatTangentProj q w = attRiemannianHess q_d q v := by
  by_cases hq : q = q_d
  · subst hq
    have hv : isUnitQuatTangent q v := isUnitQuatTangent_of_hasDerivAt_curve hγ0 hγd
    have hvec := hasDerivAt_quatInvRetract_vec_curve q q hre hγ0 hγd
    have hpure : HasDerivAt (fun t ↦ pureQuat (quatInvRetract q (γ t)))
        (pureQuat (quatVec ((q : ℍ)⁻¹ * attCurvatureOp q q v))) 0 :=
      pureQuatCLM.hasFDerivAt.comp_hasDerivAt 0 hvec
    have hmul := hγd.mul hpure
    have h0 : (γ 0 : ℍ) = (q : ℍ) := by rw [hγ0]
    have hq0 : pureQuat (quatInvRetract q (γ 0)) = 0 := by
      simp [hγ0, quatInvRetract_self]
    rw [h0, hq0, mul_zero, zero_add, attCurvatureOp_self_eq_self q hv] at hmul
    have hgrad_eq : (fun t ↦ attRiemannianGrad q (γ t)) =
        fun t ↦ (γ t : ℍ) * pureQuat (quatInvRetract q (γ t)) := rfl
    have hleft : (q : ℍ) * pureQuat (quatVec ((q : ℍ)⁻¹ * v)) = v := by
      rw [← quatTangentProj_eq_leftMul, quatTangentProj_of_isTangent hv]
    rw [hleft] at hmul
    refine ⟨v, ?_, ?_⟩
    · convert hmul using 1
    · rw [quatTangentProj_of_isTangent hv, attRiemannianHess_self_eq_self q hv]
  · have hre2 : ((q_d : ℍ)⁻¹ * (q : ℍ)).re < 1 := unitQuat_mul_inv_re_lt_one_of_ne hq
    have hd := hasFDerivAt_gradField_amb q_d q hre hre2
    have hc := (hγ0 ▸ hd).comp_hasDerivAt 0 hγd
    have hgrad_eq : (fun t ↦ attRiemannianGrad q_d (γ t)) =
        fun t ↦ (γ t : ℍ) * pureQuat (quatLog ((q_d : ℍ)⁻¹ * (γ t : ℍ))) := rfl
    have hc' : HasDerivAt (fun t ↦ attRiemannianGrad q_d (γ t))
        (fderiv ℝ (fun p : ℍ ↦ p * pureQuat (quatLog ((q_d : ℍ)⁻¹ * p))) (q : ℍ) v) 0 := by
      rw [hd.fderiv]
      simpa [hgrad_eq, hγ0, Function.comp_def] using hc
    exact ⟨_, hc', attRiemannianHess_eq_proj_fderiv_grad q_d q hre hre2 v⟩

private lemma inner_quatVec_pureQuat_mul_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪quatVec (pureQuat u * pureQuat v), u⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [quatVec_apply, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    pureQuat_re, pureQuat_imI, pureQuat_imJ, pureQuat_imK, zero_mul, mul_zero, zero_add, add_zero,
    RCLike.inner_apply, RCLike.conj_to_real]
  ring

private lemma quatVec_pureQuat_mul_skew (u v : EuclideanSpace ℝ (Fin 3)) :
    quatVec (pureQuat u * pureQuat v) = -quatVec (pureQuat v * pureQuat u) := by
  ext i
  fin_cases i <;> simp <;> ring

/-- On the diagonal `(v, v)`, the omitted tangential connection term is orthogonal to `v`, so the
quadratic form `⟪attRiemannianHess q_d q v, v⟫` coincides with that of the unprojected Section V-A
formula when `q ≠ q_d`. -/
theorem attRiemannianHess_diag_eq_paper (q_d q : UnitQuaternion) (hne : q ≠ q_d)
    {v : ℍ} (hv : isUnitQuatTangent q v) :
    ⟪attRiemannianHess q_d q v, v⟫_ℝ =
      ⟪(q : ℍ) * pureQuat (fderiv ℝ quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)) ((q_d : ℍ)⁻¹ * v)), v⟫_ℝ := by
  set η : EuclideanSpace ℝ (Fin 3) := quatVec ((q : ℍ)⁻¹ * v)
  have hv_eq : v = (q : ℍ) * pureQuat η :=
    ((quatTangentLeftMul_eq_iff q η v).mpr ⟨hv, rfl⟩).symm
  have hproj : quatTangentProj q (v * pureQuat (quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)))) =
      (q : ℍ) * pureQuat (quatVec (pureQuat η * pureQuat (quatLog ((q_d : ℍ)⁻¹ * (q : ℍ))))) := by
    rw [quatTangentProj_eq_leftMul, hv_eq, mul_assoc, ← mul_assoc (q : ℍ)⁻¹ (q : ℍ),
      inv_mul_cancel₀ (unitQuat_ne_zero q), one_mul]
  have horth : ⟪quatTangentProj q (v * pureQuat (quatLog ((q_d : ℍ)⁻¹ * (q : ℍ)))), v⟫_ℝ = 0 := by
    rw [hproj, hv_eq, inner_unitQuat_mul_left, inner_pureQuat]
    exact inner_quatVec_pureQuat_mul_self η _
  simp only [attRiemannianHess, hne, ↓reduceIte, inner_add_left, horth, zero_add]

/-- Closed-form spectral expression for `⟪attRiemannianHess q_d q (q * η), q * ζ⟫` when
`-1 < ((q_d : ℍ)⁻¹ * q).re < 1`:
with `r = q_d⁻¹ * q`, `r_v = quatVec r`, `s² = 1 - r₀²`, and `θ = arccos r₀`,
the bilinear form equals `⟪η, r_v⟫ ⟪ζ, r_v⟫ / s² + (θ r₀ / s)(⟪η, ζ⟫ - ⟪η, r_v⟫ ⟪ζ, r_v⟫ / s²)`. -/
theorem attRiemannianHess_inner_eq (q_d q : UnitQuaternion)
    (hre1 : -1 < ((q_d : ℍ)⁻¹ * (q : ℍ)).re)
    (hre2 : ((q_d : ℍ)⁻¹ * (q : ℍ)).re < 1)
    (η ζ : EuclideanSpace ℝ (Fin 3)) :
    let r : ℍ := (q_d : ℍ)⁻¹ * (q : ℍ)
    let r_v : EuclideanSpace ℝ (Fin 3) := quatVec r
    let sSq : ℝ := 1 - r.re ^ 2
    let θ : ℝ := Real.arccos r.re
    ⟪attRiemannianHess q_d q ((q : ℍ) * pureQuat η), (q : ℍ) * pureQuat ζ⟫_ℝ =
      ⟪η, r_v⟫_ℝ * ⟪ζ, r_v⟫_ℝ / sSq +
        (θ * r.re / Real.sqrt sSq) * (⟪η, ζ⟫_ℝ - ⟪η, r_v⟫_ℝ * ⟪ζ, r_v⟫_ℝ / sSq) := by
  intro r r_v sSq θ
  have hne : q ≠ q_d := by
    intro h; subst h
    simp [inv_mul_cancel₀ (unitQuat_ne_zero q)] at hre2
  have hr_norm : ‖r‖ = 1 := by simp [r]
  have hvec_sq : ‖r_v‖ ^ 2 = sSq := by
    have hsq := normSq_eq_re_sq_add_norm_quatVec_sq r
    rw [hr_norm, one_pow] at hsq
    dsimp only [r_v, sSq]
    linarith
  have hvec_pos : 0 < ‖r_v‖ := by
    have : 0 < sSq := by dsimp only [sSq]; nlinarith
    nlinarith [norm_nonneg r_v]
  have hsqrt : Real.sqrt sSq = ‖r_v‖ := by
    rw [← hvec_sq, Real.sqrt_sq hvec_pos.le]
  have hr_decomp : r = r.re • (1 : ℍ) + pureQuat r_v := by
    apply QuaternionAlgebra.ext <;> simp [r_v]
  have hr_mul : r * pureQuat η = r.re • pureQuat η + pureQuat r_v * pureQuat η := by
    calc r * pureQuat η = (r.re • (1 : ℍ) + pureQuat r_v) * pureQuat η := by nth_rw 1 [hr_decomp]
      _ = r.re • pureQuat η + pureQuat r_v * pureQuat η := by simp [add_mul]
  have hre_part : (r * pureQuat η).re = -⟪r_v, η⟫_ℝ := by
    rw [hr_mul]
    simp only [Quaternion.re_add, Quaternion.re_smul, pureQuat_re, mul_zero,
      Quaternion.re_mul, PiLp.inner_apply, Fin.sum_univ_three, pureQuat_imI,
      pureQuat_imJ, pureQuat_imK, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  have hvec_part : quatVec (r * pureQuat η) =
      r.re • η + quatVec (pureQuat r_v * pureQuat η) := by
    rw [hr_mul, quatVec_add, quatVec_smul, quatVec_pureQuat]
  have horth_cross : ⟪r_v, quatVec (pureQuat r_v * pureQuat η)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_quatVec_pureQuat_mul_self r_v η
  have hcross_inn : ⟪r_v, quatVec (r * pureQuat η)⟫_ℝ = r.re * ⟪r_v, η⟫_ℝ := by
    rw [hvec_part, inner_add_right, inner_smul_right, horth_cross, add_zero]
  have hfd : fderiv ℝ quatLog r ((q_d : ℍ)⁻¹ * ((q : ℍ) * pureQuat η)) =
      (⟪r_v, η⟫_ℝ / sSq) • r_v +
        (θ * r.re / ‖r_v‖) • (η - (⟪r_v, η⟫_ℝ / sSq) • r_v) +
        (θ / ‖r_v‖) • quatVec (pureQuat r_v * pureQuat η) := by
    rw [← mul_assoc]
    change fderiv ℝ quatLog r (r * pureQuat η) = _
    rw [fderiv_quatLog_apply hr_norm hre1 hre2 (r * pureQuat η), hre_part, hcross_inn]
    have hvec_sq' : ‖quatVec r‖ ^ 2 = sSq := hvec_sq
    dsimp only [r_v, θ] at hvec_sq' ⊢
    rw [hsqrt, hvec_sq', hvec_part]
    have h1 : -(-⟪quatVec r, η⟫_ℝ) / (‖quatVec r‖ * ‖quatVec r‖) = ⟪quatVec r, η⟫_ℝ / sSq := by
      rw [← sq, hvec_sq']
      ring
    rw [h1]
    simp only [smul_sub, smul_add, smul_smul]
    have h2 : Real.arccos r.re / ‖quatVec r‖ * (r.re * ⟪quatVec r, η⟫_ℝ / sSq) =
        Real.arccos r.re * r.re / ‖quatVec r‖ * (⟪quatVec r, η⟫_ℝ / sSq) := by
      ring
    have h3 : Real.arccos r.re / ‖quatVec r‖ * r.re = Real.arccos r.re * r.re / ‖quatVec r‖ := by
      ring
    rw [h2, h3]
    abel
  have hproj_term : quatTangentProj q
      (((q : ℍ) * pureQuat η) * pureQuat (quatLog r)) =
      (q : ℍ) * pureQuat ((-(θ / ‖r_v‖)) • quatVec (pureQuat r_v * pureQuat η)) := by
    rw [quatTangentProj_eq_leftMul, mul_assoc, ← mul_assoc (q : ℍ)⁻¹ (q : ℍ),
      inv_mul_cancel₀ (unitQuat_ne_zero q), one_mul]
    have hlog : quatLog r = (θ / ‖r_v‖) • r_v := rfl
    rw [hlog, pureQuat_smul, Algebra.mul_smul_comm, quatVec_smul,
      quatVec_pureQuat_mul_skew η r_v, smul_neg, neg_smul]
  have hhess_eq : attRiemannianHess q_d q ((q : ℍ) * pureQuat η) =
      (q : ℍ) * pureQuat ((⟪r_v, η⟫_ℝ / sSq) • r_v +
        (θ * r.re / ‖r_v‖) • (η - (⟪r_v, η⟫_ℝ / sSq) • r_v)) := by
    simp only [attRiemannianHess, hne, ↓reduceIte]
    change quatTangentProj q (((q : ℍ) * pureQuat η) * pureQuat (quatLog r)) +
        (q : ℍ) * pureQuat (fderiv ℝ quatLog r ((q_d : ℍ)⁻¹ * ((q : ℍ) * pureQuat η))) = _
    rw [hproj_term, hfd, ← mul_add, ← pureQuat_add]
    congr 2
    simp only [neg_smul]
    abel
  rw [hhess_eq, inner_unitQuat_mul_left, inner_pureQuat, inner_add_left, inner_smul_left,
    inner_smul_left, inner_sub_left, inner_smul_left, real_inner_comm r_v η,
    real_inner_comm r_v ζ, real_inner_comm η r_v, hsqrt]
  simp only [RCLike.conj_to_real]
  ring

/-- **Symmetry of the repaired Riemannian Hessian**: for all `q` in the open hemisphere
`-1 < ((q_d : ℍ)⁻¹ * q).re` and all `v, w ∈ T_q Q`, `⟪∇²h(q)[v], w⟫ = ⟪v, ∇²h(q)[w]⟫`. -/
theorem attRiemannianHess_symmetric (q_d q : UnitQuaternion)
    (hre : -1 < ((q_d : ℍ)⁻¹ * (q : ℍ)).re)
    {v w : ℍ} (hv : isUnitQuatTangent q v) (hw : isUnitQuatTangent q w) :
    ⟪attRiemannianHess q_d q v, w⟫_ℝ = ⟪v, attRiemannianHess q_d q w⟫_ℝ := by
  by_cases hq : q = q_d
  · subst hq
    rw [attRiemannianHess_self_eq_self q hv, attRiemannianHess_self_eq_self q hw]
  · have hre2 : ((q_d : ℍ)⁻¹ * (q : ℍ)).re < 1 := unitQuat_mul_inv_re_lt_one_of_ne hq
    set η : EuclideanSpace ℝ (Fin 3) := quatVec ((q : ℍ)⁻¹ * v)
    set ζ : EuclideanSpace ℝ (Fin 3) := quatVec ((q : ℍ)⁻¹ * w)
    have hv_eq : v = (q : ℍ) * pureQuat η :=
      ((quatTangentLeftMul_eq_iff q η v).mpr ⟨hv, rfl⟩).symm
    have hw_eq : w = (q : ℍ) * pureQuat ζ :=
      ((quatTangentLeftMul_eq_iff q ζ w).mpr ⟨hw, rfl⟩).symm
    rw [hv_eq, hw_eq]
    conv_rhs => rw [real_inner_comm]
    rw [attRiemannianHess_inner_eq q_d q hre hre2 η ζ,
      attRiemannianHess_inner_eq q_d q hre hre2 ζ η, real_inner_comm ζ η]
    ring

/-- **Positive definiteness on `D = {q : d_g(q, q_d) < π/2}`** (away from the antipodal cut-locus
`(q_d⁻¹ * q).re = -1`): the repaired Riemannian Hessian is strictly positive definite on `T_q Q`
throughout the strongly geodesically convex ball. -/
theorem attRiemannianHess_pos_of_lt_pi_div_two (q_d q : UnitQuaternion)
    (hre : -1 < ((q_d : ℍ)⁻¹ * (q : ℍ)).re)
    (hD : attGeodesicDistSq q q_d < (Real.pi / 2) ^ 2)
    {v : ℍ} (hv : isUnitQuatTangent q v) (hv0 : v ≠ 0) :
    0 < ⟪attRiemannianHess q_d q v, v⟫_ℝ := by
  by_cases hq : q = q_d
  · subst hq
    rw [attRiemannianHess_self_eq_self q hv, real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv0)
  · have hdist_symm : ‖quatLog ((q_d : ℍ)⁻¹ * (q : ℍ))‖ < Real.pi / 2 := by
      have hsq : ‖quatLog ((q_d : ℍ)⁻¹ * (q : ℍ))‖ ^ 2 < (Real.pi / 2) ^ 2 := by
        rw [attGeodesicDistSq_symm, attGeodesicDistSq_def] at hD
        exact hD
      nlinarith [norm_nonneg (quatLog ((q_d : ℍ)⁻¹ * (q : ℍ))), Real.pi_pos]
    set r : ℍ := (q_d : ℍ)⁻¹ * (q : ℍ)
    have hr_norm : ‖r‖ = 1 := by simp [r]
    have hre_le : r.re ≤ 1 := by
      have hsq := normSq_eq_re_sq_add_norm_quatVec_sq r
      rw [hr_norm, one_pow] at hsq
      nlinarith [sq_nonneg ‖quatVec r‖]
    have hre2 : r.re < 1 := unitQuat_mul_inv_re_lt_one_of_ne hq
    have hvec_pos : 0 < ‖quatVec r‖ := by
      have hsq := normSq_eq_re_sq_add_norm_quatVec_sq r
      rw [hr_norm, one_pow] at hsq
      have hr1 : 0 < 1 - r.re ^ 2 := by nlinarith
      have : 0 < ‖quatVec r‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (quatVec r)]
    have hnorm_log : ‖quatLog r‖ = Real.arccos r.re := by
      have harc_nonneg : 0 ≤ Real.arccos r.re := Real.arccos_nonneg r.re
      rw [quatLog_def, norm_smul, Real.norm_of_nonneg (div_nonneg harc_nonneg hvec_pos.le),
        div_mul_cancel₀ _ hvec_pos.ne']
    have harc_lt : Real.arccos r.re < Real.pi / 2 := by rwa [← hnorm_log]
    have harc_pos : 0 < Real.arccos r.re := Real.arccos_pos.mpr hre2
    have hr_re_pos : 0 < r.re := by
      rw [← Real.cos_arccos hre.le hre_le]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harc_lt⟩
    set η : EuclideanSpace ℝ (Fin 3) := quatVec ((q : ℍ)⁻¹ * v)
    have hv_eq : v = (q : ℍ) * pureQuat η :=
      ((quatTangentLeftMul_eq_iff q η v).mpr ⟨hv, rfl⟩).symm
    have hη_ne : η ≠ 0 := by
      intro h0
      apply hv0
      rw [hv_eq, h0, pureQuat_zero, mul_zero]
    have hη_pos : 0 < ‖η‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hη_ne)
    rw [hv_eq, attRiemannianHess_inner_eq q_d q hre hre2 η η]
    have hsSq_pos : 0 < 1 - r.re ^ 2 := by
      have hsq := normSq_eq_re_sq_add_norm_quatVec_sq r
      rw [hr_norm, one_pow] at hsq
      linarith [sq_pos_of_ne_zero hvec_pos.ne']
    have hcs : ⟪η, quatVec r⟫_ℝ ^ 2 ≤ ‖η‖ ^ 2 * ‖quatVec r‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm η (quatVec r)
      have h2 := mul_self_le_mul_self (abs_nonneg _) h1
      rw [← sq, sq_abs, ← sq, mul_pow] at h2
      exact h2
    have hvec_sq : ‖quatVec r‖ ^ 2 = 1 - r.re ^ 2 := by
      have hsq := normSq_eq_re_sq_add_norm_quatVec_sq r
      rw [hr_norm, one_pow] at hsq
      linarith
    rw [hvec_sq] at hcs
    have hperp_nonneg : 0 ≤ ⟪η, η⟫_ℝ - ⟪η, quatVec r⟫_ℝ * ⟪η, quatVec r⟫_ℝ / (1 - r.re ^ 2) := by
      rw [real_inner_self_eq_norm_sq, sub_nonneg, div_le_iff₀ hsSq_pos, ← sq]
      exact hcs
    have hcoeff_pos : 0 < Real.arccos r.re * r.re / Real.sqrt (1 - r.re ^ 2) :=
      div_pos (mul_pos harc_pos hr_re_pos) (Real.sqrt_pos.mpr hsSq_pos)
    by_cases hpar : ⟪η, quatVec r⟫_ℝ = 0
    · rw [hpar, mul_zero, zero_div, zero_add, sub_zero, real_inner_self_eq_norm_sq]
      exact mul_pos hcoeff_pos hη_pos
    · have ht1 : 0 < ⟪η, quatVec r⟫_ℝ * ⟪η, quatVec r⟫_ℝ / (1 - r.re ^ 2) :=
        div_pos (mul_self_pos.mpr hpar) hsSq_pos
      have ht2 : 0 ≤ (Real.arccos r.re * r.re / Real.sqrt (1 - r.re ^ 2)) *
          (⟪η, η⟫_ℝ - ⟪η, quatVec r⟫_ℝ * ⟪η, quatVec r⟫_ℝ / (1 - r.re ^ 2)) :=
        mul_nonneg hcoeff_pos.le hperp_nonneg
      linarith

private lemma quatRetract_curve_formula (q : UnitQuaternion) {η : EuclideanSpace ℝ (Fin 3)}
    (hη : η ≠ 0) (t : ℝ) :
    (quatRetract q (t • η) : ℍ) =
      Real.cos (t * ‖η‖) • (q : ℍ) + (Real.sin (t * ‖η‖) / ‖η‖) • ((q : ℍ) * pureQuat η) := by
  have hn0 : ‖η‖ ≠ 0 := norm_ne_zero_iff.mpr hη
  have hcos : Real.cos ‖t • η‖ = Real.cos (t * ‖η‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, neg_mul, Real.cos_neg]
  have hsinc : Real.sinc ‖t • η‖ • pureQuat (t • η) =
      (Real.sin (t * ‖η‖) / ‖η‖) • pureQuat η := by
    rw [pureQuat_smul, smul_smul]
    by_cases ht0 : t = 0
    · subst ht0; simp
    · have htn : ‖t • η‖ ≠ 0 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_ne_zero (abs_ne_zero.mpr ht0) hn0
      rw [Real.sinc_of_ne_zero htn, norm_smul, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne ht0 with ht | ht
      · rw [abs_of_neg ht]
        have hsin : Real.sin (-t * ‖η‖) = -Real.sin (t * ‖η‖) := by
          rw [neg_mul, Real.sin_neg]
        rw [hsin]
        congr 1
        field_simp [hn0, ht0]
      · rw [abs_of_pos ht]
        congr 1
        field_simp [hn0, ht0]
  rw [quatRetract_coe, quatExp_def, hcos, mul_add, Algebra.mul_smul_comm, mul_one, hsinc,
    Algebra.mul_smul_comm]

/-- **Second-derivative Hessian identity**: along the canonical retraction geodesic
`γ(t) = quatRetract q (t • η)` with initial velocity `v = q * η`, the second derivative of
`attTerminalCost q_d (γ t)` at `t = 0` equals `⟪attRiemannianHess q_d q v, v⟫`. -/
theorem secondDeriv_attTerminalCost_quatRetract (q_d q : UnitQuaternion)
    (hre : -1 < ((q_d : ℍ)⁻¹ * (q : ℍ)).re) (η : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ ↦ deriv (fun s : ℝ ↦ attTerminalCost q_d (quatRetract q (s • η))) t)
      ⟪attRiemannianHess q_d q ((q : ℍ) * pureQuat η), (q : ℍ) * pureQuat η⟫_ℝ 0 := by
  by_cases hη : η = 0
  · subst hη
    simp only [smul_zero, quatRetract_zero, pureQuat_zero, mul_zero, inner_zero_right]
    have hconst : (fun t : ℝ ↦ deriv (fun _ : ℝ ↦ attTerminalCost q_d q) t) = fun _ ↦ 0 := by
      ext t; simp
    rw [hconst]
    exact hasDerivAt_const 0 0
  · have hn0 : ‖η‖ ≠ 0 := norm_ne_zero_iff.mpr hη
    let v : ℍ := (q : ℍ) * pureQuat η
    have hv_tan : isUnitQuatTangent q v := quatTangentLeftMul_isTangent q η
    let γ : ℝ → UnitQuaternion := fun t ↦ quatRetract q (t • η)
    let γ' : ℝ → ℍ := fun t ↦
      (-‖η‖ * Real.sin (t * ‖η‖)) • (q : ℍ) + Real.cos (t * ‖η‖) • v
    have hγ'_eq : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s : ℍ)) (γ' t) t := by
      intro t
      have hfun : (fun s ↦ (γ s : ℍ)) = fun s ↦
          Real.cos (s * ‖η‖) • (q : ℍ) + (Real.sin (s * ‖η‖) / ‖η‖) • v := by
        funext s
        exact quatRetract_curve_formula q hη s
      rw [hfun]
      have hlin : HasDerivAt (fun s : ℝ ↦ s * ‖η‖) ‖η‖ t := by
        simpa using (hasDerivAt_id t).mul_const ‖η‖
      have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (s * ‖η‖)) (-Real.sin (t * ‖η‖) * ‖η‖) t :=
        hlin.cos
      have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (s * ‖η‖) / ‖η‖)
          (Real.cos (t * ‖η‖) * ‖η‖ / ‖η‖) t :=
        hlin.sin.div_const ‖η‖
      have hs' : HasDerivAt (fun s : ℝ ↦ Real.sin (s * ‖η‖) / ‖η‖) (Real.cos (t * ‖η‖)) t := by
        simpa [mul_div_cancel_right₀ _ hn0] using hs
      have hsum := (hc.smul_const (q : ℍ)).add (hs'.smul_const v)
      refine hsum.congr_deriv ?_
      dsimp only [γ']
      ring_nf
    by_cases hq : q = q_d
    · subst hq
      have h_ev : ∀ᶠ t : ℝ in 𝓝 0,
          attTerminalCost q (γ t) = (1 / 2 : ℝ) * t ^ 2 * ‖η‖ ^ 2 := by
        have hball : ∀ᶠ t : ℝ in 𝓝 0, |t| < Real.pi / ‖η‖ :=
          continuous_abs.continuousAt.eventually
            (isOpen_Iio.mem_nhds (by simpa using div_pos Real.pi_pos (norm_pos_iff.mpr hη)))
        filter_upwards [hball] with t ht
        have hlt : ‖t • η‖ < Real.pi := by
          rw [norm_smul, Real.norm_eq_abs]
          exact (lt_div_iff₀ (norm_pos_iff.mpr hη)).mp ht
        simp only [attTerminalCost, γ, attGeodesicDistSq_symm]
        change (1 / 2 : ℝ) * ‖quatInvRetract q (quatRetract q (t • η))‖ ^ 2 = _
        rw [quatInvRetract_quatRetract_of_lt_pi q hlt, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs]
        ring
      have hderiv_ev : ∀ᶠ t : ℝ in 𝓝 0,
          deriv (fun s : ℝ ↦ attTerminalCost q (γ s)) t = t * ‖η‖ ^ 2 := by
        filter_upwards [eventually_eventually_nhds.mpr h_ev] with t ht
        have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 * ‖η‖ ^ 2) (t * ‖η‖ ^ 2) t := by
          have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
            simpa using hasDerivAt_pow 2 t
          simpa using ((hsq.const_mul (1 / 2 : ℝ)).mul_const (‖η‖ ^ 2))
        exact (hd.congr_of_eventuallyEq ht).deriv
      have hd0 : HasDerivAt (fun t : ℝ ↦ t * ‖η‖ ^ 2) (‖η‖ ^ 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (‖η‖ ^ 2)
      have hres := hd0.congr_of_eventuallyEq hderiv_ev
      have hrhs : ⟪attRiemannianHess q q v, v⟫_ℝ = ‖η‖ ^ 2 := by
        rw [attRiemannianHess_self_eq_self q hv_tan]
        dsimp only [v]
        rw [inner_unitQuat_mul_left, inner_pureQuat, real_inner_self_eq_norm_sq]
      rwa [hrhs]
    · have hre2 : ((q_d : ℍ)⁻¹ * (q : ℍ)).re < 1 := unitQuat_mul_inv_re_lt_one_of_ne hq
      have hcont : ContinuousAt (fun t : ℝ ↦ ((q_d : ℍ)⁻¹ * (γ t : ℍ)).re) 0 := by
        have hγc : ContinuousAt (fun t : ℝ ↦ (γ t : ℍ)) 0 := (hγ'_eq 0).continuousAt
        exact quatReCLM.continuous.continuousAt.comp
          ((ContinuousLinearMap.mul ℝ ℍ (q_d : ℍ)⁻¹).continuous.continuousAt.comp hγc)
      have hev_re : ∀ᶠ t : ℝ in 𝓝 0,
          -1 < ((q_d : ℍ)⁻¹ * (γ t : ℍ)).re ∧ ((q_d : ℍ)⁻¹ * (γ t : ℍ)).re < 1 := by
        refine (hcont.eventually (isOpen_Ioi.mem_nhds (by simpa [γ] using hre))).and
          (hcont.eventually (isOpen_Iio.mem_nhds (by simpa [γ] using hre2)))
      have hderiv_ev : ∀ᶠ t : ℝ in 𝓝 0,
          deriv (fun s : ℝ ↦ attTerminalCost q_d (γ s)) t =
            ⟪attRiemannianGrad q_d (γ t), γ' t⟫_ℝ := by
        filter_upwards [hev_re] with t ⟨ht1, ht2⟩
        have hshift_γ : HasDerivAt (fun s ↦ (γ (t + s) : ℍ)) (γ' t) 0 := by
          have had : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add t
          simpa [Function.comp_def] using (hγ'_eq t).scomp_of_eq 0 had (by ring)
        have hgrad_t : HasDerivAt (fun s ↦ attTerminalCost q_d (γ (t + s)))
            ⟪attRiemannianGrad q_d (γ t), γ' t⟫_ℝ 0 :=
          hasDerivAt_attTerminalCost q_d (γ t) ht1 (by simp) hshift_γ
        have hsub : HasDerivAt (fun u : ℝ ↦ u - t) 1 t := by
          simpa using (hasDerivAt_id t).sub_const t
        have h00 : HasDerivAt (fun u ↦ attTerminalCost q_d (γ (t + (u - t))))
            ⟪attRiemannianGrad q_d (γ t), γ' t⟫_ℝ t := by
          simpa [Function.comp_def] using hgrad_t.scomp_of_eq t hsub (sub_self t).symm
        have h01 : HasDerivAt (fun s ↦ attTerminalCost q_d (γ s))
            ⟪attRiemannianGrad q_d (γ t), γ' t⟫_ℝ t := by
          simpa [add_sub_cancel] using h00
        exact h01.deriv
      have hγ0 : γ 0 = q := by simp [γ]
      have hγd0 : HasDerivAt (fun t ↦ (γ t : ℍ)) v 0 := by
        simpa [γ', v] using hγ'_eq 0
      obtain ⟨w, hw_deriv, hw_proj⟩ :=
        attRiemannianHess_eq_proj_deriv_grad q_d q hre hγ0 hγd0
      have hγ'_deriv : HasDerivAt γ' (-(‖η‖ ^ 2) • (q : ℍ)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ t * ‖η‖) ‖η‖ 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const ‖η‖
        have hs : HasDerivAt (fun t : ℝ ↦ -‖η‖ * Real.sin (t * ‖η‖))
            (-‖η‖ * (Real.cos (0 * ‖η‖) * ‖η‖)) 0 :=
          hlin.sin.const_mul (-‖η‖)
        have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (t * ‖η‖))
            (-Real.sin (0 * ‖η‖) * ‖η‖) 0 :=
          hlin.cos
        have hsum := (hs.smul_const (q : ℍ)).add (hc.smul_const v)
        refine hsum.congr_deriv ?_
        simp only [zero_mul, Real.cos_zero, Real.sin_zero, neg_zero, zero_smul, add_zero]
        congr 1
        ring
      have hinner_d : HasDerivAt (fun t ↦ ⟪attRiemannianGrad q_d (γ t), γ' t⟫_ℝ)
          (⟪w, v⟫_ℝ + ⟪attRiemannianGrad q_d q, -(‖η‖ ^ 2) • (q : ℍ)⟫_ℝ) 0 := by
        have hγ'0 : γ' 0 = v := by simp [γ']
        simpa [hγ0, hγ'0, add_comm] using hw_deriv.inner ℝ hγ'_deriv
      have horth1 : ⟪attRiemannianGrad q_d q, -(‖η‖ ^ 2) • (q : ℍ)⟫_ℝ = 0 := by
        rw [inner_smul_right, attRiemannianGrad_isTangent q_d q, mul_zero]
      have horth2 : ⟪w, v⟫_ℝ = ⟪attRiemannianHess q_d q v, v⟫_ℝ := by
        rw [isUnitQuatTangent_def] at hv_tan
        have hqv : ⟪(q : ℍ), v⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact hv_tan
        rw [← hw_proj, quatTangentProj_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          hqv, mul_zero, sub_zero]
      rw [horth1, add_zero, horth2] at hinner_d
      exact hinner_d.congr_of_eventuallyEq hderiv_ev

/-- **Concrete intended-domain non-vacuity witness**: an explicit non-degenerate constrained
attitude guidance configuration on `UnitQuaternion = S³ ⊂ H` where the initial state lies inside the
strongly geodesically convex domain `D = {q : d_g(q, q_d) < π/2}`, the keep-out cone constraint is
strictly satisfied, and the linearized keep-out differential `S_i^k` is nonzero. -/
theorem attitude_guidance_concrete_nonvacuity :
    let q₀ : UnitQuaternion := ⟨1, by simp⟩
    let q_d : UnitQuaternion := unitQuatExp ((Real.pi / 4) • EuclideanSpace.single 0 1)
    let y_b : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let t_o : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let θ_max : ℝ := Real.pi / 6
    attGeodesicDistSq q₀ q_d < (Real.pi / 2) ^ 2 ∧
    attKeepOut t_o y_b θ_max q₀ ≤ 0 ∧
    attLinConState t_o y_b q₀ (pureQuat (EuclideanSpace.single 0 1)) ≠ 0 := by
  intro q₀ q_d y_b t_o θ_max
  have hnorm_e0 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
    simp [PiLp.norm_single]
  have hnorm_ω : ‖(Real.pi / 4) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = Real.pi / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm_e0, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [attGeodesicDistSq, q₀, q_d]
    rw [unitQuatExp_coe]
    simp only [inv_one, one_mul]
    rw [quatLog_quatExp_of_lt_pi (by linarith [Real.pi_pos]), hnorm_ω]
    nlinarith [Real.pi_pos]
  · dsimp only [attKeepOut, q₀, y_b, t_o, θ_max]
    rw [quatRotate_def]
    simp only [inv_one, one_mul, mul_one]
    have hinner0 : ⟪pureQuat (EuclideanSpace.single (1 : Fin 3) 1),
        pureQuat (EuclideanSpace.single (2 : Fin 3) 1)⟫_ℝ = 0 := by
      rw [inner_pureQuat, EuclideanSpace.inner_single_left]
      simp [EuclideanSpace.single]
    rw [hinner0, Real.cos_pi_div_six]
    have hsqrt : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    linarith
  · dsimp only [attLinConState, q₀, y_b, t_o]
    rw [quatCommutator_def]
    simp only [inv_one, one_mul, mul_one]
    have hcomm : pureQuat (EuclideanSpace.single (0 : Fin 3) 1) *
        pureQuat (EuclideanSpace.single (2 : Fin 3) 1) -
        pureQuat (EuclideanSpace.single (2 : Fin 3) 1) *
        pureQuat (EuclideanSpace.single (0 : Fin 3) 1) =
        (-2 : ℝ) • pureQuat (EuclideanSpace.single (1 : Fin 3) 1) := by
      (apply QuaternionAlgebra.ext <;> simp [EuclideanSpace.single, Fin.isValue]); ring
    rw [hcomm, inner_smul_right, inner_pureQuat, EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single]

end AttitudeGuidance

end
end

end Papers.arxiv_2503_12711

