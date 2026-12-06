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


public import Papers.arxiv_2509_08072.DensityEstimates

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Velocity-Ball Gradient Decay Estimates for Perturbed Flows (`arXiv:2509.08072v1`)

Uniform-in-$c$ ($1 \le c \le \infty$) $(1 + t)^{-1}$ $L^1$ and $(1 + t)^{-4}$ $L^\infty$ spatial
gradient decay bounds via the relativistic velocity-ball change of variables.

## Main declarations

- `integral_norm_fderiv_momentumAverage_le_inv_time`: positive-time $t^{-1}$ $L^1$ gradient decay
  with explicit constant `20`.
- `gradDensitySupConst`, `gradDensitySupConst_pos`: explicit $(1 + t)^{-4}$ $L^\infty$ gradient
  constant.
- `norm_fderiv_momentumAverage_perturbedFlowDist_le`,
  `norm_fderiv_momentumAverage_perturbedFlowDist_le_of_isSmallInitialData`,
  `integral_norm_fderiv_momentumAverage_le_of_isSmallInitialData`: global $(1 + t)^{-4}$ $L^\infty$
  and $(1 + t)^{-1}$ $L^1$ spatial gradient decay estimates.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
- Section 3.3 (Proposition 3.10, `(3.16)`--`(3.17)`, `(3.19)`).

## Formalization notes

In eq. `(3.16)` of Proposition 3.10, the displayed statement writes
literal inequality $\le t^{-1}(\dots)$, whereas the proof derives $\lesssim t^{-1}(\dots)$
(including a combinatorial factor $5$ from differentiating $\gamma_c^5$); formalized with explicit
universal constant `20` in `integral_norm_fderiv_momentumAverage_le_inv_time`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 4. Velocity-Ball Change of Variables and $(1 + t)^{-4}$ Gradient Decay -/

section VelocityBallGradientDecay

private lemma jb_pow_mul_neg_rpow_le (p : E3) {n k : ℕ} (hnk : n ≤ k) :
    TauCeti.PDE.japaneseBracket p ^ n * TauCeti.PDE.japaneseBracket p ^ (-(k : ℝ)) ≤
      TauCeti.PDE.japaneseBracket p ^ (-((k - n : ℕ) : ℝ)) := by
  have hp := TauCeti.PDE.japaneseBracket_pos p
  rw [Real.rpow_neg hp.le, Real.rpow_neg hp.le, Real.rpow_natCast, Real.rpow_natCast,
    mul_inv_le_iff₀ (pow_pos hp k)]
  exact le_of_eq (by
    rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hp.ne'), ← pow_add, Nat.sub_add_cancel hnk])

private lemma one_sub_invSpeedSq_pos_and_lorentz {c : WithTop ℝ} {q : E3}
    (hq : q ∈ KineticTransport.velocityRange c) :
    0 < 1 - KineticTransport.invSpeedSq c * ‖q‖ ^ 2 ∧
      KineticTransport.lorentzFactor c (KineticTransport.relativisticVelocityInv c q) =
        (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖q‖ ^ 2))⁻¹ := by
  have hpos : 0 < 1 - KineticTransport.invSpeedSq c * ‖q‖ ^ 2 := by
    cases c with
    | top => simp
    | coe r =>
      rw [KineticTransport.velocityRange_coe, Metric.mem_ball, dist_zero_right] at hq
      have hr0 : 0 < r := (norm_nonneg q).trans_lt hq
      have h1 : (r⁻¹ * ‖q‖) ^ 2 < 1 ^ 2 :=
        pow_lt_pow_left₀ (by rwa [inv_mul_lt_iff₀ hr0, mul_one]) (by positivity) two_ne_zero
      rw [KineticTransport.invSpeedSq_coe]; linarith
  set u := Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖q‖ ^ 2)
  have hu : 0 < u := Real.sqrt_pos.mpr hpos
  have hu_sq : u ^ 2 = 1 - KineticTransport.invSpeedSq c * ‖q‖ ^ 2 := Real.sq_sqrt hpos.le
  refine ⟨hpos, ?_⟩
  rw [KineticTransport.lorentzFactor_apply, KineticTransport.relativisticVelocityInv_apply,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le), mul_pow,
    show 1 + KineticTransport.invSpeedSq c * (u⁻¹ ^ 2 * ‖q‖ ^ 2) = u⁻¹ ^ 2 by
      field_simp [hu.ne']; linarith,
    Real.sqrt_sq (inv_nonneg.mpr hu.le)]

private lemma hasFDerivAt_inv_sqrt_pow_five {c : WithTop ℝ} {q : E3}
    (hq : q ∈ KineticTransport.velocityRange c) :
    HasFDerivAt
      (fun y : E3 ↦ (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖y‖ ^ 2))⁻¹ ^ 5)
      ((5 * KineticTransport.invSpeedSq c *
        (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖q‖ ^ 2))⁻¹ ^ 7) • innerSL ℝ q) q := by
  set a := KineticTransport.invSpeedSq c
  have hpos : 0 < 1 - a * ‖q‖ ^ 2 := (one_sub_invSpeedSq_pos_and_lorentz hq).1
  set u := Real.sqrt (1 - a * ‖q‖ ^ 2)
  have hu0 : u ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hinner : HasFDerivAt (fun y : E3 ↦ 1 - a * ⟪y, y⟫) ((-2 * a) • innerSL ℝ q) q := by
    refine ((hasFDerivAt_const (1 : ℝ) q).sub
      (((hasFDerivAt_id q).inner ℝ (hasFDerivAt_id q)).const_mul a)).congr_fderiv ?_
    ext h; simp only [sub_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      innerSL_apply_apply, id_eq, smul_eq_mul, real_inner_comm]; ring
  have hne : 1 - a * ⟪q, q⟫ ≠ 0 := by rw [real_inner_self_eq_norm_sq]; exact hpos.ne'
  have hu0' : Real.sqrt (1 - a * ⟪q, q⟫) ≠ 0 := by rw [real_inner_self_eq_norm_sq]; exact hu0
  have hinv : HasFDerivAt (fun y : E3 ↦ (Real.sqrt (1 - a * ‖y‖ ^ 2))⁻¹)
      ((a / u ^ 3) • innerSL ℝ q) q := by
    rw [show (fun y : E3 ↦ (Real.sqrt (1 - a * ‖y‖ ^ 2))⁻¹) =
      fun y : E3 ↦ (Real.sqrt (1 - a * ⟪y, y⟫))⁻¹ from
        funext fun y ↦ by rw [real_inner_self_eq_norm_sq]]
    refine ((hasFDerivAt_inv hu0').comp q (HasFDerivAt.sqrt hinner hne)).congr_fderiv ?_
    ext h; simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, smul_eq_mul,
      show Real.sqrt (1 - a * ⟪q, q⟫) = u by dsimp [u]; rw [real_inner_self_eq_norm_sq]]
    field_simp [hu0]
  refine (hinv.pow 5).congr_fderiv ?_
  ext h; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  change (5 : ℝ) * u⁻¹ ^ (5 - 1) * (a / u ^ 3 * ⟪q, h⟫) = 5 * a * u⁻¹ ^ 7 * ⟪q, h⟫
  rw [show (5 - 1 : ℕ) = 4 by norm_num]; field_simp [hu0]

private lemma norm_fderiv_relativisticVelocityInv_le {c : WithTop ℝ} {q : E3}
    (hq : q ∈ KineticTransport.velocityRange c) :
    ‖fderiv ℝ (KineticTransport.relativisticVelocityInv c) q‖ ≤
      KineticTransport.lorentzFactor c (KineticTransport.relativisticVelocityInv c q) ^ 3 := by
  obtain ⟨_, hγ_eq⟩ := one_sub_invSpeedSq_pos_and_lorentz hq
  set p := KineticTransport.relativisticVelocityInv c q
  set γ := KineticTransport.lorentzFactor c p
  have hγ_pos : 0 < γ := KineticTransport.lorentzFactor_pos c p
  have hq_norm : ‖q‖ = γ⁻¹ * ‖p‖ := by
    have hv := KineticTransport.relativisticVelocity_relativisticVelocityInv hq
    rw [KineticTransport.relativisticVelocity_apply] at hv
    rw [← hv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le)]
  rw [(KineticTransport.hasFDerivAt_relativisticVelocityInv hq).fderiv,
    show Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖q‖ ^ 2) = γ⁻¹ by rw [hγ_eq, inv_inv],
    inv_inv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have h1 : ‖γ • h‖ = γ * ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg hγ_pos.le]
  have hc_nn : 0 ≤ KineticTransport.invSpeedSq c / γ⁻¹ ^ 3 :=
    div_nonneg (KineticTransport.invSpeedSq_nonneg c) (by positivity)
  have h2 : ‖(KineticTransport.invSpeedSq c / γ⁻¹ ^ 3) • (⟪q, h⟫ • q)‖ ≤
      KineticTransport.invSpeedSq c * γ * ‖p‖ ^ 2 * ‖h‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hc_nn, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (abs_real_inner_le_norm q h) (norm_nonneg q)) hc_nn).trans_eq
        (by rw [hq_norm]; field_simp [hγ_pos.ne'])
  calc ‖γ • h + (KineticTransport.invSpeedSq c / γ⁻¹ ^ 3) • (⟪q, h⟫ • q)‖
      ≤ γ * ‖h‖ + KineticTransport.invSpeedSq c * γ * ‖p‖ ^ 2 * ‖h‖ :=
        (norm_add_le _ _).trans (by linarith)
    _ = γ * (1 + KineticTransport.invSpeedSq c * ‖p‖ ^ 2) * ‖h‖ := by ring
    _ = γ ^ 3 * ‖h‖ := by rw [← KineticTransport.lorentzFactor_sq]; ring

private lemma lorentz_pow_mul_jb_neg_eight {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c) (p : E3) :
    (KineticTransport.lorentzFactor c p ^ 8 * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) ≤ 1) ∧
    (KineticTransport.lorentzFactor c p ^ 6 * ‖p‖ *
      TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) ≤ 1) ∧
    (KineticTransport.lorentzFactor c p ^ 3 * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) ≤
      TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)) ∧
    (KineticTransport.lorentzFactor c p * ‖p‖ * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) ≤
      TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)) := by
  have hγ_jb := KineticTransport.lorentzFactor_le_japaneseBracket hc p
  have hγ_nn := (KineticTransport.lorentzFactor_pos c p).le
  have hp1 := TauCeti.PDE.one_le_japaneseBracket p
  have hp_norm := TauCeti.PDE.norm_le_japaneseBracket p
  have hp8_nn : 0 ≤ TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) :=
    Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos p).le _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ_nn hγ_jb 8) hp8_nn).trans
      (jb_pow_mul_neg_rpow_le p le_rfl)
  · have h61 : KineticTransport.lorentzFactor c p ^ 6 * ‖p‖ ≤ TauCeti.PDE.japaneseBracket p ^ 8 :=
      ((mul_le_mul (pow_le_pow_left₀ hγ_nn hγ_jb 6) hp_norm (norm_nonneg p)
        (by positivity)).trans_eq (by ring)).trans (pow_le_pow_right₀ hp1 (by norm_num : 7 ≤ 8))
    simpa using (mul_le_mul_of_nonneg_right h61 hp8_nn).trans (jb_pow_mul_neg_rpow_le p le_rfl)
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ_nn hγ_jb 3) hp8_nn).trans (by
      simpa using jb_pow_mul_neg_rpow_le p (n := 3) (k := 8) (by norm_num))
  · have h11 : KineticTransport.lorentzFactor c p * ‖p‖ ≤ TauCeti.PDE.japaneseBracket p ^ 3 :=
      ((mul_le_mul hγ_jb hp_norm (norm_nonneg p)
        (TauCeti.PDE.japaneseBracket_nonneg p)).trans_eq (by ring)).trans
        (pow_le_pow_right₀ hp1 (by norm_num : 2 ≤ 3))
    exact (mul_le_mul_of_nonneg_right h11 hp8_nn).trans (by
      simpa using jb_pow_mul_neg_rpow_le p (n := 3) (k := 8) (by norm_num))

private lemma aestronglyMeasurable_indicator_preimage_vr {V : Type*} [NormedAddCommGroup V]
    {c : WithTop ℝ} {t : ℝ} (x : E3) {H : E3 → E3 → V}
    (hH : ContinuousOn (fun z : E3 ↦ H z (t⁻¹ • (x - z)))
      ((fun z : E3 ↦ t⁻¹ • (x - z)) ⁻¹' KineticTransport.velocityRange c)) :
    AEStronglyMeasurable
      (fun z : E3 ↦ (KineticTransport.velocityRange c).indicator (H z) (t⁻¹ • (x - z))) volume := by
  let U := (fun z : E3 ↦ t⁻¹ • (x - z)) ⁻¹' KineticTransport.velocityRange c
  have hU : IsOpen U := (KineticTransport.isOpen_velocityRange c).preimage
    ((continuous_const.sub continuous_id).const_smul t⁻¹)
  have heq : (fun z : E3 ↦ (KineticTransport.velocityRange c).indicator (H z) (t⁻¹ • (x - z))) =
      U.indicator (fun z ↦ H z (t⁻¹ • (x - z))) := funext fun z ↦ by
    by_cases hz : z ∈ U
    · simp [Set.indicator_of_mem hz, show t⁻¹ • (x - z) ∈ KineticTransport.velocityRange c from hz]
    · simp [Set.indicator_of_notMem hz,
        show t⁻¹ • (x - z) ∉ KineticTransport.velocityRange c from hz]
  rw [heq]
  exact (aestronglyMeasurable_indicator_iff hU.measurableSet).mpr
    (hH.aestronglyMeasurable hU.measurableSet)

private lemma continuousOn_inv_sqrt_and_velInv (c : WithTop ℝ) (t : ℝ) (x : E3) :
    let U := (fun z : E3 ↦ t⁻¹ • (x - z)) ⁻¹' KineticTransport.velocityRange c
    ContinuousOn (fun z : E3 ↦
        (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖t⁻¹ • (x - z)‖ ^ 2))⁻¹) U ∧
    ContinuousOn (fun z : E3 ↦
        KineticTransport.relativisticVelocityInv c (t⁻¹ • (x - z))) U := by
  have hq : Continuous (fun z : E3 ↦ t⁻¹ • (x - z)) :=
    (continuous_const.sub continuous_id).const_smul t⁻¹
  have hu : ContinuousOn (fun z : E3 ↦
      (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖t⁻¹ • (x - z)‖ ^ 2))⁻¹)
      ((fun z : E3 ↦ t⁻¹ • (x - z)) ⁻¹' KineticTransport.velocityRange c) :=
    (Continuous.sqrt (continuous_const.sub
      (continuous_const.mul (hq.norm.pow 2)))).continuousOn.inv₀
        fun z hz ↦ (Real.sqrt_pos.mpr (one_sub_invSpeedSq_pos_and_lorentz hz).1).ne'
  exact ⟨hu, hu.smul hq.continuousOn⟩

private lemma norm_inv_time_integrand_dom {c : WithTop ℝ} {α η₀ s : ℝ}
    (hα : 1 < α) (hη : η₀ ≤ α) (hs : 3 < s)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    {B₀ : ℝ} (hB₀ : ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 * |f₀ x p| ≤ B₀ ∧
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 *
        ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B₀)
    {t : ℝ} (ht : 0 < t) :
    let K_w := (2 + 4 * α / (α - 1)) ^ (s + 8) * max B₀ 0
    (∀ z p : E3, |wavePullbackDist c E f₀ t z p| ≤
        K_w * TauCeti.PDE.japaneseBracket z ^ (-s) * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ)) ∧
    (∀ z p : E3, ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (z, p))‖ ≤
        K_w * TauCeti.PDE.japaneseBracket z ^ (-s) * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ)) := by
  have hs0 : 0 ≤ s := by linarith
  have h8 : (8 : ℝ) = (8 : ℕ) := rfl
  refine ⟨fun z p ↦ ?_, fun z p ↦ ?_⟩
  · simpa [wavePullbackDist_apply] using (japaneseBracket_mul_wavePullback_le (s := s) (r := 8)
      hα hη hs0 (by norm_num) hE c ht.le (H := f₀)
      (fun u v ↦ by rw [h8, Real.rpow_natCast, Real.norm_eq_abs]; exact (hB₀ u v).1) z p).2
  · simpa only [Prod.mk.eta] using (japaneseBracket_mul_wavePullback_le (s := s) (r := 8)
      hα hη hs0 (by norm_num) hE c ht.le (H := fun u v ↦ fderiv ℝ (Function.uncurry f₀) (u, v))
      (fun u v ↦ by rw [h8, Real.rpow_natCast]; exact (hB₀ u v).2) z p).2

private def velBallKernel {c : WithTop ℝ} {E : ℝ → E3 → E3} {f₀ : E3 → E3 → ℝ}
    (t : ℝ) (z q : E3) : ℝ :=
  (KineticTransport.velocityRange c).indicator
    (fun q' ↦ (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖q'‖ ^ 2))⁻¹ ^ 5 *
      wavePullbackDist c E f₀ t z (KineticTransport.relativisticVelocityInv c q')) q

private def velBallKernelDeriv {c : WithTop ℝ} {E : ℝ → E3 → E3}
    {f₀ : E3 → E3 → ℝ} (t : ℝ) (z q : E3) : E3 →L[ℝ] ℝ :=
  (KineticTransport.velocityRange c).indicator
    (fun q' ↦ ((5 * KineticTransport.invSpeedSq c *
        (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖q'‖ ^ 2))⁻¹ ^ 7) • innerSL ℝ q').smulRight
        (wavePullbackDist c E f₀ t z (KineticTransport.relativisticVelocityInv c q')) +
      (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖q'‖ ^ 2))⁻¹ ^ 5 •
        ((fderiv ℝ (fun p' ↦ wavePullbackDist c E f₀ t z p')
            (KineticTransport.relativisticVelocityInv c q')).comp
          (fderiv ℝ (KineticTransport.relativisticVelocityInv c) q'))) q

private lemma velBallKernel_bound_vr {c : WithTop ℝ} {α η₀ s B₀ t : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη : η₀ ≤ α)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hB₀ : ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 * |f₀ x p| ≤ B₀ ∧
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 *
        ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B₀)
    (ht : 0 < t) (z : E3) {q : E3} (hq : q ∈ KineticTransport.velocityRange c) :
    ‖velBallKernel (c := c) (E := E) (f₀ := f₀) t z q‖ ≤
      ((2 + 4 * α / (α - 1)) ^ (s + 8) * max B₀ 0 * TauCeti.PDE.japaneseBracket z ^ (-s)) *
        (1 - KineticTransport.invSpeedSq c * ‖q‖ ^ 2) ^ (3 / 2 : ℝ) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hz_pos := TauCeti.PDE.japaneseBracket_pos z
  obtain ⟨hg_val, _⟩ := norm_inv_time_integrand_dom (c := c) hα hη hs hE hB₀ ht
  obtain ⟨hpos, hγ_eq⟩ := one_sub_invSpeedSq_pos_and_lorentz hq
  set p := KineticTransport.relativisticVelocityInv c q
  set γ := KineticTransport.lorentzFactor c p
  have hγ_pos : 0 < γ := KineticTransport.lorentzFactor_pos c p
  have hp8 : TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) ≤ γ⁻¹ ^ 8 := by
    rw [Real.rpow_neg (TauCeti.PDE.japaneseBracket_nonneg p), show (8 : ℝ) = (8 : ℕ) from rfl,
      Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (TauCeti.PDE.japaneseBracket_nonneg p))
      (inv_anti₀ hγ_pos (KineticTransport.lorentzFactor_le_japaneseBracket hc p)) 8
  have hu_rpow : (1 - KineticTransport.invSpeedSq c * ‖q‖ ^ 2) ^ (3 / 2 : ℝ) = γ⁻¹ ^ 3 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul hpos.le,
      Real.rpow_natCast, ← Real.sqrt_eq_rpow, show Real.sqrt _ = γ⁻¹ by rw [hγ_eq, inv_inv]]
  dsimp only [velBallKernel]
  rw [Set.indicator_of_mem hq, Real.norm_eq_abs, abs_mul, ← hγ_eq, abs_of_pos (pow_pos hγ_pos 5),
    hu_rpow]
  have hK_nn : 0 ≤ (2 + 4 * α / (α - 1)) ^ (s + 8) * max B₀ 0 *
      TauCeti.PDE.japaneseBracket z ^ (-s) := by positivity
  exact (mul_le_mul_of_nonneg_left ((hg_val z p).trans (mul_le_mul_of_nonneg_left hp8 hK_nn))
    (pow_nonneg hγ_pos.le 5)).trans_eq (by field_simp [hγ_pos.ne'])

private lemma velBallKernel_hasFDerivAt {c : WithTop ℝ} {α η₀ s B₀ t : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη : η₀ ≤ α)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hB₀ : ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 * |f₀ x p| ≤ B₀ ∧
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 *
        ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B₀)
    (ht : 0 < t) (z q : E3) :
    HasFDerivAt (velBallKernel (c := c) (E := E) (f₀ := f₀) t z)
      (velBallKernelDeriv (c := c) (E := E) (f₀ := f₀) t z q) q := by
  by_cases hq : q ∈ KineticTransport.velocityRange c
  · dsimp only [velBallKernelDeriv]; rw [Set.indicator_of_mem hq]
    have hmul : HasFDerivAt
        (fun q' : E3 ↦ (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖q'‖ ^ 2))⁻¹ ^ 5 *
          wavePullbackDist c E f₀ t z (KineticTransport.relativisticVelocityInv c q'))
        (((5 * KineticTransport.invSpeedSq c *
            (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖q‖ ^ 2))⁻¹ ^ 7) •
            innerSL ℝ q).smulRight
            (wavePullbackDist c E f₀ t z (KineticTransport.relativisticVelocityInv c q)) +
          (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖q‖ ^ 2))⁻¹ ^ 5 •
            ((fderiv ℝ (fun p' ↦ wavePullbackDist c E f₀ t z p')
                (KineticTransport.relativisticVelocityInv c q)).comp
              (fderiv ℝ (KineticTransport.relativisticVelocityInv c) q))) q :=
      ((hasFDerivAt_inv_sqrt_pow_five hq).mul
        (((hasFDerivAt_wavePullbackDist_snd hE.isCompactBoundedForceField c hf₀ t z _
          ).differentiableAt.hasFDerivAt).comp q
          (KineticTransport.hasFDerivAt_relativisticVelocityInv
            hq).differentiableAt.hasFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by
          simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Function.comp_apply,
            smul_eq_mul]
          ring)
    exact hmul.congr_of_eventuallyEq (Eventually.mono
      ((KineticTransport.isOpen_velocityRange c).mem_nhds hq) fun q' hq' ↦
        Set.indicator_of_mem hq' _)
  · dsimp only [velBallKernelDeriv]; rw [Set.indicator_of_notMem hq]
    exact KineticTransport.hasFDerivAt_zeroExtend_velocityRange
      (fun q' hq' ↦ Set.indicator_of_notMem hq' _)
      (fun q' hq' ↦ velBallKernel_bound_vr hc hα hs hη hE hB₀ ht z hq') hq

private lemma norm_velBallKernelDeriv_vr_le {c : WithTop ℝ} {α η₀ : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀)) {t : ℝ} (ht : 0 ≤ t) (z : E3) {q : E3}
    (hq : q ∈ KineticTransport.velocityRange c) :
    let p := KineticTransport.relativisticVelocityInv c q
    let γ := KineticTransport.lorentzFactor c p
    ‖velBallKernelDeriv (c := c) (E := E) (f₀ := f₀) t z q‖ ≤
      2 * γ ^ 8 * ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (z, p))‖ +
        5 * KineticTransport.invSpeedSq c * γ ^ 6 * ‖p‖ * |wavePullbackDist c E f₀ t z p| := by
  obtain ⟨_, hγ_eq⟩ := one_sub_invSpeedSq_pos_and_lorentz hq
  set p := KineticTransport.relativisticVelocityInv c q
  set γ := KineticTransport.lorentzFactor c p
  have hγ_pos : 0 < γ := KineticTransport.lorentzFactor_pos c p
  have ha_nn : 0 ≤ KineticTransport.invSpeedSq c := KineticTransport.invSpeedSq_nonneg c
  have hq_norm : ‖q‖ = γ⁻¹ * ‖p‖ := by
    have hv := KineticTransport.relativisticVelocity_relativisticVelocityInv hq
    rw [KineticTransport.relativisticVelocity_apply] at hv
    rw [← hv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le)]
  dsimp only [velBallKernelDeriv]; rw [Set.indicator_of_mem hq, ← hγ_eq]
  have ht1 : ‖((5 * KineticTransport.invSpeedSq c * γ ^ 7) • innerSL ℝ q).smulRight
      (wavePullbackDist c E f₀ t z p)‖ ≤
      5 * KineticTransport.invSpeedSq c * γ ^ 6 * ‖p‖ * |wavePullbackDist c E f₀ t z p| := by
    have hc_nn : 0 ≤ 5 * KineticTransport.invSpeedSq c * γ ^ 7 := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul, Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_of_nonneg hc_nn]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_real_inner_le_norm q v) hc_nn) (abs_nonneg _)).trans_eq
      (by rw [hq_norm]; field_simp [hγ_pos.ne'])
  have ht2 : ‖γ ^ 5 • ((fderiv ℝ (fun p' ↦ wavePullbackDist c E f₀ t z p') p).comp
      (fderiv ℝ (KineticTransport.relativisticVelocityInv c) q))‖ ≤
      2 * γ ^ 8 * ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (z, p))‖ := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hγ_pos.le 5)]
    have hdv_le := norm_fderiv_relativisticVelocityInv_le hq
    have hg_le := (norm_fderiv_wavePullbackDist_axis_le hE.isCompactBoundedForceField c hf₀ z p
      (norm_fderiv_finiteWaveOpInv_le hc hα hη hsmall hE ht (z, p))).2
    exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hg_le hdv_le (norm_nonneg _) (by positivity)))
      (pow_nonneg hγ_pos.le 5)).trans_eq (by ring)
  exact (norm_add_le _ _).trans (by linarith)

private lemma aesm_velBallKernelDeriv_preimage {c : WithTop ℝ} {E : ℝ → E3 → E3}
    (hE_cb : IsCompactBoundedForceField E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀)) (t : ℝ) (x : E3) :
    AEStronglyMeasurable
      (fun z : E3 ↦ t⁻¹ • velBallKernelDeriv (c := c) (E := E) (f₀ := f₀) t z (t⁻¹ • (x - z)))
      volume := by
  let U : Set E3 := (fun z : E3 ↦ t⁻¹ • (x - z)) ⁻¹' KineticTransport.velocityRange c
  obtain ⟨hu, hp⟩ := continuousOn_inv_sqrt_and_velInv c t x
  have hq : Continuous (fun z : E3 ↦ t⁻¹ • (x - z)) :=
    (continuous_const.sub continuous_id).const_smul t⁻¹
  let L_r := ContinuousLinearMap.inr ℝ E3 E3
  have hd_snd : ContinuousOn (fun z : E3 ↦ fderiv ℝ (fun p' ↦ wavePullbackDist c E f₀ t z p')
      (KineticTransport.relativisticVelocityInv c (t⁻¹ • (x - z)))) U :=
    (((ContinuousLinearMap.compL ℝ E3 (E3 × E3) ℝ).flip L_r).continuous.comp_continuousOn
      (((hf₀.continuous_fderiv one_ne_zero).comp_continuousOn
        ((contDiff_finiteWaveOpInv hE_cb c t).continuous.comp_continuousOn
          (continuousOn_id.prodMk hp))).clm_comp
        (((contDiff_finiteWaveOpInv hE_cb c t).continuous_fderiv one_ne_zero).comp_continuousOn
          (continuousOn_id.prodMk hp)))).congr fun z _ ↦
      (hasFDerivAt_wavePullbackDist_snd hE_cb c hf₀ t z _).fderiv
  have hdv_inv : ContinuousOn (fun z : E3 ↦
      fderiv ℝ (KineticTransport.relativisticVelocityInv c) (t⁻¹ • (x - z))) U := by
    let G_inv : E3 → (E3 →L[ℝ] E3) := fun z ↦
      (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖t⁻¹ • (x - z)‖ ^ 2))⁻¹ •
          ContinuousLinearMap.id ℝ E3 +
        (KineticTransport.invSpeedSq c *
          (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖t⁻¹ • (x - z)‖ ^ 2))⁻¹ ^ 3) •
          ((innerSL ℝ (t⁻¹ • (x - z))).smulRight (t⁻¹ • (x - z)))
    have hG_cont : ContinuousOn G_inv U :=
      (hu.smul continuousOn_const).add (((continuousOn_const.mul (hu.pow 3)).smul
        ((((ContinuousLinearMap.smulRightL ℝ E3 E3).comp (innerSL ℝ)).continuous.comp
          hq).continuousOn.clm_apply hq.continuousOn)))
    exact hG_cont.congr fun z hz ↦ by
      rw [(KineticTransport.hasFDerivAt_relativisticVelocityInv hz).fderiv]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      dsimp only [G_inv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, div_eq_mul_inv, inv_pow, smul_smul]
  have hterm1 : ContinuousOn (fun z : E3 ↦
      ((5 * KineticTransport.invSpeedSq c *
          (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖t⁻¹ • (x - z)‖ ^ 2))⁻¹ ^ 7) •
          innerSL ℝ (t⁻¹ • (x - z))).smulRight
        (wavePullbackDist c E f₀ t z (KineticTransport.relativisticVelocityInv c (t⁻¹ • (x - z)))))
      U :=
    ((ContinuousLinearMap.smulRightL ℝ E3 ℝ).continuous.comp_continuousOn
      (((continuousOn_const : ContinuousOn (fun _ : E3 ↦ 5 * KineticTransport.invSpeedSq c) U).mul
        (hu.pow 7)).smul ((innerSL ℝ).continuous.comp hq).continuousOn)).clm_apply
      (hf₀.continuous.comp_continuousOn
        ((contDiff_finiteWaveOpInv hE_cb c t).continuous.comp_continuousOn
          (continuousOn_id.prodMk hp)))
  have hterm2 : ContinuousOn (fun z : E3 ↦
      (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖t⁻¹ • (x - z)‖ ^ 2))⁻¹ ^ 5 •
        ((fderiv ℝ (fun p' ↦ wavePullbackDist c E f₀ t z p')
            (KineticTransport.relativisticVelocityInv c (t⁻¹ • (x - z)))).comp
          (fderiv ℝ (KineticTransport.relativisticVelocityInv c) (t⁻¹ • (x - z))))) U :=
    (hu.pow 5).smul (hd_snd.clm_comp hdv_inv)
  rw [show (fun z : E3 ↦
      t⁻¹ • velBallKernelDeriv (c := c) (E := E) (f₀ := f₀) t z (t⁻¹ • (x - z))) =
      fun z ↦ (KineticTransport.velocityRange c).indicator (fun q' ↦ t⁻¹ •
        (((5 * KineticTransport.invSpeedSq c *
            (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖q'‖ ^ 2))⁻¹ ^ 7) •
            innerSL ℝ q').smulRight
          (wavePullbackDist c E f₀ t z (KineticTransport.relativisticVelocityInv c q')) +
        (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖q'‖ ^ 2))⁻¹ ^ 5 •
          ((fderiv ℝ (fun p' ↦ wavePullbackDist c E f₀ t z p')
              (KineticTransport.relativisticVelocityInv c q')).comp
            (fderiv ℝ (KineticTransport.relativisticVelocityInv c) q')))) (t⁻¹ • (x - z)) from
    funext fun z ↦ by dsimp only [velBallKernelDeriv]; rw [Set.indicator_smul_apply]]
  exact aestronglyMeasurable_indicator_preimage_vr x
    ((continuousOn_const : ContinuousOn (fun _ : E3 ↦ t⁻¹) U).smul (hterm1.add hterm2))

private lemma velBall_integrands_integrable {c : WithTop ℝ} {α η₀ s : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη : η₀ ≤ α)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    {B₀ : ℝ} (hB₀ : ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 * |f₀ x p| ≤ B₀ ∧
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 *
        ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B₀)
    {t : ℝ} (ht : 0 < t) (x : E3) :
    Integrable (fun p : E3 ↦ KineticTransport.lorentzFactor c p ^ 3 *
      ‖fderiv ℝ (Function.uncurry f₀)
        (finiteWaveOpInv c E t (x - t • KineticTransport.relativisticVelocity c p, p))‖)
      volume ∧
    Integrable (fun p : E3 ↦ KineticTransport.lorentzFactor c p * ‖p‖ *
      |wavePullbackDist c E f₀ t
        (x - t • KineticTransport.relativisticVelocity c p) p|) volume := by
  have hE_cb := hE.isCompactBoundedForceField
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  set K_w := (2 + 4 * α / (α - 1)) ^ (s + 8) * max B₀ 0
  have hKw_nn : 0 ≤ K_w := by dsimp [K_w]; positivity
  obtain ⟨hg_val, hg_grad⟩ := norm_inv_time_integrand_dom (c := c) hα hη hs hE hB₀ ht
  have hp5_int := integrable_jb_neg_rpow_E3 (r := 5) (by norm_num)
  have hvel := (KineticTransport.contDiff_relativisticVelocity (E := E3) c).continuous
  have hW_cont : Continuous (fun p : E3 ↦
      finiteWaveOpInv c E t (x - t • KineticTransport.relativisticVelocity c p, p)) :=
    (contDiff_finiteWaveOpInv hE_cb c t).continuous.comp
      ((continuous_const.sub (hvel.const_smul t)).prodMk continuous_id)
  refine ⟨(hp5_int.const_mul K_w).mono'
      ((((KineticTransport.contDiff_lorentzFactor c).continuous.pow 3).mul
        (((hf₀.continuous_fderiv one_ne_zero).comp hW_cont).norm)).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_),
    (hp5_int.const_mul K_w).mono'
      ((((KineticTransport.contDiff_lorentzFactor c).continuous.mul continuous_norm).mul
        ((hf₀.continuous.comp hW_cont).abs)).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)⟩
  · have hz_le : TauCeti.PDE.japaneseBracket (x - t • KineticTransport.relativisticVelocity c p) ^
        (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (TauCeti.PDE.one_le_japaneseBracket _) (by linarith)
    have hγ_nn := (KineticTransport.lorentzFactor_pos c p).le
    have hp8_nn : 0 ≤ TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) :=
      Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos p).le _
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hγ_nn 3) (norm_nonneg _))]
    exact ((mul_le_mul_of_nonneg_left ((hg_grad _ p).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz_le hKw_nn) hp8_nn)) (pow_nonneg hγ_nn 3)).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_left (lorentz_pow_mul_jb_neg_eight hc p).2.2.1 hKw_nn)
  · have hz_le : TauCeti.PDE.japaneseBracket (x - t • KineticTransport.relativisticVelocity c p) ^
        (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (TauCeti.PDE.one_le_japaneseBracket _) (by linarith)
    have hγ_nn := (KineticTransport.lorentzFactor_pos c p).le
    have hp8_nn : 0 ≤ TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) :=
      Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos p).le _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hγ_nn (norm_nonneg p)) (abs_nonneg _))]
    exact ((mul_le_mul_of_nonneg_left ((hg_val _ p).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz_le hKw_nn) hp8_nn))
      (mul_nonneg hγ_nn (norm_nonneg p))).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (lorentz_pow_mul_jb_neg_eight hc p).2.2.2 hKw_nn)

private lemma norm_fderiv_momentumAverage_le_inv_time_pointwise {c : WithTop ℝ} {α η₀ s : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hB : ∃ B : ℝ, ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 * |f₀ x p| ≤ B ∧
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 *
        ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B)
    {t : ℝ} (ht : 0 < t) (x : E3) :
    ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x‖ ≤
      t⁻¹ * (2 * KineticTransport.interpFreeFlowIntegral c 1 t
          (fun y p ↦ KineticTransport.lorentzFactor c p ^ 3 *
            ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (y, p))‖) volume x +
        5 * KineticTransport.invSpeedSq c * KineticTransport.interpFreeFlowIntegral c 1 t
          (fun y p ↦ KineticTransport.lorentzFactor c p * ‖p‖ *
            |wavePullbackDist c E f₀ t y p|) volume x) := by
  have hE_cb := hE.isCompactBoundedForceField
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  obtain ⟨B₀, hB₀⟩ := hB
  set K_w := (2 + 4 * α / (α - 1)) ^ (s + 8) * max B₀ 0
  have hKw_nn : 0 ≤ K_w := by dsimp [K_w]; positivity
  obtain ⟨hg_val, hg_grad⟩ := norm_inv_time_integrand_dom (c := c) hα hη hs hE hB₀ ht
  have hsum_dom : ∀ z p : E3,
      2 * KineticTransport.lorentzFactor c p ^ 8 *
          ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (z, p))‖ +
        5 * KineticTransport.invSpeedSq c * KineticTransport.lorentzFactor c p ^ 6 * ‖p‖ *
          |wavePullbackDist c E f₀ t z p| ≤
        7 * K_w * TauCeti.PDE.japaneseBracket z ^ (-s) := fun z p ↦ by
    obtain ⟨h1, h2, _, _⟩ := lorentz_pow_mul_jb_neg_eight hc p
    have hγ_nn := (KineticTransport.lorentzFactor_pos c p).le
    have hz_pos := TauCeti.PDE.japaneseBracket_pos z
    have ha_nn := KineticTransport.invSpeedSq_nonneg c
    have hb1 : 2 * KineticTransport.lorentzFactor c p ^ 8 *
        ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (z, p))‖ ≤
        2 * K_w * TauCeti.PDE.japaneseBracket z ^ (-s) :=
      ((mul_le_mul_of_nonneg_left (hg_grad z p)
        (mul_nonneg zero_le_two (pow_nonneg hγ_nn 8))).trans_eq (by ring)).trans <|
        (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)
    have hb2 : 5 * KineticTransport.invSpeedSq c * KineticTransport.lorentzFactor c p ^ 6 *
        ‖p‖ * |wavePullbackDist c E f₀ t z p| ≤ 5 * K_w * TauCeti.PDE.japaneseBracket z ^ (-s) :=
      ((mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (KineticTransport.invSpeedSq_le_one hc) (by norm_num))
        (pow_nonneg hγ_nn 6)) (norm_nonneg p)) (hg_val z p) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)).trans <|
        (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_one _)
    linarith
  let F : E3 → E3 → ℝ := fun x' z ↦
    velBallKernel (c := c) (E := E) (f₀ := f₀) t z (t⁻¹ • (x' - z))
  let F' : E3 → E3 → (E3 →L[ℝ] ℝ) := fun x' z ↦
    t⁻¹ • velBallKernelDeriv (c := c) (E := E) (f₀ := f₀) t z (t⁻¹ • (x' - z))
  have hz_int := integrable_jb_neg_rpow_E3 hs
  have hF_meas : ∀ x' : E3, AEStronglyMeasurable (F x') volume := fun x' ↦ by
    obtain ⟨hu, hp⟩ := continuousOn_inv_sqrt_and_velInv c t x'
    exact aestronglyMeasurable_indicator_preimage_vr x' ((hu.pow 5).mul
      (hf₀.continuous.comp_continuousOn
        ((contDiff_finiteWaveOpInv hE_cb c t).continuous.comp_continuousOn
          (continuousOn_id.prodMk hp))))
  have hF'_meas : AEStronglyMeasurable (F' x) volume :=
    aesm_velBallKernelDeriv_preimage hE_cb hf₀ t x
  have hF_bound : ∀ z : E3, ‖F x z‖ ≤ K_w * TauCeti.PDE.japaneseBracket z ^ (-s) := fun z ↦ by
    have hz_nn := Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos z).le (-s)
    by_cases hq : t⁻¹ • (x - z) ∈ KineticTransport.velocityRange c
    · obtain ⟨hpos, _⟩ := one_sub_invSpeedSq_pos_and_lorentz hq
      exact (velBallKernel_bound_vr hc hα hs hη hE hB₀ ht z hq).trans
        (mul_le_of_le_one_right (mul_nonneg hKw_nn hz_nn) (Real.rpow_le_one hpos.le
          (sub_le_self 1 (mul_nonneg (KineticTransport.invSpeedSq_nonneg c) (sq_nonneg _)))
          (by norm_num)))
    · dsimp only [F, velBallKernel]; rw [Set.indicator_of_notMem hq, norm_zero]
      exact mul_nonneg hKw_nn hz_nn
  have hF'_bound : ∀ z : E3, ∀ x' ∈ (Set.univ : Set E3),
      ‖F' x' z‖ ≤ t⁻¹ * 7 * K_w * TauCeti.PDE.japaneseBracket z ^ (-s) := fun z x' _ ↦ by
    have hz_nn := Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos z).le (-s)
    by_cases hq : t⁻¹ • (x' - z) ∈ KineticTransport.velocityRange c
    · dsimp only [F']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
      exact (mul_le_mul_of_nonneg_left ((norm_velBallKernelDeriv_vr_le hc hα hη hsmall hE hf₀ ht.le
        z hq).trans (hsum_dom z _)) (inv_nonneg.mpr ht.le)).trans_eq (by ring)
    · dsimp only [F', velBallKernelDeriv]; rw [Set.indicator_of_notMem hq, smul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr ht.le) (by norm_num)) hKw_nn) hz_nn
  have hint_diff := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall hF_meas) ((hz_int.const_mul K_w).mono' (hF_meas x) (ae_of_all _ hF_bound))
    hF'_meas (ae_of_all _ hF'_bound) (hz_int.const_mul (t⁻¹ * 7 * K_w))
    (ae_of_all _ fun z x' _ ↦ ((velBallKernel_hasFDerivAt hc hα hs hη hE hf₀ hB₀ ht z
      (t⁻¹ • (x' - z))).comp x' (((hasFDerivAt_id x').sub_const z).const_smul t⁻¹)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [F']))
  have hd3 : 0 < Module.finrank ℝ E3 := by rw [finrank_euclideanSpace_fin]; norm_num
  have hρ_eq : momentumAverage (perturbedFlowDist c E f₀ t) =
      fun x' : E3 ↦ t⁻¹ ^ 3 * ∫ z : E3, F x' z := funext fun x' ↦ by
    rw [momentumAverage_perturbedFlowDist_eq, interpFreeFlowIntegral_one_eq,
      KineticTransport.integral_freeFlow_eq_velocityRange_integral hd3 hc ht _ x',
      finrank_euclideanSpace_fin, smul_eq_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [F, velBallKernel]
    by_cases hq : t⁻¹ • (x' - z) ∈ KineticTransport.velocityRange c
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, smul_eq_mul, smul_smul,
        mul_inv_cancel₀ ht.ne', one_smul, sub_sub_cancel]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
  rw [show fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x = t⁻¹ ^ 3 • ∫ z : E3, F' x z
    by rw [hρ_eq]; exact (hint_diff.const_mul (t⁻¹ ^ 3)).fderiv,
    norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr ht.le) 3)]
  let g₁ : E3 → E3 → ℝ := fun y p ↦ KineticTransport.lorentzFactor c p ^ 3 *
    ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (y, p))‖
  let g₂ : E3 → E3 → ℝ := fun y p ↦ KineticTransport.lorentzFactor c p * ‖p‖ *
    |wavePullbackDist c E f₀ t y p|
  let g_sum : E3 → E3 → ℝ := fun y p ↦
    t⁻¹ * (2 * g₁ y p + 5 * KineticTransport.invSpeedSq c * g₂ y p)
  have hpt_z : ∀ z : E3, ‖F' x z‖ ≤ (KineticTransport.velocityRange c).indicator
      (fun q ↦ (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖q‖ ^ 2))⁻¹ ^ 5 •
        g_sum (x - t • q) (KineticTransport.relativisticVelocityInv c q)) (t⁻¹ • (x - z)) :=
    fun z ↦ by
      by_cases hq : t⁻¹ • (x - z) ∈ KineticTransport.velocityRange c
      · obtain ⟨_, hγ_eq⟩ := one_sub_invSpeedSq_pos_and_lorentz hq
        have hz_eq : x - t • (t⁻¹ • (x - z)) = z := by
          rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, sub_sub_cancel]
        dsimp only [F', g_sum, g₁, g₂]
        rw [Set.indicator_of_mem hq, hz_eq, smul_eq_mul, ← hγ_eq, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
        exact (mul_le_mul_of_nonneg_left (norm_velBallKernelDeriv_vr_le hc hα hη hsmall hE hf₀
          ht.le z hq) (inv_nonneg.mpr ht.le)).trans_eq (by ring)
      · dsimp only [F', velBallKernelDeriv]
        rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, smul_zero, norm_zero]
  obtain ⟨hg₁_int, hg₂_int⟩ := velBall_integrands_integrable hc hα hs hη hE hf₀ hB₀ ht x
  have hF'_int : Integrable (fun z : E3 ↦ ‖F' x z‖) volume :=
    (hz_int.const_mul (t⁻¹ * 7 * K_w)).mono' hF'_meas.norm
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hF'_bound z x (mem_univ x))
  have hGsum_int : Integrable (fun z : E3 ↦ (KineticTransport.velocityRange c).indicator
      (fun q ↦ (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖q‖ ^ 2))⁻¹ ^ 5 •
        g_sum (x - t • q) (KineticTransport.relativisticVelocityInv c q))
      (t⁻¹ • (x - z))) volume := by
    let U : Set E3 := (fun z : E3 ↦ t⁻¹ • (x - z)) ⁻¹' KineticTransport.velocityRange c
    obtain ⟨hu, hp⟩ := continuousOn_inv_sqrt_and_velInv c t x
    have hx_sub : ContinuousOn (fun z : E3 ↦ x - t • (t⁻¹ • (x - z))) U :=
      continuousOn_const.sub
        (((continuous_const.sub continuous_id).const_smul t⁻¹).continuousOn.const_smul t)
    have haesm := aestronglyMeasurable_indicator_preimage_vr x (H := fun _ q ↦
      (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖q‖ ^ 2))⁻¹ ^ 5 •
        g_sum (x - t • q) (KineticTransport.relativisticVelocityInv c q))
      ((hu.pow 5).smul (continuousOn_const.mul ((continuousOn_const.mul
        ((((KineticTransport.contDiff_lorentzFactor c).continuous.pow 3).comp_continuousOn hp).mul
          (((hf₀.continuous_fderiv one_ne_zero).comp_continuousOn
            ((contDiff_finiteWaveOpInv hE_cb c t).continuous.comp_continuousOn
              (hx_sub.prodMk hp))).norm))).add
        (continuousOn_const.mul
          ((((KineticTransport.contDiff_lorentzFactor c).continuous.comp_continuousOn hp).mul
            hp.norm).mul ((hf₀.continuous.comp_continuousOn
              ((contDiff_finiteWaveOpInv hE_cb c t).continuous.comp_continuousOn
                (hx_sub.prodMk hp))).abs))))))
    refine (hz_int.const_mul (t⁻¹ * 7 * K_w)).mono' haesm (ae_of_all _ fun z ↦ ?_)
    have hz_nn := Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos z).le (-s)
    by_cases hq : t⁻¹ • (x - z) ∈ KineticTransport.velocityRange c
    · obtain ⟨_, hγ_eq⟩ := one_sub_invSpeedSq_pos_and_lorentz hq
      have hz_eq : x - t • (t⁻¹ • (x - z)) = z := by
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, sub_sub_cancel]
      have ha_nn := KineticTransport.invSpeedSq_nonneg c
      have hγ_nn := (KineticTransport.lorentzFactor_pos c
        (KineticTransport.relativisticVelocityInv c (t⁻¹ • (x - z)))).le
      rw [Set.indicator_of_mem hq, hz_eq, ← hγ_eq, smul_eq_mul,
        Real.norm_of_nonneg (by dsimp [g_sum, g₁, g₂]; positivity)]
      dsimp only [g_sum, g₁, g₂]
      exact (show _ = t⁻¹ * (2 * _ ^ 8 * _ + 5 * _ * _ ^ 6 * _ * _) by ring).trans_le
        ((mul_le_mul_of_nonneg_left (hsum_dom z _) (inv_nonneg.mpr ht.le)).trans_eq (by ring))
    · rw [Set.indicator_of_notMem hq, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr ht.le) (by norm_num)) hKw_nn) hz_nn
  calc t⁻¹ ^ 3 * ‖∫ z : E3, F' x z‖
      ≤ t⁻¹ ^ 3 * ∫ z : E3, (KineticTransport.velocityRange c).indicator
          (fun q ↦ (Real.sqrt (1 - KineticTransport.invSpeedSq c * ‖q‖ ^ 2))⁻¹ ^ 5 •
            g_sum (x - t • q) (KineticTransport.relativisticVelocityInv c q)) (t⁻¹ • (x - z)) :=
        mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
          (integral_mono hF'_int hGsum_int hpt_z)) (by positivity)
    _ = ∫ p : E3, g_sum (x - t • KineticTransport.relativisticVelocity c p) p := by
        have hcov := KineticTransport.integral_freeFlow_eq_velocityRange_integral
          (μ := (volume : Measure E3)) hd3 hc ht g_sum x
        simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hcov
        exact hcov.symm
    _ = t⁻¹ * (2 * KineticTransport.interpFreeFlowIntegral c 1 t g₁ volume x +
          5 * KineticTransport.invSpeedSq c *
            KineticTransport.interpFreeFlowIntegral c 1 t g₂ volume x) := by
        dsimp only [g_sum]
        rw [integral_const_mul, integral_add (hg₁_int.const_mul 2)
          (hg₂_int.const_mul (5 * KineticTransport.invSpeedSq c)),
          integral_const_mul, integral_const_mul, interpFreeFlowIntegral_one_eq,
          interpFreeFlowIntegral_one_eq]

private lemma integrable_weighted_of_eight_bounds {s B₀ : ℝ} (hs : 3 < s)
    {f₀ : E3 → E3 → ℝ} (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hB₀ : ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 * |f₀ x p| ≤ B₀ ∧
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 *
        ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B₀) :
    Integrable (fun q : E3 × E3 ↦
        TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖) volume ∧
      Integrable (fun q : E3 × E3 ↦ TauCeti.PDE.japaneseBracket q.2 ^ 2 * |f₀ q.1 q.2|) volume := by
  let J₁ : E3 × E3 → ℝ := fun q ↦
    TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖
  let J₂ : E3 × E3 → ℝ := fun q ↦ TauCeti.PDE.japaneseBracket q.2 ^ 2 * |f₀ q.1 q.2|
  have hfin : (Module.finrank ℝ E3 : ℝ) < s := by rw [finrank_euclideanSpace_fin]; exact_mod_cast hs
  have h5 : Module.finrank ℝ E3 + 2 = 5 := by rw [finrank_euclideanSpace_fin]
  have hvol : (volume : Measure (E3 × E3)) = (volume : Measure E3).prod (volume : Measure E3) :=
    Measure.volume_eq_prod E3 E3
  rw [hvol]
  refine ⟨KineticTransport.integrable_uncurry_of_japaneseBracket_bound
      (h := fun x p ↦ J₁ (x, p)) (M := max B₀ 0) hfin
      (((TauCeti.PDE.contDiff_japaneseBracket.continuous.comp continuous_snd).pow 3).mul
        (hf₀.continuous_fderiv one_ne_zero).norm).aestronglyMeasurable fun x p ↦ ?_,
    KineticTransport.integrable_uncurry_of_japaneseBracket_bound (h := fun x p ↦ J₂ (x, p))
      (M := max B₀ 0) hfin
      (((TauCeti.PDE.contDiff_japaneseBracket.continuous.comp continuous_snd).pow 2).mul
        hf₀.continuous.abs).aestronglyMeasurable fun x p ↦ ?_⟩
  · dsimp only [J₁]; rw [h5]
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 3)
      (norm_nonneg _))]
    exact (show _ = TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 *
      ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ by ring).trans_le
      ((hB₀ x p).2.trans (le_max_left _ _))
  · dsimp only [J₂]; rw [h5]
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 2)
      (abs_nonneg _))]
    exact ((show _ = TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 7 *
      |f₀ x p| by ring).trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (TauCeti.PDE.one_le_japaneseBracket p) (by norm_num))
        (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg x) s)) (abs_nonneg _))).trans
      ((hB₀ x p).1.trans (le_max_left _ _))

private lemma peetre_waveOpInv_snd_le {α η₀ : ℝ} (hα : 1 < α) (hη : η₀ ≤ α)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) (c : WithTop ℝ) {t : ℝ} (ht : 0 ≤ t)
    (y p : E3) :
    TauCeti.PDE.japaneseBracket p ≤
      2 * TauCeti.PDE.japaneseBracket (finiteWaveOpInv c E t (y, p)).2 :=
  (japaneseBracket_le_japaneseBracket_charP hα hE c le_rfl ht
    (y + t • KineticTransport.relativisticVelocity c p) p).trans
    (mul_le_mul_of_nonneg_right (by linarith [(div_le_one (by linarith : 0 < α)).mpr hη])
      (TauCeti.PDE.japaneseBracket_nonneg _))

private lemma integral_inv_time_freeFlow_comp_le {c : WithTop ℝ}
    {E : ℝ → E3 → E3} (hE_cb : IsCompactBoundedForceField E)
    {t : ℝ} (C : ℝ) (h : E3 → E3 → ℝ) (F : E3 × E3 → ℝ)
    (hm : Continuous (Function.uncurry h)) (hF_int : Integrable F volume)
    (hnn : ∀ q : E3 × E3, 0 ≤ h q.1 q.2)
    (hle : ∀ q : E3 × E3, h q.1 q.2 ≤ C * F (finiteWaveOpInv c E t q)) :
    Integrable (KineticTransport.interpFreeFlowIntegral c 1 t h volume) volume ∧
      ∫ x : E3, KineticTransport.interpFreeFlowIntegral c 1 t h volume x ≤
        C * ∫ q : E3 × E3, F q := by
  have hcomp : Integrable (fun q : E3 × E3 ↦ C * F (finiteWaveOpInv c E t q)) volume :=
    ((integrable_comp_finiteWaveOpInv_iff hE_cb c t F).mpr hF_int).const_mul C
  have hh_int : Integrable (Function.uncurry h) volume :=
    hcomp.mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ by
      rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (hnn q)]; exact hle q)
  refine ⟨KineticTransport.integrable_interpFreeFlowIntegral_volume c 1 t hh_int, ?_⟩
  rw [KineticTransport.integral_interpFreeFlowIntegral_volume_eq c 1 t hh_int]
  exact (integral_mono hh_int hcomp hle).trans_eq
    (by rw [integral_const_mul, integral_comp_finiteWaveOpInv hE_cb c t F])

private lemma integral_inv_time_freeFlow_h2_le {c : WithTop ℝ} {α η₀ : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hη : η₀ ≤ α)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hJ₂_int : Integrable (fun q : E3 × E3 ↦
      TauCeti.PDE.japaneseBracket q.2 ^ 2 * |f₀ q.1 q.2|) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (KineticTransport.interpFreeFlowIntegral c 1 t
      (fun y p ↦ KineticTransport.lorentzFactor c p * ‖p‖ *
        |wavePullbackDist c E f₀ t y p|) volume) volume ∧
      (∫ x : E3, KineticTransport.interpFreeFlowIntegral c 1 t
        (fun y p ↦ KineticTransport.lorentzFactor c p * ‖p‖ *
          |wavePullbackDist c E f₀ t y p|) volume x ≤
        4 * ∫ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 2 * |f₀ q.1 q.2|) := by
  have hE_cb := hE.isCompactBoundedForceField
  let F : E3 × E3 → ℝ := fun q ↦ TauCeti.PDE.japaneseBracket q.2 ^ 2 * |f₀ q.1 q.2|
  let h₂ : E3 → E3 → ℝ := fun y p ↦ KineticTransport.lorentzFactor c p * ‖p‖ *
    |wavePullbackDist c E f₀ t y p|
  have hγ : Continuous (fun q : E3 × E3 ↦ KineticTransport.lorentzFactor c q.2) :=
    (KineticTransport.contDiff_lorentzFactor c).continuous.comp continuous_snd
  have hn : Continuous (fun q : E3 × E3 ↦ ‖q.2‖) := continuous_norm.comp continuous_snd
  have hfW : Continuous (fun q : E3 × E3 ↦ |wavePullbackDist c E f₀ t q.1 q.2|) :=
    (hf₀.continuous.comp (contDiff_finiteWaveOpInv hE_cb c t).continuous).abs.congr fun q ↦ rfl
  have hm₂ : Continuous (Function.uncurry h₂) := ((hγ.mul hn).mul hfW).congr fun q ↦ rfl
  exact integral_inv_time_freeFlow_comp_le hE_cb (4 : ℝ) h₂ F hm₂ hJ₂_int
    (fun q ↦ mul_nonneg (mul_nonneg (KineticTransport.lorentzFactor_pos c q.2).le
      (norm_nonneg _)) (abs_nonneg _))
    (fun q ↦ by
      have hp := peetre_waveOpInv_snd_le hα hη hE c ht q.1 q.2
      have hmul : KineticTransport.lorentzFactor c q.2 * ‖q.2‖ ≤
          4 * TauCeti.PDE.japaneseBracket (finiteWaveOpInv c E t q).2 ^ 2 := by
        have h12 := mul_le_mul ((KineticTransport.lorentzFactor_le_japaneseBracket hc q.2).trans hp)
          ((TauCeti.PDE.norm_le_japaneseBracket q.2).trans hp) (norm_nonneg _)
          (mul_nonneg zero_le_two (TauCeti.PDE.japaneseBracket_nonneg _))
        linarith [show (2 * TauCeti.PDE.japaneseBracket (finiteWaveOpInv c E t q).2) *
            (2 * TauCeti.PDE.japaneseBracket (finiteWaveOpInv c E t q).2) =
            4 * TauCeti.PDE.japaneseBracket (finiteWaveOpInv c E t q).2 ^ 2 by ring]
      dsimp only [h₂, F]
      rw [wavePullbackDist_apply, Prod.mk.eta, ← mul_assoc 4]
      exact mul_le_mul_of_nonneg_right hmul (abs_nonneg _))

/-- Positive-time $t^{-1}$ spatial $L^1$ gradient decay bound for perturbed relativistic and
non-relativistic Vlasov flows ($1 \le c \le \infty$):
$\int_{\mathbb{R}^3} \|D_x \rho_{f_c}(t, x)\|\,dx \le 20\,t^{-1}\bigl(\|\langle p \rangle^3
D_{(x, p)} f^0\|_{L^1_{x, p}} + c^{-2} \|\langle p \rangle^2 f^0\|_{L^1_{x, p}}\bigr)$ for $t > 0$.
-/
theorem integral_norm_fderiv_momentumAverage_le_inv_time {c : WithTop ℝ} {α η₀ s : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hB : ∃ B : ℝ, ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 * |f₀ x p| ≤ B ∧
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 *
        ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B)
    {t : ℝ} (ht : 0 < t) :
    ∫ x : E3, ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x‖ ≤
      20 * t⁻¹ *
        ((∫ q : E3 × E3,
            TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖) +
          KineticTransport.invSpeedSq c *
            (∫ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 2 * |f₀ q.1 q.2|)) := by
  have hE_cb := hE.isCompactBoundedForceField; obtain ⟨B₀, hB₀⟩ := hB
  have hB5 : ∃ B' : ℝ, ∀ x p : E3,
      TauCeti.PDE.japaneseBracket p ^ 5 * |f₀ x p| ≤ B' ∧
      TauCeti.PDE.japaneseBracket p ^ 5 * ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ B' :=
    ⟨B₀, fun x p ↦ by
      have hmul := (pow_le_pow_right₀ (TauCeti.PDE.one_le_japaneseBracket p)
        (by norm_num : 5 ≤ 8)).trans (le_mul_of_one_le_left
          (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 8)
          (Real.one_le_rpow (TauCeti.PDE.one_le_japaneseBracket x) (by linarith : 0 ≤ s)))
      exact ⟨(mul_le_mul_of_nonneg_right hmul (abs_nonneg _)).trans (hB₀ x p).1,
        (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans (hB₀ x p).2⟩⟩
  let J₁ : E3 × E3 → ℝ := fun q ↦
    TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖
  let J₂ : E3 × E3 → ℝ := fun q ↦ TauCeti.PDE.japaneseBracket q.2 ^ 2 * |f₀ q.1 q.2|
  obtain ⟨hJ₁_int, hJ₂_int⟩ := integrable_weighted_of_eight_bounds hs hf₀ hB₀
  let h₁ : E3 → E3 → ℝ := fun y p ↦ KineticTransport.lorentzFactor c p ^ 3 *
    ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (y, p))‖
  let h₂ : E3 → E3 → ℝ := fun y p ↦ KineticTransport.lorentzFactor c p * ‖p‖ *
    |wavePullbackDist c E f₀ t y p|
  have hm₁ : Continuous (Function.uncurry h₁) :=
    (((KineticTransport.contDiff_lorentzFactor c).continuous.comp continuous_snd).pow 3).mul
      (((hf₀.continuous_fderiv one_ne_zero).comp
        (contDiff_finiteWaveOpInv hE_cb c t).continuous).norm)
  obtain ⟨h1_int, hi₁⟩ := integral_inv_time_freeFlow_comp_le hE_cb (8 : ℝ) h₁ J₁ hm₁ hJ₁_int
    (fun q ↦ mul_nonneg (pow_nonneg (KineticTransport.lorentzFactor_pos c q.2).le 3)
      (norm_nonneg _))
    (fun q ↦ by
      have hp := (KineticTransport.lorentzFactor_le_japaneseBracket hc q.2).trans
        (peetre_waveOpInv_snd_le hα hη hE c ht.le q.1 q.2)
      have hpow := (pow_le_pow_left₀ (KineticTransport.lorentzFactor_pos c q.2).le hp 3).trans_eq
        (by rw [mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num])
      exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans_eq (by ring))
  obtain ⟨h2_int, hi₂⟩ := integral_inv_time_freeFlow_h2_le hc hα hη hE hf₀ hJ₂_int ht.le
  let rhs_x : E3 → ℝ := fun x ↦ t⁻¹ * (2 * KineticTransport.interpFreeFlowIntegral c 1 t h₁
      volume x +
    5 * KineticTransport.invSpeedSq c * KineticTransport.interpFreeFlowIntegral c 1 t h₂ volume x)
  have hrhs_int : Integrable rhs_x volume :=
    ((h1_int.const_mul 2).add (h2_int.const_mul (5 * KineticTransport.invSpeedSq c))).const_mul t⁻¹
  have hpt := norm_fderiv_momentumAverage_le_inv_time_pointwise hc hα hs hη hsmall hE hf₀
    ⟨B₀, hB₀⟩ ht
  have hlhs_int : Integrable (fun x : E3 ↦
      ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x‖) volume :=
    hrhs_int.mono' (((contDiff_momentumAverage_perturbedFlowDist hE_cb c hf₀
      hB5 t).continuous_fderiv one_ne_zero).norm).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt x)
  have ha_nn := KineticTransport.invSpeedSq_nonneg c
  have hJ₁_nn : 0 ≤ ∫ q, J₁ q := integral_nonneg fun q ↦ by dsimp [J₁]; positivity
  calc ∫ x : E3, ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x‖
      ≤ ∫ x : E3, rhs_x x := integral_mono hlhs_int hrhs_int hpt
    _ = t⁻¹ * (2 * (∫ x : E3, KineticTransport.interpFreeFlowIntegral c 1 t h₁ volume x) +
          5 * KineticTransport.invSpeedSq c *
            (∫ x : E3, KineticTransport.interpFreeFlowIntegral c 1 t h₂ volume x)) := by
        dsimp only [rhs_x]
        rw [integral_const_mul, integral_add (h1_int.const_mul 2) (h2_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ t⁻¹ * (2 * (8 * ∫ q, J₁ q) + 5 * KineticTransport.invSpeedSq c * (4 * ∫ q, J₂ q)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hi₁ zero_le_two)
          (mul_le_mul_of_nonneg_left hi₂ (by positivity))) (inv_nonneg.mpr ht.le)
    _ ≤ 20 * t⁻¹ * ((∫ q, J₁ q) + KineticTransport.invSpeedSq c * (∫ q, J₂ q)) := by
        have h16 : t⁻¹ * (16 * ∫ q, J₁ q) ≤ t⁻¹ * (20 * ∫ q, J₁ q) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht.le)
        linarith

/-- Explicit positive constant governing the uniform $(1 + t)^{-4}$ spatial $L^\infty$ gradient
decay of `momentumAverage (perturbedFlowDist c E f₀ t)` for $1 < \alpha$ and $s > 3$. -/
@[expose, nolint defsWithUnderscore] def gradDensitySupConst (α s : ℝ) : ℝ :=
  80 * max (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))
    (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)) * (2 + 4 * α / (α - 1)) ^ (s + 8)

lemma gradDensitySupConst_def : gradDensitySupConst = fun α s ↦
    80 * max (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))
      (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)) * (2 + 4 * α / (α - 1)) ^ (s + 8) := rfl

@[simp, grind =] lemma gradDensitySupConst_apply (α s : ℝ) :
    gradDensitySupConst α s = 80 * max (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))
      (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)) * (2 + 4 * α / (α - 1)) ^ (s + 8) := rfl

/-- Strict positivity `0 < gradDensitySupConst α s` for $1 < \alpha$. -/
lemma gradDensitySupConst_pos {α s : ℝ} (hα : 1 < α) : 0 < gradDensitySupConst α s := by
  rw [gradDensitySupConst_apply]
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  exact mul_pos (mul_pos (by norm_num) ((integral_japaneseBracket_neg_rpow_pos (s := 5)
    (by norm_num)).trans_le (le_max_left _ _))) (Real.rpow_pos_of_pos (by positivity) _)

/-- Uniform $(1 + t)^{-4}$ spatial $L^\infty$ gradient decay bound for perturbed relativistic and
non-relativistic Vlasov flows ($1 \le c \le \infty$): under
$\langle x \rangle^s \langle p \rangle^8 \|D_{(x, p)} f^0(x, p)\| \le M_{\mathrm{grad}}$ and
$\langle x \rangle^s \langle p \rangle^7 |f^0(x, p)| \le M_{\mathrm{val}}$ ($s > 3$),
$\|D_x \rho_{f_c}(t, x)\| \le C_1(\alpha, s)\bigl((1 + t)^{-4} M_{\mathrm{grad}} +
(1 + t)^{-4} c^{-2} M_{\mathrm{val}}\bigr)$ for all $t \ge 0$ and $x \in \mathbb{R}^3$. -/
theorem norm_fderiv_momentumAverage_perturbedFlowDist_le {c : WithTop ℝ}
    {α η₀ s M_grad M_val : ℝ} (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s)
    (hη : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    (hMg : 0 ≤ M_grad) (hMv : 0 ≤ M_val)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : ContDiff ℝ 1 (Function.uncurry f₀))
    (hB_val : ∃ B : ℝ, ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 * |f₀ x p| ≤ B)
    (hf₀_grad : ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 8 *
        ‖fderiv ℝ (Function.uncurry f₀) (x, p)‖ ≤ M_grad)
    (hf₀_val : ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 7 * |f₀ x p| ≤ M_val)
    {t : ℝ} (ht : 0 ≤ t) (x : E3) :
    ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x‖ ≤
      gradDensitySupConst α s *
        ((1 + t)⁻¹ ^ 4 * M_grad + (1 + t)⁻¹ ^ 4 * KineticTransport.invSpeedSq c * M_val) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have h1t_pos : 0 < 1 + t := by linarith
  set A := max (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))
    (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s))
  have hA_nn : 0 ≤ A :=
    (integral_japaneseBracket_neg_rpow_pos (by norm_num)).le.trans (le_max_left _ _)
  set W := 2 + 4 * α / (α - 1)
  have hW1 : 1 ≤ W := by dsimp [W]; linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hα0) hα1]
  have hW_nn : 0 ≤ W ^ (s + 8) := Real.rpow_nonneg (by linarith) _
  obtain ⟨B₀, hB₀⟩ := hB_val
  rcases le_total t 1 with ht1 | ht1
  · have hB5 : ∃ B : ℝ, ∀ x' p' : E3, TauCeti.PDE.japaneseBracket p' ^ 5 * |f₀ x' p'| ≤ B :=
      ⟨B₀, fun x' p' ↦ (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (TauCeti.PDE.one_le_japaneseBracket p') (by norm_num)).trans
          (le_mul_of_one_le_left (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p') 8)
            (Real.one_le_rpow (TauCeti.PDE.one_le_japaneseBracket x') (by linarith : 0 ≤ s))))
        (abs_nonneg _)).trans (hB₀ x' p')⟩
    have hg5 : ∀ x' p' : E3, TauCeti.PDE.japaneseBracket x' ^ s *
        TauCeti.PDE.japaneseBracket p' ^ 5 * ‖fderiv ℝ (Function.uncurry f₀) (x', p')‖ ≤ M_grad :=
      fun x' p' ↦ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (TauCeti.PDE.one_le_japaneseBracket p') (by norm_num))
        (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg x') s)) (norm_nonneg _)).trans
        (hf₀_grad x' p')
    have hshort :=
      norm_fderiv_momentumAverage_le_three_decay hc hα hs hη hsmall hMg hE hf₀ hB5 hg5 ht x
    have hpow : (1 + t)⁻¹ ^ 3 ≤ 2 * (1 + t)⁻¹ ^ 4 := by
      have : (1 + t) ^ 4 ≤ 2 * (1 + t) ^ 3 := by nlinarith [pow_nonneg h1t_pos.le 3]
      rw [inv_pow, inv_pow, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (pow_pos h1t_pos 3) (pow_pos h1t_pos 4)]; linarith
    have hW_le : W ^ (s + 5) ≤ W ^ (s + 8) := Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
    have hval_nn : 0 ≤ gradDensitySupConst α s *
        ((1 + t)⁻¹ ^ 4 * KineticTransport.invSpeedSq c * M_val) :=
      mul_nonneg (gradDensitySupConst_pos hα).le
        (mul_nonneg (mul_nonneg (by positivity) (KineticTransport.invSpeedSq_nonneg c)) hMv)
    have h1 : 2 * densitySupConst α s * (1 + t)⁻¹ ^ 3 * M_grad ≤
        gradDensitySupConst α s * ((1 + t)⁻¹ ^ 4 * M_grad) := by
      rw [densitySupConst_apply, gradDensitySupConst_apply]
      change 2 * (8 * A * W ^ (s + 5)) * (1 + t)⁻¹ ^ 3 * M_grad ≤
        80 * A * W ^ (s + 8) * ((1 + t)⁻¹ ^ 4 * M_grad)
      have hterm_nn : 0 ≤ A * W ^ (s + 8) * ((1 + t)⁻¹ ^ 4 * M_grad) := by positivity
      calc 2 * (8 * A * W ^ (s + 5)) * (1 + t)⁻¹ ^ 3 * M_grad
          ≤ 2 * (8 * A * W ^ (s + 8)) * (2 * (1 + t)⁻¹ ^ 4) * M_grad := by gcongr
        _ = 32 * (A * W ^ (s + 8) * ((1 + t)⁻¹ ^ 4 * M_grad)) := by ring
        _ ≤ 80 * (A * W ^ (s + 8) * ((1 + t)⁻¹ ^ 4 * M_grad)) := by linarith
        _ = 80 * A * W ^ (s + 8) * ((1 + t)⁻¹ ^ 4 * M_grad) := by ring
    rw [mul_add]; linarith
  · have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hpt := norm_fderiv_momentumAverage_le_inv_time_pointwise hc hα hs hη hsmall hE hf₀
      ⟨max B₀ M_grad, fun x' p' ↦ ⟨(hB₀ x' p').trans (le_max_left _ _),
        (hf₀_grad x' p').trans (le_max_right _ _)⟩⟩ ht_pos x
    let h₁ : E3 → E3 → ℝ := fun y p ↦ KineticTransport.lorentzFactor c p ^ 3 *
      ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (y, p))‖
    let h₂ : E3 → E3 → ℝ := fun y p ↦ KineticTransport.lorentzFactor c p * ‖p‖ *
      |wavePullbackDist c E f₀ t y p|
    have hh₁_b : ∀ y p : E3, TauCeti.PDE.japaneseBracket y ^ s *
        TauCeti.PDE.japaneseBracket p ^ 5 * ‖h₁ y p‖ ≤ W ^ (s + 8) * M_grad := fun y p ↦ by
      have hw := (japaneseBracket_mul_wavePullback_le (s := s) (r := 8) hα hη (by linarith)
        (by norm_num) hE c ht (H := fun u v ↦ fderiv ℝ (Function.uncurry f₀) (u, v))
        (fun u v ↦ by simpa [Real.rpow_natCast] using hf₀_grad u v) y p).1
      rw [show (8 : ℝ) = (8 : ℕ) from rfl, Real.rpow_natCast, Prod.mk.eta, max_eq_left hMg] at hw
      have hγ3 := pow_le_pow_left₀ (KineticTransport.lorentzFactor_pos c p).le
        (KineticTransport.lorentzFactor_le_japaneseBracket hc p) 3
      dsimp only [h₁]
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (KineticTransport.lorentzFactor_pos c p).le 3)
        (norm_nonneg _))]
      exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ3 (norm_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg y) s)
          (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 5))).trans_eq (by ring)).trans hw
    have hh₂_b : ∀ y p : E3, TauCeti.PDE.japaneseBracket y ^ s *
        TauCeti.PDE.japaneseBracket p ^ 5 * ‖h₂ y p‖ ≤ W ^ (s + 8) * M_val := fun y p ↦ by
      have hw := (japaneseBracket_mul_wavePullback_le (s := s) (r := 7) hα hη (by linarith)
        (by norm_num) hE c ht (H := f₀)
        (fun u v ↦ by simpa [Real.rpow_natCast, Real.norm_eq_abs] using hf₀_val u v) y p).1
      rw [show (7 : ℝ) = (7 : ℕ) from rfl, Real.rpow_natCast, Real.norm_eq_abs,
        max_eq_left hMv] at hw
      have hγp : KineticTransport.lorentzFactor c p * ‖p‖ ≤ TauCeti.PDE.japaneseBracket p ^ 2 :=
        (mul_le_mul (KineticTransport.lorentzFactor_le_japaneseBracket hc p)
          (TauCeti.PDE.norm_le_japaneseBracket p) (norm_nonneg p)
          (TauCeti.PDE.japaneseBracket_nonneg p)).trans_eq (sq _).symm
      dsimp only [h₂, wavePullbackDist_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (KineticTransport.lorentzFactor_pos c p).le
        (norm_nonneg p)) (abs_nonneg _))]
      exact (((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγp (abs_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg y) s)
          (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 5))).trans_eq
            (by ring)).trans hw).trans
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num)) hMv)
    have hd1 : KineticTransport.interpFreeFlowIntegral c 1 t h₁ volume x ≤
        8 * A * (1 + t)⁻¹ ^ 3 * (W ^ (s + 8) * M_grad) := (le_abs_self _).trans <| by
      rw [← Real.norm_eq_abs]
      exact KineticTransport.norm_interpFreeFlowIntegral_three_le hc zero_le_one le_rfl hs ht
        (mul_nonneg hW_nn hMg) h₁ hh₁_b x
    have hd2 : KineticTransport.interpFreeFlowIntegral c 1 t h₂ volume x ≤
        8 * A * (1 + t)⁻¹ ^ 3 * (W ^ (s + 8) * M_val) := (le_abs_self _).trans <| by
      rw [← Real.norm_eq_abs]
      exact KineticTransport.norm_interpFreeFlowIntegral_three_le hc zero_le_one le_rfl hs ht
        (mul_nonneg hW_nn hMv) h₂ hh₂_b x
    have ht_inv : t⁻¹ * (1 + t)⁻¹ ^ 3 ≤ 2 * (1 + t)⁻¹ ^ 4 := by
      have h2t : t⁻¹ ≤ 2 * (1 + t)⁻¹ := by
        rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ ht_pos h1t_pos]; linarith
      exact (mul_le_mul_of_nonneg_right h2t (by positivity)).trans_eq (by ring)
    have hc_nn := KineticTransport.invSpeedSq_nonneg c
    rw [gradDensitySupConst_apply]
    change _ ≤ 80 * A * W ^ (s + 8) *
      ((1 + t)⁻¹ ^ 4 * M_grad + (1 + t)⁻¹ ^ 4 * KineticTransport.invSpeedSq c * M_val)
    calc ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x‖
        ≤ (t⁻¹ * (1 + t)⁻¹ ^ 3) * (16 * A * W ^ (s + 8) * M_grad +
            40 * A * W ^ (s + 8) * KineticTransport.invSpeedSq c * M_val) :=
          (hpt.trans (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hd1 zero_le_two)
            (mul_le_mul_of_nonneg_left hd2 (by positivity))) (inv_nonneg.mpr ht_pos.le))).trans_eq
            (by ring)
      _ ≤ (2 * (1 + t)⁻¹ ^ 4) * (40 * A * W ^ (s + 8) * M_grad +
            40 * A * W ^ (s + 8) * KineticTransport.invSpeedSq c * M_val) :=
          mul_le_mul ht_inv
            (add_le_add (by linarith [mul_nonneg (mul_nonneg hA_nn hW_nn) hMg]) le_rfl)
            (by positivity) (by positivity)
      _ = 80 * A * W ^ (s + 8) *
            ((1 + t)⁻¹ ^ 4 * M_grad + (1 + t)⁻¹ ^ 4 * KineticTransport.invSpeedSq c * M_val) := by
          ring

/-- Specialization of `norm_fderiv_momentumAverage_perturbedFlowDist_le` to
`IsSmallInitialData s η f₀` ($1 \le c \le \infty$). -/
theorem norm_fderiv_momentumAverage_perturbedFlowDist_le_of_isSmallInitialData {c : WithTop ℝ}
    {α η₀ s η : ℝ} (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) {t : ℝ} (ht : 0 ≤ t) (x : E3) :
    ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x‖ ≤
      2 * gradDensitySupConst α s * (1 + t)⁻¹ ^ 4 * η := by
  have hη_nn := hf₀.nonneg
  have hmain := norm_fderiv_momentumAverage_perturbedFlowDist_le hc hα hs hη hsmall hη_nn hη_nn
    hE hf₀.contDiff ⟨η, fun u v ↦ (hf₀.weighted_eight u v).1⟩
    (fun u v ↦ (hf₀.weighted_eight u v).2.1) (fun u v ↦ (hf₀.weighted_eight u v).2.2) ht x
  exact (hmain.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (KineticTransport.invSpeedSq_le_one hc) (by positivity)) hη_nn))
    (gradDensitySupConst_pos hα).le)).trans_eq (by ring)

/-- Product Japanese-bracket integrability and $L^1$ bound on $\mathbb{R}^3 \times \mathbb{R}^3$. -/
lemma integral_le_jb_prod_five {s η : ℝ} (hs : 3 < s) {g : E3 × E3 → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_bound : ∀ q : E3 × E3, ‖g q‖ ≤
      η * (TauCeti.PDE.japaneseBracket q.1 ^ (-s) * TauCeti.PDE.japaneseBracket q.2 ^ (-5 : ℝ))) :
    Integrable g volume ∧ ∫ q : E3 × E3, ‖g q‖ ≤
      η * (∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-s)) *
        (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)) := by
  let dom : E3 × E3 → ℝ := fun q ↦
    η * (TauCeti.PDE.japaneseBracket q.1 ^ (-s) * TauCeti.PDE.japaneseBracket q.2 ^ (-5 : ℝ))
  have hdom_int : Integrable dom volume := by
    rw [Measure.volume_eq_prod]
    exact ((integrable_jb_neg_rpow_E3 hs).mul_prod
      (integrable_jb_neg_rpow_E3 (by norm_num))).const_mul η
  have hdom_eq : ∫ q : E3 × E3, dom q = η * (∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-s)) *
      (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)) := by
    dsimp only [dom]; rw [integral_const_mul, Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (f := fun x : E3 ↦ TauCeti.PDE.japaneseBracket x ^ (-s))
        (g := fun p : E3 ↦ TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)), mul_assoc]
  have hg_int := hdom_int.mono' hg_meas (ae_of_all _ hg_bound)
  exact ⟨hg_int, (integral_mono hg_int.norm hdom_int hg_bound).trans_eq hdom_eq⟩

/-- Global $(1 + t)^{-1}$ spatial $L^1$ gradient decay bound under `IsSmallInitialData s η f₀` for
all $t \ge 0$ and $1 \le c \le \infty$. -/
theorem integral_norm_fderiv_momentumAverage_le_of_isSmallInitialData {c : WithTop ℝ}
    {α η₀ s η : ℝ} (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E : ℝ → E3 → E3} (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : E3, ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x‖ ≤
      80 * (∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-s)) *
        (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)) * (1 + t)⁻¹ * η := by
  have hη_nn := hf₀.nonneg
  set I_s := ∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-s)
  set J_5 := ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)
  have hI_nn : 0 ≤ I_s := (integral_japaneseBracket_neg_rpow_pos hs).le
  have hJ_nn : 0 ≤ J_5 := (integral_japaneseBracket_neg_rpow_pos (by norm_num)).le
  have h1t_pos : 0 < 1 + t := by linarith
  have hc_fd := hf₀.contDiff.continuous_fderiv one_ne_zero
  obtain ⟨hfd_int, hfd_le⟩ := integral_le_jb_prod_five hs hc_fd.norm.aestronglyMeasurable
    fun q ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (hf₀.norm_fderiv_le q.1 q.2).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket q.2)
          (by norm_num : (-9 : ℝ) ≤ -5))
        (mul_nonneg hη_nn (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.1) _))).trans_eq
          (by ring))
  rcases le_total t 1 with ht1 | ht1
  · have hshort := integral_norm_fderiv_momentumAverage_le_two hc hα hη hsmall hE hf₀.contDiff
      (by simpa using hfd_int) (hf₀.five_bounds (by linarith)) ht
    have h1_le : (1 : ℝ) ≤ 2 * (1 + t)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div h1t_pos]; linarith
    have hint_le : ∫ q, ‖fderiv ℝ (Function.uncurry f₀) q‖ ≤ η * I_s * J_5 := by
      simpa only [I_s, J_5, Real.norm_of_nonneg (norm_nonneg _)] using hfd_le
    calc ∫ x : E3, ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x‖
        ≤ 2 * (1 * (η * I_s * J_5)) := by linarith
      _ ≤ 2 * ((2 * (1 + t)⁻¹) * (η * I_s * J_5)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le (by positivity)) zero_le_two
      _ ≤ 80 * I_s * J_5 * (1 + t)⁻¹ * η := by
          have : 0 ≤ I_s * J_5 * (1 + t)⁻¹ * η := by positivity
          linarith
  · have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hlong := integral_norm_fderiv_momentumAverage_le_inv_time hc hα hs hη hsmall hE
      hf₀.contDiff ⟨η, fun u v ↦ ⟨(hf₀.weighted_eight u v).1, (hf₀.weighted_eight u v).2.1⟩⟩ ht_pos
    have hc1 : Continuous (fun q : E3 × E3 ↦
        TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖) :=
      ((TauCeti.PDE.contDiff_japaneseBracket.continuous.comp continuous_snd).pow 3).mul hc_fd.norm
    have hc2 : Continuous (fun q : E3 × E3 ↦ TauCeti.PDE.japaneseBracket q.2 ^ 2 * |f₀ q.1 q.2|) :=
      ((TauCeti.PDE.contDiff_japaneseBracket.continuous.comp continuous_snd).pow 2).mul
        hf₀.contDiff.continuous.abs
    have hi1 := (integral_le_jb_prod_five hs hc1.aestronglyMeasurable fun q ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.2) 3)
        (norm_nonneg _))]
      have hp39 := (jb_pow_mul_neg_rpow_le q.2 (n := 3) (k := 9) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket q.2)
          (by norm_num : (-6 : ℝ) ≤ -5))
      exact (((mul_le_mul_of_nonneg_left (hf₀.norm_fderiv_le q.1 q.2)
        (pow_nonneg (TauCeti.PDE.japaneseBracket_pos q.2).le 3)).trans <|
        le_of_eq (by ring)).trans <|
        (mul_le_mul_of_nonneg_left hp39 (mul_nonneg hη_nn
          (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.1) _))).trans_eq
          (by ring))).2
    have hi2 := (integral_le_jb_prod_five hs hc2.aestronglyMeasurable fun q ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.2) 2)
        (abs_nonneg _))]
      have hp28 := (jb_pow_mul_neg_rpow_le q.2 (n := 2) (k := 8) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket q.2)
          (by norm_num : (-6 : ℝ) ≤ -5))
      exact (((mul_le_mul_of_nonneg_left (hf₀.abs_le q.1 q.2)
        (pow_nonneg (TauCeti.PDE.japaneseBracket_pos q.2).le 2)).trans <|
        le_of_eq (by ring)).trans <|
        (mul_le_mul_of_nonneg_left hp28 (mul_nonneg hη_nn
          (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.1) _))).trans_eq
          (by ring))).2
    simp only [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg _) _)
      (norm_nonneg _)), Real.norm_of_nonneg (mul_nonneg (pow_nonneg
      (TauCeti.PDE.japaneseBracket_nonneg _) _) (abs_nonneg _))] at hi1 hi2
    have ht_inv : t⁻¹ ≤ 2 * (1 + t)⁻¹ := by
      rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ ht_pos h1t_pos]; linarith
    have h2_nn : 0 ≤ ∫ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 2 * |f₀ q.1 q.2| :=
      integral_nonneg fun q ↦ mul_nonneg (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.2) 2)
        (abs_nonneg _)
    calc ∫ x : E3, ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) x‖
        ≤ 40 * t⁻¹ * (I_s * J_5 * η) :=
          (hlong.trans (mul_le_mul_of_nonneg_left (add_le_add hi1
            (mul_le_mul (KineticTransport.invSpeedSq_le_one hc) hi2 h2_nn zero_le_one))
            (by positivity))).trans_eq (by ring)
      _ ≤ 80 * I_s * J_5 * (1 + t)⁻¹ * η :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_inv (by norm_num))
            (by positivity)).trans_eq (by ring)

end VelocityBallGradientDecay

end Papers.arxiv_2509_08072
