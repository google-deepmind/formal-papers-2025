module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Ledger, W. R. B. Lionheart, J. Elgy,
   "How far are two symmetric matrices from commuting? With an application to object
   characterisation and identification in metal detection", arXiv:2502.13038,
   https://arxiv.org/abs/2502.13038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13038.AposterioriIndicators

import PaperLib.Analysis.LipschitzMaxwellRegularity.MaxwellGraph
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Joint Lax--Milgram Existence Witnesses for Weak MPT Formulations

This module provides non-degenerate joint Lax--Milgram existence witnesses on three-dimensional
balls for the regularized and unregularized magnetostatic and eddy-current weak formulations
(`IsMPTRegMagnetostaticWeakSol`, `IsMPTRegEddyWeakSol`, `IsMPTMagnetostaticWeakSol`, and
`IsMPTEddyWeakSol`) used in Section 5 and Appendix B of P. D. Ledger, W. R. B. Lionheart, and
J. Elgy, *"How far are two symmetric matrices from commuting? With an application to object
characterisation and identification in metal detection"* (`arXiv:2502.13038v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2502_13038.exists_nonzero_isMPTRegMagnetostatic_and_eddyWeakSol`:
  non-degenerate joint Lax--Milgram existence witness for the $\varepsilon$-regularized
  magnetostatic and eddy-current weak problems on concentric balls $B(0, 1) \subset B(0, 2)$
  for every $\mu_r, \nu, \varepsilon > 0$.
* `Papers.arxiv_2502_13038.exists_nonzero_isMPTMagnetostatic_and_eddyWeakSol`:
  non-degenerate joint Lax--Milgram existence witness for the unregularized magnetostatic and
  eddy-current weak problems on $B(0, 1)$ at $\mu_r = 1$ for every $\nu > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_13038

open Filter MeasureTheory Metric Set PaperLib.Analysis.LipschitzMaxwellRegularity
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

private lemma complex_integral_conj_symm {S : Set Euclid3} {f g : Euclid3 → Vec3C} :
    ∫ ξ in S, ⟪f ξ, g ξ⟫_ℂ = star (∫ ξ in S, ⟪g ξ, f ξ⟫_ℂ) := by
  rw [show (fun ξ ↦ ⟪f ξ, g ξ⟫_ℂ) = fun ξ ↦ starRingEnd ℂ ⟪g ξ, f ξ⟫_ℂ from
      funext fun ξ ↦ (inner_conj_symm (f ξ) (g ξ)).symm, integral_conj, ← Complex.star_def]


private lemma pos_integral_cutoff_norm_sq_coordCrossField {B : Set Euclid3}
    (hbdd : Bornology.IsBounded B) {r : ℝ} (hr : 0 < r) (hrB : closedBall (0 : Euclid3) r ⊆ B)
    {ψ : Euclid3 → ℝ} (hψ_cont : Continuous ψ) (hψ_nn : ∀ ξ, 0 ≤ ψ ξ)
    (hψ_one : ∀ ξ ∈ closedBall (0 : Euclid3) r, ψ ξ = 1) (i : Fin 3) :
    0 < ∫ ξ in B, ψ ξ * ‖coordCrossField i ξ‖ ^ 2 := by
  let c : Euclid3 := (r / 2) • EuclideanSpace.single (i + 1) (1 : ℝ)
  let S : Set Euclid3 := ball c (r / 4)
  have hc_norm : ‖c‖ = r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
  have hS_sub : S ⊆ closedBall (0 : Euclid3) r := fun ξ hξ ↦ by
    rw [mem_closedBall, dist_zero_right]
    have hdist : ‖ξ - c‖ < r / 4 := by simpa [S, mem_ball, dist_eq_norm] using hξ
    linarith [norm_le_norm_add_norm_sub' ξ c]
  have hintB : IntegrableOn (fun ξ ↦ ψ ξ * ‖coordCrossField i ξ‖ ^ 2) B volume :=
    integrableOn_of_continuous_on_bounded hbdd
      (hψ_cont.mul ((contDiff_coordCrossField i).continuous.norm.pow 2))
  have hS_lb : ∀ ξ ∈ S, (r / 4) ^ 2 ≤ ψ ξ * ‖coordCrossField i ξ‖ ^ 2 := fun ξ hξ ↦ by
    have hdist : ‖ξ - c‖ < r / 4 := by simpa [S, mem_ball, dist_eq_norm] using hξ
    have hcoord : |ξ (i + 1) - r / 2| ≤ ‖ξ - c‖ := by
      simpa [c, PiLp.sub_apply] using PiLp.norm_apply_le (p := 2) (ξ - c) (i + 1)
    have hge : r / 4 ≤ ξ (i + 1) := by linarith [abs_sub_le_iff.mp hcoord]
    have hnsq : (ξ (i + 1)) ^ 2 ≤ ‖coordCrossField i ξ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      fin_cases i <;> simp [coordCrossField_apply_coord] <;> nlinarith
    rw [hψ_one ξ (hS_sub hξ), one_mul]; nlinarith
  have hposS : 0 < ∫ ξ in S, ψ ξ * ‖coordCrossField i ξ‖ ^ 2 :=
    (by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume c (by positivity)).ne'
        measure_ball_lt_top.ne) (by positivity) : 0 < ∫ _ in S, (r / 4) ^ 2).trans_le
      (setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hintB.mono_set (hS_sub.trans hrB)) measurableSet_ball hS_lb)
  exact hposS.trans_le (setIntegral_mono_set hintB
    (.of_forall fun ξ ↦ mul_nonneg (hψ_nn ξ) (sq_nonneg _))
      (Eventually.of_forall (hS_sub.trans hrB)))


/-! ### Non-Degenerate Joint Lax--Milgram Witnesses for Magnetostatic and Eddy-Current Problems -/

private lemma integral_ofReal_eq {S : Set Euclid3} {f : Euclid3 → ℝ}
    (hf : Integrable f (volume.restrict S)) :
    (∫ ξ in S, (f ξ : ℂ)) = ((∫ ξ in S, f ξ : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf

private lemma memLp_top_real_of_bdd {Ω : Set Euclid3} {a : Euclid3 → ℝ}
    (ha : Measurable a) {C : ℝ} (hC : ∀ ξ, |a ξ| ≤ C) :
    MemLp (fun ξ ↦ (a ξ : ℂ)) ∞ (volume.restrict Ω) :=
  memLp_top_of_bound
    (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable ha.aestronglyMeasurable) C
    (.of_forall fun ξ ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hC ξ)

private lemma memLp_top_inv_perm {B Ω : Set Euclid3} (hB : MeasurableSet B) {μr : ℝ}
    (hμr : 0 < μr) :
    MemLp (fun ξ ↦ (((piecewisePermeability B μr ξ)⁻¹ : ℝ) : ℂ)) ∞ (volume.restrict Ω) :=
  memLp_top_real_of_bdd (a := fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹)
    (measurable_piecewisePermeability hB μr).inv (C := max 1 μr⁻¹) fun ξ ↦ by
      rw [abs_of_pos (inv_piecewisePermeability_pos B hμr ξ)]
      exact inv_piecewisePermeability_le_max B μr ξ

private lemma integral_inv_perm_norm_sq_ge {B Ω : Set Euclid3} (hB : MeasurableSet B) {μr : ℝ}
    (hμr : 0 < μr) (u : Lp Vec3C 2 (volume.restrict Ω)) :
    min 1 μr⁻¹ * ∫ ξ in Ω, ‖u ξ‖ ^ 2 ≤
      ∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * ‖u ξ‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono (((Lp.memLp u).integrable_norm_pow two_ne_zero).const_mul _)
    (((Lp.memLp u).integrable_norm_pow two_ne_zero).bdd_mul (c := max 1 μr⁻¹)
      ((measurable_piecewisePermeability hB μr).inv).aestronglyMeasurable (.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (inv_piecewisePermeability_pos B hμr ξ)]
        exact inv_piecewisePermeability_le_max B μr ξ))
    fun ξ ↦ mul_le_mul_of_nonneg_right (min_le_inv_piecewisePermeability B μr ξ) (sq_nonneg _)

private def h0CurlSub {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) :
    Submodule ℂ (CurlEpsDivAmbient Ω) where
  carrier := {T | T ∈ curlEpsDivH0Submodule hbdd (ε := fun _ ↦ 0) (memLp_top_const (0 : ℂ)) ∧
    T.ofLp.2 = 0}
  zero_mem' := ⟨Submodule.zero_mem _, rfl⟩
  add_mem' {P Q} hP hQ := ⟨Submodule.add_mem _ hP.1 hQ.1, by
    change P.ofLp.2 + Q.ofLp.2 = 0; rw [hP.2, hQ.2, add_zero]⟩
  smul_mem' c {P} hP := ⟨Submodule.smul_mem _ c hP.1, by
    change c • P.ofLp.2 = 0; rw [hP.2, smul_zero]⟩

private lemma completeSpace_h0CurlSub {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) :
    CompleteSpace (h0CurlSub hbdd) :=
  ((isClosed_curlEpsDivH0Submodule hbdd (ε := fun _ ↦ 0) (memLp_top_const (0 : ℂ))).inter
    (isClosed_eq ((WithLp.prodContinuousLinearEquiv 2 ℂ (HCurlGraphAmbient Ω)
      (Lp ℂ 2 (volume.restrict Ω))).continuous.snd) continuous_const)).completeSpace_coe

private def h0CurlProjCLM {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) (idx : Fin 2) :
    h0CurlSub hbdd →L[ℂ] Lp Vec3C 2 (volume.restrict Ω) :=
  ((PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 2 ↦ Lp Vec3C 2 (volume.restrict Ω)) idx).comp
    ((ContinuousLinearMap.fst ℂ (HCurlGraphAmbient Ω) (Lp ℂ 2 (volume.restrict Ω))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ (HCurlGraphAmbient Ω)
        (Lp ℂ 2 (volume.restrict Ω))).toContinuousLinearMap)).comp (h0CurlSub hbdd).subtypeL

private def weightedForm {Ω : Set Euclid3} {a : Euclid3 → ℝ}
    (ha : MemLp (fun x ↦ (a x : ℂ)) ∞ (volume.restrict Ω))
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P : H →L[ℂ] Lp Vec3C 2 (volume.restrict Ω)) : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  (innerSL ℂ).bilinearComp ((epsMulL2CLM ha).comp P) P

private lemma laxMilgram_exists {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : H →L⋆[ℂ] H →L[ℂ] ℂ) {α : ℝ} (hα : 0 < α)
    (hB : ∀ u : H, α * ‖u‖ ^ 2 ≤ RCLike.re (B u u)) (ℓ : H →L[ℂ] ℂ) :
    ∃ U : H, ∀ V : H, B U V = ℓ V := by
  let T := InnerProductSpace.continuousLinearMapOfBilin B
  have hanti : AntilipschitzWith α⁻¹.toNNReal T := by
    refine ContinuousLinearMap.antilipschitz_of_bound T fun u ↦ ?_
    have hinv : 0 < α⁻¹ := inv_pos.mpr hα
    rw [Real.coe_toNNReal _ hinv.le, ← inv_mul_le_iff₀ hinv, inv_inv]
    by_cases hu : 0 < ‖u‖
    · have h1 : α * ‖u‖ ^ 2 ≤ RCLike.re ⟪T u, u⟫_ℂ := by
        rw [InnerProductSpace.continuousLinearMapOfBilin_apply]; exact hB u
      have h2 := (RCLike.re_le_norm ⟪T u, u⟫_ℂ).trans (norm_inner_le_norm (T u) u)
      nlinarith
    · simp [norm_eq_zero.mp (le_antisymm (not_lt.mp hu) (norm_nonneg u))]
  have : CompleteSpace (LinearMap.range (T : H →ₗ[ℂ] H)) :=
    (hanti.isClosed_range T.uniformContinuous).completeSpace_coe
  have htop : LinearMap.range (T : H →ₗ[ℂ] H) = ⊤ := by
    rw [← (LinearMap.range (T : H →ₗ[ℂ] H)).orthogonal_orthogonal, Submodule.eq_top_iff']
    intro v w hw
    have hw0 : w = 0 := by
      have hle : α * ‖w‖ ^ 2 ≤ 0 := by
        have h1 : RCLike.re (B w w) = RCLike.re ⟪T w, w⟫_ℂ := by
          rw [InnerProductSpace.continuousLinearMapOfBilin_apply]
        have h2 : ⟪T w, w⟫_ℂ = 0 := hw (T w) ⟨w, rfl⟩
        linarith [hB w, show RCLike.re (B w w) = 0 by rw [h1, h2, map_zero]]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        (nonpos_of_mul_nonpos_right hle hα) (sq_nonneg _)))
    rw [hw0, inner_zero_left]
  obtain ⟨U, hU⟩ : ((InnerProductSpace.toDual ℂ H).symm ℓ) ∈ LinearMap.range (T : H →ₗ[ℂ] H) := by
    rw [htop]; trivial
  change T U = (InnerProductSpace.toDual ℂ H).symm ℓ at hU
  exact ⟨U, fun V ↦ by
    rw [← InnerProductSpace.continuousLinearMapOfBilin_apply,
      show InnerProductSpace.continuousLinearMapOfBilin B = T from rfl, hU,
      InnerProductSpace.toDual_symm_apply]⟩

private def mkH0CurlZero {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {w curlw : Euclid3 → Vec3C} (hw : MemH0CurlOn Ω w curlw) : h0CurlSub hbdd := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_isBounded hbdd
  let T : CurlEpsDivAmbient Ω :=
    WithLp.toLp 2 (WithLp.toLp 2 ![hw.1.toLp w, hw.2.1.toLp curlw],
      (0 : Lp ℂ 2 (volume.restrict Ω)))
  refine ⟨T, ⟨⟨⟨Lp.memLp _, Lp.memLp _, fun Φ hΦ ↦ ?_⟩,
    ⟨by simpa using (locallyIntegrableOn_const (0 : Vec3C) :
        LocallyIntegrableOn (fun _ ↦ (0 : Vec3C)) Ω volume),
      IntegrableOn.locallyIntegrableOn
        ((Lp.memLp (0 : Lp ℂ 2 (volume.restrict Ω))).integrable one_le_two),
      fun ψ _ ↦ ?_⟩⟩, rfl⟩⟩
  · have h1 : (fun x ↦ ⟪(T.ofLp.1.ofLp 0) x, classicalCurlVec3C Φ x⟫_ℂ) =ᵐ[volume.restrict Ω]
        fun x ↦ ⟪w x, classicalCurlVec3C Φ x⟫_ℂ :=
      hw.1.coeFn_toLp.mono fun x hx ↦ by simp [T, hx]
    have h2 : (fun x ↦ ⟪(T.ofLp.1.ofLp 1) x, Φ x⟫_ℂ) =ᵐ[volume.restrict Ω]
        fun x ↦ ⟪curlw x, Φ x⟫_ℂ :=
      hw.2.1.coeFn_toLp.mono fun x hx ↦ by simp [T, hx]
    exact (integral_congr_ae h1).trans ((hw.2.2 Φ hΦ).trans (integral_congr_ae h2).symm)
  · have hae : (fun x ↦ star ((T.ofLp.2) x) * ψ x) =ᵐ[volume.restrict Ω] fun _ ↦ (0 : ℂ) :=
      (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).mono fun x hx ↦ by dsimp only [T]; rw [hx]; simp
    rw [(integral_congr_ae hae).trans (integral_zero _ _)]; simp

private lemma l2_norm_sq_eq_integral {Ω : Set Euclid3} (u : Lp Vec3C 2 (volume.restrict Ω)) :
    ‖u‖ ^ 2 = ∫ ξ in Ω, ‖u ξ‖ ^ 2 := by
  have h := congrArg Complex.re (L2.inner_def u u)
  have hcomm := (Complex.reCLM.integral_comp_comm (L2.integrable_inner u u)).symm
  simp only [Complex.reCLM_apply] at hcomm
  rw [hcomm, ← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)] at h
  exact h.trans (integral_congr_ae (.of_forall fun ξ ↦ by
    simpa [RCLike.re_eq_complex_re] using (norm_sq_eq_re_inner (𝕜 := ℂ) (u ξ)).symm))

private lemma star_weightedForm_eq {Ω : Set Euclid3} {a : Euclid3 → ℝ}
    (ha : MemLp (fun x ↦ (a x : ℂ)) ∞ (volume.restrict Ω))
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P : H →L[ℂ] Lp Vec3C 2 (volume.restrict Ω)) (U V : H) :
    star (weightedForm ha P U V) = ∫ ξ in Ω, (a ξ : ℂ) * ⟪(P V) ξ, (P U) ξ⟫_ℂ := by
  change star ⟪epsMulL2CLM ha (P U), P V⟫_ℂ = _
  rw [L2.inner_def, Complex.star_def, ← integral_conj]
  have heps : epsMulL2CLM ha (P U) = (memLp_eps_smul ha (Lp.memLp (P U))).toLp _ :=
    congrFun (epsMulL2CLM_def ha) (P U)
  refine integral_congr_ae ((MemLp.coeFn_toLp (memLp_eps_smul ha (Lp.memLp (P U)))).mono
    fun ξ hξ ↦ ?_)
  change starRingEnd ℂ ⟪(epsMulL2CLM ha (P U)) ξ, (P V) ξ⟫_ℂ = _
  rw [heps, hξ]
  change starRingEnd ℂ ⟪(a ξ : ℂ) • (P U) ξ, (P V) ξ⟫_ℂ = _
  dsimp only
  rw [inner_smul_left, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, inner_conj_symm]

private lemma weightedForm_self_eq_ofReal {Ω : Set Euclid3} {a : Euclid3 → ℝ}
    (ha : MemLp (fun x ↦ (a x : ℂ)) ∞ (volume.restrict Ω))
    (ha_int : ∀ u : Lp Vec3C 2 (volume.restrict Ω),
      Integrable (fun ξ ↦ a ξ * ‖u ξ‖ ^ 2) (volume.restrict Ω))
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P : H →L[ℂ] Lp Vec3C 2 (volume.restrict Ω)) (U : H) :
    weightedForm ha P U U = ((∫ ξ in Ω, a ξ * ‖(P U) ξ‖ ^ 2 : ℝ) : ℂ) := by
  change ⟪epsMulL2CLM ha (P U), P U⟫_ℂ = _
  rw [L2.inner_def, ← integral_ofReal_eq (ha_int (P U))]
  have heps : epsMulL2CLM ha (P U) = (memLp_eps_smul ha (Lp.memLp (P U))).toLp _ :=
    congrFun (epsMulL2CLM_def ha) (P U)
  refine integral_congr_ae ((MemLp.coeFn_toLp (memLp_eps_smul ha (Lp.memLp (P U)))).mono
    fun ξ hξ ↦ ?_)
  change ⟪(epsMulL2CLM ha (P U)) ξ, (P U) ξ⟫_ℂ = _
  rw [heps, hξ]
  change ⟪(a ξ : ℂ) • (P U) ξ, (P U) ξ⟫_ℂ = _
  dsimp only
  rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

private lemma norm_sq_h0CurlSub_eq {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    (U : h0CurlSub hbdd) :
    ‖U‖ ^ 2 = (∫ ξ in Ω, ‖(h0CurlProjCLM hbdd 0 U) ξ‖ ^ 2) +
      (∫ ξ in Ω, ‖(h0CurlProjCLM hbdd 1 U) ξ‖ ^ 2) := by
  have hz : WithLp.snd U.1 = 0 := U.2.2
  rw [← l2_norm_sq_eq_integral, ← l2_norm_sq_eq_integral]
  change ‖U.1‖ ^ 2 = ‖(WithLp.fst U.1) 0‖ ^ 2 + ‖(WithLp.fst U.1) 1‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hz, norm_zero]; ring

private lemma setIntegral_indicator_one_mul_inner {S Ω : Set Euclid3} (hS : MeasurableSet S)
    (hsub : S ⊆ Ω) {v w u : Euclid3 → Vec3C} (hvw : v =ᵐ[volume.restrict Ω] w) :
    (∫ ξ in Ω, ((S.indicator (fun _ ↦ (1 : ℝ)) ξ : ℝ) : ℂ) * ⟪v ξ, u ξ⟫_ℂ) =
      ∫ ξ in S, ⟪w ξ, u ξ⟫_ℂ := by
  have hae : (∫ ξ in Ω, ((S.indicator (fun _ ↦ (1 : ℝ)) ξ : ℝ) : ℂ) * ⟪v ξ, u ξ⟫_ℂ) =
      ∫ ξ in Ω, S.indicator (fun ξ ↦ ⟪w ξ, u ξ⟫_ℂ) ξ :=
    integral_congr_ae (hvw.mono fun ξ hξ ↦ by
      dsimp only; rw [hξ]; by_cases hmem : ξ ∈ S <;> simp [hmem])
  rw [hae, setIntegral_indicator hS, inter_eq_self_of_subset_right hsub]

private lemma integrable_inv_perm_norm_sq {B Ω : Set Euclid3} (hB : MeasurableSet B) {μr : ℝ}
    (hμr : 0 < μr) (u : Lp Vec3C 2 (volume.restrict Ω)) :
    Integrable (fun ξ ↦ (piecewisePermeability B μr ξ)⁻¹ * ‖u ξ‖ ^ 2) (volume.restrict Ω) :=
  ((Lp.memLp u).integrable_norm_pow two_ne_zero).bdd_mul (c := max 1 μr⁻¹)
    ((measurable_piecewisePermeability hB μr).inv).aestronglyMeasurable (.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (inv_piecewisePermeability_pos B hμr ξ)]
      exact inv_piecewisePermeability_le_max B μr ξ)

private lemma bilin_add_smul_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B₁ B₂ : H →L⋆[ℂ] H →L[ℂ] ℂ) (c : ℂ) (U V : H) :
    (B₁ + c • B₂) U V = B₁ U V + c * B₂ U V := rfl

private lemma bilin_rot_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B₁ B₂ B₃ : H →L⋆[ℂ] H →L[ℂ] ℂ) (r c₂ c₃ : ℂ) (U V : H) :
    (r • (B₁ + c₂ • B₂ + c₃ • B₃)) U V = r * (B₁ U V + c₂ * B₂ U V + c₃ * B₃ U V) := rfl

private lemma coerc_regMagnetostaticForm {B Ω : Set Euclid3}
    (hB : MeasurableSet B) {μr ε : ℝ} (hμr : 0 < μr)
    (hμinv : MemLp (fun ξ ↦ (((piecewisePermeability B μr ξ)⁻¹ : ℝ) : ℂ)) ∞ (volume.restrict Ω))
    (h1 : MemLp (fun _ : Euclid3 ↦ ((1 : ℝ) : ℂ)) ∞ (volume.restrict Ω))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (H : Submodule ℂ E)
    (Pf Pc : H →L[ℂ] Lp Vec3C 2 (volume.restrict Ω))
    (hnorm : ∀ U : H, ‖U‖ ^ 2 = (∫ ξ in Ω, ‖(Pf U) ξ‖ ^ 2) + (∫ ξ in Ω, ‖(Pc U) ξ‖ ^ 2))
    (U : H) :
    min (min 1 μr⁻¹) ε * ‖U‖ ^ 2 ≤
      RCLike.re ((weightedForm hμinv Pc + (ε : ℂ) • weightedForm h1 Pf) U U) := by
  have hw1 := weightedForm_self_eq_ofReal hμinv (integrable_inv_perm_norm_sq hB hμr) Pc U
  have hw2 := weightedForm_self_eq_ofReal h1 (fun u ↦ by
    simpa using (Lp.memLp u).integrable_norm_pow two_ne_zero) Pf U
  have hre : RCLike.re ((weightedForm hμinv Pc + (ε : ℂ) • weightedForm h1 Pf) U U) =
      (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * ‖(Pc U) ξ‖ ^ 2) +
        ε * ∫ ξ in Ω, ‖(Pf U) ξ‖ ^ 2 := by
    rw [bilin_add_smul_apply, hw1, hw2]
    simp only [RCLike.re_eq_complex_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, one_mul]
  have hle_c := integral_inv_perm_norm_sq_ge hB hμr (Pc U)
  have hn_f : 0 ≤ ∫ ξ in Ω, ‖(Pf U) ξ‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hn_c : 0 ≤ ∫ ξ in Ω, ‖(Pc U) ξ‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hre, hnorm U, mul_add]
  nlinarith [min_le_left (min 1 μr⁻¹) ε, min_le_right (min 1 μr⁻¹) ε]

private lemma laxMilgram_regMagnetostatic {B Ω : Set Euclid3}
    (hB : MeasurableSet B) {μr ε : ℝ} (hμr : 0 < μr) (hε : 0 < ε)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (H : Submodule ℂ E)
    [CompleteSpace H]
    (Pf Pc : H →L[ℂ] Lp Vec3C 2 (volume.restrict Ω))
    (hnorm : ∀ U : H, ‖U‖ ^ 2 = (∫ ξ in Ω, ‖(Pf U) ξ‖ ^ 2) + (∫ ξ in Ω, ‖(Pc U) ξ‖ ^ 2))
    (g : Lp Vec3C 2 (volume.restrict Ω)) :
    ∃ U : H, ∀ V : H,
      (∫ ξ in Ω, (((piecewisePermeability B μr ξ)⁻¹ : ℝ) : ℂ) * ⟪(Pc V) ξ, (Pc U) ξ⟫_ℂ) +
        (ε : ℂ) * (∫ ξ in Ω, ((1 : ℝ) : ℂ) * ⟪(Pf V) ξ, (Pf U) ξ⟫_ℂ) =
        ∫ ξ in Ω, ⟪(Pc V) ξ, g ξ⟫_ℂ := by
  have hμinv := memLp_top_inv_perm (Ω := Ω) hB hμr
  have h1 : MemLp (fun _ : Euclid3 ↦ ((1 : ℝ) : ℂ)) ∞ (volume.restrict Ω) := memLp_top_const (1 : ℂ)
  let Bform : H →L⋆[ℂ] H →L[ℂ] ℂ := weightedForm hμinv Pc + (ε : ℂ) • weightedForm h1 Pf
  obtain ⟨U, hU⟩ := laxMilgram_exists Bform (lt_min (lt_min zero_lt_one (inv_pos.mpr hμr)) hε)
    (coerc_regMagnetostaticForm hB hμr hμinv h1 H Pf Pc hnorm) ((innerSL ℂ g).comp Pc)
  refine ⟨U, fun V ↦ ?_⟩
  have hs := congrArg star (hU V)
  dsimp only [Bform] at hs
  rw [bilin_add_smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    star_add, star_mul, mul_comm _ (star (ε : ℂ)), congrFun Complex.star_def (ε : ℂ),
    Complex.conj_ofReal, star_weightedForm_eq, star_weightedForm_eq,
    congrFun Complex.star_def ⟪g, Pc V⟫_ℂ, inner_conj_symm, L2.inner_def] at hs
  exact hs

private lemma exists_isMPTRegMagnetostaticWeakSol_of_bounded {B Ω : Set Euclid3}
    (hB : MeasurableSet B) (hsub : B ⊆ Ω) (hbdd : Bornology.IsBounded Ω)
    {μr ε : ℝ} (hμr : 0 < μr) (hε : 0 < ε) :
    ∃ θ0Tildeε curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C,
      IsMPTRegMagnetostaticWeakSol B Ω μr ε θ0Tildeε curlθ0Tildeε := by
  have : CompleteSpace (h0CurlSub hbdd) := completeSpace_h0CurlSub hbdd
  let Pf := h0CurlProjCLM hbdd 0; let Pc := h0CurlProjCLM hbdd 1
  have hg (i : Fin 3) : MemLp (B.indicator fun _ : Euclid3 ↦
      ((1 - μr⁻¹ : ℝ) : ℂ) • ((2 : ℂ) • basisVec3C i)) 2 (volume.restrict Ω) :=
    (memLp_two_of_continuous_on_bounded hbdd continuous_const).indicator hB.nullMeasurableSet
  have hsol (i : Fin 3) := laxMilgram_regMagnetostatic hB hμr hε (h0CurlSub hbdd) Pf Pc
    (norm_sq_h0CurlSub_eq hbdd) ((hg i).toLp _)
  choose U hU using hsol
  refine ⟨fun i ξ ↦ (Pf (U i)) ξ, fun i ξ ↦ (Pc (U i)) ξ,
    isMPTRegMagnetostaticWeakSol_iff.mpr ⟨fun i ↦ (U i).2.1.1, fun i w curlw hw ↦ ?_⟩⟩
  let V := mkH0CurlZero hbdd hw
  have hPfV : Pf V = hw.1.toLp w := rfl
  have hPcV : Pc V = hw.2.1.toLp curlw := rfl
  have hs := hU i V
  rw [hPfV, hPcV] at hs
  have h1 : (∫ ξ in Ω, (((piecewisePermeability B μr ξ)⁻¹ : ℝ) : ℂ) *
        ⟪(hw.2.1.toLp curlw) ξ, (Pc (U i)) ξ⟫_ℂ) =
      ∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, (Pc (U i)) ξ⟫_ℂ :=
    integral_congr_ae (hw.2.1.coeFn_toLp.mono fun ξ hξ ↦ by
      dsimp only; rw [hξ, Complex.ofReal_inv])
  have h2 : (∫ ξ in Ω, ((1 : ℝ) : ℂ) * ⟪(hw.1.toLp w) ξ, (Pf (U i)) ξ⟫_ℂ) =
      ∫ ξ in Ω, ⟪w ξ, (Pf (U i)) ξ⟫_ℂ :=
    integral_congr_ae (hw.1.coeFn_toLp.mono fun ξ hξ ↦ by dsimp only; simp [hξ])
  have hR : (∫ ξ in Ω, ⟪(hw.2.1.toLp curlw) ξ, ((hg i).toLp _) ξ⟫_ℂ) =
      ∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪curlw ξ, (2 : ℂ) • basisVec3C i⟫_ℂ := by
    have hR1 : (∫ ξ in Ω, ⟪(hw.2.1.toLp curlw) ξ, ((hg i).toLp _) ξ⟫_ℂ) =
        ∫ ξ in Ω, B.indicator (fun ξ ↦ ((1 - μr⁻¹ : ℝ) : ℂ) *
          ⟪curlw ξ, (2 : ℂ) • basisVec3C i⟫_ℂ) ξ :=
      integral_congr_ae ((hw.2.1.coeFn_toLp.and (hg i).coeFn_toLp).mono fun ξ ⟨h1, h2⟩ ↦ by
        dsimp only; rw [h1, h2]; by_cases hξ : ξ ∈ B <;> simp [hξ, inner_smul_right])
    rw [hR1, setIntegral_indicator hB, inter_eq_self_of_subset_right hsub]
  rw [h1, h2, hR] at hs
  exact hs

private lemma coerc_regEddyForm {B Ω : Set Euclid3}
    (hB : MeasurableSet B) (hD : MeasurableSet (Ω \ closure B))
    {μr ν ε c_field : ℝ} (hμr : 0 < μr)
    (hc_ae : ∀ᵐ ξ ∂volume.restrict Ω,
      c_field ≤ B.indicator (fun _ ↦ ν) ξ + (Ω \ closure B).indicator (fun _ ↦ ε) ξ)
    (hμinv : MemLp (fun ξ ↦ (((piecewisePermeability B μr ξ)⁻¹ : ℝ) : ℂ)) ∞ (volume.restrict Ω))
    (h1B : MemLp (fun ξ ↦ ((B.indicator (fun _ ↦ (1 : ℝ)) ξ : ℝ) : ℂ)) ∞ (volume.restrict Ω))
    (h1D : MemLp (fun ξ ↦ (((Ω \ closure B).indicator (fun _ ↦ (1 : ℝ)) ξ : ℝ) : ℂ)) ∞
      (volume.restrict Ω))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (H : Submodule ℂ E)
    (Pf Pc : H →L[ℂ] Lp Vec3C 2 (volume.restrict Ω))
    (hnorm : ∀ U : H, ‖U‖ ^ 2 = (∫ ξ in Ω, ‖(Pf U) ξ‖ ^ 2) + (∫ ξ in Ω, ‖(Pc U) ξ‖ ^ 2))
    (U : H) :
    min (min 1 μr⁻¹) c_field * ‖U‖ ^ 2 ≤
      RCLike.re (((1 - Complex.I) • (weightedForm hμinv Pc +
        (Complex.I * (ν : ℂ)) • weightedForm h1B Pf +
        (ε : ℂ) • weightedForm h1D Pf)) U U) := by
  have hint_ind {S : Set Euclid3} (hS : MeasurableSet S) (u : Lp Vec3C 2 (volume.restrict Ω)) :
      Integrable (fun ξ ↦ S.indicator (fun _ ↦ (1 : ℝ)) ξ * ‖u ξ‖ ^ 2) (volume.restrict Ω) :=
    ((Lp.memLp u).integrable_norm_pow two_ne_zero).bdd_mul (c := 1)
      (measurable_const.indicator hS).aestronglyMeasurable
      (.of_forall fun ξ ↦ by by_cases hξ : ξ ∈ S <;> simp [hξ])
  have hw1 := weightedForm_self_eq_ofReal hμinv (integrable_inv_perm_norm_sq hB hμr) Pc U
  have hw2 := weightedForm_self_eq_ofReal h1B (hint_ind hB) Pf U
  have hw3 := weightedForm_self_eq_ofReal h1D (hint_ind hD) Pf U
  have hre : RCLike.re (((1 - Complex.I) • (weightedForm hμinv Pc +
      (Complex.I * (ν : ℂ)) • weightedForm h1B Pf +
      (ε : ℂ) • weightedForm h1D Pf)) U U) =
      (∫ ξ in Ω, (piecewisePermeability B μr ξ)⁻¹ * ‖(Pc U) ξ‖ ^ 2) +
      ν * (∫ ξ in Ω, B.indicator (fun _ ↦ (1 : ℝ)) ξ * ‖(Pf U) ξ‖ ^ 2) +
      ε * (∫ ξ in Ω, (Ω \ closure B).indicator (fun _ ↦ (1 : ℝ)) ξ * ‖(Pf U) ξ‖ ^ 2) := by
    rw [bilin_rot_apply, hw1, hw2, hw3]
    simp only [RCLike.re_eq_complex_re]
    simp; ring
  have hle_c := integral_inv_perm_norm_sq_ge hB hμr (Pc U)
  have hle_f : c_field * ∫ ξ in Ω, ‖(Pf U) ξ‖ ^ 2 ≤
      ν * (∫ ξ in Ω, B.indicator (fun _ ↦ (1 : ℝ)) ξ * ‖(Pf U) ξ‖ ^ 2) +
      ε * (∫ ξ in Ω, (Ω \ closure B).indicator (fun _ ↦ (1 : ℝ)) ξ * ‖(Pf U) ξ‖ ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_ind hB (Pf U)).const_mul ν) ((hint_ind hD (Pf U)).const_mul ε)]
    refine integral_mono_ae
      (((Lp.memLp (Pf U)).integrable_norm_pow two_ne_zero).const_mul c_field)
      (((hint_ind hB (Pf U)).const_mul ν).add ((hint_ind hD (Pf U)).const_mul ε)) ?_
    filter_upwards [hc_ae] with ξ hξ
    have hpt : ν * (B.indicator (fun _ ↦ (1 : ℝ)) ξ * ‖(Pf U) ξ‖ ^ 2) +
        ε * ((Ω \ closure B).indicator (fun _ ↦ (1 : ℝ)) ξ * ‖(Pf U) ξ‖ ^ 2) =
        (B.indicator (fun _ ↦ ν) ξ +
          (Ω \ closure B).indicator (fun _ ↦ ε) ξ) * ‖(Pf U) ξ‖ ^ 2 := by
      by_cases h1 : ξ ∈ B <;> by_cases h2 : ξ ∈ Ω \ closure B <;> simp [h1, h2]; ring
    rw [hpt]; exact mul_le_mul_of_nonneg_right hξ (sq_nonneg _)
  have hn_f : 0 ≤ ∫ ξ in Ω, ‖(Pf U) ξ‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hn_c : 0 ≤ ∫ ξ in Ω, ‖(Pc U) ξ‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hre, hnorm U, mul_add]
  nlinarith [min_le_left (min 1 μr⁻¹) c_field, min_le_right (min 1 μr⁻¹) c_field]

private lemma laxMilgram_regEddy {B Ω : Set Euclid3}
    (hB : MeasurableSet B) (hD : MeasurableSet (Ω \ closure B))
    {μr ν ε c_field : ℝ} (hμr : 0 < μr) (hc_pos : 0 < c_field)
    (hc_ae : ∀ᵐ ξ ∂volume.restrict Ω,
      c_field ≤ B.indicator (fun _ ↦ ν) ξ + (Ω \ closure B).indicator (fun _ ↦ ε) ξ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (H : Submodule ℂ E)
    [CompleteSpace H]
    (Pf Pc : H →L[ℂ] Lp Vec3C 2 (volume.restrict Ω))
    (hnorm : ∀ U : H, ‖U‖ ^ 2 = (∫ ξ in Ω, ‖(Pf U) ξ‖ ^ 2) + (∫ ξ in Ω, ‖(Pc U) ξ‖ ^ 2))
    (f : Lp Vec3C 2 (volume.restrict Ω)) :
    ∃ U : H, ∀ V : H,
      (∫ ξ in Ω, (((piecewisePermeability B μr ξ)⁻¹ : ℝ) : ℂ) * ⟪(Pc V) ξ, (Pc U) ξ⟫_ℂ) -
        Complex.I * (ν : ℂ) *
          (∫ ξ in Ω, ((B.indicator (fun _ ↦ (1 : ℝ)) ξ : ℝ) : ℂ) * ⟪(Pf V) ξ, (Pf U) ξ⟫_ℂ) +
        (ε : ℂ) *
          (∫ ξ in Ω, (((Ω \ closure B).indicator (fun _ ↦ (1 : ℝ)) ξ : ℝ) : ℂ) *
            ⟪(Pf V) ξ, (Pf U) ξ⟫_ℂ) =
        Complex.I * (ν : ℂ) * (∫ ξ in Ω, ⟪(Pf V) ξ, f ξ⟫_ℂ) := by
  have hμinv := memLp_top_inv_perm (Ω := Ω) hB hμr
  have h1B : MemLp (fun ξ ↦ ((B.indicator (fun _ ↦ (1 : ℝ)) ξ : ℝ) : ℂ)) ∞ (volume.restrict Ω) :=
    memLp_top_real_of_bdd (C := 1) (measurable_const.indicator hB) fun ξ ↦ by
      by_cases hξ : ξ ∈ B <;> simp [hξ]
  have h1D : MemLp (fun ξ ↦ (((Ω \ closure B).indicator (fun _ ↦ (1 : ℝ)) ξ : ℝ) : ℂ)) ∞
      (volume.restrict Ω) :=
    memLp_top_real_of_bdd (C := 1) (measurable_const.indicator hD) fun ξ ↦ by
      by_cases hξ : ξ ∈ Ω \ closure B <;> simp [hξ]
  let Brot : H →L⋆[ℂ] H →L[ℂ] ℂ :=
    (1 - Complex.I) • (weightedForm hμinv Pc + (Complex.I * (ν : ℂ)) • weightedForm h1B Pf +
      (ε : ℂ) • weightedForm h1D Pf)
  obtain ⟨U, hU⟩ := laxMilgram_exists Brot (lt_min (lt_min zero_lt_one (inv_pos.mpr hμr)) hc_pos)
    (coerc_regEddyForm hB hD hμr hc_ae hμinv h1B h1D H Pf Pc hnorm)
    ((1 - Complex.I) • ((-Complex.I * (ν : ℂ)) • ((innerSL ℂ f).comp Pf)))
  refine ⟨U, fun V ↦ ?_⟩
  have h1mI : (1 - Complex.I : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this
  have hUV : (1 - Complex.I) * (weightedForm hμinv Pc U V +
      (Complex.I * (ν : ℂ)) * weightedForm h1B Pf U V + (ε : ℂ) * weightedForm h1D Pf U V) =
      (1 - Complex.I) * ((-Complex.I * (ν : ℂ)) * ⟪f, Pf V⟫_ℂ) := hU V
  have hs := congrArg star (mul_left_cancel₀ h1mI hUV)
  simp only [star_add, star_mul, star_neg, star_weightedForm_eq, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal] at hs
  rw [inner_conj_symm, L2.inner_def] at hs
  linear_combination hs

private lemma exists_isMPTRegEddyWeakSol_of_coercive {B Ω : Set Euclid3}
    (hB : MeasurableSet B) (hΩ : MeasurableSet Ω) (hsub : B ⊆ Ω) (hbdd : Bornology.IsBounded Ω)
    {μr ν ε c_field : ℝ} (hμr : 0 < μr) (hc_pos : 0 < c_field)
    (hc_ae : ∀ᵐ ξ ∂volume.restrict Ω,
      c_field ≤ B.indicator (fun _ ↦ ν) ξ + (Ω \ closure B).indicator (fun _ ↦ ε) ξ)
    {θ0Tilde : Fin 3 → Euclid3 → Vec3C} (hθ0 : ∀ i, MemLp (θ0Tilde i) 2 (volume.restrict B)) :
    ∃ θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C,
      IsMPTRegEddyWeakSol B Ω μr ν ε θ0Tilde θ1ε curlθ1ε := by
  have : CompleteSpace (h0CurlSub hbdd) := completeSpace_h0CurlSub hbdd
  let Pf := h0CurlProjCLM hbdd 0; let Pc := h0CurlProjCLM hbdd 1
  have hD : MeasurableSet (Ω \ closure B) := hΩ.diff isClosed_closure.measurableSet
  have hf_ind (i : Fin 3) : MemLp (B.indicator (theta0Total θ0Tilde i)) 2 (volume.restrict Ω) := by
    rw [memLp_indicator_iff_restrict hB.nullMeasurableSet, Measure.restrict_restrict hB,
      inter_eq_self_of_subset_left hsub,
      show theta0Total θ0Tilde i = θ0Tilde i + coordCrossField i from
        funext (theta0Total_apply θ0Tilde i)]
    exact (hθ0 i).add
      (memLp_two_of_continuous_on_bounded (hbdd.subset hsub)
        (contDiff_coordCrossField i).continuous)
  have hsol (i : Fin 3) := laxMilgram_regEddy hB hD hμr hc_pos hc_ae (h0CurlSub hbdd) Pf Pc
    (norm_sq_h0CurlSub_eq hbdd) ((hf_ind i).toLp _)
  choose U hU using hsol
  refine ⟨fun i ξ ↦ (Pf (U i)) ξ, fun i ξ ↦ (Pc (U i)) ξ,
    isMPTRegEddyWeakSol_iff.mpr ⟨fun i ↦ (U i).2.1.1, fun i w curlw hw ↦ ?_⟩⟩
  let V := mkH0CurlZero hbdd hw
  have hPfV : Pf V = hw.1.toLp w := rfl
  have hPcV : Pc V = hw.2.1.toLp curlw := rfl
  have hs := hU i V
  rw [hPfV, hPcV] at hs
  have h1 : (∫ ξ in Ω, (((piecewisePermeability B μr ξ)⁻¹ : ℝ) : ℂ) *
        ⟪(hw.2.1.toLp curlw) ξ, (Pc (U i)) ξ⟫_ℂ) =
      ∫ ξ in Ω, ((piecewisePermeability B μr ξ)⁻¹ : ℂ) * ⟪curlw ξ, (Pc (U i)) ξ⟫_ℂ :=
    integral_congr_ae (hw.2.1.coeFn_toLp.mono fun ξ hξ ↦ by
      dsimp only; rw [hξ, Complex.ofReal_inv])
  have hR : (∫ ξ in Ω, ⟪(hw.1.toLp w) ξ, ((hf_ind i).toLp _) ξ⟫_ℂ) =
      ∫ ξ in B, ⟪w ξ, theta0Total θ0Tilde i ξ⟫_ℂ := by
    have hR1 : (∫ ξ in Ω, ⟪(hw.1.toLp w) ξ, ((hf_ind i).toLp _) ξ⟫_ℂ) =
        ∫ ξ in Ω, B.indicator (fun ξ ↦ ⟪w ξ, theta0Total θ0Tilde i ξ⟫_ℂ) ξ :=
      integral_congr_ae ((hw.1.coeFn_toLp.and (hf_ind i).coeFn_toLp).mono fun ξ ⟨h1, h2⟩ ↦ by
        dsimp only; rw [h1, h2]; by_cases hmem : ξ ∈ B <;> simp [hmem])
    rw [hR1, setIntegral_indicator hB, inter_eq_self_of_subset_right hsub]
  rw [h1, setIntegral_indicator_one_mul_inner hB hsub hw.1.coeFn_toLp,
    setIntegral_indicator_one_mul_inner hD sdiff_subset hw.1.coeFn_toLp, hR] at hs
  exact hs

private lemma memH0CurlOn_ball_of_contDiff_tsupport {R : ℝ} (hR : 0 < R)
    {u : Euclid3 → Vec3C} (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ ball (0 : Euclid3) R) :
    MemH0CurlOn (ball (0 : Euclid3) R) u (classicalCurlVec3C u) := by
  refine ⟨memLp_two_of_continuous_on_bounded isBounded_ball hu.continuous,
    memLp_two_of_continuous_on_bounded isBounded_ball (contDiff_classicalCurlVec3C hu).continuous,
    fun Φ hΦ ↦ ?_⟩
  have hid := (hasTangentialTraceOn_of_contDiff isOpen_ball isBounded_ball
    (isGaussGreenBoundaryDomain_ball3 0 hR) hu).2.2.2.2 Φ hΦ
  have hbd0 : ∫ x in frontier (ball (0 : Euclid3) R),
      ⟪crossVec3C (u x) (realToVec3C ((ballGaussGreenBundle3 0 R).outwardNormal x)),
        Φ x⟫_ℂ ∂(ballGaussGreenBundle3 0 R).boundaryMeasure = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [isOpen_ball.frontier_eq] at hx
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx.2 (hsupp hm)]
  rw [hbd0] at hid; exact sub_eq_zero.mp hid

private lemma classicalCurlVec3C_eq_of_eventuallyEq {u v : Euclid3 → Vec3C} {x : Euclid3}
    (h : u =ᶠ[𝓝 x] v) : classicalCurlVec3C u x = classicalCurlVec3C v x := by
  have hp (j k : Fin 3) : partialDerivComplex j (fun y ↦ u y k) x =
      partialDerivComplex j (fun y ↦ v y k) x := by
    rw [partialDerivComplex_apply, partialDerivComplex_apply,
      Filter.EventuallyEq.fderiv_eq (show (fun y ↦ u y k) =ᶠ[𝓝 x] (fun y ↦ v y k) from
        h.mono fun y hy ↦ congrArg (fun w : Vec3C ↦ w k) hy)]
  ext m; fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, classicalCurlVec3C_apply_zero,
      classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, hp]

private lemma classicalCurlVec3C_zero_of_eventuallyEq_zero {u : Euclid3 → Vec3C} {x : Euclid3}
    (h : u =ᶠ[𝓝 x] 0) : classicalCurlVec3C u x = 0 := by
  rw [classicalCurlVec3C_eq_of_eventuallyEq h]
  ext m; fin_cases m <;>
    simp [classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two]

private lemma not_ae_zero_eddy_mu_one_ball {R ν ε : ℝ} (hR : 1 ≤ R) (hν : 0 < ν)
    {θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C}
    (hreg1 : IsMPTRegEddyWeakSol (ball (0 : Euclid3) 1) (ball (0 : Euclid3) R) 1 ν ε
      (fun _ _ ↦ 0) θ1 curlθ1) (i : Fin 3) :
    ¬ (θ1 i =ᵐ[volume.restrict (ball (0 : Euclid3) 1)] 0) := by
  intro hae0
  let B : Set Euclid3 := ball (0 : Euclid3) 1; let Ω : Set Euclid3 := ball (0 : Euclid3) R
  have hsub : B ⊆ Ω := Metric.ball_subset_ball hR
  obtain ⟨ψ, hψ_cd, hψ_rng, hψ_one, _, hψ_supp⟩ :=
    (isCompact_closedBall (0 : Euclid3) (1 / 2)).exists_contDiff_cutoff isOpen_ball
      (Metric.closedBall_subset_ball (by norm_num) : closedBall (0 : Euclid3) (1 / 2) ⊆ B)
  let w : Euclid3 → Vec3C := fun ξ ↦ (ψ ξ : ℂ) • coordCrossField i ξ
  have hw_cd : ContDiff ℝ ∞ w :=
    (Complex.ofRealCLM.contDiff.comp hψ_cd).smul (contDiff_coordCrossField i)
  have hw_suppB : tsupport w ⊆ B :=
    (tsupport_smul_subset_left _ _).trans
      ((tsupport_comp_subset Complex.ofReal_zero ψ).trans hψ_supp)
  have hreg1' := isMPTRegEddyWeakSol_iff.mp hreg1
  have htest := hreg1'.2 i w (classicalCurlVec3C w)
    (memH0CurlOn_ball_of_contDiff_tsupport (by linarith) hw_cd (hw_suppB.trans hsub))
  have hterm1 : (∫ ξ in Ω, ((piecewisePermeability B 1 ξ)⁻¹ : ℂ) *
      ⟪classicalCurlVec3C w ξ, curlθ1 i ξ⟫_ℂ) = 0 := by
    have hperm : (∫ ξ in Ω, ((piecewisePermeability B 1 ξ)⁻¹ : ℂ) *
        ⟪classicalCurlVec3C w ξ, curlθ1 i ξ⟫_ℂ) =
        star (∫ ξ in Ω, ⟪curlθ1 i ξ, classicalCurlVec3C w ξ⟫_ℂ) := by
      rw [← complex_integral_conj_symm]
      exact integral_congr_ae (.of_forall fun ξ ↦ by by_cases hξ : ξ ∈ B <;> simp [hξ])
    rw [hperm, ← (hreg1'.1 i).2.2 (classicalCurlVec3C w) (contDiff_classicalCurlVec3C hw_cd)]
    have hae_cc : (fun ξ ↦ ⟪θ1 i ξ,
      classicalCurlVec3C (classicalCurlVec3C w) ξ⟫_ℂ) =ᵐ[volume.restrict Ω]
        fun _ ↦ (0 : ℂ) := by
      have hnull : volume ({ξ | θ1 i ξ ≠ 0} ∩ B) = 0 := by
        rwa [← Measure.restrict_apply' measurableSet_ball]
      rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_ball]
      refine measure_mono_null (fun ξ hξ ↦ ?_) hnull
      by_cases hξB : ξ ∈ B
      · exact ⟨fun h0 ↦ hξ.1 (by simp [h0]), hξB⟩
      · exfalso
        have hopen : IsOpen (tsupport w)ᶜ := (isClosed_tsupport w).isOpen_compl
        have hcw0 : classicalCurlVec3C w =ᶠ[𝓝 ξ] 0 := by
          filter_upwards [hopen.mem_nhds fun hm ↦ hξB (hw_suppB hm)] with y hy
          have hw0 : w =ᶠ[𝓝 y] 0 :=
            Filter.Eventually.mono (hopen.mem_nhds hy) fun _ hz ↦
              image_eq_zero_of_notMem_tsupport hz
          exact classicalCurlVec3C_zero_of_eventuallyEq_zero hw0
        exact hξ.1 (by simp [classicalCurlVec3C_zero_of_eventuallyEq_zero hcw0])
    rw [(integral_congr_ae hae_cc).trans (integral_zero _ _), star_zero]
  have hterm2 : (∫ ξ in B, ⟪w ξ, θ1 i ξ⟫_ℂ) = 0 :=
    (integral_congr_ae (show (fun ξ ↦ ⟪w ξ, θ1 i ξ⟫_ℂ) =ᵐ[volume.restrict B] fun _ ↦ (0 : ℂ) from
      hae0.mono fun ξ hξ ↦ by simp [hξ])).trans (integral_zero _ _)
  have hterm3 : (∫ ξ in (Ω \ closure B), ⟪w ξ, θ1 i ξ⟫_ℂ) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hξ.2 (subset_closure (hw_suppB hm))]
  rw [hterm1, hterm2, hterm3] at htest; simp only [mul_zero, sub_zero, add_zero] at htest
  have hrhs0 := (mul_eq_zero.mp htest.symm).resolve_left
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hν.ne'))
  have hre0 : (∫ ξ in B, ψ ξ * ‖coordCrossField i ξ‖ ^ 2) = 0 := by
    have hint_ψ : Integrable (fun ξ ↦ ψ ξ * ‖coordCrossField i ξ‖ ^ 2) (volume.restrict B) :=
      integrableOn_of_continuous_on_bounded isBounded_ball
        (hψ_cd.continuous.mul ((contDiff_coordCrossField i).continuous.norm.pow 2))
    have heq : (∫ ξ in B, ⟪w ξ, theta0Total (fun _ _ ↦ 0) i ξ⟫_ℂ) =
        ((∫ ξ in B, ψ ξ * ‖coordCrossField i ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_ofReal_eq hint_ψ]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [w, theta0Total_apply, zero_add, inner_smul_left, Complex.conj_ofReal,
        inner_self_eq_norm_sq_to_K]; push_cast; rfl
    exact Complex.ofReal_eq_zero.mp (heq.symm.trans hrhs0)
  have hpos := pos_integral_cutoff_norm_sq_coordCrossField isBounded_ball
    (by norm_num : (0 : ℝ) < 1 / 2)
    (Metric.closedBall_subset_ball (by norm_num) : closedBall (0 : Euclid3) (1 / 2) ⊆ B)
    hψ_cd.continuous (fun ξ ↦ (hψ_rng ⟨ξ, rfl⟩).1) (fun ξ hξ ↦ interior_subset (hψ_one hξ)) i
  linarith

private lemma not_ae_zero_curl_mag_of_mu_ne_one {μr ε : ℝ} (hμr : 0 < μr) (hμ1 : μr ≠ 1)
    (hε : 0 < ε) {θ0Tildeε curlθ0Tildeε : Fin 3 → Euclid3 → Vec3C}
    (hreg0 : IsMPTRegMagnetostaticWeakSol (ball (0 : Euclid3) 1) (ball (0 : Euclid3) 2) μr ε
      θ0Tildeε curlθ0Tildeε) (i : Fin 3) :
    ¬ (curlθ0Tildeε i =ᵐ[volume.restrict (ball (0 : Euclid3) 2)] 0) := by
  intro hae_c0
  let B : Set Euclid3 := ball (0 : Euclid3) 1; let Ω : Set Euclid3 := ball (0 : Euclid3) 2
  have hsub : B ⊆ Ω := Metric.ball_subset_ball (by norm_num)
  have hreg0' := isMPTRegMagnetostaticWeakSol_iff.mp hreg0
  have hself := hreg0'.2 i (θ0Tildeε i) (curlθ0Tildeε i) (hreg0'.1 i)
  have hz1 : (fun ξ ↦ ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
      ⟪curlθ0Tildeε i ξ, curlθ0Tildeε i ξ⟫_ℂ) =ᵐ[volume.restrict Ω] fun _ ↦ (0 : ℂ) :=
    hae_c0.mono fun ξ hξ ↦ by simp [hξ]
  have hz2 : (fun ξ ↦ ((1 - μr⁻¹ : ℝ) : ℂ) * ⟪curlθ0Tildeε i ξ, (2 : ℂ) • basisVec3C i⟫_ℂ)
      =ᵐ[volume.restrict B] fun _ ↦ (0 : ℂ) :=
    (ae_restrict_of_ae_restrict_of_subset hsub hae_c0).mono fun ξ hξ ↦ by simp [hξ]
  rw [(integral_congr_ae hz1).trans (integral_zero _ _),
    (integral_congr_ae hz2).trans (integral_zero _ _), zero_add] at hself
  have hae_u0 : θ0Tildeε i =ᵐ[volume.restrict Ω] 0 := by
    have h0 := (mul_eq_zero.mp hself).resolve_left (Complex.ofReal_ne_zero.mpr hε.ne')
    have hu_int0 : ∫ ξ in Ω, ‖θ0Tildeε i ξ‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp <| by
      rw [← integral_ofReal_eq ((hreg0'.1 i).1.integrable_norm_pow two_ne_zero)]
      refine (integral_congr_ae (.of_forall fun ξ ↦ ?_)).trans h0
      dsimp only
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      ((hreg0'.1 i).1.integrable_norm_pow two_ne_zero)).mp hu_int0] with ξ hξ
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hξ)
  obtain ⟨χ, hχ_cd, _, hχ_one, _, hχ_supp⟩ :=
    (isCompact_closedBall (0 : Euclid3) 1).exists_contDiff_cutoff isOpen_ball
      (Metric.closedBall_subset_ball (by norm_num) : closedBall (0 : Euclid3) 1 ⊆ Ω)
  let w : Euclid3 → Vec3C := fun ξ ↦ (χ ξ : ℂ) • coordCrossField i ξ
  have hw_cd : ContDiff ℝ ∞ w :=
    (Complex.ofRealCLM.contDiff.comp hχ_cd).smul (contDiff_coordCrossField i)
  have htest := hreg0'.2 i w (classicalCurlVec3C w) (memH0CurlOn_ball_of_contDiff_tsupport
    (by norm_num) hw_cd ((tsupport_smul_subset_left _ _).trans
      ((tsupport_comp_subset Complex.ofReal_zero χ).trans hχ_supp)))
  have hz3 : (fun ξ ↦ ((piecewisePermeability B μr ξ)⁻¹ : ℂ) *
      ⟪classicalCurlVec3C w ξ, curlθ0Tildeε i ξ⟫_ℂ) =ᵐ[volume.restrict Ω] fun _ ↦ (0 : ℂ) :=
    hae_c0.mono fun ξ hξ ↦ by simp [hξ]
  have hz4 : (fun ξ ↦ ⟪w ξ, θ0Tildeε i ξ⟫_ℂ) =ᵐ[volume.restrict Ω] fun _ ↦ (0 : ℂ) :=
    hae_u0.mono fun ξ hξ ↦ by simp [hξ]
  rw [(integral_congr_ae hz3).trans (integral_zero _ _),
    (integral_congr_ae hz4).trans (integral_zero _ _), mul_zero, add_zero] at htest
  have hR_val : (∫ ξ in B, ((1 - μr⁻¹ : ℝ) : ℂ) *
        ⟪classicalCurlVec3C w ξ, (2 : ℂ) • basisVec3C i⟫_ℂ) =
      (((volume B).toReal * (4 * (1 - μr⁻¹)) : ℝ) : ℂ) := by
    have hpt : ∀ ξ ∈ B, ((1 - μr⁻¹ : ℝ) : ℂ) *
        ⟪classicalCurlVec3C w ξ, (2 : ℂ) • basisVec3C i⟫_ℂ = ((4 * (1 - μr⁻¹) : ℝ) : ℂ) := by
      intro ξ hξ
      have hnhds : w =ᶠ[𝓝 ξ] coordCrossField i :=
        Filter.Eventually.mono
          (isOpen_interior.mem_nhds (hχ_one (Metric.ball_subset_closedBall hξ)))
          fun y hy ↦ by
            have hχy : χ y = 1 := interior_subset hy
            simp [w, hχy]
      rw [classicalCurlVec3C_eq_of_eventuallyEq hnhds, classicalCurlVec3C_coordCrossField,
        inner_smul_left, inner_smul_right, inner_basisVec3C]
      simp [map_ofNat]; ring
    rw [setIntegral_congr_fun measurableSet_ball hpt, setIntegral_const, Measure.real,
      Complex.real_smul]; push_cast; rfl
  rw [hR_val] at htest
  have hvol_pos : 0 < (volume B).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  exact mul_ne_zero hvol_pos.ne'
    (mul_ne_zero (by norm_num) fun h ↦ hμ1 (by field_simp at h; linarith))
    (Complex.ofReal_eq_zero.mp htest.symm)

/-- Non-degenerate joint Lax--Milgram existence witness for the $\varepsilon$-regularized
magnetostatic and eddy-current weak formulations (`IsMPTRegMagnetostaticWeakSol` and
`IsMPTRegEddyWeakSol`) on concentric three-dimensional balls $B(0, 1) \subset B(0, 2)$ for every
$\mu_r, \nu, \varepsilon > 0$. -/
theorem exists_nonzero_isMPTRegMagnetostatic_and_eddyWeakSol {μr ν ε : ℝ}
    (hμr : 0 < μr) (hν : 0 < ν) (hε : 0 < ε) :
    let B : Set Euclid3 := ball (0 : Euclid3) 1
    let Ω : Set Euclid3 := ball (0 : Euclid3) 2
    ∃ θ0Tildeε curlθ0Tildeε θ1ε curlθ1ε : Fin 3 → Euclid3 → Vec3C,
      MeasurableSet B ∧ B ⊆ Ω ∧ Bornology.IsBounded B ∧
      IsMPTRegMagnetostaticWeakSol B Ω μr ε θ0Tildeε curlθ0Tildeε ∧
      IsMPTRegEddyWeakSol B Ω μr ν ε θ0Tildeε θ1ε curlθ1ε ∧
      (μr = 1 → ∀ i : Fin 3, ¬ (θ1ε i =ᵐ[volume.restrict B] 0)) ∧
      (μr ≠ 1 → ∀ i : Fin 3, ¬ (curlθ0Tildeε i =ᵐ[volume.restrict Ω] 0)) := by
  intro B Ω
  have hsub : B ⊆ Ω := Metric.ball_subset_ball (by norm_num)
  have hc_ae : ∀ᵐ ξ ∂volume.restrict Ω,
      min ν ε ≤ B.indicator (fun _ ↦ ν) ξ + (Ω \ closure B).indicator (fun _ ↦ ε) ξ := by
    have hae_ne : ∀ᵐ ξ ∂volume.restrict Ω, ξ ∉ sphere (0 : Euclid3) 1 := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_ball]
      exact measure_mono_null (fun ξ hξ ↦ by simpa using hξ.1) (Measure.addHaar_sphere volume 0 1)
    filter_upwards [ae_restrict_mem measurableSet_ball, hae_ne] with ξ hξΩ hξS
    by_cases hξB : ξ ∈ B
    · have hnotD : ξ ∉ Ω \ closure B := fun h ↦ h.2 (subset_closure hξB)
      simp [hξB, hnotD]
    · have hnotcl : ξ ∉ closure B := by
        rw [closure_ball (0 : Euclid3) one_ne_zero]
        exact fun hcl ↦ hξS (by
          rw [mem_sphere]
          exact le_antisymm (mem_closedBall.mp hcl) (not_lt.mp (by simpa [B, mem_ball] using hξB)))
      have hD : ξ ∈ Ω \ closure B := ⟨hξΩ, hnotcl⟩
      simp [hξB, hD]
  by_cases hμ1 : μr = 1
  · subst hμ1
    obtain ⟨θ1ε, curlθ1ε, hreg1⟩ := exists_isMPTRegEddyWeakSol_of_coercive measurableSet_ball
      measurableSet_ball hsub isBounded_ball zero_lt_one (lt_min hν hε) hc_ae
      (fun _ ↦ MemLp.zero)
    exact ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, θ1ε, curlθ1ε, measurableSet_ball, hsub, isBounded_ball,
      isMPTRegMagnetostaticWeakSol_zero_of_mu_one B Ω ε, hreg1,
      fun _ i ↦ not_ae_zero_eddy_mu_one_ball (by norm_num) hν hreg1 i, fun h ↦ (h rfl).elim⟩
  · obtain ⟨θ0Tildeε, curlθ0Tildeε, hreg0⟩ := exists_isMPTRegMagnetostaticWeakSol_of_bounded
      measurableSet_ball hsub isBounded_ball hμr hε
    obtain ⟨θ1ε, curlθ1ε, hreg1⟩ := exists_isMPTRegEddyWeakSol_of_coercive measurableSet_ball
      measurableSet_ball hsub isBounded_ball hμr (lt_min hν hε) hc_ae
      (fun i ↦ ((isMPTRegMagnetostaticWeakSol_iff.mp hreg0).1 i).1.mono_measure
        (Measure.restrict_mono hsub le_rfl))
    exact ⟨θ0Tildeε, curlθ0Tildeε, θ1ε, curlθ1ε, measurableSet_ball, hsub, isBounded_ball,
      hreg0, hreg1, fun h ↦ (hμ1 h).elim,
      fun _ i ↦ not_ae_zero_curl_mag_of_mu_ne_one hμr hμ1 hε hreg0 i⟩

/-- Non-degenerate joint Lax--Milgram existence witness for the unregularized magnetostatic and
eddy-current weak formulations (`IsMPTMagnetostaticWeakSol` and `IsMPTEddyWeakSol`) on the unit
ball $B = \Omega = B(0, 1) \subset \mathbb{R}^3$ at $\mu_r = 1$ for every $\nu > 0$. -/
theorem exists_nonzero_isMPTMagnetostatic_and_eddyWeakSol {ν : ℝ} (hν : 0 < ν) :
    let B : Set Euclid3 := ball (0 : Euclid3) 1
    ∃ θ0Tilde curlθ0Tilde θ1 curlθ1 : Fin 3 → Euclid3 → Vec3C,
      MeasurableSet B ∧ B ⊆ B ∧ Bornology.IsBounded B ∧
      IsMPTMagnetostaticWeakSol B B 1 θ0Tilde curlθ0Tilde ∧
      IsMPTEddyWeakSol B B 1 ν θ0Tilde θ1 curlθ1 ∧
      (∀ i : Fin 3, ¬ (θ1 i =ᵐ[volume.restrict B] 0)) := by
  intro B
  have hdiff_empty : B \ closure B = ∅ := sdiff_eq_empty.mpr subset_closure
  have hc_ae : ∀ᵐ ξ ∂volume.restrict B,
      ν ≤ B.indicator (fun _ ↦ ν) ξ + (B \ closure B).indicator (fun _ ↦ (0 : ℝ)) ξ := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ; simp [hξ, hdiff_empty]
  obtain ⟨θ1, curlθ1, hreg1⟩ := exists_isMPTRegEddyWeakSol_of_coercive measurableSet_ball
    measurableSet_ball Subset.rfl isBounded_ball zero_lt_one hν hc_ae (fun _ ↦ MemLp.zero)
  refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, θ1, curlθ1, measurableSet_ball, Subset.rfl, isBounded_ball,
    isMPTMagnetostaticWeakSol_zero_of_mu_one B B,
    isMPTEddyWeakSol_iff.mpr ⟨(isMPTRegEddyWeakSol_iff.mp hreg1).1, fun i ↦ ?_,
      fun i w curlw hw ↦ by simpa using (isMPTRegEddyWeakSol_iff.mp hreg1).2 i w curlw hw⟩,
    fun i ↦ not_ae_zero_eddy_mu_one_ball le_rfl hν hreg1 i⟩
  rw [hdiff_empty, hasWeakDivOn_iff, hasWeakEpsDivOn_iff]
  exact ⟨integrableOn_empty.locallyIntegrableOn, integrableOn_empty.locallyIntegrableOn,
    fun _ _ ↦ by simp⟩

end Papers.arxiv_2502_13038
