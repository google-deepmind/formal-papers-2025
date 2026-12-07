module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Nedeljkov, Sanja Ružičić,
   "Spherically symmetric collapsing solution in the form of shadow wave", arXiv:2508.12492,
   https://arxiv.org/abs/2508.12492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12492.ShadowWaveCore
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial-Cone Smooth Cutoff and Boundary-Layer Integration by Parts

Smooth radial-cone cutoff infrastructure on `{ (x, t) ∈ ℝ³ × (0, ∞) | ε t < ‖x‖ }` used to
prove the spacetime weak divergence identity in Section 2 of Nedeljkov and Ružičić
(`arXiv:2508.12492v1`, `Gravitational_collapse_HE_v2.tex` lines 247–256 and 368–378).

## Main declarations

- `Papers.arxiv_2508_12492.extCutoff`,
  `Papers.arxiv_2508_12492.contDiffOn_extCutoff`,
  `Papers.arxiv_2508_12492.extCutoff_partials`
- `Papers.arxiv_2508_12492.contDiffOn_norm_prod_fst`,
  `Papers.arxiv_2508_12492.contDiffOn_radialTimeScalar`,
  `Papers.arxiv_2508_12492.contDiffOn_radialUnitDir_coord`,
  `Papers.arxiv_2508_12492.hasDerivAt_uncurry_fst`,
  `Papers.arxiv_2508_12492.radialTimeScalar_partials`,
  `Papers.arxiv_2508_12492.radialUnitDir_coord_partials`
- `Papers.arxiv_2508_12492.extCutoff_ibp_limit`

## Source correspondence

Corresponds to `Gravitational_collapse_HE_v2.tex` Section 2:
- Spacetime integration by parts across the cone `‖x‖ = ε t` with normal `(ν_x, ν_t)`:
  `extCutoff`, `extCutoff_partials`, `extCutoff_ibp_limit`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2508_12492

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped Real ENNReal Distributions

section ExteriorCutoff

/-- Smooth cutoff `χ_{ε, η}(x, t) = smoothTransition ((‖x‖ - ε t - η) / η)` vanishing for
`‖x‖ ≤ ε t + η` and equal to `1` for `‖x‖ ≥ ε t + 2 η`. -/
def extCutoff (eps η : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) : ℝ :=
  Real.smoothTransition ((‖p.1‖ - eps * p.2 - η) / η)

theorem extCutoff_def (eps η : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    extCutoff eps η p = Real.smoothTransition ((‖p.1‖ - eps * p.2 - η) / η) := rfl

/-- `extCutoff` vanishes whenever `‖p.1‖ ≤ ε p.2 + η` and `η > 0`. -/
theorem extCutoff_zero_of_le {eps η : ℝ} (hη : 0 < η)
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : ‖p.1‖ ≤ eps * p.2 + η) :
    extCutoff eps η p = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)

/-- `extCutoff` equals `1` whenever `ε p.2 + 2 η ≤ ‖p.1‖` and `η > 0`. -/
theorem extCutoff_eq_one_of_le {eps η : ℝ} (hη : 0 < η)
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : eps * p.2 + 2 * η ≤ ‖p.1‖) :
    extCutoff eps η p = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hη).mpr (by linarith))

/-- `p ↦ ‖p.1‖` is `C^∞` on any set `U` avoiding `p.1 = 0`. -/
theorem contDiffOn_norm_prod_fst {U : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (hU : ∀ p ∈ U, p.1 ≠ 0) :
    ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ‖p.1‖) U := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ‖p.1‖) =
      fun p ↦ Real.sqrt (inner ℝ p.1 p.1) := by
    ext p; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [heq]
  intro p hp
  have hpos : inner ℝ p.1 p.1 ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hU p hp))
  exact ((Real.contDiffAt_sqrt hpos).comp p
    (contDiff_fst.inner ℝ contDiff_fst).contDiffAt).contDiffWithinAt

/-- `extCutoff eps η` is `C¹` on `spacetimeDomain = ℝ³ × (0, ∞)` for `ε > 0`, `η > 0`. -/
theorem contDiffOn_extCutoff {eps η : ℝ} (_heps : 0 < eps) (hη : 0 < η) :
    ContDiffOn ℝ 1 (extCutoff eps η) spacetimeDomain := by
  intro p hp
  have hp2 : 0 < p.2 := hp
  rcases lt_or_ge ‖p.1‖ (eps * p.2 + η) with hlt | hge
  · have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) × ℝ | ‖q.1‖ < eps * q.2 + η} :=
      isOpen_lt (continuous_norm.comp continuous_fst)
        ((continuous_const.mul continuous_snd).add continuous_const)
    have hzero : extCutoff eps η =ᶠ[𝓝 p] 0 := by
      filter_upwards [hopen.mem_nhds hlt] with q hq
      exact extCutoff_zero_of_le hη hq.le
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero |>.contDiffWithinAt
  · have hne : p.1 ≠ 0 := norm_ne_zero_iff.mp (by nlinarith)
    have hnorm : ContDiffAt ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ‖q.1‖) p :=
      (contDiffOn_norm_prod_fst fun _ hq ↦ hq).contDiffAt
        ((isOpen_ne.preimage continuous_fst).mem_nhds hne)
    have hlin : ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        (‖q.1‖ - eps * q.2 - η) / η) p :=
      (((hnorm.sub (contDiffAt_const.mul contDiff_snd.contDiffAt)).sub
        contDiffAt_const).div_const η).of_le (by simp)
    exact ((Real.smoothTransition.contDiff (n := 1)).contDiffAt.comp p hlin).contDiffWithinAt

private lemma hasFDerivAt_extCutoff {eps η : ℝ} (_hη : 0 < η)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (t : ℝ) :
    HasFDerivAt (extCutoff eps η)
      ((η⁻¹ * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η)) •
        ((innerSL ℝ (CompressibleEuler.radialUnitDir x)).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) -
          eps • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))
      (x, t) := by
  have hnorm : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ‖p.1‖)
      ((innerSL ℝ (CompressibleEuler.radialUnitDir x)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) (x, t) :=
    (CompressibleEuler.hasFDerivAt_norm_radialUnitDir hx).comp (x, t) hasFDerivAt_fst
  have harg : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (‖p.1‖ - eps * p.2 - η) / η)
      (η⁻¹ • ((innerSL ℝ (CompressibleEuler.radialUnitDir x)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) -
        eps • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) (x, t) := by
    have hsub := ((hnorm.sub (hasFDerivAt_snd.const_mul eps)).sub
      (hasFDerivAt_const η (x, t))).mul_const η⁻¹
    refine (hsub.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
      simp [div_eq_mul_inv])
    exact ContinuousLinearMap.ext fun ⟨vx, vt⟩ ↦ by simp [mul_sub]
  have hs : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η))
      ((‖x‖ - eps * t - η) / η) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  refine (hs.comp_hasFDerivAt (x, t) harg).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun ⟨vx, vt⟩ ↦ by simp [smul_smul, mul_comm]

/-- Time and spatial partial derivatives of `extCutoff eps η` at `x ≠ 0`. -/
theorem extCutoff_partials {eps η : ℝ} (hη : 0 < η) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) (t : ℝ) :
    fderiv ℝ (extCutoff eps η) (x, t) (0, 1) =
      -(eps * η⁻¹) * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η) ∧
    (∀ j : Fin 3,
      fderiv ℝ (extCutoff eps η) (x, t) (EuclideanSpace.single j 1, 0) =
        η⁻¹ * deriv Real.smoothTransition ((‖x‖ - eps * t - η) / η) *
          (CompressibleEuler.radialUnitDir x).ofLp j) := by
  rw [(hasFDerivAt_extCutoff hη hx t).fderiv]
  refine ⟨by simp; ring, fun j ↦ ?_⟩
  simp [EuclideanSpace.inner_single_right]

/-- `C¹` regularity of `(x, t) ↦ F(‖x‖, t)` on the exterior cone `{ 0 < t ∧ ε t < ‖x‖ }`. -/
theorem contDiffOn_radialTimeScalar {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Set.Ioi 0 ×ˢ Set.Ioi 0)) {eps : ℝ} (heps : 0 < eps) :
    ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ F (‖p.1‖, p.2))
      {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 < ‖p.1‖} := by
  let U : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 0 < p.2 ∧ eps * p.2 < ‖p.1‖}
  have hne : ∀ p ∈ U, p.1 ≠ 0 := fun p hp ↦ norm_ne_zero_iff.mp (by nlinarith [heps, hp.1, hp.2])
  have hpair : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ (‖p.1‖, p.2)) U :=
    ((contDiffOn_norm_prod_fst hne).of_le (by simp)).prodMk contDiff_snd.contDiffOn
  exact hF.comp hpair fun p hp ↦ ⟨lt_trans (mul_pos heps hp.1) hp.2, hp.1⟩

/-- `C¹` regularity of `(x, t) ↦ ω_j(x)` on the exterior cone `{ 0 < t ∧ ε t < ‖x‖ }`. -/
theorem contDiffOn_radialUnitDir_coord {eps : ℝ} (heps : 0 < eps) (j : Fin 3) :
    ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        (CompressibleEuler.radialUnitDir p.1).ofLp j)
      {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 < ‖p.1‖} := by
  let U : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 0 < p.2 ∧ eps * p.2 < ‖p.1‖}
  have hne : ∀ p ∈ U, p.1 ≠ 0 := fun p hp ↦ norm_ne_zero_iff.mp (by nlinarith [heps, hp.1, hp.2])
  have hinv := ((contDiffOn_norm_prod_fst hne).of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)).inv
    fun p hp ↦ norm_ne_zero_iff.mpr (hne p hp)
  have hcoord : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) p.1) U :=
    (((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp contDiff_fst).of_le
      (le_top : (1 : WithTop ℕ∞) ≤ ⊤)).contDiffOn
  refine (hinv.mul hcoord).congr fun p _ ↦ ?_
  dsimp only
  rw [CompressibleEuler.radialUnitDir_def, PiLp.smul_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_left]
  simp

private lemma integral_extCutoff_mul_fderiv {eps η : ℝ} (heps : 0 < eps) (hη : 0 < η)
    (φ : 𝓓(spacetimeDomain, ℝ)) {G : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (v : EuclideanSpace ℝ (Fin 3) × ℝ)
    (hG : ContDiffOn ℝ 1 G {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 < ‖p.1‖}) :
    -(∫ p in {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 < ‖p.1‖},
        extCutoff eps η p * (G p * fderiv ℝ φ p v)) =
      (∫ p in {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 < ‖p.1‖},
        (G p * fderiv ℝ (extCutoff eps η) p v) * φ p) +
      (∫ p in {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 < ‖p.1‖},
        (extCutoff eps η p * fderiv ℝ G p v) * φ p) := by
  let U : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 0 < p.2 ∧ eps * p.2 < ‖p.1‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd |>.inter
    (isOpen_lt (continuous_const.mul continuous_snd) (continuous_norm.comp continuous_fst))
  let K : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := tsupport φ ∩ {p | eps * p.2 + η ≤ ‖p.1‖}
  have hK_cpt : IsCompact K := φ.hasCompactSupport.inter_right
    (isClosed_le ((continuous_const.mul continuous_snd).add continuous_const)
      (continuous_norm.comp continuous_fst))
  have hKU : K ⊆ U := fun p hp ↦ ⟨φ.tsupport_subset hp.1, lt_of_lt_of_le (by linarith) hp.2⟩
  let ψ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦ extCutoff eps η p * φ p
  have hψ_cd : ContDiff ℝ 1 ψ := by
    have hφ1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) := φ.contDiff.of_le (by simp)
    have hmul := (contDiffOn_extCutoff heps hη).contDiff_smul_of_tsupport_subset
      spacetimeDomain.isOpen hφ1.contDiffOn φ.tsupport_subset
    simpa [ψ, smul_eq_mul, mul_comm] using hmul
  have hψ_supp : tsupport ψ ⊆ K :=
    closure_minimal (fun p hp ↦ ⟨subset_tsupport _ (fun h ↦ hp (by simp [ψ, h])), by
      by_contra hlt
      have hlt' : ‖p.1‖ < eps * p.2 + η :=
        lt_of_not_ge (show ¬ eps * p.2 + η ≤ ‖p.1‖ from hlt)
      exact hp (by simp [ψ, extCutoff_zero_of_le hη hlt'.le])⟩) hK_cpt.isClosed
  let H : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p ↦ ψ p * G p
  have hH_cd : ContDiff ℝ 1 H :=
    hG.contDiff_smul_of_tsupport_subset hU hψ_cd.contDiffOn (hψ_supp.trans hKU)
  have hH_cs : HasCompactSupport H := (φ.hasCompactSupport.mul_left).mul_right
  have hhaar : (volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  have h0 : ∫ p, fderiv ℝ H p v = 0 :=
    @TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (EuclideanSpace ℝ (Fin 3) × ℝ) ℝ _ _ _ _ _ _ _ volume hhaar H hH_cd hH_cs v
  have hH_supp : tsupport H ⊆ K := (tsupport_mul_subset_left (f := ψ) (g := G)).trans hψ_supp
  have hU0 : ∫ p in U, fderiv ℝ H p v = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact h0
    · intro p hp; simp [fderiv_of_notMem_tsupport ℝ (fun h ↦ hp (hKU (hH_supp h)))]
  have hint_U : ∀ f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ,
      (∀ p ∉ K, f p = 0) → ContinuousOn f U → IntegrableOn f U := fun f h0 hc ↦
    ((integrableOn_iff_integrable_of_support_subset
      (fun p hp ↦ by_contra fun hn ↦ hp (h0 p hn))).mp
      ((hc.mono hKU).integrableOn_compact hK_cpt)).integrableOn
  have hnot_K_χ : ∀ p ∉ K, (extCutoff eps η p * φ p = 0) ∧
      (fderiv ℝ (extCutoff eps η) p v * φ p = 0) ∧
      (extCutoff eps η p * fderiv ℝ φ p v = 0) := by
    intro p hp
    rcases not_and_or.mp hp with hpφ | hpn
    · exact ⟨by simp [image_eq_zero_of_notMem_tsupport hpφ],
        by simp [image_eq_zero_of_notMem_tsupport hpφ],
        by simp [fderiv_of_notMem_tsupport ℝ hpφ]⟩
    · have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) × ℝ | ‖q.1‖ < eps * q.2 + η} :=
        isOpen_lt (continuous_norm.comp continuous_fst)
          ((continuous_const.mul continuous_snd).add continuous_const)
      have hloc : extCutoff eps η =ᶠ[𝓝 p] 0 := by
        filter_upwards [hopen.mem_nhds (lt_of_not_ge (show ¬ eps * p.2 + η ≤ ‖p.1‖ from hpn))]
          with q hq
        exact extCutoff_zero_of_le hη hq.le
      exact ⟨by simp [hloc.eq_of_nhds], by simp [hloc.fderiv_eq], by simp [hloc.eq_of_nhds]⟩
  have hχU : ContDiffOn ℝ 1 (extCutoff eps η) U :=
    ((contDiffOn_extCutoff heps hη).of_le (by simp)).mono fun _ hp ↦ hp.1
  have h1i := hint_U (fun p ↦ extCutoff eps η p * (G p * fderiv ℝ φ p v))
    (fun p hp ↦ by rw [mul_left_comm, (hnot_K_χ p hp).2.2, mul_zero])
    (hχU.continuousOn.mul (hG.continuousOn.mul
      (((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)))
  have h2i := hint_U (fun p ↦ (G p * fderiv ℝ (extCutoff eps η) p v) * φ p)
    (fun p hp ↦ by rw [mul_assoc, (hnot_K_χ p hp).2.1, mul_zero])
    ((hG.continuousOn.mul ((hχU.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
      continuousOn_const)).mul φ.continuous.continuousOn)
  have h3i := hint_U (fun p ↦ (extCutoff eps η p * fderiv ℝ G p v) * φ p)
    (fun p hp ↦ by rw [mul_right_comm, (hnot_K_χ p hp).1, zero_mul])
    ((hχU.continuousOn.mul ((hG.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
      continuousOn_const)).mul φ.continuous.continuousOn)
  have hexpand : EqOn (fun p ↦ fderiv ℝ H p v) (fun p ↦
      extCutoff eps η p * (G p * fderiv ℝ φ p v) +
        (G p * fderiv ℝ (extCutoff eps η) p v) * φ p +
        (extCutoff eps η p * fderiv ℝ G p v) * φ p) U := by
    intro p hp
    have hχd := (hχU.differentiableOn one_ne_zero p hp).differentiableAt (hU.mem_nhds hp)
    have hGd := (hG.differentiableOn one_ne_zero p hp).differentiableAt (hU.mem_nhds hp)
    have hφd := (φ.contDiff.differentiable (by simp)) p
    change fderiv ℝ ((extCutoff eps η * fun q ↦ φ q) * G) p v = _
    rw [fderiv_mul (hχd.mul hφd) hGd, add_apply, smul_apply, smul_apply,
      fderiv_mul hχd hφd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    simp only [Pi.mul_apply]; ring
  rw [setIntegral_congr_fun hU.measurableSet hexpand] at hU0
  have hadd12 : (∫ p in U, extCutoff eps η p * (G p * fderiv ℝ φ p v) +
      G p * fderiv ℝ (extCutoff eps η) p v * φ p) =
      (∫ p in U, extCutoff eps η p * (G p * fderiv ℝ φ p v)) +
      ∫ p in U, G p * fderiv ℝ (extCutoff eps η) p v * φ p := integral_add h1i h2i
  have hadd123 : (∫ p in U, extCutoff eps η p * (G p * fderiv ℝ φ p v) +
      G p * fderiv ℝ (extCutoff eps η) p v * φ p +
      extCutoff eps η p * fderiv ℝ G p v * φ p) =
      (∫ p in U, extCutoff eps η p * (G p * fderiv ℝ φ p v) +
        G p * fderiv ℝ (extCutoff eps η) p v * φ p) +
      ∫ p in U, extCutoff eps η p * fderiv ℝ G p v * φ p := integral_add (h1i.add h2i) h3i
  change (∫ p in U, extCutoff eps η p * (G p * fderiv ℝ φ p v) +
    G p * fderiv ℝ (extCutoff eps η) p v * φ p + extCutoff eps η p * fderiv ℝ G p v * φ p) = 0
    at hU0
  linarith

private lemma hasFDerivAt_radialTimeScalar {F : ℝ × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) {t : ℝ}
    (hF : DifferentiableAt ℝ F (‖x‖, t)) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ F (‖p.1‖, p.2))
      ((fderiv ℝ F (‖x‖, t) (1, 0)) •
          ((innerSL ℝ (CompressibleEuler.radialUnitDir x)).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) +
        (fderiv ℝ F (‖x‖, t) (0, 1)) •
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))
      (x, t) := by
  have hnorm : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ‖p.1‖)
      ((innerSL ℝ (CompressibleEuler.radialUnitDir x)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) (x, t) :=
    (CompressibleEuler.hasFDerivAt_norm_radialUnitDir hx).comp (x, t) hasFDerivAt_fst
  have hcomp := hF.hasFDerivAt.comp (x, t) (hnorm.prodMk hasFDerivAt_snd)
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨vx, vt⟩ ↦ ?_
  have hv : (inner ℝ (CompressibleEuler.radialUnitDir x) vx, vt) =
      inner ℝ (CompressibleEuler.radialUnitDir x) vx • (1, (0 : ℝ)) + vt • (0, (1 : ℝ)) := by
    ext <;> simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    add_apply, smul_apply, smul_eq_mul]
  conv_lhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- First-argument one-dimensional derivative extracted from `DifferentiableAt` of
`Function.uncurry F`. -/
theorem hasDerivAt_uncurry_fst {F : ℝ → ℝ → ℝ} {r t : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (r, t)) :
    HasDerivAt (fun s ↦ F s t) (fderiv ℝ (Function.uncurry F) (r, t) (1, 0)) r := by
  have hcomp := (hF.hasFDerivAt.comp r ((hasFDerivAt_id (𝕜 := ℝ) r).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) t r))).hasDerivAt
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp

/-- Time and spatial partial derivatives of `(x, t) ↦ F ‖x‖ t` at `x ≠ 0`. -/
theorem radialTimeScalar_partials {F : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) {t : ℝ} (hF : DifferentiableAt ℝ (Function.uncurry F) (‖x‖, t)) :
    fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ F ‖p.1‖ p.2) (x, t) (0, 1) =
      deriv (fun τ ↦ F ‖x‖ τ) t ∧
    (∀ j : Fin 3,
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ F ‖p.1‖ p.2) (x, t)
        (EuclideanSpace.single j 1, 0) =
      deriv (fun s ↦ F s t) ‖x‖ * (CompressibleEuler.radialUnitDir x).ofLp j) := by
  have h10 := (hF.hasFDerivAt.comp t ((hasFDerivAt_const (𝕜 := ℝ) ‖x‖ t).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) t))).hasDerivAt
  have h1 : HasDerivAt (fun τ ↦ F ‖x‖ τ) (fderiv ℝ (Function.uncurry F) (‖x‖, t) (0, 1)) t :=
    (h10.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  have h2 := hasDerivAt_uncurry_fst hF
  have hfd : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ F ‖p.1‖ p.2) _ (x, t) :=
    hasFDerivAt_radialTimeScalar hx hF
  rw [hfd.fderiv]
  refine ⟨by simp [h1.deriv], fun j ↦ ?_⟩
  simp [h2.deriv, EuclideanSpace.inner_single_right, mul_comm]

/-- Differentiability and partial derivatives of `(x, t) ↦ ω_k(x)` at `x ≠ 0`. -/
theorem radialUnitDir_coord_partials {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (t : ℝ)
    (k : Fin 3) :
    DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        (CompressibleEuler.radialUnitDir p.1).ofLp k) (x, t) ∧
    fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        (CompressibleEuler.radialUnitDir p.1).ofLp k) (x, t) (0, 1) = 0 ∧
    (∀ j : Fin 3,
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          (CompressibleEuler.radialUnitDir p.1).ofLp k) (x, t)
        (EuclideanSpace.single j 1, 0) =
      ((if k = j then (1 : ℝ) else 0) -
        (CompressibleEuler.radialUnitDir x).ofLp k *
          (CompressibleEuler.radialUnitDir x).ofLp j) / ‖x‖) := by
  have hrv := CompressibleEuler.hasFDerivAt_radialVectorField (d := 3) (u := fun _ ↦ 1) (u' := 0)
    hx (hasDerivAt_const ‖x‖ 1)
  have h1 :=
    (innerSL ℝ (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp x hrv
  have hcomp0 := h1.comp (x, t)
    (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ))
  have hcomp : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (CompressibleEuler.radialUnitDir p.1).ofLp k) _ (x, t) :=
    hcomp0.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      dsimp only [Function.comp_def]
      rw [CompressibleEuler.radialVectorField_def, one_smul, innerSL_apply_apply,
        EuclideanSpace.inner_single_left]
      simp)
  refine ⟨hcomp.differentiableAt, by rw [hcomp.fderiv]; simp, fun j ↦ ?_⟩
  rw [hcomp.fderiv]
  have hpe := CompressibleEuler.radialVectorField_partial_entry (d := 3) (u := fun _ ↦ 1) (u' := 0)
    hx (hasDerivAt_const ‖x‖ 1) k j
  rw [hrv.fderiv] at hpe
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
  simp only [zero_mul, zero_add] at hpe
  rw [hpe]
  ring

private lemma deriv_smoothTransition_eq_zero_of_notMem_Ioo {y : ℝ}
    (hy : y ∉ Set.Ioo (0 : ℝ) 1) : deriv Real.smoothTransition y = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hy
  rcases hy with hy0 | hy1
  · have hsub : HasDerivWithinAt Real.smoothTransition 0 (Set.Iic 0) y :=
      (hasDerivWithinAt_const y (Set.Iic 0) (0 : ℝ)).congr
        (fun z hz ↦ Real.smoothTransition.zero_of_nonpos hz)
        (Real.smoothTransition.zero_of_nonpos hy0)
    have hda : HasDerivWithinAt Real.smoothTransition (deriv Real.smoothTransition y)
        (Set.Iic 0) y :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt
        |>.hasDerivWithinAt
    exact (uniqueDiffOn_Iic 0 y hy0).eq_deriv (Set.Iic 0) hda hsub
  · have hsub : HasDerivWithinAt Real.smoothTransition 0 (Set.Ici 1) y :=
      (hasDerivWithinAt_const y (Set.Ici 1) (1 : ℝ)).congr
        (fun z hz ↦ Real.smoothTransition.one_of_one_le hz)
        (Real.smoothTransition.one_of_one_le hy1)
    have hda : HasDerivWithinAt Real.smoothTransition (deriv Real.smoothTransition y)
        (Set.Ici 1) y :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt
        |>.hasDerivWithinAt
    exact (uniqueDiffOn_Ici 1 y hy1).eq_deriv (Set.Ici 1) hda hsub

private lemma integral_prod_exterior_eq {eps : ℝ}
    {F : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hF_int : IntegrableOn F {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 < ‖p.1‖}) :
    ∫ p in {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 < ‖p.1‖}, F p =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x in {x : EuclideanSpace ℝ (Fin 3) | eps * t ≤ ‖x‖},
        F (x, t) := by
  let U : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 0 < p.2 ∧ eps * p.2 < ‖p.1‖}
  have hU_meas : MeasurableSet U := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt (measurable_const.mul measurable_snd)
      (continuous_norm.measurable.comp measurable_fst))
  rw [← integral_indicator hU_meas, Measure.volume_eq_prod,
    integral_prod_symm _ (hF_int.integrable_indicator hU_meas)]
  have hslice : ∀ t : ℝ, (∫ x : EuclideanSpace ℝ (Fin 3), U.indicator F (x, t)) =
      (Set.Ioi (0 : ℝ)).indicator
        (fun τ ↦ ∫ x in {x : EuclideanSpace ℝ (Fin 3) | eps * τ ≤ ‖x‖}, F (x, τ)) t := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · have h0 : ∀ x, U.indicator F (x, t) = 0 := fun x ↦
        indicator_of_notMem (show (x, t) ∉ U from fun h ↦ ht.not_gt h.1) _
      simp [h0, indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht.not_gt)]
    · rw [indicator_of_mem ht]
      have heq1 : (fun x : EuclideanSpace ℝ (Fin 3) ↦ U.indicator F (x, t)) =
          {x : EuclideanSpace ℝ (Fin 3) | eps * t < ‖x‖}.indicator (fun x ↦ F (x, t)) := by
        ext x
        by_cases hx : eps * t < ‖x‖
        · rw [indicator_of_mem (show (x, t) ∈ U from ⟨ht, hx⟩), indicator_of_mem hx]
        · rw [indicator_of_notMem (show (x, t) ∉ U from fun h ↦ hx h.2), indicator_of_notMem hx]
      rw [heq1, integral_indicator (measurableSet_lt measurable_const continuous_norm.measurable)]
      refine setIntegral_congr_set ?_
      have hdiff : {x : EuclideanSpace ℝ (Fin 3) | eps * t ≤ ‖x‖} \
          {x : EuclideanSpace ℝ (Fin 3) | eps * t < ‖x‖} = sphere 0 (eps * t) := by
        ext x; simp only [Set.mem_sdiff, mem_sphere_zero_iff_norm]
        exact ⟨fun h ↦ le_antisymm (not_lt.mp h.2) h.1, fun h ↦ ⟨h.ge, not_lt.mpr h.le⟩⟩
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun x hx ↦ False.elim (hx.2 hx.1.le)) measure_empty, ?_⟩
      rw [hdiff]
      exact Measure.addHaar_sphere volume 0 (eps * t)
  rw [show (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 3), U.indicator F (x, t)) = _ from
      funext hslice,
    integral_indicator measurableSet_Ioi]

private lemma tendsto_extCutoff_lhs {eps R₀ a b : ℝ} (_heps : 0 < eps) (ha : 0 < a)
    {F : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hF_supp : ∀ p, p ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀ ×ˢ Set.Ioo a b → F p = 0)
    (hF_cont : ContinuousOn F ({p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 ≤ ‖p.1‖} ∩
      (closedBall 0 R₀ ×ˢ Set.Icc a b))) :
    Tendsto (fun η ↦ ∫ p in {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 < ‖p.1‖},
        extCutoff eps η p * F p)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), ∫ x in {x : EuclideanSpace ℝ (Fin 3) | eps * t ≤ ‖x‖},
        F (x, t))) := by
  let U : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 0 < p.2 ∧ eps * p.2 < ‖p.1‖}
  let K : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := closedBall 0 R₀ ×ˢ Set.Icc a b
  let K' : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | eps * p.2 ≤ ‖p.1‖} ∩ K
  have hK'_cpt : IsCompact K' := ((isCompact_closedBall 0 R₀).prod isCompact_Icc).inter_left
    (isClosed_le (continuous_const.mul continuous_snd) (continuous_norm.comp continuous_fst))
  have hK'_sub : K' ⊆ {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 ≤ ‖p.1‖} ∩ K :=
    fun p hp ↦ ⟨⟨lt_of_lt_of_le ha hp.2.2.1, hp.1⟩, hp.2⟩
  have hU_meas : MeasurableSet U := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt (measurable_const.mul measurable_snd)
      (continuous_norm.measurable.comp measurable_fst))
  have hF_int : IntegrableOn F U := by
    have hK'i : Integrable (K'.indicator F) volume :=
      ((hF_cont.mono hK'_sub).integrableOn_compact hK'_cpt).integrable_indicator
        hK'_cpt.isClosed.measurableSet
    have heq : EqOn (U.indicator F) (U.indicator (K'.indicator F)) univ := fun p _ ↦ by
      by_cases hpU : p ∈ U
      · by_cases hpK : p ∈ K'
        · simp [hpU, hpK]
        · rw [indicator_of_mem hpU, indicator_of_mem hpU, indicator_of_notMem hpK]
          exact hF_supp p fun hm ↦ hpK ⟨hpU.2.le, hm.1, Ioo_subset_Icc_self hm.2⟩
      · simp [hpU]
    rw [← integrable_indicator_iff hU_meas]
    exact ((hK'i.norm.mono' (hK'i.aestronglyMeasurable.indicator hU_meas)
      (ae_of_all _ fun p ↦ by by_cases hp : p ∈ U <;> simp [hp])).congr
      (ae_of_all _ fun p ↦ (heq (mem_univ p)).symm))
  have hlim : Tendsto (fun η ↦ ∫ p in U, extCutoff eps η p * F p) (𝓝[>] 0) (𝓝 (∫ p in U, F p)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun p ↦ ‖F p‖) ?_
      ?_ hF_int.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      have hχc : Continuous (extCutoff eps η) :=
        Real.smoothTransition.continuous.comp (((continuous_norm.comp continuous_fst).sub
          (continuous_const.mul continuous_snd)).sub continuous_const |>.div_const η)
      exact (hχc.aestronglyMeasurable.restrict).mul hF_int.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η _
      refine ae_of_all _ fun p ↦ ?_
      change |Real.smoothTransition ((‖p.1‖ - eps * p.2 - η) / η) * F p| ≤ |F p|
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
    · refine ae_restrict_of_forall_mem hU_meas fun p hp ↦ ?_
      have hδ : 0 < (‖p.1‖ - eps * p.2) / 2 := half_pos (sub_pos.mpr hp.2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
      rw [extCutoff_eq_one_of_le hη.1 (by linarith [hη.2]), one_mul]
  rwa [integral_prod_exterior_eq hF_int] at hlim

private lemma tendsto_extCutoff_deriv_layer {eps R₀ a b : ℝ} (heps : 0 < eps) (ha : 0 < a)
    (hab : a < b) (c : ℝ → ℝ → ℝ) (hc : ContinuousOn (Function.uncurry c) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (φ : 𝓓(spacetimeDomain, ℝ))
    (hsupp : (tsupport φ : Set _) ⊆ closedBall 0 R₀ ×ˢ Set.Ioo a b) (k : ℕ) (i : Fin 3) :
    Tendsto (fun η ↦ ∫ p in {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 < ‖p.1‖},
        η⁻¹ * deriv Real.smoothTransition ((‖p.1‖ - eps * p.2 - η) / η) * c ‖p.1‖ p.2 *
          ((CompressibleEuler.radialUnitDir p.1).ofLp i) ^ k * φ p)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in a..b, (eps * t) ^ 2 * c (eps * t) t *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ((θ : EuclideanSpace ℝ (Fin 3)).ofLp i) ^ k *
            φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere)) := by
  let U : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 0 < p.2 ∧ eps * p.2 < ‖p.1‖}
  let s' := deriv Real.smoothTransition
  let Φ (r t : ℝ) : ℝ :=
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ((θ : EuclideanSpace ℝ (Fin 3)).ofLp i) ^ k *
        φ (r • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere
  have hΦ_cont : Continuous (Function.uncurry Φ) := by
    have hcont : Continuous (fun q : (ℝ × ℝ) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ((q.2 : EuclideanSpace ℝ (Fin 3)).ofLp i) ^ k *
          φ (q.1.1 • (q.2 : EuclideanSpace ℝ (Fin 3)), q.1.2)) :=
      (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp continuous_subtype_val).pow k |>.comp
        continuous_snd).mul (φ.continuous.comp
          (((continuous_fst.comp continuous_fst).smul
            (continuous_subtype_val.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_fst)))
    obtain ⟨Mφ, hMφ⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀).prod
      isCompact_Icc).exists_bound_of_continuousOn φ.continuous.continuousOn
    let M := max Mφ 0
    have hMφ_all : ∀ p, |φ p| ≤ M := fun p ↦ by
      by_cases hm : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀ ×ˢ Set.Icc a b
      · exact (hMφ p hm).trans (le_max_left _ _)
      · have hp_not : p ∉ tsupport φ := fun h ↦
          hm ⟨(hsupp h).1, Ioo_subset_Icc_self (hsupp h).2⟩
        rw [image_eq_zero_of_notMem_tsupport hp_not, abs_zero]
        exact le_max_right _ _
    refine continuous_of_dominated (bound := fun _ ↦ M) (fun q ↦ ?_) (fun q ↦ ?_)
      (integrable_const M) (ae_of_all _ fun θ ↦ ?_)
    · exact (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · refine ae_of_all _ fun θ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have hθ : |(θ : EuclideanSpace ℝ (Fin 3)).ofLp i| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ i).trans_eq (norm_eq_of_mem_sphere θ)
      simpa [one_mul] using
        mul_le_mul (pow_le_one₀ (abs_nonneg _) hθ) (hMφ_all _) (abs_nonneg _) zero_le_one
    · exact hcont.comp (continuous_id.prodMk continuous_const)
  have hs'_cont : Continuous s' :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  let G (η : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) : ℝ :=
    η⁻¹ * s' ((‖p.1‖ - eps * p.2 - η) / η) * c ‖p.1‖ p.2 *
      ((CompressibleEuler.radialUnitDir p.1).ofLp i) ^ k * φ p
  have hrewrite : ∀ η ∈ Set.Ioo (0 : ℝ) 1,
      (∫ p in U, G η p) = ∫ q in Set.Ioc a b ×ˢ Set.Ioc (0 : ℝ) 1,
        s' q.2 * (eps * q.1 + η + η * q.2) ^ 2 * c (eps * q.1 + η + η * q.2) q.1 *
          Φ (eps * q.1 + η + η * q.2) q.1 := by
    intro η hη
    let K : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := tsupport φ ∩ {p | eps * p.2 + η ≤ ‖p.1‖}
    have hK_cpt : IsCompact K := φ.hasCompactSupport.inter_right
      (isClosed_le ((continuous_const.mul continuous_snd).add continuous_const)
        (continuous_norm.comp continuous_fst))
    have hKU : K ⊆ U := fun p hp ↦
      ⟨φ.tsupport_subset hp.1, lt_of_lt_of_le (by linarith [hη.1]) hp.2⟩
    have hG_zero_K : ∀ p ∉ K, G η p = 0 := fun p hp ↦ by
      rcases not_and_or.mp hp with hpφ | hpn
      · simp [G, image_eq_zero_of_notMem_tsupport hpφ]
      · have hle : (‖p.1‖ - eps * p.2 - η) / η ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (by linarith [not_le.mp (show ¬ eps * p.2 + η ≤ ‖p.1‖ from hpn)]) hη.1.le
        simp [G, s', deriv_smoothTransition_eq_zero_of_notMem_Ioo (fun hm ↦ hle.not_gt hm.1)]
    have hG_cont_U : ContinuousOn (G η) U := by
      have hne : ∀ p ∈ U, p.1 ≠ 0 := fun p hp ↦ norm_ne_zero_iff.mp (by nlinarith [hp.1, hp.2])
      have hmem : ∀ p ∈ U, (‖p.1‖, p.2) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
        fun p hp ↦ ⟨lt_trans (mul_pos heps hp.1) hp.2, hp.1⟩
      have hrad : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          CompressibleEuler.radialUnitDir p.1) U :=
        (((continuous_norm.comp continuous_fst).continuousOn.inv₀
          (fun p hp ↦ norm_ne_zero_iff.mpr (hne p hp))).smul continuous_fst.continuousOn).congr
          (fun _ _ ↦ rfl)
      exact (((continuousOn_const.mul (hs'_cont.comp (((continuous_norm.comp continuous_fst).sub
        (continuous_const.mul continuous_snd)).sub continuous_const |>.div_const
        η)).continuousOn).mul (hc.comp ((continuous_norm.comp continuous_fst).continuousOn.prodMk
        continuous_snd.continuousOn) hmem)).mul
        (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hrad).pow k)).mul
        φ.continuous.continuousOn
    have hG_int_all : Integrable (G η) volume :=
      (integrableOn_iff_integrable_of_support_subset
        (fun p hp ↦ by_contra fun hn ↦ hp (hG_zero_K p hn))).mp
        ((hG_cont_U.mono hKU).integrableOn_compact hK_cpt)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun p hp ↦ hG_zero_K p fun hk ↦ hp (hKU hk)),
      Measure.volume_eq_prod, integral_prod_symm _ hG_int_all]
    have htslice : ∀ t, t ∉ Set.Ioc a b → ∫ x : EuclideanSpace ℝ (Fin 3), G η (x, t) = 0 :=
      fun t ht ↦ by
        have h0 : ∀ x, G η (x, t) = 0 := fun x ↦ by
          by_cases hm : (x, t) ∈ tsupport φ
          · exfalso; exact ht (Ioo_subset_Ioc_self (hsupp hm).2)
          · simp [G, image_eq_zero_of_notMem_tsupport hm]
        simp [h0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero htslice]
    have hUo : IsOpen U := (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_const.mul continuous_snd) (continuous_norm.comp continuous_fst))
    have hslice_eq : EqOn (fun t ↦ ∫ x : EuclideanSpace ℝ (Fin 3), G η (x, t))
        (fun t ↦ ∫ y in Set.Ioc (0 : ℝ) 1,
          s' y * (eps * t + η + η * y) ^ 2 * c (eps * t + η + η * y) t *
            Φ (eps * t + η + η * y) t) (Set.Ioc a b) := by
      intro t ht
      dsimp only
      have ht_pos : 0 < t := lt_trans ha ht.1
      have hGt_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ G η (x, t)) := by
        rw [continuous_iff_continuousAt]; intro x
        rcases lt_or_ge ‖x‖ (eps * t + η) with hlt | hge
        · have hloc : (fun y ↦ G η (y, t)) =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
            have hle : (‖y‖ - eps * t - η) / η ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) hη.1.le
            simp [G, s', deriv_smoothTransition_eq_zero_of_notMem_Ioo (fun hm ↦ hle.not_gt hm.1)]
          exact continuousAt_const.congr_of_eventuallyEq hloc
        · exact (hG_cont_U.continuousAt (hUo.mem_nhds ⟨ht_pos, by linarith [hη.1]⟩)).comp
            (continuous_id.prodMk continuous_const).continuousAt
      have hGt_supp : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀ → G η (x, t) = 0 :=
        fun x hx ↦ by
          have hp_not : (x, t) ∉ tsupport φ := fun h ↦ hx (hsupp h).1
          simp [G, image_eq_zero_of_notMem_tsupport hp_not]
      have hGt_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ G η (x, t)) volume :=
        (integrableOn_iff_integrable_of_support_subset (s := closedBall 0 R₀)
          (fun x hx ↦ by_contra fun hn ↦ hx (hGt_supp x hn))).mp
          (hGt_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₀))
      rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hGt_int]
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
      simp_rw [hfin]
      have hcongr_r : EqOn (fun r : ℝ ↦ r ^ (3 - 1) •
          ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            G η (r • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere)
          (fun r : ℝ ↦ (Set.Ioo (eps * t + η) (eps * t + 2 * η)).indicator
            (fun s ↦ η⁻¹ * (s' ((s - eps * t - η) / η) * s ^ 2 * c s t * Φ s t)) r)
          (Set.Ioi 0) := fun r hr ↦ by
        have hr_pos : 0 < r := hr
        have hG_r : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            G η (r • (θ : EuclideanSpace ℝ (Fin 3)), t) =
              (η⁻¹ * s' ((r - eps * t - η) / η) * c r t) *
                (((θ : EuclideanSpace ℝ (Fin 3)).ofLp i) ^ k *
                  φ (r • (θ : EuclideanSpace ℝ (Fin 3)), t)) := fun θ ↦ by
          have hnr : ‖r • (θ : EuclideanSpace ℝ (Fin 3))‖ = r := by
            rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr_pos.le]
          simp only [G, hnr, radialUnitDir_smul_of_pos hr_pos θ]; ring
        simp_rw [hG_r, integral_const_mul, smul_eq_mul]
        by_cases hmem : r ∈ Set.Ioo (eps * t + η) (eps * t + 2 * η)
        · rw [indicator_of_mem hmem]; change r ^ 2 * _ = _; ring
        · rw [indicator_of_notMem hmem]
          have hnot_u : (r - eps * t - η) / η ∉ Set.Ioo (0 : ℝ) 1 := by
            rw [mem_Ioo, not_and_or, not_lt, not_lt] at hmem ⊢
            rcases hmem with h1 | h2
            · left; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hη.1.le
            · right; rw [le_div_iff₀ hη.1]; linarith
          simp [s', deriv_smoothTransition_eq_zero_of_notMem_Ioo hnot_u]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr_r, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr
          (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_left (by linarith [mul_pos heps ht_pos,
            hη.1])) |>.trans Set.Ioc_subset_Ioi_self),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [hη.1])]
      have hsub := intervalIntegral.integral_comp_mul_add
        (f := fun s ↦ s' ((s - eps * t - η) / η) * s ^ 2 * c s t * Φ s t)
        hη.1.ne' (eps * t + η) (a := (0 : ℝ)) (b := 1)
      simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at hsub
      have hsub' : ∫ x in (eps * t + η)..(eps * t + 2 * η),
          s' ((x - eps * t - η) / η) * x ^ 2 * c x t * Φ x t =
          η * ∫ y in (0 : ℝ)..1, s' y * (eps * t + η + η * y) ^ 2 *
            c (eps * t + η + η * y) t * Φ (eps * t + η + η * y) t := by
        calc ∫ x in (eps * t + η)..(eps * t + 2 * η),
              s' ((x - eps * t - η) / η) * x ^ 2 * c x t * Φ x t
            = η * (η⁻¹ * ∫ x in (eps * t + η)..(η + (eps * t + η)),
                s' ((x - eps * t - η) / η) * x ^ 2 * c x t * Φ x t) := by
              rw [show eps * t + 2 * η = η + (eps * t + η) by ring, ← mul_assoc,
                mul_inv_cancel₀ hη.1.ne', one_mul]
          _ = η * ∫ y in (0 : ℝ)..1, s' y * (eps * t + η + η * y) ^ 2 *
                c (eps * t + η + η * y) t * Φ (eps * t + η + η * y) t := by
              rw [← hsub]
              congr 1
              refine intervalIntegral.integral_congr fun y _ ↦ ?_
              have hdiv : (η * y + (eps * t + η) - eps * t - η) / η = y := by
                field_simp [hη.1.ne']; ring
              rw [hdiv, add_comm (η * y) (eps * t + η)]
      rw [intervalIntegral.integral_const_mul, hsub', ← mul_assoc, inv_mul_cancel₀ hη.1.ne',
        one_mul, ← intervalIntegral.integral_of_le zero_le_one]
    rw [setIntegral_congr_fun measurableSet_Ioc hslice_eq]
    have hmem_lin : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1,
        (eps * q.1 + η + η * q.2, q.1) ∈ Set.Ioi 0 ×ˢ Set.Ioi 0 := fun q hq ↦
      ⟨add_pos_of_pos_of_nonneg (add_pos (mul_pos heps (lt_of_lt_of_le ha hq.1.1)) hη.1)
        (mul_nonneg hη.1.le hq.2.1), lt_of_lt_of_le ha hq.1.1⟩
    have hcont_prod : ContinuousOn (fun q : ℝ × ℝ ↦
        s' q.2 * (eps * q.1 + η + η * q.2) ^ 2 * c (eps * q.1 + η + η * q.2) q.1 *
          Φ (eps * q.1 + η + η * q.2) q.1) (Set.Icc a b ×ˢ Set.Icc 0 1) := by
      have hlin : Continuous (fun q : ℝ × ℝ ↦ (eps * q.1 + η + η * q.2, q.1)) :=
        ((continuous_const.mul continuous_fst).add continuous_const |>.add
          (continuous_const.mul continuous_snd)).prodMk continuous_fst
      exact (((hs'_cont.comp continuous_snd).continuousOn.mul
        (((continuous_const.mul continuous_fst).add continuous_const |>.add
          (continuous_const.mul continuous_snd)).pow 2).continuousOn).mul
        (hc.comp hlin.continuousOn hmem_lin)).mul (hΦ_cont.comp hlin).continuousOn
    rw [Measure.volume_eq_prod, setIntegral_prod _
      ((hcont_prod.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))]
  let J : Set (ℝ × ℝ) := Set.Icc (eps * a) (eps * b + 2) ×ˢ Set.Icc a b
  have hJ_sub : J ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 := fun q hq ↦
    ⟨lt_of_lt_of_le (mul_pos heps ha) hq.1.1, lt_of_lt_of_le ha hq.2.1⟩
  obtain ⟨Mc, hMc⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hc.mono hJ_sub)
  obtain ⟨MΦ, hMΦ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hΦ_cont.continuousOn (s := J))
  obtain ⟨Ms, hMs⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hs'_cont.continuousOn
  let B : ℝ := max Ms 0 * (eps * b + 2) ^ 2 * max Mc 0 * max MΦ 0
  have hpt : ∀ η ∈ Set.Ioo (0 : ℝ) 1, ∀ q ∈ Set.Ioc a b ×ˢ Set.Ioc (0 : ℝ) 1,
      (eps * q.1 + η + η * q.2, q.1) ∈ J ∧
      ‖s' q.2 * (eps * q.1 + η + η * q.2) ^ 2 * c (eps * q.1 + η + η * q.2) q.1 *
        Φ (eps * q.1 + η + η * q.2) q.1‖ ≤ B := fun η hη q hq ↦ by
    have hr1 : eps * a ≤ eps * q.1 + η + η * q.2 := by
      have haq : eps * a ≤ eps * q.1 := mul_le_mul_of_nonneg_left hq.1.1.le heps.le
      have hηq : 0 ≤ η * q.2 := mul_nonneg hη.1.le hq.2.1.le
      linarith [hη.1]
    have hr2 : eps * q.1 + η + η * q.2 ≤ eps * b + 2 := by
      have hqb : eps * q.1 ≤ eps * b := mul_le_mul_of_nonneg_left hq.1.2 heps.le
      have hηq : η * q.2 ≤ 1 := by
        calc η * q.2 ≤ 1 * 1 := mul_le_mul hη.2.le hq.2.2 hq.2.1.le zero_le_one
          _ = 1 := one_mul 1
      linarith [hη.2]
    have hmemJ : (eps * q.1 + η + η * q.2, q.1) ∈ J :=
      ⟨⟨hr1, hr2⟩, Ioc_subset_Icc_self hq.1⟩
    refine ⟨hmemJ, ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_sq]
    exact mul_le_mul (mul_le_mul (mul_le_mul ((hMs q.2 (Ioc_subset_Icc_self hq.2)).trans
      (le_max_left _ _))
      (sq_le_sq' (by linarith [mul_pos heps ha, hr1]) hr2)
      (sq_nonneg _) (le_max_right _ _))
      ((hMc _ hmemJ).trans (le_max_left _ _)) (abs_nonneg _) (by positivity))
      ((hMΦ _ hmemJ).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hlim : Tendsto (fun η ↦ ∫ q in Set.Ioc a b ×ˢ Set.Ioc (0 : ℝ) 1,
        s' q.2 * (eps * q.1 + η + η * q.2) ^ 2 * c (eps * q.1 + η + η * q.2) q.1 *
          Φ (eps * q.1 + η + η * q.2) q.1) (𝓝[>] 0)
      (𝓝 (∫ q in Set.Ioc a b ×ˢ Set.Ioc (0 : ℝ) 1,
        ((eps * q.1) ^ 2 * c (eps * q.1) q.1 * Φ (eps * q.1) q.1) * s' q.2)) := by
    have hs_ne : (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ B) ?_ ?_
      (integrableOn_const (hs := hs_ne)) ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
      have hlin : Continuous (fun q : ℝ × ℝ ↦ (eps * q.1 + η + η * q.2, q.1)) :=
        ((continuous_const.mul continuous_fst).add continuous_const |>.add
          (continuous_const.mul continuous_snd)).prodMk continuous_fst
      have hcont2 : ContinuousOn (fun q : ℝ × ℝ ↦
          s' q.2 * (eps * q.1 + η + η * q.2) ^ 2 * c (eps * q.1 + η + η * q.2) q.1 *
            Φ (eps * q.1 + η + η * q.2) q.1) (Set.Ioc a b ×ˢ Set.Ioc 0 1) :=
        (((hs'_cont.comp continuous_snd).continuousOn.mul
          (((continuous_const.mul continuous_fst).add continuous_const |>.add
            (continuous_const.mul continuous_snd)).pow 2).continuousOn).mul
          (hc.comp hlin.continuousOn fun q hq ↦ hJ_sub (hpt η hη q hq).1)).mul
          (hΦ_cont.comp hlin).continuousOn
      exact hcont2.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
      exact ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc)
        fun q hq ↦ (hpt η hη q hq).2
    · refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun q hq ↦ ?_
      have hlin : Tendsto (fun η : ℝ ↦ (eps * q.1 + η + η * q.2, q.1)) (𝓝[>] 0)
          (𝓝 (eps * q.1, q.1)) := by
        simpa using ((((tendsto_const_nhds (x := eps * q.1)).add tendsto_id).add
          (tendsto_id.mul_const q.2) : Tendsto _ (𝓝 (0 : ℝ)) _).mono_left
          nhdsWithin_le_nhds).prodMk_nhds (tendsto_const_nhds (x := q.1))
      have hc_lim := ((hc.continuousAt (x := (eps * q.1, q.1))
        ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds
          ⟨mul_pos heps (lt_trans ha hq.1.1), lt_trans ha hq.1.1⟩)).tendsto).comp hlin
      have hΦ_lim := (hΦ_cont.continuousAt.tendsto).comp hlin
      have hpow_lim := ((continuous_pow 2).continuousAt.tendsto).comp
        (continuous_fst.continuousAt.tendsto.comp hlin)
      have hlim1 := (((tendsto_const_nhds (x := s' q.2)).mul hpow_lim).mul hc_lim).mul hΦ_lim
      simpa [mul_comm, mul_assoc, mul_left_comm] using hlim1
  have hs'_int : ∫ y in Set.Ioc (0 : ℝ) 1, s' y = 1 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simpa [s', Real.smoothTransition.one, Real.smoothTransition.zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ ((Real.smoothTransition.contDiff (n := 1)).differentiable
          one_ne_zero y).hasDerivAt) (hs'_cont.intervalIntegrable 0 1)
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun t ↦ (eps * t) ^ 2 * c (eps * t) t *
    Φ (eps * t) t) s' (Set.Ioc a b) (Set.Ioc 0 1), hs'_int, mul_one,
    ← intervalIntegral.integral_of_le hab.le] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
  exact (hrewrite η hη).symm

/-- General radial-cone cutoff integration-by-parts limit reducing an exterior conservation law
integral on `{ 0 < t ∧ ε t ≤ ‖x‖ }` to a spherical flux integral along `‖x‖ = ε t`. -/
theorem extCutoff_ibp_limit {eps R₀ a b : ℝ} (heps : 0 < eps) (ha : 0 < a) (hab : a < b)
    (φ : 𝓓(spacetimeDomain, ℝ))
    (hsupp : (tsupport φ : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) ⊆ closedBall 0 R₀ ×ˢ Set.Ioo a b)
    {G₀ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} {Gj : Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {S F : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} {c : ℝ → ℝ → ℝ} (k : ℕ) (i : Fin 3)
    (hG₀ : ContDiffOn ℝ 1 G₀ {p | 0 < p.2 ∧ eps * p.2 < ‖p.1‖})
    (hGj : ∀ j, ContDiffOn ℝ 1 (Gj j) {p | 0 < p.2 ∧ eps * p.2 < ‖p.1‖})
    (hF_cont : ContinuousOn F
      ({p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 ≤ ‖p.1‖} ∩
        (closedBall 0 R₀ ×ˢ Set.Icc a b)))
    (hF_supp : ∀ p, p ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₀ ×ˢ Set.Ioo a b → F p = 0)
    (hF_eq : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 < ‖p.1‖},
      -(G₀ p * fderiv ℝ φ p (0, 1) +
        ∑ j : Fin 3, Gj j p * fderiv ℝ φ p (EuclideanSpace.single j 1, 0) + S p * φ p) = F p)
    (hc : ContinuousOn (Function.uncurry c) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hpde : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 < ‖p.1‖},
      fderiv ℝ G₀ p (0, 1) + ∑ j : Fin 3, fderiv ℝ (Gj j) p (EuclideanSpace.single j 1, 0) = S p)
    (hflux : ∀ (η : ℝ), 0 < η →
      ∀ p ∈ {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 < p.2 ∧ eps * p.2 < ‖p.1‖},
      (G₀ p * fderiv ℝ (extCutoff eps η) p (0, 1) +
        ∑ j : Fin 3, Gj j p * fderiv ℝ (extCutoff eps η) p (EuclideanSpace.single j 1, 0)) =
      η⁻¹ * deriv Real.smoothTransition ((‖p.1‖ - eps * p.2 - η) / η) * c ‖p.1‖ p.2 *
        ((CompressibleEuler.radialUnitDir p.1).ofLp i) ^ k) :
    ∫ t in Set.Ioi (0 : ℝ), ∫ x in {x : EuclideanSpace ℝ (Fin 3) | eps * t ≤ ‖x‖}, F (x, t) =
      ∫ t in a..b, (eps * t) ^ 2 * c (eps * t) t *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ((θ : EuclideanSpace ℝ (Fin 3)).ofLp i) ^ k *
            φ ((eps * t) • (θ : EuclideanSpace ℝ (Fin 3)), t) ∂volume.toSphere := by
  let U : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | 0 < p.2 ∧ eps * p.2 < ‖p.1‖}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (continuous_const.mul continuous_snd) (continuous_norm.comp continuous_fst))
  have hLHS := tendsto_extCutoff_lhs heps ha hF_supp hF_cont
  have hRHS := tendsto_extCutoff_deriv_layer heps ha hab c hc φ hsupp k i
  have h_eq : ∀ η : ℝ, 0 < η → (∫ p in U, extCutoff eps η p * F p) =
      ∫ p in U, η⁻¹ * deriv Real.smoothTransition ((‖p.1‖ - eps * p.2 - η) / η) *
        c ‖p.1‖ p.2 * ((CompressibleEuler.radialUnitDir p.1).ofLp i) ^ k * φ p := by
    intro η hη
    let K : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := tsupport φ ∩ {p | eps * p.2 + η ≤ ‖p.1‖}
    have hK_cpt : IsCompact K := φ.hasCompactSupport.inter_right
      (isClosed_le ((continuous_const.mul continuous_snd).add continuous_const)
        (continuous_norm.comp continuous_fst))
    have hKU : K ⊆ U := fun p hp ↦ ⟨φ.tsupport_subset hp.1, lt_of_lt_of_le (by linarith) hp.2⟩
    have hχU : ContDiffOn ℝ 1 (extCutoff eps η) U :=
      ((contDiffOn_extCutoff heps hη).of_le (by simp)).mono fun _ hp ↦ hp.1
    have hint_U : ∀ f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ,
        (∀ p ∉ K, f p = 0) → ContinuousOn f U → IntegrableOn f U := fun f h0 hc ↦
      ((integrableOn_iff_integrable_of_support_subset
        (fun p hp ↦ by_contra fun hn ↦ hp (h0 p hn))).mp
        ((hc.mono hKU).integrableOn_compact hK_cpt)).integrableOn
    have hnotK : ∀ p ∉ K, (extCutoff eps η p * φ p = 0) ∧
        (fderiv ℝ (extCutoff eps η) p = 0 ∨ φ p = 0) ∧
        (extCutoff eps η p = 0 ∨ fderiv ℝ φ p = 0) := fun p hp ↦ by
      rcases not_and_or.mp hp with hpφ | hpn
      · exact ⟨by simp [image_eq_zero_of_notMem_tsupport hpφ],
          Or.inr (image_eq_zero_of_notMem_tsupport hpφ),
          Or.inr (fderiv_of_notMem_tsupport ℝ hpφ)⟩
      · have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) × ℝ | ‖q.1‖ < eps * q.2 + η} :=
          isOpen_lt (continuous_norm.comp continuous_fst)
            ((continuous_const.mul continuous_snd).add continuous_const)
        have hloc : extCutoff eps η =ᶠ[𝓝 p] 0 := by
          filter_upwards [hopen.mem_nhds (lt_of_not_ge (show ¬ eps * p.2 + η ≤ ‖p.1‖ from hpn))]
            with q hq
          exact extCutoff_zero_of_le hη hq.le
        have hfd0 : fderiv ℝ (extCutoff eps η) p = 0 := by
          have := hloc.fderiv_eq (𝕜 := ℝ); simpa using this
        exact ⟨by simp [hloc.eq_of_nhds], Or.inl hfd0, Or.inl hloc.eq_of_nhds⟩
    have hm0 := hint_U (fun p ↦ extCutoff eps η p * (G₀ p * fderiv ℝ φ p (0, 1)))
      (fun p hp ↦ by rcases (hnotK p hp).2.2 with h | h <;> simp [h])
      (hχU.continuousOn.mul (hG₀.continuousOn.mul
        (((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)))
    have hmj : ∀ j : Fin 3, IntegrableOn (fun p ↦
        extCutoff eps η p * (Gj j p * fderiv ℝ φ p (EuclideanSpace.single j 1, 0))) U := fun j ↦
      hint_U _ (fun p hp ↦ by rcases (hnotK p hp).2.2 with h | h <;> simp [h])
        (hχU.continuousOn.mul ((hGj j).continuousOn.mul
          (((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)))
    have hs0 := hint_U (fun p ↦ (extCutoff eps η p * fderiv ℝ G₀ p (0, 1)) * φ p)
      (fun p hp ↦ by rw [mul_right_comm, (hnotK p hp).1, zero_mul])
      ((hχU.continuousOn.mul ((hG₀.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
        continuousOn_const)).mul φ.continuous.continuousOn)
    have hsj : ∀ j : Fin 3, IntegrableOn (fun p ↦
        (extCutoff eps η p * fderiv ℝ (Gj j) p (EuclideanSpace.single j 1, 0)) * φ p) U := fun j ↦
      hint_U _ (fun p hp ↦ by rw [mul_right_comm, (hnotK p hp).1, zero_mul])
        ((hχU.continuousOn.mul (((hGj j).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
          continuousOn_const)).mul φ.continuous.continuousOn)
    have hf0 := hint_U (fun p ↦ (G₀ p * fderiv ℝ (extCutoff eps η) p (0, 1)) * φ p)
      (fun p hp ↦ by rcases (hnotK p hp).2.1 with h | h <;> simp [h])
      ((hG₀.continuousOn.mul ((hχU.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
        continuousOn_const)).mul φ.continuous.continuousOn)
    have hfj : ∀ j : Fin 3, IntegrableOn (fun p ↦
        (Gj j p * fderiv ℝ (extCutoff eps η) p (EuclideanSpace.single j 1, 0)) * φ p) U := fun j ↦
      hint_U _ (fun p hp ↦ by rcases (hnotK p hp).2.1 with h | h <;> simp [h])
        (((hGj j).continuousOn.mul ((hχU.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
          continuousOn_const)).mul φ.continuous.continuousOn)
    have hLHS_split : (∫ p in U, extCutoff eps η p * F p) =
        -(∫ p in U, extCutoff eps η p * (G₀ p * fderiv ℝ φ p (0, 1))) +
          ∑ j : Fin 3, -(∫ p in U, extCutoff eps η p *
            (Gj j p * fderiv ℝ φ p (EuclideanSpace.single j 1, 0))) -
          ((∫ p in U, (extCutoff eps η p * fderiv ℝ G₀ p (0, 1)) * φ p) +
            ∑ j : Fin 3, ∫ p in U, (extCutoff eps η p *
              fderiv ℝ (Gj j) p (EuclideanSpace.single j 1, 0)) * φ p) := by
      have hcongr : EqOn (fun p ↦ extCutoff eps η p * F p)
          (fun p ↦ -(extCutoff eps η p * (G₀ p * fderiv ℝ φ p (0, 1)) +
            ∑ j : Fin 3, extCutoff eps η p *
              (Gj j p * fderiv ℝ φ p (EuclideanSpace.single j 1, 0)) +
            ((extCutoff eps η p * fderiv ℝ G₀ p (0, 1)) * φ p +
              ∑ j : Fin 3, (extCutoff eps η p *
                fderiv ℝ (Gj j) p (EuclideanSpace.single j 1, 0)) * φ p))) U := fun p hp ↦ by
        dsimp only
        rw [← hF_eq p hp, ← hpde p hp]
        simp only [mul_neg, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        have hs1 : ∑ j : Fin 3, extCutoff eps η p *
            (Gj j p * fderiv ℝ φ p (EuclideanSpace.single j 1, 0)) =
            ∑ j : Fin 3, extCutoff eps η p * Gj j p *
              fderiv ℝ φ p (EuclideanSpace.single j 1, 0) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        have hs2 : ∑ j : Fin 3, extCutoff eps η p *
            (fderiv ℝ (Gj j) p (EuclideanSpace.single j 1, 0) * φ p) =
            ∑ j : Fin 3, extCutoff eps η p *
              fderiv ℝ (Gj j) p (EuclideanSpace.single j 1, 0) * φ p :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hs1, hs2]
        ring
      have hm_sum := integrable_finsetSum (μ := volume.restrict U) Finset.univ fun j _ ↦ hmj j
      have hs_sum := integrable_finsetSum (μ := volume.restrict U) Finset.univ fun j _ ↦ hsj j
      have hadd_m : (∫ p in U, extCutoff eps η p * (G₀ p * fderiv ℝ φ p (0, 1)) +
          ∑ j : Fin 3, extCutoff eps η p *
            (Gj j p * fderiv ℝ φ p (EuclideanSpace.single j 1, 0))) =
          (∫ p in U, extCutoff eps η p * (G₀ p * fderiv ℝ φ p (0, 1))) +
          ∫ p in U, ∑ j : Fin 3, extCutoff eps η p *
            (Gj j p * fderiv ℝ φ p (EuclideanSpace.single j 1, 0)) := integral_add hm0 hm_sum
      have hadd_s : (∫ p in U, (extCutoff eps η p * fderiv ℝ G₀ p (0, 1)) * φ p +
          ∑ j : Fin 3, (extCutoff eps η p *
            fderiv ℝ (Gj j) p (EuclideanSpace.single j 1, 0)) * φ p) =
          (∫ p in U, (extCutoff eps η p * fderiv ℝ G₀ p (0, 1)) * φ p) +
          ∫ p in U, ∑ j : Fin 3, (extCutoff eps η p *
            fderiv ℝ (Gj j) p (EuclideanSpace.single j 1, 0)) * φ p := integral_add hs0 hs_sum
      have hadd_ms : (∫ p in U, extCutoff eps η p * (G₀ p * fderiv ℝ φ p (0, 1)) +
          ∑ j : Fin 3, extCutoff eps η p *
            (Gj j p * fderiv ℝ φ p (EuclideanSpace.single j 1, 0)) +
          ((extCutoff eps η p * fderiv ℝ G₀ p (0, 1)) * φ p +
            ∑ j : Fin 3, (extCutoff eps η p *
              fderiv ℝ (Gj j) p (EuclideanSpace.single j 1, 0)) * φ p)) =
          (∫ p in U, extCutoff eps η p * (G₀ p * fderiv ℝ φ p (0, 1)) +
            ∑ j : Fin 3, extCutoff eps η p *
              (Gj j p * fderiv ℝ φ p (EuclideanSpace.single j 1, 0))) +
          (∫ p in U, (extCutoff eps η p * fderiv ℝ G₀ p (0, 1)) * φ p +
            ∑ j : Fin 3, (extCutoff eps η p *
              fderiv ℝ (Gj j) p (EuclideanSpace.single j 1, 0)) * φ p) :=
        integral_add (hm0.add hm_sum) (hs0.add hs_sum)
      have hsum_m : (∫ p in U, ∑ j : Fin 3, extCutoff eps η p *
          (Gj j p * fderiv ℝ φ p (EuclideanSpace.single j 1, 0))) =
          ∑ j : Fin 3, ∫ p in U, extCutoff eps η p *
            (Gj j p * fderiv ℝ φ p (EuclideanSpace.single j 1, 0)) :=
        integral_finsetSum (μ := volume.restrict U) Finset.univ fun j _ ↦ hmj j
      have hsum_s : (∫ p in U, ∑ j : Fin 3, (extCutoff eps η p *
          fderiv ℝ (Gj j) p (EuclideanSpace.single j 1, 0)) * φ p) =
          ∑ j : Fin 3, ∫ p in U, (extCutoff eps η p *
            fderiv ℝ (Gj j) p (EuclideanSpace.single j 1, 0)) * φ p :=
        integral_finsetSum (μ := volume.restrict U) Finset.univ fun j _ ↦ hsj j
      rw [setIntegral_congr_fun hU.measurableSet hcongr, integral_neg, hadd_ms, hadd_m, hadd_s,
        hsum_m, hsum_s, Finset.sum_neg_distrib]
      ring
    have h0 : -(∫ p in U, extCutoff eps η p * (G₀ p * fderiv ℝ φ p (0, 1))) =
        (∫ p in U, G₀ p * fderiv ℝ (extCutoff eps η) p (0, 1) * φ p) +
        ∫ p in U, extCutoff eps η p * fderiv ℝ G₀ p (0, 1) * φ p :=
      integral_extCutoff_mul_fderiv heps hη φ (0, 1) hG₀
    have hj : ∀ j : Fin 3,
        -(∫ p in U, extCutoff eps η p *
            (Gj j p * fderiv ℝ φ p (EuclideanSpace.single j 1, 0))) =
        (∫ p in U, Gj j p * fderiv ℝ (extCutoff eps η) p (EuclideanSpace.single j 1, 0) * φ p) +
        ∫ p in U, extCutoff eps η p * fderiv ℝ (Gj j) p (EuclideanSpace.single j 1, 0) * φ p :=
      fun j ↦ integral_extCutoff_mul_fderiv heps hη φ (EuclideanSpace.single j 1, 0) (hGj j)
    rw [hLHS_split, h0]
    simp_rw [hj, Finset.sum_add_distrib]
    have hadd_flux : (∫ p in U, (G₀ p * fderiv ℝ (extCutoff eps η) p (0, 1)) * φ p) +
        ∑ j : Fin 3, ∫ p in U, (Gj j p *
          fderiv ℝ (extCutoff eps η) p (EuclideanSpace.single j 1, 0)) * φ p =
        ∫ p in U, η⁻¹ * deriv Real.smoothTransition ((‖p.1‖ - eps * p.2 - η) / η) *
          c ‖p.1‖ p.2 * ((CompressibleEuler.radialUnitDir p.1).ofLp i) ^ k * φ p := by
      have hf_sum := integrable_finsetSum (μ := volume.restrict U) Finset.univ fun j _ ↦ hfj j
      have hsum_f : (∑ j : Fin 3, ∫ p in U, (Gj j p *
          fderiv ℝ (extCutoff eps η) p (EuclideanSpace.single j 1, 0)) * φ p) =
          ∫ p in U, ∑ j : Fin 3, (Gj j p *
            fderiv ℝ (extCutoff eps η) p (EuclideanSpace.single j 1, 0)) * φ p :=
        (integral_finsetSum (μ := volume.restrict U) Finset.univ fun j _ ↦ hfj j).symm
      rw [hsum_f, ← integral_add hf0 hf_sum]
      refine setIntegral_congr_fun hU.measurableSet fun p hp ↦ ?_
      dsimp only [Pi.add_apply]
      rw [← Finset.sum_mul, ← add_mul, hflux η hη p hp]
    linarith
  refine tendsto_nhds_unique (hLHS.congr' ?_) hRHS
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact h_eq η hη

end ExteriorCutoff

end

end

end Papers.arxiv_2508_12492
