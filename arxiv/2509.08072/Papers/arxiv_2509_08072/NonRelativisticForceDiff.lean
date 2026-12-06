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

public import Papers.arxiv_2509_08072.NonRelativisticWavePullbackDiff

import Papers.arxiv_2509_08072.NonRelativisticRadialIBP
import PaperLib.Analysis.KineticTransport.KernelInterpolation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Force-Field Difference Estimate via Radial Momentum IBP (`arXiv:2509.08072v1`)

Uniform-in-$c$ ($1 \le c \le \infty$) $O((1 + t)^{-(\alpha + 1)})$ force-field difference bound
(Lemma 5.3) comparing the relativistic ($1 \le c < \infty$) and non-relativistic ($c = \infty$)
self-consistent Vlasov force fields via $g_c - g_\infty$ pullback stability and radial momentum
integration by parts along the interpolated free-flow velocity $v_{c,\theta}(p)$.

## Main declarations

- `nrForceDiffConst`, `nrForceDiffConst_pos`, `norm_selfForceField_sub_top_le`: force-field
  difference bound (Lemma 5.3).

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
- Section 5 (Lemma 5.3, eq. `(5.6)`): Step 1 and 3D kernel interpolation.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Force-Field Difference Estimate (`Lemma 5.3`) -/

section ForceDiffMain

private lemma sum_coord_smul_single_eq (v : E3) :
    ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) = v := by
  ext j
  simp [Pi.single_apply]

private lemma fderiv_mul_coord_apply {f g : E3 → ℝ} {p v : E3} {f' g' : E3 →L[ℝ] ℝ}
    (hf : HasFDerivAt f f' p) (hg : HasFDerivAt g g' p) :
    fderiv ℝ (fun p' ↦ f p' * g p') p v = g p * f' v + f p * g' v := by
  change fderiv ℝ (f * g) p v = _
  rw [(hf.mul hg).fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private lemma le_mul_rpow_neg_of_pow_le {c C : ℝ} {p : E3} {n : ℕ}
    (h : TauCeti.PDE.japaneseBracket p ^ n * c ≤ C) :
    c ≤ C * TauCeti.PDE.japaneseBracket p ^ (-(n : ℝ)) := by
  have hp := TauCeti.PDE.japaneseBracket_pos p
  rw [Real.rpow_neg hp.le, Real.rpow_natCast, le_mul_inv_iff₀ (pow_pos hp n)]
  simpa [mul_comm] using h

/-- Explicit positive constant governing the non-relativistic force-field difference bound
`norm_selfForceField_sub_top_le`. -/
@[expose, nolint defsWithUnderscore] def nrForceDiffConst (α C_w s : ℝ) : ℝ :=
  let I_s := ∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)
  let J_5 := ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)
  let K_interp := 2 * C_w * max (3 * volume.real (Metric.ball (0 : E3) 1) / (2 - α)) 1
  let R₀ := 2 + 4 * α / (α - 1)
  let A₁ := 9 * R₀ ^ (s + 9) * I_s * J_5 +
    wavePullbackDiffL1Const α * I_s * J_5
  let A₂ := 8 * max J_5 I_s * (9 * R₀ ^ (s + 9) +
    2 * (1 + α * (4 / (α - 1) + 1 / α)) ^ (s + 12))
  K_interp * A₁ ^ ((2 - α) / 3) * A₂ ^ ((α + 1) / 3)

lemma nrForceDiffConst_def : nrForceDiffConst = fun α C_w s ↦
    let I_s := ∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)
    let J_5 := ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)
    let K_interp := 2 * C_w * max (3 * volume.real (Metric.ball (0 : E3) 1) / (2 - α)) 1
    let R₀ := 2 + 4 * α / (α - 1)
    let A₁ := 9 * R₀ ^ (s + 9) * I_s * J_5 +
      wavePullbackDiffL1Const α * I_s * J_5
    let A₂ := 8 * max J_5 I_s * (9 * R₀ ^ (s + 9) +
      2 * (1 + α * (4 / (α - 1) + 1 / α)) ^ (s + 12))
    K_interp * A₁ ^ ((2 - α) / 3) * A₂ ^ ((α + 1) / 3) := rfl

@[simp, grind =] lemma nrForceDiffConst_apply (α C_w s : ℝ) :
    nrForceDiffConst α C_w s =
      let I_s := ∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)
      let J_5 := ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)
      let K_interp := 2 * C_w * max (3 * volume.real (Metric.ball (0 : E3) 1) / (2 - α)) 1
      let R₀ := 2 + 4 * α / (α - 1)
      let A₁ := 9 * R₀ ^ (s + 9) * I_s * J_5 +
        wavePullbackDiffL1Const α * I_s * J_5
      let A₂ := 8 * max J_5 I_s * (9 * R₀ ^ (s + 9) +
        2 * (1 + α * (4 / (α - 1) + 1 / α)) ^ (s + 12))
      K_interp * A₁ ^ ((2 - α) / 3) * A₂ ^ ((α + 1) / 3) := rfl

/-- Strict positivity `0 < nrForceDiffConst α C_w s` for `1 < α < 2`, `0 < C_w`, `3 < s`. -/
lemma nrForceDiffConst_pos {α C_w s : ℝ} (hα : 1 < α) (hα2 : α < 2) (hC : 0 < C_w)
    (hs : 3 < s) : 0 < nrForceDiffConst α C_w s := by
  rw [nrForceDiffConst_apply]
  have hI_pos := integral_japaneseBracket_neg_rpow_pos hs
  have hJ_pos := integral_japaneseBracket_neg_rpow_pos (s := 5) (by norm_num)
  have hW_pos := wavePullbackDiffL1Const_pos hα
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have h2α : 0 < 2 - α := sub_pos.mpr hα2
  positivity

private lemma norm_interpVelocityDeriv_le (c : WithTop ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (p : E3) : ‖KineticTransport.interpVelocityDeriv c θ p‖ ≤ 2 := by
  have hA : ‖KineticTransport.relativisticJacobian c p‖ ≤ 2 :=
    (KineticTransport.norm_relativisticJacobian_le c p).trans
      (mul_le_of_le_one_right zero_le_two
        (inv_le_one_of_one_le₀ (KineticTransport.one_le_lorentzFactor c p)))
  have hI : ‖ContinuousLinearMap.id ℝ E3‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  rw [KineticTransport.interpVelocityDeriv_def]
  calc ‖θ • KineticTransport.relativisticJacobian c p +
          (1 - θ) • ContinuousLinearMap.id ℝ E3‖
      ≤ θ * ‖KineticTransport.relativisticJacobian c p‖ +
          (1 - θ) * ‖ContinuousLinearMap.id ℝ E3‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ0, Real.norm_of_nonneg (sub_nonneg.mpr hθ1)]
    _ ≤ θ * 2 + (1 - θ) * 2 := by gcongr; linarith
    _ = 2 := by ring

private lemma wavePullback_inf_deriv_bounds {α η₀ s η : ℝ} (hα : 1 < α) (hs : 3 < s)
    (hη₀ : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) {E_inf : ℝ → E3 → E3}
    (hEinf : IsDecayingForceField α η₀ E_inf) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) {t : ℝ} (ht : 0 ≤ t) :
    let R₀ := 2 + 4 * α / (α - 1)
    let G : E3 × E3 → ℝ := fun q ↦ wavePullbackDist ⊤ E_inf f₀ t q.1 q.2
    let D₁G : E3 → E3 → (E3 →L[ℝ] ℝ) := fun y p ↦
      (fderiv ℝ G (y, p)).comp (ContinuousLinearMap.inl ℝ E3 E3)
    let D₂G : E3 → E3 → (E3 →L[ℝ] ℝ) := fun y p ↦
      (fderiv ℝ G (y, p)).comp (ContinuousLinearMap.inr ℝ E3 E3)
    ContDiff ℝ 1 G ∧
      (∀ y p : E3, fderiv ℝ (fun y' ↦ wavePullbackDist ⊤ E_inf f₀ t y' p) y = D₁G y p) ∧
      Continuous (fun q : E3 × E3 ↦ D₁G q.1 q.2) ∧
      Continuous (fun q : E3 × E3 ↦ D₂G q.1 q.2) ∧
      (∀ y p : E3, TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 8 *
        |G (y, p)| ≤ R₀ ^ (s + 8) * η) ∧
      (∀ y p : E3, TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 9 *
        ‖D₁G y p‖ ≤ 2 * R₀ ^ (s + 9) * η) ∧
      (∀ y p : E3, TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 9 *
        ‖D₂G y p‖ ≤ 2 * R₀ ^ (s + 9) * η) := by
  intro R₀ G D₁G D₂G
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hη_nn : 0 ≤ η := hf₀.nonneg
  have hEinf_cb := hEinf.isCompactBoundedForceField
  have hG_cd : ContDiff ℝ 1 G := hf₀.contDiff.comp (contDiff_finiteWaveOpInv hEinf_cb ⊤ t)
  have hD₁_eq : ∀ y p : E3, fderiv ℝ (fun y' ↦ wavePullbackDist ⊤ E_inf f₀ t y' p) y = D₁G y p :=
    fun y p ↦ by
      change fderiv ℝ (G ∘ fun y' : E3 ↦ (y', p)) y = D₁G y p
      exact ((hG_cd.differentiable one_ne_zero (y, p)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_left y p)).fderiv
  have hD₁_cont : Continuous (fun q : E3 × E3 ↦ D₁G q.1 q.2) :=
    ((ContinuousLinearMap.compL ℝ E3 (E3 × E3) ℝ).flip (ContinuousLinearMap.inl ℝ E3 E3)
      ).continuous.comp (hG_cd.continuous_fderiv one_ne_zero)
  have hD₂_cont : Continuous (fun q : E3 × E3 ↦ D₂G q.1 q.2) :=
    ((ContinuousLinearMap.compL ℝ E3 (E3 × E3) ℝ).flip (ContinuousLinearMap.inr ℝ E3 E3)
      ).continuous.comp (hG_cd.continuous_fderiv one_ne_zero)
  have hG_bound : ∀ y p : E3,
      TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 8 * |G (y, p)| ≤
        R₀ ^ (s + 8) * η := fun y p ↦ by
    have hw := (japaneseBracket_mul_wavePullback_le (s := s) (r := 8) hα hη₀ (by linarith)
      (by norm_num) hEinf ⊤ ht (H := f₀)
      (fun u v ↦ by simpa [Real.rpow_natCast] using (hf₀.weighted_eight u v).1) y p).1
    simpa [R₀, G, wavePullbackDist_apply, Real.rpow_natCast, max_eq_left hη_nn] using hw
  have hDG_bound : ∀ y p : E3,
      TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 9 * ‖fderiv ℝ G (y, p)‖ ≤
        2 * R₀ ^ (s + 9) * η := fun y p ↦ by
    have hinv_fd : ‖fderiv ℝ (finiteWaveOpInv ⊤ E_inf t) (y, p)‖ ≤ 2 :=
      (norm_fderiv_finiteWaveOpInv_le le_top hα hη₀ hsmall hEinf ht (y, p)).trans (by linarith)
    have hcomp : fderiv ℝ G (y, p) =
        (fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv ⊤ E_inf t (y, p))).comp
          (fderiv ℝ (finiteWaveOpInv ⊤ E_inf t) (y, p)) :=
      ((hf₀.contDiff.differentiable one_ne_zero _).hasFDerivAt.comp (y, p)
        ((contDiff_finiteWaveOpInv hEinf_cb ⊤ t).differentiable one_ne_zero
          (y, p)).hasFDerivAt).fderiv
    have hnorm_G : ‖fderiv ℝ G (y, p)‖ ≤
        2 * ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv ⊤ E_inf t (y, p))‖ := by
      rw [hcomp]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left hinv_fd (norm_nonneg _)).trans_eq (mul_comm _ _))
    have hw := (japaneseBracket_mul_wavePullback_le (s := s) (r := 9) hα hη₀ (by linarith)
      (by norm_num) hEinf ⊤ ht (H := fun u v ↦ fderiv ℝ (Function.uncurry f₀) (u, v))
      (fun u v ↦ by
        have h9 := hf₀.2.2 u v
        have hx := Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg u) s
        have hp := TauCeti.PDE.japaneseBracket_nonneg v
        have hval : TauCeti.PDE.japaneseBracket u ^ s * TauCeti.PDE.japaneseBracket v ^ 9 *
            ‖fderiv ℝ (Function.uncurry f₀) (u, v)‖ ≤ η :=
          by linarith [mul_nonneg (mul_nonneg hx (pow_nonneg hp 8)) (abs_nonneg (f₀ u v))]
        simpa [Real.rpow_natCast] using hval) y p).1
    have hw' : TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 9 *
        ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv ⊤ E_inf t (y, p))‖ ≤
        R₀ ^ (s + 9) * η := by
      simpa [R₀, Real.rpow_natCast, max_eq_left hη_nn] using hw
    have hjb_nn : 0 ≤ TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 9 :=
      mul_nonneg (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg y) s)
        (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 9)
    calc TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 9 * ‖fderiv ℝ G (y, p)‖
        ≤ TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 9 *
            (2 * ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv ⊤ E_inf t (y, p))‖) :=
          mul_le_mul_of_nonneg_left hnorm_G hjb_nn
      _ = 2 * (TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 9 *
            ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv ⊤ E_inf t (y, p))‖) := by ring
      _ ≤ 2 * (R₀ ^ (s + 9) * η) := mul_le_mul_of_nonneg_left hw' zero_le_two
      _ = 2 * R₀ ^ (s + 9) * η := by ring
  refine ⟨hG_cd, hD₁_eq, hD₁_cont, hD₂_cont, hG_bound, fun y p ↦ ?_, fun y p ↦ ?_⟩
  · have hinl : ‖D₁G y p‖ ≤ ‖fderiv ℝ G (y, p)‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def]))
    exact (mul_le_mul_of_nonneg_left hinl (mul_nonneg
      (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg y) s)
      (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 9))).trans (hDG_bound y p)
  · have hinr : ‖D₂G y p‖ ≤ ‖fderiv ℝ G (y, p)‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def]))
    exact (mul_le_mul_of_nonneg_left hinr (mul_nonneg
      (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg y) s)
      (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 9))).trans (hDG_bound y p)

private lemma nr_ibp_slice_eq {c : WithTop ℝ} {α s η : ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    (hα : 1 < α) (hs : 3 < s) (hη_nn : 0 ≤ η) {G : E3 × E3 → ℝ} (hG_cd : ContDiff ℝ 1 G)
    {D₁G D₂G : E3 → E3 → (E3 →L[ℝ] ℝ)}
    (hD₁G : ∀ y p, D₁G y p = (fderiv ℝ G (y, p)).comp (ContinuousLinearMap.inl ℝ E3 E3))
    (hD₂G : ∀ y p, D₂G y p = (fderiv ℝ G (y, p)).comp (ContinuousLinearMap.inr ℝ E3 E3))
    (hD₁_cont : Continuous (fun q : E3 × E3 ↦ D₁G q.1 q.2))
    (hD₂_cont : Continuous (fun q : E3 × E3 ↦ D₂G q.1 q.2))
    (hG_bound : ∀ y p : E3,
      TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 8 * |G (y, p)| ≤
        (2 + 4 * α / (α - 1)) ^ (s + 8) * η)
    (hD₁_bound : ∀ y p : E3,
      TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 9 * ‖D₁G y p‖ ≤
        2 * (2 + 4 * α / (α - 1)) ^ (s + 9) * η)
    (hD₂_bound : ∀ y p : E3,
      TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 9 * ‖D₂G y p‖ ≤
        2 * (2 + 4 * α / (α - 1)) ^ (s + 9) * η)
    (t : ℝ) (ht : 0 ≤ t) (x : E3) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∫ p : E3, t * D₁G (x - t • KineticTransport.interpVelocity c θ p) p
        (p - KineticTransport.relativisticVelocity c p) =
      KineticTransport.interpFreeFlowIntegral c θ t
        (fun y p ↦ D₂G y p (nrIBPVec c θ p) + G (y, p) * nrIBPDiv c θ p) volume x := by
  set R₀ := 2 + 4 * α / (α - 1)
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hR₀_pos : 0 < R₀ := by positivity
  let h_θ : E3 → E3 → ℝ := fun y p ↦ D₂G y p (nrIBPVec c θ p) + G (y, p) * nrIBPDiv c θ p
  let H : E3 → ℝ := fun p' ↦ G (x - t • KineticTransport.interpVelocity c θ p', p')
  have hH_deriv : ∀ p : E3, HasFDerivAt H
      ((D₁G (x - t • KineticTransport.interpVelocity c θ p) p).comp
        ((-t) • KineticTransport.interpVelocityDeriv c θ p) +
        D₂G (x - t • KineticTransport.interpVelocity c θ p) p) p := fun p ↦ by
    have harg : HasFDerivAt
        (fun p' : E3 ↦ (x - t • KineticTransport.interpVelocity c θ p', p'))
        ((((-t) • KineticTransport.interpVelocityDeriv c θ p)).prod
          (ContinuousLinearMap.id ℝ E3)) p := by
      have h1 : HasFDerivAt (fun p' : E3 ↦ x - t • KineticTransport.interpVelocity c θ p')
          ((-t) • KineticTransport.interpVelocityDeriv c θ p) p :=
        (((KineticTransport.hasFDerivAt_interpVelocity c θ p).const_smul t).const_sub
          x).congr_fderiv (by simp [neg_smul])
      exact h1.prodMk (hasFDerivAt_id p)
    refine ((hG_cd.differentiable one_ne_zero _).hasFDerivAt.comp p harg).congr_fderiv ?_
    ext v
    simp only [hD₁G, hD₂G, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, add_apply, ← map_add]
    exact congrArg (fderiv ℝ G _) (by ext <;> simp)
  have hH_id : ∀ p : E3,
      t * D₁G (x - t • KineticTransport.interpVelocity c θ p) p
          (p - KineticTransport.relativisticVelocity c p) =
        h_θ (x - t • KineticTransport.interpVelocity c θ p) p -
          (fderiv ℝ H p (nrIBPVec c θ p) + H p * nrIBPDiv c θ p) := fun p ↦ by
    rw [(hH_deriv p).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_eq_mul]
    rw [interpVelocityDeriv_nrIBPVec hθ1 p]
    dsimp only [h_θ, H]
    ring
  have hprod_sum : ∀ p : E3, fderiv ℝ H p (nrIBPVec c θ p) + H p * nrIBPDiv c θ p =
      ∑ i : Fin 3, fderiv ℝ (fun p' ↦ H p' * (nrIBPVec c θ p') i) p
        (EuclideanSpace.single i 1) := fun p ↦ by
    have hsum1 : fderiv ℝ H p (nrIBPVec c θ p) = ∑ i : Fin 3,
        (nrIBPVec c θ p) i * fderiv ℝ H p (EuclideanSpace.single i 1) := by
      conv_lhs => rw [← sum_coord_smul_single_eq (nrIBPVec c θ p)]
      simp [map_sum, map_smul, smul_eq_mul]
    have hsum2 : H p * nrIBPDiv c θ p = ∑ i : Fin 3,
        H p * fderiv ℝ (fun q : E3 ↦ (nrIBPVec c θ q) i) p (EuclideanSpace.single i 1) := by
      rw [← sum_fderiv_nrIBPVec_coord_eq hθ1 p, Finset.mul_sum]
    have hterm : ∀ i : Fin 3, fderiv ℝ (fun p' ↦ H p' * (nrIBPVec c θ p') i) p
        (EuclideanSpace.single i 1) =
        (nrIBPVec c θ p) i * fderiv ℝ H p (EuclideanSpace.single i 1) +
          H p * fderiv ℝ (fun q : E3 ↦ (nrIBPVec c θ q) i) p
            (EuclideanSpace.single i 1) := fun i ↦
      fderiv_mul_coord_apply (hH_deriv p).differentiableAt.hasFDerivAt
        (hasFDerivAt_nrIBPVec_coord (c := c) hθ1 i p).differentiableAt.hasFDerivAt
    simp_rw [hterm, Finset.sum_add_distrib, ← hsum1, ← hsum2]
  have hHp : ∀ p : E3, |H p| ≤ R₀ ^ (s + 8) * η *
      TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) := fun p ↦ by
    have hp_pos := TauCeti.PDE.japaneseBracket_pos p
    have hy1 : 1 ≤ TauCeti.PDE.japaneseBracket
        (x - t • KineticTransport.interpVelocity c θ p) ^ s :=
      Real.one_le_rpow (TauCeti.PDE.one_le_japaneseBracket _) (by linarith)
    have h1 := hG_bound (x - t • KineticTransport.interpVelocity c θ p) p
    have h2 : TauCeti.PDE.japaneseBracket p ^ 8 * |H p| ≤ R₀ ^ (s + 8) * η :=
      (le_mul_of_one_le_left (mul_nonneg (pow_nonneg hp_pos.le 8) (abs_nonneg _))
        hy1).trans (by simpa only [H, mul_assoc] using h1)
    exact_mod_cast le_mul_rpow_neg_of_pow_le h2
  have harg_c : Continuous (fun p : E3 ↦
      (x - t • KineticTransport.interpVelocity c θ p, p)) :=
    (continuous_const.sub ((KineticTransport.contDiff_interpVelocity
      c θ).continuous.const_smul t)).prodMk continuous_id
  have hH_c : Continuous H := hG_cd.continuous.comp harg_c
  have hFi_int : ∀ i : Fin 3, Integrable (fun p : E3 ↦
      fderiv ℝ (fun p' ↦ H p' * (nrIBPVec c θ p') i) p
        (EuclideanSpace.single i 1)) volume := fun i ↦ by
    have hV_c : Continuous (fun p : E3 ↦ (nrIBPVec c θ p) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_nrIBPVec hθ1)
    have hdH_c : Continuous (fun p : E3 ↦ fderiv ℝ H p (EuclideanSpace.single i 1)) := by
      have hdH_eq : (fun p : E3 ↦ fderiv ℝ H p (EuclideanSpace.single i 1)) =
          fun p ↦ D₁G (x - t • KineticTransport.interpVelocity c θ p) p
            ((-t) • KineticTransport.interpVelocityDeriv c θ p (EuclideanSpace.single i 1)) +
            D₂G (x - t • KineticTransport.interpVelocity c θ p) p (EuclideanSpace.single i 1) :=
        funext fun p ↦ by
          rw [(hH_deriv p).fderiv, add_apply, ContinuousLinearMap.comp_apply, smul_apply]
      rw [hdH_eq]
      have hfd_interp : Continuous (fun p : E3 ↦
          KineticTransport.interpVelocityDeriv c θ p) := by
        have hfd : Continuous (fun p : E3 ↦
            fderiv ℝ (KineticTransport.interpVelocity c θ) p) :=
          (KineticTransport.contDiff_interpVelocity c θ).continuous_fderiv (by simp)
        exact hfd.congr fun p ↦ (KineticTransport.hasFDerivAt_interpVelocity c θ p).fderiv
      have hvd_c : Continuous (fun p : E3 ↦ (-t) •
          KineticTransport.interpVelocityDeriv c θ p (EuclideanSpace.single i 1)) :=
        (continuous_const : Continuous fun _ : E3 ↦ (-t : ℝ)).smul
          (hfd_interp.clm_apply
            (continuous_const : Continuous fun _ : E3 ↦ EuclideanSpace.single i (1 : ℝ)))
      exact ((hD₁_cont.comp harg_c).clm_apply hvd_c).add
        ((hD₂_cont.comp harg_c).clm_apply continuous_const)
    have hFi_c : Continuous (fun p : E3 ↦
        fderiv ℝ (fun p' ↦ H p' * (nrIBPVec c θ p') i) p (EuclideanSpace.single i 1)) := by
      have heq : (fun p : E3 ↦ fderiv ℝ (fun p' ↦ H p' * (nrIBPVec c θ p') i) p
            (EuclideanSpace.single i 1)) =
          fun p ↦ (nrIBPVec c θ p) i * fderiv ℝ H p (EuclideanSpace.single i 1) +
            H p * fderiv ℝ (fun q : E3 ↦ (nrIBPVec c θ q) i) p
              (EuclideanSpace.single i 1) := funext fun p ↦
        fderiv_mul_coord_apply (hH_deriv p).differentiableAt.hasFDerivAt
          (hasFDerivAt_nrIBPVec_coord (c := c) hθ1 i p).differentiableAt.hasFDerivAt
      rw [heq]
      exact (hV_c.mul hdH_c).add (hH_c.mul (continuous_fderiv_nrIBPVec_coord hθ1 i))
    let C_Fi : ℝ := ((2 * t + 1) * 2 * R₀ ^ (s + 9) + 7 * R₀ ^ (s + 8)) * η *
      KineticTransport.invSpeedSq c
    refine ((integrable_jb_neg_rpow_E3 (r := 5) (by norm_num)).const_mul C_Fi).mono'
      hFi_c.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    have hp_pos := TauCeti.PDE.japaneseBracket_pos p
    have hy1 : 1 ≤ TauCeti.PDE.japaneseBracket
        (x - t • KineticTransport.interpVelocity c θ p) ^ s :=
      Real.one_le_rpow (TauCeti.PDE.one_le_japaneseBracket _) (by linarith)
    have hd_le : ∀ (D : E3 → E3 → (E3 →L[ℝ] ℝ)),
        (∀ y q, TauCeti.PDE.japaneseBracket y ^ s *
          TauCeti.PDE.japaneseBracket q ^ 9 * ‖D y q‖ ≤ 2 * R₀ ^ (s + 9) * η) →
        ‖D (x - t • KineticTransport.interpVelocity c θ p) p‖ ≤
          2 * R₀ ^ (s + 9) * η * TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) := fun D hD ↦ by
      have h1 := hD (x - t • KineticTransport.interpVelocity c θ p) p
      have h2 : TauCeti.PDE.japaneseBracket p ^ 9 *
          ‖D (x - t • KineticTransport.interpVelocity c θ p) p‖ ≤ 2 * R₀ ^ (s + 9) * η :=
        (le_mul_of_one_le_left (mul_nonneg (pow_nonneg hp_pos.le 9) (norm_nonneg _))
          hy1).trans (by simpa only [mul_assoc] using h1)
      exact_mod_cast le_mul_rpow_neg_of_pow_le h2
    have hd1 := hd_le D₁G hD₁_bound
    have hd2 := hd_le D₂G hD₂_bound
    have he_norm : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by rw [PiLp.norm_single, norm_one]
    have hdH_le : ‖fderiv ℝ H p (EuclideanSpace.single i 1)‖ ≤
        (2 * t + 1) * (2 * R₀ ^ (s + 9) * η) * TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) := by
      have heq_f : fderiv ℝ H p (EuclideanSpace.single i 1) =
          -(t • D₁G (x - t • KineticTransport.interpVelocity c θ p) p
            (KineticTransport.interpVelocityDeriv c θ p (EuclideanSpace.single i 1))) +
          D₂G (x - t • KineticTransport.interpVelocity c θ p) p
            (EuclideanSpace.single i 1) := by
        rw [(hH_deriv p).fderiv, add_apply, ContinuousLinearMap.comp_apply, smul_apply, neg_smul,
          map_neg, map_smul]
      have h_t1 : ‖D₁G (x - t • KineticTransport.interpVelocity c θ p) p
          (KineticTransport.interpVelocityDeriv c θ p (EuclideanSpace.single i 1))‖ ≤
          2 * (2 * R₀ ^ (s + 9) * η * TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ)) := by
        have hdv : ‖KineticTransport.interpVelocityDeriv c θ p
            (EuclideanSpace.single i 1)‖ ≤ 2 :=
          ((KineticTransport.interpVelocityDeriv c θ p).le_opNorm _).trans
            (mul_le_of_le_one_right (norm_nonneg _) he_norm |>.trans
              (norm_interpVelocityDeriv_le c hθ0 hθ1 p))
        rw [Real.norm_eq_abs]
        exact ((D₁G _ _).le_opNorm _).trans (mul_le_mul hd1 hdv (norm_nonneg _)
          (by positivity)) |>.trans_eq (by ring)
      have h_t2 : ‖D₂G (x - t • KineticTransport.interpVelocity c θ p) p
          (EuclideanSpace.single i 1)‖ ≤
          2 * R₀ ^ (s + 9) * η * TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) := by
        rw [Real.norm_eq_abs]
        exact ((D₂G _ _).le_opNorm _).trans
          (mul_le_of_le_one_right (norm_nonneg _) he_norm |>.trans hd2)
      calc ‖fderiv ℝ H p (EuclideanSpace.single i 1)‖
          = ‖-(t • D₁G (x - t • KineticTransport.interpVelocity c θ p) p
                (KineticTransport.interpVelocityDeriv c θ p (EuclideanSpace.single i 1))) +
              D₂G (x - t • KineticTransport.interpVelocity c θ p) p
                (EuclideanSpace.single i 1)‖ := by rw [heq_f]
        _ ≤ t * ‖D₁G (x - t • KineticTransport.interpVelocity c θ p) p
                (KineticTransport.interpVelocityDeriv c θ p (EuclideanSpace.single i 1))‖ +
              ‖D₂G (x - t • KineticTransport.interpVelocity c θ p) p
                (EuclideanSpace.single i 1)‖ :=
            (norm_add_le _ _).trans (by rw [norm_neg, norm_smul, Real.norm_of_nonneg ht])
        _ ≤ t * (2 * (2 * R₀ ^ (s + 9) * η * TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ))) +
              (2 * R₀ ^ (s + 9) * η * TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ)) := by gcongr
        _ = (2 * t + 1) * (2 * R₀ ^ (s + 9) * η) *
              TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) := by ring
    have hVi : |(nrIBPVec c θ p) i| ≤ KineticTransport.invSpeedSq c *
        TauCeti.PDE.japaneseBracket p ^ 4 :=
      (PiLp.norm_apply_le (nrIBPVec c θ p) i).trans (norm_nrIBPVec_le hc hθ1 p).2
    have hdVi := norm_fderiv_nrIBPVec_coord_single_le hc hθ0 hθ1 i p
    have hp94 : TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) *
        TauCeti.PDE.japaneseBracket p ^ 4 = TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_add hp_pos]; ring_nf
    have hp83 : TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) *
        TauCeti.PDE.japaneseBracket p ^ 3 = TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_add hp_pos]; ring_nf
    rw [fderiv_mul_coord_apply (hH_deriv p).differentiableAt.hasFDerivAt
      (hasFDerivAt_nrIBPVec_coord (c := c) hθ1 i p).differentiableAt.hasFDerivAt,
      Real.norm_eq_abs, add_comm]
    calc |H p * fderiv ℝ (fun q : E3 ↦ (nrIBPVec c θ q) i) p (EuclideanSpace.single i 1) +
            (nrIBPVec c θ p) i * fderiv ℝ H p (EuclideanSpace.single i 1)|
        ≤ |H p| * |fderiv ℝ (fun q : E3 ↦ (nrIBPVec c θ q) i) p
              (EuclideanSpace.single i 1)| +
            |(nrIBPVec c θ p) i| * ‖fderiv ℝ H p (EuclideanSpace.single i 1)‖ :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; rfl)
      _ ≤ (R₀ ^ (s + 8) * η * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ)) *
              (7 * KineticTransport.invSpeedSq c * TauCeti.PDE.japaneseBracket p ^ 3) +
            (KineticTransport.invSpeedSq c * TauCeti.PDE.japaneseBracket p ^ 4) *
              ((2 * t + 1) * (2 * R₀ ^ (s + 9) * η) *
                TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ)) :=
          add_le_add (mul_le_mul (hHp p) hdVi (abs_nonneg _) (by positivity))
            (mul_le_mul hVi hdH_le (norm_nonneg _)
              (mul_nonneg (KineticTransport.invSpeedSq_nonneg c) (pow_nonneg hp_pos.le 4)))
      _ = 7 * R₀ ^ (s + 8) * η * KineticTransport.invSpeedSq c *
              (TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) * TauCeti.PDE.japaneseBracket p ^ 3) +
            (2 * t + 1) * 2 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c *
              (TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) * TauCeti.PDE.japaneseBracket p ^ 4) := by
          ring
      _ = C_Fi * TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ) := by
          rw [hp83, hp94]; dsimp only [C_Fi]; ring
  have hzero_i : ∀ i : Fin 3, ∫ p : E3,
      fderiv ℝ (fun p' ↦ H p' * (nrIBPVec c θ p') i) p (EuclideanSpace.single i 1) = 0 :=
    fun i ↦ by
      let F_i : E3 → ℝ := fun p' ↦ H p' * (nrIBPVec c θ p') i
      have hFi_diff : Differentiable ℝ F_i := fun p ↦
        ((hH_deriv p).mul (hasFDerivAt_nrIBPVec_coord (c := c) hθ1 i p)).differentiableAt
      have hFi_decay : ∀ p : E3, |F_i p| ≤
          (R₀ ^ (s + 8) * η * KineticTransport.invSpeedSq c) *
            TauCeti.PDE.japaneseBracket p ^ (-4 : ℝ) := fun p ↦ by
        have hp_pos := TauCeti.PDE.japaneseBracket_pos p
        have hVi : |(nrIBPVec c θ p) i| ≤ KineticTransport.invSpeedSq c *
            TauCeti.PDE.japaneseBracket p ^ 4 :=
          (PiLp.norm_apply_le (nrIBPVec c θ p) i).trans (norm_nrIBPVec_le hc hθ1 p).2
        have hp84 : TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) *
            TauCeti.PDE.japaneseBracket p ^ 4 = TauCeti.PDE.japaneseBracket p ^ (-4 : ℝ) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_add hp_pos]; ring_nf
        rw [show F_i p = H p * (nrIBPVec c θ p) i from rfl, abs_mul]
        exact (mul_le_mul (hHp p) hVi (abs_nonneg _) (by positivity)).trans_eq
          (by rw [mul_assoc (R₀ ^ (s + 8) * η),
            mul_left_comm (TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ)), hp84]; ring)
      exact integral_fderiv_single_eq_zero hFi_diff i (hFi_int i)
        (mul_nonneg (mul_nonneg (by positivity) hη_nn) (KineticTransport.invSpeedSq_nonneg c))
        hFi_decay
  have h_sum_int : Integrable (fun p : E3 ↦
      ∑ i : Fin 3, fderiv ℝ (fun p' ↦ H p' * (nrIBPVec c θ p') i) p
        (EuclideanSpace.single i 1)) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ hFi_int i
  have hh_cont_p : Continuous
      (fun p : E3 ↦ h_θ (x - t • KineticTransport.interpVelocity c θ p) p) :=
    ((hD₂_cont.comp harg_c).clm_apply (continuous_nrIBPVec hθ1)).add
      ((hG_cd.continuous.comp harg_c).mul (continuous_nrIBPDiv hθ1))
  have hh_slice_dom : ∀ p : E3,
      ‖h_θ (x - t • KineticTransport.interpVelocity c θ p) p‖ ≤
        9 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c *
          TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ) := fun p ↦ by
    have hp_pos := TauCeti.PDE.japaneseBracket_pos p
    have hy1 : 1 ≤ TauCeti.PDE.japaneseBracket
        (x - t • KineticTransport.interpVelocity c θ p) ^ s :=
      Real.one_le_rpow (TauCeti.PDE.one_le_japaneseBracket _) (by linarith)
    have hR_ge1 : 1 ≤ R₀ := by
      have : 0 ≤ 4 * α / (α - 1) := by positivity
      dsimp [R₀]; linarith
    have hR_le : R₀ ^ (s + 8) ≤ R₀ ^ (s + 9) :=
      Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith)
    have hvec := (norm_nrIBPVec_le hc hθ1 p).2
    have hdiv := (nrIBPDiv_le hc hθ1 p).2
    have h1 : TauCeti.PDE.japaneseBracket p ^ 5 *
        |D₂G (x - t • KineticTransport.interpVelocity c θ p) p (nrIBPVec c θ p)| ≤
        2 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c := by
      have hD2 : TauCeti.PDE.japaneseBracket p ^ 9 *
          ‖D₂G (x - t • KineticTransport.interpVelocity c θ p) p‖ ≤ 2 * R₀ ^ (s + 9) * η :=
        (le_mul_of_one_le_left (mul_nonneg (pow_nonneg hp_pos.le 9) (norm_nonneg _))
          hy1).trans (by simpa only [mul_assoc] using hD₂_bound _ p)
      have hp95 : TauCeti.PDE.japaneseBracket p ^ 5 * TauCeti.PDE.japaneseBracket p ^ 4 =
          TauCeti.PDE.japaneseBracket p ^ 9 := by ring
      calc TauCeti.PDE.japaneseBracket p ^ 5 *
            |D₂G (x - t • KineticTransport.interpVelocity c θ p) p (nrIBPVec c θ p)|
          ≤ TauCeti.PDE.japaneseBracket p ^ 5 *
              (‖D₂G (x - t • KineticTransport.interpVelocity c θ p) p‖ *
                (KineticTransport.invSpeedSq c * TauCeti.PDE.japaneseBracket p ^ 4)) := by
            gcongr
            exact ((D₂G _ _).le_opNorm _).trans (mul_le_mul_of_nonneg_left hvec (norm_nonneg _))
        _ = (TauCeti.PDE.japaneseBracket p ^ 9 *
              ‖D₂G (x - t • KineticTransport.interpVelocity c θ p) p‖) *
              KineticTransport.invSpeedSq c := by rw [← hp95]; ring
        _ ≤ (2 * R₀ ^ (s + 9) * η) * KineticTransport.invSpeedSq c :=
            mul_le_mul_of_nonneg_right hD2 (KineticTransport.invSpeedSq_nonneg c)
        _ = 2 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c := by ring
    have h2 : TauCeti.PDE.japaneseBracket p ^ 5 * |H p * nrIBPDiv c θ p| ≤
        7 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c := by
      have hG8 : TauCeti.PDE.japaneseBracket p ^ 8 * |H p| ≤ R₀ ^ (s + 8) * η :=
        (le_mul_of_one_le_left (mul_nonneg (pow_nonneg hp_pos.le 8) (abs_nonneg _))
          hy1).trans (by simpa only [H, mul_assoc] using hG_bound _ p)
      have hp85 : TauCeti.PDE.japaneseBracket p ^ 5 * TauCeti.PDE.japaneseBracket p ^ 3 =
          TauCeti.PDE.japaneseBracket p ^ 8 := by ring
      calc TauCeti.PDE.japaneseBracket p ^ 5 * |H p * nrIBPDiv c θ p|
          ≤ TauCeti.PDE.japaneseBracket p ^ 5 *
              (|H p| * (7 * KineticTransport.invSpeedSq c *
                TauCeti.PDE.japaneseBracket p ^ 3)) := by
            rw [abs_mul]; gcongr
            rw [abs_of_nonneg (nrIBPDiv_nonneg hθ0 hθ1 p)]; exact hdiv
        _ = 7 * (TauCeti.PDE.japaneseBracket p ^ 8 * |H p|) *
              KineticTransport.invSpeedSq c := by rw [← hp85]; ring
        _ ≤ 7 * (R₀ ^ (s + 8) * η) * KineticTransport.invSpeedSq c :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG8 (by norm_num))
              (KineticTransport.invSpeedSq_nonneg c)
        _ ≤ 7 * (R₀ ^ (s + 9) * η) * KineticTransport.invSpeedSq c :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR_le hη_nn) (by norm_num))
              (KineticTransport.invSpeedSq_nonneg c)
        _ = 7 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c := by ring
    have hsum : TauCeti.PDE.japaneseBracket p ^ 5 *
        |h_θ (x - t • KineticTransport.interpVelocity c θ p) p| ≤
        9 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c := by
      calc TauCeti.PDE.japaneseBracket p ^ 5 *
            |h_θ (x - t • KineticTransport.interpVelocity c θ p) p|
          ≤ TauCeti.PDE.japaneseBracket p ^ 5 *
              (|D₂G (x - t • KineticTransport.interpVelocity c θ p) p (nrIBPVec c θ p)| +
                |H p * nrIBPDiv c θ p|) := by gcongr; exact abs_add_le _ _
        _ ≤ 2 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c +
              7 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c := by
            rw [mul_add]; exact add_le_add h1 h2
        _ = 9 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c := by ring
    rw [Real.norm_eq_abs]
    exact_mod_cast le_mul_rpow_neg_of_pow_le hsum
  have hh_int : Integrable
      (fun p : E3 ↦ h_θ (x - t • KineticTransport.interpVelocity c θ p) p) volume :=
    ((integrable_jb_neg_rpow_E3 (r := 5) (by norm_num)).const_mul
      (9 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c)).mono'
      hh_cont_p.aestronglyMeasurable (ae_of_all _ hh_slice_dom)
  have hK_eq_sub : (fun p : E3 ↦ t * D₁G (x - t • KineticTransport.interpVelocity c θ p) p
      (p - KineticTransport.relativisticVelocity c p)) = fun p ↦
      h_θ (x - t • KineticTransport.interpVelocity c θ p) p -
        ∑ i : Fin 3, fderiv ℝ (fun p' ↦ H p' * (nrIBPVec c θ p') i) p
          (EuclideanSpace.single i 1) := funext fun p ↦ by rw [hH_id p, hprod_sum p]
  rw [hK_eq_sub, integral_sub hh_int h_sum_int,
    integral_finsetSum Finset.univ fun i _ ↦ hFi_int i]
  simp_rw [hzero_i]
  simp [KineticTransport.interpFreeFlowIntegral_apply, h_θ]

private lemma rho_diff_IBP_identity {c : WithTop ℝ} {α η₀ s η : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη₀ : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) {E_c E_inf : ℝ → E3 → E3}
    (hEc : IsDecayingForceField α η₀ E_c) (hEinf : IsDecayingForceField α η₀ E_inf)
    {f₀ : E3 → E3 → ℝ} (hf₀ : IsSmallInitialData s η f₀) {t : ℝ} (ht : 0 < t) :
    let G : E3 × E3 → ℝ := fun q ↦ wavePullbackDist ⊤ E_inf f₀ t q.1 q.2
    let D₂G : E3 → E3 → (E3 →L[ℝ] ℝ) := fun y p ↦
      (fderiv ℝ G (y, p)).comp (ContinuousLinearMap.inr ℝ E3 E3)
    let h_θ : ℝ → E3 → E3 → ℝ := fun θ y p ↦
      D₂G y p (nrIBPVec c θ p) + G (y, p) * nrIBPDiv c θ p
    ∀ x : E3,
      momentumAverage (perturbedFlowDist c E_c f₀ t) x -
        momentumAverage (perturbedFlowDist ⊤ E_inf f₀ t) x =
        KineticTransport.interpFreeFlowIntegral c 1 t
          (fun y p ↦ wavePullbackDist c E_c f₀ t y p - wavePullbackDist ⊤ E_inf f₀ t y p)
          volume x +
          ∫ θ in (0 : ℝ)..1, KineticTransport.interpFreeFlowIntegral c θ t (h_θ θ) volume x := by
  intro G D₂G h_θ x
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hη_nn : 0 ≤ η := hf₀.nonneg
  have hEc_cb := hEc.isCompactBoundedForceField
  have hEinf_cb := hEinf.isCompactBoundedForceField
  set R₀ := 2 + 4 * α / (α - 1)
  have hR₀_pos : 0 < R₀ := by positivity
  obtain ⟨hG_cd, hD₁_eq, hD₁_cont, hD₂_cont, hG_bound, hD₁_bound, hD₂_bound⟩ :=
    wavePullback_inf_deriv_bounds hα hs hη₀ hsmall hEinf hf₀ ht.le
  let g_c : E3 → E3 → ℝ := wavePullbackDist c E_c f₀ t
  let g_inf : E3 → E3 → ℝ := wavePullbackDist ⊤ E_inf f₀ t
  let D₁G : E3 → E3 → (E3 →L[ℝ] ℝ) := fun y p ↦
    (fderiv ℝ G (y, p)).comp (ContinuousLinearMap.inl ℝ E3 E3)
  have hgc_int : Integrable (fun p : E3 ↦
      g_c (x - t • KineticTransport.relativisticVelocity c p) p) volume := by
    have hw : ∀ p : E3,
        ‖g_c (x - t • KineticTransport.relativisticVelocity c p) p‖ ≤
          R₀ ^ (s + 8) * η * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) := fun p ↦ by
      have h1 := (japaneseBracket_mul_wavePullback_le (s := s) (r := 8) hα hη₀ (by linarith)
        (by norm_num) hEc c ht.le (H := f₀)
        (fun u v ↦ by simpa [Real.rpow_natCast] using (hf₀.weighted_eight u v).1)
        (x - t • KineticTransport.relativisticVelocity c p) p).2
      rw [Real.norm_eq_abs] at h1 ⊢
      rw [max_eq_left hη_nn] at h1
      calc |g_c (x - t • KineticTransport.relativisticVelocity c p) p|
          ≤ R₀ ^ (s + 8) * η *
              TauCeti.PDE.japaneseBracket (x - t • KineticTransport.relativisticVelocity c p) ^
                (-s) * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) := by
            simpa only [R₀, g_c, wavePullbackDist_apply] using h1
        _ ≤ R₀ ^ (s + 8) * η * 1 * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos
                (TauCeti.PDE.one_le_japaneseBracket _) (by linarith)) (by positivity))
              (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) _)
        _ = _ := by ring
    exact ((integrable_jb_neg_rpow_E3 (r := 8) (by norm_num)).const_mul (R₀ ^ (s + 8) * η)).mono'
      (hf₀.contDiff.continuous.comp ((contDiff_finiteWaveOpInv hEc_cb c t).continuous.comp
        ((continuous_const.sub ((KineticTransport.contDiff_relativisticVelocity
          c).continuous.const_smul t)).prodMk continuous_id))).aestronglyMeasurable
      (ae_of_all _ hw)
  have hginf_v_int : Integrable (fun p : E3 ↦
      g_inf (x - t • KineticTransport.relativisticVelocity c p) p) volume := by
    have hw : ∀ p : E3,
        ‖g_inf (x - t • KineticTransport.relativisticVelocity c p) p‖ ≤
          R₀ ^ (s + 8) * η * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) := fun p ↦ by
      rw [Real.norm_eq_abs]
      have h1 := hG_bound (x - t • KineticTransport.relativisticVelocity c p) p
      have hp_pos := TauCeti.PDE.japaneseBracket_pos p
      have hy_ge : 1 ≤ TauCeti.PDE.japaneseBracket
          (x - t • KineticTransport.relativisticVelocity c p) ^ s :=
        Real.one_le_rpow (TauCeti.PDE.one_le_japaneseBracket _) (by linarith)
      have hle : TauCeti.PDE.japaneseBracket p ^ 8 *
          |g_inf (x - t • KineticTransport.relativisticVelocity c p) p| ≤ R₀ ^ (s + 8) * η :=
        (le_mul_of_one_le_left (mul_nonneg (pow_nonneg hp_pos.le 8) (abs_nonneg _)) hy_ge).trans
          (by simpa only [mul_assoc] using h1)
      exact_mod_cast le_mul_rpow_neg_of_pow_le hle
    exact ((integrable_jb_neg_rpow_E3 (r := 8) (by norm_num)).const_mul (R₀ ^ (s + 8) * η)).mono'
      (hG_cd.continuous.comp ((continuous_const.sub
        ((KineticTransport.contDiff_relativisticVelocity c).continuous.const_smul t)).prodMk
          continuous_id)).aestronglyMeasurable (ae_of_all _ hw)
  have hginf_top_int : Integrable (fun p : E3 ↦ g_inf (x - t • p) p) volume := by
    have hw : ∀ p : E3, ‖g_inf (x - t • p) p‖ ≤
        R₀ ^ (s + 8) * η * TauCeti.PDE.japaneseBracket p ^ (-8 : ℝ) := fun p ↦ by
      rw [Real.norm_eq_abs]
      have h1 := hG_bound (x - t • p) p
      have hp_pos := TauCeti.PDE.japaneseBracket_pos p
      have hy_ge : 1 ≤ TauCeti.PDE.japaneseBracket (x - t • p) ^ s :=
        Real.one_le_rpow (TauCeti.PDE.one_le_japaneseBracket _) (by linarith)
      have hle : TauCeti.PDE.japaneseBracket p ^ 8 * |g_inf (x - t • p) p| ≤ R₀ ^ (s + 8) * η :=
        (le_mul_of_one_le_left (mul_nonneg (pow_nonneg hp_pos.le 8) (abs_nonneg _)) hy_ge).trans
          (by simpa only [mul_assoc] using h1)
      exact_mod_cast le_mul_rpow_neg_of_pow_le hle
    exact ((integrable_jb_neg_rpow_E3 (r := 8) (by norm_num)).const_mul (R₀ ^ (s + 8) * η)).mono'
      (hG_cd.continuous.comp ((continuous_const.sub (continuous_id.const_smul t)).prodMk
        continuous_id)).aestronglyMeasurable (ae_of_all _ hw)
  have hA_eq : KineticTransport.interpFreeFlowIntegral c 1 t
      (fun y p ↦ g_c y p - g_inf y p) volume x =
      momentumAverage (perturbedFlowDist c E_c f₀ t) x -
        ∫ p : E3, g_inf (x - t • KineticTransport.relativisticVelocity c p) p := by
    rw [interpFreeFlowIntegral_one_eq, integral_sub hgc_int hginf_v_int,
      momentumAverage_perturbedFlowDist_eq, interpFreeFlowIntegral_one_eq]
  have hρinf_eq : momentumAverage (perturbedFlowDist ⊤ E_inf f₀ t) x =
      ∫ p : E3, g_inf (x - t • p) p := by
    rw [momentumAverage_perturbedFlowDist_eq, interpFreeFlowIntegral_one_eq]
    simp_rw [KineticTransport.relativisticVelocity_top]
    rfl
  let K_θ : ℝ → E3 → ℝ := fun θ p ↦ t * D₁G (x - t • KineticTransport.interpVelocity c θ p) p
    (p - KineticTransport.relativisticVelocity c p)
  have h_interp_cont : Continuous (fun q : ℝ × E3 ↦ KineticTransport.interpVelocity c q.1 q.2) := by
    simp_rw [KineticTransport.interpVelocity_def]
    exact (continuous_fst.smul ((KineticTransport.contDiff_relativisticVelocity c).continuous.comp
      continuous_snd)).add ((continuous_const.sub continuous_fst).smul continuous_snd)
  have hK_cont : Continuous (fun q : ℝ × E3 ↦ K_θ q.1 q.2) :=
    continuous_const.mul ((hD₁_cont.comp ((continuous_const.sub
      (h_interp_cont.const_smul t)).prodMk continuous_snd)).clm_apply
      (continuous_snd.sub ((KineticTransport.contDiff_relativisticVelocity c).continuous.comp
        continuous_snd)))
  have hK_dom : ∀ (θ : ℝ) (p : E3),
      ‖K_θ θ p‖ ≤ 4 * t * R₀ ^ (s + 9) * η * TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ) :=
    fun θ p ↦ by
      have hp_pos := TauCeti.PDE.japaneseBracket_pos p
      have hp1 := TauCeti.PDE.one_le_japaneseBracket p
      have hy1 : 1 ≤ TauCeti.PDE.japaneseBracket
          (x - t • KineticTransport.interpVelocity c θ p) ^ s :=
        Real.one_le_rpow (TauCeti.PDE.one_le_japaneseBracket _) (by linarith)
      have hD1_p : TauCeti.PDE.japaneseBracket p ^ 9 *
          ‖D₁G (x - t • KineticTransport.interpVelocity c θ p) p‖ ≤ 2 * R₀ ^ (s + 9) * η :=
        (le_mul_of_one_le_left (mul_nonneg (pow_nonneg hp_pos.le 9) (norm_nonneg _)) hy1).trans
          (by simpa only [mul_assoc] using hD₁_bound _ p)
      have hD1_le : ‖D₁G (x - t • KineticTransport.interpVelocity c θ p) p‖ ≤
          2 * R₀ ^ (s + 9) * η * TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) := by
        exact_mod_cast le_mul_rpow_neg_of_pow_le hD1_p
      have hpv : ‖p - KineticTransport.relativisticVelocity c p‖ ≤
          2 * TauCeti.PDE.japaneseBracket p := by
        have hv : ‖KineticTransport.relativisticVelocity c p‖ ≤ ‖p‖ := by
          rw [KineticTransport.relativisticVelocity_apply, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (KineticTransport.lorentzFactor_pos c p).le)]
          exact mul_le_of_le_one_left (norm_nonneg p)
            (inv_le_one_of_one_le₀ (KineticTransport.one_le_lorentzFactor c p))
        calc ‖p - KineticTransport.relativisticVelocity c p‖
            ≤ ‖p‖ + ‖KineticTransport.relativisticVelocity c p‖ := norm_sub_le _ _
          _ ≤ ‖p‖ + ‖p‖ := add_le_add le_rfl hv
          _ ≤ 2 * TauCeti.PDE.japaneseBracket p := by
            linarith [TauCeti.PDE.norm_le_japaneseBracket p]
      have hp91 : TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) * TauCeti.PDE.japaneseBracket p ≤
          TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (TauCeti.PDE.japaneseBracket p)]
        rw [← Real.rpow_add hp_pos]
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht]
      calc t * |D₁G (x - t • KineticTransport.interpVelocity c θ p) p
              (p - KineticTransport.relativisticVelocity c p)|
          ≤ t * (‖D₁G (x - t • KineticTransport.interpVelocity c θ p) p‖ *
              ‖p - KineticTransport.relativisticVelocity c p‖) :=
            mul_le_mul_of_nonneg_left ((D₁G _ _).le_opNorm _) ht.le
        _ ≤ t * ((2 * R₀ ^ (s + 9) * η * TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ)) *
              (2 * TauCeti.PDE.japaneseBracket p)) := by gcongr
        _ = 4 * t * R₀ ^ (s + 9) * η *
              (TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) * TauCeti.PDE.japaneseBracket p) := by
            ring
        _ ≤ 4 * t * R₀ ^ (s + 9) * η * TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ) := by gcongr
  have hftc_p : ∀ p : E3, g_inf (x - t • KineticTransport.relativisticVelocity c p) p -
      g_inf (x - t • p) p = ∫ θ in (0 : ℝ)..1, K_θ θ p := fun p ↦ by
    have hderiv : ∀ θ : ℝ, HasDerivAt
        (fun r : ℝ ↦ g_inf (x - t • KineticTransport.interpVelocity c r p) p) (K_θ θ p) θ :=
      fun θ ↦ by
        have hv : HasDerivAt (fun r : ℝ ↦ x - t • KineticTransport.interpVelocity c r p)
            (t • (p - KineticTransport.relativisticVelocity c p)) θ := by
          have hlin : (fun r : ℝ ↦ x - t • KineticTransport.interpVelocity c r p) =
              fun r ↦ (x - t • p) + r • (t • (p - KineticTransport.relativisticVelocity c p)) := by
            funext r; simp only [KineticTransport.interpVelocity_apply]; module
          rw [hlin]
          simpa using ((hasDerivAt_id θ).smul_const
            (t • (p - KineticTransport.relativisticVelocity c p))).const_add (x - t • p)
        have hG1_diff : DifferentiableAt ℝ (fun y' ↦ g_inf y' p)
            (x - t • KineticTransport.interpVelocity c θ p) :=
          ((hG_cd.differentiable one_ne_zero _).hasFDerivAt.comp
            (x - t • KineticTransport.interpVelocity c θ p)
            (hasFDerivAt_prodMk_left _ p)).differentiableAt
        have hG1 : HasFDerivAt (fun y' ↦ g_inf y' p)
            (D₁G (x - t • KineticTransport.interpVelocity c θ p) p)
            (x - t • KineticTransport.interpVelocity c θ p) := by
          have hD₁_eq' : fderiv ℝ (fun y' ↦ g_inf y' p)
              (x - t • KineticTransport.interpVelocity c θ p) =
              D₁G (x - t • KineticTransport.interpVelocity c θ p) p := hD₁_eq _ p
          rw [← hD₁_eq']; exact hG1_diff.hasFDerivAt
        refine (hG1.comp_hasDerivAt θ hv).congr_deriv ?_
        dsimp only [K_θ]; rw [map_smul, smul_eq_mul]
    have hint_θ : IntervalIntegrable (fun θ : ℝ ↦ K_θ θ p) volume 0 1 :=
      (hK_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
    have hsub := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
      hint_θ).symm
    simpa [KineticTransport.interpVelocity_one,
      KineticTransport.interpVelocity_zero_param] using hsub
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
  have hK_prod_int : Integrable (fun q : ℝ × E3 ↦ K_θ q.1 q.2) (μ₀.prod volume) := by
    have hp5 := integrable_jb_neg_rpow_E3 (r := 5) (by norm_num)
    exact ((integrable_const (4 * t * R₀ ^ (s + 9) * η)).mul_prod hp5).mono'
      hK_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ by
        simpa [mul_assoc] using hK_dom q.1 q.2)
  have hswap : ∫ p : E3, (∫ θ in (0 : ℝ)..1, K_θ θ p) =
      ∫ θ in (0 : ℝ)..1, ∫ p : E3, K_θ θ p := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact (integral_integral_swap hK_prod_int).symm
  calc momentumAverage (perturbedFlowDist c E_c f₀ t) x -
          momentumAverage (perturbedFlowDist ⊤ E_inf f₀ t) x
      = (momentumAverage (perturbedFlowDist c E_c f₀ t) x -
          ∫ p : E3, g_inf (x - t • KineticTransport.relativisticVelocity c p) p) +
          ((∫ p : E3, g_inf (x - t • KineticTransport.relativisticVelocity c p) p) -
            ∫ p : E3, g_inf (x - t • p) p) := by rw [hρinf_eq]; ring
    _ = KineticTransport.interpFreeFlowIntegral c 1 t (fun y p ↦ g_c y p - g_inf y p) volume x +
        ∫ p : E3, (g_inf (x - t • KineticTransport.relativisticVelocity c p) p -
          g_inf (x - t • p) p) := by
        rw [hA_eq, integral_sub hginf_v_int hginf_top_int]
    _ = KineticTransport.interpFreeFlowIntegral c 1 t (fun y p ↦ g_c y p - g_inf y p) volume x +
        ∫ θ in (0 : ℝ)..1, KineticTransport.interpFreeFlowIntegral c θ t (h_θ θ) volume x := by
        congr 1
        simp_rw [hftc_p]
        rw [hswap]
        exact intervalIntegral.integral_congr fun θ hθ ↦ by
          rw [uIcc_of_le zero_le_one] at hθ
          exact nr_ibp_slice_eq hc hα hs hη_nn hG_cd (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
            hD₁_cont hD₂_cont hG_bound hD₁_bound hD₂_bound t ht.le x hθ.1 hθ.2

private lemma nr_T2_L1_le {c : WithTop ℝ} {s : ℝ} (hs : 3 < s) (t : ℝ)
    {G : E3 × E3 → ℝ} (hG_cont : Continuous G)
    {D₂G : E3 → E3 → (E3 →L[ℝ] ℝ)} (hD₂_cont : Continuous (fun q : E3 × E3 ↦ D₂G q.1 q.2))
    {M_h : ℝ} (hM_h_nn : 0 ≤ M_h)
    (hh_bound : ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ 1 → ∀ y p : E3,
      TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
        |D₂G y p (nrIBPVec c θ p) + G (y, p) * nrIBPDiv c θ p| ≤ M_h)
    (hT₂_int : Integrable (fun x : E3 ↦ ∫ θ in (0 : ℝ)..1,
      KineticTransport.interpFreeFlowIntegral c θ t
        (fun y p ↦ D₂G y p (nrIBPVec c θ p) + G (y, p) * nrIBPDiv c θ p) volume x) volume) :
    ∫ x : E3, |∫ θ in (0 : ℝ)..1, KineticTransport.interpFreeFlowIntegral c θ t
        (fun y p ↦ D₂G y p (nrIBPVec c θ p) + G (y, p) * nrIBPDiv c θ p) volume x| ≤
      M_h * (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)) *
        (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)) := by
  let h_θ : ℝ → E3 → E3 → ℝ := fun θ y p ↦
    D₂G y p (nrIBPVec c θ p) + G (y, p) * nrIBPDiv c θ p
  let T₂ : E3 → ℝ := fun x ↦
    ∫ θ in (0 : ℝ)..1, KineticTransport.interpFreeFlowIntegral c θ t (h_θ θ) volume x
  let I_s : ℝ := ∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)
  let J_5 : ℝ := ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)
  have hI_int : Integrable (fun y : E3 ↦ TauCeti.PDE.japaneseBracket y ^ (-s)) volume :=
    integrable_jb_neg_rpow_E3 hs
  have hJ_int : Integrable (fun p : E3 ↦ TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)) volume :=
    integrable_jb_neg_rpow_E3 (r := 5) (by norm_num)
  have hI_nn : 0 ≤ I_s :=
    integral_nonneg fun y ↦ Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos y).le _
  have hJ_nn : 0 ≤ J_5 :=
    integral_nonneg fun p ↦ Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos p).le _
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
  have hμ₀_univ : μ₀ Set.univ = 1 := by simp [μ₀]
  have h_interp_cont : Continuous (fun q : ℝ × E3 ↦ KineticTransport.interpVelocity c q.1 q.2) := by
    simp_rw [KineticTransport.interpVelocity_def]
    exact (continuous_fst.smul ((KineticTransport.contDiff_relativisticVelocity c).continuous.comp
      continuous_snd)).add ((continuous_const.sub continuous_fst).smul continuous_snd)
  have h_prod_cont : ContinuousOn (fun q : E3 × (ℝ × E3) ↦
      h_θ q.2.1 (q.1 - t • KineticTransport.interpVelocity c q.2.1 q.2.2) q.2.2)
      ((Set.univ : Set E3) ×ˢ (Set.Ioc (0 : ℝ) 1 ×ˢ (Set.univ : Set E3))) := by
    have harg_c : Continuous (fun q : E3 × (ℝ × E3) ↦
        (q.1 - t • KineticTransport.interpVelocity c q.2.1 q.2.2, q.2.2)) :=
      (continuous_fst.sub ((h_interp_cont.comp continuous_snd).const_smul t)).prodMk
        (continuous_snd.comp continuous_snd)
    have hsub_icc : Set.MapsTo (Prod.snd : E3 × (ℝ × E3) → ℝ × E3)
        ((Set.univ : Set E3) ×ˢ (Set.Ioc (0 : ℝ) 1 ×ˢ (Set.univ : Set E3)))
        (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set E3)) := fun q hq ↦
      ⟨Set.Ioc_subset_Icc_self hq.2.1, trivial⟩
    exact ((hD₂_cont.comp harg_c).continuousOn.clm_apply
      ((continuousOn_nrIBPVec_prod c).comp continuousOn_snd hsub_icc)).add
      ((hG_cont.comp harg_c).continuousOn.mul
        ((continuousOn_nrIBPDiv_prod c).comp continuousOn_snd hsub_icc))
  have hS_meas : MeasurableSet
      ((Set.univ : Set E3) ×ˢ (Set.Ioc (0 : ℝ) 1 ×ˢ (Set.univ : Set E3))) :=
    MeasurableSet.univ.prod (measurableSet_Ioc.prod MeasurableSet.univ)
  have hμ_prod : μ₀.prod (volume : Measure E3) =
      ((volume : Measure ℝ).prod (volume : Measure E3)).restrict
        (Set.Ioc (0 : ℝ) 1 ×ˢ (Set.univ : Set E3)) := by
    dsimp only [μ₀]
    conv_lhs => rhs; rw [← Measure.restrict_univ (μ := (volume : Measure E3))]
    exact Measure.prod_restrict _ _
  have hμ_prod3 : (volume : Measure E3).prod (μ₀.prod (volume : Measure E3)) =
      ((volume : Measure E3).prod ((volume : Measure ℝ).prod (volume : Measure E3))).restrict
        ((Set.univ : Set E3) ×ˢ (Set.Ioc (0 : ℝ) 1 ×ˢ (Set.univ : Set E3))) := by
    rw [hμ_prod]
    conv_lhs => lhs; rw [← Measure.restrict_univ (μ := (volume : Measure E3))]
    exact Measure.prod_restrict _ _
  have hΦ_meas : AEMeasurable (fun q : E3 × (ℝ × E3) ↦
      ‖h_θ q.2.1 (q.1 - t • KineticTransport.interpVelocity c q.2.1 q.2.2) q.2.2‖ₑ)
      (volume.prod (μ₀.prod volume)) := by
    rw [hμ_prod3]
    exact h_prod_cont.eNorm.aemeasurable hS_meas
  have h_enorm : ENNReal.ofReal (∫ x : E3, |T₂ x|) ≤ ENNReal.ofReal (M_h * I_s * J_5) := by
    have h_lhs : ENNReal.ofReal (∫ x : E3, |T₂ x|) = ∫⁻ x : E3, ‖T₂ x‖ₑ := by
      simpa only [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_eNorm hT₂_int
    rw [h_lhs]
    have h_pt : ∀ x : E3, ‖T₂ x‖ₑ ≤ ∫⁻ r : ℝ × E3,
        ‖h_θ r.1 (x - t • KineticTransport.interpVelocity c r.1 r.2) r.2‖ₑ
        ∂(μ₀.prod volume) := fun x ↦ by
      have h_eq : T₂ x =
          ∫ θ : ℝ, KineticTransport.interpFreeFlowIntegral c θ t (h_θ θ) volume x ∂μ₀ := by
        dsimp only [T₂]; exact intervalIntegral.integral_of_le zero_le_one
      have h_slice_c : ContinuousOn (fun r : ℝ × E3 ↦
          h_θ r.1 (x - t • KineticTransport.interpVelocity c r.1 r.2) r.2)
          (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) :=
        h_prod_cont.comp (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨trivial, hr⟩
      have h_slice_meas : AEMeasurable (fun r : ℝ × E3 ↦
          ‖h_θ r.1 (x - t • KineticTransport.interpVelocity c r.1 r.2) r.2‖ₑ)
          (μ₀.prod volume) := by
        rw [hμ_prod]
        exact h_slice_c.eNorm.aemeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
      calc ‖T₂ x‖ₑ
          ≤ ∫⁻ θ : ℝ, ‖KineticTransport.interpFreeFlowIntegral c θ t (h_θ θ) volume x‖ₑ ∂μ₀ := by
            rw [h_eq]; exact eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ θ : ℝ, ∫⁻ p : E3,
              ‖h_θ θ (x - t • KineticTransport.interpVelocity c θ p) p‖ₑ ∂volume ∂μ₀ := by
            refine lintegral_mono fun θ ↦ ?_
            rw [KineticTransport.interpFreeFlowIntegral_apply]
            exact eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ r : ℝ × E3,
              ‖h_θ r.1 (x - t • KineticTransport.interpVelocity c r.1 r.2) r.2‖ₑ
              ∂(μ₀.prod volume) := by
            rw [← lintegral_prod _ h_slice_meas]
    calc ∫⁻ x : E3, ‖T₂ x‖ₑ
        ≤ ∫⁻ x : E3, ∫⁻ r : ℝ × E3,
            ‖h_θ r.1 (x - t • KineticTransport.interpVelocity c r.1 r.2) r.2‖ₑ
            ∂(μ₀.prod volume) := lintegral_mono h_pt
      _ = ∫⁻ r : ℝ × E3, ∫⁻ x : E3,
            ‖h_θ r.1 (x - t • KineticTransport.interpVelocity c r.1 r.2) r.2‖ₑ
            ∂volume ∂(μ₀.prod volume) :=
          lintegral_lintegral_swap hΦ_meas
      _ ≤ ∫⁻ r : ℝ × E3, ENNReal.ofReal (M_h * I_s) *
            ENNReal.ofReal (TauCeti.PDE.japaneseBracket r.2 ^ (-5 : ℝ))
            ∂(μ₀.prod volume) := by
          refine lintegral_mono_ae ?_
          have h_ae_mem : ∀ᵐ r : ℝ × E3 ∂(μ₀.prod volume),
              r ∈ Set.Ioc (0 : ℝ) 1 ×ˢ (Set.univ : Set E3) := by
            rw [hμ_prod]
            exact ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)
          refine h_ae_mem.mono fun r hr ↦ ?_
          have hmp_sub := (measurePreserving_sub_right (volume : Measure E3)
            (t • KineticTransport.interpVelocity c r.1 r.2)).lintegral_comp_emb
            (Homeomorph.subRight (t • KineticTransport.interpVelocity c r.1 r.2)
              ).measurableEmbedding (fun y : E3 ↦ ‖h_θ r.1 y r.2‖ₑ)
          change ∫⁻ x : E3, ‖h_θ r.1 (x - t • KineticTransport.interpVelocity c r.1 r.2) r.2‖ₑ =
            ∫⁻ y : E3, ‖h_θ r.1 y r.2‖ₑ at hmp_sub
          rw [hmp_sub]
          have hp_pos := TauCeti.PDE.japaneseBracket_pos r.2
          have hy_bound : ∀ y : E3, ‖h_θ r.1 y r.2‖ₑ ≤
              ENNReal.ofReal (M_h * TauCeti.PDE.japaneseBracket r.2 ^ (-5 : ℝ)) *
                ENNReal.ofReal (TauCeti.PDE.japaneseBracket y ^ (-s)) := fun y ↦ by
            have hy_pos := TauCeti.PDE.japaneseBracket_pos y
            have hh_pt : |h_θ r.1 y r.2| ≤
                M_h * TauCeti.PDE.japaneseBracket r.2 ^ (-5 : ℝ) *
                  TauCeti.PDE.japaneseBracket y ^ (-s) := by
              have h1 := hh_bound hr.1.1.le hr.1.2 y r.2
              have hys := Real.rpow_pos_of_pos hy_pos s
              have hp5 := pow_pos hp_pos 5
              rw [Real.rpow_neg hy_pos.le, Real.rpow_neg hp_pos.le,
                show (5 : ℝ) = (5 : ℕ) from rfl, Real.rpow_natCast]
              calc |h_θ r.1 y r.2|
                  = (TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket r.2 ^ 5 *
                      |h_θ r.1 y r.2|) * (TauCeti.PDE.japaneseBracket r.2 ^ 5)⁻¹ *
                      (TauCeti.PDE.japaneseBracket y ^ s)⁻¹ := by
                    field_simp [hys.ne', hp5.ne']
                _ ≤ M_h * (TauCeti.PDE.japaneseBracket r.2 ^ 5)⁻¹ *
                      (TauCeti.PDE.japaneseBracket y ^ s)⁻¹ := by gcongr
            rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal hh_pt
          have hI_eq : ∫⁻ y : E3, ENNReal.ofReal (TauCeti.PDE.japaneseBracket y ^ (-s)) =
              ENNReal.ofReal I_s :=
            (ofReal_integral_eq_lintegral_ofReal hI_int (ae_of_all _ fun y ↦
              Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos y).le _)).symm
          calc ∫⁻ y : E3, ‖h_θ r.1 y r.2‖ₑ
              ≤ ∫⁻ y : E3,
                  ENNReal.ofReal (M_h * TauCeti.PDE.japaneseBracket r.2 ^ (-5 : ℝ)) *
                    ENNReal.ofReal (TauCeti.PDE.japaneseBracket y ^ (-s)) :=
                lintegral_mono hy_bound
            _ = ENNReal.ofReal (M_h * TauCeti.PDE.japaneseBracket r.2 ^ (-5 : ℝ)) *
                  ENNReal.ofReal I_s := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hI_eq]
            _ = ENNReal.ofReal (M_h * I_s) *
                  ENNReal.ofReal (TauCeti.PDE.japaneseBracket r.2 ^ (-5 : ℝ)) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                  mul_right_comm]
      _ = ENNReal.ofReal (M_h * I_s * J_5) := by
          have hmeas_p : Measurable
              (fun p : E3 ↦ ENNReal.ofReal (TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))) :=
            ENNReal.continuous_ofReal.comp
              (TauCeti.PDE.contDiff_japaneseBracket.continuous.rpow_const fun p ↦
                Or.inl (TauCeti.PDE.japaneseBracket_pos p).ne') |>.measurable
          have hmeas_rhs : Measurable (fun r : ℝ × E3 ↦ ENNReal.ofReal (M_h * I_s) *
              ENNReal.ofReal (TauCeti.PDE.japaneseBracket r.2 ^ (-5 : ℝ))) :=
            (hmeas_p.comp continuous_snd.measurable).const_mul _
          have hJ_eq : ∫⁻ p : E3, ENNReal.ofReal (TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)) =
              ENNReal.ofReal J_5 :=
            (ofReal_integral_eq_lintegral_ofReal hJ_int (ae_of_all _ fun p ↦
              Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos p).le _)).symm
          have h_inner : ∀ θ : ℝ,
              ∫⁻ p : E3, ENNReal.ofReal (M_h * I_s) *
                ENNReal.ofReal (TauCeti.PDE.japaneseBracket (θ, p).2 ^ (-5 : ℝ)) =
              ENNReal.ofReal (M_h * I_s) * ENNReal.ofReal J_5 := fun _ ↦ by
            change (∫⁻ p : E3, ENNReal.ofReal (M_h * I_s) *
              ENNReal.ofReal (TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))) = _
            rw [lintegral_const_mul _ hmeas_p, hJ_eq]
          rw [lintegral_prod _ hmeas_rhs.aemeasurable, lintegral_congr h_inner, lintegral_const,
            hμ₀_univ, mul_one, ← ENNReal.ofReal_mul (mul_nonneg hM_h_nn hI_nn)]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_enorm

private lemma rho_diff_IBP_decomposition {c : WithTop ℝ} {α η₀ s η : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη₀ : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) {E_c E_inf : ℝ → E3 → E3}
    (hEc : IsDecayingForceField α η₀ E_c) (hEinf : IsDecayingForceField α η₀ E_inf)
    {f₀ : E3 → E3 → ℝ} (hf₀ : IsSmallInitialData s η f₀) {t : ℝ} (ht : 0 < t) :
    let R₀ := 2 + 4 * α / (α - 1)
    let C₁ := 9 * R₀ ^ (s + 9) * (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)) *
      (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)) +
      wavePullbackDiffL1Const α * (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)) *
        (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))
    let C₂ := 8 * max (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))
        (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)) *
      (9 * R₀ ^ (s + 9) + 2 * (1 + α * (4 / (α - 1) + 1 / α)) ^ (s + 12))
    let Δρ : E3 → ℝ := fun x ↦
      momentumAverage (perturbedFlowDist c E_c f₀ t) x -
        momentumAverage (perturbedFlowDist ⊤ E_inf f₀ t) x
    Integrable Δρ volume ∧
      ∫ x : E3, |Δρ x| ≤ C₁ * η * (KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf t) ∧
      ∀ x : E3, |Δρ x| ≤ C₂ * (1 + t)⁻¹ ^ 3 * η *
        (KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf t) := by
  intro R₀ C₁ C₂ Δρ
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hη_nn : 0 ≤ η := hf₀.nonneg
  have hEc_cb := hEc.isCompactBoundedForceField
  have hEinf_cb := hEinf.isCompactBoundedForceField
  have hR₀_pos : 0 < R₀ := by positivity
  have hR₀_ge1 : 1 ≤ R₀ := by
    have : 0 ≤ 4 * α / (α - 1) := by positivity
    dsimp [R₀]; linarith
  have hf₀_int : Integrable (Function.uncurry f₀) volume :=
    (integral_le_jb_prod_five hs hf₀.contDiff.continuous.aestronglyMeasurable fun q ↦ by
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
      exact (hf₀.abs_le q.1 q.2).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket q.2)
          (by norm_num : (-8 : ℝ) ≤ -5))
        (mul_nonneg hη_nn (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.1) _))).trans_eq
          (by ring))).1
  have hρc_int := integrable_momentumAverage_perturbedFlowDist hEc_cb c hf₀_int t
  have hρinf_int := integrable_momentumAverage_perturbedFlowDist hEinf_cb ⊤ hf₀_int t
  refine ⟨hρc_int.sub hρinf_int, ?_⟩
  obtain ⟨hG_cd, _, _, hD₂_cont, hG_bound, _, hD₂_bound⟩ :=
    wavePullback_inf_deriv_bounds hα hs hη₀ hsmall hEinf hf₀ ht.le
  let g_c : E3 → E3 → ℝ := wavePullbackDist c E_c f₀ t
  let g_inf : E3 → E3 → ℝ := wavePullbackDist ⊤ E_inf f₀ t
  let G : E3 × E3 → ℝ := fun q ↦ g_inf q.1 q.2
  let D₂G : E3 → E3 → (E3 →L[ℝ] ℝ) := fun y p ↦
    (fderiv ℝ G (y, p)).comp (ContinuousLinearMap.inr ℝ E3 E3)
  let h_θ : ℝ → E3 → E3 → ℝ := fun θ y p ↦
    D₂G y p (nrIBPVec c θ p) + g_inf y p * nrIBPDiv c θ p
  have hh_bound : ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ 1 → ∀ y p : E3,
      TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 * |h_θ θ y p| ≤
        9 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c := fun {θ} hθ0 hθ1 y p ↦ by
    have hy_nn := (TauCeti.PDE.japaneseBracket_pos y).le
    have hp_pos := TauCeti.PDE.japaneseBracket_pos p
    have hvec := (norm_nrIBPVec_le hc hθ1 p).2
    have hdiv := (nrIBPDiv_le hc hθ1 p).2
    have h1 : TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
        |D₂G y p (nrIBPVec c θ p)| ≤ 2 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c := by
      have hp95 : TauCeti.PDE.japaneseBracket p ^ 5 * TauCeti.PDE.japaneseBracket p ^ 4 =
          TauCeti.PDE.japaneseBracket p ^ 9 := by ring
      calc TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
            |D₂G y p (nrIBPVec c θ p)|
          ≤ TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
              (‖D₂G y p‖ * (KineticTransport.invSpeedSq c *
                TauCeti.PDE.japaneseBracket p ^ 4)) := by
            gcongr
            exact ((D₂G y p).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left hvec (norm_nonneg _))
        _ = (TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 9 * ‖D₂G y p‖) *
              KineticTransport.invSpeedSq c := by rw [← hp95]; ring
        _ ≤ (2 * R₀ ^ (s + 9) * η) * KineticTransport.invSpeedSq c :=
            mul_le_mul_of_nonneg_right (hD₂_bound y p) (KineticTransport.invSpeedSq_nonneg c)
        _ = 2 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c := by ring
    have h2 : TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
        |g_inf y p * nrIBPDiv c θ p| ≤ 7 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c := by
      have hp85 : TauCeti.PDE.japaneseBracket p ^ 5 * TauCeti.PDE.japaneseBracket p ^ 3 =
          TauCeti.PDE.japaneseBracket p ^ 8 := by ring
      have hR_le : R₀ ^ (s + 8) ≤ R₀ ^ (s + 9) :=
        Real.rpow_le_rpow_of_exponent_le hR₀_ge1 (by linarith)
      calc TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
            |g_inf y p * nrIBPDiv c θ p|
          ≤ TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
              (|g_inf y p| * (7 * KineticTransport.invSpeedSq c *
                TauCeti.PDE.japaneseBracket p ^ 3)) := by
            rw [abs_mul]; gcongr
            rw [abs_of_nonneg (nrIBPDiv_nonneg hθ0 hθ1 p)]
            exact hdiv
        _ = 7 * (TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 8 *
              |g_inf y p|) * KineticTransport.invSpeedSq c := by rw [← hp85]; ring
        _ ≤ 7 * (R₀ ^ (s + 8) * η) * KineticTransport.invSpeedSq c :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hG_bound y p) (by norm_num))
              (KineticTransport.invSpeedSq_nonneg c)
        _ ≤ 7 * (R₀ ^ (s + 9) * η) * KineticTransport.invSpeedSq c :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR_le hη_nn) (by norm_num))
              (KineticTransport.invSpeedSq_nonneg c)
        _ = 7 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c := by ring
    calc TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 * |h_θ θ y p|
        ≤ TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
            (|D₂G y p (nrIBPVec c θ p)| + |g_inf y p * nrIBPDiv c θ p|) := by
          gcongr; exact abs_add_le _ _
      _ = TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
            |D₂G y p (nrIBPVec c θ p)| +
          TauCeti.PDE.japaneseBracket y ^ s * TauCeti.PDE.japaneseBracket p ^ 5 *
            |g_inf y p * nrIBPDiv c θ p| := by ring
      _ ≤ 2 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c +
            7 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c := add_le_add h1 h2
      _ = 9 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c := by ring
  have hIBP_eq := rho_diff_IBP_identity hc hα hs hη₀ hsmall hEc hEinf hf₀ ht
  have hf₀_grad_dom : ∀ q : E3 × E3,
      TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖ ≤
        η * (TauCeti.PDE.japaneseBracket q.1 ^ (-s) *
          TauCeti.PDE.japaneseBracket q.2 ^ (-5 : ℝ)) := fun q ↦ by
    have hq2 := TauCeti.PDE.japaneseBracket_pos q.2
    have hp1 := TauCeti.PDE.one_le_japaneseBracket q.2
    have hp39 : TauCeti.PDE.japaneseBracket q.2 ^ 3 *
        TauCeti.PDE.japaneseBracket q.2 ^ (-9 : ℝ) ≤
        TauCeti.PDE.japaneseBracket q.2 ^ (-5 : ℝ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_add hq2]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
    have hjb1_nn := Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.1) (-s)
    calc TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖
        ≤ TauCeti.PDE.japaneseBracket q.2 ^ 3 * (η * TauCeti.PDE.japaneseBracket q.1 ^ (-s) *
            TauCeti.PDE.japaneseBracket q.2 ^ (-9 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hf₀.norm_fderiv_le q.1 q.2) (pow_nonneg hq2.le 3)
      _ = η * TauCeti.PDE.japaneseBracket q.1 ^ (-s) *
            (TauCeti.PDE.japaneseBracket q.2 ^ 3 * TauCeti.PDE.japaneseBracket q.2 ^ (-9 : ℝ)) := by
          ring
      _ ≤ η * TauCeti.PDE.japaneseBracket q.1 ^ (-s) *
            TauCeti.PDE.japaneseBracket q.2 ^ (-5 : ℝ) :=
          mul_le_mul_of_nonneg_left hp39 (mul_nonneg hη_nn hjb1_nn)
      _ = η * (TauCeti.PDE.japaneseBracket q.1 ^ (-s) *
            TauCeti.PDE.japaneseBracket q.2 ^ (-5 : ℝ)) := by ring
  have hprod_jb_int : Integrable (fun q : E3 × E3 ↦
      TauCeti.PDE.japaneseBracket q.1 ^ (-s) * TauCeti.PDE.japaneseBracket q.2 ^ (-5 : ℝ))
      volume := by
    rw [Measure.volume_eq_prod]
    exact (integrable_jb_neg_rpow_E3 hs).mul_prod (integrable_jb_neg_rpow_E3 (r := 5) (by norm_num))
  have hf₀_grad : Integrable (fun q : E3 × E3 ↦
      TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖) volume := by
    refine (hprod_jb_int.const_mul η).mono' ?_ (ae_of_all _ fun q ↦ ?_)
    · exact (((TauCeti.PDE.contDiff_japaneseBracket.continuous.comp continuous_snd).pow 3).mul
        (hf₀.contDiff.continuous_fderiv one_ne_zero).norm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg
        (TauCeti.PDE.japaneseBracket_nonneg _) 3) (norm_nonneg _))]
      exact hf₀_grad_dom q
  have hf₀_grad_le : ∫ q : E3 × E3,
      TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖ ≤
        η * (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)) *
          (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)) := by
    have hprod_eq : ∫ q : E3 × E3,
        TauCeti.PDE.japaneseBracket q.1 ^ (-s) * TauCeti.PDE.japaneseBracket q.2 ^ (-5 : ℝ) =
        (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)) *
          (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod_mul (μ := (volume : Measure E3)) (ν := (volume : Measure E3))
        (fun y : E3 ↦ TauCeti.PDE.japaneseBracket y ^ (-s))
        (fun p : E3 ↦ TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))
    calc ∫ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 3 *
          ‖fderiv ℝ (Function.uncurry f₀) q‖
        ≤ ∫ q : E3 × E3, η * (TauCeti.PDE.japaneseBracket q.1 ^ (-s) *
            TauCeti.PDE.japaneseBracket q.2 ^ (-5 : ℝ)) :=
          integral_mono hf₀_grad (hprod_jb_int.const_mul η) hf₀_grad_dom
      _ = η * ((∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)) *
            (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))) := by
          rw [integral_const_mul, hprod_eq]
      _ = _ := by ring
  obtain ⟨hg_sub_int, hg_sub_L1⟩ := integral_abs_wavePullbackDist_sub_le hc hα hη₀ hsmall hEc hEinf
    hf₀.contDiff hf₀_grad ht.le
  have hg_sub_c_int : Integrable (Function.uncurry fun y p : E3 ↦ g_c y p - g_inf y p) volume :=
    hg_sub_int.mono'
      ((hf₀.contDiff.continuous.comp (contDiff_finiteWaveOpInv hEc_cb c t).continuous).sub
        hG_cd.continuous).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by rw [Function.uncurry_apply_pair, Real.norm_eq_abs])
  let T₁ : E3 → ℝ :=
    KineticTransport.interpFreeFlowIntegral c 1 t (fun y p ↦ g_c y p - g_inf y p) volume
  let T₂ : E3 → ℝ := fun x ↦
    ∫ θ in (0 : ℝ)..1, KineticTransport.interpFreeFlowIntegral c θ t (h_θ θ) volume x
  have hT₁_int : Integrable T₁ volume :=
    KineticTransport.integrable_interpFreeFlowIntegral_volume c 1 t hg_sub_c_int
  have hT₂_int : Integrable T₂ volume := by
    have hT₂_eq : T₂ = fun x ↦ Δρ x - T₁ x := funext fun x ↦ by
      have hx := hIBP_eq x
      dsimp only at hx
      dsimp only [T₁, T₂, Δρ]
      linarith
    rw [hT₂_eq]
    exact (hρc_int.sub hρinf_int).sub hT₁_int
  have hT₁_L1 : ∫ x : E3, |T₁ x| ≤
      wavePullbackDiffL1Const α * (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)) *
        (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)) * η *
        nrWaveOpDiff c E_c E_inf t := by
    have hL1 := (KineticTransport.integral_norm_interpFreeFlowIntegral_volume_le c 1 t
      hg_sub_c_int).trans hg_sub_L1
    have hmul := hL1.trans (mul_le_mul_of_nonneg_left hf₀_grad_le
      (mul_nonneg (wavePullbackDiffL1Const_pos hα).le (nrWaveOpDiff_nonneg c E_c E_inf t)))
    simpa only [Real.norm_eq_abs, T₁] using hmul.trans_eq (by ring)
  have hT₁_Linf : ∀ x : E3, |T₁ x| ≤
      8 * max (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))
          (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)) *
        (1 + t)⁻¹ ^ 3 *
        (2 * (1 + α * (4 / (α - 1) + 1 / α)) ^ (s + 12) * η * nrWaveOpDiff c E_c E_inf t) :=
    fun x ↦ by
      have hM : 0 ≤ 2 * (1 + α * (4 / (α - 1) + 1 / α)) ^ (s + 12) * η *
          nrWaveOpDiff c E_c E_inf t :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity)) hη_nn)
          (nrWaveOpDiff_nonneg c E_c E_inf t)
      simpa only [T₁, Real.norm_eq_abs] using
        KineticTransport.norm_interpFreeFlowIntegral_three_le hc
          zero_le_one le_rfl hs ht.le hM (fun y p ↦ g_c y p - g_inf y p)
          (fun y p ↦ by
            simpa only [Real.norm_eq_abs] using
              weighted_abs_wavePullbackDist_sub_le hα (by linarith : 0 ≤ s) hη₀ hsmall hEc hEinf
                hf₀ ht.le y p) x
  let I_s : ℝ := ∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)
  let J_5 : ℝ := ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)
  have hI_nn : 0 ≤ I_s :=
    integral_nonneg fun y ↦ Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos y).le _
  have hJ_nn : 0 ≤ J_5 :=
    integral_nonneg fun p ↦ Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos p).le _
  let M_h : ℝ := 9 * R₀ ^ (s + 9) * η * KineticTransport.invSpeedSq c
  have hM_h_nn : 0 ≤ M_h :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hη_nn)
      (KineticTransport.invSpeedSq_nonneg c)
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
  have hμ₀_univ : μ₀ Set.univ = 1 := by simp [μ₀]
  have hT₂_Linf : ∀ x : E3, |T₂ x| ≤ 8 * max J_5 I_s * (1 + t)⁻¹ ^ 3 * M_h := fun x ↦ by
    let B₂ : ℝ := 8 * max J_5 I_s * (1 + t)⁻¹ ^ 3 * M_h
    have hB₂_nn : 0 ≤ B₂ := by
      have hmax : 0 ≤ max J_5 I_s := hJ_nn.trans (le_max_left _ _)
      positivity
    have h_enorm : ‖T₂ x‖ₑ ≤ ENNReal.ofReal B₂ := by
      have h_eq : T₂ x =
          ∫ θ : ℝ, KineticTransport.interpFreeFlowIntegral c θ t (h_θ θ) volume x ∂μ₀ := by
        dsimp only [T₂]; exact intervalIntegral.integral_of_le zero_le_one
      rw [h_eq]
      calc ‖∫ θ : ℝ, KineticTransport.interpFreeFlowIntegral c θ t (h_θ θ) volume x ∂μ₀‖ₑ
          ≤ ∫⁻ θ : ℝ, ‖KineticTransport.interpFreeFlowIntegral c θ t (h_θ θ) volume x‖ₑ ∂μ₀ :=
            eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal B₂ ∂μ₀ := by
            refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
              (ae_of_all _ fun θ hθ ↦ ?_))
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (KineticTransport.norm_interpFreeFlowIntegral_three_le
              hc hθ.1.le hθ.2 hs ht.le hM_h_nn (h_θ θ) (hh_bound hθ.1.le hθ.2) x)
        _ = ENNReal.ofReal B₂ := by simp [hμ₀_univ]
    rw [← ofReal_norm, Real.norm_eq_abs] at h_enorm
    exact (ENNReal.ofReal_le_ofReal_iff hB₂_nn).mp h_enorm
  have hT₂_L1 : ∫ x : E3, |T₂ x| ≤ M_h * I_s * J_5 :=
    nr_T2_L1_le hs t hG_cd.continuous hD₂_cont hM_h_nn hh_bound hT₂_int
  have hinv_nn := KineticTransport.invSpeedSq_nonneg c
  have hW_nn := nrWaveOpDiff_nonneg c E_c E_inf t
  have hWL1_nn := (wavePullbackDiffL1Const_pos hα).le
  have hmax_nn : 0 ≤ max J_5 I_s := hJ_nn.trans (le_max_left _ _)
  refine ⟨?_, ?_⟩
  · have hsum_int : Integrable (fun x : E3 ↦ |T₁ x| + |T₂ x|) volume :=
      hT₁_int.abs.add hT₂_int.abs
    have hpt_abs : ∀ x : E3, |Δρ x| ≤ |T₁ x| + |T₂ x| := fun x ↦ by
      have hx := hIBP_eq x
      dsimp only at hx
      dsimp only [Δρ, T₁, T₂]
      rw [hx]
      exact abs_add_le _ _
    calc ∫ x : E3, |Δρ x|
        ≤ ∫ x : E3, (|T₁ x| + |T₂ x|) :=
          integral_mono (hρc_int.sub hρinf_int).abs hsum_int hpt_abs
      _ = (∫ x : E3, |T₁ x|) + ∫ x : E3, |T₂ x| := integral_add hT₁_int.abs hT₂_int.abs
      _ ≤ wavePullbackDiffL1Const α * I_s * J_5 * η * nrWaveOpDiff c E_c E_inf t +
            M_h * I_s * J_5 := add_le_add hT₁_L1 hT₂_L1
      _ ≤ C₁ * η * (KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf t) := by
          have hc1 : 0 ≤ 9 * R₀ ^ (s + 9) * I_s * J_5 := by positivity
          have hc2 : 0 ≤ wavePullbackDiffL1Const α * I_s * J_5 := by positivity
          have hle1 : wavePullbackDiffL1Const α * I_s * J_5 * η * nrWaveOpDiff c E_c E_inf t ≤
              (wavePullbackDiffL1Const α * I_s * J_5 * η) *
                (KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf t) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hinv_nn) (mul_nonneg hc2 hη_nn)
          have hle2 : M_h * I_s * J_5 ≤
              (9 * R₀ ^ (s + 9) * I_s * J_5 * η) *
                (KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf t) := by
            rw [show M_h * I_s * J_5 =
              (9 * R₀ ^ (s + 9) * I_s * J_5 * η) * KineticTransport.invSpeedSq c by
                dsimp only [M_h]; ring]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hW_nn) (mul_nonneg hc1 hη_nn)
          exact (add_le_add hle1 hle2).trans_eq (by dsimp only [C₁, I_s, J_5]; ring)
  · intro x
    calc |Δρ x|
        ≤ |T₁ x| + |T₂ x| := by
          have hx := hIBP_eq x
          dsimp only at hx
          dsimp only [Δρ, T₁, T₂]
          rw [hx]
          exact abs_add_le _ _
      _ ≤ 8 * max J_5 I_s * (1 + t)⁻¹ ^ 3 *
            (2 * (1 + α * (4 / (α - 1) + 1 / α)) ^ (s + 12) * η * nrWaveOpDiff c E_c E_inf t) +
            8 * max J_5 I_s * (1 + t)⁻¹ ^ 3 * M_h := add_le_add (hT₁_Linf x) (hT₂_Linf x)
      _ ≤ C₂ * (1 + t)⁻¹ ^ 3 * η *
            (KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf t) := by
          have hp1 : 0 ≤ 9 * R₀ ^ (s + 9) := by positivity
          have hp2 : 0 ≤ 2 * (1 + α * (4 / (α - 1) + 1 / α)) ^ (s + 12) := by positivity
          have hk : 0 ≤ 8 * max J_5 I_s * (1 + t)⁻¹ ^ 3 * η := by positivity
          have hd : nrWaveOpDiff c E_c E_inf t ≤
              KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf t :=
            le_add_of_nonneg_left hinv_nn
          have ha : KineticTransport.invSpeedSq c ≤
              KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf t :=
            le_add_of_nonneg_right hW_nn
          have hle1 : 8 * max J_5 I_s * (1 + t)⁻¹ ^ 3 *
              (2 * (1 + α * (4 / (α - 1) + 1 / α)) ^ (s + 12) * η *
                nrWaveOpDiff c E_c E_inf t) ≤
              8 * max J_5 I_s * (1 + t)⁻¹ ^ 3 * η *
                (2 * (1 + α * (4 / (α - 1) + 1 / α)) ^ (s + 12) *
                  (KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf t)) := by
            calc 8 * max J_5 I_s * (1 + t)⁻¹ ^ 3 *
                  (2 * (1 + α * (4 / (α - 1) + 1 / α)) ^ (s + 12) * η *
                    nrWaveOpDiff c E_c E_inf t)
                = (8 * max J_5 I_s * (1 + t)⁻¹ ^ 3 * η *
                    (2 * (1 + α * (4 / (α - 1) + 1 / α)) ^ (s + 12))) *
                    nrWaveOpDiff c E_c E_inf t := by ring
              _ ≤ (8 * max J_5 I_s * (1 + t)⁻¹ ^ 3 * η *
                    (2 * (1 + α * (4 / (α - 1) + 1 / α)) ^ (s + 12))) *
                    (KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf t) :=
                  mul_le_mul_of_nonneg_left hd (mul_nonneg hk hp2)
              _ = _ := by ring
          have hle2 : 8 * max J_5 I_s * (1 + t)⁻¹ ^ 3 * M_h ≤
              8 * max J_5 I_s * (1 + t)⁻¹ ^ 3 * η *
                (9 * R₀ ^ (s + 9) *
                  (KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf t)) := by
            calc 8 * max J_5 I_s * (1 + t)⁻¹ ^ 3 * M_h
                = (8 * max J_5 I_s * (1 + t)⁻¹ ^ 3 * η * (9 * R₀ ^ (s + 9))) *
                    KineticTransport.invSpeedSq c := by dsimp only [M_h]; ring
              _ ≤ (8 * max J_5 I_s * (1 + t)⁻¹ ^ 3 * η * (9 * R₀ ^ (s + 9))) *
                    (KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf t) :=
                  mul_le_mul_of_nonneg_left ha (mul_nonneg hk hp1)
              _ = _ := by ring
          exact (add_le_add hle1 hle2).trans_eq (by dsimp only [C₂, I_s, J_5]; ring)

/-- Non-relativistic force-field difference bound: for $1 \le c \le \infty$,
short-range kernel $\nabla w$ of order $\alpha \in (1, 2)$ with constant $C_w$, decaying force
fields $E_c, E_\infty$ of amplitude $\eta_0 \le \alpha$ satisfying $C_W(\alpha) \eta_0 \le 1/2$,
and small initial data $f^0$ with $s > 3$ and size $\eta$,
$\|E[f_c](t, x) - E[f_\infty](t, x)\| \le |\beta|\,C_{\mathrm{force}}(\alpha, C_w, s)\,\eta\,
(1 + t)^{-(\alpha + 1)} \bigl(c^{-2} + \| \mathcal{W}_c(t) - \mathcal{W}_\infty(t) \|_{3, \infty}
\bigr)$. -/
theorem norm_selfForceField_sub_top_le {c : WithTop ℝ} {α C_w β s η η₀ : ℝ}
    {w : E3 → ℝ} (hc : (1 : WithTop ℝ) ≤ c) (hw : ShortRangeKernel α C_w (gradient w))
    (hs : 3 < s) (hη₀ : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2)
    {E_c E_inf : ℝ → E3 → E3} (hEc : IsDecayingForceField α η₀ E_c)
    (hEinf : IsDecayingForceField α η₀ E_inf) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) {t : ℝ} (ht : 0 ≤ t) (x : E3) :
    ‖selfForceField β w (perturbedFlowDist c E_c f₀) t x -
        selfForceField β w (perturbedFlowDist ⊤ E_inf f₀) t x‖ ≤
      |β| * nrForceDiffConst α C_w s * η * (1 + t) ^ (-(α + 1)) *
        (KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf t) := by
  have hα : 1 < α := hw.1
  have hα2 : α < 2 := hw.2.1
  have hC : 0 < C_w := hw.2.2.1
  have hK_meas : Measurable (gradient w) := hw.2.2.2.1
  have hK_bound : ∀ z ≠ 0, ‖gradient w z‖ ≤ C_w * ‖z‖ ^ (-(α + 1)) := hw.2.2.2.2
  have hη_nn : 0 ≤ η := hf₀.nonneg
  have hEc_cb := hEc.isCompactBoundedForceField
  have hEinf_cb := hEinf.isCompactBoundedForceField
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have h_eq_0 : perturbedFlowDist c E_c f₀ 0 = perturbedFlowDist ⊤ E_inf f₀ 0 :=
      funext fun y ↦ funext fun p ↦ by rw [perturbedFlowDist_zero_time, perturbedFlowDist_zero_time]
    simp only [selfForceField_apply, h_eq_0, sub_self, norm_zero]
    have hF_nn : 0 ≤ nrForceDiffConst α C_w s := (nrForceDiffConst_pos hα hα2 hC hs).le
    have hD_nn : 0 ≤ KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf 0 :=
      add_nonneg (KineticTransport.invSpeedSq_nonneg c) (nrWaveOpDiff_nonneg c E_c E_inf 0)
    have h_pow_nn : 0 ≤ (1 + (0 : ℝ)) ^ (-(α + 1)) := Real.rpow_nonneg (by positivity) _
    positivity
  have hf₀_int : Integrable (Function.uncurry f₀) volume :=
    (integral_le_jb_prod_five hs hf₀.contDiff.continuous.aestronglyMeasurable fun q ↦ by
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
      exact (hf₀.abs_le q.1 q.2).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket q.2)
          (by norm_num : (-8 : ℝ) ≤ -5))
        (mul_nonneg hη_nn (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.1) _))).trans_eq
          (by ring))).1
  let ρ_c : E3 → ℝ := momentumAverage (perturbedFlowDist c E_c f₀ t)
  let ρ_inf : E3 → ℝ := momentumAverage (perturbedFlowDist ⊤ E_inf f₀ t)
  let Δρ : E3 → ℝ := fun y ↦ ρ_c y - ρ_inf y
  have hρc_int : Integrable ρ_c volume :=
    integrable_momentumAverage_perturbedFlowDist hEc_cb c hf₀_int t
  have hρinf_int : Integrable ρ_inf volume :=
    integrable_momentumAverage_perturbedFlowDist hEinf_cb ⊤ hf₀_int t
  have hρc_bound : ∀ y : E3, |ρ_c y| ≤ densitySupConst α s * (1 + t)⁻¹ ^ 3 * η := fun y ↦
    abs_momentumAverage_perturbedFlowDist_le_of_isSmallInitialData hc hα hs hη₀ hEc hf₀ ht y
  have hρinf_bound : ∀ y : E3, |ρ_inf y| ≤ densitySupConst α s * (1 + t)⁻¹ ^ 3 * η := fun y ↦
    abs_momentumAverage_perturbedFlowDist_le_of_isSmallInitialData le_top hα hs hη₀ hEinf hf₀ ht y
  have h_kc : Integrable (fun y : E3 ↦ ρ_c y • gradient w (x - y)) volume :=
    KineticTransport.integrable_smul_kernel_sub_of_norm_le (by linarith : 0 < α)
      (by rw [finrank_euclideanSpace_fin]; norm_num; linarith) hC.le hK_meas hK_bound hρc_int
      hρc_bound x
  have h_kinf : Integrable (fun y : E3 ↦ ρ_inf y • gradient w (x - y)) volume :=
    KineticTransport.integrable_smul_kernel_sub_of_norm_le (by linarith : 0 < α)
      (by rw [finrank_euclideanSpace_fin]; norm_num; linarith) hC.le hK_meas hK_bound hρinf_int
      hρinf_bound x
  have h_diff_eq : selfForceField β w (perturbedFlowDist c E_c f₀) t x -
      selfForceField β w (perturbedFlowDist ⊤ E_inf f₀) t x =
      β • ∫ y : E3, Δρ y • gradient w (x - y) := by
    simp only [selfForceField_apply]
    rw [← smul_sub, ← integral_sub h_kc h_kinf]
    congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    exact (sub_smul (ρ_c y) (ρ_inf y) (gradient w (x - y))).symm
  obtain ⟨hΔρ_int, hΔρ_L1, hΔρ_Linf⟩ := rho_diff_IBP_decomposition hc hα hs hη₀ hsmall hEc hEinf
    hf₀ ht_pos
  set R₀ := 2 + 4 * α / (α - 1)
  set I_s := ∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)
  set J_5 := ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)
  set K_interp := 2 * C_w * max (3 * volume.real (Metric.ball (0 : E3) 1) / (2 - α)) 1
  set A₁ := 9 * R₀ ^ (s + 9) * I_s * J_5 + wavePullbackDiffL1Const α * I_s * J_5
  set A₂ := 8 * max J_5 I_s *
    (9 * R₀ ^ (s + 9) + 2 * (1 + α * (4 / (α - 1) + 1 / α)) ^ (s + 12))
  set D := KineticTransport.invSpeedSq c + nrWaveOpDiff c E_c E_inf t
  have hD_nn : 0 ≤ D :=
    add_nonneg (KineticTransport.invSpeedSq_nonneg c) (nrWaveOpDiff_nonneg c E_c E_inf t)
  have hI_nn : 0 ≤ I_s :=
    integral_nonneg fun y ↦ Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos y).le _
  have hJ_nn : 0 ≤ J_5 :=
    integral_nonneg fun p ↦ Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos p).le _
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hR₀_nn : 0 ≤ R₀ := by positivity
  have hW_nn : 0 ≤ wavePullbackDiffL1Const α := (wavePullbackDiffL1Const_pos hα).le
  have hA₁_nn : 0 ≤ A₁ := by positivity
  have hA₂_nn : 0 ≤ A₂ := by
    have hmax : 0 ≤ max J_5 I_s := hJ_nn.trans (le_max_left _ _)
    positivity
  have hK_nn : 0 ≤ K_interp := by positivity
  have h_interp := KineticTransport.norm_integral_smul_kernel_sub_three_le (by linarith : 0 < α)
    hα2 hC.le hK_meas hK_bound hΔρ_int hΔρ_Linf x
  have h_e1_nn : 0 ≤ (2 - α) / 3 := by linarith
  have h_e2_nn : 0 ≤ (α + 1) / 3 := by linarith
  have h_rpow1 : (∫ y : E3, |Δρ y|) ^ ((2 - α) / 3) ≤
      A₁ ^ ((2 - α) / 3) * (η * D) ^ ((2 - α) / 3) := by
    have h1 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) hΔρ_L1 h_e1_nn
    rwa [mul_assoc A₁ η D, Real.mul_rpow hA₁_nn (mul_nonneg hη_nn hD_nn)] at h1
  have h_rpow2 : (A₂ * (1 + t)⁻¹ ^ 3 * η * D) ^ ((α + 1) / 3) =
      A₂ ^ ((α + 1) / 3) * (1 + t) ^ (-(α + 1)) * (η * D) ^ ((α + 1) / 3) := by
    have h1t_pos : 0 < 1 + t := by linarith
    have ht3 : ((1 + t)⁻¹ ^ 3) ^ ((α + 1) / 3) = (1 + t) ^ (-(α + 1)) := by
      rw [← Real.rpow_natCast (1 + t)⁻¹ 3, ← Real.rpow_mul (by positivity),
        Real.inv_rpow h1t_pos.le, ← Real.rpow_neg h1t_pos.le]
      congr 1; ring
    rw [show A₂ * (1 + t)⁻¹ ^ 3 * η * D = (A₂ * (1 + t)⁻¹ ^ 3) * (η * D) by ring,
      Real.mul_rpow (mul_nonneg hA₂_nn (by positivity)) (mul_nonneg hη_nn hD_nn),
      Real.mul_rpow hA₂_nn (by positivity), ht3]
  have h_rpow_sum : (η * D) ^ ((2 - α) / 3) * (η * D) ^ ((α + 1) / 3) = η * D := by
    rw [← Real.rpow_add_of_nonneg (mul_nonneg hη_nn hD_nn) h_e1_nn h_e2_nn,
      show (2 - α) / 3 + (α + 1) / 3 = 1 by ring, Real.rpow_one]
  calc ‖selfForceField β w (perturbedFlowDist c E_c f₀) t x -
          selfForceField β w (perturbedFlowDist ⊤ E_inf f₀) t x‖
      = |β| * ‖∫ y : E3, Δρ y • gradient w (x - y)‖ := by
        rw [h_diff_eq, norm_smul, Real.norm_eq_abs]
    _ ≤ |β| * (K_interp * (∫ y : E3, |Δρ y|) ^ ((2 - α) / 3) *
          (A₂ * (1 + t)⁻¹ ^ 3 * η * D) ^ ((α + 1) / 3)) :=
        mul_le_mul_of_nonneg_left h_interp (abs_nonneg β)
    _ ≤ |β| * (K_interp * (A₁ ^ ((2 - α) / 3) * (η * D) ^ ((2 - α) / 3)) *
          (A₂ ^ ((α + 1) / 3) * (1 + t) ^ (-(α + 1)) * (η * D) ^ ((α + 1) / 3))) := by
        gcongr
        exact le_of_eq h_rpow2
    _ = |β| * (K_interp * A₁ ^ ((2 - α) / 3) * A₂ ^ ((α + 1) / 3)) * (1 + t) ^ (-(α + 1)) *
          ((η * D) ^ ((2 - α) / 3) * (η * D) ^ ((α + 1) / 3)) := by ring
    _ = |β| * nrForceDiffConst α C_w s * η * (1 + t) ^ (-(α + 1)) * D := by
        rw [h_rpow_sum]; rw [nrForceDiffConst_apply]; dsimp only [R₀, I_s, J_5, K_interp, A₁, A₂]
        ring

end ForceDiffMain

end Papers.arxiv_2509_08072
