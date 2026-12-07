module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "The Schwarz lemma for
   holomorphic and minimal disks at the boundary", arXiv:2509.09471,
   https://arxiv.org/abs/2509.09471. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Colonna
public import PaperLib.Geometry.Hyperbolic.KleinBall
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
public import Mathlib.Analysis.Calculus.Conformal.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.MeasureTheory.Integral.CircleAverage

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Conformal Minimal Immersions and Cayley–Klein Ball Distance

Core definitions and invariance API for Section 3 of David Kalaj,
*Boundary Schwarz lemmas for holomorphic and conformal minimal disks* (`arXiv:2509.09471v4`):

- `IsConformalMinimalImmersion`: harmonic maps `F : ℂ → EuclideanSpace ℝ (Fin n)` on the open
  unit disk `Metric.ball 0 1` that are conformal at every interior point, with differential-norm,
  orthogonality, harmonic circle-average moment, rotation, and `Complex.scaledDiskAut 1`
  invariance API.
- `scaledDiskAut_one_hyperbolicDist`, `scaledDiskAut_one_leftInvOn`: Poincaré-isometry and
  inverse bridges for `Complex.scaledDiskAut 1`.
- `cayleyKleinDist`: Cayley–Klein distance on `Metric.ball 0 1 ⊂ EuclideanSpace ℝ (Fin n)`
  via `TauCeti.KleinBall`, matching `eq:ck-distance` (`main.tex:672`).
-/

public section

namespace Papers.arxiv_2509_09471

open Complex Metric Set InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate Topology

/-! ### Disk Automorphism Bridges for `Complex.scaledDiskAut 1` -/

private lemma scaledDiskAut_one_eq_moebius (w z : ℂ) :
    Complex.scaledDiskAut 1 w z = (z - (-w)) / (1 - (starRingEnd ℂ) (-w) * z) := by
  simp [Complex.scaledDiskAut_apply, add_comm, sub_neg_eq_add]

/-- For `w ∈ ball 0 1`, `Complex.scaledDiskAut 1 (-w)` is a left inverse to
`Complex.scaledDiskAut 1 w` on `ball 0 1`. -/
theorem scaledDiskAut_one_leftInvOn {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    LeftInvOn (Complex.scaledDiskAut 1 (-w)) (Complex.scaledDiskAut 1 w) (ball (0 : ℂ) 1) :=
  fun z hz ↦ by
    have h := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -w)
      (by simpa [mem_ball_zero_iff] using hw) hz
    dsimp only at h
    simpa only [scaledDiskAut_one_eq_moebius (-w), scaledDiskAut_one_eq_moebius w, neg_neg] using h

/-- For `w ∈ ball 0 1`, `Complex.scaledDiskAut 1 w` preserves `TauCeti.hyperbolicDist` on
`ball 0 1`. -/
theorem scaledDiskAut_one_hyperbolicDist {w z u : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) (hu : u ∈ ball (0 : ℂ) 1) :
    TauCeti.hyperbolicDist (Complex.scaledDiskAut 1 w z) (Complex.scaledDiskAut 1 w u) =
      TauCeti.hyperbolicDist z u := by
  have h := TauCeti.hyperbolicDist_unitDiscMoebius
    (Complex.UnitDisc.mk (-w) (by simpa [mem_ball_zero_iff] using hw))
    (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz))
    (Complex.UnitDisc.mk u (mem_ball_zero_iff.mp hu))
  change TauCeti.hyperbolicDist ((z - (-w)) / (1 - (starRingEnd ℂ) (-w) * z))
    ((u - (-w)) / (1 - (starRingEnd ℂ) (-w) * u)) = TauCeti.hyperbolicDist z u at h
  simpa only [← scaledDiskAut_one_eq_moebius] using h

/-! ### Conformal Minimal Immersions -/

/-- A conformal minimal immersion of the open unit disk `Metric.ball (0 : ℂ) 1` into
`EuclideanSpace ℝ (Fin n)`: harmonic on the open unit disk and conformal at every point. -/
def IsConformalMinimalImmersion {n : ℕ} (F : ℂ → EuclideanSpace ℝ (Fin n)) : Prop :=
  HarmonicOnNhd F (ball (0 : ℂ) 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, ConformalAt F z

/-- Defining formula for `IsConformalMinimalImmersion`. -/
lemma isConformalMinimalImmersion_def {n : ℕ} (F : ℂ → EuclideanSpace ℝ (Fin n)) :
    IsConformalMinimalImmersion F =
      (HarmonicOnNhd F (ball (0 : ℂ) 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, ConformalAt F z) := by
  rw [IsConformalMinimalImmersion]

/-- Characterization of `IsConformalMinimalImmersion`. -/
@[simp]
lemma isConformalMinimalImmersion_iff {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)} :
    IsConformalMinimalImmersion F ↔
      HarmonicOnNhd F (ball (0 : ℂ) 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, ConformalAt F z := by
  rw [IsConformalMinimalImmersion]

private lemma harmonicAt_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → ℝ} {z : ℂ} (hf : HarmonicAt f z) (e : E) : HarmonicAt (fun u ↦ f u • e) z := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e
  rw [show (fun u ↦ f u • e) = L ∘ f from funext fun u ↦ by simp [L]]
  exact hf.comp_CLM L

private lemma harmonicAt_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℂ → E} {z : ℂ} (h : ∀ i ∈ s, HarmonicAt (f i) z) :
    HarmonicAt (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun w ↦ ∑ i ∈ insert a s, f i w) = f a + (fun w ↦ ∑ i ∈ s, f i w) from
      funext fun w ↦ by simp [Finset.sum_insert ha]]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma sphere_conj_eq_inv {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) : conj ζ = ζ⁻¹ := by
  have h1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm, Complex.mul_conj', h1]; norm_num)

private lemma sphere_mul_mem_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
  have h1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, h1, mul_one]
  exact hr1

private lemma continuousOn_inv_sphere : ContinuousOn (fun ζ : ℂ ↦ ζ⁻¹) (sphere (0 : ℂ) 1) :=
  continuousOn_inv₀.mono fun ζ hζ h0 ↦ by rw [h0] at hζ; simp at hζ

private lemma continuousOn_comp_mul_sphere {E : Type*} [TopologicalSpace E] {f : ℂ → E}
    (hf : ContinuousOn f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ContinuousOn (fun ζ : ℂ ↦ f ((r : ℂ) * ζ)) (sphere (0 : ℂ) 1) :=
  hf.comp (continuous_const.mul continuous_id).continuousOn fun _ hζ ↦
    sphere_mul_mem_ball hr0 hr1 hζ

private lemma circleAverage_mul_const {𝕜 : Type*} [RCLike 𝕜] (a : 𝕜) (f : ℂ → 𝕜) :
    Real.circleAverage (fun ζ : ℂ ↦ a * f ζ) 0 1 = a * Real.circleAverage f 0 1 := by
  simpa only [smul_eq_mul] using Real.circleAverage_fun_smul (a := a) (f := f) (c := 0) (R := 1)

private lemma circleAverage_add_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} (hf : ContinuousOn f (sphere (0 : ℂ) 1))
    (hg : ContinuousOn g (sphere (0 : ℂ) 1)) :
    Real.circleAverage (fun ζ : ℂ ↦ f ζ + g ζ) 0 1 =
      Real.circleAverage f 0 1 + Real.circleAverage g 0 1 :=
  Real.circleAverage_fun_add (hf.circleIntegrable (by norm_num)) (hg.circleIntegrable (by norm_num))

private lemma circleAverage_sub_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E} (hf : ContinuousOn f (sphere (0 : ℂ) 1))
    (hg : ContinuousOn g (sphere (0 : ℂ) 1)) :
    Real.circleAverage (fun ζ : ℂ ↦ f ζ - g ζ) 0 1 =
      Real.circleAverage f 0 1 - Real.circleAverage g 0 1 :=
  Real.circleAverage_fun_sub (hf.circleIntegrable (by norm_num)) (hg.circleIntegrable (by norm_num))

private lemma clm_circleAverage {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {f : ℂ → E} (hf : ContinuousOn f (sphere (0 : ℂ) 1)) :
    Real.circleAverage (fun ζ : ℂ ↦ L (f ζ)) 0 1 = L (Real.circleAverage f 0 1) :=
  L.circleAverage_comp_comm (hf.circleIntegrable (by norm_num))

private lemma circleAverage_id_zero_one : Real.circleAverage (fun ζ : ℂ ↦ ζ) 0 1 = 0 :=
  (differentiableOn_id.diffContOnCl (s := ball (0 : ℂ) |(1 : ℝ)|)).circleAverage

private lemma circleAverage_inv_zero_one : Real.circleAverage (fun ζ : ℂ ↦ ζ⁻¹) 0 1 = 0 := by
  rw [Real.circleAverage_zero_one_congr_inv (f := fun ζ : ℂ ↦ ζ)]
  exact circleAverage_id_zero_one

private lemma circleAverage_analytic_moments {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun ζ : ℂ ↦ H ((r : ℂ) * ζ)) 0 1 = H 0 ∧
    Real.circleAverage (fun ζ : ℂ ↦ H ((r : ℂ) * ζ) * ζ) 0 1 = 0 ∧
    Real.circleAverage (fun ζ : ℂ ↦ H ((r : ℂ) * ζ) * ζ⁻¹) 0 1 = (r : ℂ) * deriv H 0 := by
  have hdiff := hH.differentiableOn
  have hsub_cl : closure (ball (0 : ℂ) |r|) ⊆ ball (0 : ℂ) 1 := by
    rw [abs_of_pos hr0, closure_ball 0 hr0.ne']
    exact closedBall_subset_ball hr1
  have hsub_b : ball (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := subset_closure.trans hsub_cl
  refine ⟨?_, ?_, ?_⟩
  · have h := (⟨hdiff.mono hsub_b, hdiff.continuousOn.mono hsub_cl⟩ :
      DiffContOnCl ℂ H (ball (0 : ℂ) |r|)).circleAverage
    rw [Real.circleAverage_eq_circleAverage_zero_one] at h
    simpa using h
  · have h := (⟨(hdiff.mono hsub_b).mul differentiableOn_id,
      (hdiff.continuousOn.mono hsub_cl).mul continuousOn_id⟩ :
      DiffContOnCl ℂ (fun z : ℂ ↦ H z * z) (ball (0 : ℂ) |r|)).circleAverage
    rw [Real.circleAverage_eq_circleAverage_zero_one] at h
    have h' : Real.circleAverage (fun ζ : ℂ ↦ (r : ℂ) * (H ((r : ℂ) * ζ) * ζ)) 0 1 = 0 := by
      convert h using 1
      · refine Real.circleAverage_congr_sphere fun ζ _ ↦ ?_
        rw [add_zero]; ring
      · simp
    rw [circleAverage_mul_const] at h'
    exact (mul_eq_zero.mp h').resolve_left (Complex.ofReal_ne_zero.mpr hr0.ne')
  · have hd_diff := (Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (by simp : (0 : ℂ) ∈ ball (0 : ℂ) 1))).mpr hdiff
    have hd := (⟨hd_diff.mono hsub_b, hd_diff.continuousOn.mono hsub_cl⟩ :
      DiffContOnCl ℂ (dslope H 0) (ball (0 : ℂ) |r|)).circleAverage
    rw [dslope_same, Real.circleAverage_eq_circleAverage_zero_one,
      Real.circleAverage_congr_sphere (f₂ := fun ζ : ℂ ↦ (r : ℂ)⁻¹ * (H ((r : ℂ) * ζ) * ζ⁻¹) -
        ((r : ℂ)⁻¹ * H 0) * ζ⁻¹) fun ζ hζ ↦ by
      rw [abs_one] at hζ
      have hζ0 : ζ ≠ 0 := by intro h; simp [h] at hζ
      rw [add_zero, dslope_of_ne _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hζ0),
        slope_def_field, sub_zero]
      field_simp [Complex.ofReal_ne_zero.mpr hr0.ne', hζ0], circleAverage_sub_cont] at hd
    · rw [circleAverage_mul_const, circleAverage_mul_const, circleAverage_inv_zero_one, mul_zero,
        sub_zero] at hd
      rw [← hd, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne'), one_mul]
    · exact continuousOn_const.mul
        ((continuousOn_comp_mul_sphere hdiff.continuousOn hr0 hr1).mul continuousOn_inv_sphere)
    · exact continuousOn_const.mul continuousOn_inv_sphere

private lemma circleAverage_harmonic_moments {u : ℂ → ℝ} (hu : HarmonicOnNhd u (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun ζ : ℂ ↦ u ((r : ℂ) * ζ)) 0 1 = u 0 ∧
    Real.circleAverage (fun ζ : ℂ ↦ (u ((r : ℂ) * ζ) : ℂ) * ζ⁻¹) 0 1 =
      ((r : ℂ) / 2) * ((fderiv ℝ u 0 1 : ℂ) - I * (fderiv ℝ u 0 I : ℂ)) ∧
    Real.circleAverage (fun ζ : ℂ ↦ (u ((r : ℂ) * ζ) : ℂ) * ζ) 0 1 =
      ((r : ℂ) / 2) * ((fderiv ℝ u 0 1 : ℂ) + I * (fderiv ℝ u 0 I : ℂ)) := by
  obtain ⟨H, hH_an, hH_eq⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hu
  obtain ⟨hm0, hm1, hminv⟩ := circleAverage_analytic_moments hH_an hr0 hr1
  have hder : deriv H 0 = (fderiv ℝ u 0 1 : ℂ) - I * (fderiv ℝ u 0 I : ℂ) := by
    have hH0 : DifferentiableAt ℂ H 0 := (hH_an 0 (by simp)).differentiableAt
    have hu_fd : HasFDerivAt u (Complex.reCLM.comp ((fderiv ℂ H 0).restrictScalars ℝ)) 0 :=
      (Complex.reCLM.hasFDerivAt.comp 0 (hH0.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds (by simp)) fun z hz ↦ (hH_eq hz).symm)
    apply Complex.ext <;> simp [hu_fd.fderiv, hH0.hasDerivAt.hasFDerivAt.fderiv]
  have hHc := continuousOn_comp_mul_sphere hH_an.continuousOn hr0 hr1
  have hconj_inv : Real.circleAverage (fun ζ : ℂ ↦ conj (H ((r : ℂ) * ζ)) * ζ⁻¹) 0 1 = 0 := by
    rw [Real.circleAverage_congr_sphere (f₂ := fun ζ : ℂ ↦
        Complex.conjCLE.toContinuousLinearMap (H ((r : ℂ) * ζ) * ζ)) fun ζ hζ ↦ by
      rw [abs_one] at hζ
      simp [map_mul, sphere_conj_eq_inv hζ],
      clm_circleAverage Complex.conjCLE.toContinuousLinearMap]
    · rw [hm1, map_zero]
    · exact hHc.mul continuousOn_id
  have hinv_res : Real.circleAverage (fun ζ : ℂ ↦ (u ((r : ℂ) * ζ) : ℂ) * ζ⁻¹) 0 1 =
      ((r : ℂ) / 2) * ((fderiv ℝ u 0 1 : ℂ) - I * (fderiv ℝ u 0 I : ℂ)) := by
    rw [Real.circleAverage_congr_sphere (f₂ := fun ζ : ℂ ↦ (2 : ℂ)⁻¹ *
        (H ((r : ℂ) * ζ) * ζ⁻¹ + conj (H ((r : ℂ) * ζ)) * ζ⁻¹)) fun ζ hζ ↦ by
      rw [abs_one] at hζ
      have hre : (u ((r : ℂ) * ζ) : ℂ) = (H ((r : ℂ) * ζ) + conj (H ((r : ℂ) * ζ))) / 2 := by
        rw [← hH_eq (sphere_mul_mem_ball hr0 hr1 hζ), Complex.add_conj]; push_cast; ring
      rw [hre]; ring, circleAverage_mul_const, circleAverage_add_cont]
    · rw [hminv, hconj_inv, add_zero, hder]; ring
    · exact hHc.mul continuousOn_inv_sphere
    · exact (Complex.continuous_conj.comp_continuousOn hHc).mul continuousOn_inv_sphere
  refine ⟨?_, hinv_res, ?_⟩
  · rw [Real.circleAverage_congr_sphere (f₂ := fun ζ : ℂ ↦ Complex.reCLM (H ((r : ℂ) * ζ)))
      fun ζ hζ ↦ by rw [abs_one] at hζ; exact (hH_eq (sphere_mul_mem_ball hr0 hr1 hζ)).symm,
      clm_circleAverage Complex.reCLM]
    · rw [hm0]; exact hH_eq (by simp)
    · exact hHc
  · rw [Real.circleAverage_congr_sphere (f₂ := fun ζ : ℂ ↦
        Complex.conjCLE.toContinuousLinearMap ((u ((r : ℂ) * ζ) : ℂ) * ζ⁻¹)) fun ζ hζ ↦ by
      rw [abs_one] at hζ
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
        Complex.conj_ofReal, map_inv₀, sphere_conj_eq_inv hζ, inv_inv],
      clm_circleAverage Complex.conjCLE.toContinuousLinearMap]
    · rw [hinv_res]
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
        map_div₀, map_sub, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      ring
    · exact (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_comp_mul_sphere hu.continuousOn hr0 hr1)).mul continuousOn_inv_sphere

namespace IsConformalMinimalImmersion
variable {n : ℕ} {F : ℂ → EuclideanSpace ℝ (Fin n)} {z : ℂ}

/-- A conformal minimal immersion is harmonic on the open unit disk. -/
theorem harmonicOnNhd (hF : IsConformalMinimalImmersion F) : HarmonicOnNhd F (ball (0 : ℂ) 1) :=
  (isConformalMinimalImmersion_iff.mp hF).1

/-- A conformal minimal immersion is conformal at every point of the open unit disk. -/
theorem conformalAt (hF : IsConformalMinimalImmersion F) (hz : z ∈ ball (0 : ℂ) 1) :
    ConformalAt F z := (isConformalMinimalImmersion_iff.mp hF).2 z hz

/-- A conformal minimal immersion is real-differentiable at every point of the open unit disk. -/
theorem differentiableAt (hF : IsConformalMinimalImmersion F) (hz : z ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℝ F z := (hF.conformalAt hz).differentiableAt

/-- A conformal minimal immersion is continuous on the open unit disk. -/
theorem continuousOn (hF : IsConformalMinimalImmersion F) : ContinuousOn F (ball (0 : ℂ) 1) :=
  hF.harmonicOnNhd.continuousOn

/-- Conformality gives `‖fderiv ℝ F z v‖ = ‖fderiv ℝ F z‖ * ‖v‖` for all tangent vectors `v`. -/
theorem norm_fderiv_apply (hF : IsConformalMinimalImmersion F) (hz : z ∈ ball (0 : ℂ) 1)
    (v : ℂ) : ‖fderiv ℝ F z v‖ = ‖fderiv ℝ F z‖ * ‖v‖ := by
  obtain ⟨c, -, li, hli⟩ := conformalAt_iff_isConformalMap_fderiv.mp (hF.conformalAt hz)
  rw [hli, smul_apply, norm_smul, norm_smul, li.coe_toContinuousLinearMap, li.norm_map,
    li.norm_toContinuousLinearMap, mul_one]

/-- The differential of a conformal minimal immersion has strictly positive operator norm. -/
theorem norm_fderiv_pos (hF : IsConformalMinimalImmersion F) (hz : z ∈ ball (0 : ℂ) 1) :
    0 < ‖fderiv ℝ F z‖ := by
  obtain ⟨c, hc, li, hli⟩ := conformalAt_iff_isConformalMap_fderiv.mp (hF.conformalAt hz)
  rw [hli, norm_smul, li.norm_toContinuousLinearMap, mul_one]
  exact norm_pos_iff.mpr hc

/-- The partial derivatives `∂_x F` and `∂_y F` are orthogonal at every point of the disk. -/
theorem inner_fderiv_one_I (hF : IsConformalMinimalImmersion F) (hz : z ∈ ball (0 : ℂ) 1) :
    ⟪fderiv ℝ F z 1, fderiv ℝ F z I⟫_ℝ = 0 := by
  obtain ⟨c, -, li, hli⟩ := conformalAt_iff_isConformalMap_fderiv.mp (hF.conformalAt hz)
  rw [hli, smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right,
    li.coe_toContinuousLinearMap, li.inner_map_map]
  simp [Complex.inner]

/-- The partial derivatives `∂_x F` and `∂_y F` have equal norm. -/
theorem norm_fderiv_one_eq_I (hF : IsConformalMinimalImmersion F) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖fderiv ℝ F z 1‖ = ‖fderiv ℝ F z I‖ := by
  rw [hF.norm_fderiv_apply hz 1, hF.norm_fderiv_apply hz I, norm_one, Complex.norm_I]

/-- Norm of the `1`-directional derivative equals the operator norm of `fderiv ℝ F z`. -/
theorem norm_fderiv_one (hF : IsConformalMinimalImmersion F) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖fderiv ℝ F z 1‖ = ‖fderiv ℝ F z‖ := by
  rw [hF.norm_fderiv_apply hz 1, norm_one, mul_one]

/-- Norm of the `I`-directional derivative equals the operator norm of `fderiv ℝ F z`. -/
theorem norm_fderiv_I (hF : IsConformalMinimalImmersion F) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖fderiv ℝ F z I‖ = ‖fderiv ℝ F z‖ := by
  rw [hF.norm_fderiv_apply hz I, Complex.norm_I, mul_one]

/-- Precomposing a harmonic map on `ball 0 1` with a holomorphic map into `ball 0 1` stays
harmonic. -/
theorem harmonicOnNhd_comp_analyticOnNhd (hF : IsConformalMinimalImmersion F)
    {φ : ℂ → ℂ} {s : Set ℂ} (hφ : AnalyticOnNhd ℂ φ s) (hmaps : MapsTo φ s (ball (0 : ℂ) 1)) :
    HarmonicOnNhd (F ∘ φ) s := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  intro z hz
  rw [show F ∘ φ = fun w ↦ ∑ i : Fin n, ⟪b i, (F ∘ φ) w⟫_ℝ • b i from
    funext fun w ↦ (b.sum_repr' (F (φ w))).symm]
  refine harmonicAt_finset_sum Finset.univ fun i _ ↦ harmonicAt_smul_const ?_ (b i)
  obtain ⟨H, hH_an, hH_eq⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (hF.harmonicOnNhd.comp_CLM (innerSL ℝ (b i)))
  have hcongr : (fun w ↦ ⟪b i, (F ∘ φ) w⟫_ℝ) =ᶠ[𝓝 z] (fun w ↦ (H (φ w)).re) := by
    filter_upwards [(hφ z hz).continuousAt.eventually (isOpen_ball.mem_nhds (hmaps hz))] with w hw
    exact (hH_eq hw).symm
  exact (harmonicAt_congr_nhds hcongr).mpr ((hH_an (φ z) (hmaps hz)).comp (hφ z hz)).harmonicAt_re

/-- Circle-average Fourier moments of `z ↦ ⟪F z, y⟫_ℝ` on `r * 𝕋`. -/
theorem circleAverage_inner_moments (hF : IsConformalMinimalImmersion F)
    (y : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun ζ : ℂ ↦ ⟪F ((r : ℂ) * ζ), y⟫_ℝ) 0 1 = ⟪F 0, y⟫_ℝ ∧
    Real.circleAverage (fun ζ : ℂ ↦ (⟪F ((r : ℂ) * ζ), y⟫_ℝ : ℂ) * ζ⁻¹) 0 1 =
      ((r : ℂ) / 2) * ((⟪fderiv ℝ F 0 1, y⟫_ℝ : ℂ) - I * (⟪fderiv ℝ F 0 I, y⟫_ℝ : ℂ)) ∧
    Real.circleAverage (fun ζ : ℂ ↦ (⟪F ((r : ℂ) * ζ), y⟫_ℝ : ℂ) * ζ) 0 1 =
      ((r : ℂ) / 2) * ((⟪fderiv ℝ F 0 1, y⟫_ℝ : ℂ) + I * (⟪fderiv ℝ F 0 I, y⟫_ℝ : ℂ)) := by
  have heq : (innerSL ℝ y) ∘ F = fun z ↦ ⟪F z, y⟫_ℝ := funext fun z ↦ real_inner_comm (F z) y
  have hharm : HarmonicOnNhd (fun z ↦ ⟪F z, y⟫_ℝ) (ball (0 : ℂ) 1) :=
    heq ▸ hF.harmonicOnNhd.comp_CLM (innerSL ℝ y)
  have hfd : ∀ v : ℂ, fderiv ℝ (fun z ↦ ⟪F z, y⟫_ℝ) 0 v = ⟪fderiv ℝ F 0 v, y⟫_ℝ := fun v ↦ by
    have hc := (innerSL ℝ y).hasFDerivAt.comp (0 : ℂ) (hF.differentiableAt (by simp)).hasFDerivAt
    rw [heq] at hc
    rw [hc.fderiv]
    simp [real_inner_comm]
  simpa only [hfd] using circleAverage_harmonic_moments hharm hr0 hr1

/-- Fréchet derivative at `0` under rotational precomposition `z ↦ ζ * z`. -/
theorem fderiv_comp_rotation (hF : IsConformalMinimalImmersion F) (ζ v : ℂ) :
    fderiv ℝ (F ∘ fun z : ℂ ↦ ζ * z) 0 v = fderiv ℝ F 0 (ζ * v) := by
  have hrot : HasFDerivAt (fun z : ℂ ↦ ζ * z)
      ((ζ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) 0 :=
    ((hasFDerivAt_id (0 : ℂ)).const_smul ζ).restrictScalars ℝ
  have hF0 : HasFDerivAt F (fderiv ℝ F 0) (ζ * 0) := by
    rw [mul_zero]
    exact (hF.differentiableAt (by simp)).hasFDerivAt
  rw [(hF0.comp 0 hrot).fderiv]
  simp

/-- Precomposing a conformal minimal immersion with `Complex.scaledDiskAut 1 w` preserves
`IsConformalMinimalImmersion`. -/
theorem comp_scaledDiskAut (hF : IsConformalMinimalImmersion F) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    IsConformalMinimalImmersion (F ∘ Complex.scaledDiskAut 1 w) := by
  have hmaps := Complex.mapsTo_scaledDiskAut_ball hw
  rw [isConformalMinimalImmersion_iff]
  refine ⟨hF.harmonicOnNhd_comp_analyticOnNhd (Complex.analyticOnNhd_scaledDiskAut_ball hw) hmaps,
    fun z hz ↦ ?_⟩
  have hden := Complex.add_conj_mul_ne_zero_of_mem_closedBall hw (ball_subset_closedBall hz)
  have hd := Complex.hasDerivAt_scaledDiskAut 1 w z hden
  have hnw : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hnum : (((1 : ℝ) * ((1 : ℝ) ^ 2 - ‖w‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by nlinarith [norm_nonneg w])
  exact (hF.conformalAt (hmaps hz)).comp z
    (hd.differentiableAt.conformalAt (by rw [hd.deriv]; exact div_ne_zero hnum (by positivity)))

/-- Precomposing a conformal minimal immersion with a unit-modulus rotation `z ↦ ζ * z` preserves
`IsConformalMinimalImmersion`. -/
theorem comp_rotation (hF : IsConformalMinimalImmersion F) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    IsConformalMinimalImmersion (F ∘ fun z : ℂ ↦ ζ * z) := by
  have hmaps : MapsTo (fun z : ℂ ↦ ζ * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    fun z hz ↦ by simpa [mem_ball_zero_iff, norm_mul, hζ] using hz
  rw [isConformalMinimalImmersion_iff]
  refine ⟨hF.harmonicOnNhd_comp_analyticOnNhd
    (((differentiable_const ζ).mul differentiable_id).differentiableOn.analyticOnNhd isOpen_ball)
    hmaps, fun z hz ↦ ?_⟩
  have hd : HasDerivAt (fun u : ℂ ↦ ζ * u) ζ z := by simpa using (hasDerivAt_id z).const_mul ζ
  exact (hF.conformalAt (hmaps hz)).comp z
    (hd.differentiableAt.conformalAt (by rw [hd.deriv]; intro h0; simp [h0] at hζ))

end IsConformalMinimalImmersion

/-! ### Cayley–Klein Distance on the Euclidean Unit Ball -/

section CayleyKlein
open PaperLib.Geometry.Hyperbolic (KleinBall)
variable {n : ℕ} {x y z : EuclideanSpace ℝ (Fin n)}

/-- The Cayley–Klein hyperbolic distance on `Metric.ball 0 1`, induced by `KleinBall`. -/
noncomputable def cayleyKleinDist (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1) : ℝ :=
  dist (KleinBall.ofBall ⟨x, hx⟩) (KleinBall.ofBall ⟨y, hy⟩)

/-- Defining formula for `cayleyKleinDist`. -/
lemma cayleyKleinDist_def (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1) :
    cayleyKleinDist hx hy =
      dist (KleinBall.ofBall ⟨x, hx⟩) (KleinBall.ofBall ⟨y, hy⟩) := by
  rw [cayleyKleinDist]

/-- Explicit `arcosh` formula for `cayleyKleinDist`. -/
theorem cayleyKleinDist_eq_arcosh (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1) :
    cayleyKleinDist hx hy =
      Real.arcosh ((1 - ⟪x, y⟫_ℝ) / Real.sqrt ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))) := by
  rw [cayleyKleinDist_def]
  exact KleinBall.dist_eq _ _

/-- Explicit `arcosh` formula with `|1 - ⟪x, y⟫_ℝ|`, matching `main.tex:672` (`eq:ck-distance`). -/
theorem cayleyKleinDist_eq_arcosh_abs (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1) :
    cayleyKleinDist hx hy =
      Real.arcosh (|1 - ⟪x, y⟫_ℝ| / Real.sqrt ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))) := by
  rw [cayleyKleinDist_eq_arcosh, abs_of_pos (by
    nlinarith only [real_inner_le_norm x y, mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp hy,
      norm_nonneg x, norm_nonneg y])]

/-- Symmetry of the Cayley–Klein distance. -/
theorem cayleyKleinDist_comm (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1) :
    cayleyKleinDist hx hy = cayleyKleinDist hy hx := by
  rw [cayleyKleinDist_def, cayleyKleinDist_def]
  exact dist_comm _ _

/-- Distance from a point to itself is zero. -/
@[simp] theorem cayleyKleinDist_self (hx : x ∈ ball 0 1) : cayleyKleinDist hx hx = 0 := by
  rw [cayleyKleinDist_def]
  exact dist_self _

/-- Nonnegativity of the Cayley–Klein distance. -/
theorem cayleyKleinDist_nonneg (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1) :
    0 ≤ cayleyKleinDist hx hy := by
  rw [cayleyKleinDist_def]
  exact dist_nonneg

/-- Triangle inequality for the Cayley–Klein distance. -/
theorem cayleyKleinDist_triangle (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1) (hz : z ∈ ball 0 1) :
    cayleyKleinDist hx hz ≤ cayleyKleinDist hx hy + cayleyKleinDist hy hz := by
  rw [cayleyKleinDist_def, cayleyKleinDist_def, cayleyKleinDist_def]
  exact dist_triangle _ _ _

/-- Hyperbolic cosine of the Cayley–Klein distance. -/
theorem cosh_cayleyKleinDist (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1) :
    Real.cosh (cayleyKleinDist hx hy) =
      (1 - ⟪x, y⟫_ℝ) / Real.sqrt ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
  rw [cayleyKleinDist_def]
  exact KleinBall.cosh_dist _ _

/-- The Cayley–Klein distance vanishes if and only if the two points coincide. -/
theorem cayleyKleinDist_eq_zero_iff (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1) :
    cayleyKleinDist hx hy = 0 ↔ x = y := by
  rw [cayleyKleinDist_def, dist_eq_zero]
  exact ⟨fun h ↦ congrArg (fun p : KleinBall _ ↦ p.toBall.1) h,
    fun h ↦ by subst h; rfl⟩

/-- The Cayley–Klein distance from `x` to `0` equals `Real.artanh ‖x‖`. -/
theorem cayleyKleinDist_zero_right (hx : x ∈ ball 0 1) :
    cayleyKleinDist hx (by simp : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 1) =
      Real.artanh ‖x‖ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 1 := by simp
  have h1 : Real.cosh (cayleyKleinDist hx h0) = Real.cosh (Real.artanh ‖x‖) := by
    rw [cosh_cayleyKleinDist hx h0, inner_zero_right, sub_zero, norm_zero, zero_pow two_ne_zero,
      sub_zero, mul_one,
      Real.cosh_artanh ⟨by linarith only [norm_nonneg x], mem_ball_zero_iff.mp hx⟩]
  rw [← Real.arcosh_cosh (cayleyKleinDist_nonneg hx h0), h1,
    Real.arcosh_cosh (Real.artanh_nonneg (norm_nonneg x))]

end CayleyKlein

end Papers.arxiv_2509_09471
