module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Constructing optimal Wannier
   functions via potential theory: isolated single band for matrix models", arXiv:2502.08641
   (v3), https://arxiv.org/abs/2502.08641v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08641.BerryIntegrability

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Gauge Transformations, Reciprocal Coordinates, Chern Numbers, and TRS (Sections 5.3–5.4)

This file formalizes gauge transformations, Green's boundary line-integral formula for the first
Chern number, and time-reversal antisymmetry from Sections 5.3 and 5.4 of Hanwen Zhang,
*"Constructing optimal Wannier functions via potential theory: isolated single band for matrix
models"* (`arXiv:2502.08641v3`):

* `hasBerryTransport_gaugeTransform`, `berryConnection_gaugeTransform`,
  `curl2D_berryConnGaugeTransform`, `norm_sq_kDeriv_projector_mulVec_gaugeInvariant`: gauge
  transformation rules (`sec:gt`, `eq:odekn1new`, `eq:bcontran`, `eq:gind`, `rmk:bc`).
* `berryConnection1_eq_inner_b₁`, `berryConnection2_eq_inner_b₂`,
  `berryCurvature12_eq_det_berryCurvatureXY`, `berryCurvature12_eq_curl_kappa`,
  `firstChernNumber12_eq_signed_firstChernNumberReal`,
  `firstChernNumber12_eq_firstChernNumberReal`,
  `two_pi_mul_firstChernNumber12_eq_lineIntegral`,
  `firstChernNumber12_eq_zero_of_periodic_conn`: reciprocal-coordinate connections, curvatures,
  and Green's boundary formula for the first Chern number (`eq:comp3`, `eq:chernt`, `eq:tint`,
  `eq:lineint`).
* `berryCurvatureXY_trs`, `berryCurvature12_trs`, `berryCurvature12_kEquiv_trs`,
  `firstChernNumber_trs_eq_zero`: time-reversal antisymmetry of Berry curvature and vanishing of
  the first Chern number (`eq:bcurvsym`, `eq:bcurv12sym`, `rmk:trsp`).
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

section GaugeTransformations

private theorem fderiv_gaugeTransform_apply {n : Type*} (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) {k : EuclideanSpace ℝ (Fin 2)}
    (hφ : DifferentiableAt ℝ φ k) (hu : DifferentiableAt ℝ u k)
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (gaugeTransform φ u) k v =
      (Complex.exp (-Complex.I * (φ k : ℂ)) * (-Complex.I * (fderiv ℝ φ k v : ℂ))) • u k +
        Complex.exp (-Complex.I * (φ k : ℂ)) • fderiv ℝ u k v := by
  have hφc : HasFDerivAt (fun y ↦ -Complex.I * (φ y : ℂ))
      ((-Complex.I • Complex.ofRealCLM).comp (fderiv ℝ φ k)) k :=
    ((-Complex.I • Complex.ofRealCLM).hasFDerivAt).comp k hφ.hasFDerivAt
  have hexp : HasFDerivAt (fun y ↦ Complex.exp (-Complex.I * (φ y : ℂ)))
      (Complex.exp (-Complex.I * (φ k : ℂ)) •
        ((-Complex.I • Complex.ofRealCLM).comp (fderiv ℝ φ k))) k :=
    hφc.cexp
  have hui_diff : ∀ i : n, DifferentiableAt ℝ (fun y ↦ u y i) k :=
    fun i ↦ (differentiableAt_pi (F' := fun _ : n ↦ ℂ)).mp hu i
  have hcomp : ∀ i : n, HasFDerivAt (fun y ↦ gaugeTransform φ u y i)
      (Complex.exp (-Complex.I * (φ k : ℂ)) • fderiv ℝ (fun y ↦ u y i) k +
        u k i • (Complex.exp (-Complex.I * (φ k : ℂ)) •
          ((-Complex.I • Complex.ofRealCLM).comp (fderiv ℝ φ k)))) k := fun i ↦
    (hexp.mul (hui_diff i).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [gaugeTransform_def, smul_eq_mul])
  have hfd := hasFDerivAt_pi.mpr hcomp
  rw [hfd.fderiv, fderiv_pi hui_diff]
  ext i
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

/-- Gauge covariance of the Berry parallel-transport system (`eq:odekn1new`). -/
theorem hasBerryTransport_gaugeTransform {U : Set (EuclideanSpace ℝ (Fin 2))}
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hφ : ∀ k ∈ U, DifferentiableAt ℝ φ k) (hu : ∀ k ∈ U, DifferentiableAt ℝ u k)
    (hbt : HasBerryTransport M A u U) :
    HasBerryTransport M (berryConnGaugeTransform A φ) (gaugeTransform φ u) U := by
  rw [hasBerryTransport_iff] at hbt ⊢
  intro k hk
  obtain ⟨_, hx, hy⟩ := hbt k hk
  have hgt_diff : DifferentiableAt ℝ (gaugeTransform φ u) k := by
    have hcomp : gaugeTransform φ u = fun y ↦ Complex.exp (-Complex.I * (φ y : ℂ)) • u y :=
      funext fun y ↦ gaugeTransform_def φ u y
    rw [hcomp]
    exact (((Complex.ofRealCLM.differentiableAt.comp k (hφ k hk)).const_mul
      (-Complex.I)).cexp).smul (hu k hk)
  have hfd := fderiv_gaugeTransform_apply φ u (hφ k hk) (hu k hk)
  refine ⟨hgt_diff, ?_, ?_⟩
  · rw [kDerivX_def, hfd, ← kDerivX_def, ← kDerivX_def, hx]
    ext i
    simp only [gaugeTransform_def, berryConnGaugeTransform_def, PiLp.add_apply, grad2D_apply_zero,
      Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_add]
    ring
  · rw [kDerivY_def, hfd, ← kDerivY_def, ← kDerivY_def, hy]
    ext i
    simp only [gaugeTransform_def, berryConnGaugeTransform_def, PiLp.add_apply, grad2D_apply_one,
      Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_add]
    ring

/-- Gauge transformation law for the Berry connection (`eq:bcontran`). -/
theorem berryConnection_gaugeTransform {U : Set (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    (hu_frame : IsBlochFrame M u U) {k : EuclideanSpace ℝ (Fin 2)} (hk : k ∈ U)
    (hφ : DifferentiableAt ℝ φ k) (hu : DifferentiableAt ℝ u k) :
    berryConnection (gaugeTransform φ u) k = berryConnGaugeTransform (berryConnection u) φ k := by
  have hnorm : star (u k) ⬝ᵥ u k = 1 := ((isBlochFrame_iff M u U).mp hu_frame k hk).2
  have heφ_abs : star (Complex.exp (-Complex.I * (φ k : ℂ))) *
      Complex.exp (-Complex.I * (φ k : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [← Complex.exp_add]
  have hdir : ∀ v : EuclideanSpace ℝ (Fin 2),
      (Complex.I * (star (gaugeTransform φ u k) ⬝ᵥ fderiv ℝ (gaugeTransform φ u) k v)).re =
        (Complex.I * (star (u k) ⬝ᵥ fderiv ℝ u k v)).re + fderiv ℝ φ k v := fun v ↦ by
    rw [fderiv_gaugeTransform_apply φ u hφ hu v, gaugeTransform_def, star_smul, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hnorm]
    have hmul : star (Complex.exp (-Complex.I * (φ k : ℂ))) *
        (Complex.exp (-Complex.I * (φ k : ℂ)) * (-Complex.I * (fderiv ℝ φ k v : ℂ))) =
        -Complex.I * (fderiv ℝ φ k v : ℂ) := by
      rw [← mul_assoc, heφ_abs, one_mul]
    have hmul2 : star (Complex.exp (-Complex.I * (φ k : ℂ))) *
        (Complex.exp (-Complex.I * (φ k : ℂ)) * (star (u k) ⬝ᵥ fderiv ℝ u k v)) =
        star (u k) ⬝ᵥ fderiv ℝ u k v := by
      rw [← mul_assoc, heφ_abs, one_mul]
    rw [mul_one, hmul, hmul2, mul_add, Complex.add_re]
    simp [← mul_assoc, add_comm]
  ext i; fin_cases i <;> dsimp
  · rw [berryConnection_apply_zero, berryConnectionX_def, kDerivX_def, hdir,
      berryConnGaugeTransform_def, PiLp.add_apply, berryConnection_apply_zero,
      berryConnectionX_def, kDerivX_def, grad2D_apply_zero, kDerivX_def]
  · rw [berryConnection_apply_one, berryConnectionY_def, kDerivY_def, hdir,
      berryConnGaugeTransform_def, PiLp.add_apply, berryConnection_apply_one,
      berryConnectionY_def, kDerivY_def, grad2D_apply_one, kDerivY_def]

/-- Gauge invariance of the curl of the Berry connection (`eq:gind`). -/
theorem curl2D_berryConnGaugeTransform
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {k : EuclideanSpace ℝ (Fin 2)}
    (hA : DifferentiableAt ℝ A k) (hφ : ContDiffAt ℝ 2 φ k) :
    curl2D (berryConnGaugeTransform A φ) k = curl2D A k := by
  have hA0 : DifferentiableAt ℝ (fun y ↦ A y 0) k :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp k hA
  have hA1 : DifferentiableAt ℝ (fun y ↦ A y 1) k :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp k hA
  have hφ_fd : DifferentiableAt ℝ (fderiv ℝ φ) k :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hφX : DifferentiableAt ℝ (kDerivX φ) k := by
    change DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 0 1)) k
    exact hφ_fd.clm_apply (differentiableAt_const _)
  have hφY : DifferentiableAt ℝ (kDerivY φ) k := by
    change DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 1 1)) k
    exact hφ_fd.clm_apply (differentiableAt_const _)
  have hsymm : kDerivX (kDerivY φ) k = kDerivY (kDerivX φ) k := by
    have h1 := (hφ.isSymmSndFDerivAt (by norm_num)).eq (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 1 1)
    have hstep : ∀ v w : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ (fun y ↦ fderiv ℝ φ y w) k v = fderiv ℝ (fderiv ℝ φ) k v w := fun v w ↦ by
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ φ) k v = _
      rw [((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp k hφ_fd.hasFDerivAt).fderiv]; rfl
    rw [kDerivX_def, show kDerivY φ = fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 1 1) from rfl,
      hstep, kDerivY_def,
      show kDerivX φ = fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 0 1) from rfl, hstep, h1]
  have heq0 : (fun y ↦ berryConnGaugeTransform A φ y 0) = (fun y ↦ A y 0) + kDerivX φ := by
    ext y; simp [berryConnGaugeTransform_def]
  have heq1 : (fun y ↦ berryConnGaugeTransform A φ y 1) = (fun y ↦ A y 1) + kDerivY φ := by
    ext y; simp [berryConnGaugeTransform_def]
  rw [curl2D_def, heq1, heq0, kDerivX_def, kDerivY_def, fderiv_add hA1 hφY, fderiv_add hA0 hφX,
    add_apply, add_apply, ← kDerivX_def, ← kDerivX_def, ← kDerivY_def, ← kDerivY_def, hsymm,
    curl2D_def]
  ring

/-- Phase-factor gauge invariance of `‖∂_{k_x} P(k) u‖²` and `‖∂_{k_y} P(k) u‖²` (`rmk:bc`). -/
theorem norm_sq_kDeriv_projector_mulVec_gaugeInvariant
    (k : EuclideanSpace ℝ (Fin 2)) (u : n → ℂ) (θ : ℝ) :
    star (kDerivX M.projector k *ᵥ (Complex.exp (Complex.I * (θ : ℂ)) • u)) ⬝ᵥ
        (kDerivX M.projector k *ᵥ (Complex.exp (Complex.I * (θ : ℂ)) • u)) =
      star (kDerivX M.projector k *ᵥ u) ⬝ᵥ (kDerivX M.projector k *ᵥ u) ∧
    star (kDerivY M.projector k *ᵥ (Complex.exp (Complex.I * (θ : ℂ)) • u)) ⬝ᵥ
        (kDerivY M.projector k *ᵥ (Complex.exp (Complex.I * (θ : ℂ)) • u)) =
      star (kDerivY M.projector k *ᵥ u) ⬝ᵥ (kDerivY M.projector k *ᵥ u) ∧
    ‖kDerivX M.projector k *ᵥ (Complex.exp (Complex.I * (θ : ℂ)) • u)‖ ^ 2 =
      ‖kDerivX M.projector k *ᵥ u‖ ^ 2 ∧
    ‖kDerivY M.projector k *ᵥ (Complex.exp (Complex.I * (θ : ℂ)) • u)‖ ^ 2 =
      ‖kDerivY M.projector k *ᵥ u‖ ^ 2 := by
  have hunit : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    simp
  have hstar :
      star (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp [← Complex.exp_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hstar, one_mul]
  · rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hstar, one_mul]
  · rw [Matrix.mulVec_smul, norm_smul, hunit, one_mul]
  · rw [Matrix.mulVec_smul, norm_smul, hunit, one_mul]

end GaugeTransformations

section ChernAndTRS

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

private theorem dir_berryConnection_eq_inner (v : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    (Complex.I * (star (u k) ⬝ᵥ fderiv ℝ u k v)).re = ⟪v, berryConnection u k⟫ := by
  have hdec : v = v 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
      v 1 • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hdec, map_add, map_smul, map_smul, ← kDerivX_def, ← kDerivY_def]
  simp only [dotProduct_add, dotProduct_smul, Complex.real_smul, mul_add, Complex.add_re,
    PiLp.inner_apply, Fin.sum_univ_two, berryConnection_apply_zero, berryConnection_apply_one,
    berryConnectionX_def, berryConnectionY_def, RCLike.inner_apply, conj_trivial]
  have hsc : ∀ (r : ℝ) (z : ℂ), (Complex.I * ((r : ℂ) * z)).re = r * (Complex.I * z).re :=
    fun r z ↦ by simp [← mul_assoc]
  rw [hsc, hsc, mul_comm (v 0), mul_comm (v 1)]

/-- Reciprocal-coordinate Berry connection `A₁ = ⟨b₁, A⟩` (`eq:odekk`). -/
theorem berryConnection1_eq_inner_b₁ (L : Lattice2D) (u : EuclideanSpace ℝ (Fin 2) → n → ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    berryConnection1 L u k = ⟪L.b₁, berryConnection u k⟫ := by
  rw [berryConnection1_def, kappaDeriv1_def, dir_berryConnection_eq_inner]

/-- Reciprocal-coordinate Berry connection `A₂ = ⟨b₂, A⟩` (`eq:odekk`). -/
theorem berryConnection2_eq_inner_b₂ (L : Lattice2D) (u : EuclideanSpace ℝ (Fin 2) → n → ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    berryConnection2 L u k = ⟪L.b₂, berryConnection u k⟫ := by
  rw [berryConnection2_def, kappaDeriv2_def, dir_berryConnection_eq_inner]

/-- Change-of-coordinates identity `Ω₁₂(k) = ((2π)² / det L) Ω_{xy}(k)` (`eq:comp3`). -/
theorem berryCurvature12_eq_det_berryCurvatureXY (k : EuclideanSpace ℝ (Fin 2)) :
    berryCurvature12 M k = ((2 * Real.pi) ^ 2 / L.det) * berryCurvatureXY M k := by
  rw [berryCurvature12_def, berryCurvatureXY_def, kappaDeriv1_eq_kDeriv, kappaDeriv2_eq_kDeriv]
  let P := M.projector k
  let X := kDerivX M.projector k
  let Y := kDerivY M.projector k
  have hcomm : P * ((L.b₁ 0 • X + L.b₁ 1 • Y) * (L.b₂ 0 • X + L.b₂ 1 • Y) -
      (L.b₂ 0 • X + L.b₂ 1 • Y) * (L.b₁ 0 • X + L.b₁ 1 • Y)) =
      (((2 * Real.pi) ^ 2 / L.det : ℝ) : ℂ) • (P * (X * Y - Y * X)) := by
    rw [← L.det_reciprocal]
    have hs : ∀ (r : ℝ) (A : Matrix n n ℂ), r • A = (r : ℂ) • A := fun r A ↦ by
      ext i j; simp [Matrix.smul_apply, Complex.real_smul]
    simp only [mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, hs]
    push_cast
    module
  change (Complex.I * (P * ((L.b₁ 0 • X + L.b₁ 1 • Y) * (L.b₂ 0 • X + L.b₂ 1 • Y) -
    (L.b₂ 0 • X + L.b₂ 1 • Y) * (L.b₁ 0 • X + L.b₁ 1 • Y))).trace).re = _
  rw [hcomm, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_comm Complex.I _, mul_assoc,
    Complex.re_ofReal_mul]

/-- Reciprocal-coordinate curl compatibility (`eq:comp3`):
`∂_{κ₁} A₂ - ∂_{κ₂} A₁ = Ω₁₂` for any `C^2` Bloch frame `u`. -/
theorem berryCurvature12_eq_curl_kappa {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_cd : ContDiffOn ℝ 2 u U)
    (hu_frame : IsBlochFrame M u U) {k : EuclideanSpace ℝ (Fin 2)} (hk : k ∈ U) :
    kappaDeriv1 L (berryConnection2 L u) k - kappaDeriv2 L (berryConnection1 L u) k =
      berryCurvature12 M k := by
  have hu_ana_diff : DifferentiableAt ℝ u k :=
    (hu_cd.contDiffAt (hU.mem_nhds hk)).differentiableAt (by norm_num)
  have hu_cd_k := hu_cd.contDiffAt (hU.mem_nhds hk)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) k :=
    (hu_cd_k.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hkX_diff : DifferentiableAt ℝ (kDerivX u) k := by
    change DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 1)) k
    exact hfd_diff.clm_apply (differentiableAt_const _)
  have hkY_diff : DifferentiableAt ℝ (kDerivY u) k := by
    change DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 1 1)) k
    exact hfd_diff.clm_apply (differentiableAt_const _)
  have hdot_diff : ∀ {g : EuclideanSpace ℝ (Fin 2) → n → ℂ},
      DifferentiableAt ℝ g k →
      DifferentiableAt ℝ (fun y ↦ (Complex.I * (star (u y) ⬝ᵥ g y)).re) k := fun {g} hg ↦ by
    have hsum : (fun y ↦ star (u y) ⬝ᵥ g y) = ∑ i : n, fun y ↦ star (u y i) * g y i := by
      ext y; simp [dotProduct]
    have hd : DifferentiableAt ℝ (fun y ↦ star (u y) ⬝ᵥ g y) k := by
      rw [hsum]
      exact DifferentiableAt.sum fun i _ ↦
        (((ContinuousLinearMap.proj (R := ℝ) i : (n → ℂ) →L[ℝ] ℂ).differentiableAt.comp k
          hu_ana_diff).star).mul ((ContinuousLinearMap.proj (R := ℝ) i :
          (n → ℂ) →L[ℝ] ℂ).differentiableAt.comp k hg)
    exact Complex.reCLM.differentiableAt.comp k (hd.const_mul Complex.I)
  have hAx : DifferentiableAt ℝ (fun y ↦ berryConnection u y 0) k := by
    simpa [berryConnection_apply_zero, berryConnectionX_def] using hdot_diff hkX_diff
  have hAy : DifferentiableAt ℝ (fun y ↦ berryConnection u y 1) k := by
    simpa [berryConnection_apply_one, berryConnectionY_def] using hdot_diff hkY_diff
  have h1eq : berryConnection1 L u =
      fun y ↦ L.b₁ 0 * berryConnection u y 0 + L.b₁ 1 * berryConnection u y 1 :=
    funext fun y ↦ by
      rw [berryConnection1_eq_inner_b₁]
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have h2eq : berryConnection2 L u =
      fun y ↦ L.b₂ 0 * berryConnection u y 0 + L.b₂ 1 * berryConnection u y 1 :=
    funext fun y ↦ by
      rw [berryConnection2_eq_inner_b₂]
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hk1_A2 : kappaDeriv1 L (berryConnection2 L u) k =
      L.b₁ 0 * (L.b₂ 0 * kDerivX (fun y ↦ berryConnection u y 0) k +
        L.b₂ 1 * kDerivX (fun y ↦ berryConnection u y 1) k) +
      L.b₁ 1 * (L.b₂ 0 * kDerivY (fun y ↦ berryConnection u y 0) k +
        L.b₂ 1 * kDerivY (fun y ↦ berryConnection u y 1) k) := by
    have hd : HasFDerivAt (fun y ↦ L.b₂ 0 * berryConnection u y 0 + L.b₂ 1 * berryConnection u y 1)
        (L.b₂ 0 • fderiv ℝ (fun y ↦ berryConnection u y 0) k +
          L.b₂ 1 • fderiv ℝ (fun y ↦ berryConnection u y 1) k) k :=
      (hAx.hasFDerivAt.const_mul _).add (hAy.hasFDerivAt.const_mul _)
    rw [h2eq, kappaDeriv1_eq_kDeriv, kDerivX_def, kDerivY_def, hd.fderiv]
    simp [kDerivX_def, kDerivY_def]
  have hk2_A1 : kappaDeriv2 L (berryConnection1 L u) k =
      L.b₂ 0 * (L.b₁ 0 * kDerivX (fun y ↦ berryConnection u y 0) k +
        L.b₁ 1 * kDerivX (fun y ↦ berryConnection u y 1) k) +
      L.b₂ 1 * (L.b₁ 0 * kDerivY (fun y ↦ berryConnection u y 0) k +
        L.b₁ 1 * kDerivY (fun y ↦ berryConnection u y 1) k) := by
    have hd : HasFDerivAt (fun y ↦ L.b₁ 0 * berryConnection u y 0 + L.b₁ 1 * berryConnection u y 1)
        (L.b₁ 0 • fderiv ℝ (fun y ↦ berryConnection u y 0) k +
          L.b₁ 1 • fderiv ℝ (fun y ↦ berryConnection u y 1) k) k :=
      (hAx.hasFDerivAt.const_mul _).add (hAy.hasFDerivAt.const_mul _)
    rw [h1eq, kappaDeriv2_eq_kDeriv, kDerivX_def, kDerivY_def, hd.fderiv]
    simp [kDerivX_def, kDerivY_def]
  rw [hk1_A2, hk2_A1, berryCurvature12_eq_det_berryCurvatureXY M k,
    ← berryCurvatureXY_eq_curl2D_berryConnection M hU hu_cd hu_frame hk,
    curl2D_def, ← L.det_reciprocal]
  ring

private theorem continuous_berryCurvatureXY : Continuous (berryCurvatureXY M) := by
  have hP_cd : ContDiff ℝ 1 M.projector :=
    (M.projector_analyticOnNhd.contDiff (n := 1)).of_le le_rfl
  have hX : Continuous (kDerivX M.projector) :=
    (hP_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hY : Continuous (kDerivY M.projector) :=
    (hP_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hP : Continuous M.projector := hP_cd.continuous
  have htr_eq : (fun k ↦
      (M.projector k * (kDerivX M.projector k * kDerivY M.projector k -
        kDerivY M.projector k * kDerivX M.projector k)).trace) =
      fun k ↦ ∑ i : n, ∑ j : n, M.projector k i j *
        ((∑ l : n, kDerivX M.projector k j l * kDerivY M.projector k l i) -
          ∑ l : n, kDerivY M.projector k j l * kDerivX M.projector k l i) := by
    funext k
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply]
  have htr : Continuous fun k ↦
      (M.projector k * (kDerivX M.projector k * kDerivY M.projector k -
        kDerivY M.projector k * kDerivX M.projector k)).trace := by
    rw [htr_eq]
    fun_prop
  rw [show berryCurvatureXY M = _ from funext (berryCurvatureXY_def M)]
  exact Complex.continuous_re.comp (continuous_const.mul htr)

/-- Signed orientation relation between `firstChernNumber12 M` and `firstChernNumberReal M`
(`eq:chernt`). -/
theorem firstChernNumber12_eq_signed_firstChernNumberReal :
    firstChernNumber12 M = (if 0 < L.det then (1 : ℝ) else -1) * firstChernNumberReal M := by
  have hcov := integral_recCell_eq L (continuous_berryCurvatureXY M).continuousOn
  rw [firstChernNumber12_def, firstChernNumberReal_def]
  simp_rw [berryCurvature12_eq_det_berryCurvatureXY M, intervalIntegral.integral_const_mul]
  rw [hcov, smul_eq_mul]
  have h2pi : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
  have harea : L.cellArea ≠ 0 := L.cellArea_pos.ne'
  have hratio : (2 * Real.pi) ^ 2 / L.det =
      (if 0 < L.det then (1 : ℝ) else -1) * ((2 * Real.pi) ^ 2 / L.cellArea) := by
    rw [L.cellArea_def]
    rcases lt_trichotomy L.det 0 with hd | hd | hd
    · simp [hd.not_gt, abs_of_neg hd, div_neg]
    · exact absurd hd L.det_ne_zero
    · simp [hd, abs_of_pos hd]
  rw [hratio]; ring

/-- Under positive basis orientation `0 < L.det`, `firstChernNumber12 M = firstChernNumberReal M`
(`eq:chernt`). -/
theorem firstChernNumber12_eq_firstChernNumberReal (hdet : 0 < L.det) :
    firstChernNumber12 M = firstChernNumberReal M := by
  rw [firstChernNumber12_eq_signed_firstChernNumberReal M]
  simp [hdet]

/-- Green's boundary line-integral formula for the first Chern number (`eq:tint`, `eq:lineint`). -/
theorem two_pi_mul_firstChernNumber12_eq_lineIntegral {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hrec : L.recCell ⊆ U) {A₁ A₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hA₁ : ContDiffOn ℝ 1 A₁ U) (hA₂ : ContDiffOn ℝ 1 A₂ U)
    (hcomp : ∀ k ∈ L.recCell, kappaDeriv1 L A₂ k - kappaDeriv2 L A₁ k = berryCurvature12 M k) :
    2 * Real.pi * firstChernNumber12 M =
      (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
        A₁ (L.kEquiv ![κ₁, -1 / 2]) - A₁ (L.kEquiv ![κ₁, 1 / 2])) +
      (∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
        A₂ (L.kEquiv ![1 / 2, κ₂]) - A₂ (L.kEquiv ![-1 / 2, κ₂])) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [firstChernNumber12_def, ← mul_assoc, mul_one_div_cancel h2pi, one_mul]
  let J : Set ℝ := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  have hmem : ∀ κ₁ ∈ J, ∀ κ₂ ∈ J, L.kEquiv ![κ₁, κ₂] ∈ L.recCell := fun κ₁ h₁ κ₂ h₂ ↦
    ⟨![κ₁, κ₂], fun i _ ↦ by fin_cases i <;> [exact h₁; exact h₂], rfl⟩
  have hcomp_I : ∀ κ₁ ∈ J, ∀ κ₂ ∈ J,
      berryCurvature12 M (L.kEquiv ![κ₁, κ₂]) =
        kappaDeriv1 L A₂ (L.kEquiv ![κ₁, κ₂]) - kappaDeriv2 L A₁ (L.kEquiv ![κ₁, κ₂]) :=
    fun κ₁ h₁ κ₂ h₂ ↦ (hcomp _ (hmem κ₁ h₁ κ₂ h₂)).symm
  have hκ_cont : Continuous fun p : ℝ × ℝ ↦ L.kEquiv ![p.1, p.2] :=
    L.kEquiv.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  have hf1_cont : ContinuousOn (fun p : ℝ × ℝ ↦ kappaDeriv1 L A₂ (L.kEquiv ![p.1, p.2]))
      (J ×ˢ J) := by
    have hk1 : ContinuousOn (kappaDeriv1 L A₂) U :=
      ((hA₂.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn).clm_apply
        continuousOn_const
    exact hk1.comp hκ_cont.continuousOn fun p hp ↦ hrec (hmem p.1 hp.1 p.2 hp.2)
  have hf2_cont : ContinuousOn (fun p : ℝ × ℝ ↦ kappaDeriv2 L A₁ (L.kEquiv ![p.1, p.2]))
      (J ×ˢ J) := by
    have hk2 : ContinuousOn (kappaDeriv2 L A₁) U :=
      ((hA₁.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn).clm_apply
        continuousOn_const
    exact hk2.comp hκ_cont.continuousOn fun p hp ↦ hrec (hmem p.1 hp.1 p.2 hp.2)
  have hf1_int : IntegrableOn (fun p : ℝ × ℝ ↦ kappaDeriv1 L A₂ (L.kEquiv ![p.1, p.2]))
      (J ×ˢ J) (volume.prod volume) :=
    hf1_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hf2_int : IntegrableOn (fun p : ℝ × ℝ ↦ kappaDeriv2 L A₁ (L.kEquiv ![p.1, p.2]))
      (J ×ˢ J) (volume.prod volume) :=
    hf2_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hsub_eq : (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
        berryCurvature12 M (L.kEquiv ![κ₁, κ₂])) =
      (∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
        kappaDeriv1 L A₂ (L.kEquiv ![κ₁, κ₂])) -
      (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
        kappaDeriv2 L A₁ (L.kEquiv ![κ₁, κ₂])) := by
    have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
    have hu : uIcc (-1 / 2 : ℝ) (1 / 2) = J := Set.uIcc_of_le hle
    have hcongr : (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
          berryCurvature12 M (L.kEquiv ![κ₁, κ₂])) =
        ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
          (kappaDeriv1 L A₂ (L.kEquiv ![κ₁, κ₂]) - kappaDeriv2 L A₁ (L.kEquiv ![κ₁, κ₂])) :=
      intervalIntegral.integral_congr fun κ₁ h₁ ↦ intervalIntegral.integral_congr fun κ₂ h₂ ↦
        hcomp_I κ₁ (hu ▸ h₁) κ₂ (hu ▸ h₂)
    rw [hcongr]
    simp only [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
    let F₁ : ℝ × ℝ → ℝ := fun p ↦ kappaDeriv1 L A₂ (L.kEquiv ![p.1, p.2])
    let F₂ : ℝ × ℝ → ℝ := fun p ↦ kappaDeriv2 L A₁ (L.kEquiv ![p.1, p.2])
    have hint1 : (∫ κ₁ in J, ∫ κ₂ in J, (F₁ (κ₁, κ₂) - F₂ (κ₁, κ₂))) =
        ∫ p in J ×ˢ J, (F₁ p - F₂ p) ∂(volume.prod volume) :=
      (setIntegral_prod (fun p ↦ F₁ p - F₂ p) (hf1_int.sub hf2_int)).symm
    have hint2 : ∫ p in J ×ˢ J, (F₁ p - F₂ p) ∂(volume.prod volume) =
        (∫ p in J ×ˢ J, F₁ p ∂(volume.prod volume)) -
          ∫ p in J ×ˢ J, F₂ p ∂(volume.prod volume) :=
      integral_sub hf1_int hf2_int
    have hintF1 : ∫ p in J ×ˢ J, F₁ p ∂(volume.prod volume) =
        ∫ κ₂ in J, ∫ κ₁ in J, F₁ (κ₁, κ₂) := by
      rw [setIntegral_prod F₁ hf1_int]
      have hf1' : Integrable (Function.uncurry fun κ₁ κ₂ ↦ F₁ (κ₁, κ₂))
          ((volume.restrict J).prod (volume.restrict J)) := by
        rw [Measure.prod_restrict]
        exact hf1_int
      exact integral_integral_swap hf1'
    change (∫ κ₁ in J, ∫ κ₂ in J, (F₁ (κ₁, κ₂) - F₂ (κ₁, κ₂))) =
      (∫ κ₂ in J, ∫ κ₁ in J, F₁ (κ₁, κ₂)) - ∫ κ₁ in J, ∫ κ₂ in J, F₂ (κ₁, κ₂)
    rw [hint1, hint2, hintF1, setIntegral_prod F₂ hf2_int]
  have hu : uIcc (-1 / 2 : ℝ) (1 / 2) = J := Set.uIcc_of_le (by norm_num)
  have hterm1 : (∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
        kappaDeriv1 L A₂ (L.kEquiv ![κ₁, κ₂])) =
      ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
        A₂ (L.kEquiv ![1 / 2, κ₂]) - A₂ (L.kEquiv ![-1 / 2, κ₂]) := by
    refine intervalIntegral.integral_congr fun κ₂ hκ₂ ↦ ?_
    have hκ₂J : κ₂ ∈ J := hu ▸ hκ₂
    have hd : ∀ κ₁ ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ ↦ A₂ (L.kEquiv ![t, κ₂]))
          (kappaDeriv1 L A₂ (L.kEquiv ![κ₁, κ₂])) κ₁ := fun κ₁ hκ₁ ↦
      hasDerivAt_comp_kEquiv_fst L ((hA₂.contDiffAt (hU.mem_nhds
        (hrec (hmem κ₁ (hu ▸ hκ₁) κ₂ hκ₂J)))).differentiableAt one_ne_zero)
    have hint : IntervalIntegrable (fun κ₁ ↦ kappaDeriv1 L A₂ (L.kEquiv ![κ₁, κ₂]))
        volume (-1 / 2) (1 / 2) :=
      (hf1_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun κ₁ hκ₁ ↦ ⟨hκ₁, hκ₂J⟩).intervalIntegrable_of_Icc (by norm_num)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have hterm2 : -(∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
        kappaDeriv2 L A₁ (L.kEquiv ![κ₁, κ₂])) =
      ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
        A₁ (L.kEquiv ![κ₁, -1 / 2]) - A₁ (L.kEquiv ![κ₁, 1 / 2]) := by
    have hin : (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
          kappaDeriv2 L A₁ (L.kEquiv ![κ₁, κ₂])) =
        ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
          A₁ (L.kEquiv ![κ₁, 1 / 2]) - A₁ (L.kEquiv ![κ₁, -1 / 2]) := by
      refine intervalIntegral.integral_congr fun κ₁ hκ₁ ↦ ?_
      have hκ₁J : κ₁ ∈ J := hu ▸ hκ₁
      have hd : ∀ κ₂ ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt (fun t : ℝ ↦ A₁ (L.kEquiv ![κ₁, t]))
            (kappaDeriv2 L A₁ (L.kEquiv ![κ₁, κ₂])) κ₂ := fun κ₂ hκ₂ ↦
        hasDerivAt_comp_kEquiv_snd L ((hA₁.contDiffAt (hU.mem_nhds
          (hrec (hmem κ₁ hκ₁J κ₂ (hu ▸ hκ₂))))).differentiableAt one_ne_zero)
      have hint : IntervalIntegrable (fun κ₂ ↦ kappaDeriv2 L A₁ (L.kEquiv ![κ₁, κ₂]))
          volume (-1 / 2) (1 / 2) :=
        (hf2_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun κ₂ hκ₂ ↦ ⟨hκ₁J, hκ₂⟩).intervalIntegrable_of_Icc (by norm_num)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [hin, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ neg_sub _ _
  rw [hsub_eq, hterm1, sub_eq_add_neg, hterm2, add_comm]

/-- Periodicity of `(A₁, A₂)` across opposite boundary edges implies vanishing of the Chern
number (`eq:lineint`). -/
theorem firstChernNumber12_eq_zero_of_periodic_conn {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hrec : L.recCell ⊆ U) {A₁ A₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hA₁ : ContDiffOn ℝ 1 A₁ U) (hA₂ : ContDiffOn ℝ 1 A₂ U)
    (hcomp : ∀ k ∈ L.recCell, kappaDeriv1 L A₂ k - kappaDeriv2 L A₁ k = berryCurvature12 M k)
    (hper₁ : ∀ κ₁ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      A₁ (L.kEquiv ![κ₁, 1 / 2]) = A₁ (L.kEquiv ![κ₁, -1 / 2]))
    (hper₂ : ∀ κ₂ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      A₂ (L.kEquiv ![1 / 2, κ₂]) = A₂ (L.kEquiv ![-1 / 2, κ₂])) :
    firstChernNumber12 M = 0 ∧ firstChernNumberReal M = 0 ∧ firstChernNumber M = 0 := by
  have hline := two_pi_mul_firstChernNumber12_eq_lineIntegral M hU hrec hA₁ hA₂ hcomp
  have hu : uIcc (-1 / 2 : ℝ) (1 / 2) = Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    Set.uIcc_of_le (by norm_num)
  have h1 : (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2),
      A₁ (L.kEquiv ![κ₁, -1 / 2]) - A₁ (L.kEquiv ![κ₁, 1 / 2])) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun κ₁ hκ₁ ↦
      sub_eq_zero.mpr (hper₁ κ₁ (hu ▸ hκ₁)).symm]
    simp
  have h2 : (∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
      A₂ (L.kEquiv ![1 / 2, κ₂]) - A₂ (L.kEquiv ![-1 / 2, κ₂])) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun κ₂ hκ₂ ↦
      sub_eq_zero.mpr (hper₂ κ₂ (hu ▸ hκ₂))]
    simp
  rw [h1, h2, add_zero] at hline
  have hc12 : firstChernNumber12 M = 0 :=
    (mul_eq_zero.mp hline).resolve_left (by positivity)
  have hcre : firstChernNumberReal M = 0 := by
    have hs := firstChernNumber12_eq_signed_firstChernNumberReal M
    rw [hc12] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left (by split_ifs <;> norm_num)
  exact ⟨hc12, hcre, by rw [firstChernNumber_def, hcre, round_zero]⟩

private theorem berryCurvature_trs_aux {P₁ P₂ D₁₁ D₁₂ D₂₁ D₂₂ : Matrix n n ℂ}
    (hP : matConj P₁ = P₂) (hD₁ : matConj D₁₁ = -D₂₁) (hD₂ : matConj D₁₂ = -D₂₂) :
    (Complex.I * (P₂ * (D₂₁ * D₂₂ - D₂₂ * D₂₁)).trace).re =
      -(Complex.I * (P₁ * (D₁₁ * D₁₂ - D₁₂ * D₁₁)).trace).re := by
  have hcomm : matConj (P₁ * (D₁₁ * D₁₂ - D₁₂ * D₁₁)) = P₂ * (D₂₁ * D₂₂ - D₂₂ * D₂₁) := by
    have hsub : ∀ A B : Matrix n n ℂ, matConj (A - B) = matConj A - matConj B := fun _ _ ↦ by
      ext i j; simp
    rw [matConj_mul, hP, hsub, matConj_mul, matConj_mul, hD₁, hD₂]
    simp
  have htr : (P₂ * (D₂₁ * D₂₂ - D₂₂ * D₂₁)).trace =
      star (P₁ * (D₁₁ * D₁₂ - D₁₂ * D₁₁)).trace := by
    rw [← hcomm]; simp [Matrix.trace, Matrix.diag]
  rw [htr]
  simp

/-- Time-reversal antisymmetry of the Cartesian Berry curvature (`eq:bcurvsym`). -/
theorem berryCurvatureXY_trs (htrs : HasTRS M.H) (k : EuclideanSpace ℝ (Fin 2)) :
    berryCurvatureXY M (-k) = -berryCurvatureXY M k := by
  rw [berryCurvatureXY_def, berryCurvatureXY_def]
  exact berryCurvature_trs_aux (projector_trs M htrs k)
    (kDerivX_projector_trs M htrs k) (kDerivY_projector_trs M htrs k)

/-- Time-reversal antisymmetry of the reciprocal-coordinate Berry curvature (`eq:bcurv12sym`). -/
theorem berryCurvature12_trs (htrs : HasTRS M.H) (k : EuclideanSpace ℝ (Fin 2)) :
    berryCurvature12 M (-k) = -berryCurvature12 M k := by
  rw [berryCurvature12_def, berryCurvature12_def]
  exact berryCurvature_trs_aux (projector_trs M htrs k)
    (kappaDeriv1_projector_trs M htrs k) (kappaDeriv2_projector_trs M htrs k)

/-- Time-reversal antisymmetry in `(κ₁, κ₂)` coordinates (`eq:bcurv12sym`). -/
theorem berryCurvature12_kEquiv_trs (htrs : HasTRS M.H) (κ₁ κ₂ : ℝ) :
    berryCurvature12 M (L.kEquiv ![-κ₁, -κ₂]) = -berryCurvature12 M (L.kEquiv ![κ₁, κ₂]) := by
  have heq : L.kEquiv ![-κ₁, -κ₂] = -L.kEquiv ![κ₁, κ₂] := by
    rw [← map_neg]; congr 1; ext i; fin_cases i <;> rfl
  rw [heq]; exact berryCurvature12_trs M htrs _

/-- Time-reversal symmetry implies vanishing of the first Chern number (`rmk:trsp`). -/
theorem firstChernNumber_trs_eq_zero (htrs : HasTRS M.H) :
    firstChernNumberReal M = 0 ∧ firstChernNumber12 M = 0 ∧ firstChernNumber M = 0 := by
  let g : ℝ → ℝ := fun κ₁ ↦ ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), berryCurvature12 M (L.kEquiv ![κ₁, κ₂])
  have hg_odd : ∀ κ₁, g (-κ₁) = -g κ₁ := fun κ₁ ↦ by
    have heq : (fun κ₂ ↦ berryCurvature12 M (L.kEquiv ![-κ₁, -κ₂])) =
        fun κ₂ ↦ -berryCurvature12 M (L.kEquiv ![κ₁, κ₂]) :=
      funext fun κ₂ ↦ berryCurvature12_kEquiv_trs M htrs κ₁ κ₂
    have hneg := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      fun κ₂ ↦ berryCurvature12 M (L.kEquiv ![-κ₁, κ₂])
    have hba : (- (1 / 2 : ℝ)) = (-1 / 2 : ℝ) := by norm_num
    have hab : (- (-1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    rw [hba, hab] at hneg
    change (∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), berryCurvature12 M (L.kEquiv ![-κ₁, κ₂])) =
      -∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), berryCurvature12 M (L.kEquiv ![κ₁, κ₂])
    rw [← hneg, heq, intervalIntegral.integral_neg]
  have hint : ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), g κ₁ = 0 := by
    have h1 := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) g
    have hba : (- (1 / 2 : ℝ)) = (-1 / 2 : ℝ) := by norm_num
    have hab : (- (-1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    rw [hba, hab] at h1
    simp_rw [hg_odd, intervalIntegral.integral_neg] at h1
    linarith
  have hc12 : firstChernNumber12 M = 0 := by
    rw [firstChernNumber12_def]; exact mul_eq_zero_of_right _ hint
  have hcre : firstChernNumberReal M = 0 := by
    have hs := firstChernNumber12_eq_signed_firstChernNumberReal M
    rw [hc12] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left (by split_ifs <;> norm_num)
  exact ⟨hcre, hc12, by rw [firstChernNumber_def, hcre, round_zero]⟩

end ChernAndTRS

end Papers.arxiv_2502_08641
