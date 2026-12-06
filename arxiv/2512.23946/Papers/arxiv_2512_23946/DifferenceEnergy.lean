module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Tai Nguyen, "A nonlinear instability
   result to the Navier-Stokes equations with Navier slip boundary conditions",
   arXiv:2512.23946, https://arxiv.org/abs/2512.23946. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23946.ChannelModeEstimates
public import Papers.arxiv_2512_23946.NonlinearBootstrap

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Difference-Energy Estimate for Periodic Navier-Slip Perturbations

Establishes convective self-orthogonality on the periodic channel cell and proves the
instantaneous $L^2$ difference-energy differential inequality (`\eqref{Bound-Ud}`) between a
global periodic Navier–slip solution and the dominant linearized normal mode.

## Source correspondence

- Section 4.2 (`Navier-revision.tex`, `arXiv:2512.23946v2`,
  lines 575–630, Eq. `\eqref{Bound-Ud}`): `difference_energy_deriv_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23946

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.PDE.ChannelStokes
open scoped ContDiff Gradient InnerProductSpace Topology

private lemma mkVec2_eq_pt2_de (x₁ x₂ : ℝ) : mkVec2 x₁ x₂ = NavierSlip.pt2 x₁ x₂ := by
  ext i; fin_cases i <;> simp

private lemma slabStrip_eq_channelStrip_de : slabStrip = (channelStrip : Set Vec2) := by
  ext x; simp [mem_slabStrip_iff, mem_channelStrip_iff]

private lemma pointwiseDiv_sub_at {u v : Vec2 → Vec2} {x : Vec2}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    pointwiseDiv (u - v) x = pointwiseDiv u x - pointwiseDiv v x := by
  rw [pointwiseDiv_apply, pointwiseDiv_apply, pointwiseDiv_apply, fderiv_sub hu hv]
  change LinearMap.trace ℝ Vec2 ((fderiv ℝ u x : Vec2 →ₗ[ℝ] Vec2) -
    (fderiv ℝ v x : Vec2 →ₗ[ℝ] Vec2)) = _
  rw [LinearMap.map_sub]

private lemma gradient_const_smul_real (c : ℝ) {f : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) :
    ∇ (fun y ↦ c * f y) x = c • ∇ f x := by
  apply ext_inner_right ℝ; intro v
  have hfd : fderiv ℝ (fun y ↦ c * f y) x = c • fderiv ℝ f x :=
    (hf.hasFDerivAt.const_mul c).fderiv
  rw [inner_gradient_left, hfd, smul_apply, smul_eq_mul, real_inner_smul_left,
    inner_gradient_left]

private lemma convective_self_orthogonal {L : ℝ} (hL : 0 < L) {U : Set Vec2}
    (hU : IsOpen U) (hstrip : NavierSlip.closedChannelStrip ⊆ U) {u w : Vec2 → Vec2}
    (hu : ContDiffOn ℝ 2 u U) (hw : ContDiffOn ℝ 2 w U)
    (hdiv_u : IsClassicalDivergenceFreeOn channelStrip u)
    (hu_per : NavierSlip.IsHorizPeriodic L u) (hw_per : NavierSlip.IsHorizPeriodic L w)
    (hu_top : ∀ x₁ : ℝ, u (NavierSlip.pt2 x₁ 1) 1 = 0)
    (hu_bot : ∀ x₁ : ℝ, u (NavierSlip.pt2 x₁ (-1)) 1 = 0) :
    (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪directionalConvection u w (NavierSlip.pt2 x₁ x₂), w (NavierSlip.pt2 x₁ x₂)⟫_ℝ) = 0 := by
  let flux : Vec2 → Vec2 := fun z ↦ ((1 / 2 : ℝ) * ‖w z‖ ^ 2) • u z
  have hflux_cd : ContDiffOn ℝ 1 flux U :=
    (contDiffOn_const.mul ((hw.of_le one_le_two).norm_sq ℝ)).smul (hu.of_le one_le_two)
  have hflux_per : NavierSlip.IsHorizPeriodic L flux :=
    NavierSlip.isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
      simp only [flux, NavierSlip.isHorizPeriodic_iff.1 hw_per x₁ x₂,
        NavierSlip.isHorizPeriodic_iff.1 hu_per x₁ x₂]
  have hibp := NavierSlip.periodicCell_integral_div_eq hL.le hU hstrip hflux_cd hflux_per
  have hrhs0 : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L),
      (flux (NavierSlip.pt2 x₁ 1) 1 - flux (NavierSlip.pt2 x₁ (-1)) 1)) = 0 :=
    (intervalIntegral.integral_congr fun x₁ _ ↦ by
      simp [flux, hu_top x₁, hu_bot x₁]).trans intervalIntegral.integral_zero
  rw [hrhs0] at hibp
  let e₀ : Vec2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : Vec2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hpt : ∀ z ∈ (NavierSlip.periodicCell L : Set Vec2),
      (fderiv ℝ flux z e₀) 0 + (fderiv ℝ flux z e₁) 1 =
        ⟪directionalConvection u w z, w z⟫_ℝ := fun z hz ↦ by
    have hzU := hstrip (NavierSlip.periodicCell_subset_closedChannelStrip L hz)
    have hdu := ((hu.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hzU)
    have hdw := ((hw.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hzU)
    have hns : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖w y‖ ^ 2)
        ((1 / 2 : ℝ) • (2 • (InnerProductSpace.toDual ℝ Vec2 (w z)).comp (fderiv ℝ w z))) z :=
      (hdw.hasFDerivAt.norm_sq).const_mul (1 / 2 : ℝ)
    have hfd : fderiv ℝ flux z =
        ((1 / 2 : ℝ) * ‖w z‖ ^ 2) • fderiv ℝ u z +
          ((1 / 2 : ℝ) • (2 • (InnerProductSpace.toDual ℝ Vec2 (w z)).comp
            (fderiv ℝ w z))).smulRight (u z) :=
      (hns.smul hdu.hasFDerivAt).fderiv
    have hdiv0 : (fderiv ℝ u z e₀) 0 + (fderiv ℝ u z e₁) 1 = 0 := by
      simpa only [NavierSlip.pointwiseDiv_eq_coord_sum] using
        hdiv_u.pointwiseDiv_eq_zero (channelSlice_subset_channelStrip 0 (2 * Real.pi * L) hz)
    have hu_exp : u z = u z 0 • e₀ + u z 1 • e₁ := by ext k; fin_cases k <;> simp [e₀, e₁]
    have hmap : fderiv ℝ w z (u z) = u z 0 • fderiv ℝ w z e₀ + u z 1 • fderiv ℝ w z e₁ := by
      conv_lhs => rw [hu_exp, map_add, map_smul, map_smul]
    have hinn (a b : Vec2) : ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
    rw [hfd, directionalConvection_apply, hmap]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [hinn (w z) (fderiv ℝ w z e₀), hinn (w z) (fderiv ℝ w z e₁),
      hinn (u z 0 • fderiv ℝ w z e₀ + u z 1 • fderiv ℝ w z e₁) (w z)]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((1 / 2 : ℝ) * ‖w z‖ ^ 2) * hdiv0
  have hfc (j : Fin 2) := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
    ((hflux_cd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      (continuousOn_const (c := EuclideanSpace.single j (1 : ℝ))))).mono hstrip
  have hiF : IntegrableOn (fun z ↦ (fderiv ℝ flux z e₀) 0 + (fderiv ℝ flux z e₁) 1)
      (NavierSlip.periodicCell L : Set Vec2) volume :=
    NavierSlip.integrableOn_periodicCell_of_continuousOn L ((hfc 0).add (hfc 1))
  have hc_conv : ContinuousOn (fun z ↦ ⟪directionalConvection u w z, w z⟫_ℝ)
      NavierSlip.closedChannelStrip :=
    (((funext fun z ↦ directionalConvection_apply u w z :
      directionalConvection u w = fun z ↦ fderiv ℝ w z (u z)) ▸
      ((hw.continuousOn_fderiv_of_isOpen hU one_le_two).clm_apply hu.continuousOn)).inner
      hw.continuousOn).mono hstrip
  have hiC := NavierSlip.integrableOn_periodicCell_of_continuousOn L hc_conv
  rw [← (NavierSlip.setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
      (by positivity) hiC).1,
    ← setIntegral_congr_fun (measurableSet_channelSlice _ _) hpt,
    (NavierSlip.setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
      (by positivity) hiF).1, hibp]

private lemma contDiffOn_slice_closed {U : Set Vec2} {v : ℝ × Vec2 → Vec2}
    (hv : ContDiffOn ℝ 2 v (Ioi (0 : ℝ) ×ˢ U)) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ 2 (fun x ↦ v (t, x)) U :=
  hv.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx ↦ ⟨ht, hx⟩

private lemma hasZeroHorizMean_sub {L : ℝ} {u v : Vec2 → Vec2}
    (hu : NavierSlip.HasZeroHorizMean L u) (hv : NavierSlip.HasZeroHorizMean L v)
    (huc : ContinuousOn u NavierSlip.closedChannelStrip)
    (hvc : ContinuousOn v NavierSlip.closedChannelStrip) :
    NavierSlip.HasZeroHorizMean L (u - v) := NavierSlip.hasZeroHorizMean_iff.2 fun x₂ hx₂ ↦ by
  have hi (w : Vec2 → Vec2) (hw : ContinuousOn w NavierSlip.closedChannelStrip) :
      IntervalIntegrable (fun x₁ ↦ w (NavierSlip.pt2 x₁ x₂) 0) volume 0 (2 * Real.pi * L) :=
    ((Continuous.comp_continuousOn (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous hw).comp
      (NavierSlip.contDiff_pt2_uncurry.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn
      fun _ _ ↦ NavierSlip.mem_closedChannelStrip_iff.2
        (by simpa [NavierSlip.pt2_apply_one] using hx₂)).intervalIntegrable
  change ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (u (NavierSlip.pt2 x₁ x₂) 0 -
    v (NavierSlip.pt2 x₁ x₂) 0) = 0
  rw [intervalIntegral.integral_sub (hi u huc) (hi v hvc),
    NavierSlip.hasZeroHorizMean_iff.1 hu x₂ hx₂,
    NavierSlip.hasZeroHorizMean_iff.1 hv x₂ hx₂, sub_zero]

/-- Instantaneous $L^2$ energy differential inequality (`\eqref{Bound-Ud}`) for the difference
$\mathbf{u}_d = \mathbf{u}^\delta - \delta \mathbf{v}^{\mathrm{lin}}$ between the nonlinear
periodic Navier–slip solution and the linearized normal mode at time $t > 0$. -/
theorem difference_energy_deriv_le
    {L μ Λ k δ C_conv C₂ : ℝ} {Ξ : ℝ × ℝ} {ϕ₀Ext ψ πProf : ℝ → ℝ}
    {u : ℝ × Vec2 → Vec2} {q : ℝ × Vec2 → ℝ} {t : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hΛ_pos : 0 < Λ) (hδ_pos : 0 < δ)
    (hC_conv_pos : 0 < C_conv) (hC₂_pos : 0 < C₂)
    (hv₀_cd : ContDiff ℝ 2 (fun x ↦ normalModeVelocity k Λ ϕ₀Ext ψ 0 x))
    (hv₀_div : IsClassicalDivergenceFreeOn channelStrip
      (fun x ↦ normalModeVelocity k Λ ϕ₀Ext ψ 0 x))
    (hv₀_bc : NavierSlip.IsNavierSlipVelocity L μ Ξ
      (fun x ↦ normalModeVelocity k Λ ϕ₀Ext ψ 0 x))
    (hv₀_h2 : NavierSlip.IsInChannelH2 (fun x ↦ normalModeVelocity k Λ ϕ₀Ext ψ 0 x))
    (hv₀_l2_pos : 0 < NavierSlip.cellL2Norm L (fun x ↦ normalModeVelocity k Λ ϕ₀Ext ψ 0 x))
    (hΛ_max : ∀ n : ℤ, n ≠ 0 → firstGrowthRate ((n : ℝ) / L) μ Ξ ≤ Λ)
    (hlin : IsLinearizedNavierSlipSlab L μ Ξ Set.univ
      (fun p : ℝ × Vec2 ↦ normalModeVelocity k Λ ϕ₀Ext ψ p.1 p.2)
      (fun p : ℝ × Vec2 ↦ normalModePressure k Λ πProf p.1 p.2))
    (hu_cd : ContDiff ℝ 2 (fun p : ℝ × Vec2 ↦ normalModeVelocity k Λ ϕ₀Ext ψ p.1 p.2))
    (hq_cd : ContDiff ℝ 1 (fun p : ℝ × Vec2 ↦ normalModePressure k Λ πProf p.1 p.2))
    (hu₀_sym : NavierSlip.IsOddEvenSymmetric
      (fun x ↦ δ • normalModeVelocity k Λ ϕ₀Ext ψ 0 x))
    (hsol_nl : NavierSlip.IsGlobalPeriodicNavierSlipSolution L μ Ξ
      (fun x ↦ δ • normalModeVelocity k Λ ϕ₀Ext ψ 0 x) u q)
    (hconv : ∀ {U : Set Vec2} {v w : Vec2 → Vec2},
      IsOpen U → NavierSlip.closedChannelStrip ⊆ U → ContDiffOn ℝ 2 v U → ContDiffOn ℝ 2 w U →
        NavierSlip.IsHorizPeriodic L v → NavierSlip.IsHorizPeriodic L w →
        NavierSlip.cellL2Norm L (directionalConvection v w) ≤
          C_conv * NavierSlip.cellH2Norm L v * NavierSlip.cellH2Norm L w)
    (ht_pos : 0 < t)
    (hh2_t : NavierSlip.cellH2Norm L (fun x ↦ u (t, x)) ≤ 2 * C₂ * δ *
      modeEnvelope 1 (fun _ ↦ NavierSlip.cellL2Norm L
        (fun x ↦ normalModeVelocity k Λ ϕ₀Ext ψ 0 x)) (fun _ ↦ Λ) t) :
    let v₀ : Vec2 → Vec2 := fun x ↦ normalModeVelocity k Λ ϕ₀Ext ψ 0 x
    let c₀ : ℝ := NavierSlip.cellL2Norm L v₀
    let Ca : ℝ := NavierSlip.cellH2Norm L v₀ / c₀
    let uLin : ℝ × Vec2 → Vec2 := fun p ↦ δ • normalModeVelocity k Λ ϕ₀Ext ψ p.1 p.2
    let ud : ℝ × Vec2 → Vec2 := u - uLin
    let c2 : ℕ → ℝ := fun _ ↦ c₀ ^ 2
    let lam2 : ℕ → ℝ := fun _ ↦ 2 * Λ
    HasDerivAt (fun s ↦ NavierSlip.cellL2NormSq L (fun x ↦ ud (s, x)))
      (2 * ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪deriv (fun s ↦ ud (s, NavierSlip.pt2 x₁ x₂)) t,
          ud (t, NavierSlip.pt2 x₁ x₂)⟫_ℝ) t ∧
    2 * ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪deriv (fun s ↦ ud (s, NavierSlip.pt2 x₁ x₂)) t,
          ud (t, NavierSlip.pt2 x₁ x₂)⟫_ℝ ≤
      (3 * Λ) * NavierSlip.cellL2NormSq L (fun x ↦ ud (t, x)) +
        ((1 / Λ) * (C_conv * (2 * C₂) * Ca) ^ 2) * (δ ^ 2) ^ 2 *
          (modeEnvelope 1 c2 lam2 t) ^ 2 := by
  dsimp only
  set v₀ : Vec2 → Vec2 := fun x ↦ normalModeVelocity k Λ ϕ₀Ext ψ 0 x
  set c₀ : ℝ := NavierSlip.cellL2Norm L v₀
  set Ca_H2 : ℝ := NavierSlip.cellH2Norm L v₀
  set Ca : ℝ := Ca_H2 / c₀
  let uLin : ℝ × Vec2 → Vec2 := fun p ↦ δ • normalModeVelocity k Λ ϕ₀Ext ψ p.1 p.2
  let qLin : ℝ × Vec2 → ℝ := fun p ↦ δ * normalModePressure k Λ πProf p.1 p.2
  let ud : ℝ × Vec2 → Vec2 := u - uLin
  let qd : ℝ × Vec2 → ℝ := q - qLin
  let c : ℕ → ℝ := fun _ ↦ c₀
  let lam : ℕ → ℝ := fun _ ↦ Λ
  let c2 : ℕ → ℝ := fun _ ↦ c₀ ^ 2
  let lam2 : ℕ → ℝ := fun _ ↦ 2 * Λ
  have hv₀_sym : NavierSlip.IsOddEvenSymmetric v₀ := isOddEvenSymmetric_normalMode 0
  have huLin_eq (s : ℝ) (x : Vec2) : uLin (s, x) = (δ * Real.exp (Λ * s)) • v₀ x := by
    ext i; fin_cases i <;> simp [uLin, v₀, mul_assoc]
  have huLin_cd : ContDiff ℝ 2 uLin := (contDiff_const (c := δ)).smul hu_cd
  have hqLin_cd : ContDiff ℝ 1 qLin := (contDiff_const (c := δ)).mul hq_cd
  obtain ⟨hu_init, hns, hbc, hperq, ⟨U_open, hU_open, hstrip, hu_open_cd, hq_open_cd⟩, _⟩ :=
    NavierSlip.isGlobalPeriodicNavierSlipSolution_iff.1 hsol_nl
  have hu_cont_slice : ∀ s ∈ Set.Ici (0 : ℝ),
      ContinuousOn (fun x ↦ u (s, x)) NavierSlip.closedChannelStrip := by
    intro s hs
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_pos
    · exact ((contDiff_const (c := δ)).smul hv₀_cd).continuous.continuousOn.congr
        fun x hx ↦ hu_init x hx
    · exact hu_open_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hx ↦ ⟨hs_pos, hstrip hx⟩
  have huLin_cont_slice : ∀ s ∈ Set.Ici (0 : ℝ),
      ContinuousOn (fun x ↦ uLin (s, x)) NavierSlip.closedChannelStrip := fun s _ ↦
    (huLin_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hud_cd : ContDiffOn ℝ 2 ud (Ioi (0 : ℝ) ×ˢ U_open) :=
    hu_open_cd.sub (huLin_cd.contDiffOn.mono (Set.subset_univ _))
  refine ⟨NavierSlip.hasDerivAt_cellL2NormSq hL hU_open hstrip hud_cd ht_pos, ?_⟩
  let ut : Vec2 → Vec2 := fun x ↦ u (t, x)
  let uLint : Vec2 → Vec2 := fun x ↦ uLin (t, x)
  let udt : Vec2 → Vec2 := fun x ↦ ud (t, x)
  let qdt : Vec2 → ℝ := fun x ↦ qd (t, x)
  have hut_cd : ContDiffOn ℝ 2 ut U_open := contDiffOn_slice_closed hu_open_cd ht_pos
  have huLint_cd : ContDiffOn ℝ 2 uLint U_open :=
    huLin_cd.contDiffOn.comp (contDiffOn_const.prodMk contDiffOn_id) (Set.mapsTo_univ _ _)
  have hudt_cd : ContDiffOn ℝ 2 udt U_open := contDiffOn_slice_closed hud_cd ht_pos
  have hqdt_cd : ContDiffOn ℝ 1 qdt U_open :=
    (hq_open_cd.sub (hqLin_cd.contDiffOn.mono
      (Set.subset_univ (Ioi (0 : ℝ) ×ˢ U_open)))).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx ↦ ⟨ht_pos, hx⟩
  have hut_bc : NavierSlip.IsNavierSlipVelocity L μ Ξ ut := hbc t ht_pos.le
  have hut_per : NavierSlip.IsHorizPeriodic L ut := (NavierSlip.isNavierSlipVelocity_iff.1 hut_bc).1
  have huLint_bc : NavierSlip.IsNavierSlipVelocity L μ Ξ uLint := by
    rw [show uLint = fun x ↦ (δ * Real.exp (Λ * t)) • v₀ x from funext (huLin_eq t)]
    exact isNavierSlipVelocity_smul _ hv₀_bc
  have hudt_bc : NavierSlip.IsNavierSlipVelocity L μ Ξ udt := hut_bc.sub huLint_bc
  have hudt_per : NavierSlip.IsHorizPeriodic L udt :=
    (NavierSlip.isNavierSlipVelocity_iff.1 hudt_bc).1
  have hut_div : IsClassicalDivergenceFreeOn channelStrip ut := (hns t ht_pos).2.1
  have huLint_div : IsClassicalDivergenceFreeOn channelStrip uLint := by
    refine isClassicalDivergenceFreeOn_iff.2 ⟨(huLint_cd.of_le one_le_two).differentiableOn
      one_ne_zero |>.mono (NavierSlip.channelStrip_subset_closedChannelStrip.trans hstrip),
      fun x hx ↦ ?_⟩
    change pointwiseDiv (fun y ↦ uLint y) x = 0
    rw [show (fun y ↦ uLint y) = fun y ↦ (δ * Real.exp (Λ * t)) • v₀ y from
      funext (huLin_eq t), pointwiseDiv_const_smul _ (hv₀_cd.differentiable (by decide) x),
      hv₀_div.pointwiseDiv_eq_zero hx, mul_zero]
  have hudt_div : IsClassicalDivergenceFreeOn channelStrip udt := by
    refine isClassicalDivergenceFreeOn_iff.2 ⟨(hudt_cd.of_le one_le_two).differentiableOn
      one_ne_zero |>.mono (NavierSlip.channelStrip_subset_closedChannelStrip.trans hstrip),
      fun x hx ↦ ?_⟩
    have hdf : DifferentiableAt ℝ ut x :=
      ((hut_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        (hU_open.mem_nhds (hstrip (NavierSlip.channelStrip_subset_closedChannelStrip hx)))
    have hdfl : DifferentiableAt ℝ uLint x :=
      ((huLint_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        (hU_open.mem_nhds (hstrip (NavierSlip.channelStrip_subset_closedChannelStrip hx)))
    change pointwiseDiv (ut - uLint) x = 0
    rw [pointwiseDiv_sub_at hdf hdfl, hut_div.pointwiseDiv_eq_zero hx,
      huLint_div.pointwiseDiv_eq_zero hx, sub_zero]
  have hqdt_per : NavierSlip.IsHorizPeriodic L qdt :=
    NavierSlip.isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
      have hpq := NavierSlip.isHorizPeriodic_iff.1 (hperq t ht_pos) x₁ x₂
      have hpql : qLin (t, NavierSlip.pt2 (x₁ + 2 * Real.pi * L) x₂) =
          qLin (t, NavierSlip.pt2 x₁ x₂) := by
        have hper_q0 := isHorizontallyPeriodic_iff.1
          (isLinearizedNavierSlipSlab_iff.1 hlin t (mem_univ t)).2.2.2.2.1 x₁ x₂
        simpa [qLin, mkVec2_eq_pt2_de] using congrArg (δ * ·) hper_q0
      simp only [qdt, qd, Pi.sub_apply]; rw [hpq, hpql]
  have hudt_mean : NavierSlip.HasZeroHorizMean L udt := by
    have hm1 := NavierSlip.hasZeroHorizMean_of_isGlobalPeriodicNavierSlipSolution hL hμ hu₀_sym
      hsol_nl t ht_pos.le
    have hm2 : NavierSlip.HasZeroHorizMean L uLint :=
      NavierSlip.hasZeroHorizMean_of_isOddEvenSymmetric_of_isHorizPeriodic
        (NavierSlip.isNavierSlipVelocity_iff.1 huLint_bc).1 (by
          rw [show uLint = fun x ↦ (δ * Real.exp (Λ * t)) • v₀ x from funext (huLin_eq t)]
          refine NavierSlip.isOddEvenSymmetric_iff.2 fun x₁ x₂ hx₂ ↦ ?_
          have hs := NavierSlip.isOddEvenSymmetric_iff.1 hv₀_sym x₁ x₂ hx₂
          simp only [PiLp.smul_apply, smul_eq_mul]
          exact ⟨by rw [hs.1]; ring, by rw [hs.2]⟩)
    exact hasZeroHorizMean_sub hm1 hm2 (hu_cont_slice t ht_pos.le) (huLin_cont_slice t ht_pos.le)
  have hpde_pt : ∀ x ∈ (channelStrip : Set Vec2),
      deriv (fun s ↦ ud (s, x)) t =
        -(∇ qdt x - μ • Δ udt x) - directionalConvection ut udt x -
          directionalConvection ut uLint x := fun x hx ↦ by
    have hxU : x ∈ U_open := hstrip (NavierSlip.channelStrip_subset_closedChannelStrip hx)
    obtain ⟨hdt_u, hmom_u⟩ := (hns t ht_pos).2.2.2 x hx
    obtain ⟨hdt_l0, hmom_l0⟩ :=
      (isLinearizedNavierSlipSlab_iff.1 hlin t (mem_univ t)).2.2.2.2.2 x
        (slabStrip_eq_channelStrip_de ▸ hx)
    have hdt_l : DifferentiableAt ℝ (fun s ↦ uLin (s, x)) t := hdt_l0.const_smul δ
    have hdt_l_eq : deriv (fun s ↦ uLin (s, x)) t =
        δ • deriv (fun s ↦ normalModeVelocity k Λ ϕ₀Ext ψ s x) t :=
      (hdt_l0.hasDerivAt.const_smul δ).deriv
    have hq_cd_slice : ContDiff ℝ 1 (fun y ↦ normalModePressure k Λ πProf t y) :=
      hq_cd.comp (contDiff_const.prodMk contDiff_id)
    have hgrad_l : ∇ (fun y ↦ qLin (t, y)) x =
        δ • ∇ (fun y ↦ normalModePressure k Λ πProf t y) x :=
      gradient_const_smul_real δ (hq_cd_slice.differentiable one_ne_zero x)
    have hu_cd_slice : ContDiff ℝ 2 (fun y ↦ normalModeVelocity k Λ ϕ₀Ext ψ t y) :=
      hu_cd.comp (contDiff_const.prodMk contDiff_id)
    have hlap_l : Δ (fun y ↦ uLin (t, y)) x =
        δ • Δ (fun y ↦ normalModeVelocity k Λ ϕ₀Ext ψ t y) x :=
      laplacian_smul δ hu_cd_slice.contDiffAt
    have hmom_l : deriv (fun s ↦ uLin (s, x)) t + ∇ (fun y ↦ qLin (t, y)) x -
        μ • Δ uLint x = 0 := by
      change deriv (fun s ↦ uLin (s, x)) t + ∇ (fun y ↦ qLin (t, y)) x -
        μ • Δ (fun y ↦ uLin (t, y)) x = 0
      rw [hdt_l_eq, hgrad_l, hlap_l, ← smul_add, smul_comm μ δ _, ← smul_sub, hmom_l0, smul_zero]
    have hdt_sub : deriv (fun s ↦ ud (s, x)) t =
        deriv (fun s ↦ u (s, x)) t - deriv (fun s ↦ uLin (s, x)) t := by
      change deriv ((fun s ↦ u (s, x)) - (fun s ↦ uLin (s, x))) t = _
      exact deriv_sub hdt_u hdt_l
    have hlap_sub : Δ udt x = Δ ut x - Δ uLint x :=
      (hut_cd.contDiffAt (hU_open.mem_nhds hxU)).laplacian_sub
        (huLint_cd.contDiffAt (hU_open.mem_nhds hxU))
    have hgrad_sub : ∇ qdt x = ∇ (fun y ↦ q (t, y)) x - ∇ (fun y ↦ qLin (t, y)) x :=
      gradient_sub ((hq_open_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
        fun _ hy ↦ ⟨ht_pos, hy⟩).differentiableOn one_ne_zero |>.differentiableAt
        (hU_open.mem_nhds hxU))
        ((hqLin_cd.contDiffOn.comp (contDiffOn_const.prodMk contDiffOn_id)
        fun _ _ ↦ mem_univ _).differentiableOn one_ne_zero |>.differentiableAt
        (hU_open.mem_nhds hxU))
    have hconv_sub : directionalConvection ut ut x =
        directionalConvection ut udt x + directionalConvection ut uLint x := by
      have hdf1 := ((hudt_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        (hU_open.mem_nhds hxU)
      have hdf2 := ((huLint_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        (hU_open.mem_nhds hxU)
      rw [directionalConvection_apply, directionalConvection_apply, directionalConvection_apply,
        show ut = udt + uLint by ext z i; simp [ut, udt, uLint, ud], fderiv_add hdf1 hdf2]
      simp
    have hmom_u' : deriv (fun s ↦ u (s, x)) t + directionalConvection ut ut x -
        μ • Δ ut x + ∇ (fun y ↦ q (t, y)) x = 0 := hmom_u
    have hm_diff := congrArg₂ (· - ·) hmom_u' hmom_l
    rw [sub_zero] at hm_diff
    rw [hdt_sub, hlap_sub, hgrad_sub, ← sub_eq_zero, ← hm_diff, hconv_sub, smul_sub]
    abel
  let A (z : Vec2) : ℝ := -⟪∇ qdt z - μ • Δ udt z, udt z⟫_ℝ
  let B (z : Vec2) : ℝ := -⟪directionalConvection ut udt z, udt z⟫_ℝ
  let Cterm (z : Vec2) : ℝ := -⟪directionalConvection ut uLint z, udt z⟫_ℝ
  have hcA : ContinuousOn A NavierSlip.closedChannelStrip :=
    ((((InnerProductSpace.toDual ℝ Vec2).symm.continuous.comp_continuousOn
      (hqdt_cd.continuousOn_fderiv_of_isOpen hU_open le_rfl)).sub
      ((continuousOn_const (c := μ)).smul (NavierSlip.continuousOn_laplacian_of_contDiffOn
        hU_open (hudt_cd.fderiv_of_isOpen hU_open
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))))).inner
      hudt_cd.continuousOn).neg.mono hstrip
  have hc_conv (w : Vec2 → Vec2) (hw : ContDiffOn ℝ 2 w U_open) :
      ContinuousOn (fun z ↦ -⟪directionalConvection ut w z, udt z⟫_ℝ)
        NavierSlip.closedChannelStrip :=
    ((((funext fun z ↦ directionalConvection_apply ut w z :
      directionalConvection ut w = fun z ↦ fderiv ℝ w z (ut z)) ▸
      ((hw.continuousOn_fderiv_of_isOpen hU_open one_le_two).clm_apply
        hut_cd.continuousOn)).inner hudt_cd.continuousOn).neg).mono hstrip
  have hiA := NavierSlip.intervalIntegrable_iterated_of_continuousOn hL.le hcA
  have hiB := NavierSlip.intervalIntegrable_iterated_of_continuousOn hL.le (hc_conv udt hudt_cd)
  have hiC :=
    NavierSlip.intervalIntegrable_iterated_of_continuousOn hL.le (hc_conv uLint huLint_cd)
  have hsplit : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪deriv (fun s ↦ ud (s, NavierSlip.pt2 x₁ x₂)) t, udt (NavierSlip.pt2 x₁ x₂)⟫_ℝ) =
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, A (NavierSlip.pt2 x₁ x₂)) +
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, B (NavierSlip.pt2 x₁ x₂)) +
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L),
        ∫ x₂ in (-1 : ℝ)..1, Cterm (NavierSlip.pt2 x₁ x₂)) := by
    have hslice (x₁ : ℝ) (hx₁ : x₁ ∈ uIcc 0 (2 * Real.pi * L)) :
        (∫ x₂ in (-1 : ℝ)..1, ⟪deriv (fun s ↦ ud (s, NavierSlip.pt2 x₁ x₂)) t,
          udt (NavierSlip.pt2 x₁ x₂)⟫_ℝ) =
        (∫ x₂ in (-1 : ℝ)..1, A (NavierSlip.pt2 x₁ x₂)) +
        (∫ x₂ in (-1 : ℝ)..1, B (NavierSlip.pt2 x₁ x₂)) +
        (∫ x₂ in (-1 : ℝ)..1, Cterm (NavierSlip.pt2 x₁ x₂)) := by
      have hioo : (∫ x₂ in (-1 : ℝ)..1, ⟪deriv (fun s ↦ ud (s, NavierSlip.pt2 x₁ x₂)) t,
            udt (NavierSlip.pt2 x₁ x₂)⟫_ℝ) =
          ∫ x₂ in (-1 : ℝ)..1, (A (NavierSlip.pt2 x₁ x₂) + B (NavierSlip.pt2 x₁ x₂) +
            Cterm (NavierSlip.pt2 x₁ x₂)) := by
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun x₂ hx₂ ↦ ?_
        rw [hpde_pt _ (mem_channelStrip_iff.2 (by simpa using hx₂))]
        dsimp [A, B, Cterm]; simp only [inner_sub_left, inner_neg_left]; ring
      rw [hioo, intervalIntegral.integral_add ((hiA.1 x₁ hx₁).add (hiB.1 x₁ hx₁)) (hiC.1 x₁ hx₁),
        intervalIntegral.integral_add (hiA.1 x₁ hx₁) (hiB.1 x₁ hx₁)]
    rw [intervalIntegral.integral_congr hslice,
      intervalIntegral.integral_add (hiA.2.add hiB.2) hiC.2,
      intervalIntegral.integral_add hiA.2 hiB.2]
  have hA_le : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L),
      ∫ x₂ in (-1 : ℝ)..1, A (NavierSlip.pt2 x₁ x₂)) ≤
      Λ * NavierSlip.cellL2NormSq L udt := by
    have hibp := NavierSlip.periodicCell_stokes_ibp hL hU_open hstrip hudt_cd hqdt_cd hudt_div
      hudt_bc hqdt_per
    have hsharp := propSharpGrowthRate_periodicCell hL hμ hU_open hstrip hudt_cd
      (slabStrip_eq_channelStrip_de ▸ hudt_div) (isHorizontallyPeriodic_iff.2 fun x₁ x₂ ↦ by
        simpa [mkVec2_eq_pt2_de] using NavierSlip.isHorizPeriodic_iff.1 hudt_per x₁ x₂)
      (fun x₁ ↦ by
        have hs := (NavierSlip.isNavierSlipVelocity_iff.1 hudt_bc).2 x₁
        simpa [mkVec2_eq_pt2_de] using ⟨hs.1, hs.2.1⟩)
      hudt_mean hΛ_max
    have hcomp (i j : Fin 2) : ContinuousOn (fun x : Vec2 ↦
        ((fderiv ℝ udt x (EuclideanSpace.single j 1)) i) ^ 2) NavierSlip.closedChannelStrip :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        (((hudt_cd.fderiv_of_isOpen hU_open
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn.mono hstrip).clm_apply
          continuousOn_const)).pow 2
    have hfg : ContinuousOn (fun x : Vec2 ↦ ∑ i : Fin 2, ∑ j : Fin 2,
        ((fderiv ℝ udt x (EuclideanSpace.single j 1)) i) ^ 2) NavierSlip.closedChannelStrip := by
      simp only [Fin.sum_univ_two]
      exact ((hcomp 0 0).add (hcomp 0 1)).add ((hcomp 1 0).add (hcomp 1 1))
    rw [(NavierSlip.setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
      (by positivity) (NavierSlip.integrableOn_periodicCell_of_continuousOn L hfg)).1] at hsharp
    have hnegA : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          A (NavierSlip.pt2 x₁ x₂)) =
        -(∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪∇ qdt (NavierSlip.pt2 x₁ x₂) - μ • Δ udt (NavierSlip.pt2 x₁ x₂),
            udt (NavierSlip.pt2 x₁ x₂)⟫_ℝ) := by
      simp only [A, intervalIntegral.integral_neg]
    simp_rw [mkVec2_eq_pt2_de] at hsharp
    linarith [hnegA, hibp, hsharp]
  have hB_eq : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        B (NavierSlip.pt2 x₁ x₂)) = 0 := by
    have h0 := convective_self_orthogonal hL hU_open hstrip hut_cd hudt_cd hut_div hut_per
      hudt_per (fun x₁ ↦ ((NavierSlip.isNavierSlipVelocity_iff.1 hut_bc).2 x₁).1)
      (fun x₁ ↦ ((NavierSlip.isNavierSlipVelocity_iff.1 hut_bc).2 x₁).2.1)
    simp only [B, intervalIntegral.integral_neg, h0, neg_zero]
  have hC_le : 2 * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        Cterm (NavierSlip.pt2 x₁ x₂)) ≤
      Λ * NavierSlip.cellL2NormSq L udt +
        (1 / Λ) * (NavierSlip.cellL2Norm L (directionalConvection ut uLint)) ^ 2 := by
    let f := directionalConvection ut uLint
    have hf_eq : f = fun z ↦ fderiv ℝ uLint z (ut z) :=
      funext fun z ↦ directionalConvection_apply ut uLint z
    have hf_cont : ContinuousOn (fun z ↦ ‖f z‖ ^ 2) NavierSlip.closedChannelStrip :=
      (((hf_eq ▸ ((huLint_cd.continuousOn_fderiv_of_isOpen hU_open one_le_two).clm_apply
        hut_cd.continuousOn)).norm).pow 2).mono hstrip
    have hg_cont : ContinuousOn (fun z ↦ ‖udt z‖ ^ 2) NavierSlip.closedChannelStrip :=
      (hudt_cd.continuousOn.norm.pow 2).mono hstrip
    have hif := NavierSlip.intervalIntegrable_iterated_of_continuousOn hL.le hf_cont
    have hig := NavierSlip.intervalIntegrable_iterated_of_continuousOn hL.le hg_cont
    have hpt_bd (x₁ : ℝ) (hx₁ : x₁ ∈ uIcc 0 (2 * Real.pi * L)) :
        ∫ x₂ in (-1 : ℝ)..1, 2 * Cterm (NavierSlip.pt2 x₁ x₂) ≤
          Λ * (∫ x₂ in (-1 : ℝ)..1, ‖udt (NavierSlip.pt2 x₁ x₂)‖ ^ 2) +
            (1 / Λ) * (∫ x₂ in (-1 : ℝ)..1, ‖f (NavierSlip.pt2 x₁ x₂)‖ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hig.1 x₁ hx₁).const_mul Λ) ((hif.1 x₁ hx₁).const_mul _)]
      refine intervalIntegral.integral_mono_on (by norm_num) ((hiC.1 x₁ hx₁).const_mul 2)
        (((hig.1 x₁ hx₁).const_mul Λ).add ((hif.1 x₁ hx₁).const_mul _)) fun x₂ _ ↦ ?_
      have hcs : |Cterm (NavierSlip.pt2 x₁ x₂)| ≤
          ‖f (NavierSlip.pt2 x₁ x₂)‖ * ‖udt (NavierSlip.pt2 x₁ x₂)‖ := by
        dsimp [Cterm, f]; rw [abs_neg, ← Real.norm_eq_abs]; exact norm_inner_le_norm _ _
      have hyoung := sq_nonneg (Λ * ‖udt (NavierSlip.pt2 x₁ x₂)‖ - ‖f (NavierSlip.pt2 x₁ x₂)‖)
      have hy2 : 2 * (‖f (NavierSlip.pt2 x₁ x₂)‖ * ‖udt (NavierSlip.pt2 x₁ x₂)‖) ≤
          Λ * ‖udt (NavierSlip.pt2 x₁ x₂)‖ ^ 2 + (1 / Λ) * ‖f (NavierSlip.pt2 x₁ x₂)‖ ^ 2 :=
        le_of_mul_le_mul_left (by
          rw [mul_add, (by field_simp [hΛ_pos.ne'] :
            Λ * ((1 / Λ) * ‖f (NavierSlip.pt2 x₁ x₂)‖ ^ 2) = ‖f (NavierSlip.pt2 x₁ x₂)‖ ^ 2)]
          linarith [hyoung]) hΛ_pos
      linarith [(le_abs_self (Cterm (NavierSlip.pt2 x₁ x₂))).trans hcs]
    have houter := intervalIntegral.integral_mono_on (by positivity) (hiC.2.const_mul 2)
      ((hig.2.const_mul Λ).add (hif.2.const_mul (1 / Λ))) fun x₁ hx₁ ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact hpt_bd x₁ ((uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi * L)).symm ▸ hx₁)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hig.2.const_mul Λ)
      (hif.2.const_mul (1 / Λ)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at houter
    have hy_eq : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ‖udt (NavierSlip.pt2 x₁ x₂)‖ ^ 2) =
        NavierSlip.cellL2NormSq L udt := (NavierSlip.cellL2NormSq_apply L udt).symm
    have hf_eq2 : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ‖f (NavierSlip.pt2 x₁ x₂)‖ ^ 2) =
        (NavierSlip.cellL2Norm L f) ^ 2 := by
      rw [NavierSlip.cellL2Norm_apply, Real.sq_sqrt (NavierSlip.cellL2NormSq_nonneg hL.le f),
        NavierSlip.cellL2NormSq_apply]
    rwa [hy_eq, hf_eq2] at houter
  have hconv_ut_lin : NavierSlip.cellL2Norm L (directionalConvection ut uLint) ≤
      C_conv * NavierSlip.cellH2Norm L ut * (δ * Real.exp (Λ * t) * Ca_H2) := by
    have huLint_h2_eq : NavierSlip.cellH2Norm L uLint = δ * Real.exp (Λ * t) * Ca_H2 := by
      rw [show uLint = fun x ↦ (δ * Real.exp (Λ * t)) • v₀ x from funext (huLin_eq t),
        cellH2Norm_smul_paper L _ hv₀_h2, abs_of_pos (mul_pos hδ_pos (Real.exp_pos _))]
    exact (hconv hU_open hstrip hut_cd huLint_cd hut_per
      (NavierSlip.isNavierSlipVelocity_iff.1 huLint_bc).1).trans_eq (by rw [huLint_h2_eq])
  have hCa_eq : δ * Real.exp (Λ * t) * Ca_H2 = Ca * δ * modeEnvelope 1 c lam t := by
    simp only [modeEnvelope_apply, Finset.range_one, Finset.sum_singleton, c, lam,
      abs_of_pos hv₀_l2_pos, Ca]
    field_simp [hv₀_l2_pos.ne']
  have hCa_nn : 0 ≤ Ca := div_nonneg (NavierSlip.cellH2Norm_nonneg L v₀) hv₀_l2_pos.le
  have hconv_sq : (1 / Λ) * (NavierSlip.cellL2Norm L (directionalConvection ut uLint)) ^ 2 ≤
      ((1 / Λ) * (C_conv * (2 * C₂) * Ca) ^ 2) * (δ ^ 2) ^ 2 *
        (modeEnvelope 1 c2 lam2 t) ^ 2 := by
    have h1 : NavierSlip.cellL2Norm L (directionalConvection ut uLint) ≤
        (C_conv * (2 * C₂) * Ca) * (δ ^ 2 * (modeEnvelope 1 c lam t) ^ 2) := by
      calc NavierSlip.cellL2Norm L (directionalConvection ut uLint)
          ≤ C_conv * NavierSlip.cellH2Norm L ut * (δ * Real.exp (Λ * t) * Ca_H2) := hconv_ut_lin
        _ ≤ C_conv * (2 * C₂ * δ * modeEnvelope 1 c lam t) *
            (Ca * δ * modeEnvelope 1 c lam t) := by
          rw [hCa_eq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hh2_t hC_conv_pos.le)
            (mul_nonneg (mul_nonneg hCa_nn hδ_pos.le) (modeEnvelope_nonneg 1 c lam t))
        _ = (C_conv * (2 * C₂) * Ca) * (δ ^ 2 * (modeEnvelope 1 c lam t) ^ 2) := by ring
    have hrhs_nn : 0 ≤ (C_conv * (2 * C₂) * Ca) * (δ ^ 2 * (modeEnvelope 1 c lam t) ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg hC_conv_pos.le (mul_nonneg zero_le_two hC₂_pos.le))
        hCa_nn) (mul_nonneg (sq_nonneg δ) (sq_nonneg _))
    have h2 := (sq_le_sq₀ (NavierSlip.cellL2Norm_nonneg L _) hrhs_nn).2 h1
    have hm_eq : (modeEnvelope 1 c lam t) ^ 2 = modeEnvelope 1 c2 lam2 t := by
      simp only [modeEnvelope_apply, Finset.range_one, Finset.sum_singleton, c, lam, c2, lam2,
        abs_of_pos hv₀_l2_pos, abs_of_pos (sq_pos_of_pos hv₀_l2_pos), mul_pow,
        ← Real.exp_nat_mul]
      congr 2; ring_nf
    rw [hm_eq, mul_pow, mul_pow] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / Λ)
    linarith
  rw [hsplit, hB_eq]; linarith

end Papers.arxiv_2512_23946
