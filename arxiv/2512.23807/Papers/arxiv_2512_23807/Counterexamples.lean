module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Zank, "A note on the space-time
variational formulation for the wave equation with source term in $L^2(Q)$", arXiv:2512.23807
(arXiv:2512.23807v2), https://arxiv.org/abs/2512.23807. Original paper copyright (c) 2026 Marco
Zank, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2512_23807.H1InfSupCounterexample

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Counterexample: $H^1_{0;0,}(Q;\square) \not\subset H^2(0, T; L^2(\Omega))$ and $H^2(Q)$

This module formalizes the $H^2$-non-regularity counterexample of Marco Zank (`arXiv:2512.23807v2`,
Section 3, lines 227–284):

Defines `HasSecondWeakTimeDeriv` ($\partial_{tt} u \in L^2(Q)$), proves that every $u \in H^1(Q)$
admitting an $H^2(Q) = W^{2,2}(Q)$ representative satisfies `HasSecondWeakTimeDeriv u`,
constructs the modal Fourier series
$u(x, t) = \sum_{j=0}^\infty \kappa_j^{-d/4-1/2} \phi_j(x) v_j(t) \in H^1_{0;0,}(Q;\square)$
(`zankCounterexampleBox`), and proves $\partial_{tt} u \notin L^2(Q)$, establishing
$H^1_{0;0,}(Q;\square) \not\subset H^2(0, T; L^2(\Omega))$ and
$H^1_{0;0,}(Q;\square) \not\subset H^2(Q)$.

## Main declarations

* `Papers.«arxiv-2512.23807».HasSecondWeakTimeDeriv`,
  `Papers.«arxiv-2512.23807».hasSecondWeakTimeDeriv_of_mem_h2Cylinder`: weak second time derivative
  $\partial_{tt} u \in L^2(Q)$ and its automatic existence for $H^2(Q)$ functions.
* `Papers.«arxiv-2512.23807».zankCounterexampleBox`,
  `Papers.«arxiv-2512.23807».not_hasSecondWeakTimeDeriv_zankCounterexample`: Fourier series
  counterexample $u \in H^1_{0;0,}(Q;\square)$ with $\partial_{tt} u \notin L^2(Q)$.
* `Papers.«arxiv-2512.23807».exists_h1BoxSpace_not_hasSecondWeakTimeDeriv`,
  `Papers.«arxiv-2512.23807».exists_h1BoxSpace_not_mem_h2Cylinder`: non-inclusion theorems
  $H^1_{0;0,}(Q;\square) \not\subset H^2(0, T; L^2(\Omega))$ and
  $H^1_{0;0,}(Q;\square) \not\subset H^2(Q)$.

## Source correspondence

Corresponds to `zank.tex` (`arXiv:2512.23807v2`):
* Section 3, non-inclusion theorem (lines 227–284): `HasSecondWeakTimeDeriv`,
  `hasSecondWeakTimeDeriv_of_mem_h2Cylinder`, `zankCounterexampleBox`,
  `not_hasSecondWeakTimeDeriv_zankCounterexample`,
  `exists_h1BoxSpace_not_hasSecondWeakTimeDeriv`, `exists_h1BoxSpace_not_mem_h2Cylinder`.

-/

public section

noncomputable section

namespace Papers.arxiv_2512_23807

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Interval Topology

section NonH2Regularity

section SecondTimeDeriv

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

/-- Existence of a weak second temporal derivative $\partial_{tt} u \in L^2(Q)$ for
$u \in H^1(Q)$, representing $u \in H^2(0, T; L^2(\Omega))$. -/
def HasSecondWeakTimeDeriv (u : H1Cylinder Omega T) : Prop :=
  ∃ g_tt : L2Cylinder Omega T,
    HasWeakLineDerivOn volume (spaceTimeCylinder Omega T) (cylDt u) g_tt (timeUnitVec d)

/-- Every function $u \in H^1(Q)$ admitting an $H^2(Q) = W^{2,2}(Q)$ representative
possesses a weak second time derivative $\partial_{tt} u \in L^2(Q)$. -/
theorem hasSecondWeakTimeDeriv_of_mem_h2Cylinder {u : H1Cylinder Omega T}
    (hU : ∃ U : H2Cylinder Omega T, Wkp.firstOrder 1 U = u) :
    HasSecondWeakTimeDeriv u := by
  obtain ⟨U, rfl⟩ := hU
  have hweak_f := Wkp.hasWeakFDerivOn_iteratedGradient 0 U
  rw [← Wkp.gradient_firstOrder_one U] at hweak_f
  let evalProj :
      (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) →L[ℝ] ℝ :=
    (temporalDerivProjCLM d).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (d + 1))) (timeUnitVec d))
  refine ⟨evalProj.compLpL 2 _ (Wkp.iteratedGradient 1 U), ?_⟩
  have hdt_ae : (fun p ↦ temporalDerivProjCLM d (W1p.gradient (Wkp.firstOrder 1 U) p)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set _)]
      (cylDt (Wkp.firstOrder 1 U) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :=
    (cylDt_apply_ae (Wkp.firstOrder 1 U)).mono fun p hp ↦ by
      simp only [temporalDerivProjCLM_apply, hp]
  refine (((hweak_f.hasWeakLineDerivOn (timeUnitVec d)).clm_comp
    (temporalDerivProjCLM d)).congr_ae hdt_ae).congr_ae_deriv ?_
  exact (evalProj.coeFn_compLpL (Wkp.iteratedGradient 1 U)).mono fun _ hp ↦ hp.symm

end SecondTimeDeriv

section ZankCounterexample

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}

private lemma integral_Ioo_mul_deriv_eq_neg_integral_deriv_mul {T : ℝ} (hT : 0 < T)
    {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hbdr : u T * v T - u 0 * v 0 = 0) :
    ∫ t in Ioo 0 T, u t * deriv v t = -∫ t in Ioo 0 T, deriv u t * v t := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ ↦ ((hu.differentiable one_ne_zero).differentiableAt (x := t)).hasDerivAt)
    (fun t _ ↦ ((hv.differentiable one_ne_zero).differentiableAt (x := t)).hasDerivAt)
    ((hu.continuous_deriv le_rfl).intervalIntegrable 0 T)
    ((hv.continuous_deriv le_rfl).intervalIntegrable 0 T)
  rw [hbdr, zero_sub, intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hibp
  exact hibp

private lemma contDiff_cylCoord_const_snd (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ cylCoord x t) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ cylCoord x 0
        map_add' := fun x y ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        map_smul' := fun c x ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }
      1 fun x ↦ by
        rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_castSucc]; simp
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ cylCoord x t) = fun x ↦ L x + t • timeUnitVec d from
    funext fun x ↦ by dsimp only [L]; rw [LinearMap.mkContinuous_apply]; simp]
  exact L.contDiff.add contDiff_const

private lemma contDiff_cylCoord_const_fst (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ cylCoord x t) := by
  have heq : (fun t : ℝ ↦ cylCoord x t) = fun t ↦ cylCoord x 0 + t • timeUnitVec d :=
    funext fun t ↦ by ext i; refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> simp [timeUnitVec_def]
  rw [heq]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma continuous_cylCoord_prod :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ cylCoord q.1 q.2) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ cylCoord q.1 q.2) =
      fun q ↦ cylCoord q.1 0 + q.2 • timeUnitVec d :=
    funext fun ⟨x, t⟩ ↦ by
      ext i; refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> simp [timeUnitVec_def]
  rw [heq]
  exact ((contDiff_cylCoord_const_snd 0).continuous.comp continuous_fst).add
    (continuous_snd.smul continuous_const)

private lemma pull_cylSpacePart_ae {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ψ₁ =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] ψ₂) :
    (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ ψ₁ (cylSpacePart p)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ ψ₂ (cylSpacePart p) := by
  have hpre : (cylCoordMeasurableEquiv d) ⁻¹'
      (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      (Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T := by
    ext ⟨x, t⟩; simp [cylCoordMeasurableEquiv_apply]
  have hmp := ((measurePreserving_cylCoordMeasurableEquiv d).restrict_preimage_emb
    (cylCoordMeasurableEquiv d).measurableEmbedding
    (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))).symm
  rw [hpre] at hmp
  have hae_s : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ψ₁ q.1) =ᵐ[
      volume.restrict ((Omega : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Ioo 0 T)] fun q ↦ ψ₂ q.1 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Measure.quasiMeasurePreserving_fst.ae_eq_comp hψ
  filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hae_s] with p hp
  have hsymm : (cylCoordMeasurableEquiv d).symm p = (cylSpacePart p, cylTimePart p) := by
    apply (cylCoordMeasurableEquiv d).injective
    rw [MeasurableEquiv.apply_symm_apply, cylCoordMeasurableEquiv_apply,
      cylCoord_cylSpacePart_cylTimePart]
  simpa only [Function.comp_apply, hsymm] using hp

private lemma lineDeriv_cylCoord_timeUnitVec (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lineDeriv ℝ g (cylCoord x t) (timeUnitVec d) = deriv (fun s ↦ g (cylCoord x s)) t := by
  have heq : (fun s : ℝ ↦ g (cylCoord x t + s • timeUnitVec d)) =
      fun s ↦ (fun r ↦ g (cylCoord x r)) (s + t) :=
    funext fun s ↦ by rw [cylCoord_add_smul_timeUnitVec, add_comm t s]
  rw [lineDeriv, heq]
  exact (deriv_comp_add_const (fun s ↦ g (cylCoord x s)) t 0).trans (by rw [zero_add])

private lemma lineDeriv_cylCoord_spaceUnitVec (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    lineDeriv ℝ g (cylCoord x t) (spaceUnitVec d i) =
      lineDeriv ℝ (fun y ↦ g (cylCoord y t)) x (EuclideanSpace.single i 1) := by
  rw [lineDeriv, lineDeriv]
  congr 1; funext s; rw [cylCoord_add_smul_spaceUnitVec]

private lemma contDiff_hasCompactSupport_second_lineDeriv {m : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin m))} (ψ : 𝓓(U, ℝ)) (v : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p ↦ lineDeriv ℝ (fun q ↦ lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin m) → ℝ) q v) p v) ∧
    HasCompactSupport
      (fun p ↦ lineDeriv ℝ (fun q ↦ lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin m) → ℝ) q v) p v) := by
  let g : EuclideanSpace ℝ (Fin m) → ℝ := ψ
  have h1 : (fun q ↦ lineDeriv ℝ g q v) = fun q ↦ fderiv ℝ g q v :=
    funext fun q ↦ (ψ.contDiff.differentiable (by simp) q).lineDeriv_eq_fderiv
  have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (fun q ↦ lineDeriv ℝ g q v) := by
    rw [h1]; exact (ψ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have h2 : (fun p ↦ lineDeriv ℝ (fun q ↦ lineDeriv ℝ g q v) p v) =
      fun p ↦ fderiv ℝ (fun q ↦ lineDeriv ℝ g q v) p v :=
    funext fun p ↦ (hcd1.differentiable (by simp) p).lineDeriv_eq_fderiv
  refine ⟨by rw [h2]; exact (hcd1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const,
    HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun p hp ↦ ?_⟩
  by_contra hnot
  have hU : IsOpen ((tsupport g)ᶜ) := (isClosed_tsupport g).isOpen_compl
  have h0 : ∀ q ∈ (tsupport g)ᶜ, lineDeriv ℝ g q v = 0 := fun q hq ↦ by
    have hcont : Continuous (fun t : ℝ ↦ q + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), q + t • v ∈ (tsupport g)ᶜ :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hq)
    have hev : (fun t : ℝ ↦ g (q + t • v)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
      hmem.mono fun _ ht ↦ image_eq_zero_of_notMem_tsupport ht
    rw [lineDeriv, hev.deriv_eq, deriv_const]
  have hcont2 : Continuous (fun t : ℝ ↦ p + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem2 : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • v ∈ (tsupport g)ᶜ :=
    hcont2.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hnot)
  have hev2 : (fun t : ℝ ↦ lineDeriv ℝ g (p + t • v) v) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
    hmem2.mono fun _ ht ↦ h0 _ ht
  change deriv (fun t : ℝ ↦ lineDeriv ℝ g (p + t • v) v) 0 ≠ 0 at hp
  rw [hev2.deriv_eq, deriv_const] at hp; exact hp rfl

private def sliceTimeTestFunction (φ : 𝓓(spaceTimeCylinder Omega T, ℝ)) (t : ℝ) :
    𝓓(Omega, ℝ) where
  toFun x := (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t)
  contDiff' := φ.contDiff.comp (contDiff_cylCoord_const_snd t)
  hasCompactSupport' := by
    have hsub : tsupport (fun x : EuclideanSpace ℝ (Fin d) ↦
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t)) ⊆
        spatialGradProjCLM d '' tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) := by
      intro x hx
      have hmem : cylCoord x t ∈ tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :=
        closure_minimal (preimage_mono (subset_tsupport _))
          ((isClosed_tsupport _).preimage (contDiff_cylCoord_const_snd t).continuous) hx
      refine ⟨cylCoord x t, hmem, ?_⟩
      rw [spatialGradProjCLM_apply, cylSpacePart_cylCoord]
    exact HasCompactSupport.of_support_subset_isCompact
      (φ.hasCompactSupport.isCompact.image (spatialGradProjCLM d).continuous)
      ((subset_tsupport _).trans hsub)
  tsupport_subset' := by
    intro x hx
    have hmem : cylCoord x t ∈ tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :=
      closure_minimal (preimage_mono (subset_tsupport _))
        ((isClosed_tsupport _).preimage (contDiff_cylCoord_const_snd t).continuous) hx
    have hcyl := (mem_spaceTimeCylinder_iff Omega T (cylCoord x t)).1 (φ.tsupport_subset hmem)
    rw [cylSpacePart_cylCoord] at hcyl; exact SetLike.mem_coe.2 hcyl.1

private lemma integral_b_mul_laplacian_testFunction
    (u_j : H10Spatial Omega) (b_j : L2Spatial Omega) (kappa_j : ℝ)
    (hu_val : W1p.value (u_j : W1p volume Omega 2) = b_j)
    (hu_eig : ∀ ψ : H10Spatial Omega, dirichletBilin u_j ψ = kappa_j * dirichletL2Inner u_j ψ)
    (ψ₀ : 𝓓(Omega, ℝ)) :
    -∑ i : Fin d, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), b_j x * lineDeriv ℝ
        (fun y ↦ lineDeriv ℝ (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ) y (EuclideanSpace.single i 1))
        x (EuclideanSpace.single i 1) =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        b_j x * (kappa_j * (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
  let gu := W1p.gradient (u_j : W1p volume Omega 2)
  let gψ := gradient (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
  let ψ_h10 : H10Spatial Omega :=
    ⟨W1p.ofTestFunctionₗ volume Omega 2 ψ₀, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ₀⟩
  have hgrad0 : (W1p.gradient (ψ_h10 : W1p volume Omega 2) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))] gψ := by
    change (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ₀) : _ → _) =ᵐ[_] _
    rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae 2 ψ₀
  have hterm : ∀ i : Fin d, -∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), b_j x * lineDeriv ℝ
      (fun y ↦ lineDeriv ℝ (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ) y (EuclideanSpace.single i 1))
      x (EuclideanSpace.single i 1) =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), (gu x).ofLp i * (gψ x).ofLp i := fun i ↦ by
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    let g_i : 𝓓(Omega, ℝ) := TestFunction.lineDerivCLM ℝ ei ψ₀
    have hg_apply : ∀ y, (g_i : EuclideanSpace ℝ (Fin d) → ℝ) y =
        lineDeriv ℝ (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ) y ei := fun _ ↦
      TestFunction.lineDerivCLM_apply_of_le (by simp)
    have hibp := ((W1p.hasWeakFDerivOn (u_j : W1p volume Omega 2)).hasWeakLineDerivOn
      ei).integral_lineDeriv_smul_eq_neg_integral_smul g_i
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul g_i ei,
      ← setIntegral_smul_eq_integral_smul g_i] at hibp
    have h1 : ∫ x in (Omega : Set _),
        lineDeriv ℝ (g_i : _ → ℝ) x ei • W1p.value (u_j : W1p volume Omega 2) x =
        ∫ x in (Omega : Set _),
          b_j x * lineDeriv ℝ (fun y ↦ lineDeriv ℝ (ψ₀ : _ → ℝ) y ei) x ei :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [show (g_i : _ → ℝ) = fun y ↦ lineDeriv ℝ (ψ₀ : _ → ℝ) y ei from
          funext hg_apply, hu_val, smul_eq_mul, mul_comm])
    have h2 : ∫ x in (Omega : Set _), (g_i : _ → ℝ) x • innerSL ℝ (gu x) ei =
        ∫ x in (Omega : Set _), (gu x).ofLp i * (gψ x).ofLp i := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
      have hgrad_ei : (gψ x).ofLp i = lineDeriv ℝ (ψ₀ : _ → ℝ) x ei := by
        rw [(ψ₀.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
          ← InnerProductSpace.toDual_symm_apply]
        have hinner : ⟪gψ x, ei⟫_ℝ = (gψ x).ofLp i := by
          dsimp only [ei]; rw [PiLp.inner_apply]; simp
        simpa [gψ, gradient] using hinner.symm
      have hu_ei : innerSL ℝ (gu x) ei = (gu x).ofLp i := by
        dsimp only [ei]; rw [innerSL_apply_apply, PiLp.inner_apply]; simp
      rw [hg_apply x, ← hgrad_ei, hu_ei, smul_eq_mul, mul_comm]
    change ∫ x in (Omega : Set _),
        lineDeriv ℝ (g_i : _ → ℝ) x ei • W1p.value (u_j : W1p volume Omega 2) x =
      -∫ x in (Omega : Set _), (g_i : _ → ℝ) x • innerSL ℝ (gu x) ei at hibp
    rw [h1, h2] at hibp; linarith
  have hint_term : ∀ i : Fin d, Integrable (fun x ↦ (gu x).ofLp i * (gψ x).ofLp i)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) := fun i ↦
    (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp'
      (Lp.memLp (W1p.gradient (u_j : W1p volume Omega 2)))).ae_eq
      (Eventually.of_forall fun _ ↦ by simp [gu])).integrable_mul
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp'
        ((Lp.memLp (W1p.gradient (ψ_h10 : W1p volume Omega 2))).ae_eq hgrad0)).ae_eq
        (Eventually.of_forall fun _ ↦ by simp))
  have hint_sum : (∑ i : Fin d, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        (gu x).ofLp i * (gψ x).ofLp i) =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), ⟪gu x, gψ x⟫_ℝ := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
      simp_rw [mul_comm])
  rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun i _ ↦ hterm i, hint_sum]
  have hbil : (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), ⟪gu x, gψ x⟫_ℝ) =
      dirichletBilin u_j ψ_h10 := by
    rw [dirichletBilin_eq_setIntegral]
    exact integral_congr_ae (hgrad0.mono fun _ hx ↦ by dsimp only [gu, gψ] at hx ⊢; rw [← hx])
  rw [hbil, hu_eig ψ_h10, dirichletL2Inner_eq_setIntegral, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega) (p := 2) ψ₀]
    with x hx
  rw [hu_val, hx]; ring

private lemma integrable_b_mul_cylCoord_compact
    (b_j : L2Spatial Omega) (ζ : ℝ → ℝ) (hζ : Continuous ζ)
    {Φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hΦ_cont : Continuous Φ) (hΦ_cs : HasCompactSupport Φ) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        b_j q.1 * (ζ q.2 * Φ (cylCoord q.1 q.2)))
      ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T))) := by
  let h : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦ ζ q.2 * Φ (cylCoord q.1 q.2)
  have hh_cont : Continuous h :=
    (hζ.comp continuous_snd).mul (hΦ_cont.comp continuous_cylCoord_prod)
  have heq_inv : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ (cylSpacePart p, cylTimePart p)) =
      fun p ↦ (spatialGradProjCLM d p, temporalDerivProjCLM d p) :=
    funext fun p ↦ by simp [spatialGradProjCLM_apply, temporalDerivProjCLM_apply]
  have hinv_cont : Continuous (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      (cylSpacePart p, cylTimePart p)) := by
    rw [heq_inv]; exact (spatialGradProjCLM d).continuous.prodMk (temporalDerivProjCLM d).continuous
  have hh_cs : HasCompactSupport h := HasCompactSupport.of_support_subset_isCompact
    (hΦ_cs.image hinv_cont) fun ⟨x, t⟩ hxt ↦
      ⟨cylCoord x t, subset_tsupport _ (right_ne_zero_of_mul hxt), by simp [cylSpacePart_cylCoord]⟩
  obtain ⟨C, hC⟩ := hh_cont.bounded_above_of_compact_support hh_cs
  let KX : Set (EuclideanSpace ℝ (Fin d)) := (spatialGradProjCLM d) '' tsupport Φ
  have hKX_comp : IsCompact KX := hΦ_cs.image (spatialGradProjCLM d).continuous
  have hb_dom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖b_j x‖ * KX.indicator (fun _ ↦ C) x)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp b_j).norm.integrable_mul (memLp_indicator_const 2
      hKX_comp.measurableSet.nullMeasurableSet C (Or.inr hKX_comp.measure_lt_top.ne))
  have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioo 0 T)) :=
    integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)
  have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ‖b_j q.1‖ * KX.indicator (fun _ ↦ C) q.1)
      ((volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))).prod
        (volume.restrict (Ioo 0 T))) := by
    simpa only [mul_one] using hb_dom.mul_prod hconst
  refine hdom.mono' (((Lp.aestronglyMeasurable b_j).comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst).mul hh_cont.aestronglyMeasurable)
    (Eventually.of_forall fun ⟨x, t⟩ ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, abs_mul]
  by_cases hxt : ζ t * Φ (cylCoord x t) = 0
  · rw [hxt, abs_zero, mul_zero]
    exact mul_nonneg (norm_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ (norm_nonneg (h 0)).trans (hC 0)) x)
  · have hx_mem : x ∈ KX := ⟨cylCoord x t, subset_tsupport _ (right_ne_zero_of_mul hxt),
      by simp [spatialGradProjCLM_apply]⟩
    rw [Set.indicator_of_mem hx_mem]
    exact mul_le_mul_of_nonneg_left (by simpa only [h, Real.norm_eq_abs] using hC (x, t))
      (abs_nonneg _)

private lemma hasZeroInitVelocity_zankMode (hT : 0 < T)
    (u_j : H10Spatial Omega) (b_j : L2Spatial Omega) {kappa_j : ℝ} (hkappa_j : 0 < kappa_j)
    (hu_val : W1p.value (u_j : W1p volume Omega 2) = b_j)
    (hu_eig : ∀ ψ : H10Spatial Omega, dirichletBilin u_j ψ = kappa_j * dirichletL2Inner u_j ψ) :
    HasZeroInitVelocity
      (ofSpatialTemporal (T := T) u_j (zankMode kappa_j) (contDiff_zankMode kappa_j))
      (cylVal (ofSpatialTemporal (T := T) u_j
        (fun t ↦ 2 * Real.sin (Real.sqrt kappa_j * t)) (by fun_prop))) := by
  let u_init : H11InitZero Omega T :=
    ⟨⟨ofSpatialTemporal (T := T) u_j (zankMode kappa_j) (contDiff_zankMode kappa_j),
      mem_h11InitZeroSubmodule_ofSpatialTemporal hT u_j (zankMode kappa_j)
        (contDiff_zankMode kappa_j) (zankMode_zero kappa_j)⟩⟩
  have hsol : IsWaveH1Solution (cylVal (ofSpatialTemporal (T := T) u_j
      (fun t ↦ 2 * Real.sin (Real.sqrt kappa_j * t)) (by fun_prop))) u_init := by
    rw [isWaveH1Solution_iff]; intro w; rw [aH1_def, H11InitZero.toH1_mk]
    let v_j := zankMode kappa_j
    let g_j : ℝ → ℝ := fun t ↦ 2 * Real.sin (Real.sqrt kappa_j * t)
    have hv_cd : ContDiff ℝ 1 v_j := contDiff_zankMode kappa_j
    have hg_cd : ContDiff ℝ 1 g_j := by dsimp only [g_j]; fun_prop
    rw [inner_cylDt_ofSpatialTemporal_basis w.toH1 u_j b_j hu_val v_j hv_cd,
      inner_cylGradX_ofSpatialTemporal_eigen w.hasZeroLateralTrace u_j b_j kappa_j hu_val
        hu_eig v_j hv_cd,
      inner_cylVal_ofSpatialTemporal_basis (cylVal w.toH1) u_j b_j hu_val g_j hg_cd]
    have hv_d1 : ContDiff ℝ 1 (deriv v_j) := by rw [funext (deriv_zankMode kappa_j)]; fun_prop
    have hibp := integral_cylTimeCoeff_cylVal_mul_deriv_eq_neg hT w.hasZeroTermTrace b_j
      hv_d1 (deriv_zankMode_zero kappa_j)
    have h1 := integrableOn_cylTimeCoeff_mul_continuous (cylVal w.toH1) b_j
      (show Continuous (deriv (deriv v_j)) by rw [funext (deriv_deriv_zankMode kappa_j)]; fun_prop)
    have h2 : IntegrableOn (fun t ↦ kappa_j * cylTimeCoeff (cylVal w.toH1) b_j t * v_j t)
        (Ioo 0 T) volume :=
      (integrableOn_cylTimeCoeff_mul_continuous (cylVal w.toH1) b_j
        ((continuous_const (y := kappa_j)).mul hv_cd.continuous)).congr
        (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
    have hint_eq : (∫ t in Ioo 0 T, cylTimeCoeff (cylVal w.toH1) b_j t * g_j t) =
        (∫ t in Ioo 0 T, cylTimeCoeff (cylVal w.toH1) b_j t * deriv (deriv v_j) t) +
        (∫ t in Ioo 0 T, kappa_j * cylTimeCoeff (cylVal w.toH1) b_j t * v_j t) := by
      rw [← integral_add h1 h2]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by
        dsimp only [v_j, g_j]; rw [← deriv_deriv_zankMode_add_mul hkappa_j t]; ring)
    rw [hint_eq, hibp]
  simpa only [u_init, H11InitZero.toH1_mk] using hasZeroInitVelocity_of_isWaveH1Solution hT hsol

private lemma hasDistributionalWaveOp_zankMode (hT : 0 < T)
    (u_j : H10Spatial Omega) (b_j : L2Spatial Omega) {kappa_j : ℝ} (hkappa_j : 0 < kappa_j)
    (hu_val : W1p.value (u_j : W1p volume Omega 2) = b_j)
    (hu_eig : ∀ ψ : H10Spatial Omega, dirichletBilin u_j ψ = kappa_j * dirichletL2Inner u_j ψ) :
    HasDistributionalWaveOp
      (ofSpatialTemporal (T := T) u_j (zankMode kappa_j) (contDiff_zankMode kappa_j))
      (cylVal (ofSpatialTemporal (T := T) u_j
        (fun t ↦ 2 * Real.sin (Real.sqrt kappa_j * t)) (by fun_prop))) := by
  rw [hasDistributionalWaveOp_iff]; intro φ
  let v_j := zankMode kappa_j
  let g_j : ℝ → ℝ := fun t ↦ 2 * Real.sin (Real.sqrt kappa_j * t)
  let μX := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))
  let μT := volume.restrict (Ioo 0 T)
  have hv_cont : Continuous v_j := (contDiff_zankMode (n := 1) kappa_j).continuous
  have hv2_cont : Continuous (deriv (deriv v_j)) := by
    rw [funext (deriv_deriv_zankMode kappa_j)]; fun_prop
  have hlhs_prod : (∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      cylVal (ofSpatialTemporal (T := T) u_j v_j (contDiff_zankMode kappa_j)) p * testWaveOp φ p) =
      ∫ q : EuclideanSpace ℝ (Fin d) × ℝ,
        b_j q.1 * v_j q.2 * testWaveOp φ (cylCoord q.1 q.2) ∂(μX.prod μT) := by
    have hae := cylVal_ofSpatialTemporal_ae (T := T) u_j v_j (contDiff_zankMode kappa_j)
    rw [hu_val] at hae
    rw [integral_congr_ae (hae.mono fun _ hp ↦ by rw [hp]),
      setIntegral_spaceTimeCylinder_eq_prod, parabolicCylinderMeasure_def]
    exact integral_congr_ae (Eventually.of_forall fun ⟨x, t⟩ ↦ by
      dsimp only; rw [cylSpacePart_cylCoord, cylTimePart_cylCoord])
  have hrhs_prod : (∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      cylVal (ofSpatialTemporal (T := T) u_j g_j (by fun_prop)) p * (φ : _ → ℝ) p) =
      ∫ q : EuclideanSpace ℝ (Fin d) × ℝ, b_j q.1 * g_j q.2 *
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2) ∂(μX.prod μT) := by
    have hae := cylVal_ofSpatialTemporal_ae (T := T) u_j g_j (by fun_prop)
    rw [hu_val] at hae
    rw [integral_congr_ae (hae.mono fun _ hp ↦ by rw [hp]),
      setIntegral_spaceTimeCylinder_eq_prod, parabolicCylinderMeasure_def]
    exact integral_congr_ae (Eventually.of_forall fun ⟨x, t⟩ ↦ by
      dsimp only; rw [cylSpacePart_cylCoord, cylTimePart_cylCoord])
  let P₁ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦
    b_j q.1 * (v_j q.2 * deriv (fun s ↦ deriv (fun r ↦
      (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 r)) s) q.2)
  let P₂ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦
    b_j q.1 * (v_j q.2 * ∑ i : Fin d, lineDeriv ℝ
      (fun y ↦ lineDeriv ℝ (sliceTimeTestFunction φ q.2 : EuclideanSpace ℝ (Fin d) → ℝ) y
        (EuclideanSpace.single i 1)) q.1 (EuclideanSpace.single i 1))
  have ht_eq : ∀ x t, lineDeriv ℝ
      (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r (timeUnitVec d))
      (cylCoord x t) (timeUnitVec d) = deriv (fun s ↦ deriv (fun r ↦
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x r)) s) t := fun x t ↦ by
    rw [lineDeriv_cylCoord_timeUnitVec]; congr 1
    exact funext fun s ↦ lineDeriv_cylCoord_timeUnitVec _ x s
  have hs_eq : ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d), lineDeriv ℝ
      (fun r ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) r (spaceUnitVec d i))
      (cylCoord x t) (spaceUnitVec d i) = lineDeriv ℝ (fun y ↦ lineDeriv ℝ
        (sliceTimeTestFunction φ t : EuclideanSpace ℝ (Fin d) → ℝ) y (EuclideanSpace.single i 1))
        x (EuclideanSpace.single i 1) := fun x t i ↦ by
    rw [lineDeriv_cylCoord_spaceUnitVec]; congr 1
    exact funext fun y ↦ lineDeriv_cylCoord_spaceUnitVec _ y t i
  have hwave_split : ∀ q : EuclideanSpace ℝ (Fin d) × ℝ,
      b_j q.1 * v_j q.2 * testWaveOp φ (cylCoord q.1 q.2) = P₁ q - P₂ q := fun ⟨x, t⟩ ↦ by
    dsimp only [P₁, P₂]; rw [testWaveOp_def, ht_eq, Finset.sum_congr rfl fun i _ ↦ hs_eq x t i]
    ring
  have hP₁_int : Integrable P₁ (μX.prod μT) := by
    have hdt2 := contDiff_hasCompactSupport_second_lineDeriv φ (timeUnitVec d)
    exact (integrable_b_mul_cylCoord_compact b_j v_j hv_cont hdt2.1.continuous hdt2.2).congr
      (Eventually.of_forall fun ⟨x, t⟩ ↦ by dsimp only [P₁]; rw [ht_eq])
  have hP₂_int : Integrable P₂ (μX.prod μT) := by
    have hP₂_eq : P₂ = fun q ↦ ∑ i : Fin d, b_j q.1 * (v_j q.2 * lineDeriv ℝ
        (fun r ↦ lineDeriv ℝ (φ : _ → ℝ) r (spaceUnitVec d i))
        (cylCoord q.1 q.2) (spaceUnitVec d i)) := funext fun ⟨x, t⟩ ↦ by
      dsimp only [P₂]
      rw [Finset.sum_congr rfl fun i _ ↦ (hs_eq x t i).symm, Finset.mul_sum, Finset.mul_sum]
    rw [hP₂_eq]; refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hds2 := contDiff_hasCompactSupport_second_lineDeriv φ (spaceUnitVec d i)
    exact integrable_b_mul_cylCoord_compact b_j v_j hv_cont hds2.1.continuous hds2.2
  have hQ₁_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      b_j q.1 * (deriv (deriv v_j) q.2 *
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2))) (μX.prod μT) :=
    integrable_b_mul_cylCoord_compact b_j (deriv (deriv v_j)) hv2_cont
      φ.contDiff.continuous φ.hasCompactSupport
  have hQ₂_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      b_j q.1 * ((kappa_j * v_j q.2) *
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2))) (μX.prod μT) :=
    integrable_b_mul_cylCoord_compact b_j (fun t ↦ kappa_j * v_j t)
      (continuous_const.mul hv_cont) φ.contDiff.continuous φ.hasCompactSupport
  have hQ₁ : (∫ q, P₁ q ∂(μX.prod μT)) =
      ∫ q : EuclideanSpace ℝ (Fin d) × ℝ, b_j q.1 * (deriv (deriv v_j) q.2 *
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2)) ∂(μX.prod μT) := by
    rw [integral_prod P₁ hP₁_int, integral_prod _ hQ₁_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [P₁]; rw [integral_const_mul, integral_const_mul]; congr 1
    let η_x : ℝ → ℝ := fun t ↦ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord x t)
    have hη_cd : ContDiff ℝ 2 η_x :=
      (φ.contDiff.of_le (by simp)).comp ((contDiff_cylCoord_const_fst x).of_le (by simp))
    have hη_d2 : ContDiff ℝ 1 (deriv η_x) := by
      rw [show deriv η_x = fun s ↦ fderiv ℝ η_x s 1 from funext fun _ ↦ rfl]
      exact (hη_cd.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
    have hη_bdr : η_x T = 0 ∧ deriv η_x T = 0 := by
      have hnot : cylCoord x T ∉ tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) := fun hm ↦ by
        have hmem := (mem_spaceTimeCylinder_iff Omega T (cylCoord x T)).1 (φ.tsupport_subset hm)
        simp at hmem
      have hU : IsOpen (tsupport (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ))ᶜ :=
        (isClosed_tsupport _).isOpen_compl
      have hcont : Continuous (fun t : ℝ ↦ cylCoord x t) :=
        (contDiff_cylCoord_const_fst x).continuous
      have hmem : ∀ᶠ s in 𝓝 T, cylCoord x s ∈ (tsupport (φ : _ → ℝ))ᶜ :=
        hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hnot)
      have hev : η_x =ᶠ[𝓝 T] fun _ ↦ (0 : ℝ) :=
        hmem.mono fun _ hs ↦ image_eq_zero_of_notMem_tsupport (f := (φ : _ → ℝ)) hs
      exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq, deriv_const]⟩
    have hv_d1 : ContDiff ℝ 1 (deriv v_j) := by rw [funext (deriv_zankMode kappa_j)]; fun_prop
    have hibp1 := integral_Ioo_mul_deriv_eq_neg_integral_deriv_mul hT
      (contDiff_zankMode kappa_j) hη_d2
      (by rw [hη_bdr.2, zankMode_zero kappa_j, mul_zero, zero_mul, sub_self])
    have hibp2 := integral_Ioo_mul_deriv_eq_neg_integral_deriv_mul hT hv_d1 (hη_cd.of_le (by simp))
      (by rw [hη_bdr.1, deriv_zankMode_zero kappa_j, mul_zero, zero_mul, sub_self])
    change ∫ t in Ioo 0 T, v_j t * deriv (deriv η_x) t =
      ∫ t in Ioo 0 T, deriv (deriv v_j) t * η_x t
    rw [hibp1, hibp2, neg_neg]
  have hQ₂ : -(∫ q, P₂ q ∂(μX.prod μT)) =
      ∫ q : EuclideanSpace ℝ (Fin d) × ℝ, b_j q.1 * ((kappa_j * v_j q.2) *
        (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (cylCoord q.1 q.2)) ∂(μX.prod μT) := by
    rw [integral_prod_symm P₂ hP₂_int, ← integral_neg,
      integral_prod_symm _ (hQ₂_int.congr (Eventually.of_forall fun q ↦ by ring))]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    let φ_t : 𝓓(Omega, ℝ) := sliceTimeTestFunction φ t
    have hterm_int : ∀ i : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ b_j x * lineDeriv ℝ
        (fun y ↦ lineDeriv ℝ (φ_t : _ → ℝ) y (EuclideanSpace.single i 1))
        x (EuclideanSpace.single i 1)) μX := fun i ↦
      let hd2 := contDiff_hasCompactSupport_second_lineDeriv φ_t (EuclideanSpace.single i 1)
      (Lp.memLp b_j).integrable_mul ((hd2.1.continuous.memLp_of_hasCompactSupport hd2.2
        (p := 2) (μ := volume)).restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))
    have h1 : (fun x ↦ P₂ (x, t)) = fun x ↦ v_j t * ∑ i : Fin d, b_j x * lineDeriv ℝ
        (fun y ↦ lineDeriv ℝ (φ_t : _ → ℝ) y (EuclideanSpace.single i 1))
        x (EuclideanSpace.single i 1) := funext fun x ↦ by
      dsimp only [P₂, φ_t]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only
    rw [h1, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i, ← mul_neg]
    dsimp only [μX]
    rw [integral_b_mul_laplacian_testFunction u_j b_j kappa_j hu_val hu_eig φ_t,
      ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      change v_j t * (b_j _ * (kappa_j * (φ : _ → ℝ) (cylCoord _ t))) = _; ring)
  rw [hlhs_prod, hrhs_prod, integral_congr_ae (Eventually.of_forall hwave_split),
    integral_sub hP₁_int hP₂_int, sub_eq_add_neg, hQ₁, hQ₂, ← integral_add hQ₁_int hQ₂_int]
  refine integral_congr_ae (Eventually.of_forall fun ⟨x, t⟩ ↦ ?_)
  dsimp only [g_j]; have hode := deriv_deriv_zankMode_add_mul hkappa_j t
  calc b_j x * (deriv (deriv v_j) t * (φ : _ → ℝ) (cylCoord x t)) +
        b_j x * ((kappa_j * v_j t) * (φ : _ → ℝ) (cylCoord x t))
      = b_j x * (deriv (deriv v_j) t + kappa_j * v_j t) * (φ : _ → ℝ) (cylCoord x t) := by ring
    _ = b_j x * (2 * Real.sin (Real.sqrt kappa_j * t)) * (φ : _ → ℝ) (cylCoord x t) := by rw [hode]

private def zankUnscaledModeBox (hT : 0 < T)
    (u_j : H10Spatial Omega) (b_j : L2Spatial Omega) {kappa_j : ℝ} (hkappa_j : 0 < kappa_j)
    (hu_val : W1p.value (u_j : W1p volume Omega 2) = b_j)
    (hu_eig : ∀ ψ : H10Spatial Omega, dirichletBilin u_j ψ = kappa_j * dirichletL2Inner u_j ψ) :
    H1BoxSpace Omega T :=
  ⟨ofSpatialTemporal (T := T) u_j (zankMode kappa_j) (contDiff_zankMode kappa_j),
    (mem_h1BoxSubmodule_iff _).2
      ⟨mem_h11InitZeroSubmodule_ofSpatialTemporal hT u_j (zankMode kappa_j)
          (contDiff_zankMode kappa_j) (zankMode_zero kappa_j),
        cylVal (ofSpatialTemporal (T := T) u_j
          (fun t ↦ 2 * Real.sin (Real.sqrt kappa_j * t)) (by fun_prop)),
        hasDistributionalWaveOp_zankMode hT u_j b_j hkappa_j hu_val hu_eig,
        hasZeroInitVelocity_zankMode hT u_j b_j hkappa_j hu_val hu_eig⟩⟩

private lemma zankUnscaledModeBox_toH1 (hT : 0 < T)
    (u_j : H10Spatial Omega) (b_j : L2Spatial Omega) {kappa_j : ℝ} (hkappa_j : 0 < kappa_j)
    (hu_val : W1p.value (u_j : W1p volume Omega 2) = b_j)
    (hu_eig : ∀ ψ : H10Spatial Omega, dirichletBilin u_j ψ = kappa_j * dirichletL2Inner u_j ψ) :
    (zankUnscaledModeBox hT u_j b_j hkappa_j hu_val hu_eig).toH1 =
      ofSpatialTemporal (T := T) u_j (zankMode kappa_j) (contDiff_zankMode kappa_j) :=
  H1BoxSpace.toH1_mk _ _

private lemma squareOp_zankUnscaledModeBox (hT : 0 < T)
    (u_j : H10Spatial Omega) (b_j : L2Spatial Omega) {kappa_j : ℝ} (hkappa_j : 0 < kappa_j)
    (hu_val : W1p.value (u_j : W1p volume Omega 2) = b_j)
    (hu_eig : ∀ ψ : H10Spatial Omega, dirichletBilin u_j ψ = kappa_j * dirichletL2Inner u_j ψ) :
    squareOp (zankUnscaledModeBox hT u_j b_j hkappa_j hu_val hu_eig) =
      cylVal (ofSpatialTemporal (T := T) u_j
        (fun t ↦ 2 * Real.sin (Real.sqrt kappa_j * t)) (by fun_prop)) :=
  squareOp_eq_of_hasDistributionalWaveOp (by
    rw [zankUnscaledModeBox_toH1]
    exact hasDistributionalWaveOp_zankMode hT u_j b_j hkappa_j hu_val hu_eig)

private lemma inner_zankUnscaledModeBox_eq_zero_of_orth (hT : 0 < T)
    (u₁ u₂ : H10Spatial Omega) (b₁ b₂ : L2Spatial Omega)
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hv₁ : W1p.value (u₁ : W1p volume Omega 2) = b₁)
    (hv₂ : W1p.value (u₂ : W1p volume Omega 2) = b₂)
    (he₁ : ∀ ψ : H10Spatial Omega, dirichletBilin u₁ ψ = κ₁ * dirichletL2Inner u₁ ψ)
    (he₂ : ∀ ψ : H10Spatial Omega, dirichletBilin u₂ ψ = κ₂ * dirichletL2Inner u₂ ψ)
    (horth : dirichletL2Inner u₁ u₂ = 0) :
    ⟪zankUnscaledModeBox hT u₁ b₁ hκ₁ hv₁ he₁,
      zankUnscaledModeBox hT u₂ b₂ hκ₂ hv₂ he₂⟫_ℝ = 0 := by
  have hb : dirichletBilin u₁ u₂ = 0 := by rw [he₁ u₂, horth, mul_zero]
  have hinner : ∀ u v : H1BoxSpace Omega T, ⟪u, v⟫_ℝ = ⟪cylDt u.toH1, cylDt v.toH1⟫_ℝ +
      ⟪cylGradX u.toH1, cylGradX v.toH1⟫_ℝ + ⟪squareOp u, squareOp v⟫_ℝ := fun u v ↦ by
    have h1 := norm_sq_h1BoxSpace_eq (u + v)
    rw [norm_add_sq_real, norm_sq_h1BoxSpace_eq u, norm_sq_h1BoxSpace_eq v, H1BoxSpace.toH1_add,
      cylDt_add, cylGradX_add, squareOp_add, norm_add_sq_real, norm_add_sq_real,
      norm_add_sq_real] at h1
    linarith
  rw [hinner, zankUnscaledModeBox_toH1, zankUnscaledModeBox_toH1,
    squareOp_zankUnscaledModeBox, squareOp_zankUnscaledModeBox,
    inner_cylDt_ofSpatialTemporal, inner_cylGradX_ofSpatialTemporal,
    inner_cylVal_ofSpatialTemporal, horth, hb]
  simp

private noncomputable def dirichletWeylData [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :=
  Classical.choose (exists_dirichletEigenbasis_laplacian_with_weyl_bounds hOmega_bdd hOmega_ne)

private noncomputable def dirichletWeylKappa [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) : ℕ → ℝ :=
  Classical.choose (Classical.choose_spec
    (exists_dirichletEigenbasis_laplacian_with_weyl_bounds hOmega_bdd hOmega_ne))

private noncomputable def dirichletWeylEig [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) : ℕ → H10Spatial Omega :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (exists_dirichletEigenbasis_laplacian_with_weyl_bounds hOmega_bdd hOmega_ne)))

private lemma dirichletWeylSpec [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    let basis := dirichletWeylData hOmega_bdd hOmega_ne
    let kappa := dirichletWeylKappa hOmega_bdd hOmega_ne
    let u_eig := dirichletWeylEig hOmega_bdd hOmega_ne
    (∀ k, 0 < kappa k) ∧ (∀ k, W1p.value (u_eig k : W1p volume Omega 2) = basis k) ∧
    (∀ (k : ℕ) (v : H10Spatial Omega),
      dirichletBilin (u_eig k) v = kappa k * dirichletL2Inner (u_eig k) v) ∧
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ k : ℕ,
      c₁ * ((k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ kappa k ∧
      kappa k ≤ c₂ * ((k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_dirichletEigenbasis_laplacian_with_weyl_bounds hOmega_bdd hOmega_ne)))
  exact ⟨hspec.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2⟩

private noncomputable def zankScale (d : ℕ) (κ : ℝ) : ℝ := κ ^ (-(d : ℝ) / 4 - 1 / 2)

private lemma zankScale_sq (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    (zankScale d κ) ^ 2 = κ ^ (-(d : ℝ) / 2 - 1) := by
  dsimp only [zankScale]
  rw [← Real.rpow_natCast (κ ^ (-(d : ℝ) / 4 - 1 / 2)) 2, ← Real.rpow_mul hκ.le]; congr 1; ring

private noncomputable def zankModeTerm [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) (j : ℕ) : H1BoxSpace Omega T :=
  let hspec := dirichletWeylSpec hOmega_bdd hOmega_ne
  (zankScale d (dirichletWeylKappa hOmega_bdd hOmega_ne j)) •
    zankUnscaledModeBox hT (dirichletWeylEig hOmega_bdd hOmega_ne j)
      (dirichletWeylData hOmega_bdd hOmega_ne j) (hspec.1 j) (hspec.2.1 j) (hspec.2.2.1 j)

private lemma inner_zankModeTerm_eq_zero_of_ne [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) {j k : ℕ} (hjk : j ≠ k) :
    ⟪zankModeTerm hOmega_bdd hOmega_ne hT j,
      zankModeTerm hOmega_bdd hOmega_ne hT k⟫_ℝ = 0 := by
  have hspec := dirichletWeylSpec hOmega_bdd hOmega_ne
  have horth : dirichletL2Inner (dirichletWeylEig hOmega_bdd hOmega_ne j)
      (dirichletWeylEig hOmega_bdd hOmega_ne k) = 0 := by
    rw [dirichletL2Inner_of_eigenbasis hspec.2.1 j k, ite_eq_right_iff.mpr fun h ↦ (hjk h).elim]
  dsimp only [zankModeTerm]
  rw [inner_smul_left, inner_smul_right,
    inner_zankUnscaledModeBox_eq_zero_of_orth hT _ _ _ _ _ _ _ _ _ _ horth]; simp

private lemma norm_sq_zankModeTerm [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) (j : ℕ) :
    ‖zankModeTerm hOmega_bdd hOmega_ne hT j‖ ^ 2 =
      (dirichletWeylKappa hOmega_bdd hOmega_ne j) ^ (-(d : ℝ) / 2 - 1) *
        ((∫ t in Ioo 0 T, (deriv (zankMode
            (dirichletWeylKappa hOmega_bdd hOmega_ne j)) t) ^ 2) +
          (dirichletWeylKappa hOmega_bdd hOmega_ne j * ∫ t in Ioo 0 T,
            (zankMode (dirichletWeylKappa hOmega_bdd hOmega_ne j) t) ^ 2) +
          ∫ t in Ioo 0 T, (2 * Real.sin (Real.sqrt
            (dirichletWeylKappa hOmega_bdd hOmega_ne j) * t)) ^ 2) := by
  obtain ⟨hκ_pos, hu_val, hu_eig, _⟩ := dirichletWeylSpec hOmega_bdd hOmega_ne
  let u_j := dirichletWeylEig hOmega_bdd hOmega_ne j
  let κ := dirichletWeylKappa hOmega_bdd hOmega_ne j
  have hb_norm : dirichletL2Inner u_j u_j = 1 := by
    rw [dirichletL2Inner_of_eigenbasis hu_val j j, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hh1 : dirichletBilin u_j u_j = κ := by rw [hu_eig j u_j, hb_norm, mul_one]
  dsimp only [zankModeTerm]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, zankScale_sq d (hκ_pos j),
    norm_sq_h1BoxSpace_eq, zankUnscaledModeBox_toH1, squareOp_zankUnscaledModeBox,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_cylDt_ofSpatialTemporal, inner_cylGradX_ofSpatialTemporal,
    inner_cylVal_ofSpatialTemporal, hb_norm, hh1, one_mul, one_mul]
  dsimp only [κ]; simp_rw [← sq]

private lemma cauchySeq_zankPartialSums [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) :
    CauchySeq (fun M : ℕ ↦
      ∑ j ∈ Finset.range M, zankModeTerm hOmega_bdd hOmega_ne hT j) := by
  let w := zankModeTerm hOmega_bdd hOmega_ne hT
  obtain ⟨c₁, c₂, hc₁, _, hweyl⟩ := (dirichletWeylSpec hOmega_bdd hOmega_ne).2.2.2
  have hsum_norm : Summable (fun j : ℕ ↦ ‖w j‖ ^ 2) :=
    (((summable_deriv_zankMode_l2_series (T := T) hc₁ hweyl).add
      (summable_grad_zankMode_l2_series (T := T) hc₁ hweyl)).add
      (summable_waveOp_zankMode_l2_series (T := T) hc₁ hweyl)).congr fun j ↦ by
        rw [norm_sq_zankModeTerm hOmega_bdd hOmega_ne hT j]; ring
  have horth_sum : ∀ s : Finset ℕ, ‖∑ j ∈ s, w j‖ ^ 2 = ∑ j ∈ s, ‖w j‖ ^ 2 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hcross : ⟪w a, ∑ j ∈ s, w j⟫_ℝ = 0 := by
        rw [inner_sum]; exact Finset.sum_eq_zero fun j hj ↦
          inner_zankModeTerm_eq_zero_of_ne hOmega_bdd hOmega_ne hT
            (ne_of_mem_of_not_mem hj ha).symm
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← real_inner_self_eq_norm_sq,
        inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, ih, hcross, real_inner_comm, hcross]; ring
  obtain ⟨_, ha_sum⟩ := hsum_norm
  have hcauchy_nat := ha_sum.tendsto_sum_nat.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy_nat ⊢; intro ε hε
  obtain ⟨N, hN⟩ := hcauchy_nat (ε ^ 2) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
  wlog hmn : m ≤ n generalizing m n
  · rw [norm_sub_rev]; exact this (m := n) (n := m) hn hm (le_of_not_ge hmn)
  have hdiff := hN n hn m hm
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hmn) fun _ _ _ ↦ sq_nonneg _)), ← Finset.sum_Ico_eq_sub _ hmn] at hdiff
  have hsub : (∑ j ∈ Finset.range m, w j) - ∑ j ∈ Finset.range n, w j =
      -∑ j ∈ Finset.Ico m n, w j := by rw [Finset.sum_Ico_eq_sub _ hmn, neg_sub]
  change ‖(∑ j ∈ Finset.range m, w j) - ∑ j ∈ Finset.range n, w j‖ < ε
  rw [hsub, norm_neg]; exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 (by rw [horth_sum]; exact hdiff)

/-- Zank's modal Fourier series
$u(x, t) = \sum_{j=1}^\infty \mu_j^{-d/4 - 1/2} \phi_j(x) \int_0^t s \sin(\sqrt{\mu_j}\,s)\,ds$
converging in $H^1_{0;0,}(Q;\square)$ (`zank.tex`, lines 236–273). -/
def zankCounterexampleBox [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) : H1BoxSpace Omega T :=
  Classical.choose
    (cauchySeq_tendsto_of_complete (cauchySeq_zankPartialSums hOmega_bdd hOmega_ne hT))

private def cylTimeCoeffTestCLM (hT : 0 < T) (ψ : L2Spatial Omega)
    (g : ℝ → ℝ) (hg : Continuous g) : L2Cylinder Omega T →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ t in Ioo 0 T, cylTimeCoeff f ψ t * g t
      map_add' := fun f₁ f₂ ↦ by
        rw [← integral_cyl_mul_time_spatial (f₁ + f₂) ψ hg,
          ← integral_cyl_mul_time_spatial f₁ ψ hg, ← integral_cyl_mul_time_spatial f₂ ψ hg,
          ← integral_add (integrableOn_cyl_mul_test f₁ ψ g hg)
            (integrableOn_cyl_mul_test f₂ ψ g hg)]
        exact integral_congr_ae ((Lp.coeFn_add f₁ f₂).mono fun _ hp ↦ by
          dsimp only at hp ⊢; rw [hp, Pi.add_apply]; ring)
      map_smul' := fun c f ↦ by
        rw [← integral_cyl_mul_time_spatial (c • f) ψ hg,
          ← integral_cyl_mul_time_spatial f ψ hg, RingHom.id_apply, smul_eq_mul,
          ← integral_const_mul]
        exact integral_congr_ae ((Lp.coeFn_smul c f).mono fun _ hp ↦ by
          dsimp only at hp ⊢; rw [hp, Pi.smul_apply, smul_eq_mul]; ring) }
    (sSup ((fun t ↦ ‖g t‖) '' Icc (min 0 T) (max 0 T)) * Real.sqrt T * ‖ψ‖)
    fun f ↦ abs_integral_cylTimeCoeff_mul_le hT f ψ hg

private def cylTimeCoeffDualCLM (hT : 0 < T) (f : L2Cylinder Omega T)
    (g : ℝ → ℝ) (hg : Continuous g) : L2Spatial Omega →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ∫ t in Ioo 0 T, cylTimeCoeff f ψ t * g t
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [← integral_cyl_mul_time_spatial f (ψ₁ + ψ₂) hg,
          ← integral_cyl_mul_time_spatial f ψ₁ hg, ← integral_cyl_mul_time_spatial f ψ₂ hg,
          ← integral_add (integrableOn_cyl_mul_test f ψ₁ g hg)
            (integrableOn_cyl_mul_test f ψ₂ g hg)]
        exact integral_congr_ae ((pull_cylSpacePart_ae (T := T)
            (Lp.coeFn_add ψ₁ ψ₂)).mono fun _ hp ↦ by
          dsimp only at hp ⊢; rw [hp, Pi.add_apply]; ring)
      map_smul' := fun c ψ ↦ by
        rw [← integral_cyl_mul_time_spatial f (c • ψ) hg,
          ← integral_cyl_mul_time_spatial f ψ hg, RingHom.id_apply, smul_eq_mul,
          ← integral_const_mul]
        exact integral_congr_ae ((pull_cylSpacePart_ae (T := T)
            (Lp.coeFn_smul c ψ)).mono fun _ hp ↦ by
          dsimp only at hp ⊢; rw [hp, Pi.smul_apply, smul_eq_mul]; ring) }
    (sSup ((fun t ↦ ‖g t‖) '' Icc (min 0 T) (max 0 T)) * Real.sqrt T * ‖f‖)
    fun ψ ↦ (abs_integral_cylTimeCoeff_mul_le hT f ψ hg).trans_eq (by ring)

private def boxToDtCLM : H1BoxSpace Omega T →L[ℝ] L2Cylinder Omega T :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ cylDt v.toH1
      map_add' := fun u v ↦ by rw [H1BoxSpace.toH1_add, cylDt_add]
      map_smul' := fun c v ↦ by rw [H1BoxSpace.toH1_smul, cylDt_smul, RingHom.id_apply] }
    1 fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_h1BoxSpace_eq]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

private lemma integral_cylTimeCoeff_zankModeTerm_eq [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (k j : ℕ) :
    (∫ t in Ioo 0 T,
      cylTimeCoeff (cylDt (zankModeTerm hOmega_bdd hOmega_ne hT j).toH1)
        (dirichletWeylData hOmega_bdd hOmega_ne k) t * deriv η t) =
      if k = j then zankScale d (dirichletWeylKappa hOmega_bdd hOmega_ne k) *
        ∫ t in Ioo 0 T,
          deriv (zankMode (dirichletWeylKappa hOmega_bdd hOmega_ne k)) t * deriv η t
      else 0 := by
  let kappa := dirichletWeylKappa hOmega_bdd hOmega_ne
  let u_eig := dirichletWeylEig hOmega_bdd hOmega_ne
  have hspec := dirichletWeylSpec hOmega_bdd hOmega_ne
  let a_j : ℝ := zankScale d (kappa j)
  have htoH1 : (zankModeTerm hOmega_bdd hOmega_ne hT j).toH1 =
      a_j • ofSpatialTemporal (T := T) (u_eig j) (zankMode (kappa j))
        (contDiff_zankMode (kappa j)) := by
    dsimp only [zankModeTerm, a_j]; rw [H1BoxSpace.toH1_smul]; rfl
  rw [← integral_cyl_mul_time_spatial
    (cylDt (zankModeTerm hOmega_bdd hOmega_ne hT j).toH1)
    (dirichletWeylData hOmega_bdd hOmega_ne k) (hη.continuous_deriv le_rfl),
    htoH1, cylDt_smul]
  have hae : (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      (a_j • cylDt (ofSpatialTemporal (T := T) (u_eig j) (zankMode (kappa j))
        (contDiff_zankMode (kappa j)))) p * deriv η (cylTimePart p) *
        (dirichletWeylData hOmega_bdd hOmega_ne k) (cylSpacePart p)) =ᵐ[
      volume.restrict (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      fun p ↦ a_j * (W1p.value (u_eig j : W1p volume Omega 2) (cylSpacePart p) *
        W1p.value (u_eig k : W1p volume Omega 2) (cylSpacePart p)) *
        (deriv (zankMode (kappa j)) (cylTimePart p) * deriv η (cylTimePart p)) := by
    filter_upwards [Lp.coeFn_smul a_j (cylDt (ofSpatialTemporal (T := T) (u_eig j)
        (zankMode (kappa j)) (contDiff_zankMode (kappa j)))),
      cylDt_ofSpatialTemporal_ae (T := T) (u_eig j) (zankMode (kappa j))
        (contDiff_zankMode (kappa j))] with p hp1 hp2
    rw [hp1, Pi.smul_apply, smul_eq_mul, hp2, hspec.2.1 k]; ring
  rw [integral_congr_ae hae, integral_spaceTimeCylinder_mul
      (f := fun x ↦ a_j * (W1p.value (u_eig j : W1p volume Omega 2) x *
        W1p.value (u_eig k : W1p volume Omega 2) x))
      (g := fun t ↦ deriv (zankMode (kappa j)) t * deriv η t), integral_const_mul,
    ← dirichletL2Inner_eq_setIntegral, dirichletL2Inner_of_eigenbasis hspec.2.1 j k]
  by_cases hkj : k = j
  · subst hkj; simp [a_j, kappa]
  · simp [hkj, Ne.symm hkj]

private lemma denseRange_testFunctionLpₗ_spatial
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    DenseRange (testFunctionLpₗ (volume : Measure (EuclideanSpace ℝ (Fin d))) Omega 2) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hOmega_bdd.measure_lt_top⟩
  change Dense ((LinearMap.range
    (testFunctionLpₗ (volume : Measure (EuclideanSpace ℝ (Fin d))) Omega 2) :
      Submodule ℝ (L2Spatial Omega)) : Set (L2Spatial Omega))
  refine Submodule.dense_iff_topologicalClosure_eq_top.2 ?_
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]; intro g hg; rw [Submodule.mem_bot]
  have hae0 : ∀ᵐ x ∂volume, x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))) → g x = 0 := by
    refine _root_.IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero Omega.isOpen
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp g).integrable one_le_two).locallyIntegrable) fun η hη hηc hηs ↦ ?_
    let ψ₀ : 𝓓(Omega, ℝ) := ⟨η, hη, hηc, hηs⟩
    have horth : ⟪testFunctionLp (mu := volume) (Omega := Omega) 2 ψ₀, g⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ g).1 hg _ (Submodule.le_topologicalClosure _
        ⟨ψ₀, testFunctionLpₗ_apply (mu := volume) (Omega := Omega) 2 ψ₀⟩)
    rw [L2.inner_def] at horth
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Omega : Set _)) (fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hηs hm), zero_smul])]
    have hae_ip : (fun x ↦ η x • g x) =ᵐ[volume.restrict (Omega : Set _)] fun x ↦
        ⟪(testFunctionLp (mu := volume) (Omega := Omega) 2 ψ₀) x, g x⟫_ℝ :=
      (testFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 ψ₀).mono fun _ hx ↦ by
        dsimp only at hx ⊢
        rw [hx, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]; rfl
    rw [integral_congr_ae hae_ip, horth]
  rw [Lp.ext_iff]
  filter_upwards [(ae_restrict_iff' Omega.isOpen.measurableSet).2 hae0,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))] with x hx h0
  rw [hx, h0, Pi.zero_apply]

/-- The Zank Fourier series $u \in H^1_{0;0,}(Q;\square)$ does not possess a weak second
temporal derivative $\partial_{tt} u \in L^2(Q)$ (`zank.tex`, lines 274–284). -/
theorem not_hasSecondWeakTimeDeriv_zankCounterexample [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) :
    ¬ HasSecondWeakTimeDeriv (zankCounterexampleBox hOmega_bdd hOmega_ne hT).toH1 := by
  rintro ⟨g_tt, hg_tt⟩
  let u := zankCounterexampleBox hOmega_bdd hOmega_ne hT
  let basis := dirichletWeylData hOmega_bdd hOmega_ne
  let kappa := dirichletWeylKappa hOmega_bdd hOmega_ne
  have hspec := dirichletWeylSpec hOmega_bdd hOmega_ne
  obtain ⟨c₁, c₂, hc₁, _, hweyl⟩ := hspec.2.2.2
  have hcoeff_ae : ∀ k : ℕ, cylTimeCoeff g_tt (basis k) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ zankScale d (kappa k) * deriv (deriv (zankMode (kappa k))) t := by
    intro k
    let f₂ : ℝ → ℝ := fun t ↦ zankScale d (kappa k) * deriv (deriv (zankMode (kappa k))) t
    have hf₂_cont : Continuous f₂ := continuous_const.mul
      (by rw [funext (deriv_deriv_zankMode (kappa k))]; fun_prop)
    have hdiff_loc : LocallyIntegrableOn (fun t ↦ cylTimeCoeff g_tt (basis k) t - f₂ t)
        (Ioo 0 T) volume := ((integrableOn_cylTimeCoeff g_tt (basis k)).sub
      ((hf₂_cont.continuousOn.integrableOn_compact
        (isCompact_Icc (a := (0 : ℝ)) (b := T))).mono_set
        Ioo_subset_Icc_self)).locallyIntegrableOn
    have hae0 := _root_.IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo hdiff_loc
      fun η hη hηc hηs ↦ ?_
    · refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
      filter_upwards [hae0] with t ht htmem; exact sub_eq_zero.1 (ht htmem)
    have h_outside : ∀ t ∉ Ioo 0 T, η t = 0 ∧ deriv η t = 0 := fun t ht ↦ by
      have hev : η =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ ht (hηs hm)
      exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq]; exact congrFun (deriv_const' (0 : ℝ)) t⟩
    have hη_d1 : ContDiff ℝ 1 η := hη.of_le (by simp)
    have hweak_test : ∀ ψ₀ : 𝓓(Omega, ℝ),
        (∫ t in Ioo 0 T,
          cylTimeCoeff (cylDt u.toH1) (testFunctionLp (mu := volume) (Omega := Omega) 2 ψ₀) t *
            deriv η t) = -∫ t in Ioo 0 T,
          cylTimeCoeff g_tt (testFunctionLp (mu := volume) (Omega := Omega) 2 ψ₀) t * η t := by
      intro ψ₀
      let Φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun p ↦
        (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart p) * η (cylTimePart p)
      have hΦ_eq : Φ = (fun p ↦ (ψ₀ : _ → ℝ) (spatialGradProjCLM d p)) *
          (fun p ↦ η (temporalDerivProjCLM d p)) :=
        funext fun p ↦ by simp [Φ, spatialGradProjCLM_apply, temporalDerivProjCLM_apply]
      have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ := by
        rw [hΦ_eq]
        exact (ψ₀.contDiff.comp (spatialGradProjCLM d).contDiff).mul
          (hη.comp (temporalDerivProjCLM d).contDiff)
      have hK_cs : IsCompact ((fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ cylCoord q.1 q.2) ''
          (tsupport (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ) ×ˢ tsupport η)) :=
        (ψ₀.hasCompactSupport.prod hηc).image continuous_cylCoord_prod
      have hΦ_sub : Function.support Φ ⊆
          (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ cylCoord q.1 q.2) ''
            (tsupport (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ) ×ˢ tsupport η) := fun p hp ↦
        ⟨(cylSpacePart p, cylTimePart p),
          ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩,
          cylCoord_cylSpacePart_cylTimePart p⟩
      have hΦ_supp : tsupport Φ ⊆
          (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
        refine (closure_minimal hΦ_sub hK_cs.isClosed).trans ?_
        rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
        exact (mem_spaceTimeCylinder_iff Omega T (cylCoord x t)).2
          ⟨(cylSpacePart_cylCoord x t).symm ▸ ψ₀.tsupport_subset hx,
            (cylTimePart_cylCoord x t).symm ▸ hηs ht⟩
      have hΦ_line : ∀ p : EuclideanSpace ℝ (Fin (d + 1)),
          lineDeriv ℝ Φ p (timeUnitVec d) =
            (ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart p) * deriv η (cylTimePart p) := by
        intro p; rw [lineDeriv]
        have hev : (fun s : ℝ ↦ Φ (p + s • timeUnitVec d)) =
            fun s ↦ (ψ₀ : _ → ℝ) (cylSpacePart p) * η (cylTimePart p + s) := funext fun s ↦ by
          rw [← cylCoord_cylSpacePart_cylTimePart p, cylCoord_add_smul_timeUnitVec]; simp [Φ]
        rw [hev]
        have hd := ((hη.differentiable (by simp) (cylTimePart p + 0)).hasDerivAt.comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_add (cylTimePart p))).const_mul
            ((ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (cylSpacePart p))
        simpa using hd.deriv
      have hibp_Q := (hasWeakLineDerivOn_iff
        hg_tt.locallyIntegrableOn hg_tt.locallyIntegrableOn_deriv).1 hg_tt Φ hΦ_cd
        (HasCompactSupport.of_support_subset_isCompact hK_cs hΦ_sub) hΦ_supp
      have hpull := pull_cylSpacePart_ae (T := T)
        (testFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 ψ₀)
      have hL : (∫ p, lineDeriv ℝ Φ p (timeUnitVec d) • cylDt u.toH1 p) =
          ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
            lineDeriv ℝ Φ p (timeUnitVec d) • cylDt u.toH1 p :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
          rw [hΦ_line p]
          by_cases hxp : cylSpacePart p ∈ Omega
          · rw [(h_outside _ fun htm ↦ hp ((mem_spaceTimeCylinder_iff Omega T p).2
              ⟨hxp, htm⟩)).2, mul_zero, zero_smul]
          · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hxp (ψ₀.tsupport_subset hm),
              zero_mul, zero_smul]).symm
      have hR : (∫ p, Φ p • g_tt p) =
          ∫ p in (spaceTimeCylinder Omega T : Set (EuclideanSpace ℝ (Fin (d + 1)))),
            Φ p • g_tt p :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hΦ_supp hm), zero_smul]).symm
      rw [hL, hR] at hibp_Q
      rw [← integral_cyl_mul_time_spatial (cylDt u.toH1)
          (testFunctionLp (mu := volume) (Omega := Omega) 2 ψ₀) (hη_d1.continuous_deriv le_rfl),
        ← integral_cyl_mul_time_spatial g_tt
          (testFunctionLp (mu := volume) (Omega := Omega) 2 ψ₀) hη.continuous,
        integral_congr_ae (hpull.mono fun p hp ↦ show
          cylDt u.toH1 p * deriv η (cylTimePart p) *
            (testFunctionLp (mu := volume) (Omega := Omega) 2 ψ₀) (cylSpacePart p) =
          lineDeriv ℝ Φ p (timeUnitVec d) • cylDt u.toH1 p from by
            dsimp only at hp ⊢; rw [hΦ_line p, hp, smul_eq_mul]; ring),
        integral_congr_ae (hpull.mono fun p hp ↦ show
          g_tt p * η (cylTimePart p) *
            (testFunctionLp (mu := volume) (Omega := Omega) 2 ψ₀) (cylSpacePart p) =
          Φ p • g_tt p from by
            dsimp only [Φ] at hp ⊢; rw [hp, smul_eq_mul]; ring)]
      exact hibp_Q
    have hweak_basis : (∫ t in Ioo 0 T, cylTimeCoeff (cylDt u.toH1) (basis k) t * deriv η t) =
        -∫ t in Ioo 0 T, cylTimeCoeff g_tt (basis k) t * η t := by
      have hclosed : IsClosed {ψ : L2Spatial Omega |
          (∫ t in Ioo 0 T, cylTimeCoeff (cylDt u.toH1) ψ t * deriv η t) =
          -∫ t in Ioo 0 T, cylTimeCoeff g_tt ψ t * η t} :=
        isClosed_eq
          (cylTimeCoeffDualCLM hT (cylDt u.toH1) (deriv η)
            (hη_d1.continuous_deriv le_rfl)).continuous
          (cylTimeCoeffDualCLM hT g_tt η hη.continuous).continuous.neg
      have hcl := hclosed.closure_subset_iff.2 (Set.range_subset_iff.2 fun ψ₀ ↦ by
        change (∫ t in Ioo 0 T,
            cylTimeCoeff (cylDt u.toH1) (testFunctionLpₗ volume Omega 2 ψ₀) t * deriv η t) =
          -∫ t in Ioo 0 T,
            cylTimeCoeff g_tt (testFunctionLpₗ volume Omega 2 ψ₀) t * η t
        rw [testFunctionLpₗ_apply]; exact hweak_test ψ₀)
      rw [(denseRange_testFunctionLpₗ_spatial (Omega := Omega) hOmega_bdd).closure_eq] at hcl
      exact hcl (Set.mem_univ (basis k))
    let S : ℕ → H1BoxSpace Omega T := fun M ↦
      ∑ j ∈ Finset.range M, zankModeTerm hOmega_bdd hOmega_ne hT j
    let L : H1BoxSpace Omega T →L[ℝ] ℝ :=
      (cylTimeCoeffTestCLM hT (basis k) (deriv η) (hη_d1.continuous_deriv le_rfl)).comp
        (boxToDtCLM (Omega := Omega) (T := T))
    have hcoeff_lim : Tendsto (fun M : ℕ ↦ L (S M)) atTop (nhds (L u)) :=
      (L.continuous.tendsto u).comp
        (Classical.choose_spec
          (cauchySeq_tendsto_of_complete (cauchySeq_zankPartialSums hOmega_bdd hOmega_ne hT)))
    have hS_const : ∀ M ≥ k + 1, L (S M) =
        zankScale d (kappa k) * ∫ t in Ioo 0 T, deriv (zankMode (kappa k)) t * deriv η t :=
      fun M hM ↦ by
      dsimp only [S]; rw [map_sum]
      have hterm_L : ∀ j : ℕ, L (zankModeTerm hOmega_bdd hOmega_ne hT j) =
          if k = j then zankScale d (kappa k) *
            ∫ t in Ioo 0 T, deriv (zankMode (kappa k)) t * deriv η t
          else 0 := fun j ↦ by
        change (∫ t in Ioo 0 T, cylTimeCoeff
          (cylDt (zankModeTerm hOmega_bdd hOmega_ne hT j).toH1) (basis k) t * deriv η t) = _
        exact integral_cylTimeCoeff_zankModeTerm_eq hOmega_bdd hOmega_ne hT hη_d1 k j
      rw [Finset.sum_congr rfl fun j _ ↦ hterm_L j, Finset.sum_eq_single k]
      · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      · exact fun j _ hjk ↦ ite_eq_right_iff.mpr fun h ↦ (hjk h.symm).elim
      · exact fun hnot ↦
          (hnot (Finset.mem_range.2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hM))).elim
    have hlim_val : (∫ t in Ioo 0 T, cylTimeCoeff (cylDt u.toH1) (basis k) t * deriv η t) =
        zankScale d (kappa k) * ∫ t in Ioo 0 T, deriv (zankMode (kappa k)) t * deriv η t :=
      tendsto_nhds_unique hcoeff_lim (tendsto_const_nhds.congr'
        ((Filter.eventually_ge_atTop (k + 1)).mono fun M hM ↦ (hS_const M hM).symm))
    have hv_d1 : ContDiff ℝ 1 (deriv (zankMode (kappa k))) := by
      rw [funext (deriv_zankMode (kappa k))]; fun_prop
    have hbdr : deriv (zankMode (kappa k)) T * η T - deriv (zankMode (kappa k)) 0 * η 0 = 0 := by
      rw [(h_outside T (fun h ↦ lt_irrefl T h.2)).1,
        (h_outside 0 (fun h ↦ lt_irrefl 0 h.1)).1, mul_zero, mul_zero, sub_self]
    rw [hlim_val, integral_Ioo_mul_deriv_eq_neg_integral_deriv_mul hT hv_d1 hη_d1 hbdr]
      at hweak_basis
    have houtside_int : ∫ t, η t • (cylTimeCoeff g_tt (basis k) t - f₂ t) =
        ∫ t in Ioo 0 T, (cylTimeCoeff g_tt (basis k) t * η t - f₂ t * η t) := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Ioo 0 T
      · simp only [Set.indicator_of_mem ht, smul_eq_mul]; ring
      · simp [ht, (h_outside t ht).1]
    have hf₂η_int : IntegrableOn (fun t ↦ f₂ t * η t) (Ioo 0 T) volume :=
      ((hf₂_cont.mul hη.continuous).continuousOn.integrableOn_compact
        (isCompact_Icc (a := (0 : ℝ)) (b := T))).mono_set Ioo_subset_Icc_self
    rw [houtside_int, integral_sub
      (integrableOn_cylTimeCoeff_mul_continuous g_tt (basis k) hη.continuous) hf₂η_int]
    have hf₂_int : (∫ t in Ioo 0 T, f₂ t * η t) = zankScale d (kappa k) *
        ∫ t in Ioo 0 T, deriv (deriv (zankMode (kappa k))) t * η t := by
      dsimp only [f₂]; rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    rw [hf₂_int]; linarith
  have hsum_gtt := (summable_and_norm_sq_cyl_eq_tsum_cylTimeCoeff_sq basis g_tt).1
  refine not_summable_secondDeriv_zankMode_l2_series hT hc₁ hweyl (hsum_gtt.congr fun k ↦ ?_)
  have hae_sq : (fun t ↦ (cylTimeCoeff g_tt (basis k) t) ^ 2) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ (kappa k) ^ (-(d : ℝ) / 2 - 1) * (deriv (deriv (zankMode (kappa k))) t) ^ 2 :=
    (hcoeff_ae k).mono fun _ ht ↦ by
      dsimp only at ht ⊢; rw [ht, mul_pow, zankScale_sq d (hspec.1 k)]
  rw [integral_congr_ae hae_sq, integral_const_mul]

/-- **Non-inclusion $H^1_{0;0,}(Q;\square) \not\subset H^2(0, T; L^2(\Omega))$
(`zank.tex`, lines 227–233, first conclusion).** -/
theorem exists_h1BoxSpace_not_hasSecondWeakTimeDeriv [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) :
    ∃ u : H1BoxSpace Omega T, ¬ HasSecondWeakTimeDeriv u.toH1 :=
  ⟨zankCounterexampleBox hOmega_bdd hOmega_ne hT,
    not_hasSecondWeakTimeDeriv_zankCounterexample hOmega_bdd hOmega_ne hT⟩

/-- **Non-inclusion $H^1_{0;0,}(Q;\square) \not\subset H^2(Q)$
(`zank.tex`, lines 227–233, second conclusion).** -/
theorem exists_h1BoxSpace_not_mem_h2Cylinder [NeZero d]
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hT : 0 < T) :
    ∃ u : H1BoxSpace Omega T, ¬ ∃ U : H2Cylinder Omega T, Wkp.firstOrder 1 U = u.toH1 :=
  ⟨zankCounterexampleBox hOmega_bdd hOmega_ne hT, fun hU ↦
    not_hasSecondWeakTimeDeriv_zankCounterexample hOmega_bdd hOmega_ne hT
      (hasSecondWeakTimeDeriv_of_mem_h2Cylinder hU)⟩

end ZankCounterexample

end NonH2Regularity

end Papers.arxiv_2512_23807

end
