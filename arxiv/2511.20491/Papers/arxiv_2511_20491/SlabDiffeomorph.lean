module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. Sachkov, "Family of Riemannian problems
   on the Heisenberg group", arXiv:2511.20491, https://arxiv.org/abs/2511.20491. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20491.ExpDiffeomorph

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Smooth Cartesian Slab Diffeomorphism, Logarithm, Conical Conjugate Rays, and Pole Minors

Formalization of the smooth calculus infrastructure and Remark 1 from Section 8 (lines 350–380) of
Yu. Sachkov, *"Family of Riemannian problems on the Heisenberg group"* (`arXiv:2511.20491v1`),
under standard Lean axioms:

- Global `C^∞` diffeomorphism `cartSlabDiffeomorph` between the open tangent slab
  `cartSlabOpens ε = {v ∈ ℝ³ | |v₃| < 2π ε²}` and the complement `cartSlabTargetOpens ε` of the
  cut locus, together with the totalized smooth logarithm `cartLogTotal` and its submersion API.
- Explicit velocity cone `conicalRayVec` of `θ ↦ expEps ε θ φ r` at the conjugate angle
  `r |sin θ₀| = 2π ε` and its 3D linear-functional annihilation property
  `eq_zero_of_apply_conicalRayVec_eq_zero`.
- **Remark 1** (lines 372–379): smooth polar-cap parameterizations `spherePoleParamPos` and
  `spherePoleParamNeg` of the critical sphere `r = 2π ε` near `(h₁⁰, h₂⁰) = (0, 0)` and the
  vanishing of their Fréchet derivatives and all three `2 × 2` Jacobian minors at `(0, 0)`.

## Main declarations

- `Papers.«arxiv-2511.20491».cartSlabOpens`, `Papers.«arxiv-2511.20491».cartSlabTargetOpens`,
  `Papers.«arxiv-2511.20491».cartSlabMap`, `Papers.«arxiv-2511.20491».cartSlabDiffeomorph`,
  `Papers.«arxiv-2511.20491».cartLogTotal`.
- `Papers.«arxiv-2511.20491».conicalRayVec`,
  `Papers.«arxiv-2511.20491».hasDerivAt_expEps_conjAngle`,
  `Papers.«arxiv-2511.20491».eq_zero_of_apply_conicalRayVec_eq_zero`.
- `Papers.«arxiv-2511.20491».spherePoleParamPos`, `Papers.«arxiv-2511.20491».spherePoleParamNeg`,
  `Papers.«arxiv-2511.20491».spherePoleVec_mem_cartSlabSet`,
  `Papers.«arxiv-2511.20491».hasFDerivAt_spherePoleParamPos_zero`,
  `Papers.«arxiv-2511.20491».det_fderiv_spherePoleParamPos_minors_zero`,
  `Papers.«arxiv-2511.20491».det_fderiv_spherePoleParamNeg_minors_zero`.

## Source correspondence

- `riem_heis.tex`, Section 8 (Proposition 3 / *Предложение 3* calculus and
  Remark 1 / *Замечание 1*).
-/

public section

open Bundle Filter Function Manifold Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2511_20491

/-! ### 1. Smooth Cartesian Slab Diffeomorphism and Totalized Logarithm `cartLogTotal` -/

/-- Open Cartesian tangent slab `{v ∈ ℝ³ | |v₃| < 2π ε²}` as an open submanifold of `ℝ³`. -/
@[nolint defsWithUnderscore]
def cartSlabOpens (ε : ℝ) : TopologicalSpace.Opens (ℝ × ℝ × ℝ) :=
  ⟨cartSlabSet ε, isOpen_cartSlabSet ε⟩

theorem cartSlabOpens_def (ε : ℝ) :
    cartSlabOpens ε = ⟨cartSlabSet ε, isOpen_cartSlabSet ε⟩ := by rfl

@[simp] theorem coe_cartSlabOpens (ε : ℝ) :
    (cartSlabOpens ε : Set (ℝ × ℝ × ℝ)) = cartSlabSet ε := by rfl

@[simp] theorem mem_cartSlabOpens_iff {ε : ℝ} {v : ℝ × ℝ × ℝ} :
    v ∈ cartSlabOpens ε ↔ v ∈ cartSlabSet ε := by rfl

/-- Open target complement `cartSlabTargetSet ε` as an open submanifold of `ℝ³`. -/
@[nolint defsWithUnderscore]
def cartSlabTargetOpens (ε : ℝ) : TopologicalSpace.Opens (ℝ × ℝ × ℝ) :=
  ⟨cartSlabTargetSet ε, isOpen_cartSlabTargetSet ε⟩

theorem cartSlabTargetOpens_def (ε : ℝ) :
    cartSlabTargetOpens ε = ⟨cartSlabTargetSet ε, isOpen_cartSlabTargetSet ε⟩ := by rfl

@[simp] theorem coe_cartSlabTargetOpens (ε : ℝ) :
    (cartSlabTargetOpens ε : Set (ℝ × ℝ × ℝ)) = cartSlabTargetSet ε := by rfl

@[simp] theorem mem_cartSlabTargetOpens_iff {ε : ℝ} {q : ℝ × ℝ × ℝ} :
    q ∈ cartSlabTargetOpens ε ↔ q ∈ cartSlabTargetSet ε := by rfl

/-- Containment `cartExpEps ε v ∈ cartSlabTargetSet ε` for `v ∈ cartSlabSet ε` and `0 < ε`. -/
theorem cartExpEps_mem_cartSlabTargetSet {ε : ℝ} (hε : 0 < ε) {v : ℝ × ℝ × ℝ}
    (hv : v ∈ cartSlabSet ε) : cartExpEps ε v ∈ cartSlabTargetSet ε := by
  rw [← image_cartExpEps_cartSlabSet hε]
  exact Set.mem_image_of_mem _ hv

/-- Restriction of `cartExpEps ε` to a map `cartSlabOpens ε → cartSlabTargetOpens ε`. -/
@[nolint defsWithUnderscore]
def cartSlabMap (ε : ℝ) (hε : 0 < ε) (v : cartSlabOpens ε) : cartSlabTargetOpens ε :=
  ⟨cartExpEps ε v.1, mem_cartSlabTargetOpens_iff.mpr
    (cartExpEps_mem_cartSlabTargetSet hε (mem_cartSlabOpens_iff.mp v.2))⟩

theorem cartSlabMap_def (ε : ℝ) (hε : 0 < ε) (v : cartSlabOpens ε) :
    cartSlabMap ε hε v = ⟨cartExpEps ε v.1, mem_cartSlabTargetOpens_iff.mpr
      (cartExpEps_mem_cartSlabTargetSet hε (mem_cartSlabOpens_iff.mp v.2))⟩ := by rfl

@[simp] theorem coe_cartSlabMap (ε : ℝ) (hε : 0 < ε) (v : cartSlabOpens ε) :
    (cartSlabMap ε hε v : ℝ × ℝ × ℝ) = cartExpEps ε v.1 := by rfl

/-- Global bijectivity of `cartSlabMap ε hε : cartSlabOpens ε → cartSlabTargetOpens ε`. -/
theorem bijective_cartSlabMap (ε : ℝ) (hε : 0 < ε) :
    Function.Bijective (cartSlabMap ε hε) := by
  refine ⟨fun u v huv ↦ Subtype.ext ?_, fun q ↦ ?_⟩
  · exact injOn_cartExpEps_cartSlabSet hε (mem_cartSlabOpens_iff.mp u.2)
      (mem_cartSlabOpens_iff.mp v.2) (congrArg Subtype.val huv)
  · have hq : q.1 ∈ cartExpEps ε '' cartSlabSet ε := by
      rw [image_cartExpEps_cartSlabSet hε]
      exact mem_cartSlabTargetOpens_iff.mp q.2
    obtain ⟨v, hv, hvq⟩ := hq
    exact ⟨⟨v, mem_cartSlabOpens_iff.mpr hv⟩, Subtype.ext hvq⟩

/-- Smooth local diffeomorphism property of `cartSlabMap ε hε`. -/
theorem isLocalDiffeomorph_cartSlabMap (ε : ℝ) (hε : 0 < ε) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (cartSlabMap ε hε) := by
  have hcont : Continuous (cartSlabMap ε hε) :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr
      ((contDiff_cartExpEps ε).continuous.comp continuous_subtype_val)
  intro v
  have hsub : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Subtype.val : cartSlabOpens ε → ℝ × ℝ × ℝ) v :=
    TauCeti.isLocalDiffeomorph_subtype_val v
  have hexp : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (cartExpEps ε) v.1 :=
    isLocalDiffeomorphAt_cartExpEps_of_abs_lt hε
      (mem_cartSlabSet_iff.mp (mem_cartSlabOpens_iff.mp v.2))
  have hcomp : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Subtype.val ∘ cartSlabMap ε hε) v := hsub.comp (hg := hexp)
  exact hcomp.of_comp_left
    (TauCeti.isLocalDiffeomorph_subtype_val (U := cartSlabTargetOpens ε) (cartSlabMap ε hε v))
    hcont.continuousAt

/-- Global `C^∞` diffeomorphism `cartSlabOpens ε ≃ₘ^∞ cartSlabTargetOpens ε` induced by
`cartExpEps ε`. -/
@[nolint defsWithUnderscore]
def cartSlabDiffeomorph (ε : ℝ) (hε : 0 < ε) :
    Diffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (cartSlabOpens ε) (cartSlabTargetOpens ε) ∞ :=
  (isLocalDiffeomorph_cartSlabMap ε hε).diffeomorphOfBijective (bijective_cartSlabMap ε hε)

theorem cartSlabDiffeomorph_def (ε : ℝ) (hε : 0 < ε) :
    cartSlabDiffeomorph ε hε =
      (isLocalDiffeomorph_cartSlabMap ε hε).diffeomorphOfBijective
        (bijective_cartSlabMap ε hε) := by rfl

@[simp] theorem cartSlabDiffeomorph_apply (ε : ℝ) (hε : 0 < ε) (v : cartSlabOpens ε) :
    cartSlabDiffeomorph ε hε v = cartSlabMap ε hε v :=
  congrFun (IsLocalDiffeomorph.coe_diffeomorphOfBijective
    (isLocalDiffeomorph_cartSlabMap ε hε) (bijective_cartSlabMap ε hε)) v

/-- Totalized smooth Cartesian logarithm on `ℝ³`, equal to `(cartSlabDiffeomorph ε hε).symm` on
`cartSlabTargetSet ε` and `0` outside `cartSlabTargetSet ε`. -/
@[nolint defsWithUnderscore]
def cartLogTotal (ε : ℝ) (hε : 0 < ε) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  Subtype.val.extend
    (fun y : cartSlabTargetOpens ε ↦ ((cartSlabDiffeomorph ε hε).symm y).1) 0 q

theorem cartLogTotal_def (ε : ℝ) (hε : 0 < ε) (q : ℝ × ℝ × ℝ) :
    cartLogTotal ε hε q =
      Subtype.val.extend
        (fun y : cartSlabTargetOpens ε ↦ ((cartSlabDiffeomorph ε hε).symm y).1) 0 q := by rfl

/-- Evaluation of `cartLogTotal ε hε q` on `cartSlabTargetSet ε`. -/
theorem cartLogTotal_of_mem {ε : ℝ} {hε : 0 < ε} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ cartSlabTargetSet ε) :
    cartLogTotal ε hε q =
      ((cartSlabDiffeomorph ε hε).symm ⟨q, mem_cartSlabTargetOpens_iff.mpr hq⟩).1 := by
  rw [cartLogTotal_def]
  exact Subtype.val_injective.extend_apply
    (fun y : cartSlabTargetOpens ε ↦ ((cartSlabDiffeomorph ε hε).symm y).1)
    (0 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) ⟨q, mem_cartSlabTargetOpens_iff.mpr hq⟩

/-- Evaluation of `cartLogTotal ε hε q` outside `cartSlabTargetSet ε`. -/
theorem cartLogTotal_of_not_mem {ε : ℝ} {hε : 0 < ε} {q : ℝ × ℝ × ℝ}
    (hq : q ∉ cartSlabTargetSet ε) : cartLogTotal ε hε q = 0 := by
  rw [cartLogTotal_def]
  exact Function.extend_apply'
    (fun y : cartSlabTargetOpens ε ↦ ((cartSlabDiffeomorph ε hε).symm y).1)
    (0 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) q fun ⟨y, hy⟩ ↦ hq (hy ▸ mem_cartSlabTargetOpens_iff.mp y.2)

/-- For `q ∈ cartSlabTargetSet ε`, `cartLogTotal ε hε q` lies in `cartSlabSet ε`. -/
theorem cartLogTotal_mem_cartSlabSet {ε : ℝ} {hε : 0 < ε} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ cartSlabTargetSet ε) : cartLogTotal ε hε q ∈ cartSlabSet ε := by
  rw [cartLogTotal_of_mem hq]
  exact mem_cartSlabOpens_iff.mp
    ((cartSlabDiffeomorph ε hε).symm ⟨q, mem_cartSlabTargetOpens_iff.mpr hq⟩).2

/-- Right-inverse identity `cartExpEps ε (cartLogTotal ε hε q) = q` on `cartSlabTargetSet ε`. -/
theorem cartExpEps_cartLogTotal {ε : ℝ} {hε : 0 < ε} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ cartSlabTargetSet ε) : cartExpEps ε (cartLogTotal ε hε q) = q := by
  let q' : cartSlabTargetOpens ε := ⟨q, mem_cartSlabTargetOpens_iff.mpr hq⟩
  rw [cartLogTotal_of_mem hq]
  have h := congrArg Subtype.val ((cartSlabDiffeomorph ε hε).apply_symm_apply q')
  rwa [cartSlabDiffeomorph_apply, coe_cartSlabMap] at h

/-- Left-inverse identity `cartLogTotal ε hε (cartExpEps ε v) = v` on `cartSlabSet ε`. -/
theorem cartLogTotal_cartExpEps {ε : ℝ} {hε : 0 < ε} {v : ℝ × ℝ × ℝ}
    (hv : v ∈ cartSlabSet ε) : cartLogTotal ε hε (cartExpEps ε v) = v := by
  have hq : cartExpEps ε v ∈ cartSlabTargetSet ε := cartExpEps_mem_cartSlabTargetSet hε hv
  exact injOn_cartExpEps_cartSlabSet hε (cartLogTotal_mem_cartSlabSet hq) hv
    (cartExpEps_cartLogTotal hq)

@[simp] theorem cartLogTotal_zero {ε : ℝ} {hε : 0 < ε} : cartLogTotal ε hε 0 = 0 := by
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ cartSlabSet ε := by
    rw [mem_cartSlabSet_iff]; simp only [Prod.snd_zero, abs_zero]; positivity
  simpa only [cartExpEps_zero] using cartLogTotal_cartExpEps (hε := hε) h0

/-- On `cartSlabTargetSet ε`, `cartLogTotal ε hε q = 0` holds if and only if `q = 0`. -/
theorem cartLogTotal_eq_zero_iff {ε : ℝ} {hε : 0 < ε} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ cartSlabTargetSet ε) : cartLogTotal ε hε q = 0 ↔ q = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [← cartExpEps_cartLogTotal (hε := hε) hq, h, cartExpEps_zero]
  · rintro rfl; exact cartLogTotal_zero

/-- Pointwise `C^∞` smoothness of `cartLogTotal ε hε` at every `q ∈ cartSlabTargetSet ε`. -/
theorem contDiffAt_cartLogTotal {ε : ℝ} {hε : 0 < ε} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ cartSlabTargetSet ε) : ContDiffAt ℝ ∞ (cartLogTotal ε hε) q := by
  let g : cartSlabTargetOpens ε → ℝ × ℝ × ℝ :=
    Subtype.val ∘ (cartSlabDiffeomorph ε hε).symm
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ g :=
    (TauCeti.isLocalDiffeomorph_subtype_val (U := cartSlabOpens ε)).contMDiff.comp
      (cartSlabDiffeomorph ε hε).symm.contMDiff
  let q' : cartSlabTargetOpens ε := ⟨q, mem_cartSlabTargetOpens_iff.mpr hq⟩
  have hfun : cartLogTotal ε hε = Subtype.val.extend g 0 :=
    funext (cartLogTotal_def ε hε)
  rw [hfun]
  exact contMDiffAt_iff_contDiffAt.mp (hg.contMDiffAt.extend_subtypeVal (x := q') 0)

/-- `C^∞` smoothness of `cartLogTotal ε hε` on the open domain `cartSlabTargetSet ε`. -/
theorem contDiffOn_cartLogTotal {ε : ℝ} {hε : 0 < ε} :
    ContDiffOn ℝ ∞ (cartLogTotal ε hε) (cartSlabTargetSet ε) :=
  fun _ hq ↦ (contDiffAt_cartLogTotal hq).contDiffWithinAt

/-- Surjectivity of `fderiv ℝ (cartLogTotal ε hε) q` at every `q ∈ cartSlabTargetSet ε`. -/
theorem surjective_fderiv_cartLogTotal {ε : ℝ} {hε : 0 < ε} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ cartSlabTargetSet ε) :
    Function.Surjective (fderiv ℝ (cartLogTotal ε hε) q) := by
  have hd_log : DifferentiableAt ℝ (cartLogTotal ε hε) q :=
    (contDiffAt_cartLogTotal hq).differentiableAt (by simp)
  have hd_exp : DifferentiableAt ℝ (cartExpEps ε) (cartLogTotal ε hε q) :=
    (contDiff_cartExpEps ε).differentiable (by simp) _
  have hev : id =ᶠ[𝓝 q] cartExpEps ε ∘ cartLogTotal ε hε := by
    filter_upwards [(isOpen_cartSlabTargetSet ε).mem_nhds hq] with z hz
    exact (cartExpEps_cartLogTotal hz).symm
  have hid : (fderiv ℝ (cartExpEps ε) (cartLogTotal ε hε q)).comp
      (fderiv ℝ (cartLogTotal ε hε) q) = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
    ((hd_exp.hasFDerivAt.comp q hd_log.hasFDerivAt).congr_of_eventuallyEq hev).unique
      (hasFDerivAt_id q)
  have hinj : Function.Injective (fderiv ℝ (cartLogTotal ε hε) q).toLinearMap :=
    Function.LeftInverse.injective fun u ↦ by simpa using DFunLike.congr_fun hid u
  exact LinearMap.surjective_of_injective hinj

/-! ### 2. Conical Tangent Rays of `expEps` at the Conjugate Angle -/

/-- Tangent vector `(∂/∂θ) expEps ε θ φ r|_{θ = θ₀}` of the radial exponential map at the
conjugate angle `r |sin θ₀| = 2π ε`, sweeping out a cone in `ℝ³` as `φ` varies. -/
@[nolint defsWithUnderscore]
def conicalRayVec (ε θ₀ φ : ℝ) : ℝ × ℝ × ℝ :=
  let s := Real.sign (Real.sin θ₀)
  (s * (2 * Real.pi * ε * Real.cos θ₀ ^ 2 / Real.sin θ₀ ^ 2) * Real.cos φ,
    s * (2 * Real.pi * ε * Real.cos θ₀ ^ 2 / Real.sin θ₀ ^ 2) * Real.sin φ,
    -(s * (2 * Real.pi * ε ^ 2 * Real.cos θ₀ ^ 3 / Real.sin θ₀ ^ 3)))

theorem conicalRayVec_def (ε θ₀ φ : ℝ) :
    conicalRayVec ε θ₀ φ =
      (Real.sign (Real.sin θ₀) *
          (2 * Real.pi * ε * Real.cos θ₀ ^ 2 / Real.sin θ₀ ^ 2) * Real.cos φ,
        Real.sign (Real.sin θ₀) *
          (2 * Real.pi * ε * Real.cos θ₀ ^ 2 / Real.sin θ₀ ^ 2) * Real.sin φ,
        -(Real.sign (Real.sin θ₀) *
          (2 * Real.pi * ε ^ 2 * Real.cos θ₀ ^ 3 / Real.sin θ₀ ^ 3))) := by rfl

@[simp] theorem conicalRayVec_fst (ε θ₀ φ : ℝ) :
    (conicalRayVec ε θ₀ φ).1 =
      Real.sign (Real.sin θ₀) *
        (2 * Real.pi * ε * Real.cos θ₀ ^ 2 / Real.sin θ₀ ^ 2) * Real.cos φ := by rfl

@[simp] theorem conicalRayVec_snd_fst (ε θ₀ φ : ℝ) :
    (conicalRayVec ε θ₀ φ).2.1 =
      Real.sign (Real.sin θ₀) *
        (2 * Real.pi * ε * Real.cos θ₀ ^ 2 / Real.sin θ₀ ^ 2) * Real.sin φ := by rfl

@[simp] theorem conicalRayVec_snd_snd (ε θ₀ φ : ℝ) :
    (conicalRayVec ε θ₀ φ).2.2 =
      -(Real.sign (Real.sin θ₀) *
        (2 * Real.pi * ε ^ 2 * Real.cos θ₀ ^ 3 / Real.sin θ₀ ^ 3)) := by rfl

/-- Explicit derivative of `θ ↦ expEps ε θ φ r` at any angle `θ₀` with `sin θ₀ ≠ 0` satisfying
`r |sin θ₀| = 2π ε`. -/
theorem hasDerivAt_expEps_conjAngle_of_sin_ne_zero {ε θ₀ r : ℝ} (hε : 0 < ε)
    (hsin : Real.sin θ₀ ≠ 0) (hr : r * |Real.sin θ₀| = 2 * Real.pi * ε) (φ : ℝ) :
    HasDerivAt (fun θ ↦ expEps ε θ φ r) (conicalRayVec ε θ₀ φ) θ₀ := by
  set s := Real.sign (Real.sin θ₀)
  have hs_props : Real.sin (s * (2 * Real.pi)) = 0 ∧ Real.cos (s * (2 * Real.pi)) = 1 ∧
      Real.sin θ₀ / ε * r = s * (2 * Real.pi) ∧
      Real.cos θ₀ / ε * r = s * (2 * Real.pi * Real.cos θ₀ / Real.sin θ₀) := by
    rcases lt_or_gt_of_ne hsin with hneg | hpos
    · have hs : s = -1 := Real.sign_of_neg hneg
      have hr' : -r * Real.sin θ₀ = 2 * Real.pi * ε := by
        rw [abs_of_neg hneg] at hr; linarith
      refine ⟨by rw [hs]; simp [Real.sin_two_pi], by rw [hs]; simp [Real.cos_two_pi], ?_, ?_⟩
      · rw [hs]; field_simp [hε.ne']; linarith
      · rw [hs]; field_simp [hε.ne', hsin]; linear_combination -Real.cos θ₀ * hr'
    · have hs : s = 1 := Real.sign_of_pos hpos
      have hr' : r * Real.sin θ₀ = 2 * Real.pi * ε := by
        rwa [abs_of_pos hpos] at hr
      refine ⟨by rw [hs]; simp [Real.sin_two_pi], by rw [hs]; simp [Real.cos_two_pi], ?_, ?_⟩
      · rw [hs]; field_simp [hε.ne']; linarith
      · rw [hs]; field_simp [hε.ne', hsin]; linear_combination Real.cos θ₀ * hr'
  obtain ⟨hsin_τ₀, hcos_τ₀, hτ₀, hτ'_val⟩ := hs_props
  let τ : ℝ → ℝ := fun θ ↦ Real.sin θ / ε * r
  have hτ_deriv : HasDerivAt τ (s * (2 * Real.pi * Real.cos θ₀ / Real.sin θ₀)) θ₀ :=
    (((Real.hasDerivAt_sin θ₀).div_const ε).mul_const r).congr_deriv hτ'_val
  have hsin_τ : HasDerivAt (fun θ ↦ Real.sin (τ θ))
      (s * (2 * Real.pi * Real.cos θ₀ / Real.sin θ₀)) θ₀ :=
    ((Real.hasDerivAt_sin (τ θ₀)).comp θ₀ hτ_deriv).congr_deriv
      (by dsimp [τ]; rw [hτ₀, hcos_τ₀, one_mul])
  have hcos_sub : HasDerivAt (fun θ ↦ Real.cos (τ θ) - 1) 0 θ₀ :=
    (((Real.hasDerivAt_cos (τ θ₀)).comp θ₀ hτ_deriv).sub_const 1).congr_deriv
      (by dsimp [τ]; rw [hτ₀, hsin_τ₀, neg_zero, zero_mul])
  have hcot : DifferentiableAt ℝ (fun θ ↦ ε * Real.cos θ / Real.sin θ) θ₀ :=
    ((differentiableAt_const ε).mul Real.differentiableAt_cos).div Real.differentiableAt_sin hsin
  have hB1 : HasDerivAt (fun θ ↦ Real.cos φ * Real.sin (τ θ) + Real.sin φ * (Real.cos (τ θ) - 1))
      (Real.cos φ * (s * (2 * Real.pi * Real.cos θ₀ / Real.sin θ₀))) θ₀ :=
    ((hsin_τ.const_mul (Real.cos φ)).add (hcos_sub.const_mul (Real.sin φ))).congr_deriv (by ring)
  have hB2 : HasDerivAt (fun θ ↦ Real.sin φ * Real.sin (τ θ) - Real.cos φ * (Real.cos (τ θ) - 1))
      (Real.sin φ * (s * (2 * Real.pi * Real.cos θ₀ / Real.sin θ₀))) θ₀ :=
    ((hsin_τ.const_mul (Real.sin φ)).sub (hcos_sub.const_mul (Real.cos φ))).congr_deriv (by ring)
  have hx : HasDerivAt (fun θ ↦ (ε * Real.cos θ / Real.sin θ) *
        (Real.cos φ * Real.sin (τ θ) + Real.sin φ * (Real.cos (τ θ) - 1)))
      (s * (2 * Real.pi * ε * Real.cos θ₀ ^ 2 / Real.sin θ₀ ^ 2) * Real.cos φ) θ₀ :=
    (hcot.hasDerivAt.mul hB1).congr_deriv
      (by dsimp [τ]; rw [hτ₀, hsin_τ₀, hcos_τ₀]; field_simp [hsin]; ring)
  have hy : HasDerivAt (fun θ ↦ (ε * Real.cos θ / Real.sin θ) *
        (Real.sin φ * Real.sin (τ θ) - Real.cos φ * (Real.cos (τ θ) - 1)))
      (s * (2 * Real.pi * ε * Real.cos θ₀ ^ 2 / Real.sin θ₀ ^ 2) * Real.sin φ) θ₀ :=
    (hcot.hasDerivAt.mul hB2).congr_deriv
      (by dsimp [τ]; rw [hτ₀, hsin_τ₀, hcos_τ₀]; field_simp [hsin]; ring)
  have hcot_sq : HasDerivAt (fun θ ↦ (Real.cos θ / Real.sin θ) ^ 2)
      (-2 * Real.cos θ₀ / Real.sin θ₀ ^ 3) θ₀ := by
    have hq : HasDerivAt (fun θ ↦ Real.cos θ / Real.sin θ) (-1 / Real.sin θ₀ ^ 2) θ₀ :=
      ((Real.hasDerivAt_cos θ₀).div (Real.hasDerivAt_sin θ₀) hsin).congr_deriv
        (by field_simp [hsin]; linear_combination -Real.cos_sq_add_sin_sq θ₀)
    exact (hq.pow 2).congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one]; field_simp [hsin]; ring)
  have hτ_sub : HasDerivAt (fun θ ↦ τ θ - Real.sin (τ θ)) 0 θ₀ :=
    (hτ_deriv.sub hsin_τ).congr_deriv (sub_self _)
  have hz : HasDerivAt
      (fun θ ↦ (ε ^ 2 / 2) * ((Real.cos θ / Real.sin θ) ^ 2 * (τ θ - Real.sin (τ θ))) +
        ε ^ 2 * τ θ)
      (-(s * (2 * Real.pi * ε ^ 2 * Real.cos θ₀ ^ 3 / Real.sin θ₀ ^ 3))) θ₀ := by
    have hmul_z := (hcot_sq.mul hτ_sub).const_mul (ε ^ 2 / 2)
    have hadd_z := hmul_z.add (hτ_deriv.const_mul (ε ^ 2))
    refine hadd_z.congr_deriv ?_
    dsimp only [τ]
    rw [hτ₀, hsin_τ₀, sub_zero, mul_zero, add_zero,
      show Real.cos θ₀ ^ 3 = Real.cos θ₀ * Real.cos θ₀ ^ 2 by ring, Real.cos_sq']
    field_simp [hsin]
    ring
  have hev : (fun θ ↦ ((ε * Real.cos θ / Real.sin θ) *
        (Real.cos φ * Real.sin (τ θ) + Real.sin φ * (Real.cos (τ θ) - 1)),
      (ε * Real.cos θ / Real.sin θ) *
        (Real.sin φ * Real.sin (τ θ) - Real.cos φ * (Real.cos (τ θ) - 1)),
      (ε ^ 2 / 2) * ((Real.cos θ / Real.sin θ) ^ 2 * (τ θ - Real.sin (τ θ))) +
        ε ^ 2 * τ θ)) =ᶠ[𝓝 θ₀] fun θ ↦ expEps ε θ φ r := by
    filter_upwards [(isOpen_ne.preimage Real.continuous_sin).mem_nhds hsin] with θ
      (hsinθ : Real.sin θ ≠ 0)
    rw [expEps_of_sin_ne_zero hε.ne' hsinθ φ r]
    dsimp only [τ]
    have h1 : 1 - ε ^ 2 * (Real.sin θ / ε) ^ 2 = Real.cos θ ^ 2 := by
      rw [show ε ^ 2 * (Real.sin θ / ε) ^ 2 = Real.sin θ ^ 2 by field_simp [hε.ne']]
      linarith [Real.cos_sq_add_sin_sq θ]
    rw [h1]
    ext <;> dsimp only <;> field_simp [hε.ne', hsinθ]
  rw [conicalRayVec_def]
  exact (hx.prodMk (hy.prodMk hz)).congr_of_eventuallyEq hev.symm

/-- Explicit derivative `HasDerivAt (fun θ ↦ expEps ε θ φ r) (conicalRayVec ε θ₀ φ) θ₀` for
`θ₀ ∈ (-π/2, 0) ∪ (0, π/2)` with `r |sin θ₀| = 2π ε`. -/
theorem hasDerivAt_expEps_conjAngle {ε θ₀ r : ℝ} (hε : 0 < ε)
    (hθ₀ : θ₀ ∈ Ioo (-(Real.pi / 2)) 0 ∪ Ioo 0 (Real.pi / 2))
    (hr : r * |Real.sin θ₀| = 2 * Real.pi * ε) (φ : ℝ) :
    HasDerivAt (fun θ ↦ expEps ε θ φ r) (conicalRayVec ε θ₀ φ) θ₀ := by
  have hsin : Real.sin θ₀ ≠ 0 := by
    rcases hθ₀ with hneg | hpos
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg.2 (by linarith [hneg.1, Real.pi_pos])).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos.1 (by linarith [hpos.2, Real.pi_pos])).ne'
  exact hasDerivAt_expEps_conjAngle_of_sin_ne_zero hε hsin hr φ

/-- Any continuous linear functional `L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ` vanishing on the three conical
tangent rays at `φ = 0`, `φ = π`, and `φ = π / 2` for `θ₀ ∈ (-π/2, 0) ∪ (0, π/2)` is zero. -/
theorem eq_zero_of_apply_conicalRayVec_eq_zero {ε θ₀ : ℝ} (hε : 0 < ε)
    (hθ₀ : θ₀ ∈ Ioo (-(Real.pi / 2)) 0 ∪ Ioo 0 (Real.pi / 2))
    {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ}
    (h0 : L (conicalRayVec ε θ₀ 0) = 0)
    (hpi : L (conicalRayVec ε θ₀ Real.pi) = 0)
    (hpi2 : L (conicalRayVec ε θ₀ (Real.pi / 2)) = 0) : L = 0 := by
  have hsin : Real.sin θ₀ ≠ 0 := by
    rcases hθ₀ with hneg | hpos
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg.2 (by linarith [hneg.1, Real.pi_pos])).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos.1 (by linarith [hpos.2, Real.pi_pos])).ne'
  have hcos : 0 < Real.cos θ₀ := by
    rcases hθ₀ with hneg | hpos
    · exact Real.cos_pos_of_mem_Ioo ⟨hneg.1, by linarith [hneg.2, Real.pi_pos]⟩
    · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hpos.1, Real.pi_pos], hpos.2⟩
  have hs_ne : Real.sign (Real.sin θ₀) ≠ 0 := by
    rcases lt_or_gt_of_ne hsin with hneg | hpos
    · rw [Real.sign_of_neg hneg]; norm_num
    · rw [Real.sign_of_pos hpos]; norm_num
  set a := Real.sign (Real.sin θ₀) * (2 * Real.pi * ε * Real.cos θ₀ ^ 2 / Real.sin θ₀ ^ 2)
  set b := -(Real.sign (Real.sin θ₀) *
    (2 * Real.pi * ε ^ 2 * Real.cos θ₀ ^ 3 / Real.sin θ₀ ^ 3))
  have ha_ne : a ≠ 0 := mul_ne_zero hs_ne (div_ne_zero (by positivity) (pow_ne_zero 2 hsin))
  have hb_ne : b ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hs_ne (div_ne_zero (by positivity) (pow_ne_zero 3 hsin)))
  have hv0 : conicalRayVec ε θ₀ 0 = (a, 0, b) := by
    rw [conicalRayVec_def, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  have hvpi : conicalRayVec ε θ₀ Real.pi = (-a, 0, b) := by
    rw [conicalRayVec_def, Real.cos_pi, Real.sin_pi, mul_neg_one, mul_zero]
  have hvpi2 : conicalRayVec ε θ₀ (Real.pi / 2) = (0, a, b) := by
    rw [conicalRayVec_def, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one]
  rw [hv0] at h0; rw [hvpi] at hpi; rw [hvpi2] at hpi2
  have he1 : L (1, 0, 0) = 0 := by
    have hsub : L ((2 * a) • ((1, 0, 0) : ℝ × ℝ × ℝ)) = L (a, 0, b) - L (-a, 0, b) := by
      rw [← map_sub]; congr 1
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    rw [map_smul, smul_eq_mul, h0, hpi, sub_zero] at hsub
    exact (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero ha_ne)
  have he3 : L (0, 0, 1) = 0 := by
    have hadd : L ((2 * b) • ((0, 0, 1) : ℝ × ℝ × ℝ)) = L (a, 0, b) + L (-a, 0, b) := by
      rw [← map_add]; congr 1
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
    rw [map_smul, smul_eq_mul, h0, hpi, add_zero] at hadd
    exact (mul_eq_zero.mp hadd).resolve_left (mul_ne_zero two_ne_zero hb_ne)
  have he2 : L (0, 1, 0) = 0 := by
    have hlin : L (a • ((0, 1, 0) : ℝ × ℝ × ℝ)) = L (0, a, b) - b • L (0, 0, 1) := by
      rw [← map_smul, ← map_sub]; congr 1; ext <;> simp
    rw [map_smul, smul_eq_mul, hpi2, he3, smul_zero, sub_zero] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left ha_ne
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hu : u = u.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + u.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) +
      u.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by ext <;> simp
  rw [zero_apply, hu, map_add, map_add, map_smul, map_smul, map_smul,
    he1, he2, he3, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

/-! ### 3. Remark 1: Pole Parameterizations at `r = 2π ε` and Vanishing `2 × 2` Jacobian Minors -/

/-- Upper polar-cap parameterization `(h₁⁰, h₂⁰) ↦ Exp_ε((2π ε) (h₁⁰, h₂⁰, ε √(1 - h₁⁰² - h₂⁰²)))`
of the critical sphere of radius `2π ε` near `(0, 0, 2π ε²)`. -/
@[nolint defsWithUnderscore]
def spherePoleParamPos (ε : ℝ) (h : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cartExpEps ε ((2 * Real.pi * ε) • (h.1, h.2, ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2)))

theorem spherePoleParamPos_def (ε : ℝ) (h : ℝ × ℝ) :
    spherePoleParamPos ε h =
      cartExpEps ε
        ((2 * Real.pi * ε) • (h.1, h.2, ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2))) := by rfl

@[simp] theorem spherePoleParamPos_zero (ε : ℝ) :
    spherePoleParamPos ε (0, 0) = (0, 0, 2 * Real.pi * ε ^ 2) := by
  have hu : ((0, 0, ε * Real.sqrt (1 - (0 : ℝ) ^ 2 - (0 : ℝ) ^ 2)) : ℝ × ℝ × ℝ) =
      unitTangent ε (Real.pi / 2) 0 := by ext <;> simp
  rw [spherePoleParamPos_def, hu, ← expEps_def, expEps_pi_div_two]
  exact Prod.ext rfl (Prod.ext rfl (by ring))

/-- Lower polar-cap parameterization
`(h₁⁰, h₂⁰) ↦ Exp_ε((2π ε) (h₁⁰, h₂⁰, -ε √(1 - h₁⁰² - h₂⁰²)))` of the critical sphere of radius
`2π ε` near `(0, 0, -2π ε²)`. -/
@[nolint defsWithUnderscore]
def spherePoleParamNeg (ε : ℝ) (h : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cartExpEps ε ((2 * Real.pi * ε) • (h.1, h.2, -(ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2))))

theorem spherePoleParamNeg_def (ε : ℝ) (h : ℝ × ℝ) :
    spherePoleParamNeg ε h =
      cartExpEps ε
        ((2 * Real.pi * ε) • (h.1, h.2, -(ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2)))) := by rfl

@[simp] theorem spherePoleParamNeg_zero (ε : ℝ) :
    spherePoleParamNeg ε (0, 0) = (0, 0, -(2 * Real.pi * ε ^ 2)) := by
  have hcos : Real.cos (-Real.pi / 2) = 0 := by
    rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  have hsin : Real.sin (-Real.pi / 2) = -1 := by
    rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  have hu : ((0, 0, -(ε * Real.sqrt (1 - (0 : ℝ) ^ 2 - (0 : ℝ) ^ 2))) : ℝ × ℝ × ℝ) =
      unitTangent ε (-Real.pi / 2) 0 := by ext <;> simp [hcos, hsin]
  rw [spherePoleParamNeg_def, hu, ← expEps_def, expEps_neg_pi_div_two]
  exact Prod.ext rfl (Prod.ext rfl (by ring))

private lemma spherePoleVec_sign_mem_and_norm {ε c : ℝ} (hε : 0 < ε) (hc : c = 1 ∨ c = -1)
    {h : ℝ × ℝ} (hh_pos : 0 < h.1 ^ 2 + h.2 ^ 2) (hh_le : h.1 ^ 2 + h.2 ^ 2 ≤ 1) :
    (2 * Real.pi * ε) • (h.1, h.2, c * (ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2))) ∈ cartSlabSet ε ∧
      ‖(tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm
        ((2 * Real.pi * ε) • (h.1, h.2, c * (ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2))))‖ =
        2 * Real.pi * ε := by
  have hrad_nn : 0 ≤ 1 - h.1 ^ 2 - h.2 ^ 2 := by linarith
  have hsqrt_lt : Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2) < 1 := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_lt_sqrt hrad_nn (by linarith : 1 - h.1 ^ 2 - h.2 ^ 2 < 1)
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2) := Real.sqrt_nonneg _
  have hc_abs : |c| = 1 := by rcases hc with rfl | rfl <;> simp
  have hc_sq : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [mem_cartSlabSet_iff]
    simp only [Prod.smul_snd, smul_eq_mul, abs_mul, hc_abs, one_mul]
    rw [abs_of_pos zero_lt_two, abs_of_pos Real.pi_pos, abs_of_pos hε, abs_of_nonneg hsqrt_nn,
      show 2 * Real.pi * ε * (ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2)) =
        (2 * Real.pi * ε ^ 2) * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2) by ring]
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left hsqrt_lt (by positivity : 0 < 2 * Real.pi * ε ^ 2)
  · refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [heisenbergSpace_norm_sq_eq, ContinuousLinearEquiv.apply_symm_apply,
      ofHeisenberg_toHeisenberg]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, contactOneForm_apply,
      Prod.fst_zero, Prod.snd_zero, zero_div, zero_mul, add_zero, sub_zero]
    simp only [mul_pow, hc_sq, one_mul, Real.sq_sqrt hrad_nn]
    field_simp [hε.ne']; ring

/-- On `0 < h₁² + h₂² ≤ 1`, both upper and lower critical-sphere tangent vectors lie inside
`cartSlabSet ε` and have `HeisenbergSpace ε hε` norm `2π ε`. -/
theorem spherePoleVec_mem_cartSlabSet {ε : ℝ} (hε : 0 < ε) {h : ℝ × ℝ}
    (hh_pos : 0 < h.1 ^ 2 + h.2 ^ 2) (hh_le : h.1 ^ 2 + h.2 ^ 2 ≤ 1) :
    (2 * Real.pi * ε) • (h.1, h.2, ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2)) ∈ cartSlabSet ε ∧
      (2 * Real.pi * ε) • (h.1, h.2, -(ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2))) ∈ cartSlabSet ε ∧
      ‖(tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm
        ((2 * Real.pi * ε) • (h.1, h.2, ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2)))‖ =
        2 * Real.pi * ε ∧
      ‖(tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm
        ((2 * Real.pi * ε) • (h.1, h.2, -(ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2))))‖ =
        2 * Real.pi * ε := by
  obtain ⟨hm1, hn1⟩ := spherePoleVec_sign_mem_and_norm hε (Or.inl rfl) hh_pos hh_le
  obtain ⟨hm2, hn2⟩ := spherePoleVec_sign_mem_and_norm hε (Or.inr rfl) hh_pos hh_le
  rw [one_mul] at hm1 hn1; rw [neg_one_mul] at hm2 hn2
  exact ⟨hm1, hm2, hn1, hn2⟩

private lemma contDiffOn_sqrt_unitDisk :
    ContDiffOn ℝ ∞ (fun h : ℝ × ℝ ↦ Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2))
      {h : ℝ × ℝ | h.1 ^ 2 + h.2 ^ 2 < 1} := fun h hh ↦
  ((Real.contDiffAt_sqrt (by dsimp at hh; linarith)).comp h
    ((contDiffAt_const.sub (contDiffAt_fst.pow 2)).sub (contDiffAt_snd.pow 2))).contDiffWithinAt

/-- `C^∞` smoothness of `spherePoleParamPos ε` on the open unit disk `{h | h₁² + h₂² < 1}`. -/
theorem contDiffOn_spherePoleParamPos (ε : ℝ) :
    ContDiffOn ℝ ∞ (spherePoleParamPos ε) {h : ℝ × ℝ | h.1 ^ 2 + h.2 ^ 2 < 1} := by
  rw [show spherePoleParamPos ε = cartExpEps ε ∘ fun h : ℝ × ℝ ↦
      (2 * Real.pi * ε) • (h.1, h.2, ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2)) from
    funext (spherePoleParamPos_def ε)]
  exact ((contDiff_cartExpEps ε).of_le le_top).comp_contDiffOn
    ((contDiffOn_const (c := 2 * Real.pi * ε)).smul
      (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk
        ((contDiffOn_const (c := ε)).mul contDiffOn_sqrt_unitDisk))))

/-- `C^∞` smoothness of `spherePoleParamNeg ε` on the open unit disk `{h | h₁² + h₂² < 1}`. -/
theorem contDiffOn_spherePoleParamNeg (ε : ℝ) :
    ContDiffOn ℝ ∞ (spherePoleParamNeg ε) {h : ℝ × ℝ | h.1 ^ 2 + h.2 ^ 2 < 1} := by
  rw [show spherePoleParamNeg ε = cartExpEps ε ∘ fun h : ℝ × ℝ ↦
      (2 * Real.pi * ε) • (h.1, h.2, -(ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2))) from
    funext (spherePoleParamNeg_def ε)]
  exact ((contDiff_cartExpEps ε).of_le le_top).comp_contDiffOn
    ((contDiffOn_const (c := 2 * Real.pi * ε)).smul
      (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk
        ((contDiffOn_const (c := ε)).mul contDiffOn_sqrt_unitDisk).neg)))

private lemma hasFDerivAt_sqrt_unitDisk_zero :
    HasFDerivAt (fun h : ℝ × ℝ ↦ Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2))
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
  have h1 : HasFDerivAt (fun h : ℝ × ℝ ↦ h.1 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.pow 2).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
  have h2 : HasFDerivAt (fun h : ℝ × ℝ ↦ h.2 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.pow 2).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hpoly : HasFDerivAt (fun h : ℝ × ℝ ↦ 1 - h.1 ^ 2 - h.2 ^ 2)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) :=
    (((hasFDerivAt_const (1 : ℝ) ((0, 0) : ℝ × ℝ)).sub h1).sub h2).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hsq : HasFDerivAt Real.sqrt
      (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt 1)))
      (1 - (0 : ℝ) ^ 2 - (0 : ℝ) ^ 2) := by
    simpa only [sub_zero, zero_pow two_ne_zero] using
      (Real.hasDerivAt_sqrt one_ne_zero).hasFDerivAt
  exact (hsq.comp (0, 0) hpoly).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)

private def poleVecLinearMap (ε : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (2 * Real.pi * ε) •
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)))

private lemma hasFDerivAt_spherePoleParam_sign_zero {ε c : ℝ} (hε : 0 < ε) (hc : c = 1 ∨ c = -1) :
    HasFDerivAt (fun h : ℝ × ℝ ↦
        cartExpEps ε ((2 * Real.pi * ε) • (h.1, h.2, c * (ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2)))))
      (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) (0, 0) := by
  let V : ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun h ↦ (2 * Real.pi * ε) • (h.1, h.2, c * (ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2)))
  have hz : HasFDerivAt (fun h : ℝ × ℝ ↦ c * (ε * Real.sqrt (1 - h.1 ^ 2 - h.2 ^ 2)))
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) :=
    ((hasFDerivAt_sqrt_unitDisk_zero.const_mul ε).const_mul c).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hV : HasFDerivAt V (poleVecLinearMap ε) (0, 0) :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk hz)).const_smul (2 * Real.pi * ε))
  have hV0 : V (0, 0) = (0, 0, c * (2 * Real.pi * ε ^ 2)) := by
    dsimp [V]
    refine Prod.ext (by ring) (Prod.ext (by ring) ?_)
    simp only [zero_pow two_ne_zero, sub_zero, Real.sqrt_one, mul_one]; ring
  have hexp : HasFDerivAt (cartExpEps ε)
      (fderiv ℝ (cartExpEps ε) (0, 0, c * (2 * Real.pi * ε ^ 2))) (V (0, 0)) := by
    rw [hV0]; exact ((contDiff_cartExpEps ε).differentiable (by simp) _).hasFDerivAt
  have htrig : Real.sinc (c * (2 * Real.pi)) = 0 ∧ cosSubOneDiv (c * (2 * Real.pi)) = 0 := by
    rcases hc with rfl | rfl
    · rw [one_mul, Real.sinc_of_ne_zero Real.two_pi_pos.ne',
        cosSubOneDiv_of_ne_zero Real.two_pi_pos.ne', Real.sin_two_pi, Real.cos_two_pi]
      simp
    · have hne : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr Real.two_pi_pos.ne'
      rw [neg_one_mul, Real.sinc_of_ne_zero hne, cosSubOneDiv_of_ne_zero hne,
        Real.sin_neg, Real.sin_two_pi, Real.cos_neg, Real.cos_two_pi]
      simp
  have hcomp : (fderiv ℝ (cartExpEps ε) (0, 0, c * (2 * Real.pi * ε ^ 2))).comp
      (poleVecLinearMap ε) = 0 := by
    refine ContinuousLinearMap.ext fun dh ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, zero_apply, poleVecLinearMap, smul_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [fderiv_cartExpEps_apply,
      show c * (2 * Real.pi * ε ^ 2) / ε ^ 2 = c * (2 * Real.pi) by field_simp [hε.ne'],
      htrig.1, htrig.2]
    simp
  exact (hexp.comp (0, 0) hV).congr_fderiv hcomp

/-- Vanishing of the Fréchet derivative of `spherePoleParamPos ε` at `(0, 0)` for `0 < ε`. -/
theorem hasFDerivAt_spherePoleParamPos_zero {ε : ℝ} (hε : 0 < ε) :
    HasFDerivAt (spherePoleParamPos ε) (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) (0, 0) := by
  simpa only [one_mul, ← spherePoleParamPos_def] using
    hasFDerivAt_spherePoleParam_sign_zero hε (Or.inl rfl)

/-- For `0 < ε`, `fderiv ℝ (spherePoleParamPos ε) (0, 0) = 0`. -/
@[simp] theorem fderiv_spherePoleParamPos_zero {ε : ℝ} (hε : 0 < ε) :
    fderiv ℝ (spherePoleParamPos ε) (0, 0) = 0 :=
  (hasFDerivAt_spherePoleParamPos_zero hε).fderiv

/-- Vanishing of the Fréchet derivative of `spherePoleParamNeg ε` at `(0, 0)` for `0 < ε`. -/
theorem hasFDerivAt_spherePoleParamNeg_zero {ε : ℝ} (hε : 0 < ε) :
    HasFDerivAt (spherePoleParamNeg ε) (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) (0, 0) := by
  simpa only [neg_one_mul, ← spherePoleParamNeg_def] using
    hasFDerivAt_spherePoleParam_sign_zero hε (Or.inr rfl)

/-- For `0 < ε`, `fderiv ℝ (spherePoleParamNeg ε) (0, 0) = 0`. -/
@[simp] theorem fderiv_spherePoleParamNeg_zero {ε : ℝ} (hε : 0 < ε) :
    fderiv ℝ (spherePoleParamNeg ε) (0, 0) = 0 :=
  (hasFDerivAt_spherePoleParamNeg_zero hε).fderiv

private lemma det_fderiv_minors_of_hasFDerivAt_zero {F : (ℝ × ℝ) → (ℝ × ℝ × ℝ)}
    (hF : HasFDerivAt F (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) (0, 0)) :
    LinearMap.det (fderiv ℝ (fun h : ℝ × ℝ ↦ ((F h).1, (F h).2.1)) (0, 0)).toLinearMap = 0 ∧
      LinearMap.det (fderiv ℝ (fun h : ℝ × ℝ ↦ ((F h).1, (F h).2.2)) (0, 0)).toLinearMap = 0 ∧
      LinearMap.det
        (fderiv ℝ (fun h : ℝ × ℝ ↦ ((F h).2.1, (F h).2.2)) (0, 0)).toLinearMap = 0 := by
  have hproj (proj : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
      LinearMap.det (fderiv ℝ (fun h : ℝ × ℝ ↦ proj (F h)) (0, 0)).toLinearMap = 0 := by
    have hcomp : HasFDerivAt (proj ∘ F) (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
      simpa only [ContinuousLinearMap.comp_zero] using proj.hasFDerivAt.comp (0, 0) hF
    rw [show (fun h : ℝ × ℝ ↦ proj (F h)) = proj ∘ F from rfl, hcomp.fderiv,
      ContinuousLinearMap.toLinearMap_zero, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hker
    have hmem : ((1, 0) : ℝ × ℝ) ∈ LinearMap.ker (0 : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := by simp
    rw [hker, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  let proj₁ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let proj₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let proj₃ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  exact ⟨hproj (proj₁.prod proj₂), hproj (proj₁.prod proj₃), hproj (proj₂.prod proj₃)⟩

/-- Vanishing of all three `2 × 2` Jacobian minors `∂(x, y)/∂(h₁⁰, h₂⁰)`, `∂(x, z)/∂(h₁⁰, h₂⁰)`,
and `∂(y, z)/∂(h₁⁰, h₂⁰)` of `spherePoleParamPos ε` at `(0, 0)` for `0 < ε`. -/
theorem det_fderiv_spherePoleParamPos_minors_zero {ε : ℝ} (hε : 0 < ε) :
    LinearMap.det
        (fderiv ℝ (fun h : ℝ × ℝ ↦
          ((spherePoleParamPos ε h).1, (spherePoleParamPos ε h).2.1)) (0, 0)).toLinearMap = 0 ∧
      LinearMap.det
        (fderiv ℝ (fun h : ℝ × ℝ ↦
          ((spherePoleParamPos ε h).1, (spherePoleParamPos ε h).2.2)) (0, 0)).toLinearMap = 0 ∧
      LinearMap.det
        (fderiv ℝ (fun h : ℝ × ℝ ↦
          ((spherePoleParamPos ε h).2.1, (spherePoleParamPos ε h).2.2)) (0, 0)).toLinearMap = 0 :=
  det_fderiv_minors_of_hasFDerivAt_zero (hasFDerivAt_spherePoleParamPos_zero hε)

/-- Vanishing of all three `2 × 2` Jacobian minors `∂(x, y)/∂(h₁⁰, h₂⁰)`, `∂(x, z)/∂(h₁⁰, h₂⁰)`,
and `∂(y, z)/∂(h₁⁰, h₂⁰)` of `spherePoleParamNeg ε` at `(0, 0)` for `0 < ε`. -/
theorem det_fderiv_spherePoleParamNeg_minors_zero {ε : ℝ} (hε : 0 < ε) :
    LinearMap.det
        (fderiv ℝ (fun h : ℝ × ℝ ↦
          ((spherePoleParamNeg ε h).1, (spherePoleParamNeg ε h).2.1)) (0, 0)).toLinearMap = 0 ∧
      LinearMap.det
        (fderiv ℝ (fun h : ℝ × ℝ ↦
          ((spherePoleParamNeg ε h).1, (spherePoleParamNeg ε h).2.2)) (0, 0)).toLinearMap = 0 ∧
      LinearMap.det
        (fderiv ℝ (fun h : ℝ × ℝ ↦
          ((spherePoleParamNeg ε h).2.1, (spherePoleParamNeg ε h).2.2)) (0, 0)).toLinearMap = 0 :=
  det_fderiv_minors_of_hasFDerivAt_zero (hasFDerivAt_spherePoleParamNeg_zero hε)

end Papers.arxiv_2511_20491
