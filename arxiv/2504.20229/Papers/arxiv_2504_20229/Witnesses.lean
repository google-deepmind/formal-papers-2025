module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Linde, "An improved bound for the
   ground state of a Schrödinger operator on a loop", arXiv:2504.20229 (v2),
   https://arxiv.org/abs/2504.20229. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PlanarCurve.SupportFunction
public import Papers.arxiv_2504_20229.CurvePrelims
public import Papers.arxiv_2504_20229.Defs
public import Papers.arxiv_2504_20229.GroundState

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Canonical Support-Function Bridge and Non-Vacuity Witnesses

This module connects the arc-length loop formalism of `Papers.arxiv_2504_20229` to canonical
support-parametrized strictly convex planar curves `Geometry.SupportConvexCurve` and supplies
explicit intended-domain non-vacuity witnesses for Helmut Linde's paper *An improved bound for the
ground state energy of a Schrödinger operator on a loop* (`arXiv:2504.20229v2`):

1. **Support-function bridge** (`exists_loop_of_supportConvexCurve`): every $C^\infty$
   `Geometry.SupportConvexCurve` of perimeter $2\pi$ reparametrizes by arc length to a smooth
   strictly convex closed loop `γ : ℝ → ℂ` (`IsSmoothStrictlyConvexLoop γ`) together with an
   oriented tangent-angle function `φ : ℝ → ℝ` (`IsTangentAngle φ`) satisfying
   `curvature γ s = C.curvature (φ s - π / 2)` and `deriv φ s = curvature γ s`.
2. **Unit circle benchmark** (`unitCircleLoop`, `isSmoothStrictlyConvexLoop_unitCircleLoop`,
   `curvature_unitCircleLoop`, `loopGroundEnergy_unitCircleLoop`): the unit circle has constant
   curvature `1` and ground state energy `loopGroundEnergy unitCircleLoop = 1`.
3. **Non-circular, non-centrally-symmetric oval witness** (`ovalSupportCurve`,
   `contDiff_ovalSupportCurve_h`, `perimeter_ovalSupportCurve`, `not_isCircle_ovalSupportCurve`,
   `not_isCentrallySymmetric_ovalSupportCurve`, `exists_noncircular_smoothStrictlyConvexLoop`):
   the three-lobed convex oval with support function `h(ψ) = 1 + (1 / 20) cos(3ψ)` has perimeter
   `2π`, is neither circular nor centrally symmetric, and induces a smooth strictly convex loop
   with non-constant curvature.

## Main declarations

* `Papers.arxiv_2504_20229.exists_loop_of_supportConvexCurve`
* `Papers.arxiv_2504_20229.unitCircleLoop`
* `Papers.arxiv_2504_20229.isSmoothStrictlyConvexLoop_unitCircleLoop`
* `Papers.arxiv_2504_20229.curvature_unitCircleLoop`
* `Papers.arxiv_2504_20229.loopGroundEnergy_unitCircleLoop`
* `Papers.arxiv_2504_20229.ovalSupportCurve`
* `Papers.arxiv_2504_20229.contDiff_ovalSupportCurve_h`
* `Papers.arxiv_2504_20229.perimeter_ovalSupportCurve`
* `Papers.arxiv_2504_20229.not_isCircle_ovalSupportCurve`
* `Papers.arxiv_2504_20229.not_isCentrallySymmetric_ovalSupportCurve`
* `Papers.arxiv_2504_20229.exists_noncircular_smoothStrictlyConvexLoop`

## Source correspondence

* `main.tex` (`arXiv:2504.20229v2`):
  * Section 1 (`eq:HGamma`): unit-circle benchmark $\lambda_{\mathbb{S}^1} = 1$ and smooth
    strictly convex loop admissibility.

## Formalization Notes

None.
-/

public section

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2504_20229

/-! ### 1. Canonical `Geometry.SupportConvexCurve` Bridge -/

private noncomputable def toComplexCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight Complex.I

private lemma toComplexCLM_re (v : EuclideanSpace ℝ (Fin 2)) :
    (toComplexCLM v).re = v.ofLp 0 := by
  simp [toComplexCLM]

private lemma toComplexCLM_im (v : EuclideanSpace ℝ (Fin 2)) :
    (toComplexCLM v).im = v.ofLp 1 := by
  simp [toComplexCLM]

private lemma toComplexCLM_injective : Function.Injective toComplexCLM := by
  intro x y hxy
  ext i
  fin_cases i
  · have h := congrArg Complex.re hxy
    simpa [toComplexCLM_re] using h
  · have h := congrArg Complex.im hxy
    simpa [toComplexCLM_im] using h

private lemma toComplexCLM_unitTangent (ψ : ℝ) :
    toComplexCLM (Geometry.unitTangent ψ) =
      Complex.exp (Complex.I * ((ψ + Real.pi / 2 : ℝ) : ℂ)) := by
  apply Complex.ext
  · rw [toComplexCLM_re, Geometry.unitTangent_ofLp_zero, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re, Real.cos_add_pi_div_two]
  · rw [toComplexCLM_im, Geometry.unitTangent_ofLp_one, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_im, Real.sin_add_pi_div_two]

private lemma surjective_of_continuous_add_two_pi {f : ℝ → ℝ}
    (hcont : Continuous f) (hshift : ∀ x : ℝ, f (x + 2 * Real.pi) = f x + 2 * Real.pi) :
    Function.Surjective f := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnat : ∀ m : ℕ, ∀ x : ℝ,
      f (x + (m : ℝ) * (2 * Real.pi)) = f x + (m : ℝ) * (2 * Real.pi) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hshift, ih]
      ring
  have hint : ∀ k : ℤ, f ((k : ℝ) * (2 * Real.pi)) = f 0 + (k : ℝ) * (2 * Real.pi) := by
    intro k
    rcases k with n | n
    · simpa using hnat n 0
    · have h0 := hnat (n + 1) (-((n + 1 : ℕ) : ℝ) * (2 * Real.pi))
      rw [show -((n + 1 : ℕ) : ℝ) * (2 * Real.pi) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = 0 by ring]
        at h0
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one] at h0 ⊢
      linarith
  intro y
  set k : ℤ := ⌊(y - f 0) / (2 * Real.pi)⌋
  have hk_le : (k : ℝ) ≤ (y - f 0) / (2 * Real.pi) := Int.floor_le _
  have hlt_k1 : (y - f 0) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ h2pi_pos] at hk_le
  rw [div_lt_iff₀ h2pi_pos] at hlt_k1
  set a : ℝ := (k : ℝ) * (2 * Real.pi)
  set b : ℝ := ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)
  have hy_mem : y ∈ Icc (f a) (f b) := by
    rw [hint k, hint (k + 1)]
    push_cast
    exact ⟨by linarith, by linarith⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc
    (by dsimp only [a, b]; push_cast; nlinarith [h2pi_pos] : a ≤ b) hcont.continuousOn hy_mem
  exact ⟨x, hx⟩

private noncomputable def sOfAngle (C : Geometry.SupportConvexCurve) (ψ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..ψ, C.radiusOfCurvature u

private lemma contDiff_toComplexCLM_comp_point (C : Geometry.SupportConvexCurve)
    (hcd : ContDiff ℝ (⊤ : ℕ∞) C.h) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ψ ↦ toComplexCLM (C.point ψ)) := by
  have hdh : ContDiff ℝ (⊤ : ℕ∞) (deriv C.h) := (contDiff_infty_iff_deriv.mp hcd).2
  have heq : (fun ψ ↦ toComplexCLM (C.point ψ)) =
      fun ψ ↦ Complex.ofRealCLM (C.h ψ * Real.cos ψ - deriv C.h ψ * Real.sin ψ) +
        Complex.I * Complex.ofRealCLM (C.h ψ * Real.sin ψ + deriv C.h ψ * Real.cos ψ) := by
    funext ψ
    apply Complex.ext
    · simp only [toComplexCLM_re, C.point_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Geometry.unitOuterNormal_ofLp_zero, Geometry.unitTangent_ofLp_zero, Complex.add_re,
        Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      ring
    · simp only [toComplexCLM_im, C.point_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Geometry.unitOuterNormal_ofLp_one, Geometry.unitTangent_ofLp_one, Complex.add_im,
        Complex.ofRealCLM_apply, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re]
      ring
  rw [heq]
  have hre : ContDiff ℝ (⊤ : ℕ∞) (fun ψ ↦ C.h ψ * Real.cos ψ - deriv C.h ψ * Real.sin ψ) :=
    (hcd.mul Real.contDiff_cos).sub (hdh.mul Real.contDiff_sin)
  have him : ContDiff ℝ (⊤ : ℕ∞) (fun ψ ↦ C.h ψ * Real.sin ψ + deriv C.h ψ * Real.cos ψ) :=
    (hcd.mul Real.contDiff_sin).add (hdh.mul Real.contDiff_cos)
  exact (Complex.ofRealCLM.contDiff.comp hre).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp him))

private lemma angleDeriv_exp_mul_I {φ : ℝ → ℝ} {s : ℝ} (hφ : DifferentiableAt ℝ φ s) :
    TauCeti.angleDeriv (fun t ↦ Complex.exp (Complex.I * (φ t : ℂ))) s = deriv φ s := by
  have harg :
      HasDerivAt (fun t : ℝ ↦ Complex.I * (φ t : ℂ)) (Complex.I * ((deriv φ s : ℝ) : ℂ)) s := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hφ.hasDerivAt
    simpa [Complex.ofRealCLM_apply] using h1.const_mul Complex.I
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (φ t : ℂ)))
      (Complex.exp (Complex.I * (φ s : ℂ)) * (Complex.I * ((deriv φ s : ℝ) : ℂ))) s := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp (Complex.I * (φ s : ℂ))).comp s harg
  have hnorm : ‖Complex.exp (Complex.I * (φ s : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hconj_mul :
      starRingEnd ℂ (Complex.exp (Complex.I * (φ s : ℂ))) * Complex.exp (Complex.I * (φ s : ℂ)) =
        1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  rw [TauCeti.angleDeriv_apply, hnorm, one_pow, div_one, hexp.deriv, ← mul_assoc, hconj_mul,
    one_mul, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Canonical bridge from a smooth `Geometry.SupportConvexCurve` of perimeter `2π` to an
arc-length parametrized `IsSmoothStrictlyConvexLoop` and oriented tangent-angle function
`IsTangentAngle`. -/
theorem exists_loop_of_supportConvexCurve
    (C : Geometry.SupportConvexCurve) (hcd : ContDiff ℝ (⊤ : ℕ∞) C.h)
    (hper : C.perimeter = 2 * Real.pi) :
    ∃ (γ : ℝ → ℂ) (φ : ℝ → ℝ),
      IsSmoothStrictlyConvexLoop γ ∧
      IsTangentAngle φ ∧
      (∀ s : ℝ, curvature γ s = C.curvature (φ s - Real.pi / 2)) ∧
      (∀ s : ℝ, deriv φ s = curvature γ s) := by
  have hdh : ContDiff ℝ (⊤ : ℕ∞) (deriv C.h) := (contDiff_infty_iff_deriv.mp hcd).2
  have hddh : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv C.h)) := (contDiff_infty_iff_deriv.mp hdh).2
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) C.radiusOfCurvature := by
    rw [C.radiusOfCurvature_def]
    exact hcd.add hddh
  have hρ_cont : Continuous C.radiusOfCurvature := hρ_cd.continuous
  have hκ_cd : ContDiff ℝ (⊤ : ℕ∞) C.curvature := by
    rw [C.curvature_def]
    exact hρ_cd.inv fun ψ ↦ (C.radiusOfCurvature_pos ψ).ne'
  have hs_hasDeriv : ∀ ψ : ℝ, HasDerivAt (sOfAngle C) (C.radiusOfCurvature ψ) ψ := fun ψ ↦
    intervalIntegral.integral_hasDerivAt_right (hρ_cont.intervalIntegrable 0 ψ)
      (hρ_cont.stronglyMeasurableAtFilter _ _) hρ_cont.continuousAt
  have hs_diff : Differentiable ℝ (sOfAngle C) := fun ψ ↦ (hs_hasDeriv ψ).differentiableAt
  have hs_deriv : deriv (sOfAngle C) = C.radiusOfCurvature :=
    funext fun ψ ↦ (hs_hasDeriv ψ).deriv
  have hs_cd : ContDiff ℝ (⊤ : ℕ∞) (sOfAngle C) :=
    contDiff_infty_iff_deriv.mpr ⟨hs_diff, hs_deriv ▸ hρ_cd⟩
  have hs_strictMono : StrictMono (sOfAngle C) :=
    strictMono_of_deriv_pos fun ψ ↦ hs_deriv ▸ C.radiusOfCurvature_pos ψ
  have hint_2pi : ∫ u in (0 : ℝ)..(2 * Real.pi), C.radiusOfCurvature u = 2 * Real.pi := by
    calc ∫ u in (0 : ℝ)..(2 * Real.pi), C.radiusOfCurvature u
        = ∫ ψ in (0 : ℝ)..(2 * Real.pi), ‖deriv C.point ψ‖ :=
          intervalIntegral.integral_congr fun ψ _ ↦ (C.norm_deriv_point ψ).symm
      _ = C.perimeter := C.perimeter_eq_integral_norm_deriv.symm
      _ = 2 * Real.pi := hper
  have hs_shift : ∀ ψ : ℝ, sOfAngle C (ψ + 2 * Real.pi) = sOfAngle C ψ + 2 * Real.pi := fun ψ ↦ by
    dsimp only [sOfAngle]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hρ_cont.intervalIntegrable 0 ψ)
      (hρ_cont.intervalIntegrable ψ (ψ + 2 * Real.pi))]
    have hper_int : ∫ u in ψ..(ψ + 2 * Real.pi), C.radiusOfCurvature u =
        ∫ u in (0 : ℝ)..(2 * Real.pi), C.radiusOfCurvature u := by
      simpa [add_comm] using C.periodic_radiusOfCurvature.intervalIntegral_add_eq ψ 0
    rw [hper_int, hint_2pi]
  have hs_zero : sOfAngle C 0 = 0 := intervalIntegral.integral_same
  let e : ℝ ≃o ℝ := hs_strictMono.orderIsoOfSurjective (sOfAngle C)
    (surjective_of_continuous_add_two_pi hs_cd.continuous hs_shift)
  let ψOfArc : ℝ → ℝ := e.symm
  have hright : ∀ s : ℝ, sOfAngle C (ψOfArc s) = s := e.apply_symm_apply
  have hleft : ∀ ψ : ℝ, ψOfArc (sOfAngle C ψ) = ψ := e.symm_apply_apply
  have hψ_cont : Continuous ψOfArc := e.toHomeomorph.symm.continuous
  have hψ_shift : ∀ s : ℝ, ψOfArc (s + 2 * Real.pi) = ψOfArc s + 2 * Real.pi := fun s ↦ by
    apply e.injective
    change sOfAngle C (ψOfArc (s + 2 * Real.pi)) = sOfAngle C (ψOfArc s + 2 * Real.pi)
    rw [hright, hs_shift, hright]
  have hψ_hasDeriv : ∀ s : ℝ, HasDerivAt ψOfArc (C.curvature (ψOfArc s)) s := fun s ↦ by
    rw [C.curvature_apply]
    exact (hs_hasDeriv (ψOfArc s)).of_local_left_inverse hψ_cont.continuousAt
      (C.radiusOfCurvature_pos (ψOfArc s)).ne' (Eventually.of_forall hright)
  have hψ_diff : Differentiable ℝ ψOfArc := fun s ↦ (hψ_hasDeriv s).differentiableAt
  have hψ_deriv : ∀ s : ℝ, deriv ψOfArc s = C.curvature (ψOfArc s) :=
    fun s ↦ (hψ_hasDeriv s).deriv
  have hψ_cd_nat : ∀ n : ℕ, ContDiff ℝ (n : ℕ∞) ψOfArc := by
    intro n
    induction n with
    | zero => exact contDiff_zero.mpr hψ_cont
    | succ n ih =>
      rw [Nat.cast_succ]
      refine (contDiff_succ_iff_deriv (n := (n : ℕ∞))).mpr ⟨hψ_diff, by simp, ?_⟩
      have heq : deriv ψOfArc = C.curvature ∘ ψOfArc := funext hψ_deriv
      rw [heq]
      exact (hκ_cd.of_le (by simp)).comp ih
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψOfArc := contDiff_infty.mpr hψ_cd_nat
  let γ : ℝ → ℂ := fun s ↦ toComplexCLM (C.point (ψOfArc s))
  let φ : ℝ → ℝ := fun s ↦ ψOfArc s + Real.pi / 2
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ :=
    (contDiff_toComplexCLM_comp_point C hcd).comp hψ_cd
  have hγ_per : Function.Periodic γ (2 * Real.pi) := fun s ↦ by
    dsimp only [γ]
    rw [hψ_shift s, C.periodic_point]
  have hγ_hasDeriv : ∀ s : ℝ, HasDerivAt γ (Complex.exp (Complex.I * (φ s : ℂ))) s := fun s ↦ by
    have h1 : HasDerivAt (fun ψ ↦ toComplexCLM (C.point ψ))
        (C.radiusOfCurvature (ψOfArc s) • toComplexCLM (Geometry.unitTangent (ψOfArc s)))
        (ψOfArc s) := by
      have hc := toComplexCLM.hasFDerivAt.comp_hasDerivAt (ψOfArc s)
        (C.hasDerivAt_point (ψOfArc s))
      exact hc.congr_deriv (map_smul toComplexCLM _ _)
    have h2 := h1.scomp s (hψ_hasDeriv s)
    refine h2.congr_deriv ?_
    have hρ_ne : C.radiusOfCurvature (ψOfArc s) ≠ 0 :=
      by rw [C.radiusOfCurvature_apply]; exact (C.radiusOfCurvature_pos (ψOfArc s)).ne'
    rw [smul_smul, C.curvature_apply, inv_mul_cancel₀ hρ_ne, one_smul, toComplexCLM_unitTangent]
  have hγ_deriv : ∀ s : ℝ, deriv γ s = Complex.exp (Complex.I * (φ s : ℂ)) :=
    fun s ↦ (hγ_hasDeriv s).deriv
  have hγ_unit : ∀ s : ℝ, ‖deriv γ s‖ = 1 := fun s ↦ by
    rw [hγ_deriv s, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hγ_inj : Set.InjOn γ (Ico 0 (2 * Real.pi)) := by
    intro s₁ hs₁ s₂ hs₂ hEq
    have hpt : C.point (ψOfArc s₁) = C.point (ψOfArc s₂) := toComplexCLM_injective hEq
    have hψ0 : ψOfArc 0 = 0 := by simpa [hs_zero] using hleft 0
    have hψ2pi : ψOfArc (2 * Real.pi) = 2 * Real.pi := by
      have h1 := hψ_shift 0
      rw [zero_add, hψ0, zero_add] at h1
      exact h1
    have hmem : ∀ s ∈ Ico (0 : ℝ) (2 * Real.pi), ψOfArc s ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      intro s hs
      exact ⟨hψ0 ▸ e.symm.monotone hs.1, hψ2pi ▸ e.symm.strictMono hs.2⟩
    exact e.symm.injective (C.point_injOn (hmem s₁ hs₁) (hmem s₂ hs₂) hpt)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hψ_cd.add contDiff_const
  have hφ_shift : ∀ s : ℝ, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi := fun s ↦ by
    dsimp only [φ]
    rw [hψ_shift s]
    ring
  have hφ_hasDeriv : ∀ s : ℝ, HasDerivAt φ (C.curvature (ψOfArc s)) s := fun s ↦
    (hψ_hasDeriv s).add_const (Real.pi / 2)
  have hφ_deriv : ∀ s : ℝ, deriv φ s = C.curvature (ψOfArc s) :=
    fun s ↦ (hφ_hasDeriv s).deriv
  have hφ_pos : ∀ s : ℝ, 0 < deriv φ s := fun s ↦ by
    rw [hφ_deriv s, C.curvature_apply]
    exact inv_pos.mpr (C.radiusOfCurvature_pos (ψOfArc s))
  have hcurv_eq : ∀ s : ℝ, curvature γ s = C.curvature (ψOfArc s) := fun s ↦ by
    rw [curvature_apply, show deriv γ = fun t ↦ Complex.exp (Complex.I * (φ t : ℂ)) from
      funext hγ_deriv, angleDeriv_exp_mul_I (hφ_hasDeriv s).differentiableAt, hφ_deriv s]
  have hγ_curv_ne : ∀ s : ℝ, curvature γ s ≠ 0 := fun s ↦ by
    rw [hcurv_eq s, C.curvature_apply]
    exact (inv_pos.mpr (C.radiusOfCurvature_pos (ψOfArc s))).ne'
  have hγ1 : ContDiff ℝ 1 γ := hγ_cd.of_le (by norm_num)
  have hcos_eq : ∀ s : ℝ, Real.cos (φ s) = (deriv γ s).re := fun s ↦ by
    rw [hγ_deriv s, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have hsin_eq : ∀ s : ℝ, Real.sin (φ s) = (deriv γ s).im := fun s ↦ by
    rw [hγ_deriv s, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  have hint_cos : ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (φ s) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ (γ s).re) (f' := fun s ↦ (deriv γ s).re)
      (fun s _ ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
        ((hγ1.differentiable one_ne_zero s).hasDerivAt))
      ((Complex.continuous_re.comp (hγ1.continuous_deriv le_rfl)).intervalIntegrable
        0 (2 * Real.pi))
    rw [show (fun s ↦ Real.cos (φ s)) = fun s ↦ (deriv γ s).re from funext hcos_eq, hftc,
      show γ (2 * Real.pi) = γ 0 by simpa using hγ_per 0, sub_self]
  have hint_sin : ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (φ s) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ (γ s).im) (f' := fun s ↦ (deriv γ s).im)
      (fun s _ ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
        ((hγ1.differentiable one_ne_zero s).hasDerivAt))
      ((Complex.continuous_im.comp (hγ1.continuous_deriv le_rfl)).intervalIntegrable
        0 (2 * Real.pi))
    rw [show (fun s ↦ Real.sin (φ s)) = fun s ↦ (deriv γ s).im from funext hsin_eq, hftc,
      show γ (2 * Real.pi) = γ 0 by simpa using hγ_per 0, sub_self]
  refine ⟨γ, φ,
    isSmoothStrictlyConvexLoop_iff.mpr ⟨hγ_cd, hγ_per, hγ_unit, hγ_inj, hγ_curv_ne⟩,
    isTangentAngle_iff.mpr ⟨hφ_cd, hφ_shift, hφ_pos, hint_cos, hint_sin⟩,
    fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [hcurv_eq s]
    congr 1
    dsimp only [φ]
    ring
  · rw [hφ_deriv s, hcurv_eq s]

/-! ### 2. Unit Circle Benchmark Witness -/

/-- The unit circle parametrized by arc length `s ↦ exp(i s)` on `ℝ → ℂ`. -/
noncomputable def unitCircleLoop (s : ℝ) : ℂ :=
  Complex.exp (Complex.I * (s : ℂ))

/-- Definitional unfolding of `unitCircleLoop`. -/
theorem unitCircleLoop_def :
    unitCircleLoop = fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)) := by rfl

/-- Evaluation formula for `unitCircleLoop`. -/
@[simp]
theorem unitCircleLoop_apply (s : ℝ) :
    unitCircleLoop s = Complex.exp (Complex.I * (s : ℂ)) := by rfl

private lemma hasDerivAt_unitCircleLoop (s : ℝ) :
    HasDerivAt unitCircleLoop (Complex.I * unitCircleLoop s) s := by
  have harg : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I s := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)
    simpa [Complex.ofRealCLM_apply] using h1.const_mul Complex.I
  have hexp := (Complex.hasDerivAt_exp (Complex.I * (s : ℂ))).comp s harg
  refine hexp.congr_deriv ?_
  simp only [unitCircleLoop_apply, mul_comm]

private lemma deriv_unitCircleLoop (s : ℝ) :
    deriv unitCircleLoop s = Complex.I * unitCircleLoop s :=
  (hasDerivAt_unitCircleLoop s).deriv

/-- The unit circle has constant signed curvature `1`. -/
theorem curvature_unitCircleLoop (s : ℝ) : curvature unitCircleLoop s = 1 := by
  have heq : deriv unitCircleLoop = fun t ↦ Complex.exp (Complex.I * ((t + Real.pi / 2 : ℝ) : ℂ)) :=
    funext fun t ↦ by
      rw [deriv_unitCircleLoop t, unitCircleLoop_apply, Complex.ofReal_add, mul_add,
        Complex.exp_add]
      have hhalf : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = Real.pi / 2 * Complex.I := by
        push_cast
        ring
      rw [hhalf, Complex.exp_pi_div_two_mul_I, mul_comm]
  have hd : HasDerivAt (fun t : ℝ ↦ t + Real.pi / 2) 1 s :=
    (hasDerivAt_id' s).add_const (Real.pi / 2)
  rw [curvature_apply, heq, angleDeriv_exp_mul_I hd.differentiableAt, hd.deriv]

/-- The unit circle `unitCircleLoop` is a smooth strictly convex closed loop of length `2π`. -/
theorem isSmoothStrictlyConvexLoop_unitCircleLoop :
    IsSmoothStrictlyConvexLoop unitCircleLoop := by
  rw [isSmoothStrictlyConvexLoop_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [unitCircleLoop_def]
    exact (Complex.contDiff_exp.restrict_scalars (𝕜' := ℂ) ℝ).comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)
  · intro s
    simp only [unitCircleLoop_apply, Complex.ofReal_add, mul_add, Complex.exp_add]
    have h2pi : Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [h2pi, Complex.exp_two_pi_mul_I, mul_one]
  · intro s
    rw [deriv_unitCircleLoop s, unitCircleLoop_apply, norm_mul, Complex.norm_I, one_mul,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  · intro s₁ hs₁ s₂ hs₂ hEq
    simp only [unitCircleLoop_apply] at hEq
    rw [Complex.exp_eq_exp_iff_exists_int] at hEq
    obtain ⟨n, hn⟩ := hEq
    have him := congrArg Complex.im hn
    have him' : s₁ = s₂ + (n : ℝ) * (2 * Real.pi) := by
      simpa [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
        Complex.im_ofNat] using him
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hn_lt : n < 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right
        (by linarith [hs₁.2, hs₂.1, him'] : (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi))
        h2pi_pos.le
    have hn_gt : -1 < n := by
      exact_mod_cast lt_of_mul_lt_mul_right
        (by linarith [hs₁.1, hs₂.2, him'] : (-1 : ℝ) * (2 * Real.pi) < (n : ℝ) * (2 * Real.pi))
        h2pi_pos.le
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [Int.cast_zero, zero_mul, add_zero] at him'
    exact him'
  · intro s
    rw [curvature_unitCircleLoop s]
    exact one_ne_zero

/-- The ground state energy of `-d²/ds² + κ²` on the unit circle equals `1`. -/
theorem loopGroundEnergy_unitCircleLoop : loopGroundEnergy unitCircleLoop = 1 := by
  have hV_eq : (fun s : ℝ ↦ curvature unitCircleLoop s ^ 2) = fun _ ↦ (1 : ℝ) :=
    funext fun s ↦ by rw [curvature_unitCircleLoop s, one_pow]
  rw [loopGroundEnergy_def, hV_eq]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1_adm : IsAdmissibleTest (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [isAdmissibleTest_iff]
    refine ⟨contDiff_const, fun _ ↦ rfl, ?_⟩
    simp [Real.pi_pos]
  refine le_antisymm ?_ ?_
  · have hE1 : energyFunctional (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) = 1 := by
      rw [energyFunctional_def]
      have hd0 : ∀ s : ℝ, deriv (fun _ : ℝ ↦ (1 : ℝ)) s = 0 := fun s ↦ deriv_const s 1
      simp only [hd0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow, mul_one,
        zero_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_self h2pi_pos.ne']
    exact (groundStateEnergy_le_energyFunctional continuous_const
      (fun _ ↦ zero_le_one) h1_adm).trans_eq hE1
  · rw [groundStateEnergy_def]
    refine le_csInf
      ⟨energyFunctional (fun _ ↦ 1) (fun _ ↦ 1), ⟨fun _ ↦ 1, h1_adm, rfl⟩⟩ ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    obtain ⟨hψ1, _, hden⟩ := isAdmissibleTest_iff.mp hψ
    rw [energyFunctional_def, le_div_iff₀ hden, one_mul]
    exact intervalIntegral.integral_mono_on h2pi_pos.le
      ((hψ1.continuous.pow 2).intervalIntegrable 0 (2 * Real.pi))
      ((((hψ1.continuous_deriv le_rfl).pow 2).add
        (continuous_const.mul (hψ1.continuous.pow 2))).intervalIntegrable 0 (2 * Real.pi))
      fun s _ ↦ by linarith [sq_nonneg (deriv ψ s)]

/-! ### 3. Non-Circular, Non-Centrally-Symmetric Oval Witness -/

private lemma hasDerivAt_oval_h (ψ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 + (1 / 20 : ℝ) * Real.cos (3 * t))
      (-(3 / 20 : ℝ) * Real.sin (3 * ψ)) ψ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 3 * t) 3 ψ := by
    simpa using (hasDerivAt_id ψ).const_mul (3 : ℝ)
  have h2 := ((Real.hasDerivAt_cos (3 * ψ)).comp ψ h1).const_mul (1 / 20 : ℝ)
  refine (h2.const_add (1 : ℝ)).congr_deriv ?_
  ring

private lemma hasDerivAt_deriv_oval_h (ψ : ℝ) :
    HasDerivAt (deriv (fun t : ℝ ↦ 1 + (1 / 20 : ℝ) * Real.cos (3 * t)))
      (-(9 / 20 : ℝ) * Real.cos (3 * ψ)) ψ := by
  have hd : deriv (fun t : ℝ ↦ 1 + (1 / 20 : ℝ) * Real.cos (3 * t)) =
      fun t ↦ -(3 / 20 : ℝ) * Real.sin (3 * t) :=
    funext fun t ↦ (hasDerivAt_oval_h t).deriv
  rw [hd]
  have h1 : HasDerivAt (fun t : ℝ ↦ 3 * t) 3 ψ := by
    simpa using (hasDerivAt_id ψ).const_mul (3 : ℝ)
  have h2 := ((Real.hasDerivAt_sin (3 * ψ)).comp ψ h1).const_mul (-(3 / 20 : ℝ))
  refine h2.congr_deriv ?_
  ring

private lemma contDiff_oval_h :
    ContDiff ℝ (⊤ : ℕ∞) (fun ψ : ℝ ↦ 1 + (1 / 20 : ℝ) * Real.cos (3 * ψ)) :=
  contDiff_const.add
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

/-- A non-circular, non-centrally-symmetric smooth strictly convex oval of perimeter `2π`,
defined by the support function `h(ψ) = 1 + (1 / 20) * cos (3 * ψ)`. -/
noncomputable def ovalSupportCurve : Geometry.SupportConvexCurve where
  h := fun ψ ↦ 1 + (1 / 20 : ℝ) * Real.cos (3 * ψ)
  contDiff_h := contDiff_oval_h.of_le (by norm_num)
  periodic_h := fun ψ ↦ by
    dsimp only
    have harg : 3 * (ψ + 2 * Real.pi) = 3 * ψ + ((3 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.cos_periodic.nat_mul 3]
  radiusOfCurvature_pos := fun ψ ↦ by
    rw [(hasDerivAt_deriv_oval_h ψ).deriv]
    have hcos : Real.cos (3 * ψ) ≤ 1 := Real.cos_le_one (3 * ψ)
    linarith

/-- Evaluation formula for the support function of `ovalSupportCurve`. -/
@[simp]
theorem ovalSupportCurve_h (ψ : ℝ) :
    ovalSupportCurve.h ψ = 1 + (1 / 20 : ℝ) * Real.cos (3 * ψ) := by rfl

/-- The support function of `ovalSupportCurve` is `C^∞`. -/
theorem contDiff_ovalSupportCurve_h : ContDiff ℝ (⊤ : ℕ∞) ovalSupportCurve.h :=
  contDiff_oval_h

/-- The perimeter of `ovalSupportCurve` equals `2π`. -/
theorem perimeter_ovalSupportCurve : ovalSupportCurve.perimeter = 2 * Real.pi := by
  rw [Geometry.SupportConvexCurve.perimeter_def]
  have hint_cos : ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.cos (3 * ψ) = 0 := by
    have hderiv : ∀ ψ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Real.sin (3 * t) / 3) (Real.cos (3 * ψ)) ψ := fun ψ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 3 * t) 3 ψ := by
        simpa using (hasDerivAt_id ψ).const_mul (3 : ℝ)
      refine (((Real.hasDerivAt_sin (3 * ψ)).comp ψ h1).div_const (3 : ℝ)).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have h6pi : 3 * (2 * Real.pi) = ((6 : ℕ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [h6pi, Real.sin_nat_mul_pi, mul_zero, Real.sin_zero]
    ring
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (fun ψ : ℝ ↦ (1 / 20 : ℝ) * Real.cos (3 * ψ)) volume
      0 (2 * Real.pi) :=
    (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hrew : ovalSupportCurve.h = fun ψ ↦ (1 : ℝ) + (1 / 20 : ℝ) * Real.cos (3 * ψ) := rfl
  rw [hrew, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, hint_cos, sub_zero, smul_eq_mul, mul_one, mul_zero,
    add_zero]

/-- `ovalSupportCurve` is not centrally symmetric about the origin. -/
theorem not_isCentrallySymmetric_ovalSupportCurve : ¬ ovalSupportCurve.IsCentrallySymmetric := by
  rw [Geometry.SupportConvexCurve.isCentrallySymmetric_iff]
  intro hper
  have h0 := hper 0
  rw [zero_add, ovalSupportCurve_h, ovalSupportCurve_h, mul_zero, Real.cos_zero] at h0
  have h3pi : Real.cos (3 * Real.pi) = -1 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  rw [h3pi] at h0
  linarith

/-- `ovalSupportCurve` is not a circle. -/
theorem not_isCircle_ovalSupportCurve : ¬ ovalSupportCurve.IsCircle := by
  rw [Geometry.SupportConvexCurve.isCircle_iff_exists_affine_trig]
  rintro ⟨a, b, r, _, heq⟩
  have h0 := heq 0
  rw [ovalSupportCurve_h, mul_zero, Real.cos_zero, Real.sin_zero] at h0
  have hpi := heq Real.pi
  rw [ovalSupportCurve_h, show 3 * Real.pi = Real.pi + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_pi, Real.sin_pi] at hpi
  have hhalf := heq (Real.pi / 2)
  rw [ovalSupportCurve_h, show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
    Real.cos_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two] at hhalf
  have hthird := heq (Real.pi / 3)
  rw [ovalSupportCurve_h, show 3 * (Real.pi / 3) = Real.pi by ring,
    Real.cos_pi, Real.cos_pi_div_three] at hthird
  have hb : b = 0 := by linarith
  rw [hb, zero_mul, add_zero] at hthird
  linarith

private lemma ovalSupportCurve_radiusOfCurvature (ψ : ℝ) :
    ovalSupportCurve.radiusOfCurvature ψ = 1 - (2 / 5 : ℝ) * Real.cos (3 * ψ) := by
  rw [Geometry.SupportConvexCurve.radiusOfCurvature_apply, ovalSupportCurve_h]
  change 1 + (1 / 20 : ℝ) * Real.cos (3 * ψ) +
      deriv (deriv (fun t : ℝ ↦ 1 + (1 / 20 : ℝ) * Real.cos (3 * t))) ψ =
    1 - (2 / 5 : ℝ) * Real.cos (3 * ψ)
  rw [(hasDerivAt_deriv_oval_h ψ).deriv]
  ring

/-- Non-vacuity witness on a genuinely non-circular, non-centrally-symmetric oval: there exists
a smooth strictly convex closed loop of length `2π` with non-constant curvature. -/
theorem exists_noncircular_smoothStrictlyConvexLoop :
    ∃ γ : ℝ → ℂ, IsSmoothStrictlyConvexLoop γ ∧
      ∃ s₁ s₂ : ℝ, curvature γ s₁ ≠ curvature γ s₂ := by
  obtain ⟨γ, φ, hγ, hφ, hcurv, _⟩ :=
    exists_loop_of_supportConvexCurve ovalSupportCurve
      contDiff_ovalSupportCurve_h perimeter_ovalSupportCurve
  obtain ⟨φInv, _, hright, _, _, _, _, _⟩ := hφ.exists_inv
  refine ⟨γ, hγ, φInv (Real.pi / 2), φInv (Real.pi / 3 + Real.pi / 2), ?_⟩
  rw [hcurv, hcurv, hright, hright, sub_self, add_sub_cancel_right,
    Geometry.SupportConvexCurve.curvature_apply, Geometry.SupportConvexCurve.curvature_apply,
    ovalSupportCurve_radiusOfCurvature 0, ovalSupportCurve_radiusOfCurvature (Real.pi / 3),
    mul_zero, Real.cos_zero, show 3 * (Real.pi / 3) = Real.pi by ring, Real.cos_pi]
  norm_num

end Papers.arxiv_2504_20229
