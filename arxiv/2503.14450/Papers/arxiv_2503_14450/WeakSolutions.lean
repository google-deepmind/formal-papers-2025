module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, Alessandro Scagliotti,
   "Approximation of diffeomorphisms for quantum state transfers", arXiv:2503.14450,
   https://arxiv.org/abs/2503.14450. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14450.SchrodingerSystem
public import Papers.arxiv_2503_14450.VectorFieldFlows

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.Deriv.AddCircle
import TauCeti.Geometry.Manifold.Instances.AddCircle.Cover
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Torus Schrödinger Weak Solutions on $\mathbb{T}$

This module establishes the weak distributional characterization of the torus bilinear Schrödinger
propagator for Eugenio Pozzoli and Alessandro Scagliotti, *Approximation of diffeomorphisms for
quantum state transfers* (`arXiv:2503.14450v3`):

* `torusSchrodingerPropagator` solves the weak distributional bilinear Schrödinger PDE on
  $\mathbb{T} = \mathrm{AddCircle}(2\pi)$ against every $C^\infty$ test function
  $\varphi \colon \mathbb{T} \to \mathbb{C}$, and conversely every weak solution with integrable
  controls coincides pointwise on $[0, T]$ with `torusSchrodingerPropagator`.

## Main declarations

* `Papers.«arxiv-2503.14450».circleSecondDeriv`, `Papers.«arxiv-2503.14450».torusHamiltonianTest`:
  second derivative and test Hamiltonian on $\mathbb{T}$.
* `Papers.«arxiv-2503.14450».IsTorusWeakSchrodingerSol`,
  `Papers.«arxiv-2503.14450».isTorusWeakSchrodingerSol_torusSchrodingerPropagator`,
  `Papers.«arxiv-2503.14450».eqOn_torusSchrodingerPropagator_of_isTorusWeakSchrodingerSol`:
  equivalence between `torusSchrodingerPropagator` and weak distributional PDE solutions on
  $\mathbb{T}$.

## Source correspondence

* `main.tex`, Section 1.1–1.2 (Eq. (1.1), Eq. (1.3)) and Section 2 (`main.tex:197–225`).

## Formalization notes

None in the scope of this module.
-/

public section

noncomputable section

open Complex ContinuousMap Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Manifold NNReal Real

namespace Papers.arxiv_2503_14450

/-! ### 1. Second derivative on `AddCircle (2 * π)` and Fourier mode action -/

private lemma periodic_deriv' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun x ↦ by
  have hfun : deriv (fun y ↦ f (y + T)) x = deriv f (x + T) := by
    simpa using (deriv_comp_add_const (x := x) f T)
  have hper' : (fun y ↦ f (y + T)) = f := funext hper
  rw [hper'] at hfun
  exact hfun.symm

private lemma periodic_lift_φ (φ : AddCircle (2 * Real.pi) → ℂ) :
    Function.Periodic (fun y : ℝ ↦ φ (y : AddCircle (2 * Real.pi))) (2 * Real.pi) :=
  fun y ↦ congrArg φ (AddCircle.coe_add_period (2 * Real.pi) y)

/-- Second derivative along the lifted coordinate of a smooth test function on
`AddCircle (2 * π)`. -/
def circleSecondDeriv (φ : AddCircle (2 * Real.pi) → ℂ) :
    AddCircle (2 * Real.pi) → ℂ :=
  (periodic_deriv' (periodic_deriv' (periodic_lift_φ φ))).lift

theorem circleSecondDeriv_coe (φ : AddCircle (2 * Real.pi) → ℂ) (x : ℝ) :
    circleSecondDeriv φ (x : AddCircle (2 * Real.pi)) =
      deriv (deriv (fun y : ℝ ↦ φ (y : AddCircle (2 * Real.pi)))) x :=
  (periodic_deriv' (periodic_deriv' (periodic_lift_φ φ))).lift_coe x

theorem contDiff_circleSecondDeriv {φ : AddCircle (2 * Real.pi) → ℂ}
    (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (circleSecondDeriv φ) := by
  have hcomp : ContDiff ℝ ∞ (fun y : ℝ ↦ φ (y : AddCircle (2 * Real.pi))) :=
    (hφ.comp (AddCircle.contMDiff_coe (p := 2 * Real.pi) ∞)).contDiff
  have hd2 : ContDiff ℝ ∞
      (deriv (deriv (fun y : ℝ ↦ φ (y : AddCircle (2 * Real.pi))))) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hcomp).2).2
  rw [← contMDiff_iff_contDiff] at hd2
  have hcomp_eq : (circleSecondDeriv φ ∘ ((↑) : ℝ → AddCircle (2 * Real.pi))) =
      deriv (deriv (fun y : ℝ ↦ φ (y : AddCircle (2 * Real.pi)))) :=
    funext (circleSecondDeriv_coe φ)
  rw [← hcomp_eq] at hd2
  exact ((AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl).mp hd2

/-- Formal torus Schrödinger Hamiltonian on a smooth test function
$\varphi : \mathbb{T} \to \mathbb{C}$:
$H(s)\varphi = -\partial_x^2 \varphi + (V + \sum_{j=1}^m u_j(s) W_j)\varphi$. -/
@[expose] def torusHamiltonianTest
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ))
    (u : ℝ → Fin m → ℝ) (s : ℝ) (φ : AddCircle (2 * Real.pi) → ℂ)
    (x : AddCircle (2 * Real.pi)) : ℂ :=
  -circleSecondDeriv φ x + ((V x + ∑ j : Fin m, u s j * W j x : ℝ) : ℂ) * φ x

theorem memLp_circleSecondDeriv {φ : AddCircle (2 * Real.pi) → ℂ}
    (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ) :
    MemLp (circleSecondDeriv φ) 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
  (contDiff_circleSecondDeriv hφ).continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem memLp_contMDiff {φ : AddCircle (2 * Real.pi) → ℂ}
    (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ) :
    MemLp φ 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
  hφ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem memLp_torusHamiltonianTest
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (u : ℝ → Fin m → ℝ) (s : ℝ)
    {φ : AddCircle (2 * Real.pi) → ℂ} (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ) :
    MemLp (torusHamiltonianTest V W u s φ) 2 (volume : Measure (AddCircle (2 * Real.pi))) := by
  have h1 := (memLp_circleSecondDeriv hφ).neg
  let ψV := torusPotentialCLM V W (u s) ((memLp_contMDiff hφ).toLp φ)
  have hm : MemLp (fun x ↦ (ψV : AddCircle (2 * Real.pi) → ℂ) x) 2
      (volume : Measure (AddCircle (2 * Real.pi))) := Lp.memLp ψV
  have heq : (fun x ↦ -(circleSecondDeriv φ x) + (ψV : AddCircle (2 * Real.pi) → ℂ) x) =ᵐ[volume]
      torusHamiltonianTest V W u s φ := by
    filter_upwards [coeFn_torusPotentialCLM V W (u s) ((memLp_contMDiff hφ).toLp φ),
      (memLp_contMDiff hφ).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]; rfl
  exact (h1.add hm).ae_eq heq

private lemma toLp_torusHamiltonianTest_eq
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (u : ℝ → Fin m → ℝ) (s : ℝ)
    {φ : AddCircle (2 * Real.pi) → ℂ} (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ) :
    (memLp_torusHamiltonianTest V W u s hφ).toLp (torusHamiltonianTest V W u s φ) =
      -(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ) +
        torusPotentialCLM V W (u s) ((memLp_contMDiff hφ).toLp φ) := by
  rw [Lp.ext_iff]
  filter_upwards [(memLp_torusHamiltonianTest V W u s hφ).coeFn_toLp,
    Lp.coeFn_add (-(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ))
      (torusPotentialCLM V W (u s) ((memLp_contMDiff hφ).toLp φ)),
    Lp.coeFn_neg ((memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ)),
    (memLp_circleSecondDeriv hφ).coeFn_toLp,
    coeFn_torusPotentialCLM V W (u s) ((memLp_contMDiff hφ).toLp φ),
    (memLp_contMDiff hφ).coeFn_toLp] with x hx1 hx2 hx3 hx4 hx5 hx6
  simp only [Pi.add_apply, Pi.neg_apply] at hx2 hx3
  rw [hx1, hx2, hx3, hx4, hx5, hx6]
  rfl

private lemma ae_haar_of_vol' {p : AddCircle (2 * Real.pi) → Prop}
    (hp : ∀ᵐ x ∂(volume : Measure (AddCircle (2 * Real.pi))), p x) :
    ∀ᵐ x ∂@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩, p x := by
  have hv : (volume : Measure (AddCircle (2 * Real.pi))) =
      ENNReal.ofReal (2 * Real.pi) • @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ :=
    AddCircle.volume_eq_smul_haarAddCircle
  have hp' : ∀ᵐ x ∂(ENNReal.ofReal (2 * Real.pi) •
      @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩), p x := hv ▸ hp
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne').mp hp'

private lemma hasDerivAt_freeSchrodingerVolGroup_inner {φ : AddCircle (2 * Real.pi) → ℂ}
    (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ) (ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))))
    (t : ℝ) :
    HasDerivAt (fun s ↦ ⟪(memLp_contMDiff hφ).toLp φ, freeSchrodingerVolGroup s ψ₀⟫_ℂ)
      (Complex.I * ⟪(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ),
        freeSchrodingerVolGroup t ψ₀⟫_ℂ) t := by
  let φ_lp : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) :=
    haarToVolL2.symm ((memLp_contMDiff hφ).toLp φ)
  let Δφ_lp : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) :=
    haarToVolL2.symm ((memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ))
  let ψ_h : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) :=
    haarToVolL2.symm ψ₀
  have hcoeff_Δ (k : ℤ) :
      fourierBasis.repr Δφ_lp k = -((k : ℂ) ^ 2) * fourierBasis.repr φ_lp k := by
    have hhaar_rep (g : AddCircle (2 * Real.pi) → ℂ)
        (hg : MemLp g 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
        fourierBasis.repr (haarToVolL2.symm (hg.toLp g)) k =
          ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
            ∫ x : AddCircle (2 * Real.pi),
              conj (fourier k x : ℂ) * g x
                ∂@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ := by
      rw [fourierBasis_repr]
      have hae : (haarToVolL2.symm (hg.toLp g) : AddCircle (2 * Real.pi) → ℂ) =ᵐ[
          @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩]
          fun x ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * g x := by
        filter_upwards [coeFn_haarToVolL2_symm (hg.toLp g),
          ae_haar_of_vol' hg.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2]
      calc fourierCoeff (haarToVolL2.symm (hg.toLp g) : AddCircle (2 * Real.pi) → ℂ) k
        _ = ∫ x : AddCircle (2 * Real.pi),
              (fourier (-k) x : ℂ) * (haarToVolL2.symm (hg.toLp g) : AddCircle (2 * Real.pi) → ℂ) x
                ∂@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ := rfl
        _ = ∫ x : AddCircle (2 * Real.pi),
              (fourier (-k) x : ℂ) * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * g x)
                ∂@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ :=
            integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
        _ = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
              ∫ x : AddCircle (2 * Real.pi), conj (fourier k x : ℂ) * g x
                ∂@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ := by
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            have hconj : (fourier (-k) x : ℂ) = conj (fourier k x : ℂ) := by rw [fourier_neg]
            change (fourier (-k) x : ℂ) * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * g x) =
              ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (conj (fourier k x : ℂ) * g x)
            rw [hconj]; ring
    rw [hhaar_rep _ (memLp_circleSecondDeriv hφ), hhaar_rep _ (memLp_contMDiff hφ),
      ← mul_assoc, mul_comm (-((k : ℂ) ^ 2)), mul_assoc]
    congr 1
    have hcomp_φ : ContDiff ℝ ∞ (fun y : ℝ ↦ φ (y : AddCircle (2 * Real.pi))) :=
      (hφ.comp (AddCircle.contMDiff_coe (p := 2 * Real.pi) ∞)).contDiff
    have hper_φ : Function.Periodic (fun y : ℝ ↦ φ (y : AddCircle (2 * Real.pi))) (2 * Real.pi) :=
      periodic_lift_φ φ
    have hstep (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hf_per : Function.Periodic f (2 * Real.pi)) :
        ∫ x : AddCircle (2 * Real.pi), conj (fourier k x : ℂ) * (periodic_deriv' hf_per).lift x
              ∂@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ =
          (Complex.I * (k : ℂ)) *
            ∫ x : AddCircle (2 * Real.pi), conj (fourier k x : ℂ) * hf_per.lift x
                ∂@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ := by
      have hconv_i (g : AddCircle (2 * Real.pi) → ℂ) :
          ∫ x : AddCircle (2 * Real.pi), g x
              ∂@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ =
            (2 * Real.pi)⁻¹ • ∫ y in (0 : ℝ)..2 * Real.pi, g (y : AddCircle (2 * Real.pi)) := by
        rw [AddCircle.integral_haarAddCircle]
        congr 1
        simpa using (AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 g).symm
      rw [hconv_i, hconv_i]
      have hcongr1 : (∫ y in (0 : ℝ)..2 * Real.pi,
          conj (fourier k (y : AddCircle (2 * Real.pi)) : ℂ) *
            (periodic_deriv' hf_per).lift (y : AddCircle (2 * Real.pi))) =
          ∫ y in (0 : ℝ)..2 * Real.pi,
            Complex.exp (-Complex.I * (k : ℂ) * y) * deriv f y := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [Function.Periodic.lift_coe, ← fourier_neg, fourier_coe_apply]
        congr 1; congr 1; push_cast
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hpi]
      have hcongr2 : (∫ y in (0 : ℝ)..2 * Real.pi,
          conj (fourier k (y : AddCircle (2 * Real.pi)) : ℂ) *
            hf_per.lift (y : AddCircle (2 * Real.pi))) =
          ∫ y in (0 : ℝ)..2 * Real.pi,
            Complex.exp (-Complex.I * (k : ℂ) * y) * f y := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [Function.Periodic.lift_coe, ← fourier_neg, fourier_coe_apply]
        congr 1; congr 1; push_cast
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hpi]
      rw [hcongr1, hcongr2]
      have he_deriv (y : ℝ) : HasDerivAt (fun r : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * r))
          ((-Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * y)) y := by
        have hm : HasDerivAt (fun r : ℝ ↦ -Complex.I * (k : ℂ) * (r : ℂ))
            (-Complex.I * (k : ℂ)) y := by
          simpa using ((hasDerivAt_id y).ofReal_comp.const_mul (-Complex.I * (k : ℂ)))
        simpa [Function.comp_def] using
          (Complex.hasDerivAt_exp (-Complex.I * (k : ℂ) * (y : ℂ))).scomp y hm
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun y : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * y))
        (u' := fun y : ℝ ↦ (-Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * y))
        (v := f) (v' := deriv f) (a := 0) (b := 2 * Real.pi)
        (fun y _ ↦ he_deriv y)
        (fun y _ ↦ (hf.differentiable (by simp) y).hasDerivAt)
        ((continuous_const.mul (Continuous.comp Complex.continuous_exp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 (2 * Real.pi))
        ((contDiff_infty_iff_deriv.mp hf).2.continuous.intervalIntegrable 0 (2 * Real.pi))
      have hper_e : Complex.exp (-Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (k : ℂ) * (0 : ℝ)) := by
        have h2pi : -Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
            0 + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [h2pi, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow,
          mul_one, Complex.ofReal_zero, mul_zero]
      have hper_f : f (2 * Real.pi) = f 0 := by simpa using hf_per 0
      rw [hper_e, hper_f, sub_self, zero_sub] at hibp
      have hibp' : (∫ y in (0 : ℝ)..2 * Real.pi,
            Complex.exp (-Complex.I * (k : ℂ) * y) * deriv f y) =
          -((-Complex.I * (k : ℂ)) * ∫ y in (0 : ℝ)..2 * Real.pi,
            Complex.exp (-Complex.I * (k : ℂ) * y) * f y) := by
        rw [hibp]; congr 1; rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ ↦ by ring
      rw [hibp', real_smul, real_smul]; ring
    have hstep1 := hstep (deriv (fun y : ℝ ↦ φ (y : AddCircle (2 * Real.pi))))
      (contDiff_infty_iff_deriv.mp hcomp_φ).2 (periodic_deriv' hper_φ)
    have hstep2 := hstep (fun y : ℝ ↦ φ (y : AddCircle (2 * Real.pi))) hcomp_φ hper_φ
    have hlift_eq : hper_φ.lift = φ := by
      ext x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x; exact hper_φ.lift_coe y
    have hlift_Δ : (periodic_deriv' (periodic_deriv' hper_φ)).lift = circleSecondDeriv φ := by
      ext x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [Function.Periodic.lift_coe, circleSecondDeriv_coe]
    rw [← hlift_Δ, hstep1]
    simp only [hstep2, hlift_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    calc (Complex.I * (k : ℂ)) * ((Complex.I * (k : ℂ)) * (conj (fourier k x : ℂ) * φ x))
      _ = (Complex.I ^ 2 * (k : ℂ) ^ 2) * (conj (fourier k x : ℂ) * φ x) := by ring
      _ = -((k : ℂ) ^ 2) * (conj (fourier k x : ℂ) * φ x) := by rw [Complex.I_sq]; ring
  have hinner_eq (s : ℝ) :
      ⟪(memLp_contMDiff hφ).toLp φ, freeSchrodingerVolGroup s ψ₀⟫_ℂ =
        ⟪φ_lp, freeSchrodingerGroup s ψ_h⟫_ℂ := by
    have h1 : (memLp_contMDiff hφ).toLp φ = haarToVolL2 φ_lp := by simp [φ_lp]
    have h2 : freeSchrodingerVolGroup s ψ₀ = haarToVolL2 (freeSchrodingerGroup s ψ_h) := rfl
    rw [h1, h2, haarToVolL2.inner_map_map]
  have hinner_Δ_eq :
      Complex.I * ⟪(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ),
        freeSchrodingerVolGroup t ψ₀⟫_ℂ =
        Complex.I * ⟪Δφ_lp, freeSchrodingerGroup t ψ_h⟫_ℂ := by
    have h1 : (memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ) = haarToVolL2 Δφ_lp := by
      simp [Δφ_lp]
    have h2 : freeSchrodingerVolGroup t ψ₀ = haarToVolL2 (freeSchrodingerGroup t ψ_h) := rfl
    rw [h1, h2, haarToVolL2.inner_map_map]
  simp_rw [hinner_eq]; rw [hinner_Δ_eq]
  have hparseval (s : ℝ) :
      ⟪φ_lp, freeSchrodingerGroup s ψ_h⟫_ℂ =
        ∑' k : ℤ, conj (fourierBasis.repr φ_lp k) *
          (Complex.exp (-Complex.I * (s : ℂ) * (k : ℂ) ^ 2) * fourierBasis.repr ψ_h k) := by
    have hi := fourierBasis.repr.inner_map_map φ_lp (freeSchrodingerGroup s ψ_h)
    rw [← hi, lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [fourierBasis_repr_freeSchrodingerGroup, RCLike.inner_apply']
  have hparseval_Δ :
      Complex.I * ⟪Δφ_lp, freeSchrodingerGroup t ψ_h⟫_ℂ =
        ∑' k : ℤ, conj (fourierBasis.repr φ_lp k) *
          ((-Complex.I * (k : ℂ) ^ 2) *
            Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2) * fourierBasis.repr ψ_h k) := by
    have hi := fourierBasis.repr.inner_map_map Δφ_lp (freeSchrodingerGroup t ψ_h)
    rw [← hi, lp.inner_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [fourierBasis_repr_freeSchrodingerGroup, RCLike.inner_apply]
    change Complex.I *
        ((Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2) * fourierBasis.repr ψ_h k) *
          conj (fourierBasis.repr Δφ_lp k)) =
      conj (fourierBasis.repr φ_lp k) *
        ((-Complex.I * (k : ℂ) ^ 2) *
          Complex.exp (-Complex.I * (t : ℂ) * (k : ℂ) ^ 2) * fourierBasis.repr ψ_h k)
    rw [hcoeff_Δ k, map_mul, map_neg, map_pow, map_intCast]; ring
  simp_rw [hparseval]; rw [hparseval_Δ]
  let F : ℤ → ℝ → ℂ := fun k s ↦
    conj (fourierBasis.repr φ_lp k) *
      (Complex.exp (-Complex.I * (s : ℂ) * (k : ℂ) ^ 2) * fourierBasis.repr ψ_h k)
  let F' : ℤ → ℝ → ℂ := fun k s ↦
    conj (fourierBasis.repr φ_lp k) *
      ((-Complex.I * (k : ℂ) ^ 2) *
        Complex.exp (-Complex.I * (s : ℂ) * (k : ℂ) ^ 2) * fourierBasis.repr ψ_h k)
  have hF_deriv (k : ℤ) (s : ℝ) : HasDerivAt (F k) (F' k s) s := by
    have hm : HasDerivAt (fun r : ℝ ↦ -Complex.I * (r : ℂ) * (k : ℂ) ^ 2)
        (-Complex.I * (k : ℂ) ^ 2) s := by
      have hid := (hasDerivAt_id s).ofReal_comp
      simpa using (hid.const_mul (-Complex.I)).mul_const ((k : ℂ) ^ 2)
    have hc := (Complex.hasDerivAt_exp (-Complex.I * (s : ℂ) * (k : ℂ) ^ 2)).scomp s hm
    have hmul := (hc.mul_const (fourierBasis.repr ψ_h k)).const_mul
      (conj (fourierBasis.repr φ_lp k))
    exact hmul.congr_deriv rfl
  let bound : ℤ → ℝ := fun k ↦ ‖fourierBasis.repr Δφ_lp k‖ * ‖fourierBasis.repr ψ_h k‖
  have hbound_sum : Summable bound := by
    have h2a : Summable (fun k : ℤ ↦ ‖fourierBasis.repr Δφ_lp k‖ ^ 2) := by
      have hs := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (fourierBasis.repr Δφ_lp)).summable
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs
    have h2b : Summable (fun k : ℤ ↦ ‖fourierBasis.repr ψ_h k‖ ^ 2) := by
      have hs := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (fourierBasis.repr ψ_h)).summable
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs
    have hle (k : ℤ) : 0 ≤ bound k ∧ bound k ≤
        (‖fourierBasis.repr Δφ_lp k‖ ^ 2 + ‖fourierBasis.repr ψ_h k‖ ^ 2) / 2 :=
      ⟨by positivity, by
        nlinarith [sq_nonneg (‖fourierBasis.repr Δφ_lp k‖ - ‖fourierBasis.repr ψ_h k‖)]⟩
    exact Summable.of_nonneg_of_le (fun k ↦ (hle k).1) (fun k ↦ (hle k).2)
      ((h2a.add h2b).div_const 2)
  have hF_sum (s : ℝ) : Summable (fun k : ℤ ↦ F k s) := by
    have h2a : Summable (fun k : ℤ ↦ ‖fourierBasis.repr φ_lp k‖ ^ 2) := by
      have hs := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (fourierBasis.repr φ_lp)).summable
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs
    have h2b : Summable (fun k : ℤ ↦ ‖fourierBasis.repr ψ_h k‖ ^ 2) := by
      have hs := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (fourierBasis.repr ψ_h)).summable
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs
    refine Summable.of_norm_bounded (g := fun k ↦
        (‖fourierBasis.repr φ_lp k‖ ^ 2 + ‖fourierBasis.repr ψ_h k‖ ^ 2) / 2)
      ((h2a.add h2b).div_const 2) fun k ↦ ?_
    dsimp [F]
    have hnorm_e : ‖Complex.exp (-Complex.I * (s : ℂ) * (k : ℂ) ^ 2)‖ = 1 := by
      rw [show -Complex.I * (s : ℂ) * (k : ℂ) ^ 2 = ((-(s * (k : ℝ) ^ 2 : ℝ) : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, Complex.norm_conj, hnorm_e, one_mul]
    nlinarith [sq_nonneg (‖fourierBasis.repr φ_lp k‖ - ‖fourierBasis.repr ψ_h k‖)]
  have hF'_le (k : ℤ) (s : ℝ) : ‖F' k s‖ ≤ bound k := by
    dsimp [F', bound]
    have hnorm_e : ‖Complex.exp (-Complex.I * (s : ℂ) * (k : ℂ) ^ 2)‖ = 1 := by
      rw [show -Complex.I * (s : ℂ) * (k : ℂ) ^ 2 = ((-(s * (k : ℝ) ^ 2 : ℝ) : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, hnorm_e, mul_one, norm_mul, norm_neg,
      Complex.norm_I, one_mul, hcoeff_Δ k, norm_mul, norm_neg]
    exact le_of_eq (by ring)
  exact hasDerivAt_tsum hbound_sum hF_deriv hF'_le (hF_sum t) t

theorem inner_freeSchrodingerVolGroup_neg_left
    (x y : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) (r : ℝ) :
    ⟪freeSchrodingerVolGroup (-r) x, y⟫_ℂ = ⟪x, freeSchrodingerVolGroup r y⟫_ℂ := by
  have h := (freeSchrodingerVolGroup (-r)).inner_map_map x (freeSchrodingerVolGroup r y)
  have h0 : freeSchrodingerVolGroup (-r) (freeSchrodingerVolGroup r y) = y := by
    have hadd := congrArg (fun U ↦ U y) (freeSchrodingerVolGroup_add r (-r))
    simpa [freeSchrodingerVolGroup_zero] using hadd.symm
  rw [h0] at h
  exact h

private lemma hasDerivAt_freeSchrodingerVolGroup_neg_inner_left
    {φ : AddCircle (2 * Real.pi) → ℂ} (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ)
    (z : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) (t : ℝ) :
    HasDerivAt (fun r ↦ ⟪freeSchrodingerVolGroup (-r) ((memLp_contMDiff hφ).toLp φ), z⟫_ℂ)
      (Complex.I * ⟪freeSchrodingerVolGroup (-t)
        ((memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ)), z⟫_ℂ) t := by
  have heq : (fun r ↦ ⟪freeSchrodingerVolGroup (-r) ((memLp_contMDiff hφ).toLp φ), z⟫_ℂ) =
      fun r ↦ ⟪(memLp_contMDiff hφ).toLp φ, freeSchrodingerVolGroup r z⟫_ℂ :=
    funext fun r ↦ inner_freeSchrodingerVolGroup_neg_left ((memLp_contMDiff hφ).toLp φ) z r
  have hderiv := hasDerivAt_freeSchrodingerVolGroup_inner hφ z t
  have hrhs : Complex.I * ⟪(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ),
        freeSchrodingerVolGroup t z⟫_ℂ =
      Complex.I * ⟪freeSchrodingerVolGroup (-t)
        ((memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ)), z⟫_ℂ := by
    rw [inner_freeSchrodingerVolGroup_neg_left]
  rw [heq]; exact hderiv.congr_deriv hrhs

/-! ### 2. Weak distributional solutions on $\mathbb{T}$ and equivalence with propagator -/

/-- Weak distributional solution on $[0, T]$ of the controlled bilinear Schrödinger PDE
$i \partial_t \psi = (-\partial_x^2 + V + \sum_{j=1}^m u_j(t) W_j) \psi$ on
$\mathbb{T} = \mathrm{AddCircle}(2\pi)$ with $L^\infty$ drift potential $V$ and continuous control
potentials $W_j$. -/
@[expose] def IsTorusWeakSchrodingerSol
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (T : ℝ)
    (u : ℝ → Fin m → ℝ) (ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))))
    (ψ : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) : Prop :=
  0 ≤ T ∧ ContinuousOn ψ (Icc 0 T) ∧ ψ 0 = ψ₀ ∧
    ∀ (φ : AddCircle (2 * Real.pi) → ℂ) (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ),
      IntervalIntegrable
        (fun s ↦ ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
            (torusHamiltonianTest V W u s φ), ψ s⟫_ℂ)
        volume 0 T ∧
      ∀ t ∈ Icc 0 T,
        Complex.I * ⟪(memLp_contMDiff hφ).toLp φ, ψ t - ψ₀⟫_ℂ =
          ∫ s in 0..t, ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
              (torusHamiltonianTest V W u s φ), ψ s⟫_ℂ

/-- Explicit unfolding of `IsTorusWeakSchrodingerSol`. -/
theorem isTorusWeakSchrodingerSol_def
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) (T : ℝ)
    (u : ℝ → Fin m → ℝ) (ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))))
    (ψ : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    IsTorusWeakSchrodingerSol V W T u ψ₀ ψ ↔
      0 ≤ T ∧ ContinuousOn ψ (Icc 0 T) ∧ ψ 0 = ψ₀ ∧
        ∀ (φ : AddCircle (2 * Real.pi) → ℂ) (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ),
          IntervalIntegrable
            (fun s ↦ ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
                (torusHamiltonianTest V W u s φ), ψ s⟫_ℂ)
            volume 0 T ∧
          ∀ t ∈ Icc 0 T,
            Complex.I * ⟪(memLp_contMDiff hφ).toLp φ, ψ t - ψ₀⟫_ℂ =
              ∫ s in 0..t, ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
                  (torusHamiltonianTest V W u s φ), ψ s⟫_ℂ := Iff.rfl

private lemma intervalIntegrable_pairing_of_continuousOn
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → Fin m → ℝ} (hu : IntegrableOn u (Icc 0 T))
    {ψ : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hψ : ContinuousOn ψ (Icc 0 T))
    {φ : AddCircle (2 * Real.pi) → ℂ} (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ) :
    IntervalIntegrable
      (fun s ↦ ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
          (torusHamiltonianTest V W u s φ), ψ s⟫_ℂ)
      volume 0 T := by
  have hu_coord : ∀ j : Fin m, IntegrableOn (fun s ↦ u s j) (Icc 0 T) := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).integrable_comp hu
  have hrew : ∀ s : ℝ,
      ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp (torusHamiltonianTest V W u s φ), ψ s⟫_ℂ =
        ⟪-(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ) +
            mulLpTopCLM V ((memLp_contMDiff hφ).toLp φ), ψ s⟫_ℂ +
          ∑ j : Fin m, (u s j : ℂ) *
            ⟪mulContCLM (W j) ((memLp_contMDiff hφ).toLp φ), ψ s⟫_ℂ := fun s ↦ by
    rw [toLp_torusHamiltonianTest_eq V W u s hφ, torusPotentialCLM_apply, ← add_assoc,
      inner_add_left, sum_inner]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, Complex.conj_ofReal]
  simp_rw [hrew]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  have hc1 : ContinuousOn (fun s ↦
      ⟪-(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ) +
          mulLpTopCLM V ((memLp_contMDiff hφ).toLp φ), ψ s⟫_ℂ) (Icc 0 T) :=
    continuousOn_const.inner hψ
  refine hc1.integrableOn_Icc.add ?_
  clear hc1 hrew
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
  | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      have hcW : ContinuousOn (fun t ↦ ⟪mulContCLM (W j) ((memLp_contMDiff hφ).toLp φ), ψ t⟫_ℂ)
          (Icc 0 T) := continuousOn_const.inner hψ
      have huC : IntegrableOn (fun t ↦ (u t j : ℂ)) (Icc 0 T) :=
        Complex.ofRealCLM.integrable_comp (hu_coord j)
      exact (huC.mul_continuousOn hcW isCompact_Icc).add ih

private lemma inner_freeSchrodingerVolGroup_integral_eq_sub
    {φ : AddCircle (2 * Real.pi) → ℂ} (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ)
    {T : ℝ} (_hT : 0 ≤ T)
    {z g : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hz_cont : ContinuousOn z (Icc 0 T))
    (hz_int : ∀ t ∈ Icc 0 T, z t = z 0 + ∫ s in 0..t, g s)
    (hg_int : IntegrableOn g (Icc 0 T)) :
    ∀ t ∈ Icc 0 T,
      ⟪freeSchrodingerVolGroup (-t) ((memLp_contMDiff hφ).toLp φ), z t⟫_ℂ -
        ⟪(memLp_contMDiff hφ).toLp φ, z 0⟫_ℂ =
      ∫ s in 0..t,
        (Complex.I * ⟪freeSchrodingerVolGroup (-s)
            ((memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ)), z s⟫_ℂ +
          ⟪freeSchrodingerVolGroup (-s) ((memLp_contMDiff hφ).toLp φ), g s⟫_ℂ) := by
  intro t ht
  let φ_L := (memLp_contMDiff hφ).toLp φ
  let Δφ_L := (memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ)
  have hcont_Δ : Continuous (fun s : ℝ ↦ freeSchrodingerVolGroup (-s) Δφ_L) :=
    (continuous_freeSchrodingerVolGroup_apply Δφ_L).comp continuous_neg
  have hcont_φ : Continuous (fun s : ℝ ↦ freeSchrodingerVolGroup (-s) φ_L) :=
    (continuous_freeSchrodingerVolGroup_apply φ_L).comp continuous_neg
  have h1_cont : ContinuousOn (fun s ↦ Complex.I * ⟪freeSchrodingerVolGroup (-s) Δφ_L, z s⟫_ℂ)
      (Icc 0 t) :=
    continuousOn_const.mul (hcont_Δ.continuousOn.inner (hz_cont.mono (Icc_subset_Icc_right ht.2)))
  have h1_ii : IntervalIntegrable
      (fun s ↦ Complex.I * ⟪freeSchrodingerVolGroup (-s) Δφ_L, z s⟫_ℂ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr h1_cont.integrableOn_Icc
  have hg_t : IntegrableOn g (Icc 0 t) := hg_int.mono_set (Icc_subset_Icc_right ht.2)
  have h2_int : IntegrableOn (fun s ↦ ⟪freeSchrodingerVolGroup (-s) φ_L, g s⟫_ℂ) (Icc 0 t) := by
    have hae : AEStronglyMeasurable (fun s ↦ ⟪freeSchrodingerVolGroup (-s) φ_L, g s⟫_ℂ)
        (volume.restrict (Icc 0 t)) := by
      have hp : AEStronglyMeasurable (fun s ↦ (freeSchrodingerVolGroup (-s) φ_L, g s))
          (volume.restrict (Icc 0 t)) :=
        hcont_φ.aestronglyMeasurable.prodMk hg_t.aestronglyMeasurable
      exact continuous_inner.comp_aestronglyMeasurable hp
    refine hg_t.norm.const_mul ‖φ_L‖ |>.mono' hae (Eventually.of_forall fun s ↦ ?_)
    calc ‖⟪freeSchrodingerVolGroup (-s) φ_L, g s⟫_ℂ‖
      _ ≤ ‖freeSchrodingerVolGroup (-s) φ_L‖ * ‖g s‖ := norm_inner_le_norm _ _
      _ = ‖φ_L‖ * ‖g s‖ := by rw [LinearIsometryEquiv.norm_map]
  have h2_ii : IntervalIntegrable (fun s ↦ ⟪freeSchrodingerVolGroup (-s) φ_L, g s⟫_ℂ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr h2_int
  rw [intervalIntegral.integral_add h1_ii h2_ii]
  let K : ℝ → ℝ → ℂ := fun r τ ↦
    if τ ≤ r then Complex.I * ⟪freeSchrodingerVolGroup (-r) Δφ_L, g τ⟫_ℂ else 0
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
    have hae_pair : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (freeSchrodingerVolGroup (-p.1) Δφ_L, g p.2))
        ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) :=
      (hcont_Δ.comp continuous_fst).aestronglyMeasurable.prodMk
        (hg_t.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.comp_snd
    have hae_val : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        Complex.I * ⟪freeSchrodingerVolGroup (-p.1) Δφ_L, g p.2⟫_ℂ)
        ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) :=
      (continuous_const.mul continuous_inner).comp_aestronglyMeasurable hae_pair
    have hset : NullMeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1}
        ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) :=
      (measurableSet_le measurable_snd measurable_fst).nullMeasurableSet
    have hae_K : AEStronglyMeasurable (Function.uncurry K)
        ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
      change AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        if p.2 ≤ p.1 then Complex.I * ⟪freeSchrodingerVolGroup (-p.1) Δφ_L, g p.2⟫_ℂ else 0) _
      exact hae_val.restrict.piecewise hset aestronglyMeasurable_zero
    have hprod_bound : Integrable (fun p : ℝ × ℝ ↦ ‖Δφ_L‖ * ‖g p.2‖)
        ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
      have hg_ioc : Integrable (fun τ ↦ ‖g τ‖) (volume.restrict (Ioc 0 t)) :=
        (hg_t.mono_set Ioc_subset_Icc_self).norm
      have h1 : Integrable (fun _ : ℝ ↦ ‖Δφ_L‖) (volume.restrict (Ioc 0 t)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      exact h1.mul_prod hg_ioc
    refine hprod_bound.mono' hae_K (Eventually.of_forall fun p ↦ ?_)
    dsimp [Function.uncurry, K]
    split_ifs
    · rw [norm_mul, Complex.norm_I, one_mul]
      calc ‖⟪freeSchrodingerVolGroup (-p.1) Δφ_L, g p.2⟫_ℂ‖
        _ ≤ ‖freeSchrodingerVolGroup (-p.1) Δφ_L‖ * ‖g p.2‖ := norm_inner_le_norm _ _
        _ = ‖Δφ_L‖ * ‖g p.2‖ := by rw [LinearIsometryEquiv.norm_map]
    · rw [norm_zero]; positivity
  have hFubini : (∫ r in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..t, K r τ) =
      ∫ τ in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, K r τ := by
    simp_rw [intervalIntegral.integral_of_le ht.1]
    exact MeasureTheory.integral_integral_swap hK_int
  have hLHS_eq : (∫ r in (0 : ℝ)..t, Complex.I * ⟪freeSchrodingerVolGroup (-r) Δφ_L, z r⟫_ℂ) =
      (∫ r in (0 : ℝ)..t, Complex.I * ⟪freeSchrodingerVolGroup (-r) Δφ_L, z 0⟫_ℂ) +
        (∫ r in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..t, K r τ) := by
    have hiA : IntervalIntegrable (fun r ↦ Complex.I * ⟪freeSchrodingerVolGroup (-r) Δφ_L, z 0⟫_ℂ)
        volume 0 t :=
      (continuous_const.mul (hcont_Δ.inner continuous_const)).intervalIntegrable 0 t
    have hiB : IntervalIntegrable (fun r ↦ ∫ τ in (0 : ℝ)..t, K r τ) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      have hint_ioc : Integrable (fun r ↦ ∫ τ in Ioc 0 t, K r τ) (volume.restrict (Ioc 0 t)) :=
        hK_int.integral_prod_left
      simp_rw [intervalIntegral.integral_of_le ht.1]
      exact (integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr hint_ioc
    rw [← intervalIntegral.integral_add hiA hiB]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht.1] at hr
    have hr_T : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
    have hz_r : z r = z 0 + ∫ τ in (0 : ℝ)..r, g τ := hz_int r hr_T
    have hinner_int : ⟪freeSchrodingerVolGroup (-r) Δφ_L, ∫ τ in (0 : ℝ)..r, g τ⟫_ℂ =
        ∫ τ in (0 : ℝ)..r, ⟪freeSchrodingerVolGroup (-r) Δφ_L, g τ⟫_ℂ :=
      (innerSL ℂ (freeSchrodingerVolGroup (-r) Δφ_L)).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hg_t.mono_set (Icc_subset_Icc_right hr.2))) |>.symm
    have hK_split : (∫ τ in (0 : ℝ)..t, K r τ) =
        ∫ τ in (0 : ℝ)..r, Complex.I * ⟪freeSchrodingerVolGroup (-r) Δφ_L, g τ⟫_ℂ := by
      have hi1 : IntervalIntegrable (fun τ ↦ K r τ) volume 0 r := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.1]
        have hg_r := hg_t.mono_set (Icc_subset_Icc_right hr.2)
        have hae : AEStronglyMeasurable
            (fun τ ↦ Complex.I * ⟪freeSchrodingerVolGroup (-r) Δφ_L, g τ⟫_ℂ)
            (volume.restrict (Icc 0 r)) :=
          (continuous_const.mul (continuous_const.inner continuous_id)).comp_aestronglyMeasurable
            hg_r.aestronglyMeasurable
        have hcon : IntegrableOn (fun τ ↦ Complex.I * ⟪freeSchrodingerVolGroup (-r) Δφ_L, g τ⟫_ℂ)
            (Icc 0 r) :=
          (hg_r.norm.const_mul ‖Δφ_L‖).mono' hae (Eventually.of_forall fun τ ↦ by
            rw [norm_mul, Complex.norm_I, one_mul]
            exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map]))
        exact hcon.congr_fun (fun τ hτ ↦ by simp [K, hτ.2]) measurableSet_Icc
      have hi2 : IntervalIntegrable (fun τ ↦ K r τ) volume r t := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.2]
        refine (integrableOn_zero (μ := volume) (s := Icc r t)).congr_fun_ae ?_
        have hne : ∀ᵐ τ ∂volume.restrict (Icc r t), τ ≠ r := by
          rw [ae_restrict_iff' measurableSet_Icc]
          have h0 : ∀ᵐ τ : ℝ, τ ≠ r := by simp [ae_iff, measure_singleton]
          exact h0.mono fun τ hτ _ ↦ hτ
        filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with τ hτ hne'
        simp [K, not_le.mpr (lt_of_le_of_ne hτ.1 hne'.symm)]
      have hpart2 : (∫ τ in (0 : ℝ)..t, K r τ) =
          (∫ τ in (0 : ℝ)..r, K r τ) + ∫ τ in r..t, K r τ :=
        (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have hzero2 : (∫ τ in r..t, K r τ) = 0 := by
        rw [intervalIntegral.integral_of_le hr.2]
        refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
        simp [K, not_le.mpr hτ.1]
      have hpart1 : (∫ τ in (0 : ℝ)..r, K r τ) =
          ∫ τ in (0 : ℝ)..r, Complex.I * ⟪freeSchrodingerVolGroup (-r) Δφ_L, g τ⟫_ℂ := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hr.1] at hτ
        simp [K, hτ.2]
      rw [hpart2, hzero2, add_zero, hpart1]
    rw [hK_split, hz_r, inner_add_right, hinner_int, mul_add, intervalIntegral.integral_const_mul]
  have hRHS_eq : (∫ τ in (0 : ℝ)..t, ∫ r in (0 : ℝ)..t, K r τ) =
      (∫ τ in (0 : ℝ)..t, ⟪freeSchrodingerVolGroup (-t) φ_L, g τ⟫_ℂ) -
        (∫ τ in (0 : ℝ)..t, ⟪freeSchrodingerVolGroup (-τ) φ_L, g τ⟫_ℂ) := by
    have hiA : IntervalIntegrable (fun τ ↦ ⟪freeSchrodingerVolGroup (-t) φ_L, g τ⟫_ℂ) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((innerSL ℂ (freeSchrodingerVolGroup (-t) φ_L)).integrable_comp hg_t)
    rw [← intervalIntegral.integral_sub hiA h2_ii]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ
    have hi1 : IntervalIntegrable (fun r ↦ K r τ) volume 0 τ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1]
      refine (integrableOn_zero (μ := volume) (s := Icc 0 τ)).congr_fun_ae ?_
      have hne : ∀ᵐ r ∂volume.restrict (Icc 0 τ), r ≠ τ := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have h0 : ∀ᵐ r : ℝ, r ≠ τ := by simp [ae_iff, measure_singleton]
        exact h0.mono fun r hr _ ↦ hr
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with r hr hne'
      simp [K, not_le.mpr (lt_of_le_of_ne hr.2 hne')]
    have hi2 : IntervalIntegrable (fun r ↦ K r τ) volume τ t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ.2]
      have hcont_r : Continuous (fun r ↦ Complex.I * ⟪freeSchrodingerVolGroup (-r) Δφ_L, g τ⟫_ℂ) :=
        continuous_const.mul (hcont_Δ.inner continuous_const)
      exact hcont_r.continuousOn.integrableOn_Icc.congr_fun
        (fun r hr ↦ by simp [K, hr.1]) measurableSet_Icc
    have hsplit : (∫ r in (0 : ℝ)..t, K r τ) =
        (∫ r in (0 : ℝ)..τ, K r τ) + ∫ r in τ..t, K r τ :=
      (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have hzero1 : (∫ r in (0 : ℝ)..τ, K r τ) = 0 := by
      rw [intervalIntegral.integral_of_le hτ.1]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      have h0 : ∀ᵐ r : ℝ, r ≠ τ := by simp [ae_iff, measure_singleton]
      exact h0.mono fun r hr hmem ↦ by simp [K, not_le.mpr (lt_of_le_of_ne hmem.2 hr)]
    have hpart2 : (∫ r in τ..t, K r τ) =
        ∫ r in τ..t, Complex.I * ⟪freeSchrodingerVolGroup (-r) Δφ_L, g τ⟫_ℂ :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hτ.2] at hr
        simp [K, hr.1]
    have hftc : (∫ r in τ..t, Complex.I * ⟪freeSchrodingerVolGroup (-r) Δφ_L, g τ⟫_ℂ) =
        ⟪freeSchrodingerVolGroup (-t) φ_L, g τ⟫_ℂ -
          ⟪freeSchrodingerVolGroup (-τ) φ_L, g τ⟫_ℂ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hasDerivAt_freeSchrodingerVolGroup_neg_inner_left hφ (g τ) r)
        ((continuous_const.mul (hcont_Δ.inner continuous_const)).intervalIntegrable τ t)
    rw [hsplit, hzero1, zero_add, hpart2, hftc]
  have hz0_ftc : (∫ r in (0 : ℝ)..t, Complex.I * ⟪freeSchrodingerVolGroup (-r) Δφ_L, z 0⟫_ℂ) =
      ⟪freeSchrodingerVolGroup (-t) φ_L, z 0⟫_ℂ - ⟪φ_L, z 0⟫_ℂ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_freeSchrodingerVolGroup_neg_inner_left hφ (z 0) r)
      ((continuous_const.mul (hcont_Δ.inner continuous_const)).intervalIntegrable 0 t)
    simpa [freeSchrodingerVolGroup_zero] using h
  have hterm_t : (∫ τ in (0 : ℝ)..t, ⟪freeSchrodingerVolGroup (-t) φ_L, g τ⟫_ℂ) =
      ⟪freeSchrodingerVolGroup (-t) φ_L, ∫ τ in (0 : ℝ)..t, g τ⟫_ℂ :=
    (innerSL ℂ (freeSchrodingerVolGroup (-t) φ_L)).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hg_t)
  have hz_t : z t = z 0 + ∫ τ in (0 : ℝ)..t, g τ := hz_int t ht
  rw [hLHS_eq, hFubini, hRHS_eq, hz0_ftc, hterm_t, hz_t, inner_add_right]
  ring

/-- Every `torusSchrodingerPropagator` trajectory is a weak distributional solution of the
controlled bilinear Schrödinger PDE on $\mathbb{T}$. -/
theorem isTorusWeakSchrodingerSol_torusSchrodingerPropagator
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) {T : ℝ} (hT : 0 ≤ T)
    (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T))
    (ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) :
    IsTorusWeakSchrodingerSol V W T u ψ₀ (torusSchrodingerPropagator V W T u hu ψ₀) := by
  refine ⟨hT, continuousOn_torusSchrodingerPropagator V W T u hu ψ₀,
    torusSchrodingerPropagator_zero V W T u hu ψ₀, fun φ hφ ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
  · exact intervalIntegrable_pairing_of_continuousOn V W hT hu
      (continuousOn_torusSchrodingerPropagator V W T u hu ψ₀) hφ
  · set sol := torusInteractionPropagator V W T u hu ψ₀
    have hf := isCaratheodoryLipschitzOn_interactionVectorField V W hT hu
    have hsol_cont : ContinuousOn sol (Icc 0 T) :=
      continuousOn_torusInteractionPropagator V W T u hu ψ₀
    have hsol_int : ∀ r ∈ Icc 0 T, sol r = sol 0 +
        ∫ s in 0..r, interactionVectorField V W u s (sol s) :=
      fun r hr ↦ by
        change torusInteractionPropagator V W T u hu ψ₀ r =
          torusInteractionPropagator V W T u hu ψ₀ 0 + _
        rw [torusInteractionPropagator_zero]
        exact torusInteractionPropagator_eq_add_intervalIntegral V W hT u hu ψ₀ r hr
    have hsol_g_int : IntegrableOn (fun s ↦ interactionVectorField V W u s (sol s)) (Icc 0 T) :=
      hf.integrableOn_comp hsol_cont
    have hpair :=
      inner_freeSchrodingerVolGroup_integral_eq_sub hφ hT hsol_cont hsol_int hsol_g_int t ht
    have hsol0 : sol 0 = ψ₀ := torusInteractionPropagator_zero V W T u hu ψ₀
    rw [hsol0] at hpair
    have hleft : ⟪(memLp_contMDiff hφ).toLp φ, torusSchrodingerPropagator V W T u hu ψ₀ t - ψ₀⟫_ℂ =
        ⟪freeSchrodingerVolGroup (-t) ((memLp_contMDiff hφ).toLp φ), sol t⟫_ℂ -
          ⟪(memLp_contMDiff hφ).toLp φ, ψ₀⟫_ℂ := by
      rw [inner_sub_right, torusSchrodingerPropagator_def, ← inner_freeSchrodingerVolGroup_neg_left]
    rw [hleft, hpair, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hterm1 : Complex.I * (Complex.I * ⟪freeSchrodingerVolGroup (-s)
        ((memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ)), sol s⟫_ℂ) =
        ⟪-(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ),
          torusSchrodingerPropagator V W T u hu ψ₀ s⟫_ℂ := by
      have hsol_eq : sol s = torusInteractionPropagator V W T u hu ψ₀ s := rfl
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, ← inner_neg_left,
        torusSchrodingerPropagator_def, ← inner_freeSchrodingerVolGroup_neg_left, map_neg, hsol_eq]
    have hterm2 : Complex.I * ⟪freeSchrodingerVolGroup (-s) ((memLp_contMDiff hφ).toLp φ),
          interactionVectorField V W u s (sol s)⟫_ℂ =
        ⟪torusPotentialCLM V W (u s) ((memLp_contMDiff hφ).toLp φ),
          torusSchrodingerPropagator V W T u hu ψ₀ s⟫_ℂ := by
      rw [interactionVectorField_apply, inner_smul_right, ← mul_assoc,
        show Complex.I * (-Complex.I) = 1 from by simp [Complex.I_mul_I], one_mul,
        inner_freeSchrodingerVolGroup_neg_left]
      have hcomm : freeSchrodingerVolGroup s (freeSchrodingerVolGroup (-s)
          (torusPotentialCLM V W (u s) (freeSchrodingerVolGroup s (sol s)))) =
          torusPotentialCLM V W (u s) (freeSchrodingerVolGroup s (sol s)) := by
        have hadd := congrArg
          (fun U ↦ U (torusPotentialCLM V W (u s) (freeSchrodingerVolGroup s (sol s))))
          (freeSchrodingerVolGroup_add (-s) s)
        simpa [freeSchrodingerVolGroup_zero] using hadd.symm
      rw [hcomm, ← torusSchrodingerPropagator_def, inner_torusPotentialCLM_left]
    rw [mul_add, hterm1, hterm2, toLp_torusHamiltonianTest_eq V W u s hφ, inner_add_left]

private lemma contMDiff_fourier (k : ℤ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun x : AddCircle (2 * Real.pi) ↦ (fourier k x : ℂ)) := by
  have hcomp_eq : ((fun x : AddCircle (2 * Real.pi) ↦ (fourier k x : ℂ)) ∘
      ((↑) : ℝ → AddCircle (2 * Real.pi))) =
      fun y : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (y : ℂ)) := by
    ext y; rw [Function.comp_apply, fourier_coe_apply]
    congr 1; push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  have hd : ContDiff ℝ ∞ (fun y : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (y : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  rw [← contMDiff_iff_contDiff, ← hcomp_eq] at hd
  exact ((AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl).mp hd

private lemma circleSecondDeriv_fourier_lp (k : ℤ) :
    -(memLp_circleSecondDeriv (contMDiff_fourier k)).toLp
        (circleSecondDeriv (fun x ↦ (fourier k x : ℂ))) =
      ((k : ℂ) ^ 2) • (memLp_contMDiff (contMDiff_fourier k)).toLp (fun x ↦ (fourier k x : ℂ)) := by
  have hd_pt (y : ℝ) :
      circleSecondDeriv (fun z : AddCircle (2 * Real.pi) ↦ (fourier k z : ℂ))
        (y : AddCircle (2 * Real.pi)) =
        -((k : ℂ) ^ 2) * (fourier k (y : AddCircle (2 * Real.pi)) : ℂ) := by
    rw [circleSecondDeriv_coe]
    have hf_fun : (fun z : ℝ ↦ (fourier k (z : AddCircle (2 * Real.pi)) : ℂ)) =
        fun z : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (z : ℂ)) := by
      ext z; rw [fourier_coe_apply]; congr 1; push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]
    have hd1 : deriv (fun z : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (z : ℂ))) =
        fun z : ℝ ↦ (k : ℂ) * Complex.I * Complex.exp ((k : ℂ) * Complex.I * (z : ℂ)) :=
      funext fun z ↦ by
        have hm : HasDerivAt (fun w : ℝ ↦ (k : ℂ) * Complex.I * (w : ℂ))
            ((k : ℂ) * Complex.I) z := by
          simpa using ((hasDerivAt_id z).ofReal_comp.const_mul ((k : ℂ) * Complex.I))
        simpa [Function.comp_def] using
          ((Complex.hasDerivAt_exp ((k : ℂ) * Complex.I * (z : ℂ))).scomp z hm).deriv
    have hd2 : HasDerivAt
        (fun z : ℝ ↦ (k : ℂ) * Complex.I * Complex.exp ((k : ℂ) * Complex.I * (z : ℂ)))
        ((k : ℂ) * Complex.I * ((k : ℂ) * Complex.I *
          Complex.exp ((k : ℂ) * Complex.I * (y : ℂ)))) y := by
      have hm : HasDerivAt (fun w : ℝ ↦ (k : ℂ) * Complex.I * (w : ℂ))
          ((k : ℂ) * Complex.I) y := by
        simpa using ((hasDerivAt_id y).ofReal_comp.const_mul ((k : ℂ) * Complex.I))
      simpa [Function.comp_def] using
        ((Complex.hasDerivAt_exp ((k : ℂ) * Complex.I * (y : ℂ))).scomp y hm).const_mul
          ((k : ℂ) * Complex.I)
    rw [hf_fun, hd1, hd2.deriv, ← congrFun hf_fun y]
    calc (k : ℂ) * Complex.I *
          ((k : ℂ) * Complex.I * (fourier k (y : AddCircle (2 * Real.pi)) : ℂ))
      _ = Complex.I ^ 2 * (k : ℂ) ^ 2 * (fourier k (y : AddCircle (2 * Real.pi)) : ℂ) := by ring
      _ = -((k : ℂ) ^ 2) * (fourier k (y : AddCircle (2 * Real.pi)) : ℂ) := by
          rw [Complex.I_sq]; ring
  rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_neg ((memLp_circleSecondDeriv (contMDiff_fourier k)).toLp
      (circleSecondDeriv (fun x ↦ (fourier k x : ℂ)))),
    (memLp_circleSecondDeriv (contMDiff_fourier k)).coeFn_toLp,
    Lp.coeFn_smul ((k : ℂ) ^ 2)
      ((memLp_contMDiff (contMDiff_fourier k)).toLp (fun x ↦ (fourier k x : ℂ))),
    (memLp_contMDiff (contMDiff_fourier k)).coeFn_toLp] with x hx1 hx2 hx3 hx4
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx3
  rw [hx1, hx2, hx3, hx4, hd_pt y]; ring

private lemma eq_zero_of_free_weak_sol {T : ℝ} (hT : 0 ≤ T)
    {η : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hη_cont : ContinuousOn η (Icc 0 T))
    (hη_free : ∀ (φ : AddCircle (2 * Real.pi) → ℂ) (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ),
      ∀ r ∈ Icc 0 T,
        Complex.I * ⟪(memLp_contMDiff hφ).toLp φ, η r⟫_ℂ =
          ∫ s in 0..r, ⟪-(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ), η s⟫_ℂ)
    {r : ℝ} (hr : r ∈ Icc 0 T) : η r = 0 := by
  have hη_fourier : ∀ k : ℤ, ∀ τ ∈ Icc 0 T,
      ⟪(memLp_contMDiff (contMDiff_fourier k)).toLp (fun x ↦ (fourier k x : ℂ)), η τ⟫_ℂ = 0 := by
    intro k
    let fk := (memLp_contMDiff (contMDiff_fourier k)).toLp (fun x ↦ (fourier k x : ℂ))
    let Δfk := (memLp_circleSecondDeriv (contMDiff_fourier k)).toLp
      (circleSecondDeriv (fun x ↦ (fourier k x : ℂ)))
    have hΔ_eq : -Δfk = ((k : ℂ) ^ 2) • fk := circleSecondDeriv_fourier_lp k
    let a : ℝ → ℂ := fun τ ↦ ⟪fk, η τ⟫_ℂ
    have ha_cont : ContinuousOn a (Icc 0 T) := continuousOn_const.inner hη_cont
    have ha_ode : ∀ τ ∈ Icc 0 T,
        a τ = (0 : ℂ) + ∫ s in 0..τ, (-Complex.I * (k : ℂ) ^ 2) * a s := by
      intro τ hτ
      have hf := hη_free (fun x ↦ (fourier k x : ℂ)) (contMDiff_fourier k) τ hτ
      have hf' : Complex.I * a τ = conj ((k : ℂ) ^ 2) * ∫ s in 0..τ, a s := by
        change Complex.I * ⟪fk, η τ⟫_ℂ = _
        rw [hf, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        change ⟪-Δfk, η s⟫_ℂ = conj ((k : ℂ) ^ 2) * ⟪fk, η s⟫_ℂ
        rw [hΔ_eq, inner_smul_left]
      have hconj_k : conj ((k : ℂ) ^ 2) = (k : ℂ) ^ 2 := by rw [map_pow, map_intCast]
      rw [hconj_k] at hf'
      have hm := congrArg (fun z ↦ (-Complex.I) * z) hf'
      simp only [← mul_assoc, show (-Complex.I) * Complex.I = 1 from by simp [Complex.I_mul_I],
        one_mul] at hm
      rw [zero_add, intervalIntegral.integral_const_mul, hm]
    let A : ℂ →L[ℝ] ℂ := (-Complex.I * (k : ℂ) ^ 2) • ContinuousLinearMap.id ℝ ℂ
    have hf_car := ODE.isCaratheodoryLipschitzOn_linear (E := ℂ) (a := 0) (b := T) hT
      (A := fun _ ↦ A) (g := 0)
      (continuousOn_const.aestronglyMeasurable measurableSet_Icc)
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) integrableOn_zero
    intro τ hτ
    have ha_ode' : ∀ τ ∈ Icc 0 T, a τ = 0 + ∫ s in 0..τ, (A (a s) + 0) := fun τ hτ ↦ by
      simpa [A, Algebra.smul_def] using ha_ode τ hτ
    have hlin := hf_car.eqOn_forwardSol_of_eq_add_intervalIntegral ha_cont ha_ode' hτ
    have hzero : hf_car.forwardSol (0 : ℂ) τ = 0 := by
      have hz_c : ContinuousOn (fun _ : ℝ ↦ (0 : ℂ)) (Icc 0 T) := continuousOn_const
      have hz_i : ∀ s ∈ Icc 0 T, (0 : ℂ) = 0 + ∫ _ in 0..s, (A 0 + 0) := fun _ _ ↦ by simp
      exact (hf_car.eqOn_forwardSol_of_eq_add_intervalIntegral hz_c hz_i hτ).symm
    exact hlin.trans hzero
  let η_h := haarToVolL2.symm (η r)
  have horth : ∀ k : ℤ, fourierBasis.repr η_h k = 0 := fun k ↦ by
    rw [fourierBasis.repr_apply_apply, coe_fourierBasis]
    have hk_mem := memLp_contMDiff (contMDiff_fourier k)
    have heq_f : haarToVolL2.symm (hk_mem.toLp (fun x ↦ (fourier k x : ℂ))) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
          @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 _ k := by
      rw [Lp.ext_iff]
      filter_upwards [coeFn_haarToVolL2_symm (hk_mem.toLp (fun x ↦ (fourier k x : ℂ))),
        ae_haar_of_vol' hk_mem.coeFn_toLp,
        Lp.coeFn_smul ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
          (@fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 _ k),
        coeFn_fourierLp (T := 2 * Real.pi) 2 k] with x hx1 hx2 hx3 hx4
      rw [hx1, hx2, hx3]; simp only [Pi.smul_apply, smul_eq_mul, hx4]
    have hi := hη_fourier k r hr
    have hi' : ⟪haarToVolL2.symm (hk_mem.toLp (fun x ↦ (fourier k x : ℂ))), η_h⟫_ℂ = 0 := by
      have h1 : hk_mem.toLp (fun x ↦ (fourier k x : ℂ)) =
          haarToVolL2 (haarToVolL2.symm (hk_mem.toLp (fun x ↦ (fourier k x : ℂ)))) := by simp
      have h2 : η r = haarToVolL2 η_h := by simp [η_h]
      rw [h1, h2, haarToVolL2.inner_map_map] at hi; exact hi
    rw [heq_f, inner_smul_left] at hi'
    have hsqrt_ne : conj ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.conj_ofReal, Complex.ofReal_ne_zero]
      exact (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    have hzero : ⟪@fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 _ k, η_h⟫_ℂ = 0 :=
      (mul_eq_zero.mp hi').resolve_left hsqrt_ne
    simpa [RCLike.inner_apply', inner_conj_symm] using hzero
  have hη_h0 : η_h = 0 := by apply fourierBasis.repr.injective; ext k; simp [horth k]
  calc η r = haarToVolL2 η_h := by simp [η_h]
    _ = 0 := by rw [hη_h0, map_zero]

private lemma weak_sub_duhamel_is_free_weak_sol
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) {T : ℝ} (hT : 0 ≤ T)
    (u : ℝ → Fin m → ℝ)
    {δ z Fz w : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hz_def : ∀ s, z s = freeSchrodingerVolGroup (-s) (δ s))
    (hFz_def : ∀ s, Fz s = interactionVectorField V W u s (z s))
    (hw_def : ∀ τ, w τ = ∫ s in 0..τ, Fz s)
    (hw_cont : ContinuousOn w (Icc 0 T))
    (hFz_int : IntegrableOn Fz (Icc 0 T))
    (hδ_ii : ∀ (φ : AddCircle (2 * Real.pi) → ℂ) (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ),
      IntervalIntegrable (fun s ↦ ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
        (torusHamiltonianTest V W u s φ), δ s⟫_ℂ) volume 0 T)
    (hδ_weak : ∀ (φ : AddCircle (2 * Real.pi) → ℂ) (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ),
      ∀ r ∈ Icc 0 T,
        Complex.I * ⟪(memLp_contMDiff hφ).toLp φ, δ r⟫_ℂ =
          ∫ s in 0..r, ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
              (torusHamiltonianTest V W u s φ), δ s⟫_ℂ)
    (φ : AddCircle (2 * Real.pi) → ℂ) (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    Complex.I * ⟪(memLp_contMDiff hφ).toLp φ, δ r - freeSchrodingerVolGroup r (w r)⟫_ℂ =
      ∫ s in 0..r, ⟪-(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ),
        δ s - freeSchrodingerVolGroup s (w s)⟫_ℂ := by
  have hw_int : ∀ τ ∈ Icc 0 T, w τ = w 0 + ∫ s in 0..τ, Fz s := fun _ _ ↦ by
    rw [hw_def 0, intervalIntegral.integral_same, zero_add, hw_def]
  have hw_sub := inner_freeSchrodingerVolGroup_integral_eq_sub hφ hT hw_cont hw_int hFz_int r hr
  have hw0 : w 0 = 0 := by rw [hw_def 0, intervalIntegral.integral_same]
  rw [hw0, inner_zero_right, sub_zero] at hw_sub
  have hw_left : Complex.I * ⟪(memLp_contMDiff hφ).toLp φ, freeSchrodingerVolGroup r (w r)⟫_ℂ =
      Complex.I * ⟪freeSchrodingerVolGroup (-r) ((memLp_contMDiff hφ).toLp φ), w r⟫_ℂ :=
    by rw [inner_freeSchrodingerVolGroup_neg_left]
  rw [inner_sub_right, mul_sub, hw_left, hδ_weak φ hφ r hr, hw_sub,
    ← intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable
      (fun s ↦ ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
          (torusHamiltonianTest V W u s φ), δ s⟫_ℂ) volume 0 r :=
    (hδ_ii φ hφ).mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le hT] using hr))
  have hi2 : IntervalIntegrable
      (fun s ↦ Complex.I * (Complex.I * ⟪freeSchrodingerVolGroup (-s)
          ((memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ)), w s⟫_ℂ +
        ⟪freeSchrodingerVolGroup (-s) ((memLp_contMDiff hφ).toLp φ), Fz s⟫_ℂ)) volume 0 r := by
    have hi_a : IntervalIntegrable
        (fun s ↦ Complex.I * ⟪freeSchrodingerVolGroup (-s)
            ((memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ)), w s⟫_ℂ) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (continuousOn_const.mul
          (((continuous_freeSchrodingerVolGroup_apply _).comp continuous_neg).continuousOn.inner
            (hw_cont.mono (Icc_subset_Icc_right hr.2)))).integrableOn_Icc
    have hi_b : IntervalIntegrable
        (fun s ↦ ⟪freeSchrodingerVolGroup (-s) ((memLp_contMDiff hφ).toLp φ), Fz s⟫_ℂ)
        volume 0 r := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.1]
      have hFz_r := hFz_int.mono_set (Icc_subset_Icc_right hr.2)
      have hae : AEStronglyMeasurable
          (fun s ↦ ⟪freeSchrodingerVolGroup (-s) ((memLp_contMDiff hφ).toLp φ), Fz s⟫_ℂ)
          (volume.restrict (Icc 0 r)) :=
        continuous_inner.comp_aestronglyMeasurable
          ((((continuous_freeSchrodingerVolGroup_apply _).comp
            continuous_neg).aestronglyMeasurable).prodMk hFz_r.aestronglyMeasurable)
      refine (hFz_r.norm.const_mul ‖(memLp_contMDiff hφ).toLp φ‖).mono' hae
        (Eventually.of_forall fun s ↦ ?_)
      exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    exact (hi_a.add hi_b).const_mul Complex.I
  rw [← intervalIntegral.integral_sub hi1 hi2]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hcomm1 : ⟪freeSchrodingerVolGroup (-s)
      ((memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ)), w s⟫_ℂ =
      ⟪(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ),
        freeSchrodingerVolGroup s (w s)⟫_ℂ :=
    inner_freeSchrodingerVolGroup_neg_left _ _ s
  have hcomm2 : Complex.I * ⟪freeSchrodingerVolGroup (-s) ((memLp_contMDiff hφ).toLp φ), Fz s⟫_ℂ =
      ⟪torusPotentialCLM V W (u s) ((memLp_contMDiff hφ).toLp φ), δ s⟫_ℂ := by
    have hFz_eq : Fz s = (-Complex.I) • freeSchrodingerVolGroup (-s)
        (torusPotentialCLM V W (u s) (δ s)) := by
      rw [hFz_def s, interactionVectorField_apply, hz_def s]
      have h0 : freeSchrodingerVolGroup s (freeSchrodingerVolGroup (-s) (δ s)) = δ s := by
        have hadd := congrArg (fun U ↦ U (δ s)) (freeSchrodingerVolGroup_add (-s) s)
        simpa [freeSchrodingerVolGroup_zero] using hadd.symm
      rw [h0]
    rw [hFz_eq, inner_smul_right, ← mul_assoc,
      show Complex.I * (-Complex.I) = 1 from by simp [Complex.I_mul_I], one_mul,
      inner_freeSchrodingerVolGroup_neg_left]
    have h0 : freeSchrodingerVolGroup s
        (freeSchrodingerVolGroup (-s) (torusPotentialCLM V W (u s) (δ s))) =
        torusPotentialCLM V W (u s) (δ s) := by
      have hadd := congrArg (fun U ↦ U (torusPotentialCLM V W (u s) (δ s)))
        (freeSchrodingerVolGroup_add (-s) s)
      simpa [freeSchrodingerVolGroup_zero] using hadd.symm
    rw [h0, inner_torusPotentialCLM_left]
  rw [toLp_torusHamiltonianTest_eq V W u s hφ, inner_add_left, mul_add, hcomm2, ← mul_assoc,
    Complex.I_mul_I, neg_one_mul, hcomm1, ← inner_neg_left]
  calc ⟪-(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ), δ s⟫_ℂ +
        ⟪torusPotentialCLM V W (u s) ((memLp_contMDiff hφ).toLp φ), δ s⟫_ℂ -
        (⟪-(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ),
            freeSchrodingerVolGroup s (w s)⟫_ℂ +
          ⟪torusPotentialCLM V W (u s) ((memLp_contMDiff hφ).toLp φ), δ s⟫_ℂ)
    _ = ⟪-(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ), δ s⟫_ℂ -
          ⟪-(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ),
            freeSchrodingerVolGroup s (w s)⟫_ℂ := by ring
    _ = ⟪-(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ),
          δ s - freeSchrodingerVolGroup s (w s)⟫_ℂ := (inner_sub_right _ _ _).symm

private lemma eq_zero_of_weak_sub_sol
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) {T : ℝ} (hT : 0 ≤ T)
    (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T))
    {δ : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hδ_cont : ContinuousOn δ (Icc 0 T))
    (hδ_ii : ∀ (φ : AddCircle (2 * Real.pi) → ℂ) (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ),
      IntervalIntegrable (fun s ↦ ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
        (torusHamiltonianTest V W u s φ), δ s⟫_ℂ) volume 0 T)
    (hδ_weak : ∀ (φ : AddCircle (2 * Real.pi) → ℂ) (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ),
      ∀ r ∈ Icc 0 T,
        Complex.I * ⟪(memLp_contMDiff hφ).toLp φ, δ r⟫_ℂ =
          ∫ s in 0..r, ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
              (torusHamiltonianTest V W u s φ), δ s⟫_ℂ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : δ t = 0 := by
  let z : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
    fun r ↦ freeSchrodingerVolGroup (-r) (δ r)
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    Continuous.comp_continuousOn'
      (g := fun p : ℝ × Lp ℂ 2 volume ↦ freeSchrodingerVolGroup p.1 p.2)
      (f := fun r ↦ (-r, δ r)) continuous_freeSchrodingerVolGroup_uncurry
      (continuousOn_neg.prodMk hδ_cont)
  let Fz : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
    fun s ↦ interactionVectorField V W u s (z s)
  have hFz_int : IntegrableOn Fz (Icc 0 T) :=
    (isCaratheodoryLipschitzOn_interactionVectorField V W hT hu).integrableOn_comp hz_cont
  let w : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
    fun r ↦ ∫ s in 0..r, Fz s
  have hw_cont : ContinuousOn w (Icc 0 T) := by
    have hw_ac := ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      hFz_int).absolutelyContinuousOnInterval_intervalIntegral' (a := 0) left_mem_uIcc
    simpa only [uIcc_of_le hT] using hw_ac.continuousOn
  let η : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
    fun r ↦ δ r - freeSchrodingerVolGroup r (w r)
  have hη_cont : ContinuousOn η (Icc 0 T) :=
    hδ_cont.sub (Continuous.comp_continuousOn'
      (g := fun p : ℝ × Lp ℂ 2 volume ↦ freeSchrodingerVolGroup p.1 p.2)
      (f := fun r ↦ (r, w r)) continuous_freeSchrodingerVolGroup_uncurry
      (continuousOn_id.prodMk hw_cont))
  have hη_free : ∀ (φ : AddCircle (2 * Real.pi) → ℂ) (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ),
      ∀ r ∈ Icc 0 T,
        Complex.I * ⟪(memLp_contMDiff hφ).toLp φ, η r⟫_ℂ =
          ∫ s in 0..r, ⟪-(memLp_circleSecondDeriv hφ).toLp (circleSecondDeriv φ), η s⟫_ℂ :=
    fun φ hφ _ hr ↦
      weak_sub_duhamel_is_free_weak_sol V W hT u (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        hw_cont hFz_int hδ_ii hδ_weak φ hφ hr
  have hη_zero : ∀ r ∈ Icc 0 T, η r = 0 :=
    fun r hr ↦ eq_zero_of_free_weak_sol hT hη_cont hη_free hr
  have hz_eq_w : ∀ r ∈ Icc 0 T, z r = w r := fun r hr ↦ by
    have hηr := sub_eq_zero.mp (hη_zero r hr)
    have h0 := congrArg (freeSchrodingerVolGroup (-r)) hηr
    have hinv : freeSchrodingerVolGroup (-r) (freeSchrodingerVolGroup r (w r)) = w r := by
      have hadd := congrArg (fun U ↦ U (w r)) (freeSchrodingerVolGroup_add r (-r))
      simpa [freeSchrodingerVolGroup_zero] using hadd.symm
    simpa [z, hinv] using h0
  have hz0_sol : ∀ r ∈ Icc 0 T,
      z r = (0 : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) +
        ∫ s in 0..r, interactionVectorField V W u s (z s) := fun r hr ↦ by
    rw [zero_add]; exact hz_eq_w r hr
  have hz_zero : z t = 0 := by
    let hf := isCaratheodoryLipschitzOn_interactionVectorField V W hT hu
    have hfwd := hf.eqOn_forwardSol_of_eq_add_intervalIntegral hz_cont hz0_sol ht
    have hzero_c : ContinuousOn (fun _ : ℝ ↦
        (0 : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))))) (Icc 0 T) := continuousOn_const
    have hzero_i : ∀ r ∈ Icc 0 T, (0 : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))) = 0 +
        ∫ s in 0..r, interactionVectorField V W u s 0 := fun r _ ↦ by
      simp only [interactionVectorField_apply, map_zero, smul_zero, intervalIntegral.integral_zero,
        add_zero]
    exact hfwd.trans (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hzero_c hzero_i ht).symm
  have h := congrArg (freeSchrodingerVolGroup t) hz_zero
  have h0 : freeSchrodingerVolGroup t (freeSchrodingerVolGroup (-t) (δ t)) = δ t := by
    have hadd := congrArg (fun U ↦ U (δ t)) (freeSchrodingerVolGroup_add (-t) t)
    simpa [freeSchrodingerVolGroup_zero] using hadd.symm
  simpa [z, h0] using h

/-- Uniqueness of weak solutions: any weak solution of the controlled bilinear Schrödinger PDE
on $\mathbb{T}$ with $u \in L^1([0, T], \mathbb{R}^m)$ coincides pointwise on $[0, T]$ with
`torusSchrodingerPropagator`. -/
theorem eqOn_torusSchrodingerPropagator_of_isTorusWeakSchrodingerSol
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))))
    {m : ℕ} (W : Fin m → C(AddCircle (2 * Real.pi), ℝ)) {T : ℝ} (hT : 0 ≤ T)
    (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T))
    {ψ₀ : Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))}
    {ψ : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hψ : IsTorusWeakSchrodingerSol V W T u ψ₀ ψ) :
    EqOn ψ (torusSchrodingerPropagator V W T u hu ψ₀) (Icc 0 T) := by
  intro t ht
  have hex := isTorusWeakSchrodingerSol_torusSchrodingerPropagator V W hT u hu ψ₀
  let δ : ℝ → Lp ℂ 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
    fun s ↦ ψ s - torusSchrodingerPropagator V W T u hu ψ₀ s
  have hδ_cont : ContinuousOn δ (Icc 0 T) := hψ.2.1.sub hex.2.1
  have hδ_ii : ∀ (φ : AddCircle (2 * Real.pi) → ℂ) (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ),
      IntervalIntegrable (fun s ↦ ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
        (torusHamiltonianTest V W u s φ), δ s⟫_ℂ) volume 0 T := fun φ hφ ↦ by
    have hsub := (hψ.2.2.2 φ hφ).1.sub (hex.2.2.2 φ hφ).1
    have hfun : (fun s ↦ ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
        (torusHamiltonianTest V W u s φ), δ s⟫_ℂ) =
        fun s ↦ ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
            (torusHamiltonianTest V W u s φ), ψ s⟫_ℂ -
          ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
            (torusHamiltonianTest V W u s φ),
            torusSchrodingerPropagator V W T u hu ψ₀ s⟫_ℂ := funext fun s ↦ inner_sub_right _ _ _
    rwa [hfun]
  have hδ_weak : ∀ (φ : AddCircle (2 * Real.pi) → ℂ) (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ φ),
      ∀ r ∈ Icc 0 T,
        Complex.I * ⟪(memLp_contMDiff hφ).toLp φ, δ r⟫_ℂ =
          ∫ s in 0..r, ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
              (torusHamiltonianTest V W u s φ), δ s⟫_ℂ := by
    intro φ hφ r hr
    have h1 := (hψ.2.2.2 φ hφ).2 r hr
    have h2 := (hex.2.2.2 φ hφ).2 r hr
    have hi1 : IntervalIntegrable
        (fun s ↦ ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
            (torusHamiltonianTest V W u s φ), ψ s⟫_ℂ) volume 0 r :=
      (hψ.2.2.2 φ hφ).1.mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le hT] using hr))
    have hi2 : IntervalIntegrable
        (fun s ↦ ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
            (torusHamiltonianTest V W u s φ),
          torusSchrodingerPropagator V W T u hu ψ₀ s⟫_ℂ) volume 0 r :=
      (hex.2.2.2 φ hφ).1.mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le hT] using hr))
    calc Complex.I * ⟪(memLp_contMDiff hφ).toLp φ, δ r⟫_ℂ
      _ = Complex.I * ⟪(memLp_contMDiff hφ).toLp φ, ψ r - ψ₀⟫_ℂ -
            Complex.I * ⟪(memLp_contMDiff hφ).toLp φ,
              torusSchrodingerPropagator V W T u hu ψ₀ r - ψ₀⟫_ℂ := by
          simp only [δ, inner_sub_right]; ring
      _ = (∫ s in 0..r, ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
            (torusHamiltonianTest V W u s φ), ψ s⟫_ℂ) -
            ∫ s in 0..r, ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
              (torusHamiltonianTest V W u s φ),
              torusSchrodingerPropagator V W T u hu ψ₀ s⟫_ℂ := by rw [h1, h2]
      _ = ∫ s in 0..r, ⟪(memLp_torusHamiltonianTest V W u s hφ).toLp
            (torusHamiltonianTest V W u s φ), δ s⟫_ℂ := by
          rw [← intervalIntegral.integral_sub hi1 hi2]
          refine intervalIntegral.integral_congr fun s _ ↦ (inner_sub_right _ _ _).symm
  exact sub_eq_zero.mp (eq_zero_of_weak_sub_sol V W hT u hu hδ_cont hδ_ii hδ_weak ht)

end Papers.arxiv_2503_14450
