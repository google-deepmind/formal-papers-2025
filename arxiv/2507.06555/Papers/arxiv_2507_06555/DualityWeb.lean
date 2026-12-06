module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoharu Kawana, "Landau theory for lattice
   higher gauge theory and Kramers-Wannier duality", arXiv:2507.06555 (v1),
   https://arxiv.org/abs/2507.06555. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_06555.GaugeTheory
public import Papers.arxiv_2507_06555.HubbardStratonovich
public import Papers.arxiv_2507_06555.KramersWannierDuality
public import Papers.arxiv_2507_06555.LatticeComplex
public import TauCeti.Analysis.InnerProductSpace.Orientation

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Duality Web, Gauged Hubbard–Stratonovich Theory, and Remaining Derivations

Completes the U(1) Hubbard–Stratonovich integral identity, Appendix D gauged Hubbard–Stratonovich
duality (eq. (162)), the four-corner lattice Kramers–Wannier / Hubbard–Stratonovich duality diagram
of Figure 1 for $G = \mathbb{Z}_2$, and remaining derivations from the
paper (exponential-volume weight cancellation eqs. (20)/(23a)/(34)–(35), opposite-side
transverse-neighbor first-order cancellation and Neumann resolvent expansion
`arXiv_ver1.tex:906-965`, spherical contraction `p(z) = 1` eq. (72), and Schwartz Poisson
resummation eq. (151)).

## Main declarations

- `u1PartitionFun_eq_hsIntegral`: $\mathrm{U}(1)$ Hubbard–Stratonovich duality (eqs. (27)–(28)).
- `gaugedSurfaceSymMatrix`, `posDef_shiftAdd_gaugedSurfaceMatrix`,
  `finiteGaugedPartitionFun_eq_hsIntegral`, `gaugedDualPartitionFun_eq_hsIntegral`: Appendix D
  gauged Hubbard–Stratonovich transformation (eq. (162)).
- `zmodN_pontryagin_selfDual`, `kw_hs_duality_web_z2`: $\mathbb{Z}_N$ Pontryagin self-duality and
  exact four-corner commuting duality web for $G = \mathbb{Z}_2$ (Figure 1).
- `expVolumeWeight_plaquette_mul_star`, `resolvent_neumann_truncation`,
  `sphericalProjectionNormSq_eq_one`, `schwartz_poissonSummation_eq`,
  `particle_string_duality_dim`: remaining exact paper derivations.

## Source correspondence

- Source: `arXiv_ver1.tex` (`arXiv:2507.06555v1`),
  Figure 1 (lines 165–190), Section 3.1 (lines 601–633, 655–674, 731–736), Section 3.2
  (lines 906–965), Section 4.1 (lines 1173–1187), Section 5.2 (lines 2286–2292), Appendix C
  (lines 2578–2582), and Appendix D (lines 2639–2654).
-/

public section
noncomputable section

namespace Papers.arxiv_2507_06555

open Finset MeasureTheory TauCeti TauCeti.Probability
open scoped ComplexOrder Matrix

private abbrev Cell := HypercubicCell
private abbrev OPlaq := OrientedPlaquette
private abbrev SAS := SelfAvoidingSurface

section U1HubbardStratonovich

private lemma real_finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))) hs0 (ha0.trans hag)

private lemma exp_bound_complex_inner {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℂ)
    (v φ : ι → ℂ) (hv : ∀ i, ‖v i‖ = ‖w i‖) :
    Real.exp (-2 * (star v ⬝ᵥ φ).re) ≤
      ∑ s : ι → Bool × Bool, Real.exp (-2 * (star (fun i ↦
        (((if (s i).1 then ‖w i‖ else -‖w i‖ : ℝ) : ℂ) +
          ((if (s i).2 then ‖w i‖ else -‖w i‖ : ℝ) : ℂ) * Complex.I)) ⬝ᵥ φ).re) := by
  let sig (σ : Bool) (r : ℝ) : ℝ := if σ then r else -r
  let u (s : ι → Bool × Bool) (i : ι) : ℂ :=
    ((sig (s i).1 ‖w i‖ : ℝ) : ℂ) + ((sig (s i).2 ‖w i‖ : ℝ) : ℂ) * Complex.I
  have hterm (i : ι) :
      Real.exp (-2 * (star (v i) * φ i).re) ≤
        (Real.exp (2 * ‖w i‖ * (φ i).re) + Real.exp (-2 * ‖w i‖ * (φ i).re)) *
          (Real.exp (2 * ‖w i‖ * (φ i).im) + Real.exp (-2 * ‖w i‖ * (φ i).im)) := by
    have hre_v : |(v i).re| ≤ ‖w i‖ := hv i ▸ Complex.abs_re_le_norm (v i)
    have him_v : |(v i).im| ≤ ‖w i‖ := hv i ▸ Complex.abs_im_le_norm (v i)
    have hre_bnd : -2 * ((v i).re * (φ i).re) ≤ 2 * ‖w i‖ * |(φ i).re| := by
      have := mul_le_mul_of_nonneg_left (neg_le_abs ((v i).re * (φ i).re)) zero_le_two
      rw [abs_mul] at this
      have h2 := mul_le_mul_of_nonneg_right hre_v (abs_nonneg (φ i).re)
      linarith
    have him_bnd : -2 * ((v i).im * (φ i).im) ≤ 2 * ‖w i‖ * |(φ i).im| := by
      have := mul_le_mul_of_nonneg_left (neg_le_abs ((v i).im * (φ i).im)) zero_le_two
      rw [abs_mul] at this
      have h2 := mul_le_mul_of_nonneg_right him_v (abs_nonneg (φ i).im)
      linarith
    have hre_exp :
        Real.exp (-2 * ((v i).re * (φ i).re)) ≤
          Real.exp (2 * ‖w i‖ * (φ i).re) + Real.exp (-2 * ‖w i‖ * (φ i).re) := by
      rcases le_total 0 (φ i).re with h | h
      · rw [abs_of_nonneg h] at hre_bnd
        exact (Real.exp_le_exp.mpr hre_bnd).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [abs_of_nonpos h] at hre_bnd
        have h' : -2 * ((v i).re * (φ i).re) ≤ -2 * ‖w i‖ * (φ i).re := by linarith
        exact (Real.exp_le_exp.mpr h').trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    have him_exp :
        Real.exp (-2 * ((v i).im * (φ i).im)) ≤
          Real.exp (2 * ‖w i‖ * (φ i).im) + Real.exp (-2 * ‖w i‖ * (φ i).im) := by
      rcases le_total 0 (φ i).im with h | h
      · rw [abs_of_nonneg h] at him_bnd
        exact (Real.exp_le_exp.mpr him_bnd).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [abs_of_nonpos h] at him_bnd
        have h' : -2 * ((v i).im * (φ i).im) ≤ -2 * ‖w i‖ * (φ i).im := by linarith
        exact (Real.exp_le_exp.mpr h').trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    have hsplit : -2 * (star (v i) * φ i).re =
        -2 * ((v i).re * (φ i).re) + -2 * ((v i).im * (φ i).im) := by
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [hsplit, Real.exp_add]
    exact mul_le_mul hre_exp him_exp (Real.exp_pos _).le (by positivity)
  have hprod : Real.exp (-2 * (star v ⬝ᵥ φ).re) ≤
      ∏ i : ι, (Real.exp (2 * ‖w i‖ * (φ i).re) + Real.exp (-2 * ‖w i‖ * (φ i).re)) *
        (Real.exp (2 * ‖w i‖ * (φ i).im) + Real.exp (-2 * ‖w i‖ * (φ i).im)) := by
    rw [dotProduct, Complex.re_sum, Finset.mul_sum, Real.exp_sum]
    exact real_finset_prod_le_prod univ _ _ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ hterm i
  have hexpand :
      (∏ i : ι, (Real.exp (2 * ‖w i‖ * (φ i).re) + Real.exp (-2 * ‖w i‖ * (φ i).re)) *
        (Real.exp (2 * ‖w i‖ * (φ i).im) + Real.exp (-2 * ‖w i‖ * (φ i).im))) =
      ∑ s : ι → Bool × Bool, Real.exp (-2 * (star (u s) ⬝ᵥ φ).re) := by
    have hre_pair (i : ι) (a b : ℝ) :
        (star (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I) * φ i).re =
          a * (φ i).re + b * (φ i).im := by
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hsig_t (r : ℝ) : sig true r = r := rfl
    have hsig_f (r : ℝ) : sig false r = -r := rfl
    have hfac (i : ι) :
        (Real.exp (2 * ‖w i‖ * (φ i).re) + Real.exp (-2 * ‖w i‖ * (φ i).re)) *
          (Real.exp (2 * ‖w i‖ * (φ i).im) + Real.exp (-2 * ‖w i‖ * (φ i).im)) =
        ∑ p : Bool × Bool,
          Real.exp (-2 * (star (((sig p.1 ‖w i‖ : ℝ) : ℂ) +
            ((sig p.2 ‖w i‖ : ℝ) : ℂ) * Complex.I) * φ i).re) := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp_rw [hre_pair, hsig_t, hsig_f]
      have h1 : -2 * (‖w i‖ * (φ i).re + ‖w i‖ * (φ i).im) =
          -2 * ‖w i‖ * (φ i).re + -2 * ‖w i‖ * (φ i).im := by ring
      have h2 : -2 * (‖w i‖ * (φ i).re + -‖w i‖ * (φ i).im) =
          -2 * ‖w i‖ * (φ i).re + 2 * ‖w i‖ * (φ i).im := by ring
      have h3 : -2 * (-‖w i‖ * (φ i).re + ‖w i‖ * (φ i).im) =
          2 * ‖w i‖ * (φ i).re + -2 * ‖w i‖ * (φ i).im := by ring
      have h4 : -2 * (-‖w i‖ * (φ i).re + -‖w i‖ * (φ i).im) =
          2 * ‖w i‖ * (φ i).re + 2 * ‖w i‖ * (φ i).im := by ring
      rw [h1, h2, h3, h4, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring
    simp_rw [hfac, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [dotProduct, Complex.re_sum, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by rfl
  exact hprod.trans_eq hexpand

/-- Exact Hubbard–Stratonovich partition function identity for compact $\mathrm{U}(1)$ lattice
higher gauge theory (Section 3.1, equations (27)–(28)). -/
theorem u1PartitionFun_eq_hsIntegral (D L p : ℕ) [NeZero L] {β : ℝ} (hβ : 0 < β)
    {w : SelfAvoidingSurface D L p → ℂ} (hw : IsNormalizedWeight D L p w) {k₀ : ℝ}
    (hk₀ : (Fintype.card (OrientedPlaquette D L p) : ℝ) < k₀) :
    let A := (k₀ : ℂ) • (1 : Matrix (SelfAvoidingSurface D L p) (SelfAvoidingSurface D L p) ℂ) +
      surfaceSymMatrix D L p
    let χ := AddCircle.toCircle_addChar (T := 2 * Real.pi)
    u1PartitionFun D L p β (fun θ ↦ 1 - ((χ θ : Circle) : ℂ).re) =
      Real.exp (-β * (Fintype.card (HypercubicCell D L (p + 1)) : ℝ) -
          (β / 2) * k₀ * ∑ C : SelfAvoidingSurface D L p, ‖w C‖ ^ 2) *
        (((Real.pi * β / 2) ^ Fintype.card (SelfAvoidingSurface D L p) * A.det.re)⁻¹ *
          ∫ φ : SelfAvoidingSurface D L p → ℂ, Real.exp (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re -
            u1DualPotential D L p w φ)) := by
  intro A χ
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hA : A.PosDef := posDef_shiftAdd_surfaceMatrix D L p hk₀
  let v (θ : Cell D L p → AddCircle (2 * Real.pi)) (C : SAS D L p) : ℂ :=
    star (w C) * ((wilsonSurface (fun c ↦ χ (θ c)) C.1 : Circle) : ℂ)
  let c_shift : ℝ := -β * (Fintype.card (Cell D L (p + 1)) : ℝ) -
    (β / 2) * k₀ * ∑ C : SAS D L p, ‖w C‖ ^ 2
  let Φ (θ : Cell D L p → AddCircle (2 * Real.pi)) (φ : SAS D L p → ℂ) : ℝ :=
    Real.exp (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re - 2 * (star (v θ) ⬝ᵥ φ).re)
  have hact (θ : Cell D L p → AddCircle (2 * Real.pi)) :
      -finiteGaugeAction β (fun a ↦ 1 - ((χ a : Circle) : ℂ).re) θ =
        c_shift + (β / 2) * (star (v θ) ⬝ᵥ A *ᵥ v θ).re := by
    rw [finiteGaugeAction_eq_wilsonAction]
    have hre_quad : (star (v θ) ⬝ᵥ surfaceSymMatrix D L p *ᵥ v θ).re =
        ∑ c₁ : Cell D L (p + 1),
          (2 : ℝ) * ((wilsonSurface (fun c ↦ χ (θ c)) (plaquette c₁) : Circle) : ℂ).re := by
      have hq := wilsonAction_eq_surfaceSymQuadratic hw (fun c ↦ χ (θ c))
      change (star (v θ) ⬝ᵥ surfaceSymMatrix D L p *ᵥ v θ) = _ at hq
      rw [hq, Complex.re_sum]; refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
      rw [Complex.add_re, wilsonSurface_neg_circle_coe, Complex.star_def, Complex.conj_re]; ring
    have hnorm_v : (star (v θ) ⬝ᵥ ((k₀ : ℂ) • (1 : Matrix _ _ ℂ)) *ᵥ v θ).re =
        k₀ * ∑ C : SAS D L p, ‖w C‖ ^ 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.re_ofReal_mul, dotProduct, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul',
        show ‖v θ C‖ = ‖w C‖ by simp [v, Circle.norm_coe], ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [show (star (v θ) ⬝ᵥ A *ᵥ v θ).re = _ from by
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, hnorm_v, hre_quad], wilsonAction_def]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum]
    dsimp only [c_shift]; ring
  let M := u1LinkMeasure D L p
  have hLHS : u1PartitionFun D L p β (fun θ ↦ 1 - ((χ θ : Circle) : ℂ).re) =
      Real.exp c_shift * (((Real.pi * β / 2) ^ Fintype.card (SAS D L p) * A.det.re)⁻¹ *
        ∫ θ, ∫ φ : SAS D L p → ℂ, Φ θ φ ∂volume ∂M) := by
    rw [u1PartitionFun_def]
    simp_rw [hact, Real.exp_add, complexGaussian_hs_integral hA hβ _,
      ← mul_assoc (Real.exp c_shift)]
    rw [integral_const_mul, mul_assoc]
  let u (s : SAS D L p → Bool × Bool) (C : SAS D L p) : ℂ :=
    (((if (s C).1 then ‖w C‖ else -‖w C‖ : ℝ) : ℂ) +
      ((if (s C).2 then ‖w C‖ else -‖w C‖ : ℝ) : ℂ) * Complex.I)
  let G_dom (φ : SAS D L p → ℂ) : ℝ :=
    ∑ s : SAS D L p → Bool × Bool,
      Real.exp (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re - 2 * (star (u s) ⬝ᵥ φ).re)
  have hG_int : Integrable G_dom (volume : Measure (SAS D L p → ℂ)) := by
    dsimp only [G_dom]
    induction (univ : Finset (SAS D L p → Bool × Bool)) using Finset.induction_on with
    | empty => simp
    | @insert s S hs ih =>
      simp_rw [Finset.sum_insert hs]
      exact (integrable_complexGaussian_hs hA hβ (u s)).add ih
  have hΦ_bound : ∀ θ φ, ‖Φ θ φ‖ ≤ G_dom φ := fun θ φ ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hb := exp_bound_complex_inner w (v θ) φ fun C ↦ by simp [v, Circle.norm_coe]
    have hmul := mul_le_mul_of_nonneg_left hb
      (Real.exp_pos (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re)).le
    rw [← Real.exp_add, Finset.mul_sum] at hmul
    convert hmul using 1
    · congr 1; ring
    · refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [← Real.exp_add]; congr 1; ring
  have hv_cont : Continuous v := continuous_pi fun C ↦ continuous_const.mul <|
    continuous_subtype_val.comp (by
      simp only [wilsonSurface_def]
      induction (univ : Finset (Cell D L p)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert c S hc ih =>
        simp_rw [Finset.prod_insert hc]
        exact ((AddCircle.continuous_toCircle.comp (continuous_apply c)).zpow _).mul ih)
  have hdot_cont : Continuous fun p : (Cell D L p → AddCircle (2 * Real.pi)) ×
      (SAS D L p → ℂ) ↦ (star (v p.1) ⬝ᵥ p.2).re := by
    refine Complex.continuous_re.comp ?_
    simp only [dotProduct]
    induction (univ : Finset (SAS D L p)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert C S hC ih =>
      simp_rw [Finset.sum_insert hC]
      exact ((continuous_star.comp ((continuous_apply C).comp (hv_cont.comp continuous_fst))).mul
        ((continuous_apply C).comp continuous_snd)).add ih
  have hmv_cont (C : SAS D L p) : Continuous fun φ : SAS D L p → ℂ ↦ (A⁻¹ *ᵥ φ) C := by
    simp only [Matrix.mulVec, dotProduct]
    induction (univ : Finset (SAS D L p)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert C' S' hC' ih' =>
      simp_rw [Finset.sum_insert hC']
      exact (continuous_const.mul (continuous_apply C')).add ih'
  have hquad_cont : Continuous fun φ : SAS D L p → ℂ ↦ (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re := by
    refine Complex.continuous_re.comp ?_
    simp only [dotProduct]
    induction (univ : Finset (SAS D L p)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert C S hC ih =>
      simp_rw [Finset.sum_insert hC]
      exact ((continuous_star.comp (continuous_apply C)).mul (hmv_cont C)).add ih
  have hcont_Φ : Continuous (Function.uncurry Φ) :=
    Real.continuous_exp.comp
      ((continuous_const.mul (hquad_cont.comp continuous_snd)).sub
        (continuous_const.mul hdot_cont))
  have hprod_int : Integrable (Function.uncurry Φ) (M.prod volume) := by
    have : SFinite (volume : Measure (SAS D L p → ℂ)) := inferInstance
    exact (hG_int.comp_snd M).mono' hcont_Φ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨θ, φ⟩ ↦ hΦ_bound θ φ)
  rw [hLHS, integral_integral_swap hprod_int]
  congr 2; refine integral_congr_ae (ae_of_all _ fun φ ↦ ?_)
  dsimp only
  have hcont_t : Continuous fun θ : Cell D L p → AddCircle (2 * Real.pi) ↦
      Real.exp (-2 * (star (v θ) ⬝ᵥ φ).re) :=
    Real.continuous_exp.comp (continuous_const.mul
      (hdot_cont.comp (continuous_id.prodMk continuous_const)))
  obtain ⟨θ₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_t.continuousOn
  have hint_t : Integrable (fun θ ↦ Real.exp (-2 * (star (v θ) ⬝ᵥ φ).re)) M :=
    integrableOn_univ.mp (hcont_t.continuousOn.integrableOn_compact isCompact_univ)
  have hle : Real.exp (-2 * (star (v θ₀) ⬝ᵥ φ).re) ≤
      ∫ θ, Real.exp (-2 * (star (v θ) ⬝ᵥ φ).re) ∂M := by
    calc Real.exp (-2 * (star (v θ₀) ⬝ᵥ φ).re)
        = ∫ _, Real.exp (-2 * (star (v θ₀) ⬝ᵥ φ).re) ∂M := by simp
      _ ≤ ∫ θ, Real.exp (-2 * (star (v θ) ⬝ᵥ φ).re) ∂M :=
          integral_mono (integrable_const _) hint_t fun θ ↦ hmin (Set.mem_univ θ)
  have hpos_int : 0 < ∫ θ : Cell D L p → AddCircle (2 * Real.pi),
      Real.exp (-2 * (star (v θ) ⬝ᵥ φ).re) ∂M :=
    lt_of_lt_of_le (Real.exp_pos _) hle
  rw [show (fun θ ↦ Φ θ φ) = fun θ ↦
      Real.exp (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re) *
        Real.exp (-2 * (star (v θ) ⬝ᵥ φ).re) from funext fun θ ↦ by
    dsimp only [Φ]; rw [← Real.exp_add]; congr 1; ring,
    integral_const_mul, u1DualPotential_def, sub_neg_eq_add, Real.exp_add,
    Real.exp_log hpos_int]

end U1HubbardStratonovich

section AppendixDAndDualityWeb

/-- Matrix representation of the gauged surface operator $\hat{H}_M$ on $\Gamma_q$
(Appendix D, eq. (161)). -/
def gaugedSurfaceOperatorMatrix (D L q : ℕ) [NeZero L]
    (M : HypercubicCell D L (q + 1) → Circle) :
    Matrix (SelfAvoidingSurface D L q) (SelfAvoidingSurface D L q) ℂ := fun C C' ↦
  ((2 * (D - q) * chainWeight C.1 : ℕ) : ℂ)⁻¹ *
    ∑ P : OrientedPlaquette D L q,
      if SharesLink C.1 P ∧ C'.1 = C.1 + P.toChain then
        ((openWilsonSurface M (orientedPlaquetteCellChain P) : Circle) : ℂ)
      else 0

lemma gaugedSurfaceOperatorMatrix_apply (D L q : ℕ) [NeZero L]
    (M : HypercubicCell D L (q + 1) → Circle) (C C' : SelfAvoidingSurface D L q) :
    gaugedSurfaceOperatorMatrix D L q M C C' = ((2 * (D - q) * chainWeight C.1 : ℕ) : ℂ)⁻¹ *
      ∑ P : OrientedPlaquette D L q,
        if SharesLink C.1 P ∧ C'.1 = C.1 + P.toChain then
          ((openWilsonSurface M (orientedPlaquetteCellChain P) : Circle) : ℂ)
        else 0 := by rfl

/-- Action of `gaugedSurfaceOperatorMatrix` agrees with `gaugedSurfaceOperator`. -/
theorem gaugedSurfaceOperatorMatrix_mulVec (D L q : ℕ) [NeZero L]
    (M : HypercubicCell D L (q + 1) → Circle) (ψ : SelfAvoidingSurface D L q → ℂ)
    (C : SelfAvoidingSurface D L q) :
    (gaugedSurfaceOperatorMatrix D L q M *ᵥ ψ) C = gaugedSurfaceOperator D L q M ψ C := by
  rw [Matrix.mulVec, gaugedSurfaceOperator_apply, dotProduct]
  simp_rw [gaugedSurfaceOperatorMatrix_apply, mul_assoc, ← Finset.mul_sum, sum_mul]
  congr 1; rw [sum_comm]; refine sum_congr rfl fun P _ ↦ ?_
  by_cases hsh : SharesLink C.1 P <;> by_cases hsa : IsSelfAvoidingSurface (C.1 + P.toChain)
  · simp only [hsh, hsa, ↓reduceIte, ↓reduceDIte, gaugedPlaquetteTrans_apply]
    rw [sum_eq_single ⟨C.1 + P.toChain, hsa⟩ (fun C' _ hne ↦ by
      simp [show C'.1 ≠ C.1 + P.toChain from fun h ↦ hne (Subtype.ext h)])
      (fun h ↦ absurd (mem_univ _) h)]
    simp
  · simp only [hsh, hsa, ↓reduceIte, ↓reduceDIte, gaugedPlaquetteTrans_apply]
    exact sum_eq_zero fun C' _ ↦ by
      simp [show C'.1 ≠ C.1 + P.toChain from fun h ↦ hsa (h ▸ C'.2)]
  all_goals simp [hsh]

/-- Hermitian part $\frac{1}{2}(\hat{H}_M + \hat{H}_M^\dagger)$ of the gauged surface
operator. -/
def gaugedSurfaceSymMatrix (D L q : ℕ) [NeZero L]
    (M : HypercubicCell D L (q + 1) → Circle) :
    Matrix (SelfAvoidingSurface D L q) (SelfAvoidingSurface D L q) ℂ :=
  (1 / 2 : ℂ) • (gaugedSurfaceOperatorMatrix D L q M + (gaugedSurfaceOperatorMatrix D L q M)ᴴ)

lemma gaugedSurfaceSymMatrix_def (D L q : ℕ) [NeZero L]
    (M : HypercubicCell D L (q + 1) → Circle) :
    gaugedSurfaceSymMatrix D L q M = (1 / 2 : ℂ) •
      (gaugedSurfaceOperatorMatrix D L q M + (gaugedSurfaceOperatorMatrix D L q M)ᴴ) := by rfl

/-- `gaugedSurfaceSymMatrix` is strictly Hermitian on $\Gamma_q$. -/
theorem isHermitian_gaugedSurfaceSymMatrix (D L q : ℕ) [NeZero L]
    (M : HypercubicCell D L (q + 1) → Circle) :
    (gaugedSurfaceSymMatrix D L q M).IsHermitian := by
  rw [gaugedSurfaceSymMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  simp

/-- Quadratic representation of the gauged Wilson action via `gaugedSurfaceSymMatrix`
(Appendix D, eq. (161)). -/
theorem gaugedWilsonAction_eq_surfaceSymQuadratic {D L q : ℕ} [NeZero L]
    {w : SelfAvoidingSurface D L q → ℂ} (hw : IsNormalizedWeight D L q w)
    (M : HypercubicCell D L (q + 1) → Circle) (U : HypercubicCell D L q → Circle) :
    let v : SelfAvoidingSurface D L q → ℂ :=
      fun C ↦ star (w C) * ((wilsonSurface U C.1 : Circle) : ℂ)
    star v ⬝ᵥ gaugedSurfaceSymMatrix D L q M *ᵥ v = ∑ c₁ : HypercubicCell D L (q + 1),
      (2 : ℂ) * (((M c₁ * wilsonSurface U (plaquette c₁) : Circle) : ℂ).re : ℂ) := by
  intro v
  have h2 := gaugedWilsonAction_eq_quadratic hw 2 M U
  have hquad : star v ⬝ᵥ gaugedSurfaceOperatorMatrix D L q M *ᵥ v =
      ∑ c₁ : Cell D L (q + 1),
        (2 : ℂ) * (((M c₁ * wilsonSurface U (plaquette c₁) : Circle) : ℂ).re : ℂ) := by
    have hmul : star v ⬝ᵥ gaugedSurfaceOperatorMatrix D L q M *ᵥ v =
        ∑ C : SAS D L q, w C * star ((wilsonSurface U C.1 : Circle) : ℂ) *
          gaugedSurfaceOperator D L q M v C := by
      rw [dotProduct]; refine sum_congr rfl fun C _ ↦ ?_
      rw [gaugedSurfaceOperatorMatrix_mulVec,
        show star v C = w C * star ((wilsonSurface U C.1 : Circle) : ℂ) by simp [v, mul_comm]]
    rw [hmul]
    have hlhs : (gaugedWilsonAction 2 M U : ℂ) =
        (2 : ℂ) * (Fintype.card (Cell D L (q + 1)) : ℂ) -
          ∑ c₁ : Cell D L (q + 1),
            (2 : ℂ) * (((M c₁ * wilsonSurface U (plaquette c₁) : Circle) : ℂ).re : ℂ) := by
      rw [gaugedWilsonAction_def, Complex.ofReal_mul, Complex.ofReal_sum]
      simp_rw [Complex.ofReal_sub, Complex.ofReal_one, sum_sub_distrib, sum_const, card_univ,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      rw [Complex.ofReal_ofNat]; ring
    have hrhs : (gaugedWilsonAction 2 M U : ℂ) =
        (2 : ℂ) * (Fintype.card (Cell D L (q + 1)) : ℂ) -
          ∑ C : SAS D L q, w C * star ((wilsonSurface U C.1 : Circle) : ℂ) *
            gaugedSurfaceOperator D L q M v C := by
      dsimp only [v]; rw [h2]; norm_num
    exact (sub_right_inj.mp (hlhs.symm.trans hrhs)).symm
  have hreal : star (star v ⬝ᵥ gaugedSurfaceOperatorMatrix D L q M *ᵥ v) =
      star v ⬝ᵥ gaugedSurfaceOperatorMatrix D L q M *ᵥ v := by
    rw [hquad, star_sum]; refine sum_congr rfl fun c₁ _ ↦ ?_
    simp
  have hconj : star v ⬝ᵥ (gaugedSurfaceOperatorMatrix D L q M)ᴴ *ᵥ v =
      star (star v ⬝ᵥ gaugedSurfaceOperatorMatrix D L q M *ᵥ v) := by
    symm; rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  rw [gaugedSurfaceSymMatrix_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, hconj, hreal, hquad, smul_eq_mul]; ring

private lemma sum_sum_norm_ite_le_card {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (huniq : ∀ b, ∀ a₁ a₂, R a₁ b → R a₂ b → a₁ = a₂) :
    ∑ a : α, ∑ b : β, (if R a b then (1 : ℝ) else 0) ≤ (Fintype.card β : ℝ) := by
  rw [sum_comm]; refine (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun b _ ↦ ?_).trans (by simp)
  by_cases hex : ∃ a : α, R a b
  · rcases hex with ⟨a₀, ha₀⟩
    rw [sum_eq_single a₀ (fun a _ hne ↦ ite_eq_right_iff.mpr
      fun h ↦ absurd (huniq b a a₀ h ha₀) hne) (fun h ↦ absurd (mem_univ _) h)]; simp [ha₀]
  · push Not at hex; rw [sum_eq_zero fun a _ ↦ by simp [hex a]]; norm_num

/-- Positive definiteness of `(k₀ : ℂ) • 1 + gaugedSurfaceSymMatrix D L q M` for
`k₀ > Fintype.card (OrientedPlaquette D L q)`. -/
theorem posDef_shiftAdd_gaugedSurfaceMatrix (D L q : ℕ) [NeZero L]
    (M : HypercubicCell D L (q + 1) → Circle) {k₀ : ℝ}
    (hk₀ : (Fintype.card (OrientedPlaquette D L q) : ℝ) < k₀) :
    ((k₀ : ℂ) • (1 : Matrix (SelfAvoidingSurface D L q) (SelfAvoidingSurface D L q) ℂ) +
      gaugedSurfaceSymMatrix D L q M).PosDef := by
  refine posDef_shiftAdd_of_isHermitian (isHermitian_gaugedSurfaceSymMatrix D L q M) fun C ↦ ?_
  have hc (C₀ : SAS D L q) : ‖((2 * (D - q) * chainWeight C₀.1 : ℕ) : ℂ)⁻¹‖ ≤ 1 := by
    by_cases h0 : 2 * (D - q) * chainWeight C₀.1 = 0
    · simp [h0]
    · rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by norm_cast; exact Nat.pos_of_ne_zero h0)
  let R1 (C' : SAS D L q) (P : OPlaq D L q) := SharesLink C.1 P ∧ C'.1 = C.1 + P.toChain
  let R2 (C' : SAS D L q) (P : OPlaq D L q) := SharesLink C'.1 P ∧ C.1 = C'.1 + P.toChain
  have hrow : ∑ C', ‖gaugedSurfaceOperatorMatrix D L q M C C'‖ ≤ Fintype.card (OPlaq D L q) :=
    (sum_le_sum fun C' _ ↦ by
      rw [gaugedSurfaceOperatorMatrix_apply, norm_mul]
      refine (mul_le_mul_of_nonneg_right (hc C) (norm_nonneg _)).trans ?_
      rw [one_mul]; refine (norm_sum_le _ _).trans (sum_le_sum fun P _ ↦ ?_)
      dsimp only [R1]; split_ifs <;> simp [Circle.norm_coe]).trans
      (sum_sum_norm_ite_le_card R1 fun P C₁ C₂ h1 h2 ↦ Subtype.ext (h1.2.trans h2.2.symm))
  have hcol : ∑ C', ‖(gaugedSurfaceOperatorMatrix D L q M)ᴴ C C'‖ ≤ Fintype.card (OPlaq D L q) :=
    (sum_le_sum fun C' _ ↦ by
      rw [Matrix.conjTranspose_apply, norm_star, gaugedSurfaceOperatorMatrix_apply, norm_mul]
      refine (mul_le_mul_of_nonneg_right (hc C') (norm_nonneg _)).trans ?_
      rw [one_mul]; refine (norm_sum_le _ _).trans (sum_le_sum fun P _ ↦ ?_)
      dsimp only [R2]; split_ifs <;> simp [Circle.norm_coe]).trans
      (sum_sum_norm_ite_le_card R2 fun P C₁ C₂ h1 h2 ↦
        Subtype.ext (add_right_cancel (h1.2.symm.trans h2.2)))
  calc ∑ C', ‖gaugedSurfaceSymMatrix D L q M C C'‖
      ≤ (1 / 2 : ℝ) * (∑ C', ‖gaugedSurfaceOperatorMatrix D L q M C C'‖ +
          ∑ C', ‖(gaugedSurfaceOperatorMatrix D L q M)ᴴ C C'‖) := by
        rw [← sum_add_distrib, Finset.mul_sum]; refine sum_le_sum fun C' _ ↦ ?_
        rw [gaugedSurfaceSymMatrix_def, Matrix.smul_apply, Matrix.add_apply, norm_smul,
          show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ < k₀ := by linarith

/-- Fixed-`M` finite-abelian gauged Hubbard–Stratonovich partition function identity
(Appendix D, eq. (162) integrand). -/
theorem finiteGaugedPartitionFun_eq_hsIntegral (D L q : ℕ) [NeZero L] (H : Type*)
    [AddCommGroup H] [Fintype H] (ψ : AddChar H Circle) (M : HypercubicCell D L (q + 1) → Circle)
    {β : ℝ} (hβ : 0 < β) {w : SelfAvoidingSurface D L q → ℂ} (hw : IsNormalizedWeight D L q w)
    {k₀ : ℝ} (hk₀ : (Fintype.card (OrientedPlaquette D L q) : ℝ) < k₀) :
    let A := (k₀ : ℂ) • (1 : Matrix (SelfAvoidingSurface D L q) (SelfAvoidingSurface D L q) ℂ) +
      gaugedSurfaceSymMatrix D L q M
    (Fintype.card H : ℝ)⁻¹ ^ Fintype.card (HypercubicCell D L q) *
        ∑ θ : HypercubicCell D L q → H, Real.exp (-gaugedWilsonAction β M fun c ↦ ψ (θ c)) =
      Real.exp (-β * (Fintype.card (HypercubicCell D L (q + 1)) : ℝ) -
          (β / 2) * k₀ * ∑ C : SelfAvoidingSurface D L q, ‖w C‖ ^ 2) *
        (((Real.pi * β / 2) ^ Fintype.card (SelfAvoidingSurface D L q) * A.det.re)⁻¹ *
          ∫ φ : SelfAvoidingSurface D L q → ℂ, Real.exp (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re -
            hsDualPotential D L q H ψ w φ)) := by
  intro A
  have hA : A.PosDef := posDef_shiftAdd_gaugedSurfaceMatrix D L q M hk₀
  let v (θ : Cell D L q → H) (C : SAS D L q) : ℂ :=
    star (w C) * ((wilsonSurface (fun c ↦ ψ (θ c)) C.1 : Circle) : ℂ)
  let c_shift : ℝ := -β * (Fintype.card (Cell D L (q + 1)) : ℝ) -
    (β / 2) * k₀ * ∑ C : SAS D L q, ‖w C‖ ^ 2
  have hact (θ : Cell D L q → H) :
      -gaugedWilsonAction β M (fun c ↦ ψ (θ c)) =
        c_shift + (β / 2) * (star (v θ) ⬝ᵥ A *ᵥ v θ).re := by
    have hre_quad : (star (v θ) ⬝ᵥ gaugedSurfaceSymMatrix D L q M *ᵥ v θ).re =
        ∑ c₁ : Cell D L (q + 1), (2 : ℝ) *
          ((M c₁ * wilsonSurface (fun c ↦ ψ (θ c)) (plaquette c₁) : Circle) : ℂ).re := by
      have hq := gaugedWilsonAction_eq_surfaceSymQuadratic hw M (fun c ↦ ψ (θ c))
      change (star (v θ) ⬝ᵥ gaugedSurfaceSymMatrix D L q M *ᵥ v θ) = _ at hq
      rw [hq, Complex.re_sum]; refine sum_congr rfl fun c₁ _ ↦ ?_; simp
    have hnorm_v : (star (v θ) ⬝ᵥ ((k₀ : ℂ) • (1 : Matrix _ _ ℂ)) *ᵥ v θ).re =
        k₀ * ∑ C : SAS D L q, ‖w C‖ ^ 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.re_ofReal_mul, dotProduct, Complex.re_sum]
      congr 1; refine sum_congr rfl fun C _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul',
        show ‖v θ C‖ = ‖w C‖ by simp [v, Circle.norm_coe], ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [show (star (v θ) ⬝ᵥ A *ᵥ v θ).re = _ from by
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, hnorm_v, hre_quad],
      gaugedWilsonAction_def]
    simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    dsimp only [c_shift]; ring
  have hsum : (∑ θ : Cell D L q → H, Real.exp (-gaugedWilsonAction β M fun c ↦ ψ (θ c))) =
      Real.exp c_shift * (((Real.pi * β / 2) ^ Fintype.card (SAS D L q) * A.det.re)⁻¹ *
        ∑ θ : Cell D L q → H, ∫ φ : SAS D L q → ℂ,
          Real.exp (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re - 2 * (star (v θ) ⬝ᵥ φ).re)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact sum_congr rfl fun θ _ ↦ by rw [hact θ, Real.exp_add, complexGaussian_hs_integral hA hβ _]
  rw [hsum, ← integral_finsetSum _ (fun θ _ ↦ integrable_complexGaussian_hs hA hβ (v θ)),
    mul_left_comm ((Fintype.card H : ℝ)⁻¹ ^ _)]
  congr 1; rw [mul_left_comm ((Fintype.card H : ℝ)⁻¹ ^ _)]; congr 1; rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun φ ↦ ?_); dsimp only
  have hpos_sum : 0 < (Fintype.card H : ℝ)⁻¹ ^ Fintype.card (Cell D L q) *
      ∑ θ : Cell D L q → H, Real.exp (-2 * (star (v θ) ⬝ᵥ φ).re) :=
    mul_pos (by positivity) (Finset.sum_pos (fun θ _ ↦ Real.exp_pos _) univ_nonempty)
  rw [hsDualPotential_def, sub_neg_eq_add, Real.exp_add, Real.exp_log hpos_sum,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact sum_congr rfl fun θ _ ↦ by
    rw [← mul_assoc, mul_comm (Real.exp (-(2 / β) * _)), mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Landau dual partition function $Z_{\mathrm{Landau}}^{(p)}(\beta)$ (equation (27)). -/
def hsPartitionFun (D L p : ℕ) [NeZero L] (G : Type*) [AddCommGroup G] [Fintype G]
    (χ : AddChar G Circle) (β : ℝ) (w : SelfAvoidingSurface D L p → ℂ) (k₀ : ℝ) : ℝ :=
  let A := (k₀ : ℂ) • (1 : Matrix (SelfAvoidingSurface D L p) (SelfAvoidingSurface D L p) ℂ) +
    surfaceSymMatrix D L p
  Real.exp (-β * (Fintype.card (HypercubicCell D L (p + 1)) : ℝ) -
      (β / 2) * k₀ * ∑ C : SelfAvoidingSurface D L p, ‖w C‖ ^ 2) *
    (((Real.pi * β / 2) ^ Fintype.card (SelfAvoidingSurface D L p) * A.det.re)⁻¹ *
      ∫ φ : SelfAvoidingSurface D L p → ℂ, Real.exp (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re -
        hsDualPotential D L p G χ w φ))

lemma hsPartitionFun_def (D L p : ℕ) [NeZero L] (G : Type*) [AddCommGroup G] [Fintype G]
    (χ : AddChar G Circle) (β : ℝ) (w : SelfAvoidingSurface D L p → ℂ) (k₀ : ℝ) :
    hsPartitionFun D L p G χ β w k₀ =
      Real.exp (-β * (Fintype.card (HypercubicCell D L (p + 1)) : ℝ) -
          (β / 2) * k₀ * ∑ C : SelfAvoidingSurface D L p, ‖w C‖ ^ 2) *
        ((((Real.pi * β / 2) ^ Fintype.card (SelfAvoidingSurface D L p) *
            ((k₀ : ℂ) • (1 : Matrix (SelfAvoidingSurface D L p) (SelfAvoidingSurface D L p) ℂ) +
              surfaceSymMatrix D L p).det.re)⁻¹) *
          ∫ φ : SelfAvoidingSurface D L p → ℂ, Real.exp (-(2 / β) * (star φ ⬝ᵥ
            ((k₀ : ℂ) • (1 : Matrix (SelfAvoidingSurface D L p) (SelfAvoidingSurface D L p) ℂ) +
              surfaceSymMatrix D L p)⁻¹ *ᵥ φ).re -
            hsDualPotential D L p G χ w φ)) := by rfl

/-- Gauged Landau dual partition function $Z_{\mathrm{Landau}/H}^{(q)}(\beta)$ (Appendix D,
equation (162)). -/
def gaugedHsPartitionFun (D L q : ℕ) [NeZero L] (H : Type*) [AddCommGroup H] [Fintype H]
    (ψ : AddChar H Circle) (β : ℝ) (w : SelfAvoidingSurface D L q → ℂ) (k₀ : ℝ) : ℝ :=
  Real.exp (-β * (Fintype.card (HypercubicCell D L (q + 1)) : ℝ) -
      (β / 2) * k₀ * ∑ C : SelfAvoidingSurface D L q, ‖w C‖ ^ 2) *
    ∑' U_hat : { U : HypercubicCell D L (q + 1) → H // cobdry U = 0 },
      let A := (k₀ : ℂ) • (1 : Matrix (SelfAvoidingSurface D L q) (SelfAvoidingSurface D L q) ℂ) +
        gaugedSurfaceSymMatrix D L q (fun d ↦ ψ (U_hat.1 d))
      (((Real.pi * β / 2) ^ Fintype.card (SelfAvoidingSurface D L q) * A.det.re)⁻¹ *
        ∫ φ : SelfAvoidingSurface D L q → ℂ, Real.exp (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re -
          hsDualPotential D L q H ψ w φ))

lemma gaugedHsPartitionFun_def (D L q : ℕ) [NeZero L] (H : Type*) [AddCommGroup H] [Fintype H]
    (ψ : AddChar H Circle) (β : ℝ) (w : SelfAvoidingSurface D L q → ℂ) (k₀ : ℝ) :
    gaugedHsPartitionFun D L q H ψ β w k₀ =
      Real.exp (-β * (Fintype.card (HypercubicCell D L (q + 1)) : ℝ) -
          (β / 2) * k₀ * ∑ C : SelfAvoidingSurface D L q, ‖w C‖ ^ 2) *
        ∑' U_hat : { U : HypercubicCell D L (q + 1) → H // cobdry U = 0 },
          let A := (k₀ : ℂ) •
            (1 : Matrix (SelfAvoidingSurface D L q) (SelfAvoidingSurface D L q) ℂ) +
            gaugedSurfaceSymMatrix D L q (fun d ↦ ψ (U_hat.1 d))
          (((Real.pi * β / 2) ^ Fintype.card (SelfAvoidingSurface D L q) * A.det.re)⁻¹ *
            ∫ φ : SelfAvoidingSurface D L q → ℂ, Real.exp (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re -
              hsDualPotential D L q H ψ w φ)) := by rfl

/-- Appendix D exact Hubbard–Stratonovich equivalence for the gauged dual theory
$Z_{/H}^{(q)}(\beta) = Z_{\mathrm{Landau}/H}^{(q)}(\beta)$ (equation (162)). -/
theorem gaugedDualPartitionFun_eq_hsIntegral (D L q : ℕ) [NeZero L] (H : Type*) [AddCommGroup H]
    [Fintype H] (ψ : AddChar H Circle) {β : ℝ} (hβ : 0 < β)
    {w : SelfAvoidingSurface D L q → ℂ} (hw : IsNormalizedWeight D L q w) {k₀ : ℝ}
    (hk₀ : (Fintype.card (OrientedPlaquette D L q) : ℝ) < k₀) :
    gaugedDualPartitionFun D L q H
        (fun _ a ↦ (Real.exp (-β * (1 - ((ψ a : Circle) : ℂ).re)) : ℂ)) =
      (gaugedHsPartitionFun D L q H ψ β w k₀ : ℂ) := by
  classical
  have hweight (M_hat : Cell D L q → H) (U_hat : Cell D L (q + 1) → H) :
      gaugedDualWeight (fun _ a ↦ (Real.exp (-β * (1 - ((ψ a : Circle) : ℂ).re)) : ℂ))
        M_hat U_hat = (Real.exp (-gaugedWilsonAction β (fun d ↦ ψ (U_hat d))
          (fun c ↦ ψ (M_hat c))) : ℂ) := by
    rw [gaugedDualWeight_def, gaugedWilsonAction_def, ← neg_mul, mul_sum, Real.exp_sum,
      Complex.ofReal_prod]
    refine prod_congr rfl fun d _ ↦ ?_
    have hact : ψ (U_hat d + cobdry M_hat d) =
        ψ (U_hat d) * wilsonSurface (fun c ↦ ψ (M_hat c)) (plaquette d) := by
      rw [ψ.map_add_eq_mul, wilsonSurface_addChar_plaquette]
    rw [hact]
  rw [gaugedDualPartitionFun_def, gaugedHsPartitionFun_def]
  simp_rw [tsum_fintype, hweight, ← Complex.ofReal_sum]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_
  rw [sum_comm]
  conv_lhs => rw [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine sum_congr rfl fun U_hat _ ↦ ?_
  exact finiteGaugedPartitionFun_eq_hsIntegral D L q H ψ _ hβ hw hk₀

/-- Pontryagin self-duality $\mathbb{Z}_N \simeq \widehat{\mathbb{Z}_N}$ for any `N ≠ 0`
(line 159). -/
theorem zmodN_pontryagin_selfDual (N : ℕ) [NeZero N] :
    Nonempty (ZMod N ≃+ AddChar (ZMod N) ℂ) := ⟨AddChar.zmodAddEquiv⟩

/-- Canonical nontrivial `ZMod 2 →+ Circle` character taking `0 ↦ 1`, `1 ↦ -1`. -/
def z2CircleChar : AddChar (ZMod 2) Circle :=
  AddChar.circleEquivComplex.symm (AddChar.zmodAddEquiv (1 : ZMod 2))

private lemma z2CircleChar_re_eq (a : ZMod 2) :
    1 - ((z2CircleChar a : Circle) : ℂ).re = z2Action a + 1 := by
  have hcoe : ((z2CircleChar a : Circle) : ℂ) = AddChar.zmodAddEquiv (1 : ZMod 2) a := by
    rw [z2CircleChar]
    exact congrArg (fun f : AddChar (ZMod 2) ℂ ↦ f a)
      (AddChar.circleEquivComplex.apply_symm_apply (AddChar.zmodAddEquiv (1 : ZMod 2)))
  rw [hcoe]
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases ha with rfl | rfl
  · rw [(AddChar.zmodAddEquiv (1 : ZMod 2)).map_zero_eq_one, z2Action_zero]; norm_num
  · have h1 : AddChar.zmodAddEquiv (1 : ZMod 2) 1 = -1 := by
      rw [AddChar.zmodAddEquiv_apply]
      change ((AddChar.zmod 2 (1 : ℤ) (1 : ℤ) : Circle) : ℂ) = -1
      rw [AddChar.zmod_intCast]; simp only [Int.cast_one, mul_one, Nat.cast_ofNat]
      rw [show (2 * Real.pi * (1 / 2) : ℝ) = Real.pi by ring, Circle.coe_exp,
        Complex.exp_pi_mul_I]
    change 1 - ((AddChar.zmodAddEquiv (1 : ZMod 2) 1 : ℂ)).re = z2Action (1 : ZMod 2) + 1
    rw [h1, z2Action_one]; norm_num

/-- Exact four-corner commuting Kramers–Wannier / Hubbard–Stratonovich duality web of Figure 1
for $G = \mathbb{Z}_2$ and `p + 2 ≤ D`. -/
theorem kw_hs_duality_web_z2 {D L p : ℕ} [NeZero L] (hp2 : p + 2 ≤ D) {β : ℝ} (hβ : 0 < β)
    {w : SelfAvoidingSurface D L p → ℂ} (hw : IsNormalizedWeight D L p w)
    {w_hat : SelfAvoidingSurface D L (D - p - 2) → ℂ}
    (hw_hat : IsNormalizedWeight D L (D - p - 2) w_hat) {k₀ k₀_hat : ℝ}
    (hk₀ : (Fintype.card (OrientedPlaquette D L p) : ℝ) < k₀)
    (hk₀_hat : (Fintype.card (OrientedPlaquette D L (D - p - 2)) : ℝ) < k₀_hat) :
    let q := D - p - 2
    let β_hat := z2DualCoupling β
    let n_p := Fintype.card (HypercubicCell D L (p + 1))
    let Z_ising := finitePartitionFun D L p (ZMod 2) β z2Action
    let Z_ising_dual := gaugedDualPartitionFun D L q (ZMod 2)
      (fun _ a ↦ (Real.exp (-β_hat * z2Action a) : ℂ))
    let Z_landau := hsPartitionFun D L p (ZMod 2) z2CircleChar β w k₀
    let Z_landau_dual := gaugedHsPartitionFun D L q (ZMod 2) z2CircleChar β_hat w_hat k₀_hat
    -- Vertical 1 (HS): Z_Ising^(p)(β) = e^{β |C_{p+1}|} Z_Landau^(p)(β)
    Z_ising = Real.exp (β * (n_p : ℝ)) * Z_landau ∧
    -- Horizontal 1 (KW): Z_Ising^(p)(β) = (sinh(2β)/2)^{|C_{p+1}|/2} Z_{Ising/Z_2}^(q)(β_hat)
    (Z_ising : ℂ) = ((Real.sqrt (Real.sinh (2 * β) / 2)) ^ n_p : ℂ) * Z_ising_dual ∧
    -- Vertical 2 (gauged HS): Z_{Ising/Z_2}^(q)(β_hat) = e^{β_hat |C_{q+1}|} Z_{Landau/Z_2}
    Z_ising_dual = ((Real.exp (β_hat * (Fintype.card (HypercubicCell D L (q + 1)) : ℝ)) *
      Z_landau_dual : ℝ) : ℂ) ∧
    -- Horizontal 2 (Landau KW): exact commuting bridge Z_Landau^(p) ↔ Z_{Landau/Z_2}^(q)
    Real.exp (β * (n_p : ℝ)) * Z_landau =
      (Real.sqrt (Real.sinh (2 * β) / 2)) ^ n_p *
        Real.exp (β_hat * (Fintype.card (HypercubicCell D L (q + 1)) : ℝ)) * Z_landau_dual := by
  intro q β_hat n_p Z_ising Z_ising_dual Z_landau Z_landau_dual
  have hβ_hat : 0 < β_hat := z2DualCoupling_pos hβ
  have hv1 : Z_ising = Real.exp (β * (n_p : ℝ)) * Z_landau := by
    have hsum : ∀ θ : Cell D L p → ZMod 2,
        Real.exp (-finiteGaugeAction β z2Action θ) = Real.exp (β * (n_p : ℝ)) *
          Real.exp (-finiteGaugeAction β (fun a ↦ 1 - ((z2CircleChar a : Circle) : ℂ).re) θ) := by
      intro θ; rw [← Real.exp_add]; congr 1
      simp only [finiteGaugeAction_def, z2CircleChar_re_eq, sum_add_distrib, sum_const,
        card_univ, nsmul_eq_mul, mul_one]; dsimp only [n_p]; ring
    have hZ : Z_ising = Real.exp (β * (n_p : ℝ)) *
        finitePartitionFun D L p (ZMod 2) β
          (fun a ↦ 1 - ((z2CircleChar a : Circle) : ℂ).re) := by
      dsimp only [Z_ising]
      rw [finitePartitionFun_def, finitePartitionFun_def]
      simp_rw [hsum, ← Finset.mul_sum]; ring
    rw [hZ, finitePartitionFun_eq_hsIntegral D L p (ZMod 2) z2CircleChar hβ hw hk₀]
    dsimp only [Z_landau, hsPartitionFun]
  have hh1 : (Z_ising : ℂ) = ((Real.sqrt (Real.sinh (2 * β) / 2)) ^ n_p : ℂ) * Z_ising_dual :=
    z2_kw_duality hp2 hβ
  have hv2 : Z_ising_dual =
      ((Real.exp (β_hat * (Fintype.card (HypercubicCell D L (q + 1)) : ℝ)) *
        Z_landau_dual : ℝ) : ℂ) := by
    have hrew : (fun (_ : Cell D L (q + 1)) a ↦ (Real.exp (-β_hat * z2Action a) : ℂ)) =
        fun _ a ↦ ((Real.exp β_hat : ℂ) *
          (Real.exp (-β_hat * (1 - ((z2CircleChar a : Circle) : ℂ).re)) : ℂ)) := by
      ext _ a; rw [z2CircleChar_re_eq, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    have hdual_fac : Z_ising_dual =
        ((Real.exp (β_hat * (Fintype.card (HypercubicCell D L (q + 1)) : ℝ)) : ℝ) : ℂ) *
          gaugedDualPartitionFun D L q (ZMod 2)
            (fun _ a ↦ (Real.exp (-β_hat * (1 - ((z2CircleChar a : Circle) : ℂ).re)) : ℂ)) := by
      dsimp only [Z_ising_dual]; rw [hrew]
      rw [gaugedDualPartitionFun_eq_sum_flat, gaugedDualPartitionFun_eq_sum_flat]
      simp_rw [prod_mul_distrib, prod_const, card_univ, ← Complex.ofReal_pow, ← Real.exp_nat_mul,
        ← tsum_mul_left, mul_comm (Fintype.card (Cell D L (q + 1)) : ℝ) β_hat]
    rw [hdual_fac, gaugedDualPartitionFun_eq_hsIntegral D L q (ZMod 2) z2CircleChar hβ_hat hw_hat
      hk₀_hat, ← Complex.ofReal_mul]
  have hh2 : Real.exp (β * (n_p : ℝ)) * Z_landau =
      (Real.sqrt (Real.sinh (2 * β) / 2)) ^ n_p *
        Real.exp (β_hat * (Fintype.card (HypercubicCell D L (q + 1)) : ℝ)) * Z_landau_dual := by
    have hℂ : (Z_ising : ℂ) = (((Real.sqrt (Real.sinh (2 * β) / 2)) ^ n_p *
        (Real.exp (β_hat * (Fintype.card (HypercubicCell D L (q + 1)) : ℝ)) *
          Z_landau_dual) : ℝ) : ℂ) := by
      rw [hh1, hv2]; push_cast; ring
    have hℝ := Complex.ofReal_injective hℂ
    rw [hv1] at hℝ; linarith
  exact ⟨hv1, hh1, hv2, hh2⟩

end AppendixDAndDualityWeb

section RemainingPaperDerivations

/-- Exponential-volume weighted surface factor
$w[C_p] = b \exp(-\frac{\alpha}{2} a^p |C_p|) W_\chi[C_p]$ (Section 3.1, equation (20)). -/
def expVolumeWeight {D L p : ℕ} [NeZero L] (b α a : ℝ) (χ : HypercubicCell D L p → Circle)
    (C : SelfAvoidingSurface D L p) : ℂ :=
  (b : ℂ) * (Real.exp (-(α / 2) * (a ^ p * (chainWeight C.1 : ℝ))) : ℂ) *
    ((wilsonSurface χ C.1 : Circle) : ℂ)

lemma expVolumeWeight_def {D L p : ℕ} [NeZero L] (b α a : ℝ)
    (χ : HypercubicCell D L p → Circle) (C : SelfAvoidingSurface D L p) :
    expVolumeWeight b α a χ C =
      (b : ℂ) * (Real.exp (-(α / 2) * (a ^ p * (chainWeight C.1 : ℝ))) : ℂ) *
        ((wilsonSurface χ C.1 : Circle) : ℂ) := by rfl

/-- When $\chi$ is locally flat (`IsFlatCochain χ`), phases cancel identically in
`w[C_p] * star (w[C_p + P_p])` (equation (23a)). -/
theorem expVolumeWeight_plaquette_mul_star {D L p : ℕ} [NeZero L] (b α a : ℝ)
    {χ : HypercubicCell D L p → Circle} (hχ : IsFlatCochain χ)
    (C : SelfAvoidingSurface D L p) (P : OrientedPlaquette D L p)
    (hsum : IsSelfAvoidingSurface (C.1 + P.toChain)) :
    expVolumeWeight b α a χ C * star (expVolumeWeight b α a χ ⟨C.1 + P.toChain, hsum⟩) =
      ((b ^ 2 * Real.exp (-(α / 2) * (a ^ p * (chainWeight C.1 : ℝ) +
          a ^ p * (chainWeight (C.1 + P.toChain) : ℝ))) : ℝ) : ℂ) := by
  have hflat : wilsonSurface χ P.toChain = 1 := by
    rcases P with ⟨c₁, s⟩
    have hc := (isFlatCochain_iff χ).mp hχ c₁
    cases s <;> simp [OrientedPlaquette.toChain_false, OrientedPlaquette.toChain_true, hc]
  have hw := wilsonSurface_surfaceSum_circle χ C.1 P
  rw [hflat, Circle.coe_one] at hw
  simp only [expVolumeWeight_def, star_mul, Complex.star_def, Complex.conj_ofReal]
  calc (b : ℂ) * (Real.exp (-(α / 2) * (a ^ p * (chainWeight C.1 : ℝ))) : ℂ) *
        ((wilsonSurface χ C.1 : Circle) : ℂ) *
        ((starRingEnd ℂ) ((wilsonSurface χ (C.1 + P.toChain) : Circle) : ℂ) *
          ((Real.exp (-(α / 2) * (a ^ p * (chainWeight (C.1 + P.toChain) : ℝ))) : ℂ) *
            (b : ℂ)))
      = ((b : ℂ) ^ 2 * (Real.exp (-(α / 2) * (a ^ p * (chainWeight C.1 : ℝ))) : ℂ) *
          (Real.exp (-(α / 2) * (a ^ p * (chainWeight (C.1 + P.toChain) : ℝ))) : ℂ)) *
          (((wilsonSurface χ C.1 : Circle) : ℂ) *
            (starRingEnd ℂ) ((wilsonSurface χ (C.1 + P.toChain) : Circle) : ℂ)) := by ring
    _ = _ := by
          have hw' := congrArg star hw
          rw [star_mul, star_star, star_one, mul_comm] at hw'
          change _ * (((wilsonSurface χ C.1 : Circle) : ℂ) *
            star ((wilsonSurface χ (C.1 + P.toChain) : Circle) : ℂ)) = _
          rw [hw', mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            mul_assoc (b ^ 2), ← Real.exp_add]
          congr 2; ring

/-- After absorbing the volume exponential factor ($\alpha = 0$), cubic delta-coupled weights
reduce identically to `b^3` (Section 3.1, equations (34)–(35)). -/
theorem expVolumeWeight_cubic_invariant {D L p : ℕ} [NeZero L] (b : ℝ)
    (χ : HypercubicCell D L p → Circle) (C₁ C₂ C₃ : SelfAvoidingSurface D L p)
    (h123 : C₁.1 = C₂.1 + C₃.1) :
    star (expVolumeWeight b 0 0 χ C₁) * expVolumeWeight b 0 0 χ C₂ *
        expVolumeWeight b 0 0 χ C₃ = ((b ^ 3 : ℝ) : ℂ) := by
  simp only [expVolumeWeight_def, neg_zero, zero_div, zero_mul, Real.exp_zero, Complex.ofReal_one,
    mul_one, h123, wilsonSurface_add, Circle.coe_mul, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  have hunit (z : Circle) : ((z : ℂ) * (starRingEnd ℂ) (z : ℂ)) = 1 := by
    rw [Complex.mul_conj', Circle.norm_coe]; norm_num
  calc (starRingEnd ℂ) ((wilsonSurface χ C₃.1 : Circle) : ℂ) *
        (starRingEnd ℂ) ((wilsonSurface χ C₂.1 : Circle) : ℂ) * (b : ℂ) *
        ((b : ℂ) * ((wilsonSurface χ C₂.1 : Circle) : ℂ)) *
        ((b : ℂ) * ((wilsonSurface χ C₃.1 : Circle) : ℂ))
      = (b : ℂ) ^ 3 * (((wilsonSurface χ C₂.1 : Circle) : ℂ) *
          (starRingEnd ℂ) ((wilsonSurface χ C₂.1 : Circle) : ℂ)) *
          (((wilsonSurface χ C₃.1 : Circle) : ℂ) *
            (starRingEnd ℂ) ((wilsonSurface χ C₃.1 : Circle) : ℂ)) := by ring
    _ = ((b ^ 3 : ℝ) : ℂ) := by rw [hunit, hunit]; push_cast; ring

/-- Positive-side $(p+1)$-coface of a $p$-link `c₀` in transverse direction `μ ∉ c₀.dirs`. -/
def transverseCofacePos {D L p : ℕ} (c₀ : HypercubicCell D L p) (μ : Fin D)
    (hμ : μ ∉ c₀.dirs) : HypercubicCell D L (p + 1) :=
  ⟨c₀.pos, insert μ c₀.dirs, by rw [card_insert_of_notMem hμ, c₀.card_eq]⟩

lemma transverseCofacePos_def {D L p : ℕ} (c₀ : HypercubicCell D L p) (μ : Fin D)
    (hμ : μ ∉ c₀.dirs) :
    transverseCofacePos c₀ μ hμ =
      ⟨c₀.pos, insert μ c₀.dirs, by rw [card_insert_of_notMem hμ, c₀.card_eq]⟩ := by rfl

/-- Negative-side $(p+1)$-coface of a $p$-link `c₀` in transverse direction `μ ∉ c₀.dirs`. -/
def transverseCofaceNeg {D L p : ℕ} (c₀ : HypercubicCell D L p) (μ : Fin D)
    (hμ : μ ∉ c₀.dirs) : HypercubicCell D L (p + 1) :=
  ⟨c₀.pos - unitVec D L μ, insert μ c₀.dirs, by rw [card_insert_of_notMem hμ, c₀.card_eq]⟩

lemma transverseCofaceNeg_def {D L p : ℕ} (c₀ : HypercubicCell D L p) (μ : Fin D)
    (hμ : μ ∉ c₀.dirs) :
    transverseCofaceNeg c₀ μ hμ =
      ⟨c₀.pos - unitVec D L μ, insert μ c₀.dirs, by rw [card_insert_of_notMem hμ, c₀.card_eq]⟩ :=
  by rfl

/-- Oriented positive-side transverse neighbor plaquette at `(C, c₀, μ)` canceling `C.1 c₀`. -/
def transversePairPos {D L p : ℕ} [NeZero L] (C : SelfAvoidingSurface D L p)
    (c₀ : HypercubicCell D L p) (μ : Fin D) (hμ : μ ∉ c₀.dirs) : OrientedPlaquette D L p :=
  (transverseCofacePos c₀ μ hμ, decide (C.1 c₀ = inc (transverseCofacePos c₀ μ hμ) c₀))

lemma transversePairPos_def {D L p : ℕ} [NeZero L] (C : SelfAvoidingSurface D L p)
    (c₀ : HypercubicCell D L p) (μ : Fin D) (hμ : μ ∉ c₀.dirs) :
    transversePairPos C c₀ μ hμ =
      (transverseCofacePos c₀ μ hμ, decide (C.1 c₀ = inc (transverseCofacePos c₀ μ hμ) c₀)) := by
  rfl

/-- Oriented negative-side transverse neighbor plaquette at `(C, c₀, μ)` canceling `C.1 c₀`. -/
def transversePairNeg {D L p : ℕ} [NeZero L] (C : SelfAvoidingSurface D L p)
    (c₀ : HypercubicCell D L p) (μ : Fin D) (hμ : μ ∉ c₀.dirs) : OrientedPlaquette D L p :=
  (transverseCofaceNeg c₀ μ hμ, !decide (C.1 c₀ = inc (transverseCofacePos c₀ μ hμ) c₀))

lemma transversePairNeg_def {D L p : ℕ} [NeZero L] (C : SelfAvoidingSurface D L p)
    (c₀ : HypercubicCell D L p) (μ : Fin D) (hμ : μ ∉ c₀.dirs) :
    transversePairNeg C c₀ μ hμ =
      (transverseCofaceNeg c₀ μ hμ, !decide (C.1 c₀ = inc (transverseCofacePos c₀ μ hμ) c₀)) := by
  rfl

private lemma inc_transverseCofacePos {D L p : ℕ} (hL : 2 ≤ L) (c₀ : HypercubicCell D L p)
    (μ : Fin D) (hμ : μ ∉ c₀.dirs) :
    inc (transverseCofacePos c₀ μ hμ) c₀ = (-1 : ℤ) ^ dirRank (insert μ c₀.dirs) μ := by
  rw [inc_eq_of_mem_erase _ _ (mem_insert_self μ c₀.dirs) (erase_insert hμ).symm,
    transverseCofacePos_def]
  dsimp only
  have hne : c₀.pos ≠ c₀.pos + unitVec D L μ := (add_unitVec_ne_self hL c₀.pos μ).symm
  simp only [↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), sub_zero, mul_one]

private lemma inc_transverseCofaceNeg {D L p : ℕ} (hL : 2 ≤ L) (c₀ : HypercubicCell D L p)
    (μ : Fin D) (hμ : μ ∉ c₀.dirs) :
    inc (transverseCofaceNeg c₀ μ hμ) c₀ = -inc (transverseCofacePos c₀ μ hμ) c₀ := by
  rw [inc_transverseCofacePos hL c₀ μ hμ,
    inc_eq_of_mem_erase _ _ (mem_insert_self μ c₀.dirs) (erase_insert hμ).symm,
    transverseCofaceNeg_def]
  dsimp only
  have hne : c₀.pos ≠ c₀.pos - unitVec D L μ := (sub_unitVec_ne_self hL c₀.pos μ).symm
  have hadd : c₀.pos = c₀.pos - unitVec D L μ + unitVec D L μ := (sub_add_cancel _ _).symm
  simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ← hadd, ↓reduceIte, zero_sub,
    mul_neg, mul_one]

private lemma transversePair_toChain_cancel {D L p : ℕ} [NeZero L] (hL : 2 ≤ L)
    (C : SelfAvoidingSurface D L p) (c₀ : HypercubicCell D L p) (hc₀ : C.1 c₀ ≠ 0)
    (μ : Fin D) (hμ : μ ∉ c₀.dirs) :
    (transversePairPos C c₀ μ hμ).toChain c₀ = -C.1 c₀ ∧
      (transversePairNeg C c₀ μ hμ).toChain c₀ = -C.1 c₀ := by
  have hc : C.1 c₀ = -1 ∨ C.1 c₀ = 1 := by
    rcases C.2.unit c₀ with h | h | h
    · left; exact h
    · exact absurd h hc₀
    · right; exact h
  have hi : inc (transverseCofacePos c₀ μ hμ) c₀ = -1 ∨
      inc (transverseCofacePos c₀ μ hμ) c₀ = 1 := by
    rw [inc_transverseCofacePos hL c₀ μ hμ]
    rcases Nat.even_or_odd (dirRank (insert μ c₀.dirs) μ) with hev | hod
    · right; exact hev.neg_one_pow
    · left; exact hod.neg_one_pow
  have hneg := inc_transverseCofaceNeg hL c₀ μ hμ
  by_cases heq : C.1 c₀ = inc (transverseCofacePos c₀ μ hμ) c₀
  · have hb : decide (C.1 c₀ = inc (transverseCofacePos c₀ μ hμ) c₀) = true :=
      decide_eq_true_eq.mpr heq
    rw [transversePairPos_def, transversePairNeg_def, hb, Bool.not_true,
      OrientedPlaquette.toChain_true, OrientedPlaquette.toChain_false, Pi.neg_apply,
      plaquette_apply, plaquette_apply, hneg, ← heq]
    exact ⟨rfl, rfl⟩
  · have hb : decide (C.1 c₀ = inc (transverseCofacePos c₀ μ hμ) c₀) = false :=
      decide_eq_false_iff_not.mpr heq
    have hopp : C.1 c₀ = -inc (transverseCofacePos c₀ μ hμ) c₀ := by omega
    rw [transversePairPos_def, transversePairNeg_def, hb, Bool.not_false,
      OrientedPlaquette.toChain_false, OrientedPlaquette.toChain_true, Pi.neg_apply,
      plaquette_apply, plaquette_apply, hneg]
    exact ⟨by omega, by omega⟩

/-- The reversed orientations of `(transversePairPos, transversePairNeg)` double `C.1 c₀` to `±2`
and therefore fall outside `SelfAvoidingSurface` (`plaquetteTrans = 0`). -/
theorem transversePlaquettePair_rev_vanish {D L p : ℕ} [NeZero L] (hL : 2 ≤ L)
    (φ : SelfAvoidingSurface D L p → ℂ) (C : SelfAvoidingSurface D L p)
    (c₀ : HypercubicCell D L p) (hc₀ : C.1 c₀ ≠ 0) (μ : Fin D) (hμ : μ ∉ c₀.dirs) :
    plaquetteTrans (transversePairPos C c₀ μ hμ).rev φ C = 0 ∧
      plaquetteTrans (transversePairNeg C c₀ μ hμ).rev φ C = 0 := by
  obtain ⟨hp, hn⟩ := transversePair_toChain_cancel hL C c₀ hc₀ μ hμ
  have hnot : ∀ Q : OrientedPlaquette D L p, Q.toChain c₀ = -C.1 c₀ →
      ¬ IsSelfAvoidingSurface (C.1 + Q.rev.toChain) := by
    intro Q hq hsa
    have hval : (C.1 + Q.rev.toChain) c₀ = 2 * C.1 c₀ := by
      rw [Pi.add_apply, OrientedPlaquette.toChain_rev, Pi.neg_apply, hq]; ring
    rcases hsa.unit c₀ with h | h | h <;> rw [hval] at h
    · omega
    · exact hc₀ (by omega)
    · omega
  rw [plaquetteTrans_apply, plaquetteTrans_apply]
  exact ⟨dite_eq_right (hnot _ hp), dite_eq_right (hnot _ hn)⟩

/-- Exact opposite-side transverse-neighbor first-order sum at link `c₀ ∈ C` and direction
`μ ∉ c₀.dirs` (Section 3.2, `arXiv_ver1.tex:906-918`). -/
theorem transversePlaquettePair_linear_sum {D L p : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ψ : (HypercubicCell D L p → ℤ) →+ ℂ) (C : SelfAvoidingSurface D L p)
    (c₀ : HypercubicCell D L p) (hc₀ : C.1 c₀ ≠ 0) (μ : Fin D) (hμ : μ ∉ c₀.dirs)
    (h1 : IsSelfAvoidingSurface (C.1 + (transversePairPos C c₀ μ hμ).toChain))
    (h2 : IsSelfAvoidingSurface (C.1 + (transversePairNeg C c₀ μ hμ).toChain)) :
    SharesLink C.1 (transversePairPos C c₀ μ hμ) ∧
      SharesLink C.1 (transversePairNeg C c₀ μ hμ) ∧
      transverseCofacePos c₀ μ hμ ≠ transverseCofaceNeg c₀ μ hμ ∧
      (plaquetteTrans (transversePairPos C c₀ μ hμ) (fun C' ↦ ψ C'.1) C - ψ C.1) +
        (plaquetteTrans (transversePairNeg C c₀ μ hμ) (fun C' ↦ ψ C'.1) C - ψ C.1) =
        (if C.1 c₀ = inc (transverseCofacePos c₀ μ hμ) c₀ then (-1 : ℂ) else 1) *
          (ψ (plaquette (transverseCofacePos c₀ μ hμ)) -
            ψ (plaquette (transverseCofaceNeg c₀ μ hμ))) := by
  obtain ⟨hp, hn⟩ := transversePair_toChain_cancel hL C c₀ hc₀ μ hμ
  have hsh1 : SharesLink C.1 (transversePairPos C c₀ μ hμ) :=
    (sharesLink_iff _ _).mpr ⟨c₀, hc₀, by rw [hp]; exact neg_ne_zero.mpr hc₀⟩
  have hsh2 : SharesLink C.1 (transversePairNeg C c₀ μ hμ) :=
    (sharesLink_iff _ _).mpr ⟨c₀, hc₀, by rw [hn]; exact neg_ne_zero.mpr hc₀⟩
  have hne : transverseCofacePos c₀ μ hμ ≠ transverseCofaceNeg c₀ μ hμ := fun h ↦
    (sub_unitVec_ne_self hL c₀.pos μ).symm (congrArg HypercubicCell.pos h)
  refine ⟨hsh1, hsh2, hne, ?_⟩
  rw [plaquetteTrans_apply, dite_eq_left h1, plaquetteTrans_apply, dite_eq_left h2]
  dsimp only
  rw [map_add, map_add, add_sub_cancel_left, add_sub_cancel_left]
  split_ifs with heq
  · have hb : decide (C.1 c₀ = inc (transverseCofacePos c₀ μ hμ) c₀) = true :=
      decide_eq_true_eq.mpr heq
    rw [transversePairPos_def, transversePairNeg_def, hb, Bool.not_true,
      OrientedPlaquette.toChain_true, OrientedPlaquette.toChain_false, map_neg]; ring
  · have hb : decide (C.1 c₀ = inc (transverseCofacePos c₀ μ hμ) c₀) = false :=
      decide_eq_false_iff_not.mpr heq
    rw [transversePairPos_def, transversePairNeg_def, hb, Bool.not_false,
      OrientedPlaquette.toChain_false, OrientedPlaquette.toChain_true, map_neg]; ring

/-- Opposite-side transverse-neighbor first-order cancellation under local translation invariance
`ψ (plaquette c₁⁺) = ψ (plaquette c₁⁻)` (Section 3.2, `arXiv_ver1.tex:906-918`). -/
theorem transversePlaquettePair_linear_cancel {D L p : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ψ : (HypercubicCell D L p → ℤ) →+ ℂ) (C : SelfAvoidingSurface D L p)
    (c₀ : HypercubicCell D L p) (hc₀ : C.1 c₀ ≠ 0) (μ : Fin D) (hμ : μ ∉ c₀.dirs)
    (h1 : IsSelfAvoidingSurface (C.1 + (transversePairPos C c₀ μ hμ).toChain))
    (h2 : IsSelfAvoidingSurface (C.1 + (transversePairNeg C c₀ μ hμ).toChain))
    (hψ : ψ (plaquette (transverseCofacePos c₀ μ hμ)) =
      ψ (plaquette (transverseCofaceNeg c₀ μ hμ))) :
    SharesLink C.1 (transversePairPos C c₀ μ hμ) ∧
      SharesLink C.1 (transversePairNeg C c₀ μ hμ) ∧
      transverseCofacePos c₀ μ hμ ≠ transverseCofaceNeg c₀ μ hμ ∧
      (plaquetteTrans (transversePairPos C c₀ μ hμ) (fun C' ↦ ψ C'.1) C - ψ C.1) +
        (plaquetteTrans (transversePairNeg C c₀ μ hμ) (fun C' ↦ ψ C'.1) C - ψ C.1) = 0 := by
  obtain ⟨hsh1, hsh2, hne, hsum⟩ :=
    transversePlaquettePair_linear_sum hL ψ C c₀ hc₀ μ hμ h1 h2
  refine ⟨hsh1, hsh2, hne, ?_⟩
  rw [hsum, hψ, sub_self, mul_zero]

section NonVacuityWitness

private def cell2D (x y : ZMod 4) (μ : Fin 2) : HypercubicCell 2 4 1 :=
  ⟨![x, y], {μ}, card_singleton μ⟩

private def plaq2D (a b : ZMod 4) : HypercubicCell 2 4 2 :=
  ⟨![a, b], univ, by decide⟩

private def modelPlaq2D (a b x y : ZMod 4) (μ : Fin 2) : ℤ :=
  if μ = 0 then
    (if x = a ∧ y = b then -1 else 0) + (if x = a ∧ y = b + 1 then 1 else 0)
  else
    (if x = a ∧ y = b then 1 else 0) - (if x = a + 1 ∧ y = b then 1 else 0)

private lemma plaquette_cell2D_eq (a b x y : ZMod 4) (μ : Fin 2) :
    plaquette (plaq2D a b) (cell2D x y μ) = modelPlaq2D a b x y μ := by
  rw [plaquette_apply, inc_def]
  change ∑ ν ∈ univ, _ = _
  rw [Fin.sum_univ_two]
  have he0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hr1 : dirRank (univ : Finset (Fin 2)) 1 = 1 := by rw [dirRank_def]; decide
  have hr0 : dirRank (univ : Finset (Fin 2)) 0 = 0 := by rw [dirRank_def]; decide
  have hv0 : ![a, b] + unitVec 2 4 0 = ![a + 1, b] := by
    ext i; fin_cases i
    · change a + unitVec 2 4 0 0 = a + 1; rw [unitVec_self]
    · change b + unitVec 2 4 0 1 = b; rw [unitVec_ne 2 4 (by decide), add_zero]
  have hv1 : ![a, b] + unitVec 2 4 1 = ![a, b + 1] := by
    ext i; fin_cases i
    · change a + unitVec 2 4 1 0 = a; rw [unitVec_ne 2 4 (by decide), add_zero]
    · change b + unitVec 2 4 1 1 = b + 1; rw [unitVec_self]
  have hp0 : (cell2D x y μ).pos = ![a, b] ↔ x = a ∧ y = b := by
    rw [funext_iff, Fin.forall_fin_two]; rfl
  have hp1 : (cell2D x y μ).pos = ![a, b] + unitVec 2 4 0 ↔ x = a + 1 ∧ y = b := by
    change ![x, y] = ![a, b] + unitVec 2 4 0 ↔ _; rw [hv0, funext_iff, Fin.forall_fin_two]; rfl
  have hp2 : (cell2D x y μ).pos = ![a, b] + unitVec 2 4 1 ↔ x = a ∧ y = b + 1 := by
    change ![x, y] = ![a, b] + unitVec 2 4 1 ↔ _; rw [hv1, funext_iff, Fin.forall_fin_two]; rfl
  have hμ_cases : μ = 0 ∨ μ = 1 := by fin_cases μ <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hμ_cases with rfl | rfl
  · have hd1 : (cell2D x y 0).dirs = ({0} : Finset (Fin 2)) := rfl
    have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
    dsimp only [plaq2D, modelPlaq2D]
    simp only [he0, he1, hd1, h01, hr1, hp0, hp2, ↓reduceIte]; split_ifs <;> ring
  · have hd0 : (cell2D x y 1).dirs = ({1} : Finset (Fin 2)) := rfl
    have h10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
    dsimp only [plaq2D, modelPlaq2D]
    simp only [he0, he1, hd0, h10, hr0, hp0, hp1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    ring

private lemma cell2D_eta (c : HypercubicCell 2 4 1) :
    c = cell2D (c.pos 0) (c.pos 1) (if (0 : Fin 2) ∈ c.dirs then 0 else 1) := by
  have hpos : ![c.pos 0, c.pos 1] = c.pos := by ext i; fin_cases i <;> rfl
  have hdirs : ({if (0 : Fin 2) ∈ c.dirs then (0 : Fin 2) else 1} : Finset (Fin 2)) = c.dirs := by
    obtain ⟨a, ha⟩ := card_eq_one.mp c.card_eq
    rw [ha]; fin_cases a <;> decide
  exact HypercubicCell.ext hpos.symm hdirs.symm

private def cell2DEquiv : HypercubicCell 2 4 1 ≃ ZMod 4 × ZMod 4 × Fin 2 where
  toFun c := (c.pos 0, c.pos 1, if (0 : Fin 2) ∈ c.dirs then 0 else 1)
  invFun t := cell2D t.1 t.2.1 t.2.2
  left_inv c := (cell2D_eta c).symm
  right_inv t := by
    rcases t with ⟨x, y, μ⟩
    fin_cases μ
    · apply Prod.ext rfl (Prod.ext rfl ?_)
      change (if (0 : Fin 2) ∈ ({0} : Finset _) then 0 else 1) = 0; decide
    · apply Prod.ext rfl (Prod.ext rfl ?_)
      change (if (0 : Fin 2) ∈ ({1} : Finset _) then 0 else 1) = 1; decide

private lemma isNonBranching_2D_of_model (C : HypercubicCell 2 4 1 → ℤ)
    (m : ZMod 4 → ZMod 4 → Fin 2 → ℤ) (hm : ∀ x y μ, C (cell2D x y μ) = m x y μ)
    (hcard : ∀ vx vy : ZMod 4,
      (({(vx, vy, (0 : Fin 2)), (vx - 1, vy, 0), (vx, vy, 1), (vx, vy - 1, 1)} :
        Finset (ZMod 4 × ZMod 4 × Fin 2)).filter fun t ↦ m t.1 t.2.1 t.2.2 ≠ 0).card ≤ 2) :
    IsNonBranching C := by
  rw [isNonBranching_one_iff]
  intro e
  let vx : ZMod 4 := e.pos 0; let vy : ZMod 4 := e.pos 1
  have hep : e = ⟨![vx, vy], ∅, by decide⟩ :=
    HypercubicCell.ext (by ext i; fin_cases i <;> rfl) (card_eq_zero.mp e.card_eq)
  let cand : Finset (ZMod 4 × ZMod 4 × Fin 2) :=
    {(vx, vy, 0), (vx - 1, vy, 0), (vx, vy, 1), (vx, vy - 1, 1)}
  refine card_le_card_of_injOn (fun c ↦ cell2DEquiv c) (fun c hc ↦ ?_)
    (fun c₁ _ c₂ _ h ↦ cell2DEquiv.injective h) |>.trans (hcard vx vy)
  rw [mem_coe, mem_filter] at hc ⊢
  rcases hc with ⟨_, hcC, hci⟩
  have heq_m : m (cell2DEquiv c).1 (cell2DEquiv c).2.1 (cell2DEquiv c).2.2 ≠ 0 := by
    have hinv : cell2D (cell2DEquiv c).1 (cell2DEquiv c).2.1 (cell2DEquiv c).2.2 = c :=
      cell2DEquiv.left_inv c
    rwa [← hm, hinv]
  refine ⟨?_, heq_m⟩
  set x := c.pos 0; set y := c.pos 1
  set μ := if (0 : Fin 2) ∈ c.dirs then (0 : Fin 2) else 1
  have hinc : inc (cell2D x y μ) ⟨![vx, vy], ∅, by decide⟩ =
      (-1 : ℤ) ^ dirRank ({μ} : Finset (Fin 2)) μ *
        ((if ![vx, vy] = ![x, y] then (1 : ℤ) else 0) -
          if ![vx, vy] = ![x, y] + unitVec 2 4 μ then 1 else 0) :=
    inc_eq_of_mem_erase _ _ (mem_singleton_self μ) (erase_singleton μ).symm
  rw [hep, cell2D_eta c, hinc] at hci
  have hnz : (if ![vx, vy] = ![x, y] then (1 : ℤ) else 0) -
      (if ![vx, vy] = ![x, y] + unitVec 2 4 μ then 1 else 0) ≠ 0 := fun hz ↦
    hci (by rw [hz, mul_zero])
  have hpos : ![vx, vy] = ![x, y] ∨ ![vx, vy] = ![x, y] + unitVec 2 4 μ := by
    by_contra hnot; push Not at hnot
    simp only [hnot.1, hnot.2, ↓reduceIte, sub_self, ne_eq, not_true_eq_false] at hnz
  change (x, y, μ) ∈ cand
  have hμ_cases : μ = 0 ∨ μ = 1 := by
    dsimp only [μ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hμ_cases with hμ | hμ <;> rw [hμ] at hpos ⊢
  · rcases hpos with h | h
    · simp [cand, show x = vx from (congrFun h 0).symm, show y = vy from (congrFun h 1).symm]
    · have h0 : vx = x + 1 := by
        simpa [unitVec_self] using congrFun h 0
      have h1 : vy = y := by
        simpa [unitVec_ne 2 4 (show (1 : Fin 2) ≠ 0 by decide)] using congrFun h 1
      simp [cand, show x = vx - 1 from eq_sub_of_add_eq h0.symm, h1.symm]
  · rcases hpos with h | h
    · simp [cand, show x = vx from (congrFun h 0).symm, show y = vy from (congrFun h 1).symm]
    · have h0 : vx = x := by
        simpa [unitVec_ne 2 4 (show (0 : Fin 2) ≠ 1 by decide)] using congrFun h 0
      have h1 : vy = y + 1 := by
        simpa [unitVec_self] using congrFun h 1
      simp [cand, h0.symm, show y = vy - 1 from eq_sub_of_add_eq h1.symm]

/-- Concrete `(D = 2, L = 4, p = 1)` non-vacuity witness for
`transversePlaquettePair_linear_cancel`: for the `2×1` rectangle `C`, right edge `c₀`, transverse
direction `μ = 0`, and nontrivial flux `ψ`, `SharesLink C.1 P₊`, `SharesLink C.1 P₋`,
`IsSelfAvoidingSurface (C.1 + P₊.toChain)`, `IsSelfAvoidingSurface (C.1 + P₋.toChain)`, and
`ψ (plaquette c₁⁺) = ψ (plaquette c₁⁻) ≠ 0` hold jointly, with exact linear cancellation `= 0`. -/
theorem transversePlaquettePair_linear_cancel_nonvacuous :
    ∃ (C : SelfAvoidingSurface 2 4 1) (c₀ : HypercubicCell 2 4 1) (μ : Fin 2)
      (hμ : μ ∉ c₀.dirs) (ψ : (HypercubicCell 2 4 1 → ℤ) →+ ℂ),
      C.1 c₀ ≠ 0 ∧
      SharesLink C.1 (transversePairPos C c₀ μ hμ) ∧
      SharesLink C.1 (transversePairNeg C c₀ μ hμ) ∧
      IsSelfAvoidingSurface (C.1 + (transversePairPos C c₀ μ hμ).toChain) ∧
      IsSelfAvoidingSurface (C.1 + (transversePairNeg C c₀ μ hμ).toChain) ∧
      ψ (plaquette (transverseCofacePos c₀ μ hμ)) =
        ψ (plaquette (transverseCofaceNeg c₀ μ hμ)) ∧
      ψ (plaquette (transverseCofacePos c₀ μ hμ)) ≠ 0 ∧
      (plaquetteTrans (transversePairPos C c₀ μ hμ) (fun C' ↦ ψ C'.1) C - ψ C.1) +
        (plaquetteTrans (transversePairNeg C c₀ μ hμ) (fun C' ↦ ψ C'.1) C - ψ C.1) = 0 := by
  let C₂raw : HypercubicCell 2 4 1 → ℤ := plaquette (plaq2D 0 0) + plaquette (plaq2D 1 0)
  let m₂ (x y : ZMod 4) (μ : Fin 2) : ℤ := modelPlaq2D 0 0 x y μ + modelPlaq2D 1 0 x y μ
  have hm₂ (x y : ZMod 4) (μ : Fin 2) : C₂raw (cell2D x y μ) = m₂ x y μ := by
    dsimp only [C₂raw, m₂]; rw [Pi.add_apply, plaquette_cell2D_eq, plaquette_cell2D_eq]
  have hC₂ : IsSelfAvoidingSurface C₂raw := by
    rw [isSelfAvoidingSurface_iff]
    refine ⟨fun h0 ↦ by have hv := congrFun h0 (cell2D 0 0 0); rw [hm₂] at hv; revert hv; decide,
      isClosedChain_add (isClosedChain_plaquette _) (isClosedChain_plaquette _), fun c ↦ ?_,
      isNonBranching_2D_of_model C₂raw m₂ hm₂ (by decide)⟩
    rw [cell2D_eta c, hm₂]
    exact (by decide : ∀ x y μ, m₂ x y μ = -1 ∨ m₂ x y μ = 0 ∨ m₂ x y μ = 1) _ _ _
  let C : SelfAvoidingSurface 2 4 1 := ⟨C₂raw, hC₂⟩
  let c₀ : HypercubicCell 2 4 1 := cell2D 2 0 1
  have hμ : (0 : Fin 2) ∉ c₀.dirs := by dsimp only [c₀, cell2D]; decide
  have hc₀ : C.1 c₀ ≠ 0 := by change C₂raw (cell2D 2 0 1) ≠ 0; rw [hm₂]; decide
  have hc₁p : transverseCofacePos c₀ 0 hμ = plaq2D 2 0 :=
    HypercubicCell.ext rfl (by dsimp only [transverseCofacePos, c₀, cell2D, plaq2D]; decide)
  have hc₁n : transverseCofaceNeg c₀ 0 hμ = plaq2D 1 0 := by
    refine HypercubicCell.ext (funext fun i ↦ ?_)
      (by dsimp only [transverseCofaceNeg, c₀, cell2D, plaq2D]; decide)
    fin_cases i
    · change (2 : ZMod 4) - unitVec 2 4 0 0 = 1; rw [unitVec_self]; decide
    · change (0 : ZMod 4) - unitVec 2 4 0 1 = 0
      rw [unitVec_ne 2 4 (show (1 : Fin 2) ≠ 0 by decide)]; decide
  have hb : decide (C.1 c₀ = inc (transverseCofacePos c₀ 0 hμ) c₀) = false := by
    rw [hc₁p, decide_eq_false_iff_not, ← plaquette_apply]
    change C₂raw (cell2D 2 0 1) ≠ plaquette (plaq2D 2 0) (cell2D 2 0 1)
    rw [hm₂, plaquette_cell2D_eq]; decide
  have hp_chain : (transversePairPos C c₀ 0 hμ).toChain = plaquette (plaq2D 2 0) := by
    rw [transversePairPos_def, hb, hc₁p, OrientedPlaquette.toChain_false]
  have hn_chain : (transversePairNeg C c₀ 0 hμ).toChain = -plaquette (plaq2D 1 0) := by
    rw [transversePairNeg_def, hb, Bool.not_false, hc₁n, OrientedPlaquette.toChain_true]
  let C₃raw : HypercubicCell 2 4 1 → ℤ :=
    plaquette (plaq2D 0 0) + plaquette (plaq2D 1 0) + plaquette (plaq2D 2 0)
  let m₃ (x y : ZMod 4) (μ : Fin 2) : ℤ :=
    modelPlaq2D 0 0 x y μ + modelPlaq2D 1 0 x y μ + modelPlaq2D 2 0 x y μ
  have hm₃ (x y : ZMod 4) (μ : Fin 2) : C₃raw (cell2D x y μ) = m₃ x y μ := by
    dsimp only [C₃raw, m₃]
    rw [Pi.add_apply, Pi.add_apply, plaquette_cell2D_eq, plaquette_cell2D_eq, plaquette_cell2D_eq]
  have h1 : IsSelfAvoidingSurface (C.1 + (transversePairPos C c₀ 0 hμ).toChain) := by
    rw [hp_chain]
    change IsSelfAvoidingSurface C₃raw
    rw [isSelfAvoidingSurface_iff]
    refine ⟨fun h0 ↦ by have hv := congrFun h0 (cell2D 0 0 0); rw [hm₃] at hv; revert hv; decide,
      isClosedChain_add (isClosedChain_add (isClosedChain_plaquette _) (isClosedChain_plaquette _))
        (isClosedChain_plaquette _),
      fun c ↦ ?_, isNonBranching_2D_of_model C₃raw m₃ hm₃ (by decide)⟩
    rw [cell2D_eta c, hm₃]
    exact (by decide : ∀ x y μ, m₃ x y μ = -1 ∨ m₃ x y μ = 0 ∨ m₃ x y μ = 1) _ _ _
  have h2 : IsSelfAvoidingSurface (C.1 + (transversePairNeg C c₀ 0 hμ).toChain) := by
    rw [hn_chain]
    have heq : C.1 + -plaquette (plaq2D 1 0) = plaquette (plaq2D 0 0) := by
      change C₂raw + -plaquette (plaq2D 1 0) = plaquette (plaq2D 0 0); dsimp only [C₂raw]; abel
    rw [heq]
    exact isSelfAvoidingSurface_plaquette (by decide) (plaq2D 0 0)
  let ψ : (HypercubicCell 2 4 1 → ℤ) →+ ℂ :=
    { toFun := fun f ↦ ((∑ x : ZMod 4, f (cell2D x 0 0) : ℤ) : ℂ)
      map_zero' := by simp
      map_add' := fun f g ↦ by simp [Finset.sum_add_distrib] }
  have hψa (a : ZMod 4) : ψ (plaquette (plaq2D a 0)) = -1 := by
    change ((∑ x : ZMod 4, plaquette (plaq2D a 0) (cell2D x 0 0) : ℤ) : ℂ) = -1
    simp_rw [plaquette_cell2D_eq]
    have h01 : (0 : ZMod 4) ≠ 1 := by decide
    have hz : (∑ x : ZMod 4, modelPlaq2D a 0 x 0 0 : ℤ) = -1 := by
      rw [Finset.sum_eq_single a (fun x _ hne ↦ by simp [modelPlaq2D, hne, h01])
        (fun h ↦ absurd (mem_univ a) h)]
      simp [modelPlaq2D, h01]
    rw [hz]; norm_num
  have hψ : ψ (plaquette (transverseCofacePos c₀ 0 hμ)) =
      ψ (plaquette (transverseCofaceNeg c₀ 0 hμ)) := by rw [hc₁p, hc₁n, hψa 2, hψa 1]
  have hψ_nz : ψ (plaquette (transverseCofacePos c₀ 0 hμ)) ≠ 0 := by
    rw [hc₁p, hψa 2]; norm_num
  obtain ⟨hsh1, hsh2, _, hcancel⟩ :=
    transversePlaquettePair_linear_cancel (by decide) ψ C c₀ hc₀ 0 hμ h1 h2 hψ
  exact ⟨C, c₀, 0, hμ, ψ, hc₀, hsh1, hsh2, h1, h2, hψ, hψ_nz, hcancel⟩

end NonVacuityWitness

/-- Finite-order Neumann resolvent expansion for `A = (k₀ : ℂ) • 1 + H = r • 1 + (H - 1)`
with `r = k₀ + 1 ≠ 0` (Section 3.2, eq. (56)). -/
theorem resolvent_neumann_truncation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) {r : ℂ} (hr : r ≠ 0) (n : ℕ) :
    ((r - 1) • (1 : Matrix ι ι ℂ) + H) *
        (r⁻¹ • ∑ k ∈ Finset.range n, (-r⁻¹ • (H - 1)) ^ k) =
      (1 : Matrix ι ι ℂ) - (-r⁻¹ • (H - 1)) ^ n := by
  let D : Matrix ι ι ℂ := -r⁻¹ • (H - 1)
  have hA : (r - 1) • (1 : Matrix ι ι ℂ) + H = r • ((1 : Matrix ι ι ℂ) - D) := by
    dsimp only [D]; rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hr, neg_smul, sub_neg_eq_add,
      smul_sub, one_smul, sub_smul]; abel
  have hgeom := mul_geom_sum D n
  have hgeom' : (1 - D) * ∑ k ∈ Finset.range n, D ^ k = 1 - D ^ n := by
    rw [show (1 - D : Matrix ι ι ℂ) = -(D - 1) by abel, neg_mul, hgeom, neg_sub]
  rw [hA, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hr, one_smul, hgeom']

/-- Contraction norm squared `p(z)` appearing in the spherical strong-coupling ODE (Section 4.1,
eq. (70)). -/
def sphericalProjectionNormSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℕ) [Fact (Module.finrank ℝ E = p + 1)] (o : Orientation ℝ E (Fin (p + 1)))
    (b : OrthonormalBasis (Fin (p + 1)) ℝ E) : ℝ :=
  ∑ μ : Fin (p + 1), (((p.factorial : ℝ)⁻¹) * ∑ ν : Fin p → Fin (p + 1),
    o.volumeFormL (Fin.cons (b μ) (b ∘ ν)) * o.volumeFormL (Fin.cons (b 0) (b ∘ ν))) ^ 2

lemma sphericalProjectionNormSq_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℕ) [Fact (Module.finrank ℝ E = p + 1)] (o : Orientation ℝ E (Fin (p + 1)))
    (b : OrthonormalBasis (Fin (p + 1)) ℝ E) :
    sphericalProjectionNormSq p o b =
      ∑ μ : Fin (p + 1), (((p.factorial : ℝ)⁻¹) * ∑ ν : Fin p → Fin (p + 1),
        o.volumeFormL (Fin.cons (b μ) (b ∘ ν)) * o.volumeFormL (Fin.cons (b 0) (b ∘ ν))) ^ 2 :=
  by rfl

/-- Exact spherical projection identity `p(z) = 1` (Section 4.1, equation (72)). -/
theorem sphericalProjectionNormSq_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℕ) [Fact (Module.finrank ℝ E = p + 1)]
    (o : Orientation ℝ E (Fin (p + 1))) (b : OrthonormalBasis (Fin (p + 1)) ℝ E)
    (hb : b.toBasis.orientation = o) :
    sphericalProjectionNormSq p o b = 1 := by
  let S : Finset (Fin p → Fin (p + 1)) :=
    (univ : Finset (Equiv.Perm (Fin p))).image (fun σ : Equiv.Perm (Fin p) ↦ Fin.succ ∘ ⇑σ)
  have hinjS : Function.Injective (fun σ : Equiv.Perm (Fin p) ↦ Fin.succ ∘ ⇑σ) := fun σ₁ σ₂ h ↦
    Equiv.ext fun i ↦ Fin.succ_injective _ (congrFun h i)
  have hzero (ν : Fin p → Fin (p + 1)) (hν : ν ∉ S) :
      o.volumeFormL (Fin.cons (b 0) (b ∘ ν)) = 0 := by
    by_cases hinj : Function.Injective ν
    · by_cases h0 : (0 : Fin (p + 1)) ∈ Set.range ν
      · obtain ⟨j, hj⟩ := h0
        exact o.volumeFormL.map_eq_zero_of_eq _ (i := 0) (j := j.succ)
          (by simp [hj]) (Fin.succ_ne_zero j).symm
      · have hex : ∀ i : Fin p, ∃ j : Fin p, j.succ = ν i := fun i ↦
          Fin.exists_succ_eq.mpr fun h ↦ h0 ⟨i, h⟩
        let g : Fin p → Fin p := fun i ↦ Classical.choose (hex i)
        have hg : ∀ i, (g i).succ = ν i := fun i ↦ Classical.choose_spec (hex i)
        have hginj : Function.Injective g := fun i₁ i₂ h ↦
          hinj (by rw [← hg i₁, ← hg i₂, h])
        let σ := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩)
        exact absurd (mem_image.mpr ⟨σ, mem_univ _, funext fun i ↦ hg i⟩) hν
    · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
      exact o.volumeFormL.map_eq_zero_of_eq _ (i := i.succ) (j := j.succ)
        (by simp [hij]) (Fin.succ_inj.ne.mpr hne)
  have hterm (μ : Fin (p + 1)) :
      ∑ ν : Fin p → Fin (p + 1),
          o.volumeFormL (Fin.cons (b μ) (b ∘ ν)) * o.volumeFormL (Fin.cons (b 0) (b ∘ ν)) =
        if μ = 0 then (p.factorial : ℝ) else 0 := by
    rw [← Finset.sum_subset (subset_univ S) fun ν _ hν ↦ by rw [hzero ν hν, mul_zero],
      Finset.sum_image fun σ₁ _ σ₂ _ h ↦ hinjS h]
    by_cases hμ : μ = 0
    · subst hμ
      have hs (σ : Equiv.Perm (Fin p)) :
          o.volumeFormL (Fin.cons (b 0) (b ∘ (Fin.succ ∘ ⇑σ))) = (Equiv.Perm.sign σ : ℝ) := by
        let f : Fin p ≃ { x : Fin (p + 1) // x ≠ 0 } :=
          ⟨fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩, fun x ↦ x.1.pred x.2,
           fun i ↦ Fin.pred_succ i, fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.succ_pred x hx)⟩
        let σ' : Equiv.Perm (Fin (p + 1)) := σ.extendDomain f
        have hcons : Fin.cons (b 0) (b ∘ (Fin.succ ∘ ⇑σ)) = (⇑b) ∘ ⇑σ' := by
          ext i
          refine Fin.cases ?_ (fun k ↦ ?_) i
          · simp [σ', Equiv.Perm.extendDomain_apply_not_subtype]
          · simp only [Fin.cons_succ, Function.comp_apply, σ',
              Equiv.Perm.extendDomain_apply_subtype _ f (Fin.succ_ne_zero k)]
            have hfk : f.symm ⟨k.succ, Fin.succ_ne_zero k⟩ = k := f.left_inv k
            rw [hfk]; rfl
        have hsign : Equiv.Perm.sign σ' = Equiv.Perm.sign σ :=
          Equiv.Perm.sign_extendDomain σ f
        rw [hcons, ← ContinuousAlternatingMap.coe_toAlternatingMap, AlternatingMap.map_perm,
          ContinuousAlternatingMap.coe_toAlternatingMap,
          Orientation.volumeFormL_apply_orthonormal o b hb, hsign, Units.smul_def, zsmul_eq_mul,
          mul_one]
      simp_rw [hs, ← Int.cast_mul, ← Units.val_mul]
      simp [Int.units_mul_self, Fintype.card_perm]
    · simp only [hμ, ↓reduceIte]
      refine sum_eq_zero fun σ _ ↦ ?_
      obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hμ
      have h0 : o.volumeFormL (Fin.cons (b μ) (b ∘ (Fin.succ ∘ ⇑σ))) = 0 :=
        o.volumeFormL.map_eq_zero_of_eq _ (i := 0) (j := (σ.symm k).succ)
          (by simp [← hk]) (Fin.succ_ne_zero _).symm
      rw [h0, zero_mul]
  rw [sphericalProjectionNormSq_def]
  simp_rw [hterm]
  rw [Fin.sum_univ_succ]
  have hfac : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos p).ne'
  simp [hfac]

/-- Poisson resummation formula for Schwartz functions (Appendix C, eq. (151)). -/
theorem schwartz_poissonSummation_eq (g : SchwartzMap ℝ ℂ) :
    (∑' n : ℤ, g n) = ∑' k : ℤ,
      ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) * g x := by
  have h := g.tsum_eq_tsum_fourier 0
  simp only [zero_add] at h
  rw [h]; refine tsum_congr fun k ↦ ?_
  rw [fourier_coe_apply, SchwartzMap.fourier_coe, Real.fourier_eq]
  simp only [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Real.inner_apply]
  push_cast; congr 2; ring

/-- Particle-brane IR duality dimension condition (Section 5.2, lines 2287–2292):
$(D - p - 2)$-branes are dual to particles (`q = 0`) iff `p + 2 = D` (in particular `p = 1` for
`D = 3`). -/
theorem particle_string_duality_dim (D p : ℕ) (hp2 : p + 2 ≤ D) :
    (D - p - 2 = 0 ↔ p + 2 = D) ∧ ((3 : ℕ) - 1 - 2 = 0) :=
  ⟨by omega, rfl⟩

end RemainingPaperDerivations

-- Suppress `defsWithUnderscore` triggered by the underscore in `Papers.arxiv_2507_06555`.
attribute [nolint defsWithUnderscore]
  gaugedSurfaceOperatorMatrix gaugedSurfaceSymMatrix hsPartitionFun
  gaugedHsPartitionFun z2CircleChar expVolumeWeight transverseCofacePos
  transverseCofaceNeg transversePairPos transversePairNeg sphericalProjectionNormSq

end Papers.arxiv_2507_06555
