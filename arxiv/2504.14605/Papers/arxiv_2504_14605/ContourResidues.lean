module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Ataei, Xiaogang Wang, "Generalized
   Derangetropy Functionals for Modeling Cyclical Information Flow", arXiv:2504.14605 (v1),
   https://arxiv.org/abs/2504.14605, DOI: https://doi.org/10.3390/e27060608. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Contour.Curve.Rectangle
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.Contour.HigherOrderPole
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Contour.Argument.Rectangle.Basic
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Strip Meromorphicity, Origin Residues, and Vertical Contour Decay

This file supplies the complex-analytic infrastructure for evaluating the two derangetropy
normalization integrals on horizontal strips $\{u \in \mathbb{C} : |\mathrm{Im}(u)| < 2\pi\}$ in
Appendix A and Section 2.2 of Masoud Ataei and Xiaogang Wang, *Generalized Derangetropy Functionals
for Modeling Cyclical Information Flow* (`arXiv:2504.14605v1`, *Entropy* 27(6), 2025, 608).

## Main declarations

- `Papers.«arxiv-2504.14605».stripDomain`: the open horizontal strip
  $\{u \in \mathbb{C} : |\mathrm{Im}(u)| < 2\pi\}$.
- `Papers.«arxiv-2504.14605».contourIntegrandTypeII`,
  `Papers.«arxiv-2504.14605».residue_contourIntegrandTypeII_zero`: the Type-II contour integrand
  $g_2(u) = (1 - e^u)^{-1} e^{u / (1 - e^u)}$ and its simple-pole residue $-e^{-1}$ at $u = 0$.
- `Papers.«arxiv-2504.14605».contourIntegrandTypeI`,
  `Papers.«arxiv-2504.14605».residue_contourIntegrandTypeI_zero`: the Type-I contour integrand
  $g_1(u) = e^{2u} (1 - e^u)^{-3} e^{-u / (1 - e^u)}$ and its third-order pole residue $e / 24$ at
  $u = 0$.
- `Papers.«arxiv-2504.14605».tendsto_vertical_zero`,
  `Papers.«arxiv-2504.14605».rectangle_residue_identity`: exponential decay along the vertical
  rectangle edges as $R \to \infty$ and the Cauchy residue identity on $[-R, R] \times [-\pi, \pi]$.

## Source correspondence

- `main.tex` (`arXiv:2504.14605v1`):
  - Appendix A (lines 709–727) and Figure `\ref{fig:Contour}` (lines 736–741): `stripDomain`,
    `contourIntegrandTypeII`, `residue_contourIntegrandTypeII_zero`, `tendsto_vertical_zero`,
    `rectangle_residue_identity`.
  - Section 2.2 (equation (5), lines 200–203): `contourIntegrandTypeI`,
    `residue_contourIntegrandTypeI_zero`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

namespace Papers.arxiv_2504_14605

/-! ### Open Strip Domain and Rectangular Contour Geometry -/

/-- The open horizontal strip $\{u \in \mathbb{C} : |\mathrm{Im}(u)| < 2\pi\}$. -/
def stripDomain : Set ℂ :=
  {u : ℂ | |u.im| < 2 * Real.pi}

theorem stripDomain_def : stripDomain = {u : ℂ | |u.im| < 2 * Real.pi} := by
  rfl

theorem isOpen_stripDomain : IsOpen stripDomain := by
  rw [stripDomain_def]
  exact isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

theorem rect_subset_stripDomain (R : ℝ) :
    Complex.Rectangle (-R - Complex.I * Real.pi) (R + Complex.I * Real.pi) ⊆ stripDomain := by
  intro u hu
  change u ∈ [[(-R - Complex.I * Real.pi).re, (R + Complex.I * Real.pi).re]] ×ℂ
    [[(-R - Complex.I * Real.pi).im, (R + Complex.I * Real.pi).im]] at hu
  rw [Complex.mem_reProdIm] at hu
  have him : u.im ∈ uIcc (-Real.pi) Real.pi := by simpa using hu.2
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at him
  have habs : |u.im| ≤ Real.pi := abs_le.mpr ⟨him.1, him.2⟩
  rw [stripDomain_def]
  change |u.im| < 2 * Real.pi
  linarith [Real.pi_pos]

private lemma zero_mem_openRect {R : ℝ} (hR : 0 < R) :
    (0 : ℂ) ∈ Ioo ((-R - Complex.I * Real.pi).re) ((R + Complex.I * Real.pi).re) ×ℂ
      Ioo ((-R - Complex.I * Real.pi).im) ((R + Complex.I * Real.pi).im) := by
  simp only [sub_re, neg_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_zero, add_re, add_zero, sub_im, neg_im, neg_zero, mul_im, one_mul, zero_sub, add_im,
    zero_add, mem_reProdIm, zero_re, mem_Ioo, zero_im]
  exact ⟨⟨neg_lt_zero.mpr hR, hR⟩, ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩⟩

private lemma zero_notMem_frontier_rect {R : ℝ} (hR : 0 < R) :
    (0 : ℂ) ∉ frontier (Complex.Rectangle (-R - Complex.I * Real.pi)
      (R + Complex.I * Real.pi)) := by
  have hint := zero_mem_openRect hR
  rw [← Complex.interior_rectangle (by simp; linarith) (by simp; linarith [Real.pi_pos])] at hint
  exact disjoint_left.1 disjoint_interior_frontier hint

private lemma one_sub_exp_ne_zero_of_mem_stripDomain {u : ℂ} (hu : u ∈ stripDomain) (hu0 : u ≠ 0) :
    1 - Complex.exp u ≠ 0 := by
  refine sub_ne_zero.mpr fun h ↦ hu0 ?_
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h.symm
  have him : u.im = (k : ℝ) * (2 * Real.pi) := by
    rw [hk]
    simp
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlt : |(k : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    have hu' : |u.im| < 2 * Real.pi := by simpa [stripDomain_def] using hu
    rw [him, abs_mul, abs_of_pos hpi] at hu'
    linarith
  have hk_abs : |(k : ℝ)| < 1 := (mul_lt_mul_iff_left₀ hpi).mp hlt
  have hk0 : k = 0 := by
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, abs_lt] at hk_abs
    omega
  rw [hk0] at hk
  simpa using hk

/-! ### Complex Integrands, Holomorphicity, and Origin Residues -/

private def psiExp : ℂ → ℂ :=
  dslope Complex.exp 0

private lemma analyticAt_psiExp : AnalyticAt ℂ psiExp 0 :=
  (Complex.differentiable_exp.analyticAt 0).dslope 0

private lemma psiExp_zero : psiExp 0 = 1 := by
  simp [psiExp, dslope_same]

private lemma one_sub_exp_eq_neg_mul_psiExp (u : ℂ) :
    1 - Complex.exp u = -(u * psiExp u) := by
  have h := sub_smul_dslope Complex.exp 0 u
  simp only [sub_zero, smul_eq_mul, Complex.exp_zero] at h
  change u * psiExp u = Complex.exp u - 1 at h
  calc
    1 - Complex.exp u = -(Complex.exp u - 1) := by ring
    _ = -(u * psiExp u) := by rw [h]

private lemma deriv_pow_three_mul_analytic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    deriv (fun z : ℂ ↦ z ^ 3 * f z) 0 = 0 ∧
      deriv (deriv (fun z : ℂ ↦ z ^ 3 * f z)) 0 = 0 := by
  have hder : ∀ z : ℂ, AnalyticAt ℂ f z → HasDerivAt (fun w : ℂ ↦ w ^ 3 * f w)
      (z ^ 2 * (3 * f z + z * deriv f z)) z := by
    intro z hz
    have hpow : HasDerivAt (fun w : ℂ ↦ w ^ 3) (3 * z ^ 2) z := by
      simpa using hasDerivAt_pow 3 z
    have hf' : HasDerivAt f (deriv f z) z := hz.differentiableAt.hasDerivAt
    convert hpow.fun_mul hf' using 1
    ring
  have hder0 : deriv (fun w : ℂ ↦ w ^ 3 * f w) 0 = 0 := by
    have h0 := (hder 0 hf).deriv
    simpa using h0
  refine ⟨hder0, ?_⟩
  have hev : deriv (fun w : ℂ ↦ w ^ 3 * f w) =ᶠ[𝓝 0]
      fun z : ℂ ↦ z ^ 2 * (3 * f z + z * deriv f z) := by
    filter_upwards [hf.eventually_analyticAt] with z hz
    exact (hder z hz).deriv
  rw [hev.deriv_eq]
  have hdiff_g : DifferentiableAt ℂ (fun z : ℂ ↦ 3 * f z + z * deriv f z) 0 :=
    ((hf.differentiableAt.const_mul 3).add
      (differentiableAt_id.mul hf.deriv.differentiableAt))
  have hpow2 : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * (0 : ℂ) ^ 1) 0 := hasDerivAt_pow 2 0
  have hmul := hpow2.fun_mul hdiff_g.hasDerivAt
  simpa using hmul.deriv

private lemma deriv_psiExp_zero_and_second :
    deriv psiExp 0 = (1 / 2 : ℂ) ∧ deriv (deriv psiExp) 0 = (1 / 3 : ℂ) := by
  let ψ₁ : ℂ → ℂ := dslope psiExp 0
  let ψ₂ : ℂ → ℂ := dslope ψ₁ 0
  have hψ₁_an : AnalyticAt ℂ ψ₁ 0 := analyticAt_psiExp.dslope 0
  have hψ₂_an : AnalyticAt ℂ ψ₂ 0 := hψ₁_an.dslope 0
  have hψ_eq : ∀ u : ℂ, psiExp u = 1 + u * ψ₁ u := fun u ↦ by
    have h := sub_smul_dslope psiExp 0 u
    simp only [sub_zero, smul_eq_mul, psiExp_zero] at h
    change u * ψ₁ u = psiExp u - 1 at h
    calc
      psiExp u = 1 + (psiExp u - 1) := by ring
      _ = 1 + u * ψ₁ u := by rw [h]
  have hψ₁_eq : ∀ u : ℂ, ψ₁ u = ψ₁ 0 + u * ψ₂ u := fun u ↦ by
    have h := sub_smul_dslope ψ₁ 0 u
    simp only [sub_zero, smul_eq_mul] at h
    change u * ψ₂ u = ψ₁ u - ψ₁ 0 at h
    calc
      ψ₁ u = ψ₁ 0 + (ψ₁ u - ψ₁ 0) := by ring
      _ = ψ₁ 0 + u * ψ₂ u := by rw [h]
  have hexp_eq : Complex.exp = fun u : ℂ ↦ 1 + u + ψ₁ 0 * u ^ 2 + u ^ 3 * ψ₂ u := by
    ext u
    have h1 := one_sub_exp_eq_neg_mul_psiExp u
    rw [hψ_eq u, hψ₁_eq u] at h1
    calc
      Complex.exp u = 1 - (1 - Complex.exp u) := by ring
      _ = 1 - -(u * (1 + u * (ψ₁ 0 + u * ψ₂ u))) := by rw [h1]
      _ = 1 + u + ψ₁ 0 * u ^ 2 + u ^ 3 * ψ₂ u := by ring
  have hR := deriv_pow_three_mul_analytic hψ₂_an
  have hpoly_hasDeriv : ∀ u : ℂ,
      HasDerivAt (fun z : ℂ ↦ 1 + z + ψ₁ 0 * z ^ 2) (1 + 2 * ψ₁ 0 * u) u := by
    intro u
    have hlin : HasDerivAt (fun z : ℂ ↦ 1 + z) 1 u := by
      simpa using (hasDerivAt_const u (1 : ℂ)).fun_add (hasDerivAt_id u)
    have hquad : HasDerivAt (fun z : ℂ ↦ ψ₁ 0 * z ^ 2) (2 * ψ₁ 0 * u) u := by
      simpa [mul_comm, mul_left_comm] using (hasDerivAt_pow 2 u).const_mul (ψ₁ 0)
    convert hlin.fun_add hquad using 1
  have hψ₁_0 : ψ₁ 0 = (1 / 2 : ℂ) := by
    have hder_exp : deriv Complex.exp = Complex.exp := Complex.deriv_exp
    have h2 : deriv (deriv Complex.exp) 0 = 1 := by simp [hder_exp]
    have hev_der : deriv Complex.exp =ᶠ[𝓝 0]
        fun u : ℂ ↦ (1 + 2 * ψ₁ 0 * u) + deriv (fun z : ℂ ↦ z ^ 3 * ψ₂ z) u := by
      rw [hexp_eq]
      filter_upwards [hψ₂_an.eventually_analyticAt] with u hu
      have hd2 : HasDerivAt (fun z : ℂ ↦ z ^ 3 * ψ₂ z)
          (deriv (fun z : ℂ ↦ z ^ 3 * ψ₂ z) u) u :=
        ((differentiableAt_id.pow 3).mul hu.differentiableAt).hasDerivAt
      exact ((hpoly_hasDeriv u).fun_add hd2).deriv
    rw [hev_der.deriv_eq] at h2
    have hd_lin : DifferentiableAt ℂ (fun u : ℂ ↦ 1 + 2 * ψ₁ 0 * u) 0 :=
      (differentiableAt_const 1).add (differentiableAt_id.const_mul (2 * ψ₁ 0))
    have hd_rem' : DifferentiableAt ℂ (deriv (fun z : ℂ ↦ z ^ 3 * ψ₂ z)) 0 :=
      ((analyticAt_id.pow 3).mul hψ₂_an).deriv.differentiableAt
    rw [deriv_fun_add hd_lin hd_rem', hR.2, add_zero] at h2
    have hlin2 : deriv (fun u : ℂ ↦ 1 + 2 * ψ₁ 0 * u) 0 = 2 * ψ₁ 0 := by
      have hd : HasDerivAt (fun u : ℂ ↦ 1 + 2 * ψ₁ 0 * u) (2 * ψ₁ 0) 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add
          ((hasDerivAt_id 0).const_mul (2 * ψ₁ 0))
      exact hd.deriv
    rw [hlin2] at h2
    calc
      ψ₁ 0 = (2 * ψ₁ 0) / 2 := by ring
      _ = 1 / 2 := by rw [h2]
  have hpsi_eq2 : psiExp = fun u : ℂ ↦ 1 + (1 / 2 : ℂ) * u + u ^ 2 * ψ₂ u := by
    ext u
    rw [hψ_eq u, hψ₁_eq u, hψ₁_0]
    ring
  have hψ₂_0 : ψ₂ 0 = (1 / 6 : ℂ) := by
    have h3 : iteratedDeriv 3 Complex.exp 0 = 1 := by
      simp [iteratedDeriv_eq_iterate]
    rw [hexp_eq, hψ₁_0] at h3
    have han_p : AnalyticAt ℂ (fun u : ℂ ↦ 1 + u + (1 / 2 : ℂ) * u ^ 2) 0 :=
      (analyticAt_const.fun_add analyticAt_id).fun_add
        (analyticAt_const.fun_mul (analyticAt_id.pow 2))
    have han_r : AnalyticAt ℂ (fun u : ℂ ↦ u ^ 3 * ψ₂ u) 0 :=
      (analyticAt_id.pow 3).mul hψ₂_an
    rw [iteratedDeriv_fun_add han_p.contDiffAt han_r.contDiffAt] at h3
    have hp3 : iteratedDeriv 3 (fun u : ℂ ↦ 1 + u + (1 / 2 : ℂ) * u ^ 2) 0 = 0 := by
      have hd1 : deriv (fun u : ℂ ↦ 1 + u + (1 / 2 : ℂ) * u ^ 2) = fun u : ℂ ↦ 1 + u := by
        ext u
        have hd := hpoly_hasDeriv u
        rw [hψ₁_0] at hd
        convert hd.deriv using 1
        ring
      have hd2 : deriv (fun u : ℂ ↦ 1 + u) = fun _ : ℂ ↦ (1 : ℂ) := by
        ext u
        simp
      simp only [iteratedDeriv_eq_iterate, Function.iterate_succ_apply',
        Function.iterate_zero_apply]
      rw [hd1, hd2, deriv_const']
    have hr3 : iteratedDeriv 3 (fun u : ℂ ↦ u ^ 3 * ψ₂ u) 0 = 6 * ψ₂ 0 := by
      have hev1 : deriv (fun u : ℂ ↦ u ^ 3 * ψ₂ u) =ᶠ[𝓝 0]
          fun u : ℂ ↦ 3 * u ^ 2 * ψ₂ u + u ^ 3 * deriv ψ₂ u := by
        filter_upwards [hψ₂_an.eventually_analyticAt] with u hu
        have hpow : HasDerivAt (fun w : ℂ ↦ w ^ 3) (3 * u ^ 2) u := by
          simpa using hasDerivAt_pow 3 u
        exact (hpow.fun_mul hu.differentiableAt.hasDerivAt).deriv
      have hev2 : deriv (deriv (fun u : ℂ ↦ u ^ 3 * ψ₂ u)) =ᶠ[𝓝 0]
          fun u : ℂ ↦ 6 * u * ψ₂ u + 6 * u ^ 2 * deriv ψ₂ u +
            u ^ 3 * deriv (deriv ψ₂) u := by
        filter_upwards [hev1.eventually_nhds, hψ₂_an.eventually_analyticAt] with u hev_u hu
        rw [Filter.EventuallyEq.deriv_eq hev_u]
        have ha1 : AnalyticAt ℂ (deriv ψ₂) u := hu.deriv
        have hd : HasDerivAt (fun w : ℂ ↦ 3 * w ^ 2 * ψ₂ w + w ^ 3 * deriv ψ₂ w)
            (6 * u * ψ₂ u + 6 * u ^ 2 * deriv ψ₂ u + u ^ 3 * deriv (deriv ψ₂) u) u := by
          have h1 : HasDerivAt (fun w : ℂ ↦ 3 * w ^ 2 * ψ₂ w)
              (6 * u * ψ₂ u + 3 * u ^ 2 * deriv ψ₂ u) u := by
            have hp : HasDerivAt (fun w : ℂ ↦ 3 * w ^ 2) (6 * u) u := by
              convert (hasDerivAt_pow 2 u).const_mul (3 : ℂ) using 1
              ring
            convert hp.fun_mul hu.differentiableAt.hasDerivAt using 1
          have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 3 * deriv ψ₂ w)
              (3 * u ^ 2 * deriv ψ₂ u + u ^ 3 * deriv (deriv ψ₂) u) u := by
            have hp : HasDerivAt (fun w : ℂ ↦ w ^ 3) (3 * u ^ 2) u := by
              simpa using hasDerivAt_pow 3 u
            convert hp.fun_mul ha1.differentiableAt.hasDerivAt using 1
          convert h1.fun_add h2 using 1
          ring
        exact hd.deriv
      rw [iteratedDeriv_eq_iterate]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [hev2.deriv_eq]
      have ha0 := hψ₂_an
      have ha1 := ha0.deriv
      have ha2 := ha1.deriv
      have hd_final : HasDerivAt
          (fun w : ℂ ↦ 6 * w * ψ₂ w + 6 * w ^ 2 * deriv ψ₂ w +
            w ^ 3 * deriv (deriv ψ₂) w) (6 * ψ₂ 0) 0 := by
        have h1 : HasDerivAt (fun w : ℂ ↦ 6 * w * ψ₂ w) (6 * ψ₂ 0) 0 := by
          have hp : HasDerivAt (fun w : ℂ ↦ 6 * w) 6 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).const_mul (6 : ℂ)
          simpa using hp.fun_mul ha0.differentiableAt.hasDerivAt
        have h2 : HasDerivAt (fun w : ℂ ↦ 6 * w ^ 2 * deriv ψ₂ w) 0 0 := by
          have hp : HasDerivAt (fun w : ℂ ↦ 6 * w ^ 2) 0 0 := by
            simpa using (hasDerivAt_pow 2 (0 : ℂ)).const_mul (6 : ℂ)
          simpa using hp.fun_mul ha1.differentiableAt.hasDerivAt
        have h3' : HasDerivAt (fun w : ℂ ↦ w ^ 3 * deriv (deriv ψ₂) w) 0 0 := by
          have hp : HasDerivAt (fun w : ℂ ↦ w ^ 3) 0 0 := by
            simpa using hasDerivAt_pow 3 (0 : ℂ)
          simpa using hp.fun_mul ha2.differentiableAt.hasDerivAt
        simpa using (h1.fun_add h2).fun_add h3'
      exact hd_final.deriv
    rw [hp3, zero_add, hr3] at h3
    calc
      ψ₂ 0 = (6 * ψ₂ 0) / 6 := by ring
      _ = 1 / 6 := by rw [h3]
  rw [hpsi_eq2]
  have hev1 : deriv (fun u : ℂ ↦ 1 + (1 / 2 : ℂ) * u + u ^ 2 * ψ₂ u) =ᶠ[𝓝 0]
      fun u : ℂ ↦ (1 / 2 : ℂ) + 2 * u * ψ₂ u + u ^ 2 * deriv ψ₂ u := by
    filter_upwards [hψ₂_an.eventually_analyticAt] with u hu
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + (1 / 2 : ℂ) * w) (1 / 2 : ℂ) u := by
      simpa using (hasDerivAt_const u (1 : ℂ)).fun_add ((hasDerivAt_id u).const_mul (1 / 2 : ℂ))
    have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2 * ψ₂ w) (2 * u * ψ₂ u + u ^ 2 * deriv ψ₂ u) u := by
      have hp : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      exact hp.fun_mul hu.differentiableAt.hasDerivAt
    convert (h1.fun_add h2).deriv using 1
    ring
  have hd_at_0 : deriv (fun u : ℂ ↦ 1 + (1 / 2 : ℂ) * u + u ^ 2 * ψ₂ u) 0 = 1 / 2 := by
    rw [hev1.self_of_nhds]
    simp
  refine ⟨hd_at_0, ?_⟩
  rw [hev1.deriv_eq]
  have h1 : HasDerivAt (fun _ : ℂ ↦ (1 / 2 : ℂ)) 0 0 := hasDerivAt_const 0 (1 / 2 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ ↦ 2 * w * ψ₂ w) (2 * ψ₂ 0) 0 := by
    have hp : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
    simpa using hp.fun_mul hψ₂_an.differentiableAt.hasDerivAt
  have h3 : HasDerivAt (fun w : ℂ ↦ w ^ 2 * deriv ψ₂ w) 0 0 := by
    have hp : HasDerivAt (fun w : ℂ ↦ w ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℂ)
    simpa using hp.fun_mul hψ₂_an.deriv.differentiableAt.hasDerivAt
  have htot := (h1.fun_add h2).fun_add h3
  rw [htot.deriv, hψ₂_0]
  norm_num

/-- Complex contour integrand $g_2(u) = (1 - e^u)^{-1} e^{u/(1 - e^u)}$ for Type-II
normalization. -/
def contourIntegrandTypeII (u : ℂ) : ℂ :=
  (1 - Complex.exp u)⁻¹ * Complex.exp (u / (1 - Complex.exp u))

theorem contourIntegrandTypeII_def (u : ℂ) :
    contourIntegrandTypeII u = (1 - Complex.exp u)⁻¹ * Complex.exp (u / (1 - Complex.exp u)) := by
  rfl

/-- Complex contour integrand $g_1(u) = e^{2u} (1 - e^u)^{-3} e^{-u/(1 - e^u)}$ for Type-I
normalization. -/
def contourIntegrandTypeI (u : ℂ) : ℂ :=
  Complex.exp (2 * u) / (1 - Complex.exp u) ^ 3 * Complex.exp (-u / (1 - Complex.exp u))

/-- Definitional unfolding lemma for `contourIntegrandTypeI`. -/
theorem contourIntegrandTypeI_def (u : ℂ) :
    contourIntegrandTypeI u =
      Complex.exp (2 * u) / (1 - Complex.exp u) ^ 3 * Complex.exp (-u / (1 - Complex.exp u)) := by
  rfl

/-- `contourIntegrandTypeII` is complex differentiable on `stripDomain \ {0}`. -/
theorem differentiableOn_contourIntegrandTypeII :
    DifferentiableOn ℂ contourIntegrandTypeII (stripDomain \ ({0} : Finset ℂ)) := by
  intro u hu
  have hne : 1 - Complex.exp u ≠ 0 :=
    one_sub_exp_ne_zero_of_mem_stripDomain hu.1 (by simpa using hu.2)
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - Complex.exp w) u :=
    (differentiableAt_const 1).sub (Complex.differentiable_exp u)
  rw [show contourIntegrandTypeII =
      fun v ↦ (1 - Complex.exp v)⁻¹ * Complex.exp (v / (1 - Complex.exp v)) from
        funext contourIntegrandTypeII_def]
  exact ((h1.inv hne).mul ((differentiableAt_id.div h1 hne).cexp)).differentiableWithinAt

/-- `contourIntegrandTypeI` is complex differentiable on `stripDomain \ {0}`. -/
theorem differentiableOn_contourIntegrandTypeI :
    DifferentiableOn ℂ contourIntegrandTypeI (stripDomain \ ({0} : Finset ℂ)) := by
  intro u hu
  have hne : 1 - Complex.exp u ≠ 0 :=
    one_sub_exp_ne_zero_of_mem_stripDomain hu.1 (by simpa using hu.2)
  have hpow : (1 - Complex.exp u) ^ 3 ≠ 0 := pow_ne_zero 3 hne
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - Complex.exp w) u :=
    (differentiableAt_const 1).sub (Complex.differentiable_exp u)
  have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (2 * w)) u :=
    ((differentiableAt_const 2).mul differentiableAt_id).cexp
  have hexp : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (-w / (1 - Complex.exp w))) u :=
    (differentiableAt_id.neg.div h1 hne).cexp
  rw [show contourIntegrandTypeI =
      fun v ↦ Complex.exp (2 * v) / (1 - Complex.exp v) ^ 3 *
        Complex.exp (-v / (1 - Complex.exp v)) from funext contourIntegrandTypeI_def]
  exact ((hnum.div (h1.pow 3) hpow).mul hexp).differentiableWithinAt

/-- `contourIntegrandTypeII` is meromorphic at `0`. -/
theorem meromorphicAt_contourIntegrandTypeII_zero :
    MeromorphicAt contourIntegrandTypeII 0 := by
  let G₂ : ℂ → ℂ := fun u ↦ -(psiExp u)⁻¹ * Complex.exp (-(psiExp u)⁻¹)
  have hG₂ : AnalyticAt ℂ G₂ 0 := by
    have hinv : AnalyticAt ℂ (fun u ↦ (psiExp u)⁻¹) 0 :=
      analyticAt_psiExp.inv (by simp [psiExp_zero])
    exact hinv.neg.mul hinv.neg.cexp
  refine MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨-1, G₂, hG₂, ?_⟩
  have hne : ∀ᶠ u in 𝓝 0, psiExp u ≠ 0 :=
    analyticAt_psiExp.continuousAt.eventually_ne (by simp [psiExp_zero])
  filter_upwards [mem_nhdsWithin_of_mem_nhds hne, self_mem_nhdsWithin] with u hu_psi hu0
  have hu0' : u ≠ 0 := hu0
  simp only [zpow_neg_one, smul_eq_mul, contourIntegrandTypeII_def, G₂,
    one_sub_exp_eq_neg_mul_psiExp, sub_zero]
  field_simp

/-- `contourIntegrandTypeI` is meromorphic at `0`. -/
theorem meromorphicAt_contourIntegrandTypeI_zero :
    MeromorphicAt contourIntegrandTypeI 0 := by
  let G₁ : ℂ → ℂ := fun u ↦ -((psiExp u)⁻¹ ^ 3 * Complex.exp (2 * u + (psiExp u)⁻¹))
  have hinv : AnalyticAt ℂ (fun u ↦ (psiExp u)⁻¹) 0 :=
    analyticAt_psiExp.inv (by simp [psiExp_zero])
  have hG₁ : AnalyticAt ℂ G₁ 0 :=
    ((hinv.pow 3).mul ((analyticAt_const.mul analyticAt_id).add hinv).cexp).neg
  refine MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨-3, G₁, hG₁, ?_⟩
  have hne : ∀ᶠ u in 𝓝 0, psiExp u ≠ 0 :=
    analyticAt_psiExp.continuousAt.eventually_ne (by simp [psiExp_zero])
  filter_upwards [mem_nhdsWithin_of_mem_nhds hne, self_mem_nhdsWithin] with u hu_psi hu0
  have hu0' : u ≠ 0 := hu0
  simp only [smul_eq_mul, contourIntegrandTypeI_def, G₁, one_sub_exp_eq_neg_mul_psiExp, sub_zero,
    zpow_neg]
  have hexp_add : Complex.exp (2 * u + (psiExp u)⁻¹) =
      Complex.exp (2 * u) * Complex.exp ((psiExp u)⁻¹) := Complex.exp_add _ _
  rw [hexp_add]
  field_simp

/-- Simple-pole residue
$\mathrm{Res}_{u=0}\left(\frac{1}{1 - e^u} e^{u/(1 - e^u)}\right) = -e^{-1}$. -/
theorem residue_contourIntegrandTypeII_zero :
    TauCeti.Contour.residue contourIntegrandTypeII 0 = -(Complex.exp 1)⁻¹ := by
  let G₂ : ℂ → ℂ := fun u ↦ -(psiExp u)⁻¹ * Complex.exp (-(psiExp u)⁻¹)
  have hG₂_an : AnalyticAt ℂ G₂ 0 := by
    have hpsi := analyticAt_psiExp
    have hinv : AnalyticAt ℂ (fun u ↦ (psiExp u)⁻¹) 0 := hpsi.inv (by simp [psiExp_zero])
    exact hinv.neg.mul hinv.neg.cexp
  have heq : (fun u : ℂ ↦ (u - 0) ^ 1 • contourIntegrandTypeII u) =ᶠ[𝓝[≠] 0] G₂ := by
    have hne : ∀ᶠ u in 𝓝 0, psiExp u ≠ 0 :=
      analyticAt_psiExp.continuousAt.eventually_ne (by simp [psiExp_zero])
    filter_upwards [mem_nhdsWithin_of_mem_nhds hne, self_mem_nhdsWithin] with u hu_psi hu0
    have hu0' : u ≠ 0 := hu0
    simp only [sub_zero, pow_one, smul_eq_mul, contourIntegrandTypeII_def, G₂,
      one_sub_exp_eq_neg_mul_psiExp]
    have h1 : u * (-(u * psiExp u))⁻¹ = -(psiExp u)⁻¹ := by
      field_simp
    have h2 : u / -(u * psiExp u) = -(psiExp u)⁻¹ := by
      field_simp
    calc
      u * ((-(u * psiExp u))⁻¹ * Complex.exp (u / -(u * psiExp u)))
          = (u * (-(u * psiExp u))⁻¹) * Complex.exp (u / -(u * psiExp u)) := by ring
      _ = -(psiExp u)⁻¹ * Complex.exp (-(psiExp u)⁻¹) := by rw [h1, h2]
  rw [TauCeti.Contour.residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul (m := 1) le_rfl hG₂_an heq]
  simp [G₂, psiExp_zero, Complex.exp_neg]

/-- Third-order pole residue
$\mathrm{Res}_{u=0}\left(\frac{e^{2u}}{(1 - e^u)^3} e^{-u/(1 - e^u)}\right) = \frac{e}{24}$. -/
theorem residue_contourIntegrandTypeI_zero :
    TauCeti.Contour.residue contourIntegrandTypeI 0 = Complex.exp 1 / 24 := by
  let G₁ : ℂ → ℂ := fun u ↦ -((psiExp u)⁻¹ ^ 3 * Complex.exp (2 * u + (psiExp u)⁻¹))
  have hpsi := analyticAt_psiExp
  have hinv : AnalyticAt ℂ (fun u ↦ (psiExp u)⁻¹) 0 := hpsi.inv (by simp [psiExp_zero])
  have hG₁_an : AnalyticAt ℂ G₁ 0 :=
    ((hinv.pow 3).mul ((analyticAt_const.mul analyticAt_id).add hinv).cexp).neg
  have heq : (fun u : ℂ ↦ (u - 0) ^ 3 • contourIntegrandTypeI u) =ᶠ[𝓝[≠] 0] G₁ := by
    have hne : ∀ᶠ u in 𝓝 0, psiExp u ≠ 0 :=
      analyticAt_psiExp.continuousAt.eventually_ne (by simp [psiExp_zero])
    filter_upwards [mem_nhdsWithin_of_mem_nhds hne, self_mem_nhdsWithin] with u hu_psi hu0
    have hu0' : u ≠ 0 := hu0
    simp only [sub_zero, smul_eq_mul, contourIntegrandTypeI_def, G₁, one_sub_exp_eq_neg_mul_psiExp]
    have hdiv : u ^ 3 * (Complex.exp (2 * u) / (-(u * psiExp u)) ^ 3) =
        -(psiExp u)⁻¹ ^ 3 * Complex.exp (2 * u) := by
      field_simp
    have hexp_arg : -u / -(u * psiExp u) = (psiExp u)⁻¹ := by
      field_simp
    calc
      u ^ 3 * (Complex.exp (2 * u) / (-(u * psiExp u)) ^ 3 *
          Complex.exp (-u / -(u * psiExp u)))
          = (u ^ 3 * (Complex.exp (2 * u) / (-(u * psiExp u)) ^ 3)) *
              Complex.exp (-u / -(u * psiExp u)) := by ring
      _ = (-(psiExp u)⁻¹ ^ 3 * Complex.exp (2 * u)) * Complex.exp ((psiExp u)⁻¹) := by
            rw [hdiv, hexp_arg]
      _ = -((psiExp u)⁻¹ ^ 3 * Complex.exp (2 * u + (psiExp u)⁻¹)) := by
            rw [Complex.exp_add]
            ring
  rw [TauCeti.Contour.residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul (m := 3) (by omega)
    hG₁_an heq]
  have hneU : ∀ᶠ u in 𝓝 0, AnalyticAt ℂ psiExp u ∧ psiExp u ≠ 0 :=
    hpsi.eventually_analyticAt.and (hpsi.continuousAt.eventually_ne (by simp [psiExp_zero]))
  let Q : ℂ → ℂ := fun u ↦ (psiExp u)⁻¹
  let Q' : ℂ → ℂ := fun u ↦ -deriv psiExp u / psiExp u ^ 2
  let Q'' : ℂ → ℂ := fun u ↦
    (-deriv (deriv psiExp) u * psiExp u ^ 2 + 2 * psiExp u * deriv psiExp u ^ 2) /
      psiExp u ^ 4
  let E : ℂ → ℂ := fun u ↦ Complex.exp (2 * u + Q u)
  let E' : ℂ → ℂ := fun u ↦ (2 + Q' u) * E u
  let E'' : ℂ → ℂ := fun u ↦ Q'' u * E u + (2 + Q' u) * E' u
  let G₁' : ℂ → ℂ := fun u ↦ -(3 * Q u ^ 2 * Q' u * E u + Q u ^ 3 * E' u)
  let G₁'' : ℂ → ℂ := fun u ↦
    -(3 * ((2 * Q u * Q' u ^ 2 + Q u ^ 2 * Q'' u) * E u + Q u ^ 2 * Q' u * E' u) +
      (3 * Q u ^ 2 * Q' u * E' u + Q u ^ 3 * E'' u))
  have hQ_der : ∀ u, AnalyticAt ℂ psiExp u → psiExp u ≠ 0 → HasDerivAt Q (Q' u) u := by
    intro u hu_an hune
    have hd : HasDerivAt psiExp (deriv psiExp u) u := hu_an.differentiableAt.hasDerivAt
    exact hd.fun_inv hune
  have hQ'_der : ∀ u, AnalyticAt ℂ psiExp u → psiExp u ≠ 0 → HasDerivAt Q' (Q'' u) u := by
    intro u hu_an hune
    have ha1 : AnalyticAt ℂ (deriv psiExp) u := hu_an.deriv
    have hd1 : HasDerivAt (fun w ↦ -deriv psiExp w) (-deriv (deriv psiExp) u) u :=
      ha1.differentiableAt.hasDerivAt.neg
    have hd2 : HasDerivAt (fun w ↦ psiExp w ^ 2) (2 * psiExp u * deriv psiExp u) u := by
      convert (hu_an.differentiableAt.hasDerivAt).pow 2 using 1
      ring
    convert hd1.fun_div hd2 (pow_ne_zero 2 hune) using 1
    simp only [Q'']
    field_simp
    ring
  have hE_der : ∀ u, AnalyticAt ℂ psiExp u → psiExp u ≠ 0 → HasDerivAt E (E' u) u := by
    intro u hu_an hune
    have hd_arg : HasDerivAt (fun w ↦ 2 * w + Q w) (2 + Q' u) u := by
      have hlin : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℂ)
      exact hlin.fun_add (hQ_der u hu_an hune)
    convert hd_arg.cexp using 1
    ring
  have hE'_der : ∀ u, AnalyticAt ℂ psiExp u → psiExp u ≠ 0 → HasDerivAt E' (E'' u) u := by
    intro u hu_an hune
    have hd1 : HasDerivAt (fun w ↦ 2 + Q' w) (Q'' u) u := by
      simpa using (hasDerivAt_const u (2 : ℂ)).fun_add (hQ'_der u hu_an hune)
    exact hd1.fun_mul (hE_der u hu_an hune)
  have hG₁_der : ∀ u, AnalyticAt ℂ psiExp u → psiExp u ≠ 0 → HasDerivAt G₁ (G₁' u) u := by
    intro u hu_an hune
    have hq3 : HasDerivAt (fun w ↦ Q w ^ 3) (3 * Q u ^ 2 * Q' u) u :=
      (hQ_der u hu_an hune).pow 3
    exact (hq3.fun_mul (hE_der u hu_an hune)).neg
  have hG₁'_der : ∀ u, AnalyticAt ℂ psiExp u → psiExp u ≠ 0 → HasDerivAt G₁' (G₁'' u) u := by
    intro u hu_an hune
    have hq2 : HasDerivAt (fun w ↦ Q w ^ 2) (2 * Q u * Q' u) u := by
      convert (hQ_der u hu_an hune).pow 2 using 1
      ring
    have hq2q' : HasDerivAt (fun w ↦ Q w ^ 2 * Q' w)
        (2 * Q u * Q' u ^ 2 + Q u ^ 2 * Q'' u) u := by
      convert hq2.fun_mul (hQ'_der u hu_an hune) using 1
      ring
    have hterm1 : HasDerivAt (fun w ↦ 3 * (Q w ^ 2 * Q' w) * E w)
        (3 * ((2 * Q u * Q' u ^ 2 + Q u ^ 2 * Q'' u) * E u + Q u ^ 2 * Q' u * E' u)) u := by
      convert (hq2q'.const_mul (3 : ℂ)).fun_mul (hE_der u hu_an hune) using 1
      ring
    have hq3 : HasDerivAt (fun w ↦ Q w ^ 3) (3 * Q u ^ 2 * Q' u) u :=
      (hQ_der u hu_an hune).pow 3
    have hterm2 : HasDerivAt (fun w ↦ Q w ^ 3 * E' w)
        (3 * Q u ^ 2 * Q' u * E' u + Q u ^ 3 * E'' u) u :=
      hq3.fun_mul (hE'_der u hu_an hune)
    have hsum : HasDerivAt (fun w ↦ -(3 * (Q w ^ 2 * Q' w) * E w + Q w ^ 3 * E' w))
        (G₁'' u) u := by
      convert (hterm1.fun_add hterm2).neg using 1
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp only [G₁']; ring)
  have hev_G₁' : deriv G₁ =ᶠ[𝓝 0] G₁' := by
    filter_upwards [hneU] with u ⟨hu_an, hune⟩
    exact (hG₁_der u hu_an hune).deriv
  have hiter2 : iteratedDeriv (3 - 1) G₁ 0 = G₁'' 0 := by
    change iteratedDeriv 2 G₁ 0 = G₁'' 0
    rw [iteratedDeriv_eq_iterate]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [hev_G₁'.deriv_eq]
    exact (hG₁'_der 0 hpsi (by simp [psiExp_zero])).deriv
  rw [hiter2]
  obtain ⟨hd1, hd2⟩ := deriv_psiExp_zero_and_second
  have hQ0 : Q 0 = 1 := by simp [Q, psiExp_zero]
  have hQ'0 : Q' 0 = -1 / 2 := by
    simp only [Q', hd1, psiExp_zero]
    norm_num
  have hQ''0 : Q'' 0 = 1 / 6 := by
    simp only [Q'', hd1, hd2, psiExp_zero]
    norm_num
  have hE0 : E 0 = Complex.exp 1 := by simp [E, hQ0]
  have hE'0 : E' 0 = (3 / 2 : ℂ) * Complex.exp 1 := by
    simp only [E', hQ'0, hE0]
    ring
  have hE''0 : E'' 0 = (29 / 12 : ℂ) * Complex.exp 1 := by
    simp only [E'', hQ''0, hQ'0, hE0, hE'0]
    ring
  have hG₁''0 : G₁'' 0 = (1 / 12 : ℂ) * Complex.exp 1 := by
    simp only [G₁'', hQ0, hQ'0, hQ''0, hE0, hE'0, hE''0]
    ring
  rw [hG₁''0]
  norm_num
  ring

/-! ### Vertical Edge Bounds and Rectangular Residue Identity -/

private lemma norm_one_sub_exp_ge_right {x y : ℝ} (hx : 1 < x) :
    (1 / 2 : ℝ) * Real.exp x ≤ ‖1 - Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
  have hexp_gt : (2 : ℝ) < Real.exp x := by
    have h2 : (2 : ℝ) < x + 1 := by linarith
    exact lt_of_lt_of_le h2 (Real.add_one_le_exp x)
  have hnorm_exp : ‖Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)‖ = Real.exp x := by
    rw [Complex.norm_exp]
    simp
  calc
    (1 / 2 : ℝ) * Real.exp x = Real.exp x - (1 / 2 : ℝ) * Real.exp x := by ring
    _ ≤ Real.exp x - 1 := by linarith
    _ = ‖Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)‖ - ‖(1 : ℂ)‖ := by rw [hnorm_exp, norm_one]
    _ ≤ ‖Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) - 1‖ := norm_sub_norm_le _ _
    _ = ‖1 - Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)‖ := norm_sub_rev _ _

private lemma norm_one_sub_exp_ge_left {x y : ℝ} (hx : x < -1) :
    (1 / 2 : ℝ) ≤ ‖1 - Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
  have hexp_lt : Real.exp x < (1 / 2 : ℝ) := by
    have h1 : Real.exp x < Real.exp (-1) := Real.exp_lt_exp.mpr hx
    have h2 : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
      rw [Real.exp_neg]
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h3)
    exact lt_of_lt_of_le h1 h2
  have hnorm_exp : ‖Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)‖ = Real.exp x := by
    rw [Complex.norm_exp]
    simp
  calc
    (1 / 2 : ℝ) ≤ 1 - Real.exp x := by linarith
    _ = ‖(1 : ℂ)‖ - ‖Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by rw [hnorm_exp, norm_one]
    _ ≤ ‖1 - Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)‖ := norm_sub_norm_le _ _

private lemma norm_div_one_sub_exp_right_le {R y : ℝ} (hR : 1 < R) (hy : |y| ≤ Real.pi) :
    ‖((R : ℂ) + (y : ℂ) * Complex.I) /
      (1 - Complex.exp ((R : ℂ) + (y : ℂ) * Complex.I))‖ ≤ 8 := by
  rw [norm_div]
  have hnum : ‖(R : ℂ) + (y : ℂ) * Complex.I‖ ≤ R + Real.pi := by
    calc
      ‖(R : ℂ) + (y : ℂ) * Complex.I‖
          ≤ ‖(R : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = R + |y| := by simp [abs_of_pos (zero_lt_one.trans hR)]
      _ ≤ R + Real.pi := by linarith
  have hden : (1 / 2 : ℝ) * Real.exp R ≤ ‖1 - Complex.exp ((R : ℂ) + (y : ℂ) * Complex.I)‖ :=
    norm_one_sub_exp_ge_right hR
  have hden_pos : 0 < (1 / 2 : ℝ) * Real.exp R := by positivity
  have hR_exp : R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
  have hpi_exp : Real.pi ≤ 3 * Real.exp R := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hexp2 : (2 : ℝ) < Real.exp R := lt_of_lt_of_le (by linarith) (Real.add_one_le_exp R)
    linarith
  calc
    ‖(R : ℂ) + (y : ℂ) * Complex.I‖ / ‖1 - Complex.exp ((R : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (R + Real.pi) / ((1 / 2 : ℝ) * Real.exp R) :=
          div_le_div₀ (by positivity) hnum hden_pos hden
    _ ≤ (4 * Real.exp R) / ((1 / 2 : ℝ) * Real.exp R) := by
          gcongr
          linarith
    _ = 8 := by
          have hexp_ne : Real.exp R ≠ 0 := (Real.exp_pos R).ne'
          field_simp
          norm_num

private lemma norm_mul_exp_div_one_sub_exp_left_le {R y : ℝ} (hR : 1 < R) (hy : |y| ≤ Real.pi) :
    ‖((-R : ℂ) + (y : ℂ) * Complex.I) * Complex.exp ((-R : ℂ) + (y : ℂ) * Complex.I) /
      (1 - Complex.exp ((-R : ℂ) + (y : ℂ) * Complex.I))‖ ≤ 8 := by
  set u : ℂ := (-R : ℂ) + (y : ℂ) * Complex.I
  rw [norm_div, norm_mul]
  have hnorm_u : ‖u‖ ≤ R + Real.pi := by
    calc
      ‖(-R : ℂ) + (y : ℂ) * Complex.I‖
          ≤ ‖(-R : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = R + |y| := by simp [abs_of_pos (zero_lt_one.trans hR)]
      _ ≤ R + Real.pi := by linarith
  have hnorm_exp : ‖Complex.exp u‖ = Real.exp (-R) := by
    rw [Complex.norm_exp]
    simp [u]
  have hden : (1 / 2 : ℝ) ≤ ‖1 - Complex.exp u‖ := by
    simpa [u] using norm_one_sub_exp_ge_left (x := -R) (y := y) (by linarith)
  rw [hnorm_exp, Real.exp_neg]
  have hR_exp : R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
  have hpi_exp : Real.pi ≤ 3 * Real.exp R := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hexp2 : (2 : ℝ) < Real.exp R := lt_of_lt_of_le (by linarith) (Real.add_one_le_exp R)
    linarith
  calc
    ‖u‖ * (Real.exp R)⁻¹ / ‖1 - Complex.exp u‖
        ≤ (R + Real.pi) * (Real.exp R)⁻¹ / (1 / 2 : ℝ) := by gcongr
    _ = 2 * ((R + Real.pi) / Real.exp R) := by ring
    _ ≤ 2 * ((4 * Real.exp R) / Real.exp R) := by
          gcongr
          linarith
    _ = 8 := by
          have hexp_ne : Real.exp R ≠ 0 := (Real.exp_pos R).ne'
          field_simp
          norm_num

/-- Uniform exponential decay bound along the right vertical edge `R + i y` for
`contourIntegrandTypeII`. -/
theorem norm_contourIntegrandTypeII_right_le {R y : ℝ} (hR : 1 < R) (hy : |y| ≤ Real.pi) :
    ‖contourIntegrandTypeII ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * Real.exp 8 * Real.exp (-R) := by
  simp only [contourIntegrandTypeII_def, norm_mul, norm_inv]
  have hden := norm_one_sub_exp_ge_right (y := y) hR
  have hden_pos : 0 < ‖1 - Complex.exp ((R : ℂ) + (y : ℂ) * Complex.I)‖ := by
    have hexp_pos : 0 < Real.exp R := Real.exp_pos R
    linarith
  have h1 : ‖1 - Complex.exp ((R : ℂ) + (y : ℂ) * Complex.I)‖⁻¹ ≤ 2 * Real.exp (-R) := by
    rw [inv_le_comm₀ hden_pos (by positivity), Real.exp_neg]
    have hexp_ne : Real.exp R ≠ 0 := (Real.exp_pos R).ne'
    calc
      (2 * (Real.exp R)⁻¹)⁻¹ = (1 / 2 : ℝ) * Real.exp R := by field_simp
      _ ≤ ‖1 - Complex.exp ((R : ℂ) + (y : ℂ) * Complex.I)‖ := hden
  have h2 : ‖Complex.exp (((R : ℂ) + (y : ℂ) * Complex.I) /
      (1 - Complex.exp ((R : ℂ) + (y : ℂ) * Complex.I)))‖ ≤ Real.exp 8 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
      (norm_div_one_sub_exp_right_le hR hy))
  calc
    ‖1 - Complex.exp ((R : ℂ) + (y : ℂ) * Complex.I)‖⁻¹ *
        ‖Complex.exp (((R : ℂ) + (y : ℂ) * Complex.I) /
          (1 - Complex.exp ((R : ℂ) + (y : ℂ) * Complex.I)))‖
        ≤ (2 * Real.exp (-R)) * Real.exp 8 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 2 * Real.exp 8 * Real.exp (-R) := by ring

/-- Uniform exponential decay bound along the left vertical edge `-R + i y` for
`contourIntegrandTypeII`. -/
theorem norm_contourIntegrandTypeII_left_le {R y : ℝ} (hR : 1 < R) (hy : |y| ≤ Real.pi) :
    ‖contourIntegrandTypeII ((-R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * Real.exp 8 * Real.exp (-R) := by
  set u : ℂ := (-R : ℂ) + (y : ℂ) * Complex.I
  simp only [contourIntegrandTypeII_def, norm_mul, norm_inv]
  have hden : (1 / 2 : ℝ) ≤ ‖1 - Complex.exp u‖ := by
    simpa [u] using norm_one_sub_exp_ge_left (x := -R) (y := y) (by linarith)
  have hden_ne : 1 - Complex.exp u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hden
    norm_num at hden
  have h1 : ‖1 - Complex.exp u‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hsplit : u / (1 - Complex.exp u) = u + u * Complex.exp u / (1 - Complex.exp u) := by
    field_simp
    ring
  have h2 : ‖Complex.exp (u / (1 - Complex.exp u))‖ ≤ Real.exp 8 * Real.exp (-R) := by
    rw [Complex.norm_exp, ← Real.exp_add, hsplit, Complex.add_re]
    have hure : u.re = -R := by simp [u]
    have hrem : (u * Complex.exp u / (1 - Complex.exp u)).re ≤ 8 :=
      (Complex.re_le_norm _).trans
        (by simpa [u] using norm_mul_exp_div_one_sub_exp_left_le hR hy)
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    ‖1 - Complex.exp u‖⁻¹ * ‖Complex.exp (u / (1 - Complex.exp u))‖
        ≤ 2 * (Real.exp 8 * Real.exp (-R)) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 2 * Real.exp 8 * Real.exp (-R) := by ring

/-- Uniform exponential decay bound along the right vertical edge `R + i y` for
`contourIntegrandTypeI`. -/
theorem norm_contourIntegrandTypeI_right_le {R y : ℝ} (hR : 1 < R) (hy : |y| ≤ Real.pi) :
    ‖contourIntegrandTypeI ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 8 * Real.exp 8 * Real.exp (-R) := by
  set u : ℂ := (R : ℂ) + (y : ℂ) * Complex.I
  simp only [contourIntegrandTypeI_def, norm_mul, norm_div, norm_pow]
  have hnum : ‖Complex.exp (2 * u)‖ = Real.exp (2 * R) := by
    rw [Complex.norm_exp]
    simp [u]
  have hden : (1 / 8 : ℝ) * Real.exp (3 * R) ≤ ‖1 - Complex.exp u‖ ^ 3 := by
    have h1 := norm_one_sub_exp_ge_right (y := y) hR
    calc
      (1 / 8 : ℝ) * Real.exp (3 * R)
          = ((1 / 2 : ℝ) * Real.exp R) ^ 3 := by
            rw [mul_pow, ← Real.exp_nat_mul]
            norm_num
      _ ≤ ‖1 - Complex.exp u‖ ^ 3 := by gcongr
  have hexp : ‖Complex.exp (-u / (1 - Complex.exp u))‖ ≤ Real.exp 8 := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [neg_div, norm_neg]
    exact norm_div_one_sub_exp_right_le hR hy
  rw [hnum]
  calc
    Real.exp (2 * R) / ‖1 - Complex.exp u‖ ^ 3 * ‖Complex.exp (-u / (1 - Complex.exp u))‖
        ≤ (Real.exp (2 * R) / ((1 / 8 : ℝ) * Real.exp (3 * R))) * Real.exp 8 := by gcongr
    _ = 8 * Real.exp 8 * Real.exp (-R) := by
          rw [show (2 * R : ℝ) = 3 * R + (-R) by ring, Real.exp_add]
          have hexp_ne : Real.exp (3 * R) ≠ 0 := (Real.exp_pos (3 * R)).ne'
          field_simp

/-- Uniform exponential decay bound along the left vertical edge `-R + i y` for
`contourIntegrandTypeI`. -/
theorem norm_contourIntegrandTypeI_left_le {R y : ℝ} (hR : 1 < R) (hy : |y| ≤ Real.pi) :
    ‖contourIntegrandTypeI ((-R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 8 * Real.exp 8 * Real.exp (-R) := by
  set u : ℂ := (-R : ℂ) + (y : ℂ) * Complex.I
  simp only [contourIntegrandTypeI_def, norm_mul, norm_div, norm_pow]
  have hnum : ‖Complex.exp (2 * u)‖ = Real.exp (-2 * R) := by
    rw [Complex.norm_exp]
    simp [u]
  have hden_ge : (1 / 2 : ℝ) ≤ ‖1 - Complex.exp u‖ := by
    simpa [u] using norm_one_sub_exp_ge_left (x := -R) (y := y) (by linarith)
  have hden_ne : 1 - Complex.exp u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hden_ge
    norm_num at hden_ge
  have hden : (1 / 8 : ℝ) ≤ ‖1 - Complex.exp u‖ ^ 3 := by
    calc
      (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
      _ ≤ ‖1 - Complex.exp u‖ ^ 3 := by gcongr
  have hsplit : -u / (1 - Complex.exp u) = -u + -(u * Complex.exp u / (1 - Complex.exp u)) := by
    field_simp
    ring
  have hexp : ‖Complex.exp (-u / (1 - Complex.exp u))‖ ≤ Real.exp (R + 8) := by
    rw [Complex.norm_exp, hsplit, Complex.add_re, Complex.neg_re, Complex.neg_re]
    have hure : u.re = -R := by simp [u]
    have hrem : -(u * Complex.exp u / (1 - Complex.exp u)).re ≤ 8 := by
      have habs : |(u * Complex.exp u / (1 - Complex.exp u)).re| ≤ 8 :=
        (Complex.abs_re_le_norm _).trans
          (by simpa [u] using norm_mul_exp_div_one_sub_exp_left_le hR hy)
      linarith [(abs_le.mp habs).1]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [hnum]
  calc
    Real.exp (-2 * R) / ‖1 - Complex.exp u‖ ^ 3 * ‖Complex.exp (-u / (1 - Complex.exp u))‖
        ≤ (Real.exp (-2 * R) / (1 / 8 : ℝ)) * Real.exp (R + 8) := by gcongr
    _ = 8 * Real.exp 8 * Real.exp (-R) := by
          rw [show R + 8 = 8 + R by ring, Real.exp_add]
          have heq : Real.exp (-2 * R) * Real.exp R = Real.exp (-R) := by
            rw [← Real.exp_add]
            ring_nf
          calc
            Real.exp (-2 * R) / (1 / 8 : ℝ) * (Real.exp 8 * Real.exp R)
                = 8 * Real.exp 8 * (Real.exp (-2 * R) * Real.exp R) := by ring
            _ = 8 * Real.exp 8 * Real.exp (-R) := by rw [heq]

/-- Vanishing of the imaginary part of the difference between the right and left vertical edge
contour integrals as `R → ∞` under uniform exponential decay bounds. -/
theorem tendsto_vertical_zero {F : ℂ → ℂ} {C : ℝ}
    (hbd_right : ∀ R y : ℝ, 1 < R → |y| ≤ Real.pi →
      ‖F ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (-R))
    (hbd_left : ∀ R y : ℝ, 1 < R → |y| ≤ Real.pi →
      ‖F ((-R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (-R)) :
    Tendsto (fun R : ℝ ↦
      (Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, F ((R : ℂ) + (y : ℂ) * Complex.I)) -
       Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, F ((-R : ℂ) + (y : ℂ) * Complex.I))).im)
      atTop (𝓝 0) := by
  have hlim_exp : Tendsto (fun R : ℝ ↦ (2 * Real.pi) * (2 * C * Real.exp (-R))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ ↦ Real.exp (-R)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa using (h0.const_mul (2 * C)).const_mul (2 * Real.pi)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_exp
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hnorm_im :
      ‖(Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, F ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, F ((-R : ℂ) + (y : ℂ) * Complex.I))).im‖
      ≤ ‖∫ y : ℝ in (-Real.pi)..Real.pi, F ((R : ℂ) + (y : ℂ) * Complex.I)‖ +
        ‖∫ y : ℝ in (-Real.pi)..Real.pi, F ((-R : ℂ) + (y : ℂ) * Complex.I)‖ := by
    calc
      ‖(Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, F ((R : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, F ((-R : ℂ) + (y : ℂ) * Complex.I))).im‖
          ≤ ‖Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, F ((R : ℂ) + (y : ℂ) * Complex.I)) -
              Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, F ((-R : ℂ) + (y : ℂ) * Complex.I))‖ :=
            Complex.abs_im_le_norm _
      _ ≤ ‖Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, F ((R : ℂ) + (y : ℂ) * Complex.I))‖ +
            ‖Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, F ((-R : ℂ) + (y : ℂ) * Complex.I))‖ :=
          norm_sub_le _ _
      _ = ‖∫ y : ℝ in (-Real.pi)..Real.pi, F ((R : ℂ) + (y : ℂ) * Complex.I)‖ +
            ‖∫ y : ℝ in (-Real.pi)..Real.pi, F ((-R : ℂ) + (y : ℂ) * Complex.I)‖ := by
          simp
  have hr : ‖∫ y : ℝ in (-Real.pi)..Real.pi, F ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (C * Real.exp (-R)) * |Real.pi - -Real.pi| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ hbd_right R y hR ?_
    rw [uIoc_of_le hpi_le] at hy
    exact abs_le.mpr ⟨hy.1.le, hy.2⟩
  have hl : ‖∫ y : ℝ in (-Real.pi)..Real.pi, F ((-R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (C * Real.exp (-R)) * |Real.pi - -Real.pi| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ hbd_left R y hR ?_
    rw [uIoc_of_le hpi_le] at hy
    exact abs_le.mpr ⟨hy.1.le, hy.2⟩
  have habs_pi : |Real.pi - -Real.pi| = 2 * Real.pi := by
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [habs_pi] at hr hl
  linarith

/-- Rectangular Cauchy residue identity on $[-R, R] \times [-\pi, \pi]$ for functions holomorphic
on `stripDomain \ {0}` and meromorphic at `0`. -/
theorem rectangle_residue_identity {F : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hdiff : DifferentiableOn ℂ F (stripDomain \ ({0} : Finset ℂ)))
    (hmero : MeromorphicAt F 0) :
    (∫ x : ℝ in (-R)..R, F ((x : ℂ) - Complex.I * Real.pi)) -
      (∫ x : ℝ in (-R)..R, F ((x : ℂ) + Complex.I * Real.pi)) +
      Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, F ((R : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in (-Real.pi)..Real.pi, F ((-R : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue F 0 := by
  let z₀ : ℂ := -R - Complex.I * Real.pi
  let w₀ : ℂ := R + Complex.I * Real.pi
  have hRU : Complex.Rectangle z₀ w₀ ⊆ stripDomain := rect_subset_stripDomain R
  have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z₀ w₀ t ∉ (({0} : Finset ℂ) : Set ℂ) := by
    intro t _ ht
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at ht
    exact zero_notMem_frontier_rect (zero_lt_one.trans hR)
      (ht ▸ Complex.rectBoundary_mem_frontier t)
  have hclosed : Complex.rectBoundary z₀ w₀ 0 = Complex.rectBoundary z₀ w₀ 4 :=
    (Complex.rectBoundary_zero z₀ w₀).trans (Complex.rectBoundary_four z₀ w₀).symm
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous isOpen_stripDomain hdiff
    (fun s hs _ ↦ by rw [Finset.mem_singleton.mp hs]; exact hmero)
    (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
    (fun t _ ↦ hRU (Complex.rectBoundary_mem_rectangle t)) hclosed
    hoff (TauCeti.Contour.isNullHomologous_rectBoundary hRU)
  rw [Finset.sum_singleton, TauCeti.Contour.windingNumber_rectBoundary_eq_one
    (zero_mem_openRect (zero_lt_one.trans hR)), one_mul] at hres
  have hcont_fr : ContinuousOn F (frontier (Complex.Rectangle z₀ w₀)) := by
    refine hdiff.continuousOn.mono fun v hv ↦
      ⟨hRU ((Complex.isClosed_rectangle z₀ w₀).frontier_subset hv), ?_⟩
    exact Finset.notMem_singleton.mpr fun h ↦
      zero_notMem_frontier_rect (zero_lt_one.trans hR) (h ▸ hv)
  have hsplit := Complex.integral_rectBoundary hcont_fr
  simp only [z₀, w₀, sub_re, neg_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_zero, add_re, add_zero, sub_im, neg_im, neg_zero, mul_im, one_mul, zero_sub, add_im,
    zero_add, smul_eq_mul] at hsplit
  have hbot : (fun x : ℝ ↦ F ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)) =
      fun x : ℝ ↦ F ((x : ℂ) - Complex.I * Real.pi) := by
    ext x
    congr 1
    push_cast
    ring
  have htop : (fun x : ℝ ↦ F ((x : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I)) =
      fun x : ℝ ↦ F ((x : ℂ) + Complex.I * Real.pi) := by
    ext x
    congr 1
    ring
  have hleft : (fun y : ℝ ↦ F (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      fun y : ℝ ↦ F ((-R : ℂ) + (y : ℂ) * Complex.I) := by
    ext y
    congr 1
    push_cast
    rfl
  rw [hbot, htop, hleft] at hsplit
  exact hsplit.symm.trans hres

end Papers.arxiv_2504_14605
