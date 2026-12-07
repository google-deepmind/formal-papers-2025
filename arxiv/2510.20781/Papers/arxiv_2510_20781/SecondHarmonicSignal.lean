module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley J. M. Ridgway, Mohit P. Dalwadi,
   Philip Pearce, S. Jonathan Chapman, "A Weakly Nonlinear Theory for Pattern Formation in
   Structured Models with Localized Solutions", arXiv:2510.20781,
   https://arxiv.org/abs/2510.20781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20781.AdjointOperator
public import Papers.arxiv_2510_20781.LaplaceFamilies
public import Papers.arxiv_2510_20781.SecondOrderHarmonic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Second-Harmonic Autoinducer Signal Elimination and Laplace Asymptotics

This module formalizes under standard Lean axioms the Green–Lagrange adjoint elimination of
the second-harmonic profile $\eta_{22}$ from the $\cos(2 k x)$ autoinducer balance, the
exponentially small boundary remainder as $\varepsilon \to 0^+$, the unprimed-adjoint
discrepancy, strict positivity of the bifurcation denominator, and the Jet-Laplace
$\mathcal{O}(\varepsilon)$ derivation of $c_{22}$ in Ridgway, Dalwadi, Pearce, and Chapman
(`arXiv:2510.20781v1`).

## Main declarations

- `Papers.arxiv_2510_20781.secondHarmonic_adjoint_integral_eq`,
  `Papers.arxiv_2510_20781.isExpSmall_secondHarmonic_adjoint_integral`: Green–Lagrange and
  integration-by-parts elimination of $\eta_{22}$ with exponentially small boundary remainder.
- `Papers.arxiv_2510_20781.secondHarmonic_unprimed_integral_ne`,
  `Papers.arxiv_2510_20781.exists_secondHarmonic_unprimed_counterexample`: constant-motility
  ODE realization comparing $\alpha_0 \int_0^\infty u \eta_{22}$ against the unprimed integral.
- `Papers.arxiv_2510_20781.c22Lead`, `Papers.arxiv_2510_20781.c22Lead_golden_eq`,
  `Papers.arxiv_2510_20781.c22Lead_denom_at_bifurcation_eq`,
  `Papers.arxiv_2510_20781.c22Lead_denom_pos_at_bifurcation`,
  `Papers.arxiv_2510_20781.c22_laplace_family_isBigO`,
  `Papers.arxiv_2510_20781.c22_laplace_at_bifurcation_family_isBigO`,
  `Papers.arxiv_2510_20781.c22_laplace_isBigO`,
  `Papers.arxiv_2510_20781.c22_laplace_at_bifurcation_isBigO`: leading-order amplitude,
  criticality denominator identity and positivity, and $\mathcal{O}(\varepsilon)$ derivation.

## Source correspondence

- Section 4.2 (`main.tex`, lines 471–478, 544–558):
  Eq. (4.31),
  Eq. (4.41).

## Formalization Notes

- In Eq. (4.40) (`main.tex`, line 547,
  `arXiv:2510.20781v1`), the displayed integral omits $\mathrm{d}/\mathrm{d}u$ on $\tilde{W}$.
  Pairing Eq. (4.31a) with the wavenumber-$2 k$ adjoint equation and
  integrating by parts gives $+\mathrm{d}\tilde{W}/\mathrm{d}u$
  (`secondHarmonic_adjoint_integral_eq`), matching Eq. (4.41)
  (`c22_laplace_isBigO`). Omitting the derivative replaces $\updown{\tilde{W}}{0}{1}$ by
  $\updown{\tilde{W}}{0}{0}$ as $\varepsilon \to 0^+$ (`secondHarmonic_unprimed_integral_ne`,
  `exists_secondHarmonic_unprimed_counterexample`).
-/

public section
noncomputable section

open Real Set MeasureTheory Filter Asymptotics
open scoped Topology Nat

namespace Papers.arxiv_2510_20781

/-! ### Part 1: Repaired Second-Harmonic Adjoint Integral Relation and Unprimed Discrepancy -/

private lemma integral_Ioi_of_hasDerivAt_nhdsGT {B f : ℝ → ℝ} {B0 Btop : ℝ}
    (hderiv : ∀ u > 0, HasDerivAt B (f u) u) (hint : IntegrableOn f (Ioi 0))
    (h0 : Tendsto B (𝓝[>] 0) (𝓝 B0)) (htop : Tendsto B atTop (𝓝 Btop)) :
    ∫ u in Ioi (0 : ℝ), f u = Btop - B0 := by
  classical
  let G : ℝ → ℝ := Function.update B 0 B0; have hG0 : G 0 = B0 := Function.update_self 0 B0 B
  have hG_cont : ContinuousWithinAt G (Ici 0) 0 := by
    rw [show Ici (0 : ℝ) = insert 0 (Ioi 0) by ext y; simp [le_iff_eq_or_lt, eq_comm],
      continuousWithinAt_insert_self]
    exact (by rwa [hG0] : Tendsto B (𝓝[>] 0) (𝓝 (G 0))).congr' (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (Function.update_of_ne (ne_of_gt hu) B0 B).symm)
  have hG_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt G (f u) u := fun u hu ↦
    (hderiv u hu).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hu] with v hv; exact Function.update_of_ne hv.ne' B0 B)
  have hG_top : Tendsto G atTop (𝓝 Btop) := htop.congr' (by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu
    exact (Function.update_of_ne (ne_of_gt hu) B0 B).symm)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hG_cont hG_deriv hint hG_top, hG0]
private lemma isExpSmall_mul_bigO_rpow {r f : ℝ → ℝ} {p : ℝ} (hr : IsExpSmall r)
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p)) : IsExpSmall (fun ε ↦ r ε * f ε) := by
  obtain ⟨M, hM⟩ := hf.bound; refine ((hr.mul_rpow p).const_mul (max M 1)).of_abs_le ?_
  filter_upwards [self_mem_nhdsWithin, hM] with ε (hε : 0 < ε) hMε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hε p)] at hMε
  have hle := hMε.trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (rpow_pos_of_pos hε p).le)
  rw [abs_mul, abs_mul, abs_of_nonneg (zero_le_one.trans (le_max_right M 1)), abs_mul,
    abs_of_pos (rpow_pos_of_pos hε p)]
  exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_eq (by ring)
private lemma isPolyBoundedOnIoi_congr {f g : ℝ → ℝ} {uStar : ℝ}
    (hf : IsPolyBoundedOnIoi f uStar) (hfg : ∀ u > 0, f u = g u) :
    IsPolyBoundedOnIoi g uStar := by
  rw [isPolyBoundedOnIoi_iff] at hf ⊢
  rcases hf with ⟨C, hC, N, hN⟩; exact ⟨C, hC, N, fun u hu ↦ hfg u hu ▸ hN u hu⟩
private lemma deriv_fun_add_const_mul {f g : ℝ → ℝ} {c u : ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    deriv (fun u' ↦ f u' + c * g u') u = deriv f u + c * deriv g u :=
  (hf.hasDerivAt.fun_add (hg.hasDerivAt.const_mul c)).deriv
private lemma aestronglyMeasurable_of_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : ∀ u > 0, ContDiffAt ℝ n f u) : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
  ContinuousOn.aestronglyMeasurable
    (fun u (hu : 0 < u) ↦ (hf u hu).continuousAt.continuousWithinAt) measurableSet_Ioi
private lemma aestronglyMeasurable_deriv_of_contDiffAt_one {W : ℝ → ℝ}
    (hW : ∀ u > 0, ContDiffAt ℝ 1 W u) :
    AEStronglyMeasurable (deriv W) (volume.restrict (Ioi 0)) :=
  aestronglyMeasurable_of_contDiffAt (n := 0) fun u hu ↦ by
    simpa only [iteratedDeriv_one] using (hW u hu).derivWithin (m := 0) (by norm_num)
private lemma steadyNormLead_eq_rpow (rhoStar : ℝ) {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    steadyNormLead rhoStar lam ε =
      rhoStar * Real.sqrt (lam / (2 * Real.pi)) * ε ^ (-(1 / 2 : ℝ)) := by
  rw [steadyNormLead_def, show lam / (2 * Real.pi * ε) = (lam / (2 * Real.pi)) / ε by ring,
    Real.sqrt_div (by positivity), div_eq_mul_inv, Real.sqrt_eq_rpow ε, ← rpow_neg hε.le,
    mul_assoc]
private lemma sqrt_two_pi_div_lam_cube_mul_inv {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (2 * Real.pi / lam ^ 3) * Real.sqrt (lam ^ 3 / (2 * Real.pi)) = 1 := by
  rw [← Real.sqrt_mul (by positivity), show (2 * Real.pi / lam ^ 3) *
    (lam ^ 3 / (2 * Real.pi)) = 1 by field_simp [hlam.ne', Real.pi_pos.ne'], Real.sqrt_one]
private lemma integrableOn_comb_mul {f1 f2 g : ℝ → ℝ} (a b : ℝ)
    (h1 : IntegrableOn (fun u ↦ f1 u * g u) (Ioi 0))
    (h2 : IntegrableOn (fun u ↦ f2 u * g u) (Ioi 0)) :
    IntegrableOn (fun u ↦ (a * f1 u + b * f2 u) * g u) (Ioi 0) :=
  IntegrableOn.congr_fun (s := Ioi (0 : ℝ)) ((h1.const_mul a).add (h2.const_mul b))
    (fun u _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
private lemma integrableOn_steadyDensityLead_mul {g : ℝ → ℝ} (rhoStar : ℝ) {lam uStar ε : ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_poly : IsPolyBoundedOnIoi g uStar) :
    IntegrableOn (fun u ↦ steadyDensityLead rhoStar lam uStar ε u * g u) (Ioi 0) :=
  (integrableOn_mul_gaussKernel_Ioi hlam hε (hg_meas.const_mul (steadyNormLead rhoStar lam ε))
    (hg_poly.const_mul _)).congr_fun
    (fun u _ ↦ by dsimp only; rw [steadyDensityLead_def]; ring) measurableSet_Ioi
private lemma integrableOn_wkbjEta_mul {q g : ℝ → ℝ} {lam uStar ε : ℝ} (hlam : 0 < lam)
    (hε : 0 < ε) (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioi 0)))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hq_poly : IsPolyBoundedOnIoi q uStar) (hg_poly : IsPolyBoundedOnIoi g uStar) :
    IntegrableOn (fun u ↦ wkbjEta lam uStar ε q u * g u) (Ioi 0) :=
  (integrableOn_mul_gaussKernel_Ioi hlam hε
    ((hq_meas.mul hg_meas).const_mul (ε ^ (-(3 / 2 : ℝ)))) ((hq_poly.mul hg_poly).const_mul _)
    ).congr_fun (fun u _ ↦ by simp only [Pi.mul_apply, wkbjEta_def]; ring) measurableSet_Ioi
private lemma integral_steady_add_wkbjEta_mul {q g : ℝ → ℝ} (rhoStar : ℝ)
    {lam uStar ε A B : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Ioi 0)))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hq_poly : IsPolyBoundedOnIoi q uStar) (hg_poly : IsPolyBoundedOnIoi g uStar) :
    (∫ u in Ioi (0 : ℝ),
      (A * steadyDensityLead rhoStar lam uStar ε u + B * wkbjEta lam uStar ε q u) * g u) =
      A * (∫ u in Ioi (0 : ℝ), steadyDensityLead rhoStar lam uStar ε u * g u) +
        B * (∫ u in Ioi (0 : ℝ), wkbjEta lam uStar ε q u * g u) := by
  have hi1 := integrableOn_steadyDensityLead_mul rhoStar hlam hε hg_meas hg_poly
  have hi2 := integrableOn_wkbjEta_mul hlam hε hq_meas hg_meas hq_poly hg_poly
  rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
      show (A * steadyDensityLead rhoStar lam uStar ε u + B * wkbjEta lam uStar ε q u) * g u =
        A * (steadyDensityLead rhoStar lam uStar ε u * g u) +
          B * (wkbjEta lam uStar ε q u * g u) by ring,
    integral_add (hi1.const_mul A) (hi2.const_mul B), integral_const_mul, integral_const_mul]

/-- Exact Green–Lagrange and integration-by-parts identity on $(0, \infty)$ eliminating
$\eta_{22}$ against $\tilde{W}$ in favor of $\mathrm{d}\tilde{W}/\mathrm{d}u + F_0 - B_0$. -/
theorem secondHarmonic_adjoint_integral_eq {D0 nStar η η22 Wtilde : ℝ → ℝ}
    {ε lam uStar k c22 gp gpp alpha0 B0 F0 : ℝ}
    (hη22_cd : ∀ u > 0, ContDiffAt ℝ 2 η22 u) (hW_cd : ∀ u > 0, ContDiffAt ℝ 2 Wtilde u)
    (hnStar_diff : ∀ u > 0, DifferentiableAt ℝ nStar u)
    (hη_diff : ∀ u > 0, DifferentiableAt ℝ η u)
    (hη22_ode : ∀ u > 0, ε * iteratedDeriv 2 η22 u +
      deriv (fun u' ↦ lam * (u' - uStar) * η22 u') u - c22 * gp * deriv nStar u -
      4 * D0 u * k ^ 2 * η22 u = (1 / 2) * ((gpp / 2) * deriv nStar u + gp * deriv η u))
    (hW_ode : ∀ u > 0, ε * iteratedDeriv 2 Wtilde u - lam * (u - uStar) * deriv Wtilde u -
      4 * D0 u * k ^ 2 * Wtilde u = -alpha0 * u)
    (hint_η22 : IntegrableOn (fun u ↦ u * η22 u) (Ioi 0))
    (hint_lhs : IntegrableOn (fun u ↦
      ((c22 * gp + gpp / 4) * deriv nStar u + (gp / 2) * deriv η u) * Wtilde u) (Ioi 0))
    (hint_rhs : IntegrableOn (fun u ↦
      ((c22 * gp + gpp / 4) * nStar u + (gp / 2) * η u) * deriv Wtilde u) (Ioi 0))
    (hB0 : Tendsto (stateBoundaryPairing ε lam uStar η22 Wtilde) (𝓝[>] 0) (𝓝 B0))
    (hBtop : Tendsto (stateBoundaryPairing ε lam uStar η22 Wtilde) atTop (𝓝 0))
    (hF0 : Tendsto
      (fun u ↦ ((c22 * gp + gpp / 4) * nStar u + (gp / 2) * η u) * Wtilde u) (𝓝[>] 0) (𝓝 F0))
    (hFtop : Tendsto
      (fun u ↦ ((c22 * gp + gpp / 4) * nStar u + (gp / 2) * η u) * Wtilde u) atTop (𝓝 0)) :
    alpha0 * (∫ u in Ioi (0 : ℝ), u * η22 u) = (∫ u in Ioi (0 : ℝ),
      ((c22 * gp + gpp / 4) * nStar u + (gp / 2) * η u) * deriv Wtilde u) + F0 - B0 := by
  have h1_eq : EqOn (fun u ↦ (ε * iteratedDeriv 2 η22 u +
        deriv (fun u' ↦ lam * (u' - uStar) * η22 u') u - D0 u * (4 * k ^ 2) * η22 u) * Wtilde u)
      (fun u ↦ ((c22 * gp + gpp / 4) * deriv nStar u + (gp / 2) * deriv η u) * Wtilde u)
      (Ioi 0) := fun u hu ↦ by dsimp only; congr 1; linarith [hη22_ode u hu]
  have h2_eq : EqOn (fun u ↦ η22 u * (ε * iteratedDeriv 2 Wtilde u -
        lam * (u - uStar) * deriv Wtilde u - D0 u * (4 * k ^ 2) * Wtilde u))
      (fun u ↦ -alpha0 * (u * η22 u)) (Ioi 0) := fun u hu ↦ by
    dsimp only; rw [show ε * iteratedDeriv 2 Wtilde u - lam * (u - uStar) * deriv Wtilde u -
      D0 u * (4 * k ^ 2) * Wtilde u = -alpha0 * u by linarith [hW_ode u hu]]; ring
  have hgl := stateSpace_green_lagrange_Ioi (D0 := D0) (c := 4 * k ^ 2) hη22_cd hW_cd
    (IntegrableOn.congr_fun hint_lhs h1_eq.symm measurableSet_Ioi)
    (IntegrableOn.congr_fun (hint_η22.const_mul (-alpha0)) h2_eq.symm measurableSet_Ioi)
    hB0 hBtop
  rw [setIntegral_congr_fun measurableSet_Ioi h1_eq,
    setIntegral_congr_fun measurableSet_Ioi h2_eq, integral_const_mul] at hgl
  have hibp := integral_Ioi_of_hasDerivAt_nhdsGT (fun u hu ↦
    (((hnStar_diff u hu).hasDerivAt.const_mul (c22 * gp + gpp / 4)).fun_add
      ((hη_diff u hu).hasDerivAt.const_mul (gp / 2))).fun_mul
        ((hW_cd u hu).differentiableAt (by norm_num)).hasDerivAt)
    (hint_lhs.add hint_rhs) hF0 hFtop
  rw [integral_add hint_lhs hint_rhs, zero_sub] at hibp; linarith

/-- Exponential smallness as $\varepsilon \to 0^+$ ($\lambda > 0$, $u^* > 0$) of the boundary
remainder between $\alpha_0 \int_0^\infty u \eta_{22}$ and the $\mathrm{d}\tilde{W}/\mathrm{d}u$
adjoint integral for WKBJ profiles. -/
theorem isExpSmall_secondHarmonic_adjoint_integral {D0 c22 : ℝ → ℝ} {q s Wtilde : ℝ → ℝ → ℝ}
    {lam uStar rhoStar gp gpp alpha0 k p : ℝ} (hlam : 0 < lam) (huStar : 0 < uStar)
    (hq_cd : ∀ᶠ ε in 𝓝[>] 0, ∀ u ≥ 0, ContDiffAt ℝ 1 (q ε) u)
    (hs_cd : ∀ᶠ ε in 𝓝[>] 0, ∀ u ≥ 0, ContDiffAt ℝ 2 (s ε) u)
    (hW_cd : ∀ᶠ ε in 𝓝[>] 0, ∀ u ≥ 0, ContDiffAt ℝ 2 (Wtilde ε) u)
    (hq_poly : ∀ᶠ ε in 𝓝[>] 0, IsPolyBoundedOnIoi (q ε) uStar ∧
      IsPolyBoundedOnIoi (deriv (q ε)) uStar)
    (hs_poly : ∀ᶠ ε in 𝓝[>] 0, IsPolyBoundedOnIoi (s ε) uStar ∧
      IsPolyBoundedOnIoi (deriv (s ε)) uStar)
    (hW_poly : ∀ᶠ ε in 𝓝[>] 0, IsPolyBoundedOnIoi (Wtilde ε) uStar ∧
      IsPolyBoundedOnIoi (deriv (Wtilde ε)) uStar)
    (hη22_ode : ∀ᶠ ε in 𝓝[>] 0, ∀ u > 0, ε * iteratedDeriv 2 (wkbjEta22 lam uStar ε (s ε)) u +
      deriv (fun u' ↦ lam * (u' - uStar) * wkbjEta22 lam uStar ε (s ε) u') u -
      c22 ε * gp * deriv (steadyDensityLead rhoStar lam uStar ε) u -
      4 * D0 u * k ^ 2 * wkbjEta22 lam uStar ε (s ε) u =
      (1 / 2) * ((gpp / 2) * deriv (steadyDensityLead rhoStar lam uStar ε) u +
        gp * deriv (wkbjEta lam uStar ε (q ε)) u))
    (hW_ode : ∀ᶠ ε in 𝓝[>] 0, ∀ u > 0, ε * iteratedDeriv 2 (Wtilde ε) u -
      lam * (u - uStar) * deriv (Wtilde ε) u - 4 * D0 u * k ^ 2 * Wtilde ε u = -alpha0 * u)
    (hc22_bigO : c22 =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p))
    (hq0_bigO : (fun ε ↦ q ε 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p))
    (hs0_bigO : (fun ε ↦ s ε 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p))
    (hs1_bigO : (fun ε ↦ deriv (s ε) 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p))
    (hW0_bigO : (fun ε ↦ Wtilde ε 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p))
    (hW1_bigO : (fun ε ↦ deriv (Wtilde ε) 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p)) :
    IsExpSmall (fun ε ↦ (alpha0 * ∫ u in Ioi (0 : ℝ), u * wkbjEta22 lam uStar ε (s ε) u) -
      ∫ u in Ioi (0 : ℝ), ((c22 ε * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
        (gp / 2) * wkbjEta lam uStar ε (q ε) u) * deriv (Wtilde ε) u) := by
  have hrp : (fun ε : ℝ ↦ ε ^ p * ε ^ p) =ᶠ[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ (p + p) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact (rpow_add hε p p).symm
  have hK0 := isExpSmall_gaussKernel_at_zero hlam huStar
  let bExp (r : ℝ) {g : ℝ → ℝ} (hg : g =O[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ (p + p)) :=
    (isExpSmall_mul_bigO_rpow hK0 hg).mul_rpow r
  refine (((((bExp (-(1 / 2 : ℝ)) ((hc22_bigO.mul hW0_bigO).congr' EventuallyEq.rfl hrp)
      ).const_mul (gp * rhoStar * Real.sqrt (lam / (2 * Real.pi)))).add
    (((isExpSmall_mul_bigO_rpow hK0 hW0_bigO).mul_rpow (-(1 / 2 : ℝ))).const_mul
      ((gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi))))).add
    ((bExp (-(3 / 2 : ℝ)) ((hq0_bigO.mul hW0_bigO).congr' EventuallyEq.rfl hrp)).const_mul
      (gp / 2))).sub ((bExp (-(3 / 2 : ℝ))
        ((hs1_bigO.mul hW0_bigO).congr' EventuallyEq.rfl hrp)).sub
      (bExp (-(3 / 2 : ℝ)) ((hs0_bigO.mul hW1_bigO).congr' EventuallyEq.rfl hrp)))).congr ?_
  filter_upwards [self_mem_nhdsWithin, hq_cd, hs_cd, hW_cd, hq_poly, hs_poly, hW_poly, hη22_ode,
    hW_ode] with ε (hε : 0 < ε) hqc hsc hWc ⟨hqp, hq'p⟩ ⟨hsp, hs'p⟩ ⟨hWp, hW'p⟩ hη22e hWe
  have hη22_c2 : ∀ u ≥ 0, ContDiffAt ℝ 2 (wkbjEta22 lam uStar ε (s ε)) u := fun u hu ↦ by
    rw [funext (wkbjEta22_def lam uStar ε (s ε))]
    exact (contDiffAt_const.mul (hsc u hu)).mul (contDiff_gaussKernel lam uStar ε).contDiffAt
  have hq_meas := aestronglyMeasurable_of_contDiffAt fun u hu ↦ hqc u hu.le
  have hq'_meas := aestronglyMeasurable_deriv_of_contDiffAt_one fun u hu ↦ hqc u hu.le
  have hW_meas := aestronglyMeasurable_of_contDiffAt fun u hu ↦ hWc u hu.le
  have hW'_meas := aestronglyMeasurable_deriv_of_contDiffAt_one
    fun u hu ↦ (hWc u hu.le).of_le (by norm_num)
  have hsub_meas : AEStronglyMeasurable (fun u ↦ (u - uStar) ^ 1) (volume.restrict (Ioi 0)) :=
    ((continuous_id.sub (continuous_const (y := uStar))).pow 1).aestronglyMeasurable
  have hint_η22 : IntegrableOn (fun u ↦ u * wkbjEta22 lam uStar ε (s ε) u) (Ioi 0) :=
    (integrableOn_mul_gaussKernel_Ioi hlam hε ((continuous_id.aestronglyMeasurable.mul
        (aestronglyMeasurable_of_contDiffAt fun u hu ↦ hsc u hu.le)).const_mul
        (ε ^ (-(5 / 2 : ℝ))))
      (((IsPolyBoundedOnIoi.id uStar).mul hsp).const_mul _)).congr_fun
      (fun u _ ↦ by simp only [Pi.mul_apply, id_eq, wkbjEta22_def]; ring) measurableSet_Ioi
  have hiL1 : IntegrableOn
      (fun u ↦ deriv (steadyDensityLead rhoStar lam uStar ε) u * Wtilde ε u) (Ioi 0) :=
    (integrableOn_mul_gaussKernel_Ioi hlam hε ((hsub_meas.mul hW_meas).const_mul
        (-ε ^ (-(3 / 2 : ℝ)) * rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi))))
      (((IsPolyBoundedOnIoi.sub_pow 1 uStar).mul hWp).const_mul _)).congr_fun (fun u _ ↦ by
        simp only [Pi.mul_apply, deriv_steadyDensityLead rhoStar hlam hε uStar u, pow_one]
        ring) measurableSet_Ioi
  have hiL2 : IntegrableOn
      (fun u ↦ deriv (wkbjEta lam uStar ε (q ε)) u * Wtilde ε u) (Ioi 0) :=
    (integrableOn_mul_gaussKernel_Ioi hlam hε
      ((((hq'_meas.const_mul ε).sub ((hsub_meas.mul hq_meas).const_mul lam)).mul hW_meas
        ).const_mul (ε ^ (-(5 / 2 : ℝ))))
      ((((hq'p.const_mul ε).sub (((IsPolyBoundedOnIoi.sub_pow 1 uStar).mul hqp).const_mul lam)
        ).mul hWp).const_mul _)).congr_fun (fun u (hu : 0 < u) ↦ by
        simp only [Pi.sub_apply, Pi.mul_apply,
          deriv_wkbjEta_eq_rpow_five_halves hε ((hqc u hu.le).differentiableAt one_ne_zero),
          pow_one]; ring) measurableSet_Ioi
  have hint_lhs := integrableOn_comb_mul (c22 ε * gp + gpp / 4) (gp / 2) hiL1 hiL2
  have hint_rhs := integrableOn_comb_mul (c22 ε * gp + gpp / 4) (gp / 2)
    (integrableOn_steadyDensityLead_mul rhoStar hlam hε hW'_meas hW'p)
    (integrableOn_wkbjEta_mul hlam hε hq_meas hW'_meas hqp hW'p)
  have hB_cont0 : ContinuousAt
      (stateBoundaryPairing ε lam uStar (wkbjEta22 lam uStar ε (s ε)) (Wtilde ε)) 0 := by
    have hs1 : ContDiffAt ℝ 1 (deriv (wkbjEta22 lam uStar ε (s ε))) 0 := by
      simpa only [iteratedDeriv_one] using (hη22_c2 0 le_rfl).derivWithin (m := 1) (by norm_num)
    have hW1 : ContDiffAt ℝ 1 (deriv (Wtilde ε)) 0 := by
      simpa only [iteratedDeriv_one] using (hWc 0 le_rfl).derivWithin (m := 1) (by norm_num)
    rw [stateBoundaryPairing_def]; exact (((continuousAt_const.mul hs1.continuousAt).add
      ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul
        (hη22_c2 0 le_rfl).continuousAt)).mul (hWc 0 le_rfl).continuousAt).sub
      ((continuousAt_const.mul (hη22_c2 0 le_rfl).continuousAt).mul hW1.continuousAt)
  have hpow53 : ε * ε ^ (-(5 / 2 : ℝ)) = ε ^ (-(3 / 2 : ℝ)) := by
    nth_rw 1 [← rpow_one ε]; rw [← rpow_add hε]; norm_num
  have hB_top : Tendsto
      (stateBoundaryPairing ε lam uStar (wkbjEta22 lam uStar ε (s ε)) (Wtilde ε))
      atTop (𝓝 0) := by
    have htsub := (tendsto_gaussKernel_mul_atTop hlam hε
      ((hs'p.mul hWp).const_mul (ε ^ (-(3 / 2 : ℝ))))).sub
      (tendsto_gaussKernel_mul_atTop hlam hε ((hsp.mul hW'p).const_mul (ε ^ (-(3 / 2 : ℝ)))))
    rw [sub_zero] at htsub; refine htsub.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
    rw [stateBoundaryPairing_apply,
      wkbjEta22_stateFlux hε ((hsc u hu.le).differentiableAt (by norm_num)), wkbjEta22_apply]
    linear_combination (s ε u * gaussKernel lam uStar ε u * deriv (Wtilde ε) u) * hpow53
  let F_fn : ℝ → ℝ := fun u ↦
    ((c22 ε * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
      (gp / 2) * wkbjEta lam uStar ε (q ε) u) * Wtilde ε u
  have hF_cont0 : ContinuousAt F_fn 0 := by
    rw [show F_fn = fun u ↦ ((c22 ε * gp + gpp / 4) * (steadyNormLead rhoStar lam ε *
        gaussKernel lam uStar ε u) + (gp / 2) * (ε ^ (-(3 / 2 : ℝ)) * q ε u *
        gaussKernel lam uStar ε u)) * Wtilde ε u by
      ext u; dsimp only [F_fn]; rw [steadyDensityLead_def, wkbjEta_def]]
    have hK_c : ContinuousAt (gaussKernel lam uStar ε) 0 :=
      (continuous_gaussKernel lam uStar ε).continuousAt
    exact ((continuousAt_const.mul (continuousAt_const.mul hK_c)).add (continuousAt_const.mul
      ((continuousAt_const.mul (hqc 0 le_rfl).continuousAt).mul hK_c))).mul
      (hWc 0 le_rfl).continuousAt
  have hadj := secondHarmonic_adjoint_integral_eq
    (nStar := steadyDensityLead rhoStar lam uStar ε) (fun u hu ↦ hη22_c2 u hu.le)
    (fun u hu ↦ hWc u hu.le) (fun u _ ↦ by
      rw [funext (steadyDensityLead_def rhoStar lam uStar ε)]
      exact ((hasDerivAt_gaussKernel lam uStar ε u).const_mul _).differentiableAt)
    (fun u hu ↦ by
      rw [funext (wkbjEta_def lam uStar ε (q ε))]
      exact ((differentiableAt_const _).mul ((hqc u hu.le).differentiableAt one_ne_zero)).mul
        (hasDerivAt_gaussKernel lam uStar ε u).differentiableAt)
    hη22e hWe hint_η22 hint_lhs hint_rhs (hB_cont0.tendsto.mono_left nhdsWithin_le_nhds) hB_top
    (hF_cont0.tendsto.mono_left nhdsWithin_le_nhds) ((tendsto_gaussKernel_mul_atTop hlam hε
      (((IsPolyBoundedOnIoi.const ((c22 ε * gp + gpp / 4) * steadyNormLead rhoStar lam ε)
        uStar).add (hqp.const_mul ((gp / 2) * ε ^ (-(3 / 2 : ℝ))))).mul hWp)).congr'
      (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u _
          rw [steadyDensityLead_def, wkbjEta_def]; ring))
  have hsub_adj : (alpha0 * ∫ u in Ioi (0 : ℝ), u * wkbjEta22 lam uStar ε (s ε) u) -
      ∫ u in Ioi (0 : ℝ), ((c22 ε * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
        (gp / 2) * wkbjEta lam uStar ε (q ε) u) * deriv (Wtilde ε) u =
      F_fn 0 - stateBoundaryPairing ε lam uStar (wkbjEta22 lam uStar ε (s ε)) (Wtilde ε) 0 := by
    linarith
  rw [hsub_adj]; dsimp only [F_fn]; rw [steadyDensityLead_def,
    steadyNormLead_eq_rpow rhoStar hlam hε, wkbjEta_def, stateBoundaryPairing_apply,
    wkbjEta22_stateFlux hε ((hsc 0 le_rfl).differentiableAt (by norm_num)), wkbjEta22_apply]
  linear_combination -(s ε 0 * gaussKernel lam uStar ε 0 * deriv (Wtilde ε) 0) * hpow53

/-- Asymptotic discrepancy at constant positive motility $\mathcal{D}_0(u) \equiv D_{0*} > 0$:
explicit polynomial profiles solve the exact $\varepsilon$-dependent ODEs on $\mathbb{R}$ for
every $\varepsilon > 0$, yet omitting $\mathrm{d}\tilde{W}/\mathrm{d}u$ replaces
$\updown{\tilde{W}}{0}{1}$ by $\updown{\tilde{W}}{0}{0}$ plus a quadratic-$g_c'$ term in the
$\varepsilon \to 0^+$ limit, yielding strict inequality for all small $\varepsilon > 0$. -/
theorem secondHarmonic_unprimed_integral_ne {D0Star lam uStar k alpha0 rhoStar gp gpp c22 : ℝ}
    (hD0 : 0 < D0Star) (hlam : 0 < lam) (huStar : 0 < uStar) (hk : k ≠ 0)
    (hne : (c22 * gp + gpp / 4) * rhoStar * (alpha0 / (4 * D0Star * k ^ 2 + lam)) ≠
      (c22 * gp + gpp / 4) * rhoStar * (alpha0 * uStar / (4 * D0Star * k ^ 2)) +
        rhoStar * gp ^ 2 * alpha0 / (2 * (D0Star * k ^ 2 + lam) * (4 * D0Star * k ^ 2 + lam))) :
    ∃ (q Wtilde : ℝ → ℝ) (s : ℝ → ℝ → ℝ),
      (∀ u : ℝ, Wtilde u = alpha0 * uStar / (4 * D0Star * k ^ 2) +
        (alpha0 / (4 * D0Star * k ^ 2 + lam)) * (u - uStar)) ∧
      ContDiff ℝ ⊤ q ∧ ContDiff ℝ ⊤ Wtilde ∧ (∀ ε : ℝ, ContDiff ℝ ⊤ (s ε)) ∧
      IsPolyBoundedOnIoi q uStar ∧ IsPolyBoundedOnIoi (deriv q) uStar ∧
      IsPolyBoundedOnIoi Wtilde uStar ∧ IsPolyBoundedOnIoi (deriv Wtilde) uStar ∧
      (∀ ε > 0, IsPolyBoundedOnIoi (s ε) uStar ∧ IsPolyBoundedOnIoi (deriv (s ε)) uStar) ∧
      (∀ ε > 0, Tendsto (fun u ↦ ε * deriv (wkbjEta lam uStar ε q) u +
        lam * (u - uStar) * wkbjEta lam uStar ε q u) atTop (𝓝 0)) ∧
      IsExpSmall (fun ε ↦ ε * deriv (wkbjEta lam uStar ε q) 0 +
        lam * (0 - uStar) * wkbjEta lam uStar ε q 0) ∧
      (∀ ε > 0, Tendsto (fun u ↦ ε * deriv (wkbjEta22 lam uStar ε (s ε)) u +
        lam * (u - uStar) * wkbjEta22 lam uStar ε (s ε) u) atTop (𝓝 0)) ∧
      IsExpSmall (fun ε ↦ ε * deriv (wkbjEta22 lam uStar ε (s ε)) 0 +
        lam * (0 - uStar) * wkbjEta22 lam uStar ε (s ε) 0) ∧
      (∀ ε > 0, ∀ u : ℝ, ε * iteratedDeriv 2 (wkbjEta lam uStar ε q) u +
        deriv (fun u' ↦ lam * (u' - uStar) * wkbjEta lam uStar ε q u') u -
        D0Star * k ^ 2 * wkbjEta lam uStar ε q u =
        gp * deriv (steadyDensityLead rhoStar lam uStar ε) u) ∧
      (∀ ε > 0, ∀ u : ℝ, ε * iteratedDeriv 2 Wtilde u -
        lam * (u - uStar) * deriv Wtilde u - 4 * D0Star * k ^ 2 * Wtilde u = -alpha0 * u) ∧
      (∀ ε > 0, ∀ u : ℝ, ε * iteratedDeriv 2 (wkbjEta22 lam uStar ε (s ε)) u +
        deriv (fun u' ↦ lam * (u' - uStar) * wkbjEta22 lam uStar ε (s ε) u') u -
        c22 * gp * deriv (steadyDensityLead rhoStar lam uStar ε) u -
        4 * D0Star * k ^ 2 * wkbjEta22 lam uStar ε (s ε) u =
        (1 / 2) * ((gpp / 2) * deriv (steadyDensityLead rhoStar lam uStar ε) u +
          gp * deriv (wkbjEta lam uStar ε q) u)) ∧
      (∀ᶠ ε in 𝓝[>] 0,
        IntegrableOn (fun u ↦ u * wkbjEta22 lam uStar ε (s ε) u) (Ioi (0 : ℝ)) ∧
        IntegrableOn (fun u ↦ ((c22 * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
          (gp / 2) * wkbjEta lam uStar ε q u) * Wtilde u) (Ioi (0 : ℝ))) ∧
      Tendsto (fun ε ↦ alpha0 * ∫ u in Ioi (0 : ℝ), u * wkbjEta22 lam uStar ε (s ε) u)
        (𝓝[>] 0) (𝓝 ((c22 * gp + gpp / 4) * rhoStar * (alpha0 / (4 * D0Star * k ^ 2 + lam)))) ∧
      Tendsto (fun ε ↦ ∫ u in Ioi (0 : ℝ),
          ((c22 * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
            (gp / 2) * wkbjEta lam uStar ε q u) * Wtilde u) (𝓝[>] 0)
        (𝓝 ((c22 * gp + gpp / 4) * rhoStar * (alpha0 * uStar / (4 * D0Star * k ^ 2)) +
          rhoStar * gp ^ 2 * alpha0 /
            (2 * (D0Star * k ^ 2 + lam) * (4 * D0Star * k ^ 2 + lam)))) ∧
      (∀ᶠ ε in 𝓝[>] 0, alpha0 * (∫ u in Ioi (0 : ℝ), u * wkbjEta22 lam uStar ε (s ε) u) ≠
        ∫ u in Ioi (0 : ℝ), ((c22 * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
          (gp / 2) * wkbjEta lam uStar ε q u) * Wtilde u) := by
  let a1 := rhoStar * gp * Real.sqrt (lam ^ 3 / (2 * Real.pi)) / (D0Star * k ^ 2 + lam)
  let w0 := alpha0 * uStar / (4 * D0Star * k ^ 2); let w1 := alpha0 / (4 * D0Star * k ^ 2 + lam)
  let b2 := (1 / 2 : ℝ) * gp * lam * a1 / (4 * D0Star * k ^ 2 + 2 * lam)
  let b0 := (2 * b2 - (gp / 2) * a1) / (4 * D0Star * k ^ 2)
  let b1 := rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4) /
    (4 * D0Star * k ^ 2 + lam)
  let q : ℝ → ℝ := fun u ↦ a1 * (u - uStar); let Wtilde : ℝ → ℝ := fun u ↦ w0 + w1 * (u - uStar)
  let s : ℝ → ℝ → ℝ := fun ε u ↦ b2 * (u - uStar) ^ 2 + ε * (b0 + b1 * (u - uStar))
  refine ⟨q, Wtilde, s, fun _ ↦ rfl, ?_⟩; have hk2 := sq_pos_of_ne_zero hk
  have hden_q : 0 < D0Star * k ^ 2 + lam := by positivity
  have hden_40 : 0 < 4 * D0Star * k ^ 2 := by positivity
  have hden_41 : 0 < 4 * D0Star * k ^ 2 + lam := by positivity
  have hden_42 : 0 < 4 * D0Star * k ^ 2 + 2 * lam := by positivity
  have hq_cd : ContDiff ℝ ⊤ q := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hW_cd : ContDiff ℝ ⊤ Wtilde :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hs_cd : ∀ ε : ℝ, ContDiff ℝ ⊤ (s ε) := fun ε ↦
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)).add (contDiff_const.mul
      (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have hq_d1 : ∀ u : ℝ, deriv q u = a1 := fun u ↦
    ((((hasDerivAt_id' u).sub_const uStar).const_mul a1).deriv).trans (mul_one a1)
  have hq_d2 : ∀ u : ℝ, iteratedDeriv 2 q u = 0 := fun u ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hq_d1, deriv_const]
  have hW_d1 : ∀ u : ℝ, deriv Wtilde u = w1 := fun u ↦ (((hasDerivAt_const u w0).fun_add
    (((hasDerivAt_id' u).sub_const uStar).const_mul w1)).deriv).trans (by ring)
  have hW_d2 : ∀ u : ℝ, iteratedDeriv 2 Wtilde u = 0 := fun u ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hW_d1, deriv_const]
  have hs_d1 : ∀ ε u : ℝ, deriv (s ε) u = 2 * b2 * (u - uStar) + ε * b1 := fun ε u ↦
    (((((hasDerivAt_id' u).sub_const uStar).pow 2).const_mul b2).fun_add (((hasDerivAt_const u
      b0).fun_add (((hasDerivAt_id' u).sub_const uStar).const_mul b1)).const_mul ε)).deriv.trans
      (by ring)
  have hs_d2 : ∀ ε u : ℝ, iteratedDeriv 2 (s ε) u = 2 * b2 := fun ε u ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext (hs_d1 ε)]
    exact ((((hasDerivAt_id' u).sub_const uStar).const_mul (2 * b2)).fun_add
      (hasDerivAt_const u (ε * b1))).deriv.trans (by ring)
  have hode_W : ∀ ε > 0, ∀ u : ℝ, ε * iteratedDeriv 2 Wtilde u -
      lam * (u - uStar) * deriv Wtilde u - 4 * D0Star * k ^ 2 * Wtilde u = -alpha0 * u :=
    fun _ _ u ↦ by
      rw [hW_d2 u, hW_d1 u]; dsimp only [Wtilde, w0, w1]
      field_simp [hden_40.ne', hden_41.ne']; ring
  have hode_s : ∀ ε > 0, ∀ u : ℝ, ε * iteratedDeriv 2 (wkbjEta22 lam uStar ε (s ε)) u +
      deriv (fun u' ↦ lam * (u' - uStar) * wkbjEta22 lam uStar ε (s ε) u') u -
      c22 * gp * deriv (steadyDensityLead rhoStar lam uStar ε) u -
      4 * D0Star * k ^ 2 * wkbjEta22 lam uStar ε (s ε) u =
      (1 / 2) * ((gpp / 2) * deriv (steadyDensityLead rhoStar lam uStar ε) u +
        gp * deriv (wkbjEta lam uStar ε q) u) := fun ε hε u ↦ by
    rw [wkbjEta22_ode_iff (D0 := fun _ ↦ D0Star) hlam hε ((hs_cd ε).contDiffAt.of_le le_top)
      (hq_cd.contDiffAt.differentiableAt (by simp)), hs_d2 ε u, hs_d1 ε u, hq_d1 u]
    dsimp only [s, q, a1, b0, b1, b2]; field_simp [hden_40.ne', hden_41.ne', hden_42.ne']; ring
  have hlin_bigO0 : ∀ c d : ℝ,
      (fun ε : ℝ ↦ c + ε * d) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ)) := fun c d ↦
    IsBigO.of_bound (|c| + |d|) (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
        ε (hε : 0 < ε) (h1 : ε < 1)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, rpow_zero, abs_one, mul_one]
      have habs : |c + ε * d| ≤ |c| + |ε| * |d| := (abs_add_le _ _).trans (by rw [abs_mul])
      rw [abs_of_pos hε] at habs; nlinarith [abs_nonneg d])
  have hsub1 := IsPolyBoundedOnIoi.sub_pow 1 uStar
  have hq_poly : IsPolyBoundedOnIoi q uStar ∧ IsPolyBoundedOnIoi (deriv q) uStar :=
    ⟨isPolyBoundedOnIoi_congr (hsub1.const_mul a1) fun u _ ↦ by dsimp only [q]; ring,
     by rw [funext hq_d1]; exact IsPolyBoundedOnIoi.const a1 uStar⟩
  have hW_poly : IsPolyBoundedOnIoi Wtilde uStar ∧ IsPolyBoundedOnIoi (deriv Wtilde) uStar :=
    ⟨isPolyBoundedOnIoi_congr ((IsPolyBoundedOnIoi.const w0 uStar).add (hsub1.const_mul w1))
       fun u _ ↦ by dsimp only [Wtilde]; ring,
     by rw [funext hW_d1]; exact IsPolyBoundedOnIoi.const w1 uStar⟩
  have hs_poly_all : ∀ ε : ℝ,
      IsPolyBoundedOnIoi (s ε) uStar ∧ IsPolyBoundedOnIoi (deriv (s ε)) uStar := fun ε ↦
    ⟨isPolyBoundedOnIoi_congr (((IsPolyBoundedOnIoi.sub_pow 2 uStar).const_mul b2).add
       (((IsPolyBoundedOnIoi.const b0 uStar).add (hsub1.const_mul b1)).const_mul ε))
       fun u _ ↦ by dsimp only [s]; ring,
     by rw [funext (hs_d1 ε)]; exact isPolyBoundedOnIoi_congr ((hsub1.const_mul (2 * b2)).add
          (IsPolyBoundedOnIoi.const (ε * b1) uStar)) fun u _ ↦ by ring⟩
  have hs_poly : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsPolyBoundedOnIoi (s ε) uStar ∧ IsPolyBoundedOnIoi (deriv (s ε)) uStar :=
    Eventually.of_forall hs_poly_all
  have hexp_adj := isExpSmall_secondHarmonic_adjoint_integral (D0 := fun _ ↦ D0Star)
    (c22 := fun _ ↦ c22) (q := fun _ ↦ q) (s := s) (Wtilde := fun _ ↦ Wtilde) (p := 0)
    hlam huStar (Eventually.of_forall fun _ _ _ ↦ hq_cd.contDiffAt.of_le le_top)
    (Eventually.of_forall fun ε _ _ ↦ (hs_cd ε).contDiffAt.of_le le_top)
    (Eventually.of_forall fun _ _ _ ↦ hW_cd.contDiffAt.of_le le_top)
    (Eventually.of_forall fun _ ↦ hq_poly) hs_poly (Eventually.of_forall fun _ ↦ hW_poly)
    (by filter_upwards [self_mem_nhdsWithin] with ε hε u _; exact hode_s ε hε u)
    (by filter_upwards [self_mem_nhdsWithin] with ε hε u _; exact hode_W ε hε u)
    (by simpa using hlin_bigO0 c22 0) (by simpa using hlin_bigO0 (q 0) 0) (hlin_bigO0 _ _)
    (by rw [show (fun ε ↦ deriv (s ε) 0) = fun ε ↦ 2 * b2 * (0 - uStar) + ε * b1 from
          funext fun ε ↦ hs_d1 ε 0]; exact hlin_bigO0 _ _)
    (by simpa using hlin_bigO0 (Wtilde 0) 0)
    (by rw [show (fun _ : ℝ ↦ deriv Wtilde 0) = fun _ ↦ w1 from funext fun _ ↦ hW_d1 0]
        simpa using hlin_bigO0 w1 0)
  have hodd_exp : IsExpSmall (fun ε ↦ ∫ u in Ioi (0 : ℝ), wkbjEta lam uStar ε q u * w1) := by
    refine (((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 1).mul_rpow
      (-(3 / 2 : ℝ))).const_mul (a1 * w1)).congr ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    rw [integral_sub_pow_gaussKernel_of_odd lam uStar ε odd_one, sub_zero,
      show (fun u ↦ wkbjEta lam uStar ε q u * w1) = fun u ↦
        (a1 * w1 * ε ^ (-(3 / 2 : ℝ))) * ((u - uStar) ^ 1 * gaussKernel lam uStar ε u) by
        ext u; rw [wkbjEta_def, pow_one]; dsimp only [q]; ring,
      integral_const_mul]; ring
  have ht_rhs_primed : Tendsto (fun ε ↦ ∫ u in Ioi (0 : ℝ),
      ((c22 * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
        (gp / 2) * wkbjEta lam uStar ε q u) * deriv Wtilde u)
      (𝓝[>] 0) (𝓝 ((c22 * gp + gpp / 4) * rhoStar * w1)) := by
    have ht12 := ((tendsto_integral_steadyDensityLead_mul rhoStar hlam huStar continuous_const
      (IsPolyBoundedOnIoi.const w1 uStar)).const_mul (c22 * gp + gpp / 4)).add
      (hodd_exp.tendsto_zero.const_mul (gp / 2))
    rw [mul_zero, add_zero, ← mul_assoc] at ht12; refine ht12.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [funext hW_d1, (integral_steady_add_wkbjEta_mul rhoStar hlam hε
      hq_cd.continuous.aestronglyMeasurable aestronglyMeasurable_const
      hq_poly.1 (IsPolyBoundedOnIoi.const w1 uStar)).symm]
  have ht_true : Tendsto
      (fun ε ↦ alpha0 * ∫ u in Ioi (0 : ℝ), u * wkbjEta22 lam uStar ε (s ε) u)
      (𝓝[>] 0) (𝓝 ((c22 * gp + gpp / 4) * rhoStar * w1)) := by
    simpa using hexp_adj.tendsto_zero.add ht_rhs_primed
  have ht_unprimed : Tendsto (fun ε ↦ ∫ u in Ioi (0 : ℝ),
      ((c22 * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
        (gp / 2) * wkbjEta lam uStar ε q u) * Wtilde u) (𝓝[>] 0)
      (𝓝 ((c22 * gp + gpp / 4) * rhoStar * w0 + rhoStar * gp ^ 2 * alpha0 /
        (2 * (D0Star * k ^ 2 + lam) * (4 * D0Star * k ^ 2 + lam)))) := by
    have ht1 := (tendsto_integral_steadyDensityLead_mul rhoStar hlam huStar hW_cd.continuous
      hW_poly.1).const_mul (c22 * gp + gpp / 4)
    rw [show Wtilde uStar = w0 by dsimp only [Wtilde]; ring, ← mul_assoc] at ht1
    let ϕ₀ : ℝ → ℝ := fun u ↦ q u * Wtilde u
    have hϕ₀_2 : iteratedDeriv 2 ϕ₀ uStar = 2 * a1 * w1 := by
      have hd1 : ∀ u : ℝ, deriv ϕ₀ u = a1 * w0 + 2 * a1 * w1 * (u - uStar) := fun u ↦
        ((((hasDerivAt_id' u).sub_const uStar).const_mul a1).fun_mul ((hasDerivAt_const u w0
          ).fun_add (((hasDerivAt_id' u).sub_const uStar).const_mul w1))).deriv.trans (by ring)
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
      exact ((hasDerivAt_const uStar (a1 * w0)).fun_add (((hasDerivAt_id' uStar).sub_const
        uStar).const_mul (2 * a1 * w1))).deriv.trans (by ring)
    have hlap := (((laplace_Ioi_rpow_neg_three_halves hlam huStar
      ((hq_cd.contDiffAt.of_le le_top).mul (hW_cd.contDiffAt.of_le le_top))
      (contDiffAt_const (c := (0 : ℝ)))
      ((hq_cd.continuous.mul hW_cd.continuous).aestronglyMeasurable)
      aestronglyMeasurable_const (hq_poly.1.mul hW_poly.1) (IsPolyBoundedOnIoi.const 0 uStar)
      (by dsimp only [q]; simp)).const_mul_left (gp / 2)).trans_tendsto
      (tendsto_id.mono_left nhdsWithin_le_nhds)).add_const (rhoStar * gp ^ 2 * alpha0 /
        (2 * (D0Star * k ^ 2 + lam) * (4 * D0Star * k ^ 2 + lam))); rw [zero_add] at hlap
    have hlim2 : (gp / 2) * (Real.sqrt (2 * Real.pi / lam ^ 3) *
          (iteratedDeriv 2 ϕ₀ uStar / 2) + Real.sqrt (2 * Real.pi / lam) * 0) =
        rhoStar * gp ^ 2 * alpha0 /
          (2 * (D0Star * k ^ 2 + lam) * (4 * D0Star * k ^ 2 + lam)) := by
      rw [hϕ₀_2, mul_zero, add_zero]; dsimp only [a1, w1]; field_simp [hden_q.ne', hden_41.ne']
      linear_combination (rhoStar * gp ^ 2 * alpha0) * sqrt_two_pi_div_lam_cube_mul_inv hlam
    refine (ht1.add hlap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hint_eq : (∫ u in Ioi (0 : ℝ), wkbjEta lam uStar ε q u * Wtilde u) =
        ε ^ (-(3 / 2 : ℝ)) * ∫ u in Ioi 0, (ϕ₀ u + ε * 0) * gaussKernel lam uStar ε u := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        dsimp only [ϕ₀]; rw [wkbjEta_def]; ring
    dsimp only [ϕ₀] at hint_eq hlim2
    rw [integral_steady_add_wkbjEta_mul rhoStar hlam hε hq_cd.continuous.aestronglyMeasurable
      hW_cd.continuous.aestronglyMeasurable hq_poly.1 hW_poly.1, ← hint_eq, mul_sub, hlim2]; ring
  have hflux_q_top : ∀ ε > 0, Tendsto (fun u ↦ ε * deriv (wkbjEta lam uStar ε q) u +
      lam * (u - uStar) * wkbjEta lam uStar ε q u) atTop (𝓝 0) := fun ε hε ↦
    tendsto_wkbjEta_stateFlux_atTop hlam hε
      (fun u _ ↦ (hq_cd.differentiable (by simp)).differentiableAt) hq_poly.2
  have hflux_q_zero : IsExpSmall (fun ε ↦ ε * deriv (wkbjEta lam uStar ε q) 0 +
      lam * (0 - uStar) * wkbjEta lam uStar ε q 0) :=
    isExpSmall_wkbjEta_stateFlux_zero hlam huStar
      ((hq_cd.differentiable (by simp)).differentiableAt)
  have hflux_s_top : ∀ ε > 0, Tendsto (fun u ↦ ε * deriv (wkbjEta22 lam uStar ε (s ε)) u +
      lam * (u - uStar) * wkbjEta22 lam uStar ε (s ε) u) atTop (𝓝 0) := fun ε hε ↦
    tendsto_wkbjEta22_stateFlux_atTop hlam hε
      (fun u _ ↦ ((hs_cd ε).differentiable (by simp)).differentiableAt) (hs_poly_all ε).2
  have hflux_s_zero : IsExpSmall (fun ε ↦ ε * deriv (wkbjEta22 lam uStar ε (s ε)) 0 +
      lam * (0 - uStar) * wkbjEta22 lam uStar ε (s ε) 0) :=
    isExpSmall_wkbjEta22_stateFlux_zero_family (p := 0) (s := s) hlam huStar
      (Eventually.of_forall fun ε ↦ ((hs_cd ε).differentiable (by simp)).differentiableAt)
      (by rw [show (fun ε ↦ deriv (s ε) 0) = fun ε ↦ 2 * b2 * (0 - uStar) + ε * b1 from
            funext fun ε ↦ hs_d1 ε 0]; exact hlin_bigO0 _ _)
  have hint_ev : ∀ᶠ ε in 𝓝[>] 0,
      IntegrableOn (fun u ↦ u * wkbjEta22 lam uStar ε (s ε) u) (Ioi (0 : ℝ)) ∧
      IntegrableOn (fun u ↦ ((c22 * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
        (gp / 2) * wkbjEta lam uStar ε q u) * Wtilde u) (Ioi (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ⟨(integrableOn_mul_gaussKernel_Ioi hlam hε
        ((continuous_id.aestronglyMeasurable.mul (hs_cd ε).continuous.aestronglyMeasurable
          ).const_mul (ε ^ (-(5 / 2 : ℝ))))
        (((IsPolyBoundedOnIoi.id uStar).mul (hs_poly_all ε).1).const_mul _)).congr_fun
        (fun u _ ↦ by simp only [Pi.mul_apply, id_eq, wkbjEta22_def]; ring) measurableSet_Ioi,
      integrableOn_comb_mul (c22 * gp + gpp / 4) (gp / 2)
        (integrableOn_steadyDensityLead_mul rhoStar hlam hε
          hW_cd.continuous.aestronglyMeasurable hW_poly.1)
        (integrableOn_wkbjEta_mul hlam hε hq_cd.continuous.aestronglyMeasurable
          hW_cd.continuous.aestronglyMeasurable hq_poly.1 hW_poly.1)⟩
  refine ⟨hq_cd, hW_cd, hs_cd, hq_poly.1, hq_poly.2, hW_poly.1, hW_poly.2,
    fun ε _ ↦ hs_poly_all ε, hflux_q_top, hflux_q_zero, hflux_s_top, hflux_s_zero,
    fun ε hε u ↦ by
      rw [wkbjEta_eq_deriv_steadyDensityLead_iff (D0 := fun _ ↦ D0Star) hlam hε
        (hq_cd.contDiffAt.of_le le_top), hq_d2 u, hq_d1 u]
      dsimp only [q, a1]; field_simp [hden_q.ne']; ring,
    hode_W, hode_s, hint_ev, ht_true, ht_unprimed, ?_⟩
  filter_upwards [(ht_true.sub ht_unprimed).eventually
    (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne))] with ε hsub h_eq
  exact hsub (sub_eq_zero.mpr h_eq)

/-- Concrete standing-assumption counterexample to the unprimed second-harmonic adjoint relation
with strictly positive parameters, uniform ($k = 0$) stability
$0 < g_c' < \lambda \beta / (\alpha_0 \rho^*)$, smooth polynomially bounded WKBJ profiles
satisfying state-space no-flux boundary conditions and integrability on $(0, \infty)$, and
distinct finite $\varepsilon \to 0^+$ limits. -/
theorem exists_secondHarmonic_unprimed_counterexample :
    ∃ (D0Star Dc beta lam uStar k alpha0 rhoStar gp gpp c22 : ℝ)
      (q Wtilde : ℝ → ℝ) (s : ℝ → ℝ → ℝ),
      0 < D0Star ∧ 0 < Dc ∧ 0 < beta ∧ 0 < lam ∧ 0 < uStar ∧ k ≠ 0 ∧
      0 < alpha0 ∧ 0 < rhoStar ∧ 0 < gp ∧ gp < lam * beta / (alpha0 * rhoStar) ∧
      (∀ u : ℝ, Wtilde u = alpha0 * uStar / (4 * D0Star * k ^ 2) +
        (alpha0 / (4 * D0Star * k ^ 2 + lam)) * (u - uStar)) ∧
      ContDiff ℝ ⊤ q ∧ ContDiff ℝ ⊤ Wtilde ∧ (∀ ε : ℝ, ContDiff ℝ ⊤ (s ε)) ∧
      IsPolyBoundedOnIoi q uStar ∧ IsPolyBoundedOnIoi (deriv q) uStar ∧
      IsPolyBoundedOnIoi Wtilde uStar ∧ IsPolyBoundedOnIoi (deriv Wtilde) uStar ∧
      (∀ ε > 0, IsPolyBoundedOnIoi (s ε) uStar ∧ IsPolyBoundedOnIoi (deriv (s ε)) uStar) ∧
      (∀ ε > 0, Tendsto (fun u ↦ ε * deriv (wkbjEta lam uStar ε q) u +
        lam * (u - uStar) * wkbjEta lam uStar ε q u) atTop (𝓝 0)) ∧
      IsExpSmall (fun ε ↦ ε * deriv (wkbjEta lam uStar ε q) 0 +
        lam * (0 - uStar) * wkbjEta lam uStar ε q 0) ∧
      (∀ ε > 0, Tendsto (fun u ↦ ε * deriv (wkbjEta22 lam uStar ε (s ε)) u +
        lam * (u - uStar) * wkbjEta22 lam uStar ε (s ε) u) atTop (𝓝 0)) ∧
      IsExpSmall (fun ε ↦ ε * deriv (wkbjEta22 lam uStar ε (s ε)) 0 +
        lam * (0 - uStar) * wkbjEta22 lam uStar ε (s ε) 0) ∧
      (∀ ε > 0, ∀ u : ℝ, ε * iteratedDeriv 2 (wkbjEta lam uStar ε q) u +
        deriv (fun u' ↦ lam * (u' - uStar) * wkbjEta lam uStar ε q u') u -
        D0Star * k ^ 2 * wkbjEta lam uStar ε q u =
        gp * deriv (steadyDensityLead rhoStar lam uStar ε) u) ∧
      (∀ ε > 0, ∀ u : ℝ, ε * iteratedDeriv 2 Wtilde u -
        lam * (u - uStar) * deriv Wtilde u - 4 * D0Star * k ^ 2 * Wtilde u = -alpha0 * u) ∧
      (∀ ε > 0, ∀ u : ℝ, ε * iteratedDeriv 2 (wkbjEta22 lam uStar ε (s ε)) u +
        deriv (fun u' ↦ lam * (u' - uStar) * wkbjEta22 lam uStar ε (s ε) u') u -
        c22 * gp * deriv (steadyDensityLead rhoStar lam uStar ε) u -
        4 * D0Star * k ^ 2 * wkbjEta22 lam uStar ε (s ε) u =
        (1 / 2) * ((gpp / 2) * deriv (steadyDensityLead rhoStar lam uStar ε) u +
          gp * deriv (wkbjEta lam uStar ε q) u)) ∧
      (∀ᶠ ε in 𝓝[>] 0,
        IntegrableOn (fun u ↦ u * wkbjEta22 lam uStar ε (s ε) u) (Ioi (0 : ℝ)) ∧
        IntegrableOn (fun u ↦ ((c22 * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
          (gp / 2) * wkbjEta lam uStar ε q u) * Wtilde u) (Ioi (0 : ℝ))) ∧
      (c22 * gp + gpp / 4) * rhoStar * (alpha0 / (4 * D0Star * k ^ 2 + lam)) ≠
        (c22 * gp + gpp / 4) * rhoStar * (alpha0 * uStar / (4 * D0Star * k ^ 2)) +
          rhoStar * gp ^ 2 * alpha0 / (2 * (D0Star * k ^ 2 + lam) * (4 * D0Star * k ^ 2 + lam)) ∧
      Tendsto (fun ε ↦ alpha0 * ∫ u in Ioi (0 : ℝ), u * wkbjEta22 lam uStar ε (s ε) u)
        (𝓝[>] 0) (𝓝 ((c22 * gp + gpp / 4) * rhoStar * (alpha0 / (4 * D0Star * k ^ 2 + lam)))) ∧
      Tendsto (fun ε ↦ ∫ u in Ioi (0 : ℝ),
          ((c22 * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
            (gp / 2) * wkbjEta lam uStar ε q u) * Wtilde u) (𝓝[>] 0)
        (𝓝 ((c22 * gp + gpp / 4) * rhoStar * (alpha0 * uStar / (4 * D0Star * k ^ 2)) +
          rhoStar * gp ^ 2 * alpha0 /
            (2 * (D0Star * k ^ 2 + lam) * (4 * D0Star * k ^ 2 + lam)))) ∧
      (∀ᶠ ε in 𝓝[>] 0, alpha0 * (∫ u in Ioi (0 : ℝ), u * wkbjEta22 lam uStar ε (s ε) u) ≠
        ∫ u in Ioi (0 : ℝ), ((c22 * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
          (gp / 2) * wkbjEta lam uStar ε q u) * Wtilde u) := by
  have hne0 : ((0 : ℝ) * 1 + 4 / 4) * 1 * (1 / (4 * 1 * 1 ^ 2 + 1)) ≠
      ((0 : ℝ) * 1 + 4 / 4) * 1 * (1 * 2 / (4 * 1 * 1 ^ 2)) +
        1 * 1 ^ 2 * 1 / (2 * (1 * 1 ^ 2 + 1) * (4 * 1 * 1 ^ 2 + 1)) := by norm_num
  obtain ⟨q, Wtilde, s, hW_eq, hq_cd, hW_cd, hs_cd, hq_p, hq_p', hW_p, hW_p', hs_p,
      hfqt, hfq0, hfst, hfs0, hq, hW, hs, hint, ht1, ht2, hne⟩ :=
    secondHarmonic_unprimed_integral_ne
      (D0Star := 1) (lam := 1) (uStar := 2) (k := 1) (alpha0 := 1) (rhoStar := 1) (gp := 1)
      (gpp := 4) (c22 := 0) zero_lt_one zero_lt_one zero_lt_two one_ne_zero hne0
  exact ⟨1, 1, 2, 1, 2, 1, 1, 1, 1, 4, 0, q, Wtilde, s, zero_lt_one, zero_lt_one,
    zero_lt_two, zero_lt_one, zero_lt_two, one_ne_zero, zero_lt_one, zero_lt_one, zero_lt_one,
    by norm_num, hW_eq, hq_cd, hW_cd, hs_cd, hq_p, hq_p', hW_p, hW_p', hs_p, hfqt, hfq0,
    hfst, hfs0, hq, hW, hs, hint, hne0, ht1, ht2, hne⟩

/-! ### Part 2: Leading-Order Formula `c22Lead`, Bifurcation Denominator & Laplace Derivation -/

/-- Leading-order second-harmonic autoinducer amplitude $c_{22}$ from Laplace's method. -/
def c22Lead (D0Jet : ℕ → ℝ) (Dc beta k lam alpha0 uStar rhoStar gp gpp : ℝ) : ℝ :=
  (rhoStar * gpp * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1 +
    2 * gp * Real.sqrt (2 * Real.pi / lam ^ 3) *
      ((lam * qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2) *
          wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1 +
        2 * qCoeff D0Jet k lam rhoStar gp 0 1 * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 2)) /
    (4 * (4 * Dc * k ^ 2 + beta - rhoStar * gp * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1))
/-- Defining formula for `c22Lead`. -/
theorem c22Lead_def (D0Jet : ℕ → ℝ) (Dc beta k lam alpha0 uStar rhoStar gp gpp : ℝ) :
    c22Lead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp =
    (rhoStar * gpp * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1 +
      2 * gp * Real.sqrt (2 * Real.pi / lam ^ 3) *
        ((lam * qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2) *
            wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1 +
          2 * qCoeff D0Jet k lam rhoStar gp 0 1 * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 2)) /
      (4 * (4 * Dc * k ^ 2 + beta -
        rhoStar * gp * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1)) := by rfl
/-- Simp evaluation lemma for `c22Lead`. -/
@[simp, grind =]
theorem c22Lead_apply (D0Jet : ℕ → ℝ) (Dc beta k lam alpha0 uStar rhoStar gp gpp : ℝ) :
    c22Lead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp =
    (rhoStar * gpp * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1 +
      2 * gp * Real.sqrt (2 * Real.pi / lam ^ 3) *
        ((lam * qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2) *
            wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1 +
          2 * qCoeff D0Jet k lam rhoStar gp 0 1 * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 2)) /
      (4 * (4 * Dc * k ^ 2 + beta -
        rhoStar * gp * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1)) := by rfl

/-- Simplified expression for `c22Lead` via `qCoeff_golden_identity`. -/
theorem c22Lead_golden_eq (D0Jet : ℕ → ℝ) (Dc beta : ℝ) {k lam : ℝ}
    (alpha0 uStar rhoStar gp gpp : ℝ) (hlam : 0 < lam) (hD0 : D0Jet 0 ≠ 0) (hk : k ≠ 0)
    (hden : D0Jet 0 * k ^ 2 + 2 * lam ≠ 0) :
    c22Lead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp =
    (rhoStar * gpp * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1 +
      (2 * rhoStar * gp ^ 2 / (D0Jet 0 * k ^ 2 + lam)) *
        (2 * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 2 -
          (D0Jet 1 / D0Jet 0) * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1)) /
      (4 * (4 * Dc * k ^ 2 + beta -
        rhoStar * gp * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1)) := by
  rw [c22Lead_def, qCoeff_golden_identity D0Jet rhoStar gp hD0 hk hden, qCoeff_zero_one]
  congr 2; linear_combination (2 * rhoStar * gp ^ 2 / (D0Jet 0 * k ^ 2 + lam)) *
    (2 * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 2 -
      (D0Jet 1 / D0Jet 0) * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1) *
    sqrt_two_pi_div_lam_cube_mul_inv hlam

/-- Closed-form rational identity for the reduced denominator of `c22Lead` at
`critDiffusivitySlope`. -/
theorem c22Lead_denom_at_bifurcation_eq {D0Jet : ℕ → ℝ}
    {Dc beta k lam alpha0 uStar rhoStar gp : ℝ} (hD0 : D0Jet 0 ≠ 0) (hk : k ≠ 0)
    (halpha0 : alpha0 ≠ 0) (hrho : rhoStar ≠ 0) (hgp : gp ≠ 0) (huStar : uStar ≠ 0)
    (hden : 4 * D0Jet 0 * k ^ 2 + lam ≠ 0)
    (hbif : D0Jet 1 = critDiffusivitySlope Dc beta alpha0 rhoStar gp (D0Jet 0) uStar lam k) :
    4 * Dc * k ^ 2 + beta - rhoStar * gp * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1 =
      3 * k ^ 2 * (5 * Dc * D0Jet 0 * k ^ 2 + Dc * lam + beta * D0Jet 0) /
        (4 * D0Jet 0 * k ^ 2 + lam) := by
  rw [wCoeff_zero_one_closed D0Jet lam alpha0 uStar hD0 (mul_ne_zero two_ne_zero hk),
    show D0Jet 0 * (2 * k) ^ 2 + lam = 4 * D0Jet 0 * k ^ 2 + lam by ring, hbif,
    critDiffusivitySlope_def]
  set d := 4 * D0Jet 0 * k ^ 2 + lam; field_simp [hD0, huStar, halpha0, hrho, hgp, hden]; ring

/-- Strict positivity of $4 (4 D_c k^2 + \beta - \rho^* g_c' \updown{\tilde{W}}{0}{1})$ at
`critDiffusivitySlope`, confirming mode $2 k$ is nonresonant when mode $k \neq 0$ bifurcates. -/
theorem c22Lead_denom_pos_at_bifurcation {D0Jet : ℕ → ℝ}
    {Dc beta k lam alpha0 uStar rhoStar gp : ℝ} (hDc : 0 ≤ Dc) (hbeta : 0 < beta)
    (hD0 : 0 < D0Jet 0) (hlam : 0 < lam) (hk : k ≠ 0) (halpha0 : alpha0 ≠ 0)
    (hrho : rhoStar ≠ 0) (hgp : gp ≠ 0) (huStar : uStar ≠ 0)
    (hbif : D0Jet 1 = critDiffusivitySlope Dc beta alpha0 rhoStar gp (D0Jet 0) uStar lam k) :
    0 < 4 * (4 * Dc * k ^ 2 + beta -
      rhoStar * gp * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1) := by
  have hk2 := sq_pos_of_ne_zero hk; have hden : 0 < 4 * D0Jet 0 * k ^ 2 + lam := by positivity
  rw [c22Lead_denom_at_bifurcation_eq hD0.ne' hk halpha0 hrho hgp huStar hden.ne' hbif]
  positivity

/-- Family-level $\mathcal{O}(\varepsilon)$ Jet-Laplace expansion of $c_{22}(\varepsilon)$ for
arbitrary $\varepsilon$-dependent WKBJ and adjoint families $q(\varepsilon, u)$ and
$\tilde{W}(\varepsilon, u)$ solving the eliminated second-harmonic autoinducer balance up to an
`IsExpSmall` remainder. -/
theorem c22_laplace_family_isBigO {D0Jet : ℕ → ℝ} {Dc beta k lam uStar alpha0 rhoStar gp gpp : ℝ}
    {q Wtilde : ℝ → ℝ → ℝ} {q0 q1 Wtilde0 Wtilde1 c22 : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar)
    (hden : 4 * Dc * k ^ 2 + beta -
      rhoStar * gp * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1 ≠ 0)
    (hq_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (q ε) (volume.restrict (Ioi 0)))
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi 0)))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi 0)))
    (hW_cd1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0, ContDiffAt ℝ 1 (Wtilde ε) u)
    (hW0_cd1 : ∀ u > 0, ContDiffAt ℝ 1 Wtilde0 u) (hW1_cd1 : ∀ u > 0, ContDiffAt ℝ 1 Wtilde1 u)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 5 Wtilde0 uStar) (hW1_cd : ContDiffAt ℝ 3 Wtilde1 uStar)
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hW0_poly : IsPolyBoundedOnIoi (deriv Wtilde0) uStar)
    (hW1_poly : IsPolyBoundedOnIoi (deriv Wtilde1) uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hW'_rem : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ deriv (Wtilde ε) u - (deriv Wtilde0 u + ε * deriv Wtilde1 u)) uStar 2)
    (hq0_0 : q0 uStar = 0) (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hW0_1 : deriv Wtilde0 uStar = wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1)
    (hW0_2 : iteratedDeriv 2 Wtilde0 uStar = 2 * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 2)
    (hc22_bal : IsExpSmall (fun ε ↦ (4 * Dc * k ^ 2 + beta) * c22 ε - ∫ u in Ioi (0 : ℝ),
      ((c22 ε * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
        (gp / 2) * wkbjEta lam uStar ε (q ε) u) * deriv (Wtilde ε) u)) :
    (fun ε ↦ c22 ε - c22Lead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp) =O[𝓝[>] (0 : ℝ)]
      id := by
  let M1 := fun ε ↦ ∫ u in Ioi 0, steadyDensityLead rhoStar lam uStar ε u * deriv (Wtilde ε) u
  let M2 := fun ε ↦ (gp / 2) * ∫ u in Ioi 0, wkbjEta lam uStar ε (q ε) u * deriv (Wtilde ε) u
  let R := fun ε ↦ (4 * Dc * k ^ 2 + beta) * c22 ε - ∫ u in Ioi (0 : ℝ),
    ((c22 ε * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
      (gp / 2) * wkbjEta lam uStar ε (q ε) u) * deriv (Wtilde ε) u
  have hW0'_cd4 : ContDiffAt ℝ 4 (deriv Wtilde0) uStar := by
    simpa only [iteratedDeriv_one] using hW0_cd.derivWithin (m := 4) (by norm_num)
  have hW1'_cd2 : ContDiffAt ℝ 2 (deriv Wtilde1) uStar := by
    simpa only [iteratedDeriv_one] using hW1_cd.derivWithin (m := 2) (by norm_num)
  have hW0'_meas := aestronglyMeasurable_deriv_of_contDiffAt_one hW0_cd1
  have hW1'_meas := aestronglyMeasurable_deriv_of_contDiffAt_one hW1_cd1
  have hW'_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (deriv (Wtilde ε)) (volume.restrict (Ioi 0)) :=
    hW_cd1.mono fun _ h ↦ aestronglyMeasurable_deriv_of_contDiffAt_one h
  have hW'_1rem : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ deriv (Wtilde ε) u - deriv Wtilde0 u) uStar 1 :=
    ((hW'_rem.of_le (by norm_num)).add (by
      simpa only [zero_add] using (IsPolyBoundedOrderOnIoi.of_poly hW1_poly).eps_mul)).congr
      (Eventually.of_forall fun _ _ _ ↦ by ring)
  have hM1_bigO : (fun ε ↦ M1 ε - rhoStar * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1)
      =O[𝓝[>] (0 : ℝ)] id := by
    have hlap0 := (laplace_Ioi_rpow_neg_one_half_family hlam huStar (hW0'_cd4.of_le (by norm_num))
      hW'_meas hW0'_meas hW0_poly hW'_1rem).const_mul_left
        (rhoStar * Real.sqrt (lam / (2 * Real.pi)))
    have hsqrt : Real.sqrt (lam / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / lam) = 1 := by
      rw [← Real.sqrt_mul (by positivity), show (lam / (2 * Real.pi)) * (2 * Real.pi / lam) = 1
        by field_simp [hlam.ne', Real.pi_pos.ne'], Real.sqrt_one]
    refine hlap0.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hcongr : EqOn (fun u ↦ steadyDensityLead rhoStar lam uStar ε u * deriv (Wtilde ε) u)
        (fun u ↦ (rhoStar * Real.sqrt (lam / (2 * Real.pi)) * ε ^ (-(1 / 2 : ℝ))) *
          (deriv (Wtilde ε) u * gaussKernel lam uStar ε u)) (Ioi 0) := fun u _ ↦ by
      dsimp only; rw [steadyDensityLead_def, steadyNormLead_eq_rpow rhoStar hlam hε]; ring
    dsimp only [M1]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hW0_1]
    linear_combination -(rhoStar * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1) * hsqrt
  have hM2_bigO : (fun ε ↦ M2 ε - (gp / 2) * Real.sqrt (2 * Real.pi / lam ^ 3) *
      ((lam * qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2) *
          wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1 +
        2 * qCoeff D0Jet k lam rhoStar gp 0 1 *
          wCoeff D0Jet (2 * k) lam alpha0 uStar 0 2)) =O[𝓝[>] (0 : ℝ)] id := by
    let ϕ : ℝ → ℝ → ℝ := fun ε u ↦ q ε u * deriv (Wtilde ε) u
    let ϕ₀ : ℝ → ℝ := fun u ↦ q0 u * deriv Wtilde0 u
    let ϕ₁ : ℝ → ℝ := fun u ↦ q1 u * deriv Wtilde0 u + q0 u * deriv Wtilde1 u
    have hϕ_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (ϕ ε) (volume.restrict (Ioi 0)) := by
      filter_upwards [hq_meas, hW'_meas] with ε hqm hWm; exact hqm.mul hWm
    have hϕ₁_meas : AEStronglyMeasurable ϕ₁ (volume.restrict (Ioi 0)) :=
      (hq1_meas.mul hW0'_meas).add (hq0_meas.mul hW1'_meas)
    have hϕ₁_poly : IsPolyBoundedOnIoi ϕ₁ uStar :=
      (hq1_poly.mul hW0_poly).add (hq0_poly.mul hW1_poly)
    have hϕ_rem := IsPolyBoundedOrderOnIoi.twoTerm_mul_twoTerm hq0_poly hq1_poly hW0_poly hW1_poly
      hq_rem hW'_rem
    have hϕ₀_2 : iteratedDeriv 2 ϕ₀ uStar =
        2 * qCoeff D0Jet k lam rhoStar gp 0 2 * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1 +
          4 * qCoeff D0Jet k lam rhoStar gp 0 1 *
            wCoeff D0Jet (2 * k) lam alpha0 uStar 0 2 := by
      have hmul := iteratedDeriv_fun_mul (n := (2 : ℕ)) (f := q0) (g := deriv Wtilde0)
        (hq0_cd.of_le (by norm_num)) (hW0'_cd4.of_le (by norm_num))
      change iteratedDeriv 2 ϕ₀ uStar = _ at hmul
      rw [hmul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
        Finset.sum_singleton]
      have hdW2 : iteratedDeriv 1 (deriv Wtilde0) uStar = iteratedDeriv 2 Wtilde0 uStar := by
        rw [iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      rw [iteratedDeriv_zero, iteratedDeriv_zero, iteratedDeriv_one, hdW2,
        hq0_0, hq0_1, hq0_2, hW0_1, hW0_2]; norm_num; ring
    have hϕ₁_0 : ϕ₁ uStar =
        qCoeff D0Jet k lam rhoStar gp 1 0 * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1 := by
      dsimp only [ϕ₁]; rw [hq1_0, hW0_1, hq0_0, zero_mul, add_zero]
    have hs_lam : Real.sqrt (2 * Real.pi / lam) = lam * Real.sqrt (2 * Real.pi / lam ^ 3) := by
      rw [show 2 * Real.pi / lam = lam ^ 2 * (2 * Real.pi / lam ^ 3) by field_simp [hlam.ne'],
        Real.sqrt_mul (by positivity), Real.sqrt_sq hlam.le]
    have hlap := (laplace_Ioi_rpow_neg_three_halves_family (ϕ := ϕ) (ϕ₀ := ϕ₀) (ϕ₁ := ϕ₁)
      hlam huStar (hq0_cd.mul hW0'_cd4) ((hq1_cd.mul (hW0'_cd4.of_le (by norm_num))).add
        ((hq0_cd.of_le (by norm_num)).mul hW1'_cd2)) hϕ_meas (hq0_meas.mul hW0'_meas) hϕ₁_meas
      (hq0_poly.mul hW0_poly) hϕ₁_poly hϕ_rem (by simp [ϕ₀, hq0_0])).const_mul_left (gp / 2)
    refine hlap.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ε _
    have hcongr2 : (∫ u in Ioi (0 : ℝ), wkbjEta lam uStar ε (q ε) u * deriv (Wtilde ε) u) =
        ε ^ (-(3 / 2 : ℝ)) * ∫ u in Ioi (0 : ℝ), ϕ ε u * gaussKernel lam uStar ε u := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        simp only [wkbjEta_apply, ϕ]; ring
    dsimp only [M2]; rw [hcongr2, hϕ₀_2, hϕ₁_0, hs_lam]; ring
  let D0_c : ℝ := 4 * (4 * Dc * k ^ 2 + beta -
    rhoStar * gp * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1)
  have hD0_ne : D0_c ≠ 0 := mul_ne_zero (by norm_num) hden
  let D_c := fun ε ↦ 4 * (4 * Dc * k ^ 2 + beta - gp * M1 ε)
  let N_c := fun ε ↦ gpp * M1 ε + 4 * M2 ε + 4 * R ε
  let cLead := c22Lead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp
  have hq_poly_ev :=
    (hq_rem.twoTerm_order_zero (by norm_num) hq0_poly hq1_poly).eventually_isPolyBoundedOnIoi
  have hW'_poly_ev :=
    (hW'_rem.twoTerm_order_zero (by norm_num) hW0_poly hW1_poly).eventually_isPolyBoundedOnIoi
  have hlin_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), D_c ε * c22 ε = N_c ε := by
    filter_upwards [self_mem_nhdsWithin, hq_meas, hW'_meas, hq_poly_ev, hW'_poly_ev] with
      ε (hε : 0 < ε) hqm hWm hqp hWp
    have hsplit := integral_steady_add_wkbjEta_mul rhoStar
      (A := c22 ε * gp + gpp / 4) (B := gp / 2) hlam hε hqm hWm hqp hWp
    dsimp only [D_c, N_c, R, M1, M2]; linarith
  have hDc_bigO : (fun ε ↦ D_c ε - D0_c) =O[𝓝[>] (0 : ℝ)] id :=
    (hM1_bigO.const_mul_left (-4 * gp)).congr'
      (Eventually.of_forall fun ε ↦ by dsimp only [D_c, D0_c]; ring) EventuallyEq.rfl
  have hDc_tend : Tendsto D_c (𝓝[>] (0 : ℝ)) (𝓝 D0_c) := by
    simpa only [sub_add_cancel, zero_add] using
      (hDc_bigO.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)).add_const D0_c
  have hDc_half : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |D0_c| / 2 ≤ |D_c ε| :=
    hDc_tend.abs.eventually (Ici_mem_nhds (half_lt_self (abs_pos.mpr hD0_ne)))
  have hNc_bigO : (fun ε ↦ N_c ε - D0_c * cLead) =O[𝓝[>] (0 : ℝ)] id := by
    refine (((hM1_bigO.const_mul_left gpp).add (hM2_bigO.const_mul_left 4)).add
      (hc22_bal.const_mul 4).isBigO_id).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ε _
    dsimp only [N_c, R, cLead]; rw [c22Lead_def, mul_div_cancel₀ _ hD0_ne]; ring
  have hDc_inv : (fun ε ↦ (D_c ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    IsBigO.of_bound (2 / |D0_c|) (by
      filter_upwards [hDc_half] with ε hDh
      have hhalf_pos := half_pos (abs_pos.mpr hD0_ne)
      rw [norm_one, mul_one, Real.norm_eq_abs, abs_inv]
      exact ((inv_le_inv₀ (lt_of_lt_of_le hhalf_pos hDh) hhalf_pos).mpr hDh).trans_eq
        (by field_simp [(abs_pos.mpr hD0_ne).ne']))
  refine (hDc_inv.mul (hNc_bigO.sub (hDc_bigO.const_mul_left cLead))).congr' ?_
    (Eventually.of_forall fun x ↦ one_mul x)
  filter_upwards [hlin_ev, hDc_half] with ε hlin hDh
  have hDc_ne : D_c ε ≠ 0 := abs_pos.mp (lt_of_lt_of_le (half_pos (abs_pos.mpr hD0_ne)) hDh)
  change (D_c ε)⁻¹ * ((N_c ε - D0_c * cLead) - cLead * (D_c ε - D0_c)) = c22 ε - cLead
  rw [← hlin]; field_simp [hDc_ne]; ring

/-- Rigorous $\mathcal{O}(\varepsilon)$ Jet-Laplace expansion of $c_{22}(\varepsilon)$ solving
the eliminated second-harmonic autoinducer balance up to an `IsExpSmall` remainder. -/
theorem c22_laplace_isBigO {D0Jet : ℕ → ℝ} {Dc beta k lam uStar alpha0 rhoStar gp gpp : ℝ}
    {q0 q1 Wtilde0 Wtilde1 c22 : ℝ → ℝ} (hlam : 0 < lam) (huStar : 0 < uStar)
    (hden : 4 * Dc * k ^ 2 + beta -
      rhoStar * gp * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1 ≠ 0)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi 0)))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi 0)))
    (hW0_cd1 : ∀ u > 0, ContDiffAt ℝ 1 Wtilde0 u) (hW1_cd1 : ∀ u > 0, ContDiffAt ℝ 1 Wtilde1 u)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 5 Wtilde0 uStar) (hW1_cd : ContDiffAt ℝ 3 Wtilde1 uStar)
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hW0_poly : IsPolyBoundedOnIoi (deriv Wtilde0) uStar)
    (hW1_poly : IsPolyBoundedOnIoi (deriv Wtilde1) uStar)
    (hq0_0 : q0 uStar = 0) (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hW0_1 : deriv Wtilde0 uStar = wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1)
    (hW0_2 : iteratedDeriv 2 Wtilde0 uStar = 2 * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 2)
    (hc22_bal : IsExpSmall (fun ε ↦ (4 * Dc * k ^ 2 + beta) * c22 ε - ∫ u in Ioi (0 : ℝ),
      ((c22 ε * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
        (gp / 2) * wkbjEta lam uStar ε (fun u' ↦ q0 u' + ε * q1 u') u) *
        deriv (fun u' ↦ Wtilde0 u' + ε * Wtilde1 u') u)) :
    (fun ε ↦ c22 ε - c22Lead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp) =O[𝓝[>] (0 : ℝ)]
      id := by
  have hW'_rem : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ deriv (fun u' ↦ Wtilde0 u' + ε * Wtilde1 u') u -
        (deriv Wtilde0 u + ε * deriv Wtilde1 u)) uStar 2 :=
    (IsPolyBoundedOrderOnIoi.zero uStar 2).congr (Eventually.of_forall fun ε u hu ↦ by
      rw [deriv_fun_add_const_mul ((hW0_cd1 u hu).differentiableAt one_ne_zero)
        ((hW1_cd1 u hu).differentiableAt one_ne_zero), sub_self])
  exact c22_laplace_family_isBigO (q := fun ε u' ↦ q0 u' + ε * q1 u')
    (Wtilde := fun ε u' ↦ Wtilde0 u' + ε * Wtilde1 u') hlam huStar hden
    (Eventually.of_forall fun ε ↦ hq0_meas.add (hq1_meas.const_mul ε)) hq0_meas hq1_meas
    (Eventually.of_forall fun ε u hu ↦ (hW0_cd1 u hu).add (contDiffAt_const.mul (hW1_cd1 u hu)))
    hW0_cd1 hW1_cd1 hq0_cd hq1_cd hW0_cd hW1_cd hq0_poly hq1_poly hW0_poly hW1_poly
    ((IsPolyBoundedOrderOnIoi.zero uStar 2).congr
      (Eventually.of_forall fun _ _ _ ↦ by simp only [sub_self]))
    hW'_rem hq0_0 hq1_0 hq0_1 hq0_2 hW0_1 hW0_2 hc22_bal

/-- Specialized family-level $\mathcal{O}(\varepsilon)$ Jet-Laplace derivation of
$c_{22}(\varepsilon)$ at `critDiffusivitySlope`, discharging denominator positivity via
`c22Lead_denom_pos_at_bifurcation`. -/
theorem c22_laplace_at_bifurcation_family_isBigO {D0Jet : ℕ → ℝ}
    {Dc beta k lam uStar alpha0 rhoStar gp gpp : ℝ} {q Wtilde : ℝ → ℝ → ℝ}
    {q0 q1 Wtilde0 Wtilde1 c22 : ℝ → ℝ}
    (hDc : 0 ≤ Dc) (hbeta : 0 < beta) (hD0 : 0 < D0Jet 0) (hlam : 0 < lam) (huStar : 0 < uStar)
    (hk : k ≠ 0) (halpha0 : alpha0 ≠ 0) (hrho : rhoStar ≠ 0) (hgp : gp ≠ 0)
    (hbif : D0Jet 1 = critDiffusivitySlope Dc beta alpha0 rhoStar gp (D0Jet 0) uStar lam k)
    (hq_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (q ε) (volume.restrict (Ioi 0)))
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi 0)))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi 0)))
    (hW_cd1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0, ContDiffAt ℝ 1 (Wtilde ε) u)
    (hW0_cd1 : ∀ u > 0, ContDiffAt ℝ 1 Wtilde0 u) (hW1_cd1 : ∀ u > 0, ContDiffAt ℝ 1 Wtilde1 u)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 5 Wtilde0 uStar) (hW1_cd : ContDiffAt ℝ 3 Wtilde1 uStar)
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hW0_poly : IsPolyBoundedOnIoi (deriv Wtilde0) uStar)
    (hW1_poly : IsPolyBoundedOnIoi (deriv Wtilde1) uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hW'_rem : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ deriv (Wtilde ε) u - (deriv Wtilde0 u + ε * deriv Wtilde1 u)) uStar 2)
    (hq0_0 : q0 uStar = 0) (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hW0_1 : deriv Wtilde0 uStar = wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1)
    (hW0_2 : iteratedDeriv 2 Wtilde0 uStar = 2 * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 2)
    (hc22_bal : IsExpSmall (fun ε ↦ (4 * Dc * k ^ 2 + beta) * c22 ε - ∫ u in Ioi (0 : ℝ),
      ((c22 ε * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
        (gp / 2) * wkbjEta lam uStar ε (q ε) u) * deriv (Wtilde ε) u)) :
    (fun ε ↦ c22 ε - c22Lead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp) =O[𝓝[>] (0 : ℝ)]
      id :=
  have hpos := c22Lead_denom_pos_at_bifurcation hDc hbeta hD0 hlam hk halpha0 hrho hgp
    huStar.ne' hbif
  c22_laplace_family_isBigO hlam huStar (by linarith) hq_meas hq0_meas hq1_meas hW_cd1 hW0_cd1
    hW1_cd1 hq0_cd hq1_cd hW0_cd hW1_cd hq0_poly hq1_poly hW0_poly hW1_poly hq_rem hW'_rem
    hq0_0 hq1_0 hq0_1 hq0_2 hW0_1 hW0_2 hc22_bal

/-- Specialized $\mathcal{O}(\varepsilon)$ Jet-Laplace derivation of $c_{22}(\varepsilon)$ at
`critDiffusivitySlope`, discharging denominator positivity via
`c22Lead_denom_pos_at_bifurcation`. -/
theorem c22_laplace_at_bifurcation_isBigO {D0Jet : ℕ → ℝ}
    {Dc beta k lam uStar alpha0 rhoStar gp gpp : ℝ} {q0 q1 Wtilde0 Wtilde1 c22 : ℝ → ℝ}
    (hDc : 0 ≤ Dc) (hbeta : 0 < beta) (hD0 : 0 < D0Jet 0) (hlam : 0 < lam) (huStar : 0 < uStar)
    (hk : k ≠ 0) (halpha0 : alpha0 ≠ 0) (hrho : rhoStar ≠ 0) (hgp : gp ≠ 0)
    (hbif : D0Jet 1 = critDiffusivitySlope Dc beta alpha0 rhoStar gp (D0Jet 0) uStar lam k)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi 0)))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi 0)))
    (hW0_cd1 : ∀ u > 0, ContDiffAt ℝ 1 Wtilde0 u) (hW1_cd1 : ∀ u > 0, ContDiffAt ℝ 1 Wtilde1 u)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 5 Wtilde0 uStar) (hW1_cd : ContDiffAt ℝ 3 Wtilde1 uStar)
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hW0_poly : IsPolyBoundedOnIoi (deriv Wtilde0) uStar)
    (hW1_poly : IsPolyBoundedOnIoi (deriv Wtilde1) uStar)
    (hq0_0 : q0 uStar = 0) (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hW0_1 : deriv Wtilde0 uStar = wCoeff D0Jet (2 * k) lam alpha0 uStar 0 1)
    (hW0_2 : iteratedDeriv 2 Wtilde0 uStar = 2 * wCoeff D0Jet (2 * k) lam alpha0 uStar 0 2)
    (hc22_bal : IsExpSmall (fun ε ↦ (4 * Dc * k ^ 2 + beta) * c22 ε - ∫ u in Ioi (0 : ℝ),
      ((c22 ε * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
        (gp / 2) * wkbjEta lam uStar ε (fun u' ↦ q0 u' + ε * q1 u') u) *
        deriv (fun u' ↦ Wtilde0 u' + ε * Wtilde1 u') u)) :
    (fun ε ↦ c22 ε - c22Lead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp) =O[𝓝[>] (0 : ℝ)]
      id :=
  have hpos := c22Lead_denom_pos_at_bifurcation hDc hbeta hD0 hlam hk halpha0 hrho hgp
    huStar.ne' hbif
  c22_laplace_isBigO hlam huStar (by linarith) hq0_meas hq1_meas hW0_cd1 hW1_cd1 hq0_cd hq1_cd
    hW0_cd hW1_cd hq0_poly hq1_poly hW0_poly hW1_poly hq0_0 hq1_0 hq0_1 hq0_2 hW0_1 hW0_2
    hc22_bal

end Papers.arxiv_2510_20781
