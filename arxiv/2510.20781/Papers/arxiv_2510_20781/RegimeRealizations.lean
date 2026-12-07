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

public import Papers.arxiv_2510_20781.ConcreteModel
public import Papers.arxiv_2510_20781.RationalCubicCoeff

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Intended-Domain Quorum-Sensing Regime Realizations

This module proves under standard Lean axioms that all standing assumptions, uniform ($k = 0$)
stability, spatial instability onset $\mathcal{D}_{0*}' < 0$, pitchfork bifurcation unfolding, and
order-parameter scaling $\Delta\rho / \rho^* = b \sqrt{|\mathcal{D}_*' - \mathcal{D}_{0*}'|}$
for the concrete hyperbolic-tangent motility and Michaelis–Menten kinetics of Section 5 in
Ridgway, Dalwadi, Pearce, and Chapman (`arXiv:2510.20781v1`) are jointly realized on the spatial
domain $\Omega = (0, \pi)$ ($L = \pi$, critical mode $n = 1$, $k = 1$) across all three regimes:
supercritical ($\mu_{\mathrm{lead}} > 0$), subcritical ($\mu_{\mathrm{lead}} < 0$), and the
tricritical transition ($\mu_{\mathrm{lead}} = 0$).

## Main declarations

- `Papers.arxiv_2510_20781.exists_concreteModel_supercritical`:
  joint-satisfiability witness in the supercritical regime ($\mu_{\mathrm{lead}} > 0$).
- `Papers.arxiv_2510_20781.exists_concreteModel_subcritical`:
  joint-satisfiability witness in the subcritical regime ($\mu_{\mathrm{lead}} < 0$).
- `Papers.arxiv_2510_20781.exists_concreteModel_tricritical`:
  joint-satisfiability witness at the tricritical transition ($\mu_{\mathrm{lead}} = 0$) via
  the Intermediate Value Theorem along $\rho^* \in [1/2, 4200/421]$.

## Source correspondence

- Section 4.3 (`main.tex`, lines 625–636):
  Eq. (4.46), Eq. (4.47).
- Section 5 (`main.tex`, lines 638–695):
  Eq. (5.1a), and Figure 2 tricritical
  threshold $\mu = 0$ (line 675).

## Formalization Notes

None.
-/

public section

noncomputable section

open Real Set

namespace Papers.arxiv_2510_20781

private lemma neumannWavenumber_pi_one : neumannWavenumber Real.pi 1 = 1 := by
  rw [neumannWavenumber_def, Nat.cast_one, one_mul, div_self Real.pi_pos.ne']

/-- Intended-domain joint-satisfiability witness in the **supercritical pitchfork** regime
($\mu_{\mathrm{lead}} > 0$) on $\Omega = (0, \pi)$ ($L = \pi, n = 1, k = 1$), verifying all
standing assumptions, uniform stability, criticality, pitchfork bifurcation, and order-parameter
scaling $\Delta\rho / \rho^* = b \sqrt{|\mathcal{D}_*' - \mathcal{D}_{0*}'|}$. -/
theorem exists_concreteModel_supercritical :
    ∃ (a V K D0Star DInf Dc beta alpha0 lam rhoStar cStar uStar : ℝ),
      0 < a ∧ 0 < V ∧ 0 < K ∧ 0 < DInf ∧ DInf < D0Star ∧
      0 < Dc ∧ 0 < beta ∧ 0 < alpha0 ∧ 0 < lam ∧ 0 < rhoStar ∧
      0 < cStar ∧ 0 < uStar ∧
      mmKinetics a V K cStar - lam * uStar = 0 ∧
      beta * cStar = alpha0 * uStar * rhoStar ∧
      deriv (mmKinetics a V K) cStar < lam * beta / (alpha0 * rhoStar) ∧
      let L := Real.pi; let k := neumannWavenumber L 1
      let gp := deriv (mmKinetics a V K) cStar; let gpp := iteratedDeriv 2 (mmKinetics a V K) cStar
      let gppp := iteratedDeriv 3 (mmKinetics a V K) cStar
      let D0Star' := critDiffusivitySlope Dc beta alpha0 rhoStar gp D0Star uStar lam k
      let mu := pitchforkCubicCoeffLead (concreteDiffusivityJet D0Star DInf D0Star') Dc beta k
        lam alpha0 uStar rhoStar gp gpp gppp
      D0Star' < 0 ∧
      0 < mu ∧
      Bifurcation.IsTrivialBranch
        (pitchforkUnfoldingVF D0Star D0Star' k lam alpha0 rhoStar uStar gp mu) ∧
      Bifurcation.IsBifurcationPoint
        (pitchforkUnfoldingVF D0Star D0Star' k lam alpha0 rhoStar uStar gp mu) 0 ∧
      (∀ s DStar', |s| = 1 → DStar' < D0Star' →
        densityOrderParam
            (bifurcatingDensityLead rhoStar D0Star D0Star' k lam alpha0 uStar gp mu s DStar') L /
          rhoStar =
          orderParamCoeff D0Star D0Star' k lam alpha0 rhoStar uStar gp mu *
            Real.sqrt |DStar' - D0Star'|) := by
  refine ⟨1, 3, 1, 1, 1 / 2, 1, 5 / 2, 1, 1, 1, 1, 5 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [mmKinetics_def], by norm_num, ?_, ?_⟩
  · have hKc : (0 : ℝ) < 1 + 1 := by norm_num
    rw [(mmKinetics_derivs 1 3 hKc).1]; norm_num
  · dsimp only
    have hk : neumannWavenumber Real.pi 1 = 1 := neumannWavenumber_pi_one
    have hKc : (0 : ℝ) < 1 + 1 := by norm_num
    obtain ⟨hd1, hd2, hd3⟩ := mmKinetics_derivs 1 3 hKc
    have hgp : deriv (mmKinetics 1 3 1) 1 = 3 / 4 := by rw [hd1]; norm_num
    have hgpp : iteratedDeriv 2 (mmKinetics 1 3 1) 1 = -3 / 4 := by rw [hd2]; norm_num
    have hgppp : iteratedDeriv 3 (mmKinetics 1 3 1) 1 = 9 / 8 := by rw [hd3]; norm_num
    have hslope : critDiffusivitySlope 1 (5 / 2) 1 1 (deriv (mmKinetics 1 3 1) 1) 1 (5 / 2) 1
        (neumannWavenumber Real.pi 1) = -10 / 3 := by
      rw [hk, hgp, critDiffusivitySlope_def]; norm_num
    have hmu_pos : 0 < pitchforkCubicCoeffLead
        (concreteDiffusivityJet 1 (1 / 2) (critDiffusivitySlope 1 (5 / 2) 1 1
          (deriv (mmKinetics 1 3 1) 1) 1 (5 / 2) 1 (neumannWavenumber Real.pi 1)))
        1 (5 / 2) (neumannWavenumber Real.pi 1) 1 1 (5 / 2) 1
        (deriv (mmKinetics 1 3 1) 1) (iteratedDeriv 2 (mmKinetics 1 3 1) 1)
        (iteratedDeriv 3 (mmKinetics 1 3 1) 1) := by
      rw [pitchforkCubicCoeffLead_eq_rat _ _ _ _ _ _ _ _ _ _ zero_lt_one, hslope, hk,
        hgp, hgpp, hgppp, pitchforkCubicCoeffRat_eq_let]
      simp only [concreteDiffusivityJet_zero, concreteDiffusivityJet_one,
        concreteDiffusivityJet_two, concreteDiffusivityJet_three]
      norm_num
    have hD0' : critDiffusivitySlope 1 (5 / 2) 1 1 (deriv (mmKinetics 1 3 1) 1) 1 (5 / 2) 1
        (neumannWavenumber Real.pi 1) < 0 := by rw [hslope]; norm_num
    obtain ⟨htriv, hbif⟩ := isBifurcationPoint_pitchforkUnfoldingVF
      (D0Star := 1) (D0Star' := critDiffusivitySlope 1 (5 / 2) 1 1
        (deriv (mmKinetics 1 3 1) 1) 1 (5 / 2) 1 (neumannWavenumber Real.pi 1))
      (k := neumannWavenumber Real.pi 1) (lam := 1) (alpha0 := 1) (rhoStar := 1)
      (uStar := 5 / 2) (gp := deriv (mmKinetics 1 3 1) 1)
      (pitchforkCubicCoeffLead (concreteDiffusivityJet 1 (1 / 2) (critDiffusivitySlope 1 (5 / 2) 1 1
        (deriv (mmKinetics 1 3 1) 1) 1 (5 / 2) 1 (neumannWavenumber Real.pi 1)))
        1 (5 / 2) (neumannWavenumber Real.pi 1) 1 1 (5 / 2) 1
        (deriv (mmKinetics 1 3 1) 1) (iteratedDeriv 2 (mmKinetics 1 3 1) 1)
        (iteratedDeriv 3 (mmKinetics 1 3 1) 1))
      zero_lt_one hD0'.le (by rw [hk]; exact one_ne_zero) zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) (by rw [hgp]; norm_num)
    refine ⟨hD0', hmu_pos, htriv, hbif, fun s DStar' hs hlt ↦ ?_⟩
    set D0p := critDiffusivitySlope 1 (5 / 2) 1 1 (deriv (mmKinetics 1 3 1) 1) 1 (5 / 2) 1
      (neumannWavenumber Real.pi 1)
    set muVal := pitchforkCubicCoeffLead (concreteDiffusivityJet 1 (1 / 2) D0p)
      1 (5 / 2) (neumannWavenumber Real.pi 1) 1 1 (5 / 2) 1
      (deriv (mmKinetics 1 3 1) 1) (iteratedDeriv 2 (mmKinetics 1 3 1) 1)
      (iteratedDeriv 3 (mmKinetics 1 3 1) 1)
    have hsign : muVal * (DStar' - D0p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hmu_pos.le (sub_nonpos.mpr hlt.le)
    simpa [Nat.mul_zero, zero_add] using densityOrderParam_bifurcatingDensityLead_div
      (L := Real.pi) (rhoStar := 1) (D0Star := 1) (D0Star' := D0p) (lam := 1) (alpha0 := 1)
      (uStar := 5 / 2) (gp := deriv (mmKinetics 1 3 1) 1) (mu := muVal) (m := 0) (s := s)
      (DStar' := DStar') Real.pi_pos.ne' zero_lt_one hD0' zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) (by rw [hgp]; norm_num) hsign hmu_pos.ne' hs

/-- Intended-domain joint-satisfiability witness in the **subcritical pitchfork** regime
($\mu_{\mathrm{lead}} < 0$) on $\Omega = (0, \pi)$ ($L = \pi, n = 1, k = 1$), verifying all
standing assumptions, uniform stability, criticality, pitchfork bifurcation, and order-parameter
scaling $\Delta\rho / \rho^* = b \sqrt{|\mathcal{D}_*' - \mathcal{D}_{0*}'|}$. -/
theorem exists_concreteModel_subcritical :
    ∃ (a V K D0Star DInf Dc beta alpha0 lam rhoStar cStar uStar : ℝ),
      0 < a ∧ 0 < V ∧ 0 < K ∧ 0 < DInf ∧ DInf < D0Star ∧
      0 < Dc ∧ 0 < beta ∧ 0 < alpha0 ∧ 0 < lam ∧ 0 < rhoStar ∧
      0 < cStar ∧ 0 < uStar ∧
      mmKinetics a V K cStar - lam * uStar = 0 ∧
      beta * cStar = alpha0 * uStar * rhoStar ∧
      deriv (mmKinetics a V K) cStar < lam * beta / (alpha0 * rhoStar) ∧
      let L := Real.pi; let k := neumannWavenumber L 1
      let gp := deriv (mmKinetics a V K) cStar; let gpp := iteratedDeriv 2 (mmKinetics a V K) cStar
      let gppp := iteratedDeriv 3 (mmKinetics a V K) cStar
      let D0Star' := critDiffusivitySlope Dc beta alpha0 rhoStar gp D0Star uStar lam k
      let mu := pitchforkCubicCoeffLead (concreteDiffusivityJet D0Star DInf D0Star') Dc beta k
        lam alpha0 uStar rhoStar gp gpp gppp
      D0Star' < 0 ∧
      mu < 0 ∧
      Bifurcation.IsTrivialBranch
        (pitchforkUnfoldingVF D0Star D0Star' k lam alpha0 rhoStar uStar gp mu) ∧
      Bifurcation.IsBifurcationPoint
        (pitchforkUnfoldingVF D0Star D0Star' k lam alpha0 rhoStar uStar gp mu) 0 ∧
      (∀ s DStar', |s| = 1 → D0Star' < DStar' →
        densityOrderParam
            (bifurcatingDensityLead rhoStar D0Star D0Star' k lam alpha0 uStar gp mu s DStar') L /
          rhoStar =
          orderParamCoeff D0Star D0Star' k lam alpha0 rhoStar uStar gp mu *
            Real.sqrt |DStar' - D0Star'|) := by
  refine ⟨1 / 10, 2, 1, 1, 1 / 10, 1, 1, 1, 1, 1 / 2, 1 / 4, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [mmKinetics_def], by norm_num, ?_, ?_⟩
  · have hKc : (0 : ℝ) < 1 + 1 / 4 := by norm_num
    rw [(mmKinetics_derivs (1 / 10) 2 hKc).1]; norm_num
  · dsimp only
    have hk : neumannWavenumber Real.pi 1 = 1 := neumannWavenumber_pi_one
    have hKc : (0 : ℝ) < 1 + 1 / 4 := by norm_num
    obtain ⟨hd1, hd2, hd3⟩ := mmKinetics_derivs (1 / 10) 2 hKc
    have hgp : deriv (mmKinetics (1 / 10) 2 1) (1 / 4) = 32 / 25 := by rw [hd1]; norm_num
    have hgpp : iteratedDeriv 2 (mmKinetics (1 / 10) 2 1) (1 / 4) = -256 / 125 := by
      rw [hd2]; norm_num
    have hgppp : iteratedDeriv 3 (mmKinetics (1 / 10) 2 1) (1 / 4) = 3072 / 625 := by
      rw [hd3]; norm_num
    have hslope : critDiffusivitySlope 1 1 1 (1 / 2)
        (deriv (mmKinetics (1 / 10) 2 1) (1 / 4)) 1 (1 / 2) 1 (neumannWavenumber Real.pi 1) =
        -21 / 2 := by
      rw [hk, hgp, critDiffusivitySlope_def]; norm_num
    have hmu_neg : pitchforkCubicCoeffLead
        (concreteDiffusivityJet 1 (1 / 10) (critDiffusivitySlope 1 1 1 (1 / 2)
          (deriv (mmKinetics (1 / 10) 2 1) (1 / 4)) 1 (1 / 2) 1 (neumannWavenumber Real.pi 1)))
        1 1 (neumannWavenumber Real.pi 1) 1 1 (1 / 2) (1 / 2)
        (deriv (mmKinetics (1 / 10) 2 1) (1 / 4))
        (iteratedDeriv 2 (mmKinetics (1 / 10) 2 1) (1 / 4))
        (iteratedDeriv 3 (mmKinetics (1 / 10) 2 1) (1 / 4)) < 0 := by
      rw [pitchforkCubicCoeffLead_eq_rat _ _ _ _ _ _ _ _ _ _ zero_lt_one, hslope, hk,
        hgp, hgpp, hgppp, pitchforkCubicCoeffRat_eq_let]
      simp only [concreteDiffusivityJet_zero, concreteDiffusivityJet_one,
        concreteDiffusivityJet_two, concreteDiffusivityJet_three]
      norm_num
    have hD0' : critDiffusivitySlope 1 1 1 (1 / 2) (deriv (mmKinetics (1 / 10) 2 1) (1 / 4))
        1 (1 / 2) 1 (neumannWavenumber Real.pi 1) < 0 := by
      rw [hslope]; norm_num
    obtain ⟨htriv, hbif⟩ := isBifurcationPoint_pitchforkUnfoldingVF
      (D0Star := 1) (D0Star' := critDiffusivitySlope 1 1 1 (1 / 2)
        (deriv (mmKinetics (1 / 10) 2 1) (1 / 4)) 1 (1 / 2) 1 (neumannWavenumber Real.pi 1))
      (k := neumannWavenumber Real.pi 1) (lam := 1) (alpha0 := 1) (rhoStar := 1 / 2)
      (uStar := 1 / 2) (gp := deriv (mmKinetics (1 / 10) 2 1) (1 / 4))
      (pitchforkCubicCoeffLead (concreteDiffusivityJet 1 (1 / 10) (critDiffusivitySlope 1 1 1
        (1 / 2) (deriv (mmKinetics (1 / 10) 2 1) (1 / 4)) 1 (1 / 2) 1
        (neumannWavenumber Real.pi 1)))
        1 1 (neumannWavenumber Real.pi 1) 1 1 (1 / 2) (1 / 2)
        (deriv (mmKinetics (1 / 10) 2 1) (1 / 4))
        (iteratedDeriv 2 (mmKinetics (1 / 10) 2 1) (1 / 4))
        (iteratedDeriv 3 (mmKinetics (1 / 10) 2 1) (1 / 4)))
      zero_lt_one hD0'.le (by rw [hk]; exact one_ne_zero) zero_lt_one zero_lt_one (by norm_num)
      (by norm_num) (by rw [hgp]; norm_num)
    refine ⟨hD0', hmu_neg, htriv, hbif, fun s DStar' hs hgt ↦ ?_⟩
    set D0p := critDiffusivitySlope 1 1 1 (1 / 2)
      (deriv (mmKinetics (1 / 10) 2 1) (1 / 4)) 1 (1 / 2) 1 (neumannWavenumber Real.pi 1)
    set muVal := pitchforkCubicCoeffLead (concreteDiffusivityJet 1 (1 / 10) D0p)
      1 1 (neumannWavenumber Real.pi 1) 1 1 (1 / 2) (1 / 2)
      (deriv (mmKinetics (1 / 10) 2 1) (1 / 4))
      (iteratedDeriv 2 (mmKinetics (1 / 10) 2 1) (1 / 4))
      (iteratedDeriv 3 (mmKinetics (1 / 10) 2 1) (1 / 4))
    have hsign : muVal * (DStar' - D0p) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hmu_neg.le (sub_nonneg.mpr hgt.le)
    simpa [Nat.mul_zero, zero_add] using densityOrderParam_bifurcatingDensityLead_div
      (L := Real.pi) (rhoStar := 1 / 2) (D0Star := 1) (D0Star' := D0p) (lam := 1) (alpha0 := 1)
      (uStar := 1 / 2) (gp := deriv (mmKinetics (1 / 10) 2 1) (1 / 4)) (mu := muVal) (m := 0)
      (s := s) (DStar' := DStar') Real.pi_pos.ne' zero_lt_one hD0' zero_lt_one zero_lt_one
      (by norm_num) (by norm_num) (by rw [hgp]; norm_num) hsign hmu_neg.ne hs

private def tcCStar (rho : ℝ) : ℝ :=
  (-((1 / rho) * 1 - (1 / 10 : ℝ) - 2) +
    Real.sqrt (((1 / rho) * 1 - (1 / 10 : ℝ) - 2) ^ 2 + 4 * (1 / rho) * (1 / 10 : ℝ) * 1)) /
    (2 * (1 / rho))

private lemma tcCStar_pos_and_eq {rho : ℝ} (hrho : 0 < rho) :
    0 < tcCStar rho ∧
      mmKinetics (1 / 10) 2 1 (tcCStar rho) = (1 * 1 / (1 * rho)) * tcCStar rho := by
  let κ : ℝ := 1 / rho
  have hκ : 0 < κ := div_pos zero_lt_one hrho
  let B : ℝ := κ * 1 - (1 / 10 : ℝ) - 2
  let D : ℝ := B ^ 2 + 4 * κ * (1 / 10 : ℝ) * 1
  have hBD : B ^ 2 < D := by dsimp only [D]; linarith
  have hsqrt_gt : |B| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg B) hBD
  have hc_pos : 0 < tcCStar rho := by
    have hnum : 0 < -B + Real.sqrt D := by linarith [le_abs_self B, hsqrt_gt]
    exact div_pos hnum (by positivity)
  have h2κ : 2 * κ * tcCStar rho + B = Real.sqrt D := by
    have hne : 2 * κ ≠ 0 := by positivity
    dsimp only [tcCStar, B, D, κ]; field_simp [hne]; ring
  have hsq : (2 * κ * tcCStar rho + B) ^ 2 = D := by
    rw [h2κ, Real.sq_sqrt (by dsimp only [D]; positivity)]
  have hquad : κ * tcCStar rho ^ 2 + (κ - 21 / 10) * tcCStar rho - 1 / 10 = 0 := by
    have h1 : 4 * κ * (κ * tcCStar rho ^ 2 + (κ - 21 / 10) * tcCStar rho - 1 / 10) = 0 := by
      dsimp only [D, B] at hsq; linarith
    exact (mul_eq_zero.mp h1).resolve_left (by positivity)
  have hKc : 1 + tcCStar rho ≠ 0 := by linarith
  have heq : mmKinetics (1 / 10) 2 1 (tcCStar rho) = (1 * 1 / (1 * rho)) * tcCStar rho := by
    rw [mmKinetics_apply, show (1 : ℝ) * 1 / (1 * rho) = κ by dsimp only [κ]; ring]
    field_simp [hKc]; linarith
  exact ⟨hc_pos, heq⟩

private lemma continuousOn_tcCStar : ContinuousOn tcCStar (Icc (1 / 2 : ℝ) (4200 / 421)) := by
  have hκ : ContinuousOn (fun rho : ℝ ↦ (1 : ℝ) / rho) (Icc (1 / 2 : ℝ) (4200 / 421)) :=
    continuousOn_const.div continuousOn_id fun rho hrho ↦ by linarith [hrho.1]
  have hB : ContinuousOn (fun rho : ℝ ↦ ((1 : ℝ) / rho) * 1 - (1 / 10 : ℝ) - 2)
      (Icc (1 / 2 : ℝ) (4200 / 421)) :=
    ((hκ.mul (continuousOn_const (c := (1 : ℝ)))).sub
      (continuousOn_const (c := (1 / 10 : ℝ)))).sub (continuousOn_const (c := (2 : ℝ)))
  have hD : ContinuousOn (fun rho : ℝ ↦
      (((1 : ℝ) / rho) * 1 - (1 / 10 : ℝ) - 2) ^ 2 + 4 * ((1 : ℝ) / rho) * (1 / 10 : ℝ) * 1)
      (Icc (1 / 2 : ℝ) (4200 / 421)) :=
    (hB.pow 2).add ((((continuousOn_const (c := (4 : ℝ))).mul hκ).mul
      (continuousOn_const (c := (1 / 10 : ℝ)))).mul (continuousOn_const (c := (1 : ℝ))))
  exact (hB.neg.add hD.sqrt).div ((continuousOn_const (c := (2 : ℝ))).mul hκ) fun rho hrho ↦ by
    have : 0 < rho := by linarith [hrho.1]
    positivity

private lemma continuousOn_tcMu :
    ContinuousOn (fun rho : ℝ ↦
      let cStar := tcCStar rho
      let uStar := mmKinetics (1 / 10) 2 1 cStar
      let gp := deriv (mmKinetics (1 / 10) 2 1) cStar
      let gpp := iteratedDeriv 2 (mmKinetics (1 / 10) 2 1) cStar
      let gppp := iteratedDeriv 3 (mmKinetics (1 / 10) 2 1) cStar
      let D0Star' := critDiffusivitySlope 1 1 1 rho gp 1 uStar 1 1
      let D0Jet := concreteDiffusivityJet 1 (1 / 10) D0Star'
      pitchforkCubicCoeffLead D0Jet 1 1 1 1 1 uStar rho gp gpp gppp)
      (Icc (1 / 2 : ℝ) (4200 / 421)) := by
  let S : Set ℝ := Icc (1 / 2 : ℝ) (4200 / 421)
  have hS_pos : ∀ rho ∈ S, 0 < rho := fun _ h ↦ by linarith [h.1]
  let cF : ℝ → ℝ := tcCStar
  let uF : ℝ → ℝ := fun rho ↦ 1 / 10 + 2 * cF rho / (1 + cF rho)
  let gpF : ℝ → ℝ := fun rho ↦ 2 * 1 / (1 + cF rho) ^ 2
  let gppF : ℝ → ℝ := fun rho ↦ -2 * 2 * 1 / (1 + cF rho) ^ 3
  let gpppF : ℝ → ℝ := fun rho ↦ 6 * 2 * 1 / (1 + cF rho) ^ 4
  let d1F : ℝ → ℝ := fun rho ↦ -(1 / uF rho) * ((1 * 1 ^ 2 + 1) * (1 * 1 ^ 2 + 1) /
    (1 * rho * gpF rho) - 1)
  let d3F : ℝ → ℝ := fun rho ↦ -2 * d1F rho ^ 3 / (1 - 1 / 10) ^ 2
  let jetF : ℝ → ℕ → ℝ := fun rho ↦ concreteDiffusivityJet 1 (1 / 10) (d1F rho)
  have hc_cont : ContinuousOn cF S := continuousOn_tcCStar
  have h1c_pos : ∀ rho ∈ S, 0 < 1 + cF rho := fun rho hr ↦ by
    linarith [(tcCStar_pos_and_eq (hS_pos rho hr)).1]
  have hu_cont : ContinuousOn uF S :=
    (continuousOn_const (c := (1 / 10 : ℝ))).add
      (((continuousOn_const (c := (2 : ℝ))).mul hc_cont).div
        ((continuousOn_const (c := (1 : ℝ))).add hc_cont) fun rho hr ↦ (h1c_pos rho hr).ne')
  have hu_pos : ∀ rho ∈ S, 0 < uF rho := fun rho hr ↦ by
    have := (mmKinetics_bounds (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_two zero_lt_one
      (tcCStar_pos_and_eq (hS_pos rho hr)).1.le).2.2
    simpa only [uF, mmKinetics_apply] using this
  have hgp_cont : ContinuousOn gpF S :=
    (continuousOn_const (c := (2 * 1 : ℝ))).div
      (((continuousOn_const (c := (1 : ℝ))).add hc_cont).pow 2)
      fun rho hr ↦ pow_ne_zero 2 (h1c_pos rho hr).ne'
  have hgp_pos : ∀ rho ∈ S, 0 < gpF rho := fun rho hr ↦ by
    dsimp only [gpF]; have := h1c_pos rho hr; positivity
  have hgpp_cont : ContinuousOn gppF S :=
    (continuousOn_const (c := (-2 * 2 * 1 : ℝ))).div
      (((continuousOn_const (c := (1 : ℝ))).add hc_cont).pow 3)
      fun rho hr ↦ pow_ne_zero 3 (h1c_pos rho hr).ne'
  have hgppp_cont : ContinuousOn gpppF S :=
    (continuousOn_const (c := (6 * 2 * 1 : ℝ))).div
      (((continuousOn_const (c := (1 : ℝ))).add hc_cont).pow 4)
      fun rho hr ↦ pow_ne_zero 4 (h1c_pos rho hr).ne'
  have hd1_cont : ContinuousOn d1F S :=
    ((continuousOn_const (c := (1 : ℝ))).div hu_cont fun rho hr ↦ (hu_pos rho hr).ne').neg.mul
      (((continuousOn_const (c := ((1 * 1 ^ 2 + 1) * (1 * 1 ^ 2 + 1) : ℝ))).div
          (((continuousOn_const (c := (1 : ℝ))).mul continuousOn_id).mul hgp_cont)
          fun rho hr ↦ mul_ne_zero (mul_ne_zero one_ne_zero (hS_pos rho hr).ne')
            (hgp_pos rho hr).ne').sub (continuousOn_const (c := (1 : ℝ))))
  have hd3_cont : ContinuousOn d3F S :=
    ((continuousOn_const (c := (-2 : ℝ))).mul (hd1_cont.pow 3)).div
      (continuousOn_const (c := ((1 - 1 / 10 : ℝ) ^ 2))) fun _ _ ↦ by norm_num
  have hrat_cont := continuousOn_pitchforkCubicCoeffRat (S := S) (D0Jet := jetF)
    (Dc := 1) (beta := 1) (k := 1) (lam := 1) (alpha0 := 1)
    (uF := uF) (rhoF := id) (gpF := gpF) (gppF := gppF) (gpppF := gpppF)
    one_ne_zero zero_lt_one
    (fun rho _ ↦ by
      dsimp only [jetF]; rw [concreteDiffusivityJet_zero]; exact zero_lt_one)
    ((continuousOn_const (c := (1 : ℝ))).congr fun rho _ ↦
      concreteDiffusivityJet_zero 1 (1 / 10) (d1F rho))
    (hd1_cont.congr fun rho _ ↦ concreteDiffusivityJet_one 1 (1 / 10) (d1F rho))
    ((continuousOn_const (c := (0 : ℝ))).congr fun rho _ ↦
      concreteDiffusivityJet_two 1 (1 / 10) (d1F rho))
    (hd3_cont.congr fun rho _ ↦ by
      dsimp only [jetF, d3F]; rw [concreteDiffusivityJet_three])
    hu_cont continuousOn_id hgp_cont hgpp_cont hgppp_cont
    (fun rho hr ↦ by
      obtain ⟨hc_pos, heq⟩ := tcCStar_pos_and_eq (hS_pos rho hr)
      have hstab := (mmKinetics_uniform_stable (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_two
        zero_lt_one zero_lt_one zero_lt_one zero_lt_one (hS_pos rho hr) hc_pos heq).1
      have hgp_eq : gpF rho = deriv (mmKinetics (1 / 10) 2 1) (cF rho) :=
        (mmKinetics_derivs (1 / 10) 2 (h1c_pos rho hr)).1.symm
      have hlt : rho * gpF rho < 1 := by
        rw [hgp_eq]; have := (lt_div_iff₀ (mul_pos one_pos (hS_pos rho hr))).mp hstab; linarith
      dsimp only [id_eq]; linarith)
    (fun rho hr ↦ by
      have hden := c22Lead_denom_pos_at_bifurcation (D0Jet := jetF rho) (Dc := 1) (beta := 1)
        (k := 1) (lam := 1) (alpha0 := 1) (uStar := uF rho) (rhoStar := rho) (gp := gpF rho)
        zero_le_one zero_lt_one
        (by dsimp only [jetF]; rw [concreteDiffusivityJet_zero]; exact zero_lt_one)
        zero_lt_one one_ne_zero one_ne_zero (hS_pos rho hr).ne' (hgp_pos rho hr).ne'
        (hu_pos rho hr).ne' (by
          dsimp only [jetF, d1F]
          rw [concreteDiffusivityJet_zero, concreteDiffusivityJet_one, critDiffusivitySlope_def])
      dsimp only [id_eq]; linarith)
  refine hrat_cont.congr fun rho hr ↦ ?_
  obtain ⟨hd1, hd2, hd3⟩ := mmKinetics_derivs (1 / 10) 2 (h1c_pos rho hr)
  rw [pitchforkCubicCoeffLead_eq_rat _ _ _ _ _ _ _ _ _ _ zero_lt_one, hd1, hd2, hd3]
  have hu_eq : mmKinetics (1 / 10) 2 1 (tcCStar rho) = uF rho := by rw [mmKinetics_apply]
  have hd1_eq : critDiffusivitySlope 1 1 1 rho (2 * 1 / (1 + cF rho) ^ 2) 1 (uF rho) 1 1 =
      d1F rho := by
    rw [critDiffusivitySlope_def]
  rw [hu_eq, hd1_eq]
  rfl

/-- Intended-domain joint-satisfiability witness at the **tricritical transition**
($\mu_{\mathrm{lead}} = 0$) on $\Omega = (0, \pi)$
($L = \pi, n = 1, k = 1$), obtained via the Intermediate Value Theorem along
$\rho^* \in (1/2, 4200/421)$. -/
theorem exists_concreteModel_tricritical :
    ∃ (a V K D0Star DInf Dc beta alpha0 lam rhoStar cStar uStar : ℝ),
      0 < a ∧ 0 < V ∧ 0 < K ∧ 0 < DInf ∧ DInf < D0Star ∧
      0 < Dc ∧ 0 < beta ∧ 0 < alpha0 ∧ 0 < lam ∧ 0 < rhoStar ∧
      0 < cStar ∧ 0 < uStar ∧
      mmKinetics a V K cStar - lam * uStar = 0 ∧
      beta * cStar = alpha0 * uStar * rhoStar ∧
      deriv (mmKinetics a V K) cStar < lam * beta / (alpha0 * rhoStar) ∧
      let k := neumannWavenumber Real.pi 1
      let gp := deriv (mmKinetics a V K) cStar
      let gpp := iteratedDeriv 2 (mmKinetics a V K) cStar
      let gppp := iteratedDeriv 3 (mmKinetics a V K) cStar
      let D0Star' := critDiffusivitySlope Dc beta alpha0 rhoStar gp D0Star uStar lam k
      let mu := pitchforkCubicCoeffLead (concreteDiffusivityJet D0Star DInf D0Star') Dc beta k
        lam alpha0 uStar rhoStar gp gpp gppp
      D0Star' < 0 ∧ mu = 0 ∧
      Bifurcation.IsTrivialBranch
        (pitchforkUnfoldingVF D0Star D0Star' k lam alpha0 rhoStar uStar gp mu) ∧
      Bifurcation.IsBifurcationPoint
        (pitchforkUnfoldingVF D0Star D0Star' k lam alpha0 rhoStar uStar gp mu) 0 := by
  let F : ℝ → ℝ := fun rho ↦
    let cStar := tcCStar rho
    let uStar := mmKinetics (1 / 10) 2 1 cStar
    let gp := deriv (mmKinetics (1 / 10) 2 1) cStar
    let gpp := iteratedDeriv 2 (mmKinetics (1 / 10) 2 1) cStar
    let gppp := iteratedDeriv 3 (mmKinetics (1 / 10) 2 1) cStar
    let D0Star' := critDiffusivitySlope 1 1 1 rho gp 1 uStar 1 1
    pitchforkCubicCoeffLead (concreteDiffusivityJet 1 (1 / 10) D0Star') 1 1 1 1 1
      uStar rho gp gpp gppp
  have hc_lo : tcCStar (1 / 2) = 1 / 4 := by
    obtain ⟨hc_pos, heq⟩ := tcCStar_pos_and_eq (by norm_num : (0 : ℝ) < 1 / 2)
    exact mmKinetics_steadyState_unique (by norm_num) zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one (by norm_num) hc_pos (by norm_num) heq (by norm_num [mmKinetics_def])
  have hc_hi : tcCStar (4200 / 421) = 20 := by
    obtain ⟨hc_pos, heq⟩ := tcCStar_pos_and_eq (by norm_num : (0 : ℝ) < 4200 / 421)
    exact mmKinetics_steadyState_unique (by norm_num) zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one (by norm_num) hc_pos (by norm_num) heq (by norm_num [mmKinetics_def])
  have hF_lo : F (1 / 2) < 0 := by
    dsimp only [F]; rw [hc_lo]
    have hKc : (0 : ℝ) < 1 + 1 / 4 := by norm_num
    obtain ⟨hd1, hd2, hd3⟩ := mmKinetics_derivs (1 / 10) 2 hKc
    have hgp : deriv (mmKinetics (1 / 10) 2 1) (1 / 4) = 32 / 25 := by rw [hd1]; norm_num
    have hgpp : iteratedDeriv 2 (mmKinetics (1 / 10) 2 1) (1 / 4) = -256 / 125 := by
      rw [hd2]; norm_num
    have hgppp : iteratedDeriv 3 (mmKinetics (1 / 10) 2 1) (1 / 4) = 3072 / 625 := by
      rw [hd3]; norm_num
    have hu : mmKinetics (1 / 10) 2 1 (1 / 4) = 1 / 2 := by norm_num [mmKinetics_def]
    have hsl : critDiffusivitySlope 1 1 1 (1 / 2) (deriv (mmKinetics (1 / 10) 2 1) (1 / 4))
        1 (mmKinetics (1 / 10) 2 1 (1 / 4)) 1 1 = -21 / 2 := by
      rw [hu, hgp, critDiffusivitySlope_def]; norm_num
    rw [pitchforkCubicCoeffLead_eq_rat _ _ _ _ _ _ _ _ _ _ zero_lt_one, hsl, hu, hgp, hgpp, hgppp,
      pitchforkCubicCoeffRat_eq_let]
    simp only [concreteDiffusivityJet_zero, concreteDiffusivityJet_one,
      concreteDiffusivityJet_two, concreteDiffusivityJet_three]
    norm_num
  have hF_hi : 0 < F (4200 / 421) := by
    dsimp only [F]; rw [hc_hi]
    have hKc : (0 : ℝ) < 1 + 20 := by norm_num
    obtain ⟨hd1, hd2, hd3⟩ := mmKinetics_derivs (1 / 10) 2 hKc
    have hgp : deriv (mmKinetics (1 / 10) 2 1) 20 = 2 / 441 := by rw [hd1]; norm_num
    have hgpp : iteratedDeriv 2 (mmKinetics (1 / 10) 2 1) 20 = -4 / 9261 := by
      rw [hd2]; norm_num
    have hgppp : iteratedDeriv 3 (mmKinetics (1 / 10) 2 1) 20 = 4 / 64827 := by
      rw [hd3]; norm_num
    have hu : mmKinetics (1 / 10) 2 1 20 = 421 / 210 := by norm_num [mmKinetics_def]
    have hsl : critDiffusivitySlope 1 1 1 (4200 / 421) (deriv (mmKinetics (1 / 10) 2 1) 20)
        1 (mmKinetics (1 / 10) 2 1 20) 1 1 = -183561 / 4210 := by
      rw [hu, hgp, critDiffusivitySlope_def]; norm_num
    rw [pitchforkCubicCoeffLead_eq_rat _ _ _ _ _ _ _ _ _ _ zero_lt_one, hsl, hu, hgp, hgpp, hgppp,
      pitchforkCubicCoeffRat_eq_let]
    simp only [concreteDiffusivityJet_zero, concreteDiffusivityJet_one,
      concreteDiffusivityJet_two, concreteDiffusivityJet_three]
    norm_num
  obtain ⟨rho, hrho_mem, hF_zero⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 4200 / 421)
    continuousOn_tcMu ⟨hF_lo.le, hF_hi.le⟩
  have hrho_pos : 0 < rho := by linarith [hrho_mem.1]
  obtain ⟨hc_pos, heq⟩ := tcCStar_pos_and_eq hrho_pos
  have hu_pos : 0 < mmKinetics (1 / 10) 2 1 (tcCStar rho) :=
    (mmKinetics_bounds (by norm_num) zero_lt_two zero_lt_one hc_pos.le).2.2
  have hbal : (1 : ℝ) * tcCStar rho = 1 * mmKinetics (1 / 10) 2 1 (tcCStar rho) * rho := by
    rw [heq]; field_simp [hrho_pos.ne']
  obtain ⟨hstab, _⟩ := mmKinetics_uniform_stable (by norm_num) zero_lt_two zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one hrho_pos hc_pos heq
  have hk : neumannWavenumber Real.pi 1 = 1 := neumannWavenumber_pi_one
  have hgp_pos : 0 < deriv (mmKinetics (1 / 10) 2 1) (tcCStar rho) :=
    (mmKinetics_deriv_signs (1 / 10) zero_lt_two zero_lt_one hc_pos.le).1
  have hD0' : critDiffusivitySlope 1 1 1 rho (deriv (mmKinetics (1 / 10) 2 1) (tcCStar rho))
      1 (mmKinetics (1 / 10) 2 1 (tcCStar rho)) 1 (neumannWavenumber Real.pi 1) < 0 :=
    critDiffusivitySlope_neg zero_le_one zero_lt_one zero_lt_one hrho_pos hgp_pos hstab
      zero_lt_one hu_pos zero_lt_one (by rw [hk]; exact one_ne_zero)
  have hmu_zero : pitchforkCubicCoeffLead
      (concreteDiffusivityJet 1 (1 / 10) (critDiffusivitySlope 1 1 1 rho
        (deriv (mmKinetics (1 / 10) 2 1) (tcCStar rho)) 1
        (mmKinetics (1 / 10) 2 1 (tcCStar rho)) 1 (neumannWavenumber Real.pi 1)))
      1 1 (neumannWavenumber Real.pi 1) 1 1 (mmKinetics (1 / 10) 2 1 (tcCStar rho)) rho
      (deriv (mmKinetics (1 / 10) 2 1) (tcCStar rho))
      (iteratedDeriv 2 (mmKinetics (1 / 10) 2 1) (tcCStar rho))
      (iteratedDeriv 3 (mmKinetics (1 / 10) 2 1) (tcCStar rho)) = 0 := by
    simpa only [F, hk] using hF_zero
  obtain ⟨htriv, hbif⟩ := isBifurcationPoint_pitchforkUnfoldingVF
    (D0Star := 1) (D0Star' := critDiffusivitySlope 1 1 1 rho
      (deriv (mmKinetics (1 / 10) 2 1) (tcCStar rho)) 1
      (mmKinetics (1 / 10) 2 1 (tcCStar rho)) 1 (neumannWavenumber Real.pi 1))
    (k := neumannWavenumber Real.pi 1) (lam := 1) (alpha0 := 1) (rhoStar := rho)
    (uStar := mmKinetics (1 / 10) 2 1 (tcCStar rho))
    (gp := deriv (mmKinetics (1 / 10) 2 1) (tcCStar rho))
    (pitchforkCubicCoeffLead (concreteDiffusivityJet 1 (1 / 10) (critDiffusivitySlope 1 1 1 rho
      (deriv (mmKinetics (1 / 10) 2 1) (tcCStar rho)) 1
      (mmKinetics (1 / 10) 2 1 (tcCStar rho)) 1 (neumannWavenumber Real.pi 1)))
      1 1 (neumannWavenumber Real.pi 1) 1 1 (mmKinetics (1 / 10) 2 1 (tcCStar rho)) rho
      (deriv (mmKinetics (1 / 10) 2 1) (tcCStar rho))
      (iteratedDeriv 2 (mmKinetics (1 / 10) 2 1) (tcCStar rho))
      (iteratedDeriv 3 (mmKinetics (1 / 10) 2 1) (tcCStar rho)))
    zero_lt_one hD0'.le (by rw [hk]; exact one_ne_zero) zero_lt_one zero_lt_one hrho_pos
    hu_pos hgp_pos
  exact ⟨1 / 10, 2, 1, 1, 1 / 10, 1, 1, 1, 1, rho, tcCStar rho,
    mmKinetics (1 / 10) 2 1 (tcCStar rho),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hrho_pos, hc_pos, hu_pos,
    by simp only [one_mul, sub_self], hbal, hstab, hD0', hmu_zero, htriv, hbif⟩

end Papers.arxiv_2510_20781
