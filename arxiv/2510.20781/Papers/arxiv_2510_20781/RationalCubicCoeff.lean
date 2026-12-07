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

public import Papers.arxiv_2510_20781.PitchforkBifurcation

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Rational Closed-Form Reduction and Continuity of the Cubic Stuart–Landau Coefficient

This module proves under standard Lean axioms that the leading-order cubic Stuart–Landau
coefficient `pitchforkCubicCoeffLead` from Section 4.3 of Ridgway, Dalwadi, Pearce, and Chapman
(`arXiv:2510.20781v1`) reduces to a purely rational function `pitchforkCubicCoeffRat` of the
motility Taylor jet $(\mathcal{D}_0(u^*), \mathcal{D}_0'(u^*), \mathcal{D}_0''(u^*),
\mathcal{D}_0'''(u^*))$ and kinetic parameters, eliminating all factors of $\sqrt{2\pi}$. It also
establishes general `ContinuousOn` regularity of `pitchforkCubicCoeffRat` along parameter families
away from the uniform-stability and second-harmonic resonance denominators.

## Main declarations

- `Papers.arxiv_2510_20781.pitchforkCubicCoeffRat`:
  purely rational closed form of the cubic pitchfork coefficient $\mu_{\mathrm{lead}}$.
- `Papers.arxiv_2510_20781.pitchforkCubicCoeffLead_eq_rat`:
  exact equality `pitchforkCubicCoeffLead = pitchforkCubicCoeffRat` for all $\lambda > 0$.
- `Papers.arxiv_2510_20781.pitchforkCubicCoeffRat_eq_let`:
  explicit nested-`let` rational expansion for exact numeric evaluation.
- `Papers.arxiv_2510_20781.continuousOn_pitchforkCubicCoeffRat`:
  continuity of `pitchforkCubicCoeffRat` along smooth/continuous parameter curves.

## Source correspondence

- Section 4.3 (`main.tex`, lines 589–617, 631–635):
  Eq. (4.43b),
  together with Eq. (4.33) and Eq. (4.41) (lines 496, 552).

## Formalization Notes

None.
-/

public section

noncomputable section

open Real Set

namespace Papers.arxiv_2510_20781

private def qHat01 (D0Jet : ℕ → ℝ) (k lam rhoStar gp : ℝ) : ℝ :=
  rhoStar * gp / (D0Jet 0 * k ^ 2 + lam)

private def qHat02 (D0Jet : ℕ → ℝ) (k lam rhoStar gp : ℝ) : ℝ :=
  -k ^ 2 * D0Jet 1 * qHat01 D0Jet k lam rhoStar gp / (D0Jet 0 * k ^ 2 + 2 * lam)

private def qHat03 (D0Jet : ℕ → ℝ) (k lam rhoStar gp : ℝ) : ℝ :=
  -k ^ 2 * (D0Jet 1 * qHat02 D0Jet k lam rhoStar gp +
    (D0Jet 2 / 2) * qHat01 D0Jet k lam rhoStar gp) / (D0Jet 0 * k ^ 2 + 3 * lam)

private def qHat04 (D0Jet : ℕ → ℝ) (k lam rhoStar gp : ℝ) : ℝ :=
  -k ^ 2 * (D0Jet 1 * qHat03 D0Jet k lam rhoStar gp +
    (D0Jet 2 / 2) * qHat02 D0Jet k lam rhoStar gp +
    (D0Jet 3 / 6) * qHat01 D0Jet k lam rhoStar gp) / (D0Jet 0 * k ^ 2 + 4 * lam)

private def qHat10 (D0Jet : ℕ → ℝ) (k lam rhoStar gp : ℝ) : ℝ :=
  2 * qHat02 D0Jet k lam rhoStar gp / (D0Jet 0 * k ^ 2)

private def qHat11 (D0Jet : ℕ → ℝ) (k lam rhoStar gp : ℝ) : ℝ :=
  (6 * qHat03 D0Jet k lam rhoStar gp - k ^ 2 * D0Jet 1 * qHat10 D0Jet k lam rhoStar gp) /
    (D0Jet 0 * k ^ 2 + lam)

private def qHat12 (D0Jet : ℕ → ℝ) (k lam rhoStar gp : ℝ) : ℝ :=
  (12 * qHat04 D0Jet k lam rhoStar gp -
    k ^ 2 * (D0Jet 1 * qHat11 D0Jet k lam rhoStar gp +
      (D0Jet 2 / 2) * qHat10 D0Jet k lam rhoStar gp)) / (D0Jet 0 * k ^ 2 + 2 * lam)

private def wHat00 (D0Jet : ℕ → ℝ) (k alpha0 uStar : ℝ) : ℝ :=
  alpha0 * uStar / (D0Jet 0 * k ^ 2)

private def wHat01 (D0Jet : ℕ → ℝ) (k lam alpha0 uStar : ℝ) : ℝ :=
  (alpha0 - wHat00 D0Jet k alpha0 uStar * D0Jet 1 * k ^ 2) / (D0Jet 0 * k ^ 2 + lam)

private def wHat02 (D0Jet : ℕ → ℝ) (k lam alpha0 uStar : ℝ) : ℝ :=
  -k ^ 2 * (D0Jet 1 * wHat01 D0Jet k lam alpha0 uStar +
    (D0Jet 2 / 2) * wHat00 D0Jet k alpha0 uStar) / (D0Jet 0 * k ^ 2 + 2 * lam)

private def wHat03 (D0Jet : ℕ → ℝ) (k lam alpha0 uStar : ℝ) : ℝ :=
  -k ^ 2 * (D0Jet 1 * wHat02 D0Jet k lam alpha0 uStar +
    (D0Jet 2 / 2) * wHat01 D0Jet k lam alpha0 uStar +
    (D0Jet 3 / 6) * wHat00 D0Jet k alpha0 uStar) / (D0Jet 0 * k ^ 2 + 3 * lam)

private def c20Hat (D0Jet : ℕ → ℝ) (k lam beta alpha0 rhoStar gp gpp : ℝ) : ℝ :=
  alpha0 * (rhoStar * gpp + 2 * gp *
    (lam * qHat10 D0Jet k lam rhoStar gp + qHat02 D0Jet k lam rhoStar gp)) /
    (4 * (lam * beta - alpha0 * rhoStar * gp))

private def c22Hat (D0Jet : ℕ → ℝ) (Dc beta k lam alpha0 uStar rhoStar gp gpp : ℝ) : ℝ :=
  (rhoStar * gpp * wHat01 D0Jet (2 * k) lam alpha0 uStar +
    2 * gp * ((lam * qHat10 D0Jet k lam rhoStar gp + qHat02 D0Jet k lam rhoStar gp) *
      wHat01 D0Jet (2 * k) lam alpha0 uStar +
      2 * qHat01 D0Jet k lam rhoStar gp * wHat02 D0Jet (2 * k) lam alpha0 uStar)) /
    (4 * (4 * Dc * k ^ 2 + beta - rhoStar * gp * wHat01 D0Jet (2 * k) lam alpha0 uStar))

private def sHat02 (D0Jet : ℕ → ℝ) (k lam rhoStar gp : ℝ) : ℝ :=
  (1 / 2 : ℝ) * gp * lam * qHat01 D0Jet k lam rhoStar gp / (4 * D0Jet 0 * k ^ 2 + 2 * lam)

private def sHat03 (D0Jet : ℕ → ℝ) (k lam rhoStar gp : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * gp * lam * qHat02 D0Jet k lam rhoStar gp -
    4 * k ^ 2 * (D0Jet 1 * sHat02 D0Jet k lam rhoStar gp)) / (4 * D0Jet 0 * k ^ 2 + 3 * lam)

private def sHat04 (D0Jet : ℕ → ℝ) (k lam rhoStar gp : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * gp * lam * qHat03 D0Jet k lam rhoStar gp -
    4 * k ^ 2 * (D0Jet 1 * sHat03 D0Jet k lam rhoStar gp +
      (D0Jet 2 / 2) * sHat02 D0Jet k lam rhoStar gp)) / (4 * D0Jet 0 * k ^ 2 + 4 * lam)

private def sHat10 (D0Jet : ℕ → ℝ) (k lam rhoStar gp : ℝ) : ℝ :=
  (2 * sHat02 D0Jet k lam rhoStar gp - (gp / 2) * qHat01 D0Jet k lam rhoStar gp) /
    (4 * D0Jet 0 * k ^ 2)

private def sHat11 (D0Jet : ℕ → ℝ) (Dc beta k lam alpha0 uStar rhoStar gp gpp : ℝ) : ℝ :=
  (6 * sHat03 D0Jet k lam rhoStar gp - 4 * k ^ 2 * (D0Jet 1 * sHat10 D0Jet k lam rhoStar gp) -
    (gp / 2) * (2 * qHat02 D0Jet k lam rhoStar gp - lam * qHat10 D0Jet k lam rhoStar gp) +
    rhoStar * (gp * c22Hat D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp + gpp / 4)) /
    (4 * D0Jet 0 * k ^ 2 + lam)

private def sHat12 (D0Jet : ℕ → ℝ) (Dc beta k lam alpha0 uStar rhoStar gp gpp : ℝ) : ℝ :=
  (12 * sHat04 D0Jet k lam rhoStar gp -
    4 * k ^ 2 * (D0Jet 1 * sHat11 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp +
      (D0Jet 2 / 2) * sHat10 D0Jet k lam rhoStar gp) -
    (gp / 2) * (3 * qHat03 D0Jet k lam rhoStar gp - lam * qHat11 D0Jet k lam rhoStar gp)) /
    (4 * D0Jet 0 * k ^ 2 + 2 * lam)

private def sHat20 (D0Jet : ℕ → ℝ) (Dc beta k lam alpha0 uStar rhoStar gp gpp : ℝ) : ℝ :=
  (2 * sHat12 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp -
    (gp / 2) * qHat11 D0Jet k lam rhoStar gp) / (4 * D0Jet 0 * k ^ 2)

/-- Purely rational closed-form expression for `pitchforkCubicCoeffLead` after exact cancellation
of $\sqrt{2\pi}$ across all WKBJ coefficients and Laplace integrals. -/
def pitchforkCubicCoeffRat
    (D0Jet : ℕ → ℝ) (Dc beta k lam alpha0 uStar rhoStar gp gpp gppp : ℝ) : ℝ :=
  let c20 := c20Hat D0Jet k lam beta alpha0 rhoStar gp gpp
  let c22 := c22Hat D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp
  let I2 := ampInt2Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar
  let I3 := -lam * ((qHat10 D0Jet k lam rhoStar gp + qHat02 D0Jet k lam rhoStar gp / lam) *
      wHat01 D0Jet k lam alpha0 uStar +
    (2 / lam) * qHat01 D0Jet k lam rhoStar gp * wHat02 D0Jet k lam alpha0 uStar)
  let I4 := -(1 / lam) * gp *
      ((qHat02 D0Jet k lam rhoStar gp + lam * qHat10 D0Jet k lam rhoStar gp) *
        wHat02 D0Jet k lam alpha0 uStar +
      (3 / 2 : ℝ) * qHat01 D0Jet k lam rhoStar gp * wHat03 D0Jet k lam alpha0 uStar) -
    (rhoStar / lam) * (2 * c20 * gp + gpp / 2) * wHat02 D0Jet k lam alpha0 uStar
  let I5 := -lam * ((sHat20 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp +
      sHat12 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp / lam +
      3 * sHat04 D0Jet k lam rhoStar gp / lam ^ 2) * wHat01 D0Jet k lam alpha0 uStar +
    (2 / lam) * (sHat11 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp +
      3 * sHat03 D0Jet k lam rhoStar gp / lam) * wHat02 D0Jet k lam alpha0 uStar +
    (3 / lam) * (sHat10 D0Jet k lam rhoStar gp +
      3 * sHat02 D0Jet k lam rhoStar gp / lam) * wHat03 D0Jet k lam alpha0 uStar)
  pitchforkCubicCoeff gp gpp gppp c20 c22 I2 I3 I4 I5

private lemma pitchforkCubicCoeffRat_unfold
    (D0Jet : ℕ → ℝ) (Dc beta k lam alpha0 uStar rhoStar gp gpp gppp : ℝ) :
    pitchforkCubicCoeffRat D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp gppp =
      let c20 := c20Hat D0Jet k lam beta alpha0 rhoStar gp gpp
      let c22 := c22Hat D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp
      let I2 := ampInt2Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar
      let I3 := -lam * ((qHat10 D0Jet k lam rhoStar gp + qHat02 D0Jet k lam rhoStar gp / lam) *
          wHat01 D0Jet k lam alpha0 uStar +
        (2 / lam) * qHat01 D0Jet k lam rhoStar gp * wHat02 D0Jet k lam alpha0 uStar)
      let I4 := -(1 / lam) * gp *
          ((qHat02 D0Jet k lam rhoStar gp + lam * qHat10 D0Jet k lam rhoStar gp) *
            wHat02 D0Jet k lam alpha0 uStar +
          (3 / 2 : ℝ) * qHat01 D0Jet k lam rhoStar gp * wHat03 D0Jet k lam alpha0 uStar) -
        (rhoStar / lam) * (2 * c20 * gp + gpp / 2) * wHat02 D0Jet k lam alpha0 uStar
      let I5 := -lam * ((sHat20 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp +
          sHat12 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp / lam +
          3 * sHat04 D0Jet k lam rhoStar gp / lam ^ 2) * wHat01 D0Jet k lam alpha0 uStar +
        (2 / lam) * (sHat11 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp +
          3 * sHat03 D0Jet k lam rhoStar gp / lam) * wHat02 D0Jet k lam alpha0 uStar +
        (3 / lam) * (sHat10 D0Jet k lam rhoStar gp +
          3 * sHat02 D0Jet k lam rhoStar gp / lam) * wHat03 D0Jet k lam alpha0 uStar)
      pitchforkCubicCoeff gp gpp gppp c20 c22 I2 I3 I4 I5 := by rfl

private lemma qCoeff_eq_sqrt_mul_qHat (D0Jet : ℕ → ℝ) (k lam rhoStar gp : ℝ) :
    let S := Real.sqrt (lam ^ 3 / (2 * Real.pi))
    qCoeff D0Jet k lam rhoStar gp 0 1 = S * qHat01 D0Jet k lam rhoStar gp ∧
      qCoeff D0Jet k lam rhoStar gp 0 2 = S * qHat02 D0Jet k lam rhoStar gp ∧
      qCoeff D0Jet k lam rhoStar gp 0 3 = S * qHat03 D0Jet k lam rhoStar gp ∧
      qCoeff D0Jet k lam rhoStar gp 0 4 = S * qHat04 D0Jet k lam rhoStar gp ∧
      qCoeff D0Jet k lam rhoStar gp 1 0 = S * qHat10 D0Jet k lam rhoStar gp ∧
      qCoeff D0Jet k lam rhoStar gp 1 1 = S * qHat11 D0Jet k lam rhoStar gp ∧
      qCoeff D0Jet k lam rhoStar gp 1 2 = S * qHat12 D0Jet k lam rhoStar gp := by
  intro S
  have h01 : qCoeff D0Jet k lam rhoStar gp 0 1 = S * qHat01 D0Jet k lam rhoStar gp := by
    rw [qCoeff_zero_one]; dsimp only [S, qHat01]; ring
  have h02 : qCoeff D0Jet k lam rhoStar gp 0 2 = S * qHat02 D0Jet k lam rhoStar gp := by
    rw [qCoeff_zero_two, h01]; dsimp only [qHat02]; ring
  have h03 : qCoeff D0Jet k lam rhoStar gp 0 3 = S * qHat03 D0Jet k lam rhoStar gp := by
    rw [qCoeff_zero_succ D0Jet k lam rhoStar gp 2,
      show Finset.Icc 1 3 = insert 1 {2, 3} by decide,
      Finset.sum_insert (by simp), Finset.sum_pair (by norm_num)]
    simp only [Nat.reduceSubDiff, qCoeff_zero_zero, mul_zero, add_zero, h02, h01]
    dsimp only [qHat03]; norm_num; ring
  have h04 : qCoeff D0Jet k lam rhoStar gp 0 4 = S * qHat04 D0Jet k lam rhoStar gp := by
    rw [qCoeff_zero_succ D0Jet k lam rhoStar gp 3,
      show Finset.Icc 1 4 = insert 1 (insert 2 {3, 4}) by decide,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by norm_num)]
    simp only [Nat.reduceSubDiff, qCoeff_zero_zero, mul_zero, add_zero, h03, h02, h01]
    dsimp only [qHat04]; norm_num; ring
  have h10 : qCoeff D0Jet k lam rhoStar gp 1 0 = S * qHat10 D0Jet k lam rhoStar gp := by
    rw [qCoeff_one_zero, h02]; dsimp only [qHat10]; ring
  have h11 : qCoeff D0Jet k lam rhoStar gp 1 1 = S * qHat11 D0Jet k lam rhoStar gp := by
    rw [qCoeff_succ_succ D0Jet k lam rhoStar gp 0 0,
      show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
    simp only [Nat.reduceAdd, Nat.sub_self, h03, h10]
    dsimp only [qHat11]; norm_num; ring
  have h12 : qCoeff D0Jet k lam rhoStar gp 1 2 = S * qHat12 D0Jet k lam rhoStar gp := by
    rw [qCoeff_succ_succ D0Jet k lam rhoStar gp 0 1,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
    simp only [Nat.reduceAdd, Nat.reduceSubDiff, h04, h11, h10]
    dsimp only [qHat12]; norm_num; ring
  exact ⟨h01, h02, h03, h04, h10, h11, h12⟩

private lemma wCoeff_eq_wHat (D0Jet : ℕ → ℝ) (k lam alpha0 uStar : ℝ) :
    wCoeff D0Jet k lam alpha0 uStar 0 0 = wHat00 D0Jet k alpha0 uStar ∧
      wCoeff D0Jet k lam alpha0 uStar 0 1 = wHat01 D0Jet k lam alpha0 uStar ∧
      wCoeff D0Jet k lam alpha0 uStar 0 2 = wHat02 D0Jet k lam alpha0 uStar ∧
      wCoeff D0Jet k lam alpha0 uStar 0 3 = wHat03 D0Jet k lam alpha0 uStar := by
  have h00 : wCoeff D0Jet k lam alpha0 uStar 0 0 = wHat00 D0Jet k alpha0 uStar :=
    wCoeff_zero_zero D0Jet k lam alpha0 uStar
  have h01 : wCoeff D0Jet k lam alpha0 uStar 0 1 = wHat01 D0Jet k lam alpha0 uStar := by
    rw [wCoeff_zero_one, h00]; rfl
  have h02 : wCoeff D0Jet k lam alpha0 uStar 0 2 = wHat02 D0Jet k lam alpha0 uStar := by
    rw [wCoeff_zero_two, h01, h00]; rfl
  have h03 : wCoeff D0Jet k lam alpha0 uStar 0 3 = wHat03 D0Jet k lam alpha0 uStar := by
    rw [wCoeff_zero_three, h02, h01, h00]; rfl
  exact ⟨h00, h01, h02, h03⟩

/-- Exact identity `pitchforkCubicCoeffLead = pitchforkCubicCoeffRat` for all $\lambda > 0$. -/
theorem pitchforkCubicCoeffLead_eq_rat
    (D0Jet : ℕ → ℝ) (Dc beta k : ℝ) {lam : ℝ} (alpha0 uStar rhoStar gp gpp gppp : ℝ)
    (hlam : 0 < lam) :
    pitchforkCubicCoeffLead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp gppp =
      pitchforkCubicCoeffRat D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp gppp := by
  let S : ℝ := Real.sqrt (lam ^ 3 / (2 * Real.pi))
  obtain ⟨hq01, hq02, hq03, hq04, hq10, hq11, _⟩ := qCoeff_eq_sqrt_mul_qHat D0Jet k lam rhoStar gp
  obtain ⟨_, hw01, hw02, hw03⟩ := wCoeff_eq_wHat D0Jet k lam alpha0 uStar
  obtain ⟨_, hwt01, hwt02, _⟩ := wCoeff_eq_wHat D0Jet (2 * k) lam alpha0 uStar
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs8 : Real.sqrt (8 * Real.pi / lam ^ 3) * S = 2 := by
    dsimp only [S]
    rw [← Real.sqrt_mul (by positivity),
      show (8 * Real.pi / lam ^ 3) * (lam ^ 3 / (2 * Real.pi)) = 2 ^ 2 by
        field_simp [hlam.ne', hpi.ne']; ring,
      Real.sqrt_sq (by norm_num)]
  have hs23 : Real.sqrt (2 * Real.pi / lam ^ 3) * S = 1 := by
    dsimp only [S]
    rw [← Real.sqrt_mul (by positivity),
      show (2 * Real.pi / lam ^ 3) * (lam ^ 3 / (2 * Real.pi)) = 1 by
        field_simp [hlam.ne', hpi.ne'],
      Real.sqrt_one]
  have hs21 : Real.sqrt (2 * Real.pi / lam) * S = lam := by
    dsimp only [S]
    rw [← Real.sqrt_mul (by positivity),
      show (2 * Real.pi / lam) * (lam ^ 3 / (2 * Real.pi)) = lam ^ 2 by
        field_simp [hlam.ne', hpi.ne'],
      Real.sqrt_sq hlam.le]
  have hs25 : Real.sqrt (2 * Real.pi / lam ^ 5) * S = 1 / lam := by
    dsimp only [S]
    rw [← Real.sqrt_mul (by positivity),
      show (2 * Real.pi / lam ^ 5) * (lam ^ 3 / (2 * Real.pi)) = (1 / lam) ^ 2 by
        field_simp [hlam.ne', hpi.ne'],
      Real.sqrt_sq (by positivity)]
  have hc20 : c20Lead D0Jet k lam beta alpha0 rhoStar gp gpp =
      c20Hat D0Jet k lam beta alpha0 rhoStar gp gpp := by
    rw [c20Lead_def, hq10, hq02]
    have hmul : Real.sqrt (8 * Real.pi / lam ^ 3) * gp *
        (lam * (S * qHat10 D0Jet k lam rhoStar gp) + S * qHat02 D0Jet k lam rhoStar gp) =
        2 * gp * (lam * qHat10 D0Jet k lam rhoStar gp + qHat02 D0Jet k lam rhoStar gp) := by
      linear_combination gp * (lam * qHat10 D0Jet k lam rhoStar gp +
        qHat02 D0Jet k lam rhoStar gp) * hs8
    rw [hmul]; rfl
  have hc22 : c22Lead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp =
      c22Hat D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp := by
    rw [c22Lead_def, hq10, hq02, hq01, hwt01, hwt02]
    have hmul : 2 * gp * Real.sqrt (2 * Real.pi / lam ^ 3) *
        ((lam * (S * qHat10 D0Jet k lam rhoStar gp) + S * qHat02 D0Jet k lam rhoStar gp) *
            wHat01 D0Jet (2 * k) lam alpha0 uStar +
          2 * (S * qHat01 D0Jet k lam rhoStar gp) * wHat02 D0Jet (2 * k) lam alpha0 uStar) =
        2 * gp * ((lam * qHat10 D0Jet k lam rhoStar gp + qHat02 D0Jet k lam rhoStar gp) *
          wHat01 D0Jet (2 * k) lam alpha0 uStar +
          2 * qHat01 D0Jet k lam rhoStar gp * wHat02 D0Jet (2 * k) lam alpha0 uStar) := by
      linear_combination 2 * gp * ((lam * qHat10 D0Jet k lam rhoStar gp +
        qHat02 D0Jet k lam rhoStar gp) * wHat01 D0Jet (2 * k) lam alpha0 uStar +
        2 * qHat01 D0Jet k lam rhoStar gp * wHat02 D0Jet (2 * k) lam alpha0 uStar) * hs23
    rw [hmul]; rfl
  let c22 : ℝ := c22Lead D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp
  have hs02 : sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 = S * sHat02 D0Jet k lam rhoStar gp := by
    rw [sCoeff_zero_two, hq01]; dsimp only [sHat02]; ring
  have hs03 : sCoeff D0Jet k lam rhoStar gp gpp c22 0 3 = S * sHat03 D0Jet k lam rhoStar gp := by
    rw [sCoeff_zero_add_two D0Jet k lam rhoStar gp gpp c22 1,
      show Finset.Icc 1 3 = insert 1 {2, 3} by decide,
      Finset.sum_insert (by simp), Finset.sum_pair (by norm_num)]
    simp only [Nat.reduceSubDiff, sCoeff_zero_one, sCoeff_zero_zero, mul_zero, add_zero, hq02, hs02]
    dsimp only [sHat03]; norm_num; ring
  have hs04 : sCoeff D0Jet k lam rhoStar gp gpp c22 0 4 = S * sHat04 D0Jet k lam rhoStar gp := by
    rw [sCoeff_zero_add_two D0Jet k lam rhoStar gp gpp c22 2,
      show Finset.Icc 1 4 = insert 1 (insert 2 {3, 4}) by decide,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by norm_num)]
    simp only [Nat.reduceSubDiff, sCoeff_zero_one, sCoeff_zero_zero, mul_zero, add_zero,
      hq03, hs03, hs02]
    dsimp only [sHat04]; norm_num; ring
  have hs10 : sCoeff D0Jet k lam rhoStar gp gpp c22 1 0 = S * sHat10 D0Jet k lam rhoStar gp := by
    rw [sCoeff_succ_zero, hs02, hq01]; dsimp only [sHat10]; ring
  have hs11 : sCoeff D0Jet k lam rhoStar gp gpp c22 1 1 =
      S * sHat11 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp := by
    rw [sCoeff_succ_succ D0Jet k lam rhoStar gp gpp c22 0 0,
      show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
    have hite : (if (0 : ℕ) + 1 = 1 ∧ (0 : ℕ) + 1 = 1 then
        rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4) else 0) =
        rhoStar * S * (gp * c22Hat D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp + gpp / 4) := by
      simp only [zero_add, and_self, ↓reduceIte]
      dsimp only [c22, S]
      rw [hc22]
    rw [hite]
    simp only [zero_add, Nat.sub_self, hs03, hs10, hq02, hq10]
    dsimp only [sHat11]; norm_num; ring
  have hs12 : sCoeff D0Jet k lam rhoStar gp gpp c22 1 2 =
      S * sHat12 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp := by
    rw [sCoeff_succ_succ D0Jet k lam rhoStar gp gpp c22 0 1,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
    have hite : (if (0 : ℕ) + 1 = 1 ∧ (1 : ℕ) + 1 = 1 then
        rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi)) * (gp * c22 + gpp / 4) else 0) = 0 := by
      simp only [zero_add, Nat.reduceEqDiff, and_false, ↓reduceIte]
    rw [hite]
    simp only [zero_add, Nat.reduceAdd, Nat.reduceSubDiff, hs04, hs11, hs10, hq03, hq11]
    dsimp only [sHat12]; norm_num; ring
  have hs20 : sCoeff D0Jet k lam rhoStar gp gpp c22 2 0 =
      S * sHat20 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp := by
    rw [sCoeff_succ_zero, hs12, hq11]; dsimp only [sHat20]; ring
  have hI3 : ampInt3Lead D0Jet k lam alpha0 uStar rhoStar gp =
      -lam * ((qHat10 D0Jet k lam rhoStar gp + qHat02 D0Jet k lam rhoStar gp / lam) *
          wHat01 D0Jet k lam alpha0 uStar +
        (2 / lam) * qHat01 D0Jet k lam rhoStar gp * wHat02 D0Jet k lam alpha0 uStar) := by
    rw [ampInt3Lead_def, hq10, hq02, hq01, hw01, hw02]
    set X := (qHat10 D0Jet k lam rhoStar gp + qHat02 D0Jet k lam rhoStar gp / lam) *
        wHat01 D0Jet k lam alpha0 uStar +
      (2 / lam) * qHat01 D0Jet k lam rhoStar gp * wHat02 D0Jet k lam alpha0 uStar
    have hmul : -Real.sqrt (2 * Real.pi / lam) *
        ((S * qHat10 D0Jet k lam rhoStar gp + S * qHat02 D0Jet k lam rhoStar gp / lam) *
            wHat01 D0Jet k lam alpha0 uStar +
          (2 / lam) * (S * qHat01 D0Jet k lam rhoStar gp) * wHat02 D0Jet k lam alpha0 uStar) =
        -(Real.sqrt (2 * Real.pi / lam) * S) * X := by dsimp only [X]; ring
    rw [hmul, hs21]
  have hI4 : ampInt4Lead D0Jet k lam alpha0 uStar rhoStar gp gpp
        (c20Lead D0Jet k lam beta alpha0 rhoStar gp gpp) =
      -(1 / lam) * gp * ((qHat02 D0Jet k lam rhoStar gp + lam * qHat10 D0Jet k lam rhoStar gp) *
          wHat02 D0Jet k lam alpha0 uStar +
        (3 / 2 : ℝ) * qHat01 D0Jet k lam rhoStar gp * wHat03 D0Jet k lam alpha0 uStar) -
      (rhoStar / lam) * (2 * c20Hat D0Jet k lam beta alpha0 rhoStar gp gpp * gp + gpp / 2) *
        wHat02 D0Jet k lam alpha0 uStar := by
    rw [ampInt4Lead_def, hc20, hq02, hq10, hq01, hw02, hw03]
    set Y := (qHat02 D0Jet k lam rhoStar gp + lam * qHat10 D0Jet k lam rhoStar gp) *
        wHat02 D0Jet k lam alpha0 uStar +
      (3 / 2 : ℝ) * qHat01 D0Jet k lam rhoStar gp * wHat03 D0Jet k lam alpha0 uStar
    have hmul : -Real.sqrt (2 * Real.pi / lam ^ 5) * gp *
        ((S * qHat02 D0Jet k lam rhoStar gp + lam * (S * qHat10 D0Jet k lam rhoStar gp)) *
            wHat02 D0Jet k lam alpha0 uStar +
          (3 / 2 : ℝ) * (S * qHat01 D0Jet k lam rhoStar gp) * wHat03 D0Jet k lam alpha0 uStar) =
        -(Real.sqrt (2 * Real.pi / lam ^ 5) * S) * gp * Y := by dsimp only [Y]; ring
    rw [hmul, hs25]
  have hI5 : ampInt5Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c22 =
      -lam * ((sHat20 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp +
          sHat12 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp / lam +
          3 * sHat04 D0Jet k lam rhoStar gp / lam ^ 2) * wHat01 D0Jet k lam alpha0 uStar +
        (2 / lam) * (sHat11 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp +
          3 * sHat03 D0Jet k lam rhoStar gp / lam) * wHat02 D0Jet k lam alpha0 uStar +
        (3 / lam) * (sHat10 D0Jet k lam rhoStar gp +
          3 * sHat02 D0Jet k lam rhoStar gp / lam) * wHat03 D0Jet k lam alpha0 uStar) := by
    rw [ampInt5Lead_def, hs20, hs12, hs04, hs11, hs03, hs10, hs02, hw01, hw02, hw03]
    set Z := (sHat20 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp +
        sHat12 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp / lam +
        3 * sHat04 D0Jet k lam rhoStar gp / lam ^ 2) * wHat01 D0Jet k lam alpha0 uStar +
      (2 / lam) * (sHat11 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp +
        3 * sHat03 D0Jet k lam rhoStar gp / lam) * wHat02 D0Jet k lam alpha0 uStar +
      (3 / lam) * (sHat10 D0Jet k lam rhoStar gp +
        3 * sHat02 D0Jet k lam rhoStar gp / lam) * wHat03 D0Jet k lam alpha0 uStar
    have hmul : -Real.sqrt (2 * Real.pi / lam) *
        ((S * sHat20 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp +
            S * sHat12 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp / lam +
            3 * (S * sHat04 D0Jet k lam rhoStar gp) / lam ^ 2) * wHat01 D0Jet k lam alpha0 uStar +
          (2 / lam) * (S * sHat11 D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp +
            3 * (S * sHat03 D0Jet k lam rhoStar gp) / lam) * wHat02 D0Jet k lam alpha0 uStar +
          (3 / lam) * (S * sHat10 D0Jet k lam rhoStar gp +
            3 * (S * sHat02 D0Jet k lam rhoStar gp) / lam) * wHat03 D0Jet k lam alpha0 uStar) =
        -(Real.sqrt (2 * Real.pi / lam) * S) * Z := by dsimp only [Z]; ring
    rw [hmul, hs21]
  change _ = pitchforkCubicCoeffRat D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp gppp
  rw [pitchforkCubicCoeffLead_def, hI4, hc20, hI3]
  change pitchforkCubicCoeff gp gpp gppp _ c22 _ _ _ (ampInt5Lead _ _ _ _ _ _ _ _ c22) = _
  rw [hI5]; dsimp only [c22]; rw [hc22]; rfl

/-- Explicit nested-`let` rational expansion of `pitchforkCubicCoeffRat` for exact rational
evaluation without exposing internal recurrence helpers. -/
theorem pitchforkCubicCoeffRat_eq_let
    (D0Jet : ℕ → ℝ) (Dc beta k lam alpha0 uStar rhoStar gp gpp gppp : ℝ) :
    pitchforkCubicCoeffRat D0Jet Dc beta k lam alpha0 uStar rhoStar gp gpp gppp =
      let q01 := rhoStar * gp / (D0Jet 0 * k ^ 2 + lam)
      let q02 := -k ^ 2 * D0Jet 1 * q01 / (D0Jet 0 * k ^ 2 + 2 * lam)
      let q03 := -k ^ 2 * (D0Jet 1 * q02 + (D0Jet 2 / 2) * q01) / (D0Jet 0 * k ^ 2 + 3 * lam)
      let q10 := 2 * q02 / (D0Jet 0 * k ^ 2)
      let q11 := (6 * q03 - k ^ 2 * D0Jet 1 * q10) / (D0Jet 0 * k ^ 2 + lam)
      let w00 := alpha0 * uStar / (D0Jet 0 * k ^ 2)
      let w01 := (alpha0 - w00 * D0Jet 1 * k ^ 2) / (D0Jet 0 * k ^ 2 + lam)
      let w02 := -k ^ 2 * (D0Jet 1 * w01 + (D0Jet 2 / 2) * w00) / (D0Jet 0 * k ^ 2 + 2 * lam)
      let w03 := -k ^ 2 * (D0Jet 1 * w02 + (D0Jet 2 / 2) * w01 + (D0Jet 3 / 6) * w00) /
        (D0Jet 0 * k ^ 2 + 3 * lam)
      let wt00 := alpha0 * uStar / (D0Jet 0 * (2 * k) ^ 2)
      let wt01 := (alpha0 - wt00 * D0Jet 1 * (2 * k) ^ 2) / (D0Jet 0 * (2 * k) ^ 2 + lam)
      let wt02 := -(2 * k) ^ 2 * (D0Jet 1 * wt01 + (D0Jet 2 / 2) * wt00) /
        (D0Jet 0 * (2 * k) ^ 2 + 2 * lam)
      let c20 := alpha0 * (rhoStar * gpp + 2 * gp * (lam * q10 + q02)) /
        (4 * (lam * beta - alpha0 * rhoStar * gp))
      let c22 := (rhoStar * gpp * wt01 +
        2 * gp * ((lam * q10 + q02) * wt01 + 2 * q01 * wt02)) /
        (4 * (4 * Dc * k ^ 2 + beta - rhoStar * gp * wt01))
      let s02 := (1 / 2 : ℝ) * gp * lam * q01 / (4 * D0Jet 0 * k ^ 2 + 2 * lam)
      let s03 := ((1 / 2 : ℝ) * gp * lam * q02 - 4 * k ^ 2 * (D0Jet 1 * s02)) /
        (4 * D0Jet 0 * k ^ 2 + 3 * lam)
      let s04 := ((1 / 2 : ℝ) * gp * lam * q03 -
        4 * k ^ 2 * (D0Jet 1 * s03 + (D0Jet 2 / 2) * s02)) / (4 * D0Jet 0 * k ^ 2 + 4 * lam)
      let s10 := (2 * s02 - (gp / 2) * q01) / (4 * D0Jet 0 * k ^ 2)
      let s11 := (6 * s03 - 4 * k ^ 2 * (D0Jet 1 * s10) - (gp / 2) * (2 * q02 - lam * q10) +
        rhoStar * (gp * c22 + gpp / 4)) / (4 * D0Jet 0 * k ^ 2 + lam)
      let s12 := (12 * s04 - 4 * k ^ 2 * (D0Jet 1 * s11 + (D0Jet 2 / 2) * s10) -
        (gp / 2) * (3 * q03 - lam * q11)) / (4 * D0Jet 0 * k ^ 2 + 2 * lam)
      let s20 := (2 * s12 - (gp / 2) * q11) / (4 * D0Jet 0 * k ^ 2)
      let I2 := alpha0 * rhoStar * (uStar * (D0Jet 1 / D0Jet 0) - 1) / (D0Jet 0 * k ^ 2 + lam)
      let I3 := -lam * ((q10 + q02 / lam) * w01 + (2 / lam) * q01 * w02)
      let I4 := -(1 / lam) * gp * ((q02 + lam * q10) * w02 + (3 / 2 : ℝ) * q01 * w03) -
        (rhoStar / lam) * (2 * c20 * gp + gpp / 2) * w02
      let I5 := -lam * ((s20 + s12 / lam + 3 * s04 / lam ^ 2) * w01 +
        (2 / lam) * (s11 + 3 * s03 / lam) * w02 + (3 / lam) * (s10 + 3 * s02 / lam) * w03)
      (c20 + c22 / 2) * (gpp * I2 + gp * I3) + (gppp * I2 + 3 * gpp * I3) / 8 +
        gp * (I4 + I5 / 2) := by
  dsimp only [pitchforkCubicCoeffRat, c20Hat, c22Hat, sHat20, sHat12, sHat11, sHat10, sHat04,
    sHat03, sHat02, qHat11, qHat10, qHat03, qHat02, qHat01, wHat03, wHat02, wHat01, wHat00]
  rw [pitchforkCubicCoeff_def, ampInt2Lead_def]

/-- Continuity of `pitchforkCubicCoeffRat` along any parameter curve on `S` where the motility
jet, steady states, and kinetic derivatives vary continuously, $D_0 > 0$, $k \neq 0$,
$\lambda > 0$, and the $c_{20}$ and $c_{22}$ denominators do not vanish. -/
theorem continuousOn_pitchforkCubicCoeffRat {S : Set ℝ} {D0Jet : ℝ → ℕ → ℝ}
    {Dc beta k lam alpha0 : ℝ} {uF rhoF gpF gppF gpppF : ℝ → ℝ}
    (hk : k ≠ 0) (hlam : 0 < lam)
    (hD0_pos : ∀ rho ∈ S, 0 < D0Jet rho 0)
    (hD0_cont : ContinuousOn (fun rho ↦ D0Jet rho 0) S)
    (hD1_cont : ContinuousOn (fun rho ↦ D0Jet rho 1) S)
    (hD2_cont : ContinuousOn (fun rho ↦ D0Jet rho 2) S)
    (hD3_cont : ContinuousOn (fun rho ↦ D0Jet rho 3) S)
    (hu_cont : ContinuousOn uF S) (hrho_cont : ContinuousOn rhoF S)
    (hgp_cont : ContinuousOn gpF S) (hgpp_cont : ContinuousOn gppF S)
    (hgppp_cont : ContinuousOn gpppF S)
    (hc20_den : ∀ rho ∈ S, lam * beta - alpha0 * rhoF rho * gpF rho ≠ 0)
    (hc22_den : ∀ rho ∈ S, 4 * Dc * k ^ 2 + beta -
      rhoF rho * gpF rho * wCoeff (D0Jet rho) (2 * k) lam alpha0 (uF rho) 0 1 ≠ 0) :
    ContinuousOn (fun rho ↦ pitchforkCubicCoeffRat (D0Jet rho) Dc beta k lam alpha0
      (uF rho) (rhoF rho) (gpF rho) (gppF rho) (gpppF rho)) S := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hk2_2 : 0 < (2 * k) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero two_ne_zero hk)
  have hden_q : ∀ c : ℝ, 0 ≤ c → ∀ rho ∈ S, D0Jet rho 0 * k ^ 2 + c * lam ≠ 0 :=
    fun c hc rho hr ↦ by have := hD0_pos rho hr; positivity
  have hden_w : ∀ k' : ℝ, k' ≠ 0 → ∀ c : ℝ, 0 ≤ c →
      ∀ rho ∈ S, D0Jet rho 0 * k' ^ 2 + c * lam ≠ 0 := fun k' hk' c hc rho hr ↦ by
    have := hD0_pos rho hr; have hk'2 : 0 < k' ^ 2 := sq_pos_of_ne_zero hk'; positivity
  have hden_s : ∀ c : ℝ, 0 ≤ c → ∀ rho ∈ S, 4 * D0Jet rho 0 * k ^ 2 + c * lam ≠ 0 :=
    fun c hc rho hr ↦ by have := hD0_pos rho hr; positivity
  have hq01 : ContinuousOn (fun rho ↦ qHat01 (D0Jet rho) k lam (rhoF rho) (gpF rho)) S :=
    (hrho_cont.mul hgp_cont).div
      ((hD0_cont.mul continuousOn_const).add continuousOn_const)
      fun rho hr ↦ by simpa using hden_q 1 zero_le_one rho hr
  have hq02 : ContinuousOn (fun rho ↦ qHat02 (D0Jet rho) k lam (rhoF rho) (gpF rho)) S :=
    (((continuousOn_const.mul hD1_cont).mul hq01)).div
      ((hD0_cont.mul continuousOn_const).add continuousOn_const)
      (hden_q 2 (by norm_num))
  have hq03 : ContinuousOn (fun rho ↦ qHat03 (D0Jet rho) k lam (rhoF rho) (gpF rho)) S :=
    (continuousOn_const.mul ((hD1_cont.mul hq02).add
      ((hD2_cont.div continuousOn_const fun _ _ ↦ two_ne_zero).mul hq01))).div
      ((hD0_cont.mul continuousOn_const).add continuousOn_const)
      (hden_q 3 (by norm_num))
  have hq04 : ContinuousOn (fun rho ↦ qHat04 (D0Jet rho) k lam (rhoF rho) (gpF rho)) S :=
    (continuousOn_const.mul (((hD1_cont.mul hq03).add
      ((hD2_cont.div continuousOn_const fun _ _ ↦ two_ne_zero).mul hq02)).add
      ((hD3_cont.div continuousOn_const fun _ _ ↦ by norm_num).mul hq01))).div
      ((hD0_cont.mul continuousOn_const).add continuousOn_const)
      (hden_q 4 (by norm_num))
  have hq10 : ContinuousOn (fun rho ↦ qHat10 (D0Jet rho) k lam (rhoF rho) (gpF rho)) S :=
    (continuousOn_const.mul hq02).div (hD0_cont.mul continuousOn_const)
      fun rho hr ↦ by simpa using hden_q 0 le_rfl rho hr
  have hq11 : ContinuousOn (fun rho ↦ qHat11 (D0Jet rho) k lam (rhoF rho) (gpF rho)) S :=
    ((continuousOn_const.mul hq03).sub ((continuousOn_const.mul hD1_cont).mul hq10)).div
      ((hD0_cont.mul continuousOn_const).add continuousOn_const)
      fun rho hr ↦ by simpa using hden_q 1 zero_le_one rho hr
  have hw0 : ∀ k' : ℝ, k' ≠ 0 → ContinuousOn (fun rho ↦ wHat00 (D0Jet rho) k' alpha0 (uF rho)) S :=
    fun k' hk' ↦ (continuousOn_const.mul hu_cont).div (hD0_cont.mul continuousOn_const)
      fun rho hr ↦ by simpa using hden_w k' hk' 0 le_rfl rho hr
  have hw1 : ∀ k' : ℝ, k' ≠ 0 →
      ContinuousOn (fun rho ↦ wHat01 (D0Jet rho) k' lam alpha0 (uF rho)) S := fun k' hk' ↦
    (continuousOn_const.sub (((hw0 k' hk').mul hD1_cont).mul continuousOn_const)).div
      ((hD0_cont.mul continuousOn_const).add continuousOn_const)
      fun rho hr ↦ by simpa using hden_w k' hk' 1 zero_le_one rho hr
  have hw2 : ∀ k' : ℝ, k' ≠ 0 →
      ContinuousOn (fun rho ↦ wHat02 (D0Jet rho) k' lam alpha0 (uF rho)) S := fun k' hk' ↦
    (continuousOn_const.mul ((hD1_cont.mul (hw1 k' hk')).add
      ((hD2_cont.div continuousOn_const fun _ _ ↦ two_ne_zero).mul (hw0 k' hk')))).div
      ((hD0_cont.mul continuousOn_const).add continuousOn_const)
      (hden_w k' hk' 2 (by norm_num))
  have hw3 : ContinuousOn (fun rho ↦ wHat03 (D0Jet rho) k lam alpha0 (uF rho)) S :=
    (continuousOn_const.mul (((hD1_cont.mul (hw2 k hk)).add
      ((hD2_cont.div continuousOn_const fun _ _ ↦ two_ne_zero).mul (hw1 k hk))).add
      ((hD3_cont.div continuousOn_const fun _ _ ↦ by norm_num).mul (hw0 k hk)))).div
      ((hD0_cont.mul continuousOn_const).add continuousOn_const)
      (hden_w k hk 3 (by norm_num))
  have hw1_k := hw1 k hk
  have hw2_k := hw2 k hk
  have hw1_2k := hw1 (2 * k) (mul_ne_zero two_ne_zero hk)
  have hw2_2k := hw2 (2 * k) (mul_ne_zero two_ne_zero hk)
  have hc20 : ContinuousOn (fun rho ↦
      c20Hat (D0Jet rho) k lam beta alpha0 (rhoF rho) (gpF rho) (gppF rho)) S :=
    (continuousOn_const.mul ((hrho_cont.mul hgpp_cont).add
      ((continuousOn_const.mul hgp_cont).mul ((continuousOn_const.mul hq10).add hq02)))).div
      (continuousOn_const.mul (continuousOn_const.sub
        ((continuousOn_const.mul hrho_cont).mul hgp_cont)))
      fun rho hr ↦ mul_ne_zero (by norm_num) (hc20_den rho hr)
  have hc22 : ContinuousOn (fun rho ↦
      c22Hat (D0Jet rho) Dc beta k lam alpha0 (uF rho) (rhoF rho) (gpF rho) (gppF rho)) S :=
    (((hrho_cont.mul hgpp_cont).mul hw1_2k).add ((continuousOn_const.mul hgp_cont).mul
      ((((continuousOn_const.mul hq10).add hq02).mul hw1_2k).add
        ((continuousOn_const.mul hq01).mul hw2_2k)))).div
      (continuousOn_const.mul (continuousOn_const.sub ((hrho_cont.mul hgp_cont).mul hw1_2k)))
      fun rho hr ↦ by
        have hw_eq := (wCoeff_eq_wHat (D0Jet rho) (2 * k) lam alpha0 (uF rho)).2.1
        rw [← hw_eq]
        exact mul_ne_zero (by norm_num) (hc22_den rho hr)
  have hs02 : ContinuousOn (fun rho ↦ sHat02 (D0Jet rho) k lam (rhoF rho) (gpF rho)) S :=
    (((continuousOn_const.mul hgp_cont).mul continuousOn_const).mul hq01).div
      (((continuousOn_const.mul hD0_cont).mul continuousOn_const).add continuousOn_const)
      (hden_s 2 (by norm_num))
  have hs03 : ContinuousOn (fun rho ↦ sHat03 (D0Jet rho) k lam (rhoF rho) (gpF rho)) S :=
    ((((continuousOn_const.mul hgp_cont).mul continuousOn_const).mul hq02).sub
      (continuousOn_const.mul (hD1_cont.mul hs02))).div
      (((continuousOn_const.mul hD0_cont).mul continuousOn_const).add continuousOn_const)
      (hden_s 3 (by norm_num))
  have hs04 : ContinuousOn (fun rho ↦ sHat04 (D0Jet rho) k lam (rhoF rho) (gpF rho)) S :=
    ((((continuousOn_const.mul hgp_cont).mul continuousOn_const).mul hq03).sub
      (continuousOn_const.mul ((hD1_cont.mul hs03).add
        ((hD2_cont.div continuousOn_const fun _ _ ↦ two_ne_zero).mul hs02)))).div
      (((continuousOn_const.mul hD0_cont).mul continuousOn_const).add continuousOn_const)
      (hden_s 4 (by norm_num))
  have hs10 : ContinuousOn (fun rho ↦ sHat10 (D0Jet rho) k lam (rhoF rho) (gpF rho)) S :=
    ((continuousOn_const.mul hs02).sub
      ((hgp_cont.div continuousOn_const fun _ _ ↦ two_ne_zero).mul hq01)).div
      ((continuousOn_const.mul hD0_cont).mul continuousOn_const)
      fun rho hr ↦ by simpa using hden_s 0 le_rfl rho hr
  have hs11 : ContinuousOn (fun rho ↦
      sHat11 (D0Jet rho) Dc beta k lam alpha0 (uF rho) (rhoF rho) (gpF rho) (gppF rho)) S :=
    ((((continuousOn_const.mul hs03).sub (continuousOn_const.mul (hD1_cont.mul hs10))).sub
      ((hgp_cont.div continuousOn_const fun _ _ ↦ two_ne_zero).mul
        ((continuousOn_const.mul hq02).sub (continuousOn_const.mul hq10)))).add
      (hrho_cont.mul ((hgp_cont.mul hc22).add
        (hgpp_cont.div continuousOn_const fun _ _ ↦ by norm_num)))).div
      (((continuousOn_const.mul hD0_cont).mul continuousOn_const).add continuousOn_const)
      fun rho hr ↦ by simpa using hden_s 1 zero_le_one rho hr
  have hs12 : ContinuousOn (fun rho ↦
      sHat12 (D0Jet rho) Dc beta k lam alpha0 (uF rho) (rhoF rho) (gpF rho) (gppF rho)) S :=
    (((continuousOn_const.mul hs04).sub (continuousOn_const.mul ((hD1_cont.mul hs11).add
      ((hD2_cont.div continuousOn_const fun _ _ ↦ two_ne_zero).mul hs10)))).sub
      ((hgp_cont.div continuousOn_const fun _ _ ↦ two_ne_zero).mul
        ((continuousOn_const.mul hq03).sub (continuousOn_const.mul hq11)))).div
      (((continuousOn_const.mul hD0_cont).mul continuousOn_const).add continuousOn_const)
      (hden_s 2 (by norm_num))
  have hs20 : ContinuousOn (fun rho ↦
      sHat20 (D0Jet rho) Dc beta k lam alpha0 (uF rho) (rhoF rho) (gpF rho) (gppF rho)) S :=
    ((continuousOn_const.mul hs12).sub
      ((hgp_cont.div continuousOn_const fun _ _ ↦ two_ne_zero).mul hq11)).div
      ((continuousOn_const.mul hD0_cont).mul continuousOn_const)
      fun rho hr ↦ by simpa using hden_s 0 le_rfl rho hr
  have hI2 : ContinuousOn (fun rho ↦
      ampInt2Lead (D0Jet rho 0) (D0Jet rho 1) k lam alpha0 (rhoF rho) (uF rho)) S := by
    simp_rw [ampInt2Lead_def]
    exact ((continuousOn_const.mul hrho_cont).mul
      ((hu_cont.mul (hD1_cont.div hD0_cont fun rho hr ↦ (hD0_pos rho hr).ne')).sub
        continuousOn_const)).div
      ((hD0_cont.mul continuousOn_const).add continuousOn_const)
      fun rho hr ↦ by simpa using hden_q 1 zero_le_one rho hr
  have hI3 : ContinuousOn (fun rho ↦ -lam * ((qHat10 (D0Jet rho) k lam (rhoF rho) (gpF rho) +
      qHat02 (D0Jet rho) k lam (rhoF rho) (gpF rho) / lam) *
      wHat01 (D0Jet rho) k lam alpha0 (uF rho) + (2 / lam) *
      qHat01 (D0Jet rho) k lam (rhoF rho) (gpF rho) *
      wHat02 (D0Jet rho) k lam alpha0 (uF rho))) S :=
    continuousOn_const.mul (((hq10.add (hq02.div continuousOn_const fun _ _ ↦ hlam.ne')).mul
      hw1_k).add ((continuousOn_const.mul hq01).mul hw2_k))
  have hI4 : ContinuousOn (fun rho ↦ -(1 / lam) * gpF rho *
      ((qHat02 (D0Jet rho) k lam (rhoF rho) (gpF rho) +
          lam * qHat10 (D0Jet rho) k lam (rhoF rho) (gpF rho)) *
          wHat02 (D0Jet rho) k lam alpha0 (uF rho) +
        (3 / 2 : ℝ) * qHat01 (D0Jet rho) k lam (rhoF rho) (gpF rho) *
          wHat03 (D0Jet rho) k lam alpha0 (uF rho)) -
      (rhoF rho / lam) * (2 * c20Hat (D0Jet rho) k lam beta alpha0 (rhoF rho) (gpF rho)
        (gppF rho) * gpF rho + gppF rho / 2) * wHat02 (D0Jet rho) k lam alpha0 (uF rho)) S :=
    ((continuousOn_const.mul hgp_cont).mul (((hq02.add (continuousOn_const.mul hq10)).mul
      hw2_k).add ((continuousOn_const.mul hq01).mul hw3))).sub
      (((hrho_cont.div continuousOn_const fun _ _ ↦ hlam.ne').mul
        (((continuousOn_const.mul hc20).mul hgp_cont).add
          (hgpp_cont.div continuousOn_const fun _ _ ↦ two_ne_zero))).mul hw2_k)
  have hI5 : ContinuousOn (fun rho ↦ -lam * ((sHat20 (D0Jet rho) Dc beta k lam alpha0 (uF rho)
        (rhoF rho) (gpF rho) (gppF rho) +
      sHat12 (D0Jet rho) Dc beta k lam alpha0 (uF rho) (rhoF rho) (gpF rho) (gppF rho) / lam +
      3 * sHat04 (D0Jet rho) k lam (rhoF rho) (gpF rho) / lam ^ 2) *
        wHat01 (D0Jet rho) k lam alpha0 (uF rho) +
      (2 / lam) * (sHat11 (D0Jet rho) Dc beta k lam alpha0 (uF rho) (rhoF rho) (gpF rho)
          (gppF rho) +
        3 * sHat03 (D0Jet rho) k lam (rhoF rho) (gpF rho) / lam) *
          wHat02 (D0Jet rho) k lam alpha0 (uF rho) +
      (3 / lam) * (sHat10 (D0Jet rho) k lam (rhoF rho) (gpF rho) +
        3 * sHat02 (D0Jet rho) k lam (rhoF rho) (gpF rho) / lam) *
          wHat03 (D0Jet rho) k lam alpha0 (uF rho))) S :=
    continuousOn_const.mul (((((hs20.add (hs12.div continuousOn_const fun _ _ ↦ hlam.ne')).add
      ((continuousOn_const.mul hs04).div continuousOn_const fun _ _ ↦ pow_ne_zero 2 hlam.ne')
      ).mul hw1_k).add ((continuousOn_const.mul (hs11.add
        ((continuousOn_const.mul hs03).div continuousOn_const fun _ _ ↦ hlam.ne'))).mul
          hw2_k)).add ((continuousOn_const.mul (hs10.add
        ((continuousOn_const.mul hs02).div continuousOn_const fun _ _ ↦ hlam.ne'))).mul hw3))
  simp_rw [pitchforkCubicCoeffRat_unfold, pitchforkCubicCoeff_def]
  exact (((hc20.add (hc22.div continuousOn_const fun _ _ ↦ two_ne_zero)).mul
    ((hgpp_cont.mul hI2).add (hgp_cont.mul hI3))).add
    (((hgppp_cont.mul hI2).add ((continuousOn_const.mul hgpp_cont).mul hI3)).div
      continuousOn_const fun _ _ ↦ by norm_num)).add
    (hgp_cont.mul (hI4.add (hI5.div continuousOn_const fun _ _ ↦ two_ne_zero)))

end Papers.arxiv_2510_20781
