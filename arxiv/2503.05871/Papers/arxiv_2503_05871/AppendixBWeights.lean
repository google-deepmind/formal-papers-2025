module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Carballo, Christiana Pantelidou,
   Benjamin Withers, "Non-modal effects in black hole perturbation theory: Transient
   Superradiance", arXiv:2503.05871 (v1), https://arxiv.org/abs/2503.05871v1, DOI:
   https://doi.org/10.1007/JHEP08(2025)179. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2503_05871.Background

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B Energy and Charge Coefficient Functions

This module formalizes the explicit weight functions of Appendix B for the
charged scalar perturbation energy and $U(1)$ charge, together with their pole-free analytic
continuations across the
conformal boundary $z = 0$ and the event horizon $z = 1$ along any subextremal Cauchy horizon root.

## Main declarations

- `Papers.arxiv_2503_05871.wETilde`, `Papers.arxiv_2503_05871.pETilde`,
  `Papers.arxiv_2503_05871.qETilde`, `Papers.arxiv_2503_05871.alpha1Tilde`,
  `Papers.arxiv_2503_05871.alpha2Tilde`: the tilde energy weights.
- `Papers.arxiv_2503_05871.wE`, `Papers.arxiv_2503_05871.pE`,
  `Papers.arxiv_2503_05871.qE`, `Papers.arxiv_2503_05871.alpha1`,
  `Papers.arxiv_2503_05871.alpha2`: the energy weights.
- `Papers.arxiv_2503_05871.pERegular`, `Papers.arxiv_2503_05871.shiftOneAddFactor`,
  `Papers.arxiv_2503_05871.wERegular`, `Papers.arxiv_2503_05871.qERegular`: pole-free smooth
  continuations of $p_E, w_E, q_E$ across $[0, 1]$, with positivity of `wERegular` on $(0, 1]$.
- `Papers.arxiv_2503_05871.wQTilde`, `Papers.arxiv_2503_05871.pQTilde`,
  `Papers.arxiv_2503_05871.qQTilde`, `Papers.arxiv_2503_05871.wQ`,
  `Papers.arxiv_2503_05871.pQ`, `Papers.arxiv_2503_05871.qQ`: the charge integral weights.

## Source correspondence

- `paper.tex` (`arXiv:2503.05871v1`), Section 3.3 & Appendix B.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_05871

/-! ### Appendix B Energy Coefficient Functions -/

/-- Auxiliary energy weight $\tilde{w}_E(z)$ from Appendix B. -/
def wETilde (μ hp z : ℝ) : ℝ :=
  -((4 - 4 * z ^ 3 + z ^ 4 * μ ^ 2 - z ^ 3 * μ ^ 2) ^ 2 * hp ^ 2 - 16) /
    (4 * z ^ 2 * (μ ^ 2 * z ^ 4 - (μ ^ 2 + 4) * z ^ 3 + 4))

theorem wETilde_def (μ hp z : ℝ) :
    wETilde μ hp z = -((4 - 4 * z ^ 3 + z ^ 4 * μ ^ 2 - z ^ 3 * μ ^ 2) ^ 2 * hp ^ 2 - 16) /
      (4 * z ^ 2 * (μ ^ 2 * z ^ 4 - (μ ^ 2 + 4) * z ^ 3 + 4)) := by
  unfold wETilde; rfl

/-- Auxiliary energy weight $\tilde{p}_E(z) = \mu^2 z^2 / 4 + 1 / z^2 - (\mu^2 + 4) z / 4$. -/
def pETilde (μ z : ℝ) : ℝ :=
  μ ^ 2 * z ^ 2 / 4 + 1 / z ^ 2 - (μ ^ 2 + 4) * z / 4

theorem pETilde_def (μ z : ℝ) :
    pETilde μ z = μ ^ 2 * z ^ 2 / 4 + 1 / z ^ 2 - (μ ^ 2 + 4) * z / 4 := by
  unfold pETilde; rfl

/-- Auxiliary energy weight $\tilde{q}_E(z)$ from Appendix B. -/
def qETilde (μ q z : ℝ) : ℝ :=
  2 * (μ ^ 2 * (2 * q ^ 2 - 1) * z ^ 3 + z ^ 2 * (4 - 2 * μ ^ 2 * q ^ 2) + 4 * z + 4) /
    (z ^ 4 * (μ ^ 2 * z ^ 3 - 4 * z ^ 2 - 4 * z - 4))

theorem qETilde_def (μ q z : ℝ) :
    qETilde μ q z =
      2 * (μ ^ 2 * (2 * q ^ 2 - 1) * z ^ 3 + z ^ 2 * (4 - 2 * μ ^ 2 * q ^ 2) + 4 * z + 4) /
        (z ^ 4 * (μ ^ 2 * z ^ 3 - 4 * z ^ 2 - 4 * z - 4)) := by
  unfold qETilde; rfl

/-- Auxiliary cross-term weight $\tilde{\alpha}_1(z)$ from Appendix B. -/
def alpha1Tilde (μ q hp z : ℝ) : ℂ :=
  -Complex.I * ((μ * q * (1 - z) *
    ((4 - 4 * z ^ 3 + z ^ 4 * μ ^ 2 - z ^ 3 * μ ^ 2) ^ 2 * hp ^ 2 - 16) /
    (4 * z ^ 2 * (μ ^ 2 * z ^ 4 - (μ ^ 2 + 4) * z ^ 3 + 4))) : ℝ)

theorem alpha1Tilde_def (μ q hp z : ℝ) :
    alpha1Tilde μ q hp z = -Complex.I * ((μ * q * (1 - z) *
      ((4 - 4 * z ^ 3 + z ^ 4 * μ ^ 2 - z ^ 3 * μ ^ 2) ^ 2 * hp ^ 2 - 16) /
      (4 * z ^ 2 * (μ ^ 2 * z ^ 4 - (μ ^ 2 + 4) * z ^ 3 + 4))) : ℝ) := by
  unfold alpha1Tilde; rfl

/-- Auxiliary cross-term weight $\tilde{\alpha}_2(z)$ from Appendix B. -/
def alpha2Tilde (μ q hp z : ℝ) : ℂ :=
  -Complex.I * ((μ * q * (z - 1) ^ 2 *
    (4 * (1 + z + z ^ 2) - z ^ 3 * μ ^ 2) * hp / (4 * z ^ 2)) : ℝ)

theorem alpha2Tilde_def (μ q hp z : ℝ) :
    alpha2Tilde μ q hp z = -Complex.I * ((μ * q * (z - 1) ^ 2 *
      (4 * (1 + z + z ^ 2) - z ^ 3 * μ ^ 2) * hp / (4 * z ^ 2)) : ℝ) := by
  unfold alpha2Tilde; rfl

/-- Kinetic time-derivative weight $w_E(z) = z^4 \tilde{w}_E(z)$. -/
def wE (μ hp z : ℝ) : ℝ :=
  z ^ 4 * wETilde μ hp z

theorem wE_def (μ hp z : ℝ) : wE μ hp z = z ^ 4 * wETilde μ hp z := by
  unfold wE; rfl

/-- Radial gradient weight $p_E(z) = z^4 \tilde{p}_E(z)$ in the scalar energy integral. -/
def pE (μ z : ℝ) : ℝ :=
  z ^ 4 * pETilde μ z

theorem pE_def (μ z : ℝ) : pE μ z = z ^ 4 * pETilde μ z := by
  unfold pE; rfl

/-- Potential weight $q_E(z) = z^4 \tilde{q}_E(z) - 2 \partial_z(\tilde{p}_E(z) z) z^2 +
z^2 \vec{k}^2$, with $\partial_z(\tilde{p}_E(z) z) = 3 \mu^2 z^2 / 4 - 1 / z^2 -
(\mu^2 + 4) z / 2$. -/
def qE (μ q kSq z : ℝ) : ℝ :=
  z ^ 4 * qETilde μ q z -
    2 * (3 * μ ^ 2 * z ^ 2 / 4 - 1 / z ^ 2 - (μ ^ 2 + 4) * z / 2) * z ^ 2 + z ^ 2 * kSq

theorem qE_def (μ q kSq z : ℝ) :
    qE μ q kSq z = z ^ 4 * qETilde μ q z -
      2 * (3 * μ ^ 2 * z ^ 2 / 4 - 1 / z ^ 2 - (μ ^ 2 + 4) * z / 2) * z ^ 2 + z ^ 2 * kSq := by
  unfold qE; rfl

/-- Mixed $\overline{\chi} \partial_\tau \chi$ weight $\alpha_1(z) = z^4 \tilde{\alpha}_1(z)$. -/
def alpha1 (μ q hp z : ℝ) : ℂ :=
  (z ^ 4 : ℝ) * alpha1Tilde μ q hp z

theorem alpha1_def (μ q hp z : ℝ) : alpha1 μ q hp z = (z ^ 4 : ℝ) * alpha1Tilde μ q hp z := by
  unfold alpha1; rfl

/-- Mixed $\overline{\chi} \partial_z \chi$ weight $\alpha_2(z) = z^4 \tilde{\alpha}_2(z)$. -/
def alpha2 (μ q hp z : ℝ) : ℂ :=
  (z ^ 4 : ℝ) * alpha2Tilde μ q hp z

theorem alpha2_def (μ q hp z : ℝ) : alpha2 μ q hp z = (z ^ 4 : ℝ) * alpha2Tilde μ q hp z := by
  unfold alpha2; rfl

/-! ### Simplifications and Pole-Free Regular Forms of Energy Coefficients -/

/-- Identification $\tilde{p}_E(z) = \tilde{f}(z)$ for $z \ne 0$. -/
theorem pETilde_eq_hyperboloidalBlackening (μ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    pETilde μ z = hyperboloidalBlackening μ z := by
  unfold pETilde
  rw [hyperboloidalBlackening_eq_div μ hz]
  field_simp [hz]
  ring

/-- Identification $p_E(z) = z^4 \tilde{f}(z)$ for $z \ne 0$. -/
theorem pE_eq_mul_hyperboloidalBlackening (μ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    pE μ z = z ^ 4 * hyperboloidalBlackening μ z := by
  unfold pE
  rw [pETilde_eq_hyperboloidalBlackening μ hz]

/-- Pole-free polynomial form $p_{E,\mathrm{reg}}(z) = z^2 (1 - z) Q(z) / 4$ of $p_E(z)$ on all of
$\mathbb{R}$. -/
def pERegular (μ z : ℝ) : ℝ :=
  z ^ 2 * (1 - z) * blackeningCubicFactor μ z / 4

theorem pERegular_def (μ z : ℝ) :
    pERegular μ z = z ^ 2 * (1 - z) * blackeningCubicFactor μ z / 4 := by
  unfold pERegular; rfl

/-- Exact equality $p_E(z) = p_{E,\mathrm{reg}}(z)$ for all $z \in \mathbb{R}$. -/
theorem pE_eq_pERegular (μ z : ℝ) : pE μ z = pERegular μ z := by
  by_cases hz : z = 0
  · subst hz; unfold pE pERegular; simp
  · rw [pE_eq_mul_hyperboloidalBlackening μ hz, hyperboloidalBlackening_eq_factor μ hz,
      pERegular_def]
    field_simp [hz]

@[simp]
theorem pE_zero (μ : ℝ) : pE μ 0 = 0 := by rw [pE_eq_pERegular, pERegular_def]; ring

@[simp]
theorem pE_one (μ : ℝ) : pE μ 1 = 0 := by rw [pE_eq_pERegular, pERegular_def]; ring

/-- Simplification $w_E(z) = (1 - z^4 \tilde{f}(z)^2 h'(z)^2) / \tilde{f}(z)$ away from zeros of
$z$ and $\tilde{f}(z)$. -/
theorem wE_eq_div_hyperboloidalBlackening {μ hp z : ℝ} (hz : z ≠ 0)
    (hf : hyperboloidalBlackening μ z ≠ 0) :
    wE μ hp z = (1 - z ^ 4 * (hyperboloidalBlackening μ z) ^ 2 * hp ^ 2) /
      hyperboloidalBlackening μ z := by
  unfold wE wETilde
  rw [hyperboloidalBlackening_eq_div μ hz] at hf ⊢
  have hnum : 4 - (4 + μ ^ 2) * z ^ 3 + μ ^ 2 * z ^ 4 ≠ 0 := by
    intro h0; apply hf; rw [h0, zero_div]
  field_simp [hz, hnum]
  ring

/-- Strict positivity $w_E(z) > 0$ on $(0, 1)$ whenever $\mu^2 \le 12$ and the hyperboloidal
slice is spacelike ($z^4 \tilde{f}(z)^2 h'(z)^2 < 1$). -/
theorem wE_pos {μ hp z : ℝ} (hμ : μ ^ 2 ≤ 12) (hz0 : 0 < z) (hz1 : z < 1)
    (hsl : z ^ 4 * (hyperboloidalBlackening μ z) ^ 2 * hp ^ 2 < 1) :
    0 < wE μ hp z := by
  have hf : 0 < hyperboloidalBlackening μ z := hyperboloidalBlackening_pos hμ hz0 hz1
  rw [wE_eq_div_hyperboloidalBlackening hz0.ne' hf.ne']
  exact div_pos (sub_pos.mpr hsl) hf

/-- Strictly positive quadratic factor $N(z_c, z)$ satisfying
$1 + \gamma(z) = (1 - z) N(z_c, z) / ((3 z_c^2 + 2 z_c + 1)(z_c^2 + 2 z_c + 3))$. -/
def shiftOneAddFactor (zc z : ℝ) : ℝ :=
  (2 * zc ^ 4 + 8 * zc ^ 3 + 13 * zc ^ 2 + 8 * zc + 3) +
    (zc ^ 4 + 5 * zc ^ 3 + 10 * zc ^ 2 + 7 * zc + 3) * z +
    (2 * zc ^ 3 + 4 * zc ^ 2 + 4 * zc + 2) * z ^ 2

theorem shiftOneAddFactor_def (zc z : ℝ) :
    shiftOneAddFactor zc z =
      (2 * zc ^ 4 + 8 * zc ^ 3 + 13 * zc ^ 2 + 8 * zc + 3) +
        (zc ^ 4 + 5 * zc ^ 3 + 10 * zc ^ 2 + 7 * zc + 3) * z +
        (2 * zc ^ 3 + 4 * zc ^ 2 + 4 * zc + 2) * z ^ 2 := by
  unfold shiftOneAddFactor; rfl

/-- Exact horizon factorization of $1 + \gamma(z)$ for $z_c > 0$. -/
theorem one_add_hyperboloidalShiftPoly_eq {zc z : ℝ} (hzc : 0 < zc) :
    1 + hyperboloidalShiftPoly zc z =
      (1 - z) * shiftOneAddFactor zc z /
        ((3 * zc ^ 2 + 2 * zc + 1) * (zc ^ 2 + 2 * zc + 3)) := by
  rw [hyperboloidalShiftPoly_def, shiftOneAddFactor_def]
  have hd1 : 3 * zc ^ 2 + 2 * zc + 1 ≠ 0 := by positivity
  have hd2 : zc ^ 2 + 2 * zc + 3 ≠ 0 := by positivity
  field_simp [hd1, hd2]
  ring

/-- Pole-free analytic continuation $w_{E,\mathrm{reg}}(\mu, z_c, z)$ of $w_E(z)$ across the
conformal boundary $z = 0$ and the event horizon $z = 1$. -/
def wERegular (μ zc z : ℝ) : ℝ :=
  4 * z ^ 2 * shiftOneAddFactor zc z * (1 - hyperboloidalShiftPoly zc z) /
    (((3 * zc ^ 2 + 2 * zc + 1) * (zc ^ 2 + 2 * zc + 3)) * blackeningCubicFactor μ z)

theorem wERegular_def (μ zc z : ℝ) :
    wERegular μ zc z =
      4 * z ^ 2 * shiftOneAddFactor zc z * (1 - hyperboloidalShiftPoly zc z) /
        (((3 * zc ^ 2 + 2 * zc + 1) * (zc ^ 2 + 2 * zc + 3)) * blackeningCubicFactor μ z) := by
  unfold wERegular; rfl

/-- Along any subextremal Cauchy horizon root ($\mu^2 < 12$), $w_E(z)$ coincides with
`wERegular μ zc z` on $(0, 1)$. -/
theorem wE_eq_wERegular {μ zc z : ℝ} (hμ12 : μ ^ 2 < 12) (hroot : IsCauchyHorizonRoot μ zc)
    (hz0 : 0 < z) (hz1 : z < 1) :
    wE μ (hyperboloidalHeightDeriv μ zc z) z = wERegular μ zc z := by
  have hzc : 0 < zc := pos_of_isCauchyHorizonRoot hroot
  have hf : 0 < hyperboloidalBlackening μ z := hyperboloidalBlackening_pos hμ12.le hz0 hz1
  have hgam := mul_hyperboloidalBlackening_heightDeriv_eq_shiftPoly hμ12 hroot hz0.ne' hz1
  have hsq : z ^ 4 * (hyperboloidalBlackening μ z) ^ 2 * (hyperboloidalHeightDeriv μ zc z) ^ 2 =
      (hyperboloidalShiftPoly zc z) ^ 2 := by
    linear_combination
      (z ^ 2 * hyperboloidalBlackening μ z * hyperboloidalHeightDeriv μ zc z +
        hyperboloidalShiftPoly zc z) * hgam
  have h1mz : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.ne'
  have hQ : blackeningCubicFactor μ z ≠ 0 :=
    (blackeningCubicFactor_pos_of_lt hμ12 hz0.le hz1.le).ne'
  have hd : (3 * zc ^ 2 + 2 * zc + 1) * (zc ^ 2 + 2 * zc + 3) ≠ 0 := by positivity
  rw [wE_eq_div_hyperboloidalBlackening hz0.ne' hf.ne', hsq,
    show 1 - (hyperboloidalShiftPoly zc z) ^ 2 =
      (1 + hyperboloidalShiftPoly zc z) * (1 - hyperboloidalShiftPoly zc z) by ring,
    one_add_hyperboloidalShiftPoly_eq hzc, hyperboloidalBlackening_eq_factor μ hz0.ne',
    wERegular_def]
  field_simp [hz0.ne', h1mz, hQ, hd]

/-- Strict positivity of `wERegular` on $(0, 1]$ for $\mu^2 < 12$ and $z_c > 0$. -/
theorem wERegular_pos_of_pos {μ zc z : ℝ} (hμ12 : μ ^ 2 < 12) (hzc : 0 < zc)
    (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 < wERegular μ zc z := by
  rw [wERegular_def]
  have hN : 0 < shiftOneAddFactor zc z := by rw [shiftOneAddFactor_def]; positivity
  have hQ : 0 < blackeningCubicFactor μ z := blackeningCubicFactor_pos_of_lt hμ12 hz0.le hz1
  have h1mg : 0 < 1 - hyperboloidalShiftPoly zc z := by
    rcases eq_or_lt_of_le hz1 with rfl | hlt
    · rw [hyperboloidalShiftPoly_one hzc]; norm_num
    · linarith [(hyperboloidalShiftPoly_bounds hzc hz0.le hlt).2]
  exact div_pos (mul_pos (mul_pos (by positivity) hN) h1mg) (mul_pos (by positivity) hQ)

/-- Non-negativity of `wERegular` on $[0, 1]$ for $\mu^2 < 12$ and $z_c > 0$. -/
theorem wERegular_nonneg {μ zc z : ℝ} (hμ12 : μ ^ 2 < 12) (hzc : 0 < zc)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ wERegular μ zc z := by
  rcases eq_or_lt_of_le hz0 with rfl | hpos
  · rw [wERegular_def]; simp
  · exact (wERegular_pos_of_pos hμ12 hzc hpos hz1).le

/-- Pole-free rational form of $q_E(z)$ after cancelling the $z^{-4}$ terms between
$z^4 \tilde{q}_E(z)$ and $-2 \partial_z(\tilde{p}_E(z) z) z^2$:
$q_E(z) = \frac{4 \mu^2 q^2 z^2 (1 - z)}{4 + 4 z + 4 z^2 - \mu^2 z^3} - \frac{3}{2} \mu^2 z^4 +
(\mu^2 + 4) z^3 + z^2 \vec{k}^2$. -/
def qERegular (μ q kSq z : ℝ) : ℝ :=
  4 * μ ^ 2 * q ^ 2 * z ^ 2 * (1 - z) / blackeningCubicFactor μ z -
    3 / 2 * μ ^ 2 * z ^ 4 + (μ ^ 2 + 4) * z ^ 3 + z ^ 2 * kSq

theorem qERegular_def (μ q kSq z : ℝ) :
    qERegular μ q kSq z =
      4 * μ ^ 2 * q ^ 2 * z ^ 2 * (1 - z) / blackeningCubicFactor μ z -
        3 / 2 * μ ^ 2 * z ^ 4 + (μ ^ 2 + 4) * z ^ 3 + z ^ 2 * kSq := by
  unfold qERegular; rfl

theorem qE_eq_qERegular {μ q kSq z : ℝ} (hz : z ≠ 0)
    (hQ : blackeningCubicFactor μ z ≠ 0) :
    qE μ q kSq z = qERegular μ q kSq z := by
  unfold qE qETilde
  rw [qERegular_def]
  have hnum : 2 * (μ ^ 2 * (2 * q ^ 2 - 1) * z ^ 3 + z ^ 2 * (4 - 2 * μ ^ 2 * q ^ 2) + 4 * z + 4) =
      2 * blackeningCubicFactor μ z - 4 * μ ^ 2 * q ^ 2 * z ^ 2 * (1 - z) := by
    rw [blackeningCubicFactor_def]; ring
  have hden : μ ^ 2 * z ^ 3 - 4 * z ^ 2 - 4 * z - 4 = -blackeningCubicFactor μ z := by
    rw [blackeningCubicFactor_def]; ring
  rw [hnum, hden, mul_neg, div_neg]
  field_simp [hz, hQ]
  ring

/-- Proportionality relation $\alpha_1(z) = i \mu q (1 - z) w_E(z)$. -/
theorem alpha1_eq_mul_wE (μ q hp z : ℝ) :
    alpha1 μ q hp z = Complex.I * ((μ * q * (1 - z) * wE μ hp z) : ℝ) := by
  unfold alpha1 alpha1Tilde wE wETilde
  push_cast; ring

/-- Proportionality relation $\alpha_2(z) = -i \mu q (1 - z) z^4 \tilde{f}(z) h'(z)$ for
$z \ne 0$. -/
theorem alpha2_eq_mul_hyperboloidalBlackening {μ q hp z : ℝ} (hz : z ≠ 0) :
    alpha2 μ q hp z =
      -Complex.I * ((μ * q * (1 - z) * z ^ 4 * hyperboloidalBlackening μ z * hp) : ℝ) := by
  unfold alpha2 alpha2Tilde
  rw [hyperboloidalBlackening_eq_div μ hz]
  push_cast; field_simp [hz]; ring

/-! ### Appendix B Charge Coefficient Functions -/

/-- Auxiliary charge weight $\tilde{w}_Q(z)$ from Appendix B. -/
def wQTilde (μ q hp z : ℝ) : ℂ :=
  -Complex.I * ((q * (-16 + (4 + z ^ 4 * μ ^ 2 - z ^ 3 * (4 + μ ^ 2)) ^ 2 * hp ^ 2) /
    (4 * z ^ 2 * (4 + z ^ 4 * μ ^ 2 - z ^ 3 * (4 + μ ^ 2)))) : ℝ)

theorem wQTilde_def (μ q hp z : ℝ) :
    wQTilde μ q hp z = -Complex.I * ((q * (-16 + (4 + z ^ 4 * μ ^ 2 - z ^ 3 * (4 + μ ^ 2)) ^ 2 *
      hp ^ 2) / (4 * z ^ 2 * (4 + z ^ 4 * μ ^ 2 - z ^ 3 * (4 + μ ^ 2)))) : ℝ) := by
  unfold wQTilde; rfl

/-- Auxiliary charge weight $\tilde{p}_Q(z)$ from Appendix B. -/
def pQTilde (μ q hp z : ℝ) : ℂ :=
  -Complex.I * ((q * (4 + z ^ 3 * (-4 + (-1 + z) * μ ^ 2)) * hp / (4 * z ^ 2)) : ℝ)

theorem pQTilde_def (μ q hp z : ℝ) :
    pQTilde μ q hp z =
      -Complex.I * ((q * (4 + z ^ 3 * (-4 + (-1 + z) * μ ^ 2)) * hp / (4 * z ^ 2)) : ℝ) := by
  unfold pQTilde; rfl

/-- Auxiliary charge weight $\tilde{q}_Q(z)$ from Appendix B. -/
def qQTilde (μ q z : ℝ) : ℝ :=
  4 * μ * q ^ 2 / (-μ ^ 2 * z ^ 5 + 4 * z ^ 4 + 4 * z ^ 3 + 4 * z ^ 2)

theorem qQTilde_def (μ q z : ℝ) :
    qQTilde μ q z = 4 * μ * q ^ 2 / (-μ ^ 2 * z ^ 5 + 4 * z ^ 4 + 4 * z ^ 3 + 4 * z ^ 2) := by
  unfold qQTilde; rfl

/-- Charge integral coefficient $w_Q(z) = z^4 \tilde{w}_Q(z)$. -/
def wQ (μ q hp z : ℝ) : ℂ :=
  (z ^ 4 : ℝ) * wQTilde μ q hp z

theorem wQ_def (μ q hp z : ℝ) : wQ μ q hp z = (z ^ 4 : ℝ) * wQTilde μ q hp z := by
  unfold wQ; rfl

/-- Charge integral coefficient $p_Q(z) = z^4 \tilde{p}_Q(z)$. -/
def pQ (μ q hp z : ℝ) : ℂ :=
  (z ^ 4 : ℝ) * pQTilde μ q hp z

theorem pQ_def (μ q hp z : ℝ) : pQ μ q hp z = (z ^ 4 : ℝ) * pQTilde μ q hp z := by
  unfold pQ; rfl

/-- Charge integral coefficient $q_Q(z) = z^4 \tilde{q}_Q(z) + 2 z^3 \tilde{p}_Q(z)$. -/
def qQ (μ q hp z : ℝ) : ℂ :=
  ((z ^ 4 * qQTilde μ q z) : ℝ) + (2 * z ^ 3 : ℝ) * pQTilde μ q hp z

theorem qQ_def (μ q hp z : ℝ) :
    qQ μ q hp z = ((z ^ 4 * qQTilde μ q z) : ℝ) + (2 * z ^ 3 : ℝ) * pQTilde μ q hp z := by
  unfold qQ; rfl

/-- Proportionality relation $w_Q(z) = i q w_E(z)$. -/
theorem wQ_eq_mul_wE (μ q hp z : ℝ) :
    wQ μ q hp z = Complex.I * ((q * wE μ hp z) : ℝ) := by
  unfold wQ wQTilde wE wETilde
  push_cast; ring

/-- Proportionality relation $p_Q(z) = -i q z^4 \tilde{f}(z) h'(z)$ for $z \ne 0$. -/
theorem pQ_eq_mul_hyperboloidalBlackening {μ q hp z : ℝ} (hz : z ≠ 0) :
    pQ μ q hp z = -Complex.I * ((q * z ^ 4 * hyperboloidalBlackening μ z * hp) : ℝ) := by
  unfold pQ pQTilde
  rw [hyperboloidalBlackening_eq_div μ hz]
  push_cast; field_simp [hz]; ring

/-- Pole-free form $4 \mu q^2 z^2 / Q(z)$ of $z^4 \tilde{q}_Q(z)$ for $z \ne 0$. -/
theorem mul_qQTilde_eq_div_blackeningCubicFactor {μ q z : ℝ} (hz : z ≠ 0) :
    z ^ 4 * qQTilde μ q z = 4 * μ * q ^ 2 * z ^ 2 / blackeningCubicFactor μ z := by
  unfold qQTilde
  rw [blackeningCubicFactor_def]
  have hfac : -μ ^ 2 * z ^ 5 + 4 * z ^ 4 + 4 * z ^ 3 + 4 * z ^ 2 =
      z ^ 2 * (4 + 4 * z + 4 * z ^ 2 - μ ^ 2 * z ^ 3) := by ring
  rw [hfac, mul_div_assoc]
  by_cases hQ : 4 + 4 * z + 4 * z ^ 2 - μ ^ 2 * z ^ 3 = 0
  · simp [hQ]
  · field_simp [hz, hQ]

/-- Since $\tilde{p}_Q(z)$ is purely imaginary, $q_Q(z) + \overline{q_Q(z)} = 2 z^4
\tilde{q}_Q(z)$. -/
theorem qQ_add_conj_eq (μ q hp z : ℝ) :
    qQ μ q hp z + starRingEnd ℂ (qQ μ q hp z) = ((2 * z ^ 4 * qQTilde μ q z) : ℝ) := by
  unfold qQ pQTilde
  simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

end Papers.arxiv_2503_05871
