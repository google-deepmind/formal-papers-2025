module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miguel Abadi, "Large Deviation inequalities for sums of positive correlated variables with
clustering", arXiv:2512.10085, https://arxiv.org/abs/2512.10085. Original paper copyright (c) 2025
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2512_10085.ClusterFramework
public import Papers.arxiv_2512_10085.PolynomialAnalysis
public import Papers.arxiv_2512_10085.VandermondeBound

import Mathlib.Topology.Order.IntermediateValue

/-!
# Large Deviation Inequalities for Clustered Processes

Formalization of the main large deviation theorems (Section 3.1 and Section 4.2) of Miguel Abadi,
*Large Deviation inequalities for sums of positive correlated variables with clustering*
(`arXiv:2512.10085v1`), together with spectral majorization for linear recurrences and the
Vandermonde decomposition $C = C' + C''$.

## Main declarations

- **Quartic and cubic rate polynomials**:
  - `Papers.arxiv_2512_10085.lambdaZero`, `Papers.arxiv_2512_10085.quarticQ`,
    `Papers.arxiv_2512_10085.lambdaQ`,
    `Papers.arxiv_2512_10085.lambdaQ_spec`, `Papers.arxiv_2512_10085.quarticQ_min_on_nonneg`.
  - `Papers.arxiv_2512_10085.cubicR`, `Papers.arxiv_2512_10085.lambdaR`,
    `Papers.arxiv_2512_10085.lambdaR_spec`,
    `Papers.arxiv_2512_10085.cubicR_min_on_nonneg`,
    `Papers.arxiv_2512_10085.cubicR_lambdaR_exact`.
- **Linear recurrence spectral majorization**:
  - `Papers.arxiv_2512_10085.recurrenceConstants`,
    `Papers.arxiv_2512_10085.recurrence_spectral_majorization`,
    `Papers.arxiv_2512_10085.recurrenceConstants_zero_im`,
    `Papers.arxiv_2512_10085.recurrenceConstants_zero_re_pos`.
- **Main large deviation theorems**:
  - `Papers.arxiv_2512_10085.teoQConstants`, `Papers.arxiv_2512_10085.teoQConstants_eq_add`,
    `Papers.arxiv_2512_10085.teoQ`, `Papers.arxiv_2512_10085.teoQ_psi_le_one`,
    `Papers.arxiv_2512_10085.teoQ_q_one`.
  - `Papers.arxiv_2512_10085.teoR_bound`, `Papers.arxiv_2512_10085.teoR`,
    `Papers.arxiv_2512_10085.teoR_psi_le_one`.

## Source correspondence

- Section 3.1, Theorem 1 and Eq. (2) (`2021-06-25.tex`, lines 350–366):
  `lambdaZero`, `quarticQ`, `lambdaQ`, `teoQConstants`, `teoQ`, `teoQ_psi_le_one`, `teoQ_q_one`.
- Section 3.1, Remark 1 (`2021-06-25.tex`, lines 368–376) and Section 4.2 (`lines 914–960`,
  `1013–1025`): `recurrenceConstants`, `recurrence_spectral_majorization`,
  `recurrenceConstants_zero_re_pos`, `teoQConstants_eq_add`.
- Section 3.1, Theorem 2, Eqs. (5)–(6), and Remarks 2–4 (`2021-06-25.tex`, lines 390–450):
  `cubicR`, `lambdaR`, `teoR_bound`, `teoR`, `teoR_psi_le_one`, `cubicR_lambdaR_exact`.
-/

public section

namespace Papers.arxiv_2512_10085

open MeasureTheory ProbabilityTheory Finset Matrix Polynomial Filter Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### Quartic and cubic rate polynomials (Section 3.1) -/

/-- Upper endpoint $\lambda_0 = \epsilon / (p^* (1 + 2 \mu_1))$ of the MGF interpolation interval
in Theorems 1 and 2. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lambdaZero (eps pStar mu1 : ℝ) : ℝ :=
  eps / (pStar * (1 + 2 * mu1))

theorem lambdaZero_def (eps pStar mu1 : ℝ) :
    lambdaZero eps pStar mu1 = eps / (pStar * (1 + 2 * mu1)) := rfl

@[simp]
theorem lambdaZero_zero_left (pStar mu1 : ℝ) : lambdaZero 0 pStar mu1 = 0 := by
  simp [lambdaZero]

/-- Positivity of $\lambda_0$ for $\epsilon > 0$, $p^* > 0$, and $\mu_1 \ge 0$. -/
theorem lambdaZero_pos {eps pStar mu1 : ℝ} (heps : 0 < eps) (hpStar : 0 < pStar)
    (hmu1 : 0 ≤ mu1) : 0 < lambdaZero eps pStar mu1 := by
  rw [lambdaZero_def]
  exact div_pos heps (mul_pos hpStar (by linarith))

/-- Quartic rate polynomial
$Q(\lambda) = -\epsilon \lambda + p^* ((\theta_0 + \mu_1) \lambda^2 +
(\theta_0 \mu_1 + \kappa_0) \lambda^3 + \theta_0 \kappa_0 \lambda^4)$. -/
@[expose, nolint defsWithUnderscore]
def quarticQ (eps pStar theta0 mu1 kappa0 lam : ℝ) : ℝ :=
  -eps * lam +
    pStar * ((theta0 + mu1) * lam ^ 2 + (theta0 * mu1 + kappa0) * lam ^ 3 +
      theta0 * kappa0 * lam ^ 4)

theorem quarticQ_def (eps pStar theta0 mu1 kappa0 lam : ℝ) :
    quarticQ eps pStar theta0 mu1 kappa0 lam =
      -eps * lam +
        pStar * ((theta0 + mu1) * lam ^ 2 + (theta0 * mu1 + kappa0) * lam ^ 3 +
          theta0 * kappa0 * lam ^ 4) := rfl

@[simp]
theorem quarticQ_zero (eps pStar theta0 mu1 kappa0 : ℝ) :
    quarticQ eps pStar theta0 mu1 kappa0 0 = 0 := by
  simp [quarticQ]

/-- Factored form $Q(\lambda) = -\epsilon \lambda + p^* (\lambda + \theta_0 \lambda^2)
(1 + \mu_1 \lambda + \kappa_0 \lambda^2) - p^* \lambda$. -/
theorem quarticQ_eq_factored (eps pStar theta0 mu1 kappa0 lam : ℝ) :
    quarticQ eps pStar theta0 mu1 kappa0 lam =
      -(pStar + eps) * lam +
        pStar * (lam + theta0 * lam ^ 2) * (1 + mu1 * lam + kappa0 * lam ^ 2) := by
  rw [quarticQ_def]
  ring

/-- First derivative $Q'(\lambda) = -\epsilon + p^* (2(\theta_0 + \mu_1)\lambda +
3(\theta_0 \mu_1 + \kappa_0)\lambda^2 + 4\theta_0\kappa_0\lambda^3)$ of `quarticQ`. -/
@[nolint defsWithUnderscore]
def quarticQDeriv (eps pStar theta0 mu1 kappa0 lam : ℝ) : ℝ :=
  -eps +
    pStar * (2 * (theta0 + mu1) * lam + 3 * (theta0 * mu1 + kappa0) * lam ^ 2 +
      4 * theta0 * kappa0 * lam ^ 3)

private lemma strictMonoOn_quarticQDeriv (eps : ℝ) {pStar theta0 mu1 kappa0 : ℝ}
    (hpStar : 0 < pStar) (htheta0 : 1 / 2 < theta0) (hmu1 : 0 ≤ mu1) (hkappa0 : 0 ≤ kappa0) :
    StrictMonoOn (quarticQDeriv eps pStar theta0 mu1 kappa0) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  dsimp [quarticQDeriv]
  have h1 : 2 * (theta0 + mu1) * x < 2 * (theta0 + mu1) * y :=
    mul_lt_mul_of_pos_left hxy (by linarith)
  have h2 : 3 * (theta0 * mu1 + kappa0) * x ^ 2 ≤ 3 * (theta0 * mu1 + kappa0) * y ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le 2) (by positivity)
  have h3 : 4 * theta0 * kappa0 * x ^ 3 ≤ 4 * theta0 * kappa0 * y ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le 3) (by positivity)
  linarith [mul_lt_mul_of_pos_left (by linarith :
    2 * (theta0 + mu1) * x + 3 * (theta0 * mu1 + kappa0) * x ^ 2 + 4 * theta0 * kappa0 * x ^ 3 <
      2 * (theta0 + mu1) * y + 3 * (theta0 * mu1 + kappa0) * y ^ 2 + 4 * theta0 * kappa0 * y ^ 3)
    hpStar]

private lemma quarticQ_sub_eq_mul_deriv (eps pStar theta0 mu1 kappa0 x y : ℝ) :
    quarticQ eps pStar theta0 mu1 kappa0 y - quarticQ eps pStar theta0 mu1 kappa0 x -
        (y - x) * quarticQDeriv eps pStar theta0 mu1 kappa0 x =
      pStar * (y - x) ^ 2 *
        ((theta0 + mu1) + (theta0 * mu1 + kappa0) * (y + 2 * x) +
          theta0 * kappa0 * (y ^ 2 + 2 * x * y + 3 * x ^ 2)) := by
  rw [quarticQ_def, quarticQ_def]
  dsimp [quarticQDeriv]
  ring

lemma existsUnique_quarticQDeriv_root {eps pStar theta0 mu1 kappa0 : ℝ}
    (heps : 0 < eps) (hpStar : 0 < pStar) (htheta0 : 1 / 2 < theta0)
    (hmu1 : 0 ≤ mu1) (hkappa0 : 0 ≤ kappa0) :
    ∃! x : ℝ, 0 < x ∧ quarticQDeriv eps pStar theta0 mu1 kappa0 x = 0 := by
  set ub := eps / (2 * pStar * (theta0 + mu1))
  have hub_pos : 0 < ub := div_pos heps (mul_pos (mul_pos zero_lt_two hpStar) (by linarith))
  have h0 : quarticQDeriv eps pStar theta0 mu1 kappa0 0 ≤ 0 := by
    dsimp [quarticQDeriv]; linarith
  have hub_ge : 0 ≤ quarticQDeriv eps pStar theta0 mu1 kappa0 ub := by
    dsimp [quarticQDeriv]
    have hlin : pStar * (2 * (theta0 + mu1) * ub) = eps := by
      dsimp [ub]
      have hne : 2 * pStar * (theta0 + mu1) ≠ 0 :=
        (mul_pos (mul_pos zero_lt_two hpStar) (by linarith)).ne'
      field_simp [hne]
    have hrest : 0 ≤ pStar * (3 * (theta0 * mu1 + kappa0) * ub ^ 2 +
        4 * theta0 * kappa0 * ub ^ 3) := by positivity
    linarith
  have hcont : Continuous (quarticQDeriv eps pStar theta0 mu1 kappa0) := by
    unfold quarticQDeriv; fun_prop
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
    intermediate_value_Icc hub_pos.le hcont.continuousOn ⟨h0, hub_ge⟩
  have hx₀_pos : 0 < x₀ := by
    rcases hx₀_mem.1.eq_or_lt with rfl | hpos
    · dsimp [quarticQDeriv] at hx₀_eq; linarith
    · exact hpos
  refine ⟨x₀, ⟨hx₀_pos, hx₀_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_quarticQDeriv eps hpStar htheta0 hmu1 hkappa0).injOn
    hy_pos.le hx₀_pos.le (hy_eq.trans hx₀_eq.symm)

/-- Unique positive minimizer $\lambda_Q = \arg\min_{0 < \lambda \le \lambda_0} Q(\lambda)$ of
`quarticQ` when $\epsilon > 0$, $p^* > 0$, $\theta_0 > 1/2$, $\mu_1 \ge 0$, and $\kappa_0 \ge 0$
(defaulting to `0` outside this domain). -/
@[nolint defsWithUnderscore]
noncomputable def lambdaQ (eps pStar theta0 mu1 kappa0 : ℝ) : ℝ := by
  classical
  exact if h : 0 < eps ∧ 0 < pStar ∧ 1 / 2 < theta0 ∧ 0 ≤ mu1 ∧ 0 ≤ kappa0 then
    (existsUnique_quarticQDeriv_root h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
  else 0

private lemma lambdaQ_deriv_eq_zero {eps pStar theta0 mu1 kappa0 : ℝ}
    (heps : 0 < eps) (hpStar : 0 < pStar) (htheta0 : 1 / 2 < theta0)
    (hmu1 : 0 ≤ mu1) (hkappa0 : 0 ≤ kappa0) :
    0 < lambdaQ eps pStar theta0 mu1 kappa0 ∧
      quarticQDeriv eps pStar theta0 mu1 kappa0 (lambdaQ eps pStar theta0 mu1 kappa0) = 0 := by
  have h : 0 < eps ∧ 0 < pStar ∧ 1 / 2 < theta0 ∧ 0 ≤ mu1 ∧ 0 ≤ kappa0 :=
    ⟨heps, hpStar, htheta0, hmu1, hkappa0⟩
  have hval : lambdaQ eps pStar theta0 mu1 kappa0 =
      (existsUnique_quarticQDeriv_root heps hpStar htheta0 hmu1 hkappa0).choose := by
    rw [lambdaQ]
    split_ifs
    · rfl
    · contradiction
  rw [hval]
  exact (existsUnique_quarticQDeriv_root heps hpStar htheta0 hmu1 hkappa0).choose_spec.1

/-- Strict global minimization of `quarticQ` on $[0, \infty)$ at `lambdaQ`: for every
$\lambda \ge 0$ with $\lambda \ne \lambda_Q$, $Q(\lambda_Q) < Q(\lambda)$. -/
theorem quarticQ_lt_on_nonneg_of_ne {eps pStar theta0 mu1 kappa0 : ℝ}
    (heps : 0 < eps) (hpStar : 0 < pStar) (htheta0 : 1 / 2 < theta0)
    (hmu1 : 0 ≤ mu1) (hkappa0 : 0 ≤ kappa0) {lam : ℝ} (hlam : 0 ≤ lam)
    (hne : lam ≠ lambdaQ eps pStar theta0 mu1 kappa0) :
    quarticQ eps pStar theta0 mu1 kappa0 (lambdaQ eps pStar theta0 mu1 kappa0) <
      quarticQ eps pStar theta0 mu1 kappa0 lam := by
  obtain ⟨hpos, hcrit⟩ := lambdaQ_deriv_eq_zero heps hpStar htheta0 hmu1 hkappa0
  set lq := lambdaQ eps pStar theta0 mu1 kappa0
  have hid := quarticQ_sub_eq_mul_deriv eps pStar theta0 mu1 kappa0 lq lam
  rw [hcrit, mul_zero, sub_zero] at hid
  have hsq : 0 < (lam - lq) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hfac : 0 < (theta0 + mu1) + (theta0 * mu1 + kappa0) * (lam + 2 * lq) +
      theta0 * kappa0 * (lam ^ 2 + 2 * lq * lam + 3 * lq ^ 2) := by
    have h1 : 0 < theta0 + mu1 := by linarith
    have h2 : 0 ≤ (theta0 * mu1 + kappa0) * (lam + 2 * lq) := by positivity
    have h3 : 0 ≤ theta0 * kappa0 * (lam ^ 2 + 2 * lq * lam + 3 * lq ^ 2) := by positivity
    linarith
  linarith [mul_pos (mul_pos hpStar hsq) hfac]

/-- Global minimization of `quarticQ` on $[0, \infty)$ at `lambdaQ`. -/
theorem quarticQ_min_on_nonneg {eps pStar theta0 mu1 kappa0 : ℝ}
    (heps : 0 < eps) (hpStar : 0 < pStar) (htheta0 : 1 / 2 < theta0)
    (hmu1 : 0 ≤ mu1) (hkappa0 : 0 ≤ kappa0) {lam : ℝ} (hlam : 0 ≤ lam) :
    quarticQ eps pStar theta0 mu1 kappa0 (lambdaQ eps pStar theta0 mu1 kappa0) ≤
      quarticQ eps pStar theta0 mu1 kappa0 lam := by
  by_cases hne : lam = lambdaQ eps pStar theta0 mu1 kappa0
  · rw [hne]
  · exact (quarticQ_lt_on_nonneg_of_ne heps hpStar htheta0 hmu1 hkappa0 hlam hne).le

/-- Complete specification of `lambdaQ`: positivity, upper bound
$\lambda_Q \le \epsilon / (2 p^* (\theta_0 + \mu_1)) < \lambda_0$, negativity $Q(\lambda_Q) < 0$,
and unique minimization of $Q$ on $(0, \lambda_0]$. -/
theorem lambdaQ_spec {eps pStar theta0 mu1 kappa0 : ℝ}
    (heps : 0 < eps) (hpStar : 0 < pStar) (htheta0 : 1 / 2 < theta0)
    (hmu1 : 0 ≤ mu1) (hkappa0 : 0 ≤ kappa0) :
    let lq := lambdaQ eps pStar theta0 mu1 kappa0
    0 < lq ∧
      lq ≤ eps / (2 * pStar * (theta0 + mu1)) ∧
      lq < lambdaZero eps pStar mu1 ∧
      quarticQ eps pStar theta0 mu1 kappa0 lq < 0 ∧
      (∀ lam ∈ Set.Ioc 0 (lambdaZero eps pStar mu1),
        quarticQ eps pStar theta0 mu1 kappa0 lq ≤ quarticQ eps pStar theta0 mu1 kappa0 lam) ∧
      (∀ lam ∈ Set.Ioc 0 (lambdaZero eps pStar mu1), lam ≠ lq →
        quarticQ eps pStar theta0 mu1 kappa0 lq < quarticQ eps pStar theta0 mu1 kappa0 lam) := by
  obtain ⟨hpos, hcrit⟩ := lambdaQ_deriv_eq_zero heps hpStar htheta0 hmu1 hkappa0
  set lq := lambdaQ eps pStar theta0 mu1 kappa0
  set ub := eps / (2 * pStar * (theta0 + mu1))
  have hub_pos : 0 < ub := div_pos heps (mul_pos (mul_pos zero_lt_two hpStar) (by linarith))
  have hle_ub : lq ≤ ub := by
    by_contra hgt; push Not at hgt
    have hub_ge : 0 ≤ quarticQDeriv eps pStar theta0 mu1 kappa0 ub := by
      dsimp [quarticQDeriv]
      have hlin : pStar * (2 * (theta0 + mu1) * ub) = eps := by
        dsimp [ub]
        have hne : 2 * pStar * (theta0 + mu1) ≠ 0 :=
          (mul_pos (mul_pos zero_lt_two hpStar) (by linarith)).ne'
        field_simp [hne]
      have hrest : 0 ≤ pStar * (3 * (theta0 * mu1 + kappa0) * ub ^ 2 +
          4 * theta0 * kappa0 * ub ^ 3) := by positivity
      linarith
    have hlt := strictMonoOn_quarticQDeriv eps hpStar htheta0 hmu1 hkappa0 hub_pos.le hpos.le hgt
    linarith
  have hub_lt_lam0 : ub < lambdaZero eps pStar mu1 := by
    dsimp [ub]; rw [lambdaZero_def]
    refine div_lt_div_of_pos_left heps (mul_pos hpStar (by linarith)) ?_
    nlinarith
  have hq_neg : quarticQ eps pStar theta0 mu1 kappa0 lq < 0 := by
    simpa only [quarticQ_zero] using
      quarticQ_lt_on_nonneg_of_ne heps hpStar htheta0 hmu1 hkappa0 le_rfl hpos.ne
  exact ⟨hpos, hle_ub, hle_ub.trans_lt hub_lt_lam0, hq_neg,
    fun lam hlam ↦ quarticQ_min_on_nonneg heps hpStar htheta0 hmu1 hkappa0 hlam.1.le,
    fun lam hlam hne ↦ quarticQ_lt_on_nonneg_of_ne heps hpStar htheta0 hmu1 hkappa0 hlam.1.le hne⟩

/-- Cubic rate polynomial
$R(\lambda) = -\epsilon \lambda + p^* ((\theta_0 + \kappa_1) \lambda^2 +
\theta_0 \kappa_1 \lambda^3)$. -/
@[expose, nolint defsWithUnderscore]
def cubicR (eps pStar theta0 kappa1 lam : ℝ) : ℝ :=
  -eps * lam + pStar * ((theta0 + kappa1) * lam ^ 2 + theta0 * kappa1 * lam ^ 3)

theorem cubicR_def (eps pStar theta0 kappa1 lam : ℝ) :
    cubicR eps pStar theta0 kappa1 lam =
      -eps * lam + pStar * ((theta0 + kappa1) * lam ^ 2 + theta0 * kappa1 * lam ^ 3) := rfl

@[simp]
theorem cubicR_zero (eps pStar theta0 kappa1 : ℝ) :
    cubicR eps pStar theta0 kappa1 0 = 0 := by
  simp [cubicR]

/-- Identification of `cubicR` with `homogeneousCubic`. -/
theorem cubicR_eq_homogeneousCubic (eps pStar theta0 kappa1 lam : ℝ) :
    cubicR eps pStar theta0 kappa1 lam =
      homogeneousCubic (pStar * theta0 * kappa1) (pStar * (theta0 + kappa1)) eps lam := by
  rw [cubicR_def, homogeneousCubic_def]
  ring

/-- Explicit positive minimizer $\lambda_R = \epsilon /
(\sqrt{(p^* (\theta_0 + \kappa_1))^2 + 3 p^* \theta_0 \kappa_1 \epsilon} +
p^* (\theta_0 + \kappa_1))$ of `cubicR` on $[0, \infty)$ (Remark 3 in Section 3.1). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lambdaR (eps pStar theta0 kappa1 : ℝ) : ℝ :=
  eps /
    (Real.sqrt ((pStar * (theta0 + kappa1)) ^ 2 + 3 * pStar * theta0 * kappa1 * eps) +
      pStar * (theta0 + kappa1))

theorem lambdaR_def (eps pStar theta0 kappa1 : ℝ) :
    lambdaR eps pStar theta0 kappa1 =
      eps /
        (Real.sqrt ((pStar * (theta0 + kappa1)) ^ 2 + 3 * pStar * theta0 * kappa1 * eps) +
          pStar * (theta0 + kappa1)) := rfl

@[simp]
theorem lambdaR_zero_left (pStar theta0 kappa1 : ℝ) :
    lambdaR 0 pStar theta0 kappa1 = 0 := by
  simp [lambdaR]

/-- When $\kappa_1 > 0$, `lambdaR` coincides with `homogeneousCubicMin`. -/
theorem lambdaR_eq_homogeneousCubicMin {eps pStar theta0 kappa1 : ℝ}
    (heps : 0 < eps) (hpStar : 0 < pStar) (htheta0 : 0 < theta0) (hkappa1 : 0 < kappa1) :
    lambdaR eps pStar theta0 kappa1 =
      homogeneousCubicMin (pStar * theta0 * kappa1) (pStar * (theta0 + kappa1)) eps := by
  rw [lambdaR_def, homogeneousCubicMin_eq_div (by positivity) (by positivity) heps]
  congr 2
  ring_nf

/-- Global minimization of `cubicR` on $[0, \infty)$ at `lambdaR` for $\kappa_1 \ge 0$
(including both the degenerate quadratic case $\kappa_1 = 0$ and the cubic case $\kappa_1 > 0$). -/
theorem cubicR_min_on_nonneg {eps pStar theta0 kappa1 : ℝ}
    (heps : 0 < eps) (hpStar : 0 < pStar) (htheta0 : 0 < theta0) (hkappa1 : 0 ≤ kappa1)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    cubicR eps pStar theta0 kappa1 (lambdaR eps pStar theta0 kappa1) ≤
      cubicR eps pStar theta0 kappa1 lam := by
  rcases hkappa1.eq_or_lt with rfl | hk1_pos
  · have hb_pos : 0 < pStar * theta0 := mul_pos hpStar htheta0
    have hlr : lambdaR eps pStar theta0 0 = eps / (2 * (pStar * theta0)) := by
      rw [lambdaR_def]
      simp only [add_zero, mul_zero, zero_mul, Real.sqrt_sq hb_pos.le]
      ring
    rw [hlr, cubicR_def, cubicR_def]
    simp only [add_zero, mul_zero, zero_mul]
    have hdiff :
        (-eps * lam + pStar * (theta0 * lam ^ 2)) -
          (-eps * (eps / (2 * (pStar * theta0))) +
            pStar * (theta0 * (eps / (2 * (pStar * theta0))) ^ 2)) =
          pStar * theta0 * (lam - eps / (2 * (pStar * theta0))) ^ 2 := by
      field_simp [hb_pos.ne']
      ring
    linarith [sq_nonneg (lam - eps / (2 * (pStar * theta0))),
      mul_nonneg hb_pos.le (sq_nonneg (lam - eps / (2 * (pStar * theta0))))]
  · rw [cubicR_eq_homogeneousCubic, cubicR_eq_homogeneousCubic,
      lambdaR_eq_homogeneousCubicMin heps hpStar htheta0 hk1_pos]
    exact homogeneousCubic_min_on_nonneg (by positivity) (by positivity) heps hlam

/-- Strict global minimization of `cubicR` on $[0, \infty)$ at `lambdaR` for
$\lambda \ne \lambda_R$. -/
theorem cubicR_lt_on_nonneg_of_ne {eps pStar theta0 kappa1 : ℝ}
    (heps : 0 < eps) (hpStar : 0 < pStar) (htheta0 : 0 < theta0) (hkappa1 : 0 ≤ kappa1)
    {lam : ℝ} (hlam : 0 ≤ lam) (hne : lam ≠ lambdaR eps pStar theta0 kappa1) :
    cubicR eps pStar theta0 kappa1 (lambdaR eps pStar theta0 kappa1) <
      cubicR eps pStar theta0 kappa1 lam := by
  rcases hkappa1.eq_or_lt with rfl | hk1_pos
  · have hb_pos : 0 < pStar * theta0 := mul_pos hpStar htheta0
    have hlr : lambdaR eps pStar theta0 0 = eps / (2 * (pStar * theta0)) := by
      rw [lambdaR_def]
      simp only [add_zero, mul_zero, zero_mul, Real.sqrt_sq hb_pos.le]
      ring
    rw [hlr] at hne ⊢
    rw [cubicR_def, cubicR_def]
    simp only [add_zero, mul_zero, zero_mul]
    have hdiff :
        (-eps * lam + pStar * (theta0 * lam ^ 2)) -
          (-eps * (eps / (2 * (pStar * theta0))) +
            pStar * (theta0 * (eps / (2 * (pStar * theta0))) ^ 2)) =
          pStar * theta0 * (lam - eps / (2 * (pStar * theta0))) ^ 2 := by
      field_simp [hb_pos.ne']
      ring
    linarith [mul_pos hb_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
  · rw [cubicR_eq_homogeneousCubic, cubicR_eq_homogeneousCubic,
      lambdaR_eq_homogeneousCubicMin heps hpStar htheta0 hk1_pos]
    rw [lambdaR_eq_homogeneousCubicMin heps hpStar htheta0 hk1_pos] at hne
    exact homogeneousCubic_lt_on_nonneg_of_ne (by positivity) (by positivity) heps hlam hne

/-- Specification of `lambdaR`: positivity, upper bound
$\lambda_R \le \epsilon / (2 p^* (\theta_0 + \kappa_1)) < \lambda_0$ (when $\theta_0 > 1/2$ and
$\mu_1 \le \kappa_1$), negativity $R(\lambda_R) < 0$, and unique minimization on
$(0, \lambda_0]$. -/
theorem lambdaR_spec {eps pStar theta0 mu1 kappa1 : ℝ}
    (heps : 0 < eps) (hpStar : 0 < pStar) (htheta0 : 1 / 2 < theta0)
    (hmu1 : 0 ≤ mu1) (hmu_le : mu1 ≤ kappa1) :
    let lr := lambdaR eps pStar theta0 kappa1
    0 < lr ∧
      lr ≤ eps / (2 * pStar * (theta0 + kappa1)) ∧
      lr < lambdaZero eps pStar mu1 ∧
      cubicR eps pStar theta0 kappa1 lr < 0 ∧
      (∀ lam ∈ Set.Ioc 0 (lambdaZero eps pStar mu1),
        cubicR eps pStar theta0 kappa1 lr ≤ cubicR eps pStar theta0 kappa1 lam) ∧
      (∀ lam ∈ Set.Ioc 0 (lambdaZero eps pStar mu1), lam ≠ lr →
        cubicR eps pStar theta0 kappa1 lr < cubicR eps pStar theta0 kappa1 lam) := by
  have hk1 : 0 ≤ kappa1 := hmu1.trans hmu_le
  have hth_pos : 0 < theta0 := by linarith
  set b := pStar * (theta0 + kappa1)
  have hb_pos : 0 < b := mul_pos hpStar (by linarith)
  set S := Real.sqrt (b ^ 2 + 3 * pStar * theta0 * kappa1 * eps)
  have hS_ge_b : b ≤ S := by
    rw [← Real.sqrt_sq hb_pos.le]
    exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ 3 * pStar * theta0 * kappa1 * eps by positivity])
  have hlr_pos : 0 < lambdaR eps pStar theta0 kappa1 := by
    rw [lambdaR_def]
    exact div_pos heps (by linarith)
  have hlr_le : lambdaR eps pStar theta0 kappa1 ≤ eps / (2 * pStar * (theta0 + kappa1)) := by
    rw [lambdaR_def, show 2 * pStar * (theta0 + kappa1) = 2 * b by dsimp [b]; ring]
    exact div_le_div_of_nonneg_left heps.le (by linarith) (by linarith)
  have hub_lt : eps / (2 * pStar * (theta0 + kappa1)) < lambdaZero eps pStar mu1 := by
    rw [lambdaZero_def]
    refine div_lt_div_of_pos_left heps (mul_pos hpStar (by linarith)) ?_
    nlinarith
  have hval_neg : cubicR eps pStar theta0 kappa1 (lambdaR eps pStar theta0 kappa1) < 0 := by
    simpa only [cubicR_zero] using
      cubicR_lt_on_nonneg_of_ne heps hpStar hth_pos hk1 le_rfl hlr_pos.ne
  exact ⟨hlr_pos, hlr_le, hlr_le.trans_lt hub_lt, hval_neg,
    fun lam hlam ↦ cubicR_min_on_nonneg heps hpStar hth_pos hk1 hlam.1.le,
    fun lam hlam hne ↦ cubicR_lt_on_nonneg_of_ne heps hpStar hth_pos hk1 hlam.1.le hne⟩

/-- Closed-form minimum of `cubicR` at `lambdaR` for $\kappa_1 > 0$ (repaired Remark in
Section 3.1 with denominator $27 a^2$ instead of $(3a)^3$). -/
theorem cubicR_lambdaR_exact {eps pStar theta0 kappa1 : ℝ}
    (heps : 0 < eps) (hpStar : 0 < pStar) (htheta0 : 0 < theta0) (hkappa1 : 0 < kappa1) :
    let a := pStar * theta0 * kappa1
    let b := pStar * (theta0 + kappa1)
    let btilde := Real.sqrt (b ^ 2 + 3 * a * eps)
    cubicR eps pStar theta0 kappa1 (lambdaR eps pStar theta0 kappa1) =
      (2 * b ^ 3 + 9 * a * b * eps - 2 * btilde ^ 3) / (27 * a ^ 2) := by
  intro a b btilde
  rw [cubicR_eq_homogeneousCubic, lambdaR_eq_homogeneousCubicMin heps hpStar htheta0 hkappa1]
  exact homogeneousCubic_min_exact (by positivity) (by positivity)

/-- Discrepancy witness between the printed cubic denominator $(3a)^3 = 27 a^3$ and the exact
denominator $27 a^2$ whenever $a \ne 0$ and $a \ne 1$. -/
theorem cubic_denom_ne {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    (3 * a) ^ 3 ≠ 27 * a ^ 2 := by
  intro h
  have hfac : 27 * a ^ 2 * (a - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h27a2 | ha_sub
  · have ha2 : a ^ 2 = 0 := (mul_eq_zero.mp h27a2).resolve_left (by norm_num)
    exact ha0 (sq_eq_zero_iff.mp ha2)
  · exact ha1 (sub_eq_zero.mp ha_sub)

/-! ### Linear recurrence spectral majorization and positivity of $C_0$ (Section 4.2) -/

/-- Vandermonde constants vector $C = V(z)^{-1} I$ associated with gap $q$, recurrence parameter
$d$, and initial real values $x_0, \dots, x_{q-1}$, where $z = \mathrm{clusterRoots}(q, d)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def recurrenceConstants (q : ℕ) (d : ℝ) (x : ℕ → ℝ) : Fin q → ℂ :=
  (colVandermonde (clusterRoots q d))⁻¹ *ᵥ fun i : Fin q ↦ (x i : ℂ)

theorem recurrenceConstants_def (q : ℕ) (d : ℝ) (x : ℕ → ℝ) :
    recurrenceConstants q d x =
      (colVandermonde (clusterRoots q d))⁻¹ *ᵥ fun i : Fin q ↦ (x i : ℂ) := rfl

/-- Exact Vandermonde system $V(z) C = I$: for $q \ge 1$ and $d > 0$,
$\sum_{j=0}^{q-1} C_j z_j^i = x_i$ for every $i < q$. -/
theorem sum_recurrenceConstants_mul_pow_eq {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d)
    (x : ℕ → ℝ) (i : Fin q) :
    ∑ j : Fin q, recurrenceConstants q d x j * (clusterRoots q d j) ^ (i : ℕ) = (x i : ℂ) := by
  have hinj := clusterRoots_injective hq hd
  have hdet := isUnit_det_colVandermonde hinj
  have hmul : colVandermonde (clusterRoots q d) *ᵥ recurrenceConstants q d x =
      fun k : Fin q ↦ (x k : ℂ) := by
    rw [recurrenceConstants_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have hi := congrFun hmul i
  simp only [Matrix.mulVec, dotProduct, colVandermonde_apply] at hi
  simpa only [mul_comm] using hi

/-- At $q = 1$ and $d > 0$, the single Vandermonde constant is $C_0 = x_0$. -/
@[simp]
theorem recurrenceConstants_one {d : ℝ} (hd : 0 < d) (x : ℕ → ℝ) :
    recurrenceConstants 1 d x 0 = (x 0 : ℂ) := by
  have h := sum_recurrenceConstants_mul_pow_eq le_rfl hd x 0
  simpa [Fin.sum_univ_one] using h

/-- Spectral majorization for linear recurrences (Eq. (12), Section 4.2): if $q \ge 1$,
$d > 0$, and $x : \mathbb{N} \to \mathbb{R}$ satisfies $x_n \le x_{n-1} + d x_{n-q}$ for all
$n \ge q$, then for every $n \in \mathbb{N}$ the spectral sum $\sum_{j=0}^{q-1} C_j z_j^n$ is real
and dominates $x_n$. -/
theorem recurrence_spectral_majorization {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d)
    {x : ℕ → ℝ} (hrec : ∀ n, q ≤ n → x n ≤ x (n - 1) + d * x (n - q)) (n : ℕ) :
    (∑ j : Fin q, recurrenceConstants q d x j * (clusterRoots q d j) ^ n).im = 0 ∧
      x n ≤ (∑ j : Fin q, recurrenceConstants q d x j * (clusterRoots q d j) ^ n).re := by
  set z := clusterRoots q d
  set C := recurrenceConstants q d x
  set S : ℕ → ℂ := fun m ↦ ∑ j : Fin q, C j * z j ^ m
  have hS_rec : ∀ m, q ≤ m → S m = S (m - 1) + (d : ℂ) * S (m - q) := by
    intro m hm
    dsimp only [S]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hroot := isRoot_clusterCharPoly_iff.mp (isRoot_clusterRoots hq hd j)
    have hzq : z j ^ q = z j ^ (q - 1) + (d : ℂ) := by
      dsimp only [z]
      linear_combination hroot
    have hm1 : z j ^ m = z j ^ (m - q) * z j ^ q := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    have hm2 : z j ^ (m - 1) = z j ^ (m - q) * z j ^ (q - 1) := by
      rw [← pow_add, show m - q + (q - 1) = m - 1 by omega]
    rw [hm1, hzq, hm2]
    ring
  change (S n).im = 0 ∧ x n ≤ (S n).re
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < q
    · have hinit : S n = (x n : ℂ) := sum_recurrenceConstants_mul_pow_eq hq hd x ⟨n, hlt⟩
      rw [hinit, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, le_rfl⟩
    · have hge : q ≤ n := Nat.le_of_not_lt hlt
      have ih1 := ih (n - 1) (by omega)
      have ihq := ih (n - q) (by omega)
      rw [hS_rec n hge]
      constructor
      · simp [Complex.add_im, Complex.mul_im, ih1.1, ihq.1]
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          ihq.1, mul_zero, sub_zero]
        linarith [hrec n hge, mul_le_mul_of_nonneg_left ihq.2 hd.le]

/-- Left eigenvector weights $w_k > 0$ annihilating all secondary powers $(z_j^k)_{k=0}^{q-1}$
for $j \ne 0$: $w_{q-1} = 1$ and $w_k = d / z_0^{k+1}$ for $k < q - 1$. -/
private noncomputable def leadingLeftWeight (q : ℕ) (d : ℝ) (k : Fin q) : ℝ :=
  if (k : ℕ) = q - 1 then 1 else d / (clusterLeadingRoot q d) ^ ((k : ℕ) + 1)

private lemma leadingLeftWeight_pos {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) (k : Fin q) :
    0 < leadingLeftWeight q d k := by
  unfold leadingLeftWeight
  split_ifs
  · exact zero_lt_one
  · exact div_pos hd (pow_pos (clusterLeadingRoot_pos hq hd) _)

/-- Telescoping orthogonality identity $(z_0 - \zeta) \sum_{k=0}^{q-1} w_k \zeta^k = 0$ for every
complex root $\zeta$ of `clusterCharPoly q d`. -/
private lemma sub_mul_sum_leadingLeftWeight_eq_zero {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d)
    {ζ : ℂ} (hζ : (clusterCharPoly q d).IsRoot ζ) :
    ((clusterLeadingRoot q d : ℂ) - ζ) *
      (∑ k : Fin q, (leadingLeftWeight q d k : ℂ) * ζ ^ (k : ℕ)) = 0 := by
  set z₀ : ℝ := clusterLeadingRoot q d
  have hz₀_pos : 0 < z₀ := clusterLeadingRoot_pos hq hd
  have hz₀_ne : (z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀_pos.ne'
  have hz₀_root : z₀ ^ q = z₀ ^ (q - 1) + d := by
    have hr := isRoot_clusterCharPolyReal_iff.mp
      (isRoot_clusterCharPolyReal_clusterLeadingRoot hq hd)
    dsimp only [z₀]
    linarith
  have hζ_root : ζ ^ q = ζ ^ (q - 1) + (d : ℂ) := by
    linear_combination isRoot_clusterCharPoly_iff.mp hζ
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hζ_eq : ζ = (z₀ : ℂ) := by
      have hz0_1 : z₀ = 1 + d := by simpa using hz₀_root
      have hζ_1 : ζ = 1 + (d : ℂ) := by simpa using hζ_root
      rw [hζ_1, hz0_1]; push_cast; rfl
    rw [hζ_eq, sub_self, zero_mul]
  · have hsum_fin :
        ∑ k : Fin q, (leadingLeftWeight q d k : ℂ) * ζ ^ (k : ℕ) =
          (∑ k ∈ Finset.range (q - 1), ((d : ℂ) / (z₀ : ℂ) ^ (k + 1)) * ζ ^ k) + ζ ^ (q - 1) := by
      unfold leadingLeftWeight
      change ∑ k : Fin q,
        ((if (k : ℕ) = q - 1 then (1 : ℝ) else d / z₀ ^ ((k : ℕ) + 1) : ℝ) : ℂ) *
          ζ ^ (k : ℕ) = _
      rw [Fin.sum_univ_eq_sum_range (fun k ↦
        ((if k = q - 1 then (1 : ℝ) else d / z₀ ^ (k + 1) : ℝ) : ℂ) * ζ ^ k) q]
      nth_rw 1 [show q = (q - 1) + 1 by omega]
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, Complex.ofReal_one, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ne : k ≠ q - 1 := Nat.ne_of_lt (Finset.mem_range.mp hk)
      simp only [hk_ne, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_pow]
    rw [hsum_fin]
    set m : ℕ := q - 2
    have hm : q - 1 = m + 1 := by omega
    have htel :
        ((z₀ : ℂ) - ζ) *
            (∑ k ∈ Finset.range (m + 1), ((d : ℂ) / (z₀ : ℂ) ^ (k + 1)) * ζ ^ k) =
          (d : ℂ) - ((d : ℂ) / (z₀ : ℂ) ^ (m + 1)) * ζ ^ (m + 1) := by
      induction m with
      | zero =>
        simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_zero, pow_one, mul_one]
        field_simp [hz₀_ne]
      | succ r ihr =>
        rw [Finset.sum_range_succ, mul_add, ihr]
        have hzr : (z₀ : ℂ) ^ (r + 1 + 1) = (z₀ : ℂ) ^ (r + 1) * (z₀ : ℂ) := pow_succ _ _
        have hzr_ne : (z₀ : ℂ) ^ (r + 1) ≠ 0 := pow_ne_zero _ hz₀_ne
        have hterm :
            ((z₀ : ℂ) - ζ) * ((d : ℂ) / (z₀ : ℂ) ^ (r + 1 + 1) * ζ ^ (r + 1)) =
              ((d : ℂ) / (z₀ : ℂ) ^ (r + 1)) * ζ ^ (r + 1) -
                ((d : ℂ) / (z₀ : ℂ) ^ (r + 1 + 1)) * ζ ^ (r + 1 + 1) := by
          rw [hzr, pow_succ ζ (r + 1)]
          field_simp [hzr_ne, hz₀_ne]
        rw [hterm]
        ring
    have hζ_mul : ζ * ζ ^ (m + 1) = ζ ^ (q - 1) + (d : ℂ) := by
      rw [mul_comm, ← pow_succ, show m + 1 + 1 = q by omega, hζ_root]
    rw [hm, mul_add, htel, sub_mul, hζ_mul, ← hm]
    have hz₀_div : (d : ℂ) / (z₀ : ℂ) ^ (q - 1) + 1 = (z₀ : ℂ) := by
      have hz0_c : (z₀ : ℂ) ^ q = (z₀ : ℂ) ^ (q - 1) + (d : ℂ) := by exact_mod_cast hz₀_root
      have hzq_split : (z₀ : ℂ) ^ q = (z₀ : ℂ) ^ (q - 1) * (z₀ : ℂ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ]
      have hzq1_ne : (z₀ : ℂ) ^ (q - 1) ≠ 0 := pow_ne_zero _ hz₀_ne
      apply mul_right_cancel₀ hzq1_ne
      rw [add_mul, one_mul, div_mul_cancel₀ _ hzq1_ne, add_comm, ← hz0_c, hzq_split]
      ring
    linear_combination -ζ ^ (q - 1) * hz₀_div

/-- Closed-form projection formula for the leading Vandermonde constant $C_0$:
$C_0 = (\sum_{k=0}^{q-1} w_k x_k) / (\sum_{k=0}^{q-1} w_k z_0^k)$. -/
private lemma recurrenceConstants_zero_eq_real {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d)
    (x : ℕ → ℝ) :
    recurrenceConstants q d x ⟨0, hq⟩ =
      (((∑ k : Fin q, leadingLeftWeight q d k * x k) /
        (∑ k : Fin q, leadingLeftWeight q d k * (clusterLeadingRoot q d) ^ (k : ℕ)) : ℝ) : ℂ) := by
  set z := clusterRoots q d
  set z₀ := clusterLeadingRoot q d
  set w := leadingLeftWeight q d
  set C := recurrenceConstants q d x
  have horth : ∀ j : Fin q, j ≠ ⟨0, hq⟩ → ∑ k : Fin q, (w k : ℂ) * z j ^ (k : ℕ) = 0 := by
    intro j hj
    have hne : (z₀ : ℂ) - z j ≠ 0 := by
      dsimp only [z, z₀]
      rw [← clusterRoots_zero hq hd]
      exact sub_ne_zero.mpr (fun h ↦ hj (clusterRoots_injective hq hd h.symm))
    exact (mul_eq_zero.mp
      (sub_mul_sum_leadingLeftWeight_eq_zero hq hd (isRoot_clusterRoots hq hd j))).resolve_left hne
  have hlhs :
      ∑ k : Fin q, (w k : ℂ) * (x k : ℂ) =
        C ⟨0, hq⟩ * ∑ k : Fin q, (w k : ℂ) * (z₀ : ℂ) ^ (k : ℕ) := by
    calc
      ∑ k : Fin q, (w k : ℂ) * (x k : ℂ)
        = ∑ k : Fin q, (w k : ℂ) * ∑ j : Fin q, C j * z j ^ (k : ℕ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← sum_recurrenceConstants_mul_pow_eq hq hd x k]
      _ = ∑ j : Fin q, C j * ∑ k : Fin q, (w k : ℂ) * z j ^ (k : ℕ) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = C ⟨0, hq⟩ * ∑ k : Fin q, (w k : ℂ) * z ⟨0, hq⟩ ^ (k : ℕ) := by
            rw [Finset.sum_eq_single ⟨0, hq⟩]
            · intro j _ hj; rw [horth j hj, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = C ⟨0, hq⟩ * ∑ k : Fin q, (w k : ℂ) * (z₀ : ℂ) ^ (k : ℕ) := by
            dsimp only [z, z₀]
            rw [clusterRoots_zero hq hd]
  have hden_pos : 0 < ∑ k : Fin q, w k * z₀ ^ (k : ℕ) :=
    Finset.sum_pos (fun k _ ↦ mul_pos (leadingLeftWeight_pos hq hd k)
      (pow_pos (clusterLeadingRoot_pos hq hd) _)) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  have hden_c : ∑ k : Fin q, (w k : ℂ) * (z₀ : ℂ) ^ (k : ℕ) =
      ((∑ k : Fin q, w k * z₀ ^ (k : ℕ) : ℝ) : ℂ) := by
    push_cast; rfl
  have hnum_c : ∑ k : Fin q, (w k : ℂ) * (x k : ℂ) =
      ((∑ k : Fin q, w k * x k : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hden_c, hnum_c] at hlhs
  have hden_ne : ((∑ k : Fin q, w k * z₀ ^ (k : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  rw [Complex.ofReal_div]
  exact eq_div_of_mul_eq hden_ne hlhs.symm

/-- Reality of the leading Vandermonde constant $C_0$: $\mathrm{Im}(C_0) = 0$ for any real initial
data $x_0, \dots, x_{q-1}$. -/
theorem recurrenceConstants_zero_im {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) (x : ℕ → ℝ) :
    (recurrenceConstants q d x ⟨0, hq⟩).im = 0 := by
  rw [recurrenceConstants_zero_eq_real hq hd x, Complex.ofReal_im]

/-- Strict positivity $\mathrm{Re}(C_0) > 0$ of the leading Vandermonde constant whenever
$x_i > 0$ for all $i < q$. -/
theorem recurrenceConstants_zero_re_pos {q : ℕ} (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d)
    {x : ℕ → ℝ} (hx : ∀ i < q, 0 < x i) :
    0 < (recurrenceConstants q d x ⟨0, hq⟩).re := by
  rw [recurrenceConstants_zero_eq_real hq hd x, Complex.ofReal_re]
  refine div_pos ?_ ?_
  · exact Finset.sum_pos (fun k _ ↦ mul_pos (leadingLeftWeight_pos hq hd k) (hx k k.2))
      ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  · exact Finset.sum_pos (fun k _ ↦ mul_pos (leadingLeftWeight_pos hq hd k)
      (pow_pos (clusterLeadingRoot_pos hq hd) _)) ⟨⟨0, hq⟩, Finset.mem_univ _⟩

/-! ### Main large deviation theorems (`teoQ` and `teoR`, Section 3.1) -/

private lemma measurable_natCast_real : Measurable (Nat.cast : ℕ → ℝ) :=
  Measurable.of_discrete

private lemma integrable_exp_countPrefix {α : Type*} [MeasurableSpace α]
    {P : Measure (ℕ → α)} [IsFiniteMeasure P]
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (n : ℕ) (lam : ℝ) :
    Integrable (fun w ↦ Real.exp (lam * (countPrefix A n w : ℝ))) P := by
  have hmeas : Measurable (fun w ↦ Real.exp (lam * (countPrefix A n w : ℝ))) :=
    (measurable_const.mul (measurable_natCast_real.comp (measurable_countPrefix hA n))).exp
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp (|lam| * (n : ℝ)))
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.mpr ?_
  calc
    lam * (countPrefix A n w : ℝ) ≤ |lam| * (countPrefix A n w : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self lam) (Nat.cast_nonneg _)
    _ ≤ |lam| * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (countPrefix_le A n w)) (abs_nonneg lam)

private lemma chernoff_countPrefix_le {α : Type*} [MeasurableSpace α]
    {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    {A : Set (ℕ → α)} (hA : MeasurableSet A)
    {lam : ℝ} (hlam : 0 ≤ lam) (thresh : ℝ) (n : ℕ) :
    P.real {w | thresh ≤ (countPrefix A n w : ℝ)} ≤
      Real.exp (-lam * thresh) * ∫ w, Real.exp (lam * (countPrefix A n w : ℝ)) ∂P := by
  set E : Set (ℕ → α) := {w | thresh ≤ (countPrefix A n w : ℝ)}
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const (measurable_natCast_real.comp (measurable_countPrefix hA n))
  have hint_ind : Integrable (E.indicator fun _ ↦ Real.exp (lam * thresh)) P :=
    (integrable_const _).indicator hE
  have hint_exp := integrable_exp_countPrefix (P := P) hA n lam
  have hpt : ∀ w, (E.indicator fun _ ↦ Real.exp (lam * thresh)) w ≤
      Real.exp (lam * (countPrefix A n w : ℝ)) := fun w ↦ by
    by_cases hw : w ∈ E
    · rw [Set.indicator_of_mem hw]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hlam)
    · rw [Set.indicator_of_notMem hw]
      exact Real.exp_nonneg _
  have hint_le := integral_mono hint_ind hint_exp hpt
  rw [integral_indicator hE, setIntegral_const, smul_eq_mul] at hint_le
  calc
    P.real E = (P.real E * Real.exp (lam * thresh)) * Real.exp (-lam * thresh) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ ≤ (∫ w, Real.exp (lam * (countPrefix A n w : ℝ)) ∂P) * Real.exp (-lam * thresh) :=
      mul_le_mul_of_nonneg_right hint_le (Real.exp_nonneg _)
    _ = Real.exp (-lam * thresh) * ∫ w, Real.exp (lam * (countPrefix A n w : ℝ)) ∂P :=
      mul_comm _ _

private lemma sum_fin_eq_zero_add_succ {q : ℕ} (hq : 1 ≤ q) (f : Fin q → ℂ) :
    ∑ j : Fin q, f j = f ⟨0, hq⟩ + ∑ i : Fin (q - 1), f ⟨(i : ℕ) + 1, by omega⟩ := by
  rcases q with _ | m
  · omega
  · rw [Fin.sum_univ_succ]
    rfl

private lemma integrable_exp_residual_of_le_lam0 {α : Type*} [MeasurableSpace α]
    {P : Measure (ℕ → α)} {A : Set (ℕ → α)} (hA : MeasurableSet A)
    {q : ℕ} {lam0 lam : ℝ} (hle : lam ≤ lam0)
    (hint0 : Integrable (fun w ↦ Real.exp (lam0 * (residualClusterSize A q w : ℝ))) (P[|A])) :
    Integrable (fun w ↦ Real.exp (lam * (residualClusterSize A q w : ℝ))) (P[|A]) := by
  have hmeas : Measurable (fun w ↦ Real.exp (lam * (residualClusterSize A q w : ℝ))) :=
    (measurable_const.mul (measurable_natCast_real.comp (measurable_residualClusterSize hA q))).exp
  refine hint0.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))

private lemma one_le_residualMGF_of_nonneg {α : Type*} [MeasurableSpace α]
    {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    {A : Set (ℕ → α)} (hApos : 0 < P.real A)
    {q : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hint : Integrable (fun w ↦ Real.exp (lam * (residualClusterSize A q w : ℝ))) (P[|A])) :
    1 ≤ residualMGF P A q lam := by
  have hne : P A ≠ 0 := by
    intro h0; rw [Measure.real, h0, ENNReal.toReal_zero] at hApos; exact lt_irrefl 0 hApos
  have _ : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hne
  rw [residualMGF_def]
  have hmono : ∫ _w : ℕ → α, (1 : ℝ) ∂(P[|A]) ≤
      ∫ w, Real.exp (lam * (residualClusterSize A q w : ℝ)) ∂(P[|A]) :=
    integral_mono (integrable_const 1) hint fun w ↦
      Real.one_le_exp (mul_nonneg hlam (Nat.cast_nonneg _))
  rwa [integral_const, probReal_univ, smul_eq_mul, mul_one] at hmono

private lemma one_le_integral_exp_countPrefix {α : Type*} [MeasurableSpace α]
    {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    {A : Set (ℕ → α)} (hA : MeasurableSet A)
    {lam : ℝ} (hlam : 0 ≤ lam) (m : ℕ) :
    1 ≤ ∫ w, Real.exp (lam * (countPrefix A m w : ℝ)) ∂P := by
  have hmono : ∫ _w : ℕ → α, (1 : ℝ) ∂P ≤
      ∫ w, Real.exp (lam * (countPrefix A m w : ℝ)) ∂P :=
    integral_mono (integrable_const 1) (integrable_exp_countPrefix hA m lam) fun w ↦
      Real.one_le_exp (mul_nonneg hlam (Nat.cast_nonneg _))
  rwa [integral_const, probReal_univ, smul_eq_mul, mul_one] at hmono

/-- Optimal exponential tilt $\lambda_Q$ for $(P, A, q, \psi)$ at excess drift scale $\delta$. -/
@[nolint defsWithUnderscore]
noncomputable def teoQLambda {α : Type*} [MeasurableSpace α]
    (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ) (ψ δ : ℝ) : ℝ :=
  let pStar := ψ * P.real A
  let mu1 := meanResidualCluster P A q
  let lam0 := lambdaZero δ pStar mu1
  lambdaQ δ pStar (thetaParam lam0) mu1 (kappaZero P A q lam0)

/-- Recurrence parameter $d = p^* (e^{\lambda_Q} - 1) M(\lambda_Q)$ in Theorem 1. -/
@[nolint defsWithUnderscore]
noncomputable def teoQRecurrenceParam {α : Type*} [MeasurableSpace α]
    (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ) (ψ δ : ℝ) : ℝ :=
  let lq := teoQLambda P A q ψ δ
  (ψ * P.real A) * (Real.exp lq - 1) * residualMGF P A q lq

/-- Vandermonde constants $C_0, \dots, C_{q-1} \in \mathbb{C}$ in Theorem 1,
defined by $C = V(z)^{-1} I$ where $z_0, \dots, z_{q-1}$ are the roots of
$z^q - z^{q-1} - d$ with $d = p^* (e^{\lambda_Q} - 1) M(\lambda_Q)$ and
$I_m = \mathbb{E}[e^{\lambda_Q N_m}]$ ($0 \le m < q$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def teoQConstants {α : Type*} [MeasurableSpace α]
    (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ) (ψ eps : ℝ) : Fin q → ℂ :=
  let epsEff := eps - (ψ * P.real A - P.real A)
  let lq := teoQLambda P A q ψ epsEff
  recurrenceConstants q (teoQRecurrenceParam P A q ψ epsEff)
    (fun m ↦ ∫ w, Real.exp (lq * (countPrefix A m w : ℝ)) ∂P)

theorem teoQConstants_def {α : Type*} [MeasurableSpace α]
    (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ) (ψ eps : ℝ) :
    teoQConstants P A q ψ eps =
      let epsEff := eps - (ψ * P.real A - P.real A)
      let lq := teoQLambda P A q ψ epsEff
      recurrenceConstants q (teoQRecurrenceParam P A q ψ epsEff)
        (fun m ↦ ∫ w, Real.exp (lq * (countPrefix A m w : ℝ)) ∂P) := rfl

/-- Decomposition $C = C' + C''$ of `teoQConstants` into the geometric-initial-condition vector
$C' = V(z)^{-1} I'$ ($I'_i = x_1^i$) and the correlation remainder $C'' = V(z)^{-1} (I - I')$
(Remark 1 in Section 3.1 and Eqs. (14)–(18) in Section 4.2). -/
theorem teoQConstants_eq_add {α : Type*} [MeasurableSpace α]
    (P : Measure (ℕ → α)) (A : Set (ℕ → α)) (q : ℕ) (ψ eps : ℝ) :
    let epsEff := eps - (ψ * P.real A - P.real A)
    let lq := teoQLambda P A q ψ epsEff
    let z := clusterRoots q (teoQRecurrenceParam P A q ψ epsEff)
    let x : ℕ → ℝ := fun m ↦ ∫ w, Real.exp (lq * (countPrefix A m w : ℝ)) ∂P
    teoQConstants P A q ψ eps =
      ((colVandermonde z)⁻¹ *ᵥ fun i : Fin q ↦ (x 1 : ℂ) ^ (i : ℕ)) +
        ((colVandermonde z)⁻¹ *ᵥ fun i : Fin q ↦ (x i : ℂ) - (x 1 : ℂ) ^ (i : ℕ)) := by
  intro epsEff lq z x
  rw [teoQConstants_def, recurrenceConstants_def]
  have hvec : (fun i : Fin q ↦ (x i : ℂ)) =
      (fun i : Fin q ↦ (x 1 : ℂ) ^ (i : ℕ)) +
        (fun i : Fin q ↦ (x i : ℂ) - (x 1 : ℂ) ^ (i : ℕ)) := by
    ext i
    simp
  rw [hvec, Matrix.mulVec_add]

/-- Secondary-root spectral sum $\sum_{i=1}^{q-1} C_i z_i^n$ appearing in Eq. (2)
of Theorem 1. -/
@[nolint defsWithUnderscore]
noncomputable def secondarySpectralSum {q : ℕ} (hq : 1 ≤ q) (d : ℝ)
    (C : Fin q → ℂ) (n : ℕ) : ℂ :=
  ∑ i : Fin (q - 1), C ⟨(i : ℕ) + 1, by omega⟩ * (clusterRoots q d ⟨(i : ℕ) + 1, by omega⟩) ^ n

private theorem teoQ_of_sub_le {α : Type*} [MeasurableSpace α]
    {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    (hstat : MeasurePreserving leftShift P P)
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hApos : 0 < P.real A)
    {q : ℕ} (hq : 1 ≤ q)
    {ψ : ℝ} (hpsi : IsPsiProcess P A q ψ)
    (hfin : ∀ᵐ w ∂(P[|A]), HasFiniteCluster A q w)
    {eps epsQ : ℝ} (hepsQ : 0 < epsQ) (hle_eff : epsQ ≤ eps - (ψ * P.real A - P.real A))
    (hint0 : Integrable (fun w ↦
      Real.exp (lambdaZero epsQ (ψ * P.real A)
        (meanResidualCluster P A q) * (residualClusterSize A q w : ℝ))) (P[|A]))
    (n : ℕ) :
    let p := P.real A
    let pStar := ψ * p
    let mu1 := meanResidualCluster P A q
    let lam0 := lambdaZero epsQ pStar mu1
    let theta0 := thetaParam lam0
    let kappa0 := kappaZero P A q lam0
    let lq := lambdaQ epsQ pStar theta0 mu1 kappa0
    let d := pStar * (Real.exp lq - 1) * residualMGF P A q lq
    let C := recurrenceConstants q d (fun m ↦ ∫ w, Real.exp (lq * (countPrefix A m w : ℝ)) ∂P)
    let secSum := secondarySpectralSum hq d C n
    (C ⟨0, hq⟩).im = 0 ∧ 0 < (C ⟨0, hq⟩).re ∧
      secSum.im = 0 ∧
      P.real {w | (p + eps) * (n : ℝ) ≤ (countPrefix A n w : ℝ)} ≤
        (C ⟨0, hq⟩).re * Real.exp (quarticQ epsQ pStar theta0 mu1 kappa0 lq * (n : ℝ)) +
          secSum.re * Real.exp (-lq * (p + eps) * (n : ℝ)) := by
  intro p pStar mu1 lam0 theta0 kappa0 lq d C secSum
  have hpStar : 0 < pStar := mul_pos hpsi.1 hApos
  have hmu1 : 0 ≤ mu1 := meanResidualCluster_nonneg P A q
  have hlam0 : 0 < lam0 := lambdaZero_pos hepsQ hpStar hmu1
  have htheta0 : 1 / 2 < theta0 := one_half_lt_thetaParam hlam0
  have hkappa0 : 0 ≤ kappa0 := kappaZero_nonneg hA hApos hlam0 hint0
  obtain ⟨hlq_pos, _, hlq_lt, _, _, _⟩ := lambdaQ_spec hepsQ hpStar htheta0 hmu1 hkappa0
  have hintM : Integrable (fun w ↦ Real.exp (lq * (residualClusterSize A q w : ℝ))) (P[|A]) :=
    integrable_exp_residual_of_le_lam0 hA hlq_lt.le hint0
  have hM_ge : 1 ≤ residualMGF P A q lq :=
    one_le_residualMGF_of_nonneg hApos hlq_pos.le hintM
  have hd : 0 < d := by
    have hexp_pos : 0 < Real.exp lq - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hlq_pos)
    have hM_pos : 0 < residualMGF P A q lq := by linarith
    exact mul_pos (mul_pos hpStar hexp_pos) hM_pos
  set x : ℕ → ℝ := fun m ↦ ∫ w, Real.exp (lq * (countPrefix A m w : ℝ)) ∂P
  have hrec : ∀ m, q ≤ m → x m ≤ x (m - 1) + d * x (m - q) := fun m hm ↦
    exp_countPrefix_recurrence hstat hA hApos hq hpsi hfin hlq_pos.le hintM hm
  have hmaj := recurrence_spectral_majorization hq hd hrec n
  have hC0_im : (C ⟨0, hq⟩).im = 0 := recurrenceConstants_zero_im hq hd x
  have hC0_re : 0 < (C ⟨0, hq⟩).re := recurrenceConstants_zero_re_pos hq hd fun m _ ↦
    lt_of_lt_of_le zero_lt_one (one_le_integral_exp_countPrefix hA hlq_pos.le m)
  have hsplit := sum_fin_eq_zero_add_succ hq (fun j ↦ C j * (clusterRoots q d j) ^ n)
  have hlead_term :
      C ⟨0, hq⟩ * (clusterRoots q d ⟨0, hq⟩) ^ n =
        (((C ⟨0, hq⟩).re * (clusterLeadingRoot q d) ^ n : ℝ) : ℂ) := by
    have hC0_eq : C ⟨0, hq⟩ = ((C ⟨0, hq⟩).re : ℂ) := Complex.ext rfl hC0_im
    rw [clusterRoots_zero hq hd, hC0_eq]
    push_cast
    rfl
  have hsec_im : secSum.im = 0 := by
    have htot := hmaj.1
    rw [hsplit, hlead_term, Complex.add_im, Complex.ofReal_im, zero_add] at htot
    exact htot
  have hxn_le : x n ≤ (C ⟨0, hq⟩).re * (clusterLeadingRoot q d) ^ n + secSum.re := by
    have hre := hmaj.2
    rw [hsplit, hlead_term, Complex.add_re, Complex.ofReal_re] at hre
    exact hre
  have hchernoff := chernoff_countPrefix_le (P := P) hA hlq_pos.le ((p + eps) * (n : ℝ)) n
  have hexp_shift : -lq * ((p + eps) * (n : ℝ)) = -lq * (p + eps) * (n : ℝ) := by ring
  rw [hexp_shift] at hchernoff
  have hdom :
      (clusterLeadingRoot q d) ^ n * Real.exp (-lq * (p + eps) * (n : ℝ)) ≤
        Real.exp (quarticQ epsQ pStar theta0 mu1 kappa0 lq * (n : ℝ)) := by
    have hz0_le : clusterLeadingRoot q d ≤ Real.exp d :=
      (clusterLeadingRoot_le_one_add hq hd).trans (by linarith [Real.add_one_le_exp d])
    have hz0_pow : (clusterLeadingRoot q d) ^ n ≤ Real.exp (d * (n : ℝ)) := by
      calc
        (clusterLeadingRoot q d) ^ n ≤ (Real.exp d) ^ n :=
          pow_le_pow_left₀ (clusterLeadingRoot_pos hq hd).le hz0_le n
        _ = Real.exp (d * (n : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
    have hexp_qa := lemma_quartic_a hlam0 hlq_pos.le hlq_lt.le
    have hexp_qb := lemma_quartic_b hA hApos hlam0 hlq_pos.le hlq_lt.le hint0
    have hd_le : d ≤ pStar * (lq + theta0 * lq ^ 2) * (1 + mu1 * lq + kappa0 * lq ^ 2) := by
      have h1 : 0 ≤ Real.exp lq - 1 := sub_nonneg.mpr (Real.one_le_exp hlq_pos.le)
      have h2 : 0 ≤ 1 + mu1 * lq + kappa0 * lq ^ 2 := by positivity
      calc
        d = pStar * ((Real.exp lq - 1) * residualMGF P A q lq) := by dsimp only [d]; ring
        _ ≤ pStar * ((lq + theta0 * lq ^ 2) * (1 + mu1 * lq + kappa0 * lq ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hexp_qa hexp_qb (zero_le_one.trans hM_ge) (by positivity)) hpStar.le
        _ = pStar * (lq + theta0 * lq ^ 2) * (1 + mu1 * lq + kappa0 * lq ^ 2) := by ring
    have hexp_rate : -lq * (p + eps) + d ≤ quarticQ epsQ pStar theta0 mu1 kappa0 lq := by
      rw [quarticQ_eq_factored]
      have hlin : -(p + eps) * lq ≤ -(pStar + epsQ) * lq :=
        mul_le_mul_of_nonneg_right (by linarith) hlq_pos.le
      linarith
    calc
      (clusterLeadingRoot q d) ^ n * Real.exp (-lq * (p + eps) * (n : ℝ))
          ≤ Real.exp (d * (n : ℝ)) * Real.exp (-lq * (p + eps) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hz0_pow (Real.exp_nonneg _)
      _ = Real.exp ((-lq * (p + eps) + d) * (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (quarticQ epsQ pStar theta0 mu1 kappa0 lq * (n : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexp_rate (Nat.cast_nonneg n))
  refine ⟨hC0_im, hC0_re, hsec_im, ?_⟩
  calc
    P.real {w | (p + eps) * (n : ℝ) ≤ (countPrefix A n w : ℝ)}
        ≤ Real.exp (-lq * (p + eps) * (n : ℝ)) * x n := hchernoff
    _ ≤ Real.exp (-lq * (p + eps) * (n : ℝ)) *
          ((C ⟨0, hq⟩).re * (clusterLeadingRoot q d) ^ n + secSum.re) :=
      mul_le_mul_of_nonneg_left hxn_le (Real.exp_nonneg _)
    _ = (C ⟨0, hq⟩).re * ((clusterLeadingRoot q d) ^ n * Real.exp (-lq * (p + eps) * (n : ℝ))) +
          secSum.re * Real.exp (-lq * (p + eps) * (n : ℝ)) := by ring
    _ ≤ (C ⟨0, hq⟩).re * Real.exp (quarticQ epsQ pStar theta0 mu1 kappa0 lq * (n : ℝ)) +
          secSum.re * Real.exp (-lq * (p + eps) * (n : ℝ)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hdom hC0_re.le) _

/-- **Theorem 1 (Eq. (2))**: large deviation upper bound for a
stationary $\Psi(q)$-process $(X_n)_{n \in \mathbb{N}}$ with invariant probability measure `P` and
positive-measure target event `A`. Setting $p = \mathbb{P}(A)$, $p^* = \psi p$,
$\tilde{\epsilon} = \epsilon - (p^* - p) > 0$, $\lambda_0 = \tilde{\epsilon} / (p^*(1 + 2\mu_1))$,
and $\lambda_Q = \arg\min_{0 < \lambda \le \lambda_0} Q(\lambda)$, for every $n \in \mathbb{N}$:
- the leading constant $C_0$ is real and strictly positive,
- the secondary-root sum $\sum_{i=1}^{q-1} C_i z_i^n$ has zero imaginary part, and
- $\mathbb{P}(N_n \ge (p + \epsilon) n) \le C_0 e^{Q(\lambda_Q) n} +
  \left(\sum_{i=1}^{q-1} C_i z_i^n\right) e^{-\lambda_Q (p + \epsilon) n}$. -/
theorem teoQ {α : Type*} [MeasurableSpace α]
    {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    (hstat : MeasurePreserving leftShift P P)
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hApos : 0 < P.real A)
    {q : ℕ} (hq : 1 ≤ q)
    {ψ : ℝ} (hpsi : IsPsiProcess P A q ψ)
    (hfin : ∀ᵐ w ∂(P[|A]), HasFiniteCluster A q w)
    {eps : ℝ} (heps : 0 < eps - (ψ * P.real A - P.real A))
    (hint0 : Integrable (fun w ↦
      Real.exp (lambdaZero (eps - (ψ * P.real A - P.real A)) (ψ * P.real A)
        (meanResidualCluster P A q) * (residualClusterSize A q w : ℝ))) (P[|A]))
    (n : ℕ) :
    let p := P.real A
    let pStar := ψ * p
    let epsEff := eps - (pStar - p)
    let mu1 := meanResidualCluster P A q
    let lam0 := lambdaZero epsEff pStar mu1
    let theta0 := thetaParam lam0
    let kappa0 := kappaZero P A q lam0
    let lq := lambdaQ epsEff pStar theta0 mu1 kappa0
    let d := pStar * (Real.exp lq - 1) * residualMGF P A q lq
    let C := teoQConstants P A q ψ eps
    let secSum := secondarySpectralSum hq d C n
    (C ⟨0, hq⟩).im = 0 ∧ 0 < (C ⟨0, hq⟩).re ∧
      secSum.im = 0 ∧
      P.real {w | (p + eps) * (n : ℝ) ≤ (countPrefix A n w : ℝ)} ≤
        (C ⟨0, hq⟩).re * Real.exp (quarticQ epsEff pStar theta0 mu1 kappa0 lq * (n : ℝ)) +
          secSum.re * Real.exp (-lq * (p + eps) * (n : ℝ)) :=
  teoQ_of_sub_le hstat hA hApos hq hpsi hfin heps le_rfl hint0 n

/-- Unshifted specialization of `teoQ` when $\Psi(q) \le 1$ (so $p^* \le p$): for every
$\epsilon > 0$ and $n \in \mathbb{N}$, Eq. (2) holds with the unshifted quartic
polynomial $Q(\lambda)$ and $\lambda_0 = \epsilon / (p^*(1 + 2\mu_1))$. -/
theorem teoQ_psi_le_one {α : Type*} [MeasurableSpace α]
    {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    (hstat : MeasurePreserving leftShift P P)
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hApos : 0 < P.real A)
    {q : ℕ} (hq : 1 ≤ q)
    {ψ : ℝ} (hpsi : IsPsiProcess P A q ψ) (hpsi_le : ψ ≤ 1)
    (hfin : ∀ᵐ w ∂(P[|A]), HasFiniteCluster A q w)
    {eps : ℝ} (heps : 0 < eps)
    (hint0 : Integrable (fun w ↦
      Real.exp (lambdaZero eps (ψ * P.real A)
        (meanResidualCluster P A q) * (residualClusterSize A q w : ℝ))) (P[|A]))
    (n : ℕ) :
    let p := P.real A
    let pStar := ψ * p
    let mu1 := meanResidualCluster P A q
    let lam0 := lambdaZero eps pStar mu1
    let theta0 := thetaParam lam0
    let kappa0 := kappaZero P A q lam0
    let lq := lambdaQ eps pStar theta0 mu1 kappa0
    let d := pStar * (Real.exp lq - 1) * residualMGF P A q lq
    let C := recurrenceConstants q d (fun m ↦ ∫ w, Real.exp (lq * (countPrefix A m w : ℝ)) ∂P)
    let secSum := secondarySpectralSum hq d C n
    (C ⟨0, hq⟩).im = 0 ∧ 0 < (C ⟨0, hq⟩).re ∧
      secSum.im = 0 ∧
      P.real {w | (p + eps) * (n : ℝ) ≤ (countPrefix A n w : ℝ)} ≤
        (C ⟨0, hq⟩).re * Real.exp (quarticQ eps pStar theta0 mu1 kappa0 lq * (n : ℝ)) +
          secSum.re * Real.exp (-lq * (p + eps) * (n : ℝ)) := by
  have hle : eps ≤ eps - (ψ * P.real A - P.real A) := by
    nlinarith
  exact teoQ_of_sub_le hstat hA hApos hq hpsi hfin heps hle hint0 n

/-- Specialization of `teoQ` to gap $q = 1$: the secondary-root sum is empty, $C_0 = 1$, and
$\mathbb{P}(N_n \ge (p + \epsilon) n) \le e^{Q(\lambda_Q) n}$. -/
theorem teoQ_q_one {α : Type*} [MeasurableSpace α]
    {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    (hstat : MeasurePreserving leftShift P P)
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hApos : 0 < P.real A)
    {ψ : ℝ} (hpsi : IsPsiProcess P A 1 ψ)
    (hfin : ∀ᵐ w ∂(P[|A]), HasFiniteCluster A 1 w)
    {eps : ℝ} (heps : 0 < eps - (ψ * P.real A - P.real A))
    (hint0 : Integrable (fun w ↦
      Real.exp (lambdaZero (eps - (ψ * P.real A - P.real A)) (ψ * P.real A)
        (meanResidualCluster P A 1) * (residualClusterSize A 1 w : ℝ))) (P[|A]))
    (n : ℕ) :
    let p := P.real A
    let pStar := ψ * p
    let epsEff := eps - (pStar - p)
    let mu1 := meanResidualCluster P A 1
    let lam0 := lambdaZero epsEff pStar mu1
    let theta0 := thetaParam lam0
    let kappa0 := kappaZero P A 1 lam0
    let lq := lambdaQ epsEff pStar theta0 mu1 kappa0
    P.real {w | (p + eps) * (n : ℝ) ≤ (countPrefix A n w : ℝ)} ≤
      Real.exp (quarticQ epsEff pStar theta0 mu1 kappa0 lq * (n : ℝ)) := by
  have h := (teoQ hstat hA hApos le_rfl hpsi hfin heps hint0 n).2.2.2
  dsimp only [secondarySpectralSum] at h ⊢
  set p := P.real A
  set pStar := ψ * p
  set epsEff := eps - (pStar - p)
  set mu1 := meanResidualCluster P A 1
  set lam0 := lambdaZero epsEff pStar mu1
  set theta0 := thetaParam lam0
  set kappa0 := kappaZero P A 1 lam0
  set lq := lambdaQ epsEff pStar theta0 mu1 kappa0
  set d := pStar * (Real.exp lq - 1) * residualMGF P A 1 lq
  have hpStar : 0 < pStar := mul_pos hpsi.1 hApos
  have hlam0 : 0 < lam0 := lambdaZero_pos heps hpStar (meanResidualCluster_nonneg P A 1)
  have hlq_pos : 0 < lq := (lambdaQ_spec heps hpStar (one_half_lt_thetaParam hlam0)
    (meanResidualCluster_nonneg P A 1) (kappaZero_nonneg hA hApos hlam0 hint0)).1
  have hlq_lt : lq < lam0 := (lambdaQ_spec heps hpStar (one_half_lt_thetaParam hlam0)
    (meanResidualCluster_nonneg P A 1) (kappaZero_nonneg hA hApos hlam0 hint0)).2.2.1
  have hintM := integrable_exp_residual_of_le_lam0 hA hlq_lt.le hint0
  have hd : 0 < d := by
    have hM := one_le_residualMGF_of_nonneg hApos hlq_pos.le hintM
    exact mul_pos (mul_pos hpStar (sub_pos.mpr (Real.one_lt_exp_iff.mpr hlq_pos))) (by linarith)
  have hC0 : (teoQConstants P A 1 ψ eps 0).re = 1 := by
    change (recurrenceConstants 1 d
      (fun m ↦ ∫ w, Real.exp (lq * (countPrefix A m w : ℝ)) ∂P) 0).re = 1
    rw [recurrenceConstants_one hd]
    simp [countPrefix_zero, probReal_univ]
  have hsec0 : (∑ i : Fin (1 - 1),
      teoQConstants P A 1 ψ eps ⟨(i : ℕ) + 1, by omega⟩ *
        (clusterRoots 1 d ⟨(i : ℕ) + 1, by omega⟩) ^ n).re = 0 := by
    simp
  simp only [Fin.zero_eta] at h
  rw [hC0, one_mul, hsec0, zero_mul, add_zero] at h
  exact h

/-- Parametric cubic rate comparison and explicit algebraic upper bounds for any positive
deviation scale $\delta > 0$. -/
theorem teoR_bound {α : Type*} [MeasurableSpace α]
    {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hApos : 0 < P.real A)
    (q : ℕ) {ψ : ℝ} (hpsi : 0 < ψ)
    {δ : ℝ} (hδ : 0 < δ)
    (hint0 : Integrable (fun w ↦
      Real.exp (lambdaZero δ (ψ * P.real A)
        (meanResidualCluster P A q) * (residualClusterSize A q w : ℝ))) (P[|A])) :
    let pStar := ψ * P.real A
    let mu1 := meanResidualCluster P A q
    let lam0 := lambdaZero δ pStar mu1
    let theta0 := thetaParam lam0
    let kappa0 := kappaZero P A q lam0
    let kappa1 := kappaOne P A q lam0
    let lq := lambdaQ δ pStar theta0 mu1 kappa0
    let lr := lambdaR δ pStar theta0 kappa1
    let rad := Real.sqrt ((pStar * (theta0 + kappa1)) ^ 2 + 3 * theta0 * kappa1 * pStar * δ)
    quarticQ δ pStar theta0 mu1 kappa0 lq ≤ cubicR δ pStar theta0 kappa1 lr ∧
      cubicR δ pStar theta0 kappa1 lr ≤
        -(δ ^ 2 / (2 * (rad + pStar * (theta0 + kappa1)))) ∧
      -(δ ^ 2 / (2 * (rad + pStar * (theta0 + kappa1)))) ≤
        -(δ ^ 2 / (4 * rad)) ∧
      -(δ ^ 2 / (4 * rad)) ≤
        -(δ ^ 2 / (4 * pStar * (theta0 + kappa1) *
          Real.sqrt (1 + 3 * δ / (4 * pStar)))) := by
  intro pStar mu1 lam0 theta0 kappa0 kappa1 lq lr rad
  have hpStar : 0 < pStar := mul_pos hpsi hApos
  have hmu1 : 0 ≤ mu1 := meanResidualCluster_nonneg P A q
  have hlam0 : 0 < lam0 := lambdaZero_pos hδ hpStar hmu1
  have htheta0 : 1 / 2 < theta0 := one_half_lt_thetaParam hlam0
  have hth_pos : 0 < theta0 := by linarith
  have hkappa0 : 0 ≤ kappa0 := kappaZero_nonneg hA hApos hlam0 hint0
  have hmu_le : mu1 ≤ kappa1 := meanResidualCluster_le_kappaOne hA hApos hlam0 hint0
  have hk1 : 0 ≤ kappa1 := hmu1.trans hmu_le
  obtain ⟨hlr_pos, _, hlr_lt, _, _, _⟩ := lambdaR_spec hδ hpStar htheta0 hmu1 hmu_le
  have hstep1 : quarticQ δ pStar theta0 mu1 kappa0 lq ≤ cubicR δ pStar theta0 kappa1 lr := by
    have hq_min := quarticQ_min_on_nonneg hδ hpStar htheta0 hmu1 hkappa0 hlr_pos.le
    have hcomp := mu1_add_kappaZero_mul_le_kappaOne hA hApos hlam0 hlr_lt.le hint0
    have hquad_le : 1 + mu1 * lr + kappa0 * lr ^ 2 ≤ 1 + kappa1 * lr := by
      have hmul := mul_le_mul_of_nonneg_left hcomp hlr_pos.le
      linarith
    have hq_le_r : quarticQ δ pStar theta0 mu1 kappa0 lr ≤ cubicR δ pStar theta0 kappa1 lr := by
      rw [quarticQ_eq_factored, cubicR_def]
      have hfac_nonneg : 0 ≤ pStar * (lr + theta0 * lr ^ 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hquad_le hfac_nonneg
      linarith [show -(pStar + δ) * lr + pStar * (lr + theta0 * lr ^ 2) * (1 + kappa1 * lr) =
        -δ * lr + pStar * ((theta0 + kappa1) * lr ^ 2 + theta0 * kappa1 * lr ^ 3) by ring]
    exact hq_min.trans hq_le_r
  have hb_pos : 0 < pStar * (theta0 + kappa1) := mul_pos hpStar (by linarith)
  have hrad_ge : pStar * (theta0 + kappa1) ≤ rad := by
    calc
      pStar * (theta0 + kappa1) = Real.sqrt ((pStar * (theta0 + kappa1)) ^ 2) :=
        (Real.sqrt_sq hb_pos.le).symm
      _ ≤ rad := Real.sqrt_le_sqrt
        (by linarith [show 0 ≤ 3 * theta0 * kappa1 * pStar * δ by positivity])
  have hrad_pos : 0 < rad := hb_pos.trans_le hrad_ge
  have hstep2 : cubicR δ pStar theta0 kappa1 lr ≤
      -(δ ^ 2 / (2 * (rad + pStar * (theta0 + kappa1)))) := by
    rcases hk1.eq_or_lt with hk1_zero | hk1_pos
    · have hk1_z : kappa1 = 0 := hk1_zero.symm
      have hlr0 : lr = δ / (2 * (pStar * theta0)) := by
        dsimp only [lr]
        rw [hk1_z, lambdaR_def]
        simp only [add_zero, mul_zero, zero_mul, Real.sqrt_sq (mul_pos hpStar hth_pos).le]
        ring
      have hr0 : cubicR δ pStar theta0 kappa1 lr = -(δ ^ 2 / (4 * (pStar * theta0))) := by
        dsimp only [cubicR]
        rw [hlr0, hk1_z]
        simp only [add_zero, mul_zero, zero_mul]
        have hne : pStar * theta0 ≠ 0 := (mul_pos hpStar hth_pos).ne'
        field_simp [hne]
        ring
      have hrad0 : rad = pStar * theta0 := by
        dsimp only [rad]
        rw [hk1_z]
        simp only [add_zero, mul_zero, zero_mul, Real.sqrt_sq (mul_pos hpStar hth_pos).le]
      rw [hr0, hrad0, hk1_z]
      simp only [add_zero]
      ring_nf
      exact le_rfl
    · have ha_pos : 0 < pStar * theta0 * kappa1 := by positivity
      have h := (homogeneousCubic_min_val_bounds ha_pos hb_pos hδ).2
      rw [cubicR_eq_homogeneousCubic]
      dsimp only [lr]
      rw [lambdaR_eq_homogeneousCubicMin hδ hpStar hth_pos hk1_pos]
      have hrad_eq : Real.sqrt ((pStar * (theta0 + kappa1)) ^ 2 +
          3 * (pStar * theta0 * kappa1) * δ) = rad := by
        dsimp only [rad]; congr 1; ring
      rwa [hrad_eq] at h
  have hstep3 : -(δ ^ 2 / (2 * (rad + pStar * (theta0 + kappa1)))) ≤ -(δ ^ 2 / (4 * rad)) := by
    refine neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) ?_)
    linarith
  have hstep4 : -(δ ^ 2 / (4 * rad)) ≤
      -(δ ^ 2 / (4 * pStar * (theta0 + kappa1) * Real.sqrt (1 + 3 * δ / (4 * pStar)))) := by
    refine neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) ?_)
    have hamgm : 4 * (theta0 * kappa1) ≤ (theta0 + kappa1) ^ 2 := by
      nlinarith [sq_nonneg (theta0 - kappa1)]
    have hinner : (pStar * (theta0 + kappa1)) ^ 2 + 3 * theta0 * kappa1 * pStar * δ ≤
        (pStar * (theta0 + kappa1)) ^ 2 * (1 + 3 * δ / (4 * pStar)) := by
      have hid : (pStar * (theta0 + kappa1)) ^ 2 * (1 + 3 * δ / (4 * pStar)) =
          (pStar * (theta0 + kappa1)) ^ 2 + 3 * pStar * δ * ((theta0 + kappa1) ^ 2 / 4) := by
        field_simp [hpStar.ne']
      rw [hid]
      have hmul : 3 * theta0 * kappa1 * pStar * δ ≤
          3 * pStar * δ * ((theta0 + kappa1) ^ 2 / 4) := by
        have hpos : 0 ≤ 3 * pStar * δ := by positivity
        nlinarith
      linarith
    have hsqrt : rad ≤ pStar * (theta0 + kappa1) * Real.sqrt (1 + 3 * δ / (4 * pStar)) := by
      calc
        rad ≤ Real.sqrt ((pStar * (theta0 + kappa1)) ^ 2 * (1 + 3 * δ / (4 * pStar))) :=
          Real.sqrt_le_sqrt hinner
        _ = Real.sqrt ((pStar * (theta0 + kappa1)) ^ 2) *
              Real.sqrt (1 + 3 * δ / (4 * pStar)) :=
          Real.sqrt_mul (sq_nonneg _) _
        _ = pStar * (theta0 + kappa1) * Real.sqrt (1 + 3 * δ / (4 * pStar)) := by
          rw [Real.sqrt_sq hb_pos.le]
    nlinarith
  exact ⟨hstep1, hstep2, hstep3, hstep4⟩

/-- **Theorem 2 (Eqs. (5) and (6))**: cubic comparison
and explicit algebraic upper bounds on the large deviation rate exponent in `teoQ`, with
$\tilde{\epsilon} = \epsilon - (p^* - p) > 0$. -/
theorem teoR {α : Type*} [MeasurableSpace α]
    {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hApos : 0 < P.real A)
    (q : ℕ) {ψ : ℝ} (hpsi : 0 < ψ)
    {eps : ℝ} (heps : 0 < eps - (ψ * P.real A - P.real A))
    (hint0 : Integrable (fun w ↦
      Real.exp (lambdaZero (eps - (ψ * P.real A - P.real A)) (ψ * P.real A)
        (meanResidualCluster P A q) * (residualClusterSize A q w : ℝ))) (P[|A])) :
    let p := P.real A
    let pStar := ψ * p
    let epsEff := eps - (pStar - p)
    let mu1 := meanResidualCluster P A q
    let lam0 := lambdaZero epsEff pStar mu1
    let theta0 := thetaParam lam0
    let kappa0 := kappaZero P A q lam0
    let kappa1 := kappaOne P A q lam0
    let lq := lambdaQ epsEff pStar theta0 mu1 kappa0
    let lr := lambdaR epsEff pStar theta0 kappa1
    let rad := Real.sqrt ((pStar * (theta0 + kappa1)) ^ 2 + 3 * theta0 * kappa1 * pStar * epsEff)
    quarticQ epsEff pStar theta0 mu1 kappa0 lq ≤ cubicR epsEff pStar theta0 kappa1 lr ∧
      cubicR epsEff pStar theta0 kappa1 lr ≤
        -(epsEff ^ 2 / (2 * (rad + pStar * (theta0 + kappa1)))) ∧
      -(epsEff ^ 2 / (2 * (rad + pStar * (theta0 + kappa1)))) ≤
        -(epsEff ^ 2 / (4 * rad)) ∧
      -(epsEff ^ 2 / (4 * rad)) ≤
        -(epsEff ^ 2 / (4 * pStar * (theta0 + kappa1) *
          Real.sqrt (1 + 3 * epsEff / (4 * pStar)))) :=
  teoR_bound hA hApos q hpsi heps hint0

/-- Unshifted specialization of `teoR` matching `teoQ_psi_le_one` for any $\epsilon > 0$. -/
theorem teoR_psi_le_one {α : Type*} [MeasurableSpace α]
    {P : Measure (ℕ → α)} [IsProbabilityMeasure P]
    {A : Set (ℕ → α)} (hA : MeasurableSet A) (hApos : 0 < P.real A)
    (q : ℕ) {ψ : ℝ} (hpsi : 0 < ψ)
    {eps : ℝ} (heps : 0 < eps)
    (hint0 : Integrable (fun w ↦
      Real.exp (lambdaZero eps (ψ * P.real A)
        (meanResidualCluster P A q) * (residualClusterSize A q w : ℝ))) (P[|A])) :
    let pStar := ψ * P.real A
    let mu1 := meanResidualCluster P A q
    let lam0 := lambdaZero eps pStar mu1
    let theta0 := thetaParam lam0
    let kappa0 := kappaZero P A q lam0
    let kappa1 := kappaOne P A q lam0
    let lq := lambdaQ eps pStar theta0 mu1 kappa0
    let lr := lambdaR eps pStar theta0 kappa1
    let rad := Real.sqrt ((pStar * (theta0 + kappa1)) ^ 2 + 3 * theta0 * kappa1 * pStar * eps)
    quarticQ eps pStar theta0 mu1 kappa0 lq ≤ cubicR eps pStar theta0 kappa1 lr ∧
      cubicR eps pStar theta0 kappa1 lr ≤
        -(eps ^ 2 / (2 * (rad + pStar * (theta0 + kappa1)))) ∧
      -(eps ^ 2 / (2 * (rad + pStar * (theta0 + kappa1)))) ≤
        -(eps ^ 2 / (4 * rad)) ∧
      -(eps ^ 2 / (4 * rad)) ≤
        -(eps ^ 2 / (4 * pStar * (theta0 + kappa1) *
          Real.sqrt (1 + 3 * eps / (4 * pStar)))) :=
  teoR_bound hA hApos q hpsi heps hint0

end Papers.arxiv_2512_10085
