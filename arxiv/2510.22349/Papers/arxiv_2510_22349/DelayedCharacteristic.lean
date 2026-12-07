module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, Le Xuan Dong, Vu Trong
   Luong, Nguyen Duong Toan, "Traveling waves in nonclassical diffusion equations",
   arXiv:2510.22349, https://arxiv.org/abs/2510.22349. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22349.Preliminaries

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 4: Delayed Characteristic Equation and Root Persistence

This module formalizes the characteristic quasipolynomial root analysis from Section 4
(*Applications*) of Barker, Dong, Luong, and Toan, "Traveling waves in nonclassical diffusion
equations" (`arXiv:2510.22349`, lines 1771–1824):

1. **Characteristic functions**: the non-delayed cubic polynomial
   $\Delta_0(\lambda) = c\lambda^3 + D\lambda^2 - c\lambda + 1$ (`charPolyZeroReal`,
   `charPolyZero`) and the delayed characteristic quasipolynomial
   $\Delta_r(\lambda) = c\lambda^3 + D\lambda^2 - c\lambda + e^{-\lambda r}$
   (`charDelayReal`, `charDelay`).
2. **Non-delayed root structure**: under $c > 0$, $D > 0$, and existence of a positive argument
   with $\Delta_0(\lambda_*) < 0$ (equivalently $\Delta_0((-D + \sqrt{D^2 + 3c^2})/(3c)) < 0$,
   via `charPolyZero_has_neg_at_min_iff`), `charPolyZero_root_structure` establishes existence and
   uniqueness of three real roots $\lambda_{\mathrm{neg}} < 0 < \lambda_1 < \lambda_2$, the
   cubic factorization $\Delta_0(\lambda) = c(\lambda - \lambda_{\mathrm{neg}})(\lambda - \lambda_1)
   (\lambda - \lambda_2)$, and strict negativity $\Delta_0(\lambda_1 + \varepsilon) < 0$ for
   $0 < \varepsilon < \lambda_2 - \lambda_1$.
3. **Persistence of roots under small delay**: for $r \ge 0$, $\Delta_r$ is strictly convex on
   $[0, \infty)$ (`strictConvexOn_charDelayReal`) since
   $\Delta_r''(\eta) = 6c\eta + 2D + r^2 e^{-\eta r} \ge 2D > 0$, so it possesses at most two
   nonnegative real roots. By comparison with $\Delta_0$ and the intermediate value theorem, two
   positive roots $0 < \eta_1(r) < \eta_2(r)$ persist for all $r \ge 0$ (`delayRootPos₁`,
   `delayRootPos₂`), a negative root $\eta_{\mathrm{neg}}(r) < 0$ persists for small $r \ge 0$
   (`delayRootNeg`), and all three converge to $\lambda_{\mathrm{neg}}, \lambda_1, \lambda_2$ as
   $r \to 0^+$ (`charDelay_root_persistence`).
4. **Continuity sign between positive roots**: for $\varepsilon > 0$ with
   $\lambda_1 + \varepsilon < \lambda_2$, there exists $r_0 > 0$ such that for all
   $r \in [0, r_0]$, $\eta_1(r) + \varepsilon < \eta_2(r)$ and
   $\Delta_r(\eta_1(r) + \varepsilon) < 0$ (`charDelay_neg_between_roots`).

## Main declarations

* `Papers.arxiv_2510_22349.charPolyZeroReal`, `Papers.arxiv_2510_22349.charPolyZero`,
  `Papers.arxiv_2510_22349.charDelayReal`, `Papers.arxiv_2510_22349.charDelay`,
  `Papers.arxiv_2510_22349.charDelayReal_zero`.
* `Papers.arxiv_2510_22349.nonDelayRootNeg`, `Papers.arxiv_2510_22349.nonDelayRootPos₁`,
  `Papers.arxiv_2510_22349.nonDelayRootPos₂`,
  `Papers.arxiv_2510_22349.charPolyZero_has_neg_at_min_iff`,
  `Papers.arxiv_2510_22349.charPolyZero_exists_two_pos_roots_iff`,
  `Papers.arxiv_2510_22349.charPolyZero_witness_c4_D1`,
  `Papers.arxiv_2510_22349.charPolyZero_root_structure`.
* `Papers.arxiv_2510_22349.delayRootNeg`, `Papers.arxiv_2510_22349.delayRootPos₁`,
  `Papers.arxiv_2510_22349.delayRootPos₂`,
  `Papers.arxiv_2510_22349.strictConvexOn_charDelayReal`,
  `Papers.arxiv_2510_22349.charDelay_root_persistence`.
* `Papers.arxiv_2510_22349.charDelay_neg_between_roots`,
  `Papers.arxiv_2510_22349.charDelay_neg_between_roots_at`,
  `Papers.arxiv_2510_22349.tendsto_charDelayReal_between_roots`.

## Source correspondence

* Section 4 (*Applications*), `Traveling_waves_in_nonclassical_diffusion_equations.tex`
  (lines 1771–1824):
  * Eq. (4.3) (lines 1773–1780): `charDelay`, `charDelayReal`,
    `charPolyZero`, `charPolyZeroReal`, `charDelayReal_zero`.
  * Lemma 4.1 (lines 1782–1791): `charPolyZero_root_structure`,
    `charPolyZero_has_neg_at_min_iff`, `charPolyZero_exists_two_pos_roots_iff`,
    `charPolyZero_witness_c4_D1`.
  * Lemma 4.2 (lines 1810–1813): `delayRootNeg`, `delayRootPos₁`,
    `delayRootPos₂`, `charDelay_root_persistence`.
  * Lemma 4.3 (lines 1815–1824): `charDelay_neg_between_roots`,
    `charDelay_neg_between_roots_at`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_22349

open Filter MeasureTheory Polynomial Set TopologicalSpace
open scoped Topology

/-! ### 1. Characteristic Polynomial and Delayed Quasipolynomial -/

section CharacteristicFunctions

/-- The non-delayed characteristic cubic polynomial
$\Delta_0(\lambda) = c\lambda^3 + D\lambda^2 - c\lambda + 1$ on $\mathbb{R}$. -/
@[expose] def charPolyZeroReal (c D lam : ℝ) : ℝ :=
  c * lam ^ 3 + D * lam ^ 2 - c * lam + 1

/-- Definitional unfolding of `charPolyZeroReal`. -/
theorem charPolyZeroReal_def (c D lam : ℝ) :
    charPolyZeroReal c D lam = c * lam ^ 3 + D * lam ^ 2 - c * lam + 1 :=
  rfl

/-- Pointwise evaluation of `charPolyZeroReal`. -/
@[simp, grind =]
theorem charPolyZeroReal_apply (c D lam : ℝ) :
    charPolyZeroReal c D lam = c * lam ^ 3 + D * lam ^ 2 - c * lam + 1 :=
  rfl

/-- The non-delayed characteristic cubic polynomial
$\Delta_0(\lambda) = c\lambda^3 + D\lambda^2 - c\lambda + 1$ on $\mathbb{C}$. -/
@[expose] def charPolyZero (c D : ℝ) (lam : ℂ) : ℂ :=
  (c : ℂ) * lam ^ 3 + (D : ℂ) * lam ^ 2 - (c : ℂ) * lam + 1

/-- Definitional unfolding of `charPolyZero`. -/
theorem charPolyZero_def (c D : ℝ) (lam : ℂ) :
    charPolyZero c D lam = (c : ℂ) * lam ^ 3 + (D : ℂ) * lam ^ 2 - (c : ℂ) * lam + 1 :=
  rfl

/-- Pointwise evaluation of `charPolyZero`. -/
@[simp, grind =]
theorem charPolyZero_apply (c D : ℝ) (lam : ℂ) :
    charPolyZero c D lam = (c : ℂ) * lam ^ 3 + (D : ℂ) * lam ^ 2 - (c : ℂ) * lam + 1 :=
  rfl

/-- The delayed characteristic quasipolynomial
$\Delta_r(\lambda) = c\lambda^3 + D\lambda^2 - c\lambda + e^{-\lambda r}$ on $\mathbb{R}$. -/
@[expose] def charDelayReal (c D r lam : ℝ) : ℝ :=
  c * lam ^ 3 + D * lam ^ 2 - c * lam + Real.exp (-lam * r)

/-- Definitional unfolding of `charDelayReal`. -/
theorem charDelayReal_def (c D r lam : ℝ) :
    charDelayReal c D r lam = c * lam ^ 3 + D * lam ^ 2 - c * lam + Real.exp (-lam * r) :=
  rfl

/-- Pointwise evaluation of `charDelayReal`. -/
@[simp, grind =]
theorem charDelayReal_apply (c D r lam : ℝ) :
    charDelayReal c D r lam = c * lam ^ 3 + D * lam ^ 2 - c * lam + Real.exp (-lam * r) :=
  rfl

/-- The delayed characteristic quasipolynomial
$\Delta_r(\lambda) = c\lambda^3 + D\lambda^2 - c\lambda + e^{-\lambda r}$ on $\mathbb{C}$. -/
@[expose] def charDelay (c D r : ℝ) (lam : ℂ) : ℂ :=
  (c : ℂ) * lam ^ 3 + (D : ℂ) * lam ^ 2 - (c : ℂ) * lam + Complex.exp (-lam * (r : ℂ))

/-- Definitional unfolding of `charDelay`. -/
theorem charDelay_def (c D r : ℝ) (lam : ℂ) :
    charDelay c D r lam =
      (c : ℂ) * lam ^ 3 + (D : ℂ) * lam ^ 2 - (c : ℂ) * lam + Complex.exp (-lam * (r : ℂ)) :=
  rfl

/-- Pointwise evaluation of `charDelay`. -/
@[simp, grind =]
theorem charDelay_apply (c D r : ℝ) (lam : ℂ) :
    charDelay c D r lam =
      (c : ℂ) * lam ^ 3 + (D : ℂ) * lam ^ 2 - (c : ℂ) * lam + Complex.exp (-lam * (r : ℂ)) :=
  rfl

/-- At zero delay $r = 0$, the delayed characteristic function `charDelayReal` reduces to the
non-delayed cubic polynomial `charPolyZeroReal`. -/
theorem charDelayReal_zero (c D lam : ℝ) :
    charDelayReal c D 0 lam = charPolyZeroReal c D lam := by
  simp [charDelayReal, charPolyZeroReal]

/-- At zero delay $r = 0$, the complex delayed characteristic function `charDelay` reduces to
`charPolyZero`. -/
theorem charDelay_zero (c D : ℝ) (lam : ℂ) :
    charDelay c D 0 lam = charPolyZero c D lam := by
  simp [charDelay, charPolyZero]

/-- Restriction of `charPolyZero` to the real axis coincides with `charPolyZeroReal`. -/
theorem charPolyZero_ofReal (c D lam : ℝ) :
    charPolyZero c D (lam : ℂ) = (charPolyZeroReal c D lam : ℂ) := by
  simp [charPolyZero, charPolyZeroReal]

/-- Restriction of `charDelay` to the real axis coincides with `charDelayReal`. -/
theorem charDelay_ofReal (c D r lam : ℝ) :
    charDelay c D r (lam : ℂ) = (charDelayReal c D r lam : ℂ) := by
  push_cast [charDelay, charDelayReal]
  rfl

/-- Continuity of `charPolyZeroReal c D` on `ℝ`. -/
theorem continuous_charPolyZeroReal (c D : ℝ) : Continuous (charPolyZeroReal c D) := by
  unfold charPolyZeroReal
  fun_prop

/-- Continuity of `charDelayReal c D r` in the spectral variable on `ℝ`. -/
theorem continuous_charDelayReal (c D r : ℝ) : Continuous (charDelayReal c D r) := by
  unfold charDelayReal
  fun_prop

/-- Continuity of `charDelayReal c D · lam` in the delay parameter `r`. -/
theorem continuous_charDelayReal_param (c D lam : ℝ) :
    Continuous (fun r ↦ charDelayReal c D r lam) := by
  unfold charDelayReal
  fun_prop

end CharacteristicFunctions

/-! ### 2. Non-Delayed Characteristic Root Structure -/

section NonDelayRoots

/-- The negative real root of the non-delayed characteristic polynomial
$\Delta_0(\lambda) = c\lambda^3 + D\lambda^2 - c\lambda + 1$. -/
noncomputable def nonDelayRootNeg (c D : ℝ) : ℝ :=
  sSup {x : ℝ | x < 0 ∧ charPolyZeroReal c D x = 0}

/-- The smaller positive real root of the non-delayed characteristic polynomial
$\Delta_0(\lambda) = c\lambda^3 + D\lambda^2 - c\lambda + 1$. -/
noncomputable def nonDelayRootPos₁ (c D : ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ charPolyZeroReal c D x = 0}

/-- The larger positive real root of the non-delayed characteristic polynomial
$\Delta_0(\lambda) = c\lambda^3 + D\lambda^2 - c\lambda + 1$. -/
noncomputable def nonDelayRootPos₂ (c D : ℝ) : ℝ :=
  sSup {x : ℝ | 0 < x ∧ charPolyZeroReal c D x = 0}

/-- Definitional unfolding of `nonDelayRootNeg`. -/
theorem nonDelayRootNeg_def (c D : ℝ) :
    nonDelayRootNeg c D = sSup {x : ℝ | x < 0 ∧ charPolyZeroReal c D x = 0} := by
  rfl

/-- Definitional unfolding of `nonDelayRootPos₁`. -/
theorem nonDelayRootPos₁_def (c D : ℝ) :
    nonDelayRootPos₁ c D = sInf {x : ℝ | 0 < x ∧ charPolyZeroReal c D x = 0} := by
  rfl

/-- Definitional unfolding of `nonDelayRootPos₂`. -/
theorem nonDelayRootPos₂_def (c D : ℝ) :
    nonDelayRootPos₂ c D = sSup {x : ℝ | 0 < x ∧ charPolyZeroReal c D x = 0} := by
  rfl

/-- Equivalence between existence of a positive point where `charPolyZeroReal c D` is negative
and negativity at the positive critical point
$\lambda_* = \frac{-D + \sqrt{D^2 + 3c^2}}{3c}$. -/
theorem charPolyZero_has_neg_at_min_iff {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    (∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) ↔
      charPolyZeroReal c D ((-D + Real.sqrt (D ^ 2 + 3 * c ^ 2)) / (3 * c)) < 0 := by
  let s : ℝ := Real.sqrt (D ^ 2 + 3 * c ^ 2)
  let μ : ℝ := (-D + s) / (3 * c)
  have hsq_nonneg : 0 ≤ D ^ 2 + 3 * c ^ 2 := by positivity
  have hs_sq : s ^ 2 = D ^ 2 + 3 * c ^ 2 := Real.sq_sqrt hsq_nonneg
  have hs_gt : D < s := by
    rw [← Real.sqrt_sq hD.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hμ_pos : 0 < μ := div_pos (by linarith) (by positivity)
  constructor
  · rintro ⟨lam_star, hlam, hneg⟩
    have hcrit : 3 * c * μ ^ 2 + 2 * D * μ - c = 0 := by
      have hc0 : 3 * c ≠ 0 := by positivity
      calc
        3 * c * μ ^ 2 + 2 * D * μ - c
          = (s ^ 2 - (D ^ 2 + 3 * c ^ 2)) / (3 * c) := by
              simp only [μ]
              field_simp
              ring
        _ = 0 := by rw [hs_sq]; ring
    have hdiff : charPolyZeroReal c D lam_star - charPolyZeroReal c D μ =
        (lam_star - μ) ^ 2 * (c * lam_star + 2 * c * μ + D) +
          (lam_star - μ) * (3 * c * μ ^ 2 + 2 * D * μ - c) := by
      simp only [charPolyZeroReal]
      ring
    rw [hcrit, mul_zero, add_zero] at hdiff
    have hfac1 : 0 ≤ (lam_star - μ) ^ 2 := sq_nonneg _
    have hfac2 : 0 < c * lam_star + 2 * c * μ + D := by positivity
    have hge : 0 ≤ charPolyZeroReal c D lam_star - charPolyZeroReal c D μ :=
      hdiff ▸ mul_nonneg hfac1 hfac2.le
    linarith
  · intro hneg
    exact ⟨μ, hμ_pos, hneg⟩

/-- Concrete parameter witness `(c, D) = (4, 1)` where
`charPolyZeroReal 4 1 (1 / 2) = -1 / 4 < 0`. -/
theorem charPolyZero_witness_c4_D1 :
    ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal 4 1 lam_star < 0 :=
  ⟨1 / 2, by norm_num, by simp [charPolyZeroReal]; norm_num⟩

/-- For `(c, D) = (1, 1)`, `charPolyZeroReal 1 1 lam ≥ 22 / 27 > 0` for all `0 ≤ lam`. -/
theorem charPolyZero_c1_D1_pos_on_nonneg {lam : ℝ} (hlam : 0 ≤ lam) :
    22 / 27 ≤ charPolyZeroReal 1 1 lam := by
  have hid : charPolyZeroReal 1 1 lam = (lam - 1 / 3) ^ 2 * (lam + 5 / 3) + 22 / 27 := by
    simp only [charPolyZeroReal]
    ring
  nlinarith [sq_nonneg (lam - 1 / 3)]

private lemma cubic_factor_of_three_roots {c D x₁ x₂ x₃ : ℝ}
    (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₂₃ : x₂ ≠ x₃)
    (hr₁ : charPolyZeroReal c D x₁ = 0)
    (hr₂ : charPolyZeroReal c D x₂ = 0)
    (hr₃ : charPolyZeroReal c D x₃ = 0) (lam : ℝ) :
    charPolyZeroReal c D lam = c * (lam - x₁) * (lam - x₂) * (lam - x₃) := by
  let Q : ℝ[X] :=
    C (D + c * (x₁ + x₂ + x₃)) * X ^ 2 -
      C (c + c * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃)) * X +
      C (1 + c * x₁ * x₂ * x₃)
  have hdeg : Q.natDegree ≤ 2 := by
    dsimp only [Q]
    compute_degree!
  have heval_eq : ∀ z : ℝ, Q.eval z =
      charPolyZeroReal c D z - c * (z - x₁) * (z - x₂) * (z - x₃) := by
    intro z
    simp only [Q, charPolyZeroReal, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    ring
  have heval1 : Q.eval x₁ = 0 := by rw [heval_eq, hr₁]; ring
  have heval2 : Q.eval x₂ = 0 := by rw [heval_eq, hr₂]; ring
  have heval3 : Q.eval x₃ = 0 := by rw [heval_eq, hr₃]; ring
  have hQzero : Q = 0 := by
    by_contra hne
    have hsub : ({x₁, x₂, x₃} : Finset ℝ) ⊆ Q.roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hne]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard : ({x₁, x₂, x₃} : Finset ℝ).card ≤ Q.natDegree :=
      (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le Q.roots).trans Q.card_roots')
    have hcard3 : ({x₁, x₂, x₃} : Finset ℝ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hx₂₃]
      simp [hx₁₂, hx₁₃]
    omega
  have hlam0 : Q.eval lam = 0 := by rw [hQzero, eval_zero]
  linarith [heval_eq lam]

/-- **Root structure of the non-delayed characteristic cubic**: under $c > 0$, $D > 0$, and
existence of a positive argument where `charPolyZeroReal c D` is negative, `charPolyZeroReal c D`
has unique real roots $\lambda_{\mathrm{neg}} < 0 < \lambda_1 < \lambda_2$, factors as
$\Delta_0(\lambda) = c(\lambda - \lambda_{\mathrm{neg}})(\lambda - \lambda_1)(\lambda - \lambda_2)$,
and satisfies $\Delta_0(\lambda_1 + \varepsilon) < 0$ whenever $0 < \varepsilon$ and
$\lambda_1 + \varepsilon < \lambda_2$. -/
theorem charPolyZero_root_structure {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    ∃ lam_neg lam₁ lam₂ : ℝ,
      (lam_neg < 0 ∧ 0 < lam₁ ∧ lam₁ < lam₂) ∧
        (∀ lam : ℝ, charPolyZeroReal c D lam = 0 ↔ lam = lam_neg ∨ lam = lam₁ ∨ lam = lam₂) ∧
        (∀ lam : ℝ, charPolyZeroReal c D lam = c * (lam - lam_neg) * (lam - lam₁) * (lam - lam₂)) ∧
        (∀ ε : ℝ, 0 < ε → lam₁ + ε < lam₂ → charPolyZeroReal c D (lam₁ + ε) < 0) ∧
        (∀ lam_neg' lam₁' lam₂' : ℝ,
          lam_neg' < 0 → 0 < lam₁' → lam₁' < lam₂' →
          charPolyZeroReal c D lam_neg' = 0 →
          charPolyZeroReal c D lam₁' = 0 →
          charPolyZeroReal c D lam₂' = 0 →
          lam_neg' = lam_neg ∧ lam₁' = lam₁ ∧ lam₂' = lam₂) := by
  obtain ⟨lam_star, hstar_pos, hstar_neg⟩ := hneg
  have h0_pos : 0 < charPolyZeroReal c D 0 := by simp [charPolyZeroReal]
  obtain ⟨lam₁, hlam₁_mem, hlam₁_root⟩ :=
    intermediate_value_Ioo' hstar_pos.le (continuous_charPolyZeroReal c D).continuousOn
      ⟨hstar_neg, h0_pos⟩
  obtain ⟨M, hM_gt, hM_pos⟩ : ∃ M : ℝ, lam_star < M ∧ 0 < charPolyZeroReal c D M := by
    let M : ℝ := max (lam_star + 1) 2
    have hM_star : lam_star + 1 ≤ M := le_max_left _ _
    have hM2 : 2 ≤ M := le_max_right _ _
    have hM_gt : lam_star < M := by linarith
    have hMsq : 4 ≤ M ^ 2 := by nlinarith
    have hcub : 3 * c ≤ c * M ^ 2 - c := by nlinarith
    have hpos1 : 0 < M * (c * M ^ 2 - c) := mul_pos (by linarith) (by linarith)
    have hpos2 : 0 ≤ D * M ^ 2 := by positivity
    have hid : charPolyZeroReal c D M = M * (c * M ^ 2 - c) + D * M ^ 2 + 1 := by
      simp only [charPolyZeroReal]
      ring
    exact ⟨M, hM_gt, by linarith⟩
  obtain ⟨lam₂, hlam₂_mem, hlam₂_root⟩ :=
    intermediate_value_Ioo hM_gt.le (continuous_charPolyZeroReal c D).continuousOn
      ⟨hstar_neg, hM_pos⟩
  obtain ⟨L, hL_lt, hL_neg⟩ : ∃ L : ℝ, L < 0 ∧ charPolyZeroReal c D L < 0 := by
    let L : ℝ := -(2 + 2 * D / c + 1 / c)
    have hpos : 0 < 2 + 2 * D / c + 1 / c := by positivity
    have hL_neg_val : L < 0 := neg_neg_of_pos hpos
    have hcL_eq : c * L = -(2 * c + 2 * D + 1) := by
      simp only [L]
      field_simp
    have hL2_ge : (2 : ℝ) ≤ -L := by
      have h1 : 0 ≤ 2 * D / c := by positivity
      have h2 : 0 ≤ 1 / c := by positivity
      simp only [L]
      linarith
    have hL_sq : 4 ≤ L ^ 2 := by nlinarith
    have hcL_plus_D : c * L + D = -(2 * c + D + 1) := by linarith
    have hcL_plus_D_neg : c * L + D ≤ 0 := by linarith
    have hprod_le : L ^ 2 * (c * L + D) ≤ 4 * (c * L + D) :=
      mul_le_mul_of_nonpos_right hL_sq hcL_plus_D_neg
    have hid : charPolyZeroReal c D L = L ^ 2 * (c * L + D) - c * L + 1 := by
      simp only [charPolyZeroReal]
      ring
    exact ⟨L, hL_neg_val, by linarith⟩
  obtain ⟨lam_neg, hlam_neg_mem, hlam_neg_root⟩ :=
    intermediate_value_Ioo hL_lt.le (continuous_charPolyZeroReal c D).continuousOn
      ⟨hL_neg, h0_pos⟩
  have hord : lam_neg < 0 ∧ 0 < lam₁ ∧ lam₁ < lam₂ :=
    ⟨hlam_neg_mem.2, hlam₁_mem.1, hlam₁_mem.2.trans hlam₂_mem.1⟩
  have hfac : ∀ lam : ℝ,
      charPolyZeroReal c D lam = c * (lam - lam_neg) * (lam - lam₁) * (lam - lam₂) :=
    cubic_factor_of_three_roots (by linarith) (by linarith) (by linarith)
      hlam_neg_root hlam₁_root hlam₂_root
  have hiff : ∀ lam : ℝ,
      charPolyZeroReal c D lam = 0 ↔ lam = lam_neg ∨ lam = lam₁ ∨ lam = lam₂ := by
    intro lam
    rw [hfac lam]
    simp only [mul_eq_zero, sub_eq_zero, hc.ne', false_or, or_assoc]
  have hbetween : ∀ ε : ℝ, 0 < ε → lam₁ + ε < lam₂ → charPolyZeroReal c D (lam₁ + ε) < 0 := by
    intro ε hε hlt
    rw [hfac (lam₁ + ε)]
    have h1 : 0 < c * (lam₁ + ε - lam_neg) := mul_pos hc (by linarith)
    have h2 : 0 < c * (lam₁ + ε - lam_neg) * (lam₁ + ε - lam₁) := mul_pos h1 (by linarith)
    exact mul_neg_of_pos_of_neg h2 (by linarith)
  have huniq : ∀ lam_neg' lam₁' lam₂' : ℝ,
      lam_neg' < 0 → 0 < lam₁' → lam₁' < lam₂' →
      charPolyZeroReal c D lam_neg' = 0 →
      charPolyZeroReal c D lam₁' = 0 →
      charPolyZeroReal c D lam₂' = 0 →
      lam_neg' = lam_neg ∧ lam₁' = lam₁ ∧ lam₂' = lam₂ := by
    intro ln' l1' l2' hln' hl1' hl12' hrln' hrl1' hrl2'
    rcases (hiff ln').mp hrln' with rfl | rfl | rfl <;>
    rcases (hiff l1').mp hrl1' with rfl | rfl | rfl <;>
    rcases (hiff l2').mp hrl2' with rfl | rfl | rfl <;>
    first | exact ⟨rfl, rfl, rfl⟩ | linarith
  exact ⟨lam_neg, lam₁, lam₂, hord, hiff, hfac, hbetween, huniq⟩

/-- **Equivalence with the two-positive-roots criterion** (Lemma 4.1 / Corollary 4.7): for
$c > 0$ and $D > 0$, $\Delta_0$ has two distinct positive real roots $0 < \lambda_1 < \lambda_2$
if and only if there exists $\lambda_* > 0$ with $\Delta_0(\lambda_*) < 0$. -/
theorem charPolyZero_exists_two_pos_roots_iff {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    (∃ lam₁ lam₂ : ℝ, 0 < lam₁ ∧ lam₁ < lam₂ ∧
      charPolyZeroReal c D lam₁ = 0 ∧ charPolyZeroReal c D lam₂ = 0) ↔
      ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0 := by
  constructor
  · rintro ⟨lam₁, lam₂, h1, h12, hr1, hr2⟩
    refine ⟨(lam₁ + lam₂) / 2, by linarith, ?_⟩
    have hid : 2 * charPolyZeroReal c D ((lam₁ + lam₂) / 2) -
        (charPolyZeroReal c D lam₁ + charPolyZeroReal c D lam₂) =
        -((3 * c * (lam₁ + lam₂) + 2 * D) / 4) * (lam₂ - lam₁) ^ 2 := by
      simp only [charPolyZeroReal_apply]
      ring
    have hpos : 0 < (3 * c * (lam₁ + lam₂) + 2 * D) / 4 * (lam₂ - lam₁) ^ 2 :=
      mul_pos (by nlinarith) (sq_pos_of_pos (by linarith))
    linarith
  · intro hneg
    obtain ⟨_, lam₁, lam₂, ⟨_, h1, h12⟩, hiff, _, _, _⟩ := charPolyZero_root_structure hc hD hneg
    exact ⟨lam₁, lam₂, h1, h12, (hiff lam₁).mpr (Or.inr (Or.inl rfl)),
      (hiff lam₂).mpr (Or.inr (Or.inr rfl))⟩

/-- Ordering of the canonical non-delayed roots `nonDelayRootNeg c D < 0 < nonDelayRootPos₁ c D <
nonDelayRootPos₂ c D`. -/
theorem nonDelayRoots_ordered {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    nonDelayRootNeg c D < 0 ∧ 0 < nonDelayRootPos₁ c D ∧
      nonDelayRootPos₁ c D < nonDelayRootPos₂ c D := by
  obtain ⟨ln, l1, l2, hord, hiff, _, _, _⟩ := charPolyZero_root_structure hc hD hneg
  have hsetNeg : {x : ℝ | x < 0 ∧ charPolyZeroReal c D x = 0} = {ln} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hiff x]
    constructor
    · rintro ⟨_, rfl | rfl | rfl⟩ <;> first | rfl | linarith
    · rintro rfl; exact ⟨hord.1, Or.inl rfl⟩
  have hsetPos : {x : ℝ | 0 < x ∧ charPolyZeroReal c D x = 0} = {l1, l2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hiff x]
    constructor
    · rintro ⟨_, rfl | rfl | rfl⟩ <;> first | exact Or.inl rfl | exact Or.inr rfl | linarith
    · rintro (rfl | rfl)
      · exact ⟨hord.2.1, Or.inr (Or.inl rfl)⟩
      · exact ⟨hord.2.1.trans hord.2.2, Or.inr (Or.inr rfl)⟩
  have hln_eq : nonDelayRootNeg c D = ln := by
    rw [nonDelayRootNeg_def, hsetNeg, csSup_singleton]
  have hl1_eq : nonDelayRootPos₁ c D = l1 := by
    rw [nonDelayRootPos₁_def, hsetPos, csInf_pair, min_eq_left hord.2.2.le]
  have hl2_eq : nonDelayRootPos₂ c D = l2 := by
    rw [nonDelayRootPos₂_def, hsetPos, csSup_pair, max_eq_right hord.2.2.le]
  rw [hln_eq, hl1_eq, hl2_eq]
  exact hord

/-- Root characterization of `charPolyZeroReal c D` in terms of the canonical roots
`nonDelayRootNeg c D`, `nonDelayRootPos₁ c D`, and `nonDelayRootPos₂ c D`. -/
theorem charPolyZeroReal_eq_zero_iff {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) (lam : ℝ) :
    charPolyZeroReal c D lam = 0 ↔
      lam = nonDelayRootNeg c D ∨ lam = nonDelayRootPos₁ c D ∨ lam = nonDelayRootPos₂ c D := by
  obtain ⟨ln, l1, l2, hord, hiff, _, _, _⟩ := charPolyZero_root_structure hc hD hneg
  have hsetNeg : {x : ℝ | x < 0 ∧ charPolyZeroReal c D x = 0} = {ln} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hiff x]
    constructor
    · rintro ⟨_, rfl | rfl | rfl⟩ <;> first | rfl | linarith
    · rintro rfl; exact ⟨hord.1, Or.inl rfl⟩
  have hsetPos : {x : ℝ | 0 < x ∧ charPolyZeroReal c D x = 0} = {l1, l2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hiff x]
    constructor
    · rintro ⟨_, rfl | rfl | rfl⟩ <;> first | exact Or.inl rfl | exact Or.inr rfl | linarith
    · rintro (rfl | rfl)
      · exact ⟨hord.2.1, Or.inr (Or.inl rfl)⟩
      · exact ⟨hord.2.1.trans hord.2.2, Or.inr (Or.inr rfl)⟩
  have hln_eq : nonDelayRootNeg c D = ln := by
    rw [nonDelayRootNeg_def, hsetNeg, csSup_singleton]
  have hl1_eq : nonDelayRootPos₁ c D = l1 := by
    rw [nonDelayRootPos₁_def, hsetPos, csInf_pair, min_eq_left hord.2.2.le]
  have hl2_eq : nonDelayRootPos₂ c D = l2 := by
    rw [nonDelayRootPos₂_def, hsetPos, csSup_pair, max_eq_right hord.2.2.le]
  rw [hln_eq, hl1_eq, hl2_eq]
  exact hiff lam

/-- Positivity of the smaller positive non-delayed root `nonDelayRootPos₁ c D`. -/
theorem nonDelayRootPos₁_pos {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    0 < nonDelayRootPos₁ c D :=
  (nonDelayRoots_ordered hc hD hneg).2.1

/-- Strict ordering `nonDelayRootPos₁ c D < nonDelayRootPos₂ c D`. -/
theorem nonDelayRootPos₁_lt_pos₂ {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    nonDelayRootPos₁ c D < nonDelayRootPos₂ c D :=
  (nonDelayRoots_ordered hc hD hneg).2.2

/-- The canonical root `nonDelayRootPos₁ c D` satisfies
`charPolyZeroReal c D (nonDelayRootPos₁ c D) = 0`. -/
theorem charPolyZeroReal_nonDelayRootPos₁ {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    charPolyZeroReal c D (nonDelayRootPos₁ c D) = 0 :=
  (charPolyZeroReal_eq_zero_iff hc hD hneg _).mpr (Or.inr (Or.inl rfl))

/-- The canonical root `nonDelayRootPos₂ c D` satisfies
`charPolyZeroReal c D (nonDelayRootPos₂ c D) = 0`. -/
theorem charPolyZeroReal_nonDelayRootPos₂ {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    charPolyZeroReal c D (nonDelayRootPos₂ c D) = 0 :=
  (charPolyZeroReal_eq_zero_iff hc hD hneg _).mpr (Or.inr (Or.inr rfl))

/-- Cubic factorization of `charPolyZeroReal c D` over its three canonical real roots. -/
theorem charPolyZeroReal_eq_factor {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) (lam : ℝ) :
    charPolyZeroReal c D lam =
      c * (lam - nonDelayRootNeg c D) * (lam - nonDelayRootPos₁ c D) *
        (lam - nonDelayRootPos₂ c D) := by
  have hord := nonDelayRoots_ordered hc hD hneg
  have hiff := charPolyZeroReal_eq_zero_iff hc hD hneg
  exact cubic_factor_of_three_roots (by linarith) (by linarith) (by linarith)
    ((hiff (nonDelayRootNeg c D)).mpr (Or.inl rfl))
    ((hiff (nonDelayRootPos₁ c D)).mpr (Or.inr (Or.inl rfl)))
    ((hiff (nonDelayRootPos₂ c D)).mpr (Or.inr (Or.inr rfl)))
    lam

/-- Between the two positive non-delayed roots `nonDelayRootPos₁ c D` and `nonDelayRootPos₂ c D`,
`charPolyZeroReal c D` is strictly negative. -/
theorem charPolyZeroReal_neg_between_roots {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0)
    {lam : ℝ} (h1 : nonDelayRootPos₁ c D < lam) (h2 : lam < nonDelayRootPos₂ c D) :
    charPolyZeroReal c D lam < 0 := by
  have hord := nonDelayRoots_ordered hc hD hneg
  rw [charPolyZeroReal_eq_factor hc hD hneg lam]
  have hp1 : 0 < c * (lam - nonDelayRootNeg c D) := mul_pos hc (by linarith)
  have hp2 : 0 < c * (lam - nonDelayRootNeg c D) * (lam - nonDelayRootPos₁ c D) :=
    mul_pos hp1 (by linarith)
  exact mul_neg_of_pos_of_neg hp2 (by linarith)

end NonDelayRoots

/-! ### 3. Persistence and Convergence of Roots Under Small Delay -/

section DelayRootPersistence

/-- The negative real root $\eta_{\mathrm{neg}}(r)$ of the delayed characteristic equation
$\Delta_r(\eta) = 0$ selected as the supremum of negative roots. -/
noncomputable def delayRootNeg (c D r : ℝ) : ℝ :=
  sSup {x : ℝ | x < 0 ∧ charDelayReal c D r x = 0}

/-- The smaller positive real root $\eta_1(r)$ of the delayed characteristic equation
$\Delta_r(\eta) = 0$. -/
noncomputable def delayRootPos₁ (c D r : ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ charDelayReal c D r x = 0}

/-- The larger positive real root $\eta_2(r)$ of the delayed characteristic equation
$\Delta_r(\eta) = 0$. -/
noncomputable def delayRootPos₂ (c D r : ℝ) : ℝ :=
  sSup {x : ℝ | 0 < x ∧ charDelayReal c D r x = 0}

/-- Definitional unfolding of `delayRootNeg`. -/
theorem delayRootNeg_def (c D r : ℝ) :
    delayRootNeg c D r = sSup {x : ℝ | x < 0 ∧ charDelayReal c D r x = 0} := by
  rfl

/-- Definitional unfolding of `delayRootPos₁`. -/
theorem delayRootPos₁_def (c D r : ℝ) :
    delayRootPos₁ c D r = sInf {x : ℝ | 0 < x ∧ charDelayReal c D r x = 0} := by
  rfl

/-- Definitional unfolding of `delayRootPos₂`. -/
theorem delayRootPos₂_def (c D r : ℝ) :
    delayRootPos₂ c D r = sSup {x : ℝ | 0 < x ∧ charDelayReal c D r x = 0} := by
  rfl

/-- At zero delay $r = 0$, `delayRootNeg` reduces to `nonDelayRootNeg`. -/
@[simp]
theorem delayRootNeg_zero (c D : ℝ) :
    delayRootNeg c D 0 = nonDelayRootNeg c D := by
  simp [delayRootNeg_def, nonDelayRootNeg_def]

/-- At zero delay $r = 0$, `delayRootPos₁` reduces to `nonDelayRootPos₁`. -/
@[simp]
theorem delayRootPos₁_zero (c D : ℝ) :
    delayRootPos₁ c D 0 = nonDelayRootPos₁ c D := by
  simp [delayRootPos₁_def, nonDelayRootPos₁_def]

/-- At zero delay $r = 0$, `delayRootPos₂` reduces to `nonDelayRootPos₂`. -/
@[simp]
theorem delayRootPos₂_zero (c D : ℝ) :
    delayRootPos₂ c D 0 = nonDelayRootPos₂ c D := by
  simp [delayRootPos₂_def, nonDelayRootPos₂_def]

/-- First derivative of `charDelayReal c D r` with respect to the spectral variable `lam`. -/
theorem hasDerivAt_charDelayReal (c D r lam : ℝ) :
    HasDerivAt (charDelayReal c D r)
      (3 * c * lam ^ 2 + 2 * D * lam - c - r * Real.exp (-lam * r)) lam := by
  unfold charDelayReal
  have h3 : HasDerivAt (fun x : ℝ ↦ c * x ^ 3) (c * (3 * lam ^ 2)) lam := by
    simpa using (hasDerivAt_pow 3 lam).const_mul c
  have h2 : HasDerivAt (fun x : ℝ ↦ D * x ^ 2) (D * (2 * lam)) lam := by
    simpa using (hasDerivAt_pow 2 lam).const_mul D
  have h1 : HasDerivAt (fun x : ℝ ↦ c * x) c lam := by
    simpa using (hasDerivAt_id lam).const_mul c
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x * r)) (Real.exp (-lam * r) * (-r)) lam := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -x * r) (-r) lam := by
      simpa using (hasDerivAt_id lam).neg.mul_const r
    exact hlin.exp
  convert ((h3.add h2).sub h1).add hexp using 1
  ring

/-- Second derivative of `charDelayReal c D r` with respect to the spectral variable `lam`,
showing $\Delta_r''(\lambda) = 6c\lambda + 2D + r^2 e^{-\lambda r}$. -/
theorem hasDerivAt_charDelayReal_deriv (c D r lam : ℝ) :
    HasDerivAt (fun x ↦ 3 * c * x ^ 2 + 2 * D * x - c - r * Real.exp (-x * r))
      (6 * c * lam + 2 * D + r ^ 2 * Real.exp (-lam * r)) lam := by
  have h2 : HasDerivAt (fun x : ℝ ↦ 3 * c * x ^ 2) (3 * c * (2 * lam)) lam := by
    simpa using (hasDerivAt_pow 2 lam).const_mul (3 * c)
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * D * x) (2 * D) lam := by
    simpa using (hasDerivAt_id lam).const_mul (2 * D)
  have h0 : HasDerivAt (fun _ : ℝ ↦ c) 0 lam := hasDerivAt_const lam c
  have hexp : HasDerivAt (fun x : ℝ ↦ r * Real.exp (-x * r))
      (r * (Real.exp (-lam * r) * (-r))) lam := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -x * r) (-r) lam := by
      simpa using (hasDerivAt_id lam).neg.mul_const r
    exact hlin.exp.const_mul r
  convert ((h2.add h1).sub h0).sub hexp using 1
  ring

/-- **Strict convexity of $\Delta_r$ on $[0, \infty)$**: for any $c > 0$, $D > 0$, and
$r \in \mathbb{R}$, $\Delta_r''(\eta) = 6c\eta + 2D + r^2 e^{-\eta r} > 0$ on $(0, \infty)$, so
`charDelayReal c D r` is strictly convex on `Set.Ici 0`. -/
theorem strictConvexOn_charDelayReal (c D r : ℝ) (hc : 0 < c) (hD : 0 < D) :
    StrictConvexOn ℝ (Set.Ici 0) (charDelayReal c D r) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) (continuous_charDelayReal c D r).continuousOn
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hderiv1 : deriv (charDelayReal c D r) =
      fun y ↦ 3 * c * y ^ 2 + 2 * D * y - c - r * Real.exp (-y * r) := by
    ext y
    exact (hasDerivAt_charDelayReal c D r y).deriv
  have hderiv2 : deriv (deriv (charDelayReal c D r)) x =
      6 * c * x + 2 * D + r ^ 2 * Real.exp (-x * r) := by
    rw [hderiv1]
    exact (hasDerivAt_charDelayReal_deriv c D r x).deriv
  change 0 < deriv (deriv (charDelayReal c D r)) x
  rw [hderiv2]
  have hx_pos : 0 < x := hx
  positivity

private lemma strictConvexOn_neg_between {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) {a b x : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hxa : a < x) (hxb : x < b) (hfa : f a ≤ 0) (hfb : f b ≤ 0) :
    f x < 0 := by
  have hab : a < b := hxa.trans hxb
  set t : ℝ := (x - a) / (b - a)
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsum : (1 - t) + t = 1 := by ring
  have hx_eq : x = (1 - t) • a + t • b := by
    simp only [smul_eq_mul, t]
    field_simp
    ring
  have hlt := hf.2 ha hb hab.ne (sub_pos.mpr ht1) ht0 hsum
  rw [← hx_eq] at hlt
  have hnonpos : (1 - t) • f a + t • f b ≤ 0 := by
    simp only [smul_eq_mul]
    nlinarith
  exact hlt.trans_le hnonpos

private lemma strictConvexOn_pos_left {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) {x a b : ℝ} (hx : x ∈ s) (hb : b ∈ s)
    (hxa : x < a) (hab : a < b) (hfa : 0 ≤ f a) (hfb : f b ≤ 0) :
    0 < f x := by
  have hxb : x < b := hxa.trans hab
  set t : ℝ := (a - x) / (b - x)
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsum : (1 - t) + t = 1 := by ring
  have ha_eq : a = (1 - t) • x + t • b := by
    simp only [smul_eq_mul, t]
    field_simp
    ring
  have hlt := hf.2 hx hb hxb.ne (sub_pos.mpr ht1) ht0 hsum
  rw [← ha_eq] at hlt
  simp only [smul_eq_mul] at hlt
  have htfb : t * f b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le hfb
  have hpos : 0 < (1 - t) * f x := by linarith
  exact pos_of_mul_pos_right hpos (sub_nonneg.mpr ht1.le)

private lemma strictConvexOn_pos_right {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) {a b x : ℝ} (ha : a ∈ s) (hx : x ∈ s)
    (hab : a < b) (hbx : b < x) (hfa : f a ≤ 0) (hfb : 0 ≤ f b) :
    0 < f x := by
  have hax : a < x := hab.trans hbx
  set t : ℝ := (b - a) / (x - a)
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsum : (1 - t) + t = 1 := by ring
  have hb_eq : b = (1 - t) • a + t • x := by
    simp only [smul_eq_mul, t]
    field_simp
    ring
  have hlt := hf.2 ha hx hax.ne (sub_pos.mpr ht1) ht0 hsum
  rw [← hb_eq] at hlt
  simp only [smul_eq_mul] at hlt
  have h1tfa : (1 - t) * f a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1.le) hfa
  have hpos : 0 < t * f x := by linarith
  exact pos_of_mul_pos_right hpos ht0.le

private lemma strictConvexOn_eq_zero_iff {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a < b) (hfa : f a = 0) (hfb : f b = 0) {x : ℝ} (hx : x ∈ s) :
    f x = 0 ↔ x = a ∨ x = b := by
  constructor
  · intro hfx
    rcases lt_trichotomy x a with hxa | rfl | hax
    · have hpos := strictConvexOn_pos_left hf hx hb hxa hab hfa.ge hfb.le
      linarith
    · exact Or.inl rfl
    · rcases lt_trichotomy x b with hxb | rfl | hbx
      · have hneg := strictConvexOn_neg_between hf ha hb hax hxb hfa.le hfb.le
        linarith
      · exact Or.inr rfl
      · have hpos := strictConvexOn_pos_right hf ha hx hab hbx hfa.le hfb.ge
        linarith
  · rintro (rfl | rfl) <;> assumption

/-- For every nonnegative delay $r \ge 0$, `delayRootPos₁ c D r` and `delayRootPos₂ c D r` are
positive real roots of `charDelayReal c D r` satisfying
$0 < \eta_1(r) < \frac{\lambda_1 + \lambda_2}{2} < \eta_2(r)$ and exhausting all nonnegative roots
of `charDelayReal c D r`. -/
theorem charDelay_pos_roots_spec {c D r : ℝ} (hc : 0 < c) (hD : 0 < D) (hr : 0 ≤ r)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    0 < delayRootPos₁ c D r ∧
      delayRootPos₁ c D r < (nonDelayRootPos₁ c D + nonDelayRootPos₂ c D) / 2 ∧
      (nonDelayRootPos₁ c D + nonDelayRootPos₂ c D) / 2 < delayRootPos₂ c D r ∧
      charDelayReal c D r (delayRootPos₁ c D r) = 0 ∧
      charDelayReal c D r (delayRootPos₂ c D r) = 0 ∧
      ∀ η : ℝ, 0 ≤ η →
        (charDelayReal c D r η = 0 ↔ η = delayRootPos₁ c D r ∨ η = delayRootPos₂ c D r) := by
  obtain ⟨hn1, hn2, hn12⟩ := nonDelayRoots_ordered hc hD hneg
  set lmid : ℝ := (nonDelayRootPos₁ c D + nonDelayRootPos₂ c D) / 2 with hlmid_def
  have hlmid_gt1 : nonDelayRootPos₁ c D < lmid := by linarith
  have hlmid_lt2 : lmid < nonDelayRootPos₂ c D := by linarith
  have hlmid_pos : 0 < lmid := hn2.trans hlmid_gt1
  have h0_pos : 0 < charDelayReal c D r 0 := by simp [charDelayReal]
  have hlmid_neg : charDelayReal c D r lmid < 0 := by
    have h0 : charPolyZeroReal c D lmid < 0 :=
      charPolyZeroReal_neg_between_roots hc hD hneg hlmid_gt1 hlmid_lt2
    have hexp : Real.exp (-lmid * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    simp only [charDelayReal, charPolyZeroReal] at h0 ⊢
    linarith
  obtain ⟨η₁, hη₁_mem, hη₁_root⟩ :=
    intermediate_value_Ioo' hlmid_pos.le (continuous_charDelayReal c D r).continuousOn
      ⟨hlmid_neg, h0_pos⟩
  obtain ⟨M, hM_gt, hM_pos⟩ : ∃ M : ℝ, lmid < M ∧ 0 < charDelayReal c D r M := by
    set M : ℝ := nonDelayRootPos₂ c D + 1 + 1 / c with hM_def
    have hc_inv : 0 < 1 / c := div_pos one_pos hc
    have hM_gt : lmid < M := by linarith
    have h1 : 1 < M - nonDelayRootNeg c D := by linarith
    have h2 : 1 < M - nonDelayRootPos₁ c D := by linarith
    have h3 : 1 / c < M - nonDelayRootPos₂ c D := by linarith
    have hcp : 1 < charPolyZeroReal c D M := by
      rw [charPolyZeroReal_eq_factor hc hD hneg M]
      have ha : c < c * (M - nonDelayRootNeg c D) := (lt_mul_iff_one_lt_right hc).mpr h1
      have hb : c < c * (M - nonDelayRootNeg c D) * (M - nonDelayRootPos₁ c D) :=
        ha.trans (lt_mul_of_one_lt_right (by positivity) h2)
      have hcc : 1 < c * (M - nonDelayRootNeg c D) * (M - nonDelayRootPos₁ c D) *
          (M - nonDelayRootPos₂ c D) := by
        calc
          (1 : ℝ) = c * (1 / c) := (mul_one_div_cancel hc.ne').symm
          _ < c * (M - nonDelayRootNeg c D) * (M - nonDelayRootPos₁ c D) *
              (M - nonDelayRootPos₂ c D) :=
              mul_lt_mul' hb.le h3 (div_nonneg zero_le_one hc.le) (by positivity)
      exact hcc
    have hexp : 0 < Real.exp (-M * r) := Real.exp_pos _
    simp only [charDelayReal, charPolyZeroReal] at hcp ⊢
    exact ⟨M, hM_gt, by linarith⟩
  obtain ⟨η₂, hη₂_mem, hη₂_root⟩ :=
    intermediate_value_Ioo hM_gt.le (continuous_charDelayReal c D r).continuousOn
      ⟨hlmid_neg, hM_pos⟩
  have hconv := strictConvexOn_charDelayReal c D r hc hD
  have hη₁₂ : η₁ < η₂ := hη₁_mem.2.trans hη₂_mem.1
  have hiff : ∀ η : ℝ, 0 ≤ η → (charDelayReal c D r η = 0 ↔ η = η₁ ∨ η = η₂) := by
    intro η hη
    exact strictConvexOn_eq_zero_iff hconv hη₁_mem.1.le (hη₁_mem.1.le.trans hη₁₂.le)
      hη₁₂ hη₁_root hη₂_root hη
  have hset : {x : ℝ | 0 < x ∧ charDelayReal c D r x = 0} = {η₁, η₂} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx0, hxr⟩
      exact (hiff x hx0.le).mp hxr
    · rintro (rfl | rfl)
      · exact ⟨hη₁_mem.1, hη₁_root⟩
      · exact ⟨hη₁_mem.1.trans hη₁₂, hη₂_root⟩
  have hη₁_eq : delayRootPos₁ c D r = η₁ := by
    rw [delayRootPos₁_def, hset, csInf_pair, min_eq_left hη₁₂.le]
  have hη₂_eq : delayRootPos₂ c D r = η₂ := by
    rw [delayRootPos₂_def, hset, csSup_pair, max_eq_right hη₁₂.le]
  rw [hη₁_eq, hη₂_eq]
  exact ⟨hη₁_mem.1, hη₁_mem.2, hη₂_mem.1, hη₁_root, hη₂_root, hiff⟩

private lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ Real.exp |x| - 1 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx)), abs_of_nonneg hx]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx)), abs_of_nonpos hx]
    have hpos : 0 < Real.exp x := Real.exp_pos x
    have hprod : Real.exp x * (Real.exp (-x) - 1) = 1 - Real.exp x := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hle : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    have hnn : 0 ≤ Real.exp (-x) - 1 := sub_nonneg.mpr (Real.one_le_exp (neg_nonneg.mpr hx))
    nlinarith

private lemma tendsto_root_of_mem_Icc {c D a b lam : ℝ}
    (huniq : ∀ η ∈ Set.Icc a b, charPolyZeroReal c D η = 0 → η = lam)
    {η : ℝ → ℝ}
    (hmem : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ici 0),
      η r ∈ Set.Icc a b ∧ charDelayReal c D r (η r) = 0) :
    Filter.Tendsto η (nhdsWithin (0 : ℝ) (Set.Ici 0)) (nhds lam) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : Set ℝ := Set.Icc a b \ Metric.ball lam ε
  have hK_compact : IsCompact K := isCompact_Icc.diff Metric.isOpen_ball
  obtain ⟨m, hm_pos, hm_le⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ |charPolyZeroReal c D x| := by
    by_cases hK_ne : K.Nonempty
    · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
        hK_compact.exists_isMinOn hK_ne (continuous_charPolyZeroReal c D).abs.continuousOn
      have hx₀_ne : x₀ ≠ lam := fun h ↦ hx₀_mem.2 (h ▸ Metric.mem_ball_self hε)
      have hpoly_ne : charPolyZeroReal c D x₀ ≠ 0 :=
        fun h ↦ hx₀_ne (huniq x₀ hx₀_mem.1 h)
      exact ⟨|charPolyZeroReal c D x₀|, abs_pos.mpr hpoly_ne, fun x hx ↦ hx₀_min hx⟩
    · exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (hK_ne ⟨x, hx⟩)⟩
  let M : ℝ := max |a| |b|
  have hcont_bound : Continuous (fun r : ℝ ↦ Real.exp (M * r) - 1) := by fun_prop
  have hat0 : (fun r : ℝ ↦ Real.exp (M * r) - 1) 0 = 0 := by simp
  have hev_bound : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ici 0), Real.exp (M * r) - 1 < m := by
    have hlt : (fun r : ℝ ↦ Real.exp (M * r) - 1) 0 < m := by simpa [hat0] using hm_pos
    exact nhdsWithin_le_nhds (hcont_bound.continuousAt.eventually_lt continuousAt_const hlt)
  filter_upwards [hmem, hev_bound, self_mem_nhdsWithin] with r ⟨hr_mem, hr_root⟩ hr_bound hr_nonneg
  have hr0 : (0 : ℝ) ≤ r := hr_nonneg
  have habs_η : |η r| ≤ M :=
    abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hr_mem.1],
      by linarith [le_abs_self b, le_max_right |a| |b|, hr_mem.2]⟩
  have habs_prod : |-η r * r| ≤ M * r := by
    rw [abs_mul, abs_neg, abs_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_right habs_η hr0
  have hpoly_diff : |charPolyZeroReal c D (η r)| ≤ Real.exp (M * r) - 1 := by
    have heq : charPolyZeroReal c D (η r) = 1 - Real.exp (-η r * r) := by
      have h := hr_root
      simp only [charDelayReal, charPolyZeroReal] at h ⊢
      linarith
    rw [heq, abs_sub_comm]
    exact (abs_exp_sub_one_le (-η r * r)).trans
      (sub_le_sub_right (Real.exp_le_exp.mpr habs_prod) 1)
  have hlt_m : |charPolyZeroReal c D (η r)| < m := hpoly_diff.trans_lt hr_bound
  have hnotK : η r ∉ K := fun hK ↦ not_le_of_gt hlt_m (hm_le (η r) hK)
  have hin_ball : η r ∈ Metric.ball lam ε := by
    by_contra hnb
    exact hnotK ⟨hr_mem, hnb⟩
  simpa [Real.dist_eq] using hin_ball

/-- **Persistence and small-delay convergence of characteristic roots**: under $c > 0$, $D > 0$,
and existence of a positive point where `charPolyZeroReal c D` is negative, there exists
$r_1 > 0$ such that for all $r \in [0, r_1]$:
1. `delayRootNeg c D r < 0 < delayRootPos₁ c D r < delayRootPos₂ c D r`,
2. `charDelayReal c D r` vanishes at all three points,
3. on $[0, \infty)$,
   `charDelayReal c D r η = 0 ↔ η = delayRootPos₁ c D r ∨ η = delayRootPos₂ c D r`,
4. `delayRootPos₁ c D r → nonDelayRootPos₁ c D`, `delayRootPos₂ c D r → nonDelayRootPos₂ c D`,
   and `delayRootNeg c D r → nonDelayRootNeg c D` as $r \to 0^+$. -/
theorem charDelay_root_persistence {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    ∃ r₁ > (0 : ℝ),
      (∀ r ∈ Set.Icc (0 : ℝ) r₁,
        delayRootNeg c D r < 0 ∧ 0 < delayRootPos₁ c D r ∧
          delayRootPos₁ c D r < delayRootPos₂ c D r) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) r₁,
        charDelayReal c D r (delayRootNeg c D r) = 0 ∧
          charDelayReal c D r (delayRootPos₁ c D r) = 0 ∧
          charDelayReal c D r (delayRootPos₂ c D r) = 0) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) r₁, ∀ η : ℝ, 0 ≤ η →
        (charDelayReal c D r η = 0 ↔ η = delayRootPos₁ c D r ∨ η = delayRootPos₂ c D r)) ∧
      Filter.Tendsto (delayRootPos₁ c D) (nhdsWithin 0 (Set.Ici 0))
        (nhds (nonDelayRootPos₁ c D)) ∧
      Filter.Tendsto (delayRootPos₂ c D) (nhdsWithin 0 (Set.Ici 0))
        (nhds (nonDelayRootPos₂ c D)) ∧
      Filter.Tendsto (delayRootNeg c D) (nhdsWithin 0 (Set.Ici 0))
        (nhds (nonDelayRootNeg c D)) := by
  obtain ⟨hn1, hn2, hn12⟩ := nonDelayRoots_ordered hc hD hneg
  set a : ℝ := nonDelayRootNeg c D - 1 with ha_def
  have ha_neg : charPolyZeroReal c D a < 0 := by
    rw [charPolyZeroReal_eq_factor hc hD hneg a]
    have ha1 : a - nonDelayRootNeg c D < 0 := by linarith
    have ha2 : a - nonDelayRootPos₁ c D < 0 := by linarith
    have ha3 : a - nonDelayRootPos₂ c D < 0 := by linarith
    have hp1 : c * (a - nonDelayRootNeg c D) < 0 := mul_neg_of_pos_of_neg hc ha1
    have hp2 : 0 < c * (a - nonDelayRootNeg c D) * (a - nonDelayRootPos₁ c D) :=
      mul_pos_of_neg_of_neg hp1 ha2
    exact mul_neg_of_pos_of_neg hp2 ha3
  have ha_ev : ∀ᶠ r in nhds (0 : ℝ), charDelayReal c D r a < 0 := by
    have h0 : (fun r ↦ charDelayReal c D r a) 0 < 0 := by simpa using ha_neg
    exact (continuous_charDelayReal_param c D a).continuousAt.eventually_lt continuousAt_const h0
  rw [Metric.eventually_nhds_iff] at ha_ev
  obtain ⟨r_neg_bound, hr_neg_pos, hr_neg_ball⟩ := ha_ev
  set r₁ : ℝ := r_neg_bound / 2 with hr₁_def
  have hr₁_pos : 0 < r₁ := half_pos hr_neg_pos
  have hneg_root_spec : ∀ r ∈ Set.Icc (0 : ℝ) r₁,
      delayRootNeg c D r ∈ Set.Icc a 0 ∧
        delayRootNeg c D r < 0 ∧ charDelayReal c D r (delayRootNeg c D r) = 0 := by
    intro r ⟨hr0, hrr1⟩
    have hr_ball : r ∈ Metric.ball (0 : ℝ) r_neg_bound := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr0]
      linarith
    have hra_neg : charDelayReal c D r a < 0 := hr_neg_ball hr_ball
    have hr0_pos : 0 < charDelayReal c D r 0 := by simp [charDelayReal]
    obtain ⟨x₀, hx₀_mem, hx₀_root⟩ :=
      intermediate_value_Ioo (by linarith : a ≤ 0) (continuous_charDelayReal c D r).continuousOn
        ⟨hra_neg, hr0_pos⟩
    let S : Set ℝ := {x : ℝ | x < 0 ∧ charDelayReal c D r x = 0}
    let S_le : Set ℝ := {x : ℝ | x ≤ 0 ∧ charDelayReal c D r x = 0}
    have hS_eq : S = S_le := by
      ext x
      simp only [S, S_le, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨hx.le, h⟩
      · rintro ⟨hx, h⟩
        refine ⟨lt_of_le_of_ne hx fun h0 ↦ ?_, h⟩
        rw [h0] at h
        linarith
    have hS_ne : S.Nonempty := ⟨x₀, hx₀_mem.2, hx₀_root⟩
    have hS_bdd : BddAbove S := ⟨0, fun x hx ↦ hx.1.le⟩
    have hclosed : IsClosed S := by
      rw [hS_eq]
      exact isClosed_Iic.inter (isClosed_eq (continuous_charDelayReal c D r) continuous_const)
    have hmem_S : delayRootNeg c D r ∈ S := by
      rw [delayRootNeg_def]
      exact hclosed.csSup_mem hS_ne hS_bdd
    have hlt0 : delayRootNeg c D r < 0 := hmem_S.1
    have hroot : charDelayReal c D r (delayRootNeg c D r) = 0 := hmem_S.2
    have hge_a : a ≤ delayRootNeg c D r :=
      hx₀_mem.1.le.trans (le_csSup hS_bdd ⟨hx₀_mem.2, hx₀_root⟩)
    exact ⟨⟨hge_a, hlt0.le⟩, hlt0, hroot⟩
  have hord_delay : ∀ r ∈ Set.Icc (0 : ℝ) r₁,
      delayRootNeg c D r < 0 ∧ 0 < delayRootPos₁ c D r ∧
        delayRootPos₁ c D r < delayRootPos₂ c D r := by
    intro r hr
    obtain ⟨_, hneg_lt, _⟩ := hneg_root_spec r hr
    obtain ⟨h1_pos, h1_lt, hlt_2, _⟩ := charDelay_pos_roots_spec hc hD hr.1 hneg
    exact ⟨hneg_lt, h1_pos, h1_lt.trans hlt_2⟩
  have hroots_delay : ∀ r ∈ Set.Icc (0 : ℝ) r₁,
      charDelayReal c D r (delayRootNeg c D r) = 0 ∧
        charDelayReal c D r (delayRootPos₁ c D r) = 0 ∧
        charDelayReal c D r (delayRootPos₂ c D r) = 0 := by
    intro r hr
    obtain ⟨_, _, hneg_eq⟩ := hneg_root_spec r hr
    obtain ⟨_, _, _, h1_eq, h2_eq, _⟩ := charDelay_pos_roots_spec hc hD hr.1 hneg
    exact ⟨hneg_eq, h1_eq, h2_eq⟩
  have hiff_delay : ∀ r ∈ Set.Icc (0 : ℝ) r₁, ∀ η : ℝ, 0 ≤ η →
      (charDelayReal c D r η = 0 ↔ η = delayRootPos₁ c D r ∨ η = delayRootPos₂ c D r) := by
    intro r hr η hη
    exact (charDelay_pos_roots_spec hc hD hr.1 hneg).2.2.2.2.2 η hη
  set lmid : ℝ := (nonDelayRootPos₁ c D + nonDelayRootPos₂ c D) / 2 with hlmid_def
  have htend1 : Filter.Tendsto (delayRootPos₁ c D)
      (nhdsWithin 0 (Set.Ici 0)) (nhds (nonDelayRootPos₁ c D)) := by
    refine tendsto_root_of_mem_Icc (c := c) (D := D) (a := 0) (b := lmid)
      (fun η hη hroot ↦ ?_) ?_
    · rcases (charPolyZeroReal_eq_zero_iff hc hD hneg η).mp hroot with rfl | rfl | rfl
      · linarith [hη.1]
      · rfl
      · linarith [hη.2]
    · filter_upwards [self_mem_nhdsWithin] with r hr
      obtain ⟨h1_pos, h1_lt, _, h1_eq, _⟩ := charDelay_pos_roots_spec hc hD hr hneg
      exact ⟨⟨h1_pos.le, h1_lt.le⟩, h1_eq⟩
  have htend2 : Filter.Tendsto (delayRootPos₂ c D)
      (nhdsWithin 0 (Set.Ici 0)) (nhds (nonDelayRootPos₂ c D)) := by
    set M : ℝ := nonDelayRootPos₂ c D + 1 + 1 / c with hM_def
    have hc_inv : 0 < 1 / c := div_pos one_pos hc
    have hlmid_nonneg : (0 : ℝ) ≤ lmid := by linarith
    have hlt_M : lmid < M := by linarith
    refine tendsto_root_of_mem_Icc (c := c) (D := D) (a := lmid) (b := M)
      (fun η hη hroot ↦ ?_) ?_
    · rcases (charPolyZeroReal_eq_zero_iff hc hD hneg η).mp hroot with rfl | rfl | rfl
      · linarith [hη.1]
      · linarith [hη.1]
      · rfl
    · filter_upwards [self_mem_nhdsWithin] with r hr
      obtain ⟨_, _, hlt_2, _, h2_eq, _⟩ := charDelay_pos_roots_spec hc hD hr hneg
      have hM_pos : 0 < charDelayReal c D r M := by
        have h1 : 1 < M - nonDelayRootNeg c D := by linarith
        have h2 : 1 < M - nonDelayRootPos₁ c D := by linarith
        have h3 : 1 / c < M - nonDelayRootPos₂ c D := by linarith
        have hcp : 1 < charPolyZeroReal c D M := by
          rw [charPolyZeroReal_eq_factor hc hD hneg M]
          have ha : c < c * (M - nonDelayRootNeg c D) := (lt_mul_iff_one_lt_right hc).mpr h1
          have hb : c < c * (M - nonDelayRootNeg c D) * (M - nonDelayRootPos₁ c D) :=
            ha.trans (lt_mul_of_one_lt_right (by positivity) h2)
          calc
            (1 : ℝ) = c * (1 / c) := (mul_one_div_cancel hc.ne').symm
            _ < c * (M - nonDelayRootNeg c D) * (M - nonDelayRootPos₁ c D) *
                (M - nonDelayRootPos₂ c D) :=
                mul_lt_mul' hb.le h3 (div_nonneg zero_le_one hc.le) (by positivity)
        have hexp : 0 < Real.exp (-M * r) := Real.exp_pos _
        simp only [charDelayReal, charPolyZeroReal] at hcp ⊢
        linarith
      have hconv := strictConvexOn_charDelayReal c D r hc hD
      have h2_pos : 0 ≤ delayRootPos₂ c D r := hlmid_nonneg.trans hlt_2.le
      have h2_lt_M : delayRootPos₂ c D r < M := by
        by_contra hle
        push Not at hle
        rcases hle.eq_or_lt with heq | hlt
        · rw [← heq] at h2_eq
          linarith
        · have hlmid_neg : charDelayReal c D r lmid ≤ 0 := by
            have h0 : charPolyZeroReal c D lmid < 0 :=
              charPolyZeroReal_neg_between_roots hc hD hneg (by linarith) (by linarith)
            have hexp : Real.exp (-lmid * r) ≤ 1 :=
              Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlmid_nonneg) hr)
            simp only [charDelayReal, charPolyZeroReal] at h0 ⊢
            linarith
          have hM_neg := strictConvexOn_neg_between hconv hlmid_nonneg
            h2_pos hlt_M hlt hlmid_neg h2_eq.le
          linarith
      exact ⟨⟨hlt_2.le, h2_lt_M.le⟩, h2_eq⟩
  have htend_neg : Filter.Tendsto (delayRootNeg c D)
      (nhdsWithin 0 (Set.Ici 0)) (nhds (nonDelayRootNeg c D)) := by
    refine tendsto_root_of_mem_Icc (c := c) (D := D) (a := a) (b := 0)
      (fun η hη hroot ↦ ?_) ?_
    · rcases (charPolyZeroReal_eq_zero_iff hc hD hneg η).mp hroot with rfl | rfl | rfl
      · rfl
      · linarith [hη.2]
      · linarith [hη.2]
    · have hIco : Set.Ico 0 r₁ ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
        Ico_mem_nhdsGE hr₁_pos
      filter_upwards [hIco] with r hr
      obtain ⟨hmem_r, _, hroot_r⟩ := hneg_root_spec r ⟨hr.1, hr.2.le⟩
      exact ⟨hmem_r, hroot_r⟩
  exact ⟨r₁, hr₁_pos, hord_delay, hroots_delay, hiff_delay, htend1, htend2, htend_neg⟩

/-- Right-hand limit of `delayRootPos₁ c D` as the delay `r → 0⁺`. -/
theorem tendsto_delayRootPos₁ {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    Filter.Tendsto (delayRootPos₁ c D)
      (nhdsWithin 0 (Set.Ici 0)) (nhds (nonDelayRootPos₁ c D)) := by
  obtain ⟨_, _, _, _, _, htend1, _, _⟩ := charDelay_root_persistence hc hD hneg
  exact htend1

/-- Right-hand limit of `delayRootPos₂ c D` as the delay `r → 0⁺`. -/
theorem tendsto_delayRootPos₂ {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    Filter.Tendsto (delayRootPos₂ c D)
      (nhdsWithin 0 (Set.Ici 0)) (nhds (nonDelayRootPos₂ c D)) := by
  obtain ⟨_, _, _, _, _, _, htend2, _⟩ := charDelay_root_persistence hc hD hneg
  exact htend2

/-- Right-hand limit of `delayRootNeg c D` as the delay `r → 0⁺`. -/
theorem tendsto_delayRootNeg {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0) :
    Filter.Tendsto (delayRootNeg c D)
      (nhdsWithin 0 (Set.Ici 0)) (nhds (nonDelayRootNeg c D)) := by
  obtain ⟨_, _, _, _, _, _, _, htend_neg⟩ := charDelay_root_persistence hc hD hneg
  exact htend_neg

end DelayRootPersistence

/-! ### 4. Continuity Sign Between the Positive Roots -/

section ContinuityBetweenRoots

/-- For any $r \ge 0$ and any $\varepsilon > 0$ such that
$\eta_1(r) + \varepsilon < \eta_2(r)$, the delayed characteristic function is strictly negative at
$\eta_1(r) + \varepsilon$: $\Delta_r(\eta_1(r) + \varepsilon) < 0$. -/
theorem charDelay_neg_between_roots_at {c D r : ℝ} (hc : 0 < c) (hD : 0 < D) (hr : 0 ≤ r)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0)
    {ε : ℝ} (hε : 0 < ε) (hgap : delayRootPos₁ c D r + ε < delayRootPos₂ c D r) :
    charDelayReal c D r (delayRootPos₁ c D r + ε) < 0 := by
  obtain ⟨h1_pos, _, _, h1_eq, h2_eq, _⟩ := charDelay_pos_roots_spec hc hD hr hneg
  have hconv := strictConvexOn_charDelayReal c D r hc hD
  have h1_lt_2 : delayRootPos₁ c D r < delayRootPos₂ c D r := by linarith
  exact strictConvexOn_neg_between hconv h1_pos.le (h1_pos.le.trans h1_lt_2.le)
    (by linarith) hgap h1_eq.le h2_eq.le

/-- **Negativity between positive roots for small delay**: under $c > 0$, $D > 0$, and existence
of a positive argument where `charPolyZeroReal c D` is negative, for any $\varepsilon > 0$
satisfying $\lambda_1 + \varepsilon < \lambda_2$, there exists $r_0 > 0$ such that for all
$r \in [0, r_0]$, $0 < \eta_1(r)$, $\eta_1(r) + \varepsilon < \eta_2(r)$, and
$\Delta_r(\eta_1(r) + \varepsilon) < 0$. -/
theorem charDelay_neg_between_roots {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0)
    {ε : ℝ} (hε : 0 < ε) (hgap : nonDelayRootPos₁ c D + ε < nonDelayRootPos₂ c D) :
    ∃ r₀ > (0 : ℝ), ∀ r ∈ Set.Icc (0 : ℝ) r₀,
      0 < delayRootPos₁ c D r ∧
        delayRootPos₁ c D r + ε < delayRootPos₂ c D r ∧
        charDelayReal c D r (delayRootPos₁ c D r + ε) < 0 := by
  have ht1 : Filter.Tendsto (fun r ↦ delayRootPos₁ c D r + ε)
      (nhdsWithin 0 (Set.Ici 0)) (nhds (nonDelayRootPos₁ c D + ε)) :=
    (tendsto_delayRootPos₁ hc hD hneg).add_const ε
  have ht2 : Filter.Tendsto (delayRootPos₂ c D)
      (nhdsWithin 0 (Set.Ici 0)) (nhds (nonDelayRootPos₂ c D)) :=
    tendsto_delayRootPos₂ hc hD hneg
  have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ici 0),
      delayRootPos₁ c D r + ε < delayRootPos₂ c D r :=
    ht1.eventually_lt ht2 hgap
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := hev
  refine ⟨δ / 2, half_pos hδ_pos, fun r ⟨hr0, hrδ⟩ ↦ ?_⟩
  have hr_ball : r ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr0]
    linarith
  have hlt : delayRootPos₁ c D r + ε < delayRootPos₂ c D r := hδ_ball hr_ball hr0
  have h1_pos : 0 < delayRootPos₁ c D r := (charDelay_pos_roots_spec hc hD hr0 hneg).1
  exact ⟨h1_pos, hlt, charDelay_neg_between_roots_at hc hD hr0 hneg hε hlt⟩

/-- Continuity limit of $\Delta_r(\eta_1(r) + \varepsilon)$ as $r \to 0^+$:
$\lim_{r \to 0^+} \Delta_r(\eta_1(r) + \varepsilon) = \Delta_0(\lambda_1 + \varepsilon)$. -/
theorem tendsto_charDelayReal_between_roots {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hneg : ∃ lam_star : ℝ, 0 < lam_star ∧ charPolyZeroReal c D lam_star < 0)
    (ε : ℝ) :
    Filter.Tendsto (fun r ↦ charDelayReal c D r (delayRootPos₁ c D r + ε))
      (nhdsWithin 0 (Set.Ici 0)) (nhds (charPolyZeroReal c D (nonDelayRootPos₁ c D + ε))) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ charDelayReal c D p.1 p.2) := by
    unfold charDelayReal
    fun_prop
  have hp : Filter.Tendsto (fun r : ℝ ↦ (r, delayRootPos₁ c D r + ε))
      (nhdsWithin 0 (Set.Ici 0)) (nhds (0, nonDelayRootPos₁ c D + ε)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds
      ((tendsto_delayRootPos₁ hc hD hneg).add_const ε)
  have hcomp := hcont.continuousAt.tendsto.comp hp
  have hat0 : charDelayReal c D 0 (nonDelayRootPos₁ c D + ε) =
      charPolyZeroReal c D (nonDelayRootPos₁ c D + ε) :=
    charDelayReal_zero c D _
  rw [← hat0]
  exact hcomp

end ContinuityBetweenRoots

end Papers.arxiv_2510_22349
