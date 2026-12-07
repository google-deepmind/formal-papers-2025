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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exponentially Small Remainders and Gaussian Jet-Laplace Asymptotics

This module formalizes under standard Lean axioms the exponentially small remainder calculus as
$\varepsilon \to 0^+$, polynomial growth bounds on $(0, \infty)$, Gaussian localization kernels and
exact moments, exponentially small exterior tail bounds, and the three-order Jet-Laplace asymptotic
expansion theorems on $(0, \infty)$ used throughout the steady-state and weakly nonlinear analyses
of Ridgway, Dalwadi, Pearce, and Chapman (`arXiv:2510.20781v1`).

## Main declarations

- `Papers.arxiv_2510_20781.IsExpSmall`: exponentially small remainders satisfying
  $|r(\varepsilon)| \le C \exp(-c / \varepsilon)$ eventually as $\varepsilon \to 0^+$, together
  with algebraic closure properties, $\varepsilon^p$ absorption (`IsExpSmall.mul_rpow`), and
  $\mathcal{O}(\varepsilon^p)$ bounds (`IsExpSmall.isBigO_rpow`, `IsExpSmall.isBigO_id`).
- `Papers.arxiv_2510_20781.IsPolyBoundedOnIoi`: polynomial growth bounds around $u^* > 0$ on
  $(0, \infty)$ and closure under ring operations and continuous-plus-tail-bounded criteria.
- `Papers.arxiv_2510_20781.gaussKernel`: unnormalized Gaussian localization kernel
  $K_\varepsilon(u) = \exp\bigl(-\lambda (u - u^*)^2 / (2 \varepsilon)\bigr)$, its first two
  state-space derivatives, integrability criteria, exact moments on $\mathbb{R}$, and exponentially
  small exterior tail bounds (`isExpSmall_integral_exterior_gaussKernel`,
  `isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel`).
- `Papers.arxiv_2510_20781.laplace_Ioi_rpow_neg_one_half`,
  `Papers.arxiv_2510_20781.laplace_Ioi_rpow_neg_three_halves`,
  `Papers.arxiv_2510_20781.laplace_Ioi_rpow_neg_five_halves`:
  Jet-Laplace asymptotic expansions on $(0, \infty)$ at scales $\varepsilon^{-1/2}$,
  $\varepsilon^{-3/2}$, and $\varepsilon^{-5/2}$ with $\mathcal{O}(\varepsilon)$ remainder.

## Source correspondence

- Section 3 (`main.tex`, lines 116–153):
  exponentially small terms (`\est`) and Gaussian localization in
  Eq. (3.1a), and Eq. (3.2b).
- Section 4 (`main.tex`, lines 275–323,
  488–556, and 593–616): Laplace-method evaluations of WKBJ state-space integrals in
  Eq. (4.8b), and Eq. (4.44).

## Formalization Notes

None.
-/

public section

noncomputable section

open Real Set MeasureTheory Filter Asymptotics
open scoped Topology Nat

namespace Papers.arxiv_2510_20781

/-! ### Exponentially Small Remainders as $\varepsilon \to 0^+$ -/

/-- A function $r(\varepsilon)$ is exponentially small as $\varepsilon \to 0^+$ if
$|r(\varepsilon)| \le C \exp(-c / \varepsilon)$ eventually for $\varepsilon > 0$, for some
constants $C > 0$ and $c > 0$. -/
def IsExpSmall (r : ℝ → ℝ) : Prop :=
  ∃ C > 0, ∃ c > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), |r ε| ≤ C * Real.exp (-c / ε)

theorem isExpSmall_def (r : ℝ → ℝ) :
    IsExpSmall r ↔ ∃ C > 0, ∃ c > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), |r ε| ≤ C * Real.exp (-c / ε) :=
  by rfl
@[grind =]
theorem isExpSmall_iff (r : ℝ → ℝ) :
    IsExpSmall r ↔ ∃ C > 0, ∃ c > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), |r ε| ≤ C * Real.exp (-c / ε) :=
  by rfl

namespace IsExpSmall

/-- The identically zero function is exponentially small as $\varepsilon \to 0^+$. -/
theorem zero : IsExpSmall (fun _ ↦ 0) :=
  ⟨1, zero_lt_one, 1, zero_lt_one, Eventually.of_forall fun _ ↦ by simp [(Real.exp_pos _).le]⟩

/-- Pointwise domination in absolute value preserves `IsExpSmall`. -/
theorem of_abs_le {r s : ℝ → ℝ} (hr : IsExpSmall r)
    (hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |s ε| ≤ |r ε|) : IsExpSmall s := by
  rcases hr with ⟨C, hC, c, hc, hb⟩
  exact ⟨C, hC, c, hc, by filter_upwards [hle, hb] with ε h1 h2; exact h1.trans h2⟩

/-- Eventual equality on $\mathcal{N}_{>}(0)$ preserves `IsExpSmall`. -/
theorem congr {r s : ℝ → ℝ} (hr : IsExpSmall r) (heq : r =ᶠ[𝓝[>] (0 : ℝ)] s) : IsExpSmall s :=
  hr.of_abs_le (by filter_upwards [heq] with ε hε; rw [hε])

/-- Negation preserves `IsExpSmall`. -/
theorem neg {r : ℝ → ℝ} (hr : IsExpSmall r) : IsExpSmall (fun ε ↦ -r ε) :=
  hr.of_abs_le (Eventually.of_forall fun _ ↦ by rw [abs_neg])

/-- Addition preserves `IsExpSmall`. -/
theorem add {r₁ r₂ : ℝ → ℝ} (hr₁ : IsExpSmall r₁) (hr₂ : IsExpSmall r₂) :
    IsExpSmall (fun ε ↦ r₁ ε + r₂ ε) := by
  rcases hr₁ with ⟨C₁, hC₁, c₁, hc₁, hb₁⟩
  rcases hr₂ with ⟨C₂, hC₂, c₂, hc₂, hb₂⟩
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hb₁, hb₂] with ε (hε : 0 < ε) h1 h2
  have he₁ : Real.exp (-c₁ / ε) ≤ Real.exp (-min c₁ c₂ / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_left c₁ c₂)) hε.le)
  have he₂ : Real.exp (-c₂ / ε) ≤ Real.exp (-min c₁ c₂ / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_right c₁ c₂)) hε.le)
  calc
    |r₁ ε + r₂ ε| ≤ |r₁ ε| + |r₂ ε| := abs_add_le _ _
    _ ≤ C₁ * Real.exp (-c₁ / ε) + C₂ * Real.exp (-c₂ / ε) := add_le_add h1 h2
    _ ≤ (C₁ + C₂) * Real.exp (-min c₁ c₂ / ε) := by nlinarith

/-- Subtraction preserves `IsExpSmall`. -/
theorem sub {r₁ r₂ : ℝ → ℝ} (hr₁ : IsExpSmall r₁) (hr₂ : IsExpSmall r₂) :
    IsExpSmall (fun ε ↦ r₁ ε - r₂ ε) := by simpa [sub_eq_add_neg] using hr₁.add hr₂.neg

/-- Scalar multiplication by any constant preserves `IsExpSmall`. -/
theorem const_mul (a : ℝ) {r : ℝ → ℝ} (hr : IsExpSmall r) : IsExpSmall (fun ε ↦ a * r ε) := by
  rcases hr with ⟨C, hC, c, hc, hb⟩
  refine ⟨(|a| + 1) * C, mul_pos (by positivity) hC, c, hc, ?_⟩
  filter_upwards [hb] with ε hε
  rw [abs_mul]
  have hexp : 0 ≤ C * Real.exp (-c / ε) := by positivity
  nlinarith [abs_nonneg a, mul_le_mul_of_nonneg_left hε (abs_nonneg a)]

/-- Pointwise multiplication of two exponentially small functions is exponentially small. -/
theorem mul {r₁ r₂ : ℝ → ℝ} (hr₁ : IsExpSmall r₁) (hr₂ : IsExpSmall r₂) :
    IsExpSmall (fun ε ↦ r₁ ε * r₂ ε) := by
  rcases hr₁ with ⟨C₁, hC₁, c₁, hc₁, hb₁⟩
  rcases hr₂ with ⟨C₂, hC₂, c₂, hc₂, hb₂⟩
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, c₁ + c₂, add_pos hc₁ hc₂, ?_⟩
  filter_upwards [hb₁, hb₂] with ε h1 h2
  calc
    |r₁ ε * r₂ ε| = |r₁ ε| * |r₂ ε| := abs_mul _ _
    _ ≤ (C₁ * Real.exp (-c₁ / ε)) * (C₂ * Real.exp (-c₂ / ε)) :=
      mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = C₁ * C₂ * Real.exp (-(c₁ + c₂) / ε) := by
      rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring

/-- Multiplying an exponentially small function by any algebraic power $\varepsilon^p$
($p \in \mathbb{R}$) remains exponentially small as $\varepsilon \to 0^+$. -/
theorem mul_rpow {r : ℝ → ℝ} (hr : IsExpSmall r) (p : ℝ) :
    IsExpSmall (fun ε ↦ ε ^ p * r ε) := by
  rcases hr with ⟨C, hC, c, hc, hb⟩
  have hc2 : 0 < c / 2 := half_pos hc
  have htend : Tendsto (fun ε : ℝ ↦ ε ^ p * Real.exp (-(c / 2) / ε)) (𝓝[>] 0) (𝓝 0) := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-p) (c / 2) hc2).comp
      tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [Function.comp_def]
    rw [inv_rpow hε.le, rpow_neg hε.le, inv_inv]
    congr 1
  have hle1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ p * Real.exp (-(c / 2) / ε) ≤ 1 :=
    (htend.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  refine ⟨C, hC, c / 2, hc2, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hb, hle1] with ε (hε : 0 < ε) h1 h2
  have hrpow_nn : 0 ≤ ε ^ p := rpow_nonneg hε.le p
  have hexp : Real.exp (-c / ε) = Real.exp (-(c / 2) / ε) * Real.exp (-(c / 2) / ε) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    |ε ^ p * r ε| = ε ^ p * |r ε| := by rw [abs_mul, abs_of_nonneg hrpow_nn]
    _ ≤ ε ^ p * (C * Real.exp (-c / ε)) := mul_le_mul_of_nonneg_left h1 hrpow_nn
    _ = C * (ε ^ p * Real.exp (-(c / 2) / ε)) * Real.exp (-(c / 2) / ε) := by rw [hexp]; ring
    _ ≤ C * 1 * Real.exp (-(c / 2) / ε) := by gcongr
    _ = C * Real.exp (-(c / 2) / ε) := by ring

/-- An exponentially small function is $\mathcal{O}(\varepsilon^p)$ as $\varepsilon \to 0^+$ for
every real exponent $p$. -/
theorem isBigO_rpow {r : ℝ → ℝ} (hr : IsExpSmall r) (p : ℝ) :
    r =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p) := by
  rcases hr.mul_rpow (-p) with ⟨C, hC, c, hc, hb⟩
  refine IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin, hb] with ε (hε : 0 < ε) h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hε p)]
  have hexp_le : Real.exp (-c / ε) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hε.le)
  have h2 : ε ^ (-p) * |r ε| ≤ C := by
    rw [abs_mul, abs_of_pos (rpow_pos_of_pos hε (-p))] at h1
    exact h1.trans (by nlinarith)
  calc
    |r ε| = ε ^ p * (ε ^ (-p) * |r ε|) := by
      rw [← mul_assoc, ← rpow_add hε, add_neg_cancel, rpow_zero, one_mul]
    _ ≤ C * ε ^ p := by nlinarith [rpow_pos_of_pos hε p]

/-- An exponentially small function is $\mathcal{O}(\varepsilon)$ as $\varepsilon \to 0^+$. -/
theorem isBigO_id {r : ℝ → ℝ} (hr : IsExpSmall r) : r =O[𝓝[>] (0 : ℝ)] id :=
  (hr.isBigO_rpow 1).congr' EventuallyEq.rfl
    (by filter_upwards [self_mem_nhdsWithin] with ε _; exact rpow_one ε)

/-- An exponentially small function tends to $0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_zero {r : ℝ → ℝ} (hr : IsExpSmall r) : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  hr.isBigO_id.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)

end IsExpSmall

/-! ### Polynomial Growth Bounds on $(0, \infty)$ -/

/-- A function $\phi : \mathbb{R} \to \mathbb{R}$ is polynomially bounded around $u^*$ on
$(0, \infty)$ if $|\phi(u)| \le C (1 + |u - u^*|^N)$ for all $u > 0$. -/
def IsPolyBoundedOnIoi (ϕ : ℝ → ℝ) (uStar : ℝ) : Prop :=
  ∃ C ≥ 0, ∃ N : ℕ, ∀ u > 0, |ϕ u| ≤ C * (1 + |u - uStar| ^ N)

theorem isPolyBoundedOnIoi_def (ϕ : ℝ → ℝ) (uStar : ℝ) :
    IsPolyBoundedOnIoi ϕ uStar ↔ ∃ C ≥ 0, ∃ N : ℕ, ∀ u > 0, |ϕ u| ≤ C * (1 + |u - uStar| ^ N) := by
  rfl
@[grind =]
theorem isPolyBoundedOnIoi_iff (ϕ : ℝ → ℝ) (uStar : ℝ) :
    IsPolyBoundedOnIoi ϕ uStar ↔ ∃ C ≥ 0, ∃ N : ℕ, ∀ u > 0, |ϕ u| ≤ C * (1 + |u - uStar| ^ N) := by
  rfl

private lemma pow_le_one_add_pow_of_le {x : ℝ} (hx : 0 ≤ x) {n m : ℕ} (hnm : n ≤ m) :
    x ^ n ≤ 1 + x ^ m := by
  rcases le_or_gt x 1 with hx1 | hx1
  · linarith [pow_le_one₀ (n := n) hx hx1, pow_nonneg hx m]
  · linarith [pow_le_pow_right₀ hx1.le hnm]

namespace IsPolyBoundedOnIoi

/-- Constant functions are polynomially bounded on $(0, \infty)$. -/
theorem const (a uStar : ℝ) : IsPolyBoundedOnIoi (fun _ ↦ a) uStar :=
  ⟨|a|, abs_nonneg a, 0, fun _ _ ↦ by simp only [pow_zero]; linarith [abs_nonneg a]⟩

/-- Centred monomials $(u - u^*)^m$ are polynomially bounded on $(0, \infty)$. -/
theorem sub_pow (m : ℕ) (uStar : ℝ) : IsPolyBoundedOnIoi (fun u ↦ (u - uStar) ^ m) uStar :=
  ⟨1, zero_le_one, m, fun u _ ↦ by
    rw [abs_pow, one_mul]; linarith [pow_nonneg (abs_nonneg (u - uStar)) m]⟩

/-- The coordinate function $u \mapsto u$ is polynomially bounded around $u^*$ on $(0, \infty)$. -/
theorem id (uStar : ℝ) : IsPolyBoundedOnIoi (fun u ↦ u) uStar := by
  refine ⟨|uStar| + 1, by positivity, 1, fun u _ ↦ ?_⟩
  have htri : |u| ≤ |u - uStar| + |uStar| := by simpa using abs_add_le (u - uStar) uStar
  rw [pow_one]; nlinarith [abs_nonneg (u - uStar), abs_nonneg uStar]

/-- Negation preserves `IsPolyBoundedOnIoi`. -/
theorem neg {ϕ : ℝ → ℝ} {uStar : ℝ} (hϕ : IsPolyBoundedOnIoi ϕ uStar) :
    IsPolyBoundedOnIoi (fun u ↦ -ϕ u) uStar := by
  rcases hϕ with ⟨C, hC, N, hN⟩
  exact ⟨C, hC, N, fun u hu ↦ by rw [abs_neg]; exact hN u hu⟩

/-- Scalar multiplication preserves `IsPolyBoundedOnIoi`. -/
theorem const_mul (a : ℝ) {ϕ : ℝ → ℝ} {uStar : ℝ} (hϕ : IsPolyBoundedOnIoi ϕ uStar) :
    IsPolyBoundedOnIoi (fun u ↦ a * ϕ u) uStar := by
  rcases hϕ with ⟨C, hC, N, hN⟩
  exact ⟨|a| * C, mul_nonneg (abs_nonneg a) hC, N, fun u hu ↦ by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hN u hu) (abs_nonneg a)⟩

/-- Addition preserves `IsPolyBoundedOnIoi`. -/
theorem add {ϕ₁ ϕ₂ : ℝ → ℝ} {uStar : ℝ}
    (h₁ : IsPolyBoundedOnIoi ϕ₁ uStar) (h₂ : IsPolyBoundedOnIoi ϕ₂ uStar) :
    IsPolyBoundedOnIoi (fun u ↦ ϕ₁ u + ϕ₂ u) uStar := by
  rcases h₁ with ⟨C₁, hC₁, N₁, hN₁⟩
  rcases h₂ with ⟨C₂, hC₂, N₂, hN₂⟩
  refine ⟨2 * C₁ + 2 * C₂, by positivity, max N₁ N₂, fun u hu ↦ ?_⟩
  have hx := abs_nonneg (u - uStar)
  have hpos := pow_nonneg hx (max N₁ N₂)
  have hp₁ := pow_le_one_add_pow_of_le hx (le_max_left N₁ N₂)
  have hp₂ := pow_le_one_add_pow_of_le hx (le_max_right N₁ N₂)
  have hb₁ := hN₁ u hu; have hb₂ := hN₂ u hu
  have ht := abs_add_le (ϕ₁ u) (ϕ₂ u)
  nlinarith

/-- Subtraction preserves `IsPolyBoundedOnIoi`. -/
theorem sub {ϕ₁ ϕ₂ : ℝ → ℝ} {uStar : ℝ}
    (h₁ : IsPolyBoundedOnIoi ϕ₁ uStar) (h₂ : IsPolyBoundedOnIoi ϕ₂ uStar) :
    IsPolyBoundedOnIoi (fun u ↦ ϕ₁ u - ϕ₂ u) uStar := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Pointwise multiplication preserves `IsPolyBoundedOnIoi`. -/
theorem mul {ϕ₁ ϕ₂ : ℝ → ℝ} {uStar : ℝ}
    (h₁ : IsPolyBoundedOnIoi ϕ₁ uStar) (h₂ : IsPolyBoundedOnIoi ϕ₂ uStar) :
    IsPolyBoundedOnIoi (fun u ↦ ϕ₁ u * ϕ₂ u) uStar := by
  rcases h₁ with ⟨C₁, hC₁, N₁, hN₁⟩
  rcases h₂ with ⟨C₂, hC₂, N₂, hN₂⟩
  refine ⟨3 * C₁ * C₂, by positivity, N₁ + N₂, fun u hu ↦ ?_⟩
  have hx := abs_nonneg (u - uStar)
  have hp₁ := pow_le_one_add_pow_of_le hx (Nat.le_add_right N₁ N₂)
  have hp₂ := pow_le_one_add_pow_of_le hx (Nat.le_add_left N₂ N₁)
  have hpow : |u - uStar| ^ N₁ * |u - uStar| ^ N₂ = |u - uStar| ^ (N₁ + N₂) :=
    (pow_add _ N₁ N₂).symm
  calc
    |ϕ₁ u * ϕ₂ u| ≤ (C₁ * (1 + |u - uStar| ^ N₁)) * (C₂ * (1 + |u - uStar| ^ N₂)) := by
      rw [abs_mul]; exact mul_le_mul (hN₁ u hu) (hN₂ u hu) (abs_nonneg _) (by positivity)
    _ ≤ 3 * C₁ * C₂ * (1 + |u - uStar| ^ (N₁ + N₂)) := by
      have hprod : (1 + |u - uStar| ^ N₁) * (1 + |u - uStar| ^ N₂) ≤
          3 * (1 + |u - uStar| ^ (N₁ + N₂)) := by nlinarith
      nlinarith [mul_nonneg hC₁ hC₂]

/-- Any function bounded on $(0, \infty)$ satisfies `IsPolyBoundedOnIoi`. -/
theorem of_bounded {ϕ : ℝ → ℝ} {uStar : ℝ} (h : ∃ M, ∀ u > 0, |ϕ u| ≤ M) :
    IsPolyBoundedOnIoi ϕ uStar := by
  rcases h with ⟨M, hM⟩
  exact ⟨max M 0, le_max_right M 0, 0, fun u hu ↦ by
    rw [pow_zero]; linarith [hM u hu, le_max_left M 0, le_max_right M 0]⟩

/-- Any function continuous on $[0, \infty)$ that is bounded on $[R, \infty)$ for some $R \ge 0$
satisfies `IsPolyBoundedOnIoi`. -/
theorem of_continuous_of_bounded {ϕ : ℝ → ℝ} {uStar : ℝ}
    (hcont : ContinuousOn ϕ (Ici 0)) (hbdd : ∃ R ≥ 0, ∃ M, ∀ u ≥ R, |ϕ u| ≤ M) :
    IsPolyBoundedOnIoi ϕ uStar := by
  rcases hbdd with ⟨R, _, M, hM⟩
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.mono (fun _ hx ↦ hx.1 : Icc (0 : ℝ) R ⊆ Ici 0))
  refine of_bounded ⟨max K M, fun u hu ↦ ?_⟩
  rcases le_total u R with huR | hRu
  · exact (hK u ⟨hu.le, huR⟩).trans (le_max_left K M)
  · exact (hM u hRu).trans (le_max_right K M)

end IsPolyBoundedOnIoi

/-! ### Gaussian Kernel, Derivatives, Moments & Exterior Tail Bounds -/

/-- Unnormalized Gaussian kernel $\exp\bigl(-\lambda (u - u^*)^2 / (2 \varepsilon)\bigr)$
concentrated near $u^*$. -/
def gaussKernel (lam uStar ε u : ℝ) : ℝ := Real.exp (-lam * (u - uStar) ^ 2 / (2 * ε))

theorem gaussKernel_def (lam uStar ε u : ℝ) :
    gaussKernel lam uStar ε u = Real.exp (-lam * (u - uStar) ^ 2 / (2 * ε)) := by rfl
@[simp, grind =]
theorem gaussKernel_apply (lam uStar ε u : ℝ) :
    gaussKernel lam uStar ε u = Real.exp (-lam * (u - uStar) ^ 2 / (2 * ε)) := by rfl

/-- Strict positivity of `gaussKernel`. -/
theorem gaussKernel_pos (lam uStar ε u : ℝ) : 0 < gaussKernel lam uStar ε u := Real.exp_pos _

/-- Continuity of `gaussKernel` with respect to $u$. -/
@[fun_prop]
theorem continuous_gaussKernel (lam uStar ε : ℝ) :
    Continuous (gaussKernel lam uStar ε) := by
  unfold gaussKernel; fun_prop

/-- Smoothness of `gaussKernel` with respect to $u$. -/
@[fun_prop]
theorem contDiff_gaussKernel {n} (lam uStar ε : ℝ) :
    ContDiff ℝ n (gaussKernel lam uStar ε) := by
  unfold gaussKernel; fun_prop

/-- First derivative of `gaussKernel` with respect to $u$. -/
theorem hasDerivAt_gaussKernel (lam uStar ε u : ℝ) :
    HasDerivAt (gaussKernel lam uStar ε)
      (-lam * (u - uStar) / ε * gaussKernel lam uStar ε u) u := by
  by_cases hε : ε = 0
  · subst hε
    change HasDerivAt (fun v ↦ Real.exp (-lam * (v - uStar) ^ 2 / (2 * 0))) _ u
    simpa using hasDerivAt_const u (1 : ℝ)
  · have hp : HasDerivAt (fun v : ℝ ↦ (v - uStar) ^ 2) (2 * (u - uStar) ^ 1 * 1) u :=
      ((hasDerivAt_id u).sub_const uStar).pow 2
    have hq : HasDerivAt (fun v ↦ -lam * (v - uStar) ^ 2 / (2 * ε)) (-lam * (u - uStar) / ε) u := by
      convert (hp.const_mul (-lam)).div_const (2 * ε) using 1
      rw [pow_one]; field_simp [hε]
    change HasDerivAt (fun v ↦ Real.exp (-lam * (v - uStar) ^ 2 / (2 * ε))) _ u
    convert hq.exp using 1; rw [gaussKernel_def]; ring

/-- Formula for `deriv (gaussKernel lam uStar ε) u`. -/
theorem deriv_gaussKernel (lam uStar ε u : ℝ) :
    deriv (gaussKernel lam uStar ε) u = -lam * (u - uStar) / ε * gaussKernel lam uStar ε u :=
  (hasDerivAt_gaussKernel lam uStar ε u).deriv

/-- Differentiability of `gaussKernel` with respect to $u$. -/
@[fun_prop]
theorem differentiable_gaussKernel (lam uStar ε : ℝ) :
    Differentiable ℝ (gaussKernel lam uStar ε) :=
  fun u ↦ (hasDerivAt_gaussKernel lam uStar ε u).differentiableAt

/-- Second derivative of `gaussKernel` with respect to $u$. -/
theorem iteratedDeriv_two_gaussKernel (lam uStar ε u : ℝ) :
    iteratedDeriv 2 (gaussKernel lam uStar ε) u =
      (lam ^ 2 * (u - uStar) ^ 2 / ε ^ 2 - lam / ε) * gaussKernel lam uStar ε u := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_gaussKernel lam uStar ε)]
  by_cases hε : ε = 0
  · subst hε; simp
  · have h1 : HasDerivAt (fun v : ℝ ↦ v - uStar) 1 u := (hasDerivAt_id u).sub_const uStar
    have hlin : HasDerivAt (fun v ↦ -lam * (v - uStar) / ε) (-lam / ε) u := by
      simpa only [mul_one] using (h1.const_mul (-lam)).div_const ε
    have hprod :
        HasDerivAt (fun v ↦ (-lam * (v - uStar) / ε) * gaussKernel lam uStar ε v)
          ((-lam / ε) * gaussKernel lam uStar ε u +
            (-lam * (u - uStar) / ε) * (-lam * (u - uStar) / ε * gaussKernel lam uStar ε u)) u :=
      hlin.mul (hasDerivAt_gaussKernel lam uStar ε u)
    rw [hprod.deriv]; field_simp [hε]; ring

private lemma gaussKernel_eq_exp_neg_mul_sq (lam uStar ε u : ℝ) :
    gaussKernel lam uStar ε u = Real.exp (-(lam / (2 * ε)) * (u - uStar) ^ 2) := by
  rw [gaussKernel_def]; congr 1; ring

/-- Integrability on $\mathbb{R}$ of $|u - u^*|^k$ against `gaussKernel` for $\lambda > 0$ and
$\varepsilon > 0$. -/
theorem integrable_abs_sub_pow_gaussKernel {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (uStar : ℝ) (k : ℕ) :
    Integrable (fun u : ℝ ↦ |u - uStar| ^ k * gaussKernel lam uStar ε u) := by
  have hb : 0 < lam / (2 * ε) := div_pos hlam (mul_pos zero_lt_two hε)
  have h1 : Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-(lam / (2 * ε)) * x ^ 2)) := by
    simpa [rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine (h1.norm.comp_sub_right uStar).congr (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
    gaussKernel_eq_exp_neg_mul_sq]

/-- Integrability on $\mathbb{R}$ of $(u - u^*)^m$ against `gaussKernel` for $\lambda > 0$ and
$\varepsilon > 0$. -/
theorem integrable_sub_pow_gaussKernel {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (uStar : ℝ) (m : ℕ) :
    Integrable (fun u : ℝ ↦ (u - uStar) ^ m * gaussKernel lam uStar ε u) := by
  have hb : 0 < lam / (2 * ε) := div_pos hlam (mul_pos zero_lt_two hε)
  have h1 : Integrable (fun x : ℝ ↦ x ^ m * Real.exp (-(lam / (2 * ε)) * x ^ 2)) := by
    simpa [rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb (s := (m : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) m])
  exact (h1.comp_sub_right uStar).congr
    (Eventually.of_forall fun u ↦ by dsimp only; rw [gaussKernel_eq_exp_neg_mul_sq])

/-- Integrability on $(0, \infty)$ of
$\phi(u) \exp\bigl(-\lambda (u - u^*)^2 / (2 \varepsilon)\bigr)$ for any measurable polynomially
bounded function $\phi$. -/
theorem integrableOn_mul_gaussKernel_Ioi {lam ε uStar : ℝ} {ϕ : ℝ → ℝ}
    (hlam : 0 < lam) (hε : 0 < ε)
    (hϕ_meas : AEStronglyMeasurable ϕ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ_poly : IsPolyBoundedOnIoi ϕ uStar) :
    IntegrableOn (fun u ↦ ϕ u * gaussKernel lam uStar ε u) (Ioi (0 : ℝ)) := by
  rcases hϕ_poly with ⟨C, _, N, hN⟩
  have hdom : IntegrableOn (fun u ↦ C * (|u - uStar| ^ 0 * gaussKernel lam uStar ε u +
      |u - uStar| ^ N * gaussKernel lam uStar ε u)) (Ioi (0 : ℝ)) :=
    (((integrable_abs_sub_pow_gaussKernel hlam hε uStar 0).add
      (integrable_abs_sub_pow_gaussKernel hlam hε uStar N)).const_mul C).integrableOn
  refine Integrable.mono' hdom
    (hϕ_meas.mul (Continuous.aestronglyMeasurable (by unfold gaussKernel; fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos lam uStar ε u), pow_zero]
  nlinarith [hN u hu, gaussKernel_pos lam uStar ε u]

private lemma integral_pow_exp_neg_mul_sq_step {b : ℝ} (hb : 0 < b) (m : ℕ) :
    (∫ x : ℝ, x ^ (m + 2) * Real.exp (-b * x ^ 2)) =
      (((m : ℝ) + 1) / (2 * b)) * ∫ x : ℝ, x ^ m * Real.exp (-b * x ^ 2) := by
  let F : ℝ → ℝ := fun x ↦ -(2 * b)⁻¹ * x ^ (m + 1) * Real.exp (-b * x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt F
      (-(((m : ℝ) + 1) / (2 * b)) * (x ^ m * Real.exp (-b * x ^ 2)) +
        x ^ (m + 2) * Real.exp (-b * x ^ 2)) x := fun x ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ -(2 * b)⁻¹ * y ^ (m + 1))
        (-(2 * b)⁻¹ * (((m + 1 : ℕ) : ℝ) * x ^ m)) x := by
      simpa [mul_assoc] using (hasDerivAt_pow (m + 1) x).const_mul (-(2 * b)⁻¹)
    have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-b * y ^ 2))
        ((-b * (2 * x ^ 1)) * Real.exp (-b * x ^ 2)) x := by
      simpa [mul_comm] using ((hasDerivAt_pow 2 x).const_mul (-b)).exp
    convert hp.mul he using 1
    push_cast; rw [pow_one, pow_succ x m, pow_succ x (m + 1)]; field_simp [hb.ne']; ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have hmul := ((rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb ((m + 1 : ℕ) : ℝ)).trans_tendsto
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (by norm_num : -(1 / 2 : ℝ) < 0)))).const_mul (-(2 * b)⁻¹)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x _
    dsimp only [F]; rw [rpow_natCast]; ring
  have hbot : Tendsto F atBot (𝓝 0) := by
    have hcomp : Tendsto (fun x : ℝ ↦ F (-x)) atTop (𝓝 0) := by
      rw [show (fun x : ℝ ↦ F (-x)) = fun x ↦ (-1 : ℝ) ^ (m + 1) * F x from
        funext fun x ↦ by dsimp only [F]; rw [neg_pow, neg_sq]; ring]
      simpa using htop.const_mul ((-1 : ℝ) ^ (m + 1))
    simpa [Function.comp_def] using hcomp.comp tendsto_neg_atBot_atTop
  have hint1 : Integrable (fun x : ℝ ↦ x ^ m * Real.exp (-b * x ^ 2)) := by
    simpa only [rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb (s := (m : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hint2 : Integrable (fun x : ℝ ↦ x ^ (m + 2) * Real.exp (-b * x ^ 2)) := by
    simpa only [rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb (s := ((m + 2 : ℕ) : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) (m + 2)])
  have hFTC := integral_of_hasDerivAt_of_tendsto hderiv ((hint1.const_mul _).add hint2) hbot htop
  rw [sub_self, integral_add (hint1.const_mul _) hint2, integral_const_mul] at hFTC
  linarith

/-- Zeroth Gaussian moment on $\mathbb{R}$:
$\int_{\mathbb{R}} \exp\bigl(-\lambda (u - u^*)^2 / (2 \varepsilon)\bigr)\,\mathrm{d}u
= \sqrt{2 \pi \varepsilon / \lambda}$. -/
theorem integral_gaussKernel {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (uStar : ℝ) :
    (∫ u : ℝ, gaussKernel lam uStar ε u) = Real.sqrt (2 * Real.pi * ε / lam) := by
  simp_rw [gaussKernel_eq_exp_neg_mul_sq]
  rw [integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-(lam / (2 * ε)) * x ^ 2)) uStar,
    integral_gaussian (lam / (2 * ε))]
  congr 1; field_simp [hlam.ne', hε.ne']

/-- Odd Gaussian moments on $\mathbb{R}$ vanish identically by odd symmetry around $u^*$. -/
theorem integral_sub_pow_gaussKernel_of_odd (lam uStar ε : ℝ) {m : ℕ} (hm : Odd m) :
    (∫ u : ℝ, (u - uStar) ^ m * gaussKernel lam uStar ε u) = 0 := by
  simp_rw [gaussKernel_eq_exp_neg_mul_sq]
  rw [integral_sub_right_eq_self (fun x : ℝ ↦ x ^ m * Real.exp (-(lam / (2 * ε)) * x ^ 2)) uStar]
  let g : ℝ → ℝ := fun x ↦ x ^ m * Real.exp (-(lam / (2 * ε)) * x ^ 2)
  have h1 : (∫ x : ℝ, g (-x)) = ∫ x : ℝ, g x := integral_neg_eq_self g volume
  rw [show (fun x : ℝ ↦ g (-x)) = fun x ↦ -g x from
    funext fun x ↦ by dsimp only [g]; rw [hm.neg_pow, neg_sq, neg_mul], integral_neg] at h1
  change ∫ x : ℝ, g x = 0; linarith

private lemma sqrt_two_pi_eps_div_lam_mul_rpow {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (k : ℕ) :
    (ε / lam) ^ k * Real.sqrt (2 * Real.pi * ε / lam) =
      Real.sqrt (2 * Real.pi / lam ^ (2 * k + 1)) * ε ^ (((2 * k + 1 : ℕ) : ℝ) / 2) := by
  have h1 : Real.sqrt (2 * Real.pi * ε / lam) = Real.sqrt (2 * Real.pi / lam) * Real.sqrt ε := by
    rw [show 2 * Real.pi * ε / lam = (2 * Real.pi / lam) * ε by ring,
      Real.sqrt_mul (by positivity)]
  have h2 : (1 / lam) ^ k * Real.sqrt (2 * Real.pi / lam) =
      Real.sqrt (2 * Real.pi / lam ^ (2 * k + 1)) := by
    rw [(Real.sqrt_sq (by positivity : 0 ≤ (1 / lam) ^ k)).symm, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [one_div_pow, sq, pow_add, pow_mul]
    field_simp [hlam.ne']; ring
  have h3 : ε ^ k * Real.sqrt ε = ε ^ (((2 * k + 1 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← rpow_natCast ε k, ← rpow_add hε]; congr 1; push_cast; ring
  calc
    (ε / lam) ^ k * Real.sqrt (2 * Real.pi * ε / lam) =
        ((1 / lam) ^ k * Real.sqrt (2 * Real.pi / lam)) * (ε ^ k * Real.sqrt ε) := by
      rw [h1, div_eq_mul_one_div, mul_pow]; ring
    _ = Real.sqrt (2 * Real.pi / lam ^ (2 * k + 1)) * ε ^ (((2 * k + 1 : ℕ) : ℝ) / 2) := by
      rw [h2, h3]

/-- Second Gaussian moment on $\mathbb{R}$:
$\int_{\mathbb{R}} (u - u^*)^2 K_\varepsilon(u)\,\mathrm{d}u
= \sqrt{2 \pi / \lambda^3}\,\varepsilon^{3/2}$. -/
theorem integral_sub_sq_gaussKernel {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (uStar : ℝ) :
    (∫ u : ℝ, (u - uStar) ^ 2 * gaussKernel lam uStar ε u) =
      Real.sqrt (2 * Real.pi / lam ^ 3) * ε ^ (3 / 2 : ℝ) := by
  have hb : 0 < lam / (2 * ε) := div_pos hlam (mul_pos zero_lt_two hε)
  simp_rw [gaussKernel_eq_exp_neg_mul_sq]
  rw [integral_sub_right_eq_self (fun x : ℝ ↦ x ^ 2 * Real.exp (-(lam / (2 * ε)) * x ^ 2)) uStar,
    integral_pow_exp_neg_mul_sq_step hb 0]
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, integral_gaussian]
  have hrew : (1 : ℝ) / (2 * (lam / (2 * ε))) * Real.sqrt (Real.pi / (lam / (2 * ε))) =
      (ε / lam) ^ 1 * Real.sqrt (2 * Real.pi * ε / lam) := by
    rw [pow_one]; congr 1 <;> [field_simp [hlam.ne', hε.ne'];
      (congr 1; field_simp [hlam.ne', hε.ne'])]
  rw [hrew, sqrt_two_pi_eps_div_lam_mul_rpow hlam hε 1]; norm_num

/-- Fourth Gaussian moment on $\mathbb{R}$:
$\int_{\mathbb{R}} (u - u^*)^4 K_\varepsilon(u)\,\mathrm{d}u
= 3 \sqrt{2 \pi / \lambda^5}\,\varepsilon^{5/2}$. -/
theorem integral_sub_pow_four_gaussKernel {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (uStar : ℝ) :
    (∫ u : ℝ, (u - uStar) ^ 4 * gaussKernel lam uStar ε u) =
      3 * Real.sqrt (2 * Real.pi / lam ^ 5) * ε ^ (5 / 2 : ℝ) := by
  have hb : 0 < lam / (2 * ε) := div_pos hlam (mul_pos zero_lt_two hε)
  simp_rw [gaussKernel_eq_exp_neg_mul_sq]
  rw [integral_sub_right_eq_self (fun x : ℝ ↦ x ^ 4 * Real.exp (-(lam / (2 * ε)) * x ^ 2)) uStar,
    integral_pow_exp_neg_mul_sq_step hb 2, integral_pow_exp_neg_mul_sq_step hb 0]
  simp only [pow_zero, one_mul, Nat.cast_ofNat, Nat.cast_zero, zero_add, integral_gaussian]
  have h1 : ((2 : ℝ) + 1) / (2 * (lam / (2 * ε))) = 3 * (ε / lam) := by
    field_simp [hlam.ne', hε.ne']; ring
  have h2 : (1 : ℝ) / (2 * (lam / (2 * ε))) = ε / lam := by field_simp [hlam.ne', hε.ne']
  have h3 : Real.pi / (lam / (2 * ε)) = 2 * Real.pi * ε / lam := by field_simp [hlam.ne', hε.ne']
  rw [h1, h2, h3, show 3 * (ε / lam) * (ε / lam * Real.sqrt (2 * Real.pi * ε / lam)) =
      3 * ((ε / lam) ^ 2 * Real.sqrt (2 * Real.pi * ε / lam)) by ring,
    sqrt_two_pi_eps_div_lam_mul_rpow hlam hε 2, ← mul_assoc]; norm_num

/-- Sixth Gaussian moment on $\mathbb{R}$:
$\int_{\mathbb{R}} (u - u^*)^6 K_\varepsilon(u)\,\mathrm{d}u
= 15 \sqrt{2 \pi / \lambda^7}\,\varepsilon^{7/2}$. -/
theorem integral_sub_pow_six_gaussKernel {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (uStar : ℝ) :
    (∫ u : ℝ, (u - uStar) ^ 6 * gaussKernel lam uStar ε u) =
      15 * Real.sqrt (2 * Real.pi / lam ^ 7) * ε ^ (7 / 2 : ℝ) := by
  have hb : 0 < lam / (2 * ε) := div_pos hlam (mul_pos zero_lt_two hε)
  simp_rw [gaussKernel_eq_exp_neg_mul_sq]
  rw [integral_sub_right_eq_self (fun x : ℝ ↦ x ^ 6 * Real.exp (-(lam / (2 * ε)) * x ^ 2)) uStar,
    integral_pow_exp_neg_mul_sq_step hb 4, integral_pow_exp_neg_mul_sq_step hb 2,
    integral_pow_exp_neg_mul_sq_step hb 0]
  simp only [pow_zero, one_mul, Nat.cast_ofNat, Nat.cast_zero, zero_add, integral_gaussian]
  have h0 : ((4 : ℝ) + 1) / (2 * (lam / (2 * ε))) = 5 * (ε / lam) := by
    field_simp [hlam.ne', hε.ne']; ring
  have h1 : ((2 : ℝ) + 1) / (2 * (lam / (2 * ε))) = 3 * (ε / lam) := by
    field_simp [hlam.ne', hε.ne']; ring
  have h2 : (1 : ℝ) / (2 * (lam / (2 * ε))) = ε / lam := by field_simp [hlam.ne', hε.ne']
  have h3 : Real.pi / (lam / (2 * ε)) = 2 * Real.pi * ε / lam := by field_simp [hlam.ne', hε.ne']
  rw [h0, h1, h2, h3, show 5 * (ε / lam) * (3 * (ε / lam) * (ε / lam *
      Real.sqrt (2 * Real.pi * ε / lam))) =
      15 * ((ε / lam) ^ 3 * Real.sqrt (2 * Real.pi * ε / lam)) by ring,
    sqrt_two_pi_eps_div_lam_mul_rpow hlam hε 3, ← mul_assoc]; norm_num

/-- Exact $\varepsilon^{(k + 1) / 2}$ scaling law for absolute Gaussian moments
$\int_{\mathbb{R}} |u - u^*|^k K_\varepsilon(u)\,\mathrm{d}u$. -/
theorem exists_integral_abs_sub_pow_gaussKernel {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    ∃ C > 0, ∀ (uStar : ℝ) {ε : ℝ}, 0 < ε →
      (∫ u : ℝ, |u - uStar| ^ k * gaussKernel lam uStar ε u) = C * ε ^ (((k : ℝ) + 1) / 2) := by
  let g : ℝ → ℝ := fun y ↦ |y| ^ k * Real.exp (-(lam / 2) * y ^ 2)
  have hg_int : Integrable g := (integrable_abs_sub_pow_gaussKernel hlam zero_lt_one 0 k).congr
    (Eventually.of_forall fun y ↦ by
      dsimp only [g]; rw [gaussKernel_def, sub_zero]; congr 2; ring)
  have hg_pos : 0 < ∫ y : ℝ, g y := by
    have hmin : ∀ y ∈ Icc (1 : ℝ) 2, Real.exp (-(2 * lam)) ≤ g y := fun y hy ↦ by
      have hy1 : 1 ≤ |y| := by linarith [hy.1, le_abs_self y]
      have hsq : y ^ 2 ≤ 4 := by nlinarith [hy.1, hy.2]
      have hexp : Real.exp (-(2 * lam)) ≤ Real.exp (-(lam / 2) * y ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hp : 1 ≤ |y| ^ k := one_le_pow₀ hy1
      dsimp only [g]
      calc
        Real.exp (-(2 * lam)) = 1 * Real.exp (-(2 * lam)) := (one_mul _).symm
        _ ≤ |y| ^ k * Real.exp (-(lam / 2) * y ^ 2) :=
          mul_le_mul hp hexp (Real.exp_pos _).le (by positivity)
    have hIcc : 0 < ∫ y in Icc (1 : ℝ) 2, g y := by
      have hle := setIntegral_mono_on (integrableOn_const (by simp)) hg_int.integrableOn
        measurableSet_Icc hmin
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2),
        smul_eq_mul] at hle
      linarith [Real.exp_pos (-(2 * lam))]
    exact lt_of_lt_of_le hIcc (setIntegral_le_integral hg_int
      (Eventually.of_forall fun _ ↦ by positivity))
  refine ⟨∫ y : ℝ, g y, hg_pos, fun uStar ε hε ↦ ?_⟩
  have hs_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  simp_rw [gaussKernel_eq_exp_neg_mul_sq]
  rw [integral_sub_right_eq_self
    (fun x : ℝ ↦ |x| ^ k * Real.exp (-(lam / (2 * ε)) * x ^ 2)) uStar]
  have hchg := Measure.integral_comp_mul_left g (Real.sqrt ε)⁻¹
  rw [inv_inv, abs_of_pos hs_pos, smul_eq_mul] at hchg
  have hcongr : (fun x : ℝ ↦ |x| ^ k * Real.exp (-(lam / (2 * ε)) * x ^ 2)) =
      fun x ↦ (Real.sqrt ε) ^ k * g ((Real.sqrt ε)⁻¹ * x) := funext fun x ↦ by
    dsimp only [g]
    have hkx : (Real.sqrt ε) ^ k * ((Real.sqrt ε) ^ k)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero k hs_pos.ne')
    have hk_eq : (Real.sqrt ε) ^ k * |(Real.sqrt ε)⁻¹ * x| ^ k = |x| ^ k := by
      rw [abs_mul, abs_inv, abs_of_pos hs_pos, mul_pow, inv_pow, ← mul_assoc, hkx, one_mul]
    rw [← mul_assoc, hk_eq]
    congr 2; rw [mul_pow, inv_pow, Real.sq_sqrt hε.le]; field_simp [hε.ne']
  rw [hcongr, integral_const_mul, hchg]
  have hrpow : (Real.sqrt ε) ^ k * Real.sqrt ε = ε ^ (((k : ℝ) + 1) / 2) := by
    rw [← rpow_natCast (Real.sqrt ε) k, Real.sqrt_eq_rpow, ← rpow_mul hε.le, ← rpow_add hε]
    congr 1; ring
  rw [← mul_assoc, hrpow, mul_comm]

/-- Exponentially small exterior tail bound: for $\lambda > 0$, $\delta > 0$, and any measurable
function $\phi$ with $|\phi(u)| \le C (1 + |u - u^*|^N)$ on $\{u \mid \delta \le |u - u^*|\}$, the
integral of $|\phi(u)| K_\varepsilon(u)$ over $\{u \mid \delta \le |u - u^*|\}$ is exponentially
small as $\varepsilon \to 0^+$. -/
theorem isExpSmall_integral_exterior_gaussKernel {lam δ C : ℝ} {N : ℕ} {ϕ : ℝ → ℝ} (uStar : ℝ)
    (hlam : 0 < lam) (hδ : 0 < δ)
    (hϕ_meas : AEStronglyMeasurable ϕ (volume.restrict {u : ℝ | δ ≤ |u - uStar|}))
    (hϕ_bound : ∀ u, δ ≤ |u - uStar| → |ϕ u| ≤ C * (1 + |u - uStar| ^ N)) :
    IsExpSmall (fun ε ↦ ∫ u in {u : ℝ | δ ≤ |u - uStar|}, |ϕ u| * gaussKernel lam uStar ε u) := by
  let S : Set ℝ := {u : ℝ | δ ≤ |u - uStar|}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_integral_abs_sub_pow_gaussKernel hlam 0
  obtain ⟨Mₙ, hMₙ_pos, hMₙ⟩ := exists_integral_abs_sub_pow_gaussKernel hlam N
  let C' : ℝ := max C 0 + 1
  have hC'_pos : 0 < C' := by positivity
  let K' : ℝ :=
    C' * (M₀ * (2 : ℝ) ^ ((((0 : ℕ) : ℝ) + 1) / 2) + Mₙ * (2 : ℝ) ^ (((N : ℝ) + 1) / 2))
  let c : ℝ := lam * δ ^ 2 / 4
  refine ⟨K', by positivity, c, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε ⟨hε_pos, hε_le1⟩
  have h2ε_pos : 0 < 2 * ε := by linarith
  have hpt : ∀ u ∈ S, |ϕ u| * gaussKernel lam uStar ε u ≤ Real.exp (-c / ε) *
      (C' * (|u - uStar| ^ 0 * gaussKernel lam uStar (2 * ε) u +
        |u - uStar| ^ N * gaussKernel lam uStar (2 * ε) u)) := fun u hu ↦ by
    have hδ_sq : δ ^ 2 ≤ (u - uStar) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hδ])
    have hexp_le :
        gaussKernel lam uStar ε u ≤ Real.exp (-c / ε) * gaussKernel lam uStar (2 * ε) u := by
      rw [gaussKernel_def, gaussKernel_def, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hdiff : (-c / ε + -lam * (u - uStar) ^ 2 / (2 * (2 * ε))) -
          (-lam * (u - uStar) ^ 2 / (2 * ε)) = lam * ((u - uStar) ^ 2 - δ ^ 2) / (4 * ε) := by
        dsimp only [c]; field_simp [hε_pos.ne']; ring
      have hnn : 0 ≤ lam * ((u - uStar) ^ 2 - δ ^ 2) / (4 * ε) :=
        div_nonneg (mul_nonneg hlam.le (sub_nonneg.mpr hδ_sq)) (by positivity)
      linarith
    have hϕ_le : |ϕ u| ≤ C' * (1 + |u - uStar| ^ N) :=
      (hϕ_bound u hu).trans (mul_le_mul_of_nonneg_right
        (by dsimp only [C']; linarith [le_max_left C 0]) (by positivity))
    calc
      |ϕ u| * gaussKernel lam uStar ε u ≤
          (C' * (1 + |u - uStar| ^ N)) * (Real.exp (-c / ε) * gaussKernel lam uStar (2 * ε) u) :=
        mul_le_mul hϕ_le hexp_le (gaussKernel_pos _ _ _ _).le (by positivity)
      _ = Real.exp (-c / ε) * (C' * (|u - uStar| ^ 0 * gaussKernel lam uStar (2 * ε) u +
            |u - uStar| ^ N * gaussKernel lam uStar (2 * ε) u)) := by rw [pow_zero]; ring
  have hmaj_int : Integrable (fun u : ℝ ↦ Real.exp (-c / ε) *
      (C' * (|u - uStar| ^ 0 * gaussKernel lam uStar (2 * ε) u +
        |u - uStar| ^ N * gaussKernel lam uStar (2 * ε) u))) :=
    (((integrable_abs_sub_pow_gaussKernel hlam h2ε_pos uStar 0).add
      (integrable_abs_sub_pow_gaussKernel hlam h2ε_pos uStar N)).const_mul C').const_mul _
  have hlhs_int : IntegrableOn (fun u ↦ |ϕ u| * gaussKernel lam uStar ε u) S := by
    refine Integrable.mono' hmaj_int.integrableOn
      (hϕ_meas.norm.mul (Continuous.aestronglyMeasurable (by unfold gaussKernel; fun_prop))) ?_
    filter_upwards [ae_restrict_mem hS_meas] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (gaussKernel_pos _ _ _ _).le)]
    exact hpt u hu
  rw [abs_of_nonneg (setIntegral_nonneg hS_meas fun u _ ↦
    mul_nonneg (abs_nonneg _) (gaussKernel_pos _ _ _ _).le)]
  refine ((setIntegral_mono_on hlhs_int hmaj_int.integrableOn hS_meas hpt).trans
    (setIntegral_le_integral hmaj_int (Eventually.of_forall fun u ↦ by
      have := (gaussKernel_pos lam uStar (2 * ε) u).le; positivity))).trans ?_
  rw [integral_const_mul, integral_const_mul,
    integral_add (integrable_abs_sub_pow_gaussKernel hlam h2ε_pos uStar 0)
      (integrable_abs_sub_pow_gaussKernel hlam h2ε_pos uStar N),
    hM₀ uStar h2ε_pos, hMₙ uStar h2ε_pos]
  have hr₀ : (2 * ε) ^ ((((0 : ℕ) : ℝ) + 1) / 2) ≤ (2 : ℝ) ^ ((((0 : ℕ) : ℝ) + 1) / 2) :=
    rpow_le_rpow h2ε_pos.le (by linarith) (by positivity)
  have hrₙ : (2 * ε) ^ (((N : ℝ) + 1) / 2) ≤ (2 : ℝ) ^ (((N : ℝ) + 1) / 2) :=
    rpow_le_rpow h2ε_pos.le (by linarith) (by positivity)
  have hsum : C' * (M₀ * (2 * ε) ^ ((((0 : ℕ) : ℝ) + 1) / 2) +
      Mₙ * (2 * ε) ^ (((N : ℝ) + 1) / 2)) ≤ K' := by dsimp only [K']; gcongr
  nlinarith [Real.exp_pos (-c / ε)]

/-- Exponentially small difference between Gaussian moments on $(0, \infty)$ and on $\mathbb{R}$
when $u^* > 0$. -/
theorem isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel {lam uStar : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (m : ℕ) :
    IsExpSmall (fun ε ↦
      (∫ u in Ioi (0 : ℝ), (u - uStar) ^ m * gaussKernel lam uStar ε u) -
        ∫ u : ℝ, (u - uStar) ^ m * gaussKernel lam uStar ε u) := by
  have hS_meas : MeasurableSet {u : ℝ | uStar ≤ |u - uStar|} :=
    measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable
  have htail := isExpSmall_integral_exterior_gaussKernel (C := 1) (N := m)
    (ϕ := fun u ↦ (u - uStar) ^ m) uStar hlam huStar
    (Continuous.aestronglyMeasurable (by fun_prop)) fun u _ ↦ by
      rw [abs_pow, one_mul]; linarith [pow_nonneg (abs_nonneg (u - uStar)) m]
  refine htail.of_abs_le ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (integrable_sub_pow_gaussKernel hlam hε uStar m)
  rw [compl_Ioi] at hsplit
  rw [show (∫ u in Ioi (0 : ℝ), (u - uStar) ^ m * gaussKernel lam uStar ε u) -
      (∫ u : ℝ, (u - uStar) ^ m * gaussKernel lam uStar ε u) =
      -(∫ u in Iic (0 : ℝ), (u - uStar) ^ m * gaussKernel lam uStar ε u) by linarith, abs_neg]
  have hsub_set : Iic (0 : ℝ) ⊆ {u : ℝ | uStar ≤ |u - uStar|} := fun u (hu : u ≤ 0) ↦ by
    change uStar ≤ |u - uStar|; rw [abs_of_neg (by linarith)]; linarith
  have hmaj_int : IntegrableOn (fun u ↦ |(u - uStar) ^ m| * gaussKernel lam uStar ε u)
      {u : ℝ | uStar ≤ |u - uStar|} := by
    simpa [abs_pow] using (integrable_abs_sub_pow_gaussKernel hlam hε uStar m).integrableOn
  rw [abs_of_nonneg (setIntegral_nonneg hS_meas fun u _ ↦
    mul_nonneg (abs_nonneg _) (gaussKernel_pos _ _ _ _).le), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [setIntegral_congr_fun (g := fun u ↦ |(u - uStar) ^ m| * gaussKernel lam uStar ε u)
    measurableSet_Iic fun u _ ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos _ _ _ _)]]
  refine setIntegral_mono_set hmaj_int
    (Eventually.of_forall fun u ↦ mul_nonneg (abs_nonneg _) (gaussKernel_pos _ _ _ _).le)
    hsub_set.eventuallySubset

/-! ### Jet-Laplace Asymptotic Theorems on $(0, \infty)$ -/

private lemma exists_taylor_lagrange_bound_Ioo {ϕ : ℝ → ℝ} {uStar : ℝ} {n : ℕ}
    (huStar : 0 < uStar) (hϕ : ContDiffAt ℝ ((n + 1 : ℕ)) ϕ uStar) :
    ∃ δ > 0, δ < uStar ∧ ∃ M ≥ 0, ∀ u, |u - uStar| < δ →
      |ϕ u - ∑ k ∈ Finset.range (n + 1),
          ((k ! : ℝ)⁻¹ * iteratedDeriv k ϕ uStar) * (u - uStar) ^ k| ≤
        M * |u - uStar| ^ (n + 1) := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hϕ.contDiffOn (m := (n + 1 : ℕ)) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let δ : ℝ := min (r / 2) (uStar / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos huStar)
  have hδ_lt : δ < uStar := (min_le_right _ _).trans_lt (half_lt_self huStar)
  have hIcc_sub : Icc (uStar - δ) (uStar + δ) ⊆ Metric.ball uStar r := fun u hu ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcd_ball : ContDiffOn ℝ (n + 1 : ℕ) ϕ (Metric.ball uStar r) := hU_cd.mono hr_sub
  have hcont_deriv : ContinuousOn (iteratedDeriv (n + 1) ϕ) (Icc (uStar - δ) (uStar + δ)) := by
    refine ((hcd_ball.continuousOn_iteratedDerivWithin (m := n + 1) le_rfl
      Metric.isOpen_ball.uniqueDiffOn).mono hIcc_sub).congr fun y hy ↦ ?_
    exact (iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
      (hcd_ball.contDiffAt (Metric.isOpen_ball.mem_nhds (hIcc_sub hy))) (hIcc_sub hy)).symm
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_deriv
  let M : ℝ := max B 0 / (n + 1)!
  refine ⟨δ, hδ_pos, hδ_lt, M, by positivity, fun u hu ↦ ?_⟩
  rcases eq_or_ne u uStar with rfl | hne
  · have hsum : (∑ k ∈ Finset.range (n + 1),
        ((k ! : ℝ)⁻¹ * iteratedDeriv k ϕ u) * (u - u) ^ k) = ϕ u := by
      have h0 := taylorWithinEval_self ϕ n univ u
      rw [taylor_within_apply] at h0
      refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) h0
      rw [smul_eq_mul, iteratedDerivWithin_univ]; ring
    rw [hsum, sub_self]; simp
  · rw [abs_lt] at hu
    have huIcc_sub : uIcc uStar u ⊆ Icc (uStar - δ) (uStar + δ) :=
      uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (x := u) (x₀ := uStar)
      hne.symm (hcd_ball.mono (huIcc_sub.trans hIcc_sub))
    have hpoly : taylorWithinEval ϕ n (uIcc uStar u) uStar u =
        ∑ k ∈ Finset.range (n + 1),
          ((k ! : ℝ)⁻¹ * iteratedDeriv k ϕ uStar) * (u - uStar) ^ k := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne.symm)
        (hϕ.of_le (by norm_cast; exact (Finset.mem_range.mp hk).le)) left_mem_uIcc]
      ring
    rw [← hpoly, hrem, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have hM_eq : M * |u - uStar| ^ (n + 1) = max B 0 * |u - uStar| ^ (n + 1) / (n + 1)! := by
      dsimp only [M]; ring
    rw [hM_eq]
    have hBξ : |iteratedDeriv (n + 1) ϕ ξ| ≤ max B 0 :=
      (hB ξ (huIcc_sub (uIoo_subset_uIcc_self hξ))).trans (le_max_left B 0)
    gcongr

private lemma isBigO_integral_Ioi_of_taylor_zero {lam uStar : ℝ} {ϕ : ℝ → ℝ} {m : ℕ}
    (hlam : 0 < lam)
    (hϕ_meas : AEStronglyMeasurable ϕ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ_poly : IsPolyBoundedOnIoi ϕ uStar)
    (hloc : ∃ δ > 0, δ < uStar ∧ ∃ M ≥ 0, ∀ u, |u - uStar| < δ → |ϕ u| ≤ M * |u - uStar| ^ m) :
    (fun ε ↦ ∫ u in Ioi (0 : ℝ), ϕ u * gaussKernel lam uStar ε u) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ (((m : ℝ) + 1) / 2)) := by
  rcases hloc with ⟨δ, hδ_pos, hδ_lt, M, hM_nn, hM_bound⟩
  rcases hϕ_poly with ⟨Cp, hCp_nn, Np, hNp_bound⟩
  let B : Set ℝ := {u : ℝ | |u - uStar| < δ}
  let E : Set ℝ := Ioi (0 : ℝ) \ B
  let S : Set ℝ := {u : ℝ | δ ≤ |u - uStar|}
  have hB_meas : MeasurableSet B :=
    measurableSet_lt (continuous_id.sub continuous_const).abs.measurable measurable_const
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable
  have hB_sub : B ⊆ Ioi (0 : ℝ) := fun u (hu : |u - uStar| < δ) ↦ by
    rw [abs_lt] at hu; exact show 0 < u by linarith
  have hE_sub_S : E ⊆ S := fun u ⟨_, huB⟩ ↦ show δ ≤ |u - uStar| from not_lt.mp huB
  let ψ : ℝ → ℝ := S.indicator (fun u ↦ (Ioi (0 : ℝ)).indicator ϕ u)
  have hψ_meas : AEStronglyMeasurable ψ (volume.restrict S) :=
    (((aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hϕ_meas).indicator
      hS_meas).restrict
  have hψ_bound : ∀ u, δ ≤ |u - uStar| → |ψ u| ≤ Cp * (1 + |u - uStar| ^ Np) := fun u huS ↦ by
    dsimp only [ψ]; rw [indicator_of_mem huS]
    by_cases hu0 : u ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hu0]; exact hNp_bound u hu0
    · rw [indicator_of_notMem hu0, abs_zero]; positivity
  have htail_bigO := (isExpSmall_integral_exterior_gaussKernel uStar hlam hδ_pos hψ_meas
    hψ_bound).isBigO_rpow (((m : ℝ) + 1) / 2)
  obtain ⟨Cm, _, hCm_eq⟩ := exists_integral_abs_sub_pow_gaussKernel hlam m
  have hinner_bigO : (fun ε ↦ ∫ u in B, ϕ u * gaussKernel lam uStar ε u) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ (((m : ℝ) + 1) / 2)) := by
    refine IsBigO.of_bound (M * Cm) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hε _)]
    have hmaj := integrable_abs_sub_pow_gaussKernel hlam hε uStar m
    calc
      |∫ u in B, ϕ u * gaussKernel lam uStar ε u| ≤
          ∫ u in B, M * (|u - uStar| ^ m * gaussKernel lam uStar ε u) :=
        (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on
          (((integrableOn_mul_gaussKernel_Ioi hlam hε hϕ_meas
            ⟨Cp, hCp_nn, Np, hNp_bound⟩).mono_set hB_sub).norm)
          (hmaj.const_mul M).integrableOn hB_meas fun u hu ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos _ _ _ _), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hM_bound u hu) (gaussKernel_pos _ _ _ _).le
      _ ≤ ∫ u : ℝ, M * (|u - uStar| ^ m * gaussKernel lam uStar ε u) :=
        setIntegral_le_integral (hmaj.const_mul M) (Eventually.of_forall fun u ↦
          mul_nonneg hM_nn (mul_nonneg (by positivity) (gaussKernel_pos _ _ _ _).le))
      _ = M * Cm * ε ^ (((m : ℝ) + 1) / 2) := by
        rw [integral_const_mul, hCm_eq uStar hε, mul_assoc]
  have hout_bigO : (fun ε ↦ ∫ u in E, ϕ u * gaussKernel lam uStar ε u) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ (((m : ℝ) + 1) / 2)) := by
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) htail_bigO
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (setIntegral_nonneg hS_meas fun u _ ↦
        mul_nonneg (abs_nonneg _) (gaussKernel_pos _ _ _ _).le)]
    have hψ_int : IntegrableOn (fun u ↦ |ψ u| * gaussKernel lam uStar ε u) S := by
      have hdom : IntegrableOn (fun u ↦ Cp * (|u - uStar| ^ 0 * gaussKernel lam uStar ε u +
          |u - uStar| ^ Np * gaussKernel lam uStar ε u)) S :=
        (((integrable_abs_sub_pow_gaussKernel hlam hε uStar 0).add
          (integrable_abs_sub_pow_gaussKernel hlam hε uStar Np)).const_mul Cp).integrableOn
      refine Integrable.mono' hdom
        (hψ_meas.norm.mul (Continuous.aestronglyMeasurable (by unfold gaussKernel; fun_prop))) ?_
      filter_upwards [ae_restrict_mem hS_meas] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (gaussKernel_pos _ _ _ _).le),
        pow_zero]
      nlinarith [hψ_bound u hu, gaussKernel_pos lam uStar ε u]
    have hE_meas : MeasurableSet E := measurableSet_Ioi.diff hB_meas
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [setIntegral_congr_fun (g := fun u ↦ |ψ u| * gaussKernel lam uStar ε u) hE_meas fun u hu ↦ by
      dsimp only [ψ]
      rw [indicator_of_mem (hE_sub_S hu), indicator_of_mem hu.1, Real.norm_eq_abs, abs_mul,
        abs_of_pos (gaussKernel_pos _ _ _ _)]]
    exact setIntegral_mono_set hψ_int
      (Eventually.of_forall fun u ↦ mul_nonneg (abs_nonneg _) (gaussKernel_pos _ _ _ _).le)
      hE_sub_S.eventuallySubset
  refine (hinner_bigO.add hout_bigO).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hint := integrableOn_mul_gaussKernel_Ioi hlam hε hϕ_meas ⟨Cp, hCp_nn, Np, hNp_bound⟩
  have hdisj : Disjoint B E := disjoint_sdiff_self_right
  have hunion : B ∪ E = Ioi (0 : ℝ) := union_sdiff_cancel hB_sub
  change (∫ u in B, ϕ u * gaussKernel lam uStar ε u) +
      (∫ u in E, ϕ u * gaussKernel lam uStar ε u) =
    ∫ u in Ioi (0 : ℝ), ϕ u * gaussKernel lam uStar ε u
  rw [← setIntegral_union hdisj (measurableSet_Ioi.diff hB_meas)
    (hint.mono_set hB_sub) (hint.mono_set Set.sdiff_subset), hunion]

private lemma isBigO_rpow_mul_of_isBigO {f : ℝ → ℝ} {p q : ℝ}
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ q)) (hpq : p + q = 1) :
    (fun ε ↦ ε ^ p * f ε) =O[𝓝[>] (0 : ℝ)] id :=
  ((isBigO_refl (fun ε : ℝ ↦ ε ^ p) _).mul hf).congr' EventuallyEq.rfl (by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← rpow_add hε, hpq, rpow_one, id])

private lemma isBigO_integral_Ioi_of_poly_sub {lam uStar p : ℝ} {ϕ P A : ℝ → ℝ}
    (hlam : 0 < lam)
    (hϕ_meas : AEStronglyMeasurable ϕ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ_poly : IsPolyBoundedOnIoi ϕ uStar)
    (hP_meas : AEStronglyMeasurable P (volume.restrict (Ioi (0 : ℝ))))
    (hP_poly : IsPolyBoundedOnIoi P uStar)
    (hR_bigO : (fun ε ↦ ∫ u in Ioi (0 : ℝ), (ϕ u - P u) * gaussKernel lam uStar ε u) =O[𝓝[>] 0]
      (fun ε ↦ ε ^ p))
    (hP_exp : IsExpSmall (fun ε ↦ (∫ u in Ioi (0 : ℝ), P u * gaussKernel lam uStar ε u) - A ε)) :
    (fun ε ↦ (∫ u in Ioi (0 : ℝ), ϕ u * gaussKernel lam uStar ε u) - A ε) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ p) := by
  refine (hR_bigO.add (hP_exp.isBigO_rpow p)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hRP : (∫ u in Ioi (0 : ℝ), (ϕ u - P u) * gaussKernel lam uStar ε u) =
      (∫ u in Ioi (0 : ℝ), ϕ u * gaussKernel lam uStar ε u) -
        ∫ u in Ioi (0 : ℝ), P u * gaussKernel lam uStar ε u := by
    rw [← integral_sub (integrableOn_mul_gaussKernel_Ioi hlam hε hϕ_meas hϕ_poly)
      (integrableOn_mul_gaussKernel_Ioi hlam hε hP_meas hP_poly)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ sub_mul _ _ _
  rw [hRP]; ring

private lemma laplace_single_jet_two {lam uStar : ℝ} {ϕ : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hϕ_cd : ContDiffAt ℝ 2 ϕ uStar)
    (hϕ_meas : AEStronglyMeasurable ϕ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ_poly : IsPolyBoundedOnIoi ϕ uStar) :
    (fun ε ↦ (∫ u in Ioi (0 : ℝ), ϕ u * gaussKernel lam uStar ε u) -
        Real.sqrt (2 * Real.pi * ε / lam) * ϕ uStar) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ (3 / 2 : ℝ)) := by
  let P : ℝ → ℝ := fun u ↦ ϕ uStar + iteratedDeriv 1 ϕ uStar * (u - uStar) ^ 1
  let R : ℝ → ℝ := fun u ↦ ϕ u - P u
  have hP_meas : AEStronglyMeasurable P (volume.restrict (Ioi (0 : ℝ))) :=
    Continuous.aestronglyMeasurable (by unfold P; fun_prop)
  have hP_poly : IsPolyBoundedOnIoi P uStar :=
    (IsPolyBoundedOnIoi.const _ _).add
      (IsPolyBoundedOnIoi.const_mul _ (IsPolyBoundedOnIoi.sub_pow 1 uStar))
  have hR_loc : ∃ δ > 0, δ < uStar ∧ ∃ M ≥ 0, ∀ u, |u - uStar| < δ →
      |R u| ≤ M * |u - uStar| ^ 2 := by
    obtain ⟨δ, hδ, hδu, M, hM, hb⟩ := exists_taylor_lagrange_bound_Ioo (n := 1) huStar hϕ_cd
    exact ⟨δ, hδ, hδu, M, hM, fun u hu ↦ by
      convert hb u hu using 2; simp [Finset.sum_range_succ, P, R]⟩
  have hR_bigO : (fun ε ↦ ∫ u in Ioi (0 : ℝ), R u * gaussKernel lam uStar ε u) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ (3 / 2 : ℝ)) := by
    simpa [show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num] using
      isBigO_integral_Ioi_of_taylor_zero hlam (hϕ_meas.sub hP_meas)
        (hϕ_poly.sub hP_poly) hR_loc
  have hP_exp : IsExpSmall (fun ε ↦ (∫ u in Ioi (0 : ℝ), P u * gaussKernel lam uStar ε u) -
      Real.sqrt (2 * Real.pi * ε / lam) * ϕ uStar) := by
    refine (((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 0).const_mul
      (ϕ uStar)).add
      ((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 1).const_mul
        (iteratedDeriv 1 ϕ uStar))).congr ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hi0 := (integrable_sub_pow_gaussKernel hlam hε uStar 0).integrableOn (s := Ioi (0 : ℝ))
    have hi1 := (integrable_sub_pow_gaussKernel hlam hε uStar 1).integrableOn (s := Ioi (0 : ℝ))
    rw [show (fun u ↦ P u * gaussKernel lam uStar ε u) =
        fun u ↦ ϕ uStar * ((u - uStar) ^ 0 * gaussKernel lam uStar ε u) +
          iteratedDeriv 1 ϕ uStar * ((u - uStar) ^ 1 * gaussKernel lam uStar ε u) from
      funext fun u ↦ by dsimp only [P]; rw [pow_zero]; ring,
      integral_add (hi0.const_mul _) (hi1.const_mul _), integral_const_mul, integral_const_mul,
      show (∫ u : ℝ, (u - uStar) ^ 0 * gaussKernel lam uStar ε u) =
        Real.sqrt (2 * Real.pi * ε / lam) by
          simpa [pow_zero] using integral_gaussKernel hlam hε uStar,
      integral_sub_pow_gaussKernel_of_odd lam uStar ε odd_one]; ring
  exact isBigO_integral_Ioi_of_poly_sub hlam hϕ_meas hϕ_poly hP_meas hP_poly hR_bigO hP_exp

private lemma laplace_single_jet_four {lam uStar : ℝ} {ϕ : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hϕ_cd : ContDiffAt ℝ 4 ϕ uStar)
    (hϕ_meas : AEStronglyMeasurable ϕ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ_poly : IsPolyBoundedOnIoi ϕ uStar) (hϕ0 : ϕ uStar = 0) :
    (fun ε ↦ (∫ u in Ioi (0 : ℝ), ϕ u * gaussKernel lam uStar ε u) -
        Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ϕ uStar / 2) *
          ε ^ (3 / 2 : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (5 / 2 : ℝ)) := by
  let P : ℝ → ℝ := fun u ↦ (iteratedDeriv 1 ϕ uStar * (u - uStar) ^ 1 +
    (iteratedDeriv 2 ϕ uStar / 2) * (u - uStar) ^ 2) +
    (iteratedDeriv 3 ϕ uStar / 6) * (u - uStar) ^ 3
  let R : ℝ → ℝ := fun u ↦ ϕ u - P u
  have hP_meas : AEStronglyMeasurable P (volume.restrict (Ioi (0 : ℝ))) :=
    Continuous.aestronglyMeasurable (by unfold P; fun_prop)
  have hP_poly : IsPolyBoundedOnIoi P uStar :=
    ((IsPolyBoundedOnIoi.const_mul _ (IsPolyBoundedOnIoi.sub_pow 1 uStar)).add
      (IsPolyBoundedOnIoi.const_mul _ (IsPolyBoundedOnIoi.sub_pow 2 uStar))).add
      (IsPolyBoundedOnIoi.const_mul _ (IsPolyBoundedOnIoi.sub_pow 3 uStar))
  have hR_loc : ∃ δ > 0, δ < uStar ∧ ∃ M ≥ 0, ∀ u, |u - uStar| < δ →
      |R u| ≤ M * |u - uStar| ^ 4 := by
    obtain ⟨δ, hδ, hδu, M, hM, hb⟩ := exists_taylor_lagrange_bound_Ioo (n := 3) huStar hϕ_cd
    exact ⟨δ, hδ, hδu, M, hM, fun u hu ↦ by
      convert hb u hu using 2; simp [Finset.sum_range_succ, Nat.factorial, hϕ0, P, R]; ring⟩
  have hR_bigO : (fun ε ↦ ∫ u in Ioi (0 : ℝ), R u * gaussKernel lam uStar ε u) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ (5 / 2 : ℝ)) := by
    simpa [show ((4 : ℝ) + 1) / 2 = 5 / 2 by norm_num] using
      isBigO_integral_Ioi_of_taylor_zero hlam (hϕ_meas.sub hP_meas)
        (hϕ_poly.sub hP_poly) hR_loc
  have hP_exp : IsExpSmall (fun ε ↦ (∫ u in Ioi (0 : ℝ), P u * gaussKernel lam uStar ε u) -
      Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ϕ uStar / 2) * ε ^ (3 / 2 : ℝ)) := by
    refine ((((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 1).const_mul
      (iteratedDeriv 1 ϕ uStar)).add
      ((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 2).const_mul
        (iteratedDeriv 2 ϕ uStar / 2))).add
      ((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 3).const_mul
        (iteratedDeriv 3 ϕ uStar / 6))).congr ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hi1 := (integrable_sub_pow_gaussKernel hlam hε uStar 1).integrableOn (s := Ioi (0 : ℝ))
    have hi2 := (integrable_sub_pow_gaussKernel hlam hε uStar 2).integrableOn (s := Ioi (0 : ℝ))
    have hi3 := (integrable_sub_pow_gaussKernel hlam hε uStar 3).integrableOn (s := Ioi (0 : ℝ))
    have h12 : IntegrableOn (fun u ↦
        iteratedDeriv 1 ϕ uStar * ((u - uStar) ^ 1 * gaussKernel lam uStar ε u) +
        (iteratedDeriv 2 ϕ uStar / 2) * ((u - uStar) ^ 2 * gaussKernel lam uStar ε u))
        (Ioi (0 : ℝ)) := (hi1.const_mul _).add (hi2.const_mul _)
    have hP_split : (∫ u in Ioi (0 : ℝ), P u * gaussKernel lam uStar ε u) =
        iteratedDeriv 1 ϕ uStar *
            (∫ u in Ioi (0 : ℝ), (u - uStar) ^ 1 * gaussKernel lam uStar ε u) +
          (iteratedDeriv 2 ϕ uStar / 2) *
            (∫ u in Ioi (0 : ℝ), (u - uStar) ^ 2 * gaussKernel lam uStar ε u) +
          (iteratedDeriv 3 ϕ uStar / 6) *
            (∫ u in Ioi (0 : ℝ), (u - uStar) ^ 3 * gaussKernel lam uStar ε u) := by
      have hcongr : (fun u ↦ P u * gaussKernel lam uStar ε u) =
          fun u ↦ (iteratedDeriv 1 ϕ uStar * ((u - uStar) ^ 1 * gaussKernel lam uStar ε u) +
            (iteratedDeriv 2 ϕ uStar / 2) * ((u - uStar) ^ 2 * gaussKernel lam uStar ε u)) +
            (iteratedDeriv 3 ϕ uStar / 6) * ((u - uStar) ^ 3 * gaussKernel lam uStar ε u) :=
        funext fun u ↦ by dsimp only [P]; ring
      rw [hcongr, integral_add h12 (hi3.const_mul _),
        integral_add (hi1.const_mul _) (hi2.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hm3 : (∫ u : ℝ, (u - uStar) ^ 3 * gaussKernel lam uStar ε u) = 0 :=
      integral_sub_pow_gaussKernel_of_odd lam uStar ε ⟨1, rfl⟩
    rw [hP_split, integral_sub_pow_gaussKernel_of_odd lam uStar ε odd_one,
      integral_sub_sq_gaussKernel hlam hε uStar, hm3]
    ring
  exact isBigO_integral_Ioi_of_poly_sub hlam hϕ_meas hϕ_poly hP_meas hP_poly hR_bigO hP_exp

private lemma laplace_single_jet_six {lam uStar : ℝ} {ϕ : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hϕ_cd : ContDiffAt ℝ 6 ϕ uStar)
    (hϕ_meas : AEStronglyMeasurable ϕ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ_poly : IsPolyBoundedOnIoi ϕ uStar)
    (hϕ0 : ϕ uStar = 0) (hϕ2 : iteratedDeriv 2 ϕ uStar = 0) :
    (fun ε ↦ (∫ u in Ioi (0 : ℝ), ϕ u * gaussKernel lam uStar ε u) -
        Real.sqrt (2 * Real.pi / lam ^ 5) * (iteratedDeriv 4 ϕ uStar / 8) *
          ε ^ (5 / 2 : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (7 / 2 : ℝ)) := by
  let P : ℝ → ℝ := fun u ↦ ((iteratedDeriv 1 ϕ uStar * (u - uStar) ^ 1 +
    (iteratedDeriv 3 ϕ uStar / 6) * (u - uStar) ^ 3) +
    (iteratedDeriv 4 ϕ uStar / 24) * (u - uStar) ^ 4) +
    (iteratedDeriv 5 ϕ uStar / 120) * (u - uStar) ^ 5
  let R : ℝ → ℝ := fun u ↦ ϕ u - P u
  have hP_meas : AEStronglyMeasurable P (volume.restrict (Ioi (0 : ℝ))) :=
    Continuous.aestronglyMeasurable (by unfold P; fun_prop)
  have hP_poly : IsPolyBoundedOnIoi P uStar :=
    (((IsPolyBoundedOnIoi.const_mul _ (IsPolyBoundedOnIoi.sub_pow 1 uStar)).add
      (IsPolyBoundedOnIoi.const_mul _ (IsPolyBoundedOnIoi.sub_pow 3 uStar))).add
      (IsPolyBoundedOnIoi.const_mul _ (IsPolyBoundedOnIoi.sub_pow 4 uStar))).add
      (IsPolyBoundedOnIoi.const_mul _ (IsPolyBoundedOnIoi.sub_pow 5 uStar))
  have hR_loc : ∃ δ > 0, δ < uStar ∧ ∃ M ≥ 0, ∀ u, |u - uStar| < δ →
      |R u| ≤ M * |u - uStar| ^ 6 := by
    obtain ⟨δ, hδ, hδu, M, hM, hb⟩ := exists_taylor_lagrange_bound_Ioo (n := 5) huStar hϕ_cd
    exact ⟨δ, hδ, hδu, M, hM, fun u hu ↦ by
      convert hb u hu using 2; simp [Finset.sum_range_succ, Nat.factorial, hϕ0, hϕ2, P, R]; ring⟩
  have hR_bigO : (fun ε ↦ ∫ u in Ioi (0 : ℝ), R u * gaussKernel lam uStar ε u) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ (7 / 2 : ℝ)) := by
    simpa [show ((6 : ℝ) + 1) / 2 = 7 / 2 by norm_num] using
      isBigO_integral_Ioi_of_taylor_zero hlam (hϕ_meas.sub hP_meas)
        (hϕ_poly.sub hP_poly) hR_loc
  have hP_exp : IsExpSmall (fun ε ↦ (∫ u in Ioi (0 : ℝ), P u * gaussKernel lam uStar ε u) -
      Real.sqrt (2 * Real.pi / lam ^ 5) * (iteratedDeriv 4 ϕ uStar / 8) * ε ^ (5 / 2 : ℝ)) := by
    refine (((((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 1).const_mul
      (iteratedDeriv 1 ϕ uStar)).add
      ((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 3).const_mul
        (iteratedDeriv 3 ϕ uStar / 6))).add
      ((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 4).const_mul
        (iteratedDeriv 4 ϕ uStar / 24))).add
      ((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 5).const_mul
        (iteratedDeriv 5 ϕ uStar / 120))).congr ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hi1 := (integrable_sub_pow_gaussKernel hlam hε uStar 1).integrableOn (s := Ioi (0 : ℝ))
    have hi3 := (integrable_sub_pow_gaussKernel hlam hε uStar 3).integrableOn (s := Ioi (0 : ℝ))
    have hi4 := (integrable_sub_pow_gaussKernel hlam hε uStar 4).integrableOn (s := Ioi (0 : ℝ))
    have hi5 := (integrable_sub_pow_gaussKernel hlam hε uStar 5).integrableOn (s := Ioi (0 : ℝ))
    have h13 : IntegrableOn (fun u ↦
        iteratedDeriv 1 ϕ uStar * ((u - uStar) ^ 1 * gaussKernel lam uStar ε u) +
        (iteratedDeriv 3 ϕ uStar / 6) * ((u - uStar) ^ 3 * gaussKernel lam uStar ε u))
        (Ioi (0 : ℝ)) := (hi1.const_mul _).add (hi3.const_mul _)
    have h134 : IntegrableOn (fun u ↦
        (iteratedDeriv 1 ϕ uStar * ((u - uStar) ^ 1 * gaussKernel lam uStar ε u) +
          (iteratedDeriv 3 ϕ uStar / 6) * ((u - uStar) ^ 3 * gaussKernel lam uStar ε u)) +
        (iteratedDeriv 4 ϕ uStar / 24) * ((u - uStar) ^ 4 * gaussKernel lam uStar ε u))
        (Ioi (0 : ℝ)) := h13.add (hi4.const_mul _)
    have hP_split : (∫ u in Ioi (0 : ℝ), P u * gaussKernel lam uStar ε u) =
        iteratedDeriv 1 ϕ uStar *
            (∫ u in Ioi (0 : ℝ), (u - uStar) ^ 1 * gaussKernel lam uStar ε u) +
          (iteratedDeriv 3 ϕ uStar / 6) *
            (∫ u in Ioi (0 : ℝ), (u - uStar) ^ 3 * gaussKernel lam uStar ε u) +
          (iteratedDeriv 4 ϕ uStar / 24) *
            (∫ u in Ioi (0 : ℝ), (u - uStar) ^ 4 * gaussKernel lam uStar ε u) +
          (iteratedDeriv 5 ϕ uStar / 120) *
            (∫ u in Ioi (0 : ℝ), (u - uStar) ^ 5 * gaussKernel lam uStar ε u) := by
      have hcongr : (fun u ↦ P u * gaussKernel lam uStar ε u) =
          fun u ↦ ((iteratedDeriv 1 ϕ uStar * ((u - uStar) ^ 1 * gaussKernel lam uStar ε u) +
            (iteratedDeriv 3 ϕ uStar / 6) * ((u - uStar) ^ 3 * gaussKernel lam uStar ε u)) +
            (iteratedDeriv 4 ϕ uStar / 24) * ((u - uStar) ^ 4 * gaussKernel lam uStar ε u)) +
            (iteratedDeriv 5 ϕ uStar / 120) * ((u - uStar) ^ 5 * gaussKernel lam uStar ε u) :=
        funext fun u ↦ by dsimp only [P]; ring
      rw [hcongr, integral_add h134 (hi5.const_mul _), integral_add h13 (hi4.const_mul _),
        integral_add (hi1.const_mul _) (hi3.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    have hm3 : (∫ u : ℝ, (u - uStar) ^ 3 * gaussKernel lam uStar ε u) = 0 :=
      integral_sub_pow_gaussKernel_of_odd lam uStar ε ⟨1, rfl⟩
    have hm5 : (∫ u : ℝ, (u - uStar) ^ 5 * gaussKernel lam uStar ε u) = 0 :=
      integral_sub_pow_gaussKernel_of_odd lam uStar ε ⟨2, rfl⟩
    rw [hP_split, integral_sub_pow_gaussKernel_of_odd lam uStar ε odd_one, hm3,
      integral_sub_pow_four_gaussKernel hlam hε uStar, hm5]
    ring
  exact isBigO_integral_Ioi_of_poly_sub hlam hϕ_meas hϕ_poly hP_meas hP_poly hR_bigO hP_exp

/-- Leading-order Laplace asymptotic expansion at scale $\varepsilon^{-1/2}$ on $(0, \infty)$:
for $\lambda > 0$, $u^* > 0$, and $\phi$ of class $C^2$ at $u^*$ with polynomial growth on
$(0, \infty)$,
$\varepsilon^{-1/2} \int_0^\infty \phi(u) K_\varepsilon(u)\,\mathrm{d}u
= \sqrt{2 \pi / \lambda}\,\phi(u^*) + \mathcal{O}(\varepsilon)$ as $\varepsilon \to 0^+$. -/
theorem laplace_Ioi_rpow_neg_one_half {lam uStar : ℝ} {ϕ : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hϕ_cd : ContDiffAt ℝ 2 ϕ uStar)
    (hϕ_meas : AEStronglyMeasurable ϕ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ_poly : IsPolyBoundedOnIoi ϕ uStar) :
    (fun ε ↦ ε ^ (-(1 / 2 : ℝ)) * (∫ u in Ioi (0 : ℝ), ϕ u * gaussKernel lam uStar ε u) -
      Real.sqrt (2 * Real.pi / lam) * ϕ uStar) =O[𝓝[>] (0 : ℝ)] id := by
  refine (isBigO_rpow_mul_of_isBigO (laplace_single_jet_two hlam huStar hϕ_cd hϕ_meas hϕ_poly)
    (p := -(1 / 2 : ℝ)) (q := 3 / 2) (by norm_num)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hs : ε ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * Real.pi * ε / lam) =
      Real.sqrt (2 * Real.pi / lam) := by
    rw [show 2 * Real.pi * ε / lam = (2 * Real.pi / lam) * ε by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ε,
      ← mul_assoc, mul_comm (ε ^ (-(1 / 2 : ℝ))), mul_assoc, ← rpow_add hε]
    norm_num
  rw [mul_sub, ← mul_assoc, hs]

/-- Second-order Jet-Laplace asymptotic expansion at scale $\varepsilon^{-3/2}$ on $(0, \infty)$
when $\phi_0(u^*) = 0$:
$\varepsilon^{-3/2} \int_0^\infty (\phi_0(u) + \varepsilon \phi_1(u)) K_\varepsilon(u)\,\mathrm{d}u
= \sqrt{2\pi/\lambda^3}\,(\phi_0''(u^*) / 2) + \sqrt{2\pi/\lambda}\,\phi_1(u^*)
+ \mathcal{O}(\varepsilon)$. -/
theorem laplace_Ioi_rpow_neg_three_halves {lam uStar : ℝ} {ϕ₀ ϕ₁ : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar)
    (hϕ₀_cd : ContDiffAt ℝ 4 ϕ₀ uStar) (hϕ₁_cd : ContDiffAt ℝ 2 ϕ₁ uStar)
    (hϕ₀_meas : AEStronglyMeasurable ϕ₀ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ₁_meas : AEStronglyMeasurable ϕ₁ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ₀_poly : IsPolyBoundedOnIoi ϕ₀ uStar) (hϕ₁_poly : IsPolyBoundedOnIoi ϕ₁ uStar)
    (hϕ₀_zero : ϕ₀ uStar = 0) :
    (fun ε ↦ ε ^ (-(3 / 2 : ℝ)) *
        (∫ u in Ioi (0 : ℝ), (ϕ₀ u + ε * ϕ₁ u) * gaussKernel lam uStar ε u) -
      (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ϕ₀ uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * ϕ₁ uStar)) =O[𝓝[>] (0 : ℝ)] id := by
  have hb₀ := isBigO_rpow_mul_of_isBigO
    (laplace_single_jet_four hlam huStar hϕ₀_cd hϕ₀_meas hϕ₀_poly hϕ₀_zero)
    (p := -(3 / 2 : ℝ)) (q := 5 / 2) (by norm_num)
  have hb₁ := laplace_Ioi_rpow_neg_one_half hlam huStar hϕ₁_cd hϕ₁_meas hϕ₁_poly
  refine (hb₀.add hb₁).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hi₀ := integrableOn_mul_gaussKernel_Ioi hlam hε hϕ₀_meas hϕ₀_poly
  have hi₁ := integrableOn_mul_gaussKernel_Ioi hlam hε hϕ₁_meas hϕ₁_poly
  have hsplit : (∫ u in Ioi (0 : ℝ), (ϕ₀ u + ε * ϕ₁ u) * gaussKernel lam uStar ε u) =
      (∫ u in Ioi (0 : ℝ), ϕ₀ u * gaussKernel lam uStar ε u) +
        ε * ∫ u in Ioi (0 : ℝ), ϕ₁ u * gaussKernel lam uStar ε u := by
    rw [show (fun u ↦ (ϕ₀ u + ε * ϕ₁ u) * gaussKernel lam uStar ε u) =
        fun u ↦ ϕ₀ u * gaussKernel lam uStar ε u + ε * (ϕ₁ u * gaussKernel lam uStar ε u) from
      funext fun _ ↦ by ring, integral_add hi₀ (hi₁.const_mul ε), integral_const_mul]
  have hr₀ : ε ^ (-(3 / 2 : ℝ)) * ε ^ (3 / 2 : ℝ) = 1 := by rw [← rpow_add hε]; norm_num
  have hr₁ : ε ^ (-(3 / 2 : ℝ)) * ε = ε ^ (-(1 / 2 : ℝ)) := by
    have h1 : ε ^ (-(3 / 2 : ℝ)) * ε ^ (1 : ℝ) = ε ^ (-(1 / 2 : ℝ)) := by
      rw [← rpow_add hε]; norm_num
    rwa [rpow_one] at h1
  change (ε ^ (-(3 / 2 : ℝ)) * ((∫ u in Ioi (0 : ℝ), ϕ₀ u * gaussKernel lam uStar ε u) -
        Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ϕ₀ uStar / 2) * ε ^ (3 / 2 : ℝ)) +
      (ε ^ (-(1 / 2 : ℝ)) * (∫ u in Ioi (0 : ℝ), ϕ₁ u * gaussKernel lam uStar ε u) -
        Real.sqrt (2 * Real.pi / lam) * ϕ₁ uStar)) =
    ε ^ (-(3 / 2 : ℝ)) * (∫ u in Ioi (0 : ℝ), (ϕ₀ u + ε * ϕ₁ u) * gaussKernel lam uStar ε u) -
      (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ϕ₀ uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * ϕ₁ uStar)
  rw [hsplit]
  linear_combination
    -Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ϕ₀ uStar / 2) * hr₀ -
      hr₁ * (∫ u in Ioi (0 : ℝ), ϕ₁ u * gaussKernel lam uStar ε u)

/-- Third-order Jet-Laplace asymptotic expansion at scale $\varepsilon^{-5/2}$ on $(0, \infty)$
when $\phi_0(u^*) = 0$, $\phi_0''(u^*) = 0$, and $\phi_1(u^*) = 0$:
$\varepsilon^{-5/2} \int_0^\infty (\phi_0(u) + \varepsilon \phi_1(u) + \varepsilon^2 \phi_2(u))
K_\varepsilon(u)\,\mathrm{d}u
= \sqrt{2\pi/\lambda^5}\,(\phi_0^{(4)}(u^*)/8) + \sqrt{2\pi/\lambda^3}\,(\phi_1''(u^*)/2)
+ \sqrt{2\pi/\lambda}\,\phi_2(u^*) + \mathcal{O}(\varepsilon)$. -/
theorem laplace_Ioi_rpow_neg_five_halves {lam uStar : ℝ} {ϕ₀ ϕ₁ ϕ₂ : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar)
    (hϕ₀_cd : ContDiffAt ℝ 6 ϕ₀ uStar) (hϕ₁_cd : ContDiffAt ℝ 4 ϕ₁ uStar)
    (hϕ₂_cd : ContDiffAt ℝ 2 ϕ₂ uStar)
    (hϕ₀_meas : AEStronglyMeasurable ϕ₀ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ₁_meas : AEStronglyMeasurable ϕ₁ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ₂_meas : AEStronglyMeasurable ϕ₂ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ₀_poly : IsPolyBoundedOnIoi ϕ₀ uStar) (hϕ₁_poly : IsPolyBoundedOnIoi ϕ₁ uStar)
    (hϕ₂_poly : IsPolyBoundedOnIoi ϕ₂ uStar)
    (hϕ₀_zero : ϕ₀ uStar = 0) (hϕ₀_two : iteratedDeriv 2 ϕ₀ uStar = 0)
    (hϕ₁_zero : ϕ₁ uStar = 0) :
    (fun ε ↦ ε ^ (-(5 / 2 : ℝ)) *
        (∫ u in Ioi (0 : ℝ), (ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * ϕ₂ u) * gaussKernel lam uStar ε u) -
      (Real.sqrt (2 * Real.pi / lam ^ 5) * (iteratedDeriv 4 ϕ₀ uStar / 8) +
        Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ϕ₁ uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * ϕ₂ uStar)) =O[𝓝[>] (0 : ℝ)] id := by
  have hb₀ := isBigO_rpow_mul_of_isBigO
    (laplace_single_jet_six hlam huStar hϕ₀_cd hϕ₀_meas hϕ₀_poly hϕ₀_zero hϕ₀_two)
    (p := -(5 / 2 : ℝ)) (q := 7 / 2) (by norm_num)
  have hb₁ := isBigO_rpow_mul_of_isBigO
    (laplace_single_jet_four hlam huStar hϕ₁_cd hϕ₁_meas hϕ₁_poly hϕ₁_zero)
    (p := -(3 / 2 : ℝ)) (q := 5 / 2) (by norm_num)
  have hb₂ := laplace_Ioi_rpow_neg_one_half hlam huStar hϕ₂_cd hϕ₂_meas hϕ₂_poly
  refine ((hb₀.add hb₁).add hb₂).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hi₀ := integrableOn_mul_gaussKernel_Ioi hlam hε hϕ₀_meas hϕ₀_poly
  have hi₁ := integrableOn_mul_gaussKernel_Ioi hlam hε hϕ₁_meas hϕ₁_poly
  have hi₂ := integrableOn_mul_gaussKernel_Ioi hlam hε hϕ₂_meas hϕ₂_poly
  have hi₀₁ : IntegrableOn
      (fun u ↦ ϕ₀ u * gaussKernel lam uStar ε u + ε * (ϕ₁ u * gaussKernel lam uStar ε u))
      (Ioi (0 : ℝ)) := hi₀.add (hi₁.const_mul ε)
  have hsplit : (∫ u in Ioi (0 : ℝ),
      (ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * ϕ₂ u) * gaussKernel lam uStar ε u) =
      (∫ u in Ioi (0 : ℝ), ϕ₀ u * gaussKernel lam uStar ε u) +
        ε * (∫ u in Ioi (0 : ℝ), ϕ₁ u * gaussKernel lam uStar ε u) +
        ε ^ 2 * ∫ u in Ioi (0 : ℝ), ϕ₂ u * gaussKernel lam uStar ε u := by
    rw [show (fun u ↦ (ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * ϕ₂ u) * gaussKernel lam uStar ε u) =
        fun u ↦ (ϕ₀ u * gaussKernel lam uStar ε u + ε * (ϕ₁ u * gaussKernel lam uStar ε u)) +
          ε ^ 2 * (ϕ₂ u * gaussKernel lam uStar ε u) from funext fun _ ↦ by ring,
      integral_add hi₀₁ (hi₂.const_mul (ε ^ 2)),
      integral_add hi₀ (hi₁.const_mul ε), integral_const_mul, integral_const_mul]
  have hr₀ : ε ^ (-(5 / 2 : ℝ)) * ε ^ (5 / 2 : ℝ) = 1 := by rw [← rpow_add hε]; norm_num
  have hr₁ : ε ^ (-(5 / 2 : ℝ)) * ε = ε ^ (-(3 / 2 : ℝ)) := by
    have h1 : ε ^ (-(5 / 2 : ℝ)) * ε ^ (1 : ℝ) = ε ^ (-(3 / 2 : ℝ)) := by
      rw [← rpow_add hε]; norm_num
    rwa [rpow_one] at h1
  have hr₂ : ε ^ (-(5 / 2 : ℝ)) * ε ^ 2 = ε ^ (-(1 / 2 : ℝ)) := by
    rw [← rpow_natCast ε 2, ← rpow_add hε]; congr 1; norm_num
  have hr₃ : ε ^ (-(3 / 2 : ℝ)) * ε ^ (3 / 2 : ℝ) = 1 := by rw [← rpow_add hε]; norm_num
  change ((ε ^ (-(5 / 2 : ℝ)) * ((∫ u in Ioi (0 : ℝ), ϕ₀ u * gaussKernel lam uStar ε u) -
        Real.sqrt (2 * Real.pi / lam ^ 5) * (iteratedDeriv 4 ϕ₀ uStar / 8) * ε ^ (5 / 2 : ℝ)) +
      ε ^ (-(3 / 2 : ℝ)) * ((∫ u in Ioi (0 : ℝ), ϕ₁ u * gaussKernel lam uStar ε u) -
        Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ϕ₁ uStar / 2) * ε ^ (3 / 2 : ℝ))) +
      (ε ^ (-(1 / 2 : ℝ)) * (∫ u in Ioi (0 : ℝ), ϕ₂ u * gaussKernel lam uStar ε u) -
        Real.sqrt (2 * Real.pi / lam) * ϕ₂ uStar)) =
    ε ^ (-(5 / 2 : ℝ)) *
        (∫ u in Ioi (0 : ℝ), (ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * ϕ₂ u) * gaussKernel lam uStar ε u) -
      (Real.sqrt (2 * Real.pi / lam ^ 5) * (iteratedDeriv 4 ϕ₀ uStar / 8) +
        Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ϕ₁ uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * ϕ₂ uStar)
  rw [hsplit]
  linear_combination
    -Real.sqrt (2 * Real.pi / lam ^ 5) * (iteratedDeriv 4 ϕ₀ uStar / 8) * hr₀ -
      Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ϕ₁ uStar / 2) * hr₃ -
      hr₁ * (∫ u in Ioi (0 : ℝ), ϕ₁ u * gaussKernel lam uStar ε u) -
      hr₂ * (∫ u in Ioi (0 : ℝ), ϕ₂ u * gaussKernel lam uStar ε u)

end Papers.arxiv_2510_20781
