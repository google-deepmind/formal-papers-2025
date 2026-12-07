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
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2510_20781.LaplaceAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# $\varepsilon$-Dependent WKBJ Families and Uniform-Polynomial Laplace Expansions

This module extends `Papers.arxiv_2510_20781.LaplaceAsymptotics` to arbitrary
$\varepsilon$-dependent function families $\phi(\varepsilon, u)$ admitting a finite-order WKBJ
expansion around $u^* > 0$ with spatially polynomially bounded $\mathcal{O}(\varepsilon^p)$
remainders on $(0, \infty)$, and provides the general real-shifted Stirling asymptotic
`tendsto_Gamma_add_stirling`.

## Main declarations

- `Papers.arxiv_2510_20781.IsPolyBoundedOrderOnIoi`: uniform-in-$u$ polynomial spatial growth
  of order $\mathcal{O}(\varepsilon^p)$ as $\varepsilon \to 0^+$, together with algebraic closure
  lemmas and remainder integral bounds (`isBigO_rpow_mul_integral_gaussKernel`,
  `isPolyBoundedOrderOnIoi_antiderivFrom`).
- `Papers.arxiv_2510_20781.laplace_Ioi_rpow_neg_one_half_family`,
  `Papers.arxiv_2510_20781.laplace_Ioi_rpow_neg_three_halves_family`,
  `Papers.arxiv_2510_20781.laplace_Ioi_rpow_neg_five_halves_family`:
  Jet-Laplace asymptotic expansions on $(0, \infty)$ for general $\varepsilon$-dependent families.
- `Papers.arxiv_2510_20781.tendsto_Gamma_add_stirling`: real-shifted Stirling asymptotic
  $\Gamma(n + a) / (\sqrt{2\pi}\,n^{n + a - 1/2} e^{-n}) \to 1$.
-/

namespace Papers.arxiv_2510_20781

open Filter MeasureTheory Set Real
open scoped Topology Asymptotics

public section

private lemma pow_le_one_add_pow_of_le' {x : ℝ} (hx : 0 ≤ x) {n m : ℕ} (hnm : n ≤ m) :
    x ^ n ≤ 1 + x ^ m := by
  by_cases hx1 : x ≤ 1
  · exact (pow_le_one₀ hx hx1).trans (le_add_of_nonneg_right (pow_nonneg hx m))
  · have h1x : 1 ≤ x := le_of_not_ge hx1
    exact (pow_le_pow_right₀ h1x hnm).trans (le_add_of_nonneg_left zero_le_one)

/-- An $\varepsilon$-dependent remainder $R(\varepsilon, u)$ has polynomial spatial growth of order
$\mathcal{O}(\varepsilon^p)$ on $(0, \infty)$ if $|R(\varepsilon, u)| \le C \varepsilon^p
(1 + |u - u^*|^N)$ eventually as $\varepsilon \to 0^+$ for all $u > 0$. -/
def IsPolyBoundedOrderOnIoi (R : ℝ → ℝ → ℝ) (uStar p : ℝ) : Prop :=
  ∃ C ≥ 0, ∃ N : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0,
    |R ε u| ≤ C * ε ^ p * (1 + |u - uStar| ^ N)

@[grind =]
theorem isPolyBoundedOrderOnIoi_iff (R : ℝ → ℝ → ℝ) (uStar p : ℝ) :
    IsPolyBoundedOrderOnIoi R uStar p ↔
      ∃ C ≥ 0, ∃ N : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0,
        |R ε u| ≤ C * ε ^ p * (1 + |u - uStar| ^ N) := Iff.rfl

namespace IsPolyBoundedOrderOnIoi

/-- The identically zero remainder has polynomial spatial growth of any order $p$. -/
theorem zero (uStar p : ℝ) : IsPolyBoundedOrderOnIoi (fun _ _ ↦ 0) uStar p :=
  ⟨0, le_rfl, 0, Eventually.of_forall fun _ _ _ ↦ by simp⟩

/-- Scalar multiplication preserves `IsPolyBoundedOrderOnIoi`. -/
theorem const_mul (a : ℝ) {R : ℝ → ℝ → ℝ} {uStar p : ℝ}
    (hR : IsPolyBoundedOrderOnIoi R uStar p) :
    IsPolyBoundedOrderOnIoi (fun ε u ↦ a * R ε u) uStar p := by
  obtain ⟨C, hC, N, hN⟩ := hR
  refine ⟨|a| * C, mul_nonneg (abs_nonneg a) hC, N, ?_⟩
  filter_upwards [hN] with ε hbound u hu
  rw [abs_mul]
  calc
    |a| * |R ε u| ≤ |a| * (C * ε ^ p * (1 + |u - uStar| ^ N)) :=
      mul_le_mul_of_nonneg_left (hbound u hu) (abs_nonneg a)
    _ = |a| * C * ε ^ p * (1 + |u - uStar| ^ N) := by ring

/-- Addition preserves `IsPolyBoundedOrderOnIoi`. -/
theorem add {R₁ R₂ : ℝ → ℝ → ℝ} {uStar p : ℝ}
    (h₁ : IsPolyBoundedOrderOnIoi R₁ uStar p) (h₂ : IsPolyBoundedOrderOnIoi R₂ uStar p) :
    IsPolyBoundedOrderOnIoi (fun ε u ↦ R₁ ε u + R₂ ε u) uStar p := by
  obtain ⟨C₁, hC₁, N₁, hN₁⟩ := h₁
  obtain ⟨C₂, hC₂, N₂, hN₂⟩ := h₂
  refine ⟨2 * C₁ + 2 * C₂, by positivity, max N₁ N₂, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hN₁, hN₂] with ε (hε : 0 < ε) hb₁ hb₂ u hu
  have hx := abs_nonneg (u - uStar)
  have hp₁ := pow_le_one_add_pow_of_le' hx (le_max_left N₁ N₂)
  have hp₂ := pow_le_one_add_pow_of_le' hx (le_max_right N₁ N₂)
  have hεp : 0 ≤ ε ^ p := (rpow_pos_of_pos hε p).le
  have h1 : |R₁ ε u| ≤ 2 * C₁ * ε ^ p * (1 + |u - uStar| ^ max N₁ N₂) :=
    (hb₁ u hu).trans (by
      have hnn := pow_nonneg hx (max N₁ N₂)
      have hm : 1 + |u - uStar| ^ N₁ ≤ 2 * (1 + |u - uStar| ^ max N₁ N₂) := by linarith
      calc
        C₁ * ε ^ p * (1 + |u - uStar| ^ N₁) ≤
            C₁ * ε ^ p * (2 * (1 + |u - uStar| ^ max N₁ N₂)) :=
          mul_le_mul_of_nonneg_left hm (mul_nonneg hC₁ hεp)
        _ = 2 * C₁ * ε ^ p * (1 + |u - uStar| ^ max N₁ N₂) := by ring)
  have h2 : |R₂ ε u| ≤ 2 * C₂ * ε ^ p * (1 + |u - uStar| ^ max N₁ N₂) :=
    (hb₂ u hu).trans (by
      have hnn := pow_nonneg hx (max N₁ N₂)
      have hm : 1 + |u - uStar| ^ N₂ ≤ 2 * (1 + |u - uStar| ^ max N₁ N₂) := by linarith
      calc
        C₂ * ε ^ p * (1 + |u - uStar| ^ N₂) ≤
            C₂ * ε ^ p * (2 * (1 + |u - uStar| ^ max N₁ N₂)) :=
          mul_le_mul_of_nonneg_left hm (mul_nonneg hC₂ hεp)
        _ = 2 * C₂ * ε ^ p * (1 + |u - uStar| ^ max N₁ N₂) := by ring)
  exact (abs_add_le _ _).trans (by linarith [add_le_add h1 h2])

/-- Negation preserves `IsPolyBoundedOrderOnIoi`. -/
theorem neg {R : ℝ → ℝ → ℝ} {uStar p : ℝ} (hR : IsPolyBoundedOrderOnIoi R uStar p) :
    IsPolyBoundedOrderOnIoi (fun ε u ↦ -R ε u) uStar p := by
  simpa only [neg_one_mul] using hR.const_mul (-1)

/-- Subtraction preserves `IsPolyBoundedOrderOnIoi`. -/
theorem sub {R₁ R₂ : ℝ → ℝ → ℝ} {uStar p : ℝ}
    (h₁ : IsPolyBoundedOrderOnIoi R₁ uStar p) (h₂ : IsPolyBoundedOrderOnIoi R₂ uStar p) :
    IsPolyBoundedOrderOnIoi (fun ε u ↦ R₁ ε u - R₂ ε u) uStar p := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Left multiplication by a polynomially bounded function preserves `IsPolyBoundedOrderOnIoi`. -/
theorem mul_left_poly {ϕ : ℝ → ℝ} {R : ℝ → ℝ → ℝ} {uStar p : ℝ}
    (hϕ : IsPolyBoundedOnIoi ϕ uStar) (hR : IsPolyBoundedOrderOnIoi R uStar p) :
    IsPolyBoundedOrderOnIoi (fun ε u ↦ ϕ u * R ε u) uStar p := by
  obtain ⟨C₁, hC₁, N₁, hN₁⟩ := (isPolyBoundedOnIoi_iff ..).mp hϕ
  obtain ⟨C₂, hC₂, N₂, hN₂⟩ := hR
  refine ⟨3 * C₁ * C₂, by positivity, N₁ + N₂, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hN₂] with ε (hε : 0 < ε) hb u hu
  have hx := abs_nonneg (u - uStar)
  have hp₁ := pow_le_one_add_pow_of_le' hx (Nat.le_add_right N₁ N₂)
  have hp₂ := pow_le_one_add_pow_of_le' hx (Nat.le_add_left N₂ N₁)
  have hpow : |u - uStar| ^ N₁ * |u - uStar| ^ N₂ = |u - uStar| ^ (N₁ + N₂) :=
    (pow_add _ N₁ N₂).symm
  have hprod : (1 + |u - uStar| ^ N₁) * (1 + |u - uStar| ^ N₂) ≤
      3 * (1 + |u - uStar| ^ (N₁ + N₂)) := by nlinarith
  have hεp : 0 ≤ ε ^ p := (rpow_pos_of_pos hε p).le
  calc
    |ϕ u * R ε u| ≤ (C₁ * (1 + |u - uStar| ^ N₁)) * (C₂ * ε ^ p * (1 + |u - uStar| ^ N₂)) := by
      rw [abs_mul]; exact mul_le_mul (hN₁ u hu) (hb u hu) (abs_nonneg _) (by positivity)
    _ = C₁ * C₂ * ε ^ p * ((1 + |u - uStar| ^ N₁) * (1 + |u - uStar| ^ N₂)) := by ring
    _ ≤ C₁ * C₂ * ε ^ p * (3 * (1 + |u - uStar| ^ (N₁ + N₂))) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 3 * C₁ * C₂ * ε ^ p * (1 + |u - uStar| ^ (N₁ + N₂)) := by ring

/-- Right multiplication by a polynomially bounded function preserves `IsPolyBoundedOrderOnIoi`. -/
theorem mul_right_poly {R : ℝ → ℝ → ℝ} {ϕ : ℝ → ℝ} {uStar p : ℝ}
    (hR : IsPolyBoundedOrderOnIoi R uStar p) (hϕ : IsPolyBoundedOnIoi ϕ uStar) :
    IsPolyBoundedOrderOnIoi (fun ε u ↦ R ε u * ϕ u) uStar p := by
  simpa only [mul_comm] using mul_left_poly hϕ hR

/-- Pointwise product of two remainders of orders $p_1$ and $p_2$ has order $p_1 + p_2$. -/
theorem mul {R₁ R₂ : ℝ → ℝ → ℝ} {uStar p₁ p₂ : ℝ}
    (h₁ : IsPolyBoundedOrderOnIoi R₁ uStar p₁) (h₂ : IsPolyBoundedOrderOnIoi R₂ uStar p₂) :
    IsPolyBoundedOrderOnIoi (fun ε u ↦ R₁ ε u * R₂ ε u) uStar (p₁ + p₂) := by
  obtain ⟨C₁, hC₁, N₁, hN₁⟩ := h₁
  obtain ⟨C₂, hC₂, N₂, hN₂⟩ := h₂
  refine ⟨3 * C₁ * C₂, by positivity, N₁ + N₂, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hN₁, hN₂] with ε (hε : 0 < ε) hb₁ hb₂ u hu
  have hx := abs_nonneg (u - uStar)
  have hp₁ := pow_le_one_add_pow_of_le' hx (Nat.le_add_right N₁ N₂)
  have hp₂ := pow_le_one_add_pow_of_le' hx (Nat.le_add_left N₂ N₁)
  have hpow : |u - uStar| ^ N₁ * |u - uStar| ^ N₂ = |u - uStar| ^ (N₁ + N₂) :=
    (pow_add _ N₁ N₂).symm
  have hprod : (1 + |u - uStar| ^ N₁) * (1 + |u - uStar| ^ N₂) ≤
      3 * (1 + |u - uStar| ^ (N₁ + N₂)) := by nlinarith
  have hεp : 0 ≤ ε ^ (p₁ + p₂) := (rpow_pos_of_pos hε _).le
  calc
    |R₁ ε u * R₂ ε u| ≤
        (C₁ * ε ^ p₁ * (1 + |u - uStar| ^ N₁)) * (C₂ * ε ^ p₂ * (1 + |u - uStar| ^ N₂)) := by
      rw [abs_mul]; exact mul_le_mul (hb₁ u hu) (hb₂ u hu) (abs_nonneg _) (by positivity)
    _ = C₁ * C₂ * ε ^ (p₁ + p₂) * ((1 + |u - uStar| ^ N₁) * (1 + |u - uStar| ^ N₂)) := by
      rw [rpow_add hε]; ring
    _ ≤ C₁ * C₂ * ε ^ (p₁ + p₂) * (3 * (1 + |u - uStar| ^ (N₁ + N₂))) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 3 * C₁ * C₂ * ε ^ (p₁ + p₂) * (1 + |u - uStar| ^ (N₁ + N₂)) := by ring

/-- Monotonicity in the order exponent $p \le q$ as $\varepsilon \to 0^+$. -/
theorem of_le {R : ℝ → ℝ → ℝ} {uStar p q : ℝ} (hpq : p ≤ q)
    (hR : IsPolyBoundedOrderOnIoi R uStar q) :
    IsPolyBoundedOrderOnIoi R uStar p := by
  obtain ⟨C, hC, N, hN⟩ := hR
  refine ⟨C, hC, N, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1), hN] with ε ⟨hε, hε1⟩ hb u hu
  have hpow : ε ^ q ≤ ε ^ p := Real.rpow_le_rpow_of_exponent_ge hε hε1.le hpq
  exact (hb u hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hC) (by positivity))

/-- Multiplying a remainder of order $p$ by $\varepsilon$ raises the order to $p + 1$. -/
theorem eps_mul {R : ℝ → ℝ → ℝ} {uStar p : ℝ} (hR : IsPolyBoundedOrderOnIoi R uStar p) :
    IsPolyBoundedOrderOnIoi (fun ε u ↦ ε * R ε u) uStar (p + 1) := by
  obtain ⟨C, hC, N, hN⟩ := hR
  refine ⟨C, hC, N, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hN] with ε (hε : 0 < ε) hb u hu
  rw [abs_mul, abs_of_pos hε]
  calc
    ε * |R ε u| ≤ ε * (C * ε ^ p * (1 + |u - uStar| ^ N)) :=
      mul_le_mul_of_nonneg_left (hb u hu) hε.le
    _ = C * ε ^ (p + 1) * (1 + |u - uStar| ^ N) := by rw [rpow_add hε, rpow_one]; ring

/-- Any `IsPolyBoundedOrderOnIoi` family is eventually pointwise `IsPolyBoundedOnIoi` as
$\varepsilon \to 0^+$. -/
theorem eventually_isPolyBoundedOnIoi {R : ℝ → ℝ → ℝ} {uStar p : ℝ}
    (hR : IsPolyBoundedOrderOnIoi R uStar p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolyBoundedOnIoi (R ε) uStar := by
  obtain ⟨C, hC, N, hN⟩ := hR
  filter_upwards [self_mem_nhdsWithin, hN] with ε (hε : 0 < ε) hb
  exact (isPolyBoundedOnIoi_iff ..).mpr ⟨C * ε ^ p, mul_nonneg hC (rpow_pos_of_pos hε p).le, N, hb⟩

/-- Any $\mathcal{O}(\varepsilon^p)$-polynomially-bounded remainder integrates against `gaussKernel`
to $\mathcal{O}(\varepsilon^{p + 1/2})$, so scaling by $\varepsilon^{1/2 - p}$ yields
$\mathcal{O}(\varepsilon)$ as $\varepsilon \to 0^+$. -/
theorem isBigO_rpow_mul_integral_gaussKernel {R : ℝ → ℝ → ℝ} {lam uStar p : ℝ}
    (hlam : 0 < lam)
    (hR_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (R ε) (volume.restrict (Ioi (0 : ℝ))))
    (hR : IsPolyBoundedOrderOnIoi R uStar p) :
    (fun ε ↦ ε ^ (1 / 2 - p) * ∫ u in Ioi (0 : ℝ), R ε u * gaussKernel lam uStar ε u)
      =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨C, hC, N, hN⟩ := hR
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_integral_abs_sub_pow_gaussKernel hlam 0
  obtain ⟨KN, hKN_pos, hKN⟩ := exists_integral_abs_sub_pow_gaussKernel hlam N
  refine Asymptotics.IsBigO.of_bound (C * (K₀ + KN)) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1), hR_meas, hN] with
    ε ⟨hε, hε1⟩ hm hb
  have hintR := integrableOn_mul_gaussKernel_Ioi hlam hε hm
    ((isPolyBoundedOnIoi_iff ..).mpr ⟨C * ε ^ p, by positivity, N, hb⟩)
  have hi0 := integrable_abs_sub_pow_gaussKernel hlam hε uStar 0
  have hiN := integrable_abs_sub_pow_gaussKernel hlam hε uStar N
  have hmaj : IntegrableOn (fun u ↦ (C * ε ^ p) * ((|u - uStar| ^ 0 + |u - uStar| ^ N) *
      gaussKernel lam uStar ε u)) (Ioi (0 : ℝ)) :=
    ((hi0.integrableOn.add hiN.integrableOn).congr_fun (fun u _ ↦ by simp; ring)
      measurableSet_Ioi).const_mul (C * ε ^ p)
  have hle : |∫ u in Ioi (0 : ℝ), R ε u * gaussKernel lam uStar ε u| ≤
      (C * ε ^ p) * (∫ u : ℝ, (|u - uStar| ^ 0 + |u - uStar| ^ N) * gaussKernel lam uStar ε u) := by
    have h1 : |∫ u in Ioi (0 : ℝ), R ε u * gaussKernel lam uStar ε u| ≤
        ∫ u in Ioi (0 : ℝ), (C * ε ^ p) * ((|u - uStar| ^ 0 + |u - uStar| ^ N) *
          gaussKernel lam uStar ε u) := by
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hintR.norm hmaj
        measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos lam uStar ε u)]
      calc
        |R ε u| * gaussKernel lam uStar ε u ≤
            (C * ε ^ p * (1 + |u - uStar| ^ N)) * gaussKernel lam uStar ε u :=
          mul_le_mul_of_nonneg_right (hb u hu) (gaussKernel_pos lam uStar ε u).le
        _ = (C * ε ^ p) * ((|u - uStar| ^ 0 + |u - uStar| ^ N) *
            gaussKernel lam uStar ε u) := by simp [pow_zero]; ring
    refine h1.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hiSum : Integrable (fun u ↦ (|u - uStar| ^ 0 + |u - uStar| ^ N) *
        gaussKernel lam uStar ε u) :=
      (hi0.add hiN).congr (Eventually.of_forall fun u ↦ by simp; ring)
    refine (setIntegral_mono_set hiSum.integrableOn ?_
      (Eventually.of_forall fun _ _ ↦ Set.mem_univ _)).trans_eq MeasureTheory.setIntegral_univ
    filter_upwards with u; have := (gaussKernel_pos lam uStar ε u).le; positivity
  have hmom : (∫ u : ℝ, (|u - uStar| ^ 0 + |u - uStar| ^ N) * gaussKernel lam uStar ε u) =
      K₀ * ε ^ (1 / 2 : ℝ) + KN * ε ^ (((N : ℝ) + 1) / 2) := by
    rw [show (fun u ↦ (|u - uStar| ^ 0 + |u - uStar| ^ N) * gaussKernel lam uStar ε u) =
        fun u ↦ |u - uStar| ^ 0 * gaussKernel lam uStar ε u +
          |u - uStar| ^ N * gaussKernel lam uStar ε u from funext fun _ ↦ by ring,
      integral_add hi0 hiN, hK₀ uStar hε, hKN uStar hε]
    norm_num
  have hεN : ε ^ (((N : ℝ) + 1) / 2) ≤ ε ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hmom_le : K₀ * ε ^ (1 / 2 : ℝ) + KN * ε ^ (((N : ℝ) + 1) / 2) ≤
      (K₀ + KN) * ε ^ (1 / 2 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hεN hKN_pos.le; linarith
  have hrpow : ε ^ (1 / 2 - p) * (ε ^ p * ε ^ (1 / 2 : ℝ)) = ε := by
    rw [← mul_assoc, ← rpow_add hε, ← rpow_add hε]; norm_num
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_mul, abs_of_pos (rpow_pos_of_pos hε _),
    abs_of_pos hε]
  calc
    ε ^ (1 / 2 - p) * |∫ u in Ioi (0 : ℝ), R ε u * gaussKernel lam uStar ε u| ≤
        ε ^ (1 / 2 - p) * ((C * ε ^ p) * ((K₀ + KN) * ε ^ (1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (hle.trans (by rw [hmom]; exact mul_le_mul_of_nonneg_left hmom_le (by positivity)))
        (rpow_pos_of_pos hε _).le
    _ = ε ^ (1 / 2 - p) * (ε ^ p * ε ^ (1 / 2 : ℝ)) * (C * (K₀ + KN)) := by ring
    _ = C * (K₀ + KN) * ε := by rw [hrpow]; ring

end IsPolyBoundedOrderOnIoi

/-- Family-level leading-order Laplace asymptotic expansion at scale $\varepsilon^{-1/2}$ on
$(0, \infty)$ for any $\varepsilon$-dependent family
$\phi_\varepsilon(u) = \phi_0(u) + R(\varepsilon, u)$ with
$R = \mathcal{O}(\varepsilon (1 + |u - u^*|^N))$. -/
theorem laplace_Ioi_rpow_neg_one_half_family {lam uStar : ℝ} {ϕ : ℝ → ℝ → ℝ} {ϕ₀ : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hϕ₀_cd : ContDiffAt ℝ 2 ϕ₀ uStar)
    (hϕ_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (ϕ ε) (volume.restrict (Ioi (0 : ℝ))))
    (hϕ₀_meas : AEStronglyMeasurable ϕ₀ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ₀_poly : IsPolyBoundedOnIoi ϕ₀ uStar)
    (hϕ_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ ϕ ε u - ϕ₀ u) uStar 1) :
    (fun ε ↦ ε ^ (-(1 / 2 : ℝ)) * (∫ u in Ioi (0 : ℝ), ϕ ε u * gaussKernel lam uStar ε u) -
      Real.sqrt (2 * Real.pi / lam) * ϕ₀ uStar) =O[𝓝[>] (0 : ℝ)] id := by
  have hbase := laplace_Ioi_rpow_neg_one_half hlam huStar hϕ₀_cd hϕ₀_meas hϕ₀_poly
  have hrem_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun u ↦ ϕ ε u - ϕ₀ u) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hϕ_meas] with ε hε; exact hε.sub hϕ₀_meas
  have hrem := hϕ_rem.isBigO_rpow_mul_integral_gaussKernel hlam hrem_meas
  refine (hbase.add hrem).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, hrem_meas, hϕ_rem.eventually_isPolyBoundedOnIoi] with
    ε (hε : 0 < ε) hm hb
  have hi₀ := integrableOn_mul_gaussKernel_Ioi hlam hε hϕ₀_meas hϕ₀_poly
  have hir := integrableOn_mul_gaussKernel_Ioi hlam hε hm hb
  have hsplit : (∫ u in Ioi (0 : ℝ), ϕ ε u * gaussKernel lam uStar ε u) =
      (∫ u in Ioi (0 : ℝ), ϕ₀ u * gaussKernel lam uStar ε u) +
        ∫ u in Ioi (0 : ℝ), (ϕ ε u - ϕ₀ u) * gaussKernel lam uStar ε u := by
    rw [← integral_add hi₀ hir]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
  have h12 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hsplit, h12]; ring

/-- Family-level second-order Jet-Laplace asymptotic expansion at scale $\varepsilon^{-3/2}$ on
$(0, \infty)$ for any $\varepsilon$-dependent family
$\phi_\varepsilon(u) = \phi_0(u) + \varepsilon \phi_1(u) + R(\varepsilon, u)$ with
$\phi_0(u^*) = 0$ and $R = \mathcal{O}(\varepsilon^2 (1 + |u - u^*|^N))$. -/
theorem laplace_Ioi_rpow_neg_three_halves_family {lam uStar : ℝ} {ϕ : ℝ → ℝ → ℝ} {ϕ₀ ϕ₁ : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar)
    (hϕ₀_cd : ContDiffAt ℝ 4 ϕ₀ uStar) (hϕ₁_cd : ContDiffAt ℝ 2 ϕ₁ uStar)
    (hϕ_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (ϕ ε) (volume.restrict (Ioi (0 : ℝ))))
    (hϕ₀_meas : AEStronglyMeasurable ϕ₀ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ₁_meas : AEStronglyMeasurable ϕ₁ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ₀_poly : IsPolyBoundedOnIoi ϕ₀ uStar) (hϕ₁_poly : IsPolyBoundedOnIoi ϕ₁ uStar)
    (hϕ_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ ϕ ε u - (ϕ₀ u + ε * ϕ₁ u)) uStar 2)
    (hϕ₀_zero : ϕ₀ uStar = 0) :
    (fun ε ↦ ε ^ (-(3 / 2 : ℝ)) * (∫ u in Ioi (0 : ℝ), ϕ ε u * gaussKernel lam uStar ε u) -
      (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ϕ₀ uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * ϕ₁ uStar)) =O[𝓝[>] (0 : ℝ)] id := by
  have hbase := laplace_Ioi_rpow_neg_three_halves hlam huStar hϕ₀_cd hϕ₁_cd hϕ₀_meas hϕ₁_meas
    hϕ₀_poly hϕ₁_poly hϕ₀_zero
  have hrem_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun u ↦ ϕ ε u - (ϕ₀ u + ε * ϕ₁ u))
        (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hϕ_meas] with ε hε; exact hε.sub (hϕ₀_meas.add (hϕ₁_meas.const_mul ε))
  have hrem := hϕ_rem.isBigO_rpow_mul_integral_gaussKernel hlam hrem_meas
  refine (hbase.add hrem).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, hrem_meas, hϕ_rem.eventually_isPolyBoundedOnIoi] with
    ε (hε : 0 < ε) hm hb
  have hi₀₁ : IntegrableOn (fun u ↦ (ϕ₀ u + ε * ϕ₁ u) * gaussKernel lam uStar ε u)
      (Ioi (0 : ℝ)) :=
    integrableOn_mul_gaussKernel_Ioi hlam hε (hϕ₀_meas.add (hϕ₁_meas.const_mul ε))
      (hϕ₀_poly.add (hϕ₁_poly.const_mul ε))
  have hir := integrableOn_mul_gaussKernel_Ioi hlam hε hm hb
  have hsplit : (∫ u in Ioi (0 : ℝ), ϕ ε u * gaussKernel lam uStar ε u) =
      (∫ u in Ioi (0 : ℝ), (ϕ₀ u + ε * ϕ₁ u) * gaussKernel lam uStar ε u) +
        ∫ u in Ioi (0 : ℝ), (ϕ ε u - (ϕ₀ u + ε * ϕ₁ u)) * gaussKernel lam uStar ε u := by
    rw [← integral_add hi₀₁ hir]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
  have h32 : (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) := by norm_num
  rw [hsplit, h32]; ring

/-- Family-level third-order Jet-Laplace asymptotic expansion at scale $\varepsilon^{-5/2}$ on
$(0, \infty)$ for any $\varepsilon$-dependent family
$\phi_\varepsilon(u) = \phi_0(u) + \varepsilon \phi_1(u) + \varepsilon^2 \phi_2(u) +
R(\varepsilon, u)$ with $\phi_0(u^*) = 0$, $\phi_0''(u^*) = 0$, $\phi_1(u^*) = 0$, and
$R = \mathcal{O}(\varepsilon^3 (1 + |u - u^*|^N))$. -/
theorem laplace_Ioi_rpow_neg_five_halves_family {lam uStar : ℝ} {ϕ : ℝ → ℝ → ℝ}
    {ϕ₀ ϕ₁ ϕ₂ : ℝ → ℝ} (hlam : 0 < lam) (huStar : 0 < uStar)
    (hϕ₀_cd : ContDiffAt ℝ 6 ϕ₀ uStar) (hϕ₁_cd : ContDiffAt ℝ 4 ϕ₁ uStar)
    (hϕ₂_cd : ContDiffAt ℝ 2 ϕ₂ uStar)
    (hϕ_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (ϕ ε) (volume.restrict (Ioi (0 : ℝ))))
    (hϕ₀_meas : AEStronglyMeasurable ϕ₀ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ₁_meas : AEStronglyMeasurable ϕ₁ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ₂_meas : AEStronglyMeasurable ϕ₂ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ₀_poly : IsPolyBoundedOnIoi ϕ₀ uStar) (hϕ₁_poly : IsPolyBoundedOnIoi ϕ₁ uStar)
    (hϕ₂_poly : IsPolyBoundedOnIoi ϕ₂ uStar)
    (hϕ_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ ϕ ε u - (ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * ϕ₂ u))
      uStar 3)
    (hϕ₀_zero : ϕ₀ uStar = 0) (hϕ₀_two : iteratedDeriv 2 ϕ₀ uStar = 0)
    (hϕ₁_zero : ϕ₁ uStar = 0) :
    (fun ε ↦ ε ^ (-(5 / 2 : ℝ)) * (∫ u in Ioi (0 : ℝ), ϕ ε u * gaussKernel lam uStar ε u) -
      (Real.sqrt (2 * Real.pi / lam ^ 5) * (iteratedDeriv 4 ϕ₀ uStar / 8) +
        Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ϕ₁ uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * ϕ₂ uStar)) =O[𝓝[>] (0 : ℝ)] id := by
  have hbase := laplace_Ioi_rpow_neg_five_halves hlam huStar hϕ₀_cd hϕ₁_cd hϕ₂_cd hϕ₀_meas
    hϕ₁_meas hϕ₂_meas hϕ₀_poly hϕ₁_poly hϕ₂_poly hϕ₀_zero hϕ₀_two hϕ₁_zero
  have hrem_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun u ↦ ϕ ε u - (ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * ϕ₂ u))
        (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hϕ_meas] with ε hε
    exact hε.sub ((hϕ₀_meas.add (hϕ₁_meas.const_mul ε)).add (hϕ₂_meas.const_mul (ε ^ 2)))
  have hrem := hϕ_rem.isBigO_rpow_mul_integral_gaussKernel hlam hrem_meas
  refine (hbase.add hrem).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, hrem_meas, hϕ_rem.eventually_isPolyBoundedOnIoi] with
    ε (hε : 0 < ε) hm hb
  have hi₀₁₂ :
      IntegrableOn (fun u ↦ (ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * ϕ₂ u) * gaussKernel lam uStar ε u)
        (Ioi (0 : ℝ)) :=
    integrableOn_mul_gaussKernel_Ioi hlam hε
      ((hϕ₀_meas.add (hϕ₁_meas.const_mul ε)).add (hϕ₂_meas.const_mul (ε ^ 2)))
      ((hϕ₀_poly.add (hϕ₁_poly.const_mul ε)).add (hϕ₂_poly.const_mul (ε ^ 2)))
  have hir := integrableOn_mul_gaussKernel_Ioi hlam hε hm hb
  have hsplit : (∫ u in Ioi (0 : ℝ), ϕ ε u * gaussKernel lam uStar ε u) =
      (∫ u in Ioi (0 : ℝ), (ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * ϕ₂ u) * gaussKernel lam uStar ε u) +
        ∫ u in Ioi (0 : ℝ),
          (ϕ ε u - (ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * ϕ₂ u)) * gaussKernel lam uStar ε u := by
    rw [← integral_add hi₀₁₂ hir]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
  have h52 : (1 / 2 : ℝ) - 3 = -(5 / 2 : ℝ) := by norm_num
  rw [hsplit, h52]; ring

/-- Taking the antiderivative $\int_{u^*}^u R(\varepsilon, t)\,\mathrm{d}t$ preserves
`IsPolyBoundedOrderOnIoi` of the same $\varepsilon$-order $p$ when $u^* > 0$ and $R(\varepsilon)$
is eventually continuous as $\varepsilon \to 0^+$. -/
theorem isPolyBoundedOrderOnIoi_intervalIntegral {R : ℝ → ℝ → ℝ} {uStar p : ℝ}
    (huStar : 0 < uStar) (hR_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (R ε))
    (hR : IsPolyBoundedOrderOnIoi R uStar p) :
    IsPolyBoundedOrderOnIoi (fun ε u ↦ ∫ t in uStar..u, R ε t) uStar p := by
  obtain ⟨C, hC, N, hR_bd⟩ := hR
  refine ⟨2 * C, by positivity, N + 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hR_cont, hR_bd] with ε (hε : 0 < ε) hcont hbd u (hu : 0 < u)
  have hbound : ∀ t ∈ Set.uIoc uStar u, ‖R ε t‖ ≤ C * ε ^ p * (1 + |u - uStar| ^ N) := by
    intro t ht
    rw [Set.mem_uIoc] at ht
    have ht_pos : 0 < t := by rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have ht_abs : |t - uStar| ≤ |u - uStar| := by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; linarith
    have hpow_le : |t - uStar| ^ N ≤ |u - uStar| ^ N :=
      pow_le_pow_left₀ (abs_nonneg _) ht_abs N
    rw [Real.norm_eq_abs]
    exact (hbd t ht_pos).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow_le)
      (mul_nonneg hC (rpow_pos_of_pos hε p).le))
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, mul_comm _ |u - uStar|] at hnorm
  have hlen : |u - uStar| * (C * ε ^ p * (1 + |u - uStar| ^ N)) ≤
      2 * C * ε ^ p * (1 + |u - uStar| ^ (N + 1)) := by
    have hp1 : |u - uStar| ≤ 1 + |u - uStar| ^ (N + 1) := by
      simpa only [pow_one] using pow_le_one_add_pow_of_le' (abs_nonneg _) (Nat.le_add_left 1 N)
    have hmul : |u - uStar| * (1 + |u - uStar| ^ N) ≤ 2 * (1 + |u - uStar| ^ (N + 1)) := by
      calc
        |u - uStar| * (1 + |u - uStar| ^ N) = |u - uStar| + |u - uStar| ^ (N + 1) := by
          rw [mul_add, mul_one, pow_succ']
        _ ≤ (1 + |u - uStar| ^ (N + 1)) + (1 + |u - uStar| ^ (N + 1)) :=
          add_le_add hp1 (le_add_of_nonneg_left zero_le_one)
        _ = 2 * (1 + |u - uStar| ^ (N + 1)) := by ring
    calc
      |u - uStar| * (C * ε ^ p * (1 + |u - uStar| ^ N)) =
          (C * ε ^ p) * (|u - uStar| * (1 + |u - uStar| ^ N)) := by ring
      _ ≤ (C * ε ^ p) * (2 * (1 + |u - uStar| ^ (N + 1))) :=
        mul_le_mul_of_nonneg_left hmul (mul_nonneg hC (rpow_pos_of_pos hε p).le)
      _ = 2 * C * ε ^ p * (1 + |u - uStar| ^ (N + 1)) := by ring
  exact hnorm.trans hlen

namespace IsPolyBoundedOrderOnIoi

/-- Pointwise equality eventually as $\varepsilon \to 0^+$ on $(0, \infty)$ transfers
`IsPolyBoundedOrderOnIoi`. -/
theorem congr {R₁ R₂ : ℝ → ℝ → ℝ} {uStar p : ℝ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0, R₁ ε u = R₂ ε u)
    (hR : IsPolyBoundedOrderOnIoi R₁ uStar p) :
    IsPolyBoundedOrderOnIoi R₂ uStar p := by
  obtain ⟨C, hC, N, hN⟩ := hR
  refine ⟨C, hC, N, ?_⟩
  filter_upwards [h, hN] with ε heq hbd u hu
  rw [← heq u hu]; exact hbd u hu

/-- Any stationary polynomially bounded function has `IsPolyBoundedOrderOnIoi` of order $0$. -/
theorem of_poly {ϕ : ℝ → ℝ} {uStar : ℝ} (hϕ : IsPolyBoundedOnIoi ϕ uStar) :
    IsPolyBoundedOrderOnIoi (fun _ u ↦ ϕ u) uStar 0 := by
  obtain ⟨C, hC, N, hN⟩ := (isPolyBoundedOnIoi_iff ..).mp hϕ
  refine ⟨C, hC, N, Eventually.of_forall fun _ u hu ↦ ?_⟩
  simpa only [rpow_zero, mul_one] using hN u hu

/-- A two-term family with order-$p$ remainder ($p \ge 0$) has total order $0$. -/
theorem twoTerm_order_zero {ϕ : ℝ → ℝ → ℝ} {ϕ₀ ϕ₁ : ℝ → ℝ} {uStar p : ℝ} (hp : 0 ≤ p)
    (h₀ : IsPolyBoundedOnIoi ϕ₀ uStar) (h₁ : IsPolyBoundedOnIoi ϕ₁ uStar)
    (hrem : IsPolyBoundedOrderOnIoi (fun ε u ↦ ϕ ε u - (ϕ₀ u + ε * ϕ₁ u)) uStar p) :
    IsPolyBoundedOrderOnIoi ϕ uStar 0 := by
  have h1 : IsPolyBoundedOrderOnIoi (fun ε u ↦ ε * ϕ₁ u) uStar 0 :=
    ((IsPolyBoundedOrderOnIoi.of_poly h₁).eps_mul).of_le (by norm_num)
  exact (((hrem.of_le hp).add (.of_poly h₀)).add h1).congr
    (Eventually.of_forall fun _ _ _ ↦ by ring)

/-- A three-term family with order-$p$ remainder ($p \ge 0$) has total order $0$. -/
theorem threeTerm_order_zero {ϕ : ℝ → ℝ → ℝ} {ϕ₀ ϕ₁ ϕ₂ : ℝ → ℝ} {uStar p : ℝ} (hp : 0 ≤ p)
    (h₀ : IsPolyBoundedOnIoi ϕ₀ uStar) (h₁ : IsPolyBoundedOnIoi ϕ₁ uStar)
    (h₂ : IsPolyBoundedOnIoi ϕ₂ uStar)
    (hrem : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ ϕ ε u - (ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * ϕ₂ u)) uStar p) :
    IsPolyBoundedOrderOnIoi ϕ uStar 0 := by
  have h1 : IsPolyBoundedOrderOnIoi (fun ε u ↦ ε * ϕ₁ u) uStar 0 :=
    ((IsPolyBoundedOrderOnIoi.of_poly h₁).eps_mul).of_le (by norm_num)
  have h2 : IsPolyBoundedOrderOnIoi (fun ε u ↦ ε ^ 2 * ϕ₂ u) uStar 0 :=
    ((((IsPolyBoundedOrderOnIoi.of_poly h₂).eps_mul).eps_mul).of_le (by norm_num)).congr
      (Eventually.of_forall fun _ _ _ ↦ by ring)
  exact ((((hrem.of_le hp).add (.of_poly h₀)).add h1).add h2).congr
    (Eventually.of_forall fun _ _ _ ↦ by ring)

/-- Product of two two-term families with $\mathcal{O}(\varepsilon^2)$ remainders has an
$\mathcal{O}(\varepsilon^2)$ remainder around its first-order Cauchy product. -/
theorem twoTerm_mul_twoTerm {ϕ ψ : ℝ → ℝ → ℝ} {ϕ₀ ϕ₁ ψ₀ ψ₁ : ℝ → ℝ} {uStar : ℝ}
    (hϕ₀ : IsPolyBoundedOnIoi ϕ₀ uStar) (hϕ₁ : IsPolyBoundedOnIoi ϕ₁ uStar)
    (hψ₀ : IsPolyBoundedOnIoi ψ₀ uStar) (hψ₁ : IsPolyBoundedOnIoi ψ₁ uStar)
    (hϕ_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ ϕ ε u - (ϕ₀ u + ε * ϕ₁ u)) uStar 2)
    (hψ_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ ψ ε u - (ψ₀ u + ε * ψ₁ u)) uStar 2) :
    IsPolyBoundedOrderOnIoi
      (fun ε u ↦ ϕ ε u * ψ ε u - (ϕ₀ u * ψ₀ u + ε * (ϕ₁ u * ψ₀ u + ϕ₀ u * ψ₁ u)))
      uStar 2 := by
  have hψ_ord := twoTerm_order_zero (by norm_num) hψ₀ hψ₁ hψ_rem
  have ht1 : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ (ϕ ε u - (ϕ₀ u + ε * ϕ₁ u)) * ψ ε u) uStar 2 := by
    simpa only [add_zero] using hϕ_rem.mul hψ_ord
  have hϕ_01 : IsPolyBoundedOrderOnIoi (fun ε u ↦ ϕ₀ u + ε * ϕ₁ u) uStar 0 :=
    (.add (.of_poly hϕ₀) (((IsPolyBoundedOrderOnIoi.of_poly hϕ₁).eps_mul).of_le (by norm_num)))
  have ht2 : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ (ϕ₀ u + ε * ϕ₁ u) * (ψ ε u - (ψ₀ u + ε * ψ₁ u))) uStar 2 := by
    simpa only [zero_add] using hϕ_01.mul hψ_rem
  have ht3_0 : IsPolyBoundedOrderOnIoi (fun ε u ↦ ε * (ε * (ϕ₁ u * ψ₁ u))) uStar 2 :=
    ((IsPolyBoundedOrderOnIoi.of_poly (hϕ₁.mul hψ₁)).eps_mul.eps_mul).of_le (by norm_num)
  have ht3 : IsPolyBoundedOrderOnIoi (fun ε u ↦ ε ^ 2 * (ϕ₁ u * ψ₁ u)) uStar 2 :=
    ht3_0.congr (Eventually.of_forall fun _ _ _ ↦ by ring)
  exact ((ht1.add ht2).add ht3).congr (Eventually.of_forall fun _ _ _ ↦ by ring)

/-- Product of two three-term families with $\mathcal{O}(\varepsilon^3)$ remainders has an
$\mathcal{O}(\varepsilon^3)$ remainder around its second-order Cauchy product. -/
theorem threeTerm_mul_threeTerm {ϕ ψ : ℝ → ℝ → ℝ} {ϕ₀ ϕ₁ ϕ₂ ψ₀ ψ₁ ψ₂ : ℝ → ℝ} {uStar : ℝ}
    (hϕ₀ : IsPolyBoundedOnIoi ϕ₀ uStar) (hϕ₁ : IsPolyBoundedOnIoi ϕ₁ uStar)
    (hϕ₂ : IsPolyBoundedOnIoi ϕ₂ uStar)
    (hψ₀ : IsPolyBoundedOnIoi ψ₀ uStar) (hψ₁ : IsPolyBoundedOnIoi ψ₁ uStar)
    (hψ₂ : IsPolyBoundedOnIoi ψ₂ uStar)
    (hϕ_rem : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ ϕ ε u - (ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * ϕ₂ u)) uStar 3)
    (hψ_rem : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ ψ ε u - (ψ₀ u + ε * ψ₁ u + ε ^ 2 * ψ₂ u)) uStar 3) :
    IsPolyBoundedOrderOnIoi
      (fun ε u ↦ ϕ ε u * ψ ε u - (ϕ₀ u * ψ₀ u + ε * (ϕ₁ u * ψ₀ u + ϕ₀ u * ψ₁ u) +
        ε ^ 2 * (ϕ₂ u * ψ₀ u + ϕ₁ u * ψ₁ u + ϕ₀ u * ψ₂ u))) uStar 3 := by
  have hψ_ord := threeTerm_order_zero (by norm_num) hψ₀ hψ₁ hψ₂ hψ_rem
  have ht1 : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ (ϕ ε u - (ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * ϕ₂ u)) * ψ ε u) uStar 3 := by
    simpa only [add_zero] using hϕ_rem.mul hψ_ord
  have hϕ_2_0 : IsPolyBoundedOrderOnIoi (fun ε u ↦ ε * (ε * ϕ₂ u)) uStar 0 :=
    ((IsPolyBoundedOrderOnIoi.of_poly hϕ₂).eps_mul.eps_mul).of_le (by norm_num)
  have hϕ_2 : IsPolyBoundedOrderOnIoi (fun ε u ↦ ε ^ 2 * ϕ₂ u) uStar 0 :=
    hϕ_2_0.congr (Eventually.of_forall fun _ _ _ ↦ by ring)
  have hϕ_012 : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * ϕ₂ u) uStar 0 :=
    .add (.add (.of_poly hϕ₀)
      (((IsPolyBoundedOrderOnIoi.of_poly hϕ₁).eps_mul).of_le (by norm_num))) hϕ_2
  have ht2 : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ (ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * ϕ₂ u) *
        (ψ ε u - (ψ₀ u + ε * ψ₁ u + ε ^ 2 * ψ₂ u))) uStar 3 := by
    simpa only [zero_add] using hϕ_012.mul hψ_rem
  have ht3_0 : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ ε * (ε * (ε * (ϕ₂ u * ψ₁ u + ϕ₁ u * ψ₂ u)))) uStar 3 :=
    ((IsPolyBoundedOrderOnIoi.of_poly ((hϕ₂.mul hψ₁).add (hϕ₁.mul hψ₂))
      ).eps_mul.eps_mul.eps_mul).of_le (by norm_num)
  have ht3 : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ ε ^ 3 * (ϕ₂ u * ψ₁ u + ϕ₁ u * ψ₂ u)) uStar 3 :=
    ht3_0.congr (Eventually.of_forall fun _ _ _ ↦ by ring)
  have ht4_0 : IsPolyBoundedOrderOnIoi (fun ε u ↦ ε * (ε * (ε * (ε * (ϕ₂ u * ψ₂ u))))) uStar 3 :=
    ((IsPolyBoundedOrderOnIoi.of_poly (hϕ₂.mul hψ₂)
      ).eps_mul.eps_mul.eps_mul.eps_mul).of_le (by norm_num)
  have ht4 : IsPolyBoundedOrderOnIoi (fun ε u ↦ ε ^ 4 * (ϕ₂ u * ψ₂ u)) uStar 3 :=
    ht4_0.congr (Eventually.of_forall fun _ _ _ ↦ by ring)
  exact (((ht1.add ht2).add ht3).add ht4).congr (Eventually.of_forall fun _ _ _ ↦ by ring)

end IsPolyBoundedOrderOnIoi

/-- Boundary evaluation at $u = 0$ of a right-continuous remainder with `IsPolyBoundedOrderOnIoi`
is $\mathcal{O}(\varepsilon^p)$ as $\varepsilon \to 0^+$. -/
theorem isBigO_rpow_eval_zero_of_cont {R : ℝ → ℝ → ℝ} {uStar p : ℝ}
    (hR_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousWithinAt (R ε) (Ioi (0 : ℝ)) 0)
    (hR : IsPolyBoundedOrderOnIoi R uStar p) :
    (fun ε ↦ R ε 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p) := by
  obtain ⟨C, hC, N, hN⟩ := hR
  refine Asymptotics.IsBigO.of_bound (C * (1 + |0 - uStar| ^ N)) ?_
  filter_upwards [self_mem_nhdsWithin, hR_cont, hN] with ε (hε : 0 < ε) hc hb
  have ht1 : Tendsto (fun u ↦ |R ε u|) (𝓝[>] (0 : ℝ)) (𝓝 |R ε 0|) := by
    simpa only [Real.norm_eq_abs] using hc.norm.tendsto
  have ht2 : Tendsto (fun u : ℝ ↦ C * ε ^ p * (1 + |u - uStar| ^ N)) (𝓝[>] (0 : ℝ))
      (𝓝 (C * ε ^ p * (1 + |0 - uStar| ^ N))) :=
    (Continuous.continuousWithinAt (by fun_prop)).tendsto
  have hbd : |R ε 0| ≤ C * ε ^ p * (1 + |0 - uStar| ^ N) :=
    le_of_tendsto_of_tendsto ht1 ht2 (eventually_mem_nhdsWithin.mono fun u hu ↦ hb u hu)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hε p)]
  linarith

/-- Any polynomially bounded function $g$ that is $C^1$ at $u^*$ with $g(u^*) = 0$ satisfies a
linear-near-$u^*$ polynomial bound $|g(u)| \le C |u - u^*| (1 + |u - u^*|^N)$ on $(0, \infty)$. -/
theorem isPolyBoundedOnIoi_sub_mul_of_vanish {g : ℝ → ℝ} {uStar : ℝ}
    (hg_cd : ContDiffAt ℝ 1 g uStar) (hg_poly : IsPolyBoundedOnIoi g uStar) (hg0 : g uStar = 0) :
    ∃ C ≥ 0, ∃ N : ℕ, ∀ u > 0, |g u| ≤ C * |u - uStar| * (1 + |u - uStar| ^ N) := by
  obtain ⟨Cg, hCg, N, hNg⟩ := (isPolyBoundedOnIoi_iff ..).mp hg_poly
  obtain ⟨c, hc_ev⟩ := ((hg_cd.differentiableAt one_ne_zero).isBigO_sub).bound
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.eventually_nhds_iff.mp hc_ev
  refine ⟨max c (Cg / δ), le_max_of_le_right (div_nonneg hCg hδ.le), N, fun u hu ↦ ?_⟩
  by_cases hlt : dist u uStar < δ
  · have h1 := hδ_bd hlt
    rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have hnn : 0 ≤ max c (Cg / δ) := le_max_of_le_right (div_nonneg hCg hδ.le)
    calc
      |g u| ≤ c * |u - uStar| := h1
      _ ≤ max c (Cg / δ) * |u - uStar| :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      _ ≤ max c (Cg / δ) * |u - uStar| * (1 + |u - uStar| ^ N) :=
        le_mul_of_one_le_right (mul_nonneg hnn (abs_nonneg _))
          (le_add_of_nonneg_right (by positivity))
  · have hge : δ ≤ |u - uStar| := by simpa only [Real.dist_eq, not_lt] using hlt
    have h1_le : 1 ≤ |u - uStar| / δ := (one_le_div hδ).mpr hge
    calc
      |g u| ≤ Cg * (1 + |u - uStar| ^ N) := hNg u hu
      _ ≤ Cg * (|u - uStar| / δ) * (1 + |u - uStar| ^ N) := by
        have := mul_le_mul_of_nonneg_left h1_le hCg
        nlinarith [show (0 : ℝ) ≤ 1 + |u - uStar| ^ N by positivity]
      _ = (Cg / δ) * |u - uStar| * (1 + |u - uStar| ^ N) := by ring
      _ ≤ max c (Cg / δ) * |u - uStar| * (1 + |u - uStar| ^ N) := by
        gcongr; exact le_max_right _ _

/-- Any polynomially bounded function $g$ that is $C^2$ at $u^*$ with $g(u^*) = g'(u^*) = 0$
satisfies $|g(u)| \le C |u - u^*|^2 (1 + |u - u^*|^N)$ on $(0, \infty)$. -/
theorem isPolyBoundedOnIoi_sq_sub_mul_of_vanish {g : ℝ → ℝ} {uStar : ℝ}
    (hg_cd : ContDiffAt ℝ 2 g uStar) (hg_poly : IsPolyBoundedOnIoi g uStar)
    (hg0 : g uStar = 0) (hg1 : deriv g uStar = 0) :
    ∃ C ≥ 0, ∃ N : ℕ, ∀ u > 0, |g u| ≤ C * |u - uStar| ^ 2 * (1 + |u - uStar| ^ N) := by
  obtain ⟨Cg, hCg, N, hNg⟩ := (isPolyBoundedOnIoi_iff ..).mp hg_poly
  have hg'_cd : ContDiffAt ℝ 1 (deriv g) uStar := by
    simpa only [iteratedDeriv_one] using hg_cd.derivWithin (m := 1) (by norm_num)
  obtain ⟨c, hc_ev⟩ := ((hg'_cd.differentiableAt one_ne_zero).isBigO_sub).bound
  have hdiff_ev : ∀ᶠ v in 𝓝 uStar, DifferentiableAt ℝ g v :=
    ((hg_cd.eventually (by norm_num)).mono fun _ hv ↦ hv.differentiableAt (by norm_num))
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.eventually_nhds_iff.mp (hc_ev.and hdiff_ev)
  refine ⟨max c (Cg / δ ^ 2), le_max_of_le_right (div_nonneg hCg (sq_nonneg δ)), N, fun u hu ↦ ?_⟩
  by_cases hlt : dist u uStar < δ
  · have hlin : |g u| ≤ c * |u - uStar| ^ 2 := by
      rcases lt_trichotomy u uStar with hlt_u | heq_u | hgt_u
      · have hmv := exists_hasDerivAt_eq_slope g (deriv g) hlt_u
          (fun x hx ↦ (hδ_bd (show dist x uStar < δ by
            rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]
            rw [Real.dist_eq, abs_of_neg (by linarith)] at hlt
            linarith [hx.1])).2.continuousAt.continuousWithinAt)
          (fun x hx ↦ (hδ_bd (show dist x uStar < δ by
            rw [Real.dist_eq, abs_of_neg (by linarith [hx.2])]
            rw [Real.dist_eq, abs_of_neg (by linarith)] at hlt
            linarith [hx.1])).2.hasDerivAt)
        obtain ⟨ξ, hξ, hslope⟩ := hmv
        have hdξ := (hδ_bd (show dist ξ uStar < δ by
          rw [Real.dist_eq, abs_of_neg (by linarith [hξ.2])]
          rw [Real.dist_eq, abs_of_neg (by linarith)] at hlt; linarith [hξ.1])).1
        rw [hg1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hdξ
        have hgu : g u = -deriv g ξ * (uStar - u) := by
          have := (eq_div_iff (by linarith : uStar - u ≠ 0)).mp hslope
          rw [hg0, zero_sub] at this; linarith
        rw [hgu, abs_mul, abs_neg]
        have hξ_le : |ξ - uStar| ≤ |u - uStar| := by
          rw [abs_of_neg (by linarith [hξ.2]), abs_of_neg (by linarith)]; linarith [hξ.1]
        have hc0 : 0 ≤ c := by
          by_contra hc
          push Not at hc
          have hneg : c * |ξ - uStar| < 0 :=
            mul_neg_of_neg_of_pos hc (abs_pos.mpr (by linarith [hξ.2]))
          linarith [abs_nonneg (deriv g ξ)]
        rw [abs_sub_comm uStar u, sq]
        exact (mul_le_mul_of_nonneg_right hdξ (abs_nonneg (u - uStar))).trans
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_le hc0)
            (abs_nonneg (u - uStar))).trans_eq (mul_assoc _ _ _))
      · subst heq_u; simp [hg0]
      · have hmv := exists_hasDerivAt_eq_slope g (deriv g) hgt_u
          (fun x hx ↦ (hδ_bd (show dist x uStar < δ by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
            rw [Real.dist_eq, abs_of_pos (by linarith)] at hlt
            linarith [hx.2])).2.continuousAt.continuousWithinAt)
          (fun x hx ↦ (hδ_bd (show dist x uStar < δ by
            rw [Real.dist_eq, abs_of_pos (by linarith [hx.1])]
            rw [Real.dist_eq, abs_of_pos (by linarith)] at hlt
            linarith [hx.2])).2.hasDerivAt)
        obtain ⟨ξ, hξ, hslope⟩ := hmv
        have hdξ := (hδ_bd (show dist ξ uStar < δ by
          rw [Real.dist_eq, abs_of_pos (by linarith [hξ.1])]
          rw [Real.dist_eq, abs_of_pos (by linarith)] at hlt; linarith [hξ.2])).1
        rw [hg1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hdξ
        have hgu : g u = deriv g ξ * (u - uStar) := by
          have := (eq_div_iff (by linarith : u - uStar ≠ 0)).mp hslope
          rw [hg0, sub_zero] at this; linarith
        rw [hgu, abs_mul, sq]
        have hξ_le : |ξ - uStar| ≤ |u - uStar| := by
          rw [abs_of_pos (by linarith [hξ.1]), abs_of_pos (by linarith)]; linarith [hξ.2]
        have hc0 : 0 ≤ c := by
          by_contra hc
          push Not at hc
          have hneg : c * |ξ - uStar| < 0 :=
            mul_neg_of_neg_of_pos hc (abs_pos.mpr (by linarith [hξ.1]))
          linarith [abs_nonneg (deriv g ξ)]
        exact (mul_le_mul_of_nonneg_right hdξ (abs_nonneg (u - uStar))).trans
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_le hc0)
            (abs_nonneg (u - uStar))).trans_eq (mul_assoc _ _ _))
    have hnn : 0 ≤ max c (Cg / δ ^ 2) := le_max_of_le_right (div_nonneg hCg (sq_nonneg δ))
    exact hlin.trans (by
      calc c * |u - uStar| ^ 2 ≤ max c (Cg / δ ^ 2) * |u - uStar| ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ max c (Cg / δ ^ 2) * |u - uStar| ^ 2 * (1 + |u - uStar| ^ N) :=
            le_mul_of_one_le_right (mul_nonneg hnn (sq_nonneg _))
              (le_add_of_nonneg_right (by positivity)))
  · have hge : δ ≤ |u - uStar| := by simpa only [Real.dist_eq, not_lt] using hlt
    have h1_le : 1 ≤ |u - uStar| ^ 2 / δ ^ 2 := (one_le_div (sq_pos_of_pos hδ)).mpr (by nlinarith)
    calc
      |g u| ≤ Cg * (1 + |u - uStar| ^ N) := hNg u hu
      _ ≤ Cg * (|u - uStar| ^ 2 / δ ^ 2) * (1 + |u - uStar| ^ N) := by
        have := mul_le_mul_of_nonneg_left h1_le hCg
        nlinarith [show (0 : ℝ) ≤ 1 + |u - uStar| ^ N by positivity]
      _ = (Cg / δ ^ 2) * |u - uStar| ^ 2 * (1 + |u - uStar| ^ N) := by ring
      _ ≤ max c (Cg / δ ^ 2) * |u - uStar| ^ 2 * (1 + |u - uStar| ^ N) := by
        gcongr; exact le_max_right _ _

/-- Interval-integral version preserving the factor $|u - u^*|$ on the remainder bound. -/
theorem intervalIntegral_abs_le_sub_mul {R : ℝ → ℝ → ℝ} {uStar p : ℝ}
    (huStar : 0 < uStar) (hR_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (R ε))
    (hR : IsPolyBoundedOrderOnIoi R uStar p) :
    ∃ C ≥ 0, ∃ N : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0,
      |∫ t in uStar..u, R ε t| ≤ C * ε ^ p * |u - uStar| * (1 + |u - uStar| ^ N) := by
  obtain ⟨C, hC, N, hR_bd⟩ := hR
  refine ⟨C, hC, N, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hR_cont, hR_bd] with ε (hε : 0 < ε) _ hbd u hu
  have hbound : ∀ t ∈ Set.uIoc uStar u, ‖R ε t‖ ≤ C * ε ^ p * (1 + |u - uStar| ^ N) := by
    intro t ht
    rw [Set.mem_uIoc] at ht
    have ht_pos : 0 < t := by rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have ht_abs : |t - uStar| ≤ |u - uStar| := by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; linarith
    rw [Real.norm_eq_abs]
    refine (hbd t ht_pos).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (pow_le_pow_left₀ (abs_nonneg _) ht_abs N))
      (mul_nonneg hC (rpow_pos_of_pos hε p).le))
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at hnorm
  exact hnorm.trans_eq (by ring)

/-- Any family $F(\varepsilon, u)$ bounded by $C \varepsilon^2 |u - u^*|^2 (1 + |u - u^*|^N)$ on
$(0, \infty)$ integrates against `gaussKernel` to $\mathcal{O}(\varepsilon^{7/2})$, so scaling by
$\varepsilon^{-5/2}$ yields $\mathcal{O}(\varepsilon)$ as $\varepsilon \to 0^+$. -/
theorem isBigO_id_rpow_neg_five_halves_sq_sub_mul_gaussKernel {F : ℝ → ℝ → ℝ} {lam uStar : ℝ}
    (hlam : 0 < lam)
    (hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) (volume.restrict (Ioi (0 : ℝ))))
    (hF_bd : ∃ C ≥ 0, ∃ N : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0,
      |F ε u| ≤ C * ε ^ (2 : ℝ) * |u - uStar| ^ 2 * (1 + |u - uStar| ^ N)) :
    (fun ε ↦ ε ^ (-(5 / 2 : ℝ)) * ∫ u in Ioi (0 : ℝ), F ε u * gaussKernel lam uStar ε u)
      =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨C, hC, N, hN⟩ := hF_bd
  obtain ⟨K₂, _, hK₂⟩ := exists_integral_abs_sub_pow_gaussKernel hlam 2
  obtain ⟨KN, _, hKN⟩ := exists_integral_abs_sub_pow_gaussKernel hlam (N + 2)
  refine Asymptotics.IsBigO.of_bound (C * (K₂ + KN)) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1), hF_meas, hN] with
    ε ⟨hε, hε1⟩ hm hb
  have hintF : IntegrableOn (fun u ↦ F ε u * gaussKernel lam uStar ε u) (Ioi (0 : ℝ)) := by
    refine integrableOn_mul_gaussKernel_Ioi hlam hε hm
      ((isPolyBoundedOnIoi_iff ..).mpr ⟨2 * C * ε ^ 2, by positivity, N + 2, ?_⟩)
    intro u hu
    have hp2 : |u - uStar| ^ 2 ≤ 1 + |u - uStar| ^ (N + 2) :=
      pow_le_one_add_pow_of_le' (abs_nonneg _) (Nat.le_add_left 2 N)
    calc
      |F ε u| ≤ C * ε ^ (2 : ℝ) * |u - uStar| ^ 2 * (1 + |u - uStar| ^ N) := hb u hu
      _ = C * ε ^ (2 : ℝ) * (|u - uStar| ^ 2 + |u - uStar| ^ (N + 2)) := by
        rw [mul_add, mul_one, mul_assoc _ (|u - uStar| ^ 2), ← pow_add, add_comm 2 N]; ring
      _ ≤ C * ε ^ (2 : ℝ) * ((1 + |u - uStar| ^ (N + 2)) + (1 + |u - uStar| ^ (N + 2))) := by
        gcongr; exact le_add_of_nonneg_left zero_le_one
      _ = 2 * C * ε ^ 2 * (1 + |u - uStar| ^ (N + 2)) := by rw [rpow_two]; ring
  have hi2 := integrable_abs_sub_pow_gaussKernel hlam hε uStar 2
  have hiN := integrable_abs_sub_pow_gaussKernel hlam hε uStar (N + 2)
  have hmaj : IntegrableOn (fun u ↦ (C * ε ^ (2 : ℝ)) * ((|u - uStar| ^ 2 +
      |u - uStar| ^ (N + 2)) * gaussKernel lam uStar ε u)) (Ioi (0 : ℝ)) :=
    ((hi2.integrableOn.add hiN.integrableOn).congr_fun
      (fun u _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi).const_mul _
  have hle : |∫ u in Ioi (0 : ℝ), F ε u * gaussKernel lam uStar ε u| ≤
      (C * ε ^ (2 : ℝ)) * (K₂ * ε ^ (3 / 2 : ℝ) + KN * ε ^ (((((N + 2 : ℕ) : ℝ)) + 1) / 2)) := by
    have h1 : |∫ u in Ioi (0 : ℝ), F ε u * gaussKernel lam uStar ε u| ≤
        ∫ u in Ioi (0 : ℝ), (C * ε ^ (2 : ℝ)) * ((|u - uStar| ^ 2 +
          |u - uStar| ^ (N + 2)) * gaussKernel lam uStar ε u) := by
      refine (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on hintF.norm hmaj measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos lam uStar ε u)]
      calc
        |F ε u| * gaussKernel lam uStar ε u ≤
            (C * ε ^ (2 : ℝ) * |u - uStar| ^ 2 * (1 + |u - uStar| ^ N)) *
              gaussKernel lam uStar ε u :=
          mul_le_mul_of_nonneg_right (hb u hu) (gaussKernel_pos lam uStar ε u).le
        _ = (C * ε ^ (2 : ℝ)) * ((|u - uStar| ^ 2 + |u - uStar| ^ (N + 2)) *
            gaussKernel lam uStar ε u) := by
          rw [mul_add, mul_one, mul_assoc _ (|u - uStar| ^ 2), ← pow_add, add_comm 2 N]; ring
    have hiSum : Integrable (fun u ↦ (|u - uStar| ^ 2 + |u - uStar| ^ (N + 2)) *
        gaussKernel lam uStar ε u) :=
      (hi2.add hiN).congr (Eventually.of_forall fun u ↦ by simp only [Pi.add_apply]; ring)
    have hmom : (∫ u : ℝ, (|u - uStar| ^ 2 + |u - uStar| ^ (N + 2)) * gaussKernel lam uStar ε u) =
        K₂ * ε ^ (3 / 2 : ℝ) + KN * ε ^ (((((N + 2 : ℕ) : ℝ)) + 1) / 2) := by
      rw [show (fun u ↦ (|u - uStar| ^ 2 + |u - uStar| ^ (N + 2)) * gaussKernel lam uStar ε u) =
          fun u ↦ |u - uStar| ^ 2 * gaussKernel lam uStar ε u +
            |u - uStar| ^ (N + 2) * gaussKernel lam uStar ε u from funext fun _ ↦ by ring,
        integral_add hi2 hiN, hK₂ uStar hε, hKN uStar hε]
      norm_num
    refine h1.trans ?_
    rw [← hmom, ← integral_const_mul]
    exact setIntegral_le_integral (hiSum.const_mul _) (Eventually.of_forall fun u ↦
      mul_nonneg (mul_nonneg hC (rpow_pos_of_pos hε _).le)
        (mul_nonneg (by positivity) (gaussKernel_pos lam uStar ε u).le))
  have hεN : ε ^ (((((N + 2 : ℕ) : ℝ)) + 1) / 2) ≤ ε ^ (3 / 2 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_ge hε hε1.le ?_
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hKN_nn : 0 ≤ KN := by
    have := hKN uStar hε
    have hint_nn : 0 ≤ ∫ u : ℝ, |u - uStar| ^ (N + 2) * gaussKernel lam uStar ε u :=
      integral_nonneg fun _ ↦ mul_nonneg (by positivity) (gaussKernel_pos _ _ _ _).le
    have hpow_pos : 0 < ε ^ (((((N + 2 : ℕ) : ℝ)) + 1) / 2) := rpow_pos_of_pos hε _
    nlinarith
  have hrpow : ε ^ (-(5 / 2 : ℝ)) * (ε ^ (2 : ℝ) * ε ^ (3 / 2 : ℝ)) = ε := by
    rw [← mul_assoc, ← rpow_add hε, ← rpow_add hε]; norm_num
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_mul, abs_of_pos (rpow_pos_of_pos hε _),
    abs_of_pos hε]
  calc
    ε ^ (-(5 / 2 : ℝ)) * |∫ u in Ioi (0 : ℝ), F ε u * gaussKernel lam uStar ε u| ≤
        ε ^ (-(5 / 2 : ℝ)) * ((C * ε ^ (2 : ℝ)) * ((K₂ + KN) * ε ^ (3 / 2 : ℝ))) := by
      gcongr; exact hle.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    _ = ε ^ (-(5 / 2 : ℝ)) * (ε ^ (2 : ℝ) * ε ^ (3 / 2 : ℝ)) * (C * (K₂ + KN)) := by ring
    _ = C * (K₂ + KN) * ε := by rw [hrpow]; ring

private lemma tendsto_Gamma_add_div_rpow_mul_Gamma_unit {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Tendsto (fun n : ℕ ↦ Real.Gamma (n + s) / ((n : ℝ) ^ s * Real.Gamma n)) atTop (𝓝 1) := by
  have hfeq : ∀ {y : ℝ}, 0 < y → (Real.log ∘ Real.Gamma) (y + 1) =
      (Real.log ∘ Real.Gamma) y + Real.log y := by
    intro y hy
    simp only [Function.comp_apply]
    rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm]
  have hlog_lim : Tendsto
      (fun n : ℕ ↦ Real.log (Real.Gamma (n + s) / ((n : ℝ) ^ s * Real.Gamma n)))
      atTop (𝓝 0) := by
    have hlow : ∀ᶠ n : ℕ in atTop, s * Real.log (((n : ℝ) - 1) / (n : ℝ)) ≤
        Real.log (Real.Gamma (n + s) / ((n : ℝ) ^ s * Real.Gamma n)) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hge := Real.BohrMollerup.f_add_nat_ge Real.convexOn_log_Gamma hfeq hn hs0
      simp only [Function.comp_apply] at hge
      have hG_pos : 0 < Real.Gamma n := Real.Gamma_pos_of_pos hn_pos
      have hGs_pos : 0 < Real.Gamma (n + s) := Real.Gamma_pos_of_pos (by positivity)
      have hrp_pos : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos hn_pos s
      rw [Real.log_div hGs_pos.ne' (mul_pos hrp_pos hG_pos).ne',
        Real.log_mul hrp_pos.ne' hG_pos.ne', Real.log_rpow hn_pos,
        Real.log_div hn1_pos.ne' hn_pos.ne']
      linarith
    have hup : ∀ᶠ n : ℕ in atTop,
        Real.log (Real.Gamma (n + s) / ((n : ℝ) ^ s * Real.Gamma n)) ≤ 0 := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn_ne : n ≠ 0 := by omega
      have hle := Real.BohrMollerup.f_add_nat_le Real.convexOn_log_Gamma hfeq hn_ne hs0 hs1
      simp only [Function.comp_apply] at hle
      have hG_pos : 0 < Real.Gamma n := Real.Gamma_pos_of_pos hn_pos
      have hGs_pos : 0 < Real.Gamma (n + s) := Real.Gamma_pos_of_pos (by positivity)
      have hrp_pos : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos hn_pos s
      rw [Real.log_div hGs_pos.ne' (mul_pos hrp_pos hG_pos).ne',
        Real.log_mul hrp_pos.ne' hG_pos.ne', Real.log_rpow hn_pos]
      linarith
    have hsub1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn0]
    have hlow_lim : Tendsto (fun n : ℕ ↦ s * Real.log (((n : ℝ) - 1) / (n : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.log_one] using
        ((Real.continuousAt_log one_ne_zero).tendsto.comp hsub1).const_mul s
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds hlow hup
  have hexp_lim : Tendsto
      (fun n : ℕ ↦ Real.exp (Real.log (Real.Gamma (n + s) / ((n : ℝ) ^ s * Real.Gamma n))))
      atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hlog_lim
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact Real.exp_log (div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Real.rpow_pos_of_pos hn_pos s) (Real.Gamma_pos_of_pos hn_pos)))

private lemma tendsto_Gamma_add_div_rpow_mul_Gamma (a : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.Gamma (n + a) / ((n : ℝ) ^ a * Real.Gamma n)) atTop (𝓝 1) := by
  have hup : ∀ b : ℝ,
      Tendsto (fun n : ℕ ↦ Real.Gamma (n + b) / ((n : ℝ) ^ b * Real.Gamma n)) atTop (𝓝 1) →
      Tendsto (fun n : ℕ ↦ Real.Gamma (n + (b + 1)) / ((n : ℝ) ^ (b + 1) * Real.Gamma n))
        atTop (𝓝 1) := by
    intro b hb
    have hfac : Tendsto (fun n : ℕ ↦ ((n : ℝ) + b) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + b * (n : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul b)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn0]
    have hmul : Tendsto (fun n : ℕ ↦ (((n : ℝ) + b) / (n : ℝ)) *
        (Real.Gamma (n + b) / ((n : ℝ) ^ b * Real.Gamma n))) atTop (𝓝 1) := by
      simpa using hfac.mul hb
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil |b| + 1)] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnb_pos : (0 : ℝ) < (n : ℝ) + b := by
      have h1 : |b| ≤ Nat.ceil |b| := Nat.le_ceil |b|
      have h2 : (Nat.ceil |b| + 1 : ℝ) < n := by exact_mod_cast hn
      linarith [neg_abs_le b]
    rw [show (n : ℝ) + (b + 1) = ((n : ℝ) + b) + 1 by ring,
      Real.Gamma_add_one hnb_pos.ne', Real.rpow_add hn_pos, Real.rpow_one]
    field_simp [hn_pos.ne']
  have hdown : ∀ b : ℝ,
      Tendsto (fun n : ℕ ↦ Real.Gamma (n + (b + 1)) / ((n : ℝ) ^ (b + 1) * Real.Gamma n))
        atTop (𝓝 1) →
      Tendsto (fun n : ℕ ↦ Real.Gamma (n + b) / ((n : ℝ) ^ b * Real.Gamma n)) atTop (𝓝 1) := by
    intro b hb
    have hfac : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + b)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + b * (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.add
          (tendsto_one_div_atTop_nhds_zero_nat.const_mul b)).inv₀
          (by norm_num : (1 : ℝ) + b * 0 ≠ 0)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (Nat.ceil |b| + 1)] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hnb_pos : (0 : ℝ) < (n : ℝ) + b := by
        have h1 : |b| ≤ Nat.ceil |b| := Nat.le_ceil |b|
        have h2 : (Nat.ceil |b| + 1 : ℝ) < n := by exact_mod_cast hn
        linarith [neg_abs_le b]
      field_simp [hn_pos.ne', hnb_pos.ne']
    have hmul : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + b)) *
        (Real.Gamma (n + (b + 1)) / ((n : ℝ) ^ (b + 1) * Real.Gamma n))) atTop (𝓝 1) := by
      simpa using hfac.mul hb
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil |b| + 1)] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnb_pos : (0 : ℝ) < (n : ℝ) + b := by
      have h1 : |b| ≤ Nat.ceil |b| := Nat.le_ceil |b|
      have h2 : (Nat.ceil |b| + 1 : ℝ) < n := by exact_mod_cast hn
      linarith [neg_abs_le b]
    rw [show (n : ℝ) + (b + 1) = ((n : ℝ) + b) + 1 by ring,
      Real.Gamma_add_one hnb_pos.ne', Real.rpow_add hn_pos, Real.rpow_one]
    field_simp [hn_pos.ne', hnb_pos.ne']
  let m : ℤ := ⌈a⌉ - 1
  let s : ℝ := a - m
  have hs0 : 0 < s := by
    have : (⌈a⌉ : ℝ) < a + 1 := Int.ceil_lt_add_one a
    dsimp only [s, m]; push_cast; linarith
  have hs1 : s ≤ 1 := by
    have : a ≤ ⌈a⌉ := Int.le_ceil a
    dsimp only [s, m]; push_cast; linarith
  have hbase := tendsto_Gamma_add_div_rpow_mul_Gamma_unit hs0 hs1
  by_cases hm : 0 ≤ m
  · have hm_eq : (m : ℝ) = (m.toNat : ℕ) := by
      exact_mod_cast (Int.toNat_of_nonneg hm).symm
    have hshift : ∀ k : ℕ,
        Tendsto (fun n : ℕ ↦ Real.Gamma (n + (s + k)) / ((n : ℝ) ^ (s + k) * Real.Gamma n))
          atTop (𝓝 1) := by
      intro k
      induction k with
      | zero => simpa using hbase
      | succ k ih => simpa only [Nat.cast_succ, ← add_assoc] using hup (s + k) ih
    have ha_eq : a = s + (m.toNat : ℕ) := by dsimp only [s]; rw [← hm_eq]; ring
    simpa only [← ha_eq] using hshift m.toNat
  · have hm_neg : 0 ≤ -m := by omega
    have hm_eq : (-m : ℝ) = ((-m).toNat : ℕ) := by
      exact_mod_cast (Int.toNat_of_nonneg hm_neg).symm
    have hshift : ∀ k : ℕ,
        Tendsto (fun n : ℕ ↦ Real.Gamma (n + (s - k)) / ((n : ℝ) ^ (s - k) * Real.Gamma n))
          atTop (𝓝 1) := by
      intro k
      induction k with
      | zero => simpa using hbase
      | succ k ih =>
        apply hdown (s - (k + 1 : ℕ))
        have hrew : s - (k + 1 : ℕ) + 1 = s - (k : ℕ) := by push_cast; ring
        simpa only [hrew] using ih
    have ha_eq : a = s - ((-m).toNat : ℕ) := by dsimp only [s]; rw [← hm_eq]; ring
    simpa only [← ha_eq] using hshift (-m).toNat

/-- Real-shifted Stirling's formula: for any $a \in \mathbb{R}$,
$\Gamma(n + a) / (\sqrt{2\pi}\,n^{n + a - 1/2} e^{-n}) \to 1$ as $n \to \infty$. -/
theorem tendsto_Gamma_add_stirling (a : ℝ) :
    Tendsto (fun n : ℕ ↦
        Real.Gamma ((n : ℝ) + a) /
          (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) + a - 1 / 2) * Real.exp (-(n : ℝ))))
      atTop (𝓝 1) := by
  have hst : Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq n / Real.sqrt Real.pi) atTop (𝓝 1) := by
    have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)
    rwa [div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'] at h1
  have hG0 : Tendsto (fun n : ℕ ↦
      Real.Gamma (n : ℝ) /
        (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n : ℝ))))
      atTop (𝓝 1) := by
    refine hst.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hfac : (Nat.factorial n : ℝ) = (n : ℝ) * Real.Gamma (n : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.Gamma_nat_eq_factorial]
    have hsqrt2n : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow (n : ℝ)]
    have hexp_pow : ((n : ℝ) / Real.exp 1) ^ n = (n : ℝ) ^ (n : ℝ) * Real.exp (-(n : ℝ)) := by
      rw [div_pow, Real.rpow_natCast, Real.exp_neg, ← Real.exp_nat_mul, div_eq_mul_inv, mul_one]
    have hrp_n : (n : ℝ) ^ (n : ℝ) = (n : ℝ) ^ ((n : ℝ) - 1 / 2) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul zero_le_two Real.pi
    have hsq2_n : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [Stirling.stirlingSeq, hfac, hsqrt2n, hexp_pow, hsqrt2pi, hrp_n]
    have hne1 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hne2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hne3 : Real.exp (-(n : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    have hne4 : (n : ℝ) ^ ((n : ℝ) - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    calc
      (n : ℝ) * Real.Gamma (n : ℝ) /
            (Real.sqrt 2 * (n : ℝ) ^ (1 / 2 : ℝ) *
              ((n : ℝ) ^ ((n : ℝ) - 1 / 2) * (n : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(n : ℝ)))) /
          Real.sqrt Real.pi =
        (n : ℝ) * Real.Gamma (n : ℝ) /
          (Real.sqrt 2 * Real.sqrt Real.pi * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) *
            (n : ℝ) ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n : ℝ))) := by ring
      _ = (n : ℝ) * Real.Gamma (n : ℝ) /
          (Real.sqrt 2 * Real.sqrt Real.pi * (n : ℝ) *
            (n : ℝ) ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n : ℝ))) := by rw [hsq2_n]
      _ = Real.Gamma (n : ℝ) /
          (Real.sqrt 2 * Real.sqrt Real.pi *
            (n : ℝ) ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n : ℝ))) := by
          field_simp [hn_pos.ne', hne1, hne2, hne3, hne4]
  have hmul : Tendsto (fun n : ℕ ↦
      (Real.Gamma (n + a) / ((n : ℝ) ^ a * Real.Gamma n)) *
        (Real.Gamma (n : ℝ) /
          (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n : ℝ)))))
      atTop (𝓝 1) := by
    simpa using (tendsto_Gamma_add_div_rpow_mul_Gamma a).mul hG0
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hG_ne : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
  have hrp_sum : (n : ℝ) ^ a * (n : ℝ) ^ ((n : ℝ) - 1 / 2) = (n : ℝ) ^ ((n : ℝ) + a - 1 / 2) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  rw [← hrp_sum]
  field_simp [hG_ne, (Real.rpow_pos_of_pos hn_pos a).ne',
    (Real.rpow_pos_of_pos hn_pos ((n : ℝ) - 1 / 2)).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne', (Real.exp_pos _).ne']

/-- Exponential smallness of `gaussKernel lam uStar ε 0` as `ε → 0⁺`. -/
theorem isExpSmall_gaussKernel_at_zero {lam uStar : ℝ} (hlam : 0 < lam) (huStar : 0 < uStar) :
    IsExpSmall (fun ε ↦ gaussKernel lam uStar ε 0) := (isExpSmall_iff _).mpr
  ⟨1, zero_lt_one, lam * uStar ^ 2 / 2, by positivity, Eventually.of_forall fun ε ↦ by
    rw [gaussKernel_def, abs_of_pos (Real.exp_pos _), one_mul]
    exact le_of_eq (by congr 1; ring)⟩

/-- Product of `f = O(ε^p)` on the left and an exponentially small `r` is exponentially small. -/
theorem isExpSmall_mul_isBigO_rpow_left {f r : ℝ → ℝ} {p : ℝ}
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p)) (hr : IsExpSmall r) :
    IsExpSmall (fun ε ↦ f ε * r ε) := by
  obtain ⟨M, hM⟩ := hf.bound
  refine ((hr.mul_rpow p).const_mul (max M 1)).of_abs_le ?_
  filter_upwards [self_mem_nhdsWithin, hM] with ε (hε : 0 < ε) hMε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hε p)] at hMε
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hε p),
    abs_of_nonneg (zero_le_one.trans (le_max_right M 1))]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (hMε.trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (rpow_pos_of_pos hε p).le))
    (abs_nonneg (r ε))

/-- Product of an exponentially small `r` on the left and `f = O(ε^p)` is exponentially small. -/
theorem isExpSmall_mul_isBigO_rpow_right {r f : ℝ → ℝ} {p : ℝ}
    (hr : IsExpSmall r) (hf : f =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p)) :
    IsExpSmall (fun ε ↦ r ε * f ε) := by
  simpa only [mul_comm] using isExpSmall_mul_isBigO_rpow_left hf hr

private lemma isBigO_rpow_zero_const (c : ℝ) :
    (fun _ : ℝ ↦ c) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ)) :=
  Asymptotics.IsBigO.of_bound |c| (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])

/-- Multiplying `O(ε^p)` by `O(ε^0)` preserves `O(ε^p)`. -/
theorem isBigO_rpow_zero_mul {f g : ℝ → ℝ} {p : ℝ}
    (hf : f =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p)) (hg : g =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ))) :
    (fun ε ↦ f ε * g ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p) :=
  (hf.mul hg).congr' EventuallyEq.rfl
    (Eventually.of_forall fun ε ↦ by dsimp only; rw [rpow_zero, mul_one])

/-- Product rule for `O(ε)` approximations `f ε - a = O(id)` and `g ε - b = O(id)`. -/
theorem isBigO_id_mul_of_sub {f g : ℝ → ℝ} {a b : ℝ}
    (hf : (fun ε ↦ f ε - a) =O[𝓝[>] (0 : ℝ)] id) (hg : (fun ε ↦ g ε - b) =O[𝓝[>] (0 : ℝ)] id) :
    (fun ε ↦ f ε * g ε - a * b) =O[𝓝[>] (0 : ℝ)] id := by
  have hfg : (fun ε ↦ (f ε - a) * (g ε - b)) =O[𝓝[>] (0 : ℝ)] id :=
    (hf.mul hg).trans <| Asymptotics.IsBigO.of_bound 1 <| by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε ⟨hε, _⟩
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_mul, abs_of_pos hε]; nlinarith
  exact ((hfg.add (hg.const_mul_left a)).add (hf.const_mul_left b)).congr'
    (Eventually.of_forall fun ε ↦ by dsimp only; ring) EventuallyEq.rfl

/-- Any function with `f ε - a = O(id)` is `O(ε^0)` as `ε → 0⁺`. -/
theorem isBigO_rpow_zero_of_sub_id {f : ℝ → ℝ} {a : ℝ}
    (hf : (fun ε ↦ f ε - a) =O[𝓝[>] (0 : ℝ)] id) :
    f =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ)) := by
  have h1 : (fun ε ↦ f ε - a) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ)) :=
    hf.trans <| Asymptotics.IsBigO.of_bound 1 <| by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε ⟨hε, hε1⟩
      rw [rpow_zero, norm_one, mul_one, Real.norm_eq_abs, id_eq, abs_of_pos hε]; exact hε1.le
  exact (h1.add (isBigO_rpow_zero_const a)).congr'
    (Eventually.of_forall fun ε ↦ sub_add_cancel (f ε) a) EventuallyEq.rfl

/-- Boundary evaluation at `u = 0` of a `C^1` family of order `0` is `O(ε^0)`. -/
theorem isBigO_rpow_zero_eval_c1 {ϕ : ℝ → ℝ → ℝ} {uStar : ℝ}
    (hϕ_c1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ≥ 0, ContDiffAt ℝ 1 (ϕ ε) u)
    (hϕ_ord : IsPolyBoundedOrderOnIoi ϕ uStar 0) :
    (fun ε ↦ ϕ ε 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ)) :=
  isBigO_rpow_eval_zero_of_cont
    (hϕ_c1.mono fun _ h ↦ (h 0 le_rfl).continuousAt.continuousWithinAt) hϕ_ord

/-- Derivative of `fun u ↦ f u + c * g u`. -/
theorem deriv_add_const_mul_fun {f g : ℝ → ℝ} (c u : ℝ)
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    deriv (fun u' ↦ f u' + c * g u') u = deriv f u + c * deriv g u :=
  (hf.hasDerivAt.fun_add (hg.hasDerivAt.const_mul c)).deriv

/-- Self-difference remainder `f ε u - f ε u` has `IsPolyBoundedOrderOnIoi` of any order `p`. -/
theorem rem_sub_self (f : ℝ → ℝ → ℝ) (uStar p : ℝ) :
    IsPolyBoundedOrderOnIoi (fun ε u ↦ f ε u - f ε u) uStar p :=
  (IsPolyBoundedOrderOnIoi.zero uStar p).congr
    (Eventually.of_forall fun _ _ _ ↦ by simp only [sub_self])

/-- Derivative remainder of a linear `f0 + ε * f1` ansatz vanishes identically on `(0, ∞)`. -/
theorem deriv_twoTerm_rem {f0 f1 : ℝ → ℝ} (uStar p : ℝ)
    (h0 : ∀ u ≥ 0, ContDiffAt ℝ 1 f0 u) (h1 : ∀ u ≥ 0, ContDiffAt ℝ 1 f1 u) :
    IsPolyBoundedOrderOnIoi
      (fun ε u ↦ deriv (fun v ↦ f0 v + ε * f1 v) u - (deriv f0 u + ε * deriv f1 u)) uStar p :=
  (IsPolyBoundedOrderOnIoi.zero uStar p).congr (Eventually.of_forall fun ε u hu ↦ by
    rw [deriv_add_const_mul_fun ε u ((h0 u hu.le).differentiableAt one_ne_zero)
      ((h1 u hu.le).differentiableAt one_ne_zero), sub_self])

/-- Derivative identity for a three-term `f0 + ε * f1 + ε ^ 2 * f2` ansatz on `(0, ∞)`. -/
theorem deriv_threeTerm_eq {f0 f1 f2 : ℝ → ℝ}
    (h0 : ∀ u ≥ 0, ContDiffAt ℝ 1 f0 u) (h1 : ∀ u ≥ 0, ContDiffAt ℝ 1 f1 u)
    (h2 : ∀ u ≥ 0, ContDiffAt ℝ 1 f2 u) (ε u : ℝ) (hu : 0 < u) :
    deriv (fun v ↦ f0 v + ε * f1 v + ε ^ 2 * f2 v) u =
      deriv f0 u + ε * deriv f1 u + ε ^ 2 * deriv f2 u := by
  have hd01 : DifferentiableAt ℝ (fun v ↦ f0 v + ε * f1 v) u :=
    ((h0 u hu.le).differentiableAt one_ne_zero).add
      (((h1 u hu.le).differentiableAt one_ne_zero).const_mul ε)
  rw [deriv_fun_add hd01 (((h2 u hu.le).differentiableAt one_ne_zero).const_mul (ε ^ 2)),
    deriv_const_mul _ ((h2 u hu.le).differentiableAt one_ne_zero),
    deriv_add_const_mul_fun ε u ((h0 u hu.le).differentiableAt one_ne_zero)
      ((h1 u hu.le).differentiableAt one_ne_zero)]

/-- Two-term linearity of `Ioi 0` integrals weighted by `gaussKernel`. -/
theorem integral_gaussKernel_lin2 {lam uStar ε : ℝ} (f1 f2 : ℝ → ℝ) (c1 c2 : ℝ)
    (hlam : 0 < lam) (hε : 0 < ε)
    (hm1 : AEStronglyMeasurable f1 (volume.restrict (Ioi (0 : ℝ))))
    (hm2 : AEStronglyMeasurable f2 (volume.restrict (Ioi (0 : ℝ))))
    (hp1 : IsPolyBoundedOnIoi f1 uStar) (hp2 : IsPolyBoundedOnIoi f2 uStar) :
    c1 * (∫ u in Ioi (0 : ℝ), f1 u * gaussKernel lam uStar ε u) +
        c2 * (∫ u in Ioi (0 : ℝ), f2 u * gaussKernel lam uStar ε u) =
      ∫ u in Ioi (0 : ℝ), (c1 * f1 u + c2 * f2 u) * gaussKernel lam uStar ε u := by
  have h1 := integrableOn_mul_gaussKernel_Ioi hlam hε hm1 hp1
  have h2 := integrableOn_mul_gaussKernel_Ioi hlam hε hm2 hp2
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul c1) (h2.const_mul c2)]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring

/-- Three-term linearity of `Ioi 0` integrals weighted by `gaussKernel`. -/
theorem integral_gaussKernel_lin3 {lam uStar ε : ℝ} (f1 f2 f3 : ℝ → ℝ) (c1 c2 c3 : ℝ)
    (hlam : 0 < lam) (hε : 0 < ε)
    (hm1 : AEStronglyMeasurable f1 (volume.restrict (Ioi (0 : ℝ))))
    (hm2 : AEStronglyMeasurable f2 (volume.restrict (Ioi (0 : ℝ))))
    (hm3 : AEStronglyMeasurable f3 (volume.restrict (Ioi (0 : ℝ))))
    (hp1 : IsPolyBoundedOnIoi f1 uStar) (hp2 : IsPolyBoundedOnIoi f2 uStar)
    (hp3 : IsPolyBoundedOnIoi f3 uStar) :
    c1 * (∫ u in Ioi (0 : ℝ), f1 u * gaussKernel lam uStar ε u) +
        c2 * (∫ u in Ioi (0 : ℝ), f2 u * gaussKernel lam uStar ε u) +
        c3 * (∫ u in Ioi (0 : ℝ), f3 u * gaussKernel lam uStar ε u) =
      ∫ u in Ioi (0 : ℝ), (c1 * f1 u + c2 * f2 u + c3 * f3 u) * gaussKernel lam uStar ε u := by
  rw [integral_gaussKernel_lin2 f1 f2 c1 c2 hlam hε hm1 hm2 hp1 hp2,
    ← one_mul (∫ u in Ioi (0 : ℝ), (c1 * f1 u + c2 * f2 u) * gaussKernel lam uStar ε u),
    integral_gaussKernel_lin2 (fun u ↦ c1 * f1 u + c2 * f2 u) f3 1 c3 hlam hε
      ((hm1.const_mul c1).add (hm2.const_mul c2)) hm3
      ((hp1.const_mul c1).add (hp2.const_mul c2)) hp3]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring

/-- Extract `HasDerivAt` and measurability on `Ioi 0` from `ContDiffAt ℝ 1` on `[0, ∞)`. -/
theorem reg_of_contDiffAt_one {f : ℝ → ℝ} (hf : ∀ u ≥ 0, ContDiffAt ℝ 1 f u) :
    (∀ u ≥ 0, HasDerivAt f (deriv f u) u) ∧
      AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) ∧
      AEStronglyMeasurable (deriv f) (volume.restrict (Ioi (0 : ℝ))) :=
  ⟨fun u hu ↦ ((hf u hu).differentiableAt one_ne_zero).hasDerivAt,
    ContinuousOn.aestronglyMeasurable
      (fun u (hu : 0 < u) ↦ (hf u hu.le).continuousAt.continuousWithinAt) measurableSet_Ioi,
    ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ by
      have h0 : ContDiffAt ℝ 0 (deriv f) u := by
        simpa only [iteratedDeriv_one] using (hf u hu.le).derivWithin (m := 0) (by norm_num)
      exact h0.continuousAt.continuousWithinAt) measurableSet_Ioi⟩

private lemma contDiffAt_deriv_of_succ' {f : ℝ → ℝ} {uStar : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ)) f uStar) : ContDiffAt ℝ (n : ℕ) (deriv f) uStar := by
  simpa only [iteratedDeriv_one] using hf.derivWithin (m := (n : ℕ)) (by norm_cast)

/-- Smoothness of `fun u ↦ u - uStar` at `uStar` of any finite order `n`. -/
theorem contDiffAt_sub_const_fun (uStar : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (fun u : ℝ ↦ u - uStar) uStar := (contDiff_id.sub contDiff_const).contDiffAt

/-- Second iterated derivative Leibniz rule for pointwise products. -/
theorem iteratedDeriv_two_mul {f g : ℝ → ℝ} {uStar : ℝ}
    (hf : ContDiffAt ℝ 2 f uStar) (hg : ContDiffAt ℝ 2 g uStar) :
    iteratedDeriv 2 (fun u ↦ f u * g u) uStar = iteratedDeriv 2 f uStar * g uStar +
      2 * deriv f uStar * deriv g uStar + f uStar * iteratedDeriv 2 g uStar := by
  have h := iteratedDeriv_fun_mul (n := 2) hf hg
  change iteratedDeriv 2 (fun u ↦ f u * g u) uStar = _ at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.choose_zero_right, Nat.choose_succ_self_right, Nat.choose_self, Nat.cast_one,
    Nat.sub_self, show (2 - 1 : ℕ) = 1 from rfl, iteratedDeriv_zero, iteratedDeriv_one]; ring

/-- Fourth iterated derivative Leibniz rule for pointwise products. -/
theorem iteratedDeriv_four_mul {f g : ℝ → ℝ} {uStar : ℝ}
    (hf : ContDiffAt ℝ 4 f uStar) (hg : ContDiffAt ℝ 4 g uStar) :
    iteratedDeriv 4 (fun u ↦ f u * g u) uStar =
      iteratedDeriv 4 f uStar * g uStar + 4 * iteratedDeriv 3 f uStar * deriv g uStar +
        6 * iteratedDeriv 2 f uStar * iteratedDeriv 2 g uStar +
        4 * deriv f uStar * iteratedDeriv 3 g uStar + f uStar * iteratedDeriv 4 g uStar := by
  have h := iteratedDeriv_fun_mul (n := 4) hf hg
  change iteratedDeriv 4 (fun u ↦ f u * g u) uStar = _ at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  have hc2 : Nat.choose 4 2 = 6 := by decide
  have hc3 : Nat.choose 4 3 = 4 := by decide
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, hc2, hc3, Nat.cast_one,
    Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self, show (4 - 1 : ℕ) = 3 from rfl,
    show (4 - 2 : ℕ) = 2 from rfl, show (4 - 3 : ℕ) = 1 from rfl,
    iteratedDeriv_zero, iteratedDeriv_one]; ring

/-- Second iterated derivative of `(u - uStar) * g u` at `uStar`. -/
theorem iteratedDeriv_two_sub_mul {g : ℝ → ℝ} {uStar : ℝ} (hg : ContDiffAt ℝ 2 g uStar) :
    iteratedDeriv 2 (fun u ↦ (u - uStar) * g u) uStar = 2 * deriv g uStar := by
  have hd1 : deriv (fun u : ℝ ↦ u - uStar) = fun _ ↦ 1 :=
    funext fun u ↦ by rw [deriv_sub_const, deriv_id'']
  rw [iteratedDeriv_two_mul (contDiffAt_sub_const_fun uStar 2) hg,
    show deriv (fun u : ℝ ↦ u - uStar) uStar = 1 by rw [hd1],
    show iteratedDeriv 2 (fun u : ℝ ↦ u - uStar) uStar = 0 by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const], sub_self]; ring

/-- Higher iterated derivatives of `fun u ↦ deriv W u - c` equal `iteratedDeriv (m + 2) W`. -/
theorem iteratedDeriv_succ_deriv_sub_const {W : ℝ → ℝ} (c : ℝ) {uStar : ℝ} (m : ℕ)
    (hW : ContDiffAt ℝ ((m + 2 : ℕ)) W uStar) :
    iteratedDeriv (m + 1) (fun u ↦ deriv W u - c) uStar = iteratedDeriv (m + 2) W uStar := by
  rw [iteratedDeriv_fun_sub (contDiffAt_deriv_of_succ' hW) contDiffAt_const, iteratedDeriv_const,
    ite_eq_right_iff.mpr (Nat.succ_ne_zero m).elim, sub_zero, ← iteratedDeriv_succ']

/-- Second and fourth iterated derivatives of `(u - uStar) ^ 2` at `uStar`. -/
theorem iteratedDeriv_sub_sq (uStar : ℝ) :
    iteratedDeriv 2 (fun u : ℝ ↦ (u - uStar) ^ 2) uStar = 2 ∧
      iteratedDeriv 4 (fun u : ℝ ↦ (u - uStar) ^ 2) uStar = 0 := by
  have hd1 : deriv (fun u : ℝ ↦ (u - uStar) ^ 2) = fun u ↦ 2 * (u - uStar) := funext fun u ↦ by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      (((hasDerivAt_id' u).sub_const uStar).fun_pow 2).deriv
  have hd2 : deriv (fun u : ℝ ↦ 2 * (u - uStar)) = fun _ ↦ 2 := funext fun u ↦ by
    simpa only [mul_one] using (((hasDerivAt_id' u).sub_const uStar).const_mul 2).deriv
  exact ⟨by rw [iteratedDeriv_succ', hd1, iteratedDeriv_one, hd2],
    by rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_const]; simp⟩

/-- Polynomial growth product bound `(1 + x^n) * (1 + x^m) ≤ 3 * (1 + x^(n + m))` for `x ≥ 0`. -/
theorem prod_one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (n m : ℕ) :
    (1 + x ^ n) * (1 + x ^ m) ≤ 3 * (1 + x ^ (n + m)) := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 := pow_le_one₀ hx hx1 (n := n); have h2 := pow_le_one₀ hx hx1 (n := m)
    have hnm : x ^ n * x ^ m = x ^ (n + m) := (pow_add x n m).symm
    have hp : 0 ≤ x ^ (n + m) := pow_nonneg hx _
    calc (1 + x ^ n) * (1 + x ^ m) = 1 + x ^ n + x ^ m + x ^ (n + m) := by rw [← hnm]; ring
      _ ≤ 1 + 1 + 1 + x ^ (n + m) := by linarith
      _ ≤ 3 * (1 + x ^ (n + m)) := by linarith
  · have h1 : x ^ n ≤ x ^ (n + m) := pow_le_pow_right₀ hx1.le (Nat.le_add_right n m)
    have h2 : x ^ m ≤ x ^ (n + m) := pow_le_pow_right₀ hx1.le (Nat.le_add_left m n)
    have hp : 0 ≤ x ^ (n + m) := pow_nonneg hx _
    calc (1 + x ^ n) * (1 + x ^ m) = 1 + x ^ n + x ^ m + x ^ (n + m) := by rw [pow_add]; ring
      _ ≤ 1 + x ^ (n + m) + x ^ (n + m) + x ^ (n + m) := by linarith
      _ ≤ 3 * (1 + x ^ (n + m)) := by linarith

/-- Product of two spatially polynomially bounded families whose `ε`-orders sum to `2` and whose
`|u - uStar|`-exponents sum to `2` integrates against `ε^(-5/2) * gaussKernel` to `O(id)`. -/
theorem isBigO_five_halves_sq_prod {lam uStar : ℝ} (hlam : 0 < lam)
    {A B : ℝ → ℝ → ℝ} {p q a b : ℕ} (hpq : p + q = 2) (hab : a + b = 2)
    (h_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun u ↦ A ε u * B ε u) (volume.restrict (Ioi (0 : ℝ))))
    (hA : ∃ C ≥ 0, ∃ N : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0,
      |A ε u| ≤ C * ε ^ p * |u - uStar| ^ a * (1 + |u - uStar| ^ N))
    (hB : ∃ C ≥ 0, ∃ N : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0,
      |B ε u| ≤ C * ε ^ q * |u - uStar| ^ b * (1 + |u - uStar| ^ N)) :
    (fun ε ↦ ε ^ (-(5 / 2 : ℝ)) *
      ∫ u in Ioi (0 : ℝ), (A ε u * B ε u) * gaussKernel lam uStar ε u) =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨C1, hC1, N1, hN1⟩ := hA; obtain ⟨C2, hC2, N2, hN2⟩ := hB
  refine isBigO_id_rpow_neg_five_halves_sq_sub_mul_gaussKernel hlam h_m
    ⟨3 * C1 * C2, by positivity, N1 + N2, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hN1, hN2] with ε (hε : 0 < ε) h1 h2 u hu
  rw [abs_mul, rpow_two]
  have hm1 := mul_le_mul (h1 u hu) (h2 u hu) (abs_nonneg _) (by positivity)
  have hpr := prod_one_add_pow_le (abs_nonneg (u - uStar)) N1 N2
  have hep : ε ^ p * ε ^ q = ε ^ 2 := by rw [← pow_add, hpq]
  have hua : |u - uStar| ^ a * |u - uStar| ^ b = |u - uStar| ^ 2 := by rw [← pow_add, hab]
  calc |A ε u| * |B ε u|
      ≤ (C1 * C2 * (ε ^ p * ε ^ q) * (|u - uStar| ^ a * |u - uStar| ^ b)) *
          ((1 + |u - uStar| ^ N1) * (1 + |u - uStar| ^ N2)) := by
        simpa only [← mul_assoc] using hm1.trans_eq (by ring)
    _ ≤ (C1 * C2 * ε ^ 2 * |u - uStar| ^ 2) * (3 * (1 + |u - uStar| ^ (N1 + N2))) := by
        rw [hep, hua]; exact mul_le_mul_of_nonneg_left hpr (by positivity)
    _ = 3 * C1 * C2 * ε ^ 2 * |u - uStar| ^ 2 * (1 + |u - uStar| ^ (N1 + N2)) := by ring

end

end Papers.arxiv_2510_20781
