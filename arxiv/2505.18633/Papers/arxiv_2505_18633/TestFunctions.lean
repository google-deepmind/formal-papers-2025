module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makoto Nakamura, Takuma Yoshizumi,
   "Nonexistence of global weak solutions of Klein-Gordon equations with gauge variant
   semilinear terms in Friedmann-Lemaître-Robertson-Walker spacetimes", arXiv:2505.18633 (v1),
   https://arxiv.org/abs/2505.18633v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2505_18633.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Compactly Supported $C^2$ Test Functions for Semilinear Klein-Gordon Blow-Up

This module constructs the smooth temporal and spatial cutoff functions used in the test-function
blow-up argument for semilinear Klein-Gordon equations in FLRW spacetimes, proves their $C^2$
regularity and compact support when raised to the conjugate exponent $p' > 1$, and establishes the
pointwise second-order time derivative and spatial Laplacian bounds.

## Main declarations

* `Papers.arxiv_2505_18633.timeCutoff`, `Papers.arxiv_2505_18633.spaceCutoff`: one-sided
  temporal and radial spatial smooth cutoff functions built from `Real.smoothTransition` cubed.
* `Papers.arxiv_2505_18633.scaledSpacetimeCutoff`,
  `Papers.arxiv_2505_18633.scaledSpacetimeCutoffPow`: rescaled cutoff $\psi_R(t, x)$ and its
  $p'$-th power $\psi_R(t, x)^{p'}$.
* `Papers.arxiv_2505_18633.contDiff_scaledSpacetimeCutoffPow`: $C^2$ regularity of $\psi_R^{p'}$
  for $p' > 1$.
* `Papers.arxiv_2505_18633.exists_bound_deriv2_t_scaledSpacetimeCutoffPow`: pointwise bound on
  $|\partial_t^2 \psi_R^{p'}(t, x)|$ supported in $\{R/2 \le t \le R\} \times \{|x| \le R\}$.
* `Papers.arxiv_2505_18633.exists_bound_laplacian_scaledSpacetimeCutoffPow`: pointwise bound on
  $|\Delta \psi_R^{p'}(t, x)|$ supported in $\{0 \le t \le R\} \times \{R/2 \le |x| \le R\}$.
* `Papers.arxiv_2505_18633.compactScaledSpacetimeCutoffPow`: two-sided compactly supported
  extension on $\mathbb{R} \times \mathbb{R}^n$ agreeing identically with $\psi_R^{p'}$ on
  $[-R/2, \infty) \times \mathbb{R}^n$.

## Source correspondence

* `arXiv:2505.18633v1`, Section 2: equations `(Blow-Up-500)`–`(Blow-Up-1000-x)`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2505_18633

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

/-- Smooth temporal cutoff $\eta(t) = \psi(2 - 2t)^3$, equal to $1$ for $t \le 1/2$ and $0$ for
$t \ge 1$. Cubing ensures that $\eta(t)^{p'} = \psi(2 - 2t)^{3p'}$ has exponent $3p' > 3 > 2$ for
any $p' > 1$, avoiding any singularity at $\eta = 0$. -/
noncomputable def timeCutoff (t : ℝ) : ℝ :=
  (Real.smoothTransition (2 - 2 * t)) ^ 3

lemma timeCutoff_def (t : ℝ) :
    timeCutoff t = (Real.smoothTransition (2 - 2 * t)) ^ 3 := by rfl

/-- Smooth radial spatial cutoff $\phi(x) = \psi(2 - 2\|x\|)^3$, equal to $1$ for $\|x\| \le 1/2$
and $0$ for $\|x\| \ge 1$. -/
noncomputable def spaceCutoff {n : ℕ} (x : Space n) : ℝ :=
  (Real.smoothTransition (2 - 2 * ‖x‖)) ^ 3

lemma spaceCutoff_def {n : ℕ} (x : Space n) :
    spaceCutoff x = (Real.smoothTransition (2 - 2 * ‖x‖)) ^ 3 := by rfl

/-- Rescaled spacetime cutoff $\psi_R(t, x) = \eta(t/R)\phi(x/R)$. -/
noncomputable def scaledSpacetimeCutoff {n : ℕ} (R t : ℝ) (x : Space n) : ℝ :=
  timeCutoff (t / R) * spaceCutoff ((R⁻¹) • x)

lemma scaledSpacetimeCutoff_def {n : ℕ} (R t : ℝ) (x : Space n) :
    scaledSpacetimeCutoff R t x = timeCutoff (t / R) * spaceCutoff ((R⁻¹) • x) := by rfl

/-- Power test function $\psi_R(t, x)^{p'}$. -/
noncomputable def scaledSpacetimeCutoffPow {n : ℕ} (R p' t : ℝ) (x : Space n) : ℝ :=
  (scaledSpacetimeCutoff R t x) ^ p'

lemma scaledSpacetimeCutoffPow_def {n : ℕ} (R p' t : ℝ) (x : Space n) :
    scaledSpacetimeCutoffPow R p' t x = (scaledSpacetimeCutoff R t x) ^ p' := by rfl

/-- Auxiliary radial profile $\rho(r) = \psi(2 - 2\sqrt{r})$ on $\mathbb{R}$, identically equal to
$1$ for $r \le 1/4$ and $0$ for $r \ge 1$. -/
private noncomputable def radialBase (r : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * Real.sqrt r)

private lemma radialBase_nonneg (r : ℝ) : 0 ≤ radialBase r :=
  Real.smoothTransition.nonneg _

private lemma radialBase_le_one (r : ℝ) : radialBase r ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma radialBase_eq_one_of_le {r : ℝ} (hr : r ≤ 1 / 4) : radialBase r = 1 := by
  have hsq : Real.sqrt r ≤ 1 / 2 := by
    rcases le_or_gt r 0 with hr0 | hr0
    · rw [Real.sqrt_eq_zero_of_nonpos hr0]
      norm_num
    · have h4 : Real.sqrt ((1 / 2 : ℝ) ^ 2) = 1 / 2 := Real.sqrt_sq (by norm_num)
      calc Real.sqrt r ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 1 / 2 := h4
  exact Real.smoothTransition.one_of_one_le (by linarith)

private lemma radialBase_eq_zero_of_ge {r : ℝ} (hr : 1 ≤ r) : radialBase r = 0 := by
  have hsq : 1 ≤ Real.sqrt r := by
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hr
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma contDiff_radialBase : ContDiff ℝ ∞ radialBase := by
  rw [contDiff_iff_contDiffAt]
  intro r
  rcases lt_or_ge r (1 / 4) with hr | hr
  · have hev : radialBase =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      exact radialBase_eq_one_of_le hs.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hr0 : r ≠ 0 := by linarith
    exact Real.smoothTransition.contDiffAt.comp r
      (contDiffAt_const.sub (contDiffAt_const.mul (Real.contDiffAt_sqrt hr0)))

private lemma spaceCutoff_eq_radialBase {n : ℕ} (x : Space n) :
    spaceCutoff x = (radialBase (‖x‖ ^ 2)) ^ 3 := by
  simp [spaceCutoff, radialBase, Real.sqrt_sq (norm_nonneg x)]

/-- The temporal cutoff `timeCutoff` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_timeCutoff : ContDiff ℝ ∞ timeCutoff :=
  (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))).pow 3

/-- The temporal cutoff `timeCutoff` is everywhere nonnegative. -/
theorem timeCutoff_nonneg (t : ℝ) : 0 ≤ timeCutoff t :=
  pow_nonneg (Real.smoothTransition.nonneg _) 3

/-- The temporal cutoff `timeCutoff` is bounded above by $1$. -/
theorem timeCutoff_le_one (t : ℝ) : timeCutoff t ≤ 1 :=
  pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

/-- For $t \le 1/2$, `timeCutoff t = 1`. -/
theorem timeCutoff_eq_one_of_le {t : ℝ} (ht : t ≤ 1 / 2) : timeCutoff t = 1 := by
  simp [timeCutoff, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 2 * t)]

/-- For $1 \le t$, `timeCutoff t = 0`. -/
theorem timeCutoff_eq_zero_of_ge {t : ℝ} (ht : 1 ≤ t) : timeCutoff t = 0 := by
  simp [timeCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 2 * t ≤ 0)]

/-- The spatial cutoff `spaceCutoff` is smooth ($C^\infty$) on $\mathbb{R}^n$. -/
theorem contDiff_spaceCutoff (n : ℕ) : ContDiff ℝ ∞ (spaceCutoff (n := n)) := by
  have h : (spaceCutoff (n := n)) = fun x ↦ (radialBase (‖x‖ ^ 2)) ^ 3 :=
    funext spaceCutoff_eq_radialBase
  rw [h]
  exact (contDiff_radialBase.comp (contDiff_norm_sq ℝ)).pow 3

/-- The spatial cutoff `spaceCutoff` is everywhere nonnegative. -/
theorem spaceCutoff_nonneg {n : ℕ} (x : Space n) : 0 ≤ spaceCutoff x :=
  pow_nonneg (Real.smoothTransition.nonneg _) 3

/-- The spatial cutoff `spaceCutoff` is bounded above by $1$. -/
theorem spaceCutoff_le_one {n : ℕ} (x : Space n) : spaceCutoff x ≤ 1 :=
  pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

/-- For $\|x\| \le 1/2$, `spaceCutoff x = 1`. -/
theorem spaceCutoff_eq_one_of_norm_le {n : ℕ} {x : Space n} (hx : ‖x‖ ≤ 1 / 2) :
    spaceCutoff x = 1 := by
  simp [spaceCutoff, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 2 * ‖x‖)]

/-- For $1 \le \|x\|$, `spaceCutoff x = 0`. -/
theorem spaceCutoff_eq_zero_of_norm_ge {n : ℕ} {x : Space n} (hx : 1 ≤ ‖x‖) :
    spaceCutoff x = 0 := by
  simp [spaceCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 2 * ‖x‖ ≤ 0)]

/-- The rescaled spacetime cutoff `scaledSpacetimeCutoff` is nonnegative. -/
theorem scaledSpacetimeCutoff_nonneg {n : ℕ} (R t : ℝ) (x : Space n) :
    0 ≤ scaledSpacetimeCutoff R t x :=
  mul_nonneg (timeCutoff_nonneg _) (spaceCutoff_nonneg _)

/-- The rescaled spacetime cutoff `scaledSpacetimeCutoff` is bounded above by $1$. -/
theorem scaledSpacetimeCutoff_le_one {n : ℕ} (R t : ℝ) (x : Space n) :
    scaledSpacetimeCutoff R t x ≤ 1 :=
  (mul_le_of_le_one_right (timeCutoff_nonneg _) (spaceCutoff_le_one _)).trans (timeCutoff_le_one _)

private lemma rpow_three_mul_eq {y p' : ℝ} (hy : 0 ≤ y) :
    (y ^ (3 : ℕ)) ^ p' = y ^ (3 * p') := by
  rw [← Real.rpow_natCast y 3, ← Real.rpow_mul hy]
  norm_cast

private lemma rpow_le_rpow_of_le_one_of_le {x a b : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha : 0 < a) (hab : a ≤ b) : x ^ b ≤ x ^ a := by
  rcases hx0.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow (by linarith : b ≠ 0), Real.zero_rpow ha.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hpos hx1 hab

private lemma rpow_three_mul_sub_one_le {y p' : ℝ} (hp' : 1 < p') (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y ^ (3 * p' - 1) ≤ (y ^ (3 : ℕ)) ^ (p' - 1) := by
  rw [rpow_three_mul_eq (p' := p' - 1) hy0]
  exact rpow_le_rpow_of_le_one_of_le hy0 hy1 (by linarith) (by linarith)

private lemma rpow_three_mul_sub_two_le {y p' : ℝ} (hp' : 1 < p') (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y ^ (3 * p' - 2) ≤ (y ^ (3 : ℕ)) ^ (p' - 1) := by
  rw [rpow_three_mul_eq (p' := p' - 1) hy0]
  exact rpow_le_rpow_of_le_one_of_le hy0 hy1 (by linarith) (by linarith)

private lemma exists_bound_deriv_rpow3 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ s, 0 ≤ g s) (hg1 : ∀ s, g s ≤ 1) (a b : ℝ)
    (ha : ∀ s ≤ a, g s = 1) (hb : ∀ s, b ≤ s → g s = 0) {p' : ℝ} (hp' : 1 < p') :
    ∃ C ≥ 0, ∀ s : ℝ,
      |deriv (fun r ↦ (g r) ^ (3 * p')) s| ≤
        C * Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ)) s * ((g s) ^ 3) ^ (p' - 1) ∧
      |deriv (deriv (fun r ↦ (g r) ^ (3 * p'))) s| ≤
        C * Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ)) s * ((g s) ^ 3) ^ (p' - 1) := by
  set q : ℝ := 3 * p'
  have hq3 : 3 < q := by dsimp [q]; linarith
  have hq1 : 1 ≤ q := by linarith
  have hq2 : 1 ≤ q - 1 := by linarith
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by decide)
  have hg_diff : Differentiable ℝ g := hg2.differentiable (by decide)
  have hg'_cont : Continuous (deriv g) := (hg.iterate_deriv 1).continuous
  have hg''_cont : Continuous (deriv (deriv g)) := (hg.iterate_deriv 2).continuous
  have hg'_diff : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hg2).2.2.differentiable (by decide)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg'_cont.continuousOn (s := Icc a b))
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg''_cont.continuousOn (s := Icc a b))
  set M : ℝ := max (max M₁ M₂) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM₁_le : ∀ s ∈ Icc a b, |deriv g s| ≤ M := fun s hs ↦
    (hM₁ s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hM₂_le : ∀ s ∈ Icc a b, |deriv (deriv g) s| ≤ M := fun s hs ↦
    (hM₂ s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hd1_eq : deriv (fun r ↦ (g r) ^ q) = fun r ↦ q * (g r) ^ (q - 1) * deriv g r := by
    ext r
    have h : HasDerivAt (fun s ↦ (g s) ^ q) (q * (g r) ^ (q - 1) * deriv g r) r :=
      (Real.hasDerivAt_rpow_const (x := g r) (Or.inr hq1)).comp r (hg_diff r).hasDerivAt
    exact h.deriv
  have hd2_eq : ∀ r, deriv (deriv (fun s ↦ (g s) ^ q)) r =
      q * (q - 1) * (g r) ^ (q - 2) * (deriv g r) ^ 2 +
        q * (g r) ^ (q - 1) * deriv (deriv g) r := by
    intro r
    rw [hd1_eq]
    have hpow : HasDerivAt (fun s ↦ q * (g s) ^ (q - 1))
        (q * ((q - 1) * (g r) ^ (q - 1 - 1) * deriv g r)) r :=
      ((Real.hasDerivAt_rpow_const (x := g r) (Or.inr hq2)).comp r
        (hg_diff r).hasDerivAt).const_mul q
    have hprod : HasDerivAt (fun s ↦ q * (g s) ^ (q - 1) * deriv g s)
        (q * ((q - 1) * (g r) ^ (q - 1 - 1) * deriv g r) * deriv g r +
          q * (g r) ^ (q - 1) * deriv (deriv g) r) r :=
      hpow.mul (hg'_diff r).hasDerivAt
    have hq_sub : q - 1 - 1 = q - 2 := by ring
    rw [hprod.deriv, hq_sub]
    ring
  refine ⟨q * (q - 1) * M ^ 2 + q * M, by positivity, fun s ↦ ?_⟩
  by_cases hs : s ∈ Icc a b
  · have hind : Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ)) s = 1 := Set.indicator_of_mem hs _
    have hpow1 : (g s) ^ (q - 1) ≤ ((g s) ^ 3) ^ (p' - 1) :=
      rpow_three_mul_sub_one_le hp' (hg0 s) (hg1 s)
    have hpow2 : (g s) ^ (q - 2) ≤ ((g s) ^ 3) ^ (p' - 1) :=
      rpow_three_mul_sub_two_le hp' (hg0 s) (hg1 s)
    have hpow_nn : 0 ≤ ((g s) ^ 3) ^ (p' - 1) := Real.rpow_nonneg (pow_nonneg (hg0 s) 3) (p' - 1)
    rw [hind, mul_one]
    constructor
    · rw [hd1_eq, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < q),
        abs_of_nonneg (Real.rpow_nonneg (hg0 s) (q - 1))]
      have h1 : q * (g s) ^ (q - 1) * |deriv g s| ≤ q * ((g s) ^ 3) ^ (p' - 1) * M := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (by linarith)) (hM₁_le s hs)
          (abs_nonneg _) (by positivity)
      have h2 : q * M ≤ q * (q - 1) * M ^ 2 + q * M := le_add_of_nonneg_left (by positivity)
      nlinarith
    · rw [hd2_eq]
      have habs1 : |q * (q - 1) * (g s) ^ (q - 2) * (deriv g s) ^ 2| ≤
          q * (q - 1) * M ^ 2 * ((g s) ^ 3) ^ (p' - 1) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < q),
          abs_of_pos (by linarith : 0 < q - 1), abs_of_nonneg (Real.rpow_nonneg (hg0 s) (q - 2)),
          abs_pow]
        have hsq : |deriv g s| ^ 2 ≤ M ^ 2 := by
          have hM1s : |deriv g s| ≤ M := hM₁_le s hs
          nlinarith [abs_nonneg (deriv g s)]
        calc q * (q - 1) * (g s) ^ (q - 2) * |deriv g s| ^ 2
            ≤ q * (q - 1) * ((g s) ^ 3) ^ (p' - 1) * M ^ 2 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (by positivity)) hsq
                (sq_nonneg _) (by positivity)
          _ = q * (q - 1) * M ^ 2 * ((g s) ^ 3) ^ (p' - 1) := by ring
      have habs2 : |q * (g s) ^ (q - 1) * deriv (deriv g) s| ≤
          q * M * ((g s) ^ 3) ^ (p' - 1) := by
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < q),
          abs_of_nonneg (Real.rpow_nonneg (hg0 s) (q - 1))]
        calc q * (g s) ^ (q - 1) * |deriv (deriv g) s|
            ≤ q * ((g s) ^ 3) ^ (p' - 1) * M := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (by positivity)) (hM₂_le s hs)
                (abs_nonneg _) (by positivity)
          _ = q * M * ((g s) ^ 3) ^ (p' - 1) := by ring
      calc |q * (q - 1) * (g s) ^ (q - 2) * (deriv g s) ^ 2 +
              q * (g s) ^ (q - 1) * deriv (deriv g) s|
          ≤ |q * (q - 1) * (g s) ^ (q - 2) * (deriv g s) ^ 2| +
              |q * (g s) ^ (q - 1) * deriv (deriv g) s| := abs_add_le _ _
        _ ≤ q * (q - 1) * M ^ 2 * ((g s) ^ 3) ^ (p' - 1) +
              q * M * ((g s) ^ 3) ^ (p' - 1) := add_le_add habs1 habs2
        _ = (q * (q - 1) * M ^ 2 + q * M) * ((g s) ^ 3) ^ (p' - 1) := by ring
  · have hind : Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ)) s = 0 := Set.indicator_of_notMem hs _
    rw [hind, mul_zero, zero_mul]
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    have hev : ∃ c : ℝ, g =ᶠ[𝓝 s] fun _ ↦ c := by
      rcases hs with hsa | hsb
      · refine ⟨1, ?_⟩
        filter_upwards [Iio_mem_nhds hsa] with r hr
        exact ha r hr.le
      · refine ⟨0, ?_⟩
        filter_upwards [Ioi_mem_nhds hsb] with r hr
        exact hb r hr.le
    obtain ⟨c, hc⟩ := hev
    have hd1 : deriv g s = 0 := by rw [hc.deriv_eq, deriv_const]
    have hd2 : deriv (deriv g) s = 0 := by
      have hc' : deriv g =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        hc.deriv.trans (Eventually.of_forall fun _ ↦ deriv_const _ _)
      rw [hc'.deriv_eq, deriv_const]
    refine ⟨?_, ?_⟩
    · simp [hd1_eq, hd1]
    · rw [hd2_eq, hd1, hd2]
      simp

private lemma scaledSpacetimeCutoffPow_eq_mul {n : ℕ} (R p' t : ℝ) (x : Space n) :
    scaledSpacetimeCutoffPow R p' t x =
      (Real.smoothTransition (2 - 2 * (t / R))) ^ (3 * p') *
        (radialBase (‖R⁻¹ • x‖ ^ 2)) ^ (3 * p') := by
  unfold scaledSpacetimeCutoffPow scaledSpacetimeCutoff
  rw [Real.mul_rpow (timeCutoff_nonneg _) (spaceCutoff_nonneg _), timeCutoff,
    spaceCutoff_eq_radialBase, rpow_three_mul_eq (Real.smoothTransition.nonneg _),
    rpow_three_mul_eq (radialBase_nonneg _)]

/-- For any $p' > 1$ and $R > 0$, the power test function $\psi_R^{p'}$ belongs to
$C^2(\mathbb{R} \times \mathbb{R}^n)$. -/
theorem contDiff_scaledSpacetimeCutoffPow {n : ℕ} {R p' : ℝ} (hp' : 1 < p') :
    ContDiff ℝ 2 (Function.uncurry (scaledSpacetimeCutoffPow (n := n) R p')) := by
  have hq : ((2 : ℕ) : ℝ) ≤ 3 * p' := by norm_num; linarith
  have hrpow : ContDiff ℝ 2 (fun y : ℝ ↦ y ^ (3 * p')) := Real.contDiff_rpow_const_of_le hq
  have hst : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff (n := 2)
  have hrb : ContDiff ℝ 2 radialBase := contDiff_radialBase.of_le (by decide)
  have ht_lin : ContDiff ℝ 2 (fun q : ℝ × Space n ↦ 2 - 2 * (q.1 / R)) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_fst.div_const R))
  have hx_quad : ContDiff ℝ 2 (fun q : ℝ × Space n ↦ ‖R⁻¹ • q.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_snd.const_smul R⁻¹)
  have ht : ContDiff ℝ 2 fun q : ℝ × Space n ↦
      (Real.smoothTransition (2 - 2 * (q.1 / R))) ^ (3 * p') :=
    hrpow.comp (hst.comp ht_lin)
  have hx : ContDiff ℝ 2 fun q : ℝ × Space n ↦
      (radialBase (‖R⁻¹ • q.2‖ ^ 2)) ^ (3 * p') :=
    hrpow.comp (hrb.comp hx_quad)
  have hfun : Function.uncurry (scaledSpacetimeCutoffPow (n := n) R p') =
      fun q : ℝ × Space n ↦
        (Real.smoothTransition (2 - 2 * (q.1 / R))) ^ (3 * p') *
          (radialBase (‖R⁻¹ • q.2‖ ^ 2)) ^ (3 * p') := by
    ext q
    exact scaledSpacetimeCutoffPow_eq_mul R p' q.1 q.2
  rw [hfun]
  exact ht.mul hx

/-- For any $R > 0$, $p' > 1$, and $t \in \mathbb{R}$, the spatial slice
$x \mapsto \psi_R^{p'}(t, x)$ is compactly supported in $\overline{B(0, R)}$. -/
theorem hasCompactSupport_scaledSpacetimeCutoffPow_slice {n : ℕ} {R p' : ℝ}
    (hR : 0 < R) (hp' : 1 < p') (t : ℝ) :
    HasCompactSupport (scaledSpacetimeCutoffPow (n := n) R p' t) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space n) R) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hx1 : 1 ≤ ‖R⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), ← div_eq_inv_mul]
    exact (one_le_div hR).2 hx.le
  simp [scaledSpacetimeCutoffPow, scaledSpacetimeCutoff, spaceCutoff_eq_zero_of_norm_ge hx1,
    Real.zero_rpow (by linarith : p' ≠ 0)]

/-- On the physical half-space $[0, \infty) \times \mathbb{R}^n$, the topological support of
$\psi_R^{p'}$ is compact (contained in $[0, R] \times \overline{B(0, R)}$). -/
theorem isCompact_tsupport_scaledSpacetimeCutoffPow_inter_Ici {n : ℕ} {R p' : ℝ}
    (hR : 0 < R) (hp' : 1 < p') :
    IsCompact
      (tsupport (Function.uncurry (scaledSpacetimeCutoffPow (n := n) R p')) ∩
        (Ici (0 : ℝ) ×ˢ univ)) := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := R)).prod
    (isCompact_closedBall (0 : Space n) R)).of_isClosed_subset
    ((isClosed_tsupport _).inter (isClosed_Ici.prod isClosed_univ)) ?_
  have hsub : Function.support (Function.uncurry (scaledSpacetimeCutoffPow (n := n) R p')) ∩
      (Ici (0 : ℝ) ×ˢ univ) ⊆ Icc 0 R ×ˢ Metric.closedBall 0 R := by
    rintro ⟨t, x⟩ ⟨hsupp, ht0, _⟩
    refine ⟨⟨ht0, ?_⟩, ?_⟩
    · by_contra htR
      push Not at htR
      have ht1 : 1 ≤ t / R := (one_le_div hR).2 htR.le
      apply hsupp
      simp [scaledSpacetimeCutoffPow, scaledSpacetimeCutoff, timeCutoff_eq_zero_of_ge ht1,
        Real.zero_rpow (by linarith : p' ≠ 0)]
    · by_contra hxR
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxR
      have hx1 : 1 ≤ ‖R⁻¹ • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), ← div_eq_inv_mul]
        exact (one_le_div hR).2 hxR.le
      apply hsupp
      simp [scaledSpacetimeCutoffPow, scaledSpacetimeCutoff, spaceCutoff_eq_zero_of_norm_ge hx1,
        Real.zero_rpow (by linarith : p' ≠ 0)]
  intro q ⟨hq, hq_ici⟩
  rw [tsupport, mem_closure_iff_nhds] at hq
  by_contra hnot
  have hopen : IsOpen ((Icc (0 : ℝ) R ×ˢ Metric.closedBall (0 : Space n) R)ᶜ) :=
    ((isCompact_Icc.prod (isCompact_closedBall (0 : Space n) R)).isClosed).isOpen_compl
  rcases q with ⟨t, x⟩
  rcases eq_or_lt_of_le hq_ici.1 with rfl | ht_pos
  · have hx_out : R < ‖x‖ := by
      by_contra hx_in
      push Not at hx_in
      exact hnot ⟨⟨le_rfl, hR.le⟩, by simpa [dist_zero_right] using hx_in⟩
    obtain ⟨y, hyU, hysupp⟩ := hq {z : ℝ × Space n | R < ‖z.2‖}
      ((isOpen_lt continuous_const continuous_snd.norm).mem_nhds hx_out)
    have hy_gt : R < ‖y.2‖ := hyU
    have hy1 : 1 ≤ ‖R⁻¹ • y.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), ← div_eq_inv_mul]
      exact (one_le_div hR).2 hy_gt.le
    apply hysupp
    dsimp [Function.uncurry, scaledSpacetimeCutoffPow, scaledSpacetimeCutoff]
    rw [spaceCutoff_eq_zero_of_norm_ge hy1, mul_zero, Real.zero_rpow (by linarith : p' ≠ 0)]
  · obtain ⟨y, hyU, hysupp⟩ := hq
      ((Icc (0 : ℝ) R ×ˢ Metric.closedBall (0 : Space n) R)ᶜ ∩ (Ioi (0 : ℝ) ×ˢ univ))
      ((hopen.inter (isOpen_Ioi.prod isOpen_univ)).mem_nhds ⟨hnot, ⟨ht_pos, trivial⟩⟩)
    exact hyU.1 (hsub ⟨hysupp, ⟨hyU.2.1.le, trivial⟩⟩)

/-- For $\|x\| \le R/2$ and $R > 0$, $\psi_R^{p'}(0, x) = 1$ and $\partial_t \psi_R^{p'}(0, x) = 0$.
-/
theorem scaledSpacetimeCutoffPow_zero_eq_one_on_ball {n : ℕ} {R p' : ℝ}
    (hR : 0 < R) {x : Space n} (hx : ‖x‖ ≤ R / 2) :
    scaledSpacetimeCutoffPow R p' 0 x = 1 ∧
      deriv (fun t ↦ scaledSpacetimeCutoffPow R p' t x) 0 = 0 := by
  have hx' : ‖R⁻¹ • x‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), ← div_eq_inv_mul, div_le_div_iff₀ hR
      (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hev : (fun t ↦ scaledSpacetimeCutoffPow R p' t x) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds (half_pos hR)] with t ht
    have ht' : t / R ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hR (by norm_num : (0 : ℝ) < 2)]
      linarith [ht.out]
    simp [scaledSpacetimeCutoffPow, scaledSpacetimeCutoff, timeCutoff_eq_one_of_le ht',
      spaceCutoff_eq_one_of_norm_le hx']
  exact ⟨hev.self_of_nhds, by rw [hev.deriv_eq, deriv_const]⟩

/-- On the half-box $t \le R/2$ and $\|x\| \le R/2$, $\psi_R^{p'}(t, x) = 1$. -/
theorem scaledSpacetimeCutoffPow_eq_one_on_half_box {n : ℕ} {R p' t : ℝ}
    (hR : 0 < R) (ht : t ≤ R / 2) {x : Space n} (hx : ‖x‖ ≤ R / 2) :
    scaledSpacetimeCutoffPow R p' t x = 1 := by
  have ht' : t / R ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hR (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hx' : ‖R⁻¹ • x‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), ← div_eq_inv_mul, div_le_div_iff₀ hR
      (by norm_num : (0 : ℝ) < 2)]
    linarith
  simp [scaledSpacetimeCutoffPow, scaledSpacetimeCutoff, timeCutoff_eq_one_of_le ht',
    spaceCutoff_eq_one_of_norm_le hx']

/-- Second-order temporal derivative estimate (equation `(2.8)`): for $p' > 1$, there is
$C \ge 0$ independent of $R > 0$, $t \ge 0$, and $x \in \mathbb{R}^n$ such that
$$|\partial_t^2 \psi_R^{p'}(t, x)| \le C R^{-2} \mathbf{1}_{[R/2, R]}(t)
  \mathbf{1}_{\overline{B(0, R)}}(x) \psi_R(t, x)^{p'-1}.$$ -/
theorem exists_bound_deriv2_t_scaledSpacetimeCutoffPow (n : ℕ) {p' : ℝ} (hp' : 1 < p') :
    ∃ C ≥ 0, ∀ {R t : ℝ}, 0 < R → 0 ≤ t → ∀ (x : Space n),
      |deriv (deriv (fun s ↦ scaledSpacetimeCutoffPow R p' s x)) t| ≤
        C * R⁻¹ ^ 2 * Set.indicator (Set.Icc (R / 2) R) (fun _ ↦ (1 : ℝ)) t *
          Set.indicator (Metric.closedBall (0 : Space n) R) (fun _ ↦ (1 : ℝ)) x *
          scaledSpacetimeCutoff R t x ^ (p' - 1) := by
  set g : ℝ → ℝ := fun s ↦ Real.smoothTransition (2 - 2 * s)
  have hg : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_rpow3 hg
    (fun _ ↦ Real.smoothTransition.nonneg _) (fun _ ↦ Real.smoothTransition.le_one _)
    (1 / 2) 1
    (fun s hs ↦ Real.smoothTransition.one_of_one_le (by linarith))
    (fun s hs ↦ Real.smoothTransition.zero_of_nonpos (by linarith)) hp'
  refine ⟨C, hC0, fun {R t} hR _ x ↦ ?_⟩
  set F : ℝ → ℝ := fun s ↦ (g s) ^ (3 * p')
  set A : ℝ := (spaceCutoff ((R⁻¹) • x)) ^ p'
  have hF2 : ContDiff ℝ 2 F :=
    (Real.contDiff_rpow_const_of_le (n := 2) (by norm_num; linarith)).comp (hg.of_le (by decide))
  have hF_diff : Differentiable ℝ F := hF2.differentiable (by decide)
  have hF'_diff : Differentiable ℝ (deriv F) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hF2).2.2.differentiable (by decide)
  have hfun : (fun s ↦ scaledSpacetimeCutoffPow R p' s x) = fun s ↦ F (s / R) * A := by
    ext s
    unfold scaledSpacetimeCutoffPow scaledSpacetimeCutoff
    rw [Real.mul_rpow (timeCutoff_nonneg _) (spaceCutoff_nonneg _), timeCutoff,
      rpow_three_mul_eq (Real.smoothTransition.nonneg _)]
  have hd1 : deriv (fun s ↦ scaledSpacetimeCutoffPow R p' s x) =
      fun s ↦ (deriv F (s / R) * R⁻¹) * A := by
    ext s
    rw [hfun]
    have hlin : HasDerivAt (fun r : ℝ ↦ r * R⁻¹) R⁻¹ s := by
      simpa using (hasDerivAt_id s).mul_const R⁻¹
    have h0 : HasDerivAt (F ∘ fun r : ℝ ↦ r * R⁻¹) (deriv F (s * R⁻¹) * R⁻¹) s :=
      (hF_diff (s * R⁻¹)).hasDerivAt.comp s hlin
    have h1 : HasDerivAt (fun r ↦ F (r / R)) (deriv F (s / R) * R⁻¹) s := by
      simpa [Function.comp_def, div_eq_mul_inv] using h0
    exact (h1.mul_const A).deriv
  have hd2 : deriv (deriv (fun s ↦ scaledSpacetimeCutoffPow R p' s x)) t =
      R⁻¹ ^ 2 * deriv (deriv F) (t / R) * A := by
    rw [hd1]
    have hlin : HasDerivAt (fun s : ℝ ↦ s * R⁻¹) R⁻¹ t := by
      simpa using (hasDerivAt_id t).mul_const R⁻¹
    have h0 : HasDerivAt ((deriv F) ∘ fun s : ℝ ↦ s * R⁻¹)
        (deriv (deriv F) (t * R⁻¹) * R⁻¹) t :=
      (hF'_diff (t * R⁻¹)).hasDerivAt.comp t hlin
    have h1 : HasDerivAt (fun s ↦ deriv F (s / R) * R⁻¹)
        ((deriv (deriv F) (t / R) * R⁻¹) * R⁻¹) t := by
      simpa [Function.comp_def, div_eq_mul_inv] using h0.mul_const R⁻¹
    convert (h1.mul_const A).deriv using 1
    ring
  rw [hd2, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos (inv_pos.2 hR)),
    abs_of_nonneg (Real.rpow_nonneg (spaceCutoff_nonneg _) p')]
  by_cases hx : x ∈ Metric.closedBall (0 : Space n) R
  · have hind_x : Set.indicator (Metric.closedBall (0 : Space n) R) (fun _ ↦ (1 : ℝ)) x = 1 :=
      Set.indicator_of_mem hx _
    have hind_t : Set.indicator (Set.Icc (1 / 2) 1) (fun _ ↦ (1 : ℝ)) (t / R) =
        Set.indicator (Set.Icc (R / 2) R) (fun _ ↦ (1 : ℝ)) t := by
      by_cases ht_mem : t ∈ Set.Icc (R / 2) R
      · have htr : t / R ∈ Set.Icc (1 / 2) 1 :=
          ⟨(le_div_iff₀ hR).2 (by linarith [ht_mem.1]), (div_le_iff₀ hR).2 (by linarith [ht_mem.2])⟩
        rw [Set.indicator_of_mem htr, Set.indicator_of_mem ht_mem]
      · have htr : t / R ∉ Set.Icc (1 / 2) 1 := by
          rw [mem_Icc, not_and_or, not_le, not_le] at ht_mem ⊢
          rcases ht_mem with h1 | h2
          · exact Or.inl ((div_lt_iff₀ hR).2 (by linarith))
          · exact Or.inr ((lt_div_iff₀ hR).2 (by linarith))
        rw [Set.indicator_of_notMem htr, Set.indicator_of_notMem ht_mem]
    have hA_le : A ≤ (spaceCutoff ((R⁻¹) • x)) ^ (p' - 1) :=
      rpow_le_rpow_of_le_one_of_le (spaceCutoff_nonneg _) (spaceCutoff_le_one _)
        (by linarith) (by linarith)
    have hF_bd0 := (hC (t / R)).2
    rw [hind_t] at hF_bd0
    have hF_bd : |deriv (deriv F) (t / R)| ≤
        C * Set.indicator (Set.Icc (R / 2) R) (fun _ ↦ (1 : ℝ)) t *
          (timeCutoff (t / R)) ^ (p' - 1) := by
      simpa [timeCutoff, g] using hF_bd0
    have hrpow_prod : (timeCutoff (t / R)) ^ (p' - 1) * (spaceCutoff ((R⁻¹) • x)) ^ (p' - 1) =
        scaledSpacetimeCutoff R t x ^ (p' - 1) := by
      unfold scaledSpacetimeCutoff
      rw [Real.mul_rpow (timeCutoff_nonneg _) (spaceCutoff_nonneg _)]
    have hnonneg_rhs : 0 ≤ C * Set.indicator (Set.Icc (R / 2) R) (fun _ ↦ (1 : ℝ)) t *
        (timeCutoff (t / R)) ^ (p' - 1) :=
      mul_nonneg (mul_nonneg hC0 (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        (Real.rpow_nonneg (timeCutoff_nonneg _) (p' - 1))
    rw [hind_x, mul_one, ← hrpow_prod]
    calc R⁻¹ ^ 2 * |deriv (deriv F) (t / R)| * A
        ≤ R⁻¹ ^ 2 * (C * Set.indicator (Set.Icc (R / 2) R) (fun _ ↦ (1 : ℝ)) t *
            (timeCutoff (t / R)) ^ (p' - 1)) * (spaceCutoff ((R⁻¹) • x)) ^ (p' - 1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hF_bd (sq_nonneg _)) hA_le
            (Real.rpow_nonneg (spaceCutoff_nonneg _) p')
            (mul_nonneg (sq_nonneg _) hnonneg_rhs)
      _ = C * R⁻¹ ^ 2 * Set.indicator (Set.Icc (R / 2) R) (fun _ ↦ (1 : ℝ)) t *
            ((timeCutoff (t / R)) ^ (p' - 1) * (spaceCutoff ((R⁻¹) • x)) ^ (p' - 1)) := by
          ring
  · have hind_x : Set.indicator (Metric.closedBall (0 : Space n) R) (fun _ ↦ (1 : ℝ)) x = 0 :=
      Set.indicator_of_notMem hx _
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hx1 : 1 ≤ ‖R⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), ← div_eq_inv_mul]
      exact (one_le_div hR).2 hx.le
    have hA0 : spaceCutoff ((R⁻¹) • x) ^ p' = 0 := by
      simp [spaceCutoff_eq_zero_of_norm_ge hx1, Real.zero_rpow (by linarith : p' ≠ 0)]
    simp [hind_x, hA0]

/-- Spatial Laplacian estimate (equation `(2.9)`): for $p' > 1$, there is $C \ge 0$
independent of $R > 0$, $t \ge 0$, and $x \in \mathbb{R}^n$ such that
$$|\Delta \psi_R^{p'}(t, x)| \le C R^{-2} \mathbf{1}_{[0, R]}(t)
  \mathbf{1}_{\{R/2 \le |y| \le R\}}(x) \psi_R(t, x)^{p'-1}.$$ -/
theorem exists_bound_laplacian_scaledSpacetimeCutoffPow (n : ℕ) {p' : ℝ} (hp' : 1 < p') :
    ∃ C ≥ 0, ∀ {R t : ℝ}, 0 < R → 0 ≤ t → ∀ (x : Space n),
      |Δ (scaledSpacetimeCutoffPow R p' t) x| ≤
        C * R⁻¹ ^ 2 * Set.indicator (Set.Icc 0 R) (fun _ ↦ (1 : ℝ)) t *
          Set.indicator {y : Space n | R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R} (fun _ ↦ (1 : ℝ)) x *
          scaledSpacetimeCutoff R t x ^ (p' - 1) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_bound_deriv_rpow3 contDiff_radialBase
    radialBase_nonneg radialBase_le_one (1 / 4) 1
    (fun _ hr ↦ radialBase_eq_one_of_le hr) (fun _ hr ↦ radialBase_eq_zero_of_ge hr) hp'
  set C : ℝ := (4 + 2 * (n : ℝ)) * C₀
  refine ⟨C, by positivity, fun {R t} hR ht x ↦ ?_⟩
  set ρ : ℝ → ℝ := fun r ↦ (radialBase r) ^ (3 * p')
  have hρ2 : ContDiff ℝ 2 ρ :=
    (Real.contDiff_rpow_const_of_le (n := 2) (by norm_num; linarith)).comp
      (contDiff_radialBase.of_le (by decide))
  set c_t : ℝ := (timeCutoff (t / R)) ^ p'
  have hslice : scaledSpacetimeCutoffPow R p' t =
      fun z : Space n ↦ c_t • (fun y : Space n ↦ ρ (‖y‖ ^ 2)) (R⁻¹ • z) := by
    ext z
    rw [scaledSpacetimeCutoffPow_eq_mul, smul_eq_mul]
    congr 1
    dsimp [c_t, timeCutoff]
    exact (rpow_three_mul_eq (Real.smoothTransition.nonneg _)).symm
  have hlap : Δ (scaledSpacetimeCutoffPow R p' t) x =
      c_t * (R⁻¹ ^ 2 * Δ (fun y : Space n ↦ ρ (‖y‖ ^ 2)) (R⁻¹ • x)) := by
    rw [hslice]
    have hsmul : Δ (fun z : Space n ↦ c_t • (fun y : Space n ↦ ρ (‖y‖ ^ 2)) (R⁻¹ • z)) x =
        c_t • Δ (fun z : Space n ↦ (fun y : Space n ↦ ρ (‖y‖ ^ 2)) (R⁻¹ • z)) x := by
      refine InnerProductSpace.laplacian_smul c_t ?_
      exact (hρ2.comp ((contDiff_norm_sq ℝ).comp (contDiff_id.const_smul R⁻¹))).contDiffAt
    rw [hsmul, TauCeti.laplacian_comp_smul_right R⁻¹ (fun y : Space n ↦ ρ (‖y‖ ^ 2))]
    simp [smul_eq_mul]
  rw [hlap, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (timeCutoff_nonneg _) p'),
    abs_of_pos (sq_pos_of_pos (inv_pos.2 hR))]
  by_cases htR : t ≤ R
  · have ht_mem : t ∈ Set.Icc (0 : ℝ) R := ⟨ht, htR⟩
    have hind_t : Set.indicator (Set.Icc (0 : ℝ) R) (fun _ ↦ (1 : ℝ)) t = 1 :=
      Set.indicator_of_mem ht_mem _
    have hct_le : c_t ≤ (timeCutoff (t / R)) ^ (p' - 1) :=
      rpow_le_rpow_of_le_one_of_le (timeCutoff_nonneg _) (timeCutoff_le_one _)
        (by linarith) (by linarith)
    have hrad : Δ (fun z : Space n ↦ ρ (‖z‖ ^ 2)) (R⁻¹ • x) =
        4 * ‖R⁻¹ • x‖ ^ 2 * deriv (deriv ρ) (‖R⁻¹ • x‖ ^ 2) +
          2 * (n : ℝ) * deriv ρ (‖R⁻¹ • x‖ ^ 2) := by
      rw [hρ2.laplacian_comp_norm_sq (R⁻¹ • x), finrank_euclideanSpace_fin]
    have hy_norm : ‖R⁻¹ • x‖ = R⁻¹ * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
    have hmem_iff : ‖R⁻¹ • x‖ ^ 2 ∈ Set.Icc (1 / 4 : ℝ) 1 ↔
        x ∈ {z : Space n | R / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
      rw [mem_Icc, mem_ofPred_eq, hy_norm]
      constructor
      · rintro ⟨h1, h2⟩
        have hyn : 0 ≤ R⁻¹ * ‖x‖ := by positivity
        have hlo : 1 / 2 ≤ R⁻¹ * ‖x‖ := by nlinarith
        have hhi : R⁻¹ * ‖x‖ ≤ 1 := by nlinarith
        have hmul1 : R * (1 / 2) ≤ R * (R⁻¹ * ‖x‖) :=
          mul_le_mul_of_nonneg_left hlo hR.le
        have hmul2 : R * (R⁻¹ * ‖x‖) ≤ R * 1 :=
          mul_le_mul_of_nonneg_left hhi hR.le
        rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at hmul1 hmul2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        have hinv_nn : 0 ≤ R⁻¹ := inv_nonneg.2 hR.le
        have hmul1 : R⁻¹ * (R / 2) ≤ R⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left h1 hinv_nn
        have hmul2 : R⁻¹ * ‖x‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left h2 hinv_nn
        have hinvR : R⁻¹ * R = 1 := inv_mul_cancel₀ hR.ne'
        have hlo : 1 / 2 ≤ R⁻¹ * ‖x‖ := by
          have : R⁻¹ * (R / 2) = 1 / 2 := by
            calc R⁻¹ * (R / 2) = (R⁻¹ * R) / 2 := by ring
              _ = 1 / 2 := by rw [hinvR]
          linarith
        have hhi : R⁻¹ * ‖x‖ ≤ 1 := by linarith
        exact ⟨by nlinarith, by nlinarith⟩
    have hind_x : Set.indicator (Set.Icc (1 / 4 : ℝ) 1) (fun _ ↦ (1 : ℝ)) (‖R⁻¹ • x‖ ^ 2) =
        Set.indicator {z : Space n | R / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R} (fun _ ↦ (1 : ℝ)) x := by
      by_cases hx_mem : x ∈ {z : Space n | R / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R}
      · rw [Set.indicator_of_mem (hmem_iff.2 hx_mem), Set.indicator_of_mem hx_mem]
      · rw [Set.indicator_of_notMem (mt hmem_iff.1 hx_mem), Set.indicator_of_notMem hx_mem]
    have hrad_bound : |Δ (fun z : Space n ↦ ρ (‖z‖ ^ 2)) (R⁻¹ • x)| ≤
        C * Set.indicator {z : Space n | R / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R} (fun _ ↦ (1 : ℝ)) x *
          (spaceCutoff (R⁻¹ • x)) ^ (p' - 1) := by
      rw [hrad, ← hind_x, spaceCutoff_eq_radialBase]
      have hd1 := (hC₀ (‖R⁻¹ • x‖ ^ 2)).1
      have hd2 := (hC₀ (‖R⁻¹ • x‖ ^ 2)).2
      by_cases hy2 : ‖R⁻¹ • x‖ ^ 2 ∈ Set.Icc (1 / 4 : ℝ) 1
      · have hi1 : Set.indicator (Set.Icc (1 / 4 : ℝ) 1) (fun _ ↦ (1 : ℝ)) (‖R⁻¹ • x‖ ^ 2) = 1 :=
          Set.indicator_of_mem hy2 _
        rw [hi1, mul_one] at hd1 hd2 ⊢
        have hy2_le : 4 * ‖R⁻¹ • x‖ ^ 2 ≤ 4 := by linarith [hy2.2]
        calc |4 * ‖R⁻¹ • x‖ ^ 2 * deriv (deriv ρ) (‖R⁻¹ • x‖ ^ 2) +
                2 * (n : ℝ) * deriv ρ (‖R⁻¹ • x‖ ^ 2)|
            ≤ |4 * ‖R⁻¹ • x‖ ^ 2 * deriv (deriv ρ) (‖R⁻¹ • x‖ ^ 2)| +
                |2 * (n : ℝ) * deriv ρ (‖R⁻¹ • x‖ ^ 2)| := abs_add_le _ _
          _ = 4 * ‖R⁻¹ • x‖ ^ 2 * |deriv (deriv ρ) (‖R⁻¹ • x‖ ^ 2)| +
                2 * (n : ℝ) * |deriv ρ (‖R⁻¹ • x‖ ^ 2)| := by
              rw [abs_mul (4 * ‖R⁻¹ • x‖ ^ 2), abs_mul (2 * (n : ℝ)),
                abs_of_nonneg (show 0 ≤ 4 * ‖R⁻¹ • x‖ ^ 2 by positivity),
                abs_of_nonneg (show 0 ≤ 2 * (n : ℝ) by positivity)]
          _ ≤ 4 * (C₀ * ((radialBase (‖R⁻¹ • x‖ ^ 2)) ^ 3) ^ (p' - 1)) +
                2 * (n : ℝ) * (C₀ * ((radialBase (‖R⁻¹ • x‖ ^ 2)) ^ 3) ^ (p' - 1)) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul hy2_le hd2 (abs_nonneg _) (by norm_num)
              · exact mul_le_mul_of_nonneg_left hd1 (by positivity)
          _ = C * ((radialBase (‖R⁻¹ • x‖ ^ 2)) ^ 3) ^ (p' - 1) := by dsimp [C]; ring
      · have hi0 : Set.indicator (Set.Icc (1 / 4 : ℝ) 1) (fun _ ↦ (1 : ℝ)) (‖R⁻¹ • x‖ ^ 2) = 0 :=
          Set.indicator_of_notMem hy2 _
        rw [hi0, mul_zero, zero_mul] at hd1 hd2 ⊢
        have hd1' : deriv ρ (‖R⁻¹ • x‖ ^ 2) = 0 := abs_nonpos_iff.1 hd1
        have hd2' : deriv (deriv ρ) (‖R⁻¹ • x‖ ^ 2) = 0 := abs_nonpos_iff.1 hd2
        simp [hd1', hd2']
    have hrpow_prod : (timeCutoff (t / R)) ^ (p' - 1) * (spaceCutoff (R⁻¹ • x)) ^ (p' - 1) =
        scaledSpacetimeCutoff R t x ^ (p' - 1) := by
      unfold scaledSpacetimeCutoff
      rw [Real.mul_rpow (timeCutoff_nonneg _) (spaceCutoff_nonneg _)]
    rw [hind_t, mul_one, ← hrpow_prod]
    calc c_t * (R⁻¹ ^ 2 * |Δ (fun z : Space n ↦ ρ (‖z‖ ^ 2)) (R⁻¹ • x)|)
        ≤ (timeCutoff (t / R)) ^ (p' - 1) *
            (R⁻¹ ^ 2 * (C * Set.indicator {z : Space n | R / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R}
              (fun _ ↦ (1 : ℝ)) x * (spaceCutoff (R⁻¹ • x)) ^ (p' - 1))) := by
          refine mul_le_mul hct_le (mul_le_mul_of_nonneg_left hrad_bound (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) (abs_nonneg _))
            (Real.rpow_nonneg (timeCutoff_nonneg _) (p' - 1))
      _ = C * R⁻¹ ^ 2 *
            Set.indicator {z : Space n | R / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R} (fun _ ↦ (1 : ℝ)) x *
            ((timeCutoff (t / R)) ^ (p' - 1) * (spaceCutoff (R⁻¹ • x)) ^ (p' - 1)) := by
          ring
  · push Not at htR
    have hind_t : Set.indicator (Set.Icc (0 : ℝ) R) (fun _ ↦ (1 : ℝ)) t = 0 :=
      Set.indicator_of_notMem (fun hm : t ∈ Set.Icc (0 : ℝ) R ↦ not_le.2 htR hm.2) _
    have ht1 : 1 ≤ t / R := (one_le_div hR).2 htR.le
    have hct0 : timeCutoff (t / R) ^ p' = 0 := by
      simp [timeCutoff_eq_zero_of_ge ht1, Real.zero_rpow (by linarith : p' ≠ 0)]
    rw [hct0]
    simp [hind_t]

/-- Two-sided compactly supported temporal cutoff on $\mathbb{R}$, equal to `timeCutoff t` for
all $t \ge -1/2$ and vanishing for $|t| \ge 1$. -/
noncomputable def compactTimeCutoff (t : ℝ) : ℝ :=
  (Real.smoothTransition (2 + 2 * t) * Real.smoothTransition (2 - 2 * t)) ^ 3

lemma compactTimeCutoff_def (t : ℝ) :
    compactTimeCutoff t =
      (Real.smoothTransition (2 + 2 * t) * Real.smoothTransition (2 - 2 * t)) ^ 3 := by rfl

/-- Two-sided compactly supported spacetime cutoff on $\mathbb{R} \times \mathbb{R}^n$, agreeing
identically with `scaledSpacetimeCutoff R t x` for $t \ge -R/2$. -/
noncomputable def compactScaledSpacetimeCutoff {n : ℕ} (R t : ℝ) (x : Space n) : ℝ :=
  compactTimeCutoff (t / R) * spaceCutoff ((R⁻¹) • x)

lemma compactScaledSpacetimeCutoff_def {n : ℕ} (R t : ℝ) (x : Space n) :
    compactScaledSpacetimeCutoff R t x =
      compactTimeCutoff (t / R) * spaceCutoff ((R⁻¹) • x) := by rfl

/-- Two-sided compactly supported $p'$-power test function on $\mathbb{R} \times \mathbb{R}^n$,
agreeing identically with `scaledSpacetimeCutoffPow R p' t x` for $t \ge -R/2$. -/
noncomputable def compactScaledSpacetimeCutoffPow {n : ℕ} (R p' t : ℝ) (x : Space n) : ℝ :=
  (compactScaledSpacetimeCutoff R t x) ^ p'

lemma compactScaledSpacetimeCutoffPow_def {n : ℕ} (R p' t : ℝ) (x : Space n) :
    compactScaledSpacetimeCutoffPow R p' t x =
      (compactScaledSpacetimeCutoff R t x) ^ p' := by rfl

/-- For $t \ge -R/2$ and $R > 0$, `compactScaledSpacetimeCutoffPow` equals
`scaledSpacetimeCutoffPow`. -/
theorem compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half {n : ℕ} {R p' t : ℝ}
    (hR : 0 < R) (ht : -(R / 2) ≤ t) (x : Space n) :
    compactScaledSpacetimeCutoffPow R p' t x = scaledSpacetimeCutoffPow R p' t x := by
  have ht' : -(1 / 2) ≤ t / R := by
    rw [le_div_iff₀ hR]
    linarith
  have h1 : Real.smoothTransition (2 + 2 * (t / R)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp [compactScaledSpacetimeCutoffPow, compactScaledSpacetimeCutoff, compactTimeCutoff,
    scaledSpacetimeCutoffPow, scaledSpacetimeCutoff, timeCutoff, h1]

/-- For $p' > 1$, the two-sided cutoff power `compactScaledSpacetimeCutoffPow R p'` belongs to
$C^2(\mathbb{R} \times \mathbb{R}^n)$. -/
theorem contDiff_compactScaledSpacetimeCutoffPow {n : ℕ} {R p' : ℝ} (hp' : 1 < p') :
    ContDiff ℝ 2 (Function.uncurry (compactScaledSpacetimeCutoffPow (n := n) R p')) := by
  have hq : ((2 : ℕ) : ℝ) ≤ 3 * p' := by norm_num; linarith
  have hrpow : ContDiff ℝ 2 (fun y : ℝ ↦ y ^ (3 * p')) := Real.contDiff_rpow_const_of_le hq
  have hst : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff (n := 2)
  have hrb : ContDiff ℝ 2 radialBase := contDiff_radialBase.of_le (by decide)
  have ht_plus : ContDiff ℝ 2 (fun q : ℝ × Space n ↦ 2 + 2 * (q.1 / R)) :=
    contDiff_const.add (contDiff_const.mul (contDiff_fst.div_const R))
  have ht_minus : ContDiff ℝ 2 (fun q : ℝ × Space n ↦ 2 - 2 * (q.1 / R)) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_fst.div_const R))
  have hx_quad : ContDiff ℝ 2 (fun q : ℝ × Space n ↦ ‖R⁻¹ • q.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_snd.const_smul R⁻¹)
  have hnonneg : ∀ q : ℝ × Space n,
      0 ≤ Real.smoothTransition (2 + 2 * (q.1 / R)) * Real.smoothTransition (2 - 2 * (q.1 / R)) :=
    fun q ↦ mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have ht : ContDiff ℝ 2 fun q : ℝ × Space n ↦
      (Real.smoothTransition (2 + 2 * (q.1 / R)) *
        Real.smoothTransition (2 - 2 * (q.1 / R))) ^ (3 * p') :=
    hrpow.comp ((hst.comp ht_plus).mul (hst.comp ht_minus))
  have hx : ContDiff ℝ 2 fun q : ℝ × Space n ↦
      (radialBase (‖R⁻¹ • q.2‖ ^ 2)) ^ (3 * p') :=
    hrpow.comp (hrb.comp hx_quad)
  have hfun : Function.uncurry (compactScaledSpacetimeCutoffPow (n := n) R p') =
      fun q : ℝ × Space n ↦
        (Real.smoothTransition (2 + 2 * (q.1 / R)) *
          Real.smoothTransition (2 - 2 * (q.1 / R))) ^ (3 * p') *
          (radialBase (‖R⁻¹ • q.2‖ ^ 2)) ^ (3 * p') := by
    ext q
    unfold compactScaledSpacetimeCutoffPow compactScaledSpacetimeCutoff compactTimeCutoff
    dsimp only [Function.uncurry]
    rw [Real.mul_rpow (pow_nonneg (hnonneg q) 3) (spaceCutoff_nonneg _),
      spaceCutoff_eq_radialBase, rpow_three_mul_eq (hnonneg q),
      rpow_three_mul_eq (radialBase_nonneg _)]
  rw [hfun]
  exact ht.mul hx

/-- For $R > 0$ and $p' > 1$, `compactScaledSpacetimeCutoffPow R p'` has compact support in
$[-R, R] \times \overline{B(0, R)} \subset \mathbb{R} \times \mathbb{R}^n$. -/
theorem hasCompactSupport_compactScaledSpacetimeCutoffPow {n : ℕ} {R p' : ℝ}
    (hR : 0 < R) (hp' : 1 < p') :
    HasCompactSupport (Function.uncurry (compactScaledSpacetimeCutoffPow (n := n) R p')) := by
  refine HasCompactSupport.intro
    ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_closedBall (0 : Space n) R)) ?_
  rintro ⟨t, x⟩ hnot
  rw [mem_prod, mem_Icc, Metric.mem_closedBall, dist_zero_right, not_and_or, not_and_or, not_le,
    not_le, not_le] at hnot
  rcases hnot with (ht_lo | ht_hi) | hx_hi
  · have ht1 : 2 + 2 * (t / R) ≤ 0 := by
      have : t / R < -1 := (div_lt_iff₀ hR).2 (by linarith)
      linarith
    simp [compactScaledSpacetimeCutoffPow, compactScaledSpacetimeCutoff, compactTimeCutoff,
      Real.smoothTransition.zero_of_nonpos ht1, Real.zero_rpow (by linarith : p' ≠ 0)]
  · have ht1 : 2 - 2 * (t / R) ≤ 0 := by
      have : 1 < t / R := (lt_div_iff₀ hR).2 (by linarith)
      linarith
    simp [compactScaledSpacetimeCutoffPow, compactScaledSpacetimeCutoff, compactTimeCutoff,
      Real.smoothTransition.zero_of_nonpos ht1, Real.zero_rpow (by linarith : p' ≠ 0)]
  · have hx1 : 1 ≤ ‖R⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), ← div_eq_inv_mul]
      exact (one_le_div hR).2 hx_hi.le
    simp [compactScaledSpacetimeCutoffPow, compactScaledSpacetimeCutoff,
      spaceCutoff_eq_zero_of_norm_ge hx1, Real.zero_rpow (by linarith : p' ≠ 0)]

/-- For $R > 0$, `compactScaledSpacetimeCutoffPow R p'` and its $t$-derivatives at any $t \ge 0$
agree identically with those of `scaledSpacetimeCutoffPow R p'`. -/
theorem deriv_compactScaledSpacetimeCutoffPow_eq {n : ℕ} {R p' t : ℝ}
    (hR : 0 < R) (ht : 0 ≤ t) (x : Space n) :
    deriv (fun s ↦ compactScaledSpacetimeCutoffPow R p' s x) t =
      deriv (fun s ↦ scaledSpacetimeCutoffPow R p' s x) t ∧
    deriv (deriv (fun s ↦ compactScaledSpacetimeCutoffPow R p' s x)) t =
      deriv (deriv (fun s ↦ scaledSpacetimeCutoffPow R p' s x)) t := by
  have hev : (fun s ↦ compactScaledSpacetimeCutoffPow R p' s x) =ᶠ[𝓝 t]
      fun s ↦ scaledSpacetimeCutoffPow R p' s x := by
    filter_upwards [Ioi_mem_nhds (by linarith : -(R / 2) < t)] with s hs
    exact compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half hR hs.le x
  refine ⟨hev.deriv_eq, ?_⟩
  have hev' : deriv (fun s ↦ compactScaledSpacetimeCutoffPow R p' s x) =ᶠ[𝓝 t]
      deriv (fun s ↦ scaledSpacetimeCutoffPow R p' s x) := hev.deriv
  exact hev'.deriv_eq

/-- For $R > 0$ and $t \ge 0$, the spatial Laplacian of `compactScaledSpacetimeCutoffPow R p' t`
equals that of `scaledSpacetimeCutoffPow R p' t`. -/
theorem laplacian_compactScaledSpacetimeCutoffPow_eq {n : ℕ} {R p' t : ℝ}
    (hR : 0 < R) (ht : 0 ≤ t) (x : Space n) :
    Δ (compactScaledSpacetimeCutoffPow R p' t) x = Δ (scaledSpacetimeCutoffPow R p' t) x := by
  have hfun : compactScaledSpacetimeCutoffPow (n := n) R p' t =
      scaledSpacetimeCutoffPow (n := n) R p' t :=
    funext fun y ↦ compactScaledSpacetimeCutoffPow_eq_of_ge_neg_half hR (by linarith) y
  rw [hfun]

/-- Second-order temporal derivative estimate on $t \ge 0$ for the two-sided compactly supported
test function `compactScaledSpacetimeCutoffPow`. -/
theorem exists_bound_deriv2_t_compactScaledSpacetimeCutoffPow (n : ℕ) {p' : ℝ} (hp' : 1 < p') :
    ∃ C ≥ 0, ∀ {R t : ℝ}, 0 < R → 0 ≤ t → ∀ (x : Space n),
      |deriv (deriv (fun s ↦ compactScaledSpacetimeCutoffPow R p' s x)) t| ≤
        C * R⁻¹ ^ 2 * Set.indicator (Set.Icc (R / 2) R) (fun _ ↦ (1 : ℝ)) t *
          Set.indicator (Metric.closedBall (0 : Space n) R) (fun _ ↦ (1 : ℝ)) x *
          scaledSpacetimeCutoff R t x ^ (p' - 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv2_t_scaledSpacetimeCutoffPow n hp'
  refine ⟨C, hC0, fun {R t} hR ht x ↦ ?_⟩
  rw [(deriv_compactScaledSpacetimeCutoffPow_eq hR ht x).2]
  exact hC hR ht x

/-- Spatial Laplacian estimate on $t \ge 0$ for the two-sided compactly supported test function
`compactScaledSpacetimeCutoffPow`. -/
theorem exists_bound_laplacian_compactScaledSpacetimeCutoffPow (n : ℕ) {p' : ℝ} (hp' : 1 < p') :
    ∃ C ≥ 0, ∀ {R t : ℝ}, 0 < R → 0 ≤ t → ∀ (x : Space n),
      |Δ (compactScaledSpacetimeCutoffPow R p' t) x| ≤
        C * R⁻¹ ^ 2 * Set.indicator (Set.Icc 0 R) (fun _ ↦ (1 : ℝ)) t *
          Set.indicator {y : Space n | R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R} (fun _ ↦ (1 : ℝ)) x *
          scaledSpacetimeCutoff R t x ^ (p' - 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_laplacian_scaledSpacetimeCutoffPow n hp'
  refine ⟨C, hC0, fun {R t} hR ht x ↦ ?_⟩
  rw [laplacian_compactScaledSpacetimeCutoffPow_eq hR ht x]
  exact hC hR ht x

end Papers.arxiv_2505_18633
