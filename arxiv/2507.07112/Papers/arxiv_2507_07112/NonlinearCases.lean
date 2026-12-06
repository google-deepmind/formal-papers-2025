module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, "A $\mathcal
   C^\infty$-structure-based approach to traveling wave solutions of the gKdV equation",
   arXiv:2507.07112, https://arxiv.org/abs/2507.07112. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07112.ParticularCases

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Nonlinear gKdV Particular Cases: Power-Law, Schamel--KdV, Gardner, and mKdV

This file formalizes Subsections 4.2–4.5 of Antonio J. Pan-Collantes, *A
$\mathcal{C}^\infty$-structures approach to finding traveling wave solutions of the gKdV equation*
(`arXiv:2507.07112`), under standard Lean axioms.

Specializing the stepwise Pfaffian integration of Section 3 at $C_2 = C_3 = 0$ yields explicit
traveling-wave solution families $u(x, t) = y(x - c t)$ for four nonlinearities:

1. Power-law gKdV ($a(u) = u^n / n$, $n \ge 1$): $\mathrm{sech}^{2/n}$ waves for $c > 0$ and
   repaired $\mathrm{sec}^{2/n}$ waves for odd $n$ and $c < 0$.
2. Schamel--KdV ($a(u) = \alpha \sqrt{u} + \beta u$): squared exponential rational waves for
   $c > 0$.
3. Gardner ($a(u) = 2\alpha u - \beta u^2$): exponential rational waves for $c > 0$.
4. Modified KdV ($a(u) = u^2$, obtained at $\alpha = 0, \beta = -1$): global exponential rational
   waves for $c > 0$.

## Main declarations

* `Papers.arxiv_2507_07112.powerGKdVA`, `Papers.arxiv_2507_07112.powerGKdVPosODE`,
  `Papers.arxiv_2507_07112.powerGKdVPosPDE`,
  `Papers.arxiv_2507_07112.powerGKdVPosPDE_isGKdVSolOn`: power-law gKdV ($c > 0$).
* `Papers.arxiv_2507_07112.powerGKdV_neg_sqrt_c_counterexample`,
  `Papers.arxiv_2507_07112.powerGKdVNegODE`, `Papers.arxiv_2507_07112.powerGKdVNegPDE`,
  `Papers.arxiv_2507_07112.powerGKdV_neg_ode_solution`,
  `Papers.arxiv_2507_07112.powerGKdV_neg_pde_solution`: counterexample and sharp repair for
  power-law gKdV ($c < 0$, odd $n$).
* `Papers.arxiv_2507_07112.schamelKdVA`, `Papers.arxiv_2507_07112.schamelKdVODE`,
  `Papers.arxiv_2507_07112.schamelKdVPDE`,
  `Papers.arxiv_2507_07112.schamelKdVPDE_isGKdVSolOn`: Schamel--KdV traveling waves.
* `Papers.arxiv_2507_07112.gardnerA`, `Papers.arxiv_2507_07112.gardnerODE`,
  `Papers.arxiv_2507_07112.gardnerPDE`, `Papers.arxiv_2507_07112.gardnerPDE_isGKdVSolOn`:
  Gardner traveling waves.
* `Papers.arxiv_2507_07112.mkdvA`, `Papers.arxiv_2507_07112.mkdvExpODE`,
  `Papers.arxiv_2507_07112.mkdvExpPDE`, `Papers.arxiv_2507_07112.mkdvExpPDE_isGKdVSolOn`:
  modified KdV traveling waves.

## Source correspondence

* `main_arxiv.tex`, Section 4 (lines 496–568): Subsection 4.2 (Eq. (19), lines 496–514),
  Subsection 4.3 (lines 520–540), Subsection 4.4 (lines 542–549), and Subsection 4.5
  (Eq. (20), lines 552–568).

## Formalization Notes

* Subsection 4.3 (line 537): for $c < 0$, the argument of $\cos$ contains $\sqrt{c}$ instead of
  $\sqrt{-c}$ (collapsing real $\sqrt{c}$ to $0$); replacing $\sqrt{c}$ by $\sqrt{-c}$ and taking
  the real odd $n$-th root gives the genuine $\mathrm{sec}^{2/n}$ traveling wave.
-/

public section

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Papers.arxiv_2507_07112

/-! ### 1. Subsection 4.3: Power-law gKdV equation $a(u) = u^n / n$ ($n \ge 1$) -/

/-- Power-law gKdV nonlinearity $a(u) = u^n / n$. -/
def powerGKdVA (n : ℕ) (u : ℝ) : ℝ := u ^ n / n

@[simp, grind =]
theorem powerGKdVA_apply (n : ℕ) (u : ℝ) : powerGKdVA n u = u ^ n / n := by rfl

/-- First primitive $H_1(y) = \frac{c}{2} y^2 - \frac{y^{n+2}}{n(n+2)}$ for power-law gKdV. -/
def powerGKdVH1 (n : ℕ) (c y : ℝ) : ℝ := (c / 2) * y ^ 2 - y ^ (n + 2) / (n * (n + 2))

@[simp, grind =]
theorem powerGKdVH1_apply (n : ℕ) (c y : ℝ) :
    powerGKdVH1 n c y = (c / 2) * y ^ 2 - y ^ (n + 2) / (n * (n + 2)) := by rfl

/-- Second primitive $H_2(y) = \frac{c}{2} y - \frac{y^{n+1}}{n(n+1)(n+2)}$ for power-law gKdV. -/
def powerGKdVH2 (n : ℕ) (c y : ℝ) : ℝ :=
  (c / 2) * y - y ^ (n + 1) / (n * (n + 1) * (n + 2))

@[simp, grind =]
theorem powerGKdVH2_apply (n : ℕ) (c y : ℝ) :
    powerGKdVH2 n c y = (c / 2) * y - y ^ (n + 1) / (n * (n + 1) * (n + 2)) := by rfl

/-- Verification of $H_1'(y) = y(c - y^n / n)$ ($n \ge 1$) for power-law gKdV. -/
theorem hasDerivAt_powerGKdVH1 {n : ℕ} (hn : 1 ≤ n) (c y : ℝ) :
    HasDerivAt (powerGKdVH1 n c) (y * (c - powerGKdVA n y)) y := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  convert ((hasDerivAt_pow 2 y).const_mul (c / 2)).sub
    ((hasDerivAt_pow (n + 2) y).div_const ((n : ℝ) * (n + 2))) using 1
  · ext t; simp [powerGKdVH1_apply]
  · rw [powerGKdVA_apply, show n + 2 - 1 = n + 1 by omega]
    simp only [Nat.cast_add, Nat.cast_ofNat, pow_succ]
    field_simp [hn0]

/-- Verification of $H_2'(y) = H_1(y) / y^2$ ($n \ge 1$, $y \neq 0$) for power-law gKdV. -/
theorem hasDerivAt_powerGKdVH2 {n : ℕ} (hn : 1 ≤ n) (c : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (powerGKdVH2 n c) (powerGKdVH1 n c y / y ^ 2) y := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  convert ((hasDerivAt_id y).const_mul (c / 2)).sub
    ((hasDerivAt_pow (n + 1) y).div_const ((n : ℝ) * (n + 1) * (n + 2))) using 1
  · ext t; simp [powerGKdVH2_apply]
  · rw [powerGKdVH1_apply, show n + 1 - 1 = n by omega]
    simp only [Nat.cast_add, Nat.cast_one, pow_add]
    field_simp [hn0, hy]

/-- Reduced radicand $y(C_2 + 2 H_2(y)) - 2 C_3 =
-\frac{2 y^{n+2}}{n(n+1)(n+2)} + c y^2 + C_2 y - 2 C_3$ (line 525). -/
theorem powerGKdV_radicand_eq (n : ℕ) (c C2 C3 y : ℝ) :
    y * (C2 + 2 * powerGKdVH2 n c y) - 2 * C3 =
      -2 * y ^ (n + 2) / (n * (n + 1) * (n + 2)) + c * y ^ 2 + C2 * y - 2 * C3 := by
  simp only [powerGKdVH2_apply, pow_succ]; ring

/-- Explicit $\mathrm{sech}^{2/n}$ traveling-wave ODE profile for power-law gKdV ($c > 0$,
line 532). -/
def powerGKdVPosODE (n : ℕ) (c C1 z : ℝ) : ℝ :=
  ((c * n * (n + 1) * (n + 2)) /
    (2 * Real.cosh ((n : ℝ) / 2 * Real.sqrt c * (C1 - z)) ^ 2)) ^ ((1 : ℝ) / n)

@[simp, grind =]
theorem powerGKdVPosODE_apply (n : ℕ) (c C1 z : ℝ) :
    powerGKdVPosODE n c C1 z =
      ((c * n * (n + 1) * (n + 2)) /
        (2 * Real.cosh ((n : ℝ) / 2 * Real.sqrt c * (C1 - z)) ^ 2)) ^ ((1 : ℝ) / n) := by rfl

/-- Explicit $\mathrm{sech}^{2/n}$ traveling-wave PDE solution for power-law gKdV ($c > 0$,
line 532). -/
def powerGKdVPosPDE (n : ℕ) (c C1 x t : ℝ) : ℝ := powerGKdVPosODE n c C1 (x - c * t)

@[simp, grind =]
theorem powerGKdVPosPDE_apply (n : ℕ) (c C1 x t : ℝ) :
    powerGKdVPosPDE n c C1 x t = powerGKdVPosODE n c C1 (x - c * t) := by rfl

private theorem hasDerivAt_powerGKdVPosODE {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) (C1 z : ℝ) :
    HasDerivAt (powerGKdVPosODE n c C1)
      (powerGKdVPosODE n c C1 z * Real.sqrt c *
        Real.tanh ((n : ℝ) / 2 * Real.sqrt c * (C1 - z))) z := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set A : ℝ := c * n * (n + 1) * (n + 2)
  have hA : 0 < A := by positivity
  set θ : ℝ → ℝ := fun t ↦ (n : ℝ) / 2 * Real.sqrt c * (C1 - t)
  set B : ℝ → ℝ := fun t ↦ A / (2 * Real.cosh (θ t) ^ 2)
  have hB_pos : 0 < B z := by dsimp [B]; positivity
  have hθ : HasDerivAt θ (-((n : ℝ) / 2 * Real.sqrt c)) z := by
    convert ((hasDerivAt_const z C1).sub (hasDerivAt_id z)).const_mul
      ((n : ℝ) / 2 * Real.sqrt c) using 1
    · ext t; simp [θ]
    · ring
  have hcosh : HasDerivAt (fun t ↦ Real.cosh (θ t))
      (Real.sinh (θ z) * (-((n : ℝ) / 2 * Real.sqrt c))) z :=
    (Real.hasDerivAt_cosh (θ z)).comp z hθ
  have hden_ne : 2 * Real.cosh (θ z) ^ 2 ≠ 0 := by positivity
  have hden : HasDerivAt (fun t ↦ 2 * Real.cosh (θ t) ^ 2)
      ((2 : ℝ) * ((2 : ℝ) * Real.cosh (θ z) ^ (2 - 1) *
        (Real.sinh (θ z) * (-((n : ℝ) / 2 * Real.sqrt c))))) z :=
    (hcosh.pow 2).const_mul 2
  have hB : HasDerivAt B
      ((-((2 : ℝ) * ((2 : ℝ) * Real.cosh (θ z) ^ (2 - 1) *
        (Real.sinh (θ z) * (-((n : ℝ) / 2 * Real.sqrt c))))) /
        (2 * Real.cosh (θ z) ^ 2) ^ 2) * A) z := by
    have hinv := (hden.inv hden_ne).const_mul A
    have hfun : (fun y ↦ A * (fun t ↦ 2 * Real.cosh (θ t) ^ 2)⁻¹ y) = B :=
      funext fun t ↦ by simp [B, div_eq_mul_inv, mul_comm]
    rw [hfun] at hinv
    convert hinv using 1; ring
  have hrpow := hB.rpow_const (p := (1 : ℝ) / n) (Or.inl hB_pos.ne')
  have hpow_split : B z ^ ((1 : ℝ) / n) = B z ^ ((1 : ℝ) / n - 1) * B z := by
    rw [← Real.rpow_add_one hB_pos.ne', sub_add_cancel]
  have hval : ((-((2 : ℝ) * ((2 : ℝ) * Real.cosh (θ z) ^ (2 - 1) *
      (Real.sinh (θ z) * (-((n : ℝ) / 2 * Real.sqrt c))))) /
      (2 * Real.cosh (θ z) ^ 2) ^ 2) * A) * ((1 : ℝ) / n) * B z ^ ((1 : ℝ) / n - 1) =
      powerGKdVPosODE n c C1 z * Real.sqrt c *
        Real.tanh ((n : ℝ) / 2 * Real.sqrt c * (C1 - z)) := by
    rw [powerGKdVPosODE_apply, Real.tanh_eq_sinh_div_cosh, hpow_split]
    dsimp only [B, A, θ]
    generalize hE : ((c * ↑n * (↑n + 1) * (↑n + 2)) /
      (2 * Real.cosh (↑n / 2 * Real.sqrt c * (C1 - z)) ^ 2)) ^ ((1 : ℝ) / ↑n - 1) = Epow
    have hc0 : Real.cosh ((n : ℝ) / 2 * Real.sqrt c * (C1 - z)) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hn0, hA.ne', hc0]; ring
  rw [hval] at hrpow; exact hrpow

private theorem contDiff_powerGKdVPosODE {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) (C1 : ℝ) :
    ContDiff ℝ 3 (powerGKdVPosODE n c C1) := by
  have hA : 0 < c * n * (n + 1) * (n + 2) := by positivity
  have hθ : ContDiff ℝ 3 (fun t : ℝ ↦ (n : ℝ) / 2 * Real.sqrt c * (C1 - t)) :=
    contDiff_const.mul (contDiff_const.sub contDiff_id)
  have hden : ContDiff ℝ 3 (fun t : ℝ ↦ 2 * Real.cosh ((n : ℝ) / 2 * Real.sqrt c * (C1 - t)) ^ 2) :=
    contDiff_const.mul (((Real.contDiff_cosh.of_le le_top).comp hθ).pow 2)
  exact (contDiff_const.div hden fun t ↦ by positivity).rpow_const_of_ne
    fun t ↦ div_ne_zero hA.ne' (by positivity)

/-- For $n \ge 1$ and $c > 0$, `powerGKdVPosODE n c C1` solves
$-c y' + y''' + \frac{y^n}{n} y' = 0$ on $\mathbb{R}$ (line 532). -/
theorem powerGKdVPosODE_solves_ode {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) (C1 z : ℝ) :
    -c * deriv (powerGKdVPosODE n c C1) z + iteratedDeriv 3 (powerGKdVPosODE n c C1) z +
      powerGKdVA n (powerGKdVPosODE n c C1 z) * deriv (powerGKdVPosODE n c C1) z = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hA : 0 < c * n * (n + 1) * (n + 2) := by positivity
  have hsq : ∀ t ∈ (Set.univ : Set ℝ),
      deriv (powerGKdVPosODE n c C1) t ^ 2 =
        2 * powerGKdVPosODE n c C1 t * powerGKdVH2 n c (powerGKdVPosODE n c C1 t) := by
    intro t _
    rw [(hasDerivAt_powerGKdVPosODE hn hc C1 t).deriv, powerGKdVPosODE_apply, powerGKdVH2_apply]
    set θ : ℝ := (n : ℝ) / 2 * Real.sqrt c * (C1 - t)
    have hcosh : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
    have hsech : Real.tanh θ ^ 2 = 1 - (Real.cosh θ)⁻¹ ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      have h1 := Real.cosh_sq_sub_sinh_sq θ
      field_simp [hcosh]; linarith
    generalize hB_def : (c * n * (n + 1) * (n + 2)) / (2 * Real.cosh θ ^ 2) = B
    have hB : 0 < B := by rw [← hB_def]; positivity
    have hB_rel : 2 * B / ((n : ℝ) * (n + 1) * (n + 2)) = c * (Real.cosh θ)⁻¹ ^ 2 := by
      rw [← hB_def]; field_simp [hn0, hcosh]
    have hyn : (B ^ ((1 : ℝ) / n)) ^ n = B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le, one_div_mul_cancel hn0, Real.rpow_one]
    set y : ℝ := B ^ ((1 : ℝ) / n)
    have hy_succ : y ^ (n + 1) = B * y := by rw [pow_succ', hyn]; ring
    change (y * Real.sqrt c * Real.tanh θ) ^ 2 =
      2 * y * ((c / 2) * y - y ^ (n + 1) / (n * (n + 1) * (n + 2)))
    rw [hy_succ, mul_pow, mul_pow, Real.sq_sqrt hc.le, hsech]
    calc y ^ 2 * c * (1 - (Real.cosh θ)⁻¹ ^ 2)
        = y ^ 2 * (c - c * (Real.cosh θ)⁻¹ ^ 2) := by ring
      _ = y ^ 2 * (c - 2 * B / (n * (n + 1) * (n + 2))) := by rw [← hB_rel]
      _ = 2 * y * ((c / 2) * y - B * y / (n * (n + 1) * (n + 2))) := by ring
  have hdense := dense_ne_of_ne_single isOpen_univ C1
    (f := deriv (powerGKdVPosODE n c C1)) fun t _ ht ↦ by
      rw [(hasDerivAt_powerGKdVPosODE hn hc C1 t).deriv]
      have hy0 : powerGKdVPosODE n c C1 t ≠ 0 := by rw [powerGKdVPosODE_apply]; positivity
      have hθ0 : (n : ℝ) / 2 * Real.sqrt c * (C1 - t) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (div_ne_zero hn0 two_ne_zero) hsc) (sub_ne_zero.mpr ht.symm)
      have htanh0 : Real.tanh ((n : ℝ) / 2 * Real.sqrt c * (C1 - t)) ≠ 0 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_ne_zero (Real.sinh_ne_zero.mpr hθ0) (Real.cosh_pos _).ne'
      exact mul_ne_zero (mul_ne_zero hy0 hsc) htanh0
  have h := ode_of_sq_deriv_eq_two_mul_H2 (a := powerGKdVA n) (H1 := powerGKdVH1 n c)
    (H2 := powerGKdVH2 n c) (y := powerGKdVPosODE n c C1) (Iy := {w : ℝ | w ≠ 0}) isOpen_univ
    ((continuous_pow n).div_const (n : ℝ)).continuousOn
    (contDiff_powerGKdVPosODE hn hc C1).contDiffOn
    (fun t _ ↦ by rw [powerGKdVPosODE_apply]; change _ ≠ 0; positivity) (fun _ hw ↦ hw)
    (fun w _ ↦ hasDerivAt_powerGKdVH1 hn c w) (fun _ hw ↦ hasDerivAt_powerGKdVH2 hn c hw)
    hsq hdense z trivial
  rw [powerGKdVA_apply] at h; exact h

/-- For $n \ge 1$ and $c > 0$, `powerGKdVPosPDE n c C1` is a global classical solution to the
power-law gKdV PDE on $\mathbb{R}^2$ (line 532). -/
theorem powerGKdVPosPDE_isGKdVSolOn {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) (C1 : ℝ) :
    IsGKdVSolOn (powerGKdVA n) (powerGKdVPosPDE n c C1) Set.univ := by
  have h := (isGKdVSolOn_travelingWaveAnsatz_iff isOpen_univ
    (contDiff_powerGKdVPosODE hn hc C1).contDiffOn).mpr
    fun z _ ↦ powerGKdVPosODE_solves_ode hn hc C1 z
  rw [show powerGKdVPosPDE n c C1 = travelingWaveAnsatz c (powerGKdVPosODE n c C1) by
    ext x t; simp [powerGKdVPosPDE_apply, travelingWaveAnsatz_apply]]
  exact h

/-- Repaired $\mathrm{sec}^{2/n}$ traveling-wave ODE profile for power-law gKdV with $c < 0$ and
odd $n$, replacing $\sqrt{c}$ by $\sqrt{-c}$ and taking the real odd $n$-th root (line 537). -/
def powerGKdVNegODE (n : ℕ) (c C1 z : ℝ) : ℝ :=
  -(((-c) * n * (n + 1) * (n + 2)) /
    (2 * Real.cos ((n : ℝ) / 2 * Real.sqrt (-c) * (C1 - z)) ^ 2)) ^ ((1 : ℝ) / n)

@[simp, grind =]
theorem powerGKdVNegODE_apply (n : ℕ) (c C1 z : ℝ) :
    powerGKdVNegODE n c C1 z =
      -(((-c) * n * (n + 1) * (n + 2)) /
        (2 * Real.cos ((n : ℝ) / 2 * Real.sqrt (-c) * (C1 - z)) ^ 2)) ^ ((1 : ℝ) / n) := by rfl

/-- Repaired $\mathrm{sec}^{2/n}$ traveling-wave PDE solution for power-law gKdV ($c < 0$,
odd $n$). -/
def powerGKdVNegPDE (n : ℕ) (c C1 x t : ℝ) : ℝ := powerGKdVNegODE n c C1 (x - c * t)

@[simp, grind =]
theorem powerGKdVNegPDE_apply (n : ℕ) (c C1 x t : ℝ) :
    powerGKdVNegPDE n c C1 x t = powerGKdVNegODE n c C1 (x - c * t) := by rfl

private theorem hasDerivAt_powerGKdVNegODE {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c < 0) {C1 z : ℝ}
    (hcos : Real.cos ((n : ℝ) / 2 * Real.sqrt (-c) * (C1 - z)) ≠ 0) :
    HasDerivAt (powerGKdVNegODE n c C1)
      (-powerGKdVNegODE n c C1 z * Real.sqrt (-c) *
        (Real.sin ((n : ℝ) / 2 * Real.sqrt (-c) * (C1 - z)) /
          Real.cos ((n : ℝ) / 2 * Real.sqrt (-c) * (C1 - z)))) z := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnc : 0 < -c := neg_pos.mpr hc
  set A : ℝ := (-c) * n * (n + 1) * (n + 2)
  have hA : 0 < A := by positivity
  set θ : ℝ → ℝ := fun t ↦ (n : ℝ) / 2 * Real.sqrt (-c) * (C1 - t)
  set B : ℝ → ℝ := fun t ↦ A / (2 * Real.cos (θ t) ^ 2)
  have hB_pos : 0 < B z := by dsimp [B]; positivity
  have hθ : HasDerivAt θ (-((n : ℝ) / 2 * Real.sqrt (-c))) z := by
    convert ((hasDerivAt_const z C1).sub (hasDerivAt_id z)).const_mul
      ((n : ℝ) / 2 * Real.sqrt (-c)) using 1
    · ext t; simp [θ]
    · ring
  have hcos_d : HasDerivAt (fun t ↦ Real.cos (θ t))
      (-Real.sin (θ z) * (-((n : ℝ) / 2 * Real.sqrt (-c)))) z :=
    (Real.hasDerivAt_cos (θ z)).comp z hθ
  have hden_ne : 2 * Real.cos (θ z) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hcos)
  have hden : HasDerivAt (fun t ↦ 2 * Real.cos (θ t) ^ 2)
      ((2 : ℝ) * ((2 : ℝ) * Real.cos (θ z) ^ (2 - 1) *
        (-Real.sin (θ z) * (-((n : ℝ) / 2 * Real.sqrt (-c)))))) z :=
    (hcos_d.pow 2).const_mul 2
  have hB : HasDerivAt B
      ((-((2 : ℝ) * ((2 : ℝ) * Real.cos (θ z) ^ (2 - 1) *
        (-Real.sin (θ z) * (-((n : ℝ) / 2 * Real.sqrt (-c)))))) /
        (2 * Real.cos (θ z) ^ 2) ^ 2) * A) z := by
    have hinv := (hden.inv hden_ne).const_mul A
    have hfun : (fun y ↦ A * (fun t ↦ 2 * Real.cos (θ t) ^ 2)⁻¹ y) = B :=
      funext fun t ↦ by simp [B, div_eq_mul_inv, mul_comm]
    rw [hfun] at hinv
    convert hinv using 1; ring
  have hrpow := (hB.rpow_const (p := (1 : ℝ) / n) (Or.inl hB_pos.ne')).neg
  have hpow_split : B z ^ ((1 : ℝ) / n) = B z ^ ((1 : ℝ) / n - 1) * B z := by
    rw [← Real.rpow_add_one hB_pos.ne', sub_add_cancel]
  have hval : -(((-((2 : ℝ) * ((2 : ℝ) * Real.cos (θ z) ^ (2 - 1) *
      (-Real.sin (θ z) * (-((n : ℝ) / 2 * Real.sqrt (-c)))))) /
      (2 * Real.cos (θ z) ^ 2) ^ 2) * A) * ((1 : ℝ) / n) * B z ^ ((1 : ℝ) / n - 1)) =
      -powerGKdVNegODE n c C1 z * Real.sqrt (-c) *
        (Real.sin ((n : ℝ) / 2 * Real.sqrt (-c) * (C1 - z)) /
          Real.cos ((n : ℝ) / 2 * Real.sqrt (-c) * (C1 - z))) := by
    rw [powerGKdVNegODE_apply, hpow_split]
    have hθz : (n : ℝ) / 2 * Real.sqrt (-c) * (C1 - z) = θ z := rfl
    have hcos' : Real.cos (θ z) ≠ 0 := hcos
    rw [hθz]
    dsimp only [B, A]
    generalize hE : (((-c) * ↑n * (↑n + 1) * (↑n + 2)) /
      (2 * Real.cos (θ z) ^ 2)) ^ ((1 : ℝ) / ↑n - 1) = Epow
    field_simp [hn0, hA.ne', hcos']; ring
  rw [hval] at hrpow; exact hrpow

private theorem contDiffOn_powerGKdVNegODE {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c < 0) (C1 : ℝ) :
    ContDiffOn ℝ 3 (powerGKdVNegODE n c C1)
      {z : ℝ | Real.cos ((n : ℝ) / 2 * Real.sqrt (-c) * (C1 - z)) ≠ 0} := by
  let S : Set ℝ := {z : ℝ | Real.cos ((n : ℝ) / 2 * Real.sqrt (-c) * (C1 - z)) ≠ 0}
  have hnc : 0 < -c := neg_pos.mpr hc
  have hA : 0 < (-c) * n * (n + 1) * (n + 2) := by positivity
  have hθ : ContDiffOn ℝ 3 (fun t : ℝ ↦ (n : ℝ) / 2 * Real.sqrt (-c) * (C1 - t)) S :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).contDiffOn
  have hden : ContDiffOn ℝ 3
      (fun t : ℝ ↦ 2 * Real.cos ((n : ℝ) / 2 * Real.sqrt (-c) * (C1 - t)) ^ 2) S :=
    contDiffOn_const.mul (((Real.contDiff_cos.of_le le_top).comp_contDiffOn hθ).pow 2)
  have hB : ContDiffOn ℝ 3 (fun t : ℝ ↦
      ((-c) * n * (n + 1) * (n + 2)) /
        (2 * Real.cos ((n : ℝ) / 2 * Real.sqrt (-c) * (C1 - t)) ^ 2)) S :=
    contDiffOn_const.div hden fun _ hz ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 hz)
  exact (hB.rpow_const_of_ne fun _ hz ↦
    div_ne_zero hA.ne' (mul_ne_zero two_ne_zero (pow_ne_zero 2 hz))).neg

/-- **Erratum 2 counterexample (Subsection 4.3, line 537)**: for $n = 1$, $c = -1$, $C_1 = 0$, the
literal formula printed with $\sqrt{c}$ collapses (since $\sqrt{-1} = 0$ in $\mathbb{R}$) to the
constant $-3$ with identically zero derivative, whereas `powerGKdVNegPDE` gives a non-constant
traveling wave taking distinct values $-3$ and $-6$. -/
theorem powerGKdV_neg_sqrt_c_counterexample :
    let uLit : ℝ → ℝ → ℝ := fun x t ↦
      (((-1 : ℝ) * (1 : ℕ) * ((1 : ℕ) + 1) * ((1 : ℕ) + 2)) /
        (2 * Real.cos (((1 : ℕ) : ℝ) / 2 * Real.sqrt (-1) * (0 - x + (-1) * t)) ^ 2)) ^
        ((1 : ℝ) / (1 : ℕ))
    (∀ x t : ℝ, uLit x t = -3) ∧ (∀ z : ℝ, deriv (fun s ↦ uLit s 0) z = 0) ∧
      powerGKdVNegPDE 1 (-1) 0 0 0 = -3 ∧
      powerGKdVNegPDE 1 (-1) 0 (Real.pi / 2) 0 = -6 ∧
      deriv (powerGKdVNegODE 1 (-1) 0) (Real.pi / 2) ≠ 0 := by
  intro uLit
  have hsqrt_neg1 : Real.sqrt (-1) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
  have hlit : ∀ x t : ℝ, uLit x t = -3 := by
    intro x t; dsimp [uLit]; rw [hsqrt_neg1]
    simp only [Nat.cast_one, mul_zero, zero_mul, Real.cos_zero, one_pow, mul_one, div_one,
      Real.rpow_one]; norm_num
  have hsq4 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨hlit, fun z ↦ ?_, ?_, ?_, ?_⟩
  · have hfn : (fun s ↦ uLit s 0) = fun _ ↦ (-3 : ℝ) := funext fun s ↦ hlit s 0
    rw [hfn, deriv_const]
  · simp [powerGKdVNegPDE_apply, powerGKdVNegODE_apply]; norm_num
  · simp only [powerGKdVNegPDE_apply, powerGKdVNegODE_apply, Nat.cast_one, neg_neg, one_mul,
      zero_sub, Real.sqrt_one]
    rw [show 1 / 2 * 1 * -(Real.pi / 2 - -1 * 0) = -(Real.pi / 4) by ring,
      Real.cos_neg, Real.cos_pi_div_four, hsq4, div_one, Real.rpow_one]; norm_num
  · have hcos : Real.cos (((1 : ℕ) : ℝ) / 2 * Real.sqrt (-(-1)) * (0 - Real.pi / 2)) ≠ 0 := by
      simp only [Nat.cast_one, neg_neg, Real.sqrt_one, zero_sub]
      rw [show 1 / 2 * 1 * -(Real.pi / 2) = -(Real.pi / 4) by ring,
        Real.cos_neg, Real.cos_pi_div_four]; positivity
    rw [(hasDerivAt_powerGKdVNegODE le_rfl (by norm_num) hcos).deriv]
    simp only [powerGKdVNegODE_apply, Nat.cast_one, neg_neg, one_mul, zero_sub, Real.sqrt_one]
    rw [show 1 / 2 * 1 * -(Real.pi / 2) = -(Real.pi / 4) by ring,
      Real.sin_neg, Real.cos_neg, Real.sin_pi_div_four, Real.cos_pi_div_four, hsq4, div_one,
      Real.rpow_one]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2]; norm_num

/-- **Erratum 2 sharp repair (ODE)**: for odd $n \ge 1$ and $c < 0$, `powerGKdVNegODE n c C1`
solves $-c y' + y''' + \frac{y^n}{n} y' = 0$ wherever
$\cos\left(\frac{n}{2}\sqrt{-c}(C_1 - z)\right) \neq 0$. -/
theorem powerGKdV_neg_ode_solution {n : ℕ} (hn : Odd n) {c C1 z : ℝ} (hc : c < 0)
    (hcos : Real.cos ((n : ℝ) / 2 * Real.sqrt (-c) * (C1 - z)) ≠ 0) :
    -c * deriv (powerGKdVNegODE n c C1) z + iteratedDeriv 3 (powerGKdVNegODE n c C1) z +
      powerGKdVA n (powerGKdVNegODE n c C1 z) * deriv (powerGKdVNegODE n c C1) z = 0 := by
  have hn1 : 1 ≤ n := hn.pos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnc : 0 < -c := neg_pos.mpr hc
  have hsnc : Real.sqrt (-c) ≠ 0 := (Real.sqrt_pos.mpr hnc).ne'
  have hA : 0 < (-c) * n * (n + 1) * (n + 2) := by positivity
  let J : Set ℝ := {t : ℝ | Real.cos ((n : ℝ) / 2 * Real.sqrt (-c) * (C1 - t)) ≠ 0}
  have hJ : IsOpen J := isOpen_ne.preimage
    (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  have hsq : ∀ t ∈ J,
      deriv (powerGKdVNegODE n c C1) t ^ 2 =
        2 * powerGKdVNegODE n c C1 t * powerGKdVH2 n c (powerGKdVNegODE n c C1 t) := by
    intro t ht
    rw [(hasDerivAt_powerGKdVNegODE hn1 hc ht).deriv, powerGKdVNegODE_apply, powerGKdVH2_apply]
    set θ : ℝ := (n : ℝ) / 2 * Real.sqrt (-c) * (C1 - t)
    have htcos : Real.cos θ ≠ 0 := ht
    have hsc_id : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    generalize hB_def : ((-c) * n * (n + 1) * (n + 2)) / (2 * Real.cos θ ^ 2) = B
    have hB : 0 < B := by
      rw [← hB_def]; exact div_pos hA (mul_pos two_pos (sq_pos_of_ne_zero htcos))
    have hB_rel : 2 * B / ((n : ℝ) * (n + 1) * (n + 2)) = (-c) / Real.cos θ ^ 2 := by
      rw [← hB_def]; field_simp [hn0, htcos]
    have hyn : (-(B ^ ((1 : ℝ) / n))) ^ n = -B := by
      rw [hn.neg_pow, ← Real.rpow_natCast, ← Real.rpow_mul hB.le,
        one_div_mul_cancel hn0, Real.rpow_one]
    set y : ℝ := -(B ^ ((1 : ℝ) / n))
    have hy_succ : y ^ (n + 1) = (-B) * y := by rw [pow_succ', hyn]; ring
    change (-y * Real.sqrt (-c) * (Real.sin θ / Real.cos θ)) ^ 2 =
      2 * y * ((c / 2) * y - y ^ (n + 1) / (n * (n + 1) * (n + 2)))
    rw [hy_succ, mul_pow, mul_pow, neg_sq, Real.sq_sqrt hnc.le, div_pow, hsc_id]
    have htrig : (-c) * ((1 - Real.cos θ ^ 2) / Real.cos θ ^ 2) =
        c + (-c) / Real.cos θ ^ 2 := by field_simp [htcos]; ring
    calc y ^ 2 * (-c) * ((1 - Real.cos θ ^ 2) / Real.cos θ ^ 2)
        = y ^ 2 * ((-c) * ((1 - Real.cos θ ^ 2) / Real.cos θ ^ 2)) := by ring
      _ = y ^ 2 * (c + 2 * B / (n * (n + 1) * (n + 2))) := by rw [htrig, ← hB_rel]
      _ = 2 * y * ((c / 2) * y - (-B) * y / (n * (n + 1) * (n + 2))) := by ring
  have hdense := dense_sin_ne_of_cos_ne (C1 := C1)
    (mul_pos (div_pos (Nat.cast_pos.mpr hn1) (by norm_num : (0 : ℝ) < 2))
      (Real.sqrt_pos.mpr hnc))
  have hdense' : ∀ t ∈ J, ∀ ε > 0,
      ∃ t' ∈ J, |t' - t| < ε ∧ deriv (powerGKdVNegODE n c C1) t' ≠ 0 := by
    intro t ht ε hε
    obtain ⟨t', ht', hdist, hsin⟩ := hdense t ht ε hε
    refine ⟨t', ht', hdist, ?_⟩
    rw [(hasDerivAt_powerGKdVNegODE hn1 hc ht').deriv]
    have hy0 : powerGKdVNegODE n c C1 t' ≠ 0 := by
      rw [powerGKdVNegODE_apply, neg_ne_zero]
      exact (Real.rpow_pos_of_pos
        (div_pos hA (mul_pos (by norm_num : (0 : ℝ) < 2)
          (sq_pos_of_ne_zero (ht' : Real.cos _ ≠ 0)))) _).ne'
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hy0) hsnc) (div_ne_zero hsin ht')
  have h := ode_of_sq_deriv_eq_two_mul_H2 (a := powerGKdVA n) (H1 := powerGKdVH1 n c)
    (H2 := powerGKdVH2 n c) (y := powerGKdVNegODE n c C1) (Iy := {w : ℝ | w ≠ 0}) hJ
    ((continuous_pow n).div_const (n : ℝ)).continuousOn
    (contDiffOn_powerGKdVNegODE hn1 hc C1)
    (fun t ht ↦ by
      rw [powerGKdVNegODE_apply]; change -_ ≠ 0; rw [neg_ne_zero]
      exact (Real.rpow_pos_of_pos
        (div_pos hA (mul_pos (by norm_num : (0 : ℝ) < 2)
          (sq_pos_of_ne_zero (ht : Real.cos _ ≠ 0)))) _).ne')
    (fun _ hw ↦ hw) (fun w _ ↦ hasDerivAt_powerGKdVH1 hn1 c w)
    (fun _ hw ↦ hasDerivAt_powerGKdVH2 hn1 c hw) hsq hdense' z hcos
  rw [powerGKdVA_apply] at h; exact h

/-- **Erratum 2 sharp repair (PDE)**: for odd $n \ge 1$ and $c < 0$, `powerGKdVNegPDE n c C1` is a
classical solution to the power-law gKdV PDE on the open locus where
$\cos\left(\frac{n}{2}\sqrt{-c}(C_1 - x + c t)\right) \neq 0$. -/
theorem powerGKdV_neg_pde_solution {n : ℕ} (hn : Odd n) {c : ℝ} (hc : c < 0) (C1 : ℝ) :
    IsGKdVSolOn (powerGKdVA n) (powerGKdVNegPDE n c C1)
      {q : ℝ × ℝ | Real.cos ((n : ℝ) / 2 * Real.sqrt (-c) * (C1 - (q.1 - c * q.2))) ≠ 0} := by
  let J : Set ℝ := {t : ℝ | Real.cos ((n : ℝ) / 2 * Real.sqrt (-c) * (C1 - t)) ≠ 0}
  have hJ : IsOpen J := isOpen_ne.preimage
    (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  have h := (isGKdVSolOn_travelingWaveAnsatz_iff hJ
    (contDiffOn_powerGKdVNegODE hn.pos hc C1)).mpr
    fun z hz ↦ powerGKdV_neg_ode_solution hn hc hz
  rw [show powerGKdVNegPDE n c C1 = travelingWaveAnsatz c (powerGKdVNegODE n c C1) by
    ext x t; simp [powerGKdVNegPDE_apply, travelingWaveAnsatz_apply]]
  exact h

/-! ### 2. Subsection 4.4: Schamel--KdV equation $a(u) = \alpha \sqrt{u} + \beta u$ -/

/-- Schamel--KdV nonlinearity $a(u) = \alpha \sqrt{u} + \beta u$. -/
def schamelKdVA (α β u : ℝ) : ℝ := α * Real.sqrt u + β * u

@[simp, grind =]
theorem schamelKdVA_apply (α β u : ℝ) : schamelKdVA α β u = α * Real.sqrt u + β * u := by rfl

/-- First primitive $H_1(y) = \frac{c}{2} y^2 - \frac{2\alpha}{5} y^2\sqrt{y} - \frac{\beta}{3} y^3$
for Schamel--KdV ($y > 0$). -/
def schamelKdVH1 (α β c y : ℝ) : ℝ :=
  (c / 2) * y ^ 2 - (2 * α / 5) * y ^ 2 * Real.sqrt y - (β / 3) * y ^ 3

@[simp, grind =]
theorem schamelKdVH1_apply (α β c y : ℝ) :
    schamelKdVH1 α β c y =
      (c / 2) * y ^ 2 - (2 * α / 5) * y ^ 2 * Real.sqrt y - (β / 3) * y ^ 3 := by rfl

/-- Second primitive $H_2(y) = \frac{c}{2} y - \frac{4\alpha}{15} y\sqrt{y} - \frac{\beta}{6} y^2$
for Schamel--KdV ($y > 0$). -/
def schamelKdVH2 (α β c y : ℝ) : ℝ :=
  (c / 2) * y - (4 * α / 15) * y * Real.sqrt y - (β / 6) * y ^ 2

@[simp, grind =]
theorem schamelKdVH2_apply (α β c y : ℝ) :
    schamelKdVH2 α β c y =
      (c / 2) * y - (4 * α / 15) * y * Real.sqrt y - (β / 6) * y ^ 2 := by rfl

/-- Verification of $H_1'(y) = y(c - (\alpha \sqrt{y} + \beta y))$ ($y > 0$) for Schamel--KdV. -/
theorem hasDerivAt_schamelKdVH1 (α β c : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (schamelKdVH1 α β c) (y * (c - schamelKdVA α β y)) y := by
  have hsq := ((hasDerivAt_pow 2 y).mul ((hasDerivAt_id y).sqrt hy.ne')).const_mul (2 * α / 5)
  simp only [id_eq] at hsq
  convert (((hasDerivAt_pow 2 y).const_mul (c / 2)).sub hsq).sub
    ((hasDerivAt_pow 3 y).const_mul (β / 3)) using 1
  · ext t; simp [schamelKdVH1_apply]; ring
  · rw [schamelKdVA_apply]
    have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have hsy2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    field_simp [hsy]
    generalize Real.sqrt y = s at hsy2 ⊢
    linear_combination -6 * y * α * hsy2

/-- Verification of $H_2'(y) = H_1(y) / y^2$ ($y > 0$) for Schamel--KdV. -/
theorem hasDerivAt_schamelKdVH2 (α β c : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (schamelKdVH2 α β c) (schamelKdVH1 α β c y / y ^ 2) y := by
  have hsq := ((hasDerivAt_id y).mul ((hasDerivAt_id y).sqrt hy.ne')).const_mul (4 * α / 15)
  simp only [id_eq] at hsq
  convert (((hasDerivAt_id y).const_mul (c / 2)).sub hsq).sub
    ((hasDerivAt_pow 2 y).const_mul (β / 6)) using 1
  · ext t; simp [schamelKdVH2_apply]; ring
  · rw [schamelKdVH1_apply]
    have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have hsy2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    field_simp [hy.ne', hsy]
    generalize Real.sqrt y = s at hsy2 ⊢
    linear_combination -360 * α * hsy2

/-- Denominator $240\alpha e^{\frac{1}{2}\sqrt{c}(C_1 - z)} + e^{\sqrt{c}(C_1 - z)} +
67500 \beta c + 14400 \alpha^2$ in the Schamel--KdV traveling wave (line 547). -/
def schamelKdVDenom (α β c C1 z : ℝ) : ℝ :=
  240 * α * Real.exp ((1 / 2 : ℝ) * Real.sqrt c * (C1 - z)) +
    Real.exp (Real.sqrt c * (C1 - z)) + 67500 * β * c + 14400 * α ^ 2

@[simp, grind =]
theorem schamelKdVDenom_apply (α β c C1 z : ℝ) :
    schamelKdVDenom α β c C1 z =
      240 * α * Real.exp ((1 / 2 : ℝ) * Real.sqrt c * (C1 - z)) +
        Real.exp (Real.sqrt c * (C1 - z)) + 67500 * β * c + 14400 * α ^ 2 := by rfl

/-- Explicit traveling-wave ODE profile for Schamel--KdV ($c > 0$, line 547). -/
def schamelKdVODE (α β c C1 z : ℝ) : ℝ :=
  ((900 * c * Real.exp ((1 / 2 : ℝ) * Real.sqrt c * (C1 - z))) / schamelKdVDenom α β c C1 z) ^ 2

@[simp, grind =]
theorem schamelKdVODE_apply (α β c C1 z : ℝ) :
    schamelKdVODE α β c C1 z =
      ((900 * c * Real.exp ((1 / 2 : ℝ) * Real.sqrt c * (C1 - z))) /
        schamelKdVDenom α β c C1 z) ^ 2 := by rfl

/-- Explicit traveling-wave PDE solution for Schamel--KdV ($c > 0$, line 547). -/
def schamelKdVPDE (α β c C1 x t : ℝ) : ℝ := schamelKdVODE α β c C1 (x - c * t)

@[simp, grind =]
theorem schamelKdVPDE_apply (α β c C1 x t : ℝ) :
    schamelKdVPDE α β c C1 x t = schamelKdVODE α β c C1 (x - c * t) := by rfl

private theorem hasDerivAt_schamelKdVODE {α β c C1 z : ℝ}
    (hden : 0 < schamelKdVDenom α β c C1 z) :
    HasDerivAt (schamelKdVODE α β c C1)
      (schamelKdVODE α β c C1 z * Real.sqrt c *
        ((Real.exp ((1 / 2 : ℝ) * Real.sqrt c * (C1 - z)) ^ 2 -
          (67500 * β * c + 14400 * α ^ 2)) / schamelKdVDenom α β c C1 z)) z := by
  set E : ℝ → ℝ := fun t ↦ Real.exp ((1 / 2 : ℝ) * Real.sqrt c * (C1 - t))
  set K : ℝ := 67500 * β * c + 14400 * α ^ 2
  have hE : HasDerivAt E (E z * (-((1 / 2 : ℝ) * Real.sqrt c))) z := by
    have ha : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sqrt c * (C1 - t))
        (-((1 / 2 : ℝ) * Real.sqrt c)) z := by
      convert ((hasDerivAt_const z C1).sub (hasDerivAt_id z)).const_mul
        ((1 / 2 : ℝ) * Real.sqrt c) using 1
      · ext t; simp
      · ring
    exact (Real.hasDerivAt_exp _).comp z ha
  have hD_eq : ∀ t : ℝ, schamelKdVDenom α β c C1 t = 240 * α * E t + E t ^ 2 + K := by
    intro t; simp only [schamelKdVDenom_apply, E, K, ← Real.exp_nat_mul]; ring_nf
  have hD_deriv : HasDerivAt (schamelKdVDenom α β c C1)
      ((240 * α * (E z * (-((1 / 2 : ℝ) * Real.sqrt c))) +
        ((2 : ℕ) : ℝ) * E z ^ (2 - 1) * (E z * (-((1 / 2 : ℝ) * Real.sqrt c)))) + 0) z := by
    convert ((hE.const_mul (240 * α)).add (hE.pow 2)).add_const K using 1
    · ext t; rw [hD_eq t]; simp
    · rw [add_zero]
  have hq := ((hE.const_mul (900 * c)).div hD_deriv hden.ne').pow 2
  have hval : (((2 : ℕ) : ℝ) *
      (((fun t ↦ 900 * c * E t) / schamelKdVDenom α β c C1) z) ^ (2 - 1) *
      (((900 * c * (E z * (-((1 / 2 : ℝ) * Real.sqrt c)))) * schamelKdVDenom α β c C1 z -
        (900 * c * E z) *
          ((240 * α * (E z * (-((1 / 2 : ℝ) * Real.sqrt c))) +
            ((2 : ℕ) : ℝ) * E z ^ (2 - 1) * (E z * (-((1 / 2 : ℝ) * Real.sqrt c)))) + 0)) /
        schamelKdVDenom α β c C1 z ^ 2)) =
      schamelKdVODE α β c C1 z * Real.sqrt c *
        ((E z ^ 2 - K) / schamelKdVDenom α β c C1 z) := by
    simp only [Pi.div_apply, Nat.cast_ofNat]
    rw [schamelKdVODE_apply]
    have hEz1 : Real.exp ((1 / 2 : ℝ) * Real.sqrt c * (C1 - z)) = E z := rfl
    rw [hEz1]
    generalize hD_def : schamelKdVDenom α β c C1 z = D
    have hD_ne : D ≠ 0 := by rw [← hD_def]; exact hden.ne'
    have hD_val : D = 240 * α * E z + E z ^ 2 + K := by rw [← hD_def, hD_eq z]
    generalize hEz : E z = ez at hD_val ⊢
    field_simp [hD_ne]; rw [hD_val]
    have hD_ne' : 240 * α * ez + ez ^ 2 + K ≠ 0 := hD_val ▸ hD_ne
    rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one]
    field_simp [hD_ne']
    have hD_ne'' : ez * (240 * α + ez) + K ≠ 0 := by convert hD_ne' using 1; ring
    field_simp [hD_ne'']; ring
  rw [hval] at hq
  have hfun : (((fun t ↦ 900 * c * E t) / schamelKdVDenom α β c C1) ^ 2) =
      schamelKdVODE α β c C1 := funext fun t ↦ by simp [schamelKdVODE_apply, E]
  rwa [hfun] at hq

private theorem contDiffOn_schamelKdVODE (α β c C1 : ℝ) :
    ContDiffOn ℝ 3 (schamelKdVODE α β c C1) {z : ℝ | 0 < schamelKdVDenom α β c C1 z} := by
  let S : Set ℝ := {z : ℝ | 0 < schamelKdVDenom α β c C1 z}
  have hE1 : ContDiffOn ℝ 3 (fun t : ℝ ↦ Real.exp ((1 / 2 : ℝ) * Real.sqrt c * (C1 - t))) S :=
    ((Real.contDiff_exp.of_le le_top).comp
      ((contDiff_const.mul contDiff_const).mul (contDiff_const.sub contDiff_id))).contDiffOn
  have hE2 : ContDiffOn ℝ 3 (fun t : ℝ ↦ Real.exp (Real.sqrt c * (C1 - t))) S :=
    ((Real.contDiff_exp.of_le le_top).comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))).contDiffOn
  have hD : ContDiffOn ℝ 3 (schamelKdVDenom α β c C1) S :=
    (((contDiffOn_const.mul hE1).add hE2).add contDiffOn_const).add contDiffOn_const
  exact ((contDiffOn_const.mul hE1).div hD fun _ hz ↦ hz.ne').pow 2

/-- For $c > 0$, `schamelKdVODE α β c C1` solves
$-c y' + y''' + (\alpha \sqrt{y} + \beta y) y' = 0$ on the open set where
`schamelKdVDenom α β c C1 z > 0` (line 547). -/
theorem schamelKdVODE_solves_ode {α β c C1 z : ℝ} (hc : 0 < c)
    (hden : 0 < schamelKdVDenom α β c C1 z) :
    -c * deriv (schamelKdVODE α β c C1) z + iteratedDeriv 3 (schamelKdVODE α β c C1) z +
      schamelKdVA α β (schamelKdVODE α β c C1 z) * deriv (schamelKdVODE α β c C1) z = 0 := by
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  let J : Set ℝ := {t : ℝ | 0 < schamelKdVDenom α β c C1 t}
  have hJ : IsOpen J := isOpen_lt continuous_const (by unfold schamelKdVDenom; fun_prop)
  have hy_pos : ∀ t ∈ J, 0 < schamelKdVODE α β c C1 t := by
    intro t ht; rw [schamelKdVODE_apply]; exact sq_pos_of_pos (div_pos (by positivity) ht)
  have hsq : ∀ t ∈ J,
      deriv (schamelKdVODE α β c C1) t ^ 2 =
        2 * schamelKdVODE α β c C1 t * schamelKdVH2 α β c (schamelKdVODE α β c C1 t) := by
    intro t ht
    rw [(hasDerivAt_schamelKdVODE ht).deriv, schamelKdVH2_apply]
    set E : ℝ := Real.exp ((1 / 2 : ℝ) * Real.sqrt c * (C1 - t))
    set K : ℝ := 67500 * β * c + 14400 * α ^ 2
    have hD : schamelKdVDenom α β c C1 t = 240 * α * E + E ^ 2 + K := by
      simp only [schamelKdVDenom_apply, E, K, ← Real.exp_nat_mul]; ring_nf
    set w : ℝ := (900 * c * E) / schamelKdVDenom α β c C1 t
    have hw_pos : 0 < w := div_pos (by positivity) ht
    have hsqrt_y : Real.sqrt (schamelKdVODE α β c C1 t) = w := by
      rw [schamelKdVODE_apply]; exact Real.sqrt_sq hw_pos.le
    rw [hsqrt_y]
    change (w ^ 2 * Real.sqrt c * ((E ^ 2 - K) / schamelKdVDenom α β c C1 t)) ^ 2 =
      2 * w ^ 2 * ((c / 2) * w ^ 2 - (4 * α / 15) * w ^ 2 * w - (β / 6) * (w ^ 2) ^ 2)
    rw [hD]; dsimp only [w]; rw [hD]
    have hD_ne : 240 * α * E + E ^ 2 + K ≠ 0 := by rw [← hD]; exact ht.ne'
    field_simp [hD_ne]; rw [Real.sq_sqrt hc.le]; dsimp only [K]; ring
  have hdense := dense_exp_sq_ne hJ (mul_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0) hsc)
    (K := 67500 * β * c + 14400 * α ^ 2)
    (f := deriv (schamelKdVODE α β c C1)) fun t ht hne ↦ by
      rw [(hasDerivAt_schamelKdVODE ht).deriv]
      exact mul_ne_zero (mul_ne_zero (hy_pos _ ht).ne' hsc)
        (div_ne_zero (sub_ne_zero.mpr hne) ht.ne')
  have h := ode_of_sq_deriv_eq_two_mul_H2 (a := schamelKdVA α β) (H1 := schamelKdVH1 α β c)
    (H2 := schamelKdVH2 α β c) (y := schamelKdVODE α β c C1) (Iy := Set.Ioi 0) hJ
    ((continuous_const.mul Real.continuous_sqrt).add
      (continuous_const.mul continuous_id)).continuousOn
    (contDiffOn_schamelKdVODE α β c C1) hy_pos (fun _ hw ↦ hw.ne')
    (fun _ hw ↦ hasDerivAt_schamelKdVH1 α β c hw) (fun _ hw ↦ hasDerivAt_schamelKdVH2 α β c hw)
    hsq hdense z hden
  rw [schamelKdVA_apply] at h; exact h

/-- For $c > 0$, `schamelKdVPDE α β c C1` is a classical solution to the Schamel--KdV PDE on
$\{(x, t) \mid \text{schamelKdVDenom } \alpha\ \beta\ c\ C_1\ (x - c t) > 0\}$ (line 547). -/
theorem schamelKdVPDE_isGKdVSolOn (α β : ℝ) {c : ℝ} (hc : 0 < c) (C1 : ℝ) :
    IsGKdVSolOn (schamelKdVA α β) (schamelKdVPDE α β c C1)
      {q : ℝ × ℝ | 0 < schamelKdVDenom α β c C1 (q.1 - c * q.2)} := by
  let J : Set ℝ := {t : ℝ | 0 < schamelKdVDenom α β c C1 t}
  have hJ : IsOpen J := isOpen_lt continuous_const (by unfold schamelKdVDenom; fun_prop)
  have h := (isGKdVSolOn_travelingWaveAnsatz_iff hJ (contDiffOn_schamelKdVODE α β c C1)).mpr
    fun z hz ↦ schamelKdVODE_solves_ode hc hz
  rw [show schamelKdVPDE α β c C1 = travelingWaveAnsatz c (schamelKdVODE α β c C1) by
    ext x t; simp [schamelKdVPDE_apply, travelingWaveAnsatz_apply]]
  exact h

/-! ### 3. Subsections 4.5 & 4.2: Gardner ($a(u) = 2\alpha u - \beta u^2$) and
mKdV ($a(u) = u^2$) -/

/-- Gardner nonlinearity $a(u) = 2\alpha u - \beta u^2$. -/
def gardnerA (α β u : ℝ) : ℝ := 2 * α * u - β * u ^ 2

@[simp, grind =]
theorem gardnerA_apply (α β u : ℝ) : gardnerA α β u = 2 * α * u - β * u ^ 2 := by rfl

/-- First primitive $H_1(y) = \frac{c}{2} y^2 - \frac{2\alpha}{3} y^3 + \frac{\beta}{4} y^4$
for the Gardner equation. -/
def gardnerH1 (α β c y : ℝ) : ℝ := (c / 2) * y ^ 2 - (2 * α / 3) * y ^ 3 + (β / 4) * y ^ 4

@[simp, grind =]
theorem gardnerH1_apply (α β c y : ℝ) :
    gardnerH1 α β c y = (c / 2) * y ^ 2 - (2 * α / 3) * y ^ 3 + (β / 4) * y ^ 4 := by rfl

/-- Second primitive $H_2(y) = \frac{c}{2} y - \frac{\alpha}{3} y^2 + \frac{\beta}{12} y^3$
for the Gardner equation. -/
def gardnerH2 (α β c y : ℝ) : ℝ := (c / 2) * y - (α / 3) * y ^ 2 + (β / 12) * y ^ 3

@[simp, grind =]
theorem gardnerH2_apply (α β c y : ℝ) :
    gardnerH2 α β c y = (c / 2) * y - (α / 3) * y ^ 2 + (β / 12) * y ^ 3 := by rfl

/-- Verification of $H_1'(y) = y(c - (2\alpha y - \beta y^2))$ for the Gardner equation. -/
theorem hasDerivAt_gardnerH1 (α β c y : ℝ) :
    HasDerivAt (gardnerH1 α β c) (y * (c - gardnerA α β y)) y := by
  convert (((hasDerivAt_pow 2 y).const_mul (c / 2)).sub
    ((hasDerivAt_pow 3 y).const_mul (2 * α / 3))).add
    ((hasDerivAt_pow 4 y).const_mul (β / 4)) using 1
  · ext t; simp [gardnerH1_apply]
  · rw [gardnerA_apply]; ring

/-- Verification of $H_2'(y) = H_1(y) / y^2$ ($y \neq 0$) for the Gardner equation. -/
theorem hasDerivAt_gardnerH2 (α β c : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (gardnerH2 α β c) (gardnerH1 α β c y / y ^ 2) y := by
  convert (((hasDerivAt_id y).const_mul (c / 2)).sub
    ((hasDerivAt_pow 2 y).const_mul (α / 3))).add
    ((hasDerivAt_pow 3 y).const_mul (β / 12)) using 1
  · ext t; simp [gardnerH2_apply]
  · rw [gardnerH1_apply]; field_simp; ring

/-- Reduced radicand $y(C_2 + 2 H_2(y)) - 2 C_3 =
\frac{1}{36}(6\beta y^4 - 24\alpha y^3 + 36c y^2 + 36 C_2 y - 72 C_3)$ (line 557). -/
theorem gardner_radicand_eq (α β c C2 C3 y : ℝ) :
    y * (C2 + 2 * gardnerH2 α β c y) - 2 * C3 =
      (1 / 36) * (6 * β * y ^ 4 - 24 * α * y ^ 3 + 36 * c * y ^ 2 + 36 * C2 * y - 72 * C3) := by
  simp [gardnerH2_apply]; ring

/-- Denominator $576\alpha^2 + 48 e^{\sqrt{c}(C_1 - z)}\alpha - 864 \beta c +
e^{2\sqrt{c}(C_1 - z)}$ in the Gardner traveling wave (line 565). -/
def gardnerDenom (α β c C1 z : ℝ) : ℝ :=
  576 * α ^ 2 + 48 * Real.exp (Real.sqrt c * (C1 - z)) * α - 864 * β * c +
    Real.exp (2 * Real.sqrt c * (C1 - z))

@[simp, grind =]
theorem gardnerDenom_apply (α β c C1 z : ℝ) :
    gardnerDenom α β c C1 z =
      576 * α ^ 2 + 48 * Real.exp (Real.sqrt c * (C1 - z)) * α - 864 * β * c +
        Real.exp (2 * Real.sqrt c * (C1 - z)) := by rfl

/-- Explicit traveling-wave ODE profile for the Gardner equation ($c > 0$, line 565). -/
def gardnerODE (α β c C1 z : ℝ) : ℝ :=
  (144 * c * Real.exp (Real.sqrt c * (C1 - z))) / gardnerDenom α β c C1 z

@[simp, grind =]
theorem gardnerODE_apply (α β c C1 z : ℝ) :
    gardnerODE α β c C1 z =
      (144 * c * Real.exp (Real.sqrt c * (C1 - z))) / gardnerDenom α β c C1 z := by rfl

/-- Explicit traveling-wave PDE solution for the Gardner equation ($c > 0$, line 565). -/
def gardnerPDE (α β c C1 x t : ℝ) : ℝ := gardnerODE α β c C1 (x - c * t)

@[simp, grind =]
theorem gardnerPDE_apply (α β c C1 x t : ℝ) :
    gardnerPDE α β c C1 x t = gardnerODE α β c C1 (x - c * t) := by rfl

private theorem hasDerivAt_gardnerODE {α β c C1 z : ℝ} (hden : gardnerDenom α β c C1 z ≠ 0) :
    HasDerivAt (gardnerODE α β c C1)
      (gardnerODE α β c C1 z * Real.sqrt c *
        ((Real.exp (Real.sqrt c * (C1 - z)) ^ 2 - (576 * α ^ 2 - 864 * β * c)) /
          gardnerDenom α β c C1 z)) z := by
  set E : ℝ → ℝ := fun t ↦ Real.exp (Real.sqrt c * (C1 - t))
  set K : ℝ := 576 * α ^ 2 - 864 * β * c
  have hE : HasDerivAt E (E z * (-Real.sqrt c)) z := by
    have ha : HasDerivAt (fun t : ℝ ↦ Real.sqrt c * (C1 - t)) (-Real.sqrt c) z := by
      convert ((hasDerivAt_const z C1).sub (hasDerivAt_id z)).const_mul (Real.sqrt c) using 1
      · ext t; simp
      · ring
    exact (Real.hasDerivAt_exp _).comp z ha
  have hD_eq : ∀ t : ℝ, gardnerDenom α β c C1 t = K + 48 * α * E t + E t ^ 2 := by
    intro t; simp only [gardnerDenom_apply, E, K, ← Real.exp_nat_mul]; ring_nf
  have hD_deriv : HasDerivAt (gardnerDenom α β c C1)
      ((0 + 48 * α * (E z * (-Real.sqrt c))) +
        ((2 : ℕ) : ℝ) * E z ^ (2 - 1) * (E z * (-Real.sqrt c))) z := by
    convert ((hasDerivAt_const z K).add (hE.const_mul (48 * α))).add (hE.pow 2) using 1
    ext t; rw [hD_eq t]; simp
  have hq := (hE.const_mul (144 * c)).div hD_deriv hden
  have hval : ((144 * c * (E z * (-Real.sqrt c))) * gardnerDenom α β c C1 z -
      (144 * c * E z) *
        ((0 + 48 * α * (E z * (-Real.sqrt c))) +
          ((2 : ℕ) : ℝ) * E z ^ (2 - 1) * (E z * (-Real.sqrt c)))) /
      gardnerDenom α β c C1 z ^ 2 =
      gardnerODE α β c C1 z * Real.sqrt c *
        ((E z ^ 2 - K) / gardnerDenom α β c C1 z) := by
    simp only [Nat.cast_ofNat]
    rw [gardnerODE_apply]
    have hEz1 : Real.exp (Real.sqrt c * (C1 - z)) = E z := rfl
    rw [hEz1]
    generalize hD_def : gardnerDenom α β c C1 z = D
    have hD_ne : D ≠ 0 := by rw [← hD_def]; exact hden
    have hD_val : D = K + 48 * α * E z + E z ^ 2 := by rw [← hD_def, hD_eq z]
    generalize hEz : E z = ez at hD_val ⊢
    field_simp [hD_ne]; rw [hD_val]; ring
  rw [hval] at hq
  have hfun : ((fun t ↦ 144 * c * E t) / gardnerDenom α β c C1) = gardnerODE α β c C1 :=
    funext fun t ↦ by simp [gardnerODE_apply, E]
  rwa [hfun] at hq

private theorem contDiffOn_gardnerODE (α β c C1 : ℝ) :
    ContDiffOn ℝ 3 (gardnerODE α β c C1) {z : ℝ | gardnerDenom α β c C1 z ≠ 0} := by
  let S : Set ℝ := {z : ℝ | gardnerDenom α β c C1 z ≠ 0}
  have hE1 : ContDiffOn ℝ 3 (fun t : ℝ ↦ Real.exp (Real.sqrt c * (C1 - t))) S :=
    ((Real.contDiff_exp.of_le le_top).comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))).contDiffOn
  have hE2 : ContDiffOn ℝ 3 (fun t : ℝ ↦ Real.exp (2 * Real.sqrt c * (C1 - t))) S :=
    ((Real.contDiff_exp.of_le le_top).comp
      ((contDiff_const.mul contDiff_const).mul (contDiff_const.sub contDiff_id))).contDiffOn
  have hD : ContDiffOn ℝ 3 (gardnerDenom α β c C1) S :=
    (((contDiffOn_const.add ((contDiffOn_const.mul hE1).mul contDiffOn_const)).sub
      contDiffOn_const).add hE2)
  exact (contDiffOn_const.mul hE1).div hD fun _ hz ↦ hz

/-- For $c > 0$, `gardnerODE α β c C1` solves
$-c y' + y''' + (2\alpha y - \beta y^2) y' = 0$ wherever `gardnerDenom α β c C1 z ≠ 0`
(line 565). -/
theorem gardnerODE_solves_ode {α β c C1 z : ℝ} (hc : 0 < c)
    (hden : gardnerDenom α β c C1 z ≠ 0) :
    -c * deriv (gardnerODE α β c C1) z + iteratedDeriv 3 (gardnerODE α β c C1) z +
      gardnerA α β (gardnerODE α β c C1 z) * deriv (gardnerODE α β c C1) z = 0 := by
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  let J : Set ℝ := {t : ℝ | gardnerDenom α β c C1 t ≠ 0}
  have hJ : IsOpen J := isOpen_ne.preimage (by unfold gardnerDenom; fun_prop)
  have hsq : ∀ t ∈ J,
      deriv (gardnerODE α β c C1) t ^ 2 =
        2 * gardnerODE α β c C1 t * gardnerH2 α β c (gardnerODE α β c C1 t) := by
    intro t ht
    rw [(hasDerivAt_gardnerODE ht).deriv, gardnerODE_apply, gardnerH2_apply]
    set E : ℝ := Real.exp (Real.sqrt c * (C1 - t))
    set K : ℝ := 576 * α ^ 2 - 864 * β * c
    have hD : gardnerDenom α β c C1 t = K + 48 * α * E + E ^ 2 := by
      simp only [gardnerDenom_apply, E, K, ← Real.exp_nat_mul]; ring_nf
    change (((144 * c * E) / gardnerDenom α β c C1 t) * Real.sqrt c *
        ((E ^ 2 - K) / gardnerDenom α β c C1 t)) ^ 2 =
      2 * ((144 * c * E) / gardnerDenom α β c C1 t) *
        ((c / 2) * ((144 * c * E) / gardnerDenom α β c C1 t) -
          (α / 3) * ((144 * c * E) / gardnerDenom α β c C1 t) ^ 2 +
          (β / 12) * ((144 * c * E) / gardnerDenom α β c C1 t) ^ 3)
    rw [hD]
    have hD_ne : K + 48 * α * E + E ^ 2 ≠ 0 := by rw [← hD]; exact ht
    field_simp [hD_ne]; rw [Real.sq_sqrt hc.le]; dsimp only [K]; ring
  have hdense := dense_exp_sq_ne hJ hsc (f := deriv (gardnerODE α β c C1)) fun t ht hne ↦ by
    rw [(hasDerivAt_gardnerODE ht).deriv]
    have hy0 : gardnerODE α β c C1 t ≠ 0 := by
      rw [gardnerODE_apply]; exact div_ne_zero (by positivity) ht
    exact mul_ne_zero (mul_ne_zero hy0 hsc) (div_ne_zero (sub_ne_zero.mpr hne) ht)
  have h := ode_of_sq_deriv_eq_two_mul_H2 (a := gardnerA α β) (H1 := gardnerH1 α β c)
    (H2 := gardnerH2 α β c) (y := gardnerODE α β c C1) (Iy := {w : ℝ | w ≠ 0}) hJ
    ((continuous_const.mul continuous_id).sub
      (continuous_const.mul (continuous_pow 2))).continuousOn
    (contDiffOn_gardnerODE α β c C1)
    (fun t ht ↦ by rw [gardnerODE_apply]; exact div_ne_zero (by positivity) ht) (fun _ hw ↦ hw)
    (fun w _ ↦ hasDerivAt_gardnerH1 α β c w) (fun _ hw ↦ hasDerivAt_gardnerH2 α β c hw)
    hsq hdense z hden
  rw [gardnerA_apply] at h; exact h

/-- For $c > 0$, `gardnerPDE α β c C1` is a classical solution to the Gardner PDE on
$\{(x, t) \mid \text{gardnerDenom } \alpha\ \beta\ c\ C_1\ (x - c t) \neq 0\}$ (line 565). -/
theorem gardnerPDE_isGKdVSolOn (α β : ℝ) {c : ℝ} (hc : 0 < c) (C1 : ℝ) :
    IsGKdVSolOn (gardnerA α β) (gardnerPDE α β c C1)
      {q : ℝ × ℝ | gardnerDenom α β c C1 (q.1 - c * q.2) ≠ 0} := by
  let J : Set ℝ := {t : ℝ | gardnerDenom α β c C1 t ≠ 0}
  have hJ : IsOpen J := isOpen_ne.preimage (by unfold gardnerDenom; fun_prop)
  have h := (isGKdVSolOn_travelingWaveAnsatz_iff hJ (contDiffOn_gardnerODE α β c C1)).mpr
    fun z hz ↦ gardnerODE_solves_ode hc hz
  rw [show gardnerPDE α β c C1 = travelingWaveAnsatz c (gardnerODE α β c C1) by
    ext x t; simp [gardnerPDE_apply, travelingWaveAnsatz_apply]]
  exact h

/-- Modified KdV nonlinearity $a(u) = u^2$ (Subsection 4.2, specialization $\alpha = 0, \beta = -1$
of the Gardner equation). -/
def mkdvA (u : ℝ) : ℝ := u ^ 2

@[simp, grind =]
theorem mkdvA_apply (u : ℝ) : mkdvA u = u ^ 2 := by rfl

/-- First primitive $H_1(y) = \frac{c}{2} y^2 - \frac{1}{4} y^4$ for modified KdV. -/
def mkdvH1 (c y : ℝ) : ℝ := (c / 2) * y ^ 2 - (1 / 4) * y ^ 4

@[simp, grind =]
theorem mkdvH1_apply (c y : ℝ) : mkdvH1 c y = (c / 2) * y ^ 2 - (1 / 4) * y ^ 4 := by rfl

/-- Second primitive $H_2(y) = \frac{c}{2} y - \frac{1}{12} y^3$ for modified KdV. -/
def mkdvH2 (c y : ℝ) : ℝ := (c / 2) * y - (1 / 12) * y ^ 3

@[simp, grind =]
theorem mkdvH2_apply (c y : ℝ) : mkdvH2 c y = (c / 2) * y - (1 / 12) * y ^ 3 := by rfl

/-- Verification of $H_1'(y) = y(c - y^2)$ for modified KdV. -/
theorem hasDerivAt_mkdvH1 (c y : ℝ) : HasDerivAt (mkdvH1 c) (y * (c - mkdvA y)) y := by
  convert hasDerivAt_gardnerH1 0 (-1) c y using 1
  · ext t; simp [mkdvH1_apply, gardnerH1_apply]; ring
  · simp [mkdvA_apply, gardnerA_apply]

/-- Verification of $H_2'(y) = H_1(y) / y^2$ ($y \neq 0$) for modified KdV. -/
theorem hasDerivAt_mkdvH2 (c : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (mkdvH2 c) (mkdvH1 c y / y ^ 2) y := by
  convert hasDerivAt_gardnerH2 0 (-1) c hy using 1
  · ext t; simp [mkdvH2_apply, gardnerH2_apply]; ring
  · simp [mkdvH1_apply, gardnerH1_apply]; ring

/-- Reduced radicand $y(C_2 + 2 H_2(y)) - 2 C_3 =
\frac{1}{36}(-6y^4 + 36c y^2 + 36 C_2 y - 72 C_3)$ (line 501). -/
theorem mkdv_radicand_eq (c C2 C3 y : ℝ) :
    y * (C2 + 2 * mkdvH2 c y) - 2 * C3 =
      (1 / 36) * (-6 * y ^ 4 + 36 * c * y ^ 2 + 36 * C2 * y - 72 * C3) := by
  simp [mkdvH2_apply]; ring

/-- Explicit exponential traveling-wave ODE profile for modified KdV ($c > 0$, line 512). -/
def mkdvExpODE (c C1 z : ℝ) : ℝ :=
  (144 * c * Real.exp (Real.sqrt c * (C1 - z))) /
    (Real.exp (2 * Real.sqrt c * (C1 - z)) + 864 * c)

@[simp, grind =]
theorem mkdvExpODE_apply (c C1 z : ℝ) :
    mkdvExpODE c C1 z =
      (144 * c * Real.exp (Real.sqrt c * (C1 - z))) /
        (Real.exp (2 * Real.sqrt c * (C1 - z)) + 864 * c) := by rfl

/-- Explicit exponential traveling-wave PDE solution for modified KdV ($c > 0$, line 512). -/
def mkdvExpPDE (c C1 x t : ℝ) : ℝ :=
  (144 * c * Real.exp (Real.sqrt c * (C1 - x + c * t))) /
    (Real.exp (2 * Real.sqrt c * (C1 - x + c * t)) + 864 * c)

@[simp, grind =]
theorem mkdvExpPDE_apply (c C1 x t : ℝ) :
    mkdvExpPDE c C1 x t =
      (144 * c * Real.exp (Real.sqrt c * (C1 - x + c * t))) /
        (Real.exp (2 * Real.sqrt c * (C1 - x + c * t)) + 864 * c) := by rfl

private theorem mkdvExpODE_eq_gardnerODE (c C1 : ℝ) :
    mkdvExpODE c C1 = gardnerODE 0 (-1) c C1 := by
  ext z; simp only [mkdvExpODE_apply, gardnerODE_apply, gardnerDenom_apply]; ring_nf

private theorem mkdvExpPDE_eq_gardnerPDE (c C1 : ℝ) :
    mkdvExpPDE c C1 = gardnerPDE 0 (-1) c C1 := by
  ext x t
  simp only [mkdvExpPDE_apply, gardnerPDE_apply, gardnerODE_apply, gardnerDenom_apply]; ring_nf

/-- For $c > 0$, `mkdvExpODE c C1` solves $-c y' + y''' + y^2 y' = 0$ on $\mathbb{R}$. -/
theorem mkdvExpODE_solves_ode {c : ℝ} (hc : 0 < c) (C1 z : ℝ) :
    -c * deriv (mkdvExpODE c C1) z + iteratedDeriv 3 (mkdvExpODE c C1) z +
      mkdvA (mkdvExpODE c C1 z) * deriv (mkdvExpODE c C1) z = 0 := by
  have hden : gardnerDenom 0 (-1) c C1 z ≠ 0 := by
    simp only [gardnerDenom_apply]; ring_nf; positivity
  have h := gardnerODE_solves_ode hc hden
  rw [← mkdvExpODE_eq_gardnerODE] at h
  simpa [mkdvA_apply, gardnerA_apply] using h

/-- For $c > 0$, `mkdvExpPDE c C1` is a global classical solution to the modified KdV PDE on
$\mathbb{R}^2$ (line 512). -/
theorem mkdvExpPDE_isGKdVSolOn {c : ℝ} (hc : 0 < c) (C1 : ℝ) :
    IsGKdVSolOn mkdvA (mkdvExpPDE c C1) Set.univ := by
  have h := gardnerPDE_isGKdVSolOn 0 (-1) hc C1
  have hdom : {q : ℝ × ℝ | gardnerDenom 0 (-1) c C1 (q.1 - c * q.2) ≠ 0} = Set.univ := by
    ext q; simp only [gardnerDenom_apply, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    ring_nf; positivity
  rw [hdom, ← mkdvExpPDE_eq_gardnerPDE,
    show gardnerA 0 (-1) = mkdvA by ext u; simp [gardnerA_apply, mkdvA_apply]] at h
  exact h

attribute [nolint defsWithUnderscore] powerGKdVA powerGKdVH1 powerGKdVH2 powerGKdVPosODE
  powerGKdVPosPDE powerGKdVNegODE powerGKdVNegPDE schamelKdVA schamelKdVH1 schamelKdVH2
  schamelKdVDenom schamelKdVODE schamelKdVPDE gardnerA gardnerH1 gardnerH2 gardnerDenom
  gardnerODE gardnerPDE mkdvA mkdvH1 mkdvH2 mkdvExpODE mkdvExpPDE

end Papers.arxiv_2507_07112
