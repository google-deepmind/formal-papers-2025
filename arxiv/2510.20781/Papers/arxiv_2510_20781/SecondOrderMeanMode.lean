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

public import Papers.arxiv_2510_20781.FirstOrderWKBJ
public import Papers.arxiv_2510_20781.LaplaceFamilies
public import Papers.arxiv_2510_20781.LinearStability

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order Harmonic Decomposition and Mean-Mode Solution

This module formalizes under standard Lean axioms the second-order spatial harmonic mode
decomposition, homogeneous-mode superposition invariance, exact Gaussian mean-mode solution
$\eta_{20}(u) = r(u) K_\varepsilon(u)$, zero-mass integration constant $\bar{r}$ and its
exponentially small and $\mathcal{O}(\varepsilon^{-1})$ asymptotics, and the Jet-Laplace derivation
of the second-order mean autoinducer amplitude $c_{20}$ from Ridgway, Dalwadi, Pearce, and Chapman
(`arXiv:2510.20781v1`).

## Main declarations

- `Papers.arxiv_2510_20781.secondOrderDensityMode`,
  `Papers.arxiv_2510_20781.secondOrderSignalMode`,
  `Papers.arxiv_2510_20781.linOpDensity_secondOrderMode_sub_rhs`,
  `Papers.arxiv_2510_20781.linOpSignal_secondOrderMode`,
  `Papers.arxiv_2510_20781.secondOrderMode_eq_zero_iff`,
  `Papers.arxiv_2510_20781.linOp_secondOrderMode_add_homogeneous`
- `Papers.arxiv_2510_20781.antiderivFrom`, `Papers.arxiv_2510_20781.eta20Amp`,
  `Papers.arxiv_2510_20781.wkbjEta20`, `Papers.arxiv_2510_20781.wkbjEta20_stateFlux`,
  `Papers.arxiv_2510_20781.wkbjEta20_solves_ode`,
  `Papers.arxiv_2510_20781.tendsto_wkbjEta20_stateFlux_atTop`,
  `Papers.arxiv_2510_20781.isExpSmall_wkbjEta20_stateFlux_zero`
- `Papers.arxiv_2510_20781.exactRBar`,
  `Papers.arxiv_2510_20781.integral_wkbjEta20_exactRBar_eq_zero`,
  `Papers.arxiv_2510_20781.integral_secondOrderDensityMode_exactRBar_eq_zero`,
  `Papers.arxiv_2510_20781.isExpSmall_exactRBar_sub_family`,
  `Papers.arxiv_2510_20781.isExpSmall_exactRBar_sub`,
  `Papers.arxiv_2510_20781.exactRBar_mul_eps_family_isBigO`,
  `Papers.arxiv_2510_20781.exactRBar_mul_eps_isBigO`
- `Papers.arxiv_2510_20781.c20Lead`, `Papers.arxiv_2510_20781.c20Lead_denom_pos`,
  `Papers.arxiv_2510_20781.c20Lead_golden_eq`, `Papers.arxiv_2510_20781.c20_laplace_family_isBigO`,
  `Papers.arxiv_2510_20781.c20_laplace_isBigO`

## Source correspondence

- Section 4.2 (`main.tex`, lines 447–501):
  Eq. (4.29), and Eq. (4.33).

## Formalization Notes

None.
-/

public section

noncomputable section

open Real Set MeasureTheory Filter Asymptotics
open scoped Topology Nat

namespace Papers.arxiv_2510_20781

/-! ### Part 1: Second-Order Fourier Mode Ansatz and Harmonic Decomposition -/

/-- Second-order cell-density Fourier mode ansatz
$\eta_2(x, u) = A^2 (\eta_{20}(u) + \eta_{22}(u) \cos(2 k x))$. -/
def secondOrderDensityMode (A : ℝ) (η20 η22 : ℝ → ℝ) (k x u : ℝ) : ℝ :=
  A ^ 2 * (η20 u + η22 u * Real.cos (2 * k * x))

/-- Defining formula for `secondOrderDensityMode`. -/
theorem secondOrderDensityMode_def (A : ℝ) (η20 η22 : ℝ → ℝ) (k x u : ℝ) :
    secondOrderDensityMode A η20 η22 k x u = A ^ 2 * (η20 u + η22 u * Real.cos (2 * k * x)) := by
  rfl

/-- Simp evaluation lemma for `secondOrderDensityMode`. -/
@[simp, grind =]
theorem secondOrderDensityMode_apply (A : ℝ) (η20 η22 : ℝ → ℝ) (k x u : ℝ) :
    secondOrderDensityMode A η20 η22 k x u = A ^ 2 * (η20 u + η22 u * Real.cos (2 * k * x)) := by
  rfl

/-- Second-order autoinducer Fourier mode ansatz $c_2(x) = A^2 (c_{20} + c_{22} \cos(2 k x))$. -/
def secondOrderSignalMode (A c20 c22 k x : ℝ) : ℝ :=
  A ^ 2 * (c20 + c22 * Real.cos (2 * k * x))

/-- Defining formula for `secondOrderSignalMode`. -/
theorem secondOrderSignalMode_def (A c20 c22 k x : ℝ) :
    secondOrderSignalMode A c20 c22 k x = A ^ 2 * (c20 + c22 * Real.cos (2 * k * x)) := by rfl

/-- Simp evaluation lemma for `secondOrderSignalMode`. -/
@[simp, grind =]
theorem secondOrderSignalMode_apply (A c20 c22 k x : ℝ) :
    secondOrderSignalMode A c20 c22 k x = A ^ 2 * (c20 + c22 * Real.cos (2 * k * x)) := by rfl

private lemma iteratedDeriv_two_const_add_cos (a b k x : ℝ) :
    iteratedDeriv 2 (fun x' ↦ a + b * Real.cos ((2 * k) * x')) x =
      -4 * b * k ^ 2 * Real.cos (2 * k * x) := by
  rw [iteratedDeriv_fun_add contDiffAt_const (by fun_prop),
    show iteratedDeriv 2 (fun _ : ℝ ↦ a) x = 0 by simp [iteratedDeriv_succ],
    iteratedDeriv_const_mul_field b (fun x' ↦ Real.cos ((2 * k) * x')),
    iteratedDeriv_two_cos_mul (2 * k) x]; ring

/-- Harmonic decomposition of the $\mathcal{O}(\delta^2)$ cell-density residual into its mean
($\cos 0$) and second-harmonic ($\cos(2 k x)$) components. -/
theorem linOpDensity_secondOrderMode_sub_rhs (D0 : ℝ → ℝ) (ε lam uStar gp gpp A k c20 c22 : ℝ)
    (nStar η η20 η22 : ℝ → ℝ) (x u : ℝ)
    (hη20 : ContDiffAt ℝ 2 η20 u) (hη22 : ContDiffAt ℝ 2 η22 u) :
    linOpDensity D0 ε lam uStar gp nStar
        (secondOrderDensityMode A η20 η22 k) (secondOrderSignalMode A c20 c22 k) x u -
      secondOrderDensityRHS gp gpp nStar
        (fun x' u' ↦ A * η u' * Real.cos (k * x')) (fun x' ↦ A * Real.cos (k * x')) x u =
      A ^ 2 *
        ((ε * iteratedDeriv 2 η20 u + deriv (fun u' ↦ lam * (u' - uStar) * η20 u') u -
            c20 * gp * deriv nStar u - (1 / 2) * ((gpp / 2) * deriv nStar u + gp * deriv η u)) +
          Real.cos (2 * k * x) *
            (ε * iteratedDeriv 2 η22 u + deriv (fun u' ↦ lam * (u' - uStar) * η22 u') u -
              c22 * gp * deriv nStar u - 4 * D0 u * k ^ 2 * η22 u -
              (1 / 2) * ((gpp / 2) * deriv nStar u + gp * deriv η u))) := by
  have hx : iteratedDeriv 2 (fun x' ↦ secondOrderDensityMode A η20 η22 k x' u) x =
      -4 * A ^ 2 * k ^ 2 * η22 u * Real.cos (2 * k * x) := by
    rw [show (fun x' ↦ secondOrderDensityMode A η20 η22 k x' u) =
      fun x' ↦ A ^ 2 * η20 u + (A ^ 2 * η22 u) * Real.cos ((2 * k) * x') by
        ext x'; rw [secondOrderDensityMode_def]; ring, iteratedDeriv_two_const_add_cos]; ring
  have hu2 : iteratedDeriv 2 (fun u' ↦ secondOrderDensityMode A η20 η22 k x u') u =
      A ^ 2 * iteratedDeriv 2 η20 u + (A ^ 2 * Real.cos (2 * k * x)) * iteratedDeriv 2 η22 u := by
    rw [show (fun u' ↦ secondOrderDensityMode A η20 η22 k x u') =
      fun u' ↦ A ^ 2 * η20 u' + (A ^ 2 * Real.cos (2 * k * x)) * η22 u' by
        ext u'; rw [secondOrderDensityMode_def]; ring,
      iteratedDeriv_fun_add (contDiffAt_const.mul hη20) (contDiffAt_const.mul hη22),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have hd20 : DifferentiableAt ℝ (fun u' ↦ lam * (u' - uStar) * η20 u') u :=
    ((differentiableAt_id.sub_const uStar).const_mul lam).mul (hη20.differentiableAt (by norm_num))
  have hd22 : DifferentiableAt ℝ (fun u' ↦ lam * (u' - uStar) * η22 u') u :=
    ((differentiableAt_id.sub_const uStar).const_mul lam).mul (hη22.differentiableAt (by norm_num))
  have hu1 : deriv (fun u' ↦ lam * (u' - uStar) * secondOrderDensityMode A η20 η22 k x u') u =
      A ^ 2 * deriv (fun u' ↦ lam * (u' - uStar) * η20 u') u +
        (A ^ 2 * Real.cos (2 * k * x)) * deriv (fun u' ↦ lam * (u' - uStar) * η22 u') u := by
    rw [show (fun u' ↦ lam * (u' - uStar) * secondOrderDensityMode A η20 η22 k x u') =
      fun u' ↦ A ^ 2 * (lam * (u' - uStar) * η20 u') +
        (A ^ 2 * Real.cos (2 * k * x)) * (lam * (u' - uStar) * η22 u') by
        ext u'; rw [secondOrderDensityMode_def]; ring]
    exact ((hd20.hasDerivAt.const_mul _).fun_add (hd22.hasDerivAt.const_mul _)).deriv
  have hrhs : deriv (fun u' ↦ A * η u' * Real.cos (k * x)) u =
      (A * Real.cos (k * x)) * deriv η u := by
    rw [show (fun u' ↦ A * η u' * Real.cos (k * x)) =
      fun u' ↦ (A * Real.cos (k * x)) * η u' by ext u'; ring, deriv_const_mul_field]
  have hcos : Real.cos (2 * k * x) = 2 * Real.cos (k * x) ^ 2 - 1 := by
    rw [show 2 * k * x = 2 * (k * x) by ring, Real.cos_two_mul]
  rw [linOpDensity_def, secondOrderSignalMode_def, secondOrderDensityRHS_def, hx, hu2, hu1, hrhs,
    hcos]; ring

/-- Harmonic decomposition of `linOpSignal` evaluated on the second-order Fourier mode ansatz. -/
theorem linOpSignal_secondOrderMode (Dc beta alpha0 A c20 c22 k : ℝ) (η20 η22 : ℝ → ℝ) (x : ℝ)
    (h20 : IntegrableOn (fun u ↦ u * η20 u) (Ioi (0 : ℝ)))
    (h22 : IntegrableOn (fun u ↦ u * η22 u) (Ioi (0 : ℝ))) :
    linOpSignal Dc beta alpha0
        (secondOrderDensityMode A η20 η22 k) (secondOrderSignalMode A c20 c22 k) x =
      -A ^ 2 * ((beta * c20 - alpha0 * ∫ u in Ioi (0 : ℝ), u * η20 u) +
        Real.cos (2 * k * x) *
          ((4 * Dc * k ^ 2 + beta) * c22 - alpha0 * ∫ u in Ioi (0 : ℝ), u * η22 u)) := by
  have hx : iteratedDeriv 2 (secondOrderSignalMode A c20 c22 k) x =
      -4 * A ^ 2 * k ^ 2 * c22 * Real.cos (2 * k * x) := by
    rw [show secondOrderSignalMode A c20 c22 k =
      fun x' ↦ A ^ 2 * c20 + (A ^ 2 * c22) * Real.cos ((2 * k) * x') by
        ext x'; rw [secondOrderSignalMode_def]; ring, iteratedDeriv_two_const_add_cos]; ring
  have hint : (∫ u in Ioi (0 : ℝ), u * secondOrderDensityMode A η20 η22 k x u) =
      A ^ 2 * (∫ u in Ioi (0 : ℝ), u * η20 u) +
        (A ^ 2 * Real.cos (2 * k * x)) * ∫ u in Ioi (0 : ℝ), u * η22 u := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ show
        u * secondOrderDensityMode A η20 η22 k x u =
          A ^ 2 * (u * η20 u) + (A ^ 2 * Real.cos (2 * k * x)) * (u * η22 u) by
        rw [secondOrderDensityMode_def]; ring,
      integral_add (h20.const_mul _) (h22.const_mul _), integral_const_mul, integral_const_mul]
  rw [linOpSignal_def, hx, secondOrderSignalMode_def, hint]; ring

private lemma add_cos_two_neumannWavenumber_eq_zero_iff {L P Q : ℝ} {n : ℕ}
    (hL : 0 < L) (hn : n ≠ 0) :
    (∀ x ∈ Icc (0 : ℝ) L, P + Real.cos (2 * neumannWavenumber L n * x) * Q = 0) ↔
      P = 0 ∧ Q = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hP, hQ⟩ x _ ↦ by rw [hP, hQ]; ring⟩
  have h0 : P + Q = 0 := by simpa using h 0 ⟨le_rfl, hL.le⟩
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h1 := h (L / (2 * (n : ℝ))) ⟨by positivity, div_le_self hL.le (by linarith)⟩
  rw [show 2 * neumannWavenumber L n * (L / (2 * (n : ℝ))) = Real.pi by
    rw [neumannWavenumber_def]; field_simp [hL.ne', (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)],
    Real.cos_pi] at h1
  exact ⟨by linarith, by linarith⟩

/-- Exact equivalence between the $\mathcal{O}(\delta^2)$ spatial PDE system on $[0, L]$ for a
nonzero amplitude $A \neq 0$ and mode $k = k_n$ ($n \neq 0$) and the decoupled $(\eta_{20}, c_{20})$
and $(\eta_{22}, c_{22})$ state-space boundary-value systems. -/
theorem secondOrderMode_eq_zero_iff (D0 : ℝ → ℝ) (ε lam uStar gp gpp Dc beta alpha0 : ℝ)
    {A L k : ℝ} {n : ℕ} (c20 c22 : ℝ) (nStar η η20 η22 : ℝ → ℝ)
    (hA : A ≠ 0) (hL : 0 < L) (hn : n ≠ 0) (hk : k = neumannWavenumber L n)
    (hη20_cd : ∀ u > 0, ContDiffAt ℝ 2 η20 u) (hη22_cd : ∀ u > 0, ContDiffAt ℝ 2 η22 u)
    (hη20_int : IntegrableOn (fun u ↦ u * η20 u) (Ioi (0 : ℝ)))
    (hη22_int : IntegrableOn (fun u ↦ u * η22 u) (Ioi (0 : ℝ))) :
    ((∀ x ∈ Icc (0 : ℝ) L, ∀ u > 0,
        linOpDensity D0 ε lam uStar gp nStar
          (secondOrderDensityMode A η20 η22 k) (secondOrderSignalMode A c20 c22 k) x u =
        secondOrderDensityRHS gp gpp nStar
          (fun x' u' ↦ A * η u' * Real.cos (k * x')) (fun x' ↦ A * Real.cos (k * x')) x u) ∧
      (∀ x ∈ Icc (0 : ℝ) L,
        linOpSignal Dc beta alpha0
          (secondOrderDensityMode A η20 η22 k) (secondOrderSignalMode A c20 c22 k) x = 0)) ↔
      (((∀ u > 0, ε * iteratedDeriv 2 η20 u + deriv (fun u' ↦ lam * (u' - uStar) * η20 u') u -
            c20 * gp * deriv nStar u = (1 / 2) * ((gpp / 2) * deriv nStar u + gp * deriv η u)) ∧
        beta * c20 - alpha0 * ∫ u in Ioi (0 : ℝ), u * η20 u = 0) ∧
      ((∀ u > 0, ε * iteratedDeriv 2 η22 u + deriv (fun u' ↦ lam * (u' - uStar) * η22 u') u -
            c22 * gp * deriv nStar u - 4 * D0 u * k ^ 2 * η22 u =
          (1 / 2) * ((gpp / 2) * deriv nStar u + gp * deriv η u)) ∧
        (4 * Dc * k ^ 2 + beta) * c22 - alpha0 * ∫ u in Ioi (0 : ℝ), u * η22 u = 0)) := by
  subst hk
  have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 hA
  have hnegA2 : -A ^ 2 ≠ 0 := neg_ne_zero.mpr hA2
  refine ⟨fun ⟨hd, hs⟩ ↦ ?_, fun ⟨⟨h20, hc20⟩, ⟨h22, hc22⟩⟩ ↦ ⟨fun x _ u hu ↦ ?_, fun x _ ↦ ?_⟩⟩
  · have hsig := (add_cos_two_neumannWavenumber_eq_zero_iff hL hn).mp fun x hx ↦ by
      have h := hs x hx
      rw [linOpSignal_secondOrderMode Dc beta alpha0 A c20 c22 _ η20 η22 x hη20_int hη22_int,
        mul_eq_zero, or_iff_right hnegA2] at h; exact h
    have hdens : ∀ (u : ℝ), u > 0 →
        (ε * iteratedDeriv 2 η20 u + deriv (fun u' ↦ lam * (u' - uStar) * η20 u') u -
          c20 * gp * deriv nStar u = (1 / 2) * ((gpp / 2) * deriv nStar u + gp * deriv η u)) ∧
        (ε * iteratedDeriv 2 η22 u + deriv (fun u' ↦ lam * (u' - uStar) * η22 u') u -
          c22 * gp * deriv nStar u - 4 * D0 u * neumannWavenumber L n ^ 2 * η22 u =
          (1 / 2) * ((gpp / 2) * deriv nStar u + gp * deriv η u)) := fun u hu ↦ by
      have h := (add_cos_two_neumannWavenumber_eq_zero_iff hL hn).mp fun x hx ↦ by
        have hxu := sub_eq_zero.mpr (hd x hx u hu)
        rw [linOpDensity_secondOrderMode_sub_rhs D0 ε lam uStar gp gpp A _ c20 c22 nStar η η20 η22
          x u (hη20_cd u hu) (hη22_cd u hu), mul_eq_zero, or_iff_right hA2] at hxu; exact hxu
      exact ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩
    exact ⟨⟨fun u hu ↦ (hdens u hu).1, hsig.1⟩, ⟨fun u hu ↦ (hdens u hu).2, hsig.2⟩⟩
  · refine sub_eq_zero.mp ?_
    rw [linOpDensity_secondOrderMode_sub_rhs D0 ε lam uStar gp gpp A _ c20 c22 nStar η η20 η22 x u
      (hη20_cd u hu) (hη22_cd u hu), sub_eq_zero.mpr (h20 u hu), sub_eq_zero.mpr (h22 u hu)]; ring
  · rw [linOpSignal_secondOrderMode Dc beta alpha0 A c20 c22 _ η20 η22 x hη20_int hη22_int,
      hc20, hc22]; ring

/-- Superposition invariance at $\mathcal{O}(\delta^2)$: adding a homogeneous $\mathcal{O}(\delta)$
solution $B \cos(k x) (\eta(u), 1)$ preserves satisfaction of the inhomogeneous
$\mathcal{O}(\delta^2)$ equations $\mathcal{L}(\eta_2, c_2) = (\mathrm{RHS}_2, 0)$. -/
theorem linOp_secondOrderMode_add_homogeneous (D0 : ℝ → ℝ)
    (ε lam uStar gp gpp Dc beta alpha0 A B k c20 c22 : ℝ) (nStar η η20 η22 : ℝ → ℝ) (x u : ℝ)
    (hη20_cd : ContDiffAt ℝ 2 η20 u) (hη22_cd : ContDiffAt ℝ 2 η22 u)
    (hη_cd : ContDiffAt ℝ 2 η u)
    (hη20_int : IntegrableOn (fun u' ↦ u' * η20 u') (Ioi (0 : ℝ)))
    (hη22_int : IntegrableOn (fun u' ↦ u' * η22 u') (Ioi (0 : ℝ)))
    (hη_int : IntegrableOn (fun u' ↦ u' * η u') (Ioi (0 : ℝ)))
    (hη_ode : ε * iteratedDeriv 2 η u + deriv (fun u' ↦ lam * (u' - uStar) * η u') u -
      D0 u * k ^ 2 * η u = gp * deriv nStar u)
    (hη_alg : Dc * k ^ 2 + beta - alpha0 * ∫ u' in Ioi (0 : ℝ), u' * η u' = 0) :
    (linOpDensity D0 ε lam uStar gp nStar
        (fun x' u' ↦ secondOrderDensityMode A η20 η22 k x' u' + B * η u' * Real.cos (k * x'))
        (fun x' ↦ secondOrderSignalMode A c20 c22 k x' + B * Real.cos (k * x')) x u =
      secondOrderDensityRHS gp gpp nStar
        (fun x' u' ↦ A * η u' * Real.cos (k * x')) (fun x' ↦ A * Real.cos (k * x')) x u ∧
      linOpSignal Dc beta alpha0
        (fun x' u' ↦ secondOrderDensityMode A η20 η22 k x' u' + B * η u' * Real.cos (k * x'))
        (fun x' ↦ secondOrderSignalMode A c20 c22 k x' + B * Real.cos (k * x')) x = 0) ↔
    (linOpDensity D0 ε lam uStar gp nStar
        (secondOrderDensityMode A η20 η22 k) (secondOrderSignalMode A c20 c22 k) x u =
      secondOrderDensityRHS gp gpp nStar
        (fun x' u' ↦ A * η u' * Real.cos (k * x')) (fun x' ↦ A * Real.cos (k * x')) x u ∧
      linOpSignal Dc beta alpha0
        (secondOrderDensityMode A η20 η22 k) (secondOrderSignalMode A c20 c22 k) x = 0) := by
  have hx1 : ContDiffAt ℝ 2 (fun x' ↦ secondOrderDensityMode A η20 η22 k x' u) x := by
    rw [show (fun x' ↦ secondOrderDensityMode A η20 η22 k x' u) =
      fun x' ↦ A ^ 2 * (η20 u + η22 u * Real.cos (2 * k * x')) by
        ext x'; rw [secondOrderDensityMode_def]]; fun_prop
  have hu1 : ContDiffAt ℝ 2 (fun u' ↦ secondOrderDensityMode A η20 η22 k x u') u := by
    rw [show (fun u' ↦ secondOrderDensityMode A η20 η22 k x u') =
      fun u' ↦ A ^ 2 * (η20 u' + η22 u' * Real.cos (2 * k * x)) by
        ext u'; rw [secondOrderDensityMode_def]]
    exact contDiffAt_const.mul (hη20_cd.add (hη22_cd.mul contDiffAt_const))
  have hu2 : ContDiffAt ℝ 2 (fun u' ↦ B * η u' * Real.cos (k * x)) u :=
    (contDiffAt_const.mul hη_cd).mul contDiffAt_const
  have hc1 : ContDiffAt ℝ 2 (secondOrderSignalMode A c20 c22 k) x := by
    rw [show secondOrderSignalMode A c20 c22 k =
      fun x' ↦ A ^ 2 * (c20 + c22 * Real.cos (2 * k * x')) by
        ext x'; rw [secondOrderSignalMode_def]]; fun_prop
  have hd : linOpDensity D0 ε lam uStar gp nStar
      (fun x' u' ↦ secondOrderDensityMode A η20 η22 k x' u' + B * η u' * Real.cos (k * x'))
      (fun x' ↦ secondOrderSignalMode A c20 c22 k x' + B * Real.cos (k * x')) x u =
      linOpDensity D0 ε lam uStar gp nStar
        (secondOrderDensityMode A η20 η22 k) (secondOrderSignalMode A c20 c22 k) x u := by
    have hd1 := ((differentiableAt_id.sub_const uStar).const_mul lam).mul
      (hu1.differentiableAt (by norm_num))
    have hd2 := ((differentiableAt_id.sub_const uStar).const_mul lam).mul
      (hu2.differentiableAt (by norm_num))
    have hd_add : deriv (fun u' ↦ lam * (u' - uStar) *
        (secondOrderDensityMode A η20 η22 k x u' + B * η u' * Real.cos (k * x))) u =
        deriv (fun u' ↦ lam * (u' - uStar) * secondOrderDensityMode A η20 η22 k x u') u +
          deriv (fun u' ↦ lam * (u' - uStar) * (B * η u' * Real.cos (k * x))) u := by
      rw [show (fun u' ↦ lam * (u' - uStar) *
          (secondOrderDensityMode A η20 η22 k x u' + B * η u' * Real.cos (k * x))) =
        fun u' ↦ lam * (u' - uStar) * secondOrderDensityMode A η20 η22 k x u' +
          lam * (u' - uStar) * (B * η u' * Real.cos (k * x)) by ext u'; ring]
      exact (hd1.hasDerivAt.fun_add hd2.hasDerivAt).deriv
    have h0 := linOpDensity_separable D0 ε lam uStar gp B k nStar η x u
    rw [sub_eq_zero.mpr hη_ode, mul_zero, linOpDensity_def] at h0
    rw [linOpDensity_def, linOpDensity_def, iteratedDeriv_fun_add hx1 (by fun_prop),
      iteratedDeriv_fun_add hu1 hu2, hd_add]; linarith
  have hs : linOpSignal Dc beta alpha0
      (fun x' u' ↦ secondOrderDensityMode A η20 η22 k x' u' + B * η u' * Real.cos (k * x'))
      (fun x' ↦ secondOrderSignalMode A c20 c22 k x' + B * Real.cos (k * x')) x =
      linOpSignal Dc beta alpha0
        (secondOrderDensityMode A η20 η22 k) (secondOrderSignalMode A c20 c22 k) x := by
    have hint_mode : IntegrableOn (fun u' ↦ u' * secondOrderDensityMode A η20 η22 k x u')
        (Ioi (0 : ℝ)) := IntegrableOn.congr_fun ((hη20_int.const_mul (A ^ 2)).add
      (hη22_int.const_mul (A ^ 2 * Real.cos (2 * k * x))))
      (fun u' _ ↦ by dsimp only [Pi.add_apply]; rw [secondOrderDensityMode_def]; ring)
      measurableSet_Ioi
    have hint_hom : IntegrableOn (fun u' ↦ u' * (B * η u' * Real.cos (k * x))) (Ioi (0 : ℝ)) :=
      IntegrableOn.congr_fun (hη_int.const_mul (B * Real.cos (k * x)))
        (fun _ _ ↦ by ring) measurableSet_Ioi
    have hi_add : (∫ u' in Ioi (0 : ℝ),
        u' * (secondOrderDensityMode A η20 η22 k x u' + B * η u' * Real.cos (k * x))) =
        (∫ u' in Ioi (0 : ℝ), u' * secondOrderDensityMode A η20 η22 k x u') +
          ∫ u' in Ioi (0 : ℝ), u' * (B * η u' * Real.cos (k * x)) := by
      simp_rw [mul_add]; exact integral_add hint_mode hint_hom
    have h0 := linOpSignal_separable Dc beta alpha0 B k η x
    rw [hη_alg, mul_zero, linOpSignal_def] at h0
    rw [linOpSignal_def, linOpSignal_def, iteratedDeriv_fun_add hc1 (by fun_prop), hi_add]; linarith
  rw [hd, hs]

/-! ### Part 2: Centred Antiderivative $Q(u)$ and Exact Mean-Mode Solution -/

/-- Centred antiderivative $Q(u) = \int_{u^*}^u q(v)\,\mathrm{d}v$ anchored at $u = u^*$. -/
def antiderivFrom (uStar : ℝ) (q : ℝ → ℝ) (u : ℝ) : ℝ := ∫ v in uStar..u, q v

/-- Defining formula for `antiderivFrom`. -/
theorem antiderivFrom_def (uStar : ℝ) (q : ℝ → ℝ) (u : ℝ) :
    antiderivFrom uStar q u = ∫ v in uStar..u, q v := by rfl

/-- Simp evaluation lemma for `antiderivFrom`. -/
@[simp, grind =]
theorem antiderivFrom_apply (uStar : ℝ) (q : ℝ → ℝ) (u : ℝ) :
    antiderivFrom uStar q u = ∫ v in uStar..u, q v := by rfl

/-- Exact vanishing of `antiderivFrom` at the anchor point $u = u^*$. -/
theorem antiderivFrom_self (uStar : ℝ) (q : ℝ → ℝ) : antiderivFrom uStar q uStar = 0 := by
  rw [antiderivFrom_def, intervalIntegral.integral_same]

/-- Fundamental theorem of calculus for `antiderivFrom` when $q$ is continuous. -/
theorem hasDerivAt_antiderivFrom (uStar : ℝ) {q : ℝ → ℝ} (hq : Continuous q) (u : ℝ) :
    HasDerivAt (antiderivFrom uStar q) (q u) u := by
  rw [show antiderivFrom uStar q = fun v ↦ ∫ x in uStar..v, q x by ext v; rw [antiderivFrom_def]]
  exact intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable uStar u)
    (hq.stronglyMeasurableAtFilter volume (𝓝 u)) hq.continuousAt

/-- Derivative of `antiderivFrom` for continuous $q$. -/
theorem deriv_antiderivFrom (uStar : ℝ) {q : ℝ → ℝ} (hq : Continuous q) (u : ℝ) :
    deriv (antiderivFrom uStar q) u = q u := (hasDerivAt_antiderivFrom uStar hq u).deriv

/-- Continuity of `antiderivFrom` for continuous $q$. -/
theorem continuous_antiderivFrom (uStar : ℝ) {q : ℝ → ℝ} (hq : Continuous q) :
    Continuous (antiderivFrom uStar q) :=
  Differentiable.continuous fun u ↦ (hasDerivAt_antiderivFrom uStar hq u).differentiableAt

/-- Smoothness boost: if $q$ is continuous and $C^n$ at $u$, `antiderivFrom uStar q` is
$C^{n+1}$ at $u$. -/
theorem contDiffAt_antiderivFrom (uStar : ℝ) {q : ℝ → ℝ} {u : ℝ} {n : ℕ}
    (hq_cont : Continuous q) (hq_cd : ContDiffAt ℝ n q u) :
    ContDiffAt ℝ ((n + 1 : ℕ)) (antiderivFrom uStar q) u := by
  rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
  exact ⟨fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (q x),
    ⟨univ, Filter.univ_mem, fun x _ ↦ (hasDerivAt_antiderivFrom uStar hq_cont x).hasFDerivAt⟩,
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt.comp u hq_cd⟩

/-- Higher derivatives of `antiderivFrom` for continuous $q$. -/
theorem iteratedDeriv_succ_antiderivFrom (uStar : ℝ) {q : ℝ → ℝ} (hq : Continuous q)
    (m : ℕ) (u : ℝ) :
    iteratedDeriv (m + 1) (antiderivFrom uStar q) u = iteratedDeriv m q u := by
  rw [iteratedDeriv_succ', funext (deriv_antiderivFrom uStar hq)]

/-- Additivity of `antiderivFrom` for continuous integrands. -/
theorem antiderivFrom_add (uStar : ℝ) {q₁ q₂ : ℝ → ℝ}
    (hq₁ : Continuous q₁) (hq₂ : Continuous q₂) (u : ℝ) :
    antiderivFrom uStar (fun v ↦ q₁ v + q₂ v) u =
      antiderivFrom uStar q₁ u + antiderivFrom uStar q₂ u := by
  rw [antiderivFrom_def, antiderivFrom_def, antiderivFrom_def]
  exact intervalIntegral.integral_add (hq₁.intervalIntegrable uStar u)
    (hq₂.intervalIntegrable uStar u)

/-- Scalar-multiplication linearity of `antiderivFrom`. -/
theorem antiderivFrom_const_mul (uStar c : ℝ) (q : ℝ → ℝ) (u : ℝ) :
    antiderivFrom uStar (fun v ↦ c * q v) u = c * antiderivFrom uStar q u := by
  rw [antiderivFrom_def, antiderivFrom_def, intervalIntegral.integral_const_mul]

/-- Polynomial growth preservation on $(0, \infty)$ for `antiderivFrom`. -/
theorem isPolyBoundedOnIoi_antiderivFrom (uStar : ℝ) {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_poly : IsPolyBoundedOnIoi q uStar) :
    IsPolyBoundedOnIoi (antiderivFrom uStar q) uStar := by
  rw [isPolyBoundedOnIoi_iff] at hq_poly ⊢
  rcases hq_poly with ⟨C, hC, N, hN⟩
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hq_cont.continuousOn (s := Icc (min uStar 0) (max uStar 0)))
  let M : ℝ := C + max K 0
  have hM_nn : 0 ≤ M := add_nonneg hC (le_max_right K 0)
  refine ⟨2 * M, by positivity, N + 1, fun u hu ↦ ?_⟩
  have hv_bound : ∀ v ∈ uIoc uStar u, ‖q v‖ ≤ M * (1 + |u - uStar| ^ N) := fun v hv ↦ by
    have hv_cc := uIoc_subset_uIcc hv
    rcases lt_or_ge 0 v with hv_pos | hv_le
    · have habs : |v - uStar| ≤ |u - uStar| := by
        rcases le_total uStar u with hle | hge
        · rw [uIcc_of_le hle] at hv_cc
          rw [abs_of_nonneg (sub_nonneg.mpr hv_cc.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hv_cc.2]
        · rw [uIcc_of_ge hge] at hv_cc
          rw [abs_of_nonpos (sub_nonpos.mpr hv_cc.2), abs_of_nonpos (sub_nonpos.mpr hge)]
          linarith [hv_cc.1]
      rw [Real.norm_eq_abs]
      exact (hN v hv_pos).trans <| (mul_le_mul_of_nonneg_left
        (add_le_add_right (pow_le_pow_left₀ (abs_nonneg _) habs N) 1) hC).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith [le_max_right K 0])
          (by positivity))
    · exact ((hK v ⟨(min_le_min_left uStar hu.le).trans hv_cc.1,
        hv_le.trans (le_max_right uStar 0)⟩).trans (le_max_left K 0)).trans
        (by dsimp only [M]; nlinarith [pow_nonneg (abs_nonneg (u - uStar)) N, le_max_right K 0])
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hv_bound
  rw [Real.norm_eq_abs, ← antiderivFrom_def] at hint_le
  have hx1 : |u - uStar| ≤ 1 + |u - uStar| ^ (N + 1) := by
    rcases le_or_gt |u - uStar| 1 with hx | hx
    · linarith [pow_nonneg (abs_nonneg (u - uStar)) (N + 1)]
    · linarith [pow_le_pow_right₀ hx.le (Nat.le_add_left 1 N), pow_one |u - uStar|]
  have hprod : (1 + |u - uStar| ^ N) * |u - uStar| ≤ 2 * (1 + |u - uStar| ^ (N + 1)) := by
    rw [add_mul, one_mul, ← pow_succ]; linarith [pow_nonneg (abs_nonneg (u - uStar)) (N + 1)]
  exact hint_le.trans (by nlinarith)

/-- Gaussian prefactor amplitude $r(u)$ of the exact second-order mean-mode density solution. -/
def eta20Amp (rhoStar lam uStar ε gp gpp c20 rBar : ℝ) (q : ℝ → ℝ) (u : ℝ) : ℝ :=
  (c20 * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) * (u - uStar) +
    ε ^ (-(5 / 2 : ℝ)) * (gp / 2) * antiderivFrom uStar q u +
    rBar * Real.sqrt (lam / (2 * Real.pi * ε))

/-- Defining formula for `eta20Amp`. -/
theorem eta20Amp_def (rhoStar lam uStar ε gp gpp c20 rBar : ℝ) (q : ℝ → ℝ) (u : ℝ) :
    eta20Amp rhoStar lam uStar ε gp gpp c20 rBar q u =
      (c20 * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) * (u - uStar) +
        ε ^ (-(5 / 2 : ℝ)) * (gp / 2) * antiderivFrom uStar q u +
        rBar * Real.sqrt (lam / (2 * Real.pi * ε)) := by rfl

/-- Simp evaluation lemma for `eta20Amp`. -/
@[simp, grind =]
theorem eta20Amp_apply (rhoStar lam uStar ε gp gpp c20 rBar : ℝ) (q : ℝ → ℝ) (u : ℝ) :
    eta20Amp rhoStar lam uStar ε gp gpp c20 rBar q u =
      (c20 * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) * (u - uStar) +
        ε ^ (-(5 / 2 : ℝ)) * (gp / 2) * antiderivFrom uStar q u +
        rBar * Real.sqrt (lam / (2 * Real.pi * ε)) := by rfl

/-- Exact second-order mean-mode density profile $\eta_{20}(u) = r(u) K_\varepsilon(u)$. -/
def wkbjEta20 (rhoStar lam uStar ε gp gpp c20 rBar : ℝ) (q : ℝ → ℝ) (u : ℝ) : ℝ :=
  eta20Amp rhoStar lam uStar ε gp gpp c20 rBar q u * gaussKernel lam uStar ε u

/-- Defining formula for `wkbjEta20`. -/
theorem wkbjEta20_def (rhoStar lam uStar ε gp gpp c20 rBar : ℝ) (q : ℝ → ℝ) (u : ℝ) :
    wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q u =
      eta20Amp rhoStar lam uStar ε gp gpp c20 rBar q u * gaussKernel lam uStar ε u := by rfl

/-- Simp evaluation lemma for `wkbjEta20`. -/
@[simp, grind =]
theorem wkbjEta20_apply (rhoStar lam uStar ε gp gpp c20 rBar : ℝ) (q : ℝ → ℝ) (u : ℝ) :
    wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q u =
      eta20Amp rhoStar lam uStar ε gp gpp c20 rBar q u * gaussKernel lam uStar ε u := by rfl

private lemma hasDerivAt_eta20Amp (rhoStar lam uStar ε gp gpp c20 rBar : ℝ) {q : ℝ → ℝ}
    (hq : Continuous q) (u : ℝ) :
    HasDerivAt (eta20Amp rhoStar lam uStar ε gp gpp c20 rBar q)
      ((c20 * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) +
        ε ^ (-(5 / 2 : ℝ)) * (gp / 2) * q u) u := by
  have h1 := ((hasDerivAt_id' u).sub_const uStar).const_mul
    ((c20 * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)))
  rw [mul_one] at h1
  have h2 := (hasDerivAt_antiderivFrom uStar hq u).const_mul (ε ^ (-(5 / 2 : ℝ)) * (gp / 2))
  exact ((h1.fun_add h2).add_const (rBar * Real.sqrt (lam / (2 * Real.pi * ε)))
    ).congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by rw [eta20Amp_def])

/-- Pointwise derivative of `wkbjEta20` when $q$ is continuous. -/
theorem hasDerivAt_wkbjEta20 (rhoStar lam uStar ε gp gpp c20 rBar : ℝ) {q : ℝ → ℝ}
    (hq : Continuous q) (u : ℝ) :
    HasDerivAt (wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q)
      (((c20 * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) +
          ε ^ (-(5 / 2 : ℝ)) * (gp / 2) * q u) * gaussKernel lam uStar ε u +
        eta20Amp rhoStar lam uStar ε gp gpp c20 rBar q u *
          (-lam * (u - uStar) / ε * gaussKernel lam uStar ε u)) u :=
  ((hasDerivAt_eta20Amp rhoStar lam uStar ε gp gpp c20 rBar hq u).fun_mul
    (hasDerivAt_gaussKernel lam uStar ε u)).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ by rw [wkbjEta20_def])

/-- Exact state-flux identity for `wkbjEta20`: for $\varepsilon > 0$ and continuous $q$, the
state-space flux equals $(c_{20} g'_c + g''_c / 4) n_0^*(u) + (g'_c / 2) \eta(u)$ independently of
$\bar{r}$. -/
theorem wkbjEta20_stateFlux (rhoStar lam : ℝ) {ε : ℝ} (uStar gp gpp c20 rBar : ℝ) {q : ℝ → ℝ}
    (hε : 0 < ε) (hq : Continuous q) (u : ℝ) :
    ε * deriv (wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q) u +
        lam * (u - uStar) * wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q u =
      (c20 * gp + gpp / 4) * steadyDensityLead rhoStar lam uStar ε u +
        (gp / 2) * wkbjEta lam uStar ε q u := by
  have hsqrt : Real.sqrt (lam / (2 * Real.pi * ε)) =
      ε * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) := by
    calc
      Real.sqrt (lam / (2 * Real.pi * ε)) = Real.sqrt (ε ^ 2 * (lam / (2 * Real.pi * ε ^ 3))) := by
        congr 1; field_simp [hε.ne']
      _ = Real.sqrt (ε ^ 2) * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) :=
        Real.sqrt_mul (sq_nonneg ε) _
      _ = ε * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) := by rw [Real.sqrt_sq hε.le]
  have hpow : ε ^ (-(3 / 2 : ℝ)) = ε * ε ^ (-(5 / 2 : ℝ)) := by
    calc
      ε ^ (-(3 / 2 : ℝ)) = ε ^ ((1 : ℝ) + -(5 / 2 : ℝ)) := by norm_num
      _ = ε * ε ^ (-(5 / 2 : ℝ)) := by rw [rpow_add hε, rpow_one]
  rw [(hasDerivAt_wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar hq u).deriv, wkbjEta20_def,
    steadyDensityLead_def, steadyNormLead_def, wkbjEta_def, hsqrt, hpow]
  field_simp [hε.ne']; ring

/-- Exact second-order ODE satisfaction for `wkbjEta20` for every constant $\bar{r}$. -/
theorem wkbjEta20_solves_ode (rhoStar lam : ℝ) {ε u : ℝ} (uStar gp gpp c20 rBar : ℝ)
    {q : ℝ → ℝ} (hε : 0 < ε) (hq_cont : Continuous q) (hq_diff : DifferentiableAt ℝ q u) :
    ε * iteratedDeriv 2 (wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q) u +
        deriv (fun u' ↦ lam * (u' - uStar) *
          wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q u') u -
        c20 * gp * deriv (steadyDensityLead rhoStar lam uStar ε) u =
      (1 / 2) * ((gpp / 2) * deriv (steadyDensityLead rhoStar lam uStar ε) u +
        gp * deriv (wkbjEta lam uStar ε q) u) := by
  have hK := (differentiable_gaussKernel lam uStar ε) u
  have hd_diff : DifferentiableAt ℝ
      (deriv (wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q)) u := by
    rw [funext fun v ↦ (hasDerivAt_wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar hq_cont v).deriv]
    exact (((hq_diff.const_mul _).const_add _).mul hK).add
      ((hasDerivAt_eta20Amp rhoStar lam uStar ε gp gpp c20 rBar hq_cont u).differentiableAt.mul
        ((((differentiableAt_id.sub_const uStar).const_mul (-lam)).div_const ε).mul hK))
  have hdrift_diff := ((differentiableAt_id.sub_const uStar).const_mul lam).mul
    (hasDerivAt_wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar hq_cont u).differentiableAt
  have hlhs : deriv (fun u' ↦ ε * deriv (wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q) u' +
        lam * (u' - uStar) * wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q u') u =
      ε * iteratedDeriv 2 (wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q) u +
        deriv (fun u' ↦ lam * (u' - uStar) *
          wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q u') u := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hd_diff.hasDerivAt.const_mul ε).fun_add hdrift_diff.hasDerivAt).deriv
  have hss_diff : DifferentiableAt ℝ (steadyDensityLead rhoStar lam uStar ε) u := by
    rw [funext (steadyDensityLead_def rhoStar lam uStar ε)]; exact hK.const_mul _
  have heta_diff : DifferentiableAt ℝ (wkbjEta lam uStar ε q) u := by
    rw [funext (wkbjEta_def lam uStar ε q)]; exact (hq_diff.const_mul _).mul hK
  have hrhs := ((hss_diff.hasDerivAt.const_mul (c20 * gp + gpp / 4)).fun_add
    (heta_diff.hasDerivAt.const_mul (gp / 2))).deriv
  rw [funext (wkbjEta20_stateFlux rhoStar lam uStar gp gpp c20 rBar hε hq_cont), hrhs] at hlhs
  linarith

private lemma tendsto_mul_gaussKernel_atTop {lam uStar ε : ℝ} {ϕ : ℝ → ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (hϕ : IsPolyBoundedOnIoi ϕ uStar) :
    Tendsto (fun u ↦ ϕ u * gaussKernel lam uStar ε u) atTop (𝓝 0) := by
  rw [isPolyBoundedOnIoi_iff] at hϕ; rcases hϕ with ⟨C, _, N, hN⟩
  have hb : 0 < lam / (2 * ε) := div_pos hlam (mul_pos zero_lt_two hε)
  have ht : ∀ m : ℕ, Tendsto (fun u ↦ |u - uStar| ^ m * gaussKernel lam uStar ε u) atTop (𝓝 0) :=
    fun m ↦ ((rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (m : ℝ)).trans_tendsto
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (by norm_num : -(1 / 2 : ℝ) < 0)))).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -uStar))) |>.congr' (by
      filter_upwards [Ioi_mem_atTop uStar] with u hu; dsimp only [Function.comp_def, id_eq]
      rw [← sub_eq_add_neg, abs_of_nonneg (sub_nonneg.mpr hu.le), rpow_natCast, gaussKernel_def]
      congr 2; ring)
  have hmaj : Tendsto (fun u ↦ C * (|u - uStar| ^ 0 * gaussKernel lam uStar ε u +
      |u - uStar| ^ N * gaussKernel lam uStar ε u)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using ((ht 0).add (ht N)).const_mul C
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos lam uStar ε u), pow_zero]
  nlinarith [hN u hu, gaussKernel_pos lam uStar ε u]

/-- Far-field state-flux decay as $u \to \infty$ for `wkbjEta20`. -/
theorem tendsto_wkbjEta20_stateFlux_atTop (rhoStar : ℝ) {lam ε : ℝ}
    (uStar gp gpp c20 rBar : ℝ) {q : ℝ → ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hq_cont : Continuous q) (hq_poly : IsPolyBoundedOnIoi q uStar) :
    Tendsto (fun u ↦ ε * deriv (wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q) u +
        lam * (u - uStar) * wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q u) atTop (𝓝 0) := by
  have hp := (IsPolyBoundedOnIoi.const
    ((c20 * gp + gpp / 4) * steadyNormLead rhoStar lam ε) uStar).add
    (hq_poly.const_mul ((gp / 2) * ε ^ (-(3 / 2 : ℝ))))
  refine (tendsto_mul_gaussKernel_atTop hlam hε hp).congr fun u ↦ ?_
  rw [wkbjEta20_stateFlux rhoStar lam uStar gp gpp c20 rBar hε hq_cont u,
    steadyDensityLead_def, wkbjEta_def]; ring

private lemma isExpSmall_mul_of_isBigO {f r : ℝ → ℝ} {p : ℝ}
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

private lemma sqrt_lam_div_two_pi_eps_pow {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (m : ℕ) :
    Real.sqrt (lam / (2 * Real.pi * ε ^ m)) =
      Real.sqrt (lam / (2 * Real.pi)) * ε ^ (-((m : ℝ) / 2)) := by
  have hr : Real.sqrt ((ε ^ m)⁻¹) = ε ^ (-((m : ℝ) / 2)) := by
    rw [Real.sqrt_eq_rpow, ← rpow_natCast ε m, ← rpow_neg hε.le, ← rpow_mul hε.le]; congr 1; ring
  rw [show lam / (2 * Real.pi * ε ^ m) = (lam / (2 * Real.pi)) * (ε ^ m)⁻¹ by
    field_simp [hε.ne'], Real.sqrt_mul (by positivity), hr]

/-- Exponential smallness of the state-space flux of `wkbjEta20` at $u = 0$ as $\varepsilon \to 0^+$
for $\varepsilon$-dependent $(c_{20}(\varepsilon), \bar{r}(\varepsilon), q_\varepsilon)$. -/
theorem isExpSmall_wkbjEta20_stateFlux_zero_family (rhoStar gp gpp : ℝ) {lam uStar p : ℝ}
    {c20 rBar : ℝ → ℝ} {q : ℝ → ℝ → ℝ} (hlam : 0 < lam) (huStar : 0 < uStar)
    (hq_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (q ε))
    (hc20_bigO : c20 =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p))
    (hq_bigO : (fun ε ↦ q ε 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p)) :
    IsExpSmall (fun ε ↦
      ε * deriv (wkbjEta20 rhoStar lam uStar ε gp gpp (c20 ε) (rBar ε) (q ε)) 0 +
        lam * (0 - uStar) * wkbjEta20 rhoStar lam uStar ε gp gpp (c20 ε) (rBar ε) (q ε) 0) := by
  have hK0 : IsExpSmall (fun ε ↦ gaussKernel lam uStar ε 0) :=
    (show IsExpSmall (fun ε ↦ Real.exp (-(lam * uStar ^ 2 / 2) / ε)) from (isExpSmall_iff _).mpr
      ⟨1, zero_lt_one, lam * uStar ^ 2 / 2, by positivity,
        Eventually.of_forall fun _ ↦ by simp⟩).congr
      (Eventually.of_forall fun ε ↦ by dsimp only; rw [gaussKernel_def]; congr 1; ring)
  refine (((isExpSmall_mul_of_isBigO
    (hc20_bigO.const_mul_left (gp * rhoStar * Real.sqrt (lam / (2 * Real.pi))))
    (hK0.mul_rpow (-(1 / 2 : ℝ)))).add ((hK0.mul_rpow (-(1 / 2 : ℝ))).const_mul
    ((gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi))))).add
    (isExpSmall_mul_of_isBigO (hq_bigO.const_mul_left (gp / 2))
      (hK0.mul_rpow (-(3 / 2 : ℝ))))).congr ?_
  filter_upwards [self_mem_nhdsWithin, hq_cont] with ε (hε : 0 < ε) hcont
  have hs := sqrt_lam_div_two_pi_eps_pow hlam hε 1
  simp only [pow_one, Nat.cast_one] at hs
  rw [wkbjEta20_stateFlux rhoStar lam uStar gp gpp (c20 ε) (rBar ε) hε hcont 0,
    steadyDensityLead_def, steadyNormLead_def, wkbjEta_def, hs]; ring

/-- Exponential smallness of the state-space flux of `wkbjEta20` at $u = 0$. -/
theorem isExpSmall_wkbjEta20_stateFlux_zero (rhoStar gp gpp c20 rBar : ℝ) {lam uStar : ℝ}
    {q : ℝ → ℝ} (hlam : 0 < lam) (huStar : 0 < uStar) (hq_cont : Continuous q) :
    IsExpSmall (fun ε ↦
      ε * deriv (wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q) 0 +
        lam * (0 - uStar) * wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q 0) :=
  isExpSmall_wkbjEta20_stateFlux_zero_family rhoStar gp gpp (p := 0)
    (c20 := fun _ ↦ c20) (rBar := fun _ ↦ rBar) (q := fun _ ↦ q) hlam huStar
    (Eventually.of_forall fun _ ↦ hq_cont)
    (IsBigO.of_bound |c20| (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs]))
    (IsBigO.of_bound |q 0| (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs]))

/-! ### Part 3: Zero-Mass Constant $\bar{r}$ and $\mathcal{O}(\varepsilon^{-1})$ Asymptotics -/

/-- Exact integration constant $\bar{r}$ enforcing $\int_0^\infty \eta_{20}(u)\,\mathrm{d}u = 0$. -/
def exactRBar (rhoStar lam uStar ε gp gpp c20 : ℝ) (q : ℝ → ℝ) : ℝ :=
  -((c20 * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) *
      (∫ u in Ioi (0 : ℝ), (u - uStar) * gaussKernel lam uStar ε u) +
    ε ^ (-(5 / 2 : ℝ)) * (gp / 2) *
      ∫ u in Ioi (0 : ℝ), antiderivFrom uStar q u * gaussKernel lam uStar ε u) /
    (Real.sqrt (lam / (2 * Real.pi * ε)) * ∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u)

/-- Defining formula for `exactRBar`. -/
theorem exactRBar_def (rhoStar lam uStar ε gp gpp c20 : ℝ) (q : ℝ → ℝ) :
    exactRBar rhoStar lam uStar ε gp gpp c20 q =
      -((c20 * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) *
          (∫ u in Ioi (0 : ℝ), (u - uStar) * gaussKernel lam uStar ε u) +
        ε ^ (-(5 / 2 : ℝ)) * (gp / 2) *
          ∫ u in Ioi (0 : ℝ), antiderivFrom uStar q u * gaussKernel lam uStar ε u) /
        (Real.sqrt (lam / (2 * Real.pi * ε)) *
          ∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u) := by rfl

/-- Simp evaluation lemma for `exactRBar`. -/
@[simp, grind =]
theorem exactRBar_apply (rhoStar lam uStar ε gp gpp c20 : ℝ) (q : ℝ → ℝ) :
    exactRBar rhoStar lam uStar ε gp gpp c20 q =
      -((c20 * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) *
          (∫ u in Ioi (0 : ℝ), (u - uStar) * gaussKernel lam uStar ε u) +
        ε ^ (-(5 / 2 : ℝ)) * (gp / 2) *
          ∫ u in Ioi (0 : ℝ), antiderivFrom uStar q u * gaussKernel lam uStar ε u) /
        (Real.sqrt (lam / (2 * Real.pi * ε)) *
          ∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u) := by rfl

private lemma isPolyBoundedOnIoi_eta20Amp (rhoStar lam uStar ε gp gpp c20 rBar : ℝ) {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_poly : IsPolyBoundedOnIoi q uStar) :
    IsPolyBoundedOnIoi (eta20Amp rhoStar lam uStar ε gp gpp c20 rBar q) uStar := by
  have h1 : IsPolyBoundedOnIoi
      (fun u ↦ (c20 * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) *
        (u - uStar)) uStar := by
    simpa [pow_one] using (IsPolyBoundedOnIoi.sub_pow 1 uStar).const_mul
      ((c20 * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)))
  exact (h1.add ((isPolyBoundedOnIoi_antiderivFrom uStar hq_cont hq_poly).const_mul _)).add
    (IsPolyBoundedOnIoi.const _ uStar)

/-- Integrability on $(0, \infty)$ of $\phi(u) \eta_{20}(u)$ for polynomially bounded $\phi$. -/
theorem integrableOn_mul_wkbjEta20_Ioi (rhoStar : ℝ) {lam ε uStar : ℝ} (gp gpp c20 rBar : ℝ)
    {ϕ q : ℝ → ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hϕ_meas : AEStronglyMeasurable ϕ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ_poly : IsPolyBoundedOnIoi ϕ uStar)
    (hq_cont : Continuous q) (hq_poly : IsPolyBoundedOnIoi q uStar) :
    IntegrableOn (fun u ↦ ϕ u * wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q u)
      (Ioi (0 : ℝ)) := by
  have hamp_cont : Continuous (eta20Amp rhoStar lam uStar ε gp gpp c20 rBar q) :=
    Differentiable.continuous fun u ↦
      (hasDerivAt_eta20Amp rhoStar lam uStar ε gp gpp c20 rBar hq_cont u).differentiableAt
  exact (integrableOn_mul_gaussKernel_Ioi hlam hε (hϕ_meas.mul hamp_cont.aestronglyMeasurable)
    (hϕ_poly.mul (isPolyBoundedOnIoi_eta20Amp rhoStar lam uStar ε gp gpp c20 rBar hq_cont hq_poly)
      )).congr_fun (fun u _ ↦ by dsimp only [Pi.mul_apply]; rw [wkbjEta20_def]; ring)
      measurableSet_Ioi

/-- Integrability on $(0, \infty)$ of `wkbjEta20`. -/
theorem integrableOn_wkbjEta20_Ioi (rhoStar : ℝ) {lam ε uStar : ℝ} (gp gpp c20 rBar : ℝ)
    {q : ℝ → ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hq_cont : Continuous q) (hq_poly : IsPolyBoundedOnIoi q uStar) :
    IntegrableOn (wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q) (Ioi (0 : ℝ)) :=
  (integrableOn_mul_wkbjEta20_Ioi rhoStar gp gpp c20 rBar hlam hε aestronglyMeasurable_const
    (IsPolyBoundedOnIoi.const 1 uStar) hq_cont hq_poly).congr_fun
    (fun _ _ ↦ one_mul _) measurableSet_Ioi

private lemma integral_Ioi_gaussKernel_pos' {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (uStar : ℝ) : 0 < ∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u := by
  have hnorm := integral_steadyDensity_exactNormFactor 1 hlam hε uStar
  rw [show (fun u ↦ steadyDensity (exactNormFactor 1 lam uStar ε) lam uStar ε u) =
      fun u ↦ (1 / ∫ v in Ioi (0 : ℝ), gaussKernel lam uStar ε v) * gaussKernel lam uStar ε u by
    ext u; rw [steadyDensity_def, exactNormFactor_def], integral_const_mul] at hnorm
  have hne : (∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hnorm; norm_num at hnorm
  exact lt_of_le_of_ne
    (setIntegral_nonneg measurableSet_Ioi fun u _ ↦ (gaussKernel_pos lam uStar ε u).le) hne.symm

/-- Exact zero-mass property $\int_0^\infty \eta_{20}(u)\,\mathrm{d}u = 0$ at `exactRBar`. -/
theorem integral_wkbjEta20_exactRBar_eq_zero (rhoStar : ℝ) {lam ε uStar : ℝ} (gp gpp c20 : ℝ)
    {q : ℝ → ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hq_cont : Continuous q) (hq_poly : IsPolyBoundedOnIoi q uStar) :
    (∫ u in Ioi (0 : ℝ), wkbjEta20 rhoStar lam uStar ε gp gpp c20
      (exactRBar rhoStar lam uStar ε gp gpp c20 q) q u) = 0 := by
  let rBar := exactRBar rhoStar lam uStar ε gp gpp c20 q
  have hi0 : IntegrableOn (gaussKernel lam uStar ε) (Ioi (0 : ℝ)) :=
    (integrable_sub_pow_gaussKernel hlam hε uStar 0).integrableOn.congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  have hi1 : IntegrableOn (fun u ↦ (u - uStar) * gaussKernel lam uStar ε u) (Ioi (0 : ℝ)) := by
    simpa only [pow_one] using (integrable_sub_pow_gaussKernel hlam hε uStar 1).integrableOn
  have hiQ := integrableOn_mul_gaussKernel_Ioi hlam hε (continuous_antiderivFrom uStar hq_cont
    ).aestronglyMeasurable (isPolyBoundedOnIoi_antiderivFrom uStar hq_cont hq_poly)
  let c1 := (c20 * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3))
  let c2 := ε ^ (-(5 / 2 : ℝ)) * (gp / 2)
  let c3 := Real.sqrt (lam / (2 * Real.pi * ε))
  have hi23 : IntegrableOn (fun u ↦ c2 * (antiderivFrom uStar q u * gaussKernel lam uStar ε u) +
      (rBar * c3) * gaussKernel lam uStar ε u) (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun ((hiQ.const_mul c2).add (hi0.const_mul (rBar * c3)))
      (fun _ _ ↦ rfl) measurableSet_Ioi
  rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ show
      wkbjEta20 rhoStar lam uStar ε gp gpp c20 rBar q u =
        c1 * ((u - uStar) * gaussKernel lam uStar ε u) +
          (c2 * (antiderivFrom uStar q u * gaussKernel lam uStar ε u) +
            (rBar * c3) * gaussKernel lam uStar ε u) by
      rw [wkbjEta20_def, eta20Amp_def]; dsimp only [c1, c2, c3]; ring,
    integral_add (hi1.const_mul c1) hi23,
    integral_add (hiQ.const_mul c2) (hi0.const_mul (rBar * c3)),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hden_pos : 0 < c3 * ∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (integral_Ioi_gaussKernel_pos' hlam hε uStar)
  dsimp only [rBar]; rw [exactRBar_def]
  change c1 * (∫ u in Ioi (0 : ℝ), (u - uStar) * gaussKernel lam uStar ε u) +
      (c2 * (∫ u in Ioi (0 : ℝ), antiderivFrom uStar q u * gaussKernel lam uStar ε u) +
        -(c1 * (∫ u in Ioi (0 : ℝ), (u - uStar) * gaussKernel lam uStar ε u) +
            c2 * ∫ u in Ioi (0 : ℝ), antiderivFrom uStar q u * gaussKernel lam uStar ε u) /
          (c3 * ∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u) * c3 *
          (∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u)) = 0
  rw [mul_assoc (_ / _), div_mul_cancel₀ _ hden_pos.ne']; ring

/-- Exact zero spatial-state mass of `secondOrderDensityMode` on $(0, L) \times (0, \infty)$ when
$\eta_{20}$ uses `exactRBar` and $k = k_n$ ($n \neq 0$, $L \neq 0$). -/
theorem integral_secondOrderDensityMode_exactRBar_eq_zero (A rhoStar : ℝ) {L k lam ε uStar : ℝ}
    {n : ℕ} (gp gpp c20 : ℝ) {q η22 : ℝ → ℝ}
    (hL : L ≠ 0) (hn : n ≠ 0) (hk : k = neumannWavenumber L n)
    (hlam : 0 < lam) (hε : 0 < ε) (hq_cont : Continuous q) (hq_poly : IsPolyBoundedOnIoi q uStar)
    (hη22_int : IntegrableOn η22 (Ioi (0 : ℝ))) :
    (∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ), secondOrderDensityMode A
      (wkbjEta20 rhoStar lam uStar ε gp gpp c20
        (exactRBar rhoStar lam uStar ε gp gpp c20 q) q) η22 k x u) = 0 := by
  subst hk
  have hη20_int := integrableOn_wkbjEta20_Ioi rhoStar gp gpp c20
    (exactRBar rhoStar lam uStar ε gp gpp c20 q) hlam hε hq_cont hq_poly
  have hinner : ∀ x : ℝ, (∫ u in Ioi (0 : ℝ), secondOrderDensityMode A
      (wkbjEta20 rhoStar lam uStar ε gp gpp c20
        (exactRBar rhoStar lam uStar ε gp gpp c20 q) q) η22 (neumannWavenumber L n) x u) =
      (A ^ 2 * ∫ u in Ioi (0 : ℝ), η22 u) * Real.cos (neumannWavenumber L (2 * n) * x) := fun x ↦ by
    have hm : 2 * neumannWavenumber L n * x = neumannWavenumber L (2 * n) * x := by
      rw [neumannWavenumber_def, neumannWavenumber_def]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ show
        secondOrderDensityMode A _ η22 (neumannWavenumber L n) x u =
          A ^ 2 * wkbjEta20 rhoStar lam uStar ε gp gpp c20
            (exactRBar rhoStar lam uStar ε gp gpp c20 q) q u +
          (A ^ 2 * Real.cos (neumannWavenumber L (2 * n) * x)) * η22 u by
        rw [secondOrderDensityMode_def, hm]; ring,
      integral_add (hη20_int.const_mul _) (hη22_int.const_mul _), integral_const_mul,
      integral_const_mul,
      integral_wkbjEta20_exactRBar_eq_zero rhoStar gp gpp c20 hlam hε hq_cont hq_poly]; ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul,
    integral_cos_neumannWavenumber_eq_zero hL (Nat.mul_ne_zero (by norm_num) hn), mul_zero]

private lemma isBigO_rpow_zero_integral_Ioi_mul_gaussKernel {lam uStar : ℝ} {ϕ : ℝ → ℝ}
    (hlam : 0 < lam) (hϕ_meas : AEStronglyMeasurable ϕ (volume.restrict (Ioi (0 : ℝ))))
    (hϕ_poly : IsPolyBoundedOnIoi ϕ uStar) :
    (fun ε ↦ ∫ u in Ioi (0 : ℝ), ϕ u * gaussKernel lam uStar ε u) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ (0 : ℝ)) := by
  rw [isPolyBoundedOnIoi_iff] at hϕ_poly; rcases hϕ_poly with ⟨C, hC, N, hN⟩
  obtain ⟨M₀, _, hM₀⟩ := exists_integral_abs_sub_pow_gaussKernel hlam 0
  obtain ⟨Mₙ, _, hMₙ⟩ := exists_integral_abs_sub_pow_gaussKernel hlam N
  refine IsBigO.of_bound (C * (M₀ + Mₙ)) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε ⟨hε_pos, hε_lt1⟩
  rw [rpow_zero, norm_one, mul_one]
  have hint := integrableOn_mul_gaussKernel_Ioi hlam hε_pos hϕ_meas
    ((isPolyBoundedOnIoi_iff ϕ uStar).mpr ⟨C, hC, N, hN⟩)
  have hmaj0 := integrable_abs_sub_pow_gaussKernel hlam hε_pos uStar 0
  have hmajN := integrable_abs_sub_pow_gaussKernel hlam hε_pos uStar N
  have hdom := (hmaj0.add hmajN).const_mul C
  have hr₀ : ε ^ ((((0 : ℕ) : ℝ) + 1) / 2) ≤ 1 := rpow_le_one hε_pos.le hε_lt1.le (by positivity)
  have hrₙ : ε ^ (((N : ℝ) + 1) / 2) ≤ 1 := rpow_le_one hε_pos.le hε_lt1.le (by positivity)
  calc
    ‖∫ u in Ioi (0 : ℝ), ϕ u * gaussKernel lam uStar ε u‖ ≤
        ∫ u in Ioi (0 : ℝ), C * (|u - uStar| ^ 0 * gaussKernel lam uStar ε u +
          |u - uStar| ^ N * gaussKernel lam uStar ε u) :=
      (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on hint.norm hdom.integrableOn
        measurableSet_Ioi fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos _ _ _ _), pow_zero]
          nlinarith [hN u hu, gaussKernel_pos lam uStar ε u]
    _ ≤ ∫ u : ℝ, C * (|u - uStar| ^ 0 * gaussKernel lam uStar ε u +
          |u - uStar| ^ N * gaussKernel lam uStar ε u) :=
      setIntegral_le_integral hdom (Eventually.of_forall fun u ↦
        mul_nonneg hC (add_nonneg (mul_nonneg (by positivity) (gaussKernel_pos _ _ _ u).le)
          (mul_nonneg (by positivity) (gaussKernel_pos _ _ _ u).le)))
    _ = C * (M₀ * ε ^ ((((0 : ℕ) : ℝ) + 1) / 2) + Mₙ * ε ^ (((N : ℝ) + 1) / 2)) := by
      rw [integral_const_mul, integral_add hmaj0 hmajN, hM₀ uStar hε_pos, hMₙ uStar hε_pos]
    _ ≤ C * (M₀ * 1 + Mₙ * 1) := by gcongr
    _ = C * (M₀ + Mₙ) := by ring

private lemma isExpSmall_integral_Ioi_sub_gaussKernel {lam uStar : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) :
    IsExpSmall (fun ε ↦ ∫ u in Ioi (0 : ℝ), (u - uStar) * gaussKernel lam uStar ε u) :=
  (isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 1).congr (by
    filter_upwards [self_mem_nhdsWithin] with ε _
    have hodd := integral_sub_pow_gaussKernel_of_odd lam uStar ε odd_one
    simp only [pow_one] at hodd ⊢; rw [hodd, sub_zero])

private lemma isExpSmall_unitGaussian_Ioi_sub_one {lam uStar : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) :
    IsExpSmall (fun ε ↦
      Real.sqrt (lam / (2 * Real.pi * ε)) *
        (∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u) - 1) := by
  refine (((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 0).mul_rpow
    (-(1 / 2 : ℝ))).const_mul (Real.sqrt (lam / (2 * Real.pi)))).congr ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hs := sqrt_lam_div_two_pi_eps_pow hlam hε 1
  simp only [pow_one, Nat.cast_one] at hs
  have hmul : Real.sqrt (lam / (2 * Real.pi * ε)) * Real.sqrt (2 * Real.pi * ε / lam) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show (lam / (2 * Real.pi * ε)) * (2 * Real.pi * ε / lam) = 1 by
        field_simp [hlam.ne', hε.ne', Real.pi_pos.ne'], Real.sqrt_one]
  simp only [pow_zero, one_mul, integral_gaussKernel hlam hε uStar]
  rw [← mul_assoc, ← hs, mul_sub, hmul]

private lemma eventually_half_le_unitGaussian_Ioi {lam uStar : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) ≤ Real.sqrt (lam / (2 * Real.pi * ε)) *
      ∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u :=
  (show Tendsto (fun ε ↦ Real.sqrt (lam / (2 * Real.pi * ε)) *
      ∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u) (𝓝[>] (0 : ℝ)) (𝓝 1) by
    simpa using (isExpSmall_unitGaussian_Ioi_sub_one hlam huStar).tendsto_zero.add_const (1 : ℝ)
    ).eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))

private lemma isExpSmall_mul_JQ_family {lam uStar : ℝ} {q : ℝ → ℝ → ℝ} {r : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar)
    (hq_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (q ε))
    (hq_ord : IsPolyBoundedOrderOnIoi q uStar 0) (hr : IsExpSmall r) :
    IsExpSmall (fun ε ↦ (∫ u in Ioi (0 : ℝ),
      antiderivFrom uStar (q ε) u * gaussKernel lam uStar ε u) * r ε) := by
  have hQ_ord : IsPolyBoundedOrderOnIoi (fun ε u ↦ antiderivFrom uStar (q ε) u) uStar 0 := by
    simpa only [antiderivFrom_def] using
      isPolyBoundedOrderOnIoi_intervalIntegral huStar hq_cont hq_ord
  have hQ_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun u ↦ antiderivFrom uStar (q ε) u) (volume.restrict (Ioi (0 : ℝ))) :=
    hq_cont.mono fun ε hq ↦ (continuous_antiderivFrom uStar hq).aestronglyMeasurable
  have hJQ_bigO : (fun ε ↦ ε ^ (1 / 2 : ℝ) *
        ∫ u in Ioi (0 : ℝ), antiderivFrom uStar (q ε) u * gaussKernel lam uStar ε u)
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ)) := by
    have h0 := hQ_ord.isBigO_rpow_mul_integral_gaussKernel hlam hQ_meas
    rw [show (1 / 2 - 0 : ℝ) = 1 / 2 by norm_num] at h0
    have hid1 : id =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (0 : ℝ)) :=
      IsBigO.of_bound 1 (by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε ⟨hε, h1⟩
        simp [Real.norm_eq_abs, abs_of_pos hε, h1.le])
    exact h0.trans hid1
  refine (isExpSmall_mul_of_isBigO hJQ_bigO (hr.mul_rpow (-(1 / 2 : ℝ)))).congr ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hp : ε ^ (1 / 2 : ℝ) * ε ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← rpow_add hε, add_neg_cancel, rpow_zero]
  rw [show (ε ^ (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ),
        antiderivFrom uStar (q ε) u * gaussKernel lam uStar ε u) *
      (ε ^ (-(1 / 2 : ℝ)) * r ε) =
    (ε ^ (1 / 2 : ℝ) * ε ^ (-(1 / 2 : ℝ))) * ((∫ u in Ioi (0 : ℝ),
      antiderivFrom uStar (q ε) u * gaussKernel lam uStar ε u) * r ε) by ring, hp, one_mul]

/-- Family-level exponentially small reduction of `exactRBar` to
$-g'_c / (2 \varepsilon^{5/2}) \int_0^\infty Q_\varepsilon(u) K_\varepsilon(u)\,\mathrm{d}u$
for any $\varepsilon$-dependent continuous polynomially-bounded family $q(\varepsilon, u)$. -/
theorem isExpSmall_exactRBar_sub_family (rhoStar gp gpp : ℝ) {lam uStar p : ℝ}
    {c20 : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hc20 : c20 =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p))
    (hq_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (q ε))
    (hq_ord : IsPolyBoundedOrderOnIoi q uStar 0) :
    IsExpSmall (fun ε ↦
      exactRBar rhoStar lam uStar ε gp gpp (c20 ε) (q ε) -
        (-gp / (2 * ε ^ (5 / 2 : ℝ)) * ∫ u in Ioi (0 : ℝ),
          antiderivFrom uStar (q ε) u * gaussKernel lam uStar ε u)) := by
  let D : ℝ → ℝ := fun ε ↦
    Real.sqrt (lam / (2 * Real.pi * ε)) * ∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u
  have hD_exp : IsExpSmall (fun ε ↦ D ε - 1) := isExpSmall_unitGaussian_Ioi_sub_one hlam huStar
  have hD_half := eventually_half_le_unitGaussian_Ioi hlam huStar
  let J1 : ℝ → ℝ := fun ε ↦ ∫ u in Ioi (0 : ℝ), (u - uStar) * gaussKernel lam uStar ε u
  have hJ1_exp : IsExpSmall J1 := isExpSmall_integral_Ioi_sub_gaussKernel hlam huStar
  have hI1_exp : IsExpSmall (fun ε ↦
      -((c20 ε * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) * J1 ε)) := by
    refine ((isExpSmall_mul_of_isBigO
      (hc20.const_mul_left (-(gp * rhoStar * Real.sqrt (lam / (2 * Real.pi)))))
      (hJ1_exp.mul_rpow (-(3 / 2 : ℝ)))).add ((hJ1_exp.mul_rpow (-(3 / 2 : ℝ))).const_mul
      (-((gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi)))))).congr ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hs := sqrt_lam_div_two_pi_eps_pow hlam hε 3
    simp only [Nat.cast_ofNat] at hs; rw [hs]; ring
  have hIQ_exp : IsExpSmall (fun ε ↦ (-gp / (2 * ε ^ (5 / 2 : ℝ)) * ∫ u in Ioi (0 : ℝ),
      antiderivFrom uStar (q ε) u * gaussKernel lam uStar ε u) * (1 - D ε)) := by
    refine ((isExpSmall_mul_JQ_family hlam huStar hq_cont hq_ord
      (hD_exp.neg.mul_rpow (-(5 / 2 : ℝ)))).const_mul (-(gp / 2))).congr ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [rpow_neg hε.le]; field_simp [(rpow_pos_of_pos hε (5 / 2 : ℝ)).ne']; ring
  have hD_inv : (fun ε ↦ (D ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ)) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hD_half] with ε hDh
    have hD_pos : 0 < D ε := lt_of_lt_of_le (by norm_num) hDh
    rw [rpow_zero, norm_one, mul_one, Real.norm_eq_abs, abs_inv, abs_of_pos hD_pos]
    exact (inv_le_comm₀ hD_pos (by norm_num)).mpr (by linarith)
  refine (isExpSmall_mul_of_isBigO hD_inv (hI1_exp.add hIQ_exp)).congr ?_
  filter_upwards [self_mem_nhdsWithin, hD_half] with ε (hε : 0 < ε) hDh
  have hD_pos : 0 < D ε := lt_of_lt_of_le (by norm_num) hDh
  rw [exactRBar_def]; change (D ε)⁻¹ * _ = _ / D ε - _
  rw [rpow_neg hε.le]; field_simp [hD_pos.ne', (rpow_pos_of_pos hε (5 / 2 : ℝ)).ne']; ring

/-- Exponentially small reduction of `exactRBar` to
$-g'_c / (2 \varepsilon^{5/2}) \int_0^\infty Q_\varepsilon(u) K_\varepsilon(u)\,\mathrm{d}u$. -/
theorem isExpSmall_exactRBar_sub (rhoStar gp gpp : ℝ) {lam uStar p : ℝ}
    {c20 : ℝ → ℝ} {q0 q1 : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hc20 : c20 =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p))
    (hq0_cont : Continuous q0) (hq1_cont : Continuous q1)
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar) :
    IsExpSmall (fun ε ↦
      exactRBar rhoStar lam uStar ε gp gpp (c20 ε) (fun u ↦ q0 u + ε * q1 u) -
        (-gp / (2 * ε ^ (5 / 2 : ℝ)) * ∫ u in Ioi (0 : ℝ),
          antiderivFrom uStar (fun u' ↦ q0 u' + ε * q1 u') u * gaussKernel lam uStar ε u)) :=
  isExpSmall_exactRBar_sub_family rhoStar gp gpp hlam huStar hc20
    (Eventually.of_forall fun ε ↦ hq0_cont.add (hq1_cont.const_mul ε))
    (IsPolyBoundedOrderOnIoi.twoTerm_order_zero (p := 2) (by norm_num) hq0_poly hq1_poly
      (by simpa only [sub_self] using IsPolyBoundedOrderOnIoi.zero uStar 2))

/-- Family-level leading $\mathcal{O}(\varepsilon^{-1})$ asymptotic expansion of `exactRBar` for any
$\varepsilon$-dependent family $q_\varepsilon(u) = q_0(u) + \varepsilon q_1(u) +
\mathcal{O}(\varepsilon^2 (1 + |u - u^*|^N))$. -/
theorem exactRBar_mul_eps_family_isBigO (rhoStar gp gpp : ℝ) {lam uStar p : ℝ}
    {c20 : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {q0 q1 : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hc20 : c20 =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p))
    (hq_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (q ε))
    (hq0_cont : Continuous q0) (hq1_cont : Continuous q1)
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hq0_cd : ContDiffAt ℝ 3 q0 uStar) (hq1_cd : ContDiffAt ℝ 1 q1 uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2) :
    (fun ε ↦ ε * exactRBar rhoStar lam uStar ε gp gpp (c20 ε) (q ε) -
      (-(gp / 4) * deriv q0 uStar * Real.sqrt (2 * Real.pi / lam ^ 3))) =O[𝓝[>] (0 : ℝ)] id := by
  have hq_ord : IsPolyBoundedOrderOnIoi q uStar 0 :=
    IsPolyBoundedOrderOnIoi.twoTerm_order_zero (by norm_num) hq0_poly hq1_poly hq_rem
  have hexp := ((isExpSmall_exactRBar_sub_family rhoStar gp gpp hlam huStar hc20 hq_cont
    hq_ord).mul_rpow 1).isBigO_id
  have hQ0_2 : iteratedDeriv 2 (antiderivFrom uStar q0) uStar = deriv q0 uStar := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ_antiderivFrom uStar hq0_cont 1 uStar,
      iteratedDeriv_one]
  have hR_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (fun u ↦ q ε u - (q0 u + ε * q1 u)) :=
    hq_cont.mono fun ε hε ↦ hε.sub (hq0_cont.add (hq1_cont.const_mul ε))
  have hQ_rem : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ antiderivFrom uStar (q ε) u -
        (antiderivFrom uStar q0 u + ε * antiderivFrom uStar q1 u)) uStar 2 := by
    have h0 := isPolyBoundedOrderOnIoi_intervalIntegral huStar hR_cont hq_rem
    refine h0.congr ?_
    filter_upwards [hq_cont] with ε hε u _
    have hiq : IntervalIntegrable (q ε) volume uStar u := hε.intervalIntegrable uStar u
    have hi0 : IntervalIntegrable q0 volume uStar u := hq0_cont.intervalIntegrable uStar u
    have hi1 : IntervalIntegrable q1 volume uStar u := hq1_cont.intervalIntegrable uStar u
    simp only [antiderivFrom_def]
    rw [intervalIntegral.integral_sub hiq (hi0.add (hi1.const_mul ε)),
      intervalIntegral.integral_add hi0 (hi1.const_mul ε), intervalIntegral.integral_const_mul]
  have hlap := (laplace_Ioi_rpow_neg_three_halves_family hlam huStar
    (contDiffAt_antiderivFrom uStar hq0_cont hq0_cd)
    (contDiffAt_antiderivFrom uStar hq1_cont hq1_cd)
    (hq_cont.mono fun ε hε ↦ (continuous_antiderivFrom uStar hε).aestronglyMeasurable)
    (continuous_antiderivFrom uStar hq0_cont).aestronglyMeasurable
    (continuous_antiderivFrom uStar hq1_cont).aestronglyMeasurable
    (isPolyBoundedOnIoi_antiderivFrom uStar hq0_cont hq0_poly)
    (isPolyBoundedOnIoi_antiderivFrom uStar hq1_cont hq1_poly)
    hQ_rem (antiderivFrom_self uStar q0)).const_mul_left (-(gp / 2))
  refine (hexp.add hlap).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hrpow : ε * (-gp / (2 * ε ^ (5 / 2 : ℝ))) = -(gp / 2) * ε ^ (-(3 / 2 : ℝ)) := by
    have h1 : ε ^ (1 : ℝ) * (ε ^ (5 / 2 : ℝ))⁻¹ = ε ^ (-(3 / 2 : ℝ)) := by
      rw [← rpow_neg hε.le, ← rpow_add hε]; norm_num
    rw [rpow_one] at h1
    calc ε * (-gp / (2 * ε ^ (5 / 2 : ℝ))) = -(gp / 2) * (ε * (ε ^ (5 / 2 : ℝ))⁻¹) := by ring
      _ = -(gp / 2) * ε ^ (-(3 / 2 : ℝ)) := by rw [h1]
  change ε ^ (1 : ℝ) * _ + -(gp / 2) * _ = _
  rw [rpow_one, hQ0_2, antiderivFrom_self uStar q1]
  linear_combination -(∫ u in Ioi (0 : ℝ),
    antiderivFrom uStar (q ε) u * gaussKernel lam uStar ε u) * hrpow

/-- Leading $\mathcal{O}(\varepsilon^{-1})$ asymptotic expansion of `exactRBar`. -/
theorem exactRBar_mul_eps_isBigO (rhoStar gp gpp : ℝ) {lam uStar p : ℝ}
    {c20 : ℝ → ℝ} {q0 q1 : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hc20 : c20 =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p))
    (hq0_cont : Continuous q0) (hq1_cont : Continuous q1)
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hq0_cd : ContDiffAt ℝ 3 q0 uStar) (hq1_cd : ContDiffAt ℝ 1 q1 uStar) :
    (fun ε ↦ ε * exactRBar rhoStar lam uStar ε gp gpp (c20 ε) (fun u ↦ q0 u + ε * q1 u) -
      (-(gp / 4) * deriv q0 uStar * Real.sqrt (2 * Real.pi / lam ^ 3))) =O[𝓝[>] (0 : ℝ)] id :=
  exactRBar_mul_eps_family_isBigO rhoStar gp gpp hlam huStar hc20
    (Eventually.of_forall fun ε ↦ hq0_cont.add (hq1_cont.const_mul ε))
    hq0_cont hq1_cont hq0_poly hq1_poly hq0_cd hq1_cd
    (by simpa only [sub_self] using IsPolyBoundedOrderOnIoi.zero uStar 2)

/-! ### Part 4: Laplace Asymptotic Formula for $c_{20}$ -/

/-- Leading-order second-order mean autoinducer amplitude $c_{20}$ obtained by Laplace's method. -/
def c20Lead (D0Jet : ℕ → ℝ) (k lam beta alpha0 rhoStar gp gpp : ℝ) : ℝ :=
  alpha0 * (rhoStar * gpp + Real.sqrt (8 * Real.pi / lam ^ 3) * gp *
    (lam * qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2)) /
    (4 * (lam * beta - alpha0 * rhoStar * gp))

/-- Defining formula for `c20Lead`. -/
theorem c20Lead_def (D0Jet : ℕ → ℝ) (k lam beta alpha0 rhoStar gp gpp : ℝ) :
    c20Lead D0Jet k lam beta alpha0 rhoStar gp gpp =
      alpha0 * (rhoStar * gpp + Real.sqrt (8 * Real.pi / lam ^ 3) * gp *
        (lam * qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2)) /
        (4 * (lam * beta - alpha0 * rhoStar * gp)) := by rfl

/-- Simp evaluation lemma for `c20Lead`. -/
@[simp, grind =]
theorem c20Lead_apply (D0Jet : ℕ → ℝ) (k lam beta alpha0 rhoStar gp gpp : ℝ) :
    c20Lead D0Jet k lam beta alpha0 rhoStar gp gpp =
      alpha0 * (rhoStar * gpp + Real.sqrt (8 * Real.pi / lam ^ 3) * gp *
        (lam * qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2)) /
        (4 * (lam * beta - alpha0 * rhoStar * gp)) := by rfl

/-- Strict positivity of $4 (\lambda \beta - \alpha_0 \rho^* g'_c)$ under uniform stability. -/
theorem c20Lead_denom_pos {lam beta alpha0 rhoStar gp : ℝ}
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (hgp : gp < lam * beta / (alpha0 * rhoStar)) :
    0 < 4 * (lam * beta - alpha0 * rhoStar * gp) := by
  linarith [(lt_div_iff₀ (mul_pos halpha0 hrho)).mp hgp]

/-- Closed-form expression for `c20Lead` eliminating $q_1^{(0)}$ and $q_0^{(2)}$ via
`qCoeff_golden_identity`. -/
theorem c20Lead_golden_eq (D0Jet : ℕ → ℝ) {k lam : ℝ} (beta alpha0 rhoStar gp gpp : ℝ)
    (hlam : 0 < lam) (hD0 : D0Jet 0 ≠ 0) (hk : k ≠ 0) (hden : D0Jet 0 * k ^ 2 + 2 * lam ≠ 0) :
    c20Lead D0Jet k lam beta alpha0 rhoStar gp gpp =
      alpha0 * rhoStar * (gpp - 2 * gp ^ 2 * (D0Jet 1 / D0Jet 0) / (D0Jet 0 * k ^ 2 + lam)) /
        (4 * (lam * beta - alpha0 * rhoStar * gp)) := by
  have hs8 : Real.sqrt (8 * Real.pi / lam ^ 3) = 2 * Real.sqrt (2 * Real.pi / lam ^ 3) := by
    rw [show 8 * Real.pi / lam ^ 3 = (2 : ℝ) ^ 2 * (2 * Real.pi / lam ^ 3) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hinv : Real.sqrt (2 * Real.pi / lam ^ 3) * Real.sqrt (lam ^ 3 / (2 * Real.pi)) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show (2 * Real.pi / lam ^ 3) * (lam ^ 3 / (2 * Real.pi)) = 1 by
        field_simp [hlam.ne', Real.pi_pos.ne'], Real.sqrt_one]
  rw [c20Lead_def, hs8, qCoeff_golden_identity D0Jet rhoStar gp hD0 hk hden, qCoeff_zero_one]
  have hinner : 2 * Real.sqrt (2 * Real.pi / lam ^ 3) * gp *
      (-(D0Jet 1 / D0Jet 0) *
        (Real.sqrt (lam ^ 3 / (2 * Real.pi)) * rhoStar * gp / (D0Jet 0 * k ^ 2 + lam))) =
      -2 * rhoStar * gp ^ 2 * (D0Jet 1 / D0Jet 0) / (D0Jet 0 * k ^ 2 + lam) := by
    linear_combination (-2 * rhoStar * gp ^ 2 * (D0Jet 1 / D0Jet 0) /
      (D0Jet 0 * k ^ 2 + lam)) * hinv
  rw [hinner]; ring

private lemma iteratedDeriv_succ_sub_const_mul {F : ℝ → ℝ} {uStar : ℝ} {m : ℕ}
    (hF : ContDiffAt ℝ ((m + 1 : ℕ)) F uStar) :
    iteratedDeriv (m + 1) (fun u ↦ (u - uStar) * F u) uStar =
      ((m + 1 : ℕ) : ℝ) * iteratedDeriv m F uStar := by
  have ha : ContDiffAt ℝ ((m + 1 : ℕ)) (fun u ↦ u - uStar) uStar := by fun_prop
  rw [iteratedDeriv_fun_mul ha hF]
  have hid : ∀ i : ℕ, iteratedDeriv i (fun u ↦ u - uStar) uStar = if i = 1 then 1 else 0 :=
    fun i ↦ by
      have hsub := congrFun (iteratedDeriv_comp_sub_const i (fun x : ℝ ↦ x) uStar) uStar
      rw [sub_self] at hsub; exact hsub.trans iteratedDeriv_fun_id_zero
  rw [Finset.sum_eq_single 1 (fun i _ hi ↦ by simp [hid i, hi])
    (fun hmem ↦ by simp [Finset.mem_range] at hmem)]; simp [hid]

/-- Family-level $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of
$c_{20}(\varepsilon)$ for any $\varepsilon$-dependent WKBJ family $q(\varepsilon, u) = q_0(u) +
\varepsilon q_1(u) + \mathcal{O}(\varepsilon^2 (1 + |u - u^*|^N))$ solving
$\beta c_{20}(\varepsilon) = \alpha_0 \int_0^\infty u \eta_{20}(u)\,\mathrm{d}u$ with zero-mass
constant $\bar{r} = \mathrm{exactRBar}$. -/
theorem c20_laplace_family_isBigO {D0Jet : ℕ → ℝ} {k lam uStar beta alpha0 rhoStar gp gpp : ℝ}
    {q : ℝ → ℝ → ℝ} {q0 q1 c20 : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (halpha0 : 0 < alpha0)
    (hrho : 0 < rhoStar) (hgp : gp < lam * beta / (alpha0 * rhoStar))
    (hq_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (q ε))
    (hq0_cont : Continuous q0) (hq1_cont : Continuous q1)
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hq0_cd : ContDiffAt ℝ 5 q0 uStar) (hq1_cd : ContDiffAt ℝ 3 q1 uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hq0_0 : q0 uStar = 0)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hc20_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), beta * c20 ε =
      alpha0 * ∫ u in Ioi (0 : ℝ), u *
        wkbjEta20 rhoStar lam uStar ε gp gpp (c20 ε)
          (exactRBar rhoStar lam uStar ε gp gpp (c20 ε) (q ε)) (q ε) u) :
    (fun ε ↦ c20 ε - c20Lead D0Jet k lam beta alpha0 rhoStar gp gpp) =O[𝓝[>] (0 : ℝ)] id := by
  have hq_ord : IsPolyBoundedOrderOnIoi q uStar 0 :=
    IsPolyBoundedOrderOnIoi.twoTerm_order_zero (by norm_num) hq0_poly hq1_poly hq_rem
  have hq_poly : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolyBoundedOnIoi (q ε) uStar :=
    hq_ord.eventually_isPolyBoundedOnIoi
  let J0 : ℝ → ℝ := fun ε ↦ ∫ u in Ioi (0 : ℝ), gaussKernel lam uStar ε u
  let J1 : ℝ → ℝ := fun ε ↦ ∫ u in Ioi (0 : ℝ), (u - uStar) * gaussKernel lam uStar ε u
  let J2 : ℝ → ℝ := fun ε ↦ ∫ u in Ioi (0 : ℝ), (u - uStar) ^ 2 * gaussKernel lam uStar ε u
  let JQ : ℝ → ℝ := fun ε ↦
    ∫ u in Ioi (0 : ℝ), antiderivFrom uStar (q ε) u * gaussKernel lam uStar ε u
  let M : ℝ → ℝ := fun ε ↦
    rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) * (J2 ε - J1 ε ^ 2 / J0 ε)
  let T2 : ℝ → ℝ := fun ε ↦ (gp / 2) * (ε ^ (-(5 / 2 : ℝ)) * ∫ u in Ioi (0 : ℝ),
    ((u - uStar) * antiderivFrom uStar (q ε) u) * gaussKernel lam uStar ε u)
  let EQ : ℝ → ℝ := fun ε ↦ -(gp / 2) * ε ^ (-(5 / 2 : ℝ)) * JQ ε * (J1 ε / J0 ε)
  have hJ1_exp : IsExpSmall J1 := isExpSmall_integral_Ioi_sub_gaussKernel hlam huStar
  have hD_half := eventually_half_le_unitGaussian_Ioi hlam huStar
  have hJ0_inv : (fun ε ↦ (J0 ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (-(1 / 2 : ℝ))) := by
    refine IsBigO.of_bound (2 * Real.sqrt (lam / (2 * Real.pi))) ?_
    filter_upwards [self_mem_nhdsWithin, hD_half] with ε (hε : 0 < ε) hDh
    have hJ0_pos : 0 < J0 ε := integral_Ioi_gaussKernel_pos' hlam hε uStar
    have hs_pos : 0 < Real.sqrt (lam / (2 * Real.pi * ε)) := Real.sqrt_pos.mpr (by positivity)
    have hs1 := sqrt_lam_div_two_pi_eps_pow hlam hε 1
    simp only [pow_one, Nat.cast_one] at hs1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hJ0_pos,
      abs_of_pos (rpow_pos_of_pos hε _)]
    refine ((inv_le_inv₀ hJ0_pos (div_pos (by norm_num) hs_pos)).mpr
      ((div_le_iff₀' hs_pos).mpr hDh)).trans_eq (by rw [inv_div, hs1]; ring)
  have hJ1_div_J0_exp : IsExpSmall (fun ε ↦ J1 ε / J0 ε) :=
    (isExpSmall_mul_of_isBigO hJ0_inv hJ1_exp).congr
      (Eventually.of_forall fun ε ↦ by dsimp only; rw [div_eq_inv_mul])
  have hJ2_exp : IsExpSmall (fun ε ↦
      rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) * J2 ε - rhoStar / lam) := by
    refine (((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 2).mul_rpow
      (-(3 / 2 : ℝ))).const_mul (rhoStar * Real.sqrt (lam / (2 * Real.pi)))).congr ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hs3 := sqrt_lam_div_two_pi_eps_pow hlam hε 3
    simp only [Nat.cast_ofNat] at hs3
    have hprod : Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) *
        (Real.sqrt (2 * Real.pi / lam ^ 3) * ε ^ (3 / 2 : ℝ)) = 1 / lam := by
      rw [hs3, mul_assoc (Real.sqrt (lam / (2 * Real.pi))),
        ← mul_assoc (ε ^ (-(3 / 2 : ℝ))), mul_comm (ε ^ (-(3 / 2 : ℝ))),
        mul_assoc (Real.sqrt (2 * Real.pi / lam ^ 3)), ← rpow_add hε]
      norm_num
      rw [← Real.sqrt_mul (by positivity),
        show (lam / (2 * Real.pi)) * (2 * Real.pi / lam ^ 3) = (1 / lam) ^ 2 by
          field_simp [hlam.ne', Real.pi_pos.ne'], Real.sqrt_sq (by positivity), one_div]
    dsimp only [J2]
    rw [integral_sub_sq_gaussKernel hlam hε uStar,
      show rhoStar * Real.sqrt (lam / (2 * Real.pi)) * (ε ^ (-(3 / 2 : ℝ)) *
          ((∫ u in Ioi (0 : ℝ), (u - uStar) ^ 2 * gaussKernel lam uStar ε u) -
            Real.sqrt (2 * Real.pi / lam ^ 3) * ε ^ (3 / 2 : ℝ))) =
        rhoStar * (Real.sqrt (lam / (2 * Real.pi)) * ε ^ (-(3 / 2 : ℝ))) *
          ((∫ u in Ioi (0 : ℝ), (u - uStar) ^ 2 * gaussKernel lam uStar ε u) -
            Real.sqrt (2 * Real.pi / lam ^ 3) * ε ^ (3 / 2 : ℝ)) by ring, ← hs3]
    linear_combination -rhoStar * hprod
  have hM_exp : IsExpSmall (fun ε ↦ M ε - rhoStar / lam) := by
    have hsub2 : IsExpSmall (fun ε ↦
        rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3)) * (J1 ε ^ 2 / J0 ε)) := by
      refine (((hJ1_exp.mul hJ1_div_J0_exp).mul_rpow (-(3 / 2 : ℝ))).const_mul
        (rhoStar * Real.sqrt (lam / (2 * Real.pi)))).congr ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hs3 := sqrt_lam_div_two_pi_eps_pow hlam hε 3
      simp only [Nat.cast_ofNat] at hs3; rw [hs3]; ring
    exact (hJ2_exp.sub hsub2).congr (Eventually.of_forall fun ε ↦ by dsimp only [M]; ring)
  have hEQ_exp : IsExpSmall EQ :=
    ((isExpSmall_mul_JQ_family hlam huStar hq_cont hq_ord
      (hJ1_div_J0_exp.mul_rpow (-(5 / 2 : ℝ)))).const_mul (-(gp / 2))).congr
      (Eventually.of_forall fun ε ↦ by dsimp only [EQ, JQ]; ring)
  let Q0 := antiderivFrom uStar q0; let Q1 := antiderivFrom uStar q1
  let ϕ₀ : ℝ → ℝ := fun u ↦ (u - uStar) * Q0 u; let ϕ₁ : ℝ → ℝ := fun u ↦ (u - uStar) * Q1 u
  have hQ0_cd : ContDiffAt ℝ 6 Q0 uStar := contDiffAt_antiderivFrom uStar hq0_cont hq0_cd
  have hQ1_cd : ContDiffAt ℝ 4 Q1 uStar := contDiffAt_antiderivFrom uStar hq1_cont hq1_cd
  have hsub_poly : IsPolyBoundedOnIoi (fun u ↦ u - uStar) uStar := by
    simpa only [pow_one] using IsPolyBoundedOnIoi.sub_pow 1 uStar
  have hϕ₀_2 : iteratedDeriv 2 ϕ₀ uStar = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDeriv_succ_sub_const_mul (hQ0_cd.of_le (by norm_num)),
      iteratedDeriv_succ_antiderivFrom uStar hq0_cont 0 uStar, iteratedDeriv_zero, hq0_0, mul_zero]
  have hϕ₀_4 : iteratedDeriv 4 ϕ₀ uStar = 8 * qCoeff D0Jet k lam rhoStar gp 0 2 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl,
      iteratedDeriv_succ_sub_const_mul (hQ0_cd.of_le (by norm_num)),
      show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ_antiderivFrom uStar hq0_cont 2 uStar, hq0_2]
    norm_num; ring
  have hϕ₁_2 : iteratedDeriv 2 ϕ₁ uStar = 2 * qCoeff D0Jet k lam rhoStar gp 1 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDeriv_succ_sub_const_mul (hQ1_cd.of_le (by norm_num)),
      iteratedDeriv_succ_antiderivFrom uStar hq1_cont 0 uStar, iteratedDeriv_zero, hq1_0]; norm_num
  have hT2_bigO : (fun ε ↦ T2 ε - (1 / (4 * lam)) * Real.sqrt (8 * Real.pi / lam ^ 3) * gp *
      (lam * qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2)) =O[𝓝[>] 0]
      id := by
    have hlap := (laplace_Ioi_rpow_neg_five_halves hlam huStar
      ((contDiffAt_id.sub contDiffAt_const).mul hQ0_cd)
      ((contDiffAt_id.sub contDiffAt_const).mul hQ1_cd) (contDiffAt_const (c := (0 : ℝ)))
      ((continuous_id.sub continuous_const).mul
        (continuous_antiderivFrom uStar hq0_cont)).aestronglyMeasurable
      ((continuous_id.sub continuous_const).mul
        (continuous_antiderivFrom uStar hq1_cont)).aestronglyMeasurable aestronglyMeasurable_const
      (hsub_poly.mul (isPolyBoundedOnIoi_antiderivFrom uStar hq0_cont hq0_poly))
      (hsub_poly.mul (isPolyBoundedOnIoi_antiderivFrom uStar hq1_cont hq1_poly))
      (IsPolyBoundedOnIoi.const 0 uStar)
      (by change (uStar - uStar) * Q0 uStar = 0; rw [sub_self, zero_mul]) hϕ₀_2
      (by change (uStar - uStar) * Q1 uStar = 0; rw [sub_self, zero_mul])).const_mul_left (gp / 2)
    let R : ℝ → ℝ → ℝ := fun ε u ↦ q ε u - (q0 u + ε * q1 u)
    let F : ℝ → ℝ → ℝ := fun ε u ↦ (u - uStar) * ∫ t in uStar..u, R ε t
    have hR_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (R ε) :=
      hq_cont.mono fun ε hε ↦ hε.sub (hq0_cont.add (hq1_cont.const_mul ε))
    have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (F ε) (volume.restrict (Ioi (0 : ℝ))) :=
      hR_cont.mono fun ε hε ↦
        ((continuous_id.sub continuous_const).mul
          (continuous_antiderivFrom uStar hε)).aestronglyMeasurable
    have hF_bd : ∃ C ≥ 0, ∃ N : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0,
        |F ε u| ≤ C * ε ^ (2 : ℝ) * |u - uStar| ^ 2 * (1 + |u - uStar| ^ N) := by
      obtain ⟨C, hC, N, hbd⟩ := intervalIntegral_abs_le_sub_mul huStar hR_cont hq_rem
      refine ⟨C, hC, N, hbd.mono fun ε hε u hu ↦ ?_⟩
      rw [show F ε u = (u - uStar) * ∫ t in uStar..u, R ε t from rfl, abs_mul, rpow_two]
      have h1 := mul_le_mul_of_nonneg_left (hε u hu) (abs_nonneg (u - uStar))
      simp only [rpow_two] at h1
      exact h1.trans_eq (by rw [sq]; ring)
    have hT2_rem := (isBigO_id_rpow_neg_five_halves_sq_sub_mul_gaussKernel hlam hF_meas
      hF_bd).const_mul_left (gp / 2)
    have hs5 : Real.sqrt (2 * Real.pi / lam ^ 5) = Real.sqrt (2 * Real.pi / lam ^ 3) / lam := by
      rw [show 2 * Real.pi / lam ^ 5 = (2 * Real.pi / lam ^ 3) / lam ^ 2 by field_simp [hlam.ne'],
        Real.sqrt_div (by positivity), Real.sqrt_sq hlam.le]
    have hs8 : Real.sqrt (8 * Real.pi / lam ^ 3) = 2 * Real.sqrt (2 * Real.pi / lam ^ 3) := by
      rw [show 8 * Real.pi / lam ^ 3 = (2 : ℝ) ^ 2 * (2 * Real.pi / lam ^ 3) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    refine (hlap.add hT2_rem).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin, hq_cont, hq_poly] with ε (hε : 0 < ε) hqc hqp
    have hi01 : IntegrableOn
        (fun u ↦ (ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * 0) * gaussKernel lam uStar ε u) (Ioi (0 : ℝ)) :=
      integrableOn_mul_gaussKernel_Ioi hlam hε
        ((((continuous_id.sub continuous_const).mul
            (continuous_antiderivFrom uStar hq0_cont)).aestronglyMeasurable.add
          (((continuous_id.sub continuous_const).mul
            (continuous_antiderivFrom uStar hq1_cont)).aestronglyMeasurable.const_mul ε)).add
          (aestronglyMeasurable_const.const_mul (ε ^ 2)))
        (((hsub_poly.mul (isPolyBoundedOnIoi_antiderivFrom uStar hq0_cont hq0_poly)).add
          ((hsub_poly.mul (isPolyBoundedOnIoi_antiderivFrom uStar hq1_cont hq1_poly)).const_mul
            ε)).add ((IsPolyBoundedOnIoi.const 0 uStar).const_mul (ε ^ 2)))
    have hiF : IntegrableOn (fun u ↦ F ε u * gaussKernel lam uStar ε u) (Ioi (0 : ℝ)) := by
      have hRc := hqc.sub (hq0_cont.add (hq1_cont.const_mul ε))
      have hRp := (hqp.sub (hq0_poly.add (hq1_poly.const_mul ε)))
      exact integrableOn_mul_gaussKernel_Ioi hlam hε
        ((continuous_id.sub continuous_const).mul
          (continuous_antiderivFrom uStar hRc)).aestronglyMeasurable
        (hsub_poly.mul (isPolyBoundedOnIoi_antiderivFrom uStar hRc hRp))
    have hT2_split : T2 ε = (gp / 2) * (ε ^ (-(5 / 2 : ℝ)) * ∫ u in Ioi (0 : ℝ),
          (ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * 0) * gaussKernel lam uStar ε u) +
        (gp / 2) * (ε ^ (-(5 / 2 : ℝ)) * ∫ u in Ioi (0 : ℝ),
          F ε u * gaussKernel lam uStar ε u) := by
      dsimp only [T2]
      rw [← mul_add, ← mul_add, ← integral_add hi01 hiF]
      congr 2; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      have hiq := hqc.intervalIntegrable (μ := volume) uStar u
      have hi0 := hq0_cont.intervalIntegrable (μ := volume) uStar u
      have hi1 := hq1_cont.intervalIntegrable (μ := volume) uStar u
      have hQR : antiderivFrom uStar (q ε) u =
          Q0 u + ε * Q1 u + ∫ t in uStar..u, R ε t := by
        simp only [antiderivFrom_def, Q0, Q1, R]
        rw [intervalIntegral.integral_sub hiq (hi0.add (hi1.const_mul ε)),
          intervalIntegral.integral_add hi0 (hi1.const_mul ε),
          intervalIntegral.integral_const_mul]; ring
      dsimp only [ϕ₀, ϕ₁, F]; rw [hQR]; ring
    change (gp / 2) * ((ε ^ (-(5 / 2 : ℝ)) *
        ∫ u in Ioi (0 : ℝ), (ϕ₀ u + ε * ϕ₁ u + ε ^ 2 * 0) * gaussKernel lam uStar ε u) -
      (Real.sqrt (2 * Real.pi / lam ^ 5) * (iteratedDeriv 4 ϕ₀ uStar / 8) +
        Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ϕ₁ uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * 0)) +
      (gp / 2) * (ε ^ (-(5 / 2 : ℝ)) * ∫ u in Ioi (0 : ℝ), F ε u * gaussKernel lam uStar ε u) =
      T2 ε - _
    rw [hT2_split, hϕ₀_4, hϕ₁_2, hs5, hs8]; field_simp [hlam.ne']; ring
  have hlin_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      4 * (lam * beta - alpha0 * gp * (lam * M ε)) * c20 ε =
        4 * lam * alpha0 * ((gpp / 4) * M ε + T2 ε + EQ ε) := by
    filter_upwards [self_mem_nhdsWithin, hc20_eq, hq_cont, hq_poly] with
      ε (hε : 0 < ε) hc hqε_cont hqε_poly
    let rBarε := exactRBar rhoStar lam uStar ε gp gpp (c20 ε) (q ε)
    let η20ε := wkbjEta20 rhoStar lam uStar ε gp gpp (c20 ε) rBarε (q ε)
    have hη_int := integrableOn_wkbjEta20_Ioi rhoStar gp gpp (c20 ε) rBarε hlam hε hqε_cont hqε_poly
    have hsub_int : IntegrableOn (fun u ↦ (u - uStar) * η20ε u) (Ioi (0 : ℝ)) :=
      integrableOn_mul_wkbjEta20_Ioi rhoStar gp gpp (c20 ε) rBarε hlam hε
        (Continuous.aestronglyMeasurable (by fun_prop)) hsub_poly hqε_cont hqε_poly
    have hu_eq : (∫ u in Ioi (0 : ℝ), u * η20ε u) = ∫ u in Ioi (0 : ℝ), (u - uStar) * η20ε u := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ show
          u * η20ε u = (u - uStar) * η20ε u + uStar * η20ε u by ring,
        integral_add hsub_int (hη_int.const_mul uStar), integral_const_mul,
        integral_wkbjEta20_exactRBar_eq_zero rhoStar gp gpp (c20 ε) hlam hε hqε_cont hqε_poly,
        mul_zero, add_zero]
    have hi1 : IntegrableOn (fun u ↦ (u - uStar) * gaussKernel lam uStar ε u) (Ioi (0 : ℝ)) := by
      simpa only [pow_one] using (integrable_sub_pow_gaussKernel hlam hε uStar 1).integrableOn
    have hi2 := (integrable_sub_pow_gaussKernel hlam hε uStar 2).integrableOn (s := Ioi (0 : ℝ))
    have hiQ : IntegrableOn
        (fun u ↦ ((u - uStar) * antiderivFrom uStar (q ε) u) * gaussKernel lam uStar ε u)
        (Ioi (0 : ℝ)) :=
      integrableOn_mul_gaussKernel_Ioi hlam hε ((continuous_id.sub continuous_const).mul
        (continuous_antiderivFrom uStar hqε_cont)).aestronglyMeasurable
        (hsub_poly.mul (isPolyBoundedOnIoi_antiderivFrom uStar hqε_cont hqε_poly))
    let a1 := (c20 ε * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3))
    let a2 := ε ^ (-(5 / 2 : ℝ)) * (gp / 2); let a3 := rBarε * Real.sqrt (lam / (2 * Real.pi * ε))
    have hi23 : IntegrableOn
        (fun u ↦ a2 * (((u - uStar) * antiderivFrom uStar (q ε) u) * gaussKernel lam uStar ε u) +
          a3 * ((u - uStar) * gaussKernel lam uStar ε u)) (Ioi (0 : ℝ)) :=
      IntegrableOn.congr_fun ((hiQ.const_mul a2).add (hi1.const_mul a3))
        (fun _ _ ↦ rfl) measurableSet_Ioi
    have hsplit : (∫ u in Ioi (0 : ℝ), (u - uStar) * η20ε u) =
        a1 * J2 ε + T2 ε + a3 * J1 ε := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ show
          (u - uStar) * η20ε u = a1 * ((u - uStar) ^ 2 * gaussKernel lam uStar ε u) +
            (a2 * (((u - uStar) * antiderivFrom uStar (q ε) u) * gaussKernel lam uStar ε u) +
              a3 * ((u - uStar) * gaussKernel lam uStar ε u)) by
          dsimp only [η20ε, a1, a2, a3]; rw [wkbjEta20_def, eta20Amp_def]; ring,
        integral_add (hi2.const_mul a1) hi23, integral_add (hiQ.const_mul a2) (hi1.const_mul a3),
        integral_const_mul, integral_const_mul, integral_const_mul]
      dsimp only [J2, T2, J1, a2]; ring
    have hs_pos : 0 < Real.sqrt (lam / (2 * Real.pi * ε)) := Real.sqrt_pos.mpr (by positivity)
    have hJ0_pos : 0 < J0 ε := integral_Ioi_gaussKernel_pos' hlam hε uStar
    have hval : a1 * J2 ε + T2 ε + a3 * J1 ε = (c20 ε * gp + gpp / 4) * M ε + T2 ε + EQ ε := by
      dsimp only [a1, a3, rBarε, M, EQ, JQ, J0, J1, J2]
      rw [exactRBar_def]; field_simp [hs_pos.ne', hJ0_pos.ne']; ring
    change beta * c20 ε = alpha0 * ∫ u in Ioi (0 : ℝ), u * η20ε u at hc
    rw [hu_eq, hsplit, hval] at hc; linear_combination 4 * lam * hc
  let D0 := 4 * (lam * beta - alpha0 * rhoStar * gp)
  have hD0_pos : 0 < D0 := c20Lead_denom_pos halpha0 hrho hgp
  let D_c : ℝ → ℝ := fun ε ↦ 4 * (lam * beta - alpha0 * gp * (lam * M ε))
  let N_c : ℝ → ℝ := fun ε ↦ 4 * lam * alpha0 * ((gpp / 4) * M ε + T2 ε + EQ ε)
  let cLead := c20Lead D0Jet k lam beta alpha0 rhoStar gp gpp
  have hDc_exp : IsExpSmall (fun ε ↦ D_c ε - D0) :=
    (hM_exp.const_mul (-4 * alpha0 * gp * lam)).congr (Eventually.of_forall fun ε ↦ by
      dsimp only [D_c, D0]; field_simp [hlam.ne']; ring)
  have hDc_half : ∀ᶠ ε in 𝓝[>] (0 : ℝ), D0 / 2 ≤ D_c ε :=
    (show Tendsto D_c (𝓝[>] (0 : ℝ)) (𝓝 D0) by simpa using hDc_exp.tendsto_zero.add_const D0
      ).eventually (Ici_mem_nhds (half_lt_self hD0_pos))
  have hNc_bigO : (fun ε ↦ N_c ε - D0 * cLead) =O[𝓝[>] (0 : ℝ)] id := by
    refine (((hM_exp.const_mul (lam * alpha0 * gpp)).isBigO_id.add
      (hT2_bigO.const_mul_left (4 * lam * alpha0))).add
      (hEQ_exp.const_mul (4 * lam * alpha0)).isBigO_id).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ε _
    have hD0_cLead : D0 * cLead =
        alpha0 * (rhoStar * gpp + Real.sqrt (8 * Real.pi / lam ^ 3) * gp *
          (lam * qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2)) := by
      dsimp only [cLead]; rw [c20Lead_def]; exact mul_div_cancel₀ _ hD0_pos.ne'
    dsimp only [N_c]; rw [hD0_cLead]; field_simp [hlam.ne']; ring
  have hDc_inv : (fun ε ↦ (D_c ε)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound (2 / D0) ?_
    filter_upwards [hDc_half] with ε hDh
    have hDc_pos : 0 < D_c ε := lt_of_lt_of_le (half_pos hD0_pos) hDh
    rw [norm_one, mul_one, Real.norm_eq_abs, abs_inv, abs_of_pos hDc_pos]
    exact ((inv_le_inv₀ hDc_pos (half_pos hD0_pos)).mpr hDh).trans_eq (by field_simp [hD0_pos.ne'])
  refine (hDc_inv.mul (hNc_bigO.sub (hDc_exp.isBigO_id.const_mul_left cLead))).congr' ?_
    (Eventually.of_forall fun x ↦ one_mul x)
  filter_upwards [hlin_ev, hDc_half] with ε hlin hDh
  have hDc_pos : 0 < D_c ε := lt_of_lt_of_le (half_pos hD0_pos) hDh
  change (D_c ε)⁻¹ * ((N_c ε - D0 * cLead) - cLead * (D_c ε - D0)) = c20 ε - cLead
  have hc_val : D_c ε * c20 ε = N_c ε := hlin
  rw [← hc_val]; field_simp [hDc_pos.ne']; ring

/-- Rigorous $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $c_{20}(\varepsilon)$
solving $\beta c_{20}(\varepsilon) = \alpha_0 \int_0^\infty u \eta_{20}(u)\,\mathrm{d}u$ with
zero-mass constant $\bar{r} = \mathrm{exactRBar}$. -/
theorem c20_laplace_isBigO {D0Jet : ℕ → ℝ} {k lam uStar beta alpha0 rhoStar gp gpp : ℝ}
    {q0 q1 c20 : ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (halpha0 : 0 < alpha0)
    (hrho : 0 < rhoStar) (hgp : gp < lam * beta / (alpha0 * rhoStar))
    (hq0_cont : Continuous q0) (hq1_cont : Continuous q1)
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hq0_cd : ContDiffAt ℝ 5 q0 uStar) (hq1_cd : ContDiffAt ℝ 3 q1 uStar)
    (hq0_0 : q0 uStar = 0)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hc20_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), beta * c20 ε =
      alpha0 * ∫ u in Ioi (0 : ℝ), u *
        wkbjEta20 rhoStar lam uStar ε gp gpp (c20 ε)
          (exactRBar rhoStar lam uStar ε gp gpp (c20 ε) (fun u' ↦ q0 u' + ε * q1 u'))
          (fun u' ↦ q0 u' + ε * q1 u') u) :
    (fun ε ↦ c20 ε - c20Lead D0Jet k lam beta alpha0 rhoStar gp gpp) =O[𝓝[>] (0 : ℝ)] id :=
  c20_laplace_family_isBigO (q := fun ε u' ↦ q0 u' + ε * q1 u') hlam huStar halpha0 hrho hgp
    (Eventually.of_forall fun ε ↦ hq0_cont.add (hq1_cont.const_mul ε))
    hq0_cont hq1_cont hq0_poly hq1_poly hq0_cd hq1_cd
    (by simpa only [sub_self] using IsPolyBoundedOrderOnIoi.zero uStar 2)
    hq0_0 hq0_2 hq1_0 hc20_eq

end Papers.arxiv_2510_20781
