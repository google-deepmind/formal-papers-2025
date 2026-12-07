module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls", arXiv:2502.09136 (v2),
   https://arxiv.org/abs/2502.09136v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 2: Renormalization Group Perturbation Expansion for the Anharmonic Oscillator

Formalizes Section 2 of *Oscillons from $Q$-balls* (`arXiv:2502.09136v2`, Eqs. 228–320): the
quartic anharmonic oscillator `\ddot{y} + y + y^3 = 0`, energy conservation and global a priori
bounds, regularized secular inverse, `\varepsilon^1`/`\varepsilon^3` perturbation hierarchy,
bare solution `y_B`, dressed amplitude renormalization group equation `A(\tau)`, bounded
renormalized approximation `y_R`, its uniform `O(|R|^5)` ODE residual, and explicit
counterexamples to the two typographical errata in Eqs. (307)–(309) and line 319.

## Main declarations

* `Papers.arxiv_2502_09136.anharmonicEnergy`: conserved mechanical energy
  `E(y, \dot{y}) = \frac{1}{2}\dot{y}^2 + \frac{1}{2}y^2 + \frac{1}{4}y^4` (Eq. 269).
* `Papers.arxiv_2502_09136.anharmonicEnergy_const`: conservation along any `C^2` solution
  of `\ddot{y} + y + y^3 = 0`.
* `Papers.arxiv_2502_09136.anharmonic_bound_of_energy`: sharp energy-shell bound
  `y(t)^2 + \frac{1}{2}y(t)^4 \le 2E` (Eq. 271).
* `Papers.arxiv_2502_09136.secularOscInv`, `Papers.arxiv_2502_09136.secularOscInv_eq`:
  regularized inverse `(-\frac{i}{2}(t - t_0)\exp(i t))` of `\partial_t^2 + 1` (Eq. 256).
* `Papers.arxiv_2502_09136.anharmonicBareSol`,
  `Papers.arxiv_2502_09136.anharmonicBareSol_ode_residual`: exact ODE residual of `y_B`
  exhibiting `\varepsilon^1` and `\varepsilon^3` cancellation up to `O(\varepsilon^5)`
  (Eq. 261), plus `anharmonicBareSol_renorm_subst` (Eqs. 276–280) and RG derivation
  `anharmonic_rg_scale_invariance` (Eqs. 297, 303).
* `Papers.arxiv_2502_09136.anharmonicDressedAmp`,
  `Papers.arxiv_2502_09136.anharmonicDressedAmp_rgEq`: exact RG ODE `\partial_\tau A =
  \frac{3i}{2}\varepsilon^2 A |A|^2` (Eq. 303).
* `Papers.arxiv_2502_09136.anharmonicRenormSol`,
  `Papers.arxiv_2502_09136.anharmonicRenormSol_bound`,
  `Papers.arxiv_2502_09136.anharmonicRenormSol_residual_bound`: renormalized solution `y_R`
  (Eq. 313), global uniform bound `|y_R(t)| \le 2|R| + |R|^3/4`, uniform `O(|R|^5)`
  residual bound `|\ddot{y}_R + y_R + y_R^3| \le 21 |R|^5` for `|R| \le 1`, and time-dependent
  `O(|R|^5)` expansion match `anharmonic_bare_renorm_match` (line 319).
* `Papers.arxiv_2502_09136.erratum_complex_R_counterexample`,
  `Papers.arxiv_2502_09136.erratum_A0_factor_two_counterexample`: verified counterexamples to
  Eqs. (307)–(309) and line 319.

## Source correspondence

* `RG_oscillon_long_v9.tex` (`arXiv:2502.09136v2`), Section 2, Eqs. (228)–(320).

## Formalization Notes

* Eqs. (307)–(309): `\exp(i \frac{3 R^2}{2}\varepsilon^2\tau)` requires `|R|^2` rather than `R^2`
  when `R \in \mathbb{C}` has `R^2 \notin \mathbb{R}`.
* Line 319: matching `y_R` to `y_B` up to `O(R^3)` requires `A_0 = R` (not `A_0 = 2R`).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2502_09136

private lemma deriv_ofReal_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) (t : ℝ) :
    HasDerivAt (fun s ↦ (f s : ℂ)) ((deriv f t : ℝ) : ℂ) t :=
  have hfd : HasDerivAt f (deriv f t) t := (hf t).hasDerivAt
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hfd).congr_deriv (by simp)

/-! ### 1. Energy Conservation and Global A Priori Bound (Eqs. 228, 269, 271) -/

section EnergyAndBound

/-- Mechanical energy `E = \frac{1}{2}\dot{y}^2 + \frac{1}{2}y^2 + \frac{1}{4}y^4` of the
quartic anharmonic oscillator `\ddot{y} + y + y^3 = 0` (Eq. 269). -/
def anharmonicEnergy (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (deriv y t) ^ 2 + (1 / 2 : ℝ) * (y t) ^ 2 + (1 / 4 : ℝ) * (y t) ^ 4

theorem anharmonicEnergy_def (y : ℝ → ℝ) (t : ℝ) :
    anharmonicEnergy y t =
      (1 / 2 : ℝ) * (deriv y t) ^ 2 + (1 / 2 : ℝ) * (y t) ^ 2 + (1 / 4 : ℝ) * (y t) ^ 4 := rfl

@[simp]
theorem anharmonicEnergy_apply (y : ℝ → ℝ) (t : ℝ) :
    anharmonicEnergy y t =
      (1 / 2 : ℝ) * (deriv y t) ^ 2 + (1 / 2 : ℝ) * (y t) ^ 2 + (1 / 4 : ℝ) * (y t) ^ 4 := rfl

/-- Derivative of `anharmonicEnergy y` along any `C^2` path `y`:
`\frac{dE}{dt} = \dot{y}(\ddot{y} + y + y^3)`. -/
theorem hasDerivAt_anharmonicEnergy {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (t : ℝ) :
    HasDerivAt (anharmonicEnergy y)
      (deriv y t * (deriv (deriv y) t + y t + (y t) ^ 3)) t := by
  have hy1 : Differentiable ℝ y :=
    (hy.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiable (by norm_num)
  have hy2 : Differentiable ℝ (deriv y) := hy.differentiable_deriv_two
  have hd1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (deriv y s) ^ 2)
      ((1 / 2 : ℝ) * (2 * deriv y t * deriv (deriv y) t)) t := by
    have hp := (hy2 t).hasDerivAt.pow 2
    simpa [mul_assoc] using hp.const_mul (1 / 2 : ℝ)
  have hd2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (y s) ^ 2)
      ((1 / 2 : ℝ) * (2 * y t * deriv y t)) t := by
    have hp := (hy1 t).hasDerivAt.pow 2
    simpa [mul_assoc] using hp.const_mul (1 / 2 : ℝ)
  have hd4 : HasDerivAt (fun s ↦ (1 / 4 : ℝ) * (y s) ^ 4)
      ((1 / 2 : ℝ) * (2 * (y t) ^ 3 * deriv y t)) t := by
    have hp := (hy1 t).hasDerivAt.pow 4
    refine (hp.const_mul (1 / 4 : ℝ)).congr_deriv ?_; ring
  have hsum := (hd1.add hd2).add hd4
  refine hsum.congr_deriv ?_
  ring

/-- Along any `C^2` solution of `\ddot{y} + y + y^3 = 0` (Eq. 228), energy is conserved
(`E(t) = E(t_0)` for all `t, t_0 \in ℝ`). -/
theorem anharmonicEnergy_const {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hode : ∀ t, deriv (deriv y) t + y t + (y t) ^ 3 = 0) (t t₀ : ℝ) :
    anharmonicEnergy y t = anharmonicEnergy y t₀ := by
  have hdiff : ∀ s, HasDerivAt (anharmonicEnergy y) 0 s := fun s ↦ by
    have h := hasDerivAt_anharmonicEnergy hy s
    rw [hode s, mul_zero] at h
    exact h
  exact is_const_of_deriv_eq_zero (fun s ↦ (hdiff s).differentiableAt)
    (fun s ↦ (hdiff s).deriv) t t₀

/-- Sharp energy-shell inequality (Eq. 271): `y(t)^2 + \frac{1}{2}y(t)^4 \le 2 E(t)`,
with equality iff `\dot{y}(t) = 0`. -/
theorem anharmonic_bound_of_energy {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hode : ∀ t, deriv (deriv y) t + y t + (y t) ^ 3 = 0) (t₀ t : ℝ) :
    (y t) ^ 2 + (1 / 2 : ℝ) * (y t) ^ 4 ≤ 2 * anharmonicEnergy y t₀ := by
  rw [← anharmonicEnergy_const hy hode t t₀, anharmonicEnergy_apply]
  have hsq : 0 ≤ (deriv y t) ^ 2 := sq_nonneg _
  linarith

theorem anharmonic_strict_bound_of_nonzero_vel {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hode : ∀ t, deriv (deriv y) t + y t + (y t) ^ 3 = 0) {t₀ t : ℝ} (hv : deriv y t ≠ 0) :
    (y t) ^ 2 + (1 / 2 : ℝ) * (y t) ^ 4 < 2 * anharmonicEnergy y t₀ := by
  rw [← anharmonicEnergy_const hy hode t t₀, anharmonicEnergy_apply]
  have hsq : 0 < (deriv y t) ^ 2 := sq_pos_of_ne_zero hv
  linarith

theorem anharmonic_abs_bound_of_energy {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hode : ∀ t, deriv (deriv y) t + y t + (y t) ^ 3 = 0) (t₀ t : ℝ) :
    |y t| ≤ Real.sqrt (2 * anharmonicEnergy y t₀) := by
  have hb := anharmonic_bound_of_energy hy hode t₀ t
  have h4 : 0 ≤ (1 / 2 : ℝ) * (y t) ^ 4 := by positivity
  have hy2 : (y t) ^ 2 ≤ 2 * anharmonicEnergy y t₀ := by linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hy2

end EnergyAndBound

/-! ### 2. Regularized Secular Inverse and Perturbation Hierarchy (Eqs. 235–264) -/

section BareExpansion

/-- Regularized secular particular solution `-\frac{i}{2}(t - t_0)\exp(i t)` inverting
`\partial_t^2 + 1` on the resonant mode `\exp(i t)` (Eq. 256). -/
def secularOscInv (t₀ t : ℝ) : ℂ :=
  -(Complex.I / 2) * ((t - t₀ : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))

theorem secularOscInv_def (t₀ t : ℝ) :
    secularOscInv t₀ t =
      -(Complex.I / 2) * ((t - t₀ : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := rfl

@[simp]
theorem secularOscInv_apply (t₀ t : ℝ) :
    secularOscInv t₀ t =
      -(Complex.I / 2) * ((t - t₀ : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := rfl

private lemma hasDerivAt_cexp_it (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
  have h : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul
      Complex.I
  simpa [mul_comm] using h.cexp

private lemma hasDerivAt_cexp_it_mul (k : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (s : ℂ)))
      ((k : ℂ) * Complex.I * Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))) t := by
  have h : HasDerivAt (fun s : ℝ ↦ (k : ℂ) * Complex.I * (s : ℂ)) ((k : ℂ) * Complex.I) t := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul
      ((k : ℂ) * Complex.I)
  simpa [mul_comm] using h.cexp

/-- Direct verification of Eq. (256):
`(\partial_t^2 + 1)(-\frac{i}{2}(t - t_0)\exp(i t)) = \exp(i t)`. -/
theorem secularOscInv_eq (t₀ t : ℝ) :
    deriv (deriv (secularOscInv t₀)) t + secularOscInv t₀ t =
      Complex.exp (Complex.I * (t : ℂ)) := by
  have hlin (s : ℝ) : HasDerivAt (fun u : ℝ ↦ -(Complex.I / 2) * ((u - t₀ : ℝ) : ℂ))
      (-(Complex.I / 2)) s := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
    have hs : HasDerivAt (fun u : ℝ ↦ ((u - t₀ : ℝ) : ℂ)) 1 s :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).congr_deriv (by simp)
    simpa using hs.const_mul (-(Complex.I / 2))
  have hfun : secularOscInv t₀ =
      fun s ↦ (-(Complex.I / 2) * ((s - t₀ : ℝ) : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) := by
    ext s; simp [secularOscInv_apply]
  have hd1 (s : ℝ) : HasDerivAt (secularOscInv t₀)
      (-(Complex.I / 2) * Complex.exp (Complex.I * (s : ℂ)) +
        -(Complex.I / 2) * ((s - t₀ : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * (s : ℂ))))
      s := by
    rw [hfun]
    exact ((hlin s).mul (hasDerivAt_cexp_it s)).congr_deriv (by ring)
  have hderiv : deriv (secularOscInv t₀) = fun s : ℝ ↦
      (-(Complex.I / 2) + (1 / 2 : ℂ) * ((s - t₀ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (s : ℂ)) := by
    ext s
    rw [(hd1 s).deriv]
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    rw [hi2]
    ring
  rw [hderiv]
  have hd2_left : HasDerivAt (fun s : ℝ ↦ -(Complex.I / 2) + (1 / 2 : ℂ) * ((s - t₀ : ℝ) : ℂ))
      (1 / 2 : ℂ) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    have hs : HasDerivAt (fun u : ℝ ↦ ((u - t₀ : ℝ) : ℂ)) 1 t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).congr_deriv (by simp)
    simpa using (hs.const_mul (1 / 2 : ℂ)).const_add (-(Complex.I / 2))
  have hd2' : deriv (fun s ↦ (-(Complex.I / 2) + (1 / 2 : ℂ) * ((s - t₀ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (s : ℂ))) t =
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (t : ℂ)) +
        (-(Complex.I / 2) + (1 / 2 : ℂ) * ((t - t₀ : ℝ) : ℂ)) *
          (Complex.I * Complex.exp (Complex.I * (t : ℂ))) :=
    (hd2_left.mul (hasDerivAt_cexp_it t)).deriv
  rw [hd2', secularOscInv_apply]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hi2]
  ring

/-- Complex part of the first-order bare mode `A_0 \exp(i t)` (Eq. 244). -/
def anharmonicY1C (A₀ : ℂ) (t : ℝ) : ℂ :=
  A₀ * Complex.exp (Complex.I * (t : ℂ))

/-- Real first-order solution `y_1(t) = A_0 \exp(i t) + \overline{A_0}\exp(-i t)` (Eq. 244). -/
def anharmonicY1 (A₀ : ℂ) (t : ℝ) : ℝ :=
  (anharmonicY1C A₀ t + star (anharmonicY1C A₀ t)).re

/-- Complex part of the third-order bare correction
`\frac{1}{8} A_0^3 \exp(3 i t) + \frac{3 i}{2}(t - t_0) A_0 |A_0|^2 \exp(i t)` (Eq. 261). -/
def anharmonicY3C (A₀ : ℂ) (t₀ t : ℝ) : ℂ :=
  (1 / 8 : ℂ) * A₀ ^ 3 * Complex.exp (3 * Complex.I * (t : ℂ)) +
    (3 * Complex.I / 2) * ((t - t₀ : ℝ) : ℂ) * A₀ * (Complex.normSq A₀ : ℂ) *
      Complex.exp (Complex.I * (t : ℂ))

/-- Real third-order bare correction `y_3(t) = y_{3,\mathbb{C}}(t) + \text{c.c.}` (Eq. 261). -/
def anharmonicY3 (A₀ : ℂ) (t₀ t : ℝ) : ℝ :=
  (anharmonicY3C A₀ t₀ t + star (anharmonicY3C A₀ t₀ t)).re

/-- Bare perturbation solution `y_B(t) = \varepsilon y_1(t) + \varepsilon^3 y_3(t)` (Eq. 261). -/
def anharmonicBareSol (ε : ℝ) (A₀ : ℂ) (t₀ t : ℝ) : ℝ :=
  ε * anharmonicY1 A₀ t + ε ^ 3 * anharmonicY3 A₀ t₀ t

@[simp]
theorem anharmonicY1_ofReal_add (A₀ : ℂ) (t : ℝ) :
    ((anharmonicY1 A₀ t : ℝ) : ℂ) = anharmonicY1C A₀ t + star (anharmonicY1C A₀ t) :=
  Complex.ext (by simp [anharmonicY1]) (by simp [anharmonicY1])

@[simp]
theorem anharmonicY3_ofReal_add (A₀ : ℂ) (t₀ t : ℝ) :
    ((anharmonicY3 A₀ t₀ t : ℝ) : ℂ) = anharmonicY3C A₀ t₀ t + star (anharmonicY3C A₀ t₀ t) :=
  Complex.ext (by simp [anharmonicY3]) (by simp [anharmonicY3])

private lemma cexp_it_star (k : ℤ) (t : ℝ) :
    star (Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))) =
      Complex.exp ((-(k : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
  have hc : (starRingEnd ℂ) ((k : ℂ) * Complex.I * (t : ℂ)) =
      (-(k : ℤ) : ℂ) * Complex.I * (t : ℂ) := by
    simp [mul_comm, mul_left_comm]
  change (starRingEnd ℂ) (Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))) = _
  rw [← Complex.exp_conj, hc]

private lemma cexp_it_mul_cexp_it (a b : ℤ) (t : ℝ) :
    Complex.exp ((a : ℂ) * Complex.I * (t : ℂ)) * Complex.exp ((b : ℂ) * Complex.I * (t : ℂ)) =
      Complex.exp (((a + b : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Harmonic decomposition of `-y_1^3` into `3 i t`, `i t`, `-i t`, `-3 i t` modes (Eq. 250). -/
theorem neg_anharmonicY1_cube (A₀ : ℂ) (t : ℝ) :
    -((anharmonicY1 A₀ t : ℝ) : ℂ) ^ 3 =
      -A₀ ^ 3 * Complex.exp (3 * Complex.I * (t : ℂ)) -
        3 * A₀ * (Complex.normSq A₀ : ℂ) * Complex.exp (Complex.I * (t : ℂ)) -
        star A₀ ^ 3 * Complex.exp ((-3 : ℤ) * Complex.I * (t : ℂ)) -
        3 * star A₀ * (Complex.normSq A₀ : ℂ) * Complex.exp ((-1 : ℤ) * Complex.I * (t : ℂ)) := by
  rw [anharmonicY1_ofReal_add]
  simp only [anharmonicY1C]
  have hstar : star (A₀ * Complex.exp (Complex.I * (t : ℂ))) =
      star A₀ * Complex.exp ((-1 : ℤ) * Complex.I * (t : ℂ)) := by
    have h1 := cexp_it_star 1 t
    simpa [star_mul, mul_comm] using congrArg (star A₀ * ·) h1
  rw [hstar]
  have hn : A₀ * star A₀ = (Complex.normSq A₀ : ℂ) := by
    change A₀ * starRingEnd ℂ A₀ = (Complex.normSq A₀ : ℂ)
    exact Complex.mul_conj A₀
  have h3 : Complex.exp (Complex.I * (t : ℂ)) ^ 3 = Complex.exp (3 * Complex.I * (t : ℂ)) := by
    rw [pow_three, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have hm3 : Complex.exp ((-1 : ℤ) * Complex.I * (t : ℂ)) ^ 3 =
      Complex.exp ((-3 : ℤ) * Complex.I * (t : ℂ)) := by
    rw [pow_three, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h1m1 : Complex.exp (Complex.I * (t : ℂ)) * Complex.exp ((-1 : ℤ) * Complex.I * (t : ℂ)) =
      1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast; ring
  calc
    -((A₀ * Complex.exp (Complex.I * (t : ℂ)) +
        star A₀ * Complex.exp ((-1 : ℤ) * Complex.I * (t : ℂ))) ^ 3)
      = -(A₀ ^ 3 * (Complex.exp (Complex.I * (t : ℂ)) ^ 3)) -
          3 * A₀ * (A₀ * star A₀) *
            (Complex.exp (Complex.I * (t : ℂ)) * Complex.exp ((-1 : ℤ) * Complex.I * (t : ℂ))) *
            Complex.exp (Complex.I * (t : ℂ)) -
          star A₀ ^ 3 * (Complex.exp ((-1 : ℤ) * Complex.I * (t : ℂ)) ^ 3) -
          3 * star A₀ * (A₀ * star A₀) *
            (Complex.exp (Complex.I * (t : ℂ)) * Complex.exp ((-1 : ℤ) * Complex.I * (t : ℂ))) *
            Complex.exp ((-1 : ℤ) * Complex.I * (t : ℂ)) := by ring
    _ = -A₀ ^ 3 * Complex.exp (3 * Complex.I * (t : ℂ)) -
          3 * A₀ * (Complex.normSq A₀ : ℂ) * Complex.exp (Complex.I * (t : ℂ)) -
          star A₀ ^ 3 * Complex.exp ((-3 : ℤ) * Complex.I * (t : ℂ)) -
          3 * star A₀ * (Complex.normSq A₀ : ℂ) *
            Complex.exp ((-1 : ℤ) * Complex.I * (t : ℂ)) := by
        rw [h3, hm3, h1m1, hn]; ring

/-- Exact first-order ODE identity `(\partial_t^2 + 1) y_1 = 0` (Eq. 236). -/
theorem anharmonicY1_ode (A₀ : ℂ) (t : ℝ) :
    deriv (deriv (anharmonicY1 A₀)) t + anharmonicY1 A₀ t = 0 := by
  have hyC (s : ℝ) : HasDerivAt (anharmonicY1C A₀) (Complex.I * anharmonicY1C A₀ s) s := by
    have hd := (hasDerivAt_cexp_it s).const_mul A₀
    refine hd.congr_deriv ?_
    simp [anharmonicY1C]; ring
  have h1C : deriv (anharmonicY1C A₀) = fun s ↦ Complex.I * anharmonicY1C A₀ s := by
    ext s; exact (hyC s).deriv
  have hcont : ContDiff ℝ 2 (anharmonicY1 A₀) := by
    have hc : ContDiff ℝ 2 (anharmonicY1C A₀) :=
      contDiff_const.mul (Complex.contDiff_exp.comp
        (contDiff_const.mul Complex.ofRealCLM.contDiff))
    exact Complex.reCLM.contDiff.comp
      (hc.add (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hc))
  have hdif : Differentiable ℝ (fun s : ℝ ↦ anharmonicY1 A₀ s) :=
    (hcont.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiable (by norm_num)
  have hdif1 : Differentiable ℝ (deriv (fun s : ℝ ↦ anharmonicY1 A₀ s)) :=
    hcont.differentiable_deriv_two
  have hdr : deriv (fun s : ℝ ↦ ((anharmonicY1 A₀ s : ℝ) : ℂ)) =
      fun s ↦ ((deriv (fun u : ℝ ↦ anharmonicY1 A₀ u) s : ℝ) : ℂ) := by
    ext s; exact (deriv_ofReal_comp hdif s).deriv
  have hddr : deriv (deriv (fun s : ℝ ↦ ((anharmonicY1 A₀ s : ℝ) : ℂ))) t =
      ((deriv (deriv (fun u : ℝ ↦ anharmonicY1 A₀ u)) t : ℝ) : ℂ) := by
    rw [hdr]
    exact (deriv_ofReal_comp hdif1 t).deriv
  have hsum : (fun s ↦ ((anharmonicY1 A₀ s : ℝ) : ℂ)) =
      fun s ↦ anharmonicY1C A₀ s + star (anharmonicY1C A₀ s) := by
    ext s; exact anharmonicY1_ofReal_add A₀ s
  have hds : deriv (fun s ↦ anharmonicY1C A₀ s + star (anharmonicY1C A₀ s)) =
      fun s ↦ Complex.I * anharmonicY1C A₀ s + star (Complex.I * anharmonicY1C A₀ s) := by
    ext s
    have hconj := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s (hyC s)
    exact ((hyC s).add hconj).deriv
  have hdds : deriv (deriv (fun s ↦ anharmonicY1C A₀ s + star (anharmonicY1C A₀ s))) t =
      -anharmonicY1C A₀ t - star (anharmonicY1C A₀ t) := by
    rw [hds]
    have h1 := (hyC t).const_mul Complex.I
    have h2 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h1
    have hd12 : deriv (fun s ↦ Complex.I * anharmonicY1C A₀ s +
        star (Complex.I * anharmonicY1C A₀ s)) t =
        Complex.I * (Complex.I * anharmonicY1C A₀ t) +
          Complex.conjCLE (Complex.I * (Complex.I * anharmonicY1C A₀ t)) :=
      (h1.add h2).deriv
    rw [hd12]
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    simp only [Complex.conjCLE_apply, map_mul, Complex.conj_I]
    calc
      Complex.I * (Complex.I * anharmonicY1C A₀ t) +
          (-Complex.I) * ((-Complex.I) * (starRingEnd ℂ) (anharmonicY1C A₀ t))
        = (Complex.I ^ 2) * anharmonicY1C A₀ t +
            (Complex.I ^ 2) * (starRingEnd ℂ) (anharmonicY1C A₀ t) := by ring
      _ = -anharmonicY1C A₀ t - star (anharmonicY1C A₀ t) := by
          rw [hi2]; change (-1) * _ + (-1) * star _ = _; ring
  have hfin : ((deriv (deriv (anharmonicY1 A₀)) t + anharmonicY1 A₀ t : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_add, ← hddr, hsum, hdds, anharmonicY1_ofReal_add]
    ring
  exact Complex.ofReal_injective (by simpa using hfin)

/-- Exact third-order ODE identity `(\partial_t^2 + 1) y_3 = -y_1^3` (Eq. 238, 250). -/
theorem anharmonicY3_ode (A₀ : ℂ) (t₀ t : ℝ) :
    deriv (deriv (anharmonicY3 A₀ t₀)) t + anharmonicY3 A₀ t₀ t = -(anharmonicY1 A₀ t) ^ 3 := by
  let f3 (s : ℝ) : ℂ := (1 / 8 : ℂ) * A₀ ^ 3 * Complex.exp (3 * Complex.I * (s : ℂ))
  let c0 : ℂ := -3 * A₀ * (Complex.normSq A₀ : ℂ)
  have hf3_1 (s : ℝ) : HasDerivAt f3 (3 * Complex.I * f3 s) s := by
    have hd := (hasDerivAt_cexp_it_mul 3 s).const_mul ((1 / 8 : ℂ) * A₀ ^ 3)
    refine hd.congr_deriv ?_
    simp [f3]; ring
  have hf3_d1 : deriv f3 = fun s ↦ 3 * Complex.I * f3 s := by
    ext s; exact (hf3_1 s).deriv
  have hf3_d2 (s : ℝ) : HasDerivAt (deriv f3) (-9 * f3 s) s := by
    rw [hf3_d1]
    have hd := (hf3_1 s).const_mul (3 * Complex.I)
    refine hd.congr_deriv ?_
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      3 * Complex.I * (3 * Complex.I * f3 s) = 9 * (Complex.I ^ 2) * f3 s := by ring
      _ = -9 * f3 s := by rw [hi2]; ring
  have hY3C_eq : anharmonicY3C A₀ t₀ = fun s ↦ f3 s + c0 * secularOscInv t₀ s := by
    ext s
    simp only [anharmonicY3C, f3, c0, secularOscInv_apply]
    ring
  have hsec_cont : ContDiff ℝ 2 (secularOscInv t₀) := by
    have h1 : ContDiff ℝ 2 (fun s : ℝ ↦ -(Complex.I / 2) * ((s - t₀ : ℝ) : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const))
    have h2 : ContDiff ℝ 2 (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) :=
      Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
    exact h1.mul h2
  have hf3_cont : ContDiff ℝ 2 f3 :=
    contDiff_const.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have hY3C_cont : ContDiff ℝ 2 (anharmonicY3C A₀ t₀) := by
    rw [hY3C_eq]
    exact hf3_cont.add (contDiff_const.mul hsec_cont)
  have hsec_d2 : deriv (deriv (secularOscInv t₀)) t + secularOscInv t₀ t =
      Complex.exp (Complex.I * (t : ℂ)) := secularOscInv_eq t₀ t
  have hsec1 : Differentiable ℝ (secularOscInv t₀) := hsec_cont.differentiable (by decide)
  have hsec2 : Differentiable ℝ (deriv (secularOscInv t₀)) := hsec_cont.differentiable_deriv_two
  have hf3_dif1 : Differentiable ℝ f3 := hf3_cont.differentiable (by decide)
  have hf3_dif2 : Differentiable ℝ (deriv f3) := hf3_cont.differentiable_deriv_two
  have hY3C_d1 : deriv (anharmonicY3C A₀ t₀) =
      fun s ↦ deriv f3 s + c0 * deriv (secularOscInv t₀) s := by
    ext s
    rw [hY3C_eq]
    have h1 := (hf3_dif1 s).hasDerivAt
    have h2 := (hsec1 s).hasDerivAt.const_mul c0
    exact (h1.add h2).deriv
  have hY3C_ode : deriv (deriv (anharmonicY3C A₀ t₀)) t + anharmonicY3C A₀ t₀ t =
      -A₀ ^ 3 * Complex.exp (3 * Complex.I * (t : ℂ)) -
        3 * A₀ * (Complex.normSq A₀ : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := by
    have hd2 : deriv (deriv (anharmonicY3C A₀ t₀)) t =
        deriv (deriv f3) t + c0 * deriv (deriv (secularOscInv t₀)) t := by
      rw [hY3C_d1]
      have h1 := (hf3_dif2 t).hasDerivAt
      have h2 := (hsec2 t).hasDerivAt.const_mul c0
      exact (h1.add h2).deriv
    rw [hd2, hY3C_eq, (hf3_d2 t).deriv]
    calc
      -9 * f3 t + c0 * deriv (deriv (secularOscInv t₀)) t + (f3 t + c0 * secularOscInv t₀ t)
        = -8 * f3 t + c0 * (deriv (deriv (secularOscInv t₀)) t + secularOscInv t₀ t) := by ring
      _ = -8 * f3 t + c0 * Complex.exp (Complex.I * (t : ℂ)) := by rw [hsec_d2]
      _ = -A₀ ^ 3 * Complex.exp (3 * Complex.I * (t : ℂ)) -
            3 * A₀ * (Complex.normSq A₀ : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := by
          simp only [f3, c0]; ring
  have hY3C_dif1 : Differentiable ℝ (anharmonicY3C A₀ t₀) := hY3C_cont.differentiable (by decide)
  have hY3C_dif2 : Differentiable ℝ (deriv (anharmonicY3C A₀ t₀)) :=
    hY3C_cont.differentiable_deriv_two
  have hY3_cont : ContDiff ℝ 2 (anharmonicY3 A₀ t₀) :=
    Complex.reCLM.contDiff.comp
      (hY3C_cont.add (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hY3C_cont))
  have hY3_dif1 : Differentiable ℝ (anharmonicY3 A₀ t₀) := hY3_cont.differentiable (by decide)
  have hY3_dif2 : Differentiable ℝ (deriv (anharmonicY3 A₀ t₀)) := hY3_cont.differentiable_deriv_two
  have hdr : deriv (fun s ↦ ((anharmonicY3 A₀ t₀ s : ℝ) : ℂ)) =
      fun s ↦ ((deriv (anharmonicY3 A₀ t₀) s : ℝ) : ℂ) := by
    ext s; exact (deriv_ofReal_comp hY3_dif1 s).deriv
  have hddr : deriv (deriv (fun s ↦ ((anharmonicY3 A₀ t₀ s : ℝ) : ℂ))) t =
      ((deriv (deriv (anharmonicY3 A₀ t₀)) t : ℝ) : ℂ) := by
    rw [hdr]; exact (deriv_ofReal_comp hY3_dif2 t).deriv
  have hsum : (fun s ↦ ((anharmonicY3 A₀ t₀ s : ℝ) : ℂ)) =
      fun s ↦ anharmonicY3C A₀ t₀ s + star (anharmonicY3C A₀ t₀ s) := by
    ext s; exact anharmonicY3_ofReal_add A₀ t₀ s
  have hconj_d1 (s : ℝ) : HasDerivAt (fun u ↦ star (anharmonicY3C A₀ t₀ u))
      (star (deriv (anharmonicY3C A₀ t₀) s)) s :=
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s (hY3C_dif1 s).hasDerivAt).congr_deriv (by simp)
  have hconj_d2 : HasDerivAt (fun u ↦ star (deriv (anharmonicY3C A₀ t₀) u))
      (star (deriv (deriv (anharmonicY3C A₀ t₀)) t)) t :=
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hY3C_dif2 t).hasDerivAt).congr_deriv (by simp)
  have hd_sum : deriv (fun s ↦ ((anharmonicY3 A₀ t₀ s : ℝ) : ℂ)) =
      fun s ↦ deriv (anharmonicY3C A₀ t₀) s + star (deriv (anharmonicY3C A₀ t₀) s) := by
    ext s
    rw [hsum]
    exact ((hY3C_dif1 s).hasDerivAt.add (hconj_d1 s)).deriv
  have hdd_sum : deriv (deriv (fun s ↦ ((anharmonicY3 A₀ t₀ s : ℝ) : ℂ))) t =
      deriv (deriv (anharmonicY3C A₀ t₀)) t + star (deriv (deriv (anharmonicY3C A₀ t₀)) t) := by
    rw [hd_sum]
    exact ((hY3C_dif2 t).hasDerivAt.add hconj_d2).deriv
  have hstar_rhs : star (-A₀ ^ 3 * Complex.exp (3 * Complex.I * (t : ℂ)) -
      3 * A₀ * (Complex.normSq A₀ : ℂ) * Complex.exp (Complex.I * (t : ℂ))) =
      -star A₀ ^ 3 * Complex.exp ((-3 : ℤ) * Complex.I * (t : ℂ)) -
        3 * star A₀ * (Complex.normSq A₀ : ℂ) * Complex.exp ((-1 : ℤ) * Complex.I * (t : ℂ)) := by
    have hns : star ((Complex.normSq A₀ : ℂ)) = (Complex.normSq A₀ : ℂ) := by simp
    have h3s := cexp_it_star 3 t
    have h1s := cexp_it_star 1 t
    simp only [star_sub, star_neg, star_mul, star_pow, star_ofNat, hns]
    rw [show (star (Complex.exp (3 * Complex.I * (t : ℂ)))) =
        Complex.exp ((-3 : ℤ) * Complex.I * (t : ℂ)) by simpa using h3s]
    rw [show (star (Complex.exp (Complex.I * (t : ℂ)))) =
        Complex.exp ((-1 : ℤ) * Complex.I * (t : ℂ)) by simpa using h1s]
    ring
  have hfin : ((deriv (deriv (anharmonicY3 A₀ t₀)) t + anharmonicY3 A₀ t₀ t : ℝ) : ℂ) =
      ((-(anharmonicY1 A₀ t) ^ 3 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, ← hddr, hdd_sum, anharmonicY3_ofReal_add]
    have hadd_ode :
        (deriv (deriv (anharmonicY3C A₀ t₀)) t + anharmonicY3C A₀ t₀ t) +
          star (deriv (deriv (anharmonicY3C A₀ t₀)) t + anharmonicY3C A₀ t₀ t) =
        (-A₀ ^ 3 * Complex.exp (3 * Complex.I * (t : ℂ)) -
          3 * A₀ * (Complex.normSq A₀ : ℂ) * Complex.exp (Complex.I * (t : ℂ))) +
        star (-A₀ ^ 3 * Complex.exp (3 * Complex.I * (t : ℂ)) -
          3 * A₀ * (Complex.normSq A₀ : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
      rw [hY3C_ode]
    rw [hstar_rhs] at hadd_ode
    have hcube := neg_anharmonicY1_cube A₀ t
    simp only [Complex.ofReal_neg, Complex.ofReal_pow]
    calc
      deriv (deriv (anharmonicY3C A₀ t₀)) t + star (deriv (deriv (anharmonicY3C A₀ t₀)) t) +
          (anharmonicY3C A₀ t₀ t + star (anharmonicY3C A₀ t₀ t))
        = (deriv (deriv (anharmonicY3C A₀ t₀)) t + anharmonicY3C A₀ t₀ t) +
            star (deriv (deriv (anharmonicY3C A₀ t₀)) t + anharmonicY3C A₀ t₀ t) := by
          simp only [star_add]; ring
      _ = -((anharmonicY1 A₀ t : ℝ) : ℂ) ^ 3 := by
          rw [hadd_ode, hcube]; ring
  exact Complex.ofReal_injective hfin

/-- Exact ODE residual of the bare solution `y_B` (Eq. 261): all `O(\varepsilon)` and
`O(\varepsilon^3)` terms cancel identically, leaving only `O(\varepsilon^5)` nonlinear terms. -/
theorem anharmonicBareSol_ode_residual (ε : ℝ) (A₀ : ℂ) (t₀ t : ℝ) :
    deriv (deriv (anharmonicBareSol ε A₀ t₀)) t + anharmonicBareSol ε A₀ t₀ t +
        (anharmonicBareSol ε A₀ t₀ t) ^ 3 =
      ε ^ 5 * (3 * (anharmonicY1 A₀ t) ^ 2 * anharmonicY3 A₀ t₀ t +
        3 * ε ^ 2 * anharmonicY1 A₀ t * (anharmonicY3 A₀ t₀ t) ^ 2 +
        ε ^ 4 * (anharmonicY3 A₀ t₀ t) ^ 3) := by
  have hy1C : ContDiff ℝ 2 (anharmonicY1C A₀) :=
    contDiff_const.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have hy1 : ContDiff ℝ 2 (anharmonicY1 A₀) :=
    Complex.reCLM.contDiff.comp
      (hy1C.add (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hy1C))
  have hy3C : ContDiff ℝ 2 (anharmonicY3C A₀ t₀) := by
    have hf3 : ContDiff ℝ 2 (fun s : ℝ ↦ (1 / 8 : ℂ) * A₀ ^ 3 *
        Complex.exp (3 * Complex.I * (s : ℂ))) :=
      contDiff_const.mul (Complex.contDiff_exp.comp
        (contDiff_const.mul Complex.ofRealCLM.contDiff))
    have hsec : ContDiff ℝ 2 (fun s : ℝ ↦ (3 * Complex.I / 2) * ((s - t₀ : ℝ) : ℂ) * A₀ *
        (Complex.normSq A₀ : ℂ) * Complex.exp (Complex.I * (s : ℂ))) :=
      (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_id.sub contDiff_const))).mul contDiff_const).mul contDiff_const).mul
        (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
    exact hf3.add hsec
  have hy3 : ContDiff ℝ 2 (anharmonicY3 A₀ t₀) :=
    Complex.reCLM.contDiff.comp
      (hy3C.add (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hy3C))
  have h1_d1 : Differentiable ℝ (anharmonicY1 A₀) := hy1.differentiable (by decide)
  have h1_d2 : Differentiable ℝ (deriv (anharmonicY1 A₀)) := hy1.differentiable_deriv_two
  have h3_d1 : Differentiable ℝ (anharmonicY3 A₀ t₀) := hy3.differentiable (by decide)
  have h3_d2 : Differentiable ℝ (deriv (anharmonicY3 A₀ t₀)) := hy3.differentiable_deriv_two
  have hd1 : deriv (anharmonicBareSol ε A₀ t₀) = fun s ↦
      ε * deriv (anharmonicY1 A₀) s + ε ^ 3 * deriv (anharmonicY3 A₀ t₀) s := by
    ext s
    exact ((h1_d1 s).hasDerivAt.const_mul ε |>.add
      ((h3_d1 s).hasDerivAt.const_mul (ε ^ 3))).deriv
  have hd2 : deriv (deriv (anharmonicBareSol ε A₀ t₀)) t =
      ε * deriv (deriv (anharmonicY1 A₀)) t + ε ^ 3 * deriv (deriv (anharmonicY3 A₀ t₀)) t := by
    rw [hd1]
    exact ((h1_d2 t).hasDerivAt.const_mul ε |>.add
      ((h3_d2 t).hasDerivAt.const_mul (ε ^ 3))).deriv
  have h1ode := anharmonicY1_ode A₀ t
  have h3ode := anharmonicY3_ode A₀ t₀ t
  rw [hd2]
  simp only [anharmonicBareSol]
  calc
    ε * deriv (deriv (anharmonicY1 A₀)) t + ε ^ 3 * deriv (deriv (anharmonicY3 A₀ t₀)) t +
        (ε * anharmonicY1 A₀ t + ε ^ 3 * anharmonicY3 A₀ t₀ t) +
        (ε * anharmonicY1 A₀ t + ε ^ 3 * anharmonicY3 A₀ t₀ t) ^ 3
      = ε * (deriv (deriv (anharmonicY1 A₀)) t + anharmonicY1 A₀ t) +
          ε ^ 3 * (deriv (deriv (anharmonicY3 A₀ t₀)) t + anharmonicY3 A₀ t₀ t +
            (anharmonicY1 A₀ t) ^ 3) +
          ε ^ 5 * (3 * (anharmonicY1 A₀ t) ^ 2 * anharmonicY3 A₀ t₀ t +
            3 * ε ^ 2 * anharmonicY1 A₀ t * (anharmonicY3 A₀ t₀ t) ^ 2 +
            ε ^ 4 * (anharmonicY3 A₀ t₀ t) ^ 3) := by ring
    _ = ε ^ 5 * (3 * (anharmonicY1 A₀ t) ^ 2 * anharmonicY3 A₀ t₀ t +
          3 * ε ^ 2 * anharmonicY1 A₀ t * (anharmonicY3 A₀ t₀ t) ^ 2 +
          ε ^ 4 * (anharmonicY3 A₀ t₀ t) ^ 3) := by rw [h1ode, h3ode]; ring

/-- Bare-to-dressed amplitude redefinition (Eqs. 276–280): substituting
`A₀ = A (1 + \frac{3 i}{2}\varepsilon^2 (t_0 - \tau)|A|^2)` into `anharmonicBareSol` replaces
`t_0` by the renormalization scale `\tau` up to an explicit `O(\varepsilon^5)` remainder. -/
theorem anharmonicBareSol_renorm_subst (A : ℂ) (t₀ τ t : ℝ) :
    ∃ R₅ R₇ R₉ : ℝ, ∀ (ε : ℝ),
      let A₀ := A * (1 + (3 * Complex.I / 2) * ((ε ^ 2 * (t₀ - τ) : ℝ) : ℂ) *
        (Complex.normSq A : ℂ))
      anharmonicBareSol ε A₀ t₀ t - anharmonicBareSol ε A τ t =
        ε ^ 5 * R₅ + ε ^ 7 * R₇ + ε ^ 9 * R₉ := by
  let δ : ℂ := (3 * Complex.I / 2) * ((t₀ - τ : ℝ) : ℂ) * (Complex.normSq A : ℂ)
  let e1 : ℂ := Complex.exp (Complex.I * (t : ℂ))
  let e3 : ℂ := Complex.exp (3 * Complex.I * (t : ℂ))
  have hstar_δ : star δ = -δ := by
    change starRingEnd ℂ δ = -δ
    dsimp [δ]
    simp only [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    ring
  let q5C : ℂ :=
    (1 / 8 : ℂ) * (3 * A ^ 3 * δ) * e3 +
      (3 * Complex.I / 2) * ((t - t₀ : ℝ) : ℂ) * (A * δ) * (Complex.normSq A : ℂ) * e1
  let q7C : ℂ :=
    (1 / 8 : ℂ) * (3 * A ^ 3 * δ ^ 2) * e3 +
      (3 * Complex.I / 2) * ((t - t₀ : ℝ) : ℂ) * (-(A * (Complex.normSq A : ℂ) * δ ^ 2)) * e1
  let q9C : ℂ :=
    (1 / 8 : ℂ) * (A ^ 3 * δ ^ 3) * e3 +
      (3 * Complex.I / 2) * ((t - t₀ : ℝ) : ℂ) * (-(A * (Complex.normSq A : ℂ) * δ ^ 3)) * e1
  refine ⟨(q5C + star q5C).re, (q7C + star q7C).re, (q9C + star q9C).re, ?_⟩
  intro ε A₀
  have hA₀ : A₀ = A * (1 + (ε : ℂ) ^ 2 * δ) := by
    simp only [A₀, δ]; push_cast; ring
  have hns : (Complex.normSq A₀ : ℂ) =
      (Complex.normSq A : ℂ) * (1 - (ε : ℂ) ^ 4 * δ ^ 2) := by
    have hmul : A₀ * star A₀ = (Complex.normSq A₀ : ℂ) := by
      change A₀ * starRingEnd ℂ A₀ = _; exact Complex.mul_conj A₀
    have hA : A * star A = (Complex.normSq A : ℂ) := by
      change A * starRingEnd ℂ A = _; exact Complex.mul_conj A
    have h1 : star (1 + (ε : ℂ) ^ 2 * δ) = 1 - (ε : ℂ) ^ 2 * δ := by
      change starRingEnd ℂ (1 + (ε : ℂ) ^ 2 * δ) = 1 - (ε : ℂ) ^ 2 * δ
      rw [map_add, map_one, map_mul, map_pow, Complex.conj_ofReal]
      change 1 + (ε : ℂ) ^ 2 * star δ = 1 - (ε : ℂ) ^ 2 * δ
      rw [hstar_δ]; ring
    rw [← hmul, hA₀]
    change (A * (1 + (ε : ℂ) ^ 2 * δ)) * starRingEnd ℂ (A * (1 + (ε : ℂ) ^ 2 * δ)) = _
    rw [map_mul]
    change (A * (1 + (ε : ℂ) ^ 2 * δ)) * (star A * star (1 + (ε : ℂ) ^ 2 * δ)) = _
    rw [h1]
    calc (A * (1 + (ε : ℂ) ^ 2 * δ)) * (star A * (1 - (ε : ℂ) ^ 2 * δ))
        = (A * star A) * (1 - (ε : ℂ) ^ 4 * δ ^ 2) := by ring
      _ = (Complex.normSq A : ℂ) * (1 - (ε : ℂ) ^ 4 * δ ^ 2) := by rw [hA]
  have hC : ((ε : ℂ) * anharmonicY1C A₀ t + (ε : ℂ) ^ 3 * anharmonicY3C A₀ t₀ t) -
      ((ε : ℂ) * anharmonicY1C A t + (ε : ℂ) ^ 3 * anharmonicY3C A τ t) =
      (ε : ℂ) ^ 5 * q5C + (ε : ℂ) ^ 7 * q7C + (ε : ℂ) ^ 9 * q9C := by
    simp only [anharmonicY1C, anharmonicY3C]
    rw [hns, hA₀]
    change (ε : ℂ) * (A * (1 + (ε : ℂ) ^ 2 * δ) * e1) +
        (ε : ℂ) ^ 3 * ((1 / 8 : ℂ) * (A * (1 + (ε : ℂ) ^ 2 * δ)) ^ 3 * e3 +
          (3 * Complex.I / 2) * ((t - t₀ : ℝ) : ℂ) * (A * (1 + (ε : ℂ) ^ 2 * δ)) *
            ((Complex.normSq A : ℂ) * (1 - (ε : ℂ) ^ 4 * δ ^ 2)) * e1) -
        ((ε : ℂ) * (A * e1) + (ε : ℂ) ^ 3 * ((1 / 8 : ℂ) * A ^ 3 * e3 +
          (3 * Complex.I / 2) * ((t - τ : ℝ) : ℂ) * A * (Complex.normSq A : ℂ) * e1)) = _
    have hsplit_t : ((t - τ : ℝ) : ℂ) = ((t - t₀ : ℝ) : ℂ) + ((t₀ - τ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit_t]
    dsimp [q5C, q7C, q9C, δ]
    push_cast
    ring
  have hfull : ((anharmonicBareSol ε A₀ t₀ t - anharmonicBareSol ε A τ t : ℝ) : ℂ) =
      ((ε ^ 5 * (q5C + star q5C).re + ε ^ 7 * (q7C + star q7C).re +
        ε ^ 9 * (q9C + star q9C).re : ℝ) : ℂ) := by
    have hs1 : ((anharmonicBareSol ε A₀ t₀ t : ℝ) : ℂ) =
        ((ε : ℂ) * anharmonicY1C A₀ t + (ε : ℂ) ^ 3 * anharmonicY3C A₀ t₀ t) +
          star ((ε : ℂ) * anharmonicY1C A₀ t + (ε : ℂ) ^ 3 * anharmonicY3C A₀ t₀ t) := by
      simp only [anharmonicBareSol, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
        anharmonicY1_ofReal_add, anharmonicY3_ofReal_add, star_add, star_mul, star_pow]
      have hre : star (ε : ℂ) = (ε : ℂ) := Complex.conj_ofReal ε
      rw [hre]; ring
    have hs2 : ((anharmonicBareSol ε A τ t : ℝ) : ℂ) =
        ((ε : ℂ) * anharmonicY1C A t + (ε : ℂ) ^ 3 * anharmonicY3C A τ t) +
          star ((ε : ℂ) * anharmonicY1C A t + (ε : ℂ) ^ 3 * anharmonicY3C A τ t) := by
      simp only [anharmonicBareSol, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
        anharmonicY1_ofReal_add, anharmonicY3_ofReal_add, star_add, star_mul, star_pow]
      have hre : star (ε : ℂ) = (ε : ℂ) := Complex.conj_ofReal ε
      rw [hre]; ring
    have hreC (z : ℂ) : ((z + star z).re : ℂ) = z + star z := by
      refine Complex.ext (by simp) ?_
      change 0 = (z + starRingEnd ℂ z).im
      simp
    push_cast
    rw [hs1, hs2, hreC q5C, hreC q7C, hreC q9C]
    have hCstar : star ((ε : ℂ) * anharmonicY1C A₀ t + (ε : ℂ) ^ 3 * anharmonicY3C A₀ t₀ t) -
        star ((ε : ℂ) * anharmonicY1C A t + (ε : ℂ) ^ 3 * anharmonicY3C A τ t) =
        (ε : ℂ) ^ 5 * star q5C + (ε : ℂ) ^ 7 * star q7C + (ε : ℂ) ^ 9 * star q9C := by
      have hre : star (ε : ℂ) = (ε : ℂ) := Complex.conj_ofReal ε
      calc star ((ε : ℂ) * anharmonicY1C A₀ t + (ε : ℂ) ^ 3 * anharmonicY3C A₀ t₀ t) -
            star ((ε : ℂ) * anharmonicY1C A t + (ε : ℂ) ^ 3 * anharmonicY3C A τ t)
          = star (((ε : ℂ) * anharmonicY1C A₀ t + (ε : ℂ) ^ 3 * anharmonicY3C A₀ t₀ t) -
              ((ε : ℂ) * anharmonicY1C A t + (ε : ℂ) ^ 3 * anharmonicY3C A τ t)) := by
            rw [star_sub]
        _ = star ((ε : ℂ) ^ 5 * q5C + (ε : ℂ) ^ 7 * q7C + (ε : ℂ) ^ 9 * q9C) := by rw [hC]
        _ = (ε : ℂ) ^ 5 * star q5C + (ε : ℂ) ^ 7 * star q7C + (ε : ℂ) ^ 9 * star q9C := by
            simp only [star_add, star_mul, star_pow, hre]; ring
    calc
      ((ε : ℂ) * anharmonicY1C A₀ t + (ε : ℂ) ^ 3 * anharmonicY3C A₀ t₀ t +
          star ((ε : ℂ) * anharmonicY1C A₀ t + (ε : ℂ) ^ 3 * anharmonicY3C A₀ t₀ t)) -
        ((ε : ℂ) * anharmonicY1C A t + (ε : ℂ) ^ 3 * anharmonicY3C A τ t +
          star ((ε : ℂ) * anharmonicY1C A t + (ε : ℂ) ^ 3 * anharmonicY3C A τ t))
        = (((ε : ℂ) * anharmonicY1C A₀ t + (ε : ℂ) ^ 3 * anharmonicY3C A₀ t₀ t) -
            ((ε : ℂ) * anharmonicY1C A t + (ε : ℂ) ^ 3 * anharmonicY3C A τ t)) +
          (star ((ε : ℂ) * anharmonicY1C A₀ t + (ε : ℂ) ^ 3 * anharmonicY3C A₀ t₀ t) -
            star ((ε : ℂ) * anharmonicY1C A t + (ε : ℂ) ^ 3 * anharmonicY3C A τ t)) := by ring
      _ = ((ε : ℂ) ^ 5 * q5C + (ε : ℂ) ^ 7 * q7C + (ε : ℂ) ^ 9 * q9C) +
          ((ε : ℂ) ^ 5 * star q5C + (ε : ℂ) ^ 7 * star q7C + (ε : ℂ) ^ 9 * star q9C) := by
          rw [hC, hCstar]
      _ = (ε : ℂ) ^ 5 * (q5C + star q5C) + (ε : ℂ) ^ 7 * (q7C + star q7C) +
          (ε : ℂ) ^ 9 * (q9C + star q9C) := by ring
  exact Complex.ofReal_injective hfull

/-- Leading-order RG equivalence (Eqs. 297, 303): differentiating the secular-normalized
amplitude combination `\varepsilon A(s) e^{it} + \frac{3i}{2}\varepsilon^3 (t - s) A(\tau)`
`|A(\tau)|^2 e^{it}` with respect to `s` at `s = \tau` vanishes iff `A` satisfies the RG ODE
`dA = \frac{3 i}{2} \varepsilon^2 A(\tau) |A(\tau)|^2`. -/
theorem anharmonic_rg_leading_cancel_iff {ε : ℝ} (hε : ε ≠ 0) {A : ℝ → ℂ} {dA : ℂ} {τ : ℝ}
    (hA : HasDerivAt A dA τ) (t : ℝ) :
    deriv (fun s ↦ (ε : ℂ) * anharmonicY1C (A s) t +
        (ε : ℂ) ^ 3 * ((3 * Complex.I / 2) * ((t - s : ℝ) : ℂ) * A τ *
          (Complex.normSq (A τ) : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) τ = 0 ↔
      dA = (3 * Complex.I / 2) * (ε ^ 2 : ℝ) * A τ * (Complex.normSq (A τ) : ℂ) := by
  let e1 := Complex.exp (Complex.I * (t : ℂ))
  have h1 : HasDerivAt (fun s ↦ (ε : ℂ) * anharmonicY1C (A s) t) ((ε : ℂ) * dA * e1) τ := by
    have h := (hA.mul_const e1).const_mul (ε : ℂ)
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ (ε : ℂ) ^ 3 * ((3 * Complex.I / 2) * ((t - s : ℝ) : ℂ) * A τ *
      (Complex.normSq (A τ) : ℂ) * e1))
      (-(ε : ℂ) ^ 3 * (3 * Complex.I / 2) * A τ * (Complex.normSq (A τ) : ℂ) * e1) τ := by
    have hs : HasDerivAt (fun s : ℝ ↦ ((t - s : ℝ) : ℂ)) (-1 : ℂ) τ := by
      have hd : HasDerivAt (fun s : ℝ ↦ t - s) (-1) τ :=
        ((hasDerivAt_id τ).const_sub t).congr_deriv (by ring)
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hd).congr_deriv (by simp)
    have hm := (((hs.const_mul (3 * Complex.I / 2)).mul_const (A τ)).mul_const
      (Complex.normSq (A τ) : ℂ)).mul_const e1 |>.const_mul ((ε : ℂ) ^ 3)
    exact hm.congr_deriv (by ring)
  have hsum : HasDerivAt (fun s ↦ (ε : ℂ) * anharmonicY1C (A s) t +
        (ε : ℂ) ^ 3 * ((3 * Complex.I / 2) * ((t - s : ℝ) : ℂ) * A τ *
          (Complex.normSq (A τ) : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
      ((ε : ℂ) * dA * e1 +
        (-(ε : ℂ) ^ 3 * (3 * Complex.I / 2) * A τ * (Complex.normSq (A τ) : ℂ) * e1)) τ :=
    h1.add h2
  rw [hsum.deriv]
  have hfac : (ε : ℂ) * e1 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hε) (Complex.exp_ne_zero _)
  constructor
  · intro hz
    have hzero : (ε : ℂ) * e1 * (dA - (3 * Complex.I / 2) * (ε ^ 2 : ℝ) * A τ *
        (Complex.normSq (A τ) : ℂ)) = 0 := by
      push_cast; linear_combination hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hfac)
  · intro hode
    rw [hode]
    push_cast
    ring

/-- Full scale-invariance theorem along any RG ODE trajectory (Eqs. 297, 303): if `A` satisfies
`\partial_\tau A = \frac{3 i}{2}\varepsilon^2 A |A|^2` at `\tau`, then differentiating the bare
expansion `anharmonicBareSol \varepsilon (A(s)) s t` with respect to `s` at `s = \tau`
cancels all `O(\varepsilon^3)` terms identically for every `t \in \mathbb{R}`, leaving only an
`O(\varepsilon^5)` derivative. -/
theorem anharmonic_rg_scale_invariance (ε : ℝ) {A : ℝ → ℂ} {τ : ℝ}
    (hA : HasDerivAt A ((3 * Complex.I / 2) * (ε ^ 2 : ℝ) * A τ * (Complex.normSq (A τ) : ℂ)) τ)
    (t : ℝ) :
    ∃ R : ℝ,
      deriv (fun s ↦ anharmonicBareSol ε (A s) s t) τ = ε ^ 5 * R := by
  let dA : ℂ := (3 * Complex.I / 2) * (ε ^ 2 : ℝ) * A τ * (Complex.normSq (A τ) : ℂ)
  let e1 := Complex.exp (Complex.I * (t : ℂ))
  let e3 := Complex.exp (3 * Complex.I * (t : ℂ))
  have hA' : HasDerivAt A dA τ := hA
  have hstarA : HasDerivAt (fun s ↦ star (A s)) (star dA) τ :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt τ hA'
  have hns : HasDerivAt (fun s ↦ (Complex.normSq (A s) : ℂ))
      (dA * star (A τ) + A τ * star dA) τ := by
    have heq : (fun s ↦ (Complex.normSq (A s) : ℂ)) = fun s ↦ A s * star (A s) := by
      ext s; change (Complex.normSq (A s) : ℂ) = A s * starRingEnd ℂ (A s)
      exact (Complex.mul_conj (A s)).symm
    rw [heq]
    exact hA'.mul hstarA
  have hns_zero : dA * star (A τ) + A τ * star dA = 0 := by
    have hs : star dA =
        -(3 * Complex.I / 2) * (ε ^ 2 : ℝ) * star (A τ) * (Complex.normSq (A τ) : ℂ) := by
      change starRingEnd ℂ dA = _
      dsimp [dA]
      simp only [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hs]
    dsimp [dA]
    ring
  have hns0 : HasDerivAt (fun s ↦ (Complex.normSq (A s) : ℂ)) 0 τ :=
    hns.congr_deriv hns_zero
  have hy1C : HasDerivAt (fun s ↦ anharmonicY1C (A s) t) (dA * e1) τ :=
    (hA'.mul_const e1).congr_deriv (by ring)
  have hA3 : HasDerivAt (fun s ↦ (1 / 8 : ℂ) * A s ^ 3 * e3)
      ((3 / 8 : ℂ) * A τ ^ 2 * dA * e3) τ := by
    have hp := (hA'.pow 3).const_mul (1 / 8 : ℂ) |>.mul_const e3
    refine hp.congr_deriv ?_
    change (1 / 8 : ℂ) * (3 * A τ ^ (3 - 1) * dA) * e3 = _
    ring
  have hts : HasDerivAt (fun s : ℝ ↦ ((t - s : ℝ) : ℂ)) (-1 : ℂ) τ := by
    have hd : HasDerivAt (fun s : ℝ ↦ t - s) (-1) τ :=
      ((hasDerivAt_id τ).const_sub t).congr_deriv (by ring)
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hd).congr_deriv (by simp)
  have hsec : HasDerivAt (fun s ↦ (3 * Complex.I / 2) * ((t - s : ℝ) : ℂ) * A s *
      (Complex.normSq (A s) : ℂ) * e1)
      ((-(3 * Complex.I / 2) * A τ * (Complex.normSq (A τ) : ℂ) +
        (3 * Complex.I / 2) * ((t - τ : ℝ) : ℂ) * dA * (Complex.normSq (A τ) : ℂ)) * e1) τ := by
    have h1 := ((hts.const_mul (3 * Complex.I / 2)).mul hA').mul hns0 |>.mul_const e1
    refine h1.congr_deriv ?_
    ring
  have hy3C : HasDerivAt (fun s ↦ anharmonicY3C (A s) s t)
      ((3 / 8 : ℂ) * A τ ^ 2 * dA * e3 +
        (-(3 * Complex.I / 2) * A τ * (Complex.normSq (A τ) : ℂ) +
          (3 * Complex.I / 2) * ((t - τ : ℝ) : ℂ) * dA * (Complex.normSq (A τ) : ℂ)) * e1) τ :=
    hA3.add hsec
  let qC : ℂ :=
    (3 / 8 : ℂ) * A τ ^ 2 * ((3 * Complex.I / 2) * A τ * (Complex.normSq (A τ) : ℂ)) * e3 +
      (3 * Complex.I / 2) * ((t - τ : ℝ) : ℂ) *
        ((3 * Complex.I / 2) * A τ * (Complex.normSq (A τ) : ℂ)) *
        (Complex.normSq (A τ) : ℂ) * e1
  have hyC : HasDerivAt (fun s ↦ (ε : ℂ) * anharmonicY1C (A s) t +
      (ε : ℂ) ^ 3 * anharmonicY3C (A s) s t) ((ε : ℂ) ^ 5 * qC) τ := by
    have hsum := (hy1C.const_mul (ε : ℂ)).add (hy3C.const_mul ((ε : ℂ) ^ 3))
    refine hsum.congr_deriv ?_
    dsimp [dA, qC]
    push_cast
    ring
  have hyR : HasDerivAt (fun s ↦ anharmonicBareSol ε (A s) s t)
      (((ε : ℂ) ^ 5 * qC + star ((ε : ℂ) ^ 5 * qC)).re) τ := by
    have hsum := hyC.add (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt τ hyC)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hsum
    have hre' : HasDerivAt (fun s ↦ ((ε : ℂ) * anharmonicY1C (A s) t +
          (ε : ℂ) ^ 3 * anharmonicY3C (A s) s t +
        star ((ε : ℂ) * anharmonicY1C (A s) t + (ε : ℂ) ^ 3 * anharmonicY3C (A s) s t)).re)
        (((ε : ℂ) ^ 5 * qC + star ((ε : ℂ) ^ 5 * qC)).re) τ :=
      hre.congr_deriv (by simp)
    refine hre'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    have hcm (c : ℝ) (z : ℂ) : ((c : ℂ) * z + star ((c : ℂ) * z)).re = c * (z + star z).re := by
      have hc : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
      rw [star_mul, hc, mul_comm (star z) (c : ℂ), ← mul_add, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hm1 := hcm ε (anharmonicY1C (A s) t)
    have hm3 := hcm (ε ^ 3) (anharmonicY3C (A s) s t)
    have hp3 : ((ε ^ 3 : ℝ) : ℂ) = (ε : ℂ) ^ 3 := by push_cast; rfl
    rw [hp3] at hm3
    have hadd : ((ε : ℂ) * anharmonicY1C (A s) t + (ε : ℂ) ^ 3 * anharmonicY3C (A s) s t +
          star ((ε : ℂ) * anharmonicY1C (A s) t + (ε : ℂ) ^ 3 * anharmonicY3C (A s) s t)).re =
        ((ε : ℂ) * anharmonicY1C (A s) t + star ((ε : ℂ) * anharmonicY1C (A s) t)).re +
        ((ε : ℂ) ^ 3 * anharmonicY3C (A s) s t +
          star ((ε : ℂ) ^ 3 * anharmonicY3C (A s) s t)).re := by
      rw [star_add]
      simp only [Complex.add_re]
      ring
    dsimp only
    rw [hadd, hm1, hm3]
    simp only [anharmonicBareSol, anharmonicY1, anharmonicY3]
  refine ⟨(qC + star qC).re, ?_⟩
  rw [hyR.deriv]
  have heps : ((ε : ℂ) ^ 5 * qC + star ((ε : ℂ) ^ 5 * qC)).re = ε ^ 5 * (qC + star qC).re := by
    have h5 : ((ε ^ 5 : ℝ) : ℂ) = (ε : ℂ) ^ 5 := by push_cast; rfl
    have hc : star ((ε ^ 5 : ℝ) : ℂ) = ((ε ^ 5 : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [← h5, star_mul, hc, mul_comm (star qC) _, ← mul_add, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  exact heps

end BareExpansion

/-! ### 3. Dressed Amplitude RG Equation and Renormalized Solution (Eqs. 303–319) -/

section RenormalizedSolution

/-- Dressed amplitude solving the RG ODE `\partial_\tau A = \frac{3 i}{2}\varepsilon^2 A |A|^2`
(corrected Eq. 307 with `|R|^2` rather than `R^2`):
`A(\tau) = R \exp(i \frac{3}{2}|R|^2 \varepsilon^2 \tau)`. -/
def anharmonicDressedAmp (R : ℂ) (ε τ : ℝ) : ℂ :=
  R * Complex.exp (Complex.I * ((3 / 2 * Complex.normSq R * ε ^ 2 * τ : ℝ) : ℂ))

theorem anharmonicDressedAmp_normSq (R : ℂ) (ε τ : ℝ) :
    Complex.normSq (anharmonicDressedAmp R ε τ) = Complex.normSq R := by
  simp only [anharmonicDressedAmp, Complex.normSq_mul]
  have h1 : Complex.normSq
      (Complex.exp (Complex.I * ((3 / 2 * Complex.normSq R * ε ^ 2 * τ : ℝ) : ℂ))) = 1 := by
    have hre : (Complex.I * ((3 / 2 * Complex.normSq R * ε ^ 2 * τ : ℝ) : ℂ)).re = 0 := by
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hnorm : ‖Complex.exp (Complex.I * ((3 / 2 * Complex.normSq R * ε ^ 2 * τ : ℝ) : ℂ))‖ =
        1 := by
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  rw [h1, mul_one]

/-- Exact RG differential equation (Eq. 303):
`\partial_\tau A = \frac{3 i}{2}\varepsilon^2 A |A|^2`. -/
theorem anharmonicDressedAmp_rgEq (R : ℂ) (ε τ : ℝ) :
    HasDerivAt (anharmonicDressedAmp R ε)
      ((3 * Complex.I / 2) * (ε ^ 2 : ℝ) * anharmonicDressedAmp R ε τ *
        (Complex.normSq (anharmonicDressedAmp R ε τ) : ℂ)) τ := by
  have hd : HasDerivAt (fun s : ℝ ↦ Complex.I * ((3 / 2 * Complex.normSq R * ε ^ 2 * s : ℝ) : ℂ))
      (Complex.I * ((3 / 2 * Complex.normSq R * ε ^ 2 : ℝ) : ℂ)) τ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 3 / 2 * Complex.normSq R * ε ^ 2 * s)
        (3 / 2 * Complex.normSq R * ε ^ 2) τ := by
      simpa using (hasDerivAt_id τ).const_mul (3 / 2 * Complex.normSq R * ε ^ 2)
    have hs : HasDerivAt (fun s : ℝ ↦ ((3 / 2 * Complex.normSq R * ε ^ 2 * s : ℝ) : ℂ))
        ((3 / 2 * Complex.normSq R * ε ^ 2 : ℝ) : ℂ) τ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ h1).congr_deriv (by simp)
    exact hs.const_mul Complex.I
  have hexp := hd.cexp.const_mul R
  refine hexp.congr_deriv ?_
  rw [anharmonicDressedAmp_normSq]
  simp only [anharmonicDressedAmp]
  push_cast
  ring

/-- Renormalized solution for real `R` and `\varepsilon = 1, \tau = t` (Eq. 313):
`y_R(t) = 2 R \cos\bigl((1 + \frac{3}{2} R^2) t\bigr) +
  \frac{R^3}{4} \cos\bigl(3(1 + \frac{3}{2} R^2) t\bigr)`. -/
def anharmonicRenormSol (R t : ℝ) : ℝ :=
  2 * R * Real.cos ((1 + 3 / 2 * R ^ 2) * t) +
    (R ^ 3 / 4) * Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t)

theorem anharmonicRenormSol_def (R t : ℝ) :
    anharmonicRenormSol R t =
      2 * R * Real.cos ((1 + 3 / 2 * R ^ 2) * t) +
        (R ^ 3 / 4) * Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) := rfl

@[simp]
theorem anharmonicRenormSol_apply (R t : ℝ) :
    anharmonicRenormSol R t =
      2 * R * Real.cos ((1 + 3 / 2 * R ^ 2) * t) +
        (R ^ 3 / 4) * Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) := rfl

/-- Global uniform bound on the renormalized solution `y_R(t)` for all `t \in ℝ` (Eq. 318). -/
theorem anharmonicRenormSol_bound (R t : ℝ) :
    |anharmonicRenormSol R t| ≤ 2 * |R| + |R| ^ 3 / 4 := by
  rw [anharmonicRenormSol_apply]
  have h1 : |2 * R * Real.cos ((1 + 3 / 2 * R ^ 2) * t)| ≤ 2 * |R| := by
    rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    calc
      2 * |R| * |Real.cos ((1 + 3 / 2 * R ^ 2) * t)| ≤ 2 * |R| * 1 := by
        gcongr; exact Real.abs_cos_le_one _
      _ = 2 * |R| := mul_one _
  have h2 : |(R ^ 3 / 4) * Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t)| ≤ |R| ^ 3 / 4 := by
    rw [abs_mul, abs_div, abs_pow, show |(4 : ℝ)| = 4 by norm_num]
    calc
      (|R| ^ 3 / 4) * |Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t)| ≤ (|R| ^ 3 / 4) * 1 := by
        gcongr; exact Real.abs_cos_le_one _
      _ = |R| ^ 3 / 4 := mul_one _
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Exact second derivative of `anharmonicRenormSol R`. -/
theorem secondDeriv_anharmonicRenormSol (R t : ℝ) :
    deriv (deriv (anharmonicRenormSol R)) t =
      -2 * R * (1 + 3 / 2 * R ^ 2) ^ 2 * Real.cos ((1 + 3 / 2 * R ^ 2) * t) -
        (R ^ 3 / 4) * (3 * (1 + 3 / 2 * R ^ 2)) ^ 2 * Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) := by
  set w : ℝ := 1 + 3 / 2 * R ^ 2
  have hc1 (s : ℝ) : HasDerivAt (fun u ↦ 2 * R * Real.cos (w * u))
      (-2 * R * w * Real.sin (w * s)) s := by
    have hd := ((Real.hasDerivAt_cos (w * s)).comp s ((hasDerivAt_id s).const_mul w)).const_mul
      (2 * R)
    refine hd.congr_deriv ?_; ring
  have hc3 (s : ℝ) : HasDerivAt (fun u ↦ (R ^ 3 / 4) * Real.cos (3 * w * u))
      (-(R ^ 3 / 4) * (3 * w) * Real.sin (3 * w * s)) s := by
    have hd := ((Real.hasDerivAt_cos (3 * w * s)).comp s
      ((hasDerivAt_id s).const_mul (3 * w))).const_mul (R ^ 3 / 4)
    refine hd.congr_deriv ?_; ring
  have hd1 : deriv (anharmonicRenormSol R) = fun s ↦
      -2 * R * w * Real.sin (w * s) - (R ^ 3 / 4) * (3 * w) * Real.sin (3 * w * s) := by
    ext s
    have h := (hc1 s).add (hc3 s)
    have heq : anharmonicRenormSol R = fun u ↦
        2 * R * Real.cos (w * u) + (R ^ 3 / 4) * Real.cos (3 * w * u) := rfl
    rw [heq]
    refine h.deriv.trans ?_; ring
  rw [hd1]
  have hs1 : HasDerivAt (fun s ↦ -2 * R * w * Real.sin (w * s))
      (-2 * R * w ^ 2 * Real.cos (w * t)) t := by
    have hd := ((Real.hasDerivAt_sin (w * t)).comp t ((hasDerivAt_id t).const_mul w)).const_mul
      (-2 * R * w)
    refine hd.congr_deriv ?_; ring
  have hs3 : HasDerivAt (fun s ↦ (R ^ 3 / 4) * (3 * w) * Real.sin (3 * w * s))
      ((R ^ 3 / 4) * (3 * w) ^ 2 * Real.cos (3 * w * t)) t := by
    have hd := ((Real.hasDerivAt_sin (3 * w * t)).comp t
      ((hasDerivAt_id t).const_mul (3 * w))).const_mul ((R ^ 3 / 4) * (3 * w))
    refine hd.congr_deriv ?_; ring
  refine (hs1.sub hs3).deriv.trans ?_
  simp [w]

/-- Exact ODE residual of the renormalized solution `y_R`, showing exact cancellation of both
`O(R)` and `O(R^3)` harmonic terms uniformly on all of `ℝ` (Eqs. 313–319). -/
theorem anharmonicRenormSol_ode_residual (R t : ℝ) :
    deriv (deriv (anharmonicRenormSol R)) t + anharmonicRenormSol R t +
        (anharmonicRenormSol R t) ^ 3 =
      R ^ 5 * (-(9 / 2 : ℝ) * Real.cos ((1 + 3 / 2 * R ^ 2) * t) +
        (-(27 / 4 : ℝ) - (81 / 16 : ℝ) * R ^ 2) *
          Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) +
        3 * Real.cos ((1 + 3 / 2 * R ^ 2) * t) ^ 2 * Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) +
        (3 / 8 : ℝ) * R ^ 2 * Real.cos ((1 + 3 / 2 * R ^ 2) * t) *
          Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) ^ 2 +
        (1 / 64 : ℝ) * R ^ 4 * Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) ^ 3) := by
  let θ : ℝ := (1 + 3 / 2 * R ^ 2) * t
  have hcos3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
    simpa [θ] using Real.cos_three_mul θ
  rw [secondDeriv_anharmonicRenormSol, anharmonicRenormSol_apply]
  have h3theta : 3 * (1 + 3 / 2 * R ^ 2) * t = 3 * θ := by ring
  rw [h3theta]
  change -2 * R * (1 + 3 / 2 * R ^ 2) ^ 2 * Real.cos θ -
      (R ^ 3 / 4) * (3 * (1 + 3 / 2 * R ^ 2)) ^ 2 * Real.cos (3 * θ) +
      (2 * R * Real.cos θ + (R ^ 3 / 4) * Real.cos (3 * θ)) +
      (2 * R * Real.cos θ + (R ^ 3 / 4) * Real.cos (3 * θ)) ^ 3 =
    R ^ 5 * (-(9 / 2 : ℝ) * Real.cos θ +
      (-(27 / 4 : ℝ) - (81 / 16 : ℝ) * R ^ 2) * Real.cos (3 * θ) +
      3 * Real.cos θ ^ 2 * Real.cos (3 * θ) +
      (3 / 8 : ℝ) * R ^ 2 * Real.cos θ * Real.cos (3 * θ) ^ 2 +
      (1 / 64 : ℝ) * R ^ 4 * Real.cos (3 * θ) ^ 3)
  rw [hcos3]
  ring

/-- Global uniform `O(|R|^5)` residual bound for `y_R` on all of `ℝ` whenever `|R| \le 1`. -/
theorem anharmonicRenormSol_residual_bound {R : ℝ} (hR : |R| ≤ 1) (t : ℝ) :
    |deriv (deriv (anharmonicRenormSol R)) t + anharmonicRenormSol R t +
        (anharmonicRenormSol R t) ^ 3| ≤ 21 * |R| ^ 5 := by
  rw [anharmonicRenormSol_ode_residual, abs_mul, abs_pow]
  have hR2 : R ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one R).mpr hR
  have hc1 : |Real.cos ((1 + 3 / 2 * R ^ 2) * t)| ≤ 1 := Real.abs_cos_le_one _
  have hc3 : |Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t)| ≤ 1 := Real.abs_cos_le_one _
  have hR2nn : 0 ≤ R ^ 2 := sq_nonneg R
  have hR4 : |R| ^ 4 ≤ 1 := by
    have : |R| ^ 4 = (R ^ 2) ^ 2 := by rw [← sq_abs R]; ring
    rw [this]; nlinarith
  have hsum : |-(9 / 2 : ℝ) * Real.cos ((1 + 3 / 2 * R ^ 2) * t) +
      (-(27 / 4 : ℝ) - (81 / 16 : ℝ) * R ^ 2) *
        Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) +
      3 * Real.cos ((1 + 3 / 2 * R ^ 2) * t) ^ 2 * Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) +
      (3 / 8 : ℝ) * R ^ 2 * Real.cos ((1 + 3 / 2 * R ^ 2) * t) *
        Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) ^ 2 +
      (1 / 64 : ℝ) * R ^ 4 * Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) ^ 3| ≤ 21 := by
    have hb1 : |-(9 / 2 : ℝ) * Real.cos ((1 + 3 / 2 * R ^ 2) * t)| ≤ 5 := by
      rw [abs_mul, abs_neg, show |(9 / 2 : ℝ)| = 9 / 2 by norm_num]
      nlinarith [hc1]
    have hb2 : |(-(27 / 4 : ℝ) - (81 / 16 : ℝ) * R ^ 2) *
        Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t)| ≤ 12 := by
      rw [abs_mul, abs_of_nonpos (by nlinarith)]
      have hfac : -(-(27 / 4 : ℝ) - (81 / 16 : ℝ) * R ^ 2) ≤ 12 := by linarith
      calc
        -(-(27 / 4 : ℝ) - (81 / 16 : ℝ) * R ^ 2) *
            |Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t)| ≤ 12 * 1 := by gcongr
        _ = 12 := mul_one _
    have hb3 : |3 * Real.cos ((1 + 3 / 2 * R ^ 2) * t) ^ 2 *
        Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t)| ≤ 3 := by
      rw [abs_mul, abs_mul, abs_pow, show |(3 : ℝ)| = 3 by norm_num]
      have : |Real.cos ((1 + 3 / 2 * R ^ 2) * t)| ^ 2 ≤ 1 := by
        nlinarith [abs_nonneg (Real.cos ((1 + 3 / 2 * R ^ 2) * t))]
      nlinarith [hc3, abs_nonneg (Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t))]
    have hb4 : |(3 / 8 : ℝ) * R ^ 2 * Real.cos ((1 + 3 / 2 * R ^ 2) * t) *
        Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) ^ 2| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num,
        abs_pow, sq_abs R]
      have : |Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t)| ^ 2 ≤ 1 := by
        nlinarith [abs_nonneg (Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t))]
      calc
        (3 / 8 : ℝ) * R ^ 2 * |Real.cos ((1 + 3 / 2 * R ^ 2) * t)| *
            |Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t)| ^ 2 ≤ (3 / 8 : ℝ) * 1 * 1 * 1 := by gcongr
        _ ≤ 1 / 2 := by norm_num
    have hb5 : |(1 / 64 : ℝ) * R ^ 4 * Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) ^ 3| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_pow, show |(1 / 64 : ℝ)| = 1 / 64 by norm_num, abs_pow]
      calc
        (1 / 64 : ℝ) * |R| ^ 4 * |Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t)| ^ 3 ≤
            (1 / 64 : ℝ) * 1 * 1 ^ 3 := by gcongr
        _ ≤ 1 / 2 := by norm_num
    have htr1 := abs_add_le
      (-(9 / 2 : ℝ) * Real.cos ((1 + 3 / 2 * R ^ 2) * t) +
        (-(27 / 4 : ℝ) - (81 / 16 : ℝ) * R ^ 2) *
          Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) +
        3 * Real.cos ((1 + 3 / 2 * R ^ 2) * t) ^ 2 * Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) +
        (3 / 8 : ℝ) * R ^ 2 * Real.cos ((1 + 3 / 2 * R ^ 2) * t) *
          Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) ^ 2)
      ((1 / 64 : ℝ) * R ^ 4 * Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) ^ 3)
    have htr2 := abs_add_le
      (-(9 / 2 : ℝ) * Real.cos ((1 + 3 / 2 * R ^ 2) * t) +
        (-(27 / 4 : ℝ) - (81 / 16 : ℝ) * R ^ 2) *
          Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) +
        3 * Real.cos ((1 + 3 / 2 * R ^ 2) * t) ^ 2 * Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t))
      ((3 / 8 : ℝ) * R ^ 2 * Real.cos ((1 + 3 / 2 * R ^ 2) * t) *
        Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) ^ 2)
    have htr3 := abs_add_le
      (-(9 / 2 : ℝ) * Real.cos ((1 + 3 / 2 * R ^ 2) * t) +
        (-(27 / 4 : ℝ) - (81 / 16 : ℝ) * R ^ 2) *
          Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t))
      (3 * Real.cos ((1 + 3 / 2 * R ^ 2) * t) ^ 2 * Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t))
    have htr4 := abs_add_le
      (-(9 / 2 : ℝ) * Real.cos ((1 + 3 / 2 * R ^ 2) * t))
      ((-(27 / 4 : ℝ) - (81 / 16 : ℝ) * R ^ 2) *
        Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t))
    linarith
  calc
    |R| ^ 5 * |-(9 / 2 : ℝ) * Real.cos ((1 + 3 / 2 * R ^ 2) * t) +
        (-(27 / 4 : ℝ) - (81 / 16 : ℝ) * R ^ 2) *
          Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) +
        3 * Real.cos ((1 + 3 / 2 * R ^ 2) * t) ^ 2 * Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) +
        (3 / 8 : ℝ) * R ^ 2 * Real.cos ((1 + 3 / 2 * R ^ 2) * t) *
          Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) ^ 2 +
        (1 / 64 : ℝ) * R ^ 4 * Real.cos (3 * (1 + 3 / 2 * R ^ 2) * t) ^ 3|
      ≤ |R| ^ 5 * 21 := by gcongr
    _ = 21 * |R| ^ 5 := mul_comm _ _

end RenormalizedSolution

/-! ### 4. Section 2 Errata Counterexamples and Exact Matching (Eqs. 307–309, line 319) -/

section ErrataAndMatching

/-- Counterexample to Eqs. (307)–(309): for `R = Complex.I` and `\varepsilon = 1`, the paper's
formula `R \exp(i \frac{3 R^2}{2}\varepsilon^2 \tau)` fails the RG equation (Eq. 303) at `\tau = 0`,
whereas `anharmonicDressedAmp R \varepsilon \tau = R \exp(i \frac{3|R|^2}{2}\varepsilon^2 \tau)`
satisfies Eq. (303) identically. -/
theorem erratum_complex_R_counterexample :
    let R : ℂ := Complex.I
    let A_paper (τ : ℝ) : ℂ := R * Complex.exp (Complex.I * (3 * R ^ 2 / 2) * (τ : ℂ))
    deriv A_paper 0 ≠ (3 * Complex.I / 2) * A_paper 0 * (Complex.normSq (A_paper 0) : ℂ) := by
  intro R A_paper
  have hd : HasDerivAt A_paper (R * (Complex.I * (3 * R ^ 2 / 2))) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ Complex.I * (3 * R ^ 2 / 2) * (τ : ℂ))
        (Complex.I * (3 * R ^ 2 / 2)) 0 := by
      have h0 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_id (0 : ℝ))).const_mul (Complex.I * (3 * R ^ 2 / 2))
      exact h0.congr_deriv (by simp)
    simpa [A_paper, mul_comm] using h1.cexp.const_mul R
  rw [hd.deriv]
  simp only [A_paper, R, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Complex.normSq_I, Complex.I_sq]
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre

/-- Exact Taylor matching up to `O(R^3)` at `t_0 = 0`: comparing `y_R(t)` against `y_B(t)` at
`\varepsilon = 1, t_0 = 0` gives leading matching for `A_0 = R` (line 319 erratum: the paper states
`A_0 = 2 R`, which produces `4 R` instead of `2 R` at `O(R)`). -/
theorem anharmonic_bare_renorm_match_at_zero (R : ℝ) :
    anharmonicBareSol 1 (R : ℂ) 0 0 = 2 * R + R ^ 3 / 4 ∧
      anharmonicRenormSol R 0 = 2 * R + R ^ 3 / 4 := by
  refine ⟨?_, ?_⟩
  · simp [anharmonicBareSol, anharmonicY1, anharmonicY1C, anharmonicY3, anharmonicY3C]
    norm_cast
    ring
  · simp [anharmonicRenormSol]

/-- Counterexample to line 319 (`A_0 = 2 R` vs `A_0 = R`): at `R = 1, t = 0, t_0 = 0`, setting
`A_0 = 2 R` makes `y_B(0) = 6 \ne 9/4 = y_R(0)` and differs already at leading `O(R)` order. -/
theorem erratum_A0_factor_two_counterexample :
    anharmonicBareSol 1 (2 : ℂ) 0 0 = 6 ∧
      anharmonicRenormSol 1 0 = 9 / 4 ∧
      anharmonicBareSol 1 (2 : ℂ) 0 0 ≠ anharmonicRenormSol 1 0 := by
  have h1 : anharmonicBareSol 1 (2 : ℂ) 0 0 = 6 := by
    simp [anharmonicBareSol, anharmonicY1, anharmonicY1C, anharmonicY3, anharmonicY3C]
    norm_num
  have h2 : anharmonicRenormSol 1 0 = 9 / 4 := by
    simp [anharmonicRenormSol]
    norm_num
  refine ⟨h1, h2, by linarith⟩

private lemma abs_sin_sub_sin_le_self (θ u : ℝ) :
    |Real.sin (θ + u) - Real.sin θ| ≤ |u| := by
  have hnonneg : ∀ (α x : ℝ), 0 ≤ x → |Real.sin (α + x) - Real.sin α| ≤ x := by
    intro α x hx
    have hhi : Real.sin (α + x) - Real.sin α ≤ x := by
      let f : ℝ → ℝ := fun t ↦ t - (Real.sin (α + t) - Real.sin α)
      have hf (t : ℝ) : HasDerivAt f (1 - Real.cos (α + t)) t := by
        have hs := (Real.hasDerivAt_sin (α + t)).comp t ((hasDerivAt_id t).const_add α)
        exact ((hasDerivAt_id t).sub (hs.sub_const _)).congr_deriv (by ring)
      have hmono : MonotoneOn f (Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        · exact fun t _ ↦ (hf t).continuousAt.continuousWithinAt
        · exact fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt
        · intro t _; rw [(hf t).deriv]; linarith [Real.cos_le_one (α + t)]
      have hx0 := hmono (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
      simp only [f, add_zero, sub_self] at hx0
      linarith
    have hlo : -x ≤ Real.sin (α + x) - Real.sin α := by
      let f : ℝ → ℝ := fun t ↦ (Real.sin (α + t) - Real.sin α) + t
      have hf (t : ℝ) : HasDerivAt f (Real.cos (α + t) + 1) t := by
        have hs := (Real.hasDerivAt_sin (α + t)).comp t ((hasDerivAt_id t).const_add α)
        exact ((hs.sub_const _).add (hasDerivAt_id t)).congr_deriv (by ring)
      have hmono : MonotoneOn f (Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        · exact fun t _ ↦ (hf t).continuousAt.continuousWithinAt
        · exact fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt
        · intro t _; rw [(hf t).deriv]; linarith [Real.neg_one_le_cos (α + t)]
      have hx0 := hmono (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
      simp only [f, add_zero, sub_self] at hx0
      linarith
    exact abs_le.mpr ⟨hlo, hhi⟩
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; exact hnonneg θ u hu
  · have hmu : 0 ≤ -u := by linarith
    rw [abs_of_nonpos hu]
    have h := hnonneg (θ + u) (-u) hmu
    rw [show θ + u + (-u) = θ by ring, abs_sub_comm] at h
    exact h

private lemma abs_cos_add_sub_linear_le (θ δ : ℝ) :
    |Real.cos (θ + δ) - (Real.cos θ - δ * Real.sin θ)| ≤ δ ^ 2 / 2 := by
  have hpos : ∀ (α x : ℝ), 0 ≤ x →
      |Real.cos (α + x) - (Real.cos α - x * Real.sin α)| ≤ x ^ 2 / 2 := by
    intro α x hx0
    let g : ℝ → ℝ := fun u ↦ Real.cos (α + u) - (Real.cos α - u * Real.sin α)
    have hg_deriv (u : ℝ) : HasDerivAt g (-Real.sin (α + u) + Real.sin α) u := by
      have hc := (Real.hasDerivAt_cos (α + u)).comp u ((hasDerivAt_id u).const_add α)
      have hl : HasDerivAt (fun v ↦ Real.cos α - v * Real.sin α) (-Real.sin α) u := by
        exact (((hasDerivAt_id u).mul_const (Real.sin α)).const_sub (Real.cos α)).congr_deriv
          (by ring)
      exact (hc.sub hl).congr_deriv (by ring)
    have hbound (u : ℝ) : |-Real.sin (α + u) + Real.sin α| ≤ |u| := by
      have h1 : -Real.sin (α + u) + Real.sin α = -(Real.sin (α + u) - Real.sin α) := by ring
      rw [h1, abs_neg]
      exact abs_sin_sub_sin_le_self α u
    have hg0 : g 0 = 0 := by simp [g]
    have hlo : -(x ^ 2 / 2) ≤ g x := by
      let h : ℝ → ℝ := fun u ↦ g u + u ^ 2 / 2
      have hh_deriv (u : ℝ) : HasDerivAt h ((-Real.sin (α + u) + Real.sin α) + u) u :=
        (hg_deriv u).add (((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring))
      have hmono : MonotoneOn h (Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        · exact fun u _ ↦ (hh_deriv u).continuousAt.continuousWithinAt
        · exact fun u _ ↦ (hh_deriv u).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [(hh_deriv u).deriv]
          have hbu := hbound u
          rw [abs_of_nonneg (interior_subset hu).1] at hbu
          linarith [(abs_le.mp hbu).1]
      have hx := hmono (left_mem_Icc.mpr hx0) (right_mem_Icc.mpr hx0) hx0
      simp only [h, hg0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        add_zero] at hx
      linarith
    have hhi : g x ≤ x ^ 2 / 2 := by
      let h : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - g u
      have hh_deriv (u : ℝ) : HasDerivAt h (u - (-Real.sin (α + u) + Real.sin α)) u :=
        (((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)).sub (hg_deriv u)
      have hmono : MonotoneOn h (Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        · exact fun u _ ↦ (hh_deriv u).continuousAt.continuousWithinAt
        · exact fun u _ ↦ (hh_deriv u).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [(hh_deriv u).deriv]
          have hbu := hbound u
          rw [abs_of_nonneg (interior_subset hu).1] at hbu
          linarith [(abs_le.mp hbu).2]
      have hx := hmono (left_mem_Icc.mpr hx0) (right_mem_Icc.mpr hx0) hx0
      simp only [h, hg0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        sub_zero] at hx
      linarith
    exact abs_le.mpr ⟨hlo, hhi⟩
  rcases le_total 0 δ with hδ | hδ
  · exact hpos θ δ hδ
  · have hneg := hpos (-θ) (-δ) (by linarith)
    have hcos_eq : Real.cos (θ + δ) - (Real.cos θ - δ * Real.sin θ) =
        Real.cos ((-θ) + (-δ)) - (Real.cos (-θ) - (-δ) * Real.sin (-θ)) := by
      have h1 : (-θ) + (-δ) = -(θ + δ) := by ring
      rw [h1, Real.cos_neg, Real.cos_neg, Real.sin_neg]
      ring
    rw [hcos_eq]
    simpa [neg_sq] using hneg

private lemma abs_cos_three_add_sub_le (θ δ : ℝ) :
    |Real.cos (3 * (θ + δ)) - Real.cos (3 * θ)| ≤ 3 * |δ| := by
  have hnonneg : ∀ (α x : ℝ), 0 ≤ x → |Real.cos (α + x) - Real.cos α| ≤ x := by
    intro α x hx
    have hhi : Real.cos (α + x) - Real.cos α ≤ x := by
      let f : ℝ → ℝ := fun t ↦ t - (Real.cos (α + t) - Real.cos α)
      have hf (t : ℝ) : HasDerivAt f (1 + Real.sin (α + t)) t := by
        have hc := (Real.hasDerivAt_cos (α + t)).comp t ((hasDerivAt_id t).const_add α)
        exact ((hasDerivAt_id t).sub (hc.sub_const _)).congr_deriv (by ring)
      have hmono : MonotoneOn f (Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        · exact fun t _ ↦ (hf t).continuousAt.continuousWithinAt
        · exact fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt
        · intro t _; rw [(hf t).deriv]; linarith [Real.neg_one_le_sin (α + t)]
      have hx0 := hmono (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
      simp only [f, add_zero, sub_self] at hx0
      linarith
    have hlo : -x ≤ Real.cos (α + x) - Real.cos α := by
      let f : ℝ → ℝ := fun t ↦ (Real.cos (α + t) - Real.cos α) + t
      have hf (t : ℝ) : HasDerivAt f (-Real.sin (α + t) + 1) t := by
        have hc := (Real.hasDerivAt_cos (α + t)).comp t ((hasDerivAt_id t).const_add α)
        exact ((hc.sub_const _).add (hasDerivAt_id t)).congr_deriv (by ring)
      have hmono : MonotoneOn f (Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        · exact fun t _ ↦ (hf t).continuousAt.continuousWithinAt
        · exact fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt
        · intro t _; rw [(hf t).deriv]; linarith [Real.sin_le_one (α + t)]
      have hx0 := hmono (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
      simp only [f, add_zero, sub_self] at hx0
      linarith
    exact abs_le.mpr ⟨hlo, hhi⟩
  have h1 : 3 * (θ + δ) = 3 * θ + 3 * δ := by ring
  rw [h1]
  rcases le_total 0 δ with hδ | hδ
  · rw [abs_of_nonneg hδ]; exact hnonneg (3 * θ) (3 * δ) (by linarith)
  · rw [abs_of_nonpos hδ]
    have h := hnonneg (3 * θ + 3 * δ) (-3 * δ) (by linarith)
    rw [show 3 * θ + 3 * δ + (-3 * δ) = 3 * θ by ring, abs_sub_comm] at h
    linarith

/-- Closed trigonometric evaluation of `y_B(t)` at `\varepsilon = 1, A_0 = R \in \mathbb{R},
t_0 = 0` (Eq. 262):
`y_B(t) = 2 R \cos t + \frac{R^3}{4}\cos(3 t) - 3 R^3 t \sin t`. -/
theorem anharmonicBareSol_real_eq (R t : ℝ) :
    anharmonicBareSol 1 (R : ℂ) 0 t =
      2 * R * Real.cos t + (R ^ 3 / 4) * Real.cos (3 * t) - 3 * t * R ^ 3 * Real.sin t := by
  have he (u : ℝ) : Complex.exp (Complex.I * (u : ℂ)) =
      (Real.cos u : ℂ) + (Real.sin u : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h3 : (3 * Complex.I * (t : ℂ)) = Complex.I * ((3 * t : ℝ) : ℂ) := by push_cast; ring
  have hns : Complex.normSq (R : ℂ) = R ^ 2 := by simp [Complex.normSq_ofReal]; ring
  have hI : star Complex.I = -Complex.I := by simp
  have hstR : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x ↦ by simp
  have h3re : (3 : ℂ).re = 3 := rfl
  have h3im : (3 : ℂ).im = 0 := rfl
  simp only [anharmonicBareSol, one_mul, one_pow, anharmonicY1, anharmonicY1C,
    anharmonicY3, anharmonicY3C, hns, h3, sub_zero, ← Complex.ofReal_pow]
  rw [he t, he (3 * t)]
  simp only [star_add, star_mul, star_div₀, star_ofNat, star_one, hI, hstR,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, h3re, h3im, Complex.neg_re, Complex.neg_im]
  ring

/-- Time-dependent `O(|R|^5)` matching between `y_R(t)` and `y_B(t)` at `\varepsilon = 1,
A_0 = R, t_0 = 0` (line 319 repaired): for all `R, t \in \mathbb{R}`, the secular
`-3 R^3 t \sin t` term and the `\frac{1}{4} R^3 \cos(3 t)` harmonic match identically, leaving
`|y_R(t) - y_B(t)| \le |R|^5 (\frac{9}{4} t^2 + \frac{9}{8}|t|)`. -/
theorem anharmonic_bare_renorm_match (R t : ℝ) :
    |anharmonicRenormSol R t - anharmonicBareSol 1 (R : ℂ) 0 t| ≤
      |R| ^ 5 * (9 / 4 * t ^ 2 + 9 / 8 * |t|) := by
  let δ : ℝ := 3 / 2 * R ^ 2 * t
  have hdiff : anharmonicRenormSol R t - anharmonicBareSol 1 (R : ℂ) 0 t =
      2 * R * (Real.cos (t + δ) - (Real.cos t - δ * Real.sin t)) +
        (R ^ 3 / 4) * (Real.cos (3 * (t + δ)) - Real.cos (3 * t)) := by
    rw [anharmonicRenormSol_apply, anharmonicBareSol_real_eq]
    have h1 : (1 + 3 / 2 * R ^ 2) * t = t + δ := by dsimp [δ]; ring
    have h3 : 3 * (1 + 3 / 2 * R ^ 2) * t = 3 * (t + δ) := by dsimp [δ]; ring
    rw [h1, h3]
    dsimp [δ]
    ring
  rw [hdiff]
  have htri := abs_add_le
    (2 * R * (Real.cos (t + δ) - (Real.cos t - δ * Real.sin t)))
    ((R ^ 3 / 4) * (Real.cos (3 * (t + δ)) - Real.cos (3 * t)))
  have h1 : |2 * R * (Real.cos (t + δ) - (Real.cos t - δ * Real.sin t))| ≤
      2 * |R| * (δ ^ 2 / 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (abs_cos_add_sub_linear_le t δ) (by positivity)
  have h2 : |(R ^ 3 / 4) * (Real.cos (3 * (t + δ)) - Real.cos (3 * t))| ≤
      (|R| ^ 3 / 4) * (3 * |δ|) := by
    rw [abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left (abs_cos_three_add_sub_le t δ) (by positivity)
  have hδ_sq : δ ^ 2 = (9 / 4) * |R| ^ 4 * t ^ 2 := by
    have hR4 : R ^ 4 = |R| ^ 4 := by
      have hsq := (sq_abs R).symm
      calc R ^ 4 = (R ^ 2) ^ 2 := by ring
        _ = (|R| ^ 2) ^ 2 := by rw [hsq]
        _ = |R| ^ 4 := by ring
    dsimp [δ]
    calc (3 / 2 * R ^ 2 * t) ^ 2 = (9 / 4) * R ^ 4 * t ^ 2 := by ring
      _ = (9 / 4) * |R| ^ 4 * t ^ 2 := by rw [hR4]
  have hδ_abs : |δ| = (3 / 2) * |R| ^ 2 * |t| := by
    dsimp [δ]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_pow, sq_abs]
  rw [hδ_sq] at h1
  rw [hδ_abs] at h2
  linarith [htri, h1, h2]

end ErrataAndMatching

end Papers.arxiv_2502_09136
