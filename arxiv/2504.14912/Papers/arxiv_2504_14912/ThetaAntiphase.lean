module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samali Ghosh, Kevin O'Keeffe, Gourab Kumar
   Sar, Dibakar Ghosh, "Dynamics of pulsating swarmalators on a ring", arXiv:2504.14912 (v1),
   https://arxiv.org/abs/2504.14912v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2504_14912.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pulsating Swarmalators on a Ring: $\theta$-Antiphase Sync State and Jacobian

Formalizes the finite-$N$ $\theta$-antiphase sync state at $J = 0$, its exact order parameters
($r_{2\theta} = 1$, $r_{2x} = 0$ for $N \ge 3$, and $S_\pm$ for even $N = 2m$), its equilibrium
property, its exact partial and Fréchet derivatives, and its Jacobian and characteristic
polynomial in both $(x, \theta)$ and $(\xi, \eta)$ coordinates, under standard Lean axioms.

## Main declarations

- `thetaAntiphaseX`, `thetaAntiphaseTheta`, `thetaAntiphaseState`, `thetaAntiphaseXiEta`:
  finite-$N$ $\theta$-antiphase configuration in $(x, \theta)$ and $(\xi, \eta)$ coordinates.
- `isEquilibrium_thetaAntiphase`: proof that $(x, \theta)$ is an equilibrium at $J = 0$ for all
  $N$ and $K$.
- `orderParam2Theta_thetaAntiphase`, `antiphaseRadiusTheta_thetaAntiphase`,
  `orderParam2X_thetaAntiphase`, `antiphaseRadiusX_thetaAntiphase`,
  `corrRadiusPlus_thetaAntiphase_even`, `corrRadiusMinus_thetaAntiphase_even`: exact finite-$N$
  order parameters.
- `thetaAntiphaseCoeff`, `thetaAntiphaseJacobian`, `toXiEtaMatrix`, `fromXiEtaMatrix`,
  `toXiEtaUnits`, `thetaAntiphaseJacobianXiEta`: stability coefficients $C_i(N)$ and
  $2N \times 2N$ Jacobians at $J = 0$ in $(x, \theta)$ and $(\xi, \eta)$ coordinates.
- `hasDerivAt_swarmalatorVecXTheta_thetaAntiphase`,
  `deriv_swarmalatorVecXTheta_thetaAntiphase`,
  `fderiv_swarmalatorVecXTheta_thetaAntiphase`,
  `fderiv_swarmalatorVecXiEta_thetaAntiphase`: exact partial and Fréchet derivative links and
  $(\xi, \eta)$ coordinate Jacobian conjugation.
- `charpoly_thetaAntiphaseJacobian`, `charpoly_thetaAntiphaseJacobianXiEta`: exact
  characteristic polynomial $X^N \prod_i (X + C_i(N) K)$.

## Source correspondence

- `main_v2-arxiv.tex` (`arXiv:2504.14912v1`), Section III.A
  (line 140) and Section III.B.6 (lines 494–526, Table II).

## Formalization Notes

None in this module; see `ThetaAntiphaseSpectrum.lean` for the Table II ($N = 3$)
sign discrepancy.
-/

public section

namespace Papers.arxiv_2504_14912

open scoped BigOperators
open Polynomial

/-! ### Finite-$N$ $\theta$-Antiphase Configuration and Equilibrium at $J = 0$ -/

/-- Uniformly spaced spatial positions $x_i = 2\pi(i+1)/N$ for the $\theta$-antiphase state. -/
noncomputable def thetaAntiphaseX (N : ℕ) (i : Fin N) : ℝ :=
  2 * Real.pi * ((i.1 : ℝ) + 1) / N

@[simp]
lemma thetaAntiphaseX_apply (N : ℕ) (i : Fin N) :
    thetaAntiphaseX N i = 2 * Real.pi * ((i.1 : ℝ) + 1) / N := by
  rfl

/-- Antiphase angles $\theta_i = \pi \Theta((i+1) - (N/2 + 1))$: $0$ for $i < \lfloor N/2 \rfloor$
and $\pi$ otherwise. -/
noncomputable def thetaAntiphaseTheta (N : ℕ) (i : Fin N) : ℝ :=
  if i.1 < N / 2 then 0 else Real.pi

@[simp]
lemma thetaAntiphaseTheta_apply (N : ℕ) (i : Fin N) :
    thetaAntiphaseTheta N i = if i.1 < N / 2 then 0 else Real.pi := by
  rfl

/-- Combined $2N$-dimensional $\theta$-antiphase state in $(x, \theta)$ coordinates. -/
noncomputable def thetaAntiphaseState (N : ℕ) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim (thetaAntiphaseX N) (thetaAntiphaseTheta N)

@[simp]
lemma thetaAntiphaseState_inl (N : ℕ) (i : Fin N) :
    thetaAntiphaseState N (Sum.inl i) = thetaAntiphaseX N i := by
  rfl

@[simp]
lemma thetaAntiphaseState_inr (N : ℕ) (i : Fin N) :
    thetaAntiphaseState N (Sum.inr i) = thetaAntiphaseTheta N i := by
  rfl

lemma sin_thetaAntiphaseTheta (N : ℕ) (i : Fin N) :
    Real.sin (thetaAntiphaseTheta N i) = 0 := by
  rw [thetaAntiphaseTheta_apply]
  split_ifs <;> simp

lemma cos_thetaAntiphaseTheta (N : ℕ) (i : Fin N) :
    Real.cos (thetaAntiphaseTheta N i) = if i.1 < N / 2 then 1 else -1 := by
  rw [thetaAntiphaseTheta_apply]
  split_ifs <;> simp

/-- Any configuration $(x, \theta)$ with $\sin \theta_i = 0$ for all $i$ is an equilibrium at
$J = 0$ for every $K \in \mathbb{R}$. -/
theorem isEquilibrium_zero_of_sin_eq_zero {N : ℕ} (K : ℝ) (x θ : Fin N → ℝ)
    (hθ : ∀ i : Fin N, Real.sin (θ i) = 0) :
    IsEquilibrium 0 K x θ := by
  rw [isEquilibrium_iff]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp
  · simp [hθ i]

/-- The $\theta$-antiphase configuration is an equilibrium at $J = 0$ for all $N$ and $K$. -/
theorem isEquilibrium_thetaAntiphase (N : ℕ) (K : ℝ) :
    IsEquilibrium 0 K (thetaAntiphaseX N) (thetaAntiphaseTheta N) :=
  isEquilibrium_zero_of_sin_eq_zero K (thetaAntiphaseX N) (thetaAntiphaseTheta N)
    (sin_thetaAntiphaseTheta N)

/-! ### Exact Order Parameters of the $\theta$-Antiphase State -/

/-- For $N \ge 1$, the second-harmonic phase order parameter satisfies $R_{2\theta} = 1$. -/
theorem orderParam2Theta_thetaAntiphase {N : ℕ} (hN : 0 < N) :
    orderParam2Theta (thetaAntiphaseTheta N) = 1 := by
  rw [orderParam2Theta_apply]
  have hterm : ∀ j : Fin N,
      Complex.exp (Complex.I * ((2 * thetaAntiphaseTheta N j : ℝ) : ℂ)) = 1 := by
    intro j
    rw [thetaAntiphaseTheta_apply]
    split_ifs
    · simp
    · have harg : Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_two_pi_mul_I]
  have hsum : ∑ j : Fin N, Complex.exp (Complex.I * ((2 * thetaAntiphaseTheta N j : ℝ) : ℂ)) =
      (N : ℂ) := by
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    simp
  rw [hsum]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [hNc]

/-- For $N \ge 1$, the second-harmonic phase order parameter modulus satisfies $r_{2\theta} = 1$. -/
theorem antiphaseRadiusTheta_thetaAntiphase {N : ℕ} (hN : 0 < N) :
    antiphaseRadiusTheta (thetaAntiphaseTheta N) = 1 := by
  rw [antiphaseRadiusTheta_apply, orderParam2Theta_thetaAntiphase hN, norm_one]

/-- For $N \ge 3$, the second-harmonic spatial order parameter satisfies $R_{2x} = 0$. -/
theorem orderParam2X_thetaAntiphase {N : ℕ} (hN : 3 ≤ N) :
    orderParam2X (thetaAntiphaseX N) = 0 := by
  rw [orderParam2X_apply]
  let ζ : ℂ := Complex.exp (Complex.I * ((4 * Real.pi / N : ℝ) : ℂ))
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have hterm : ∀ j : Fin N,
      Complex.exp (Complex.I * ((2 * thetaAntiphaseX N j : ℝ) : ℂ)) = ζ * ζ ^ j.1 := by
    intro j
    have hpow : ζ ^ j.1 =
        Complex.exp ((j.1 : ℂ) * (Complex.I * ((4 * Real.pi / N : ℝ) : ℂ))) := by
      simpa [ζ] using
        (Complex.exp_nat_mul (Complex.I * ((4 * Real.pi / N : ℝ) : ℂ)) j.1).symm
    rw [hpow, ← Complex.exp_add]
    congr 1
    simp only [thetaAntiphaseX_apply]
    push_cast
    field_simp [hNc]
    ring
  have hsum_fin :
      (∑ j : Fin N, Complex.exp (Complex.I * ((2 * thetaAntiphaseX N j : ℝ) : ℂ))) =
        ζ * ∑ j ∈ Finset.range N, ζ ^ j := by
    simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) N]
  have hζN : ζ ^ N = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (Complex.I * ((4 * Real.pi / N : ℝ) : ℂ)) =
        (2 : ℕ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hNc]
      ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hζne : ζ ≠ 1 := by
    intro h1
    dsimp [ζ] at h1
    rw [mul_comm, Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hre : (4 * Real.pi / N : ℝ) = k * (2 * Real.pi) := by
      have hk' := congrArg (fun z : ℂ => z.im) hk
      simp only [Complex.I_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, mul_zero,
        add_zero, Complex.intCast_re, Complex.intCast_im, zero_mul, mul_one] at hk'
      simpa using hk'
    have hdiv : (2 : ℝ) = (k : ℝ) * N := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi, hNr] at hre
      linarith
    have hk_int : (2 : ℤ) = k * (N : ℤ) := by
      exact_mod_cast hdiv
    have hNle : (N : ℤ) ≤ 2 := by
      have hkpos : 0 < k := by
        nlinarith [show (3 : ℤ) ≤ N by exact_mod_cast hN]
      nlinarith
    have hN3 : (3 : ℤ) ≤ N := by exact_mod_cast hN
    linarith
  have hgeom : ∑ j ∈ Finset.range N, ζ ^ j = 0 := by
    have hmul : (ζ - 1) * ∑ j ∈ Finset.range N, ζ ^ j = ζ ^ N - 1 := by
      simpa [mul_comm] using geom_sum_mul ζ N
    rw [hζN, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζne)
  rw [hsum_fin, hgeom, mul_zero, mul_zero]

/-- For $N \ge 3$, the second-harmonic spatial order parameter modulus satisfies $r_{2x} = 0$. -/
theorem antiphaseRadiusX_thetaAntiphase {N : ℕ} (hN : 3 ≤ N) :
    antiphaseRadiusX (thetaAntiphaseX N) = 0 := by
  rw [antiphaseRadiusX_apply, orderParam2X_thetaAntiphase hN, norm_zero]

/-- For even $N = 2m$, the correlation order parameters coincide: $W_+ = W_-$. -/
theorem orderParamPlus_eq_orderParamMinus_thetaAntiphase_even (m : ℕ) :
    orderParamPlus (thetaAntiphaseX (2 * m)) (thetaAntiphaseTheta (2 * m)) =
      orderParamMinus (thetaAntiphaseX (2 * m)) (thetaAntiphaseTheta (2 * m)) := by
  rw [orderParamPlus_apply, orderParamMinus_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [thetaAntiphaseTheta_apply]
  split_ifs
  · simp
  · have harg :
        Complex.I * ((thetaAntiphaseX (2 * m) j + Real.pi : ℝ) : ℂ) =
          Complex.I * ((thetaAntiphaseX (2 * m) j - Real.pi : ℝ) : ℂ) +
            2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- For even $N = 2m$, the correlation moduli coincide: $S_+ = S_-$. -/
theorem corrRadiusPlus_eq_corrRadiusMinus_thetaAntiphase_even (m : ℕ) :
    corrRadiusPlus (thetaAntiphaseX (2 * m)) (thetaAntiphaseTheta (2 * m)) =
      corrRadiusMinus (thetaAntiphaseX (2 * m)) (thetaAntiphaseTheta (2 * m)) := by
  rw [corrRadiusPlus_apply, corrRadiusMinus_apply,
    orderParamPlus_eq_orderParamMinus_thetaAntiphase_even]

/-- Exact finite-$N$ correlation order parameter modulus
$S_+ = \frac{1}{m \sin(\pi / (2m))}$ for even $N = 2m$ ($m \ge 1$). -/
theorem corrRadiusPlus_thetaAntiphase_even {m : ℕ} (hm : 1 ≤ m) :
    corrRadiusPlus (thetaAntiphaseX (2 * m)) (thetaAntiphaseTheta (2 * m)) =
      1 / ((m : ℝ) * Real.sin (Real.pi / (2 * m))) := by
  rw [corrRadiusPlus_apply, orderParamPlus_apply]
  have hm0 : m ≠ 0 := by omega
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  let w : ℂ := Complex.exp (Complex.I * ((Real.pi / m : ℝ) : ℂ))
  let S : ℂ := ∑ k ∈ Finset.range m, w ^ k
  have hterm_lt : ∀ k : ℕ, k < m →
      Complex.exp (Complex.I *
          ((2 * Real.pi * ((k : ℝ) + 1) / ((2 * m : ℕ) : ℝ) +
            (if k < (2 * m) / 2 then (0 : ℝ) else Real.pi) : ℝ) : ℂ)) =
        w * w ^ k := by
    intro k hk
    have hdiv : k < (2 * m) / 2 := by omega
    rw [ite_eq_left_iff.mpr fun h => absurd hdiv h, add_zero]
    have hpow : w ^ k = Complex.exp ((k : ℂ) * (Complex.I * ((Real.pi / m : ℝ) : ℂ))) := by
      simpa [w] using (Complex.exp_nat_mul (Complex.I * ((Real.pi / m : ℝ) : ℂ)) k).symm
    rw [hpow, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hmc]
    ring
  have hterm_ge : ∀ k : ℕ,
      Complex.exp (Complex.I *
          ((2 * Real.pi * (((m + k : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ) +
            (if m + k < (2 * m) / 2 then (0 : ℝ) else Real.pi) : ℝ) : ℂ)) =
        w * w ^ k := by
    intro k
    have hdiv : ¬(m + k < (2 * m) / 2) := by omega
    rw [ite_eq_right_iff.mpr fun h => absurd h hdiv]
    have hpow : w ^ k = Complex.exp ((k : ℂ) * (Complex.I * ((Real.pi / m : ℝ) : ℂ))) := by
      simpa [w] using (Complex.exp_nat_mul (Complex.I * ((Real.pi / m : ℝ) : ℂ)) k).symm
    have harg : Complex.I *
          ((2 * Real.pi * (((m + k : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ) + Real.pi : ℝ) : ℂ) =
        Complex.I * ((Real.pi / m : ℝ) : ℂ) +
          (k : ℂ) * (Complex.I * ((Real.pi / m : ℝ) : ℂ)) + 2 * Real.pi * Complex.I := by
      push_cast
      field_simp [hmc]
      ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_add, ← hpow]
  have hsum :
      (∑ j : Fin (2 * m), Complex.exp (Complex.I *
          ((thetaAntiphaseX (2 * m) j + thetaAntiphaseTheta (2 * m) j : ℝ) : ℂ))) =
        2 * (w * S) := by
    let f : ℕ → ℂ := fun j => Complex.exp (Complex.I *
        ((2 * Real.pi * ((j : ℝ) + 1) / ((2 * m : ℕ) : ℝ) +
          (if j < (2 * m) / 2 then (0 : ℝ) else Real.pi) : ℝ) : ℂ))
    have hfin :
        (∑ j : Fin (2 * m), Complex.exp (Complex.I *
            ((thetaAntiphaseX (2 * m) j + thetaAntiphaseTheta (2 * m) j : ℝ) : ℂ))) =
          ∑ j ∈ Finset.range (2 * m), f j := by
      simp only [thetaAntiphaseX_apply, thetaAntiphaseTheta_apply]
      exact Fin.sum_univ_eq_sum_range f (2 * m)
    rw [hfin, show 2 * m = m + m by omega, Finset.sum_range_add]
    have hs1 : ∑ k ∈ Finset.range m, f k = w * S := by
      rw [Finset.sum_congr rfl fun k hk => hterm_lt k (Finset.mem_range.mp hk), ← Finset.mul_sum]
    have hs2 : ∑ k ∈ Finset.range m, f (m + k) = w * S := by
      rw [Finset.sum_congr rfl fun k _ => hterm_ge k, ← Finset.mul_sum]
    rw [hs1, hs2, two_mul]
  have hw_m : w ^ m = -1 := by
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    have harg : (m : ℂ) * (Complex.I * ((Real.pi / m : ℝ) : ℂ)) = Real.pi * Complex.I := by
      push_cast
      field_simp [hmc]
    rw [harg, Complex.exp_pi_mul_I]
  have hw_sub : (w - 1) * S = -2 := by
    dsimp [S]
    have hgeom : (w - 1) * ∑ k ∈ Finset.range m, w ^ k = w ^ m - 1 := by
      simpa [mul_comm] using geom_sum_mul w m
    rw [hgeom, hw_m]
    norm_num
  let α : ℝ := Real.pi / (2 * m)
  have hα_pos : 0 < α := by
    dsimp [α]
    positivity
  have hα_lt_pi : α < Real.pi := by
    dsimp [α]
    have h2m : (1 : ℝ) < 2 * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    exact div_lt_self Real.pi_pos h2m
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
  have hw_norm : ‖w - 1‖ = 2 * Real.sin α := by
    have hfac : w - 1 = Complex.exp ((α : ℂ) * Complex.I) *
        (Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-(α : ℂ) * Complex.I)) := by
      dsimp [w]
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : (α : ℂ) * Complex.I + (α : ℂ) * Complex.I =
          Complex.I * ((Real.pi / m : ℝ) : ℂ) := by
        dsimp [α]
        push_cast
        ring
      have h2 : (α : ℂ) * Complex.I + -(α : ℂ) * Complex.I = 0 := by ring
      rw [h1, h2, Complex.exp_zero]
    have hdiff : Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-(α : ℂ) * Complex.I) =
        ((2 * Real.sin α : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, show -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [hfac, hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hS_norm : ‖S‖ = 1 / Real.sin α := by
    have hmul_norm : ‖w - 1‖ * ‖S‖ = 2 := by
      rw [← norm_mul, hw_sub]
      norm_num
    rw [hw_norm] at hmul_norm
    have hsin_ne : Real.sin α ≠ 0 := hsin_pos.ne'
    field_simp [hsin_ne]
    linarith
  have hw_unit : ‖w‖ = 1 := by
    dsimp [w]
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hsum]
  have hcoef : ((2 * m : ℕ) : ℂ)⁻¹ * (2 * (w * S)) = ((m : ℂ)⁻¹) * (w * S) := by
    push_cast
    field_simp [hmc]
  rw [hcoef, norm_mul, norm_mul, hw_unit, one_mul, norm_inv, Complex.norm_natCast, hS_norm]
  dsimp [α]
  field_simp [hmr, hsin_pos.ne']

/-- Exact finite-$N$ correlation order parameter modulus
$S_- = \frac{1}{m \sin(\pi / (2m))}$ for even $N = 2m$ ($m \ge 1$). -/
theorem corrRadiusMinus_thetaAntiphase_even {m : ℕ} (hm : 1 ≤ m) :
    corrRadiusMinus (thetaAntiphaseX (2 * m)) (thetaAntiphaseTheta (2 * m)) =
      1 / ((m : ℝ) * Real.sin (Real.pi / (2 * m))) := by
  rw [← corrRadiusPlus_eq_corrRadiusMinus_thetaAntiphase_even m]
  exact corrRadiusPlus_thetaAntiphase_even hm

/-! ### Stability Coefficients, Jacobian at $J = 0$, and $(\xi, \eta)$ Conjugation -/

/-- Stability coefficient $C_i(N)$ appearing in the $\theta$-antiphase Jacobian eigenvalues
$\lambda_i = -C_i(N) K$. -/
noncomputable def thetaAntiphaseCoeff (N : ℕ) (i : Fin N) : ℝ :=
  (1 / (N : ℝ)) * Real.cos (thetaAntiphaseTheta N i) *
    ∑ j : Fin N, (1 + Real.cos (thetaAntiphaseTheta N j)) *
      Real.cos (thetaAntiphaseX N j - thetaAntiphaseX N i)

@[simp]
lemma thetaAntiphaseCoeff_apply (N : ℕ) (i : Fin N) :
    thetaAntiphaseCoeff N i =
      (1 / (N : ℝ)) * Real.cos (thetaAntiphaseTheta N i) *
        ∑ j : Fin N, (1 + Real.cos (thetaAntiphaseTheta N j)) *
          Real.cos (thetaAntiphaseX N j - thetaAntiphaseX N i) := by
  rfl

/-- Exact $2N \times 2N$ Jacobian matrix of the $(x, \theta)$ flow at the $\theta$-antiphase
state for $J = 0$. -/
noncomputable def thetaAntiphaseJacobian (N : ℕ) (K : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 0 0 (Matrix.diagonal fun i : Fin N => -thetaAntiphaseCoeff N i * K)

theorem thetaAntiphaseJacobian_def (N : ℕ) (K : ℝ) :
    thetaAntiphaseJacobian N K =
      Matrix.fromBlocks 0 0 0
        (Matrix.diagonal fun i : Fin N => -thetaAntiphaseCoeff N i * K) := by
  rfl

@[simp]
lemma thetaAntiphaseJacobian_inl_left (N : ℕ) (K : ℝ) (i : Fin N) (q : Fin N ⊕ Fin N) :
    thetaAntiphaseJacobian N K (Sum.inl i) q = 0 := by
  rw [thetaAntiphaseJacobian_def]
  cases q <;> simp

@[simp]
lemma thetaAntiphaseJacobian_inr_inl (N : ℕ) (K : ℝ) (i j : Fin N) :
    thetaAntiphaseJacobian N K (Sum.inr i) (Sum.inl j) = 0 := by
  rw [thetaAntiphaseJacobian_def]
  simp

@[simp]
lemma thetaAntiphaseJacobian_inr_inr (N : ℕ) (K : ℝ) (i j : Fin N) :
    thetaAntiphaseJacobian N K (Sum.inr i) (Sum.inr j) =
      if i = j then -thetaAntiphaseCoeff N i * K else 0 := by
  rw [thetaAntiphaseJacobian_def]
  simp [Matrix.diagonal_apply]

private lemma differentiableAt_swarmalatorVecXTheta_zero {N : ℕ} (K : ℝ)
    (z : Fin N ⊕ Fin N → ℝ) :
    DifferentiableAt ℝ (swarmalatorVecXTheta (N := N) 0 K) z := by
  refine differentiableAt_pi.mpr fun p => ?_
  cases p with
  | inl i =>
    have hfun : (fun w => swarmalatorVecXTheta (N := N) 0 K w (Sum.inl i)) = fun _ => 0 := by
      ext w
      simp [swarmalatorVecXTheta_apply_inl, velocityX_apply]
    rw [hfun]
    exact differentiableAt_const 0
  | inr i =>
    have hfun : (fun w => swarmalatorVecXTheta (N := N) 0 K w (Sum.inr i)) = fun w =>
        -(K / N) * ∑ j : Fin N,
          Real.sin (w (Sum.inr i)) * (1 + Real.cos (w (Sum.inr j))) *
            Real.cos (w (Sum.inl j) - w (Sum.inl i)) := by
      ext w
      simp [swarmalatorVecXTheta_apply_inr, velocityTheta_apply]
    rw [hfun]
    have hsum : DifferentiableAt ℝ (fun w : Fin N ⊕ Fin N → ℝ => ∑ j : Fin N,
        Real.sin (w (Sum.inr i)) * (1 + Real.cos (w (Sum.inr j))) *
          Real.cos (w (Sum.inl j) - w (Sum.inl i))) z := by
      refine DifferentiableAt.fun_sum fun j _ => ?_
      have hsin : DifferentiableAt ℝ (fun w : Fin N ⊕ Fin N → ℝ => Real.sin (w (Sum.inr i))) z :=
        Real.differentiableAt_sin.comp z
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Sum.inr i)).differentiableAt
      have hcos1 : DifferentiableAt ℝ
          (fun w : Fin N ⊕ Fin N → ℝ => 1 + Real.cos (w (Sum.inr j))) z :=
        (differentiableAt_const (1 : ℝ)).add
          (Real.differentiableAt_cos.comp z
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Sum.inr j)).differentiableAt)
      have hcos2 : DifferentiableAt ℝ
          (fun w : Fin N ⊕ Fin N → ℝ => Real.cos (w (Sum.inl j) - w (Sum.inl i))) z :=
        Real.differentiableAt_cos.comp z
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
              (Sum.inl j)).differentiableAt).sub
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Sum.inl i)).differentiableAt)
      exact (hsin.mul hcos1).mul hcos2
    exact hsum.const_mul _

private lemma hasDerivAt_update_sum {N : ℕ} (z : Fin N ⊕ Fin N → ℝ)
    (q r : Fin N ⊕ Fin N) :
    HasDerivAt (fun t : ℝ => Function.update z q (z q + t) r)
      (if r = q then (1 : ℝ) else 0) 0 := by
  by_cases hrq : r = q
  · subst hrq
    simpa [Function.update_self] using (hasDerivAt_id (0 : ℝ)).const_add (z r)
  · simpa [Function.update_of_ne hrq, hrq] using hasDerivAt_const (0 : ℝ) (z r)

/-- Exact partial derivatives of `swarmalatorVecXTheta 0 K` at `thetaAntiphaseState N` agree
with `thetaAntiphaseJacobian N K`. -/
theorem hasDerivAt_swarmalatorVecXTheta_thetaAntiphase (N : ℕ) (K : ℝ)
    (p q : Fin N ⊕ Fin N) :
    HasDerivAt
      (fun t : ℝ =>
        swarmalatorVecXTheta 0 K
          (Function.update (thetaAntiphaseState N) q (thetaAntiphaseState N q + t)) p)
      (thetaAntiphaseJacobian N K p q) 0 := by
  let z₀ := thetaAntiphaseState N
  cases p with
  | inl i =>
    have hfun : (fun t : ℝ =>
        swarmalatorVecXTheta 0 K (Function.update z₀ q (z₀ q + t)) (Sum.inl i)) =
        fun _ => 0 := by
      ext t
      simp [swarmalatorVecXTheta_apply_inl, velocityX_apply]
    rw [hfun, thetaAntiphaseJacobian_inl_left]
    exact hasDerivAt_const 0 0
  | inr i =>
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ j : Fin N,
          Real.sin (Function.update z₀ q (z₀ q + t) (Sum.inr i)) *
            (1 + Real.cos (Function.update z₀ q (z₀ q + t) (Sum.inr j))) *
            Real.cos (Function.update z₀ q (z₀ q + t) (Sum.inl j) -
              Function.update z₀ q (z₀ q + t) (Sum.inl i)))
        (∑ j : Fin N,
          Real.cos (thetaAntiphaseTheta N i) * (if Sum.inr i = q then (1 : ℝ) else 0) *
            (1 + Real.cos (thetaAntiphaseTheta N j)) *
            Real.cos (thetaAntiphaseX N j - thetaAntiphaseX N i)) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have h1 : HasDerivAt
          (fun t : ℝ => Real.sin (Function.update z₀ q (z₀ q + t) (Sum.inr i)))
          (Real.cos (thetaAntiphaseTheta N i) * (if Sum.inr i = q then (1 : ℝ) else 0)) 0 := by
        have hc :=
          (Real.hasDerivAt_sin (Function.update z₀ q (z₀ q + 0) (Sum.inr i))).comp 0
            (hasDerivAt_update_sum z₀ q (Sum.inr i))
        simpa [z₀, Function.comp_def] using hc
      have h2 : HasDerivAt
          (fun t : ℝ => 1 + Real.cos (Function.update z₀ q (z₀ q + t) (Sum.inr j)))
          (-Real.sin (thetaAntiphaseTheta N j) *
            (if Sum.inr j = q then (1 : ℝ) else 0)) 0 := by
        have hc :=
          (Real.hasDerivAt_cos (Function.update z₀ q (z₀ q + 0) (Sum.inr j))).comp 0
            (hasDerivAt_update_sum z₀ q (Sum.inr j))
        simpa [z₀, Function.comp_def] using hc.const_add (1 : ℝ)
      have h3 : HasDerivAt
          (fun t : ℝ => Real.cos (Function.update z₀ q (z₀ q + t) (Sum.inl j) -
            Function.update z₀ q (z₀ q + t) (Sum.inl i)))
          (-Real.sin (thetaAntiphaseX N j - thetaAntiphaseX N i) *
            ((if Sum.inl j = q then (1 : ℝ) else 0) -
              (if Sum.inl i = q then (1 : ℝ) else 0))) 0 := by
        have hsub := (hasDerivAt_update_sum z₀ q (Sum.inl j)).sub
          (hasDerivAt_update_sum z₀ q (Sum.inl i))
        have hc :=
          (Real.hasDerivAt_cos
            (Function.update z₀ q (z₀ q + 0) (Sum.inl j) -
              Function.update z₀ q (z₀ q + 0) (Sum.inl i))).comp 0 hsub
        simpa [z₀, Function.comp_def] using hc
      have h123 : HasDerivAt
          (fun t : ℝ =>
            Real.sin (Function.update z₀ q (z₀ q + t) (Sum.inr i)) *
              (1 + Real.cos (Function.update z₀ q (z₀ q + t) (Sum.inr j))) *
              Real.cos (Function.update z₀ q (z₀ q + t) (Sum.inl j) -
                Function.update z₀ q (z₀ q + t) (Sum.inl i))) _ 0 :=
        (h1.mul h2).mul h3
      simpa only [Pi.mul_apply, add_zero, Function.update_eq_self, z₀,
        thetaAntiphaseState_inl, thetaAntiphaseState_inr, sin_thetaAntiphaseTheta,
        zero_mul, neg_zero, mul_zero] using h123
    have hvel := hsum.const_mul (-(K / N))
    have hfun : (fun t : ℝ =>
        swarmalatorVecXTheta 0 K (Function.update z₀ q (z₀ q + t)) (Sum.inr i)) =
        fun t : ℝ => -(K / N) * ∑ j : Fin N,
          Real.sin (Function.update z₀ q (z₀ q + t) (Sum.inr i)) *
            (1 + Real.cos (Function.update z₀ q (z₀ q + t) (Sum.inr j))) *
            Real.cos (Function.update z₀ q (z₀ q + t) (Sum.inl j) -
              Function.update z₀ q (z₀ q + t) (Sum.inl i)) := by
      ext t
      simp [swarmalatorVecXTheta_apply_inr, velocityTheta_apply, Function.comp_apply]
    rw [hfun]
    convert hvel using 1
    cases q with
    | inl k =>
      simp
    | inr k =>
      by_cases hik : i = k
      · subst hik
        simp only [thetaAntiphaseJacobian_inr_inr, ↓reduceIte, thetaAntiphaseCoeff_apply,
          mul_one]
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
        ring
      · simp [thetaAntiphaseJacobian_inr_inr, hik]

/-- Coordinate partial derivatives of `swarmalatorVecXTheta 0 K` at `thetaAntiphaseState N`
equal `thetaAntiphaseJacobian N K`. -/
theorem deriv_swarmalatorVecXTheta_thetaAntiphase (N : ℕ) (K : ℝ)
    (p q : Fin N ⊕ Fin N) :
    deriv (fun t : ℝ =>
        swarmalatorVecXTheta 0 K
          (Function.update (thetaAntiphaseState N) q (thetaAntiphaseState N q + t)) p) 0 =
      thetaAntiphaseJacobian N K p q :=
  (hasDerivAt_swarmalatorVecXTheta_thetaAntiphase N K p q).deriv

/-- Exact Fréchet derivative link: at `thetaAntiphaseState N`, the Fréchet derivative of
`swarmalatorVecXTheta 0 K` acts as multiplication by `thetaAntiphaseJacobian N K`. -/
theorem fderiv_swarmalatorVecXTheta_thetaAntiphase (N : ℕ) (K : ℝ)
    (v : Fin N ⊕ Fin N → ℝ) (p : Fin N ⊕ Fin N) :
    fderiv ℝ (@swarmalatorVecXTheta N 0 K) (thetaAntiphaseState N) v p =
      Matrix.mulVec (thetaAntiphaseJacobian N K) v p := by
  let z₀ := thetaAntiphaseState N
  have hsingle : ∀ q : Fin N ⊕ Fin N,
      fderiv ℝ (@swarmalatorVecXTheta N 0 K) z₀ (Pi.single q 1) p =
        thetaAntiphaseJacobian N K p q := by
    intro q
    have hupd : (fun t : ℝ => Function.update z₀ q (z₀ q + t)) =
        fun t : ℝ => z₀ + t • Pi.single q (1 : ℝ) := by
      ext t r
      by_cases hr : r = q
      · subst hr
        simp [Function.update_self]
      · simp [hr]
    have hline : HasDerivAt (fun t : ℝ => Function.update z₀ q (z₀ q + t))
        (Pi.single q (1 : ℝ)) 0 := by
      rw [hupd]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single q (1 : ℝ))).const_add z₀
    have h0 : Function.update z₀ q (z₀ q + 0) = z₀ := by simp
    have hf := (@differentiableAt_swarmalatorVecXTheta_zero N K z₀).hasFDerivAt
    rw [← h0] at hf
    have hcomp := hf.comp_hasDerivAt 0 hline
    have hproj :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) p).hasFDerivAt.comp_hasDerivAt
        0 hcomp).deriv
    have h1 : deriv (fun t : ℝ =>
        @swarmalatorVecXTheta N 0 K (Function.update z₀ q (z₀ q + t)) p) 0 =
        fderiv ℝ (@swarmalatorVecXTheta N 0 K) z₀ (Pi.single q 1) p := by
      simpa [Function.comp_def] using hproj
    rw [← h1]
    exact deriv_swarmalatorVecXTheta_thetaAntiphase N K p q
  have hv : v = ∑ q : Fin N ⊕ Fin N, v q • Pi.single q (1 : ℝ) := by
    ext r
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hsingle, mul_comm]

/-- Change-of-coordinates matrix $T = \begin{pmatrix} I & I \\ I & -I \end{pmatrix}$ mapping
$(x, \theta)$ to $(\xi, \eta) = (x + \theta, x - \theta)$. -/
def toXiEtaMatrix (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 1 1 1 (-1)

/-- Inverse change-of-coordinates matrix
$T^{-1} = \frac{1}{2}\begin{pmatrix} I & I \\ I & -I \end{pmatrix}$ mapping $(\xi, \eta)$ back
to $(x, \theta)$. -/
noncomputable def fromXiEtaMatrix (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) (-(1 / 2 : ℝ) • 1)

lemma toXiEtaMatrix_mul_fromXiEtaMatrix (N : ℕ) :
    toXiEtaMatrix N * fromXiEtaMatrix N = 1 := by
  dsimp [toXiEtaMatrix, fromXiEtaMatrix]
  rw [Matrix.fromBlocks_multiply]
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp [Matrix.one_apply] <;> split_ifs <;> norm_num

lemma fromXiEtaMatrix_mul_toXiEtaMatrix (N : ℕ) :
    fromXiEtaMatrix N * toXiEtaMatrix N = 1 := by
  dsimp [toXiEtaMatrix, fromXiEtaMatrix]
  rw [Matrix.fromBlocks_multiply]
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp [Matrix.one_apply] <;> split_ifs <;> norm_num

/-- Invertible matrix unit packaging the $(x, \theta) \leftrightarrow (\xi, \eta)$ coordinate
change. -/
noncomputable def toXiEtaUnits (N : ℕ) : (Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)ˣ where
  val := toXiEtaMatrix N
  inv := fromXiEtaMatrix N
  val_inv := toXiEtaMatrix_mul_fromXiEtaMatrix N
  inv_val := fromXiEtaMatrix_mul_toXiEtaMatrix N

/-- The $\theta$-antiphase equilibrium state in $(\xi, \eta)$ coordinates. -/
noncomputable def thetaAntiphaseXiEta (N : ℕ) : Fin N ⊕ Fin N → ℝ :=
  Matrix.mulVec (toXiEtaMatrix N) (thetaAntiphaseState N)

/-- Exact $2N \times 2N$ Jacobian matrix in $(\xi, \eta)$ coordinates at $J = 0$, related to
`thetaAntiphaseJacobian N K` by conjugation with `toXiEtaMatrix N`. -/
noncomputable def thetaAntiphaseJacobianXiEta (N : ℕ) (K : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  toXiEtaMatrix N * thetaAntiphaseJacobian N K * fromXiEtaMatrix N

theorem thetaAntiphaseJacobianXiEta_eq_blocks (N : ℕ) (K : ℝ) :
    thetaAntiphaseJacobianXiEta N K =
      Matrix.fromBlocks
        (Matrix.diagonal fun i : Fin N => -(thetaAntiphaseCoeff N i * K) / 2)
        (Matrix.diagonal fun i : Fin N => (thetaAntiphaseCoeff N i * K) / 2)
        (Matrix.diagonal fun i : Fin N => (thetaAntiphaseCoeff N i * K) / 2)
        (Matrix.diagonal fun i : Fin N => -(thetaAntiphaseCoeff N i * K) / 2) := by
  dsimp [thetaAntiphaseJacobianXiEta, toXiEtaMatrix, fromXiEtaMatrix, thetaAntiphaseJacobian]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp [Matrix.diagonal_apply] <;> split_ifs <;> ring

private lemma swarmalatorVecXiEta_eq_conj {N : ℕ} (J K : ℝ) (w : Fin N ⊕ Fin N → ℝ) :
    swarmalatorVecXiEta J K w =
      Matrix.mulVec (toXiEtaMatrix N)
        (swarmalatorVecXTheta J K (Matrix.mulVec (fromXiEtaMatrix N) w)) := by
  let x : Fin N → ℝ := fun j => (w (Sum.inl j) + w (Sum.inr j)) / 2
  let θ : Fin N → ℝ := fun j => (w (Sum.inl j) - w (Sum.inr j)) / 2
  have hfrom_inl : Matrix.mulVec (fromXiEtaMatrix N) w ∘ Sum.inl = x := by
    ext j
    simp only [Function.comp_apply, x, fromXiEtaMatrix, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, ite_mul,
      mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hfrom_inr : Matrix.mulVec (fromXiEtaMatrix N) w ∘ Sum.inr = θ := by
    ext j
    simp only [Function.comp_apply, θ, fromXiEtaMatrix, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, ite_mul,
      mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hsum_coord : sumCoord x θ = w ∘ Sum.inl := by
    ext j
    simp only [sumCoord_apply, Function.comp_apply, x, θ]
    ring
  have hdiff_coord : diffCoord x θ = w ∘ Sum.inr := by
    ext j
    simp only [diffCoord_apply, Function.comp_apply, x, θ]
    ring
  ext p
  rcases p with i | i
  · simp only [swarmalatorVecXiEta_apply_inl, ← hsum_coord, ← hdiff_coord,
      ← velocityX_add_velocityTheta_eq_velocityXi, toXiEtaMatrix, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, swarmalatorVecXTheta_apply_inl, swarmalatorVecXTheta_apply_inr,
      hfrom_inl, hfrom_inr]
  · simp only [swarmalatorVecXiEta_apply_inr, ← hsum_coord, ← hdiff_coord,
      ← velocityX_sub_velocityTheta_eq_velocityEta, toXiEtaMatrix, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.neg_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, neg_mul, neg_ite,
      neg_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      swarmalatorVecXTheta_apply_inl, swarmalatorVecXTheta_apply_inr, hfrom_inl, hfrom_inr]
    ring

/-- Exact Fréchet derivative conjugation in $(\xi, \eta)$ coordinates: at
`thetaAntiphaseXiEta N`, the Fréchet derivative of `swarmalatorVecXiEta 0 K` acts as
multiplication by `thetaAntiphaseJacobianXiEta N K`. -/
theorem fderiv_swarmalatorVecXiEta_thetaAntiphase (N : ℕ) (K : ℝ)
    (v : Fin N ⊕ Fin N → ℝ) (p : Fin N ⊕ Fin N) :
    fderiv ℝ (@swarmalatorVecXiEta N 0 K) (thetaAntiphaseXiEta N) v p =
      Matrix.mulVec (thetaAntiphaseJacobianXiEta N K) v p := by
  let proj : (Fin N ⊕ Fin N) → ((Fin N ⊕ Fin N → ℝ) →L[ℝ] ℝ) :=
    fun q => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) q
  let L₁ : (Fin N ⊕ Fin N → ℝ) →L[ℝ] (Fin N ⊕ Fin N → ℝ) :=
    ContinuousLinearMap.pi fun q => match q with
      | Sum.inl i => proj (Sum.inl i) + proj (Sum.inr i)
      | Sum.inr i => proj (Sum.inl i) - proj (Sum.inr i)
  let L₂ : (Fin N ⊕ Fin N → ℝ) →L[ℝ] (Fin N ⊕ Fin N → ℝ) :=
    ContinuousLinearMap.pi fun q => match q with
      | Sum.inl i => (1 / 2 : ℝ) • (proj (Sum.inl i) + proj (Sum.inr i))
      | Sum.inr i => (1 / 2 : ℝ) • (proj (Sum.inl i) - proj (Sum.inr i))
  have hL₁ : ∀ w, L₁ w = Matrix.mulVec (toXiEtaMatrix N) w := by
    intro w
    ext q
    rcases q with i | i <;>
      simp [L₁, proj, toXiEtaMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.one_apply, ite_mul, Finset.sum_ite_eq, Finset.mem_univ]
    ring
  have hL₂ : ∀ w, L₂ w = Matrix.mulVec (fromXiEtaMatrix N) w := by
    intro w
    ext q
    rcases q with i | i <;>
      simp [L₂, proj, fromXiEtaMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.one_apply, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.mem_univ]
    ring
  have hfun : @swarmalatorVecXiEta N 0 K =
      fun w => L₁ (@swarmalatorVecXTheta N 0 K (L₂ w)) := by
    ext w
    rw [swarmalatorVecXiEta_eq_conj, hL₁, hL₂]
  have hz : L₂ (thetaAntiphaseXiEta N) = thetaAntiphaseState N := by
    rw [hL₂, thetaAntiphaseXiEta, Matrix.mulVec_mulVec, fromXiEtaMatrix_mul_toXiEtaMatrix,
      Matrix.one_mulVec]
  have hf1 : HasFDerivAt (@swarmalatorVecXTheta N 0 K)
      (fderiv ℝ (@swarmalatorVecXTheta N 0 K) (thetaAntiphaseState N))
      (L₂ (thetaAntiphaseXiEta N)) := by
    rw [hz]
    exact (@differentiableAt_swarmalatorVecXTheta_zero N K (thetaAntiphaseState N)).hasFDerivAt
  have hf2 : HasFDerivAt (fun w => L₁ (@swarmalatorVecXTheta N 0 K (L₂ w)))
      (L₁.comp ((fderiv ℝ (@swarmalatorVecXTheta N 0 K) (thetaAntiphaseState N)).comp L₂))
      (thetaAntiphaseXiEta N) :=
    L₁.hasFDerivAt.comp (thetaAntiphaseXiEta N) (hf1.comp (thetaAntiphaseXiEta N) L₂.hasFDerivAt)
  rw [hfun, hf2.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have hinner : fderiv ℝ (@swarmalatorVecXTheta N 0 K) (thetaAntiphaseState N) (L₂ v) =
      Matrix.mulVec (thetaAntiphaseJacobian N K) (Matrix.mulVec (fromXiEtaMatrix N) v) := by
    ext q
    rw [fderiv_swarmalatorVecXTheta_thetaAntiphase, hL₂]
  rw [hL₁, hinner, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, thetaAntiphaseJacobianXiEta,
    Matrix.mul_assoc]

/-! ### Exact Characteristic Polynomial -/

/-- Exact characteristic polynomial of the $\theta$-antiphase Jacobian (Table II, line 521):
$\chi(X) = X^N \prod_{i=1}^N (X + C_i(N) K)$. -/
theorem charpoly_thetaAntiphaseJacobian (N : ℕ) (K : ℝ) :
    (thetaAntiphaseJacobian N K).charpoly =
      Polynomial.X ^ N *
        ∏ i : Fin N, (Polynomial.X + Polynomial.C (thetaAntiphaseCoeff N i * K)) := by
  rw [thetaAntiphaseJacobian_def, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero,
    Fintype.card_fin, Matrix.charpoly_diagonal]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [neg_mul, Polynomial.C_neg, sub_neg_eq_add]

/-- The $(\xi, \eta)$-coordinate Jacobian `thetaAntiphaseJacobianXiEta N K` has the exact same
characteristic polynomial as `thetaAntiphaseJacobian N K`. -/
theorem charpoly_thetaAntiphaseJacobianXiEta (N : ℕ) (K : ℝ) :
    (thetaAntiphaseJacobianXiEta N K).charpoly =
      Polynomial.X ^ N *
        ∏ i : Fin N, (Polynomial.X + Polynomial.C (thetaAntiphaseCoeff N i * K)) := by
  have hval : (toXiEtaUnits N : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) =
      toXiEtaMatrix N := rfl
  have hinv : (toXiEtaUnits N : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)⁻¹ =
      fromXiEtaMatrix N :=
    Matrix.inv_eq_right_inv (toXiEtaMatrix_mul_fromXiEtaMatrix N)
  rw [thetaAntiphaseJacobianXiEta, ← hval, ← hinv, Matrix.charpoly_units_conj,
    charpoly_thetaAntiphaseJacobian]

end Papers.arxiv_2504_14912
