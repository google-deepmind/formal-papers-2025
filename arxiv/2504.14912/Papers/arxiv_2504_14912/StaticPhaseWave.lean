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

public import Papers.arxiv_2504_14912.StaticPi
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Static Phase Wave State and Linear Stability Spectrum

Formalizes Section III.A and Section III.B.2 of Ghosh, O'Keeffe, Sar, and Ghosh on the static
phase wave collective state of the 1D pulsating swarmalator model on the ring, its order
parameters, its equilibrium condition $K = 0$, its $2N \times 2N$ Jacobian in $(\xi, \eta)$
coordinates, its discrete Fourier diagonalization, and its exact eigenvalue multiplicities,
under standard Lean axioms.

## Main declarations

- `phaseWaveX`, `phaseWaveThetaPlus`, `phaseWaveThetaMinus`: full-circle clockwise and
  counterclockwise static phase wave configurations $x_i = 2\pi i / N$,
  $\theta_i = \mp x_i + C$.
- `orderParamX_phaseWaveX`, `orderParamTheta_phaseWaveThetaPlus`,
  `orderParamPlus_phaseWaveThetaPlus`, `orderParamMinus_phaseWaveThetaPlus`,
  `orderParam2X_phaseWaveX`, `orderParam2Theta_phaseWaveThetaPlus`: exact complex order parameters
  and moduli $r_x = r_\theta = 0$ ($N \ge 2$), $(S_+, S_-) = (1, 0)$ or $(0, 1)$ ($N \ge 3$), and
  $r_{2x} = r_{2\theta} = 0$ ($N \ge 3$).
- `isEquilibrium_phaseWaveThetaPlus_iff`, `isEquilibrium_phaseWaveThetaPlus_zero_K`,
  `not_isEquilibrium_phaseWaveThetaPlus_three`: equilibrium characterization and $K \ne 0$
  non-equilibrium counterexample at $N = 3, C = 0$.
- `phaseWaveXiEta`, `sum_cos_erase_phaseWave`, `matA2`, `matA3`, `staticPhaseWaveJacobian`,
  `staticPhaseWaveJacobian_zero`, `fderiv_swarmalatorVecXiEta_phaseWave`: $(\xi, \eta)$
  equilibrium, cosine sum (Eq. (26)), coupling blocks $\mathbf{A}_2, \mathbf{A}_3$,
  $2N \times 2N$ Jacobian (Eq. (28)), and Fréchet derivative link at $K = 0$.
- `charpoly_fromBlocks_repeat_row`, `charpoly_matA0_add_matA2`,
  `charpoly_staticPhaseWaveJacobian`, `charpoly_staticPhaseWaveJacobian_two`,
  `charpoly_staticPhaseWaveJacobian_three`, `charpoly_staticPhaseWaveJacobian_four`,
  `charpoly_staticPhaseWaveJacobian_four_ne_table1`, `charpoly_staticPhaseWaveJacobian_ge_five`,
  `staticPhaseWaveJacobian_stable_iff`: exact characteristic polynomials, Table I
  evaluations, and linear stability threshold $J > 0$.

## Source correspondence

- `main_v2-arxiv.tex` (`arXiv:2504.14912v1`), Section III.A
  (`Collective states`, line 138) and Section III.B.2 (`Stability of the static phase wave state`,
  lines 262–337, Table I).

## Source clarificatory notes

- Line 269 prints $N_\eta$ in the bottom-left block of $M_{spw}$; the actual partial derivative
  block $\partial \dot{\eta}_i / \partial \xi_j$ is $N_\xi$, as written in lines 291 and 308.
- Table I (row $N = 4$, line 331) prints $(0, 6), (-J/2, 2)$; for $N = 4$ the exact
  characteristic polynomial is $X^5 (X + J/2) (X + J/4)^2$, so $(0, -J/2, -J/4)$ have
  multiplicities $(5, 1, 2)$, matching the general $N \ge 3$ formula
  $X^{N+1}(X + J/2)^{N-3}(X + J/4)^2$ (`charpoly_staticPhaseWaveJacobian_four`,
  `charpoly_staticPhaseWaveJacobian_four_ne_table1`).
-/

public section

namespace Papers.arxiv_2504_14912

open scoped BigOperators Matrix

/-! ### Roots of Unity and Discrete Trigonometric Sums -/

private lemma exp_two_pi_mul_I_int (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨k, by ring⟩

private lemma exp_two_pi_div_ne_one {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : ¬ ((N : ℤ) ∣ m)) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) ≠ 1 := by
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨k, hk⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmc : (m : ℂ) = ((k * N : ℤ) : ℂ) := by
    have h1 : 2 * Real.pi * Complex.I * (m : ℂ) =
        2 * Real.pi * Complex.I * ((k : ℂ) * (N : ℂ)) := by
      calc 2 * Real.pi * Complex.I * (m : ℂ)
          = (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) * (N : ℂ) := by
              rw [div_mul_cancel₀ _ hN0]
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by rw [hk]
        _ = 2 * Real.pi * Complex.I * ((k : ℂ) * (N : ℂ)) := by ring
    have h2 := mul_left_cancel₀ hpi h1
    push_cast; exact h2
  have hmZ' : m = k * (N : ℤ) := by exact_mod_cast hmc
  exact hm ⟨k, hmZ'.trans (mul_comm k _)⟩

private lemma sum_exp_two_pi_mul_div_eq_zero {N : ℕ} (hN : 0 < N) {m : ℤ}
    (hm : ¬ ((N : ℤ) ∣ m)) :
    ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j.1 : ℂ) / (N : ℂ)) = 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  have hterm : ∀ j : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j.1 : ℂ) / (N : ℂ)) = ω ^ j.1 := by
    intro j; dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ω ^ k)]
  have hgeom := geom_sum_mul ω N
  have hωN : ω ^ N = 1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
        2 * Real.pi * Complex.I * (m : ℂ) := by field_simp
    rw [harg, exp_two_pi_mul_I_int]
  rw [hωN, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (exp_two_pi_div_ne_one hN hm))

private lemma sum_exp_int_sub_div_eq_zero {N : ℕ} (hN : 0 < N) {m : ℤ}
    (hm : ¬ ((N : ℤ) ∣ m)) (c : ℝ) :
    ∑ j : Fin N,
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * (j.1 : ℝ) / N + c : ℝ) : ℂ)) = 0 := by
  have hterm : ∀ j : Fin N,
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * (j.1 : ℝ) / N + c : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j.1 : ℂ) / (N : ℂ)) := by
    intro j; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_exp_two_pi_mul_div_eq_zero hN hm, mul_zero]

private lemma not_dvd_of_abs_lt {N : ℕ} {m : ℤ} (hm0 : m ≠ 0) (hmN : |m| < N) :
    ¬ ((N : ℤ) ∣ m) := by
  intro ⟨k, hk⟩
  rcases lt_trichotomy k 0 with hk0 | rfl | hk1
  · have : m ≤ -(N : ℤ) := by nlinarith
    have := abs_of_neg (by omega : m < 0); omega
  · simp only [mul_zero] at hk; exact hm0 hk
  · have : (N : ℤ) ≤ m := by nlinarith
    have := abs_of_pos (by omega : 0 < m); omega

private lemma sum_cos_two_pi_sub_div_eq_zero {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    ∑ j : Fin N, Real.cos (2 * Real.pi * ((i.1 : ℝ) - (j.1 : ℝ)) / N) = 0 := by
  have hndvd : ¬ ((N : ℤ) ∣ -1) := not_dvd_of_abs_lt (by omega) (by norm_num; omega)
  have h0 : (∑ j : Fin N,
      Complex.exp (Complex.I *
        ((2 * Real.pi * (-1 : ℤ) * (j.1 : ℝ) / N +
          2 * Real.pi * (i.1 : ℝ) / N : ℝ) : ℂ))).re = 0 := by
    rw [sum_exp_int_sub_div_eq_zero (by omega) hndvd, Complex.zero_re]
  rw [Complex.re_sum] at h0
  convert h0 using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have harg : Complex.I *
      ((2 * Real.pi * (-1 : ℤ) * (j.1 : ℝ) / N + 2 * Real.pi * (i.1 : ℝ) / N : ℝ) : ℂ) =
      ((2 * Real.pi * ((i.1 : ℝ) - (j.1 : ℝ)) / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one]
  norm_cast; simp

/-! ### Static Phase Wave Configurations and Order Parameters -/

/-- Spatial coordinates of the full-circle static phase wave $x_i = 2\pi i / N$ (line 138). -/
noncomputable def phaseWaveX (N : ℕ) : Fin N → ℝ :=
  fun i => 2 * Real.pi * (i.1 : ℝ) / N

@[simp]
lemma phaseWaveX_apply (N : ℕ) (i : Fin N) :
    phaseWaveX N i = 2 * Real.pi * (i.1 : ℝ) / N := by rfl

/-- Counterclockwise static phase wave phases $\theta_i = -x_i + C$, locking $\xi_i = C$ and
splaying $\eta_i = 2x_i - C$ (line 138). -/
noncomputable def phaseWaveThetaPlus (N : ℕ) (C : ℝ) : Fin N → ℝ :=
  fun i => -phaseWaveX N i + C

@[simp]
lemma phaseWaveThetaPlus_apply (N : ℕ) (C : ℝ) (i : Fin N) :
    phaseWaveThetaPlus N C i = -phaseWaveX N i + C := by rfl

/-- Clockwise static phase wave phases $\theta_i = x_i + C$, splaying $\xi_i = 2x_i + C$ and
locking $\eta_i = -C$ (line 138). -/
noncomputable def phaseWaveThetaMinus (N : ℕ) (C : ℝ) : Fin N → ℝ :=
  fun i => phaseWaveX N i + C

@[simp]
lemma phaseWaveThetaMinus_apply (N : ℕ) (C : ℝ) (i : Fin N) :
    phaseWaveThetaMinus N C i = phaseWaveX N i + C := by rfl

/-- In the counterclockwise phase wave, $\xi_i = x_i + \theta_i = C$ is locked. -/
lemma sumCoord_phaseWaveThetaPlus (N : ℕ) (C : ℝ) (i : Fin N) :
    sumCoord (phaseWaveX N) (phaseWaveThetaPlus N C) i = C := by
  simp [sumCoord_apply, phaseWaveThetaPlus_apply]

/-- In the clockwise phase wave, $\eta_i = x_i - \theta_i = -C$ is locked. -/
lemma diffCoord_phaseWaveThetaMinus (N : ℕ) (C : ℝ) (i : Fin N) :
    diffCoord (phaseWaveX N) (phaseWaveThetaMinus N C) i = -C := by
  simp [diffCoord_apply, phaseWaveThetaMinus_apply]

private lemma sum_sin_phaseWaveX_sub (N : ℕ) (i : Fin N) :
    ∑ j : Fin N, Real.sin (phaseWaveX N j - phaseWaveX N i) = 0 := by
  rcases lt_or_ge N 2 with hN | hN
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hij : j = i := Fin.ext (by omega)
    subst hij; simp
  · have hndvd : ¬ ((N : ℤ) ∣ 1) := not_dvd_of_abs_lt (by omega) (by norm_num; omega)
    have h0 : (∑ j : Fin N,
        Complex.exp (Complex.I *
          ((2 * Real.pi * (1 : ℤ) * (j.1 : ℝ) / N +
            (-phaseWaveX N i) : ℝ) : ℂ))).im = 0 := by
      rw [sum_exp_int_sub_div_eq_zero (by omega) hndvd, Complex.zero_im]
    rw [Complex.im_sum] at h0
    convert h0 using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have harg : Complex.I *
        ((2 * Real.pi * (1 : ℤ) * (j.1 : ℝ) / N + (-phaseWaveX N i) : ℝ) : ℂ) =
        ((phaseWaveX N j - phaseWaveX N i : ℝ) : ℂ) * Complex.I := by
      push_cast; simp only [phaseWaveX_apply]; push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, mul_one,
      add_zero]
    norm_cast; simp

private lemma avg_exp_linear_phaseWave_zero {N : ℕ} (hN : 0 < N) {m : ℤ}
    (hm : ¬ ((N : ℤ) ∣ m)) (f : Fin N → ℝ) (c : ℝ)
    (hf : ∀ j : Fin N, f j = 2 * Real.pi * (m : ℝ) * (j.1 : ℝ) / N + c) :
    ((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (f j : ℂ)) = 0 := by
  simp_rw [hf, sum_exp_int_sub_div_eq_zero hN hm c, mul_zero]

private lemma avg_exp_const_phaseWave {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (c : ℝ)
    (hf : ∀ j : Fin N, f j = c) :
    ((N : ℂ))⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (f j : ℂ)) =
      Complex.exp (Complex.I * (c : ℂ)) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]

/-- For $N \ge 2$, $R_x = 0$ in the static phase wave. -/
theorem orderParamX_phaseWaveX {N : ℕ} (hN : 2 ≤ N) :
    orderParamX (phaseWaveX N) = 0 := by
  rw [orderParamX_apply]
  exact avg_exp_linear_phaseWave_zero (m := 1) (by omega)
    (not_dvd_of_abs_lt (by omega) (by norm_num; omega))
    _ 0 fun j => by simp [phaseWaveX_apply]

/-- For $N \ge 2$, $r_x = 0$ in the static phase wave. -/
theorem syncRadiusX_phaseWaveX {N : ℕ} (hN : 2 ≤ N) :
    syncRadiusX (phaseWaveX N) = 0 := by
  rw [syncRadiusX_apply, orderParamX_phaseWaveX hN, norm_zero]

/-- For $N \ge 2$, $R_\theta = 0$ in the counterclockwise static phase wave. -/
theorem orderParamTheta_phaseWaveThetaPlus {N : ℕ} (hN : 2 ≤ N) (C : ℝ) :
    orderParamTheta (phaseWaveThetaPlus N C) = 0 := by
  rw [orderParamTheta_apply]
  exact avg_exp_linear_phaseWave_zero (m := -1) (by omega)
    (not_dvd_of_abs_lt (by omega) (by norm_num; omega))
    _ C fun j => by simp [phaseWaveThetaPlus_apply, phaseWaveX_apply]; ring

/-- For $N \ge 2$, $r_\theta = 0$ in the counterclockwise static phase wave. -/
theorem syncRadiusTheta_phaseWaveThetaPlus {N : ℕ} (hN : 2 ≤ N) (C : ℝ) :
    syncRadiusTheta (phaseWaveThetaPlus N C) = 0 := by
  rw [syncRadiusTheta_apply, orderParamTheta_phaseWaveThetaPlus hN, norm_zero]

/-- For $N \ge 2$, $R_\theta = 0$ in the clockwise static phase wave. -/
theorem orderParamTheta_phaseWaveThetaMinus {N : ℕ} (hN : 2 ≤ N) (C : ℝ) :
    orderParamTheta (phaseWaveThetaMinus N C) = 0 := by
  rw [orderParamTheta_apply]
  exact avg_exp_linear_phaseWave_zero (m := 1) (by omega)
    (not_dvd_of_abs_lt (by omega) (by norm_num; omega))
    _ C fun j => by simp [phaseWaveThetaMinus_apply, phaseWaveX_apply]

/-- For $N \ge 2$, $r_\theta = 0$ in the clockwise static phase wave. -/
theorem syncRadiusTheta_phaseWaveThetaMinus {N : ℕ} (hN : 2 ≤ N) (C : ℝ) :
    syncRadiusTheta (phaseWaveThetaMinus N C) = 0 := by
  rw [syncRadiusTheta_apply, orderParamTheta_phaseWaveThetaMinus hN, norm_zero]

/-- For $N \ge 2$, $W_+ = e^{i C}$ in the counterclockwise static phase wave. -/
theorem orderParamPlus_phaseWaveThetaPlus {N : ℕ} (hN : 2 ≤ N) (C : ℝ) :
    orderParamPlus (phaseWaveX N) (phaseWaveThetaPlus N C) =
      Complex.exp (Complex.I * (C : ℂ)) := by
  rw [orderParamPlus_apply]
  exact avg_exp_const_phaseWave (by omega) _ C fun j => by simp [phaseWaveThetaPlus_apply]

/-- For $N \ge 2$, $S_+ = 1$ in the counterclockwise static phase wave (line 138). -/
theorem corrRadiusPlus_phaseWaveThetaPlus {N : ℕ} (hN : 2 ≤ N) (C : ℝ) :
    corrRadiusPlus (phaseWaveX N) (phaseWaveThetaPlus N C) = 1 := by
  rw [corrRadiusPlus_apply, orderParamPlus_phaseWaveThetaPlus hN, mul_comm,
    Complex.norm_exp_ofReal_mul_I]

/-- For $N \ge 3$, $W_- = 0$ in the counterclockwise static phase wave. -/
theorem orderParamMinus_phaseWaveThetaPlus {N : ℕ} (hN : 3 ≤ N) (C : ℝ) :
    orderParamMinus (phaseWaveX N) (phaseWaveThetaPlus N C) = 0 := by
  rw [orderParamMinus_apply]
  exact avg_exp_linear_phaseWave_zero (m := 2) (by omega)
    (not_dvd_of_abs_lt (by omega) (by norm_num; omega))
    _ (-C) fun j => by simp [phaseWaveThetaPlus_apply, phaseWaveX_apply]; ring

/-- For $N \ge 3$, $S_- = 0$ in the counterclockwise static phase wave (line 138). -/
theorem corrRadiusMinus_phaseWaveThetaPlus {N : ℕ} (hN : 3 ≤ N) (C : ℝ) :
    corrRadiusMinus (phaseWaveX N) (phaseWaveThetaPlus N C) = 0 := by
  rw [corrRadiusMinus_apply, orderParamMinus_phaseWaveThetaPlus hN, norm_zero]

/-- For $N \ge 2$, $W_- = e^{-i C}$ in the clockwise static phase wave. -/
theorem orderParamMinus_phaseWaveThetaMinus {N : ℕ} (hN : 2 ≤ N) (C : ℝ) :
    orderParamMinus (phaseWaveX N) (phaseWaveThetaMinus N C) =
      Complex.exp (Complex.I * ((-C : ℝ) : ℂ)) := by
  rw [orderParamMinus_apply]
  exact avg_exp_const_phaseWave (by omega) _ (-C) fun j => by simp [phaseWaveThetaMinus_apply]

/-- For $N \ge 2$, $S_- = 1$ in the clockwise static phase wave (line 138). -/
theorem corrRadiusMinus_phaseWaveThetaMinus {N : ℕ} (hN : 2 ≤ N) (C : ℝ) :
    corrRadiusMinus (phaseWaveX N) (phaseWaveThetaMinus N C) = 1 := by
  rw [corrRadiusMinus_apply, orderParamMinus_phaseWaveThetaMinus hN, mul_comm,
    Complex.norm_exp_ofReal_mul_I]

/-- For $N \ge 3$, $W_+ = 0$ in the clockwise static phase wave. -/
theorem orderParamPlus_phaseWaveThetaMinus {N : ℕ} (hN : 3 ≤ N) (C : ℝ) :
    orderParamPlus (phaseWaveX N) (phaseWaveThetaMinus N C) = 0 := by
  rw [orderParamPlus_apply]
  exact avg_exp_linear_phaseWave_zero (m := 2) (by omega)
    (not_dvd_of_abs_lt (by omega) (by norm_num; omega))
    _ C fun j => by simp [phaseWaveThetaMinus_apply, phaseWaveX_apply]; ring

/-- For $N \ge 3$, $S_+ = 0$ in the clockwise static phase wave (line 138). -/
theorem corrRadiusPlus_phaseWaveThetaMinus {N : ℕ} (hN : 3 ≤ N) (C : ℝ) :
    corrRadiusPlus (phaseWaveX N) (phaseWaveThetaMinus N C) = 0 := by
  rw [corrRadiusPlus_apply, orderParamPlus_phaseWaveThetaMinus hN, norm_zero]

/-- For $N \ge 3$, $R_{2x} = 0$ in the static phase wave. -/
theorem orderParam2X_phaseWaveX {N : ℕ} (hN : 3 ≤ N) :
    orderParam2X (phaseWaveX N) = 0 := by
  rw [orderParam2X_apply]
  exact avg_exp_linear_phaseWave_zero (m := 2) (by omega)
    (not_dvd_of_abs_lt (by omega) (by norm_num; omega))
    _ 0 fun j => by simp [phaseWaveX_apply]; ring

/-- For $N \ge 3$, $r_{2x} = 0$ in the static phase wave (line 138). -/
theorem antiphaseRadiusX_phaseWaveX {N : ℕ} (hN : 3 ≤ N) :
    antiphaseRadiusX (phaseWaveX N) = 0 := by
  rw [antiphaseRadiusX_apply, orderParam2X_phaseWaveX hN, norm_zero]

/-- For $N \ge 3$, $R_{2\theta} = 0$ in the counterclockwise static phase wave. -/
theorem orderParam2Theta_phaseWaveThetaPlus {N : ℕ} (hN : 3 ≤ N) (C : ℝ) :
    orderParam2Theta (phaseWaveThetaPlus N C) = 0 := by
  rw [orderParam2Theta_apply]
  exact avg_exp_linear_phaseWave_zero (m := -2) (by omega)
    (not_dvd_of_abs_lt (by omega) (by norm_num; omega))
    _ (2 * C) fun j => by simp [phaseWaveThetaPlus_apply, phaseWaveX_apply]; ring

/-- For $N \ge 3$, $r_{2\theta} = 0$ in the counterclockwise static phase wave (line 138). -/
theorem antiphaseRadiusTheta_phaseWaveThetaPlus {N : ℕ} (hN : 3 ≤ N) (C : ℝ) :
    antiphaseRadiusTheta (phaseWaveThetaPlus N C) = 0 := by
  rw [antiphaseRadiusTheta_apply, orderParam2Theta_phaseWaveThetaPlus hN, norm_zero]

/-- For $N \ge 3$, $R_{2\theta} = 0$ in the clockwise static phase wave. -/
theorem orderParam2Theta_phaseWaveThetaMinus {N : ℕ} (hN : 3 ≤ N) (C : ℝ) :
    orderParam2Theta (phaseWaveThetaMinus N C) = 0 := by
  rw [orderParam2Theta_apply]
  exact avg_exp_linear_phaseWave_zero (m := 2) (by omega)
    (not_dvd_of_abs_lt (by omega) (by norm_num; omega))
    _ (2 * C) fun j => by simp [phaseWaveThetaMinus_apply, phaseWaveX_apply]; ring

/-- For $N \ge 3$, $r_{2\theta} = 0$ in the clockwise static phase wave (line 138). -/
theorem antiphaseRadiusTheta_phaseWaveThetaMinus {N : ℕ} (hN : 3 ≤ N) (C : ℝ) :
    antiphaseRadiusTheta (phaseWaveThetaMinus N C) = 0 := by
  rw [antiphaseRadiusTheta_apply, orderParam2Theta_phaseWaveThetaMinus hN, norm_zero]

/-! ### Equilibrium Characterization of the Static Phase Wave -/

private lemma sin_mul_cos_half (a b : ℝ) :
    Real.sin a * Real.cos b = (Real.sin (a + b) + Real.sin (a - b)) / 2 := by
  rw [Real.sin_add, Real.sin_sub]; ring

private lemma sum_sin_two_mul_phaseWaveX_sub (N : ℕ) (i : Fin N) :
    ∑ j : Fin N, Real.sin (2 * (phaseWaveX N j - phaseWaveX N i)) = 0 := by
  rcases lt_or_ge N 3 with hN | hN
  · refine Finset.sum_eq_zero fun j _ => ?_
    match N with
    | 0 => exact Fin.elim0 i
    | 1 => have hij : j = i := Fin.ext (by omega); subst hij; simp
    | 2 => fin_cases i <;> fin_cases j <;> simp [phaseWaveX_apply]
  · have hndvd : ¬ ((N : ℤ) ∣ 2) := not_dvd_of_abs_lt (by omega) (by norm_num; omega)
    have h0 : (∑ j : Fin N,
        Complex.exp (Complex.I *
          ((2 * Real.pi * (2 : ℤ) * (j.1 : ℝ) / N +
            (-2 * phaseWaveX N i) : ℝ) : ℂ))).im = 0 := by
      rw [sum_exp_int_sub_div_eq_zero (by omega) hndvd, Complex.zero_im]
    rw [Complex.im_sum] at h0
    convert h0 using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have harg : Complex.I *
        ((2 * Real.pi * (2 : ℤ) * (j.1 : ℝ) / N + (-2 * phaseWaveX N i) : ℝ) : ℂ) =
        ((2 * (phaseWaveX N j - phaseWaveX N i) : ℝ) : ℂ) * Complex.I := by
      push_cast; simp only [phaseWaveX_apply]; push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, mul_one,
      add_zero]
    norm_cast; simp

/-- Spatial velocity vanishes identically for `(phaseWaveX N, phaseWaveThetaPlus N C)`. -/
theorem velocityX_phaseWaveThetaPlus (N : ℕ) (J C : ℝ) (i : Fin N) :
    velocityX J (phaseWaveX N) (phaseWaveThetaPlus N C) i = 0 := by
  rw [velocityX_apply]
  have hsum : ∑ j : Fin N,
      Real.sin (phaseWaveX N j - phaseWaveX N i) *
        Real.cos (phaseWaveThetaPlus N C j - phaseWaveThetaPlus N C i) =
      (∑ j : Fin N, Real.sin (2 * (phaseWaveX N j - phaseWaveX N i))) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (phaseWaveX N j - phaseWaveX N i) +
        (phaseWaveThetaPlus N C j - phaseWaveThetaPlus N C i) = 0 := by
      simp [phaseWaveThetaPlus_apply]
    have h2 : (phaseWaveX N j - phaseWaveX N i) -
        (phaseWaveThetaPlus N C j - phaseWaveThetaPlus N C i) =
        2 * (phaseWaveX N j - phaseWaveX N i) := by
      simp only [phaseWaveThetaPlus_apply]; ring
    rw [sin_mul_cos_half, h1, h2, Real.sin_zero, zero_add]
  rw [hsum, sum_sin_two_mul_phaseWaveX_sub, zero_div, mul_zero]

/-- Spatial velocity vanishes identically for `(phaseWaveX N, phaseWaveThetaMinus N C)`. -/
theorem velocityX_phaseWaveThetaMinus (N : ℕ) (J C : ℝ) (i : Fin N) :
    velocityX J (phaseWaveX N) (phaseWaveThetaMinus N C) i = 0 := by
  rw [velocityX_apply]
  have hsum : ∑ j : Fin N,
      Real.sin (phaseWaveX N j - phaseWaveX N i) *
        Real.cos (phaseWaveThetaMinus N C j - phaseWaveThetaMinus N C i) =
      (∑ j : Fin N, Real.sin (2 * (phaseWaveX N j - phaseWaveX N i))) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (phaseWaveX N j - phaseWaveX N i) +
        (phaseWaveThetaMinus N C j - phaseWaveThetaMinus N C i) =
        2 * (phaseWaveX N j - phaseWaveX N i) := by
      simp only [phaseWaveThetaMinus_apply]; ring
    have h2 : (phaseWaveX N j - phaseWaveX N i) -
        (phaseWaveThetaMinus N C j - phaseWaveThetaMinus N C i) = 0 := by
      simp [phaseWaveThetaMinus_apply]
    rw [sin_mul_cos_half, h1, h2, Real.sin_zero, add_zero]
  rw [hsum, sum_sin_two_mul_phaseWaveX_sub, zero_div, mul_zero]

private lemma sum_cos_phaseWave_coupling {N : ℕ} (hN : 2 ≤ N) (C : ℝ) (i : Fin N) :
    ∑ j : Fin N,
      (1 + Real.cos (phaseWaveThetaPlus N C j)) *
        Real.cos (phaseWaveX N j - phaseWaveX N i) =
      (if N = 2 then (N : ℝ) else (N : ℝ) / 2) *
        Real.cos (phaseWaveThetaPlus N C i) := by
  have hcos_dx : ∑ j : Fin N, Real.cos (phaseWaveX N j - phaseWaveX N i) = 0 := by
    convert sum_cos_two_pi_sub_div_eq_zero hN i using 2
    rw [← Real.cos_neg]; congr 1; simp only [phaseWaveX_apply]; ring
  have hprod : ∀ j : Fin N,
      Real.cos (phaseWaveThetaPlus N C j) * Real.cos (phaseWaveX N j - phaseWaveX N i) =
        (Real.cos (phaseWaveThetaPlus N C i) +
          Real.cos (phaseWaveX N i + C - 2 * phaseWaveX N j)) / 2 := fun j => by
    have h1 : phaseWaveThetaPlus N C j + (phaseWaveX N j - phaseWaveX N i) =
        phaseWaveThetaPlus N C i := by simp only [phaseWaveThetaPlus_apply]; ring
    have h2 : phaseWaveThetaPlus N C j - (phaseWaveX N j - phaseWaveX N i) =
        phaseWaveX N i + C - 2 * phaseWaveX N j := by simp only [phaseWaveThetaPlus_apply]; ring
    have hadd := Real.cos_add (phaseWaveThetaPlus N C j) (phaseWaveX N j - phaseWaveX N i)
    have hsub := Real.cos_sub (phaseWaveThetaPlus N C j) (phaseWaveX N j - phaseWaveX N i)
    rw [h1] at hadd; rw [h2] at hsub; linarith
  have hexpand : ∑ j : Fin N,
      (1 + Real.cos (phaseWaveThetaPlus N C j)) *
        Real.cos (phaseWaveX N j - phaseWaveX N i) =
      (∑ j : Fin N, Real.cos (phaseWaveX N j - phaseWaveX N i)) +
        ((∑ _j : Fin N, Real.cos (phaseWaveThetaPlus N C i)) +
          ∑ j : Fin N, Real.cos (phaseWaveX N i + C - 2 * phaseWaveX N j)) / 2 := by
    have h1 : ∀ j : Fin N,
        (1 + Real.cos (phaseWaveThetaPlus N C j)) *
          Real.cos (phaseWaveX N j - phaseWaveX N i) =
        Real.cos (phaseWaveX N j - phaseWaveX N i) +
          (Real.cos (phaseWaveThetaPlus N C i) +
            Real.cos (phaseWaveX N i + C - 2 * phaseWaveX N j)) / 2 := fun j => by
      rw [← hprod j]; ring
    simp_rw [h1, Finset.sum_add_distrib]
    simp only [Finset.sum_div, add_div, Finset.sum_add_distrib]
  rw [hexpand, hcos_dx, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  by_cases hN2 : N = 2
  · subst hN2
    have h2 : ∑ j : Fin 2, Real.cos (phaseWaveX 2 i + C - 2 * phaseWaveX 2 j) =
        2 * Real.cos (phaseWaveThetaPlus 2 C i) := by
      fin_cases i
      · simp only [Fin.sum_univ_two, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div,
          sub_zero, Fin.val_one, Nat.cast_one, mul_one, phaseWaveX_apply,
          phaseWaveThetaPlus_apply, neg_zero]
        norm_num; ring
      · simp only [Fin.sum_univ_two, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div,
          sub_zero, Fin.val_one, Nat.cast_one, mul_one, phaseWaveX_apply,
          phaseWaveThetaPlus_apply]
        norm_num
        have h1 : Real.pi + C = -Real.pi + C + 2 * Real.pi := by ring
        rw [h1, Real.cos_add_two_pi]; ring
    rw [h2]; simp only [ite_true, Nat.cast_ofNat]; ring
  · have hndvd : ¬ ((N : ℤ) ∣ -2) := not_dvd_of_abs_lt (by omega) (by norm_num; omega)
    have hrem : ∑ j : Fin N, Real.cos (phaseWaveX N i + C - 2 * phaseWaveX N j) = 0 := by
      have h0 : (∑ j : Fin N,
          Complex.exp (Complex.I *
            ((2 * Real.pi * (-2 : ℤ) * (j.1 : ℝ) / N +
              (phaseWaveX N i + C) : ℝ) : ℂ))).re = 0 := by
        rw [sum_exp_int_sub_div_eq_zero (by omega) hndvd, Complex.zero_re]
      rw [Complex.re_sum] at h0
      convert h0 using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have harg : Complex.I *
          ((2 * Real.pi * (-2 : ℤ) * (j.1 : ℝ) / N + (phaseWaveX N i + C) : ℝ) : ℂ) =
          ((phaseWaveX N i + C - 2 * phaseWaveX N j : ℝ) : ℂ) * Complex.I := by
        push_cast; simp only [phaseWaveX_apply]; push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one]
      norm_cast; simp
    rw [hrem, add_zero, ite_eq_right_iff.mpr fun h => absurd h hN2]; ring

/-- Exact phase velocity in the counterclockwise static phase wave for $N \ge 2$. -/
theorem velocityTheta_phaseWaveThetaPlus {N : ℕ} (hN : 2 ≤ N) (K C : ℝ) (i : Fin N) :
    velocityTheta K (phaseWaveX N) (phaseWaveThetaPlus N C) i =
      -(if N = 2 then K / 2 else K / 4) * Real.sin (2 * phaseWaveThetaPlus N C i) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [velocityTheta_apply]
  have hfac : ∑ j : Fin N,
      Real.sin (phaseWaveThetaPlus N C i) * (1 + Real.cos (phaseWaveThetaPlus N C j)) *
        Real.cos (phaseWaveX N j - phaseWaveX N i) =
      Real.sin (phaseWaveThetaPlus N C i) *
        ∑ j : Fin N,
          (1 + Real.cos (phaseWaveThetaPlus N C j)) *
            Real.cos (phaseWaveX N j - phaseWaveX N i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfac, sum_cos_phaseWave_coupling hN, Real.sin_two_mul]
  by_cases hN2 : N = 2
  · subst hN2; simp only [ite_true, Nat.cast_ofNat]; ring
  · simp only [hN2, ite_false]; field_simp; ring

/-- Equilibrium characterization for the static phase wave (`line 263`) for $N \ge 2$. -/
theorem isEquilibrium_phaseWaveThetaPlus_iff {N : ℕ} (hN : 2 ≤ N) (J K C : ℝ) :
    IsEquilibrium J K (phaseWaveX N) (phaseWaveThetaPlus N C) ↔
      K = 0 ∨ ∀ i : Fin N, Real.sin (2 * phaseWaveThetaPlus N C i) = 0 := by
  rw [isEquilibrium_iff]
  constructor
  · intro ⟨_, hθ⟩
    by_cases hK : K = 0
    · exact Or.inl hK
    · right; intro i
      have hi := hθ i
      rw [velocityTheta_phaseWaveThetaPlus hN] at hi
      have hcoeff : -(if N = 2 then K / 2 else K / 4) ≠ 0 := by
        split_ifs <;> intro h <;> exact hK (by linarith)
      exact (mul_eq_zero.mp hi).resolve_left hcoeff
  · intro h
    refine ⟨velocityX_phaseWaveThetaPlus N J C, fun i => ?_⟩
    rw [velocityTheta_phaseWaveThetaPlus hN]
    rcases h with rfl | hsin
    · simp
    · simp only [hsin i, mul_zero]

/-- At $K = 0$, the static phase wave is an equilibrium for all $N, J, C$. -/
theorem isEquilibrium_phaseWaveThetaPlus_zero_K (N : ℕ) (J C : ℝ) :
    IsEquilibrium J 0 (phaseWaveX N) (phaseWaveThetaPlus N C) := by
  rw [isEquilibrium_iff]
  exact ⟨velocityX_phaseWaveThetaPlus N J C, fun i => by simp [velocityTheta_apply]⟩

/-- Counterexample confirming line 263 ("it is not a valid fixed point for $K \neq 0$"):
at $N = 3$ and $C = 0$, the static phase wave is not an equilibrium for any $K \ne 0$. -/
theorem not_isEquilibrium_phaseWaveThetaPlus_three {J K : ℝ} (hK : K ≠ 0) :
    ¬ IsEquilibrium J K (phaseWaveX 3) (phaseWaveThetaPlus 3 0) := by
  rw [isEquilibrium_phaseWaveThetaPlus_iff (by omega)]
  push Not
  refine ⟨hK, ⟨1, by omega⟩, ?_⟩
  have harg : 2 * phaseWaveThetaPlus 3 0 ⟨1, by omega⟩ = 2 * Real.pi / 3 - 2 * Real.pi := by
    simp only [phaseWaveThetaPlus_apply, phaseWaveX_apply, Nat.cast_one, mul_one, Nat.cast_ofNat,
      add_zero]
    ring
  rw [harg, Real.sin_sub_two_pi]
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'

/-! ### Linearization in $(\xi, \eta)$ Coordinates (Eqs. (26)–(28)) -/

/-- Splayed-$\xi$, locked-$\eta$ static phase wave state in $(\xi, \eta)$ coordinates:
$\xi_i = 2\pi i / N$ and $\eta_i = C$ (line 138, lines 263–278). -/
noncomputable def phaseWaveXiEta (N : ℕ) (C : ℝ) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim (phaseWaveX N) (fun _ => C)

@[simp]
lemma phaseWaveXiEta_inl (N : ℕ) (C : ℝ) (i : Fin N) :
    phaseWaveXiEta N C (Sum.inl i) = phaseWaveX N i := by rfl

@[simp]
lemma phaseWaveXiEta_inr (N : ℕ) (C : ℝ) (i : Fin N) :
    phaseWaveXiEta N C (Sum.inr i) = C := by rfl

/-- At $K = 0$, `phaseWaveXiEta N C` is an equilibrium of `swarmalatorVecXiEta J 0`. -/
theorem swarmalatorVecXiEta_phaseWaveXiEta_zero_K (N : ℕ) (J C : ℝ) :
    swarmalatorVecXiEta J 0 (phaseWaveXiEta N C) = 0 := by
  ext p
  rcases p with i | i
  · simp only [swarmalatorVecXiEta_apply_inl, velocityXi_apply, Function.comp_def,
      phaseWaveXiEta_inl, phaseWaveXiEta_inr, sum_sin_phaseWaveX_sub, sub_self, Real.sin_zero,
      Finset.sum_const_zero, mul_zero, zero_mul, zero_div, neg_zero, add_zero, sub_zero,
      Pi.zero_apply]
  · simp only [swarmalatorVecXiEta_apply_inr, velocityEta_apply, Function.comp_def,
      phaseWaveXiEta_inl, phaseWaveXiEta_inr, sum_sin_phaseWaveX_sub, sub_self, Real.sin_zero,
      Finset.sum_const_zero, mul_zero, zero_mul, zero_div, add_zero, Pi.zero_apply]

/-- Exact cosine sum identity (Eq. (26), lines 273–277): for $N \ge 2$ and all
$i \in \mathrm{Fin}\,N$,
$\frac{1}{N} \sum_{j \ne i} \cos \frac{2\pi(i - j)}{N} = -\frac{1}{N}$. -/
theorem sum_cos_erase_phaseWave {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    (1 / (N : ℝ)) *
      ∑ j ∈ Finset.univ.erase i, Real.cos (2 * Real.pi * ((i.1 : ℝ) - (j.1 : ℝ)) / N) =
      -(1 / (N : ℝ)) := by
  have hfull := sum_cos_two_pi_sub_div_eq_zero hN i
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hfull
  simp only [sub_self, mul_zero, zero_div, Real.cos_zero] at hfull
  have herase : ∑ j ∈ Finset.univ.erase i,
      Real.cos (2 * Real.pi * ((i.1 : ℝ) - (j.1 : ℝ)) / N) = -1 := by linarith
  rw [herase]; ring

/-- Mean cosine matrix $\mathbf{A}_2$ (Eq. (28), lines 293–298). -/
noncomputable def matA2 (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => (1 / (N : ℝ)) * Real.cos (2 * Real.pi * ((i.1 : ℝ) - (j.1 : ℝ)) / N)

@[simp]
lemma matA2_apply (N : ℕ) (i j : Fin N) :
    matA2 N i j = (1 / (N : ℝ)) * Real.cos (2 * Real.pi * ((i.1 : ℝ) - (j.1 : ℝ)) / N) := by rfl

/-- All-$1/N$ rank-one coupling matrix $\mathbf{A}_3$ (Eq. (28), lines 298–303). -/
noncomputable def matA3 (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / (N : ℝ)) • Matrix.of (fun _ _ => (1 : ℝ))

@[simp]
lemma matA3_apply (N : ℕ) (i j : Fin N) :
    matA3 N i j = 1 / (N : ℝ) := by simp [matA3]

/-- $2N \times 2N$ Jacobian matrix $M_{spw}$ (Eq. (28), lines 306–318) of the static phase
wave state in $(\xi, \eta)$ coordinates. -/
noncomputable def staticPhaseWaveJacobian (N : ℕ) (J K C : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  let diagC : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.diagonal fun i : Fin N => Real.cos (2 * Real.pi * (i.1 : ℝ) / N - C)
  let rx : ℝ := syncRadiusX fun j : Fin N => (2 * Real.pi * (j.1 : ℝ) / N + C) / 2
  Matrix.fromBlocks ((J / 2 + K / 4) • matA2 N) ((J / 2 - K / 4) • matA0 N)
      ((J / 2 - K / 4) • matA2 N) ((J / 2 + K / 4) • matA0 N) +
    (K / 4) • Matrix.fromBlocks (-(diagC * matA1 N)) (diagC * matA3 N)
      (diagC * matA1 N) (-(diagC * matA3 N)) +
    (K / 2 * rx) • Matrix.fromBlocks (-diagC) 1 diagC (-1)

/-- At $K = 0$, $M_{spw}$ simplifies to the $2 \times 2$ block matrix with repeated row
`[(J / 2) • matA2 N, (J / 2) • matA0 N]`. -/
@[simp]
theorem staticPhaseWaveJacobian_zero (N : ℕ) (J C : ℝ) :
    staticPhaseWaveJacobian N J 0 C =
      Matrix.fromBlocks ((J / 2) • matA2 N) ((J / 2) • matA0 N)
        ((J / 2) • matA2 N) ((J / 2) • matA0 N) := by
  dsimp [staticPhaseWaveJacobian]
  simp only [zero_div, add_zero, sub_zero, zero_mul, zero_smul]

private lemma hasDerivAt_update_coord {N : ℕ} (v : Fin N → ℝ) (k j : Fin N) :
    HasDerivAt (fun t : ℝ => Function.update v k (v k + t) j)
      (if j = k then (1 : ℝ) else 0) 0 := by
  by_cases hjk : j = k
  · subst hjk; simpa [Function.update_self] using (hasDerivAt_id (0 : ℝ)).const_add (v j)
  · simpa [Function.update_of_ne hjk, hjk] using hasDerivAt_const (0 : ℝ) (v j)

private lemma hasDerivAt_sum_sin_self_update {N : ℕ} (u : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt (fun t : ℝ => ∑ j : Fin N,
        Real.sin (Function.update u k (u k + t) j - Function.update u k (u k + t) i))
      (Real.cos (u k - u i) - if i = k then ∑ j : Fin N, Real.cos (u j - u i) else 0) 0 := by
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    ((hasDerivAt_update_coord u k j).fun_sub (hasDerivAt_update_coord u k i)).sin
  simp only [add_zero, Function.update_eq_self] at hsum
  convert hsum using 1
  simp only [mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> simp

private lemma update_sum_inl {N : ℕ} (z : Fin N ⊕ Fin N → ℝ) (k : Fin N) (t : ℝ) :
    Function.update z (Sum.inl k) (z (Sum.inl k) + t) ∘ Sum.inl =
      Function.update (z ∘ Sum.inl) k ((z ∘ Sum.inl) k + t) := by
  ext j; by_cases hjk : j = k <;> simp [hjk]

private lemma update_sum_inl_inr {N : ℕ} (z : Fin N ⊕ Fin N → ℝ) (k : Fin N) (t : ℝ) :
    Function.update z (Sum.inl k) (z (Sum.inl k) + t) ∘ Sum.inr = z ∘ Sum.inr := by
  ext j; simp

private lemma update_sum_inr_inl {N : ℕ} (z : Fin N ⊕ Fin N → ℝ) (k : Fin N) (t : ℝ) :
    Function.update z (Sum.inr k) (z (Sum.inr k) + t) ∘ Sum.inl = z ∘ Sum.inl := by
  ext j; simp

private lemma update_sum_inr {N : ℕ} (z : Fin N ⊕ Fin N → ℝ) (k : Fin N) (t : ℝ) :
    Function.update z (Sum.inr k) (z (Sum.inr k) + t) ∘ Sum.inr =
      Function.update (z ∘ Sum.inr) k ((z ∘ Sum.inr) k + t) := by
  ext j; by_cases hjk : j = k <;> simp [hjk]

private lemma hasDerivAt_zero_K_self {N : ℕ} (J : ℝ) (u v : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt (fun t : ℝ =>
        (1 / (N : ℝ)) * (J / 2) *
          ∑ j : Fin N, Real.sin (Function.update u k (u k + t) j -
            Function.update u k (u k + t) i) +
        (1 / (N : ℝ)) * (J / 2) * ∑ j : Fin N, Real.sin (v j - v i))
      ((1 / (N : ℝ)) * (J / 2) *
        (Real.cos (u k - u i) - if i = k then ∑ j : Fin N, Real.cos (u j - u i) else 0)) 0 :=
  ((hasDerivAt_sum_sin_self_update u i k).const_mul ((1 / (N : ℝ)) * (J / 2))).add_const _

private lemma hasDerivAt_zero_K_other {N : ℕ} (J : ℝ) (u v : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt (fun t : ℝ =>
        (1 / (N : ℝ)) * (J / 2) * ∑ j : Fin N, Real.sin (u j - u i) +
        (1 / (N : ℝ)) * (J / 2) *
          ∑ j : Fin N, Real.sin (Function.update v k (v k + t) j -
            Function.update v k (v k + t) i))
      ((1 / (N : ℝ)) * (J / 2) *
        (Real.cos (v k - v i) - if i = k then ∑ j : Fin N, Real.cos (v j - v i) else 0)) 0 :=
  ((hasDerivAt_sum_sin_self_update v i k).const_mul ((1 / (N : ℝ)) * (J / 2))).const_add _

/-- Exact partial derivatives of `swarmalatorVecXiEta J 0` at `phaseWaveXiEta N C` agree with
`staticPhaseWaveJacobian N J 0 C` for all $N \ge 2$. -/
theorem hasDerivAt_swarmalatorVecXiEta_phaseWave {N : ℕ} (hN : 2 ≤ N) (J C : ℝ)
    (p q : Fin N ⊕ Fin N) :
    HasDerivAt
      (fun t : ℝ =>
        swarmalatorVecXiEta J 0
          (Function.update (phaseWaveXiEta N C) q (phaseWaveXiEta N C q + t)) p)
      (staticPhaseWaveJacobian N J 0 C p q) 0 := by
  have hcos_sum : ∀ i : Fin N, ∑ j : Fin N, Real.cos (phaseWaveX N j - phaseWaveX N i) = 0 := by
    intro i; convert sum_cos_two_pi_sub_div_eq_zero hN i using 2
    rw [← Real.cos_neg]; congr 1; simp only [phaseWaveX_apply]; ring
  have hcos_ik : ∀ i k : Fin N,
      (1 / (N : ℝ)) * Real.cos (2 * Real.pi * ((i.1 : ℝ) - (k.1 : ℝ)) / N) =
        (1 / (N : ℝ)) * Real.cos (phaseWaveX N k - phaseWaveX N i) := by
    intro i k; congr 1; rw [← Real.cos_neg]; congr 1; simp only [phaseWaveX_apply]; ring
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcomp_inl : phaseWaveXiEta N C ∘ Sum.inl = phaseWaveX N := by ext j; simp
  have hcomp_inr : phaseWaveXiEta N C ∘ Sum.inr = fun _ => C := by ext j; simp
  rcases p with i | i <;> rcases q with k | k
  · simp only [swarmalatorVecXiEta_apply_inl, update_sum_inl, update_sum_inl_inr, hcomp_inl,
      hcomp_inr, velocityXi_apply, zero_div, neg_zero, zero_mul, zero_add, add_zero, sub_zero]
    refine (hasDerivAt_zero_K_self J (phaseWaveX N) (fun _ => C) i k).congr_deriv ?_
    simp only [staticPhaseWaveJacobian_zero, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
      matA2_apply, smul_eq_mul, hcos_ik, hcos_sum, ite_self, sub_zero]
    ring
  · simp only [swarmalatorVecXiEta_apply_inl, update_sum_inr_inl, update_sum_inr, hcomp_inl,
      hcomp_inr, velocityXi_apply, zero_div, neg_zero, zero_mul, zero_add, add_zero, sub_zero]
    refine (hasDerivAt_zero_K_other J (phaseWaveX N) (fun _ => C) i k).congr_deriv ?_
    simp only [staticPhaseWaveJacobian_zero, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
      matA0_apply, smul_eq_mul, sub_self, Real.cos_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    split_ifs with hik
    · field_simp
    · field_simp; ring
  · simp only [swarmalatorVecXiEta_apply_inr, update_sum_inl, update_sum_inl_inr, hcomp_inl,
      hcomp_inr, velocityEta_apply, zero_div, zero_mul, zero_add, add_zero, sub_zero]
    refine (hasDerivAt_zero_K_other J (fun _ => C) (phaseWaveX N) i k).congr_deriv ?_
    simp only [staticPhaseWaveJacobian_zero, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply,
      matA2_apply, smul_eq_mul, hcos_ik, hcos_sum, ite_self, sub_zero]
    ring
  · simp only [swarmalatorVecXiEta_apply_inr, update_sum_inr_inl, update_sum_inr, hcomp_inl,
      hcomp_inr, velocityEta_apply, zero_div, zero_mul, zero_add, add_zero, sub_zero]
    refine (hasDerivAt_zero_K_self J (fun _ => C) (phaseWaveX N) i k).congr_deriv ?_
    simp only [staticPhaseWaveJacobian_zero, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
      matA0_apply, smul_eq_mul, sub_self, Real.cos_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    split_ifs with hik
    · field_simp
    · field_simp; ring

/-- Coordinate partial derivatives of `swarmalatorVecXiEta J 0` at `phaseWaveXiEta N C` equal
`staticPhaseWaveJacobian N J 0 C`. -/
theorem deriv_swarmalatorVecXiEta_phaseWave {N : ℕ} (hN : 2 ≤ N) (J C : ℝ)
    (p q : Fin N ⊕ Fin N) :
    deriv (fun t : ℝ =>
        swarmalatorVecXiEta J 0
          (Function.update (phaseWaveXiEta N C) q (phaseWaveXiEta N C q + t)) p) 0 =
      staticPhaseWaveJacobian N J 0 C p q :=
  (hasDerivAt_swarmalatorVecXiEta_phaseWave hN J C p q).deriv

/-- Exact Fréchet derivative link at $K = 0$: `fderiv ℝ (swarmalatorVecXiEta J 0)
(phaseWaveXiEta N C)` acts as multiplication by `staticPhaseWaveJacobian N J 0 C`. -/
theorem fderiv_swarmalatorVecXiEta_phaseWave {N : ℕ} (hN : 2 ≤ N) (J C : ℝ)
    (v : Fin N ⊕ Fin N → ℝ) (p : Fin N ⊕ Fin N) :
    fderiv ℝ (swarmalatorVecXiEta J 0) (phaseWaveXiEta N C) v p =
      (staticPhaseWaveJacobian N J 0 C *ᵥ v) p := by
  have hsingle : ∀ q : Fin N ⊕ Fin N,
      fderiv ℝ (swarmalatorVecXiEta J 0) (phaseWaveXiEta N C) (Pi.single q 1) p =
        staticPhaseWaveJacobian N J 0 C p q := by
    intro q
    have hupd : (fun t : ℝ => Function.update (phaseWaveXiEta N C) q (phaseWaveXiEta N C q + t)) =
        fun t : ℝ => phaseWaveXiEta N C + t • Pi.single q (1 : ℝ) := by
      ext t r
      by_cases hr : r = q
      · subst hr; simp [Function.update_self]
      · simp [hr]
    have hline : HasDerivAt
        (fun t : ℝ => Function.update (phaseWaveXiEta N C) q (phaseWaveXiEta N C q + t))
        (Pi.single q (1 : ℝ)) 0 := by
      rw [hupd]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single q (1 : ℝ))).const_add
        (phaseWaveXiEta N C)
    have h0 : Function.update (phaseWaveXiEta N C) q (phaseWaveXiEta N C q + 0) =
        phaseWaveXiEta N C := by simp
    have hbase := (differentiableAt_swarmalatorVecXiEta J 0 (phaseWaveXiEta N C)).hasFDerivAt
    rw [← h0] at hbase
    have hcomp := hbase.comp_hasDerivAt 0 hline
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) p).hasFDerivAt.comp_hasDerivAt
        0 hcomp
    have h1 : deriv (fun t : ℝ =>
        swarmalatorVecXiEta J 0
          (Function.update (phaseWaveXiEta N C) q (phaseWaveXiEta N C q + t)) p) 0 =
        fderiv ℝ (swarmalatorVecXiEta J 0) (phaseWaveXiEta N C) (Pi.single q 1) p := by
      have hd := hproj.deriv; rw [h0] at hd; exact hd
    rw [← h1, deriv_swarmalatorVecXiEta_phaseWave hN]
  have hv : v = ∑ q : Fin N ⊕ Fin N, v q • Pi.single q (1 : ℝ) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsingle,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ => mul_comm _ _

/-! ### Exact Characteristic Polynomial, Fourier Diagonalization, and Table I -/

/-- Block characteristic polynomial identity over any commutative ring for a $2 \times 2$ block
matrix with repeated row `[B, A]`:
$\chi_{\begin{pmatrix} B & A \\ B & A \end{pmatrix}} = X^{|n|} \chi_{A + B}$. -/
theorem charpoly_fromBlocks_repeat_row {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    (A B : Matrix n n R) :
    (Matrix.fromBlocks B A B A).charpoly =
      Polynomial.X ^ Fintype.card n * (A + B).charpoly := by
  let L : Matrix (n ⊕ n) (n ⊕ n) (Polynomial R) := Matrix.fromBlocks 1 0 (-1) 1
  let U : Matrix (n ⊕ n) (n ⊕ n) (Polynomial R) := Matrix.fromBlocks 1 0 1 1
  have hmul : L * Matrix.charmatrix (Matrix.fromBlocks B A B A) * U =
      Matrix.fromBlocks (Matrix.charmatrix (A + B)) (-A.map Polynomial.C) 0
        (Matrix.diagonal fun _ : n => Polynomial.X) := by
    ext p q
    rcases p with i | i <;> rcases q with j | j <;>
      simp [L, U, Matrix.charmatrix, Matrix.fromBlocks, Matrix.mul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Finset.sum_ite_eq']
    ring
  have hL : L.det = 1 := by dsimp [L]; rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hU : U.det = 1 := by dsimp [U]; rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hdet := congr_arg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, hL, hU, one_mul, mul_one, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_diagonal, Finset.prod_const, mul_comm] at hdet
  exact hdet

private noncomputable def dftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k =>
    Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ))

private lemma dftMatrix_apply (N : ℕ) (j k : Fin N) :
    dftMatrix N j k =
      Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)) := rfl

private lemma dftMatrix_mul_conjTranspose {N : ℕ} (hN : 0 < N) :
    dftMatrix N * (dftMatrix N)ᴴ = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext j l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dftMatrix, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ k : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I * ((l.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (((j.1 : ℤ) - (l.1 : ℤ)) : ℂ) * (k.1 : ℂ) /
        (N : ℂ)) := by
    intro k
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast,
      map_ofNat]
    push_cast; ring
  simp_rw [hterm]
  by_cases hjl : j = l
  · subst hjl
    simp only [sub_self, mul_zero, zero_mul, zero_div, Complex.exp_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ite_true]
  · have hdiff_ne : (j.1 : ℤ) - (l.1 : ℤ) ≠ 0 := fun h0 => hjl (Fin.ext (by omega))
    have hndvd : ¬ ((N : ℤ) ∣ (j.1 : ℤ) - (l.1 : ℤ)) :=
      not_dvd_of_abs_lt hdiff_ne (by have := j.isLt; have := l.isLt; rw [abs_lt]; omega)
    have hsum := sum_exp_two_pi_mul_div_eq_zero hN hndvd
    simp only [Int.cast_sub] at hsum
    rw [hsum, ite_eq_right_iff.mpr fun h => absurd h hjl, mul_zero]

private noncomputable def dftInvMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  ((N : ℂ))⁻¹ • (dftMatrix N)ᴴ

private lemma dftMatrix_mul_dftInvMatrix {N : ℕ} (hN : 0 < N) :
    dftMatrix N * dftInvMatrix N = 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  dsimp [dftInvMatrix]
  rw [Matrix.mul_smul, dftMatrix_mul_conjTranspose hN, smul_smul, inv_mul_cancel₀ hN0, one_smul]

private lemma dftInvMatrix_mul_dftMatrix {N : ℕ} (hN : 0 < N) :
    dftInvMatrix N * dftMatrix N = 1 :=
  mul_eq_one_comm.mp (dftMatrix_mul_dftInvMatrix hN)

private noncomputable def phaseWaveSumEig (N : ℕ) (k : Fin N) : ℂ :=
  if k.1 = 0 then 0 else if k.1 = 1 ∨ k.1 = N - 1 then -(1 / 2 : ℂ) else -1

private lemma dft_sum_shift {N : ℕ} (hN : 0 < N) (r : ℤ) (hr : |r| ≤ N) :
    ∑ j : Fin N, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j.1 : ℂ) / (N : ℂ)) =
      if r = 0 ∨ r = N ∨ r = -(N : ℤ) then (N : ℂ) else 0 := by
  by_cases h0 : r = 0 ∨ r = N ∨ r = -(N : ℤ)
  · rw [ite_eq_left_iff.mpr fun h => absurd h0 h]
    have hterm : ∀ j : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j.1 : ℂ) / (N : ℂ)) = 1 := by
      intro j
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rcases h0 with rfl | rfl | rfl
      · simp
      · have harg : 2 * Real.pi * Complex.I * ((N : ℤ) : ℂ) * (j.1 : ℂ) / (N : ℂ) =
            2 * Real.pi * Complex.I * ((j.1 : ℤ) : ℂ) := by push_cast; field_simp
        rw [harg, exp_two_pi_mul_I_int]
      · have harg : 2 * Real.pi * Complex.I * ((-(N : ℤ) : ℤ) : ℂ) * (j.1 : ℂ) / (N : ℂ) =
            2 * Real.pi * Complex.I * ((-(j.1 : ℤ) : ℤ) : ℂ) := by push_cast; field_simp
        rw [harg, exp_two_pi_mul_I_int]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr fun h => absurd h h0]
    have hlt : |r| < N := lt_of_le_of_ne hr fun heq => by
      rcases lt_or_ge r 0 with hneg | hpos
      · rw [abs_of_neg hneg] at heq; exact h0 (Or.inr (Or.inr (by omega)))
      · rw [abs_of_nonneg hpos] at heq; exact h0 (Or.inr (Or.inl (by omega)))
    exact sum_exp_two_pi_mul_div_eq_zero hN (not_dvd_of_abs_lt (fun h => h0 (Or.inl h)) hlt)

private lemma map_matA0_add_matA2_mul_dftMatrix {N : ℕ} (hN : 3 ≤ N) :
    ((matA0 N + matA2 N).map (algebraMap ℝ ℂ)) * dftMatrix N =
      dftMatrix N * Matrix.diagonal (phaseWaveSumEig N) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i k
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.add_apply, matA0_apply, matA2_apply,
    Complex.coe_algebraMap, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_natCast,
    Complex.ofReal_mul, Matrix.diagonal_apply, mul_ite, mul_zero, dftMatrix_apply]
  have hterm : ∀ j : Fin N,
      (1 / (N : ℂ) - (if i = j then (1 : ℂ) else 0) +
          1 / (N : ℂ) * (Real.cos (2 * Real.pi * ((i.1 : ℝ) - (j.1 : ℝ)) / N) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)) =
      (1 / (N : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℤ) : ℂ) * (j.1 : ℂ) / (N : ℂ)) -
      (if i = j then
        Complex.exp (2 * Real.pi * Complex.I * ((i.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)) else 0) +
      (1 / (2 * (N : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * (i.1 : ℂ) / (N : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (((k.1 : ℤ) - 1) : ℂ) * (j.1 : ℂ) / (N : ℂ)) +
      (1 / (2 * (N : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (i.1 : ℂ) / (N : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (((k.1 : ℤ) + 1) : ℂ) * (j.1 : ℂ) / (N : ℂ)) := by
    intro j
    have ha1 : ((2 * Real.pi * ((i.1 : ℝ) - (j.1 : ℝ)) / N : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * (((i.1 : ℤ) - (j.1 : ℤ)) : ℂ) / (N : ℂ) := by push_cast; ring
    have ha2 : -((2 * Real.pi * ((i.1 : ℝ) - (j.1 : ℝ)) / N : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * (((j.1 : ℤ) - (i.1 : ℤ)) : ℂ) / (N : ℂ) := by push_cast; ring
    rw [Complex.ofReal_cos, Complex.cos, ha1, ha2]
    have he1 : Complex.exp (2 * Real.pi * Complex.I * (((i.1 : ℤ) - (j.1 : ℤ)) : ℂ) / (N : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (i.1 : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((k.1 : ℤ) - 1) : ℂ) * (j.1 : ℂ) / (N : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (2 * Real.pi * Complex.I * (((j.1 : ℤ) - (i.1 : ℤ)) : ℂ) / (N : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (i.1 : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((k.1 : ℤ) + 1) : ℂ) * (j.1 : ℂ) / (N : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hd : Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℤ) : ℂ) * (j.1 : ℂ) / (N : ℂ)) := by
      congr 1; push_cast; ring
    have hif : (if i = j then (1 : ℂ) else 0) *
        Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)) =
        if i = j then
          Complex.exp (2 * Real.pi * Complex.I * ((i.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)) else 0 := by
      by_cases hij : i = j <;> simp [hij]
    calc (1 / (N : ℂ) - (if i = j then (1 : ℂ) else 0) +
          1 / (N : ℂ) *
            ((Complex.exp (2 * Real.pi * Complex.I * (((i.1 : ℤ) - (j.1 : ℤ)) : ℂ) / (N : ℂ)) +
              Complex.exp (2 * Real.pi * Complex.I * (((j.1 : ℤ) - (i.1 : ℤ)) : ℂ) / (N : ℂ))) /
              2)) *
        Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ))
        = 1 / (N : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)) -
            (if i = j then (1 : ℂ) else 0) *
              Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ)) +
            1 / (2 * (N : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * (((i.1 : ℤ) - (j.1 : ℤ)) : ℂ) / (N : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ))) +
            1 / (2 * (N : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * (((j.1 : ℤ) - (i.1 : ℤ)) : ℂ) / (N : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * ((j.1 : ℂ) * (k.1 : ℂ)) / (N : ℂ))) := by
          ring
      _ = _ := by rw [hif, he1, he2, ← hd]; ring
  have hs0 := dft_sum_shift (by omega : 0 < N) (k.1 : ℤ) (by have := k.isLt; rw [abs_le]; omega)
  have hs1 := dft_sum_shift (by omega : 0 < N) ((k.1 : ℤ) - 1)
    (by have := k.isLt; rw [abs_le]; omega)
  have hs2 := dft_sum_shift (by omega : 0 < N) ((k.1 : ℤ) + 1)
    (by have := k.isLt; rw [abs_le]; omega)
  simp only [Int.cast_sub, Int.cast_add, Int.cast_one] at hs1 hs2
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hs0, hs1, hs2]
  have hexp_N1 : Complex.exp (-2 * Real.pi * Complex.I * (i.1 : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((i.1 : ℂ) * ((N - 1 : ℕ) : ℂ)) / (N : ℂ)) := by
    have hsub : 2 * Real.pi * Complex.I * ((i.1 : ℂ) * ((N - 1 : ℕ) : ℂ)) / (N : ℂ) -
        (-2 * Real.pi * Complex.I * (i.1 : ℂ) / (N : ℂ)) =
        2 * Real.pi * Complex.I * ((i.1 : ℤ) : ℂ) := by
      have hNsub : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
      rw [hNsub]; push_cast; field_simp; ring
    rw [← sub_add_cancel (2 * Real.pi * Complex.I * ((i.1 : ℂ) * ((N - 1 : ℕ) : ℂ)) / (N : ℂ))
      (-2 * Real.pi * Complex.I * (i.1 : ℂ) / (N : ℂ)), hsub, Complex.exp_add,
      exp_two_pi_mul_I_int, one_mul]
  dsimp [phaseWaveSumEig]
  have hkLt := k.isLt
  by_cases hk0 : k.1 = 0
  · have hkfin : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hkfin]
    simp only [CharP.cast_eq_zero, true_or, ite_true, zero_sub, zero_add, mul_zero, zero_div,
      Complex.exp_zero]
    have h1 : ¬ ((-1 : ℤ) = 0 ∨ (-1 : ℤ) = N ∨ (-1 : ℤ) = -(N : ℤ)) := by omega
    have h2 : ¬ ((1 : ℤ) = 0 ∨ (1 : ℤ) = N ∨ (1 : ℤ) = -(N : ℤ)) := by omega
    rw [ite_eq_right_iff.mpr fun h => absurd h h1, ite_eq_right_iff.mpr fun h => absurd h h2]
    field_simp; ring
  · by_cases hk1 : k.1 = 1
    · have hkfin : k = ⟨1, by omega⟩ := Fin.ext hk1
      rw [hkfin]
      simp only [show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ N - 1 by omega, ite_false,
        or_false, Nat.cast_one, sub_self, true_or, ite_true, mul_one]
      have h1 : ¬ ((1 : ℤ) = 0 ∨ (1 : ℤ) = N ∨ (1 : ℤ) = -(N : ℤ)) := by omega
      have h2 : ¬ ((1 : ℤ) + 1 = 0 ∨ (1 : ℤ) + 1 = N ∨ (1 : ℤ) + 1 = -(N : ℤ)) := by omega
      rw [ite_eq_right_iff.mpr fun h => absurd h h1, ite_eq_right_iff.mpr fun h => absurd h h2]
      field_simp; ring
    · by_cases hkN1 : k.1 = N - 1
      · have hkfin : k = ⟨N - 1, by omega⟩ := Fin.ext hkN1
        rw [hkfin]
        have hc1 : ¬ (((N - 1 : ℕ) : ℤ) = 0 ∨ ((N - 1 : ℕ) : ℤ) = N ∨
            ((N - 1 : ℕ) : ℤ) = -(N : ℤ)) := by omega
        have hc2 : ¬ (((N - 1 : ℕ) : ℤ) - 1 = 0 ∨ ((N - 1 : ℕ) : ℤ) - 1 = N ∨
            ((N - 1 : ℕ) : ℤ) - 1 = -(N : ℤ)) := by omega
        have hc3 : ((N - 1 : ℕ) : ℤ) + 1 = 0 ∨ ((N - 1 : ℕ) : ℤ) + 1 = N ∨
            ((N - 1 : ℕ) : ℤ) + 1 = -(N : ℤ) := Or.inr (Or.inl (by omega))
        simp only [show N - 1 ≠ 0 by omega, show N - 1 ≠ 1 by omega, ite_false, or_true,
          ite_true, ite_eq_right_iff.mpr fun h => absurd h hc1,
          ite_eq_right_iff.mpr fun h => absurd h hc2,
          ite_eq_left_iff.mpr fun h => absurd hc3 h, hexp_N1]
        field_simp; ring
      · have hc1 : ¬ ((k.1 : ℤ) = 0 ∨ (k.1 : ℤ) = N ∨ (k.1 : ℤ) = -(N : ℤ)) := by omega
        have hc2 : ¬ ((k.1 : ℤ) - 1 = 0 ∨ (k.1 : ℤ) - 1 = N ∨ (k.1 : ℤ) - 1 = -(N : ℤ)) := by omega
        have hc3 : ¬ ((k.1 : ℤ) + 1 = 0 ∨ (k.1 : ℤ) + 1 = N ∨ (k.1 : ℤ) + 1 = -(N : ℤ)) := by omega
        simp only [hk0, hk1, hkN1, ite_false, or_self,
          ite_eq_right_iff.mpr fun h => absurd h hc1,
          ite_eq_right_iff.mpr fun h => absurd h hc2,
          ite_eq_right_iff.mpr fun h => absurd h hc3]
        ring

private lemma conj_charmatrix {N : ℕ} (P Pinv A : Matrix (Fin N) (Fin N) ℂ)
    (hPPinv : Pinv * P = 1) :
    Pinv.map Polynomial.C * Matrix.charmatrix A * P.map Polynomial.C =
      Matrix.charmatrix (Pinv * A * P) := by
  have hP : Pinv.map Polynomial.C * P.map Polynomial.C = 1 := by
    rw [← Matrix.map_mul, hPPinv, Matrix.map_one Polynomial.C (map_zero _) (map_one _)]
  have hmap_mul : ∀ X Y : Matrix (Fin N) (Fin N) ℂ,
      RingHom.mapMatrix Polynomial.C (X * Y) =
        RingHom.mapMatrix Polynomial.C X * RingHom.mapMatrix Polynomial.C Y :=
    fun X Y => by ext i j : 1; simp [Matrix.mul_apply]
  rw [Matrix.charmatrix, Matrix.charmatrix, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.scalar_commute Polynomial.X (fun r' => Commute.all _ r') (Pinv.map Polynomial.C),
    Matrix.mul_assoc, hP, Matrix.mul_one, hmap_mul (Pinv * A) P, hmap_mul Pinv A]
  rfl

/-- Characteristic polynomial of $\mathbf{A}_0 + \mathbf{A}_2$ for all $N \ge 3$:
$\chi_{\mathbf{A}_0 + \mathbf{A}_2}(X) = X (X + 1)^{N - 3} (X + 1/2)^2$. -/
theorem charpoly_matA0_add_matA2 {N : ℕ} (hN : 3 ≤ N) :
    (matA0 N + matA2 N).charpoly =
      Polynomial.X * (Polynomial.X + 1) ^ (N - 3) * (Polynomial.X + Polynomial.C (1 / 2)) ^ 2 := by
  have hN0 : 0 < N := by omega
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective (algebraMap ℝ ℂ))
  rw [← Matrix.charpoly_map]
  have hconj : ((matA0 N + matA2 N).map (algebraMap ℝ ℂ)).charpoly =
      (Matrix.diagonal (phaseWaveSumEig N)).charpoly := by
    have hsim : dftInvMatrix N * ((matA0 N + matA2 N).map (algebraMap ℝ ℂ)) * dftMatrix N =
        Matrix.diagonal (phaseWaveSumEig N) := by
      rw [Matrix.mul_assoc, map_matA0_add_matA2_mul_dftMatrix hN, ← Matrix.mul_assoc,
        dftInvMatrix_mul_dftMatrix hN0, Matrix.one_mul]
    have hmap_det : ∀ M : Matrix (Fin N) (Fin N) ℂ,
        (M.map Polynomial.C).det = Polynomial.C M.det :=
      fun M => (RingHom.map_det Polynomial.C M).symm
    rw [← hsim, Matrix.charpoly, Matrix.charpoly,
      ← conj_charmatrix (dftMatrix N) (dftInvMatrix N) _ (dftInvMatrix_mul_dftMatrix hN0),
      Matrix.det_mul, Matrix.det_mul, hmap_det, hmap_det,
      mul_right_comm, ← map_mul, ← Matrix.det_mul, dftInvMatrix_mul_dftMatrix hN0,
      Matrix.det_one, map_one, one_mul]
  rw [hconj, Matrix.charpoly_diagonal]
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let iN1 : Fin N := ⟨N - 1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congr_arg Fin.val h; dsimp [i0, i1] at this; omega
  have h0N1 : i0 ≠ iN1 := fun h => by have := congr_arg Fin.val h; dsimp [i0, iN1] at this; omega
  have h1N1 : i1 ≠ iN1 := fun h => by have := congr_arg Fin.val h; dsimp [i1, iN1] at this; omega
  let s1 : Finset (Fin N) := Finset.univ.erase i0
  let s2 : Finset (Fin N) := s1.erase i1
  let s3 : Finset (Fin N) := s2.erase iN1
  have hi1_s1 : i1 ∈ s1 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
  have hiN1_s2 : iN1 ∈ s2 :=
    Finset.mem_erase.mpr ⟨h1N1.symm, Finset.mem_erase.mpr ⟨h0N1.symm, Finset.mem_univ _⟩⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
    ← Finset.mul_prod_erase s1 _ hi1_s1,
    ← Finset.mul_prod_erase s2 _ hiN1_s2]
  have hrem : ∀ k ∈ s3,
      (Polynomial.X - Polynomial.C (phaseWaveSumEig N k)) = Polynomial.X + 1 := by
    intro k hk
    have hkN1 : k.1 ≠ N - 1 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
    have hk2 : k ∈ s2 := (Finset.mem_erase.mp hk).2
    have hk1 : k.1 ≠ 1 := fun h => (Finset.mem_erase.mp hk2).1 (Fin.ext h)
    have hk0 : k.1 ≠ 0 :=
      fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hk2).2).1 (Fin.ext h)
    simp only [phaseWaveSumEig, hk0, hk1, hkN1, ite_false, or_self, map_neg, map_one,
      sub_neg_eq_add]
  rw [Finset.prod_congr rfl hrem, Finset.prod_const]
  have hcard : s3.card = N - 3 := by
    have hc1 : s1.card = N - 1 := by simp [s1, Finset.card_erase_of_mem (Finset.mem_univ i0)]
    have hc2 : s2.card = N - 2 := by rw [Finset.card_erase_of_mem hi1_s1, hc1]; omega
    rw [Finset.card_erase_of_mem hiN1_s2, hc2]; omega
  rw [hcard]
  have he0 : Polynomial.X - Polynomial.C (phaseWaveSumEig N i0) = Polynomial.X := by
    simp [phaseWaveSumEig, i0]
  have he1 : Polynomial.X - Polynomial.C (phaseWaveSumEig N i1) =
      Polynomial.X + Polynomial.C (1 / 2) := by
    simp [phaseWaveSumEig, i1, show (1 : ℕ) ≠ 0 by omega, sub_neg_eq_add]
  have heN1 : Polynomial.X - Polynomial.C (phaseWaveSumEig N iN1) =
      Polynomial.X + Polynomial.C (1 / 2) := by
    simp [phaseWaveSumEig, iN1, show N - 1 ≠ 0 by omega, sub_neg_eq_add]
  rw [he0, he1, heN1]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_one, Polynomial.map_C, Complex.coe_algebraMap]
  norm_num; ring

private lemma charpoly_smul_field {N : ℕ} {K : Type*} [Field K] (c : K) (hc : c ≠ 0)
    (M : Matrix (Fin N) (Fin N) K) :
    (c • M).charpoly =
      Polynomial.C (c ^ N) * M.charpoly.comp (Polynomial.C c⁻¹ * Polynomial.X) := by
  let f : Polynomial K →+* Polynomial K :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C c⁻¹ * Polynomial.X)
  have hmat : Matrix.charmatrix (c • M) =
      Polynomial.C c • (RingHom.mapMatrix f (Matrix.charmatrix M)) := by
    ext i j : 1
    simp only [Matrix.charmatrix_apply, Matrix.smul_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.diagonal_apply, smul_eq_mul, f, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_sub, Polynomial.eval₂_C]
    split_ifs with hij
    · subst hij
      simp only [Polynomial.eval₂_X, mul_sub, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc, map_one, one_mul]
    · simp only [Polynomial.eval₂_zero, zero_sub, mul_neg, map_mul]
  rw [Matrix.charpoly, hmat, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det, ← map_pow]
  rfl

/-- Exact characteristic polynomial of the static phase wave Jacobian $M_{spw}$ at $K = 0$ for
all $N \ge 3$ (Table I, lines 329–337):
$\chi_{M_{spw}}(X) = X^{N + 1} (X + J/2)^{N - 3} (X + J/4)^2$. -/
theorem charpoly_staticPhaseWaveJacobian {N : ℕ} (hN : 3 ≤ N) (J C : ℝ) :
    (staticPhaseWaveJacobian N J 0 C).charpoly =
      Polynomial.X ^ (N + 1) * (Polynomial.X + Polynomial.C (J / 2)) ^ (N - 3) *
        (Polynomial.X + Polynomial.C (J / 4)) ^ 2 := by
  rw [staticPhaseWaveJacobian_zero, charpoly_fromBlocks_repeat_row, Fintype.card_fin, ← smul_add]
  by_cases hJ : J = 0
  · subst hJ
    simp only [zero_div, zero_smul, Matrix.charpoly_zero, Fintype.card_fin, Polynomial.C_0,
      add_zero]
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  · have hc : J / 2 ≠ 0 := div_ne_zero hJ (by norm_num)
    rw [charpoly_smul_field (J / 2) hc, charpoly_matA0_add_matA2 hN]
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.add_comp,
      Polynomial.one_comp, Polynomial.C_comp]
    have hpow : Polynomial.C ((J / 2) ^ N) =
        Polynomial.C (J / 2) * Polynomial.C ((J / 2) ^ (N - 3)) *
          Polynomial.C ((J / 2) ^ 2) := by
      have hN1 : (J / 2) ^ N = (J / 2) * (J / 2) ^ (N - 3) * (J / 2) ^ 2 := by
        conv_lhs => rw [show N = 1 + ((N - 3) + 2) by omega, pow_add, pow_add, pow_one,
          ← mul_assoc]
      rw [hN1, map_mul, map_mul]
    rw [hpow]
    have hf1 : Polynomial.C (J / 2) * (Polynomial.C (J / 2)⁻¹ * Polynomial.X) =
        Polynomial.X := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    have hf2 : Polynomial.C ((J / 2) ^ (N - 3)) *
        (Polynomial.C (J / 2)⁻¹ * Polynomial.X + 1) ^ (N - 3) =
        (Polynomial.X + Polynomial.C (J / 2)) ^ (N - 3) := by
      rw [map_pow, ← mul_pow, mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one,
        one_mul, mul_one]
    have hf3 : Polynomial.C ((J / 2) ^ 2) *
        (Polynomial.C (J / 2)⁻¹ * Polynomial.X + Polynomial.C (1 / 2)) ^ 2 =
        (Polynomial.X + Polynomial.C (J / 4)) ^ 2 := by
      rw [map_pow, ← mul_pow, mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one,
        one_mul, ← map_mul]
      have h4 : J / 2 * (1 / 2) = J / 4 := by ring
      rw [h4]
    have hcalc : Polynomial.X ^ N *
        (Polynomial.C (J / 2) * Polynomial.C ((J / 2) ^ (N - 3)) * Polynomial.C ((J / 2) ^ 2) *
          (Polynomial.C (J / 2)⁻¹ * Polynomial.X *
              (Polynomial.C (J / 2)⁻¹ * Polynomial.X + 1) ^ (N - 3) *
            (Polynomial.C (J / 2)⁻¹ * Polynomial.X + Polynomial.C (1 / 2)) ^ 2)) =
        Polynomial.X ^ N *
          ((Polynomial.C (J / 2) * (Polynomial.C (J / 2)⁻¹ * Polynomial.X)) *
            (Polynomial.C ((J / 2) ^ (N - 3)) *
              (Polynomial.C (J / 2)⁻¹ * Polynomial.X + 1) ^ (N - 3)) *
            (Polynomial.C ((J / 2) ^ 2) *
              (Polynomial.C (J / 2)⁻¹ * Polynomial.X + Polynomial.C (1 / 2)) ^ 2)) := by ring
    rw [hcalc, hf1, hf2, hf3]; ring

/-- Table I, row 1 ($N = 2$): $\chi_{M_{spw}}(X) = X^4$. -/
theorem charpoly_staticPhaseWaveJacobian_two (J C : ℝ) :
    (staticPhaseWaveJacobian 2 J 0 C).charpoly = Polynomial.X ^ 4 := by
  rw [staticPhaseWaveJacobian_zero, charpoly_fromBlocks_repeat_row, Fintype.card_fin, ← smul_add]
  have hzero : matA0 2 + matA2 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matA0_apply, matA2_apply, neg_div, Real.cos_pi] <;> ring
  rw [hzero, smul_zero, Matrix.charpoly_zero, Fintype.card_fin, ← pow_add]

/-- Table I, row 2 ($N = 3$): $\chi_{M_{spw}}(X) = X^4 (X + J/4)^2$. -/
theorem charpoly_staticPhaseWaveJacobian_three (J C : ℝ) :
    (staticPhaseWaveJacobian 3 J 0 C).charpoly =
      Polynomial.X ^ 4 * (Polynomial.X + Polynomial.C (J / 4)) ^ 2 := by
  rw [charpoly_staticPhaseWaveJacobian (by omega)]; simp

/-- Exact characteristic polynomial at $N = 4$:
$\chi_{M_{spw}}(X) = X^5 (X + J/2) (X + J/4)^2$. -/
theorem charpoly_staticPhaseWaveJacobian_four (J C : ℝ) :
    (staticPhaseWaveJacobian 4 J 0 C).charpoly =
      Polynomial.X ^ 5 * (Polynomial.X + Polynomial.C (J / 2)) *
        (Polynomial.X + Polynomial.C (J / 4)) ^ 2 := by
  rw [charpoly_staticPhaseWaveJacobian (by omega)]; simp

/-- Counterexample to Table I row 3 ($N = 4$, line 331), which prints
$(0, 6), (-J/2, 2)$ instead of $(0, 5), (-J/2, 1), (-J/4, 2)$: whenever $J \ne 0$, the exact
characteristic polynomial at $N = 4$ differs from $X^6 (X + J/2)^2$. -/
theorem charpoly_staticPhaseWaveJacobian_four_ne_table1 {J : ℝ} (hJ : J ≠ 0) (C : ℝ) :
    (staticPhaseWaveJacobian 4 J 0 C).charpoly ≠
      Polynomial.X ^ 6 * (Polynomial.X + Polynomial.C (J / 2)) ^ 2 := by
  intro heq
  have hev := congr_arg (Polynomial.eval (-J / 4)) heq
  rw [charpoly_staticPhaseWaveJacobian_four] at hev
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_C] at hev
  have h1 : -J / 4 + J / 4 = 0 := by ring
  rw [h1, zero_pow (by norm_num), mul_zero] at hev
  have h2 : (-J / 4) ^ 6 * (-J / 4 + J / 2) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 6 fun h => hJ (by linarith))
      (pow_ne_zero 2 fun h => hJ (by linarith))
  exact h2 hev.symm

/-- Table I, row 4 ($N \ge 5$):
$\chi_{M_{spw}}(X) = X^{N + 1} (X + J/2)^{N - 3} (X + J/4)^2$. -/
theorem charpoly_staticPhaseWaveJacobian_ge_five {N : ℕ} (hN : 5 ≤ N) (J C : ℝ) :
    (staticPhaseWaveJacobian N J 0 C).charpoly =
      Polynomial.X ^ (N + 1) * (Polynomial.X + Polynomial.C (J / 2)) ^ (N - 3) *
        (Polynomial.X + Polynomial.C (J / 4)) ^ 2 :=
  charpoly_staticPhaseWaveJacobian (by omega) J C

/-- Linear stability characterization of the static phase wave state for all $N \ge 3$
(line 337): zero has algebraic multiplicity $N + 1$ and all nonzero eigenvalues are strictly
negative iff $J > 0$. -/
theorem staticPhaseWaveJacobian_stable_iff {N : ℕ} (hN : 3 ≤ N) (J C : ℝ) :
    (Polynomial.rootMultiplicity 0 (staticPhaseWaveJacobian N J 0 C).charpoly = N + 1 ∧
      ∀ lam : ℝ, (staticPhaseWaveJacobian N J 0 C).charpoly.IsRoot lam → lam ≠ 0 → lam < 0) ↔
      0 < J := by
  rw [charpoly_staticPhaseWaveJacobian hN]
  set P : Polynomial ℝ :=
    Polynomial.X ^ (N + 1) * (Polynomial.X + Polynomial.C (J / 2)) ^ (N - 3) *
      (Polynomial.X + Polynomial.C (J / 4)) ^ 2
  have hXpow : Polynomial.rootMultiplicity 0 ((Polynomial.X : Polynomial ℝ) ^ (N + 1)) = N + 1 := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℝ) (N + 1)
  constructor
  · rintro ⟨hmult, hneg⟩
    have hJ0 : J ≠ 0 := by
      intro hJ
      have hP0 : P = Polynomial.X ^ (2 * N) := by
        dsimp [P]; rw [hJ]; simp only [zero_div, Polynomial.C_0, add_zero]
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hX2N : Polynomial.rootMultiplicity 0 ((Polynomial.X : Polynomial ℝ) ^ (2 * N)) =
          2 * N := by simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℝ) (2 * N)
      rw [hP0, hX2N] at hmult
      omega
    have hroot : P.IsRoot (-J / 4) := by
      dsimp [P]
      simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_C]
      have h0 : -J / 4 + J / 4 = 0 := by ring
      rw [h0, zero_pow (by norm_num), mul_zero]
    have hlt := hneg (-J / 4) hroot (fun h => hJ0 (by linarith))
    linarith
  · intro hJ
    have hJ2 : J / 2 ≠ 0 := by linarith
    have hJ4 : J / 4 ≠ 0 := by linarith
    let Q : Polynomial ℝ :=
      (Polynomial.X + Polynomial.C (J / 2)) ^ (N - 3) * (Polynomial.X + Polynomial.C (J / 4)) ^ 2
    have hQ0 : Q.eval 0 ≠ 0 := by
      dsimp [Q]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, zero_add]
      exact mul_ne_zero (pow_ne_zero _ hJ2) (pow_ne_zero _ hJ4)
    have hQne : Q ≠ 0 := fun h => hQ0 (by simp [h])
    have hPQ : P = Polynomial.X ^ (N + 1) * Q := by dsimp [P, Q]; ring
    have hXQne : Polynomial.X ^ (N + 1) * Q ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hQne
    rw [hPQ]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.rootMultiplicity_mul hXQne, hXpow,
        Polynomial.rootMultiplicity_eq_zero hQ0, add_zero]
    · intro lam hlam hlam0
      simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Q, Polynomial.eval_add, Polynomial.eval_C] at hlam
      rcases mul_eq_zero.mp hlam with hX | hQlam
      · exact absurd (eq_zero_of_pow_eq_zero hX) hlam0
      · rcases mul_eq_zero.mp hQlam with hJ2' | hJ4'
        · have h0 := eq_zero_of_pow_eq_zero hJ2'; linarith
        · have h0 := eq_zero_of_pow_eq_zero hJ4'; linarith

end Papers.arxiv_2504_14912
