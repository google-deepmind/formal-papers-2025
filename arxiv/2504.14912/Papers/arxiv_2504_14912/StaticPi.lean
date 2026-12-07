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

public import Papers.arxiv_2504_14912.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Static $\pi$ State and Linearization

Formalizes Section III.A and the Jacobian linearization of Section III.B.1 of Ghosh, O'Keeffe,
Sar, and Ghosh on the static $\pi$ collective state of the 1D pulsating swarmalator model on the
ring, under standard Lean axioms.

## Main declarations

- `staticPiX`, `staticPiTheta`: balanced two-cluster static $\pi$ configuration on
  `Fin (2 * m)` at $(x_0, \theta_0)$ and $(x_0 + \pi, \theta_0 + \pi)$.
- `orderParamX_staticPi`, `syncRadiusX_staticPi`, `orderParamTheta_staticPi`,
  `syncRadiusTheta_staticPi`, `corrRadiusPlus_staticPi`, `corrRadiusMinus_staticPi`,
  `antiphaseRadiusX_staticPi`, `antiphaseRadiusTheta_staticPi`: exact order parameters
  $R_x = 0$, $r_x = 0$, $R_\theta = 0$, $r_\theta = 0$, $S_+ = S_- = 1$,
  $r_{2x} = r_{2\theta} = 1$.
- `isEquilibrium_staticPi_iff`, `isEquilibrium_staticPi_zero`, `isEquilibrium_staticPi_pi`,
  `not_isEquilibrium_staticPi_pi_div_four`: equilibrium characterization $\sin(2\theta_0) = 0$
  (or $K = 0$), with counterexample at $\theta_0 = \pi / 4$.
- `matA0`, `matA1`, `staticPiBlockDiag`, `staticPiBlockOff`, `staticPiJacobian`,
  `staticPiXiEta`: mean-coupling blocks $\mathbf{A}_0, \mathbf{A}_1$, the $2N \times 2N$
  Jacobian $M_{s\pi}$, and the $(\xi, \eta)$ equilibrium point.
- `hasDerivAt_swarmalatorVecXiEta_staticPi`, `deriv_swarmalatorVecXiEta_staticPi`,
  `fderiv_swarmalatorVecXiEta_staticPi`, `deriv_swarmalatorVecXiEta_sync`: exact partial and
  Fréchet derivatives of `swarmalatorVecXiEta` at the balanced static $\pi$ equilibrium and the
  uniform $(\pi, \pi)$ configuration.

## Source correspondence

- `main_v2-arxiv.tex` (`arXiv:2504.14912v1`), Section III.A
  (lines 136–137) and Section III.B.1 (`Stability of the static \pi state`, lines 154–235,
  Eqs. (16)–(22)).
-/

public section

namespace Papers.arxiv_2504_14912

open scoped BigOperators Matrix

/-! ### Static $\pi$ Configuration, Order Parameters, and Equilibrium -/

/-- Spatial coordinates of a balanced static $\pi$ configuration on `Fin (2 * m)`,
with the first `m` swarmalators at `x₀` and the remaining `m` at `x₀ + π`. -/
noncomputable def staticPiX {m : ℕ} (x₀ : ℝ) : Fin (2 * m) → ℝ :=
  fun i => if i.1 < m then x₀ else x₀ + Real.pi

@[simp]
lemma staticPiX_apply {m : ℕ} (x₀ : ℝ) (i : Fin (2 * m)) :
    staticPiX x₀ i = if i.1 < m then x₀ else x₀ + Real.pi := by rfl

/-- Phase coordinates of a balanced static $\pi$ configuration on `Fin (2 * m)`,
with the first `m` swarmalators at `θ₀` and the remaining `m` at `θ₀ + π`. -/
noncomputable def staticPiTheta {m : ℕ} (θ₀ : ℝ) : Fin (2 * m) → ℝ :=
  fun i => if i.1 < m then θ₀ else θ₀ + Real.pi

@[simp]
lemma staticPiTheta_apply {m : ℕ} (θ₀ : ℝ) (i : Fin (2 * m)) :
    staticPiTheta θ₀ i = if i.1 < m then θ₀ else θ₀ + Real.pi := by rfl

private def finLeft (m : ℕ) (j : Fin m) : Fin (2 * m) := ⟨j.1, by omega⟩

private def finRight (m : ℕ) (j : Fin m) : Fin (2 * m) := ⟨m + j.1, by omega⟩

private lemma finRight_not_lt (m : ℕ) (j : Fin m) : ¬ (finRight m j).1 < m := by
  simp only [finRight]; omega

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Fin (2 * m) → α) :
    ∑ j : Fin (2 * m), f j =
      (∑ j : Fin m, f (finLeft m j)) + ∑ j : Fin m, f (finRight m j) := by
  let e : Fin (m + m) ≃ Fin (2 * m) := finCongr (two_mul m).symm
  rw [← Fintype.sum_equiv e (fun j => f (e j)) f (fun _ => rfl), Fin.sum_univ_add]
  congr 1

private lemma exp_I_mul_add_pi (r : ℝ) :
    Complex.exp (Complex.I * ((r + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (r : ℂ)) := by
  have harg : Complex.I * ((r + Real.pi : ℝ) : ℂ) =
      Complex.I * (r : ℂ) + (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; ring

private lemma exp_I_mul_add_two_pi (r : ℝ) :
    Complex.exp (Complex.I * ((r + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (r : ℂ)) := by
  have harg : Complex.I * ((r + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (r : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma avg_exp_const_of_forall {m : ℕ} (hm : 0 < m) (f : Fin (2 * m) → ℝ) (c : ℝ)
    (hf : ∀ j : Fin (2 * m),
      Complex.exp (Complex.I * (f j : ℂ)) = Complex.exp (Complex.I * (c : ℂ))) :
    (((2 * m : ℕ) : ℂ))⁻¹ * ∑ j : Fin (2 * m), Complex.exp (Complex.I * (f j : ℂ)) =
      Complex.exp (Complex.I * (c : ℂ)) := by
  have hm0 : ((2 * m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [hf]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hm0, one_mul]

/-- In a balanced static $\pi$ configuration, the spatial complex order parameter vanishes:
$R_x = 0$. -/
theorem orderParamX_staticPi (m : ℕ) (x₀ : ℝ) :
    orderParamX (staticPiX (m := m) x₀) = 0 := by
  rw [orderParamX_apply, sum_fin_two_mul]
  have h1 : ∑ j : Fin m, Complex.exp (Complex.I * (staticPiX x₀ (finLeft m j) : ℂ)) =
      ∑ _j : Fin m, Complex.exp (Complex.I * (x₀ : ℂ)) :=
    Finset.sum_congr rfl fun j _ => by simp [finLeft, staticPiX_apply, j.isLt]
  have h2 : ∑ j : Fin m, Complex.exp (Complex.I * (staticPiX x₀ (finRight m j) : ℂ)) =
      ∑ _j : Fin m, -Complex.exp (Complex.I * (x₀ : ℂ)) :=
    Finset.sum_congr rfl fun j _ => by
      simp only [staticPiX_apply, finRight_not_lt, ↓reduceIte]; exact exp_I_mul_add_pi x₀
  rw [h1, h2, Finset.sum_neg_distrib, add_neg_cancel, mul_zero]

/-- In a balanced static $\pi$ configuration, $r_x = 0$ (line 155). -/
theorem syncRadiusX_staticPi (m : ℕ) (x₀ : ℝ) :
    syncRadiusX (staticPiX (m := m) x₀) = 0 := by
  rw [syncRadiusX_apply, orderParamX_staticPi, norm_zero]

/-- In a balanced static $\pi$ configuration, the phase complex order parameter vanishes:
$R_\theta = 0$. -/
theorem orderParamTheta_staticPi (m : ℕ) (θ₀ : ℝ) :
    orderParamTheta (staticPiTheta (m := m) θ₀) = 0 := by
  rw [orderParamTheta_apply, sum_fin_two_mul]
  have h1 : ∑ j : Fin m, Complex.exp (Complex.I * (staticPiTheta θ₀ (finLeft m j) : ℂ)) =
      ∑ _j : Fin m, Complex.exp (Complex.I * (θ₀ : ℂ)) :=
    Finset.sum_congr rfl fun j _ => by simp [finLeft, staticPiTheta_apply, j.isLt]
  have h2 : ∑ j : Fin m, Complex.exp (Complex.I * (staticPiTheta θ₀ (finRight m j) : ℂ)) =
      ∑ _j : Fin m, -Complex.exp (Complex.I * (θ₀ : ℂ)) :=
    Finset.sum_congr rfl fun j _ => by
      simp only [staticPiTheta_apply, finRight_not_lt, ↓reduceIte]; exact exp_I_mul_add_pi θ₀
  rw [h1, h2, Finset.sum_neg_distrib, add_neg_cancel, mul_zero]

/-- In a balanced static $\pi$ configuration, $r_\theta = 0$. -/
theorem syncRadiusTheta_staticPi (m : ℕ) (θ₀ : ℝ) :
    syncRadiusTheta (staticPiTheta (m := m) θ₀) = 0 := by
  rw [syncRadiusTheta_apply, orderParamTheta_staticPi, norm_zero]

/-- In a balanced static $\pi$ configuration, $W_+ = e^{i(x_0 + \theta_0)}$ for $m > 0$. -/
theorem orderParamPlus_staticPi {m : ℕ} (hm : 0 < m) (x₀ θ₀ : ℝ) :
    orderParamPlus (staticPiX (m := m) x₀) (staticPiTheta θ₀) =
      Complex.exp (Complex.I * ((x₀ + θ₀ : ℝ) : ℂ)) := by
  rw [orderParamPlus_apply]
  refine avg_exp_const_of_forall hm _ (x₀ + θ₀) fun j => ?_
  by_cases hj : j.1 < m
  · simp [staticPiX_apply, staticPiTheta_apply, hj]
  · have hadd : (x₀ + Real.pi) + (θ₀ + Real.pi) = (x₀ + θ₀) + 2 * Real.pi := by ring
    simp only [staticPiX_apply, staticPiTheta_apply, hj, ↓reduceIte, hadd]
    exact exp_I_mul_add_two_pi (x₀ + θ₀)

/-- In a balanced static $\pi$ configuration with $m > 0$, $S_+ = 1$ (line 136). -/
theorem corrRadiusPlus_staticPi {m : ℕ} (hm : 0 < m) (x₀ θ₀ : ℝ) :
    corrRadiusPlus (staticPiX (m := m) x₀) (staticPiTheta θ₀) = 1 := by
  rw [corrRadiusPlus_apply, orderParamPlus_staticPi hm, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- In a balanced static $\pi$ configuration, $W_- = e^{i(x_0 - \theta_0)}$ for $m > 0$. -/
theorem orderParamMinus_staticPi {m : ℕ} (hm : 0 < m) (x₀ θ₀ : ℝ) :
    orderParamMinus (staticPiX (m := m) x₀) (staticPiTheta θ₀) =
      Complex.exp (Complex.I * ((x₀ - θ₀ : ℝ) : ℂ)) := by
  rw [orderParamMinus_apply]
  refine avg_exp_const_of_forall hm _ (x₀ - θ₀) fun j => ?_
  by_cases hj : j.1 < m
  · simp [staticPiX_apply, staticPiTheta_apply, hj]
  · have hsub : (x₀ + Real.pi) - (θ₀ + Real.pi) = x₀ - θ₀ := by ring
    simp [staticPiX_apply, staticPiTheta_apply, hj, hsub]

/-- In a balanced static $\pi$ configuration with $m > 0$, $S_- = 1$ (line 136). -/
theorem corrRadiusMinus_staticPi {m : ℕ} (hm : 0 < m) (x₀ θ₀ : ℝ) :
    corrRadiusMinus (staticPiX (m := m) x₀) (staticPiTheta θ₀) = 1 := by
  rw [corrRadiusMinus_apply, orderParamMinus_staticPi hm, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- In a balanced static $\pi$ configuration with $m > 0$, $R_{2x} = e^{2 i x_0}$. -/
theorem orderParam2X_staticPi {m : ℕ} (hm : 0 < m) (x₀ : ℝ) :
    orderParam2X (staticPiX (m := m) x₀) = Complex.exp (Complex.I * ((2 * x₀ : ℝ) : ℂ)) := by
  rw [orderParam2X_apply]
  refine avg_exp_const_of_forall hm _ (2 * x₀) fun j => ?_
  by_cases hj : j.1 < m
  · simp [staticPiX_apply, hj]
  · have hmul : 2 * (x₀ + Real.pi) = 2 * x₀ + 2 * Real.pi := by ring
    simp only [staticPiX_apply, hj, ↓reduceIte, hmul]
    exact exp_I_mul_add_two_pi (2 * x₀)

/-- In a balanced static $\pi$ configuration with $m > 0$, $r_{2x} = 1$ (line 136). -/
theorem antiphaseRadiusX_staticPi {m : ℕ} (hm : 0 < m) (x₀ : ℝ) :
    antiphaseRadiusX (staticPiX (m := m) x₀) = 1 := by
  rw [antiphaseRadiusX_apply, orderParam2X_staticPi hm, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- In a balanced static $\pi$ configuration with $m > 0$, $R_{2\theta} = e^{2 i \theta_0}$. -/
theorem orderParam2Theta_staticPi {m : ℕ} (hm : 0 < m) (θ₀ : ℝ) :
    orderParam2Theta (staticPiTheta (m := m) θ₀) =
      Complex.exp (Complex.I * ((2 * θ₀ : ℝ) : ℂ)) := by
  rw [orderParam2Theta_apply]
  refine avg_exp_const_of_forall hm _ (2 * θ₀) fun j => ?_
  by_cases hj : j.1 < m
  · simp [staticPiTheta_apply, hj]
  · have hmul : 2 * (θ₀ + Real.pi) = 2 * θ₀ + 2 * Real.pi := by ring
    simp only [staticPiTheta_apply, hj, ↓reduceIte, hmul]
    exact exp_I_mul_add_two_pi (2 * θ₀)

/-- In a balanced static $\pi$ configuration with $m > 0$, $r_{2\theta} = 1$ (line 136). -/
theorem antiphaseRadiusTheta_staticPi {m : ℕ} (hm : 0 < m) (θ₀ : ℝ) :
    antiphaseRadiusTheta (staticPiTheta (m := m) θ₀) = 1 := by
  rw [antiphaseRadiusTheta_apply, orderParam2Theta_staticPi hm, mul_comm,
    Complex.norm_exp_ofReal_mul_I]

/-- Spatial velocity vanishes identically for any static $\pi$ configuration `(x₀, θ₀)`. -/
theorem velocityX_staticPi (m : ℕ) (J x₀ θ₀ : ℝ) (i : Fin (2 * m)) :
    velocityX J (staticPiX x₀) (staticPiTheta θ₀) i = 0 := by
  rw [velocityX_apply]
  have hzero : ∀ j : Fin (2 * m),
      Real.sin (staticPiX x₀ j - staticPiX x₀ i) *
        Real.cos (staticPiTheta θ₀ j - staticPiTheta θ₀ i) = 0 := fun j => by
    by_cases hj : j.1 < m <;> by_cases hi : i.1 < m <;>
      simp [staticPiX_apply, hj, hi, Real.sin_neg]
  simp only [hzero, Finset.sum_const_zero, mul_zero]

/-- Exact phase velocity in a balanced static $\pi$ configuration with $m > 0$:
$\dot{\theta}_i = -\frac{K}{2} \sin(2\theta_0)$. -/
theorem velocityTheta_staticPi {m : ℕ} (hm : 0 < m) (K x₀ θ₀ : ℝ) (i : Fin (2 * m)) :
    velocityTheta K (staticPiX x₀) (staticPiTheta θ₀) i = -(K / 2) * Real.sin (2 * θ₀) := by
  rw [velocityTheta_apply, sum_fin_two_mul]
  have hcosL : ∀ j : Fin m, 1 + Real.cos (staticPiTheta θ₀ (finLeft m j)) = 1 + Real.cos θ₀ :=
    fun j => by simp [finLeft, staticPiTheta_apply, j.isLt]
  have hcosR : ∀ j : Fin m, 1 + Real.cos (staticPiTheta θ₀ (finRight m j)) = 1 - Real.cos θ₀ :=
    fun j => by
      simp only [staticPiTheta_apply, finRight_not_lt, ↓reduceIte, Real.cos_add_pi]; ring
  have hdxL : ∀ j : Fin m,
      Real.cos (staticPiX x₀ (finLeft m j) - staticPiX x₀ i) = if i.1 < m then 1 else -1 :=
    fun j => by
      by_cases hi : i.1 < m
      · simp [finLeft, staticPiX_apply, hi, j.isLt]
      · have hsub : x₀ - (x₀ + Real.pi) = -Real.pi := by ring
        simp only [finLeft, staticPiX_apply, hi, j.isLt, ↓reduceIte, hsub, Real.cos_neg,
          Real.cos_pi]
  have hdxR : ∀ j : Fin m,
      Real.cos (staticPiX x₀ (finRight m j) - staticPiX x₀ i) = if i.1 < m then -1 else 1 :=
    fun j => by
      by_cases hi : i.1 < m
      · have hadd : (x₀ + Real.pi) - x₀ = Real.pi := by ring
        simp only [staticPiX_apply, finRight_not_lt, hi, ↓reduceIte, hadd, Real.cos_pi]
      · simp [staticPiX_apply, finRight_not_lt, hi]
  simp only [hcosL, hcosR, hdxL, hdxR, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hsin : Real.sin (staticPiTheta θ₀ i) = if i.1 < m then Real.sin θ₀ else -Real.sin θ₀ := by
    by_cases hi : i.1 < m <;> simp [staticPiTheta_apply, hi, Real.sin_add_pi]
  rw [hsin]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  by_cases hi : i.1 < m <;>
    · simp only [hi, ↓reduceIte, Real.sin_two_mul]; push_cast; field_simp; ring

/-- Characterization of equilibrium for balanced static $\pi$ states ($m > 0$):
`(staticPiX x₀, staticPiTheta θ₀)` is an equilibrium iff $K = 0$ or $\sin(2\theta_0) = 0$. -/
theorem isEquilibrium_staticPi_iff {m : ℕ} (hm : 0 < m) (J K x₀ θ₀ : ℝ) :
    IsEquilibrium J K (staticPiX (m := m) x₀) (staticPiTheta θ₀) ↔
      K = 0 ∨ Real.sin (2 * θ₀) = 0 := by
  rw [isEquilibrium_iff]
  constructor
  · intro ⟨_, hθ⟩
    have h0 := hθ ⟨0, by omega⟩
    rw [velocityTheta_staticPi hm] at h0
    exact mul_eq_zero.mp (by linarith : K * Real.sin (2 * θ₀) = 0)
  · intro h
    refine ⟨velocityX_staticPi m J x₀ θ₀, fun i => ?_⟩
    rw [velocityTheta_staticPi hm]
    rcases h with rfl | hsin
    · simp
    · simp [hsin]

/-- Every balanced static $\pi$ configuration with $\theta_0 = 0$ is an equilibrium for all
$m$, $J$, $K$, $x_0$. -/
theorem isEquilibrium_staticPi_zero (m : ℕ) (J K x₀ : ℝ) :
    IsEquilibrium J K (staticPiX (m := m) x₀) (staticPiTheta 0) := by
  rw [isEquilibrium_iff]
  refine ⟨velocityX_staticPi m J x₀ 0, fun i => ?_⟩
  rw [velocityTheta_apply]
  have hsin : Real.sin (staticPiTheta (m := m) 0 i) = 0 := by
    by_cases hi : i.1 < m <;> simp [staticPiTheta_apply, hi]
  simp only [hsin, zero_mul, Finset.sum_const_zero, mul_zero]

/-- Every balanced static $\pi$ configuration with $\theta_0 = \pi$ is an equilibrium for all
$m$, $J$, $K$, $x_0$. -/
theorem isEquilibrium_staticPi_pi (m : ℕ) (J K x₀ : ℝ) :
    IsEquilibrium J K (staticPiX (m := m) x₀) (staticPiTheta Real.pi) := by
  rw [isEquilibrium_iff]
  refine ⟨velocityX_staticPi m J x₀ Real.pi, fun i => ?_⟩
  rw [velocityTheta_apply]
  have hsin : Real.sin (staticPiTheta (m := m) Real.pi i) = 0 := by
    by_cases hi : i.1 < m
    · simp [staticPiTheta_apply, hi]
    · have h2 : Real.pi + Real.pi = 2 * Real.pi := by ring
      simp [staticPiTheta_apply, hi, h2]
  simp only [hsin, zero_mul, Finset.sum_const_zero, mul_zero]

/-- At $m = 1$ ($N = 2$), $x_0 = 0$, and $\theta_0 = \pi / 4$, the phase velocity of the first
swarmalator equals $-K / 2$. -/
theorem velocityTheta_staticPi_pi_div_four (K : ℝ) :
    velocityTheta K (staticPiX (m := 1) 0) (staticPiTheta (Real.pi / 4)) ⟨0, by omega⟩ =
      -(K / 2) := by
  rw [velocityTheta_staticPi (m := 1) Nat.one_pos]
  have harg : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [harg, Real.sin_pi_div_two, mul_one]

/-- Counterexample showing that arbitrary $\theta^*$ in Section III.A (line 136) does not yield
an equilibrium when $K \ne 0$: taking $m = 1$, $x_0 = 0$, and $\theta_0 = \pi / 4$ gives a
nonzero phase velocity $-K / 2 \ne 0$. -/
theorem not_isEquilibrium_staticPi_pi_div_four {J K : ℝ} (hK : K ≠ 0) :
    ¬ IsEquilibrium J K (staticPiX (m := 1) 0) (staticPiTheta (Real.pi / 4)) := by
  intro hEq
  have h0 := (isEquilibrium_iff J K _ _).mp hEq |>.2 ⟨0, by omega⟩
  rw [velocityTheta_staticPi_pi_div_four] at h0
  exact hK (by linarith)

/-! ### Mean-Coupling Matrices, Jacobian, and Static $\pi$ Equilibrium Point -/

/-- Matrix $\mathbf{A}_0$ (Eq. (21)) with $1/N$ off-diagonal entries and
$-(N-1)/N$ diagonal entries. -/
noncomputable def matA0 (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / (N : ℝ)) • Matrix.of (fun _ _ => (1 : ℝ)) - 1

@[simp]
lemma matA0_apply (N : ℕ) (i j : Fin N) :
    matA0 N i j = 1 / (N : ℝ) - if i = j then 1 else 0 := by simp [matA0, Matrix.one_apply]

/-- Matrix $\mathbf{A}_1$ (Eq. (22)) with $1/N$ off-diagonal entries and
$(N+1)/N$ diagonal entries. -/
noncomputable def matA1 (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / (N : ℝ)) • Matrix.of (fun _ _ => (1 : ℝ)) + 1

@[simp]
lemma matA1_apply (N : ℕ) (i j : Fin N) :
    matA1 N i j = 1 / (N : ℝ) + if i = j then 1 else 0 := by simp [matA1, Matrix.one_apply]

/-- Diagonal block $(Z_\xi, N_\eta)$ (Eqs. (17)–(18)) of the static $\pi$
Jacobian with equilibrium angles $(c_1, c_2)$. -/
noncomputable def staticPiBlockDiag (N : ℕ) (J K c₁ c₂ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (J / 2 + K / 4) • matA0 N - (K / 4 * Real.cos (c₁ - c₂)) • matA1 N

@[simp]
lemma staticPiBlockDiag_apply (N : ℕ) (J K c₁ c₂ : ℝ) (i j : Fin N) :
    staticPiBlockDiag N J K c₁ c₂ i j =
      (J / 2 + K / 4) * matA0 N i j - (K / 4 * Real.cos (c₁ - c₂)) * matA1 N i j := by rfl

/-- Off-diagonal block $(Z_\eta, N_\xi)$ (Eqs. (19)–(20)) of the static $\pi$
Jacobian with equilibrium angles $(c_1, c_2)$. -/
noncomputable def staticPiBlockOff (N : ℕ) (J K c₁ c₂ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (J / 2 - K / 4) • matA0 N + (K / 4 * Real.cos (c₁ - c₂)) • matA1 N

@[simp]
lemma staticPiBlockOff_apply (N : ℕ) (J K c₁ c₂ : ℝ) (i j : Fin N) :
    staticPiBlockOff N J K c₁ c₂ i j =
      (J / 2 - K / 4) * matA0 N i j + (K / 4 * Real.cos (c₁ - c₂)) * matA1 N i j := by rfl

/-- Static $\pi$ Jacobian matrix $M_{s\pi}$ (lines 228–233). -/
noncomputable def staticPiJacobian (N : ℕ) (J K : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (staticPiBlockDiag N J K 0 0) (staticPiBlockOff N J K 0 0)
    (staticPiBlockOff N J K 0 0) (staticPiBlockDiag N J K 0 0)

lemma staticPiJacobian_eq_fromBlocks (N : ℕ) (J K : ℝ) :
    staticPiJacobian N J K =
      Matrix.fromBlocks (staticPiBlockDiag N J K 0 0) (staticPiBlockOff N J K 0 0)
        (staticPiBlockOff N J K 0 0) (staticPiBlockDiag N J K 0 0) := by rfl

lemma staticPiJacobian_def (N : ℕ) (J K : ℝ) :
    staticPiJacobian N J K =
      Matrix.fromBlocks ((J / 2 + K / 4) • matA0 N - (K / 4) • matA1 N)
        ((J / 2 - K / 4) • matA0 N + (K / 4) • matA1 N)
        ((J / 2 - K / 4) • matA0 N + (K / 4) • matA1 N)
        ((J / 2 + K / 4) • matA0 N - (K / 4) • matA1 N) := by
  simp [staticPiJacobian, staticPiBlockDiag, staticPiBlockOff]

/-- Balanced static $\pi$ equilibrium state in $(\xi, \eta)$ coordinates at $\theta_0 = 0$. -/
noncomputable def staticPiXiEta {m : ℕ} (x₀ : ℝ) : Fin (2 * m) ⊕ Fin (2 * m) → ℝ :=
  Sum.elim (sumCoord (staticPiX x₀) (staticPiTheta 0))
    (diffCoord (staticPiX x₀) (staticPiTheta 0))

@[simp]
lemma staticPiXiEta_inl {m : ℕ} (x₀ : ℝ) (i : Fin (2 * m)) :
    staticPiXiEta x₀ (Sum.inl i) = if i.1 < m then x₀ else x₀ + 2 * Real.pi := by
  by_cases hi : i.1 < m
  · simp [staticPiXiEta, staticPiX_apply, staticPiTheta_apply, hi]
  · simp only [staticPiXiEta, Sum.elim_inl, sumCoord_apply, staticPiX_apply, staticPiTheta_apply,
      hi, ↓reduceIte]; ring

@[simp]
lemma staticPiXiEta_inr {m : ℕ} (x₀ : ℝ) (i : Fin (2 * m)) :
    staticPiXiEta x₀ (Sum.inr i) = x₀ := by
  by_cases hi : i.1 < m <;> simp [staticPiXiEta, staticPiX_apply, staticPiTheta_apply, hi]

/-! ### Exact Partial and Fréchet Derivative Link -/

private lemma hasDerivAt_update_coord {N : ℕ} (v : Fin N → ℝ) (k j : Fin N) :
    HasDerivAt (fun t : ℝ => Function.update v k (v k + t) j)
      (if j = k then (1 : ℝ) else 0) 0 := by
  by_cases hjk : j = k
  · subst hjk; simpa [Function.update_self] using (hasDerivAt_id (0 : ℝ)).const_add (v j)
  · simpa [Function.update_of_ne hjk, hjk] using hasDerivAt_const (0 : ℝ) (v j)

private lemma hasDerivAt_sum_sin_mid_left {N : ℕ} (ξ η : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt (fun t : ℝ => ∑ j : Fin N,
        (Real.sin ((Function.update ξ k (ξ k + t) j + η j) / 2 - η i) -
         Real.sin ((Function.update ξ k (ξ k + t) j + η j) / 2 -
           Function.update ξ k (ξ k + t) i)))
      ((1 / 2) * Real.cos ((ξ k + η k) / 2 - η i) -
        (1 / 2) * Real.cos ((ξ k + η k) / 2 - ξ i) +
        if i = k then ∑ j : Fin N, Real.cos ((ξ j + η j) / 2 - ξ i) else 0) 0 := by
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    (((((hasDerivAt_update_coord ξ k j).add_const (η j)).div_const 2).sub_const (η i)).sin).fun_sub
      (((((hasDerivAt_update_coord ξ k j).add_const (η j)).div_const 2).fun_sub
        (hasDerivAt_update_coord ξ k i)).sin)
  simp only [add_zero, Function.update_eq_self] at hsum
  convert hsum using 1
  simp only [ite_div, zero_div, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> simp <;> ring

private lemma hasDerivAt_sum_sin_mid_right {N : ℕ} (ξ η : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt (fun t : ℝ => ∑ j : Fin N,
        (Real.sin ((ξ j + Function.update η k (η k + t) j) / 2 -
            Function.update η k (η k + t) i) -
         Real.sin ((ξ j + Function.update η k (η k + t) j) / 2 - ξ i)))
      ((1 / 2) * Real.cos ((ξ k + η k) / 2 - η i) -
        (1 / 2) * Real.cos ((ξ k + η k) / 2 - ξ i) -
        if i = k then ∑ j : Fin N, Real.cos ((ξ j + η j) / 2 - η i) else 0) 0 := by
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    ((((((hasDerivAt_const (0 : ℝ) (ξ j)).fun_add (hasDerivAt_update_coord η k j)).div_const
      2).fun_sub (hasDerivAt_update_coord η k i)).sin).fun_sub
      (((((hasDerivAt_const (0 : ℝ) (ξ j)).fun_add (hasDerivAt_update_coord η k j)).div_const
        2).sub_const (ξ i)).sin))
  simp only [add_zero, zero_add, Function.update_eq_self] at hsum
  convert hsum using 1
  simp only [ite_div, zero_div, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> simp <;> ring

private lemma hasDerivAt_sum_sin_self_update {N : ℕ} (u : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt (fun t : ℝ => ∑ j : Fin N,
        Real.sin (Function.update u k (u k + t) j - Function.update u k (u k + t) i))
      (Real.cos (u k - u i) - if i = k then ∑ j : Fin N, Real.cos (u j - u i) else 0) 0 := by
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    ((hasDerivAt_update_coord u k j).fun_sub (hasDerivAt_update_coord u k i)).sin
  simp only [add_zero, Function.update_eq_self] at hsum
  convert hsum using 1
  simp only [mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> simp

private lemma hasDerivAt_sum_sin_cross_left {N : ℕ} (u v : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt (fun t : ℝ => ∑ j : Fin N,
        (Real.sin (Function.update u k (u k + t) j - v i) -
         Real.sin (v j - Function.update u k (u k + t) i)))
      (Real.cos (u k - v i) + if i = k then ∑ j : Fin N, Real.cos (v j - u i) else 0) 0 := by
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    (((hasDerivAt_update_coord u k j).sub_const (v i)).sin).fun_sub
      (((hasDerivAt_const (0 : ℝ) (v j)).fun_sub (hasDerivAt_update_coord u k i)).sin)
  simp only [add_zero, zero_sub, Function.update_eq_self] at hsum
  convert hsum using 1
  simp only [mul_ite, mul_one, mul_zero, mul_neg, sub_neg_eq_add,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> simp

private lemma hasDerivAt_sum_sin_cross_right {N : ℕ} (u v : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt (fun t : ℝ => ∑ j : Fin N,
        (Real.sin (u j - Function.update v k (v k + t) i) -
         Real.sin (Function.update v k (v k + t) j - u i)))
      (-(Real.cos (v k - u i) + if i = k then ∑ j : Fin N, Real.cos (u j - v i) else 0)) 0 := by
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    (((hasDerivAt_const (0 : ℝ) (u j)).fun_sub (hasDerivAt_update_coord v k i)).sin).fun_sub
      (((hasDerivAt_update_coord v k j).sub_const (u i)).sin)
  simp only [add_zero, zero_sub, Function.update_eq_self] at hsum
  convert hsum using 1
  simp only [mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> simp [Finset.sum_neg_distrib]; ring

private lemma hasDerivAt_velocityXi_inl {N : ℕ} (J K : ℝ) (ξ η : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt (fun t : ℝ => velocityXi J K (Function.update ξ k (ξ k + t)) η i)
      (-(K / (2 * N)) * ((1 / 2) * Real.cos ((ξ k + η k) / 2 - η i) -
          (1 / 2) * Real.cos ((ξ k + η k) / 2 - ξ i) +
          if i = k then ∑ j : Fin N, Real.cos ((ξ j + η j) / 2 - ξ i) else 0) +
        (1 / N) * (J / 2 + K / 4) *
          (Real.cos (ξ k - ξ i) - if i = k then ∑ j : Fin N, Real.cos (ξ j - ξ i) else 0) -
        (K / (4 * N)) *
          (Real.cos (ξ k - η i) + if i = k then ∑ j : Fin N, Real.cos (η j - ξ i) else 0)) 0 := by
  have h1 := (hasDerivAt_sum_sin_mid_left ξ η i k).const_mul (-(K / (2 * N)))
  have h2 := (hasDerivAt_sum_sin_self_update ξ i k).const_mul ((1 / N) * (J / 2 + K / 4))
  have h3 := hasDerivAt_const (0 : ℝ)
    ((1 / N) * (J / 2 - K / 4) * ∑ j : Fin N, Real.sin (η j - η i))
  have h4 := (hasDerivAt_sum_sin_cross_left ξ η i k).const_mul (K / (4 * N))
  simpa only [velocityXi_apply, add_zero] using ((h1.fun_add h2).fun_add h3).fun_sub h4

private lemma hasDerivAt_velocityXi_inr {N : ℕ} (J K : ℝ) (ξ η : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt (fun t : ℝ => velocityXi J K ξ (Function.update η k (η k + t)) i)
      (-(K / (2 * N)) * ((1 / 2) * Real.cos ((ξ k + η k) / 2 - η i) -
          (1 / 2) * Real.cos ((ξ k + η k) / 2 - ξ i) -
          if i = k then ∑ j : Fin N, Real.cos ((ξ j + η j) / 2 - η i) else 0) +
        (1 / N) * (J / 2 - K / 4) *
          (Real.cos (η k - η i) - if i = k then ∑ j : Fin N, Real.cos (η j - η i) else 0) +
        (K / (4 * N)) *
          (Real.cos (η k - ξ i) + if i = k then ∑ j : Fin N, Real.cos (ξ j - η i) else 0)) 0 := by
  have h1 := (hasDerivAt_sum_sin_mid_right ξ η i k).const_mul (-(K / (2 * N)))
  have h2 := hasDerivAt_const (0 : ℝ)
    ((1 / N) * (J / 2 + K / 4) * ∑ j : Fin N, Real.sin (ξ j - ξ i))
  have h3 := (hasDerivAt_sum_sin_self_update η i k).const_mul ((1 / N) * (J / 2 - K / 4))
  have h4 := (hasDerivAt_sum_sin_cross_right ξ η i k).const_mul (K / (4 * N))
  simpa only [velocityXi_apply, add_zero, mul_neg, sub_neg_eq_add] using
    ((h1.fun_add h2).fun_add h3).fun_sub h4

private lemma hasDerivAt_velocityEta_inl {N : ℕ} (J K : ℝ) (ξ η : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt (fun t : ℝ => velocityEta J K (Function.update ξ k (ξ k + t)) η i)
      ((K / (2 * N)) * ((1 / 2) * Real.cos ((ξ k + η k) / 2 - η i) -
          (1 / 2) * Real.cos ((ξ k + η k) / 2 - ξ i) +
          if i = k then ∑ j : Fin N, Real.cos ((ξ j + η j) / 2 - ξ i) else 0) +
        (1 / N) * (J / 2 - K / 4) *
          (Real.cos (ξ k - ξ i) - if i = k then ∑ j : Fin N, Real.cos (ξ j - ξ i) else 0) +
        (K / (4 * N)) *
          (Real.cos (ξ k - η i) + if i = k then ∑ j : Fin N, Real.cos (η j - ξ i) else 0)) 0 := by
  have h1 := (hasDerivAt_sum_sin_mid_left ξ η i k).const_mul (K / (2 * N))
  have h2 := hasDerivAt_const (0 : ℝ)
    ((1 / N) * (J / 2 + K / 4) * ∑ j : Fin N, Real.sin (η j - η i))
  have h3 := (hasDerivAt_sum_sin_self_update ξ i k).const_mul ((1 / N) * (J / 2 - K / 4))
  have h4 := (hasDerivAt_sum_sin_cross_left ξ η i k).const_mul (K / (4 * N))
  simpa only [velocityEta_apply, add_zero] using ((h1.fun_add h2).fun_add h3).fun_add h4

private lemma hasDerivAt_velocityEta_inr {N : ℕ} (J K : ℝ) (ξ η : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt (fun t : ℝ => velocityEta J K ξ (Function.update η k (η k + t)) i)
      ((K / (2 * N)) * ((1 / 2) * Real.cos ((ξ k + η k) / 2 - η i) -
          (1 / 2) * Real.cos ((ξ k + η k) / 2 - ξ i) -
          if i = k then ∑ j : Fin N, Real.cos ((ξ j + η j) / 2 - η i) else 0) +
        (1 / N) * (J / 2 + K / 4) *
          (Real.cos (η k - η i) - if i = k then ∑ j : Fin N, Real.cos (η j - η i) else 0) -
        (K / (4 * N)) *
          (Real.cos (η k - ξ i) + if i = k then ∑ j : Fin N, Real.cos (ξ j - η i) else 0)) 0 := by
  have h1 := (hasDerivAt_sum_sin_mid_right ξ η i k).const_mul (K / (2 * N))
  have h2 := (hasDerivAt_sum_sin_self_update η i k).const_mul ((1 / N) * (J / 2 + K / 4))
  have h3 := hasDerivAt_const (0 : ℝ)
    ((1 / N) * (J / 2 - K / 4) * ∑ j : Fin N, Real.sin (ξ j - ξ i))
  have h4 := (hasDerivAt_sum_sin_cross_right ξ η i k).const_mul (K / (4 * N))
  simpa only [velocityEta_apply, add_zero, mul_neg, ← sub_eq_add_neg] using
    ((h1.fun_add h2).fun_add h3).fun_add h4

private lemma staticPiXiEta_cos_sub {m : ℕ} (x₀ : ℝ) (a b : Fin (2 * m) ⊕ Fin (2 * m)) :
    Real.cos (staticPiXiEta x₀ a - staticPiXiEta x₀ b) = 1 := by
  rcases a with i | i <;> rcases b with j | j
  · by_cases hi : i.1 < m <;> by_cases hj : j.1 < m <;>
      simp [staticPiXiEta_inl, hi, hj, Real.cos_neg]
  · by_cases hi : i.1 < m <;> simp [staticPiXiEta_inl, staticPiXiEta_inr, hi]
  · by_cases hj : j.1 < m <;> simp [staticPiXiEta_inl, staticPiXiEta_inr, hj, Real.cos_neg]
  · simp [staticPiXiEta_inr]

private lemma staticPiXiEta_mid_eq {m : ℕ} (x₀ : ℝ) (j : Fin (2 * m)) :
    (staticPiXiEta x₀ (Sum.inl j) + staticPiXiEta x₀ (Sum.inr j)) / 2 = staticPiX x₀ j := by
  by_cases hj : j.1 < m
  · simp [staticPiXiEta_inl, staticPiXiEta_inr, staticPiX_apply, hj]
  · simp [staticPiXiEta_inl, staticPiXiEta_inr, staticPiX_apply, hj]; ring

private lemma staticPiXiEta_cos_mid_eq {m : ℕ} (x₀ : ℝ) (k i : Fin (2 * m)) :
    Real.cos ((staticPiXiEta x₀ (Sum.inl k) + staticPiXiEta x₀ (Sum.inr k)) / 2 -
        staticPiXiEta x₀ (Sum.inr i)) =
      Real.cos ((staticPiXiEta x₀ (Sum.inl k) + staticPiXiEta x₀ (Sum.inr k)) / 2 -
        staticPiXiEta x₀ (Sum.inl i)) := by
  by_cases hi : i.1 < m
  · simp [staticPiXiEta_inl, staticPiXiEta_inr, hi]
  · set c := (staticPiXiEta x₀ (Sum.inl k) + staticPiXiEta x₀ (Sum.inr k)) / 2
    simp only [staticPiXiEta_inl, staticPiXiEta_inr, hi, ↓reduceIte]
    have hsub : c - (x₀ + 2 * Real.pi) = (c - x₀) - 2 * Real.pi := by ring
    rw [hsub, Real.cos_sub_two_pi]

private lemma staticPiXiEta_sum_cos_mid {m : ℕ} (x₀ : ℝ) (b : Fin (2 * m) ⊕ Fin (2 * m)) :
    ∑ j : Fin (2 * m),
      Real.cos ((staticPiXiEta x₀ (Sum.inl j) + staticPiXiEta x₀ (Sum.inr j)) / 2 -
        staticPiXiEta x₀ b) = 0 := by
  have hterm : ∀ j : Fin (2 * m),
      Real.cos ((staticPiXiEta x₀ (Sum.inl j) + staticPiXiEta x₀ (Sum.inr j)) / 2 -
          staticPiXiEta x₀ b) =
        if j.1 < m then 1 else -1 := by
    intro j
    rw [staticPiXiEta_mid_eq]
    rcases b with i | i
    · by_cases hj : j.1 < m <;> by_cases hi : i.1 < m <;>
        simp [staticPiX_apply, staticPiXiEta_inl, hj, hi, Real.cos_neg]
    · by_cases hj : j.1 < m <;> simp [staticPiX_apply, staticPiXiEta_inr, hj]
  simp_rw [hterm]
  rw [sum_fin_two_mul]
  have h1 : ∑ j : Fin m, (if (finLeft m j).1 < m then (1 : ℝ) else -1) = m := by simp [finLeft]
  have h2 : ∑ j : Fin m, (if (finRight m j).1 < m then (1 : ℝ) else -1) = -m := by
    simp [finRight_not_lt]
  rw [h1, h2, add_neg_cancel]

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

/-- Exact partial derivatives at the balanced static $\pi$ equilibrium `staticPiXiEta x₀`
agree with `staticPiJacobian (2 * m) J K`. -/
theorem hasDerivAt_swarmalatorVecXiEta_staticPi {m : ℕ} (hm : 0 < m) (J K x₀ : ℝ)
    (p q : Fin (2 * m) ⊕ Fin (2 * m)) :
    HasDerivAt
      (fun t : ℝ =>
        swarmalatorVecXiEta J K
          (Function.update (staticPiXiEta x₀) q (staticPiXiEta x₀ q + t)) p)
      (staticPiJacobian (2 * m) J K p q) 0 := by
  have hm0 : ((2 * m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
  rcases p with i | i <;> rcases q with k | k
  · simp only [swarmalatorVecXiEta_apply_inl, update_sum_inl, update_sum_inl_inr]
    convert hasDerivAt_velocityXi_inl J K
      (staticPiXiEta x₀ ∘ Sum.inl) (staticPiXiEta x₀ ∘ Sum.inr) i k using 1
    simp only [Function.comp_apply, staticPiXiEta_cos_mid_eq, sub_self, staticPiXiEta_sum_cos_mid,
      staticPiXiEta_cos_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, staticPiJacobian, Matrix.fromBlocks_apply₁₁, staticPiBlockDiag_apply,
      Real.cos_zero, matA0_apply, matA1_apply]
    split_ifs <;> · field_simp; ring
  · simp only [swarmalatorVecXiEta_apply_inl, update_sum_inr_inl, update_sum_inr]
    convert hasDerivAt_velocityXi_inr J K
      (staticPiXiEta x₀ ∘ Sum.inl) (staticPiXiEta x₀ ∘ Sum.inr) i k using 1
    simp only [Function.comp_apply, staticPiXiEta_cos_mid_eq, sub_self, staticPiXiEta_sum_cos_mid,
      staticPiXiEta_cos_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, staticPiJacobian, Matrix.fromBlocks_apply₁₂, staticPiBlockOff_apply,
      Real.cos_zero, matA0_apply, matA1_apply]
    split_ifs <;> · field_simp; ring
  · simp only [swarmalatorVecXiEta_apply_inr, update_sum_inl, update_sum_inl_inr]
    convert hasDerivAt_velocityEta_inl J K
      (staticPiXiEta x₀ ∘ Sum.inl) (staticPiXiEta x₀ ∘ Sum.inr) i k using 1
    simp only [Function.comp_apply, staticPiXiEta_cos_mid_eq, sub_self, staticPiXiEta_sum_cos_mid,
      staticPiXiEta_cos_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, staticPiJacobian, Matrix.fromBlocks_apply₂₁, staticPiBlockOff_apply,
      Real.cos_zero, matA0_apply, matA1_apply]
    split_ifs <;> · field_simp; ring
  · simp only [swarmalatorVecXiEta_apply_inr, update_sum_inr_inl, update_sum_inr]
    convert hasDerivAt_velocityEta_inr J K
      (staticPiXiEta x₀ ∘ Sum.inl) (staticPiXiEta x₀ ∘ Sum.inr) i k using 1
    simp only [Function.comp_apply, staticPiXiEta_cos_mid_eq, sub_self, staticPiXiEta_sum_cos_mid,
      staticPiXiEta_cos_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, staticPiJacobian, Matrix.fromBlocks_apply₂₂, staticPiBlockDiag_apply,
      Real.cos_zero, matA0_apply, matA1_apply]
    split_ifs <;> · field_simp; ring

/-- Coordinate partial derivatives of `swarmalatorVecXiEta J K` at the balanced static $\pi$
equilibrium `staticPiXiEta x₀` equal `staticPiJacobian (2 * m) J K`. -/
theorem deriv_swarmalatorVecXiEta_staticPi {m : ℕ} (hm : 0 < m) (J K x₀ : ℝ)
    (p q : Fin (2 * m) ⊕ Fin (2 * m)) :
    deriv (fun t : ℝ =>
        swarmalatorVecXiEta J K
          (Function.update (staticPiXiEta x₀) q (staticPiXiEta x₀ q + t)) p) 0 =
      staticPiJacobian (2 * m) J K p q :=
  (hasDerivAt_swarmalatorVecXiEta_staticPi hm J K x₀ p q).deriv

/-- Exact Fréchet derivative link: at the balanced static $\pi$ equilibrium `staticPiXiEta x₀`,
`fderiv ℝ (swarmalatorVecXiEta J K) (staticPiXiEta x₀)` acts as multiplication by
`staticPiJacobian (2 * m) J K`. -/
theorem fderiv_swarmalatorVecXiEta_staticPi {m : ℕ} (hm : 0 < m) (J K x₀ : ℝ)
    (v : Fin (2 * m) ⊕ Fin (2 * m) → ℝ) (p : Fin (2 * m) ⊕ Fin (2 * m)) :
    fderiv ℝ (swarmalatorVecXiEta J K) (staticPiXiEta x₀) v p =
      (staticPiJacobian (2 * m) J K *ᵥ v) p := by
  have hsingle : ∀ q : Fin (2 * m) ⊕ Fin (2 * m),
      fderiv ℝ (swarmalatorVecXiEta J K) (staticPiXiEta x₀) (Pi.single q 1) p =
        staticPiJacobian (2 * m) J K p q := by
    intro q
    have hupd : (fun t : ℝ => Function.update (staticPiXiEta x₀) q (staticPiXiEta x₀ q + t)) =
        fun t : ℝ => staticPiXiEta x₀ + t • Pi.single q (1 : ℝ) := by
      ext t r
      by_cases hr : r = q
      · subst hr; simp [Function.update_self]
      · simp [hr]
    have hline : HasDerivAt
        (fun t : ℝ => Function.update (staticPiXiEta x₀) q (staticPiXiEta x₀ q + t))
        (Pi.single q (1 : ℝ)) 0 := by
      rw [hupd]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single q (1 : ℝ))).const_add
        (staticPiXiEta x₀)
    have h0 : Function.update (staticPiXiEta (m := m) x₀) q
        (staticPiXiEta (m := m) x₀ q + 0) = staticPiXiEta (m := m) x₀ := by
      simp
    have hbase := (differentiableAt_swarmalatorVecXiEta J K (staticPiXiEta (m := m) x₀)).hasFDerivAt
    rw [← h0] at hbase
    have hcomp := hbase.comp_hasDerivAt 0 hline
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) p).hasFDerivAt.comp_hasDerivAt
        0 hcomp
    have h1 : deriv (fun t : ℝ =>
        swarmalatorVecXiEta J K
          (Function.update (staticPiXiEta (m := m) x₀) q
            (staticPiXiEta (m := m) x₀ q + t)) p) 0 =
        fderiv ℝ (swarmalatorVecXiEta J K) (staticPiXiEta (m := m) x₀) (Pi.single q 1) p := by
      have hd := hproj.deriv
      rw [h0] at hd
      exact hd
    rw [← h1, deriv_swarmalatorVecXiEta_staticPi hm]
  have hv : v = ∑ q : Fin (2 * m) ⊕ Fin (2 * m), v q • Pi.single q (1 : ℝ) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsingle,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun q _ => mul_comm _ _

/-- At the uniform configuration $(\xi_i, \eta_i) = (\pi, \pi)$ (corresponding to $c_1 = c_2 = 0$
in line 188), one has $r_x = 1$ rather than $0$, so the partial derivatives of
`swarmalatorVecXiEta J K` differ from `staticPiJacobian N J K` by a diagonal shift
$\mp \frac{K}{2} I$ in each block. -/
theorem deriv_swarmalatorVecXiEta_sync {N : ℕ} (hN : 0 < N) (J K : ℝ)
    (p q : Fin N ⊕ Fin N) :
    deriv (fun t : ℝ =>
        swarmalatorVecXiEta J K
          (Function.update (fun _ => Real.pi) q (Real.pi + t)) p) 0 =
      staticPiJacobian N J K p q +
        (Matrix.fromBlocks (-(K / 2) • (1 : Matrix (Fin N) (Fin N) ℝ))
          ((K / 2) • (1 : Matrix (Fin N) (Fin N) ℝ))
          ((K / 2) • (1 : Matrix (Fin N) (Fin N) ℝ))
          (-(K / 2) • (1 : Matrix (Fin N) (Fin N) ℝ))) p q := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rcases p with i | i <;> rcases q with k | k
  · simp only [swarmalatorVecXiEta_apply_inl, update_sum_inl, update_sum_inl_inr]
    convert (hasDerivAt_velocityXi_inl J K (fun _ => Real.pi) (fun _ => Real.pi) i k).deriv
      using 1
    · rfl
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        staticPiJacobian, Matrix.fromBlocks_apply₁₁, staticPiBlockDiag_apply, matA0_apply,
        matA1_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hcos : Real.cos ((Real.pi + Real.pi) / 2 - Real.pi) = 1 := by
        have h0 : (Real.pi + Real.pi) / 2 - Real.pi = 0 := by ring
        rw [h0, Real.cos_zero]
      rw [hcos]
      simp only [sub_self, Real.cos_zero]
      split_ifs <;> · field_simp; ring
  · simp only [swarmalatorVecXiEta_apply_inl, update_sum_inr_inl, update_sum_inr]
    convert (hasDerivAt_velocityXi_inr J K (fun _ => Real.pi) (fun _ => Real.pi) i k).deriv
      using 1
    · rfl
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        staticPiJacobian, Matrix.fromBlocks_apply₁₂, staticPiBlockOff_apply, matA0_apply,
        matA1_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hcos : Real.cos ((Real.pi + Real.pi) / 2 - Real.pi) = 1 := by
        have h0 : (Real.pi + Real.pi) / 2 - Real.pi = 0 := by ring
        rw [h0, Real.cos_zero]
      rw [hcos]
      simp only [sub_self, Real.cos_zero]
      split_ifs <;> · field_simp; ring
  · simp only [swarmalatorVecXiEta_apply_inr, update_sum_inl, update_sum_inl_inr]
    convert (hasDerivAt_velocityEta_inl J K (fun _ => Real.pi) (fun _ => Real.pi) i k).deriv
      using 1
    · rfl
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        staticPiJacobian, Matrix.fromBlocks_apply₂₁, staticPiBlockOff_apply, matA0_apply,
        matA1_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hcos : Real.cos ((Real.pi + Real.pi) / 2 - Real.pi) = 1 := by
        have h0 : (Real.pi + Real.pi) / 2 - Real.pi = 0 := by ring
        rw [h0, Real.cos_zero]
      rw [hcos]
      simp only [sub_self, Real.cos_zero]
      split_ifs <;> · field_simp; ring
  · simp only [swarmalatorVecXiEta_apply_inr, update_sum_inr_inl, update_sum_inr]
    convert (hasDerivAt_velocityEta_inr J K (fun _ => Real.pi) (fun _ => Real.pi) i k).deriv
      using 1
    · rfl
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        staticPiJacobian, Matrix.fromBlocks_apply₂₂, staticPiBlockDiag_apply, matA0_apply,
        matA1_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hcos : Real.cos ((Real.pi + Real.pi) / 2 - Real.pi) = 1 := by
        have h0 : (Real.pi + Real.pi) / 2 - Real.pi = 0 := by ring
        rw [h0, Real.cos_zero]
      rw [hcos]
      simp only [sub_self, Real.cos_zero]
      split_ifs <;> · field_simp; ring

end Papers.arxiv_2504_14912
