/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaihui Gan, Renjin Jiang, Fanghua Lin,
   "Improved Berezin-Li-Yau inequality and Kröger inequality and consequences", arXiv:2507.20330
   (v2), https://arxiv.org/abs/2507.20330. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SobolevSymmetrization.PolyaSzego
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Basic
public import PaperLib.Analysis.Spectral.NeumannSpectrum.Asymptotics

/-!
# Core Definitions for Improved Berezin–Li–Yau and Kröger Inequalities

Foundational definitions for the formalization of Zaihui Gan, Renjin Jiang, and Fanghua Lin,
*Improved Berezin-Li-Yau inequality and Kröger inequality and consequences* (`arXiv:2507.20330`).

## Main declarations

* `Papers.«arxiv-2507.20330».unitBallVolume`: Euclidean volume `\omega(n)` of the unit ball in
  `\mathbb{R}^n` and its Gamma-function formula.
* `Papers.«arxiv-2507.20330».momentOfInertia`: moment of inertia `I(\Omega)` of an open domain.
* `Papers.«arxiv-2507.20330».inertiaRatioJ1`: geometric ratio `J_1(\Omega) = |\Omega|^{1/2} /
  (2 I(\Omega)^{1/2})`.
* `Papers.«arxiv-2507.20330».dirichletImprovementConst`: dimension-dependent constant `C_1(n)`
  in Eq. (1.14).
* `Papers.«arxiv-2507.20330».repairedDirichletImprovementConst`: repaired constant
  `C_1^{\mathrm{rep}}(n)` with prefactor `n(n+2)/96` for `n \ge 3`.
* `Papers.«arxiv-2507.20330».dirichletRieszMean`: first-order Riesz mean
  `\sum_{k : \lambda_k < \lambda} (\lambda - \lambda_k)` of variational Dirichlet eigenvalues.
* `Papers.«arxiv-2507.20330».unitaryFourier`: unitary Euclidean Fourier transform
  `(2\pi)^{-n/2} \int_{\mathbb{R}^n} e^{-i \langle x, \xi \rangle} f(x)\,dx`.
* `Papers.«arxiv-2507.20330».radialRearrangementProfile`: radial profile `\psi(r)` of the
  Schwarz decreasing rearrangement of a nonnegative real function on `\mathbb{R}^n`.

## Source correspondence

Corresponds to `BLYK_2025_.tex`:
* Eq. (1.4): `momentOfInertia`.
* Eq. (1.11): `inertiaRatioJ1`.
* Eq. (1.14): `dirichletImprovementConst`, `repairedDirichletImprovementConst`.
* Section 1 & Section 2: `unitBallVolume`, `dirichletRieszMean`, `unitaryFourier`,
  `radialRearrangementProfile`.

See `README.md#formalization-notes` for Eq. (1.14), where the factor `5n(n+2)/96` for `n \ge 3`
stems from an integration error (`5/48` vs `1/48`) and is replaced by `n(n+2)/96` in
`repairedDirichletImprovementConst`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_20330

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Unit Ball Volume and Moment of Inertia -/

/-- The Lebesgue volume `\omega(n)` of the Euclidean unit ball in `\mathbb{R}^n`. -/
@[expose, nolint defsWithUnderscore]
def unitBallVolume (n : ℕ) : ℝ :=
  volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)

theorem unitBallVolume_def (n : ℕ) :
    unitBallVolume n = volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := rfl

/-- Explicit Gamma-function expression `\omega(n) = \pi^{n/2} / \Gamma(1 + n/2)`. -/
theorem unitBallVolume_eq_pi_rpow_div_gamma (n : ℕ) :
    unitBallVolume n = Real.pi ^ ((n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ) / 2) := by
  rw [unitBallVolume_def, TauCeti.PDE.volume_real_unitBall_eq_semiclassicalConst,
    TauCeti.PDE.semiclassicalConst_def, zero_add, Real.Gamma_one, one_div]
  have h4pi : (4 * Real.pi : ℝ) = (2 : ℝ) ^ 2 * Real.pi := by norm_num
  rw [h4pi, Real.mul_rpow (by positivity) Real.pi_pos.le]
  have hpow : ((2 : ℝ) ^ 2) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ (n : ℝ) := by
    rw [← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by positivity)]
    ring_nf
  have hG : Real.Gamma (1 + (n : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2 : (2 : ℝ) ^ (n : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hpi : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpi2 : Real.pi ^ n = (Real.pi ^ ((n : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast Real.pi n, ← Real.rpow_natCast (Real.pi ^ ((n : ℝ) / 2)) 2,
      ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  rw [hpow, mul_pow, hpi2, ← Real.rpow_natCast (2 : ℝ) n]
  field_simp

/-- Positivity of the unit ball volume `\omega(n) > 0` for every dimension `n`. -/
theorem unitBallVolume_pos (n : ℕ) : 0 < unitBallVolume n := by
  rw [unitBallVolume_eq_pi_rpow_div_gamma]
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

/-- In dimension `n = 2`, `\omega(2) = \pi`. -/
theorem unitBallVolume_two : unitBallVolume 2 = Real.pi := by
  rw [unitBallVolume_eq_pi_rpow_div_gamma]
  have h1 : (1 + ((2 : ℕ) : ℝ) / 2) = (1 : ℝ) + 1 := by norm_num
  have h2 : (((2 : ℕ) : ℝ) / 2) = 1 := by norm_num
  rw [h1, h2, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  norm_num

/-- The moment of inertia `I(\Omega) = \inf_{a \in \mathbb{R}^n} \int_\Omega \|x - a\|^2\,dx`
of an open set `\Omega \subseteq \mathbb{R}^n`. -/
@[expose, nolint defsWithUnderscore]
def momentOfInertia {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {v : ℝ | ∃ a : EuclideanSpace ℝ (Fin n),
    v = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2}

theorem momentOfInertia_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    momentOfInertia Ω = sInf {v : ℝ | ∃ a : EuclideanSpace ℝ (Fin n),
      v = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2} := rfl

/-- Nonnegativity of `I(\Omega)`. -/
theorem momentOfInertia_nonneg {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    0 ≤ momentOfInertia Ω :=
  Real.sInf_nonneg fun _ ⟨_, ha⟩ ↦ ha ▸ integral_nonneg fun _ ↦ sq_nonneg _

/-- Upper bound `I(\Omega) \le \int_\Omega \|x - a\|^2\,dx` for any center `a \in \mathbb{R}^n`. -/
theorem momentOfInertia_le_setIntegral {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) :
    momentOfInertia Ω ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖x - a‖ ^ 2 :=
  csInf_le ⟨0, fun _ ⟨_, hb⟩ ↦ hb ▸ integral_nonneg fun _ ↦ sq_nonneg _⟩ ⟨a, rfl⟩

/-- The geometric ratio `J_1(\Omega) = |\Omega|^{1/2} / (2 I(\Omega)^{1/2})`. -/
@[expose, nolint defsWithUnderscore]
def inertiaRatioJ1 {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) : ℝ :=
  Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) /
    (2 * Real.sqrt (momentOfInertia Ω))

theorem inertiaRatioJ1_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    inertiaRatioJ1 Ω = Real.sqrt (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) /
      (2 * Real.sqrt (momentOfInertia Ω)) := rfl

/-- Nonnegativity of `J_1(\Omega)`. -/
theorem inertiaRatioJ1_nonneg {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    0 ≤ inertiaRatioJ1 Ω :=
  div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- Square identity `J_1(\Omega)^2 = |\Omega| / (4 I(\Omega))` when `0 < I(\Omega)`. -/
theorem inertiaRatioJ1_sq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hI : 0 < momentOfInertia Ω) :
    inertiaRatioJ1 Ω ^ 2 =
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) / (4 * momentOfInertia Ω) := by
  rw [inertiaRatioJ1_def, div_pow, mul_pow, Real.sq_sqrt measureReal_nonneg,
    Real.sq_sqrt hI.le]
  norm_num

/-! ### Dimension-Dependent Improvement Constant `C_1(n)` -/

/-- The dimension-dependent constant `C_1(n)` in the improved Berezin–Li–Yau inequality. -/
@[expose, nolint defsWithUnderscore]
def dirichletImprovementConst (n : ℕ) : ℝ :=
  if n = 2 then 157 / 480
  else
    let q : ℝ := Real.sqrt ((n : ℝ) + 2) /
      (8 * Real.sqrt (n : ℝ) * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)))
    (5 * (n : ℝ) * ((n : ℝ) + 2) / 96) * (1 - q) ^ (n - 1) * (2 - q)

theorem dirichletImprovementConst_def (n : ℕ) :
    dirichletImprovementConst n =
      if n = 2 then 157 / 480
      else
        let q : ℝ := Real.sqrt ((n : ℝ) + 2) /
          (8 * Real.sqrt (n : ℝ) * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)))
        (5 * (n : ℝ) * ((n : ℝ) + 2) / 96) * (1 - q) ^ (n - 1) * (2 - q) := rfl

@[simp]
theorem dirichletImprovementConst_two : dirichletImprovementConst 2 = 157 / 480 := by
  simp [dirichletImprovementConst]

theorem dirichletImprovementConst_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    dirichletImprovementConst n =
      let q : ℝ := Real.sqrt ((n : ℝ) + 2) /
        (8 * Real.sqrt (n : ℝ) * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)))
      (5 * (n : ℝ) * ((n : ℝ) + 2) / 96) * (1 - q) ^ (n - 1) * (2 - q) := by
  have hne : n ≠ 2 := by omega
  simp [dirichletImprovementConst, hne]

/-- Repaired dimension-dependent constant `C_1^{\mathrm{rep}}(n)` in the improved
Berezin–Li–Yau inequality (`n(n+2)/96` prefactor for `n \ge 3`, correcting `5n(n+2)/96`
caused by `5/48` vs `1/48` in `BLYK_2025_.tex`). -/
@[expose, nolint defsWithUnderscore]
def repairedDirichletImprovementConst (n : ℕ) : ℝ :=
  if n = 2 then 157 / 480
  else
    let q : ℝ := Real.sqrt ((n : ℝ) + 2) /
      (8 * Real.sqrt (n : ℝ) * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)))
    ((n : ℝ) * ((n : ℝ) + 2) / 96) * (1 - q) ^ (n - 1) * (2 - q)

theorem repairedDirichletImprovementConst_def (n : ℕ) :
    repairedDirichletImprovementConst n =
      if n = 2 then 157 / 480
      else
        let q : ℝ := Real.sqrt ((n : ℝ) + 2) /
          (8 * Real.sqrt (n : ℝ) * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)))
        ((n : ℝ) * ((n : ℝ) + 2) / 96) * (1 - q) ^ (n - 1) * (2 - q) := rfl

@[simp]
theorem repairedDirichletImprovementConst_two :
    repairedDirichletImprovementConst 2 = 157 / 480 := by
  simp [repairedDirichletImprovementConst]

theorem repairedDirichletImprovementConst_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    repairedDirichletImprovementConst n =
      let q : ℝ := Real.sqrt ((n : ℝ) + 2) /
        (8 * Real.sqrt (n : ℝ) * Real.Gamma (1 + (n : ℝ) / 2) ^ ((2 : ℝ) / (n : ℝ)))
      ((n : ℝ) * ((n : ℝ) + 2) / 96) * (1 - q) ^ (n - 1) * (2 - q) := by
  have hne : n ≠ 2 := by omega
  simp [repairedDirichletImprovementConst, hne]

/-! ### Dirichlet Riesz Mean, Unitary Fourier Transform, and Radial Rearrangement Profile -/

/-- The first-order Dirichlet Riesz mean `\sum_{k \ge 1,\, \lambda_k(\Omega) < \lambda}
(\lambda - \lambda_k(\Omega))` of variational Dirichlet eigenvalues. -/
@[expose, nolint defsWithUnderscore]
def dirichletRieszMean {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (lam : ℝ) : ℝ :=
  ∑' k : ℕ,
    if 1 ≤ k ∧ TauCeti.PDE.dirichletVariationalEigenvalue Ω k < lam then
      lam - TauCeti.PDE.dirichletVariationalEigenvalue Ω k
    else 0

theorem dirichletRieszMean_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    dirichletRieszMean Ω lam =
      ∑' k : ℕ,
        if 1 ≤ k ∧ TauCeti.PDE.dirichletVariationalEigenvalue Ω k < lam then
          lam - TauCeti.PDE.dirichletVariationalEigenvalue Ω k
        else 0 := rfl

/-- Nonnegativity of `dirichletRieszMean Ω lam`. -/
theorem dirichletRieszMean_nonneg {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    0 ≤ dirichletRieszMean Ω lam := by
  rw [dirichletRieszMean_def]
  refine tsum_nonneg fun k ↦ ?_
  split_ifs with h
  · exact sub_nonneg.mpr h.2.le
  · exact le_rfl

/-- When `\lambda \le \lambda_1(\Omega)` on a nonempty open domain `\Omega`, the Dirichlet
Riesz mean vanishes. -/
theorem dirichletRieszMean_eq_zero_of_le_one {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {lam : ℝ} (hlam : lam ≤ TauCeti.PDE.dirichletVariationalEigenvalue Ω 1) :
    dirichletRieszMean Ω lam = 0 := by
  rw [dirichletRieszMean_def]
  have hzero : (fun k : ℕ ↦
      if 1 ≤ k ∧ TauCeti.PDE.dirichletVariationalEigenvalue Ω k < lam then
        lam - TauCeti.PDE.dirichletVariationalEigenvalue Ω k
      else (0 : ℝ)) = 0 := by
    ext k
    simp only [Pi.zero_apply, ite_eq_right_iff, and_imp]
    intro hk1 hlt
    have hle := TauCeti.PDE.dirichletVariationalEigenvalue_mono hne hk1
    linarith
  rw [hzero]
  exact tsum_zero

/-- Unitary Euclidean Fourier transform
`\hat{f}(\xi) = (2\pi)^{-n/2} \int_{\mathbb{R}^n} e^{-i \langle x, \xi \rangle} f(x)\,dx`. -/
@[expose, nolint defsWithUnderscore]
def unitaryFourier (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 * Real.pi : ℝ) ^ (-((n : ℝ) / 2)) : ℝ) •
    ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * f x

theorem unitaryFourier_def (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    unitaryFourier n f ξ =
      ((2 * Real.pi : ℝ) ^ (-((n : ℝ) / 2)) : ℝ) •
        ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * f x := rfl

theorem unitaryFourier_apply (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    unitaryFourier n f ξ =
      (((2 * Real.pi : ℝ) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * f x := by
  rw [unitaryFourier_def, Complex.real_smul]

/-- Pointwise `L^\infty` bound `|\hat{f}(\xi)| \le (2\pi)^{-n/2} \int_{\mathbb{R}^n} |f(x)|\,dx`. -/
theorem norm_unitaryFourier_le (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖unitaryFourier n f ξ‖ ≤
      (2 * Real.pi : ℝ) ^ (-((n : ℝ) / 2)) * ∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖ := by
  rw [unitaryFourier_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_mul]
  have harg : (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The radial Schwarz rearrangement profile `\psi(r)` (`r \ge 0`) of a nonnegative real-valued
function `f` on `\mathbb{R}^n`. -/
@[expose, nolint defsWithUnderscore]
def radialRearrangementProfile (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) : ℝ :=
  TauCeti.schwarzRearrangementProfile volume (fun x ↦ ENNReal.ofReal (f x)) r

theorem radialRearrangementProfile_def (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) :
    radialRearrangementProfile n f r =
      TauCeti.schwarzRearrangementProfile volume (fun x ↦ ENNReal.ofReal (f x)) r := rfl

theorem radialRearrangementProfile_nonneg (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) :
    0 ≤ radialRearrangementProfile n f r :=
  TauCeti.schwarzRearrangementProfile_nonneg _ _ _

end Papers.arxiv_2507_20330
