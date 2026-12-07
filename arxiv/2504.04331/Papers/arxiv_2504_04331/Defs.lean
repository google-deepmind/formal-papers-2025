module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Övgün, Mohsen Fathi, "Shedding Light on
   Gravity: Black Hole Shadows and Lensing Signatures in Lorentz Gauge Theory", arXiv:2504.04331
   (v2), https://arxiv.org/abs/2504.04331, DOI: https://doi.org/10.1016/j.nuclphysb.2025.117063.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import Papers.arxiv_2504_04331.DiagMetric

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2504_04331.DiagCurvature

/-!
# Lorentz Gauge Theory Black Hole Parameters, Coordinate Domains, and Canonical Metrics

Core physical functions, coordinate domains, Lorentzian spacetime metrics, and auxiliary
Riemannian metrics for the static, spherically symmetric Lorentz Gauge Theory (LGT) black hole
solution of Övgün and Fathi (`arXiv:2504.04331`, Sec. 2 `eq:metr_1`, Sec. 3, and Sec. 4):

- `lgtMass`, `lgtLapse`, `schwLapse`, `lgtHorizon`, `lgtPhotonRadius`, `lgtCriticalImpact`,
  `lgtSurfaceGravity`, `lgtHawkingTemp` and their derivative/positivity APIs.
- `lgtDomain4D`, `lgtExterior4D`, `lgtMetric4D` (`IsLorentzianMetric 3`), `schwDomain4D`,
  `schwMetric4D` (`IsLorentzianMetric 3`).
- `lgtInducedDomain2D`, `lgtInducedMetric2D` (2D `(t, r)` induced metric).
- `lgtJacobiDomain`, `lgtJacobiMetric` (3D Riemannian Jacobi metric).
- `lgtOpticalDomain`, `lgtOpticalMetric` (2D Riemannian optical metric).
-/

public section

open Bundle Manifold Set TopologicalSpace TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2504_04331

section ScalarParametersAndLapse

/-- Effective Schwarzschild mass `M = m_S / (8 π m_P²)`. -/
def lgtMass (mS mP : ℝ) : ℝ :=
  mS / (8 * Real.pi * mP ^ 2)

theorem lgtMass_def (mS mP : ℝ) : lgtMass mS mP = mS / (8 * Real.pi * mP ^ 2) := by rfl

theorem lgtMass_pos {mS mP : ℝ} (hmS : 0 < mS) (hmP : mP ≠ 0) : 0 < lgtMass mS mP := by
  rw [lgtMass_def]
  exact div_pos hmS (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_ne_zero hmP))

theorem two_mul_lgtMass (mS mP : ℝ) :
    2 * lgtMass mS mP = mS / (4 * Real.pi * mP ^ 2) := by
  rw [lgtMass_def]
  ring

/-- LGT lapse function `f(r) = 1 / A₀² - m_S / (4 π m_P² r)` from Sec. 2 (`eq:metr_1`). -/
def lgtLapse (A₀ mS mP r : ℝ) : ℝ :=
  1 / A₀ ^ 2 - mS / (4 * Real.pi * mP ^ 2 * r)

theorem lgtLapse_def (A₀ mS mP r : ℝ) :
    lgtLapse A₀ mS mP r = 1 / A₀ ^ 2 - mS / (4 * Real.pi * mP ^ 2 * r) := by rfl

theorem lgtLapse_eq_mass (A₀ mS mP r : ℝ) :
    lgtLapse A₀ mS mP r = 1 / A₀ ^ 2 - 2 * lgtMass mS mP / r := by
  rw [lgtLapse_def, two_mul_lgtMass]
  ring

/-- Standard Schwarzschild lapse function `f_Schw(r) = 1 - 2 M / r`. -/
def schwLapse (M r : ℝ) : ℝ :=
  1 - 2 * M / r

theorem schwLapse_def (M r : ℝ) : schwLapse M r = 1 - 2 * M / r := by rfl

theorem lgtLapse_eq_schwLapse_of_sq_eq_one {A₀ mS mP r : ℝ} (hA : A₀ ^ 2 = 1) :
    lgtLapse A₀ mS mP r = schwLapse (lgtMass mS mP) r := by
  rw [lgtLapse_eq_mass, schwLapse_def, hA, div_one]

/-- Event horizon radius `r_h = A₀² m_S / (4 π m_P²)` from Sec. 2. -/
def lgtHorizon (A₀ mS mP : ℝ) : ℝ :=
  A₀ ^ 2 * mS / (4 * Real.pi * mP ^ 2)

theorem lgtHorizon_def (A₀ mS mP : ℝ) :
    lgtHorizon A₀ mS mP = A₀ ^ 2 * mS / (4 * Real.pi * mP ^ 2) := by rfl

theorem lgtHorizon_eq_mass (A₀ mS mP : ℝ) :
    lgtHorizon A₀ mS mP = 2 * A₀ ^ 2 * lgtMass mS mP := by
  rw [lgtHorizon_def, lgtMass_def]
  ring

theorem lgtHorizon_pos {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : 0 < mS) (hmP : mP ≠ 0) :
    0 < lgtHorizon A₀ mS mP := by
  rw [lgtHorizon_def]
  exact div_pos (mul_pos (sq_pos_of_ne_zero hA) hmS)
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_ne_zero hmP))

/-- Photon sphere radius `r_ph = 3 A₀² m_S / (8 π m_P²)` from Sec. 5. -/
def lgtPhotonRadius (A₀ mS mP : ℝ) : ℝ :=
  3 * A₀ ^ 2 * mS / (8 * Real.pi * mP ^ 2)

theorem lgtPhotonRadius_def (A₀ mS mP : ℝ) :
    lgtPhotonRadius A₀ mS mP = 3 * A₀ ^ 2 * mS / (8 * Real.pi * mP ^ 2) := by rfl

theorem lgtPhotonRadius_eq_mass (A₀ mS mP : ℝ) :
    lgtPhotonRadius A₀ mS mP = 3 * A₀ ^ 2 * lgtMass mS mP := by
  rw [lgtPhotonRadius_def, lgtMass_def]
  ring

theorem lgtPhotonRadius_pos {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : 0 < mS) (hmP : mP ≠ 0) :
    0 < lgtPhotonRadius A₀ mS mP := by
  rw [lgtPhotonRadius_def]
  exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hA)) hmS)
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_ne_zero hmP))

theorem lgtHorizon_lt_lgtPhotonRadius {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : 0 < mS) (hmP : mP ≠ 0) :
    lgtHorizon A₀ mS mP < lgtPhotonRadius A₀ mS mP := by
  rw [lgtHorizon_eq_mass, lgtPhotonRadius_eq_mass]
  have hM := lgtMass_pos hmS hmP
  have hA2 : 0 < A₀ ^ 2 := sq_pos_of_ne_zero hA
  linarith [mul_pos hA2 hM]

/-- Critical impact parameter `b_c = 3 √3 A₀³ m_S / (8 π m_P²)` from Sec. 5 (`eq:rshcomplete2`)
/ Sec. 6. -/
def lgtCriticalImpact (A₀ mS mP : ℝ) : ℝ :=
  3 * Real.sqrt 3 * A₀ ^ 3 * mS / (8 * Real.pi * mP ^ 2)

theorem lgtCriticalImpact_def (A₀ mS mP : ℝ) :
    lgtCriticalImpact A₀ mS mP = 3 * Real.sqrt 3 * A₀ ^ 3 * mS / (8 * Real.pi * mP ^ 2) := by
  rfl

theorem lgtCriticalImpact_eq_mass (A₀ mS mP : ℝ) :
    lgtCriticalImpact A₀ mS mP = 3 * Real.sqrt 3 * A₀ ^ 3 * lgtMass mS mP := by
  rw [lgtCriticalImpact_def, lgtMass_def]
  ring

theorem lgtCriticalImpact_pos {A₀ mS mP : ℝ} (hA : 0 < A₀) (hmS : 0 < mS) (hmP : mP ≠ 0) :
    0 < lgtCriticalImpact A₀ mS mP := by
  rw [lgtCriticalImpact_eq_mass]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) (pow_pos hA 3))
    (lgtMass_pos hmS hmP)

/-- Surface gravity `κ̃ = 2 π m_P² / (A₀⁴ m_S) = f'(r_h) / 2` from Sec. 3
(`eq:NearHorizonAction`). -/
def lgtSurfaceGravity (A₀ mS mP : ℝ) : ℝ :=
  2 * Real.pi * mP ^ 2 / (A₀ ^ 4 * mS)

theorem lgtSurfaceGravity_def (A₀ mS mP : ℝ) :
    lgtSurfaceGravity A₀ mS mP = 2 * Real.pi * mP ^ 2 / (A₀ ^ 4 * mS) := by rfl

theorem lgtSurfaceGravity_eq_mass {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    lgtSurfaceGravity A₀ mS mP = 1 / (4 * A₀ ^ 4 * lgtMass mS mP) := by
  rw [lgtSurfaceGravity_def, lgtMass_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num

/-- Hawking temperature `T_H = m_P² / (A₀⁴ m_S) = κ̃ / (2 π)` from Sec. 3. -/
def lgtHawkingTemp (A₀ mS mP : ℝ) : ℝ :=
  mP ^ 2 / (A₀ ^ 4 * mS)

theorem lgtHawkingTemp_def (A₀ mS mP : ℝ) :
    lgtHawkingTemp A₀ mS mP = mP ^ 2 / (A₀ ^ 4 * mS) := by rfl

theorem lgtHawkingTemp_eq_surfaceGravity (A₀ mS mP : ℝ) :
    lgtHawkingTemp A₀ mS mP = lgtSurfaceGravity A₀ mS mP / (2 * Real.pi) := by
  rw [lgtHawkingTemp_def, lgtSurfaceGravity_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

theorem lgtHawkingTemp_eq_mass {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    lgtHawkingTemp A₀ mS mP = 1 / (8 * Real.pi * lgtMass mS mP * A₀ ^ 4) := by
  rw [lgtHawkingTemp_def, lgtMass_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

theorem lgtLapse_lgtHorizon {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    lgtLapse A₀ mS mP (lgtHorizon A₀ mS mP) = 0 := by
  rw [lgtLapse_def, lgtHorizon_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem lgtLapse_eq_zero_iff {A₀ mS mP r : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0)
    (hr : r ≠ 0) :
    lgtLapse A₀ mS mP r = 0 ↔ r = lgtHorizon A₀ mS mP := by
  rw [lgtLapse_def, lgtHorizon_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden : 4 * Real.pi * mP ^ 2 ≠ 0 := by positivity
  constructor
  · intro h
    have hsub : 1 / A₀ ^ 2 = mS / (4 * Real.pi * mP ^ 2 * r) := sub_eq_zero.mp h
    have hmul : 4 * Real.pi * mP ^ 2 * r = A₀ ^ 2 * mS := by
      have h' := congrArg (fun z ↦ z * (A₀ ^ 2 * (4 * Real.pi * mP ^ 2 * r))) hsub
      field_simp at h'
      linarith
    exact eq_div_of_mul_eq hden (by linarith)
  · intro h
    subst h
    field_simp
    ring

theorem lgtLapse_pos_iff {A₀ mS mP r : ℝ} (hA : A₀ ≠ 0) (hmP : mP ≠ 0) (hr : 0 < r) :
    0 < lgtLapse A₀ mS mP r ↔ lgtHorizon A₀ mS mP < r := by
  rw [lgtLapse_def, lgtHorizon_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hA2 : 0 < A₀ ^ 2 := sq_pos_of_ne_zero hA
  have hmP2 : 0 < mP ^ 2 := sq_pos_of_ne_zero hmP
  have hden : 0 < 4 * Real.pi * mP ^ 2 := by positivity
  rw [sub_pos, div_lt_div_iff₀ (by positivity) hA2, one_mul, div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

theorem lgtLapse_neg_iff {A₀ mS mP r : ℝ} (hA : A₀ ≠ 0) (hmP : mP ≠ 0) (hr : 0 < r) :
    lgtLapse A₀ mS mP r < 0 ↔ r < lgtHorizon A₀ mS mP := by
  rw [lgtLapse_def, lgtHorizon_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hA2 : 0 < A₀ ^ 2 := sq_pos_of_ne_zero hA
  have hmP2 : 0 < mP ^ 2 := sq_pos_of_ne_zero hmP
  have hden : 0 < 4 * Real.pi * mP ^ 2 := by positivity
  rw [sub_neg, div_lt_div_iff₀ hA2 (by positivity), one_mul, lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

theorem lgtLapse_lgtPhotonRadius {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0) (hmP : mP ≠ 0) :
    lgtLapse A₀ mS mP (lgtPhotonRadius A₀ mS mP) = 1 / (3 * A₀ ^ 2) := by
  rw [lgtLapse_def, lgtPhotonRadius_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem lgtLapse_hasDerivAt (A₀ mS mP : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (lgtLapse A₀ mS mP) (mS / (4 * Real.pi * mP ^ 2 * r ^ 2)) r := by
  have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have hmul : HasDerivAt (fun x : ℝ ↦ 1 / A₀ ^ 2 - mS / (4 * Real.pi * mP ^ 2) * x⁻¹)
      (0 - mS / (4 * Real.pi * mP ^ 2) * -(r ^ 2)⁻¹) r :=
    (hasDerivAt_const r (1 / A₀ ^ 2)).sub (hinv.const_mul (mS / (4 * Real.pi * mP ^ 2)))
  have hfun : (fun x : ℝ ↦ 1 / A₀ ^ 2 - mS / (4 * Real.pi * mP ^ 2) * x⁻¹) =
      lgtLapse A₀ mS mP := by
    funext x
    rw [lgtLapse_def]
    ring
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  ring

theorem lgtLapse_deriv (A₀ mS mP : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (lgtLapse A₀ mS mP) r = mS / (4 * Real.pi * mP ^ 2 * r ^ 2) :=
  (lgtLapse_hasDerivAt A₀ mS mP hr).deriv

theorem lgtLapse_hasDerivAt_deriv (A₀ mS mP : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (lgtLapse A₀ mS mP)) (-(mS / (2 * Real.pi * mP ^ 2 * r ^ 3))) r := by
  have hev : deriv (lgtLapse A₀ mS mP) =ᶠ[nhds r]
      fun x : ℝ ↦ mS / (4 * Real.pi * mP ^ 2) * (x ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hr] with x hx
    rw [lgtLapse_deriv A₀ mS mP hx]
    ring
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
  have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r := by
    convert hsq.fun_inv (pow_ne_zero 2 hr) using 1
    ring
  have hmul := (hinv.const_mul (mS / (4 * Real.pi * mP ^ 2))).congr_of_eventuallyEq hev
  refine hmul.congr_deriv ?_
  field_simp [hr]
  ring

theorem lgtLapse_deriv2 (A₀ mS mP : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (lgtLapse A₀ mS mP)) r = -mS / (2 * Real.pi * mP ^ 2 * r ^ 3) := by
  simpa [neg_div] using (lgtLapse_hasDerivAt_deriv A₀ mS mP hr).deriv

theorem lgtLapse_hasDerivAt_deriv2 (A₀ mS mP : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (deriv (lgtLapse A₀ mS mP)))
      (3 * mS / (2 * Real.pi * mP ^ 2 * r ^ 4)) r := by
  have hev : deriv (deriv (lgtLapse A₀ mS mP)) =ᶠ[nhds r]
      fun x : ℝ ↦ (-mS / (2 * Real.pi * mP ^ 2)) * (x ^ 3)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hr] with x hx
    rw [lgtLapse_deriv2 A₀ mS mP hx]
    ring
  have hcube : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * r ^ (3 - 1)) r := hasDerivAt_pow 3 r
  have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ 3)⁻¹) (-(3 * r ^ 2) / (r ^ 3) ^ 2) r := by
    convert hcube.fun_inv (pow_ne_zero 3 hr) using 1
  have hmul := (hinv.const_mul (-mS / (2 * Real.pi * mP ^ 2))).congr_of_eventuallyEq hev
  refine hmul.congr_deriv ?_
  field_simp [hr]

theorem lgtLapse_deriv3 (A₀ mS mP : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (deriv (lgtLapse A₀ mS mP))) r = 3 * mS / (2 * Real.pi * mP ^ 2 * r ^ 4) :=
  (lgtLapse_hasDerivAt_deriv2 A₀ mS mP hr).deriv

theorem lgtSurfaceGravity_eq_half_deriv {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : mS ≠ 0)
    (hmP : mP ≠ 0) :
    lgtSurfaceGravity A₀ mS mP =
      (1 / 2) * deriv (lgtLapse A₀ mS mP) (lgtHorizon A₀ mS mP) := by
  have hr : lgtHorizon A₀ mS mP ≠ 0 := by
    rw [lgtHorizon_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    positivity
  rw [lgtLapse_deriv A₀ mS mP hr, lgtHorizon_def, lgtSurfaceGravity_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem schwLapse_hasDerivAt (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (schwLapse M) (2 * M / r ^ 2) r := by
  have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have hmul : HasDerivAt (fun x : ℝ ↦ 1 - 2 * M * x⁻¹) (0 - 2 * M * -(r ^ 2)⁻¹) r :=
    (hasDerivAt_const r (1 : ℝ)).sub (hinv.const_mul (2 * M))
  have hfun : (fun x : ℝ ↦ 1 - 2 * M * x⁻¹) = schwLapse M := by
    funext x
    rw [schwLapse_def]
    ring
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  ring

theorem schwLapse_deriv (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (schwLapse M) r = 2 * M / r ^ 2 :=
  (schwLapse_hasDerivAt M hr).deriv

theorem schwLapse_deriv2 (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (schwLapse M)) r = -(4 * M / r ^ 3) := by
  have hev : deriv (schwLapse M) =ᶠ[nhds r] fun x : ℝ ↦ (2 * M) * (x ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hr] with x hx
    rw [schwLapse_deriv M hx]
    ring
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
  have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r := by
    convert hsq.fun_inv (pow_ne_zero 2 hr) using 1
    ring
  have hmul := (hinv.const_mul (2 * M)).congr_of_eventuallyEq hev
  rw [hmul.deriv]
  field_simp [hr]
  ring

theorem contDiffOn_lgtLapse (A₀ mS mP : ℝ) {s : Set ℝ} (hs : ∀ r ∈ s, r ≠ 0) :
    ContDiffOn ℝ ∞ (lgtLapse A₀ mS mP) s := by
  have hfun : lgtLapse A₀ mS mP =
      fun r : ℝ ↦ 1 / A₀ ^ 2 - (mS / (4 * Real.pi * mP ^ 2)) * r⁻¹ := by
    funext r
    rw [lgtLapse_def]
    ring
  rw [hfun]
  exact contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_id.inv hs))

theorem contDiffOn_schwLapse (M : ℝ) {s : Set ℝ} (hs : ∀ r ∈ s, r ≠ 0) :
    ContDiffOn ℝ ∞ (schwLapse M) s := by
  have hfun : schwLapse M = fun r : ℝ ↦ 1 - (2 * M) * r⁻¹ := by
    funext r
    rw [schwLapse_def]
    ring
  rw [hfun]
  exact contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_id.inv hs))

end ScalarParametersAndLapse

section CoordinateDomainsAndMetrics

private lemma contDiff_coord (n : ℕ) (i : Fin n) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) := by
  have h : (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) = coordProj n i :=
    funext fun x ↦ (coordProj_apply n i x).symm
  rw [h]
  exact (coordProj n i).contDiff

private lemma isOpen_setOf_coord_pos_and_ne {n : ℕ} (i : Fin n) (φ : ℝ → ℝ)
    (hφ : ContinuousOn φ (Ioi 0)) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | 0 < x i ∧ φ (x i) ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro x ⟨hx1, hx2⟩
  have hcoord : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x :=
    (contDiff_coord n i).continuous.continuousAt
  have hcomp : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (y i)) x :=
    ContinuousAt.comp (f := fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
      (hφ.continuousAt (Ioi_mem_nhds hx1)) hcoord
  exact Filter.inter_mem ((isOpen_lt continuous_const (contDiff_coord n i).continuous).mem_nhds hx1)
    (hcomp.preimage_mem_nhds (isOpen_ne.mem_nhds hx2))

private lemma isOpen_setOf_coord_pos_and_pos {n : ℕ} (i : Fin n) (φ : ℝ → ℝ)
    (hφ : ContinuousOn φ (Ioi 0)) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | 0 < x i ∧ 0 < φ (x i)} := by
  rw [isOpen_iff_mem_nhds]
  intro x ⟨hx1, hx2⟩
  have hcoord : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x :=
    (contDiff_coord n i).continuous.continuousAt
  have hcomp : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (y i)) x :=
    ContinuousAt.comp (f := fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
      (hφ.continuousAt (Ioi_mem_nhds hx1)) hcoord
  exact Filter.inter_mem ((isOpen_lt continuous_const (contDiff_coord n i).continuous).mem_nhds hx1)
    (hcomp.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx2))

/-- Coordinate domain `(t, r, θ, φ)` with `0 < r`, `f(r) ≠ 0`, `sin θ ≠ 0` for the 4D LGT
black-hole spacetime. -/
def lgtDomain4D (A₀ mS mP : ℝ) : Opens (EuclideanSpace ℝ (Fin 4)) where
  carrier := {x | 0 < x 1 ∧ lgtLapse A₀ mS mP (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}
  is_open' := by
    have h12 : IsOpen {x : EuclideanSpace ℝ (Fin 4) | 0 < x 1 ∧ lgtLapse A₀ mS mP (x 1) ≠ 0} :=
      isOpen_setOf_coord_pos_and_ne 1 (lgtLapse A₀ mS mP)
        (contDiffOn_lgtLapse A₀ mS mP (s := Ioi 0) fun _ hr ↦ ne_of_gt hr).continuousOn
    have h3 : IsOpen {x : EuclideanSpace ℝ (Fin 4) | Real.sin (x 2) ≠ 0} :=
      isOpen_ne.preimage (Real.continuous_sin.comp (contDiff_coord 4 2).continuous)
    have hset : {x : EuclideanSpace ℝ (Fin 4) |
        0 < x 1 ∧ lgtLapse A₀ mS mP (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0} =
        {x | 0 < x 1 ∧ lgtLapse A₀ mS mP (x 1) ≠ 0} ∩ {x | Real.sin (x 2) ≠ 0} := by
      ext x; simp [and_assoc]
    rw [hset]
    exact h12.inter h3

@[simp]
theorem mem_lgtDomain4D_iff (A₀ mS mP : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ lgtDomain4D A₀ mS mP ↔ 0 < x 1 ∧ lgtLapse A₀ mS mP (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0 := by
  rfl

/-- Exterior coordinate domain `(t, r, θ, φ)` with `0 < r`, `0 < f(r)`, `sin θ ≠ 0`. -/
def lgtExterior4D (A₀ mS mP : ℝ) : Opens (EuclideanSpace ℝ (Fin 4)) where
  carrier := {x | 0 < x 1 ∧ 0 < lgtLapse A₀ mS mP (x 1) ∧ Real.sin (x 2) ≠ 0}
  is_open' := by
    have h12 : IsOpen {x : EuclideanSpace ℝ (Fin 4) | 0 < x 1 ∧ 0 < lgtLapse A₀ mS mP (x 1)} :=
      isOpen_setOf_coord_pos_and_pos 1 (lgtLapse A₀ mS mP)
        (contDiffOn_lgtLapse A₀ mS mP (s := Ioi 0) fun _ hr ↦ ne_of_gt hr).continuousOn
    have h3 : IsOpen {x : EuclideanSpace ℝ (Fin 4) | Real.sin (x 2) ≠ 0} :=
      isOpen_ne.preimage (Real.continuous_sin.comp (contDiff_coord 4 2).continuous)
    have hset : {x : EuclideanSpace ℝ (Fin 4) |
        0 < x 1 ∧ 0 < lgtLapse A₀ mS mP (x 1) ∧ Real.sin (x 2) ≠ 0} =
        {x | 0 < x 1 ∧ 0 < lgtLapse A₀ mS mP (x 1)} ∩ {x | Real.sin (x 2) ≠ 0} := by
      ext x; simp [and_assoc]
    rw [hset]
    exact h12.inter h3

@[simp]
theorem mem_lgtExterior4D_iff (A₀ mS mP : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ lgtExterior4D A₀ mS mP ↔
      0 < x 1 ∧ 0 < lgtLapse A₀ mS mP (x 1) ∧ Real.sin (x 2) ≠ 0 := by rfl

/-- Diagonal coefficients `(-f(r), f(r)⁻¹, r², r² sin² θ)` of the 4D LGT spacetime metric `(1)`. -/
def lgtDiag4D (A₀ mS mP : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ
  | 0, x => -lgtLapse A₀ mS mP (x 1)
  | 1, x => (lgtLapse A₀ mS mP (x 1))⁻¹
  | 2, x => (x 1) ^ 2
  | 3, x => (x 1) ^ 2 * (Real.sin (x 2)) ^ 2

@[simp] theorem lgtDiag4D_zero (A₀ mS mP : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lgtDiag4D A₀ mS mP 0 x = -lgtLapse A₀ mS mP (x 1) := by rfl
@[simp] theorem lgtDiag4D_one (A₀ mS mP : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lgtDiag4D A₀ mS mP 1 x = (lgtLapse A₀ mS mP (x 1))⁻¹ := by rfl
@[simp] theorem lgtDiag4D_two (A₀ mS mP : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lgtDiag4D A₀ mS mP 2 x = (x 1) ^ 2 := by rfl
@[simp] theorem lgtDiag4D_three (A₀ mS mP : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lgtDiag4D A₀ mS mP 3 x = (x 1) ^ 2 * (Real.sin (x 2)) ^ 2 := by rfl

theorem contDiffOn_lgtDiag4D (A₀ mS mP : ℝ) (i : Fin 4) :
    ContDiffOn ℝ ∞ (lgtDiag4D A₀ mS mP i) (lgtDomain4D A₀ mS mP) := by
  have hf : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ lgtLapse A₀ mS mP (x 1))
      (lgtDomain4D A₀ mS mP) :=
    (contDiffOn_lgtLapse A₀ mS mP (s := Ioi 0) fun _ hr ↦ ne_of_gt hr).comp
      (contDiff_coord 4 1).contDiffOn
      fun x hx ↦ ((mem_lgtDomain4D_iff A₀ mS mP x).mp hx).1
  fin_cases i
  · exact hf.neg
  · exact hf.inv fun x hx ↦ ((mem_lgtDomain4D_iff A₀ mS mP x).mp hx).2.1
  · exact (contDiff_coord 4 1).contDiffOn.pow 2
  · exact ((contDiff_coord 4 1).contDiffOn.pow 2).mul
      ((Real.contDiff_sin.comp (contDiff_coord 4 2)).contDiffOn.pow 2)

theorem lgtDiag4D_ne_zero (A₀ mS mP : ℝ) (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4))
    (hx : x ∈ lgtDomain4D A₀ mS mP) :
    lgtDiag4D A₀ mS mP i x ≠ 0 := by
  obtain ⟨hr, hf, hsin⟩ := (mem_lgtDomain4D_iff A₀ mS mP x).mp hx
  fin_cases i
  · exact neg_ne_zero.mpr hf
  · exact inv_ne_zero hf
  · exact pow_ne_zero 2 hr.ne'
  · exact mul_ne_zero (pow_ne_zero 2 hr.ne') (pow_ne_zero 2 hsin)

/-- Four-dimensional LGT black-hole Lorentzian metric `ds²` from Sec. 2 (`eq:metr_1`) on
`lgtDomain4D A₀ mS mP`. -/
def lgtMetric4D (A₀ mS mP : ℝ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := lgtDomain4D A₀ mS mP) :=
  diagMetric (lgtDomain4D A₀ mS mP) (lgtDiag4D A₀ mS mP)
    (contDiffOn_lgtDiag4D A₀ mS mP) (lgtDiag4D_ne_zero A₀ mS mP)

theorem lgtMetric4D_def (A₀ mS mP : ℝ) :
    lgtMetric4D A₀ mS mP =
      diagMetric (lgtDomain4D A₀ mS mP) (lgtDiag4D A₀ mS mP)
        (contDiffOn_lgtDiag4D A₀ mS mP) (lgtDiag4D_ne_zero A₀ mS mP) := by rfl

private theorem diag4D_signature_of_zero_neg {d : Fin 4 → ℝ}
    (h0 : d 0 < 0) (h1 : 0 < d 1) (h2 : 0 < d 2) (h3 : 0 < d 3) :
    (Fintype.card {i : Fin 4 // 0 < d i}, Fintype.card {i : Fin 4 // d i < 0}) = (3, 1) := by
  have hpos_eq : {i : Fin 4 // 0 < d i} ≃ Fin 3 :=
    { toFun := fun ⟨i, hi⟩ ↦ match i with
        | 0 => False.elim (lt_asymm h0 hi)
        | 1 => 0
        | 2 => 1
        | 3 => 2
      invFun := fun j ↦ match j with
        | 0 => ⟨1, h1⟩
        | 1 => ⟨2, h2⟩
        | 2 => ⟨3, h3⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext <| by
        fin_cases i
        · exact False.elim (lt_asymm h0 hi)
        · rfl
        · rfl
        · rfl
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  have hneg_eq : {i : Fin 4 // d i < 0} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨0, h0⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext <| by
        fin_cases i
        · rfl
        · exact False.elim (lt_asymm h1 hi)
        · exact False.elim (lt_asymm h2 hi)
        · exact False.elim (lt_asymm h3 hi)
      right_inv := fun j ↦ by fin_cases j; rfl }
  rw [Fintype.card_congr hpos_eq, Fintype.card_congr hneg_eq, Fintype.card_fin, Fintype.card_fin]

private theorem diag4D_signature_of_one_neg {d : Fin 4 → ℝ}
    (h0 : 0 < d 0) (h1 : d 1 < 0) (h2 : 0 < d 2) (h3 : 0 < d 3) :
    (Fintype.card {i : Fin 4 // 0 < d i}, Fintype.card {i : Fin 4 // d i < 0}) = (3, 1) := by
  have hpos_eq : {i : Fin 4 // 0 < d i} ≃ Fin 3 :=
    { toFun := fun ⟨i, hi⟩ ↦ match i with
        | 0 => 0
        | 1 => False.elim (lt_asymm h1 hi)
        | 2 => 1
        | 3 => 2
      invFun := fun j ↦ match j with
        | 0 => ⟨0, h0⟩
        | 1 => ⟨2, h2⟩
        | 2 => ⟨3, h3⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext <| by
        fin_cases i
        · rfl
        · exact False.elim (lt_asymm h1 hi)
        · rfl
        · rfl
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  have hneg_eq : {i : Fin 4 // d i < 0} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨1, h1⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext <| by
        fin_cases i
        · exact False.elim (lt_asymm h0 hi)
        · rfl
        · exact False.elim (lt_asymm h2 hi)
        · exact False.elim (lt_asymm h3 hi)
      right_inv := fun j ↦ by fin_cases j; rfl }
  rw [Fintype.card_congr hpos_eq, Fintype.card_congr hneg_eq, Fintype.card_fin, Fintype.card_fin]

theorem lgtMetric4D_isLorentzianMetric (A₀ mS mP : ℝ) :
    TauCeti.Manifold.IsLorentzianMetric 3 (lgtMetric4D A₀ mS mP) := by
  rw [lgtMetric4D_def, TauCeti.Manifold.isLorentzianMetric_iff]
  intro x
  rw [diagMetric_signature]
  obtain ⟨hr, hf, hsin⟩ := (mem_lgtDomain4D_iff A₀ mS mP x.1).mp x.2
  have h2 : 0 < lgtDiag4D A₀ mS mP 2 x.1 := pow_pos hr 2
  have h3 : 0 < lgtDiag4D A₀ mS mP 3 x.1 := mul_pos (pow_pos hr 2) (sq_pos_of_ne_zero hsin)
  rcases lt_or_gt_of_ne hf with hneg | hpos
  · exact diag4D_signature_of_one_neg (neg_pos.mpr hneg) (inv_lt_zero.mpr hneg) h2 h3
  · exact diag4D_signature_of_zero_neg (neg_lt_zero.mpr hpos) (inv_pos.mpr hpos) h2 h3

/-- Coordinate domain `(t, r, θ, φ)` for the 4D Schwarzschild metric. -/
def schwDomain4D (M : ℝ) : Opens (EuclideanSpace ℝ (Fin 4)) where
  carrier := {x | 0 < x 1 ∧ schwLapse M (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}
  is_open' := by
    have h12 : IsOpen {x : EuclideanSpace ℝ (Fin 4) | 0 < x 1 ∧ schwLapse M (x 1) ≠ 0} :=
      isOpen_setOf_coord_pos_and_ne 1 (schwLapse M)
        (contDiffOn_schwLapse M (s := Ioi 0) fun _ hr ↦ ne_of_gt hr).continuousOn
    have h3 : IsOpen {x : EuclideanSpace ℝ (Fin 4) | Real.sin (x 2) ≠ 0} :=
      isOpen_ne.preimage (Real.continuous_sin.comp (contDiff_coord 4 2).continuous)
    have hset : {x : EuclideanSpace ℝ (Fin 4) |
        0 < x 1 ∧ schwLapse M (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0} =
        {x | 0 < x 1 ∧ schwLapse M (x 1) ≠ 0} ∩ {x | Real.sin (x 2) ≠ 0} := by
      ext x; simp [and_assoc]
    rw [hset]
    exact h12.inter h3

@[simp]
theorem mem_schwDomain4D_iff (M : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ schwDomain4D M ↔ 0 < x 1 ∧ schwLapse M (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0 := by rfl

/-- Diagonal coefficients of the 4D Schwarzschild spacetime metric. -/
def schwDiag4D (M : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ
  | 0, x => -schwLapse M (x 1)
  | 1, x => (schwLapse M (x 1))⁻¹
  | 2, x => (x 1) ^ 2
  | 3, x => (x 1) ^ 2 * (Real.sin (x 2)) ^ 2

@[simp] theorem schwDiag4D_zero (M : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    schwDiag4D M 0 x = -schwLapse M (x 1) := by rfl
@[simp] theorem schwDiag4D_one (M : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    schwDiag4D M 1 x = (schwLapse M (x 1))⁻¹ := by rfl
@[simp] theorem schwDiag4D_two (M : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    schwDiag4D M 2 x = (x 1) ^ 2 := by rfl
@[simp] theorem schwDiag4D_three (M : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    schwDiag4D M 3 x = (x 1) ^ 2 * (Real.sin (x 2)) ^ 2 := by rfl

theorem contDiffOn_schwDiag4D (M : ℝ) (i : Fin 4) :
    ContDiffOn ℝ ∞ (schwDiag4D M i) (schwDomain4D M) := by
  have hf : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ schwLapse M (x 1))
      (schwDomain4D M) :=
    (contDiffOn_schwLapse M (s := Ioi 0) fun _ hr ↦ ne_of_gt hr).comp
      (contDiff_coord 4 1).contDiffOn
      fun x hx ↦ ((mem_schwDomain4D_iff M x).mp hx).1
  fin_cases i
  · exact hf.neg
  · exact hf.inv fun x hx ↦ ((mem_schwDomain4D_iff M x).mp hx).2.1
  · exact (contDiff_coord 4 1).contDiffOn.pow 2
  · exact ((contDiff_coord 4 1).contDiffOn.pow 2).mul
      ((Real.contDiff_sin.comp (contDiff_coord 4 2)).contDiffOn.pow 2)

theorem schwDiag4D_ne_zero (M : ℝ) (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4))
    (hx : x ∈ schwDomain4D M) :
    schwDiag4D M i x ≠ 0 := by
  obtain ⟨hr, hf, hsin⟩ := (mem_schwDomain4D_iff M x).mp hx
  fin_cases i
  · exact neg_ne_zero.mpr hf
  · exact inv_ne_zero hf
  · exact pow_ne_zero 2 hr.ne'
  · exact mul_ne_zero (pow_ne_zero 2 hr.ne') (pow_ne_zero 2 hsin)

/-- Four-dimensional Schwarzschild Lorentzian metric on `schwDomain4D M`. -/
def schwMetric4D (M : ℝ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := schwDomain4D M) :=
  diagMetric (schwDomain4D M) (schwDiag4D M)
    (contDiffOn_schwDiag4D M) (schwDiag4D_ne_zero M)

theorem schwMetric4D_def (M : ℝ) :
    schwMetric4D M =
      diagMetric (schwDomain4D M) (schwDiag4D M)
        (contDiffOn_schwDiag4D M) (schwDiag4D_ne_zero M) := by rfl

theorem schwMetric4D_isLorentzianMetric (M : ℝ) :
    TauCeti.Manifold.IsLorentzianMetric 3 (schwMetric4D M) := by
  rw [schwMetric4D_def, TauCeti.Manifold.isLorentzianMetric_iff]
  intro x
  rw [diagMetric_signature]
  obtain ⟨hr, hf, hsin⟩ := (mem_schwDomain4D_iff M x.1).mp x.2
  have h2 : 0 < schwDiag4D M 2 x.1 := pow_pos hr 2
  have h3 : 0 < schwDiag4D M 3 x.1 := mul_pos (pow_pos hr 2) (sq_pos_of_ne_zero hsin)
  rcases lt_or_gt_of_ne hf with hneg | hpos
  · exact diag4D_signature_of_one_neg (neg_pos.mpr hneg) (inv_lt_zero.mpr hneg) h2 h3
  · exact diag4D_signature_of_zero_neg (neg_lt_zero.mpr hpos) (inv_pos.mpr hpos) h2 h3

theorem lgtDomain4D_eq_schwDomain4D_of_sq_eq_one {A₀ mS mP : ℝ} (hA : A₀ ^ 2 = 1) :
    lgtDomain4D A₀ mS mP = schwDomain4D (lgtMass mS mP) := by
  apply Opens.ext
  ext x
  simp only [SetLike.mem_coe, mem_lgtDomain4D_iff, mem_schwDomain4D_iff,
    lgtLapse_eq_schwLapse_of_sq_eq_one hA]

/-- Coordinate domain `(t, r)` for the 2D induced hypersurface metric (Sec. 2). -/
def lgtInducedDomain2D (A₀ mS mP : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | 0 < x 1 ∧ lgtLapse A₀ mS mP (x 1) ≠ 0}
  is_open' := isOpen_setOf_coord_pos_and_ne 1 (lgtLapse A₀ mS mP)
    (contDiffOn_lgtLapse A₀ mS mP (s := Ioi 0) fun _ hr ↦ ne_of_gt hr).continuousOn

@[simp]
theorem mem_lgtInducedDomain2D_iff (A₀ mS mP : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ lgtInducedDomain2D A₀ mS mP ↔ 0 < x 1 ∧ lgtLapse A₀ mS mP (x 1) ≠ 0 := by rfl

/-- Diagonal coefficients `(f(r), f(r)⁻¹)` of the 2D induced hypersurface metric (Sec. 2). -/
def lgtInducedDiag2D (A₀ mS mP : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0, x => lgtLapse A₀ mS mP (x 1)
  | 1, x => (lgtLapse A₀ mS mP (x 1))⁻¹

@[simp] theorem lgtInducedDiag2D_zero (A₀ mS mP : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lgtInducedDiag2D A₀ mS mP 0 x = lgtLapse A₀ mS mP (x 1) := by rfl
@[simp] theorem lgtInducedDiag2D_one (A₀ mS mP : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lgtInducedDiag2D A₀ mS mP 1 x = (lgtLapse A₀ mS mP (x 1))⁻¹ := by rfl

theorem contDiffOn_lgtInducedDiag2D (A₀ mS mP : ℝ) (i : Fin 2) :
    ContDiffOn ℝ ∞ (lgtInducedDiag2D A₀ mS mP i) (lgtInducedDomain2D A₀ mS mP) := by
  have hf : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ lgtLapse A₀ mS mP (x 1))
      (lgtInducedDomain2D A₀ mS mP) :=
    (contDiffOn_lgtLapse A₀ mS mP (s := Ioi 0) fun _ hr ↦ ne_of_gt hr).comp
      (contDiff_coord 2 1).contDiffOn
      fun x hx ↦ ((mem_lgtInducedDomain2D_iff A₀ mS mP x).mp hx).1
  fin_cases i
  · exact hf
  · exact hf.inv fun x hx ↦ ((mem_lgtInducedDomain2D_iff A₀ mS mP x).mp hx).2

theorem lgtInducedDiag2D_ne_zero (A₀ mS mP : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ lgtInducedDomain2D A₀ mS mP) :
    lgtInducedDiag2D A₀ mS mP i x ≠ 0 := by
  have hf := ((mem_lgtInducedDomain2D_iff A₀ mS mP x).mp hx).2
  fin_cases i
  · exact hf
  · exact inv_ne_zero hf

/-- Two-dimensional `(t, r)` induced metric `γ_{ij} = diag(f(r), 1/f(r))` from Sec. 2. -/
def lgtInducedMetric2D (A₀ mS mP : ℝ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := lgtInducedDomain2D A₀ mS mP) :=
  diagMetric (lgtInducedDomain2D A₀ mS mP) (lgtInducedDiag2D A₀ mS mP)
    (contDiffOn_lgtInducedDiag2D A₀ mS mP) (lgtInducedDiag2D_ne_zero A₀ mS mP)

theorem lgtInducedMetric2D_def (A₀ mS mP : ℝ) :
    lgtInducedMetric2D A₀ mS mP =
      diagMetric (lgtInducedDomain2D A₀ mS mP) (lgtInducedDiag2D A₀ mS mP)
        (contDiffOn_lgtInducedDiag2D A₀ mS mP) (lgtInducedDiag2D_ne_zero A₀ mS mP) := by rfl

/-- Coordinate domain `(r, θ, φ)` for the 3D Riemannian Jacobi metric (Sec. 3). -/
def lgtJacobiDomain (A₀ mS mP E m : ℝ) : Opens (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x | 0 < x 0 ∧ 0 < lgtLapse A₀ mS mP (x 0) ∧
    0 < E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP (x 0) ∧ Real.sin (x 1) ≠ 0}
  is_open' := by
    have hf_cont : ContinuousOn (lgtLapse A₀ mS mP) (Ioi 0) :=
      (contDiffOn_lgtLapse A₀ mS mP (s := Ioi 0) fun _ hr ↦ ne_of_gt hr).continuousOn
    have h1 := isOpen_setOf_coord_pos_and_pos (n := 3) 0 (lgtLapse A₀ mS mP) hf_cont
    have h2 := isOpen_setOf_coord_pos_and_pos (n := 3) 0
      (fun r ↦ E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP r)
      (continuousOn_const.sub (continuousOn_const.mul hf_cont))
    have h3 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | Real.sin (x 1) ≠ 0} :=
      isOpen_ne.preimage (Real.continuous_sin.comp (contDiff_coord 3 1).continuous)
    have hset : {x : EuclideanSpace ℝ (Fin 3) | 0 < x 0 ∧ 0 < lgtLapse A₀ mS mP (x 0) ∧
        0 < E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP (x 0) ∧ Real.sin (x 1) ≠ 0} =
        ({x : EuclideanSpace ℝ (Fin 3) | 0 < x 0 ∧ 0 < lgtLapse A₀ mS mP (x 0)} ∩
          {x : EuclideanSpace ℝ (Fin 3) |
            0 < x 0 ∧ 0 < E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP (x 0)}) ∩
          {x : EuclideanSpace ℝ (Fin 3) | Real.sin (x 1) ≠ 0} := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq]
      tauto
    rw [hset]
    exact (h1.inter h2).inter h3

@[simp]
theorem mem_lgtJacobiDomain_iff (A₀ mS mP E m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ lgtJacobiDomain A₀ mS mP E m ↔ 0 < x 0 ∧ 0 < lgtLapse A₀ mS mP (x 0) ∧
      0 < E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP (x 0) ∧ Real.sin (x 1) ≠ 0 := by rfl

/-- Diagonal coefficients of the 3D Jacobi Riemannian metric (Sec. 3). -/
def lgtJacobiDiag (A₀ mS mP E m : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ
  | 0, x => (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP (x 0)) / (lgtLapse A₀ mS mP (x 0)) ^ 2
  | 1, x => (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP (x 0)) * (x 0) ^ 2 / lgtLapse A₀ mS mP (x 0)
  | 2, x => (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP (x 0)) * (x 0) ^ 2 * (Real.sin (x 1)) ^ 2 /
      lgtLapse A₀ mS mP (x 0)

@[simp] theorem lgtJacobiDiag_zero (A₀ mS mP E m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lgtJacobiDiag A₀ mS mP E m 0 x =
      (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP (x 0)) / (lgtLapse A₀ mS mP (x 0)) ^ 2 := by rfl
@[simp] theorem lgtJacobiDiag_one (A₀ mS mP E m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lgtJacobiDiag A₀ mS mP E m 1 x =
      (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP (x 0)) * (x 0) ^ 2 / lgtLapse A₀ mS mP (x 0) := by rfl
@[simp] theorem lgtJacobiDiag_two (A₀ mS mP E m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lgtJacobiDiag A₀ mS mP E m 2 x =
      (E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP (x 0)) * (x 0) ^ 2 * (Real.sin (x 1)) ^ 2 /
        lgtLapse A₀ mS mP (x 0) := by rfl

theorem contDiffOn_lgtJacobiDiag (A₀ mS mP E m : ℝ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (lgtJacobiDiag A₀ mS mP E m i) (lgtJacobiDomain A₀ mS mP E m) := by
  have hf : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ lgtLapse A₀ mS mP (x 0))
      (lgtJacobiDomain A₀ mS mP E m) :=
    (contDiffOn_lgtLapse A₀ mS mP (s := Ioi 0) fun _ hr ↦ ne_of_gt hr).comp
      (contDiff_coord 3 0).contDiffOn
      fun x hx ↦ ((mem_lgtJacobiDomain_iff A₀ mS mP E m x).mp hx).1
  have hnum : ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ E ^ 2 - m ^ 2 * lgtLapse A₀ mS mP (x 0))
      (lgtJacobiDomain A₀ mS mP E m) :=
    contDiffOn_const.sub (contDiffOn_const.mul hf)
  have hfnz : ∀ x ∈ lgtJacobiDomain A₀ mS mP E m, lgtLapse A₀ mS mP (x 0) ≠ 0 := fun x hx ↦
    ((mem_lgtJacobiDomain_iff A₀ mS mP E m x).mp hx).2.1.ne'
  fin_cases i
  · exact hnum.div (hf.pow 2) fun x hx ↦ pow_ne_zero 2 (hfnz x hx)
  · exact (hnum.mul ((contDiff_coord 3 0).contDiffOn.pow 2)).div hf hfnz
  · exact ((hnum.mul ((contDiff_coord 3 0).contDiffOn.pow 2)).mul
      ((Real.contDiff_sin.comp (contDiff_coord 3 1)).contDiffOn.pow 2)).div hf hfnz

theorem lgtJacobiDiag_pos (A₀ mS mP E m : ℝ) (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ lgtJacobiDomain A₀ mS mP E m) :
    0 < lgtJacobiDiag A₀ mS mP E m i x := by
  obtain ⟨hr, hf, hE, hsin⟩ := (mem_lgtJacobiDomain_iff A₀ mS mP E m x).mp hx
  fin_cases i
  · exact div_pos hE (pow_pos hf 2)
  · exact div_pos (mul_pos hE (pow_pos hr 2)) hf
  · exact div_pos (mul_pos (mul_pos hE (pow_pos hr 2)) (sq_pos_of_ne_zero hsin)) hf

/-- Three-dimensional Riemannian Jacobi metric from Sec. 3. -/
def lgtJacobiMetric (A₀ mS mP E m : ℝ) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (EuclideanSpace ℝ (Fin 3))
      (fun x : lgtJacobiDomain A₀ mS mP E m ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
  diagRiemannianMetric (lgtJacobiDomain A₀ mS mP E m) (lgtJacobiDiag A₀ mS mP E m)
    (contDiffOn_lgtJacobiDiag A₀ mS mP E m) (lgtJacobiDiag_pos A₀ mS mP E m)

theorem lgtJacobiMetric_def (A₀ mS mP E m : ℝ) :
    lgtJacobiMetric A₀ mS mP E m =
      diagRiemannianMetric (lgtJacobiDomain A₀ mS mP E m) (lgtJacobiDiag A₀ mS mP E m)
        (contDiffOn_lgtJacobiDiag A₀ mS mP E m) (lgtJacobiDiag_pos A₀ mS mP E m) := by rfl

/-- Equatorial coordinate domain `(r, φ)` with `0 < r` and `0 < f(r)` for the 2D optical
metric (Sec. 4). -/
def lgtOpticalDomain (A₀ mS mP : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | 0 < x 0 ∧ 0 < lgtLapse A₀ mS mP (x 0)}
  is_open' := isOpen_setOf_coord_pos_and_pos 0 (lgtLapse A₀ mS mP)
    (contDiffOn_lgtLapse A₀ mS mP (s := Ioi 0) fun _ hr ↦ ne_of_gt hr).continuousOn

@[simp]
theorem mem_lgtOpticalDomain_iff (A₀ mS mP : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ lgtOpticalDomain A₀ mS mP ↔ 0 < x 0 ∧ 0 < lgtLapse A₀ mS mP (x 0) := by rfl

/-- Diagonal coefficients `(f(r)⁻², r² / f(r))` of the 2D optical metric (Sec. 4). -/
def lgtOpticalDiag (A₀ mS mP : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0, x => ((lgtLapse A₀ mS mP (x 0)) ^ 2)⁻¹
  | 1, x => (x 0) ^ 2 / lgtLapse A₀ mS mP (x 0)

@[simp] theorem lgtOpticalDiag_zero (A₀ mS mP : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lgtOpticalDiag A₀ mS mP 0 x = ((lgtLapse A₀ mS mP (x 0)) ^ 2)⁻¹ := by rfl
@[simp] theorem lgtOpticalDiag_one (A₀ mS mP : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lgtOpticalDiag A₀ mS mP 1 x = (x 0) ^ 2 / lgtLapse A₀ mS mP (x 0) := by rfl

theorem contDiffOn_lgtOpticalDiag (A₀ mS mP : ℝ) (i : Fin 2) :
    ContDiffOn ℝ ∞ (lgtOpticalDiag A₀ mS mP i) (lgtOpticalDomain A₀ mS mP) := by
  have hf : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ lgtLapse A₀ mS mP (x 0))
      (lgtOpticalDomain A₀ mS mP) :=
    (contDiffOn_lgtLapse A₀ mS mP (s := Ioi 0) fun _ hr ↦ ne_of_gt hr).comp
      (contDiff_coord 2 0).contDiffOn
      fun x hx ↦ ((mem_lgtOpticalDomain_iff A₀ mS mP x).mp hx).1
  have hfnz : ∀ x ∈ lgtOpticalDomain A₀ mS mP, lgtLapse A₀ mS mP (x 0) ≠ 0 := fun x hx ↦
    ((mem_lgtOpticalDomain_iff A₀ mS mP x).mp hx).2.ne'
  fin_cases i
  · exact (hf.pow 2).inv fun x hx ↦ pow_ne_zero 2 (hfnz x hx)
  · exact ((contDiff_coord 2 0).contDiffOn.pow 2).div hf hfnz

theorem lgtOpticalDiag_pos (A₀ mS mP : ℝ) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ lgtOpticalDomain A₀ mS mP) :
    0 < lgtOpticalDiag A₀ mS mP i x := by
  obtain ⟨hr, hf⟩ := (mem_lgtOpticalDomain_iff A₀ mS mP x).mp hx
  fin_cases i
  · exact inv_pos.mpr (pow_pos hf 2)
  · exact div_pos (pow_pos hr 2) hf

/-- Two-dimensional equatorial optical Riemannian metric `dt² = f(r)⁻² dr² + (r² / f(r)) dφ²`
from Sec. 4. -/
def lgtOpticalMetric (A₀ mS mP : ℝ) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun x : lgtOpticalDomain A₀ mS mP ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  diagRiemannianMetric (lgtOpticalDomain A₀ mS mP) (lgtOpticalDiag A₀ mS mP)
    (contDiffOn_lgtOpticalDiag A₀ mS mP) (lgtOpticalDiag_pos A₀ mS mP)

theorem lgtOpticalMetric_def (A₀ mS mP : ℝ) :
    lgtOpticalMetric A₀ mS mP =
      diagRiemannianMetric (lgtOpticalDomain A₀ mS mP) (lgtOpticalDiag A₀ mS mP)
        (contDiffOn_lgtOpticalDiag A₀ mS mP) (lgtOpticalDiag_pos A₀ mS mP) := by rfl

end CoordinateDomainsAndMetrics

end Papers.arxiv_2504_04331
