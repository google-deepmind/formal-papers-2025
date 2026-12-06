module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2509_08072.DensityGradientDecay

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth Compactly Supported Two-Bump Initial Data (`arXiv:2509.08072v1`)

Construction and weighted $C^1$ smallness estimates for the smooth compactly supported two-bump
initial distribution $f^0_{\varepsilon, \delta} \in C^\infty_c(\mathbb{R}^6)$ used to refute the
literal $(1 + t)^{-\alpha}$ scattering rate stated in Theorem 1.2.

## Main declarations

- `boxBump`, `bulkBump`, `probeRamp`, `probeBump`, `twoBumpData`: explicit $C^\infty_c$
  nonnegative two-bump initial data family.
- `probeBox`, `probeOuterBox`, `probeInnerBox`: coordinate cubes isolating the probe ramp region.
- `contDiff_twoBumpData`, `hasCompactSupport_twoBumpData`, `twoBumpData_support_subset`,
  `twoBumpData_eq_on_probeBox`, `exists_smallData_weights`, `bulkBump_mass_ge`: regularity,
  compact support, linear-ramp evaluation, mass lower bound, and `IsSmallInitialData 4` bounds.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
- Section 1.2 (Theorem 1.2), lines 233--243: counterexample initial data family.

## Formalization notes

Supports the formal counterexample in `ScatteringErrata.lean` refuting the literal
$(1 + t)^{-\alpha}$ scattering rate in Theorem 1.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Smooth Compactly Supported Two-Bump Initial Data -/

section TwoBumpInitialData

/-- Smooth 1D bump equal to `1` on `[a - r₁, a + r₁]`, supported in `(a - r₂, a + r₂)`, and
taking values in `[0, 1]`. -/
@[expose, nolint defsWithUnderscore] def boxBump (a r₁ r₂ u : ℝ) : ℝ :=
  Real.smoothTransition ((r₂ ^ 2 - (u - a) ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

lemma boxBump_def : boxBump = fun a r₁ r₂ u ↦
    Real.smoothTransition ((r₂ ^ 2 - (u - a) ^ 2) / (r₂ ^ 2 - r₁ ^ 2)) := rfl

@[simp, grind =] lemma boxBump_apply (a r₁ r₂ u : ℝ) :
    boxBump a r₁ r₂ u = Real.smoothTransition ((r₂ ^ 2 - (u - a) ^ 2) / (r₂ ^ 2 - r₁ ^ 2)) :=
  rfl

/-- Smooth 6D bulk bump supported in `[-1/4, 1/4]^6` and equal to `1` on `[-1/8, 1/8]^6`. -/
@[expose, nolint defsWithUnderscore] def bulkBump (x p : E3) : ℝ :=
  (∏ i : Fin 3, boxBump 0 (1 / 8) (1 / 4) (x i)) *
    (∏ i : Fin 3, boxBump 0 (1 / 8) (1 / 4) (p i))

lemma bulkBump_def : bulkBump = fun x p ↦
    (∏ i : Fin 3, boxBump 0 (1 / 8) (1 / 4) (x i)) *
      (∏ i : Fin 3, boxBump 0 (1 / 8) (1 / 4) (p i)) := rfl

@[simp, grind =] lemma bulkBump_apply (x p : E3) :
    bulkBump x p = (∏ i : Fin 3, boxBump 0 (1 / 8) (1 / 4) (x i)) *
      (∏ i : Fin 3, boxBump 0 (1 / 8) (1 / 4) (p i)) := rfl

/-- Nonnegative 1D linear ramp `(u + 1/4) * boxBump 0 (1/8) (1/4) u` matching `u + 1/4` on
`[-1/8, 1/8]` and vanishing outside `(-1/4, 1/4)`. -/
@[expose, nolint defsWithUnderscore] def probeRamp (u : ℝ) : ℝ :=
  (u + 1 / 4) * boxBump 0 (1 / 8) (1 / 4) u

lemma probeRamp_def : probeRamp = fun u ↦ (u + 1 / 4) * boxBump 0 (1 / 8) (1 / 4) u := rfl

@[simp, grind =] lemma probeRamp_apply (u : ℝ) :
    probeRamp u = (u + 1 / 4) * boxBump 0 (1 / 8) (1 / 4) u := rfl

/-- Smooth 6D probe bump supported in `[-1/4, 1/4]^3 × ([7/4, 9/4] × [-1/4, 1/4]^2)` and equal
to `x₀ + 1/4` on `[-1/8, 1/8]^3 × ([15/8, 17/8] × [-1/8, 1/8]^2)`. -/
@[expose, nolint defsWithUnderscore] def probeBump (x p : E3) : ℝ :=
  probeRamp (x 0) * boxBump 0 (1 / 8) (1 / 4) (x 1) * boxBump 0 (1 / 8) (1 / 4) (x 2) *
    boxBump 2 (1 / 8) (1 / 4) (p 0) * boxBump 0 (1 / 8) (1 / 4) (p 1) *
    boxBump 0 (1 / 8) (1 / 4) (p 2)

lemma probeBump_def : probeBump = fun x p ↦
    probeRamp (x 0) * boxBump 0 (1 / 8) (1 / 4) (x 1) * boxBump 0 (1 / 8) (1 / 4) (x 2) *
      boxBump 2 (1 / 8) (1 / 4) (p 0) * boxBump 0 (1 / 8) (1 / 4) (p 1) *
      boxBump 0 (1 / 8) (1 / 4) (p 2) := rfl

@[simp, grind =] lemma probeBump_apply (x p : E3) :
    probeBump x p = probeRamp (x 0) * boxBump 0 (1 / 8) (1 / 4) (x 1) *
      boxBump 0 (1 / 8) (1 / 4) (x 2) * boxBump 2 (1 / 8) (1 / 4) (p 0) *
      boxBump 0 (1 / 8) (1 / 4) (p 1) * boxBump 0 (1 / 8) (1 / 4) (p 2) := rfl

/-- Two-bump $C^\infty_c(\mathbb{R}^6)$ initial datum
$f^0_{\varepsilon, \delta}(x, p) = \varepsilon (\mathrm{bulkBump}(x, p) +
\delta\,\mathrm{probeBump}(x, p))$. -/
@[expose, nolint defsWithUnderscore] def twoBumpData (ε δ : ℝ) (x p : E3) : ℝ :=
  ε * (bulkBump x p + δ * probeBump x p)

lemma twoBumpData_def :
    twoBumpData = fun ε δ x p ↦ ε * (bulkBump x p + δ * probeBump x p) := rfl

@[simp, grind =] lemma twoBumpData_apply (ε δ : ℝ) (x p : E3) :
    twoBumpData ε δ x p = ε * (bulkBump x p + δ * probeBump x p) := rfl

/-- Plateau cube `[-1/8, 1/8]^3 × ([15/8, 17/8] × [-1/8, 1/8]^2)` where
`twoBumpData ε δ x p = ε * δ * (x 0 + 1 / 4)`. -/
@[expose, nolint defsWithUnderscore] def probeBox : Set (E3 × E3) :=
  { q | (∀ i : Fin 3, |q.1 i| ≤ 1 / 8) ∧ |q.2 0 - 2| ≤ 1 / 8 ∧
    |q.2 1| ≤ 1 / 8 ∧ |q.2 2| ≤ 1 / 8 }

/-- Outer support cube `[-1/4, 1/4]^3 × ([7/4, 9/4] × [-1/4, 1/4]^2)` containing
`Function.support (Function.uncurry probeBump)`. -/
@[expose, nolint defsWithUnderscore] def probeOuterBox : Set (E3 × E3) :=
  { q | (∀ i : Fin 3, |q.1 i| ≤ 1 / 4) ∧ |q.2 0 - 2| ≤ 1 / 4 ∧
    |q.2 1| ≤ 1 / 4 ∧ |q.2 2| ≤ 1 / 4 }

/-- Inner probe cube `[-1/16, 1/16]^3 × ([31/16, 33/16] × [-1/16, 1/16]^2)` inside `probeBox`. -/
@[expose, nolint defsWithUnderscore] def probeInnerBox : Set (E3 × E3) :=
  { q | (∀ i : Fin 3, |q.1 i| ≤ 1 / 16) ∧ |q.2 0 - 2| ≤ 1 / 16 ∧
    |q.2 1| ≤ 1 / 16 ∧ |q.2 2| ≤ 1 / 16 }

private lemma boxBump_nonneg (a r₁ r₂ u : ℝ) : 0 ≤ boxBump a r₁ r₂ u :=
  Real.smoothTransition.nonneg _

private lemma boxBump_eq_one {a r₁ r₂ u : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂)
    (hu : |u - a| ≤ r₁) : boxBump a r₁ r₂ u = 1 := by
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  have hsq : (u - a) ^ 2 ≤ r₁ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [boxBump_apply]
  exact Real.smoothTransition.one_of_one_le
    ((one_le_div hden).mpr (show r₂ ^ 2 - r₁ ^ 2 ≤ r₂ ^ 2 - (u - a) ^ 2 by linarith))

private lemma boxBump_eq_zero {a r₁ r₂ u : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂)
    (hu : r₂ ≤ |u - a|) : boxBump a r₁ r₂ u = 0 := by
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  have hsq : r₂ ^ 2 ≤ (u - a) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by linarith) hu 2
  rw [boxBump_apply]
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (show r₂ ^ 2 - (u - a) ^ 2 ≤ 0 by linarith) hden.le)

private lemma lt_of_boxBump_ne_zero {a r₁ r₂ u : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂)
    (h : boxBump a r₁ r₂ u ≠ 0) : |u - a| < r₂ := by
  by_contra hge
  exact h (boxBump_eq_zero hr₁ hr (not_lt.mp hge))

private lemma contDiff_boxBump (a r₁ r₂ : ℝ) : ContDiff ℝ ∞ (boxBump a r₁ r₂) := by
  rw [boxBump_def]
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2))).div_const _)

private lemma probeRamp_nonneg (u : ℝ) : 0 ≤ probeRamp u := by
  rcases le_or_gt u (-(1 / 4 : ℝ)) with hu | hu
  · rw [probeRamp_apply,
      boxBump_eq_zero (by norm_num) (by norm_num)
        (by rw [sub_zero, abs_of_nonpos (by linarith)]; linarith),
      mul_zero]
  · rw [probeRamp_apply]
    exact mul_nonneg (by linarith) (boxBump_nonneg _ _ _ _)

private lemma probeRamp_eq_of_abs_le {u : ℝ} (hu : |u| ≤ 1 / 8) :
    probeRamp u = u + 1 / 4 := by
  rw [probeRamp_apply, boxBump_eq_one (by norm_num) (by norm_num) (by simpa using hu), mul_one]

private lemma lt_of_probeRamp_ne_zero {u : ℝ} (h : probeRamp u ≠ 0) : |u| < 1 / 4 := by
  rw [probeRamp_apply] at h
  simpa using lt_of_boxBump_ne_zero (by norm_num) (by norm_num) (right_ne_zero_of_mul h)

private lemma contDiff_probeRamp : ContDiff ℝ ∞ probeRamp := by
  rw [probeRamp_def]
  exact (contDiff_id.add contDiff_const).mul (contDiff_boxBump _ _ _)

/-- Nonnegativity of `bulkBump`. -/
lemma bulkBump_nonneg (x p : E3) : 0 ≤ bulkBump x p :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ boxBump_nonneg _ _ _ _)
    (Finset.prod_nonneg fun _ _ ↦ boxBump_nonneg _ _ _ _)

private lemma probeBump_nonneg (x p : E3) : 0 ≤ probeBump x p :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (probeRamp_nonneg _)
    (boxBump_nonneg _ _ _ _)) (boxBump_nonneg _ _ _ _)) (boxBump_nonneg _ _ _ _))
    (boxBump_nonneg _ _ _ _)) (boxBump_nonneg _ _ _ _)

private lemma contDiff_coord_fst (i : Fin 3) :
    ContDiff ℝ ∞ (fun q : E3 × E3 ↦ q.1 i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ E3 E3)).contDiff

private lemma contDiff_coord_snd (i : Fin 3) :
    ContDiff ℝ ∞ (fun q : E3 × E3 ↦ q.2 i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ E3 E3)).contDiff

private lemma contDiff_bulkBump : ContDiff ℝ ∞ (Function.uncurry bulkBump) := by
  change ContDiff ℝ ∞ (fun q : E3 × E3 ↦
    (∏ i : Fin 3, boxBump 0 (1 / 8) (1 / 4) (q.1 i)) *
      (∏ i : Fin 3, boxBump 0 (1 / 8) (1 / 4) (q.2 i)))
  simp only [Fin.prod_univ_three]
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ (fun q : E3 × E3 ↦ boxBump 0 (1 / 8) (1 / 4) (q.1 i)) :=
    fun i ↦ (contDiff_boxBump 0 (1 / 8) (1 / 4)).comp (contDiff_coord_fst i)
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun q : E3 × E3 ↦ boxBump 0 (1 / 8) (1 / 4) (q.2 i)) :=
    fun i ↦ (contDiff_boxBump 0 (1 / 8) (1 / 4)).comp (contDiff_coord_snd i)
  exact (((hx 0).mul (hx 1)).mul (hx 2)).mul (((hp 0).mul (hp 1)).mul (hp 2))

private lemma contDiff_probeBump : ContDiff ℝ ∞ (Function.uncurry probeBump) := by
  change ContDiff ℝ ∞ (fun q : E3 × E3 ↦
    probeRamp (q.1 0) * boxBump 0 (1 / 8) (1 / 4) (q.1 1) *
      boxBump 0 (1 / 8) (1 / 4) (q.1 2) * boxBump 2 (1 / 8) (1 / 4) (q.2 0) *
      boxBump 0 (1 / 8) (1 / 4) (q.2 1) * boxBump 0 (1 / 8) (1 / 4) (q.2 2))
  exact (((((contDiff_probeRamp.comp (contDiff_coord_fst 0)).mul
      ((contDiff_boxBump 0 (1 / 8) (1 / 4)).comp (contDiff_coord_fst 1))).mul
      ((contDiff_boxBump 0 (1 / 8) (1 / 4)).comp (contDiff_coord_fst 2))).mul
      ((contDiff_boxBump 2 (1 / 8) (1 / 4)).comp (contDiff_coord_snd 0))).mul
      ((contDiff_boxBump 0 (1 / 8) (1 / 4)).comp (contDiff_coord_snd 1))).mul
    ((contDiff_boxBump 0 (1 / 8) (1 / 4)).comp (contDiff_coord_snd 2))

/-- Smoothness (`ContDiff ℝ ∞`) of `Function.uncurry (twoBumpData ε δ)`. -/
lemma contDiff_twoBumpData (ε δ : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (twoBumpData ε δ)) := by
  change ContDiff ℝ ∞ (fun q : E3 × E3 ↦
    ε * (Function.uncurry bulkBump q + δ * Function.uncurry probeBump q))
  exact contDiff_const.mul (contDiff_bulkBump.add (contDiff_const.mul contDiff_probeBump))

private lemma norm_le_seven_sixteenths_of_abs_le_quarter {x : E3}
    (hx : ∀ i : Fin 3, |x i| ≤ 1 / 4) : ‖x‖ ≤ 7 / 16 := by
  have hsq : ‖x‖ ^ 2 ≤ (7 / 16 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 : (x 0) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx 0) 2
    have h1 : (x 1) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx 1) 2
    have h2 : (x 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx 2) 2
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [show 3 * (1 / 4 : ℝ) ^ 2 ≤ (7 / 16 : ℝ) ^ 2 by norm_num]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq

/-- Support bounds for `bulkBump`: nonvanishing at `(x, p)` forces `|x_i| < 1/4`, `|p_i| < 1/4`,
`‖x‖ ≤ 7/16`, and `‖p‖ ≤ 7/16`. -/
lemma bulkBump_support_bounds {x p : E3} (h : bulkBump x p ≠ 0) :
    (∀ i : Fin 3, |x i| < 1 / 4) ∧ (∀ i : Fin 3, |p i| < 1 / 4) ∧
      ‖x‖ ≤ 7 / 16 ∧ ‖p‖ ≤ 7 / 16 := by
  rw [bulkBump_apply] at h
  have hx0 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul h)
  have hp0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h)
  have hx : ∀ i : Fin 3, |x i| < 1 / 4 := fun i ↦ by
    simpa using lt_of_boxBump_ne_zero (by norm_num) (by norm_num) (hx0 i (Finset.mem_univ i))
  have hp : ∀ i : Fin 3, |p i| < 1 / 4 := fun i ↦ by
    simpa using lt_of_boxBump_ne_zero (by norm_num) (by norm_num) (hp0 i (Finset.mem_univ i))
  exact ⟨hx, hp, norm_le_seven_sixteenths_of_abs_le_quarter (fun i ↦ (hx i).le),
    norm_le_seven_sixteenths_of_abs_le_quarter (fun i ↦ (hp i).le)⟩

private lemma bulkBump_eq_one_of_le {x p : E3}
    (hx : ∀ i : Fin 3, |x i| ≤ 1 / 8) (hp : ∀ i : Fin 3, |p i| ≤ 1 / 8) :
    bulkBump x p = 1 := by
  rw [bulkBump_apply]
  have h1 : ∏ i : Fin 3, boxBump 0 (1 / 8) (1 / 4) (x i) = 1 :=
    Finset.prod_eq_one fun i _ ↦ boxBump_eq_one (by norm_num) (by norm_num) (by simpa using hx i)
  have h2 : ∏ i : Fin 3, boxBump 0 (1 / 8) (1 / 4) (p i) = 1 :=
    Finset.prod_eq_one fun i _ ↦ boxBump_eq_one (by norm_num) (by norm_num) (by simpa using hp i)
  rw [h1, h2, mul_one]

/-- Inclusion `probeInnerBox ⊆ probeBox`. -/
lemma probeInnerBox_subset_probeBox : probeInnerBox ⊆ probeBox := fun _ hq ↦
  ⟨fun i ↦ (hq.1 i).trans (by norm_num), hq.2.1.trans (by norm_num),
    hq.2.2.1.trans (by norm_num), hq.2.2.2.trans (by norm_num)⟩

/-- Inclusion `probeBox ⊆ probeOuterBox`. -/
lemma probeBox_subset_probeOuterBox : probeBox ⊆ probeOuterBox := fun _ hq ↦
  ⟨fun i ↦ (hq.1 i).trans (by norm_num), hq.2.1.trans (by norm_num),
    hq.2.2.1.trans (by norm_num), hq.2.2.2.trans (by norm_num)⟩

private lemma bulkBump_eq_zero_of_p0_ge {x p : E3} (hp0 : 1 / 4 ≤ p 0) :
    bulkBump x p = 0 := by
  simp only [bulkBump_apply, Fin.prod_univ_three]
  have hb0 : boxBump 0 (1 / 8) (1 / 4) (p 0) = 0 :=
    boxBump_eq_zero (by norm_num) (by norm_num)
      (by rw [sub_zero, abs_of_nonneg (by linarith)]; linarith)
  rw [hb0]; ring

/-- Nonvanishing of `probeBump x p` implies `(x, p) ∈ probeOuterBox`. -/
lemma probeBump_support_bounds {x p : E3} (h : probeBump x p ≠ 0) :
    (x, p) ∈ probeOuterBox := by
  rw [probeBump_apply] at h
  have h1 := left_ne_zero_of_mul h
  have h2 := left_ne_zero_of_mul h1
  have h3 := left_ne_zero_of_mul h2
  have h4 := left_ne_zero_of_mul h3
  have h5 := left_ne_zero_of_mul h4
  have hx0 := lt_of_probeRamp_ne_zero h5
  have hx1 : |x 1| < 1 / 4 := by
    simpa using lt_of_boxBump_ne_zero (by norm_num) (by norm_num) (right_ne_zero_of_mul h4)
  have hx2 : |x 2| < 1 / 4 := by
    simpa using lt_of_boxBump_ne_zero (by norm_num) (by norm_num) (right_ne_zero_of_mul h3)
  have hp0 := lt_of_boxBump_ne_zero (by norm_num) (by norm_num) (right_ne_zero_of_mul h2)
  have hp1 : |p 1| < 1 / 4 := by
    simpa using lt_of_boxBump_ne_zero (by norm_num) (by norm_num) (right_ne_zero_of_mul h1)
  have hp2 : |p 2| < 1 / 4 := by
    simpa using lt_of_boxBump_ne_zero (by norm_num) (by norm_num) (right_ne_zero_of_mul h)
  refine ⟨fun i ↦ ?_, hp0.le, hp1.le, hp2.le⟩
  fin_cases i
  · exact hx0.le
  · exact hx1.le
  · exact hx2.le

/-- Exact linear-ramp evaluation of `twoBumpData ε δ` on `probeBox`. -/
lemma twoBumpData_eq_on_probeBox {ε δ : ℝ} {q : E3 × E3} (hq : q ∈ probeBox) :
    twoBumpData ε δ q.1 q.2 = ε * δ * (q.1 0 + 1 / 4) := by
  have hp0 : 1 / 4 ≤ q.2 0 := by linarith [(abs_le.mp hq.2.1).1]
  have hbulk : bulkBump q.1 q.2 = 0 := bulkBump_eq_zero_of_p0_ge hp0
  have hprobe : probeBump q.1 q.2 = q.1 0 + 1 / 4 := by
    rw [probeBump_apply, probeRamp_eq_of_abs_le (hq.1 0),
      boxBump_eq_one (by norm_num) (by norm_num) (by simpa using hq.1 1),
      boxBump_eq_one (by norm_num) (by norm_num) (by simpa using hq.1 2),
      boxBump_eq_one (by norm_num) (by norm_num) hq.2.1,
      boxBump_eq_one (by norm_num) (by norm_num) (by simpa using hq.2.2.1),
      boxBump_eq_one (by norm_num) (by norm_num) (by simpa using hq.2.2.2)]
    ring
  rw [twoBumpData_apply, hbulk, hprobe, zero_add]; ring

/-- Phase-space norm and velocity-component bounds on `probeOuterBox`. -/
lemma norm_probeOuterBox_le {q : E3 × E3} (hq : q ∈ probeOuterBox) :
    ‖q.1‖ ≤ 7 / 16 ∧ ‖q.2‖ ≤ 23 / 10 ∧ 7 / 4 ≤ q.2 0 := by
  have hx : ‖q.1‖ ≤ 7 / 16 := norm_le_seven_sixteenths_of_abs_le_quarter hq.1
  have hp : ‖q.2‖ ≤ 23 / 10 := by
    have hsq : ‖q.2‖ ^ 2 ≤ (23 / 10 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have hp0_abs : |q.2 0| ≤ 9 / 4 := by
        rcases abs_le.mp hq.2.1 with ⟨hl, hr⟩; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h0 : (q.2 0) ^ 2 ≤ (9 / 4 : ℝ) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp0_abs 2
      have h1 : (q.2 1) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hq.2.2.1 2
      have h2 : (q.2 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hq.2.2.2 2
      linarith [show (9 / 4 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2 ≤
        (23 / 10 : ℝ) ^ 2 by norm_num]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
  exact ⟨hx, hp, by linarith [(abs_le.mp hq.2.1).1]⟩

/-- Support inclusion `Function.support (Function.uncurry (twoBumpData ε δ)) ⊆ closedBall 0 3`. -/
lemma twoBumpData_support_subset {ε δ : ℝ} :
    Function.support (Function.uncurry (twoBumpData ε δ)) ⊆ Metric.closedBall (0 : E3 × E3) 3 := by
  intro q hq
  rw [Function.mem_support] at hq
  have hnz : bulkBump q.1 q.2 ≠ 0 ∨ probeBump q.1 q.2 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hq (by dsimp only [Function.uncurry]; rw [twoBumpData_apply, hboth.1, hboth.2]; ring)
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  rcases hnz with hb | hp
  · obtain ⟨_, _, hx, hp⟩ := bulkBump_support_bounds hb
    exact max_le (hx.trans (by norm_num)) (hp.trans (by norm_num))
  · obtain ⟨hx, hp, _⟩ := norm_probeOuterBox_le (probeBump_support_bounds hp)
    exact max_le (hx.trans (by norm_num)) (hp.trans (by norm_num))

/-- Compact support of `Function.uncurry (twoBumpData ε δ)`. -/
lemma hasCompactSupport_twoBumpData (ε δ : ℝ) :
    HasCompactSupport (Function.uncurry (twoBumpData ε δ)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3 × E3) 3)
    twoBumpData_support_subset

/-- Points within phase-space norm distance `1/16` of `probeInnerBox` lie in `probeBox`. -/
lemma probeBox_of_dist_probeInnerBox {q w : E3 × E3} (hq : q ∈ probeInnerBox)
    (hw : ‖w - q‖ ≤ 1 / 16) : w ∈ probeBox := by
  have hfst : ∀ i : Fin 3, |w.1 i - q.1 i| ≤ 1 / 16 := fun i ↦ by
    have hc : |w.1 i - q.1 i| ≤ ‖w.1 - q.1‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (w.1 - q.1) i
    exact hc.trans ((norm_fst_le (w - q)).trans hw)
  have hsnd : ∀ i : Fin 3, |w.2 i - q.2 i| ≤ 1 / 16 := fun i ↦ by
    have hc : |w.2 i - q.2 i| ≤ ‖w.2 - q.2‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (w.2 - q.2) i
    exact hc.trans ((norm_snd_le (w - q)).trans hw)
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
  · calc |w.1 i| = |(w.1 i - q.1 i) + q.1 i| := by ring_nf
      _ ≤ |w.1 i - q.1 i| + |q.1 i| := abs_add_le _ _
      _ ≤ 1 / 16 + 1 / 16 := add_le_add (hfst i) (hq.1 i)
      _ = 1 / 8 := by norm_num
  · calc |w.2 0 - 2| = |(w.2 0 - q.2 0) + (q.2 0 - 2)| := by ring_nf
      _ ≤ |w.2 0 - q.2 0| + |q.2 0 - 2| := abs_add_le _ _
      _ ≤ 1 / 16 + 1 / 16 := add_le_add (hsnd 0) hq.2.1
      _ = 1 / 8 := by norm_num
  · calc |w.2 1| = |(w.2 1 - q.2 1) + q.2 1| := by ring_nf
      _ ≤ |w.2 1 - q.2 1| + |q.2 1| := abs_add_le _ _
      _ ≤ 1 / 16 + 1 / 16 := add_le_add (hsnd 1) hq.2.2.1
      _ = 1 / 8 := by norm_num
  · calc |w.2 2| = |(w.2 2 - q.2 2) + q.2 2| := by ring_nf
      _ ≤ |w.2 2 - q.2 2| + |q.2 2| := abs_add_le _ _
      _ ≤ 1 / 16 + 1 / 16 := add_le_add (hsnd 2) hq.2.2.2
      _ = 1 / 8 := by norm_num

private lemma volume_box_E3 (a b : Fin 3 → ℝ) :
    volume { x : E3 | ∀ i : Fin 3, a i ≤ x i ∧ x i ≤ b i } =
      ∏ i : Fin 3, ENNReal.ofReal (b i - a i) := by
  let e : E3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hpre : { x : E3 | ∀ i : Fin 3, a i ≤ x i ∧ x i ≤ b i } = e ⁻¹' Set.Icc a b := by
    ext x
    simp only [e, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def,
      MeasurableEquiv.coe_toLp_symm]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1 i, h.2 i⟩⟩
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  rw [hpre, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]

private lemma measurableSet_box_E3 (a b : Fin 3 → ℝ) :
    MeasurableSet { x : E3 | ∀ i : Fin 3, a i ≤ x i ∧ x i ≤ b i } := by
  let e : E3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hpre : { x : E3 | ∀ i : Fin 3, a i ≤ x i ∧ x i ≤ b i } = e ⁻¹' Set.Icc a b := by
    ext x
    simp only [e, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def,
      MeasurableEquiv.coe_toLp_symm]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1 i, h.2 i⟩⟩
  rw [hpre]; exact measurableSet_Icc.preimage e.measurable

private lemma volume_real_prod_box_E3 (ax bx ap bp : Fin 3 → ℝ) (hx : ax ≤ bx) (hp : ap ≤ bp) :
    volume.real ({ x : E3 | ∀ i : Fin 3, ax i ≤ x i ∧ x i ≤ bx i } ×ˢ
        { p : E3 | ∀ i : Fin 3, ap i ≤ p i ∧ p i ≤ bp i }) =
      (∏ i : Fin 3, (bx i - ax i)) * (∏ i : Fin 3, (bp i - ap i)) := by
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, volume_box_E3 ax bx,
    volume_box_E3 ap bp, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (sub_nonneg.mpr ?_)
  · exact hx i
  · exact hp i

/-- Total phase-space mass lower bound `(1 / 4) ^ 6 ≤ ∫ q, bulkBump q.1 q.2`. -/
lemma bulkBump_mass_ge :
    (1 / 4 : ℝ) ^ 6 ≤ ∫ q : E3 × E3, bulkBump q.1 q.2 := by
  let S : Set (E3 × E3) :=
    { x : E3 | ∀ i : Fin 3, -(1 / 8 : ℝ) ≤ x i ∧ x i ≤ 1 / 8 } ×ˢ
      { p : E3 | ∀ i : Fin 3, -(1 / 8 : ℝ) ≤ p i ∧ p i ≤ 1 / 8 }
  have hS_meas : MeasurableSet S := (measurableSet_box_E3 _ _).prod (measurableSet_box_E3 _ _)
  have hS_vol : volume.real S = (1 / 4 : ℝ) ^ 6 := by
    rw [volume_real_prod_box_E3 _ _ _ _ (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)]
    norm_num
  have hint : Integrable (Function.uncurry bulkBump) volume :=
    contDiff_bulkBump.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3 × E3) 3)
        fun q hq ↦ by
          rw [Function.mem_support] at hq
          obtain ⟨_, _, hx, hp⟩ := bulkBump_support_bounds hq
          rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
          exact max_le (hx.trans (by norm_num)) (hp.trans (by norm_num)))
  have hS_lt : volume S < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod,
      volume_box_E3 (fun _ ↦ -(1 / 8 : ℝ)) (fun _ ↦ (1 / 8 : ℝ))]
    exact ENNReal.mul_lt_top (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)
      (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)
  calc (1 / 4 : ℝ) ^ 6 = volume.real S := hS_vol.symm
    _ = ∫ _ in S, (1 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ q in S, bulkBump q.1 q.2 := setIntegral_mono_on
          (integrableOn_const hS_lt.ne) hint.integrableOn hS_meas fun q hq ↦ by
            have h1 : ∀ i, |q.1 i| ≤ 1 / 8 := fun i ↦ abs_le.mpr (hq.1 i)
            have h2 : ∀ i, |q.2 i| ≤ 1 / 8 := fun i ↦ abs_le.mpr (hq.2 i)
            rw [bulkBump_eq_one_of_le h1 h2]
    _ ≤ ∫ q : E3 × E3, bulkBump q.1 q.2 :=
          setIntegral_le_integral hint (ae_of_all _ fun q ↦ bulkBump_nonneg q.1 q.2)

private lemma probeInnerBox_eq_prod_box :
    probeInnerBox =
      { x : E3 | ∀ i : Fin 3, -(1 / 16 : ℝ) ≤ x i ∧ x i ≤ 1 / 16 } ×ˢ
        { p : E3 | ∀ i : Fin 3,
          (if i = 0 then (2 - 1 / 16 : ℝ) else -(1 / 16)) ≤ p i ∧
            p i ≤ (if i = 0 then (2 + 1 / 16 : ℝ) else 1 / 16) } := by
  ext ⟨x, p⟩
  simp only [probeInnerBox, Set.mem_ofPred_eq, Set.mem_prod, abs_le]
  constructor
  · rintro ⟨hx, hp0, hp1, hp2⟩
    refine ⟨hx, fun i ↦ ?_⟩
    fin_cases i <;> simp <;> constructor <;> linarith
  · rintro ⟨hx, hp⟩
    have hp0 := hp 0
    have hp1 := hp 1
    have hp2 := hp 2
    simp only [↓reduceIte, Fin.isValue] at hp0 hp1 hp2
    exact ⟨hx, ⟨by linarith, by linarith⟩, by simpa using hp1, by simpa using hp2⟩

/-- Measurability of `probeInnerBox`. -/
lemma measurableSet_probeInnerBox : MeasurableSet probeInnerBox := by
  rw [probeInnerBox_eq_prod_box]
  exact (measurableSet_box_E3 _ _).prod (measurableSet_box_E3 _ _)

/-- Exact Lebesgue volume `(1 / 8) ^ 6` of `probeInnerBox`. -/
lemma volume_real_probeInnerBox : volume.real probeInnerBox = (1 / 8 : ℝ) ^ 6 := by
  rw [probeInnerBox_eq_prod_box, volume_real_prod_box_E3 _ _ _ _
    (fun _ ↦ by norm_num) (fun i ↦ by fin_cases i <;> norm_num)]
  simp [Fin.prod_univ_three]
  norm_num

/-- Finiteness of the Lebesgue measure of `probeInnerBox`. -/
lemma probeInnerBox_measure_ne_top : volume probeInnerBox ≠ ⊤ := by
  rw [probeInnerBox_eq_prod_box, Measure.volume_eq_prod, Measure.prod_prod,
    volume_box_E3, volume_box_E3]
  exact (ENNReal.mul_lt_top (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)
    (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)).ne

private lemma exists_weighted_bound_on_ball (g : E3 × E3 → ℝ) (hg_cd : ContDiff ℝ ∞ g)
    (hg_supp : Function.support g ⊆ Metric.closedBall (0 : E3 × E3) 3) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket p ^ 8 * |g (x, p)| +
        TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket p ^ 9 *
          ‖fderiv ℝ g (x, p)‖ ≤ M := by
  let W : E3 × E3 → ℝ := fun q ↦
    TauCeti.PDE.japaneseBracket q.1 ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket q.2 ^ 8 * |g q| +
      TauCeti.PDE.japaneseBracket q.1 ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket q.2 ^ 9 *
        ‖fderiv ℝ g q‖
  have hjb : Continuous (TauCeti.PDE.japaneseBracket : E3 → ℝ) :=
    TauCeti.PDE.contDiff_japaneseBracket.continuous
  have hjb_pow : ∀ k : ℕ, Continuous (fun q : E3 × E3 ↦
      TauCeti.PDE.japaneseBracket q.1 ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket q.2 ^ k) :=
    fun k ↦ ((hjb.comp continuous_fst).rpow_const
      (fun _ ↦ Or.inl (TauCeti.PDE.japaneseBracket_pos _).ne')).mul
      ((hjb.comp continuous_snd).pow k)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3 × E3) 3).exists_bound_of_continuousOn
    (((hjb_pow 8).mul hg_cd.continuous.abs).add
      ((hjb_pow 9).mul (hg_cd.continuous_fderiv (by simp)).norm)).continuousOn
  have htsupp : tsupport g ⊆ Metric.closedBall (0 : E3 × E3) 3 :=
    closure_minimal hg_supp Metric.isClosed_closedBall
  refine ⟨max M 1, le_max_right _ _, fun x p ↦ ?_⟩
  by_cases hq : (x, p) ∈ Metric.closedBall (0 : E3 × E3) 3
  · exact (le_abs_self _).trans ((hM (x, p) hq).trans (le_max_left _ _))
  · have hg0 : g (x, p) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hq (htsupp h)
    have hfd0 : fderiv ℝ g (x, p) = 0 := by
      by_contra hne
      exact hq (htsupp (support_fderiv_subset ℝ (Function.mem_support.mpr hne)))
    change W (x, p) ≤ max M 1
    simp [W, hg0, hfd0]

/-- Existence of finite weighted $C^1$ norm constants `M_bulk, M_probe ≥ 1` yielding
`IsSmallInitialData 4` simultaneously for `ε * bulkBump`, `ε * δ * probeBump`, and
`twoBumpData ε δ`. -/
lemma exists_smallData_weights :
    ∃ M_bulk M_probe : ℝ, 1 ≤ M_bulk ∧ 1 ≤ M_probe ∧
      (∀ {ε : ℝ}, 0 ≤ ε → IsSmallInitialData 4 (ε * M_bulk) (fun x p ↦ ε * bulkBump x p)) ∧
      (∀ {ε δ : ℝ}, 0 ≤ ε → 0 ≤ δ →
        IsSmallInitialData 4 (ε * δ * M_probe) (fun x p ↦ ε * δ * probeBump x p)) ∧
      (∀ {ε δ : ℝ}, 0 ≤ ε → 0 ≤ δ →
        IsSmallInitialData 4 (ε * (M_bulk + δ * M_probe)) (twoBumpData ε δ)) := by
  obtain ⟨M_b, hMb1, hMb⟩ := exists_weighted_bound_on_ball (Function.uncurry bulkBump)
    contDiff_bulkBump fun q hq ↦ by
      rw [Function.mem_support] at hq
      obtain ⟨_, _, hx, hp⟩ := bulkBump_support_bounds hq
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (hx.trans (by norm_num)) (hp.trans (by norm_num))
  obtain ⟨M_p, hMp1, hMp⟩ := exists_weighted_bound_on_ball (Function.uncurry probeBump)
    contDiff_probeBump fun q hq ↦ by
      rw [Function.mem_support] at hq
      obtain ⟨hx, hp, _⟩ := norm_probeOuterBox_le (probeBump_support_bounds hq)
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (hx.trans (by norm_num)) (hp.trans (by norm_num))
  refine ⟨M_b, M_p, hMb1, hMp1, ?_, ?_, ?_⟩
  · intro ε hε
    refine ⟨(contDiff_const.mul contDiff_bulkBump).of_le (by simp),
      fun x p ↦ mul_nonneg hε (bulkBump_nonneg x p), fun x p ↦ ?_⟩
    have hfd : fderiv ℝ (fun q : E3 × E3 ↦ ε * bulkBump q.1 q.2) (x, p) =
        ε • fderiv ℝ (Function.uncurry bulkBump) (x, p) :=
      ((contDiff_bulkBump.differentiable (by simp) (x, p)).hasFDerivAt.const_smul ε).fderiv
    rw [show Function.uncurry (fun x p ↦ ε * bulkBump x p) =
        fun q : E3 × E3 ↦ ε * bulkBump q.1 q.2 from rfl,
      hfd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε, abs_mul, abs_of_nonneg hε]
    calc _ = ε * (TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket p ^ 8 *
          |bulkBump x p| + TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) *
          TauCeti.PDE.japaneseBracket p ^ 9 * ‖fderiv ℝ (Function.uncurry bulkBump) (x, p)‖) := by
          ring
      _ ≤ ε * M_b := mul_le_mul_of_nonneg_left (hMb x p) hε
  · intro ε δ hε hδ
    refine ⟨(contDiff_const.mul contDiff_probeBump).of_le (by simp),
      fun x p ↦ mul_nonneg (mul_nonneg hε hδ) (probeBump_nonneg x p), fun x p ↦ ?_⟩
    have hfd : fderiv ℝ (fun q : E3 × E3 ↦ ε * δ * probeBump q.1 q.2) (x, p) =
        (ε * δ) • fderiv ℝ (Function.uncurry probeBump) (x, p) :=
      ((contDiff_probeBump.differentiable (by simp) (x, p)).hasFDerivAt.const_smul
        (ε * δ)).fderiv
    rw [show Function.uncurry (fun x p ↦ ε * δ * probeBump x p) =
        fun q : E3 × E3 ↦ ε * δ * probeBump q.1 q.2 from rfl,
      hfd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hε hδ), abs_mul,
      abs_of_nonneg (mul_nonneg hε hδ)]
    calc _ = ε * δ * (TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) *
          TauCeti.PDE.japaneseBracket p ^ 8 * |probeBump x p| +
          TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket p ^ 9 *
          ‖fderiv ℝ (Function.uncurry probeBump) (x, p)‖) := by
          ring
      _ ≤ ε * δ * M_p := mul_le_mul_of_nonneg_left (hMp x p) (mul_nonneg hε hδ)
  · intro ε δ hε hδ
    refine ⟨(contDiff_twoBumpData ε δ).of_le (by simp),
      fun x p ↦ mul_nonneg hε
        (add_nonneg (bulkBump_nonneg x p) (mul_nonneg hδ (probeBump_nonneg x p))),
      fun x p ↦ ?_⟩
    have hfd : fderiv ℝ (Function.uncurry (twoBumpData ε δ)) (x, p) =
        ε • (fderiv ℝ (Function.uncurry bulkBump) (x, p) +
          δ • fderiv ℝ (Function.uncurry probeBump) (x, p)) := by
      have hd1 := (contDiff_bulkBump.differentiable (by simp) (x, p)).hasFDerivAt
      have hd2 := (contDiff_probeBump.differentiable (by simp) (x, p)).hasFDerivAt.const_smul δ
      exact ((hd1.add hd2).const_smul ε).fderiv
    have hnorm_fd : ‖fderiv ℝ (Function.uncurry (twoBumpData ε δ)) (x, p)‖ ≤
        ε * (‖fderiv ℝ (Function.uncurry bulkBump) (x, p)‖ +
          δ * ‖fderiv ℝ (Function.uncurry probeBump) (x, p)‖) := by
      rw [hfd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]))) hε
    have habs : |twoBumpData ε δ x p| ≤ ε * (|bulkBump x p| + δ * |probeBump x p|) := by
      rw [twoBumpData_apply, abs_of_nonneg (mul_nonneg hε (add_nonneg (bulkBump_nonneg x p)
        (mul_nonneg hδ (probeBump_nonneg x p)))), abs_of_nonneg (bulkBump_nonneg x p),
        abs_of_nonneg (probeBump_nonneg x p)]
    have hjb_x : 0 ≤ TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) :=
      Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg _) _
    have hjb_p8 : 0 ≤ TauCeti.PDE.japaneseBracket p ^ 8 :=
      pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg _) _
    have hjb_p9 : 0 ≤ TauCeti.PDE.japaneseBracket p ^ 9 :=
      pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg _) _
    calc TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket p ^ 8 *
          |twoBumpData ε δ x p| + TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) *
          TauCeti.PDE.japaneseBracket p ^ 9 *
          ‖fderiv ℝ (Function.uncurry (twoBumpData ε δ)) (x, p)‖
        ≤ TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket p ^ 8 *
            (ε * (|bulkBump x p| + δ * |probeBump x p|)) +
          TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket p ^ 9 *
            (ε * (‖fderiv ℝ (Function.uncurry bulkBump) (x, p)‖ +
              δ * ‖fderiv ℝ (Function.uncurry probeBump) (x, p)‖)) := by gcongr
      _ = ε * ((TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket p ^ 8 *
              |bulkBump x p| + TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) *
              TauCeti.PDE.japaneseBracket p ^ 9 * ‖fderiv ℝ (Function.uncurry bulkBump) (x, p)‖) +
            δ * (TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket p ^ 8 *
              |probeBump x p| + TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) *
              TauCeti.PDE.japaneseBracket p ^ 9 *
              ‖fderiv ℝ (Function.uncurry probeBump) (x, p)‖)) := by ring
      _ ≤ ε * (M_b + δ * M_p) :=
          mul_le_mul_of_nonneg_left (add_le_add (hMb x p) (mul_le_mul_of_nonneg_left (hMp x p) hδ))
            hε

/-- Global $L^1(\mathbb{R}^6)$ integrability for `IsSmallInitialData s η g` when `3 < s`. -/
lemma integrable_isSmallInitialData {s η : ℝ} (hs : 3 < s) {g : E3 → E3 → ℝ}
    (hg : IsSmallInitialData s η g) : Integrable (Function.uncurry g) volume :=
  (integral_le_jb_prod_five (η := η) hs hg.contDiff.continuous.aestronglyMeasurable
    fun q ↦ by
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
      exact (hg.abs_le q.1 q.2).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket q.2)
          (by norm_num : (-8 : ℝ) ≤ -5))
        (mul_nonneg hg.nonneg
          (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.1) _))).trans_eq (by ring))).1

end TwoBumpInitialData

end Papers.arxiv_2509_08072
