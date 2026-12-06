module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Tro, Ian Grooms, Keith Julien,
   "Asymptotic approximations for convection onset with Ekman pumping at low wavenumbers",
   arXiv:2501.01543 (v1), https://arxiv.org/abs/2501.01543v1, DOI:
   https://doi.org/10.1017/jfm.2024.1207. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem Formulation, Rescaled Linear System, and Interval ODE Uniqueness

Formalizes Section 2 and the rescaled Composite Quasi-Geostrophic
(CQG) linear stability system at the start of Section 3 of Tro,
Grooms, and Julien (`arXiv:2501.01543v1`), together with reusable uniqueness lemmas for
constant-coefficient differential equations on `[0, 1]`.

## Main declarations

* `Papers.arxiv_2501_01543.ekmanNumber`, `Papers.arxiv_2501_01543.reducedRayleigh`:
  dimensionless parameter relations `E = ε ^ 3` and `Ra_tilde = Ra * E ^ (4 / 3)` (Eq. (2.1)).
* `Papers.arxiv_2501_01543.IsCQGPumpingMode`, `Papers.arxiv_2501_01543.IsRescaledCQGMode`:
  marginal-stability (`s = 0`) normal-mode linear system for the CQG model with Ekman pumping
  boundary conditions (Eqs. (2.5)–(2.6)) and its rescaled form under
  `ψ = k_⊥ ^ (-2) * ε ^ (-1/2) * ψ_check` (Eqs. (3.1)–(3.2)), with equivalence
  `isCQGPumpingMode_iff_isRescaledCQGMode`.
* `Papers.arxiv_2501_01543.IsStressFreeMode`, `Papers.arxiv_2501_01543.stressFreeW₀`,
  `Papers.arxiv_2501_01543.stressFreePsi₀`, `Papers.arxiv_2501_01543.stressFreeTheta₀`,
  `Papers.arxiv_2501_01543.stressFreeRa`: leading-order stress-free / unpumped normal modes
  and marginal Rayleigh number `Ra_tilde = (k_⊥ ^ 6 + n ^ 2 * π ^ 2) / k_⊥ ^ 2` (Eqs. (2.7)–(2.8)),
  with both forward verification (`isStressFreeMode_eigenfunction`) and completeness/necessity
  (`exists_n_and_amplitude_of_isStressFreeMode`).
* Interval `[0, 1]` ODE uniqueness lemmas (`eq_const_of_deriv_eq_zero_on_Icc`,
  `eq_affine_of_deriv_eq_const_on_Icc`, `eq_quadratic_of_deriv_eq_affine_on_Icc`,
  `eq_cubic_of_deriv_eq_quadratic_on_Icc`, `eq_harmonic_of_deriv2_add_sq_eq_zero_on_Icc`,
  `eq_zero_of_deriv2_eq_sq_mul_on_Icc`).

## Source correspondence

* `main1223.tex`, Section 2 (lines 211–285):
  Eqs. (2.1), (2.5), (2.6), (2.7), (2.8).
* `main1223.tex`, Section 3 (lines 287–310):
  Eqs. (3.1)–(3.2).

## Formalization Notes

None for the results formalized in this module.
-/

public section

namespace Papers.arxiv_2501_01543

open Set

/-! ### Dimensionless Parameters (Eq. (2.1)) -/

/-- Ekman number `E = ε ^ 3` in terms of the Rossby-number scaling parameter `ε = E ^ (1 / 3)`
(Section 2, Eq. (2.1)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def ekmanNumber (ε : ℝ) : ℝ := ε ^ 3

/-- Reduced Rayleigh number `Ra_tilde = Ra * E ^ (4 / 3)` (Section 2, lines 212–215). -/
@[expose, nolint defsWithUnderscore]
noncomputable def reducedRayleigh (Ra E : ℝ) : ℝ := Ra * E ^ ((4 : ℝ) / 3)

@[simp]
lemma ekmanNumber_apply (ε : ℝ) : ekmanNumber ε = ε ^ 3 := rfl

@[simp]
lemma reducedRayleigh_apply (Ra E : ℝ) : reducedRayleigh Ra E = Ra * E ^ ((4 : ℝ) / 3) := rfl

/-- When `ε > 0` and `E = ε ^ 3`, the reduced Rayleigh number `Ra * E ^ (4 / 3)` equals
`Ra * ε ^ 4` (Section 2, lines 212–215). -/
theorem reducedRayleigh_eq_mul_pow_four {Ra ε : ℝ} (hε : 0 < ε) :
    reducedRayleigh Ra (ekmanNumber ε) = Ra * ε ^ 4 := by
  rw [reducedRayleigh_apply, ekmanNumber_apply, ← Real.rpow_natCast ε 3,
    ← Real.rpow_mul (le_of_lt hε)]
  norm_num

/-! ### Interval `[0, 1]` Differential Equation Uniqueness Lemmas -/

/-- A function continuous on `[0, 1]` with zero derivative on `(0, 1)` is constant on `[0, 1]`. -/
theorem eq_const_of_deriv_eq_zero_on_Icc {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 1))
    (hdiff : DifferentiableOn ℝ f (Ioo 0 1))
    (hderiv : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv f Z = 0) :
    ∀ Z ∈ Icc (0 : ℝ) 1, f Z = f 0 := by
  intro Z hZ
  rcases eq_or_lt_of_le hZ.1 with rfl | hZpos
  · rfl
  · have h_eq_a : ∀ a ∈ Ioo (0 : ℝ) Z, f Z = f a := by
      intro a ha
      have hsub : Icc a Z ⊆ Icc 0 1 := Icc_subset_Icc (le_of_lt ha.1) hZ.2
      have hsub_oo : Ioo a Z ⊆ Ioo 0 1 := Ioo_subset_Ioo (le_of_lt ha.1) hZ.2
      have hr : ∀ x ∈ Ico a Z, HasDerivWithinAt f 0 (Ici x) x := by
        intro x hx
        have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_lt_of_le hx.2 hZ.2⟩
        have hdx : HasDerivAt f 0 x := by
          rw [← hderiv x hx_oo]
          exact (hdiff.differentiableAt (Ioo_mem_nhds hx_oo.1 hx_oo.2)).hasDerivAt
        exact hdx.hasDerivWithinAt
      exact constant_of_has_deriv_right_zero (hcont.mono hsub) hr Z ⟨le_of_lt ha.2, le_rfl⟩
    have hsub_oo : Ioo (0 : ℝ) Z ⊆ Icc 0 1 := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hZ.2)
    have ht1 : Filter.Tendsto f (nhdsWithin 0 (Ioo 0 Z)) (nhds (f 0)) :=
      (hcont 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono 0 hsub_oo)
    have ht2 : Filter.Tendsto f (nhdsWithin 0 (Ioo 0 Z)) (nhds (f Z)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with a ha
        exact h_eq_a a ha)
    have : Filter.NeBot (nhdsWithin (0 : ℝ) (Ioo 0 Z)) :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hZpos.ne]; exact ⟨le_rfl, le_of_lt hZpos⟩)
    exact tendsto_nhds_unique ht2 ht1

/-- A function on `[0, 1]` with constant derivative `c` on `(0, 1)` is affine `f 0 + c * Z`. -/
theorem eq_affine_of_deriv_eq_const_on_Icc {f : ℝ → ℝ} {c : ℝ}
    (hcont : ContinuousOn f (Icc 0 1))
    (hdiff : DifferentiableOn ℝ f (Ioo 0 1))
    (hderiv : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv f Z = c) :
    ∀ Z ∈ Icc (0 : ℝ) 1, f Z = f 0 + c * Z := by
  let g : ℝ → ℝ := fun Z ↦ f Z - (f 0 + c * Z)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    hcont.sub (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
  have hg_diff : DifferentiableOn ℝ g (Ioo 0 1) :=
    hdiff.sub ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id))
  have hg_deriv : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv g Z = 0 := by
    intro Z hZ
    have hfZ : HasDerivAt f c Z := by
      rw [← hderiv Z hZ]
      exact (hdiff.differentiableAt (Ioo_mem_nhds hZ.1 hZ.2)).hasDerivAt
    have hlin : HasDerivAt (fun x : ℝ ↦ f 0 + c * x) (0 + c * 1) Z :=
      (hasDerivAt_const Z (f 0)).add ((hasDerivAt_id Z).const_mul c)
    exact (hfZ.sub hlin).deriv.trans (by ring)
  intro Z hZ
  have h0 : g Z = g 0 := eq_const_of_deriv_eq_zero_on_Icc hg_cont hg_diff hg_deriv Z hZ
  dsimp only [g] at h0
  linarith

/-- A function on `[0, 1]` with affine derivative `a + b * Z` on `(0, 1)` equals
`f 0 + a * Z + b * Z ^ 2 / 2`. -/
theorem eq_quadratic_of_deriv_eq_affine_on_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc 0 1))
    (hdiff : DifferentiableOn ℝ f (Ioo 0 1))
    (hderiv : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv f Z = a + b * Z) :
    ∀ Z ∈ Icc (0 : ℝ) 1, f Z = f 0 + a * Z + b * Z ^ 2 / 2 := by
  let q : ℝ → ℝ := fun Z ↦ f 0 + a * Z + b * Z ^ 2 / 2
  let g : ℝ → ℝ := fun Z ↦ f Z - q Z
  have hq_diff : Differentiable ℝ q := fun x ↦
    ((differentiableAt_const _).add ((differentiableAt_const _).mul (differentiable_id x))).add
      (((differentiableAt_const _).mul ((differentiable_id.pow 2) x)).div_const 2)
  have hg_cont : ContinuousOn g (Icc 0 1) := hcont.sub hq_diff.continuous.continuousOn
  have hg_diff : DifferentiableOn ℝ g (Ioo 0 1) := hdiff.sub hq_diff.differentiableOn
  have hg_deriv : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv g Z = 0 := by
    intro Z hZ
    have hfZ : HasDerivAt f (a + b * Z) Z := by
      rw [← hderiv Z hZ]
      exact (hdiff.differentiableAt (Ioo_mem_nhds hZ.1 hZ.2)).hasDerivAt
    have hqZ : HasDerivAt q (0 + a * 1 + b * (2 * Z ^ 1) / 2) Z := by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * Z ^ 1) Z := hasDerivAt_pow 2 Z
      exact ((hasDerivAt_const Z (f 0)).add ((hasDerivAt_id Z).const_mul a)).add
        ((hp.const_mul b).div_const 2)
    exact (hfZ.sub hqZ).deriv.trans (by ring)
  intro Z hZ
  have h0 : g Z = g 0 := eq_const_of_deriv_eq_zero_on_Icc hg_cont hg_diff hg_deriv Z hZ
  dsimp only [g, q] at h0
  linarith

/-- A function on `[0, 1]` with quadratic derivative `a * Z * (1 - Z)` on `(0, 1)` equals
`f 0 + a * (Z ^ 2 / 2 - Z ^ 3 / 3)`. -/
theorem eq_cubic_of_deriv_eq_quadratic_on_Icc {f : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn f (Icc 0 1))
    (hdiff : DifferentiableOn ℝ f (Ioo 0 1))
    (hderiv : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv f Z = a * Z * (1 - Z)) :
    ∀ Z ∈ Icc (0 : ℝ) 1, f Z = f 0 + a * (Z ^ 2 / 2 - Z ^ 3 / 3) := by
  let q : ℝ → ℝ := fun Z ↦ f 0 + a * (Z ^ 2 / 2 - Z ^ 3 / 3)
  let g : ℝ → ℝ := fun Z ↦ f Z - q Z
  have hq_diff : Differentiable ℝ q := fun x ↦
    (differentiableAt_const _).add ((differentiableAt_const _).mul
      (((differentiable_id.pow 2) x).div_const 2 |>.sub
        (((differentiable_id.pow 3) x).div_const 3)))
  have hg_cont : ContinuousOn g (Icc 0 1) := hcont.sub hq_diff.continuous.continuousOn
  have hg_diff : DifferentiableOn ℝ g (Ioo 0 1) := hdiff.sub hq_diff.differentiableOn
  have hg_deriv : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv g Z = 0 := by
    intro Z hZ
    have hfZ : HasDerivAt f (a * Z * (1 - Z)) Z := by
      rw [← hderiv Z hZ]
      exact (hdiff.differentiableAt (Ioo_mem_nhds hZ.1 hZ.2)).hasDerivAt
    have hqZ : HasDerivAt q (0 + a * ((2 * Z ^ 1) / 2 - (3 * Z ^ 2) / 3)) Z := by
      have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * Z ^ 1) Z := hasDerivAt_pow 2 Z
      have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * Z ^ 2) Z := hasDerivAt_pow 3 Z
      exact (hasDerivAt_const Z (f 0)).add (((hp2.div_const 2).sub (hp3.div_const 3)).const_mul a)
    exact (hfZ.sub hqZ).deriv.trans (by ring)
  intro Z hZ
  have h0 : g Z = g 0 := eq_const_of_deriv_eq_zero_on_Icc hg_cont hg_diff hg_deriv Z hZ
  dsimp only [g, q] at h0
  linarith

/-- Uniqueness for the harmonic oscillator ODE `f'' + ω ^ 2 * f = 0` on `[0, 1]` when `ω ≠ 0`:
every twice-differentiable solution equals `f 0 * cos (ω * Z) + (deriv f 0 / ω) * sin (ω * Z)`. -/
theorem eq_harmonic_of_deriv2_add_sq_eq_zero_on_Icc {f : ℝ → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hf1 : Differentiable ℝ f)
    (hf2 : Differentiable ℝ (deriv f))
    (hode : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv (deriv f) Z + ω ^ 2 * f Z = 0) :
    ∀ Z ∈ Icc (0 : ℝ) 1,
      f Z = f 0 * Real.cos (ω * Z) + (deriv f 0 / ω) * Real.sin (ω * Z) := by
  let c₁ := f 0
  let c₂ := deriv f 0 / ω
  let u : ℝ → ℝ := fun Z ↦ c₁ * Real.cos (ω * Z) + c₂ * Real.sin (ω * Z)
  let g : ℝ → ℝ := fun Z ↦ f Z - u Z
  have hu_deriv : ∀ Z : ℝ,
      HasDerivAt u (-c₁ * ω * Real.sin (ω * Z) + c₂ * ω * Real.cos (ω * Z)) Z := by
    intro Z
    have hlin : HasDerivAt (fun x : ℝ ↦ ω * x) (ω * 1) Z := (hasDerivAt_id Z).const_mul ω
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (ω * x)) (-Real.sin (ω * Z) * (ω * 1)) Z :=
      (Real.hasDerivAt_cos (ω * Z)).comp Z hlin
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x)) (Real.cos (ω * Z) * (ω * 1)) Z :=
      (Real.hasDerivAt_sin (ω * Z)).comp Z hlin
    convert (hcos.const_mul c₁).add (hsin.const_mul c₂) using 1
    ring
  have hu_deriv_eq : deriv u = fun Z ↦ -c₁ * ω * Real.sin (ω * Z) + c₂ * ω * Real.cos (ω * Z) :=
    funext fun Z ↦ (hu_deriv Z).deriv
  have hu_deriv2 : ∀ Z : ℝ,
      HasDerivAt (deriv u) (-c₁ * ω ^ 2 * Real.cos (ω * Z) - c₂ * ω ^ 2 * Real.sin (ω * Z)) Z := by
    intro Z
    rw [hu_deriv_eq]
    have hlin : HasDerivAt (fun x : ℝ ↦ ω * x) (ω * 1) Z := (hasDerivAt_id Z).const_mul ω
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x)) (Real.cos (ω * Z) * (ω * 1)) Z :=
      (Real.hasDerivAt_sin (ω * Z)).comp Z hlin
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (ω * x)) (-Real.sin (ω * Z) * (ω * 1)) Z :=
      (Real.hasDerivAt_cos (ω * Z)).comp Z hlin
    convert (hsin.const_mul (-c₁ * ω)).add (hcos.const_mul (c₂ * ω)) using 1
    ring
  have hg1 : Differentiable ℝ g := fun Z ↦ (hf1 Z).sub (hu_deriv Z).differentiableAt
  have hdg_eq : deriv g = fun Z ↦ deriv f Z - deriv u Z :=
    funext fun Z ↦ deriv_sub (hf1 Z) (hu_deriv Z).differentiableAt
  have hg2 : Differentiable ℝ (deriv g) := by
    rw [hdg_eq]
    exact fun Z ↦ (hf2 Z).sub (hu_deriv2 Z).differentiableAt
  let energy : ℝ → ℝ := fun Z ↦ (deriv g Z) ^ 2 + ω ^ 2 * (g Z) ^ 2
  have henergy_deriv : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv energy Z = 0 := by
    intro Z hZ
    have h1 : HasDerivAt (deriv g ^ 2) (2 * deriv g Z * deriv (deriv g) Z) Z := by
      simpa [pow_one] using (hg2 Z).hasDerivAt.pow 2
    have h2 : HasDerivAt (fun x ↦ ω ^ 2 * g x ^ 2) (ω ^ 2 * (2 * g Z * deriv g Z)) Z := by
      simpa [pow_one] using ((hg1 Z).hasDerivAt.pow 2).const_mul (ω ^ 2)
    have hd2g : deriv (deriv g) Z = deriv (deriv f) Z - deriv (deriv u) Z := by
      rw [hdg_eq]
      exact deriv_sub (hf2 Z) (hu_deriv2 Z).differentiableAt
    have hode_g : deriv (deriv g) Z + ω ^ 2 * g Z = 0 := by
      rw [hd2g, (hu_deriv2 Z).deriv]
      dsimp only [g, u]
      have hfode := hode Z hZ
      linarith
    refine (h1.add h2).deriv.trans ?_
    calc 2 * deriv g Z * deriv (deriv g) Z + ω ^ 2 * (2 * g Z * deriv g Z)
        = 2 * deriv g Z * (deriv (deriv g) Z + ω ^ 2 * g Z) := by ring
      _ = 0 := by rw [hode_g, mul_zero]
  have henergy_cont : ContinuousOn energy (Icc 0 1) :=
    ((hg2.continuous.pow 2).add (continuous_const.mul (hg1.continuous.pow 2))).continuousOn
  have henergy_diff : DifferentiableOn ℝ energy (Ioo 0 1) :=
    ((hg2.pow 2).add ((differentiable_const (ω ^ 2)).mul (hg1.pow 2))).differentiableOn
  have hg0 : g 0 = 0 := by
    dsimp only [g, u, c₁]
    simp
  have hdg0 : deriv g 0 = 0 := by
    rw [hdg_eq, hu_deriv_eq]
    dsimp only [c₂]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero]
    field_simp [hω]
    ring
  have he0 : energy 0 = 0 := by
    dsimp only [energy]
    rw [hg0, hdg0]
    ring
  intro Z hZ
  have heZ : energy Z = 0 := by
    rw [eq_const_of_deriv_eq_zero_on_Icc henergy_cont henergy_diff henergy_deriv Z hZ, he0]
  dsimp only [energy] at heZ
  have hsq1 : 0 ≤ (deriv g Z) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ ω ^ 2 * (g Z) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hprod : ω ^ 2 * (g Z) ^ 2 = 0 := by linarith
  have hgZ_sq : (g Z) ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 hω)
  have hgZ : g Z = 0 := sq_eq_zero_iff.mp hgZ_sq
  dsimp only [g, u, c₁, c₂] at hgZ
  exact sub_eq_zero.mp hgZ

/-- Uniqueness for the Dirichlet boundary-value problem `h'' = α ^ 2 * h`, `h 0 = 0`, `h 1 = 0`
on `[0, 1]` when `α ≠ 0`: every twice-differentiable solution vanishes identically on `[0, 1]`. -/
theorem eq_zero_of_deriv2_eq_sq_mul_on_Icc {h : ℝ → ℝ} {α : ℝ} (hα : α ≠ 0)
    (hh1 : Differentiable ℝ h)
    (hh2 : Differentiable ℝ (deriv h))
    (hode : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv (deriv h) Z = α ^ 2 * h Z)
    (hb0 : h 0 = 0)
    (hb1 : h 1 = 0) :
    ∀ Z ∈ Icc (0 : ℝ) 1, h Z = 0 := by
  let M : ℝ → ℝ := fun Z ↦ h Z * deriv h Z
  have hM_diff : Differentiable ℝ M := fun Z ↦ (hh1 Z).mul (hh2 Z)
  have hM_deriv : ∀ Z ∈ Ioo (0 : ℝ) 1, 0 ≤ deriv M Z := by
    intro Z hZ
    have hMZ : HasDerivAt M (deriv h Z * deriv h Z + h Z * deriv (deriv h) Z) Z :=
      (hh1 Z).hasDerivAt.mul (hh2 Z).hasDerivAt
    rw [hMZ.deriv, hode Z hZ]
    have hrew : deriv h Z * deriv h Z + h Z * (α ^ 2 * h Z) =
        (deriv h Z) ^ 2 + α ^ 2 * (h Z) ^ 2 := by ring
    rw [hrew]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hM_nonneg_on : ∀ Z ∈ Icc (0 : ℝ) 1, 0 ≤ deriv M Z := by
    intro Z hZ
    rcases eq_or_lt_of_le hZ.1 with rfl | hZpos
    · have hM0d : HasDerivAt M (deriv h 0 * deriv h 0 + h 0 * deriv (deriv h) 0) 0 :=
        (hh1 0).hasDerivAt.mul (hh2 0).hasDerivAt
      rw [hM0d.deriv, hb0]
      nlinarith
    · rcases eq_or_lt_of_le hZ.2 with rfl | hZlt1
      · have hM1d : HasDerivAt M (deriv h 1 * deriv h 1 + h 1 * deriv (deriv h) 1) 1 :=
          (hh1 1).hasDerivAt.mul (hh2 1).hasDerivAt
        rw [hM1d.deriv, hb1]
        nlinarith
      · exact hM_deriv Z ⟨hZpos, hZlt1⟩
  have hM0 : M 0 = 0 := by simp [M, hb0]
  have hM1 : M 1 = 0 := by simp [M, hb1]
  have hM_eq_zero : ∀ Z ∈ Icc (0 : ℝ) 1, M Z = 0 := by
    intro Z hZ
    have hle1 : 0 ≤ M Z := by
      have hfence := image_le_of_deriv_right_le_deriv_boundary
        (f := fun _ : ℝ ↦ (0 : ℝ)) (f' := fun _ : ℝ ↦ (0 : ℝ))
        (B := M) (B' := deriv M) (a := 0) (b := Z)
        continuousOn_const (fun x _ ↦ (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt)
        (by rw [hM0]) hM_diff.continuous.continuousOn
        (fun x _ ↦ (hM_diff x).hasDerivAt.hasDerivWithinAt)
        (fun x hx ↦ hM_nonneg_on x ⟨hx.1, le_trans (le_of_lt hx.2) hZ.2⟩)
        ⟨hZ.1, le_rfl⟩
      exact hfence
    have hle2 : M Z ≤ 0 := by
      have hfence := image_le_of_deriv_right_le_deriv_boundary
        (f := fun _ : ℝ ↦ M Z) (f' := fun _ : ℝ ↦ (0 : ℝ))
        (B := M) (B' := deriv M) (a := Z) (b := 1)
        continuousOn_const (fun x _ ↦ (hasDerivAt_const x (M Z)).hasDerivWithinAt)
        le_rfl hM_diff.continuous.continuousOn
        (fun x _ ↦ (hM_diff x).hasDerivAt.hasDerivWithinAt)
        (fun x hx ↦ hM_nonneg_on x ⟨le_trans hZ.1 hx.1, le_of_lt hx.2⟩)
        ⟨hZ.2, le_rfl⟩
      linarith
    linarith
  intro Z hZ
  rcases eq_or_lt_of_le hZ.1 with rfl | hZpos
  · exact hb0
  · rcases eq_or_lt_of_le hZ.2 with rfl | hZlt1
    · exact hb1
    · have hZ_oo : Z ∈ Ioo (0 : ℝ) 1 := ⟨hZpos, hZlt1⟩
      have hMd : deriv M Z = 0 := by
        have heq : M =ᶠ[nhds Z] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioo_mem_nhds hZpos hZlt1] with x hx
          exact hM_eq_zero x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        rw [heq.deriv_eq, deriv_const]
      have hMZ : HasDerivAt M (deriv h Z * deriv h Z + h Z * deriv (deriv h) Z) Z :=
        (hh1 Z).hasDerivAt.mul (hh2 Z).hasDerivAt
      rw [hMZ.deriv, hode Z hZ_oo] at hMd
      have hrew : (deriv h Z) ^ 2 + α ^ 2 * (h Z) ^ 2 = 0 := by linarith
      have hsq1 : 0 ≤ (deriv h Z) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ α ^ 2 * (h Z) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hprod : α ^ 2 * (h Z) ^ 2 = 0 := by linarith
      have hhZ_sq : (h Z) ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 hα)
      exact sq_eq_zero_iff.mp hhZ_sq

/-! ### CQG Linear Stability System & Rescaling (Eqs. (2.5)–(2.6), (3.1)–(3.2)) -/

/-- Marginal-stability (`s = 0`, conduction base state `Theta_bar = 0`) normal-mode linear
system for the Composite Quasi-Geostrophic (CQG) equations with Ekman pumping boundary
conditions on `Z ∈ [0, 1]` (Section 2, Eqs. (2.5)–(2.6)). -/
@[expose, nolint defsWithUnderscore]
def IsCQGPumpingMode (ε σ k_perp Ra_tilde : ℝ) (w ψ θ : ℝ → ℝ) : Prop :=
  (∀ Z ∈ Ioo (0 : ℝ) 1, -deriv w Z = k_perp ^ 4 * ψ Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1, deriv ψ Z = -k_perp ^ 2 * w Z + (Ra_tilde / σ) * θ Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1, -w Z = (1 / σ) * (ε ^ 2 * deriv (deriv θ) Z - k_perp ^ 2 * θ Z)) ∧
  w 0 = -(ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * k_perp ^ 2 * ψ 0 ∧
  w 1 = (ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * k_perp ^ 2 * ψ 1 ∧
  θ 0 = 0 ∧
  θ 1 = 0

/-- Rescaled CQG linear stability system obtained under `ψ = k_perp ^ (-2) * ε ^ (-1/2) * ψ_check`
(Section 3, Eqs. (3.1)–(3.2)). -/
@[expose, nolint defsWithUnderscore]
def IsRescaledCQGMode (ε σ k_perp Ra_tilde : ℝ) (w ψ_check θ : ℝ → ℝ) : Prop :=
  (∀ Z ∈ Ioo (0 : ℝ) 1, -deriv w Z = k_perp ^ 2 * ε ^ (-(1 : ℝ) / 2) * ψ_check Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    deriv ψ_check Z = k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) * (Ra_tilde / σ) * θ Z -
      k_perp ^ 4 * ε ^ ((1 : ℝ) / 2) * w Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1, -w Z = (1 / σ) * (ε ^ 2 * deriv (deriv θ) Z - k_perp ^ 2 * θ Z)) ∧
  w 0 = -(1 / Real.sqrt 2) * ψ_check 0 ∧
  w 1 = (1 / Real.sqrt 2) * ψ_check 1 ∧
  θ 0 = 0 ∧
  θ 1 = 0

lemma isCQGPumpingMode_def (ε σ k_perp Ra_tilde : ℝ) (w ψ θ : ℝ → ℝ) :
    IsCQGPumpingMode ε σ k_perp Ra_tilde w ψ θ ↔
      (∀ Z ∈ Ioo (0 : ℝ) 1, -deriv w Z = k_perp ^ 4 * ψ Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, deriv ψ Z = -k_perp ^ 2 * w Z + (Ra_tilde / σ) * θ Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, -w Z = (1 / σ) * (ε ^ 2 * deriv (deriv θ) Z - k_perp ^ 2 * θ Z)) ∧
      w 0 = -(ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * k_perp ^ 2 * ψ 0 ∧
      w 1 = (ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * k_perp ^ 2 * ψ 1 ∧
      θ 0 = 0 ∧
      θ 1 = 0 := Iff.rfl

lemma isRescaledCQGMode_def (ε σ k_perp Ra_tilde : ℝ) (w ψ_check θ : ℝ → ℝ) :
    IsRescaledCQGMode ε σ k_perp Ra_tilde w ψ_check θ ↔
      (∀ Z ∈ Ioo (0 : ℝ) 1, -deriv w Z = k_perp ^ 2 * ε ^ (-(1 : ℝ) / 2) * ψ_check Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        deriv ψ_check Z = k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) * (Ra_tilde / σ) * θ Z -
          k_perp ^ 4 * ε ^ ((1 : ℝ) / 2) * w Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, -w Z = (1 / σ) * (ε ^ 2 * deriv (deriv θ) Z - k_perp ^ 2 * θ Z)) ∧
      w 0 = -(1 / Real.sqrt 2) * ψ_check 0 ∧
      w 1 = (1 / Real.sqrt 2) * ψ_check 1 ∧
      θ 0 = 0 ∧
      θ 1 = 0 := Iff.rfl

/-- Exact equivalence between the unscaled CQG pumping linear system (Eqs. (2.5)–(2.6)) and the
rescaled system (Eqs. (3.1)–(3.2)) under `ψ Z = k_⊥ ^ (-2) * ε ^ (-1 / 2) * ψ_check Z` for
`ε > 0` and `k_⊥ ≠ 0`. -/
theorem isCQGPumpingMode_iff_isRescaledCQGMode {ε σ k_perp Ra_tilde : ℝ}
    (hε : 0 < ε) (hk : k_perp ≠ 0) {w ψ_check θ : ℝ → ℝ}
    (hψ_diff : Differentiable ℝ ψ_check) :
    IsCQGPumpingMode ε σ k_perp Ra_tilde w
      (fun Z ↦ k_perp ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2) * ψ_check Z) θ ↔
      IsRescaledCQGMode ε σ k_perp Ra_tilde w ψ_check θ := by
  have heps_half_ne : ε ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have heps_nhalf_eq : ε ^ (-(1 : ℝ) / 2) = (ε ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hε)]
  have heps_mul : ε ^ ((1 : ℝ) / 2) * ε ^ (-(1 : ℝ) / 2) = 1 := by
    rw [heps_nhalf_eq, mul_inv_cancel₀ heps_half_ne]
  have hk2_ne : k_perp ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hk_zpow : k_perp ^ (-2 : ℤ) = (k_perp ^ 2)⁻¹ := by norm_cast
  let c : ℝ := k_perp ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2)
  have hderiv_scaled : ∀ Z : ℝ, deriv (fun x ↦ c * ψ_check x) Z = c * deriv ψ_check Z :=
    fun Z ↦ deriv_const_mul c (hψ_diff Z)
  rw [isCQGPumpingMode_def, isRescaledCQGMode_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3, hb0, hb1, ht0, ht1⟩
    refine ⟨?_, ?_, h3, ?_, ?_, ht0, ht1⟩
    · intro Z hZ
      have h1Z := h1 Z hZ
      rw [h1Z, hk_zpow]
      field_simp [hk2_ne]
    · intro Z hZ
      have h2Z := h2 Z hZ
      change deriv (fun x ↦ c * ψ_check x) Z = -k_perp ^ 2 * w Z + Ra_tilde / σ * θ Z at h2Z
      rw [hderiv_scaled Z] at h2Z
      have hmul := congrArg (fun x ↦ k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) * x) h2Z
      have hcancel : k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) * c = 1 := by
        dsimp only [c]
        rw [hk_zpow]
        calc k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) * ((k_perp ^ 2)⁻¹ * ε ^ (-(1 : ℝ) / 2))
            = (k_perp ^ 2 * (k_perp ^ 2)⁻¹) * (ε ^ ((1 : ℝ) / 2) * ε ^ (-(1 : ℝ) / 2)) := by ring
          _ = 1 * 1 := by rw [mul_inv_cancel₀ hk2_ne, heps_mul]
          _ = 1 := mul_one 1
      calc deriv ψ_check Z
          = (k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) * c) * deriv ψ_check Z := by rw [hcancel, one_mul]
        _ = k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) * (c * deriv ψ_check Z) := by ring
        _ = k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) * (-k_perp ^ 2 * w Z + Ra_tilde / σ * θ Z) := hmul
        _ = k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) * (Ra_tilde / σ) * θ Z -
              k_perp ^ 4 * ε ^ ((1 : ℝ) / 2) * w Z := by ring
    · rw [hb0, hk_zpow]
      calc -(ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * k_perp ^ 2 *
              ((k_perp ^ 2)⁻¹ * ε ^ (-(1 : ℝ) / 2) * ψ_check 0)
          = -(1 / Real.sqrt 2) * (k_perp ^ 2 * (k_perp ^ 2)⁻¹) *
              (ε ^ ((1 : ℝ) / 2) * ε ^ (-(1 : ℝ) / 2)) * ψ_check 0 := by ring
        _ = -(1 / Real.sqrt 2) * ψ_check 0 := by
            rw [mul_inv_cancel₀ hk2_ne, heps_mul]; ring
    · rw [hb1, hk_zpow]
      calc (ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * k_perp ^ 2 *
              ((k_perp ^ 2)⁻¹ * ε ^ (-(1 : ℝ) / 2) * ψ_check 1)
          = (1 / Real.sqrt 2) * (k_perp ^ 2 * (k_perp ^ 2)⁻¹) *
              (ε ^ ((1 : ℝ) / 2) * ε ^ (-(1 : ℝ) / 2)) * ψ_check 1 := by ring
        _ = (1 / Real.sqrt 2) * ψ_check 1 := by
            rw [mul_inv_cancel₀ hk2_ne, heps_mul]; ring
  · rintro ⟨h1, h2, h3, hb0, hb1, ht0, ht1⟩
    refine ⟨?_, ?_, h3, ?_, ?_, ht0, ht1⟩
    · intro Z hZ
      rw [h1 Z hZ, hk_zpow]
      field_simp [hk2_ne]
    · intro Z hZ
      change deriv (fun x ↦ c * ψ_check x) Z = -k_perp ^ 2 * w Z + Ra_tilde / σ * θ Z
      rw [hderiv_scaled Z, h2 Z hZ]
      dsimp only [c]
      rw [hk_zpow]
      calc (k_perp ^ 2)⁻¹ * ε ^ (-(1 : ℝ) / 2) *
              (k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) * (Ra_tilde / σ) * θ Z -
                k_perp ^ 4 * ε ^ ((1 : ℝ) / 2) * w Z)
          = (k_perp ^ 2 * (k_perp ^ 2)⁻¹) * (ε ^ ((1 : ℝ) / 2) * ε ^ (-(1 : ℝ) / 2)) *
              (Ra_tilde / σ * θ Z - k_perp ^ 2 * w Z) := by ring
        _ = -k_perp ^ 2 * w Z + Ra_tilde / σ * θ Z := by
            rw [mul_inv_cancel₀ hk2_ne, heps_mul]; ring
    · rw [hb0, hk_zpow]
      calc -(1 / Real.sqrt 2) * ψ_check 0
          = -(1 / Real.sqrt 2) * (k_perp ^ 2 * (k_perp ^ 2)⁻¹) *
              (ε ^ ((1 : ℝ) / 2) * ε ^ (-(1 : ℝ) / 2)) * ψ_check 0 := by
            rw [mul_inv_cancel₀ hk2_ne, heps_mul]; ring
        _ = -(ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * k_perp ^ 2 *
              ((k_perp ^ 2)⁻¹ * ε ^ (-(1 : ℝ) / 2) * ψ_check 0) := by ring
    · rw [hb1, hk_zpow]
      calc (1 / Real.sqrt 2) * ψ_check 1
          = (1 / Real.sqrt 2) * (k_perp ^ 2 * (k_perp ^ 2)⁻¹) *
              (ε ^ ((1 : ℝ) / 2) * ε ^ (-(1 : ℝ) / 2)) * ψ_check 1 := by
            rw [mul_inv_cancel₀ hk2_ne, heps_mul]; ring
        _ = (ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * k_perp ^ 2 *
              ((k_perp ^ 2)⁻¹ * ε ^ (-(1 : ℝ) / 2) * ψ_check 1) := by ring

/-! ### Stress-Free / Unpumped Leading-Order Linear Stability (Eqs. (2.7)–(2.8)) -/

/-- Leading-order (`ε → 0`, `w₀ = 0` at `Z = 0, 1`) stress-free / unpumped linear stability system
(Section 2, lines 266–278). -/
@[expose, nolint defsWithUnderscore]
def IsStressFreeMode (σ k_perp Ra_tilde : ℝ) (w₀ ψ₀ θ₀ : ℝ → ℝ) : Prop :=
  (∀ Z ∈ Ioo (0 : ℝ) 1, -deriv w₀ Z = k_perp ^ 4 * ψ₀ Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1, deriv ψ₀ Z = -k_perp ^ 2 * w₀ Z + (Ra_tilde / σ) * θ₀ Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1, -w₀ Z = -(k_perp ^ 2 / σ) * θ₀ Z) ∧
  w₀ 0 = 0 ∧
  w₀ 1 = 0

/-- Stress-free vertical velocity eigenfunction `w₀ Z = A * sin (n * π * Z)` (Eq. (2.7a)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def stressFreeW₀ (A : ℝ) (n : ℕ) (Z : ℝ) : ℝ :=
  A * Real.sin (n * Real.pi * Z)

/-- Stress-free streamfunction eigenfunction `ψ₀ Z = -A * (n * π / k_⊥ ^ 4) * cos (n * π * Z)`
(Eq. (2.7b)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def stressFreePsi₀ (A k_perp : ℝ) (n : ℕ) (Z : ℝ) : ℝ :=
  -A * ((n * Real.pi) / k_perp ^ 4) * Real.cos (n * Real.pi * Z)

/-- Stress-free temperature eigenfunction `θ₀ Z = A * (σ / k_⊥ ^ 2) * sin (n * π * Z)`
(Eq. (2.7c)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def stressFreeTheta₀ (A σ k_perp : ℝ) (n : ℕ) (Z : ℝ) : ℝ :=
  A * (σ / k_perp ^ 2) * Real.sin (n * Real.pi * Z)

/-- Marginal reduced Rayleigh number `Ra_tilde = (k_⊥ ^ 6 + n ^ 2 * π ^ 2) / k_⊥ ^ 2` for
stress-free rotating convection (Eq. (2.8)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def stressFreeRa (k_perp : ℝ) (n : ℕ) : ℝ :=
  (k_perp ^ 6 + (n : ℝ) ^ 2 * Real.pi ^ 2) / k_perp ^ 2

@[simp]
lemma stressFreeW₀_apply (A : ℝ) (n : ℕ) (Z : ℝ) :
    stressFreeW₀ A n Z = A * Real.sin (n * Real.pi * Z) := rfl

@[simp]
lemma stressFreePsi₀_apply (A k_perp : ℝ) (n : ℕ) (Z : ℝ) :
    stressFreePsi₀ A k_perp n Z = -A * ((n * Real.pi) / k_perp ^ 4) * Real.cos (n * Real.pi * Z) :=
  rfl

@[simp]
lemma stressFreeTheta₀_apply (A σ k_perp : ℝ) (n : ℕ) (Z : ℝ) :
    stressFreeTheta₀ A σ k_perp n Z = A * (σ / k_perp ^ 2) * Real.sin (n * Real.pi * Z) := rfl

@[simp]
lemma stressFreeRa_apply (k_perp : ℝ) (n : ℕ) :
    stressFreeRa k_perp n = (k_perp ^ 6 + (n : ℝ) ^ 2 * Real.pi ^ 2) / k_perp ^ 2 := rfl

/-- The analytical profiles `(stressFreeW₀, stressFreePsi₀, stressFreeTheta₀)` solve the
stress-free linear stability system with `Ra_tilde = stressFreeRa k_⊥ n` for any `n : ℕ`,
`A : ℝ`, `σ ≠ 0`, and `k_⊥ ≠ 0` (Eqs. (2.7)–(2.8)). -/
theorem isStressFreeMode_eigenfunction {σ k_perp : ℝ} (hσ : σ ≠ 0) (hk : k_perp ≠ 0)
    (A : ℝ) (n : ℕ) :
    IsStressFreeMode σ k_perp (stressFreeRa k_perp n)
      (stressFreeW₀ A n) (stressFreePsi₀ A k_perp n) (stressFreeTheta₀ A σ k_perp n) := by
  have hk2 : k_perp ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hk4 : k_perp ^ 4 ≠ 0 := pow_ne_zero 4 hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Z _
    have hlin : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * Real.pi * x) ((n : ℝ) * Real.pi * 1) Z :=
      (hasDerivAt_id Z).const_mul ((n : ℝ) * Real.pi)
    have hw : HasDerivAt (stressFreeW₀ A n)
        (A * (Real.cos ((n : ℝ) * Real.pi * Z) * ((n : ℝ) * Real.pi * 1))) Z :=
      ((Real.hasDerivAt_sin ((n : ℝ) * Real.pi * Z)).comp Z hlin).const_mul A
    rw [hw.deriv, stressFreePsi₀_apply]
    field_simp [hk4]
  · intro Z _
    have hlin : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * Real.pi * x) ((n : ℝ) * Real.pi * 1) Z :=
      (hasDerivAt_id Z).const_mul ((n : ℝ) * Real.pi)
    have hpsi : HasDerivAt (stressFreePsi₀ A k_perp n)
        (-A * ((n * Real.pi) / k_perp ^ 4) *
          (-Real.sin ((n : ℝ) * Real.pi * Z) * ((n : ℝ) * Real.pi * 1))) Z :=
      ((Real.hasDerivAt_cos ((n : ℝ) * Real.pi * Z)).comp Z hlin).const_mul
        (-A * ((n * Real.pi) / k_perp ^ 4))
    rw [hpsi.deriv, stressFreeW₀_apply, stressFreeTheta₀_apply, stressFreeRa_apply]
    field_simp [hσ, hk2, hk4]
    ring
  · intro Z _
    rw [stressFreeW₀_apply, stressFreeTheta₀_apply]
    field_simp [hσ, hk2]
  · simp [stressFreeW₀_apply]
  · simp [stressFreeW₀_apply, Real.sin_nat_mul_pi]

/-- Necessity and uniqueness for the stress-free linear stability problem (Eqs. (2.7)–(2.8)):
if `(w₀, ψ₀, θ₀)` is a nontrivial (`w₀ ≠ 0` somewhere on `[0, 1]`) twice-differentiable
solution for `σ ≠ 0`, `k_⊥ ≠ 0`, and `Ra_tilde > k_⊥ ^ 4`, then there exist `n ≥ 1` and
`A ≠ 0` such that `(w₀, ψ₀, θ₀)` agrees with `(stressFreeW₀, stressFreePsi₀, stressFreeTheta₀)`
on `[0, 1]` and `Ra_tilde = (k_⊥ ^ 6 + n ^ 2 * π ^ 2) / k_⊥ ^ 2`. -/
theorem exists_n_and_amplitude_of_isStressFreeMode {σ k_perp Ra_tilde : ℝ}
    (hσ : σ ≠ 0) (hk : k_perp ≠ 0) (hRa_gt : k_perp ^ 4 < Ra_tilde)
    {w₀ ψ₀ θ₀ : ℝ → ℝ}
    (hw1 : Differentiable ℝ w₀) (hw2 : Differentiable ℝ (deriv w₀))
    (hmode : IsStressFreeMode σ k_perp Ra_tilde w₀ ψ₀ θ₀)
    (hnontriv : ∃ Z ∈ Icc (0 : ℝ) 1, w₀ Z ≠ 0) :
    ∃ (n : ℕ) (A : ℝ), 1 ≤ n ∧ A ≠ 0 ∧
      Ra_tilde = stressFreeRa k_perp n ∧
      (∀ Z ∈ Icc (0 : ℝ) 1, w₀ Z = stressFreeW₀ A n Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, ψ₀ Z = stressFreePsi₀ A k_perp n Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, θ₀ Z = stressFreeTheta₀ A σ k_perp n Z) := by
  obtain ⟨h1, h2, h3, hb0, hb1⟩ := hmode
  have hk2 : k_perp ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hk4 : k_perp ^ 4 ≠ 0 := pow_ne_zero 4 hk
  have hθ_rel : ∀ Z ∈ Ioo (0 : ℝ) 1, θ₀ Z = (σ / k_perp ^ 2) * w₀ Z := by
    intro Z hZ
    have h3Z := h3 Z hZ
    have hmul := congrArg (fun x ↦ -(σ / k_perp ^ 2) * x) h3Z
    field_simp [hσ, hk2] at hmul ⊢
    linarith
  have hψ_rel : ∀ Z ∈ Ioo (0 : ℝ) 1, ψ₀ Z = -(1 / k_perp ^ 4) * deriv w₀ Z := by
    intro Z hZ
    have h1Z := h1 Z hZ
    field_simp [hk4] at h1Z ⊢
    linarith
  let ω2 : ℝ := k_perp ^ 2 * (Ra_tilde - k_perp ^ 4)
  have hω2_pos : 0 < ω2 := mul_pos (sq_pos_of_ne_zero hk) (by linarith)
  let ω : ℝ := Real.sqrt ω2
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hω2_pos
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  have hω_sq : ω ^ 2 = ω2 := Real.sq_sqrt (le_of_lt hω2_pos)
  have hw_ode : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv (deriv w₀) Z + ω ^ 2 * w₀ Z = 0 := by
    intro Z hZ
    have heq : ψ₀ =ᶠ[nhds Z] fun x ↦ -(1 / k_perp ^ 4) * deriv w₀ x := by
      filter_upwards [Ioo_mem_nhds hZ.1 hZ.2] with x hx
      exact hψ_rel x hx
    have hdψ : deriv ψ₀ Z = -(1 / k_perp ^ 4) * deriv (deriv w₀) Z := by
      rw [heq.deriv_eq, deriv_const_mul _ (hw2 Z)]
    have h2Z := h2 Z hZ
    rw [hdψ, hθ_rel Z hZ] at h2Z
    rw [hω_sq]
    dsimp only [ω2]
    field_simp [hσ, hk2, hk4] at h2Z ⊢
    ring_nf at h2Z ⊢
    linarith
  have hw_form := eq_harmonic_of_deriv2_add_sq_eq_zero_on_Icc hω_ne hw1 hw2 hw_ode
  let A : ℝ := deriv w₀ 0 / ω
  have hw_sin : ∀ Z ∈ Icc (0 : ℝ) 1, w₀ Z = A * Real.sin (ω * Z) := by
    intro Z hZ
    rw [hw_form Z hZ, hb0]
    simp [A]
  have hA_ne : A ≠ 0 := by
    intro hA0
    obtain ⟨Z, hZ, hwZ⟩ := hnontriv
    apply hwZ
    rw [hw_sin Z hZ, hA0, zero_mul]
  have hsin_ω : Real.sin ω = 0 := by
    have h1_eq := hw_sin 1 ⟨zero_le_one, le_rfl⟩
    rw [hb1, mul_one] at h1_eq
    exact (mul_eq_zero.mp h1_eq.symm).resolve_left hA_ne
  obtain ⟨k, hk_int⟩ := Real.sin_eq_zero_iff.mp hsin_ω
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) * Real.pi := by linarith
    exact pos_of_mul_pos_left this (le_of_lt Real.pi_pos)
  have hk_pos : 0 < k := Int.cast_pos.mp hk_pos_real
  let n : ℕ := k.toNat
  have hn_ge : 1 ≤ n := by omega
  have hω_eq_npi : ω = (n : ℝ) * Real.pi := by
    have hkn : ((n : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt hk_pos)
    rw [hkn, hk_int]
  have hRa_eq : Ra_tilde = stressFreeRa k_perp n := by
    have hsq1 : ((n : ℝ) * Real.pi) ^ 2 = ω2 := by rw [← hω_eq_npi, hω_sq]
    dsimp only [ω2] at hsq1
    rw [stressFreeRa_apply]
    field_simp [hk2]
    ring_nf at hsq1 ⊢
    linarith
  refine ⟨n, A, hn_ge, hA_ne, hRa_eq, ?_, ?_, ?_⟩
  · intro Z hZ
    rw [hw_sin Z hZ, stressFreeW₀_apply, hω_eq_npi]
  · intro Z hZ
    have heq : w₀ =ᶠ[nhds Z] fun x ↦ A * Real.sin ((n : ℝ) * Real.pi * x) := by
      filter_upwards [Ioo_mem_nhds hZ.1 hZ.2] with x hx
      rw [hw_sin x ⟨le_of_lt hx.1, le_of_lt hx.2⟩, hω_eq_npi]
    have hlin : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * Real.pi * x) ((n : ℝ) * Real.pi * 1) Z :=
      (hasDerivAt_id Z).const_mul ((n : ℝ) * Real.pi)
    have hsin_d : HasDerivAt (fun x : ℝ ↦ A * Real.sin ((n : ℝ) * Real.pi * x))
        (A * (Real.cos ((n : ℝ) * Real.pi * Z) * ((n : ℝ) * Real.pi * 1))) Z :=
      ((Real.hasDerivAt_sin ((n : ℝ) * Real.pi * Z)).comp Z hlin).const_mul A
    rw [hψ_rel Z hZ, heq.deriv_eq, hsin_d.deriv, stressFreePsi₀_apply]
    field_simp [hk4]
  · intro Z hZ
    rw [hθ_rel Z hZ, hw_sin Z ⟨le_of_lt hZ.1, le_of_lt hZ.2⟩, stressFreeTheta₀_apply, hω_eq_npi]
    ring

end Papers.arxiv_2501_01543

end
