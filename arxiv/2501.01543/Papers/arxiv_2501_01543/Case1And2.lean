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
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2501_01543.Formulation

/-!
# Asymptotic Regimes Case (i) and Case (ii) at Low Wavenumbers

Formalizes Section 3.1 (`Case (i): k_⊥^2 ~ ε^{1/2}`, Eqs. (3.5)–(3.8) and the small-`k_⊥`
asymptotic matching limit) and Section 3.2 (`Case (ii): ε^{1/2} ≳ k_⊥^2 ≳ ε^2`, Eqs. (3.9)–(3.11))
of Tro, Grooms, and Julien (`arXiv:2501.01543v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_01543.IsCase1Mode`, `Papers.arxiv_2501_01543.case1W₀`,
  `Papers.arxiv_2501_01543.case1Psi₀`, `Papers.arxiv_2501_01543.case1PsiCheck₀`,
  `Papers.arxiv_2501_01543.case1Theta₀`, `Papers.arxiv_2501_01543.case1ThetaCheck₀`,
  `Papers.arxiv_2501_01543.case1Dispersion`: leading-order linear system (Eqs. (3.5)–(3.6)),
  analytical eigenfunctions (Eq. (3.7)), and dispersion relation (Eq. (3.8)) for Case (i),
  with forward verification (`isCase1Mode_eigenfunction`) and completeness/uniqueness
  (`isCase1Mode_uniqueness_and_dispersion`).
* `Papers.arxiv_2501_01543.tendsto_case1Ra₀_of_small_kPerp`: small-wavenumber limit
  `Ra₀ k → 2 * √2 / ε ^ (1 / 2)` as `k → 0⁺` with `k ^ 2 * Ra₀ k → 0`, matching Case (ii).
* `Papers.arxiv_2501_01543.IsCase2Mode`, `Papers.arxiv_2501_01543.case2W₀`,
  `Papers.arxiv_2501_01543.case2Psi₀`, `Papers.arxiv_2501_01543.case2PsiCheck₀`,
  `Papers.arxiv_2501_01543.case2Theta₀`, `Papers.arxiv_2501_01543.case2ThetaCheck₀`,
  `Papers.arxiv_2501_01543.case2Ra₀`, `Papers.arxiv_2501_01543.case2RaHat₀`: leading-order
  linear system (Eqs. (3.9), (3.6)), affine/constant profiles (Eq. (3.10)), and critical Rayleigh
  number `Ra_hat₀ = 2 * √2`, `Ra₀ = 2 * √2 / ε ^ (1 / 2)` (Eq. (3.11)) for Case (ii), with
  forward verification (`isCase2Mode_eigenfunction`) and complete characterization
  (`isCase2Mode_iff`).

## Source correspondence

* `main1223.tex`, Section 3.1 (lines 319–356):
  Eqs. (3.5)–(3.8) and small-`k_⊥` limit (line 347).
* `main1223.tex`, Section 3.2 (lines 358–395):
  Eqs. (3.9)–(3.11).

## Formalization Notes

None for the results formalized in this module.
-/

public section

namespace Papers.arxiv_2501_01543

open Set Filter

/-! ### Case (i): `k_⊥^2 ~ ε^{1/2}` Linear System, Eigenfunctions & Dispersion (Eqs. (3.5)–(3.8)) -/

/-- Rescaled Rayleigh number `Ra_hat₀ = ε ^ (1 / 2) * Ra₀` used in Cases (i)–(iv)
(Section 3.1, line 320; Section 3.2, line 360). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case1RaHat₀ (ε Ra₀ : ℝ) : ℝ :=
  ε ^ ((1 : ℝ) / 2) * Ra₀

@[simp]
lemma case1RaHat₀_apply (ε Ra₀ : ℝ) : case1RaHat₀ ε Ra₀ = ε ^ ((1 : ℝ) / 2) * Ra₀ := rfl

/-- Leading-order linear stability ODE system with Ekman pumping boundary conditions in Case (i)
(`k_⊥^2 ~ ε^{1/2}`), where `ψ₀ = k_⊥ ^ (-2) * ε ^ (-1/2) * ψ_check₀`, `θ₀ = k_⊥ ^ (-2) * θ_check₀`,
and `Ra_hat₀ = ε ^ (1 / 2) * Ra₀` (Section 3.1, Eqs. (3.5)–(3.6)). -/
@[expose, nolint defsWithUnderscore]
def IsCase1Mode (ε σ k_perp Ra₀ : ℝ) (w₀ ψ_check₀ θ_check₀ : ℝ → ℝ) : Prop :=
  (∀ Z ∈ Ioo (0 : ℝ) 1, -deriv w₀ Z = k_perp ^ 2 * ε ^ (-(1 : ℝ) / 2) * ψ_check₀ Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1, deriv ψ_check₀ Z = ((ε ^ ((1 : ℝ) / 2) * Ra₀) / σ) * θ_check₀ Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1, -w₀ Z = -(θ_check₀ Z / σ)) ∧
  w₀ 0 = -(1 / Real.sqrt 2) * ψ_check₀ 0 ∧
  w₀ 1 = (1 / Real.sqrt 2) * ψ_check₀ 1

lemma isCase1Mode_def (ε σ k_perp Ra₀ : ℝ) (w₀ ψ_check₀ θ_check₀ : ℝ → ℝ) :
    IsCase1Mode ε σ k_perp Ra₀ w₀ ψ_check₀ θ_check₀ ↔
      (∀ Z ∈ Ioo (0 : ℝ) 1, -deriv w₀ Z = k_perp ^ 2 * ε ^ (-(1 : ℝ) / 2) * ψ_check₀ Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, deriv ψ_check₀ Z = ((ε ^ ((1 : ℝ) / 2) * Ra₀) / σ) * θ_check₀ Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, -w₀ Z = -(θ_check₀ Z / σ)) ∧
      w₀ 0 = -(1 / Real.sqrt 2) * ψ_check₀ 0 ∧
      w₀ 1 = (1 / Real.sqrt 2) * ψ_check₀ 1 := Iff.rfl

/-- Case (i) analytical vertical velocity eigenfunction `w₀(Z)` (Section 3.1, Eq. (3.7a)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case1W₀ (A ε k_perp Ra₀ Z : ℝ) : ℝ :=
  A * ((ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * (Ra₀ ^ ((1 : ℝ) / 2) / k_perp) *
      Real.cos (Z * Real.sqrt (k_perp ^ 2 * Ra₀)) +
    Real.sin (Z * Real.sqrt (k_perp ^ 2 * Ra₀)))

/-- Case (i) analytical unrescaled streamfunction eigenfunction `ψ₀(Z)`
(Section 3.1, Eq. (3.7b)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case1Psi₀ (A ε k_perp Ra₀ Z : ℝ) : ℝ :=
  A * (Ra₀ ^ ((1 : ℝ) / 2) / k_perp ^ 3) *
    (-Real.cos (Z * Real.sqrt (k_perp ^ 2 * Ra₀)) +
      (ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * (Ra₀ ^ ((1 : ℝ) / 2) / k_perp) *
        Real.sin (Z * Real.sqrt (k_perp ^ 2 * Ra₀)))

/-- Case (i) analytical rescaled streamfunction eigenfunction
`ψ_check₀(Z) = k_⊥ ^ 2 * ε ^ (1 / 2) * ψ₀(Z)` (Section 3.1, Eq. (3.7b)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case1PsiCheck₀ (A ε k_perp Ra₀ Z : ℝ) : ℝ :=
  A * ((ε ^ ((1 : ℝ) / 2) * Ra₀ ^ ((1 : ℝ) / 2)) / k_perp) *
    (-Real.cos (Z * Real.sqrt (k_perp ^ 2 * Ra₀)) +
      (ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * (Ra₀ ^ ((1 : ℝ) / 2) / k_perp) *
        Real.sin (Z * Real.sqrt (k_perp ^ 2 * Ra₀)))

/-- Case (i) analytical unrescaled temperature eigenfunction `θ₀(Z) = σ * k_⊥ ^ (-2) * w₀(Z)`
(Section 3.1, line 342). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case1Theta₀ (A σ ε k_perp Ra₀ Z : ℝ) : ℝ :=
  σ * k_perp ^ (-2 : ℤ) * case1W₀ A ε k_perp Ra₀ Z

/-- Case (i) analytical rescaled temperature eigenfunction `θ_check₀(Z) = σ * w₀(Z)`
(Section 3.1, Eq. (3.5c) and line 342). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case1ThetaCheck₀ (A σ ε k_perp Ra₀ Z : ℝ) : ℝ :=
  σ * case1W₀ A ε k_perp Ra₀ Z

/-- Case (i) eigenvalue dispersion relation for `Ra₀` (Section 3.1, Eq. (3.8)). -/
@[expose, nolint defsWithUnderscore]
def case1Dispersion (ε k_perp Ra₀ : ℝ) : Prop :=
  ((Real.sqrt (2 * ε) * Real.sqrt (k_perp ^ 2 * Ra₀)) / k_perp ^ 2) *
      Real.cos (Real.sqrt (k_perp ^ 2 * Ra₀)) +
    (1 - (ε * Ra₀) / (2 * k_perp ^ 2)) * Real.sin (Real.sqrt (k_perp ^ 2 * Ra₀)) = 0

@[simp]
lemma case1W₀_apply (A ε k_perp Ra₀ Z : ℝ) :
    case1W₀ A ε k_perp Ra₀ Z =
      A * ((ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * (Ra₀ ^ ((1 : ℝ) / 2) / k_perp) *
          Real.cos (Z * Real.sqrt (k_perp ^ 2 * Ra₀)) +
        Real.sin (Z * Real.sqrt (k_perp ^ 2 * Ra₀))) := rfl

@[simp]
lemma case1Psi₀_apply (A ε k_perp Ra₀ Z : ℝ) :
    case1Psi₀ A ε k_perp Ra₀ Z =
      A * (Ra₀ ^ ((1 : ℝ) / 2) / k_perp ^ 3) *
        (-Real.cos (Z * Real.sqrt (k_perp ^ 2 * Ra₀)) +
          (ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * (Ra₀ ^ ((1 : ℝ) / 2) / k_perp) *
            Real.sin (Z * Real.sqrt (k_perp ^ 2 * Ra₀))) := rfl

@[simp]
lemma case1PsiCheck₀_apply (A ε k_perp Ra₀ Z : ℝ) :
    case1PsiCheck₀ A ε k_perp Ra₀ Z =
      A * ((ε ^ ((1 : ℝ) / 2) * Ra₀ ^ ((1 : ℝ) / 2)) / k_perp) *
        (-Real.cos (Z * Real.sqrt (k_perp ^ 2 * Ra₀)) +
          (ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * (Ra₀ ^ ((1 : ℝ) / 2) / k_perp) *
            Real.sin (Z * Real.sqrt (k_perp ^ 2 * Ra₀))) := rfl

@[simp]
lemma case1Theta₀_apply (A σ ε k_perp Ra₀ Z : ℝ) :
    case1Theta₀ A σ ε k_perp Ra₀ Z = σ * k_perp ^ (-2 : ℤ) * case1W₀ A ε k_perp Ra₀ Z := rfl

@[simp]
lemma case1ThetaCheck₀_apply (A σ ε k_perp Ra₀ Z : ℝ) :
    case1ThetaCheck₀ A σ ε k_perp Ra₀ Z = σ * case1W₀ A ε k_perp Ra₀ Z := rfl

lemma case1Dispersion_def (ε k_perp Ra₀ : ℝ) :
    case1Dispersion ε k_perp Ra₀ ↔
      ((Real.sqrt (2 * ε) * Real.sqrt (k_perp ^ 2 * Ra₀)) / k_perp ^ 2) *
          Real.cos (Real.sqrt (k_perp ^ 2 * Ra₀)) +
        (1 - (ε * Ra₀) / (2 * k_perp ^ 2)) * Real.sin (Real.sqrt (k_perp ^ 2 * Ra₀)) = 0 := Iff.rfl

/-- Unrescaled Case (i) streamfunction `ψ₀ = k_⊥ ^ (-2) * ε ^ (-1/2) * ψ_check₀` (Eq. (3.7b)). -/
theorem case1Psi₀_eq_rescaled {ε k_perp : ℝ} (hε : 0 < ε) (hk : k_perp ≠ 0)
    (A Ra₀ Z : ℝ) :
    case1Psi₀ A ε k_perp Ra₀ Z =
      k_perp ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2) * case1PsiCheck₀ A ε k_perp Ra₀ Z := by
  have heps_half_ne : ε ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have heps_nhalf_eq : ε ^ (-(1 : ℝ) / 2) = (ε ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hε)]
  have hk_zpow : k_perp ^ (-2 : ℤ) = (k_perp ^ 2)⁻¹ := by norm_cast
  rw [case1Psi₀_apply, case1PsiCheck₀_apply, hk_zpow, heps_nhalf_eq]
  field_simp [hk, heps_half_ne]

/-- Unrescaled Case (i) temperature `θ₀ = k_⊥ ^ (-2) * θ_check₀` (Section 3.1, lines 320, 342). -/
theorem case1Theta₀_eq_rescaled (A σ ε k_perp Ra₀ Z : ℝ) :
    case1Theta₀ A σ ε k_perp Ra₀ Z = k_perp ^ (-2 : ℤ) * case1ThetaCheck₀ A σ ε k_perp Ra₀ Z := by
  rw [case1Theta₀_apply, case1ThetaCheck₀_apply]
  ring

private lemma sqrt_kPerp_sq_mul_Ra {k_perp : ℝ} (hk : 0 < k_perp) (Ra₀ : ℝ) :
    Real.sqrt (k_perp ^ 2 * Ra₀) = k_perp * Ra₀ ^ ((1 : ℝ) / 2) := by
  rw [Real.sqrt_mul (sq_nonneg k_perp), Real.sqrt_sq (le_of_lt hk), Real.sqrt_eq_rpow]

private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 2)) ^ 2 = x := by
  rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hx]
  norm_num

private lemma deriv_eq_on_Icc_of_eq_on_Ioo {f g : ℝ → ℝ}
    (hdf_cont : ContinuousOn (deriv f) (Icc 0 1))
    (hdg_cont : ContinuousOn (deriv g) (Icc 0 1))
    (heq : ∀ Z ∈ Ioo (0 : ℝ) 1, f Z = g Z) :
    ∀ Z ∈ Icc (0 : ℝ) 1, deriv f Z = deriv g Z := by
  have hd_oo : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv f Z = deriv g Z := by
    intro Z hZ
    have hnhds : f =ᶠ[nhds Z] g := by
      filter_upwards [Ioo_mem_nhds hZ.1 hZ.2] with x hx
      exact heq x hx
    exact hnhds.deriv_eq
  intro Z hZ
  rcases eq_or_lt_of_le hZ.1 with rfl | hZpos
  · have ht1 : Tendsto (deriv f) (nhdsWithin 0 (Ioo 0 1)) (nhds (deriv f 0)) :=
      (hdf_cont 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    have ht2 : Tendsto (deriv g) (nhdsWithin 0 (Ioo 0 1)) (nhds (deriv g 0)) :=
      (hdg_cont 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    have ht1' : Tendsto (deriv g) (nhdsWithin 0 (Ioo 0 1)) (nhds (deriv f 0)) :=
      ht1.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact hd_oo x hx)
    have : NeBot (nhdsWithin (0 : ℝ) (Ioo 0 1)) :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
    exact tendsto_nhds_unique ht1' ht2
  · rcases eq_or_lt_of_le hZ.2 with rfl | hZlt1
    · have ht1 : Tendsto (deriv f) (nhdsWithin 1 (Ioo 0 1)) (nhds (deriv f 1)) :=
        (hdf_cont 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono 1 Ioo_subset_Icc_self)
      have ht2 : Tendsto (deriv g) (nhdsWithin 1 (Ioo 0 1)) (nhds (deriv g 1)) :=
        (hdg_cont 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono 1 Ioo_subset_Icc_self)
      have ht1' : Tendsto (deriv g) (nhdsWithin 1 (Ioo 0 1)) (nhds (deriv f 1)) :=
        ht1.congr' (by
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact hd_oo x hx)
      have : NeBot (nhdsWithin (1 : ℝ) (Ioo 0 1)) :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩)
      exact tendsto_nhds_unique ht1' ht2
    · exact hd_oo Z ⟨hZpos, hZlt1⟩

private lemma case1Dispersion_iff_trig {ε k_perp Ra₀ : ℝ}
    (hε : 0 < ε) (hk : 0 < k_perp) (hRa : 0 < Ra₀) :
    case1Dispersion ε k_perp Ra₀ ↔
      let ω := Real.sqrt (k_perp ^ 2 * Ra₀)
      let c := (ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * (Ra₀ ^ ((1 : ℝ) / 2) / k_perp)
      2 * c * Real.cos ω + (1 - c ^ 2) * Real.sin ω = 0 := by
  dsimp only
  rw [case1Dispersion_def]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_2ε : Real.sqrt (2 * ε) = Real.sqrt 2 * ε ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ε]
  have hω_eq : Real.sqrt (k_perp ^ 2 * Ra₀) = k_perp * Ra₀ ^ ((1 : ℝ) / 2) :=
    sqrt_kPerp_sq_mul_Ra hk Ra₀
  have heps_sq : (ε ^ ((1 : ℝ) / 2)) ^ 2 = ε := rpow_half_sq (le_of_lt hε)
  have hRa_sq : (Ra₀ ^ ((1 : ℝ) / 2)) ^ 2 = Ra₀ := rpow_half_sq (le_of_lt hRa)
  have hc1 : (Real.sqrt (2 * ε) * Real.sqrt (k_perp ^ 2 * Ra₀)) / k_perp ^ 2 =
      2 * ((ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * (Ra₀ ^ ((1 : ℝ) / 2) / k_perp)) := by
    rw [hsqrt_2ε, hω_eq]
    field_simp [hk.ne', hsqrt2_ne]
    nlinarith [hsqrt2_sq]
  have hc2 : 1 - (ε * Ra₀) / (2 * k_perp ^ 2) =
      1 - ((ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * (Ra₀ ^ ((1 : ℝ) / 2) / k_perp)) ^ 2 := by
    field_simp [hk.ne', hsqrt2_ne]
    calc (2 * k_perp ^ 2 - ε * Ra₀) * Real.sqrt 2 ^ 2
        = ((Real.sqrt 2) ^ 2 * k_perp ^ 2 -
            (ε ^ ((1 : ℝ) / 2)) ^ 2 * (Ra₀ ^ ((1 : ℝ) / 2)) ^ 2) * Real.sqrt 2 ^ 2 := by
          rw [hsqrt2_sq, heps_sq, hRa_sq]
      _ = 2 * (k_perp ^ 2 * Real.sqrt 2 ^ 2 -
            (ε ^ ((1 : ℝ) / 2)) ^ 2 * (Ra₀ ^ ((1 : ℝ) / 2)) ^ 2) := by
          rw [hsqrt2_sq]
          ring
  rw [hc1, hc2]

/-- Forward verification for Case (i) (Section 3.1, Eqs. (3.5)–(3.8)): for `0 < ε`, `σ ≠ 0`,
`0 < k_⊥`, `0 < Ra₀`, and any amplitude `A : ℝ`, if `Ra₀` satisfies the dispersion relation
`case1Dispersion ε k_⊥ Ra₀`, then `(case1W₀, case1PsiCheck₀, case1ThetaCheck₀)` solves
`IsCase1Mode`. -/
theorem isCase1Mode_eigenfunction {ε σ k_perp Ra₀ : ℝ}
    (hε : 0 < ε) (hσ : σ ≠ 0) (hk : 0 < k_perp) (hRa : 0 < Ra₀)
    (A : ℝ) (hdisp : case1Dispersion ε k_perp Ra₀) :
    IsCase1Mode ε σ k_perp Ra₀
      (case1W₀ A ε k_perp Ra₀)
      (case1PsiCheck₀ A ε k_perp Ra₀)
      (case1ThetaCheck₀ A σ ε k_perp Ra₀) := by
  let ω : ℝ := Real.sqrt (k_perp ^ 2 * Ra₀)
  let c : ℝ := (ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * (Ra₀ ^ ((1 : ℝ) / 2) / k_perp)
  have hω_eq : ω = k_perp * Ra₀ ^ ((1 : ℝ) / 2) := sqrt_kPerp_sq_mul_Ra hk Ra₀
  have heps_half_ne : ε ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have heps_nhalf_eq : ε ^ (-(1 : ℝ) / 2) = (ε ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hε)]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hRa_sq : (Ra₀ ^ ((1 : ℝ) / 2)) ^ 2 = Ra₀ := rpow_half_sq (le_of_lt hRa)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Z _
    have hlin : HasDerivAt (fun x : ℝ ↦ x * ω) (1 * ω) Z := (hasDerivAt_id Z).mul_const ω
    have hw : HasDerivAt (case1W₀ A ε k_perp Ra₀)
        (A * (c * (-Real.sin (Z * ω) * (1 * ω)) + Real.cos (Z * ω) * (1 * ω))) Z :=
      ((hlin.cos.const_mul c).add hlin.sin).const_mul A
    rw [hw.deriv, case1PsiCheck₀_apply, heps_nhalf_eq]
    change -(A * (c * (-Real.sin (Z * ω) * (1 * ω)) + Real.cos (Z * ω) * (1 * ω))) =
      k_perp ^ 2 * (ε ^ ((1 : ℝ) / 2))⁻¹ *
        (A * ((ε ^ ((1 : ℝ) / 2) * Ra₀ ^ ((1 : ℝ) / 2)) / k_perp) *
          (-Real.cos (Z * ω) + c * Real.sin (Z * ω)))
    rw [hω_eq]
    field_simp [hk.ne', heps_half_ne]
    ring
  · intro Z _
    have hlin : HasDerivAt (fun x : ℝ ↦ x * ω) (1 * ω) Z := (hasDerivAt_id Z).mul_const ω
    have hpsi : HasDerivAt (case1PsiCheck₀ A ε k_perp Ra₀)
        (A * ((ε ^ ((1 : ℝ) / 2) * Ra₀ ^ ((1 : ℝ) / 2)) / k_perp) *
          (-(-Real.sin (Z * ω) * (1 * ω)) + c * (Real.cos (Z * ω) * (1 * ω)))) Z :=
      (hlin.cos.neg.add (hlin.sin.const_mul c)).const_mul
        (A * ((ε ^ ((1 : ℝ) / 2) * Ra₀ ^ ((1 : ℝ) / 2)) / k_perp))
    rw [hpsi.deriv, case1ThetaCheck₀_apply, case1W₀_apply]
    change A * ((ε ^ ((1 : ℝ) / 2) * Ra₀ ^ ((1 : ℝ) / 2)) / k_perp) *
        (-(-Real.sin (Z * ω) * (1 * ω)) + c * (Real.cos (Z * ω) * (1 * ω))) =
      ε ^ ((1 : ℝ) / 2) * Ra₀ / σ * (σ * (A * (c * Real.cos (Z * ω) + Real.sin (Z * ω))))
    rw [hω_eq]
    field_simp [hσ, hk.ne']
    rw [hRa_sq]
    ring
  · intro Z _
    rw [case1ThetaCheck₀_apply]
    field_simp [hσ]
  · rw [case1W₀_apply, case1PsiCheck₀_apply]
    simp only [zero_mul, Real.cos_zero, Real.sin_zero]
    field_simp [hk.ne', hsqrt2_ne]
    nlinarith [hsqrt2_sq]
  · have htrig := (case1Dispersion_iff_trig hε hk hRa).mp hdisp
    dsimp only at htrig
    change 2 * c * Real.cos ω + (1 - c ^ 2) * Real.sin ω = 0 at htrig
    rw [case1W₀_apply, case1PsiCheck₀_apply]
    simp only [one_mul]
    change A * (c * Real.cos ω + Real.sin ω) =
      (1 / Real.sqrt 2) *
        (A * ((ε ^ ((1 : ℝ) / 2) * Ra₀ ^ ((1 : ℝ) / 2)) / k_perp) *
          (-Real.cos ω + c * Real.sin ω))
    have hdiff : A * (c * Real.cos ω + Real.sin ω) -
        (1 / Real.sqrt 2) *
          (A * ((ε ^ ((1 : ℝ) / 2) * Ra₀ ^ ((1 : ℝ) / 2)) / k_perp) *
            (-Real.cos ω + c * Real.sin ω)) =
        A * (2 * c * Real.cos ω + (1 - c ^ 2) * Real.sin ω) := by
      dsimp only [c]
      field_simp [hk.ne', hsqrt2_ne]
      nlinarith [hsqrt2_sq]
    rw [htrig, mul_zero] at hdiff
    linarith

/-- Necessity and uniqueness for Case (i) (Section 3.1, Eqs. (3.7)–(3.8)): every
twice-differentiable solution `(w₀, ψ_check₀, θ_check₀)` (with `ψ_check₀` continuous on `[0, 1]`)
to `IsCase1Mode` for `0 < ε`, `σ ≠ 0`, `0 < k_⊥`, `0 < Ra₀` equals
`(case1W₀ A, case1PsiCheck₀ A, case1ThetaCheck₀ A)` for a unique `A : ℝ`, and when `A ≠ 0` the
eigenvalue `Ra₀` must satisfy `case1Dispersion ε k_⊥ Ra₀`. -/
theorem isCase1Mode_uniqueness_and_dispersion {ε σ k_perp Ra₀ : ℝ}
    (hε : 0 < ε) (hσ : σ ≠ 0) (hk : 0 < k_perp) (hRa : 0 < Ra₀)
    {w₀ ψ_check₀ θ_check₀ : ℝ → ℝ}
    (hw1 : Differentiable ℝ w₀) (hw2 : Differentiable ℝ (deriv w₀))
    (hψ_cont : ContinuousOn ψ_check₀ (Icc 0 1))
    (hmode : IsCase1Mode ε σ k_perp Ra₀ w₀ ψ_check₀ θ_check₀) :
    ∃! A : ℝ,
      (∀ Z ∈ Icc (0 : ℝ) 1, w₀ Z = case1W₀ A ε k_perp Ra₀ Z) ∧
      (∀ Z ∈ Icc (0 : ℝ) 1, ψ_check₀ Z = case1PsiCheck₀ A ε k_perp Ra₀ Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, θ_check₀ Z = case1ThetaCheck₀ A σ ε k_perp Ra₀ Z) ∧
      (A ≠ 0 → case1Dispersion ε k_perp Ra₀) := by
  obtain ⟨h1, h2, h3, hb0, hb1⟩ := hmode
  have heps_half_pos : 0 < ε ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hε _
  have heps_half_ne : ε ^ ((1 : ℝ) / 2) ≠ 0 := heps_half_pos.ne'
  have heps_nhalf_eq : ε ^ (-(1 : ℝ) / 2) = (ε ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hε)]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hθ_rel : ∀ Z ∈ Ioo (0 : ℝ) 1, θ_check₀ Z = σ * w₀ Z := by
    intro Z hZ
    have h3Z := h3 Z hZ
    field_simp [hσ] at h3Z ⊢
    linarith
  let g : ℝ → ℝ := fun Z ↦ -(ε ^ ((1 : ℝ) / 2) / k_perp ^ 2) * deriv w₀ Z
  have hψ_rel : ∀ Z ∈ Ioo (0 : ℝ) 1, ψ_check₀ Z = g Z := by
    intro Z hZ
    have h1Z := h1 Z hZ
    rw [heps_nhalf_eq] at h1Z
    dsimp only [g]
    field_simp [hk.ne', heps_half_ne] at h1Z ⊢
    linarith
  have hg_cont : Continuous g := continuous_const.mul hw2.continuous
  have hψ_eq_g_Icc : ∀ Z ∈ Icc (0 : ℝ) 1, ψ_check₀ Z = g Z := by
    intro Z hZ
    rcases eq_or_lt_of_le hZ.1 with rfl | hZpos
    · have ht1 : Tendsto ψ_check₀ (nhdsWithin 0 (Ioo 0 1)) (nhds (ψ_check₀ 0)) :=
        (hψ_cont 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
      have ht2 : Tendsto g (nhdsWithin 0 (Ioo 0 1)) (nhds (g 0)) :=
        hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht1' : Tendsto g (nhdsWithin 0 (Ioo 0 1)) (nhds (ψ_check₀ 0)) :=
        ht1.congr' (by
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact hψ_rel x hx)
      have : NeBot (nhdsWithin (0 : ℝ) (Ioo 0 1)) :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
      exact tendsto_nhds_unique ht1' ht2
    · rcases eq_or_lt_of_le hZ.2 with rfl | hZlt1
      · have ht1 : Tendsto ψ_check₀ (nhdsWithin 1 (Ioo 0 1)) (nhds (ψ_check₀ 1)) :=
          (hψ_cont 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono 1 Ioo_subset_Icc_self)
        have ht2 : Tendsto g (nhdsWithin 1 (Ioo 0 1)) (nhds (g 1)) :=
          hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have ht1' : Tendsto g (nhdsWithin 1 (Ioo 0 1)) (nhds (ψ_check₀ 1)) :=
          ht1.congr' (by
            filter_upwards [self_mem_nhdsWithin] with x hx
            exact hψ_rel x hx)
        have : NeBot (nhdsWithin (1 : ℝ) (Ioo 0 1)) :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩)
        exact tendsto_nhds_unique ht1' ht2
      · exact hψ_rel Z ⟨hZpos, hZlt1⟩
  let ω : ℝ := Real.sqrt (k_perp ^ 2 * Ra₀)
  have hω2_pos : 0 < k_perp ^ 2 * Ra₀ := mul_pos (sq_pos_of_ne_zero hk.ne') hRa
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hω2_pos
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  have hω_sq : ω ^ 2 = k_perp ^ 2 * Ra₀ := Real.sq_sqrt (le_of_lt hω2_pos)
  have hω_eq : ω = k_perp * Ra₀ ^ ((1 : ℝ) / 2) := sqrt_kPerp_sq_mul_Ra hk Ra₀
  have hw_ode : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv (deriv w₀) Z + ω ^ 2 * w₀ Z = 0 := by
    intro Z hZ
    have heq : ψ_check₀ =ᶠ[nhds Z] g := by
      filter_upwards [Ioo_mem_nhds hZ.1 hZ.2] with x hx
      exact hψ_rel x hx
    have hdψ : deriv ψ_check₀ Z = -(ε ^ ((1 : ℝ) / 2) / k_perp ^ 2) * deriv (deriv w₀) Z := by
      rw [heq.deriv_eq]
      exact deriv_const_mul _ (hw2 Z)
    have h2Z := h2 Z hZ
    rw [hdψ, hθ_rel Z hZ] at h2Z
    rw [hω_sq]
    field_simp [hσ, hk.ne', heps_half_ne] at h2Z ⊢
    linarith
  have hw_form := eq_harmonic_of_deriv2_add_sq_eq_zero_on_Icc hω_ne hw1 hw2 hw_ode
  let A : ℝ := deriv w₀ 0 / ω
  let c : ℝ := (ε ^ ((1 : ℝ) / 2) / Real.sqrt 2) * (Ra₀ ^ ((1 : ℝ) / 2) / k_perp)
  have hw0_eq : w₀ 0 = A * c := by
    have hψ0 : ψ_check₀ 0 = g 0 := hψ_eq_g_Icc 0 ⟨le_rfl, zero_le_one⟩
    rw [hb0, hψ0]
    dsimp only [g, A, c]
    rw [hω_eq]
    field_simp [hk.ne', hsqrt2_ne]
  have hw_eq_case1 : ∀ Z ∈ Icc (0 : ℝ) 1, w₀ Z = case1W₀ A ε k_perp Ra₀ Z := by
    intro Z hZ
    rw [hw_form Z hZ, hw0_eq, case1W₀_apply]
    change A * c * Real.cos (ω * Z) + A * Real.sin (ω * Z) =
      A * (c * Real.cos (Z * ω) + Real.sin (Z * ω))
    rw [mul_comm ω Z]
    ring
  have hdw_rhs : ∀ x : ℝ, deriv (case1W₀ A ε k_perp Ra₀) x =
      A * (c * (-Real.sin (x * ω) * (1 * ω)) + Real.cos (x * ω) * (1 * ω)) := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ ↦ t * ω) (1 * ω) x := (hasDerivAt_id x).mul_const ω
    exact ((hlin.cos.const_mul c).add hlin.sin).const_mul A |>.deriv
  have hdw_rhs_cont : Continuous (deriv (case1W₀ A ε k_perp Ra₀)) := by
    rw [funext hdw_rhs]
    fun_prop
  have hdw_eq_Icc : ∀ Z ∈ Icc (0 : ℝ) 1, deriv w₀ Z = deriv (case1W₀ A ε k_perp Ra₀) Z :=
    deriv_eq_on_Icc_of_eq_on_Ioo hw2.continuous.continuousOn hdw_rhs_cont.continuousOn
      (fun Z hZ ↦ hw_eq_case1 Z (Ioo_subset_Icc_self hZ))
  have hψ_eq_case1 : ∀ Z ∈ Icc (0 : ℝ) 1, ψ_check₀ Z = case1PsiCheck₀ A ε k_perp Ra₀ Z := by
    intro Z hZ
    rw [hψ_eq_g_Icc Z hZ]
    dsimp only [g]
    rw [hdw_eq_Icc Z hZ, hdw_rhs Z, case1PsiCheck₀_apply]
    change -(ε ^ ((1 : ℝ) / 2) / k_perp ^ 2) *
        (A * (c * (-Real.sin (Z * ω) * (1 * ω)) + Real.cos (Z * ω) * (1 * ω))) =
      A * ((ε ^ ((1 : ℝ) / 2) * Ra₀ ^ ((1 : ℝ) / 2)) / k_perp) *
        (-Real.cos (Z * ω) + c * Real.sin (Z * ω))
    rw [hω_eq]
    field_simp [hk.ne']
    ring
  have hθ_eq_case1 : ∀ Z ∈ Ioo (0 : ℝ) 1, θ_check₀ Z = case1ThetaCheck₀ A σ ε k_perp Ra₀ Z := by
    intro Z hZ
    rw [hθ_rel Z hZ, hw_eq_case1 Z (Ioo_subset_Icc_self hZ), case1ThetaCheck₀_apply]
  have hdisp_imp : A ≠ 0 → case1Dispersion ε k_perp Ra₀ := by
    intro hAne
    rw [case1Dispersion_iff_trig hε hk hRa]
    dsimp only
    have hb1' := hb1
    rw [hw_eq_case1 1 ⟨zero_le_one, le_rfl⟩, hψ_eq_case1 1 ⟨zero_le_one, le_rfl⟩,
      case1W₀_apply, case1PsiCheck₀_apply] at hb1'
    simp only [one_mul] at hb1'
    change A * (c * Real.cos ω + Real.sin ω) =
      (1 / Real.sqrt 2) *
        (A * ((ε ^ ((1 : ℝ) / 2) * Ra₀ ^ ((1 : ℝ) / 2)) / k_perp) *
          (-Real.cos ω + c * Real.sin ω)) at hb1'
    have hprod : A * (2 * c * Real.cos ω + (1 - c ^ 2) * Real.sin ω) = 0 := by
      have hdiff : A * (c * Real.cos ω + Real.sin ω) -
          (1 / Real.sqrt 2) *
            (A * ((ε ^ ((1 : ℝ) / 2) * Ra₀ ^ ((1 : ℝ) / 2)) / k_perp) *
              (-Real.cos ω + c * Real.sin ω)) =
          A * (2 * c * Real.cos ω + (1 - c ^ 2) * Real.sin ω) := by
        dsimp only [c]
        field_simp [hk.ne', hsqrt2_ne]
        nlinarith [hsqrt2_sq]
      linarith
    exact (mul_eq_zero.mp hprod).resolve_left hAne
  refine ⟨A, ⟨hw_eq_case1, hψ_eq_case1, hθ_eq_case1, hdisp_imp⟩, ?_⟩
  intro A' ⟨hw', _, _, _⟩
  have hc_pos : 0 < c := by
    dsimp only [c]
    have : 0 < Ra₀ ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hRa _
    positivity
  have h0_eq : A' * c = A * c := by
    have hA'0 := hw' 0 ⟨le_rfl, zero_le_one⟩
    rw [hw0_eq, case1W₀_apply] at hA'0
    simp only [zero_mul, Real.cos_zero, Real.sin_zero, mul_one, add_zero] at hA'0
    exact hA'0.symm
  exact mul_right_cancel₀ hc_pos.ne' h0_eq

/-! ### Small-`k_⊥` Asymptotic Matching Limit (Section 3.1, line 347) -/

private lemma tendsto_sin_div_self_zero :
    Tendsto (fun t : ℝ ↦ Real.sin t / t) (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
  have hd := (hasDerivAt_iff_tendsto_slope_zero).mp (Real.hasDerivAt_sin 0)
  simpa [zero_add, Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using hd

/-- Small-wavenumber asymptotic limit of the Case (i) dispersion relation (Section 3.1, line 347):
for fixed `0 < ε`, if `Ra₀ : ℝ → ℝ` satisfies `0 < Ra₀ k` and `case1Dispersion ε k (Ra₀ k)` for
`0 < k` and `k ^ 2 * Ra₀ k → 0` as `k → 0⁺`, then `Ra₀ k → 2 * √2 / ε ^ (1 / 2)` as `k → 0⁺`,
matching the Case (ii) critical Rayleigh number (Eq. (3.11)). -/
theorem tendsto_case1Ra₀_of_small_kPerp {ε : ℝ} (hε : 0 < ε) {Ra₀ : ℝ → ℝ}
    (hRa_pos : ∀ {k : ℝ}, 0 < k → 0 < Ra₀ k)
    (hdisp : ∀ {k : ℝ}, 0 < k → case1Dispersion ε k (Ra₀ k))
    (hprod_lim : Tendsto (fun k : ℝ ↦ k ^ 2 * Ra₀ k) (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    Tendsto Ra₀ (nhdsWithin 0 (Ioi 0)) (nhds (2 * Real.sqrt 2 / ε ^ ((1 : ℝ) / 2))) := by
  let l : Filter ℝ := nhdsWithin 0 (Ioi 0)
  let u : ℝ → ℝ := fun k ↦ Real.sqrt (k ^ 2 * Ra₀ k)
  have hu_lim : Tendsto u l (nhds 0) := by
    have hcont : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
    simpa only [u, Function.comp_def, Real.sqrt_zero] using hcont.tendsto.comp hprod_lim
  have hu_pos_ev : ∀ᶠ k in l, 0 < u k := by
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    exact Real.sqrt_pos.mpr (mul_pos (sq_pos_of_ne_zero hk.ne') (hRa_pos hk))
  have hu_lt_ev : ∀ᶠ k in l, u k < 1 :=
    hu_lim.eventually (gt_mem_nhds zero_lt_one)
  have hu_nhds_ne : Tendsto u l (nhdsWithin 0 ({0}ᶜ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_lim, by
      filter_upwards [hu_pos_ev] with k hk
      exact hk.ne'⟩
  have hsin_div_lim : Tendsto (fun k : ℝ ↦ Real.sin (u k) / u k) l (nhds 1) :=
    tendsto_sin_div_self_zero.comp hu_nhds_ne
  have hu_div_sin_lim : Tendsto (fun k : ℝ ↦ u k / Real.sin (u k)) l (nhds 1) := by
    have hinv := hsin_div_lim.inv₀ one_ne_zero
    simpa [inv_div, inv_one] using hinv
  have hcos_lim : Tendsto (fun k : ℝ ↦ Real.cos (u k)) l (nhds 1) := by
    simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp hu_lim
  have hk2_lim : Tendsto (fun k : ℝ ↦ 2 * k ^ 2) l (nhds 0) := by
    have h0 : Tendsto (fun k : ℝ ↦ k) l (nhds 0) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds.mul (h0.pow 2))
  have hepsRa_formula : ∀ᶠ k in l,
      ε * Ra₀ k =
        2 * k ^ 2 + 2 * Real.sqrt (2 * ε) * (u k / Real.sin (u k)) * Real.cos (u k) := by
    filter_upwards [self_mem_nhdsWithin, hu_pos_ev, hu_lt_ev] with k (hk : 0 < k) huk_pos huk_lt1
    have hsin_pos : 0 < Real.sin (u k) :=
      Real.sin_pos_of_pos_of_lt_pi huk_pos (lt_trans huk_lt1 (by linarith [Real.two_le_pi]))
    have hd := hdisp hk
    rw [case1Dispersion_def] at hd
    change ((Real.sqrt (2 * ε) * u k) / k ^ 2) * Real.cos (u k) +
      (1 - (ε * Ra₀ k) / (2 * k ^ 2)) * Real.sin (u k) = 0 at hd
    field_simp [hk.ne', hsin_pos.ne'] at hd ⊢
    linarith
  have hepsRa_lim : Tendsto (fun k : ℝ ↦ ε * Ra₀ k) l (nhds (2 * Real.sqrt (2 * ε))) := by
    have hrhs : Tendsto
        (fun k : ℝ ↦ 2 * k ^ 2 + 2 * Real.sqrt (2 * ε) * (u k / Real.sin (u k)) * Real.cos (u k))
        l (nhds (0 + 2 * Real.sqrt (2 * ε) * 1 * 1)) :=
      hk2_lim.add ((tendsto_const_nhds.mul hu_div_sin_lim).mul hcos_lim)
    rw [show 0 + 2 * Real.sqrt (2 * ε) * 1 * 1 = 2 * Real.sqrt (2 * ε) by ring] at hrhs
    exact hrhs.congr' (hepsRa_formula.mono fun _ h ↦ h.symm)
  have hRa_lim : Tendsto Ra₀ l (nhds ((2 * Real.sqrt (2 * ε)) / ε)) := by
    have hdiv := hepsRa_lim.div_const ε
    refine hdiv.congr fun k ↦ ?_
    field_simp [hε.ne']
  have hlim_eq : (2 * Real.sqrt (2 * ε)) / ε = 2 * Real.sqrt 2 / ε ^ ((1 : ℝ) / 2) := by
    have hsqrt_2ε : Real.sqrt (2 * ε) = Real.sqrt 2 * ε ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ε]
    have heps_half_ne : ε ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    have heps_sq : (ε ^ ((1 : ℝ) / 2)) ^ 2 = ε := rpow_half_sq (le_of_lt hε)
    calc (2 * Real.sqrt (2 * ε)) / ε
        = (2 * (Real.sqrt 2 * ε ^ ((1 : ℝ) / 2))) / ((ε ^ ((1 : ℝ) / 2)) ^ 2) := by
          rw [hsqrt_2ε, heps_sq]
      _ = 2 * Real.sqrt 2 / ε ^ ((1 : ℝ) / 2) := by
          field_simp [heps_half_ne]
  rwa [hlim_eq] at hRa_lim

/-! ### Case (ii): `ε^{1/2} ≳ k_⊥^2 ≳ ε^2` System, Profiles & Eigenvalue (Eqs. (3.9)–(3.11)) -/

/-- Leading-order linear stability ODE system with Ekman pumping boundary conditions in Case (ii)
(`ε^{1/2} ≳ k_⊥^2 ≳ ε^2`), where horizontal diffusion of `ψ₀` is subdominant (`∂_Z w₀ = 0`),
`ψ₀ = k_⊥ ^ (-2) * ε ^ (-1/2) * ψ_check₀`, `θ₀ = k_⊥ ^ (-2) * θ_check₀`, and
`Ra_hat₀ = ε ^ (1 / 2) * Ra₀` (Section 3.2, Eqs. (3.9) and (3.6)). -/
@[expose, nolint defsWithUnderscore]
def IsCase2Mode (ε σ _k_perp Ra₀ : ℝ) (w₀ ψ_check₀ θ_check₀ : ℝ → ℝ) : Prop :=
  (∀ Z ∈ Ioo (0 : ℝ) 1, deriv w₀ Z = 0) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1, deriv ψ_check₀ Z = ((ε ^ ((1 : ℝ) / 2) * Ra₀) / σ) * θ_check₀ Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1, w₀ Z = θ_check₀ Z / σ) ∧
  w₀ 0 = -(1 / Real.sqrt 2) * ψ_check₀ 0 ∧
  w₀ 1 = (1 / Real.sqrt 2) * ψ_check₀ 1

lemma isCase2Mode_def (ε σ k_perp Ra₀ : ℝ) (w₀ ψ_check₀ θ_check₀ : ℝ → ℝ) :
    IsCase2Mode ε σ k_perp Ra₀ w₀ ψ_check₀ θ_check₀ ↔
      (∀ Z ∈ Ioo (0 : ℝ) 1, deriv w₀ Z = 0) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, deriv ψ_check₀ Z = ((ε ^ ((1 : ℝ) / 2) * Ra₀) / σ) * θ_check₀ Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, w₀ Z = θ_check₀ Z / σ) ∧
      w₀ 0 = -(1 / Real.sqrt 2) * ψ_check₀ 0 ∧
      w₀ 1 = (1 / Real.sqrt 2) * ψ_check₀ 1 := Iff.rfl

/-- Case (ii) vertical velocity profile `w₀(Z) = A` (Section 3.2, Eq. (3.10a)). -/
@[expose, nolint defsWithUnderscore]
def case2W₀ (A _Z : ℝ) : ℝ := A

/-- Case (ii) unrescaled streamfunction profile `ψ₀(Z) = A * (Ra₀ / k_⊥ ^ 2) * (Z - 1 / 2)`
(Section 3.2, Eq. (3.10b)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case2Psi₀ (A k_perp Ra₀ Z : ℝ) : ℝ :=
  A * (Ra₀ / k_perp ^ 2) * (Z - 1 / 2)

/-- Case (ii) rescaled streamfunction profile `ψ_check₀(Z) = A * (ε ^ (1 / 2) * Ra₀) * (Z - 1 / 2)`
(Section 3.2, Eq. (3.10b)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case2PsiCheck₀ (A ε Ra₀ Z : ℝ) : ℝ :=
  A * (ε ^ ((1 : ℝ) / 2) * Ra₀) * (Z - 1 / 2)

/-- Case (ii) unrescaled temperature profile `θ₀(Z) = (σ * A) / k_⊥ ^ 2`
(Section 3.2, Eq. (3.10c)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case2Theta₀ (A σ k_perp _Z : ℝ) : ℝ :=
  (σ * A) / k_perp ^ 2

/-- Case (ii) rescaled temperature profile `θ_check₀(Z) = σ * A`
(Section 3.2, Eq. (3.9c) and Eq. (3.10c)). -/
@[expose, nolint defsWithUnderscore]
def case2ThetaCheck₀ (A σ _Z : ℝ) : ℝ :=
  σ * A

/-- Case (ii) rescaled critical Rayleigh number `Ra_hat₀ = 2 * √2` (Section 3.2, Eq. (3.11)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case2RaHat₀ : ℝ :=
  2 * Real.sqrt 2

/-- Case (ii) critical Rayleigh number `Ra₀ = 2 * √2 / ε ^ (1 / 2)` (Section 3.2, Eq. (3.11)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case2Ra₀ (ε : ℝ) : ℝ :=
  2 * Real.sqrt 2 / ε ^ ((1 : ℝ) / 2)

@[simp]
lemma case2W₀_apply (A Z : ℝ) : case2W₀ A Z = A := rfl

@[simp]
lemma case2Psi₀_apply (A k_perp Ra₀ Z : ℝ) :
    case2Psi₀ A k_perp Ra₀ Z = A * (Ra₀ / k_perp ^ 2) * (Z - 1 / 2) := rfl

@[simp]
lemma case2PsiCheck₀_apply (A ε Ra₀ Z : ℝ) :
    case2PsiCheck₀ A ε Ra₀ Z = A * (ε ^ ((1 : ℝ) / 2) * Ra₀) * (Z - 1 / 2) := rfl

@[simp]
lemma case2Theta₀_apply (A σ k_perp Z : ℝ) :
    case2Theta₀ A σ k_perp Z = (σ * A) / k_perp ^ 2 := rfl

@[simp]
lemma case2ThetaCheck₀_apply (A σ Z : ℝ) :
    case2ThetaCheck₀ A σ Z = σ * A := rfl

@[simp]
lemma case2RaHat₀_apply : case2RaHat₀ = 2 * Real.sqrt 2 := rfl

@[simp]
lemma case2Ra₀_apply (ε : ℝ) : case2Ra₀ ε = 2 * Real.sqrt 2 / ε ^ ((1 : ℝ) / 2) := rfl

/-- Relation `ε ^ (1 / 2) * case2Ra₀ ε = case2RaHat₀` for `0 < ε` (Section 3.2, Eq. (3.11)). -/
theorem case1RaHat₀_case2Ra₀ {ε : ℝ} (hε : 0 < ε) :
    case1RaHat₀ ε (case2Ra₀ ε) = case2RaHat₀ := by
  have heps_half_ne : ε ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  rw [case1RaHat₀_apply, case2Ra₀_apply, case2RaHat₀_apply]
  field_simp [heps_half_ne]

/-- Unrescaled Case (ii) streamfunction `ψ₀ = k_⊥ ^ (-2) * ε ^ (-1/2) * ψ_check₀`
(Section 3.2, Eq. (3.10b)). -/
theorem case2Psi₀_eq_rescaled {ε k_perp : ℝ} (hε : 0 < ε) (hk : k_perp ≠ 0) (A Ra₀ Z : ℝ) :
    case2Psi₀ A k_perp Ra₀ Z =
      k_perp ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2) * case2PsiCheck₀ A ε Ra₀ Z := by
  have heps_half_ne : ε ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have heps_nhalf_eq : ε ^ (-(1 : ℝ) / 2) = (ε ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hε)]
  have hk_zpow : k_perp ^ (-2 : ℤ) = (k_perp ^ 2)⁻¹ := by norm_cast
  rw [case2Psi₀_apply, case2PsiCheck₀_apply, hk_zpow, heps_nhalf_eq]
  field_simp [hk, heps_half_ne]

/-- Unrescaled Case (ii) temperature `θ₀ = k_⊥ ^ (-2) * θ_check₀` (Section 3.2, Eq. (3.10c)). -/
theorem case2Theta₀_eq_rescaled {k_perp : ℝ} (hk : k_perp ≠ 0) (A σ Z : ℝ) :
    case2Theta₀ A σ k_perp Z = k_perp ^ (-2 : ℤ) * case2ThetaCheck₀ A σ Z := by
  have hk_zpow : k_perp ^ (-2 : ℤ) = (k_perp ^ 2)⁻¹ := by norm_cast
  rw [case2Theta₀_apply, case2ThetaCheck₀_apply, hk_zpow]
  field_simp [hk]

/-- Forward verification for Case (ii) (Section 3.2, Eqs. (3.9)–(3.11)): for `0 < ε`, `σ ≠ 0`,
and any `k_⊥, A : ℝ`, the profiles
`(case2W₀ A, case2PsiCheck₀ A ε (case2Ra₀ ε), case2ThetaCheck₀ A σ)`
solve `IsCase2Mode` with `Ra₀ = case2Ra₀ ε`. -/
theorem isCase2Mode_eigenfunction {ε σ : ℝ} (hε : 0 < ε) (hσ : σ ≠ 0)
    (k_perp A : ℝ) :
    IsCase2Mode ε σ k_perp (case2Ra₀ ε)
      (case2W₀ A)
      (case2PsiCheck₀ A ε (case2Ra₀ ε))
      (case2ThetaCheck₀ A σ) := by
  have heps_half_ne : ε ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Z _
    exact deriv_const Z A
  · intro Z _
    have hpsi : HasDerivAt (case2PsiCheck₀ A ε (case2Ra₀ ε))
        (A * (ε ^ ((1 : ℝ) / 2) * case2Ra₀ ε) * (1 - 0)) Z :=
      ((hasDerivAt_id Z).sub (hasDerivAt_const Z ((1 : ℝ) / 2))).const_mul
        (A * (ε ^ ((1 : ℝ) / 2) * case2Ra₀ ε))
    rw [hpsi.deriv, case2ThetaCheck₀_apply]
    field_simp [hσ]
    ring
  · intro Z _
    rw [case2W₀_apply, case2ThetaCheck₀_apply]
    field_simp [hσ]
  · rw [case2W₀_apply, case2PsiCheck₀_apply, case2Ra₀_apply]
    field_simp [heps_half_ne, hsqrt2_ne]
    nlinarith [hsqrt2_sq]
  · rw [case2W₀_apply, case2PsiCheck₀_apply, case2Ra₀_apply]
    field_simp [heps_half_ne, hsqrt2_ne]
    nlinarith [hsqrt2_sq]

/-- Necessity, uniqueness, and full characterization for Case (ii) (Section 3.2, Eqs. (3.9)–(3.11)):
for `0 < ε`, `σ ≠ 0`, and functions `(w₀, ψ_check₀, θ_check₀)` continuous on `[0, 1]` and
differentiable on `(0, 1)`, `IsCase2Mode ε σ k_⊥ Ra₀ w₀ ψ_check₀ θ_check₀` holds if and only if
there exists `A : ℝ` such that `A * (Ra₀ - case2Ra₀ ε) = 0` and `(w₀, ψ_check₀, θ_check₀)` agrees
with `(case2W₀ A, case2PsiCheck₀ A ε Ra₀, case2ThetaCheck₀ A σ)`. -/
theorem isCase2Mode_iff {ε σ : ℝ} (hε : 0 < ε) (hσ : σ ≠ 0) (k_perp Ra₀ : ℝ)
    {w₀ ψ_check₀ θ_check₀ : ℝ → ℝ}
    (hw_cont : ContinuousOn w₀ (Icc 0 1)) (hw_diff : DifferentiableOn ℝ w₀ (Ioo 0 1))
    (hψ_cont : ContinuousOn ψ_check₀ (Icc 0 1))
    (hψ_diff : DifferentiableOn ℝ ψ_check₀ (Ioo 0 1)) :
    IsCase2Mode ε σ k_perp Ra₀ w₀ ψ_check₀ θ_check₀ ↔
      ∃ A : ℝ,
        A * (Ra₀ - case2Ra₀ ε) = 0 ∧
        (∀ Z ∈ Icc (0 : ℝ) 1, w₀ Z = case2W₀ A Z) ∧
        (∀ Z ∈ Icc (0 : ℝ) 1, ψ_check₀ Z = case2PsiCheck₀ A ε Ra₀ Z) ∧
        (∀ Z ∈ Ioo (0 : ℝ) 1, θ_check₀ Z = case2ThetaCheck₀ A σ Z) := by
  have heps_half_ne : ε ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3, hb0, hb1⟩
    let A : ℝ := w₀ 0
    have hw_eq : ∀ Z ∈ Icc (0 : ℝ) 1, w₀ Z = case2W₀ A Z :=
      eq_const_of_deriv_eq_zero_on_Icc hw_cont hw_diff h1
    have hθ_eq : ∀ Z ∈ Ioo (0 : ℝ) 1, θ_check₀ Z = case2ThetaCheck₀ A σ Z := by
      intro Z hZ
      have h3Z := h3 Z hZ
      rw [hw_eq Z (Ioo_subset_Icc_self hZ), case2W₀_apply] at h3Z
      rw [case2ThetaCheck₀_apply]
      field_simp [hσ] at h3Z ⊢
      linarith
    have hdψ_const : ∀ Z ∈ Ioo (0 : ℝ) 1,
        deriv ψ_check₀ Z = A * (ε ^ ((1 : ℝ) / 2) * Ra₀) := by
      intro Z hZ
      rw [h2 Z hZ, hθ_eq Z hZ, case2ThetaCheck₀_apply]
      field_simp [hσ]
    have hψ_aff := eq_affine_of_deriv_eq_const_on_Icc hψ_cont hψ_diff hdψ_const
    have hψ0_eq : ψ_check₀ 0 = -Real.sqrt 2 * A := by
      have hb0' : A = -(1 / Real.sqrt 2) * ψ_check₀ 0 := hb0
      field_simp [hsqrt2_ne] at hb0' ⊢
      linarith
    have hψ1_eq : ψ_check₀ 1 = Real.sqrt 2 * A := by
      have hw1_eq : w₀ 1 = A := hw_eq 1 ⟨zero_le_one, le_rfl⟩
      have hb1' : A = (1 / Real.sqrt 2) * ψ_check₀ 1 := hw1_eq ▸ hb1
      field_simp [hsqrt2_ne] at hb1' ⊢
      linarith
    have hdisp : A * (Ra₀ - case2Ra₀ ε) = 0 := by
      have h1_aff := hψ_aff 1 ⟨zero_le_one, le_rfl⟩
      rw [hψ1_eq, hψ0_eq] at h1_aff
      rw [case2Ra₀_apply]
      field_simp [heps_half_ne] at h1_aff ⊢
      nlinarith [hsqrt2_sq]
    have hψ_eq : ∀ Z ∈ Icc (0 : ℝ) 1, ψ_check₀ Z = case2PsiCheck₀ A ε Ra₀ Z := by
      intro Z hZ
      rw [hψ_aff Z hZ, hψ0_eq, case2PsiCheck₀_apply]
      have hRa_id : A * (ε ^ ((1 : ℝ) / 2) * Ra₀) = A * (2 * Real.sqrt 2) := by
        rw [case2Ra₀_apply] at hdisp
        field_simp [heps_half_ne] at hdisp ⊢
        linarith
      calc -Real.sqrt 2 * A + A * (ε ^ ((1 : ℝ) / 2) * Ra₀) * Z
          = -Real.sqrt 2 * A + (A * (ε ^ ((1 : ℝ) / 2) * Ra₀)) * (Z - 1 / 2) +
              (A * (ε ^ ((1 : ℝ) / 2) * Ra₀)) * (1 / 2) := by ring
        _ = -Real.sqrt 2 * A + (A * (ε ^ ((1 : ℝ) / 2) * Ra₀)) * (Z - 1 / 2) +
              (A * (2 * Real.sqrt 2)) * (1 / 2) := by rw [hRa_id]
        _ = A * (ε ^ ((1 : ℝ) / 2) * Ra₀) * (Z - 1 / 2) := by ring
    exact ⟨A, hdisp, hw_eq, hψ_eq, hθ_eq⟩
  · rintro ⟨A, hdisp, hw_eq, hψ_eq, hθ_eq⟩
    rcases mul_eq_zero.mp hdisp with rfl | hRa_sub
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro Z hZ
        have heq : w₀ =ᶠ[nhds Z] fun _ : ℝ ↦ (0 : ℝ) := by
          filter_upwards [Ioo_mem_nhds hZ.1 hZ.2] with x hx
          rw [hw_eq x (Ioo_subset_Icc_self hx), case2W₀_apply]
        rw [heq.deriv_eq, deriv_const]
      · intro Z hZ
        have heq : ψ_check₀ =ᶠ[nhds Z] fun _ : ℝ ↦ (0 : ℝ) := by
          filter_upwards [Ioo_mem_nhds hZ.1 hZ.2] with x hx
          rw [hψ_eq x (Ioo_subset_Icc_self hx), case2PsiCheck₀_apply]
          ring
        rw [heq.deriv_eq, deriv_const, hθ_eq Z hZ, case2ThetaCheck₀_apply]
        ring
      · intro Z hZ
        rw [hw_eq Z (Ioo_subset_Icc_self hZ), hθ_eq Z hZ, case2W₀_apply, case2ThetaCheck₀_apply]
        ring
      · rw [hw_eq 0 ⟨le_rfl, zero_le_one⟩, hψ_eq 0 ⟨le_rfl, zero_le_one⟩,
          case2W₀_apply, case2PsiCheck₀_apply]
        ring
      · rw [hw_eq 1 ⟨zero_le_one, le_rfl⟩, hψ_eq 1 ⟨zero_le_one, le_rfl⟩,
          case2W₀_apply, case2PsiCheck₀_apply]
        ring
    · have hRa_eq : Ra₀ = case2Ra₀ ε := sub_eq_zero.mp hRa_sub
      subst hRa_eq
      obtain ⟨he1, he2, he3, heb0, heb1⟩ := isCase2Mode_eigenfunction hε hσ k_perp A
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro Z hZ
        have heq : w₀ =ᶠ[nhds Z] case2W₀ A := by
          filter_upwards [Ioo_mem_nhds hZ.1 hZ.2] with x hx
          exact hw_eq x (Ioo_subset_Icc_self hx)
        rw [heq.deriv_eq]
        exact he1 Z hZ
      · intro Z hZ
        have heq : ψ_check₀ =ᶠ[nhds Z] case2PsiCheck₀ A ε (case2Ra₀ ε) := by
          filter_upwards [Ioo_mem_nhds hZ.1 hZ.2] with x hx
          exact hψ_eq x (Ioo_subset_Icc_self hx)
        rw [heq.deriv_eq, hθ_eq Z hZ]
        exact he2 Z hZ
      · intro Z hZ
        rw [hw_eq Z (Ioo_subset_Icc_self hZ), hθ_eq Z hZ]
        exact he3 Z hZ
      · rw [hw_eq 0 ⟨le_rfl, zero_le_one⟩, hψ_eq 0 ⟨le_rfl, zero_le_one⟩]
        exact heb0
      · rw [hw_eq 1 ⟨zero_le_one, le_rfl⟩, hψ_eq 1 ⟨zero_le_one, le_rfl⟩]
        exact heb1

/-- Nontrivial Case (ii) modes uniquely determine the critical Rayleigh number
`Ra₀ = case2Ra₀ ε = 2 * √2 / ε ^ (1 / 2)` and a unique nonzero amplitude `A ≠ 0`
(Section 3.2, Eqs. (3.10)–(3.11)). -/
theorem exists_amplitude_of_isCase2Mode {ε σ : ℝ} (hε : 0 < ε) (hσ : σ ≠ 0) (k_perp Ra₀ : ℝ)
    {w₀ ψ_check₀ θ_check₀ : ℝ → ℝ}
    (hw_cont : ContinuousOn w₀ (Icc 0 1)) (hw_diff : DifferentiableOn ℝ w₀ (Ioo 0 1))
    (hψ_cont : ContinuousOn ψ_check₀ (Icc 0 1))
    (hψ_diff : DifferentiableOn ℝ ψ_check₀ (Ioo 0 1))
    (hmode : IsCase2Mode ε σ k_perp Ra₀ w₀ ψ_check₀ θ_check₀)
    (hnontriv : ∃ Z ∈ Icc (0 : ℝ) 1, w₀ Z ≠ 0) :
    ∃! A : ℝ,
      A ≠ 0 ∧
      Ra₀ = case2Ra₀ ε ∧
      (∀ Z ∈ Icc (0 : ℝ) 1, w₀ Z = case2W₀ A Z) ∧
      (∀ Z ∈ Icc (0 : ℝ) 1, ψ_check₀ Z = case2PsiCheck₀ A ε Ra₀ Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, θ_check₀ Z = case2ThetaCheck₀ A σ Z) := by
  obtain ⟨A, hdisp, hw_eq, hψ_eq, hθ_eq⟩ :=
    (isCase2Mode_iff hε hσ k_perp Ra₀ hw_cont hw_diff hψ_cont hψ_diff).mp hmode
  have hA_ne : A ≠ 0 := by
    intro hA0
    obtain ⟨Z, hZ, hwZ⟩ := hnontriv
    apply hwZ
    rw [hw_eq Z hZ, hA0, case2W₀_apply]
  have hRa_eq : Ra₀ = case2Ra₀ ε :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdisp).resolve_left hA_ne)
  refine ⟨A, ⟨hA_ne, hRa_eq, hw_eq, hψ_eq, hθ_eq⟩, ?_⟩
  intro A' ⟨_, _, hw', _, _⟩
  have h0 := hw' 0 ⟨le_rfl, zero_le_one⟩
  rw [hw_eq 0 ⟨le_rfl, zero_le_one⟩, case2W₀_apply, case2W₀_apply] at h0
  exact h0.symm

end Papers.arxiv_2501_01543

end
