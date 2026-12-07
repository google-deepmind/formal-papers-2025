module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Tan, Weizhen Wang, Andrea L.
   Bertozzi, Ernest K. Ryu, "STORK: Faster Diffusion And Flow Matching Sampling By Resolving
   Both Stiffness And Structure-Dependence", arXiv:2505.24210 (v2),
   https://arxiv.org/abs/2505.24210. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.GegenbauerStabilized
public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree
public import PaperLib.NumericalAnalysis.TimeIntegration.SDIRK

/-!
# Literal ROCK4 Errata, Repaired Explicit ROCK4 Tableaus, and Euler Collapse

Formalization of the literal `eqn:rock4` recursion (Section 3.1) and `w_4` polynomial formula
(Appendix C `app:srk_derivation`) from Tan–Wang–Bertozzi–Ryu (`arXiv:2505.24210v2`,
`iclr2026_conference.tex`), together with machine-checked disproofs of fourth-order accuracy for
both literal formulas, the repaired `s`-stage explicit ROCK4 Butcher tableau combining the
`(s - 4)`-stage Chebyshev three-term recurrence (`κ_j = -1 - ν_j`) with a 4-stage explicit
finishing tableau, verification of a concrete rational 5-stage ROCK4 Butcher tableau of order 4,
and the `s = 1` Euler collapse (Appendix D.1).

## Main declarations

* `Papers.«arxiv-2505.24210».literalRock4Stages`,
  `Papers.«arxiv-2505.24210».literalRock4Step`,
  `Papers.«arxiv-2505.24210».literalRock4Step_five_monomial`,
  `Papers.«arxiv-2505.24210».literalRock4Step_five_order_three_forces_two_ninths`,
  `Papers.«arxiv-2505.24210».not_literalRock4Step_five_fourth_order`:
  literal `eqn:rock4` recursion and proof that at `s = 5` no parameter choices achieve
  fourth-order accuracy on `v(t, x) = t^k` (`k ∈ {1, 2, 3}`).
* `Papers.«arxiv-2505.24210».literalRock4W4`,
  `Papers.«arxiv-2505.24210».not_literalRock4W4_order_four`,
  `Papers.«arxiv-2505.24210».repairedRock4W4`,
  `Papers.«arxiv-2505.24210».repairedRock4W4_zero`:
  disproof of normalization `w_4(0) = 1` for literal `w_4` (`iclr2026_conference.tex:942`)
  and repaired polynomial `w_4(z)` with `w_4(0) = 1`.
* `Papers.«arxiv-2505.24210».rock4ChebMatrixRaw`,
  `Papers.«arxiv-2505.24210».rock4ChebNode`,
  `Papers.«arxiv-2505.24210».rock4Tableau`,
  `Papers.«arxiv-2505.24210».rock4Tableau_isExplicit`,
  `Papers.«arxiv-2505.24210».rock4Tableau_isNodeConsistent`:
  repaired `s`-stage explicit ROCK4 Butcher tableau (`s ≥ 5`, with `rkg2Tableau s` fallback for
  `s < 5`).
* `Papers.«arxiv-2505.24210».rock4FinishMatrix5`,
  `Papers.«arxiv-2505.24210».rock4FinishWeights5`,
  `Papers.«arxiv-2505.24210».rock4FinishNodes5`,
  `Papers.«arxiv-2505.24210».rock4Tableau5`,
  `Papers.«arxiv-2505.24210».rock4Tableau5_eq_rock4Tableau`,
  `Papers.«arxiv-2505.24210».rock4Tableau5_isExplicit`,
  `Papers.«arxiv-2505.24210».rock4Tableau5_isNodeConsistent`,
  `Papers.«arxiv-2505.24210».rock4Tableau5_isOrderOne`,
  `Papers.«arxiv-2505.24210».rock4Tableau5_isOrderTwo`,
  `Papers.«arxiv-2505.24210».rock4Tableau5_isOrderThree`,
  `Papers.«arxiv-2505.24210».rock4Tableau5_isOrderFour`,
  `Papers.«arxiv-2505.24210».rock4Tableau5_isOrder_four`:
  concrete rational 5-stage ROCK4 Butcher tableau and full order-4 verification.
* `Papers.«arxiv-2505.24210».explicitStepNonauto_one_eq_euler`,
  `Papers.«arxiv-2505.24210».explicitStep_one_eq_euler`,
  `Papers.«arxiv-2505.24210».explicitStepNonauto_one_eq_forwardEuler`,
  `Papers.«arxiv-2505.24210».not_rkg2W1_one_defined`,
  `Papers.«arxiv-2505.24210».not_rkg2Weight_one_euler`,
  `Papers.«arxiv-2505.24210».literalRock4Step_one_eq_euler_iff`:
  `s = 1` Euler step collapse (`iclr2026_conference.tex:958`) and `s = 1` parameter errata.

## Source correspondence (`arXiv:2505.24210v2`, `iclr2026_conference.tex`)

* Section 3.1 (`eqn:rock4`): `literalRock4Stages`, `literalRock4Step`,
  `literalRock4Step_one_eq`, `not_literalRock4Step_five_fourth_order`.
* Appendix C (`app:srk_derivation`): `literalRock4W4`, `not_literalRock4W4_order_four`,
  `repairedRock4W4`, `repairedRock4W4_zero`, `rock4Tableau`, `rock4Tableau5`,
  `rock4Tableau5_isOrder_four`.
* Appendix D.1 (`app:comparison`): `explicitStepNonauto_one_eq_euler`,
  `explicitStep_one_eq_euler`, `explicitStepNonauto_one_eq_forwardEuler`,
  `not_rkg2W1_one_defined`, `not_rkg2Weight_one_euler`, `literalRock4Step_one_eq_euler_iff`.
See `README.md` (`## Formalization Notes`) for details on source discrepancies.
-/

public section

namespace Papers.arxiv_2505_24210

open NumericalAnalysis

/-! ### Literal `eqn:rock4` Recursion and Erratum 3 Disproofs -/

/-- Literal stage recursion `Y_j` from Equation `(eqn:rock4)` (`iclr2026_conference.tex:571-578`):
`Y₀ = x₀`, `Y₁ = x₀ - (h * μ 1) • v t₀ x₀`, the three-term branch for `2 ≤ j ≤ s - 4`, and
`Y_j = Y_{s-4} - (h * μ j) • v (t₀ - h * c (j - 1)) Y_{j-1}` for `j > s - 4`. -/
noncomputable def literalRock4Stages {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (μ ν κ c : ℕ → ℝ) (v : ℝ → E → E) (t₀ h : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | 1 => x₀ - (h * μ 1) • v t₀ x₀
  | j + 2 =>
    let Y1 := literalRock4Stages s μ ν κ c v t₀ h x₀ (j + 1)
    let Y0 := literalRock4Stages s μ ν κ c v t₀ h x₀ j
    if _hj : j + 2 ≤ s - 4 then
      -(h * μ (j + 2)) • v (t₀ - h * c (j + 1)) Y1 - ν (j + 2) • Y1 - κ (j + 2) • Y0
    else
      let Ybase := literalRock4Stages s μ ν κ c v t₀ h x₀ (s - 4)
      Ybase - (h * μ (j + 2)) • v (t₀ - h * c (j + 1)) Y1
termination_by n => n
decreasing_by all_goals omega

/-- Stage 0 of `literalRock4Stages` equals `x₀`. -/
@[simp, grind =]
lemma literalRock4Stages_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (μ ν κ c : ℕ → ℝ) (v : ℝ → E → E) (t₀ h : ℝ) (x₀ : E) :
    literalRock4Stages s μ ν κ c v t₀ h x₀ 0 = x₀ := by
  rw [literalRock4Stages]

/-- Stage 1 of `literalRock4Stages`. -/
@[simp, grind =]
lemma literalRock4Stages_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (μ ν κ c : ℕ → ℝ) (v : ℝ → E → E) (t₀ h : ℝ) (x₀ : E) :
    literalRock4Stages s μ ν κ c v t₀ h x₀ 1 = x₀ - (h * μ 1) • v t₀ x₀ := by
  rw [literalRock4Stages]

/-- Recursive step `j + 2` of `literalRock4Stages`. -/
lemma literalRock4Stages_add_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (μ ν κ c : ℕ → ℝ) (v : ℝ → E → E) (t₀ h : ℝ) (x₀ : E) (j : ℕ) :
    literalRock4Stages s μ ν κ c v t₀ h x₀ (j + 2) =
      if j + 2 ≤ s - 4 then
        -(h * μ (j + 2)) •
            v (t₀ - h * c (j + 1)) (literalRock4Stages s μ ν κ c v t₀ h x₀ (j + 1)) -
          ν (j + 2) • literalRock4Stages s μ ν κ c v t₀ h x₀ (j + 1) -
          κ (j + 2) • literalRock4Stages s μ ν κ c v t₀ h x₀ j
      else
        literalRock4Stages s μ ν κ c v t₀ h x₀ (s - 4) -
          (h * μ (j + 2)) •
            v (t₀ - h * c (j + 1)) (literalRock4Stages s μ ν κ c v t₀ h x₀ (j + 1)) := by
  conv_lhs => unfold literalRock4Stages
  split_ifs <;> rfl

/-- One-step update `Y_s` of the literal `eqn:rock4` recursion (`iclr2026_conference.tex:576`). -/
noncomputable def literalRock4Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (μ ν κ c : ℕ → ℝ) (v : ℝ → E → E) (t₀ h : ℝ) (x₀ : E) : E :=
  literalRock4Stages s μ ν κ c v t₀ h x₀ s

/-- Definitional unfolding of `literalRock4Step`. -/
lemma literalRock4Step_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (μ ν κ c : ℕ → ℝ) (v : ℝ → E → E) (t₀ h : ℝ) (x₀ : E) :
    literalRock4Step s μ ν κ c v t₀ h x₀ = literalRock4Stages s μ ν κ c v t₀ h x₀ s := by
  rfl

/-- At `s = 1`, `literalRock4Step` reduces to the single-stage step `x₀ - (h * μ 1) • v t₀ x₀`. -/
theorem literalRock4Step_one_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (μ ν κ c : ℕ → ℝ) (v : ℝ → E → E) (t₀ h : ℝ) (x₀ : E) :
    literalRock4Step 1 μ ν κ c v t₀ h x₀ = x₀ - (h * μ 1) • v t₀ x₀ := by
  rw [literalRock4Step_def, literalRock4Stages_one]

/-- At `s = 5`, evaluating `literalRock4Step` from `(0, 0)` on the time-only monomial field
`v t _ = t ^ k` (`k ≥ 1`) collapses to `-(h * μ 5) * (-h * c 4) ^ k`, erasing all intermediate
coefficients `μ 2, μ 3, μ 4` and nodes `c 1, c 2, c 3`. -/
theorem literalRock4Step_five_monomial (μ ν κ c : ℕ → ℝ) (h : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    literalRock4Step 5 μ ν κ c (fun t _ ↦ t ^ k) 0 h 0 = -(h * μ 5) * (-h * c 4) ^ k := by
  rw [literalRock4Step_def, literalRock4Stages_add_two]
  have hnot : ¬ (3 + 2 ≤ 5 - 4) := by omega
  rw [ite_eq_right hnot]
  have hk0 : k ≠ 0 := by omega
  have hbase : literalRock4Stages 5 μ ν κ c (fun t _ ↦ t ^ k) 0 h 0 (5 - 4) = 0 := by
    change literalRock4Stages 5 μ ν κ c (fun t _ ↦ t ^ k) 0 h 0 1 = 0
    rw [literalRock4Stages_one, zero_pow hk0, smul_zero, sub_zero]
  rw [hbase, zero_sub, zero_sub, smul_eq_mul,
    show (3 + 2 : ℕ) = 5 by rfl, show (3 + 1 : ℕ) = 4 by rfl]
  ring

/-- Consistency obstruction for 5-stage `literalRock4Step`: matching second- and third-order
monomials forces `μ 5 * c 4 ^ 3 = 2 / 9`, which cannot equal the fourth-order target `1 / 4`. -/
theorem literalRock4Step_five_order_three_forces_two_ninths {μ c : ℕ → ℝ}
    (h1 : μ 5 * c 4 = 1 / 2) (h2 : μ 5 * c 4 ^ 2 = 1 / 3) :
    μ 5 * c 4 ^ 3 = 2 / 9 ∧ (2 / 9 : ℝ) ≠ 1 / 4 := by
  have hc4 : c 4 = 2 / 3 := by
    have hmul : (1 / 2 : ℝ) * c 4 = 1 / 3 := by
      calc
        (1 / 2 : ℝ) * c 4 = (μ 5 * c 4) * c 4 := by rw [h1]
        _ = μ 5 * c 4 ^ 2 := by ring
        _ = 1 / 3 := h2
    linarith
  refine ⟨?_, by norm_num⟩
  calc
    μ 5 * c 4 ^ 3 = (μ 5 * c 4 ^ 2) * c 4 := by ring
    _ = (1 / 3) * (2 / 3) := by rw [h2, hc4]
    _ = 2 / 9 := by norm_num

private lemma abs_literalRock4Step_five_sub_exact (μ ν κ c : ℕ → ℝ) {h : ℝ} (hh : 0 < h)
    {k : ℕ} (hk : 1 ≤ k) :
    |literalRock4Step 5 μ ν κ c (fun t _ ↦ t ^ k) 0 h 0 - (-h) ^ (k + 1) / ((k : ℝ) + 1)| =
      h ^ (k + 1) * |μ 5 * c 4 ^ k - 1 / ((k : ℝ) + 1)| := by
  rw [literalRock4Step_five_monomial μ ν κ c h hk]
  have hfactor : -(h * μ 5) * (-h * c 4) ^ k - (-h) ^ (k + 1) / ((k : ℝ) + 1) =
      (-h) ^ (k + 1) * (μ 5 * c 4 ^ k - 1 / ((k : ℝ) + 1)) := by
    rw [mul_pow, pow_succ']
    ring
  rw [hfactor, abs_mul, abs_pow, abs_neg, abs_of_pos hh]

private lemma eq_of_pow_mul_abs_le_const_mul_pow_five {a C : ℝ} (hC : 0 ≤ C) {k : ℕ}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (hbound : ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      h ^ (k + 1) * |a - 1 / ((k : ℝ) + 1)| ≤ C * h ^ 5) :
    a = 1 / ((k : ℝ) + 1) := by
  set δ : ℝ := |a - 1 / ((k : ℝ) + 1)|
  by_contra hne
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  set h : ℝ := min 1 (δ / (2 * (C + 1)))
  have hh_pos : 0 < h := lt_min zero_lt_one (div_pos hδ (by linarith))
  have hh_le_one : h ≤ 1 := min_le_left _ _
  have hh_le_div : h ≤ δ / (2 * (C + 1)) := min_le_right _ _
  have hb := hbound h ⟨hh_pos, hh_le_one⟩
  have hdiv_pow : δ ≤ C * h ^ (4 - k) := by
    have hpow_pos : 0 < h ^ (k + 1) := pow_pos hh_pos (k + 1)
    have h5 : C * h ^ 5 = h ^ (k + 1) * (C * h ^ (4 - k)) := by
      have hk_eq : (k + 1) + (4 - k) = 5 := by omega
      calc
        C * h ^ 5 = C * h ^ ((k + 1) + (4 - k)) := by rw [hk_eq]
        _ = h ^ (k + 1) * (C * h ^ (4 - k)) := by rw [pow_add]; ring
    rw [h5] at hb
    exact le_of_mul_le_mul_left hb hpow_pos
  have hpow_le_h : h ^ (4 - k) ≤ h := by
    have hm : 1 ≤ 4 - k := by omega
    simpa [pow_one] using pow_le_pow_of_le_one hh_pos.le hh_le_one hm
  have hδ_le_Ch : δ ≤ C * h := hdiv_pow.trans (mul_le_mul_of_nonneg_left hpow_le_h hC)
  have hCh_lt : C * h < δ := by
    have h1 : C * h ≤ C * (δ / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hh_le_div hC
    have h2 : C * (δ / (2 * (C + 1))) < (C + 1) * (δ / (2 * (C + 1))) := by
      exact mul_lt_mul_of_pos_right (lt_add_one C) (div_pos hδ (by linarith))
    have h3 : (C + 1) * (δ / (2 * (C + 1))) = δ / 2 := by
      have hne1 : C + 1 ≠ 0 := by linarith
      field_simp [hne1]
    linarith
  linarith

/-- **Erratum 3 Disproof (`iclr2026_conference.tex:571-578`)**: for ANY parameter choice
`μ ν κ c : ℕ → ℝ`, the literal 5-stage `eqn:rock4` scheme fails fourth-order accuracy `O(h^5)` on
the polynomial ODEs `dx/dt = t^k` (`k ∈ {1, 2, 3}`). -/
theorem not_literalRock4Step_five_fourth_order (μ ν κ c : ℕ → ℝ) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧
      ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ k ∈ ({1, 2, 3} : Finset ℕ),
        |literalRock4Step 5 μ ν κ c (fun t _ ↦ t ^ k) 0 h 0 -
            (-h) ^ (k + 1) / ((k : ℝ) + 1)| ≤ C * h ^ 5 := by
  rintro ⟨C, hC, hbound⟩
  have hmem1 : (1 : ℕ) ∈ ({1, 2, 3} : Finset ℕ) := by decide
  have hmem2 : (2 : ℕ) ∈ ({1, 2, 3} : Finset ℕ) := by decide
  have hmem3 : (3 : ℕ) ∈ ({1, 2, 3} : Finset ℕ) := by decide
  have hord1 : μ 5 * c 4 = 1 / 2 := by
    have hres := eq_of_pow_mul_abs_le_const_mul_pow_five (a := μ 5 * c 4 ^ 1) (k := 1) hC
      (by decide) (by decide) fun h hh ↦ by
        have hb := hbound h hh 1 hmem1
        rwa [abs_literalRock4Step_five_sub_exact μ ν κ c hh.1 (by decide)] at hb
    norm_num at hres
    exact hres
  have hord2 : μ 5 * c 4 ^ 2 = 1 / 3 := by
    have hres := eq_of_pow_mul_abs_le_const_mul_pow_five (a := μ 5 * c 4 ^ 2) (k := 2) hC
      (by decide) (by decide) fun h hh ↦ by
        have hb := hbound h hh 2 hmem2
        rwa [abs_literalRock4Step_five_sub_exact μ ν κ c hh.1 (by decide)] at hb
    norm_num at hres
    exact hres
  have hord3 : μ 5 * c 4 ^ 3 = 1 / 4 := by
    have hres := eq_of_pow_mul_abs_le_const_mul_pow_five (a := μ 5 * c 4 ^ 3) (k := 3) hC
      (by decide) (by decide) fun h hh ↦ by
        have hb := hbound h hh 3 hmem3
        rwa [abs_literalRock4Step_five_sub_exact μ ν κ c hh.1 (by decide)] at hb
    norm_num at hres
    exact hres
  have ⟨hforced, hne⟩ := literalRock4Step_five_order_three_forces_two_ninths hord1 hord2
  exact hne (hforced.symm.trans hord3)

/-- Literal `w_4` formula from `iclr2026_conference.tex:942`, which omits the variable `z` in every
factor and therefore ignores its third argument. -/
noncomputable def literalRock4W4 (z₁ z₂ _ : ℂ) : ℂ :=
  (1 - 1 / z₁) * (1 - 1 / star z₁) * (1 - 1 / z₂) * (1 - 1 / star z₂)

/-- Definitional unfolding of `literalRock4W4`. -/
lemma literalRock4W4_def (z₁ z₂ z : ℂ) :
    literalRock4W4 z₁ z₂ z =
      (1 - 1 / z₁) * (1 - 1 / star z₁) * (1 - 1 / z₂) * (1 - 1 / star z₂) := by
  rfl

/-- **Erratum (`iclr2026_conference.tex:942`)**: the literal `w_4` formula fails consistency
`w_4(0) = 1` at `z₁ = 2, z₂ = 2`, evaluating to `1 / 16 ≠ 1`. -/
theorem not_literalRock4W4_order_four :
    literalRock4W4 2 2 0 = 1 / 16 ∧ literalRock4W4 2 2 0 ≠ 1 := by
  rw [literalRock4W4_def]
  have hstar : star (2 : ℂ) = 2 := by simp
  rw [hstar]
  constructor <;> norm_num

/-- Repaired fourth-order ROCK4 stabilizing factor
`w_4(z) = (1 - z / z₁)(1 - z / conj z₁)(1 - z / z₂)(1 - z / conj z₂)`
(`iclr2026_conference.tex:942`). -/
noncomputable def repairedRock4W4 (z₁ z₂ z : ℂ) : ℂ :=
  (1 - z / z₁) * (1 - z / star z₁) * (1 - z / z₂) * (1 - z / star z₂)

/-- Definitional unfolding of `repairedRock4W4`. -/
lemma repairedRock4W4_def (z₁ z₂ z : ℂ) :
    repairedRock4W4 z₁ z₂ z =
      (1 - z / z₁) * (1 - z / star z₁) * (1 - z / z₂) * (1 - z / star z₂) := by
  rfl

/-- At `z = 0`, `repairedRock4W4` satisfies the required consistency normalization `w_4(0) = 1`. -/
@[simp]
theorem repairedRock4W4_zero (z₁ z₂ : ℂ) : repairedRock4W4 z₁ z₂ 0 = 1 := by
  simp [repairedRock4W4_def]

/-! ### Repaired `s`-Stage Explicit ROCK4 Tableau Construction -/

/-- Recursive Butcher matrix entries `A_{j, k}` (`k < j`) expanding the ROCK4 Chebyshev three-term
recurrence `Y_j = h μ_j f(Y_{j-1}) - ν_j Y_{j-1} - κ_j Y_{j-2}` with `κ_j = -1 - ν_j`. -/
noncomputable def rock4ChebMatrixRaw (μ ν : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, k => if k = 0 then μ 1 else 0
  | j + 2, k =>
    if k < j + 2 then
      if k = j + 1 then μ (j + 2)
      else -ν (j + 2) * rock4ChebMatrixRaw μ ν (j + 1) k -
        (-1 - ν (j + 2)) * rock4ChebMatrixRaw μ ν j k
    else 0

/-- Row 0 of `rock4ChebMatrixRaw` vanishes identically. -/
@[simp, grind =]
lemma rock4ChebMatrixRaw_zero (μ ν : ℕ → ℝ) (k : ℕ) : rock4ChebMatrixRaw μ ν 0 k = 0 := by
  rw [rock4ChebMatrixRaw]

/-- Row 1 of `rock4ChebMatrixRaw`. -/
@[simp, grind =]
lemma rock4ChebMatrixRaw_one (μ ν : ℕ → ℝ) (k : ℕ) :
    rock4ChebMatrixRaw μ ν 1 k = if k = 0 then μ 1 else 0 := by
  rw [rock4ChebMatrixRaw]

/-- Row `j + 2` of `rock4ChebMatrixRaw`. -/
lemma rock4ChebMatrixRaw_add_two (μ ν : ℕ → ℝ) (j k : ℕ) :
    rock4ChebMatrixRaw μ ν (j + 2) k =
      if k < j + 2 then
        if k = j + 1 then μ (j + 2)
        else -ν (j + 2) * rock4ChebMatrixRaw μ ν (j + 1) k -
          (-1 - ν (j + 2)) * rock4ChebMatrixRaw μ ν j k
      else 0 := by
  rw [rock4ChebMatrixRaw]

/-- Strict lower-triangularity of `rock4ChebMatrixRaw`: `A_{j, k} = 0` for `j ≤ k`. -/
theorem rock4ChebMatrixRaw_eq_zero_of_le (μ ν : ℕ → ℝ) (j k : ℕ) (hjk : j ≤ k) :
    rock4ChebMatrixRaw μ ν j k = 0 := by
  cases j with
  | zero => rw [rock4ChebMatrixRaw_zero]
  | succ m =>
    cases m with
    | zero =>
      have hk : k ≠ 0 := by omega
      rw [rock4ChebMatrixRaw_one, ite_eq_right hk]
    | succ m' =>
      have hk : ¬ (k < m' + 2) := by omega
      rw [rock4ChebMatrixRaw_add_two, ite_eq_right hk]

/-- Stage abscissa `c_j = ∑_{k < j} A_{j, k}` of the ROCK4 Chebyshev three-term recurrence. -/
noncomputable def rock4ChebNode (μ ν : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, rock4ChebMatrixRaw μ ν j k

/-- Definitional unfolding of `rock4ChebNode`. -/
lemma rock4ChebNode_def (μ ν : ℕ → ℝ) (j : ℕ) :
    rock4ChebNode μ ν j = ∑ k ∈ Finset.range j, rock4ChebMatrixRaw μ ν j k := by
  rfl

/-- Initial Chebyshev node `c₀ = 0`. -/
@[simp, grind =]
lemma rock4ChebNode_zero (μ ν : ℕ → ℝ) : rock4ChebNode μ ν 0 = 0 := by
  simp [rock4ChebNode_def]

/-- First Chebyshev node `c₁ = μ 1`. -/
@[simp, grind =]
lemma rock4ChebNode_one (μ ν : ℕ → ℝ) : rock4ChebNode μ ν 1 = μ 1 := by
  simp [rock4ChebNode_def]

/-- Three-term Chebyshev node recurrence `c_{j+2} = μ_{j+2} - ν_{j+2} c_{j+1} - κ_{j+2} c_j`
with `κ_{j+2} = -1 - ν_{j+2}`. -/
theorem rock4ChebNode_add_two (μ ν : ℕ → ℝ) (j : ℕ) :
    rock4ChebNode μ ν (j + 2) =
      μ (j + 2) - ν (j + 2) * rock4ChebNode μ ν (j + 1) -
        (-1 - ν (j + 2)) * rock4ChebNode μ ν j := by
  rw [rock4ChebNode_def, Finset.sum_range_succ]
  have hlast : rock4ChebMatrixRaw μ ν (j + 2) (j + 1) = μ (j + 2) := by
    rw [rock4ChebMatrixRaw_add_two, ite_eq_left (by omega), ite_eq_left rfl]
  have hprev : ∀ k ∈ Finset.range (j + 1),
      rock4ChebMatrixRaw μ ν (j + 2) k =
        -ν (j + 2) * rock4ChebMatrixRaw μ ν (j + 1) k -
          (-1 - ν (j + 2)) * rock4ChebMatrixRaw μ ν j k := fun k hk ↦ by
    have hk1 : k < j + 1 := Finset.mem_range.mp hk
    rw [rock4ChebMatrixRaw_add_two, ite_eq_left (by omega), ite_eq_right (by omega)]
  have hpad : (∑ k ∈ Finset.range (j + 1), rock4ChebMatrixRaw μ ν j k) =
      rock4ChebNode μ ν j := by
    rw [Finset.sum_range_succ, rock4ChebMatrixRaw_eq_zero_of_le μ ν j j le_rfl, add_zero,
      rock4ChebNode_def]
  rw [hlast, Finset.sum_congr rfl hprev, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hpad]
  simp_rw [rock4ChebNode_def]
  ring

/-- Repaired `s`-stage ROCK4 Butcher tableau (`iclr2026_conference.tex:939-945`): for `s ≥ 5`,
stages `0, ..., s - 4` implement the Chebyshev three-term recurrence with `κ_j = -1 - ν_j` while
stages `s - 4, ..., s - 1` and the final readout apply the 4-stage explicit finishing Butcher
tableau `(aFin, bFin, cFin)` relative to stage `s - 4`. Falls back to `rkg2Tableau s` (`s < 5`). -/
noncomputable def rock4Tableau (s : ℕ) (μ ν : ℕ → ℝ)
    (aFin : Fin 4 → Fin 4 → ℝ) (bFin cFin : Fin 4 → ℝ) : ButcherTableau s :=
  if _hs : s < 5 then
    rkg2Tableau s
  else
    let m := s - 4
    { matrix := Matrix.of fun i j ↦
        if i.1 ≤ m then rock4ChebMatrixRaw μ ν i.1 j.1
        else if j.1 < m then rock4ChebMatrixRaw μ ν m j.1
        else aFin ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩
      weights := fun j ↦
        if j.1 < m then rock4ChebMatrixRaw μ ν m j.1
        else bFin ⟨j.1 - m, by omega⟩
      nodes := fun i ↦
        if i.1 ≤ m then rock4ChebNode μ ν i.1
        else rock4ChebNode μ ν m + cFin ⟨i.1 - m, by omega⟩ }

/-- Simplification of `rock4Tableau` when `s < 5`. -/
lemma rock4Tableau_of_lt_five {s : ℕ} (hs : s < 5) (μ ν : ℕ → ℝ)
    (aFin : Fin 4 → Fin 4 → ℝ) (bFin cFin : Fin 4 → ℝ) :
    rock4Tableau s μ ν aFin bFin cFin = rkg2Tableau s := by
  rw [rock4Tableau, dite_eq_left hs]

/-- Matrix entries of `rock4Tableau` when `5 ≤ s`. -/
lemma rock4Tableau_matrix_of_five_le {s : ℕ} (hs : 5 ≤ s) (μ ν : ℕ → ℝ)
    (aFin : Fin 4 → Fin 4 → ℝ) (bFin cFin : Fin 4 → ℝ) (i j : Fin s) :
    (rock4Tableau s μ ν aFin bFin cFin).matrix i j =
      if i.1 ≤ s - 4 then rock4ChebMatrixRaw μ ν i.1 j.1
      else if j.1 < s - 4 then rock4ChebMatrixRaw μ ν (s - 4) j.1
      else aFin ⟨i.1 - (s - 4), by omega⟩ ⟨j.1 - (s - 4), by omega⟩ := by
  have hnot : ¬ (s < 5) := by omega
  rw [rock4Tableau, dite_eq_right hnot]
  rfl

/-- Weights of `rock4Tableau` when `5 ≤ s`. -/
lemma rock4Tableau_weights_of_five_le {s : ℕ} (hs : 5 ≤ s) (μ ν : ℕ → ℝ)
    (aFin : Fin 4 → Fin 4 → ℝ) (bFin cFin : Fin 4 → ℝ) (j : Fin s) :
    (rock4Tableau s μ ν aFin bFin cFin).weights j =
      if j.1 < s - 4 then rock4ChebMatrixRaw μ ν (s - 4) j.1
      else bFin ⟨j.1 - (s - 4), by omega⟩ := by
  have hnot : ¬ (s < 5) := by omega
  rw [rock4Tableau, dite_eq_right hnot]

/-- Nodes of `rock4Tableau` when `5 ≤ s`. -/
lemma rock4Tableau_nodes_of_five_le {s : ℕ} (hs : 5 ≤ s) (μ ν : ℕ → ℝ)
    (aFin : Fin 4 → Fin 4 → ℝ) (bFin cFin : Fin 4 → ℝ) (i : Fin s) :
    (rock4Tableau s μ ν aFin bFin cFin).nodes i =
      if i.1 ≤ s - 4 then rock4ChebNode μ ν i.1
      else rock4ChebNode μ ν (s - 4) + cFin ⟨i.1 - (s - 4), by omega⟩ := by
  have hnot : ¬ (s < 5) := by omega
  rw [rock4Tableau, dite_eq_right hnot]

/-- `rock4Tableau s` is explicit whenever the 4-stage finishing matrix `aFin` is strictly
lower-triangular. -/
theorem rock4Tableau_isExplicit (s : ℕ) (μ ν : ℕ → ℝ)
    (aFin : Fin 4 → Fin 4 → ℝ) (bFin cFin : Fin 4 → ℝ)
    (haFin : ∀ k l : Fin 4, k ≤ l → aFin k l = 0) :
    (rock4Tableau s μ ν aFin bFin cFin).IsExplicit := by
  by_cases hs : s < 5
  · rw [rock4Tableau_of_lt_five hs]
    exact rkg2Tableau_isExplicit s
  · have hs5 : 5 ≤ s := by omega
    rw [ButcherTableau.isExplicit_iff]
    intro i j hij
    rw [rock4Tableau_matrix_of_five_le hs5]
    by_cases him : i.1 ≤ s - 4
    · rw [ite_eq_left him]
      exact rock4ChebMatrixRaw_eq_zero_of_le μ ν i.1 j.1 (Fin.le_def.mp hij)
    · rw [ite_eq_right him]
      have hjm : ¬ (j.1 < s - 4) := by have := Fin.le_def.mp hij; omega
      rw [ite_eq_right hjm]
      refine haFin _ _ ?_
      change i.1 - (s - 4) ≤ j.1 - (s - 4)
      have := Fin.le_def.mp hij
      omega

/-- `rock4Tableau s` (`5 ≤ s`) is node-consistent whenever the 4-stage finishing tableau
satisfies `cFin k = ∑ l, aFin k l`. -/
theorem rock4Tableau_isNodeConsistent {s : ℕ} (hs : 5 ≤ s) (μ ν : ℕ → ℝ)
    (aFin : Fin 4 → Fin 4 → ℝ) (bFin cFin : Fin 4 → ℝ)
    (hcFin : ∀ k : Fin 4, cFin k = ∑ l : Fin 4, aFin k l) :
    (rock4Tableau s μ ν aFin bFin cFin).IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  rw [rock4Tableau_nodes_of_five_le hs]
  simp_rw [rock4Tableau_matrix_of_five_le hs]
  by_cases him : i.1 ≤ s - 4
  · rw [ite_eq_left him, rock4ChebNode_def]
    simp_rw [ite_eq_left him]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ rock4ChebMatrixRaw μ ν i.1 k) s]
    refine Finset.sum_subset (Finset.range_mono i.2.le) fun k _ hki ↦ ?_
    rw [Finset.mem_range] at hki
    exact rock4ChebMatrixRaw_eq_zero_of_le μ ν i.1 k (Nat.le_of_not_lt hki)
  · rw [ite_eq_right him, rock4ChebNode_def, hcFin]
    simp_rw [ite_eq_right him]
    let g : ℕ → ℝ := fun k ↦
      if k < s - 4 then rock4ChebMatrixRaw μ ν (s - 4) k
      else if hk : k < s then aFin ⟨i.1 - (s - 4), by omega⟩ ⟨k - (s - 4), by omega⟩
      else 0
    have hsum :
        (∑ j : Fin s, if j.1 < s - 4 then rock4ChebMatrixRaw μ ν (s - 4) j.1
          else aFin ⟨i.1 - (s - 4), by omega⟩ ⟨j.1 - (s - 4), by omega⟩) =
        ∑ j : Fin s, g j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [g]
      split_ifs with h1 h2
      · rfl
      · rfl
      · exact absurd j.2 h2
    have hrange : Finset.range s = Finset.range ((s - 4) + 4) := congrArg Finset.range (by omega)
    rw [hsum, Fin.sum_univ_eq_sum_range g s, hrange, Finset.sum_range_add,
      ← Fin.sum_univ_eq_sum_range (fun l ↦ g (s - 4 + l)) 4]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < s - 4 := Finset.mem_range.mp hk
      dsimp only [g]
      rw [ite_eq_left hk']
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hnot : ¬ (s - 4 + l.1 < s - 4) := by omega
      have hlt : s - 4 + l.1 < s := by have := l.2; omega
      dsimp only [g]
      rw [ite_eq_right hnot, dite_eq_left hlt]
      congr 2
      ext
      simp

/-! ### Concrete Rational 5-Stage Fourth-Order ROCK4 Tableau -/

/-- Finishing `4 × 4` Butcher matrix for the 5-stage rational fourth-order ROCK4 method. -/
noncomputable def rock4FinishMatrix5 (k l : Fin 4) : ℝ :=
  match k.1, l.1 with
  | 1, 0 => 1 / 18
  | 2, 0 => -5 / 2
  | 2, 1 => 3
  | 3, 0 => 439 / 90
  | 3, 1 => -21 / 4
  | 3, 2 => 217 / 180
  | _, _ => 0

/-- Finishing quadrature weights for the 5-stage rational fourth-order ROCK4 method. -/
noncomputable def rock4FinishWeights5 (l : Fin 4) : ℝ :=
  match l.1 with
  | 0 => -2 / 3
  | 1 => 27 / 28
  | 2 => 5 / 12
  | _ => 5 / 42

/-- Finishing relative nodes for the 5-stage rational fourth-order ROCK4 method. -/
noncomputable def rock4FinishNodes5 (k : Fin 4) : ℝ :=
  match k.1 with
  | 0 => 0
  | 1 => 1 / 18
  | 2 => 1 / 2
  | _ => 5 / 6

/-- Concrete rational 5-stage explicit fourth-order ROCK4 Butcher tableau (`μ₁ = 1 / 6`)
from `iclr2026_conference.tex:939-945`. -/
noncomputable def rock4Tableau5 : ButcherTableau 5 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 1 / 6
    | 2, 0 => 1 / 6
    | 2, 1 => 1 / 18
    | 3, 0 => 1 / 6
    | 3, 1 => -5 / 2
    | 3, 2 => 3
    | 4, 0 => 1 / 6
    | 4, 1 => 439 / 90
    | 4, 2 => -21 / 4
    | 4, 3 => 217 / 180
    | _, _ => 0
  weights := fun i ↦ match i.1 with
    | 0 => 1 / 6
    | 1 => -2 / 3
    | 2 => 27 / 28
    | 3 => 5 / 12
    | _ => 5 / 42
  nodes := fun i ↦ match i.1 with
    | 0 => 0
    | 1 => 1 / 6
    | 2 => 2 / 9
    | 3 => 2 / 3
    | _ => 1

/-- Definitional unfolding of `rock4Tableau5`. -/
lemma rock4Tableau5_def :
    rock4Tableau5 =
      ⟨Matrix.of fun i j ↦ match i.1, j.1 with
          | 1, 0 => 1 / 6 | 2, 0 => 1 / 6 | 2, 1 => 1 / 18
          | 3, 0 => 1 / 6 | 3, 1 => -5 / 2 | 3, 2 => 3
          | 4, 0 => 1 / 6 | 4, 1 => 439 / 90 | 4, 2 => -21 / 4 | 4, 3 => 217 / 180
          | _, _ => 0,
        fun i ↦ match i.1 with
          | 0 => 1 / 6 | 1 => -2 / 3 | 2 => 27 / 28 | 3 => 5 / 12 | _ => 5 / 42,
        fun i ↦ match i.1 with
          | 0 => 0 | 1 => 1 / 6 | 2 => 2 / 9 | 3 => 2 / 3 | _ => 1⟩ := by
  rfl

/-- Matrix entry evaluation for `rock4Tableau5`. -/
@[simp, grind =]
lemma rock4Tableau5_matrix_apply (i j : Fin 5) :
    rock4Tableau5.matrix i j = match i.1, j.1 with
      | 1, 0 => 1 / 6 | 2, 0 => 1 / 6 | 2, 1 => 1 / 18
      | 3, 0 => 1 / 6 | 3, 1 => -5 / 2 | 3, 2 => 3
      | 4, 0 => 1 / 6 | 4, 1 => 439 / 90 | 4, 2 => -21 / 4 | 4, 3 => 217 / 180
      | _, _ => 0 := by
  rfl

/-- Weight entry evaluation for `rock4Tableau5`. -/
@[simp, grind =]
lemma rock4Tableau5_weights_apply (i : Fin 5) :
    rock4Tableau5.weights i = match i.1 with
      | 0 => 1 / 6 | 1 => -2 / 3 | 2 => 27 / 28 | 3 => 5 / 12 | _ => 5 / 42 := by
  rfl

/-- Node entry evaluation for `rock4Tableau5`. -/
@[simp, grind =]
lemma rock4Tableau5_nodes_apply (i : Fin 5) :
    rock4Tableau5.nodes i = match i.1 with
      | 0 => 0 | 1 => 1 / 6 | 2 => 2 / 9 | 3 => 2 / 3 | _ => 1 := by
  rfl

/-- `rock4Tableau5` is an exact instance of `rock4Tableau 5` with `μ 1 = 1 / 6` and the rational
4-stage finishing tableau. -/
theorem rock4Tableau5_eq_rock4Tableau :
    rock4Tableau5 =
      rock4Tableau 5 (fun j ↦ if j = 1 then 1 / 6 else 0) (fun _ ↦ 0)
        rock4FinishMatrix5 rock4FinishWeights5 rock4FinishNodes5 := by
  have hs : 5 ≤ 5 := le_rfl
  ext i j
  · rw [rock4Tableau_matrix_of_five_le hs]
    fin_cases i <;> fin_cases j <;>
      norm_num [rock4FinishMatrix5, rock4ChebMatrixRaw_zero, rock4ChebMatrixRaw_one]
  · rw [rock4Tableau_weights_of_five_le hs]
    fin_cases i <;>
      norm_num [rock4FinishWeights5, rock4ChebMatrixRaw_one]
  · rw [rock4Tableau_nodes_of_five_le hs]
    fin_cases i <;>
      norm_num [rock4FinishNodes5, rock4ChebNode_zero, rock4ChebNode_one]

/-- `rock4Tableau5` is explicit (`IsExplicit`). -/
theorem rock4Tableau5_isExplicit : rock4Tableau5.IsExplicit := by
  rw [rock4Tableau5_eq_rock4Tableau]
  refine rock4Tableau_isExplicit 5 _ _ _ _ _ fun k l hkl ↦ ?_
  fin_cases k <;> fin_cases l <;>
    first | exact absurd hkl (by decide) | dsimp [rock4FinishMatrix5]; norm_num

/-- `rock4Tableau5` is node-consistent (`IsNodeConsistent`). -/
theorem rock4Tableau5_isNodeConsistent : rock4Tableau5.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  rw [Fin.sum_univ_five]
  fin_cases i <;> norm_num

/-- `rock4Tableau5` satisfies the order-1 Butcher condition. -/
theorem rock4Tableau5_isOrderOne : rock4Tableau5.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_five]
  norm_num

/-- `rock4Tableau5` satisfies the order-2 Butcher conditions. -/
theorem rock4Tableau5_isOrderTwo : rock4Tableau5.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff]
  refine ⟨rock4Tableau5_isOrderOne, ?_⟩
  rw [Fin.sum_univ_five]
  norm_num

/-- `rock4Tableau5` satisfies all classical order-3 Butcher conditions. -/
theorem rock4Tableau5_isOrderThree : rock4Tableau5.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff]
  refine ⟨rock4Tableau5_isOrderTwo, ?_, ?_⟩
  · rw [Fin.sum_univ_five]
    norm_num
  · simp only [Fin.sum_univ_five, rock4Tableau5_weights_apply, rock4Tableau5_matrix_apply,
      rock4Tableau5_nodes_apply]
    norm_num

/-- `rock4Tableau5` satisfies all eight classical order-4 Butcher conditions (`IsOrderFour`). -/
theorem rock4Tableau5_isOrderFour : rock4Tableau5.IsOrderFour := by
  rw [ButcherTableau.isOrderFour_iff]
  refine ⟨rock4Tableau5_isOrderThree, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_five]
    norm_num
  · simp only [Fin.sum_univ_five, rock4Tableau5_weights_apply, rock4Tableau5_nodes_apply,
      rock4Tableau5_matrix_apply]
    norm_num
  · simp only [Fin.sum_univ_five, rock4Tableau5_weights_apply, rock4Tableau5_matrix_apply,
      rock4Tableau5_nodes_apply]
    norm_num
  · simp only [Fin.sum_univ_five, rock4Tableau5_weights_apply, rock4Tableau5_matrix_apply,
      rock4Tableau5_nodes_apply]
    norm_num

/-- `rock4Tableau5` has Butcher-tree order `4` (`IsOrder 4`), proved via
`ButcherTableau.isOrder_four_iff`. -/
theorem rock4Tableau5_isOrder_four : rock4Tableau5.IsOrder 4 := by
  rw [ButcherTableau.isOrder_four_iff rock4Tableau5_isNodeConsistent]
  have h := rock4Tableau5_isOrderFour
  rw [ButcherTableau.isOrderFour_iff] at h
  refine ⟨h.1, h.2.1, ?_, ?_, ?_⟩
  · simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using h.2.2.2.1
  · simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using h.2.2.1
  · simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using h.2.2.2.2

/-! ### `s = 1` Euler Collapse (`iclr2026_conference.tex:958`) -/

/-- Any explicit, node-consistent, order-1 `1`-stage Butcher tableau collapses in non-autonomous
explicit step form to the forward Euler step `y₀ + h • v t₀ y₀`. -/
theorem explicitStepNonauto_one_eq_euler {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ButcherTableau 1} (hExp : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hOrd : T.IsOrderOne) (v : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    T.explicitStepNonauto v t₀ h y₀ = y₀ + h • v t₀ y₀ := by
  have hw : T.weights 0 = 1 := by
    simpa [ButcherTableau.isOrderOne_iff] using hOrd
  have hc : T.nodes 0 = 0 := by
    have h0 := (ButcherTableau.isNodeConsistent_iff.mp hnc) 0
    have ha : T.matrix 0 0 = 0 := (ButcherTableau.isExplicit_iff.mp hExp) 0 0 le_rfl
    simpa [ha] using h0
  rw [ButcherTableau.explicitStepNonauto_eq_add_smul, Fin.sum_univ_one,
    ButcherTableau.explicitStagesNonauto_zero, hw, hc, mul_zero, add_zero, one_smul]

/-- Any order-1 `1`-stage Butcher tableau collapses in autonomous explicit step form to the
forward Euler step `y₀ + h • f y₀`. -/
theorem explicitStep_one_eq_euler {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ButcherTableau 1} (hOrd : T.IsOrderOne) (f : E → E) (h : ℝ) (y₀ : E) :
    T.explicitStep f h y₀ = y₀ + h • f y₀ := by
  have hw : T.weights 0 = 1 := by
    simpa [ButcherTableau.isOrderOne_iff] using hOrd
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_one,
    ButcherTableau.explicitStages_zero, hw, one_smul]

/-- `forwardEulerTableau.explicitStepNonauto v t₀ h y₀ = y₀ + h • v t₀ y₀`. -/
theorem forwardEulerTableau_explicitStepNonauto_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    forwardEulerTableau.explicitStepNonauto v t₀ h y₀ = y₀ + h • v t₀ y₀ :=
  explicitStepNonauto_one_eq_euler forwardEulerTableau_isExplicit
    forwardEulerTableau_isNodeConsistent forwardEulerTableau_isOrderOne v t₀ h y₀

/-- Any explicit, node-consistent, order-1 `1`-stage Butcher tableau collapses in non-autonomous
explicit step form to `forwardEulerTableau.explicitStepNonauto`. -/
theorem explicitStepNonauto_one_eq_forwardEuler {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ButcherTableau 1} (hExp : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hOrd : T.IsOrderOne) (v : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    T.explicitStepNonauto v t₀ h y₀ = forwardEulerTableau.explicitStepNonauto v t₀ h y₀ := by
  rw [explicitStepNonauto_one_eq_euler hExp hnc hOrd,
    forwardEulerTableau_explicitStepNonauto_eq]

/-- **Erratum 7 (`iclr2026_conference.tex:914,958`)**: at `s = 1`, the RKG2 denominator
`(s + 4)(s - 1)` vanishes (`(1 + 4)(1 - 1) = 0`) so no real `w₁` satisfies
`w₁ * ((1 + 4)(1 - 1)) = 6`, whereas matching Euler's unit weight `μ₁ * w₁ = 1` (`μ₁ = 1 / 5`)
requires `w₁ = 5`. -/
theorem not_rkg2W1_one_defined :
    ((((1 : ℕ) : ℝ) + 4) * (((1 : ℕ) : ℝ) - 1) = 0) ∧
      (¬ ∃ w₁ : ℝ, w₁ * ((((1 : ℕ) : ℝ) + 4) * (((1 : ℕ) : ℝ) - 1)) = 6) ∧
      (∀ w₁ : ℝ, (1 / 5 : ℝ) * w₁ = 1 ↔ w₁ = 5) := by
  refine ⟨by norm_num, ?_, fun w₁ ↦ by constructor <;> intro hw <;> linarith⟩
  rintro ⟨w₁, hw⟩
  norm_num at hw

/-- For any `1`-stage Butcher tableau `T : ButcherTableau 1` whose single weight has RKG2
first-stage form `(1 / 5) * w₁` with `w₁ ≠ 5`, `T` fails first-order accuracy (`¬ T.IsOrderOne`)
and separates from `forwardEulerStep` on `v _ _ = 1`. -/
theorem not_rkg2Weight_one_euler {T : ButcherTableau 1} {w₁ : ℝ}
    (hw : T.weights 0 = (1 / 5 : ℝ) * w₁) (hne : w₁ ≠ 5) :
    ¬ T.IsOrderOne ∧
      T.explicitStepNonauto (fun _ _ ↦ (1 : ℝ)) 0 1 0 ≠
        forwardEulerStep (fun _ ↦ (1 : ℝ)) 1 0 := by
  have hw_ne : (1 / 5 : ℝ) * w₁ ≠ 1 := fun h ↦ hne (by linarith)
  refine ⟨?_, ?_⟩
  · intro hord
    rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_one, hw] at hord
    exact hw_ne hord
  · rw [ButcherTableau.explicitStepNonauto_eq_add_smul, Fin.sum_univ_one, hw,
      forwardEulerStep_apply, smul_eq_mul, smul_eq_mul]
    norm_num
    exact hw_ne

/-- At `s = 1`, `eqn:rock4` fails the `5 ≤ s` stage-splitting threshold (`s - 4 = 0` in `ℕ`), and
`literalRock4Step 1` agrees with forward Euler `x₀ + h • v t₀ x₀` (resp. backward Euler
`x₀ - h • v t₀ x₀`) iff `μ 1 = -1` (resp. `μ 1 = 1`), separating from Euler for arbitrary `μ`. -/
theorem literalRock4Step_one_eq_euler_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (μ ν κ c : ℕ → ℝ) (v : ℝ → E → E) {t₀ h : ℝ} {x₀ : E}
    (hh : h ≠ 0) (hv : v t₀ x₀ ≠ 0) :
    (¬ 5 ≤ (1 : ℕ)) ∧
      (literalRock4Step 1 μ ν κ c v t₀ h x₀ = x₀ + h • v t₀ x₀ ↔ μ 1 = -1) ∧
      (literalRock4Step 1 μ ν κ c v t₀ h x₀ = x₀ - h • v t₀ x₀ ↔ μ 1 = 1) := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [literalRock4Step_one_eq]
    constructor
    · intro heq
      have hsub : (-(h * μ 1)) • v t₀ x₀ = h • v t₀ x₀ := by
        have h0 := congrArg (· - x₀) heq
        simpa [sub_eq_add_neg, neg_smul, add_comm, add_left_comm, add_assoc] using h0
      have hsc : (-(h * μ 1) - h) • v t₀ x₀ = 0 := by
        rw [sub_smul, hsub, sub_self]
      rcases smul_eq_zero.mp hsc with hzero | hzero
      · have h1 : h * (μ 1 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp h1 with hhh | hm
        · exact absurd hhh hh
        · linarith
      · exact absurd hzero hv
    · intro hmu
      rw [hmu, mul_neg_one, neg_smul, sub_neg_eq_add]
  · rw [literalRock4Step_one_eq]
    constructor
    · intro heq
      have h0 : (h * μ 1) • v t₀ x₀ = h • v t₀ x₀ := by
        have h' := congrArg (fun z ↦ x₀ - z) heq
        simpa [sub_sub_cancel] using h'
      have hsc : (h * (μ 1 - 1)) • v t₀ x₀ = 0 := by
        rw [mul_sub, mul_one, sub_smul, h0, sub_self]
      rcases smul_eq_zero.mp hsc with hzero | hzero
      · rcases mul_eq_zero.mp hzero with hhh | hm
        · exact absurd hhh hh
        · linarith
      · exact absurd hzero hv
    · intro hmu
      rw [hmu, mul_one]

end Papers.arxiv_2505_24210
