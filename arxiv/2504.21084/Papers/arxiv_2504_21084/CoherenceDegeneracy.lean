module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Roca-Jerat, Juan Román-Roche, "A
   genetic algorithm to generate maximally orthogonal frames in complex space", arXiv:2504.21084
   (v2), https://arxiv.org/abs/2504.21084v2, DOI: https://doi.org/10.1088/2632-2153/adf53d.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21084.Defs
public import Papers.arxiv_2504_21084.WelchAndDesigns
public import Papers.arxiv_2504_21084.BlochAndThomson
public import Papers.arxiv_2504_21084.CoherenceBounds
public import Papers.arxiv_2504_21084.GeneticAlgorithmAndMetrics

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Coherence Degeneracy, Tightness Contrasts, and Exact Mesh Norms (`d = 2`)

This module formalizes Section 2.2.4 (line 218), Section 2.2.6 (lines 274–286, Fig. 1), and
Section 4.2.1 (line 422) from Sebastián Roca-Jerat and Juan Román-Roche, *A genetic algorithm to
generate maximally orthogonal frames in complex space* (`arXiv:2504.21084v2` / `main_v2.tex`),
all proved under standard Lean axioms:

- **Equatorial qubit states and the `d = 2, n = 5` degeneracy family**: `equatorVec`,
  `degeneracyFamily`, and explicit overlap identities (`inner_complexSpace2`,
  `overlap_ketZero_ketOne`, `overlap_ketZero_equatorVec`, `overlap_ketOne_equatorVec`,
  `overlap_equatorVec_sq`).
- **Coherence degeneracy and `FP_6` breaking (Section 2.2.6, Fig. 1)**:
  `coherence_degeneracyFamily`, `isGrassmannianFrame_degeneracyFamily` (via `orthoplex_bound`),
  `framePotential_six_degeneracyFamily_lt`, `framePotential_six_degeneracyFamily_le`, and
  `framePotential_six_degeneracyFamily_lt_of_mem_Ico`.
- **Tightness and optimality contrasts (Sections 2.2.4 & 2.2.6)**:
  `isTightUnitNormFrame_degeneracyFamily_pi_div_six`,
  `not_isTightUnitNormFrame_degeneracyFamily_zero`,
  `not_isMaximallyOrthogonalFrame_fp6_degeneracyFamily_zero`, and `repeatedOnbFour` witnessing a
  tight unit-norm frame that is neither a `2`-design nor Grassmannian.
- **Exact mesh norms for Fig. 1a and Fig. 1c (Section 4.2.1, line 422)**:
  `meshNorm_degeneracyFamily_zero`, `meshNorm_degeneracyFamily_pi_div_six`, and
  `meshNorm_degeneracyFamily_zero_lt_pi_div_six`.
-/

public section

namespace Papers.arxiv_2504_21084

open PaperLib
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### 1. Equatorial Qubit States and the `d = 2, n = 5` Degeneracy Family -/

section DegeneracyFamily

/-- Equatorial qubit state `(1 / √2, exp(i φ) / √2) ∈ ℂ^2` on the Bloch sphere equator. -/
noncomputable def equatorVec (φ : ℝ) : ComplexSpace 2 :=
  WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ),
    Complex.exp ((φ : ℂ) * Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)]

/-- Unapplied definitional unfolding of `equatorVec`. -/
theorem equatorVec_def (φ : ℝ) :
    equatorVec φ = WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ),
      Complex.exp ((φ : ℂ) * Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)] := by rfl

/-- Continuous `1`-parameter family of `5`-element unit-norm frames in `ℂ^2` (Section 2.2.6,
Fig. 1): poles `|0⟩`, `|1⟩` and three equatorial states at phases `0`, `π / 2 + θ`, `π + 2 θ`
interpolating from right-angle spacing (`θ = 0`) to an equilateral triangle (`θ = π / 6`). -/
noncomputable def degeneracyFamily (θ : ℝ) : Fin 5 → ComplexSpace 2
  | ⟨0, _⟩ => ketZero
  | ⟨1, _⟩ => ketOne
  | ⟨2, _⟩ => equatorVec 0
  | ⟨3, _⟩ => equatorVec (Real.pi / 2 + θ)
  | ⟨4, _⟩ => equatorVec (Real.pi + 2 * θ)

/-- Unapplied definitional unfolding of `degeneracyFamily`. -/
theorem degeneracyFamily_def (θ : ℝ) :
    degeneracyFamily θ = fun i : Fin 5 =>
      match i with
      | ⟨0, _⟩ => ketZero
      | ⟨1, _⟩ => ketOne
      | ⟨2, _⟩ => equatorVec 0
      | ⟨3, _⟩ => equatorVec (Real.pi / 2 + θ)
      | ⟨4, _⟩ => equatorVec (Real.pi + 2 * θ) := by rfl

@[simp] theorem degeneracyFamily_zero (θ : ℝ) : degeneracyFamily θ 0 = ketZero := by rfl
@[simp] theorem degeneracyFamily_one (θ : ℝ) : degeneracyFamily θ 1 = ketOne := by rfl
@[simp] theorem degeneracyFamily_two (θ : ℝ) : degeneracyFamily θ 2 = equatorVec 0 := by rfl
@[simp] theorem degeneracyFamily_three (θ : ℝ) :
    degeneracyFamily θ 3 = equatorVec (Real.pi / 2 + θ) := by rfl
@[simp] theorem degeneracyFamily_four (θ : ℝ) :
    degeneracyFamily θ 4 = equatorVec (Real.pi + 2 * θ) := by rfl

/-- Every equatorial qubit state `equatorVec φ` has unit Euclidean norm. -/
theorem norm_equatorVec (φ : ℝ) : ‖equatorVec φ‖ = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : ‖equatorVec φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [equatorVec, Complex.norm_exp_ofReal_mul_I, hs2]
    norm_num
  nlinarith [norm_nonneg (equatorVec φ)]

/-- Coordinate expansion of the complex inner product on `ComplexSpace 2`. -/
theorem inner_complexSpace2 (u v : ComplexSpace 2) :
    ⟪u, v⟫_ℂ = star (u 0) * v 0 + star (u 1) * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, ← Complex.star_def, mul_comm]

private lemma ketZero_zero : ketZero 0 = 1 := rfl
private lemma ketZero_one : ketZero 1 = 0 := rfl
private lemma ketOne_zero : ketOne 0 = 0 := rfl
private lemma ketOne_one : ketOne 1 = 1 := rfl

/-- The computational basis states `|0⟩` and `|1⟩` have zero overlap. -/
theorem overlap_ketZero_ketOne : overlap ketZero ketOne = 0 := by
  rw [overlap_def, inner_complexSpace2]
  simp [ketZero_zero, ketZero_one, ketOne_zero, ketOne_one]

/-- Every equatorial qubit state has overlap `1 / √2` with `|0⟩`. -/
theorem overlap_ketZero_equatorVec (φ : ℝ) :
    overlap ketZero (equatorVec φ) = 1 / Real.sqrt 2 := by
  rw [overlap_def, inner_complexSpace2]
  simp [ketZero_zero, ketZero_one, equatorVec, abs_of_nonneg (Real.sqrt_nonneg 2)]

/-- Every equatorial qubit state has overlap `1 / √2` with `|1⟩`. -/
theorem overlap_ketOne_equatorVec (φ : ℝ) :
    overlap ketOne (equatorVec φ) = 1 / Real.sqrt 2 := by
  rw [overlap_def, inner_complexSpace2]
  simp [ketOne_zero, ketOne_one, equatorVec, Complex.norm_exp_ofReal_mul_I,
    abs_of_nonneg (Real.sqrt_nonneg 2)]

/-- Squared overlap between two equatorial states `equatorVec α` and `equatorVec β`:
`|⟨equatorVec α | equatorVec β⟩|^2 = (1 + cos(β - α)) / 2`. -/
theorem overlap_equatorVec_sq (α β : ℝ) :
    overlap (equatorVec α) (equatorVec β) ^ 2 = (1 + Real.cos (β - α)) / 2 := by
  rw [overlap_def, inner_complexSpace2]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hexp : star (Complex.exp ((α : ℂ) * Complex.I)) * Complex.exp ((β : ℂ) * Complex.I) =
      Complex.exp (((β - α : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1; simp [Complex.conj_ofReal]; ring
  have hinner :
      star (equatorVec α 0) * equatorVec β 0 + star (equatorVec α 1) * equatorVec β 1 =
        (1 + Complex.exp (((β - α : ℝ) : ℂ) * Complex.I)) / 2 := by
    simp only [equatorVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.star_def, Complex.conj_ofReal, map_div₀]
    rw [← Complex.star_def, div_mul_div_comm, hexp]
    have h2c : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, hs2, Complex.ofReal_ofNat]
    have h12 : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = 1 / 2 := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, hs2]; push_cast; rfl
    rw [h2c, h12]; ring
  rw [hinner, norm_div, div_pow, Complex.norm_ofNat, Complex.exp_mul_I, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
    zero_add]
  linarith [Real.cos_sq_add_sin_sq (β - α)]

/-- Every member of `degeneracyFamily θ` consists of unit-norm vectors in `ℂ^2`. -/
theorem isUnitNormVectors_degeneracyFamily (θ : ℝ) :
    IsUnitNormVectors (degeneracyFamily θ) := by
  rw [isUnitNormVectors_iff]; intro i
  fin_cases i <;> first | exact norm_ketZero | exact norm_ketOne | exact norm_equatorVec _

end DegeneracyFamily

/-! ### 2. Coherence Degeneracy and `FP_6` Symmetry Breaking (Section 2.2.6, Fig. 1) -/

section CoherenceAndSixPotential

private lemma overlap_equatorVec_le_of_cos_le_zero {α β : ℝ} (hcos : Real.cos (β - α) ≤ 0) :
    overlap (equatorVec α) (equatorVec β) ≤ 1 / Real.sqrt 2 := by
  have hsq := overlap_equatorVec_sq α β
  have hrhs_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [overlap_nonneg (equatorVec α) (equatorVec β),
    show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity]

/-- **Section 2.2.6 (Fig. 1)**: for every `θ ∈ [0, π / 6]`, the `5`-element frame
`degeneracyFamily θ` in `ℂ^2` has constant coherence `1 / √2`. -/
theorem coherence_degeneracyFamily {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 6)) :
    coherence (degeneracyFamily θ) = 1 / Real.sqrt 2 := by
  rcases hθ with ⟨hθ0, hθ1⟩
  have h01 : overlap ketZero ketOne ≤ 1 / Real.sqrt 2 := by
    rw [overlap_ketZero_ketOne]; positivity
  have h23 : overlap (equatorVec 0) (equatorVec (Real.pi / 2 + θ)) ≤ 1 / Real.sqrt 2 := by
    refine overlap_equatorVec_le_of_cos_le_zero ?_
    rw [sub_zero]; exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have h24 : overlap (equatorVec 0) (equatorVec (Real.pi + 2 * θ)) ≤ 1 / Real.sqrt 2 := by
    refine overlap_equatorVec_le_of_cos_le_zero ?_
    rw [sub_zero]; exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have h34 : overlap (equatorVec (Real.pi / 2 + θ)) (equatorVec (Real.pi + 2 * θ)) ≤
      1 / Real.sqrt 2 := by
    refine overlap_equatorVec_le_of_cos_le_zero ?_
    rw [show Real.pi + 2 * θ - (Real.pi / 2 + θ) = Real.pi / 2 + θ by ring]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  apply le_antisymm
  · rw [coherence_le_iff (by decide : 2 ≤ 5)]
    have hlt : ∀ i j : Fin 5, i < j →
        overlap (degeneracyFamily θ i) (degeneracyFamily θ j) ≤ 1 / Real.sqrt 2 := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      change i < j at hij
      rcases (by omega : i = 0 ∧ j = 1 ∨ i = 0 ∧ (j = 2 ∨ j = 3 ∨ j = 4) ∨
          i = 1 ∧ (j = 2 ∨ j = 3 ∨ j = 4) ∨ i = 2 ∧ j = 3 ∨ i = 2 ∧ j = 4 ∨ i = 3 ∧ j = 4) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h01
      · exact (overlap_ketZero_equatorVec _).le
      · exact (overlap_ketZero_equatorVec _).le
      · exact (overlap_ketZero_equatorVec _).le
      · exact (overlap_ketOne_equatorVec _).le
      · exact (overlap_ketOne_equatorVec _).le
      · exact (overlap_ketOne_equatorVec _).le
      · exact h23
      · exact h24
      · exact h34
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact hlt i j h
    · exact (hij rfl).elim
    · rw [overlap_comm]; exact hlt j i h
  · have hle := overlap_le_coherence (degeneracyFamily θ) (show (0 : Fin 5) ≠ (2 : Fin 5) by decide)
    linarith [show overlap (degeneracyFamily θ 0) (degeneracyFamily θ 2) = 1 / Real.sqrt 2 from
      overlap_ketZero_equatorVec 0]

/-- **Section 2.2.6**: for every `θ ∈ [0, π / 6]`, `degeneracyFamily θ` is an optimal Grassmannian
frame in `ℂ^2` (`d = 2, n = 5 > d^2`), saturating the `1 / √2` orthoplex coherence bound. -/
theorem isGrassmannianFrame_degeneracyFamily {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 6)) :
    IsGrassmannianFrame (degeneracyFamily θ) := by
  rw [isGrassmannianFrame_iff]
  refine ⟨isUnitNormVectors_degeneracyFamily θ, fun Ψ hΨ => ?_⟩
  rw [coherence_degeneracyFamily hθ]
  simpa using orthoplex_bound (by decide : 2 ^ 2 < 5) hΨ

private lemma framePotential_degeneracyFamily_nat {p : ℕ} (hp : 1 ≤ p) (θ : ℝ) :
    framePotential (p : ℝ) (degeneracyFamily θ) =
      12 * (1 / 2 : ℝ) ^ p + 4 * ((1 + Real.cos (Real.pi / 2 + θ)) / 2) ^ p +
        2 * ((1 + Real.cos (Real.pi + 2 * θ)) / 2) ^ p := by
  rw [framePotential_nat]
  simp_rw [show ∀ u v : ComplexSpace 2, overlap u v ^ (2 * p) = (overlap u v ^ 2) ^ p from
    fun _ _ => by ring]
  have hs0 : (overlap ketZero ketOne ^ 2) ^ p = 0 := by
    rw [overlap_ketZero_ketOne, zero_pow two_ne_zero, zero_pow (by omega)]
  have hsp0 : ∀ φ : ℝ, overlap ketZero (equatorVec φ) ^ 2 = 1 / 2 := fun φ => by
    rw [overlap_ketZero_equatorVec, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hsp1 : ∀ φ : ℝ, overlap ketOne (equatorVec φ) ^ 2 = 1 / 2 := fun φ => by
    rw [overlap_ketOne_equatorVec, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have h23 : overlap (equatorVec 0) (equatorVec (Real.pi / 2 + θ)) ^ 2 =
      (1 + Real.cos (Real.pi / 2 + θ)) / 2 := by rw [overlap_equatorVec_sq, sub_zero]
  have h24 : overlap (equatorVec 0) (equatorVec (Real.pi + 2 * θ)) ^ 2 =
      (1 + Real.cos (Real.pi + 2 * θ)) / 2 := by rw [overlap_equatorVec_sq, sub_zero]
  have h34 : overlap (equatorVec (Real.pi / 2 + θ)) (equatorVec (Real.pi + 2 * θ)) ^ 2 =
      (1 + Real.cos (Real.pi / 2 + θ)) / 2 := by
    rw [overlap_equatorVec_sq, show Real.pi + 2 * θ - (Real.pi / 2 + θ) = Real.pi / 2 + θ by ring]
  rw [Fin.sum_univ_five,
    show Finset.univ.erase (0 : Fin 5) = {1, 2, 3, 4} by decide,
    show Finset.univ.erase (1 : Fin 5) = {0, 2, 3, 4} by decide,
    show Finset.univ.erase (2 : Fin 5) = {0, 1, 3, 4} by decide,
    show Finset.univ.erase (3 : Fin 5) = {0, 1, 2, 4} by decide,
    show Finset.univ.erase (4 : Fin 5) = {0, 1, 2, 3} by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, degeneracyFamily_zero, degeneracyFamily_one,
    degeneracyFamily_two, degeneracyFamily_three, degeneracyFamily_four,
    overlap_comm ketOne ketZero, overlap_comm (equatorVec _) ketZero,
    overlap_comm (equatorVec _) ketOne, overlap_comm (equatorVec (Real.pi / 2 + θ)) (equatorVec 0),
    overlap_comm (equatorVec (Real.pi + 2 * θ)) (equatorVec 0),
    overlap_comm (equatorVec (Real.pi + 2 * θ)) (equatorVec (Real.pi / 2 + θ)),
    hs0, hsp0, hsp1, h23, h24, h34]
  ring

private lemma framePotential_degeneracyFamily_pi_div_six {p : ℕ} (hp : 1 ≤ p) :
    framePotential (p : ℝ) (degeneracyFamily (Real.pi / 6)) =
      12 * (1 / 2 : ℝ) ^ p + 6 * (1 / 4 : ℝ) ^ p := by
  rw [framePotential_degeneracyFamily_nat hp (Real.pi / 6)]
  have hc3 : Real.cos (Real.pi / 2 + Real.pi / 6) = -(1 / 2) := by
    rw [show Real.pi / 2 + Real.pi / 6 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hc4 : Real.cos (Real.pi + 2 * (Real.pi / 6)) = -(1 / 2) := by
    rw [show Real.pi + 2 * (Real.pi / 6) = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]
  rw [hc3, hc4, show (1 + -(1 / 2 : ℝ)) / 2 = 1 / 4 by norm_num]
  ring

private lemma framePotential_six_degeneracyFamily_sub_ge (θ : ℝ) :
    (6 : ℝ) * (1 / 4 : ℝ) ^ 5 * ((2 * Real.sin θ - 1) ^ 2 / 2) ≤
      framePotential 6 (degeneracyFamily θ) -
        framePotential 6 (degeneracyFamily (Real.pi / 6)) := by
  change (6 : ℝ) * (1 / 4 : ℝ) ^ 5 * ((2 * Real.sin θ - 1) ^ 2 / 2) ≤
    framePotential ((6 : ℕ) : ℝ) (degeneracyFamily θ) -
      framePotential ((6 : ℕ) : ℝ) (degeneracyFamily (Real.pi / 6))
  rw [framePotential_degeneracyFamily_nat (by decide) θ,
    framePotential_degeneracyFamily_pi_div_six (by decide)]
  set s : ℝ := Real.sin θ
  have hs1 : Real.cos (Real.pi / 2 + θ) = -s := by
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    dsimp [s]; ring
  have hs2 : (1 + Real.cos (Real.pi + 2 * θ)) / 2 = s ^ 2 := by
    rw [add_comm Real.pi (2 * θ), Real.cos_add_pi, Real.cos_two_mul']
    dsimp [s]; linarith [Real.cos_sq_add_sin_sq θ]
  rw [hs1, hs2]
  set a₁ : ℝ := (1 + -s) / 2
  set a₂ : ℝ := s ^ 2
  have ha₁ : 0 ≤ a₁ := by
    have hle := Real.sin_le_one θ
    dsimp [a₁]; linarith
  have ha₂ : 0 ≤ a₂ := sq_nonneg s
  have hpoly : ∀ a : ℝ, 0 ≤ a →
      (6 : ℝ) * (1 / 4 : ℝ) ^ 5 * (a - 1 / 4) ≤ a ^ 6 - (1 / 4 : ℝ) ^ 6 := fun a ha => by
    have hpos :
        0 ≤ (a - 1 / 4) ^ 2 *
          (a ^ 4 + 2 * a ^ 3 * (1 / 4) + 3 * a ^ 2 * (1 / 4) ^ 2 +
            4 * a * (1 / 4) ^ 3 + 5 * (1 / 4) ^ 4) := by positivity
    linarith [hpos]
  have h1 := hpoly a₁ ha₁
  have h2 := hpoly a₂ ha₂
  have hsq : 4 * (a₁ - 1 / 4) + 2 * (a₂ - 1 / 4) = (2 * s - 1) ^ 2 / 2 := by
    dsimp [a₁, a₂]; ring
  have hcomb :
      (6 : ℝ) * (1 / 4 : ℝ) ^ 5 * ((2 * s - 1) ^ 2 / 2) ≤
        4 * (a₁ ^ 6 - (1 / 4 : ℝ) ^ 6) + 2 * (a₂ ^ 6 - (1 / 4 : ℝ) ^ 6) := by
    rw [← hsq]
    linarith
  norm_num at hcomb ⊢
  linarith

/-- **Section 2.2.6 (lines 283–285 & Fig. 1)**: the `6`-frame potential breaks the coherence
degeneracy of `degeneracyFamily`, strictly favoring the equilateral-triangle equatorial
configuration (`θ = π / 6`, column c) over the right-angle `AUTO` configuration (`θ = 0`,
column a). -/
theorem framePotential_six_degeneracyFamily_lt :
    framePotential 6 (degeneracyFamily (Real.pi / 6)) <
      framePotential 6 (degeneracyFamily 0) := by
  change framePotential ((6 : ℕ) : ℝ) (degeneracyFamily (Real.pi / 6)) <
    framePotential ((6 : ℕ) : ℝ) (degeneracyFamily 0)
  rw [framePotential_degeneracyFamily_pi_div_six (by decide),
    framePotential_degeneracyFamily_nat (by decide) 0]
  have hc1 : Real.cos (Real.pi / 2 + 0) = 0 := by simp
  have hc2 : Real.cos (Real.pi + 2 * (0 : ℝ)) = -1 := by simp
  rw [hc1, hc2]; norm_num

/-- **Section 2.2.6 (lines 283–285 & Fig. 1)**: the equilateral-triangle equatorial frame
`degeneracyFamily (π / 6)` minimizes the `6`-frame potential globally over the entire degeneracy
parameter `θ : ℝ` (and in particular across `θ ∈ [0, π / 6]`). -/
theorem framePotential_six_degeneracyFamily_le (θ : ℝ) :
    framePotential 6 (degeneracyFamily (Real.pi / 6)) ≤
      framePotential 6 (degeneracyFamily θ) := by
  have h := framePotential_six_degeneracyFamily_sub_ge θ
  have hnn : 0 ≤ (6 : ℝ) * (1 / 4 : ℝ) ^ 5 * ((2 * Real.sin θ - 1) ^ 2 / 2) := by positivity
  linarith

/-- **Section 2.2.6 (lines 283–285 & Fig. 1)**: on `[0, π / 6)`, `degeneracyFamily (π / 6)` has
strictly smaller `6`-frame potential than every other configuration `degeneracyFamily θ`. -/
theorem framePotential_six_degeneracyFamily_lt_of_mem_Ico {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (Real.pi / 6)) :
    framePotential 6 (degeneracyFamily (Real.pi / 6)) <
      framePotential 6 (degeneracyFamily θ) := by
  have h := framePotential_six_degeneracyFamily_sub_ge θ
  have hsin_lt : Real.sin θ < 1 / 2 := by
    have hmono := Real.strictMonoOn_sin
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ.2
    simpa [Real.sin_pi_div_six] using hmono
  have hpos : 0 < (6 : ℝ) * (1 / 4 : ℝ) ^ 5 * ((2 * Real.sin θ - 1) ^ 2 / 2) := by
    have hne : 2 * Real.sin θ - 1 ≠ 0 := by linarith
    positivity
  linarith

end CoherenceAndSixPotential

/-! ### 3. Tightness and Optimality Contrasts (Sections 2.2.4 & 2.2.6) -/

section TightnessAndOptimalityContrasts

/-- **Section 2.2.6 (Fig. 1c)**: the equilateral equatorial `5`-frame `degeneracyFamily (π / 6)`
is a tight unit-norm frame in `ℂ^2` with tight bound `5 / 2`. -/
theorem isTightUnitNormFrame_degeneracyFamily_pi_div_six :
    IsTightUnitNormFrame (degeneracyFamily (Real.pi / 6)) (5 / 2) := by
  have hfp : framePotential ((1 : ℕ) : ℝ) (degeneracyFamily (Real.pi / 6)) = 15 / 2 := by
    rw [framePotential_degeneracyFamily_pi_div_six (by decide)]; norm_num
  have hlo : looseness (degeneracyFamily (Real.pi / 6)) = 0 := by
    rw [looseness_def]; norm_num at hfp; rw [hfp]; norm_num
  have ht := (looseness_eq_zero_iff_isTightUnitNormFrame (by decide : 1 ≤ 2)
    (by decide : 2 ≤ 5) (isUnitNormVectors_degeneracyFamily (Real.pi / 6))).mp hlo
  rwa [show ((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 5 / 2 by norm_num] at ht

/-- **Section 2.2.6 (Fig. 1a)**: the right-angle equatorial `5`-frame `degeneracyFamily 0` is NOT
a tight unit-norm frame for any frame bound `A : ℝ` (`FP_1 = 8 ≠ 15 / 2`). -/
theorem not_isTightUnitNormFrame_degeneracyFamily_zero :
    ∀ A : ℝ, ¬ IsTightUnitNormFrame (degeneracyFamily 0) A := by
  intro A htight
  have hFUNTF : FiniteFrame.IsUnitNormTight ℂ (degeneracyFamily 0) :=
    (exists_isTightUnitNormFrame_iff_finiteFrame (by decide : 2 ≤ 5)).mp ⟨A, htight⟩
  have hTight : FiniteFrame.IsTight ℂ A (degeneracyFamily 0) :=
    (isTightFrame_iff_finiteFrame (by decide : 2 ≤ 5)).mp (isTightUnitNormFrame_iff.mp htight).2
  have hA : A = 5 / 2 := by
    simpa using hFUNTF.tight_eq_card_div_finrank (by simp) hTight
  subst hA
  have hlo : looseness (degeneracyFamily 0) = 0 :=
    (looseness_eq_zero_iff_isTightUnitNormFrame (by decide : 1 ≤ 2) (by decide : 2 ≤ 5)
      (isUnitNormVectors_degeneracyFamily 0)).mpr htight
  have hfp : framePotential ((1 : ℕ) : ℝ) (degeneracyFamily 0) = 8 := by
    rw [framePotential_degeneracyFamily_nat (by decide) 0]; simp; norm_num
  rw [looseness_def] at hlo; norm_num at hfp; rw [hfp] at hlo; norm_num at hlo

/-- **Section 2.2.6**: `degeneracyFamily 0` is a Grassmannian frame that is NOT a maximally
orthogonal frame for the `6`-frame potential `FP_6`. -/
theorem not_isMaximallyOrthogonalFrame_fp6_degeneracyFamily_zero :
    ¬ IsMaximallyOrthogonalFrame (fun x => x ^ (2 * (6 : ℝ))) (degeneracyFamily 0) := by
  intro hmof
  rw [isMaximallyOrthogonalFrame_iff] at hmof
  have hle := hmof.2 (degeneracyFamily (Real.pi / 6))
    (isUnitNormVectors_degeneracyFamily (Real.pi / 6))
  rw [overlapEnergy_def, ← framePotential_def, overlapEnergy_def, ← framePotential_def] at hle
  linarith [framePotential_six_degeneracyFamily_lt]

/-- Duplicated computational orthonormal basis `(|0⟩, |1⟩, |0⟩, |1⟩)` in `ℂ^2` (`main_v2.tex:218`).
-/
noncomputable def repeatedOnbFour : Fin 4 → ComplexSpace 2 :=
  ![ketZero, ketOne, ketZero, ketOne]

/-- Unapplied definitional unfolding of `repeatedOnbFour`. -/
theorem repeatedOnbFour_def : repeatedOnbFour = ![ketZero, ketOne, ketZero, ketOne] := by rfl

/-- All four vectors in `repeatedOnbFour` have unit norm. -/
theorem isUnitNormVectors_repeatedOnbFour : IsUnitNormVectors repeatedOnbFour := by
  rw [isUnitNormVectors_iff]; intro i
  fin_cases i <;> first | exact norm_ketZero | exact norm_ketOne

private lemma framePotential_nat_repeatedOnbFour {p : ℕ} (hp : 1 ≤ p) :
    framePotential (p : ℝ) repeatedOnbFour = 4 := by
  rw [framePotential_nat]
  have h00 : overlap ketZero ketZero ^ (2 * p) = 1 := by
    rw [overlap_self_of_norm_eq_one norm_ketZero, one_pow]
  have h11 : overlap ketOne ketOne ^ (2 * p) = 1 := by
    rw [overlap_self_of_norm_eq_one norm_ketOne, one_pow]
  have h01 : overlap ketZero ketOne ^ (2 * p) = 0 := by
    rw [overlap_ketZero_ketOne, zero_pow (by omega)]
  have h10 : overlap ketOne ketZero ^ (2 * p) = 0 := by rw [overlap_comm, h01]
  have r0 : repeatedOnbFour 0 = ketZero := rfl
  have r1 : repeatedOnbFour 1 = ketOne := rfl
  have r2 : repeatedOnbFour 2 = ketZero := rfl
  have r3 : repeatedOnbFour 3 = ketOne := rfl
  have hsum_z : (∑ j : Fin 4, overlap ketZero (repeatedOnbFour j) ^ (2 * p)) = 2 := by
    rw [Fin.sum_univ_four, r0, r1, r2, r3, h00, h01]; norm_num
  have hsum_o : (∑ j : Fin 4, overlap ketOne (repeatedOnbFour j) ^ (2 * p)) = 2 := by
    rw [Fin.sum_univ_four, r0, r1, r2, r3, h10, h11]; norm_num
  have hz : ∀ i, repeatedOnbFour i = ketZero →
      (∑ j ∈ Finset.univ.erase i,
        overlap (repeatedOnbFour i) (repeatedOnbFour j) ^ (2 * p)) = 1 := fun i hi => by
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin 4))
      (fun j => overlap (repeatedOnbFour i) (repeatedOnbFour j) ^ (2 * p)) (Finset.mem_univ i)
    rw [hi, hsum_z, h00] at hadd; rw [hi]; linarith
  have ho : ∀ i, repeatedOnbFour i = ketOne →
      (∑ j ∈ Finset.univ.erase i,
        overlap (repeatedOnbFour i) (repeatedOnbFour j) ^ (2 * p)) = 1 := fun i hi => by
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin 4))
      (fun j => overlap (repeatedOnbFour i) (repeatedOnbFour j) ^ (2 * p)) (Finset.mem_univ i)
    rw [hi, hsum_o, h11] at hadd; rw [hi]; linarith
  have hrow : ∀ i : Fin 4,
      (∑ j ∈ Finset.univ.erase i,
        overlap (repeatedOnbFour i) (repeatedOnbFour j) ^ (2 * p)) = 1 := fun i => by
    fin_cases i
    · exact hz _ rfl
    · exact ho _ rfl
    · exact hz _ rfl
    · exact ho _ rfl
  simp [hrow]

/-- **Section 2.2.4 (`main_v2.tex:218`)**: `repeatedOnbFour` is a tight unit-norm frame in `ℂ^2`
with tight bound `2` (hence a projective `1`-design). -/
theorem isTightUnitNormFrame_repeatedOnbFour : IsTightUnitNormFrame repeatedOnbFour 2 := by
  have hfp := framePotential_nat_repeatedOnbFour (p := 1) (by decide)
  norm_num at hfp
  have hlo : looseness repeatedOnbFour = 0 := by rw [looseness_def, hfp]; norm_num
  have ht := (looseness_eq_zero_iff_isTightUnitNormFrame (by decide : 1 ≤ 2)
    (by decide : 2 ≤ 4) isUnitNormVectors_repeatedOnbFour).mp hlo
  rwa [show ((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 2 by norm_num] at ht

/-- **Section 2.2.4 (`main_v2.tex:218`)**: `repeatedOnbFour` is tight (`1`-design) yet NOT a
complex projective `2`-design (`FP_2 = 4 ≠ 4 / 3`). -/
theorem not_isComplexProjectiveDesign_two_repeatedOnbFour :
    ¬ IsComplexProjectiveDesign 2 repeatedOnbFour := by
  intro hdes; rw [isComplexProjectiveDesign_iff] at hdes
  have hfp := framePotential_nat_repeatedOnbFour (p := 2) (by decide); norm_num at hfp
  linarith [show (4 : ℝ) ^ 2 / ((Nat.choose (2 + 2 - 1) 2 : ℕ) : ℝ) - 4 = 4 / 3 by
    norm_num [Nat.choose], hdes.2.2.2]

/-- **Section 2.2.4 (`main_v2.tex:218`)**: `repeatedOnbFour` is a tight unit-norm frame (`μ = 1`)
yet NOT a Grassmannian frame (beaten by `![|0⟩, |1⟩, |+⟩, |-⟩}` with `μ = 1 / √2`). -/
theorem not_isGrassmannianFrame_repeatedOnbFour : ¬ IsGrassmannianFrame repeatedOnbFour := by
  intro hgrass
  let Ψ : Fin 4 → ComplexSpace 2
    | ⟨0, _⟩ => ketZero
    | ⟨1, _⟩ => ketOne
    | ⟨2, _⟩ => equatorVec 0
    | ⟨3, _⟩ => equatorVec Real.pi
  have hΨ : IsUnitNormVectors Ψ := by
    rw [isUnitNormVectors_iff]; intro i
    fin_cases i <;> first | exact norm_ketZero | exact norm_ketOne | exact norm_equatorVec _
  rw [isGrassmannianFrame_iff] at hgrass
  have hle := hgrass.2 Ψ hΨ
  have hcoh1 : 1 ≤ coherence repeatedOnbFour := by
    have h02 := overlap_le_coherence repeatedOnbFour (show (0 : Fin 4) ≠ 2 by decide)
    simpa [repeatedOnbFour, overlap_self_of_norm_eq_one norm_ketZero] using h02
  have hcohΨ : coherence Ψ ≤ 1 / Real.sqrt 2 := by
    rw [coherence_le_iff (by decide : 2 ≤ 4)]
    have hlt : ∀ i j : Fin 4, i < j → overlap (Ψ i) (Ψ j) ≤ 1 / Real.sqrt 2 := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      change i < j at hij
      have h23 : overlap (equatorVec 0) (equatorVec Real.pi) ≤ 1 / Real.sqrt 2 :=
        overlap_equatorVec_le_of_cos_le_zero (by simp)
      have h01 : overlap ketZero ketOne ≤ 1 / Real.sqrt 2 := by
        rw [overlap_ketZero_ketOne]; positivity
      rcases (by omega : i = 0 ∧ j = 1 ∨ i = 0 ∧ (j = 2 ∨ j = 3) ∨
          i = 1 ∧ (j = 2 ∨ j = 3) ∨ i = 2 ∧ j = 3) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
      · exact h01
      · exact (overlap_ketZero_equatorVec _).le
      · exact (overlap_ketZero_equatorVec _).le
      · exact (overlap_ketOne_equatorVec _).le
      · exact (overlap_ketOne_equatorVec _).le
      · exact h23
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact hlt i j h
    · exact (hij rfl).elim
    · rw [overlap_comm]; exact hlt j i h
  have hs2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr hs2
  linarith

end TightnessAndOptimalityContrasts

/-! ### 4. Exact Mesh Norms for Fig. 1a and Fig. 1c (Section 4.2.1, line 422) -/

section MeshNormComputations

private lemma overlap_ketZero_eq (ψ : ComplexSpace 2) : overlap ψ ketZero = ‖ψ 0‖ := by
  rw [overlap_def, inner_complexSpace2, ketZero_zero, ketZero_one]; simp

private lemma overlap_ketOne_eq (ψ : ComplexSpace 2) : overlap ψ ketOne = ‖ψ 1‖ := by
  rw [overlap_def, inner_complexSpace2, ketOne_zero, ketOne_one]; simp

private lemma norm_sq_complexSpace2_coords (ψ : ComplexSpace 2) :
    ‖ψ‖ ^ 2 = ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma overlap_equatorVec_sq_general {ψ : ComplexSpace 2} (hψ : ‖ψ‖ = 1) (α : ℝ) :
    overlap ψ (equatorVec α) ^ 2 =
      (1 + 2 * ((star (ψ 0) * ψ 1).re * Real.cos α +
        (star (ψ 0) * ψ 1).im * Real.sin α)) / 2 := by
  rw [overlap_def, inner_complexSpace2]
  have h1 : star (ψ 0) * equatorVec α 0 + star (ψ 1) * equatorVec α 1 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (star (ψ 0) + star (ψ 1) * Complex.exp ((α : ℂ) * Complex.I)) := by
    simp only [equatorVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    push_cast; ring
  rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt 2), div_pow, one_pow,
    Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.normSq_apply, Complex.exp_mul_I]
  have hunit : (ψ 0).re ^ 2 + (ψ 0).im ^ 2 + ((ψ 1).re ^ 2 + (ψ 1).im ^ 2) = 1 := by
    have hsq := norm_sq_complexSpace2_coords ψ
    rw [hψ, one_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply] at hsq
    linarith
  have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add, neg_mul]
  linear_combination (1 / 2 : ℝ) * hunit + (1 / 2 * ((ψ 1).re ^ 2 + (ψ 1).im ^ 2)) * hcs

private lemma bddBelow_sphere_sup (Φ : Fin 5 → ComplexSpace 2) :
    BddBelow ((fun ψ : ComplexSpace 2 =>
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin 5 => overlap ψ (Φ k)) ''
      Metric.sphere (0 : ComplexSpace 2) 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨ψ, _, rfl⟩
  exact le_trans (overlap_nonneg ψ (Φ 0))
    (Finset.le_sup' (fun k : Fin 5 => overlap ψ (Φ k)) (Finset.mem_univ (0 : Fin 5)))

private lemma nonempty_sphere_sup (Φ : Fin 5 → ComplexSpace 2) :
    ((fun ψ : ComplexSpace 2 =>
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin 5 => overlap ψ (Φ k)) ''
      Metric.sphere (0 : ComplexSpace 2) 1).Nonempty :=
  ⟨_, ⟨ketZero, by simpa using norm_ketZero, rfl⟩⟩

/-- **Section 4.2.1 (`main_v2.tex:422`, Fig. 1a)**: the mesh norm of `degeneracyFamily 0`
equals `1 / √2` (`≈ 0.707`). -/
theorem meshNorm_degeneracyFamily_zero :
    meshNorm (degeneracyFamily 0) = 1 / Real.sqrt 2 := by
  rw [meshNorm_eq_sInf]
  apply le_antisymm
  · let ψ₀ : ComplexSpace 2 := equatorVec (3 * Real.pi / 2)
    have hψ₀ : ψ₀ ∈ Metric.sphere (0 : ComplexSpace 2) 1 := by
      simpa [ψ₀] using norm_equatorVec (3 * Real.pi / 2)
    refine csInf_le_of_le (bddBelow_sphere_sup _) ⟨ψ₀, hψ₀, rfl⟩ ?_
    rw [Finset.sup'_le_iff]
    intro k _
    have h2 : overlap ψ₀ (equatorVec 0) ≤ 1 / Real.sqrt 2 := by
      refine overlap_equatorVec_le_of_cos_le_zero ?_
      rw [show (0 : ℝ) - 3 * Real.pi / 2 = -(3 * Real.pi / 2) by ring, Real.cos_neg,
        show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    have h3 : overlap ψ₀ (equatorVec (Real.pi / 2 + 0)) ≤ 1 / Real.sqrt 2 := by
      refine overlap_equatorVec_le_of_cos_le_zero ?_
      rw [add_zero, show Real.pi / 2 - 3 * Real.pi / 2 = -Real.pi by ring, Real.cos_neg,
        Real.cos_pi]; norm_num
    have h4 : overlap ψ₀ (equatorVec (Real.pi + 2 * 0)) ≤ 1 / Real.sqrt 2 := by
      refine overlap_equatorVec_le_of_cos_le_zero ?_
      rw [mul_zero, add_zero, show Real.pi - 3 * Real.pi / 2 = -(Real.pi / 2) by ring,
        Real.cos_neg, Real.cos_pi_div_two]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, degeneracyFamily_zero,
      degeneracyFamily_one, degeneracyFamily_two, degeneracyFamily_three, degeneracyFamily_four]
    · rw [overlap_comm]; exact (overlap_ketZero_equatorVec _).le
    · rw [overlap_comm]; exact (overlap_ketOne_equatorVec _).le
    · exact h2
    · exact h3
    · exact h4
  · refine le_csInf (nonempty_sphere_sup _) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    have hψ_norm : ‖ψ‖ = 1 := by simpa using hψ
    set M := Finset.univ.sup' Finset.univ_nonempty
      fun k : Fin 5 => overlap ψ (degeneracyFamily 0 k)
    have h0 : ‖ψ 0‖ ≤ M := by
      rw [← overlap_ketZero_eq ψ, ← degeneracyFamily_zero 0]
      exact Finset.le_sup' (fun k : Fin 5 => overlap ψ (degeneracyFamily 0 k))
        (Finset.mem_univ (0 : Fin 5))
    have h1 : ‖ψ 1‖ ≤ M := by
      rw [← overlap_ketOne_eq ψ, ← degeneracyFamily_one 0]
      exact Finset.le_sup' (fun k : Fin 5 => overlap ψ (degeneracyFamily 0 k))
        (Finset.mem_univ (1 : Fin 5))
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg (ψ 0)) h0
    have hsum : ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 := by
      rw [← norm_sq_complexSpace2_coords, hψ_norm, one_pow]
    have hM2 : (1 / Real.sqrt 2) ^ 2 ≤ M ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [pow_le_pow_left₀ (norm_nonneg (ψ 0)) h0 2,
        pow_le_pow_left₀ (norm_nonneg (ψ 1)) h1 2]
    nlinarith [show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity]

/-- **Section 4.2.1 (`main_v2.tex:422`, Fig. 1c)**: the mesh norm of `degeneracyFamily (π / 6)`
equals `√((1 + 1 / √5) / 2)`. -/
theorem meshNorm_degeneracyFamily_pi_div_six :
    meshNorm (degeneracyFamily (Real.pi / 6)) = Real.sqrt ((1 + 1 / Real.sqrt 5) / 2) := by
  rw [meshNorm_eq_sInf]
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_ge1 : 1 ≤ Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hinv5_le1 : 1 / Real.sqrt 5 ≤ 1 := (div_le_one hs5_pos).mpr hs5_ge1
  have hinv5_sq : (1 / Real.sqrt 5) ^ 2 = 1 / 5 := by rw [div_pow, one_pow, hs5_sq]
  apply le_antisymm
  · set a : ℝ := Real.sqrt ((1 + 1 / Real.sqrt 5) / 2)
    set b : ℝ := Real.sqrt ((1 - 1 / Real.sqrt 5) / 2)
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
    have ha_sq : a ^ 2 = (1 + 1 / Real.sqrt 5) / 2 := Real.sq_sqrt (by positivity)
    have hb_sq : b ^ 2 = (1 - 1 / Real.sqrt 5) / 2 := Real.sq_sqrt (by linarith)
    have hab : a * b = 1 / Real.sqrt 5 := by
      have hab_sq : (a * b) ^ 2 = (1 / Real.sqrt 5) ^ 2 := calc
        (a * b) ^ 2 = a ^ 2 * b ^ 2 := mul_pow _ _ 2
        _ = ((1 + 1 / Real.sqrt 5) / 2) * ((1 - 1 / Real.sqrt 5) / 2) := by rw [ha_sq, hb_sq]
        _ = (1 - (1 / Real.sqrt 5) ^ 2) / 4 := by ring
        _ = (1 / Real.sqrt 5) ^ 2 := by rw [hinv5_sq]; norm_num
      nlinarith [mul_nonneg ha_nn hb_nn, show (0 : ℝ) ≤ 1 / Real.sqrt 5 by positivity]
    let ψ₀ : ComplexSpace 2 := WithLp.toLp 2 ![(a : ℂ), -(b : ℂ)]
    have hψ₀_norm : ‖ψ₀‖ = 1 := by
      have hsq : ‖ψ₀‖ ^ 2 = 1 := by
        rw [norm_sq_complexSpace2_coords]
        simp only [ψ₀, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        linarith
      nlinarith [norm_nonneg ψ₀]
    have hψ₀_mem : ψ₀ ∈ Metric.sphere (0 : ComplexSpace 2) 1 := by simpa using hψ₀_norm
    refine csInf_le_of_le (bddBelow_sphere_sup _) ⟨ψ₀, hψ₀_mem, rfl⟩ ?_
    rw [Finset.sup'_le_iff]
    intro k _
    have hw_re : (star (ψ₀ 0) * ψ₀ 1).re = -(1 / Real.sqrt 5) := by
      simp only [ψ₀, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
        Complex.conj_ofReal, mul_neg, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      linarith
    have hw_im : (star (ψ₀ 0) * ψ₀ 1).im = 0 := by
      simp [ψ₀, Complex.conj_ofReal]
    have hsq_le : ∀ α : ℝ, -Real.cos α ≤ 1 / 2 → overlap ψ₀ (equatorVec α) ≤ a := fun α hcos => by
      have heq := overlap_equatorVec_sq_general hψ₀_norm α
      rw [hw_re, hw_im, zero_mul, add_zero] at heq
      have hmul : (-Real.cos α) * (1 / Real.sqrt 5) ≤ (1 / 2) * (1 / Real.sqrt 5) :=
        mul_le_mul_of_nonneg_right hcos (by positivity)
      have hsq_a : overlap ψ₀ (equatorVec α) ^ 2 ≤ a ^ 2 := by rw [heq, ha_sq]; linarith
      nlinarith [overlap_nonneg ψ₀ (equatorVec α)]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, degeneracyFamily_zero,
      degeneracyFamily_one, degeneracyFamily_two, degeneracyFamily_three, degeneracyFamily_four]
    · rw [overlap_ketZero_eq]; simp [ψ₀, abs_of_nonneg ha_nn]
    · rw [overlap_ketOne_eq]
      simp only [ψ₀, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hb_nn]
      nlinarith [show 0 < 1 / Real.sqrt 5 by positivity]
    · refine hsq_le 0 ?_; rw [Real.cos_zero]; norm_num
    · refine hsq_le (Real.pi / 2 + Real.pi / 6) ?_
      rw [show Real.pi / 2 + Real.pi / 6 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; norm_num
    · refine hsq_le (Real.pi + 2 * (Real.pi / 6)) ?_
      rw [show Real.pi + 2 * (Real.pi / 6) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_three]; norm_num
  · refine le_csInf (nonempty_sphere_sup _) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    have hψ_norm : ‖ψ‖ = 1 := by simpa using hψ
    set M := Finset.univ.sup' Finset.univ_nonempty
      fun k : Fin 5 => overlap ψ (degeneracyFamily (Real.pi / 6) k)
    have hM_nn : 0 ≤ M := le_trans (overlap_nonneg ψ _)
      (Finset.le_sup' (fun k : Fin 5 => overlap ψ (degeneracyFamily (Real.pi / 6) k))
        (Finset.mem_univ (0 : Fin 5)))
    have hk_sq : ∀ k : Fin 5, overlap ψ (degeneracyFamily (Real.pi / 6) k) ^ 2 ≤ M ^ 2 := fun k =>
      pow_le_pow_left₀ (overlap_nonneg _ _) (Finset.le_sup'
        (fun j : Fin 5 => overlap ψ (degeneracyFamily (Real.pi / 6) j)) (Finset.mem_univ k)) 2
    set s : ℝ := ‖ψ 0‖ ^ 2 - ‖ψ 1‖ ^ 2
    set w : ℂ := star (ψ 0) * ψ 1
    set x : ℝ := w.re
    set y : ℝ := w.im
    set δ : ℝ := 2 * M ^ 2 - 1
    have hsum1 : ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 := by
      rw [← norm_sq_complexSpace2_coords, hψ_norm, one_pow]
    have hs_upper : s ≤ δ := by
      have h0 := hk_sq 0; rw [degeneracyFamily_zero, overlap_ketZero_eq] at h0; linarith
    have hs_lower : -s ≤ δ := by
      have h1 := hk_sq 1; rw [degeneracyFamily_one, overlap_ketOne_eq] at h1; linarith
    have hδ_nn : 0 ≤ δ := by linarith
    have hs_sq_le : s ^ 2 ≤ δ ^ 2 := by
      have hsq : |s| ≤ δ := abs_le.mpr ⟨by linarith, hs_upper⟩
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hsq 2
    have hid_norm : s ^ 2 + 4 * (x ^ 2 + y ^ 2) = 1 := by
      have hw_sq : x ^ 2 + y ^ 2 = ‖ψ 0‖ ^ 2 * ‖ψ 1‖ ^ 2 := by
        have hn : Complex.normSq w = x ^ 2 + y ^ 2 := by
          simpa [x, y, sq] using Complex.normSq_apply w
        rw [← hn, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj,
          Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      rw [hw_sq]; dsimp [s]; linear_combination (‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 + 1) * hsum1
    have h2x_le : 2 * x ≤ δ := by
      have h2 := hk_sq 2
      rw [degeneracyFamily_two, overlap_equatorVec_sq_general hψ_norm 0,
        Real.cos_zero, Real.sin_zero] at h2
      change (1 + 2 * (x * 1 + y * 0)) / 2 ≤ M ^ 2 at h2
      dsimp [δ]; linarith
    have h3_le : -x + Real.sqrt 3 * y ≤ δ := by
      have h3 := hk_sq 3
      rw [degeneracyFamily_three,
        overlap_equatorVec_sq_general hψ_norm (Real.pi / 2 + Real.pi / 6),
        show Real.pi / 2 + Real.pi / 6 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] at h3
      change (1 + 2 * (x * -(1 / 2) + y * (Real.sqrt 3 / 2))) / 2 ≤ M ^ 2 at h3
      dsimp [δ]; linarith
    have h4_le : -x - Real.sqrt 3 * y ≤ δ := by
      have h4 := hk_sq 4
      rw [degeneracyFamily_four,
        overlap_equatorVec_sq_general hψ_norm (Real.pi + 2 * (Real.pi / 6)),
        show Real.pi + 2 * (Real.pi / 6) = Real.pi / 3 + Real.pi by ring,
        Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three] at h4
      change (1 + 2 * (x * -(1 / 2) + y * -(Real.sqrt 3 / 2))) / 2 ≤ M ^ 2 at h4
      dsimp [δ]; linarith
    have hxy_sq_le : x ^ 2 + y ^ 2 ≤ δ ^ 2 := by
      by_cases hcone : 0 ≤ x ∧ x ^ 2 + y ^ 2 ≤ (2 * x) ^ 2
      · exact hcone.2.trans (pow_le_pow_left₀ (by linarith) h2x_le 2)
      · have h3_abs : -x + Real.sqrt 3 * |y| ≤ δ := by
          rcases le_total 0 y with hy | hy
          · rwa [abs_of_nonneg hy]
          · rw [abs_of_nonpos hy]; linarith
        have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hs3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
        have hy_gt : Real.sqrt 3 * x ≤ |y| := by
          by_cases hx : 0 ≤ x
          · have hlt : (2 * x) ^ 2 < x ^ 2 + y ^ 2 := by
              by_contra hle; exact hcone ⟨hx, not_lt.mp hle⟩
            have hsq_lt : (Real.sqrt 3 * x) ^ 2 ≤ |y| ^ 2 := by
              rw [mul_pow, hs3_sq, sq_abs]; linarith
            nlinarith [abs_nonneg y, mul_nonneg hs3_nn hx]
          · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hs3_nn (le_of_not_ge hx)) (abs_nonneg y)
        have hlin_nn : 0 ≤ -x + Real.sqrt 3 * |y| := by
          have hs3_ge1 : 1 ≤ Real.sqrt 3 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith [abs_nonneg y]
        have hcone2 : x ^ 2 + y ^ 2 ≤ (-x + Real.sqrt 3 * |y|) ^ 2 := by
          have hnn : 0 ≤ 2 * |y| * (|y| - Real.sqrt 3 * x) :=
            mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg y)) (sub_nonneg.mpr hy_gt)
          nlinarith [sq_abs y, hs3_sq]
        exact hcone2.trans (pow_le_pow_left₀ hlin_nn h3_abs 2)
    have h5_le : 1 / 5 ≤ δ ^ 2 := by linarith
    have hinv5_le : 1 / Real.sqrt 5 ≤ δ := by
      rw [← Real.sqrt_sq hδ_nn, ← Real.sqrt_sq (by positivity : 0 ≤ 1 / Real.sqrt 5), hinv5_sq]
      exact Real.sqrt_le_sqrt h5_le
    have hM_sq : (1 + 1 / Real.sqrt 5) / 2 ≤ M ^ 2 := by dsimp [δ] at hinv5_le; linarith
    change Real.sqrt ((1 + 1 / Real.sqrt 5) / 2) ≤ M
    rw [← Real.sqrt_sq hM_nn]
    exact Real.sqrt_le_sqrt hM_sq

/-- **Section 4.2.1 (`main_v2.tex:422`, Fig. 1)**: the equilateral-triangle frame
`degeneracyFamily (π / 6)` has strictly larger mesh norm than the right-angle frame
`degeneracyFamily 0`, confirming its higher uniformity. -/
theorem meshNorm_degeneracyFamily_zero_lt_pi_div_six :
    meshNorm (degeneracyFamily 0) < meshNorm (degeneracyFamily (Real.pi / 6)) := by
  rw [meshNorm_degeneracyFamily_zero, meshNorm_degeneracyFamily_pi_div_six]
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : 1 / Real.sqrt 2 = Real.sqrt (1 / 2) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  rw [h1]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [show 0 < 1 / Real.sqrt 5 by positivity])

end MeshNormComputations

end Papers.arxiv_2504_21084
