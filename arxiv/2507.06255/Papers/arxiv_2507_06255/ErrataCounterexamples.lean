module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravabati Chingangbam, "On the statistical
   nature of Betti numbers and Euler characteristic of smooth random fields", arXiv:2507.06255,
   https://arxiv.org/abs/2507.06255v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06255.GaussianAndBinomial
public import Papers.arxiv_2507_06255.StateCounting

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Counterexamples for Source Discrepancies (`arXiv:2507.06255v1`)

This module provides self-contained, compiling counterexamples on genuine carriers for the five
compiled-source mathematical discrepancies documented in `README.md#formalization-notes` for
Pravabati Chingangbam, *On the statistical nature of Betti numbers and Euler characteristic of
smooth random fields* (`arXiv:2507.06255v1`):

1. **Section 4A, line 419 (`erratum_2d_euler_sign_counterexample`)**: the paper writes
   `m₀ = ∑_{j=2}^{j_max} j m_j` for `χ = 0` (and `>` for `χ > 0`), whereas
   `χ = m₀ - ∑_{j=2}^{j_max} (j - 1) m_j`. On `UnionSpace2D 2 ![1, 0, 1]`, singular homology gives
   `χ = 2 - 2 = 0` while `m₀ = 1 ≠ 2 = ∑_{j=2}^2 j m_j`.
2. **Section 4B
   (lines 462–479, `erratum_independent_variance_covariance_counterexample`)**: when expanding
   `Var[X]` and `cov[b₀, b₁]` for independent `m_j`'s, the paper omits the off-diagonal
   cross-expectation terms `+ ∑_{j ≠ k} w_j w_k P[m_j] P[m_k]`. For independent deterministic
   multiplicities `m₀ ≡ 1, m₁ ≡ 1`, true `Var[b₀] = 0` and `cov[b₀, b₁] = 0`, whereas the paper's
   uncorrected expressions evaluate to `-2` and `-1`.
3. **Section 4B3, lines 612–615 (`erratum_scaled_binomial_counterexample`)**: for
   `j = 2` and `X ~ Bin(1, 1/2)`, the scaled variable `2 X` assigns probability `0` to `{1}` and
   has expectation `1`, so it does not follow `Bin(1, p̃)` for any `p̃ ∈ [0, 1]`.
4. **Section 4C, Table 2 (line 771) and Case 2–3 state-count formulas
   (lines 783, 792, `erratum_state_count_table2_and_ordered_compositions`)**: at `b₀ = b₁ = 4`,
   `stateCount2D 4 4 = 5 ≠ 4` (omitting `(2, 0, 2, 0, 0)`), and the stars-and-bars sum
   `∑_{k=1}^{min(n₀, n₁)} C(n₁ - 1, k - 1)` counts ordered compositions (`4` at `(3, 3)`) rather
   than unordered integer partitions (`stateCount2D 3 3 = 3`).
5. **Section 5, 3D generating-function `b₁` formula (line 833,
   `erratum_3d_genfun_second_derivative_counterexample`)**: for `ℓ = 2` and `m_{(0, 0, 0, 1)} = 1`,
   `(-1)^2 ∂²h / ∂α₂² (0) = 1 ≠ 2 = bettiOne3D m`, whereas `-2 ∂h / ∂α₂ (0) = 2`.

## Main declarations

* `Papers.arxiv_2507_06255.erratum_2d_euler_sign_counterexample`.
* `Papers.arxiv_2507_06255.erratum_independent_variance_covariance_counterexample`.
* `Papers.arxiv_2507_06255.erratum_scaled_binomial_counterexample`.
* `Papers.arxiv_2507_06255.erratum_state_count_table2_and_ordered_compositions`.
* `Papers.arxiv_2507_06255.erratum_3d_genfun_second_derivative_counterexample`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2507.06255v1`, lines 419,
462–479, 612–615, 736–795, and 833).

## Formalization Notes

All five items above are catalogued with repairs in `README.md#formalization-notes`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace Papers.arxiv_2507_06255

/-- **Erratum 1 counterexample (Section 4A, line 419)**: for `m = ![1, 0, 1]` (`j_max = 2`),
`UnionSpace2D 2 m` has singular `b₀ = 2`, singular `b₁ = 2`, and `eulerChar2D m = 0`, yet
`m 0 = 1 ≠ 2 = ∑_{j=2}^2 j m_j`. Similarly `m' = ![2, 0, 1]` has `eulerChar2D m' = 1 > 0` while
`m' 0 = 2 = ∑_{j=2}^2 j m'_j`. -/
theorem erratum_2d_euler_sign_counterexample :
    let m : Fin 3 → ℕ := ![1, 0, 1]
    let m' : Fin 3 → ℕ := ![2, 0, 1]
    TauCeti.bettiNumber ℝ (UnionSpace2D 2 m) 0 = 2 ∧
    TauCeti.bettiNumber ℝ (UnionSpace2D 2 m) 1 = 2 ∧
    eulerChar2D m = 0 ∧
    m 0 ≠ 2 * m 2 ∧
    0 < eulerChar2D m' ∧
    ¬ (2 * m' 2 < m' 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bettiNumber_union2D_zero, betti0_2D_def, Fin.sum_univ_three]
    decide
  · rw [bettiNumber_union2D_one, betti1_2D_def, Fin.sum_univ_three]
    decide
  · simp [eulerChar_2D_def, betti0_2D_def, betti1_2D_def, Fin.sum_univ_three]
  · decide
  · simp [eulerChar_2D_def, betti0_2D_def, betti1_2D_def, Fin.sum_univ_three]
  · decide

/-- **Erratum 2 counterexample (Section 4B,
lines 462–479)**: on `(Unit, Measure.dirac ())`, the independent constant multiplicities
`m 0 ≡ 1, m 1 ≡ 1` have true `Var[b₀] = 0` and true `cov[b₀, b₁] = 0`, whereas the paper's
formulas omitting off-diagonal cross-expectations evaluate to `-2` and `-1`. -/
theorem erratum_independent_variance_covariance_counterexample :
    let P : Measure Unit := Measure.dirac ()
    let m : Fin 2 → Unit → ℝ := ![fun _ ↦ 1, fun _ ↦ 1]
    Pairwise (fun j k ↦ m j ⟂ᵢ[P] m k) ∧
    Var[randBettiZero2D m; P] = 0 ∧
    cov[randBettiZero2D m, randBettiOne2D m; P] = 0 ∧
    (∑ j : Fin 2, P[m j ^ 2]) - (∑ j : Fin 2, ∑ k : Fin 2, P[m j] * P[m k]) = -2 ∧
    (∑ j : Fin 2, (j : ℝ) * P[m j ^ 2]) -
      (∑ j : Fin 2, ∑ k : Fin 2, (j : ℝ) * P[m j] * P[m k]) = -1 := by
  dsimp only
  have hindep1 : (fun _ : Unit ↦ (1 : ℝ)) ⟂ᵢ[Measure.dirac ()] (fun _ : Unit ↦ (1 : ℝ)) := by
    rw [ProbabilityTheory.IndepFun_iff]
    intro s t _ _
    by_cases hs : () ∈ s <;> by_cases ht : () ∈ t <;> simp [hs, ht]
  have hp : Pairwise (fun j k ↦
      (![fun _ : Unit ↦ (1 : ℝ), fun _ ↦ 1] : Fin 2 → Unit → ℝ) j ⟂ᵢ[Measure.dirac ()]
      (![fun _ : Unit ↦ (1 : ℝ), fun _ ↦ 1] : Fin 2 → Unit → ℝ) k) := by
    intro j k _
    fin_cases j <;> fin_cases k <;> simpa using hindep1
  have hmem : ∀ j : Fin 2,
      MemLp ((![fun _ : Unit ↦ (1 : ℝ), fun _ ↦ 1] : Fin 2 → Unit → ℝ) j) 2 (Measure.dirac ()) := by
    intro j
    fin_cases j <;> simp
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · rw [variance_randBetti0_2D_of_pairwise_indep
      (m := ![fun _ : Unit ↦ (1 : ℝ), fun _ ↦ 1]) hmem hp]
    simp [variance_dirac]
  · rw [covariance_randBetti0_randBetti1_2D_of_pairwise_indep
      (m := ![fun _ : Unit ↦ (1 : ℝ), fun _ ↦ 1]) hmem hp]
    simp [variance_dirac]
  · simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_two]

/-- **Erratum 3 counterexample (Section 4B3, lines 612–615)**: for `j = 2` and
`X ~ Bin(ℝ, 1, 1/2)`, `2 * X` cannot have law `Bin(ℝ, 1, p̃)` for any `p̃ ∈ [0, 1]`, because
`P.map (fun ω ↦ 2 * X ω) {1} = 0` forces `p̃ = 0`, which contradicts `P[2 * X] = 1`. -/
theorem erratum_scaled_binomial_counterexample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ}
    (hX : HasLaw X Bin(ℝ, 1, ⟨1 / 2, by norm_num, by norm_num⟩) P) :
    ¬ ∃ p_tilde : I, HasLaw (fun ω ↦ (2 : ℝ) * X ω) Bin(ℝ, 1, p_tilde) P := by
  rintro ⟨p_tilde, h2X⟩
  have hmean : P[fun ω ↦ (2 : ℝ) * X ω] = 1 := by
    rw [integral_const_mul, integral_of_hasLaw_binomial hX]
    norm_num
  have hmean_tilde : P[fun ω ↦ (2 : ℝ) * X ω] = (p_tilde : ℝ) := by
    simpa using integral_of_hasLaw_binomial h2X
  have hp1 : (p_tilde : ℝ) = 1 := hmean_tilde.symm.trans hmean
  have hmeas_one : (P.map (fun ω ↦ (2 : ℝ) * X ω)) {(1 : ℝ)} = 1 := by
    rw [h2X.map_eq, map_cast_binomial_eq_sum_dirac,
      show Finset.Iic (1 : ℕ) = insert 0 {1} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [hp1]
  have hpre : (fun ω ↦ (2 : ℝ) * X ω) ⁻¹' {(1 : ℝ)} = X ⁻¹' {(1 / 2 : ℝ)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  have hhalf_zero : (P.map X) {(1 / 2 : ℝ)} = 0 := by
    rw [hX.map_eq, map_cast_binomial_eq_sum_dirac,
      show Finset.Iic (1 : ℕ) = insert 0 {1} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp
  have hmap_2x :
      (P.map (fun ω ↦ (2 : ℝ) * X ω)) {(1 : ℝ)} =
        P ((fun ω ↦ (2 : ℝ) * X ω) ⁻¹' {(1 : ℝ)}) :=
    Measure.map_apply_of_aemeasurable h2X.aemeasurable (measurableSet_singleton (1 : ℝ))
  have hmap_x : (P.map X) {(1 / 2 : ℝ)} = P (X ⁻¹' {(1 / 2 : ℝ)}) :=
    Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton (1 / 2 : ℝ))
  rw [hmap_2x, hpre, ← hmap_x, hhalf_zero] at hmeas_one
  exact zero_ne_one hmeas_one

/-- **Erratum 4 counterexample (Section 4C, Table 2 and Case 2–3 formulas, lines 736–795)**:
at `b₀ = b₁ = 4`, `stateCount2D 4 4 = 5 ≠ 4` (with fifth state `(2, 0, 2, 0, 0)`), and at
`(n₀, n₁) = (3, 3)` the ordered composition count equals `4` while the unordered state count
equals `3`. -/
theorem erratum_state_count_table2_and_ordered_compositions :
    stateCount2D 4 4 = 5 ∧
    (∑ j : Fin 5, (![2, 0, 2, 0, 0] : Fin 5 → ℕ) j = 4) ∧
    (∑ j : Fin 5, (j : ℕ) * (![2, 0, 2, 0, 0] : Fin 5 → ℕ) j = 4) ∧
    (∑ k ∈ Finset.Icc 1 (min 3 3), (3 - 1).choose (k - 1) = 4) ∧
    stateCount2D 3 3 = 3 := by
  refine ⟨stateCount2D_diag_values.2.2.2.2, ?_, ?_, ?_, stateCount2D_diag_values.2.2.2.1⟩
  · rw [Fin.sum_univ_five]
    decide
  · rw [Fin.sum_univ_five]
    decide
  · decide

/-- **Erratum 5 counterexample (Section 5, 3D generating-function `b₁` formula, line 833)**: for
`ℓ = 2`, `j_max = 1`, and a single `Q_{0001}` component (`m = Pi.single ⟨0, 0, ![0, 1]⟩ 1`), the
true first Betti number is `bettiOne3D m = 2`, whereas `(-1)^2 ∂²h / ∂α₂² (0) = 1 ≠ 2` and the
repaired first-derivative expression `- ∑_{n=1}^2 n ∂h / ∂α_n (0)` equals `2`. -/
theorem erratum_3d_genfun_second_derivative_counterexample :
    let J₀ : BasisIndex3D 1 2 := ⟨0, 0, ![0, 1]⟩
    let m : BasisIndex3D 1 2 → ℕ := Pi.single J₀ 1
    bettiOne3D m = 2 ∧
    deriv (deriv (fun x : ℝ ↦ genFun3D m 0 0 (Function.update 0 1 x))) 0 = 1 ∧
    - (1 * deriv (fun x : ℝ ↦ genFun3D m 0 0 (Function.update 0 0 x)) 0 +
       2 * deriv (fun x : ℝ ↦ genFun3D m 0 0 (Function.update 0 1 x)) 0) = 2 := by
  dsimp only
  let J₀ : BasisIndex3D 1 2 := ⟨0, 0, ![0, 1]⟩
  let m : BasisIndex3D 1 2 → ℕ := Pi.single J₀ 1
  have hb1 : bettiOne3D m = 2 := by
    rw [betti1_3D_def, Finset.sum_eq_single J₀]
    · simp [J₀, m, Fin.sum_univ_two]
    · intro J _ hJ
      simp [m, hJ]
    · intro hJ0
      exact False.elim (hJ0 (Finset.mem_univ J₀))
  have hgen0 : (fun x : ℝ ↦ genFun3D m 0 0 (Function.update 0 0 x)) = fun _ : ℝ ↦ 1 := by
    ext x
    rw [genFun3D_apply, Finset.sum_eq_single J₀]
    · simp [J₀, m, Fin.sum_univ_two]
    · intro J _ hJ
      simp [m, hJ]
    · intro hJ0
      exact False.elim (hJ0 (Finset.mem_univ J₀))
  have hgen1 :
      (fun x : ℝ ↦ genFun3D m 0 0 (Function.update 0 1 x)) = fun x : ℝ ↦ Real.exp (-x) := by
    ext x
    rw [genFun3D_apply, Finset.sum_eq_single J₀]
    · simp [J₀, m, Fin.sum_univ_two]
    · intro J _ hJ
      simp [m, hJ]
    · intro hJ0
      exact False.elim (hJ0 (Finset.mem_univ J₀))
  have hd0 : deriv (fun x : ℝ ↦ genFun3D m 0 0 (Function.update 0 0 x)) 0 = 0 := by
    rw [hgen0]
    simp
  have hd1 :
      deriv (fun x : ℝ ↦ genFun3D m 0 0 (Function.update 0 1 x)) = fun x ↦ -Real.exp (-x) := by
    rw [hgen1]
    ext x
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    exact h1.deriv
  have hd2 : deriv (deriv (fun x : ℝ ↦ genFun3D m 0 0 (Function.update 0 1 x))) 0 = 1 := by
    rw [hd1]
    have h2 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) 1 0 :=
      (((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0)).fun_neg).congr_deriv (by simp)
    exact h2.deriv
  refine ⟨hb1, hd2, ?_⟩
  rw [hd0, congrFun hd1 0]
  norm_num

end Papers.arxiv_2507_06255
