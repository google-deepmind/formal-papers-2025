module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miguel Abadi, "Large Deviation inequalities for sums of positive correlated variables with
clustering", arXiv:2512.10085, https://arxiv.org/abs/2512.10085. Original paper copyright (c) 2025
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Examples of Clustered Processes for Large Deviations

This module formalizes the four concrete examples of clustered processes studied in Section 3.2
of Miguel Abadi, *Large Deviation inequalities for sums of positive correlated variables with
clustering* (`arXiv:2512.10085v1`):

1. **Perturbed Markov chain (`q = 1`)**: transition matrix `perturbedMarkovMatrix`, stationary
   distribution `perturbedMarkovStationary`, Kac's formula, positive one-step covariance, mixing
   coefficient identity, geometric residual cluster mean and moment generating function, the
   explicit expression for `κ₁`, and the applicability range `ε ≤ 2 p*`.
2. **Symmetric random walk on a complete graph with a self-loop (`q = 1`)**: specialization of the
   perturbed Markov chain to uniform `q_j = 1 / (ℓ + 2)` and `ρ = (ℓ + 1) / (ℓ + 2)`.
3. **Markov chain with stretching cluster (`q = 2`)**: transition matrix `stretchingMarkovMatrix`,
   stationary distribution `stretchingMarkovStationary`, `q = 2` geometric cluster parameters,
   quadratic characteristic polynomial `z² - z - d`, and Vandermonde initial-condition system.
4. **Generalized Smith model (`q = 1`)**: block-length mean, residual MGF `smithPaperMGF`, its
   finite geometric sum identity, residual mean `1 / 2`, the `κ₁` identity, and the stationary
   size-biased residual mean `(b + 1) / 4`.

## Main declarations

- `Papers.arxiv_2512_10085.perturbedMarkovMatrix`,
  `Papers.arxiv_2512_10085.perturbedMarkovStationary`
- `Papers.arxiv_2512_10085.perturbedMarkovMatrix_nonneg`,
  `Papers.arxiv_2512_10085.perturbedMarkovMatrix_row_sum`
- `Papers.arxiv_2512_10085.perturbedMarkovStationary_nonneg`,
  `Papers.arxiv_2512_10085.perturbedMarkovStationary_sum_one`,
  `Papers.arxiv_2512_10085.perturbedMarkovStationary_invariant`
- `Papers.arxiv_2512_10085.perturbedMarkov_kac_formula`,
  `Papers.arxiv_2512_10085.perturbedMarkov_oneStep_cov`,
  `Papers.arxiv_2512_10085.perturbedMarkov_mixing_eq`
- `Papers.arxiv_2512_10085.geom_residual_mean`, `Papers.arxiv_2512_10085.geom_residual_mgf`,
  `Papers.arxiv_2512_10085.geom_kappaOne_eq`,
  `Papers.arxiv_2512_10085.perturbedMarkov_applicability`
- `Papers.arxiv_2512_10085.completeGraphWalk_params`
- `Papers.arxiv_2512_10085.stretchingMarkovMatrix`,
  `Papers.arxiv_2512_10085.stretchingMarkovStationary`
- `Papers.arxiv_2512_10085.stretchingMarkovMatrix_nonneg`,
  `Papers.arxiv_2512_10085.stretchingMarkovMatrix_row_sum`
- `Papers.arxiv_2512_10085.stretchingMarkovStationary_nonneg`,
  `Papers.arxiv_2512_10085.stretchingMarkovStationary_sum_one`,
  `Papers.arxiv_2512_10085.stretchingMarkovStationary_invariant`
- `Papers.arxiv_2512_10085.stretchingMarkov_kac_formula`,
  `Papers.arxiv_2512_10085.stretchingMarkov_cluster_params`
- `Papers.arxiv_2512_10085.quadratic_roots_spec`, `Papers.arxiv_2512_10085.vandermonde_two_sol`,
  `Papers.arxiv_2512_10085.vandermonde_two_paper_formula_sum_zero`
- `Papers.arxiv_2512_10085.smithPaperMGF`, `Papers.arxiv_2512_10085.smith_block_mean`,
  `Papers.arxiv_2512_10085.smithPaperMGF_eq_sum`,
  `Papers.arxiv_2512_10085.smith_paper_residual_mean`,
  `Papers.arxiv_2512_10085.smith_kappaOne_eq`,
  `Papers.arxiv_2512_10085.smith_stationary_sizeBiased_residual_mean`

## Source correspondence

- Example (a) (Perturbed Markov chain): `2021-06-25.tex`, lines 498–548.
- Example (b) (Symmetric random walk with loop): `2021-06-25.tex`, lines 550–559.
- Example (c) (Markov chain with stretching cluster): `2021-06-25.tex`, lines 561–624.
- Example (d) (Generalized Smith model): `2021-06-25.tex`, lines 628–657.
-/

namespace Papers.arxiv_2512_10085

open scoped BigOperators Matrix

public section

/-! ### Example (a): Perturbed Markov chain -/

/-- Transition matrix of the perturbed Markov chain on `Fin (ℓ + 2)` with base distribution `q`
and self-transition probability `ρ` at the distinguished state `Fin.last (ℓ + 1)`.
For `i ≠ Fin.last (ℓ + 1)`, row `i` equals `q`. For `i = Fin.last (ℓ + 1)`, the diagonal entry
is `ρ` and each off-diagonal entry `j ≠ i` is `q j * (1 - ρ) / (1 - q (Fin.last (ℓ + 1)))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def perturbedMarkovMatrix {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ : ℝ) :
    Matrix (Fin (ℓ + 2)) (Fin (ℓ + 2)) ℝ :=
  Matrix.of fun i j ↦
    if i = Fin.last (ℓ + 1) then
      if j = Fin.last (ℓ + 1) then ρ
      else q j * (1 - ρ) / (1 - q (Fin.last (ℓ + 1)))
    else q j

lemma perturbedMarkovMatrix_def {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ : ℝ) (i j : Fin (ℓ + 2)) :
    perturbedMarkovMatrix q ρ i j =
      if i = Fin.last (ℓ + 1) then
        if j = Fin.last (ℓ + 1) then ρ
        else q j * (1 - ρ) / (1 - q (Fin.last (ℓ + 1)))
      else q j := rfl

@[simp]
lemma perturbedMarkovMatrix_apply_ne_last {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ : ℝ)
    {i : Fin (ℓ + 2)} (hi : i ≠ Fin.last (ℓ + 1)) (j : Fin (ℓ + 2)) :
    perturbedMarkovMatrix q ρ i j = q j := by
  simp [perturbedMarkovMatrix, hi]

@[simp]
lemma perturbedMarkovMatrix_apply_last_last {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ : ℝ) :
    perturbedMarkovMatrix q ρ (Fin.last (ℓ + 1)) (Fin.last (ℓ + 1)) = ρ := by
  simp [perturbedMarkovMatrix]

@[simp]
lemma perturbedMarkovMatrix_apply_last_ne {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ : ℝ)
    {j : Fin (ℓ + 2)} (hj : j ≠ Fin.last (ℓ + 1)) :
    perturbedMarkovMatrix q ρ (Fin.last (ℓ + 1)) j =
      q j * (1 - ρ) / (1 - q (Fin.last (ℓ + 1))) := by
  simp [perturbedMarkovMatrix, hj]

/-- Stationary distribution of the perturbed Markov chain `perturbedMarkovMatrix q ρ`.
It assigns mass `q_last / (1 - ρ + q_last)` to `Fin.last (ℓ + 1)` and
`q i * (1 - ρ) / ((1 - q_last) * (1 - ρ + q_last))` to every `i ≠ Fin.last (ℓ + 1)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def perturbedMarkovStationary {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ : ℝ) :
    Fin (ℓ + 2) → ℝ := fun i ↦
  let ql := q (Fin.last (ℓ + 1))
  if i = Fin.last (ℓ + 1) then ql / (1 - ρ + ql)
  else q i * (1 - ρ) / ((1 - ql) * (1 - ρ + ql))

lemma perturbedMarkovStationary_def {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ : ℝ) (i : Fin (ℓ + 2)) :
    perturbedMarkovStationary q ρ i =
      if i = Fin.last (ℓ + 1) then q (Fin.last (ℓ + 1)) / (1 - ρ + q (Fin.last (ℓ + 1)))
      else q i * (1 - ρ) / ((1 - q (Fin.last (ℓ + 1))) * (1 - ρ + q (Fin.last (ℓ + 1)))) := rfl

@[simp]
lemma perturbedMarkovStationary_last {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ : ℝ) :
    perturbedMarkovStationary q ρ (Fin.last (ℓ + 1)) =
      q (Fin.last (ℓ + 1)) / (1 - ρ + q (Fin.last (ℓ + 1))) := by
  simp [perturbedMarkovStationary]

@[simp]
lemma perturbedMarkovStationary_ne_last {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ : ℝ)
    {i : Fin (ℓ + 2)} (hi : i ≠ Fin.last (ℓ + 1)) :
    perturbedMarkovStationary q ρ i =
      q i * (1 - ρ) / ((1 - q (Fin.last (ℓ + 1))) * (1 - ρ + q (Fin.last (ℓ + 1)))) := by
  simp [perturbedMarkovStationary, hi]

private lemma sum_fin_erase_last {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i ∈ Finset.univ.erase (Fin.last n), f i = (∑ i : Fin (n + 1), f i) - f (Fin.last n) := by
  have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (Fin.last n))
  linarith

/-- Every entry of `perturbedMarkovMatrix q ρ` is nonnegative when `q` is a probability
distribution with `q (Fin.last _) < 1` and `ρ ∈ (0, 1)`. -/
theorem perturbedMarkovMatrix_nonneg {ℓ : ℕ} {q : Fin (ℓ + 2) → ℝ} {ρ : ℝ}
    (hq_nonneg : ∀ i, 0 ≤ q i) (hq_last_lt : q (Fin.last (ℓ + 1)) < 1)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (i j : Fin (ℓ + 2)) :
    0 ≤ perturbedMarkovMatrix q ρ i j := by
  by_cases hi : i = Fin.last (ℓ + 1)
  · subst hi
    by_cases hj : j = Fin.last (ℓ + 1)
    · subst hj
      simpa using hρ_pos.le
    · rw [perturbedMarkovMatrix_apply_last_ne q ρ hj]
      have h1 : 0 ≤ q j := hq_nonneg j
      have h2 : 0 ≤ 1 - ρ := by linarith
      have h3 : 0 < 1 - q (Fin.last (ℓ + 1)) := by linarith
      positivity
  · rw [perturbedMarkovMatrix_apply_ne_last q ρ hi]
    exact hq_nonneg j

/-- Every row of `perturbedMarkovMatrix q ρ` sums to `1`. -/
theorem perturbedMarkovMatrix_row_sum {ℓ : ℕ} {q : Fin (ℓ + 2) → ℝ} {ρ : ℝ}
    (hq_sum : ∑ i, q i = 1) (hq_last_lt : q (Fin.last (ℓ + 1)) < 1) (i : Fin (ℓ + 2)) :
    ∑ j : Fin (ℓ + 2), perturbedMarkovMatrix q ρ i j = 1 := by
  by_cases hi : i = Fin.last (ℓ + 1)
  · subst hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last (ℓ + 1)))]
    rw [perturbedMarkovMatrix_apply_last_last]
    have hsum :
        ∑ j ∈ Finset.univ.erase (Fin.last (ℓ + 1)),
            perturbedMarkovMatrix q ρ (Fin.last (ℓ + 1)) j =
          ∑ j ∈ Finset.univ.erase (Fin.last (ℓ + 1)),
            q j * ((1 - ρ) / (1 - q (Fin.last (ℓ + 1)))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [perturbedMarkovMatrix_apply_last_ne q ρ (Finset.ne_of_mem_erase hj), mul_div_assoc]
    rw [hsum, ← Finset.sum_mul, sum_fin_erase_last, hq_sum]
    have hne : 1 - q (Fin.last (ℓ + 1)) ≠ 0 := by linarith
    field_simp [hne]
    ring
  · have hsum : ∑ j : Fin (ℓ + 2), perturbedMarkovMatrix q ρ i j = ∑ j, q j :=
      Finset.sum_congr rfl fun j _ ↦ perturbedMarkovMatrix_apply_ne_last q ρ hi j
    rw [hsum, hq_sum]

/-- Every entry of `perturbedMarkovStationary q ρ` is nonnegative. -/
theorem perturbedMarkovStationary_nonneg {ℓ : ℕ} {q : Fin (ℓ + 2) → ℝ} {ρ : ℝ}
    (hq_nonneg : ∀ i, 0 ≤ q i) (hq_last_pos : 0 < q (Fin.last (ℓ + 1)))
    (hq_last_lt : q (Fin.last (ℓ + 1)) < 1) (hρ_lt : ρ < 1) (i : Fin (ℓ + 2)) :
    0 ≤ perturbedMarkovStationary q ρ i := by
  have hden : 0 < 1 - ρ + q (Fin.last (ℓ + 1)) := by linarith
  by_cases hi : i = Fin.last (ℓ + 1)
  · subst hi
    rw [perturbedMarkovStationary_last]
    positivity
  · rw [perturbedMarkovStationary_ne_last q ρ hi]
    have h1 : 0 ≤ q i := hq_nonneg i
    have h2 : 0 < 1 - ρ := by linarith
    have h3 : 0 < 1 - q (Fin.last (ℓ + 1)) := by linarith
    positivity

/-- The stationary distribution `perturbedMarkovStationary q ρ` sums to `1`. -/
theorem perturbedMarkovStationary_sum_one {ℓ : ℕ} {q : Fin (ℓ + 2) → ℝ} {ρ : ℝ}
    (hq_sum : ∑ i, q i = 1) (hq_last_pos : 0 < q (Fin.last (ℓ + 1)))
    (hq_last_lt : q (Fin.last (ℓ + 1)) < 1) (hρ_lt : ρ < 1) :
    ∑ i : Fin (ℓ + 2), perturbedMarkovStationary q ρ i = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last (ℓ + 1)))]
  rw [perturbedMarkovStationary_last]
  have hsum :
      ∑ i ∈ Finset.univ.erase (Fin.last (ℓ + 1)), perturbedMarkovStationary q ρ i =
        ∑ i ∈ Finset.univ.erase (Fin.last (ℓ + 1)),
          q i * ((1 - ρ) / ((1 - q (Fin.last (ℓ + 1))) * (1 - ρ + q (Fin.last (ℓ + 1))))) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [perturbedMarkovStationary_ne_last q ρ (Finset.ne_of_mem_erase hi), mul_div_assoc]
  rw [hsum, ← Finset.sum_mul, sum_fin_erase_last, hq_sum]
  have h1 : 1 - q (Fin.last (ℓ + 1)) ≠ 0 := by linarith
  have h2 : 1 - ρ + q (Fin.last (ℓ + 1)) ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

/-- Stationarity of `perturbedMarkovStationary q ρ`: `π ᵥ* Q = π`. -/
theorem perturbedMarkovStationary_invariant {ℓ : ℕ} {q : Fin (ℓ + 2) → ℝ} {ρ : ℝ}
    (hq_sum : ∑ i, q i = 1) (hq_last_pos : 0 < q (Fin.last (ℓ + 1)))
    (hq_last_lt : q (Fin.last (ℓ + 1)) < 1) (hρ_lt : ρ < 1) :
    perturbedMarkovStationary q ρ ᵥ* perturbedMarkovMatrix q ρ =
      perturbedMarkovStationary q ρ := by
  ext j
  rw [Matrix.vecMul, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last (ℓ + 1)))]
  have h1 : 1 - q (Fin.last (ℓ + 1)) ≠ 0 := by linarith
  have h2 : 1 - ρ + q (Fin.last (ℓ + 1)) ≠ 0 := by linarith
  have hrest :
      ∑ i ∈ Finset.univ.erase (Fin.last (ℓ + 1)),
          perturbedMarkovStationary q ρ i * perturbedMarkovMatrix q ρ i j =
        (1 - ρ) / (1 - ρ + q (Fin.last (ℓ + 1))) * q j := by
    have hcongr :
        ∑ i ∈ Finset.univ.erase (Fin.last (ℓ + 1)),
            perturbedMarkovStationary q ρ i * perturbedMarkovMatrix q ρ i j =
          ∑ i ∈ Finset.univ.erase (Fin.last (ℓ + 1)),
            q i * (((1 - ρ) / ((1 - q (Fin.last (ℓ + 1))) *
              (1 - ρ + q (Fin.last (ℓ + 1))))) * q j) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne := Finset.ne_of_mem_erase hi
      rw [perturbedMarkovStationary_ne_last q ρ hne, perturbedMarkovMatrix_apply_ne_last q ρ hne]
      ring
    rw [hcongr, ← Finset.sum_mul, sum_fin_erase_last, hq_sum]
    field_simp [h1, h2]
  rw [hrest, perturbedMarkovStationary_last]
  by_cases hj : j = Fin.last (ℓ + 1)
  · subst hj
    rw [perturbedMarkovMatrix_apply_last_last, perturbedMarkovStationary_last]
    field_simp [h2]
    ring
  · rw [perturbedMarkovMatrix_apply_last_ne q ρ hj, perturbedMarkovStationary_ne_last q ρ hj]
    field_simp [h1, h2]
    ring

/-- Kac's lemma formula for the stationary probability of the distinguished state `ℓ` in the
perturbed Markov chain: `(ρ + (1 - ρ) * (1 + 1 / q_ℓ))⁻¹ = q_ℓ / (1 - ρ + q_ℓ)`. -/
theorem perturbedMarkov_kac_formula {q_l ρ : ℝ} (hq_pos : 0 < q_l) (hρ_lt : ρ < 1) :
    (ρ + (1 - ρ) * (1 + 1 / q_l))⁻¹ = q_l / (1 - ρ + q_l) := by
  have hq_ne : q_l ≠ 0 := hq_pos.ne'
  have hden : 1 - ρ + q_l ≠ 0 := by linarith
  have hmul : (ρ + (1 - ρ) * (1 + 1 / q_l)) * (q_l / (1 - ρ + q_l)) = 1 := by
    field_simp [hq_ne, hden]
    ring
  exact inv_eq_of_mul_eq_one_right hmul

/-- One-step covariance of the indicator of the distinguished state in the perturbed Markov chain:
`p * ρ - p ^ 2 = p * (ρ - p)`, which is strictly positive iff `p < ρ` (for `0 < p`). -/
theorem perturbedMarkov_oneStep_cov {p ρ : ℝ} (hp : 0 < p) :
    p * ρ - p ^ 2 = p * (ρ - p) ∧ (0 < p * ρ - p ^ 2 ↔ p < ρ) := by
  refine ⟨by ring, ?_⟩
  have heq : p * ρ - p ^ 2 = p * (ρ - p) := by ring
  rw [heq, mul_pos_iff_of_pos_left hp, sub_pos]

/-- Mixing coefficient identity for the perturbed Markov chain at gap `q = 1`: with
`p = q_l / (1 - ρ + q_l)`, `max (q_l / p) ((1 - q_l) / (1 - p))` equals
`max (1 - ρ + q_l) ((1 - q_l) * (1 - ρ + q_l) / (1 - ρ))`. -/
theorem perturbedMarkov_mixing_eq {q_l ρ : ℝ} (hq_pos : 0 < q_l) (hρ_lt : ρ < 1) :
    let p := q_l / (1 - ρ + q_l)
    max (q_l / p) ((1 - q_l) / (1 - p)) =
      max (1 - ρ + q_l) ((1 - q_l) * (1 - ρ + q_l) / (1 - ρ)) := by
  intro p
  have hq_ne : q_l ≠ 0 := hq_pos.ne'
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  have hden : 1 - ρ + q_l ≠ 0 := by linarith
  have hfirst : q_l / p = 1 - ρ + q_l := by
    dsimp [p]
    field_simp [hq_ne, hden]
  have hsecond : (1 - q_l) / (1 - p) = (1 - q_l) * (1 - ρ + q_l) / (1 - ρ) := by
    dsimp [p]
    have h1mp : 1 - q_l / (1 - ρ + q_l) = (1 - ρ) / (1 - ρ + q_l) := by
      field_simp [hden]
      ring
    rw [h1mp]
    field_simp [h1ρ, hden]
  rw [hfirst, hsecond]

/-- Mean of a geometric residual cluster size with failure probability `ρ ∈ [0, 1)`:
`∑' k : ℕ, (1 - ρ) * ρ ^ k * k = ρ / (1 - ρ)`. -/
theorem geom_residual_mean {ρ : ℝ} (hρ_nonneg : 0 ≤ ρ) (hρ_lt : ρ < 1) :
    ∑' k : ℕ, (1 - ρ) * ρ ^ k * (k : ℝ) = ρ / (1 - ρ) := by
  have hnorm : ‖ρ‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hρ_nonneg]
    exact hρ_lt
  have htsum : ∑' k : ℕ, (k : ℝ) * ρ ^ k = ρ / (1 - ρ) ^ 2 :=
    tsum_coe_mul_geometric_of_norm_lt_one hnorm
  have hrewrite :
      (fun k : ℕ ↦ (1 - ρ) * ρ ^ k * (k : ℝ)) = fun k : ℕ ↦ (1 - ρ) * ((k : ℝ) * ρ ^ k) := by
    funext k
    ring
  rw [hrewrite, tsum_mul_left, htsum]
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  field_simp [h1ρ]

/-- Moment generating function of a geometric residual cluster size with failure probability
`ρ ∈ [0, 1)`: for `ρ * exp λ < 1`,
`∑' k : ℕ, (1 - ρ) * ρ ^ k * exp (λ * k) = (1 - ρ) / (1 - ρ * exp λ)`. -/
theorem geom_residual_mgf {ρ lam : ℝ} (hρ_nonneg : 0 ≤ ρ) (hρ_exp : ρ * Real.exp lam < 1) :
    ∑' k : ℕ, (1 - ρ) * ρ ^ k * Real.exp (lam * (k : ℝ)) =
      (1 - ρ) / (1 - ρ * Real.exp lam) := by
  have hbase_nonneg : 0 ≤ ρ * Real.exp lam := mul_nonneg hρ_nonneg (Real.exp_pos lam).le
  have hrewrite :
      (fun k : ℕ ↦ (1 - ρ) * ρ ^ k * Real.exp (lam * (k : ℝ))) =
        fun k : ℕ ↦ (1 - ρ) * (ρ * Real.exp lam) ^ k := by
    funext k
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) lam]
    ring
  rw [hrewrite, tsum_mul_left, tsum_geometric_of_lt_one hbase_nonneg hρ_exp, div_eq_mul_inv]

/-- Explicit formulas for `κ₁` of a geometric residual cluster size for `λ₀ > 0` with
`ρ * exp λ₀ < 1`. -/
theorem geom_kappaOne_eq {ρ lam0 : ℝ} (hlam0 : 0 < lam0) (hρ_exp : ρ * Real.exp lam0 < 1) :
    ((1 - ρ) / (1 - ρ * Real.exp lam0) - 1) / lam0 =
      ρ * (Real.exp lam0 - 1) / ((1 - ρ * Real.exp lam0) * lam0) ∧
    ρ * (Real.exp lam0 - 1) / ((1 - ρ * Real.exp lam0) * lam0) =
      (ρ / (1 - ρ * Real.exp lam0)) *
        (((Real.exp lam0 - 1 - lam0) / lam0 ^ 2) * lam0 + 1) := by
  have hlam_ne : lam0 ≠ 0 := hlam0.ne'
  have hden : 1 - ρ * Real.exp lam0 ≠ 0 := by linarith
  constructor <;> field_simp [hlam_ne, hden] <;> ring

/-- Applicability range of the geometric MGF and square-root factor for the perturbed Markov chain:
whenever `0 < ρ < 1`, `0 < pStar`, and `0 < ε ≤ 2 * pStar`, we have
`(ε / pStar) * ((1 - ρ) / (1 + ρ)) < -Real.log ρ` and
`1 < √(1 + 3 * ε / (4 * pStar)) ≤ √(5 / 2)`. -/
theorem perturbedMarkov_applicability {ρ pStar ε : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hpStar : 0 < pStar) (hε_pos : 0 < ε) (hε_le : ε ≤ 2 * pStar) :
    (ε / pStar) * ((1 - ρ) / (1 + ρ)) < -Real.log ρ ∧
      1 < Real.sqrt (1 + 3 * ε / (4 * pStar)) ∧
      Real.sqrt (1 + 3 * ε / (4 * pStar)) ≤ Real.sqrt (5 / 2) := by
  have hdiv_le : ε / pStar ≤ 2 := (div_le_iff₀ hpStar).2 hε_le
  have hdiv_pos : 0 < ε / pStar := div_pos hε_pos hpStar
  have hfrac_pos : 0 < (1 - ρ) / (1 + ρ) := div_pos (by linarith) (by linarith)
  have hstep1 : (ε / pStar) * ((1 - ρ) / (1 + ρ)) ≤ 2 * ((1 - ρ) / (1 + ρ)) :=
    mul_le_mul_of_nonneg_right hdiv_le hfrac_pos.le
  have hlog : 2 * ((1 - ρ) / (1 + ρ)) < -Real.log ρ := by
    have hx_pos : 0 < (1 - ρ) / ρ := div_pos (by linarith) hρ_pos
    have hlt := Real.lt_log_one_add_of_pos hx_pos
    have h1 : 1 + (1 - ρ) / ρ = ρ⁻¹ := by
      field_simp [hρ_pos.ne']
      ring
    have h2 : 2 * ((1 - ρ) / ρ) / ((1 - ρ) / ρ + 2) = 2 * ((1 - ρ) / (1 + ρ)) := by
      have h1p : 1 + ρ ≠ 0 := by linarith
      field_simp [hρ_pos.ne', h1p]
      ring
    rw [h1, h2, Real.log_inv] at hlt
    exact hlt
  refine ⟨lt_of_le_of_lt hstep1 hlog, ?_, ?_⟩
  · have hgt : 1 < 1 + 3 * ε / (4 * pStar) := by
      have hpos : 0 < 3 * ε / (4 * pStar) := by positivity
      linarith
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by simpa using hgt)
  · refine Real.sqrt_le_sqrt ?_
    have hle : 3 * ε / (4 * pStar) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

/-! ### Example (b): Symmetric random walk on `K_{ℓ + 2}` with loop at the last vertex -/

/-- Exact parameters for the symmetric random walk on the complete graph with `ℓ + 2` vertices and
a self-loop at the last vertex, obtained by specializing `perturbedMarkovMatrix` to uniform
`q_j = 1 / (ℓ + 2)` and `ρ = (ℓ + 1) / (ℓ + 2)`. -/
theorem completeGraphWalk_params (ℓ : ℕ) (ε : ℝ) :
    let q : Fin (ℓ + 2) → ℝ := fun _ ↦ 1 / (ℓ + 2 : ℝ)
    let ρ : ℝ := (ℓ + 1 : ℝ) / (ℓ + 2 : ℝ)
    let p : ℝ := perturbedMarkovStationary q ρ (Fin.last (ℓ + 1))
    let μ₁ : ℝ := ρ / (1 - ρ)
    let ψ1 : ℝ := max (q (Fin.last (ℓ + 1)) / p) ((1 - q (Fin.last (ℓ + 1))) / (1 - p))
    p = 1 / 2 ∧
      μ₁ = (ℓ + 1 : ℝ) ∧
      1 / (1 + 2 * μ₁) = 1 / (2 * (ℓ + 2 : ℝ) - 1) ∧
      ψ1 = 2 * (ℓ + 1 : ℝ) / (ℓ + 2 : ℝ) ∧
      ε / (ψ1 * p * (1 + 2 * μ₁)) =
        ε * (ℓ + 2 : ℝ) / ((ℓ + 1 : ℝ) * (2 * (ℓ + 2 : ℝ) - 1)) := by
  intro q ρ p μ₁ ψ1
  have h2 : (ℓ + 2 : ℝ) ≠ 0 := by positivity
  have h1 : (ℓ + 1 : ℝ) ≠ 0 := by positivity
  have h2m1 : 2 * (ℓ + 2 : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    linarith
  have hp : p = 1 / 2 := by
    dsimp [p, q, ρ]
    rw [perturbedMarkovStationary_last]
    field_simp [h2]
    ring
  have hμ₁ : μ₁ = (ℓ + 1 : ℝ) := by
    dsimp [μ₁, ρ]
    field_simp [h2]
    ring
  have hrecip : 1 / (1 + 2 * μ₁) = 1 / (2 * (ℓ + 2 : ℝ) - 1) := by
    rw [hμ₁]
    ring_nf
  have hψ1 : ψ1 = 2 * (ℓ + 1 : ℝ) / (ℓ + 2 : ℝ) := by
    dsimp [ψ1]
    rw [hp]
    dsimp [q]
    have hleft : 1 / (ℓ + 2 : ℝ) / (1 / 2 : ℝ) = 2 / (ℓ + 2 : ℝ) := by
      field_simp [h2]
    have hright : (1 - 1 / (ℓ + 2 : ℝ)) / (1 - 1 / 2 : ℝ) = 2 * (ℓ + 1 : ℝ) / (ℓ + 2 : ℝ) := by
      field_simp [h2]
      ring
    rw [hleft, hright, max_eq_right]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    linarith
  refine ⟨hp, hμ₁, hrecip, hψ1, ?_⟩
  rw [hp, hμ₁, hψ1]
  field_simp [h2, h1, h2m1]
  ring

/-! ### Example (c): Markov chain with stretching cluster (`q = 2`) -/

/-- Transition matrix of the stretching-cluster Markov chain on `Fin (ℓ + 3)` with base
distribution `q : Fin (ℓ + 2) → ℝ` and split self/satellite transition weights `ρ₀`, `ρ₁`
(`ρ = ρ₀ + ρ₁`). State `Fin.castSucc (Fin.last (ℓ + 1))` represents state `ℓ`, and
`Fin.last (ℓ + 2)` represents the extra state `ℓ + 1` linked deterministically back to state `ℓ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stretchingMarkovMatrix {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ)
    (ρ₀ ρ₁ : ℝ) :
    Matrix (Fin (ℓ + 3)) (Fin (ℓ + 3)) ℝ :=
  Matrix.of fun i j ↦
    let stateL : Fin (ℓ + 3) := Fin.castSucc (Fin.last (ℓ + 1))
    let stateExtra : Fin (ℓ + 3) := Fin.last (ℓ + 2)
    let ρ := ρ₀ + ρ₁
    if i = stateExtra then
      if j = stateL then 1 else 0
    else if i = stateL then
      if j = stateExtra then ρ₁
      else if j = stateL then ρ₀
      else Fin.lastCases 0 (fun j' ↦ q j' * (1 - ρ) / (1 - q (Fin.last (ℓ + 1)))) j
    else
      Fin.lastCases 0 q j

lemma stretchingMarkovMatrix_def {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ₀ ρ₁ : ℝ)
    (i j : Fin (ℓ + 3)) :
    stretchingMarkovMatrix q ρ₀ ρ₁ i j =
      if i = Fin.last (ℓ + 2) then
        if j = Fin.castSucc (Fin.last (ℓ + 1)) then 1 else 0
      else if i = Fin.castSucc (Fin.last (ℓ + 1)) then
        if j = Fin.last (ℓ + 2) then ρ₁
        else if j = Fin.castSucc (Fin.last (ℓ + 1)) then ρ₀
        else Fin.lastCases 0 (fun j' ↦ q j' * (1 - (ρ₀ + ρ₁)) / (1 - q (Fin.last (ℓ + 1)))) j
      else
        Fin.lastCases 0 q j := rfl

@[simp]
lemma stretchingMarkovMatrix_extra_stateL {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ₀ ρ₁ : ℝ) :
    stretchingMarkovMatrix q ρ₀ ρ₁ (Fin.last (ℓ + 2)) (Fin.castSucc (Fin.last (ℓ + 1))) = 1 := by
  simp [stretchingMarkovMatrix]

@[simp]
lemma stretchingMarkovMatrix_extra_ne {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ₀ ρ₁ : ℝ)
    {j : Fin (ℓ + 3)} (hj : j ≠ Fin.castSucc (Fin.last (ℓ + 1))) :
    stretchingMarkovMatrix q ρ₀ ρ₁ (Fin.last (ℓ + 2)) j = 0 := by
  simp [stretchingMarkovMatrix, hj]

@[simp]
lemma stretchingMarkovMatrix_stateL_extra {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ₀ ρ₁ : ℝ) :
    stretchingMarkovMatrix q ρ₀ ρ₁ (Fin.castSucc (Fin.last (ℓ + 1))) (Fin.last (ℓ + 2)) = ρ₁ := by
  simp [stretchingMarkovMatrix, Fin.castSucc_ne_last]

@[simp]
lemma stretchingMarkovMatrix_stateL_stateL {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ₀ ρ₁ : ℝ) :
    stretchingMarkovMatrix q ρ₀ ρ₁
      (Fin.castSucc (Fin.last (ℓ + 1))) (Fin.castSucc (Fin.last (ℓ + 1))) = ρ₀ := by
  simp [stretchingMarkovMatrix, Fin.castSucc_ne_last]

@[simp]
lemma stretchingMarkovMatrix_stateL_castSucc_ne {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ₀ ρ₁ : ℝ)
    {j' : Fin (ℓ + 2)} (hj' : j' ≠ Fin.last (ℓ + 1)) :
    stretchingMarkovMatrix q ρ₀ ρ₁ (Fin.castSucc (Fin.last (ℓ + 1))) (Fin.castSucc j') =
      q j' * (1 - (ρ₀ + ρ₁)) / (1 - q (Fin.last (ℓ + 1))) := by
  have hne : Fin.castSucc j' ≠ Fin.castSucc (Fin.last (ℓ + 1)) := by
    intro h
    exact hj' (Fin.castSucc_inj.1 h)
  simp [stretchingMarkovMatrix, Fin.castSucc_ne_last, hne]

@[simp]
lemma stretchingMarkovMatrix_castSucc_ne_castSucc {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ₀ ρ₁ : ℝ)
    {i' : Fin (ℓ + 2)} (hi' : i' ≠ Fin.last (ℓ + 1)) (j' : Fin (ℓ + 2)) :
    stretchingMarkovMatrix q ρ₀ ρ₁ (Fin.castSucc i') (Fin.castSucc j') = q j' := by
  have hne : Fin.castSucc i' ≠ Fin.castSucc (Fin.last (ℓ + 1)) := by
    intro h
    exact hi' (Fin.castSucc_inj.1 h)
  simp [stretchingMarkovMatrix, Fin.castSucc_ne_last, hne]

@[simp]
lemma stretchingMarkovMatrix_castSucc_ne_extra {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ₀ ρ₁ : ℝ)
    {i' : Fin (ℓ + 2)} (hi' : i' ≠ Fin.last (ℓ + 1)) :
    stretchingMarkovMatrix q ρ₀ ρ₁ (Fin.castSucc i') (Fin.last (ℓ + 2)) = 0 := by
  have hne : Fin.castSucc i' ≠ Fin.castSucc (Fin.last (ℓ + 1)) := by
    intro h
    exact hi' (Fin.castSucc_inj.1 h)
  simp [stretchingMarkovMatrix, Fin.castSucc_ne_last, hne]

/-- Stationary distribution of the stretching-cluster Markov chain `stretchingMarkovMatrix q ρ₀ ρ₁`.
Writing `ρ = ρ₀ + ρ₁` and `D = 1 - ρ + q_l + ρ₁ * q_l`:
- state `ℓ` has weight `q_l / D`;
- state `ℓ + 1` (the extra state) has weight `ρ₁ * q_l / D`;
- each state `i' < ℓ` has weight `q i' * (1 - ρ) / ((1 - q_l) * D)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stretchingMarkovStationary {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ)
    (ρ₀ ρ₁ : ℝ) :
    Fin (ℓ + 3) → ℝ :=
  let ql := q (Fin.last (ℓ + 1))
  let ρ := ρ₀ + ρ₁
  let D := 1 - ρ + ql + ρ₁ * ql
  Fin.lastCases (ρ₁ * ql / D) fun i' ↦
    if i' = Fin.last (ℓ + 1) then ql / D
    else q i' * (1 - ρ) / ((1 - ql) * D)

lemma stretchingMarkovStationary_def {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ₀ ρ₁ : ℝ)
    (i : Fin (ℓ + 3)) :
    stretchingMarkovStationary q ρ₀ ρ₁ i =
      Fin.lastCases
        (ρ₁ * q (Fin.last (ℓ + 1)) /
          (1 - (ρ₀ + ρ₁) + q (Fin.last (ℓ + 1)) + ρ₁ * q (Fin.last (ℓ + 1))))
        (fun i' ↦
          if i' = Fin.last (ℓ + 1) then
            q (Fin.last (ℓ + 1)) /
              (1 - (ρ₀ + ρ₁) + q (Fin.last (ℓ + 1)) + ρ₁ * q (Fin.last (ℓ + 1)))
          else
            q i' * (1 - (ρ₀ + ρ₁)) /
              ((1 - q (Fin.last (ℓ + 1))) *
                (1 - (ρ₀ + ρ₁) + q (Fin.last (ℓ + 1)) + ρ₁ * q (Fin.last (ℓ + 1))))) i := rfl

@[simp]
lemma stretchingMarkovStationary_extra {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ₀ ρ₁ : ℝ) :
    stretchingMarkovStationary q ρ₀ ρ₁ (Fin.last (ℓ + 2)) =
      ρ₁ * q (Fin.last (ℓ + 1)) /
        (1 - (ρ₀ + ρ₁) + q (Fin.last (ℓ + 1)) + ρ₁ * q (Fin.last (ℓ + 1))) := by
  simp [stretchingMarkovStationary]

@[simp]
lemma stretchingMarkovStationary_stateL {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ₀ ρ₁ : ℝ) :
    stretchingMarkovStationary q ρ₀ ρ₁ (Fin.castSucc (Fin.last (ℓ + 1))) =
      q (Fin.last (ℓ + 1)) /
        (1 - (ρ₀ + ρ₁) + q (Fin.last (ℓ + 1)) + ρ₁ * q (Fin.last (ℓ + 1))) := by
  simp [stretchingMarkovStationary]

@[simp]
lemma stretchingMarkovStationary_castSucc_ne {ℓ : ℕ} (q : Fin (ℓ + 2) → ℝ) (ρ₀ ρ₁ : ℝ)
    {i' : Fin (ℓ + 2)} (hi' : i' ≠ Fin.last (ℓ + 1)) :
    stretchingMarkovStationary q ρ₀ ρ₁ (Fin.castSucc i') =
      q i' * (1 - (ρ₀ + ρ₁)) /
        ((1 - q (Fin.last (ℓ + 1))) *
          (1 - (ρ₀ + ρ₁) + q (Fin.last (ℓ + 1)) + ρ₁ * q (Fin.last (ℓ + 1)))) := by
  simp [stretchingMarkovStationary, hi']

/-- Every entry of `stretchingMarkovMatrix q ρ₀ ρ₁` is nonnegative. -/
theorem stretchingMarkovMatrix_nonneg {ℓ : ℕ} {q : Fin (ℓ + 2) → ℝ} {ρ₀ ρ₁ : ℝ}
    (hq_nonneg : ∀ i, 0 ≤ q i) (hq_last_lt : q (Fin.last (ℓ + 1)) < 1)
    (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁) (hρ_lt : ρ₀ + ρ₁ < 1) (i j : Fin (ℓ + 3)) :
    0 ≤ stretchingMarkovMatrix q ρ₀ ρ₁ i j := by
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · by_cases hj : j = Fin.castSucc (Fin.last (ℓ + 1))
    · subst hj
      simp
    · rw [stretchingMarkovMatrix_extra_ne q ρ₀ ρ₁ hj]
  · by_cases hi' : i' = Fin.last (ℓ + 1)
    · subst hi'
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa using hρ₁
      · by_cases hj' : j' = Fin.last (ℓ + 1)
        · subst hj'
          simpa using hρ₀
        · rw [stretchingMarkovMatrix_stateL_castSucc_ne q ρ₀ ρ₁ hj']
          have h1 : 0 ≤ q j' := hq_nonneg j'
          have h2 : 0 ≤ 1 - (ρ₀ + ρ₁) := by linarith
          have h3 : 0 < 1 - q (Fin.last (ℓ + 1)) := by linarith
          positivity
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · rw [stretchingMarkovMatrix_castSucc_ne_extra q ρ₀ ρ₁ hi']
      · rw [stretchingMarkovMatrix_castSucc_ne_castSucc q ρ₀ ρ₁ hi']
        exact hq_nonneg j'

/-- Every row of `stretchingMarkovMatrix q ρ₀ ρ₁` sums to `1`. -/
theorem stretchingMarkovMatrix_row_sum {ℓ : ℕ} {q : Fin (ℓ + 2) → ℝ} {ρ₀ ρ₁ : ℝ}
    (hq_sum : ∑ i, q i = 1) (hq_last_lt : q (Fin.last (ℓ + 1)) < 1) (i : Fin (ℓ + 3)) :
    ∑ j : Fin (ℓ + 3), stretchingMarkovMatrix q ρ₀ ρ₁ i j = 1 := by
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · rw [Finset.sum_eq_single (Fin.castSucc (Fin.last (ℓ + 1)))]
    · exact stretchingMarkovMatrix_extra_stateL q ρ₀ ρ₁
    · intro j _ hj
      exact stretchingMarkovMatrix_extra_ne q ρ₀ ρ₁ hj
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Fin.sum_univ_castSucc]
    by_cases hi' : i' = Fin.last (ℓ + 1)
    · subst hi'
      rw [stretchingMarkovMatrix_stateL_extra]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last (ℓ + 1)))]
      rw [stretchingMarkovMatrix_stateL_stateL]
      have hsum :
          ∑ j' ∈ Finset.univ.erase (Fin.last (ℓ + 1)),
              stretchingMarkovMatrix q ρ₀ ρ₁
                (Fin.castSucc (Fin.last (ℓ + 1))) (Fin.castSucc j') =
            ∑ j' ∈ Finset.univ.erase (Fin.last (ℓ + 1)),
              q j' * ((1 - (ρ₀ + ρ₁)) / (1 - q (Fin.last (ℓ + 1)))) := by
        refine Finset.sum_congr rfl fun j' hj' ↦ ?_
        rw [stretchingMarkovMatrix_stateL_castSucc_ne q ρ₀ ρ₁ (Finset.ne_of_mem_erase hj'),
          mul_div_assoc]
      rw [hsum, ← Finset.sum_mul, sum_fin_erase_last, hq_sum]
      have hne : 1 - q (Fin.last (ℓ + 1)) ≠ 0 := by linarith
      field_simp [hne]
      ring
    · rw [stretchingMarkovMatrix_castSucc_ne_extra q ρ₀ ρ₁ hi', add_zero]
      have hsum :
          ∑ j' : Fin (ℓ + 2),
              stretchingMarkovMatrix q ρ₀ ρ₁ (Fin.castSucc i') (Fin.castSucc j') =
            ∑ j' : Fin (ℓ + 2), q j' :=
        Finset.sum_congr rfl fun j' _ ↦
          stretchingMarkovMatrix_castSucc_ne_castSucc q ρ₀ ρ₁ hi' j'
      rw [hsum, hq_sum]

/-- Every entry of `stretchingMarkovStationary q ρ₀ ρ₁` is nonnegative. -/
theorem stretchingMarkovStationary_nonneg {ℓ : ℕ} {q : Fin (ℓ + 2) → ℝ} {ρ₀ ρ₁ : ℝ}
    (hq_nonneg : ∀ i, 0 ≤ q i) (hq_last_pos : 0 < q (Fin.last (ℓ + 1)))
    (hq_last_lt : q (Fin.last (ℓ + 1)) < 1) (hρ₁ : 0 ≤ ρ₁) (hρ_lt : ρ₀ + ρ₁ < 1)
    (i : Fin (ℓ + 3)) :
    0 ≤ stretchingMarkovStationary q ρ₀ ρ₁ i := by
  have hD : 0 < 1 - (ρ₀ + ρ₁) + q (Fin.last (ℓ + 1)) + ρ₁ * q (Fin.last (ℓ + 1)) := by
    have hmul : 0 ≤ ρ₁ * q (Fin.last (ℓ + 1)) := mul_nonneg hρ₁ hq_last_pos.le
    linarith
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · rw [stretchingMarkovStationary_extra]
    positivity
  · by_cases hi' : i' = Fin.last (ℓ + 1)
    · subst hi'
      rw [stretchingMarkovStationary_stateL]
      positivity
    · rw [stretchingMarkovStationary_castSucc_ne q ρ₀ ρ₁ hi']
      have h1 : 0 ≤ q i' := hq_nonneg i'
      have h2 : 0 < 1 - (ρ₀ + ρ₁) := by linarith
      have h3 : 0 < 1 - q (Fin.last (ℓ + 1)) := by linarith
      positivity

/-- The stationary distribution `stretchingMarkovStationary q ρ₀ ρ₁` sums to `1`. -/
theorem stretchingMarkovStationary_sum_one {ℓ : ℕ} {q : Fin (ℓ + 2) → ℝ} {ρ₀ ρ₁ : ℝ}
    (hq_sum : ∑ i, q i = 1) (hq_last_pos : 0 < q (Fin.last (ℓ + 1)))
    (hq_last_lt : q (Fin.last (ℓ + 1)) < 1) (hρ₁ : 0 ≤ ρ₁) (hρ_lt : ρ₀ + ρ₁ < 1) :
    ∑ i : Fin (ℓ + 3), stretchingMarkovStationary q ρ₀ ρ₁ i = 1 := by
  rw [Fin.sum_univ_castSucc, stretchingMarkovStationary_extra]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last (ℓ + 1)))]
  rw [stretchingMarkovStationary_stateL]
  set D := 1 - (ρ₀ + ρ₁) + q (Fin.last (ℓ + 1)) + ρ₁ * q (Fin.last (ℓ + 1))
  have h1 : 1 - q (Fin.last (ℓ + 1)) ≠ 0 := by linarith
  have hD : D ≠ 0 := by
    have hmul : 0 ≤ ρ₁ * q (Fin.last (ℓ + 1)) := mul_nonneg hρ₁ hq_last_pos.le
    dsimp [D]
    linarith
  have hsum :
      ∑ i' ∈ Finset.univ.erase (Fin.last (ℓ + 1)),
          stretchingMarkovStationary q ρ₀ ρ₁ (Fin.castSucc i') =
        ∑ i' ∈ Finset.univ.erase (Fin.last (ℓ + 1)),
          q i' * ((1 - (ρ₀ + ρ₁)) / ((1 - q (Fin.last (ℓ + 1))) * D)) := by
    refine Finset.sum_congr rfl fun i' hi' ↦ ?_
    rw [stretchingMarkovStationary_castSucc_ne q ρ₀ ρ₁ (Finset.ne_of_mem_erase hi'), mul_div_assoc]
  rw [hsum, ← Finset.sum_mul, sum_fin_erase_last, hq_sum]
  field_simp [h1, hD]
  dsimp [D]
  ring

/-- Stationarity of `stretchingMarkovStationary q ρ₀ ρ₁`: `π ᵥ* Q = π`. -/
theorem stretchingMarkovStationary_invariant {ℓ : ℕ} {q : Fin (ℓ + 2) → ℝ} {ρ₀ ρ₁ : ℝ}
    (hq_sum : ∑ i, q i = 1) (hq_last_pos : 0 < q (Fin.last (ℓ + 1)))
    (hq_last_lt : q (Fin.last (ℓ + 1)) < 1) (hρ₁ : 0 ≤ ρ₁) (hρ_lt : ρ₀ + ρ₁ < 1) :
    stretchingMarkovStationary q ρ₀ ρ₁ ᵥ* stretchingMarkovMatrix q ρ₀ ρ₁ =
      stretchingMarkovStationary q ρ₀ ρ₁ := by
  set D := 1 - (ρ₀ + ρ₁) + q (Fin.last (ℓ + 1)) + ρ₁ * q (Fin.last (ℓ + 1))
  have h1 : 1 - q (Fin.last (ℓ + 1)) ≠ 0 := by linarith
  have hD : D ≠ 0 := by
    have hmul : 0 ≤ ρ₁ * q (Fin.last (ℓ + 1)) := mul_nonneg hρ₁ hq_last_pos.le
    dsimp [D]
    linarith
  ext j
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last (ℓ + 1)))]
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · rw [stretchingMarkovMatrix_extra_ne q ρ₀ ρ₁ (Fin.castSucc_ne_last _).symm, mul_zero, add_zero]
    rw [stretchingMarkovStationary_stateL, stretchingMarkovMatrix_stateL_extra]
    have hzero :
        ∑ i' ∈ Finset.univ.erase (Fin.last (ℓ + 1)),
            stretchingMarkovStationary q ρ₀ ρ₁ (Fin.castSucc i') *
              stretchingMarkovMatrix q ρ₀ ρ₁ (Fin.castSucc i') (Fin.last (ℓ + 2)) = 0 := by
      refine Finset.sum_eq_zero fun i' hi' ↦ ?_
      rw [stretchingMarkovMatrix_castSucc_ne_extra q ρ₀ ρ₁ (Finset.ne_of_mem_erase hi'), mul_zero]
    rw [hzero, add_zero, stretchingMarkovStationary_extra]
    ring
  · have hrest :
        ∑ i' ∈ Finset.univ.erase (Fin.last (ℓ + 1)),
            stretchingMarkovStationary q ρ₀ ρ₁ (Fin.castSucc i') *
              stretchingMarkovMatrix q ρ₀ ρ₁ (Fin.castSucc i') (Fin.castSucc j') =
          (1 - (ρ₀ + ρ₁)) / D * q j' := by
      have hcongr :
          ∑ i' ∈ Finset.univ.erase (Fin.last (ℓ + 1)),
              stretchingMarkovStationary q ρ₀ ρ₁ (Fin.castSucc i') *
                stretchingMarkovMatrix q ρ₀ ρ₁ (Fin.castSucc i') (Fin.castSucc j') =
            ∑ i' ∈ Finset.univ.erase (Fin.last (ℓ + 1)),
              q i' * (((1 - (ρ₀ + ρ₁)) / ((1 - q (Fin.last (ℓ + 1))) * D)) * q j') := by
        refine Finset.sum_congr rfl fun i' hi' ↦ ?_
        have hne := Finset.ne_of_mem_erase hi'
        rw [stretchingMarkovStationary_castSucc_ne q ρ₀ ρ₁ hne,
          stretchingMarkovMatrix_castSucc_ne_castSucc q ρ₀ ρ₁ hne]
        ring
      rw [hcongr, ← Finset.sum_mul, sum_fin_erase_last, hq_sum]
      field_simp [h1, hD]
    rw [hrest, stretchingMarkovStationary_stateL, stretchingMarkovStationary_extra]
    by_cases hj' : j' = Fin.last (ℓ + 1)
    · subst hj'
      rw [stretchingMarkovMatrix_stateL_stateL, stretchingMarkovMatrix_extra_stateL,
        stretchingMarkovStationary_stateL]
      field_simp [hD]
      ring
    · have hne : Fin.castSucc j' ≠ Fin.castSucc (Fin.last (ℓ + 1)) := by
        intro h
        exact hj' (Fin.castSucc_inj.1 h)
      rw [stretchingMarkovMatrix_stateL_castSucc_ne q ρ₀ ρ₁ hj',
        stretchingMarkovMatrix_extra_ne q ρ₀ ρ₁ hne, mul_zero, add_zero,
        stretchingMarkovStationary_castSucc_ne q ρ₀ ρ₁ hj']
      field_simp [h1, hD]
      ring

/-- Kac's formula for the stationary probability of state `ℓ` in the stretching-cluster chain:
`(ρ₀ + 2 * ρ₁ + (1 - (ρ₀ + ρ₁)) * (1 + 1 / q_l))⁻¹ = q_l / (1 - (ρ₀ + ρ₁) + q_l + ρ₁ * q_l)`. -/
theorem stretchingMarkov_kac_formula {q_l ρ₀ ρ₁ : ℝ} (hq_pos : 0 < q_l) (hρ₁ : 0 ≤ ρ₁)
    (hρ_lt : ρ₀ + ρ₁ < 1) :
    (ρ₀ + 2 * ρ₁ + (1 - (ρ₀ + ρ₁)) * (1 + 1 / q_l))⁻¹ =
      q_l / (1 - (ρ₀ + ρ₁) + q_l + ρ₁ * q_l) := by
  have hq_ne : q_l ≠ 0 := hq_pos.ne'
  have hD : 1 - (ρ₀ + ρ₁) + q_l + ρ₁ * q_l ≠ 0 := by
    have hmul : 0 ≤ ρ₁ * q_l := mul_nonneg hρ₁ hq_pos.le
    linarith
  have hmul :
      (ρ₀ + 2 * ρ₁ + (1 - (ρ₀ + ρ₁)) * (1 + 1 / q_l)) *
        (q_l / (1 - (ρ₀ + ρ₁) + q_l + ρ₁ * q_l)) = 1 := by
    field_simp [hq_ne, hD]
    ring
  exact inv_eq_of_mul_eq_one_right hmul

/-- Cluster parameters for the `q = 2` stretching-cluster chain: the geometric termination
probability `s = (1 - ρ) * (1 - q_l)` satisfies `s = 1 - (ρ + (1 - ρ) * q_l)`, mean
`μ₁ = (1 - s) / s`, and `1 / (1 + 2 * μ₁) = s / (2 - s)`. -/
theorem stretchingMarkov_cluster_params {q_l ρ : ℝ} (hq_lt : q_l < 1) (hρ_lt : ρ < 1) :
    let s := (1 - ρ) * (1 - q_l)
    let μ₁ := (1 - s) / s
    s = 1 - (ρ + (1 - ρ) * q_l) ∧
      1 / (1 + 2 * μ₁) = s / (2 - s) := by
  intro s μ₁
  have hs_pos : 0 < s := mul_pos (by linarith) (by linarith)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  constructor
  · dsimp [s]
    ring
  · dsimp [μ₁]
    field_simp [hs_ne]
    ring

/-- The roots `z₀ = (1 + √(1 + 4d)) / 2` and `z₁ = (1 - √(1 + 4d)) / 2` of the `q = 2`
characteristic polynomial `z² - z - d` satisfy `z₀² - z₀ - d = 0`, `z₁² - z₁ - d = 0`,
`z₀ + z₁ = 1`, `z₀ * z₁ = -d`, and `z₀ - z₁ = √(1 + 4d)` for `0 ≤ 1 + 4d`. -/
theorem quadratic_roots_spec {d : ℝ} (hd : 0 ≤ 1 + 4 * d) :
    let z₀ := (1 + Real.sqrt (1 + 4 * d)) / 2
    let z₁ := (1 - Real.sqrt (1 + 4 * d)) / 2
    z₀ ^ 2 - z₀ - d = 0 ∧
      z₁ ^ 2 - z₁ - d = 0 ∧
      z₀ + z₁ = 1 ∧
      z₀ * z₁ = -d ∧
      z₀ - z₁ = Real.sqrt (1 + 4 * d) := by
  intro z₀ z₁
  have hsq : Real.sqrt (1 + 4 * d) ^ 2 = 1 + 4 * d := Real.sq_sqrt hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [z₀]
    nlinarith [hsq]
  · dsimp [z₁]
    nlinarith [hsq]
  · dsimp [z₀, z₁]
    ring
  · dsimp [z₀, z₁]
    nlinarith [hsq]
  · dsimp [z₀, z₁]
    ring

/-- Exact solution of the `2 × 2` Vandermonde system `C₀ + C₁ = 1`, `C₀ * z₀ + C₁ * z₁ = x₁`
for distinct roots `z₀ ≠ z₁`: `C₀ = (x₁ - z₁) / (z₀ - z₁)` and `C₁ = (x₁ - z₀) / (z₁ - z₀)`. -/
theorem vandermonde_two_sol {z₀ z₁ x₁ : ℝ} (hneq : z₀ ≠ z₁) :
    let C₀ := (x₁ - z₁) / (z₀ - z₁)
    let C₁ := (x₁ - z₀) / (z₁ - z₀)
    C₀ + C₁ = 1 ∧ C₀ * z₀ + C₁ * z₁ = x₁ := by
  intro C₀ C₁
  have h1 : z₀ - z₁ ≠ 0 := sub_ne_zero.2 hneq
  have h2 : z₁ - z₀ ≠ 0 := sub_ne_zero.2 hneq.symm
  constructor <;> dsimp [C₀, C₁] <;> field_simp [h1, h2] <;> ring

/-- Source erratum witness for Example (c): the literal displayed formula
`C₀' = (x₁ - z₀) / (z₁ - z₀)`, `C₁' = (x₁ - z₀) / (z₀ - z₁)` sums to `0 ≠ 1` and therefore
cannot solve `C₀' + C₁' = 1`. -/
theorem vandermonde_two_paper_formula_sum_zero {z₀ z₁ x₁ : ℝ} (hneq : z₀ ≠ z₁) :
    let C₀' := (x₁ - z₀) / (z₁ - z₀)
    let C₁' := (x₁ - z₀) / (z₀ - z₁)
    C₀' + C₁' = 0 ∧ C₀' + C₁' ≠ 1 := by
  intro C₀' C₁'
  have h1 : z₀ - z₁ ≠ 0 := sub_ne_zero.2 hneq
  have h2 : z₁ - z₀ ≠ 0 := sub_ne_zero.2 hneq.symm
  have hsum : C₀' + C₁' = 0 := by
    dsimp [C₀', C₁']
    field_simp [h1, h2]
    ring
  exact ⟨hsum, by rw [hsum]; norm_num⟩

/-! ### Example (d): Generalized Smith model -/

/-- The residual cluster moment generating function written in Example (d) for the generalized
Smith model with symbol `b`:
`((b - 1) / b) + (exp (λ * (b + 1)) - 1) / (exp λ - 1) * (1 / (b * (b + 1)))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def smithPaperMGF (b : ℕ) (lam : ℝ) : ℝ :=
  ((b - 1 : ℝ) / (b : ℝ)) +
    (Real.exp (lam * (b + 1 : ℝ)) - 1) / (Real.exp lam - 1) * (1 / ((b : ℝ) * (b + 1 : ℝ)))

lemma smithPaperMGF_def (b : ℕ) (lam : ℝ) :
    smithPaperMGF b lam =
      ((b - 1 : ℝ) / (b : ℝ)) +
        (Real.exp (lam * (b + 1 : ℝ)) - 1) / (Real.exp lam - 1) *
          (1 / ((b : ℝ) * (b + 1 : ℝ))) := rfl

/-- Mean block length in the generalized Smith model: a block of `b`'s has length `1` with
probability `(b - 1) / b` and length `b + 1` with probability `1 / b`, so the mean block length
is `2` for every `b ≥ 1`. -/
theorem smith_block_mean {b : ℕ} (hb : 1 ≤ b) :
    ((b - 1 : ℝ) / (b : ℝ)) * 1 + (1 / (b : ℝ)) * (b + 1 : ℝ) = 2 := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hb)
  field_simp [hb_ne]
  ring

/-- Finite geometric-sum representation of `smithPaperMGF b lam` for `lam ≠ 0` and `b ≥ 1`:
`smithPaperMGF b lam = (b - 1) / b + (1 / (b * (b + 1))) * ∑ k ∈ range (b + 1), exp (lam * k)`. -/
theorem smithPaperMGF_eq_sum {b : ℕ} {lam : ℝ} (hlam : lam ≠ 0) :
    smithPaperMGF b lam =
      ((b - 1 : ℝ) / (b : ℝ)) +
        (1 / ((b : ℝ) * (b + 1 : ℝ))) * ∑ k ∈ Finset.range (b + 1), Real.exp (lam * (k : ℝ)) := by
  rw [smithPaperMGF_def]
  have hsum :
      ∑ k ∈ Finset.range (b + 1), Real.exp (lam * (k : ℝ)) =
        (Real.exp (lam * (b + 1 : ℝ)) - 1) / (Real.exp lam - 1) := by
    have hpow :
        ∑ k ∈ Finset.range (b + 1), Real.exp (lam * (k : ℝ)) =
          ∑ k ∈ Finset.range (b + 1), (Real.exp lam) ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Real.exp_nat_mul, mul_comm]
    rw [hpow, geom_sum_eq (by simpa using hlam)]
    rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  rw [hsum, mul_comm]

private lemma sum_range_cast_real (b : ℕ) :
    ∑ k ∈ Finset.range (b + 1), (k : ℝ) = (b : ℝ) * (b + 1 : ℝ) / 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Mean associated with the residual distribution in `smithPaperMGF`:
`((b - 1) / b) * 0 + (1 / (b * (b + 1))) * ∑ k ∈ range (b + 1), k = 1 / 2` for `b ≥ 1`. -/
theorem smith_paper_residual_mean {b : ℕ} (hb : 1 ≤ b) :
    ((b - 1 : ℝ) / (b : ℝ)) * 0 +
      (1 / ((b : ℝ) * (b + 1 : ℝ))) * ∑ k ∈ Finset.range (b + 1), (k : ℝ) = 1 / 2 := by
  rw [sum_range_cast_real]
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hb)
  have hb1_ne : (b + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hb_ne, hb1_ne]
  ring

/-- Exact formula for `κ₁ = (smithPaperMGF b lam0 - 1) / lam0` in the generalized Smith model. -/
theorem smith_kappaOne_eq {b : ℕ} {lam0 : ℝ} (hb : 1 ≤ b) (hlam0 : lam0 ≠ 0) :
    (smithPaperMGF b lam0 - 1) / lam0 =
      (1 / ((b : ℝ) * lam0)) *
        ((1 / (b + 1 : ℝ)) *
          ((Real.exp (lam0 * (b + 1 : ℝ)) - 1) / (Real.exp lam0 - 1)) - 1) := by
  rw [smithPaperMGF_def]
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hb)
  have hb1_ne : (b + 1 : ℝ) ≠ 0 := by positivity
  have hexp_ne : Real.exp lam0 - 1 ≠ 0 := sub_ne_zero.2 (by simpa using hlam0)
  field_simp [hb_ne, hb1_ne, hlam0, hexp_ne]
  ring

/-- Source erratum witness for Example (d): under stationary size-biased sampling of a block of
`b`'s (mean length `2`), the block containing time `0` has length `1` with probability
`(b - 1) / (2 * b)` and length `b + 1` with probability `(b + 1) / (2 * b)`. These weights sum
to `1`, the resulting stationary mean residual cluster size is `(b + 1) / 4`, and for all `b ≥ 2`
it satisfies `(b + 1) / 4 > 1 / 2`. -/
theorem smith_stationary_sizeBiased_residual_mean {b : ℕ} (hb : 2 ≤ b) :
    let w₁ : ℝ := (b - 1 : ℝ) / (2 * (b : ℝ))
    let w₂ : ℝ := (b + 1 : ℝ) / (2 * (b : ℝ))
    let μ_stat : ℝ :=
      w₁ * 0 + w₂ * ((1 / (b + 1 : ℝ)) * ∑ k ∈ Finset.range (b + 1), (k : ℝ))
    w₁ + w₂ = 1 ∧ μ_stat = (b + 1 : ℝ) / 4 ∧ (1 / 2 : ℝ) < μ_stat := by
  intro w₁ w₂ μ_stat
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hb1_ne : (b + 1 : ℝ) ≠ 0 := by positivity
  have hsum_w : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    field_simp [hb_ne]
    ring
  have hμ : μ_stat = (b + 1 : ℝ) / 4 := by
    dsimp [μ_stat, w₁, w₂]
    rw [sum_range_cast_real]
    field_simp [hb_ne, hb1_ne]
    ring
  have hgt : (1 / 2 : ℝ) < (b + 1 : ℝ) / 4 := by
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  exact ⟨hsum_w, hμ, hμ ▸ hgt⟩

end

end Papers.arxiv_2512_10085
