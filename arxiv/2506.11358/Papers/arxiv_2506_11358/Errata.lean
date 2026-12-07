module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Cardinalities in
   proofreading", arXiv:2506.11358, https://arxiv.org/abs/2506.11358. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Papers.arxiv_2506_11358.MainTheorem

/-!
# Source Statement Discrepancy Counterexample and Intended-Domain Non-Vacuity

Documents the missing factor of `2` in Theorem 2.3 (quoting Corollary A.1.7 of Alon and Spencer)
in Martin Klazar, "Cardinalities in proofreading" (`arXiv:2506.11358`), provides a compiling
counterexample on a genuine probability space, and verifies joint satisfiability of Theorem 1.5
with a strictly positive lower bound.

## Main declarations

- `Papers.arxiv_2506_11358.thm_corInPM_counterexample`: counterexample showing that the literal
  inequality $\mathrm{Pr}(|X_0| > a) < \exp(-2a^2 / m)$ in Theorem 2.3 fails for
  $m = 1$, $p = 1/2$, and $a = 1/10$ (repaired by `alonSpencer_cor_A_1_7` with factor `2`).
- `Papers.arxiv_2506_11358.polya_proofreading_nontrivial_witness`: concrete intended-domain
  witness for Theorem 1.5 (`polya_proofreading_bound`) achieving a strictly positive lower bound.

## Source correspondence

- Theorem 2.3 (`proofread2.tex:547-553`): `thm_corInPM_counterexample`.
- Theorem 1.5 (`proofread2.tex:279-305`): `polya_proofreading_nontrivial_witness`.
-/

public section

namespace Papers.arxiv_2506_11358

open MeasureTheory ProbabilityTheory Real

/-- **Counterexample to literal Theorem 2.3**: for $m = 1$, $p = 1/2$, and
$a = 1/10 > 0$, a single centered fair Bernoulli variable $X_1 \in \{1/2, -1/2\}$ on the uniform
probability space `Fin 2` satisfies all hypotheses of Theorem 2.3 while
$\mathrm{Pr}(|X_0| > 1/10) = 1 > \exp(-2(1/10)^2 / 1)$. -/
theorem thm_corInPM_counterexample :
    ∃ (X : Fin 1 → Fin 2 → ℝ),
      iIndepFun X (uniformFinMeasure 2) ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i ω, X i ω = 1 - (1 / 2 : ℝ) ∨ X i ω = -(1 / 2 : ℝ)) ∧
      (∀ i, (uniformFinMeasure 2).real {ω | X i ω = 1 - (1 / 2 : ℝ)} = 1 / 2) ∧
      ¬ ((uniformFinMeasure 2).real {ω | (1 / 10 : ℝ) < |∑ i : Fin 1, X i ω|} <
        Real.exp (-2 * (1 / 10 : ℝ) ^ 2 / (1 : ℝ))) := by
  refine ⟨fun _ j ↦ if j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ),
    iIndepFun.of_subsingleton, fun _ ↦ Measurable.of_discrete, ?_, ?_, ?_⟩
  · intro _ j
    fin_cases j <;> simp
    norm_num
  · intro _
    have hset : {j : Fin 2 | (if j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) = 1 - (1 / 2 : ℝ)} =
        ({0} : Finset (Fin 2)) := by
      ext j
      fin_cases j <;> simp <;> norm_num
    rw [hset, uniformFinMeasure_real_finset]
    norm_num
  · have huniv : {j : Fin 2 | (1 / 10 : ℝ) <
        |∑ i : Fin 1, (if j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))|} = Set.univ := by
      ext j
      fin_cases j <;> simp
      · norm_num
      · norm_num [abs_of_neg]
    rw [huniv, probReal_univ, not_lt]
    exact le_of_lt (Real.exp_lt_one_iff.mpr (by norm_num))

/-- **Intended-domain non-vacuity witness for Theorem 1.5 (`polya_proofreading_bound`)**: for
$p = 1$, $q = 1$, $n = 64$, the all-ones text $\overline{t} = (1, \dots, 1)$ with $m = 64$ errors,
and $a = 64$, the hypotheses of `polya_proofreading_bound` hold and the lower bound
$1 - 6\exp(-2c(1, 1)^2 \cdot 64^2 / 64) = 1 - 6\exp(-2)$ is strictly positive. -/
theorem polya_proofreading_nontrivial_witness :
    let p : ℚ := 1
    let q : ℚ := 1
    let n : ℕ := 64
    let t : Fin n → Fin 2 := fun _ ↦ 1
    0 < p ∧ p ≤ 1 ∧ 0 < q ∧ q ≤ 1 ∧ 1 ≤ hammingWeight t ∧
      (0 : ℝ) ≤ (hammingWeight t : ℝ) ∧
      0 < 1 - 6 * Real.exp (-2 * polyaConst p q ^ 2 * (hammingWeight t : ℝ) ^ 2 /
        (hammingWeight t : ℝ)) := by
  intro p q n t
  have hw : hammingWeight t = 64 := by
    simp [hammingWeight_def, t, n]
  refine ⟨by norm_num [p], by norm_num [p], by norm_num [q], by norm_num [q],
    by omega, by positivity, ?_⟩
  rw [hw, polyaConst_one_one]
  have hexp_eq : -2 * ((1 / 8 : ℝ)) ^ 2 * ((64 : ℕ) : ℝ) ^ 2 / ((64 : ℕ) : ℝ) = -2 := by norm_num
  rw [hexp_eq, Real.exp_neg]
  have hexp2 : (6 : ℝ) < Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) zero_le_two 5
    have hval : (∑ i ∈ Finset.range 5, (2 : ℝ) ^ i / i.factorial) = 7 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hinv : (Real.exp 2)⁻¹ < 1 / 6 := by
    rw [inv_lt_comm₀ (by positivity) (by positivity)]
    linarith
  linarith

end Papers.arxiv_2506_11358
