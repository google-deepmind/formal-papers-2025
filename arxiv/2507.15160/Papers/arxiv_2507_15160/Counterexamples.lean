module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "A Resolvent Approach
   to Generalized Lambert Series and $q$-Series Identities", arXiv:2507.15160 (v2),
   https://arxiv.org/abs/2507.15160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15160.PartialTheta

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic

/-!
# Statement Discrepancies (`arXiv:2507.15160v2`)

This module provides explicit complex counterexamples witnessing the seven statement
discrepancies in Ronald Orozco López, *"A Resolvent Approach to Generalized Lambert Series and
$q$-Series Identities"* (`arXiv:2507.15160v2`), under standard Lean axioms.

## Main declarations

* `discrepancy_prop5_resolvent`: counterexample at $q = 1/2, x = 1, y = 1/4, f(u) = 1$ showing
  that the operator resolvent identity $\Theta(y\mathbf{D}_q) = (\mathbf{I} -
  (y/x)\mathbf{M}_q)^{-1}$
  in Proposition 5 fails because $X^{-1}$ and $\mathbf{M}_q$ do not commute.
* `discrepancy_example1_qdiff_monomial`, `discrepancy_example1_qdiff_affine`: counterexamples
  showing that the explicit monomial and affine monomial solutions in Example 1 do not satisfy
  the stated first-order $q$-difference equation $f(x) - (y/x) f(qx) = g(x)$.
* `discrepancy_example2_qdiff_analytic`: counterexample at $q = 1/2, x = 1, y = 1/4$ for the
  entire analytic function $g(u) = 1$ showing that $\Theta(y\mathbf{D}_q)\{g\}(x)$ does not
  solve $f(x) - (y/x) f(qx) = g(x)$ in Example 2.
* `discrepancy_q_pow_exponent`: counterexample at $q = 1/2, \alpha = 2, \beta = -3$ showing that
  the $(1, q^{-\beta}, q^{\alpha}, q^{\alpha})$ specialization in Section 4 Remark 1 requires
  denominator $1 - q^{\alpha n - \beta}$ rather than $1 - q^{\alpha n + \beta}$.
* `discrepancy_mehler_q_spec_numerator`: counterexample at $q = 1/2, \alpha = 1, \beta = -1,
  \gamma = -1$ showing that the Mehler $(q^{\alpha}, q^{\alpha})$ specialization in Section 5
  Remark 2 requires numerator $q^{\alpha n}$ rather than $q^{2\alpha n}$.
* `discrepancy_mehler_rogers_y_pow_typo`: counterexample at $y = 1/3, q = 1/2, \alpha = 1,
  \beta = -1, \gamma = -1$ showing that writing $y^{-\beta}$ instead of $q^{-\beta}$ in the
  Section 5 Remark 2 Mehler specialization and Section 6 Rogers specialization is unequal to
  the stated $q$-series expansions.

## Source correspondence

* `discrepancy_prop5_resolvent`: Section 3.2 Proposition 5 (`main.tex:358–368, 376`).
* `discrepancy_example1_qdiff_monomial`, `discrepancy_example1_qdiff_affine`: Section 3.3
  Example 1 (`main.tex:384–400`).
* `discrepancy_example2_qdiff_analytic`: Section 3.3 Example 2 (`main.tex:403–417`).
* `discrepancy_q_pow_exponent`: Section 4 Remark 1 (`main.tex:457`).
* `discrepancy_mehler_q_spec_numerator`: Section 5 Remark 2 (`main.tex:520–532`).
* `discrepancy_mehler_rogers_y_pow_typo`: Section 5 Remark 2 (`main.tex:520–532`) and Section 6
  (`main.tex:602`).

## Formalization Notes

All seven discrepancies formalized here are documented under `## Formalization Notes` in
`Papers/arxiv_2507_15160/README.md` and arise from non-commutativity of multiplication by
$x^{-1}$ with the $q$-dilation operator $\mathbf{M}_q$, sign/exponent typos in $q$-series
specializations, or misprinted parameter letters ($y^{-\beta}$ for $q^{-\beta}$).
-/

public section

namespace Papers.arxiv_2507_15160

/-! ### Statement discrepancy counterexamples -/

/-- Counterexample at $q = 1/2, x = 1, y = 1/4$ and $f(u) = 1$ showing that the operator
resolvent identity $\Theta(y\mathbf{D}_q) = (\mathbf{I} - (y/x)\mathbf{M}_q)^{-1}$ in
Proposition 5 fails because $X^{-1}$ and $\mathbf{M}_q$ do not commute. -/
theorem discrepancy_prop5_resolvent :
    (let q : ℂ := 1 / 2
    let x : ℂ := 1
    let y : ℂ := 1 / 4
    let f : ℂ → ℂ := fun _ ↦ 1
    q ≠ 0 ∧ x ≠ 0 ∧ ‖y‖ < ‖x‖ ∧ ‖q‖ < 1 ∧
      (partialTheta y q f x - (y / x) * partialTheta y q f (q * x) ≠ f x) ∧
      ((fun g u ↦ (y / u) * qDilation q g u)^[2] f x ≠
        (y / x) ^ 2 * (qDilation q)^[2] f x)) := by
  intro q x y f
  have hq0 : q ≠ 0 := by norm_num [q]
  have hx0 : x ≠ 0 := by norm_num [x]
  have hyx : ‖y‖ < ‖x‖ := by norm_num [x, y]
  have hq1 : ‖q‖ < 1 := by norm_num [q]
  refine ⟨hq0, hx0, hyx, hq1, ?_, ?_⟩
  · have hf0 : f = fun t : ℂ ↦ t ^ 0 := by
      ext t
      simp [f]
    have hnorm1 : ‖q ^ 0 * y‖ < ‖x‖ := by norm_num [x, y]
    have hnorm2 : ‖q ^ 0 * y‖ < ‖q * x‖ := by norm_num [q, x, y]
    rw [hf0, partialTheta_monomial y q 0 hq0 hnorm1, partialTheta_monomial y q 0 hq0 hnorm2]
    norm_num [q, x, y]
  · have hqD : ∀ (g : ℂ → ℂ) (u : ℂ), qDilation q g u = g (q * u) := fun g u ↦ by
      simpa only [Function.iterate_one, pow_one] using iterate_qDilation q g 1 u
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hqD, f]
    norm_num [q, x, y]

/-- Counterexample at $n = 0, q = 1/2, x = 1, y = 1/4$ showing that
$f(x) = \Theta(y\mathbf{D}_q)\{x^n\} = x^{n+1}/(x - q^n y)$ does not satisfy the $q$-difference
equation $f(x) - (y/x) f(qx) = x^n$ of Example 1. -/
theorem discrepancy_example1_qdiff_monomial :
    (let n : ℕ := 0
    let q : ℂ := 1 / 2
    let x : ℂ := 1
    let y : ℂ := 1 / 4
    let f : ℂ → ℂ := fun u ↦ u ^ (n + 1) / (u - q ^ n * y)
    q ≠ 0 ∧ x ≠ 0 ∧ ‖q ^ n * y‖ < ‖q * x‖ ∧ ‖q ^ n * y‖ < ‖x‖ ∧
      f x = partialTheta y q (fun t ↦ t ^ n) x ∧
      f (q * x) = partialTheta y q (fun t ↦ t ^ n) (q * x) ∧
      f x - (y / x) * f (q * x) ≠ x ^ n) := by
  intro n q x y f
  have hq0 : q ≠ 0 := by norm_num [q]
  have hnorm_qx : ‖q ^ n * y‖ < ‖q * x‖ := by norm_num [n, q, x, y]
  have hnorm_x : ‖q ^ n * y‖ < ‖x‖ := by norm_num [n, q, x, y]
  refine ⟨hq0, by norm_num [x], hnorm_qx, hnorm_x,
    (partialTheta_monomial y q n hq0 hnorm_x).symm,
    (partialTheta_monomial y q n hq0 hnorm_qx).symm, ?_⟩
  norm_num [f, n, q, x, y]

/-- Counterexample at $\alpha = 1, \beta = 0, n = 1, q = 1/2, x = 1, y = 1/4$ showing that
$f(x) = x^{\alpha n + \beta + 1}/(x - q^{\alpha n + \beta} y)$ does not satisfy the $q$-difference
equation $f(x) - (y/x) f(qx) = x^{\alpha n + \beta}$ of Example 1. -/
theorem discrepancy_example1_qdiff_affine :
    (let α : ℕ := 1
    let β : ℕ := 0
    let n : ℕ := 1
    let q : ℂ := 1 / 2
    let x : ℂ := 1
    let y : ℂ := 1 / 4
    let f : ℂ → ℂ := fun u ↦ u ^ (α * n + β + 1) / (u - q ^ (α * n + β) * y)
    q ≠ 0 ∧ x ≠ 0 ∧ ‖q ^ (α * n + β) * y‖ < ‖q * x‖ ∧ ‖q ^ (α * n + β) * y‖ < ‖x‖ ∧
      f x = partialTheta y q (fun t ↦ t ^ (α * n + β)) x ∧
      f (q * x) = partialTheta y q (fun t ↦ t ^ (α * n + β)) (q * x) ∧
      f x - (y / x) * f (q * x) ≠ x ^ (α * n + β)) := by
  intro α β n q x y f
  have hq0 : q ≠ 0 := by norm_num [q]
  have hnorm_qx : ‖q ^ (α * n + β) * y‖ < ‖q * x‖ := by norm_num [α, β, n, q, x, y]
  have hnorm_x : ‖q ^ (α * n + β) * y‖ < ‖x‖ := by norm_num [α, β, n, q, x, y]
  refine ⟨hq0, by norm_num [x], hnorm_qx, hnorm_x,
    (partialTheta_monomial_affine y q α β n hq0 hnorm_x).symm,
    (partialTheta_monomial_affine y q α β n hq0 hnorm_qx).symm, ?_⟩
  norm_num [f, α, β, n, q, x, y]

/-- Counterexample at $q = 1/2, x = 1, y = 1/4$ with entire power series $g(u) = 1$ showing that
$\Theta(y\mathbf{D}_q)\{g\}(x)$ does not satisfy $f(x) - (y/x) f(qx) = g(x)$ in Example 2. -/
theorem discrepancy_example2_qdiff_analytic :
    (let a : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0
    let g : ℂ → ℂ := fun _ ↦ 1
    let q : ℂ := 1 / 2
    let x : ℂ := 1
    let y : ℂ := 1 / 4
    (∀ u, HasSum (fun n ↦ a n * u ^ n) (g u)) ∧ q ≠ 0 ∧ x ≠ 0 ∧
      ‖y‖ < ‖x‖ ∧ ‖y‖ < ‖q * x‖ ∧ ‖q‖ < 1 ∧
      partialTheta y q g x - (y / x) * partialTheta y q g (q * x) ≠ g x) := by
  intro a g q x y
  have hsum : ∀ u, HasSum (fun n ↦ a n * u ^ n) (g u) := fun u ↦ by
    have h0 : a 0 * u ^ 0 = g u := by simp [a, g]
    rw [← h0]
    exact hasSum_single 0 fun n hn ↦ by simp [a, hn]
  have hq0 : q ≠ 0 := by norm_num [q]
  have hyx : ‖y‖ < ‖x‖ := by norm_num [x, y]
  have hyqx : ‖y‖ < ‖q * x‖ := by norm_num [q, x, y]
  refine ⟨hsum, hq0, by norm_num [x], hyx, hyqx, by norm_num [q], ?_⟩
  have hg0 : g = fun t : ℂ ↦ t ^ 0 := by
    ext t
    simp [g]
  have hnorm1 : ‖q ^ 0 * y‖ < ‖x‖ := by simpa using hyx
  have hnorm2 : ‖q ^ 0 * y‖ < ‖q * x‖ := by simpa using hyqx
  rw [hg0, partialTheta_monomial y q 0 hq0 hnorm1, partialTheta_monomial y q 0 hq0 hnorm2]
  norm_num [q, x, y]

/-- Counterexample at $q = 1/2, \alpha = 2, \beta = -3$ showing that the
$(1, q^{-\beta}, q^{\alpha}, q^{\alpha})$ specialization requires denominator
$1 - q^{\alpha n - \beta}$ rather than $1 - q^{\alpha n + \beta}$, with every denominator
on both sides strictly nonzero. -/
theorem discrepancy_q_pow_exponent :
    (let q : ℂ := 1 / 2
    let α : ℤ := 2
    let β : ℤ := -3
    q ≠ 0 ∧ (1 : ℂ) ≠ q ^ (-β) ∧ ‖q ^ (-β)‖ < ‖(1 : ℂ)‖ ∧ ‖q ^ α‖ < 1 ∧
      (∀ n : ℕ, 1 - q ^ (α * n - β) ≠ 0) ∧ (∀ n : ℕ, 1 - q ^ (α * n + β) ≠ 0) ∧
      genLambertSeries (fun _ ↦ 1) 1 (q ^ (-β)) (q ^ α) (q ^ α) ≠
        ∑' n : ℕ, q ^ (α * n) / (1 - q ^ (α * n + β))) := by
  intro q α β
  have hq0 : q ≠ 0 := by norm_num [q]
  have hden_sub : ∀ n : ℕ, 1 - q ^ (α * n - β) ≠ 0 := fun n ↦ by
    have hnorm : ‖q ^ (α * n - β)‖ < 1 := by
      rw [show α * (n : ℤ) - β = ((2 * n + 3 : ℕ) : ℤ) by simp [α, β], zpow_natCast,
        norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (by norm_num [q]) (by omega)
    intro h
    have h1 : q ^ (α * n - β) = 1 := by linear_combination -h
    rw [h1, norm_one] at hnorm
    exact lt_irrefl _ hnorm
  have hden_add : ∀ n : ℕ, 1 - q ^ (α * n + β) ≠ 0 := fun n ↦ by
    rcases n with _ | _ | m
    · norm_num [q, α, β]
    · norm_num [q, α, β]
    · have hnorm : ‖q ^ (α * (m + 2 : ℕ) + β)‖ < 1 := by
        rw [show α * ((m + 2 : ℕ) : ℤ) + β = ((2 * m + 1 : ℕ) : ℤ) by
          simp [α, β]; ring, zpow_natCast, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) (by norm_num [q]) (by omega)
      intro h
      have h1 : q ^ (α * (m + 2 : ℕ) + β) = 1 := by linear_combination -h
      rw [h1, norm_one] at hnorm
      exact lt_irrefl _ hnorm
  refine ⟨hq0, by norm_num [q, β], by norm_num [q, β], by norm_num [q, α], hden_sub, hden_add, ?_⟩
  have hspec := genLambertSeries_spec_q_pow (fun _ ↦ (1 : ℂ)) 1 hq0 α β
  simp only [one_mul] at hspec
  rw [hspec]
  let lhsTerm : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) ^ n / (1 - (1 / 2 : ℝ) ^ (2 * n + 3))
  have hlhs_den : ∀ n : ℕ, (1 / 2 : ℝ) ^ (2 * n + 3) ≤ 1 / 2 := fun n ↦
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hlhs0 : ∀ n : ℕ, 0 ≤ lhsTerm n := fun n ↦
    div_nonneg (by positivity) (by linarith [hlhs_den n])
  have hlhs_le : ∀ n : ℕ, lhsTerm n ≤ 2 * (1 / 4 : ℝ) ^ n := fun n ↦ by
    rw [div_le_iff₀ (by linarith [hlhs_den n])]
    nlinarith [hlhs_den n, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n]
  have hlhs_sum : Summable lhsTerm := Summable.of_nonneg_of_le hlhs0 hlhs_le
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)
  have hlhs_gt : (8 / 7 : ℝ) ≤ ∑' n : ℕ, lhsTerm n := by
    rw [← show lhsTerm 0 = 8 / 7 by norm_num [lhsTerm]]
    exact hlhs_sum.le_tsum 0 fun n _ ↦ hlhs0 n
  let rhsTerm : ℕ → ℝ := fun n ↦
    (1 / 2 : ℝ) ^ (2 * (n : ℤ)) / (1 - (1 / 2 : ℝ) ^ (2 * (n : ℤ) - 3))
  have hm1 : ∀ m : ℕ, (1 / 2 : ℝ) ^ (2 * m + 1) ≤ 1 / 2 := fun m ↦
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hrhs_shift_le : ∀ m : ℕ, rhsTerm (m + 2) ≤ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ m := fun m ↦ by
    dsimp only [rhsTerm]
    rw [show (2 * ((m + 2 : ℕ) : ℤ) - 3) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring,
      show (2 * ((m + 2 : ℕ) : ℤ)) = ((2 * (m + 2) : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, zpow_natCast]
    rw [div_le_iff₀ (by linarith [hm1 m]),
      show (1 / 2 : ℝ) ^ (2 * (m + 2)) = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ m by
        rw [pow_mul]; norm_num; ring]
    nlinarith [hm1 m, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) m]
  have hrhs_shift_0 : ∀ m : ℕ, 0 ≤ rhsTerm (m + 2) := fun m ↦ by
    have h1 : (2 * ((m + 2 : ℕ) : ℤ) - 3) = ((2 * m + 1 : ℕ) : ℤ) := by push_cast; ring
    simp only [rhsTerm, h1, zpow_natCast]
    exact div_nonneg (by positivity) (by linarith [hm1 m])
  have hgeom : Summable (fun m : ℕ ↦ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 8)
  have hrhs_shift_sum : Summable (fun m : ℕ ↦ rhsTerm (m + 2)) :=
    Summable.of_nonneg_of_le hrhs_shift_0 hrhs_shift_le hgeom
  have hrhs_sum : Summable rhsTerm := (summable_nat_add_iff 2).mp hrhs_shift_sum
  have hrhs_lt : (∑' n : ℕ, rhsTerm n) ≤ -19 / 84 := by
    rw [← hrhs_sum.sum_add_tsum_nat_add 2]
    have hhead : (∑ n ∈ Finset.range 2, rhsTerm n) = -11 / 28 := by
      simp [Finset.sum_range_succ, rhsTerm]; norm_num
    have hg := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).tsum_eq
    have htail : (∑' m : ℕ, rhsTerm (m + 2)) ≤ 1 / 6 := by
      have hle := hrhs_shift_sum.tsum_le_tsum hrhs_shift_le hgeom
      rw [tsum_mul_left, hg] at hle
      linarith
    linarith
  have hlhs_cast :
      (∑' n : ℕ, q ^ (α * n) / (1 - q ^ (α * n - β))) = ((∑' n : ℕ, lhsTerm n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by
      simp only [q, α, β, lhsTerm]
      rw [show (2 : ℤ) * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
        show ((2 * n : ℕ) : ℤ) - (-3 : ℤ) = ((2 * n + 3 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, zpow_natCast, pow_mul]
      push_cast; norm_num
  have hrhs_cast :
      (∑' n : ℕ, q ^ (α * n) / (1 - q ^ (α * n + β))) = ((∑' n : ℕ, rhsTerm n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by
      simp only [q, α, β, rhsTerm,
        show (2 : ℤ) * (n : ℤ) + (-3 : ℤ) = 2 * (n : ℤ) - 3 by ring]
      push_cast; rfl
  rw [hlhs_cast, hrhs_cast, ne_eq, Complex.ofReal_inj]
  linarith

/-- Counterexample at $q = 1/2, \alpha = 1, \beta = -1, \gamma = -1$ showing that the printed
numerator $q^{2\alpha n}$ in the Mehler $(q^{\alpha}, q^{\alpha})$ specialization of Section 5
Remark 2 fails. -/
theorem discrepancy_mehler_q_spec_numerator :
    (let q : ℂ := 1 / 2
    let α : ℤ := 1
    let β : ℤ := -1
    let γ : ℤ := -1
    q ≠ 0 ∧ ‖q ^ (-γ)‖ < 1 ∧ ‖q ^ (-β)‖ < 1 ∧ ‖q ^ α‖ < 1 ∧
      (∑' n : ℕ, q ^ ((2 : ℤ) * α * n) /
          ((1 - q ^ (α * n - β)) * (1 - q ^ (α * n - γ)))) ≠
        ∑' k : ℕ, ∑' n : ℕ, q ^ (-γ * k - β * n) * (1 / (1 - q ^ (α * (k + n + 1))))) := by
  intro q α β γ
  have hq0 : q ≠ 0 := by norm_num [q]
  have hγ : ‖q ^ (-γ)‖ < 1 := by norm_num [q, γ]
  have hβ : ‖q ^ (-β)‖ < 1 := by norm_num [q, β]
  have hα : ‖q ^ α‖ < 1 := by norm_num [q, α]
  refine ⟨hq0, hγ, hβ, hα, ?_⟩
  have hf : ∀ u : ℂ, ‖u‖ < 1 → HasSum (fun n : ℕ ↦ (1 : ℂ) * u ^ n) (1 / (1 - u)) := by
    intro u hu
    simpa only [one_mul, inv_eq_one_div] using hasSum_geometric_of_norm_lt_one hu
  have hmehler := mehler_formula (fun _ ↦ (1 : ℂ)) (fun u ↦ 1 / (1 - u)) 1 hf
    (x := 1) (y := 1 * q ^ (-β)) (z := 1) (w := 1 * q ^ (-γ)) (t := q ^ α) (lam := q ^ α)
    (by simpa using hβ) (by simpa using hγ) (by simpa using hα) hα
  have hspec := genLambertMehler_spec_q_pow (fun _ ↦ (1 : ℂ)) 1 1 hq0 α β γ
  rw [hspec] at hmehler
  simp only [one_mul, mul_one, div_one] at hmehler
  have hrhs_eq :
      (∑' k : ℕ, ∑' n : ℕ, q ^ (-γ * k - β * n) * (1 / (1 - q ^ (α * (k + n + 1))))) =
        ∑' n : ℕ, q ^ (α * n) / ((1 - q ^ (α * n - β)) * (1 - q ^ (α * n - γ))) := by
    rw [hmehler]
    refine tsum_congr fun k ↦ tsum_congr fun n ↦ ?_
    have hk : (q ^ (-γ)) ^ k = q ^ (-γ * (k : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
    have hn : (q ^ (-β)) ^ n = q ^ (-β * (n : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
    have hkn : (q ^ (-γ)) ^ k * (q ^ (-β)) ^ n = q ^ (-γ * (k : ℤ) - β * (n : ℤ)) := by
      rw [hk, hn, ← zpow_add₀ hq0]
      exact congrArg (q ^ ·) (by ring)
    have harg : (q ^ α) ^ (k + n) * q ^ α = q ^ (α * ((k : ℤ) + (n : ℤ) + 1)) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hq0, Nat.cast_add]
      exact congrArg (q ^ ·) (by ring)
    rw [hkn, harg]
  rw [hrhs_eq]
  let term : ℝ → ℕ → ℝ := fun r n ↦ r ^ n / (1 - (1 / 2 : ℝ) ^ (n + 1)) ^ 2
  have hden_ge : ∀ n : ℕ, (1 / 4 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ (n + 1)) ^ 2 := fun n ↦ by
    have : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
      pow_le_of_le_one (by positivity) (by norm_num) (Nat.succ_ne_zero n)
    nlinarith
  have hg_sum : Summable (term (1 / 2)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 4)
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hden_ge n))]
    nlinarith [hden_ge n, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  have hf_le : ∀ n : ℕ, term (1 / 4) n ≤ term (1 / 2) n := fun n ↦
    div_le_div_of_nonneg_right (by gcongr; norm_num) (sq_nonneg _)
  have hlt : ∑' n : ℕ, term (1 / 4) n < ∑' n : ℕ, term (1 / 2) n :=
    (hg_sum.of_nonneg_of_le (fun n ↦ by positivity) hf_le).tsum_lt_tsum hf_le
      (i := 1) (by norm_num [term]) hg_sum
  have hcast : ∀ (r : ℝ) (c : ℤ), (1 / 2 : ℂ) ^ c = (r : ℂ) →
      (∑' n : ℕ, q ^ (c * (n : ℤ)) /
          ((1 - q ^ (α * n - β)) * (1 - q ^ (α * n - γ)))) =
        ((∑' n : ℕ, term r n : ℝ) : ℂ) := by
    intro r c hrc
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    simp only [q, α, β, γ, term]
    rw [zpow_mul, hrc]
    push_cast
    rw [show (1 : ℤ) * (n : ℤ) - (-1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; ring]
    simp_rw [zpow_natCast]
    ring
  have hc2 := hcast (1 / 4) ((2 : ℤ) * α) (by norm_num [α])
  have hc1 := hcast (1 / 2) α (by norm_num [α])
  rw [hc2, hc1, ne_eq, Complex.ofReal_inj]
  exact hlt.ne

/-- Counterexample at $y = 1/3, q = 1/2, \alpha = 1, \beta = -1, \gamma = -1$ showing that writing
$y^{-\beta}$ in place of $q^{-\beta}$ in the Section 5 Remark 2 Mehler specialization and Section 6
Rogers specialization produces values unequal to the stated $q$-series expansions. -/
theorem discrepancy_mehler_rogers_y_pow_typo :
    (let y : ℂ := 1 / 3
    let q : ℂ := 1 / 2
    let α : ℤ := 1
    let β : ℤ := -1
    let γ : ℤ := -1
    let a : ℕ → ℂ := fun _ ↦ 1
    let b : ℕ → ℂ := fun _ ↦ 1
    y ≠ 0 ∧ q ≠ 0 ∧ ‖y ^ (-β)‖ < 1 ∧ ‖q ^ (-γ)‖ < 1 ∧ ‖q ^ α‖ < 1 ∧
      genLambertMehler a 1 (y ^ (-β)) 1 (q ^ (-γ)) (q ^ α) (q ^ α) ≠
        ∑' n : ℕ, q ^ (α * n) / ((1 - q ^ (α * n - β)) * (1 - q ^ (α * n - γ))) ∧
      genLambertRogers a b 1 (y ^ (-β)) (q ^ α) (q ^ α) (q ^ α) ≠
        ∑' n : ℕ, ∑' m : ℕ, q ^ (α * (n + m)) / (1 - q ^ (α * (n + m) - β))) := by
  intro y q α β γ a b
  refine ⟨by norm_num [y], by norm_num [q], by norm_num [y, β], by norm_num [q, γ],
    by norm_num [q, α], ?_, ?_⟩
  · let fM : ℕ → ℝ := fun n ↦
      (1 / 2 : ℝ) ^ n / ((1 - (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ n) * (1 - (1 / 2 : ℝ) ^ (n + 1)))
    let gM : ℕ → ℝ := fun n ↦
      (1 / 2 : ℝ) ^ n / ((1 - (1 / 2 : ℝ) ^ (n + 1)) * (1 - (1 / 2 : ℝ) ^ (n + 1)))
    have hpow_le : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := fun n ↦
      pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
    have hsub_pos : ∀ n : ℕ, 0 < 1 - (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by linarith [hpow_le n]
    have hfac_le : ∀ n : ℕ, (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
      rw [pow_succ']
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    have hden_ge : ∀ n : ℕ,
        (1 / 4 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ (n + 1)) * (1 - (1 / 2 : ℝ) ^ (n + 1)) := fun n ↦ by
      nlinarith [hpow_le n]
    have hgM_nonneg : ∀ n : ℕ, 0 ≤ gM n := fun n ↦
      div_nonneg (by positivity) (mul_nonneg (hsub_pos n).le (hsub_pos n).le)
    have hfM_nonneg : ∀ n : ℕ, 0 ≤ fM n := fun n ↦
      div_nonneg (by positivity)
        (mul_nonneg (by linarith [hfac_le n, hsub_pos n]) (hsub_pos n).le)
    have hg_sum : Summable gM := by
      refine Summable.of_nonneg_of_le hgM_nonneg (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left 4)
      dsimp only [gM]
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hden_ge n))]
      nlinarith [hden_ge n, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    have hle : ∀ n : ℕ, fM n ≤ gM n := fun n ↦ by
      dsimp only [fM, gM]
      refine div_le_div_of_nonneg_left (by positivity) (mul_pos (hsub_pos n) (hsub_pos n)) ?_
      exact mul_le_mul_of_nonneg_right (by linarith [hfac_le n]) (hsub_pos n).le
    have hf_sum : Summable fM := hg_sum.of_nonneg_of_le hfM_nonneg hle
    have hlt : (∑' n : ℕ, fM n) < ∑' n : ℕ, gM n :=
      hf_sum.tsum_lt_tsum hle (i := 0) (by norm_num [fM, gM]) hg_sum
    have hlhs_cast :
        genLambertMehler a 1 (y ^ (-β)) 1 (q ^ (-γ)) (q ^ α) (q ^ α) =
          ((∑' n : ℕ, fM n : ℝ) : ℂ) := by
      rw [genLambertMehler_def, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      simp only [a, y, q, α, β, γ, fM]
      rw [show (-(-1 : ℤ)) = (1 : ℤ) by norm_num, zpow_one, zpow_one, one_pow,
        pow_succ' (1 / 2 : ℝ) n]
      push_cast
      simp only [div_eq_mul_inv, one_mul, mul_inv]
      rw [mul_comm (3⁻¹ : ℂ) ((2⁻¹ : ℂ) ^ n), mul_comm (2⁻¹ : ℂ) ((2⁻¹ : ℂ) ^ n)]
      ring
    have hrhs_cast :
        (∑' n : ℕ, q ^ (α * n) / ((1 - q ^ (α * n - β)) * (1 - q ^ (α * n - γ)))) =
          ((∑' n : ℕ, gM n : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      simp only [q, α, β, γ, gM]
      rw [show (1 : ℤ) * (n : ℤ) - (-1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        one_mul, zpow_natCast, zpow_natCast]
      push_cast
      rfl
    rw [hlhs_cast, hrhs_cast, ne_eq, Complex.ofReal_inj]
    exact hlt.ne
  · let fR : ℕ → ℕ → ℝ := fun n m ↦
      (1 / 2 : ℝ) ^ (n + m) / (1 - (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ (n + m))
    let gR : ℕ → ℕ → ℝ := fun n m ↦
      (1 / 2 : ℝ) ^ (n + m) / (1 - (1 / 2 : ℝ) ^ (n + m + 1))
    have hpow_le : ∀ n m : ℕ, (1 / 2 : ℝ) ^ (n + m + 1) ≤ 1 / 2 := fun n m ↦
      pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero (n + m))
    have hsub_pos : ∀ n m : ℕ, 0 < 1 - (1 / 2 : ℝ) ^ (n + m + 1) := fun n m ↦ by
      linarith [hpow_le n m]
    have hfac_le : ∀ n m : ℕ, (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ (n + m) ≤ (1 / 2 : ℝ) ^ (n + m + 1) :=
      fun n m ↦ by
        rw [pow_succ']
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + m)]
    have hgR_nonneg : ∀ n m : ℕ, 0 ≤ gR n m := fun n m ↦
      div_nonneg (by positivity) (hsub_pos n m).le
    have hfR_nonneg : ∀ n m : ℕ, 0 ≤ fR n m := fun n m ↦
      div_nonneg (by positivity) (by linarith [hfac_le n m, hsub_pos n m])
    have hg_le : ∀ n m : ℕ, gR n m ≤ 2 * (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ m := fun n m ↦ by
      dsimp only [gR]
      have hden : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (n + m + 1) := by linarith [hpow_le n m]
      rw [div_le_iff₀ (hsub_pos n m), pow_add]
      have hmul := mul_le_mul_of_nonneg_left hden
        (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m))
      linarith
    have hgeom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hgeom_val : (∑' m : ℕ, (1 / 2 : ℝ) ^ m) = 2 := by
      rw [(hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_eq]
      norm_num
    have hg_inner : ∀ n : ℕ, Summable (fun m : ℕ ↦ gR n m) := fun n ↦
      Summable.of_nonneg_of_le (hgR_nonneg n) (hg_le n)
        (hgeom.mul_left (2 * (1 / 2 : ℝ) ^ n))
    have hle : ∀ n m : ℕ, fR n m ≤ gR n m := fun n m ↦ by
      dsimp only [fR, gR]
      exact div_le_div_of_nonneg_left (by positivity) (hsub_pos n m) (by linarith [hfac_le n m])
    have hf_inner : ∀ n : ℕ, Summable (fun m : ℕ ↦ fR n m) := fun n ↦
      (hg_inner n).of_nonneg_of_le (hfR_nonneg n) (hle n)
    have hg_outer_le : ∀ n : ℕ, (∑' m : ℕ, gR n m) ≤ 4 * (1 / 2 : ℝ) ^ n := fun n ↦ by
      have hts := (hg_inner n).tsum_le_tsum (hg_le n) (hgeom.mul_left (2 * (1 / 2 : ℝ) ^ n))
      rw [tsum_mul_left, hgeom_val] at hts
      linarith
    have hg_outer : Summable (fun n : ℕ ↦ ∑' m : ℕ, gR n m) :=
      Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg (hgR_nonneg n)) hg_outer_le
        (hgeom.mul_left 4)
    have houter_le : ∀ n : ℕ, (∑' m : ℕ, fR n m) ≤ ∑' m : ℕ, gR n m := fun n ↦
      (hf_inner n).tsum_le_tsum (hle n) (hg_inner n)
    have hf_outer : Summable (fun n : ℕ ↦ ∑' m : ℕ, fR n m) :=
      hg_outer.of_nonneg_of_le (fun n ↦ tsum_nonneg (hfR_nonneg n)) houter_le
    have hlt0 : (∑' m : ℕ, fR 0 m) < ∑' m : ℕ, gR 0 m :=
      (hf_inner 0).tsum_lt_tsum (hle 0) (i := 0) (by norm_num [fR, gR]) (hg_inner 0)
    have hlt : (∑' n : ℕ, ∑' m : ℕ, fR n m) < ∑' n : ℕ, ∑' m : ℕ, gR n m :=
      hf_outer.tsum_lt_tsum houter_le (i := 0) hlt0 hg_outer
    have hlhs_cast :
        genLambertRogers a b 1 (y ^ (-β)) (q ^ α) (q ^ α) (q ^ α) =
          ((∑' n : ℕ, ∑' m : ℕ, fR n m : ℝ) : ℂ) := by
      rw [genLambertRogers_def, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun m ↦ ?_
      simp only [a, b, y, q, α, β, fR]
      rw [show (-(-1 : ℤ)) = (1 : ℤ) by norm_num, zpow_one, zpow_one, one_pow]
      push_cast
      rw [pow_add]
      ring
    have hrhs_cast :
        (∑' n : ℕ, ∑' m : ℕ, q ^ (α * (n + m)) / (1 - q ^ (α * (n + m) - β))) =
          ((∑' n : ℕ, ∑' m : ℕ, gR n m : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun m ↦ ?_
      simp only [q, α, β, gR]
      rw [show (1 : ℤ) * ((n : ℤ) + (m : ℤ)) - (-1 : ℤ) = ((n + m + 1 : ℕ) : ℤ) by
        push_cast; ring, one_mul, zpow_natCast, ← Nat.cast_add, zpow_natCast]
      push_cast
      rfl
    rw [hlhs_cast, hrhs_cast, ne_eq, Complex.ofReal_inj]
    exact hlt.ne

end Papers.arxiv_2507_15160
