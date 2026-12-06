module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhashree Patra, Subarna Bhattacharjee,
   "Use of Lambert W function in the simulation of Weibull and non-Weibull distributions",
   arXiv:2503.19524 (v1), https://arxiv.org/abs/2503.19524. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import PaperLib.Analysis.SpecialFunctions.LambertWSeries

/-!
# Genesis of the Lambert W Function, Euler Tree Function, Branches, and Power Series

Formalization of Section 2 of `main.tex` (`arXiv:2503.19524v1`) on
canonical `PaperLib` carriers (`Real.lambertW`, `Real.lambertWNeg`, `Real.lambertWSeriesTerm`,
`Real.treeSeriesTerm`):

* Principal defining functional equation $W_0(x) e^{W_0(x)} = x$ for $x \ge -e^{-1}$
  (`lambertW_defining_eq`).
* Euler tree function $T(x) = -W_0(-x)$ satisfying $T(x) = x e^{T(x)}$ for $x \le e^{-1}$,
  together with its convergent Cayley power series on $(-e^{-1}, e^{-1})$.
* Complete classification of real branches $W_0(x) \ge -1$ and $W_{-1}(x) \le -1$ on
  $[-e^{-1}, 0)$, uniqueness on $[0, \infty)$, and emptiness below $-e^{-1}$.
* Power series $W_0(x) = \sum_{n=1}^{\infty} \frac{(-n)^{n-1}}{n!} x^n$ for $|x| < e^{-1}$
  (`lambertW_hasSum_series`) and verification of the seven-term truncation
  $x - x^2 + \frac{3}{2} x^3 - \frac{8}{3} x^4 + \frac{125}{24} x^5 - \frac{54}{5} x^6 +
  \frac{16807}{720} x^7$.

## Source correspondence

* `main.tex`, Section 2 (`arXiv:2503.19524v1`, lines 285--307; line 291 prints $e^{w(z)}$ for
  $e^{W(z)}$ as a minor case typo).
-/

public section

open Finset Real

namespace Papers.arxiv_2503_19524

section DefiningEquationAndTree

/-- Defining functional equation of the principal Lambert `W` branch: for `x ≥ -exp (-1)`,
`Real.lambertW x * Real.exp (Real.lambertW x) = x`. -/
theorem lambertW_defining_eq {x : ℝ} (hx : -Real.exp (-1) ≤ x) :
    Real.lambertW x * Real.exp (Real.lambertW x) = x :=
  Real.lambertW_mul_exp hx

/-- The Euler tree function `T(x) = -W₀(-x)`. -/
@[nolint defsWithUnderscore]
noncomputable def eulerTree (x : ℝ) : ℝ := -Real.lambertW (-x)

/-- Definitional unfolding of `eulerTree`. -/
theorem eulerTree_def (x : ℝ) : eulerTree x = -Real.lambertW (-x) := by rfl

/-- Functional equation of the Euler tree function: for every `x ≤ exp (-1)`,
`eulerTree x = x * Real.exp (eulerTree x)`. -/
theorem eulerTree_eq_mul_exp {x : ℝ} (hx : x ≤ Real.exp (-1)) :
    eulerTree x = x * Real.exp (eulerTree x) := by
  have hx_neg : -Real.exp (-1) ≤ -x := neg_le_neg hx
  have hW := Real.lambertW_mul_exp hx_neg
  have hpos : 0 < Real.exp (Real.lambertW (-x)) := Real.exp_pos _
  rw [eulerTree_def, Real.exp_neg]
  calc -Real.lambertW (-x)
      = -((Real.lambertW (-x) * Real.exp (Real.lambertW (-x))) *
          (Real.exp (Real.lambertW (-x)))⁻¹) := by
        field_simp [hpos.ne']
    _ = x * (Real.exp (Real.lambertW (-x)))⁻¹ := by
        rw [hW]
        ring

/-- Cayley tree power series identity for `eulerTree`: for `|x| < exp (-1)`,
`HasSum (fun m ↦ Real.treeSeriesTerm m x) (eulerTree x)`. -/
theorem eulerTree_hasSum_series {x : ℝ} (hx : |x| < Real.exp (-1)) :
    HasSum (fun m ↦ Real.treeSeriesTerm m x) (eulerTree x) := by
  simpa only [eulerTree_def] using Real.hasSum_treeSeriesTerm hx

/-- Series evaluation for `eulerTree`: for `|x| < exp (-1)`,
`eulerTree x = ∑' m : ℕ, Real.treeSeriesTerm m x`. -/
theorem eulerTree_tsum_series {x : ℝ} (hx : |x| < Real.exp (-1)) :
    eulerTree x = ∑' m : ℕ, Real.treeSeriesTerm m x :=
  (eulerTree_hasSum_series hx).tsum_eq.symm

end DefiningEquationAndTree

section RealBranches

/-- On `[-exp (-1), ∞)`, the principal branch `Real.lambertW x` satisfies `-1 ≤ Real.lambertW x`
and solves `w * exp w = x`. -/
theorem lambertW_principal_branch {x : ℝ} (hx : -Real.exp (-1) ≤ x) :
    -1 ≤ Real.lambertW x ∧ Real.lambertW x * Real.exp (Real.lambertW x) = x :=
  ⟨Real.lambertW_ge_neg_one hx, Real.lambertW_mul_exp hx⟩

/-- On `[-exp (-1), 0)`, the secondary real branch `Real.lambertWNeg x` satisfies
`Real.lambertWNeg x ≤ -1` and solves `w * exp w = x`. -/
theorem lambertW_secondary_branch {x : ℝ} (hx₁ : -Real.exp (-1) ≤ x) (hx₂ : x < 0) :
    Real.lambertWNeg x ≤ -1 ∧ Real.lambertWNeg x * Real.exp (Real.lambertWNeg x) = x :=
  ⟨Real.lambertWNeg_le_neg_one hx₁ hx₂, Real.lambertWNeg_mul_exp hx₁ hx₂⟩

/-- Complete classification of real solutions to `w * exp w = x`:
1. If `x < -exp (-1)`, no real solution exists.
2. If `x = -exp (-1)`, the unique real solution is `-1`.
3. If `-exp (-1) < x < 0`, the exact solutions are `Real.lambertW x` (`> -1`) and
   `Real.lambertWNeg x` (`< -1`).
4. If `0 ≤ x`, the unique real solution is `Real.lambertW x`. -/
theorem mul_exp_real_branches_iff (x w : ℝ) :
    w * Real.exp w = x ↔
      (x = -Real.exp (-1) ∧ w = -1) ∨
      (-Real.exp (-1) < x ∧ x < 0 ∧ (w = Real.lambertW x ∨ w = Real.lambertWNeg x)) ∨
      (0 ≤ x ∧ w = Real.lambertW x) := by
  rcases lt_trichotomy x (-Real.exp (-1)) with hlt | rfl | hgt
  · constructor
    · intro hw
      exact False.elim (Real.not_exists_mul_exp_eq_of_lt hlt ⟨w, hw⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · linarith
      · linarith
      · linarith [Real.exp_pos (-1)]
  · constructor
    · intro hw
      left
      exact ⟨rfl, (Real.mul_exp_eq_neg_exp_neg_one_iff w).mp hw⟩
    · rintro (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact (Real.mul_exp_eq_neg_exp_neg_one_iff (-1)).mpr rfl
      · linarith
      · linarith [Real.exp_pos (-1)]
  · by_cases hx0 : x < 0
    · constructor
      · intro hw
        right; left
        exact ⟨hgt, hx0, (Real.mul_exp_eq_iff_of_neg_exp_neg_one_lt hgt hx0 w).mp hw⟩
      · rintro (⟨h, _⟩ | ⟨_, _, hw⟩ | ⟨h, _⟩)
        · linarith
        · exact (Real.mul_exp_eq_iff_of_neg_exp_neg_one_lt hgt hx0 w).mpr hw
        · linarith
    · have hx_nonneg : 0 ≤ x := not_lt.mp hx0
      constructor
      · intro hw
        right; right
        exact ⟨hx_nonneg, (Real.mul_exp_eq_iff_of_nonneg hx_nonneg w).mp hw⟩
      · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, hw⟩)
        · linarith
        · linarith
        · exact (Real.mul_exp_eq_iff_of_nonneg hx_nonneg w).mpr hw

/-- Strict separation between the two real branches on `(-exp (-1), 0)`:
`Real.lambertWNeg x < -1 < Real.lambertW x`. -/
theorem lambertWNeg_lt_neg_one_lt_lambertW {x : ℝ} (hx₁ : -Real.exp (-1) < x) (hx₂ : x < 0) :
    Real.lambertWNeg x < -1 ∧ -1 < Real.lambertW x :=
  ⟨Real.lambertWNeg_lt_neg_one hx₁ hx₂, Real.lambertW_neg_one_lt hx₁⟩

end RealBranches

section PowerSeries

/-- Convergent power series representation of `Real.lambertW` on `(-exp (-1), exp (-1))`:
`∑_{n=1}^∞ ((-n)^(n-1) / n!) * x^n = Real.lambertW x`. -/
theorem lambertW_hasSum_series {x : ℝ} (hx : |x| < Real.exp (-1)) :
    HasSum (fun m : ℕ ↦ Real.lambertWSeriesTerm m x) (Real.lambertW x) :=
  Real.hasSum_lambertWSeriesTerm hx

/-- `tsum` form of the Lambert `W` power series on `(-exp (-1), exp (-1))`. -/
theorem lambertW_tsum_series {x : ℝ} (hx : |x| < Real.exp (-1)) :
    Real.lambertW x = ∑' m : ℕ, Real.lambertWSeriesTerm m x :=
  (Real.tsum_lambertWSeriesTerm hx).symm

/-- Fourth Taylor term of `Real.lambertW`: `-(8 / 3) * x ^ 4`. -/
theorem lambertWSeriesTerm_four (x : ℝ) :
    Real.lambertWSeriesTerm 4 x = -(8 / 3 : ℝ) * x ^ 4 := by
  rw [Real.lambertWSeriesTerm_of_ne_zero (by decide)]
  norm_num [Nat.factorial]

/-- Fifth Taylor term of `Real.lambertW`: `(125 / 24) * x ^ 5`. -/
theorem lambertWSeriesTerm_five (x : ℝ) :
    Real.lambertWSeriesTerm 5 x = (125 / 24 : ℝ) * x ^ 5 := by
  rw [Real.lambertWSeriesTerm_of_ne_zero (by decide)]
  norm_num [Nat.factorial]

/-- Sixth Taylor term of `Real.lambertW`: `-(54 / 5) * x ^ 6`. -/
theorem lambertWSeriesTerm_six (x : ℝ) :
    Real.lambertWSeriesTerm 6 x = -(54 / 5 : ℝ) * x ^ 6 := by
  rw [Real.lambertWSeriesTerm_of_ne_zero (by decide)]
  norm_num [Nat.factorial]

/-- Seventh Taylor term of `Real.lambertW`: `(16807 / 720) * x ^ 7`. -/
theorem lambertWSeriesTerm_seven (x : ℝ) :
    Real.lambertWSeriesTerm 7 x = (16807 / 720 : ℝ) * x ^ 7 := by
  rw [Real.lambertWSeriesTerm_of_ne_zero (by decide)]
  norm_num [Nat.factorial]

/-- Exact evaluation of the seven-term power series truncation from Section 2:
`∑ n ∈ Icc 1 7, lambertWSeriesTerm n x = x - x^2 + (3/2)*x^3 - (8/3)*x^4 + (125/24)*x^5 -
(54/5)*x^6 + (16807/720)*x^7`. -/
theorem lambertWSeries_partialSum_seven (x : ℝ) :
    ∑ m ∈ Icc 1 7, Real.lambertWSeriesTerm m x =
      x - x ^ 2 + (3 / 2 : ℝ) * x ^ 3 - (8 / 3 : ℝ) * x ^ 4 + (125 / 24 : ℝ) * x ^ 5 -
        (54 / 5 : ℝ) * x ^ 6 + (16807 / 720 : ℝ) * x ^ 7 := by
  have hIcc : (Icc 1 7 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7} := by decide
  rw [hIcc]
  simp only [sum_insert, mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, sum_singleton]
  rw [Real.lambertWSeriesTerm_one, Real.lambertWSeriesTerm_two, Real.lambertWSeriesTerm_three,
    lambertWSeriesTerm_four, lambertWSeriesTerm_five, lambertWSeriesTerm_six,
    lambertWSeriesTerm_seven]
  ring

end PowerSeries

end Papers.arxiv_2503_19524
