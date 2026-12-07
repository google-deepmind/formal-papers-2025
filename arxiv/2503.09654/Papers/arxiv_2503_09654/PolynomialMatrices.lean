module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Mackey, "Revisiting products and
   powers of $(m,p)$ and $(m,\infty)$-isometries", arXiv:2503.09654,
   https://arxiv.org/abs/2503.09654v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09654.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.LinearAlgebra.Lagrange

/-!
# Polynomial Matrices and Bivariate Interpolation

Section 3 of Michael Mackey's *Revisiting products and powers of $(m,p)$ and
$(m,\infty)$-isometries* (`arXiv:2503.09654v2`), establishing the correspondence between
$(n,m)$-polynomial matrices and bivariate polynomials in $\mathcal{P}^{m,n}[y,x]$, Mackey's
$(2,1)$-polynomial matrix example, and the diagonal polynomial interpolation corollary.

## Main declarations

* `Papers.arxiv_2503_09654.BivariatePolyBounded.isPolynomialMatrix`,
  `Papers.arxiv_2503_09654.BivariatePolyBounded.isNatPolynomialMatrix`:
  evaluation of a degree-bounded bivariate polynomial `r ∈ \mathcal{P}^{m,n}[y,x]` at `(j, i)`
  produces an `(n, m)`-polynomial matrix on `ℕ+` and on `ℕ`.
* `Papers.arxiv_2503_09654.rExample`, `Papers.arxiv_2503_09654.rExample_bounded`,
  `Papers.arxiv_2503_09654.rExample_isPolynomialMatrix`,
  `Papers.arxiv_2503_09654.rExample_submatrix`:
  the bivariate polynomial $1 + 2x + x^2 + y + xy - x^2 y \in \mathcal{P}^{1,2}[y,x]$, its
  `(2, 1)`-polynomial matrix, and its `4 × 5` upper-left principal submatrix.
* `Papers.arxiv_2503_09654.exists_bivariatePolyBounded_of_isPolynomialMatrix`,
  `Papers.arxiv_2503_09654.exists_bivariatePolyBounded_of_isNatPolynomialMatrix`:
  every `(n, m)`-polynomial matrix on `ℕ+` (resp. `ℕ`) is interpolated by a bivariate polynomial
  `r` satisfying `BivariatePolyBounded m n r`.
* `Papers.arxiv_2503_09654.IsPolynomialMatrix.exists_diag_polynomial`,
  `Papers.arxiv_2503_09654.IsNatPolynomialMatrix.exists_diag_polynomial`:
  the diagonal of an `(n, m)`-polynomial matrix is interpolated by a univariate polynomial of
  degree at most `m + n`.

## Source correspondence

* `main.tex` (Section 3):
  - Prose (`r(i, j)` gives an `(n, m)`-polynomial matrix):
    `BivariatePolyBounded.isPolynomialMatrix`, `BivariatePolyBounded.isNatPolynomialMatrix`.
  - Example: `rExample`, `rExample_bounded`, `rExample_isPolynomialMatrix`,
    `rExample_submatrix`.
  - Proposition 9: `exists_bivariatePolyBounded_of_isPolynomialMatrix`,
    `exists_bivariatePolyBounded_of_isNatPolynomialMatrix`.
  - Corollary 10: `IsPolynomialMatrix.exists_diag_polynomial`,
    `IsNatPolynomialMatrix.exists_diag_polynomial`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial Polynomial.Bivariate

namespace Papers.arxiv_2503_09654

/-! ### Section 3.1: Bivariate degree-bounded polynomials yield polynomial matrices -/

section ForwardDirection

/-- Monotonicity of `BivariatePolyBounded` in the degree bounds `m` and `n`. -/
theorem BivariatePolyBounded.mono {m₁ m₂ n₁ n₂ : ℕ} {r : ℝ[X][Y]}
    (hr : BivariatePolyBounded m₁ n₁ r) (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    BivariatePolyBounded m₂ n₂ r := by
  rw [bivariatePolyBounded_iff] at hr ⊢
  exact ⟨hr.1.trans hm, fun k ↦ (hr.2 k).trans hn⟩

/-- Evaluating a bivariate polynomial `r` with `BivariatePolyBounded m n r` at `(j, i)` produces
a `1`-indexed `(n, m)`-polynomial matrix. -/
theorem BivariatePolyBounded.isPolynomialMatrix {m n : ℕ} {r : ℝ[X][Y]}
    (hr : BivariatePolyBounded m n r) :
    IsPolynomialMatrix n m (fun i j : ℕ+ ↦ r.evalEval (j : ℝ) (i : ℝ)) := by
  rw [isPolynomialMatrix_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · exact ⟨bivariateSliceY r (i : ℝ), bivariateSliceY_natDegree_le hr (i : ℝ),
      fun j ↦ bivariateSliceY_eval r (j : ℝ) (i : ℝ)⟩
  · exact ⟨bivariateSliceX r (j : ℝ), bivariateSliceX_natDegree_le hr (j : ℝ),
      fun i ↦ bivariateSliceX_eval r (j : ℝ) (i : ℝ)⟩

/-- Evaluating a bivariate polynomial `r` with `BivariatePolyBounded m n r` at `(j, i)` produces
a `0`-indexed `(n, m)`-polynomial matrix. -/
theorem BivariatePolyBounded.isNatPolynomialMatrix {m n : ℕ} {r : ℝ[X][Y]}
    (hr : BivariatePolyBounded m n r) :
    IsNatPolynomialMatrix n m (fun i j : ℕ ↦ r.evalEval (j : ℝ) (i : ℝ)) := by
  rw [isNatPolynomialMatrix_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · exact ⟨bivariateSliceY r (i : ℝ), bivariateSliceY_natDegree_le hr (i : ℝ),
      fun j ↦ bivariateSliceY_eval r (j : ℝ) (i : ℝ)⟩
  · exact ⟨bivariateSliceX r (j : ℝ), bivariateSliceX_natDegree_le hr (j : ℝ),
      fun i ↦ bivariateSliceX_eval r (j : ℝ) (i : ℝ)⟩

end ForwardDirection

/-! ### Section 3.2: Mackey's `(2, 1)`-polynomial matrix example -/

section ExampleSection

/-- The explicit bivariate polynomial $r(y,x) = 1 + 2x + x^2 + y + xy - x^2 y$ generating Mackey's
example of a `(2, 1)`-polynomial matrix. -/
@[expose] noncomputable def rExample : ℝ[X][Y] :=
  Polynomial.C (1 + 2 * Polynomial.X + Polynomial.X ^ 2) +
    Polynomial.C (1 + Polynomial.X - Polynomial.X ^ 2) * Y

/-- Definitional equation for `rExample`. -/
theorem rExample_def :
    rExample =
      Polynomial.C (1 + 2 * Polynomial.X + Polynomial.X ^ 2) +
        Polynomial.C (1 + Polynomial.X - Polynomial.X ^ 2) * Y :=
  rfl

/-- Evaluation formula for `rExample`. -/
@[simp, grind =]
theorem rExample_evalEval (x y : ℝ) :
    rExample.evalEval x y = 1 + 2 * x + x ^ 2 + y + x * y - x ^ 2 * y := by
  rw [rExample_def, Polynomial.evalEval_add, Polynomial.evalEval_mul, Polynomial.evalEval_C,
    Polynomial.evalEval_C, Polynomial.evalEval_X]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X]
  ring

private lemma natDegree_two_mul_X_le : (2 * (Polynomial.X : ℝ[X])).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h2 : ((2 : ℕ) : ℝ[X]) = 2 := Nat.cast_ofNat
  rw [← h2, Polynomial.natDegree_natCast, Polynomial.natDegree_X, zero_add]

/-- The polynomial `rExample` belongs to $\mathcal{P}^{1,2}[y,x]`. -/
theorem rExample_bounded : BivariatePolyBounded 1 2 rExample := by
  rw [bivariatePolyBounded_iff, rExample_def]
  set p0 : ℝ[X] := 1 + 2 * Polynomial.X + Polynomial.X ^ 2
  set p1 : ℝ[X] := 1 + Polynomial.X - Polynomial.X ^ 2
  have hp0_deg : p0.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [max_le_iff]
    refine ⟨?_, by rw [Polynomial.natDegree_X_pow]⟩
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [max_le_iff]
    exact ⟨by rw [Polynomial.natDegree_one]; omega, natDegree_two_mul_X_le.trans (by omega)⟩
  have hp1_deg : p1.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [max_le_iff]
    refine ⟨?_, by rw [Polynomial.natDegree_X_pow]⟩
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [max_le_iff]
    exact ⟨by rw [Polynomial.natDegree_one]; omega, by rw [Polynomial.natDegree_X]; omega⟩
  constructor
  · refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [max_le_iff]
    refine ⟨by rw [Polynomial.natDegree_C]; omega, ?_⟩
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add]
  · intro k
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul]
    rcases k with _ | _ | k
    · simp [hp0_deg]
    · simp [hp1_deg]
    · have h0 : (Y : ℝ[X][Y]).coeff (k + 2) = 0 := by
        rw [Polynomial.coeff_X]
        split_ifs with h
        · omega
        · rfl
      simp [h0]

/-- The matrix generated by `rExample` is a `1`-indexed `(2, 1)`-polynomial matrix. -/
theorem rExample_isPolynomialMatrix :
    IsPolynomialMatrix 2 1 (fun i j : ℕ+ ↦ rExample.evalEval (j : ℝ) (i : ℝ)) :=
  rExample_bounded.isPolynomialMatrix

/-- The `0`-indexed matrix generated by `rExample` is a `(2, 1)`-polynomial matrix. -/
theorem rExample_isNatPolynomialMatrix :
    IsNatPolynomialMatrix 2 1 (fun i j : ℕ ↦ rExample.evalEval (j : ℝ) (i : ℝ)) :=
  rExample_bounded.isNatPolynomialMatrix

/-- The `4 × 5` upper-left principal submatrix of `rExample` matches Mackey's numerical example. -/
theorem rExample_submatrix :
    Matrix.of (fun (i : Fin 4) (j : Fin 5) ↦
      rExample.evalEval (((⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+) : ℕ) : ℝ)
        (((⟨i.1 + 1, Nat.succ_pos _⟩ : ℕ+) : ℕ) : ℝ)) =
      Matrix.of (fun (i : Fin 4) (j : Fin 5) ↦
        match i.1, j.1 with
        | 0, 0 => (5 : ℝ) | 0, 1 => 8  | 0, 2 => 11 | 0, 3 => 14  | 0, 4 => 17
        | 1, 0 => 6       | 1, 1 => 7  | 1, 2 => 6  | 1, 3 => 3   | 1, 4 => -2
        | 2, 0 => 7       | 2, 1 => 6  | 2, 2 => 1  | 2, 3 => -8  | 2, 4 => -21
        | _, 0 => 8       | _, 1 => 5  | _, 2 => -4 | _, 3 => -19 | _, _ => -40) := by
  ext i j
  simp only [Matrix.of_apply, rExample_evalEval]
  fin_cases i <;> fin_cases j <;> norm_num

end ExampleSection

/-! ### Section 3.3: Bivariate interpolation of polynomial matrices -/

section LagrangeInterpolation

private noncomputable def lagrangeLiftBivariate (s : Finset ℕ) (p : ℕ → ℝ[X]) : ℝ[X][Y] :=
  ∑ k ∈ s, Polynomial.C (p k) * (Lagrange.basis s (Nat.cast : ℕ → ℝ) k).map Polynomial.C

private lemma lagrangeLiftBivariate_bounded {m n : ℕ} {s : Finset ℕ} (hs : s.card = m + 1)
    {p : ℕ → ℝ[X]} (hp : ∀ k ∈ s, (p k).natDegree ≤ n) :
    BivariatePolyBounded m n (lagrangeLiftBivariate s p) := by
  rw [bivariatePolyBounded_iff]
  have hinj : Set.InjOn (Nat.cast : ℕ → ℝ) s := Nat.cast_injective.injOn
  constructor
  · rw [lagrangeLiftBivariate]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun k hk ↦ ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_map_le).trans ?_
    rw [Lagrange.natDegree_basis hinj hk, hs, Nat.add_sub_cancel]
  · intro d
    rw [lagrangeLiftBivariate, Polynomial.finsetSum_coeff]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun k hk ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, add_zero]
    exact hp k hk

private lemma lagrangeLiftBivariate_evalEval {s : Finset ℕ} {p : ℕ → ℝ[X]}
    {i : ℕ} (hi : i ∈ s) (x : ℝ) :
    (lagrangeLiftBivariate s p).evalEval x (i : ℝ) = (p i).eval x := by
  rw [lagrangeLiftBivariate, Polynomial.evalEval_finsetSum]
  have hinj : Set.InjOn (Nat.cast : ℕ → ℝ) s := Nat.cast_injective.injOn
  refine Eq.trans (Finset.sum_eq_single i (fun k hk hki ↦ ?_) (fun hni ↦ absurd hi hni)) ?_
  · rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_map_C,
      Lagrange.eval_basis_of_ne hki hi, mul_zero]
  · rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_map_C,
      Lagrange.eval_basis_self hinj hi, mul_one]

private lemma evalEval_eq_of_sliceX_agree_finset {m n : ℕ} {r : ℝ[X][Y]}
    (hr : BivariatePolyBounded m n r) {s : Finset ℕ} (hs : s.card = m + 1)
    {q : ℝ[X]} (hq : q.natDegree ≤ m) {x : ℝ}
    (hagree : ∀ k ∈ s, r.evalEval x (k : ℝ) = q.eval (k : ℝ)) (y : ℝ) :
    r.evalEval x y = q.eval y := by
  have hslice_deg : (bivariateSliceX r x).degree < ((s.card : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (hs ▸ Nat.lt_succ_of_le (bivariateSliceX_natDegree_le hr x)))
  have hq_deg : q.degree < ((s.card : ℕ) : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (hs ▸ Nat.lt_succ_of_le hq))
  have heq : bivariateSliceX r x = q := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq s Nat.cast_injective.injOn
      hslice_deg hq_deg fun k hk ↦ ?_
    rw [bivariateSliceX_eval]
    exact hagree k hk
  rw [← bivariateSliceX_eval, heq]

/-- Every `1`-indexed `(n, m)`-polynomial matrix is generated by a bivariate polynomial `r`
satisfying `BivariatePolyBounded m n r`. -/
theorem exists_bivariatePolyBounded_of_isPolynomialMatrix {n m : ℕ} {A : ℕ+ → ℕ+ → ℝ}
    (hA : IsPolynomialMatrix n m A) :
    ∃ r : ℝ[X][Y], BivariatePolyBounded m n r ∧
      ∀ i j : ℕ+, r.evalEval (j : ℝ) (i : ℝ) = A i j := by
  classical
  rw [isPolynomialMatrix_iff] at hA
  choose p hpdeg hp using hA.1
  let s : Finset ℕ := Finset.Icc 1 (m + 1)
  have hs : s.card = m + 1 := by simp [s]
  let pNat : ℕ → ℝ[X] := fun k ↦ if hk : 1 ≤ k then p ⟨k, hk⟩ else 0
  have hpNat_eq : ∀ k (hk : 1 ≤ k), pNat k = p ⟨k, hk⟩ := by
    intro k hk
    dsimp only [pNat]
    split_ifs
    rfl
  have hpNat_deg : ∀ k ∈ s, (pNat k).natDegree ≤ n := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [hpNat_eq k hk1]
    exact hpdeg ⟨k, hk1⟩
  let r : ℝ[X][Y] := lagrangeLiftBivariate s pNat
  have hr : BivariatePolyBounded m n r := lagrangeLiftBivariate_bounded hs hpNat_deg
  refine ⟨r, hr, fun i j ↦ ?_⟩
  obtain ⟨q, hqdeg, hq⟩ := hA.2 j
  have hagree : ∀ k ∈ s, r.evalEval (j : ℝ) (k : ℝ) = q.eval (k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [lagrangeLiftBivariate_evalEval hk, hpNat_eq k hk1, hp ⟨k, hk1⟩ j]
    exact (hq ⟨k, hk1⟩).symm
  rw [evalEval_eq_of_sliceX_agree_finset hr hs hqdeg hagree ((i : ℕ) : ℝ)]
  exact hq i

/-- Every `0`-indexed `(n, m)`-polynomial matrix is generated by a bivariate polynomial `r`
satisfying `BivariatePolyBounded m n r`. -/
theorem exists_bivariatePolyBounded_of_isNatPolynomialMatrix {n m : ℕ} {A : ℕ → ℕ → ℝ}
    (hA : IsNatPolynomialMatrix n m A) :
    ∃ r : ℝ[X][Y], BivariatePolyBounded m n r ∧
      ∀ i j : ℕ, r.evalEval (j : ℝ) (i : ℝ) = A i j := by
  classical
  rw [isNatPolynomialMatrix_iff] at hA
  choose p hpdeg hp using hA.1
  let s : Finset ℕ := Finset.range (m + 1)
  have hs : s.card = m + 1 := Finset.card_range (m + 1)
  let r : ℝ[X][Y] := lagrangeLiftBivariate s p
  have hr : BivariatePolyBounded m n r := lagrangeLiftBivariate_bounded hs fun k _ ↦ hpdeg k
  refine ⟨r, hr, fun i j ↦ ?_⟩
  obtain ⟨q, hqdeg, hq⟩ := hA.2 j
  have hagree : ∀ k ∈ s, r.evalEval (j : ℝ) (k : ℝ) = q.eval (k : ℝ) := by
    intro k hk
    rw [lagrangeLiftBivariate_evalEval hk, hp k j]
    exact (hq k).symm
  rw [evalEval_eq_of_sliceX_agree_finset hr hs hqdeg hagree (i : ℝ)]
  exact hq i

/-- Characterization of `1`-indexed `(n, m)`-polynomial matrices via bivariate degree-bounded
polynomials. -/
theorem isPolynomialMatrix_iff_exists_bivariatePolyBounded {n m : ℕ} {A : ℕ+ → ℕ+ → ℝ} :
    IsPolynomialMatrix n m A ↔
      ∃ r : ℝ[X][Y], BivariatePolyBounded m n r ∧
        ∀ i j : ℕ+, r.evalEval (j : ℝ) (i : ℝ) = A i j := by
  refine ⟨exists_bivariatePolyBounded_of_isPolynomialMatrix, ?_⟩
  rintro ⟨r, hr, hA⟩
  have hfun : A = fun i j : ℕ+ ↦ r.evalEval (j : ℝ) (i : ℝ) :=
    funext fun i ↦ funext fun j ↦ (hA i j).symm
  rw [hfun]
  exact hr.isPolynomialMatrix

/-- Characterization of `0`-indexed `(n, m)`-polynomial matrices via bivariate degree-bounded
polynomials. -/
theorem isNatPolynomialMatrix_iff_exists_bivariatePolyBounded {n m : ℕ} {A : ℕ → ℕ → ℝ} :
    IsNatPolynomialMatrix n m A ↔
      ∃ r : ℝ[X][Y], BivariatePolyBounded m n r ∧
        ∀ i j : ℕ, r.evalEval (j : ℝ) (i : ℝ) = A i j := by
  refine ⟨exists_bivariatePolyBounded_of_isNatPolynomialMatrix, ?_⟩
  rintro ⟨r, hr, hA⟩
  have hfun : A = fun i j : ℕ ↦ r.evalEval (j : ℝ) (i : ℝ) :=
    funext fun i ↦ funext fun j ↦ (hA i j).symm
  rw [hfun]
  exact hr.isNatPolynomialMatrix

end LagrangeInterpolation

/-! ### Section 3.4: Diagonal polynomial interpolation -/

section DiagonalInterpolation

/-- Evaluating `r.eval Polynomial.X` at `ξ` agrees with evaluating `r` at `(ξ, ξ)`. -/
theorem eval_eval_X (r : ℝ[X][Y]) (ξ : ℝ) :
    (r.eval Polynomial.X).eval ξ = r.evalEval ξ ξ := by
  rw [Polynomial.evalEval, Polynomial.eval_eq_sum_range (p := r) Polynomial.X,
    Polynomial.eval_eq_sum_range (p := r) (Polynomial.C ξ)]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]

/-- If `r` satisfies `BivariatePolyBounded m n r`, then its diagonal specialization
`r.eval Polynomial.X` has degree at most `m + n`. -/
theorem BivariatePolyBounded.natDegree_eval_X_le {m n : ℕ} {r : ℝ[X][Y]}
    (hr : BivariatePolyBounded m n r) :
    (r.eval Polynomial.X).natDegree ≤ m + n := by
  rw [bivariatePolyBounded_iff] at hr
  rw [Polynomial.eval_eq_sum_range]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun k hk ↦ ?_
  have hk_le : k ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hr.1
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_X_pow]
  have hcoeff := hr.2 k
  omega

/-- The diagonal sequence of a `1`-indexed `(n, m)`-polynomial matrix is interpolated on `ℕ+` by
a univariate polynomial of degree at most `m + n`. -/
theorem IsPolynomialMatrix.exists_diag_polynomial {n m : ℕ} {A : ℕ+ → ℕ+ → ℝ}
    (hA : IsPolynomialMatrix n m A) :
    ∃ q : ℝ[X], q.natDegree ≤ m + n ∧ ∀ k : ℕ+, q.eval (k : ℝ) = A k k := by
  obtain ⟨r, hr, hrepr⟩ := exists_bivariatePolyBounded_of_isPolynomialMatrix hA
  refine ⟨r.eval Polynomial.X, hr.natDegree_eval_X_le, fun k ↦ ?_⟩
  rw [eval_eval_X, hrepr k k]

/-- The diagonal sequence of a `0`-indexed `(n, m)`-polynomial matrix is interpolated on `ℕ` by
a univariate polynomial of degree at most `m + n`. -/
theorem IsNatPolynomialMatrix.exists_diag_polynomial {n m : ℕ} {A : ℕ → ℕ → ℝ}
    (hA : IsNatPolynomialMatrix n m A) :
    ∃ q : ℝ[X], q.natDegree ≤ m + n ∧ ∀ k : ℕ, q.eval (k : ℝ) = A k k := by
  obtain ⟨r, hr, hrepr⟩ := exists_bivariatePolyBounded_of_isNatPolynomialMatrix hA
  refine ⟨r.eval Polynomial.X, hr.natDegree_eval_X_le, fun k ↦ ?_⟩
  rw [eval_eval_X, hrepr k k]

end DiagonalInterpolation

end Papers.arxiv_2503_09654
