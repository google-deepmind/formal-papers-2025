module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Londschien, "The exact distribution
   of the conditional likelihood-ratio test in instrumental variables regression",
   arXiv:2509.04144 (v2), https://arxiv.org/abs/2509.04144. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Arrowhead Matrices, Secular Functions, and Eigenvalue Interlacing

This module formalizes the arrowhead matrix determinant identity (`\label{lem:1}`), the
characteristic polynomial `p_{λ, q}(μ)`, the secular rational function `g(μ)`, and the analytic,
order-theoretic, measurability, and asymptotic properties of its smallest root `μ_min` from
Malte Londschien, *The exact distribution of the conditional likelihood-ratio test in instrumental
variables regression* (`arXiv:2509.04144v2`).

## Main declarations

- `Papers.«arxiv-2509.04144».arrowheadMatrix`: symmetric `(m + 1) × (m + 1)` arrowhead matrix
  with apex `d₀`, shaft `d : Fin m → R`, and arm entries `a : Fin m → R`.
- `Papers.«arxiv-2509.04144».det_arrowheadMatrix`: exact determinant formula over any commutative
  ring (`\label{lem:1}`).
- `Papers.«arxiv-2509.04144».arrowheadCharPoly`: characteristic polynomial `p_{λ, q}(μ)` of the
  concentration–quadratic-form arrowhead system (`\label{theorem:1}`).
- `Papers.«arxiv-2509.04144».secularFun` and `Papers.«arxiv-2509.04144».secularFunDeriv`: secular
  rational function `g(μ) = p_{λ, q}(μ) / ∏ᵢ (μ - λᵢ)` and its positive derivative on `(-∞, λ₀)`.
- `Papers.«arxiv-2509.04144».muMin`: smallest nonnegative root `μ_min(λ, q)` of `p_{λ, q}(μ)` in
  `[0, λ₀]`, with bounds `0 ≤ muMin λ q ≤ min (λ 0) (q 0)`, measurability, closed form for
  `m = 1` (`\label{cor:1}`), Kleibergen equal-eigenvalue lower bound and strict comparison
  (`\label{cor:2}`), Cauchy eigenvalue interlacing (`§3`), and limit
  `∑ qᵢ - muMin λ q → ∑_{i≥1} qᵢ` as `λ₀ → ∞` (`§4`).

## Source correspondence

Source: `main.tex` (`arXiv:2509.04144v2`).

- `\label{lem:1}` (`main.tex:371-408`): `arrowheadMatrix`, `det_arrowheadMatrix`.
- `\label{theorem:1}` (`main.tex:93-98`, `162-175`): `arrowheadCharPoly`,
  `arrowheadCharPoly_eq_det_sub_arrowheadMatrix`, `muMin`, `muMin_nonneg`, `muMin_le_min`,
  `arrowheadCharPoly_muMin`, `secularFun_muMin`, `nonneg_of_arrowheadCharPoly_eq_zero`,
  `muMin_le_of_arrowheadCharPoly_eq_zero`, `eq_muMin_of_arrowheadCharPoly_eq_zero_lt`.
- `\label{cor:1}` (`main.tex:205-225`): `moreiraRootMinus`, `muMin_finOne_eq_moreiraRootMinus`,
  `sum_sub_muMin_finOne_eq`.
- `\label{cor:2}` (`main.tex:227-261`): `secularFunOne`, `moreiraRootMinus_le_muMin`,
  `moreiraRootMinus_lt_muMin`, `moreiraRootMinus_eq_muMin_of_const`,
  `moreiraRootMinus_eq_muMin_iff`.
- Section 3 (`main.tex:270-278`): `secularFun`, `secularFunDeriv`, `hasDerivAt_secularFun`,
  `strictMonoOn_secularFun`, `tendsto_secularFun_atTop`, `arrowhead_eigenvalue_interlacing`.
- Section 4 (`main.tex:284`, `298`): `tendsto_muMin_atTop`, `tendsto_sum_sub_muMin_atTop`.

## Formalization notes

Compiling counterexamples for four algebraic/sign errors in `arXiv:2509.04144v2`:
`erratum_172_product_index_counterexample` (`main.tex:172`),
`erratum_258_reversed_inequality_counterexample` (`main.tex:258`),
`erratum_280_newton_start_sign_counterexample` (`main.tex:280`), and
`erratum_404_det_arrowhead_missing_d0_counterexample` (`main.tex:404`). See
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Matrix Real Set Topology

namespace Papers.arxiv_2509_04144

/-! ### Section 1: Arrowhead Matrix and Determinant Identity (`\label{lem:1}`) -/

/-- Symmetric `(m + 1) × (m + 1)` arrowhead matrix with apex `d₀`, shaft diagonal entries
`d : Fin m → R`, and first-row/column arm entries `a : Fin m → R`. -/
def arrowheadMatrix {R : Type*} [Zero R] {m : ℕ}
    (d₀ : R) (d a : Fin m → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases d₀ (fun k ↦ a k) j)
      (fun r ↦ Fin.cases (a r) (fun k ↦ if r = k then d r else 0) j)
      i

@[simp]
theorem arrowheadMatrix_zero_zero {R : Type*} [Zero R] {m : ℕ}
    (d₀ : R) (d a : Fin m → R) :
    arrowheadMatrix d₀ d a 0 0 = d₀ := rfl

@[simp]
theorem arrowheadMatrix_zero_succ {R : Type*} [Zero R] {m : ℕ}
    (d₀ : R) (d a : Fin m → R) (j : Fin m) :
    arrowheadMatrix d₀ d a 0 j.succ = a j := rfl

@[simp]
theorem arrowheadMatrix_succ_zero {R : Type*} [Zero R] {m : ℕ}
    (d₀ : R) (d a : Fin m → R) (i : Fin m) :
    arrowheadMatrix d₀ d a i.succ 0 = a i := rfl

@[simp]
theorem arrowheadMatrix_succ_succ {R : Type*} [Zero R] {m : ℕ}
    (d₀ : R) (d a : Fin m → R) (i j : Fin m) :
    arrowheadMatrix d₀ d a i.succ j.succ = if i = j then d i else 0 := rfl

theorem arrowheadMatrix_transpose {R : Type*} [Zero R] {m : ℕ}
    (d₀ : R) (d a : Fin m → R) :
    (arrowheadMatrix d₀ d a)ᵀ = arrowheadMatrix d₀ d a := by
  ext i j
  refine Fin.cases ?_ (fun r ↦ ?_) i <;> refine Fin.cases ?_ (fun k ↦ ?_) j
  · rfl
  · rfl
  · rfl
  · by_cases hrk : r = k
    · subst hrk; simp
    · simp [hrk, Ne.symm hrk]

theorem arrowheadMatrix_isHermitian {m : ℕ} (d₀ : ℝ) (d a : Fin m → ℝ) :
    (arrowheadMatrix d₀ d a).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact arrowheadMatrix_transpose d₀ d a

theorem arrowheadMatrix_submatrix_succ {R : Type*} [Zero R] {m : ℕ}
    (d₀ : R) (d a : Fin m → R) :
    (arrowheadMatrix d₀ d a).submatrix Fin.succ Fin.succ = Matrix.diagonal d := by
  ext i j
  simp [Matrix.diagonal]

/-- **Arrowhead determinant identity (`\label{lem:1}`).** Over any commutative ring `R`,
`det (arrowheadMatrix d₀ d a) = d₀ * ∏ i, d i - ∑ i, (∏ j ∈ univ.erase i, d j) * a i ^ 2`. -/
theorem det_arrowheadMatrix {R : Type*} [CommRing R] {m : ℕ}
    (d₀ : R) (d a : Fin m → R) :
    (arrowheadMatrix d₀ d a).det =
      d₀ * ∏ i : Fin m, d i - ∑ i : Fin m, (∏ j ∈ univ.erase i, d j) * a i ^ 2 := by
  induction m with
  | zero =>
    have h1 : arrowheadMatrix d₀ d a = Matrix.of fun _ _ ↦ d₀ := by
      ext i j
      fin_cases i; fin_cases j; rfl
    rw [h1, Matrix.det_fin_one]
    simp
  | succ m _ =>
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hsub₀ : (arrowheadMatrix d₀ d a).submatrix (Fin.succAbove 0) (Fin.succAbove 0) =
        Matrix.diagonal d := by
      ext i j
      simp [Fin.succAbove_zero, Matrix.diagonal]
    have hterm₀ : (-1 : R) ^ (0 : ℕ) * arrowheadMatrix d₀ d a 0 0 *
        ((arrowheadMatrix d₀ d a).submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det =
        d₀ * ∏ i : Fin (m + 1), d i := by
      rw [hsub₀, Matrix.det_diagonal]
      simp
    have hminor (k : Fin (m + 1)) :
        ((arrowheadMatrix d₀ d a).submatrix (Fin.succAbove 0) (Fin.succAbove k.succ)).det =
          (-1 : R) ^ (k : ℕ) * a k * ∏ j ∈ univ.erase k, d j := by
      let M := (arrowheadMatrix d₀ d a).submatrix (Fin.succAbove 0) (Fin.succAbove k.succ)
      have hsucc (r : Fin (m + 1)) (c : Fin m) :
          r.succ.succAbove c.succ = (r.succAbove c).succ := by
        ext
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *
        split_ifs <;> simp at * <;> omega
      have hcol : ∀ r : Fin (m + 1), M r 0 = a r := by
        intro r
        simp [M, Fin.succAbove_zero]
      have hrowk : ∀ c : Fin m, M k c.succ = 0 := by
        intro c
        simp only [M, submatrix_apply, Fin.succAbove_zero, hsucc, arrowheadMatrix_succ_succ]
        simp
      rw [Matrix.det_succ_row M k, Fin.sum_univ_succ]
      have hrest : ∑ c : Fin m, (-1 : R) ^ ((k : ℕ) + (c.succ : ℕ)) * M k c.succ *
          (M.submatrix k.succAbove c.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [hrowk c]
        simp
      rw [hrest, add_zero, hcol k]
      have hsubk : M.submatrix k.succAbove (0 : Fin (m + 1)).succAbove =
          Matrix.diagonal (fun j : Fin m ↦ d (k.succAbove j)) := by
        ext i j
        simp only [M, submatrix_apply, Fin.succAbove_zero, hsucc, arrowheadMatrix_succ_succ,
          Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Fin.succAbove_right_injective.ne hij]
      rw [hsubk, Matrix.det_diagonal]
      have hprod : ∏ j : Fin m, d (k.succAbove j) = ∏ j ∈ univ.erase k, d j := by
        refine Finset.prod_bij (fun (j : Fin m) _ ↦ k.succAbove j) ?_ ?_ ?_ ?_
        · intro j _
          exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne k j, Finset.mem_univ _⟩
        · intro x _ y _ h
          exact Fin.succAbove_right_injective h
        · intro x hx
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hx).1
          exact ⟨j, Finset.mem_univ j, rfl⟩
        · intro _ _
          rfl
      rw [hprod]
      simp
    change (-1 : R) ^ (0 : ℕ) * arrowheadMatrix d₀ d a 0 0 *
        ((arrowheadMatrix d₀ d a).submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det +
        ∑ i : Fin (m + 1), (-1 : R) ^ (i.succ : ℕ) * arrowheadMatrix d₀ d a 0 i.succ *
          ((arrowheadMatrix d₀ d a).submatrix (Fin.succAbove 0) (Fin.succAbove i.succ)).det =
      d₀ * ∏ i : Fin (m + 1), d i - ∑ i : Fin (m + 1), (∏ j ∈ univ.erase i, d j) * a i ^ 2
    rw [hterm₀]
    simp_rw [hminor]
    rw [sub_eq_add_neg, add_right_inj, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsign : (-1 : R) ^ (k.succ : ℕ) * (-1 : R) ^ (k : ℕ) = -1 := by
      rw [Fin.val_succ, pow_succ]
      calc
        ((-1 : R) ^ (k : ℕ) * -1) * (-1 : R) ^ (k : ℕ)
          = -(((-1 : R) ^ (k : ℕ)) ^ 2) := by ring
        _ = -(((-1 : R) ^ 2) ^ (k : ℕ)) := by rw [← pow_mul, mul_comm, pow_mul]
        _ = -1 := by norm_num
    calc
      (-1 : R) ^ (k.succ : ℕ) * arrowheadMatrix d₀ d a 0 k.succ *
          ((-1 : R) ^ (k : ℕ) * a k * ∏ j ∈ univ.erase k, d j)
        = ((-1 : R) ^ (k.succ : ℕ) * (-1 : R) ^ (k : ℕ)) *
            ((∏ j ∈ univ.erase k, d j) * a k ^ 2) := by
          simp only [arrowheadMatrix_zero_succ]
          ring
      _ = -((∏ j ∈ univ.erase k, d j) * a k ^ 2) := by
          rw [hsign, neg_one_mul]

/-! ### Section 2: Characteristic Polynomial `p_{λ, q}(μ)` and Secular Function `g(μ)` -/

noncomputable section

/-- Characteristic polynomial `p_{λ, q}(μ)` of the concentration-eigenvalue and chi-squared
arrowhead matrix (`\label{theorem:1}`):
`p_{λ, q}(μ) = (μ - ∑_{i=0}^m qᵢ) ∏_{i=1}^m (μ - λᵢ) - ∑_{i=1}^m λᵢ qᵢ ∏_{j ≠ i} (μ - λⱼ)`. -/
def arrowheadCharPoly {m : ℕ} (lam : Fin m → ℝ) (q : Fin (m + 1) → ℝ) (mu : ℝ) : ℝ :=
  (mu - ∑ i : Fin (m + 1), q i) * ∏ i : Fin m, (mu - lam i) -
    ∑ i : Fin m, lam i * q i.succ * ∏ j ∈ univ.erase i, (mu - lam j)

/-- For nonnegative `λ` and `q`, `p_{λ, q}(μ)` equals `det (μ • I - A)` for the symmetric
arrowhead matrix `A` with apex `∑_{i=0}^m qᵢ`, shaft `λᵢ`, and arms `√(λᵢ qᵢ)`. -/
theorem arrowheadCharPoly_eq_det_sub_arrowheadMatrix {m : ℕ}
    {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 ≤ q i) (mu : ℝ) :
    arrowheadCharPoly lam q mu =
      (mu • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
        arrowheadMatrix (∑ i, q i) lam (fun i ↦ √(lam i * q i.succ))).det := by
  have hmat :
      mu • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
        arrowheadMatrix (∑ i, q i) lam (fun i ↦ √(lam i * q i.succ)) =
      arrowheadMatrix (mu - ∑ i, q i) (fun i ↦ mu - lam i)
        (fun i ↦ -√(lam i * q i.succ)) := by
    ext i j
    refine Fin.cases ?_ (fun r ↦ ?_) i <;> refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp
    · simp [Matrix.one_apply_ne (Fin.succ_ne_zero k).symm]
    · simp [Matrix.one_apply_ne (Fin.succ_ne_zero r)]
    · by_cases hrk : r = k
      · subst hrk; simp
      · simp [hrk, Matrix.one_apply_ne (Fin.succ_inj.ne.mpr hrk)]
  rw [hmat, det_arrowheadMatrix]
  unfold arrowheadCharPoly
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnonneg : 0 ≤ lam i * q i.succ := mul_nonneg (hlam i) (hq i.succ)
  rw [neg_sq, Real.sq_sqrt hnonneg]
  ring

/-- The symmetric arrowhead matrix with apex `∑_{i=0}^m qᵢ`, shaft `λᵢ ≥ 0`, and arms `√(λᵢ qᵢ)`
is positive semidefinite, via `xᵀ A x = q₀ x₀² + ∑_{i=1}^m (√qᵢ x₀ + √λᵢ xᵢ)²`. -/
theorem arrowheadMatrix_posSemidef {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 ≤ q i) :
    (arrowheadMatrix (∑ i, q i) lam (fun i ↦ √(lam i * q i.succ))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨arrowheadMatrix_isHermitian _ _ _, fun x ↦ ?_⟩
  have hquad :
      star x ⬝ᵥ (arrowheadMatrix (∑ i, q i) lam (fun i ↦ √(lam i * q i.succ))).mulVec x =
        q 0 * x 0 ^ 2 + ∑ i : Fin m, (√(q i.succ) * x 0 + √(lam i) * x i.succ) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_succ, arrowheadMatrix_zero_zero,
      arrowheadMatrix_zero_succ, arrowheadMatrix_succ_zero, arrowheadMatrix_succ_succ]
    have hdiag (r : Fin m) :
        ∑ k : Fin m, (if r = k then lam r else 0) * x k.succ = lam r * x r.succ := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr
        simp [Ne.symm hkr]
      · intro hr
        exact absurd (Finset.mem_univ r) hr
    simp_rw [hdiag]
    have hsq (i : Fin m) :
        (√(q i.succ) * x 0 + √(lam i) * x i.succ) ^ 2 =
          q i.succ * x 0 ^ 2 + 2 * √(lam i * q i.succ) * x 0 * x i.succ +
            lam i * x i.succ ^ 2 := by
      rw [Real.sqrt_mul (hlam i)]
      have hqsq : √(q i.succ) ^ 2 = q i.succ := Real.sq_sqrt (hq i.succ)
      have hlamsq : √(lam i) ^ 2 = lam i := Real.sq_sqrt (hlam i)
      calc
        (√(q i.succ) * x 0 + √(lam i) * x i.succ) ^ 2
          = √(q i.succ) ^ 2 * x 0 ^ 2 + 2 * (√(lam i) * √(q i.succ)) * x 0 * x i.succ +
              √(lam i) ^ 2 * x i.succ ^ 2 := by ring
        _ = q i.succ * x 0 ^ 2 + 2 * (√(lam i) * √(q i.succ)) * x 0 * x i.succ +
              lam i * x i.succ ^ 2 := by rw [hqsq, hlamsq]
    have hsum_lhs :
        ∑ x_1 : Fin m, x x_1.succ * (√(lam x_1 * q x_1.succ) * x 0 + lam x_1 * x x_1.succ) =
          (∑ x_1 : Fin m, √(lam x_1 * q x_1.succ) * x x_1.succ) * x 0 +
            ∑ x_1 : Fin m, lam x_1 * x x_1.succ ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hsq, add_assoc, Finset.sum_add_distrib]
    have hsum1 : ∑ i : Fin m, q i.succ * x 0 ^ 2 = (∑ i : Fin m, q i.succ) * x 0 ^ 2 :=
      (Finset.sum_mul _ _ _).symm
    have hsum2 : ∑ i : Fin m, 2 * √(lam i * q i.succ) * x 0 * x i.succ =
        (∑ i : Fin m, √(lam i * q i.succ) * x i.succ) * (2 * x 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_lhs, mul_add, hsum1, hsum2]
    ring
  rw [hquad]
  exact add_nonneg (mul_nonneg (hq 0) (sq_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- **Eigenvalue interlacing (`§3`, `main.tex:271`).** The decreasingly ordered eigenvalues
`μ₀ ≥ μ₁ ≥ … ≥ μₘ` of the symmetric arrowhead matrix interlace the decreasingly ordered
shaft entries `λ`: `μ_{i+1} ≤ λᵢ ≤ μᵢ`. -/
theorem arrowhead_eigenvalue_interlacing {m : ℕ} (d₀ : ℝ) (d a : Fin m → ℝ) (i : Fin m) :
    (arrowheadMatrix_isHermitian d₀ d a).eigenvalues₀
        (Fin.cast (Fintype.card_fin (m + 1)).symm (Fin.succ i)) ≤
      (Matrix.isHermitian_diagonal d).eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm i) ∧
    (Matrix.isHermitian_diagonal d).eigenvalues₀
        (Fin.cast (Fintype.card_fin m).symm i) ≤
      (arrowheadMatrix_isHermitian d₀ d a).eigenvalues₀
        (Fin.cast (Fintype.card_fin (m + 1)).symm (Fin.castSucc i)) := by
  let f : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
  have hsub : (arrowheadMatrix d₀ d a).submatrix f f = Matrix.diagonal d := by
    ext r c
    simp [f, Matrix.diagonal]
  have hup := (arrowheadMatrix_isHermitian d₀ d a).eigenvalues₀_submatrix_le f
    (Fin.cast (Fintype.card_fin m).symm i)
  have hlo := (arrowheadMatrix_isHermitian d₀ d a).eigenvalues₀_le_eigenvalues₀_submatrix f
    (Fin.cast (Fintype.card_fin m).symm i)
  simp only [hsub] at hup hlo
  refine ⟨?_, ?_⟩
  · convert hlo using 2
    ext
    simp
  · convert hup using 2
    ext
    simp

/-- Secular rational function (`main.tex:246, 274`):
`g(μ) = (μ - ∑_{i=0}^m qᵢ) - ∑_{i=1}^m λᵢ qᵢ / (μ - λᵢ)`. -/
def secularFun {m : ℕ} (lam : Fin m → ℝ) (q : Fin (m + 1) → ℝ) (mu : ℝ) : ℝ :=
  (mu - ∑ i : Fin (m + 1), q i) - ∑ i : Fin m, (lam i * q i.succ) / (mu - lam i)

/-- Derivative of the secular rational function (`main.tex:275`):
`g'(μ) = 1 + ∑_{i=1}^m λᵢ qᵢ / (μ - λᵢ)²`. -/
def secularFunDeriv {m : ℕ} (lam : Fin m → ℝ) (q : Fin (m + 1) → ℝ) (mu : ℝ) : ℝ :=
  1 + ∑ i : Fin m, (lam i * q i.succ) / (mu - lam i) ^ 2

/-- Identity `p_{λ, q}(μ) = g(μ) * ∏_{i=1}^m (μ - λᵢ)` away from the poles `λᵢ` (`main.tex:246`). -/
theorem arrowheadCharPoly_eq_secularFun_mul_prod {m : ℕ}
    (lam : Fin m → ℝ) (q : Fin (m + 1) → ℝ) {mu : ℝ} (hne : ∀ i, mu ≠ lam i) :
    arrowheadCharPoly lam q mu = secularFun lam q mu * ∏ i : Fin m, (mu - lam i) := by
  unfold arrowheadCharPoly secularFun
  have hsum_eq :
      (∑ i : Fin m, lam i * q i.succ * ∏ j ∈ univ.erase i, (mu - lam j)) =
        ∑ i : Fin m, ((lam i * q i.succ) / (mu - lam i)) * ∏ j : Fin m, (mu - lam j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hprod : ∏ j : Fin m, (mu - lam j) = (mu - lam i) * ∏ j ∈ univ.erase i, (mu - lam j) :=
      (Finset.mul_prod_erase univ (fun j ↦ mu - lam j) (Finset.mem_univ i)).symm
    rw [hprod, div_mul_eq_mul_div, mul_div_assoc,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hne i))]
  rw [hsum_eq, ← Finset.sum_mul, ← sub_mul]

theorem secularFun_zero {m : ℕ} (lam : Fin m → ℝ) (q : Fin (m + 1) → ℝ)
    (hne : ∀ i, lam i ≠ 0) :
    secularFun lam q 0 = -q 0 := by
  unfold secularFun
  rw [Fin.sum_univ_succ]
  have hdiv (i : Fin m) : lam i * q i.succ / (0 - lam i) = -q i.succ := by
    rw [zero_sub, div_neg, mul_div_cancel_left₀ _ (hne i)]
  simp_rw [hdiv, Finset.sum_neg_distrib]
  ring

theorem secularFun_zero_le {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hq : ∀ i, 0 ≤ q i) :
    secularFun lam q 0 ≤ 0 := by
  unfold secularFun
  rw [Fin.sum_univ_succ]
  have hterm (i : Fin m) : 0 ≤ q i.succ + lam i * q i.succ / (0 - lam i) := by
    by_cases hi : lam i = 0
    · simp [hi, hq i.succ]
    · rw [zero_sub, div_neg, mul_div_cancel_left₀ _ hi]
      linarith
  have hsum : 0 ≤ ∑ i : Fin m, (q i.succ + lam i * q i.succ / (0 - lam i)) :=
    Finset.sum_nonneg fun i _ ↦ hterm i
  rw [Finset.sum_add_distrib] at hsum
  linarith [hq 0]

theorem secularFun_qZero {m : ℕ} (lam : Fin m → ℝ) (q : Fin (m + 1) → ℝ)
    (hne : ∀ i, q 0 ≠ lam i) :
    secularFun lam q (q 0) =
      ∑ i : Fin m, (q i.succ * q 0) / (lam i - q 0) := by
  unfold secularFun
  rw [Fin.sum_univ_succ]
  have h1 : q 0 - (q 0 + ∑ i : Fin m, q i.succ) - ∑ i : Fin m, lam i * q i.succ / (q 0 - lam i) =
      ∑ i : Fin m, (-q i.succ - lam i * q i.succ / (q 0 - lam i)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne1 : q 0 - lam i ≠ 0 := sub_ne_zero.mpr (hne i)
  have hne2 : lam i - q 0 ≠ 0 := sub_ne_zero.mpr (hne i).symm
  field_simp [hne1, hne2]
  ring

theorem hasDerivAt_secularFun {m : ℕ} (lam : Fin m → ℝ) (q : Fin (m + 1) → ℝ)
    {mu : ℝ} (hne : ∀ i, mu ≠ lam i) :
    HasDerivAt (secularFun lam q) (secularFunDeriv lam q mu) mu := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x - ∑ i : Fin (m + 1), q i) 1 mu :=
    (hasDerivAt_id mu).sub_const _
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ i : Fin m, (lam i * q i.succ) / (x - lam i))
      (∑ i : Fin m, -((lam i * q i.succ) / (mu - lam i) ^ 2)) mu := by
    induction (univ : Finset (Fin m)) using Finset.induction_on with
    | empty =>
      simpa using hasDerivAt_const mu (0 : ℝ)
    | insert i s hi ih =>
      have hsub : HasDerivAt (fun x : ℝ ↦ x - lam i) 1 mu := (hasDerivAt_id mu).sub_const _
      have hinv := hsub.inv (sub_ne_zero.mpr (hne i))
      have hmul : HasDerivAt (fun x : ℝ ↦ (lam i * q i.succ) / (x - lam i))
          (-((lam i * q i.succ) / (mu - lam i) ^ 2)) mu := by
        convert hinv.const_mul (lam i * q i.succ) using 1
        · ext x; simp [div_eq_mul_inv]
        · ring
      have hsum_ins :
          (fun x : ℝ ↦ ∑ j ∈ insert i s, (lam j * q j.succ) / (x - lam j)) =
            fun x : ℝ ↦ (lam i * q i.succ) / (x - lam i) +
              ∑ j ∈ s, (lam j * q j.succ) / (x - lam j) := by
        ext x
        exact Finset.sum_insert hi
      rw [hsum_ins, Finset.sum_insert hi]
      exact hmul.add ih
  have hdiff : HasDerivAt
      (fun x : ℝ ↦ (x - ∑ i : Fin (m + 1), q i) -
        ∑ i : Fin m, (lam i * q i.succ) / (x - lam i))
      (1 - ∑ i : Fin m, -((lam i * q i.succ) / (mu - lam i) ^ 2)) mu := hlin.sub hsum
  convert hdiff using 1
  · ext x
    simp [secularFun, sub_eq_add_neg]
  · simp [secularFunDeriv, sub_eq_add_neg]

theorem secularFunDeriv_pos {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 ≤ q i) (mu : ℝ) :
    0 < secularFunDeriv lam q mu := by
  unfold secularFunDeriv
  have hnonneg : 0 ≤ ∑ i : Fin m, (lam i * q i.succ) / (mu - lam i) ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact div_nonneg (mul_nonneg (hlam i) (hq i.succ)) (sq_nonneg _)
  linarith

theorem continuousOn_secularFun {m : ℕ} {lam : Fin m → ℝ} (q : Fin (m + 1) → ℝ)
    (hmono : Monotone lam) (hm : 0 < m) :
    ContinuousOn (secularFun lam q) (Iio (lam ⟨0, hm⟩)) := by
  unfold secularFun
  refine ContinuousOn.sub ((continuous_id.sub continuous_const).continuousOn) ?_
  induction (univ : Finset (Fin m)) using Finset.induction_on with
  | empty =>
    simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) _)
  | insert i s hi ih =>
    have hterm : ContinuousOn (fun x : ℝ ↦ (lam i * q i.succ) / (x - lam i))
        (Iio (lam ⟨0, hm⟩)) := by
      refine ContinuousOn.div continuousOn_const
        (continuous_id.sub continuous_const).continuousOn ?_
      intro x hx
      have hle : lam ⟨0, hm⟩ ≤ lam i := hmono (Fin.le_def.mpr (Nat.zero_le _))
      linarith [mem_Iio.mp hx]
    have hsum_ins :
        (fun x : ℝ ↦ ∑ j ∈ insert i s, (lam j * q j.succ) / (x - lam j)) =
          fun x : ℝ ↦ (lam i * q i.succ) / (x - lam i) +
            ∑ j ∈ s, (lam j * q j.succ) / (x - lam j) := by
      ext x
      exact Finset.sum_insert hi
    rw [hsum_ins]
    exact hterm.add ih

theorem strictMonoOn_secularFun {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 ≤ q i) (hmono : Monotone lam) (hm : 0 < m) :
    StrictMonoOn (secularFun lam q) (Iio (lam ⟨0, hm⟩)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio _) (continuousOn_secularFun q hmono hm) ?_
  intro x hx
  rw [interior_Iio] at hx
  have hne : ∀ i : Fin m, x ≠ lam i := fun i ↦ by
    have hle : lam ⟨0, hm⟩ ≤ lam i := hmono (Fin.le_def.mpr (Nat.zero_le _))
    linarith [mem_Iio.mp hx]
  rw [(hasDerivAt_secularFun lam q hne).deriv]
  exact secularFunDeriv_pos hlam hq x

/-- Pole limit `lim_{μ ↗ λ₀} g(μ) = +∞` when `λ₀ > 0` and `q₁ > 0` (`main.tex:277`). -/
theorem tendsto_secularFun_atTop {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 ≤ q i) (hmono : Monotone lam) (hm : 0 < m)
    (hpos : 0 < lam ⟨0, hm⟩ * q ⟨1, Nat.succ_lt_succ hm⟩) :
    Tendsto (secularFun lam q) (𝓝[<] (lam ⟨0, hm⟩)) atTop := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hdecomp : ∀ x ∈ Iio (lam i₀),
      secularFun lam q x =
        (x - ∑ i : Fin (m + 1), q i) +
          (lam i₀ * q i₀.succ) / (lam i₀ - x) +
          ∑ i ∈ univ.erase i₀, (lam i * q i.succ) / (lam i - x) := by
    intro x _
    unfold secularFun
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i₀)]
    have h0 : -((lam i₀ * q i₀.succ) / (x - lam i₀)) =
        (lam i₀ * q i₀.succ) / (lam i₀ - x) := by
      rw [← div_neg, neg_sub]
    have hrest :
        -(∑ i ∈ univ.erase i₀, (lam i * q i.succ) / (x - lam i)) =
          ∑ i ∈ univ.erase i₀, (lam i * q i.succ) / (lam i - x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← div_neg, neg_sub]
    linarith
  have h1 : Tendsto (fun x ↦ x - ∑ i : Fin (m + 1), q i) (𝓝[<] (lam i₀))
      (𝓝 (lam i₀ - ∑ i : Fin (m + 1), q i)) :=
    (continuous_id.sub continuous_const).continuousWithinAt
  have hsub_pos : Tendsto (fun x ↦ lam i₀ - x) (𝓝[<] (lam i₀)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Tendsto (fun x ↦ lam i₀ - x) (𝓝[<] (lam i₀)) (𝓝 (lam i₀ - lam i₀)) :=
        (continuous_const.sub continuous_id).continuousWithinAt
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp [mem_Iio.mp hx]
  have h2 : Tendsto (fun x ↦ (lam i₀ * q i₀.succ) / (lam i₀ - x)) (𝓝[<] (lam i₀)) atTop := by
    simp_rw [div_eq_mul_inv]
    exact Tendsto.const_mul_atTop hpos (tendsto_inv_nhdsGT_zero.comp hsub_pos)
  have h12 : Tendsto (fun x ↦ (x - ∑ i : Fin (m + 1), q i) +
      (lam i₀ * q i₀.succ) / (lam i₀ - x)) (𝓝[<] (lam i₀)) atTop :=
    h1.add_atTop h2
  refine tendsto_atTop_mono' (𝓝[<] (lam i₀)) ?_ h12
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [hdecomp x hx]
  have htail : 0 ≤ ∑ i ∈ univ.erase i₀, (lam i * q i.succ) / (lam i - x) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hle : lam i₀ ≤ lam i := hmono (Fin.le_def.mpr (Nat.zero_le _))
    exact div_nonneg (mul_nonneg (hlam i) (hq i.succ)) (by linarith [mem_Iio.mp hx])
  linarith

/-! ### Section 3: Smallest Root `μ_min(λ, q)` and Closed Forms / Bounds -/

/-- Smallest nonnegative root `μ_min(λ, q)` of `p_{λ, q}(μ)` in `[0, λ₀]` (`\label{theorem:1}`).
Defined via the supremum of `{μ ∈ [0, λ₀) | g_{λ, q}(μ) ≤ 0}` when `0 < λ₀`, and `0` when
`λ₀ ≤ 0` or `m = 0`. -/
def muMin {m : ℕ} (lam : Fin m → ℝ) (q : Fin (m + 1) → ℝ) : ℝ :=
  if hm : 0 < m then
    if 0 < lam ⟨0, hm⟩ then
      sSup {mu : ℝ | 0 ≤ mu ∧ mu < lam ⟨0, hm⟩ ∧ secularFun lam q mu ≤ 0}
    else 0
  else 0

private lemma muMin_set_nonempty {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hm : 0 < m) (hpos : 0 < lam ⟨0, hm⟩) :
    {mu : ℝ | 0 ≤ mu ∧ mu < lam ⟨0, hm⟩ ∧ secularFun lam q mu ≤ 0}.Nonempty :=
  ⟨0, le_rfl, hpos, secularFun_zero_le hq⟩

private lemma muMin_set_bddAbove {m : ℕ} (lam : Fin m → ℝ) (q : Fin (m + 1) → ℝ) (hm : 0 < m) :
    BddAbove {mu : ℝ | 0 ≤ mu ∧ mu < lam ⟨0, hm⟩ ∧ secularFun lam q mu ≤ 0} :=
  ⟨lam ⟨0, hm⟩, fun _ h ↦ h.2.1.le⟩

/-- `0 ≤ μ_min(λ, q)` for all nonnegative `λ` and `q` (`\label{theorem:1}`). -/
theorem muMin_nonneg {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hq : ∀ i, 0 ≤ q i) :
    0 ≤ muMin lam q := by
  unfold muMin
  split_ifs with hm hpos
  · exact le_csSup (muMin_set_bddAbove lam q hm)
      ⟨le_rfl, hpos, secularFun_zero_le hq⟩
  · exact le_rfl
  · exact le_rfl

/-- `μ_min(λ, q) ≤ λ₀` whenever `0 < m` and `λ, q ≥ 0` (`\label{theorem:1}`). -/
theorem muMin_le_lamZero {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 ≤ q i) (hm : 0 < m) :
    muMin lam q ≤ lam ⟨0, hm⟩ := by
  simp only [muMin, hm, ↓reduceDIte]
  split_ifs with hpos
  · exact csSup_le (muMin_set_nonempty hq hm hpos) fun _ h ↦ h.2.1.le
  · exact hlam ⟨0, hm⟩

/-- `μ_min(λ, q) ≤ q₀` whenever `0 < m`, `λ` is monotone nonnegative, and `q ≥ 0`
(`\label{theorem:1}`). -/
theorem muMin_le_qZero {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hmono : Monotone lam) (hm : 0 < m) :
    muMin lam q ≤ q 0 := by
  simp only [muMin, hm, ↓reduceDIte]
  split_ifs with hpos
  · refine csSup_le (muMin_set_nonempty hq hm hpos) fun mu hmu ↦ ?_
    have hg := hmu.2.2
    unfold secularFun at hg
    rw [Fin.sum_univ_succ] at hg
    have htail : ∑ i : Fin m, (q i.succ + (lam i * q i.succ) / (mu - lam i)) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      have hle : lam ⟨0, hm⟩ ≤ lam i := hmono (Fin.le_def.mpr (Nat.zero_le _))
      have hdiv : (lam i * q i.succ) / (mu - lam i) = -((lam i * q i.succ) / (lam i - mu)) := by
        rw [← div_neg, neg_sub]
      rw [hdiv]
      have hge_q : q i.succ ≤ (lam i * q i.succ) / (lam i - mu) := by
        rw [le_div_iff₀ (by linarith [hmu.2.1])]
        have hmul : q i.succ * (lam i - mu) ≤ q i.succ * lam i :=
          mul_le_mul_of_nonneg_left (by linarith [hmu.1]) (hq i.succ)
        exact hmul.trans_eq (mul_comm _ _)
      linarith
    have hsum_combine :
        (∑ i : Fin m, q i.succ) + ∑ i : Fin m, (lam i * q i.succ) / (mu - lam i) =
          ∑ i : Fin m, (q i.succ + (lam i * q i.succ) / (mu - lam i)) :=
      Finset.sum_add_distrib.symm
    have hrewrite :
        mu - (q 0 + ∑ i : Fin m, q i.succ) - ∑ i : Fin m, (lam i * q i.succ) / (mu - lam i) =
          (mu - q 0) - ∑ i : Fin m, (q i.succ + (lam i * q i.succ) / (mu - lam i)) := by
      rw [← hsum_combine]
      ring
    rw [hrewrite] at hg
    exact sub_nonpos.mp (by linarith [hg, htail])
  · exact hq 0

/-- `0 ≤ μ_min(λ, q) ≤ min λ₀ q₀` (`\label{theorem:1}`, `main.tex:97`). -/
theorem muMin_le_min {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 ≤ q i) (hmono : Monotone lam) (hm : 0 < m) :
    muMin lam q ≤ min (lam ⟨0, hm⟩) (q 0) :=
  le_min (muMin_le_lamZero hlam hq hm) (muMin_le_qZero hq hmono hm)

/-- Characterization `μ_min(λ, q) ≤ t ↔ 0 ≤ t ∧ (λ₀ ≤ t ∨ 0 ≤ g_{λ, q}(t))` for `t : ℝ`. -/
theorem muMin_le_iff {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 ≤ q i) (hmono : Monotone lam) (hm : 0 < m) (t : ℝ) :
    muMin lam q ≤ t ↔ 0 ≤ t ∧ (lam ⟨0, hm⟩ ≤ t ∨ 0 ≤ secularFun lam q t) := by
  let S := {mu : ℝ | 0 ≤ mu ∧ mu < lam ⟨0, hm⟩ ∧ secularFun lam q mu ≤ 0}
  constructor
  · intro ht
    refine ⟨(muMin_nonneg hq).trans ht, ?_⟩
    by_cases hlt : t < lam ⟨0, hm⟩
    · right
      by_contra hneg
      push Not at hneg
      have ht_mem : t ∈ S := ⟨(muMin_nonneg hq).trans ht, hlt, hneg.le⟩
      have hpos : 0 < lam ⟨0, hm⟩ := ((muMin_nonneg hq).trans ht).trans_lt hlt
      have hcont := (continuousOn_secularFun q hmono hm).continuousAt (Iio_mem_nhds hlt)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ((-secularFun lam q t) / 2)
        (by linarith)
      let t' := min (t + δ / 2) ((t + lam ⟨0, hm⟩) / 2)
      have htt' : t < t' := lt_min (by linarith) (by linarith)
      have ht'lam : t' < lam ⟨0, hm⟩ := (min_le_right _ _).trans_lt (by linarith)
      have hdist : dist t' t < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htt')]
        have : t' ≤ t + δ / 2 := min_le_left _ _
        linarith
      have hval := hδ hdist
      rw [Real.dist_eq] at hval
      have hg_t' : secularFun lam q t' ≤ 0 := by
        have := (abs_lt.mp hval).2
        linarith
      have ht'_mem : t' ∈ S := ⟨((muMin_nonneg hq).trans ht).trans htt'.le, ht'lam, hg_t'⟩
      have ht'_le : t' ≤ muMin lam q := by
        simp only [muMin, hm, hpos, ↓reduceDIte, ↓reduceIte]
        exact le_csSup (muMin_set_bddAbove lam q hm) ht'_mem
      linarith
    · left
      exact not_lt.mp hlt
  · rintro ⟨ht0, hcase⟩
    rcases hcase with hlam_le | hg_nonneg
    · exact (muMin_le_lamZero hlam hq hm).trans hlam_le
    · simp only [muMin, hm, ↓reduceDIte]
      split_ifs with hpos
      · refine csSup_le (muMin_set_nonempty hq hm hpos) fun mu hmu ↦ ?_
        by_contra hgt
        push Not at hgt
        have hlt_strict := (strictMonoOn_secularFun hlam hq hmono hm)
          (mem_Iio.mpr (hgt.trans hmu.2.1)) (mem_Iio.mpr hmu.2.1) hgt
        linarith [hmu.2.2]
      · exact ht0

/-- When `μ_min(λ, q) < λ₀`, `μ_min(λ, q)` is a zero of `g_{λ, q}` (`main.tex:278`). -/
theorem secularFun_muMin {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 ≤ q i) (hmono : Monotone lam) (hm : 0 < m)
    (hlt : muMin lam q < lam ⟨0, hm⟩) :
    secularFun lam q (muMin lam q) = 0 := by
  have hge : 0 ≤ secularFun lam q (muMin lam q) := by
    have := (muMin_le_iff hlam hq hmono hm (muMin lam q)).mp le_rfl
    rcases this.2 with h1 | h2
    · linarith
    · exact h2
  have hle : secularFun lam q (muMin lam q) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hcont := (continuousOn_secularFun q hmono hm).continuousAt (Iio_mem_nhds hlt)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (secularFun lam q (muMin lam q) / 2)
      (half_pos hpos)
    by_cases h0 : muMin lam q = 0
    · rw [h0] at hpos
      linarith [secularFun_zero_le (lam := lam) hq]
    · have hmu_pos : 0 < muMin lam q := (muMin_nonneg hq).lt_of_ne' h0
      let t := max 0 (muMin lam q - δ / 2)
      have ht_lt : t < muMin lam q := max_lt hmu_pos (by linarith)
      have hdist : dist t (muMin lam q) < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
        have : muMin lam q - δ / 2 ≤ t := le_max_right _ _
        linarith
      have hval := hδ hdist
      rw [Real.dist_eq] at hval
      have hg_t : 0 ≤ secularFun lam q t := by
        have := (abs_lt.mp hval).1
        linarith
      have hle_t := (muMin_le_iff hlam hq hmono hm t).mpr ⟨le_max_left _ _, Or.inr hg_t⟩
      linarith
  exact le_antisymm hle hge

/-- `μ_min(λ, q)` is always a root of `p_{λ, q}(μ)` (`\label{theorem:1}`, `main.tex:93`). -/
theorem arrowheadCharPoly_muMin {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 ≤ q i) (hmono : Monotone lam) (hm : 0 < m) :
    arrowheadCharPoly lam q (muMin lam q) = 0 := by
  by_cases hlt : muMin lam q < lam ⟨0, hm⟩
  · have hne : ∀ i : Fin m, muMin lam q ≠ lam i := fun i ↦ by
      have hle : lam ⟨0, hm⟩ ≤ lam i := hmono (Fin.le_def.mpr (Nat.zero_le _))
      linarith
    rw [arrowheadCharPoly_eq_secularFun_mul_prod lam q hne,
      secularFun_muMin hlam hq hmono hm hlt, zero_mul]
  · have heq : muMin lam q = lam ⟨0, hm⟩ :=
      le_antisymm (muMin_le_lamZero hlam hq hm) (not_lt.mp hlt)
    rw [heq]
    unfold arrowheadCharPoly
    have hprod0 : ∏ i : Fin m, (lam ⟨0, hm⟩ - lam i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) (sub_self _)
    rw [hprod0, mul_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = ⟨0, hm⟩
    · subst hi
      by_cases hlam0 : lam ⟨0, hm⟩ = 0
      · simp [hlam0]
      · have hpos : 0 < lam ⟨0, hm⟩ := (hlam ⟨0, hm⟩).lt_of_ne' hlam0
        by_cases hq1 : q ⟨1, Nat.succ_lt_succ hm⟩ = 0
        · simp [hq1]
        · exfalso
          have hq1_pos : 0 < q ⟨1, Nat.succ_lt_succ hm⟩ := (hq _).lt_of_ne' hq1
          have ht := tendsto_secularFun_atTop hlam hq hmono hm (mul_pos hpos hq1_pos)
          have hev := ((tendsto_atTop.mp ht 1).and (nhdsWithin_le_nhds (Ioi_mem_nhds hpos))).and
            self_mem_nhdsWithin
          obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := hev.exists
          have hle_x := (muMin_le_iff hlam hq hmono hm x).mpr
            ⟨(mem_Ioi.mp hx2).le, Or.inr (by linarith)⟩
          linarith [mem_Iio.mp hx3]
    · have hmem : (⟨0, hm⟩ : Fin m) ∈ univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hi, mem_univ _⟩
      have hprod_erase : ∏ j ∈ univ.erase i, (lam ⟨0, hm⟩ - lam j) = 0 :=
        Finset.prod_eq_zero hmem (sub_self _)
      simp [hprod_erase]

/-- Uniqueness of the root of `g_{λ, q}` in `(-∞, λ₀)`. -/
theorem eq_muMin_of_secularFun_eq_zero {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 ≤ q i) (hmono : Monotone lam) (hm : 0 < m)
    {mu : ℝ} (hmu0 : 0 ≤ mu) (hmulam : mu < lam ⟨0, hm⟩) (hg : secularFun lam q mu = 0) :
    mu = muMin lam q := by
  have h1 : muMin lam q ≤ mu := (muMin_le_iff hlam hq hmono hm mu).mpr ⟨hmu0, Or.inr hg.ge⟩
  have hlt : muMin lam q < lam ⟨0, hm⟩ := h1.trans_lt hmulam
  have hg2 := secularFun_muMin hlam hq hmono hm hlt
  exact (strictMonoOn_secularFun hlam hq hmono hm).injOn (mem_Iio.mpr hmulam) (mem_Iio.mpr hlt)
    (hg.trans hg2.symm)

/-! ### Section 4: Moreira (`m = 1`, `\label{cor:1}`) and Kleibergen (`\label{cor:2}`) Bounds -/

/-- Moreira (2003) / Kleibergen (2007) quadratic root
`μ_-(λ₁, q₀, s) = (1/2) (q₀ + s + λ₁ - √((q₀ + s + λ₁)² - 4 q₀ λ₁))`
(`\label{cor:1}`, `\label{cor:2}`). -/
def moreiraRootMinus (lam1 q0 s : ℝ) : ℝ :=
  (q0 + s + lam1 - √((q0 + s + lam1) ^ 2 - 4 * q0 * lam1)) / 2

theorem moreiraRootMinus_nonneg {lam1 q0 s : ℝ} (hlam : 0 ≤ lam1) (hq0 : 0 ≤ q0) (hs : 0 ≤ s) :
    0 ≤ moreiraRootMinus lam1 q0 s := by
  unfold moreiraRootMinus
  have hdisc : (q0 + s + lam1) ^ 2 - 4 * q0 * lam1 ≤ (q0 + s + lam1) ^ 2 := by nlinarith
  have hsqrt : √((q0 + s + lam1) ^ 2 - 4 * q0 * lam1) ≤ q0 + s + lam1 :=
    (Real.sqrt_le_sqrt hdisc).trans_eq (Real.sqrt_sq (by linarith))
  linarith

theorem moreiraRootMinus_le_min {lam1 q0 s : ℝ} (hlam : 0 ≤ lam1) (hq0 : 0 ≤ q0) (hs : 0 ≤ s) :
    moreiraRootMinus lam1 q0 s ≤ min lam1 q0 := by
  unfold moreiraRootMinus
  have hdisc_nonneg : 0 ≤ (q0 + s + lam1) ^ 2 - 4 * q0 * lam1 := by
    nlinarith [sq_nonneg (q0 - lam1), sq_nonneg s]
  refine le_min ?_ ?_
  · have h1 : (q0 + s - lam1) ^ 2 ≤ (q0 + s + lam1) ^ 2 - 4 * q0 * lam1 := by nlinarith
    have h2 : |q0 + s - lam1| ≤ √((q0 + s + lam1) ^ 2 - 4 * q0 * lam1) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h1
    linarith [(abs_le.mp h2).2]
  · have h1 : (s + lam1 - q0) ^ 2 ≤ (q0 + s + lam1) ^ 2 - 4 * q0 * lam1 := by nlinarith
    have h2 : |s + lam1 - q0| ≤ √((q0 + s + lam1) ^ 2 - 4 * q0 * lam1) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h1
    linarith [(abs_le.mp h2).2]

/-- Quadratic identity satisfied by `moreiraRootMinus`:
`(μ_- - q₀ - s)(μ_- - λ₁) - λ₁ s = 0`. -/
theorem moreiraRootMinus_quad_eq {lam1 q0 s : ℝ} (hlam : 0 ≤ lam1) (hq0 : 0 ≤ q0) (hs : 0 ≤ s) :
    (moreiraRootMinus lam1 q0 s - q0 - s) * (moreiraRootMinus lam1 q0 s - lam1) -
      lam1 * s = 0 := by
  unfold moreiraRootMinus
  have hdisc_nonneg : 0 ≤ (q0 + s + lam1) ^ 2 - 4 * q0 * lam1 := by
    nlinarith [sq_nonneg (q0 - lam1), sq_nonneg s]
  have hsq : √((q0 + s + lam1) ^ 2 - 4 * q0 * lam1) ^ 2 =
      (q0 + s + lam1) ^ 2 - 4 * q0 * lam1 := Real.sq_sqrt hdisc_nonneg
  calc
    ((q0 + s + lam1 - √((q0 + s + lam1) ^ 2 - 4 * q0 * lam1)) / 2 - q0 - s) *
        ((q0 + s + lam1 - √((q0 + s + lam1) ^ 2 - 4 * q0 * lam1)) / 2 - lam1) - lam1 * s
      = (√((q0 + s + lam1) ^ 2 - 4 * q0 * lam1) ^ 2 -
          ((q0 + s + lam1) ^ 2 - 4 * q0 * lam1)) / 4 := by ring
    _ = 0 := by rw [hsq]; ring

/-- Closed form for `m = 1` (`\label{cor:1}`, `main.tex:219-220`):
`μ_min(λ₁, q₀, q₁) = (1/2) (q₀ + q₁ + λ₁ - √((q₀ + q₁ + λ₁)² - 4 q₀ λ₁))`. -/
theorem muMin_finOne_eq_moreiraRootMinus {lam : Fin 1 → ℝ} {q : Fin 2 → ℝ}
    (hlam : 0 ≤ lam 0) (hq : ∀ i, 0 ≤ q i) :
    muMin lam q = moreiraRootMinus (lam 0) (q 0) (q 1) := by
  have hlam' : ∀ i : Fin 1, 0 ≤ lam i := fun i ↦ by fin_cases i; exact hlam
  have hmono : Monotone lam := fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl
  by_cases hlt : moreiraRootMinus (lam 0) (q 0) (q 1) < lam 0
  · refine (eq_muMin_of_secularFun_eq_zero hlam' hq hmono Nat.one_pos
      (moreiraRootMinus_nonneg hlam (hq 0) (hq 1)) hlt ?_).symm
    have hne : ∀ i : Fin 1, moreiraRootMinus (lam 0) (q 0) (q 1) ≠ lam i := fun i ↦ by
      fin_cases i; exact hlt.ne
    have hpoly : arrowheadCharPoly lam q (moreiraRootMinus (lam 0) (q 0) (q 1)) = 0 := by
      unfold arrowheadCharPoly
      rw [Fin.sum_univ_two, Fin.prod_univ_one]
      simp only [Fin.succ_zero_eq_one, Finset.univ_unique, Fin.default_eq_zero,
        Finset.erase_singleton, Finset.prod_empty, mul_one, Finset.sum_singleton]
      have hq_eq := moreiraRootMinus_quad_eq hlam (hq 0) (hq 1)
      linarith
    rw [arrowheadCharPoly_eq_secularFun_mul_prod lam q hne] at hpoly
    have hprod_ne : ∏ i : Fin 1, (moreiraRootMinus (lam 0) (q 0) (q 1) - lam i) ≠ 0 := by
      simp only [Fin.prod_univ_one]
      exact sub_ne_zero.mpr hlt.ne
    exact (mul_eq_zero.mp hpoly).resolve_right hprod_ne
  · have heq : moreiraRootMinus (lam 0) (q 0) (q 1) = lam 0 :=
      le_antisymm ((moreiraRootMinus_le_min hlam (hq 0) (hq 1)).trans (min_le_left _ _))
        (not_lt.mp hlt)
    have hq_eq := moreiraRootMinus_quad_eq hlam (hq 0) (hq 1)
    rw [heq] at hq_eq
    have hprod0 : lam 0 * q 1 = 0 := by linarith
    rcases mul_eq_zero.mp hprod0 with hlam0 | hq10
    · rw [heq, hlam0]
      exact le_antisymm ((muMin_le_lamZero hlam' hq Nat.one_pos).trans_eq hlam0)
        (muMin_nonneg hq)
    · have hlam_le_q0 : lam 0 ≤ q 0 := by
        have := (moreiraRootMinus_le_min hlam (hq 0) (hq 1)).trans (min_le_right _ _)
        linarith
      rw [heq]
      refine le_antisymm (muMin_le_lamZero hlam' hq Nat.one_pos) ?_
      by_contra hlt_mu
      push Not at hlt_mu
      have hg := secularFun_muMin hlam' hq hmono Nat.one_pos hlt_mu
      unfold secularFun at hg
      rw [Fin.sum_univ_two] at hg
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one,
        Finset.sum_singleton, hq10, mul_zero, zero_div, sub_zero] at hg
      linarith

/-- Explicit formula for `∑_{i=0}^1 qᵢ - μ_min` for `m = 1` (`\label{cor:1}`, `main.tex:214`). -/
theorem sum_sub_muMin_finOne_eq {lam : Fin 1 → ℝ} {q : Fin 2 → ℝ}
    (hlam : 0 ≤ lam 0) (hq : ∀ i, 0 ≤ q i) :
    (∑ i : Fin 2, q i) - muMin lam q =
      (q 0 + q 1 - lam 0 + √((q 0 + q 1 + lam 0) ^ 2 - 4 * q 0 * lam 0)) / 2 := by
  rw [muMin_finOne_eq_moreiraRootMinus hlam hq]
  unfold moreiraRootMinus
  rw [Fin.sum_univ_two]
  ring

/-- Kleibergen equal-eigenvalue secular function `g₁(μ)` replacing all `λᵢ` with `λ₀`
(`main.tex:247`). -/
def secularFunOne {m : ℕ} (lam1 : ℝ) (q : Fin (m + 1) → ℝ) (mu : ℝ) : ℝ :=
  (mu - ∑ i : Fin (m + 1), q i) - ∑ i : Fin m, (lam1 * q i.succ) / (mu - lam1)

/-- Comparison `g(μ) ≤ g₁(μ)` for `0 ≤ μ < λ₀ ≤ λᵢ` (`main.tex:250`). -/
theorem secularFun_le_secularFunOne {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hmono : Monotone lam) (hm : 0 < m)
    {mu : ℝ} (hmu0 : 0 ≤ mu) (hmulam : mu < lam ⟨0, hm⟩) :
    secularFun lam q mu ≤ secularFunOne (lam ⟨0, hm⟩) q mu := by
  unfold secularFun secularFunOne
  refine sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ ?_) _
  have hle : lam ⟨0, hm⟩ ≤ lam i := hmono (Fin.le_def.mpr (Nat.zero_le _))
  have hpos1 : 0 < lam ⟨0, hm⟩ - mu := sub_pos.mpr hmulam
  have hpos2 : 0 < lam i - mu := by linarith
  have hrew (a b : ℝ) : a / (mu - b) = -(a / (b - mu)) := by
    rw [← div_neg, neg_sub]
  rw [hrew, hrew, neg_le_neg_iff, div_le_div_iff₀ hpos2 hpos1]
  have hmul : q i.succ * (lam i * (lam ⟨0, hm⟩ - mu)) ≤
      q i.succ * (lam ⟨0, hm⟩ * (lam i - mu)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [hle, hmu0]) (hq i.succ)
  linarith

/-- **Kleibergen lower bound (`\label{cor:2}`, `main.tex:254`).**
`μ_-(λ₀, q₀, ∑_{i=1}^m qᵢ) ≤ μ_min(λ, q)`. -/
theorem moreiraRootMinus_le_muMin {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 ≤ q i) (hmono : Monotone lam) (hm : 0 < m) :
    moreiraRootMinus (lam ⟨0, hm⟩) (q 0) (∑ i : Fin m, q i.succ) ≤ muMin lam q := by
  let lam1 := lam ⟨0, hm⟩
  let s := ∑ i : Fin m, q i.succ
  let lamConst : Fin 1 → ℝ := fun _ ↦ lam1
  let qConst : Fin 2 → ℝ := ![q 0, s]
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ hq i.succ
  have hqConst : ∀ i : Fin 2, 0 ≤ qConst i := fun i ↦ by
    fin_cases i
    · exact hq 0
    · exact hs_nonneg
  have hmonoConst : Monotone lamConst := fun _ _ _ ↦ le_rfl
  have hlamConst : ∀ i : Fin 1, 0 ≤ lamConst i := fun _ ↦ hlam ⟨0, hm⟩
  have h1_eq : muMin lamConst qConst = moreiraRootMinus lam1 (q 0) s :=
    muMin_finOne_eq_moreiraRootMinus (hlam ⟨0, hm⟩) hqConst
  rw [← h1_eq]
  by_cases hlt : muMin lam q < lam1
  · rw [muMin_le_iff hlamConst hqConst hmonoConst Nat.one_pos]
    refine ⟨muMin_nonneg hq, Or.inr ?_⟩
    have hg0 : secularFun lam q (muMin lam q) = 0 := secularFun_muMin hlam hq hmono hm hlt
    have hg1 : secularFun lam q (muMin lam q) ≤ secularFunOne lam1 q (muMin lam q) :=
      secularFun_le_secularFunOne hq hmono hm (muMin_nonneg hq) hlt
    have hsec_eq : secularFunOne lam1 q (muMin lam q) =
        secularFun lamConst qConst (muMin lam q) := by
      unfold secularFunOne secularFun
      rw [Fin.sum_univ_two, Fin.sum_univ_succ]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one,
        Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, lamConst, qConst, s]
      rw [← Finset.sum_div, Finset.mul_sum]
    linarith
  · have heq : muMin lam q = lam1 := le_antisymm (muMin_le_lamZero hlam hq hm) (not_lt.mp hlt)
    rw [heq]
    exact muMin_le_lamZero hlamConst hqConst Nat.one_pos

/-- **Strict Kleibergen inequality (`§4`, `main.tex:254, 284`).** When `0 < q₀`, `0 < λ₀`,
`0 < qᵢ` for `i ≥ 1`, and not all `λᵢ` equal `λ₀`, we have strict inequality
`μ_-(λ₀, q₀, ∑_{i=1}^m qᵢ) < μ_min(λ, q)`. -/
theorem moreiraRootMinus_lt_muMin {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 < q i) (hmono : Monotone lam) (hm : 0 < m)
    (hlam0_pos : 0 < lam ⟨0, hm⟩) (hne_const : ∃ i : Fin m, lam ⟨0, hm⟩ < lam i) :
    moreiraRootMinus (lam ⟨0, hm⟩) (q 0) (∑ i : Fin m, q i.succ) < muMin lam q := by
  have hq_nonneg : ∀ i, 0 ≤ q i := fun i ↦ (hq i).le
  have hle := moreiraRootMinus_le_muMin hlam hq_nonneg hmono hm
  refine hle.lt_of_ne fun heq ↦ ?_
  have hlt_lam : muMin lam q < lam ⟨0, hm⟩ := by
    by_contra hge
    have ht := tendsto_secularFun_atTop hlam hq_nonneg hmono hm
      (mul_pos hlam0_pos (hq ⟨1, Nat.succ_lt_succ hm⟩))
    have hev := ((tendsto_atTop.mp ht 1).and (nhdsWithin_le_nhds (Ioi_mem_nhds hlam0_pos))).and
      self_mem_nhdsWithin
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := hev.exists
    have hle_x := (muMin_le_iff hlam hq_nonneg hmono hm x).mpr
      ⟨(mem_Ioi.mp hx2).le, Or.inr (by linarith)⟩
    linarith [mem_Iio.mp hx3]
  have hmu_pos : 0 < muMin lam q := by
    by_contra hle0
    have hmu0 : muMin lam q = 0 := le_antisymm (not_lt.mp hle0) (muMin_nonneg hq_nonneg)
    have hg0 := secularFun_muMin hlam hq_nonneg hmono hm hlt_lam
    rw [hmu0] at hg0
    have hne0 : ∀ i : Fin m, lam i ≠ 0 := fun i ↦
      (hlam0_pos.trans_le (hmono (Fin.le_def.mpr (Nat.zero_le _)))).ne'
    rw [secularFun_zero lam q hne0] at hg0
    linarith [hq 0]
  have hg_zero : secularFun lam q (muMin lam q) = 0 :=
    secularFun_muMin hlam hq_nonneg hmono hm hlt_lam
  have hs_nonneg : 0 ≤ ∑ i : Fin m, q i.succ := Finset.sum_nonneg fun i _ ↦ (hq i.succ).le
  have hq_eq := moreiraRootMinus_quad_eq hlam0_pos.le (hq 0).le hs_nonneg
  rw [heq] at hq_eq
  have hg1_zero : secularFunOne (lam ⟨0, hm⟩) q (muMin lam q) = 0 := by
    unfold secularFunOne
    have hdiv : (∑ i : Fin m, (lam ⟨0, hm⟩ * q i.succ) / (muMin lam q - lam ⟨0, hm⟩)) =
        (lam ⟨0, hm⟩ * ∑ i : Fin m, q i.succ) / (muMin lam q - lam ⟨0, hm⟩) := by
      rw [← Finset.sum_div, Finset.mul_sum]
    rw [Fin.sum_univ_succ, hdiv]
    have hratio :
        (lam ⟨0, hm⟩ * ∑ i : Fin m, q i.succ) / (muMin lam q - lam ⟨0, hm⟩) =
          muMin lam q - (q 0 + ∑ i : Fin m, q i.succ) := by
      rw [div_eq_iff (sub_ne_zero.mpr hlt_lam.ne)]
      linarith
    linarith
  obtain ⟨i₀, hi₀⟩ := hne_const
  have hdiff : 0 < secularFunOne (lam ⟨0, hm⟩) q (muMin lam q) -
      secularFun lam q (muMin lam q) := by
    unfold secularFunOne secularFun
    have hsub_eq :
        ((muMin lam q - ∑ i : Fin (m + 1), q i) -
          ∑ i : Fin m, lam ⟨0, hm⟩ * q i.succ / (muMin lam q - lam ⟨0, hm⟩)) -
        ((muMin lam q - ∑ i : Fin (m + 1), q i) -
          ∑ i : Fin m, lam i * q i.succ / (muMin lam q - lam i)) =
        ∑ i : Fin m, (lam i * q i.succ / (muMin lam q - lam i) -
          lam ⟨0, hm⟩ * q i.succ / (muMin lam q - lam ⟨0, hm⟩)) := by
      have hcomm : ∀ a s1 s2 : ℝ, (a - s1) - (a - s2) = s2 - s1 := fun _ _ _ ↦ by ring
      rw [hcomm, ← Finset.sum_sub_distrib]
    rw [hsub_eq]
    have hrew (a b : ℝ) : a / (muMin lam q - b) = -(a / (b - muMin lam q)) := by
      rw [← div_neg, neg_sub]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hle_i : lam ⟨0, hm⟩ ≤ lam i := hmono (Fin.le_def.mpr (Nat.zero_le _))
      have hpos1 : 0 < lam ⟨0, hm⟩ - muMin lam q := sub_pos.mpr hlt_lam
      have hpos2 : 0 < lam i - muMin lam q := by linarith
      rw [hrew, hrew, sub_nonneg, neg_le_neg_iff, div_le_div_iff₀ hpos2 hpos1]
      have hmul : q i.succ * (lam i * (lam ⟨0, hm⟩ - muMin lam q)) ≤
          q i.succ * (lam ⟨0, hm⟩ * (lam i - muMin lam q)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [hle_i]) (hq i.succ).le
      linarith
    · have hpos1 : 0 < lam ⟨0, hm⟩ - muMin lam q := sub_pos.mpr hlt_lam
      have hpos2 : 0 < lam i₀ - muMin lam q := by linarith
      rw [hrew, hrew, sub_pos, neg_lt_neg_iff, div_lt_div_iff₀ hpos2 hpos1]
      have hmul : q i₀.succ * (lam i₀ * (lam ⟨0, hm⟩ - muMin lam q)) <
          q i₀.succ * (lam ⟨0, hm⟩ * (lam i₀ - muMin lam q)) :=
        mul_lt_mul_of_pos_left (by nlinarith [hi₀]) (hq i₀.succ)
      linarith
  linarith

/-! ### Section 5: Large-Concentration Limit `λ₀ → ∞` (`§4`, `main.tex:298`) and Measurability -/

/-- As `λ₀ → +∞` with `0 ≤ λ₀ ≤ λ₁ ≤ … ≤ λ_{m-1}` and `q ≥ 0` fixed, `μ_min(λ, q) → q₀`
(`§4`, `main.tex:298`). -/
theorem tendsto_muMin_atTop {m : ℕ} (hm : 0 < m) {q : Fin (m + 1) → ℝ} (hq : ∀ i, 0 ≤ q i)
    {α : Type*} {l : Filter α} {lam : α → Fin m → ℝ}
    (hlam_nonneg : ∀ a i, 0 ≤ lam a i) (hmono : ∀ a, Monotone (lam a))
    (hlim : Tendsto (fun a ↦ lam a ⟨0, hm⟩) l atTop) :
    Tendsto (fun a ↦ muMin (lam a) q) l (𝓝 (q 0)) := by
  let S_q : ℝ := ∑ i : Fin m, q i.succ
  have hS_nonneg : 0 ≤ S_q := Finset.sum_nonneg fun i _ ↦ hq i.succ
  have hbound : ∀ᶠ a in l, q 0 - (q 0 * S_q) / (lam a ⟨0, hm⟩ - q 0) ≤ muMin (lam a) q ∧
      muMin (lam a) q ≤ q 0 := by
    filter_upwards [tendsto_atTop.mp hlim (q 0 + 1)] with a ha
    have hlt : muMin (lam a) q < lam a ⟨0, hm⟩ :=
      (muMin_le_qZero hq (hmono a) hm).trans_lt (by linarith)
    have hg := secularFun_muMin (hlam_nonneg a) hq (hmono a) hm hlt
    unfold secularFun at hg
    rw [Fin.sum_univ_succ] at hg
    have hid : muMin (lam a) q - q 0 =
        -∑ i : Fin m, (muMin (lam a) q * q i.succ) / (lam a i - muMin (lam a) q) := by
      have hterm (i : Fin m) :
          q i.succ + (lam a i * q i.succ) / (muMin (lam a) q - lam a i) =
            -((muMin (lam a) q * q i.succ) / (lam a i - muMin (lam a) q)) := by
        have hli : lam a ⟨0, hm⟩ ≤ lam a i := (hmono a) (Fin.le_def.mpr (Nat.zero_le _))
        have hne1 : muMin (lam a) q - lam a i ≠ 0 := by linarith
        have hne2 : lam a i - muMin (lam a) q ≠ 0 := by linarith
        field_simp [hne1, hne2]
        ring
      have hsum : ∑ i : Fin m, (q i.succ + (lam a i * q i.succ) / (muMin (lam a) q - lam a i)) =
          -∑ i : Fin m, (muMin (lam a) q * q i.succ) / (lam a i - muMin (lam a) q) := by
        simp_rw [hterm, Finset.sum_neg_distrib]
      rw [Finset.sum_add_distrib] at hsum
      linarith
    have hmu_le_q0 : muMin (lam a) q ≤ q 0 := muMin_le_qZero hq (hmono a) hm
    have hmu_nonneg : 0 ≤ muMin (lam a) q := muMin_nonneg hq
    have hsum_le : ∑ i : Fin m, (muMin (lam a) q * q i.succ) / (lam a i - muMin (lam a) q) ≤
        (q 0 * S_q) / (lam a ⟨0, hm⟩ - q 0) := by
      have hterm_le (i : Fin m) :
          (muMin (lam a) q * q i.succ) / (lam a i - muMin (lam a) q) ≤
            (q 0 * q i.succ) / (lam a ⟨0, hm⟩ - q 0) := by
        have hli : lam a ⟨0, hm⟩ ≤ lam a i := (hmono a) (Fin.le_def.mpr (Nat.zero_le _))
        have hd1 : 0 < lam a ⟨0, hm⟩ - q 0 := by linarith
        have hd2 : 0 < lam a i - muMin (lam a) q := by linarith
        rw [div_le_div_iff₀ hd2 hd1]
        have hmul1 : muMin (lam a) q * q i.succ ≤ q 0 * q i.succ :=
          mul_le_mul_of_nonneg_right hmu_le_q0 (hq i.succ)
        have hmul2 : lam a ⟨0, hm⟩ - q 0 ≤ lam a i - muMin (lam a) q := by linarith
        exact mul_le_mul hmul1 hmul2 hd1.le (mul_nonneg (hq 0) (hq i.succ))
      calc
        ∑ i : Fin m, (muMin (lam a) q * q i.succ) / (lam a i - muMin (lam a) q)
          ≤ ∑ i : Fin m, (q 0 * q i.succ) / (lam a ⟨0, hm⟩ - q 0) :=
            Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = (q 0 * S_q) / (lam a ⟨0, hm⟩ - q 0) := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
    refine ⟨by linarith, hmu_le_q0⟩
  have hlow : Tendsto (fun a ↦ q 0 - (q 0 * S_q) / (lam a ⟨0, hm⟩ - q 0)) l (𝓝 (q 0)) := by
    have hsub : Tendsto (fun a ↦ lam a ⟨0, hm⟩ - q 0) l atTop := by
      simpa [sub_eq_add_neg] using hlim.atTop_add (tendsto_const_nhds (x := -q 0))
    have hdiv : Tendsto (fun a ↦ (q 0 * S_q) / (lam a ⟨0, hm⟩ - q 0)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsub
    simpa using tendsto_const_nhds.sub hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- As `λ₀ → +∞`, `∑_{i=0}^m qᵢ - μ_min(λ, q) → ∑_{i=1}^m qᵢ` (`§4`, `main.tex:298`). -/
theorem tendsto_sum_sub_muMin_atTop {m : ℕ} (hm : 0 < m) {q : Fin (m + 1) → ℝ} (hq : ∀ i, 0 ≤ q i)
    {α : Type*} {l : Filter α} {lam : α → Fin m → ℝ}
    (hlam_nonneg : ∀ a i, 0 ≤ lam a i) (hmono : ∀ a, Monotone (lam a))
    (hlim : Tendsto (fun a ↦ lam a ⟨0, hm⟩) l atTop) :
    Tendsto (fun a ↦ (∑ i : Fin (m + 1), q i) - muMin (lam a) q) l (𝓝 (∑ i : Fin m, q i.succ)) := by
  have h1 := tendsto_const_nhds (x := ∑ i : Fin (m + 1), q i) |>.sub
    (tendsto_muMin_atTop hm hq hlam_nonneg hmono hlim)
  have hsum : (∑ i : Fin (m + 1), q i) - q 0 = ∑ i : Fin m, q i.succ := by
    rw [Fin.sum_univ_succ]
    ring
  rwa [hsum] at h1

/-- For fixed nonnegative monotone `λ` and any `t : ℝ`, the set
`{q | (∀ i, 0 ≤ q i) ∧ μ_min(λ, q) ≤ t}` is Borel measurable. -/
theorem measurableSet_nonneg_and_muMin_le {m : ℕ} {lam : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam) (t : ℝ) :
    MeasurableSet {q : Fin (m + 1) → ℝ | (∀ i, 0 ≤ q i) ∧ muMin lam q ≤ t} := by
  have hnonneg_set : MeasurableSet {q : Fin (m + 1) → ℝ | ∀ i, 0 ≤ q i} := by
    have : {q : Fin (m + 1) → ℝ | ∀ i, 0 ≤ q i} = ⋂ i : Fin (m + 1), {q | 0 ≤ q i} := by
      ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  by_cases hm : 0 < m
  · have hsub : {q : Fin (m + 1) → ℝ | (∀ i, 0 ≤ q i) ∧ muMin lam q ≤ t} =
        {q : Fin (m + 1) → ℝ | ∀ i, 0 ≤ q i} ∩
          {q : Fin (m + 1) → ℝ | 0 ≤ t ∧ (lam ⟨0, hm⟩ ≤ t ∨ 0 ≤ secularFun lam q t)} := by
      ext q
      simp only [Set.mem_ofPred_eq, mem_inter_iff]
      constructor
      · rintro ⟨hq, hle⟩
        exact ⟨hq, (muMin_le_iff hlam hq hmono hm t).mp hle⟩
      · rintro ⟨hq, hcond⟩
        exact ⟨hq, (muMin_le_iff hlam hq hmono hm t).mpr hcond⟩
    rw [hsub]
    refine hnonneg_set.inter ?_
    by_cases ht0 : 0 ≤ t
    · by_cases hlam_le : lam ⟨0, hm⟩ ≤ t
      · have : {q : Fin (m + 1) → ℝ | 0 ≤ t ∧ (lam ⟨0, hm⟩ ≤ t ∨ 0 ≤ secularFun lam q t)} =
            Set.univ := by
          ext q; simp [ht0, hlam_le]
        rw [this]
        exact MeasurableSet.univ
      · have : {q : Fin (m + 1) → ℝ | 0 ≤ t ∧ (lam ⟨0, hm⟩ ≤ t ∨ 0 ≤ secularFun lam q t)} =
            {q : Fin (m + 1) → ℝ | 0 ≤ secularFun lam q t} := by
          ext q; simp [ht0, hlam_le]
        rw [this]
        have hmeas_g : Measurable fun q : Fin (m + 1) → ℝ ↦ secularFun lam q t := by
          unfold secularFun
          refine Measurable.sub (measurable_const.sub ?_) ?_
          · exact Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
          · exact Finset.measurable_sum _ fun i _ ↦
              (measurable_const.mul (measurable_pi_apply i.succ)).div_const _
        exact measurableSet_le measurable_const hmeas_g
    · have : {q : Fin (m + 1) → ℝ | 0 ≤ t ∧ (lam ⟨0, hm⟩ ≤ t ∨ 0 ≤ secularFun lam q t)} = ∅ := by
        ext q; simp [ht0]
      rw [this]
      exact MeasurableSet.empty
  · have hsub : {q : Fin (m + 1) → ℝ | (∀ i, 0 ≤ q i) ∧ muMin lam q ≤ t} =
        {q : Fin (m + 1) → ℝ | ∀ i, 0 ≤ q i} ∩ {q : Fin (m + 1) → ℝ | (0 : ℝ) ≤ t} := by
      ext q
      simp [muMin, hm]
    rw [hsub]
    exact hnonneg_set.inter (measurableSet_le measurable_const measurable_const)

/-- Measurability of the nonnegative-orthant restriction of `q ↦ μ_min(λ, q)`. -/
theorem measurable_piecewise_muMin_right {m : ℕ} {lam : Fin m → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam) :
    Measurable (Set.piecewise {q : Fin (m + 1) → ℝ | ∀ i, 0 ≤ q i} (muMin lam) 0) := by
  classical
  refine measurable_of_Iic fun t ↦ ?_
  have hpre : (Set.piecewise {q : Fin (m + 1) → ℝ | ∀ i, 0 ≤ q i} (muMin lam) 0) ⁻¹' Set.Iic t =
      {q : Fin (m + 1) → ℝ | (∀ i, 0 ≤ q i) ∧ muMin lam q ≤ t} ∪
      ({q : Fin (m + 1) → ℝ | ∀ i, 0 ≤ q i}ᶜ ∩ {q : Fin (m + 1) → ℝ | (0 : ℝ) ≤ t}) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union]
    by_cases hq : ∀ i, 0 ≤ q i <;> simp [hq]
  rw [hpre]
  refine (measurableSet_nonneg_and_muMin_le hlam hmono t).union ?_
  have hnonneg_set : MeasurableSet {q : Fin (m + 1) → ℝ | ∀ i, 0 ≤ q i} := by
    have : {q : Fin (m + 1) → ℝ | ∀ i, 0 ≤ q i} = ⋂ i : Fin (m + 1), {q | 0 ≤ q i} := by
      ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  exact hnonneg_set.compl.inter (measurableSet_le measurable_const measurable_const)

/-! ### Section 6: Root Uniqueness, Equality Locus, and Source Discrepancy Witnesses -/

/-- Every real root of `p_{λ, q}(μ)` is nonnegative when `λ ≥ 0` and `q ≥ 0`. -/
theorem nonneg_of_arrowheadCharPoly_eq_zero {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 ≤ q i) {mu : ℝ}
    (hroot : arrowheadCharPoly lam q mu = 0) : 0 ≤ mu := by
  by_contra! hmu
  have hne : ∀ i : Fin m, mu ≠ lam i := fun i heq ↦ by linarith [hlam i]
  rw [arrowheadCharPoly_eq_secularFun_mul_prod lam q hne] at hroot
  have hprod_ne : ∏ i : Fin m, (mu - lam i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hne i)
  have hg0 : secularFun lam q mu = 0 := (mul_eq_zero.mp hroot).resolve_right hprod_ne
  have hg_neg : secularFun lam q mu < 0 := by
    unfold secularFun
    rw [Fin.sum_univ_succ]
    have hterm (i : Fin m) : 0 ≤ q i.succ + (lam i * q i.succ) / (mu - lam i) := by
      have heq : q i.succ + (lam i * q i.succ) / (mu - lam i) =
          ((-mu) * q i.succ) / (lam i - mu) := by
        have hd1 : mu - lam i ≠ 0 := by linarith [hlam i]
        have hd2 : lam i - mu ≠ 0 := by linarith [hlam i]
        field_simp [hd1, hd2]; ring
      rw [heq]
      exact div_nonneg (mul_nonneg (by linarith) (hq i.succ)) (by linarith [hlam i])
    have hsum_nn : 0 ≤ ∑ i : Fin m, (q i.succ + (lam i * q i.succ) / (mu - lam i)) :=
      Finset.sum_nonneg fun i _ ↦ hterm i
    rw [Finset.sum_add_distrib] at hsum_nn
    linarith [hq 0]
  linarith

/-- Every root `μ` of `p_{λ, q}` satisfies `μ_min(λ, q) ≤ μ` (`\label{theorem:1}`,
`main.tex:93`). -/
theorem muMin_le_of_arrowheadCharPoly_eq_zero {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 ≤ q i) (hmono : Monotone lam) (hm : 0 < m)
    {mu : ℝ} (hroot : arrowheadCharPoly lam q mu = 0) :
    muMin lam q ≤ mu := by
  have h0 : 0 ≤ mu := nonneg_of_arrowheadCharPoly_eq_zero hlam hq hroot
  by_cases hlt : mu < lam ⟨0, hm⟩
  · have hne : ∀ i : Fin m, mu ≠ lam i := fun i ↦ by
      have hle : lam ⟨0, hm⟩ ≤ lam i := hmono (Fin.le_def.mpr (Nat.zero_le _))
      linarith
    rw [arrowheadCharPoly_eq_secularFun_mul_prod lam q hne] at hroot
    have hprod_ne : ∏ i : Fin m, (mu - lam i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hne i)
    exact (eq_muMin_of_secularFun_eq_zero hlam hq hmono hm h0 hlt
      ((mul_eq_zero.mp hroot).resolve_right hprod_ne)).ge
  · exact (muMin_le_lamZero hlam hq hm).trans (not_lt.mp hlt)

/-- Any root of `p_{λ, q}` strictly below `λ₀` equals `μ_min(λ, q)` (`main.tex:271, 278`). -/
theorem eq_muMin_of_arrowheadCharPoly_eq_zero_lt {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 ≤ q i) (hmono : Monotone lam) (hm : 0 < m)
    {mu : ℝ} (hmulam : mu < lam ⟨0, hm⟩) (hroot : arrowheadCharPoly lam q mu = 0) :
    mu = muMin lam q := by
  have h0 : 0 ≤ mu := nonneg_of_arrowheadCharPoly_eq_zero hlam hq hroot
  have hne : ∀ i : Fin m, mu ≠ lam i := fun i ↦ by
    have hle : lam ⟨0, hm⟩ ≤ lam i := hmono (Fin.le_def.mpr (Nat.zero_le _))
    linarith
  rw [arrowheadCharPoly_eq_secularFun_mul_prod lam q hne] at hroot
  have hprod_ne : ∏ i : Fin m, (mu - lam i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hne i)
  exact eq_muMin_of_secularFun_eq_zero hlam hq hmono hm h0 hmulam
    ((mul_eq_zero.mp hroot).resolve_right hprod_ne)

/-- When all eigenvalues `λᵢ` equal `λ₀`, `μ_-(λ₀, q₀, ∑_{i≥1} qᵢ) = μ_min(λ, q)`
(`main.tex:42, 254, 310`). -/
theorem moreiraRootMinus_eq_muMin_of_const {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hq : ∀ i, 0 ≤ q i) (hm : 0 < m)
    (hconst : ∀ i : Fin m, lam i = lam ⟨0, hm⟩) :
    moreiraRootMinus (lam ⟨0, hm⟩) (q 0) (∑ i : Fin m, q i.succ) = muMin lam q := by
  have hmono : Monotone lam := fun i j _ ↦ by rw [hconst i, hconst j]
  refine le_antisymm (moreiraRootMinus_le_muMin hlam hq hmono hm) ?_
  by_cases hlt : moreiraRootMinus (lam ⟨0, hm⟩) (q 0) (∑ i : Fin m, q i.succ) < lam ⟨0, hm⟩
  · let lamConst : Fin 1 → ℝ := fun _ ↦ lam ⟨0, hm⟩
    let qConst : Fin 2 → ℝ := ![q 0, ∑ i : Fin m, q i.succ]
    have hs_nn : 0 ≤ ∑ i : Fin m, q i.succ := Finset.sum_nonneg fun i _ ↦ hq i.succ
    have hqConst : ∀ i : Fin 2, 0 ≤ qConst i := fun i ↦ by
      fin_cases i
      · exact hq 0
      · exact hs_nn
    have hmonoC : Monotone lamConst := fun _ _ _ ↦ le_rfl
    have hlamC : ∀ i : Fin 1, 0 ≤ lamConst i := fun _ ↦ hlam ⟨0, hm⟩
    have hmu_eq : muMin lamConst qConst =
        moreiraRootMinus (lam ⟨0, hm⟩) (q 0) (∑ i : Fin m, q i.succ) :=
      muMin_finOne_eq_moreiraRootMinus (hlam ⟨0, hm⟩) hqConst
    have hgC : secularFun lamConst qConst (muMin lamConst qConst) = 0 :=
      secularFun_muMin hlamC hqConst hmonoC Nat.one_pos (hmu_eq ▸ hlt)
    have hg_eq : secularFun lam q (muMin lamConst qConst) =
        secularFun lamConst qConst (muMin lamConst qConst) := by
      unfold secularFun
      rw [Fin.sum_univ_two, Fin.sum_univ_succ]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.succ_zero_eq_one,
        Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, lamConst, qConst]
      simp_rw [hconst]
      rw [← Finset.sum_div, Finset.mul_sum]
    have heq := eq_muMin_of_secularFun_eq_zero hlam hq hmono hm
      (muMin_nonneg hqConst) (hmu_eq ▸ hlt) (hg_eq.trans hgC)
    exact (hmu_eq ▸ heq).ge
  · exact (muMin_le_lamZero hlam hq hm).trans (not_lt.mp hlt)

/-- Necessary and sufficient equality characterization for positive `λ` and positive weights `q`:
`μ_-(λ₀, q₀, ∑_{i≥1} qᵢ) = μ_min(λ, q) ↔ ∀ i, λᵢ = λ₀` (`main.tex:254`). -/
theorem moreiraRootMinus_eq_muMin_iff {m : ℕ} {lam : Fin m → ℝ} {q : Fin (m + 1) → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hq_pos : ∀ i, 0 < q i) (hmono : Monotone lam) (hm : 0 < m) :
    moreiraRootMinus (lam ⟨0, hm⟩) (q 0) (∑ i : Fin m, q i.succ) = muMin lam q ↔
      ∀ i : Fin m, lam i = lam ⟨0, hm⟩ := by
  refine ⟨fun heq i ↦ ?_, fun hconst ↦
    moreiraRootMinus_eq_muMin_of_const (fun j ↦ (hlam_pos j).le) (fun j ↦ (hq_pos j).le)
      hm hconst⟩
  refine le_antisymm ?_ (hmono (Fin.le_def.mpr (Nat.zero_le _)))
  by_contra! hgt
  exact (moreiraRootMinus_lt_muMin (fun j ↦ (hlam_pos j).le) hq_pos hmono hm
    (hlam_pos ⟨0, hm⟩) ⟨i, hgt⟩).ne heq

/-- **Source erratum counterexample (`main.tex:172`)**: the printed identity writes
`∏_{j ≥ 1, j ≠ i} (μ - λᵢ)` instead of `∏_{j ≥ 1, j ≠ i} (μ - λⱼ)`. For `m = 2`, `λ = ![1, 2]`,
`q = ![1, 1, 1]`, and `μ = 0`, `p_{λ, q}(0) = -2`, whereas the printed RHS evaluates to `-1`. -/
theorem erratum_172_product_index_counterexample :
    let lam : Fin 2 → ℝ := ![1, 2]
    let q : Fin 3 → ℝ := ![1, 1, 1]
    let mu : ℝ := 0
    let printedRhs : ℝ :=
      (mu - ∑ i : Fin 3, q i) * ∏ i : Fin 2, (mu - lam i) -
        ∑ i : Fin 2, lam i * q i.succ * ∏ _j ∈ univ.erase i, (mu - lam i)
    arrowheadCharPoly lam q mu = -2 ∧ printedRhs = -1 ∧
      arrowheadCharPoly lam q mu ≠ printedRhs := by
  intro lam q mu printedRhs
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have h1 : arrowheadCharPoly lam q mu = -2 := by
    unfold arrowheadCharPoly
    simp [lam, q, mu, Fin.sum_univ_three, Fin.sum_univ_two, Fin.prod_univ_two, he0, he1]
    norm_num
  have h2 : printedRhs = -1 := by
    dsimp only [printedRhs]
    simp [lam, q, mu, Fin.sum_univ_three, Fin.sum_univ_two, Fin.prod_univ_two]
    norm_num
  exact ⟨h1, h2, by linarith⟩

/-- **Source erratum counterexample (`main.tex:258`)**: the proof of Corollary 2 prints
`∑ qᵢ - μ_min ≥ ∑ qᵢ - μ_-`, reversing the sign from `≤` to `≥`. For `m = 2`, `λ = ![1, 4]`,
and `q = ![1, 1, 1]`, strict inequality `∑ qᵢ - μ_min < ∑ qᵢ - μ_-` holds. -/
theorem erratum_258_reversed_inequality_counterexample :
    let lam : Fin 2 → ℝ := ![1, 4]
    let q : Fin 3 → ℝ := ![1, 1, 1]
    (∀ i, 0 ≤ lam i) ∧ (∀ i, 0 < q i) ∧ Monotone lam ∧ 0 < lam 0 ∧
      (∑ i : Fin 3, q i) - muMin lam q <
        (∑ i : Fin 3, q i) - moreiraRootMinus (lam 0) (q 0) (∑ i : Fin 2, q i.succ) := by
  intro lam q
  have hlam : ∀ i : Fin 2, 0 ≤ lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hq : ∀ i : Fin 3, 0 < q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hmono : Monotone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [lam]
  have hlam0 : 0 < lam 0 := by norm_num [lam]
  have hne : ∃ i : Fin 2, lam 0 < lam i := ⟨1, by norm_num [lam]⟩
  have hlt := moreiraRootMinus_lt_muMin hlam hq hmono (by decide : 0 < 2) hlam0 hne
  change moreiraRootMinus (lam 0) (q 0) (∑ i : Fin 2, q i.succ) < muMin lam q at hlt
  exact ⟨hlam, hq, hmono, hlam0, sub_lt_sub_left hlt (∑ i : Fin 3, q i)⟩

/-- **Source erratum counterexample (`main.tex:280`)**: the printed starting value `μ₀` for
Newton's method writes `+ √(...)` (`μ_+`) instead of `- √(...)` (`μ_-`), calling it "the bound
from Corollary 2". For `m = 2`, `λ = ![1, 4]`, `q = ![1, 1, 1]`, the printed expression exceeds
both `λ₁` and `μ_min`. -/
theorem erratum_280_newton_start_sign_counterexample :
    let lam : Fin 2 → ℝ := ![1, 4]
    let q : Fin 3 → ℝ := ![1, 1, 1]
    let S : ℝ := ∑ i : Fin 3, q i
    let printedMu0 : ℝ := (S + lam 0 + √((S + lam 0) ^ 2 - 4 * q 0 * lam 0)) / 2
    lam 0 < printedMu0 ∧ muMin lam q < printedMu0 := by
  intro lam q S printedMu0
  have hlam : ∀ i : Fin 2, 0 ≤ lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hq : ∀ i : Fin 3, 0 ≤ q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hS : S = 3 := by simp [S, q, Fin.sum_univ_three]; norm_num
  have hq0 : q 0 = 1 := rfl
  have hl0 : lam 0 = 1 := rfl
  have hsqrt : 3 ≤ √((S + lam 0) ^ 2 - 4 * q 0 * lam 0) := by
    rw [hS, hq0, hl0]
    refine Real.le_sqrt_of_sq_le ?_; norm_num
  have hlt1 : lam 0 < printedMu0 := by
    dsimp only [printedMu0]; linarith
  have hlt2 : muMin lam q < printedMu0 :=
    (muMin_le_lamZero hlam hq (by decide : 0 < 2)).trans_lt hlt1
  exact ⟨hlt1, hlt2⟩

/-- **Source erratum counterexample (`main.tex:404`)**: the displayed formula in the proof of
Lemma 1 drops the factor `d₀` from the first product on the right-hand side. For `l = 1`, `d₀ = 2`,
`d = ![3]`, and `a = ![0]`, `det A = 6` while the printed expression evaluates to `3`. -/
theorem erratum_404_det_arrowhead_missing_d0_counterexample :
    let d₀ : ℝ := 2
    let d : Fin 1 → ℝ := ![3]
    let a : Fin 1 → ℝ := ![0]
    let printedRhs : ℝ := ∏ i : Fin 1, d i - ∑ i : Fin 1, (∏ j ∈ univ.erase i, d j) * a i ^ 2
    (arrowheadMatrix d₀ d a).det = 6 ∧ printedRhs = 3 ∧
      (arrowheadMatrix d₀ d a).det ≠ printedRhs := by
  intro d₀ d a printedRhs
  have h1 : (arrowheadMatrix d₀ d a).det = 6 := by
    rw [det_arrowheadMatrix]; simp [d₀, d, a]; norm_num
  have h2 : printedRhs = 3 := by
    simp [printedRhs, d, a]
  exact ⟨h1, h2, by linarith⟩

end

end Papers.arxiv_2509_04144
