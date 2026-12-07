module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Perminov, "Fast Matrix Multiplication
   via Ternary Meta Flip Graphs", arXiv:2511.20317, https://arxiv.org/abs/2511.20317. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20317.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# de Groote Isotropy Group and Polynomial Invariants

This module formalizes Section 3.7 (`main.tex`, lines 567–585) of
A. I. Perminov, *"Fast Matrix Multiplication via Ternary Meta Flip Graphs"* (`arXiv:2511.20317`).

## Main definitions

* `Scheme.sandwich`: left group action of `GL m K × GL n K × GL p K` (the continuous part of the
  de Groote isotropy group) on rank-`r` schemes `(U, V, W)` via
  `(P * U l * Q⁻¹, Q * V l * R⁻¹, R * W l * P⁻¹)`.
* `Scheme.typeInvariant`: the 3-variable type polynomial
  `∑ i, X^{rank U⁽ⁱ⁾} Y^{rank V⁽ⁱ⁾} Z^{rank W⁽ⁱ⁾} ∈ ℤ[X, Y, Z]` (`main.tex:572`).
* `Scheme.symmetricInvariant`: the `S₃`-symmetrized polynomial
  `f(x, y, z) = ∑_{π ∈ S₃} π(typeInvariant S) ∈ ℤ[x, y, z]` (`main.tex:576`).
* `Scheme.rankSumPolynomial`: the univariate rank-sum polynomial
  `g(ω) = ω^{∑ rank U⁽ⁱ⁾} + ω^{∑ rank V⁽ⁱ⁾} + ω^{∑ rank W⁽ⁱ⁾} ∈ ℤ[ω]` (`main.tex:580`).

## Main results

* `Scheme.sandwich_one`, `Scheme.sandwich_mul`, `Scheme.sandwich_satisfiesBrent_iff`:
  `sandwich` defines a genuine left group action preserving the Brent equations.
* `Scheme.typeInvariant_sandwich`, `Scheme.typeInvariant_permuteTerms`,
  `Scheme.typeInvariant_rescale`: invariance of the type polynomial under the sandwich action,
  summand permutations, and non-zero diagonal rescalings, plus exact `S₃` equivariance under
  `cycleLeft`, `cycleRight`, `swapUV`, `swapVW`, `swapUW`.
* `Scheme.symmetricInvariant_rename`, `Scheme.symmetricInvariant_sandwich`,
  `Scheme.symmetricInvariant_permuteTerms`, `Scheme.symmetricInvariant_rescale`,
  `Scheme.symmetricInvariant_cycleLeft`, `Scheme.symmetricInvariant_swapUV`, etc.: full invariance
  of `f(x, y, z)` under the entire de Groote isotropy group.
* `Scheme.rankSumPolynomial_sandwich`, `Scheme.rankSumPolynomial_permuteTerms`,
  `Scheme.rankSumPolynomial_rescale`, `Scheme.rankSumPolynomial_cycleLeft`,
  `Scheme.rankSumPolynomial_swapUV`, etc.: full invariance of `g(ω)` under the entire de Groote
  isotropy group.
* `Scheme.typeInvariant_map_of_field`, `Scheme.symmetricInvariant_map_of_field`,
  `Scheme.rankSumPolynomial_map_of_field`: invariance under field extensions via
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank`.
-/

public section

namespace Papers.arxiv_2511_20317

namespace Scheme

section DeGrooteAction

variable {K : Type*} [CommRing K] {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] {r : ℕ}

/-- The de Groote isotropy sandwich action of `GL m K × GL n K × GL p K` on `Scheme K m n p r`:
`(U l, V l, W l) ↦ (P * U l * Q⁻¹, Q * V l * R⁻¹, R * W l * P⁻¹)` (`main.tex:568`). -/
@[expose]
def sandwich (S : Scheme K m n p r)
    (P : Matrix.GeneralLinearGroup m K)
    (Q : Matrix.GeneralLinearGroup n K)
    (R : Matrix.GeneralLinearGroup p K) : Scheme K m n p r where
  U l := P.val * S.U l * Q.inv
  V l := Q.val * S.V l * R.inv
  W l := R.val * S.W l * P.inv

/-- The identity triple `(1, 1, 1)` acts trivially. -/
@[simp]
theorem sandwich_one (S : Scheme K m n p r) : S.sandwich 1 1 1 = S := by
  rcases S with ⟨U, V, W⟩
  ext l i j <;> simp [sandwich]

/-- `sandwich` is a left group action of `GL m K × GL n K × GL p K`. -/
theorem sandwich_mul (S : Scheme K m n p r)
    (P₁ P₂ : Matrix.GeneralLinearGroup m K)
    (Q₁ Q₂ : Matrix.GeneralLinearGroup n K)
    (R₁ R₂ : Matrix.GeneralLinearGroup p K) :
    (S.sandwich P₁ Q₁ R₁).sandwich P₂ Q₂ R₂ = S.sandwich (P₂ * P₁) (Q₂ * Q₁) (R₂ * R₁) := by
  rcases S with ⟨U, V, W⟩
  ext l i j <;>
    simp [sandwich, Matrix.mul_assoc]

private lemma mul_mul_apply {a b c d : Type*} [Fintype b] [Fintype c]
    (A : Matrix a b K) (M : Matrix b c K) (B : Matrix c d K) (i : a) (j : d) :
    (A * M * B) i j = ∑ x : b, ∑ y : c, A i x * M x y * B y j := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The sandwich action preserves the Brent equations (`main.tex:568`). -/
theorem satisfiesBrent_sandwich {S : Scheme K m n p r}
    (P : Matrix.GeneralLinearGroup m K)
    (Q : Matrix.GeneralLinearGroup n K)
    (R : Matrix.GeneralLinearGroup p K)
    (hS : S.SatisfiesBrent) :
    (S.sandwich P Q R).SatisfiesBrent := by
  rw [satisfiesBrent_iff] at hS ⊢
  intro i₁ i₂ j₁ j₂ k₁ k₂
  have hl : ∀ l : Fin r,
      (S.sandwich P Q R).U l i₁ i₂ * (S.sandwich P Q R).V l j₁ j₂ *
        (S.sandwich P Q R).W l k₁ k₂ =
      ∑ a : m, ∑ b : n, ∑ c : n, ∑ d : p, ∑ e : p, ∑ f : m,
        (P.val i₁ a * Q.inv b i₂ * (Q.val j₁ c * R.inv d j₂) * (R.val k₁ e * P.inv f k₂)) *
          (S.U l a b * S.V l c d * S.W l e f) := by
    intro l
    simp only [sandwich, mul_mul_apply]
    have hUV :
        (∑ a : m, ∑ b : n, P.val i₁ a * S.U l a b * Q.inv b i₂) *
          (∑ c : n, ∑ d : p, Q.val j₁ c * S.V l c d * R.inv d j₂) =
        ∑ a : m, ∑ b : n, ∑ c : n, ∑ d : p,
          (P.val i₁ a * S.U l a b * Q.inv b i₂) * (Q.val j₁ c * S.V l c d * R.inv d j₂) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hUV, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    ring
  rw [tensorEntry_eq_sum, Finset.sum_congr rfl fun l _ ↦ hl l]
  rw [Finset.sum_comm]
  have hpush :
      (∑ a : m, ∑ l : Fin r, ∑ b : n, ∑ c : n, ∑ d : p, ∑ e : p, ∑ f : m,
        (P.val i₁ a * Q.inv b i₂ * (Q.val j₁ c * R.inv d j₂) * (R.val k₁ e * P.inv f k₂)) *
          (S.U l a b * S.V l c d * S.W l e f)) =
      ∑ a : m, ∑ b : n, ∑ c : n, ∑ d : p, ∑ e : p, ∑ f : m,
        (P.val i₁ a * Q.inv b i₂ * (Q.val j₁ c * R.inv d j₂) * (R.val k₁ e * P.inv f k₂)) *
          S.tensorEntry a b c d e f := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [tensorEntry_eq_sum, Finset.mul_sum]
  rw [hpush]
  have hcollapse :
      (∑ a : m, ∑ b : n, ∑ c : n, ∑ d : p, ∑ e : p, ∑ f : m,
        (P.val i₁ a * Q.inv b i₂ * (Q.val j₁ c * R.inv d j₂) * (R.val k₁ e * P.inv f k₂)) *
          S.tensorEntry a b c d e f) =
      (∑ a : m, P.val i₁ a * P.inv a k₂) *
        (∑ b : n, Q.val j₁ b * Q.inv b i₂) *
        (∑ d : p, R.val k₁ d * R.inv d j₂) := by
    have hinner : ∀ (a : m) (b : n) (d : p),
        (∑ c : n, ∑ e : p, ∑ f : m,
          (P.val i₁ a * Q.inv b i₂ * (Q.val j₁ c * R.inv d j₂) * (R.val k₁ e * P.inv f k₂)) *
            S.tensorEntry a b c d e f) =
        (P.val i₁ a * P.inv a k₂) * (Q.val j₁ b * Q.inv b i₂) * (R.val k₁ d * R.inv d j₂) := by
      intro a b d
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single d]
        · rw [Finset.sum_eq_single a]
          · rw [hS a b b d d a, brentDelta_eq_ite]
            simp only [and_self, ↓reduceIte, mul_one]
            ring
          · intro f _ hfa
            rw [hS a b b d d f, brentDelta_eq_ite]
            simp [hfa]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro e _ hed
          refine Finset.sum_eq_zero fun f _ ↦ ?_
          rw [hS a b b d e f, brentDelta_eq_ite]
          simp [Ne.symm hed]
        · intro hd; exact absurd (Finset.mem_univ d) hd
      · intro c _ hcb
        refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun f _ ↦ ?_
        rw [hS a b c d e f, brentDelta_eq_ite]
        simp [Ne.symm hcb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hreord :
        (∑ a : m, ∑ b : n, ∑ c : n, ∑ d : p, ∑ e : p, ∑ f : m,
          (P.val i₁ a * Q.inv b i₂ * (Q.val j₁ c * R.inv d j₂) * (R.val k₁ e * P.inv f k₂)) *
            S.tensorEntry a b c d e f) =
        ∑ a : m, ∑ b : n, ∑ d : p, ∑ c : n, ∑ e : p, ∑ f : m,
          (P.val i₁ a * Q.inv b i₂ * (Q.val j₁ c * R.inv d j₂) * (R.val k₁ e * P.inv f k₂)) *
            S.tensorEntry a b c d e f := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      exact Finset.sum_comm
    rw [hreord]
    simp_rw [hinner]
    calc
      (∑ a : m, ∑ b : n, ∑ d : p,
          (P.val i₁ a * P.inv a k₂) * (Q.val j₁ b * Q.inv b i₂) * (R.val k₁ d * R.inv d j₂))
        = ∑ a : m, ∑ b : n,
            ((P.val i₁ a * P.inv a k₂) * (Q.val j₁ b * Q.inv b i₂)) *
              (∑ d : p, R.val k₁ d * R.inv d j₂) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← Finset.mul_sum]
      _ = ∑ a : m,
            (P.val i₁ a * P.inv a k₂) *
              ((∑ b : n, Q.val j₁ b * Q.inv b i₂) * (∑ d : p, R.val k₁ d * R.inv d j₂)) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
      _ = (∑ a : m, P.val i₁ a * P.inv a k₂) *
            (∑ b : n, Q.val j₁ b * Q.inv b i₂) *
            (∑ d : p, R.val k₁ d * R.inv d j₂) := by
            rw [← Finset.sum_mul, mul_assoc]
  rw [hcollapse]
  have hP : (∑ a : m, P.val i₁ a * P.inv a k₂) = if i₁ = k₂ then 1 else 0 := by
    have hmul : P.val * P.inv = 1 := P.val_inv
    have h := congrFun (congrFun hmul i₁) k₂
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hQ : (∑ b : n, Q.val j₁ b * Q.inv b i₂) = if j₁ = i₂ then 1 else 0 := by
    have hmul : Q.val * Q.inv = 1 := Q.val_inv
    have h := congrFun (congrFun hmul j₁) i₂
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hR : (∑ d : p, R.val k₁ d * R.inv d j₂) = if k₁ = j₂ then 1 else 0 := by
    have hmul : R.val * R.inv = 1 := R.val_inv
    have h := congrFun (congrFun hmul k₁) j₂
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  rw [hP, hQ, hR, brentDelta_eq_ite]
  by_cases h1 : i₂ = j₁ <;> by_cases h2 : j₂ = k₁ <;> by_cases h3 : k₂ = i₁
  · subst h1; subst h2; subst h3; simp
  · have h3' : i₁ ≠ k₂ := Ne.symm h3; simp [h1, h2, h3, h3']
  · have h2' : k₁ ≠ j₂ := Ne.symm h2; simp [h1, h2, h2', h3]
  · have h2' : k₁ ≠ j₂ := Ne.symm h2; simp [h1, h2, h2', h3]
  · have h1' : j₁ ≠ i₂ := Ne.symm h1; simp [h1, h1', h2, h3]
  · have h1' : j₁ ≠ i₂ := Ne.symm h1; simp [h1, h1', h2, h3]
  · have h1' : j₁ ≠ i₂ := Ne.symm h1; simp [h1, h1', h2, h3]
  · have h1' : j₁ ≠ i₂ := Ne.symm h1; simp [h1, h1', h2, h3]

/-- A scheme satisfies the Brent equations iff any of its de Groote sandwich conjugates does. -/
theorem sandwich_satisfiesBrent_iff (S : Scheme K m n p r)
    (P : Matrix.GeneralLinearGroup m K)
    (Q : Matrix.GeneralLinearGroup n K)
    (R : Matrix.GeneralLinearGroup p K) :
    (S.sandwich P Q R).SatisfiesBrent ↔ S.SatisfiesBrent := by
  refine ⟨fun h ↦ ?_, satisfiesBrent_sandwich P Q R⟩
  have hback := satisfiesBrent_sandwich P⁻¹ Q⁻¹ R⁻¹ h
  rwa [sandwich_mul, inv_mul_cancel, inv_mul_cancel, inv_mul_cancel, sandwich_one] at hback

end DeGrooteAction

section PolynomialInvariants

variable {K : Type*} [Field K] {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] {r : ℕ}

/-- **Type invariant** (`main.tex:571–573`, following the FMM Catalogue):
`∑ i, X^{rank U⁽ⁱ⁾} Y^{rank V⁽ⁱ⁾} Z^{rank W⁽ⁱ⁾} ∈ ℤ[X, Y, Z]`. -/
@[expose]
noncomputable def typeInvariant (S : Scheme K m n p r) : MvPolynomial (Fin 3) ℤ :=
  ∑ i : Fin r,
    MvPolynomial.X 0 ^ (S.U i).rank *
      MvPolynomial.X 1 ^ (S.V i).rank *
      MvPolynomial.X 2 ^ (S.W i).rank

/-- Sum-over-terms formula for `typeInvariant`. -/
theorem typeInvariant_eq_sum (S : Scheme K m n p r) :
    S.typeInvariant =
      ∑ i : Fin r,
        MvPolynomial.X 0 ^ (S.U i).rank *
          MvPolynomial.X 1 ^ (S.V i).rank *
          MvPolynomial.X 2 ^ (S.W i).rank :=
  rfl

/-- **Symmetric polynomial invariant** (`main.tex:575–577`):
`f(x, y, z) = ∑_{π ∈ S₃} π(typeInvariant S) ∈ ℤ[x, y, z]`. -/
@[expose]
noncomputable def symmetricInvariant (S : Scheme K m n p r) : MvPolynomial (Fin 3) ℤ :=
  ∑ π : Equiv.Perm (Fin 3), MvPolynomial.rename π S.typeInvariant

/-- **Rank sum polynomial** (`main.tex:579–581`):
`g(ω) = ω^{∑ rank U⁽ⁱ⁾} + ω^{∑ rank V⁽ⁱ⁾} + ω^{∑ rank W⁽ⁱ⁾} ∈ ℤ[ω]`. -/
@[expose]
noncomputable def rankSumPolynomial (S : Scheme K m n p r) : Polynomial ℤ :=
  Polynomial.X ^ (∑ i : Fin r, (S.U i).rank) +
    Polynomial.X ^ (∑ i : Fin r, (S.V i).rank) +
    Polynomial.X ^ (∑ i : Fin r, (S.W i).rank)

/-- Explicit formula for `rankSumPolynomial`. -/
theorem rankSumPolynomial_eq (S : Scheme K m n p r) :
    S.rankSumPolynomial =
      Polynomial.X ^ (∑ i : Fin r, (S.U i).rank) +
        Polynomial.X ^ (∑ i : Fin r, (S.V i).rank) +
        Polynomial.X ^ (∑ i : Fin r, (S.W i).rank) :=
  rfl

private lemma rank_sandwich_mat {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b]
    (A : Matrix.GeneralLinearGroup a K) (M : Matrix a b K)
    (B : Matrix.GeneralLinearGroup b K) :
    (A.val * M * B.inv).rank = M.rank := by
  have hB : IsUnit B.inv.det := (Matrix.isUnit_iff_isUnit_det B.inv).mp B⁻¹.isUnit
  have hA : IsUnit A.val.det := (Matrix.isUnit_iff_isUnit_det A.val).mp A.isUnit
  rw [Matrix.rank_mul_eq_left_of_isUnit_det B.inv (A.val * M) hB,
    Matrix.rank_mul_eq_right_of_isUnit_det A.val M hA]

/-- The type invariant is invariant under the de Groote sandwich action (`main.tex:568–573`). -/
theorem typeInvariant_sandwich [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (S : Scheme K m n p r)
    (P : Matrix.GeneralLinearGroup m K)
    (Q : Matrix.GeneralLinearGroup n K)
    (R : Matrix.GeneralLinearGroup p K) :
    (S.sandwich P Q R).typeInvariant = S.typeInvariant := by
  simp only [typeInvariant, sandwich]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rank_sandwich_mat P (S.U i) Q, rank_sandwich_mat Q (S.V i) R, rank_sandwich_mat R (S.W i) P]

/-- The type invariant is invariant under permutations of the `r` summands. -/
theorem typeInvariant_permuteTerms (S : Scheme K m n p r) (σ : Equiv.Perm (Fin r)) :
    (S.permuteTerms σ).typeInvariant = S.typeInvariant :=
  Equiv.sum_comp σ fun i ↦
    MvPolynomial.X 0 ^ (S.U i).rank *
      MvPolynomial.X 1 ^ (S.V i).rank *
      MvPolynomial.X 2 ^ (S.W i).rank

/-- The type invariant is invariant under non-zero diagonal rescaling (`α l * β l * γ l = 1`). -/
theorem typeInvariant_rescale (S : Scheme K m n p r) (α β γ : Fin r → K)
    (hprod : ∀ l, α l * β l * γ l = 1) :
    (S.rescale α β γ).typeInvariant = S.typeInvariant := by
  simp only [typeInvariant, rescale_U, rescale_V, rescale_W]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hα : α i ≠ 0 := fun h0 ↦ by simpa [h0] using hprod i
  have hβ : β i ≠ 0 := fun h0 ↦ by simpa [h0] using hprod i
  have hγ : γ i ≠ 0 := fun h0 ↦ by simpa [h0] using hprod i
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors (S.U i) (mem_nonZeroDivisors_of_ne_zero hα),
    Matrix.rank_smul_of_mem_nonZeroDivisors (S.V i) (mem_nonZeroDivisors_of_ne_zero hβ),
    Matrix.rank_smul_of_mem_nonZeroDivisors (S.W i) (mem_nonZeroDivisors_of_ne_zero hγ)]

/-- Cyclic permutation of `Fin 3` sending `0 ↦ 2`, `1 ↦ 0`, `2 ↦ 1`. -/
@[expose]
def cycleLeftPerm : Equiv.Perm (Fin 3) :=
  Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2

/-- `cycleLeft` acts on `typeInvariant` by variable permutation `cycleLeftPerm`. -/
theorem typeInvariant_cycleLeft (S : Scheme K m n p r) :
    S.cycleLeft.typeInvariant = MvPolynomial.rename cycleLeftPerm S.typeInvariant := by
  simp only [typeInvariant, cycleLeft_U, cycleLeft_V, cycleLeft_W, map_sum, map_mul, map_pow,
    MvPolynomial.rename_X]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h0 : cycleLeftPerm (0 : Fin 3) = 2 := by decide
  have h1 : cycleLeftPerm (1 : Fin 3) = 0 := by decide
  have h2 : cycleLeftPerm (2 : Fin 3) = 1 := by decide
  rw [h0, h1, h2]
  ring

/-- `cycleRight` acts on `typeInvariant` by `cycleLeftPerm.symm`. -/
theorem typeInvariant_cycleRight (S : Scheme K m n p r) :
    S.cycleRight.typeInvariant = MvPolynomial.rename cycleLeftPerm.symm S.typeInvariant := by
  have h := typeInvariant_cycleLeft S.cycleRight
  rw [cycleLeft_cycleRight] at h
  have hinv := congrArg (MvPolynomial.rename cycleLeftPerm.symm) h
  simpa [MvPolynomial.rename_rename] using hinv.symm

/-- `swapUV` acts on `typeInvariant` by `Equiv.swap 0 1`. -/
theorem typeInvariant_swapUV (S : Scheme K m n p r) :
    S.swapUV.typeInvariant = MvPolynomial.rename (Equiv.swap (0 : Fin 3) 1) S.typeInvariant := by
  simp only [typeInvariant, swapUV_U, swapUV_V, swapUV_W, Matrix.rank_transpose, map_sum,
    map_mul, map_pow, MvPolynomial.rename_X]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  rw [h0, h1, h2]
  ring

/-- `swapVW` acts on `typeInvariant` by `Equiv.swap 1 2`. -/
theorem typeInvariant_swapVW (S : Scheme K m n p r) :
    S.swapVW.typeInvariant = MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2) S.typeInvariant := by
  simp only [typeInvariant, swapVW_U, swapVW_V, swapVW_W, Matrix.rank_transpose, map_sum,
    map_mul, map_pow, MvPolynomial.rename_X]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  rw [h0, h1, h2]
  ring

/-- `swapUW` (swap sizes) acts on `typeInvariant` by `Equiv.swap 0 2`. -/
theorem typeInvariant_swapUW (S : Scheme K m n p r) :
    S.swapUW.typeInvariant = MvPolynomial.rename (Equiv.swap (0 : Fin 3) 2) S.typeInvariant := by
  simp only [typeInvariant, swapUW_U, swapUW_V, swapUW_W, Matrix.rank_transpose, map_sum,
    map_mul, map_pow, MvPolynomial.rename_X]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have h2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  rw [h0, h1, h2]
  ring

private lemma sum_rename_perm_comp (P : MvPolynomial (Fin 3) ℤ) (τ : Equiv.Perm (Fin 3)) :
    (∑ π : Equiv.Perm (Fin 3), MvPolynomial.rename π (MvPolynomial.rename τ P)) =
      ∑ π : Equiv.Perm (Fin 3), MvPolynomial.rename π P := by
  have hcomp : ∀ π : Equiv.Perm (Fin 3),
      MvPolynomial.rename π (MvPolynomial.rename τ P) = MvPolynomial.rename (π * τ) P := fun π ↦ by
    rw [MvPolynomial.rename_rename]
    rfl
  simp_rw [hcomp]
  exact Equiv.sum_comp (Equiv.mulRight τ) (fun π : Equiv.Perm (Fin 3) ↦ MvPolynomial.rename π P)

/-- `symmetricInvariant S` is genuinely symmetric under every variable permutation `σ ∈ S₃`. -/
theorem symmetricInvariant_rename (S : Scheme K m n p r) (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.rename σ S.symmetricInvariant = S.symmetricInvariant := by
  simp only [symmetricInvariant, map_sum]
  have hcomp : ∀ π : Equiv.Perm (Fin 3),
      MvPolynomial.rename σ (MvPolynomial.rename π S.typeInvariant) =
        MvPolynomial.rename (σ * π) S.typeInvariant := fun π ↦ by
    rw [MvPolynomial.rename_rename]
    rfl
  simp_rw [hcomp]
  exact Equiv.sum_comp (Equiv.mulLeft σ)
    (fun π : Equiv.Perm (Fin 3) ↦ MvPolynomial.rename π S.typeInvariant)

/-- `symmetricInvariant` is invariant under the de Groote sandwich action. -/
theorem symmetricInvariant_sandwich [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (S : Scheme K m n p r)
    (P : Matrix.GeneralLinearGroup m K)
    (Q : Matrix.GeneralLinearGroup n K)
    (R : Matrix.GeneralLinearGroup p K) :
    (S.sandwich P Q R).symmetricInvariant = S.symmetricInvariant := by
  rw [symmetricInvariant, symmetricInvariant, typeInvariant_sandwich S P Q R]

/-- `symmetricInvariant` is invariant under summand permutations. -/
theorem symmetricInvariant_permuteTerms (S : Scheme K m n p r) (σ : Equiv.Perm (Fin r)) :
    (S.permuteTerms σ).symmetricInvariant = S.symmetricInvariant := by
  rw [symmetricInvariant, symmetricInvariant, typeInvariant_permuteTerms S σ]

/-- `symmetricInvariant` is invariant under non-zero diagonal rescaling. -/
theorem symmetricInvariant_rescale (S : Scheme K m n p r) (α β γ : Fin r → K)
    (hprod : ∀ l, α l * β l * γ l = 1) :
    (S.rescale α β γ).symmetricInvariant = S.symmetricInvariant := by
  simp only [symmetricInvariant, typeInvariant_rescale S α β γ hprod]

/-- `symmetricInvariant` is invariant under cyclic left shift. -/
theorem symmetricInvariant_cycleLeft (S : Scheme K m n p r) :
    S.cycleLeft.symmetricInvariant = S.symmetricInvariant := by
  simp only [symmetricInvariant, typeInvariant_cycleLeft]
  exact sum_rename_perm_comp S.typeInvariant cycleLeftPerm

/-- `symmetricInvariant` is invariant under cyclic right shift. -/
theorem symmetricInvariant_cycleRight (S : Scheme K m n p r) :
    S.cycleRight.symmetricInvariant = S.symmetricInvariant := by
  simp only [symmetricInvariant, typeInvariant_cycleRight]
  exact sum_rename_perm_comp S.typeInvariant cycleLeftPerm.symm

/-- `symmetricInvariant` is invariant under `swapUV`. -/
theorem symmetricInvariant_swapUV (S : Scheme K m n p r) :
    S.swapUV.symmetricInvariant = S.symmetricInvariant := by
  simp only [symmetricInvariant, typeInvariant_swapUV]
  exact sum_rename_perm_comp S.typeInvariant (Equiv.swap 0 1)

/-- `symmetricInvariant` is invariant under `swapVW`. -/
theorem symmetricInvariant_swapVW (S : Scheme K m n p r) :
    S.swapVW.symmetricInvariant = S.symmetricInvariant := by
  simp only [symmetricInvariant, typeInvariant_swapVW]
  exact sum_rename_perm_comp S.typeInvariant (Equiv.swap 1 2)

/-- `symmetricInvariant` is invariant under `swapUW` (swap sizes). -/
theorem symmetricInvariant_swapUW (S : Scheme K m n p r) :
    S.swapUW.symmetricInvariant = S.symmetricInvariant := by
  simp only [symmetricInvariant, typeInvariant_swapUW]
  exact sum_rename_perm_comp S.typeInvariant (Equiv.swap 0 2)

/-- `rankSumPolynomial` is invariant under the de Groote sandwich action (`main.tex:579–581`). -/
theorem rankSumPolynomial_sandwich [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (S : Scheme K m n p r)
    (P : Matrix.GeneralLinearGroup m K)
    (Q : Matrix.GeneralLinearGroup n K)
    (R : Matrix.GeneralLinearGroup p K) :
    (S.sandwich P Q R).rankSumPolynomial = S.rankSumPolynomial := by
  simp only [rankSumPolynomial, sandwich]
  have hU : (∑ i : Fin r, (P.val * S.U i * Q.inv).rank) = ∑ i : Fin r, (S.U i).rank :=
    Finset.sum_congr rfl fun i _ ↦ rank_sandwich_mat P (S.U i) Q
  have hV : (∑ i : Fin r, (Q.val * S.V i * R.inv).rank) = ∑ i : Fin r, (S.V i).rank :=
    Finset.sum_congr rfl fun i _ ↦ rank_sandwich_mat Q (S.V i) R
  have hW : (∑ i : Fin r, (R.val * S.W i * P.inv).rank) = ∑ i : Fin r, (S.W i).rank :=
    Finset.sum_congr rfl fun i _ ↦ rank_sandwich_mat R (S.W i) P
  rw [hU, hV, hW]

/-- `rankSumPolynomial` is invariant under summand permutations. -/
theorem rankSumPolynomial_permuteTerms (S : Scheme K m n p r) (σ : Equiv.Perm (Fin r)) :
    (S.permuteTerms σ).rankSumPolynomial = S.rankSumPolynomial := by
  simp only [rankSumPolynomial, permuteTerms_U, permuteTerms_V, permuteTerms_W,
    Equiv.sum_comp σ (fun i ↦ (S.U i).rank),
    Equiv.sum_comp σ (fun i ↦ (S.V i).rank),
    Equiv.sum_comp σ (fun i ↦ (S.W i).rank)]

/-- `rankSumPolynomial` is invariant under non-zero diagonal rescaling. -/
theorem rankSumPolynomial_rescale (S : Scheme K m n p r) (α β γ : Fin r → K)
    (hprod : ∀ l, α l * β l * γ l = 1) :
    (S.rescale α β γ).rankSumPolynomial = S.rankSumPolynomial := by
  simp only [rankSumPolynomial, rescale_U, rescale_V, rescale_W]
  have hU : (∑ i : Fin r, (α i • S.U i).rank) = ∑ i : Fin r, (S.U i).rank :=
    Finset.sum_congr rfl fun i _ ↦
      Matrix.rank_smul_of_mem_nonZeroDivisors (S.U i)
        (mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by simpa [h0] using hprod i)
  have hV : (∑ i : Fin r, (β i • S.V i).rank) = ∑ i : Fin r, (S.V i).rank :=
    Finset.sum_congr rfl fun i _ ↦
      Matrix.rank_smul_of_mem_nonZeroDivisors (S.V i)
        (mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by simpa [h0] using hprod i)
  have hW : (∑ i : Fin r, (γ i • S.W i).rank) = ∑ i : Fin r, (S.W i).rank :=
    Finset.sum_congr rfl fun i _ ↦
      Matrix.rank_smul_of_mem_nonZeroDivisors (S.W i)
        (mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by simpa [h0] using hprod i)
  rw [hU, hV, hW]

/-- `rankSumPolynomial` is invariant under cyclic left shift. -/
theorem rankSumPolynomial_cycleLeft (S : Scheme K m n p r) :
    S.cycleLeft.rankSumPolynomial = S.rankSumPolynomial := by
  simp only [rankSumPolynomial, cycleLeft_U, cycleLeft_V, cycleLeft_W]
  ring

/-- `rankSumPolynomial` is invariant under cyclic right shift. -/
theorem rankSumPolynomial_cycleRight (S : Scheme K m n p r) :
    S.cycleRight.rankSumPolynomial = S.rankSumPolynomial := by
  simp only [rankSumPolynomial, cycleRight_U, cycleRight_V, cycleRight_W]
  ring

/-- `rankSumPolynomial` is invariant under `swapUV`. -/
theorem rankSumPolynomial_swapUV (S : Scheme K m n p r) :
    S.swapUV.rankSumPolynomial = S.rankSumPolynomial := by
  simp only [rankSumPolynomial, swapUV_U, swapUV_V, swapUV_W, Matrix.rank_transpose]
  ring

/-- `rankSumPolynomial` is invariant under `swapVW`. -/
theorem rankSumPolynomial_swapVW (S : Scheme K m n p r) :
    S.swapVW.rankSumPolynomial = S.rankSumPolynomial := by
  simp only [rankSumPolynomial, swapVW_U, swapVW_V, swapVW_W, Matrix.rank_transpose]
  ring

/-- `rankSumPolynomial` is invariant under `swapUW` (swap sizes). -/
theorem rankSumPolynomial_swapUW (S : Scheme K m n p r) :
    S.swapUW.rankSumPolynomial = S.rankSumPolynomial := by
  simp only [rankSumPolynomial, swapUW_U, swapUW_V, swapUW_W, Matrix.rank_transpose]
  ring

/-- The type invariant is invariant under field homomorphisms (via
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank.rank_map_of_field`). -/
theorem typeInvariant_map_of_field {L : Type*} [Field L] (f : K →+* L) (S : Scheme K m n p r) :
    (S.map f).typeInvariant = S.typeInvariant := by
  simp only [typeInvariant, map_U, map_V, map_W, Matrix.rank_map_of_field]

/-- The symmetric polynomial invariant is invariant under field homomorphisms. -/
theorem symmetricInvariant_map_of_field {L : Type*} [Field L] (f : K →+* L)
    (S : Scheme K m n p r) :
    (S.map f).symmetricInvariant = S.symmetricInvariant := by
  rw [symmetricInvariant, symmetricInvariant, typeInvariant_map_of_field f S]

/-- The rank sum polynomial is invariant under field homomorphisms. -/
theorem rankSumPolynomial_map_of_field {L : Type*} [Field L] (f : K →+* L)
    (S : Scheme K m n p r) :
    (S.map f).rankSumPolynomial = S.rankSumPolynomial := by
  simp only [rankSumPolynomial, map_U, map_V, map_W, Matrix.rank_map_of_field]

end PolynomialInvariants

end Scheme

end Papers.arxiv_2511_20317
