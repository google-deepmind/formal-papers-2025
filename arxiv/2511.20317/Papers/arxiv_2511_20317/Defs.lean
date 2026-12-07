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

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import PaperLib.LinearAlgebra.Matrix.BilinearScheme

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Matrix Multiplication Schemes, Brent Equations, and Ternary Complexity

This module formalizes the core definitions and structural foundations of
A. I. Perminov, *"Fast Matrix Multiplication via Ternary Meta Flip Graphs"* (`arXiv:2511.20317`),
Section 1 (notation) and Sections 3.1–3.2 (`main.tex:89–257`).

## Main definitions

* `Papers.arxiv_2511_20317.Scheme`: rank-`r` matrix multiplication scheme `(U, V, W)` of format
  `(m, n, p)` over an arbitrary ring `R` in the paper's symmetric `Cᵀ` representation
  (`U l : Matrix m n R`, `V l : Matrix n p R`, `W l : Matrix p m R`).
* `Papers.arxiv_2511_20317.Scheme.evalLeft`, `Scheme.evalRight`, `Scheme.eval`: evaluation of
  intermediate products and the resulting `m × p` matrix.
* `Papers.arxiv_2511_20317.Scheme.tensorEntry`, `Scheme.SatisfiesBrent`, `Scheme.IsExact`:
  trilinear contraction, symmetric Brent equations (`eq:brent_eq`), and exactness.
* `Papers.arxiv_2511_20317.Scheme.equivBilinearMulScheme`: canonical equivalence between integer
  `Scheme ℤ m n p r` and `Matrix.BilinearMulScheme m n p r` from
  `PaperLib.LinearAlgebra.Matrix.BilinearScheme`.
* `Papers.arxiv_2511_20317.Scheme.toCslibTensor`: canonical bridge to `Cslib.Tensor` and
  `Cslib.Tensor.mm` from `CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic`.
* `Papers.arxiv_2511_20317.Scheme.IsTernary`, `Scheme.totalNnz`, `Scheme.naiveAddCost`:
  ternary coefficient set `Z_T = {-1, 0, 1}` and naive additive complexity metric.
* `Papers.arxiv_2511_20317.Scheme.cycleLeft`, `cycleRight`, `swapUV`, `swapVW`, `swapUW`,
  `permuteTerms`, `rescale`: exactness-preserving symmetries of the `Cᵀ` formulation.

## Main results

* `Scheme.satisfiesBrent_iff_isExact`: equivalence between the Brent equations and exact matrix
  multiplication over any commutative ring `R`.
* `Scheme.satisfiesBrent_iff_toCslibTensor_eq_mm` and
  `Scheme.exists_satisfiesBrent_iff_rank_mm`: exact 1:1 correspondence between Brent-satisfying
  schemes of rank `r` and `Cslib.Tensor.Rank r (Cslib.Tensor.mm m n p)`.
* `Scheme.satisfiesBrent_map`: ring-homomorphism transfer (so every valid ternary scheme over `ℤ`
  induces a valid scheme over every commutative ring `R`, including `ℚ`, `ℝ`, and `ZMod 2`).
* `Scheme.naiveAddCost_add_eq_totalNnz`: exact identity relating per-form naive addition count
  to the paper's `nnz - 2r - mp` formula (`main.tex:712`).
-/

public section

namespace Papers.arxiv_2511_20317

/-- A rank-`r` matrix multiplication scheme of format `(m, n, p)` over a ring `R` in the
symmetric `Cᵀ` convention (`main.tex:177–181`): `U l` is `m × n`, `V l` is `n × p`, and `W l` is
`p × m`, computing `c j i = ∑ l, W l i j * m l` for `i : p`, `j : m`. -/
@[ext]
structure Scheme (R : Type*) (m n p : Type*) (r : ℕ) where
  /-- Left factor coefficient matrices `U⁽ˡ⁾ ∈ R^{m × n}`. -/
  U : Fin r → Matrix m n R
  /-- Right factor coefficient matrices `V⁽ˡ⁾ ∈ R^{n × p}`. -/
  V : Fin r → Matrix n p R
  /-- Output recombination coefficient matrices `W⁽ˡ⁾ ∈ R^{p × m}` (transposed `Cᵀ` layout). -/
  W : Fin r → Matrix p m R

namespace Scheme

section Evaluation

variable {R : Type*} {m n p : Type*} {r : ℕ}

/-- The `l`-th left linear combination `∑ i, ∑ j, U l i j * A i j` (`main.tex:155–157`). -/
@[expose]
def evalLeft [AddCommMonoid R] [Mul R] [Fintype m] [Fintype n]
    (S : Scheme R m n p r) (A : Matrix m n R) (l : Fin r) : R :=
  ∑ i : m, ∑ j : n, S.U l i j * A i j

/-- The `l`-th right linear combination `∑ j, ∑ k, V l j k * B j k` (`main.tex:155–157`). -/
@[expose]
def evalRight [AddCommMonoid R] [Mul R] [Fintype n] [Fintype p]
    (S : Scheme R m n p r) (B : Matrix n p R) (l : Fin r) : R :=
  ∑ j : n, ∑ k : p, S.V l j k * B j k

/-- The `l`-th intermediate scalar product `m_l = evalLeft A l * evalRight B l`. -/
@[expose]
def midProd [Semiring R] [Fintype m] [Fintype n] [Fintype p]
    (S : Scheme R m n p r) (A : Matrix m n R) (B : Matrix n p R) (l : Fin r) : R :=
  S.evalLeft A l * S.evalRight B l

/-- Evaluation of the scheme `S` on `A : Matrix m n R` and `B : Matrix n p R`, returning the
`m × p` matrix `C` defined by `C i k = ∑ l, W l k i * (evalLeft A l * evalRight B l)`
(`main.tex:180`: `c_{ji} = ∑ l, w^{(l)}_{ij} m_l`). -/
@[expose]
def eval [Semiring R] [Fintype m] [Fintype n] [Fintype p]
    (S : Scheme R m n p r) (A : Matrix m n R) (B : Matrix n p R) : Matrix m p R :=
  Matrix.of fun i k ↦ ∑ l : Fin r, S.W l k i * S.midProd A B l

@[simp]
theorem eval_apply [Semiring R] [Fintype m] [Fintype n] [Fintype p]
    (S : Scheme R m n p r) (A : Matrix m n R) (B : Matrix n p R) (i : m) (k : p) :
    S.eval A B i k = ∑ l : Fin r, S.W l k i * (S.evalLeft A l * S.evalRight B l) :=
  rfl

/-- Entrywise evaluation expressed in terms of `midProd`. -/
theorem eval_apply_midProd [Semiring R] [Fintype m] [Fintype n] [Fintype p]
    (S : Scheme R m n p r) (A : Matrix m n R) (B : Matrix n p R) (i : m) (k : p) :
    S.eval A B i k = ∑ l : Fin r, S.W l k i * S.midProd A B l :=
  rfl

/-- Expansion of `evalLeft` as a double sum over `m` and `n`. -/
theorem evalLeft_eq_sum [AddCommMonoid R] [Mul R] [Fintype m] [Fintype n]
    (S : Scheme R m n p r) (A : Matrix m n R) (l : Fin r) :
    S.evalLeft A l = ∑ i : m, ∑ j : n, S.U l i j * A i j :=
  rfl

/-- Expansion of `evalRight` as a double sum over `n` and `p`. -/
theorem evalRight_eq_sum [AddCommMonoid R] [Mul R] [Fintype n] [Fintype p]
    (S : Scheme R m n p r) (B : Matrix n p R) (l : Fin r) :
    S.evalRight B l = ∑ j : n, ∑ k : p, S.V l j k * B j k :=
  rfl

/-- Expansion of `midProd` as the product of `evalLeft` and `evalRight`. -/
theorem midProd_eq_mul [Semiring R] [Fintype m] [Fintype n] [Fintype p]
    (S : Scheme R m n p r) (A : Matrix m n R) (B : Matrix n p R) (l : Fin r) :
    S.midProd A B l = S.evalLeft A l * S.evalRight B l :=
  rfl

/-- Trilinear tensor entry `∑ l, U l i₁ i₂ * V l j₁ j₂ * W l k₁ k₂` (`main.tex:172`). -/
@[expose]
def tensorEntry [Semiring R] (S : Scheme R m n p r)
    (i₁ : m) (i₂ : n) (j₁ : n) (j₂ : p) (k₁ : p) (k₂ : m) : R :=
  ∑ l : Fin r, S.U l i₁ i₂ * S.V l j₁ j₂ * S.W l k₁ k₂

/-- Expansion of `tensorEntry` as a sum over the `r` rank-one summands. -/
theorem tensorEntry_eq_sum [Semiring R] (S : Scheme R m n p r)
    (i₁ : m) (i₂ : n) (j₁ : n) (j₂ : p) (k₁ : p) (k₂ : m) :
    S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ =
      ∑ l : Fin r, S.U l i₁ i₂ * S.V l j₁ j₂ * S.W l k₁ k₂ :=
  rfl

/-- The target Kronecker-delta tensor for the symmetric `Cᵀ` Brent equations:
`δ(i₂, j₁) · δ(j₂, k₁) · δ(k₂, i₁)`. -/
@[expose]
noncomputable def brentDelta (R : Type*) [Zero R] [One R]
    (i₁ : m) (i₂ : n) (j₁ : n) (j₂ : p) (k₁ : p) (k₂ : m) : R := by
  classical exact if i₂ = j₁ ∧ j₂ = k₁ ∧ k₂ = i₁ then 1 else 0

/-- Classical conditional characterization of `brentDelta`. -/
theorem brentDelta_eq_ite (R : Type*) [Zero R] [One R]
    (i₁ : m) (i₂ : n) (j₁ : n) (j₂ : p) (k₁ : p) (k₂ : m) :
    brentDelta R i₁ i₂ j₁ j₂ k₁ k₂ =
      by classical exact if i₂ = j₁ ∧ j₂ = k₁ ∧ k₂ = i₁ then 1 else 0 :=
  rfl

/-- A scheme `S` satisfies the symmetric `Cᵀ` Brent equations (`eq:brent_eq`, `main.tex:172–181`)
if its trilinear contraction equals `δ(i₂, j₁) · δ(j₂, k₁) · δ(k₂, i₁)` at all indices. -/
def SatisfiesBrent [Semiring R] (S : Scheme R m n p r) : Prop :=
  ∀ (i₁ : m) (i₂ : n) (j₁ : n) (j₂ : p) (k₁ : p) (k₂ : m),
    S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ = brentDelta R i₁ i₂ j₁ j₂ k₁ k₂

/-- A scheme `S` over `R` is exact if `S.eval A B = A * B` for all `A : Matrix m n R` and
`B : Matrix n p R`. -/
def IsExact [Semiring R] [Fintype m] [Fintype n] [Fintype p] (S : Scheme R m n p r) : Prop :=
  ∀ (A : Matrix m n R) (B : Matrix n p R), S.eval A B = A * B

/-- Characterization of `SatisfiesBrent` by its entrywise equation. -/
theorem satisfiesBrent_iff [Semiring R] (S : Scheme R m n p r) :
    S.SatisfiesBrent ↔
      ∀ (i₁ : m) (i₂ : n) (j₁ : n) (j₂ : p) (k₁ : p) (k₂ : m),
        S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ = brentDelta R i₁ i₂ j₁ j₂ k₁ k₂ := by
  rcases S with ⟨U, V, W⟩
  rfl

/-- Characterization of `IsExact` by pointwise matrix multiplication equality. -/
theorem isExact_iff [Semiring R] [Fintype m] [Fintype n] [Fintype p] (S : Scheme R m n p r) :
    S.IsExact ↔ ∀ (A : Matrix m n R) (B : Matrix n p R), S.eval A B = A * B := by
  rcases S with ⟨U, V, W⟩
  rfl

/-- Two schemes with the same trilinear tensor have the same Brent-equation validity. -/
theorem satisfiesBrent_iff_of_tensorEntry_eq [Semiring R] {r₁ r₂ : ℕ}
    {S₁ : Scheme R m n p r₁} {S₂ : Scheme R m n p r₂}
    (h : ∀ i₁ i₂ j₁ j₂ k₁ k₂,
      S₁.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ = S₂.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂) :
    S₁.SatisfiesBrent ↔ S₂.SatisfiesBrent := by
  simp only [SatisfiesBrent, h]

private lemma eval_apply_expanded [CommSemiring R] [Fintype m] [Fintype n] [Fintype p]
    (S : Scheme R m n p r) (A : Matrix m n R) (B : Matrix n p R) (k₂ : m) (k₁ : p) :
    S.eval A B k₂ k₁ =
      ∑ i₁ : m, ∑ i₂ : n, ∑ j₁ : n, ∑ j₂ : p,
        S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ * (A i₁ i₂ * B j₁ j₂) := by
  have hl : ∀ l : Fin r,
      S.W l k₁ k₂ * (S.evalLeft A l * S.evalRight B l) =
        ∑ i₁ : m, ∑ i₂ : n, ∑ j₁ : n, ∑ j₂ : p,
          (S.U l i₁ i₂ * S.V l j₁ j₂ * S.W l k₁ k₂) * (A i₁ i₂ * B j₁ j₂) := by
    intro l
    rw [evalLeft, evalRight, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    ring
  rw [eval_apply, Finset.sum_congr rfl fun l _ ↦ hl l, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [tensorEntry, Finset.sum_mul]

/-- Any scheme over a commutative semiring satisfying the Brent equations computes exact matrix
products (`main.tex:168–182`). -/
theorem isExact_of_satisfiesBrent [CommSemiring R] [Fintype m] [Fintype n] [Fintype p]
    {S : Scheme R m n p r} (h : S.SatisfiesBrent) : S.IsExact := by
  classical
  intro A B
  ext k₂ k₁
  rw [eval_apply_expanded, Matrix.mul_apply]
  have hterm : ∀ (i₁ : m) (i₂ j₁ : n) (j₂ : p),
      S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ * (A i₁ i₂ * B j₁ j₂) =
        if i₂ = j₁ ∧ j₂ = k₁ ∧ k₂ = i₁ then A i₁ i₂ * B j₁ j₂ else 0 := by
    intro i₁ i₂ j₁ j₂
    rw [h i₁ i₂ j₁ j₂ k₁ k₂, brentDelta]
    split_ifs <;> simp
  simp only [hterm]
  rw [Finset.sum_eq_single k₂]
  · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.sum_eq_single i₂]
    · rw [Finset.sum_eq_single k₁]
      · simp
      · intro j₂ _ hj₂
        simp [hj₂]
      · intro hk₁
        exact absurd (Finset.mem_univ k₁) hk₁
    · intro j₁ _ hj₁
      simp [Ne.symm hj₁]
    · intro hi₂
      exact absurd (Finset.mem_univ i₂) hi₂
  · intro i₁ _ hi₁
    simp [Ne.symm hi₁]
  · intro hk₂
    exact absurd (Finset.mem_univ k₂) hk₂

/-- Equivalence between the Brent equations (`eq:brent_eq`) and exact matrix multiplication over
any commutative semiring `R` (`main.tex:168–182`). -/
theorem satisfiesBrent_iff_isExact [CommSemiring R] [Fintype m] [Fintype n] [Fintype p]
    (S : Scheme R m n p r) : S.SatisfiesBrent ↔ S.IsExact := by
  classical
  refine ⟨isExact_of_satisfiesBrent, fun h i₁ i₂ j₁ j₂ k₁ k₂ ↦ ?_⟩
  let E₁ : Matrix m n R := Matrix.of fun a b ↦ if a = i₁ ∧ b = i₂ then 1 else 0
  let E₂ : Matrix n p R := Matrix.of fun c d ↦ if c = j₁ ∧ d = j₂ then 1 else 0
  have hEntry := congrFun (congrFun (h E₁ E₂) k₂) k₁
  rw [eval_apply_expanded, Matrix.mul_apply] at hEntry
  have hLHS :
      (∑ a : m, ∑ b : n, ∑ c : n, ∑ d : p,
        S.tensorEntry a b c d k₁ k₂ * (E₁ a b * E₂ c d)) =
      S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ := by
    rw [Finset.sum_eq_single i₁]
    · rw [Finset.sum_eq_single i₂]
      · rw [Finset.sum_eq_single j₁]
        · rw [Finset.sum_eq_single j₂]
          · simp [E₁, E₂]
          · intro d _ hd
            simp [E₂, hd]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro c _ hc
          simp [E₂, hc]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro b _ hb
        simp [E₁, hb]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro a _ ha
      simp [E₁, ha]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hRHS :
      (∑ x : n, E₁ k₂ x * E₂ x k₁) = brentDelta R i₁ i₂ j₁ j₂ k₁ k₂ := by
    rw [brentDelta]
    by_cases hk₂ : k₂ = i₁
    · subst hk₂
      rw [Finset.sum_eq_single i₂]
      · by_cases hi₂ : i₂ = j₁ <;> by_cases hj₂ : j₂ = k₁ <;>
          simp [E₁, E₂, hi₂, hj₂, eq_comm]
      · intro x _ hx
        simp [E₁, hx]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp [E₁, hk₂]
  rw [hLHS, hRHS] at hEntry
  exact hEntry

end Evaluation

section RingHomTransfer

variable {R R' : Type*} [Semiring R] [Semiring R'] {m n p : Type*} {r : ℕ}

/-- Push a scheme forward along a ring homomorphism `f : R →+* R'`. In particular, any valid
integer (or ternary) scheme transfers to every commutative ring (such as `ℚ`, `ℝ`, or `ZMod 2`). -/
@[expose]
def map (f : R →+* R') (S : Scheme R m n p r) : Scheme R' m n p r where
  U l := (S.U l).map f
  V l := (S.V l).map f
  W l := (S.W l).map f

@[simp]
theorem map_U (f : R →+* R') (S : Scheme R m n p r) (l : Fin r) :
    (S.map f).U l = (S.U l).map f := rfl

@[simp]
theorem map_V (f : R →+* R') (S : Scheme R m n p r) (l : Fin r) :
    (S.map f).V l = (S.V l).map f := rfl

@[simp]
theorem map_W (f : R →+* R') (S : Scheme R m n p r) (l : Fin r) :
    (S.map f).W l = (S.W l).map f := rfl

/-- Mapping a scheme along a ring homomorphism maps every trilinear tensor entry by `f`. -/
theorem tensorEntry_map (f : R →+* R') (S : Scheme R m n p r)
    (i₁ : m) (i₂ : n) (j₁ : n) (j₂ : p) (k₁ : p) (k₂ : m) :
    (S.map f).tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ = f (S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂) := by
  simp only [tensorEntry, map_U, map_V, map_W, Matrix.map_apply, map_sum, map_mul]

/-- Any ring homomorphism preserves the Brent equations (`main.tex:73, 618`). -/
theorem satisfiesBrent_map (f : R →+* R') {S : Scheme R m n p r} (h : S.SatisfiesBrent) :
    (S.map f).SatisfiesBrent := by
  classical
  intro i₁ i₂ j₁ j₂ k₁ k₂
  rw [tensorEntry_map, h i₁ i₂ j₁ j₂ k₁ k₂, brentDelta, brentDelta]
  split_ifs <;> simp

end RingHomTransfer

section IntCastTransfer

variable {m n p : Type*} {r : ℕ}

/-- Casting a valid integer scheme to any ring `R` via `Int.castRingHom R` preserves the Brent
equations (`main.tex:73`: ternary schemes over `ℤ` remain valid over `ℚ`, `ℝ`, and `ZMod 2`). -/
theorem satisfiesBrent_intCast {S : Scheme ℤ m n p r} (h : S.SatisfiesBrent)
    (R : Type*) [Ring R] : (S.map (Int.castRingHom R)).SatisfiesBrent :=
  satisfiesBrent_map (Int.castRingHom R) h

end IntCastTransfer

section PaperLibBridge

variable {m n p : Type*} {r : ℕ}

/-- Convert a `Cᵀ`-convention integer scheme to `PaperLib`'s `Matrix.BilinearMulScheme` by
transposing `W l`. -/
@[expose]
def toBilinearMulScheme (S : Scheme ℤ m n p r) : Matrix.BilinearMulScheme m n p r where
  leftWeight := S.U
  rightWeight := S.V
  outWeight l := (S.W l).transpose

/-- Convert `PaperLib`'s `Matrix.BilinearMulScheme` to the paper's `Cᵀ`-convention `Scheme ℤ` by
transposing `outWeight l`. -/
@[expose]
def ofBilinearMulScheme (B : Matrix.BilinearMulScheme m n p r) : Scheme ℤ m n p r where
  U := B.leftWeight
  V := B.rightWeight
  W l := (B.outWeight l).transpose

/-- Canonical equivalence between `Scheme ℤ m n p r` (`Cᵀ` layout) and
`Matrix.BilinearMulScheme m n p r` (`C` layout) from `PaperLib`. -/
@[expose]
def equivBilinearMulScheme : Scheme ℤ m n p r ≃ Matrix.BilinearMulScheme m n p r where
  toFun := toBilinearMulScheme
  invFun := ofBilinearMulScheme
  left_inv S := by
    ext l i j <;> rfl
  right_inv B := by
    ext l i j <;> rfl

/-- Evaluation of `Scheme ℤ` over `ℤ` coincides with `Matrix.BilinearMulScheme.eval`. -/
theorem eval_eq_toBilinearMulScheme_eval [Fintype m] [Fintype n] [Fintype p]
    (S : Scheme ℤ m n p r) (A : Matrix m n ℤ) (B : Matrix n p ℤ) :
    S.eval A B = S.toBilinearMulScheme.eval A B := by
  rcases S with ⟨U, V, W⟩
  ext i k
  simp [eval_apply, evalLeft, evalRight, toBilinearMulScheme,
    Matrix.BilinearMulScheme.eval_apply, Matrix.BilinearMulScheme.evalLeft_def,
    Matrix.BilinearMulScheme.evalRight_def]

/-- The symmetric `Cᵀ` Brent equations on `Scheme ℤ` are equivalent to
`Matrix.BilinearMulScheme.SatisfiesBrent` in `PaperLib`. -/
theorem satisfiesBrent_iff_toBilinearMulScheme (S : Scheme ℤ m n p r) :
    S.SatisfiesBrent ↔ S.toBilinearMulScheme.SatisfiesBrent := by
  classical
  constructor
  · intro h i a b c j d
    have h' := h a b c d j i
    simp only [tensorEntry, brentDelta] at h'
    simp only [toBilinearMulScheme, Matrix.transpose_apply]
    have hmul :
        (∑ l : Fin r, S.W l j i * S.U l a b * S.V l c d) =
          ∑ l : Fin r, S.U l a b * S.V l c d * S.W l j i :=
      Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hmul, h']
    congr 1
    exact propext ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩⟩
  · intro h i₁ i₂ j₁ j₂ k₁ k₂
    have h' := h k₂ i₁ i₂ j₁ k₁ j₂
    simp only [toBilinearMulScheme, Matrix.transpose_apply] at h'
    simp only [tensorEntry, brentDelta]
    have hmul :
        (∑ l : Fin r, S.U l i₁ i₂ * S.V l j₁ j₂ * S.W l k₁ k₂) =
          ∑ l : Fin r, S.W l k₁ k₂ * S.U l i₁ i₂ * S.V l j₁ j₂ :=
      Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hmul, h']
    congr 1
    exact propext ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩⟩

/-- Any Brent-satisfying integer scheme is universally exact over every associative (possibly
noncommutative) ring `R`, via `PaperLib.LinearAlgebra.Matrix.BilinearScheme`. -/
theorem toBilinearMulScheme_isExact_of_satisfiesBrent [Fintype m] [Fintype n] [Fintype p]
    {S : Scheme ℤ m n p r} (h : S.SatisfiesBrent) :
    S.toBilinearMulScheme.IsExact :=
  Matrix.BilinearMulScheme.isExact_of_satisfiesBrent
    ((satisfiesBrent_iff_toBilinearMulScheme S).mp h)

/-- Canonical schoolbook `(m, n, p : m * n * p)` scheme recalled from `PaperLib`. -/
@[expose]
def standard (m n p : ℕ) : Scheme ℤ (Fin m) (Fin n) (Fin p) (m * n * p) :=
  ofBilinearMulScheme (Matrix.BilinearMulScheme.standard m n p)

/-- Strassen's `(2, 2, 2 : 7)` ternary scheme recalled from `PaperLib`. -/
@[expose]
def strassen : Scheme ℤ (Fin 2) (Fin 2) (Fin 2) 7 :=
  ofBilinearMulScheme Matrix.BilinearMulScheme.strassen

/-- The schoolbook scheme satisfies the symmetric Brent equations. -/
theorem satisfiesBrent_standard (m n p : ℕ) : (standard m n p).SatisfiesBrent := by
  rw [satisfiesBrent_iff_toBilinearMulScheme]
  simpa [standard, toBilinearMulScheme, ofBilinearMulScheme] using
    Matrix.BilinearMulScheme.satisfiesBrent_standard m n p

/-- Strassen's `(2, 2, 2 : 7)` scheme satisfies the symmetric Brent equations. -/
theorem satisfiesBrent_strassen : strassen.SatisfiesBrent := by
  rw [satisfiesBrent_iff_toBilinearMulScheme]
  simpa [strassen, toBilinearMulScheme, ofBilinearMulScheme] using
    Matrix.BilinearMulScheme.satisfiesBrent_strassen

end PaperLibBridge

section CslibTensorBridge

variable {R : Type*} {m n p r : ℕ}

/-- The order-3 tensor in `Cslib.Tensor` realized by a scheme `S : Scheme R (Fin m) (Fin n)
(Fin p) r`. -/
@[expose]
def toCslibTensor [Semiring R] (S : Scheme R (Fin m) (Fin n) (Fin p) r) :
    Cslib.Tensor R (Fin m × Fin n) (Fin n × Fin p) (Fin m × Fin p) :=
  fun a b c ↦ S.tensorEntry a.1 a.2 b.1 b.2 c.2 c.1

/-- A scheme satisfies the Brent equations iff its realized `Cslib.Tensor` equals the canonical
matrix multiplication tensor `Cslib.Tensor.mm m n p`. -/
theorem satisfiesBrent_iff_toCslibTensor_eq_mm [Semiring R]
    (S : Scheme R (Fin m) (Fin n) (Fin p) r) :
    S.SatisfiesBrent ↔ S.toCslibTensor = Cslib.Tensor.mm m n p := by
  classical
  constructor
  · intro h
    funext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨k₂, k₁⟩
    simp only [toCslibTensor, Cslib.Tensor.mm_apply]
    rw [h i₁ i₂ j₁ j₂ k₁ k₂, brentDelta]
    congr 1
    exact propext ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3.symm, h1, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1.symm⟩⟩
  · intro h i₁ i₂ j₁ j₂ k₁ k₂
    have h' := congrFun (congrFun (congrFun h (i₁, i₂)) (j₁, j₂)) (k₂, k₁)
    simp only [toCslibTensor, Cslib.Tensor.mm_apply] at h'
    rw [h', brentDelta]
    congr 1
    exact propext ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1.symm⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h3.symm, h1, h2⟩⟩

/-- Every rank-`r` Brent-satisfying scheme certifies `Cslib.Tensor.Rank r (Cslib.Tensor.mm m n p)`
in `CslibFrontier`. -/
theorem rank_mm_of_satisfiesBrent [CommSemiring R]
    {S : Scheme R (Fin m) (Fin n) (Fin p) r} (h : S.SatisfiesBrent) :
    Cslib.Tensor.Rank r (Cslib.Tensor.mm m n p : Cslib.Tensor R _ _ _) := by
  refine ⟨Matrix.of (fun l a ↦ S.U l a.1 a.2), Matrix.of (fun l b ↦ S.V l b.1 b.2),
    Matrix.of (fun c l ↦ S.W l c.2 c.1), ?_⟩
  funext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨k₂, k₁⟩
  rw [Cslib.Tensor.restrict_unit]
  have hEq := congrFun (congrFun (congrFun
    ((satisfiesBrent_iff_toCslibTensor_eq_mm S).mp h) (i₁, i₂)) (j₁, j₂)) (k₂, k₁)
  simpa [toCslibTensor, tensorEntry] using hEq

/-- Existence of a rank-`r` Brent-satisfying scheme over `R` is equivalent to
`Cslib.Tensor.Rank r (Cslib.Tensor.mm m n p)` in `CslibFrontier`. -/
theorem exists_satisfiesBrent_iff_rank_mm [CommSemiring R] :
    (∃ S : Scheme R (Fin m) (Fin n) (Fin p) r, S.SatisfiesBrent) ↔
      Cslib.Tensor.Rank r (Cslib.Tensor.mm m n p : Cslib.Tensor R _ _ _) := by
  constructor
  · rintro ⟨S, hS⟩
    exact rank_mm_of_satisfiesBrent hS
  · rintro ⟨α, β, γ, hγ⟩
    refine ⟨⟨fun l ↦ Matrix.of fun i j ↦ α l (i, j),
      fun l ↦ Matrix.of fun j k ↦ β l (j, k),
      fun l ↦ Matrix.of fun k i ↦ γ (i, k) l⟩, ?_⟩
    rw [satisfiesBrent_iff_toCslibTensor_eq_mm]
    funext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨k₂, k₁⟩
    have hEq := congrFun (congrFun (congrFun hγ (i₁, i₂)) (j₁, j₂)) (k₂, k₁)
    rw [Cslib.Tensor.restrict_unit] at hEq
    simpa [toCslibTensor, tensorEntry] using hEq

end CslibTensorBridge

section TernaryAndComplexity

variable {m n p : Type*} {r : ℕ}

/-- Membership in the ternary integer coefficient set `Z_T = {-1, 0, 1}` (`main.tex:100`). -/
@[expose]
def IsTernaryVal (x : ℤ) : Prop :=
  x = -1 ∨ x = 0 ∨ x = 1

/-- Every entry of a matrix `M` belongs to `Z_T = {-1, 0, 1}`. -/
@[expose]
def IsTernaryMat {a b : Type*} (M : Matrix a b ℤ) : Prop :=
  ∀ i j, IsTernaryVal (M i j)

/-- A scheme `S` over `ℤ` is ternary (`Z_T = {-1, 0, 1}`, `main.tex:255`) if every coefficient of
`U`, `V`, and `W` lies in `{-1, 0, 1}`. -/
def IsTernary (S : Scheme ℤ m n p r) : Prop :=
  (∀ l, IsTernaryMat (S.U l)) ∧ (∀ l, IsTernaryMat (S.V l)) ∧ (∀ l, IsTernaryMat (S.W l))

/-- Characterization of `Scheme.IsTernaryVal`. -/
theorem isTernaryVal_iff (x : ℤ) : IsTernaryVal x ↔ x = -1 ∨ x = 0 ∨ x = 1 :=
  Iff.rfl

/-- Characterization of `Scheme.IsTernaryMat`. -/
theorem isTernaryMat_iff {a b : Type*} (M : Matrix a b ℤ) :
    IsTernaryMat M ↔ ∀ i j, IsTernaryVal (M i j) :=
  Iff.rfl

/-- Characterization of `Scheme.IsTernary` by componentwise matrix ternarity. -/
theorem isTernary_iff (S : Scheme ℤ m n p r) :
    S.IsTernary ↔
      (∀ l, IsTernaryMat (S.U l)) ∧ (∀ l, IsTernaryMat (S.V l)) ∧ (∀ l, IsTernaryMat (S.W l)) := by
  rcases S with ⟨U, V, W⟩
  rfl

/-- `IsTernaryVal x` is equivalent to set membership `x ∈ ({-1, 0, 1} : Set ℤ)`. -/
theorem isTernaryVal_iff_mem (x : ℤ) : IsTernaryVal x ↔ x ∈ ({-1, 0, 1} : Set ℤ) := by
  simp [IsTernaryVal]

/-- Ternarity of `Scheme ℤ` coincides with `Matrix.BilinearMulScheme.IsTernary` in `PaperLib`. -/
theorem isTernary_iff_toBilinearMulScheme (S : Scheme ℤ m n p r) :
    S.IsTernary ↔ S.toBilinearMulScheme.IsTernary := by
  constructor
  · rintro ⟨hU, hV, hW⟩
    exact ⟨fun l i j ↦ (isTernaryVal_iff_mem _).mp (hU l i j),
      fun l j k ↦ (isTernaryVal_iff_mem _).mp (hV l j k),
      fun l i k ↦ (isTernaryVal_iff_mem _).mp (hW l k i)⟩
  · rintro ⟨hU, hV, hW⟩
    exact ⟨fun l i j ↦ (isTernaryVal_iff_mem _).mpr (hU l i j),
      fun l j k ↦ (isTernaryVal_iff_mem _).mpr (hV l j k),
      fun l k i ↦ (isTernaryVal_iff_mem _).mpr (hW l i k)⟩

/-- The product of two ternary integers is ternary. -/
theorem isTernaryVal_mul {x y : ℤ} (hx : IsTernaryVal x) (hy : IsTernaryVal y) :
    IsTernaryVal (x * y) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp [IsTernaryVal]

/-- The negation of a ternary integer is ternary. -/
theorem isTernaryVal_neg {x : ℤ} (hx : IsTernaryVal x) : IsTernaryVal (-x) := by
  rcases hx with rfl | rfl | rfl <;> simp [IsTernaryVal]

/-- `0` is ternary. -/
@[simp]
theorem isTernaryVal_zero : IsTernaryVal 0 := by simp [IsTernaryVal]

/-- `1` is ternary. -/
@[simp]
theorem isTernaryVal_one : IsTernaryVal 1 := by simp [IsTernaryVal]

/-- `-1` is ternary. -/
@[simp]
theorem isTernaryVal_neg_one : IsTernaryVal (-1) := by simp [IsTernaryVal]

/-- The schoolbook scheme is ternary. -/
theorem isTernary_standard (m n p : ℕ) : (standard m n p).IsTernary := by
  rw [isTernary_iff_toBilinearMulScheme]
  simpa [standard, toBilinearMulScheme, ofBilinearMulScheme] using
    Matrix.BilinearMulScheme.isTernary_standard m n p

/-- Strassen's `(2, 2, 2 : 7)` scheme is ternary. -/
theorem isTernary_strassen : strassen.IsTernary := by
  rw [isTernary_iff_toBilinearMulScheme]
  simpa [strassen, toBilinearMulScheme, ofBilinearMulScheme] using
    Matrix.BilinearMulScheme.isTernary_strassen

/-- Number of nonzero entries of a matrix `M`. -/
@[expose]
def matrixNnz {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℤ) : ℕ :=
  (Finset.univ.filter fun q : a × b ↦ M q.1 q.2 ≠ 0).card

/-- Total number of nonzero coefficients across all three tensors `U`, `V`, `W` of `S`. -/
@[expose]
def totalNnz [Fintype m] [Fintype n] [Fintype p] (S : Scheme ℤ m n p r) : ℕ :=
  (∑ l : Fin r, matrixNnz (S.U l)) +
  (∑ l : Fin r, matrixNnz (S.V l)) +
  (∑ l : Fin r, matrixNnz (S.W l))

/-- Naive unshared addition/subtraction complexity of `S` (`main.tex:96, 712`), agreeing with
`Matrix.BilinearMulScheme.naiveAddCost` in `PaperLib`. -/
@[expose]
def naiveAddCost [Fintype m] [Fintype n] [Fintype p] (S : Scheme ℤ m n p r) : ℕ :=
  (∑ l : Fin r, Matrix.BilinearMulScheme.linearFormNaiveAddCost fun q : m × n ↦ S.U l q.1 q.2) +
  (∑ l : Fin r, Matrix.BilinearMulScheme.linearFormNaiveAddCost fun q : n × p ↦ S.V l q.1 q.2) +
  (∑ k : p, ∑ i : m, Matrix.BilinearMulScheme.linearFormNaiveAddCost fun l : Fin r ↦ S.W l k i)

/-- `Scheme.naiveAddCost` agrees identically with `Matrix.BilinearMulScheme.naiveAddCost`. -/
theorem naiveAddCost_eq_toBilinearMulScheme [Fintype m] [Fintype n] [Fintype p]
    (S : Scheme ℤ m n p r) :
    S.naiveAddCost = S.toBilinearMulScheme.naiveAddCost := by
  change
    (∑ l : Fin r,
      Matrix.BilinearMulScheme.linearFormNaiveAddCost fun q : m × n ↦ S.U l q.1 q.2) +
    (∑ l : Fin r,
      Matrix.BilinearMulScheme.linearFormNaiveAddCost fun q : n × p ↦ S.V l q.1 q.2) +
    (∑ k : p, ∑ i : m,
      Matrix.BilinearMulScheme.linearFormNaiveAddCost fun l : Fin r ↦ S.W l k i) =
    (∑ l : Fin r,
      Matrix.BilinearMulScheme.linearFormNaiveAddCost fun q : m × n ↦ S.U l q.1 q.2) +
    (∑ l : Fin r,
      Matrix.BilinearMulScheme.linearFormNaiveAddCost fun q : n × p ↦ S.V l q.1 q.2) +
    (∑ i : m, ∑ k : p,
      Matrix.BilinearMulScheme.linearFormNaiveAddCost fun l : Fin r ↦ S.W l k i)
  congr 1
  exact Finset.sum_comm

/-- Strassen's scheme has naive additive complexity `18`. -/
theorem naiveAddCost_strassen : strassen.naiveAddCost = 18 := by
  rw [naiveAddCost_eq_toBilinearMulScheme]
  simpa [strassen, toBilinearMulScheme, ofBilinearMulScheme] using
    Matrix.BilinearMulScheme.naiveAddCost_strassen

/-- In any Brent-satisfying scheme with `Nonempty n`, every output position `(k, i)` receives at
least one nonzero coefficient `W l k i`. -/
theorem exists_W_ne_zero_of_satisfiesBrent {R : Type*} [Semiring R] [Nontrivial R] [Nonempty n]
    {S : Scheme R m n p r} (hS : S.SatisfiesBrent) (k : p) (i : m) :
    ∃ l : Fin r, S.W l k i ≠ 0 := by
  classical
  obtain ⟨j⟩ := ‹Nonempty n›
  by_contra hall
  push Not at hall
  have hzero : S.tensorEntry i j j k k i = 0 := by
    simp [tensorEntry, hall]
  have hone : S.tensorEntry i j j k k i = 1 := by
    simpa [brentDelta] using hS i j j k k i
  exact zero_ne_one (hzero.symm.trans hone)

private lemma sum_sub_one_add_card {ι : Type*} [Fintype ι] (f : ι → ℕ) (hf : ∀ x, 1 ≤ f x) :
    (∑ x : ι, (f x - 1)) + Fintype.card ι = ∑ x : ι, f x := by
  have h1 : ∀ x : ι, f x - 1 + 1 = f x := fun x ↦ Nat.sub_add_cancel (hf x)
  calc
    (∑ x : ι, (f x - 1)) + Fintype.card ι
      = ∑ x : ι, (f x - 1 + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    _ = ∑ x : ι, f x := Finset.sum_congr rfl fun x _ ↦ h1 x

private lemma sum_matrixNnz_W_eq [Fintype m] [Fintype p] (W : Fin r → Matrix p m ℤ) :
    (∑ l : Fin r, matrixNnz (W l)) =
      ∑ k : p, ∑ i : m, (Finset.univ.filter fun l : Fin r ↦ W l k i ≠ 0).card := by
  have hcard : ∀ l : Fin r,
      matrixNnz (W l) = ∑ k : p, ∑ i : m, if W l k i ≠ 0 then 1 else 0 := by
    intro l
    rw [matrixNnz, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [hcard]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.card_filter]

/-- Closed-form additive-complexity identity (`main.tex:712`): for any Brent-satisfying scheme with
`Nonempty n` and no identically zero `U l` or `V l` matrices,
`naiveAddCost S + 2 * r + |m| * |p| = totalNnz S`. -/
theorem naiveAddCost_add_eq_totalNnz [Fintype m] [Fintype n] [Fintype p] [Nonempty n]
    {S : Scheme ℤ m n p r} (hS : S.SatisfiesBrent)
    (hU : ∀ l, S.U l ≠ 0) (hV : ∀ l, S.V l ≠ 0) :
    S.naiveAddCost + 2 * r + Fintype.card m * Fintype.card p = S.totalNnz := by
  have hUpos : ∀ l : Fin r, 1 ≤ matrixNnz (S.U l) := by
    intro l
    have hex : ∃ i j, S.U l i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hU l (Matrix.ext fun i j ↦ h i j)
    rcases hex with ⟨i, j, hij⟩
    exact Finset.card_pos.mpr ⟨(i, j), by simp [hij]⟩
  have hVpos : ∀ l : Fin r, 1 ≤ matrixNnz (S.V l) := by
    intro l
    have hex : ∃ j k, S.V l j k ≠ 0 := by
      by_contra h
      push Not at h
      exact hV l (Matrix.ext fun j k ↦ h j k)
    rcases hex with ⟨j, k, hjk⟩
    exact Finset.card_pos.mpr ⟨(j, k), by simp [hjk]⟩
  have hWpos : ∀ k : p, ∀ i : m,
      1 ≤ (Finset.univ.filter fun l : Fin r ↦ S.W l k i ≠ 0).card := by
    intro k i
    obtain ⟨l, hl⟩ := exists_W_ne_zero_of_satisfiesBrent hS k i
    exact Finset.card_pos.mpr ⟨l, by simp [hl]⟩
  have hUsum :
      (∑ l : Fin r, (matrixNnz (S.U l) - 1)) + r = ∑ l : Fin r, matrixNnz (S.U l) := by
    simpa [Fintype.card_fin] using sum_sub_one_add_card (fun l ↦ matrixNnz (S.U l)) hUpos
  have hVsum :
      (∑ l : Fin r, (matrixNnz (S.V l) - 1)) + r = ∑ l : Fin r, matrixNnz (S.V l) := by
    simpa [Fintype.card_fin] using sum_sub_one_add_card (fun l ↦ matrixNnz (S.V l)) hVpos
  have hWsum :
      (∑ k : p, ∑ i : m, ((Finset.univ.filter fun l : Fin r ↦ S.W l k i ≠ 0).card - 1)) +
        Fintype.card m * Fintype.card p = ∑ l : Fin r, matrixNnz (S.W l) := by
    have hinner : ∀ k : p,
        (∑ i : m, ((Finset.univ.filter fun l : Fin r ↦ S.W l k i ≠ 0).card - 1)) +
          Fintype.card m =
        ∑ i : m, (Finset.univ.filter fun l : Fin r ↦ S.W l k i ≠ 0).card := fun k ↦
      sum_sub_one_add_card (fun i ↦ (Finset.univ.filter fun l : Fin r ↦ S.W l k i ≠ 0).card)
        (hWpos k)
    rw [sum_matrixNnz_W_eq]
    calc
      (∑ k : p, ∑ i : m, ((Finset.univ.filter fun l : Fin r ↦ S.W l k i ≠ 0).card - 1)) +
          Fintype.card m * Fintype.card p
        = ∑ k : p, ((∑ i : m, ((Finset.univ.filter fun l : Fin r ↦ S.W l k i ≠ 0).card - 1)) +
            Fintype.card m) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
              mul_comm]
      _ = ∑ k : p, ∑ i : m, (Finset.univ.filter fun l : Fin r ↦ S.W l k i ≠ 0).card :=
          Finset.sum_congr rfl fun k _ ↦ hinner k
  have hCost : S.naiveAddCost =
      (∑ l : Fin r, (matrixNnz (S.U l) - 1)) +
      (∑ l : Fin r, (matrixNnz (S.V l) - 1)) +
      (∑ k : p, ∑ i : m, ((Finset.univ.filter fun l : Fin r ↦ S.W l k i ≠ 0).card - 1)) := rfl
  rw [hCost, totalNnz]
  omega

/-- The paper's exact subtraction formula `naiveAddCost = nnz - 2*r - m*p` (`main.tex:712`). -/
theorem naiveAddCost_eq_totalNnz_sub [Fintype m] [Fintype n] [Fintype p] [Nonempty n]
    {S : Scheme ℤ m n p r} (hS : S.SatisfiesBrent)
    (hU : ∀ l, S.U l ≠ 0) (hV : ∀ l, S.V l ≠ 0) :
    S.naiveAddCost = S.totalNnz - 2 * r - Fintype.card m * Fintype.card p := by
  have h := naiveAddCost_add_eq_totalNnz hS hU hV
  omega

end TernaryAndComplexity

section Symmetries

variable {R : Type*} {m n p : Type*} {r : ℕ}

/-- Cyclic left shift `(U, V, W) ↦ (V, W, U)`, mapping format `(m, n, p)` to `(n, p, m)`. -/
@[expose]
def cycleLeft (S : Scheme R m n p r) : Scheme R n p m r where
  U := S.V
  V := S.W
  W := S.U

/-- Cyclic right shift `(U, V, W) ↦ (W, U, V)`, mapping format `(m, n, p)` to `(p, m, n)`. -/
@[expose]
def cycleRight (S : Scheme R m n p r) : Scheme R p m n r where
  U := S.W
  V := S.U
  W := S.V

/-- Factor swap `(U, V, W) ↦ (Vᵀ, Uᵀ, Wᵀ)`, mapping format `(m, n, p)` to `(p, n, m)`. -/
@[expose]
def swapUV (S : Scheme R m n p r) : Scheme R p n m r where
  U l := (S.V l).transpose
  V l := (S.U l).transpose
  W l := (S.W l).transpose

/-- Factor swap `(U, V, W) ↦ (Uᵀ, Wᵀ, Vᵀ)`, mapping format `(m, n, p)` to `(n, m, p)`. -/
@[expose]
def swapVW (S : Scheme R m n p r) : Scheme R n m p r where
  U l := (S.U l).transpose
  V l := (S.W l).transpose
  W l := (S.V l).transpose

/-- Factor swap `(U, V, W) ↦ (Wᵀ, Vᵀ, Uᵀ)`, mapping format `(m, n, p)` to `(m, p, n)`.
This is the paper's `swap_sizes` meta operator (`main.tex:311`). -/
@[expose]
def swapUW (S : Scheme R m n p r) : Scheme R m p n r where
  U l := (S.W l).transpose
  V l := (S.V l).transpose
  W l := (S.U l).transpose

/-- Permute the `r` rank-one summands of a scheme by `σ : Equiv.Perm (Fin r)`. -/
@[expose]
def permuteTerms (S : Scheme R m n p r) (σ : Equiv.Perm (Fin r)) : Scheme R m n p r where
  U l := S.U (σ l)
  V l := S.V (σ l)
  W l := S.W (σ l)

/-- Diagonal rescaling `(α l • U l, β l • V l, γ l • W l)` (`main.tex:485`). -/
@[expose]
def rescale [CommSemiring R] (S : Scheme R m n p r) (α β γ : Fin r → R) : Scheme R m n p r where
  U l := α l • S.U l
  V l := β l • S.V l
  W l := γ l • S.W l

@[simp]
theorem cycleLeft_U (S : Scheme R m n p r) (l : Fin r) : S.cycleLeft.U l = S.V l := rfl

@[simp]
theorem cycleLeft_V (S : Scheme R m n p r) (l : Fin r) : S.cycleLeft.V l = S.W l := rfl

@[simp]
theorem cycleLeft_W (S : Scheme R m n p r) (l : Fin r) : S.cycleLeft.W l = S.U l := rfl

@[simp]
theorem cycleRight_U (S : Scheme R m n p r) (l : Fin r) : S.cycleRight.U l = S.W l := rfl

@[simp]
theorem cycleRight_V (S : Scheme R m n p r) (l : Fin r) : S.cycleRight.V l = S.U l := rfl

@[simp]
theorem cycleRight_W (S : Scheme R m n p r) (l : Fin r) : S.cycleRight.W l = S.V l := rfl

@[simp]
theorem swapUV_U (S : Scheme R m n p r) (l : Fin r) : S.swapUV.U l = (S.V l).transpose := rfl

@[simp]
theorem swapUV_V (S : Scheme R m n p r) (l : Fin r) : S.swapUV.V l = (S.U l).transpose := rfl

@[simp]
theorem swapUV_W (S : Scheme R m n p r) (l : Fin r) : S.swapUV.W l = (S.W l).transpose := rfl

@[simp]
theorem swapVW_U (S : Scheme R m n p r) (l : Fin r) : S.swapVW.U l = (S.U l).transpose := rfl

@[simp]
theorem swapVW_V (S : Scheme R m n p r) (l : Fin r) : S.swapVW.V l = (S.W l).transpose := rfl

@[simp]
theorem swapVW_W (S : Scheme R m n p r) (l : Fin r) : S.swapVW.W l = (S.V l).transpose := rfl

@[simp]
theorem swapUW_U (S : Scheme R m n p r) (l : Fin r) : S.swapUW.U l = (S.W l).transpose := rfl

@[simp]
theorem swapUW_V (S : Scheme R m n p r) (l : Fin r) : S.swapUW.V l = (S.V l).transpose := rfl

@[simp]
theorem swapUW_W (S : Scheme R m n p r) (l : Fin r) : S.swapUW.W l = (S.U l).transpose := rfl

@[simp]
theorem permuteTerms_U (S : Scheme R m n p r) (σ : Equiv.Perm (Fin r)) (l : Fin r) :
    (S.permuteTerms σ).U l = S.U (σ l) := rfl

@[simp]
theorem permuteTerms_V (S : Scheme R m n p r) (σ : Equiv.Perm (Fin r)) (l : Fin r) :
    (S.permuteTerms σ).V l = S.V (σ l) := rfl

@[simp]
theorem permuteTerms_W (S : Scheme R m n p r) (σ : Equiv.Perm (Fin r)) (l : Fin r) :
    (S.permuteTerms σ).W l = S.W (σ l) := rfl

@[simp]
theorem rescale_U [CommSemiring R] (S : Scheme R m n p r) (α β γ : Fin r → R) (l : Fin r) :
    (S.rescale α β γ).U l = α l • S.U l := rfl

@[simp]
theorem rescale_V [CommSemiring R] (S : Scheme R m n p r) (α β γ : Fin r → R) (l : Fin r) :
    (S.rescale α β γ).V l = β l • S.V l := rfl

@[simp]
theorem rescale_W [CommSemiring R] (S : Scheme R m n p r) (α β γ : Fin r → R) (l : Fin r) :
    (S.rescale α β γ).W l = γ l • S.W l := rfl

@[simp]
theorem cycleRight_cycleLeft (S : Scheme R m n p r) : S.cycleLeft.cycleRight = S := rfl

@[simp]
theorem cycleLeft_cycleRight (S : Scheme R m n p r) : S.cycleRight.cycleLeft = S := rfl

@[simp]
theorem swapUV_swapUV (S : Scheme R m n p r) : S.swapUV.swapUV = S := by
  rcases S with ⟨U, V, W⟩
  ext l i j <;> rfl

@[simp]
theorem swapVW_swapVW (S : Scheme R m n p r) : S.swapVW.swapVW = S := by
  rcases S with ⟨U, V, W⟩
  ext l i j <;> rfl

@[simp]
theorem swapUW_swapUW (S : Scheme R m n p r) : S.swapUW.swapUW = S := by
  rcases S with ⟨U, V, W⟩
  ext l i j <;> rfl

/-- Cyclic left shift preserves the symmetric Brent equations. -/
theorem satisfiesBrent_cycleLeft [CommSemiring R] {S : Scheme R m n p r} (h : S.SatisfiesBrent) :
    S.cycleLeft.SatisfiesBrent := by
  classical
  intro i₁ i₂ j₁ j₂ k₁ k₂
  have h' := h k₁ k₂ i₁ i₂ j₁ j₂
  simp only [cycleLeft, tensorEntry, brentDelta] at h' ⊢
  have hmul :
      (∑ l : Fin r, S.V l i₁ i₂ * S.W l j₁ j₂ * S.U l k₁ k₂) =
        ∑ l : Fin r, S.U l k₁ k₂ * S.V l i₁ i₂ * S.W l j₁ j₂ :=
    Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hmul, h']
  congr 1
  exact propext ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩⟩

/-- Cyclic right shift preserves the symmetric Brent equations. -/
theorem satisfiesBrent_cycleRight [CommSemiring R] {S : Scheme R m n p r} (h : S.SatisfiesBrent) :
    S.cycleRight.SatisfiesBrent := by
  have h2 := satisfiesBrent_cycleLeft (satisfiesBrent_cycleLeft h)
  exact h2

/-- `swapUV` preserves the symmetric Brent equations. -/
theorem satisfiesBrent_swapUV [CommSemiring R] {S : Scheme R m n p r} (h : S.SatisfiesBrent) :
    S.swapUV.SatisfiesBrent := by
  classical
  intro i₁ i₂ j₁ j₂ k₁ k₂
  have h' := h j₂ j₁ i₂ i₁ k₂ k₁
  simp only [swapUV, Matrix.transpose_apply, tensorEntry, brentDelta] at h' ⊢
  have hmul :
      (∑ l : Fin r, S.V l i₂ i₁ * S.U l j₂ j₁ * S.W l k₂ k₁) =
        ∑ l : Fin r, S.U l j₂ j₁ * S.V l i₂ i₁ * S.W l k₂ k₁ :=
    Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hmul, h']
  congr 1
  exact propext ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3.symm, h2.symm⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3.symm, h2.symm⟩⟩

/-- `swapVW` preserves the symmetric Brent equations. -/
theorem satisfiesBrent_swapVW [CommSemiring R] {S : Scheme R m n p r} (h : S.SatisfiesBrent) :
    S.swapVW.SatisfiesBrent :=
  satisfiesBrent_swapUV (satisfiesBrent_cycleRight h)

/-- `swapUW` (swap sizes `(m, n, p) → (m, p, n)`) preserves the symmetric Brent equations. -/
theorem satisfiesBrent_swapUW [CommSemiring R] {S : Scheme R m n p r} (h : S.SatisfiesBrent) :
    S.swapUW.SatisfiesBrent :=
  satisfiesBrent_swapUV (satisfiesBrent_cycleLeft h)

/-- All `S₃` factor symmetries preserve ternarity. -/
theorem isTernary_cycleLeft {S : Scheme ℤ m n p r} (h : S.IsTernary) : S.cycleLeft.IsTernary :=
  ⟨h.2.1, h.2.2, h.1⟩

/-- Cyclic right shift preserves ternarity. -/
theorem isTernary_cycleRight {S : Scheme ℤ m n p r} (h : S.IsTernary) : S.cycleRight.IsTernary :=
  ⟨h.2.2, h.1, h.2.1⟩

/-- `swapUV` preserves ternarity. -/
theorem isTernary_swapUV {S : Scheme ℤ m n p r} (h : S.IsTernary) : S.swapUV.IsTernary :=
  ⟨fun l i j ↦ h.2.1 l j i, fun l i j ↦ h.1 l j i, fun l i j ↦ h.2.2 l j i⟩

/-- `swapVW` preserves ternarity. -/
theorem isTernary_swapVW {S : Scheme ℤ m n p r} (h : S.IsTernary) : S.swapVW.IsTernary :=
  ⟨fun l i j ↦ h.1 l j i, fun l i j ↦ h.2.2 l j i, fun l i j ↦ h.2.1 l j i⟩

/-- `swapUW` preserves ternarity. -/
theorem isTernary_swapUW {S : Scheme ℤ m n p r} (h : S.IsTernary) : S.swapUW.IsTernary :=
  ⟨fun l i j ↦ h.2.2 l j i, fun l i j ↦ h.2.1 l j i, fun l i j ↦ h.1 l j i⟩

/-- Permuting the `r` summands preserves the trilinear tensor. -/
theorem tensorEntry_permuteTerms [Semiring R] (S : Scheme R m n p r) (σ : Equiv.Perm (Fin r))
    (i₁ : m) (i₂ : n) (j₁ : n) (j₂ : p) (k₁ : p) (k₂ : m) :
    (S.permuteTerms σ).tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ = S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ :=
  Equiv.sum_comp σ fun l ↦ S.U l i₁ i₂ * S.V l j₁ j₂ * S.W l k₁ k₂

/-- Permuting the `r` summands preserves the Brent equations. -/
theorem satisfiesBrent_permuteTerms [Semiring R] {S : Scheme R m n p r} (σ : Equiv.Perm (Fin r))
    (h : S.SatisfiesBrent) : (S.permuteTerms σ).SatisfiesBrent :=
  (satisfiesBrent_iff_of_tensorEntry_eq (tensorEntry_permuteTerms S σ)).mpr h

/-- Permuting the `r` summands preserves ternarity. -/
theorem isTernary_permuteTerms {S : Scheme ℤ m n p r} (σ : Equiv.Perm (Fin r))
    (h : S.IsTernary) : (S.permuteTerms σ).IsTernary :=
  ⟨fun l ↦ h.1 (σ l), fun l ↦ h.2.1 (σ l), fun l ↦ h.2.2 (σ l)⟩

/-- Diagonal rescaling with `α l * β l * γ l = 1` preserves the trilinear tensor
(`main.tex:485`). -/
theorem tensorEntry_rescale [CommSemiring R] (S : Scheme R m n p r) (α β γ : Fin r → R)
    (hprod : ∀ l, α l * β l * γ l = 1)
    (i₁ : m) (i₂ : n) (j₁ : n) (j₂ : p) (k₁ : p) (k₂ : m) :
    (S.rescale α β γ).tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ = S.tensorEntry i₁ i₂ j₁ j₂ k₁ k₂ := by
  simp only [rescale, tensorEntry, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc
    α l * S.U l i₁ i₂ * (β l * S.V l j₁ j₂) * (γ l * S.W l k₁ k₂)
      = (α l * β l * γ l) * (S.U l i₁ i₂ * S.V l j₁ j₂ * S.W l k₁ k₂) := by ring
    _ = S.U l i₁ i₂ * S.V l j₁ j₂ * S.W l k₁ k₂ := by rw [hprod l, one_mul]

/-- Diagonal rescaling with `α l * β l * γ l = 1` preserves the Brent equations (`main.tex:485`). -/
theorem satisfiesBrent_rescale [CommSemiring R] {S : Scheme R m n p r} {α β γ : Fin r → R}
    (hprod : ∀ l, α l * β l * γ l = 1) (h : S.SatisfiesBrent) :
    (S.rescale α β γ).SatisfiesBrent :=
  (satisfiesBrent_iff_of_tensorEntry_eq (tensorEntry_rescale S α β γ hprod)).mpr h

/-- Diagonal rescaling by `±1` scalars preserves ternarity. -/
theorem isTernary_rescale {S : Scheme ℤ m n p r} {α β γ : Fin r → ℤ}
    (hα : ∀ l, IsTernaryVal (α l)) (hβ : ∀ l, IsTernaryVal (β l))
    (hγ : ∀ l, IsTernaryVal (γ l)) (h : S.IsTernary) :
    (S.rescale α β γ).IsTernary :=
  ⟨fun l i j ↦ isTernaryVal_mul (hα l) (h.1 l i j),
   fun l j k ↦ isTernaryVal_mul (hβ l) (h.2.1 l j k),
   fun l k i ↦ isTernaryVal_mul (hγ l) (h.2.2 l k i)⟩

private lemma linearFormNaiveAddCost_mul_ne_zero {ι : Type*} [Fintype ι]
    (c : ι → ℤ) (hc : ∀ x, c x ≠ 0) (f : ι → ℤ) :
    Matrix.BilinearMulScheme.linearFormNaiveAddCost (fun x ↦ c x * f x) =
      Matrix.BilinearMulScheme.linearFormNaiveAddCost f := by
  change (Finset.univ.filter fun x ↦ c x * f x ≠ 0).card - 1 =
    (Finset.univ.filter fun x ↦ f x ≠ 0).card - 1
  congr 2
  ext x
  simp [hc x]

/-- Diagonal rescaling by invertible integer signs (`±1`) preserves naive additive complexity. -/
theorem naiveAddCost_rescale_pm_one [Fintype m] [Fintype n] [Fintype p]
    (S : Scheme ℤ m n p r) (α β γ : Fin r → ℤ)
    (hα : ∀ l, α l ≠ 0) (hβ : ∀ l, β l ≠ 0) (hγ : ∀ l, γ l ≠ 0) :
    (S.rescale α β γ).naiveAddCost = S.naiveAddCost := by
  simp only [naiveAddCost, rescale_U, rescale_V, rescale_W, Matrix.smul_apply, smul_eq_mul]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun l _ ↦
        linearFormNaiveAddCost_mul_ne_zero (fun _ ↦ α l) (fun _ ↦ hα l) _
    · refine Finset.sum_congr rfl fun l _ ↦
        linearFormNaiveAddCost_mul_ne_zero (fun _ ↦ β l) (fun _ ↦ hβ l) _
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      linearFormNaiveAddCost_mul_ne_zero γ hγ _

end Symmetries

end Scheme

end Papers.arxiv_2511_20317
