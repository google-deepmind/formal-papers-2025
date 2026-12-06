module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stromberg, "Compact Schemes for
   $A^+B$, $A^+AB$ and $AA^+B$", arXiv:2511.12855, https://arxiv.org/abs/2511.12855. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import TauCeti.Analysis.Matrix.LDL

import Mathlib.Basic.Complex.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# In-Place Hermitian $\mathcal{L}\mathcal{D}\mathcal{L}^*$ Solver (`Algorithm HFS`)

This module formalizes **Algorithm HFS** and its transposed upper-triangular variant from
Marc Stromberg, *Compact Schemes for $A^+B$, $A^+AB$ and $AA^+B$* (`arXiv:2511.12855v2`), under
standard Lean axioms over any scalar field `{𝕜 : Type*} [RCLike 𝕜]`.

Given embeddings `ρ : Fin r ↪ Fin m` and `γ : Fin r ↪ Fin n` into a host matrix
`A : Matrix (Fin m) (Fin n) 𝕜` whose indexed lower triangle `(ρ j, γ i)` (`i ≤ j`) stores a
Hermitian positive-definite `H : Matrix (Fin r) (Fin r) 𝕜`, Algorithm HFS overwrites `(ρ i, γ i)`
with $\mathcal{D}$ and `(ρ j, γ i)` (`i < j`) with the strict lower triangle of $\mathcal{L}$ while
leaving every entry outside `{(ρ j, γ i) | i ≤ j}` untouched, then solves `H Y = C` in place on
rows `β : Fin r ↪ Fin d` of `B : Matrix (Fin d) (Fin p) 𝕜` (unifying `β = ρ` in Section 1.1 and
`β = γ` in Section 1.2). We also formalize the Section 1.3 transposed upper-triangular variant
(`upperHfsFactor`, `upperHfsSolve`) and prove its exact transpose equivalence.

## Main declarations

* `Papers.«arxiv-2511.12855».hfsUpdate`, `Papers.«arxiv-2511.12855».hfsFactor`,
  `Papers.«arxiv-2511.12855».hfsLower`, `Papers.«arxiv-2511.12855».hfsDiag`: single-entry update,
  in-place lower $\mathcal{L}\mathcal{D}\mathcal{L}^*$ factorization, and factor extraction.
* `Papers.«arxiv-2511.12855».hfsFactor_apply_of_not_mem_lower`,
  `Papers.«arxiv-2511.12855».hfsFactor_diag_pos`,
  `Papers.«arxiv-2511.12855».hfsLower_mul_hfsDiag_mul_conjTranspose`: frame preservation, pivot
  positivity, agreement with `LDL.lower`/`LDL.diag`, and $\mathcal{L}\mathcal{D}\mathcal{L}^* = H$.
* `Papers.«arxiv-2511.12855».hfsSolve`, `Papers.«arxiv-2511.12855».hfsSolveSum`,
  `Papers.«arxiv-2511.12855».hfs`, `Papers.«arxiv-2511.12855».hfsSolve_hfsFactor_eq_inv_mul`,
  `Papers.«arxiv-2511.12855».hfs_eq_inv_mul`: in-place solve and $Y = H^{-1} C$ correctness.
* `Papers.«arxiv-2511.12855».upperHfsFactor`, `Papers.«arxiv-2511.12855».upperHfsSolve`,
  `Papers.«arxiv-2511.12855».upperHfsFactor_eq_transpose_hfsFactor`,
  `Papers.«arxiv-2511.12855».upperHfsSolve_eq_hfsSolve_transpose`,
  `Papers.«arxiv-2511.12855».upperHfsSolve_eq_inv_mul`: transposed upper-triangular variant.

## Source correspondence

* Section 1.1, Algorithm HFS (`(1.4)`–`(1.9)`,
  `compact.tex` lines 203–236): `hfsFactor`, `hfsForwardSub`, `hfsDiagScale`, `hfsBackSub`,
  `hfsSolve`, `hfs`.
* Section 1.2 (`(1.13)`–`(1.15)`): `hfsSolveSum` with `β = γ` and
  `hfsSolve_eq_hfsSolveSum`.
* Section 1.3 (`(1.21)`–`(1.22)`,
  `(1.24)`–`(1.26)`): `upperHfsFactor`, `upperHfsSolve`.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_12855

/-! ### 1. Single-entry in-place matrix updates and sequential loop combinators -/

section MatrixUpdate

/-- Single-entry in-place matrix assignment overwriting `(s, c)` of `M` with `v`. -/
def hfsUpdate {α : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) α) (s : Fin m) (c : Fin n)
    (v : α) : Matrix (Fin m) (Fin n) α :=
  Matrix.of fun x y ↦ if x = s ∧ y = c then v else M x y

/-- Unfolding characterization of `hfsUpdate` at `(x, y)`. -/
theorem hfsUpdate_def {α : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) α) (s : Fin m) (c : Fin n)
    (v : α) (x : Fin m) (y : Fin n) :
    hfsUpdate M s c v x y = if x = s ∧ y = c then v else M x y := by rfl

/-- Reading `hfsUpdate M s c v` at `(s, c)` returns `v`. -/
@[simp, grind =]
theorem hfsUpdate_self {α : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) α) (s : Fin m)
    (c : Fin n) (v : α) : hfsUpdate M s c v s c = v := by simp [hfsUpdate]

/-- Reading `hfsUpdate M s c v` away from `(s, c)` preserves `M x y`. -/
theorem hfsUpdate_of_ne {α : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) α) {s x : Fin m}
    {c y : Fin n} (v : α) (hne : x ≠ s ∨ y ≠ c) : hfsUpdate M s c v x y = M x y := by
  rcases hne with hx | hy <;> simp [hfsUpdate, *]

/-- Reading `hfsUpdate M s c v` at `x ≠ s` preserves `M x y`. -/
@[simp, grind =]
theorem hfsUpdate_of_row_ne {α : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) α) {s x : Fin m}
    (c y : Fin n) (v : α) (hx : x ≠ s) : hfsUpdate M s c v x y = M x y :=
  hfsUpdate_of_ne M v (Or.inl hx)

/-- Reading `hfsUpdate M s c v` at `y ≠ c` preserves `M x y`. -/
@[simp, grind =]
theorem hfsUpdate_of_col_ne {α : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) α) (s x : Fin m)
    {c y : Fin n} (v : α) (hy : y ≠ c) : hfsUpdate M s c v x y = M x y :=
  hfsUpdate_of_ne M v (Or.inr hy)

/-- Consecutive assignments to the same entry `(s, c)` collapse to the final value. -/
@[simp, grind =]
theorem hfsUpdate_idem {α : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) α) (s : Fin m)
    (c : Fin n) (u v : α) : hfsUpdate (hfsUpdate M s c u) s c v = hfsUpdate M s c v := by
  ext x y; by_cases h : x = s ∧ y = c <;> simp [hfsUpdate, h]

/-- Transposing an in-place update swaps the target coordinates. -/
theorem transpose_hfsUpdate {α : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) α) (s : Fin m)
    (c : Fin n) (v : α) : (hfsUpdate M s c v)ᵀ = hfsUpdate Mᵀ c s v := by
  ext x y; simp [hfsUpdate, and_comm]

private theorem transpose_foldl {α : Type*} {m n k : ℕ}
    (f : Matrix (Fin m) (Fin n) α → Fin k → Matrix (Fin m) (Fin n) α)
    (g : Matrix (Fin n) (Fin m) α → Fin k → Matrix (Fin n) (Fin m) α)
    (hfg : ∀ M t, (f M t)ᵀ = g Mᵀ t) (M : Matrix (Fin m) (Fin n) α) :
    (Fin.foldl k f M)ᵀ = Fin.foldl k g Mᵀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, hfg]
    exact congrArg (g · (Fin.last k))
      (ih (fun N t ↦ f N t.castSucc) (fun N t ↦ g N t.castSucc) (fun N t ↦ hfg N t.castSucc))

section LoopSums

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem foldl_hfsUpdate_sub {m n α : ℕ} (M₀ : Matrix (Fin m) (Fin n) 𝕜)
    (s : Fin m) (c : Fin n) (term : Matrix (Fin m) (Fin n) 𝕜 → Fin α → 𝕜)
    (hterm : ∀ (M₁ M₂ : Matrix (Fin m) (Fin n) 𝕜) (k : Fin α),
      (∀ x y, (x ≠ s ∨ y ≠ c) → M₁ x y = M₂ x y) → term M₁ k = term M₂ k) :
    Fin.foldl α (fun acc k ↦ hfsUpdate acc s c (acc s c - term acc k)) M₀ =
      hfsUpdate M₀ s c (M₀ s c - ∑ k : Fin α, term M₀ k) := by
  induction α with
  | zero =>
    ext x y; by_cases h : x = s ∧ y = c
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [not_and_or] at h; simp [Fin.foldl_zero, hfsUpdate_of_ne _ _ h]
  | succ α ih =>
    rw [Fin.foldl_succ_last,
      ih (fun acc k ↦ term acc k.castSucc) (fun M₁ M₂ k hM ↦ hterm M₁ M₂ k.castSucc hM),
      hterm _ M₀ (Fin.last α) fun x y hne ↦ hfsUpdate_of_ne M₀ _ hne,
      hfsUpdate_self, hfsUpdate_idem, Fin.sum_univ_castSucc, sub_sub]

private theorem foldr_hfsUpdate_sub {m n α : ℕ} (M₀ : Matrix (Fin m) (Fin n) 𝕜)
    (s : Fin m) (c : Fin n) (term : Fin α → Matrix (Fin m) (Fin n) 𝕜 → 𝕜)
    (hterm : ∀ (k : Fin α) (M₁ M₂ : Matrix (Fin m) (Fin n) 𝕜),
      (∀ x y, (x ≠ s ∨ y ≠ c) → M₁ x y = M₂ x y) → term k M₁ = term k M₂) :
    Fin.foldr α (fun k acc ↦ hfsUpdate acc s c (acc s c - term k acc)) M₀ =
      hfsUpdate M₀ s c (M₀ s c - ∑ k : Fin α, term k M₀) := by
  induction α with
  | zero =>
    ext x y; by_cases h : x = s ∧ y = c
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [not_and_or] at h; simp [Fin.foldr_zero, hfsUpdate_of_ne _ _ h]
  | succ α ih =>
    rw [Fin.foldr_succ,
      ih (fun k acc ↦ term k.succ acc) (fun k M₁ M₂ hM ↦ hterm k.succ M₁ M₂ hM),
      hterm 0 _ M₀ fun x y hne ↦ hfsUpdate_of_ne M₀ _ hne,
      hfsUpdate_self, hfsUpdate_idem, Fin.sum_univ_succ, add_comm (term 0 M₀), sub_sub]

private theorem sum_fin_val_eq_sum_Iio {r : ℕ} (i : Fin r) (f : Fin r → 𝕜) :
    (∑ k : Fin i.val, f ⟨k.val, k.isLt.trans i.isLt⟩) = ∑ k ∈ Finset.Iio i, f k :=
  Finset.sum_bij (fun (k : Fin i.val) _ ↦ (⟨k.val, k.isLt.trans i.isLt⟩ : Fin r))
    (fun k _ ↦ by simp [Finset.mem_Iio, Fin.lt_def])
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
    (fun k hk ↦ ⟨⟨k.val, Fin.lt_def.mp (Finset.mem_Iio.mp hk)⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private theorem sum_fin_sub_eq_sum_Ioi {r : ℕ} (i : Fin r) (f : Fin r → 𝕜) :
    (∑ t : Fin (r - (i.val + 1)), f ⟨i.val + 1 + t.val, by omega⟩) = ∑ k ∈ Finset.Ioi i, f k :=
  Finset.sum_bij (fun (t : Fin (r - (i.val + 1))) _ ↦ (⟨i.val + 1 + t.val, by omega⟩ : Fin r))
    (fun t _ ↦ by simp only [Finset.mem_Ioi, Fin.lt_def]; omega)
    (fun _ _ _ _ h ↦ by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
    (fun k hk ↦ by
      rw [Finset.mem_Ioi, Fin.lt_def] at hk
      exact ⟨⟨k.val - (i.val + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun _ _ ↦ rfl)

end LoopSums

end MatrixUpdate

/-! ### 2. In-place lower-triangular $\mathcal{L}\mathcal{D}\mathcal{L}^*$ factorization -/

section LowerFactorization

/-- Implicit unit-lower-triangular factor $\mathcal{L} \in \mathrm{M}_r(\mathbb{K})$ stored in the
indexed strict lower triangle `(ρ j, γ i)` (`i < j`) of `A_fact`, with `1` on the diagonal. -/
def hfsLower {α : Type*} [Zero α] [One α] {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A_fact : Matrix (Fin m) (Fin n) α) : Matrix (Fin r) (Fin r) α :=
  Matrix.of fun j i ↦ if i < j then A_fact (ρ j) (γ i) else if j = i then 1 else 0

/-- Unfolding formula for `hfsLower` at `(j, i)`. -/
theorem hfsLower_def {α : Type*} [Zero α] [One α] {m n r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (A_fact : Matrix (Fin m) (Fin n) α) (j i : Fin r) :
    hfsLower ρ γ A_fact j i = if i < j then A_fact (ρ j) (γ i) else if j = i then 1 else 0 := by rfl

/-- Every diagonal entry of `hfsLower` is `1`. -/
@[simp, grind =]
theorem hfsLower_apply_diag {α : Type*} [Zero α] [One α] {m n r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (A_fact : Matrix (Fin m) (Fin n) α) (i : Fin r) :
    hfsLower ρ γ A_fact i i = 1 := by simp [hfsLower]

/-- Strictly below the diagonal (`i < j`), `hfsLower` reads `A_fact (ρ j) (γ i)`. -/
theorem hfsLower_apply_of_lt {α : Type*} [Zero α] [One α] {m n r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (A_fact : Matrix (Fin m) (Fin n) α) {i j : Fin r} (hij : i < j) :
    hfsLower ρ γ A_fact j i = A_fact (ρ j) (γ i) := by simp [hfsLower, hij]

/-- Strictly above the diagonal (`j < i`), `hfsLower` vanishes. -/
theorem hfsLower_apply_of_gt {α : Type*} [Zero α] [One α] {m n r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (A_fact : Matrix (Fin m) (Fin n) α) {i j : Fin r} (hji : j < i) :
    hfsLower ρ γ A_fact j i = 0 := by simp [hfsLower, not_lt_of_gt hji, hji.ne]

/-- The extracted factor `hfsLower` is lower triangular. -/
theorem isLowerTriangular_hfsLower {α : Type*} [Zero α] [One α] {m n r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (A_fact : Matrix (Fin m) (Fin n) α) :
    (hfsLower ρ γ A_fact).IsLowerTriangular :=
  fun _ _ hji ↦ hfsLower_apply_of_gt ρ γ A_fact hji

/-- The extracted factor `hfsLower` is unit lower triangular. -/
theorem isUnitLowerTriangular_hfsLower {α : Type*} [Zero α] [One α] {m n r : ℕ}
    (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (A_fact : Matrix (Fin m) (Fin n) α) :
    (hfsLower ρ γ A_fact).IsUnitLowerTriangular :=
  ⟨isLowerTriangular_hfsLower ρ γ A_fact, hfsLower_apply_diag ρ γ A_fact⟩

/-- Diagonal factor $\mathcal{D} \in \mathrm{M}_r(\mathbb{K})$ stored along `(ρ i, γ i)`. -/
def hfsDiag {α : Type*} [Zero α] {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A_fact : Matrix (Fin m) (Fin n) α) : Matrix (Fin r) (Fin r) α :=
  Matrix.diagonal fun i ↦ A_fact (ρ i) (γ i)

/-- Unfolding equation for `hfsDiag`. -/
theorem hfsDiag_def {α : Type*} [Zero α] {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A_fact : Matrix (Fin m) (Fin n) α) :
    hfsDiag ρ γ A_fact = Matrix.diagonal (fun i ↦ A_fact (ρ i) (γ i)) := by rfl

/-- Diagonal entries of `hfsDiag` read `(ρ i, γ i)` of `A_fact`. -/
@[simp, grind =]
theorem hfsDiag_apply_diag {α : Type*} [Zero α] {m n r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (A_fact : Matrix (Fin m) (Fin n) α) (i : Fin r) :
    hfsDiag ρ γ A_fact i i = A_fact (ρ i) (γ i) := by simp [hfsDiag]

/-- Off-diagonal entries of `hfsDiag` vanish. -/
theorem hfsDiag_apply_of_ne {α : Type*} [Zero α] {m n r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (A_fact : Matrix (Fin m) (Fin n) α) {i j : Fin r} (hne : i ≠ j) :
    hfsDiag ρ γ A_fact i j = 0 := Matrix.diagonal_apply_ne _ hne

section RCLikeFactor

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Inner diagonal update loop at pivot `i`, subtracting
`M (ρ i) (γ k) * star (M (ρ i) (γ k)) * M (ρ k) (γ k)` from `M (ρ i) (γ i)` for `0 ≤ k < i`. -/
def hfsFactorDiagStep {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (i : Fin r) (M : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  Fin.foldl i.val (fun acc (k : Fin i.val) ↦
    let k' : Fin r := ⟨k.val, k.isLt.trans i.isLt⟩
    hfsUpdate acc (ρ i) (γ i)
      (acc (ρ i) (γ i) - acc (ρ i) (γ k') * star (acc (ρ i) (γ k')) * acc (ρ k') (γ k'))) M

/-- Subdiagonal update at `(ρ j, γ i)`, subtracting
`M (ρ j) (γ k) * star (M (ρ i) (γ k)) * M (ρ k) (γ k)` for `0 ≤ k < i` and dividing by the pivot
`M (ρ i) (γ i)`. -/
def hfsFactorSubdiagEntry {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (i j : Fin r) (M : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  let M₁ := Fin.foldl i.val (fun acc (k : Fin i.val) ↦
    let k' : Fin r := ⟨k.val, k.isLt.trans i.isLt⟩
    hfsUpdate acc (ρ j) (γ i)
      (acc (ρ j) (γ i) - acc (ρ j) (γ k') * star (acc (ρ i) (γ k')) * acc (ρ k') (γ k'))) M
  hfsUpdate M₁ (ρ j) (γ i) (M₁ (ρ j) (γ i) / M₁ (ρ i) (γ i))

/-- Outer step `i` of in-place $\mathcal{L}\mathcal{D}\mathcal{L}^*$ factorization: updates
`(ρ i, γ i)` and then `(ρ j, γ i)` for `i + 1 ≤ j < r`. -/
def hfsFactorStep {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (i : Fin r) (M : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  Fin.foldl (r - (i.val + 1)) (fun acc (t : Fin (r - (i.val + 1))) ↦
    hfsFactorSubdiagEntry ρ γ i ⟨i.val + 1 + t.val, by omega⟩ acc) (hfsFactorDiagStep ρ γ i M)

/-- In-place lower-triangular $\mathcal{L}\mathcal{D}\mathcal{L}^*$ factorization of the `r × r`
Hermitian matrix stored in `(ρ j, γ i)` (`i ≤ j`) of `A`. -/
def hfsFactor {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  Fin.foldl r (fun acc i ↦ hfsFactorStep ρ γ i acc) A

/-- Unfolding equation for `hfsFactor`. -/
theorem hfsFactor_def {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    hfsFactor ρ γ A = Fin.foldl r (fun acc i ↦ hfsFactorStep ρ γ i acc) A := by rfl

private theorem hfsFactorDiagStep_eq {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (i : Fin r) (M : Matrix (Fin m) (Fin n) 𝕜) :
    hfsFactorDiagStep ρ γ i M = hfsUpdate M (ρ i) (γ i) (M (ρ i) (γ i) -
      ∑ k ∈ Finset.Iio i, M (ρ i) (γ k) * star (M (ρ i) (γ k)) * M (ρ k) (γ k)) := by
  rw [hfsFactorDiagStep, foldl_hfsUpdate_sub]
  · exact congrArg (hfsUpdate M (ρ i) (γ i) <| M (ρ i) (γ i) - ·)
      (sum_fin_val_eq_sum_Iio i fun k ↦ M (ρ i) (γ k) * star (M (ρ i) (γ k)) * M (ρ k) (γ k))
  · intro M₁ M₂ k hM; let k' : Fin r := ⟨k.val, k.isLt.trans i.isLt⟩
    have hk_ne : k' ≠ i := Fin.ne_of_lt k.isLt
    rw [hM (ρ i) (γ k') (Or.inr (γ.injective.ne hk_ne)),
      hM (ρ k') (γ k') (Or.inl (ρ.injective.ne hk_ne))]

private theorem hfsFactorSubdiagEntry_eq {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    {i j : Fin r} (hij : i < j) (M : Matrix (Fin m) (Fin n) 𝕜) :
    hfsFactorSubdiagEntry ρ γ i j M = hfsUpdate M (ρ j) (γ i)
      ((M (ρ j) (γ i) -
        ∑ k ∈ Finset.Iio i, M (ρ j) (γ k) * star (M (ρ i) (γ k)) * M (ρ k) (γ k)) /
        M (ρ i) (γ i)) := by
  have hM₁ : Fin.foldl i.val (fun acc (k : Fin i.val) ↦
      let k' : Fin r := ⟨k.val, k.isLt.trans i.isLt⟩
      hfsUpdate acc (ρ j) (γ i)
        (acc (ρ j) (γ i) - acc (ρ j) (γ k') * star (acc (ρ i) (γ k')) * acc (ρ k') (γ k'))) M =
      hfsUpdate M (ρ j) (γ i) (M (ρ j) (γ i) -
        ∑ k ∈ Finset.Iio i, M (ρ j) (γ k) * star (M (ρ i) (γ k)) * M (ρ k) (γ k)) := by
    rw [foldl_hfsUpdate_sub]
    · exact congrArg (hfsUpdate M (ρ j) (γ i) <| M (ρ j) (γ i) - ·)
        (sum_fin_val_eq_sum_Iio i fun k ↦ M (ρ j) (γ k) * star (M (ρ i) (γ k)) * M (ρ k) (γ k))
    · intro M₁ M₂ k hM; let k' : Fin r := ⟨k.val, k.isLt.trans i.isLt⟩
      have hk_ne : γ k' ≠ γ i := γ.injective.ne (Fin.ne_of_lt k.isLt)
      rw [hM (ρ j) (γ k') (Or.inr hk_ne), hM (ρ i) (γ k') (Or.inr hk_ne),
        hM (ρ k') (γ k') (Or.inr hk_ne)]
  dsimp only [hfsFactorSubdiagEntry]
  rw [hM₁, hfsUpdate_self, hfsUpdate_of_row_ne M (γ i) (γ i) _ (ρ.injective.ne hij.ne),
    hfsUpdate_idem]

private theorem hfsFactorStep_spec {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (i : Fin r) (M : Matrix (Fin m) (Fin n) 𝕜) :
    (∀ s c, (¬ ∃ j : Fin r, i ≤ j ∧ s = ρ j ∧ c = γ i) → hfsFactorStep ρ γ i M s c = M s c) ∧
      hfsFactorStep ρ γ i M (ρ i) (γ i) = M (ρ i) (γ i) -
        ∑ k ∈ Finset.Iio i, M (ρ i) (γ k) * star (M (ρ i) (γ k)) * M (ρ k) (γ k) ∧
      (∀ j : Fin r, i < j → hfsFactorStep ρ γ i M (ρ j) (γ i) =
        (M (ρ j) (γ i) -
          ∑ k ∈ Finset.Iio i, M (ρ j) (γ k) * star (M (ρ i) (γ k)) * M (ρ k) (γ k)) /
          hfsFactorStep ρ γ i M (ρ i) (γ i)) := by
  let M₀ := hfsFactorDiagStep ρ γ i M
  have hM₀_diag : M₀ (ρ i) (γ i) =
      M (ρ i) (γ i) - ∑ k ∈ Finset.Iio i, M (ρ i) (γ k) * star (M (ρ i) (γ k)) * M (ρ k) (γ k) := by
    dsimp only [M₀]; rw [hfsFactorDiagStep_eq, hfsUpdate_self]
  have hM₀_other : ∀ x y, (x ≠ ρ i ∨ y ≠ γ i) → M₀ x y = M x y := by
    intro x y hne; dsimp only [M₀]; rw [hfsFactorDiagStep_eq]; exact hfsUpdate_of_ne M _ hne
  have h_inv : ∀ (α : ℕ) (hα : α ≤ r - (i.val + 1)), ∃ F : Matrix (Fin m) (Fin n) 𝕜,
      Fin.foldl α (fun acc (t : Fin α) ↦
        hfsFactorSubdiagEntry ρ γ i ⟨i.val + 1 + t.val, by omega⟩ acc) M₀ = F ∧
      (∀ s c, (¬ ∃ j : Fin r, i ≤ j ∧ s = ρ j ∧ c = γ i) → F s c = M s c) ∧
      (∀ x y, y ≠ γ i → F x y = M x y) ∧ F (ρ i) (γ i) = M₀ (ρ i) (γ i) ∧
      (∀ j' : Fin r, i < j' → F (ρ j') (γ i) =
        if j'.val < i.val + 1 + α then
          (M (ρ j') (γ i) -
            ∑ k ∈ Finset.Iio i, M (ρ j') (γ k) * star (M (ρ i) (γ k)) * M (ρ k) (γ k)) /
            M₀ (ρ i) (γ i)
        else M (ρ j') (γ i)) := by
    intro α hα; induction α with
    | zero =>
      refine ⟨M₀, rfl, fun s c hnot ↦ hM₀_other s c ?_, fun x y hy ↦ hM₀_other x y (Or.inr hy),
        rfl, fun j' hj' ↦ ?_⟩
      · by_contra hcon; rw [not_or, not_not, not_not] at hcon
        exact hnot ⟨i, le_rfl, hcon.1, hcon.2⟩
      · split_ifs with hlt
        · rw [Fin.lt_def] at hj'; omega
        · exact hM₀_other (ρ j') (γ i) (Or.inl (ρ.injective.ne hj'.ne'))
    | succ α ih =>
      obtain ⟨F, hF, ih_frame, ih_col, ih_diag, ih_sub⟩ := ih (by omega)
      let j_cur : Fin r := ⟨i.val + 1 + α, by omega⟩
      have hij_cur : i < j_cur := by simp [j_cur, Fin.lt_def]; omega
      let F' := hfsFactorSubdiagEntry ρ γ i j_cur F
      have hfold : Fin.foldl (α + 1) (fun acc (t : Fin (α + 1)) ↦
          hfsFactorSubdiagEntry ρ γ i ⟨i.val + 1 + t.val, by omega⟩ acc) M₀ = F' := by
        rw [Fin.foldl_succ_last]; exact congrArg (hfsFactorSubdiagEntry ρ γ i j_cur) hF
      have hF'_eq := hfsFactorSubdiagEntry_eq ρ γ hij_cur F
      refine ⟨F', hfold, fun s c hnot ↦ ?_, fun x y hy ↦ ?_, ?_, fun j' hj' ↦ ?_⟩
      · dsimp only [F']; rw [hF'_eq, hfsUpdate_of_ne]
        · exact ih_frame s c hnot
        · by_contra hcon; rw [not_or, not_not, not_not] at hcon
          exact hnot ⟨j_cur, hij_cur.le, hcon.1, hcon.2⟩
      · dsimp only [F']; rw [hF'_eq, hfsUpdate_of_col_ne _ _ _ _ hy]; exact ih_col x y hy
      · dsimp only [F']; rw [hF'_eq, hfsUpdate_of_row_ne _ _ _ _ (ρ.injective.ne hij_cur.ne)]
        exact ih_diag
      · dsimp only [F']; rw [hF'_eq]; by_cases hj_eq : j' = j_cur
        · subst hj_eq
          have hlt : j_cur.val < i.val + 1 + (α + 1) := by simp [j_cur]
          have hnotlt : ¬ j_cur.val < i.val + 1 + α := by simp [j_cur]
          rw [hfsUpdate_self, ih_diag, ih_sub j_cur hij_cur]
          simp only [hlt, hnotlt, ite_true, ite_false]; congr 2
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_col : γ k ≠ γ i := γ.injective.ne (Finset.mem_Iio.mp hk).ne
          rw [ih_col (ρ j_cur) (γ k) hk_col, ih_col (ρ i) (γ k) hk_col, ih_col (ρ k) (γ k) hk_col]
        · rw [hfsUpdate_of_row_ne _ _ _ _ (ρ.injective.ne hj_eq), ih_sub j' hj']
          have hne_val : j'.val ≠ i.val + 1 + α := fun hv ↦ hj_eq (Fin.ext hv)
          split_ifs with h1 h2 h2 <;> first | rfl | omega
  obtain ⟨F, hF, hframe, _, hdiag, hsub⟩ := h_inv (r - (i.val + 1)) le_rfl
  have hstep : hfsFactorStep ρ γ i M = F := hF
  rw [hstep]; refine ⟨hframe, hdiag.trans hM₀_diag, fun j hij ↦ ?_⟩
  rw [hsub j hij, hdiag]; split_ifs with hlt
  · rfl
  · have := i.isLt; have := j.isLt; omega

private theorem hfsFactor_partial_spec {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) (t : ℕ) (ht : t ≤ r) :
    ∃ M_t : Matrix (Fin m) (Fin n) 𝕜,
      Fin.foldl t (fun acc (i : Fin t) ↦
        hfsFactorStep ρ γ ⟨i.val, i.isLt.trans_le ht⟩ acc) A = M_t ∧
      (∀ s c, (¬ ∃ i j : Fin r, i.val < t ∧ i ≤ j ∧ s = ρ j ∧ c = γ i) → M_t s c = A s c) ∧
      (∀ (i : Fin r), i.val < t → M_t (ρ i) (γ i) = A (ρ i) (γ i) -
        ∑ k ∈ Finset.Iio i, M_t (ρ i) (γ k) * star (M_t (ρ i) (γ k)) * M_t (ρ k) (γ k)) ∧
      (∀ (i j : Fin r), i.val < t → i < j → M_t (ρ j) (γ i) =
        (A (ρ j) (γ i) -
          ∑ k ∈ Finset.Iio i, M_t (ρ j) (γ k) * star (M_t (ρ i) (γ k)) * M_t (ρ k) (γ k)) /
          M_t (ρ i) (γ i)) := by
  induction t with
  | zero =>
    exact ⟨A, rfl, fun _ _ _ ↦ rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
      fun _ _ hi _ ↦ (Nat.not_lt_zero _ hi).elim⟩
  | succ t ih =>
    obtain ⟨M_prev, hM_prev, ih_frame, ih_diag, ih_sub⟩ := ih (Nat.le_of_succ_le ht)
    let i_t : Fin r := ⟨t, ht⟩
    have hfold : Fin.foldl (t + 1) (fun acc (i : Fin (t + 1)) ↦
        hfsFactorStep ρ γ ⟨i.val, i.isLt.trans_le ht⟩ acc) A =
        hfsFactorStep ρ γ i_t M_prev := by
      rw [Fin.foldl_succ_last]; exact congrArg (hfsFactorStep ρ γ i_t) hM_prev
    obtain ⟨hs_other, hs_diag, hs_sub⟩ := hfsFactorStep_spec ρ γ i_t M_prev
    have hprev_keep : ∀ s (i : Fin r), i.val < t →
        hfsFactorStep ρ γ i_t M_prev s (γ i) = M_prev s (γ i) := by
      intro s i hi; apply hs_other; rintro ⟨_, _, _, hcol⟩
      have hi_eq : i = i_t := γ.injective hcol
      subst hi_eq; exact Nat.lt_irrefl t hi
    have hnot_it : ∀ s, ¬ ∃ i' j' : Fin r, i'.val < t ∧ i' ≤ j' ∧ s = ρ j' ∧ γ i_t = γ i' := by
      rintro s ⟨i', _, hi', _, _, hcol⟩
      have hi'_eq : i' = i_t := γ.injective hcol.symm
      subst hi'_eq; exact Nat.lt_irrefl t hi'
    refine ⟨hfsFactorStep ρ γ i_t M_prev, hfold, ?_, ?_, ?_⟩
    · intro s c hnot
      rw [hs_other s c (fun ⟨j, hij, hs, hc⟩ ↦ hnot ⟨i_t, j, Nat.lt_succ_self t, hij, hs, hc⟩)]
      exact ih_frame s c fun ⟨i, j, hi, hij, hs, hc⟩ ↦
        hnot ⟨i, j, Nat.lt_succ_of_lt hi, hij, hs, hc⟩
    · intro i hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hval
      · rw [hprev_keep (ρ i) i hlt, ih_diag i hlt]; congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkt : k.val < t := (Fin.lt_def.mp (Finset.mem_Iio.mp hk)).trans hlt
        rw [hprev_keep (ρ i) k hkt, hprev_keep (ρ k) k hkt]
      · have hi_eq : i = i_t := Fin.ext hval
        subst hi_eq; rw [hs_diag, ih_frame (ρ i_t) (γ i_t) (hnot_it (ρ i_t))]; congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkt : k.val < t := Fin.lt_def.mp (Finset.mem_Iio.mp hk)
        rw [hprev_keep (ρ i_t) k hkt, hprev_keep (ρ k) k hkt]
    · intro i j hi hij; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hval
      · rw [hprev_keep (ρ j) i hlt, hprev_keep (ρ i) i hlt, ih_sub i j hlt hij]; congr 2
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkt : k.val < t := (Fin.lt_def.mp (Finset.mem_Iio.mp hk)).trans hlt
        rw [hprev_keep (ρ j) k hkt, hprev_keep (ρ i) k hkt, hprev_keep (ρ k) k hkt]
      · have hi_eq : i = i_t := Fin.ext hval
        subst hi_eq; rw [hs_sub j hij, ih_frame (ρ j) (γ i_t) (hnot_it (ρ j))]; congr 2
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkt : k.val < t := Fin.lt_def.mp (Finset.mem_Iio.mp hk)
        rw [hprev_keep (ρ j) k hkt, hprev_keep (ρ i_t) k hkt, hprev_keep (ρ k) k hkt]

/-- **Frame / non-disturbance theorem for `hfsFactor`**: every entry `(s, c)` outside the indexed
lower triangle `{(ρ j, γ i) | i ≤ j}` is completely untouched by `hfsFactor`. -/
theorem hfsFactor_apply_of_not_mem_lower {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) {s : Fin m} {c : Fin n}
    (h : ¬ ∃ i j : Fin r, i ≤ j ∧ s = ρ j ∧ c = γ i) : hfsFactor ρ γ A s c = A s c := by
  obtain ⟨M_r, hM_r, hframe, _, _⟩ := hfsFactor_partial_spec ρ γ A r le_rfl
  have hfact : hfsFactor ρ γ A = M_r := hM_r
  exact hfact ▸ hframe s c fun ⟨i, j, _, hij, hs, hc⟩ ↦ h ⟨i, j, hij, hs, hc⟩

/-- Entries in the strict upper triangle `(ρ i, γ j)` (`i < j`) are untouched by `hfsFactor`. -/
theorem hfsFactor_apply_strictUpper {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) {i j : Fin r} (hij : i < j) :
    hfsFactor ρ γ A (ρ i) (γ j) = A (ρ i) (γ j) :=
  hfsFactor_apply_of_not_mem_lower ρ γ A fun ⟨_, _, hi'j', hrow, hcol⟩ ↦
    not_le_of_gt hij (ρ.injective hrow ▸ γ.injective hcol ▸ hi'j')

/-- When `γ` is strictly monotone, entries `(ρ i, c)` with `γ i < c` (such as the stored upper
echelon factor $U$) are untouched by `hfsFactor`. -/
theorem hfsFactor_apply_of_col_gt {m n r : ℕ} (ρ : Fin r ↪ Fin m) {γ : Fin r ↪ Fin n}
    (hγ : StrictMono γ) (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin r) {c : Fin n}
    (hc : γ i < c) : hfsFactor ρ γ A (ρ i) c = A (ρ i) c :=
  hfsFactor_apply_of_not_mem_lower ρ γ A fun ⟨_, _, hi'j', hrow, hcol⟩ ↦
    not_le_of_gt hc (hcol ▸ ρ.injective hrow ▸ hγ.monotone hi'j')

/-- Rows outside `Set.range ρ` are untouched by `hfsFactor`. -/
theorem hfsFactor_apply_of_row_not_mem_range {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) {s : Fin m} (hs : s ∉ Set.range ρ) (c : Fin n) :
    hfsFactor ρ γ A s c = A s c :=
  hfsFactor_apply_of_not_mem_lower ρ γ A fun ⟨_, j, _, hrow, _⟩ ↦ hs ⟨j, hrow.symm⟩

/-- Columns outside `Set.range γ` are untouched by `hfsFactor`. -/
theorem hfsFactor_apply_of_col_not_mem_range {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) (s : Fin m) {c : Fin n} (hc : c ∉ Set.range γ) :
    hfsFactor ρ γ A s c = A s c :=
  hfsFactor_apply_of_not_mem_lower ρ γ A fun ⟨i, _, _, _, hcol⟩ ↦ hc ⟨i, hcol.symm⟩

/-- Closed-form recurrence satisfied by each diagonal pivot `(ρ i, γ i)` of `hfsFactor`. -/
theorem hfsFactor_apply_diag {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin r) :
    hfsFactor ρ γ A (ρ i) (γ i) = A (ρ i) (γ i) - ∑ k ∈ Finset.Iio i,
      hfsFactor ρ γ A (ρ i) (γ k) * star (hfsFactor ρ γ A (ρ i) (γ k)) *
        hfsFactor ρ γ A (ρ k) (γ k) := by
  obtain ⟨M_r, hM_r, _, hdiag, _⟩ := hfsFactor_partial_spec ρ γ A r le_rfl
  have hfact : hfsFactor ρ γ A = M_r := hM_r
  simpa only [hfact] using hdiag i i.isLt

/-- Closed-form recurrence satisfied by each strict subdiagonal `(ρ j, γ i)` (`i < j`). -/
theorem hfsFactor_apply_of_lt {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) {i j : Fin r} (hij : i < j) :
    hfsFactor ρ γ A (ρ j) (γ i) = (A (ρ j) (γ i) - ∑ k ∈ Finset.Iio i,
      hfsFactor ρ γ A (ρ j) (γ k) * star (hfsFactor ρ γ A (ρ i) (γ k)) *
        hfsFactor ρ γ A (ρ k) (γ k)) / hfsFactor ρ γ A (ρ i) (γ i) := by
  obtain ⟨M_r, hM_r, _, _, hsub⟩ := hfsFactor_partial_spec ρ γ A r le_rfl
  have hfact : hfsFactor ρ γ A = M_r := hM_r
  simpa only [hfact] using hsub i j i.isLt hij

/-- On the indexed lower triangle, `hfsFactor` depends only on the indexed lower triangle of `A`. -/
theorem hfsFactor_congr_lower {m n m' n' r : ℕ}
    (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (ρ' : Fin r ↪ Fin m') (γ' : Fin r ↪ Fin n')
    (A : Matrix (Fin m) (Fin n) 𝕜) (A' : Matrix (Fin m') (Fin n') 𝕜)
    (hA : ∀ i j : Fin r, i ≤ j → A (ρ j) (γ i) = A' (ρ' j) (γ' i)) :
    ∀ i j : Fin r, i ≤ j →
      hfsFactor ρ γ A (ρ j) (γ i) = hfsFactor ρ' γ' A' (ρ' j) (γ' i) := by
  intro i; induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hdiag : hfsFactor ρ γ A (ρ i) (γ i) = hfsFactor ρ' γ' A' (ρ' i) (γ' i) := by
      rw [hfsFactor_apply_diag, hfsFactor_apply_diag, hA i i le_rfl]; congr 1
      exact Finset.sum_congr rfl fun k hk ↦ by
        have hk' := Finset.mem_Iio.mp hk; rw [ih k hk' i hk'.le, ih k hk' k le_rfl]
    intro j hij; rcases hij.eq_or_lt with rfl | hlt
    · exact hdiag
    · rw [hfsFactor_apply_of_lt ρ γ A hlt, hfsFactor_apply_of_lt ρ' γ' A' hlt,
        hA i j hlt.le, hdiag]; congr 2
      exact Finset.sum_congr rfl fun k hk ↦ by
        have hk' := Finset.mem_Iio.mp hk
        rw [ih k hk' j (hk'.trans hlt).le, ih k hk' i hk'.le, ih k hk' k le_rfl]

/-! ### 3. Correctness of `hfsFactor` via Mathlib / TauCeti `LDL` -/

private theorem ldl_lower_entry_expansion {r : ℕ} {H : Matrix (Fin r) (Fin r) 𝕜} (hH : H.PosDef)
    (i j : Fin r) :
    H j i = LDL.lower hH j i * LDL.diagEntries hH i +
      ∑ k ∈ Finset.Iio i, LDL.lower hH j k * star (LDL.lower hH i k) * LDL.diagEntries hH k := by
  rw [← congrFun (congrFun (LDL.lower_conj_diag hH) j) i, LDL.diag, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have hsub : ∑ k : Fin r, LDL.lower hH j k * LDL.diagEntries hH k * star (LDL.lower hH i k) =
      ∑ k ∈ Finset.Iic i, LDL.lower hH j k * LDL.diagEntries hH k * star (LDL.lower hH i k) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    rw [Finset.mem_Iic, not_le] at hk; rw [LDL.isLowerTriangular_lower hH hk, star_zero, mul_zero]
  have hIic : (Finset.Iic i : Finset (Fin r)) = insert i (Finset.Iio i) := by
    ext k; simp [le_iff_lt_or_eq, eq_comm]
  rw [hsub, hIic, Finset.sum_insert (by simp), LDL.lower_apply_diag hH, star_one, mul_one]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem ldl_diagEntries_eq_sub_sum {r : ℕ} {H : Matrix (Fin r) (Fin r) 𝕜}
    (hH : H.PosDef) (i : Fin r) :
    LDL.diagEntries hH i = H i i -
      ∑ k ∈ Finset.Iio i, LDL.lower hH i k * star (LDL.lower hH i k) * LDL.diagEntries hH k := by
  have h := ldl_lower_entry_expansion hH i i
  rw [LDL.lower_apply_diag hH, one_mul] at h
  exact eq_sub_of_add_eq h.symm

private theorem ldl_lower_apply_of_lt_eq {r : ℕ} {H : Matrix (Fin r) (Fin r) 𝕜}
    (hH : H.PosDef) (i j : Fin r) :
    LDL.lower hH j i =
      (H j i - ∑ k ∈ Finset.Iio i,
        LDL.lower hH j k * star (LDL.lower hH i k) * LDL.diagEntries hH k) /
        LDL.diagEntries hH i := by
  rw [eq_div_iff (LDL.diagEntries_pos hH i).ne']
  exact eq_sub_of_add_eq (ldl_lower_entry_expansion hH i j).symm

private theorem hfsFactor_eq_ldl_entries {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    {A : Matrix (Fin m) (Fin n) 𝕜} {H : Matrix (Fin r) (Fin r) 𝕜} (hH : H.PosDef)
    (hAH : ∀ i j : Fin r, i ≤ j → A (ρ j) (γ i) = H j i) (i : Fin r) :
    hfsFactor ρ γ A (ρ i) (γ i) = LDL.diagEntries hH i ∧
      ∀ j : Fin r, i < j → hfsFactor ρ γ A (ρ j) (γ i) = LDL.lower hH j i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hdiag : hfsFactor ρ γ A (ρ i) (γ i) = LDL.diagEntries hH i := by
      rw [hfsFactor_apply_diag, ldl_diagEntries_eq_sub_sum hH i, hAH i i le_rfl]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Iio] at hk; rw [(ih k hk).2 i hk, (ih k hk).1]
    refine ⟨hdiag, fun j hij ↦ ?_⟩
    rw [hfsFactor_apply_of_lt ρ γ A hij, ldl_lower_apply_of_lt_eq hH i j, hAH i j hij.le, hdiag]
    congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Iio] at hk
    rw [(ih k hk).2 j (hk.trans hij), (ih k hk).2 i hk, (ih k hk).1]

/-- When `(ρ j, γ i)` (`i ≤ j`) stores a Hermitian positive-definite `H`, the pivots `(ρ i, γ i)`
computed by `hfsFactor` equal `LDL.diagEntries hH i`. -/
theorem hfsFactor_diag_eq_ldl {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    {A : Matrix (Fin m) (Fin n) 𝕜} {H : Matrix (Fin r) (Fin r) 𝕜} (hH : H.PosDef)
    (hAH : ∀ i j : Fin r, i ≤ j → A (ρ j) (γ i) = H j i) (i : Fin r) :
    hfsFactor ρ γ A (ρ i) (γ i) = LDL.diagEntries hH i :=
  (hfsFactor_eq_ldl_entries ρ γ hH hAH i).1

/-- Every diagonal pivot `(ρ i, γ i)` computed by `hfsFactor` on positive-definite `H` is
strictly positive. -/
theorem hfsFactor_diag_pos {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    {A : Matrix (Fin m) (Fin n) 𝕜} {H : Matrix (Fin r) (Fin r) 𝕜} (hH : H.PosDef)
    (hAH : ∀ i j : Fin r, i ≤ j → A (ρ j) (γ i) = H j i) (i : Fin r) :
    0 < hfsFactor ρ γ A (ρ i) (γ i) :=
  hfsFactor_diag_eq_ldl ρ γ hH hAH i ▸ LDL.diagEntries_pos hH i

/-- Every diagonal pivot `(ρ i, γ i)` computed by `hfsFactor` on positive-definite `H` is nonzero,
so no division in Algorithm HFS divides by zero. -/
theorem hfsFactor_diag_ne_zero {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    {A : Matrix (Fin m) (Fin n) 𝕜} {H : Matrix (Fin r) (Fin r) 𝕜} (hH : H.PosDef)
    (hAH : ∀ i j : Fin r, i ≤ j → A (ρ j) (γ i) = H j i) (i : Fin r) :
    hfsFactor ρ γ A (ρ i) (γ i) ≠ 0 :=
  (hfsFactor_diag_pos ρ γ hH hAH i).ne'

/-- Strict subdiagonal entries `(ρ j, γ i)` (`i < j`) of `hfsFactor` equal `LDL.lower hH j i`. -/
theorem hfsFactor_subdiag_eq_ldl {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    {A : Matrix (Fin m) (Fin n) 𝕜} {H : Matrix (Fin r) (Fin r) 𝕜} (hH : H.PosDef)
    (hAH : ∀ i j : Fin r, i ≤ j → A (ρ j) (γ i) = H j i) {i j : Fin r} (hij : i < j) :
    hfsFactor ρ γ A (ρ j) (γ i) = LDL.lower hH j i :=
  (hfsFactor_eq_ldl_entries ρ γ hH hAH i).2 j hij

/-- `hfsLower` extracted after `hfsFactor` equals `LDL.lower hH`. -/
theorem hfsLower_hfsFactor_eq_ldl {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    {A : Matrix (Fin m) (Fin n) 𝕜} {H : Matrix (Fin r) (Fin r) 𝕜} (hH : H.PosDef)
    (hAH : ∀ i j : Fin r, i ≤ j → A (ρ j) (γ i) = H j i) :
    hfsLower ρ γ (hfsFactor ρ γ A) = LDL.lower hH := by
  ext j i; rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hfsLower_apply_of_lt _ _ _ hij, hfsFactor_subdiag_eq_ldl ρ γ hH hAH hij]
  · rw [hfsLower_apply_diag, LDL.lower_apply_diag hH]
  · rw [hfsLower_apply_of_gt _ _ _ hji, LDL.isLowerTriangular_lower hH hji]

/-- `hfsDiag` extracted after `hfsFactor` equals `LDL.diag hH`. -/
theorem hfsDiag_hfsFactor_eq_ldl {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    {A : Matrix (Fin m) (Fin n) 𝕜} {H : Matrix (Fin r) (Fin r) 𝕜} (hH : H.PosDef)
    (hAH : ∀ i j : Fin r, i ≤ j → A (ρ j) (γ i) = H j i) :
    hfsDiag ρ γ (hfsFactor ρ γ A) = LDL.diag hH := by
  ext i j; by_cases hij : i = j
  · subst hij
    rw [hfsDiag_apply_diag, LDL.diag, Matrix.diagonal_apply_eq, hfsFactor_diag_eq_ldl ρ γ hH hAH i]
  · rw [hfsDiag_apply_of_ne _ _ _ hij, LDL.diag, Matrix.diagonal_apply_ne _ hij]

/-- **Exact $\mathcal{L}\mathcal{D}\mathcal{L}^*$ factorization theorem for `hfsFactor`**:
if `H.PosDef` and `A (ρ j) (γ i) = H j i` for all `i ≤ j`, then `L_cal * D_cal * L_calᴴ = H`. -/
theorem hfsLower_mul_hfsDiag_mul_conjTranspose {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    {A : Matrix (Fin m) (Fin n) 𝕜} {H : Matrix (Fin r) (Fin r) 𝕜} (hH : H.PosDef)
    (hAH : ∀ i j : Fin r, i ≤ j → A (ρ j) (γ i) = H j i) :
    hfsLower ρ γ (hfsFactor ρ γ A) * hfsDiag ρ γ (hfsFactor ρ γ A) *
      (hfsLower ρ γ (hfsFactor ρ γ A))ᴴ = H := by
  rw [hfsLower_hfsFactor_eq_ldl ρ γ hH hAH, hfsDiag_hfsFactor_eq_ldl ρ γ hH hAH]
  exact LDL.lower_conj_diag hH

end RCLikeFactor

end LowerFactorization

/-! ### 4. In-place forward substitution, diagonal scaling, and back substitution (`hfsSolve`) -/

section LowerSolve

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Single-column in-place forward substitution on column `q` along row indices `β : Fin r ↪ Fin d`,
subtracting `A_fact (ρ i) (γ k) * B (β k) q` for `0 ≤ k < i` at each `0 ≤ i < r`. -/
def hfsForwardSubCol {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d)
    (A_fact : Matrix (Fin m) (Fin n) 𝕜) (q : Fin p) (B : Matrix (Fin d) (Fin p) 𝕜) :
    Matrix (Fin d) (Fin p) 𝕜 :=
  Fin.foldl r (fun acc (i : Fin r) ↦
    Fin.foldl i.val (fun acc' (k : Fin i.val) ↦
      let k' : Fin r := ⟨k.val, k.isLt.trans i.isLt⟩
      hfsUpdate acc' (β i) q (acc' (β i) q - A_fact (ρ i) (γ k') * acc' (β k') q)) acc) B

/-- Single-column in-place diagonal scaling on column `q` along row indices `β : Fin r ↪ Fin d`,
dividing `B (β i) q` by `A_fact (ρ i) (γ i)` for `0 ≤ i < r`. -/
def hfsDiagScaleCol {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d)
    (A_fact : Matrix (Fin m) (Fin n) 𝕜) (q : Fin p) (B : Matrix (Fin d) (Fin p) 𝕜) :
    Matrix (Fin d) (Fin p) 𝕜 :=
  Fin.foldl r (fun acc (i : Fin r) ↦ hfsUpdate acc (β i) q (acc (β i) q / A_fact (ρ i) (γ i))) B

/-- Single-column in-place back substitution on column `q` along row indices `β : Fin r ↪ Fin d`,
for `r > i ≥ 0` subtracting `star (A_fact (ρ k) (γ i)) * B (β k) q` for `r > k > i`. -/
def hfsBackSubCol {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d)
    (A_fact : Matrix (Fin m) (Fin n) 𝕜) (q : Fin p) (B : Matrix (Fin d) (Fin p) 𝕜) :
    Matrix (Fin d) (Fin p) 𝕜 :=
  Fin.foldr r (fun (i : Fin r) acc ↦
    Fin.foldr (r - (i.val + 1)) (fun (t : Fin (r - (i.val + 1))) acc' ↦
      let k : Fin r := ⟨i.val + 1 + t.val, by omega⟩
      hfsUpdate acc' (β i) q (acc' (β i) q - star (A_fact (ρ k) (γ i)) * acc' (β k) q)) acc) B

/-- Single-column in-place $\mathcal{L}\mathcal{D}\mathcal{L}^*$ solve on column `q`. -/
def hfsSolveCol {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d)
    (A_fact : Matrix (Fin m) (Fin n) 𝕜) (q : Fin p) (B : Matrix (Fin d) (Fin p) 𝕜) :
    Matrix (Fin d) (Fin p) 𝕜 :=
  hfsBackSubCol ρ γ β A_fact q (hfsDiagScaleCol ρ γ β A_fact q (hfsForwardSubCol ρ γ β A_fact q B))

/-- Full-matrix in-place forward substitution across columns `0 ≤ q < p`. -/
def hfsForwardSub {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d)
    (A_fact : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin d) (Fin p) 𝕜) : Matrix (Fin d) (Fin p) 𝕜 :=
  Fin.foldl p (fun acc q ↦ hfsForwardSubCol ρ γ β A_fact q acc) B

/-- Full-matrix in-place diagonal scaling across columns `0 ≤ q < p`. -/
def hfsDiagScale {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d)
    (A_fact : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin d) (Fin p) 𝕜) : Matrix (Fin d) (Fin p) 𝕜 :=
  Fin.foldl p (fun acc q ↦ hfsDiagScaleCol ρ γ β A_fact q acc) B

/-- Full-matrix in-place back substitution across columns `0 ≤ q < p`. -/
def hfsBackSub {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d)
    (A_fact : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin d) (Fin p) 𝕜) : Matrix (Fin d) (Fin p) 𝕜 :=
  Fin.foldl p (fun acc q ↦ hfsBackSubCol ρ γ β A_fact q acc) B

/-- Full-matrix in-place $\mathcal{L}\mathcal{D}\mathcal{L}^*$ solve along row indices `β`. -/
def hfsSolve {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d)
    (A_fact : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin d) (Fin p) 𝕜) : Matrix (Fin d) (Fin p) 𝕜 :=
  Fin.foldl p (fun acc q ↦ hfsSolveCol ρ γ β A_fact q acc) B

/-- Unfolding equation for `hfsSolve`. -/
theorem hfsSolve_def {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d)
    (A_fact : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin d) (Fin p) 𝕜) :
    hfsSolve ρ γ β A_fact B = Fin.foldl p (fun acc q ↦ hfsSolveCol ρ γ β A_fact q acc) B := by rfl

/-- Single-column summation-loop formulation of the $\mathcal{L}\mathcal{D}\mathcal{L}^*$ solve. -/
def hfsSolveSumCol {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d)
    (A_fact : Matrix (Fin m) (Fin n) 𝕜) (q : Fin p) (B : Matrix (Fin d) (Fin p) 𝕜) :
    Matrix (Fin d) (Fin p) 𝕜 :=
  let B₁ := Fin.foldl r (fun acc i ↦ hfsUpdate acc (β i) q
    (acc (β i) q - ∑ k ∈ Finset.Iio i, A_fact (ρ i) (γ k) * acc (β k) q)) B
  let B₂ := Fin.foldl r (fun acc i ↦ hfsUpdate acc (β i) q (acc (β i) q / A_fact (ρ i) (γ i))) B₁
  Fin.foldr r (fun i acc ↦ hfsUpdate acc (β i) q
    (acc (β i) q - ∑ k ∈ Finset.Ioi i, star (A_fact (ρ k) (γ i)) * acc (β k) q)) B₂

/-- Full-matrix summation-loop formulation of the $\mathcal{L}\mathcal{D}\mathcal{L}^*$ solve. -/
def hfsSolveSum {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d)
    (A_fact : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin d) (Fin p) 𝕜) : Matrix (Fin d) (Fin p) 𝕜 :=
  Fin.foldl p (fun acc q ↦ hfsSolveSumCol ρ γ β A_fact q acc) B

/-- **Algorithm HFS**: in-place $\mathcal{L}\mathcal{D}\mathcal{L}^*$ factorization of `A` paired
with in-place linear solve on rows `ρ` of `B`. -/
def hfs {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin p) 𝕜) :
    Matrix (Fin m) (Fin n) 𝕜 × Matrix (Fin m) (Fin p) 𝕜 :=
  let A_fact := hfsFactor ρ γ A; (A_fact, hfsSolve ρ γ ρ A_fact B)

/-- Unfolding equation for `hfs`. -/
theorem hfs_def {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin p) 𝕜) :
    hfs ρ γ A B = (hfsFactor ρ γ A, hfsSolve ρ γ ρ (hfsFactor ρ γ A) B) := by rfl

private theorem hfsForwardSubCol_eq_sum {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜) (q : Fin p)
    (B : Matrix (Fin d) (Fin p) 𝕜) :
    hfsForwardSubCol ρ γ β A_fact q B = Fin.foldl r (fun acc i ↦ hfsUpdate acc (β i) q
      (acc (β i) q - ∑ k ∈ Finset.Iio i, A_fact (ρ i) (γ k) * acc (β k) q)) B := by
  dsimp only [hfsForwardSubCol]; congr 1; funext acc i; rw [foldl_hfsUpdate_sub]
  · congr 2; exact sum_fin_val_eq_sum_Iio i (fun k ↦ A_fact (ρ i) (γ k) * acc (β k) q)
  · intro M₁ M₂ k hM; let k' : Fin r := ⟨k.val, k.isLt.trans i.isLt⟩
    rw [hM (β k') q (Or.inl (β.injective.ne (Fin.ne_of_lt k.isLt)))]

private theorem hfsBackSubCol_eq_sum {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜) (q : Fin p)
    (B : Matrix (Fin d) (Fin p) 𝕜) :
    hfsBackSubCol ρ γ β A_fact q B = Fin.foldr r (fun i acc ↦ hfsUpdate acc (β i) q
      (acc (β i) q - ∑ k ∈ Finset.Ioi i, star (A_fact (ρ k) (γ i)) * acc (β k) q)) B := by
  dsimp only [hfsBackSubCol]; congr 1; funext i acc; rw [foldr_hfsUpdate_sub]
  · congr 2; exact sum_fin_sub_eq_sum_Ioi i (fun k ↦ star (A_fact (ρ k) (γ i)) * acc (β k) q)
  · intro t M₁ M₂ hM; let k : Fin r := ⟨i.val + 1 + t.val, by omega⟩
    have hk_gt : i < k := by simp [k, Fin.lt_def]; omega
    rw [hM (β k) q (Or.inl (β.injective.ne hk_gt.ne'))]

/-- Single-column `hfsSolveCol` agrees unconditionally with `hfsSolveSumCol`. -/
theorem hfsSolveCol_eq_hfsSolveSumCol {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜) (q : Fin p)
    (B : Matrix (Fin d) (Fin p) 𝕜) :
    hfsSolveCol ρ γ β A_fact q B = hfsSolveSumCol ρ γ β A_fact q B := by
  dsimp only [hfsSolveCol, hfsSolveSumCol, hfsDiagScaleCol]
  rw [hfsForwardSubCol_eq_sum, hfsBackSubCol_eq_sum]

/-- Full-matrix `hfsSolve` agrees unconditionally with `hfsSolveSum`. -/
theorem hfsSolve_eq_hfsSolveSum {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin d) (Fin p) 𝕜) :
    hfsSolve ρ γ β A_fact B = hfsSolveSum ρ γ β A_fact B := by
  dsimp only [hfsSolve, hfsSolveSum]; congr 1; funext acc q
  exact hfsSolveCol_eq_hfsSolveSumCol ρ γ β A_fact q acc

omit [RCLike 𝕜] in
private theorem foldl_colwise_apply {d p : ℕ}
    (op : Fin p → Matrix (Fin d) (Fin p) 𝕜 → Matrix (Fin d) (Fin p) 𝕜)
    (hop_other : ∀ q B s q', q' ≠ q → op q B s q' = B s q')
    (hop_congr : ∀ q B₁ B₂, (∀ s, B₁ s q = B₂ s q) → ∀ s, op q B₁ s q = op q B₂ s q)
    (B : Matrix (Fin d) (Fin p) 𝕜) (s : Fin d) (q : Fin p) :
    Fin.foldl p (fun acc q' ↦ op q' acc) B s q = op q B s q := by
  have h_inv : ∀ (t : ℕ) (ht : t ≤ p), ∃ F : Matrix (Fin d) (Fin p) 𝕜,
      Fin.foldl t (fun acc (q' : Fin t) ↦ op ⟨q'.val, q'.isLt.trans_le ht⟩ acc) B = F ∧
      ∀ s' q', F s' q' = if q'.val < t then op q' B s' q' else B s' q' := by
    intro t ht; induction t with
    | zero => exact ⟨B, rfl, fun _ _ ↦ by simp⟩
    | succ t ih =>
      obtain ⟨F, hF, ih_eq⟩ := ih (Nat.le_of_succ_le ht)
      let q_t : Fin p := ⟨t, ht⟩
      have hfold : Fin.foldl (t + 1) (fun acc (q' : Fin (t + 1)) ↦
          op ⟨q'.val, q'.isLt.trans_le ht⟩ acc) B = op q_t F := by
        rw [Fin.foldl_succ_last]; exact congrArg (op q_t) hF
      refine ⟨op q_t F, hfold, fun s' q' ↦ ?_⟩
      by_cases hq : q' = q_t
      · subst hq
        have hlt : q_t.val < t + 1 := by simp [q_t]
        have hnotlt : ¬ q_t.val < t := by simp [q_t]
        simp only [hlt, ite_true]
        exact hop_congr q_t F B (fun s'' ↦ by simpa only [hnotlt, ite_false] using ih_eq s'' q_t) s'
      · rw [hop_other q_t F s' q' hq, ih_eq s' q']
        have hne_val : q'.val ≠ t := fun hv ↦ hq (Fin.ext hv)
        split_ifs with h1 h2 h2 <;> first | rfl | omega
  obtain ⟨F, hF, heq⟩ := h_inv p le_rfl
  have hFp : Fin.foldl p (fun acc q' ↦ op q' acc) B = F := hF
  rw [hFp, heq s q]; simp [q.isLt]

omit [RCLike 𝕜] in
private def rowUpdateRun {d p r : ℕ} (β : Fin r ↪ Fin d) (q : Fin p)
    (step : Fin r → 𝕜 → (Fin r → 𝕜) → 𝕜) (t : ℕ) (ht : t ≤ r)
    (M : Matrix (Fin d) (Fin p) 𝕜) : Matrix (Fin d) (Fin p) 𝕜 :=
  Fin.foldl t (fun acc (i : Fin t) ↦
    let i' : Fin r := ⟨i.val, i.isLt.trans_le ht⟩
    hfsUpdate acc (β i') q (step i' (acc (β i') q) fun k ↦ acc (β k) q)) M

omit [RCLike 𝕜] in
private theorem foldl_row_update_spec {d p r : ℕ} (β : Fin r ↪ Fin d) (q : Fin p)
    (step : Fin r → 𝕜 → (Fin r → 𝕜) → 𝕜)
    (hstep : ∀ (i : Fin r) (v : 𝕜) (f₁ f₂ : Fin r → 𝕜),
      (∀ k : Fin r, k < i → f₁ k = f₂ k) → step i v f₁ = step i v f₂)
    (B : Matrix (Fin d) (Fin p) 𝕜) :
    (∀ s q', (s ∉ Set.range β ∨ q' ≠ q) → rowUpdateRun β q step r le_rfl B s q' = B s q') ∧
    (∀ B₂ : Matrix (Fin d) (Fin p) 𝕜, (∀ s, B s q = B₂ s q) →
      ∀ s, rowUpdateRun β q step r le_rfl B s q = rowUpdateRun β q step r le_rfl B₂ s q) ∧
    (∀ i : Fin r, rowUpdateRun β q step r le_rfl B (β i) q =
      step i (B (β i) q) fun k ↦ rowUpdateRun β q step r le_rfl B (β k) q) := by
  have h_inv : ∀ (t : ℕ) (ht : t ≤ r),
      (∀ s q', ((¬ ∃ i : Fin r, i.val < t ∧ s = β i) ∨ q' ≠ q) →
        rowUpdateRun β q step t ht B s q' = B s q') ∧
      (∀ B₂ : Matrix (Fin d) (Fin p) 𝕜, (∀ s, B s q = B₂ s q) →
        ∀ s, rowUpdateRun β q step t ht B s q = rowUpdateRun β q step t ht B₂ s q) ∧
      (∀ i : Fin r, i.val < t → rowUpdateRun β q step t ht B (β i) q =
        step i (B (β i) q) fun k ↦ rowUpdateRun β q step t ht B (β k) q) := by
    intro t ht; induction t with
    | zero => exact ⟨fun _ _ _ ↦ rfl, fun _ hB s ↦ hB s, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ t ih =>
      have ht' := Nat.le_of_succ_le ht
      obtain ⟨ih_frame, ih_congr, ih_eq⟩ := ih ht'
      let i_t : Fin r := ⟨t, ht⟩
      have hfold : ∀ M : Matrix (Fin d) (Fin p) 𝕜, rowUpdateRun β q step (t + 1) ht M =
          hfsUpdate (rowUpdateRun β q step t ht' M) (β i_t) q
            (step i_t (rowUpdateRun β q step t ht' M (β i_t) q)
              fun k ↦ rowUpdateRun β q step t ht' M (β k) q) := by
        intro M; dsimp only [rowUpdateRun]; rw [Fin.foldl_succ_last]; rfl
      refine ⟨fun s q' hne ↦ ?_, fun B₂ hB s ↦ ?_, fun i hi ↦ ?_⟩
      · rw [hfold B, hfsUpdate_of_ne _ _ (hne.imp_left fun hs hlast ↦
            hs ⟨i_t, Nat.lt_succ_self t, hlast⟩),
          ih_frame s q' (hne.imp_left fun hs ⟨i, hi, hs_eq⟩ ↦
            hs ⟨i, Nat.lt_succ_of_lt hi, hs_eq⟩)]
      · rw [hfold B, hfold B₂]; have hprev := ih_congr B₂ hB
        by_cases hs : s = β i_t
        · subst hs; rw [hfsUpdate_self, hfsUpdate_self, hprev (β i_t)]
          exact hstep i_t _ _ _ fun k _ ↦ hprev (β k)
        · rw [hfsUpdate_of_row_ne _ _ _ _ hs, hfsUpdate_of_row_ne _ _ _ _ hs, hprev s]
      · rw [hfold B]; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hval
        · rw [hfsUpdate_of_row_ne _ _ _ _ (β.injective.ne (Fin.ne_of_lt hlt)), ih_eq i hlt]
          exact hstep i _ _ _ fun k hk ↦
            (hfsUpdate_of_row_ne _ _ _ _ (β.injective.ne (Fin.ne_of_lt (hk.trans hlt)))).symm
        · have hi_eq : i = i_t := Fin.ext hval
          subst hi_eq
          have hnot_mem : ¬ ∃ k : Fin r, k.val < t ∧ β i_t = β k := by
            rintro ⟨k, hk, hk_eq⟩; have hki : k = i_t := β.injective hk_eq.symm
            subst hki; exact Nat.lt_irrefl t hk
          rw [hfsUpdate_self, ih_frame (β i_t) q (Or.inl hnot_mem)]
          exact hstep i_t _ _ _ fun k hk ↦
            (hfsUpdate_of_row_ne _ _ _ _ (β.injective.ne (Fin.ne_of_lt hk))).symm
  obtain ⟨hframe, hcongr, heq⟩ := h_inv r le_rfl
  exact ⟨fun s q' hne ↦ hframe s q' (hne.imp_left fun hs ⟨i, _, hs_eq⟩ ↦ hs ⟨i, hs_eq.symm⟩),
    hcongr, fun i ↦ heq i i.isLt⟩

private theorem hfsForwardSubCol_spec {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜) (q : Fin p)
    (B : Matrix (Fin d) (Fin p) 𝕜) :
    (∀ s q', (s ∉ Set.range β ∨ q' ≠ q) → hfsForwardSubCol ρ γ β A_fact q B s q' = B s q') ∧
      (∀ B₂ : Matrix (Fin d) (Fin p) 𝕜, (∀ s, B s q = B₂ s q) →
        ∀ s, hfsForwardSubCol ρ γ β A_fact q B s q = hfsForwardSubCol ρ γ β A_fact q B₂ s q) ∧
      (∀ i : Fin r, hfsForwardSubCol ρ γ β A_fact q B (β i) q = B (β i) q -
        ∑ k ∈ Finset.Iio i, A_fact (ρ i) (γ k) * hfsForwardSubCol ρ γ β A_fact q B (β k) q) := by
  have heq_run : ∀ M, hfsForwardSubCol ρ γ β A_fact q M =
      rowUpdateRun β q (fun i v f ↦ v - ∑ k ∈ Finset.Iio i, A_fact (ρ i) (γ k) * f k) r le_rfl M :=
    hfsForwardSubCol_eq_sum ρ γ β A_fact q
  have hspec := foldl_row_update_spec β q
    (fun i v f ↦ v - ∑ k ∈ Finset.Iio i, A_fact (ρ i) (γ k) * f k)
    (fun i v _ _ hf ↦ congrArg (v - ·)
      (Finset.sum_congr rfl fun k hk ↦ by rw [hf k (Finset.mem_Iio.mp hk)])) B
  simpa only [← heq_run] using hspec

private theorem hfsDiagScaleCol_spec {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜) (q : Fin p)
    (B : Matrix (Fin d) (Fin p) 𝕜) :
    (∀ s q', (s ∉ Set.range β ∨ q' ≠ q) → hfsDiagScaleCol ρ γ β A_fact q B s q' = B s q') ∧
      (∀ B₂ : Matrix (Fin d) (Fin p) 𝕜, (∀ s, B s q = B₂ s q) →
        ∀ s, hfsDiagScaleCol ρ γ β A_fact q B s q = hfsDiagScaleCol ρ γ β A_fact q B₂ s q) ∧
      (∀ i : Fin r, hfsDiagScaleCol ρ γ β A_fact q B (β i) q =
        B (β i) q / A_fact (ρ i) (γ i)) :=
  foldl_row_update_spec β q (fun i v _ ↦ v / A_fact (ρ i) (γ i)) (fun _ _ _ _ _ ↦ rfl) B

omit [RCLike 𝕜] in
private def rowUpdateRunR {d p r : ℕ} (β : Fin r ↪ Fin d) (q : Fin p)
    (step : Fin r → 𝕜 → (Fin r → 𝕜) → 𝕜) (M : Matrix (Fin d) (Fin p) 𝕜) :
    Matrix (Fin d) (Fin p) 𝕜 :=
  Fin.foldr r (fun i acc ↦ hfsUpdate acc (β i) q (step i (acc (β i) q) fun k ↦ acc (β k) q)) M

omit [RCLike 𝕜] in
private theorem fin_foldr_eq_foldl_rev {α : Type*} :
    ∀ {r : ℕ} (g : Fin r → α → α) (x : α),
      Fin.foldr r g x = Fin.foldl r (fun acc i ↦ g i.rev acc) x
  | 0, _, _ => rfl
  | r + 1, g, x => by
    rw [Fin.foldr_succ, Fin.foldl_succ_last, Fin.rev_last]
    refine congrArg (g 0) ((fin_foldr_eq_foldl_rev (fun j acc ↦ g j.succ acc) x).trans ?_)
    congr 1; funext acc i; rw [Fin.rev_castSucc]

omit [RCLike 𝕜] in
private theorem foldr_row_update_spec {d p r : ℕ} (β : Fin r ↪ Fin d) (q : Fin p)
    (step : Fin r → 𝕜 → (Fin r → 𝕜) → 𝕜)
    (hstep : ∀ (i : Fin r) (v : 𝕜) (f₁ f₂ : Fin r → 𝕜),
      (∀ k : Fin r, i < k → f₁ k = f₂ k) → step i v f₁ = step i v f₂)
    (B : Matrix (Fin d) (Fin p) 𝕜) :
    (∀ s q', (s ∉ Set.range β ∨ q' ≠ q) → rowUpdateRunR β q step B s q' = B s q') ∧
    (∀ B₂ : Matrix (Fin d) (Fin p) 𝕜, (∀ s, B s q = B₂ s q) →
      ∀ s, rowUpdateRunR β q step B s q = rowUpdateRunR β q step B₂ s q) ∧
    (∀ i : Fin r, rowUpdateRunR β q step B (β i) q =
      step i (B (β i) q) fun k ↦ rowUpdateRunR β q step B (β k) q) := by
  let β_rev : Fin r ↪ Fin d := ⟨fun i ↦ β i.rev, fun _ _ h ↦ Fin.rev_injective (β.injective h)⟩
  let step_rev : Fin r → 𝕜 → (Fin r → 𝕜) → 𝕜 := fun i v f ↦ step i.rev v fun k ↦ f k.rev
  have hrun : ∀ M, rowUpdateRunR β q step M = rowUpdateRun β_rev q step_rev r le_rfl M := by
    intro M; dsimp only [rowUpdateRunR, rowUpdateRun]
    rw [fin_foldr_eq_foldl_rev]; congr 1; funext acc i
    have h_ir : (⟨i.val, i.isLt.trans_le le_rfl⟩ : Fin r) = i := rfl
    rw [h_ir]; dsimp only [β_rev, step_rev]
    exact congrArg (hfsUpdate acc (β i.rev) q)
      (hstep i.rev _ _ _ fun k _ ↦ congrFun (congrArg acc (congrArg β (Fin.rev_rev k).symm)) q)
  obtain ⟨hframe, hcongr, heq⟩ := foldl_row_update_spec β_rev q step_rev
    (fun i v _ _ hf ↦ hstep i.rev v _ _ fun k hk ↦
      hf k.rev ((Fin.rev_lt_rev.mpr hk).trans_eq (Fin.rev_rev i))) B
  refine ⟨fun s q' hne ↦ ?_, fun B₂ hB s ↦ ?_, fun i ↦ ?_⟩
  · rw [hrun B]; exact hframe s q' (hne.imp_left fun hs ⟨j, hj⟩ ↦ hs ⟨j.rev, hj⟩)
  · rw [hrun B, hrun B₂]; exact hcongr B₂ hB s
  · rw [hrun B]
    have hi : rowUpdateRun β_rev q step_rev r le_rfl B (β i.rev.rev) q =
        step i.rev.rev (B (β i.rev.rev) q)
          fun k ↦ rowUpdateRun β_rev q step_rev r le_rfl B (β k.rev.rev) q := heq i.rev
    rw [Fin.rev_rev] at hi; rw [hi]
    exact hstep i _ _ _ fun k _ ↦
      congrFun (congrArg (rowUpdateRun β_rev q step_rev r le_rfl B)
        (congrArg β (Fin.rev_rev k))) q

private theorem hfsBackSubCol_spec {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜) (q : Fin p)
    (B : Matrix (Fin d) (Fin p) 𝕜) :
    (∀ s q', (s ∉ Set.range β ∨ q' ≠ q) → hfsBackSubCol ρ γ β A_fact q B s q' = B s q') ∧
      (∀ B₂ : Matrix (Fin d) (Fin p) 𝕜, (∀ s, B s q = B₂ s q) →
        ∀ s, hfsBackSubCol ρ γ β A_fact q B s q = hfsBackSubCol ρ γ β A_fact q B₂ s q) ∧
      (∀ i : Fin r, hfsBackSubCol ρ γ β A_fact q B (β i) q = B (β i) q -
        ∑ k ∈ Finset.Ioi i,
          star (A_fact (ρ k) (γ i)) * hfsBackSubCol ρ γ β A_fact q B (β k) q) := by
  have heq_run : ∀ M, hfsBackSubCol ρ γ β A_fact q M =
      rowUpdateRunR β q (fun i v f ↦ v - ∑ k ∈ Finset.Ioi i, star (A_fact (ρ k) (γ i)) * f k) M :=
    hfsBackSubCol_eq_sum ρ γ β A_fact q
  have hspec := foldr_row_update_spec β q
    (fun i v f ↦ v - ∑ k ∈ Finset.Ioi i, star (A_fact (ρ k) (γ i)) * f k)
    (fun i v _ _ hf ↦ congrArg (v - ·)
      (Finset.sum_congr rfl fun k hk ↦ by rw [hf k (Finset.mem_Ioi.mp hk)])) B
  simpa only [← heq_run] using hspec

private theorem hfsForwardSub_apply_col {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin d) (Fin p) 𝕜)
    (s : Fin d) (q : Fin p) :
    hfsForwardSub ρ γ β A_fact B s q = hfsForwardSubCol ρ γ β A_fact q B s q :=
  foldl_colwise_apply _
    (fun q' M s' _ hne ↦ (hfsForwardSubCol_spec ρ γ β A_fact q' M).1 s' _ (Or.inr hne))
    (fun q' M₁ _ hM ↦ (hfsForwardSubCol_spec ρ γ β A_fact q' M₁).2.1 _ hM) B s q

private theorem hfsDiagScale_apply_col {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin d) (Fin p) 𝕜)
    (s : Fin d) (q : Fin p) :
    hfsDiagScale ρ γ β A_fact B s q = hfsDiagScaleCol ρ γ β A_fact q B s q :=
  foldl_colwise_apply _
    (fun q' M s' _ hne ↦ (hfsDiagScaleCol_spec ρ γ β A_fact q' M).1 s' _ (Or.inr hne))
    (fun q' M₁ _ hM ↦ (hfsDiagScaleCol_spec ρ γ β A_fact q' M₁).2.1 _ hM) B s q

private theorem hfsBackSub_apply_col {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin d) (Fin p) 𝕜)
    (s : Fin d) (q : Fin p) :
    hfsBackSub ρ γ β A_fact B s q = hfsBackSubCol ρ γ β A_fact q B s q :=
  foldl_colwise_apply _
    (fun q' M s' _ hne ↦ (hfsBackSubCol_spec ρ γ β A_fact q' M).1 s' _ (Or.inr hne))
    (fun q' M₁ _ hM ↦ (hfsBackSubCol_spec ρ γ β A_fact q' M₁).2.1 _ hM) B s q

/-- Column `q` of `hfsSolve` agrees with `hfsSolveCol` at column `q`. -/
theorem hfsSolve_apply_col {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin d) (Fin p) 𝕜)
    (s : Fin d) (q : Fin p) :
    hfsSolve ρ γ β A_fact B s q = hfsSolveCol ρ γ β A_fact q B s q :=
  foldl_colwise_apply _
    (fun q' M s' _ hne ↦ by
      dsimp only [hfsSolveCol]
      rw [(hfsBackSubCol_spec ρ γ β A_fact q' _).1 s' _ (Or.inr hne),
        (hfsDiagScaleCol_spec ρ γ β A_fact q' _).1 s' _ (Or.inr hne),
        (hfsForwardSubCol_spec ρ γ β A_fact q' _).1 s' _ (Or.inr hne)])
    (fun q' _ _ hM s' ↦ by
      dsimp only [hfsSolveCol]
      exact (hfsBackSubCol_spec ρ γ β A_fact q' _).2.1 _
        (fun s₁ ↦ (hfsDiagScaleCol_spec ρ γ β A_fact q' _).2.1 _
          (fun s₂ ↦ (hfsForwardSubCol_spec ρ γ β A_fact q' _).2.1 _ hM s₂) s₁) s') B s q

/-- Full-matrix `hfsSolve` equals the composition of full-matrix forward substitution, diagonal
scaling, and back substitution. -/
theorem hfsSolve_eq_comp {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin d) (Fin p) 𝕜) :
    hfsSolve ρ γ β A_fact B =
      hfsBackSub ρ γ β A_fact (hfsDiagScale ρ γ β A_fact (hfsForwardSub ρ γ β A_fact B)) := by
  ext s q; rw [hfsSolve_apply_col, hfsBackSub_apply_col]; dsimp only [hfsSolveCol]
  refine (hfsBackSubCol_spec ρ γ β A_fact q _).2.1 _ (fun s₁ ↦ ?_) s
  rw [hfsDiagScale_apply_col]
  exact (hfsDiagScaleCol_spec ρ γ β A_fact q _).2.1 _
    (fun s₂ ↦ (hfsForwardSub_apply_col ρ γ β A_fact B s₂ q).symm) s₁

/-- Rows outside `Set.range β` are untouched by `hfsForwardSub`. -/
theorem hfsForwardSub_apply_of_not_mem_range {m n d p r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin d) (Fin p) 𝕜) {s : Fin d} (hs : s ∉ Set.range β) (q : Fin p) :
    hfsForwardSub ρ γ β A_fact B s q = B s q :=
  (hfsForwardSub_apply_col ρ γ β A_fact B s q).trans
    ((hfsForwardSubCol_spec ρ γ β A_fact q B).1 s q (Or.inl hs))

/-- Rows outside `Set.range β` are untouched by `hfsDiagScale`. -/
theorem hfsDiagScale_apply_of_not_mem_range {m n d p r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin d) (Fin p) 𝕜) {s : Fin d} (hs : s ∉ Set.range β) (q : Fin p) :
    hfsDiagScale ρ γ β A_fact B s q = B s q :=
  (hfsDiagScale_apply_col ρ γ β A_fact B s q).trans
    ((hfsDiagScaleCol_spec ρ γ β A_fact q B).1 s q (Or.inl hs))

/-- Rows outside `Set.range β` are untouched by `hfsBackSub`. -/
theorem hfsBackSub_apply_of_not_mem_range {m n d p r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin d) (Fin p) 𝕜) {s : Fin d} (hs : s ∉ Set.range β) (q : Fin p) :
    hfsBackSub ρ γ β A_fact B s q = B s q :=
  (hfsBackSub_apply_col ρ γ β A_fact B s q).trans
    ((hfsBackSubCol_spec ρ γ β A_fact q B).1 s q (Or.inl hs))

/-- **Frame preservation for `hfsSolve`**: rows `s ∉ Set.range β` of `B` are untouched. -/
theorem hfsSolve_apply_of_not_mem_range {m n d p r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin d) (Fin p) 𝕜) {s : Fin d} (hs : s ∉ Set.range β) (q : Fin p) :
    hfsSolve ρ γ β A_fact B s q = B s q := by
  rw [hfsSolve_eq_comp, hfsBackSub_apply_of_not_mem_range _ _ _ _ _ hs,
    hfsDiagScale_apply_of_not_mem_range _ _ _ _ _ hs,
    hfsForwardSub_apply_of_not_mem_range _ _ _ _ _ hs]

/-- **Frame preservation for `hfs`**: rows `s ∉ Set.range ρ` of `B` are untouched. -/
theorem hfs_snd_apply_of_not_mem_range {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin p) 𝕜)
    {s : Fin m} (hs : s ∉ Set.range ρ) (q : Fin p) : (hfs ρ γ A B).2 s q = B s q :=
  hfsSolve_apply_of_not_mem_range ρ γ ρ (hfsFactor ρ γ A) B hs q

/-- Forward substitution solves $\mathcal{L} Y_1 = C$. -/
theorem hfsLower_mul_hfsForwardSub {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin d) (Fin p) 𝕜) :
    hfsLower ρ γ A_fact * Matrix.of (fun i q ↦ hfsForwardSub ρ γ β A_fact B (β i) q) =
      Matrix.of (fun i q ↦ B (β i) q) := by
  ext i q; simp only [Matrix.mul_apply, Matrix.of_apply]
  have hsub : ∑ k : Fin r,
      hfsLower ρ γ A_fact i k * hfsForwardSub ρ γ β A_fact B (β k) q =
      ∑ k ∈ Finset.Iic i, hfsLower ρ γ A_fact i k * hfsForwardSub ρ γ β A_fact B (β k) q := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    rw [Finset.mem_Iic, not_le] at hk; rw [hfsLower_apply_of_gt _ _ _ hk, zero_mul]
  have hIic : (Finset.Iic i : Finset (Fin r)) = insert i (Finset.Iio i) := by
    ext k; simp [le_iff_lt_or_eq, eq_comm]
  rw [hsub, hIic, Finset.sum_insert (by simp), hfsLower_apply_diag, one_mul]
  have htail : ∑ k ∈ Finset.Iio i,
      hfsLower ρ γ A_fact i k * hfsForwardSub ρ γ β A_fact B (β k) q =
      ∑ k ∈ Finset.Iio i, A_fact (ρ i) (γ k) * hfsForwardSubCol ρ γ β A_fact q B (β k) q :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [hfsLower_apply_of_lt _ _ _ (Finset.mem_Iio.mp hk), hfsForwardSub_apply_col]
  rw [htail, hfsForwardSub_apply_col, (hfsForwardSubCol_spec ρ γ β A_fact q B).2.2 i]; ring

/-- Diagonal scaling solves $\mathcal{D} Y_2 = Y_1$ whenever all pivots are nonzero. -/
theorem hfsDiag_mul_hfsDiagScale {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) {A_fact : Matrix (Fin m) (Fin n) 𝕜}
    (hdiag : ∀ i : Fin r, A_fact (ρ i) (γ i) ≠ 0) (B : Matrix (Fin d) (Fin p) 𝕜) :
    hfsDiag ρ γ A_fact * Matrix.of (fun i q ↦ hfsDiagScale ρ γ β A_fact B (β i) q) =
      Matrix.of (fun i q ↦ B (β i) q) := by
  ext i q
  rw [hfsDiag, Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, hfsDiagScale_apply_col,
    (hfsDiagScaleCol_spec ρ γ β A_fact q B).2.2 i, mul_div_cancel₀ _ (hdiag i)]

/-- Back substitution solves $\mathcal{L}^* Y_3 = Y_2$. -/
theorem hfsLower_conjTranspose_mul_hfsBackSub {m n d p r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin d) (Fin p) 𝕜) :
    (hfsLower ρ γ A_fact)ᴴ * Matrix.of (fun i q ↦ hfsBackSub ρ γ β A_fact B (β i) q) =
      Matrix.of (fun i q ↦ B (β i) q) := by
  ext i q; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hsub : ∑ k : Fin r,
      star (hfsLower ρ γ A_fact k i) * hfsBackSub ρ γ β A_fact B (β k) q =
      ∑ k ∈ Finset.Ici i, star (hfsLower ρ γ A_fact k i) * hfsBackSub ρ γ β A_fact B (β k) q := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    rw [Finset.mem_Ici, not_le] at hk; rw [hfsLower_apply_of_gt _ _ _ hk, star_zero, zero_mul]
  have hIci : (Finset.Ici i : Finset (Fin r)) = insert i (Finset.Ioi i) := by
    ext k; simp [le_iff_lt_or_eq]
  rw [hsub, hIci, Finset.sum_insert (by simp), hfsLower_apply_diag, star_one, one_mul]
  have htail : ∑ k ∈ Finset.Ioi i,
      star (hfsLower ρ γ A_fact k i) * hfsBackSub ρ γ β A_fact B (β k) q =
      ∑ k ∈ Finset.Ioi i, star (A_fact (ρ k) (γ i)) * hfsBackSubCol ρ γ β A_fact q B (β k) q :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [hfsLower_apply_of_lt _ _ _ (Finset.mem_Ioi.mp hk), hfsBackSub_apply_col]
  rw [htail, hfsBackSub_apply_col, (hfsBackSubCol_spec ρ γ β A_fact q B).2.2 i]; ring

/-- **General linear-system equation for `hfsSolve`**: for nonzero pivots,
`L_cal * D_cal * L_calᴴ * Y = C`. -/
theorem hfsLower_mul_hfsDiag_mul_hfsSolve {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) {A_fact : Matrix (Fin m) (Fin n) 𝕜}
    (hdiag : ∀ i : Fin r, A_fact (ρ i) (γ i) ≠ 0) (B : Matrix (Fin d) (Fin p) 𝕜) :
    hfsLower ρ γ A_fact * hfsDiag ρ γ A_fact * (hfsLower ρ γ A_fact)ᴴ *
        Matrix.of (fun i q ↦ hfsSolve ρ γ β A_fact B (β i) q) =
      Matrix.of (fun i q ↦ B (β i) q) := by
  simp only [hfsSolve_eq_comp, Matrix.mul_assoc]
  rw [hfsLower_conjTranspose_mul_hfsBackSub, hfsDiag_mul_hfsDiagScale ρ γ β hdiag,
    hfsLower_mul_hfsForwardSub]

/-- **General inverse formula for `hfsSolve`**: for nonzero pivots, the extracted `r × p` submatrix
of `hfsSolve ρ γ β A_fact B` equals `(L_cal * D_cal * L_calᴴ)⁻¹ * C`. -/
theorem hfsSolve_submatrix_eq {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) {A_fact : Matrix (Fin m) (Fin n) 𝕜}
    (hdiag : ∀ i : Fin r, A_fact (ρ i) (γ i) ≠ 0) (B : Matrix (Fin d) (Fin p) 𝕜) :
    Matrix.of (fun i q ↦ hfsSolve ρ γ β A_fact B (β i) q) =
      (hfsLower ρ γ A_fact * hfsDiag ρ γ A_fact * (hfsLower ρ γ A_fact)ᴴ)⁻¹ *
        Matrix.of (fun i q ↦ B (β i) q) := by
  let M := hfsLower ρ γ A_fact * hfsDiag ρ γ A_fact * (hfsLower ρ γ A_fact)ᴴ
  have hLdet : (hfsLower ρ γ A_fact).det = 1 :=
    (isUnitLowerTriangular_hfsLower ρ γ A_fact).det_eq_one
  have hMdet : IsUnit M.det := by
    dsimp only [M]
    rw [Matrix.det_mul, Matrix.det_mul, hLdet, Matrix.det_conjTranspose, hLdet, star_one,
      one_mul, mul_one, isUnit_iff_ne_zero, hfsDiag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i
  rw [← hfsLower_mul_hfsDiag_mul_hfsSolve ρ γ β hdiag B, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul M hMdet, Matrix.one_mul]

/-- **Correctness of `hfsSolve` after `hfsFactor`**: when `H.PosDef` and `A (ρ j) (γ i) = H j i`
for `i ≤ j`, solving with `hfsFactor ρ γ A` along any `β : Fin r ↪ Fin d` computes
`H⁻¹ * Matrix.of (fun i q ↦ B (β i) q)`. -/
theorem hfsSolve_hfsFactor_eq_inv_mul {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) {A : Matrix (Fin m) (Fin n) 𝕜} {H : Matrix (Fin r) (Fin r) 𝕜}
    (hH : H.PosDef) (hAH : ∀ i j : Fin r, i ≤ j → A (ρ j) (γ i) = H j i)
    (B : Matrix (Fin d) (Fin p) 𝕜) :
    Matrix.of (fun i q ↦ hfsSolve ρ γ β (hfsFactor ρ γ A) B (β i) q) =
      H⁻¹ * Matrix.of (fun i q ↦ B (β i) q) := by
  rw [hfsSolve_submatrix_eq ρ γ β (hfsFactor_diag_ne_zero ρ γ hH hAH) B,
    hfsLower_mul_hfsDiag_mul_conjTranspose ρ γ hH hAH]

/-- **Main correctness theorem for Algorithm HFS**: when `H.PosDef` and `A (ρ j) (γ i) = H j i`
for `i ≤ j`, the rows `ρ` of `(hfs ρ γ A B).2` equal `H⁻¹ * Matrix.of (fun i q ↦ B (ρ i) q)`. -/
theorem hfs_eq_inv_mul {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    {A : Matrix (Fin m) (Fin n) 𝕜} {H : Matrix (Fin r) (Fin r) 𝕜}
    (hH : H.PosDef) (hAH : ∀ i j : Fin r, i ≤ j → A (ρ j) (γ i) = H j i)
    (B : Matrix (Fin m) (Fin p) 𝕜) :
    Matrix.of (fun i q ↦ (hfs ρ γ A B).2 (ρ i) q) =
      H⁻¹ * Matrix.of (fun i q ↦ B (ρ i) q) :=
  hfsSolve_hfsFactor_eq_inv_mul ρ γ ρ hH hAH B

end LowerSolve

/-! ### 5. Transposed upper-triangular $\mathcal{L}\mathcal{D}\mathcal{L}^*$ variant -/

section UpperHFS

/-- Implicit unit-lower-triangular factor $\mathcal{L} \in \mathrm{M}_r(\mathbb{K})$ whose
transpose is stored in `(ρ i, γ j)` (`i < j`) of `A_fact`. -/
def upperHfsLower {α : Type*} [Zero α] [One α] {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A_fact : Matrix (Fin m) (Fin n) α) : Matrix (Fin r) (Fin r) α :=
  Matrix.of fun j i ↦ if i < j then A_fact (ρ i) (γ j) else if j = i then 1 else 0

/-- Diagonal factor $\mathcal{D} \in \mathrm{M}_r(\mathbb{K})$ stored along `(ρ i, γ i)`. -/
def upperHfsDiag {α : Type*} [Zero α] {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A_fact : Matrix (Fin m) (Fin n) α) : Matrix (Fin r) (Fin r) α :=
  Matrix.diagonal fun i ↦ A_fact (ρ i) (γ i)

/-- `upperHfsLower ρ γ A_fact` agrees identically with `hfsLower γ ρ A_factᵀ`. -/
theorem upperHfsLower_eq_hfsLower_transpose {α : Type*} [Zero α] [One α] {m n r : ℕ}
    (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (A_fact : Matrix (Fin m) (Fin n) α) :
    upperHfsLower ρ γ A_fact = hfsLower γ ρ A_factᵀ := by rfl

/-- `upperHfsDiag ρ γ A_fact` agrees identically with `hfsDiag γ ρ A_factᵀ`. -/
theorem upperHfsDiag_eq_hfsDiag_transpose {α : Type*} [Zero α] {m n r : ℕ}
    (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (A_fact : Matrix (Fin m) (Fin n) α) :
    upperHfsDiag ρ γ A_fact = hfsDiag γ ρ A_factᵀ := by rfl

section RCLikeUpper

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Diagonal pivot update loop for the transposed upper-triangular factorization, subtracting
`M (ρ k) (γ i) * star (M (ρ k) (γ i)) * M (ρ k) (γ k)` from `M (ρ i) (γ i)` for `0 ≤ k < i`. -/
def upperHfsFactorDiagStep {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (i : Fin r) (M : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  Fin.foldl i.val (fun acc (k : Fin i.val) ↦
    let k' : Fin r := ⟨k.val, k.isLt.trans i.isLt⟩
    hfsUpdate acc (ρ i) (γ i)
      (acc (ρ i) (γ i) - acc (ρ k') (γ i) * star (acc (ρ k') (γ i)) * acc (ρ k') (γ k'))) M

/-- Superdiagonal update at `(ρ i, γ j)` (`i < j`), subtracting
`M (ρ k) (γ j) * star (M (ρ k) (γ i)) * M (ρ k) (γ k)` for `0 ≤ k < i` and dividing by
`M (ρ i) (γ i)`. -/
def upperHfsFactorSuperdiagEntry {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (i j : Fin r) (M : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  let M₁ := Fin.foldl i.val (fun acc (k : Fin i.val) ↦
    let k' : Fin r := ⟨k.val, k.isLt.trans i.isLt⟩
    hfsUpdate acc (ρ i) (γ j)
      (acc (ρ i) (γ j) - acc (ρ k') (γ j) * star (acc (ρ k') (γ i)) * acc (ρ k') (γ k'))) M
  hfsUpdate M₁ (ρ i) (γ j) (M₁ (ρ i) (γ j) / M₁ (ρ i) (γ i))

/-- Outer step `i` of the transposed upper-triangular $\mathcal{L}\mathcal{D}\mathcal{L}^*$
factorization: updates `(ρ i, γ i)` and then `(ρ i, γ j)` for `i + 1 ≤ j < r`. -/
def upperHfsFactorStep {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (i : Fin r) (M : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  Fin.foldl (r - (i.val + 1)) (fun acc (t : Fin (r - (i.val + 1))) ↦
    upperHfsFactorSuperdiagEntry ρ γ i ⟨i.val + 1 + t.val, by omega⟩ acc)
    (upperHfsFactorDiagStep ρ γ i M)

/-- In-place transposed upper-triangular $\mathcal{L}\mathcal{D}\mathcal{L}^*$ factorization:
treats `(ρ i, γ j)` (`i ≤ j`) as `H j i` and overwrites `(ρ i, γ j)` (`i < j`) with the transpose
of $\mathcal{L}$ and `(ρ i, γ i)` with $\mathcal{D}$. -/
def upperHfsFactor {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  Fin.foldl r (fun acc i ↦ upperHfsFactorStep ρ γ i acc) A

/-- Unfolding equation for `upperHfsFactor`. -/
theorem upperHfsFactor_def {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    upperHfsFactor ρ γ A = Fin.foldl r (fun acc i ↦ upperHfsFactorStep ρ γ i acc) A := by rfl

/-- Single-column in-place solve for the transposed upper-triangular factorization on column `q`
along row indices `β : Fin r ↪ Fin d`. -/
def upperHfsSolveCol {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d)
    (A_fact : Matrix (Fin m) (Fin n) 𝕜) (q : Fin p) (B : Matrix (Fin d) (Fin p) 𝕜) :
    Matrix (Fin d) (Fin p) 𝕜 :=
  let B₁ := Fin.foldl r (fun acc (i : Fin r) ↦
    hfsUpdate acc (β i) q
      (acc (β i) q - ∑ k ∈ Finset.Iio i, A_fact (ρ k) (γ i) * acc (β k) q)) B
  let B₂ := Fin.foldl r (fun acc (i : Fin r) ↦
    hfsUpdate acc (β i) q (acc (β i) q / A_fact (ρ i) (γ i))) B₁
  Fin.foldr r (fun (i : Fin r) acc ↦
    hfsUpdate acc (β i) q
      (acc (β i) q - ∑ k ∈ Finset.Ioi i, star (A_fact (ρ i) (γ k)) * acc (β k) q)) B₂

/-- Full-matrix in-place solve for the transposed upper-triangular factorization across columns
`0 ≤ q < p`. -/
def upperHfsSolve {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d)
    (A_fact : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin d) (Fin p) 𝕜) :
    Matrix (Fin d) (Fin p) 𝕜 :=
  Fin.foldl p (fun acc q ↦ upperHfsSolveCol ρ γ β A_fact q acc) B

/-- Unfolding equation for `upperHfsSolve`. -/
theorem upperHfsSolve_def {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin d) (Fin p) 𝕜) :
    upperHfsSolve ρ γ β A_fact B =
      Fin.foldl p (fun acc q ↦ upperHfsSolveCol ρ γ β A_fact q acc) B := by rfl

private theorem transpose_upperHfsFactorSuperdiagEntry {m n r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (i j : Fin r) (M : Matrix (Fin m) (Fin n) 𝕜) :
    (upperHfsFactorSuperdiagEntry ρ γ i j M)ᵀ = hfsFactorSubdiagEntry γ ρ i j Mᵀ := by
  dsimp only [upperHfsFactorSuperdiagEntry, hfsFactorSubdiagEntry]; rw [transpose_hfsUpdate]
  have hinner : (Fin.foldl i.val (fun acc (k : Fin i.val) ↦
      let k' : Fin r := ⟨k.val, k.isLt.trans i.isLt⟩
      hfsUpdate acc (ρ i) (γ j)
        (acc (ρ i) (γ j) - acc (ρ k') (γ j) * star (acc (ρ k') (γ i)) * acc (ρ k') (γ k'))) M)ᵀ =
      Fin.foldl i.val (fun acc (k : Fin i.val) ↦
        let k' : Fin r := ⟨k.val, k.isLt.trans i.isLt⟩
        hfsUpdate acc (γ j) (ρ i)
          (acc (γ j) (ρ i) - acc (γ j) (ρ k') * star (acc (γ i) (ρ k')) * acc (γ k') (ρ k')))
        Mᵀ := transpose_foldl _ _ (fun N _ ↦ transpose_hfsUpdate N _ _ _) M
  have hval : ∀ x y,
      Fin.foldl i.val (fun acc (k : Fin i.val) ↦
        let k' : Fin r := ⟨k.val, k.isLt.trans i.isLt⟩
        hfsUpdate acc (ρ i) (γ j)
          (acc (ρ i) (γ j) - acc (ρ k') (γ j) * star (acc (ρ k') (γ i)) * acc (ρ k') (γ k')))
        M x y =
      Fin.foldl i.val (fun acc (k : Fin i.val) ↦
        let k' : Fin r := ⟨k.val, k.isLt.trans i.isLt⟩
        hfsUpdate acc (γ j) (ρ i)
          (acc (γ j) (ρ i) - acc (γ j) (ρ k') * star (acc (γ i) (ρ k')) * acc (γ k') (ρ k')))
        Mᵀ y x := fun x y ↦ congrFun (congrFun hinner y) x
  rw [hinner]
  exact congrArg (hfsUpdate _ (γ j) (ρ i))
    (congrArg₂ (· / ·) (hval (ρ i) (γ j)) (hval (ρ i) (γ i)))

/-- **Exact transpose bridge for `upperHfsFactor`**:
`upperHfsFactor ρ γ A = (hfsFactor γ ρ Aᵀ)ᵀ`. -/
theorem upperHfsFactor_eq_transpose_hfsFactor {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) : upperHfsFactor ρ γ A = (hfsFactor γ ρ Aᵀ)ᵀ := by
  have hT : (upperHfsFactor ρ γ A)ᵀ = hfsFactor γ ρ Aᵀ := by
    dsimp only [upperHfsFactor, hfsFactor]
    refine transpose_foldl _ _ (fun M i ↦ ?_) A
    dsimp only [upperHfsFactorStep, hfsFactorStep]
    have hD : (upperHfsFactorDiagStep ρ γ i M)ᵀ = hfsFactorDiagStep γ ρ i Mᵀ :=
      transpose_foldl _ _ (fun N _ ↦ transpose_hfsUpdate N _ _ _) M
    rw [← hD]
    exact transpose_foldl _ _ (fun N _ ↦ transpose_upperHfsFactorSuperdiagEntry ρ γ i _ N)
      (upperHfsFactorDiagStep ρ γ i M)
  rw [← hT, Matrix.transpose_transpose]

/-- Single-column `upperHfsSolveCol` agrees unconditionally with `hfsSolveCol γ ρ β A_factᵀ`. -/
theorem upperHfsSolveCol_eq_hfsSolveCol_transpose {m n d p r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜) (q : Fin p)
    (B : Matrix (Fin d) (Fin p) 𝕜) :
    upperHfsSolveCol ρ γ β A_fact q B = hfsSolveCol γ ρ β A_factᵀ q B :=
  (hfsSolveCol_eq_hfsSolveSumCol γ ρ β A_factᵀ q B).symm

/-- **Exact transpose bridge for `upperHfsSolve`**:
`upperHfsSolve ρ γ β A_fact B = hfsSolve γ ρ β A_factᵀ B`. -/
theorem upperHfsSolve_eq_hfsSolve_transpose {m n d p r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin d) (Fin p) 𝕜) : upperHfsSolve ρ γ β A_fact B = hfsSolve γ ρ β A_factᵀ B :=
  (hfsSolve_eq_hfsSolveSum γ ρ β A_factᵀ B).symm

/-- Column `q` of `upperHfsSolve` agrees with `upperHfsSolveCol` at column `q`. -/
theorem upperHfsSolve_apply_col {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin d) (Fin p) 𝕜)
    (s : Fin d) (q : Fin p) :
    upperHfsSolve ρ γ β A_fact B s q = upperHfsSolveCol ρ γ β A_fact q B s q := by
  rw [upperHfsSolve_eq_hfsSolve_transpose, upperHfsSolveCol_eq_hfsSolveCol_transpose]
  exact hfsSolve_apply_col γ ρ β A_factᵀ B s q

/-- **Frame / non-disturbance theorem for `upperHfsFactor`**: entries `(s, c)` outside the indexed
upper triangle `{(ρ i, γ j) | i ≤ j}` are completely untouched by `upperHfsFactor`. -/
theorem upperHfsFactor_apply_of_not_mem_upper {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) {s : Fin m} {c : Fin n}
    (h : ¬ ∃ i j : Fin r, i ≤ j ∧ s = ρ i ∧ c = γ j) : upperHfsFactor ρ γ A s c = A s c := by
  rw [upperHfsFactor_eq_transpose_hfsFactor, Matrix.transpose_apply]
  exact hfsFactor_apply_of_not_mem_lower γ ρ Aᵀ fun ⟨i, j, hij, hc, hs⟩ ↦ h ⟨i, j, hij, hs, hc⟩

/-- Entries in the strict lower triangle `(ρ k, γ q)` (`q < k`) (the stored normalized entries of
$L$) are untouched by `upperHfsFactor`. -/
theorem upperHfsFactor_apply_strictLower {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) {q k : Fin r} (hqk : q < k) :
    upperHfsFactor ρ γ A (ρ k) (γ q) = A (ρ k) (γ q) := by
  rw [upperHfsFactor_eq_transpose_hfsFactor, Matrix.transpose_apply]
  exact hfsFactor_apply_strictUpper γ ρ Aᵀ hqk

/-- Rows outside `Set.range ρ` (such as sub-rank rows of $L$) are untouched by `upperHfsFactor`. -/
theorem upperHfsFactor_apply_of_row_not_mem_range {m n r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) {s : Fin m} (hs : s ∉ Set.range ρ)
    (c : Fin n) : upperHfsFactor ρ γ A s c = A s c :=
  upperHfsFactor_apply_of_not_mem_upper ρ γ A fun ⟨i, _, _, hrow, _⟩ ↦ hs ⟨i, hrow.symm⟩

/-- Columns outside `Set.range γ` are untouched by `upperHfsFactor`. -/
theorem upperHfsFactor_apply_of_col_not_mem_range {m n r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) (s : Fin m) {c : Fin n}
    (hc : c ∉ Set.range γ) : upperHfsFactor ρ γ A s c = A s c :=
  upperHfsFactor_apply_of_not_mem_upper ρ γ A fun ⟨_, j, _, _, hcol⟩ ↦ hc ⟨j, hcol.symm⟩

/-- When `(ρ i, γ j)` (`i ≤ j`) stores `H j i` for positive-definite `H`, the diagonal pivots
`(ρ i, γ i)` of `upperHfsFactor` equal `LDL.diagEntries hH i`. -/
theorem upperHfsFactor_diag_eq_ldl {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    {A : Matrix (Fin m) (Fin n) 𝕜} {H : Matrix (Fin r) (Fin r) 𝕜} (hH : H.PosDef)
    (hAH : ∀ i j : Fin r, i ≤ j → A (ρ i) (γ j) = H j i) (i : Fin r) :
    upperHfsFactor ρ γ A (ρ i) (γ i) = LDL.diagEntries hH i := by
  rw [upperHfsFactor_eq_transpose_hfsFactor, Matrix.transpose_apply]
  exact hfsFactor_diag_eq_ldl γ ρ hH hAH i

/-- Every diagonal pivot `(ρ i, γ i)` of `upperHfsFactor` on positive-definite `H` is positive. -/
theorem upperHfsFactor_diag_pos {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    {A : Matrix (Fin m) (Fin n) 𝕜} {H : Matrix (Fin r) (Fin r) 𝕜} (hH : H.PosDef)
    (hAH : ∀ i j : Fin r, i ≤ j → A (ρ i) (γ j) = H j i) (i : Fin r) :
    0 < upperHfsFactor ρ γ A (ρ i) (γ i) :=
  upperHfsFactor_diag_eq_ldl ρ γ hH hAH i ▸ LDL.diagEntries_pos hH i

/-- Every diagonal pivot `(ρ i, γ i)` of `upperHfsFactor` on positive-definite `H` is nonzero. -/
theorem upperHfsFactor_diag_ne_zero {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    {A : Matrix (Fin m) (Fin n) 𝕜} {H : Matrix (Fin r) (Fin r) 𝕜} (hH : H.PosDef)
    (hAH : ∀ i j : Fin r, i ≤ j → A (ρ i) (γ j) = H j i) (i : Fin r) :
    upperHfsFactor ρ γ A (ρ i) (γ i) ≠ 0 :=
  (upperHfsFactor_diag_pos ρ γ hH hAH i).ne'

/-- Strict superdiagonal entries `(ρ i, γ j)` (`i < j`) store `LDL.lower hH j i`. -/
theorem upperHfsFactor_superdiag_eq_ldl {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    {A : Matrix (Fin m) (Fin n) 𝕜} {H : Matrix (Fin r) (Fin r) 𝕜} (hH : H.PosDef)
    (hAH : ∀ i j : Fin r, i ≤ j → A (ρ i) (γ j) = H j i) {i j : Fin r} (hij : i < j) :
    upperHfsFactor ρ γ A (ρ i) (γ j) = LDL.lower hH j i := by
  rw [upperHfsFactor_eq_transpose_hfsFactor, Matrix.transpose_apply]
  exact hfsFactor_subdiag_eq_ldl γ ρ hH hAH hij

/-- Exact $\mathcal{L}\mathcal{D}\mathcal{L}^*$ reconstruction from `upperHfsFactor`. -/
theorem upperHfsLower_mul_upperHfsDiag_mul_conjTranspose {m n r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) {A : Matrix (Fin m) (Fin n) 𝕜} {H : Matrix (Fin r) (Fin r) 𝕜}
    (hH : H.PosDef) (hAH : ∀ i j : Fin r, i ≤ j → A (ρ i) (γ j) = H j i) :
    upperHfsLower ρ γ (upperHfsFactor ρ γ A) * upperHfsDiag ρ γ (upperHfsFactor ρ γ A) *
      (upperHfsLower ρ γ (upperHfsFactor ρ γ A))ᴴ = H := by
  rw [upperHfsLower_eq_hfsLower_transpose, upperHfsDiag_eq_hfsDiag_transpose,
    upperHfsFactor_eq_transpose_hfsFactor, Matrix.transpose_transpose]
  exact hfsLower_mul_hfsDiag_mul_conjTranspose γ ρ hH hAH

/-- **Frame preservation for `upperHfsSolve`**: rows `s ∉ Set.range β` of `B` are untouched. -/
theorem upperHfsSolve_apply_of_not_mem_range {m n d p r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪ Fin n) (β : Fin r ↪ Fin d) (A_fact : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin d) (Fin p) 𝕜) {s : Fin d} (hs : s ∉ Set.range β) (q : Fin p) :
    upperHfsSolve ρ γ β A_fact B s q = B s q := by
  rw [upperHfsSolve_eq_hfsSolve_transpose]
  exact hfsSolve_apply_of_not_mem_range γ ρ β A_factᵀ B hs q

/-- **General inverse formula for `upperHfsSolve`** for nonzero pivots. -/
theorem upperHfsSolve_submatrix_eq {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) {A_fact : Matrix (Fin m) (Fin n) 𝕜}
    (hdiag : ∀ i : Fin r, A_fact (ρ i) (γ i) ≠ 0) (B : Matrix (Fin d) (Fin p) 𝕜) :
    Matrix.of (fun i q ↦ upperHfsSolve ρ γ β A_fact B (β i) q) =
      (upperHfsLower ρ γ A_fact * upperHfsDiag ρ γ A_fact * (upperHfsLower ρ γ A_fact)ᴴ)⁻¹ *
        Matrix.of (fun i q ↦ B (β i) q) := by
  rw [upperHfsSolve_eq_hfsSolve_transpose, upperHfsLower_eq_hfsLower_transpose,
    upperHfsDiag_eq_hfsDiag_transpose]
  exact hfsSolve_submatrix_eq γ ρ β hdiag B

/-- **Main correctness theorem for `upperHfsSolve` after `upperHfsFactor`**: if `H.PosDef` and
`A (ρ i) (γ j) = H j i` for all `i ≤ j`, then `upperHfsSolve` computes
`H⁻¹ * Matrix.of (fun i q ↦ B (β i) q)` on rows `β`. -/
theorem upperHfsSolve_eq_inv_mul {m n d p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪ Fin n)
    (β : Fin r ↪ Fin d) {A : Matrix (Fin m) (Fin n) 𝕜} {H : Matrix (Fin r) (Fin r) 𝕜}
    (hH : H.PosDef) (hAH : ∀ i j : Fin r, i ≤ j → A (ρ i) (γ j) = H j i)
    (B : Matrix (Fin d) (Fin p) 𝕜) :
    Matrix.of (fun i q ↦ upperHfsSolve ρ γ β (upperHfsFactor ρ γ A) B (β i) q) =
      H⁻¹ * Matrix.of (fun i q ↦ B (β i) q) := by
  rw [upperHfsSolve_eq_hfsSolve_transpose, upperHfsFactor_eq_transpose_hfsFactor,
    Matrix.transpose_transpose]
  exact hfsSolve_hfsFactor_eq_inv_mul γ ρ β hH hAH B

end RCLikeUpper

end UpperHFS

/-! ### 6. Intended-domain complex Hermitian benchmark witness -/

section Witness

/-- Joint satisfiability witness over `ℂ`: a rectangular `3 × 4` complex host matrix `A` with
non-contiguous row and column embeddings `ρ : Fin 2 ↪ Fin 3` and `γ : Fin 2 ↪ Fin 4` storing a
non-diagonal complex Hermitian positive-definite `2 × 2` matrix `H` with nonzero imaginary
off-diagonal entries, satisfying all hypotheses of `hfs_eq_inv_mul` while leaving stored
super-pivot entries untouched. -/
theorem exists_complex_hfs_benchmark :
    ∃ (ρ : Fin 2 ↪ Fin 3) (γ : Fin 2 ↪ Fin 4) (A : Matrix (Fin 3) (Fin 4) ℂ)
      (H : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 2) ℂ),
      H.PosDef ∧ H 1 0 = 1 + Complex.I ∧ (∀ i j : Fin 2, i ≤ j → A (ρ j) (γ i) = H j i) ∧
      hfsFactor ρ γ A (ρ 0) (γ 1) = A (ρ 0) (γ 1) ∧
      Matrix.of (fun i q ↦ (hfs ρ γ A B).2 (ρ i) q) = H⁻¹ * Matrix.of (fun i q ↦ B (ρ i) q) := by
  let ρ : Fin 2 ↪ Fin 3 :=
    ⟨fun i ↦ if i = 0 then 1 else 2, fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢⟩
  let γ : Fin 2 ↪ Fin 4 :=
    ⟨fun i ↦ if i = 0 then 0 else 2, fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢⟩
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 - Complex.I
    else if i = 1 ∧ j = 1 then 1 else 0
  let H : Matrix (Fin 2) (Fin 2) ℂ := Mᴴ * M
  have hM_tri : M.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    exact ⟨fun i j hji ↦ by fin_cases i <;> fin_cases j <;> simp [M] at hji ⊢,
      fun i ↦ by fin_cases i <;> simp [M]⟩
  have hH_pos : H.PosDef := Matrix.PosDef.conjTranspose_mul_self M
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).2 hM_tri.isUnit_det))
  let A : Matrix (Fin 3) (Fin 4) ℂ := Matrix.of fun s c ↦
    if s = 1 ∧ c = 0 then H 0 0 else if s = 2 ∧ c = 0 then H 1 0
    else if s = 2 ∧ c = 2 then H 1 1 else 7 + Complex.I
  let B : Matrix (Fin 3) (Fin 2) ℂ :=
    Matrix.of fun s q ↦ (s.val + 1 : ℂ) + Complex.I * (q.val : ℂ)
  have hAH : ∀ i j : Fin 2, i ≤ j → A (ρ j) (γ i) = H j i := by
    intro i j hij; fin_cases i <;> fin_cases j
    · change A 1 0 = H 0 0; simp [A]
    · change A 2 0 = H 1 0; simp [A]
    · exact absurd hij (by decide)
    · change A 2 2 = H 1 1; simp [A]
  exact ⟨ρ, γ, A, H, B, hH_pos, by simp [H, M, Matrix.mul_apply], hAH,
    hfsFactor_apply_strictUpper ρ γ A (by decide : (0 : Fin 2) < 1),
    hfs_eq_inv_mul ρ γ hH_pos hAH B⟩

end Witness

attribute [nolint defsWithUnderscore] hfsUpdate hfsLower hfsDiag hfsFactorDiagStep
attribute [nolint defsWithUnderscore] hfsFactorSubdiagEntry hfsFactorStep hfsFactor
attribute [nolint defsWithUnderscore] hfsForwardSubCol hfsDiagScaleCol hfsBackSubCol hfsSolveCol
attribute [nolint defsWithUnderscore] hfsForwardSub hfsDiagScale hfsBackSub hfsSolve
attribute [nolint defsWithUnderscore] hfsSolveSumCol hfsSolveSum hfs upperHfsLower upperHfsDiag
attribute [nolint defsWithUnderscore] upperHfsFactorDiagStep upperHfsFactorSuperdiagEntry
attribute [nolint defsWithUnderscore] upperHfsFactorStep upperHfsFactor upperHfsSolveCol
attribute [nolint defsWithUnderscore] upperHfsSolve

end Papers.arxiv_2511_12855
