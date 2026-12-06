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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Compact In-Place LU Rank Factorization and Pseudoinverse Projector Identities

This module formalizes the compact in-place $LU$ rank factorization of arbitrary nonzero
rectangular matrices over $\mathbb{R}$ or $\mathbb{C}$ (`[RCLike 𝕜]`) together with the
associated Moore–Penrose pseudoinverse and orthogonal-projector identities in Lean with standard
axioms.

Given a row norm `rowNorm : AddGroupNorm (Fin n → 𝕜)` and an initial matrix
`A : Matrix (Fin m) (Fin n) 𝕜`, the sequential algorithm modifies a working copy of `A` in place
across the $n$ columns while maintaining a row permutation `rho : Equiv.Perm (Fin m)`, a pivot
column array `gamma : Fin n → ℕ`, a rank counter `rankCount : ℕ`, a candidate pivot index
`pivotRow : ℕ`, and an auxiliary column-rank array `colRankVec : Fin n → ℤ`. Each matrix position
is overwritten at most once during the $n$ outer steps. Extracting the lower-trapezoidal factor
`luLower rowNorm A` and the unit-pivot row-echelon factor `luUpper rowNorm A` from the final
in-place state yields the exact rank factorization
`(luFactor rowNorm A).rho.permMatrix 𝕜 * A = luLower rowNorm A * luUpper rowNorm A` with inner
dimension `(luFactor rowNorm A).rankCount = A.rank`. Combining this full-rank factorization with
MacDuffee's Moore–Penrose formula establishes the explicit expressions for $A^+$, $A^+A$, and
$AA^+$, together with right-unit invariance of $AA^+$.

## Main declarations

- `Papers.«arxiv-2511.12855».supRowNorm`, `Papers.«arxiv-2511.12855».euclideanRowNorm`:
  canonical $\ell_\infty$ and $\ell_2$ row norms packaged as `AddGroupNorm (Fin n → 𝕜)`.
- `Papers.«arxiv-2511.12855».permMatrix_mul_apply`, `Papers.«arxiv-2511.12855».IsLowerTrapezoidal`:
  row-permutation identities for Mathlib's `Equiv.Perm.permMatrix` and lower-trapezoidal matrices.
- `Papers.«arxiv-2511.12855».LUState`, `Papers.«arxiv-2511.12855».luInitState`,
  `Papers.«arxiv-2511.12855».luStep`, `Papers.«arxiv-2511.12855».luRunSteps`,
  `Papers.«arxiv-2511.12855».luFactor`:
  sequential state and transition functions of the compact in-place $LU$ factorization algorithm,
  together with the single-assignment theorem `luRunSteps_single_assignment`.
- `Papers.«arxiv-2511.12855».luRowEmb`, `Papers.«arxiv-2511.12855».luColOrderEmb`,
  `Papers.«arxiv-2511.12855».luLower`, `Papers.«arxiv-2511.12855».luUpper`,
  `Papers.«arxiv-2511.12855».luFactor_pivot_ne_zero`,
  `Papers.«arxiv-2511.12855».luLower_diag_ne_zero`:
  pivot row and column embeddings and extraction of $L$ and $U$ from the factored array.
- `Papers.«arxiv-2511.12855».luFirstPivotCol`, `Papers.«arxiv-2511.12855».lu_step_properties`,
  `Papers.«arxiv-2511.12855».lu_partial_mul_eq`:
  inductive step invariants and partial matrix-product identities for `PA` and `LU`.
- `Papers.«arxiv-2511.12855».permMatrix_mul_eq_luLower_mul_luUpper`,
  `Papers.«arxiv-2511.12855».luFactor_rankCount_eq_rank`,
  `Papers.«arxiv-2511.12855».exists_lu_rank_decomposition`:
  exact factorization, rank equality, and the main $PA = LU$ rank decomposition theorem.
- `Papers.«arxiv-2511.12855».posDef_conjTranspose_mul_self_of_rank_eq`,
  `Papers.«arxiv-2511.12855».posDef_mul_conjTranspose_self_of_rank_eq`,
  `Papers.«arxiv-2511.12855».pinv_eq_of_perm_lu`,
  `Papers.«arxiv-2511.12855».pinv_mul_self_eq_of_perm_lu`,
  `Papers.«arxiv-2511.12855».self_mul_pinv_eq_of_perm_lu`,
  `Papers.«arxiv-2511.12855».self_mul_pinv_eq_of_perm_lu_mul_isUnit`:
  Gram positive-definiteness, Moore–Penrose pseudoinverse, and projector identities, together with
  specializations to `luLower` and `luUpper`.

## Source correspondence

- Section 1 (`compact.tex`, lines 174–183), Theorem 1.1:
  `exists_lu_rank_decomposition`, `permMatrix_mul_eq_luLower_mul_luUpper`,
  `pinv_eq_of_perm_lu`, `luFactor_pinv_eq`.
- Section 1.2 (`compact.tex`, line 271) and Section 1.3 (`compact.tex`, lines 306–309,
  `(1.17)`): `pinv_mul_self_eq_of_perm_lu`, `self_mul_pinv_eq_of_perm_lu`,
  `self_mul_pinv_eq_of_perm_lu_mul_isUnit`, `luFactor_pinv_mul_self_eq`,
  `luFactor_self_mul_pinv_eq`.
- Appendix A (`compact.tex`, lines 442–534):
  - Single-assignment remark (line 447): `luRunSteps_single_assignment`.
  - Algorithm A.1 (`(A.1)`–`(A.7)`):
    `LUState`, `luInitState`, `luStep`, `luRunSteps`, `luFactor`.
  - Factor extraction (`(A.8)`–`(A.9)`): `luUpper`, `luLower`.
  - Lemma A.1 (`(A.10)`–`(A.13)`):
    `luFirstPivotCol`, `lu_step_properties`.
  - Lemma A.2 (`(A.14)`–`(A.15)`):
    `lu_partial_mul_eq`.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_12855

/-! ### Canonical Row Norms -/

/-- The canonical $\ell_\infty$ (supremum) norm on row vectors `Fin n → 𝕜` packaged as an
additive group norm. -/
@[nolint defsWithUnderscore]
noncomputable def supRowNorm (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] : AddGroupNorm (Fin n → 𝕜) where
  toFun v := ‖v‖
  map_zero' := norm_zero
  add_le' := norm_add_le
  neg' := norm_neg
  eq_zero_of_map_eq_zero' _ hv := norm_eq_zero.mp hv

/-- Definitional unfolding of `supRowNorm` on a row vector `v : Fin n → 𝕜`. -/
theorem supRowNorm_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (v : Fin n → 𝕜) :
    supRowNorm n 𝕜 v = ‖v‖ := by rfl

/-- Evaluation of `supRowNorm` at `v : Fin n → 𝕜` gives the supremum norm `‖v‖`. -/
@[simp, grind =]
theorem supRowNorm_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (v : Fin n → 𝕜) :
    supRowNorm n 𝕜 v = ‖v‖ := by rfl

/-- The canonical Euclidean ($\ell_2$) norm on row vectors `Fin n → 𝕜` packaged as an additive
group norm via `EuclideanSpace 𝕜 (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def euclideanRowNorm (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    AddGroupNorm (Fin n → 𝕜) where
  toFun v := ‖WithLp.toLp 2 v‖
  map_zero' := by simp
  add_le' u v := by simpa using norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  neg' v := by simp
  eq_zero_of_map_eq_zero' v hv := (WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp hv)

/-- Definitional unfolding of `euclideanRowNorm` on a row vector `v : Fin n → 𝕜`. -/
theorem euclideanRowNorm_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (v : Fin n → 𝕜) :
    euclideanRowNorm n 𝕜 v = ‖WithLp.toLp 2 v‖ := by rfl

/-- Evaluation of `euclideanRowNorm` at `v : Fin n → 𝕜` gives `‖WithLp.toLp 2 v‖`. -/
@[simp, grind =]
theorem euclideanRowNorm_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (v : Fin n → 𝕜) :
    euclideanRowNorm n 𝕜 v = ‖WithLp.toLp 2 v‖ := by rfl

/-- Any row norm `rowNorm : AddGroupNorm (Fin n → 𝕜)` takes nonnegative values. -/
theorem rowNorm_nonneg {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (v : Fin n → 𝕜) : 0 ≤ rowNorm v :=
  apply_nonneg rowNorm v

/-- A row norm vanishes on `v` if and only if `v = 0`. -/
theorem rowNorm_eq_zero_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (v : Fin n → 𝕜) : rowNorm v = 0 ↔ v = 0 :=
  map_eq_zero_iff_eq_zero rowNorm

/-- A row norm is strictly positive on `v` if and only if `v ≠ 0`. -/
theorem rowNorm_pos_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (v : Fin n → 𝕜) : 0 < rowNorm v ↔ v ≠ 0 :=
  ⟨fun h hv ↦ by simp [hv] at h, map_pos_of_ne_zero rowNorm⟩

/-! ### Permutation and Lower-Trapezoidal Matrices -/

/-- Left multiplication by Mathlib's canonical permutation matrix `ρ.permMatrix 𝕜` permutes the
rows of `A` via `ρ`: `(ρ.permMatrix 𝕜 * A) i j = A (ρ i) j`. -/
theorem permMatrix_mul_apply {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (ρ : Equiv.Perm (Fin m)) (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) (j : Fin n) :
    (ρ.permMatrix 𝕜 * A) i j = A (ρ i) j := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq]

/-- Unitary relation `(ρ.permMatrix 𝕜)ᴴ * ρ.permMatrix 𝕜 = 1`. -/
theorem conjTranspose_permMatrix_mul_self {m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (ρ : Equiv.Perm (Fin m)) :
    (ρ.permMatrix 𝕜)ᴴ * ρ.permMatrix 𝕜 = 1 := by
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

/-- Unitary relation `ρ.permMatrix 𝕜 * (ρ.permMatrix 𝕜)ᴴ = 1`. -/
theorem permMatrix_mul_conjTranspose_self {m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (ρ : Equiv.Perm (Fin m)) :
    ρ.permMatrix 𝕜 * (ρ.permMatrix 𝕜)ᴴ = 1 := by
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

/-- Every permutation matrix `ρ.permMatrix 𝕜` is invertible (`IsUnit`). -/
theorem isUnit_permMatrix {m : ℕ} {𝕜 : Type*} [RCLike 𝕜] (ρ : Equiv.Perm (Fin m)) :
    IsUnit (ρ.permMatrix 𝕜) :=
  ⟨⟨ρ.permMatrix 𝕜, (ρ.permMatrix 𝕜)ᴴ, permMatrix_mul_conjTranspose_self ρ,
    conjTranspose_permMatrix_mul_self ρ⟩, rfl⟩

/-- A rectangular matrix `L : Matrix (Fin m) (Fin r) 𝕜` is *lower trapezoidal* if all entries
strictly above the main diagonal vanish (`p < q → L p q = 0`). -/
@[nolint defsWithUnderscore]
def IsLowerTrapezoidal {m r : ℕ} {𝕜 : Type*} [RCLike 𝕜] (L : Matrix (Fin m) (Fin r) 𝕜) : Prop :=
  ∀ (p : Fin m) (q : Fin r), p.1 < q.1 → L p q = 0

/-- Definitional unfolding of `IsLowerTrapezoidal`. -/
theorem isLowerTrapezoidal_def {m r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (L : Matrix (Fin m) (Fin r) 𝕜) :
    IsLowerTrapezoidal L ↔ ∀ (p : Fin m) (q : Fin r), p.1 < q.1 → L p q = 0 := Iff.rfl

/-- Characterization of `IsLowerTrapezoidal L`. -/
@[simp, grind =]
theorem isLowerTrapezoidal_iff {m r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {L : Matrix (Fin m) (Fin r) 𝕜} :
    IsLowerTrapezoidal L ↔ ∀ (p : Fin m) (q : Fin r), p.1 < q.1 → L p q = 0 := Iff.rfl

/-! ### Compact In-Place LU Factorization Algorithm -/

/-- State record of the compact in-place $LU$ factorization algorithm on an $m \times n$ matrix
over `𝕜`. -/
@[ext]
structure LUState (m n : ℕ) (𝕜 : Type*) where
  /-- Working matrix storing entries of $L$ and $U$ in place over the original matrix. -/
  mat : Matrix (Fin m) (Fin n) 𝕜
  /-- Row permutation $\rho$ such that row $i$ of $PA$ is row $\rho_i$ of $A$. -/
  rho : Equiv.Perm (Fin m)
  /-- Pivot column index array $\gamma$, storing $\gamma_k < n$ for $0 \le k < r$. -/
  gamma : Fin n → ℕ
  /-- Current rank counter $r$. -/
  rankCount : ℕ
  /-- Candidate pivot row index $p$. -/
  pivotRow : ℕ
  /-- Auxiliary integer array $R$ recording $r - 1$ at the end of each column iteration $\ell$. -/
  colRankVec : Fin n → ℤ

attribute [nolint defsWithUnderscore] LUState.mat LUState.rho LUState.gamma LUState.rankCount
  LUState.pivotRow LUState.colRankVec

/-- Initial state of the compact $LU$ factorization algorithm on `A : Matrix (Fin m) (Fin n) 𝕜`. -/
@[nolint defsWithUnderscore]
def luInitState {m n : ℕ} {𝕜 : Type*} (A : Matrix (Fin m) (Fin n) 𝕜) :
    LUState m n 𝕜 where
  mat := A
  rho := Equiv.refl (Fin m)
  gamma := 0
  rankCount := 0
  pivotRow := 0
  colRankVec := 0

/-- Definitional unfolding of `luInitState`. -/
theorem luInitState_def {m n : ℕ} {𝕜 : Type*} (A : Matrix (Fin m) (Fin n) 𝕜) :
    luInitState A = ⟨A, Equiv.refl (Fin m), 0, 0, 0, 0⟩ := by rfl

@[simp] theorem luInitState_mat {m n : ℕ} {𝕜 : Type*}
    (A : Matrix (Fin m) (Fin n) 𝕜) : (luInitState A).mat = A := by rfl
@[simp] theorem luInitState_rho {m n : ℕ} {𝕜 : Type*}
    (A : Matrix (Fin m) (Fin n) 𝕜) : (luInitState A).rho = Equiv.refl (Fin m) := by rfl
@[simp] theorem luInitState_gamma {m n : ℕ} {𝕜 : Type*}
    (A : Matrix (Fin m) (Fin n) 𝕜) : (luInitState A).gamma = 0 := by rfl
@[simp] theorem luInitState_rankCount {m n : ℕ} {𝕜 : Type*}
    (A : Matrix (Fin m) (Fin n) 𝕜) : (luInitState A).rankCount = 0 := by rfl
@[simp] theorem luInitState_pivotRow {m n : ℕ} {𝕜 : Type*}
    (A : Matrix (Fin m) (Fin n) 𝕜) : (luInitState A).pivotRow = 0 := by rfl
@[simp] theorem luInitState_colRankVec {m n : ℕ} {𝕜 : Type*}
    (A : Matrix (Fin m) (Fin n) 𝕜) : (luInitState A).colRankVec = 0 := by rfl

/-- Totalized lookup of `(M s (γ k)) * (M (ρ k) j)` for `0 ≤ k < r`, returning `0` outside
in-bounds indices. -/
private def luAccumTerm {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin m) (Fin n) 𝕜) (ρ : Equiv.Perm (Fin m)) (γ : Fin n → ℕ)
    (s : Fin m) (j : Fin n) (k : ℕ) : 𝕜 :=
  if hk_m : k < m then
    if hk_n : k < n then
      if hγ : γ ⟨k, hk_n⟩ < n then M s ⟨γ ⟨k, hk_n⟩, hγ⟩ * M (ρ ⟨k, hk_m⟩) j else 0
    else 0
  else 0

/-- Partial inner-loop scan over `0 ≤ i < bound` (with `bound ≤ m`) for column `ℓ`. -/
private noncomputable def luInnerLoop {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (st : LUState m n 𝕜) (ℓ : Fin n) :
    (bound : ℕ) → bound ≤ m → Matrix (Fin m) (Fin n) 𝕜 × ℝ × ℕ
  | 0, _ => (st.mat, 0, st.pivotRow)
  | b + 1, hb =>
      let prev := luInnerLoop rowNorm A₀ st ℓ b (Nat.le_of_succ_le hb)
      let i : Fin m := ⟨b, hb⟩
      if st.rankCount ≤ b ∧ 0 < rowNorm (A₀ (st.rho i)) then
        let newVal : 𝕜 := prev.1 (st.rho i) ℓ -
          ∑ k ∈ Finset.range st.rankCount, luAccumTerm prev.1 st.rho st.gamma (st.rho i) ℓ k
        let M' : Matrix (Fin m) (Fin n) 𝕜 :=
          Matrix.of fun s j ↦ if s = st.rho i ∧ j = ℓ then newVal else prev.1 s j
        let ratio : ℝ := ‖newVal‖ / rowNorm (A₀ (st.rho i))
        if prev.2.1 < ratio then (M', ratio, b) else (M', prev.2.1, prev.2.2)
      else
        prev

private lemma luInnerLoop_mat_apply {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (st : LUState m n 𝕜) (ℓ : Fin n) (b : ℕ) (hb : b ≤ m) :
    ∀ (s : Fin m) (j : Fin n),
      (luInnerLoop rowNorm A₀ st ℓ b hb).1 s j =
        if (st.rho.symm s).1 < b ∧ st.rankCount ≤ (st.rho.symm s).1 ∧
            0 < rowNorm (A₀ s) ∧ j = ℓ then
          st.mat s ℓ - ∑ k ∈ Finset.range st.rankCount, luAccumTerm st.mat st.rho st.gamma s ℓ k
        else st.mat s j := by
  induction b with
  | zero => intro s j; simp [luInnerLoop]
  | succ b ih =>
      intro s j
      have hb' : b ≤ m := Nat.le_of_succ_le hb
      let prev := luInnerLoop rowNorm A₀ st ℓ b hb'
      let i : Fin m := ⟨b, hb⟩
      have hi_unch : ∀ j', prev.1 (st.rho i) j' = st.mat (st.rho i) j' := fun j' ↦ by
        rw [ih hb' (st.rho i) j']; simp [i]
      have hterm_eq : ∀ k ∈ Finset.range st.rankCount,
          luAccumTerm prev.1 st.rho st.gamma (st.rho i) ℓ k =
            luAccumTerm st.mat st.rho st.gamma (st.rho i) ℓ k := by
        intro k hk
        dsimp only [luAccumTerm]
        split_ifs with hkm hkn hγ
        · rw [hi_unch]; congr 1
          rw [ih hb' (st.rho ⟨k, hkm⟩) ℓ]; simp [not_le.mpr (Finset.mem_range.mp hk)]
        · rfl
        · rfl
        · rfl
      dsimp only [luInnerLoop]
      by_cases hcond : st.rankCount ≤ b ∧ 0 < rowNorm (A₀ (st.rho i))
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
        have hM' : ∀ (M' : Matrix (Fin m) (Fin n) 𝕜) (C' : ℝ) (c : Prop) [Decidable c],
            (if c then (M', C', b) else (M', prev.2.1, prev.2.2)).1 = M' := by
          intros; split_ifs <;> rfl
        rw [hM', Matrix.of_apply]
        by_cases hs : s = st.rho i
        · subst hs
          by_cases hj : j = ℓ
          · subst hj
            have hrhs : (st.rho.symm (st.rho i)).1 < b + 1 ∧
                st.rankCount ≤ (st.rho.symm (st.rho i)).1 ∧
                0 < rowNorm (A₀ (st.rho i)) ∧ j = j := by
              simp [i, Nat.lt_succ_self b, hcond.1, hcond.2]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h, hi_unch,
              ite_eq_left_iff.mpr fun h ↦ absurd hrhs h]
            congr 1; exact Finset.sum_congr rfl hterm_eq
          · have hnot1 : ¬ (st.rho i = st.rho i ∧ j = ℓ) := fun h ↦ hj h.2
            have hnot2 : ¬ ((st.rho.symm (st.rho i)).1 < b + 1 ∧
                st.rankCount ≤ (st.rho.symm (st.rho i)).1 ∧
                0 < rowNorm (A₀ (st.rho i)) ∧ j = ℓ) := fun h ↦ hj h.2.2.2
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1, hi_unch,
              ite_eq_right_iff.mpr fun h ↦ absurd h hnot2]
        · have hne : (st.rho.symm s).1 ≠ b := fun heq ↦
            hs (by simpa using congrArg st.rho (Fin.ext heq : st.rho.symm s = i))
          have hlt_iff : (st.rho.symm s).1 < b + 1 ↔ (st.rho.symm s).1 < b :=
            ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne, Nat.lt_succ_of_lt⟩
          have hnot1 : ¬ (s = st.rho i ∧ j = ℓ) := fun h ↦ hs h.1
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1, ih hb' s j]; simp only [hlt_iff]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, ih hb' s j]
        by_cases hs : (st.rho.symm s).1 = b
        · have hs_eq : s = st.rho i := by
            simpa using congrArg st.rho (Fin.ext hs : st.rho.symm s = i)
          subst hs_eq
          have h1 : ¬ ((st.rho.symm (st.rho i)).1 < b ∧ st.rankCount ≤ (st.rho.symm (st.rho i)).1
              ∧ 0 < rowNorm (A₀ (st.rho i)) ∧ j = ℓ) := by simp [i]
          have h2 : ¬ ((st.rho.symm (st.rho i)).1 < b + 1 ∧
              st.rankCount ≤ (st.rho.symm (st.rho i)).1 ∧ 0 < rowNorm (A₀ (st.rho i)) ∧ j = ℓ) := by
            rintro ⟨_, hr, hn, _⟩; simp only [Equiv.symm_apply_apply, i] at hr; exact hcond ⟨hr, hn⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        · have hlt_iff : (st.rho.symm s).1 < b + 1 ↔ (st.rho.symm s).1 < b :=
            ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hs, Nat.lt_succ_of_lt⟩
          simp only [hlt_iff]

private lemma luInnerLoop_nonneg_and_bound {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (st : LUState m n 𝕜) (ℓ : Fin n) (b : ℕ) (hb : b ≤ m) :
    0 ≤ (luInnerLoop rowNorm A₀ st ℓ b hb).2.1 ∧
      ∀ (i : Fin m), i.1 < b → st.rankCount ≤ i.1 → 0 < rowNorm (A₀ (st.rho i)) →
        ‖(luInnerLoop rowNorm A₀ st ℓ b hb).1 (st.rho i) ℓ‖ / rowNorm (A₀ (st.rho i)) ≤
          (luInnerLoop rowNorm A₀ st ℓ b hb).2.1 := by
  induction b with
  | zero => simp [luInnerLoop]
  | succ b ih =>
      obtain ⟨hC0, hCb⟩ := ih (Nat.le_of_succ_le hb)
      dsimp only [luInnerLoop]
      split_ifs with hcond hlt
      · refine ⟨le_trans hC0 (le_of_lt hlt), fun i hi hri hnorm ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt_b | heq_b
        · have hne : st.rho i ≠ st.rho ⟨b, hb⟩ :=
            fun h ↦ (ne_of_lt hlt_b) (Fin.val_eq_of_eq (st.rho.injective h))
          simp only [Matrix.of_apply, hne, false_and, ite_false]
          exact le_trans (hCb i hlt_b hri hnorm) (le_of_lt hlt)
        · obtain rfl : i = ⟨b, hb⟩ := Fin.ext heq_b; simp
      · refine ⟨hC0, fun i hi hri hnorm ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt_b | heq_b
        · have hne : st.rho i ≠ st.rho ⟨b, hb⟩ :=
            fun h ↦ (ne_of_lt hlt_b) (Fin.val_eq_of_eq (st.rho.injective h))
          simp only [Matrix.of_apply, hne, false_and, ite_false]
          exact hCb i hlt_b hri hnorm
        · obtain rfl : i = ⟨b, hb⟩ := Fin.ext heq_b
          simp only [Matrix.of_apply, and_self, ite_true]; exact not_lt.mp hlt
      · refine ⟨hC0, fun i hi hri hnorm ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt_b | heq_b
        · exact hCb i hlt_b hri hnorm
        · obtain rfl : i = ⟨b, hb⟩ := Fin.ext heq_b
          exact absurd ⟨hri, hnorm⟩ hcond

private lemma luInnerLoop_pos_spec {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (st : LUState m n 𝕜) (ℓ : Fin n) (b : ℕ) (hb : b ≤ m)
    (hC : 0 < (luInnerLoop rowNorm A₀ st ℓ b hb).2.1) :
    let res := luInnerLoop rowNorm A₀ st ℓ b hb
    ∃ hp : res.2.2 < b, st.rankCount ≤ res.2.2 ∧
      0 < rowNorm (A₀ (st.rho ⟨res.2.2, lt_of_lt_of_le hp hb⟩)) ∧
      res.2.1 = ‖res.1 (st.rho ⟨res.2.2, lt_of_lt_of_le hp hb⟩) ℓ‖ /
        rowNorm (A₀ (st.rho ⟨res.2.2, lt_of_lt_of_le hp hb⟩)) := by
  induction b with
  | zero => simp [luInnerLoop] at hC
  | succ b ih =>
      have hb' : b ≤ m := Nat.le_of_succ_le hb
      dsimp only [luInnerLoop] at hC ⊢
      split_ifs at hC ⊢ with hcond hlt
      · exact ⟨Nat.lt_succ_self b, hcond.1, hcond.2, by simp⟩
      · obtain ⟨hp, hrp, hnorm, heq⟩ := ih hb' hC
        have hne : st.rho ⟨_, lt_of_lt_of_le hp hb'⟩ ≠ st.rho ⟨b, hb⟩ :=
          fun h ↦ (ne_of_lt hp) (Fin.val_eq_of_eq (st.rho.injective h))
        exact ⟨Nat.lt_succ_of_lt hp, hrp, hnorm, by
          simp only [Matrix.of_apply, hne, false_and, ite_false]; exact heq⟩
      · obtain ⟨hp, hrp, hnorm, heq⟩ := ih hb' hC
        exact ⟨Nat.lt_succ_of_lt hp, hrp, hnorm, heq⟩

/-- Sequential pivot-row normalization loop over `0 ≤ j < bound` (executing when `ℓ < j`). -/
private noncomputable def luPivotRowLoop {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin m) (Fin n) 𝕜) (ρ : Equiv.Perm (Fin m)) (γ : Fin n → ℕ)
    (r : Fin m) (ℓ : Fin n) : (bound : ℕ) → bound ≤ n → Matrix (Fin m) (Fin n) 𝕜
  | 0, _ => M
  | b + 1, hb =>
      let prev := luPivotRowLoop M ρ γ r ℓ b (Nat.le_of_succ_le hb)
      if ℓ.1 < b then
        let newVal : 𝕜 := (prev (ρ r) ⟨b, hb⟩ -
          ∑ k ∈ Finset.range r.1, luAccumTerm prev ρ γ (ρ r) ⟨b, hb⟩ k) / prev (ρ r) ℓ
        Matrix.of fun s q ↦ if s = ρ r ∧ q = ⟨b, hb⟩ then newVal else prev s q
      else prev

private lemma luPivotRowLoop_unchanged {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin m) (Fin n) 𝕜) (ρ : Equiv.Perm (Fin m)) (γ : Fin n → ℕ)
    (r : Fin m) (ℓ : Fin n) (b : ℕ) (hb : b ≤ n) (s : Fin m) (q : Fin n)
    (h : s ≠ ρ r ∨ q.1 ≤ ℓ.1 ∨ b ≤ q.1) :
    luPivotRowLoop M ρ γ r ℓ b hb s q = M s q := by
  induction b with
  | zero => rfl
  | succ b ih =>
      have hb' : b ≤ n := Nat.le_of_succ_le hb
      have h' : s ≠ ρ r ∨ q.1 ≤ ℓ.1 ∨ b ≤ q.1 :=
        h.elim Or.inl (fun h2 ↦ Or.inr (h2.elim Or.inl (fun h3 ↦ Or.inr (Nat.le_of_succ_le h3))))
      dsimp only [luPivotRowLoop]
      split_ifs with hlt
      · simp only [Matrix.of_apply]
        have hnot : ¬ (s = ρ r ∧ q = ⟨b, hb⟩) := by
          rintro ⟨rfl, rfl⟩
          rcases h with h1 | h2 | h3
          · exact h1 rfl
          · exact absurd hlt (not_lt.mpr h2)
          · exact absurd (Nat.lt_succ_self b) (not_lt.mpr h3)
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot]
        exact ih hb' h'
      · exact ih hb' h'

private lemma luPivotRowLoop_apply {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin m) (Fin n) 𝕜) (ρ : Equiv.Perm (Fin m)) (γ : Fin n → ℕ)
    (r : Fin m) (ℓ : Fin n) (hγ : ∀ k < r.1, ∀ hk : k < n, γ ⟨k, hk⟩ ≤ ℓ.1)
    (b : ℕ) (hb : b ≤ n) (s : Fin m) (q : Fin n) :
    luPivotRowLoop M ρ γ r ℓ b hb s q =
      if s = ρ r ∧ ℓ.1 < q.1 ∧ q.1 < b then
        (M (ρ r) q - ∑ k ∈ Finset.range r.1, luAccumTerm M ρ γ (ρ r) q k) / M (ρ r) ℓ
      else M s q := by
  induction b with
  | zero => simp [luPivotRowLoop]
  | succ b ih =>
      have hb' : b ≤ n := Nat.le_of_succ_le hb
      dsimp only [luPivotRowLoop]
      by_cases hlt : ℓ.1 < b
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        simp only [Matrix.of_apply]
        by_cases hsq : s = ρ r ∧ q = ⟨b, hb⟩
        · rcases hsq with ⟨rfl, rfl⟩
          simp only [and_self, ite_true, hlt, Nat.lt_succ_self]
          rw [luPivotRowLoop_unchanged M ρ γ r ℓ b hb' _ _ (Or.inr (Or.inr le_rfl)),
            luPivotRowLoop_unchanged M ρ γ r ℓ b hb' _ _ (Or.inr (Or.inl le_rfl))]
          congr 2
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkr : k < r.1 := Finset.mem_range.mp hk
          dsimp only [luAccumTerm]
          split_ifs with hkm hkn hγn
          · rw [luPivotRowLoop_unchanged M ρ γ r ℓ b hb' _ _ (Or.inr (Or.inl (hγ k hkr hkn))),
              luPivotRowLoop_unchanged M ρ γ r ℓ b hb' _ _
                (Or.inl fun heq ↦ (ne_of_lt hkr) (Fin.val_eq_of_eq (ρ.injective heq)))]
          · rfl
          · rfl
          · rfl
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hsq, ih hb']
          have hiff : (s = ρ r ∧ ℓ.1 < q.1 ∧ q.1 < b) ↔
              (s = ρ r ∧ ℓ.1 < q.1 ∧ q.1 < b + 1) :=
            ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, Nat.lt_succ_of_lt h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by
              rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h | he
              · exact h
              · exact absurd ⟨h1, Fin.ext he⟩ hsq⟩⟩
          simp only [hiff]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, ih hb']
        have hiff : (s = ρ r ∧ ℓ.1 < q.1 ∧ q.1 < b) ↔
            (s = ρ r ∧ ℓ.1 < q.1 ∧ q.1 < b + 1) :=
          ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, Nat.lt_succ_of_lt h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by
            rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h | he
            · exact h
            · omega⟩⟩
        simp only [hiff]

/-- Single outer iteration `ℓ : Fin n` of the compact in-place $LU$ factorization algorithm for
row norm `rowNorm` and initial matrix `A₀`. -/
@[nolint defsWithUnderscore]
noncomputable def luStep {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (st : LUState m n 𝕜) (ℓ : Fin n) : LUState m n 𝕜 :=
  let inner := luInnerLoop rowNorm A₀ st ℓ m le_rfl
  if hC : 0 < inner.2.1 then
    let spec := luInnerLoop_pos_spec rowNorm A₀ st ℓ m le_rfl hC
    let rFin : Fin m := ⟨st.rankCount, lt_of_le_of_lt spec.2.1 spec.1⟩
    let ρ' : Equiv.Perm (Fin m) := (Equiv.swap ⟨inner.2.2, spec.1⟩ rFin).trans st.rho
    let γ' : Fin n → ℕ := fun q ↦ if q.1 = st.rankCount then ℓ.1 else st.gamma q
    let M₂ := luPivotRowLoop inner.1 ρ' γ' rFin ℓ n le_rfl
    let r' := st.rankCount + 1
    { mat := M₂, rho := ρ', gamma := γ', rankCount := r', pivotRow := inner.2.2,
      colRankVec := Function.update st.colRankVec ℓ ((r' : ℤ) - 1) }
  else
    { mat := inner.1, rho := st.rho, gamma := st.gamma, rankCount := st.rankCount,
      pivotRow := inner.2.2,
      colRankVec := Function.update st.colRankVec ℓ ((st.rankCount : ℤ) - 1) }

/-- Runs the first `steps` outer iterations (`0 ≤ ℓ < min steps n`) of the compact in-place $LU$
factorization algorithm starting from `luInitState A`. -/
@[nolint defsWithUnderscore]
noncomputable def luRunSteps {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) : ℕ → LUState m n 𝕜
  | 0 => luInitState A
  | s + 1 =>
      if hs : s < n then luStep rowNorm A (luRunSteps rowNorm A s) ⟨s, hs⟩
      else luRunSteps rowNorm A s

/-- Full execution of the compact in-place $LU$ factorization algorithm across all `n` columns of
`A : Matrix (Fin m) (Fin n) 𝕜`. -/
@[nolint defsWithUnderscore]
noncomputable def luFactor {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) : LUState m n 𝕜 :=
  luRunSteps rowNorm A n

/-- Definitional unfolding of `luFactor` as `luRunSteps rowNorm A n`. -/
theorem luFactor_def {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    luFactor rowNorm A = luRunSteps rowNorm A n := by rfl

@[simp] theorem luRunSteps_zero {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    luRunSteps rowNorm A 0 = luInitState A := by rfl

theorem luRunSteps_succ_of_lt {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) {s : ℕ} (hs : s < n) :
    luRunSteps rowNorm A (s + 1) = luStep rowNorm A (luRunSteps rowNorm A s) ⟨s, hs⟩ := by
  simp [luRunSteps, hs]

/-! ### Step Invariants, Factor Extraction, and Single Assignment -/

/-- Predicate recording whether outer iteration `ℓ : Fin n` selects a nonzero pivot (`C > 0`). -/
@[nolint defsWithUnderscore]
def luStepHasPivot {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) (ℓ : Fin n) : Prop :=
  0 < (luInnerLoop rowNorm A (luRunSteps rowNorm A ℓ.1) ℓ m le_rfl).2.1

private lemma luRunSteps_invariants {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∀ s ≤ n,
      let st := luRunSteps rowNorm A s
      st.rankCount ≤ m ∧ st.rankCount ≤ s ∧
      (∀ k < st.rankCount, ∀ hk : k < n, st.gamma ⟨k, hk⟩ < s) ∧
      (∀ k₁ k₂, k₁ < k₂ → k₂ < st.rankCount → ∀ hk₁ : k₁ < n, ∀ hk₂ : k₂ < n,
        st.gamma ⟨k₁, hk₁⟩ < st.gamma ⟨k₂, hk₂⟩) := by
  intro s hs
  induction s with
  | zero => simp [luRunSteps]
  | succ s ih =>
      have hs_lt : s < n := Nat.lt_of_succ_le hs
      obtain ⟨hrm, hrs, hγb, hγm⟩ := ih (Nat.le_of_succ_le hs)
      rw [luRunSteps_succ_of_lt rowNorm A hs_lt]
      dsimp only [luStep]
      split_ifs with hC
      · obtain ⟨hp, hrp, _, _⟩ :=
          luInnerLoop_pos_spec rowNorm A (luRunSteps rowNorm A s) ⟨s, hs_lt⟩ m le_rfl hC
        refine ⟨Nat.succ_le_of_lt (lt_of_le_of_lt hrp hp), Nat.succ_le_succ hrs, ?_, ?_⟩
        · intro k hk hkn; dsimp only
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hlt)]
            exact Nat.lt_succ_of_lt (hγb k hlt hkn)
          · simp
        · intro k₁ k₂ hk₁₂ hk₂ hk₁n hk₂n; dsimp only
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk₂ with hk₂_lt | rfl
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt (lt_trans hk₁₂ hk₂_lt)),
              ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hk₂_lt)]
            exact hγm k₁ k₂ hk₁₂ hk₂_lt hk₁n hk₂n
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hk₁₂),
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            exact hγb k₁ hk₁₂ hk₁n
      · exact ⟨hrm, Nat.le_succ_of_le hrs,
          fun k hk hkn ↦ Nat.lt_succ_of_lt (hγb k hk hkn), hγm⟩

/-- The final rank count `(luFactor rowNorm A).rankCount` is at most the row count `m`. -/
theorem luFactor_rankCount_le_rows {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    (luFactor rowNorm A).rankCount ≤ m :=
  (luRunSteps_invariants rowNorm A n le_rfl).1

/-- The final rank count `(luFactor rowNorm A).rankCount` is at most the column count `n`. -/
theorem luFactor_rankCount_le_cols {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    (luFactor rowNorm A).rankCount ≤ n :=
  (luRunSteps_invariants rowNorm A n le_rfl).2.1

private lemma luFactor_gamma_lt {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    (i : Fin (luFactor rowNorm A).rankCount) :
    (luFactor rowNorm A).gamma (Fin.castLE (luFactor_rankCount_le_cols rowNorm A) i) < n :=
  (luRunSteps_invariants rowNorm A n le_rfl).2.2.1 i.1 i.2
    (lt_of_lt_of_le i.2 (luFactor_rankCount_le_cols rowNorm A))

private lemma luFactor_gamma_strictMono {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    {i₁ i₂ : Fin (luFactor rowNorm A).rankCount} (hlt : i₁ < i₂) :
    (luFactor rowNorm A).gamma (Fin.castLE (luFactor_rankCount_le_cols rowNorm A) i₁) <
      (luFactor rowNorm A).gamma (Fin.castLE (luFactor_rankCount_le_cols rowNorm A) i₂) :=
  (luRunSteps_invariants rowNorm A n le_rfl).2.2.2 i₁.1 i₂.1 hlt i₂.2
    (lt_of_lt_of_le i₁.2 (luFactor_rankCount_le_cols rowNorm A))
    (lt_of_lt_of_le i₂.2 (luFactor_rankCount_le_cols rowNorm A))

private lemma luRunSteps_prefix_freeze {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    {s t : ℕ} (hst : s ≤ t) (ht : t ≤ n) :
    let sts := luRunSteps rowNorm A s
    let stt := luRunSteps rowNorm A t
    sts.rankCount ≤ stt.rankCount ∧
    (∀ k : Fin m, k.1 < sts.rankCount → stt.rho k = sts.rho k) ∧
    (∀ k : Fin n, k.1 < sts.rankCount → stt.gamma k = sts.gamma k) ∧
    (∀ k : Fin m, k.1 < sts.rankCount → ∀ j : Fin n,
      stt.mat (sts.rho k) j = sts.mat (sts.rho k) j) ∧
    (∀ row : Fin m, ∀ q : Fin n, q.1 < s → stt.mat row q = sts.mat row q) ∧
    (∀ q : Fin n, q.1 < s → stt.colRankVec q = sts.colRankVec q) := by
  induction t with
  | zero => cases Nat.eq_zero_of_le_zero hst; simp
  | succ t ih =>
      rcases Nat.of_le_succ hst with hle | rfl
      · have ht_lt : t < n := Nat.lt_of_succ_le ht
        obtain ⟨hr_le, hρ_eq, hγ_eq, hmat_row, hmat_col, hR_eq⟩ := ih hle (Nat.le_of_succ_le ht)
        let sts := luRunSteps rowNorm A s
        let stt := luRunSteps rowNorm A t
        rw [luRunSteps_succ_of_lt rowNorm A ht_lt]
        have hM₁_row : ∀ k : Fin m, k.1 < sts.rankCount → ∀ j : Fin n,
            (luInnerLoop rowNorm A stt ⟨t, ht_lt⟩ m le_rfl).1 (sts.rho k) j =
              stt.mat (sts.rho k) j := fun k hk j ↦ by
          rw [luInnerLoop_mat_apply, stt.rho.symm_apply_eq.mpr (hρ_eq k hk).symm]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 (not_le.mpr (lt_of_lt_of_le hk hr_le))
        have hM₁_col : ∀ row : Fin m, ∀ q : Fin n, q.1 < s →
            (luInnerLoop rowNorm A stt ⟨t, ht_lt⟩ m le_rfl).1 row q = stt.mat row q :=
          fun row q hq ↦ by
            rw [luInnerLoop_mat_apply]
            have hne : q ≠ ⟨t, ht_lt⟩ := Fin.ne_of_val_ne (ne_of_lt (lt_of_lt_of_le hq hle))
            exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2 hne
        dsimp only [luStep]
        split_ifs with hC
        · obtain ⟨hp, hrp, _, _⟩ :=
            luInnerLoop_pos_spec rowNorm A stt ⟨t, ht_lt⟩ m le_rfl hC
          let pFin : Fin m := ⟨_, hp⟩
          let rFin : Fin m := ⟨stt.rankCount, lt_of_le_of_lt hrp hp⟩
          have hswap_fix : ∀ k : Fin m, k.1 < sts.rankCount → Equiv.swap pFin rFin k = k :=
            fun k hk ↦ Equiv.swap_apply_of_ne_of_ne
              (Fin.ne_of_val_ne (ne_of_lt (lt_of_lt_of_le (lt_of_lt_of_le hk hr_le) hrp)))
              (Fin.ne_of_val_ne (ne_of_lt (lt_of_lt_of_le hk hr_le)))
          refine ⟨Nat.le_succ_of_le hr_le,
            fun k hk ↦ by dsimp only; rw [Equiv.trans_apply, hswap_fix k hk, hρ_eq k hk],
            fun k hk ↦ by
              dsimp only
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt (lt_of_lt_of_le hk hr_le))]
              exact hγ_eq k hk,
            fun k hk j ↦ by
              dsimp only
              have hne_row : sts.rho k ≠ ((Equiv.swap pFin rFin).trans stt.rho) rFin := by
                intro heq
                have h1 : ((Equiv.swap pFin rFin).trans stt.rho) k = sts.rho k := by
                  rw [Equiv.trans_apply, hswap_fix k hk, hρ_eq k hk]
                exact (ne_of_lt (lt_of_lt_of_le hk hr_le)) (congrArg Fin.val
                  (((Equiv.swap pFin rFin).trans stt.rho).injective (h1.trans heq)))
              rw [luPivotRowLoop_unchanged _ _ _ _ _ _ _ _ _ (Or.inl hne_row),
                hM₁_row k hk j, hmat_row k hk j],
            fun row q hq ↦ by
              dsimp only
              rw [luPivotRowLoop_unchanged _ _ _ _ _ _ _ _ _
                (Or.inr (Or.inl (le_of_lt (lt_of_lt_of_le hq hle)))),
                hM₁_col row q hq, hmat_col row q hq],
            fun q hq ↦ by
              dsimp only
              rw [Function.update_of_ne (Fin.ne_of_val_ne (ne_of_lt (lt_of_lt_of_le hq hle))),
                hR_eq q hq]⟩
        · refine ⟨hr_le, hρ_eq, hγ_eq,
            fun k hk j ↦ by dsimp only; rw [hM₁_row k hk j, hmat_row k hk j],
            fun row q hq ↦ by dsimp only; rw [hM₁_col row q hq, hmat_col row q hq],
            fun q hq ↦ by
              dsimp only
              rw [Function.update_of_ne (Fin.ne_of_val_ne (ne_of_lt (lt_of_lt_of_le hq hle))),
                hR_eq q hq]⟩
      · simp

/-- Embedding of the active pivot row indices `Fin (luFactor rowNorm A).rankCount` into `Fin m`
via `(luFactor rowNorm A).rho`. -/
@[nolint defsWithUnderscore]
noncomputable def luRowEmb {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    Fin (luFactor rowNorm A).rankCount ↪ Fin m :=
  (Fin.castLEEmb (luFactor_rankCount_le_rows rowNorm A)).trans
    (luFactor rowNorm A).rho.toEmbedding

/-- Evaluation of `luRowEmb` on `i : Fin (luFactor rowNorm A).rankCount`. -/
@[simp, grind =]
theorem luRowEmb_apply {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    (i : Fin (luFactor rowNorm A).rankCount) :
    luRowEmb rowNorm A i =
      (luFactor rowNorm A).rho (Fin.castLE (luFactor_rankCount_le_rows rowNorm A) i) := by rfl

/-- Strictly increasing order embedding `Fin (luFactor rowNorm A).rankCount ↪o Fin n` sending
`i` to the `i`-th pivot column `γ_i`. -/
@[nolint defsWithUnderscore]
noncomputable def luColOrderEmb {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    Fin (luFactor rowNorm A).rankCount ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨(luFactor rowNorm A).gamma (Fin.castLE (luFactor_rankCount_le_cols rowNorm A) i),
      luFactor_gamma_lt rowNorm A i⟩)
    (fun _ _ hlt ↦ luFactor_gamma_strictMono rowNorm A hlt)

/-- Underlying natural-number value of `luColOrderEmb rowNorm A i` in
`(luFactor rowNorm A).gamma`. -/
@[simp, grind =]
theorem val_luColOrderEmb {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    (i : Fin (luFactor rowNorm A).rankCount) :
    (luColOrderEmb rowNorm A i).1 =
      (luFactor rowNorm A).gamma (Fin.castLE (luFactor_rankCount_le_cols rowNorm A) i) := by rfl

/-- Lower-trapezoidal factor $L$ of shape `m × r` extracted from `luFactor rowNorm A`. -/
@[nolint defsWithUnderscore]
noncomputable def luLower {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    Matrix (Fin m) (Fin (luFactor rowNorm A).rankCount) 𝕜 :=
  Matrix.of fun p q ↦
    if q.1 ≤ p.1 then
      (luFactor rowNorm A).mat ((luFactor rowNorm A).rho p) (luColOrderEmb rowNorm A q)
    else 0

/-- Definitional unfolding of `luLower`. -/
theorem luLower_def {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    luLower rowNorm A = Matrix.of fun p q ↦
      if q.1 ≤ p.1 then
        (luFactor rowNorm A).mat ((luFactor rowNorm A).rho p) (luColOrderEmb rowNorm A q)
      else 0 := by rfl

/-- Entrywise evaluation of `luLower rowNorm A`. -/
@[simp, grind =]
theorem luLower_apply {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    (p : Fin m) (q : Fin (luFactor rowNorm A).rankCount) :
    luLower rowNorm A p q =
      if q.1 ≤ p.1 then
        (luFactor rowNorm A).mat ((luFactor rowNorm A).rho p) (luColOrderEmb rowNorm A q)
      else 0 := by rfl

/-- Upper row-echelon factor $U$ of shape `r × n` extracted from `luFactor rowNorm A`. -/
@[nolint defsWithUnderscore]
noncomputable def luUpper {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    Matrix (Fin (luFactor rowNorm A).rankCount) (Fin n) 𝕜 :=
  Matrix.of fun p q ↦
    if q = luColOrderEmb rowNorm A p then 1
    else if luColOrderEmb rowNorm A p < q then
      (luFactor rowNorm A).mat (luRowEmb rowNorm A p) q
    else 0

/-- Definitional unfolding of `luUpper`. -/
theorem luUpper_def {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    luUpper rowNorm A = Matrix.of fun p q ↦
      if q = luColOrderEmb rowNorm A p then 1
      else if luColOrderEmb rowNorm A p < q then
        (luFactor rowNorm A).mat (luRowEmb rowNorm A p) q
      else 0 := by rfl

/-- Entrywise evaluation of `luUpper rowNorm A`. -/
@[simp, grind =]
theorem luUpper_apply {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    (p : Fin (luFactor rowNorm A).rankCount) (q : Fin n) :
    luUpper rowNorm A p q =
      if q = luColOrderEmb rowNorm A p then 1
      else if luColOrderEmb rowNorm A p < q then
        (luFactor rowNorm A).mat (luRowEmb rowNorm A p) q
      else 0 := by rfl

/-- Every active pivot `(luFactor rowNorm A).mat (luRowEmb rowNorm A i) (luColOrderEmb rowNorm A i)`
is nonzero. -/
theorem luFactor_pivot_ne_zero {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    (i : Fin (luFactor rowNorm A).rankCount) :
    (luFactor rowNorm A).mat (luRowEmb rowNorm A i) (luColOrderEmb rowNorm A i) ≠ 0 := by
  suffices ∀ s ≤ n, ∀ k : Fin m, k.1 < (luRunSteps rowNorm A s).rankCount →
      ∀ hkn : k.1 < n, ∀ j : Fin n, j.1 = (luRunSteps rowNorm A s).gamma ⟨k.1, hkn⟩ →
      (luRunSteps rowNorm A s).mat ((luRunSteps rowNorm A s).rho k) j ≠ 0 by
    exact this n le_rfl (Fin.castLE (luFactor_rankCount_le_rows rowNorm A) i) i.2
      (lt_of_lt_of_le i.2 (luFactor_rankCount_le_cols rowNorm A))
      (luColOrderEmb rowNorm A i) rfl
  intro s hs
  induction s with
  | zero => simp [luRunSteps]
  | succ s ih =>
      have hs_lt : s < n := Nat.lt_of_succ_le hs
      intro k hk hkn j hj
      have hstep := luRunSteps_succ_of_lt rowNorm A hs_lt
      by_cases hC : 0 < (luInnerLoop rowNorm A (luRunSteps rowNorm A s) ⟨s, hs_lt⟩ m le_rfl).2.1
      · have hr_succ : (luRunSteps rowNorm A (s + 1)).rankCount =
            (luRunSteps rowNorm A s).rankCount + 1 := by
          rw [hstep]; dsimp only [luStep]; rw [dite_eq_left_of_eq_true (eq_true hC)]
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hr_succ ▸ hk) with hk_lt | hk_eq
        · obtain ⟨_, hρ_eq, hγ_eq, hmat_row, _, _⟩ :=
            luRunSteps_prefix_freeze rowNorm A (Nat.le_succ s) hs
          rw [hρ_eq k hk_lt, hmat_row k hk_lt j]
          exact ih (Nat.le_of_succ_le hs) k hk_lt hkn j (by rwa [← hγ_eq ⟨k.1, hkn⟩ hk_lt])
        · rw [hstep] at hj ⊢; dsimp only [luStep] at hj ⊢
          rw [dite_eq_left_of_eq_true (eq_true hC)] at hj ⊢; dsimp only at hj ⊢
          obtain ⟨hp, hrp, _, hCeq⟩ :=
            luInnerLoop_pos_spec rowNorm A (luRunSteps rowNorm A s) ⟨s, hs_lt⟩ m le_rfl hC
          have hk_r : k = ⟨(luRunSteps rowNorm A s).rankCount, lt_of_le_of_lt hrp hp⟩ :=
            Fin.ext hk_eq
          have hj_s : j = ⟨s, hs_lt⟩ := by ext; simpa [hk_eq] using hj
          rw [hk_r, hj_s, luPivotRowLoop_unchanged _ _ _ _ _ _ _ _ _ (Or.inr (Or.inl le_rfl))]
          simp only [Equiv.trans_apply, Equiv.swap_apply_right]
          intro hzero; rw [hzero, norm_zero, zero_div] at hCeq; exact (ne_of_gt hC) hCeq
      · have hr_eq : (luRunSteps rowNorm A (s + 1)).rankCount =
            (luRunSteps rowNorm A s).rankCount := by
          rw [hstep]; dsimp only [luStep]; rw [dite_eq_right_of_eq_false (eq_false hC)]
        have hk_lt : k.1 < (luRunSteps rowNorm A s).rankCount := hr_eq ▸ hk
        obtain ⟨_, hρ_eq, hγ_eq, hmat_row, _, _⟩ :=
          luRunSteps_prefix_freeze rowNorm A (Nat.le_succ s) hs
        rw [hρ_eq k hk_lt, hmat_row k hk_lt j]
        exact ih (Nat.le_of_succ_le hs) k hk_lt hkn j (by rwa [← hγ_eq ⟨k.1, hkn⟩ hk_lt])

/-- Every diagonal pivot entry of `luLower rowNorm A` is nonzero. -/
theorem luLower_diag_ne_zero {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    (i : Fin (luFactor rowNorm A).rankCount) :
    luLower rowNorm A (Fin.castLE (luFactor_rankCount_le_rows rowNorm A) i) i ≠ 0 := by
  simpa [luLower_apply] using luFactor_pivot_ne_zero rowNorm A i

/-- Predicate recording that outer step `ℓ : Fin n` executes an in-place assignment (either in the
inner elimination loop or in the pivot-row normalization loop) at matrix position `(s, j)`. -/
@[nolint defsWithUnderscore]
def luStepAssigns {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    (ℓ : Fin n) (s : Fin m) (j : Fin n) : Prop :=
  let st := luRunSteps rowNorm A ℓ.1
  (j = ℓ ∧ st.rankCount ≤ (st.rho.symm s).1 ∧ 0 < rowNorm (A s)) ∨
    (∃ hC : 0 < (luInnerLoop rowNorm A st ℓ m le_rfl).2.1,
      let spec := luInnerLoop_pos_spec rowNorm A st ℓ m le_rfl hC
      s = st.rho ⟨_, spec.1⟩ ∧ ℓ < j)

private lemma luStep_mat_eq_of_not_assigns {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    (ℓ : Fin n) (s : Fin m) (j : Fin n) (h : ¬ luStepAssigns rowNorm A ℓ s j) :
    (luRunSteps rowNorm A (ℓ.1 + 1)).mat s j = (luRunSteps rowNorm A ℓ.1).mat s j := by
  rw [luRunSteps_succ_of_lt rowNorm A ℓ.2]
  let st := luRunSteps rowNorm A ℓ.1
  have hM₁ : (luInnerLoop rowNorm A st ℓ m le_rfl).1 s j = st.mat s j := by
    rw [luInnerLoop_mat_apply]
    split_ifs with hc
    · exact absurd (Or.inl ⟨hc.2.2.2, hc.2.1, hc.2.2.1⟩) h
    · rfl
  dsimp only [luStep]
  split_ifs with hC
  · dsimp only
    rw [luPivotRowLoop_unchanged _ _ _ _ _ _ _ _ _]
    · exact hM₁
    · simp only [Equiv.trans_apply, Equiv.swap_apply_right]
      by_cases hs : s = st.rho ⟨_, (luInnerLoop_pos_spec rowNorm A st ℓ m le_rfl hC).1⟩
      · exact Or.inr (Or.inl (not_lt.mp fun hlt ↦ h (Or.inr ⟨hC, hs, hlt⟩)))
      · exact Or.inl hs
  · exact hM₁

/-- **Single-assignment theorem**: across all `n` outer iterations of `luRunSteps`, each matrix
position `(s, j)` is targeted by an assignment at most once, and hence its stored value can
change at most once. -/
theorem luRunSteps_single_assignment {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    {ℓ₁ ℓ₂ : Fin n} {s : Fin m} {j : Fin n} :
    (luStepAssigns rowNorm A ℓ₁ s j → luStepAssigns rowNorm A ℓ₂ s j → ℓ₁ = ℓ₂) ∧
    ((luRunSteps rowNorm A (ℓ₁.1 + 1)).mat s j ≠ (luRunSteps rowNorm A ℓ₁.1).mat s j →
      (luRunSteps rowNorm A (ℓ₂.1 + 1)).mat s j ≠ (luRunSteps rowNorm A ℓ₂.1).mat s j →
      ℓ₁ = ℓ₂) := by
  have hassign : ∀ {a b : Fin n}, a < b → luStepAssigns rowNorm A a s j →
      ¬ luStepAssigns rowNorm A b s j := by
    intro a b hab ha hb
    rcases ha with ⟨rfl, _, _⟩ | ⟨hCa, rfl, haj⟩
    · rcases hb with ⟨rfl, _, _⟩ | ⟨_, _, hbj⟩
      · exact lt_irrefl _ hab
      · exact lt_irrefl _ (lt_trans hab hbj)
    · obtain ⟨hr_le, hρ_eq, _, _, _, _⟩ :=
        luRunSteps_prefix_freeze rowNorm A (Nat.succ_le_of_lt hab) (le_of_lt b.2)
      let sta := luRunSteps rowNorm A a.1
      let spec := luInnerLoop_pos_spec rowNorm A sta a m le_rfl hCa
      let rFin : Fin m := ⟨sta.rankCount, lt_of_le_of_lt spec.2.1 spec.1⟩
      have hr_succ : (luRunSteps rowNorm A (a.1 + 1)).rankCount = sta.rankCount + 1 := by
        rw [luRunSteps_succ_of_lt rowNorm A a.2]; dsimp only [luStep]
        rw [dite_eq_left_of_eq_true (eq_true hCa)]
      have hρ_succ : (luRunSteps rowNorm A (a.1 + 1)).rho rFin = sta.rho ⟨_, spec.1⟩ := by
        rw [luRunSteps_succ_of_lt rowNorm A a.2]; dsimp only [luStep]
        rw [dite_eq_left_of_eq_true (eq_true hCa)]; dsimp only
        change sta.rho (Equiv.swap ⟨_, spec.1⟩ rFin rFin) = sta.rho ⟨_, spec.1⟩
        rw [Equiv.swap_apply_right]
      have hk_lt : rFin.1 < (luRunSteps rowNorm A (a.1 + 1)).rankCount := by
        rw [hr_succ]; exact Nat.lt_succ_self _
      have hρb : (luRunSteps rowNorm A b.1).rho rFin = sta.rho ⟨_, spec.1⟩ :=
        (hρ_eq rFin hk_lt).trans hρ_succ
      have hlt_rb : rFin.1 < (luRunSteps rowNorm A b.1).rankCount :=
        lt_of_lt_of_le hk_lt hr_le
      rcases hb with ⟨_, hrb, _⟩ | ⟨hCb, hsb, _⟩
      · rw [(luRunSteps rowNorm A b.1).rho.symm_apply_eq.mpr hρb.symm] at hrb
        exact not_lt.mpr hrb hlt_rb
      · let specb := luInnerLoop_pos_spec rowNorm A (luRunSteps rowNorm A b.1) b m le_rfl hCb
        have heq_fin : rFin = ⟨_, specb.1⟩ :=
          (luRunSteps rowNorm A b.1).rho.injective (hρb.trans hsb)
        exact not_lt.mpr (heq_fin ▸ specb.2.1) hlt_rb
  have h1 : luStepAssigns rowNorm A ℓ₁ s j → luStepAssigns rowNorm A ℓ₂ s j → ℓ₁ = ℓ₂ := by
    intro ha₁ ha₂
    rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
    · exact absurd ha₂ (hassign hlt ha₁)
    · rfl
    · exact absurd ha₁ (hassign hgt ha₂)
  exact ⟨h1, fun hne₁ hne₂ ↦ h1
    (by_contra fun h ↦ hne₁ (luStep_mat_eq_of_not_assigns rowNorm A ℓ₁ s j h))
    (by_contra fun h ↦ hne₂ (luStep_mat_eq_of_not_assigns rowNorm A ℓ₂ s j h))⟩

/-! ### Step Properties, Partial Products, and Rank Factorization -/

private lemma luRunSteps_unchanged_before_col {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∀ s ≤ n, ∀ row : Fin m, (luRunSteps rowNorm A s).rankCount ≤ row.1 →
      ∀ j : Fin n, s ≤ j.1 →
        (luRunSteps rowNorm A s).mat ((luRunSteps rowNorm A s).rho row) j =
          A ((luRunSteps rowNorm A s).rho row) j := by
  intro s hs
  induction s with
  | zero => simp [luRunSteps]
  | succ s ih =>
      have hs_lt : s < n := Nat.lt_of_succ_le hs
      intro row hrow j hj
      rw [luRunSteps_succ_of_lt rowNorm A hs_lt] at hrow ⊢
      let st := luRunSteps rowNorm A s
      have hM₁ : ∀ row' : Fin m, st.rankCount ≤ row'.1 →
          (luInnerLoop rowNorm A st ⟨s, hs_lt⟩ m le_rfl).1 (st.rho row') j = A (st.rho row') j :=
        fun row' hrow' ↦ by
          have hne : j ≠ ⟨s, hs_lt⟩ := Fin.ne_of_val_ne (ne_of_gt hj)
          rw [luInnerLoop_mat_apply, ite_eq_right_iff.mpr fun hc ↦ absurd hc.2.2.2 hne]
          exact ih (Nat.le_of_succ_le hs) row' hrow' j (Nat.le_of_succ_le hj)
      dsimp only [luStep] at hrow ⊢
      split_ifs at hrow ⊢ with hC
      · dsimp only at hrow ⊢
        obtain ⟨hp, hrp, _, _⟩ := luInnerLoop_pos_spec rowNorm A st ⟨s, hs_lt⟩ m le_rfl hC
        let pFin : Fin m := ⟨_, hp⟩
        let rFin : Fin m := ⟨st.rankCount, lt_of_le_of_lt hrp hp⟩
        have hrow_ne_r : row ≠ rFin := Fin.ne_of_val_ne (ne_of_gt hrow)
        rw [luPivotRowLoop_unchanged _ _ _ _ _ _ _ _ _ (Or.inl fun heq ↦
          hrow_ne_r (((Equiv.swap pFin rFin).trans st.rho).injective heq))]
        refine hM₁ (Equiv.swap pFin rFin row) ?_
        by_cases h1 : row = pFin
        · subst h1; rw [Equiv.swap_apply_left]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 hrow_ne_r]; exact le_of_lt hrow
      · dsimp only at hrow ⊢; exact hM₁ row hrow

private lemma luAccumTerm_eq_luLower_mul_luUpper {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    {s : ℕ} (hs : s ≤ n) (row : Fin m) (hrow : (luRunSteps rowNorm A s).rankCount ≤ row.1)
    (j : Fin n) (hj : s ≤ j.1) {k : ℕ} (hk : k < (luRunSteps rowNorm A s).rankCount) :
    let st := luRunSteps rowNorm A s
    let kFin : Fin (luFactor rowNorm A).rankCount :=
      ⟨k, lt_of_lt_of_le hk (luRunSteps_prefix_freeze rowNorm A hs le_rfl).1⟩
    let iFin : Fin m := (luFactor rowNorm A).rho.symm (st.rho row)
    luAccumTerm st.mat st.rho st.gamma (st.rho row) j k =
      luLower rowNorm A iFin kFin * luUpper rowNorm A kFin j := by
  intro st kFin iFin
  obtain ⟨hrm, hrs, hγb, _⟩ := luRunSteps_invariants rowNorm A s hs
  obtain ⟨_, hρ_eq, hγ_eq, hmat_row, hmat_col, _⟩ :=
    luRunSteps_prefix_freeze rowNorm A hs le_rfl
  have hkm : k < m := lt_of_lt_of_le hk hrm
  have hkn : k < n := lt_of_lt_of_le hk (le_trans hrs hs)
  have hγs : st.gamma ⟨k, hkn⟩ < s := hγb k hk hkn
  have hγn : st.gamma ⟨k, hkn⟩ < n := lt_of_lt_of_le hγs hs
  dsimp only [luAccumTerm]
  rw [dite_eq_left_of_eq_true (eq_true hkm), dite_eq_left_of_eq_true (eq_true hkn),
    dite_eq_left_of_eq_true (eq_true hγn)]
  have hcol_eq : (⟨st.gamma ⟨k, hkn⟩, hγn⟩ : Fin n) = luColOrderEmb rowNorm A kFin := by
    ext; simp only [val_luColOrderEmb]; exact (hγ_eq ⟨k, hkn⟩ hk).symm
  have hk_le_i : kFin.1 ≤ iFin.1 := by
    by_contra hlt
    have hi_lt : iFin.1 < st.rankCount := lt_trans (not_le.mp hlt) hk
    have heq_row : iFin = row := st.rho.injective
      ((hρ_eq iFin hi_lt).symm.trans (Equiv.apply_symm_apply _ _))
    exact not_lt.mpr hrow (heq_row ▸ hi_lt)
  have hL : luLower rowNorm A iFin kFin = st.mat (st.rho row) ⟨st.gamma ⟨k, hkn⟩, hγn⟩ := by
    rw [luLower_apply, ite_eq_left_iff.mpr fun h ↦ absurd hk_le_i h]
    simp only [iFin, Equiv.apply_symm_apply, ← hcol_eq]
    exact hmat_col (st.rho row) ⟨st.gamma ⟨k, hkn⟩, hγn⟩ hγs
  have hlt_j : luColOrderEmb rowNorm A kFin < j :=
    hcol_eq ▸ Fin.mk_lt_mk.mpr (lt_of_lt_of_le hγs hj)
  have hU : luUpper rowNorm A kFin j = st.mat (st.rho ⟨k, hkm⟩) j := by
    rw [luUpper_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hlt_j),
      ite_eq_left_iff.mpr fun h ↦ absurd hlt_j h, luRowEmb_apply]
    have hcast : Fin.castLE (luFactor_rankCount_le_rows rowNorm A) kFin = ⟨k, hkm⟩ := rfl
    change (luRunSteps rowNorm A n).mat
      ((luRunSteps rowNorm A n).rho (Fin.castLE (luFactor_rankCount_le_rows rowNorm A) kFin)) j = _
    rw [hcast, hρ_eq ⟨k, hkm⟩ hk, hmat_row ⟨k, hkm⟩ hk j]
  rw [hL, hU]

private lemma luColOrderEmb_lt_imp_lt_rankCount {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∀ t ≤ n, ∀ k : Fin (luFactor rowNorm A).rankCount,
      (luColOrderEmb rowNorm A k).1 < t → k.1 < (luRunSteps rowNorm A t).rankCount := by
  intro t ht
  induction t with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ t iht =>
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | hk_eq
      · exact lt_of_lt_of_le (iht (Nat.le_of_succ_le ht) k hk_lt)
          (luRunSteps_prefix_freeze rowNorm A (Nat.le_succ t) ht).1
      · by_contra hnot_lt
        have hge : (luRunSteps rowNorm A (t + 1)).rankCount ≤ k.1 := not_lt.mp hnot_lt
        have hassign_step : ∀ u ≤ n, k.1 < (luRunSteps rowNorm A u).rankCount →
            u ≤ t + 1 ∨ t + 1 ≤ (luRunSteps rowNorm A u).gamma
              (Fin.castLE (luFactor_rankCount_le_cols rowNorm A) k) := by
          intro u hu hku
          induction u with
          | zero => simp [luRunSteps] at hku
          | succ u ihu =>
              by_cases hut : u + 1 ≤ t + 1
              · exact Or.inl hut
              · right
                have hu_lt : u < n := Nat.lt_of_succ_le hu
                have hstep_u := luRunSteps_succ_of_lt rowNorm A hu_lt
                by_cases hCu :
                    0 < (luInnerLoop rowNorm A (luRunSteps rowNorm A u) ⟨u, hu_lt⟩ m le_rfl).2.1
                · have hr_u : (luRunSteps rowNorm A (u + 1)).rankCount =
                      (luRunSteps rowNorm A u).rankCount + 1 := by
                    rw [hstep_u]; dsimp only [luStep]; rw [dite_eq_left_of_eq_true (eq_true hCu)]
                  rcases Nat.lt_succ_iff_lt_or_eq.mp (hr_u ▸ hku) with hlt_u | heq_u
                  · rw [(luRunSteps_prefix_freeze rowNorm A (Nat.le_succ u) hu).2.2.1 _ hlt_u]
                    rcases ihu (Nat.le_of_succ_le hu) hlt_u with hle_t | hge_t
                    · exact absurd (lt_of_lt_of_le hlt_u
                        (luRunSteps_prefix_freeze rowNorm A hle_t ht).1) (not_lt.mpr hge)
                    · exact hge_t
                  · rw [hstep_u]; dsimp only [luStep]; rw [dite_eq_left_of_eq_true (eq_true hCu)]
                    dsimp only
                    have heq_cast : (Fin.castLE (luFactor_rankCount_le_cols rowNorm A) k).1 =
                        (luRunSteps rowNorm A u).rankCount := heq_u
                    rw [ite_eq_left_iff.mpr fun h ↦ absurd heq_cast h]
                    exact Nat.le_of_lt_succ (not_le.mp hut)
                · have hr_u : (luRunSteps rowNorm A (u + 1)).rankCount =
                      (luRunSteps rowNorm A u).rankCount := by
                    rw [hstep_u]; dsimp only [luStep]; rw [dite_eq_right_of_eq_false (eq_false hCu)]
                  have hlt_u : k.1 < (luRunSteps rowNorm A u).rankCount := hr_u ▸ hku
                  rw [(luRunSteps_prefix_freeze rowNorm A (Nat.le_succ u) hu).2.2.1 _ hlt_u]
                  rcases ihu (Nat.le_of_succ_le hu) hlt_u with hle_t | hge_t
                  · exact absurd (lt_of_lt_of_le hlt_u
                      (luRunSteps_prefix_freeze rowNorm A hle_t ht).1) (not_lt.mpr hge)
                  · exact hge_t
        rcases hassign_step n le_rfl k.2 with hle_n | hge_n
        · exact not_lt.mpr hge (lt_of_lt_of_le k.2
            (luRunSteps_prefix_freeze rowNorm A hle_n ht).1)
        · change t + 1 ≤ (luColOrderEmb rowNorm A k).1 at hge_n; omega

private lemma luLower_mul_luUpper_eq_prefix_sum {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    {s : ℕ} (hs : s < n) (i : Fin m) :
    let st1 := luRunSteps rowNorm A (s + 1)
    (luLower rowNorm A * luUpper rowNorm A) i ⟨s, hs⟩ =
      ∑ k ∈ Finset.univ.filter (fun q : Fin (luFactor rowNorm A).rankCount ↦
          q.1 < st1.rankCount),
        luLower rowNorm A i k * luUpper rowNorm A k ⟨s, hs⟩ := by
  intro st1
  rw [Matrix.mul_apply]
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro q _ hq
  have hq_ge : st1.rankCount ≤ q.1 :=
    not_lt.mp fun hlt ↦ hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  have hγ_ge : s + 1 ≤ (luColOrderEmb rowNorm A q).1 := not_lt.mp fun hlt ↦
    not_lt.mpr hq_ge (luColOrderEmb_lt_imp_lt_rankCount rowNorm A (s + 1) hs q hlt)
  have hne : (⟨s, hs⟩ : Fin n) ≠ luColOrderEmb rowNorm A q :=
    Fin.ne_of_val_ne (ne_of_lt (Nat.lt_of_succ_le hγ_ge))
  have hnot_lt : ¬ luColOrderEmb rowNorm A q < ⟨s, hs⟩ :=
    not_lt.mpr (le_of_lt (Nat.lt_of_succ_le hγ_ge))
  rw [luUpper_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt, mul_zero]

private lemma luRunSteps_zero_row_mat_eq_zero {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    (s : Fin m) (hpos : ¬ 0 < rowNorm (A s)) {u : ℕ} (hu : u ≤ n) (q : Fin n) :
    (luRunSteps rowNorm A u).mat s q = 0 := by
  have hA0 : A s = 0 :=
    (rowNorm_eq_zero_iff rowNorm _).mp (le_antisymm (not_lt.mp hpos) (rowNorm_nonneg rowNorm _))
  induction u with
  | zero => simp [luRunSteps, congrFun hA0 q]
  | succ u ihu =>
      have hu_lt : u < n := Nat.lt_of_succ_le hu
      have hnot_asgn : ¬ luStepAssigns rowNorm A ⟨u, hu_lt⟩ s q := by
        intro h
        rcases h with ⟨_, _, hpos'⟩ | ⟨hCu, hs_eq_u, _⟩
        · exact hpos hpos'
        · obtain ⟨_, _, hpos_u, _⟩ :=
            luInnerLoop_pos_spec rowNorm A (luRunSteps rowNorm A u) ⟨u, hu_lt⟩ m le_rfl hCu
          exact hpos (hs_eq_u ▸ hpos_u)
      rw [luStep_mat_eq_of_not_assigns rowNorm A ⟨u, hu_lt⟩ s q hnot_asgn]
      exact ihu (Nat.le_of_succ_le hu)

private lemma luStep_pivotRow_mat_eq {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) (ℓ : Fin n)
    (hC : luStepHasPivot rowNorm A ℓ) (j : Fin n) (hj : ℓ < j) :
    let st := luRunSteps rowNorm A ℓ.1
    let st1 := luRunSteps rowNorm A (ℓ.1 + 1)
    let spec := luInnerLoop_pos_spec rowNorm A st ℓ m le_rfl hC
    let pFin : Fin m := ⟨_, spec.1⟩
    st1.mat (st.rho pFin) j =
      (st.mat (st.rho pFin) j -
        ∑ k ∈ Finset.range st.rankCount, luAccumTerm st.mat st.rho st.gamma (st.rho pFin) j k) /
        (luInnerLoop rowNorm A st ℓ m le_rfl).1 (st.rho pFin) ℓ := by
  intro st st1 spec pFin
  let rFin : Fin m := ⟨st.rankCount, lt_of_le_of_lt spec.2.1 spec.1⟩
  have hγ_le : ∀ k < rFin.1, ∀ hk : k < n,
      (fun q : Fin n ↦ if q.1 = st.rankCount then ℓ.1 else st.gamma q) ⟨k, hk⟩ ≤ ℓ.1 := by
    intro k hkr hkn; dsimp only
    rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq (ne_of_lt hkr)]
    exact le_of_lt ((luRunSteps_invariants rowNorm A ℓ.1 (le_of_lt ℓ.2)).2.2.1 k hkr hkn)
  have hC' : 0 < (luInnerLoop rowNorm A st ℓ m le_rfl).2.1 := hC
  dsimp only [st1]; rw [luRunSteps_succ_of_lt rowNorm A ℓ.2]; dsimp only [luStep]
  rw [dite_eq_left_of_eq_true (eq_true hC')]; dsimp only
  rw [luPivotRowLoop_apply _ _ _ _ _ hγ_le]
  have hrFin_apply : ((Equiv.swap pFin rFin).trans st.rho) rFin = st.rho pFin := by
    simp [rFin, pFin]
  have hcond_j : st.rho pFin = ((Equiv.swap pFin rFin).trans st.rho) rFin ∧ ℓ.1 < j.1 ∧ j.1 < n :=
    ⟨hrFin_apply.symm, hj, j.2⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond_j h, hrFin_apply]
  have hM₁_j : (luInnerLoop rowNorm A st ℓ m le_rfl).1 (st.rho pFin) j =
      st.mat (st.rho pFin) j := by
    rw [luInnerLoop_mat_apply]
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.2.2.2 (ne_of_gt hj)
  rw [hM₁_j]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k < st.rankCount := Finset.mem_range.mp hk
  dsimp only [luAccumTerm]
  by_cases hkm : k < m
  · have hkn : k < n := lt_trans hkr
      (lt_of_le_of_lt (luRunSteps_invariants rowNorm A ℓ.1 (le_of_lt ℓ.2)).2.1 ℓ.2)
    have hγ_eq_k : (if k = st.rankCount then ℓ.1 else st.gamma ⟨k, hkn⟩) = st.gamma ⟨k, hkn⟩ :=
      ite_eq_right_iff.mpr fun heq ↦ absurd heq (ne_of_lt hkr)
    have hlt_γ : st.gamma ⟨k, hkn⟩ < ℓ.1 :=
      (luRunSteps_invariants rowNorm A ℓ.1 (le_of_lt ℓ.2)).2.2.1 k hkr hkn
    have hγn : st.gamma ⟨k, hkn⟩ < n := lt_trans hlt_γ ℓ.2
    have hγn' : (if k = st.rankCount then ℓ.1 else st.gamma ⟨k, hkn⟩) < n := hγ_eq_k.symm ▸ hγn
    rw [dite_eq_left_of_eq_true (eq_true hkm), dite_eq_left_of_eq_true (eq_true hkn),
      dite_eq_left_of_eq_true (eq_true hkm), dite_eq_left_of_eq_true (eq_true hkn),
      dite_eq_left_of_eq_true (eq_true hγn), dite_eq_left_of_eq_true (eq_true hγn')]
    have h1 : (luInnerLoop rowNorm A st ℓ m le_rfl).1 (st.rho pFin) ⟨st.gamma ⟨k, hkn⟩, hγn⟩ =
        st.mat (st.rho pFin) ⟨st.gamma ⟨k, hkn⟩, hγn⟩ := by
      rw [luInnerLoop_mat_apply]
      exact ite_eq_right_iff.mpr fun hc ↦ absurd (congrArg Fin.val hc.2.2.2) (ne_of_lt hlt_γ)
    have hswap_k : ((Equiv.swap pFin rFin).trans st.rho) ⟨k, hkm⟩ = st.rho ⟨k, hkm⟩ := by
      simp only [Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne
        (Fin.ne_of_val_ne (ne_of_lt (lt_of_lt_of_le hkr spec.2.1)))
        (Fin.ne_of_val_ne (ne_of_lt hkr))]
    have h2 : (luInnerLoop rowNorm A st ℓ m le_rfl).1 (st.rho ⟨k, hkm⟩) j =
        st.mat (st.rho ⟨k, hkm⟩) j := by
      rw [luInnerLoop_mat_apply]
      exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.2.2.2 (ne_of_gt hj)
    rw [show (⟨if k = st.rankCount then ℓ.1 else st.gamma ⟨k, hkn⟩, hγn'⟩ : Fin n) =
        ⟨st.gamma ⟨k, hkn⟩, hγn⟩ from Fin.ext hγ_eq_k, hswap_k, h1, h2]
  · rw [dite_eq_right_of_eq_false (eq_false hkm), dite_eq_right_of_eq_false (eq_false hkm)]

/-- Single-step column and pivot-row `(PA) = (LU)` equations at outer iteration `ℓ : Fin n`. -/
theorem luStep_col_and_row_eq {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) (ℓ : Fin n) :
    let st := luRunSteps rowNorm A ℓ.1
    let st1 := luRunSteps rowNorm A (ℓ.1 + 1)
    let P := (luFactor rowNorm A).rho.permMatrix 𝕜
    let L := luLower rowNorm A
    let U := luUpper rowNorm A
    (luStepHasPivot rowNorm A ℓ →
      st1.rankCount = st.rankCount + 1 ∧ st1.colRankVec ℓ = (st.rankCount : ℤ) ∧
      (∀ hkn : st.rankCount < n, st1.gamma ⟨st.rankCount, hkn⟩ = ℓ.1) ∧
      (∀ i : Fin m, st.rankCount ≤ i.1 → (P * A) i ℓ = (L * U) i ℓ) ∧
      (∀ hrm : st.rankCount < m, ∀ j : Fin n, ℓ < j →
        (P * A) ⟨st.rankCount, hrm⟩ j = (L * U) ⟨st.rankCount, hrm⟩ j)) ∧
    (¬ luStepHasPivot rowNorm A ℓ →
      st1.rankCount = st.rankCount ∧ st1.colRankVec ℓ = (st.rankCount : ℤ) - 1 ∧
      (∀ i : Fin m, st.rankCount ≤ i.1 → (P * A) i ℓ = (L * U) i ℓ)) := by
  intro st st1 P L U
  have hℓ_le : ℓ.1 + 1 ≤ n := Nat.succ_le_of_lt ℓ.2
  obtain ⟨hr1_le_rf, hρ1_eq_rf, hγ1_eq_rf, hmat1_row_rf, hmat1_col_rf, _⟩ :=
    luRunSteps_prefix_freeze rowNorm A hℓ_le le_rfl
  obtain ⟨hr_le_r1, hρ_eq_r1, _, _, _, _⟩ :=
    luRunSteps_prefix_freeze rowNorm A (Nat.le_succ ℓ.1) hℓ_le
  have hsum_eq : ∀ (row : Fin m) (hrow : st.rankCount ≤ row.1) (j : Fin n) (hj : ℓ.1 ≤ j.1),
      let iFin : Fin m := (luFactor rowNorm A).rho.symm (st.rho row)
      ∑ k ∈ Finset.range st.rankCount, luAccumTerm st.mat st.rho st.gamma (st.rho row) j k =
        ∑ q ∈ Finset.univ.filter (fun q : Fin (luFactor rowNorm A).rankCount ↦
            q.1 < st.rankCount), L iFin q * U q j := fun row hrow j hj ↦ by
    refine Finset.sum_bij
      (fun k hk ↦ (⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk)
        (le_trans hr_le_r1 hr1_le_rf)⟩ : Fin (luFactor rowNorm A).rankCount))
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun q hq ↦ ⟨q.1, Finset.mem_range.mpr (Finset.mem_filter.mp hq).2, Fin.ext rfl⟩)
      (fun k hk ↦ luAccumTerm_eq_luLower_mul_luUpper rowNorm A (le_of_lt ℓ.2) row hrow j hj
        (Finset.mem_range.mp hk))
  have hrow_of_ge : ∀ i : Fin m, st.rankCount ≤ i.1 →
      st.rankCount ≤ (st.rho.symm ((luFactor rowNorm A).rho i)).1 := by
    intro i hi
    by_contra hlt
    have hk_lt : (st.rho.symm ((luFactor rowNorm A).rho i)).1 < st.rankCount := not_le.mp hlt
    have h1 := (hρ1_eq_rf _ (lt_of_lt_of_le hk_lt hr_le_r1)).trans (hρ_eq_r1 _ hk_lt)
    have hi_eq := (luFactor rowNorm A).rho.injective
      ((Equiv.apply_symm_apply st.rho _).symm.trans h1.symm)
    exact not_lt.mpr hi (hi_eq ▸ hk_lt)
  have hfilt_split : ∀ (rIdx : Fin (luFactor rowNorm A).rankCount), rIdx.1 = st.rankCount →
      (Finset.univ.filter fun q : Fin (luFactor rowNorm A).rankCount ↦ q.1 < st.rankCount + 1) =
        insert rIdx (Finset.univ.filter fun q : Fin (luFactor rowNorm A).rankCount ↦
          q.1 < st.rankCount) := by
    intro rIdx hrIdx
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Nat.lt_succ_iff_lt_or_eq]
    exact ⟨fun h ↦ h.elim Or.inr (fun heq ↦ Or.inl (Fin.ext (heq.trans hrIdx.symm))),
      fun h ↦ h.elim (fun heq ↦ Or.inr ((congrArg Fin.val heq).trans hrIdx)) Or.inl⟩
  refine ⟨fun hC ↦ ?_, fun hnC ↦ ?_⟩
  · change 0 < (luInnerLoop rowNorm A st ℓ m le_rfl).2.1 at hC
    have hstep := luRunSteps_succ_of_lt rowNorm A ℓ.2
    have hr1 : st1.rankCount = st.rankCount + 1 := by
      dsimp only [st1]; rw [hstep]; dsimp only [luStep]; rw [dite_eq_left_of_eq_true (eq_true hC)]
    have hR1 : st1.colRankVec ℓ = (st.rankCount : ℤ) := by
      dsimp only [st1]; rw [hstep]; dsimp only [luStep]; rw [dite_eq_left_of_eq_true (eq_true hC)]
      dsimp only; rw [Function.update_self]
      change ((st.rankCount + 1 : ℕ) : ℤ) - 1 = (st.rankCount : ℤ); omega
    have hγ1 : ∀ hkn : st.rankCount < n, st1.gamma ⟨st.rankCount, hkn⟩ = ℓ.1 := fun hkn ↦ by
      dsimp only [st1]; rw [hstep]; dsimp only [luStep]; rw [dite_eq_left_of_eq_true (eq_true hC)]
      dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    obtain ⟨hp, hrp, _, _⟩ := luInnerLoop_pos_spec rowNorm A st ℓ m le_rfl hC
    let pFin : Fin m := ⟨_, hp⟩
    let rFin : Fin m := ⟨st.rankCount, lt_of_le_of_lt hrp hp⟩
    have hρ1_def : st1.rho = (Equiv.swap pFin rFin).trans st.rho := by
      dsimp only [st1]; rw [hstep]; dsimp only [luStep]; rw [dite_eq_left_of_eq_true (eq_true hC)]
    have hr_lt_rf : st.rankCount < (luFactor rowNorm A).rankCount :=
      lt_of_lt_of_le (hr1 ▸ Nat.lt_succ_self _) hr1_le_rf
    let rIdx : Fin (luFactor rowNorm A).rankCount := ⟨st.rankCount, hr_lt_rf⟩
    have hcol_rIdx : luColOrderEmb rowNorm A rIdx = ℓ := by
      ext; rw [val_luColOrderEmb]
      have hk_lt_1 : (Fin.castLE (luFactor_rankCount_le_cols rowNorm A) rIdx).1 < st1.rankCount :=
        hr1 ▸ Nat.lt_succ_self _
      change (luRunSteps rowNorm A n).gamma
        (Fin.castLE (luFactor_rankCount_le_cols rowNorm A) rIdx) = ℓ.1
      rw [hγ1_eq_rf _ hk_lt_1]; exact hγ1 _
    have hρ_rf_rFin : (luFactor rowNorm A).rho rFin = st.rho pFin := by
      change (luRunSteps rowNorm A n).rho rFin = st.rho pFin
      rw [hρ1_eq_rf rFin (hr1 ▸ Nat.lt_succ_self _), hρ1_def]; simp [rFin, pFin]
    refine ⟨hr1, hR1, hγ1, ?_, ?_⟩
    · intro i hi
      let row : Fin m := st.rho.symm ((luFactor rowNorm A).rho i)
      have hrow_ge : st.rankCount ≤ row.1 := hrow_of_ge i hi
      have hs_eq : st.rho row = (luFactor rowNorm A).rho i := Equiv.apply_symm_apply _ _
      rw [permMatrix_mul_apply, ← hs_eq,
        ← luRunSteps_unchanged_before_col rowNorm A ℓ.1 (le_of_lt ℓ.2) row hrow_ge ℓ le_rfl,
        luLower_mul_luUpper_eq_prefix_sum rowNorm A ℓ.2 i, hr1, hfilt_split rIdx rfl,
        Finset.sum_insert (by simp [rIdx])]
      have hU_rIdx : U rIdx ℓ = 1 := by
        dsimp only [U]; rw [luUpper_apply, ite_eq_left_iff.mpr fun h ↦ absurd hcol_rIdx.symm h]
      have hL_rIdx : L i rIdx = st1.mat (st.rho row) ℓ := by
        dsimp only [L]; rw [luLower_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h, hs_eq,
          hcol_rIdx]
        change (luRunSteps rowNorm A n).mat ((luFactor rowNorm A).rho i) ℓ =
          st1.mat ((luFactor rowNorm A).rho i) ℓ
        rw [hmat1_col_rf ((luFactor rowNorm A).rho i) ℓ (Nat.lt_succ_self _)]
      have hst1_mat : st1.mat (st.rho row) ℓ =
          (luInnerLoop rowNorm A st ℓ m le_rfl).1 (st.rho row) ℓ := by
        dsimp only [st1]; rw [hstep]; dsimp only [luStep]; rw [dite_eq_left_of_eq_true (eq_true hC)]
        exact luPivotRowLoop_unchanged _ _ _ _ _ _ _ _ _ (Or.inr (Or.inl le_rfl))
      have hsum_i := hsum_eq row hrow_ge ℓ le_rfl
      dsimp only at hsum_i
      rw [hs_eq, Equiv.symm_apply_apply] at hsum_i
      change st.mat (st.rho row) ℓ =
        L i rIdx * U rIdx ℓ +
          ∑ q ∈ Finset.univ.filter (fun q : Fin (luFactor rowNorm A).rankCount ↦
            q.1 < st.rankCount), L i q * U q ℓ
      rw [hU_rIdx, mul_one, hL_rIdx, hst1_mat, ← hsum_i]
      by_cases hpos : 0 < rowNorm (A (st.rho row))
      · rw [luInnerLoop_mat_apply]
        have hcond : (st.rho.symm (st.rho row)).1 < m ∧
            st.rankCount ≤ (st.rho.symm (st.rho row)).1 ∧
            0 < rowNorm (A (st.rho row)) ∧ ℓ = ℓ := by simp [row.2, hrow_ge, hpos]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, hs_eq]; ring
      · have hzero := fun q ↦ luRunSteps_zero_row_mat_eq_zero rowNorm A (st.rho row) hpos
          (le_of_lt ℓ.2) q
        rw [luInnerLoop_mat_apply]
        have hnot_cond : ¬ ((st.rho.symm (st.rho row)).1 < m ∧
            st.rankCount ≤ (st.rho.symm (st.rho row)).1 ∧
            0 < rowNorm (A (st.rho row)) ∧ ℓ = ℓ) := fun hc ↦ hpos hc.2.2.1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_cond, hzero ℓ]
        have hsum0 : ∑ k ∈ Finset.range st.rankCount,
            luAccumTerm st.mat st.rho st.gamma ((luFactor rowNorm A).rho i) ℓ k = 0 := by
          rw [← hs_eq]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          dsimp only [luAccumTerm]; split_ifs
          · rw [hzero, zero_mul]
          · rfl
          · rfl
          · rfl
        rw [hsum0, add_zero]
    · intro hrm j hj
      have hrFin_eq : (⟨st.rankCount, hrm⟩ : Fin m) = rFin := rfl
      rw [hrFin_eq, permMatrix_mul_apply, hρ_rf_rFin,
        ← luRunSteps_unchanged_before_col rowNorm A ℓ.1 (le_of_lt ℓ.2) pFin hrp j (le_of_lt hj),
        Matrix.mul_apply]
      have hsub : (∑ q : Fin (luFactor rowNorm A).rankCount, L rFin q * U q j) =
          ∑ q ∈ Finset.univ.filter (fun q : Fin (luFactor rowNorm A).rankCount ↦
              q.1 < st.rankCount + 1), L rFin q * U q j := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro q _ hq
        have hgt : rFin.1 < q.1 := Nat.lt_of_succ_le (not_lt.mp fun h ↦
          hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        dsimp only [L]
        rw [luLower_apply, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt), zero_mul]
      rw [hsub, hfilt_split rIdx rfl, Finset.sum_insert (by simp [rIdx])]
      have hsum_p := hsum_eq pFin hrp j (le_of_lt hj)
      dsimp only at hsum_p
      rw [(luFactor rowNorm A).rho.symm_apply_eq.mpr hρ_rf_rFin.symm] at hsum_p
      rw [← hsum_p]
      have hL_piv : L rFin rIdx = (luInnerLoop rowNorm A st ℓ m le_rfl).1 (st.rho pFin) ℓ := by
        dsimp only [L]; rw [luLower_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
          hρ_rf_rFin, hcol_rIdx]
        change (luRunSteps rowNorm A n).mat (st.rho pFin) ℓ = _
        rw [hmat1_col_rf (st.rho pFin) ℓ (Nat.lt_succ_self _), hstep]
        dsimp only [luStep]; rw [dite_eq_left_of_eq_true (eq_true hC)]
        exact luPivotRowLoop_unchanged _ _ _ _ _ _ _ _ _ (Or.inr (Or.inl le_rfl))
      have hlt_col : luColOrderEmb rowNorm A rIdx < j := hcol_rIdx.symm ▸ hj
      have hU_row : U rIdx j = st1.mat (st.rho pFin) j := by
        dsimp only [U]; rw [luUpper_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hlt_col),
          ite_eq_left_iff.mpr fun h ↦ absurd hlt_col h, luRowEmb_apply]
        have hcast : Fin.castLE (luFactor_rankCount_le_rows rowNorm A) rIdx = rFin := rfl
        rw [hcast]
        change (luRunSteps rowNorm A n).mat ((luFactor rowNorm A).rho rFin) j =
          st1.mat (st.rho pFin) j
        have h1 : (luRunSteps rowNorm A n).rho rFin = st1.rho rFin :=
          hρ1_eq_rf rFin (hr1 ▸ Nat.lt_succ_self _)
        have h2 : st1.rho rFin = st.rho pFin := by rw [hρ1_def]; simp [rFin, pFin]
        change (luRunSteps rowNorm A n).mat ((luRunSteps rowNorm A n).rho rFin) j = _
        rw [h1, ← h2, hmat1_row_rf rFin (hr1 ▸ Nat.lt_succ_self _) j]
      have hpiv_ne : (luInnerLoop rowNorm A st ℓ m le_rfl).1 (st.rho pFin) ℓ ≠ 0 := by
        rw [← hL_piv]
        simpa [L, rFin, rIdx] using luLower_diag_ne_zero rowNorm A rIdx
      have hmat_eq := luStep_pivotRow_mat_eq rowNorm A ℓ hC j hj
      dsimp only [st, st1, pFin] at hmat_eq ⊢
      rw [hL_piv, hU_row, hmat_eq, mul_div_cancel₀ _ hpiv_ne]
      ring
  · change ¬ 0 < (luInnerLoop rowNorm A st ℓ m le_rfl).2.1 at hnC
    have hstep := luRunSteps_succ_of_lt rowNorm A ℓ.2
    have hr1 : st1.rankCount = st.rankCount := by
      dsimp only [st1]; rw [hstep]; dsimp only [luStep]
      rw [dite_eq_right_of_eq_false (eq_false hnC)]
    have hR1 : st1.colRankVec ℓ = (st.rankCount : ℤ) - 1 := by
      dsimp only [st1]; rw [hstep]; dsimp only [luStep]
      rw [dite_eq_right_of_eq_false (eq_false hnC)]; dsimp only; rw [Function.update_self]
    refine ⟨hr1, hR1, fun i hi ↦ ?_⟩
    let row : Fin m := st.rho.symm ((luFactor rowNorm A).rho i)
    have hrow_ge : st.rankCount ≤ row.1 := hrow_of_ge i hi
    have hs_eq : st.rho row = (luFactor rowNorm A).rho i := Equiv.apply_symm_apply _ _
    rw [permMatrix_mul_apply, ← hs_eq,
      ← luRunSteps_unchanged_before_col rowNorm A ℓ.1 (le_of_lt ℓ.2) row hrow_ge ℓ le_rfl,
      luLower_mul_luUpper_eq_prefix_sum rowNorm A ℓ.2 i, hr1]
    have hsum_i := hsum_eq row hrow_ge ℓ le_rfl
    dsimp only at hsum_i
    rw [hs_eq, Equiv.symm_apply_apply] at hsum_i
    rw [← hsum_i]
    obtain ⟨hC0, hCb⟩ := luInnerLoop_nonneg_and_bound rowNorm A st ℓ m le_rfl
    have hCeq0 : (luInnerLoop rowNorm A st ℓ m le_rfl).2.1 = 0 :=
      le_antisymm (not_lt.mp hnC) hC0
    by_cases hpos : 0 < rowNorm (A (st.rho row))
    · have hbnd := hCb row row.2 hrow_ge hpos
      rw [hCeq0] at hbnd
      have hnorm_le : ‖(luInnerLoop rowNorm A st ℓ m le_rfl).1 (st.rho row) ℓ‖ ≤ 0 := by
        by_contra hgt; exact not_lt.mpr hbnd (div_pos (not_le.mp hgt) hpos)
      have hval0 := norm_le_zero_iff.mp hnorm_le
      rw [luInnerLoop_mat_apply] at hval0
      have hcond : (st.rho.symm (st.rho row)).1 < m ∧
          st.rankCount ≤ (st.rho.symm (st.rho row)).1 ∧
          0 < rowNorm (A (st.rho row)) ∧ ℓ = ℓ := by simp [row.2, hrow_ge, hpos]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at hval0
      rw [← hs_eq]
      exact sub_eq_zero.mp hval0
    · have hzero := fun q ↦ luRunSteps_zero_row_mat_eq_zero rowNorm A (st.rho row) hpos
        (le_of_lt ℓ.2) q
      rw [hzero ℓ, ← hs_eq]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      dsimp only [luAccumTerm]; split_ifs
      · rw [hzero, zero_mul]
      · rfl
      · rfl
      · rfl

/-- Inductive bounds and strict monotonicity of `gamma` across the first `s ≤ n` steps. -/
theorem luRunSteps_step_invariants {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜) (s : ℕ) (hs : s ≤ n) :
    let st := luRunSteps rowNorm A s
    st.rankCount ≤ m ∧ st.rankCount ≤ s ∧
    (∀ k < st.rankCount, ∀ hk : k < n, st.gamma ⟨k, hk⟩ < s) ∧
    (∀ k₁ k₂, k₁ < k₂ → k₂ < st.rankCount → ∀ hk₁ : k₁ < n, ∀ hk₂ : k₂ < n,
      st.gamma ⟨k₁, hk₁⟩ < st.gamma ⟨k₂, hk₂⟩) :=
  luRunSteps_invariants rowNorm A s hs

/-- Prefix-freezing invariant of `luRunSteps` for `s ≤ t ≤ n`. -/
theorem luRunSteps_prefix_invariants {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A : Matrix (Fin m) (Fin n) 𝕜)
    {s t : ℕ} (hst : s ≤ t) (ht : t ≤ n) :
    let sts := luRunSteps rowNorm A s
    let stt := luRunSteps rowNorm A t
    sts.rankCount ≤ stt.rankCount ∧
    (∀ k : Fin m, k.1 < sts.rankCount → stt.rho k = sts.rho k) ∧
    (∀ k : Fin n, k.1 < sts.rankCount → stt.gamma k = sts.gamma k) ∧
    (∀ k : Fin m, k.1 < sts.rankCount →
      ∀ j : Fin n, stt.mat (sts.rho k) j = sts.mat (sts.rho k) j) ∧
    (∀ row : Fin m, ∀ q : Fin n, q.1 < s → stt.mat row q = sts.mat row q) ∧
    (∀ q : Fin n, q.1 < s → stt.colRankVec q = sts.colRankVec q) :=
  luRunSteps_prefix_freeze rowNorm A hst ht

/-- Characterization of `luStep rowNorm A₀ st ℓ` when `st.rankCount = 0`. -/
theorem luStep_of_rankCount_zero {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (st : LUState m n 𝕜) (hr0 : st.rankCount = 0) (ℓ : Fin n) :
    let st' := luStep rowNorm A₀ st ℓ
    ((∀ i : Fin m, 0 < rowNorm (A₀ (st.rho i)) → st.mat (st.rho i) ℓ = 0) →
      st'.mat = st.mat ∧ st'.rho = st.rho ∧ st'.gamma = st.gamma ∧ st'.rankCount = 0) ∧
    ((∃ i : Fin m, 0 < rowNorm (A₀ (st.rho i)) ∧ st.mat (st.rho i) ℓ ≠ 0) →
      st'.rankCount = 1 ∧ (∀ h0 : 0 < n, st'.gamma ⟨0, h0⟩ = ℓ.1) ∧
      (∀ row : Fin m, row.1 ≠ 0 → ∀ j : Fin n,
        st'.mat (st'.rho row) j = st.mat (st'.rho row) j) ∧
      (∀ (hm : 0 < m) (j : Fin n), ℓ < j →
        st'.mat (st'.rho ⟨0, hm⟩) j =
          st.mat (st'.rho ⟨0, hm⟩) j / st.mat (st'.rho ⟨0, hm⟩) ℓ)) := by
  have hinner_mat : (luInnerLoop rowNorm A₀ st ℓ m le_rfl).1 = st.mat := by
    ext s j
    rw [luInnerLoop_mat_apply rowNorm A₀ st ℓ m le_rfl s j, hr0]
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
    split_ifs with h
    · rw [h.2.2.2]
    · rfl
  refine ⟨fun hzero ↦ ?_, fun ⟨i, hi_norm, hi_nz⟩ ↦ ?_⟩
  · have hnotC : ¬ 0 < (luInnerLoop rowNorm A₀ st ℓ m le_rfl).2.1 := by
      intro hC
      obtain ⟨hp, _, hnorm, heq⟩ := luInnerLoop_pos_spec rowNorm A₀ st ℓ m le_rfl hC
      have h0 : (luInnerLoop rowNorm A₀ st ℓ m le_rfl).1 (st.rho ⟨_, hp⟩) ℓ = 0 := by
        rw [hinner_mat]; exact hzero ⟨_, hp⟩ hnorm
      rw [h0, norm_zero, zero_div] at heq; linarith
    rw [luStep, dite_eq_right_of_eq_false (eq_false hnotC)]
    exact ⟨hinner_mat, rfl, rfl, hr0⟩
  · have hC : 0 < (luInnerLoop rowNorm A₀ st ℓ m le_rfl).2.1 := by
      have hbd := (luInnerLoop_nonneg_and_bound rowNorm A₀ st ℓ m le_rfl).2 i i.2
        (by omega) hi_norm
      have hpos : 0 < ‖(luInnerLoop rowNorm A₀ st ℓ m le_rfl).1 (st.rho i) ℓ‖ /
          rowNorm (A₀ (st.rho i)) := by
        rw [hinner_mat]; exact div_pos (norm_pos_iff.mpr hi_nz) hi_norm
      exact lt_of_lt_of_le hpos hbd
    rw [luStep, dite_eq_left_of_eq_true (eq_true hC)]
    dsimp only
    set spec := luInnerLoop_pos_spec rowNorm A₀ st ℓ m le_rfl hC
    set rFin : Fin m := ⟨st.rankCount, lt_of_le_of_lt spec.2.1 spec.1⟩
    set ρ' : Equiv.Perm (Fin m) := (Equiv.swap ⟨_, spec.1⟩ rFin).trans st.rho
    refine ⟨by omega, fun h0 ↦ by simp [hr0], fun row hrow j ↦ ?_, fun hm j hj ↦ ?_⟩
    · have hne : ρ' row ≠ ρ' rFin := fun h ↦
        hrow (by simpa [rFin, hr0] using congrArg Fin.val (ρ'.injective h))
      rw [luPivotRowLoop_unchanged _ _ _ _ _ _ _ _ _ (Or.inl hne)]
      exact congrFun (congrFun hinner_mat _) j
    · rw [luPivotRowLoop_apply _ _ _ _ _ (fun k hk _ ↦ absurd hk (by simp [rFin, hr0])) n le_rfl]
      have hrFin : rFin = ⟨0, hm⟩ := Fin.ext hr0
      simp only [hrFin, hr0, Finset.range_zero, Finset.sum_empty, sub_zero,
        Fin.lt_def.mp hj, j.2, and_self, ↓reduceIte, hinner_mat]

end Papers.arxiv_2511_12855
