module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Camaño, Ethan N. Epperly, Joel A.
   Tropp, "Successive randomized compression: A randomized algorithm for the compressed MPO-MPS
   product", arXiv:2504.06475 (v2), https://arxiv.org/abs/2504.06475, DOI:
   https://doi.org/10.22331/q-2026-03-10-2022. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06475.Defs

/-!
# Multi-Index Splitting and MPS Tail Step Isometries (`arXiv:2504.06475v2`)

Provides the multi-index splitting equivalences and MPS tail matrix / step-isometry theory used in
the Appendix B contraction analysis of Algorithm 1 (`arXiv:2504.06475v2`):

1. **Multi-index padding and splitting**: `padPrefix`, `padSuffix`, `headTailEquiv`, `appendLast`,
   `appendLastEquiv`, and `splitIndex_symm_headTail_eq_appendLast`.
2. **MPS tail matrices and step isometries**: `mpsTailMat`, `tailStepIsometry`, isometricity
   `mpsTailMat_conjTranspose_mul_self_of_isRightCanonical` for right-canonical MPSs (`0 < k ≤ n`),
   Kronecker compatibility `tailStepIsometry_mul_kronecker`, and projector propagation
   `tailStepIsometry_mul_conjTranspose_unfolding`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06475

open scoped BigOperators ComplexOrder Kronecker Matrix
open Matrix TensorTrain

/-! ### 1. Multi-Index Padding, Head–Tail Splitting, and Append Helpers -/

section IndexSplitting

/-- Pad a `k`-site prefix multi-index `col : Fin k → Fin d` on the right with `0` to `Fin n`. -/
def padPrefix {n k : ℕ} (hk : k ≤ n) (d : ℕ) (hd : 0 < d) (col : Fin k → Fin d) :
    Fin n → Fin d :=
  (splitIndex n k hk).symm (col, fun _ ↦ ⟨0, hd⟩)

/-- Evaluation of `padPrefix` on coordinates `q < k`. -/
@[simp]
theorem padPrefix_apply_lt {n k d : ℕ} (hk : k ≤ n) (hd : 0 < d) (col : Fin k → Fin d)
    {q : Fin n} (hq : q.1 < k) :
    padPrefix hk d hd col q = col ⟨q.1, hq⟩ := by
  simp [padPrefix, hq]

/-- Pad an `(n - k)`-site suffix multi-index `row : Fin (n - k) → Fin d` on the left with `0` to
`Fin n`. -/
def padSuffix {n k : ℕ} (hk : k ≤ n) (d : ℕ) (hd : 0 < d) (row : Fin (n - k) → Fin d) :
    Fin n → Fin d :=
  (splitIndex n k hk).symm (fun _ ↦ ⟨0, hd⟩, row)

/-- Evaluation of `padSuffix` on coordinates `q ≥ k`. -/
@[simp]
theorem padSuffix_apply_ge {n k d : ℕ} (hk : k ≤ n) (hd : 0 < d) (row : Fin (n - k) → Fin d)
    {q : Fin n} (hq : k ≤ q.1) :
    padSuffix hk d hd row q = row ⟨q.1 - k, by omega⟩ := by
  have hnot : ¬ q.1 < k := by omega
  simp [padSuffix, hnot]

/-- Split a nonempty suffix tuple `Fin (n - k) → α` (`k < n`) into its first coordinate `α`
and remaining tail `Fin (n - (k + 1)) → α`. -/
def headTailEquiv {n k : ℕ} (hk : k < n) (α : Type*) :
    (Fin (n - k) → α) ≃ α × (Fin (n - (k + 1)) → α) where
  toFun row := (row ⟨0, Nat.sub_pos_of_lt hk⟩, fun j ↦ row ⟨j.1 + 1, by omega⟩)
  invFun p i := if hi : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
  left_inv row := by
    funext i
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceDIte]
      exact congrArg row (Fin.ext hi.symm)
    · simp only [hi, ↓reduceDIte]
      exact congrArg row (Fin.ext (by dsimp; omega))
  right_inv p := by
    ext j
    · simp
    · have hne : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
      simp only [hne, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by simp))

/-- Head coordinate of `(headTailEquiv hk α).symm (s, row')`. -/
@[simp]
theorem headTailEquiv_symm_zero {n k : ℕ} (hk : k < n) {α : Type*} (s : α)
    (row' : Fin (n - (k + 1)) → α) :
    (headTailEquiv hk α).symm (s, row') ⟨0, Nat.sub_pos_of_lt hk⟩ = s := by
  simp [headTailEquiv]

/-- Tail coordinate of `(headTailEquiv hk α).symm (s, row')` at nonzero index `i`. -/
@[simp]
theorem headTailEquiv_symm_of_pos {n k : ℕ} (hk : k < n) {α : Type*} (s : α)
    (row' : Fin (n - (k + 1)) → α) {i : Fin (n - k)} (hi : i.1 ≠ 0) :
    (headTailEquiv hk α).symm (s, row') i = row' ⟨i.1 - 1, by omega⟩ := by
  simp [headTailEquiv, hi]

/-- Tail coordinate of `(headTailEquiv hk α).symm (s, row')` at `j.1 + 1`. -/
theorem headTailEquiv_symm_succ {n k : ℕ} (hk : k < n) {α : Type*} (s : α)
    (row' : Fin (n - (k + 1)) → α) (j : Fin (n - (k + 1))) :
    (headTailEquiv hk α).symm (s, row') ⟨j.1 + 1, by omega⟩ = row' j := by
  simp [headTailEquiv]

/-- Append one coordinate `s : α` at position `k` of `col : Fin k → α`. -/
def appendLast {k : ℕ} {α : Type*} (col : Fin k → α) (s : α) : Fin (k + 1) → α :=
  fun i ↦ if hi : i.1 < k then col ⟨i.1, hi⟩ else s

/-- Evaluation of `appendLast` on `i.castSucc`. -/
@[simp]
theorem appendLast_castSucc {k : ℕ} {α : Type*} (col : Fin k → α) (s : α) (i : Fin k) :
    appendLast col s i.castSucc = col i := by
  simp [appendLast, i.isLt]

/-- Evaluation of `appendLast` at the last index `Fin.last k`. -/
@[simp]
theorem appendLast_last {k : ℕ} {α : Type*} (col : Fin k → α) (s : α) :
    appendLast col s (Fin.last k) = s := by
  simp [appendLast]

/-- Equivalence `(Fin k → α) × α ≃ (Fin (k + 1) → α)` given by `appendLast`. -/
def appendLastEquiv (k : ℕ) (α : Type*) : (Fin k → α) × α ≃ (Fin (k + 1) → α) where
  toFun p := appendLast p.1 p.2
  invFun f := (fun i ↦ f i.castSucc, f (Fin.last k))
  left_inv p := by ext i <;> simp
  right_inv f := by
    funext i
    by_cases hi : i.1 < k
    · simp only [appendLast, hi, ↓reduceDIte]; rfl
    · have hik : i = Fin.last k :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (Nat.ge_of_not_lt hi))
      subst hik; simp

/-- Evaluation of `appendLastEquiv`. -/
@[simp]
theorem appendLastEquiv_apply (k : ℕ) (α : Type*) (p : (Fin k → α) × α) :
    appendLastEquiv k α p = appendLast p.1 p.2 := by rfl

/-- Evaluation of `(appendLastEquiv k α).symm`. -/
@[simp]
theorem appendLastEquiv_symm_apply (k : ℕ) (α : Type*) (f : Fin (k + 1) → α) :
    (appendLastEquiv k α).symm f = (fun i ↦ f i.castSucc, f (Fin.last k)) := by rfl

/-- Shifting a split boundary from `k` to `k + 1` moves the head element of the suffix tuple onto
the end of the prefix tuple. -/
theorem splitIndex_symm_headTail_eq_appendLast {n k : ℕ} (hk : k < n) {α : Type*}
    (col : Fin k → α) (s : α) (row' : Fin (n - (k + 1)) → α) :
    (splitIndex n k hk.le).symm (col, (headTailEquiv hk α).symm (s, row')) =
      (splitIndex n (k + 1) hk).symm (appendLast col s, row') := by
  funext q
  simp only [splitIndex_symm_apply]
  by_cases hqk : q.1 < k
  · simp [hqk, Nat.lt_succ_of_lt hqk, appendLast]
  · by_cases hqeq : q.1 = k
    · have hqk1 : q.1 < k + 1 := by omega
      simp only [hqk, ↓reduceDIte, hqk1, appendLast]
      have hfst : (⟨q.1 - k, by omega⟩ : Fin (n - k)) = ⟨0, Nat.sub_pos_of_lt hk⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfst, headTailEquiv_symm_zero]
    · have hqk1 : ¬ q.1 < k + 1 := by omega
      simp only [hqk, ↓reduceDIte, hqk1]
      rw [headTailEquiv_symm_of_pos hk s row' (by dsimp; omega)]
      exact congrArg row' (Fin.ext (by dsimp; omega))

/-- Head evaluation of `padSuffix` under `headTailEquiv`. -/
theorem padSuffix_headTail_zero {n k d : ℕ} (hk : k < n) (hd : 0 < d) (s : Fin d)
    (row' : Fin (n - (k + 1)) → Fin d) :
    padSuffix hk.le d hd ((headTailEquiv hk (Fin d)).symm (s, row')) ⟨k, hk⟩ = s := by
  rw [padSuffix_apply_ge hk.le hd _ (le_refl k)]
  have hidx : (⟨k - k, by omega⟩ : Fin (n - k)) = ⟨0, Nat.sub_pos_of_lt hk⟩ :=
    Fin.ext (Nat.sub_self k)
  rw [hidx, headTailEquiv_symm_zero]

/-- Tail agreement of `padSuffix` under `headTailEquiv` for coordinates `q ≥ k + 1`. -/
theorem padSuffix_headTail_apply_ge {n k d : ℕ} (hk : k < n) (hd : 0 < d) (s : Fin d)
    (row' : Fin (n - (k + 1)) → Fin d) {q : Fin n} (hq : k + 1 ≤ q.1) :
    padSuffix hk.le d hd ((headTailEquiv hk (Fin d)).symm (s, row')) q =
      padSuffix hk d hd row' q := by
  rw [padSuffix_apply_ge hk.le hd _ (by omega : k ≤ q.1), padSuffix_apply_ge hk hd _ hq,
    headTailEquiv_symm_of_pos hk s row' (by dsimp; omega)]
  exact congrArg row' (Fin.ext (by dsimp; omega))

/-- Prefix agreement of `padPrefix` under `appendLast` for coordinates `q < k`. -/
theorem padPrefix_appendLast_apply_lt {n k d : ℕ} (hk : k < n) (hd : 0 < d)
    (col : Fin k → Fin d) (s : Fin d) {q : Fin n} (hq : q.1 < k) :
    padPrefix hk d hd (appendLast col s) q = padPrefix hk.le d hd col q := by
  rw [padPrefix_apply_lt hk hd _ (Nat.lt_succ_of_lt hq), padPrefix_apply_lt hk.le hd _ hq]
  simp [appendLast, hq]

/-- Appended coordinate evaluation of `padPrefix` under `appendLast`. -/
theorem padPrefix_appendLast_at {n k d : ℕ} (hk : k < n) (hd : 0 < d)
    (col : Fin k → Fin d) (s : Fin d) :
    padPrefix hk d hd (appendLast col s) ⟨k, hk⟩ = s := by
  rw [padPrefix_apply_lt hk hd _ (Nat.lt_succ_self k)]
  simp [appendLast]

private lemma sum_headTailEquiv {n k d : ℕ} (hk : k < n) {R : Type*} [AddCommMonoid R]
    (f : (Fin (n - k) → Fin d) → R) :
    (∑ row : Fin (n - k) → Fin d, f row) =
      ∑ s : Fin d, ∑ row' : Fin (n - (k + 1)) → Fin d,
        f ((headTailEquiv hk (Fin d)).symm (s, row')) :=
  (Fintype.sum_equiv (headTailEquiv hk (Fin d)).symm _ f fun _ ↦ rfl).symm.trans
    (Fintype.sum_prod_type _)

private lemma sum_finProdFinEquiv {a b : ℕ} {R : Type*} [AddCommMonoid R]
    (f : Fin (a * b) → R) :
    (∑ i : Fin (a * b), f i) = ∑ s : Fin a, ∑ β : Fin b, f (finProdFinEquiv (s, β)) :=
  (Fintype.sum_equiv finProdFinEquiv _ f fun _ ↦ rfl).symm.trans (Fintype.sum_prod_type _)

end IndexSplitting

/-! ### 2. MPS Tail Matrices and Step Isometries -/

section TailMatrices

/-- Unfolded tail matrix `E_k` (`d^{n - k} × r_k`) formed from the right-suffix cores
`η^{(k)}, ..., η^{(n - 1)}` of an MPS `η`. -/
def mpsTailMat {n d : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r (Fin.last n))]
    (η : MPS n d r) (hd : 0 < d) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin (n - k) → Fin d) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) ℂ :=
  Matrix.of fun row α ↦
    η.suffixMat k hk (padSuffix hk d hd row) α ⟨0, NeZero.pos (r (Fin.last n))⟩

/-- Entrywise evaluation of `mpsTailMat`. -/
@[simp]
theorem mpsTailMat_apply {n d : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r (Fin.last n))]
    (η : MPS n d r) (hd : 0 < d) (k : ℕ) (hk : k ≤ n)
    (row : Fin (n - k) → Fin d) (α : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    mpsTailMat η hd k hk row α =
      η.suffixMat k hk (padSuffix hk d hd row) α ⟨0, NeZero.pos (r (Fin.last n))⟩ := by rfl

/-- Boundary case `k = n` of `mpsTailMat`. -/
theorem mpsTailMat_last {n d : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r (Fin.last n))]
    (η : MPS n d r) (hd : 0 < d) (row : Fin (n - n) → Fin d) (α : Fin (r (Fin.last n))) :
    mpsTailMat η hd n le_rfl row α = if α.1 = 0 then 1 else 0 := by
  rw [mpsTailMat_apply, TTDecomposition.suffixMat_last, Matrix.one_apply]
  have h0 : (α = ⟨0, NeZero.pos (r (Fin.last n))⟩) ↔ α.1 = 0 :=
    ⟨fun h ↦ by simp [h], fun h ↦ Fin.ext h⟩
  by_cases h : α.1 = 0 <;> simp [h0, h]

/-- Whenever `[NeZero (r (Fin.last n))]`, the right-boundary tail matrix satisfies
`E_n * E_nᴴ = 1`. -/
theorem mpsTailMat_last_mul_conjTranspose {n d : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r (Fin.last n))] (η : MPS n d r) (hd : 0 < d) :
    mpsTailMat η hd n le_rfl * (mpsTailMat η hd n le_rfl)ᴴ = 1 := by
  ext row₁ row₂
  have hsub : Subsingleton (Fin (n - n) → Fin d) :=
    ⟨fun a b ↦ funext fun i ↦ Fin.elim0 (by simpa using i)⟩
  have hrow : row₁ = row₂ := Subsingleton.elim row₁ row₂
  subst hrow
  rw [Matrix.mul_apply, Matrix.one_apply_eq]
  simp only [Matrix.conjTranspose_apply, mpsTailMat_last]
  change (∑ α : Fin (r (Fin.last n)),
      (if α.1 = 0 then (1 : ℂ) else 0) * star (if α.1 = 0 then (1 : ℂ) else 0)) = 1
  rw [Finset.sum_eq_single ⟨0, NeZero.pos (r (Fin.last n))⟩
    (fun α _ hne ↦ by have hne0 : α ≠ 0 := hne; simp [hne0])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  simp

/-- Recursive evaluation of `mpsTailMat` at `k < n` under head–tail splitting. -/
theorem mpsTailMat_step {n d : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r (Fin.last n))]
    (η : MPS n d r) (hd : 0 < d) {k : ℕ} (hk : k < n) (s : Fin d)
    (row' : Fin (n - (k + 1)) → Fin d) (α : Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩)) :
    mpsTailMat η hd k hk.le ((headTailEquiv hk (Fin d)).symm (s, row')) α =
      ∑ β : Fin (r ⟨k + 1, Nat.succ_lt_succ hk⟩),
        η.cores ⟨k, hk⟩ α s β * mpsTailMat η hd (k + 1) hk row' β := by
  rw [mpsTailMat_apply, TTDecomposition.suffixMat_eq_slice_mul η k hk, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hsuf : η.suffixMat (k + 1) hk (padSuffix hk.le d hd ((headTailEquiv hk (Fin d)).symm
      (s, row'))) = η.suffixMat (k + 1) hk (padSuffix hk d hd row') :=
    TTDecomposition.suffixMat_eq_of_eq_ge η (k + 1) hk fun _ hq ↦
      padSuffix_headTail_apply_ge hk hd s row' hq
  rw [TTDecomposition.slice_apply, padSuffix_headTail_zero hk hd s row', hsuf, mpsTailMat_apply]

/-- Step-extension operator `I_d ⊗ E` embedding
`E : Matrix (Fin (n - (k + 1)) → Fin d) (Fin m) ℂ` into
`Matrix (Fin (n - k) → Fin d) (Fin (d * m)) ℂ` via `headTailEquiv` and `finProdFinEquiv`. -/
def tailStepIsometry {n k d m : ℕ} (hk : k < n)
    (E : Matrix (Fin (n - (k + 1)) → Fin d) (Fin m) ℂ) :
    Matrix (Fin (n - k) → Fin d) (Fin (d * m)) ℂ :=
  Matrix.of fun row idx ↦
    let p := headTailEquiv hk (Fin d) row
    let q := finProdFinEquiv.symm idx
    if p.1 = q.1 then E p.2 q.2 else 0

/-- Entrywise evaluation of `tailStepIsometry` on head–tail split rows and `finProdFinEquiv`
columns. -/
@[simp]
theorem tailStepIsometry_apply {n k d m : ℕ} (hk : k < n)
    (E : Matrix (Fin (n - (k + 1)) → Fin d) (Fin m) ℂ) (s s₀ : Fin d)
    (row' : Fin (n - (k + 1)) → Fin d) (β : Fin m) :
    tailStepIsometry hk E ((headTailEquiv hk (Fin d)).symm (s, row'))
        (finProdFinEquiv (s₀, β)) =
      if s = s₀ then E row' β else 0 := by
  simp only [tailStepIsometry, Matrix.of_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- If `Eᴴ * E = 1`, then `tailStepIsometry hk E` also has orthonormal columns. -/
theorem tailStepIsometry_conjTranspose_mul_self {n k d m : ℕ} (hk : k < n)
    {E : Matrix (Fin (n - (k + 1)) → Fin d) (Fin m) ℂ} (hE : Eᴴ * E = 1) :
    (tailStepIsometry hk E)ᴴ * tailStepIsometry hk E = 1 := by
  ext idx₁ idx₂
  obtain ⟨⟨s₁, β₁⟩, rfl⟩ := finProdFinEquiv.surjective idx₁
  obtain ⟨⟨s₂, β₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₂
  rw [Matrix.mul_apply, sum_headTailEquiv hk]
  simp only [Matrix.conjTranspose_apply, tailStepIsometry_apply, Matrix.one_apply]
  have hinner : ∀ s : Fin d,
      (∑ row' : Fin (n - (k + 1)) → Fin d,
        star (if s = s₁ then E row' β₁ else 0) * (if s = s₂ then E row' β₂ else 0)) =
        if s = s₁ ∧ s = s₂ then (Eᴴ * E) β₁ β₂ else 0 := fun s ↦ by
    by_cases h1 : s = s₁ <;> by_cases h2 : s = s₂
    · subst h1; simp [h2, Matrix.mul_apply]
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1, h2]
  simp_rw [hinner]
  by_cases hs : s₁ = s₂
  · subst hs
    rw [Finset.sum_eq_single s₁ (fun _ _ hne ↦ by simp [hne])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    simp [hE, Matrix.one_apply, finProdFinEquiv.injective.eq_iff]
  · have hzero : ∀ s : Fin d, (if s = s₁ ∧ s = s₂ then (Eᴴ * E) β₁ β₂ else 0) = 0 := fun s ↦ by
      have : ¬ (s = s₁ ∧ s = s₂) := fun ⟨h1, h2⟩ ↦ hs (h1.symm.trans h2)
      simp [this]
    simp_rw [hzero, Finset.sum_const_zero]
    symm
    rw [ite_eq_right_iff]
    intro hpair
    exact absurd (congrArg Prod.fst (finProdFinEquiv.injective hpair)) hs

/-- Compatibility of `tailStepIsometry` with `I_d ⊗ M` under `finProdFinEquiv` reindexing. -/
theorem tailStepIsometry_mul_kronecker {n k d m₁ m₂ : ℕ} (hk : k < n)
    (E : Matrix (Fin (n - (k + 1)) → Fin d) (Fin m₁) ℂ)
    (M : Matrix (Fin m₁) (Fin m₂) ℂ) :
    tailStepIsometry hk E *
        (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ M).reindex finProdFinEquiv finProdFinEquiv) =
      tailStepIsometry hk (E * M) := by
  ext row idx₂
  obtain ⟨⟨s, row'⟩, rfl⟩ := (headTailEquiv hk (Fin d)).symm.surjective row
  obtain ⟨⟨s₂, β₂⟩, rfl⟩ := finProdFinEquiv.surjective idx₂
  rw [Matrix.mul_apply, sum_finProdFinEquiv, tailStepIsometry_apply]
  simp only [tailStepIsometry_apply, Matrix.reindex_apply]
  rw [Finset.sum_eq_single s
    (fun s₁ _ hne ↦ Finset.sum_eq_zero fun β₁ _ ↦ by simp [hne.symm])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  by_cases hss₂ : s = s₂
  · subst hss₂; simp [Matrix.mul_apply]
  · simp [hss₂]

/-- Relating `mpsTailMat` at cut `k` to `tailStepIsometry hk (mpsTailMat ... (k + 1))` times the
unfolded site core `η.cores ⟨k, hk⟩`. -/
theorem mpsTailMat_eq_tailStepIsometry_mul {n d : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r (Fin.last n))] (η : MPS n d r) (hd : 0 < d) {k : ℕ} (hk : k < n) :
    mpsTailMat η hd k hk.le =
      tailStepIsometry hk (mpsTailMat η hd (k + 1) hk) *
        (Matrix.of (fun idx α ↦
          let q := finProdFinEquiv.symm idx
          η.cores ⟨k, hk⟩ α q.1 (Fin.cast rfl q.2)) :
          Matrix (Fin (d * r ⟨k + 1, Nat.lt_succ_of_le hk⟩))
            (Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩)) ℂ) := by
  ext row α
  obtain ⟨⟨s, row'⟩, rfl⟩ := (headTailEquiv hk (Fin d)).symm.surjective row
  rw [mpsTailMat_step η hd hk s row' α, Matrix.mul_apply, sum_finProdFinEquiv]
  rw [Finset.sum_eq_single s
    (fun s₀ _ hne ↦ Finset.sum_eq_zero fun β _ ↦ by simp [hne.symm])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [tailStepIsometry_apply, ite_true, Matrix.of_apply, Equiv.symm_apply_apply,
    Fin.cast_refl]
  exact mul_comm _ _

/-- For every right-canonical MPS `η` with `r (Fin.last n) = 1`, all tail matrices
`mpsTailMat η hd k hk` (`0 < k ≤ n`) have orthonormal columns: `E_kᴴ * E_k = 1`. -/
theorem mpsTailMat_conjTranspose_mul_self_of_isRightCanonical {n d : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r (Fin.last n))] (hrn : r (Fin.last n) = 1) (η : MPS n d r)
    (hη : IsRightCanonical η) (hd : 0 < d) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ n) :
    (mpsTailMat η hd k hk)ᴴ * mpsTailMat η hd k hk = 1 := by
  have hgen : ∀ (m k : ℕ) (hk0 : 0 < k) (hk : k ≤ n), n - k = m →
      (mpsTailMat η hd k hk)ᴴ * mpsTailMat η hd k hk = 1 := by
    intro m
    induction m with
    | zero =>
      intro k hk0 hk hm
      have hkn : k = n := by omega
      subst k
      ext α₁ α₂
      have hfin : ∀ α : Fin (r (Fin.last n)), α = ⟨0, NeZero.pos (r (Fin.last n))⟩ := fun α ↦
        Fin.ext (by omega)
      rw [hfin α₁, hfin α₂, Matrix.mul_apply, Matrix.one_apply_eq]
      have hsub : Subsingleton (Fin (n - n) → Fin d) :=
        ⟨fun a b ↦ funext fun i ↦ Fin.elim0 (by simpa using i)⟩
      let row₀ : Fin (n - n) → Fin d := fun i ↦ Fin.elim0 (by simpa using i)
      rw [Finset.sum_eq_single row₀ (fun r _ hne ↦ absurd (Subsingleton.elim r row₀) hne)
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      simp only [Matrix.conjTranspose_apply, mpsTailMat_last]
      simp
    | succ m ih =>
      intro k hk0 hk hm
      have hlt : k < n := by omega
      let j : Fin n := ⟨k, hlt⟩
      have hU : (tailStepIsometry hlt (mpsTailMat η hd (k + 1) hlt))ᴴ *
          tailStepIsometry hlt (mpsTailMat η hd (k + 1) hlt) = 1 :=
        tailStepIsometry_conjTranspose_mul_self hlt (ih (k + 1) (Nat.succ_pos k) hlt (by omega))
      let K : Matrix (Fin (d * r ⟨k + 1, Nat.lt_succ_of_le hlt⟩)) (Fin (r j.castSucc)) ℂ :=
        Matrix.of fun idx α ↦
          let q := finProdFinEquiv.symm idx
          η.cores j α q.1 (Fin.cast rfl q.2)
      have hK : Kᴴ * K = 1 := by
        ext α₁ α₂
        rw [Matrix.mul_apply, sum_finProdFinEquiv, Matrix.one_apply]
        have hrc := ((isRightCanonical_def η).mp hη) j hk0
        have hrc_entry := congrFun (congrFun hrc α₂) α₁
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at hrc_entry
        simp only [Matrix.conjTranspose_apply, coreRightMat_apply, Matrix.one_apply] at hrc_entry
        have heq : (if α₁ = α₂ then (1 : ℂ) else 0) = if α₂ = α₁ then 1 else 0 := by
          by_cases h : α₁ = α₂ <;> simp [h, eq_comm]
        have hsum : (∑ s : Fin d, ∑ β : Fin (r ⟨k + 1, Nat.lt_succ_of_le hlt⟩),
            star (K (finProdFinEquiv (s, β)) α₁) * K (finProdFinEquiv (s, β)) α₂) =
            if α₁ = α₂ then 1 else 0 := by
          rw [heq, ← hrc_entry]
          exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun β _ ↦ by
            simp only [K, Matrix.of_apply, Equiv.symm_apply_apply, Fin.cast_refl]
            exact mul_comm _ _
        simpa [Matrix.conjTranspose_apply] using hsum
      rw [mpsTailMat_eq_tailStepIsometry_mul η hd hlt]
      change (tailStepIsometry hlt (mpsTailMat η hd (k + 1) hlt) * K)ᴴ *
          (tailStepIsometry hlt (mpsTailMat η hd (k + 1) hlt) * K) = 1
      calc (tailStepIsometry hlt (mpsTailMat η hd (k + 1) hlt) * K)ᴴ *
            (tailStepIsometry hlt (mpsTailMat η hd (k + 1) hlt) * K)
          = Kᴴ * ((tailStepIsometry hlt (mpsTailMat η hd (k + 1) hlt))ᴴ *
              tailStepIsometry hlt (mpsTailMat η hd (k + 1) hlt)) * K := by
            rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
        _ = Kᴴ * K := by rw [hU, Matrix.mul_one]
        _ = 1 := hK
  exact hgen (n - k) k hk0 hk rfl

/-- Step propagation of tail projectors onto `suffixPrefixUnfolding`: if
`E * Eᴴ * suffixPrefixUnfolding (k + 1) hk T = suffixPrefixUnfolding (k + 1) hk T`, then
`U * Uᴴ * suffixPrefixUnfolding k hk.le T = suffixPrefixUnfolding k hk.le T` for
`U = tailStepIsometry hk E`. -/
theorem tailStepIsometry_mul_conjTranspose_unfolding {n d m k : ℕ} (hk : k < n)
    (T : (Fin n → Fin d) → ℂ)
    (E : Matrix (Fin (n - (k + 1)) → Fin d) (Fin m) ℂ)
    (hE : E * Eᴴ * suffixPrefixUnfolding (k + 1) hk T = suffixPrefixUnfolding (k + 1) hk T) :
    tailStepIsometry hk E * (tailStepIsometry hk E)ᴴ * suffixPrefixUnfolding k hk.le T =
      suffixPrefixUnfolding k hk.le T := by
  let U := tailStepIsometry hk E
  have hUH_T : ∀ (s₀ : Fin d) (β : Fin m) (col : Fin k → Fin d),
      (Uᴴ * suffixPrefixUnfolding k hk.le T) (finProdFinEquiv (s₀, β)) col =
        (Eᴴ * suffixPrefixUnfolding (k + 1) hk T) β (appendLast col s₀) := fun s₀ β col ↦ by
    rw [Matrix.mul_apply, sum_headTailEquiv hk]
    rw [Finset.sum_eq_single s₀
      (fun s₁ _ hne ↦ Finset.sum_eq_zero fun row₁' _ ↦ by
        simp [U, tailStepIsometry_apply, hne])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun row₁' _ ↦ ?_
    simp [U, tailStepIsometry_apply, suffixPrefixUnfolding_apply,
      splitIndex_symm_headTail_eq_appendLast]
  ext row col
  obtain ⟨⟨s, row'⟩, rfl⟩ := (headTailEquiv hk (Fin d)).symm.surjective row
  rw [Matrix.mul_assoc, Matrix.mul_apply, sum_finProdFinEquiv]
  rw [Finset.sum_eq_single s
    (fun s₀ _ hne ↦ Finset.sum_eq_zero fun β _ ↦ by simp [tailStepIsometry_apply, hne.symm])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  have hmatch : (∑ β : Fin m, U ((headTailEquiv hk (Fin d)).symm (s, row'))
        (finProdFinEquiv (s, β)) *
      (Uᴴ * suffixPrefixUnfolding k hk.le T) (finProdFinEquiv (s, β)) col) =
      (E * Eᴴ * suffixPrefixUnfolding (k + 1) hk T) row' (appendLast col s) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun β _ ↦ by simp [U, tailStepIsometry_apply, hUH_T]
  rw [hmatch, hE]
  simp [suffixPrefixUnfolding_apply, splitIndex_symm_headTail_eq_appendLast]

end TailMatrices

end Papers.arxiv_2504_06475

end

end
