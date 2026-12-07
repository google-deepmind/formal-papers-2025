module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Reza Rastegar, "Growing Avoiders from the Right: An Operator-Theoretic Approach",
   arXiv:2511.06118, https://arxiv.org/abs/2511.06118v4. Original paper copyright (c) 2025 Reza
   Rastegar, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import Mathlib.Data.Fin.SuccPred

/-!
# Right Insertion and the Lehmer Code

This module formalizes Definition `def:right-insertion` and Lemma `lem:lehmer` from Section 2.1
of `arXiv:2511.06118`: right insertion `rightInsert π r` on `Equiv.Perm (Fin n)` with rank
parameter `r : Fin (n + 1)`, the rank-bumping map `Fin.succAbove r`, preservation of pattern
containment and avoidance under right insertion, and the bijective Lehmer-code correspondence
`rightInsertEquiv` between `(Π j : Fin n, Fin (j.val + 1))` and `Equiv.Perm (Fin n)`.

## Main declarations

- `Papers.arxiv_2511_06118.rightInsert`: appends position `n` with value `r : Fin (n + 1)` and
  bumps every existing entry `≥ r` by `1` via `Fin.succAbove r`.
- `Papers.arxiv_2511_06118.rightInsert_last`, `Papers.arxiv_2511_06118.rightInsert_castSucc`:
  coordinate evaluation at the new rightmost index and at prior indices.
- `Papers.arxiv_2511_06118.rightInsert_lt_rightInsert_iff`,
  `Papers.arxiv_2511_06118.rightInsert_lt_last_iff`,
  `Papers.arxiv_2511_06118.last_lt_rightInsert_iff`: strict order preservation on prior entries
  and comparison with the newly inserted rank `r`.
- `Papers.arxiv_2511_06118.rightInsertStepEquiv`: canonical bijection
  `Equiv.Perm (Fin n) × Fin (n + 1) ≃ Equiv.Perm (Fin (n + 1))`.
- `Papers.arxiv_2511_06118.containsPattern_of_rightInsert`,
  `Papers.arxiv_2511_06118.avoidsPattern_of_rightInsert`: rightward monotonicity of pattern
  containment and downward inheritance of avoidance.
- `Papers.arxiv_2511_06118.rightInsertSeq`, `Papers.arxiv_2511_06118.rightInsertSeq_bijective`,
  `Papers.arxiv_2511_06118.rightInsertEquiv`, `Papers.arxiv_2511_06118.card_lehmerTuple`,
  `Papers.arxiv_2511_06118.existsUnique_rightInsertSeq`: the Lehmer-code bijection onto
  `Equiv.Perm (Fin n)`, tuple count `n!`, and unique preimage (`lem:lehmer`).
- Concrete small witnesses on `Fin 3`.

## Source correspondence

- `main6_fixed_continuity_issue.tex`:
  - `def:right-insertion`: `rightInsert`, `rightInsert_last`, `rightInsert_castSucc`.
  - `lem:lehmer`: `rightInsertSeq`, `rightInsertSeq_bijective`, `rightInsertEquiv`,
    `card_lehmerTuple`, `existsUnique_rightInsertSeq`.
-/

@[expose] public section

namespace Papers.arxiv_2511_06118

open Equiv (Perm)

section RightInsert

/-- Order-preserving bijection `Fin n ≃ {y : Fin (n + 1) // y ≠ r}` induced by `r.succAbove`. -/
def succAboveSubtypeEquiv {n : ℕ} (r : Fin (n + 1)) :
    Fin n ≃ {y : Fin (n + 1) // y ≠ r} where
  toFun k := ⟨r.succAbove k, Fin.succAbove_ne r k⟩
  invFun y :=
    { val := if y.1.val < r.val then y.1.val else y.1.val - 1
      isLt := by
        have h1 : y.1.val < n + 1 := y.1.isLt
        have h2 : r.val < n + 1 := r.isLt
        have hne : y.1.val ≠ r.val := fun h ↦ y.2 (Fin.ext h)
        split_ifs <;> omega }
  left_inv k := Fin.ext <| by
    change (if (r.succAbove k).val < r.val then (r.succAbove k).val else (r.succAbove k).val - 1) =
      k.val
    by_cases hk : k.val < r.val
    · have hlt : k.castSucc < r := hk
      have hval : r.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt r k hlt
      simp [hval, hk]
    · have hle : r ≤ k.castSucc := by change r.val ≤ k.val; omega
      have hval : r.succAbove k = k.succ := Fin.succAbove_of_le_castSucc r k hle
      rw [hval, Fin.val_succ, ite_eq_right (by omega)]
      omega
  right_inv y := Subtype.ext <| Fin.ext <| by
    have hne : y.1.val ≠ r.val := fun h ↦ y.2 (Fin.ext h)
    by_cases hy : y.1.val < r.val
    · let k : Fin n := ⟨y.1.val, by have := r.isLt; omega⟩
      have hk : k.castSucc < r := hy
      have hval : r.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt r k hk
      change (r.succAbove ⟨if y.1.val < r.val then y.1.val else y.1.val - 1, _⟩).val = y.1.val
      simp only [hy, ↓reduceIte]
      change (r.succAbove k).val = y.1.val
      simp [hval, k]
    · let k : Fin n := ⟨y.1.val - 1, by have := y.1.isLt; omega⟩
      have hk : r ≤ k.castSucc := by change r.val ≤ y.1.val - 1; omega
      have hval : r.succAbove k = k.succ := Fin.succAbove_of_le_castSucc r k hk
      change (r.succAbove ⟨if y.1.val < r.val then y.1.val else y.1.val - 1, _⟩).val = y.1.val
      simp only [hy, ↓reduceIte]
      change (r.succAbove k).val = y.1.val
      simp [hval, k]
      omega

@[simp] theorem succAboveSubtypeEquiv_apply_val {n : ℕ} (r : Fin (n + 1)) (k : Fin n) :
    (succAboveSubtypeEquiv r k).1 = r.succAbove k := rfl

/-- Right insertion of rank `r : Fin (n + 1)` into `π : Equiv.Perm (Fin n)` (`def:right-insertion`):
appends a new rightmost position `Fin.last n` with value `r`, and increments every existing value
`≥ r` by `1` via `r.succAbove`. -/
def rightInsert {n : ℕ} (π : Perm (Fin n)) (r : Fin (n + 1)) : Perm (Fin (n + 1)) where
  toFun := Fin.lastCases r (fun j ↦ r.succAbove (π j))
  invFun y :=
    if hy : y = r then Fin.last n
    else (π.symm ((succAboveSubtypeEquiv r).symm ⟨y, hy⟩)).castSucc
  left_inv i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.lastCases_last]
    · simp only [Fin.lastCases_castSucc]
      have hne : r.succAbove (π j) ≠ r := Fin.succAbove_ne r (π j)
      simp only [hne, ↓reduceDIte]
      congr 1
      have hsub : (⟨r.succAbove (π j), hne⟩ : {y : Fin (n + 1) // y ≠ r}) =
          succAboveSubtypeEquiv r (π j) := rfl
      rw [hsub, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv y := by
    by_cases hy : y = r
    · subst hy
      simp [Fin.lastCases_last]
    · simp only [hy, ↓reduceDIte, Fin.lastCases_castSucc, Equiv.apply_symm_apply]
      exact congrArg Subtype.val ((succAboveSubtypeEquiv r).apply_symm_apply ⟨y, hy⟩)

/-- At the newly appended rightmost index `Fin.last n`, `rightInsert π r` takes value `r`. -/
@[simp, grind =] theorem rightInsert_last {n : ℕ} (π : Perm (Fin n)) (r : Fin (n + 1)) :
    rightInsert π r (Fin.last n) = r := by
  simp [rightInsert]

/-- At any prior index `j.castSucc`, `rightInsert π r` equals `r.succAbove (π j)`. -/
@[simp, grind =] theorem rightInsert_castSucc {n : ℕ} (π : Perm (Fin n)) (r : Fin (n + 1))
    (j : Fin n) :
    rightInsert π r j.castSucc = r.succAbove (π j) := by
  simp [rightInsert]

/-- Formula for `Fin.succAbove r k` as a piecewise rank-bumping map: `k.castSucc` when `k < r`,
and `k.succ` when `r ≤ k`. -/
theorem succAbove_val_eq {n : ℕ} (r : Fin (n + 1)) (k : Fin n) :
    (r.succAbove k).val = if k.val < r.val then k.val else k.val + 1 := by
  split_ifs with h
  · have hlt : k.castSucc < r := h
    simp [Fin.succAbove_of_castSucc_lt r k hlt]
  · have hle : r ≤ k.castSucc := by change r.val ≤ k.val; omega
    simp [Fin.succAbove_of_le_castSucc r k hle]

/-- Right insertion preserves the strict relative order of all prior entries. -/
@[grind =] theorem rightInsert_lt_rightInsert_iff {n : ℕ} (π : Perm (Fin n))
    (r : Fin (n + 1)) (i j : Fin n) :
    rightInsert π r i.castSucc < rightInsert π r j.castSucc ↔ π i < π j := by
  rw [rightInsert_castSucc, rightInsert_castSucc, Fin.succAbove_lt_succAbove_iff]

/-- A prior entry `rightInsert π r j.castSucc` lies strictly below the inserted rank `r` iff
`(π j).val < r.val`. -/
@[grind =] theorem rightInsert_lt_last_iff {n : ℕ} (π : Perm (Fin n)) (r : Fin (n + 1))
    (j : Fin n) :
    rightInsert π r j.castSucc < rightInsert π r (Fin.last n) ↔ (π j).val < r.val := by
  rw [rightInsert_castSucc, rightInsert_last, Fin.succAbove_lt_iff_succ_le]
  change (π j).val + 1 ≤ r.val ↔ (π j).val < r.val
  omega

/-- The newly inserted rank `r` lies strictly below a prior entry `rightInsert π r j.castSucc` iff
`r.val ≤ (π j).val`. -/
@[grind =] theorem last_lt_rightInsert_iff {n : ℕ} (π : Perm (Fin n)) (r : Fin (n + 1))
    (j : Fin n) :
    rightInsert π r (Fin.last n) < rightInsert π r j.castSucc ↔ r.val ≤ (π j).val := by
  rw [rightInsert_castSucc, rightInsert_last, Fin.lt_succAbove_iff_le_castSucc]
  rfl

/-- Right insertion `π ↦ rightInsert π r` yields a canonical bijection
`Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1))`. -/
noncomputable def rightInsertStepEquiv (n : ℕ) :
    Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1)) where
  toFun p := rightInsert p.1 p.2
  invFun σ :=
    let r := σ (Fin.last n)
    let f : Fin n → Fin n := fun j ↦
      ((succAboveSubtypeEquiv r).symm ⟨σ j.castSucc, fun h ↦ by
        have heq := σ.injective h
        exact Fin.castSucc_ne_last j heq⟩)
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      have h1 : succAboveSubtypeEquiv r (f i) = succAboveSubtypeEquiv r (f j) :=
        congrArg (succAboveSubtypeEquiv r) hij
      have h2 : (⟨σ i.castSucc, fun h ↦ Fin.castSucc_ne_last i (σ.injective h)⟩ :
          {y : Fin (n + 1) // y ≠ r}) =
          ⟨σ j.castSucc, fun h ↦ Fin.castSucc_ne_last j (σ.injective h)⟩ := by
        simpa [f] using h1
      exact Fin.castSucc_injective n (σ.injective (congrArg Subtype.val h2))
    (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), r)
  left_inv p := by
    rcases p with ⟨π, r⟩
    refine Prod.ext ?_ (by simp)
    ext j
    have hr : rightInsert π r (Fin.last n) = r := rightInsert_last π r
    change ((succAboveSubtypeEquiv (rightInsert π r (Fin.last n))).symm
      ⟨rightInsert π r j.castSucc, _⟩).val = (π j).val
    have hcast : ∀ (r₁ r₂ : Fin (n + 1)), r₁ = r₂ →
        ∀ (y₁ : {y : Fin (n + 1) // y ≠ r₁}) (y₂ : {y : Fin (n + 1) // y ≠ r₂}),
        y₁.1 = y₂.1 → ((succAboveSubtypeEquiv r₁).symm y₁).val =
          ((succAboveSubtypeEquiv r₂).symm y₂).val := by
      rintro r₁ _ rfl ⟨y₁, _⟩ ⟨y₂, _⟩ hy
      dsimp at hy
      subst hy
      rfl
    have heq := hcast (rightInsert π r (Fin.last n)) r hr
      ⟨rightInsert π r j.castSucc, fun h ↦ Fin.castSucc_ne_last j ((rightInsert π r).injective h)⟩
      ⟨r.succAbove (π j), Fin.succAbove_ne r (π j)⟩ (by simp)
    rw [heq]
    have hs : (⟨r.succAbove (π j), Fin.succAbove_ne r (π j)⟩ :
        {y : Fin (n + 1) // y ≠ r}) = succAboveSubtypeEquiv r (π j) := rfl
    rw [hs, Equiv.symm_apply_apply]
  right_inv σ := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp only [rightInsert_castSucc]
      change ((σ (Fin.last n)).succAbove ((Equiv.ofBijective _ _) j)).val = (σ j.castSucc).val
      rw [Equiv.ofBijective_apply]
      rw [← succAboveSubtypeEquiv_apply_val (σ (Fin.last n))]
      exact congrArg (fun z : {y : Fin (n + 1) // y ≠ σ (Fin.last n)} ↦ z.1.val)
        ((succAboveSubtypeEquiv (σ (Fin.last n))).apply_symm_apply _)

@[simp, grind =] theorem rightInsertStepEquiv_apply {n : ℕ} (π : Perm (Fin n)) (r : Fin (n + 1)) :
    rightInsertStepEquiv n (π, r) = rightInsert π r := rfl

theorem rightInsert_injective {n : ℕ} :
    Function.Injective (fun p : Perm (Fin n) × Fin (n + 1) ↦ rightInsert p.1 p.2) :=
  (rightInsertStepEquiv n).injective

end RightInsert

section AvoidanceMonotonicity

/-- If `π : Equiv.Perm (Fin n)` contains `v`, then `rightInsert π r` also contains `v`. -/
theorem containsPattern_of_rightInsert {n : ℕ} {π : Perm (Fin n)} {r : Fin (n + 1)}
    {v : PatternPerm} (h : π.ContainsPattern v) :
    (rightInsert π r).ContainsPattern v := by
  rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding] at h ⊢
  rcases h with ⟨e, hiso⟩
  refine ⟨e.trans (Fin.castLEOrderEmb (Nat.le_succ n)), ?_⟩
  refine (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_
  change rightInsert π r (e a).castSucc < rightInsert π r (e b).castSucc ↔ v.perm a < v.perm b
  rw [rightInsert_lt_rightInsert_iff]
  exact hiso a b

/-- Conversely, if `rightInsert π r` avoids `v`, then `π` avoids `v`. -/
theorem avoidsPattern_of_rightInsert {n : ℕ} {π : Perm (Fin n)} {r : Fin (n + 1)}
    {v : PatternPerm} (h : (rightInsert π r).AvoidsPattern v) :
    π.AvoidsPattern v :=
  fun hc ↦ h (containsPattern_of_rightInsert hc)

end AvoidanceMonotonicity

section LehmerCode

/-- Build a permutation in `Equiv.Perm (Fin n)` iteratively from the empty permutation by applying
right insertions with ranks `(r_0, …, r_{n-1})`, where `r_j : Fin (j.val + 1)` (`lem:lehmer`). -/
def rightInsertSeq : ∀ n : ℕ, (Π j : Fin n, Fin (j.val + 1)) → Perm (Fin n)
  | 0, _ => 1
  | n + 1, rs =>
      rightInsert
        (rightInsertSeq n (fun j ↦ rs j.castSucc))
        (rs (Fin.last n))

@[simp] theorem rightInsertSeq_zero (rs : Π j : Fin 0, Fin (j.val + 1)) :
    rightInsertSeq 0 rs = 1 := rfl

@[simp] theorem rightInsertSeq_succ (n : ℕ) (rs : Π j : Fin (n + 1), Fin (j.val + 1)) :
    rightInsertSeq (n + 1) rs =
      rightInsert (rightInsertSeq n (fun j ↦ rs j.castSucc)) (rs (Fin.last n)) := rfl

/-- Canonical splitting of a Lehmer code tuple `Π j : Fin (n + 1), Fin (j.val + 1)` into
its prefix of length `n` and last rank in `Fin (n + 1)`. -/
def splitLehmerTuple (n : ℕ) :
    (Π j : Fin (n + 1), Fin (j.val + 1)) ≃ (Π j : Fin n, Fin (j.val + 1)) × Fin (n + 1) where
  toFun rs := (fun j ↦ rs j.castSucc, rs (Fin.last n))
  invFun p j := Fin.lastCases p.2 p.1 j
  left_inv rs := by
    funext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
  right_inv p := by
    rcases p with ⟨f, r⟩
    ext <;> simp

/-- **Lemma `lem:lehmer`**: for every `n ≥ 0`, iterated right insertion from the empty
permutation is a bijection from `Π j : Fin n, Fin (j.val + 1)` onto `Equiv.Perm (Fin n)`. -/
noncomputable def rightInsertEquiv : ∀ n : ℕ, (Π j : Fin n, Fin (j.val + 1)) ≃ Perm (Fin n)
  | 0 =>
    { toFun := rightInsertSeq 0
      invFun := fun _ j ↦ Fin.elim0 j
      left_inv := fun _ ↦ funext fun j ↦ Fin.elim0 j
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  | n + 1 =>
    (splitLehmerTuple n).trans
      (((rightInsertEquiv n).prodCongr (Equiv.refl (Fin (n + 1)))).trans (rightInsertStepEquiv n))

@[simp, grind =] theorem rightInsertEquiv_apply :
    ∀ (n : ℕ) (rs : Π j : Fin n, Fin (j.val + 1)),
    rightInsertEquiv n rs = rightInsertSeq n rs
  | 0, _ => rfl
  | n + 1, rs => by
      change rightInsert (rightInsertEquiv n fun j ↦ rs j.castSucc) (rs (Fin.last n)) =
        rightInsert (rightInsertSeq n fun j ↦ rs j.castSucc) (rs (Fin.last n))
      rw [rightInsertEquiv_apply n (fun j ↦ rs j.castSucc)]

/-- Iterated right insertion `rightInsertSeq n` is bijective onto `Equiv.Perm (Fin n)`
(`lem:lehmer`). -/
theorem rightInsertSeq_bijective (n : ℕ) : Function.Bijective (rightInsertSeq n) := by
  have hfn : rightInsertSeq n = rightInsertEquiv n :=
    funext (fun rs ↦ (rightInsertEquiv_apply n rs).symm)
  rw [hfn]
  exact (rightInsertEquiv n).bijective

/-- There are `n!` Lehmer-code right-insertion tuples of length `n`. -/
theorem card_lehmerTuple (n : ℕ) :
    Fintype.card (Π j : Fin n, Fin (j.val + 1)) = n.factorial := by
  rw [Fintype.card_congr (rightInsertEquiv n), Fintype.card_perm, Fintype.card_fin]

/-- Every permutation `σ : Equiv.Perm (Fin n)` is produced by a unique Lehmer-code
right-insertion tuple. -/
theorem existsUnique_rightInsertSeq (n : ℕ) (σ : Perm (Fin n)) :
    ∃! rs : (Π j : Fin n, Fin (j.val + 1)), rightInsertSeq n rs = σ :=
  (rightInsertSeq_bijective n).existsUnique σ

end LehmerCode

section Witnesses

/-- Concrete right-insertion witness: inserting `0`, then `1`, then `0` builds `231` on `Fin 3`. -/
theorem rightInsert_witness_fin3 :
    let π₁ : Perm (Fin 1) := rightInsert (1 : Perm (Fin 0)) 0
    let π₂ : Perm (Fin 2) := rightInsert π₁ 1
    let π₃ : Perm (Fin 3) := rightInsert π₂ 0
    ∀ i : Fin 3, π₃ i = PatternPerm.perm231.perm i := by
  intro π₁ π₂ π₃ i
  apply Fin.ext
  dsimp [π₁, π₂, π₃]
  fin_cases i <;> decide

/-- Concrete distinctness witness: distinct insertion sequences on `Fin 3` produce distinct
permutations (`231 ≠ 123`). -/
theorem rightInsertSeq_witness_ne :
    let rs₁ : Π j : Fin 3, Fin (j.val + 1) := fun j ↦
      if h : j.val = 2 then ⟨0, by omega⟩ else ⟨j.val, by omega⟩
    let rs₂ : Π j : Fin 3, Fin (j.val + 1) := fun j ↦ ⟨j.val, by omega⟩
    rightInsertSeq 3 rs₁ ≠ rightInsertSeq 3 rs₂ := by
  intro rs₁ rs₂ heq
  have h0 : rightInsertSeq 3 rs₁ 0 = rightInsertSeq 3 rs₂ 0 := congrArg (fun σ ↦ σ 0) heq
  have hval : (rightInsertSeq 3 rs₁ 0).val = (rightInsertSeq 3 rs₂ 0).val := congrArg Fin.val h0
  revert hval
  decide

end Witnesses

end Papers.arxiv_2511_06118
