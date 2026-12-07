module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taizo Sadahiro, "A quotient-lifting
   approach to the Hamiltonicity of the cylindrical 5-puzzle graph", arXiv:2507.03926,
   https://arxiv.org/abs/2507.03926v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2507_03926.Defs

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Hamiltonian Cycle in $\mathrm{Cay}(S_5, \{\mathtt{L}, \mathtt{R}, \mathtt{V}\})$ (Lemma 1)

This module formalizes Lemma 1, equations `\eqref{eq:s}`, `\eqref{eq:s'}`,
`\eqref{eq:w}`, and Table 1 of Taizo Sadahiro's
*"A quotient-lifting approach to the Hamiltonicity of the cylindrical 5-puzzle graph"*
(`arXiv:2507.03926v3`, `hamiltonrevise.tex`):

1. **One-line permutation encoding and prefix-product bridges**:
   `Perm5Tuple` encoding `Equiv.Perm (Fin 5)` by its 1-line tuple `(σ 0, σ 1, σ 2, σ 3, σ 4)`
   (as in Tables 1 and 2 of the paper), `PuzzleTuple` encoding `PuzzleGroup`, and linear-time
   left-prefix scan bridges `wordPrefixes_eq_prefixList`, `wordPrefixes_subset_closure`, and
   `nodup_flatten_orbit_mul`.
2. **Symbolic words $s$, $s'$, and $w$ (`\eqref{eq:s}`, `\eqref{eq:s'}`, `\eqref{eq:w}`)**:
   `wordS` of length 12, its perturbation `wordS'` of length 12 obtained by replacing the final
   letter $\mathtt{L}$ with $\mathtt{R}$, `wordSS' = wordS ++ wordS'` of length 24, and the
   5-fold repetition `wordW` of length 120.
3. **Orbit-representative decomposition & Lemma 1**:
   Verification that $g_{24} = \phi_{S_5}(ss') = (1, 5, 2, 3, 4)$ has order 5
   (`orderOf_g24Perm`), unique orbit representatives `orbitRep24 : Equiv.Perm (Fin 5) →
   Equiv.Perm (Fin 5)` fixing $1$ (`0 : Fin 5`) are pairwise distinct across the 24 prefixes
   (`nodup_map_orbitRep24_block24Prefixes`), `wordW` traces a Hamiltonian cycle of length 120 in
   $\mathrm{Cay}(S_5, \{\mathtt{L}, \mathtt{R}, \mathtt{V}\})$ (`lemma_hamS5`,
   `lemma_hamS5_digraph`), and $\{\mathtt{L}, \mathtt{R}, \mathtt{V}\}$ generates $S_5$
   (`closure_genSetS5_eq_top`).

## Main declarations

- `Papers.arxiv_2507_03926.Perm5Tuple`, `Papers.arxiv_2507_03926.permToTuple`,
  `Papers.arxiv_2507_03926.PuzzleTuple`, `Papers.arxiv_2507_03926.puzzleToTuple`
- `Papers.arxiv_2507_03926.wordS`, `Papers.arxiv_2507_03926.wordS'`,
  `Papers.arxiv_2507_03926.wordSS'`, `Papers.arxiv_2507_03926.wordW`
- `Papers.arxiv_2507_03926.g24Perm`, `Papers.arxiv_2507_03926.orderOf_g24Perm`,
  `Papers.arxiv_2507_03926.orbitRep24`,
  `Papers.arxiv_2507_03926.nodup_map_orbitRep24_block24Prefixes`,
  `Papers.arxiv_2507_03926.nodup_orbitRep24`
- `Papers.arxiv_2507_03926.wordProd_wordWPerms`,
  `Papers.arxiv_2507_03926.nodup_dropLast_wordPrefixes_wordWPerms`,
  `Papers.arxiv_2507_03926.lemma_hamS5`, `Papers.arxiv_2507_03926.lemma_hamS5_digraph`,
  `Papers.arxiv_2507_03926.isHamiltonian_mulCayley_genSetS5`,
  `Papers.arxiv_2507_03926.closure_genSetS5_eq_top`
- `Papers.arxiv_2507_03926.wordProd_wordSS'Gens`, `Papers.arxiv_2507_03926.wordProd_wordWGens`

## Source correspondence

- `hamiltonrevise.tex` lines 255–385 (Section 4, Lemma 1
  `\label{lem:hamS5}`, `\eqref{eq:s}`, `\eqref{eq:s'}`, `\eqref{eq:w}`, Table 1 `\label{tab:24}`):
  `wordS`, `wordS'`, `wordSS'`, `wordW`, `g24Perm`, `orderOf_g24Perm`, `orbitRep24`,
  `nodup_map_orbitRep24_block24Prefixes`, `lemma_hamS5`, `lemma_hamS5_digraph`,
  `closure_genSetS5_eq_top`.
- `hamiltonrevise.tex` lines 413–427 (proof of Theorem 1
  $\phi_G(\widehat{ss'})$ and $\phi_G(\hat{w})$): `wordProd_wordSS'Gens`, `wordProd_wordWGens`.

## Formalization notes

In `hamiltonrevise.tex:421-424` (`arXiv:2507.03926v3`, proof of Theorem 1), the
$\mathbb{Z}/3\mathbb{Z}$-components of $\phi_G(\widehat{ss'})$ and $\phi_G(\hat{w})$ are written
as $1$ and $2 \pmod{3}$; because $\hat{\mathtt{L}}$ and $\hat{\mathtt{R}}$ shift by $2$ and $1$
in $\mathbb{Z}/3\mathbb{Z}$, the exact values are $2$ and $1 \pmod{3}$ (`wordProd_wordSS'Gens`,
`wordProd_wordWGens`). See `## Formalization Notes` in `Papers/arxiv_2507_03926/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2507_03926

/-! ### Fast One-Line Tuple Arithmetic for $S_5$ and $G$ -/

/-- One-line tuple `(σ 0, σ 1, σ 2, σ 3, σ 4)` representing `σ : Equiv.Perm (Fin 5)`. -/
abbrev Perm5Tuple := Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5

/-- Extract the 1-line tuple of `σ : Equiv.Perm (Fin 5)`. -/
def permToTuple (σ : Equiv.Perm (Fin 5)) : Perm5Tuple :=
  (σ 0, σ 1, σ 2, σ 3, σ 4)

theorem permToTuple_injective : Function.Injective permToTuple := by
  intro σ τ h
  ext i
  fin_cases i
  · exact congrArg (Fin.val ∘ fun t : Perm5Tuple ↦ t.1) h
  · exact congrArg (Fin.val ∘ fun t : Perm5Tuple ↦ t.2.1) h
  · exact congrArg (Fin.val ∘ fun t : Perm5Tuple ↦ t.2.2.1) h
  · exact congrArg (Fin.val ∘ fun t : Perm5Tuple ↦ t.2.2.2.1) h
  · exact congrArg (Fin.val ∘ fun t : Perm5Tuple ↦ t.2.2.2.2) h

/-- Evaluate a `Perm5Tuple` at `i : Fin 5`. -/
def permTupleEval (t : Perm5Tuple) : Fin 5 → Fin 5
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | 3 => t.2.2.2.1
  | 4 => t.2.2.2.2

@[simp]
lemma permTupleEval_permToTuple (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    permTupleEval (permToTuple σ) i = σ i := by
  fin_cases i <;> rfl

/-- Composition of 1-line tuples `(a * b) i = a (b i)`. -/
def permTupleMul (a b : Perm5Tuple) : Perm5Tuple :=
  (permTupleEval a b.1, permTupleEval a b.2.1, permTupleEval a b.2.2.1,
    permTupleEval a b.2.2.2.1, permTupleEval a b.2.2.2.2)

/-- Natural-number power of a `Perm5Tuple`. -/
def permTuplePow (t : Perm5Tuple) : ℕ → Perm5Tuple
  | 0 => (0, 1, 2, 3, 4)
  | n + 1 => permTupleMul (permTuplePow t n) t

@[simp]
lemma permToTuple_one : permToTuple 1 = (0, 1, 2, 3, 4) := rfl

@[simp]
lemma permToTuple_mul (σ τ : Equiv.Perm (Fin 5)) :
    permToTuple (σ * τ) = permTupleMul (permToTuple σ) (permToTuple τ) := by
  have h : ∀ i : Fin 5, (σ * τ) i = permTupleEval (permToTuple σ) (τ i) := fun i ↦ by
    rw [Equiv.Perm.coe_mul, Function.comp_apply, permTupleEval_permToTuple]
  exact Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (Prod.ext (h 3) (h 4))))

@[simp]
lemma permToTuple_pow (σ : Equiv.Perm (Fin 5)) (n : ℕ) :
    permToTuple (σ ^ n) = permTuplePow (permToTuple σ) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, permToTuple_mul, ih, permTuplePow]

lemma permToTuple_permL : permToTuple permL = (1, 0, 4, 2, 3) := by decide
lemma permToTuple_permR : permToTuple permR = (1, 0, 3, 4, 2) := by decide
lemma permToTuple_permV : permToTuple permV = (3, 4, 2, 0, 1) := by decide

/-- One-line tuple for symbolic `Move` in $S_5$. -/
def Move.toPermTuple : Move → Perm5Tuple
  | .L => (1, 0, 4, 2, 3)
  | .R => (1, 0, 3, 4, 2)
  | .V => (3, 4, 2, 0, 1)

@[simp]
lemma permToTuple_move_toPerm (m : Move) : permToTuple m.toPerm = m.toPermTuple := by
  cases m
  · exact permToTuple_permL
  · exact permToTuple_permR
  · exact permToTuple_permV

/-- Tuple representation of `PuzzleGroup`. -/
abbrev PuzzleTuple := Perm5Tuple × ZMod 2 × ZMod 3

/-- Extract `PuzzleTuple` from `g : PuzzleGroup`. -/
def puzzleToTuple (g : PuzzleGroup) : PuzzleTuple :=
  (permToTuple g.1, Multiplicative.toAdd g.2.1, Multiplicative.toAdd g.2.2)

theorem puzzleToTuple_injective : Function.Injective puzzleToTuple := by
  intro g₁ g₂ h
  refine Prod.ext (permToTuple_injective (congrArg (fun t : PuzzleTuple ↦ t.1) h))
    (Prod.ext (Multiplicative.toAdd.injective (congrArg (fun t : PuzzleTuple ↦ t.2.1) h))
      (Multiplicative.toAdd.injective (congrArg (fun t : PuzzleTuple ↦ t.2.2) h)))

/-- Multiplication on `PuzzleTuple`. -/
def puzzleTupleMul (a b : PuzzleTuple) : PuzzleTuple :=
  (permTupleMul a.1 b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Natural-number power of a `PuzzleTuple`. -/
def puzzleTuplePow (t : PuzzleTuple) : ℕ → PuzzleTuple
  | 0 => ((0, 1, 2, 3, 4), 0, 0)
  | n + 1 => puzzleTupleMul (puzzleTuplePow t n) t

@[simp]
lemma puzzleToTuple_one : puzzleToTuple 1 = ((0, 1, 2, 3, 4), 0, 0) := rfl

@[simp]
lemma puzzleToTuple_mul (g₁ g₂ : PuzzleGroup) :
    puzzleToTuple (g₁ * g₂) = puzzleTupleMul (puzzleToTuple g₁) (puzzleToTuple g₂) := by
  simp [puzzleToTuple, puzzleTupleMul, permToTuple_mul]

@[simp]
lemma puzzleToTuple_pow (g : PuzzleGroup) (n : ℕ) :
    puzzleToTuple (g ^ n) = puzzleTuplePow (puzzleToTuple g) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, puzzleToTuple_mul, ih, puzzleTuplePow]

/-- One-line tuple for symbolic `Move` in `PuzzleGroup`. -/
def Move.toPuzzleTuple : Move → PuzzleTuple
  | .L => ((1, 0, 4, 2, 3), 0, 2)
  | .R => ((1, 0, 3, 4, 2), 0, 1)
  | .V => ((3, 4, 2, 0, 1), 1, 0)

@[simp]
lemma puzzleToTuple_move_toGen (m : Move) : puzzleToTuple m.toGen = m.toPuzzleTuple := by
  cases m
  · exact Prod.ext permToTuple_permL rfl
  · exact Prod.ext permToTuple_permR rfl
  · exact Prod.ext permToTuple_permV rfl

/-! ### Prefix-Product and Orbit-Lift Bridges -/

/-- Structural left-prefix accumulator `[acc, f acc b₁, f (f acc b₁) b₂, ...]`. -/
def prefixList {α β : Type*} (f : α → β → α) : α → List β → List α
  | acc, [] => [acc]
  | acc, b :: bs => acc :: prefixList f (f acc b) bs

@[simp]
lemma prefixList_nil {α β : Type*} (f : α → β → α) (acc : α) :
    prefixList f acc [] = [acc] := rfl

@[simp]
lemma prefixList_cons {α β : Type*} (f : α → β → α) (acc : α) (b : β) (bs : List β) :
    prefixList f acc (b :: bs) = acc :: prefixList f (f acc b) bs := rfl

section PrefixBridge

variable {H : Type*} [Group H]

private lemma prefixList_mul_eq_map (x : H) (w : List H) :
    prefixList (· * ·) x w = (prefixList (· * ·) 1 w).map (x * ·) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    simp only [prefixList_cons, one_mul, List.map_cons, mul_one]
    rw [ih (x * a), ih a, List.map_map]
    congr 1
    ext y
    simp [mul_assoc]

/-- Linear-time structural equivalence `wordPrefixes w = prefixList (· * ·) 1 w`. -/
theorem wordPrefixes_eq_prefixList (w : List H) :
    wordPrefixes w = prefixList (· * ·) 1 w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [wordPrefixes_cons, prefixList_cons, one_mul, ih, prefixList_mul_eq_map a w]

lemma prefixList_getLast? (x : H) (w : List H) :
    (prefixList (· * ·) x w).getLast? = some (x * wordProd w) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    cases w with
    | nil => simp
    | cons b w' =>
      simp only [prefixList_cons, List.getLast?_cons_cons, wordProd_cons] at ih ⊢
      rw [← mul_assoc]
      exact ih (x * a)

lemma wordPrefixes_getLast? (w : List H) :
    (wordPrefixes w).getLast? = some (wordProd w) := by
  rw [wordPrefixes_eq_prefixList, prefixList_getLast?, one_mul]

lemma perm_tail_dropLast_wordPrefixes_of_wordProd_eq_one {w : List H} (hw : wordProd w = 1) :
    (wordPrefixes w).tail.Perm (wordPrefixes w).dropLast := by
  have hlast : (wordPrefixes w).getLast? = some 1 :=
    (wordPrefixes_getLast? w).trans (congrArg some hw)
  cases w with
  | nil => rfl
  | cons a w' =>
    have hne : wordPrefixes (a :: w') ≠ [] := by simp
    have hget : (wordPrefixes (a :: w')).getLast hne = 1 :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
    have hsplit : (wordPrefixes (a :: w')).dropLast ++ [1] = wordPrefixes (a :: w') := by
      rw [← hget]
      exact List.dropLast_append_getLast hne
    have hperm := List.perm_append_singleton (1 : H) (wordPrefixes (a :: w')).dropLast
    rw [hsplit] at hperm
    have hhead : wordPrefixes (a :: w') = 1 :: (wordPrefixes (a :: w')).tail := rfl
    rw [hhead] at hperm
    exact List.Perm.cons_inv hperm

theorem wordPrefixes_append (w₁ w₂ : List H) :
    wordPrefixes (w₁ ++ w₂) =
      (wordPrefixes w₁).dropLast ++ (wordPrefixes w₂).map (wordProd w₁ * ·) := by
  induction w₁ with
  | nil => simp
  | cons a w₁ ih =>
    have hne : (wordPrefixes w₁).map (a * ·) ≠ [] := by
      intro h
      have hl := congrArg List.length h
      simp at hl
    simp only [List.cons_append, wordPrefixes_cons, List.dropLast_cons_of_ne_nil hne,
      List.map_dropLast, ih, List.map_append, List.map_map, Function.comp_def, wordProd_cons,
      mul_assoc]

theorem wordPrefixes_replicate (n : ℕ) (u : List H) :
    (wordPrefixes (List.replicate n u).flatten).dropLast =
      ((List.range n).map fun k ↦
        ((wordPrefixes u).dropLast).map (wordProd u ^ k * ·)).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, wordPrefixes_append]
    have hne : (wordPrefixes (List.replicate n u).flatten).map (wordProd u * ·) ≠ [] := by
      intro h
      have hl := congrArg List.length h
      simp at hl
    rw [List.dropLast_append_of_ne_nil hne, ← List.map_dropLast, ih, List.range_succ_eq_map,
      List.map_cons, List.flatten_cons]
    simp only [pow_zero, one_mul, List.map_id', List.map_map, Function.comp_def,
      List.map_flatten, ← pow_succ', ← mul_assoc]

private lemma eq_of_nodup_map {α β : Type*} {f : α → β} {L : List α} (h : (L.map f).Nodup)
    {x y : α} (hx : x ∈ L) (hy : y ∈ L) (hxy : f x = f y) : x = y := by
  induction L with
  | nil => cases hx
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd (hxy ▸ List.mem_map_of_mem hy) h.1
    · exact absurd (hxy.symm ▸ List.mem_map_of_mem hx) h.1
    · exact ih h.2 hx hy

/-- General orbit-representative criterion for proving distinctness of all `m * L.length` vertices
along an `m`-fold repeated word `u^m` with cyclic monodromy `g = wordProd u` of order `m`. -/
theorem nodup_flatten_orbit_mul {β : Type*} {m : ℕ} (hm : 0 < m) (g : H) (hg_pow : g ^ m = 1)
    (hg_inj : ∀ k₁ < m, ∀ k₂ < m, g ^ k₁ = g ^ k₂ → k₁ = k₂)
    (L : List H) (hL_nodup : L.Nodup) (rep : H → β) (P : β → Prop)
    (hrep_orb : ∀ x ∈ L, ∃ r < m, rep (g ^ r * x) = rep x ∧ P (rep (g ^ r * x)))
    (hrep_uniq : ∀ x ∈ L, ∀ r < m, P (rep (g ^ r * x)) →
      ∀ y ∈ L, ∀ s < m, P (rep (g ^ s * y)) →
        g ^ r * x = g ^ s * y → rep x = rep y)
    (hrep_nodup : (L.map rep).Nodup) :
    ((List.range m).map fun k ↦ L.map (g ^ k * ·)).flatten.Nodup := by
  rw [List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro sub hsub
    rw [List.mem_map] at hsub
    rcases hsub with ⟨k, _, rfl⟩
    exact hL_nodup.map (mul_right_injective (g ^ k))
  · rw [List.pairwise_map]
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    simp only [List.length_range] at hi hj
    simp only [List.getElem_range, List.disjoint_left, List.mem_map, forall_exists_index,
      and_imp]
    rintro _ x₁ hx₁ rfl ⟨x₂, hx₂, heq⟩
    rcases hrep_orb x₁ hx₁ with ⟨r₁, hr₁, _, hPr₁⟩
    have hpow_mod : ∀ a : ℕ, g ^ a = g ^ (a % m) := by
      intro a
      conv_lhs => rw [← Nat.div_add_mod a m, pow_add, pow_mul, hg_pow, one_pow, one_mul]
    let r₂ := (r₁ + (m - i) + j) % m
    have hr₂ : r₂ < m := Nat.mod_lt _ hm
    have horb_eq : g ^ r₁ * x₁ = g ^ r₂ * x₂ := by
      calc g ^ r₁ * x₁
          = g ^ r₁ * (g ^ m * x₁) := by rw [hg_pow, one_mul]
        _ = g ^ r₁ * (g ^ (m - i + i) * x₁) := by
            have hmi : m - i + i = m := Nat.sub_add_cancel (Nat.le_of_lt hi)
            rw [hmi]
        _ = g ^ r₁ * (g ^ (m - i) * (g ^ i * x₁)) := by rw [pow_add, mul_assoc]
        _ = g ^ r₁ * (g ^ (m - i) * (g ^ j * x₂)) := by rw [heq.symm]
        _ = g ^ (r₁ + (m - i) + j) * x₂ := by
            rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
        _ = g ^ r₂ * x₂ := by rw [← hpow_mod]
    have hPr₂ : P (rep (g ^ r₂ * x₂)) := by
      rw [← horb_eq]
      exact hPr₁
    have hrep_eq : rep x₁ = rep x₂ :=
      hrep_uniq x₁ hx₁ r₁ hr₁ hPr₁ x₂ hx₂ r₂ hr₂ hPr₂ horb_eq
    have hx_eq : x₁ = x₂ := eq_of_nodup_map hrep_nodup hx₁ hx₂ hrep_eq
    subst hx_eq
    exact absurd (hg_inj i hi j hj (mul_right_cancel heq.symm)) (Nat.ne_of_lt hij)

/-- Every prefix product of a word `w` with letters in `S` belongs to `Subgroup.closure S`. -/
theorem wordPrefixes_subset_closure {S : Set H} {w : List H} (hw : ∀ a ∈ w, a ∈ S) :
    ∀ x ∈ wordPrefixes w, x ∈ Subgroup.closure S := by
  induction w with
  | nil =>
    intro x hx
    rw [wordPrefixes_nil, List.mem_singleton] at hx
    rw [hx]
    exact Subgroup.one_mem _
  | cons a w ih =>
    intro x hx
    rw [wordPrefixes_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Subgroup.one_mem _
    · rw [List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (hw a List.mem_cons_self))
        (ih (fun b hb ↦ hw b (List.mem_cons_of_mem a hb)) y hy)

end PrefixBridge

/-! ### Words $s$, $s'$, and $w$ (`\eqref{eq:s}`, `\eqref{eq:s'}`, `\eqref{eq:w}`) -/

/-- The 12-move word $s = (\mathtt{V}, \mathtt{L}, \mathtt{V}, \mathtt{R}, \mathtt{V}, \mathtt{L},
\mathtt{V}, \mathtt{R}, \mathtt{V}, \mathtt{R}, \mathtt{V}, \mathtt{L})$. -/
def wordS : List Move :=
  [.V, .L, .V, .R, .V, .L, .V, .R, .V, .R, .V, .L]

lemma wordS_def : wordS = [.V, .L, .V, .R, .V, .L, .V, .R, .V, .R, .V, .L] := rfl

/-- The 12-move perturbed word $s'$ matching $s$ on its first 11 entries and ending with
$\mathtt{R}$. -/
def wordS' : List Move :=
  [.V, .L, .V, .R, .V, .L, .V, .R, .V, .R, .V, .R]

lemma wordS'_def : wordS' = [.V, .L, .V, .R, .V, .L, .V, .R, .V, .R, .V, .R] := rfl

@[simp] lemma length_wordS : wordS.length = 12 := rfl
@[simp] lemma length_wordS' : wordS'.length = 12 := rfl

lemma wordS'_eq_perturbation :
    wordS'.take 11 = wordS.take 11 ∧ wordS'.getLast? = some .R :=
  ⟨rfl, rfl⟩

/-- Concatenation $s \cdot s'$ of length 24. -/
def wordSS' : List Move := wordS ++ wordS'

lemma wordSS'_def : wordSS' = wordS ++ wordS' := rfl

@[simp] lemma length_wordSS' : wordSS'.length = 24 := rfl

/-- The 120-move word $w = (s \cdot s')^5$. -/
def wordW : List Move := (List.replicate 5 wordSS').flatten

lemma wordW_def : wordW = (List.replicate 5 wordSS').flatten := rfl

@[simp] lemma length_wordW : wordW.length = 120 := rfl

/-- Image of `wordSS'` in $S_5$. -/
def wordSS'Perms : List (Equiv.Perm (Fin 5)) := wordSS'.map Move.toPerm

lemma wordSS'Perms_def : wordSS'Perms = wordSS'.map Move.toPerm := rfl

/-- Image of `wordW` in $S_5$. -/
def wordWPerms : List (Equiv.Perm (Fin 5)) := wordW.map Move.toPerm

lemma wordWPerms_def : wordWPerms = wordW.map Move.toPerm := rfl

/-- Image of `wordSS'` in $G$. -/
def wordSS'Gens : List PuzzleGroup := wordSS'.map Move.toGen

lemma wordSS'Gens_def : wordSS'Gens = wordSS'.map Move.toGen := rfl

/-- Image of `wordW` in $G$. -/
def wordWGens : List PuzzleGroup := wordW.map Move.toGen

lemma wordWGens_def : wordWGens = wordW.map Move.toGen := rfl

lemma mem_genSetS5_of_move (m : Move) : m.toPerm ∈ genSetS5 ∧ m.toPerm ≠ 1 := by
  cases m
  · exact ⟨Or.inl rfl, fun h ↦ absurd (congrArg permToTuple h) (by decide)⟩
  · exact ⟨Or.inr (Or.inl rfl), fun h ↦ absurd (congrArg permToTuple h) (by decide)⟩
  · exact ⟨Or.inr (Or.inr rfl), fun h ↦ absurd (congrArg permToTuple h) (by decide)⟩

lemma wordWPerms_mem_genSetS5 (a : Equiv.Perm (Fin 5)) (ha : a ∈ wordWPerms) :
    a ∈ genSetS5 ∧ a ≠ 1 := by
  rw [wordWPerms, List.mem_map] at ha
  rcases ha with ⟨m, _, rfl⟩
  exact mem_genSetS5_of_move m

/-! ### Orbit-Representative Verification (Table 1) -/

lemma permToTuple_wordProd_map (w : List Move) :
    permToTuple (wordProd (w.map Move.toPerm)) =
      (w.map Move.toPermTuple).foldl permTupleMul (0, 1, 2, 3, 4) := by
  have hgen : ∀ (x : Equiv.Perm (Fin 5)) (L : List Move),
      permToTuple (x * wordProd (L.map Move.toPerm)) =
        (L.map Move.toPermTuple).foldl permTupleMul (permToTuple x) := by
    intro x L
    induction L generalizing x with
    | nil => simp
    | cons m L ih =>
      simp only [List.map_cons, wordProd_cons, ← mul_assoc, ih, permToTuple_mul,
        permToTuple_move_toPerm, List.foldl_cons]
  simpa using hgen 1 w

lemma permToTuple_prefixList_map (w : List Move) :
    (prefixList (· * ·) (1 : Equiv.Perm (Fin 5)) (w.map Move.toPerm)).map permToTuple =
      prefixList permTupleMul (0, 1, 2, 3, 4) (w.map Move.toPermTuple) := by
  have hgen : ∀ (x : Equiv.Perm (Fin 5)) (L : List Move),
      (prefixList (· * ·) x (L.map Move.toPerm)).map permToTuple =
        prefixList permTupleMul (permToTuple x) (L.map Move.toPermTuple) := by
    intro x L
    induction L generalizing x with
    | nil => simp
    | cons m L ih =>
      simp only [List.map_cons, prefixList_cons, ih, permToTuple_mul, permToTuple_move_toPerm]
  simpa using hgen 1 w

/-- The 24-step product $g_{24} = \phi_{S_5}(s s') = (1, 5, 2, 3, 4) \in S_5$. -/
def g24Perm : Equiv.Perm (Fin 5) := wordProd wordSS'Perms

lemma g24Perm_def : g24Perm = wordProd wordSS'Perms := rfl

/-- One-line tuple coordinates of `g24Perm`. -/
theorem permToTuple_g24Perm : permToTuple g24Perm = (4, 2, 3, 0, 1) := by
  rw [g24Perm, wordSS'Perms, permToTuple_wordProd_map]
  decide

/-- Explicit $5$-cycle form `g24Perm = c[0, 4, 1, 2, 3]`. -/
theorem g24Perm_eq_cycle : g24Perm = c[0, 4, 1, 2, 3] :=
  permToTuple_injective (permToTuple_g24Perm.trans (by decide))

/-- Fifth power identity `g24Perm ^ 5 = 1`. -/
theorem g24Perm_pow_five : g24Perm ^ 5 = 1 :=
  permToTuple_injective (by rw [permToTuple_pow, permToTuple_g24Perm]; decide)

private lemma g24Perm_pow_inj {k₁ k₂ : ℕ} (hk₁ : k₁ < 5) (hk₂ : k₂ < 5)
    (heq : g24Perm ^ k₁ = g24Perm ^ k₂) : k₁ = k₂ := by
  have ht := congrArg permToTuple heq
  rw [permToTuple_pow, permToTuple_pow, permToTuple_g24Perm] at ht
  interval_cases k₁ <;> interval_cases k₂ <;> first | rfl | exact absurd ht (by decide)

/-- The permutation `g24Perm` has exact order $5$ in $S_5$. -/
theorem orderOf_g24Perm : orderOf g24Perm = 5 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨g24Perm_pow_five, fun m hm hpos hpow ↦ ?_⟩
  have h0 : g24Perm ^ m = g24Perm ^ 0 := by simpa using hpow
  exact absurd (g24Perm_pow_inj hm (by decide) h0) (Nat.ne_of_gt hpos)

/-- Unique orbit representative $\rho \in \langle g_{24} \rangle t$ with first entry `0`,
computed directly in 1-line tuple coordinates. -/
def orbitRep24Tuple (t : Perm5Tuple) : Perm5Tuple :=
  ((List.range 5).map (fun k ↦ permTupleMul (permTuplePow (4, 2, 3, 0, 1) k) t)).find?
    (fun u ↦ u.1 == 0) |>.getD t

/-- Exponent $k \in \{0, 1, 2, 3, 4\}$ such that $g_{24}^k$ maps `a : Fin 5` to `0`. -/
def g24ShiftExp : Fin 5 → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 1
  | 4 => 4

/-- Unique $\langle g_{24} \rangle$-orbit representative $\rho \in \langle g_{24} \rangle \sigma$
fixing `0 : Fin 5` ($1$ in $1$-indexed notation). -/
def orbitRep24 (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 5) :=
  g24Perm ^ g24ShiftExp (σ 0) * σ

/-- `orbitRep24 σ` lies in the left $\langle g_{24} \rangle$-orbit of `σ` and fixes `0`. -/
theorem orbitRep24_spec (σ : Equiv.Perm (Fin 5)) :
    (∃ k < 5, g24Perm ^ k * σ = orbitRep24 σ) ∧ orbitRep24 σ 0 = 0 := by
  refine ⟨⟨g24ShiftExp (σ 0), ?_, rfl⟩, ?_⟩
  · generalize σ 0 = a; fin_cases a <;> decide
  · have h : ∀ a : Fin 5, (c[0, 4, 1, 2, 3] ^ g24ShiftExp a : Equiv.Perm (Fin 5)) a = 0 := by
      decide
    rw [orbitRep24, Equiv.Perm.mul_apply, g24Perm_eq_cycle]
    exact h (σ 0)

/-- Uniqueness of `orbitRep24 σ` in the left $\langle g_{24} \rangle$-orbit of `σ`. -/
theorem orbitRep24_unique (σ : Equiv.Perm (Fin 5)) {k : ℕ} (hk : k < 5)
    (hfix : (g24Perm ^ k * σ) 0 = 0) :
    g24Perm ^ k * σ = orbitRep24 σ := by
  have h1 : ∀ (k : Fin 5) (a : Fin 5),
      (c[0, 4, 1, 2, 3] ^ k.val : Equiv.Perm (Fin 5)) a = 0 → k.val = g24ShiftExp a := by
    decide
  rw [Equiv.Perm.mul_apply, g24Perm_eq_cycle] at hfix
  have hk_eq : k = g24ShiftExp (σ 0) := h1 ⟨k, hk⟩ (σ 0) hfix
  rw [orbitRep24, hk_eq]

private lemma permToTuple_orbitRep24 (σ : Equiv.Perm (Fin 5)) :
    permToTuple (orbitRep24 σ) = orbitRep24Tuple (permToTuple σ) := by
  have h_all : ∀ a : Fin 5, ∀ b c d e : Fin 5,
      permTupleMul (permTuplePow (4, 2, 3, 0, 1) (g24ShiftExp a)) (a, b, c, d, e) =
        orbitRep24Tuple (a, b, c, d, e) := by
    intro a b c d e
    fin_cases a <;> rfl
  rw [orbitRep24, permToTuple_mul, permToTuple_pow, permToTuple_g24Perm]
  exact h_all (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)

/-- The 24 prefixes `(id, g_1, ..., g_{23})` along $s s'$. -/
def block24Prefixes : List (Equiv.Perm (Fin 5)) :=
  (prefixList (· * ·) 1 wordSS'Perms).dropLast

/-- The 24 1-line tuples along $s s'$. -/
def block24Tuples : List Perm5Tuple :=
  (prefixList permTupleMul (0, 1, 2, 3, 4) (wordSS'.map Move.toPermTuple)).dropLast

lemma map_permToTuple_block24Prefixes :
    block24Prefixes.map permToTuple = block24Tuples := by
  rw [block24Prefixes, wordSS'Perms, List.map_dropLast, permToTuple_prefixList_map, block24Tuples]

lemma nodup_block24Prefixes : block24Prefixes.Nodup := by
  refine List.Nodup.of_map permToTuple ?_
  rw [map_permToTuple_block24Prefixes]
  decide

/-- The 24 tuple orbit representatives along $s s'$ are pairwise distinct. -/
theorem nodup_orbitRep24 : (block24Tuples.map orbitRep24Tuple).Nodup := by
  decide

/-- The 24 $\langle g_{24} \rangle$-orbit representatives `orbitRep24` in `Equiv.Perm (Fin 5)`
along $s s'$ are pairwise distinct. -/
theorem nodup_map_orbitRep24_block24Prefixes :
    (block24Prefixes.map orbitRep24).Nodup := by
  refine List.Nodup.of_map permToTuple ?_
  have hmap : (block24Prefixes.map orbitRep24).map permToTuple =
      block24Tuples.map orbitRep24Tuple := by
    rw [List.map_map, ← map_permToTuple_block24Prefixes, List.map_map]
    refine congrArg (List.map · block24Prefixes) ?_
    funext σ
    exact permToTuple_orbitRep24 σ
  rw [hmap]
  exact nodup_orbitRep24

private lemma block24Tuples_orbit_spec :
    (∀ t ∈ block24Tuples, ∃ r < 5,
      orbitRep24Tuple (permTupleMul (permTuplePow (4, 2, 3, 0, 1) r) t) = orbitRep24Tuple t ∧
      (orbitRep24Tuple (permTupleMul (permTuplePow (4, 2, 3, 0, 1) r) t)).1 = 0) ∧
    (∀ t₁ ∈ block24Tuples, ∀ r < 5, ∀ t₂ ∈ block24Tuples, ∀ s < 5,
      permTupleMul (permTuplePow (4, 2, 3, 0, 1) r) t₁ =
        permTupleMul (permTuplePow (4, 2, 3, 0, 1) s) t₂ →
      orbitRep24Tuple t₁ = orbitRep24Tuple t₂) := by
  decide

/-- Product identity $\phi_{S_5}(w) = \mathrm{id} \in S_5$. -/
theorem wordProd_wordWPerms : wordProd wordWPerms = 1 := by
  have hw : wordWPerms = (List.replicate 5 wordSS'Perms).flatten := rfl
  rw [hw, wordProd_def, List.prod_flatten, List.map_replicate, List.prod_replicate]
  exact g24Perm_pow_five

/-- All 120 vertices `(id, g_1, ..., g_{119})` visited before closing the cycle in $S_5$ are
pairwise distinct (`Nodup`), and the cycle closes at $g_{120} = \mathrm{id}$. -/
theorem nodup_dropLast_wordPrefixes_wordWPerms :
    (wordPrefixes wordWPerms).dropLast.Nodup := by
  have hw : wordWPerms = (List.replicate 5 wordSS'Perms).flatten := rfl
  rw [hw, wordPrefixes_replicate]
  have hblk : (wordPrefixes wordSS'Perms).dropLast = block24Prefixes := by
    rw [wordPrefixes_eq_prefixList]; rfl
  rw [hblk]
  obtain ⟨horb, huniq⟩ := block24Tuples_orbit_spec
  refine nodup_flatten_orbit_mul (by decide) g24Perm g24Perm_pow_five
    (fun _ h₁ _ h₂ ↦ g24Perm_pow_inj h₁ h₂) block24Prefixes nodup_block24Prefixes
    (fun σ ↦ orbitRep24Tuple (permToTuple σ)) (fun t ↦ t.1 = 0) ?_ ?_ ?_
  · intro σ hσ
    have ht : permToTuple σ ∈ block24Tuples :=
      map_permToTuple_block24Prefixes ▸ List.mem_map_of_mem hσ
    rcases horb _ ht with ⟨r, hr, h1, h2⟩
    refine ⟨r, hr, ?_, ?_⟩
    · rw [permToTuple_mul, permToTuple_pow, permToTuple_g24Perm]; exact h1
    · rw [permToTuple_mul, permToTuple_pow, permToTuple_g24Perm]; exact h2
  · intro σ hσ r hr _ τ hτ s hs _ heq
    have hts : permToTuple σ ∈ block24Tuples :=
      map_permToTuple_block24Prefixes ▸ List.mem_map_of_mem hσ
    have htt : permToTuple τ ∈ block24Tuples :=
      map_permToTuple_block24Prefixes ▸ List.mem_map_of_mem hτ
    have ht_eq := congrArg permToTuple heq
    rw [permToTuple_mul, permToTuple_pow, permToTuple_g24Perm,
      permToTuple_mul, permToTuple_pow, permToTuple_g24Perm] at ht_eq
    exact huniq _ hts r hr _ htt s hs ht_eq
  · have hmap : block24Prefixes.map (fun σ ↦ orbitRep24Tuple (permToTuple σ)) =
        block24Tuples.map orbitRep24Tuple := by
      rw [← map_permToTuple_block24Prefixes, List.map_map]; rfl
    rw [hmap]
    exact nodup_orbitRep24

/-- Length of the 120-element simple prefix list `(wordPrefixes wordWPerms).dropLast`. -/
theorem length_dropLast_wordPrefixes_wordWPerms :
    (wordPrefixes wordWPerms).dropLast.length = 120 := by
  rw [List.length_dropLast, length_wordPrefixes]
  rfl

/-! ### Lemma 1 -/

/-- The 120-step closed walk in `SimpleGraph.mulCayley genSetS5` generated by `wordW`. -/
def walkWInS5 :
    (SimpleGraph.mulCayley genSetS5).Walk (1 : Equiv.Perm (Fin 5)) 1 :=
  (mulCayleyWalkOfWord 1 wordWPerms wordWPerms_mem_genSetS5).copy rfl
    (by rw [one_mul, wordProd_wordWPerms])

@[simp]
lemma length_walkWInS5 : walkWInS5.length = 120 := by
  rw [walkWInS5, SimpleGraph.Walk.length_copy, length_mulCayleyWalkOfWord]
  rfl

lemma support_walkWInS5 :
    walkWInS5.support = wordPrefixes wordWPerms := by
  simp [walkWInS5, support_mulCayleyWalkOfWord]

lemma nodup_tail_support_walkWInS5 :
    walkWInS5.support.tail.Nodup := by
  rw [support_walkWInS5]
  exact (perm_tail_dropLast_wordPrefixes_of_wordProd_eq_one wordProd_wordWPerms).nodup_iff.mpr
    nodup_dropLast_wordPrefixes_wordWPerms

private lemma walk_length_eq_zero_of_nil {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (h : p.Nil) : p.length = 0 := by
  cases h
  rfl

/-- The 120-step walk `walkWInS5` generated by $w = (s \cdot s')^5$ is a Hamiltonian cycle in
`SimpleGraph.mulCayley genSetS5`. -/
theorem lemma_hamS5 : walkWInS5.IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp⟩
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ (by
      intro hnil
      have hlen := walk_length_eq_zero_of_nil hnil
      simp at hlen)]
    exact nodup_tail_support_walkWInS5
  · simp only [length_walkWInS5, Fintype.card_perm, Fintype.card_fin]
    decide

/-- The Cayley graph `SimpleGraph.mulCayley genSetS5` on $S_5$ is Hamiltonian. -/
theorem isHamiltonian_mulCayley_genSetS5 :
    (SimpleGraph.mulCayley genSetS5).IsHamiltonian :=
  lemma_hamS5.isHamiltonian

/-- The subset `genSetS5 = {permL, permR, permV}` generates the symmetric group $S_5$. -/
theorem closure_genSetS5_eq_top : Subgroup.closure genSetS5 = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  have hmem : σ ∈ walkWInS5.support := lemma_hamS5.mem_support σ
  rw [support_walkWInS5] at hmem
  exact wordPrefixes_subset_closure (fun a ha ↦ (wordWPerms_mem_genSetS5 a ha).1) σ hmem

/-- Directed Cayley graph formulation: `wordPrefixes wordWPerms` is a 120-step closed directed walk
in `Digraph.cayley (Equiv.Perm (Fin 5)) genSetS5` whose first 120 vertices are pairwise distinct
and exhaust $S_5$. -/
theorem lemma_hamS5_digraph :
    IsDigraphCayleyWalk genSetS5 (wordPrefixes wordWPerms) ∧
      (wordPrefixes wordWPerms).head? = some 1 ∧
      (wordPrefixes wordWPerms).getLast? = some 1 ∧
      (wordPrefixes wordWPerms).dropLast.Nodup ∧
      ∀ σ : Equiv.Perm (Fin 5), σ ∈ (wordPrefixes wordWPerms).dropLast := by
  refine ⟨by simpa using (isDigraphCayleyWalk_wordPrefixes 1 wordWPerms
    (fun a ha ↦ (wordWPerms_mem_genSetS5 a ha).1)), ?_, ?_,
    nodup_dropLast_wordPrefixes_wordWPerms, ?_⟩
  · have hw : wordWPerms = Move.V.toPerm :: wordW.tail.map Move.toPerm := rfl
    rw [hw, wordPrefixes_cons, List.head?_cons]
  · rw [wordPrefixes_getLast?, wordProd_wordWPerms]
  · intro σ
    have hmem : σ ∈ walkWInS5.support := lemma_hamS5.mem_support σ
    rw [support_walkWInS5] at hmem
    have hsplit : wordPrefixes wordWPerms = (wordPrefixes wordWPerms).dropLast ++ [1] := by
      have hlast : (wordPrefixes wordWPerms).getLast? = some 1 := by
        rw [wordPrefixes_getLast?, wordProd_wordWPerms]
      have hne : wordPrefixes wordWPerms ≠ [] := by intro h; simp [h] at hlast
      have hdl := List.dropLast_append_getLast hne
      have hget : (wordPrefixes wordWPerms).getLast hne = 1 :=
        Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
      rw [hget] at hdl
      exact hdl.symm
    rw [hsplit, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h | rfl
    · exact h
    · have hw : wordWPerms = Move.V.toPerm :: wordW.tail.map Move.toPerm := rfl
      have hne' : (wordPrefixes (wordW.tail.map Move.toPerm)).map (Move.V.toPerm * ·) ≠ [] := by
        intro h
        have hl := congrArg List.length h
        simp at hl
      rw [hw, wordPrefixes_cons, List.dropLast_cons_of_ne_nil hne']
      exact List.mem_cons_self

/-! ### Lifted Group Products in $G$ (`\label{thm:path}` prerequisites) -/

lemma puzzleToTuple_wordProd_map (w : List Move) :
    puzzleToTuple (wordProd (w.map Move.toGen)) =
      (w.map Move.toPuzzleTuple).foldl puzzleTupleMul ((0, 1, 2, 3, 4), 0, 0) := by
  have hgen : ∀ (x : PuzzleGroup) (L : List Move),
      puzzleToTuple (x * wordProd (L.map Move.toGen)) =
        (L.map Move.toPuzzleTuple).foldl puzzleTupleMul (puzzleToTuple x) := by
    intro x L
    induction L generalizing x with
    | nil => simp
    | cons m L ih =>
      simp only [List.map_cons, wordProd_cons, ← mul_assoc, ih, puzzleToTuple_mul,
        puzzleToTuple_move_toGen, List.foldl_cons]
  simpa using hgen 1 w

/-- Product identity $\phi_G(\widehat{s s'}) = (g_{24}, 0, 2) \in G$. -/
theorem wordProd_wordSS'Gens :
    wordProd wordSS'Gens = (g24Perm, Multiplicative.ofAdd 0, Multiplicative.ofAdd 2) := by
  apply puzzleToTuple_injective
  rw [wordSS'Gens, puzzleToTuple_wordProd_map, puzzleToTuple, permToTuple_g24Perm]
  change (wordSS'.map Move.toPuzzleTuple).foldl puzzleTupleMul ((0, 1, 2, 3, 4), 0, 0) =
    ((4, 2, 3, 0, 1), 0, 2)
  decide

/-- Product identity $\phi_G(\hat{w}) = (\mathrm{id}, 0, 1) \in G$. -/
theorem wordProd_wordWGens :
    wordProd wordWGens = (1, Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) := by
  have hw : wordWGens = (List.replicate 5 wordSS'Gens).flatten := rfl
  rw [hw, wordProd_def, List.prod_flatten, List.map_replicate, List.prod_replicate,
    ← wordProd_def, wordProd_wordSS'Gens]
  refine Prod.ext g24Perm_pow_five (Prod.ext ?_ ?_) <;> decide

end Papers.arxiv_2507_03926
