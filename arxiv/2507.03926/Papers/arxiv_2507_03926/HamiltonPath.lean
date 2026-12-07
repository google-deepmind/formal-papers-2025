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

public import Papers.arxiv_2507_03926.HamiltonS5

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Explicit 719-Step Hamiltonian Path in $\mathrm{puz}(\Gamma_{2,3})$ (Theorem 1)

This module formalizes Theorem 1 of Taizo Sadahiro's
*"A quotient-lifting approach to the Hamiltonicity of the cylindrical 5-puzzle graph"*
(`arXiv:2507.03926v3`, `hamiltonrevise.tex`, Section 4,
lines 388–493):

1. **Two-cycle cover $C_0, C_1$ of length 360 (`hamiltonrevise.tex` lines 428–461)**:
   `wordD` ($d = w^3$), `baseA0 = (\mathrm{id}, 0, 0)`, `baseA1 = (\mathrm{id}, 1, 0)`, closed
   walks `cycleC0Walk` and `cycleC1Walk` of length 360 in
   $\mathrm{Cay}(G, \{\hat{\mathtt{L}}, \hat{\mathtt{R}}, \hat{\mathtt{V}}\})$, proofs that both
   are simple cycles (`isCycle_cycleC0Walk`, `isCycle_cycleC1Walk`) with disjoint vertex sets
   (`disjoint_cycleC0_cycleC1`) partitioning all 720 elements of $G$
   (`mem_cycleC0Verts_or_cycleC1Verts`).
2. **Spliced 719-move Hamiltonian path (`hamiltonrevise.tex` lines 388–410, 462–493)**:
   Rotated 12-move words `wordT` and `wordT'`, the 719-move word `wordV` obtained by deleting the
   last letter from $(ss')^{14} \cdot ss \cdot (tt')^{15}$, and proofs that `wordV` traces a
   Hamiltonian path in `SimpleGraph.mulCayley genSetG` (`thm_path_mulCayley`), in
   `puzGraph cylindricalGrid2x3 0` (`thm_path_puzGraph`), and in `Digraph.cayley PuzzleGroup
   genSetG` (`thm_path_digraph`).

## Main declarations

- `Papers.arxiv_2507_03926.wordT`, `Papers.arxiv_2507_03926.wordT'`,
  `Papers.arxiv_2507_03926.wordTT'`, `Papers.arxiv_2507_03926.wordV`,
  `Papers.arxiv_2507_03926.wordVGens`, `Papers.arxiv_2507_03926.wordD`,
  `Papers.arxiv_2507_03926.wordDGens`
- `Papers.arxiv_2507_03926.baseA0`, `Papers.arxiv_2507_03926.baseA1`,
  `Papers.arxiv_2507_03926.cycleC0Walk`, `Papers.arxiv_2507_03926.cycleC1Walk`,
  `Papers.arxiv_2507_03926.isCycle_cycleC0Walk`, `Papers.arxiv_2507_03926.isCycle_cycleC1Walk`,
  `Papers.arxiv_2507_03926.nodup_cycleC0`, `Papers.arxiv_2507_03926.disjoint_cycleC0_cycleC1`,
  `Papers.arxiv_2507_03926.mem_cycleC0Verts_or_cycleC1Verts`
- `Papers.arxiv_2507_03926.thm_path_mulCayley`, `Papers.arxiv_2507_03926.thm_path_puzGraph`,
  `Papers.arxiv_2507_03926.thm_path_digraph`

## Source correspondence

- `hamiltonrevise.tex` lines 388–493 (Section 4, Theorem 1
  `\label{thm:path}`): `wordT`, `wordT'`, `wordV`, `isCycle_cycleC0Walk`, `isCycle_cycleC1Walk`,
  `disjoint_cycleC0_cycleC1`, `mem_cycleC0Verts_or_cycleC1Verts`, `thm_path_mulCayley`,
  `thm_path_puzGraph`, `thm_path_digraph`.

## Formalization notes

Theorem 1 itself holds verbatim. Inside its proof prose (`arXiv:2507.03926v3`),
`hamiltonrevise.tex:421-424` swaps the $\mathbb{Z}/3\mathbb{Z}$-components $2$ and $1 \pmod{3}$,
lines `445,448` write $C_1, C_2$ for $C_0, C_1$, and `hamiltonrevise.tex:472` writes
$(12453, 0, 1) = (g_1, 0, 1)$ whereas $12453 = \rho_1$ in Table 1 (`hamiltonrevise.tex:302`).
See `## Formalization Notes` in `Papers/arxiv_2507_03926/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2507_03926

lemma mem_genSetG_of_move (m : Move) : m.toGen ∈ genSetG ∧ m.toGen ≠ 1 := by
  cases m
  · exact ⟨Or.inl rfl, fun h ↦ absurd (congrArg puzzleToTuple h) (by decide)⟩
  · exact ⟨Or.inr (Or.inl rfl), fun h ↦ absurd (congrArg puzzleToTuple h) (by decide)⟩
  · exact ⟨Or.inr (Or.inr rfl), fun h ↦ absurd (congrArg puzzleToTuple h) (by decide)⟩

lemma map_toGen_mem_genSetG (w : List Move) (a : PuzzleGroup) (ha : a ∈ w.map Move.toGen) :
    a ∈ genSetG ∧ a ≠ 1 := by
  rw [List.mem_map] at ha
  rcases ha with ⟨m, _, rfl⟩
  exact mem_genSetG_of_move m

/-! ### Two-Cycle Cover and Spliced Hamiltonian Path -/

/-- Rotated 12-move word $t = (\mathtt{L}, \mathtt{V}, \mathtt{R}, \mathtt{V}, \mathtt{L},
\mathtt{V}, \mathtt{R}, \mathtt{V}, \mathtt{R}, \mathtt{V}, \mathtt{L}, \mathtt{V})$. -/
def wordT : List Move :=
  [.L, .V, .R, .V, .L, .V, .R, .V, .R, .V, .L, .V]

lemma wordT_def : wordT = [.L, .V, .R, .V, .L, .V, .R, .V, .R, .V, .L, .V] := rfl

/-- Rotated 12-move word $t' = (\mathtt{L}, \mathtt{V}, \mathtt{R}, \mathtt{V}, \mathtt{L},
\mathtt{V}, \mathtt{R}, \mathtt{V}, \mathtt{R}, \mathtt{V}, \mathtt{R}, \mathtt{V})$. -/
def wordT' : List Move :=
  [.L, .V, .R, .V, .L, .V, .R, .V, .R, .V, .R, .V]

lemma wordT'_def : wordT' = [.L, .V, .R, .V, .L, .V, .R, .V, .R, .V, .R, .V] := rfl

@[simp] lemma length_wordT : wordT.length = 12 := rfl
@[simp] lemma length_wordT' : wordT'.length = 12 := rfl

/-- Concatenation $t \cdot t'$ of length 24. -/
def wordTT' : List Move := wordT ++ wordT'

lemma wordTT'_def : wordTT' = wordT ++ wordT' := rfl

@[simp] lemma length_wordTT' : wordTT'.length = 24 := rfl

/-- The 720-move word $(s s')^{14} \cdot s s \cdot (t t')^{15}$ before dropping its last move. -/
def wordVFull : List Move :=
  (List.replicate 14 wordSS').flatten ++ wordS ++ wordS ++ (List.replicate 15 wordTT').flatten

lemma wordVFull_def : wordVFull =
    (List.replicate 14 wordSS').flatten ++ wordS ++ wordS ++ (List.replicate 15 wordTT').flatten :=
  rfl

@[simp] lemma length_wordVFull : wordVFull.length = 720 := by
  simp [wordVFull]

/-- The 719-move word $v$ obtained by deleting the last letter from
$(s s')^{14} \cdot s s \cdot (t t')^{15}$. -/
def wordV : List Move := wordVFull.dropLast

lemma wordV_def : wordV = wordVFull.dropLast := rfl

@[simp] lemma length_wordV : wordV.length = 719 := by
  simp [wordV]

/-- Image of `wordV` in `PuzzleGroup`. -/
def wordVGens : List PuzzleGroup := wordV.map Move.toGen

lemma wordVGens_def : wordVGens = wordV.map Move.toGen := rfl

lemma wordVGens_mem_genSetG (a : PuzzleGroup) (ha : a ∈ wordVGens) :
    a ∈ genSetG ∧ a ≠ 1 :=
  map_toGen_mem_genSetG wordV a ha

/-- The 360-move word $d = w^3$ tracing each component of the 2-cycle cover of $G$. -/
def wordD : List Move := (List.replicate 3 wordW).flatten

lemma wordD_def : wordD = (List.replicate 3 wordW).flatten := rfl

/-- Image of `wordD` in `PuzzleGroup`. -/
def wordDGens : List PuzzleGroup := wordD.map Move.toGen

lemma wordDGens_def : wordDGens = wordD.map Move.toGen := rfl

lemma wordDGens_mem_genSetG (a : PuzzleGroup) (ha : a ∈ wordDGens) :
    a ∈ genSetG ∧ a ≠ 1 :=
  map_toGen_mem_genSetG wordD a ha

private lemma flatten_replicate_mul {α : Type*} (a b : ℕ) (u : List α) :
    (List.replicate a (List.replicate b u).flatten).flatten =
      (List.replicate (a * b) u).flatten := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm,
      List.replicate_add, List.flatten_append]

lemma wordD_eq_replicate15 : wordD = (List.replicate 15 wordSS').flatten :=
  flatten_replicate_mul 3 5 wordSS'

lemma wordDGens_eq_replicate15 : wordDGens = (List.replicate 15 wordSS'Gens).flatten := by
  rw [wordDGens, wordD_eq_replicate15, List.map_flatten, List.map_replicate, wordSS'Gens_def]

/-- First basepoint $a_0 = (\mathrm{id}, 0, 0) \in G$ of the 2-cycle cover $C_0, C_1$. -/
def baseA0 : PuzzleGroup := (1, Multiplicative.ofAdd 0, Multiplicative.ofAdd 0)

/-- Second basepoint $a_1 = (\mathrm{id}, 1, 0) \in G$ of the 2-cycle cover $C_0, C_1$. -/
def baseA1 : PuzzleGroup := (1, Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)

/-- The 360 vertices $(a_0, a_0 q_1, \dots, a_0 q_{359})$ of the cycle $C_0$. -/
def cycleC0Verts : List PuzzleGroup := (wordPrefixes wordDGens).dropLast

/-- The 360 vertices $(a_1, a_1 q_1, \dots, a_1 q_{359})$ of the cycle $C_1$. -/
def cycleC1Verts : List PuzzleGroup := cycleC0Verts.map (baseA1 * ·)

private lemma wordDGens_eq_replicate3 : wordDGens = (List.replicate 3 wordWGens).flatten := by
  rw [wordDGens, wordD, List.map_flatten, List.map_replicate, wordWGens_def]

lemma wordProd_wordDGens : wordProd wordDGens = 1 := by
  rw [wordDGens_eq_replicate3, wordProd_def, List.prod_flatten, List.map_replicate,
    List.prod_replicate, ← wordProd_def, wordProd_wordWGens]
  refine Prod.ext (one_pow 3) (Prod.ext ?_ ?_) <;> decide

private lemma fst_wordPrefixes_wordWGens :
    ((wordPrefixes wordWGens).dropLast).map Prod.fst = (wordPrefixes wordWPerms).dropLast := by
  have hgen : ∀ (x : PuzzleGroup) (L : List Move),
      (wordPrefixes (L.map Move.toGen)).map (fun g ↦ (x * g).1) =
        (wordPrefixes (L.map Move.toPerm)).map (fun σ ↦ x.1 * σ) := by
    intro x L
    induction L generalizing x with
    | nil => simp
    | cons m L ih =>
      simp only [List.map_cons, wordPrefixes_cons, mul_one, List.map_map, Function.comp_def]
      congr 1
      have hm : (x * m.toGen).1 = x.1 * m.toPerm := by
        cases m <;> rfl
      have h1 := ih (x * m.toGen)
      simp only [Prod.fst_mul, hm, mul_assoc] at h1 ⊢
      exact h1
  have h1 := hgen 1 wordW
  simp only [Prod.fst_one, one_mul, List.map_id'] at h1
  rw [wordWGens_def, wordWPerms_def, List.map_dropLast, h1]

private lemma wordProd_wordWGens_pow_fst (k : ℕ) : ((wordProd wordWGens ^ k).1) = 1 := by
  rw [wordProd_wordWGens]
  simp

private lemma wordProd_wordWGens_pow_z2 (k : ℕ) :
    (wordProd wordWGens ^ k).2.1 = Multiplicative.ofAdd 0 := by
  rw [wordProd_wordWGens]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Prod.snd_mul, Prod.fst_mul, ih]
    decide

private lemma wordProd_wordWGens_pow_z3 (k : ℕ) :
    (wordProd wordWGens ^ k).2.2 = Multiplicative.ofAdd (k : ZMod 3) := by
  rw [wordProd_wordWGens]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Prod.snd_mul, Prod.snd_mul, ih]
    simp only [Nat.cast_add, Nat.cast_one, ofAdd_add]

private lemma fst_injective_on_wordPrefixes_wordWGens :
    ∀ x ∈ (wordPrefixes wordWGens).dropLast, ∀ y ∈ (wordPrefixes wordWGens).dropLast,
      x.1 = y.1 → x = y := by
  have hnodup : (((wordPrefixes wordWGens).dropLast).map Prod.fst).Nodup := by
    rw [fst_wordPrefixes_wordWGens]
    exact nodup_dropLast_wordPrefixes_wordWPerms
  intro x hx y hy hxy
  generalize hL : (wordPrefixes wordWGens).dropLast = L at hnodup hx hy
  clear hL
  induction L generalizing x y with
  | nil => cases hx
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd (hxy ▸ List.mem_map_of_mem hy) hnodup.1
    · exact absurd (hxy.symm ▸ List.mem_map_of_mem hx) hnodup.1
    · exact ih x y hxy hnodup.2 hx hy

/-- The 360 vertices of $C_0$ are pairwise distinct (`Nodup`). -/
theorem nodup_cycleC0 : cycleC0Verts.Nodup := by
  rw [cycleC0Verts, wordDGens_eq_replicate3, wordPrefixes_replicate]
  have hpow3 : wordProd wordWGens ^ 3 = 1 := by
    have hprod3 : wordProd (List.replicate 3 wordWGens).flatten = wordProd wordWGens ^ 3 := by
      rw [wordProd_def, List.prod_flatten, List.map_replicate, List.prod_replicate, ← wordProd_def]
    rw [← hprod3, ← wordDGens_eq_replicate3]
    exact wordProd_wordDGens
  have hinj3 : ∀ k₁ < 3, ∀ k₂ < 3, wordProd wordWGens ^ k₁ = wordProd wordWGens ^ k₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hz := congrArg (fun g : PuzzleGroup ↦ Multiplicative.toAdd g.2.2) heq
    rw [wordProd_wordWGens_pow_z3, wordProd_wordWGens_pow_z3, toAdd_ofAdd, toAdd_ofAdd] at hz
    interval_cases k₁ <;> interval_cases k₂ <;> first | rfl | exact absurd hz (by decide)
  have hL_nodup : (wordPrefixes wordWGens).dropLast.Nodup :=
    List.Nodup.of_map Prod.fst (fst_wordPrefixes_wordWGens ▸ nodup_dropLast_wordPrefixes_wordWPerms)
  refine nodup_flatten_orbit_mul (by decide) (wordProd wordWGens) hpow3 hinj3
    (wordPrefixes wordWGens).dropLast hL_nodup (fun g ↦ g.1) (fun _ ↦ True) ?_ ?_ ?_
  · intro x _
    refine ⟨0, by decide, ?_, trivial⟩
    rw [pow_zero, one_mul]
  · intro x hx r _ _ y hy s _ _ heq
    have hfst := congrArg Prod.fst heq
    simp only [Prod.fst_mul, wordProd_wordWGens_pow_fst, one_mul] at hfst
    exact congrArg Prod.fst (fst_injective_on_wordPrefixes_wordWGens x hx y hy hfst)
  · rw [fst_wordPrefixes_wordWGens]
    exact nodup_dropLast_wordPrefixes_wordWPerms

/-- The two 360-cycles $C_0$ and $C_1$ have disjoint vertex sets (`Disjoint`). -/
theorem disjoint_cycleC0_cycleC1 : List.Disjoint cycleC0Verts cycleC1Verts := by
  rw [cycleC1Verts, cycleC0Verts, wordDGens_eq_replicate3, wordPrefixes_replicate]
  rw [List.disjoint_left]
  intro y hy1 hy2
  rw [List.mem_flatten] at hy1
  rcases hy1 with ⟨l₁, hl₁, hy1_l⟩
  rw [List.mem_map] at hl₁
  rcases hl₁ with ⟨k₁, _, hl₁_eq⟩
  subst hl₁_eq
  rw [List.mem_map] at hy1_l
  rcases hy1_l with ⟨x₁, hx₁, rfl⟩
  rw [List.mem_map] at hy2
  rcases hy2 with ⟨z, hz2, heq⟩
  rw [List.mem_flatten] at hz2
  rcases hz2 with ⟨l₂, hl₂, hz2_l⟩
  rw [List.mem_map] at hl₂
  rcases hl₂ with ⟨k₂, _, hl₂_eq⟩
  subst hl₂_eq
  rw [List.mem_map] at hz2_l
  rcases hz2_l with ⟨x₂, hx₂, rfl⟩
  have hfst := congrArg Prod.fst heq
  simp only [baseA1, Prod.fst_mul, wordProd_wordWGens_pow_fst, one_mul] at hfst
  have hx_eq : x₁ = x₂ := fst_injective_on_wordPrefixes_wordWGens x₁ hx₁ x₂ hx₂ hfst.symm
  subst hx_eq
  have hz2' := congrArg (fun g : PuzzleGroup ↦ Multiplicative.toAdd g.2.1) heq
  simp only [baseA1, Prod.snd_mul, Prod.fst_mul, wordProd_wordWGens_pow_z2] at hz2'
  simp at hz2'

@[simp]
lemma length_cycleC0Verts : cycleC0Verts.length = 360 := by
  rw [cycleC0Verts, List.length_dropLast, length_wordPrefixes, wordDGens, List.length_map,
    wordD, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, length_wordW]

@[simp]
lemma length_cycleC1Verts : cycleC1Verts.length = 360 := by
  rw [cycleC1Verts, List.length_map, length_cycleC0Verts]

/-- Closed walk of length 360 at `baseA0` tracing the first component $C_0$ of the 2-cycle cover. -/
def cycleC0Walk : (SimpleGraph.mulCayley genSetG).Walk baseA0 baseA0 :=
  (mulCayleyWalkOfWord baseA0 wordDGens wordDGens_mem_genSetG).copy rfl
    (by rw [wordProd_wordDGens, mul_one])

/-- Closed walk of length 360 at `baseA1` tracing the second component $C_1$ of the 2-cycle
cover. -/
def cycleC1Walk : (SimpleGraph.mulCayley genSetG).Walk baseA1 baseA1 :=
  (mulCayleyWalkOfWord baseA1 wordDGens wordDGens_mem_genSetG).copy rfl
    (by rw [wordProd_wordDGens, mul_one])

private lemma walk_length_eq_zero_of_nil {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (h : p.Nil) : p.length = 0 := by
  cases h
  rfl

/-- `cycleC0Walk` is a simple cycle of length 360 in `SimpleGraph.mulCayley genSetG`. -/
theorem isCycle_cycleC0Walk : cycleC0Walk.IsCycle ∧ cycleC0Walk.length = 360 := by
  have hlen : cycleC0Walk.length = 360 := by
    rw [cycleC0Walk, SimpleGraph.Walk.length_copy, length_mulCayleyWalkOfWord, wordDGens,
      List.length_map, wordD, List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul, length_wordW]
  refine ⟨?_, hlen⟩
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by omega⟩
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ (by
    intro hnil; have h0 := walk_length_eq_zero_of_nil hnil; omega)]
  rw [cycleC0Walk, SimpleGraph.Walk.support_copy, support_mulCayleyWalkOfWord, ← List.map_tail]
  exact ((perm_tail_dropLast_wordPrefixes_of_wordProd_eq_one wordProd_wordDGens).nodup_iff.mpr
    nodup_cycleC0).map (mul_right_injective baseA0)

/-- `cycleC1Walk` is a simple cycle of length 360 in `SimpleGraph.mulCayley genSetG`. -/
theorem isCycle_cycleC1Walk : cycleC1Walk.IsCycle ∧ cycleC1Walk.length = 360 := by
  have hlen : cycleC1Walk.length = 360 := by
    rw [cycleC1Walk, SimpleGraph.Walk.length_copy, length_mulCayleyWalkOfWord, wordDGens,
      List.length_map, wordD, List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul, length_wordW]
  refine ⟨?_, hlen⟩
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by omega⟩
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ (by
    intro hnil; have h0 := walk_length_eq_zero_of_nil hnil; omega)]
  rw [cycleC1Walk, SimpleGraph.Walk.support_copy, support_mulCayleyWalkOfWord, ← List.map_tail]
  exact ((perm_tail_dropLast_wordPrefixes_of_wordProd_eq_one wordProd_wordDGens).nodup_iff.mpr
    nodup_cycleC0).map (mul_right_injective baseA1)

private lemma dropLast_append_singleton_eq {α : Type*} (L : List α) (a : α) :
    (L ++ [a]).dropLast = L := by
  simp

private lemma dropLast_wordPrefixes_append_singleton {H : Type*} [Group H]
    (u : List H) (a : H) :
    (wordPrefixes (u ++ [a])).dropLast = wordPrefixes u := by
  rw [wordPrefixes_append]
  have h1 : (wordPrefixes [a]).map (wordProd u * ·) = [wordProd u] ++ [wordProd u * a] := by
    simp
  rw [h1, ← List.append_assoc, dropLast_append_singleton_eq]
  have hne : wordPrefixes u ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp at hl
  have hget : (wordPrefixes u).getLast hne = wordProd u :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans (wordPrefixes_getLast? u))
  rw [← hget]
  exact List.dropLast_append_getLast hne

private lemma dropLast_append_of_ne_nil' {α : Type*} (A B : List α) (hB : B ≠ []) :
    (A ++ B).dropLast = A ++ B.dropLast :=
  List.dropLast_append_of_ne_nil hB

private lemma shift_replicate_flatten {α : Type*} (a : α) (M : List α) :
    ∀ n : ℕ, a :: (List.replicate (n + 1) (M ++ [a])).flatten =
      (List.replicate (n + 1) (a :: M)).flatten ++ [a]
  | 0 => by simp
  | n + 1 => by
    calc a :: (List.replicate (n + 2) (M ++ [a])).flatten
        = (a :: M) ++ (a :: (List.replicate (n + 1) (M ++ [a])).flatten) := by
            simp [List.replicate_succ, List.cons_append, List.append_assoc]
      _ = (a :: M) ++ ((List.replicate (n + 1) (a :: M)).flatten ++ [a]) := by
            rw [shift_replicate_flatten a M n]
      _ = (List.replicate (n + 2) (a :: M)).flatten ++ [a] := by
            simp [List.replicate_succ, List.append_assoc]

private lemma wordD_eq_cons_V :
    wordD = Move.V :: ((List.replicate 15 wordTT').flatten).dropLast := by
  have ht15_ne : (List.replicate 15 wordTT').flatten ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp at hl
  have hss_tt : wordSS' = Move.V :: wordTT'.dropLast := rfl
  have htt_snoc : wordTT' = wordTT'.dropLast ++ [Move.V] := rfl
  have hsh := shift_replicate_flatten Move.V wordTT'.dropLast 14
  have hrep1 : (List.replicate 15 (wordTT'.dropLast ++ [Move.V])).flatten =
      (List.replicate 15 wordTT').flatten :=
    congrArg (fun u ↦ (List.replicate 15 u).flatten) htt_snoc.symm
  have hrep2 : (List.replicate 15 (Move.V :: wordTT'.dropLast)).flatten = wordD := by
    rw [wordD_eq_replicate15]
    exact congrArg (fun u ↦ (List.replicate 15 u).flatten) hss_tt.symm
  rw [hrep1, hrep2] at hsh
  have hdrop := congrArg List.dropLast hsh
  rw [List.dropLast_cons_of_ne_nil ht15_ne, dropLast_append_singleton_eq] at hdrop
  exact hdrop.symm

private lemma wordD_eq_snoc_R :
    wordD = ((List.replicate 14 wordSS').flatten ++ wordS ++ wordS.dropLast) ++ [Move.R] := by
  have hS'_split : wordS' = wordS.dropLast ++ [Move.R] := rfl
  have hss_eq : wordSS' = wordS ++ wordS' := rfl
  have h15 : (List.replicate 15 wordSS').flatten =
      (List.replicate (14 + 1) wordSS').flatten := rfl
  rw [wordD_eq_replicate15, h15, List.replicate_succ',
    List.flatten_append, List.flatten_singleton, hss_eq, hS'_split]
  simp only [List.append_assoc]

private lemma perm_shift11_cycleC0 :
    (cycleC0Verts.map (wordProd wordSS'Gens ^ 11 * ·)).Perm cycleC0Verts := by
  have hpow15 : wordProd wordSS'Gens ^ 15 = 1 := by
    have hprod15 :
        wordProd (List.replicate 15 wordSS'Gens).flatten = wordProd wordSS'Gens ^ 15 := by
      rw [wordProd_def, List.prod_flatten, List.map_replicate, List.prod_replicate, ← wordProd_def]
    rw [← hprod15, ← wordDGens_eq_replicate15]
    exact wordProd_wordDGens
  rw [cycleC0Verts, wordDGens_eq_replicate15, wordPrefixes_replicate]
  have hmap_flat :
      (((List.range 15).map fun k ↦
        ((wordPrefixes wordSS'Gens).dropLast).map (wordProd wordSS'Gens ^ k * ·)).flatten).map
          (wordProd wordSS'Gens ^ 11 * ·) =
        ((List.range 15).map fun k ↦
          ((wordPrefixes wordSS'Gens).dropLast).map
            (wordProd wordSS'Gens ^ ((k + 11) % 15) * ·)).flatten := by
    rw [List.map_flatten, List.map_map]
    refine congrArg List.flatten (congrArg (List.map · (List.range 15)) ?_)
    funext k
    simp only [Function.comp_def, List.map_map, ← mul_assoc, ← pow_add]
    refine congrArg (List.map · ((wordPrefixes wordSS'Gens).dropLast)) ?_
    funext y
    have hmod : ∀ a : ℕ, wordProd wordSS'Gens ^ a = wordProd wordSS'Gens ^ (a % 15) := by
      intro a
      conv_lhs =>
        rw [← Nat.div_add_mod a 15, pow_add, pow_mul, hpow15, one_pow, one_mul]
    rw [Nat.add_comm 11 k, hmod (k + 11)]
  rw [hmap_flat]
  have hperm15 : ((List.range 15).map (fun k ↦ (k + 11) % 15)).Perm (List.range 15) := by
    decide
  have hperm_blocks := hperm15.map (fun k ↦
    ((wordPrefixes wordSS'Gens).dropLast).map (wordProd wordSS'Gens ^ k * ·))
  rw [List.map_map] at hperm_blocks
  exact hperm_blocks.flatten

private lemma perm_wordPrefixes_wordVGens :
    (wordPrefixes wordVGens).Perm (cycleC0Verts ++ cycleC1Verts) := by
  let p360 : List Move :=
    (List.replicate 14 wordSS').flatten ++ wordS ++ wordS
  let t15drop : List Move := ((List.replicate 15 wordTT').flatten).dropLast
  have ht15_ne : (List.replicate 15 wordTT').flatten ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp at hl
  have hv_eq : wordV = p360 ++ t15drop := by
    rw [wordV, wordVFull]
    exact dropLast_append_of_ne_nil' p360 _ ht15_ne
  have hS_split : wordS = wordS.dropLast ++ [Move.L] := rfl
  have hp360_split : p360 = ((List.replicate 14 wordSS').flatten ++ wordS ++ wordS.dropLast) ++
      [Move.L] := by
    dsimp only [p360]
    conv_lhs => rhs; rw [hS_split]
    simp only [List.append_assoc]
  have hD_split : wordD = ((List.replicate 14 wordSS').flatten ++ wordS ++ wordS.dropLast) ++
      [Move.R] := wordD_eq_snoc_R
  have hp360_drop : p360.dropLast = wordD.dropLast := by
    rw [hp360_split, hD_split, dropLast_append_singleton_eq, dropLast_append_singleton_eq]
  have hp360_eq : p360 = wordD.dropLast ++ [Move.L] := by
    have hdrop_eq :
        p360.dropLast = (List.replicate 14 wordSS').flatten ++ wordS ++ wordS.dropLast := by
      rw [hp360_split, dropLast_append_singleton_eq]
    rw [← hp360_drop, hdrop_eq]
    exact hp360_split
  have hD_rot : wordD = Move.V :: t15drop := wordD_eq_cons_V
  have hmap_p360 : p360.map Move.toGen = wordD.dropLast.map Move.toGen ++ [genL] := by
    have h := congrArg (List.map Move.toGen) hp360_eq
    conv_rhs at h => rw [List.map_append, List.map_singleton]
    exact h
  have hmap_D : wordD.map Move.toGen = wordD.dropLast.map Move.toGen ++ [genR] := by
    have hD_eq : wordD = wordD.dropLast ++ [Move.R] := by
      rw [hD_split, dropLast_append_singleton_eq]
    have h := congrArg (List.map Move.toGen) hD_eq
    conv_rhs at h => rw [List.map_append, List.map_singleton]
    exact h
  have hprod_p360 : wordProd (p360.map Move.toGen) = genL ^ 2 := by
    have h1 : wordProd (wordD.dropLast.map Move.toGen) * genR = 1 := by
      rw [← wordProd_wordDGens, wordDGens, hmap_D, wordProd_append, wordProd_cons, wordProd_nil,
        mul_one]
    have hRL : genR * genL = 1 := by
      rw [← inv_genL, inv_mul_cancel]
    have hdrop : wordProd (wordD.dropLast.map Move.toGen) = genL := by
      calc wordProd (wordD.dropLast.map Move.toGen)
          = wordProd (wordD.dropLast.map Move.toGen) * (genR * genL) := by
              rw [hRL, mul_one]
        _ = (wordProd (wordD.dropLast.map Move.toGen) * genR) * genL := by rw [mul_assoc]
        _ = genL := by rw [h1, one_mul]
    calc wordProd (p360.map Move.toGen)
        = wordProd (wordD.dropLast.map Move.toGen ++ [genL]) := by rw [hmap_p360]
      _ = wordProd (wordD.dropLast.map Move.toGen) * genL := by
            rw [wordProd_append, wordProd_cons, wordProd_nil, mul_one]
      _ = genL ^ 2 := by rw [hdrop, sq]
  have hfirst : (wordPrefixes (p360.map Move.toGen)).dropLast = cycleC0Verts := by
    have hDG : wordDGens = wordD.dropLast.map Move.toGen ++ [genR] := hmap_D
    rw [hmap_p360, dropLast_wordPrefixes_append_singleton, cycleC0Verts, hDG,
      dropLast_wordPrefixes_append_singleton]
  have hsecond :
      (wordPrefixes (t15drop.map Move.toGen)).map (genL ^ 2 * ·) =
        (wordPrefixes wordDGens).tail.map ((genL ^ 2 * genV) * ·) := by
    have h1 : wordDGens = genV :: t15drop.map Move.toGen := by
      have h := congrArg (List.map Move.toGen) hD_rot
      rw [List.map_cons, Move.toGen_V] at h
      exact h
    have hVV : genV * genV = 1 := by
      nth_rw 1 [← inv_genV]
      exact inv_mul_cancel genV
    rw [h1, wordPrefixes_cons, List.tail_cons, List.map_map]
    refine congrArg (List.map · (wordPrefixes (t15drop.map Move.toGen))) ?_
    funext x
    simp only [Function.comp_apply]
    rw [← mul_assoc (genL ^ 2 * genV), mul_assoc (genL ^ 2) genV genV, hVV, mul_one]
  have hsplice : genL ^ 2 * genV = baseA1 * (wordProd wordSS'Gens) ^ 11 := by
    apply puzzleToTuple_injective
    have hL : puzzleToTuple genL = ((1, 0, 4, 2, 3), 0, 2) := by
      rw [← Move.toGen_L]; exact puzzleToTuple_move_toGen .L
    have hV : puzzleToTuple genV = ((3, 4, 2, 0, 1), 1, 0) := by
      rw [← Move.toGen_V]; exact puzzleToTuple_move_toGen .V
    have hA1 : puzzleToTuple baseA1 = ((0, 1, 2, 3, 4), 1, 0) :=
      Prod.ext permToTuple_one rfl
    have hG24 : puzzleToTuple (g24Perm, Multiplicative.ofAdd 0, Multiplicative.ofAdd 2) =
        ((4, 2, 3, 0, 1), 0, 2) := Prod.ext permToTuple_g24Perm rfl
    have h11 : (wordProd wordSS'Gens) ^ 11 =
        ((wordProd wordSS'Gens) ^ 5) ^ 2 * wordProd wordSS'Gens := by
      rw [← pow_mul, ← pow_succ]
    have h5 : puzzleTuplePow ((4, 2, 3, 0, 1), 0, 2) 5 = ((0, 1, 2, 3, 4), 0, 1) := by decide
    rw [h11, puzzleToTuple_mul, puzzleToTuple_pow, puzzleToTuple_mul, puzzleToTuple_mul,
      puzzleToTuple_pow, puzzleToTuple_pow, wordProd_wordSS'Gens, hL, hV, hA1, hG24, h5]
    decide
  have htail_perm : (wordPrefixes wordDGens).tail.Perm cycleC0Verts :=
    perm_tail_dropLast_wordPrefixes_of_wordProd_eq_one wordProd_wordDGens
  have hC1_perm :
      ((wordPrefixes wordDGens).tail.map ((genL ^ 2 * genV) * ·)).Perm cycleC1Verts := by
    rw [hsplice, cycleC1Verts]
    have hp1 := htail_perm.map ((baseA1 * wordProd wordSS'Gens ^ 11) * ·)
    have hcomp :
        cycleC0Verts.map ((baseA1 * wordProd wordSS'Gens ^ 11) * ·) =
          (cycleC0Verts.map (wordProd wordSS'Gens ^ 11 * ·)).map (baseA1 * ·) := by
      rw [List.map_map]
      refine congrArg (List.map · cycleC0Verts) ?_
      funext y
      simp only [Function.comp_apply, mul_assoc]
    rw [hcomp] at hp1
    exact hp1.trans (perm_shift11_cycleC0.map (baseA1 * ·))
  rw [wordVGens, hv_eq, List.map_append, wordPrefixes_append, hprod_p360, hfirst, hsecond]
  exact List.Perm.append_left cycleC0Verts hC1_perm

/-- The 719-move word `wordV` traces a Hamiltonian path starting at `1` in
`SimpleGraph.mulCayley genSetG`. -/
theorem thm_path_mulCayley :
    (mulCayleyWalkOfWord 1 wordVGens wordVGens_mem_genSetG).IsHamiltonian := by
  rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, support_mulCayleyWalkOfWord]
    simp only [one_mul, List.map_id']
    refine perm_wordPrefixes_wordVGens.nodup_iff.mpr (List.nodup_append.mpr ⟨nodup_cycleC0,
      nodup_cycleC0.map (mul_right_injective baseA1), ?_⟩)
    intro x hx y hy heq
    subst heq
    exact disjoint_cycleC0_cycleC1 hx hy
  · rw [length_mulCayleyWalkOfWord, wordVGens, List.length_map, length_wordV, card_puzzleGroup]

/-- Every element of `PuzzleGroup` belongs to `cycleC0Verts` or `cycleC1Verts`, confirming that
$C_0$ and $C_1$ partition all 720 states of the puzzle. -/
theorem mem_cycleC0Verts_or_cycleC1Verts (g : PuzzleGroup) :
    g ∈ cycleC0Verts ∨ g ∈ cycleC1Verts := by
  have hmem := thm_path_mulCayley.mem_support g
  simp only [support_mulCayleyWalkOfWord, one_mul, List.map_id'] at hmem
  exact List.mem_append.mp (perm_wordPrefixes_wordVGens.mem_iff.mp hmem)

/-- The cylindrical 5-puzzle state graph `puzGraph cylindricalGrid2x3 0` admits an explicit
719-step Hamiltonian path traced by `wordV`. -/
theorem thm_path_puzGraph :
    ((mulCayleyWalkOfWord 1 wordVGens wordVGens_mem_genSetG).map
      puzGraphIsoMulCayley.symm.toHom).IsHamiltonian :=
  (SimpleGraph.Walk.isHamiltonian_map puzGraphIsoMulCayley.symm.bijective).mpr thm_path_mulCayley

/-- Directed Cayley graph formulation of the 719-step Hamiltonian path: `wordPrefixes wordVGens`
forms a simple directed walk in `Digraph.cayley PuzzleGroup genSetG` visiting every element of
`PuzzleGroup` exactly once. -/
theorem thm_path_digraph :
    IsDigraphCayleyWalk genSetG (wordPrefixes wordVGens) ∧
      (wordPrefixes wordVGens).Nodup ∧
      ∀ g : PuzzleGroup, g ∈ wordPrefixes wordVGens := by
  have hsupp : (mulCayleyWalkOfWord 1 wordVGens wordVGens_mem_genSetG).support =
      wordPrefixes wordVGens := by
    simp [support_mulCayleyWalkOfWord]
  refine ⟨by simpa using (isDigraphCayleyWalk_wordPrefixes 1 wordVGens
    (fun a ha ↦ (wordVGens_mem_genSetG a ha).1)), ?_, ?_⟩
  · rw [← hsupp, ← SimpleGraph.Walk.isPath_def]
    exact thm_path_mulCayley.isPath
  · intro g
    rw [← hsupp]
    exact thm_path_mulCayley.mem_support g

end Papers.arxiv_2507_03926
