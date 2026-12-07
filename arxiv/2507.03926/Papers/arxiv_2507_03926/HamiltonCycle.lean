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

public import Papers.arxiv_2507_03926.HamiltonPath

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Explicit 720-Step Hamiltonian Cycle in $\mathrm{puz}(\Gamma_{2,3})$ (Theorem 2 & Table 2)

This module formalizes Theorem 2 and Table 2 of
Taizo Sadahiro's *"A quotient-lifting approach to the Hamiltonicity of the cylindrical 5-puzzle
graph"* (`arXiv:2507.03926v3`, `hamiltonrevise.tex`, Section 4,
lines 495–593):

1. **48-move word $c$, monodromy $g_{48}$ of order 15, and orbit representatives
   (`hamiltonrevise.tex` lines 500–590, Table 2 `\label{tab:large}`)**:
   `wordC` of length 48, `wordC15 = c^{15}` of length 720, `g48Gen = (35214, 0, 1) \in G` of
   exact order 15 (`orderOf_g48Gen`), canonical group-level orbit representative
   `orbitRep48 : PuzzleGroup → PuzzleGroup` characterized uniquely by $\sigma(1) = 1$ and $y = 0$
   (`orbitRep48_spec`, `orbitRep48_unique`), and pairwise distinctness of all 48 orbit
   representatives (`nodup_map_orbitRep48_block48Prefixes`, `nodup_orbitRep48`).
2. **Theorem 2 and global reachability consequences**:
   `thm_cycle_mulCayley`, `thm_cycle_puzGraph`, `isHamiltonian_puzGraph_cylindricalGrid2x3`,
   `thm_cycle_digraph`, generation `closure_genSetG_eq_top`, connectivity
   `connected_puzGraph_cylindricalGrid2x3`, and full legal-move reachability
   `forall_slidingReachable_cylindricalGrid2x3` across all $720$ configurations.
3. **Non-Hamiltonicity of $c$ in $S_5$ (`hamiltonrevise.tex` lines 509–510)**:
   `not_hamiltonian_in_S5_of_wordC` (no repetition $c^k$ traces a Hamiltonian cycle in
   $\mathrm{Cay}(S_5, \{\mathtt{L}, \mathtt{R}, \mathtt{V}\})$) and `not_nodup_wordC_in_S5`
   ($c$ already revisits states in $S_5$, e.g. at steps $9$ and $20$).

## Main declarations

- `Papers.arxiv_2507_03926.wordC`, `Papers.arxiv_2507_03926.wordC15`,
  `Papers.arxiv_2507_03926.wordCGens`, `Papers.arxiv_2507_03926.wordC15Gens`
- `Papers.arxiv_2507_03926.g48Gen`, `Papers.arxiv_2507_03926.orderOf_g48Gen`,
  `Papers.arxiv_2507_03926.orbitRep48`, `Papers.arxiv_2507_03926.orbitRep48_spec`,
  `Papers.arxiv_2507_03926.orbitRep48_unique`,
  `Papers.arxiv_2507_03926.nodup_map_orbitRep48_block48Prefixes`,
  `Papers.arxiv_2507_03926.nodup_orbitRep48`
- `Papers.arxiv_2507_03926.walkC15InG`, `Papers.arxiv_2507_03926.thm_cycle_mulCayley`,
  `Papers.arxiv_2507_03926.thm_cycle_puzGraph`,
  `Papers.arxiv_2507_03926.isHamiltonian_puzGraph_cylindricalGrid2x3`,
  `Papers.arxiv_2507_03926.thm_cycle_digraph`
- `Papers.arxiv_2507_03926.closure_genSetG_eq_top`,
  `Papers.arxiv_2507_03926.connected_puzGraph_cylindricalGrid2x3`,
  `Papers.arxiv_2507_03926.forall_slidingReachable_cylindricalGrid2x3`
- `Papers.arxiv_2507_03926.not_hamiltonian_in_S5_of_wordC`,
  `Papers.arxiv_2507_03926.not_nodup_wordC_in_S5`

## Source correspondence

- `hamiltonrevise.tex` lines 177–189 (Section 3, reachability of
  all $720$ positions in $G$): `closure_genSetG_eq_top`, `connected_puzGraph_cylindricalGrid2x3`,
  `forall_slidingReachable_cylindricalGrid2x3`.
- `hamiltonrevise.tex` lines 495–593 (Section 4, Theorem 2
  `\label{thm:cycle}` and Table 2 `\label{tab:large}`): `wordC`, `wordC15`, `g48Gen`,
  `orderOf_g48Gen`, `orbitRep48`, `nodup_map_orbitRep48_block48Prefixes`, `thm_cycle_mulCayley`,
  `thm_cycle_puzGraph`, `not_hamiltonian_in_S5_of_wordC`, `not_nodup_wordC_in_S5`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_03926

/-! ### The 48-Move Word $c$, Monodromy $g_{48}$, and Orbit Representatives -/

/-- The 48-move word $c$ whose 15-fold repetition traces a Hamiltonian cycle in
$\mathrm{puz}(\Gamma_{2,3})$. -/
def wordC : List Move :=
  [ .R, .V, .L, .V, .R, .V, .L, .V, .R, .R, .R, .V,
    .L, .V, .R, .V, .R, .V, .L, .V, .L, .V, .R, .V,
    .L, .V, .L, .L, .V, .R, .V, .R, .V, .L, .L, .L,
    .V, .L, .V, .R, .R, .R, .V, .R, .V, .R, .V, .R ]

lemma wordC_def : wordC =
  [ .R, .V, .L, .V, .R, .V, .L, .V, .R, .R, .R, .V,
    .L, .V, .R, .V, .R, .V, .L, .V, .L, .V, .R, .V,
    .L, .V, .L, .L, .V, .R, .V, .R, .V, .L, .L, .L,
    .V, .L, .V, .R, .R, .R, .V, .R, .V, .R, .V, .R ] := rfl

@[simp] lemma length_wordC : wordC.length = 48 := rfl

/-- The 720-move 15-fold repetition $c^{15}$. -/
def wordC15 : List Move := (List.replicate 15 wordC).flatten

lemma wordC15_def : wordC15 = (List.replicate 15 wordC).flatten := rfl

@[simp] lemma length_wordC15 : wordC15.length = 720 := by
  simp [wordC15]

/-- Image of `wordC` in `PuzzleGroup`. -/
def wordCGens : List PuzzleGroup := wordC.map Move.toGen

lemma wordCGens_def : wordCGens = wordC.map Move.toGen := rfl

@[simp] lemma length_wordCGens : wordCGens.length = 48 := by
  rw [wordCGens, List.length_map, length_wordC]

/-- Image of `wordC15` in `PuzzleGroup`. -/
def wordC15Gens : List PuzzleGroup := wordC15.map Move.toGen

lemma wordC15Gens_def : wordC15Gens = wordC15.map Move.toGen := rfl

@[simp] lemma length_wordC15Gens : wordC15Gens.length = 720 := by
  rw [wordC15Gens, List.length_map, length_wordC15]

lemma wordC15Gens_mem_genSetG (a : PuzzleGroup) (ha : a ∈ wordC15Gens) :
    a ∈ genSetG ∧ a ≠ 1 :=
  map_toGen_mem_genSetG wordC15 a ha

lemma wordC15Gens_eq_replicate15 : wordC15Gens = (List.replicate 15 wordCGens).flatten := by
  rw [wordC15Gens, wordC15, List.map_flatten, List.map_replicate, wordCGens]

/-- The 48-step product $g_{48} = \phi_G(\hat{c}) = (35214, 0, 1) \in G$. -/
def g48Gen : PuzzleGroup := wordProd wordCGens

lemma g48Gen_def : g48Gen = wordProd wordCGens := rfl

/-- Tuple coordinates of `g48Gen`. -/
theorem puzzleToTuple_g48Gen : puzzleToTuple g48Gen = ((2, 4, 1, 0, 3), 0, 1) := by
  rw [g48Gen, wordCGens, puzzleToTuple_wordProd_map]
  decide

/-- Explicit cycle-and-offset form `g48Gen = (c[0, 2, 1, 4, 3], ofAdd 0, ofAdd 1)`. -/
theorem g48Gen_eq :
    g48Gen = (c[0, 2, 1, 4, 3], Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) := by
  apply puzzleToTuple_injective
  rw [puzzleToTuple_g48Gen]
  decide

/-- Fifteenth power identity `g48Gen ^ 15 = 1`. -/
theorem g48Gen_pow_fifteen : g48Gen ^ 15 = 1 := by
  apply puzzleToTuple_injective
  rw [puzzleToTuple_pow, puzzleToTuple_g48Gen, puzzleToTuple_one]
  decide

lemma g48Gen_pow_inj {k₁ k₂ : ℕ} (hk₁ : k₁ < 15) (hk₂ : k₂ < 15)
    (heq : g48Gen ^ k₁ = g48Gen ^ k₂) : k₁ = k₂ := by
  have ht := congrArg puzzleToTuple heq
  rw [puzzleToTuple_pow, puzzleToTuple_pow, puzzleToTuple_g48Gen] at ht
  interval_cases k₁ <;> interval_cases k₂ <;> first | rfl | exact absurd ht (by decide)

/-- `g48Gen` has exact order $15$ in `PuzzleGroup`. -/
theorem orderOf_g48Gen : orderOf g48Gen = 15 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨g48Gen_pow_fifteen, fun m hm hpos hpow ↦ ?_⟩
  have h0 : g48Gen ^ m = g48Gen ^ 0 := by simpa using hpow
  exact absurd (g48Gen_pow_inj hm (by decide) h0) (Nat.ne_of_gt hpos)

/-- Unique exponent $k \in \{0, \dots, 14\}$ such that $g_{48}^k$ sends `(a, y) : Fin 5 × ZMod 3`
to `(0, 0)`. -/
def g48ShiftExp (a : Fin 5) (y : ZMod 3) : ℕ :=
  let r5 : ℕ := match a with | 0 => 0 | 3 => 1 | 4 => 2 | 1 => 3 | 2 => 4
  let r3 : ℕ := match y.val with | 0 => 0 | 1 => 2 | _ => 1
  (6 * r5 + 10 * r3) % 15

/-- Unique $\langle g_{48} \rangle$-orbit representative $\rho = (\sigma, x, y) \in
\langle g_{48} \rangle g$ satisfying $\sigma(0) = 0$ ($\sigma(1) = 1$ in $1$-indexed notation)
and $y = 0$. -/
def orbitRep48 (g : PuzzleGroup) : PuzzleGroup :=
  g48Gen ^ g48ShiftExp (g.1 0) (Multiplicative.toAdd g.2.2) * g

private lemma g48Gen_pow_fst_zero (k : ℕ) (g : PuzzleGroup) :
    (g48Gen ^ k * g).1 0 = permTupleEval (permTuplePow (2, 4, 1, 0, 3) k) (g.1 0) := by
  rw [g48Gen_eq]
  have hf : (((c[0, 2, 1, 4, 3], Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) :
      PuzzleGroup) ^ k * g).1 = c[0, 2, 1, 4, 3] ^ k * g.1 := by
    rw [Prod.fst_mul]; congr 1
  rw [hf]
  have ht := congrArg (fun u : Perm5Tuple ↦ u.1) (permToTuple_mul (c[0, 2, 1, 4, 3] ^ k) g.1)
  have hc : permToTuple c[0, 2, 1, 4, 3] = (2, 4, 1, 0, 3) := by decide
  rw [permToTuple_pow, hc] at ht
  exact ht

private lemma g48Gen_pow_z3 (k : ℕ) (g : PuzzleGroup) :
    Multiplicative.toAdd (g48Gen ^ k * g).2.2 = (k : ZMod 3) + Multiplicative.toAdd g.2.2 := by
  have hk : ∀ m : ℕ, (puzzleTuplePow ((2, 4, 1, 0, 3), (0 : ZMod 2), (1 : ZMod 3)) m).2.2 =
      (m : ZMod 3) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change (puzzleTuplePow ((2, 4, 1, 0, 3), 0, 1) m).2.2 + 1 = ((m + 1 : ℕ) : ZMod 3)
      rw [ih, Nat.cast_add, Nat.cast_one]
  have ht := congrArg (fun u : PuzzleTuple ↦ u.2.2) (puzzleToTuple_mul (g48Gen ^ k) g)
  rw [puzzleToTuple_pow, puzzleToTuple_g48Gen] at ht
  have h1 : (puzzleToTuple (g48Gen ^ k * g)).2.2 = Multiplicative.toAdd (g48Gen ^ k * g).2.2 := rfl
  have h2 : (puzzleTupleMul (puzzleTuplePow ((2, 4, 1, 0, 3), 0, 1) k) (puzzleToTuple g)).2.2 =
      (puzzleTuplePow ((2, 4, 1, 0, 3), 0, 1) k).2.2 + Multiplicative.toAdd g.2.2 := rfl
  rw [h1, h2, hk] at ht
  exact ht

/-- `orbitRep48 g` lies in the left $\langle g_{48} \rangle$-orbit of `g` and satisfies
`(orbitRep48 g).1 0 = 0` and `(orbitRep48 g).2.2 = 1` (`0` in additive `ZMod 3`). -/
theorem orbitRep48_spec (g : PuzzleGroup) :
    (∃ k < 15, g48Gen ^ k * g = orbitRep48 g) ∧
      (orbitRep48 g).1 0 = 0 ∧ Multiplicative.toAdd (orbitRep48 g).2.2 = 0 := by
  have hall : ∀ (a : Fin 5) (y : ZMod 3),
      g48ShiftExp a y < 15 ∧
      permTupleEval (permTuplePow (2, 4, 1, 0, 3) (g48ShiftExp a y)) a = 0 ∧
      ((g48ShiftExp a y : ZMod 3) + y) = 0 := by
    decide
  obtain ⟨hlt, h1, h2⟩ := hall (g.1 0) (Multiplicative.toAdd g.2.2)
  refine ⟨⟨_, hlt, rfl⟩, ?_, ?_⟩
  · rw [orbitRep48, g48Gen_pow_fst_zero]; exact h1
  · rw [orbitRep48, g48Gen_pow_z3]; exact h2

/-- Uniqueness of `orbitRep48 g` among the 15 elements of $\langle g_{48} \rangle g$. -/
theorem orbitRep48_unique (g : PuzzleGroup) {k : ℕ} (hk : k < 15)
    (h1 : (g48Gen ^ k * g).1 0 = 0)
    (h2 : Multiplicative.toAdd (g48Gen ^ k * g).2.2 = 0) :
    g48Gen ^ k * g = orbitRep48 g := by
  have huniq : ∀ (k : Fin 15) (a : Fin 5) (y : ZMod 3),
      permTupleEval (permTuplePow (2, 4, 1, 0, 3) k.val) a = 0 →
      ((k.val : ZMod 3) + y) = 0 → k.val = g48ShiftExp a y := by
    decide
  rw [g48Gen_pow_fst_zero] at h1
  rw [g48Gen_pow_z3] at h2
  have hk_eq : k = g48ShiftExp (g.1 0) (Multiplicative.toAdd g.2.2) :=
    huniq ⟨k, hk⟩ (g.1 0) (Multiplicative.toAdd g.2.2) h1 h2
  rw [orbitRep48, hk_eq]

/-- Tuple version of `orbitRep48` for fast computation on `PuzzleTuple`. -/
def orbitRep48Tuple (t : PuzzleTuple) : PuzzleTuple :=
  puzzleTupleMul (puzzleTuplePow ((2, 4, 1, 0, 3), 0, 1) (g48ShiftExp t.1.1 t.2.2)) t

private lemma puzzleToTuple_orbitRep48 (g : PuzzleGroup) :
    puzzleToTuple (orbitRep48 g) = orbitRep48Tuple (puzzleToTuple g) := by
  rw [orbitRep48, puzzleToTuple_mul, puzzleToTuple_pow, puzzleToTuple_g48Gen]
  rfl

/-- The 48 group prefixes $(1, g_1, \dots, g_{47})$ along $\hat{c}$. -/
def block48Prefixes : List PuzzleGroup :=
  (prefixList (· * ·) 1 wordCGens).dropLast

lemma block48Prefixes_def : block48Prefixes = (prefixList (· * ·) 1 wordCGens).dropLast := rfl

/-- The 48 tuple prefixes along $\hat{c}$. -/
def block48Tuples : List PuzzleTuple :=
  (prefixList puzzleTupleMul ((0, 1, 2, 3, 4), 0, 0) (wordC.map Move.toPuzzleTuple)).dropLast

lemma puzzleToTuple_prefixList_map (w : List Move) :
    (prefixList (· * ·) (1 : PuzzleGroup) (w.map Move.toGen)).map puzzleToTuple =
      prefixList puzzleTupleMul ((0, 1, 2, 3, 4), 0, 0) (w.map Move.toPuzzleTuple) := by
  have hgen : ∀ (x : PuzzleGroup) (L : List Move),
      (prefixList (· * ·) x (L.map Move.toGen)).map puzzleToTuple =
        prefixList puzzleTupleMul (puzzleToTuple x) (L.map Move.toPuzzleTuple) := by
    intro x L
    induction L generalizing x with
    | nil => simp
    | cons m L ih =>
      simp only [List.map_cons, prefixList_cons, ih, puzzleToTuple_mul,
        puzzleToTuple_move_toGen]
  simpa using hgen 1 w

lemma map_puzzleToTuple_block48Prefixes :
    block48Prefixes.map puzzleToTuple = block48Tuples := by
  rw [block48Prefixes, wordCGens, List.map_dropLast, puzzleToTuple_prefixList_map, block48Tuples]

private def puzzleTupleCode (t : PuzzleTuple) : UInt32 :=
  ((((((t.1.1.val.toUInt32 * 5 + t.1.2.1.val.toUInt32) * 5 + t.1.2.2.1.val.toUInt32) * 5 +
    t.1.2.2.2.1.val.toUInt32) * 5 + t.1.2.2.2.2.val.toUInt32) * 6 +
    t.2.1.val.toUInt32 * 3 + t.2.2.val.toUInt32))

private def nodupUInt32Bool : List UInt32 → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupUInt32Bool xs

private lemma nodup_of_nodupUInt32Bool {l : List UInt32} (h : nodupUInt32Bool l = true) :
    l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupUInt32Bool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

lemma nodup_block48Prefixes : block48Prefixes.Nodup := by
  refine List.Nodup.of_map puzzleToTuple ?_
  rw [map_puzzleToTuple_block48Prefixes]
  exact List.Nodup.of_map puzzleTupleCode (nodup_of_nodupUInt32Bool rfl)

/-- The 48 tuple orbit representatives along $\hat{c}$ are pairwise distinct. -/
theorem nodup_orbitRep48 : (block48Tuples.map orbitRep48Tuple).Nodup :=
  List.Nodup.of_map puzzleTupleCode (nodup_of_nodupUInt32Bool rfl)

/-- The 48 $\langle g_{48} \rangle$-orbit representatives `orbitRep48` in `PuzzleGroup` along
$\hat{c}$ are pairwise distinct. -/
theorem nodup_map_orbitRep48_block48Prefixes :
    (block48Prefixes.map orbitRep48).Nodup := by
  refine List.Nodup.of_map puzzleToTuple ?_
  have hmap : (block48Prefixes.map orbitRep48).map puzzleToTuple =
      block48Tuples.map orbitRep48Tuple := by
    rw [List.map_map, ← map_puzzleToTuple_block48Prefixes, List.map_map]
    refine congrArg (List.map · block48Prefixes) ?_
    funext g
    exact puzzleToTuple_orbitRep48 g
  rw [hmap]
  exact nodup_orbitRep48

/-- Product identity $\phi_G(\hat{c}^{15}) = 1 \in G$. -/
theorem wordProd_wordC15Gens : wordProd wordC15Gens = 1 := by
  rw [wordC15Gens_eq_replicate15, wordProd_def, List.prod_flatten, List.map_replicate,
    List.prod_replicate]
  exact g48Gen_pow_fifteen

/-- All 720 prefixes $(1, g_1, \dots, g_{719})$ along $\hat{c}^{15}$ are pairwise distinct. -/
theorem nodup_dropLast_wordPrefixes_wordC15Gens :
    (wordPrefixes wordC15Gens).dropLast.Nodup := by
  rw [wordC15Gens_eq_replicate15, wordPrefixes_replicate]
  have hblk : (wordPrefixes wordCGens).dropLast = block48Prefixes := by
    rw [wordPrefixes_eq_prefixList]; rfl
  rw [hblk]
  have hpow_mod : ∀ a : ℕ, g48Gen ^ a = g48Gen ^ (a % 15) := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a 15, pow_add, pow_mul, g48Gen_pow_fifteen, one_pow, one_mul]
  refine nodup_flatten_orbit_mul (by decide) g48Gen g48Gen_pow_fifteen
    (fun _ h₁ _ h₂ ↦ g48Gen_pow_inj h₁ h₂) block48Prefixes nodup_block48Prefixes
    orbitRep48 (fun u ↦ u.1 0 = 0 ∧ Multiplicative.toAdd u.2.2 = 0) ?_ ?_
    nodup_map_orbitRep48_block48Prefixes
  · intro g _
    obtain ⟨⟨k, hk, hkg⟩, h1, h2⟩ := orbitRep48_spec g
    have hcanon : orbitRep48 (orbitRep48 g) = orbitRep48 g := by
      symm
      simpa using orbitRep48_unique (orbitRep48 g) (k := 0) (by decide)
        (by simpa using h1) (by simpa using h2)
    refine ⟨k, hk, ?_, ?_, ?_⟩
    · rw [hkg, hcanon]
    · rw [hkg, hcanon]; exact h1
    · rw [hkg, hcanon]; exact h2
  · intro g₁ _ r _ _ g₂ _ s _ _ heq
    obtain ⟨⟨k₁, hk₁, hkg₁⟩, h1_1, h1_2⟩ := orbitRep48_spec g₁
    obtain ⟨⟨k₂, hk₂, hkg₂⟩, h2_1, h2_2⟩ := orbitRep48_spec g₂
    have hg₁_eq : g₁ = g48Gen ^ (15 - k₁) * orbitRep48 g₁ := by
      rw [← hkg₁, ← mul_assoc, ← pow_add, show 15 - k₁ + k₁ = 15 by omega,
        g48Gen_pow_fifteen, one_mul]
    have hg₂_eq : g₂ = g48Gen ^ (15 - k₂) * orbitRep48 g₂ := by
      rw [← hkg₂, ← mul_assoc, ← pow_add, show 15 - k₂ + k₂ = 15 by omega,
        g48Gen_pow_fifteen, one_mul]
    let m := (s + (15 - k₂)) % 15
    have hm : m < 15 := Nat.mod_lt _ (by decide)
    let d := ((15 - m) + r + (15 - k₁)) % 15
    have hd : d < 15 := Nat.mod_lt _ (by decide)
    have horb : g48Gen ^ d * orbitRep48 g₁ = orbitRep48 g₂ := by
      calc g48Gen ^ d * orbitRep48 g₁
          = g48Gen ^ ((15 - m) + r + (15 - k₁)) * orbitRep48 g₁ := by rw [← hpow_mod]
        _ = g48Gen ^ (15 - m) * (g48Gen ^ r * (g48Gen ^ (15 - k₁) * orbitRep48 g₁)) := by
              rw [pow_add, pow_add, mul_assoc, mul_assoc]
        _ = g48Gen ^ (15 - m) * (g48Gen ^ r * g₁) := by rw [← hg₁_eq]
        _ = g48Gen ^ (15 - m) * (g48Gen ^ s * g₂) := by rw [heq]
        _ = g48Gen ^ (15 - m) * (g48Gen ^ (s + (15 - k₂)) * orbitRep48 g₂) := by
              nth_rw 1 [hg₂_eq]
              rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add,
                show 15 - m + s + (15 - k₂) = 15 - m + (s + (15 - k₂)) by omega,
                pow_add, mul_assoc]
        _ = g48Gen ^ (15 - m) * (g48Gen ^ m * orbitRep48 g₂) := by rw [← hpow_mod]
        _ = g48Gen ^ (15 - m + m) * orbitRep48 g₂ := by rw [← mul_assoc, ← pow_add]
        _ = orbitRep48 g₂ := by rw [show 15 - m + m = 15 by omega, g48Gen_pow_fifteen, one_mul]
    have hcanon₁ : orbitRep48 (orbitRep48 g₁) = orbitRep48 g₁ := by
      symm
      simpa using orbitRep48_unique (orbitRep48 g₁) (k := 0) (by decide)
        (by simpa using h1_1) (by simpa using h1_2)
    have hd_eq : g48Gen ^ d * orbitRep48 g₁ = orbitRep48 (orbitRep48 g₁) :=
      orbitRep48_unique (orbitRep48 g₁) hd (by rw [horb]; exact h2_1) (by rw [horb]; exact h2_2)
    exact (hcanon₁.symm.trans hd_eq.symm).trans horb

/-! ### Explicit 720-Step Hamiltonian Cycle and Reachability -/

/-- The 720-step closed walk in `SimpleGraph.mulCayley genSetG` generated by `wordC15`. -/
def walkC15InG : (SimpleGraph.mulCayley genSetG).Walk (1 : PuzzleGroup) 1 :=
  (mulCayleyWalkOfWord 1 wordC15Gens wordC15Gens_mem_genSetG).copy rfl
    (by rw [one_mul, wordProd_wordC15Gens])

lemma walkC15InG_def : walkC15InG =
    (mulCayleyWalkOfWord 1 wordC15Gens wordC15Gens_mem_genSetG).copy rfl
      (by rw [one_mul, wordProd_wordC15Gens]) := rfl

@[simp]
lemma length_walkC15InG : walkC15InG.length = 720 := by
  rw [walkC15InG, SimpleGraph.Walk.length_copy, length_mulCayleyWalkOfWord, length_wordC15Gens]

lemma support_walkC15InG :
    walkC15InG.support = wordPrefixes wordC15Gens := by
  simp [walkC15InG, support_mulCayleyWalkOfWord]

lemma nodup_tail_support_walkC15InG :
    walkC15InG.support.tail.Nodup := by
  rw [support_walkC15InG]
  exact (perm_tail_dropLast_wordPrefixes_of_wordProd_eq_one wordProd_wordC15Gens).nodup_iff.mpr
    nodup_dropLast_wordPrefixes_wordC15Gens

private lemma walk_length_eq_zero_of_nil {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (h : p.Nil) : p.length = 0 := by
  cases h
  rfl

/-- The 15-fold repetition $c^{15}$ traces a Hamiltonian cycle of length 720 in
`SimpleGraph.mulCayley genSetG`. -/
theorem thm_cycle_mulCayley : walkC15InG.IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp⟩
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ (by
      intro hnil
      have hlen := walk_length_eq_zero_of_nil hnil
      simp at hlen)]
    exact nodup_tail_support_walkC15InG
  · rw [length_walkC15InG, card_puzzleGroup]

/-- The cylindrical 5-puzzle state graph `puzGraph cylindricalGrid2x3 0` admits an explicit
Hamiltonian cycle of length 720 traced by $c^{15}$. -/
theorem thm_cycle_puzGraph :
    (walkC15InG.map puzGraphIsoMulCayley.symm.toHom).IsHamiltonianCycle :=
  thm_cycle_mulCayley.map puzGraphIsoMulCayley.symm.bijective

/-- The cylindrical 5-puzzle state graph `puzGraph cylindricalGrid2x3 0` is Hamiltonian. -/
theorem isHamiltonian_puzGraph_cylindricalGrid2x3 :
    (puzGraph cylindricalGrid2x3 (0 : Fin 6)).IsHamiltonian :=
  thm_cycle_puzGraph.isHamiltonian

/-- Directed Cayley graph formulation of the 720-step Hamiltonian cycle: `wordPrefixes wordC15Gens`
forms a closed directed walk in `Digraph.cayley PuzzleGroup genSetG` visiting every element of
`PuzzleGroup` once before returning to `1`. -/
theorem thm_cycle_digraph :
    IsDigraphCayleyWalk genSetG (wordPrefixes wordC15Gens) ∧
      (wordPrefixes wordC15Gens).head? = some 1 ∧
      (wordPrefixes wordC15Gens).getLast? = some 1 ∧
      (wordPrefixes wordC15Gens).dropLast.Nodup ∧
      ∀ g : PuzzleGroup, g ∈ (wordPrefixes wordC15Gens).dropLast := by
  refine ⟨by simpa using (isDigraphCayleyWalk_wordPrefixes 1 wordC15Gens
    (fun a ha ↦ (wordC15Gens_mem_genSetG a ha).1)), ?_, ?_,
    nodup_dropLast_wordPrefixes_wordC15Gens, ?_⟩
  · have hw : wordC15Gens = Move.R.toGen :: wordC15.tail.map Move.toGen := rfl
    rw [hw, wordPrefixes_cons, List.head?_cons]
  · rw [wordPrefixes_getLast?, wordProd_wordC15Gens]
  · intro g
    have hmem : g ∈ walkC15InG.support := thm_cycle_mulCayley.mem_support g
    rw [support_walkC15InG] at hmem
    have hsplit : wordPrefixes wordC15Gens = (wordPrefixes wordC15Gens).dropLast ++ [1] := by
      have hlast : (wordPrefixes wordC15Gens).getLast? = some 1 := by
        rw [wordPrefixes_getLast?, wordProd_wordC15Gens]
      have hne : wordPrefixes wordC15Gens ≠ [] := by intro h; simp [h] at hlast
      have hdl := List.dropLast_append_getLast hne
      have hget : (wordPrefixes wordC15Gens).getLast hne = 1 :=
        Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
      rw [hget] at hdl
      exact hdl.symm
    rw [hsplit, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h | rfl
    · exact h
    · have hw : wordC15Gens = Move.R.toGen :: wordC15.tail.map Move.toGen := rfl
      have hne' : (wordPrefixes (wordC15.tail.map Move.toGen)).map (Move.R.toGen * ·) ≠ [] := by
        intro h
        have hl := congrArg List.length h
        simp at hl
      rw [hw, wordPrefixes_cons, List.dropLast_cons_of_ne_nil hne']
      exact List.mem_cons_self

/-- The subset `genSetG = {genL, genR, genV}` generates `PuzzleGroup`. -/
theorem closure_genSetG_eq_top : Subgroup.closure genSetG = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hmem : g ∈ walkC15InG.support := thm_cycle_mulCayley.mem_support g
  rw [support_walkC15InG] at hmem
  exact wordPrefixes_subset_closure (fun a ha ↦ (wordC15Gens_mem_genSetG a ha).1) g hmem

/-- The cylindrical 5-puzzle state graph `puzGraph cylindricalGrid2x3 0` is connected. -/
theorem connected_puzGraph_cylindricalGrid2x3 :
    (puzGraph cylindricalGrid2x3 (0 : Fin 6)).Connected :=
  thm_cycle_puzGraph.connected

private lemma slidingReachable_of_puzGraph_walk {f₁ f₂ : GridVert ≃ Fin 6}
    (p : (puzGraph cylindricalGrid2x3 (0 : Fin 6)).Walk f₁ f₂) :
    cylindricalGrid2x3.SlidingReachable (0 : Fin 6) f₁ f₂ := by
  induction p with
  | nil => exact .refl _
  | cons hadj _ ih => exact hadj.slidingReachable.trans ih

/-- Every configuration in `GridVert ≃ Fin 6` is reachable from every other configuration by legal
sliding moves on $\Gamma_{2,3}$. -/
theorem forall_slidingReachable_cylindricalGrid2x3 (f₁ f₂ : GridVert ≃ Fin 6) :
    cylindricalGrid2x3.SlidingReachable (0 : Fin 6) f₁ f₂ :=
  let ⟨p⟩ := connected_puzGraph_cylindricalGrid2x3 f₁ f₂
  slidingReachable_of_puzGraph_walk p

/-! ### Non-Hamiltonicity of $c$ in $\mathrm{Cay}(S_5, \{\mathtt{L}, \mathtt{R}, \mathtt{V}\})$ -/

/-- No $k$-fold repetition $c^k$ of `wordC` traces a Hamiltonian cycle in
`SimpleGraph.mulCayley genSetS5`, since $48k \neq 120 = |S_5|$. -/
theorem not_hamiltonian_in_S5_of_wordC (k : ℕ)
    (p : (SimpleGraph.mulCayley genSetS5).Walk (1 : Equiv.Perm (Fin 5)) 1)
    (hsupp : p.support = wordPrefixes (((List.replicate k wordC).flatten).map Move.toPerm)) :
    ¬ p.IsHamiltonianCycle := by
  intro hham
  have hlen_eq : p.length = 120 := by
    have h1 := (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mp hham).2
    simp only [Fintype.card_perm, Fintype.card_fin] at h1
    exact h1.trans (by decide)
  have hlen_supp : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  rw [hsupp, length_wordPrefixes, List.length_map, List.length_flatten, List.map_replicate,
    List.sum_replicate, smul_eq_mul, length_wordC, Nat.add_right_cancel_iff] at hlen_supp
  omega

/-- Projected to $S_5$, the 48 prefixes along `wordC` already contain repeated permutations (e.g.
at indices $9$ and $20$, both equal to $23154 \in S_5$). -/
theorem not_nodup_wordC_in_S5 :
    ¬ (wordPrefixes (wordC.map Move.toPerm)).dropLast.Nodup := by
  intro hnd
  have htup : ((prefixList permTupleMul (0, 1, 2, 3, 4)
      (wordC.map Move.toPermTuple)).dropLast).Nodup := by
    rw [← permToTuple_prefixList_map, ← List.map_dropLast, ← wordPrefixes_eq_prefixList]
    exact hnd.map permToTuple_injective
  exact absurd htup (by decide)

end Papers.arxiv_2507_03926
