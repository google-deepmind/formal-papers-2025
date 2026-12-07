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

public import Papers.arxiv_2507_03926.QuotientCycleLifts

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.OrderOfElement

/-!
# Counterexample for `table3Row2` and $6$-Cycle Cover Lifts to $X$ (Section 5 & Table 3)

This module formalizes the remaining quotient-lifting statements of Section 5
(`hamiltonrevise.tex` lines 654–670, Table 3 `\label{tab:s5hamilton}` lines 664–666) of Taizo
Sadahiro's *"A quotient-lifting approach to the Hamiltonicity of the cylindrical 5-puzzle graph"*
(`arXiv:2507.03926v3`, `hamiltonrevise.tex`):

1. **Counterexamples for the `table3Row2` entry (`## Formalization Notes`)**:
   - `table3Row2` (`VLVLVLVRVLVL VRVRVRVLVRVR`) contains $6$ `L`s, $6$ `R`s, and $12$ `V`s, so its
     $(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z})$-displacement vanishes and its
     monodromy `wordProd (table3Row2.map Move.toGen)` equals `((3, 4, 0, 1, 2), 0, 0)` of exact
     order $5$ (`orderOf_wordProd_table3Row2`), not $15$.
   - Even stronger: **every** word `w` in the `WordSymEquiv` class of `table3Row2` that closes in
     $K_0 \backslash X$ from any `g₀ : PuzzleGroup` satisfies `wordProd (w.map Move.toGen) ^ 5 = 1`
     (`wordSymEquiv_table3Row2_pow_five_eq_one`).
   - Consequently, the $15$-fold repetition of `table3Row2` from any `g₀ : PuzzleGroup` is **not**
     a simple cycle (`not_isCycle_table3Row2_replicate15`), and no two lifted simple cycles traced
     by repetitions of words in the `table3Row2` symmetry class can cover all $720$ vertices of
     `SimpleGraph.mulCayley genSetG` or `puzGraph cylindricalGrid2x3 0`
     (`table3Row2_no_two_cycle_lift_cover`, `table3Row2_no_two_cycle_lift_cover_puzGraph`).
2. **Sharp $6$-cycle cover theorems (`table3Row2`, `table3Row3`, `table3Row4`)**:
   Each of `table3Row2`, `table3Row3`, and `table3Row4` has monodromy of order $5$ in `subK0` with
   trivial $(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z})$-component, so its $5$-fold
   repetition lifts across six canonical coset representatives in `subK0` to a vertex-disjoint
   $6$-cycle cover of $X$ by six simple cycles of length $120$ (`table3Row2_six_cycle_cover`,
   `table3Row3_six_cycle_cover`, `table3Row4_six_cycle_cover`, and their `puzGraph` counterparts).

## Main declarations

- `Papers.arxiv_2507_03926.orderOf_wordProd_table3Row2`,
  `Papers.arxiv_2507_03926.wordSymEquiv_table3Row2_pow_five_eq_one`
- `Papers.arxiv_2507_03926.not_isCycle_table3Row2_replicate15`,
  `Papers.arxiv_2507_03926.table3Row2_no_two_cycle_lift_cover`,
  `Papers.arxiv_2507_03926.table3Row2_no_two_cycle_lift_cover_puzGraph`
- `Papers.arxiv_2507_03926.table3Row2_six_cycle_cover`,
  `Papers.arxiv_2507_03926.table3Row3_six_cycle_cover`,
  `Papers.arxiv_2507_03926.table3Row4_six_cycle_cover`
- `Papers.arxiv_2507_03926.table3Row2_six_cycle_cover_puzGraph`,
  `Papers.arxiv_2507_03926.table3Row3_six_cycle_cover_puzGraph`,
  `Papers.arxiv_2507_03926.table3Row4_six_cycle_cover_puzGraph`

## Source correspondence

- `hamiltonrevise.tex` lines 654–656, 664–666 (lifts of the
  remaining Hamiltonian cycles of $K_0 \backslash X$ to $6$-cycle covers of $X$):
  `table3Row2_six_cycle_cover`..`table3Row4_six_cycle_cover`,
  `table3Row2_six_cycle_cover_puzGraph`..`table3Row4_six_cycle_cover_puzGraph`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2507_03926/README.md`: `hamiltonrevise.tex`
lines 654–656 ("Two of the Hamiltonian cycles ... are lifted to form $2$-cycle covers of $X$, and
the rest are lifted to form $6$-cycle covers of $X$") and Table 3 row 2 (line 664) list
`table3Row2` as lifting to a $2$-cycle cover of $X$. In fact, **one** cycle (`table3Row1`) lifts to
a $2$-cycle cover of $X$ (by $360$-cycles) and **three** (`table3Row2`, `table3Row3`,
`table3Row4`) lift to $6$-cycle covers of $X$ (by $120$-cycles).
-/

public section

namespace Papers.arxiv_2507_03926

/-! ### Counterexamples for `table3Row2` -/

private lemma walk_length_eq_zero_of_nil {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (h : p.Nil) : p.length = 0 := by
  cases h
  rfl

private lemma wordPrefixes_zero {H : Type*} [Group H] (v : List H) :
    (wordPrefixes v)[0]'(by simp) = 1 := by
  cases v <;> rfl

/-- Product of `table3Row2` in `PuzzleTuple` coordinates: `((3, 4, 0, 1, 2), 0, 0)`. -/
theorem puzzleToTuple_wordProd_table3Row2 :
    puzzleToTuple (wordProd (table3Row2.map Move.toGen)) = ((3, 4, 0, 1, 2), 0, 0) := by
  rw [puzzleToTuple_wordProd_map]
  decide

/-- Fifth power identity `wordProd (table3Row2.map Move.toGen) ^ 5 = 1`. -/
theorem wordProd_table3Row2_pow_five :
    wordProd (table3Row2.map Move.toGen) ^ 5 = 1 := by
  apply puzzleToTuple_injective
  rw [puzzleToTuple_pow, puzzleToTuple_wordProd_table3Row2, puzzleToTuple_one]
  decide

private lemma wordProd_table3Row2_pow_inj {k₁ k₂ : ℕ} (hk₁ : k₁ < 5) (hk₂ : k₂ < 5)
    (heq : wordProd (table3Row2.map Move.toGen) ^ k₁ =
      wordProd (table3Row2.map Move.toGen) ^ k₂) : k₁ = k₂ := by
  have ht := congrArg puzzleToTuple heq
  rw [puzzleToTuple_pow, puzzleToTuple_pow, puzzleToTuple_wordProd_table3Row2] at ht
  interval_cases k₁ <;> interval_cases k₂ <;> first | rfl | exact absurd ht (by decide)

/-- `wordProd (table3Row2.map Move.toGen)` has exact order $5$ in `PuzzleGroup` (not $15$). -/
theorem orderOf_wordProd_table3Row2 :
    orderOf (wordProd (table3Row2.map Move.toGen)) = 5 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨wordProd_table3Row2_pow_five, fun m hm hpos hpow ↦ ?_⟩
  have h0 : wordProd (table3Row2.map Move.toGen) ^ m =
      wordProd (table3Row2.map Move.toGen) ^ 0 := by simpa using hpow
  exact absurd (wordProd_table3Row2_pow_inj hm (by decide) h0) (Nat.ne_of_gt hpos)

private def zeroAbelianDisp (w : List Move) : Prop :=
  w.count .V % 2 = 0 ∧ (2 * w.count .L + w.count .R) % 3 = 0

private lemma rotateWord_cons (m : Move) (ms : List Move) : rotateWord (m :: ms) = ms ++ [m] := rfl
private lemma reverseWord_eq (w : List Move) : reverseWord w = w.reverse := rfl
private lemma reflectWord_eq (w : List Move) : reflectWord w = w.map reflectMove := rfl
private lemma reflectMove_L : reflectMove .L = .R := rfl
private lemma reflectMove_R : reflectMove .R = .L := rfl
private lemma reflectMove_V : reflectMove .V = .V := rfl

private lemma count_reflectWord (w : List Move) :
    (reflectWord w).count .V = w.count .V ∧
      (reflectWord w).count .L = w.count .R ∧
      (reflectWord w).count .R = w.count .L := by
  rw [reflectWord_eq]
  induction w with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons m ms ih =>
    cases m
    · simp only [List.map_cons, reflectMove_L, List.count_cons_self,
        List.count_cons_of_ne (by decide : Move.R ≠ .V),
        List.count_cons_of_ne (by decide : Move.L ≠ .V),
        List.count_cons_of_ne (by decide : Move.R ≠ .L),
        List.count_cons_of_ne (by decide : Move.L ≠ .R), ih.1, ih.2.1, ih.2.2]
      exact ⟨trivial, trivial, trivial⟩
    · simp only [List.map_cons, reflectMove_R, List.count_cons_self,
        List.count_cons_of_ne (by decide : Move.L ≠ .V),
        List.count_cons_of_ne (by decide : Move.R ≠ .V),
        List.count_cons_of_ne (by decide : Move.L ≠ .R),
        List.count_cons_of_ne (by decide : Move.R ≠ .L), ih.1, ih.2.1, ih.2.2]
      exact ⟨trivial, trivial, trivial⟩
    · simp only [List.map_cons, reflectMove_V, List.count_cons_self,
        List.count_cons_of_ne (by decide : Move.V ≠ .L),
        List.count_cons_of_ne (by decide : Move.V ≠ .R), ih.1, ih.2.1, ih.2.2]
      exact ⟨trivial, trivial, trivial⟩

private lemma zeroAbelianDisp_of_wordSymEquiv_table3Row2 {w : List Move}
    (h : WordSymEquiv table3Row2 w) : zeroAbelianDisp w := by
  have hiff := wordSymEquiv_closed_iff (P := zeroAbelianDisp)
    (fun u hu ↦ by
      cases u with
      | nil => exact hu
      | cons a xs =>
        simp only [zeroAbelianDisp, rotateWord_cons, List.count_append, List.count_cons,
          List.count_nil] at hu ⊢
        exact ⟨by omega, by omega⟩)
    (fun u hu ↦ by
      simp only [zeroAbelianDisp, reverseWord_eq, List.count_reverse] at hu ⊢
      exact hu)
    (fun u hu ↦ by
      obtain ⟨hV, hL, hR⟩ := count_reflectWord u
      simp only [zeroAbelianDisp, hV, hL, hR] at hu ⊢
      exact ⟨hu.1, by omega⟩)
    h
  exact hiff.mp ⟨rfl, rfl⟩

private lemma toAdd_wordProd_snd (w : List Move) :
    Multiplicative.toAdd (wordProd (w.map Move.toGen)).2.1 = (w.count .V : ZMod 2) ∧
      Multiplicative.toAdd (wordProd (w.map Move.toGen)).2.2 =
        ((2 * w.count .L + w.count .R : ℕ) : ZMod 3) := by
  induction w with
  | nil => simp
  | cons m ms ih =>
    cases m
    · simp only [List.map_cons, Move.toGen_L, wordProd_cons, Prod.snd_mul, Prod.fst_mul,
        toAdd_mul, ih.1, ih.2, List.count_cons_self,
        List.count_cons_of_ne (by decide : Move.L ≠ .V),
        List.count_cons_of_ne (by decide : Move.L ≠ .R)]
      refine ⟨by change (0 : ZMod 2) + _ = _; simp, ?_⟩
      change (2 : ZMod 3) + _ = _
      push_cast; ring
    · simp only [List.map_cons, Move.toGen_R, wordProd_cons, Prod.snd_mul, Prod.fst_mul,
        toAdd_mul, ih.1, ih.2, List.count_cons_self,
        List.count_cons_of_ne (by decide : Move.R ≠ .V),
        List.count_cons_of_ne (by decide : Move.R ≠ .L)]
      refine ⟨by change (0 : ZMod 2) + _ = _; simp, ?_⟩
      change (1 : ZMod 3) + _ = _
      push_cast; ring
    · simp only [List.map_cons, Move.toGen_V, wordProd_cons, Prod.snd_mul, Prod.fst_mul,
        toAdd_mul, ih.1, ih.2, List.count_cons_self,
        List.count_cons_of_ne (by decide : Move.V ≠ .L),
        List.count_cons_of_ne (by decide : Move.V ≠ .R)]
      refine ⟨?_, by change (0 : ZMod 3) + _ = _; simp⟩
      change (1 : ZMod 2) + _ = _
      push_cast; ring

/-- Every word `w` in the `WordSymEquiv` class of `table3Row2` that closes in $K_0 \backslash X$
from any `g₀ : PuzzleGroup` satisfies `wordProd (w.map Move.toGen) ^ 5 = 1` in `PuzzleGroup`. -/
theorem wordSymEquiv_table3Row2_pow_five_eq_one {w : List Move}
    (hsym : WordSymEquiv table3Row2 w) {g₀ : PuzzleGroup}
    (hclose : quotientProj subK0 (g₀ * wordProd (w.map Move.toGen)) = quotientProj subK0 g₀) :
    wordProd (w.map Move.toGen) ^ 5 = 1 := by
  obtain ⟨hV, hLR⟩ := zeroAbelianDisp_of_wordSymEquiv_table3Row2 hsym
  obtain ⟨hz2, hz3⟩ := toAdd_wordProd_snd w
  have hsnd1 : (wordProd (w.map Move.toGen)).2.1 = 1 := by
    apply Multiplicative.toAdd.injective
    rw [hz2, toAdd_one]
    have hdiv := (Nat.div_add_mod (w.count .V) 2).symm
    rw [hV, add_zero] at hdiv
    rw [hdiv, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
  have hsnd2 : (wordProd (w.map Move.toGen)).2.2 = 1 := by
    apply Multiplicative.toAdd.injective
    rw [hz3, toAdd_one]
    let n := 2 * w.count .L + w.count .R
    have hdiv := (Nat.div_add_mod n 3).symm
    rw [hLR, add_zero] at hdiv
    change (n : ZMod 3) = 0
    rw [hdiv, Nat.cast_mul, show ((3 : ℕ) : ZMod 3) = 0 from rfl, zero_mul]
  have hcl' := hclose.symm
  rw [quotientProj_eq_iff] at hcl'
  rcases hcl' with ⟨⟨⟨σ, x, y⟩, hmem⟩, hmul⟩
  have hσ_mem : σ ∈ Subgroup.zpowers cycle12345 := hmem.1
  rcases Subgroup.mem_zpowers_iff.mp hσ_mem with ⟨z, hz⟩
  rw [zpow_mod_periodic cycle12345 5 (by decide) cycle12345_pow_five z] at hz
  have hσ5 : σ ^ 5 = 1 := by
    rw [← hz, ← pow_mul, mul_comm, pow_mul, cycle12345_pow_five, one_pow]
  have hmul1 : σ * g₀.1 = g₀.1 * (wordProd (w.map Move.toGen)).1 := congrArg Prod.fst hmul
  have hσ_eq : σ = g₀.1 * (wordProd (w.map Move.toGen)).1 * g₀.1⁻¹ := by
    calc σ = (σ * g₀.1) * g₀.1⁻¹ := by group
      _ = g₀.1 * (wordProd (w.map Move.toGen)).1 * g₀.1⁻¹ := by rw [hmul1]
  rw [hσ_eq, conj_pow] at hσ5
  have hfst5 : (wordProd (w.map Move.toGen)).1 ^ 5 = 1 := by
    calc (wordProd (w.map Move.toGen)).1 ^ 5
        = g₀.1⁻¹ * (g₀.1 * (wordProd (w.map Move.toGen)).1 ^ 5 * g₀.1⁻¹) * g₀.1 := by group
      _ = g₀.1⁻¹ * 1 * g₀.1 := by rw [hσ5]
      _ = 1 := by group
  apply Prod.ext hfst5 (Prod.ext ?_ ?_)
  · change (wordProd (w.map Move.toGen)).2.1 ^ 5 = 1; rw [hsnd1, one_pow]
  · change (wordProd (w.map Move.toGen)).2.2 ^ 5 = 1; rw [hsnd2, one_pow]

private lemma not_isCycle_replicate_of_pow_five {u : List PuzzleGroup}
    (hu_pos : 0 < u.length) (hu5 : (wordProd u) ^ 5 = 1) {k : ℕ} (hk : 6 ≤ k)
    (g₀ : PuzzleGroup)
    (hm : ∀ a ∈ (List.replicate k u).flatten, a ∈ genSetG ∧ a ≠ 1)
    (hprod : wordProd ((List.replicate k u).flatten) = 1) :
    ¬ ((mulCayleyWalkOfWord g₀ ((List.replicate k u).flatten) hm).copy rfl
        (by rw [hprod, mul_one])).IsCycle := by
  intro hcyc
  let wk := (mulCayleyWalkOfWord g₀ ((List.replicate k u).flatten) hm).copy rfl
    (by rw [hprod, mul_one])
  obtain ⟨hp, h3⟩ := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp hcyc
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ (by
    intro hnil; have h0 := walk_length_eq_zero_of_nil hnil; omega)] at hp
  have hsupp : wk.support = (wordPrefixes ((List.replicate k u).flatten)).map (g₀ * ·) := by
    rw [SimpleGraph.Walk.support_copy, support_mulCayleyWalkOfWord]
  rw [hsupp, ← List.map_tail] at hp
  have htail_nd : (wordPrefixes ((List.replicate k u).flatten)).tail.Nodup :=
    List.Nodup.of_map (g₀ * ·) hp
  let u5 := (List.replicate 5 u).flatten
  let ur := (List.replicate (k - 5) u).flatten
  have hk_split : (List.replicate k u).flatten = u5 ++ ur := by
    have hk_eq : k = 5 + (k - 5) := by omega
    conv_lhs => rw [hk_eq, List.replicate_add, List.flatten_append]
  have hu5_prod : wordProd u5 = 1 := by rw [wordProd_replicate_eq_pow, hu5]
  have hur_prod : wordProd ur = 1 := by
    have hp_all := hprod
    rw [hk_split, wordProd_append, hu5_prod, one_mul] at hp_all
    exact hp_all
  have hu5_len : u5.length = 5 * u.length := by simp [u5]; omega
  have hur_len : ur.length = (k - 5) * u.length := by simp [ur]
  have hur_pos : 0 < ur.length := by
    rw [hur_len]; exact Nat.mul_pos (by omega) hu_pos
  have hu5_pos : 0 < u5.length := by
    rw [hu5_len]; exact Nat.mul_pos (by decide) hu_pos
  have hpref_split : wordPrefixes (u5 ++ ur) = (wordPrefixes u5).dropLast ++ wordPrefixes ur := by
    rw [wordPrefixes_append, hu5_prod]
    simp
  rw [hk_split, hpref_split] at htail_nd
  let L := (wordPrefixes u5).dropLast ++ wordPrefixes ur
  have hL_len : L.length = u5.length + ur.length + 1 := by simp [L]; omega
  have hi₁_lt : u5.length - 1 < L.tail.length := by simp [hL_len]; omega
  have hi₂_lt : u5.length + ur.length - 1 < L.tail.length := by simp [hL_len]; omega
  have hget₁ : L.tail[u5.length - 1]'hi₁_lt = 1 := by
    rw [List.getElem_tail]
    have hidx : u5.length - 1 + 1 = u5.length := by omega
    simp only [hidx, L]
    rw [List.getElem_append_right (by simp)]
    have hsub : u5.length - (wordPrefixes u5).dropLast.length = 0 := by simp
    simp only [hsub]
    exact wordPrefixes_zero ur
  have hget₂ : L.tail[u5.length + ur.length - 1]'hi₂_lt = 1 := by
    rw [List.getElem_tail]
    have hidx : u5.length + ur.length - 1 + 1 = u5.length + ur.length := by omega
    simp only [hidx, L]
    rw [List.getElem_append_right (by simp)]
    have hsub : u5.length + ur.length - (wordPrefixes u5).dropLast.length = ur.length := by simp
    simp only [hsub]
    have hne : wordPrefixes ur ≠ [] := by intro h; have hl := congrArg List.length h; simp at hl
    have hlast : (wordPrefixes ur).getLast hne = 1 := by
      have hg := (List.getLast?_eq_some_getLast hne).symm.trans (wordPrefixes_getLast? ur)
      rw [hur_prod] at hg
      exact Option.some.inj hg
    simpa [List.getLast_eq_getElem] using hlast
  have hinj := List.nodup_iff_injective_getElem.mp htail_nd
  have heq_fin : (⟨u5.length - 1, hi₁_lt⟩ : Fin L.tail.length) =
      ⟨u5.length + ur.length - 1, hi₂_lt⟩ := hinj (hget₁.trans hget₂.symm)
  have heq_nat : u5.length - 1 = u5.length + ur.length - 1 := Fin.val_eq_of_eq heq_fin
  omega

/-- Closed walk in `SimpleGraph.mulCayley genSetG` starting at `g : PuzzleGroup` traced by `k`
repetitions of `w : List Move` when the `k`-fold product equals `1`. -/
def closedReplicateWalk (w : List Move) (k : ℕ) (g : PuzzleGroup)
    (hprod : wordProd ((List.replicate k (w.map Move.toGen)).flatten) = 1) :
    (SimpleGraph.mulCayley genSetG).Walk g g :=
  (mulCayleyWalkOfWord g ((List.replicate k (w.map Move.toGen)).flatten)
    (map_toGen_replicate_mem_genSetG w k)).copy rfl (by rw [hprod, mul_one])

/-- Disproof of the $15$-fold single/$2$-cycle lift for `table3Row2`: from **any** starting state
`g₀ : PuzzleGroup`, the $360$-step $15$-fold repetition walk of `table3Row2` is not a simple cycle
in `SimpleGraph.mulCayley genSetG`. -/
theorem not_isCycle_table3Row2_replicate15 (g₀ : PuzzleGroup) :
    let hprod : wordProd ((List.replicate 15 (table3Row2.map Move.toGen)).flatten) = 1 := by
      rw [wordProd_replicate_eq_pow, show (15 : ℕ) = 5 * 3 by rfl, pow_mul,
        wordProd_table3Row2_pow_five, one_pow]
    ¬ (closedReplicateWalk table3Row2 15 g₀ hprod).IsCycle := by
  intro hprod
  exact not_isCycle_replicate_of_pow_five (by simp) wordProd_table3Row2_pow_five (by decide) g₀
    (map_toGen_replicate_mem_genSetG table3Row2 15) hprod

/-- Impossibility of a $2$-cycle cover of `SimpleGraph.mulCayley genSetG` from the `table3Row2`
symmetry class: for **any** two words `w₁, w₂` with `WordSymEquiv table3Row2 w₁` and
`WordSymEquiv table3Row2 w₂` that close in $K_0 \backslash X$ (from any `a₁, a₂ : PuzzleGroup`),
any repetition counts `k₁, k₂ : ℕ`, and any starting states `g₁, g₂ : PuzzleGroup` whose lifted
repeated walks `p₁, p₂` are simple cycles, there exists a puzzle element `x : PuzzleGroup` visited
by neither `p₁` nor `p₂` (`p₁` and `p₂` visit at most $240 < 720$ vertices combined). -/
theorem table3Row2_no_two_cycle_lift_cover
    {w₁ w₂ : List Move} (hsym₁ : WordSymEquiv table3Row2 w₁) (hsym₂ : WordSymEquiv table3Row2 w₂)
    {a₁ a₂ : PuzzleGroup}
    (hcl₁ : quotientProj subK0 (a₁ * wordProd (w₁.map Move.toGen)) = quotientProj subK0 a₁)
    (hcl₂ : quotientProj subK0 (a₂ * wordProd (w₂.map Move.toGen)) = quotientProj subK0 a₂)
    (k₁ k₂ : ℕ) (g₁ g₂ : PuzzleGroup)
    (hprod₁ : wordProd ((List.replicate k₁ (w₁.map Move.toGen)).flatten) = 1)
    (hprod₂ : wordProd ((List.replicate k₂ (w₂.map Move.toGen)).flatten) = 1)
    (hcyc₁ : (closedReplicateWalk w₁ k₁ g₁ hprod₁).IsCycle)
    (hcyc₂ : (closedReplicateWalk w₂ k₂ g₂ hprod₂).IsCycle) :
    ∃ x : PuzzleGroup,
      x ∉ (closedReplicateWalk w₁ k₁ g₁ hprod₁).support ∧
        x ∉ (closedReplicateWalk w₂ k₂ g₂ hprod₂).support := by
  let p₁ := closedReplicateWalk w₁ k₁ g₁ hprod₁
  let p₂ := closedReplicateWalk w₂ k₂ g₂ hprod₂
  have hlen₁ : w₁.length = 24 := hsym₁.length_eq.symm.trans length_table3Row2
  have hlen₂ : w₂.length = 24 := hsym₂.length_eq.symm.trans length_table3Row2
  have hp5₁ := wordSymEquiv_table3Row2_pow_five_eq_one hsym₁ hcl₁
  have hp5₂ := wordSymEquiv_table3Row2_pow_five_eq_one hsym₂ hcl₂
  have hk₁_le : k₁ ≤ 5 := by
    by_contra hgt
    exact not_isCycle_replicate_of_pow_five (by simp [hlen₁]) hp5₁ (by omega) g₁ _ hprod₁ hcyc₁
  have hk₂_le : k₂ ≤ 5 := by
    by_contra hgt
    exact not_isCycle_replicate_of_pow_five (by simp [hlen₂]) hp5₂ (by omega) g₂ _ hprod₂ hcyc₂
  have hs₁_len : p₁.support.length ≤ 121 := by
    rw [SimpleGraph.Walk.length_support]
    have hl : p₁.length = k₁ * 24 := by
      simp [p₁, closedReplicateWalk, length_mulCayleyWalkOfWord, hlen₁]
    omega
  have hs₂_len : p₂.support.length ≤ 121 := by
    rw [SimpleGraph.Walk.length_support]
    have hl : p₂.length = k₂ * 24 := by
      simp [p₂, closedReplicateWalk, length_mulCayleyWalkOfWord, hlen₂]
    omega
  let S : Finset PuzzleGroup := (p₁.support ++ p₂.support).toFinset
  have hS_lt : S.card < Fintype.card PuzzleGroup := by
    have hle : S.card ≤ (p₁.support ++ p₂.support).length := List.toFinset_card_le _
    rw [List.length_append] at hle
    rw [card_puzzleGroup]
    omega
  have hne_univ : S ≠ Finset.univ := by
    intro heq
    rw [heq, Finset.card_univ] at hS_lt
    exact Nat.lt_irrefl _ hS_lt
  have hex : ∃ x : PuzzleGroup, x ∉ S := by
    by_contra hall
    push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  rcases hex with ⟨x, hx⟩
  simp only [S, List.mem_toFinset, List.mem_append, not_or] at hx
  exact ⟨x, hx⟩

/-- State-graph counterpart of `table3Row2_no_two_cycle_lift_cover` on
`puzGraph cylindricalGrid2x3 0`. -/
theorem table3Row2_no_two_cycle_lift_cover_puzGraph
    {w₁ w₂ : List Move} (hsym₁ : WordSymEquiv table3Row2 w₁) (hsym₂ : WordSymEquiv table3Row2 w₂)
    {a₁ a₂ : PuzzleGroup}
    (hcl₁ : quotientProj subK0 (a₁ * wordProd (w₁.map Move.toGen)) = quotientProj subK0 a₁)
    (hcl₂ : quotientProj subK0 (a₂ * wordProd (w₂.map Move.toGen)) = quotientProj subK0 a₂)
    (k₁ k₂ : ℕ) (g₁ g₂ : PuzzleGroup)
    (hprod₁ : wordProd ((List.replicate k₁ (w₁.map Move.toGen)).flatten) = 1)
    (hprod₂ : wordProd ((List.replicate k₂ (w₂.map Move.toGen)).flatten) = 1)
    (hcyc₁ : (closedReplicateWalk w₁ k₁ g₁ hprod₁).IsCycle)
    (hcyc₂ : (closedReplicateWalk w₂ k₂ g₂ hprod₂).IsCycle) :
    ∃ f : GridVert ≃ Fin 6,
      f ∉ ((closedReplicateWalk w₁ k₁ g₁ hprod₁).map puzGraphIsoMulCayley.symm.toHom).support ∧
        f ∉ ((closedReplicateWalk w₂ k₂ g₂ hprod₂).map
          puzGraphIsoMulCayley.symm.toHom).support := by
  obtain ⟨x, hx₁, hx₂⟩ := table3Row2_no_two_cycle_lift_cover hsym₁ hsym₂ hcl₁ hcl₂
    k₁ k₂ g₁ g₂ hprod₁ hprod₂ hcyc₁ hcyc₂
  refine ⟨puzGraphIsoMulCayley.symm x, ?_, ?_⟩
  · intro hm
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hm
    rcases hm with ⟨y, hy, heq⟩
    exact hx₁ (puzGraphIsoMulCayley.symm.injective heq ▸ hy)
  · intro hm
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hm
    rcases hm with ⟨y, hy, heq⟩
    exact hx₂ (puzGraphIsoMulCayley.symm.injective heq ▸ hy)

/-! ### Sharp $6$-Cycle Cover Lifts of `table3Row2`, `table3Row3`, and `table3Row4` -/

/-- Six canonical coset representatives `(1, x, y)` (`(x, y) ∈ ℤ/2ℤ × ℤ/3ℤ`) inside `subK0` for
order-$5$ monodromy elements with trivial $(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z})$
displacement. -/
def fiberRep6 (i : Fin 6) : subK0 :=
  ⟨(1, Multiplicative.ofAdd ((i.val / 3 : ℕ) : ZMod 2),
      Multiplicative.ofAdd ((i.val % 3 : ℕ) : ZMod 3)),
    ⟨(Subgroup.zpowers cycle12345).one_mem, trivial⟩⟩

private lemma six_cycle_cover_of_order5 (a₀ : PuzzleGroup)
    (ha₀_snd : (puzzleToTuple a₀).2 = (0, 0))
    (w : List Move) (hlen : w.length = 24)
    (hlast : (k0Trace (k0Idx (quotientProj subK0 a₀)) w).getLast? =
      some (k0Idx (quotientProj subK0 a₀)))
    (hnd : (k0Trace (k0Idx (quotientProj subK0 a₀)) w).dropLast.Nodup)
    (hp5 : wordProd (w.map Move.toGen) ^ 5 = 1)
    (hp_inj : ∀ k₁ < 5, ∀ k₂ < 5,
      wordProd (w.map Move.toGen) ^ k₁ = wordProd (w.map Move.toGen) ^ k₂ → k₁ = k₂)
    (hp_snd : (puzzleToTuple (wordProd (w.map Move.toGen))).2 = (0, 0))
    (hrep_prod : wordProd ((List.replicate 5 (w.map Move.toGen)).flatten) = 1) :
    let cycles : (i : Fin 6) → (SimpleGraph.mulCayley genSetG).Walk
        ((fiberRep6 i : PuzzleGroup) * a₀) ((fiberRep6 i : PuzzleGroup) * a₀) :=
      fun i ↦ (mulCayleyWalkOfWord ((fiberRep6 i : PuzzleGroup) * a₀)
        ((List.replicate 5 (w.map Move.toGen)).flatten)
        (map_toGen_replicate_mem_genSetG w 5)).copy rfl (by rw [hrep_prod, mul_one])
    IsVertexDisjointCycleCover (SimpleGraph.mulCayley genSetG)
      (fun i ↦ (fiberRep6 i : PuzzleGroup) * a₀) cycles ∧
    ∀ i : Fin 6, (cycles i).length = 120 := by
  intro cycles
  let fQ : Fintype (RightCoset subK0) := Fintype.ofFinite (RightCoset subK0)
  have hcard24 : @Fintype.card (RightCoset subK0) fQ = 24 := by
    rw [← @Nat.card_eq_fintype_card (RightCoset subK0) fQ, card_quotientK0]
  have hu_len : (w.map Move.toGen).length = @Fintype.card (RightCoset subK0) fQ := by
    rw [hcard24, List.length_map, hlen]
  have hu_nd := nodup_quotientK0_prefixes a₀ w hnd
  have hg_mem := conj_mem_subK0_of_k0Trace_last a₀ w hlast
  have hcov : ∀ i : Fin 6, (cycles i).IsCycle ∧ (cycles i).length = 120 := by
    intro i
    have hc := @cycleCover_of_monodromy_order PuzzleGroup _ subK0 fQ (by rw [hcard24]; decide)
      genSetG a₀ (w.map Move.toGen) hu_len hu_nd hg_mem 5 (by decide) hp5 hp_inj (fiberRep6 i)
      (map_toGen_replicate_mem_genSetG w 5) hrep_prod
    rw [hcard24] at hc
    exact ⟨hc.1, hc.2⟩
  have hinv_snd : (puzzleToTuple a₀⁻¹).2 = (0, 0) := by
    have hmul1 : puzzleToTuple (a₀ * a₀⁻¹) = puzzleToTuple 1 := by rw [mul_inv_cancel]
    rw [puzzleToTuple_mul, puzzleToTuple_one] at hmul1
    have h21 : (puzzleToTuple a₀).2.1 + (puzzleToTuple a₀⁻¹).2.1 = 0 :=
      congrArg (fun t : PuzzleTuple ↦ t.2.1) hmul1
    have h22 : (puzzleToTuple a₀).2.2 + (puzzleToTuple a₀⁻¹).2.2 = 0 :=
      congrArg (fun t : PuzzleTuple ↦ t.2.2) hmul1
    have ha1 : (puzzleToTuple a₀).2.1 = 0 := congrArg Prod.fst ha₀_snd
    have ha2 : (puzzleToTuple a₀).2.2 = 0 := congrArg Prod.snd ha₀_snd
    rw [ha1, zero_add] at h21
    rw [ha2, zero_add] at h22
    exact Prod.ext h21 h22
  have hg_snd : (puzzleToTuple (a₀ * wordProd (w.map Move.toGen) * a₀⁻¹)).2 = (0, 0) := by
    rw [puzzleToTuple_mul, puzzleToTuple_mul]
    have ha1 : (puzzleToTuple a₀).2.1 = 0 := congrArg Prod.fst ha₀_snd
    have ha2 : (puzzleToTuple a₀).2.2 = 0 := congrArg Prod.snd ha₀_snd
    have hp1 : (puzzleToTuple (wordProd (w.map Move.toGen))).2.1 = 0 := congrArg Prod.fst hp_snd
    have hp2 : (puzzleToTuple (wordProd (w.map Move.toGen))).2.2 = 0 := congrArg Prod.snd hp_snd
    have hi1 : (puzzleToTuple a₀⁻¹).2.1 = 0 := congrArg Prod.fst hinv_snd
    have hi2 : (puzzleToTuple a₀⁻¹).2.2 = 0 := congrArg Prod.snd hinv_snd
    refine Prod.ext ?_ ?_
    · change (puzzleToTuple a₀).2.1 + (puzzleToTuple (wordProd (w.map Move.toGen))).2.1 +
        (puzzleToTuple a₀⁻¹).2.1 = 0
      rw [ha1, hp1, hi1]; rfl
    · change (puzzleToTuple a₀).2.2 + (puzzleToTuple (wordProd (w.map Move.toGen))).2.2 +
        (puzzleToTuple a₀⁻¹).2.2 = 0
      rw [ha2, hp2, hi2]; rfl
  have hgpow_snd : ∀ r : ℕ,
      (puzzleToTuple ((a₀ * wordProd (w.map Move.toGen) * a₀⁻¹) ^ r)).2 = (0, 0) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ, puzzleToTuple_mul]
      have h1 : (puzzleToTuple ((a₀ * wordProd (w.map Move.toGen) * a₀⁻¹) ^ r)).2.1 = 0 :=
        congrArg Prod.fst ih
      have h2 : (puzzleToTuple ((a₀ * wordProd (w.map Move.toGen) * a₀⁻¹) ^ r)).2.2 = 0 :=
        congrArg Prod.snd ih
      have g1 : (puzzleToTuple (a₀ * wordProd (w.map Move.toGen) * a₀⁻¹)).2.1 = 0 :=
        congrArg Prod.fst hg_snd
      have g2 : (puzzleToTuple (a₀ * wordProd (w.map Move.toGen) * a₀⁻¹)).2.2 = 0 :=
        congrArg Prod.snd hg_snd
      refine Prod.ext ?_ ?_
      · change _ + _ = (0 : ZMod 2); rw [h1, g1, add_zero]
      · change _ + _ = (0 : ZMod 3); rw [h2, g2, add_zero]
  have hdisj : ∀ i j : Fin 6, i ≠ j → List.Disjoint (cycles i).support (cycles j).support := by
    intro i j hij
    refine disjoint_cycleCover_of_not_orbit subK0 a₀ (w.map Move.toGen) hu_nd hg_mem
      5 (by decide) hp5 (fiberRep6 i) (fiberRep6 j) ?_
      (map_toGen_replicate_mem_genSetG w 5) hrep_prod
    intro r _ heq
    have ht := congrArg (fun z : PuzzleGroup ↦ (puzzleToTuple z).2) heq
    rw [puzzleToTuple_mul] at ht
    have hr1 : (puzzleToTuple ((a₀ * wordProd (w.map Move.toGen) * a₀⁻¹) ^ r)).2.1 = 0 :=
      congrArg Prod.fst (hgpow_snd r)
    have hr2 : (puzzleToTuple ((a₀ * wordProd (w.map Move.toGen) * a₀⁻¹) ^ r)).2.2 = 0 :=
      congrArg Prod.snd (hgpow_snd r)
    have ht1 : (puzzleToTuple (fiberRep6 i : PuzzleGroup)).2.1 +
        (puzzleToTuple ((a₀ * wordProd (w.map Move.toGen) * a₀⁻¹) ^ r)).2.1 =
        (puzzleToTuple (fiberRep6 j : PuzzleGroup)).2.1 := congrArg Prod.fst ht
    have ht2 : (puzzleToTuple (fiberRep6 i : PuzzleGroup)).2.2 +
        (puzzleToTuple ((a₀ * wordProd (w.map Move.toGen) * a₀⁻¹) ^ r)).2.2 =
        (puzzleToTuple (fiberRep6 j : PuzzleGroup)).2.2 := congrArg Prod.snd ht
    rw [hr1, add_zero] at ht1
    rw [hr2, add_zero] at ht2
    have hpair : (puzzleToTuple (fiberRep6 i : PuzzleGroup)).2 =
        (puzzleToTuple (fiberRep6 j : PuzzleGroup)).2 := Prod.ext ht1 ht2
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | exact absurd hpair (by decide)
  refine ⟨isVertexDisjointCycleCover_of_card_eq _ cycles (fun i ↦ (hcov i).1)
    (fun i ↦ (hcov i).2) hdisj (by rw [card_puzzleGroup]), fun i ↦ (hcov i).2⟩

/-- Product of `table3Row3` in `PuzzleTuple` coordinates: `((4, 3, 1, 0, 2), 0, 0)`. -/
theorem puzzleToTuple_wordProd_table3Row3 :
    puzzleToTuple (wordProd (table3Row3.map Move.toGen)) = ((4, 3, 1, 0, 2), 0, 0) := by
  rw [puzzleToTuple_wordProd_map]; decide

/-- Product of `table3Row4` in `PuzzleTuple` coordinates: `((1, 4, 3, 0, 2), 0, 0)`. -/
theorem puzzleToTuple_wordProd_table3Row4 :
    puzzleToTuple (wordProd (table3Row4.map Move.toGen)) = ((1, 4, 3, 0, 2), 0, 0) := by
  rw [puzzleToTuple_wordProd_map]; decide

private lemma wordProd_table3Row3_pow_five :
    wordProd (table3Row3.map Move.toGen) ^ 5 = 1 := by
  apply puzzleToTuple_injective
  rw [puzzleToTuple_pow, puzzleToTuple_wordProd_table3Row3, puzzleToTuple_one]; decide

private lemma wordProd_table3Row3_pow_inj {k₁ k₂ : ℕ} (hk₁ : k₁ < 5) (hk₂ : k₂ < 5)
    (heq : wordProd (table3Row3.map Move.toGen) ^ k₁ =
      wordProd (table3Row3.map Move.toGen) ^ k₂) : k₁ = k₂ := by
  have ht := congrArg puzzleToTuple heq
  rw [puzzleToTuple_pow, puzzleToTuple_pow, puzzleToTuple_wordProd_table3Row3] at ht
  interval_cases k₁ <;> interval_cases k₂ <;> first | rfl | exact absurd ht (by decide)

private lemma wordProd_table3Row4_pow_five :
    wordProd (table3Row4.map Move.toGen) ^ 5 = 1 := by
  apply puzzleToTuple_injective
  rw [puzzleToTuple_pow, puzzleToTuple_wordProd_table3Row4, puzzleToTuple_one]; decide

private lemma wordProd_table3Row4_pow_inj {k₁ k₂ : ℕ} (hk₁ : k₁ < 5) (hk₂ : k₂ < 5)
    (heq : wordProd (table3Row4.map Move.toGen) ^ k₁ =
      wordProd (table3Row4.map Move.toGen) ^ k₂) : k₁ = k₂ := by
  have ht := congrArg puzzleToTuple heq
  rw [puzzleToTuple_pow, puzzleToTuple_pow, puzzleToTuple_wordProd_table3Row4] at ht
  interval_cases k₁ <;> interval_cases k₂ <;> first | rfl | exact absurd ht (by decide)

lemma wordProd_replicate5_table3Row2 :
    wordProd ((List.replicate 5 (table3Row2.map Move.toGen)).flatten) = 1 := by
  rw [wordProd_replicate_eq_pow, wordProd_table3Row2_pow_five]

lemma wordProd_replicate5_table3Row3 :
    wordProd ((List.replicate 5 (table3Row3.map Move.toGen)).flatten) = 1 := by
  rw [wordProd_replicate_eq_pow, wordProd_table3Row3_pow_five]

lemma wordProd_replicate5_table3Row4 :
    wordProd ((List.replicate 5 (table3Row4.map Move.toGen)).flatten) = 1 := by
  rw [wordProd_replicate_eq_pow, wordProd_table3Row4_pow_five]

/-- Six $120$-step lifted cycles of `table3Row2` in `SimpleGraph.mulCayley genSetG`. -/
def liftCycleRow2 (i : Fin 6) :
    (SimpleGraph.mulCayley genSetG).Walk ((fiberRep6 i : PuzzleGroup) * 1)
      ((fiberRep6 i : PuzzleGroup) * 1) :=
  (mulCayleyWalkOfWord ((fiberRep6 i : PuzzleGroup) * 1)
    ((List.replicate 5 (table3Row2.map Move.toGen)).flatten)
    (map_toGen_replicate_mem_genSetG table3Row2 5)).copy rfl
    (by rw [wordProd_replicate5_table3Row2, mul_one])

/-- Six $120$-step lifted cycles of `table3Row3` in `SimpleGraph.mulCayley genSetG`. -/
def liftCycleRow3 (i : Fin 6) :
    (SimpleGraph.mulCayley genSetG).Walk ((fiberRep6 i : PuzzleGroup) * baseRow3)
      ((fiberRep6 i : PuzzleGroup) * baseRow3) :=
  (mulCayleyWalkOfWord ((fiberRep6 i : PuzzleGroup) * baseRow3)
    ((List.replicate 5 (table3Row3.map Move.toGen)).flatten)
    (map_toGen_replicate_mem_genSetG table3Row3 5)).copy rfl
    (by rw [wordProd_replicate5_table3Row3, mul_one])

/-- Six $120$-step lifted cycles of `table3Row4` in `SimpleGraph.mulCayley genSetG`. -/
def liftCycleRow4 (i : Fin 6) :
    (SimpleGraph.mulCayley genSetG).Walk ((fiberRep6 i : PuzzleGroup) * baseRow4)
      ((fiberRep6 i : PuzzleGroup) * baseRow4) :=
  (mulCayleyWalkOfWord ((fiberRep6 i : PuzzleGroup) * baseRow4)
    ((List.replicate 5 (table3Row4.map Move.toGen)).flatten)
    (map_toGen_replicate_mem_genSetG table3Row4 5)).copy rfl
    (by rw [wordProd_replicate5_table3Row4, mul_one])

/-- Mapped $120$-step lifted cycles of `table3Row2` in `puzGraph cylindricalGrid2x3 0`. -/
noncomputable def liftCycleRow2Puz (i : Fin 6) :
    (puzGraph cylindricalGrid2x3 (0 : Fin 6)).Walk
      (puzGraphIsoMulCayley.symm ((fiberRep6 i : PuzzleGroup) * 1))
      (puzGraphIsoMulCayley.symm ((fiberRep6 i : PuzzleGroup) * 1)) :=
  (liftCycleRow2 i).map puzGraphIsoMulCayley.symm.toHom

/-- Mapped $120$-step lifted cycles of `table3Row3` in `puzGraph cylindricalGrid2x3 0`. -/
noncomputable def liftCycleRow3Puz (i : Fin 6) :
    (puzGraph cylindricalGrid2x3 (0 : Fin 6)).Walk
      (puzGraphIsoMulCayley.symm ((fiberRep6 i : PuzzleGroup) * baseRow3))
      (puzGraphIsoMulCayley.symm ((fiberRep6 i : PuzzleGroup) * baseRow3)) :=
  (liftCycleRow3 i).map puzGraphIsoMulCayley.symm.toHom

/-- Mapped $120$-step lifted cycles of `table3Row4` in `puzGraph cylindricalGrid2x3 0`. -/
noncomputable def liftCycleRow4Puz (i : Fin 6) :
    (puzGraph cylindricalGrid2x3 (0 : Fin 6)).Walk
      (puzGraphIsoMulCayley.symm ((fiberRep6 i : PuzzleGroup) * baseRow4))
      (puzGraphIsoMulCayley.symm ((fiberRep6 i : PuzzleGroup) * baseRow4)) :=
  (liftCycleRow4 i).map puzGraphIsoMulCayley.symm.toHom

/-- Sharp repaired theorem for `table3Row2`: `table3Row2` lifts to a vertex-disjoint $6$-cycle
cover of `SimpleGraph.mulCayley genSetG` consisting of six simple cycles of length $120$. -/
theorem table3Row2_six_cycle_cover :
    IsVertexDisjointCycleCover (SimpleGraph.mulCayley genSetG)
      (fun i ↦ (fiberRep6 i : PuzzleGroup) * 1) liftCycleRow2 ∧
    ∀ i : Fin 6, (liftCycleRow2 i).length = 120 :=
  six_cycle_cover_of_order5 1 rfl table3Row2 rfl rfl (by decide) wordProd_table3Row2_pow_five
    (fun _ h₁ _ h₂ ↦ wordProd_table3Row2_pow_inj h₁ h₂)
    (by rw [puzzleToTuple_wordProd_table3Row2]) wordProd_replicate5_table3Row2

/-- `table3Row3` lifts to a vertex-disjoint $6$-cycle cover of `SimpleGraph.mulCayley genSetG`
consisting of six simple cycles of length $120$. -/
theorem table3Row3_six_cycle_cover :
    IsVertexDisjointCycleCover (SimpleGraph.mulCayley genSetG)
      (fun i ↦ (fiberRep6 i : PuzzleGroup) * baseRow3) liftCycleRow3 ∧
    ∀ i : Fin 6, (liftCycleRow3 i).length = 120 :=
  six_cycle_cover_of_order5 baseRow3 (by decide) table3Row3 rfl (by decide) (by decide)
    wordProd_table3Row3_pow_five (fun _ h₁ _ h₂ ↦ wordProd_table3Row3_pow_inj h₁ h₂)
    (by rw [puzzleToTuple_wordProd_table3Row3]) wordProd_replicate5_table3Row3

/-- `table3Row4` lifts to a vertex-disjoint $6$-cycle cover of `SimpleGraph.mulCayley genSetG`
consisting of six simple cycles of length $120$. -/
theorem table3Row4_six_cycle_cover :
    IsVertexDisjointCycleCover (SimpleGraph.mulCayley genSetG)
      (fun i ↦ (fiberRep6 i : PuzzleGroup) * baseRow4) liftCycleRow4 ∧
    ∀ i : Fin 6, (liftCycleRow4 i).length = 120 :=
  six_cycle_cover_of_order5 baseRow4 (by decide) table3Row4 rfl (by decide) (by decide)
    wordProd_table3Row4_pow_five (fun _ h₁ _ h₂ ↦ wordProd_table3Row4_pow_inj h₁ h₂)
    (by rw [puzzleToTuple_wordProd_table3Row4]) wordProd_replicate5_table3Row4

/-- State-graph $6$-cycle cover lift of `table3Row2` on `puzGraph cylindricalGrid2x3 0`. -/
theorem table3Row2_six_cycle_cover_puzGraph :
    IsVertexDisjointCycleCover (puzGraph cylindricalGrid2x3 (0 : Fin 6))
      (fun i ↦ puzGraphIsoMulCayley.symm ((fiberRep6 i : PuzzleGroup) * 1))
      liftCycleRow2Puz ∧
    ∀ i : Fin 6, (liftCycleRow2Puz i).length = 120 :=
  ⟨table3Row2_six_cycle_cover.1.map_iso puzGraphIsoMulCayley.symm, fun i ↦ by
    rw [liftCycleRow2Puz, SimpleGraph.Walk.length_map, table3Row2_six_cycle_cover.2 i]⟩

/-- State-graph $6$-cycle cover lift of `table3Row3` on `puzGraph cylindricalGrid2x3 0`. -/
theorem table3Row3_six_cycle_cover_puzGraph :
    IsVertexDisjointCycleCover (puzGraph cylindricalGrid2x3 (0 : Fin 6))
      (fun i ↦ puzGraphIsoMulCayley.symm ((fiberRep6 i : PuzzleGroup) * baseRow3))
      liftCycleRow3Puz ∧
    ∀ i : Fin 6, (liftCycleRow3Puz i).length = 120 :=
  ⟨table3Row3_six_cycle_cover.1.map_iso puzGraphIsoMulCayley.symm, fun i ↦ by
    rw [liftCycleRow3Puz, SimpleGraph.Walk.length_map, table3Row3_six_cycle_cover.2 i]⟩

/-- State-graph $6$-cycle cover lift of `table3Row4` on `puzGraph cylindricalGrid2x3 0`. -/
theorem table3Row4_six_cycle_cover_puzGraph :
    IsVertexDisjointCycleCover (puzGraph cylindricalGrid2x3 (0 : Fin 6))
      (fun i ↦ puzGraphIsoMulCayley.symm ((fiberRep6 i : PuzzleGroup) * baseRow4))
      liftCycleRow4Puz ∧
    ∀ i : Fin 6, (liftCycleRow4Puz i).length = 120 :=
  ⟨table3Row4_six_cycle_cover.1.map_iso puzGraphIsoMulCayley.symm, fun i ↦ by
    rw [liftCycleRow4Puz, SimpleGraph.Walk.length_map, table3Row4_six_cycle_cover.2 i]⟩

end Papers.arxiv_2507_03926
