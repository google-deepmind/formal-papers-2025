module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kai
   Liang, "Solving Tiling Enumeration Problems by Tensor Network Contractions", arXiv:2503.17698
   (v4), https://arxiv.org/abs/2503.17698. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2503_17698.PolyominoShapes

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Prime.Defs

/-!
# One-Sided Tetrominoes, Pentominoes, Completeness, and Area-Divisibility Theorems

This module builds on `Papers.arxiv_2503_17698.PolyominoShapes` to formalize:
1. Non-cut vertex removal (`exists_erase_isNOmino`) and inductive polyomino growth completeness.
2. The 7 one-sided tetrominoes (`tetL, tetJ, tetZ, tetS, tetT, tetI, tetO`), their pairwise
   non-congruence, exact rotational orientation counts (`4, 4, 2, 2, 4, 2, 1`), total `19` fixed
   orientations, and completeness (`exists_mem_tetrominoSet_rotCongruent`).
3. The 18 one-sided pentominoes (`pentL, ..., pentW`), their pairwise non-congruence, exact
   rotational orientation counts, total `63` fixed orientations, and completeness
   (`exists_mem_pentominoSet_rotCongruent`).
4. Area-divisibility obstructions for tetromino and pentomino tilings on rectangular chessboards.

## Main declarations

- **Tetrominoes**: `tetL`, `tetJ`, `tetZ`, `tetS`, `tetT`, `tetI`, `tetO`, `tetrominoList`,
  `tetrominoSet`, `tetrominoFixedSet`, `isNOmino_of_mem_tetrominoSet`,
  `pairwise_not_rotCongruent_tetrominoList`, `card_rotOrientations_tetrominoes`,
  `card_tetrominoFixedSet`, `exists_mem_tetrominoSet_rotCongruent`.
- **Pentominoes**: `pentL`, `pentL'`, `pentY`, `pentY'`, `pentP`, `pentP'`, `pentN`, `pentN'`,
  `pentZ`, `pentZ'`, `pentF`, `pentF'`, `pentT`, `pentI`, `pentX`, `pentU`, `pentV`, `pentW`,
  `pentominoList`, `pentominoSet`, `pentominoFixedSet`, `isNOmino_of_mem_pentominoSet`,
  `pairwise_not_rotCongruent_pentominoList`, `card_rotOrientations_pentominoes`,
  `card_pentominoFixedSet`, `exists_mem_pentominoSet_rotCongruent`.
- **Divisibility obstructions**: `polyominoTilingCount_tetrominoSet_eq_zero`,
  `polyominoTilingCount_pentominoSet_eq_zero`.

## Source correspondence

- `TilEnumbyTNC_prepv1.tex` (`arXiv:2503.17698`):
  - Subsection 4.3 (lines 1451–1478): the 7 one-sided tetrominoes (`L, J, Z, S, T, I, O`) and
    their orientation multiplicities.
  - Subsection 4.4 (lines 1561–1623, 1724): the 18 one-sided pentominoes and the necessary
    divisibility condition $5 \mid l \lor 5 \mid h$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17698

open Combinatorics.Grid

/-! ### Non-cut vertex removal and inductive polyomino growth -/

section GrowthCompleteness

/-- Every $(n + 1)$-omino $P$ with $n \ge 1$ contains a cell $v \in P$ whose removal leaves an
$n$-omino `P.erase v` adjacent to $v$. -/
private theorem exists_erase_isNOmino {n : ℕ} (hn : 1 ≤ n) {P : Finset (ℤ × ℤ)}
    (hP : IsNOmino (n + 1) P) :
    ∃ v ∈ P, IsNOmino n (P.erase v) ∧ ∃ w ∈ P.erase v, gridGraphZ2.Adj v w := by
  classical
  obtain ⟨r, hrP⟩ := hP.isPolyomino.nonempty
  let G := polyominoGraph P; have hconn := hP.isPolyomino.connected; let r' : P := ⟨r, hrP⟩
  obtain ⟨v', _, hv'max⟩ :=
    Finset.exists_max_image Finset.univ (fun u : P ↦ G.dist r' u) ⟨r', Finset.mem_univ r'⟩
  have hv'ne : v' ≠ r' := fun heq ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (show 1 < P.card by rw [hP.card_eq]; omega)
    obtain ⟨u, huP, hune⟩ : ∃ u ∈ P, u ≠ r :=
      if har : a = r then ⟨b, hb, har ▸ hab.symm⟩ else ⟨a, ha, har⟩
    have hne0 : G.dist r' ⟨u, huP⟩ ≠ 0 := fun h0 ↦
      (G.dist_eq_zero_iff_eq_or_not_reachable.mp h0).elim
        (fun hru ↦ hune (congrArg Subtype.val hru).symm) fun hnr ↦ hnr (hconn r' ⟨u, huP⟩)
    have hle := hv'max ⟨u, huP⟩ (Finset.mem_univ _); rw [heq, SimpleGraph.dist_self] at hle; omega
  obtain ⟨pv, _⟩ := hconn.exists_walk_length_eq_dist r' v'
  let w' : P := pv.penultimate
  have hwadj : G.Adj w' v' := pv.adj_penultimate fun hnil ↦ hv'ne hnil.eq.symm
  have hwne : w'.1 ≠ v'.1 := fun h ↦ G.loopless.irrefl v' (Subtype.ext h ▸ hwadj)
  refine ⟨v'.1, v'.2, ⟨⟨⟨w'.1, Finset.mem_erase.mpr ⟨hwne, w'.2⟩⟩, ?_⟩,
      by rw [Finset.card_erase_of_mem v'.2, hP.card_eq]; omega⟩,
    w'.1, Finset.mem_erase.mpr ⟨hwne, w'.2⟩, hwadj.symm⟩
  have hr_mem : r ∈ P.erase v'.1 :=
    Finset.mem_erase.mpr ⟨fun h ↦ hv'ne (Subtype.ext h.symm), hrP⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨⟨r, hr_mem⟩, fun u ↦ ?_⟩
  let u' : P := ⟨u.1, Finset.mem_of_mem_erase u.2⟩
  have hu'ne : u' ≠ v' := fun h ↦ (Finset.mem_erase.mp u.2).1 (congrArg Subtype.val h)
  obtain ⟨pu, hpu_len⟩ := hconn.exists_walk_length_eq_dist r' u'
  have hnotmem : v' ∉ pu.support := fun hv_sup ↦ by
    have hsplit := congrArg SimpleGraph.Walk.length (pu.take_spec hv_sup)
    rw [SimpleGraph.Walk.length_append] at hsplit
    have hdrop_pos : 0 < (pu.dropUntil v' hv_sup).length := by
      by_contra h0
      exact hu'ne (SimpleGraph.Walk.length_eq_zero_iff.mp (by omega :
        (pu.dropUntil v' hv_sup).length = 0)).eq.symm
    have hdist_le := G.dist_le (pu.takeUntil v' hv_sup)
    have hmax : G.dist r' u' ≤ G.dist r' v' := hv'max u' (Finset.mem_univ _)
    have hle_len : (pu.takeUntil v' hv_sup).length + (pu.dropUntil v' hv_sup).length =
        G.dist r' u' := hsplit.trans hpu_len
    omega
  have hlift : ∀ {a b : P} (p : G.Walk a b), v' ∉ p.support →
      ∀ (ha : a.1 ∈ P.erase v'.1) (hb : b.1 ∈ P.erase v'.1),
        (polyominoGraph (P.erase v'.1)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b p; induction p with
    | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
    | @cons a c b hac p' ih =>
      intro hnm ha hb
      have hc_ne : c ≠ v' := fun h ↦ hnm (h ▸ List.mem_cons_of_mem _ p'.start_mem_support)
      have hc_mem : c.1 ∈ P.erase v'.1 :=
        Finset.mem_erase.mpr ⟨fun h ↦ hc_ne (Subtype.ext h), c.2⟩
      have hstep : (polyominoGraph (P.erase v'.1)).Adj ⟨a.1, ha⟩ ⟨c.1, hc_mem⟩ := hac
      exact hstep.reachable.trans (ih (fun h ↦ hnm (List.mem_cons_of_mem _ h)) hc_mem hb)
  exact hlift pu hnotmem hr_mem u.2

private def growList (L : List (ℤ × ℤ)) : List (List (ℤ × ℤ)) :=
  dedupFast (L.flatMap fun u ↦
    [(u.1 + 1, u.2), (u.1 - 1, u.2), (u.1, u.2 + 1), (u.1, u.2 - 1)].filterMap fun v ↦
      if v ∈ L then none else some (normList (v :: L)))

private def growFamily (F : List (List (ℤ × ℤ))) : List (List (ℤ × ℤ)) :=
  dedupFast (F.flatMap growList)

private lemma mem_growFamily_of_erase {F : List (List (ℤ × ℤ))} {P : Finset (ℤ × ℤ)}
    {v w : ℤ × ℤ} (hv : v ∈ P) (hw : w ∈ P.erase v) (hadj : gridGraphZ2.Adj v w)
    (hprev : ∃ L ∈ F, L.toFinset = normalizePoly (P.erase v)) :
    ∃ L' ∈ growFamily F, L'.toFinset = normalizePoly P := by
  obtain ⟨L, hLF, hL⟩ := hprev
  obtain ⟨t, ht⟩ := exists_translate_eq_of_normalizePoly_eq (show
    normalizePoly (P.erase v) = normalizePoly L.toFinset by rw [hL, normalizePoly_idempotent])
  let v' : ℤ × ℤ := v + t; let w' : ℤ × ℤ := w + t
  have hw'_mem : w' ∈ L := by
    rw [← List.mem_toFinset, ← ht]; exact Finset.mem_map.mpr ⟨w, hw, rfl⟩
  have hv'_not : v' ∉ L := fun hmem ↦ by
    rw [← List.mem_toFinset, ← ht, Finset.mem_map] at hmem; obtain ⟨u, hu, hut⟩ := hmem
    have h1 := congrArg Prod.fst hut; have h2 := congrArg Prod.snd hut; dsimp [v'] at h1 h2
    exact (Finset.mem_erase.mp hu).1 (Prod.ext (by omega) (by omega))
  have hv'_nbr :
      v' ∈ [(w'.1 + 1, w'.2), (w'.1 - 1, w'.2), (w'.1, w'.2 + 1), (w'.1, w'.2 - 1)] := by
    have hadj' : (v.1 - w.1).natAbs + (v.2 - w.2).natAbs = 1 := hadj
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff, v', w',
      Prod.fst_add, Prod.snd_add]; omega
  refine ⟨normList (v' :: L), ?_, ?_⟩
  · rw [growFamily, mem_dedupFast, List.mem_flatMap]
    exact ⟨L, hLF, mem_dedupFast.mpr (List.mem_flatMap.mpr
      ⟨w', hw'_mem, List.mem_filterMap.mpr ⟨v', hv'_nbr, by simp [hv'_not]⟩⟩)⟩
  · rw [toFinset_normList, List.toFinset_cons, ← ht]
    have hins : insert v' ((P.erase v).map (translateEquiv t).toEmbedding) =
        P.map (translateEquiv t).toEmbedding := by
      ext u; simp only [Finset.mem_insert, Finset.mem_map, Equiv.toEmbedding_apply,
        translateEquiv_apply, Finset.mem_erase, v']
      exact ⟨fun h ↦ h.elim (fun heq ↦ ⟨v, hv, heq.symm⟩) fun ⟨a, ⟨_, haP⟩, h⟩ ↦ ⟨a, haP, h⟩,
        fun ⟨a, haP, h⟩ ↦ if hav : a = v then Or.inl (by subst hav; exact h.symm)
          else Or.inr ⟨a, ⟨hav, haP⟩, h⟩⟩
    rw [hins, normalizePoly_translate]

private def fixed3Lists : List (List (ℤ × ℤ)) := growFamily (growFamily [[(0, 0)]])

private lemma exists_fixed3List_of_isNOmino {P : Finset (ℤ × ℤ)} (hP : IsNOmino 3 P) :
    ∃ L ∈ fixed3Lists, L.toFinset = normalizePoly P := by
  obtain ⟨v₃, hv₃, hP₂, w₃, hw₃, hadj₃⟩ := exists_erase_isNOmino (n := 2) (by omega) hP
  obtain ⟨v₂, hv₂, hP₁, w₂, hw₂, hadj₂⟩ := exists_erase_isNOmino (n := 1) le_rfl hP₂
  have h1 : ∃ L ∈ ([[(0, 0)]] : List (List (ℤ × ℤ))),
      L.toFinset = normalizePoly ((P.erase v₃).erase v₂) := by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hP₁.card_eq
    refine ⟨[(0, 0)], by simp, ?_⟩
    rw [hv, normalizePoly_def]; simp only [Finset.singleton_nonempty v, ↓reduceDIte]
    ext u; simp [Prod.ext_iff]
  exact mem_growFamily_of_erase hv₃ hw₃ hadj₃ (mem_growFamily_of_erase hv₂ hw₂ hadj₂ h1)

private lemma card_biUnion_rotOrientations_eq_explicit (raw ex : List (List (ℤ × ℤ)))
    (h1 : raw.all (fun T ↦ (normOrientList T).all fun X ↦ X ∈ ex) = true)
    (h2 : ex.all (fun X ↦ raw.any fun T ↦ X ∈ normOrientList T) = true)
    (hnd : ex.Nodup)
    (hsorted : ex.all (fun X ↦ X.Pairwise (fun a b ↦ lexLt a b = true)) = true) :
    ((raw.map List.toFinset).toFinset.biUnion rotOrientations).card = ex.length := by
  have himg : ex.toFinset.image List.toFinset =
      (raw.map List.toFinset).toFinset.biUnion rotOrientations := by
    ext Q; simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_biUnion, List.mem_map]
    constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨T, hT, hXT⟩ := List.any_eq_true.mp (List.all_eq_true.mp h2 X hX)
      refine ⟨T.toFinset, ⟨T, hT, rfl⟩, ?_⟩
      rw [← toFinset_normOrientList T]
      exact Finset.mem_image.mpr ⟨X, List.mem_toFinset.mpr (by simpa using hXT), rfl⟩
    · rintro ⟨_, ⟨T, hT, rfl⟩, hQT⟩
      rw [← toFinset_normOrientList T, Finset.mem_image] at hQT; obtain ⟨X, hXT, rfl⟩ := hQT
      have hXin := List.all_eq_true.mp (List.all_eq_true.mp h1 T hT) X (List.mem_toFinset.mp hXT)
      exact ⟨X, by simpa using hXin, rfl⟩
  rw [← himg, Finset.card_image_of_injOn]
  · exact List.toFinset_card_of_nodup hnd
  · intro A hA B hB hEq
    have hPA := List.all_eq_true.mp hsorted A (List.mem_toFinset.mp hA)
    have hPB := List.all_eq_true.mp hsorted B (List.mem_toFinset.mp hB)
    have hirr : ∀ a b, lexLt a b = true → lexLt b a = true → False := fun a b h1 h2 ↦ by
      rw [lexLt_iff] at h1 h2; omega
    have huniq : ∀ {L₁ L₂ : List (ℤ × ℤ)},
        (L₁.Pairwise fun a b ↦ lexLt a b = true) → (L₂.Pairwise fun a b ↦ lexLt a b = true) →
        (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂ := by
      intro L₁; induction L₁ with
      | nil =>
        intro L₂ _ _ hiff; cases L₂ with
        | nil => rfl
        | cons b _ => exact False.elim (List.not_mem_nil ((hiff b).mpr List.mem_cons_self))
      | cons a as ih =>
        intro L₂ ha1 hb2 hiff; cases L₂ with
        | nil => exact False.elim (List.not_mem_nil ((hiff a).mp List.mem_cons_self))
        | cons b bs =>
          obtain ⟨ha, has⟩ := List.pairwise_cons.mp ha1
          obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp hb2
          have hab : a = b := by
            rcases List.mem_cons.mp ((hiff a).mp List.mem_cons_self) with rfl | h_bs
            · rfl
            · rcases List.mem_cons.mp ((hiff b).mpr List.mem_cons_self) with rfl | h_as
              · rfl
              · exact False.elim (hirr a b (ha b h_as) (hb a h_bs))
          subst hab; congr 1; refine ih has hbs fun x ↦ ?_
          by_cases hx : x = a
          · subst hx
            exact ⟨fun hm ↦ False.elim (hirr x x (ha x hm) (ha x hm)),
              fun hm ↦ False.elim (hirr x x (hb x hm) (hb x hm))⟩
          · have := hiff x; simp only [List.mem_cons, hx, false_or] at this; exact this
    exact huniq (of_decide_eq_true hPA) (of_decide_eq_true hPB) fun x ↦ by
      simpa [List.mem_toFinset] using Finset.ext_iff.mp hEq x

private def decodeGrid (k : ℕ) (n : ℕ) : List (ℤ × ℤ) :=
  (List.range k).map fun i ↦
    let d := (n / 25 ^ i) % 25
    (((d / 5 : ℕ) : ℤ), ((d % 5 : ℕ) : ℤ))

end GrowthCompleteness

/-! ### One-sided tetrominoes (Subsection 4.3: 7 shapes, 19 fixed orientations) -/

section Tetrominoes

/-- The L-tetromino $\{(0, 2), (0, 1), (0, 0), (1, 0)\}$ ($\circlearrowleft_4$). -/
def tetL : Finset (ℤ × ℤ) := ([(0, 2), (0, 1), (0, 0), (1, 0)] : List (ℤ × ℤ)).toFinset
/-- The J-tetromino $\{(0, 0), (1, 0), (1, 1), (1, 2)\}$ ($\circlearrowleft_4$). -/
def tetJ : Finset (ℤ × ℤ) := ([(0, 0), (1, 0), (1, 1), (1, 2)] : List (ℤ × ℤ)).toFinset
/-- The Z-tetromino $\{(0, 0), (0, 1), (1, 1), (1, 2)\}$ ($\circlearrowleft_2$). -/
def tetZ : Finset (ℤ × ℤ) := ([(0, 0), (0, 1), (1, 1), (1, 2)] : List (ℤ × ℤ)).toFinset
/-- The S-tetromino $\{(0, 2), (0, 1), (1, 1), (1, 0)\}$ ($\circlearrowleft_2$). -/
def tetS : Finset (ℤ × ℤ) := ([(0, 2), (0, 1), (1, 1), (1, 0)] : List (ℤ × ℤ)).toFinset
/-- The T-tetromino $\{(0, 0), (0, 2), (1, 1), (0, 1)\}$ ($\circlearrowleft_4$). -/
def tetT : Finset (ℤ × ℤ) := ([(0, 0), (0, 2), (1, 1), (0, 1)] : List (ℤ × ℤ)).toFinset
/-- The I-tetromino $\{(0, 0), (0, 1), (0, 2), (0, 3)\}$ ($\circlearrowleft_2$). -/
def tetI : Finset (ℤ × ℤ) := ([(0, 0), (0, 1), (0, 2), (0, 3)] : List (ℤ × ℤ)).toFinset
/-- The O-tetromino $\{(0, 0), (0, 1), (1, 0), (1, 1)\}$ ($\circlearrowleft_1$). -/
def tetO : Finset (ℤ × ℤ) := ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (ℤ × ℤ)).toFinset

private def tetrominoRawList : List (List (ℤ × ℤ)) :=
  [[(0, 2), (0, 1), (0, 0), (1, 0)], [(0, 0), (1, 0), (1, 1), (1, 2)],
   [(0, 0), (0, 1), (1, 1), (1, 2)], [(0, 2), (0, 1), (1, 1), (1, 0)],
   [(0, 0), (0, 2), (1, 1), (0, 1)], [(0, 0), (0, 1), (0, 2), (0, 3)],
   [(0, 0), (0, 1), (1, 0), (1, 1)]]

/-- Ordered list of all $7$ one-sided tetromino shapes (`L, J, Z, S, T, I, O`). -/
def tetrominoList : List (Finset (ℤ × ℤ)) := [tetL, tetJ, tetZ, tetS, tetT, tetI, tetO]
/-- The set of all $7$ one-sided tetromino shapes. -/
def tetrominoSet : Set (Finset (ℤ × ℤ)) := { P | P ∈ tetrominoList }
lemma tetrominoSet_def : tetrominoSet = { P | P ∈ tetrominoList } := rfl
@[simp, grind =] lemma mem_tetrominoSet {P : Finset (ℤ × ℤ)} :
    P ∈ tetrominoSet ↔ P ∈ tetrominoList := Iff.rfl

/-- The finite set of all normalized fixed tetrominoes. -/
def tetrominoFixedSet : Finset (Finset (ℤ × ℤ)) :=
  tetrominoList.toFinset.biUnion rotOrientations

private lemma tetrominoList_eq_map : tetrominoList = tetrominoRawList.map List.toFinset := rfl

/-- Every shape in `tetrominoSet` is a $4$-omino. -/
theorem isNOmino_of_mem_tetrominoSet {P : Finset (ℤ × ℤ)} (hP : P ∈ tetrominoSet) :
    IsNOmino 4 P := by
  have hall : tetrominoRawList.all (fun L ↦ isChainList L && decide (L.Nodup) &&
      decide (L.length = 4)) = true := by decide
  rw [mem_tetrominoSet, tetrominoList_eq_map, List.mem_map] at hP; obtain ⟨L, hL, rfl⟩ := hP
  have hLprop := List.all_eq_true.mp hall L hL
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hLprop
  exact isNOmino_toFinset_of_chain hLprop.1.1 hLprop.1.2 hLprop.2

/-- The $7$ one-sided tetrominoes are pairwise non-congruent under rotation and translation. -/
theorem pairwise_not_rotCongruent_tetrominoList :
    tetrominoList.Pairwise fun P Q ↦ ¬ RotCongruent P Q := by
  have hraw : tetrominoRawList.Pairwise fun A B ↦ normList B ∉ normOrientList A := by decide
  rw [tetrominoList_eq_map, List.pairwise_map]
  exact hraw.imp fun h ↦ not_rotCongruent_of_not_mem_normOrientList h

/-- Rotational orientation counts of the $7$ one-sided tetrominoes (`4, 4, 2, 2, 4, 2, 1`). -/
theorem card_rotOrientations_tetrominoes :
    (rotOrientations tetL).card = 4 ∧ (rotOrientations tetJ).card = 4 ∧
      (rotOrientations tetZ).card = 2 ∧ (rotOrientations tetS).card = 2 ∧
      (rotOrientations tetT).card = 4 ∧ (rotOrientations tetI).card = 2 ∧
      (rotOrientations tetO).card = 1 := by
  simp only [tetL, tetJ, tetZ, tetS, tetT, tetI, tetO,
    card_rotOrientations_eq_length_normOrientList]; decide

private def fixed4Explicit : List (List (ℤ × ℤ)) :=
  [79400, 178250, 113252, 175650, 113250, 178276, 110650, 159400, 113150, 160126, 96926,
   175750, 95025, 160125, 113251, 175751, 48150, 240750, 96900].map (decodeGrid 4)

/-- The $7$ one-sided tetrominoes generate $19$ distinct normalized fixed tetrominoes. -/
theorem card_tetrominoFixedSet : tetrominoFixedSet.card = 19 := by
  rw [tetrominoFixedSet, tetrominoList_eq_map,
    card_biUnion_rotOrientations_eq_explicit tetrominoRawList fixed4Explicit (by decide)
      (by decide) (by decide) (by decide)]
  rfl

private lemma exists_fixed4Explicit_of_isNOmino {P : Finset (ℤ × ℤ)} (hP : IsNOmino 4 P) :
    ∃ L ∈ fixed4Explicit, L.toFinset = normalizePoly P := by
  have hcover : fixed3Lists.all (fun A ↦ (growList A).all fun X ↦ X ∈ fixed4Explicit) = true := by
    decide
  obtain ⟨v, hv, hPrev, w, hw, hadj⟩ := exists_erase_isNOmino (n := 3) (by omega) hP
  obtain ⟨L, hL4, hLP⟩ := mem_growFamily_of_erase hv hw hadj (exists_fixed3List_of_isNOmino hPrev)
  rw [growFamily, mem_dedupFast, List.mem_flatMap] at hL4; obtain ⟨A, hA3, hLA⟩ := hL4
  exact ⟨L, by simpa using List.all_eq_true.mp (List.all_eq_true.mp hcover A hA3) L hLA, hLP⟩

/-- **Completeness of one-sided tetrominoes**: every $4$-omino in $\mathbb{Z} \times \mathbb{Z}$
is rotationally congruent to one of the $7$ shapes in `tetrominoSet`. -/
theorem exists_mem_tetrominoSet_rotCongruent {P : Finset (ℤ × ℤ)} (hP : IsNOmino 4 P) :
    ∃ Q ∈ tetrominoSet, RotCongruent Q P := by
  have htet : fixed4Explicit.all (fun X ↦ tetrominoRawList.any fun T ↦ X ∈ normOrientList T) =
      true := by decide
  obtain ⟨L, hL4, hLP⟩ := exists_fixed4Explicit_of_isNOmino hP
  obtain ⟨T, hT, hLT⟩ := List.any_eq_true.mp (List.all_eq_true.mp htet L hL4)
  refine ⟨T.toFinset, ?_, ?_⟩
  · rw [mem_tetrominoSet, tetrominoList_eq_map]; exact List.mem_map_of_mem hT
  · rw [rotCongruent_iff_mem_rotOrientations, ← hLP, ← toFinset_normOrientList T]
    exact Finset.mem_image.mpr ⟨L, List.mem_toFinset.mpr (by simpa using hLT), rfl⟩

end Tetrominoes

/-! ### One-sided pentominoes (Subsection 4.4: 18 shapes, 63 fixed orientations) -/

section Pentominoes

/-- The L-pentomino ($\circlearrowleft_4$). -/
def pentL : Finset (ℤ × ℤ) := ([(0, 3), (0, 2), (0, 1), (0, 0), (1, 0)] : List (ℤ × ℤ)).toFinset
/-- The reflected L'-pentomino ($\circlearrowleft_4$). -/
def pentL' : Finset (ℤ × ℤ) := ([(0, 0), (1, 0), (1, 1), (1, 2), (1, 3)] : List (ℤ × ℤ)).toFinset
/-- The Y-pentomino ($\circlearrowleft_4$). -/
def pentY : Finset (ℤ × ℤ) := ([(0, 2), (1, 3), (1, 2), (1, 1), (1, 0)] : List (ℤ × ℤ)).toFinset
/-- The reflected Y'-pentomino ($\circlearrowleft_4$). -/
def pentY' : Finset (ℤ × ℤ) := ([(1, 2), (0, 3), (0, 2), (0, 1), (0, 0)] : List (ℤ × ℤ)).toFinset
/-- The P-pentomino ($\circlearrowleft_4$). -/
def pentP : Finset (ℤ × ℤ) := ([(0, 0), (0, 1), (0, 2), (1, 2), (1, 1)] : List (ℤ × ℤ)).toFinset
/-- The reflected P'-pentomino ($\circlearrowleft_4$). -/
def pentP' : Finset (ℤ × ℤ) := ([(1, 0), (1, 1), (1, 2), (0, 2), (0, 1)] : List (ℤ × ℤ)).toFinset
/-- The N-pentomino ($\circlearrowleft_4$). -/
def pentN : Finset (ℤ × ℤ) := ([(1, 0), (1, 1), (0, 1), (0, 2), (0, 3)] : List (ℤ × ℤ)).toFinset
/-- The reflected N'-pentomino ($\circlearrowleft_4$). -/
def pentN' : Finset (ℤ × ℤ) := ([(0, 0), (0, 1), (1, 1), (1, 2), (1, 3)] : List (ℤ × ℤ)).toFinset
/-- The Z-pentomino ($\circlearrowleft_2$). -/
def pentZ : Finset (ℤ × ℤ) := ([(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)] : List (ℤ × ℤ)).toFinset
/-- The reflected Z'-pentomino ($\circlearrowleft_2$). -/
def pentZ' : Finset (ℤ × ℤ) := ([(2, 0), (2, 1), (1, 1), (0, 1), (0, 2)] : List (ℤ × ℤ)).toFinset
/-- The F-pentomino ($\circlearrowleft_4$). -/
def pentF : Finset (ℤ × ℤ) := ([(0, 0), (0, 1), (2, 1), (1, 2), (1, 1)] : List (ℤ × ℤ)).toFinset
/-- The reflected F'-pentomino ($\circlearrowleft_4$). -/
def pentF' : Finset (ℤ × ℤ) := ([(2, 0), (2, 1), (0, 1), (1, 2), (1, 1)] : List (ℤ × ℤ)).toFinset
/-- The T-pentomino ($\circlearrowleft_4$). -/
def pentT : Finset (ℤ × ℤ) := ([(0, 2), (2, 2), (1, 2), (1, 1), (1, 0)] : List (ℤ × ℤ)).toFinset
/-- The I-pentomino ($\circlearrowleft_2$). -/
def pentI : Finset (ℤ × ℤ) := ([(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] : List (ℤ × ℤ)).toFinset
/-- The X-pentomino ($\circlearrowleft_1$). -/
def pentX : Finset (ℤ × ℤ) := ([(1, 0), (0, 1), (2, 1), (1, 2), (1, 1)] : List (ℤ × ℤ)).toFinset
/-- The U-pentomino ($\circlearrowleft_4$). -/
def pentU : Finset (ℤ × ℤ) := ([(0, 1), (0, 0), (1, 0), (2, 0), (2, 1)] : List (ℤ × ℤ)).toFinset
/-- The V-pentomino ($\circlearrowleft_4$). -/
def pentV : Finset (ℤ × ℤ) := ([(0, 2), (0, 1), (0, 0), (1, 0), (2, 0)] : List (ℤ × ℤ)).toFinset
/-- The W-pentomino ($\circlearrowleft_4$). -/
def pentW : Finset (ℤ × ℤ) := ([(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)] : List (ℤ × ℤ)).toFinset

private def pentominoRawList : List (List (ℤ × ℤ)) :=
  [[(0, 3), (0, 2), (0, 1), (0, 0), (1, 0)], [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3)],
   [(0, 2), (1, 3), (1, 2), (1, 1), (1, 0)], [(1, 2), (0, 3), (0, 2), (0, 1), (0, 0)],
   [(0, 0), (0, 1), (0, 2), (1, 2), (1, 1)], [(1, 0), (1, 1), (1, 2), (0, 2), (0, 1)],
   [(1, 0), (1, 1), (0, 1), (0, 2), (0, 3)], [(0, 0), (0, 1), (1, 1), (1, 2), (1, 3)],
   [(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)], [(2, 0), (2, 1), (1, 1), (0, 1), (0, 2)],
   [(0, 0), (0, 1), (2, 1), (1, 2), (1, 1)], [(2, 0), (2, 1), (0, 1), (1, 2), (1, 1)],
   [(0, 2), (2, 2), (1, 2), (1, 1), (1, 0)], [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)],
   [(1, 0), (0, 1), (2, 1), (1, 2), (1, 1)], [(0, 1), (0, 0), (1, 0), (2, 0), (2, 1)],
   [(0, 2), (0, 1), (0, 0), (1, 0), (2, 0)], [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)]]

/-- Ordered list of all $18$ one-sided pentomino shapes. -/
def pentominoList : List (Finset (ℤ × ℤ)) :=
  [pentL, pentL', pentY, pentY', pentP, pentP', pentN, pentN', pentZ, pentZ',
    pentF, pentF', pentT, pentI, pentX, pentU, pentV, pentW]
/-- The set of all $18$ one-sided pentomino shapes. -/
def pentominoSet : Set (Finset (ℤ × ℤ)) := { P | P ∈ pentominoList }
lemma pentominoSet_def : pentominoSet = { P | P ∈ pentominoList } := rfl
@[simp, grind =] lemma mem_pentominoSet {P : Finset (ℤ × ℤ)} :
    P ∈ pentominoSet ↔ P ∈ pentominoList := Iff.rfl

/-- The finite set of all normalized fixed pentominoes. -/
def pentominoFixedSet : Finset (Finset (ℤ × ℤ)) :=
  pentominoList.toFinset.biUnion rotOrientations

private lemma pentominoList_eq_map : pentominoList = pentominoRawList.map List.toFinset := rfl

/-- Every shape in `pentominoSet` is a $5$-omino. -/
theorem isNOmino_of_mem_pentominoSet {P : Finset (ℤ × ℤ)} (hP : P ∈ pentominoSet) :
    IsNOmino 5 P := by
  have hall : pentominoRawList.all (fun L ↦ isChainList L && decide (L.Nodup) &&
      decide (L.length = 5)) = true := by decide
  rw [mem_pentominoSet, pentominoList_eq_map, List.mem_map] at hP; obtain ⟨L, hL, rfl⟩ := hP
  have hLprop := List.all_eq_true.mp hall L hL
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hLprop
  exact isNOmino_toFinset_of_chain hLprop.1.1 hLprop.1.2 hLprop.2

/-- The $18$ one-sided pentominoes are pairwise non-congruent under rotation and translation. -/
theorem pairwise_not_rotCongruent_pentominoList :
    pentominoList.Pairwise fun P Q ↦ ¬ RotCongruent P Q := by
  have hraw : pentominoRawList.Pairwise fun A B ↦ normList B ∉ normOrientList A := by decide
  rw [pentominoList_eq_map, List.pairwise_map]
  exact hraw.imp fun h ↦ not_rotCongruent_of_not_mem_normOrientList h

/-- Exact rotational orientation counts of all $18$ one-sided pentominoes. -/
theorem card_rotOrientations_pentominoes :
    pentominoList.map (fun P ↦ (rotOrientations P).card) =
      [4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 4, 4, 4, 2, 1, 4, 4, 4] := by
  rw [pentominoList_eq_map, List.map_map,
    show ((fun P ↦ (rotOrientations P).card) ∘ List.toFinset) = fun L ↦ (normOrientList L).length
      from funext card_rotOrientations_eq_length_normOrientList]; decide

private def fixed5Explicit : List (List (ℤ × ℤ)) :=
  [2001275, 6490750, 3238253, 6425650, 3238250, 6491401, 3173150, 6018775, 3238252,
   6425751, 2391900, 6037625, 2782525, 6019500, 3238251, 6428276, 2829400, 4003150,
   2831275, 4457001, 2831301, 4393775, 2423150, 4457000, 2423801, 6428250, 2831327,
   6425750, 3238150, 6037651, 3235650, 6019501, 4863150, 4019502, 4456926, 4800750,
   4410025, 4019501, 4863251, 4410127, 4457651, 4800751, 4393801, 4410125, 4800752,
   4391900, 4019500, 4865776, 8053250, 1610650, 4410126, 4456275, 2831300, 4456900,
   2813775, 3985650, 4865750, 4865802, 4798150, 4863250, 4457652, 4800650,
   4003176].map (decodeGrid 5)

/-- The $18$ one-sided pentominoes generate $63$ distinct normalized fixed pentominoes. -/
theorem card_pentominoFixedSet : pentominoFixedSet.card = 63 := by
  rw [pentominoFixedSet, pentominoList_eq_map,
    card_biUnion_rotOrientations_eq_explicit pentominoRawList fixed5Explicit (by decide)
      (by decide) (by decide) (by decide)]
  rfl

/-- **Completeness of one-sided pentominoes**: every $5$-omino in $\mathbb{Z} \times \mathbb{Z}$
is rotationally congruent to one of the $18$ shapes in `pentominoSet`. -/
theorem exists_mem_pentominoSet_rotCongruent {P : Finset (ℤ × ℤ)} (hP : IsNOmino 5 P) :
    ∃ Q ∈ pentominoSet, RotCongruent Q P := by
  have hgrow : fixed4Explicit.all (fun A ↦ (growList A).all fun X ↦ X ∈ fixed5Explicit) =
      true := by decide
  have hpent : fixed5Explicit.all (fun X ↦ pentominoRawList.any fun T ↦ X ∈ normOrientList T) =
      true := by decide
  obtain ⟨v, hv, hPrev, w, hw, hadj⟩ := exists_erase_isNOmino (n := 4) (by omega) hP
  obtain ⟨L, hL5, hLP⟩ :=
    mem_growFamily_of_erase hv hw hadj (exists_fixed4Explicit_of_isNOmino hPrev)
  rw [growFamily, mem_dedupFast, List.mem_flatMap] at hL5; obtain ⟨A, hA4, hLA⟩ := hL5
  have hL_in5 : L ∈ fixed5Explicit := by
    simpa using List.all_eq_true.mp (List.all_eq_true.mp hgrow A hA4) L hLA
  obtain ⟨T, hT, hLT⟩ := List.any_eq_true.mp (List.all_eq_true.mp hpent L hL_in5)
  refine ⟨T.toFinset, ?_, ?_⟩
  · rw [mem_pentominoSet, pentominoList_eq_map]; exact List.mem_map_of_mem hT
  · rw [rotCongruent_iff_mem_rotOrientations, ← hLP, ← toFinset_normOrientList T]
    exact Finset.mem_image.mpr ⟨L, List.mem_toFinset.mpr (by simpa using hLT), rfl⟩

end Pentominoes

/-! ### Tetromino and pentomino area-divisibility obstructions -/

section DivisibilityObstructions

/-- Tiling an $l \times h$ chessboard with all tetrominoes is impossible when $4 \nmid lh$. -/
theorem polyominoTilingCount_tetrominoSet_eq_zero {l h : ℕ} (hndvd : ¬ 4 ∣ l * h) :
    polyominoTilingCount tetrominoSet (rectCellsZ2 l h) = 0 :=
  polyominoTilingCount_eq_zero_of_not_dvd (d := 4)
    (fun _ hQ ↦ by rw [(isNOmino_of_mem_tetrominoSet hQ).card_eq])
    (by simpa [card_rectCellsZ2] using hndvd)

/-- Subsection 4.4 (line 1724): tiling an $l \times h$ chessboard with all pentominoes is
impossible when neither $l$ nor $h$ is divisible by $5$. -/
theorem polyominoTilingCount_pentominoSet_eq_zero {l h : ℕ} (hl : ¬ 5 ∣ l) (hh : ¬ 5 ∣ h) :
    polyominoTilingCount pentominoSet (rectCellsZ2 l h) = 0 :=
  polyominoTilingCount_eq_zero_of_not_dvd (d := 5)
    (fun _ hQ ↦ by rw [(isNOmino_of_mem_pentominoSet hQ).card_eq])
    (by rw [card_rectCellsZ2]; exact fun hd ↦
      ((Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp hd).elim hl hh)

end DivisibilityObstructions

end Papers.arxiv_2503_17698
