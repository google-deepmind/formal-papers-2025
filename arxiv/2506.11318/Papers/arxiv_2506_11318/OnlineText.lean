module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Monteiro, Vinicius dos Santos,
   "String Matching with a Dynamic Pattern", arXiv:2506.11318, https://arxiv.org/abs/2506.11318.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2506_11318.StaticText
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Text Dynamic Pattern Matching (Section 7, Problem 2, Theorem 4)

Formalizes Section 7 of Monteiro & dos Santos, *"String Matching with a Dynamic Pattern"*
(`arXiv:2506.11318`, `main.tex:573-641`):

* **Data structure (`OnlineState`, `OnlineValid`, `frontMerge`, `stepOnline`)**: stores a weak
  occurrence partition in a persistent AVL `PartTree` and runs lazy front-merging (`frontMerge`,
  `main.tex:597`) after every operation. Proves exact occurrence-count correctness for **all**
  Problem 2 operations (`stepOnline_spec`), including pattern search, symbol editions, substring
  deletion/transposition/copy, and left text symbol extension.
* **Sharp repaired Theorem 4 (`th_online_single_step_amortized`, `th_online_amortized_sequence`)**:
  proves the exact `O(log |T|)` amortized bound using the paper's potential
  `Φ(D) = 20 * E(D) * Real.logb 2 (|T| + 4)` for all non-copy Problem 2 operations
  (`insertChar`, `deleteChar`, `deleteSub`, `transposeSub`, `extendTextLeft`) plus
  `O(|P'| + |P'|_T log |T|)` for `search`, under `|P| ≤ |T|`.
  (The compiling counterexamples refuting the constant piece-increase claim and `O(log |T|)`
  amortized bound under `copySub` live in `OnlineCounterexample.lean`.)
* **Joint non-vacuity witness** (`onlineText_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2506_11318

section WeakTreeOps

variable {α : Type*} [LinearOrder α]

/-- Weak online invariant for a `PartTree`: AVL-balanced and storing a weak range-annotated
occurrence partition of `P` with respect to `T` (without requiring maximality). -/
structure PartTree.ValidWeak (T P : List α) (t : PartTree α) : Prop where
  /-- The tree satisfies AVL balance and cache consistency. -/
  avl : t.IsAVL
  /-- The in-order entries form a weak range-annotated occurrence partition of `P` in `T`. -/
  weak : IsWeakRangePartition T P t.toEntries

/-- Every maximal `PartTree.Valid` tree is in particular `PartTree.ValidWeak`. -/
theorem PartTree.Valid.toWeak {T P : List α} {t : PartTree α} (h : PartTree.Valid T P t) :
    PartTree.ValidWeak T P t :=
  ⟨h.avl, h.part.toWeak⟩

/-- The underlying pattern of a `ValidWeak` tree equals `P`. -/
theorem PartTree.ValidWeak.pattern_eq {T P : List α} {t : PartTree α}
    (h : PartTree.ValidWeak T P t) : t.pattern = P := by
  rw [PartTree.pattern_eq_flatten]
  exact h.weak.weak.flatten_eq

/-- The cached `totalLen` of a `ValidWeak` tree equals `|P|`. -/
theorem PartTree.ValidWeak.totalLen_eq {T P : List α} {t : PartTree α}
    (h : PartTree.ValidWeak T P t) : t.totalLen = P.length := by
  rw [h.avl.totalLen_eq, h.pattern_eq]

/-- The piece count of a `ValidWeak` tree is at most `|P|`. -/
theorem PartTree.ValidWeak.numPieces_le_length {T P : List α} {t : PartTree α}
    (h : PartTree.ValidWeak T P t) : t.numPieces ≤ P.length := by
  have hne : ∀ e ∈ t.toEntries, e.1 ≠ [] := fun e he =>
    h.weak.weak.nonempty e.1 (List.mem_map_of_mem he)
  have h1 := h.avl.numPieces_le_totalLen hne
  rwa [h.totalLen_eq] at h1

/-- The height of a `ValidWeak` tree is bounded by `2 * Nat.log 2 (|P| + 1) + 1`. -/
theorem PartTree.ValidWeak.height_le_log {T P : List α} {t : PartTree α}
    (h : PartTree.ValidWeak T P t) : t.height ≤ 2 * Nat.log 2 (P.length + 1) + 1 := by
  have hne : ∀ e ∈ t.toEntries, e.1 ≠ [] := fun e he =>
    h.weak.weak.nonempty e.1 (List.mem_map_of_mem he)
  have h1 := h.avl.height_le_log_totalLen hne
  rwa [h.totalLen_eq] at h1

/-- Refresh stored suffix ranges in a `PartTree` after a left text extension `T → T'`.
Preserves exact tree structure, height, piece count, total length, and piece strings. -/
def PartTree.refreshRanges (T' : List α) : PartTree α → PartTree α
  | .nil => .nil
  | .node Q _ h n w l r =>
    .node Q (suffixRange T' Q) h n w (PartTree.refreshRanges T' l) (PartTree.refreshRanges T' r)

@[simp] theorem PartTree.height_refreshRanges (T' : List α) (t : PartTree α) :
    (t.refreshRanges T').height = t.height := by
  cases t <;> simp [PartTree.refreshRanges]

@[simp] theorem PartTree.numPieces_refreshRanges (T' : List α) (t : PartTree α) :
    (t.refreshRanges T').numPieces = t.numPieces := by
  cases t <;> simp [PartTree.refreshRanges]

@[simp] theorem PartTree.totalLen_refreshRanges (T' : List α) (t : PartTree α) :
    (t.refreshRanges T').totalLen = t.totalLen := by
  cases t <;> simp [PartTree.refreshRanges]

/-- `refreshRanges` preserves `IsAVL`. -/
theorem PartTree.isAVL_refreshRanges (T' : List α) {t : PartTree α} (h : t.IsAVL) :
    (t.refreshRanges T').IsAVL := by
  induction t with
  | nil => exact PartTree.isAVL_nil
  | node Q sr ht n w l r ihl ihr =>
    obtain ⟨hl, hr, hh, hn, hw, hb1, hb2⟩ := h.node_elim
    exact PartTree.isAVL_node_intro (ihl hl) (ihr hr)
      (by simpa using hh) (by simpa using hn) (by simpa using hw)
      (by simpa using hb1) (by simpa using hb2)

/-- `refreshRanges` maps each entry `(Q, _)` to `(Q, suffixRange T' Q)`. -/
theorem PartTree.toEntries_refreshRanges (T' : List α) (t : PartTree α) :
    (t.refreshRanges T').toEntries = t.toEntries.map (fun e => (e.1, suffixRange T' e.1)) := by
  induction t with
  | nil => simp [PartTree.refreshRanges]
  | node Q sr ht n w l r ihl ihr =>
    simp only [PartTree.refreshRanges, PartTree.toEntries_node, List.map_append, List.map_cons,
      ihl, ihr]

omit [LinearOrder α] in
/-- Prepending a character `c` to `T` preserves every occurring substring. -/
theorem occurs_cons_of_occurs {T Q : List α} (c : α) (h : Occurs Q T) : Occurs Q (c :: T) := by
  obtain ⟨i, hi, hpre⟩ := occurs_iff.mp h
  exact occurs_iff.mpr ⟨i + 1, by simp; omega, by simpa [List.drop_succ_cons] using hpre⟩

/-- Left text extension `T → c :: T` preserves `ValidWeak` via `refreshRanges`. -/
theorem PartTree.validWeak_refreshRanges_cons {T P : List α} {t : PartTree α}
    (h : PartTree.ValidWeak T P t) (c : α) :
    PartTree.ValidWeak (c :: T) P (t.refreshRanges (c :: T)) := by
  have hmap_fst : (t.refreshRanges (c :: T)).toEntries.map Prod.fst = t.toEntries.map Prod.fst := by
    rw [PartTree.toEntries_refreshRanges, List.map_map]
    rfl
  refine ⟨PartTree.isAVL_refreshRanges (c :: T) h.avl, ⟨{
    nonempty := fun Q hQ => h.weak.weak.nonempty Q (hmap_fst ▸ hQ)
    flatten_eq := by rw [hmap_fst]; exact h.weak.weak.flatten_eq
    occurs_or_single := fun Q hQ => by
      rcases h.weak.weak.occurs_or_single Q (hmap_fst ▸ hQ) with hocc | ⟨hQ1, _⟩
      · exact Or.inl (occurs_cons_of_occurs c hocc)
      · by_cases hocc' : Occurs Q (c :: T)
        · exact Or.inl hocc'
        · exact Or.inr ⟨hQ1, hocc'⟩
  }, fun e he => by
    rw [PartTree.toEntries_refreshRanges, List.mem_map] at he
    obtain ⟨e₀, _, rfl⟩ := he
    rfl⟩⟩

/-- Joining two `ValidWeak` trees via `PartTree.join` preserves `ValidWeak` and adds piece
counts exactly. -/
theorem PartTree.join_validWeak {T A B : List α} {L R : PartTree α}
    (hL : PartTree.ValidWeak T A L) (hR : PartTree.ValidWeak T B R) :
    let res := PartTree.join L R
    PartTree.ValidWeak T (A ++ B) res.1 ∧
      res.1.numPieces = L.numPieces + R.numPieces ∧
      res.1.height ≤ max L.height R.height + 1 ∧
      res.2 ≤ 2 * max L.height R.height + 2 := by
  obtain ⟨havl, hent, hhi, hs⟩ := PartTree.join_spec hL.avl hR.avl
  refine ⟨⟨havl, ⟨{
    nonempty := fun Q hQ => by
      rw [hent, List.map_append, List.mem_append] at hQ
      rcases hQ with hQ | hQ
      · exact hL.weak.weak.nonempty Q hQ
      · exact hR.weak.weak.nonempty Q hQ
    flatten_eq := by
      rw [hent, List.map_append, List.flatten_append, hL.weak.weak.flatten_eq,
        hR.weak.weak.flatten_eq]
    occurs_or_single := fun Q hQ => by
      rw [hent, List.map_append, List.mem_append] at hQ
      rcases hQ with hQ | hQ
      · exact hL.weak.weak.occurs_or_single Q hQ
      · exact hR.weak.weak.occurs_or_single Q hQ
  }, fun e he => by
    rw [hent, List.mem_append] at he
    rcases he with he | he
    · exact hL.weak.ranges e he
    · exact hR.weak.ranges e he⟩⟩, ?_, hhi, hs⟩
  rw [havl.numPieces_eq, hent, List.length_append, ← hL.avl.numPieces_eq, ← hR.avl.numPieces_eq]

/-! ## Weak Pattern Edits (No Seam Merging; Constant Piece Increase for Non-Copy Ops) -/

/-- Weak character insertion: splits at `i` via `splitAtCharRaw` and joins `[c]` without seam
concatenations (`numPieces' ≤ numPieces + 2`). -/
def weakInsertChar (T : List α) (t : PartTree α) (i : ℕ) (c : α) : PartTree α × ℕ × ℕ :=
  let sp := PartTree.splitAtCharRaw T t i
  let srC := charSuffixRange T c
  let j1 := PartTree.join sp.left (PartTree.singleton [c] srC)
  let j2 := PartTree.join j1.1 sp.right
  (j2.1, sp.treeSteps + j1.2 + j2.2, (if sp.didSplitPiece then 2 else 0) + 1)

/-- Specification of `weakInsertChar`: preserves `ValidWeak`, increases piece count by at most
`2`, uses `≤ 9 * t.height + 11` tree steps, and performs `≤ 3` suffix-range operations. -/
theorem weakInsertChar_spec {T P : List α} {t : PartTree α} {i : ℕ}
    (h : PartTree.ValidWeak T P t) (hi : i ≤ P.length) (c : α) :
    let res := weakInsertChar T t i c
    PartTree.ValidWeak T (applyPatternOp P (.insertChar i c)) res.1 ∧
      res.1.numPieces ≤ t.numPieces + 2 ∧
      res.2.1 ≤ 9 * t.height + 11 ∧
      res.2.2 ≤ 3 := by
  rw [applyPatternOp_insertChar]
  dsimp only [weakInsertChar]
  have hi' : i ≤ t.totalLen := by rwa [h.totalLen_eq]
  obtain ⟨hraw, hLh, hRh, hsteps⟩ := PartTree.splitAtCharRaw_spec T t i h.avl hi'
  obtain ⟨hLw, hRw⟩ := PartTree.splitAtCharRaw_weak h.avl h.weak hi'
  have hnp := PartTree.splitAtCharRaw_numPieces_le T t i h.avl hi'
  have hLv : PartTree.ValidWeak T (P.take i) (PartTree.splitAtCharRaw T t i).left :=
    ⟨hraw.left_avl, hLw⟩
  have hRv : PartTree.ValidWeak T (P.drop i) (PartTree.splitAtCharRaw T t i).right :=
    ⟨hraw.right_avl, hRw⟩
  have hCv : PartTree.ValidWeak T [c] (PartTree.singleton [c] (charSuffixRange T c)) :=
    (PartTree.valid_singleton_char T c).toWeak
  obtain ⟨hM, hMnp, hMh, hs₁⟩ := PartTree.join_validWeak hLv hCv
  obtain ⟨hRes, hResnp, _, hs₂⟩ := PartTree.join_validWeak hM hRv
  have hsingH : (PartTree.singleton [c] (charSuffixRange T c)).height = 1 :=
    PartTree.height_singleton _ _
  have hsingN : (PartTree.singleton [c] (charSuffixRange T c)).numPieces = 1 :=
    PartTree.numPieces_singleton _ _
  refine ⟨hRes, by omega, by omega, ?_⟩
  split_ifs <;> omega

/-- Weak character deletion: splits at `i`, trims the leading character of the right half, and
joins without seam concatenations (`numPieces' ≤ numPieces + 1`). -/
def weakDeleteChar (T : List α) (t : PartTree α) (i : ℕ) : PartTree α × ℕ × ℕ :=
  let sp := PartTree.splitAtCharRaw T t i
  let rBase := if sp.didSplitPiece then 2 else 0
  match PartTree.popMin sp.right with
  | none => (sp.left, sp.treeSteps + 1, rBase)
  | some (Rtail, (Q, sr), s_pop) =>
    if Q.length = 1 then
      let j := PartTree.join sp.left Rtail
      (j.1, sp.treeSteps + s_pop + j.2, rBase)
    else
      let Q' := Q.drop 1
      let sr' := removePrefixRange T sr Q.length 1
      let j1 := PartTree.joinWith Q' sr' .nil Rtail
      let j2 := PartTree.join sp.left j1.1
      (j2.1, sp.treeSteps + s_pop + j1.2 + j2.2, rBase + 1)

/-- Specification of `weakDeleteChar`: preserves `ValidWeak`, increases piece count by at most
`1`, uses `≤ 9 * t.height + 10` tree steps, and performs `≤ 3` suffix-range operations. -/
theorem weakDeleteChar_spec {T P : List α} {t : PartTree α} {i : ℕ}
    (h : PartTree.ValidWeak T P t) (hi : i < P.length) :
    let res := weakDeleteChar T t i
    PartTree.ValidWeak T (applyPatternOp P (.deleteChar i)) res.1 ∧
      res.1.numPieces ≤ t.numPieces + 1 ∧
      res.2.1 ≤ 9 * t.height + 10 ∧
      res.2.2 ≤ 3 := by
  rw [applyPatternOp_deleteChar]
  dsimp only [weakDeleteChar]
  have hi' : i ≤ t.totalLen := by rw [h.totalLen_eq]; exact hi.le
  obtain ⟨hraw, hLh, hRh, hsteps⟩ := PartTree.splitAtCharRaw_spec T t i h.avl hi'
  obtain ⟨hLw, hRw⟩ := PartTree.splitAtCharRaw_weak h.avl h.weak hi'
  have hnp := PartTree.splitAtCharRaw_numPieces_le T t i h.avl hi'
  set sp := PartTree.splitAtCharRaw T t i
  have hLv : PartTree.ValidWeak T (P.take i) sp.left := ⟨hraw.left_avl, hLw⟩
  have hRv : PartTree.ValidWeak T (P.drop i) sp.right := ⟨hraw.right_avl, hRw⟩
  have hRne : sp.right ≠ .nil := by
    intro hnil
    have hpat := hRv.pattern_eq
    rw [hnil, PartTree.pattern_nil] at hpat
    have hlen := congrArg List.length hpat
    rw [List.length_drop, List.length_nil] at hlen
    omega
  obtain ⟨Rtail, ⟨Q, sr⟩, s_pop, hpop, hRtail_avl, hRent, _, hRtail_hi, hs_pop⟩ :=
    PartTree.popMin_spec hraw.right_avl hRne
  have hRtail_np : Rtail.numPieces + 1 = sp.right.numPieces := by
    rw [hRtail_avl.numPieces_eq, hraw.right_avl.numPieces_eq, hRent, List.length_cons]
  have hQRw : IsWeakRangePartition T (P.drop i) ((Q, sr) :: Rtail.toEntries) := hRent ▸ hRw
  have hRtail_w : PartTree.ValidWeak T (Rtail.toEntries.map Prod.fst).flatten Rtail :=
    ⟨hRtail_avl, ⟨{
      nonempty := fun X hX => hQRw.weak.nonempty X (List.mem_cons_of_mem _ hX)
      flatten_eq := rfl
      occurs_or_single := fun X hX => hQRw.weak.occurs_or_single X (List.mem_cons_of_mem _ hX)
    }, fun e he => hQRw.ranges e (List.mem_cons_of_mem _ he)⟩⟩
  have hQne : Q ≠ [] := hQRw.weak.nonempty Q List.mem_cons_self
  have hQpos : 1 ≤ Q.length := List.length_pos_of_ne_nil hQne
  have hdrop_eq : P.drop i = Q ++ (Rtail.toEntries.map Prod.fst).flatten := by
    simpa using hQRw.weak.flatten_eq.symm
  rw [hpop]
  dsimp only
  by_cases hlen1 : Q.length = 1
  · rw [ite_eq_left hlen1]
    have hdrop1 : P.drop (i + 1) = (Rtail.toEntries.map Prod.fst).flatten := by
      have h1 := congrArg (List.drop 1) hdrop_eq
      rw [List.drop_drop, List.drop_append_of_le_length hlen1.ge] at h1
      have hQdrop : Q.drop 1 = [] := List.drop_eq_nil_of_le hlen1.le
      rw [hQdrop, List.nil_append] at h1
      simpa [Nat.add_comm] using h1
    rw [← hdrop1] at hRtail_w
    obtain ⟨hRes, hResnp, _, hs_j⟩ := PartTree.join_validWeak hLv hRtail_w
    dsimp only
    refine ⟨hRes, by omega, by omega, ?_⟩
    cases sp.didSplitPiece <;> simp
  · rw [ite_eq_right hlen1]
    have hQlen2 : 2 ≤ Q.length := by omega
    have hQocc : Occurs Q T := by
      rcases hQRw.weak.occurs_or_single Q List.mem_cons_self with hocc | ⟨hQ1, _⟩
      · exact hocc
      · omega
    have hsrQ : sr = suffixRange T Q := hQRw.ranges (Q, sr) List.mem_cons_self
    have hQ'_ne : Q.drop 1 ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [List.length_drop, List.length_nil] at this; omega
    have hsr' : removePrefixRange T sr Q.length 1 = suffixRange T (Q.drop 1) := by
      rw [hsrQ]; exact removePrefixRange_eq T Q hQocc (by omega)
    obtain ⟨hj1_avl, hj1_ent, _, hj1_hi, hs₁⟩ :=
      PartTree.joinWith_spec (Q := Q.drop 1) (sr := removePrefixRange T sr Q.length 1)
        PartTree.isAVL_nil hRtail_avl
    have hdrop1 : P.drop (i + 1) = Q.drop 1 ++ (Rtail.toEntries.map Prod.fst).flatten := by
      have h1 := congrArg (List.drop 1) hdrop_eq
      rw [List.drop_drop, List.drop_append_of_le_length hQpos] at h1
      simpa [Nat.add_comm] using h1
    have hj1_w : PartTree.ValidWeak T (P.drop (i + 1))
        (PartTree.joinWith (Q.drop 1) (removePrefixRange T sr Q.length 1) .nil Rtail).1 := by
      refine ⟨hj1_avl, ⟨{
        nonempty := fun X hX => by
          rw [hj1_ent, PartTree.toEntries_nil, List.nil_append, List.map_cons, List.mem_cons] at hX
          rcases hX with rfl | hX
          · exact hQ'_ne
          · exact hRtail_w.weak.weak.nonempty X hX
        flatten_eq := by
          rw [hj1_ent, PartTree.toEntries_nil, List.nil_append, List.map_cons,
            List.flatten_cons, hdrop1]
        occurs_or_single := fun X hX => by
          rw [hj1_ent, PartTree.toEntries_nil, List.nil_append, List.map_cons, List.mem_cons] at hX
          rcases hX with rfl | hX
          · exact Or.inl (hQocc.of_suffix hQ'_ne (List.drop_suffix 1 Q))
          · exact hRtail_w.weak.weak.occurs_or_single X hX
      }, fun e he => by
        rw [hj1_ent, PartTree.toEntries_nil, List.nil_append, List.mem_cons] at he
        rcases he with rfl | he
        · exact hsr'
        · exact hRtail_w.weak.ranges e he⟩⟩
    have hj1_np :
        (PartTree.joinWith (Q.drop 1) (removePrefixRange T sr Q.length 1) .nil Rtail).1.numPieces =
          Rtail.numPieces + 1 := by
      rw [hj1_avl.numPieces_eq, hj1_ent, PartTree.toEntries_nil, List.nil_append, List.length_cons,
        ← hRtail_avl.numPieces_eq]
    obtain ⟨hRes, hResnp, _, hs₂⟩ := PartTree.join_validWeak hLv hj1_w
    dsimp only
    simp only [PartTree.height_nil] at hj1_hi hs₁
    have hs₁_le : (PartTree.joinWith (Q.drop 1) (removePrefixRange T sr Q.length 1) .nil Rtail).2 ≤
        Rtail.height + 1 := by
      split_ifs at hs₁ <;> omega
    refine ⟨hRes, by omega, by omega, ?_⟩
    cases sp.didSplitPiece <;> simp

/-- Weak substring deletion: splits at `i` and `j - i` and joins outer subtrees without seam
concatenations (`numPieces' ≤ numPieces + 2`). -/
def weakDeleteSub (T : List α) (t : PartTree α) (i j : ℕ) : PartTree α × ℕ × ℕ :=
  let s1 := PartTree.splitAtCharRaw T t i
  let s2 := PartTree.splitAtCharRaw T s1.right (j - i)
  let j1 := PartTree.join s1.left s2.right
  (j1.1, s1.treeSteps + s2.treeSteps + j1.2,
    (if s1.didSplitPiece then 2 else 0) + (if s2.didSplitPiece then 2 else 0))

/-- Specification of `weakDeleteSub`: preserves `ValidWeak`, increases piece count by at most
`2`, uses `≤ 12 * t.height + 4` tree steps, and performs `≤ 4` suffix-range operations. -/
theorem weakDeleteSub_spec {T P : List α} {t : PartTree α} {i j : ℕ}
    (h : PartTree.ValidWeak T P t) (hij : i ≤ j) (hj : j ≤ P.length) :
    let res := weakDeleteSub T t i j
    PartTree.ValidWeak T (applyPatternOp P (.deleteSub i j)) res.1 ∧
      res.1.numPieces ≤ t.numPieces + 2 ∧
      res.2.1 ≤ 12 * t.height + 4 ∧
      res.2.2 ≤ 4 := by
  rw [applyPatternOp_deleteSub]
  dsimp only [weakDeleteSub]
  have hi' : i ≤ t.totalLen := by rw [h.totalLen_eq]; exact hij.trans hj
  obtain ⟨hraw1, hL1h, hR1h, hs₁⟩ := PartTree.splitAtCharRaw_spec T t i h.avl hi'
  obtain ⟨hL1w, hR1w⟩ := PartTree.splitAtCharRaw_weak h.avl h.weak hi'
  have hnp1 := PartTree.splitAtCharRaw_numPieces_le T t i h.avl hi'
  have hL1v : PartTree.ValidWeak T (P.take i) (PartTree.splitAtCharRaw T t i).left :=
    ⟨hraw1.left_avl, hL1w⟩
  have hR1v : PartTree.ValidWeak T (P.drop i) (PartTree.splitAtCharRaw T t i).right :=
    ⟨hraw1.right_avl, hR1w⟩
  have hji' : j - i ≤ (PartTree.splitAtCharRaw T t i).right.totalLen := by
    rw [hR1v.totalLen_eq, List.length_drop]; omega
  obtain ⟨hraw2, _, hR2h, hs₂⟩ := PartTree.splitAtCharRaw_spec T
    (PartTree.splitAtCharRaw T t i).right (j - i) hraw1.right_avl hji'
  obtain ⟨_, hR2w⟩ := PartTree.splitAtCharRaw_weak hraw1.right_avl hR1w hji'
  have hnp2 := PartTree.splitAtCharRaw_numPieces_le T (PartTree.splitAtCharRaw T t i).right (j - i)
    hraw1.right_avl hji'
  have hdrop : (P.drop i).drop (j - i) = P.drop j := by rw [List.drop_drop]; congr 1; omega
  rw [hdrop] at hR2w
  have hR2v : PartTree.ValidWeak T (P.drop j)
      (PartTree.splitAtCharRaw T (PartTree.splitAtCharRaw T t i).right (j - i)).right :=
    ⟨hraw2.right_avl, hR2w⟩
  obtain ⟨hRes, hResnp, _, hs₃⟩ := PartTree.join_validWeak hL1v hR2v
  refine ⟨hRes, by omega, by omega, ?_⟩
  split_ifs <;> omega

/-- Weak substring transposition: 3 `splitAtCharRaw` + 3 `PartTree.join` calls
(`numPieces' ≤ numPieces + 3`). -/
def weakTransposeSub (T : List α) (t : PartTree α) (i j k : ℕ) : PartTree α × ℕ × ℕ :=
  let s1 := PartTree.splitAtCharRaw T t i
  let s2 := PartTree.splitAtCharRaw T s1.right (j - i)
  let j1 := PartTree.join s1.left s2.right
  let s3 := PartTree.splitAtCharRaw T j1.1 k
  let j2 := PartTree.join s3.left s2.left
  let j3 := PartTree.join j2.1 s3.right
  (j3.1,
    s1.treeSteps + s2.treeSteps + j1.2 + s3.treeSteps + j2.2 + j3.2,
    (if s1.didSplitPiece then 2 else 0) +
      (if s2.didSplitPiece then 2 else 0) +
      (if s3.didSplitPiece then 2 else 0))

/-- Specification of `weakTransposeSub`: preserves `ValidWeak`, increases piece count by at most
`3`, uses `≤ 21 * t.height + 20` tree steps, and performs `≤ 6` suffix-range operations. -/
theorem weakTransposeSub_spec {T P : List α} {t : PartTree α} {i j k : ℕ}
    (h : PartTree.ValidWeak T P t) (hij : i ≤ j) (hj : j ≤ P.length)
    (hk : k ≤ P.length - (j - i)) :
    let res := weakTransposeSub T t i j k
    PartTree.ValidWeak T (applyPatternOp P (.transposeSub i j k)) res.1 ∧
      res.1.numPieces ≤ t.numPieces + 3 ∧
      res.2.1 ≤ 21 * t.height + 20 ∧
      res.2.2 ≤ 6 := by
  rw [applyPatternOp_transposeSub]
  dsimp only [weakTransposeSub]
  have hi' : i ≤ t.totalLen := by rw [h.totalLen_eq]; exact hij.trans hj
  obtain ⟨hraw1, hL1h, hR1h, hs₁⟩ := PartTree.splitAtCharRaw_spec T t i h.avl hi'
  obtain ⟨hL1w, hR1w⟩ := PartTree.splitAtCharRaw_weak h.avl h.weak hi'
  have hnp1 := PartTree.splitAtCharRaw_numPieces_le T t i h.avl hi'
  have hL1v : PartTree.ValidWeak T (P.take i) (PartTree.splitAtCharRaw T t i).left :=
    ⟨hraw1.left_avl, hL1w⟩
  have hR1v : PartTree.ValidWeak T (P.drop i) (PartTree.splitAtCharRaw T t i).right :=
    ⟨hraw1.right_avl, hR1w⟩
  have hji' : j - i ≤ (PartTree.splitAtCharRaw T t i).right.totalLen := by
    rw [hR1v.totalLen_eq, List.length_drop]; omega
  obtain ⟨hraw2, hSubh, hR2h, hs₂⟩ := PartTree.splitAtCharRaw_spec T
    (PartTree.splitAtCharRaw T t i).right (j - i) hraw1.right_avl hji'
  obtain ⟨hSubw, hR2w⟩ := PartTree.splitAtCharRaw_weak hraw1.right_avl hR1w hji'
  have hnp2 := PartTree.splitAtCharRaw_numPieces_le T (PartTree.splitAtCharRaw T t i).right (j - i)
    hraw1.right_avl hji'
  have hdrop : (P.drop i).drop (j - i) = P.drop j := by rw [List.drop_drop]; congr 1; omega
  rw [hdrop] at hR2w
  have hSubv : PartTree.ValidWeak T ((P.drop i).take (j - i))
      (PartTree.splitAtCharRaw T (PartTree.splitAtCharRaw T t i).right (j - i)).left :=
    ⟨hraw2.left_avl, hSubw⟩
  have hR2v : PartTree.ValidWeak T (P.drop j)
      (PartTree.splitAtCharRaw T (PartTree.splitAtCharRaw T t i).right (j - i)).right :=
    ⟨hraw2.right_avl, hR2w⟩
  obtain ⟨hRest, hRestnp, hResth, hs₃⟩ := PartTree.join_validWeak hL1v hR2v
  have hk' : k ≤ (PartTree.join (PartTree.splitAtCharRaw T t i).left
      (PartTree.splitAtCharRaw T (PartTree.splitAtCharRaw T t i).right
        (j - i)).right).1.totalLen := by
    rw [hRest.totalLen_eq, List.length_append, List.length_take_of_le (hij.trans hj),
      List.length_drop]
    omega
  obtain ⟨hraw3, hAh, hBh, hs₄⟩ := PartTree.splitAtCharRaw_spec T _ k hRest.avl hk'
  obtain ⟨hAw, hBw⟩ := PartTree.splitAtCharRaw_weak hRest.avl hRest.weak hk'
  have hnp3 := PartTree.splitAtCharRaw_numPieces_le T _ k hRest.avl hk'
  have hAv : PartTree.ValidWeak T ((P.take i ++ P.drop j).take k) _ := ⟨hraw3.left_avl, hAw⟩
  have hBv : PartTree.ValidWeak T ((P.take i ++ P.drop j).drop k) _ := ⟨hraw3.right_avl, hBw⟩
  obtain ⟨hM, hMnp, hMh, hs₅⟩ := PartTree.join_validWeak hAv hSubv
  obtain ⟨hRes, hResnp, _, hs₆⟩ := PartTree.join_validWeak hM hBv
  refine ⟨hRes, by omega, by omega, ?_⟩
  split_ifs <;> omega

/-- Persistent weak substring copy (`main.tex:548, 587`): extracts `[i, j)` and pastes at `k` by
sharing subtrees of the immutable `PartTree`. -/
def weakCopySub (T : List α) (t : PartTree α) (i j k : ℕ) : PartTree α × ℕ × ℕ :=
  let s1 := PartTree.splitAtCharRaw T t i
  let s2 := PartTree.splitAtCharRaw T s1.right (j - i)
  let s3 := PartTree.splitAtCharRaw T t k
  let j1 := PartTree.join s3.left s2.left
  let j2 := PartTree.join j1.1 s3.right
  (j2.1,
    s1.treeSteps + s2.treeSteps + s3.treeSteps + j1.2 + j2.2,
    (if s1.didSplitPiece then 2 else 0) +
      (if s2.didSplitPiece then 2 else 0) +
      (if s3.didSplitPiece then 2 else 0))

/-- Specification of `weakCopySub`: preserves `ValidWeak` for
`applyPatternOp P (.copySub i j k)`. -/
theorem weakCopySub_spec {T P : List α} {t : PartTree α} {i j k : ℕ}
    (h : PartTree.ValidWeak T P t) (hij : i ≤ j) (hj : j ≤ P.length) (hk : k ≤ P.length) :
    PartTree.ValidWeak T (applyPatternOp P (.copySub i j k)) (weakCopySub T t i j k).1 := by
  rw [applyPatternOp_copySub]
  dsimp only [weakCopySub]
  have hi' : i ≤ t.totalLen := by rw [h.totalLen_eq]; exact hij.trans hj
  have hk' : k ≤ t.totalLen := by rw [h.totalLen_eq]; exact hk
  obtain ⟨hraw1, _, _, _⟩ := PartTree.splitAtCharRaw_spec T t i h.avl hi'
  obtain ⟨_, hR1w⟩ := PartTree.splitAtCharRaw_weak h.avl h.weak hi'
  have hR1v : PartTree.ValidWeak T (P.drop i) (PartTree.splitAtCharRaw T t i).right :=
    ⟨hraw1.right_avl, hR1w⟩
  have hji' : j - i ≤ (PartTree.splitAtCharRaw T t i).right.totalLen := by
    rw [hR1v.totalLen_eq, List.length_drop]; omega
  obtain ⟨hraw2, _, _, _⟩ := PartTree.splitAtCharRaw_spec T
    (PartTree.splitAtCharRaw T t i).right (j - i) hraw1.right_avl hji'
  obtain ⟨hSubw, _⟩ := PartTree.splitAtCharRaw_weak hraw1.right_avl hR1w hji'
  have hSubv : PartTree.ValidWeak T ((P.drop i).take (j - i))
      (PartTree.splitAtCharRaw T (PartTree.splitAtCharRaw T t i).right (j - i)).left :=
    ⟨hraw2.left_avl, hSubw⟩
  obtain ⟨hraw3, _, _, _⟩ := PartTree.splitAtCharRaw_spec T t k h.avl hk'
  obtain ⟨hAw, hBw⟩ := PartTree.splitAtCharRaw_weak h.avl h.weak hk'
  have hAv : PartTree.ValidWeak T (P.take k) (PartTree.splitAtCharRaw T t k).left :=
    ⟨hraw3.left_avl, hAw⟩
  have hBv : PartTree.ValidWeak T (P.drop k) (PartTree.splitAtCharRaw T t k).right :=
    ⟨hraw3.right_avl, hBw⟩
  obtain ⟨hM, _, _, _⟩ := PartTree.join_validWeak hAv hSubv
  exact (PartTree.join_validWeak hM hBv).1

/-! ## Section 7 Lazy Front-Merge (`main.tex:597`) -/

/-- Fuel-bounded lazy front-merge loop (`main.tex:597`): repeatedly tests whether the first two
pieces `P_1, P_2` can be concatenated via `concatRangeFull`, merging them until either fewer
than 2 pieces remain or `P_1 ++ P_2` does not occur in `T`. Returns `(tree', treeSteps, merges)`. -/
def frontMergeAux (fuel : ℕ) (T : List α) (t : PartTree α) : PartTree α × ℕ × ℕ :=
  match fuel with
  | 0 => (t, 0, 0)
  | fuel' + 1 =>
    match PartTree.popMin t with
    | none => (t, 1, 0)
    | some (t₁, (Q₁, sr₁), s₁) =>
      match PartTree.popMin t₁ with
      | none => (t, s₁ + 1, 0)
      | some (t₂, (Q₂, sr₂), s₂) =>
        let sr := concatRangeFull T Q₁.length Q₂.length sr₁ sr₂
        if sr.1 < sr.2 then
          let j := PartTree.joinWith (Q₁ ++ Q₂) sr .nil t₂
          let recRes := frontMergeAux fuel' T j.1
          (recRes.1, s₁ + s₂ + j.2 + recRes.2.1, recRes.2.2 + 1)
        else
          (t, s₁ + s₂, 0)

/-- Lazy front-merge (`main.tex:597`) with sufficient fuel `t.numPieces`. -/
def frontMerge (T : List α) (t : PartTree α) : PartTree α × ℕ × ℕ :=
  frontMergeAux t.numPieces T t

/-- Specification of `frontMergeAux`: when `t.numPieces ≤ fuel`, preserves `ValidWeak`,
establishes front-maximality (`P_1 ++ P_2` does not occur in `T`), reduces `numPieces` by
exact `merges`, and bounds AVL tree steps by `(merges + 1) * (3 * H + 2)` where
`H = 2 * Nat.log 2 (t.numPieces + 1) + 1`. -/
theorem frontMergeAux_spec (fuel : ℕ) {T P : List α} {t : PartTree α}
    (h : PartTree.ValidWeak T P t) (hfuel : t.numPieces ≤ fuel) :
    let res := frontMergeAux fuel T t
    PartTree.ValidWeak T P res.1 ∧
      (∀ hlen : 2 ≤ res.1.toPieces.length,
        ¬ Occurs (res.1.toPieces[0] ++ res.1.toPieces[1]) T) ∧
      res.1.numPieces + res.2.2 = t.numPieces ∧
      res.2.1 ≤ (res.2.2 + 1) * (3 * (2 * Nat.log 2 (t.numPieces + 1) + 1) + 2) := by
  induction fuel generalizing t with
  | zero =>
    have h0 : t.numPieces = 0 := by omega
    have hnil : t = .nil := h.avl.numPieces_eq_zero_iff.mp h0
    subst hnil
    have hstep : frontMergeAux 0 T (.nil : PartTree α) = (.nil, 0, 0) := rfl
    simp only [hstep]
    exact ⟨h, fun hlen => by simp [PartTree.toPieces_nil] at hlen, by simp, by simp⟩
  | succ fuel' ih =>
    have hH : t.height ≤ 2 * Nat.log 2 (t.numPieces + 1) + 1 := h.avl.height_le_log
    by_cases htnil : t = .nil
    · subst htnil
      have hstep : frontMergeAux (fuel' + 1) T (.nil : PartTree α) = (.nil, 1, 0) := by
        dsimp only [frontMergeAux]; rw [PartTree.popMin_nil]
      simp only [hstep]
      exact ⟨h, fun hlen => by simp [PartTree.toPieces_nil] at hlen, by simp, by simp⟩
    · obtain ⟨t₁, ⟨Q₁, sr₁⟩, s₁, hpop1, ht₁_avl, htent, _, ht₁_hi, hs₁⟩ :=
        PartTree.popMin_spec h.avl htnil
      by_cases ht₁nil : t₁ = .nil
      · subst ht₁nil
        have hstep : frontMergeAux (fuel' + 1) T t = (t, s₁ + 1, 0) := by
          dsimp only [frontMergeAux]; rw [hpop1]; dsimp only; rw [PartTree.popMin_nil]
        simp only [hstep]
        have hlen1 : t.toPieces.length = 1 := by
          rw [PartTree.toPieces_eq_map, htent]; simp
        exact ⟨h, fun hlen => by omega, by simp, by omega⟩
      · obtain ⟨t₂, ⟨Q₂, sr₂⟩, s₂, hpop2, ht₂_avl, ht₁ent, _, ht₂_hi, hs₂⟩ :=
          PartTree.popMin_spec ht₁_avl ht₁nil
        have htent2 : t.toEntries = (Q₁, sr₁) :: (Q₂, sr₂) :: t₂.toEntries := by
          rw [htent, ht₁ent]
        have hsr₁ : sr₁ = suffixRange T Q₁ := h.weak.ranges (Q₁, sr₁) (by rw [htent2]; simp)
        have hsr₂ : sr₂ = suffixRange T Q₂ := h.weak.ranges (Q₂, sr₂) (by rw [htent2]; simp)
        have hsr : concatRangeFull T Q₁.length Q₂.length sr₁ sr₂ = suffixRange T (Q₁ ++ Q₂) := by
          rw [hsr₁, hsr₂]; exact concatRangeFull_eq_suffixRange T Q₁ Q₂
        have hQ₁_ne : Q₁ ≠ [] := h.weak.weak.nonempty Q₁ (by rw [htent2]; simp)
        by_cases hlt :
            (concatRangeFull T Q₁.length Q₂.length sr₁ sr₂).1 <
              (concatRangeFull T Q₁.length Q₂.length sr₁ sr₂).2
        · set sr := concatRangeFull T Q₁.length Q₂.length sr₁ sr₂
          set j := PartTree.joinWith (Q₁ ++ Q₂) sr .nil t₂
          have hstep : frontMergeAux (fuel' + 1) T t =
              ((frontMergeAux fuel' T j.1).1,
                s₁ + s₂ + j.2 + (frontMergeAux fuel' T j.1).2.1,
                (frontMergeAux fuel' T j.1).2.2 + 1) := by
            dsimp only [frontMergeAux]
            rw [hpop1]; dsimp only; rw [hpop2]; dsimp only
            rw [ite_eq_left hlt]
          simp only [hstep]
          obtain ⟨hj_avl, hj_ent, _, _, hs₃⟩ :=
            PartTree.joinWith_spec (Q := Q₁ ++ Q₂) (sr := sr) PartTree.isAVL_nil ht₂_avl
          have ht'_ent : j.1.toEntries = (Q₁ ++ Q₂, sr) :: t₂.toEntries := by
            simpa [PartTree.toEntries_nil] using hj_ent
          have ht'_np : j.1.numPieces + 1 = t.numPieces := by
            rw [hj_avl.numPieces_eq, h.avl.numPieces_eq, ht'_ent, htent2]; simp
          have ht'_valid : PartTree.ValidWeak T P j.1 := by
            refine ⟨hj_avl, ⟨{
              nonempty := fun X hX => by
                rw [ht'_ent, List.map_cons, List.mem_cons] at hX
                rcases hX with rfl | hX
                · exact List.append_ne_nil_of_left_ne_nil hQ₁_ne Q₂
                · exact h.weak.weak.nonempty X (by rw [htent2]; simp [hX])
              flatten_eq := by
                have hflat := h.weak.weak.flatten_eq
                rw [htent2] at hflat
                rw [ht'_ent]
                simpa [List.append_assoc] using hflat
              occurs_or_single := fun X hX => by
                rw [ht'_ent, List.map_cons, List.mem_cons] at hX
                rcases hX with rfl | hX
                · exact Or.inl ((occurs_iff_suffixRange_lt T (Q₁ ++ Q₂)).mpr (hsr ▸ hlt))
                · exact h.weak.weak.occurs_or_single X (by rw [htent2]; simp [hX])
            }, fun e he => by
              rw [ht'_ent, List.mem_cons] at he
              rcases he with rfl | he
              · exact hsr
              · exact h.weak.ranges e (by rw [htent2]; simp [he])⟩⟩
          obtain ⟨hrec_v, hrec_fm, hrec_np, hrec_steps⟩ := ih ht'_valid (by omega)
          have hlog_le : Nat.log 2 (j.1.numPieces + 1) ≤ Nat.log 2 (t.numPieces + 1) :=
            Nat.log_mono_right (by omega)
          have hs₃_le : j.2 ≤ t.height + 1 := by
            dsimp only [j]
            simp only [PartTree.height_nil] at hs₃
            split_ifs at hs₃ <;> omega
          have hstep_le :
              (frontMergeAux fuel' T j.1).2.1 ≤
                ((frontMergeAux fuel' T j.1).2.2 + 1) *
                  (3 * (2 * Nat.log 2 (t.numPieces + 1) + 1) + 2) :=
            hrec_steps.trans (Nat.mul_le_mul_left _ (by omega))
          have hmul :
              ((frontMergeAux fuel' T j.1).2.2 + 1 + 1) *
                  (3 * (2 * Nat.log 2 (t.numPieces + 1) + 1) + 2) =
                ((frontMergeAux fuel' T j.1).2.2 + 1) *
                  (3 * (2 * Nat.log 2 (t.numPieces + 1) + 1) + 2) +
                (3 * (2 * Nat.log 2 (t.numPieces + 1) + 1) + 2) := by
            rw [Nat.add_mul, Nat.one_mul]
          refine ⟨hrec_v, hrec_fm, by omega, ?_⟩
          rw [hmul]
          omega
        · have hstep : frontMergeAux (fuel' + 1) T t = (t, s₁ + s₂, 0) := by
            dsimp only [frontMergeAux]
            rw [hpop1]; dsimp only; rw [hpop2]; dsimp only
            rw [ite_eq_right hlt]
          simp only [hstep]
          have hnot12 : ¬ Occurs (Q₁ ++ Q₂) T := by
            intro hocc
            have := (occurs_iff_suffixRange_lt T (Q₁ ++ Q₂)).mp hocc
            rw [← hsr] at this
            exact hlt this
          refine ⟨h, fun hlen => ?_, by simp, by omega⟩
          have htp : t.toPieces = Q₁ :: Q₂ :: t₂.toEntries.map Prod.fst := by
            rw [PartTree.toPieces_eq_map, htent2]; simp
          simp only [htp, List.getElem_cons_zero, List.getElem_cons_succ]
          exact hnot12

/-- Specification of `frontMerge`: preserves `ValidWeak`, enforces front-maximality, reduces
`numPieces` by exact `merges`, and bounds tree steps by
`(merges + 1) * (3 * (2 * Nat.log 2 (t.numPieces + 1) + 1) + 2)`. -/
theorem frontMerge_spec {T P : List α} {t : PartTree α} (h : PartTree.ValidWeak T P t) :
    let res := frontMerge T t
    PartTree.ValidWeak T P res.1 ∧
      (∀ hlen : 2 ≤ res.1.toPieces.length,
        ¬ Occurs (res.1.toPieces[0] ++ res.1.toPieces[1]) T) ∧
      res.1.numPieces + res.2.2 = t.numPieces ∧
      res.2.1 ≤ (res.2.2 + 1) * (3 * (2 * Nat.log 2 (t.numPieces + 1) + 1) + 2) :=
  frontMergeAux_spec t.numPieces h le_rfl

/-! ## Online State and Unified Problem 2 Step Function (`prob:dyn_pattern_online_text`) -/

/-- State of the Section 7 online-text dynamic pattern matching data structure. -/
structure OnlineState (α : Type*) where
  /-- Current text `T` (extended on the left). -/
  text : List α
  /-- Persistent AVL tree storing a weak front-maximal occurrence partition of `P` in `T`. -/
  tree : PartTree α

/-- Invariant maintained after every step of Section 7's online algorithm: `ValidWeak` plus
front-maximality (`P_1 ++ P_2` does not occur in `T`). -/
structure OnlineValid (s : OnlineState α) : Prop where
  /-- The partition tree is AVL and stores a weak range-annotated occurrence partition. -/
  weak : PartTree.ValidWeak s.text s.tree.pattern s.tree
  /-- Front-maximality (`main.tex:597`): the first two pieces cannot be merged. -/
  frontMaximal : ∀ h : 2 ≤ s.tree.toPieces.length,
    ¬ Occurs (s.tree.toPieces[0] ++ s.tree.toPieces[1]) s.text

/-- `O(1)` root readout `s.tree.queryCount s.text` equals `occurrenceCount s.tree.pattern s.text`
for every `OnlineValid` state (`main.tex:599`, Lemma 7). -/
theorem OnlineValid.queryCount_eq {s : OnlineState α} (h : OnlineValid s) :
    s.tree.queryCount s.text = occurrenceCount s.tree.pattern s.text := by
  rw [h.weak.avl.queryCount_eq_partitionCount h.weak.weak.ranges]
  have hw := h.weak.weak.weak
  rw [← PartTree.toPieces_eq_map] at hw
  exact (occurrenceCount_of_front_maximal hw h.frontMaximal).symm

/-- Result of executing one Problem 2 operation in Section 7's online algorithm. -/
structure OnlineStepResult (α : Type*) where
  /-- Updated state `(T', tree')`. -/
  state : OnlineState α
  /-- Reported exact occurrence count of the updated pattern in `T'`. -/
  occCount : ℕ
  /-- Total work (AVL steps + suffix-range probe cost). -/
  cost : ℕ
  /-- Number of successful `frontMerge` concatenations performed. -/
  merges : ℕ
  /-- Number of pieces immediately before `frontMerge`. -/
  preMergePieces : ℕ

/-- Execute one Problem 2 operation (`prob:dyn_pattern_online_text`) using Section 7's lazy
front-merge strategy (`main.tex:595-601`). -/
def stepOnline (s : OnlineState α) (op : OnlineOp α) : OnlineStepResult α :=
  match op with
  | .pattern (.search P') =>
    let r := PartTree.ofGreedySearch s.text P'
    ⟨⟨s.text, r.1⟩, r.1.queryCount s.text, r.2, 0, r.1.numPieces⟩
  | .pattern (.insertChar i c) =>
    let w := weakInsertChar s.text s.tree i c
    let fm := frontMerge s.text w.1
    ⟨⟨s.text, fm.1⟩, fm.1.queryCount s.text,
      PartTree.combinedCost s.text (w.2.1 + fm.2.1) (w.2.2 + fm.2.2 + 1),
      fm.2.2, w.1.numPieces⟩
  | .pattern (.deleteChar i) =>
    let w := weakDeleteChar s.text s.tree i
    let fm := frontMerge s.text w.1
    ⟨⟨s.text, fm.1⟩, fm.1.queryCount s.text,
      PartTree.combinedCost s.text (w.2.1 + fm.2.1) (w.2.2 + fm.2.2 + 1),
      fm.2.2, w.1.numPieces⟩
  | .pattern (.deleteSub i j) =>
    let w := weakDeleteSub s.text s.tree i j
    let fm := frontMerge s.text w.1
    ⟨⟨s.text, fm.1⟩, fm.1.queryCount s.text,
      PartTree.combinedCost s.text (w.2.1 + fm.2.1) (w.2.2 + fm.2.2 + 1),
      fm.2.2, w.1.numPieces⟩
  | .pattern (.transposeSub i j k) =>
    let w := weakTransposeSub s.text s.tree i j k
    let fm := frontMerge s.text w.1
    ⟨⟨s.text, fm.1⟩, fm.1.queryCount s.text,
      PartTree.combinedCost s.text (w.2.1 + fm.2.1) (w.2.2 + fm.2.2 + 1),
      fm.2.2, w.1.numPieces⟩
  | .pattern (.copySub i j k) =>
    let w := weakCopySub s.text s.tree i j k
    let fm := frontMerge s.text w.1
    ⟨⟨s.text, fm.1⟩, fm.1.queryCount s.text,
      PartTree.combinedCost s.text (w.2.1 + fm.2.1) (w.2.2 + fm.2.2 + 1),
      fm.2.2, w.1.numPieces⟩
  | .extendTextLeft c =>
    let T' := c :: s.text
    let tRef := s.tree.refreshRanges T'
    let fm := frontMerge T' tRef
    ⟨⟨T', fm.1⟩, fm.1.queryCount T',
      PartTree.combinedCost T' fm.2.1 (1 + fm.2.2 + 1),
      fm.2.2, tRef.numPieces⟩

/-- `stepOnline` preserves nonemptiness of the text. -/
theorem stepOnline_text_ne_nil {s : OnlineState α} (hT : s.text ≠ []) (op : OnlineOp α) :
    (stepOnline s op).state.text ≠ [] := by
  cases op with
  | extendTextLeft c => exact List.cons_ne_nil c s.text
  | pattern pop => cases pop <;> exact hT

/-- **Problem 2 Correctness (all operations, including `copySub` and `extendTextLeft`)**
(`prob:dyn_pattern_online_text`, `main.tex:599`):
for nonempty `s.text`, `OnlineValid s`, and admissible `op`, `stepOnline s op` preserves
`OnlineValid`, applies the exact semantic transition `applyOnlineOp`, and outputs the exact
`occurrenceCount` of the updated pattern in the updated text. -/
theorem stepOnline_spec {s : OnlineState α} {op : OnlineOp α}
    (hT : s.text ≠ []) (h : OnlineValid s) (hop : op.Valid (s.text, s.tree.pattern)) :
    let res := stepOnline s op
    OnlineValid res.state ∧
      (res.state.text, res.state.tree.pattern) = applyOnlineOp (s.text, s.tree.pattern) op ∧
      res.occCount = occurrenceCount res.state.tree.pattern res.state.text := by
  cases op with
  | extendTextLeft c =>
    rw [applyOnlineOp_extendTextLeft]
    dsimp only [stepOnline]
    have href := PartTree.validWeak_refreshRanges_cons h.weak c
    obtain ⟨hv, hfm, _, _⟩ := frontMerge_spec href
    have hpat := hv.pattern_eq
    have hov : OnlineValid ⟨c :: s.text,
        (frontMerge (c :: s.text) (s.tree.refreshRanges (c :: s.text))).1⟩ :=
      ⟨hpat ▸ hv, hfm⟩
    exact ⟨hov, Prod.ext rfl hpat, hov.queryCount_eq⟩
  | pattern pop =>
    rw [applyOnlineOp_pattern]
    rw [OnlineOp.valid_pattern] at hop
    cases pop with
    | search P' =>
      rw [applyPatternOp_search]
      dsimp only [stepOnline]
      obtain ⟨hv, _, _⟩ := PartTree.ofGreedySearch_spec (T := s.text) (P := P') hT
      have hpat := hv.pattern_eq
      have hfm : ∀ hlen : 2 ≤ (PartTree.ofGreedySearch s.text P').1.toPieces.length,
          ¬ Occurs ((PartTree.ofGreedySearch s.text P').1.toPieces[0] ++
            (PartTree.ofGreedySearch s.text P').1.toPieces[1]) s.text := fun hlen => by
        simp only [PartTree.toPieces_eq_map] at hlen ⊢
        exact hv.part.partition.maximal 0 hlen
      have hweak : PartTree.ValidWeak s.text (PartTree.ofGreedySearch s.text P').1.pattern
          (PartTree.ofGreedySearch s.text P').1 := by
        rw [hpat]; exact hv.toWeak
      have hov : OnlineValid ⟨s.text, (PartTree.ofGreedySearch s.text P').1⟩ := ⟨hweak, hfm⟩
      exact ⟨hov, Prod.ext rfl hpat, hov.queryCount_eq⟩
    | insertChar i c =>
      rw [PatternOp.valid_insertChar] at hop
      dsimp only [stepOnline]
      obtain ⟨hw, _, _, _⟩ := weakInsertChar_spec h.weak hop c
      obtain ⟨hv, hfm, _, _⟩ := frontMerge_spec hw
      have hpat := hv.pattern_eq
      have hov : OnlineValid ⟨s.text, (frontMerge s.text (weakInsertChar s.text s.tree i c).1).1⟩ :=
        ⟨hpat ▸ hv, hfm⟩
      exact ⟨hov, Prod.ext rfl hpat, hov.queryCount_eq⟩
    | deleteChar i =>
      rw [PatternOp.valid_deleteChar] at hop
      dsimp only [stepOnline]
      obtain ⟨hw, _, _, _⟩ := weakDeleteChar_spec h.weak hop
      obtain ⟨hv, hfm, _, _⟩ := frontMerge_spec hw
      have hpat := hv.pattern_eq
      have hov : OnlineValid ⟨s.text, (frontMerge s.text (weakDeleteChar s.text s.tree i).1).1⟩ :=
        ⟨hpat ▸ hv, hfm⟩
      exact ⟨hov, Prod.ext rfl hpat, hov.queryCount_eq⟩
    | deleteSub i j =>
      rw [PatternOp.valid_deleteSub] at hop
      dsimp only [stepOnline]
      obtain ⟨hw, _, _, _⟩ := weakDeleteSub_spec h.weak hop.1 hop.2
      obtain ⟨hv, hfm, _, _⟩ := frontMerge_spec hw
      have hpat := hv.pattern_eq
      have hov : OnlineValid ⟨s.text, (frontMerge s.text (weakDeleteSub s.text s.tree i j).1).1⟩ :=
        ⟨hpat ▸ hv, hfm⟩
      exact ⟨hov, Prod.ext rfl hpat, hov.queryCount_eq⟩
    | transposeSub i j k =>
      rw [PatternOp.valid_transposeSub] at hop
      dsimp only [stepOnline]
      obtain ⟨hw, _, _, _⟩ := weakTransposeSub_spec h.weak hop.1 hop.2.1 hop.2.2
      obtain ⟨hv, hfm, _, _⟩ := frontMerge_spec hw
      have hpat := hv.pattern_eq
      have hov : OnlineValid ⟨s.text,
          (frontMerge s.text (weakTransposeSub s.text s.tree i j k).1).1⟩ :=
        ⟨hpat ▸ hv, hfm⟩
      exact ⟨hov, Prod.ext rfl hpat, hov.queryCount_eq⟩
    | copySub i j k =>
      rw [PatternOp.valid_copySub] at hop
      dsimp only [stepOnline]
      have hw := weakCopySub_spec h.weak hop.1 hop.2.1 hop.2.2
      obtain ⟨hv, hfm, _, _⟩ := frontMerge_spec hw
      have hpat := hv.pattern_eq
      have hov : OnlineValid ⟨s.text,
          (frontMerge s.text (weakCopySub s.text s.tree i j k).1).1⟩ :=
        ⟨hpat ▸ hv, hfm⟩
      exact ⟨hov, Prod.ext rfl hpat, hov.queryCount_eq⟩

/-- Execute a sequence of `OnlineOp`s from initial state `s`, returning the final state, total
work, and total `frontMerge` concatenations performed. -/
def runOnlineOps (s : OnlineState α) : List (OnlineOp α) → OnlineState α × ℕ × ℕ
  | [] => (s, 0, 0)
  | op :: ops =>
    let r := stepOnline s op
    let rest := runOnlineOps r.state ops
    (rest.1, r.cost + rest.2.1, r.merges + rest.2.2)

/-- Predicate asserting that every step in `ops` is admissible and preserves `|P| ≤ |T|`. -/
def AdmissibleTrace (s : OnlineState α) : List (OnlineOp α) → Prop
  | [] => s.tree.pattern.length ≤ s.text.length
  | op :: ops =>
    s.tree.pattern.length ≤ s.text.length ∧
      op.Valid (s.text, s.tree.pattern) ∧
      AdmissibleTrace (stepOnline s op).state ops

/-- Equation lemma exposing `frontMerge` in terms of `frontMergeAux`. -/
theorem frontMerge_eq_aux (T : List α) (t : PartTree α) :
    frontMerge T t = frontMergeAux t.numPieces T t := by rfl

/-- Step equation for `frontMergeAux` when two leading pieces are popped via `popMin`. -/
theorem frontMergeAux_succ_of_popMin (fuel' : ℕ) {T : List α} {t t₁ t₂ : PartTree α}
    {Q₁ Q₂ : List α} {sr₁ sr₂ : ℕ × ℕ} {s₁ s₂ : ℕ}
    (hpop1 : t.popMin = some (t₁, (Q₁, sr₁), s₁))
    (hpop2 : t₁.popMin = some (t₂, (Q₂, sr₂), s₂)) :
    frontMergeAux (fuel' + 1) T t =
      let sr := concatRangeFull T Q₁.length Q₂.length sr₁ sr₂
      if sr.1 < sr.2 then
        let j := PartTree.joinWith (Q₁ ++ Q₂) sr .nil t₂
        let recRes := frontMergeAux fuel' T j.1
        (recRes.1, s₁ + s₂ + j.2 + recRes.2.1, recRes.2.2 + 1)
      else
        (t, s₁ + s₂, 0) := by
  dsimp only [frontMergeAux]
  rw [hpop1]
  dsimp only
  rw [hpop2]

/-- Tree equation for `weakCopySub`. -/
theorem weakCopySub_tree_eq (T : List α) (t : PartTree α) (i j k : ℕ) :
    (weakCopySub T t i j k).1 =
      (PartTree.join
        (PartTree.join (PartTree.splitAtCharRaw T t k).left
          (PartTree.splitAtCharRaw T (PartTree.splitAtCharRaw T t i).right (j - i)).left).1
        (PartTree.splitAtCharRaw T t k).right).1 := by rfl

/-- Tree equation for `weakDeleteSub`. -/
theorem weakDeleteSub_tree_eq (T : List α) (t : PartTree α) (i j : ℕ) :
    (weakDeleteSub T t i j).1 =
      (PartTree.join (PartTree.splitAtCharRaw T t i).left
        (PartTree.splitAtCharRaw T (PartTree.splitAtCharRaw T t i).right (j - i)).right).1 := by
  rfl

/-- Step equation for `stepOnline` on `extendTextLeft`. -/
theorem stepOnline_extendTextLeft_eq (s : OnlineState α) (c : α) :
    stepOnline s (.extendTextLeft c) =
      let T' := c :: s.text
      let tRef := s.tree.refreshRanges T'
      let fm := frontMerge T' tRef
      ⟨⟨T', fm.1⟩, fm.1.queryCount T',
        PartTree.combinedCost T' fm.2.1 (1 + fm.2.2 + 1), fm.2.2, tRef.numPieces⟩ := by rfl

/-- Step equation for `stepOnline` on `copySub`. -/
theorem stepOnline_copySub_eq (s : OnlineState α) (i j k : ℕ) :
    stepOnline s (.pattern (.copySub i j k)) =
      let w := weakCopySub s.text s.tree i j k
      let fm := frontMerge s.text w.1
      ⟨⟨s.text, fm.1⟩, fm.1.queryCount s.text,
        PartTree.combinedCost s.text (w.2.1 + fm.2.1) (w.2.2 + fm.2.2 + 1),
        fm.2.2, w.1.numPieces⟩ := by rfl

/-- Step equation for `stepOnline` on `deleteSub`. -/
theorem stepOnline_deleteSub_eq (s : OnlineState α) (i j : ℕ) :
    stepOnline s (.pattern (.deleteSub i j)) =
      let w := weakDeleteSub s.text s.tree i j
      let fm := frontMerge s.text w.1
      ⟨⟨s.text, fm.1⟩, fm.1.queryCount s.text,
        PartTree.combinedCost s.text (w.2.1 + fm.2.1) (w.2.2 + fm.2.2 + 1),
        fm.2.2, w.1.numPieces⟩ := by rfl

/-- Base equation for `runOnlineOps` on the empty operation list. -/
@[simp] theorem runOnlineOps_nil (s : OnlineState α) :
    runOnlineOps s [] = (s, 0, 0) := by rfl

/-- Step equation for `runOnlineOps` on a nonempty operation list. -/
theorem runOnlineOps_cons (s : OnlineState α) (op : OnlineOp α) (ops : List (OnlineOp α)) :
    runOnlineOps s (op :: ops) =
      let r := stepOnline s op
      let rest := runOnlineOps r.state ops
      (rest.1, r.cost + rest.2.1, r.merges + rest.2.2) := by rfl

/-- Concatenation law for `runOnlineOps`. -/
theorem runOnlineOps_append (s : OnlineState α) (ops₁ ops₂ : List (OnlineOp α)) :
    let r1 := runOnlineOps s ops₁
    let r2 := runOnlineOps r1.1 ops₂
    runOnlineOps s (ops₁ ++ ops₂) = (r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2) := by
  induction ops₁ generalizing s with
  | nil => simp [runOnlineOps]
  | cons op tl ih =>
    simp only [List.cons_append, runOnlineOps]
    rw [ih (stepOnline s op).state]
    ext <;> simp [Nat.add_assoc]

/-- Base characterization of `AdmissibleTrace` on the empty operation list. -/
theorem admissibleTrace_nil (s : OnlineState α) :
    AdmissibleTrace s [] ↔ s.tree.pattern.length ≤ s.text.length := by rfl

/-- Step characterization of `AdmissibleTrace` on a nonempty operation list. -/
theorem admissibleTrace_cons (s : OnlineState α) (op : OnlineOp α) (ops : List (OnlineOp α)) :
    AdmissibleTrace s (op :: ops) ↔
      s.tree.pattern.length ≤ s.text.length ∧
        op.Valid (s.text, s.tree.pattern) ∧
        AdmissibleTrace (stepOnline s op).state ops := by rfl

/-- Concatenation law for `AdmissibleTrace`. -/
theorem admissibleTrace_append {s : OnlineState α} {ops₁ ops₂ : List (OnlineOp α)}
    (h1 : AdmissibleTrace s ops₁)
    (h2 : AdmissibleTrace (runOnlineOps s ops₁).1 ops₂) :
    AdmissibleTrace s (ops₁ ++ ops₂) := by
  induction ops₁ generalizing s with
  | nil => exact h2
  | cons op tl ih =>
    exact ⟨h1.1, h1.2.1, ih h1.2.2 h2⟩

end WeakTreeOps

/-! ## Sharp Repaired Theorem 4: `O(log |T|)` Amortized Cost for Non-Copy Online Operations -/

section RepairedTheorem4

variable {α : Type*}

/-- Predicate selecting the Problem 2 operations that change the weak partition size by at most
a constant (`O(1)`): all Problem 2 operations except `copySub`. -/
def OnlineOp.IsNonCopy : OnlineOp α → Prop
  | .pattern (.copySub _ _ _) => False
  | _ => True

/-- `extendTextLeft` satisfies `IsNonCopy`. -/
@[simp] theorem OnlineOp.isNonCopy_extendTextLeft (c : α) :
    (OnlineOp.extendTextLeft c).IsNonCopy := by trivial
/-- `search` satisfies `IsNonCopy`. -/
@[simp] theorem OnlineOp.isNonCopy_pattern_search (P' : List α) :
    (OnlineOp.pattern (.search P')).IsNonCopy := by trivial
/-- `insertChar` satisfies `IsNonCopy`. -/
@[simp] theorem OnlineOp.isNonCopy_pattern_insertChar (i : ℕ) (c : α) :
    (OnlineOp.pattern (.insertChar i c)).IsNonCopy := by trivial
/-- `deleteChar` satisfies `IsNonCopy`. -/
@[simp] theorem OnlineOp.isNonCopy_pattern_deleteChar (i : ℕ) :
    (@OnlineOp.pattern α (.deleteChar i)).IsNonCopy := by trivial
/-- `deleteSub` satisfies `IsNonCopy`. -/
@[simp] theorem OnlineOp.isNonCopy_pattern_deleteSub (i j : ℕ) :
    (@OnlineOp.pattern α (.deleteSub i j)).IsNonCopy := by trivial
/-- `transposeSub` satisfies `IsNonCopy`. -/
@[simp] theorem OnlineOp.isNonCopy_pattern_transposeSub (i j t : ℕ) :
    (@OnlineOp.pattern α (.transposeSub i j t)).IsNonCopy := by trivial
/-- `copySub` does not satisfy `IsNonCopy`. -/
@[simp] theorem OnlineOp.not_isNonCopy_pattern_copySub (i j t : ℕ) :
    ¬ (@OnlineOp.pattern α (.copySub i j t)).IsNonCopy := by intro h; exact h

/-- Characterization of `OnlineOp.IsNonCopy` for arbitrary `op : OnlineOp α`. -/
theorem OnlineOp.isNonCopy_iff (op : OnlineOp α) :
    op.IsNonCopy ↔ ∀ i j t, op ≠ .pattern (.copySub i j t) := by
  cases op with
  | extendTextLeft c => simp
  | pattern pop => cases pop <;> simp

/-- The potential function of Section 7 (`main.tex:609`):
`Φ(D) = 20 * E(D) * Real.logb 2 (|T| + 4)`, where `E(D) = D.tree.numPieces` is the number of
elements in the weak occurrence partition. -/
noncomputable def onlinePotential (s : OnlineState α) : ℝ :=
  20 * (s.tree.numPieces : ℝ) * Real.logb 2 ((s.text.length : ℝ) + 4)

/-- Expansion lemma for `onlinePotential`. -/
theorem onlinePotential_eq (s : OnlineState α) :
    onlinePotential s =
      20 * (s.tree.numPieces : ℝ) * Real.logb 2 ((s.text.length : ℝ) + 4) := by rfl

/-- `2 ≤ Real.logb 2 (n + 4)` for every `n : ℕ`. -/
private theorem two_le_logb_add_four (n : ℕ) : (2 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 4) := by
  have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) + 4 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h4
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle

/-- `Real.logb 2 (n + 4)` is strictly positive (in fact `≥ 2`). -/
private theorem logb_add_four_pos (n : ℕ) : (0 : ℝ) < Real.logb 2 ((n : ℝ) + 4) :=
  lt_of_lt_of_le (by norm_num) (two_le_logb_add_four n)

/-- `onlinePotential s ≥ 0` for every online state `s`. -/
theorem onlinePotential_nonneg (s : OnlineState α) : 0 ≤ onlinePotential s := by
  dsimp only [onlinePotential]
  have h1 : (0 : ℝ) ≤ 20 * (s.tree.numPieces : ℝ) := by positivity
  exact mul_nonneg h1 (logb_add_four_pos s.text.length).le

/-- `onlinePotential` vanishes on the empty pattern tree. -/
theorem onlinePotential_nil (T : List α) : onlinePotential ⟨T, (.nil : PartTree α)⟩ = 0 := by
  simp [onlinePotential]

/-- Natural-number `Nat.log 2 (n + 4) + 1` is bounded by `2 * Real.logb 2 (n + 4)`. -/
private theorem nat_log_add_one_le_two_logb (n : ℕ) :
    ((Nat.log 2 (n + 4) + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 ((n : ℝ) + 4) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 (n + 4)) ≤ (n : ℝ) + 4 := by
    have hnat : 2 ^ Nat.log 2 (n + 4) ≤ n + 4 := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast hnat
  have hlog : (Nat.log 2 (n + 4) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 4) := by
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  have h2 := two_le_logb_add_four n
  push_cast
  linarith

/-- Key logarithmic increment bound for text extension (`|T| : n → n + 1`):
when `E ≤ n`, `20 * E * (log₂(n + 5) - log₂(n + 4)) ≤ 20 * log₂(n + 5)`. -/
private theorem text_extension_potential_drift {E n : ℕ} (hEn : E ≤ n) :
    20 * (E : ℝ) * (Real.logb 2 (((n + 1 : ℕ) : ℝ) + 4) - Real.logb 2 ((n : ℝ) + 4)) ≤
      20 * Real.logb 2 (((n + 1 : ℕ) : ℝ) + 4) := by
  have hpos4 : (0 : ℝ) < (n : ℝ) + 4 := by positivity
  have hpos5 : (0 : ℝ) < (n : ℝ) + 5 := by positivity
  have hlog2 : (0.5 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_pos : (0 : ℝ) < Real.log 2 := lt_trans (by norm_num) hlog2
  have h5eq : (((n + 1 : ℕ) : ℝ) + 4) = (n : ℝ) + 5 := by push_cast; ring
  have hdiff : Real.logb 2 (((n + 1 : ℕ) : ℝ) + 4) - Real.logb 2 ((n : ℝ) + 4) =
      Real.log (((n : ℝ) + 5) / ((n : ℝ) + 4)) / Real.log 2 := by
    rw [h5eq, Real.logb, Real.logb, ← sub_div, ← Real.log_div hpos5.ne' hpos4.ne']
  rw [hdiff]
  have hle1 : Real.log (((n : ℝ) + 5) / ((n : ℝ) + 4)) ≤ 1 / ((n : ℝ) + 4) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hpos5 hpos4)
    have heq : ((n : ℝ) + 5) / ((n : ℝ) + 4) - 1 = 1 / ((n : ℝ) + 4) := by
      field_simp; ring
    linarith
  have hdiv : Real.log (((n : ℝ) + 5) / ((n : ℝ) + 4)) / Real.log 2 ≤
      (1 / ((n : ℝ) + 4)) / Real.log 2 :=
    div_le_div_of_nonneg_right hle1 hlog2_pos.le
  have hE_real : (E : ℝ) ≤ (n : ℝ) + 4 := by
    have : E ≤ n + 4 := by omega
    exact_mod_cast this
  have hprod : (E : ℝ) * (Real.log (((n : ℝ) + 5) / ((n : ℝ) + 4)) / Real.log 2) ≤
      1 / Real.log 2 := by
    calc (E : ℝ) * (Real.log (((n : ℝ) + 5) / ((n : ℝ) + 4)) / Real.log 2)
        ≤ (E : ℝ) * ((1 / ((n : ℝ) + 4)) / Real.log 2) :=
          mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg E)
      _ ≤ ((n : ℝ) + 4) * ((1 / ((n : ℝ) + 4)) / Real.log 2) :=
          mul_le_mul_of_nonneg_right hE_real (by positivity)
      _ = 1 / Real.log 2 := by field_simp
  have hinv : 1 / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ hlog2_pos]
    linarith
  have hlog5 : (2 : ℝ) ≤ Real.logb 2 (((n + 1 : ℕ) : ℝ) + 4) := two_le_logb_add_four (n + 1)
  nlinarith

/-- Amortized upper bound per step for non-copy Problem 2 operations (`th:online` repaired). -/
noncomputable def onlineAmortizedBound (T T' : List α) : OnlineOp α → ℝ
  | .pattern (.search P') =>
    3 * (P'.length : ℝ) + 36 * (minPartitionSize T P' : ℝ) * Real.logb 2 ((T.length : ℝ) + 4)
  | _ => 200 * Real.logb 2 ((T'.length : ℝ) + 4)

/-- Amortized bound equation for `extendTextLeft`. -/
@[simp] theorem onlineAmortizedBound_extendTextLeft (T T' : List α) (c : α) :
    onlineAmortizedBound T T' (.extendTextLeft c) = 200 * Real.logb 2 ((T'.length : ℝ) + 4) := by
  rfl
/-- Amortized bound equation for `search`. -/
@[simp] theorem onlineAmortizedBound_pattern_search (T T' P' : List α) :
    onlineAmortizedBound T T' (.pattern (.search P')) =
      3 * (P'.length : ℝ) +
        36 * (minPartitionSize T P' : ℝ) * Real.logb 2 ((T.length : ℝ) + 4) := by rfl
/-- Amortized bound equation for `insertChar`. -/
@[simp] theorem onlineAmortizedBound_pattern_insertChar (T T' : List α) (i : ℕ) (c : α) :
    onlineAmortizedBound T T' (.pattern (.insertChar i c)) =
      200 * Real.logb 2 ((T'.length : ℝ) + 4) := by rfl
/-- Amortized bound equation for `deleteChar`. -/
@[simp] theorem onlineAmortizedBound_pattern_deleteChar (T T' : List α) (i : ℕ) :
    onlineAmortizedBound T T' (.pattern (.deleteChar i)) =
      200 * Real.logb 2 ((T'.length : ℝ) + 4) := by rfl
/-- Amortized bound equation for `deleteSub`. -/
@[simp] theorem onlineAmortizedBound_pattern_deleteSub (T T' : List α) (i j : ℕ) :
    onlineAmortizedBound T T' (.pattern (.deleteSub i j)) =
      200 * Real.logb 2 ((T'.length : ℝ) + 4) := by rfl
/-- Amortized bound equation for `transposeSub`. -/
@[simp] theorem onlineAmortizedBound_pattern_transposeSub (T T' : List α) (i j t : ℕ) :
    onlineAmortizedBound T T' (.pattern (.transposeSub i j t)) =
      200 * Real.logb 2 ((T'.length : ℝ) + 4) := by rfl
/-- Amortized bound equation for `copySub`. -/
@[simp] theorem onlineAmortizedBound_pattern_copySub (T T' : List α) (i j t : ℕ) :
    onlineAmortizedBound T T' (.pattern (.copySub i j t)) =
      200 * Real.logb 2 ((T'.length : ℝ) + 4) := by rfl

/-- Amortized bound for any non-search `OnlineOp`. -/
theorem onlineAmortizedBound_of_ne_search {T T' : List α} {op : OnlineOp α}
    (h : ∀ P', op ≠ .pattern (.search P')) :
    onlineAmortizedBound T T' op = 200 * Real.logb 2 ((T'.length : ℝ) + 4) := by
  cases op with
  | extendTextLeft c => rfl
  | pattern pop =>
    cases pop with
    | search P' => exact absurd rfl (h P')
    | _ => rfl

section LinearOrderAmortized

variable [LinearOrder α]

/-- Helper: amortized bound for any weak edit followed by `frontMerge`. -/
private theorem amortized_weak_edit_plus_frontMerge {T P P' : List α} {t tRaw : PartTree α}
    {treeSteps rangeOps Δ : ℕ}
    (ht : PartTree.ValidWeak T P t)
    (htRaw : PartTree.ValidWeak T P' tRaw)
    (hPT : P.length ≤ T.length)
    (hΔ : tRaw.numPieces ≤ t.numPieces + Δ) (hΔle : Δ ≤ 3)
    (hRaw_s : treeSteps ≤ 21 * t.height + 20) (hRaw_r : rangeOps ≤ 6) :
    let fm := frontMerge T tRaw
    let cost := PartTree.combinedCost T (treeSteps + fm.2.1) (rangeOps + fm.2.2 + 1)
    (cost : ℝ) + onlinePotential ⟨T, fm.1⟩ - onlinePotential ⟨T, t⟩ ≤
      200 * Real.logb 2 ((T.length : ℝ) + 4) := by
  obtain ⟨_, _, hnp, hfm_steps⟩ := frontMerge_spec htRaw
  set fm := frontMerge T tRaw
  have ht_np : t.numPieces ≤ T.length := ht.numPieces_le_length.trans hPT
  have htRaw_np : tRaw.numPieces ≤ T.length + 3 := by omega
  have ht_h : t.height ≤ 2 * Nat.log 2 (T.length + 4) + 1 := by
    have h1 := ht.height_le_log
    have h2 : Nat.log 2 (P.length + 1) ≤ Nat.log 2 (T.length + 4) := Nat.log_mono_right (by omega)
    omega
  have hlogRaw : Nat.log 2 (tRaw.numPieces + 1) ≤ Nat.log 2 (T.length + 4) :=
    Nat.log_mono_right (by omega)
  have hlogT : Nat.log 2 T.length ≤ Nat.log 2 (T.length + 4) := Nat.log_mono_right (by omega)
  have hfm_s2 : fm.2.1 ≤ (fm.2.2 + 1) * (6 * (Nat.log 2 (T.length + 4) + 1)) := by
    have : 3 * (2 * Nat.log 2 (tRaw.numPieces + 1) + 1) + 2 ≤
        6 * (Nat.log 2 (T.length + 4) + 1) := by omega
    exact hfm_steps.trans (Nat.mul_le_mul_left _ this)
  have hcost_nat :
      PartTree.combinedCost T (treeSteps + fm.2.1) (rangeOps + fm.2.2 + 1) ≤
        54 * (Nat.log 2 (T.length + 4) + 1) +
          (fm.2.2 + 1) * (8 * (Nat.log 2 (T.length + 4) + 1)) := by
    rw [PartTree.combinedCost_eq]
    have h1 : (rangeOps + fm.2.2 + 1) * (2 * (Nat.log 2 T.length + 1)) ≤
        (6 + (fm.2.2 + 1)) * (2 * (Nat.log 2 (T.length + 4) + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (6 + (fm.2.2 + 1)) * (2 * (Nat.log 2 (T.length + 4) + 1)) =
        12 * (Nat.log 2 (T.length + 4) + 1) +
          (fm.2.2 + 1) * (2 * (Nat.log 2 (T.length + 4) + 1)) := by ring
    have h3 : (fm.2.2 + 1) * (6 * (Nat.log 2 (T.length + 4) + 1)) +
        (fm.2.2 + 1) * (2 * (Nat.log 2 (T.length + 4) + 1)) =
        (fm.2.2 + 1) * (8 * (Nat.log 2 (T.length + 4) + 1)) := by ring
    have h4 : treeSteps ≤ 42 * (Nat.log 2 (T.length + 4) + 1) := by omega
    omega
  have hcost_real :
      ((PartTree.combinedCost T (treeSteps + fm.2.1) (rangeOps + fm.2.2 + 1) : ℕ) : ℝ) ≤
        108 * Real.logb 2 ((T.length : ℝ) + 4) +
          16 * ((fm.2.2 : ℝ) + 1) * Real.logb 2 ((T.length : ℝ) + 4) := by
    have hle : ((PartTree.combinedCost T (treeSteps + fm.2.1) (rangeOps + fm.2.2 + 1) : ℕ) : ℝ) ≤
        ((54 * (Nat.log 2 (T.length + 4) + 1) +
          (fm.2.2 + 1) * (8 * (Nat.log 2 (T.length + 4) + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hcost_nat
    have hlogR := nat_log_add_one_le_two_logb T.length
    have hnn : (0 : ℝ) ≤ (fm.2.2 : ℝ) + 1 := by positivity
    push_cast at hle hlogR ⊢
    nlinarith
  have hpot_diff :
      onlinePotential ⟨T, fm.1⟩ - onlinePotential ⟨T, t⟩ ≤
        (60 - 20 * (fm.2.2 : ℝ)) * Real.logb 2 ((T.length : ℝ) + 4) := by
    dsimp only [onlinePotential]
    have hE_nat : fm.1.numPieces + fm.2.2 ≤ t.numPieces + 3 := by omega
    have hE_real : (fm.1.numPieces : ℝ) - (t.numPieces : ℝ) ≤ 3 - (fm.2.2 : ℝ) := by
      have : (fm.1.numPieces : ℝ) + (fm.2.2 : ℝ) ≤ (t.numPieces : ℝ) + 3 := by
        exact_mod_cast hE_nat
      linarith
    have hpos := logb_add_four_pos T.length
    nlinarith
  have hpos := logb_add_four_pos T.length
  have hfm_nn : (0 : ℝ) ≤ (fm.2.2 : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Sharp Repaired Theorem 4 (single-step potential inequality)** (`th:online`,
`main.tex:603-621`):
for any nonempty text `T`, `OnlineValid` state `s` with `|P| ≤ |T|`, and any admissible
**non-copy** Problem 2 operation (`insertChar`, `deleteChar`, `deleteSub`, `transposeSub`,
`extendTextLeft`, or `search`):
* all non-copy edits and left text extensions have amortized cost
  `≤ 200 * Real.logb 2 (|T'| + 4)` (`O(log |T'|)`);
* pattern search `search P'` has amortized cost
  `≤ 3 * |P'| + 36 * |P'|_T * Real.logb 2 (|T| + 4)` (`O(|P'| + |P'|_T log |T|)`). -/
theorem th_online_single_step_amortized {s : OnlineState α} {op : OnlineOp α}
    (hT : s.text ≠ []) (h : OnlineValid s) (hPT : s.tree.pattern.length ≤ s.text.length)
    (hop : op.Valid (s.text, s.tree.pattern)) (hnc : op.IsNonCopy) :
    let res := stepOnline s op
    (res.cost : ℝ) + onlinePotential res.state - onlinePotential s ≤
      onlineAmortizedBound s.text res.state.text op := by
  cases op with
  | extendTextLeft c =>
    dsimp only [stepOnline, onlineAmortizedBound]
    set T' := c :: s.text
    have href := PartTree.validWeak_refreshRanges_cons h.weak c
    obtain ⟨_, _, hnp, hfm_steps⟩ := frontMerge_spec href
    set fm := frontMerge T' (s.tree.refreshRanges T')
    have hE_le : s.tree.numPieces ≤ s.text.length := h.weak.numPieces_le_length.trans hPT
    have hT'_len : T'.length = s.text.length + 1 := List.length_cons
    have hlogRef : Nat.log 2 ((s.tree.refreshRanges T').numPieces + 1) ≤
        Nat.log 2 (T'.length + 4) := by
      rw [PartTree.numPieces_refreshRanges, hT'_len]
      exact Nat.log_mono_right (by omega)
    have hlogT' : Nat.log 2 T'.length ≤ Nat.log 2 (T'.length + 4) := Nat.log_mono_right (by omega)
    have hfm_s2 : fm.2.1 ≤ (fm.2.2 + 1) * (6 * (Nat.log 2 (T'.length + 4) + 1)) := by
      have : 3 * (2 * Nat.log 2 ((s.tree.refreshRanges T').numPieces + 1) + 1) + 2 ≤
          6 * (Nat.log 2 (T'.length + 4) + 1) := by omega
      exact hfm_steps.trans (Nat.mul_le_mul_left _ this)
    have hcost_nat : PartTree.combinedCost T' fm.2.1 (1 + fm.2.2 + 1) ≤
        2 * (Nat.log 2 (T'.length + 4) + 1) +
          (fm.2.2 + 1) * (8 * (Nat.log 2 (T'.length + 4) + 1)) := by
      rw [PartTree.combinedCost_eq]
      have h1 : (1 + fm.2.2 + 1) * (2 * (Nat.log 2 T'.length + 1)) ≤
          (1 + (fm.2.2 + 1)) * (2 * (Nat.log 2 (T'.length + 4) + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : (1 + (fm.2.2 + 1)) * (2 * (Nat.log 2 (T'.length + 4) + 1)) =
          2 * (Nat.log 2 (T'.length + 4) + 1) +
            (fm.2.2 + 1) * (2 * (Nat.log 2 (T'.length + 4) + 1)) := by ring
      have h3 : (fm.2.2 + 1) * (6 * (Nat.log 2 (T'.length + 4) + 1)) +
          (fm.2.2 + 1) * (2 * (Nat.log 2 (T'.length + 4) + 1)) =
          (fm.2.2 + 1) * (8 * (Nat.log 2 (T'.length + 4) + 1)) := by ring
      omega
    have hcost_real : ((PartTree.combinedCost T' fm.2.1 (1 + fm.2.2 + 1) : ℕ) : ℝ) ≤
        4 * Real.logb 2 ((T'.length : ℝ) + 4) +
          16 * ((fm.2.2 : ℝ) + 1) * Real.logb 2 ((T'.length : ℝ) + 4) := by
      have hle : ((PartTree.combinedCost T' fm.2.1 (1 + fm.2.2 + 1) : ℕ) : ℝ) ≤
          ((2 * (Nat.log 2 (T'.length + 4) + 1) +
            (fm.2.2 + 1) * (8 * (Nat.log 2 (T'.length + 4) + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hcost_nat
      have hlogR := nat_log_add_one_le_two_logb T'.length
      have hnn : (0 : ℝ) ≤ (fm.2.2 : ℝ) + 1 := by positivity
      push_cast at hle hlogR ⊢
      nlinarith
    have hdrift := text_extension_potential_drift hE_le
    rw [← hT'_len] at hdrift
    have hnp_eq : (fm.1.numPieces : ℝ) + (fm.2.2 : ℝ) = (s.tree.numPieces : ℝ) := by
      rw [PartTree.numPieces_refreshRanges] at hnp
      exact_mod_cast hnp
    have hpot_diff :
        onlinePotential ⟨T', fm.1⟩ - onlinePotential s ≤
          (20 - 20 * (fm.2.2 : ℝ)) * Real.logb 2 ((T'.length : ℝ) + 4) := by
      dsimp only [onlinePotential]
      have hsub : (fm.1.numPieces : ℝ) = (s.tree.numPieces : ℝ) - (fm.2.2 : ℝ) := by linarith
      rw [hsub]
      linarith
    have hpos := logb_add_four_pos T'.length
    have hfm_nn : (0 : ℝ) ≤ (fm.2.2 : ℝ) := Nat.cast_nonneg _
    nlinarith
  | pattern pop =>
    rw [OnlineOp.valid_pattern] at hop
    cases pop with
    | search P' =>
      dsimp only [stepOnline, onlineAmortizedBound]
      obtain ⟨hv, _, hcost⟩ := PartTree.ofGreedySearch_spec (T := s.text) (P := P') hT
      have hnp : (PartTree.ofGreedySearch s.text P').1.numPieces = minPartitionSize s.text P' :=
        PartTree.ofGreedySearch_numPieces hT
      have hlogT : Nat.log 2 s.text.length ≤ Nat.log 2 (s.text.length + 4) :=
        Nat.log_mono_right (by omega)
      have hcost_nat :
          (PartTree.ofGreedySearch s.text P').2 ≤
            3 * P'.length + 8 * (Nat.log 2 (s.text.length + 4) + 1) *
              minPartitionSize s.text P' := by
        have : (4 * Nat.log 2 s.text.length + 7) * minPartitionSize s.text P' ≤
            8 * (Nat.log 2 (s.text.length + 4) + 1) * minPartitionSize s.text P' :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hcost_real :
          ((PartTree.ofGreedySearch s.text P').2 : ℝ) ≤
            3 * (P'.length : ℝ) +
              16 * (minPartitionSize s.text P' : ℝ) * Real.logb 2 ((s.text.length : ℝ) + 4) := by
        have hle : ((PartTree.ofGreedySearch s.text P').2 : ℝ) ≤
            ((3 * P'.length + 8 * (Nat.log 2 (s.text.length + 4) + 1) *
              minPartitionSize s.text P' : ℕ) : ℝ) := by exact_mod_cast hcost_nat
        have hlogR := nat_log_add_one_le_two_logb s.text.length
        have hmp_nn : (0 : ℝ) ≤ (minPartitionSize s.text P' : ℝ) := Nat.cast_nonneg _
        push_cast at hle hlogR ⊢
        nlinarith
      have hpot_old := onlinePotential_nonneg s
      have hpot_new : onlinePotential ⟨s.text, (PartTree.ofGreedySearch s.text P').1⟩ =
          20 * (minPartitionSize s.text P' : ℝ) * Real.logb 2 ((s.text.length : ℝ) + 4) := by
        dsimp only [onlinePotential]; rw [hnp]
      linarith
    | insertChar i c =>
      rw [PatternOp.valid_insertChar] at hop
      dsimp only [stepOnline, onlineAmortizedBound]
      obtain ⟨hw, hnp, hs, hr⟩ := weakInsertChar_spec h.weak hop c
      exact amortized_weak_edit_plus_frontMerge h.weak hw hPT hnp (by omega) (by omega) (by omega)
    | deleteChar i =>
      rw [PatternOp.valid_deleteChar] at hop
      dsimp only [stepOnline, onlineAmortizedBound]
      obtain ⟨hw, hnp, hs, hr⟩ := weakDeleteChar_spec h.weak hop
      exact amortized_weak_edit_plus_frontMerge h.weak hw hPT hnp (by omega) (by omega) (by omega)
    | deleteSub i j =>
      rw [PatternOp.valid_deleteSub] at hop
      dsimp only [stepOnline, onlineAmortizedBound]
      obtain ⟨hw, hnp, hs, hr⟩ := weakDeleteSub_spec h.weak hop.1 hop.2
      exact amortized_weak_edit_plus_frontMerge h.weak hw hPT hnp (by omega) (by omega) (by omega)
    | transposeSub i j k =>
      rw [PatternOp.valid_transposeSub] at hop
      dsimp only [stepOnline, onlineAmortizedBound]
      obtain ⟨hw, hnp, hs, hr⟩ := weakTransposeSub_spec h.weak hop.1 hop.2.1 hop.2.2
      exact amortized_weak_edit_plus_frontMerge h.weak hw hPT hnp le_rfl hs hr
    | copySub _ _ _ => exact hnc.elim

/-- Sum of amortized bounds over a sequence of online operations. -/
noncomputable def totalAmortizedBound (s : OnlineState α) : List (OnlineOp α) → ℝ
  | [] => 0
  | op :: ops =>
    let r := stepOnline s op
    onlineAmortizedBound s.text r.state.text op + totalAmortizedBound r.state ops

/-- Base equation for `totalAmortizedBound` on the empty operation list. -/
@[simp] theorem totalAmortizedBound_nil (s : OnlineState α) :
    totalAmortizedBound s [] = 0 := by rfl

/-- Step equation for `totalAmortizedBound` on a nonempty operation list. -/
@[simp] theorem totalAmortizedBound_cons (s : OnlineState α) (op : OnlineOp α)
    (ops : List (OnlineOp α)) :
    totalAmortizedBound s (op :: ops) =
      onlineAmortizedBound s.text (stepOnline s op).state.text op +
        totalAmortizedBound (stepOnline s op).state ops := by rfl

/-- Telescoping helper: actual cost + final potential ≤ initial potential + total amortized
bound. -/
private theorem th_online_amortized_sequence_aux (s : OnlineState α) (ops : List (OnlineOp α))
    (hT : s.text ≠ []) (hov : OnlineValid s) (hadm : AdmissibleTrace s ops)
    (hnc : ∀ op ∈ ops, op.IsNonCopy) :
    ((runOnlineOps s ops).2.1 : ℝ) + onlinePotential (runOnlineOps s ops).1 ≤
      onlinePotential s + totalAmortizedBound s ops := by
  induction ops generalizing s with
  | nil => simp [runOnlineOps, totalAmortizedBound]
  | cons op tl ih =>
    have hstep_spec := stepOnline_spec hT hov hadm.2.1
    have hstep_amort := th_online_single_step_amortized hT hov hadm.1 hadm.2.1
      (hnc op List.mem_cons_self)
    have hT' : (stepOnline s op).state.text ≠ [] := stepOnline_text_ne_nil hT op
    have hrec := ih (stepOnline s op).state hT' hstep_spec.1 hadm.2.2
      (fun x hx => hnc x (List.mem_cons_of_mem _ hx))
    dsimp only [runOnlineOps, totalAmortizedBound]
    push_cast
    linarith

/-- **Sharp Repaired Theorem 4 (full multi-operation amortized sequence bound)** (`th:online`,
`main.tex:603-621`):
starting from any nonempty initial text `T₀` with an empty pattern (`Φ = 0`), for any admissible
sequence `ops` of non-copy Problem 2 operations maintaining `|P| ≤ |T|` at every step, the total
actual work across the entire sequence is at most `totalAmortizedBound ⟨T₀, .nil⟩ ops`
(`O(log |T_i|)` amortized per non-copy edit or text extension, and `O(|P'| + |P'|_T log |T_i|)`
amortized per pattern search). -/
theorem th_online_amortized_sequence (T₀ : List α) (hT₀ : T₀ ≠ [])
    (ops : List (OnlineOp α))
    (hadm : AdmissibleTrace ⟨T₀, .nil⟩ ops)
    (hnc : ∀ op ∈ ops, op.IsNonCopy) :
    ((runOnlineOps ⟨T₀, .nil⟩ ops).2.1 : ℝ) ≤ totalAmortizedBound ⟨T₀, .nil⟩ ops := by
  have hov₀ : OnlineValid ⟨T₀, .nil⟩ :=
    ⟨by rw [PartTree.pattern_nil]; exact (PartTree.valid_nil T₀).toWeak,
     fun h => by simp [PartTree.toPieces_nil] at h⟩
  have haux := th_online_amortized_sequence_aux ⟨T₀, .nil⟩ ops hT₀ hov₀ hadm hnc
  rw [onlinePotential_nil] at haux
  have hnn := onlinePotential_nonneg (runOnlineOps ⟨T₀, .nil⟩ ops).1
  linarith

end LinearOrderAmortized

end RepairedTheorem4

/-! ## Joint Non-Vacuity Witness for Online Text Dynamic Pattern Matching -/

section OnlineWitness

/-- Joint non-vacuity witness for `stepOnline_spec` and `th_online_amortized_sequence`:
starting from `T₀ = "ababaa"` (`[0, 1, 0, 1, 0, 0]`) and empty pattern, runs
`search "cab"` (`0` occurrences) followed by `extendTextLeft 'c'` (`T₁ = "cababaa"`, now `"cab"`
occurs `1` time at index `0`), verifying `OnlineValid`, `AdmissibleTrace`, `IsNonCopy`, and the
exact updated occurrence counts `0` and `1`. -/
theorem onlineText_nonvacuity_witness :
    let T₀ : List ℕ := [0, 1, 0, 1, 0, 0]
    let s₀ : OnlineState ℕ := ⟨T₀, .nil⟩
    let r₁ := stepOnline s₀ (.pattern (.search [2, 0, 1]))
    let r₂ := stepOnline r₁.state (.extendTextLeft 2)
    T₀ ≠ [] ∧
      OnlineValid r₁.state ∧
      r₁.occCount = 0 ∧
      OnlineValid r₂.state ∧
      r₂.occCount = 1 ∧
      AdmissibleTrace s₀ [.pattern (.search [2, 0, 1]), .extendTextLeft 2] ∧
      (∀ op ∈ ([OnlineOp.pattern (.search [2, 0, 1]), .extendTextLeft 2] : List (OnlineOp ℕ)),
        op.IsNonCopy) := by
  dsimp only
  set T₀ : List ℕ := [0, 1, 0, 1, 0, 0]
  have hT₀ : T₀ ≠ [] := by decide
  have hov₀ : OnlineValid ⟨T₀, .nil⟩ :=
    ⟨by rw [PartTree.pattern_nil]; exact (PartTree.valid_nil T₀).toWeak,
     fun h => by simp [PartTree.toPieces_nil] at h⟩
  have hop1 :
      (OnlineOp.pattern (.search [2, 0, 1])).Valid (T₀, (PartTree.nil : PartTree ℕ).pattern) := by
    rw [OnlineOp.valid_pattern, PatternOp.valid_search]; trivial
  have hstep1 := stepOnline_spec hT₀ hov₀ hop1
  have hpat1 : (stepOnline ⟨T₀, .nil⟩ (.pattern (.search [2, 0, 1]))).state.tree.pattern =
      [2, 0, 1] := by
    have := congrArg Prod.snd hstep1.2.1
    simpa only [applyOnlineOp_pattern, applyPatternOp_search] using this
  have hT1 : (stepOnline ⟨T₀, .nil⟩ (.pattern (.search [2, 0, 1]))).state.text = T₀ := rfl
  have hstep2 := stepOnline_spec (op := .extendTextLeft 2) (by rw [hT1]; exact hT₀) hstep1.1
    (by rw [OnlineOp.valid_extendTextLeft]; trivial)
  have hpat2 : (stepOnline (stepOnline ⟨T₀, .nil⟩ (.pattern (.search [2, 0, 1]))).state
      (.extendTextLeft 2)).state.tree.pattern = [2, 0, 1] := by
    have := congrArg Prod.snd hstep2.2.1
    simpa only [applyOnlineOp_extendTextLeft, hpat1] using this
  have hT2 : (stepOnline (stepOnline ⟨T₀, .nil⟩ (.pattern (.search [2, 0, 1]))).state
      (.extendTextLeft 2)).state.text = 2 :: T₀ := rfl
  have hno0 : ¬ Occurs [2, 0, 1] T₀ := by
    intro hocc
    obtain ⟨i, hi, hpre⟩ := occurs_iff.mp hocc
    have hmem : 2 ∈ T₀ := List.mem_of_mem_drop (hpre.subset (by simp))
    simp [T₀] at hmem
  have hocc1 : occurrenceCount [2, 0, 1] T₀ = 0 := by
    rw [← suffixRange_len_eq_occurrenceCount, suffixRange_eq_zero_of_not_occurs hno0]; rfl
  have hsa2 : suffixArray (2 :: T₀) = [6, 5, 3, 1, 4, 2, 0] :=
    suffixArray_unique (isSuffixArray_sa (2 :: T₀)) (by decide)
  have hsr2 : suffixRange (2 :: T₀) [2, 0, 1] = (6, 7) := by
    apply suffixRange_eq_of_spec (by decide) (by decide)
    intro k hk
    simp only [hsa2, T₀]
    have : k < 7 := hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp
  have hocc2 : occurrenceCount [2, 0, 1] (2 :: T₀) = 1 := by
    rw [← suffixRange_len_eq_occurrenceCount, hsr2]; rfl
  refine ⟨hT₀, hstep1.1, ?_, hstep2.1, ?_, ?_, ?_⟩
  · rw [hstep1.2.2, hpat1, hT1, hocc1]
  · rw [hstep2.2.2, hpat2, hT2, hocc2]
  · refine ⟨by simp [T₀], hop1, ?_, by rw [OnlineOp.valid_extendTextLeft]; trivial, ?_⟩
    · rw [hpat1, hT1]; decide
    · dsimp only [AdmissibleTrace]; rw [hpat2, hT2]; decide
  · intro op hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> trivial

end OnlineWitness

end Papers.arxiv_2506_11318

end
