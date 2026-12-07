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

public import Papers.arxiv_2506_11318.PartitionTree

/-!
# Static Text Dynamic Pattern Matching (Theorem 3, Section 6, Problem 1)

Formalizes the complete static-text dynamic pattern matching data structure of Monteiro & dos
Santos, *"String Matching with a Dynamic Pattern"* (`arXiv:2506.11318`, Sections 4–6,
`main.tex:508-570`):

* `PartTree.Valid T P t`: combined AVL balance + maximal range-annotated occurrence partition
  invariant, giving `O(1)` exact occurrence-count readout (`Valid.queryCount_eq`).
* `joinMaximally` (`≤ 1` `concatRangeFull` call, `O(log |P|)` tree steps) and `splitMaximally`
  (`≤ 4` suffix-range operations, `O(log |P|)` tree steps).
* **Theorem 3** (`th:edit_full`, `main.tex:508-515`): `PartTree.insertChar` and
  `PartTree.deleteChar` maintain `Valid` in `O(log |P| + log |T|)` time, hence `O(log |T|)` under
  `|P| ≤ |T|` (`th_edit_full`).
* **Section 6 Substring Editions** (`main.tex:544-570`): `PartTree.deleteSub`,
  `PartTree.transposeSub`, and persistent `PartTree.copySub` all run in `O(log |P| + log |T|)`
  (`O(log |T|)` under `|P| ≤ |T|`), independent of substring length `ℓ`.
* **Problem 1 Engine** (`ofGreedySearch`, `ofChildTableSearch`, `stepStatic`,
  `tab:complexities_static`): unified handler for all `PatternOp` operations (including `search` in
  `O(|P| + |P|_T log |T|)` or `O(|P| log |Σ|)`), with a joint non-vacuity witness
  (`staticText_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2506_11318

namespace PartTree

section MaximalTreeOps

variable {α : Type*} [LinearOrder α]

/-- Full static-text invariant for a `PartTree`: AVL-balanced and storing a maximal
range-annotated occurrence partition of `P` with respect to `T`. -/
structure Valid (T P : List α) (t : PartTree α) : Prop where
  /-- The tree satisfies AVL balance and cache consistency. -/
  avl : t.IsAVL
  /-- The in-order entries form a maximal range-annotated occurrence partition of `P` in `T`. -/
  part : IsRangePartition T P t.toEntries

/-- The empty tree is valid for the empty pattern. -/
theorem valid_nil (T : List α) : Valid T [] (.nil : PartTree α) :=
  ⟨isAVL_nil, by rw [toEntries_nil]; exact isRangePartition_nil T⟩

/-- Any occurring nonempty piece forms a valid singleton tree. -/
theorem valid_singleton_occurs (T Q : List α) (hQne : Q ≠ []) (hQocc : Occurs Q T) :
    Valid T Q (singleton Q (suffixRange T Q)) :=
  ⟨isAVL_singleton Q (suffixRange T Q), by
    rw [toEntries_singleton]; exact isRangePartition_singleton_occurs T Q hQne hQocc⟩

/-- Any single character forms a valid singleton tree using `charSuffixRange`. -/
theorem valid_singleton_char (T : List α) (c : α) :
    Valid T [c] (singleton [c] (charSuffixRange T c)) :=
  ⟨isAVL_singleton [c] (charSuffixRange T c), by
    rw [toEntries_singleton]; exact isRangePartition_singleton_char T c⟩

/-- The underlying pattern of a valid tree equals `P`. -/
theorem Valid.pattern_eq {T P : List α} {t : PartTree α} (h : Valid T P t) :
    t.pattern = P := by
  rw [pattern_eq_flatten]
  exact h.part.partition.flatten_eq

/-- The cached `totalLen` of a valid tree equals `|P|`. -/
theorem Valid.totalLen_eq {T P : List α} {t : PartTree α} (h : Valid T P t) :
    t.totalLen = P.length := by
  rw [h.avl.totalLen_eq, h.pattern_eq]

/-- The height of a valid tree is bounded by `2 * Nat.log 2 (|P| + 1) + 1`. -/
theorem Valid.height_le_log {T P : List α} {t : PartTree α} (h : Valid T P t) :
    t.height ≤ 2 * Nat.log 2 (P.length + 1) + 1 := by
  have hne : ∀ e ∈ t.toEntries, e.1 ≠ [] := fun e he =>
    h.part.partition.nonempty e.1 (List.mem_map_of_mem he)
  have h1 := h.avl.height_le_log_totalLen hne
  rwa [h.totalLen_eq] at h1

/-- `O(1)` root readout `queryCount` equals `occurrenceCount P T` on any valid tree
(`lem:partition_oc`, `main.tex:491`). -/
theorem Valid.queryCount_eq {T P : List α} {t : PartTree α} (h : Valid T P t) :
    t.queryCount T = occurrenceCount P T := by
  rw [h.avl.queryCount_eq_partitionCount h.part.ranges, toPieces_eq_map]
  exact (occurrenceCount_of_isOccurrencePartition h.part.partition).symm

/-- Worst-case probe cost of a single `O(log |T|)` suffix-range operation (`concatRangeQ`,
`extendSuffixRangeQ`, or `charSuffixRangeQ`). -/
def rangeOpCost (T : List α) : ℕ :=
  2 * (Nat.log 2 T.length + 1)

/-- Combined work cost of `treeSteps` AVL steps and `rangeOps` suffix-range operations. -/
def combinedCost (T : List α) (treeSteps rangeOps : ℕ) : ℕ :=
  treeSteps + rangeOps * rangeOpCost T

omit [LinearOrder α] in
/-- Expansion lemma for `combinedCost`. -/
theorem combinedCost_eq (T : List α) (treeSteps rangeOps : ℕ) :
    combinedCost T treeSteps rangeOps =
      treeSteps + rangeOps * (2 * (Nat.log 2 T.length + 1)) := by rfl

/-- Join two maximal `PartTree`s `L` and `R` into a maximal `PartTree` of their concatenation,
returning `(res, treeSteps, rangeOps)` with `rangeOps ≤ 1`. -/
def joinMaximally (T : List α) (L R : PartTree α) : PartTree α × ℕ × ℕ :=
  match popMax L with
  | none => (R, 1, 0)
  | some (Linit, (Q₁, sr₁), s₁) =>
    match popMin R with
    | none => (L, s₁ + 1, 0)
    | some (Rtail, (Q₂, sr₂), s₂) =>
      let sr := concatRangeFull T Q₁.length Q₂.length sr₁ sr₂
      if sr.1 < sr.2 then
        let res := joinWith (Q₁ ++ Q₂) sr Linit Rtail
        (res.1, s₁ + s₂ + res.2, 1)
      else
        let res := join L R
        (res.1, s₁ + s₂ + res.2, 1)

/-- Specification of `joinMaximally`: preserves `Valid`, increases height by at most `1`, uses
at most `4 * max L.height R.height + 4` tree steps, and performs at most `1` `concatRangeFull`
call. -/
theorem joinMaximally_spec {T A B : List α} {L R : PartTree α}
    (hL : Valid T A L) (hR : Valid T B R) :
    let res := joinMaximally T L R
    Valid T (A ++ B) res.1 ∧
      res.1.height ≤ max L.height R.height + 1 ∧
      res.2.1 ≤ 4 * max L.height R.height + 4 ∧
      res.2.2 ≤ 1 := by
  cases L with
  | nil =>
    have hAnil : A = [] := by
      have := hL.pattern_eq; rw [pattern_nil] at this; exact this.symm
    subst hAnil
    dsimp only [joinMaximally]
    rw [popMax_nil, List.nil_append]
    exact ⟨hR, by simp, by simp, Nat.zero_le 1⟩
  | node Ql srl hlh hln hlw ll lr =>
    obtain ⟨Linit, ⟨Q₁, sr₁⟩, s₁, hpopL, hLinit_avl, hLent, _, hLinit_hi, hs₁⟩ :=
      popMax_spec hL.avl (by intro h; cases h)
    cases R with
    | nil =>
      have hBnil : B = [] := by
        have := hR.pattern_eq; rw [pattern_nil] at this; exact this.symm
      subst hBnil
      dsimp only [joinMaximally]
      rw [hpopL, popMin_nil, List.append_nil]
      refine ⟨hL, by simp, ?_, Nat.zero_le 1⟩
      simp only [height_node, height_nil] at hs₁ ⊢
      omega
    | node Qr srr hrh hrn hrw rl rr =>
      obtain ⟨Rtail, ⟨Q₂, sr₂⟩, s₂, hpopR, hRtail_avl, hRent, _, hRtail_hi, hs₂⟩ :=
        popMin_spec hR.avl (by intro h; cases h)
      have hJP := joinPartitions_spec hL.part hR.part
      have hJP_unfold :
          (joinPartitions T (PartTree.node Ql srl hlh hln hlw ll lr).toEntries
            (PartTree.node Qr srr hrh hrn hrw rl rr).toEntries).1 =
            let sr := concatRangeFull T Q₁.length Q₂.length sr₁ sr₂
            if sr.1 < sr.2 then
              Linit.toEntries ++ (Q₁ ++ Q₂, sr) :: Rtail.toEntries
            else
              (PartTree.node Ql srl hlh hln hlw ll lr).toEntries ++
                (PartTree.node Qr srr hrh hrn hrw rl rr).toEntries := by
        have h1 := congrArg Prod.fst
          (joinPartitions_append_cons T Linit.toEntries Rtail.toEntries Q₁ Q₂ sr₁ sr₂)
        rw [← hLent, ← hRent] at h1
        rw [h1]
        dsimp only
        split_ifs <;> rfl
      dsimp only [joinMaximally]
      rw [hpopL, hpopR]
      dsimp only
      split_ifs with hlt
      · obtain ⟨havl, hent, _, hhi, hs₃⟩ :=
          joinWith_spec (Q := Q₁ ++ Q₂) (sr := concatRangeFull T Q₁.length Q₂.length sr₁ sr₂)
            hLinit_avl hRtail_avl
        have hpart_eq :
            (joinWith (Q₁ ++ Q₂) (concatRangeFull T Q₁.length Q₂.length sr₁ sr₂)
              Linit Rtail).1.toEntries =
            (joinPartitions T (PartTree.node Ql srl hlh hln hlw ll lr).toEntries
              (PartTree.node Qr srr hrh hrn hrw rl rr).toEntries).1 := by
          rw [hent, hJP_unfold]
          dsimp only
          rw [ite_eq_left hlt]
        refine ⟨⟨havl, hpart_eq ▸ hJP.1⟩, ?_, ?_, le_rfl⟩
        · simp only [height_node] at hLinit_hi hRtail_hi ⊢; omega
        · split_ifs at hs₃ <;> (simp only [height_node] at hLinit_hi hRtail_hi hs₁ hs₂ ⊢; omega)
      · obtain ⟨havl, hent, hhi, hs₃⟩ := join_spec hL.avl hR.avl
        have hpart_eq :
            (join (PartTree.node Ql srl hlh hln hlw ll lr)
              (PartTree.node Qr srr hrh hrn hrw rl rr)).1.toEntries =
            (joinPartitions T (PartTree.node Ql srl hlh hln hlw ll lr).toEntries
              (PartTree.node Qr srr hrh hrn hrw rl rr).toEntries).1 := by
          rw [hent, hJP_unfold]
          dsimp only
          rw [ite_eq_right hlt]
        refine ⟨⟨havl, hpart_eq ▸ hJP.1⟩, hhi, ?_, le_rfl⟩
        simp only [height_node] at hs₁ hs₂ hs₃ ⊢
        omega

/-- Split a maximal `PartTree` `t` at character position `pos ≤ |P|` into maximal `PartTree`s
for `P.take pos` and `P.drop pos`, returning `(L, R, treeSteps, rangeOps)` with `rangeOps ≤ 4`
(at most `2` `remove*Range` calls and `2` `concatRangeFull` calls). -/
def splitMaximally (T : List α) (t : PartTree α) (pos : ℕ) :
    PartTree α × PartTree α × ℕ × ℕ :=
  let raw := splitAtCharRaw T t pos
  if raw.didSplitPiece then
    match popMax raw.left, popMin raw.right with
    | some (L₀, (Q₁, sr₁), s₁), some (R₀, (Q₂, sr₂), s₂) =>
      let jL := joinMaximally T L₀ (singleton Q₁ sr₁)
      let jR := joinMaximally T (singleton Q₂ sr₂) R₀
      (jL.1, jR.1, raw.treeSteps + s₁ + jL.2.1 + s₂ + jR.2.1, 2 + jL.2.2 + jR.2.2)
    | _, _ => (raw.left, raw.right, raw.treeSteps, 2)
  else
    (raw.left, raw.right, raw.treeSteps, 0)

/-- Specification of `splitMaximally`: preserves `Valid` on both halves, increases each height
by at most `1`, uses at most `15 * t.height + 17` tree steps, and performs at most `4`
suffix-range operations. -/
theorem splitMaximally_spec {T P : List α} {t : PartTree α} {pos : ℕ}
    (h : Valid T P t) (hpos : pos ≤ P.length) :
    let res := splitMaximally T t pos
    Valid T (P.take pos) res.1 ∧
      Valid T (P.drop pos) res.2.1 ∧
      res.1.height ≤ t.height + 1 ∧
      res.2.1.height ≤ t.height + 1 ∧
      res.2.2.1 ≤ 15 * t.height + 17 ∧
      res.2.2.2 ≤ 4 := by
  have hpos' : pos ≤ t.totalLen := by rwa [h.totalLen_eq]
  obtain ⟨hraw, hLh, hRh, hsteps⟩ := splitAtCharRaw_spec T t pos h.avl hpos'
  obtain ⟨hl_avl, hr_avl, _, hLpat, hRpat, hsplit⟩ := hraw
  rw [h.pattern_eq] at hLpat hRpat
  dsimp only [splitMaximally]
  set raw := splitAtCharRaw T t pos
  cases hdid : raw.didSplitPiece
  · simp only [hdid, Bool.false_eq_true, ↓reduceIte] at hsplit ⊢
    have hpart_app : IsRangePartition T P (raw.left.toEntries ++ raw.right.toEntries) :=
      hsplit ▸ h.part
    obtain ⟨hLpart, hRpart⟩ := isRangePartition_append_split hpart_app
    rw [pattern_eq_flatten] at hLpat hRpat
    rw [hLpat] at hLpart
    rw [hRpat] at hRpart
    exact ⟨⟨hl_avl, hLpart⟩, ⟨hr_avl, hRpart⟩, by omega, by omega, by omega, Nat.zero_le 4⟩
  · simp only [hdid, ↓reduceIte] at hsplit ⊢
    obtain ⟨L₀e, R₀e, Q, sr, off, h0, hoff, ht_eq, hL_eq, hR_eq⟩ := hsplit
    have hLne : raw.left ≠ .nil := by
      intro hnil
      rw [hnil, toEntries_nil] at hL_eq
      exact List.append_ne_nil_of_right_ne_nil L₀e (List.cons_ne_nil _ _) hL_eq.symm
    have hRne : raw.right ≠ .nil := by
      intro hnil
      rw [hnil, toEntries_nil] at hR_eq
      exact List.cons_ne_nil _ _ hR_eq.symm
    obtain ⟨L₀, e₁, s₁, hpopL, hL₀_avl, hL₀_ent, _, hL₀_hi, hs₁⟩ := popMax_spec hl_avl hLne
    obtain ⟨R₀, e₂, s₂, hpopR, hR₀_avl, hR₀_ent, _, hR₀_hi, hs₂⟩ := popMin_spec hr_avl hRne
    have hL_pair : L₀.toEntries = L₀e ∧
        e₁ = (Q.take off, removeSuffixRange T sr Q.length (Q.length - off)) := by
      have heq := hL₀_ent.symm.trans hL_eq
      have hlen : L₀.toEntries.length = L₀e.length := by
        have h := congrArg List.length heq
        simp only [List.length_append, List.length_cons, List.length_nil] at h
        omega
      obtain ⟨h1, h2⟩ := List.append_inj heq hlen
      exact ⟨h1, (List.cons.inj h2).1⟩
    have hR_pair : e₂ = (Q.drop off, removePrefixRange T sr Q.length off) ∧
        R₀.toEntries = R₀e := by
      have heq := hR₀_ent.symm.trans hR_eq
      exact List.cons.inj heq
    have ht_part : IsRangePartition T P (L₀e ++ (Q, sr) :: R₀e) := ht_eq ▸ h.part
    have ⟨hL₀_part, hQR₀_part⟩ := isRangePartition_append_split ht_part
    have hR₀_part :=
      (isRangePartition_append_split (L := [(Q, sr)]) (R := R₀e) hQR₀_part).2
    have hQocc : Occurs Q T := by
      rcases hQR₀_part.partition.occurs_or_single Q List.mem_cons_self with hocc | ⟨hQ1, _⟩
      · exact hocc
      · omega
    have hsrQ : sr = suffixRange T Q := hQR₀_part.ranges (Q, sr) List.mem_cons_self
    have hQ₁_ne : Q.take off ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [List.length_take_of_le hoff.le, List.length_nil] at this; omega
    have hQ₂_ne : Q.drop off ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [List.length_drop, List.length_nil] at this; omega
    have hsr₁ : removeSuffixRange T sr Q.length (Q.length - off) = suffixRange T (Q.take off) := by
      rw [hsrQ]
      have hrem := removeSuffixRange_eq T Q hQocc (k := Q.length - off) (by omega)
      have hsub : Q.length - (Q.length - off) = off := by omega
      rwa [hsub] at hrem
    have hsr₂ : removePrefixRange T sr Q.length off = suffixRange T (Q.drop off) := by
      rw [hsrQ]; exact removePrefixRange_eq T Q hQocc hoff
    have hL₀_valid : Valid T (L₀e.map Prod.fst).flatten L₀ :=
      ⟨hL₀_avl, hL_pair.1.symm ▸ hL₀_part⟩
    have hR₀_valid : Valid T (R₀e.map Prod.fst).flatten R₀ :=
      ⟨hR₀_avl, hR_pair.2.symm ▸ hR₀_part⟩
    have hP₁_valid : Valid T (Q.take off) (singleton e₁.1 e₁.2) := by
      rw [hL_pair.2, hsr₁]
      exact valid_singleton_occurs T (Q.take off) hQ₁_ne (hQocc.of_prefix (List.take_prefix off Q))
    have hP₂_valid : Valid T (Q.drop off) (singleton e₂.1 e₂.2) := by
      rw [hR_pair.1, hsr₂]
      exact valid_singleton_occurs T (Q.drop off) hQ₂_ne
        (hQocc.of_suffix hQ₂_ne (List.drop_suffix off Q))
    have hJL := joinMaximally_spec hL₀_valid hP₁_valid
    have hJR := joinMaximally_spec hP₂_valid hR₀_valid
    have hLpat_eq : (L₀e.map Prod.fst).flatten ++ Q.take off = P.take pos := by
      rw [← hLpat, pattern_eq_flatten, hL_eq]
      simp
    have hRpat_eq : Q.drop off ++ (R₀e.map Prod.fst).flatten = P.drop pos := by
      rw [← hRpat, pattern_eq_flatten, hR_eq]
      simp
    rw [hLpat_eq] at hJL
    rw [hRpat_eq] at hJR
    rw [hpopL, hpopR]
    dsimp only
    have hht_pos : 1 ≤ t.height := by
      have htne : t ≠ .nil := by
        intro hnil
        rw [hnil, toEntries_nil] at ht_eq
        exact List.append_ne_nil_of_right_ne_nil L₀e (List.cons_ne_nil _ _) ht_eq.symm
      have hne0 : t.height ≠ 0 := mt h.avl.height_eq_zero_iff.mp htne
      omega
    have hsingL : (singleton e₁.1 e₁.2).height = 1 := height_singleton _ _
    have hsingR : (singleton e₂.1 e₂.2).height = 1 := height_singleton _ _
    exact ⟨hJL.1, hJR.1, by omega, by omega, by omega, by omega⟩

/-! ## Theorem 3: Character Insertion and Deletion (`th:edit_full`, `main.tex:508-515`) -/

/-- Insert character `c` at position `i ≤ |P|` in a maximal `PartTree` (`th:edit_full`).
Returns `(tree', treeSteps, rangeOps)`. -/
def insertChar (T : List α) (t : PartTree α) (i : ℕ) (c : α) : PartTree α × ℕ × ℕ :=
  let sp := splitMaximally T t i
  let srC := charSuffixRange T c
  let j1 := joinMaximally T sp.1 (singleton [c] srC)
  let j2 := joinMaximally T j1.1 sp.2.1
  (j2.1, sp.2.2.1 + j1.2.1 + j2.2.1, sp.2.2.2 + 1 + j1.2.2 + j2.2.2)

/-- Specification of `PartTree.insertChar` (`th:edit_full`, `main.tex:508-515`):
maintains `Valid`, uses at most `23 * t.height + 37` tree steps, and performs at most `7`
`O(log |T|)` suffix-range operations (at most `4` `concatRangeFull` calls). -/
theorem insertChar_spec {T P : List α} {t : PartTree α} {i : ℕ}
    (h : Valid T P t) (hi : i ≤ P.length) (c : α) :
    let res := insertChar T t i c
    Valid T (applyPatternOp P (.insertChar i c)) res.1 ∧
      res.2.1 ≤ 23 * t.height + 37 ∧
      res.2.2 ≤ 7 := by
  rw [applyPatternOp_insertChar]
  dsimp only [insertChar]
  obtain ⟨hL, hR, hLh, hRh, hs_sp, hr_sp⟩ := splitMaximally_spec h hi
  obtain ⟨hM, hMh, hs₁, hr₁⟩ := joinMaximally_spec hL (valid_singleton_char T c)
  obtain ⟨hRes, _, hs₂, hr₂⟩ := joinMaximally_spec hM hR
  have hsing : (singleton [c] (charSuffixRange T c)).height = 1 := height_singleton _ _
  exact ⟨hRes, by omega, by omega⟩

/-- Delete the character at position `i < |P|` in a maximal `PartTree` (`th:edit_full`).
Returns `(tree', treeSteps, rangeOps)`. -/
def deleteChar (T : List α) (t : PartTree α) (i : ℕ) : PartTree α × ℕ × ℕ :=
  let sp := splitMaximally T t i
  match popMin sp.2.1 with
  | none => (sp.1, sp.2.2.1 + 1, sp.2.2.2)
  | some (Rtail, (Q, sr), s_pop) =>
    if Q.length = 1 then
      let j := joinMaximally T sp.1 Rtail
      (j.1, sp.2.2.1 + s_pop + j.2.1, sp.2.2.2 + j.2.2)
    else
      let Q' := Q.drop 1
      let sr' := removePrefixRange T sr Q.length 1
      let j1 := joinMaximally T (singleton Q' sr') Rtail
      let j2 := joinMaximally T sp.1 j1.1
      (j2.1, sp.2.2.1 + s_pop + j1.2.1 + j2.2.1, sp.2.2.2 + 1 + j1.2.2 + j2.2.2)

/-- Specification of `PartTree.deleteChar` (`th:edit_full`, `main.tex:508-515`):
maintains `Valid`, uses at most `24 * t.height + 38` tree steps, and performs at most `7`
`O(log |T|)` suffix-range operations. -/
theorem deleteChar_spec {T P : List α} {t : PartTree α} {i : ℕ}
    (h : Valid T P t) (hi : i < P.length) :
    let res := deleteChar T t i
    Valid T (applyPatternOp P (.deleteChar i)) res.1 ∧
      res.2.1 ≤ 24 * t.height + 38 ∧
      res.2.2 ≤ 7 := by
  rw [applyPatternOp_deleteChar]
  dsimp only [deleteChar]
  obtain ⟨hL, hR₀, hLh, hR₀h, hs_sp, hr_sp⟩ := splitMaximally_spec h hi.le
  set sp := splitMaximally T t i
  have hR₀_ne : sp.2.1 ≠ .nil := by
    intro hnil
    have hpat := hR₀.pattern_eq
    rw [hnil, pattern_nil] at hpat
    have hlen := congrArg List.length hpat
    rw [List.length_drop, List.length_nil] at hlen
    omega
  obtain ⟨Rtail, ⟨Q, sr⟩, s_pop, hpop, hRtail_avl, hR₀_ent, _, hRtail_hi, hs_pop⟩ :=
    popMin_spec hR₀.avl hR₀_ne
  have hQR_part : IsRangePartition T (P.drop i) ((Q, sr) :: Rtail.toEntries) :=
    hR₀_ent ▸ hR₀.part
  have hRtail_part :=
    (isRangePartition_append_split (L := [(Q, sr)]) (R := Rtail.toEntries) hQR_part).2
  have hRtail_valid : Valid T (Rtail.toEntries.map Prod.fst).flatten Rtail :=
    ⟨hRtail_avl, hRtail_part⟩
  have hQne : Q ≠ [] := hQR_part.partition.nonempty Q List.mem_cons_self
  have hQpos : 1 ≤ Q.length := List.length_pos_of_ne_nil hQne
  have hdrop_eq : P.drop i = Q ++ (Rtail.toEntries.map Prod.fst).flatten := by
    simpa using hQR_part.partition.flatten_eq.symm
  rw [hpop]
  dsimp only
  split_ifs with hlen1
  · have hdrop1 : P.drop (i + 1) = (Rtail.toEntries.map Prod.fst).flatten := by
      have h1 := congrArg (List.drop 1) hdrop_eq
      rw [List.drop_drop, List.drop_append_of_le_length hlen1.ge] at h1
      have hQdrop : Q.drop 1 = [] := List.drop_eq_nil_of_le hlen1.le
      rw [hQdrop, List.nil_append] at h1
      simpa [Nat.add_comm] using h1
    rw [← hdrop1] at hRtail_valid
    obtain ⟨hRes, _, hs_j, hr_j⟩ := joinMaximally_spec hL hRtail_valid
    dsimp only
    exact ⟨hRes, by omega, by omega⟩
  · have hQlen2 : 2 ≤ Q.length := by omega
    have hQocc : Occurs Q T := by
      rcases hQR_part.partition.occurs_or_single Q List.mem_cons_self with hocc | ⟨hQ1, _⟩
      · exact hocc
      · omega
    have hsrQ : sr = suffixRange T Q := hQR_part.ranges (Q, sr) List.mem_cons_self
    have hQ'_ne : Q.drop 1 ≠ [] := by
      intro hnil; have := congrArg List.length hnil
      rw [List.length_drop, List.length_nil] at this; omega
    have hsr' : removePrefixRange T sr Q.length 1 = suffixRange T (Q.drop 1) := by
      rw [hsrQ]; exact removePrefixRange_eq T Q hQocc (by omega)
    have hP'_valid : Valid T (Q.drop 1)
        (singleton (Q.drop 1) (removePrefixRange T sr Q.length 1)) := by
      rw [hsr']
      exact valid_singleton_occurs T (Q.drop 1) hQ'_ne
        (hQocc.of_suffix hQ'_ne (List.drop_suffix 1 Q))
    obtain ⟨hR', hR'h, hs₁, hr₁⟩ := joinMaximally_spec hP'_valid hRtail_valid
    have hdrop1 : P.drop (i + 1) = Q.drop 1 ++ (Rtail.toEntries.map Prod.fst).flatten := by
      have h1 := congrArg (List.drop 1) hdrop_eq
      rw [List.drop_drop, List.drop_append_of_le_length hQpos] at h1
      simpa [Nat.add_comm] using h1
    rw [← hdrop1] at hR'
    obtain ⟨hRes, _, hs₂, hr₂⟩ := joinMaximally_spec hL hR'
    have hsing : (singleton (Q.drop 1) (removePrefixRange T sr Q.length 1)).height = 1 :=
      height_singleton _ _
    dsimp only
    exact ⟨hRes, by omega, by omega⟩

/-- **Theorem 3** (`th:edit_full`, `main.tex:508-515`):
under the paper's standing hypothesis `|P| ≤ |T|` (`main.tex:228`), both character insertion and
character deletion update the maximal occurrence partition tree in `O(log |T|)` total work
(`≤ 62 * Nat.log 2 (|T| + 1) + 76`). -/
theorem th_edit_full {T P : List α} {t : PartTree α}
    (h : Valid T P t) (hPT : P.length ≤ T.length) :
    (∀ i ≤ P.length, ∀ c : α,
      let res := insertChar T t i c
      Valid T (applyPatternOp P (.insertChar i c)) res.1 ∧
        res.1.queryCount T = occurrenceCount (applyPatternOp P (.insertChar i c)) T ∧
        combinedCost T res.2.1 res.2.2 ≤ 62 * Nat.log 2 (T.length + 1) + 76) ∧
    (∀ i < P.length,
      let res := deleteChar T t i
      Valid T (applyPatternOp P (.deleteChar i)) res.1 ∧
        res.1.queryCount T = occurrenceCount (applyPatternOp P (.deleteChar i)) T ∧
        combinedCost T res.2.1 res.2.2 ≤ 62 * Nat.log 2 (T.length + 1) + 76) := by
  have hh : t.height ≤ 2 * Nat.log 2 (T.length + 1) + 1 := by
    have h1 := h.height_le_log
    have h2 : Nat.log 2 (P.length + 1) ≤ Nat.log 2 (T.length + 1) :=
      Nat.log_mono_right (Nat.add_le_add_right hPT 1)
    omega
  have hlogT : Nat.log 2 T.length ≤ Nat.log 2 (T.length + 1) :=
    Nat.log_mono_right (Nat.le_succ T.length)
  constructor
  · intro i hi c
    obtain ⟨hv, hs, hr⟩ := insertChar_spec h hi c
    refine ⟨hv, hv.queryCount_eq, ?_⟩
    dsimp only [combinedCost, rangeOpCost]
    have hr_mul : (insertChar T t i c).2.2 * (2 * (Nat.log 2 T.length + 1)) ≤
        7 * (2 * (Nat.log 2 (T.length + 1) + 1)) :=
      Nat.mul_le_mul hr (by omega)
    omega
  · intro i hi
    obtain ⟨hv, hs, hr⟩ := deleteChar_spec h hi
    refine ⟨hv, hv.queryCount_eq, ?_⟩
    dsimp only [combinedCost, rangeOpCost]
    have hr_mul : (deleteChar T t i).2.2 * (2 * (Nat.log 2 T.length + 1)) ≤
        7 * (2 * (Nat.log 2 (T.length + 1) + 1)) :=
      Nat.mul_le_mul hr (by omega)
    omega

/-! ## Section 6: Substring Deletion, Transposition, and Persistent Copy -/

/-- Delete substring `P[i..j)` (`i ≤ j ≤ |P|`) in `O(log |P| + log |T|)` time
(`main.tex:546, tab:complexities_static`). -/
def deleteSub (T : List α) (t : PartTree α) (i j : ℕ) : PartTree α × ℕ × ℕ :=
  let s1 := splitMaximally T t i
  let s2 := splitMaximally T s1.2.1 (j - i)
  let j1 := joinMaximally T s1.1 s2.2.1
  (j1.1, s1.2.2.1 + s2.2.2.1 + j1.2.1, s1.2.2.2 + s2.2.2.2 + j1.2.2)

/-- Specification of `PartTree.deleteSub` (Section 6, `main.tex:546`):
maintains `Valid`, uses `≤ 34 * t.height + 61` tree steps and `≤ 9` suffix-range ops. -/
theorem deleteSub_spec {T P : List α} {t : PartTree α} {i j : ℕ}
    (h : Valid T P t) (hij : i ≤ j) (hj : j ≤ P.length) :
    let res := deleteSub T t i j
    Valid T (applyPatternOp P (.deleteSub i j)) res.1 ∧
      res.2.1 ≤ 34 * t.height + 61 ∧
      res.2.2 ≤ 9 := by
  rw [applyPatternOp_deleteSub]
  dsimp only [deleteSub]
  obtain ⟨hL, hMR, hLh, hMRh, hs₁, hr₁⟩ := splitMaximally_spec h (hij.trans hj)
  have hji : j - i ≤ (P.drop i).length := by rw [List.length_drop]; omega
  obtain ⟨_, hR, _, hRh, hs₂, hr₂⟩ := splitMaximally_spec hMR hji
  have hdrop : (P.drop i).drop (j - i) = P.drop j := by
    rw [List.drop_drop]; congr 1; omega
  rw [hdrop] at hR
  obtain ⟨hRes, _, hs₃, hr₃⟩ := joinMaximally_spec hL hR
  exact ⟨hRes, by omega, by omega⟩

/-- Transpose substring `P[i..j)` to position `k` in `P[0..i) ++ P[j..|P|)`
(`i ≤ j ≤ |P|`, `k ≤ |P| - (j - i)`) in `O(log |P| + log |T|)` time (`main.tex:546`). -/
def transposeSub (T : List α) (t : PartTree α) (i j k : ℕ) : PartTree α × ℕ × ℕ :=
  let s1 := splitMaximally T t i
  let s2 := splitMaximally T s1.2.1 (j - i)
  let j1 := joinMaximally T s1.1 s2.2.1
  let s3 := splitMaximally T j1.1 k
  let j2 := joinMaximally T s3.1 s2.1
  let j3 := joinMaximally T j2.1 s3.2.1
  (j3.1,
    s1.2.2.1 + s2.2.2.1 + j1.2.1 + s3.2.2.1 + j2.2.1 + j3.2.1,
    s1.2.2.2 + s2.2.2.2 + j1.2.2 + s3.2.2.2 + j2.2.2 + j3.2.2)

/-- Specification of `PartTree.transposeSub` (Section 6, `main.tex:546`):
maintains `Valid`, uses `≤ 57 * t.height + 167` tree steps and `≤ 15` suffix-range ops. -/
theorem transposeSub_spec {T P : List α} {t : PartTree α} {i j k : ℕ}
    (h : Valid T P t) (hij : i ≤ j) (hj : j ≤ P.length) (hk : k ≤ P.length - (j - i)) :
    let res := transposeSub T t i j k
    Valid T (applyPatternOp P (.transposeSub i j k)) res.1 ∧
      res.2.1 ≤ 57 * t.height + 167 ∧
      res.2.2 ≤ 15 := by
  rw [applyPatternOp_transposeSub]
  dsimp only [transposeSub]
  obtain ⟨hL, hMR, hLh, hMRh, hs₁, hr₁⟩ := splitMaximally_spec h (hij.trans hj)
  have hji : j - i ≤ (P.drop i).length := by rw [List.length_drop]; omega
  obtain ⟨hSub, hR, hSubh, hRh, hs₂, hr₂⟩ := splitMaximally_spec hMR hji
  have hdrop : (P.drop i).drop (j - i) = P.drop j := by
    rw [List.drop_drop]; congr 1; omega
  rw [hdrop] at hR
  obtain ⟨hRest, hResth, hs₃, hr₃⟩ := joinMaximally_spec hL hR
  have hk' : k ≤ (P.take i ++ P.drop j).length := by
    rw [List.length_append, List.length_take_of_le (hij.trans hj), List.length_drop]; omega
  obtain ⟨hA, hB, hAh, hBh, hs₄, hr₄⟩ := splitMaximally_spec hRest hk'
  obtain ⟨hM, hMh, hs₅, hr₅⟩ := joinMaximally_spec hA hSub
  obtain ⟨hRes, _, hs₆, hr₆⟩ := joinMaximally_spec hM hB
  exact ⟨hRes, by omega, by omega⟩

/-- Persistent substring copy (`main.tex:548`): copy `P[i..j)` and paste at index `k`
(`i ≤ j ≤ |P|`, `k ≤ |P|`) in `O(log |P| + log |T|)` time by splitting the immutable `PartTree`
twice and sharing subtrees. -/
def copySub (T : List α) (t : PartTree α) (i j k : ℕ) : PartTree α × ℕ × ℕ :=
  let s1 := splitMaximally T t i
  let s2 := splitMaximally T s1.2.1 (j - i)
  let s3 := splitMaximally T t k
  let j1 := joinMaximally T s3.1 s2.1
  let j2 := joinMaximally T j1.1 s3.2.1
  (j2.1,
    s1.2.2.1 + s2.2.2.1 + s3.2.2.1 + j1.2.1 + j2.2.1,
    s1.2.2.2 + s2.2.2.2 + s3.2.2.2 + j1.2.2 + j2.2.2)

/-- Specification of persistent `PartTree.copySub` (Section 6, `main.tex:548`):
maintains `Valid`, uses `≤ 53 * t.height + 98` tree steps and `≤ 14` suffix-range ops,
completely independent of the copied substring length `j - i`. -/
theorem copySub_spec {T P : List α} {t : PartTree α} {i j k : ℕ}
    (h : Valid T P t) (hij : i ≤ j) (hj : j ≤ P.length) (hk : k ≤ P.length) :
    let res := copySub T t i j k
    Valid T (applyPatternOp P (.copySub i j k)) res.1 ∧
      res.2.1 ≤ 53 * t.height + 98 ∧
      res.2.2 ≤ 14 := by
  rw [applyPatternOp_copySub]
  dsimp only [copySub]
  obtain ⟨_, hMR, _, hMRh, hs₁, hr₁⟩ := splitMaximally_spec h (hij.trans hj)
  have hji : j - i ≤ (P.drop i).length := by rw [List.length_drop]; omega
  obtain ⟨hSub, _, hSubh, _, hs₂, hr₂⟩ := splitMaximally_spec hMR hji
  obtain ⟨hA, hB, hAh, hBh, hs₃, hr₃⟩ := splitMaximally_spec h hk
  obtain ⟨hM, hMh, hs₄, hr₄⟩ := joinMaximally_spec hA hSub
  obtain ⟨hRes, _, hs₅, hr₅⟩ := joinMaximally_spec hM hB
  exact ⟨hRes, by omega, by omega⟩

/-! ## Section 5 + 6 Pattern Search and Complete Problem 1 Engine -/

/-- Build a valid balanced `PartTree` for pattern `P` via Section 5's greedy pattern search
(`main.tex:540`), returning `(tree, totalSteps)`. -/
def ofGreedySearch (T P : List α) : PartTree α × ℕ :=
  let g := greedySearchWithCost T P
  (ofEntries g.1, g.2 + g.1.length)

/-- Specification of `ofGreedySearch` (`main.tex:540`, `tab:complexities_static`):
for nonempty `T`, constructs a valid balanced `PartTree` for `P` in
`≤ 3 * |P| + (4 * Nat.log 2 |T| + 7) * |P|_T` steps (`O(|P| + |P|_T log |T|)`). -/
theorem ofGreedySearch_spec {T P : List α} (hT : T ≠ []) :
    let res := ofGreedySearch T P
    Valid T P res.1 ∧
      res.1.queryCount T = occurrenceCount P T ∧
      res.2 ≤ 3 * P.length + (4 * Nat.log 2 T.length + 7) * minPartitionSize T P := by
  dsimp only [ofGreedySearch]
  obtain ⟨hmap, hranges⟩ := greedySearchWithCost_spec T P hT
  have hbound := greedySearchWithCost_bound T P hT
  obtain ⟨havl, hent, _⟩ := ofEntries_spec (greedySearchWithCost T P).1
  have hgp := greedyPartition_isOccurrencePartition T P
  have hgp_len := greedyPartition_length_eq_minPartitionSize T P
  have hent_len : (greedySearchWithCost T P).1.length = minPartitionSize T P := by
    have := congrArg List.length hmap
    rw [List.length_map, hgp_len] at this
    exact this
  have hpart : IsRangePartition T P (ofEntries (greedySearchWithCost T P).1).toEntries := by
    rw [hent]
    exact ⟨hmap ▸ hgp, hranges⟩
  have hv : Valid T P (ofEntries (greedySearchWithCost T P).1) := ⟨havl, hpart⟩
  refine ⟨hv, hv.queryCount_eq, ?_⟩
  rw [hent_len]
  have hmul : (4 * Nat.log 2 T.length + 7) * minPartitionSize T P =
      (4 * Nat.log 2 T.length + 6) * minPartitionSize T P + minPartitionSize T P := by
    rw [show 4 * Nat.log 2 T.length + 7 = (4 * Nat.log 2 T.length + 6) + 1 by omega,
      Nat.add_mul, Nat.one_mul]
  omega

/-- The number of pieces in `(ofGreedySearch T P).1` equals `minPartitionSize T P` for `T ≠ []`. -/
theorem ofGreedySearch_numPieces {T P : List α} (hT : T ≠ []) :
    (ofGreedySearch T P).1.numPieces = minPartitionSize T P := by
  dsimp only [ofGreedySearch]
  obtain ⟨havl, hent, _⟩ := ofEntries_spec (greedySearchWithCost T P).1
  obtain ⟨hmap, _⟩ := greedySearchWithCost_spec T P hT
  have hgp := greedyPartition_length_eq_minPartitionSize T P
  have hlen := congrArg List.length hmap
  rw [List.length_map, hgp] at hlen
  rw [havl.numPieces_eq, hent, hlen]

/-- Build a valid balanced `PartTree` for pattern `P` via Section 5's `O(|P| log |Σ|)`
child-table greedy search (`main.tex:542`, `tab:complexities_static`), returning
`(tree, totalSteps)`. Handles both occurring and non-occurring patterns `P`. -/
def ofChildTableSearch [Fintype α] (T P : List α) : PartTree α × ℕ :=
  let g := greedyChildSearch T P
  (ofEntries g.1, g.2 + g.1.length)

/-- Specification of `ofChildTableSearch` (`main.tex:542`, `tab:complexities_static`):
constructs a valid balanced `PartTree` of minimum size `|P|_T` for any pattern `P` (occurring or
non-occurring) in at most `(2 * Nat.log 2 |Σ| + 3) * |P|` steps (`O(|P| log |Σ|)`). -/
theorem ofChildTableSearch_spec [Fintype α] (T P : List α) :
    let res := ofChildTableSearch T P
    Valid T P res.1 ∧
      res.1.queryCount T = occurrenceCount P T ∧
      res.1.numPieces = minPartitionSize T P ∧
      res.2 ≤ (2 * Nat.log 2 (Fintype.card α) + 3) * P.length := by
  dsimp only [ofChildTableSearch]
  obtain ⟨hmap, hranges⟩ := greedyChildSearch_spec T P
  have hbound := greedyChildSearch_bound T P
  obtain ⟨havl, hent, _⟩ := ofEntries_spec (greedyChildSearch T P).1
  have hgp := greedyPartition_isOccurrencePartition T P
  have hgp_len := greedyPartition_length_eq_minPartitionSize T P
  have hent_len : (greedyChildSearch T P).1.length = minPartitionSize T P := by
    have := congrArg List.length hmap
    rw [List.length_map, hgp_len] at this
    exact this
  have hpart : IsRangePartition T P (ofEntries (greedyChildSearch T P).1).toEntries := by
    rw [hent]
    exact ⟨hmap ▸ hgp, hranges⟩
  have hv : Valid T P (ofEntries (greedyChildSearch T P).1) := ⟨havl, hpart⟩
  refine ⟨hv, hv.queryCount_eq, ?_, ?_⟩
  · rw [havl.numPieces_eq, hent, hent_len]
  · have hle : minPartitionSize T P ≤ P.length := minPartitionSize_le_length T P
    have hmul : (2 * Nat.log 2 (Fintype.card α) + 3) * P.length =
        2 * P.length * (Nat.log 2 (Fintype.card α) + 1) + P.length := by
      rw [show 2 * Nat.log 2 (Fintype.card α) + 3 =
          2 * (Nat.log 2 (Fintype.card α) + 1) + 1 by omega,
        Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm (Nat.log 2 (Fintype.card α) + 1),
        ← Nat.mul_assoc]
    omega

/-- Unified step function solving **Problem 1** (`prob:dyn_pattern_static_text`,
`main.tex:205-227, 544-570`): applies `op` to the current partition tree `t`, returning
`(newTree, occurrenceCount, totalWork)`. -/
def stepStatic (T : List α) (t : PartTree α) (op : PatternOp α) : PartTree α × ℕ × ℕ :=
  match op with
  | .search P' =>
    let r := ofGreedySearch T P'
    (r.1, r.1.queryCount T, r.2)
  | .insertChar i c =>
    let r := insertChar T t i c
    (r.1, r.1.queryCount T, combinedCost T r.2.1 r.2.2)
  | .deleteChar i =>
    let r := deleteChar T t i
    (r.1, r.1.queryCount T, combinedCost T r.2.1 r.2.2)
  | .deleteSub i j =>
    let r := deleteSub T t i j
    (r.1, r.1.queryCount T, combinedCost T r.2.1 r.2.2)
  | .transposeSub i j k =>
    let r := transposeSub T t i j k
    (r.1, r.1.queryCount T, combinedCost T r.2.1 r.2.2)
  | .copySub i j k =>
    let r := copySub T t i j k
    (r.1, r.1.queryCount T, combinedCost T r.2.1 r.2.2)

/-- **Complete Problem 1 Correctness & Table 1 Complexity Bounds** (`prob:dyn_pattern_static_text`,
`tab:complexities_static`, `main.tex:205-228, 552-570`):
for any nonempty static text `T`, valid tree `t` for `P` with `|P| ≤ |T|`, and admissible
operation `op`, `stepStatic T t op` preserves `Valid`, returns the exact `occurrenceCount` of the
updated pattern, and achieves:
* `O(|P'| + |P'|_T log |T|)` for `search P'`;
* `O(log |T|)` (`≤ 144 * Nat.log 2 (|T| + 1) + 254`) for all symbol and substring editions
  (`insertChar`, `deleteChar`, `deleteSub`, `transposeSub`, `copySub`). -/
theorem stepStatic_spec {T P : List α} {t : PartTree α} {op : PatternOp α}
    (hT : T ≠ []) (h : Valid T P t) (hPT : P.length ≤ T.length) (hop : op.Valid P) :
    let res := stepStatic T t op
    Valid T (applyPatternOp P op) res.1 ∧
      res.2.1 = occurrenceCount (applyPatternOp P op) T ∧
      match op with
      | .search P' =>
        res.2.2 ≤ 3 * P'.length + (4 * Nat.log 2 T.length + 7) * minPartitionSize T P'
      | _ =>
        res.2.2 ≤ 144 * Nat.log 2 (T.length + 1) + 254 := by
  have hh : t.height ≤ 2 * Nat.log 2 (T.length + 1) + 1 := by
    have h1 := h.height_le_log
    have h2 : Nat.log 2 (P.length + 1) ≤ Nat.log 2 (T.length + 1) :=
      Nat.log_mono_right (Nat.add_le_add_right hPT 1)
    omega
  have hlogT : Nat.log 2 T.length ≤ Nat.log 2 (T.length + 1) :=
    Nat.log_mono_right (Nat.le_succ T.length)
  cases op with
  | search P' =>
    rw [applyPatternOp_search]
    exact ofGreedySearch_spec hT
  | insertChar i c =>
    rw [PatternOp.valid_insertChar] at hop
    obtain ⟨hv, hq, hc⟩ := (th_edit_full h hPT).1 i hop c
    dsimp only [stepStatic]
    exact ⟨hv, hq, by omega⟩
  | deleteChar i =>
    rw [PatternOp.valid_deleteChar] at hop
    obtain ⟨hv, hq, hc⟩ := (th_edit_full h hPT).2 i hop
    dsimp only [stepStatic]
    exact ⟨hv, hq, by omega⟩
  | deleteSub i j =>
    rw [PatternOp.valid_deleteSub] at hop
    obtain ⟨hv, hs, hr⟩ := deleteSub_spec h hop.1 hop.2
    refine ⟨hv, hv.queryCount_eq, ?_⟩
    dsimp only [stepStatic, combinedCost, rangeOpCost]
    have hrm : (deleteSub T t i j).2.2 * (2 * (Nat.log 2 T.length + 1)) ≤
        9 * (2 * (Nat.log 2 (T.length + 1) + 1)) := Nat.mul_le_mul hr (by omega)
    omega
  | transposeSub i j k =>
    rw [PatternOp.valid_transposeSub] at hop
    obtain ⟨hv, hs, hr⟩ := transposeSub_spec h hop.1 hop.2.1 hop.2.2
    refine ⟨hv, hv.queryCount_eq, ?_⟩
    dsimp only [stepStatic, combinedCost, rangeOpCost]
    have hrm : (transposeSub T t i j k).2.2 * (2 * (Nat.log 2 T.length + 1)) ≤
        15 * (2 * (Nat.log 2 (T.length + 1) + 1)) := Nat.mul_le_mul hr (by omega)
    omega
  | copySub i j k =>
    rw [PatternOp.valid_copySub] at hop
    obtain ⟨hv, hs, hr⟩ := copySub_spec h hop.1 hop.2.1 hop.2.2
    refine ⟨hv, hv.queryCount_eq, ?_⟩
    dsimp only [stepStatic, combinedCost, rangeOpCost]
    have hrm : (copySub T t i j k).2.2 * (2 * (Nat.log 2 T.length + 1)) ≤
        14 * (2 * (Nat.log 2 (T.length + 1) + 1)) := Nat.mul_le_mul hr (by omega)
    omega

end MaximalTreeOps

/-! ## Joint Non-Vacuity Witness for Static Text Dynamic Pattern Matching -/

section Witness

/-- Joint non-vacuity witness for `stepStatic_spec` and `th_edit_full`:
on `T = "cababaa"` (`[2, 0, 1, 0, 1, 0, 0]`), starting from `P₀ = "aba"` (`[0, 1, 0]`, occurring
twice at indices `1` and `3`), deleting the final `'a'` produces `"ab"` (occurring twice), and
copying `"ab"` at index `2` produces `"abab"` (occurring once at index `1`), all under `Valid`
and `|P| ≤ |T|`. -/
theorem staticText_nonvacuity_witness :
    let T : List ℕ := [2, 0, 1, 0, 1, 0, 0]
    let t₀ := (ofGreedySearch T [0, 1, 0]).1
    let r₁ := stepStatic T t₀ (.deleteChar 2)
    let r₂ := stepStatic T r₁.1 (.copySub 0 2 2)
    T ≠ [] ∧
      Valid T [0, 1, 0] t₀ ∧
      Valid T [0, 1] r₁.1 ∧
      r₁.2.1 = 2 ∧
      Valid T [0, 1, 0, 1] r₂.1 ∧
      r₂.2.1 = 1 := by
  dsimp only
  set T : List ℕ := [2, 0, 1, 0, 1, 0, 0]
  have hT : T ≠ [] := by decide
  obtain ⟨hv₀, _, _⟩ := ofGreedySearch_spec (T := T) (P := [0, 1, 0]) hT
  have hstep1 := stepStatic_spec (op := .deleteChar 2) hT hv₀ (by decide)
    (by rw [PatternOp.valid_deleteChar]; decide)
  have hP1 : applyPatternOp [0, 1, 0] (.deleteChar 2) = [0, 1] := by
    rw [applyPatternOp_deleteChar]; rfl
  rw [hP1] at hstep1
  have hstep2 := stepStatic_spec (op := .copySub 0 2 2) hT hstep1.1 (by decide)
    (by rw [PatternOp.valid_copySub]; decide)
  have hP2 : applyPatternOp [0, 1] (.copySub 0 2 2) = [0, 1, 0, 1] := by
    rw [applyPatternOp_copySub]; rfl
  rw [hP2] at hstep2
  have hsa : suffixArray T = [6, 5, 3, 1, 4, 2, 0] :=
    suffixArray_unique (isSuffixArray_sa T) (by decide)
  have hsr1 : suffixRange T [0, 1] = (2, 4) := by
    apply suffixRange_eq_of_spec (by decide) (by decide)
    intro k hk
    simp only [hsa, T]
    have : k < 7 := hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp
  have hsr2 : suffixRange T [0, 1, 0, 1] = (3, 4) := by
    apply suffixRange_eq_of_spec (by decide) (by decide)
    intro k hk
    simp only [hsa, T]
    have : k < 7 := hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp
  have hocc1 : occurrenceCount [0, 1] T = 2 := by
    rw [← suffixRange_len_eq_occurrenceCount, hsr1]; rfl
  have hocc2 : occurrenceCount [0, 1, 0, 1] T = 1 := by
    rw [← suffixRange_len_eq_occurrenceCount, hsr2]; rfl
  exact ⟨hT, hv₀, hstep1.1, hstep1.2.1.trans hocc1, hstep2.1, hstep2.2.1.trans hocc2⟩

end Witness

end PartTree

end Papers.arxiv_2506_11318

end
