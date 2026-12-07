module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Tuan Hiep, Khai-Hoan Nguyen-Dang,
   "Supersymmetric Schur polynomials have saturated Newton polytopes", arXiv:2507.22528v2,
   https://arxiv.org/abs/2507.22528. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22528.MixedRSInsertion

import TauCeti.Combinatorics.Young.Corner
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.StandardTableau.Corner
import TauCeti.Combinatorics.Young.StandardTableau.Rows

/-!
# Berele–Regev Mixed Robinson–Schensted Bijection and Recording Dynamics

This module completes the formalization of Berele–Regev's `(k, ℓ)`-mixed Robinson–Schensted
correspondence (`[BR87, §2.5–2.7]`) on top of `MixedRSInsertion`:

* **Reverse extraction (`revRowGrid`, `revColGrid`, `mixedRevStep`)**: inverts `rowInsertGrid`
  and `colInsertGrid` starting from the `maxCell` corner of the recording tableau `Q`, switching
  between reverse column extraction (`u`-bump reversal) and reverse row extraction (`t`-bump
  reversal) at `T r' c' < k`.
* **Two-sided single-step inverse (`mixedRevStep_mixedStep`, `mixedStep_mixedRevStep`) and full
  bijection (`mixedRSEquiv`, `mixedRSEquiv_apply`)**: constructs the exact inverse `mixedRSBwd`
  by induction on shape cardinality and proves `List (Fin k ⊕ Fin ℓ) ≃ MixedRSState k ℓ`.
* **Step-by-step recording characterization**: `rowWord_mixedRSRecording_take`,
  `rowWord_mixedRSRecording_prefix_append`, `card_shape_mixedRSInsertion_append_pos`,
  `erase_maxCell_mixedRSRecording_append_singleton`, `cells_mixedRSInsertion_append_singleton`,
  `mem_mixedRSInsertion_take_iff`, and `mixedRSRecording_apply_val_eq_iff` prove that `Q(w)`
  precisely records the order in which cells are added to the insertion shape along `w`.

## Main declarations

* `revRowGrid`, `revColGrid`, `RevRowInv`, `RevColInv`, `mixedRevStep`
* `mixedRevStep_mixedStep`, `mixedStep_mixedRevStep`, `mixedRSEquiv`, `mixedRSEquiv_apply`
* `rowWord_mixedRSRecording_take`, `rowWord_mixedRSRecording_prefix_append`,
  `card_shape_mixedRSInsertion_append_pos`, `erase_maxCell_mixedRSRecording_append_singleton`,
  `cells_mixedRSInsertion_append_singleton`, `mem_mixedRSInsertion_take_iff`,
  `mixedRSRecording_apply_val_eq_iff`

## Source correspondence

Formalization of `SuperSchur.tex` (`arXiv:2507.22528v2`), using
standard Lean axioms:

* Theorem `\label{thm:BR-RS}` (L240–246) and `[BR87, §2.5–2.7]` (L263): `mixedRevStep`,
  `mixedRSEquiv`, `mixedRSEquiv_apply`, `erase_maxCell_mixedRSRecording_append_singleton`,
  `cells_mixedRSInsertion_append_singleton`, `mem_mixedRSInsertion_take_iff`,
  `mixedRSRecording_apply_val_eq_iff`.
-/

public section

namespace Papers.arxiv_2507_22528

open TauCeti

/-! ### Reverse Berele–Regev row and column extraction on tableau grids -/

/-- Reverse row extraction of a `t`-letter `v` upward out of row `r` of a `(k, ℓ)`-tableau grid
`T` of shape `lam`. Scans row `r - 1` right-to-left (`lastLt`) for the last entry `< v`. -/
noncomputable def revRowGrid (k v : ℕ) : ℕ → YoungDiagram → (ℕ → ℕ → ℕ) → ℕ × (ℕ → ℕ → ℕ)
  | 0, _, T => (v, T)
  | r' + 1, lam, T =>
    match lastLt (fun j ↦ T r' j) (lam.rowLen r') v with
    | none => (v, T)
    | some c' => revRowGrid k (T r' c') r' lam (updateCell T r' c' v)

private lemma revRowGrid_succ (k v r' : ℕ) (lam : YoungDiagram) (T : ℕ → ℕ → ℕ) :
    revRowGrid k v (r' + 1) lam T =
      match lastLt (fun j ↦ T r' j) (lam.rowLen r') v with
      | none => (v, T)
      | some c' => revRowGrid k (T r' c') r' lam (updateCell T r' c' v) := rfl

/-- Reverse column extraction of a `u`-letter `u` leftward out of column `c` of a
`(k, ℓ)`-tableau grid `T` of shape `lam`. Scans column `c - 1` bottom-to-top (`lastLt`) for the
last entry `b < u`; if `k ≤ b`, continues reverse column extraction, and if `b < k`, switches to
reverse row extraction `revRowGrid`. -/
noncomputable def revColGrid (k u : ℕ) : ℕ → YoungDiagram → (ℕ → ℕ → ℕ) → ℕ × (ℕ → ℕ → ℕ)
  | 0, _, T => (u, T)
  | c' + 1, lam, T =>
    match lastLt (fun i ↦ T i c') (lam.colLen c') u with
    | none => (u, T)
    | some r' =>
      let b := T r' c'
      let T' := updateCell T r' c' u
      if b < k then revRowGrid k b r' lam T' else revColGrid k b c' lam T'

/-- Invariant for reverse row extraction `revRowGrid k v r lam T`. -/
def RevRowInv (k ℓ v r c_prev : ℕ) {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) : Prop :=
  v < k ∧
    (r = 0 ∨ ∃ r', r = r' + 1 ∧ (r', c_prev) ∈ lam ∧ T r' c_prev < v ∧
      ∀ j, c_prev ≤ j → (r, j) ∈ lam → v < T r j)

/-- Invariant for reverse column extraction `revColGrid k u c lam T`. -/
def RevColInv (k ℓ u c r_prev : ℕ) {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam) : Prop :=
  k ≤ u ∧ u < k + ℓ ∧
    (c = 0 ∨ ∃ c', c = c' + 1 ∧ (r_prev, c') ∈ lam ∧ T r_prev c' < u ∧
      ∀ i, r_prev ≤ i → (i, c) ∈ lam → u < T i c)

private lemma revGrid_superTableau {k ℓ r c v : ℕ} {lam : YoungDiagram}
    (T : SuperYoungTableau k ℓ lam) (hmem : (r, c) ∈ lam) (hv_lt : v < k + ℓ)
    (hleft : ∀ j < c, T r j ≤ v)
    (hright : ∀ j, c < j → (r, j) ∈ lam → v ≤ T r j)
    (hup : ∀ i < r, T i c ≤ v)
    (hdown : ∀ i, r < i → (i, c) ∈ lam → v ≤ T i c)
    (hodd_l : ∀ j < c, k ≤ v → T r j < v)
    (hodd_r : ∀ j, c < j → (r, j) ∈ lam → k ≤ T r j → v < T r j)
    (heven_u : ∀ i < r, v < k → T i c < v)
    (heven_d : ∀ i, r < i → (i, c) ∈ lam → T i c < k → v < T i c) :
    ∃ T' : SuperYoungTableau k ℓ lam, ⇑T' = updateCell T r c v := by
  let T' : SuperYoungTableau k ℓ lam :=
    { entry := updateCell T r c v
      entry_lt' := fun {i j} hm ↦ by
        simp only [updateCell_apply]
        split_ifs
        · exact hv_lt
        · exact T.entry_lt hm
      row_weak' := fun {i j₁ j₂} hj h2 ↦ by
        simp only [updateCell_apply]
        by_cases h1e : i = r ∧ j₁ = c <;> by_cases h2e : i = r ∧ j₂ = c
        · omega
        · rw [ite_eq_left h1e, ite_eq_right h2e]
          rcases h1e with ⟨rfl, rfl⟩
          exact hright j₂ hj h2
        · rw [ite_eq_right h1e, ite_eq_left h2e]
          rcases h2e with ⟨rfl, rfl⟩
          exact hleft j₁ hj
        · rw [ite_eq_right h1e, ite_eq_right h2e]
          exact T.row_weak hj h2
      col_weak' := fun {i₁ i₂ j} hi h2 ↦ by
        simp only [updateCell_apply]
        by_cases h1e : i₁ = r ∧ j = c <;> by_cases h2e : i₂ = r ∧ j = c
        · omega
        · rw [ite_eq_left h1e, ite_eq_right h2e]
          rcases h1e with ⟨rfl, rfl⟩
          exact hdown i₂ hi h2
        · rw [ite_eq_right h1e, ite_eq_left h2e]
          rcases h2e with ⟨rfl, rfl⟩
          exact hup i₁ hi
        · rw [ite_eq_right h1e, ite_eq_right h2e]
          exact T.col_weak hi h2
      row_strict_odd' := fun {i j₁ j₂} hj h2 hodd ↦ by
        simp only [updateCell_apply] at hodd ⊢
        by_cases h1e : i = r ∧ j₁ = c <;> by_cases h2e : i = r ∧ j₂ = c
        · omega
        · rw [ite_eq_left h1e, ite_eq_right h2e]
          rw [ite_eq_left h1e] at hodd
          rcases h1e with ⟨rfl, rfl⟩
          exact hodd_r j₂ hj h2 (le_trans hodd (hright j₂ hj h2))
        · rw [ite_eq_right h1e, ite_eq_left h2e]
          rw [ite_eq_right h1e] at hodd
          rcases h2e with ⟨rfl, rfl⟩
          exact hodd_l j₁ hj (le_trans hodd (hleft j₁ hj))
        · rw [ite_eq_right h1e] at hodd ⊢
          rw [ite_eq_right h2e]
          exact T.row_strict_odd hj h2 hodd
      col_strict_even' := fun {i₁ i₂ j} hi h2 heven ↦ by
        simp only [updateCell_apply] at heven ⊢
        by_cases h1e : i₁ = r ∧ j = c <;> by_cases h2e : i₂ = r ∧ j = c
        · omega
        · rw [ite_eq_right h2e] at heven ⊢
          rw [ite_eq_left h1e]
          rcases h1e with ⟨rfl, rfl⟩
          exact heven_d i₂ hi h2 heven
        · rw [ite_eq_right h1e, ite_eq_left h2e]
          rw [ite_eq_left h2e] at heven
          rcases h2e with ⟨rfl, rfl⟩
          exact heven_u i₁ hi heven
        · rw [ite_eq_right h2e] at heven ⊢
          rw [ite_eq_right h1e]
          exact T.col_strict_even hi h2 heven
      zeros' := fun {i j} hnot ↦ by
        simp only [updateCell_apply]
        split_ifs with heq
        · exact absurd (heq.1 ▸ heq.2 ▸ hmem) hnot
        · exact T.zeros hnot }
  exact ⟨T', rfl⟩

private lemma revRowStep_superTableau {k ℓ v r' c_prev c' : ℕ} {lam : YoungDiagram}
    (T : SuperYoungTableau k ℓ lam) (hinv : RevRowInv k ℓ v (r' + 1) c_prev T)
    (hlast : lastLt (fun j ↦ T r' j) (lam.rowLen r') v = some c') :
    ∃ T' : SuperYoungTableau k ℓ lam,
      ⇑T' = updateCell T r' c' v ∧
      RevRowInv k ℓ (T r' c') r' c' T' := by
  obtain ⟨hvk, hbridge⟩ := hinv
  rcases hbridge with h0 | ⟨r'', hr_eq, hmem_prev, hprev_lt, hgt_row⟩
  · exact absurd h0 (Nat.succ_ne_zero r')
  · obtain rfl := Nat.succ_inj.mp hr_eq
    obtain ⟨hc', hlt_v, hge_right⟩ := (lastLt_eq_some_iff _ _ _ _).mp hlast
    have hmem : (r', c') ∈ lam := lam.mem_iff_lt_rowLen.mpr hc'
    have hcp_le : c_prev ≤ c' := by
      by_contra hnot
      have hlt_cp : c' < c_prev := lt_of_not_ge hnot
      exact absurd (hge_right c_prev hlt_cp (lam.mem_iff_lt_rowLen.mp hmem_prev))
        (not_le_of_gt hprev_lt)
    have hdown : ∀ i, r' < i → (i, c') ∈ lam → v < T i c' := by
      intro i hi hmem_i
      have hmem1 : (r' + 1, c') ∈ lam := lam.up_left_mem hi le_rfl hmem_i
      exact lt_of_lt_of_le (hgt_row c' hcp_le hmem1) (T.col_weak_of_le hi hmem_i)
    have hT' := revGrid_superTableau T hmem (lt_of_lt_of_le hvk (Nat.le_add_right k ℓ))
      (fun j hj ↦ le_trans (T.row_weak hj hmem) hlt_v.le)
      (fun j hj _ ↦ hge_right j hj (lam.mem_iff_lt_rowLen.mp hmem |> fun _ ↦
        lam.mem_iff_lt_rowLen.mp ‹_›))
      (fun i hi ↦ le_trans (T.col_weak hi hmem) hlt_v.le)
      (fun i hi hm ↦ (hdown i hi hm).le)
      (fun _ _ hkv ↦ absurd hkv (not_le_of_gt hvk))
      (fun j hj hm _ ↦ lt_of_lt_of_le hvk (by
        have := hge_right j hj (lam.mem_iff_lt_rowLen.mp hm)
        omega))
      (fun i hi _ ↦ lt_trans (T.col_strict_even hi hmem (lt_trans hlt_v hvk)) hlt_v)
      (fun i hi hm _ ↦ hdown i hi hm)
    obtain ⟨T', hT'⟩ := hT'
    refine ⟨T', hT', lt_trans hlt_v hvk, ?_⟩
    rcases Nat.eq_zero_or_pos r' with rfl | hrpos
    · exact Or.inl rfl
    · right
      obtain ⟨r'', hr''⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrpos)
      have hr1 : r' = r'' + 1 := hr''
      refine ⟨r'', hr1, lam.up_left_mem (by omega) le_rfl hmem, ?_, fun j hj hmem_j ↦ ?_⟩
      · rw [hT', updateCell_apply, ite_eq_right (fun h ↦ by omega)]
        exact T.col_strict_even (by omega) hmem (lt_trans hlt_v hvk)
      · rw [hT', updateCell_apply]
        rcases eq_or_lt_of_le hj with rfl | hlt_j
        · rw [ite_eq_left ⟨rfl, rfl⟩]
          exact hlt_v
        · rw [ite_eq_right (fun h ↦ by omega)]
          exact lt_of_lt_of_le hlt_v (hge_right j hlt_j (lam.mem_iff_lt_rowLen.mp hmem_j))

private lemma revColStep_superTableau {k ℓ u c' r_prev r' : ℕ} {lam : YoungDiagram}
    (T : SuperYoungTableau k ℓ lam) (hinv : RevColInv k ℓ u (c' + 1) r_prev T)
    (hlast : lastLt (fun i ↦ T i c') (lam.colLen c') u = some r') :
    ∃ T' : SuperYoungTableau k ℓ lam,
      ⇑T' = updateCell T r' c' u ∧
      (T r' c' < k → RevRowInv k ℓ (T r' c') r' c' T') ∧
      (k ≤ T r' c' → RevColInv k ℓ (T r' c') c' r' T') := by
  obtain ⟨hku, hull, hbridge⟩ := hinv
  rcases hbridge with h0 | ⟨c'', hc_eq, hmem_prev, hprev_lt, hgt_col⟩
  · exact absurd h0 (Nat.succ_ne_zero c')
  · obtain rfl := Nat.succ_inj.mp hc_eq
    obtain ⟨hr', hlt_u, hge_down⟩ := (lastLt_eq_some_iff _ _ _ _).mp hlast
    have hmem : (r', c') ∈ lam := lam.mem_iff_lt_colLen.mpr hr'
    have hrp_le : r_prev ≤ r' := by
      by_contra hnot
      have hlt_rp : r' < r_prev := lt_of_not_ge hnot
      exact absurd (hge_down r_prev hlt_rp (lam.mem_iff_lt_colLen.mp hmem_prev))
        (not_le_of_gt hprev_lt)
    have hright : ∀ j, c' < j → (r', j) ∈ lam → u < T r' j := by
      intro j hj hmem_j
      have hmem1 : (r', c' + 1) ∈ lam := lam.up_left_mem le_rfl hj hmem_j
      exact lt_of_lt_of_le (hgt_col r' hrp_le hmem1) (T.row_weak_of_le hj hmem_j)
    have hT' := revGrid_superTableau T hmem hull
      (fun j hj ↦ le_trans (T.row_weak hj hmem) hlt_u.le)
      (fun j hj hm ↦ (hright j hj hm).le)
      (fun i hi ↦ le_trans (T.col_weak hi hmem) hlt_u.le)
      (fun i hi hm ↦ hge_down i hi (lam.mem_iff_lt_colLen.mp hm))
      (fun j hj _ ↦ lt_of_le_of_lt (T.row_weak hj hmem) hlt_u)
      (fun j hj hm _ ↦ hright j hj hm)
      (fun _ _ huk ↦ absurd huk (not_lt_of_ge hku))
      (fun i hi hm hik ↦ by
        have h1 := hge_down i hi (lam.mem_iff_lt_colLen.mp hm)
        omega)
    obtain ⟨T', hT'⟩ := hT'
    refine ⟨T', hT', fun hbk ↦ ⟨hbk, ?_⟩, fun hkb ↦ ⟨hkb, lt_trans hlt_u hull, ?_⟩⟩
    · rcases Nat.eq_zero_or_pos r' with rfl | hrpos
      · exact Or.inl rfl
      · right
        obtain ⟨r'', hr''⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrpos)
        have hr1 : r' = r'' + 1 := hr''
        refine ⟨r'', hr1, lam.up_left_mem (by omega) le_rfl hmem, ?_, fun j hj hmem_j ↦ ?_⟩
        · rw [hT', updateCell_apply, ite_eq_right (fun h ↦ by omega)]
          exact T.col_strict_even (by omega) hmem hbk
        · rw [hT', updateCell_apply]
          rcases eq_or_lt_of_le hj with rfl | hlt_j
          · rw [ite_eq_left ⟨rfl, rfl⟩]
            exact hlt_u
          · rw [ite_eq_right (fun h ↦ by omega)]
            exact lt_trans hlt_u (hright j hlt_j hmem_j)
    · rcases Nat.eq_zero_or_pos c' with rfl | hcpos
      · exact Or.inl rfl
      · right
        obtain ⟨c'', hc''⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcpos)
        have hc1 : c' = c'' + 1 := hc''
        refine ⟨c'', hc1, lam.up_left_mem le_rfl (by omega) hmem, ?_, fun i hi hmem_i ↦ ?_⟩
        · rw [hT', updateCell_apply, ite_eq_right (fun h ↦ by omega)]
          rcases lt_or_ge (T r' c'') k with hlt | hle
          · exact lt_of_lt_of_le hlt hkb
          · exact T.row_strict_odd (by omega) hmem hle
        · rw [hT', updateCell_apply]
          rcases eq_or_lt_of_le hi with rfl | hlt_i
          · rw [ite_eq_left ⟨rfl, rfl⟩]
            exact hlt_u
          · rw [ite_eq_right (fun h ↦ by omega)]
            exact lt_of_lt_of_le hlt_u (hge_down i hlt_i (lam.mem_iff_lt_colLen.mp hmem_i))

/-! ### Round-trip grid identities between forward and reverse insertion -/

private lemma revColGrid_colInsertGrid {k ℓ : ℕ} {lam : YoungDiagram} :
    ∀ d u c (T : SuperYoungTableau k ℓ lam), lam.rowLen 0 - c ≤ d → ColInsInv k ℓ u c T →
      let res := colInsertGrid u c lam T
      k ≤ res.2 res.1.1 res.1.2 ∧
      revColGrid k (res.2 res.1.1 res.1.2) res.1.2 lam (updateCell res.2 res.1.1 res.1.2 0) =
        revColGrid k u c lam T := by
  intro d
  induction d with
  | zero =>
    intro u c T hle hinv
    have hnone : firstGt (fun i ↦ T i c) (lam.colLen c) u = none := by
      by_contra hne
      rcases Option.ne_none_iff_exists'.mp hne with ⟨r, hr⟩
      have hr_lt := ((firstGt_eq_some_iff _ _ _ _).mp hr).1
      have hclt := lam.mem_iff_lt_rowLen.mp
        (lam.up_left_mem (Nat.zero_le r) le_rfl (lam.mem_iff_lt_colLen.mpr hr_lt))
      omega
    have hnot : (lam.colLen c, c) ∉ lam := by
      rw [lam.mem_iff_lt_colLen]
      exact lt_irrefl _
    dsimp only
    rw [colInsertGrid_of_none hnone]
    dsimp only
    simp [hinv.1, updateCell_updateCell_self, ← T.zeros hnot]
  | succ d ih =>
    intro u c T hle hinv
    cases hfirst : firstGt (fun i ↦ T i c) (lam.colLen c) u with
    | none =>
      have hnot : (lam.colLen c, c) ∉ lam := by
        rw [lam.mem_iff_lt_colLen]
        exact lt_irrefl _
      dsimp only
      rw [colInsertGrid_of_none hfirst]
      dsimp only
      simp [hinv.1, updateCell_updateCell_self, ← T.zeros hnot]
    | some r =>
      have hr_lt := ((firstGt_eq_some_iff _ _ _ _).mp hfirst).1
      have hclt := lam.mem_iff_lt_rowLen.mp
        (lam.up_left_mem (Nat.zero_le r) le_rfl (lam.mem_iff_lt_colLen.mpr hr_lt))
      obtain ⟨T₁, hT₁, hinv₁⟩ := colInsertUpdate_superTableau T hinv hfirst
      have hgrid : colInsertGrid u c lam T = colInsertGrid (T r c) (c + 1) lam T₁ := by
        rw [colInsertGrid_of_some hfirst, ← hT₁]
      obtain ⟨hku_end, hrec⟩ := ih (T r c) (c + 1) T₁ (by omega) hinv₁
      dsimp only at hku_end hrec ⊢
      rw [hgrid]
      refine ⟨hku_end, ?_⟩
      rw [hrec]
      have hlast : lastLt (fun i ↦ T₁ i c) (lam.colLen c) (T r c) = some r := by
        refine lastLt_update_eq_some_of_firstGt hfirst (fun m hm1 hm2 ↦ ?_) ?_ fun m hm ↦ ?_
        · exact T.col_weak hm1 (lam.mem_iff_lt_colLen.mpr hm2)
        · simp [hT₁]
        · simp [hT₁, hm]
      have hT₁_undo : updateCell (⇑T₁) r c (T r c) = ⇑T := by
        rw [hT₁, updateCell_updateCell_self, updateCell_self]
      have hT₁_rc : T₁ r c = u := by simp [hT₁]
      rw [revColGrid, hlast]
      dsimp only
      rw [hT₁_rc, ite_eq_right (not_lt_of_ge hinv.1), hT₁_undo]

private lemma revRowGrid_rowInsertGrid_gen {k ℓ : ℕ} {lam : YoungDiagram} :
    ∀ d v r (T : SuperYoungTableau k ℓ lam), lam.colLen 0 - r ≤ d → RowInsInv k v r T →
      let res := rowInsertGrid k v r lam T
      let r' := res.1.1
      let c' := res.1.2
      let b := res.2 r' c'
      let T₀ := updateCell res.2 r' c' 0
      (if k ≤ b then revColGrid k b c' lam T₀ else revRowGrid k b r' lam T₀) =
        revRowGrid k v r lam T := by
  intro d
  induction d with
  | zero =>
    intro v r T hle hinv
    have hnone : firstGt (fun j ↦ T r j) (lam.rowLen r) v = none := by
      by_contra hne
      rcases Option.ne_none_iff_exists'.mp hne with ⟨c, hc⟩
      have hc_lt := ((firstGt_eq_some_iff _ _ _ _).mp hc).1
      have hrlt := lam.mem_iff_lt_colLen.mp
        (lam.up_left_mem le_rfl (Nat.zero_le c) (lam.mem_iff_lt_rowLen.mpr hc_lt))
      omega
    have hnot : (r, lam.rowLen r) ∉ lam := by
      rw [lam.mem_iff_lt_rowLen]
      exact lt_irrefl _
    dsimp only
    rw [rowInsertGrid_of_none hnone]
    dsimp only
    have hb : updateCell (⇑T) r (lam.rowLen r) v r (lam.rowLen r) = v := by
      simp [updateCell_apply]
    have hT₀ : updateCell (updateCell (⇑T) r (lam.rowLen r) v) r (lam.rowLen r) 0 = ⇑T := by
      rw [updateCell_updateCell_self, ← T.zeros hnot, updateCell_self]
    simp only [hb, hT₀, ite_eq_right (not_le_of_gt hinv.1)]
  | succ d ih =>
    intro v r T hle hinv
    cases hfirst : firstGt (fun j ↦ T r j) (lam.rowLen r) v with
    | none =>
      have hnot : (r, lam.rowLen r) ∉ lam := by
        rw [lam.mem_iff_lt_rowLen]
        exact lt_irrefl _
      dsimp only
      rw [rowInsertGrid_of_none hfirst]
      dsimp only
      have hb : updateCell (⇑T) r (lam.rowLen r) v r (lam.rowLen r) = v := by
        simp [updateCell_apply]
      have hT₀ : updateCell (updateCell (⇑T) r (lam.rowLen r) v) r (lam.rowLen r) 0 = ⇑T := by
        rw [updateCell_updateCell_self, ← T.zeros hnot, updateCell_self]
      simp only [hb, hT₀, ite_eq_right (not_le_of_gt hinv.1)]
    | some c =>
      have hc_lt : c < lam.rowLen r := ((firstGt_eq_some_iff _ _ _ _).mp hfirst).1
      have hmem : (r, c) ∈ lam := lam.mem_iff_lt_rowLen.mpr hc_lt
      have hrlt : r < lam.colLen 0 := lam.mem_iff_lt_colLen.mp
        (lam.up_left_mem le_rfl (Nat.zero_le c) hmem)
      obtain ⟨T₁, hT₁, hrow, hcol⟩ := rowInsertUpdate_superTableau T hinv hfirst
      have hT₁_undo : updateCell (⇑T₁) r c (T r c) = ⇑T := by
        rw [hT₁, updateCell_updateCell_self, updateCell_self]
      have hT₁_rc : T₁ r c = v := by simp [hT₁]
      by_cases hbk : T r c < k
      · have hlast : lastLt (fun j ↦ T₁ r j) (lam.rowLen r) (T r c) = some c := by
          refine lastLt_update_eq_some_of_firstGt hfirst (fun m hm1 hm2 ↦ ?_) ?_ fun m hm ↦ ?_
          · exact T.row_weak hm1 (lam.mem_iff_lt_rowLen.mpr hm2)
          · simp [hT₁]
          · simp [hT₁, hm]
        have hgrid : rowInsertGrid k v r lam T = rowInsertGrid k (T r c) (r + 1) lam T₁ := by
          rw [rowInsertGrid_of_some hfirst, ite_eq_left hbk, ← hT₁]
        dsimp only
        rw [hgrid]
        have hrec := ih (T r c) (r + 1) T₁ (by omega) (hrow hbk)
        dsimp only at hrec
        rw [hrec]
        rw [revRowGrid_succ, hlast]
        dsimp only
        rw [hT₁_rc, hT₁_undo]
      · have hgrid : rowInsertGrid k v r lam T = colInsertGrid (T r c) (c + 1) lam T₁ := by
          rw [rowInsertGrid_of_some hfirst, ite_eq_right hbk, ← hT₁]
        have hcol_inv := hcol (not_lt.mp hbk)
        obtain ⟨hku_end, hrec_col⟩ :=
          revColGrid_colInsertGrid (lam.rowLen 0 - (c + 1)) (T r c) (c + 1) T₁ le_rfl hcol_inv
        dsimp only at hku_end hrec_col ⊢
        rw [hgrid, ite_eq_left hku_end, hrec_col]
        have hvb : v < T r c := ((firstGt_eq_some_iff _ _ _ _).mp hfirst).2.1
        have hlast_c : lastLt (fun i ↦ T₁ i c) (lam.colLen c) (T r c) = some r := by
          rw [lastLt_eq_some_iff]
          refine ⟨lam.mem_iff_lt_colLen.mp hmem, ?_, fun m hm1 hm2 ↦ ?_⟩
          · simp [hT₁, hvb]
          · simp only [hT₁, updateCell_apply]
            rw [ite_eq_right (fun h ↦ by omega)]
            exact T.col_weak hm1 (lam.mem_iff_lt_colLen.mpr hm2)
        rw [revColGrid, hlast_c]
        dsimp only
        rw [hT₁_rc, ite_eq_left hinv.1, hT₁_undo]

private lemma runFwd_revRowGrid {k ℓ : ℕ} {lam : YoungDiagram} :
    ∀ r v c_prev (T : SuperYoungTableau k ℓ lam), RevRowInv k ℓ v r c_prev T →
      let out := revRowGrid k v r lam T
      out.1 < k ∧
      rowInsertGrid k out.1 0 lam out.2 = rowInsertGrid k v r lam T ∧
      ∃ T₀ : SuperYoungTableau k ℓ lam, ⇑T₀ = out.2 := by
  intro r
  induction r with
  | zero =>
    intro v c_prev T hinv
    exact ⟨hinv.1, rfl, T, rfl⟩
  | succ r' ih =>
    intro v c_prev T hinv
    have hlast_ne : lastLt (fun j ↦ T r' j) (lam.rowLen r') v ≠ none := by
      rcases hinv.2 with h0 | ⟨r'', hr_eq, hmem, hlt, _⟩
      · exact absurd h0 (Nat.succ_ne_zero r')
      · obtain rfl := Nat.succ_inj.mp hr_eq
        rw [ne_eq, lastLt_eq_none_iff]
        push Not
        exact ⟨c_prev, lam.mem_iff_lt_rowLen.mp hmem, hlt⟩
    rcases Option.ne_none_iff_exists'.mp hlast_ne with ⟨c', hlast⟩
    obtain ⟨T₁, hT₁, hinv₁⟩ := revRowStep_superTableau T hinv hlast
    have hrev : revRowGrid k v (r' + 1) lam T = revRowGrid k (T r' c') r' lam T₁ := by
      rw [revRowGrid_succ, hlast]
      dsimp only
      rw [← hT₁]
    dsimp only
    rw [hrev]
    obtain ⟨hlt_k, hfwd, T₀, hT₀⟩ := ih (T r' c') c' T₁ hinv₁
    refine ⟨hlt_k, hfwd.trans ?_, T₀, hT₀⟩
    have hfirst : firstGt (fun j ↦ T₁ r' j) (lam.rowLen r') (T r' c') = some c' := by
      refine firstGt_update_eq_some_of_lastLt hlast (fun m hm ↦ ?_) ?_ fun m hm ↦ ?_
      · exact T.row_weak hm
          (lam.mem_iff_lt_rowLen.mpr ((lastLt_eq_some_iff _ _ _ _).mp hlast).1)
      · simp [hT₁]
      · simp [hT₁, hm]
    have hT₁_undo : updateCell (⇑T₁) r' c' (T r' c') = ⇑T := by
      rw [hT₁, updateCell_updateCell_self, updateCell_self]
    have hT₁_rc : T₁ r' c' = v := by simp [hT₁]
    rw [rowInsertGrid_of_some hfirst, hT₁_rc, ite_eq_left hinv.1, hT₁_undo]

private lemma runFwd_revColGrid {k ℓ : ℕ} {lam : YoungDiagram} :
    ∀ c u r_prev (T : SuperYoungTableau k ℓ lam), RevColInv k ℓ u c r_prev T →
      let out := revColGrid k u c lam T
      out.1 < k + ℓ ∧
      (if out.1 < k then rowInsertGrid k out.1 0 lam out.2 else colInsertGrid out.1 0 lam out.2) =
        colInsertGrid u c lam T ∧
      ∃ T₀ : SuperYoungTableau k ℓ lam, ⇑T₀ = out.2 := by
  intro c
  induction c with
  | zero =>
    intro u r_prev T hinv
    dsimp only [revColGrid]
    rw [ite_eq_right (not_lt_of_ge hinv.1)]
    exact ⟨hinv.2.1, rfl, T, rfl⟩
  | succ c' ih =>
    intro u r_prev T hinv
    have hlast_ne : lastLt (fun i ↦ T i c') (lam.colLen c') u ≠ none := by
      rcases hinv.2.2 with h0 | ⟨c'', hc_eq, hmem, hlt, _⟩
      · exact absurd h0 (Nat.succ_ne_zero c')
      · obtain rfl := Nat.succ_inj.mp hc_eq
        rw [ne_eq, lastLt_eq_none_iff]
        push Not
        exact ⟨r_prev, lam.mem_iff_lt_colLen.mp hmem, hlt⟩
    rcases Option.ne_none_iff_exists'.mp hlast_ne with ⟨r', hlast⟩
    obtain ⟨T₁, hT₁, hrow, hcol⟩ := revColStep_superTableau T hinv hlast
    have hr'_lt : r' < lam.colLen c' := ((lastLt_eq_some_iff _ _ _ _).mp hlast).1
    have hmem : (r', c') ∈ lam := lam.mem_iff_lt_colLen.mpr hr'_lt
    have hT₁_undo : updateCell (⇑T₁) r' c' (T r' c') = ⇑T := by
      rw [hT₁, updateCell_updateCell_self, updateCell_self]
    have hT₁_rc : T₁ r' c' = u := by simp [hT₁]
    by_cases hbk : T r' c' < k
    · have hrev : revColGrid k u (c' + 1) lam T = revRowGrid k (T r' c') r' lam T₁ := by
        rw [revColGrid, hlast]
        dsimp only
        rw [ite_eq_left hbk, ← hT₁]
      dsimp only
      rw [hrev]
      obtain ⟨hlt_k, hfwd, T₀, hT₀⟩ := runFwd_revRowGrid r' (T r' c') c' T₁ (hrow hbk)
      rw [ite_eq_left hlt_k]
      refine ⟨lt_of_lt_of_le hlt_k (Nat.le_add_right k ℓ), hfwd.trans ?_, T₀, hT₀⟩
      have hfirst : firstGt (fun j ↦ T₁ r' j) (lam.rowLen r') (T r' c') = some c' := by
        rw [firstGt_eq_some_iff]
        refine ⟨lam.mem_iff_lt_rowLen.mp hmem, ?_, fun m hm ↦ ?_⟩
        · simp [hT₁, ((lastLt_eq_some_iff _ _ _ _).mp hlast).2.1]
        · simp only [hT₁, updateCell_apply]
          rw [ite_eq_right (fun h ↦ by omega)]
          exact T.row_weak hm hmem
      rw [rowInsertGrid_of_some hfirst, hT₁_rc, ite_eq_right (not_lt_of_ge hinv.1), hT₁_undo]
    · have hrev : revColGrid k u (c' + 1) lam T = revColGrid k (T r' c') c' lam T₁ := by
        rw [revColGrid, hlast]
        dsimp only
        rw [ite_eq_right hbk, ← hT₁]
      dsimp only
      rw [hrev]
      obtain ⟨hlt_kl, hfwd, T₀, hT₀⟩ := ih (T r' c') r' T₁ (hcol (not_lt.mp hbk))
      refine ⟨hlt_kl, hfwd.trans ?_, T₀, hT₀⟩
      have hfirst : firstGt (fun i ↦ T₁ i c') (lam.colLen c') (T r' c') = some r' := by
        refine firstGt_update_eq_some_of_lastLt hlast (fun m hm ↦ ?_) ?_ fun m hm ↦ ?_
        · exact T.col_weak hm hmem
        · simp [hT₁]
        · simp [hT₁, hm]
      rw [colInsertGrid_of_some hfirst, hT₁_rc, hT₁_undo]

/-! ### Single-step reverse transition `mixedRevStep` and bijection `mixedRSEquiv` -/

private lemma corner_RevRowInv {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam)
    {c : ℕ × ℕ} (hc : lam.IsCorner c) (hlt : T c.1 c.2 < k) :
    RevRowInv k ℓ (T c.1 c.2) c.1 c.2 (restrictCorner T hc) := by
  refine ⟨hlt, ?_⟩
  rcases Nat.eq_zero_or_pos c.1 with hr0 | hrpos
  · exact Or.inl hr0
  · right
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrpos)
    have hr1 : c.1 = r' + 1 := hr'
    have hmem_up : (r', c.2) ∈ lam.erase c := by
      have : r' = c.1 - 1 := by omega
      rw [this]
      exact mem_erase_up_of_isCorner hc hrpos
    refine ⟨r', hr1, hmem_up, ?_, fun j hj hmem_j ↦ ?_⟩
    · rw [restrictCorner_apply, updateCell_apply, ite_eq_right (fun h ↦ by omega)]
      exact T.col_strict_even (by omega) hc.mem hlt
    · have hmem_lam := (hc.mem_erase_iff.mp hmem_j).1
      have hne := (hc.mem_erase_iff.mp hmem_j).2
      have hlt_row : j < lam.rowLen c.1 := lam.mem_iff_lt_rowLen.mp hmem_lam
      have hge := hc.rowLen_eq_snd_add_one ▸ hlt_row
      have hne2 : j ≠ c.2 := fun heq ↦ hne (Prod.ext rfl heq)
      omega

private lemma corner_RevColInv {k ℓ : ℕ} {lam : YoungDiagram} (T : SuperYoungTableau k ℓ lam)
    {c : ℕ × ℕ} (hc : lam.IsCorner c) (hge : k ≤ T c.1 c.2) :
    RevColInv k ℓ (T c.1 c.2) c.2 c.1 (restrictCorner T hc) := by
  refine ⟨hge, T.entry_lt hc.mem, ?_⟩
  rcases Nat.eq_zero_or_pos c.2 with hc0 | hcpos
  · exact Or.inl hc0
  · right
    obtain ⟨c', hc'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcpos)
    have hc1 : c.2 = c' + 1 := hc'
    have hmem_left : (c.1, c') ∈ lam.erase c := by
      have : c' = c.2 - 1 := by omega
      rw [this]
      exact mem_erase_left_of_isCorner hc hcpos
    refine ⟨c', hc1, hmem_left, ?_, fun i hi hmem_i ↦ ?_⟩
    · rw [restrictCorner_apply, updateCell_apply, ite_eq_right (fun h ↦ by omega)]
      rcases lt_or_ge (T c.1 c') k with hlt | hle
      · exact lt_of_lt_of_le hlt hge
      · exact T.row_strict_odd (by omega) hc.mem hle
    · have hmem_lam := (hc.mem_erase_iff.mp hmem_i).1
      have hne := (hc.mem_erase_iff.mp hmem_i).2
      have hlt_col : i < lam.colLen c.2 := lam.mem_iff_lt_colLen.mp hmem_lam
      have hge_col := hc.colLen_eq_fst_add_one ▸ hlt_col
      have hne1 : i ≠ c.1 := fun heq ↦ hne (Prod.ext heq rfl)
      omega

private lemma mixedRevCorner_spec {k ℓ : ℕ} (st : MixedRSState k ℓ) (hpos : 0 < st.1.1.card) :
    let lam := st.1.1
    let T := st.2.1
    let Q := st.2.2
    let c := Q.maxCell hpos
    let hc := Q.isCorner_maxCell hpos
    let T_r := restrictCorner T hc
    let b := T c.1 c.2
    let out := if b < k then revRowGrid k b c.1 (lam.erase c) T_r
               else revColGrid k b c.2 (lam.erase c) T_r
    out.1 < k + ℓ ∧
      (let lam_prev := lam.erase c
       ∃ T_prev : SuperYoungTableau k ℓ lam_prev, ⇑T_prev = out.2 ∧
         (if out.1 < k then rowInsertGrid k out.1 0 lam_prev out.2
          else colInsertGrid out.1 0 lam_prev out.2) =
           ((c.1, c.2), ⇑T)) := by
  intro lam T Q c hc T_r b out
  have hrowlen : (lam.erase c).rowLen c.1 = c.2 := by
    simp [c, lam, hc.rowLen_erase, hc.rowLen_eq_snd_add_one]
  have hcollen : (lam.erase c).colLen c.2 = c.1 := by
    simp [c, lam, hc.colLen_erase, hc.colLen_eq_fst_add_one]
  have hrow_fin : firstGt (fun j ↦ T_r c.1 j) ((lam.erase c).rowLen c.1) b = none := by
    rw [firstGt_eq_none_iff]
    intro j hj
    have hj_lt : j < c.2 := hrowlen ▸ hj
    dsimp only [c] at hj_lt
    rw [restrictCorner_apply, updateCell_apply, ite_eq_right (fun h ↦ by omega)]
    exact T.row_weak hj_lt hc.mem
  have hcol_fin : firstGt (fun i ↦ T_r i c.2) ((lam.erase c).colLen c.2) b = none := by
    rw [firstGt_eq_none_iff]
    intro i hi
    have hi_lt : i < c.1 := hcollen ▸ hi
    dsimp only [c] at hi_lt
    rw [restrictCorner_apply, updateCell_apply, ite_eq_right (fun h ↦ by omega)]
    exact T.col_weak hi_lt hc.mem
  have hundo : updateCell (⇑T_r) c.1 c.2 b = ⇑T := by
    funext i j
    dsimp only [T_r, b, c]
    simp only [updateCell_apply, restrictCorner_apply]
    split_ifs with h
    · exact h.1 ▸ h.2 ▸ rfl
    · rfl
  by_cases hbk : b < k
  · obtain ⟨hlt_k, hfwd, T_prev, hT_prev⟩ :=
      runFwd_revRowGrid c.1 b c.2 T_r (corner_RevRowInv T hc hbk)
    have hout : out = revRowGrid k b c.1 (lam.erase c) T_r := ite_eq_left hbk
    refine ⟨?_, T_prev, ?_, ?_⟩
    · rw [hout]; exact lt_of_lt_of_le hlt_k (Nat.le_add_right k ℓ)
    · rw [hout]; exact hT_prev
    · have hlt_k' : (revRowGrid k b c.1 (lam.erase c) T_r).1 < k := hlt_k
      rw [hout, ite_eq_left hlt_k', hfwd, rowInsertGrid_of_none hrow_fin, hrowlen, hundo]
  · obtain ⟨hlt_kl, hfwd, T_prev, hT_prev⟩ :=
      runFwd_revColGrid c.2 b c.1 T_r (corner_RevColInv T hc (not_lt.mp hbk))
    have hout : out = revColGrid k b c.2 (lam.erase c) T_r := ite_eq_right hbk
    refine ⟨?_, T_prev, ?_, ?_⟩
    · rw [hout]; exact hlt_kl
    · rw [hout]; exact hT_prev
    · rw [hout, hfwd, colInsertGrid_of_none hcol_fin, hcollen, hundo]

/-- Single-step reverse Berele–Regev mixed RS extraction recovering the last inserted letter `x`
and the predecessor state `st_prev` from a non-empty `MixedRSState k ℓ`. -/
noncomputable def mixedRevStep (k ℓ : ℕ) (st : MixedRSState k ℓ) (hpos : 0 < st.1.1.card) :
    (Fin k ⊕ Fin ℓ) × MixedRSState k ℓ :=
  let lam := st.1.1
  let T := st.2.1
  let Q := st.2.2
  let c := Q.maxCell hpos
  let hc := Q.isCorner_maxCell hpos
  let T_r := restrictCorner T hc
  let b := T c.1 c.2
  let out := if b < k then revRowGrid k b c.1 (lam.erase c) T_r
             else revColGrid k b c.2 (lam.erase c) T_r
  let hspec := mixedRevCorner_spec st hpos
  let x := decodeSuperLetter out.1 hspec.1
  let T_prev := hspec.2.choose
  let Q_prev := StandardYoungTableau.restrict hc Q (Q.apply_maxCell hpos)
  (x, ⟨⟨lam.erase c, T_prev.isHookPartition⟩, T_prev, Q_prev⟩)

private lemma card_mixedRevStep (k ℓ : ℕ) (st : MixedRSState k ℓ) (hpos : 0 < st.1.1.card) :
    (mixedRevStep k ℓ st hpos).2.1.1.card = st.1.1.card - 1 := by
  have h := (st.2.2.isCorner_maxCell hpos).card_erase
  dsimp only [mixedRevStep]
  omega

private lemma mixedRSSigma_ext {k ℓ : ℕ} {u v : MixedRSState k ℓ}
    (hshape : u.1.1 = v.1.1)
    (hT : ∀ i j, u.2.1 i j = v.2.1 i j)
    (hQ : u.2.2.rowWord = v.2.2.rowWord) :
    u = v := by
  obtain ⟨⟨lam₁, h₁⟩, T₁, Q₁⟩ := u
  obtain ⟨⟨lam₂, h₂⟩, T₂, Q₂⟩ := v
  dsimp only at hshape hT hQ
  subst hshape
  have hTeq : T₁ = T₂ := SuperYoungTableau.ext hT
  have hQeq : Q₁ = Q₂ := StandardYoungTableau.rowWord_injective hQ
  subst hTeq hQeq
  rfl

/-- `mixedRevStep` is left inverse to `mixedStep`. -/
theorem mixedRevStep_mixedStep (k ℓ : ℕ) (st : MixedRSState k ℓ) (x : Fin k ⊕ Fin ℓ) :
    mixedRevStep k ℓ (mixedStep k ℓ st x) (by rw [card_mixedStep]; omega) = (x, st) := by
  let st' := mixedStep k ℓ st x
  have hpos' : 0 < st'.1.1.card := by rw [card_mixedStep]; omega
  let c := mixedStepCorner k ℓ st x
  have hc_max : st'.2.2.maxCell hpos' = c := maxCell_mixedStep_recording k ℓ st x
  have herase : st'.1.1.erase c = st.1.1 := erase_mixedStep k ℓ st x
  have herase_max : st'.1.1.erase (st'.2.2.maxCell hpos') = st.1.1 := by rw [hc_max, herase]
  have hnot : c ∉ st.1.1 := mixedStepCorner_notMem k ℓ st x
  have hc_corner := st'.2.2.isCorner_maxCell hpos'
  have hTr_grid : ⇑(restrictCorner st'.2.1 hc_corner) =
      updateCell (mixedStepGrid k st.1.1 st.2.1 x).2 c.1 c.2 0 := by
    funext i j
    rw [restrictCorner_apply, hc_max, mixedStep_entry]
  have hout_eq :
      (if st'.2.1 (st'.2.2.maxCell hpos').1 (st'.2.2.maxCell hpos').2 < k
       then revRowGrid k (st'.2.1 (st'.2.2.maxCell hpos').1 (st'.2.2.maxCell hpos').2)
         (st'.2.2.maxCell hpos').1 (st'.1.1.erase (st'.2.2.maxCell hpos'))
         (restrictCorner st'.2.1 hc_corner)
       else revColGrid k (st'.2.1 (st'.2.2.maxCell hpos').1 (st'.2.2.maxCell hpos').2)
         (st'.2.2.maxCell hpos').2 (st'.1.1.erase (st'.2.2.maxCell hpos'))
         (restrictCorner st'.2.1 hc_corner)) = (superLetterCode x, ⇑st.2.1) := by
    rw [hTr_grid, hc_max, herase, mixedStep_entry]
    cases x with
    | inl i =>
      dsimp only [c]
      simp only [mixedStepCorner_def, mixedStepGrid_inl, superLetterCode_inl]
      have hgen := revRowGrid_rowInsertGrid_gen (st.1.1.colLen 0 - 0) i.1 0 st.2.1 le_rfl
        ⟨i.2, fun _ h ↦ absurd h (Nat.zero_ne_add_one _)⟩
      dsimp only at hgen
      change (if (rowInsertGrid k i.1 0 st.1.1 ⇑st.2.1).2
            (rowInsertGrid k i.1 0 st.1.1 ⇑st.2.1).1.1
            (rowInsertGrid k i.1 0 st.1.1 ⇑st.2.1).1.2 < k
          then revRowGrid k _ _ st.1.1 _ else revColGrid k _ _ st.1.1 _) = _
      split_ifs with hlt
      · rw [ite_eq_right (not_le_of_gt hlt)] at hgen
        exact hgen
      · rw [ite_eq_left (not_lt.mp hlt)] at hgen
        exact hgen
    | inr j =>
      dsimp only [c]
      simp only [mixedStepCorner_def, mixedStepGrid_inr, superLetterCode_inr]
      have hgen := revColGrid_colInsertGrid (st.1.1.rowLen 0 - 0) (k + j.1) 0 st.2.1 le_rfl
        ⟨Nat.le_add_right k j.1, Nat.add_lt_add_left j.2 k,
          fun _ h ↦ absurd h (Nat.zero_ne_add_one _)⟩
      dsimp only at hgen
      rw [ite_eq_right (not_lt_of_ge hgen.1)]
      exact hgen.2
  have hx_eq : decodeSuperLetter
      (if st'.2.1 (st'.2.2.maxCell hpos').1 (st'.2.2.maxCell hpos').2 < k
       then revRowGrid k (st'.2.1 (st'.2.2.maxCell hpos').1 (st'.2.2.maxCell hpos').2)
         (st'.2.2.maxCell hpos').1 (st'.1.1.erase (st'.2.2.maxCell hpos'))
         (restrictCorner st'.2.1 hc_corner)
       else revColGrid k (st'.2.1 (st'.2.2.maxCell hpos').1 (st'.2.2.maxCell hpos').2)
         (st'.2.2.maxCell hpos').2 (st'.1.1.erase (st'.2.2.maxCell hpos'))
         (restrictCorner st'.2.1 hc_corner)).1
      (mixedRevCorner_spec st' hpos').1 = x := by
    have h1 : (if _ then _ else _ : ℕ × (ℕ → ℕ → ℕ)).1 = superLetterCode x :=
      congrArg Prod.fst hout_eq
    have hdec : decodeSuperLetter
        (if st'.2.1 (st'.2.2.maxCell hpos').1 (st'.2.2.maxCell hpos').2 < k
         then revRowGrid k (st'.2.1 (st'.2.2.maxCell hpos').1 (st'.2.2.maxCell hpos').2)
           (st'.2.2.maxCell hpos').1 (st'.1.1.erase (st'.2.2.maxCell hpos'))
           (restrictCorner st'.2.1 hc_corner)
         else revColGrid k (st'.2.1 (st'.2.2.maxCell hpos').1 (st'.2.2.maxCell hpos').2)
           (st'.2.2.maxCell hpos').2 (st'.1.1.erase (st'.2.2.maxCell hpos'))
           (restrictCorner st'.2.1 hc_corner)).1
        (mixedRevCorner_spec st' hpos').1 =
        decodeSuperLetter (superLetterCode x) (superLetterCode_lt x) := by
      congr 1
    exact hdec.trans (decode_superLetterCode x)
  have hQ_rw :
      (StandardYoungTableau.restrict hc_corner st'.2.2 (st'.2.2.apply_maxCell hpos')).rowWord =
        st.2.2.rowWord := by
    let U := StandardYoungTableau.restrict hc_corner st'.2.2 (st'.2.2.apply_maxCell hpos')
    have hext := StandardYoungTableau.rowWord_extend hc_corner U
    rw [StandardYoungTableau.extend_restrict] at hext
    have hrw_step := rowWord_mixedStep_recording k ℓ st x
    change st'.2.2.rowWord = st.2.2.rowWord ++ [c.1] at hrw_step
    rw [← hc_max] at hrw_step
    exact (List.append_singleton_inj.mp (hext.symm.trans hrw_step)).1
  have hst_eq : (mixedRevStep k ℓ st' hpos').2 = st := by
    refine mixedRSSigma_ext herase_max (fun i j ↦ ?_) hQ_rw
    have hTprev := (mixedRevCorner_spec st' hpos').2.choose_spec.1
    change (mixedRevCorner_spec st' hpos').2.choose i j = st.2.1 i j
    rw [hTprev]
    exact congrFun (congrArg Prod.snd hout_eq) i |> fun h ↦ congrFun h j
  exact Prod.ext hx_eq hst_eq

/-- `mixedStep` is left inverse to `mixedRevStep`. -/
theorem mixedStep_mixedRevStep (k ℓ : ℕ) (st : MixedRSState k ℓ) (hpos : 0 < st.1.1.card) :
    mixedStep k ℓ (mixedRevStep k ℓ st hpos).2 (mixedRevStep k ℓ st hpos).1 = st := by
  let res := mixedRevStep k ℓ st hpos
  let x := res.1
  let st_p := res.2
  have hspec := mixedRevCorner_spec st hpos
  let c := st.2.2.maxCell hpos
  have hc : st.1.1.IsCorner c := st.2.2.isCorner_maxCell hpos
  let out := if st.2.1 c.1 c.2 < k
    then revRowGrid k (st.2.1 c.1 c.2) c.1 (st.1.1.erase c) (restrictCorner st.2.1 hc)
    else revColGrid k (st.2.1 c.1 c.2) c.2 (st.1.1.erase c) (restrictCorner st.2.1 hc)
  have hTprev : ⇑st_p.2.1 = out.2 := hspec.2.choose_spec.1
  have hfwd_eq : mixedStepGrid k st_p.1.1 st_p.2.1 x = ((c.1, c.2), ⇑st.2.1) := by
    have hfwd := hspec.2.choose_spec.2
    change (if out.1 < k then rowInsertGrid k out.1 0 (st.1.1.erase c) out.2
            else colInsertGrid out.1 0 (st.1.1.erase c) out.2) = ((c.1, c.2), ⇑st.2.1) at hfwd
    have hx_def : x = decodeSuperLetter out.1 hspec.1 := rfl
    rw [hx_def]
    by_cases hlt : out.1 < k
    · rw [decodeSuperLetter_of_lt hspec.1 hlt, mixedStepGrid_inl]
      change rowInsertGrid k out.1 0 (st.1.1.erase c) (⇑st_p.2.1) = _
      rw [hTprev]
      rw [ite_eq_left hlt] at hfwd
      exact hfwd
    · rw [decodeSuperLetter_of_not_lt hspec.1 hlt, mixedStepGrid_inr]
      have hadd : k + (out.1 - k) = out.1 := Nat.add_sub_cancel' (not_lt.mp hlt)
      change colInsertGrid (k + (out.1 - k)) 0 (st.1.1.erase c) (⇑st_p.2.1) = _
      rw [hadd, hTprev]
      rw [ite_eq_right hlt] at hfwd
      exact hfwd
  have hshape : (mixedStep k ℓ st_p x).1.1 = st.1.1 := by
    apply YoungDiagram.ext
    rw [cells_mixedStep]
    have hc_stp : mixedStepCorner k ℓ st_p x = c := by
      rw [mixedStepCorner_def, hfwd_eq]
    have hst_p : st_p.1.1 = st.1.1.erase c := rfl
    rw [hc_stp, hst_p, hc.cells_erase, Finset.insert_erase ((YoungDiagram.mem_cells _).mpr hc.mem)]
  have hT : ∀ i j, (mixedStep k ℓ st_p x).2.1 i j = st.2.1 i j := by
    intro i j
    have he := congrFun (congrFun (mixedStep_entry k ℓ st_p x) i) j
    rw [hfwd_eq] at he
    exact he
  have hQ : (mixedStep k ℓ st_p x).2.2.rowWord = st.2.2.rowWord := by
    rw [rowWord_mixedStep_recording]
    have hc_stp : mixedStepCorner k ℓ st_p x = c := by
      rw [mixedStepCorner_def, hfwd_eq]
    rw [hc_stp]
    have hQp : st_p.2.2.rowWord =
        (StandardYoungTableau.restrict hc st.2.2 (st.2.2.apply_maxCell hpos)).rowWord := rfl
    rw [hQp, ← StandardYoungTableau.rowWord_extend hc, StandardYoungTableau.extend_restrict]
  exact mixedRSSigma_ext hshape hT hQ

private noncomputable def mixedRSBwdAux (k ℓ : ℕ) :
    ∀ (n : ℕ) (st : MixedRSState k ℓ), st.1.1.card = n → List (Fin k ⊕ Fin ℓ)
  | 0, _, _ => []
  | n + 1, st, hcard =>
    let res := mixedRevStep k ℓ st (by omega)
    mixedRSBwdAux k ℓ n res.2 (by rw [card_mixedRevStep, hcard]; omega) ++ [res.1]

private lemma mixedRSBwdAux_card_zero (k ℓ : ℕ) (st : MixedRSState k ℓ) (hcard : st.1.1.card = 0) :
    st = mixedRSInit k ℓ := by
  have hbot : st.1.1 = ⊥ := by
    apply YoungDiagram.ext
    rw [YoungDiagram.cells_bot, Finset.eq_empty_iff_forall_notMem]
    have hce : st.1.1.cells.card = 0 := hcard
    rw [Finset.card_eq_zero] at hce
    intro p hp
    rw [hce] at hp
    exact Finset.notMem_empty p hp
  have hshape : st.1.1 = (mixedRSInit k ℓ).1.1 := hbot.trans (shape_mixedRSInit k ℓ).symm
  refine mixedRSSigma_ext hshape (fun i j ↦ ?_) ?_
  · have h1 : (i, j) ∉ st.1.1 := by rw [hbot]; exact YoungDiagram.notMem_bot _
    have h2 : (i, j) ∉ (mixedRSInit k ℓ).1.1 := by
      rw [shape_mixedRSInit]; exact YoungDiagram.notMem_bot _
    rw [st.2.1.zeros h1, (mixedRSInit k ℓ).2.1.zeros h2]
  · have hlen : st.2.2.rowWord.length = 0 := by
      rw [StandardYoungTableau.length_rowWord, hcard]
    have hcard_init : (mixedRSInit k ℓ).1.1.card = 0 := by
      rw [shape_mixedRSInit]; simp [YoungDiagram.card]
    rw [List.length_eq_zero_iff.mp hlen]
    symm
    rw [← List.length_eq_zero_iff, StandardYoungTableau.length_rowWord]
    exact hcard_init

private lemma mixedRSBwdAux_succ_of_eq {k ℓ n : ℕ} {st st_p : MixedRSState k ℓ}
    {x : Fin k ⊕ Fin ℓ} (hn : st.1.1.card = n + 1) (hpos : 0 < st.1.1.card)
    (hcard_p : st_p.1.1.card = n) (hrev : mixedRevStep k ℓ st hpos = (x, st_p)) :
    mixedRSBwdAux k ℓ (n + 1) st hn = mixedRSBwdAux k ℓ n st_p hcard_p ++ [x] := by
  have hstep : ∀ (p : (Fin k ⊕ Fin ℓ) × MixedRSState k ℓ)
      (hp : p.2.1.1.card = n), p = (x, st_p) →
      mixedRSBwdAux k ℓ n p.2 hp ++ [p.1] = mixedRSBwdAux k ℓ n st_p hcard_p ++ [x] := by
    rintro ⟨y, st'⟩ hp heq
    cases heq
    rfl
  exact hstep (mixedRevStep k ℓ st hpos) (by rw [card_mixedRevStep, hn]; omega) hrev

private lemma mixedRSBwd_mixedRSFwd (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ)) :
    mixedRSBwdAux k ℓ (mixedRSState k ℓ w).1.1.card (mixedRSState k ℓ w) rfl = w := by
  induction w using List.reverseRecOn with
  | nil =>
    have h0 : (mixedRSState k ℓ []).1.1.card = 0 := by
      rw [mixedRSState_nil, shape_mixedRSInit]; simp [YoungDiagram.card]
    have haux0 : ∀ (n : ℕ) (st : MixedRSState k ℓ) (hn : st.1.1.card = n),
        n = 0 → mixedRSBwdAux k ℓ n st hn = [] := by
      rintro _ st hn rfl; rfl
    exact haux0 _ _ rfl h0
  | append_singleton w x ih =>
    have hcard_w : (mixedRSState k ℓ w).1.1.card = w.length :=
      card_shape_mixedRSInsertion k ℓ w
    have hcard : (mixedRSState k ℓ (w ++ [x])).1.1.card = w.length + 1 := by
      change (mixedRSInsertion k ℓ (w ++ [x])).1.1.card = w.length + 1
      rw [card_shape_mixedRSInsertion, List.length_append, List.length_singleton]
    have haux : ∀ (n : ℕ) (hn : (mixedRSState k ℓ (w ++ [x])).1.1.card = n)
        (hn' : (mixedRSState k ℓ (w ++ [x])).1.1.card = w.length + 1),
        mixedRSBwdAux k ℓ n (mixedRSState k ℓ (w ++ [x])) hn =
          mixedRSBwdAux k ℓ (w.length + 1) (mixedRSState k ℓ (w ++ [x])) hn' := by
      rintro _ hn hn'
      have heq := hn.symm.trans hn'
      subst heq
      rfl
    have hpos : 0 < (mixedRSState k ℓ (w ++ [x])).1.1.card := by rw [hcard]; omega
    have hrev : mixedRevStep k ℓ (mixedRSState k ℓ (w ++ [x])) hpos =
        (x, mixedRSState k ℓ w) := by
      have hst : mixedRSState k ℓ (w ++ [x]) = mixedStep k ℓ (mixedRSState k ℓ w) x :=
        mixedRSState_append_singleton k ℓ w x
      have hpair : ∀ (st' : MixedRSState k ℓ) (hpos' : 0 < st'.1.1.card),
          st' = mixedStep k ℓ (mixedRSState k ℓ w) x →
          mixedRevStep k ℓ st' hpos' = (x, mixedRSState k ℓ w) := by
        rintro st' hpos' rfl
        exact mixedRevStep_mixedStep k ℓ (mixedRSState k ℓ w) x
      exact hpair _ hpos hst
    have haux_w : ∀ (n : ℕ) (hn : (mixedRSState k ℓ w).1.1.card = n),
        mixedRSBwdAux k ℓ n (mixedRSState k ℓ w) hn =
          mixedRSBwdAux k ℓ (mixedRSState k ℓ w).1.1.card (mixedRSState k ℓ w) rfl := by
      rintro _ rfl; rfl
    rw [haux _ rfl hcard, mixedRSBwdAux_succ_of_eq hcard hpos hcard_w hrev, haux_w _ hcard_w, ih]

private lemma mixedRSFwd_mixedRSBwd (k ℓ : ℕ) :
    ∀ (n : ℕ) (st : MixedRSState k ℓ) (hn : st.1.1.card = n),
      mixedRSState k ℓ (mixedRSBwdAux k ℓ n st hn) = st := by
  intro n
  induction n with
  | zero =>
    intro st hn
    rw [mixedRSBwdAux, mixedRSState_nil]
    exact (mixedRSBwdAux_card_zero k ℓ st hn).symm
  | succ n ih =>
    intro st hn
    dsimp only [mixedRSBwdAux]
    rw [mixedRSState_append_singleton, ih (mixedRevStep k ℓ st (by omega)).2 _,
      mixedStep_mixedRevStep]

/-- **Berele–Regev `(k, ℓ)`-mixed Robinson–Schensted bijection**: bijects words
`w : List (Fin k ⊕ Fin ℓ)` over the super-alphabet onto triples `(lam, P, Q)` consisting of a
`(k, ℓ)`-hook Young diagram `lam`, a `(k, ℓ)`-semistandard insertion tableau `P` of shape `lam`,
and a standard recording tableau `Q` of shape `lam`. -/
noncomputable def mixedRSEquiv (k ℓ : ℕ) :
    List (Fin k ⊕ Fin ℓ) ≃ MixedRSState k ℓ where
  toFun w := ⟨(mixedRSInsertion k ℓ w).1, ((mixedRSInsertion k ℓ w).2, mixedRSRecording k ℓ w)⟩
  invFun st := mixedRSBwdAux k ℓ st.1.1.card st rfl
  left_inv := mixedRSBwd_mixedRSFwd k ℓ
  right_inv st := mixedRSFwd_mixedRSBwd k ℓ st.1.1.card st rfl

/-- Applying `mixedRSEquiv` evaluates to `(mixedRSInsertion k ℓ w, mixedRSRecording k ℓ w)`. -/
@[simp]
theorem mixedRSEquiv_apply (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ)) :
    mixedRSEquiv k ℓ w =
      ⟨(mixedRSInsertion k ℓ w).1, ((mixedRSInsertion k ℓ w).2, mixedRSRecording k ℓ w)⟩ := by
  rfl

/-! ### Step-by-step cell-addition properties of the recording tableau -/

private lemma maxCell_congr_state {k ℓ : ℕ} {s₁ s₂ : MixedRSState k ℓ} (h : s₁ = s₂)
    (hpos₁ : 0 < s₁.1.1.card) (hpos₂ : 0 < s₂.1.1.card) :
    s₁.2.2.maxCell hpos₁ = s₂.2.2.maxCell hpos₂ := by
  subst h; rfl

private lemma recording_val_congr_state {k ℓ : ℕ} {s₁ s₂ : MixedRSState k ℓ} (h : s₁ = s₂)
    (p : ℕ × ℕ) (hp₁ : p ∈ s₁.1.1.cells) (hp₂ : p ∈ s₂.1.1.cells) :
    (s₁.2.2 ⟨p, hp₁⟩).val = (s₂.2.2 ⟨p, hp₂⟩).val := by
  subst h; rfl

/-- Extending a word `u` by `v` extends the row word of `mixedRSRecording` as a prefix. -/
theorem rowWord_mixedRSRecording_prefix_append (k ℓ : ℕ) (u v : List (Fin k ⊕ Fin ℓ)) :
    (mixedRSRecording k ℓ u).rowWord <+: (mixedRSRecording k ℓ (u ++ v)).rowWord := by
  induction v using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton v x ih =>
    rw [← List.append_assoc]
    change (mixedRSRecording k ℓ u).rowWord <+:
      (mixedRSState k ℓ ((u ++ v) ++ [x])).2.2.rowWord
    rw [mixedRSState_append_singleton, rowWord_mixedStep_recording]
    exact ih.trans (List.prefix_append _ _)

/-- The recording row word of `w.take m` is the length-`m` prefix of the recording row word of
`w`. -/
theorem rowWord_mixedRSRecording_take (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ)) (m : ℕ) :
    (mixedRSRecording k ℓ (w.take m)).rowWord = (mixedRSRecording k ℓ w).rowWord.take m := by
  rcases le_or_gt m w.length with hm | hm
  · have hpre := rowWord_mixedRSRecording_prefix_append k ℓ (w.take m) (w.drop m)
    rw [List.take_append_drop] at hpre
    have hlen : (mixedRSRecording k ℓ (w.take m)).rowWord.length = m := by
      rw [StandardYoungTableau.length_rowWord]
      exact (card_shape_mixedRSInsertion k ℓ (w.take m)).trans (List.length_take_of_le hm)
    rcases hpre with ⟨rest, hrest⟩
    conv_rhs => rw [← hrest]; arg 1; rw [← hlen]
    rw [List.take_left]
  · rw [List.take_of_length_le hm.le]
    have hlen : (mixedRSRecording k ℓ w).rowWord.length ≤ m := by
      rw [StandardYoungTableau.length_rowWord]
      exact (card_shape_mixedRSInsertion k ℓ w).le.trans hm.le
    rw [List.take_of_length_le hlen]

/-- Positivity of the shape cardinality on a non-empty word `w ++ [x]`. -/
theorem card_shape_mixedRSInsertion_append_pos (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ))
    (x : Fin k ⊕ Fin ℓ) : 0 < (mixedRSInsertion k ℓ (w ++ [x])).1.1.card := by
  rw [card_shape_mixedRSInsertion]; simp

/-- **Single-step corner erasure**: erasing `maxCell` of `mixedRSRecording k ℓ (w ++ [x])` from
the shape of `mixedRSInsertion k ℓ (w ++ [x])` recovers the shape of `mixedRSInsertion k ℓ w`. -/
theorem erase_maxCell_mixedRSRecording_append_singleton (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ))
    (x : Fin k ⊕ Fin ℓ) :
    YoungDiagram.erase (mixedRSInsertion k ℓ (w ++ [x])).1.1
        ((mixedRSRecording k ℓ (w ++ [x])).maxCell
          (card_shape_mixedRSInsertion_append_pos k ℓ w x)) =
      (mixedRSInsertion k ℓ w).1.1 := by
  have h1 : (mixedRSRecording k ℓ (w ++ [x])).maxCell
      (card_shape_mixedRSInsertion_append_pos k ℓ w x) =
      mixedStepCorner k ℓ (mixedRSState k ℓ w) x := by
    have hcongr := maxCell_congr_state (mixedRSState_append_singleton k ℓ w x)
      (card_shape_mixedRSInsertion_append_pos k ℓ w x)
      (by rw [card_mixedStep]; omega)
    exact hcongr.trans (maxCell_mixedStep_recording k ℓ (mixedRSState k ℓ w) x)
  rw [h1]
  have hshape : (mixedRSInsertion k ℓ (w ++ [x])).1.1 =
      (mixedStep k ℓ (mixedRSState k ℓ w) x).1.1 :=
    congrArg (fun s : MixedRSState k ℓ ↦ s.1.1) (mixedRSState_append_singleton k ℓ w x)
  rw [hshape]
  exact erase_mixedStep k ℓ (mixedRSState k ℓ w) x

/-- **Single-step cell addition**: inserting `x` after `w` enlarges the shape of
`mixedRSInsertion k ℓ w` by adding the single corner cell `maxCell` of
`mixedRSRecording k ℓ (w ++ [x])`. -/
theorem cells_mixedRSInsertion_append_singleton (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ))
    (x : Fin k ⊕ Fin ℓ) :
    let c := (mixedRSRecording k ℓ (w ++ [x])).maxCell
      (card_shape_mixedRSInsertion_append_pos k ℓ w x)
    c ∉ (mixedRSInsertion k ℓ w).1.1 ∧
      (mixedRSInsertion k ℓ (w ++ [x])).1.1.cells =
        insert c (mixedRSInsertion k ℓ w).1.1.cells := by
  intro c
  have h1 : c = mixedStepCorner k ℓ (mixedRSState k ℓ w) x := by
    have hcongr := maxCell_congr_state (mixedRSState_append_singleton k ℓ w x)
      (card_shape_mixedRSInsertion_append_pos k ℓ w x)
      (by rw [card_mixedStep]; omega)
    exact hcongr.trans (maxCell_mixedStep_recording k ℓ (mixedRSState k ℓ w) x)
  rw [h1]
  refine ⟨mixedStepCorner_notMem k ℓ (mixedRSState k ℓ w) x, ?_⟩
  have hcells : (mixedRSInsertion k ℓ (w ++ [x])).1.1.cells =
      (mixedStep k ℓ (mixedRSState k ℓ w) x).1.1.cells :=
    congrArg (fun s : MixedRSState k ℓ ↦ s.1.1.cells) (mixedRSState_append_singleton k ℓ w x)
  rw [hcells]
  exact cells_mixedStep k ℓ (mixedRSState k ℓ w) x

/-- **Prefix shape vs recording entry characterization**: for every prefix length `m ≤ w.length`
and every cell `c` of `(mixedRSInsertion k ℓ w).1.1`, `c` belongs to the prefix shape
`(mixedRSInsertion k ℓ (w.take m)).1.1` if and only if its entry in `mixedRSRecording k ℓ w` is
strictly less than `m`. -/
theorem mem_mixedRSInsertion_take_iff (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ)) {m : ℕ}
    (hm : m ≤ w.length) (c : (mixedRSInsertion k ℓ w).1.1.cells) :
    c.1 ∈ (mixedRSInsertion k ℓ (w.take m)).1.1 ↔ (mixedRSRecording k ℓ w c).val < m := by
  induction w using List.reverseRecOn generalizing m with
  | nil =>
    have hc_bot : c.1 ∈ (⊥ : YoungDiagram).cells := (shape_mixedRSInsertion_nil k ℓ) ▸ c.2
    exact absurd hc_bot (Finset.notMem_empty _)
  | append_singleton w x ih =>
    simp only [List.length_append, List.length_singleton] at hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · have htake : (w ++ [x]).take (w.length + 1) = w ++ [x] := by simp
      rw [htake]; refine ⟨fun _ ↦ ?_, fun _ ↦ (YoungDiagram.mem_cells _).mp c.2⟩
      have hlt_card := (mixedRSRecording k ℓ (w ++ [x]) c).2
      have hcard := card_shape_mixedRSInsertion k ℓ (w ++ [x])
      rw [List.length_append, List.length_singleton] at hcard; omega
    · have hm_le : m ≤ w.length := Nat.le_of_lt_succ hlt
      rw [List.take_append_of_le_length hm_le]
      let hpos := card_shape_mixedRSInsertion_append_pos k ℓ w x
      let c_max := (mixedRSRecording k ℓ (w ++ [x])).maxCell hpos
      obtain ⟨hnot_w, hcells_eq⟩ := cells_mixedRSInsertion_append_singleton k ℓ w x
      by_cases hceq : c.1 = c_max
      · have hval_max : (mixedRSRecording k ℓ (w ++ [x]) c).val = w.length := by
          have h1 := (mixedRSRecording k ℓ (w ++ [x])).apply_maxCell hpos
          have h2 : (⟨c_max, (mixedRSRecording k ℓ (w ++ [x])).maxCell_mem hpos⟩ :
              (mixedRSInsertion k ℓ (w ++ [x])).1.1.cells) = c := Subtype.ext hceq.symm
          rw [h2] at h1
          have hcard := card_shape_mixedRSInsertion k ℓ (w ++ [x])
          rw [List.length_append, List.length_singleton] at hcard; omega
        have hnot_take : c.1 ∉ (mixedRSInsertion k ℓ (w.take m)).1.1 := by
          intro hmem_t
          have hpre := rowWord_mixedRSRecording_prefix_append k ℓ (w.take m) (w.drop m)
          rw [List.take_append_drop] at hpre
          have hrow_le : ∀ i, (mixedRSInsertion k ℓ (w.take m)).1.1.rowLen i ≤
              (mixedRSInsertion k ℓ w).1.1.rowLen i := by
            intro i
            rw [← StandardYoungTableau.count_rowWord (mixedRSRecording k ℓ (w.take m)) i,
              ← StandardYoungTableau.count_rowWord (mixedRSRecording k ℓ w) i]
            rcases hpre with ⟨rest, hrest⟩
            rw [← hrest, List.count_append]; exact Nat.le_add_right _ _
          have hmem_w : c.1 ∈ (mixedRSInsertion k ℓ w).1.1 :=
            (YoungDiagram.le_of_forall_rowLen_le hrow_le) hmem_t
          rw [hceq] at hmem_w; exact hnot_w hmem_w
        rw [hval_max]; exact ⟨fun h ↦ absurd h hnot_take, fun h ↦ absurd h (by omega)⟩
      · have hc_w_cells : c.1 ∈ (mixedRSInsertion k ℓ w).1.1.cells := by
          have hc' : c.1 ∈ insert c_max (mixedRSInsertion k ℓ w).1.1.cells := by
            rw [← hcells_eq]; exact c.2
          exact Finset.mem_of_mem_insert_of_ne hc' hceq
        have hval_rec : (mixedRSRecording k ℓ (w ++ [x]) c).val =
            (mixedRSRecording k ℓ w ⟨c.1, hc_w_cells⟩).val := by
          have hc_step : c.1 ∈ (mixedStep k ℓ (mixedRSState k ℓ w) x).1.1.cells := by
            have heq := congrArg (fun s : MixedRSState k ℓ ↦ s.1.1.cells)
              (mixedRSState_append_singleton k ℓ w x)
            exact heq ▸ c.2
          have hcongr := recording_val_congr_state (mixedRSState_append_singleton k ℓ w x)
            c.1 c.2 hc_step
          exact hcongr.trans (mixedStep_recording_apply_val_of_mem k ℓ (mixedRSState k ℓ w) x
            ⟨c.1, hc_w_cells⟩ hc_step)
        rw [hval_rec]
        exact ih hm_le ⟨c.1, hc_w_cells⟩

/-- **Exact step-recording characterization**: a cell `c` of `(mixedRSInsertion k ℓ w).1.1` has
entry `m` (`m < w.length`) in the recording tableau `mixedRSRecording k ℓ w` if and only if `c`
is the unique new cell added when passing from `w.take m` to `w.take (m + 1)`. -/
theorem mixedRSRecording_apply_val_eq_iff (k ℓ : ℕ) (w : List (Fin k ⊕ Fin ℓ)) {m : ℕ}
    (hm : m < w.length) (c : (mixedRSInsertion k ℓ w).1.1.cells) :
    (mixedRSRecording k ℓ w c).val = m ↔
      c.1 ∈ (mixedRSInsertion k ℓ (w.take (m + 1))).1.1 ∧
        c.1 ∉ (mixedRSInsertion k ℓ (w.take m)).1.1 := by
  rw [mem_mixedRSInsertion_take_iff k ℓ w (Nat.succ_le_of_lt hm) c,
    mem_mixedRSInsertion_take_iff k ℓ w hm.le c]; omega

end Papers.arxiv_2507_22528
