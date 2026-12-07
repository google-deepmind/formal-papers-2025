module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Huang, Ying Ying Ye, "Chordal signed
   graphs and signed bigraphs", arXiv:2512.14886, https://arxiv.org/abs/2512.14886. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14886.Forbidden
public import Papers.arxiv_2512_14886.ForbiddenProps
public import Papers.arxiv_2512_14886.Separators

import Papers.arxiv_2512_14886.TadpoleWitnesses
import Mathlib.Tactic.FinCases

/-!
# Tadpole Truncation, Path Prepending, and Separator Refinement

Establishes reusable structural operations on induced tadpoles and minimal separators in signed
bigraphs for Section 4.2 of Huang and Ye (`arXiv:2512.14886v3`):
- tail truncation of an induced tadpole (`truncateTadpole`, `truncateTadpoleVert`,
  `truncateTadpole_matchesTemplate`);
- prepending an induced chordless path onto the end of a tadpole (`prependTadpoleShape`,
  `prependTadpoleVert`, `prepend_path_to_tadpole`,
  `exists_tadpole_end_eq_of_containsTemplateAt_separator`);
- bipartite 3-Helly common-neighbor extraction across a minimal separator
  (`exists_common_neighbors_of_minSep`, `exists_common_neighbor_of_minSep`), proving the common
  `H₁`-neighbor property directly without assuming neighborhood comparability;
- minimal-separator refinement separating a prescribed induced `2K₂`
  (`exists_minimallySeparates_between_twoK2`), nonemptiness in connected graphs
  (`MinimallySeparates.nonempty_of_connected`), and non-separable side tadpole extraction
  (`exists_tadpole_at_separator_of_nonSeparable`).
-/

public section

namespace Papers.arxiv_2512_14886

open SimpleGraph SimpleGraph.SignedSimpleGraph

section TruncateTadpole

/-- Tadpole shape obtained from `s` by deleting its first `m` tail vertices (`m < s.len`). When
only the neck vertex remains (`s.len - m = 1`), the resulting shape is `sW1` (`isType2 = false`,
`len = 1`). -/
def truncateTadpole (s : TadpoleShape) (m : ℕ) (hm : m < s.len) : TadpoleShape where
  isType2 := if s.len - m = 1 then false else s.isType2
  len := s.len - m
  len_pos := Nat.sub_pos_of_lt hm
  type2_ge := fun h ↦ by split_ifs at h; omega

theorem truncateTadpole_len (s : TadpoleShape) (m : ℕ) (hm : m < s.len) :
    (truncateTadpole s m hm).len = s.len - m := by rfl

theorem truncateTadpole_isType2 (s : TadpoleShape) (m : ℕ) (hm : m < s.len) :
    (truncateTadpole s m hm).isType2 = if s.len - m = 1 then false else s.isType2 := by rfl

@[simp] theorem truncateTadpole_pred_len_eq_sW1 (s : TadpoleShape) :
    truncateTadpole s (s.len - 1) (Nat.sub_lt s.len_pos one_pos) = sW1 := by
  have := s.len_pos; have h1 : s.len - (s.len - 1) = 1 := by omega
  ext
  · dsimp only [truncateTadpole]; simp only [h1, ↓reduceIte]; rfl
  · exact h1

private theorem add_lt_len_of_lt_truncate (s : TadpoleShape) (m : ℕ) (hm : m < s.len)
    (j : Fin (truncateTadpole s m hm).len) : m + j.val < s.len := by
  have hj : j.val < s.len - m := j.isLt; omega

/-- Canonical vertex inclusion from `TadpoleVert (truncateTadpole s m hm)` into `TadpoleVert s`,
fixing heads `w, y, z` and mapping tail index `j` to `m + j`. -/
def truncateTadpoleVert (s : TadpoleShape) (m : ℕ) (hm : m < s.len) :
    TadpoleVert (truncateTadpole s m hm) → TadpoleVert s
  | .inl a => .inl a
  | .inr j => .inr ⟨m + j.val, add_lt_len_of_lt_truncate s m hm j⟩

@[simp] theorem truncateTadpoleVert_inl (s : TadpoleShape) (m : ℕ) (hm : m < s.len) (a : Fin 3) :
    truncateTadpoleVert s m hm (.inl a) = .inl a := by rfl
theorem truncateTadpoleVert_inr_val (s : TadpoleShape) (m : ℕ) (hm : m < s.len)
    (j : Fin (truncateTadpole s m hm).len) :
    ∃ hlt : m + j.val < s.len, truncateTadpoleVert s m hm (.inr j) = .inr ⟨m + j.val, hlt⟩ :=
  ⟨add_lt_len_of_lt_truncate s m hm j, rfl⟩
@[simp] theorem truncateTadpoleVert_w (s : TadpoleShape) (m : ℕ) (hm : m < s.len) :
    truncateTadpoleVert s m hm (tadpoleW (truncateTadpole s m hm)) = tadpoleW s := by rfl
@[simp] theorem truncateTadpoleVert_y (s : TadpoleShape) (m : ℕ) (hm : m < s.len) :
    truncateTadpoleVert s m hm (tadpoleY (truncateTadpole s m hm)) = tadpoleY s := by rfl
@[simp] theorem truncateTadpoleVert_z (s : TadpoleShape) (m : ℕ) (hm : m < s.len) :
    truncateTadpoleVert s m hm (tadpoleZ (truncateTadpole s m hm)) = tadpoleZ s := by rfl
@[simp] theorem truncateTadpoleVert_end (s : TadpoleShape) (m : ℕ) (hm : m < s.len) :
    truncateTadpoleVert s m hm (tadpoleEnd (truncateTadpole s m hm)) = .inr ⟨m, hm⟩ :=
  congrArg Sum.inr (Fin.ext (Nat.add_zero m))
@[simp] theorem truncateTadpoleVert_neck (s : TadpoleShape) (m : ℕ) (hm : m < s.len) :
    truncateTadpoleVert s m hm (tadpoleNeck (truncateTadpole s m hm)) = tadpoleNeck s :=
  congrArg Sum.inr (Fin.ext (by change m + (s.len - m - 1) = s.len - 1; omega))

/-- The truncation vertex map `truncateTadpoleVert s m hm` is injective. -/
theorem truncateTadpoleVert_injective (s : TadpoleShape) (m : ℕ) (hm : m < s.len) :
    Function.Injective (truncateTadpoleVert s m hm) := by
  rintro (a | i) (b | j) h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · cases h
  · cases h
  · have hv : m + i.val = m + j.val := congrArg Fin.val (Sum.inr.inj h)
    exact congrArg Sum.inr (Fin.ext (by omega))

private lemma truncateTadpoleVert_neg_inl_inr (s : TadpoleShape) (m : ℕ) (hm : m < s.len)
    (a : Fin 3) (j : Fin (truncateTadpole s m hm).len) :
    tadpoleNegPred (truncateTadpole s m hm) (.inl a) (.inr j) ↔
      tadpoleNegPred s (.inl a) (.inr ⟨m + j.val, add_lt_len_of_lt_truncate s m hm j⟩) := by
  rw [tadpoleNegPred_inl_inr, tadpoleNegPred_inl_inr]
  have hj : j.val < s.len - m := j.isLt
  change (j.val = s.len - m - 1 ∧ (a = 1 ∨ a = 2)) ∨
      ((if s.len - m = 1 then false else s.isType2) = true ∧ a = 0 ∧ j.val + 2 = s.len - m) ↔
    (m + j.val = s.len - 1 ∧ (a = 1 ∨ a = 2)) ∨
      (s.isType2 = true ∧ a = 0 ∧ m + j.val + 2 = s.len)
  refine ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨by omega, h2⟩)
      (fun ⟨ht, ha, h3⟩ ↦ by split_ifs at ht; exact .inr ⟨ht, ha, by omega⟩),
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨by omega, h2⟩)
      (fun ⟨ht, ha, h3⟩ ↦ by
        have hne1 : s.len - m ≠ 1 := by omega
        exact .inr ⟨by simp only [hne1, ↓reduceIte, ht], ha, by omega⟩)⟩

private lemma truncateTadpoleVert_neg_iff (s : TadpoleShape) (m : ℕ) (hm : m < s.len)
    (u v : TadpoleVert (truncateTadpole s m hm)) :
    (tadpoleTemplate (truncateTadpole s m hm)).reqNeg.Adj u v ↔
      (tadpoleTemplate s).reqNeg.Adj (truncateTadpoleVert s m hm u)
        (truncateTadpoleVert s m hm v) := by
  rcases u with a | i <;> rcases v with b | j
  · exact iff_of_false (tadpoleNegPred_inl_inl _ a b) (tadpoleNegPred_inl_inl _ a b)
  · exact truncateTadpoleVert_neg_inl_inr s m hm a j
  · refine ⟨fun h ↦ tadpoleNeg_symm s ((truncateTadpoleVert_neg_inl_inr s m hm b i).mp
        (tadpoleNeg_symm _ h)),
      fun h ↦ tadpoleNeg_symm _ ((truncateTadpoleVert_neg_inl_inr s m hm b i).mpr
        (tadpoleNeg_symm s h))⟩
  · exact iff_of_false (tadpoleNegPred_inr_inr _ i j) (tadpoleNegPred_inr_inr _ _ _)

private lemma truncateTadpoleVert_adj_iff (s : TadpoleShape) (m : ℕ) (hm : m < s.len)
    (u v : TadpoleVert (truncateTadpole s m hm)) :
    (tadpoleTemplate (truncateTadpole s m hm)).toSimpleGraph.Adj u v ↔
      (tadpoleTemplate s).toSimpleGraph.Adj (truncateTadpoleVert s m hm u)
        (truncateTadpoleVert s m hm v) := by
  rcases u with a | i <;> rcases v with b | j
  · change tadpoleAdjPred _ (.inl a) (.inl b) ↔ tadpoleAdjPred s (.inl a) (.inl b)
    rw [tadpoleAdjPred_inl_inl, tadpoleAdjPred_inl_inl]
  · change tadpoleAdjPred _ (.inl a) (.inr j) ↔ tadpoleAdjPred s (.inl a) (.inr _)
    rw [tadpoleAdjPred_inl_inr, tadpoleAdjPred_inl_inr]
    exact truncateTadpoleVert_neg_inl_inr s m hm a j
  · change tadpoleAdjPred _ (.inr i) (.inl b) ↔ tadpoleAdjPred s (.inr _) (.inl b)
    rw [tadpoleAdjPred_inr_inl, tadpoleAdjPred_inr_inl]
    exact truncateTadpoleVert_neg_iff s m hm (.inr i) (.inl b)
  · change tadpoleAdjPred _ (.inr i) (.inr j) ↔ tadpoleAdjPred s (.inr _) (.inr _)
    rw [tadpoleAdjPred_inr_inr, tadpoleAdjPred_inr_inr]; dsimp only; omega

/-- Deleting the first `m` tail vertices (`m < s.len`) from an induced tadpole in `G` yields an
induced tadpole of shape `truncateTadpole s m hm` in `G`. -/
theorem truncateTadpole_matchesTemplate {V : Type*} {G : SignedSimpleGraph V}
    {s : TadpoleShape} {φ : TadpoleVert s → V}
    (hT : G.MatchesTemplate (tadpoleTemplate s) φ) (m : ℕ) (hm : m < s.len) :
    G.MatchesTemplate (tadpoleTemplate (truncateTadpole s m hm))
      (φ ∘ truncateTadpoleVert s m hm) :=
  ⟨hT.1.comp (truncateTadpoleVert_injective s m hm),
    fun u v ↦ (truncateTadpoleVert_adj_iff s m hm u v).trans (hT.2.1 _ _),
    fun _ _ hp ↦ False.elim hp,
    fun u v hn ↦ hT.2.2.2 _ _ ((truncateTadpoleVert_neg_iff s m hm u v).mp hn)⟩

end TruncateTadpole

section PrependPathToTadpole

/-- Tadpole shape obtained by prepending `r` new tail vertices before the end of `s`. -/
def prependTadpoleShape (s : TadpoleShape) (r : ℕ) : TadpoleShape where
  isType2 := s.isType2
  len := r + s.len
  len_pos := Nat.le_add_left_of_le s.len_pos
  type2_ge := fun ht ↦ Nat.le_add_left_of_le (s.type2_ge ht)

theorem prependTadpoleShape_isType2 (s : TadpoleShape) (r : ℕ) :
    (prependTadpoleShape s r).isType2 = s.isType2 := by rfl
theorem prependTadpoleShape_len (s : TadpoleShape) (r : ℕ) :
    (prependTadpoleShape s r).len = r + s.len := by rfl

private theorem sub_lt_len_of_lt_prepend (s : TadpoleShape) {r : ℕ}
    (k : Fin (prependTadpoleShape s r).len) (hk : ¬ k.val < r) : k.val - r < s.len := by
  have hklt : k.val < r + s.len := k.isLt; omega

/-- Vertex map for `prependTadpoleShape s r` placing `p 0, …, p (r - 1)` before the tail of `φ`. -/
def prependTadpoleVert {V : Type*} (s : TadpoleShape) {r : ℕ}
    (p : Fin r → V) (φ : TadpoleVert s → V) : TadpoleVert (prependTadpoleShape s r) → V
  | .inl a => φ (.inl a)
  | .inr k => if hk : k.val < r then p ⟨k.val, hk⟩
    else φ (.inr ⟨k.val - r, sub_lt_len_of_lt_prepend s k hk⟩)

@[simp] theorem prependTadpoleVert_inl {V : Type*} (s : TadpoleShape) {r : ℕ}
    (p : Fin r → V) (φ : TadpoleVert s → V) (a : Fin 3) :
    prependTadpoleVert s p φ (.inl a) = φ (.inl a) := by rfl
@[simp] theorem prependTadpoleVert_w {V : Type*} (s : TadpoleShape) {r : ℕ}
    (p : Fin r → V) (φ : TadpoleVert s → V) :
    prependTadpoleVert s p φ (tadpoleW (prependTadpoleShape s r)) = φ (tadpoleW s) := by rfl
@[simp] theorem prependTadpoleVert_y {V : Type*} (s : TadpoleShape) {r : ℕ}
    (p : Fin r → V) (φ : TadpoleVert s → V) :
    prependTadpoleVert s p φ (tadpoleY (prependTadpoleShape s r)) = φ (tadpoleY s) := by rfl
@[simp] theorem prependTadpoleVert_z {V : Type*} (s : TadpoleShape) {r : ℕ}
    (p : Fin r → V) (φ : TadpoleVert s → V) :
    prependTadpoleVert s p φ (tadpoleZ (prependTadpoleShape s r)) = φ (tadpoleZ s) := by rfl

theorem prependTadpoleVert_inr_lt {V : Type*} (s : TadpoleShape) {r : ℕ} (p : Fin r → V)
    (φ : TadpoleVert s → V) (k : Fin (prependTadpoleShape s r).len) (hk : k.val < r) :
    prependTadpoleVert s p φ (.inr k) = p ⟨k.val, hk⟩ := by
  simp only [prependTadpoleVert, hk, ↓reduceDIte]

theorem prependTadpoleVert_inr_ge {V : Type*} (s : TadpoleShape) {r : ℕ} (p : Fin r → V)
    (φ : TadpoleVert s → V) (k : Fin (prependTadpoleShape s r).len) (hk : r ≤ k.val)
    (hlt : k.val - r < s.len) :
    prependTadpoleVert s p φ (.inr k) = φ (.inr ⟨k.val - r, hlt⟩) := by
  simp only [prependTadpoleVert, Nat.not_lt.mpr hk, ↓reduceDIte]

/-- When `0 < r`, the end of the prepended tadpole maps to `p ⟨0, hr⟩`. -/
theorem prependTadpoleVert_end_of_pos {V : Type*} (s : TadpoleShape) {r : ℕ} (hr : 0 < r)
    (p : Fin r → V) (φ : TadpoleVert s → V) :
    prependTadpoleVert s p φ (tadpoleEnd (prependTadpoleShape s r)) = p ⟨0, hr⟩ := by
  rw [tadpoleEnd_def, prependTadpoleVert_inr_lt s p φ _ hr]

@[simp] theorem prependTadpoleVert_neck {V : Type*} (s : TadpoleShape) {r : ℕ}
    (p : Fin r → V) (φ : TadpoleVert s → V) :
    prependTadpoleVert s p φ (tadpoleNeck (prependTadpoleShape s r)) = φ (tadpoleNeck s) := by
  have := s.len_pos
  rw [tadpoleNeck_def, prependTadpoleVert_inr_ge s p φ _
    (by change r ≤ r + s.len - 1; omega) (by change r + s.len - 1 - r < s.len; omega),
    tadpoleNeck_def]
  exact congrArg (φ ∘ Sum.inr) (Fin.ext (by change r + s.len - 1 - r = s.len - 1; omega))

/-- Range characterization of `prependTadpoleVert s p φ`. -/
theorem mem_range_prependTadpoleVert {V : Type*} (s : TadpoleShape) {r : ℕ}
    (p : Fin r → V) (φ : TadpoleVert s → V) (v : V) :
    v ∈ Set.range (prependTadpoleVert s p φ) ↔ v ∈ Set.range p ∨ v ∈ Set.range φ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a | k, rfl⟩
    · exact .inr ⟨.inl a, rfl⟩
    · by_cases hk : k.val < r
      · rw [prependTadpoleVert_inr_lt s p φ k hk]; exact .inl ⟨⟨k.val, hk⟩, rfl⟩
      · have hlt : k.val - r < s.len := by have : k.val < r + s.len := k.isLt; omega
        rw [prependTadpoleVert_inr_ge s p φ k (by omega) hlt]; exact .inr ⟨_, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨a | j, rfl⟩)
    · have hk : i.val < (prependTadpoleShape s r).len := by
        change i.val < r + s.len; have := i.isLt; omega
      exact ⟨.inr ⟨i.val, hk⟩, prependTadpoleVert_inr_lt s p φ ⟨i.val, hk⟩ i.isLt⟩
    · exact ⟨.inl a, rfl⟩
    · have hk : r + j.val < (prependTadpoleShape s r).len := by
        change r + j.val < r + s.len; have := j.isLt; omega
      refine ⟨.inr ⟨r + j.val, hk⟩, ?_⟩
      rw [prependTadpoleVert_inr_ge s p φ ⟨r + j.val, hk⟩ (by dsimp; omega)
        (by dsimp; have := j.isLt; omega)]
      exact congrArg (φ ∘ Sum.inr) (Fin.ext (by dsimp; omega))

/-- Prepending a vertex-disjoint chordless path `p 0 — p 1 — … — p (r - 1)` (`0 < r`) whose only
edge to `φ` joins `p (r - 1)` to `φ (tadpoleEnd s)` produces an induced tadpole of shape
`prependTadpoleShape s r` with end `p 0`. -/
theorem prepend_path_to_tadpole {V : Type*} {G : SignedSimpleGraph V}
    {s : TadpoleShape} {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    {r : ℕ} (hr : 0 < r) (p : Fin r → V) (hinj : Function.Injective p)
    (hdisj : ∀ (i : Fin r) (w : TadpoleVert s), p i ≠ φ w)
    (hstep : ∀ (i : Fin r) (hi : i.val + 1 < r), G.Adj (p i) (p ⟨i.val + 1, hi⟩))
    (hchord : ∀ i j : Fin r, i.val + 1 < j.val → ¬ G.Adj (p i) (p j))
    (hlink : G.Adj (p ⟨r - 1, Nat.sub_lt hr one_pos⟩) (φ (tadpoleEnd s)))
    (hno_cross : ∀ (i : Fin r) (w : TadpoleVert s),
      ¬ (i.val = r - 1 ∧ w = tadpoleEnd s) → ¬ G.Adj (p i) (φ w)) :
    G.MatchesTemplate (tadpoleTemplate (prependTadpoleShape s r)) (prependTadpoleVert s p φ) := by
  let s' := prependTadpoleShape s r; let ψ := prependTadpoleVert s p φ
  have hlen_pos := s.len_pos
  have hsub_lt : ∀ (k : Fin s'.len), ¬ k.val < r → k.val - r < s.len :=
    fun k hk ↦ sub_lt_len_of_lt_prepend s k hk
  have inl_ne_inr : ∀ (a : Fin 3) (j : Fin s'.len), ψ (.inl a) ≠ ψ (.inr j) := by
    intro a j heq; dsimp only [ψ] at heq
    by_cases hj : j.val < r
    · rw [prependTadpoleVert_inl, prependTadpoleVert_inr_lt s p φ j hj] at heq
      exact hdisj _ _ heq.symm
    · rw [prependTadpoleVert_inl, prependTadpoleVert_inr_ge s p φ j (by omega)
        (hsub_lt j hj)] at heq; cases hT.1 heq
  have hinj_ψ : Function.Injective ψ := by
    rintro (a | i) (b | j) heq
    · exact congrArg Sum.inl (Sum.inl.inj (hT.1 heq))
    · exact absurd heq (inl_ne_inr a j)
    · exact absurd heq.symm (inl_ne_inr b i)
    · dsimp only [ψ] at heq; by_cases hi : i.val < r <;> by_cases hj : j.val < r
      · rw [prependTadpoleVert_inr_lt s p φ i hi, prependTadpoleVert_inr_lt s p φ j hj] at heq
        exact congrArg Sum.inr (Fin.ext (congrArg (Fin.val (n := r)) (hinj heq)))
      · rw [prependTadpoleVert_inr_lt s p φ i hi,
          prependTadpoleVert_inr_ge s p φ j (by omega) (hsub_lt j hj)] at heq
        exact absurd heq (hdisj _ _)
      · rw [prependTadpoleVert_inr_ge s p φ i (by omega) (hsub_lt i hi),
          prependTadpoleVert_inr_lt s p φ j hj] at heq
        exact absurd heq.symm (hdisj _ _)
      · rw [prependTadpoleVert_inr_ge s p φ i (by omega) (hsub_lt i hi),
          prependTadpoleVert_inr_ge s p φ j (by omega) (hsub_lt j hj)] at heq
        have hv : i.val - r = j.val - r := congrArg Fin.val (Sum.inr.inj (hT.1 heq))
        exact congrArg Sum.inr (Fin.ext (by omega))
  have hp_adj : ∀ i j : Fin r, G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    intro i j; refine ⟨fun hadj ↦ ?_, ?_⟩
    · rcases lt_trichotomy i.val j.val with hij | hij | hji
      · exact if h1 : i.val + 1 = j.val then .inl h1 else absurd hadj (hchord i j (by omega))
      · exact absurd (congrArg p (Fin.ext hij)) hadj.ne
      · exact if h1 : j.val + 1 = i.val then .inr h1 else absurd hadj.symm (hchord j i (by omega))
    · rintro (h1 | h1)
      · rw [show j = ⟨i.val + 1, by rw [h1]; exact j.isLt⟩ from Fin.ext h1.symm]; exact hstep i _
      · rw [show i = ⟨j.val + 1, by rw [h1]; exact i.isLt⟩ from Fin.ext h1.symm]
        exact (hstep j _).symm
  have hneg_inl_inr : ∀ (a : Fin 3) (k : Fin s'.len),
      (tadpoleTemplate s').reqNeg.Adj (.inl a) (.inr k) → G.NegAdj (ψ (.inl a)) (ψ (.inr k)) := by
    intro a k hn; rw [tadpoleTemplate_reqNeg, tadpoleNegPred_inl_inr] at hn
    have hk_ge : r ≤ k.val := by
      rcases hn with ⟨h1, _⟩ | ⟨ht, _, h2⟩
      · change k.val = r + s.len - 1 at h1; omega
      · have := s.type2_ge ht; change k.val + 2 = r + s.len at h2; omega
    have hlt : k.val - r < s.len := by have : k.val < r + s.len := k.isLt; omega
    change G.NegAdj (φ (.inl a)) (prependTadpoleVert s p φ (.inr k))
    rw [prependTadpoleVert_inr_ge s p φ k hk_ge hlt]; apply hT.2.2.2 (.inl a) _
    rw [tadpoleTemplate_reqNeg, tadpoleNegPred_inl_inr]
    rcases hn with ⟨h1, ha⟩ | ⟨ht, rfl, h2⟩
    · change k.val = r + s.len - 1 at h1; exact .inl ⟨by dsimp; omega, ha⟩
    · have := s.type2_ge ht; change s.isType2 = true at ht; change k.val + 2 = r + s.len at h2
      exact .inr ⟨ht, rfl, by dsimp; omega⟩
  have hadj_inl_inr : ∀ (a : Fin 3) (k : Fin s'.len),
      (tadpoleTemplate s').toSimpleGraph.Adj (.inl a) (.inr k) ↔
        G.Adj (ψ (.inl a)) (ψ (.inr k)) := by
    intro a k; refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
    · rw [tadpoleTemplate_adj, tadpoleAdjPred_inl_inr, ← tadpoleTemplate_reqNeg] at hadj
      exact (hneg_inl_inr a k hadj).adj
    · change G.Adj (φ (.inl a)) (prependTadpoleVert s p φ (.inr k)) at hadj
      by_cases hk : k.val < r
      · rw [prependTadpoleVert_inr_lt s p φ k hk] at hadj
        exact absurd hadj.symm (hno_cross ⟨k.val, hk⟩ (.inl a) (by simp [tadpoleEnd_def]))
      · rw [prependTadpoleVert_inr_ge s p φ k (by omega) (hsub_lt k hk)] at hadj
        have ht := (hT.2.1 (.inl a) _).mpr hadj
        rw [tadpoleTemplate_adj, tadpoleAdjPred_inl_inr, tadpoleNegPred_inl_inr] at ht ⊢
        rcases ht with ⟨h1, ha⟩ | ⟨ht2, rfl, h2⟩
        · dsimp only at h1; exact .inl ⟨by change k.val = r + s.len - 1; omega, ha⟩
        · dsimp only at h2; exact .inr ⟨ht2, rfl, by change k.val + 2 = r + s.len; omega⟩
  refine ⟨hinj_ψ, fun u v ↦ ?_, fun _ _ hp ↦ False.elim hp, fun u v hn ↦ ?_⟩
  · rcases u with a | i <;> rcases v with b | j
    · rw [tadpoleTemplate_adj, tadpoleAdjPred_inl_inl, ← tadpoleAdjPred_inl_inl s,
        ← tadpoleTemplate_adj]; exact hT.2.1 (.inl a) (.inl b)
    · exact hadj_inl_inr a j
    · rw [SimpleGraph.adj_comm, G.adj_comm]; exact hadj_inl_inr b i
    · have hcross : ∀ (i j : Fin s'.len) (hi : i.val < r) (hj : ¬ j.val < r),
          (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔
            G.Adj (p ⟨i.val, hi⟩) (φ (.inr ⟨j.val - r, hsub_lt j hj⟩)) := by
        intro i j hi hj; refine ⟨fun h ↦ ?_, fun hadj ↦ ?_⟩
        · rcases h with h1 | h1
          · have hi_eq : (⟨i.val, hi⟩ : Fin r) = ⟨r - 1, Nat.sub_lt hr one_pos⟩ :=
              Fin.ext (by dsimp; omega)
            have hj_eq : (Sum.inr ⟨j.val - r, hsub_lt j hj⟩ : TadpoleVert s) = tadpoleEnd s := by
              rw [tadpoleEnd_def]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
            rw [hi_eq, hj_eq]; exact hlink
          · omega
        · by_cases hlast : i.val = r - 1 ∧
              (Sum.inr ⟨j.val - r, hsub_lt j hj⟩ : TadpoleVert s) = tadpoleEnd s
          · rw [tadpoleEnd_def] at hlast
            have hj0 := congrArg Fin.val (Sum.inr.inj hlast.2); dsimp at hj0; exact .inl (by omega)
          · exact absurd hadj (hno_cross ⟨i.val, hi⟩ _ hlast)
      rw [tadpoleTemplate_adj, tadpoleAdjPred_inr_inr]
      by_cases hi : i.val < r <;> by_cases hj : j.val < r
      · rw [prependTadpoleVert_inr_lt s p φ i hi, prependTadpoleVert_inr_lt s p φ j hj, hp_adj]
      · rw [prependTadpoleVert_inr_lt s p φ i hi,
          prependTadpoleVert_inr_ge s p φ j (by omega) (hsub_lt j hj)]; exact hcross i j hi hj
      · rw [prependTadpoleVert_inr_ge s p φ i (by omega) (hsub_lt i hi),
          prependTadpoleVert_inr_lt s p φ j hj, or_comm, G.adj_comm]; exact hcross j i hj hi
      · rw [prependTadpoleVert_inr_ge s p φ i (by omega) (hsub_lt i hi),
          prependTadpoleVert_inr_ge s p φ j (by omega) (hsub_lt j hj), ← hT.2.1,
          tadpoleTemplate_adj, tadpoleAdjPred_inr_inr]; dsimp only; omega
  · rcases u with a | i <;> rcases v with b | j
    exacts [False.elim (tadpoleNegPred_inl_inl _ a b hn), hneg_inl_inr a j hn,
      (hneg_inl_inr b i hn.symm).symm, False.elim (tadpoleNegPred_inr_inr _ i j hn)]

/-- If `S` minimally separates `H₁` and `H₂` in `G` and `G.induce (H₂ ∪ S)` contains an induced
tadpole intersecting `S` solely at its end, then for every vertex `a ∈ H₁`, prepending a shortest
path in `H₁` from `a` to `N_G(end) ∩ H₁` yields an induced tadpole in `G` whose end is `a`. -/
theorem exists_tadpole_end_eq_of_containsTemplateAt_separator {V : Type*} {G : SignedSimpleGraph V}
    {S H₁ H₂ : Set V} (hsep : MinimallySeparates G S H₁ H₂) {s : TadpoleShape}
    (hT₂ : ContainsTemplateAt (G.induce (H₂ ∪ S)) (tadpoleTemplate s)
      (Subtype.val ⁻¹' S) {tadpoleEnd s})
    {a : V} (ha : a ∈ H₁) :
    ∃ (s' : TadpoleShape) (φ' : TadpoleVert s' → V),
      G.MatchesTemplate (tadpoleTemplate s') φ' ∧ φ' (tadpoleEnd s') = a := by
  classical
  obtain ⟨φ₂, hmatch₂, hS₂⟩ := hT₂
  let ψ : TadpoleVert s → V := fun w ↦ (φ₂ w).1
  have hT : G.MatchesTemplate (tadpoleTemplate s) ψ :=
    ⟨fun u v h ↦ hmatch₂.1 (Subtype.ext h), hmatch₂.2.1, hmatch₂.2.2.1, hmatch₂.2.2.2⟩
  have hxS : ψ (tadpoleEnd s) ∈ S := (hS₂ (tadpoleEnd s)).mpr rfl
  have hψ_H₂ : ∀ {w : TadpoleVert s}, w ≠ tadpoleEnd s → ψ w ∈ H₂ :=
    fun hw ↦ (φ₂ _).2.resolve_right fun hs ↦ hw ((hS₂ _).mp hs)
  obtain ⟨z₀, hz₀H₁, hxz₀⟩ := (hsep.adj_of_mem hxS).1
  let P : ℕ → Prop := fun n ↦
    ∃ (z : H₁) (q : (G.toSimpleGraph.induce H₁).Walk ⟨a, ha⟩ z),
      G.Adj z.1 (ψ (tadpoleEnd s)) ∧ q.length = n
  have hex : ∃ n, P n :=
    let ⟨q₀⟩ := hsep.connected_left.preconnected ⟨a, ha⟩ ⟨z₀, hz₀H₁⟩
    ⟨q₀.length, ⟨z₀, hz₀H₁⟩, q₀, hxz₀.symm, rfl⟩
  obtain ⟨z, q, hzx, hqlen⟩ := Nat.find_spec hex
  have hmin : ∀ {z' : H₁} (q' : (G.toSimpleGraph.induce H₁).Walk ⟨a, ha⟩ z'),
      G.Adj z'.1 (ψ (tadpoleEnd s)) → q.length ≤ q'.length :=
    fun q' hz' ↦ hqlen ▸ Nat.find_min' hex ⟨_, q', hz', rfl⟩
  let r := q.length + 1
  have hr : 0 < r := Nat.succ_pos _
  let p : Fin r → V := fun i ↦ (q.getVert i.val).1
  have hp_H₁ : ∀ i : Fin r, p i ∈ H₁ := fun i ↦ (q.getVert i.val).2
  have hinj_p : Function.Injective p := by
    intro i j hij; by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne)
        (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
    have hveq : q.getVert i.val = q.getVert j.val := Subtype.ext hij
    have hle := hmin ((q.take i.val).append ((q.drop j.val).copy hveq.symm rfl)) hzx
    rw [Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length,
      Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)] at hle
    have := j.isLt; omega
  have hdisj : ∀ (i : Fin r) (w : TadpoleVert s), p i ≠ ψ w := fun i w heq ↦
    if hw : w = tadpoleEnd s then hsep.notMem_S_of_mem_H1 (hp_H₁ i) (heq ▸ hw ▸ hxS)
    else Set.disjoint_left.mp hsep.disjoint (hp_H₁ i) (heq ▸ hψ_H₂ hw)
  have hstep : ∀ (i : Fin r) (hi : i.val + 1 < r), G.Adj (p i) (p ⟨i.val + 1, hi⟩) :=
    fun i hi ↦ q.adj_getVert_succ (Nat.lt_of_succ_lt_succ hi)
  have hchord : ∀ i j : Fin r, i.val + 1 < j.val → ¬ G.Adj (p i) (p j) := by
    intro i j hij hadj
    have hjle : j.val ≤ q.length := Nat.le_of_lt_succ j.isLt
    have hle := hmin (((q.take i.val).concat (show (G.toSimpleGraph.induce H₁).Adj
      (q.getVert i.val) (q.getVert j.val) from hadj)).append (q.drop j.val)) hzx
    rw [Walk.length_append, Walk.length_concat, Walk.take_length, Walk.drop_length,
      Nat.min_eq_left (by omega)] at hle
    omega
  have hlink : G.Adj (p ⟨r - 1, Nat.sub_lt hr one_pos⟩) (ψ (tadpoleEnd s)) := by
    change G.Adj (q.getVert q.length).1 (ψ (tadpoleEnd s)); rw [Walk.getVert_length]; exact hzx
  have hno_cross : ∀ (i : Fin r) (w : TadpoleVert s),
      ¬ (i.val = r - 1 ∧ w = tadpoleEnd s) → ¬ G.Adj (p i) (ψ w) := by
    intro i w hnot hadj
    by_cases hw : w = tadpoleEnd s
    · subst hw
      have hi_lt : i.val < q.length := by
        have := i.isLt; simp only [not_and, not_true_eq_false, imp_false] at hnot; omega
      have hle := hmin (q.take i.val) hadj
      rw [Walk.take_length, Nat.min_eq_left hi_lt.le] at hle; omega
    · exact hsep.not_adj_between (hp_H₁ i) (hψ_H₂ hw) hadj
  refine ⟨prependTadpoleShape s r, prependTadpoleVert s p ψ,
    prepend_path_to_tadpole hT hr p hinj_p hdisj hstep hchord hlink hno_cross, ?_⟩
  rw [prependTadpoleVert_end_of_pos s hr p ψ]
  change (q.getVert 0).1 = a; rw [Walk.getVert_zero]

end PrependPathToTadpole

section CommonNeighbors

private lemma exists_common_neighbor_in_part {V : Type*} [Finite V]
    {G : SignedSimpleGraph V} {X Y S H₁ H₂ : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (hsep : MinimallySeparates G S H₁ H₂)
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k))
    (hD : ¬ G.ContainsTemplate D) :
    ∃ u ∈ H₁ ∩ Y, ∀ s ∈ S ∩ X, G.Adj u s := by
  classical
  have := Fintype.ofFinite V
  by_cases hSX : (S ∩ X).Nonempty
  · obtain ⟨_, hcommon⟩ := minimallySeparates_positiveBiclique_and_commonNeighbor hXY hsep hC hD
    suffices hfin : ∀ (n : ℕ) (T : Finset V),
        T.card = n → T.Nonempty → (T : Set V) ⊆ S ∩ X → ∃ u ∈ H₁ ∩ Y, ∀ s ∈ T, G.Adj u s by
      let T₀ : Finset V := (S ∩ X).toFinset
      obtain ⟨x, hx⟩ := hSX
      obtain ⟨u, hu, hall⟩ := hfin T₀.card T₀ rfl ⟨x, Set.mem_toFinset.mpr hx⟩ (by simp [T₀])
      exact ⟨u, hu, fun s hs ↦ hall s (Set.mem_toFinset.mpr hs)⟩
    intro n; induction n with
    | zero => exact fun _ hcard hne _ ↦ absurd hcard (Finset.Nonempty.card_pos hne).ne'
    | succ m ih =>
      intro T hcard hne hsub
      rcases eq_or_ne m 0 with rfl | hm0
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
        have ha := hsub (Finset.mem_singleton_self a)
        obtain ⟨u, huH₁, hau⟩ := (hsep.adj_of_mem ha.1).1
        exact ⟨u, ⟨huH₁, hXY.mem_of_mem_adj ha.2 hau⟩,
          fun s hs ↦ (Finset.mem_singleton.mp hs) ▸ hau.symm⟩
      · rcases eq_or_ne m 1 with rfl | hm1
        · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
          have ha := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self a {b}))
          have hb := hsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self b)))
          obtain ⟨⟨u, huH₁, hau, hbu⟩, _⟩ := hcommon a ha.1 b hb.1 hab (.inl ⟨ha.2, hb.2⟩)
          refine ⟨u, ⟨huH₁, hXY.mem_of_mem_adj ha.2 hau⟩, fun s hs ↦ ?_⟩
          rcases Finset.mem_insert.mp hs with rfl | hs'
          exacts [hau.symm, (Finset.mem_singleton.mp hs') ▸ hbu.symm]
        · obtain ⟨a, haT⟩ := hne
          have hcard1 : (T.erase a).card = m := by rw [Finset.card_erase_of_mem haT, hcard]; rfl
          obtain ⟨b, hb1⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase a).card)
          have hbT : b ∈ T := Finset.erase_subset a T hb1
          have hba : b ≠ a := (Finset.mem_erase.mp hb1).1
          have hcard2 : ((T.erase a).erase b).card = m - 1 := by
            rw [Finset.card_erase_of_mem hb1, hcard1]
          obtain ⟨c, hc2⟩ := Finset.card_pos.mp (by omega : 0 < ((T.erase a).erase b).card)
          have hcb : c ≠ b := (Finset.mem_erase.mp hc2).1
          have hc1 : c ∈ T.erase a := Finset.erase_subset b _ hc2
          have hca : c ≠ a := (Finset.mem_erase.mp hc1).1
          have hcT : c ∈ T := Finset.erase_subset a T hc1
          obtain ⟨ua, hua, hua_all⟩ := ih (T.erase a) hcard1 ⟨b, hb1⟩
            ((Finset.coe_subset.mpr (Finset.erase_subset a T)).trans hsub)
          obtain ⟨ub, hub, hub_all⟩ := ih (T.erase b)
            (by rw [Finset.card_erase_of_mem hbT, hcard]; rfl)
            ⟨a, Finset.mem_erase.mpr ⟨hba.symm, haT⟩⟩
            ((Finset.coe_subset.mpr (Finset.erase_subset b T)).trans hsub)
          obtain ⟨uc, huc, huc_all⟩ := ih (T.erase c)
            (by rw [Finset.card_erase_of_mem hcT, hcard]; rfl)
            ⟨a, Finset.mem_erase.mpr ⟨hca.symm, haT⟩⟩
            ((Finset.coe_subset.mpr (Finset.erase_subset c T)).trans hsub)
          by_cases ha_adj : G.Adj ua a
          · exact ⟨ua, hua, fun s hs ↦ if hsa : s = a then hsa ▸ ha_adj
              else hua_all s (Finset.mem_erase.mpr ⟨hsa, hs⟩)⟩
          · by_cases hb_adj : G.Adj ub b
            · exact ⟨ub, hub, fun s hs ↦ if hsb : s = b then hsb ▸ hb_adj
                else hub_all s (Finset.mem_erase.mpr ⟨hsb, hs⟩)⟩
            · by_cases hc_adj : G.Adj uc c
              · exact ⟨uc, huc, fun s hs ↦ if hsc : s = c then hsc ▸ hc_adj
                  else huc_all s (Finset.mem_erase.mpr ⟨hsc, hs⟩)⟩
              · exfalso
                have hadj_ua_b := hua_all b hb1; have hadj_ua_c := hua_all c hc1
                have hadj_ub_a := hub_all a (Finset.mem_erase.mpr ⟨hba.symm, haT⟩)
                have hadj_ub_c := hub_all c (Finset.mem_erase.mpr ⟨hcb, hcT⟩)
                have hadj_uc_a := huc_all a (Finset.mem_erase.mpr ⟨hca.symm, haT⟩)
                have hadj_uc_b := huc_all b (Finset.mem_erase.mpr ⟨hcb.symm, hbT⟩)
                have haX := (hsub haT).2; have hbX := (hsub hbT).2; have hcX := (hsub hcT).2
                have ne_ua_ub : ua ≠ ub := fun h ↦ hb_adj (h ▸ hadj_ua_b)
                have ne_ua_uc : ua ≠ uc := fun h ↦ hc_adj (h ▸ hadj_ua_c)
                have ne_ub_uc : ub ≠ uc := fun h ↦ hc_adj (h ▸ hadj_ub_c)
                have nXX : ∀ {x₁ x₂ : V}, x₁ ∈ X → x₂ ∈ X → ¬ G.Adj x₁ x₂ := fun hx₁ hx₂ h ↦
                  Set.disjoint_left.mp hXY.disjoint hx₂ (hXY.mem_of_mem_adj hx₁ h)
                have nYY : ∀ {y₁ y₂ : V}, y₁ ∈ Y → y₂ ∈ Y → ¬ G.Adj y₁ y₂ := fun hy₁ hy₂ h ↦
                  Set.disjoint_left.mp hXY.disjoint (hXY.mem_of_mem_adj' hy₁ h.symm) hy₂
                let f : Fin (2 * 3) → V := ![a, ub, c, ua, b, uc]
                have hfX : ∀ i : Fin 6, i.val % 2 = 0 → f i ∈ X := fun i hi ↦ by
                  fin_cases i <;> dsimp [f] at hi ⊢
                  exacts [haX, absurd hi (by decide), hcX, absurd hi (by decide),
                    hbX, absurd hi (by decide)]
                have hfY : ∀ i : Fin 6, i.val % 2 = 1 → f i ∈ Y := fun i hi ↦ by
                  fin_cases i <;> dsimp [f] at hi ⊢
                  exacts [absurd hi (by decide), hub.2, absurd hi (by decide), hua.2,
                    absurd hi (by decide), huc.2]
                refine hC 3 (by decide) (containsTemplate_C2k_of_nat_adj (by decide) f ?_ ?_ ?_)
                · intro i j hij
                  if heq_ij : i = j then exact heq_ij
                  else if hp : i.val % 2 = j.val % 2 then
                    fin_cases i <;> fin_cases j <;>
                      (try (exfalso; revert heq_ij hp; decide)) <;> dsimp [f] at hij
                    exacts [absurd hij hca.symm, absurd hij hba.symm, absurd hij ne_ua_ub.symm,
                      absurd hij ne_ub_uc, absurd hij hca, absurd hij hcb,
                      absurd hij ne_ua_ub, absurd hij ne_ua_uc, absurd hij hba,
                      absurd hij hcb.symm, absurd hij ne_ub_uc.symm, absurd hij ne_ua_uc.symm]
                  else
                    rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1
                    · exact absurd (hij ▸ hfX i hi0)
                        (Set.disjoint_right.mp hXY.disjoint (hfY j (by omega)))
                    · exact absurd (hij ▸ hfY i hi1)
                        (Set.disjoint_left.mp hXY.disjoint (hfX j (by omega)))
                · intro i; fin_cases i <;> dsimp [f]
                  exacts [hadj_ub_a.symm, hadj_ub_c, hadj_ua_c.symm,
                    hadj_ua_b, hadj_uc_b.symm, hadj_uc_a]
                · intro i j hij hne hclose
                  fin_cases i <;> fin_cases j <;>
                    (try (exfalso; revert hij hne hclose; decide)) <;> dsimp [f]
                  exacts [nXX haX hcX, fun h ↦ ha_adj h.symm, nXX haX hbX,
                    nYY hub.2 hua.2, hb_adj, nYY hub.2 huc.2,
                    nXX hcX hbX, fun h ↦ hc_adj h.symm, nYY hua.2 huc.2]
  · rw [Set.not_nonempty_iff_eq_empty] at hSX
    obtain ⟨e, he⟩ := hsep.nontrivial_left
    induction e using Sym2.ind with | _ a b =>
      rcases hXY.mem_of_adj he with ⟨_, hbY⟩ | ⟨haY, _⟩
      exacts [⟨b.1, ⟨b.2, hbY⟩, fun s hs ↦ False.elim (Set.notMem_empty s (hSX ▸ hs))⟩,
        ⟨a.1, ⟨a.2, haY⟩, fun s hs ↦ False.elim (Set.notMem_empty s (hSX ▸ hs))⟩]

/-- **Bipartite 3-Helly Common-Neighbor Theorem**: if `S` minimally separates `H₁` and `H₂` in a
finite `{C_{2k} (k ≥ 3), D}`-free signed bigraph `G` with bipartition `(X, Y)`, then there exist
`u ∈ H₁ ∩ Y` adjacent to every vertex of `S ∩ X` and `v ∈ H₁ ∩ X` adjacent to every vertex of
`S ∩ Y`. -/
theorem exists_common_neighbors_of_minSep {V : Type*} [Finite V]
    {G : SignedSimpleGraph V} {X Y S H₁ H₂ : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (hsep : MinimallySeparates G S H₁ H₂)
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k)) (hD : ¬ G.ContainsTemplate D) :
    ∃ u ∈ H₁ ∩ Y, ∃ v ∈ H₁ ∩ X, (∀ s ∈ S ∩ X, G.Adj u s) ∧ (∀ s ∈ S ∩ Y, G.Adj v s) :=
  let ⟨u, hu, huS⟩ := exists_common_neighbor_in_part hXY hsep hC hD
  let ⟨v, hv, hvS⟩ := exists_common_neighbor_in_part hXY.symm hsep hC hD
  ⟨u, hu, v, hv, huS, hvS⟩

/-- Disjunctive corollary of `exists_common_neighbors_of_minSep`: either `H₁` contains an edge
`u — v` when `S` meets at most one part, or both `S ∩ X` and `S ∩ Y` are nonempty and admit common
neighbors `u ∈ H₁ ∩ Y` and `v ∈ H₁ ∩ X`. -/
theorem exists_common_neighbor_of_minSep {V : Type*} [Finite V]
    {G : SignedSimpleGraph V} {X Y S H₁ H₂ : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (hsep : MinimallySeparates G S H₁ H₂)
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k)) (hD : ¬ G.ContainsTemplate D) :
    ∃ u ∈ H₁ ∩ Y, ∃ v ∈ H₁ ∩ X, G.Adj u v ∨ ((S ∩ X).Nonempty ∧ (S ∩ Y).Nonempty) ∧
      (∀ s ∈ S ∩ X, G.Adj u s) ∧ (∀ s ∈ S ∩ Y, G.Adj v s) := by
  by_cases hboth : (S ∩ X).Nonempty ∧ (S ∩ Y).Nonempty
  · obtain ⟨u, hu, v, hv, huS, hvS⟩ := exists_common_neighbors_of_minSep hXY hsep hC hD
    exact ⟨u, hu, v, hv, .inr ⟨hboth, huS, hvS⟩⟩
  · obtain ⟨e, he⟩ := hsep.nontrivial_left
    induction e using Sym2.ind with | _ a b =>
      rcases hXY.mem_of_adj he with ⟨haX, hbY⟩ | ⟨haY, hbX⟩
      exacts [⟨b.1, ⟨b.2, hbY⟩, a.1, ⟨a.2, haX⟩, .inl he.symm⟩,
        ⟨a.1, ⟨a.2, haY⟩, b.1, ⟨b.2, hbX⟩, .inl he⟩]

end CommonNeighbors

section SeparatorRefinement

private lemma reachSet_conn_closed {V : Type*} (G : SimpleGraph V) (T : Set V) (w₀ : T) :
    let C : Set V := {v | ∃ hv : v ∈ T, (G.induce T).Reachable w₀ ⟨v, hv⟩}
    (G.induce C).Connected ∧ (∀ ⦃u⦄, u ∈ C → ∀ ⦃v⦄, v ∈ T \ C → ¬ G.Adj u v) := by
  intro C
  have hw₀C : w₀.1 ∈ C := ⟨w₀.2, .refl w₀⟩
  have hlift : ∀ {a b : T} (p : (G.induce T).Walk a b) (ha : a.1 ∈ C),
      ∃ hb : b.1 ∈ C, (G.induce C).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b p; induction p with
    | nil => exact fun ha ↦ ⟨ha, .refl _⟩
    | @cons a c _ hac _ ih =>
      intro ha; have hcC : c.1 ∈ C := ⟨c.2, ha.2.trans (Adj.reachable hac)⟩
      obtain ⟨hbC, hcb⟩ := ih hcC
      exact ⟨hbC, (Adj.reachable (show (G.induce C).Adj ⟨a.1, ha⟩ ⟨c.1, hcC⟩ from hac)).trans hcb⟩
  have : Nonempty C := ⟨⟨w₀.1, hw₀C⟩⟩
  refine ⟨⟨fun x y ↦ ?_⟩, fun u ⟨huT, huR⟩ v ⟨hvT, hvC⟩ hadj ↦
    hvC ⟨hvT, huR.trans (Adj.reachable (show (G.induce T).Adj ⟨u, huT⟩ ⟨v, hvT⟩ from hadj))⟩⟩
  obtain ⟨_, ⟨px⟩⟩ := x.2; obtain ⟨_, ⟨py⟩⟩ := y.2
  obtain ⟨_, hwx⟩ := hlift px hw₀C; obtain ⟨_, hwy⟩ := hlift py hw₀C
  exact (show (G.induce C).Reachable ⟨w₀.1, hw₀C⟩ x from hwx).symm.trans hwy

/-- Given an induced `2K₂` embedding `f : twoK2Graph ↪g G.toSimpleGraph` in a finite signed graph
`G`, there exists a minimal separating set `S` between nontrivial components `H₁` and `H₂` of
`G - S` containing the two `K₂` edges `{f (.inl 0), f (.inl 1)} ⊆ H₁` and
`{f (.inr 0), f (.inr 1)} ⊆ H₂`. -/
theorem exists_minimallySeparates_between_twoK2 {V : Type*} [Finite V]
    {G : SignedSimpleGraph V} (f : twoK2Graph ↪g G.toSimpleGraph) :
    ∃ S H₁ H₂ : Set V, {f (.inl 0), f (.inl 1)} ⊆ H₁ ∧ {f (.inr 0), f (.inr 1)} ⊆ H₂ ∧
      MinimallySeparates G S H₁ H₂ := by
  classical
  have := Fintype.ofFinite V
  let a := f (.inl 0); let b := f (.inl 1); let c := f (.inr 0); let d := f (.inr 1)
  have hab : G.Adj a b := f.map_adj_iff.mpr (twoK2Graph_adj_inl.mpr (by decide))
  have hcd : G.Adj c d := f.map_adj_iff.mpr (twoK2Graph_adj_inr.mpr (by decide))
  have hac : ¬ G.Adj a c := mt f.map_adj_iff.mp (not_twoK2Graph_adj_inl_inr 0 0)
  have had : ¬ G.Adj a d := mt f.map_adj_iff.mp (not_twoK2Graph_adj_inl_inr 0 1)
  have hbc : ¬ G.Adj b c := mt f.map_adj_iff.mp (not_twoK2Graph_adj_inl_inr 1 0)
  have hbd : ¬ G.Adj b d := mt f.map_adj_iff.mp (not_twoK2Graph_adj_inl_inr 1 1)
  let P : ℕ → Prop := fun n ↦ ∃ S : Finset V, S.card = n ∧
    ∃ (ha : a ∉ (S : Set V)) (hb : b ∉ (S : Set V)) (hc : c ∉ (S : Set V)) (hd : d ∉ (S : Set V)),
      ¬ (G.toSimpleGraph.induce (S : Set V)ᶜ).Reachable ⟨a, ha⟩ ⟨c, hc⟩
  have hex : ∃ n, P n := by
    let S₀ : Finset V := Finset.univ.filter (fun v ↦ v ∉ ({a, b, c, d} : Finset V))
    have hmem : ∀ v : V, v ∉ (S₀ : Set V) ↔ v = a ∨ v = b ∨ v = c ∨ v = d := by
      intro v; dsimp [S₀]; simp; tauto
    refine ⟨S₀.card, S₀, rfl, (hmem a).mpr (.inl rfl), (hmem b).mpr (.inr (.inl rfl)),
      (hmem c).mpr (.inr (.inr (.inl rfl))), (hmem d).mpr (.inr (.inr (.inr rfl))), ?_⟩
    rintro ⟨p⟩
    have hstay : ∀ {x y : ↑((S₀ : Set V)ᶜ)}
        (q : (G.toSimpleGraph.induce (S₀ : Set V)ᶜ).Walk x y),
        (x.1 = a ∨ x.1 = b) → (y.1 = a ∨ y.1 = b) := by
      intro x y q; induction q with
      | nil => exact id
      | @cons x z _ hxz _ ih =>
        have hxz' : G.Adj x.1 z.1 := hxz
        rintro (hx | hx) <;> apply ih <;> rcases (hmem z.1).mp z.2 with hz | hz | hz | hz
        exacts [.inl hz, .inr hz, absurd (hx ▸ hz ▸ hxz') hac, absurd (hx ▸ hz ▸ hxz') had,
          .inl hz, .inr hz, absurd (hx ▸ hz ▸ hxz') hbc, absurd (hx ▸ hz ▸ hxz') hbd]
    rcases hstay p (.inl rfl) with hca | hcb
    exacts [f.injective.ne (by decide) hca.symm, f.injective.ne (by decide) hcb.symm]
  obtain ⟨S, _, haS, hbS, hcS, hdS, hdisconn⟩ := Nat.find_spec hex
  let T : Set V := (S : Set V)ᶜ
  let H₁ : Set V := {v | ∃ hv : v ∈ T, (G.toSimpleGraph.induce T).Reachable ⟨a, haS⟩ ⟨v, hv⟩}
  let H₂ : Set V := {v | ∃ hv : v ∈ T, (G.toSimpleGraph.induce T).Reachable ⟨c, hcS⟩ ⟨v, hv⟩}
  obtain ⟨hconn₁, hcl₁⟩ := reachSet_conn_closed G.toSimpleGraph T ⟨a, haS⟩
  obtain ⟨hconn₂, hcl₂⟩ := reachSet_conn_closed G.toSimpleGraph T ⟨c, hcS⟩
  have haH₁ : a ∈ H₁ := ⟨haS, .refl _⟩; have hbH₁ : b ∈ H₁ := ⟨hbS, Adj.reachable hab⟩
  have hcH₂ : c ∈ H₂ := ⟨hcS, .refl _⟩; have hdH₂ : d ∈ H₂ := ⟨hdS, Adj.reachable hcd⟩
  have hdisj : Disjoint H₁ H₂ := Set.disjoint_left.mpr fun _ ⟨_, r₁⟩ ⟨_, r₂⟩ ↦
    hdisconn (r₁.trans r₂.symm)
  have hab_sub : {a, b} ⊆ H₁ := by rintro x (rfl | rfl); exacts [haH₁, hbH₁]
  have hcd_sub : {c, d} ⊆ H₂ := by rintro x (rfl | rfl); exacts [hcH₂, hdH₂]
  have hhit : ∀ {s : V} {H : Set V}, (∀ ⦃u⦄, u ∈ H → ∀ ⦃v⦄, v ∈ T \ H → ¬ G.Adj u v) →
      ∀ {x y : ↑((S.erase s : Set V)ᶜ)}
        (q : (G.toSimpleGraph.induce (S.erase s : Set V)ᶜ).Walk x y),
        x.1 ∈ H → y.1 ∉ H → ∃ u ∈ H, G.Adj s u := by
    intro s H hcl x y q; induction q with
    | nil => exact fun hx hy ↦ absurd hx hy
    | @cons x z _ hxz _ ih =>
      intro hx hy
      if hzs : z.1 = s then exact ⟨x.1, hx, by have h' : G.Adj z.1 x.1 := hxz.symm; rwa [hzs] at h'⟩
      else
        have hzT : z.1 ∈ T := fun hS ↦ z.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzs, hS⟩))
        exact ih (by_contra fun hzH ↦ hcl hx ⟨hzT, hzH⟩ hxz) hy
  refine ⟨(S : Set V), H₁, H₂, hab_sub, hcd_sub, fun _ h ↦ h.1, fun _ h ↦ h.1, hdisj,
    hconn₁, hconn₂, isNontrivial_iff.mpr ⟨⟨a, haH₁⟩, ⟨b, hbH₁⟩, hab⟩,
    isNontrivial_iff.mpr ⟨⟨c, hcH₂⟩, ⟨d, hdH₂⟩, hcd⟩, hcl₁, hcl₂, fun s hs ↦ ?_⟩
  have sub_er : ∀ {x : V}, x ∉ (S : Set V) → x ∉ (S.erase s : Set V) :=
    fun hx hxs ↦ hx (Finset.erase_subset s S hxs)
  have hreach_er : (G.toSimpleGraph.induce (S.erase s : Set V)ᶜ).Reachable
      ⟨a, sub_er haS⟩ ⟨c, sub_er hcS⟩ := by
    by_contra hnr
    have := Nat.find_min' hex ⟨S.erase s, rfl, sub_er haS, sub_er hbS, sub_er hcS, sub_er hdS, hnr⟩
    have := Finset.card_erase_lt_of_mem hs; omega
  obtain ⟨p⟩ := hreach_er
  exact ⟨hhit hcl₁ p haH₁ (Set.disjoint_right.mp hdisj hcH₂),
    hhit hcl₂ p.reverse hcH₂ (Set.disjoint_left.mp hdisj haH₁)⟩

/-- Every minimal separating set in a connected signed graph is nonempty. -/
theorem MinimallySeparates.nonempty_of_connected {V : Type*} {G : SignedSimpleGraph V}
    {S H₁ H₂ : Set V} (hsep : MinimallySeparates G S H₁ H₂)
    (hconn : G.toSimpleGraph.Connected) : S.Nonempty := by
  by_contra hS
  have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
  obtain ⟨u₀⟩ := hsep.connected_left.nonempty; obtain ⟨v₀⟩ := hsep.connected_right.nonempty
  obtain ⟨p⟩ := hconn.preconnected u₀.1 v₀.1
  have hstay : ∀ {a b : V} (q : G.toSimpleGraph.Walk a b), a ∈ H₁ → b ∈ H₁ := by
    intro a b q; induction q with
    | nil => exact id
    | @cons a c _ hac _ ih =>
      exact fun ha ↦ ih (by_contra fun hc ↦ hsep.closed_left ha ⟨by simp [hS0], hc⟩ hac)
  exact Set.disjoint_left.mp hsep.disjoint (hstay p u₀.2) v₀.2

/-- If `S` minimally separates `H₁` and `H₂` in a finite signed bigraph `G` avoiding
`F₅`, `C_{2k}` (`k ≥ 3`), and `D`, and `G.induce (H₂ ∪ S)` is chordal and non-separable while `H₂`
contains no signed simplicial edge of `G`, then `G.induce (H₂ ∪ S)` contains an induced tadpole
intersecting `S` solely at its end. -/
theorem exists_tadpole_at_separator_of_nonSeparable {V : Type*} [Finite V]
    {G : SignedSimpleGraph V} {X Y S H₁ H₂ : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (huniv : X ∪ Y = Set.univ)
    (hsep : MinimallySeparates G S H₁ H₂) (hF5 : ¬ G.ContainsTemplate F5)
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k)) (hD : ¬ G.ContainsTemplate D)
    (hG₂_chord : (G.induce (H₂ ∪ S)).IsChordalSignedBigraph)
    (hG₂_nonsep : ¬ (G.induce (H₂ ∪ S)).IsSeparableBigraph)
    (hH₂_nosim : ∀ a ∈ H₂, ∀ b ∈ H₂, ¬ G.IsSignedSimplicialEdge s(a, b)) :
    ∃ s : TadpoleShape, ContainsTemplateAt (G.induce (H₂ ∪ S)) (tadpoleTemplate s)
      (Subtype.val ⁻¹' S) {tadpoleEnd s} := by
  classical
  let U := H₂ ∪ S; let G₂ := G.induce U
  let X₂ : Set U := Subtype.val ⁻¹' X; let Y₂ : Set U := Subtype.val ⁻¹' Y
  let S₂ : Set U := Subtype.val ⁻¹' S
  have hns₂ : G₂.IsNonSeparableBigraph :=
    ⟨hG₂_chord.isSignedBigraph, ⟨fun f ↦ hG₂_nonsep ⟨hG₂_chord.isSignedBigraph, ⟨f⟩⟩⟩⟩
  have hXY₂ : G₂.IsSignedBigraphWith X₂ Y₂ :=
    ⟨Set.disjoint_left.mpr fun _ hzX hzY ↦ Set.disjoint_left.mp hXY.disjoint hzX hzY,
      fun {_ _} hadj ↦ hXY.mem_of_adj hadj⟩
  have huniv₂ : X₂ ∪ Y₂ = Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦
    Set.eq_univ_iff_forall.mp huniv z.1
  obtain ⟨hS_bic, _⟩ := minimallySeparates_positiveBiclique_and_commonNeighbor hXY hsep hC hD
  have hS₂_bic : G₂.IsPositiveBiclique X₂ Y₂ S₂ := fun _ hx _ hy ↦ hS_bic hx hy
  have hS₂_nb : ∀ s ∈ S₂, ∃ w ∉ S₂, G₂.Adj s w := fun s hs ↦
    let ⟨w, hwH₂, hsw⟩ := (hsep.adj_of_mem hs).2
    ⟨⟨w, Or.inl hwH₂⟩, hsep.notMem_S_of_mem_H2 hwH₂, hsw⟩
  have hmem_H₂ : ∀ {z : U}, z ∉ S₂ → z.1 ∈ H₂ := fun {z} hz ↦ z.2.resolve_right hz
  have hGc_conn : (G₂.toSimpleGraph.induce S₂ᶜ).Connected := by
    let eIso : G.toSimpleGraph.induce H₂ ≃g G₂.toSimpleGraph.induce S₂ᶜ :=
      { toFun := fun z ↦ ⟨⟨z.1, Or.inl z.2⟩, hsep.notMem_S_of_mem_H2 z.2⟩
        invFun := fun z ↦ ⟨z.1.1, hmem_H₂ z.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact hsep.connected_right.map eIso.toHom eIso.surjective
  have hGc_nt : (G₂.induce S₂ᶜ).IsNontrivial := by
    obtain ⟨e, he⟩ := hsep.nontrivial_right
    induction e using Sym2.ind with | _ a b =>
      exact isNontrivial_iff.mpr ⟨⟨⟨a.1, Or.inl a.2⟩, hsep.notMem_S_of_mem_H2 a.2⟩,
        ⟨⟨b.1, Or.inl b.2⟩, hsep.notMem_S_of_mem_H2 b.2⟩, he⟩
  have hGc_nosim : ∀ u v : U, u ∉ S₂ → v ∉ S₂ → G₂.Adj u v → ¬ G₂.IsSignedSimplicialAdj u v := by
    intro u v huS hvS _ hsim
    have huH₂ : u.1 ∈ H₂ := hmem_H₂ huS; have hvH₂ : v.1 ∈ H₂ := hmem_H₂ hvS
    have mem_U : ∀ {z w : V}, z ∈ H₂ → G.Adj z w → w ∈ U := fun {z w} hz hzw ↦
      if hwS : w ∈ S then Or.inr hwS else if hwH₂ : w ∈ H₂ then Or.inl hwH₂
      else absurd hzw (hsep.closed_right hz ⟨hwS, hwH₂⟩)
    exact hH₂_nosim u.1 huH₂ v.1 hvH₂ (isSignedSimplicialEdge_mk.mpr ⟨hsim.adj, fun x hx y hy ↦
      hsim.2 (x := ⟨x, mem_U hvH₂ hx.1⟩) ⟨hx.1, fun h ↦ hx.2 (congrArg Subtype.val h)⟩
        (y := ⟨y, mem_U huH₂ hy.1⟩) ⟨hy.1, fun h ↦ hy.2 (congrArg Subtype.val h)⟩⟩)
  rcases exists_W_of_nonSeparable_chordal hG₂_chord hns₂ hXY₂ huniv₂
      hS₂_bic hS₂_nb hGc_conn hGc_nt hGc_nosim with h1 | h2 | h3 | h4 | h5 | h6
  · exact ⟨sW1, containsTemplateAt_W1_to_tadpole h1⟩
  · exact ⟨sW2, containsTemplateAt_W2_to_tadpole h2⟩
  · exact ⟨sW3, containsTemplateAt_W3_to_tadpole h3⟩
  · exact ⟨sW4, containsTemplateAt_W4_to_tadpole h4⟩
  · exact (s2_5_repaired hXY hsep hC (.inr (.inr (.inl h5)))).elim
      (fun h ↦ False.elim (hF5 h)) (fun h ↦ False.elim (hD h))
  · exact (s2_5_repaired hXY hsep hC (.inr (.inr (.inr h6)))).elim
      (fun h ↦ False.elim (hF5 h)) (fun h ↦ False.elim (hD h))

end SeparatorRefinement

end Papers.arxiv_2512_14886
