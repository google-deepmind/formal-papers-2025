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

public import PaperLib.Combinatorics.Young.HookSum
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2507_22528.Defs
public import TauCeti.Combinatorics.Young.RSK
public import TauCeti.Combinatorics.Young.Schensted.Bumping
public import TauCeti.Combinatorics.Young.StandardTableau.Basic

import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Combinatorics.Young.Schensted.Shape
import TauCeti.Combinatorics.Young.Schensted.Symmetry
import TauCeti.Combinatorics.Young.StandardTableau.Order
import TauCeti.Combinatorics.Young.StandardTableau.Rows

/-!
# Super-Alphabet Stamping, Partition Dominance, and RSK Bridge

This module provides the partition dominance lemma and the order-preserving Robinson–Schensted
bridge underlying Berele–Regev's `(k, ℓ)`-mixed Robinson–Schensted correspondence:

* **Partition dominance lemma**: `YoungDiagram.eq_of_dominates_of_transpose_dominates_of_card_eq`
  shows that simultaneous row dominance and column (transpose) dominance of equal-size Young
  diagrams force equality.
* **Canonical super-alphabet stamping**: `superLetterCode`, `decodeSuperLetter`,
  `stampSuperLetter`, `stampSuperWord`, and `exists_wordStdFactorization` realize the
  Berele–Regev super-alphabet order (equal `t`-letters ordered left-to-right, equal `u`-letters
  ordered right-to-left) as an order-preserving embedding into `ℕ ×ₗ ℤ`, factoring every
  stamped word through a permutation `σ` and a strictly monotone map `g`.
* **RSK transport and row-index characterization**: `rsk_bridge_of_word`,
  `rsk_rowIndex_succ_le_iff`, `rsk_rowIndex_lt_succ_iff`, `code_const_rowIndex_le`, and
  `code_const_rowIndex_lt` connect `robinsonSchensted (stampSuperWord w)` directly to `TauCeti.rsk`
  and characterize equal-code row-index comparisons in the insertion tableau.

## Source correspondence

Formalization of `SuperSchur.tex` (`arXiv:2507.22528v2`), using
standard Lean axioms:

* Partition dominance lemma (L266):
  `YoungDiagram.eq_of_dominates_of_transpose_dominates_of_card_eq`.
* Mixed RS bijection setup (`\label{thm:BR-RS}`, L240–246): super-word standardization and RSK
  transport bridge.
-/

public section

namespace Papers.arxiv_2507_22528

open TauCeti

/-! ### Partition dominance lemma -/

/-- **Partition dominance lemma**: if a Young diagram `μ` dominates `lam`, its transpose
`μ.transpose` dominates `lam.transpose`, and `μ.card = lam.card`, then `μ = lam`. -/
theorem YoungDiagram.eq_of_dominates_of_transpose_dominates_of_card_eq {μ lam : YoungDiagram}
    (hdom : μ.Dominates lam) (hdom_t : μ.transpose.Dominates lam.transpose)
    (hcard : μ.card = lam.card) : μ = lam :=
  hdom.antisymm ((YoungDiagram.dominates_transpose_iff hcard).mp hdom_t)

/-! ### Order helpers, monotone Schensted transport, and RSK descents -/

private lemma lex_lt_iff {α β : Type*} [LT α] [LT β] (x y : α ×ₗ β) :
    x < y ↔ (ofLex x).1 < (ofLex y).1 ∨ (ofLex x).1 = (ofLex y).1 ∧ (ofLex x).2 < (ofLex y).2 :=
  Prod.Lex.toLex_lt_toLex

private lemma fin_interval_step_le {N : ℕ} {f : Fin N → ℕ} {a b : Fin N} (hab : a < b)
    (hstep : ∀ (r : ℕ) (hr : r + 1 < N), a.1 ≤ r → r + 1 ≤ b.1 →
      f ⟨r + 1, hr⟩ ≤ f ⟨r, by omega⟩) :
    f b ≤ f a := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + (d + 1) := ⟨b.1 - a.1 - 1, by omega⟩
  have haux : ∀ m : ℕ, (hm : a.1 + (m + 1) < N) → a.1 + (m + 1) ≤ b.1 →
      f ⟨a.1 + (m + 1), hm⟩ ≤ f a := by
    intro m hm hle
    induction m with
    | zero =>
      have ha : (⟨a.1, by omega⟩ : Fin N) = a := Fin.ext rfl
      simpa only [ha] using hstep a.1 hm le_rfl hle
    | succ m ih =>
      have hm' : a.1 + (m + 1) < N := by omega
      have hcur := hstep (a.1 + (m + 1)) (by omega) (by omega) (by omega)
      exact le_trans (by simpa only [Nat.add_assoc] using hcur) (ih hm' (by omega))
  have hb : b = ⟨a.1 + (d + 1), hd ▸ b.2⟩ := Fin.ext hd
  exact hb ▸ haux d (hd ▸ b.2) (by omega)

private lemma fin_interval_step_lt {N : ℕ} {α : Type*} [Preorder α] {f : Fin N → α}
    {a b : Fin N} (hab : a < b)
    (hstep : ∀ (r : ℕ) (hr : r + 1 < N), a.1 ≤ r → r + 1 ≤ b.1 →
      f ⟨r, by omega⟩ < f ⟨r + 1, hr⟩) :
    f a < f b := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + (d + 1) := ⟨b.1 - a.1 - 1, by omega⟩
  have haux : ∀ m : ℕ, (hm : a.1 + (m + 1) < N) → a.1 + (m + 1) ≤ b.1 →
      f a < f ⟨a.1 + (m + 1), hm⟩ := by
    intro m hm hle
    induction m with
    | zero =>
      have ha : (⟨a.1, by omega⟩ : Fin N) = a := Fin.ext rfl
      simpa only [ha] using hstep a.1 hm le_rfl hle
    | succ m ih =>
      have hm' : a.1 + (m + 1) < N := by omega
      have hcur := hstep (a.1 + (m + 1)) (by omega) (by omega) (by omega)
      exact lt_trans (ih hm' (by omega)) (by simpa only [Nat.add_assoc] using hcur)
  have hb : b = ⟨a.1 + (d + 1), hd ▸ b.2⟩ := Fin.ext hd
  exact hb ▸ haux d (hd ▸ b.2) (by omega)

/-- A map `f : Fin n → α` into a preorder is strictly monotone whenever adjacent values strictly
increase. -/
theorem strictMono_fin_of_lt_succ {n : ℕ} {α : Type*} [Preorder α] {f : Fin n → α}
    (h : ∀ r : ℕ, (hr : r + 1 < n) → f ⟨r, by omega⟩ < f ⟨r + 1, hr⟩) :
    StrictMono f :=
  fun _ _ hab ↦ fin_interval_step_lt hab fun r hr _ _ ↦ h r hr

/-- Every strictly monotone endomorphism of `Fin m` is the identity function. -/
theorem strictMono_fin_eq_id {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) (x : Fin m) :
    f x = x := by
  have hge : ∀ r : ℕ, (hr : r < m) → r ≤ (f ⟨r, hr⟩).1 := by
    intro r hr
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      have h1 := ih (by omega)
      have h2 : (f ⟨r, by omega⟩).1 < (f ⟨r + 1, hr⟩).1 :=
        hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
      omega
  have hle : ∀ d r : ℕ, (hr : r < m) → m - 1 - r = d → (f ⟨r, hr⟩).1 ≤ r := by
    intro d
    induction d with
    | zero =>
      intro r hr hd
      have hlt := (f ⟨r, hr⟩).2
      omega
    | succ d ih =>
      intro r hr hd
      have hr1 : r + 1 < m := by omega
      have h1 := ih (r + 1) hr1 (by omega)
      have h2 : (f ⟨r, hr⟩).1 < (f ⟨r + 1, hr1⟩).1 :=
        hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
      omega
  exact Fin.ext (Nat.le_antisymm (hle (m - 1 - x.1) x.1 x.2 rfl) (hge x.1 x.2))

private lemma rowBump_map_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β] {g : α → β}
    (hg : StrictMono g) (x : α) (row : List α) :
    rowBump (g x) (row.map g) = ((rowBump x row).1.map g, (rowBump x row).2.map g) := by
  induction row with
  | nil => simp [rowBump_nil]
  | cons y row ih => simp only [List.map_cons, rowBump_cons, hg.lt_iff_lt]; split_ifs <;> simp [ih]

private lemma rowInsert_map_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β] {g : α → β}
    (hg : StrictMono g) (x : α) (rows : List (List α)) :
    rowInsert (g x) (rows.map (List.map g)) = (rowInsert x rows).map (List.map g) := by
  induction rows generalizing x with
  | nil => simp [rowInsert_nil]
  | cons row rows ih =>
    have hfst := congrArg Prod.fst (rowBump_map_strictMono hg x row)
    have hsnd := congrArg Prod.snd (rowBump_map_strictMono hg x row)
    cases hb : (rowBump x row).2 with
    | none =>
      have hb' : (rowBump (g x) (row.map g)).2 = none := by simp [hsnd, hb]
      simp only [List.map_cons]
      rw [rowInsert_cons_of_eq_none _ hb', rowInsert_cons_of_eq_none _ hb, List.map_cons, hfst]
    | some y =>
      have hb' : (rowBump (g x) (row.map g)).2 = some (g y) := by simp [hsnd, hb]
      simp only [List.map_cons]
      rw [rowInsert_cons_of_eq_some _ hb', rowInsert_cons_of_eq_some _ hb,
        List.map_cons, hfst, ih y]

private lemma rowInsertIndex_map_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {g : α → β} (hg : StrictMono g) (x : α) (rows : List (List α)) :
    rowInsertIndex (g x) (rows.map (List.map g)) = rowInsertIndex x rows := by
  induction rows generalizing x with
  | nil => simp [rowInsertIndex_nil]
  | cons row rows ih =>
    have hsnd := congrArg Prod.snd (rowBump_map_strictMono hg x row)
    cases hb : (rowBump x row).2 with
    | none =>
      have hb' : (rowBump (g x) (row.map g)).2 = none := by simp [hsnd, hb]
      simp only [List.map_cons]
      rw [rowInsertIndex_cons_of_eq_none _ hb', rowInsertIndex_cons_of_eq_none _ hb]
    | some y =>
      have hb' : (rowBump (g x) (row.map g)).2 = some (g y) := by simp [hsnd, hb]
      simp only [List.map_cons]
      rw [rowInsertIndex_cons_of_eq_some _ hb', rowInsertIndex_cons_of_eq_some _ hb, ih y]

private lemma robinsonSchensted_map_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {g : α → β} (hg : StrictMono g) (w : List α) :
    robinsonSchensted (w.map g) =
      ((robinsonSchensted w).1.map (List.map g), (robinsonSchensted w).2) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    have hf := congrArg Prod.fst ih; have hs := congrArg Prod.snd ih
    rw [List.map_append, List.map_singleton, robinsonSchensted_append_singleton,
      robinsonSchensted_append_singleton, hf, hs, rowInsert_map_strictMono hg,
      rowInsertIndex_map_strictMono hg]

private lemma getElem?_getD_getElem?_map_map {α β : Type*} (f : α → β)
    (rows : List (List α)) (i j : ℕ) :
    (((rows.map (List.map f))[i]?.getD []))[j]? = ((rows[i]?.getD [])[j]?).map f := by
  rw [List.getElem?_map]; cases h : rows[i]? <;> simp

/-- In the RSK insertion tableau of `σ`, entry `r + 1` sits at least as high (smaller or equal
row index) as entry `r` if and only if `σ⁻¹ r < σ⁻¹ (r + 1)`. -/
theorem rsk_rowIndex_succ_le_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {r : ℕ} (hr : r + 1 < n) :
    YoungTableau.rowIndex (rsk n σ).2.1.toTableau
        ⟨r + 1, by have := YoungDiagram.card_ofPartition (rsk n σ).1; omega⟩ ≤
      YoungTableau.rowIndex (rsk n σ).2.1.toTableau
        ⟨r, by have := YoungDiagram.card_ofPartition (rsk n σ).1; omega⟩ ↔
      σ⁻¹ ⟨r, by omega⟩ < σ⁻¹ ⟨r + 1, hr⟩ := by
  let P := (rsk n σ).2.1
  have hcard : (YoungDiagram.ofPartition (rsk n σ).1).card = n :=
    YoungDiagram.card_ofPartition _
  have hr_len : r < P.rowWord.length := by simp [P, hcard]; omega
  have hr1_len : r + 1 < P.rowWord.length := by simp [P, hcard]; omega
  have h0 : YoungTableau.rowIndex P.toTableau ⟨r, by omega⟩ = P.rowWord[r] :=
    (StandardYoungTableau.getElem_rowWord P r hr_len).symm
  have h1 : YoungTableau.rowIndex P.toTableau ⟨r + 1, by omega⟩ = P.rowWord[r + 1] :=
    (StandardYoungTableau.getElem_rowWord P (r + 1) hr1_len).symm
  change YoungTableau.rowIndex P.toTableau ⟨r + 1, _⟩ ≤
      YoungTableau.rowIndex P.toTableau ⟨r, _⟩ ↔ _
  rw [h0, h1]
  have hrw : P.rowWord = (robinsonSchensted (List.ofFn ⇑σ⁻¹)).2 :=
    Equiv.Perm.rowWord_snd_fst_rsk_apply σ
  let u : List (Fin n) := List.ofFn ⇑σ⁻¹
  have hu_len : u.length = n := List.length_ofFn
  have htake : u.take (r + 1) = u.take r ++ [u[r]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
  have he0 : P.rowWord[r] =
      rowInsertIndex (u[r]'(by omega)) (robinsonSchensted (u.take r)).1 := by
    simp only [hrw]
    exact getElem_robinsonSchensted_snd u r (by simp [u]; omega)
  have he1 : P.rowWord[r + 1] =
      rowInsertIndex (u[r + 1]'(by omega))
        (rowInsert (u[r]'(by omega)) (robinsonSchensted (u.take r)).1) := by
    have htmp : (robinsonSchensted u).2[r + 1]'(by simp [u]; omega) =
        rowInsertIndex (u[r + 1]'(by omega)) (robinsonSchensted (u.take (r + 1))).1 :=
      getElem_robinsonSchensted_snd u (r + 1) (by simp [u]; omega)
    rw [htake, robinsonSchensted_append_singleton] at htmp
    simpa only [hrw] using htmp
  rw [he0, he1, rowInsertIndex_le_iff (isTableauRows_robinsonSchensted_fst (u.take r)).sortedLE]
  have hur : u[r]'(by omega) = σ⁻¹ ⟨r, by omega⟩ := by simp [u]
  have hur1 : u[r + 1]'(by omega) = σ⁻¹ ⟨r + 1, hr⟩ := by simp [u]
  rw [hur, hur1]
  refine ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ ?_, le_of_lt⟩
  have hinj : r = r + 1 := congrArg Fin.val (σ⁻¹.injective heq)
  omega

/-- In the RSK insertion tableau of `σ`, entry `r` sits strictly higher (smaller row index) than
entry `r + 1` if and only if `σ⁻¹ (r + 1) < σ⁻¹ r`. -/
theorem rsk_rowIndex_lt_succ_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {r : ℕ} (hr : r + 1 < n) :
    YoungTableau.rowIndex (rsk n σ).2.1.toTableau
        ⟨r, by have := YoungDiagram.card_ofPartition (rsk n σ).1; omega⟩ <
      YoungTableau.rowIndex (rsk n σ).2.1.toTableau
        ⟨r + 1, by have := YoungDiagram.card_ofPartition (rsk n σ).1; omega⟩ ↔
      σ⁻¹ ⟨r + 1, hr⟩ < σ⁻¹ ⟨r, by omega⟩ := by
  rw [← not_le, rsk_rowIndex_succ_le_iff σ hr, not_lt]
  refine ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ ?_, le_of_lt⟩
  have hinj : r + 1 = r := congrArg Fin.val (σ⁻¹.injective heq)
  omega

/-! ### Super-alphabet stamping and canonical standardization -/

/-- Integer code `< k + ℓ` of a super-letter `Fin k ⊕ Fin ℓ`. -/
def superLetterCode {k ℓ : ℕ} : Fin k ⊕ Fin ℓ → ℕ
  | Sum.inl i => i.1
  | Sum.inr j => k + j.1

/-- Evaluation of `superLetterCode` on `Sum.inl i`. -/
@[simp, grind =]
theorem superLetterCode_inl {k ℓ : ℕ} (i : Fin k) :
    superLetterCode (k := k) (ℓ := ℓ) (Sum.inl i) = i.1 := by rfl

/-- Evaluation of `superLetterCode` on `Sum.inr j`. -/
@[simp, grind =]
theorem superLetterCode_inr {k ℓ : ℕ} (j : Fin ℓ) :
    superLetterCode (k := k) (ℓ := ℓ) (Sum.inr j) = k + j.1 := by rfl

/-- Every super-letter code is strictly less than `k + ℓ`. -/
theorem superLetterCode_lt {k ℓ : ℕ} (x : Fin k ⊕ Fin ℓ) : superLetterCode x < k + ℓ := by
  cases x with
  | inl i => exact lt_of_lt_of_le i.2 (Nat.le_add_right k ℓ)
  | inr j => exact Nat.add_lt_add_left j.2 k

/-- Inverse decoding of a bounded natural number `v < k + ℓ` back into `Fin k ⊕ Fin ℓ`. -/
def decodeSuperLetter {k ℓ : ℕ} (v : ℕ) (hv : v < k + ℓ) : Fin k ⊕ Fin ℓ :=
  if h : v < k then Sum.inl ⟨v, h⟩ else Sum.inr ⟨v - k, by omega⟩

/-- Decoding an even code `< k` produces `Sum.inl`. -/
@[simp]
theorem decodeSuperLetter_of_lt {k ℓ : ℕ} {v : ℕ} (hv : v < k + ℓ) (hk : v < k) :
    decodeSuperLetter (k := k) (ℓ := ℓ) v hv = Sum.inl ⟨v, hk⟩ := by
  rw [decodeSuperLetter, dite_eq_left hk]

/-- Decoding an odd code `≥ k` produces `Sum.inr`. -/
@[simp]
theorem decodeSuperLetter_of_not_lt {k ℓ : ℕ} {v : ℕ} (hv : v < k + ℓ) (hk : ¬ v < k) :
    decodeSuperLetter (k := k) (ℓ := ℓ) v hv = Sum.inr ⟨v - k, by omega⟩ := by
  rw [decodeSuperLetter, dite_eq_right hk]

/-- Encoding a decoded bounded code recovers the original integer code. -/
@[simp]
theorem superLetterCode_decode {k ℓ : ℕ} (v : ℕ) (hv : v < k + ℓ) :
    superLetterCode (decodeSuperLetter (k := k) (ℓ := ℓ) v hv) = v := by
  by_cases h : v < k
  · simp [h]
  · simp only [decodeSuperLetter_of_not_lt hv h, superLetterCode_inr]; omega

/-- Decoding a super-letter code recovers the original super-letter. -/
@[simp]
theorem decode_superLetterCode {k ℓ : ℕ} (x : Fin k ⊕ Fin ℓ) :
    decodeSuperLetter (superLetterCode x) (superLetterCode_lt x) = x := by
  cases x with
  | inl i => simp [i.2]
  | inr j => simp [Nat.not_lt.mpr (Nat.le_add_right k j.1)]

/-- Canonical `(k, ℓ)`-stamping of a super-letter `x` at word position `p`: even letters receive
positive stamp `p` and odd letters receive negative stamp `-p` in `ℕ ×ₗ ℤ`. -/
def stampSuperLetter {k ℓ : ℕ} (p : ℕ) (x : Fin k ⊕ Fin ℓ) : ℕ ×ₗ ℤ :=
  toLex (superLetterCode x, match x with | Sum.inl _ => (p : ℤ) | Sum.inr _ => -(p : ℤ))

/-- First coordinate of `stampSuperLetter p x` is `superLetterCode x`. -/
@[simp, grind =]
theorem fst_ofLex_stampSuperLetter {k ℓ : ℕ} (p : ℕ) (x : Fin k ⊕ Fin ℓ) :
    (ofLex (stampSuperLetter p x)).1 = superLetterCode x := by rfl

/-- Second coordinate of `stampSuperLetter p (Sum.inl i)` is `(p : ℤ)`. -/
@[simp, grind =]
theorem snd_ofLex_stampSuperLetter_inl {k ℓ : ℕ} (p : ℕ) (i : Fin k) :
    (ofLex (stampSuperLetter (k := k) (ℓ := ℓ) p (Sum.inl i))).2 = (p : ℤ) := by rfl

/-- Second coordinate of `stampSuperLetter p (Sum.inr j)` is `-(p : ℤ)`. -/
@[simp, grind =]
theorem snd_ofLex_stampSuperLetter_inr {k ℓ : ℕ} (p : ℕ) (j : Fin ℓ) :
    (ofLex (stampSuperLetter (k := k) (ℓ := ℓ) p (Sum.inr j))).2 = -(p : ℤ) := by rfl

private lemma natAbs_snd_ofLex_stampSuperLetter {k ℓ : ℕ} (p : ℕ) (x : Fin k ⊕ Fin ℓ) :
    (ofLex (stampSuperLetter p x)).2.natAbs = p := by
  cases x <;> simp

/-- Position-stamped `ℕ ×ₗ ℤ`-word associated to `w : List (Fin k ⊕ Fin ℓ)`. -/
def stampSuperWord {k ℓ : ℕ} (w : List (Fin k ⊕ Fin ℓ)) : List (ℕ ×ₗ ℤ) :=
  List.ofFn fun p : Fin w.length ↦ stampSuperLetter p.1 w[p]

/-- Length preservation for `stampSuperWord`. -/
@[simp, grind =]
theorem length_stampSuperWord {k ℓ : ℕ} (w : List (Fin k ⊕ Fin ℓ)) :
    (stampSuperWord w).length = w.length := List.length_ofFn

/-- Element evaluation of `stampSuperWord`. -/
theorem getElem_stampSuperWord {k ℓ : ℕ} (w : List (Fin k ⊕ Fin ℓ)) (p : ℕ)
    (hp : p < (stampSuperWord w).length) :
    (stampSuperWord w)[p] =
      stampSuperLetter p (w[p]'(by simpa [length_stampSuperWord] using hp)) := by
  simp [stampSuperWord]

/-- Stamping `w ++ [x]` appends the single stamped letter at position `w.length`. -/
theorem stampSuperWord_append_singleton {k ℓ : ℕ} (w : List (Fin k ⊕ Fin ℓ)) (x : Fin k ⊕ Fin ℓ) :
    stampSuperWord (w ++ [x]) = stampSuperWord w ++ [stampSuperLetter w.length x] := by
  refine List.ext_getElem (by simp [length_stampSuperWord]) fun p hp₁ hp₂ ↦ ?_
  rw [getElem_stampSuperWord]
  have hp_le : p ≤ w.length := by
    rw [length_stampSuperWord, List.length_append, List.length_singleton] at hp₁; omega
  rcases Nat.eq_or_lt_of_le hp_le with rfl | hlt
  · simp [length_stampSuperWord]
  · have hlt_sw : p < (stampSuperWord w).length := by rwa [length_stampSuperWord]
    rw [List.getElem_append_left hlt_sw, getElem_stampSuperWord]
    simp [List.getElem_append_left hlt]

/-- Stamping commutes with taking prefixes of a word. -/
theorem stampSuperWord_take {k ℓ : ℕ} (w : List (Fin k ⊕ Fin ℓ)) (m : ℕ) :
    stampSuperWord (w.take m) = (stampSuperWord w).take m := by
  refine List.ext_getElem (by simp [length_stampSuperWord]) fun p hp₁ hp₂ ↦ ?_
  simp only [getElem_stampSuperWord, List.getElem_take]

private lemma nodup_stampSuperWord {k ℓ : ℕ} (w : List (Fin k ⊕ Fin ℓ)) :
    (stampSuperWord w).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
  have h1 := congrArg (fun z : ℕ ×ₗ ℤ ↦ (ofLex z).2.natAbs) heq
  simp only [List.get_eq_getElem, getElem_stampSuperWord,
    natAbs_snd_ofLex_stampSuperLetter] at h1
  exact Fin.ext h1

/-- Factors `stampSuperWord w` as `(List.ofFn σ).map g` for a permutation `σ : Equiv.Perm (Fin m)`
and a strictly monotone value map `g : Fin m → ℕ ×ₗ ℤ`. -/
theorem exists_wordStdFactorization {k ℓ m : ℕ} (w : List (Fin k ⊕ Fin ℓ)) (hm : m = w.length) :
    ∃ (σ : Equiv.Perm (Fin m)) (g : Fin m → ℕ ×ₗ ℤ),
      StrictMono g ∧
        (∀ p : Fin m, g (σ p) = stampSuperLetter p.1 (w[p.1]'(hm ▸ p.2))) ∧
        stampSuperWord w = (List.ofFn σ).map g := by
  classical
  let sw := stampSuperWord w
  have hnodup : sw.Nodup := nodup_stampSuperWord w
  let S : Finset (ℕ ×ₗ ℤ) := sw.toFinset
  have hcard : S.card = m :=
    (List.toFinset_card_of_nodup hnodup).trans ((length_stampSuperWord w).trans hm.symm)
  let iso : Fin m ≃o S := S.orderIsoOfFin hcard
  let f : Fin m → Fin m := fun p ↦
    iso.symm ⟨sw[p.1]'(by rw [length_stampSuperWord, ← hm]; exact p.2),
      List.mem_toFinset.mpr (List.getElem_mem _)⟩
  have hfinj : Function.Injective f := by
    intro p₁ p₂ hp
    have hval : sw[p₁.1]'(by rw [length_stampSuperWord, ← hm]; exact p₁.2) =
        sw[p₂.1]'(by rw [length_stampSuperWord, ← hm]; exact p₂.2) :=
      congrArg Subtype.val (iso.symm.injective hp)
    exact Fin.ext (congrArg (Fin.val : Fin sw.length → ℕ)
      ((List.nodup_iff_injective_get.mp hnodup) hval))
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  let g : Fin m → ℕ ×ₗ ℤ := fun r ↦ (iso r).1
  have hg : StrictMono g := fun a b hab ↦ iso.strictMono hab
  have hgσ : ∀ p : Fin m, g (σ p) = stampSuperLetter p.1 (w[p.1]'(hm ▸ p.2)) := by
    intro p
    change (iso (iso.symm ⟨sw[p.1]'_, _⟩)).1 = stampSuperLetter p.1 (w[p.1]'(hm ▸ p.2))
    rw [iso.apply_symm_apply]
    exact getElem_stampSuperWord w p.1 _
  refine ⟨σ, g, hg, hgσ, ?_⟩
  refine List.ext_getElem (by simp [length_stampSuperWord, hm]) fun p hp₁ hp₂ ↦ ?_
  rw [getElem_stampSuperWord]
  have hp_m : p < m := by rw [hm, ← length_stampSuperWord]; exact hp₁
  simpa using (hgσ ⟨p, hp_m⟩).symm

/-! ### Tableau transport and RSK bridge -/

/-- Transport a `StandardYoungTableau` along a shape equality `μ = ν`. -/
def castSYT {μ ν : YoungDiagram} (h : μ = ν) (T : StandardYoungTableau μ) :
    StandardYoungTableau ν := h ▸ T

/-- Transporting a `StandardYoungTableau` preserves its row word. -/
@[simp]
theorem castSYT_rowWord {μ ν : YoungDiagram} (h : μ = ν) (T : StandardYoungTableau μ) :
    (castSYT h T).rowWord = T.rowWord := by subst h; rfl

/-- Evaluating a transported `StandardYoungTableau` preserves cell values. -/
theorem castSYT_apply_val {μ ν : YoungDiagram} (h : μ = ν) (T : StandardYoungTableau μ)
    (c : ν.cells) : (castSYT h T c).val = (T ⟨c.1, h ▸ c.2⟩).val := by subst h; rfl

/-- Transporting a `StandardYoungTableau` preserves row indices. -/
theorem castSYT_rowIndex {μ ν : YoungDiagram} (h : μ = ν) (T : StandardYoungTableau μ)
    (i : Fin ν.card) :
    (castSYT h T).toTableau.rowIndex i =
      T.toTableau.rowIndex (Fin.cast (congrArg YoungDiagram.card h.symm) i) := by subst h; rfl

/-- Transport equivalence between the cell finsets of equal Young diagrams. -/
def castCells {μ ν : YoungDiagram} (h : μ = ν) : μ.cells ≃ ν.cells := h ▸ Equiv.refl _

/-- Transporting a cell via `castCells` preserves its underlying coordinates. -/
@[simp]
theorem castCells_val {μ ν : YoungDiagram} (h : μ = ν) (c : μ.cells) :
    (castCells h c).1 = c.1 := by subst h; rfl

/-- Bridges `robinsonSchensted (stampSuperWord w)` to `TauCeti.rsk m σ` via any strictly monotone
factorization `stampSuperWord w = (List.ofFn σ).map g`. -/
theorem rsk_bridge_of_word {k ℓ m : ℕ} (w : List (Fin k ⊕ Fin ℓ))
    {σ : Equiv.Perm (Fin m)} {g : Fin m → ℕ ×ₗ ℤ} (hg : StrictMono g)
    (hmap : stampSuperWord w = (List.ofFn σ).map g) :
    let rs := robinsonSchensted (stampSuperWord w)
    let htab := isTableauRows_robinsonSchensted_fst (stampSuperWord w)
    let lam := List.tableauShape rs.1 htab
    let ν := YoungDiagram.ofPartition (rsk m σ).1
    ∃ hlam : lam = ν,
      rs.2 = (rsk m σ).2.2.rowWord ∧
      ∀ (i j : ℕ) (hc : (i, j) ∈ lam),
        (rs.1.getD i []).getD j (toLex (0, 0)) =
          g (Fin.cast (YoungDiagram.card_ofPartition _)
            ((rsk m σ).2.1 ⟨(i, j), by
              change (i, j) ∈ ν.cells; rw [← hlam]; exact (YoungDiagram.mem_cells _).mpr hc⟩)) := by
  intro rs htab lam ν
  have hrs : rs = ((robinsonSchensted (List.ofFn σ)).1.map (List.map g),
      (robinsonSchensted (List.ofFn σ)).2) := by
    dsimp only [rs]
    rw [hmap, robinsonSchensted_map_strictMono hg]
  have hrowLens : lam.rowLens = ν.rowLens := by
    rw [List.rowLens_tableauShape, congrArg Prod.fst hrs, List.map_map,
      Equiv.Perm.rowLens_ofPartition_rsk_apply σ]
    congr 1
    ext row
    simp
  have hlam : lam = ν := YoungDiagram.equivListRowLens.injective (Subtype.ext hrowLens)
  refine ⟨hlam, ?_, ?_⟩
  · rw [congrArg Prod.snd hrs, (Equiv.Perm.rowWord_rsk_apply σ).symm]
  · intro i j hc
    have hcν : (i, j) ∈ ν.cells := by rw [← hlam]; exact (YoungDiagram.mem_cells _).mpr hc
    let P_rsk := (rsk m σ).2.1
    let rows₀ := (robinsonSchensted (List.ofFn σ)).1
    have hval := congrArg (fun r : List (List ℕ) ↦ ((r[i]?.getD [])[j]?))
      (Equiv.Perm.map_val_toRows_rsk_apply σ)
    rw [getElem?_getD_getElem?_map_map, getElem?_getD_getElem?_map_map,
      P_rsk.getElem?_getD_getElem?_toRows ⟨(i, j), hcν⟩] at hval
    have hopt : (rows₀[i]?.getD [])[j]? =
        some (Fin.cast (YoungDiagram.card_ofPartition _) (P_rsk ⟨(i, j), hcν⟩)) :=
      Option.map_injective Fin.val_injective hval.symm
    have hrs1 : ((rs.1[i]?.getD [])[j]?) =
        some (g (Fin.cast (YoungDiagram.card_ofPartition _) (P_rsk ⟨(i, j), hcν⟩))) := by
      rw [congrArg Prod.fst hrs, getElem?_getD_getElem?_map_map, hopt, Option.map_some]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hrs1, Option.getD_some]

/-- First coordinate of a strictly monotone map into `ℕ ×ₗ ℤ` is monotone. -/
theorem fst_ofLex_mono {n : ℕ} {g : Fin n → ℕ ×ₗ ℤ} (hg : StrictMono g) :
    Monotone (fun r : Fin n ↦ (ofLex (g r)).1) := by
  intro x y hxy
  dsimp only
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · rcases (lex_lt_iff _ _).mp (hg hlt) with h1 | ⟨h1, _⟩
    · exact le_of_lt h1
    · exact le_of_eq h1

/-- Two entries `a < b` sharing the same even letter code (`< k`) appear in weakly decreasing row
indices (`rowIndex b ≤ rowIndex a`) in `(rsk n σ).2.1`. -/
theorem code_const_rowIndex_le {n k : ℕ} (σ : Equiv.Perm (Fin n))
    {g : Fin n → ℕ ×ₗ ℤ} (hg : StrictMono g)
    (heven_stamp : ∀ r : Fin n, (ofLex (g r)).1 < k → (ofLex (g r)).2 = ((σ⁻¹ r : ℕ) : ℤ))
    {a b : Fin (YoungDiagram.ofPartition (rsk n σ).1).card} (hab : a < b)
    (heq : (ofLex (g (Fin.cast (YoungDiagram.card_ofPartition _) a))).1 =
        (ofLex (g (Fin.cast (YoungDiagram.card_ofPartition _) b))).1)
    (hlt_k : (ofLex (g (Fin.cast (YoungDiagram.card_ofPartition _) b))).1 < k) :
    YoungTableau.rowIndex (rsk n σ).2.1.toTableau b ≤
      YoungTableau.rowIndex (rsk n σ).2.1.toTableau a := by
  have hcard : (YoungDiagram.ofPartition (rsk n σ).1).card = n :=
    YoungDiagram.card_ofPartition _
  have hmono := fst_ofLex_mono hg
  refine fin_interval_step_le hab fun r hr ha_le hle_b ↦ ?_
  have hr_n : r + 1 < n := by omega
  let r₀ : Fin n := ⟨r, by omega⟩
  let r₁ : Fin n := ⟨r + 1, hr_n⟩
  have h1 : (ofLex (g (Fin.cast hcard a))).1 ≤ (ofLex (g r₀)).1 :=
    hmono (Fin.mk_le_mk.mpr ha_le)
  have h2 : (ofLex (g r₀)).1 ≤ (ofLex (g r₁)).1 :=
    hmono (Fin.mk_le_mk.mpr (Nat.le_succ r))
  have h3 : (ofLex (g r₁)).1 ≤ (ofLex (g (Fin.cast hcard b))).1 :=
    hmono (Fin.mk_le_mk.mpr hle_b)
  have hr0_k : (ofLex (g r₀)).1 < k := by omega
  have hr1_k : (ofLex (g r₁)).1 < k := by omega
  have hlex := (lex_lt_iff _ _).mp (hg (show r₀ < r₁ from Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)))
  have hpos_lt : σ⁻¹ r₀ < σ⁻¹ r₁ := by
    rcases hlex with hlt_c | ⟨_, hlt_s⟩
    · omega
    · rw [heven_stamp r₀ hr0_k, heven_stamp r₁ hr1_k] at hlt_s
      exact Fin.lt_def.mpr (Int.ofNat_lt.mp hlt_s)
  exact (rsk_rowIndex_succ_le_iff σ hr_n).mpr hpos_lt

/-- Two entries `a < b` sharing the same odd letter code (`≥ k`) appear in strictly increasing row
indices (`rowIndex a < rowIndex b`) in `(rsk n σ).2.1`. -/
theorem code_const_rowIndex_lt {n k : ℕ} (σ : Equiv.Perm (Fin n))
    {g : Fin n → ℕ ×ₗ ℤ} (hg : StrictMono g)
    (hodd_stamp : ∀ r : Fin n, k ≤ (ofLex (g r)).1 → (ofLex (g r)).2 = -((σ⁻¹ r : ℕ) : ℤ))
    {a b : Fin (YoungDiagram.ofPartition (rsk n σ).1).card} (hab : a < b)
    (heq : (ofLex (g (Fin.cast (YoungDiagram.card_ofPartition _) a))).1 =
        (ofLex (g (Fin.cast (YoungDiagram.card_ofPartition _) b))).1)
    (hge_k : k ≤ (ofLex (g (Fin.cast (YoungDiagram.card_ofPartition _) a))).1) :
    YoungTableau.rowIndex (rsk n σ).2.1.toTableau a <
      YoungTableau.rowIndex (rsk n σ).2.1.toTableau b := by
  have hcard : (YoungDiagram.ofPartition (rsk n σ).1).card = n :=
    YoungDiagram.card_ofPartition _
  have hmono := fst_ofLex_mono hg
  refine fin_interval_step_lt hab fun r hr ha_le hle_b ↦ ?_
  have hr_n : r + 1 < n := by omega
  let r₀ : Fin n := ⟨r, by omega⟩
  let r₁ : Fin n := ⟨r + 1, hr_n⟩
  have h1 : (ofLex (g (Fin.cast hcard a))).1 ≤ (ofLex (g r₀)).1 :=
    hmono (Fin.mk_le_mk.mpr ha_le)
  have h2 : (ofLex (g r₀)).1 ≤ (ofLex (g r₁)).1 :=
    hmono (Fin.mk_le_mk.mpr (Nat.le_succ r))
  have h3 : (ofLex (g r₁)).1 ≤ (ofLex (g (Fin.cast hcard b))).1 :=
    hmono (Fin.mk_le_mk.mpr hle_b)
  have hr0_k : k ≤ (ofLex (g r₀)).1 := by omega
  have hr1_k : k ≤ (ofLex (g r₁)).1 := by omega
  have hlex := (lex_lt_iff _ _).mp (hg (show r₀ < r₁ from Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)))
  have hpos_lt : σ⁻¹ r₁ < σ⁻¹ r₀ := by
    rcases hlex with hlt_c | ⟨_, hlt_s⟩
    · omega
    · rw [hodd_stamp r₀ hr0_k, hodd_stamp r₁ hr1_k] at hlt_s
      exact Fin.lt_def.mpr (Int.ofNat_lt.mp (neg_lt_neg_iff.mp hlt_s))
  exact (rsk_rowIndex_lt_succ_iff σ hr_n).mpr hpos_lt

end Papers.arxiv_2507_22528
