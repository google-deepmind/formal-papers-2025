module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Whiting, "Boundary measurements of
   positive networks on a cylinder of maximal rank 2 and 3", arXiv:2503.19275,
   https://arxiv.org/abs/2503.19275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.SignVariations
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.FinCases

/-!
# Cyclic Sign Variation and Planar Column Principal Angles (Section 4 of arXiv:2503.19275)

Formalization of the cyclic sign variation `cvar` of vectors and matrices and the principal
argument geometry of nonnegative `2 × n` columns from Section 4 ("2xn Case") of David Whiting,
*Boundary measurements of positive networks on a cylinder of maximal rank 2 and 3*,
`arXiv:2503.19275`.

## Main declarations

- `nonzeroList`, `adjSignChanges`, `listSignVar`, `vecSignVar`: sign variation `var(v)` of lists
  and finite vectors, together with `listSignVar_eq_card_filter`.
- `listCvar`, `vecCvar`: cyclic sign variation `cvar(v)`, equivalence with
  the first-nonzero-entry formula, evenness (`even_listCvar`, `even_vecCvar`), rotation, reversal,
  positive rescaling invariance, and combinatorial cone/sign-condition bounds.
- `cyclicMinor`, `cvar`: consecutive cyclic `m x m` minors and matrix cyclic sign variation
  `cvar(M)`, rotation/rescaling invariance, and alternating-minor bound.
- `det2`, `colArg`: planar `2 x 2` determinant and principal argument angle in `[0, pi/2]`, polar
  determinant identity, angle monotonicity equivalence, and nonnegative cone/sum angle bounds.

## Source correspondence

- `main.tex`, lines 66-72 and 553-644.
-/

public section

namespace Papers.arxiv_2503_19275

/-! ### 1. Sign variation `listSignVar` and `vecSignVar` -/

/-- Filter out all zero entries of a real list. -/
@[expose]
noncomputable def nonzeroList (l : List ℝ) : List ℝ :=
  l.filter (· ≠ 0)

theorem nonzeroList_def (l : List ℝ) : nonzeroList l = l.filter (· ≠ 0) := rfl
@[simp] theorem nonzeroList_nil : nonzeroList [] = [] := by simp [nonzeroList]
@[simp] theorem nonzeroList_cons_zero (l : List ℝ) : nonzeroList (0 :: l) = nonzeroList l := by
  simp [nonzeroList]
theorem nonzeroList_cons_of_ne_zero {a : ℝ} (ha : a ≠ 0) (l : List ℝ) :
    nonzeroList (a :: l) = a :: nonzeroList l := by simp [nonzeroList, ha]
theorem mem_nonzeroList {x : ℝ} {l : List ℝ} : x ∈ nonzeroList l ↔ x ∈ l ∧ x ≠ 0 := by
  simp [nonzeroList]
theorem ne_zero_of_mem_nonzeroList {x : ℝ} {l : List ℝ} (hx : x ∈ nonzeroList l) : x ≠ 0 :=
  (mem_nonzeroList.mp hx).2
theorem nonzeroList_append (l₁ l₂ : List ℝ) :
    nonzeroList (l₁ ++ l₂) = nonzeroList l₁ ++ nonzeroList l₂ := by
  simp [nonzeroList, List.filter_append]
theorem nonzeroList_reverse (l : List ℝ) : nonzeroList l.reverse = (nonzeroList l).reverse := by
  simp [nonzeroList, List.filter_reverse]

theorem nonzeroList_map_mul {c : ℝ} (hc : c ≠ 0) (l : List ℝ) :
    nonzeroList (l.map (c * ·)) = (nonzeroList l).map (c * ·) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp [ih]
    · simp [nonzeroList_cons_of_ne_zero ha, nonzeroList_cons_of_ne_zero (mul_ne_zero hc ha), ih]

theorem nonzeroList_eq_self_of_forall_ne_zero {l : List ℝ} (h : ∀ x ∈ l, x ≠ 0) :
    nonzeroList l = l := by
  rw [nonzeroList_def, List.filter_eq_self]; intro x hx; simp [h x hx]

/-- Count adjacent pairs `(a, b)` in a list of reals with `a * b < 0`. -/
@[expose]
noncomputable def adjSignChanges : List ℝ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: tl => (if a * b < 0 then 1 else 0) + adjSignChanges (b :: tl)

@[simp] theorem adjSignChanges_nil : adjSignChanges [] = 0 := rfl
@[simp] theorem adjSignChanges_singleton (a : ℝ) : adjSignChanges [a] = 0 := rfl
theorem adjSignChanges_cons_cons (a b : ℝ) (tl : List ℝ) :
    adjSignChanges (a :: b :: tl) = (if a * b < 0 then 1 else 0) + adjSignChanges (b :: tl) := rfl

theorem adjSignChanges_append_of_ne_nil :
    ∀ (l₁ : List ℝ) (h₁ : l₁ ≠ []) (l₂ : List ℝ) (h₂ : l₂ ≠ []),
      adjSignChanges (l₁ ++ l₂) =
        adjSignChanges l₁ + (if l₁.getLast h₁ * l₂.head h₂ < 0 then 1 else 0) + adjSignChanges l₂
  | [], h₁, _, _ => (h₁ rfl).elim
  | [x], _, y :: tl, _ => by
    simp only [List.singleton_append, adjSignChanges_cons_cons, adjSignChanges_singleton,
      Nat.zero_add, List.getLast_singleton, List.head_cons]
    congr 2
  | x :: y :: rest, _, l₂, h₂ => by
    have hne : y :: rest ≠ [] := List.cons_ne_nil y rest
    have ih := adjSignChanges_append_of_ne_nil (y :: rest) hne l₂ h₂
    have hlast : (x :: y :: rest).getLast (List.cons_ne_nil x _) = (y :: rest).getLast hne := by
      simp
    rw [List.cons_append, List.cons_append, adjSignChanges_cons_cons, ← List.cons_append, ih,
      adjSignChanges_cons_cons, hlast]
    omega

theorem adjSignChanges_append_singleton {l : List ℝ} (hl : l ≠ []) (x : ℝ) :
    adjSignChanges (l ++ [x]) = adjSignChanges l + (if l.getLast hl * x < 0 then 1 else 0) := by
  have h := adjSignChanges_append_of_ne_nil l hl [x] (List.cons_ne_nil x [])
  rw [h, adjSignChanges_singleton, Nat.add_zero, List.head_cons]

theorem adjSignChanges_reverse : ∀ l : List ℝ, adjSignChanges l.reverse = adjSignChanges l
  | [] => rfl
  | [a] => rfl
  | a :: b :: tl => by
    have hrevne : (b :: tl).reverse ≠ [] := by simp
    have hlast : (b :: tl).reverse.getLast hrevne = b := by simp
    rw [List.reverse_cons, adjSignChanges_append_singleton hrevne a,
      adjSignChanges_reverse (b :: tl), hlast, adjSignChanges_cons_cons, mul_comm b a]
    omega

theorem adjSignChanges_map_mul {c : ℝ} (hc : c ≠ 0) :
    ∀ l : List ℝ, adjSignChanges (l.map (c * ·)) = adjSignChanges l
  | [] => rfl
  | [_] => rfl
  | a :: b :: tl => by
    have hc2 : 0 < c * c := mul_self_pos.mpr hc
    have hsign : (c * a) * (c * b) < 0 ↔ a * b < 0 := by
      have hmul : (c * a) * (c * b) = (c * c) * (a * b) := by ring
      rw [hmul, mul_neg_iff]
      exact ⟨fun h ↦ h.elim And.right (fun ⟨h1, _⟩ ↦ by linarith), fun h ↦ Or.inl ⟨hc2, h⟩⟩
    have ih := adjSignChanges_map_mul hc (b :: tl)
    simp only [List.map_cons, adjSignChanges_cons_cons] at ih ⊢
    simp only [hsign, ih]

theorem adjSignChanges_eq_of_pos_mul :
    ∀ (l₁ l₂ : List ℝ), l₁.length = l₂.length →
      (∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), 0 < l₁[i] * l₂[i]) →
      adjSignChanges l₁ = adjSignChanges l₂
  | [], [], _, _ => rfl
  | [_], [_], _, _ => rfl
  | a₁ :: b₁ :: t₁, a₂ :: b₂ :: t₂, hlen, hpos => by
    have ha : 0 < a₁ * a₂ := hpos 0 (by simp) (by simp)
    have hb : 0 < b₁ * b₂ := hpos 1 (by simp) (by simp)
    have hprod : 0 < (a₁ * b₁) * (a₂ * b₂) := by
      have hmul : (a₁ * b₁) * (a₂ * b₂) = (a₁ * a₂) * (b₁ * b₂) := by ring
      rw [hmul]; exact mul_pos ha hb
    have hsign : a₁ * b₁ < 0 ↔ a₂ * b₂ < 0 := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have ih := adjSignChanges_eq_of_pos_mul (b₁ :: t₁) (b₂ :: t₂) (by simpa using hlen)
      (fun i h₁ h₂ ↦ hpos (i + 1) (by simpa using Nat.succ_lt_succ h₁)
        (by simpa using Nat.succ_lt_succ h₂))
    simp only [adjSignChanges_cons_cons, hsign, ih]
  | [], _ :: _, hlen, _ => by simp at hlen
  | [_], [], hlen, _ => by simp at hlen
  | [_], _ :: _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | _ :: _ :: _, [_], hlen, _ => by simp at hlen

theorem adjSignChanges_mod_two_of_forall_ne_zero :
    ∀ (a : ℝ) (tl : List ℝ), (∀ x ∈ a :: tl, x ≠ 0) →
      adjSignChanges (a :: tl) % 2 =
        if a * (a :: tl).getLast (List.cons_ne_nil a tl) < 0 then 1 else 0
  | a, [], hne => by
    have ha2 : ¬ a * a < 0 := not_lt.mpr (mul_self_nonneg a)
    simp [ha2]
  | a, b :: tl, hne => by
    have ha : a ≠ 0 := hne a (by simp)
    have hb : b ≠ 0 := hne b (by simp)
    have hne' : ∀ x ∈ b :: tl, x ≠ 0 := fun x hx ↦ hne x (by simp [hx])
    have hl : (b :: tl).getLast (List.cons_ne_nil b tl) ≠ 0 :=
      hne' _ (List.getLast_mem (List.cons_ne_nil b tl))
    have ih := adjSignChanges_mod_two_of_forall_ne_zero b tl hne'
    have hlast : (a :: b :: tl).getLast (List.cons_ne_nil a _) =
        (b :: tl).getLast (List.cons_ne_nil b tl) := by simp
    rw [adjSignChanges_cons_cons, Nat.add_mod, ih, hlast]
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
      rcases lt_or_gt_of_ne hb with hb_neg | hb_pos <;>
      rcases lt_or_gt_of_ne hl with hl_neg | hl_pos <;>
      split_ifs <;> first | exact (by nlinarith) | rfl

theorem adjSignChanges_eq_length_sub_one_of_alternating :
    ∀ (l : List ℝ), (∀ (i : ℕ) (hi : i + 1 < l.length), l[i] * l[i + 1] < 0) →
      adjSignChanges l = l.length - 1
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: tl, halt => by
    have h0 : a * b < 0 := halt 0 (by simp)
    have ih := adjSignChanges_eq_length_sub_one_of_alternating (b :: tl)
      fun i hi ↦ halt (i + 1) (by simpa using Nat.succ_lt_succ hi)
    rw [adjSignChanges_cons_cons, ite_eq_left h0, ih]
    simp only [List.length_cons, Nat.add_sub_cancel]; omega

/-- Sign variation `var(l)` of a list of reals: number of adjacent sign changes after removing
zeros. -/
@[expose]
noncomputable def listSignVar (l : List ℝ) : ℕ := adjSignChanges (nonzeroList l)
/-- Sign variation `var(v)` of a finite vector `v : Fin n → ℝ`. -/
@[expose]
noncomputable def vecSignVar {n : ℕ} (v : Fin n → ℝ) : ℕ := listSignVar (List.ofFn v)
theorem listSignVar_def (l : List ℝ) : listSignVar l = adjSignChanges (nonzeroList l) := rfl
theorem vecSignVar_def {n : ℕ} (v : Fin n → ℝ) : vecSignVar v = listSignVar (List.ofFn v) := rfl
@[simp] theorem listSignVar_nil : listSignVar [] = 0 := by simp [listSignVar]
@[simp] theorem listSignVar_singleton (a : ℝ) : listSignVar [a] = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [listSignVar]
  · simp [listSignVar, nonzeroList_cons_of_ne_zero ha]
@[simp] theorem listSignVar_zero_cons (l : List ℝ) : listSignVar (0 :: l) = listSignVar l := by
  simp [listSignVar]
theorem listSignVar_cons_of_ne_zero {a : ℝ} (ha : a ≠ 0) (l : List ℝ) :
    listSignVar (a :: l) = adjSignChanges (a :: nonzeroList l) := by
  simp [listSignVar, nonzeroList_cons_of_ne_zero ha]
theorem listSignVar_map_mul {c : ℝ} (hc : c ≠ 0) (l : List ℝ) :
    listSignVar (l.map (c * ·)) = listSignVar l := by
  rw [listSignVar_def, nonzeroList_map_mul hc, adjSignChanges_map_mul hc, ← listSignVar_def]
theorem listSignVar_map_pos_mul {c : ℝ} (hc : 0 < c) (l : List ℝ) :
    listSignVar (l.map (c * ·)) = listSignVar l := listSignVar_map_mul hc.ne' l
theorem vecSignVar_smul_pos {n : ℕ} (v : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    vecSignVar (c • v) = vecSignVar v := by
  rw [vecSignVar_def, vecSignVar_def]
  have hmap : List.ofFn (c • v) = (List.ofFn v).map (c * ·) := by
    apply List.ext_getElem <;> simp
  rw [hmap, listSignVar_map_pos_mul hc]
theorem listSignVar_reverse (l : List ℝ) : listSignVar l.reverse = listSignVar l := by
  rw [listSignVar_def, nonzeroList_reverse, adjSignChanges_reverse, ← listSignVar_def]

/-- `listSignVar` agrees with Mathlib's `List.signVariations`. -/
theorem listSignVar_eq_signVariations (l : List ℝ) :
    listSignVar l = l.signVariations := by
  have haux : ∀ (w : List ℝ), (∀ x ∈ w, x ≠ 0) → adjSignChanges w = w.signVariations := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons a tl ih =>
      cases tl with
      | nil => intro _; simp
      | cons b rest =>
        intro hne
        have ha : a ≠ 0 := hne a (by simp)
        have hb : b ≠ 0 := hne b (by simp)
        have hne' : ∀ x ∈ b :: rest, x ≠ 0 := fun x hx ↦ hne x (by simp [hx])
        rw [adjSignChanges_cons_cons, ih hne', List.signVariations_cons_cons_of_ne_zero rest ha hb]
        have hiff : a * b < 0 ↔ SignType.sign a ≠ SignType.sign b := by
          rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
            rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
          · simp [ha_neg, hb_neg, not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos ha_neg.le hb_neg.le)]
          · simp [ha_neg, hb_pos, mul_neg_of_neg_of_pos ha_neg hb_pos]
          · simp [ha_pos, hb_neg, mul_neg_of_pos_of_neg ha_pos hb_neg]
          · simp [ha_pos, hb_pos, not_lt.mpr (mul_pos ha_pos hb_pos).le]
        by_cases h : a * b < 0
        · rw [ite_eq_left h, ite_eq_right (hiff.mp h)]
          omega
        · rw [ite_eq_right h, ite_eq_left (not_not.mp ((not_iff_not.mpr hiff).mp h)), add_zero,
            Nat.zero_add]
  rw [listSignVar_def, haux (nonzeroList l) (fun x hx ↦ ne_zero_of_mem_nonzeroList hx),
    nonzeroList_def, ← List.signVariations_filter_ne_zero l]
  congr 2

private theorem adjSignChanges_eq_card_filter :
    ∀ (w : List ℝ),
      adjSignChanges w =
        (Finset.univ.filter fun i : Fin (w.length - 1) ↦
          w[i.val]'(by omega) * w[i.val + 1]'(by omega) < 0).card
  | [] => by simp
  | [a] => by simp
  | a :: b :: tl => by
    rw [adjSignChanges_cons_cons, adjSignChanges_eq_card_filter (b :: tl)]
    let p : Fin ((a :: b :: tl).length - 1) → Prop :=
      fun i ↦ (a :: b :: tl)[i.val]'(by omega) * (a :: b :: tl)[i.val + 1]'(by omega) < 0
    let q : Fin ((b :: tl).length - 1) → Prop :=
      fun i ↦ (b :: tl)[i.val]'(by omega) * (b :: tl)[i.val + 1]'(by omega) < 0
    have hlen : (a :: b :: tl).length - 1 = ((b :: tl).length - 1) + 1 := by simp
    let e : Fin ((b :: tl).length - 1 + 1) ≃ Fin ((a :: b :: tl).length - 1) :=
      finCongr hlen.symm
    rw [Finset.card_filter, Finset.card_filter]
    have hsum : (∑ i : Fin ((a :: b :: tl).length - 1), if p i then (1 : ℕ) else 0) =
        ∑ i : Fin ((b :: tl).length - 1 + 1), if p (e i) then 1 else 0 :=
      (Fintype.sum_equiv e (fun i ↦ if p (e i) then 1 else 0)
        (fun i ↦ if p i then 1 else 0) (fun _ ↦ rfl)).symm
    rw [hsum, Fin.sum_univ_succ]
    have h0 : (if p (e 0) then (1 : ℕ) else 0) = if a * b < 0 then 1 else 0 :=
      ite_congr (by simp [p, e]) (fun _ ↦ rfl) (fun _ ↦ rfl)
    have htail :
        (∑ i : Fin ((b :: tl).length - 1), if p (e i.succ) then (1 : ℕ) else 0) =
          ∑ i : Fin ((b :: tl).length - 1), if q i then 1 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ ite_congr (by simp [p, q, e]) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [h0, htail]

theorem listSignVar_eq_card_filter (l : List ℝ) :
    listSignVar l =
      (Finset.univ.filter fun i : Fin ((nonzeroList l).length - 1) ↦
        (nonzeroList l)[i.val]'(by omega) * (nonzeroList l)[i.val + 1]'(by omega) < 0).card :=
  adjSignChanges_eq_card_filter (nonzeroList l)

/-! ### 2. Cyclic sign variation `listCvar` and `vecCvar` -/

/-- Cyclic sign variation `cvar(l)` of a list of reals. -/
@[expose]
noncomputable def listCvar (l : List ℝ) : ℕ :=
  match nonzeroList l with
  | [] => 0
  | a :: tl => adjSignChanges (a :: tl ++ [a])

/-- Cyclic sign variation `cvar(v)` of a finite vector `v : Fin n → ℝ`. -/
@[expose]
noncomputable def vecCvar {n : ℕ} (v : Fin n → ℝ) : ℕ := listCvar (List.ofFn v)

theorem listCvar_def (l : List ℝ) :
    listCvar l = match nonzeroList l with | [] => 0 | a :: tl => adjSignChanges (a :: tl ++ [a]) :=
  rfl
theorem vecCvar_def {n : ℕ} (v : Fin n → ℝ) : vecCvar v = listCvar (List.ofFn v) := rfl
@[simp] theorem listCvar_nil : listCvar [] = 0 := by simp [listCvar]
@[simp] theorem listCvar_singleton (a : ℝ) : listCvar [a] = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [listCvar]
  · simp [listCvar, nonzeroList_cons_of_ne_zero ha, adjSignChanges_cons_cons,
      not_lt.mpr (mul_self_nonneg a)]
@[simp] theorem listCvar_zero_cons (l : List ℝ) : listCvar (0 :: l) = listCvar l := by
  simp [listCvar]

theorem listCvar_eq_zero_of_forall_eq_zero {l : List ℝ} (h : ∀ x ∈ l, x = 0) : listCvar l = 0 := by
  have hnz : nonzeroList l = [] := by
    rw [nonzeroList_def, List.filter_eq_nil_iff]; intro x hx; simp [h x hx]
  rw [listCvar_def, hnz]

theorem vecCvar_zero_eq {n : ℕ} (v : Fin n → ℝ) (hv : v = 0) : vecCvar v = 0 := by
  subst hv; rw [vecCvar_def]
  exact listCvar_eq_zero_of_forall_eq_zero fun x hx ↦ by
    rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩; rfl

theorem vecCvar_eq_listSignVar_first_nonzero {n : ℕ} (v : Fin n → ℝ)
    (k : Fin n) (hk : v k ≠ 0) (hfirst : ∀ j < k, v j = 0) :
    vecCvar v =
      listSignVar
        ((List.ofFn fun i : Fin (n - k.val) ↦ v ⟨k.val + i.val, by omega⟩) ++ [v k]) := by
  have hsplit : List.ofFn v = (List.ofFn fun j : Fin k.val ↦ v ⟨j.val, by omega⟩) ++
      (List.ofFn fun i : Fin (n - k.val) ↦ v ⟨k.val + i.val, by omega⟩) := by
    apply List.ext_getElem
    · simp
    · intro idx h₁ h₂
      simp only [List.getElem_ofFn]
      by_cases hlt : idx < k.val
      · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
      · have hlen : (List.ofFn fun j : Fin k.val ↦ v ⟨j.val, by omega⟩).length = k.val :=
          List.length_ofFn
        rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hlt), List.getElem_ofFn]
        exact congrArg v (Fin.ext (by dsimp; omega))
  have htake_nz : nonzeroList (List.ofFn fun j : Fin k.val ↦ v ⟨j.val, by omega⟩) = [] := by
    rw [nonzeroList_def, List.filter_eq_nil_iff]; intro x hx
    rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
    have hjlt : (⟨j.val, by omega⟩ : Fin n) < k := j.isLt
    simp [hfirst _ hjlt]
  have hdrop_eq : (List.ofFn fun i : Fin (n - k.val) ↦ v ⟨k.val + i.val, by omega⟩) =
      v k :: List.ofFn fun i : Fin (n - k.val - 1) ↦ v ⟨k.val + 1 + i.val, by omega⟩ := by
    apply List.ext_getElem
    · simp; omega
    · intro idx h₁ h₂
      rcases idx with _ | idx
      · simp
      · simp only [List.getElem_ofFn, List.getElem_cons_succ]
        exact congrArg v (Fin.ext (by dsimp; omega))
  rw [vecCvar_def, listCvar_def, hsplit, nonzeroList_append, htake_nz, List.nil_append,
    hdrop_eq, nonzeroList_cons_of_ne_zero hk]
  dsimp only
  rw [listSignVar_def, nonzeroList_append, nonzeroList_cons_of_ne_zero hk,
    nonzeroList_cons_of_ne_zero hk, nonzeroList_nil, List.cons_append]

theorem even_listCvar (l : List ℝ) : Even (listCvar l) := by
  rw [listCvar_def]
  cases hnz : nonzeroList l with
  | nil => exact Even.zero
  | cons a tl =>
    have hall : ∀ x ∈ a :: (tl ++ [a]), x ≠ 0 := by
      intro x hx; simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · exact ne_zero_of_mem_nonzeroList (hnz ▸ List.mem_cons_self)
      · exact ne_zero_of_mem_nonzeroList (hnz ▸ List.mem_cons_of_mem a hx)
      · simp only [List.not_mem_nil, or_false] at hx; subst hx
        exact ne_zero_of_mem_nonzeroList (hnz ▸ List.mem_cons_self)
    have hmod := adjSignChanges_mod_two_of_forall_ne_zero a (tl ++ [a]) hall
    have hlast : (a :: (tl ++ [a])).getLast (List.cons_ne_nil a _) = a := by simp
    rw [hlast, ite_eq_right (not_lt.mpr (mul_self_nonneg a))] at hmod
    exact Nat.even_iff.mpr hmod

theorem even_vecCvar {n : ℕ} (v : Fin n → ℝ) : Even (vecCvar v) := even_listCvar (List.ofFn v)

theorem listCvar_rotate_one (l : List ℝ) : listCvar (l.rotate 1) = listCvar l := by
  cases l with
  | nil => simp
  | cons x xs =>
    rw [List.rotate_cons_succ, List.rotate_zero]
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [listCvar_def, nonzeroList_append, nonzeroList_cons_zero, nonzeroList_nil,
        List.append_nil]
    · simp only [listCvar_def, nonzeroList_append, nonzeroList_cons_of_ne_zero hx, nonzeroList_nil]
      cases hnz : nonzeroList xs with
      | nil => simp
      | cons b bs =>
        have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
        have hne_bx : b :: bs ++ [x] ≠ [] := List.cons_ne_nil b _
        have h1 : adjSignChanges ((b :: bs ++ [x]) ++ [b]) = adjSignChanges (b :: bs) +
            (if (b :: bs).getLast hne * x < 0 then 1 else 0) + (if x * b < 0 then 1 else 0) := by
          rw [adjSignChanges_append_singleton hne_bx b,
            adjSignChanges_append_singleton hne x]; simp
        have h2 : adjSignChanges ((x :: b :: bs) ++ [x]) = (if x * b < 0 then 1 else 0) +
            adjSignChanges (b :: bs) + (if (b :: bs).getLast hne * x < 0 then 1 else 0) := by
          rw [List.cons_append, List.cons_append, adjSignChanges_cons_cons, ← List.cons_append,
            adjSignChanges_append_singleton hne x]; omega
        change adjSignChanges ((b :: bs ++ [x]) ++ [b]) = adjSignChanges ((x :: b :: bs) ++ [x])
        rw [h1, h2]; omega

theorem listCvar_rotate (l : List ℝ) : ∀ k : ℕ, listCvar (l.rotate k) = listCvar l
  | 0 => by simp
  | k + 1 => by rw [← List.rotate_rotate, listCvar_rotate_one, listCvar_rotate l k]

theorem listCvar_reverse (l : List ℝ) : listCvar l.reverse = listCvar l := by
  rw [listCvar_def, listCvar_def, nonzeroList_reverse]
  cases hnz : nonzeroList l with
  | nil => simp
  | cons a tl =>
    cases hrev : tl.reverse with
    | nil => have htl : tl = [] := List.reverse_eq_nil_iff.mp hrev; subst htl; simp
    | cons b bs =>
      have hne_a : a :: tl ≠ [] := List.cons_ne_nil a tl
      have hne_ba : b :: bs ++ [a] ≠ [] := List.cons_ne_nil b _
      have htl : tl = bs.reverse ++ [b] := by simpa using congrArg List.reverse hrev
      have hrev_eq : (a :: tl).reverse = (b :: bs) ++ [a] := by simp [List.reverse_cons, hrev]
      rw [hrev_eq]
      change adjSignChanges ((b :: bs ++ [a]) ++ [b]) = adjSignChanges ((a :: tl) ++ [a])
      have h1 : adjSignChanges ((b :: bs ++ [a]) ++ [b]) =
          adjSignChanges (b :: bs ++ [a]) + (if a * b < 0 then 1 else 0) := by
        rw [adjSignChanges_append_singleton hne_ba b]; simp
      have h2 : adjSignChanges ((a :: tl) ++ [a]) =
          adjSignChanges (a :: tl) + (if b * a < 0 then 1 else 0) := by
        rw [adjSignChanges_append_singleton hne_a a,
          show (a :: tl).getLast hne_a = b from by simp [htl]]
      rw [h1, h2, ← hrev_eq, adjSignChanges_reverse, mul_comm a b]

private theorem list_ofFn_comp_finRotate {α : Type*} {n : ℕ} (v : Fin n → α) :
    List.ofFn (v ∘ finRotate n) = (List.ofFn v).rotate 1 := by
  cases n with
  | zero => simp
  | succ m =>
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_rotate, List.length_ofFn]
      refine congrArg v (Fin.ext ?_)
      simp only [finRotate_apply, Fin.val_add_one]
      split_ifs with hi
      · have him : i = m := Fin.mk.inj hi; subst him; simp
      · have hilt : i + 1 < m + 1 := by
          have hne : i ≠ m := fun heq ↦ hi (Fin.ext heq)
          simp only [List.length_ofFn] at h₁; omega
        rw [Nat.mod_eq_of_lt hilt]

theorem vecCvar_comp_finRotate {n : ℕ} (v : Fin n → ℝ) :
    vecCvar (v ∘ finRotate n) = vecCvar v := by
  rw [vecCvar_def, list_ofFn_comp_finRotate, listCvar_rotate_one, ← vecCvar_def]

theorem vecCvar_comp_finRotate_symm {n : ℕ} (v : Fin n → ℝ) :
    vecCvar (v ∘ (finRotate n).symm) = vecCvar v := by
  have h : (v ∘ (finRotate n).symm) ∘ finRotate n = v := by
    ext i; exact congrArg v ((finRotate n).symm_apply_apply i)
  conv_rhs => rw [← h, vecCvar_comp_finRotate]

theorem listCvar_eq_of_same_sign (l₁ l₂ : List ℝ) (hlen : l₁.length = l₂.length)
    (hsame : ∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length),
      (l₁[i] = 0 ∧ l₂[i] = 0) ∨ 0 < l₁[i] * l₂[i]) :
    listCvar l₁ = listCvar l₂ := by
  have hnz : ∀ (a₁ a₂ : List ℝ), a₁.length = a₂.length →
      (∀ (i : ℕ) (h₁ : i < a₁.length) (h₂ : i < a₂.length),
        (a₁[i] = 0 ∧ a₂[i] = 0) ∨ 0 < a₁[i] * a₂[i]) →
      (nonzeroList a₁).length = (nonzeroList a₂).length ∧
        ∀ (i : ℕ) (h₁ : i < (nonzeroList a₁).length) (h₂ : i < (nonzeroList a₂).length),
          0 < (nonzeroList a₁)[i] * (nonzeroList a₂)[i] := by
    intro a₁; induction a₁ with
    | nil => intro a₂ hl _; cases a₂ <;> [simp; simp at hl]
    | cons x xs ih =>
      intro a₂ hl hp; cases a₂ with
      | nil => simp at hl
      | cons y ys =>
        have ih' := ih ys (by simpa using hl) fun i h₁ h₂ ↦
          hp (i + 1) (by simpa using Nat.succ_lt_succ h₁) (by simpa using Nat.succ_lt_succ h₂)
        rcases hp 0 (by simp) (by simp) with ⟨rfl, rfl⟩ | hpos
        · simpa using ih'
        · have hx : x ≠ 0 := fun h ↦ by subst h; simp at hpos
          have hy : y ≠ 0 := fun h ↦ by subst h; simp at hpos
          rw [nonzeroList_cons_of_ne_zero hx, nonzeroList_cons_of_ne_zero hy]
          refine ⟨by simpa using ih'.1, fun i h₁ h₂ ↦ ?_⟩
          rcases i with _ | i
          · exact hpos
          · exact ih'.2 i (by simpa using h₁) (by simpa using h₂)
  obtain ⟨hlnz, hpnz⟩ := hnz l₁ l₂ hlen hsame
  rw [listCvar_def, listCvar_def]
  cases hn₁ : nonzeroList l₁ with
  | nil => cases hn₂ : nonzeroList l₂ <;> simp_all
  | cons a₁ t₁ =>
    cases hn₂ : nonzeroList l₂ with
    | nil => simp [hn₁, hn₂] at hlnz
    | cons a₂ t₂ =>
      dsimp only
      apply adjSignChanges_eq_of_pos_mul _ _ (by simpa [hn₁, hn₂] using hlnz)
      intro i hi₁ hi₂
      have hlen12 : t₁.length = t₂.length := by simpa [hn₁, hn₂] using hlnz
      have hi_cases : i < (a₁ :: t₁).length ∨ i = (a₁ :: t₁).length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hi₁ ⊢; omega
      rcases hi_cases with hilt | rfl
      · have hilt₂ : i < (a₂ :: t₂).length := by simpa [hlen12] using hilt
        rw [List.getElem_append_left hilt, List.getElem_append_left hilt₂]
        simpa [hn₁, hn₂] using hpnz i (hn₁ ▸ hilt) (hn₂ ▸ hilt₂)
      · have heq : (a₁ :: t₁).length = (a₂ :: t₂).length := by simp [hlen12]
        have hl1 : (a₁ :: t₁ ++ [a₁])[(a₁ :: t₁).length] = a₁ := by simp
        have hl2 : (a₂ :: t₂ ++ [a₂])[(a₁ :: t₁).length] = a₂ := by simp [heq]
        rw [hl1, hl2]
        simpa [hn₁, hn₂] using hpnz 0 (by simp [hn₁]) (by simp [hn₂])

theorem vecCvar_pos_rescale {n : ℕ} (v c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    vecCvar (fun i ↦ c i * v i) = vecCvar v := by
  rw [vecCvar_def, vecCvar_def]
  apply listCvar_eq_of_same_sign _ _ (by simp)
  intro i h₁ h₂
  simp only [List.length_ofFn] at h₂
  simp only [List.getElem_ofFn]
  rcases eq_or_ne (v ⟨i, h₂⟩) 0 with hv | hv
  · exact Or.inl ⟨by simp [hv], hv⟩
  · exact Or.inr (by have := hc ⟨i, h₂⟩; nlinarith [mul_self_pos.mpr hv])

theorem listCvar_map_neg (l : List ℝ) : listCvar (l.map (- ·)) = listCvar l := by
  have hmap : l.map (- ·) = l.map ((-1 : ℝ) * ·) := List.map_congr_left fun x _ ↦ by ring
  rw [hmap, listCvar_def, nonzeroList_map_mul (by norm_num : (-1 : ℝ) ≠ 0)]
  cases hnz : nonzeroList l with
  | nil => simp [listCvar_def, hnz]
  | cons a tl =>
    rw [listCvar_def, hnz]; dsimp only
    simpa [List.map_cons, List.map_append] using
      adjSignChanges_map_mul (by norm_num : (-1 : ℝ) ≠ 0) (a :: tl ++ [a])

private theorem adjSignChanges_eq_zero_iff_of_forall_ne_zero :
    ∀ (a : ℝ) (tl : List ℝ), (∀ x ∈ a :: tl, x ≠ 0) →
      (adjSignChanges (a :: tl) = 0 ↔ (∀ x ∈ a :: tl, 0 < x) ∨ (∀ x ∈ a :: tl, x < 0))
  | a, [], hne => by
    simp only [adjSignChanges_singleton, List.mem_singleton, forall_eq, true_iff]
    exact (lt_or_gt_of_ne (hne a (by simp))).symm
  | a, b :: tl, hne => by
    have ha : a ≠ 0 := hne a (by simp)
    have hne' : ∀ x ∈ b :: tl, x ≠ 0 := fun x hx ↦ hne x (by simp [hx])
    rw [adjSignChanges_cons_cons, Nat.add_eq_zero_iff,
      adjSignChanges_eq_zero_iff_of_forall_ne_zero b tl hne']
    constructor
    · rintro ⟨hif, hpos | hneg⟩
      · have hnab : ¬ a * b < 0 := fun h ↦ by simp [h] at hif
        left; intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact (lt_or_gt_of_ne ha).resolve_left fun han ↦
            hnab (mul_neg_of_neg_of_pos han (hpos b (by simp)))
        · exact hpos x hx'
      · have hnab : ¬ a * b < 0 := fun h ↦ by simp [h] at hif
        right; intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact (lt_or_gt_of_ne ha).resolve_right fun hap ↦
            hnab (mul_neg_of_pos_of_neg hap (hneg b (by simp)))
        · exact hneg x hx'
    · rintro (hpos | hneg)
      · exact ⟨by simp [not_lt.mpr (mul_nonneg (hpos a (by simp)).le (hpos b (by simp)).le)],
          Or.inl fun x hx ↦ hpos x (by simp [hx])⟩
      · exact ⟨by simp [not_lt.mpr
            (mul_nonneg_of_nonpos_of_nonpos (hneg a (by simp)).le (hneg b (by simp)).le)],
          Or.inr fun x hx ↦ hneg x (by simp [hx])⟩

theorem listCvar_eq_zero_iff (l : List ℝ) :
    listCvar l = 0 ↔ (∀ x ∈ l, 0 ≤ x) ∨ (∀ x ∈ l, x ≤ 0) := by
  rw [listCvar_def]
  cases hnz : nonzeroList l with
  | nil =>
    have hz : ∀ x ∈ l, x = 0 := fun x hx ↦ by
      by_contra h; have hm := mem_nonzeroList.mpr ⟨hx, h⟩; rw [hnz] at hm; simp at hm
    simp only [true_iff]; exact Or.inl fun x hx ↦ (hz x hx).ge
  | cons a tl =>
    have hall : ∀ x ∈ a :: (tl ++ [a]), x ≠ 0 := by
      intro x hx; simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · exact ne_zero_of_mem_nonzeroList (hnz ▸ List.mem_cons_self)
      · exact ne_zero_of_mem_nonzeroList (hnz ▸ List.mem_cons_of_mem a hx)
      · simp only [List.not_mem_nil, or_false] at hx; subst hx
        exact ne_zero_of_mem_nonzeroList (hnz ▸ List.mem_cons_self)
    dsimp only
    rw [List.cons_append, adjSignChanges_eq_zero_iff_of_forall_ne_zero a (tl ++ [a]) hall]
    have hmem : ∀ x ∈ a :: (tl ++ [a]), x ∈ l := by
      intro x hx; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact (mem_nonzeroList.mp (hnz ▸ List.mem_cons_self)).1
      · exact (mem_nonzeroList.mp (hnz ▸ List.mem_cons_of_mem a hx)).1
      · exact (mem_nonzeroList.mp (hnz ▸ List.mem_cons_self)).1
    constructor
    · rintro (hpos | hneg)
      · exact Or.inl fun x hx ↦ (eq_or_ne x 0).elim (fun h ↦ h.ge)
          fun h ↦ (hpos x (List.mem_append_left [a] (hnz ▸ mem_nonzeroList.mpr ⟨hx, h⟩))).le
      · exact Or.inr fun x hx ↦ (eq_or_ne x 0).elim (fun h ↦ h.le)
          fun h ↦ (hneg x (List.mem_append_left [a] (hnz ▸ mem_nonzeroList.mpr ⟨hx, h⟩))).le
    · rintro (hnonneg | hnonpos)
      · exact Or.inl fun x hx ↦ lt_of_le_of_ne (hnonneg x (hmem x hx)) (hall x hx).symm
      · exact Or.inr fun x hx ↦ lt_of_le_of_ne (hnonpos x (hmem x hx)) (hall x hx)

theorem vecCvar_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) :
    vecCvar v = 0 ↔ (∀ i, 0 ≤ v i) ∨ (∀ i, v i ≤ 0) := by
  rw [vecCvar_def, listCvar_eq_zero_iff]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

theorem listCvar_le_two_of_length_le_two {l : List ℝ} (hl : l.length ≤ 2) : listCvar l ≤ 2 := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, tl⟩⟩⟩
  · simp
  · simp
  · rw [listCvar_def]
    rcases eq_or_ne x 0 with rfl | hx <;> rcases eq_or_ne y 0 with rfl | hy
    · simp
    · simp [nonzeroList_cons_of_ne_zero hy, adjSignChanges_cons_cons,
        not_lt.mpr (mul_self_nonneg y)]
    · simp [nonzeroList_cons_of_ne_zero hx, adjSignChanges_cons_cons,
        not_lt.mpr (mul_self_nonneg x)]
    · simp only [nonzeroList_cons_of_ne_zero hx, nonzeroList_cons_of_ne_zero hy, nonzeroList_nil,
        List.cons_append, List.nil_append, adjSignChanges_cons_cons, adjSignChanges_singleton,
        add_zero]
      by_cases hxy : x * y < 0 <;> simp [hxy, mul_comm y x]
  · simp at hl

theorem listCvar_insert_zero (l₁ l₂ : List ℝ) :
    listCvar (l₁ ++ 0 :: l₂) = listCvar (l₁ ++ l₂) := by
  rw [← listCvar_rotate (l₁ ++ 0 :: l₂) l₁.length, ← listCvar_rotate (l₁ ++ l₂) l₁.length,
    List.rotate_append_length_eq, List.rotate_append_length_eq, List.cons_append,
    listCvar_zero_cons]

theorem listCvar_cons_eq_of_pos_heads {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (nz : List ℝ) :
    adjSignChanges (x :: nz ++ [x]) = adjSignChanges (z :: nz ++ [y]) := by
  cases nz with
  | nil =>
    simp [adjSignChanges_cons_cons, not_lt.mpr (mul_self_nonneg x), not_lt.mpr (mul_pos hz hy).le]
  | cons f fs =>
    have hne : f :: fs ≠ [] := List.cons_ne_nil f fs
    have hxf : x * f < 0 ↔ z * f < 0 := by
      rcases lt_trichotomy f 0 with hf | rfl | hf
      · exact ⟨fun _ ↦ mul_neg_of_pos_of_neg hz hf, fun _ ↦ mul_neg_of_pos_of_neg hx hf⟩
      · simp
      · exact ⟨fun h ↦ (not_lt.mpr (mul_pos hx hf).le h).elim,
          fun h ↦ (not_lt.mpr (mul_pos hz hf).le h).elim⟩
    have hlx : (f :: fs).getLast hne * x < 0 ↔ (f :: fs).getLast hne * y < 0 := by
      rcases lt_trichotomy ((f :: fs).getLast hne) 0 with hl | hl | hl
      · exact ⟨fun _ ↦ mul_neg_of_neg_of_pos hl hy, fun _ ↦ mul_neg_of_neg_of_pos hl hx⟩
      · simp [hl]
      · exact ⟨fun h ↦ (not_lt.mpr (mul_pos hl hx).le h).elim,
          fun h ↦ (not_lt.mpr (mul_pos hl hy).le h).elim⟩
    have hL : adjSignChanges ((x :: f :: fs) ++ [x]) = (if x * f < 0 then 1 else 0) +
        adjSignChanges (f :: fs) + (if (f :: fs).getLast hne * x < 0 then 1 else 0) := by
      rw [List.cons_append, List.cons_append, adjSignChanges_cons_cons, ← List.cons_append,
        adjSignChanges_append_singleton hne x, Nat.add_assoc]
    have hR : adjSignChanges ((z :: f :: fs) ++ [y]) = (if z * f < 0 then 1 else 0) +
        adjSignChanges (f :: fs) + (if (f :: fs).getLast hne * y < 0 then 1 else 0) := by
      rw [List.cons_append, List.cons_append, adjSignChanges_cons_cons, ← List.cons_append,
        adjSignChanges_append_singleton hne y, Nat.add_assoc]
    rw [hL, hR]; simp only [hxf, hlx]

private theorem listCvar_cons_cons_eq_of_nonneg {a b c : ℝ} (rest : List ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h0 : c = 0 ↔ a = 0 ∧ b = 0) :
    listCvar (c :: rest) = listCvar (a :: b :: rest) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · obtain ⟨rfl, rfl⟩ := h0.mp rfl; simp
  · have hc_pos : 0 < c := lt_of_le_of_ne hc hc0.symm
    have hab : a ≠ 0 ∨ b ≠ 0 := by by_contra h; push Not at h; exact hc0 (h0.mpr h)
    rcases eq_or_ne a 0 with rfl | ha0
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (hab.resolve_left (by simp)).symm
      rw [listCvar_zero_cons, listCvar_def, listCvar_def, nonzeroList_cons_of_ne_zero hc0,
        nonzeroList_cons_of_ne_zero hb_pos.ne']
      exact listCvar_cons_eq_of_pos_heads hc_pos hb_pos hb_pos (nonzeroList rest)
    · rcases eq_or_ne b 0 with rfl | hb0
      · have ha_pos : 0 < a := lt_of_le_of_ne ha ha0.symm
        rw [listCvar_def, listCvar_def, nonzeroList_cons_of_ne_zero hc0,
          nonzeroList_cons_of_ne_zero ha0, nonzeroList_cons_zero]
        exact listCvar_cons_eq_of_pos_heads hc_pos ha_pos ha_pos (nonzeroList rest)
      · have ha_pos : 0 < a := lt_of_le_of_ne ha ha0.symm
        have hb_pos : 0 < b := lt_of_le_of_ne hb hb0.symm
        rw [listCvar_def, listCvar_def, nonzeroList_cons_of_ne_zero hc0,
          nonzeroList_cons_of_ne_zero ha0, nonzeroList_cons_of_ne_zero hb0]; dsimp only
        have hR : adjSignChanges ((a :: b :: nonzeroList rest) ++ [a]) =
            adjSignChanges ((b :: nonzeroList rest) ++ [a]) := by
          rw [List.cons_append, List.cons_append, adjSignChanges_cons_cons,
            ite_eq_right (not_lt.mpr (mul_pos ha_pos hb_pos).le), zero_add, ← List.cons_append]
        rw [hR]; exact listCvar_cons_eq_of_pos_heads hc_pos ha_pos hb_pos (nonzeroList rest)

theorem listCvar_cons_cons_eq_of_same_sign {a b c : ℝ} (rest : List ℝ)
    (hsame :
      (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ (c = 0 ↔ a = 0 ∧ b = 0)) ∨
      (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0 ∧ (c = 0 ↔ a = 0 ∧ b = 0))) :
    listCvar (c :: rest) = listCvar (a :: b :: rest) := by
  rcases hsame with ⟨ha, hb, hc, h0⟩ | ⟨ha, hb, hc, h0⟩
  · exact listCvar_cons_cons_eq_of_nonneg rest ha hb hc h0
  · simpa [← List.map_cons, listCvar_map_neg] using
      listCvar_cons_cons_eq_of_nonneg (rest.map (- ·))
        (neg_nonneg.mpr ha) (neg_nonneg.mpr hb) (neg_nonneg.mpr hc) (by simp [neg_eq_zero, h0])

private theorem listCvar_cons_cons_le_of_neg_pos {a b c : ℝ} (rest : List ℝ)
    (ha : a < 0) (hb : 0 < b) :
    listCvar (c :: rest) ≤ listCvar (a :: b :: rest) := by
  have hab : a * b < 0 := mul_neg_of_neg_of_pos ha hb
  cases hnz : nonzeroList rest with
  | nil =>
    have hc_zero : listCvar (c :: rest) = 0 := by
      rcases eq_or_ne c 0 with rfl | hc0
      · simp [listCvar_def, hnz]
      · rw [listCvar_def, nonzeroList_cons_of_ne_zero hc0, hnz]
        simp [adjSignChanges_cons_cons, not_lt.mpr (mul_self_nonneg c)]
    rw [hc_zero]; exact Nat.zero_le _
  | cons f tl =>
    have hf : f ≠ 0 := ne_zero_of_mem_nonzeroList (hnz ▸ List.mem_cons_self)
    cases tl with
    | nil =>
      have hrhs : listCvar (a :: b :: rest) = 2 := by
        rw [listCvar_def, nonzeroList_cons_of_ne_zero ha.ne, nonzeroList_cons_of_ne_zero hb.ne',
          hnz]; dsimp only
        rw [List.cons_append, List.cons_append, adjSignChanges_cons_cons, ite_eq_left hab,
          List.singleton_append, adjSignChanges_cons_cons, adjSignChanges_cons_cons,
          adjSignChanges_singleton]
        rcases lt_or_gt_of_ne hf with hfn | hfp
        · simp [mul_neg_of_pos_of_neg hb hfn,
            not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hfn.le ha.le)]
        · simp [not_lt.mpr (mul_nonneg hb.le hfp.le), mul_neg_of_pos_of_neg hfp ha]
      rw [hrhs]
      rcases eq_or_ne c 0 with rfl | hc0
      · simp [listCvar_def, hnz, adjSignChanges_cons_cons, not_lt.mpr (mul_self_nonneg f)]
      · simp only [listCvar_def, nonzeroList_cons_of_ne_zero hc0, hnz, List.cons_append,
          List.nil_append, adjSignChanges_cons_cons, adjSignChanges_singleton]
        by_cases hcf : c * f < 0 <;> by_cases hfc : f * c < 0 <;> simp [hcf, hfc]
    | cons m ms =>
      have hne_nz : f :: m :: ms ≠ [] := List.cons_ne_nil f _
      let last := (f :: m :: ms).getLast hne_nz
      have hrhs : listCvar (a :: b :: rest) = 1 + (if b * f < 0 then 1 else 0) +
          adjSignChanges (f :: m :: ms) + (if last * a < 0 then 1 else 0) := by
        rw [listCvar_def, nonzeroList_cons_of_ne_zero ha.ne, nonzeroList_cons_of_ne_zero hb.ne',
          hnz]; dsimp only
        rw [List.cons_append, List.cons_append, adjSignChanges_cons_cons, ite_eq_left hab,
          List.cons_append, adjSignChanges_cons_cons, ← List.cons_append,
          adjSignChanges_append_singleton hne_nz a]
        dsimp only [last]; omega
      rw [hrhs]
      rcases eq_or_ne c 0 with rfl | hc0
      · rw [listCvar_zero_cons, listCvar_def, hnz]; dsimp only
        rw [adjSignChanges_append_singleton hne_nz f]; split_ifs <;> omega
      · rw [listCvar_def, nonzeroList_cons_of_ne_zero hc0, hnz]; dsimp only
        rw [List.cons_append, List.cons_append, adjSignChanges_cons_cons, ← List.cons_append,
          adjSignChanges_append_singleton hne_nz c]
        have hlast_eq : (f :: m :: ms).getLast hne_nz = last := rfl
        rw [hlast_eq]
        by_cases hcf : c * f < 0 <;> by_cases hlc : last * c < 0
        · have hfl : 0 < f * last := by nlinarith [mul_self_pos.mpr hc0]
          have hbf_or_la : b * f < 0 ∨ last * a < 0 := by by_contra h; push Not at h; nlinarith
          rcases hbf_or_la with hbf | hla
          · simp [hcf, hlc, hbf]; omega
          · simp [hcf, hlc, hla]; omega
        · simp [hcf, hlc]; omega
        · simp [hcf, hlc]; omega
        · simp [hcf, hlc]; omega

theorem listCvar_cons_cons_le_of_sign_cond {a b c : ℝ} (rest : List ℝ)
    (hpos : 0 ≤ a → 0 ≤ b → 0 ≤ c ∧ (c = 0 ↔ a = 0 ∧ b = 0))
    (hneg : a ≤ 0 → b ≤ 0 → c ≤ 0 ∧ (c = 0 ↔ a = 0 ∧ b = 0)) :
    listCvar (c :: rest) ≤ listCvar (a :: b :: rest) := by
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos <;>
    rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
  · exact (listCvar_cons_cons_eq_of_same_sign rest (Or.inr
      ⟨ha_neg.le, hb_neg.le, hneg ha_neg.le hb_neg.le⟩)).le
  · exact (listCvar_cons_cons_eq_of_same_sign rest (Or.inr
      ⟨ha_neg.le, le_rfl, hneg ha_neg.le le_rfl⟩)).le
  · exact listCvar_cons_cons_le_of_neg_pos rest ha_neg hb_pos
  · exact (listCvar_cons_cons_eq_of_same_sign rest (Or.inr
      ⟨le_rfl, hb_neg.le, hneg le_rfl hb_neg.le⟩)).le
  · exact (listCvar_cons_cons_eq_of_same_sign rest (Or.inl ⟨le_rfl, le_rfl, hpos le_rfl le_rfl⟩)).le
  · exact (listCvar_cons_cons_eq_of_same_sign rest (Or.inl
      ⟨le_rfl, hb_pos.le, hpos le_rfl hb_pos.le⟩)).le
  · simpa [← List.map_cons, listCvar_map_neg] using
      listCvar_cons_cons_le_of_neg_pos (c := -c) (rest.map (- ·))
        (neg_lt_zero.mpr ha_pos) (neg_pos.mpr hb_neg)
  · exact (listCvar_cons_cons_eq_of_same_sign rest (Or.inl
      ⟨ha_pos.le, le_rfl, hpos ha_pos.le le_rfl⟩)).le
  · exact (listCvar_cons_cons_eq_of_same_sign rest (Or.inl
      ⟨ha_pos.le, hb_pos.le, hpos ha_pos.le hb_pos.le⟩)).le

/-! ### 3. Matrix cyclic sign variation `cyclicMinor` and `cvar` -/

/-- Consecutive `m × m` minor `\Delta_i` of an `m × n` matrix taken cyclically modulo `n`. -/
@[expose]
noncomputable def cyclicMinor {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) : ℝ :=
  (Matrix.of fun (r k : Fin m) ↦
    M r ⟨(i.val + k.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩).det

/-- Cyclic sign variation `cvar(M)` of an `m × n` real matrix. -/
@[expose]
noncomputable def cvar {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  vecCvar (cyclicMinor M)

theorem cyclicMinor_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    cyclicMinor M i = (Matrix.of fun (r k : Fin m) ↦
      M r ⟨(i.val + k.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩).det := rfl
theorem cvar_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : cvar M = vecCvar (cyclicMinor M) := rfl
theorem even_cvar {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Even (cvar M) :=
  even_vecCvar (cyclicMinor M)

private theorem finRotate_val_eq_add_one_mod {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    cases m with
    | zero => have hi0 : i = 0 := Fin.ext (by omega); subst hi0; simp
    | succ k =>
      have := i.neZero; rw [finRotate_apply, Fin.val_add]
      have h1 : ((1 : Fin (k + 2)) : ℕ) = 1 := rfl; rw [h1]

theorem cyclicMinor_fin_two {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℝ) (i : Fin n) :
    cyclicMinor M i = M 0 i * M 1 (finRotate n i) - M 1 i * M 0 (finRotate n i) := by
  rw [cyclicMinor_def, Matrix.det_fin_two]
  have h0 : (⟨(i.val + (0 : Fin 2).val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :
      Fin n) = i := by ext; simp [Nat.mod_eq_of_lt i.isLt]
  have h1 : (⟨(i.val + (1 : Fin 2).val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :
      Fin n) = finRotate n i := by ext; exact (finRotate_val_eq_add_one_mod i).symm
  simp only [Matrix.of_apply, h0, h1]; ring

theorem cvar_one_fin2 : cvar (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  rw [cvar_def, vecCvar_def]
  have hcm0 : cyclicMinor (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = 1 := by
    rw [cyclicMinor_fin_two, show finRotate 2 0 = 1 by decide]; norm_num
  have hcm1 : cyclicMinor (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = -1 := by
    rw [cyclicMinor_fin_two, show finRotate 2 1 = 0 by decide]; norm_num
  have hlist : List.ofFn (cyclicMinor (1 : Matrix (Fin 2) (Fin 2) ℝ)) = [1, -1] := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂; rcases i with _ | _ | i <;> [exact hcm0; exact hcm1; simp at h₂]
  rw [hlist, listCvar_def, nonzeroList_cons_of_ne_zero one_ne_zero,
    nonzeroList_cons_of_ne_zero (by norm_num), nonzeroList_nil]; dsimp only
  simp only [List.cons_append, List.nil_append, adjSignChanges_cons_cons, adjSignChanges_singleton]
  norm_num

theorem cvar_submatrix_finRotate {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    cvar (M.submatrix id (finRotate n)) = cvar M := by
  have hcm : cyclicMinor (M.submatrix id (finRotate n)) = cyclicMinor M ∘ finRotate n := by
    ext i; simp only [cyclicMinor_def, Function.comp_apply, Matrix.submatrix_apply, id_eq]
    congr 1; ext r k; refine congrArg (M r) (Fin.ext ?_)
    rw [finRotate_val_eq_add_one_mod]; dsimp only
    rw [finRotate_val_eq_add_one_mod, Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
  rw [cvar_def, hcm, vecCvar_comp_finRotate, ← cvar_def]

theorem cvar_submatrix_finRotate_symm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    cvar (M.submatrix id (finRotate n).symm) = cvar M := by
  have h : (M.submatrix id (finRotate n).symm).submatrix id (finRotate n) = M := by
    ext r j; exact congrArg (M r) ((finRotate n).symm_apply_apply j)
  conv_rhs => rw [← h, cvar_submatrix_finRotate]

theorem cvar_pos_rescale_cols {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin n → ℝ) (hc : ∀ j, 0 < c j) :
    cvar (Matrix.of fun r j ↦ c j * M r j) = cvar M := by
  let p : Fin n → ℝ := fun i ↦
    ∏ k : Fin m, c ⟨(i.val + k.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  have hcm : cyclicMinor (Matrix.of fun r j ↦ c j * M r j) = fun i ↦ p i * cyclicMinor M i := by
    ext i; simp only [cyclicMinor_def, Matrix.of_apply]
    have hmul : (Matrix.of fun r k : Fin m ↦
        c ⟨(i.val + k.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ *
          M r ⟨(i.val + k.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) =
        (Matrix.of fun r k : Fin m ↦
          M r ⟨(i.val + k.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) *
          Matrix.diagonal (fun k : Fin m ↦
            c ⟨(i.val + k.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
      ext r k; simp [Matrix.mul_diagonal, mul_comm]
    rw [hmul, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  rw [cvar_def, hcm, vecCvar_pos_rescale _ _ (fun i ↦ Finset.prod_pos fun k _ ↦ hc _), ← cvar_def]

theorem cvar_eq_col_card_of_alternating {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (halt : ∀ i : Fin n, cyclicMinor M i * cyclicMinor M (finRotate n i) < 0) :
    cvar M = n := by
  cases n with
  | zero => rw [cvar_def, vecCvar_def]; simp
  | succ k =>
    let v := cyclicMinor M
    have hvne : ∀ i : Fin (k + 1), v i ≠ 0 := fun i hi ↦ by have h := halt i; simp [v, hi] at h
    have hnz : nonzeroList (List.ofFn v) = List.ofFn v :=
      nonzeroList_eq_self_of_forall_ne_zero fun x hx ↦ by
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact hvne i
    have hhd : List.ofFn v = v 0 :: List.ofFn (fun i : Fin k ↦ v i.succ) := by
      apply List.ext_getElem <;> simp
    rw [cvar_def, vecCvar_def, listCvar_def, hnz, hhd]; dsimp only; rw [← hhd]
    have halt_list : ∀ (i : ℕ) (hi : i + 1 < (List.ofFn v ++ [v 0]).length),
        (List.ofFn v ++ [v 0])[i] * (List.ofFn v ++ [v 0])[i + 1] < 0 := by
      intro i hi
      simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil] at hi
      have hi_lt : i < k + 1 := by omega
      rw [List.getElem_append_left (by simp [hi_lt]), List.getElem_ofFn]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi_lt) with hi_k | hi_eq
      · rw [List.getElem_append_left (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
        have hrot : finRotate (k + 1) ⟨i, hi_lt⟩ = ⟨i + 1, by omega⟩ := by
          ext; rw [finRotate_val_eq_add_one_mod]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
        simpa [v, hrot] using halt ⟨i, hi_lt⟩
      · subst hi_eq
        have hlast : (List.ofFn v ++ [v 0])[i + 1]'(by simp) = v 0 := by
          rw [List.getElem_append_right (by rw [List.length_ofFn])]; simp
        have hrot : finRotate (i + 1) ⟨i, hi_lt⟩ = 0 := by
          ext; rw [finRotate_val_eq_add_one_mod, Nat.mod_self]; rfl
        rw [hlast]; simpa [v, hrot] using halt ⟨i, hi_lt⟩
    rw [adjSignChanges_eq_length_sub_one_of_alternating _ halt_list]; simp

theorem cvar_le_two_of_le_two {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (hn : n ≤ 2) : cvar M ≤ 2 :=
  listCvar_le_two_of_length_le_two (by simpa using hn)

/-! ### 4. Principal argument `colArg` and `2 × n` geometry -/

/-- Oriented `2 × 2` determinant of two column vectors in `ℝ²`. -/
@[expose]
def det2 (u w : Fin 2 → ℝ) : ℝ := u 0 * w 1 - u 1 * w 0
/-- Principal argument in `(-π, π]` of a vector in `ℝ²`, computed via `Complex.arg`. -/
@[expose]
noncomputable def colArg (v : Fin 2 → ℝ) : ℝ := Complex.arg ⟨v 0, v 1⟩

theorem det2_def (u w : Fin 2 → ℝ) : det2 u w = u 0 * w 1 - u 1 * w 0 := rfl
theorem colArg_def (v : Fin 2 → ℝ) : colArg v = Complex.arg ⟨v 0, v 1⟩ := rfl
theorem det2_self (u : Fin 2 → ℝ) : det2 u u = 0 := by simp [det2, mul_comm]
theorem det2_swap (u w : Fin 2 → ℝ) : det2 u w = -det2 w u := by simp [det2]; ring
theorem det2_smul_left (a : ℝ) (u w : Fin 2 → ℝ) : det2 (a • u) w = a * det2 u w := by
  simp [det2]; ring
theorem det2_smul_right (a : ℝ) (u w : Fin 2 → ℝ) : det2 u (a • w) = a * det2 u w := by
  simp [det2]; ring
theorem det2_add_left (u₁ u₂ w : Fin 2 → ℝ) :
    det2 (u₁ + u₂) w = det2 u₁ w + det2 u₂ w := by simp [det2]; ring
theorem det2_add_right (u w₁ w₂ : Fin 2 → ℝ) :
    det2 u (w₁ + w₂) = det2 u w₁ + det2 u w₂ := by simp [det2]; ring
theorem cyclicMinor_eq_det2 {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℝ) (i : Fin n) :
    cyclicMinor M i = det2 (fun r ↦ M r i) (fun r ↦ M r (finRotate n i)) := by
  rw [cyclicMinor_fin_two, det2_def]

theorem colArg_mem_Icc {v : Fin 2 → ℝ} (hv0 : 0 ≤ v 0) (hv1 : 0 ≤ v 1) :
    colArg v ∈ Set.Icc 0 (Real.pi / 2) :=
  ⟨Complex.arg_nonneg_iff.mpr hv1, (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hv0)).2⟩

theorem det2_eq_norm_mul_sin_sub (u w : Fin 2 → ℝ) :
    det2 u w = ‖(⟨u 0, u 1⟩ : ℂ)‖ * ‖(⟨w 0, w 1⟩ : ℂ)‖ * Real.sin (colArg w - colArg u) := by
  let zu : ℂ := ⟨u 0, u 1⟩; let zw : ℂ := ⟨w 0, w 1⟩
  have hu0 : u 0 = ‖zu‖ * Real.cos (colArg u) := (Complex.norm_mul_cos_arg zu).symm
  have hu1 : u 1 = ‖zu‖ * Real.sin (colArg u) := (Complex.norm_mul_sin_arg zu).symm
  have hw0 : w 0 = ‖zw‖ * Real.cos (colArg w) := (Complex.norm_mul_cos_arg zw).symm
  have hw1 : w 1 = ‖zw‖ * Real.sin (colArg w) := (Complex.norm_mul_sin_arg zw).symm
  conv_lhs => rw [det2_def, hu0, hu1, hw0, hw1]
  rw [Real.sin_sub]; dsimp only [zu, zw]; ring

private theorem complex_mk_ne_zero_of_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    (⟨v 0, v 1⟩ : ℂ) ≠ 0 := fun h ↦
  hv (by ext r; fin_cases r <;> [exact congrArg Complex.re h; exact congrArg Complex.im h])

theorem colArg_lt_iff_det2_pos {u w : Fin 2 → ℝ}
    (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu : u ≠ 0)
    (hw0 : 0 ≤ w 0) (hw1 : 0 ≤ w 1) (hw : w ≠ 0) :
    colArg u < colArg w ↔ 0 < det2 u w := by
  have hzu : 0 < ‖(⟨u 0, u 1⟩ : ℂ)‖ := norm_pos_iff.mpr (complex_mk_ne_zero_of_ne_zero hu)
  have hzw : 0 < ‖(⟨w 0, w 1⟩ : ℂ)‖ := norm_pos_iff.mpr (complex_mk_ne_zero_of_ne_zero hw)
  have hiu := colArg_mem_Icc hu0 hu1; have hiw := colArg_mem_Icc hw0 hw1
  rw [det2_eq_norm_mul_sin_sub]
  have hprod : 0 < ‖(⟨u 0, u 1⟩ : ℂ)‖ * ‖(⟨w 0, w 1⟩ : ℂ)‖ := mul_pos hzu hzw
  constructor
  · intro hlt
    exact mul_pos hprod (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt)
      (by linarith [hiu.1, hiw.2, Real.pi_pos]))
  · intro hdet
    have hsin : 0 < Real.sin (colArg w - colArg u) := by
      by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonneg_of_nonpos hprod.le hle]
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · simp [heq] at hsin
    · have hneg : 0 < Real.sin (colArg u - colArg w) :=
        Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith [hiu.2, hiw.1, Real.pi_pos])
      have hsin_neg : Real.sin (colArg w - colArg u) = -Real.sin (colArg u - colArg w) := by
        rw [← Real.sin_neg, neg_sub]
      linarith

theorem colArg_eq_iff_det2_eq_zero {u w : Fin 2 → ℝ}
    (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu : u ≠ 0)
    (hw0 : 0 ≤ w 0) (hw1 : 0 ≤ w 1) (hw : w ≠ 0) :
    colArg u = colArg w ↔ det2 u w = 0 := by
  have h1 := colArg_lt_iff_det2_pos hu0 hu1 hu hw0 hw1 hw
  have h2 := colArg_lt_iff_det2_pos hw0 hw1 hw hu0 hu1 hu
  rw [det2_swap] at h2
  constructor
  · intro heq; linarith [h1.not.mp (by simp [heq]), h2.not.mp (by simp [heq])]
  · intro hdet; linarith [h1.not.mpr (by simp [hdet]), h2.not.mpr (by simp [hdet])]

theorem colArg_le_iff_det2_nonneg {u w : Fin 2 → ℝ}
    (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu : u ≠ 0)
    (hw0 : 0 ≤ w 0) (hw1 : 0 ≤ w 1) (hw : w ≠ 0) :
    colArg u ≤ colArg w ↔ 0 ≤ det2 u w := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq,
    colArg_lt_iff_det2_pos hu0 hu1 hu hw0 hw1 hw,
    colArg_eq_iff_det2_eq_zero hu0 hu1 hu hw0 hw1 hw]
  tauto

theorem exists_pos_smul_of_colArg_eq {u w : Fin 2 → ℝ}
    (hu : u ≠ 0) (hw : w ≠ 0) (harg : colArg u = colArg w) :
    ∃ a > 0, ∀ r, w r = a * u r := by
  let zu : ℂ := ⟨u 0, u 1⟩; let zw : ℂ := ⟨w 0, w 1⟩
  have hzu : 0 < ‖zu‖ := norm_pos_iff.mpr (complex_mk_ne_zero_of_ne_zero hu)
  have hzw : 0 < ‖zw‖ := norm_pos_iff.mpr (complex_mk_ne_zero_of_ne_zero hw)
  refine ⟨‖zw‖ / ‖zu‖, div_pos hzw hzu, fun r ↦ ?_⟩
  fin_cases r
  · have hu0 : u 0 = ‖zu‖ * Real.cos (colArg u) := (Complex.norm_mul_cos_arg zu).symm
    have hw0 : w 0 = ‖zw‖ * Real.cos (colArg w) := (Complex.norm_mul_cos_arg zw).symm
    change w 0 = ‖zw‖ / ‖zu‖ * u 0; rw [hw0, hu0, ← harg]; field_simp [hzu.ne']
  · have hu1 : u 1 = ‖zu‖ * Real.sin (colArg u) := (Complex.norm_mul_sin_arg zu).symm
    have hw1 : w 1 = ‖zw‖ * Real.sin (colArg w) := (Complex.norm_mul_sin_arg zw).symm
    change w 1 = ‖zw‖ / ‖zu‖ * u 1; rw [hw1, hu1, ← harg]; field_simp [hzu.ne']

theorem colArg_linear_comb_between {u w : Fin 2 → ℝ}
    (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu : u ≠ 0)
    (hw0 : 0 ≤ w 0) (hw1 : 0 ≤ w 1) (hw : w ≠ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a • u + b • w ≠ 0) :
    (colArg u ≤ colArg w →
      colArg u ≤ colArg (a • u + b • w) ∧ colArg (a • u + b • w) ≤ colArg w) ∧
    (colArg w ≤ colArg u →
      colArg w ≤ colArg (a • u + b • w) ∧ colArg (a • u + b • w) ≤ colArg u) := by
  have hv0 : 0 ≤ (a • u + b • w) 0 := add_nonneg (mul_nonneg ha hu0) (mul_nonneg hb hw0)
  have hv1 : 0 ≤ (a • u + b • w) 1 := add_nonneg (mul_nonneg ha hu1) (mul_nonneg hb hw1)
  have hd1 : det2 u (a • u + b • w) = b * det2 u w := by
    rw [det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add]
  have hd2 : det2 (a • u + b • w) w = a * det2 u w := by
    rw [det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero]
  constructor
  · intro hle
    have hdet : 0 ≤ det2 u w := (colArg_le_iff_det2_nonneg hu0 hu1 hu hw0 hw1 hw).mp hle
    exact ⟨(colArg_le_iff_det2_nonneg hu0 hu1 hu hv0 hv1 hne).mpr
        (by rw [hd1]; exact mul_nonneg hb hdet),
      (colArg_le_iff_det2_nonneg hv0 hv1 hne hw0 hw1 hw).mpr
        (by rw [hd2]; exact mul_nonneg ha hdet)⟩
  · intro hle
    have hdet : 0 ≤ det2 w u := (colArg_le_iff_det2_nonneg hw0 hw1 hw hu0 hu1 hu).mp hle
    have hdet' : det2 u w ≤ 0 := by rw [det2_swap] at hdet; linarith
    exact ⟨(colArg_le_iff_det2_nonneg hw0 hw1 hw hv0 hv1 hne).mpr
        (by rw [det2_swap, hd2]; nlinarith),
      (colArg_le_iff_det2_nonneg hv0 hv1 hne hu0 hu1 hu).mpr
        (by rw [det2_swap, hd1]; nlinarith)⟩

theorem colArg_add_between {u w : Fin 2 → ℝ}
    (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu : u ≠ 0)
    (hw0 : 0 ≤ w 0) (hw1 : 0 ≤ w 1) (hw : w ≠ 0) :
    u + w ≠ 0 ∧
      (colArg u ≤ colArg w → colArg u ≤ colArg (u + w) ∧ colArg (u + w) ≤ colArg w) ∧
      (colArg w ≤ colArg u → colArg w ≤ colArg (u + w) ∧ colArg (u + w) ≤ colArg u) := by
  have hne : u + w ≠ 0 := fun hsum ↦ hu (by
    ext r; have hr : u r + w r = 0 := congrFun hsum r
    fin_cases r <;> dsimp at hr ⊢ <;> change _ = (0 : ℝ) <;> linarith)
  have h1 : (1 : ℝ) • u + (1 : ℝ) • w = u + w := by simp
  have hcomb := colArg_linear_comb_between hu0 hu1 hu hw0 hw1 hw zero_le_one zero_le_one
    (h1.symm ▸ hne)
  rw [h1] at hcomb
  exact ⟨hne, hcomb⟩

end Papers.arxiv_2503_19275
