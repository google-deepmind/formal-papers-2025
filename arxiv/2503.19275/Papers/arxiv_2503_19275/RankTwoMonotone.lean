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

public import Papers.arxiv_2503_19275.BaseMatrices
public import Papers.arxiv_2503_19275.SignVariation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Monotone Column Reduction (`Lemma 4.7`) for `2 × n` Matrices

This module proves Lemma 4.7 (`lem_2xm_reduction`) and supporting
cyclic sign-variation lemmas from Section 4 of David Whiting, *Boundary
measurements of positive networks on a cylinder of maximal rank 2 and 3* (`arXiv:2503.19275`).
-/

public section

namespace Papers.arxiv_2503_19275

section ListCvarHelpers

theorem adjSignChanges_tail_le : ∀ (l : List ℝ), adjSignChanges l.tail ≤ adjSignChanges l
  | [] => le_rfl
  | [_] => le_rfl
  | _ :: b :: tl => by
    simp only [List.tail_cons, adjSignChanges_cons_cons]
    exact Nat.le_add_left _ _

private theorem listCvar_le_of_zero_or_eq_aux :
    ∀ (l₁ l₂ : List ℝ), l₁.length = l₂.length →
      (∀ k (h₁ : k < l₁.length) (h₂ : k < l₂.length), l₁[k] = 0 ∨ l₁[k] = l₂[k]) →
      ∀ (prev : ℝ),
        (prev = 0 → adjSignChanges (nonzeroList l₁) ≤ adjSignChanges (nonzeroList l₂)) ∧
        (prev ≠ 0 → adjSignChanges (prev :: nonzeroList l₁) ≤
          adjSignChanges (prev :: nonzeroList l₂))
  | [], [], _, _, prev => ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  | a :: xs, b :: ys, hlen, hcond, prev => by
    have hlen' : xs.length = ys.length := Nat.succ.inj hlen
    have hcond' : ∀ k (h₁ : k < xs.length) (h₂ : k < ys.length), xs[k] = 0 ∨ xs[k] = ys[k] :=
      fun k h₁ h₂ ↦ hcond (k + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)
    have hab : a = 0 ∨ a = b := hcond 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    rcases hab with rfl | rfl
    · rw [nonzeroList_cons_zero]
      rcases eq_or_ne b 0 with rfl | hb0
      · rw [nonzeroList_cons_zero]
        exact listCvar_le_of_zero_or_eq_aux xs ys hlen' hcond' prev
      · rw [nonzeroList_cons_of_ne_zero hb0]
        constructor
        · intro hp0
          have ih0 := (listCvar_le_of_zero_or_eq_aux xs ys hlen' hcond' 0).1 rfl
          have htail : adjSignChanges (nonzeroList ys) ≤ adjSignChanges (b :: nonzeroList ys) := by
            simpa using adjSignChanges_tail_le (b :: nonzeroList ys)
          exact ih0.trans htail
        · intro hpne
          have ihb := (listCvar_le_of_zero_or_eq_aux xs ys hlen' hcond' prev).2 hpne
          by_cases hpb : prev * b < 0
          · simp only [adjSignChanges_cons_cons, hpb, ↓reduceIte] at ⊢
            have hle1 : adjSignChanges (prev :: nonzeroList ys) ≤
                1 + adjSignChanges (nonzeroList ys) := by
              cases hnzy : nonzeroList ys with
              | nil => simp
              | cons y ys' => simp only [adjSignChanges_cons_cons]; split_ifs <;> omega
            have hle2 : adjSignChanges (nonzeroList ys) ≤ adjSignChanges (b :: nonzeroList ys) := by
              simpa using adjSignChanges_tail_le (b :: nonzeroList ys)
            omega
          · have hpos : 0 < prev * b :=
              lt_of_le_of_ne (not_lt.mp hpb) (mul_ne_zero hpne hb0).symm
            have heq_head : adjSignChanges (prev :: nonzeroList ys) =
                adjSignChanges (b :: nonzeroList ys) := by
              cases hnzy : nonzeroList ys with
              | nil => simp
              | cons y ys' =>
                simp only [adjSignChanges_cons_cons]
                have hiff : prev * y < 0 ↔ b * y < 0 := by
                  rcases lt_or_gt_of_ne hpne with hp | hp
                  · have hb : b < 0 := neg_of_mul_pos_right hpos hp.le
                    rcases lt_trichotomy y 0 with hy | rfl | hy
                    · simp [not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hp.le hy.le),
                        not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hb.le hy.le)]
                    · simp
                    · simp [mul_neg_of_neg_of_pos hp hy, mul_neg_of_neg_of_pos hb hy]
                  · have hb : 0 < b := pos_of_mul_pos_right hpos hp.le
                    rcases lt_trichotomy y 0 with hy | rfl | hy
                    · simp [mul_neg_of_pos_of_neg hp hy, mul_neg_of_pos_of_neg hb hy]
                    · simp
                    · simp [not_lt.mpr (mul_pos hp hy).le, not_lt.mpr (mul_pos hb hy).le]
                simp only [hiff]
            simp only [adjSignChanges_cons_cons, hpb, ↓reduceIte, zero_add]
            rw [← heq_head]
            exact ihb
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [nonzeroList_cons_zero, nonzeroList_cons_zero]
        exact listCvar_le_of_zero_or_eq_aux xs ys hlen' hcond' prev
      · rw [nonzeroList_cons_of_ne_zero ha0, nonzeroList_cons_of_ne_zero ha0]
        have iha := (listCvar_le_of_zero_or_eq_aux xs ys hlen' hcond' a).2 ha0
        refine ⟨fun _ ↦ iha, fun _ ↦ ?_⟩
        simp only [adjSignChanges_cons_cons]
        omega

theorem listCvar_le_of_zero_or_eq :
    ∀ (l₁ l₂ : List ℝ), l₁.length = l₂.length →
      (∀ k (h₁ : k < l₁.length) (h₂ : k < l₂.length), l₁[k] = 0 ∨ l₁[k] = l₂[k]) →
      listCvar l₁ ≤ listCvar l₂
  | [], [], _, _ => le_rfl
  | a :: xs, b :: ys, hlen, hcond => by
    have hab : a = 0 ∨ a = b := hcond 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hlen' : xs.length = ys.length := Nat.succ.inj hlen
    have hcond' : ∀ k (h₁ : k < xs.length) (h₂ : k < ys.length), xs[k] = 0 ∨ xs[k] = ys[k] :=
      fun k h₁ h₂ ↦ hcond (k + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [listCvar_zero_cons]
      rcases eq_or_ne b 0 with rfl | hb0
      · rw [listCvar_zero_cons]; exact listCvar_le_of_zero_or_eq xs ys hlen' hcond'
      · cases hnz : nonzeroList xs with
        | nil => simp [listCvar_def, hnz]
        | cons c cs =>
          have hne_c : c :: cs ≠ [] := List.cons_ne_nil c cs
          have h0 := (listCvar_le_of_zero_or_eq_aux xs ys hlen' hcond' 0).1 rfl
          rw [hnz] at h0
          have h1 : listCvar xs ≤ adjSignChanges (c :: cs) + 1 := by
            rw [listCvar_def, hnz]; dsimp only
            rw [adjSignChanges_append_singleton hne_c c]
            split_ifs <;> omega
          have h2 : adjSignChanges (nonzeroList ys) ≤ listCvar (b :: ys) := by
            rw [listCvar_def (b :: ys), nonzeroList_cons_of_ne_zero hb0]; dsimp only
            cases hnzy : nonzeroList ys with
            | nil => simp
            | cons d ds =>
              have hne_d : d :: ds ≠ [] := List.cons_ne_nil d ds
              have htail : adjSignChanges ((d :: ds) ++ [b]) ≤
                  adjSignChanges (b :: (d :: ds) ++ [b]) :=
                adjSignChanges_tail_le (b :: (d :: ds) ++ [b])
              rw [adjSignChanges_append_singleton hne_d b] at htail
              omega
          have hev1 : Even (listCvar xs) := even_listCvar xs
          have hev2 : Even (listCvar (b :: ys)) := even_listCvar (b :: ys)
          rcases hev1 with ⟨k₁, hk₁⟩
          rcases hev2 with ⟨k₂, hk₂⟩
          omega
    · obtain rfl : a = b := hab.resolve_left ha0
      rw [listCvar_def (a :: xs), listCvar_def (a :: ys),
        nonzeroList_cons_of_ne_zero ha0, nonzeroList_cons_of_ne_zero ha0]
      dsimp only
      have h1 := (listCvar_le_of_zero_or_eq_aux (xs ++ [a]) (ys ++ [a])
        (by simp [hlen']) (fun k hk₁ hk₂ ↦ by
          simp only [List.length_append, List.length_singleton] at hk₁ hk₂
          by_cases hlt : k < xs.length
          · rw [List.getElem_append_left hlt, List.getElem_append_left (hlen' ▸ hlt)]
            exact hcond' k hlt (hlen' ▸ hlt)
          · have hk_eq : k = xs.length := by omega
            subst hk_eq
            rw [List.getElem_append_right le_rfl,
              List.getElem_append_right (hlen' ▸ le_rfl)]
            simp [hlen']) a).2 ha0
      have hnz_app1 : nonzeroList (xs ++ [a]) = nonzeroList xs ++ [a] := by
        rw [nonzeroList_append, nonzeroList_cons_of_ne_zero ha0, nonzeroList_nil]
      have hnz_app2 : nonzeroList (ys ++ [a]) = nonzeroList ys ++ [a] := by
        rw [nonzeroList_append, nonzeroList_cons_of_ne_zero ha0, nonzeroList_nil]
      rwa [hnz_app1, hnz_app2, ← List.cons_append, ← List.cons_append] at h1

theorem listCvar_cons_le_of_neg_mul {a b c : ℝ} (rest : List ℝ)
    (hab : a * b < 0) :
    listCvar (c :: rest) ≤ listCvar (a :: b :: rest) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab.ne
  have hb : b ≠ 0 := right_ne_zero_of_mul hab.ne
  rcases eq_or_ne c 0 with rfl | hc
  · rw [listCvar_zero_cons]
    cases hnz : nonzeroList rest with
    | nil => simp [listCvar_def, hnz]
    | cons f tl =>
      rw [listCvar_def (a :: b :: rest), nonzeroList_cons_of_ne_zero ha,
        nonzeroList_cons_of_ne_zero hb, hnz]
      dsimp only
      rw [listCvar_def rest, hnz]; dsimp only
      have hne_nz : f :: tl ≠ [] := List.cons_ne_nil f tl
      have hRHS : adjSignChanges ((a :: b :: f :: tl) ++ [a]) =
          1 + ((if b * f < 0 then 1 else 0) + (adjSignChanges (f :: tl) +
            if (f :: tl).getLast hne_nz * a < 0 then 1 else 0)) := by
        rw [List.cons_append, List.cons_append, adjSignChanges_cons_cons, ite_eq_left hab,
          List.cons_append, adjSignChanges_cons_cons, ← List.cons_append,
          adjSignChanges_append_singleton hne_nz a]
      rw [hRHS, adjSignChanges_append_singleton hne_nz f]
      split_ifs <;> omega
  · cases hnz : nonzeroList rest with
    | nil =>
      rw [listCvar_def, nonzeroList_cons_of_ne_zero hc, hnz]
      simp [adjSignChanges_cons_cons, not_lt.mpr (mul_self_nonneg c)]
    | cons f tl =>
      have hf : f ≠ 0 := ne_zero_of_mem_nonzeroList (hnz ▸ List.mem_cons_self)
      have hne_nz : f :: tl ≠ [] := List.cons_ne_nil f tl
      have hlast_mem : (f :: tl).getLast hne_nz ∈ nonzeroList rest := by
        rw [hnz]; exact List.getLast_mem hne_nz
      have hlast_ne : (f :: tl).getLast hne_nz ≠ 0 := ne_zero_of_mem_nonzeroList hlast_mem
      rw [listCvar_def (a :: b :: rest), nonzeroList_cons_of_ne_zero ha,
        nonzeroList_cons_of_ne_zero hb, hnz]
      dsimp only
      rw [listCvar_def (c :: rest), nonzeroList_cons_of_ne_zero hc, hnz]; dsimp only
      have hRHS : adjSignChanges ((a :: b :: f :: tl) ++ [a]) =
          1 + ((if b * f < 0 then 1 else 0) + (adjSignChanges (f :: tl) +
            if (f :: tl).getLast hne_nz * a < 0 then 1 else 0)) := by
        rw [List.cons_append, List.cons_append, adjSignChanges_cons_cons, ite_eq_left hab,
          List.cons_append, adjSignChanges_cons_cons, ← List.cons_append,
          adjSignChanges_append_singleton hne_nz a]
      have hLHS : adjSignChanges ((c :: f :: tl) ++ [c]) =
          (if c * f < 0 then 1 else 0) + (adjSignChanges (f :: tl) +
            if (f :: tl).getLast hne_nz * c < 0 then 1 else 0) := by
        rw [List.cons_append, List.cons_append, adjSignChanges_cons_cons, ← List.cons_append,
          adjSignChanges_append_singleton hne_nz c]
      rw [hRHS, hLHS]
      by_cases hbf : b * f < 0
      · split_ifs <;> omega
      · by_cases hla : (f :: tl).getLast hne_nz * a < 0
        · split_ifs <;> omega
        · have hbf_pos : 0 < b * f :=
            lt_of_le_of_ne (not_lt.mp hbf) (mul_ne_zero hb hf).symm
          have hla_pos : 0 < (f :: tl).getLast hne_nz * a :=
            lt_of_le_of_ne (not_lt.mp hla) (mul_ne_zero hlast_ne ha).symm
          have hfl_neg : f * (f :: tl).getLast hne_nz < 0 := by
            have hprod : (a * b) * (b * f) * ((f :: tl).getLast hne_nz * a) < 0 :=
              mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hab hbf_pos) hla_pos
            have heq : (a * b) * (b * f) * ((f :: tl).getLast hne_nz * a) =
                (a * b) ^ 2 * (f * (f :: tl).getLast hne_nz) := by ring
            rw [heq] at hprod
            exact neg_of_mul_neg_right hprod (sq_nonneg (a * b))
          have hcf_hlc : (c * f) * ((f :: tl).getLast hne_nz * c) < 0 := by
            have heq : (c * f) * ((f :: tl).getLast hne_nz * c) =
                c ^ 2 * (f * (f :: tl).getLast hne_nz) := by ring
            rw [heq]
            exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) hfl_neg
          by_cases hcf : c * f < 0
          · have hlc : ¬ ((f :: tl).getLast hne_nz * c < 0) :=
              fun h ↦ absurd (mul_pos_of_neg_of_neg hcf h) (not_lt.mpr hcf_hlc.le)
            simp only [hbf, hla, hcf, hlc, ↓reduceIte]
            omega
          · split_ifs <;> omega

theorem listCvar_cons_le_two_of_neg_mul {a b c : ℝ} (rest : List ℝ)
    (hab : a * b < 0) (hle : listCvar (a :: b :: rest) ≤ 2) :
    listCvar (c :: rest) ≤ 2 :=
  (listCvar_cons_le_of_neg_mul rest hab).trans hle

theorem listCvar_le_cons (c : ℝ) (l : List ℝ) : listCvar l ≤ listCvar (c :: l) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [listCvar_zero_cons]
  · cases hnz : nonzeroList l with
    | nil => simp [listCvar_def, hnz]
    | cons f tl =>
      have hne_nz : f :: tl ≠ [] := List.cons_ne_nil f tl
      rw [listCvar_def l, hnz]; dsimp only
      rw [listCvar_def (c :: l), nonzeroList_cons_of_ne_zero hc, hnz]; dsimp only
      rw [adjSignChanges_append_singleton hne_nz f]
      rw [List.cons_append, List.cons_append, adjSignChanges_cons_cons, ← List.cons_append,
        adjSignChanges_append_singleton hne_nz c]
      by_cases hlf : (f :: tl).getLast hne_nz * f < 0
      · have hcf_hlc : (c * f) * ((f :: tl).getLast hne_nz * c) < 0 := by
          have heq : (c * f) * ((f :: tl).getLast hne_nz * c) =
              c ^ 2 * ((f :: tl).getLast hne_nz * f) := by ring
          rw [heq]
          exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) hlf
        by_cases hcf : c * f < 0
        · simp only [hlf, hcf, ↓reduceIte]
          omega
        · have hlc : (f :: tl).getLast hne_nz * c < 0 := by
            by_contra hnot
            exact absurd (mul_nonneg (not_lt.mp hcf) (not_lt.mp hnot)) (not_le.mpr hcf_hlc)
          simp only [hlf, hcf, hlc, ↓reduceIte]
          omega
      · split_ifs <;> omega

end ListCvarHelpers

section Lemma47

theorem finRotate_val_of_lt_last {n : ℕ} (i : Fin (n + 1)) (hi : i.val < n) :
    (finRotate (n + 1) i).val = i.val + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [finRotate_apply, Fin.val_add]
    have h1 : ((1 : Fin (m + 2)) : ℕ) = 1 := rfl
    rw [h1, Nat.mod_eq_of_lt (by omega)]

theorem finRotate_val_mod {n : ℕ} [NeZero n] (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    cases m with
    | zero => have hi0 : i = 0 := Fin.ext (by omega); subst hi0; simp
    | succ k =>
      rw [finRotate_apply, Fin.val_add]
      have h1 : ((1 : Fin (k + 2)) : ℕ) = 1 := rfl
      rw [h1]

theorem cvar_colShift_iterate {m n : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) :
    cvar (colShift^[k] M) = cvar M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', colShift_def, cvar_submatrix_finRotate_symm, ih]

theorem cvar_colDelete_one_eq_of_monotone {n : ℕ} (M : Matrix (Fin 2) (Fin (n + 3)) ℝ)
    (hM : IsNonnegMatrix M) (hnz : ∀ j : Fin (n + 3), M.col j ≠ 0)
    (hmono :
      (colArg (M.col 0) ≤ colArg (M.col ⟨1, by omega⟩) ∧
        colArg (M.col ⟨1, by omega⟩) ≤ colArg (M.col ⟨2, by omega⟩)) ∨
      (colArg (M.col ⟨2, by omega⟩) ≤ colArg (M.col ⟨1, by omega⟩) ∧
        colArg (M.col ⟨1, by omega⟩) ≤ colArg (M.col 0))) :
    cvar (colDelete M ⟨1, by omega⟩) = cvar M := by
  let i₁ : Fin (n + 3) := ⟨1, by omega⟩
  let i₂ : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : finRotate (n + 3) 0 = i₁ := Fin.ext (by rw [finRotate_val_mod]; simp [i₁])
  have h12 : finRotate (n + 3) i₁ = i₂ := Fin.ext (by rw [finRotate_val_mod]; simp [i₁, i₂])
  have h01_del : finRotate (n + 2) 0 = ⟨1, by omega⟩ := Fin.ext (by rw [finRotate_val_mod]; simp)
  have hsucc0 : i₁.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (by simp [i₁])
  have hsucc1 : i₁.succAbove ⟨1, by omega⟩ = i₂ :=
    Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp [i₁])
  let a := cyclicMinor M 0
  let b := cyclicMinor M i₁
  let c := cyclicMinor (colDelete M i₁) 0
  let tail := List.ofFn fun j : Fin (n + 1) ↦ cyclicMinor M j.succ.succ
  have ha_eq : a = det2 (M.col 0) (M.col i₁) := by
    simp only [a, cyclicMinor_fin_two, h01]; rfl
  have hb_eq : b = det2 (M.col i₁) (M.col i₂) := by
    simp only [b, cyclicMinor_fin_two, h12]; rfl
  have hc_eq : c = det2 (M.col 0) (M.col i₂) := by
    simp only [c, cyclicMinor_fin_two, colDelete_apply, h01_del, hsucc0, hsucc1]; rfl
  have hlistM : List.ofFn (cyclicMinor M) = a :: b :: tail := by
    apply List.ext_getElem
    · simp [tail]
    · intro k hk₁ hk₂
      rcases k with _ | _ | k
      · simp [a]
      · simp [b, i₁]
      · simp only [List.getElem_ofFn, List.getElem_cons_succ, tail]; congr 1
  have hlistD : List.ofFn (cyclicMinor (colDelete M i₁)) = c :: tail := by
    apply List.ext_getElem
    · simp [tail]
    · intro k hk₁ hk₂
      rcases k with _ | k
      · simp [c]
      · simp only [List.getElem_ofFn, List.getElem_cons_succ, tail]
        have hk_le : k ≤ n := by simp at hk₁; omega
        have hrot_succ : finRotate (n + 2) (⟨k, Nat.lt_succ_of_le hk_le⟩ : Fin (n + 1)).succ =
            ⟨(k + 2) % (n + 2), Nat.mod_lt _ (by omega)⟩ := by
          ext; rw [finRotate_val_mod]; simp [Nat.add_assoc]
        have hsucc_k : i₁.succAbove (⟨k, Nat.lt_succ_of_le hk_le⟩ : Fin (n + 1)).succ =
            (⟨k, Nat.lt_succ_of_le hk_le⟩ : Fin (n + 1)).succ.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp [i₁])
        have hsucc_rot :
            i₁.succAbove
              (finRotate (n + 2) (⟨k, Nat.lt_succ_of_le hk_le⟩ : Fin (n + 1)).succ) =
            finRotate (n + 3) (⟨k, Nat.lt_succ_of_le hk_le⟩ : Fin (n + 1)).succ.succ := by
          rw [hrot_succ]
          ext
          rw [finRotate_val_mod]
          by_cases hlast : k = n
          · have hm1 : (k + 2) % (n + 2) = 0 := by rw [hlast]; exact Nat.mod_self _
            have hm2 :
                ((⟨k, Nat.lt_succ_of_le hk_le⟩ : Fin (n + 1)).succ.succ.val + 1) % (n + 3) =
                  0 := by
              simp only [Fin.val_succ]; rw [hlast]; exact Nat.mod_self _
            rw [hm2]
            have h0eq : (⟨(k + 2) % (n + 2), Nat.mod_lt _ (by omega)⟩ : Fin (n + 2)) = 0 :=
              Fin.ext hm1
            rw [h0eq, hsucc0]; rfl
          · have hk_lt : k < n := Nat.lt_of_le_of_ne hk_le hlast
            have hm1 : (k + 2) % (n + 2) = k + 2 := Nat.mod_eq_of_lt (by omega)
            have hm2 :
                ((⟨k, Nat.lt_succ_of_le hk_le⟩ : Fin (n + 1)).succ.succ.val + 1) % (n + 3) =
                  k + 3 := by
              simp only [Fin.val_succ]; exact Nat.mod_eq_of_lt (by omega)
            rw [hm2]
            have hle : i₁ ≤
                (⟨(k + 2) % (n + 2), Nat.mod_lt _ (by omega)⟩ : Fin (n + 2)).castSucc := by
              rw [Fin.le_def]; simp [i₁, hm1]
            rw [Fin.succAbove_of_le_castSucc _ _ hle]
            simp [hm1, Nat.add_assoc]
        simp only [cyclicMinor_fin_two, colDelete_apply]
        have hidx_eq : (⟨k + 1, by simp at hk₁; omega⟩ : Fin (n + 2)) =
            (⟨k, Nat.lt_succ_of_le hk_le⟩ : Fin (n + 1)).succ := Fin.ext rfl
        rw [hidx_eq, hsucc_k, hsucc_rot]
  rw [cvar_def, vecCvar_def, cvar_def, vecCvar_def, hlistD, hlistM]
  apply listCvar_cons_cons_eq_of_same_sign tail
  have hle01 := colArg_le_iff_det2_nonneg (hM 0 0) (hM 1 0) (hnz 0)
    (hM 0 i₁) (hM 1 i₁) (hnz i₁)
  have hle12 := colArg_le_iff_det2_nonneg (hM 0 i₁) (hM 1 i₁) (hnz i₁)
    (hM 0 i₂) (hM 1 i₂) (hnz i₂)
  have hle02 := colArg_le_iff_det2_nonneg (hM 0 0) (hM 1 0) (hnz 0)
    (hM 0 i₂) (hM 1 i₂) (hnz i₂)
  have hle10 := colArg_le_iff_det2_nonneg (hM 0 i₁) (hM 1 i₁) (hnz i₁)
    (hM 0 0) (hM 1 0) (hnz 0)
  have hle21 := colArg_le_iff_det2_nonneg (hM 0 i₂) (hM 1 i₂) (hnz i₂)
    (hM 0 i₁) (hM 1 i₁) (hnz i₁)
  have hle20 := colArg_le_iff_det2_nonneg (hM 0 i₂) (hM 1 i₂) (hnz i₂)
    (hM 0 0) (hM 1 0) (hnz 0)
  have heq01 := colArg_eq_iff_det2_eq_zero (hM 0 0) (hM 1 0) (hnz 0)
    (hM 0 i₁) (hM 1 i₁) (hnz i₁)
  have heq12 := colArg_eq_iff_det2_eq_zero (hM 0 i₁) (hM 1 i₁) (hnz i₁)
    (hM 0 i₂) (hM 1 i₂) (hnz i₂)
  have heq02 := colArg_eq_iff_det2_eq_zero (hM 0 0) (hM 1 0) (hnz 0)
    (hM 0 i₂) (hM 1 i₂) (hnz i₂)
  rcases hmono with ⟨h01_le, h12_le⟩ | ⟨h21_le, h10_le⟩
  · left
    have ha0 : 0 ≤ a := ha_eq ▸ hle01.mp h01_le
    have hb0 : 0 ≤ b := hb_eq ▸ hle12.mp h12_le
    have hc0 : 0 ≤ c := hc_eq ▸ hle02.mp (h01_le.trans h12_le)
    refine ⟨ha0, hb0, hc0, ?_⟩
    rw [ha_eq, hb_eq, hc_eq, ← heq01, ← heq12, ← heq02]
    constructor
    · intro h02; exact ⟨le_antisymm h01_le (h02 ▸ h12_le), le_antisymm h12_le (h02 ▸ h01_le)⟩
    · rintro ⟨h1, h2⟩; exact h1.trans h2
  · right
    have ha0 : a ≤ 0 := by
      have h := hle10.mp h10_le; rw [det2_swap] at h; rw [ha_eq]; linarith
    have hb0 : b ≤ 0 := by
      have h := hle21.mp h21_le; rw [det2_swap] at h; rw [hb_eq]; linarith
    have hc0 : c ≤ 0 := by
      have h := hle20.mp (h21_le.trans h10_le); rw [det2_swap] at h; rw [hc_eq]; linarith
    refine ⟨ha0, hb0, hc0, ?_⟩
    rw [ha_eq, hb_eq, hc_eq, ← heq01, ← heq12, ← heq02]
    constructor
    · intro h02; exact ⟨le_antisymm (h02 ▸ h21_le) h10_le, le_antisymm (h02 ▸ h10_le) h21_le⟩
    · rintro ⟨h1, h2⟩; exact h1.trans h2

theorem finRotate_iterate_val {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    ((finRotate n)^[k] j).val = (j.val + k) % n := by
  induction k generalizing j with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', finRotate_val_mod, ih, Nat.mod_add_mod, Nat.add_assoc]

theorem finRotate_symm_iterate_val {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    (((finRotate n).symm)^[k] j).val = (j.val + (n - k % n)) % n := by
  have hpos : 0 < n := NeZero.pos n
  let y : Fin n := ⟨(j.val + (n - k % n)) % n, Nat.mod_lt _ hpos⟩
  have hy : (finRotate n)^[k] y = j := by
    apply Fin.ext
    rw [finRotate_iterate_val]
    dsimp [y]
    have hlt : k % n < n := Nat.mod_lt k hpos
    calc ((j.val + (n - k % n)) % n + k) % n
        = ((j.val + (n - k % n)) % n + k % n) % n := by rw [Nat.add_mod_mod]
      _ = (j.val + (n - k % n) + k % n) % n := by rw [Nat.mod_add_mod]
      _ = (j.val + n) % n := by congr 1; omega
      _ = j.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hinv : ∀ (t : ℕ) (x : Fin n), ((finRotate n).symm)^[t] ((finRotate n)^[t] x) = x := by
    intro t
    induction t with
    | zero => intro x; rfl
    | succ t ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        Equiv.symm_apply_apply, ih]
  have hy_val : y.val = (((finRotate n).symm)^[k] j).val := by rw [← hy, hinv]
  exact hy_val.symm

/-- **Lemma 4.7**: Let `M = [v₁ | ⋯ | vₙ]` be a nonnegative
`2 × n` real matrix with no zero columns (`n ≥ 3`). If three cyclically consecutive columns
`v_{i-1}, v_i, v_{i+1}` satisfy either `Arg(v_{i-1}) ≤ Arg(v_i) ≤ Arg(v_{i+1})` or
`Arg(v_{i-1}) ≥ Arg(v_i) ≥ Arg(v_{i+1})`, then `v_i = a v_{i-1} + b v_{i+1}` for some `a, b ≥ 0`,
`M` can be constructed from `colDelete M i`, and `cvar (colDelete M i) = cvar M`. -/
theorem lem_2xm_reduction {n : ℕ} (M : Matrix (Fin 2) (Fin (n + 3)) ℝ)
    (hM : IsNonnegMatrix M) (hnz : ∀ j : Fin (n + 3), M.col j ≠ 0) (i : Fin (n + 3))
    (hmono :
      (colArg (M.col (cycPrev i)) ≤ colArg (M.col i) ∧
        colArg (M.col i) ≤ colArg (M.col (cycNext i))) ∨
      (colArg (M.col (cycNext i)) ≤ colArg (M.col i) ∧
        colArg (M.col i) ≤ colArg (M.col (cycPrev i)))) :
    (∃ a ≥ 0, ∃ b ≥ 0, ∀ r, M r i = a * M r (cycPrev i) + b * M r (cycNext i)) ∧
      IsConstructibleFrom M (colDelete M i) ∧
      cvar (colDelete M i) = cvar M := by
  have hcone : ∃ a ≥ 0, ∃ b ≥ 0, ∀ r, M r i = a * M r (cycPrev i) + b * M r (cycNext i) := by
    rcases hmono with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases eq_or_lt_of_le h1 with heq1 | hlt1
      · obtain ⟨a, ha, hr⟩ := exists_pos_smul_of_colArg_eq (hnz (cycPrev i)) (hnz i) heq1
        exact ⟨a, ha.le, 0, le_rfl, fun r ↦ by simpa [Matrix.col_apply] using hr r⟩
      · rcases eq_or_lt_of_le h2 with heq2 | hlt2
        · obtain ⟨b, hb, hr⟩ := exists_pos_smul_of_colArg_eq (hnz (cycNext i)) (hnz i) heq2.symm
          exact ⟨0, le_rfl, b, hb.le, fun r ↦ by simpa [Matrix.col_apply] using hr r⟩
        · have hd_prev_i : 0 < det2 (M.col (cycPrev i)) (M.col i) :=
            (colArg_lt_iff_det2_pos (hM 0 _) (hM 1 _) (hnz _) (hM 0 _) (hM 1 _) (hnz _)).mp hlt1
          have hd_i_next : 0 < det2 (M.col i) (M.col (cycNext i)) :=
            (colArg_lt_iff_det2_pos (hM 0 _) (hM 1 _) (hnz _) (hM 0 _) (hM 1 _) (hnz _)).mp hlt2
          have hd_prev_next : 0 < det2 (M.col (cycPrev i)) (M.col (cycNext i)) :=
            (colArg_lt_iff_det2_pos (hM 0 _) (hM 1 _) (hnz _) (hM 0 _) (hM 1 _) (hnz _)).mp
              (hlt1.trans hlt2)
          have hden := hd_prev_next.ne'
          simp only [det2_def, Matrix.col_apply] at hden
          have hden' : M 1 (cycNext i) * M 0 (cycPrev i) -
              M 0 (cycNext i) * M 1 (cycPrev i) ≠ 0 := by
            intro h; apply hden; linarith
          refine ⟨det2 (M.col i) (M.col (cycNext i)) / det2 (M.col (cycPrev i)) (M.col (cycNext i)),
            (div_pos hd_i_next hd_prev_next).le,
            det2 (M.col (cycPrev i)) (M.col i) / det2 (M.col (cycPrev i)) (M.col (cycNext i)),
            (div_pos hd_prev_i hd_prev_next).le, fun r ↦ ?_⟩
          fin_cases r
          · simp only [Fin.zero_eta, det2_def, Matrix.col_apply]; field_simp [hden, hden']; ring
          · simp only [Fin.mk_one, det2_def, Matrix.col_apply]; field_simp [hden, hden']; ring
    · rcases eq_or_lt_of_le h1 with heq1 | hlt1
      · obtain ⟨b, hb, hr⟩ := exists_pos_smul_of_colArg_eq (hnz (cycNext i)) (hnz i) heq1
        exact ⟨0, le_rfl, b, hb.le, fun r ↦ by simpa [Matrix.col_apply] using hr r⟩
      · rcases eq_or_lt_of_le h2 with heq2 | hlt2
        · obtain ⟨a, ha, hr⟩ := exists_pos_smul_of_colArg_eq (hnz (cycPrev i)) (hnz i) heq2.symm
          exact ⟨a, ha.le, 0, le_rfl, fun r ↦ by simpa [Matrix.col_apply] using hr r⟩
        · have hd_next_i : 0 < det2 (M.col (cycNext i)) (M.col i) :=
            (colArg_lt_iff_det2_pos (hM 0 _) (hM 1 _) (hnz _) (hM 0 _) (hM 1 _) (hnz _)).mp hlt1
          have hd_i_prev : 0 < det2 (M.col i) (M.col (cycPrev i)) :=
            (colArg_lt_iff_det2_pos (hM 0 _) (hM 1 _) (hnz _) (hM 0 _) (hM 1 _) (hnz _)).mp hlt2
          have hd_next_prev : 0 < det2 (M.col (cycNext i)) (M.col (cycPrev i)) :=
            (colArg_lt_iff_det2_pos (hM 0 _) (hM 1 _) (hnz _) (hM 0 _) (hM 1 _) (hnz _)).mp
              (hlt1.trans hlt2)
          have hden := hd_next_prev.ne'
          simp only [det2_def, Matrix.col_apply] at hden
          have hden' : M 0 (cycNext i) * M 1 (cycPrev i) -
              M 1 (cycNext i) * M 0 (cycPrev i) ≠ 0 := by
            intro h; apply hden; linarith
          refine ⟨det2 (M.col (cycNext i)) (M.col i) / det2 (M.col (cycNext i)) (M.col (cycPrev i)),
            (div_pos hd_next_i hd_next_prev).le,
            det2 (M.col i) (M.col (cycPrev i)) / det2 (M.col (cycNext i)) (M.col (cycPrev i)),
            (div_pos hd_i_prev hd_next_prev).le, fun r ↦ ?_⟩
          fin_cases r
          · simp only [Fin.zero_eta, det2_def, Matrix.col_apply]; field_simp [hden, hden']; ring
          · simp only [Fin.mk_one, det2_def, Matrix.col_apply]; field_simp [hden, hden']; ring
  obtain ⟨a, ha, b, hb, hr⟩ := hcone
  refine ⟨⟨a, ha, b, hb, hr⟩, isConstructibleFrom_colDelete_of_cone M i ha hb hr, ?_⟩
  let i₁ : Fin (n + 3) := ⟨1, by omega⟩
  let k : ℕ := (i₁ - i).val
  have hk : Fin.ofNat (n + 3) k = i₁ - i := Fin.ext (Nat.mod_eq_of_lt (i₁ - i).isLt)
  have hik : i + Fin.ofNat (n + 3) k = i₁ := by rw [hk, add_sub_cancel]
  let M' := colShift^[k] M
  have hM' : IsNonnegMatrix M' := fun r j ↦ by
    simpa [M', colShift_iterate_apply] using hM r _
  have hnz' : ∀ j : Fin (n + 3), M'.col j ≠ 0 := fun j hcol ↦
    hnz _ (by ext r; simpa [M', colShift_iterate_apply, Matrix.col_apply] using congrFun hcol r)
  have hcol_eq : ∀ x : Fin (n + 3),
      M'.col x = M.col (x - Fin.ofNat (n + 3) k) := fun x ↦ by
    ext r
    simp only [M', colShift_iterate_apply, Matrix.col_apply]
    congr 1; apply Fin.ext
    rw [finRotate_symm_iterate_val, Fin.val_sub]
    simp [Fin.ofNat, Nat.add_comm]
  have h0 : i₁ - Fin.ofNat (n + 3) k = i := by rw [← hik, add_sub_cancel_right]
  have hprev_eq : cycPrev i₁ - Fin.ofNat (n + 3) k = cycPrev i := by
    rw [cycPrev_eq_sub_one, cycPrev_eq_sub_one, ← h0]; abel
  have hnext_eq : cycNext i₁ - Fin.ofNat (n + 3) k = cycNext i := by
    rw [cycNext_eq_add_one, cycNext_eq_add_one, ← h0]; abel
  have hprev0 : cycPrev i₁ = 0 := by rw [cycPrev_eq_sub_one]; exact Fin.ext (by simp [i₁])
  have hnext2 : cycNext i₁ = ⟨2, by omega⟩ := by
    rw [cycNext_eq_add_one, Fin.ext_iff, Fin.val_add]
    have h1 : ((1 : Fin (n + 3)) : ℕ) = 1 := rfl
    rw [h1]; dsimp [i₁]; exact Nat.mod_eq_of_lt (by simp)
  have hmono' :
      (colArg (M'.col 0) ≤ colArg (M'.col i₁) ∧
        colArg (M'.col i₁) ≤ colArg (M'.col ⟨2, by omega⟩)) ∨
      (colArg (M'.col ⟨2, by omega⟩) ≤ colArg (M'.col i₁) ∧
        colArg (M'.col i₁) ≤ colArg (M'.col 0)) := by
    rw [← hprev0, ← hnext2, hcol_eq (cycPrev i₁), hcol_eq i₁, hcol_eq (cycNext i₁),
      hprev_eq, h0, hnext_eq]
    exact hmono
  have hc_del := cvar_colDelete_one_eq_of_monotone M' hM' hnz' hmono'
  have hc_hs1 : cvar (colDelete M' i₁) = cvar (colDelete M i) := by
    dsimp only [M']; rw [← hik]
    generalize k = t
    induction t with
    | zero => simp
    | succ t ih =>
      have hsucc : Fin.ofNat (n + 3) (t + 1) = Fin.ofNat (n + 3) t + 1 :=
        Fin.ext (by simp [Fin.ofNat, Fin.val_add])
      rw [Function.iterate_succ_apply', hsucc, ← add_assoc]
      have hprev : cycPrev (i + Fin.ofNat (n + 3) t + 1) = i + Fin.ofNat (n + 3) t := by
        rw [cycPrev_eq_sub_one, add_sub_cancel_right]
      have hstep : ∀ (A : Matrix (Fin 2) (Fin (n + 3)) ℝ) (j : Fin (n + 3)),
          cvar (colDelete (colShift A) j) = cvar (colDelete A (cycPrev j)) := by
        intro A j
        induction j using Fin.cases with
        | zero => rw [cycPrev_zero, colDelete_colShift_zero]
        | succ q =>
          rw [cycPrev_succ, colDelete_colShift_succ]
          exact cvar_colShift_iterate 1 (colDelete A q.castSucc)
      rw [hstep, hprev, ih]
  rw [← hc_hs1, hc_del, cvar_colShift_iterate]

end Lemma47

end Papers.arxiv_2503_19275
