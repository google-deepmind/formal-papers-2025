module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fisac, "Markov's conjecture on
   integral necklaces", arXiv:2501.15550, https://arxiv.org/abs/2501.15550v3, DOI:
   https://doi.org/10.1112/blms.70178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Papers.arxiv_2501_15550.ModularTorus
public import Papers.arxiv_2501_15550.WordNonLinking

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Free-Group Combinatorics, Puncture Words, and Ping-Pong Möbius Action

This module provides the free-group combinatorics, puncture-word parabolicity, and Klein ping-pong
real Möbius action supporting the simple-curve bridge on the modular torus `ℳ = ℍ / Γ_ℳ`:

1. **Free-group combinatorics** (`isPrimitiveElem_evalFreeWord_iff`,
   `isRotated_of_isConj_evalFreeWord`, `exists_reduced_conj_evalFreeWord`,
   `mem_zpowers_of_conj_eq_evalFreeWord`): characterization of reduced words, conjugacy of
   cyclically reduced words via cyclic rotations, equivalence of word primitivity and group
   primitivity, and centralizers of primitive cyclically reduced words.
2. **Puncture loop word** (`evalFreeWord_punctureWord_isConj`,
   `isParabolic_evalFreeWord_punctureWord`, `not_isHyperbolic_evalFreeWord_punctureWord`): every
   `GenRenaming` and cyclic rotation of `[a, b, a⁻¹, b⁻¹]` evaluates to a conjugate of
   `punctureLoop` or `punctureLoop⁻¹`, hence is parabolic and not hyperbolic.
3. **Real Möbius action and Klein ping-pong** (`letterSL`, `wordSL`, `mobiusReal`,
   `wordSL_smul_mem_pingPongInterval`, `letterSL_mobiusReal_strictMono`,
   `letterSL_mobiusReal_lt_of_stepRank_lt`): explicit `SL(2, ℤ)` word products and order-preserving
   real Möbius action on the four Klein ping-pong intervals.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

open Matrix.SpecialLinearGroup
open scoped MatrixGroups OnePoint

public section

/-! ### 1. Free-group combinatorics: reduced words, conjugacy, primitivity, and centralizers -/

/-- A word of signed letters is reduced in `FreeGroup (Fin 2)` iff no adjacent pair consists of
mutually inverse letters. -/
theorem isReduced_iff_forall_ne_inv {L : List Letter} :
    FreeGroup.IsReduced L ↔
      ∀ (i : ℕ) (hi : i + 1 < L.length), letterInv (L[i]'(by omega)) ≠ L[i + 1] := by
  rw [FreeGroup.IsReduced, List.isChain_iff_getElem]
  refine ⟨fun h i hi heq ↦ ?_, fun h i hi h1 ↦ ?_⟩
  · have := h i hi
    rcases hli : L[i]'(by omega) with ⟨x₁, b₁⟩
    rcases hli1 : L[i + 1]'hi with ⟨x₂, b₂⟩
    rw [hli, hli1, letterInv_def] at heq
    rw [hli, hli1] at this
    cases heq
    have := this rfl
    cases b₁ <;> simp at this
  · have hne := h i hi
    rcases hli : L[i]'(by omega) with ⟨x₁, b₁⟩
    rcases hli1 : L[i + 1]'hi with ⟨x₂, b₂⟩
    rw [hli, hli1, letterInv_def] at hne
    rw [hli, hli1] at h1
    dsimp only at h1 ⊢
    subst h1
    cases b₁ <;> cases b₂ <;> simp at hne ⊢

/-- Every cyclically reduced word is reduced in `FreeGroup (Fin 2)`. -/
theorem isReduced_of_isCycReduced {w : List Letter} (hw : IsCycReduced w) :
    FreeGroup.IsReduced w :=
  isReduced_iff_forall_ne_inv.mpr fun i hi ↦ by
    simpa [forwardRay_apply, Nat.mod_eq_of_lt (by omega : i < w.length), Nat.mod_eq_of_lt hi] using
      (isCycReduced_iff.mp hw).2 i

/-- The reduced word of `evalFreeWord w` is `w` itself when `w` is cyclically reduced. -/
theorem toWord_evalFreeWord_of_isCycReduced {w : List Letter} (hw : IsCycReduced w) :
    (evalFreeWord w).toWord = w := by
  rw [evalFreeWord_def, FreeGroup.toWord_mk, (isReduced_of_isCycReduced hw).reduce_eq]

/-- Every cyclically reduced word evaluates to a nontrivial element of `FreeGroup (Fin 2)`. -/
theorem evalFreeWord_ne_one_of_isCycReduced {w : List Letter} (hw : IsCycReduced w) :
    evalFreeWord w ≠ 1 := fun h ↦ by
  have h1 := congrArg FreeGroup.toWord h
  rw [toWord_evalFreeWord_of_isCycReduced hw, FreeGroup.toWord_one] at h1
  exact hw.ne_nil h1

/-- Evaluation of a concatenated word in `FreeGroup (Fin 2)` is the product of evaluations. -/
theorem evalFreeWord_append (u v : List Letter) :
    evalFreeWord (u ++ v) = evalFreeWord u * evalFreeWord v := by
  rw [evalFreeWord_def, evalFreeWord_def, evalFreeWord_def, FreeGroup.mul_mk]

/-- Evaluation of the formal word inverse `wordInv w` is the inverse in `FreeGroup (Fin 2)`. -/
theorem evalFreeWord_wordInv (w : List Letter) :
    evalFreeWord (wordInv w) = (evalFreeWord w)⁻¹ := by
  rw [evalFreeWord_def, evalFreeWord_def, wordInv_def, FreeGroup.inv_mk]
  congr 1; simp [FreeGroup.invRev, letterInv_def]

private theorem evalFreeWord_replicate_flatten (w : List Letter) (m : ℕ) :
    evalFreeWord (List.replicate m w).flatten = (evalFreeWord w) ^ m := by
  induction m with
  | zero => simp [evalFreeWord_def, FreeGroup.one_eq_mk]
  | succ m ih => rw [List.replicate_succ, List.flatten_cons, evalFreeWord_append, ih, pow_succ']

private theorem isCycReduced_replicate_flatten {w : List Letter} (hw : IsCycReduced w)
    {m : ℕ} (hm : 1 ≤ m) : IsCycReduced (List.replicate m w).flatten := by
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw.ne_nil
  have hlen : ((List.replicate m w).flatten).length = m * w.length := by
    simp [List.length_flatten, List.map_replicate, List.sum_replicate]
  have hne : (List.replicate m w).flatten ≠ [] := fun h ↦ by
    rw [h, List.length_nil] at hlen; nlinarith
  have hget : ∀ (m : ℕ) (k : ℕ) (hk : k < (List.replicate m w).flatten.length),
      ((List.replicate m w).flatten)[k]'hk = w[k % w.length]'(Nat.mod_lt _ hpos) := by
    intro m; induction m with
    | zero => intro k hk; simp at hk
    | succ m ih =>
      intro k hk; simp only [List.replicate_succ, List.flatten_cons] at hk ⊢
      by_cases hkw : k < w.length
      · rw [List.getElem_append_left hkw]; congr 1; exact (Nat.mod_eq_of_lt hkw).symm
      · rw [List.getElem_append_right (by omega),
          ih (k - w.length) (by rw [List.length_append] at hk; omega)]
        congr 1; conv_rhs => rw [show k = (k - w.length) + w.length by omega]
        rw [Nat.add_mod_right]
  rw [isCycReduced_iff]
  refine ⟨hne, fun n ↦ ?_⟩
  simp only [forwardRay_apply, hget, hlen, Nat.mod_mod_of_dvd _ (dvd_mul_left w.length m)]
  simpa [forwardRay_apply] using (isCycReduced_iff.mp hw).2 n

private theorem isReduced_wordInv {L : List Letter} (hL : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (wordInv L) := by
  rw [isReduced_iff_forall_ne_inv] at hL ⊢
  intro i hi; rw [length_wordInv] at hi
  rw [getElem_wordInv, getElem_wordInv, letterInv_letterInv]
  intro heq
  apply hL (L.length - 2 - i) (by omega)
  simpa [show L.length - 1 - (i + 1) = L.length - 2 - i by omega,
    show L.length - 1 - i = L.length - 2 - i + 1 by omega] using heq.symm

private theorem isReduced_append_of_ne_inv {u v : List Letter}
    (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v)
    (hmid : ∀ (hu' : u ≠ []) (hv' : v ≠ []), letterInv (u.getLast hu') ≠ v.head hv') :
    FreeGroup.IsReduced (u ++ v) := by
  rw [isReduced_iff_forall_ne_inv] at hu hv ⊢
  intro i hi; rw [List.length_append] at hi
  by_cases h1 : i + 1 < u.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hu i h1
  · by_cases h2 : i < u.length
    · have hu' : u ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hv' : v ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      have hl : u[i]'h2 = u.getLast hu' := by rw [List.getLast_eq_getElem]; congr 1; omega
      have hr : v[i + 1 - u.length]'(by omega) = v.head hv' := by
        rw [List.head_eq_getElem]; congr 1; omega
      rw [hl, hr]; exact hmid hu' hv'
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simpa [show i + 1 - u.length = (i - u.length) + 1 by omega] using
        hv (i - u.length) (by omega)

/-- Rotating a word conjugates its evaluation in `FreeGroup (Fin 2)` by its prefix. -/
theorem evalFreeWord_rotate (w : List Letter) (k : ℕ) :
    evalFreeWord (w.rotate k) =
      (evalFreeWord (w.take (k % w.length)))⁻¹ * evalFreeWord w *
        evalFreeWord (w.take (k % w.length)) := by
  by_cases hw : w = []
  · subst hw; simp [evalFreeWord_def]
  set r := k % w.length
  have hrot : w.rotate k = w.drop r ++ w.take r := by
    rw [← List.rotate_mod, List.rotate_eq_drop_append_take (le_of_lt (Nat.mod_lt _
      (List.length_pos_of_ne_nil hw)))]
  have hsplit : evalFreeWord w = evalFreeWord (w.take r) * evalFreeWord (w.drop r) := by
    rw [← evalFreeWord_append, List.take_append_drop]
  rw [hrot, evalFreeWord_append, hsplit]; group

private theorem evalFreeWord_rotate_one_conj {w : List Letter} (hw : w ≠ []) :
    (evalFreeWord [w[0]'(List.length_pos_of_ne_nil hw)])⁻¹ * evalFreeWord w *
        evalFreeWord [w[0]'(List.length_pos_of_ne_nil hw)] =
      evalFreeWord (w.rotate 1) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a t =>
    simp only [List.getElem_cons_zero]
    rw [show (a :: t).rotate 1 = t ++ [a] by simp, show a :: t = [a] ++ t from rfl,
      evalFreeWord_append, evalFreeWord_append]; group

private theorem evalFreeWord_rotate_last_conj {w : List Letter} (hw : w ≠ []) :
    evalFreeWord [w[w.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hw) Nat.one_pos)] *
        evalFreeWord w *
        (evalFreeWord
          [w[w.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hw) Nat.one_pos)])⁻¹ =
      evalFreeWord (w.rotate (w.length - 1)) := by
  have hlast : w = w.dropLast ++ [w.getLast hw] := (List.dropLast_append_getLast hw).symm
  have hrot : w.rotate (w.length - 1) = [w.getLast hw] ++ w.dropLast := by
    rw [List.rotate_eq_drop_append_take (by omega)]
    conv_lhs => rw [hlast]
    simp
  have hw_eval : evalFreeWord w = evalFreeWord w.dropLast * evalFreeWord [w.getLast hw] := by
    conv_lhs => rw [hlast, evalFreeWord_append]
  rw [hrot, ← List.getLast_eq_getElem hw, evalFreeWord_append, hw_eval]; group

private def shiftWord (w : List Letter) (m : ℤ) : FreeGroup (Fin 2) :=
  (evalFreeWord w) ^ (m / (w.length : ℤ)) * evalFreeWord (w.take (m % (w.length : ℤ)).toNat)

private theorem shiftWord_add_one {w : List Letter} (hw : w ≠ []) (m : ℤ) :
    shiftWord w (m + 1) =
      shiftWord w m *
        evalFreeWord [w[(m % (w.length : ℤ)).toNat]'(by
          have hpos : (0 : ℤ) < (w.length : ℤ) :=
            Int.natCast_pos.mpr (List.length_pos_of_ne_nil hw)
          have := Int.emod_nonneg m hpos.ne'; have := Int.emod_lt_of_pos m hpos; omega)] := by
  set L : ℕ := w.length
  have hLposZ : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr (List.length_pos_of_ne_nil hw)
  set r : ℕ := (m % (L : ℤ)).toNat
  have hr_nn : 0 ≤ m % (L : ℤ) := Int.emod_nonneg m hLposZ.ne'
  have hr_lt : r < L := by have := Int.emod_lt_of_pos m hLposZ; omega
  have hm_eq : m = (L : ℤ) * (m / (L : ℤ)) + (r : ℤ) := by
    rw [Int.toNat_of_nonneg hr_nn]; exact (Int.mul_ediv_add_emod m (L : ℤ)).symm
  unfold shiftWord
  by_cases hrl : r + 1 < L
  · have hm1 : m + 1 = (r + 1 : ℤ) + (L : ℤ) * (m / (L : ℤ)) := by linarith
    have hdiv : (m + 1) / (L : ℤ) = m / (L : ℤ) := by
      rw [hm1, Int.add_mul_ediv_left _ _ hLposZ.ne',
        Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    have hmod : ((m + 1) % (L : ℤ)).toNat = r + 1 := by
      rw [hm1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
    rw [hdiv, hmod, List.take_succ_eq_append_getElem hr_lt, evalFreeWord_append, mul_assoc]
  · have hm1 : m + 1 = (L : ℤ) * (m / (L : ℤ) + 1) := by
      have : (r : ℤ) + 1 = (L : ℤ) := by exact_mod_cast (by omega : r + 1 = L)
      linarith
    have htake : w.take r ++ [w[r]'hr_lt] = w := by
      rw [← List.take_succ_eq_append_getElem hr_lt, show r + 1 = L by omega, List.take_length]
    have hnil : evalFreeWord [] = 1 := by simp [evalFreeWord_def, FreeGroup.one_eq_mk]
    rw [hm1, Int.mul_ediv_cancel_left _ hLposZ.ne', Int.mul_emod_right, Int.toNat_zero,
      List.take_zero, hnil, mul_one, mul_assoc, ← evalFreeWord_append, htake, zpow_add_one]

private theorem conj_evalFreeWord_full :
    ∀ (n : ℕ) (w : List Letter), IsCycReduced w → ∀ (m : ℤ) (c : FreeGroup (Fin 2)),
      c.toWord.length ≤ n →
      ∃ (m' : ℤ) (L : List Letter),
        c * evalFreeWord (w.rotate (m % (w.length : ℤ)).toNat) * c⁻¹ =
          evalFreeWord (L ++ w.rotate (m' % (w.length : ℤ)).toNat ++ wordInv L) ∧
        FreeGroup.IsReduced (L ++ w.rotate (m' % (w.length : ℤ)).toNat ++ wordInv L) ∧
        (L = [] → c * (shiftWord w m)⁻¹ = (shiftWord w m')⁻¹)
  | 0, w, hw, m, c, hlen => by
    have hc1 : c = 1 :=
      FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))
    exact ⟨m, [], by simp [hc1, wordInv_def],
      by simpa [wordInv_def] using isReduced_of_isCycReduced ((isCycReduced_rotate w _).mpr hw),
      fun _ ↦ by simp [hc1]⟩
  | n + 1, w, hw, m, c, hlen => by
    by_cases hc1 : c = 1
    · exact ⟨m, [], by simp [hc1, wordInv_def],
        by simpa [wordInv_def] using isReduced_of_isCycReduced ((isCycReduced_rotate w _).mpr hw),
        fun _ ↦ by simp [hc1]⟩
    have hLne : c.toWord ≠ [] := fun h ↦ hc1 (FreeGroup.toWord_eq_nil_iff.mp h)
    have hLred : FreeGroup.IsReduced c.toWord := FreeGroup.isReduced_toWord
    set L := c.toWord; set L' := L.dropLast; set x := L.getLast hLne
    have hL_eq : L = L' ++ [x] := (List.dropLast_append_getLast hLne).symm
    have hL'_red : FreeGroup.IsReduced L' := hLred.infix ⟨[], [x], by simp [hL_eq]⟩
    have hL'_len : (FreeGroup.mk L').toWord.length ≤ n := by
      rw [FreeGroup.toWord_mk, hL'_red.reduce_eq]
      have : L.length = L'.length + 1 := by rw [hL_eq]; simp
      omega
    have hc_eq : c = FreeGroup.mk L' * evalFreeWord [x] := by
      rw [← FreeGroup.mk_toWord (x := c), show c.toWord = L from rfl, hL_eq, ← FreeGroup.mul_mk,
        evalFreeWord_def]
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hw.ne_nil
    have hposZ : (0 : ℤ) < (w.length : ℤ) := Int.natCast_pos.mpr hpos
    set r : ℕ := (m % (w.length : ℤ)).toNat
    have hr_nn : 0 ≤ m % (w.length : ℤ) := Int.emod_nonneg m hposZ.ne'
    have hr_lt : r < w.length := by have := Int.emod_lt_of_pos m hposZ; omega
    set u := w.rotate r
    have hu : IsCycReduced u := (isCycReduced_rotate w r).mpr hw
    have hulen : u.length = w.length := List.length_rotate w r
    have hupos : 0 < u.length := hulen ▸ hpos
    by_cases h1 : letterInv x = u[0]'hupos
    · have hu0 : u[0]'hupos = w[r]'hr_lt := by
        simp [u, List.getElem_rotate, Nat.mod_eq_of_lt hr_lt]
      have hx_eq : evalFreeWord [x] = (evalFreeWord [w[r]'hr_lt])⁻¹ := by
        rw [← hu0, ← h1, ← evalFreeWord_wordInv]; simp [wordInv_def]
      have hrot1 : u.rotate 1 = w.rotate ((m + 1) % (w.length : ℤ)).toNat := by
        rw [List.rotate_rotate, ← List.rotate_mod w (r + 1), ← List.rotate_mod w]; congr 1
        have hZ : (((r + 1) % w.length : ℕ) : ℤ) = (m + 1) % (w.length : ℤ) := by
          rw [Int.natCast_emod, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hr_nn,
            Int.emod_add_emod]
        have hlt' : ((m + 1) % (w.length : ℤ)).toNat < w.length := by
          have := Int.emod_lt_of_pos (m + 1) hposZ; omega
        rw [Nat.mod_mod]; omega
      obtain ⟨m', M, hMeq, hMred, hMsh⟩ :=
        conj_evalFreeWord_full n w hw (m + 1) (FreeGroup.mk L') hL'_len
      refine ⟨m', M, ?_, hMred, fun hM0 ↦ ?_⟩
      · rw [← hMeq, ← hrot1, ← evalFreeWord_rotate_one_conj hu.ne_nil, hu0, hc_eq, hx_eq]; group
      · rw [← hMsh hM0, hc_eq, hx_eq, shiftWord_add_one hw.ne_nil m]; dsimp only [r]; group
    · by_cases h2 : x = u[u.length - 1]'(Nat.sub_lt hupos Nat.one_pos)
      · set r' : ℕ := ((m - 1) % (w.length : ℤ)).toNat
        have hr'_lt : r' < w.length := by have := Int.emod_lt_of_pos (m - 1) hposZ; omega
        have hr'_eq : (w.length - 1 + r) % w.length = r' := by
          have hZ : (((w.length - 1 + r) % w.length : ℕ) : ℤ) = (m - 1) % (w.length : ℤ) := by
            rw [Int.natCast_emod, Nat.cast_add, Nat.cast_sub hpos, Nat.cast_one,
              Int.toNat_of_nonneg hr_nn, show (w.length : ℤ) - 1 + m % (w.length : ℤ) =
                (m % (w.length : ℤ) - 1) + (w.length : ℤ) * 1 by ring,
              Int.add_mul_emod_self_left, sub_eq_add_neg, Int.emod_add_emod, ← sub_eq_add_neg]
          have := Int.emod_nonneg (m - 1) hposZ.ne'; omega
        have hulast : u[u.length - 1]'(Nat.sub_lt hupos Nat.one_pos) = w[r']'hr'_lt := by
          simp only [u, List.getElem_rotate, hulen]; congr 1
        have hrotm : u.rotate (u.length - 1) = w.rotate r' := by
          rw [List.rotate_rotate, hulen, ← List.rotate_mod w, Nat.add_comm r (w.length - 1), hr'_eq]
        obtain ⟨m', M, hMeq, hMred, hMsh⟩ :=
          conj_evalFreeWord_full n w hw (m - 1) (FreeGroup.mk L') hL'_len
        refine ⟨m', M, ?_, hMred, fun hM0 ↦ ?_⟩
        · rw [← hMeq, ← hrotm, ← evalFreeWord_rotate_last_conj hu.ne_nil, hc_eq, h2]; group
        · have hsh : shiftWord w m = shiftWord w (m - 1) * evalFreeWord [w[r']'hr'_lt] := by
            simpa [sub_add_cancel] using shiftWord_add_one hw.ne_nil (m - 1)
          rw [← hMsh hM0, hc_eq, h2, hulast, hsh]; group
      · have hL_eval : evalFreeWord L = c := by rw [evalFreeWord_def, FreeGroup.mk_toWord]
        refine ⟨m, L, by rw [evalFreeWord_append, evalFreeWord_append, evalFreeWord_wordInv,
            hL_eval], ?_, fun h0 ↦ absurd h0 hLne⟩
        have hLu : FreeGroup.IsReduced (L ++ u) :=
          isReduced_append_of_ne_inv hLred (isReduced_of_isCycReduced hu) fun _ _ ↦ by
            rw [List.head_eq_getElem]; exact h1
        refine isReduced_append_of_ne_inv hLu (isReduced_wordInv hLred) fun hne1 hne2 ↦ ?_
        have hgl : (L ++ u).getLast hne1 = u[u.length - 1]'(Nat.sub_lt hupos Nat.one_pos) := by
          rw [List.getLast_append_of_ne_nil hne1 hu.ne_nil, List.getLast_eq_getElem]
        have hhd : (wordInv L).head hne2 = letterInv x := by
          rw [List.head_eq_getElem, getElem_wordInv]
          simp only [Nat.sub_zero, x, List.getLast_eq_getElem hLne]
        rw [hgl, hhd]; exact fun heq ↦ h2 (letterInv_injective heq).symm

/-- Every conjugate `c * evalFreeWord w * c⁻¹` of a cyclically reduced word `w` in
`FreeGroup (Fin 2)` admits a reduced representation `L ++ w.rotate k ++ wordInv L`. -/
theorem exists_reduced_conj_evalFreeWord {w : List Letter} (hw : IsCycReduced w)
    (c : FreeGroup (Fin 2)) :
    ∃ (k : ℕ) (L : List Letter),
      c * evalFreeWord w * c⁻¹ = evalFreeWord (L ++ w.rotate k ++ wordInv L) ∧
      FreeGroup.IsReduced (L ++ w.rotate k ++ wordInv L) := by
  obtain ⟨m', L, hLeq, hLred, _⟩ := conj_evalFreeWord_full c.toWord.length w hw 0 c le_rfl
  simp only [Int.zero_emod, Int.toNat_zero, List.rotate_zero] at hLeq
  exact ⟨(m' % (w.length : ℤ)).toNat, L, hLeq, hLred⟩

private theorem not_isCycReduced_sandwich {a : Letter} {t u : List Letter} :
    ¬ IsCycReduced ((a :: t) ++ u ++ wordInv (a :: t)) := by
  intro hu; set v := (a :: t) ++ u ++ wordInv (a :: t)
  have hlen : 0 < v.length := List.length_pos_of_ne_nil hu.ne_nil
  have hcyc := (isCycReduced_iff.mp hu).2 (v.length - 1)
  have hmod : (v.length - 1 + 1) % v.length = 0 := by rw [Nat.sub_add_cancel hlen, Nat.mod_self]
  have hlast : v[v.length - 1]'(Nat.sub_lt hlen Nat.one_pos) = letterInv a := by
    rw [← List.getLast_eq_getElem hu.ne_nil]
    have hne_inv : wordInv (a :: t) ≠ [] := by simp [wordInv_eq_nil_iff]
    rw [List.getLast_append_of_ne_nil hu.ne_nil hne_inv, List.getLast_eq_getElem, getElem_wordInv]
    simp [length_wordInv]
  simp only [forwardRay_apply, Nat.mod_eq_of_lt (Nat.sub_lt hlen Nat.one_pos), hmod, hlast,
    letterInv_letterInv, show v[0]'hlen = a by simp [v]] at hcyc
  exact hcyc rfl

/-- Two cyclically reduced words evaluate to conjugate elements in `FreeGroup (Fin 2)` iff they
are cyclic rotations of each other. -/
theorem isRotated_of_isConj_evalFreeWord {w u : List Letter}
    (hw : IsCycReduced w) (hu : IsCycReduced u)
    (hconj : IsConj (evalFreeWord w) (evalFreeWord u)) : w ~r u := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  obtain ⟨k, L, hLeq, hLred⟩ := exists_reduced_conj_evalFreeWord hw c
  have hu_eq : u = L ++ w.rotate k ++ wordInv L := by
    have htw := congrArg FreeGroup.toWord (hc.symm.trans hLeq)
    rwa [toWord_evalFreeWord_of_isCycReduced hu, evalFreeWord_def, FreeGroup.toWord_mk,
      hLred.reduce_eq] at htw
  cases L with
  | nil =>
    simp only [List.nil_append, wordInv_def, List.map_nil, List.reverse_nil,
      List.append_nil] at hu_eq
    exact ⟨k, hu_eq.symm⟩
  | cons a t => exact absurd (hu_eq ▸ hu) not_isCycReduced_sandwich

private theorem isPrimitiveElem_map_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (x : G) : IsPrimitiveElem (e x) ↔ IsPrimitiveElem x := by
  simp only [isPrimitiveElem_def]
  exact ⟨fun ⟨h1, hp⟩ ↦ ⟨fun hx ↦ h1 (by rw [hx, map_one]),
      fun δ m hm hδ ↦ hp (e δ) m hm (by rw [← map_pow, hδ])⟩,
    fun ⟨h1, hp⟩ ↦ ⟨fun hx ↦ h1 (e.injective (hx.trans (map_one e).symm)),
      fun δ m hm hδ ↦ hp (e.symm δ) m hm (by rw [← map_pow, hδ, MulEquiv.symm_apply_apply])⟩⟩

/-- A cyclically reduced word `w` evaluates to a primitive element of `modularTorusGroup` if and
only if `w` is a primitive list (`w.IsPrimitive`). -/
theorem isPrimitiveElem_evalFreeWord_iff {w : List Letter} (hw : IsCycReduced w) :
    IsPrimitiveElem (freeGroupEquivModularTorus (evalFreeWord w)) ↔ w.IsPrimitive := by
  rw [isPrimitiveElem_map_mulEquiv, isPrimitiveElem_def, isPrimitive_iff_not_concat_pow]
  refine ⟨fun ⟨_, hpow⟩ ↦ ⟨hw.ne_nil, fun u d hd hf ↦ hpow (evalFreeWord u) d hd
      (by rw [← evalFreeWord_replicate_flatten, hf])⟩,
    fun ⟨_, hnotpow⟩ ↦ ⟨evalFreeWord_ne_one_of_isCycReduced hw, fun δ m hm hδm ↦ ?_⟩⟩
  have hδ1 : δ ≠ 1 := by
    rintro rfl; rw [one_pow] at hδm; exact evalFreeWord_ne_one_of_isCycReduced hw hδm.symm
  obtain ⟨u, hu, hconj⟩ := exists_isCycReduced_isConj_of_ne_one hδ1
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hrot : w ~r (List.replicate m u).flatten :=
    isRotated_of_isConj_evalFreeWord hw (isCycReduced_replicate_flatten hu (by omega))
      (isConj_iff.mpr ⟨c, by rw [evalFreeWord_replicate_flatten, ← hc, conj_pow, hδm]⟩)
  exact (isPrimitive_iff_not_concat_pow.mp
    ((isPrimitive_of_isRotated hrot).mp
      (isPrimitive_iff_not_concat_pow.mpr ⟨hw.ne_nil, hnotpow⟩))).2
    u m hm rfl

/-- The centralizer of a primitive cyclically reduced word in `FreeGroup (Fin 2)` is the cyclic
subgroup it generates. -/
theorem mem_zpowers_of_conj_eq_evalFreeWord {w : List Letter}
    (hw : IsCycReduced w) (hprim : w.IsPrimitive) {c : FreeGroup (Fin 2)}
    (hc : c * evalFreeWord w * c⁻¹ = evalFreeWord w) :
    c ∈ Subgroup.zpowers (evalFreeWord w) := by
  have hposZ : (0 : ℤ) < (w.length : ℤ) :=
    Int.natCast_pos.mpr (List.length_pos_of_ne_nil hw.ne_nil)
  obtain ⟨m', L, hLeq, hLred, hLsh⟩ := conj_evalFreeWord_full c.toWord.length w hw 0 c le_rfl
  simp only [Int.zero_emod, Int.toNat_zero, List.rotate_zero] at hLeq
  have hw_eq : w = L ++ w.rotate (m' % (w.length : ℤ)).toNat ++ wordInv L := by
    have htw := congrArg FreeGroup.toWord (hc.symm.trans hLeq)
    rwa [toWord_evalFreeWord_of_isCycReduced hw, evalFreeWord_def, FreeGroup.toWord_mk,
      hLred.reduce_eq] at htw
  cases L with
  | cons a t => exact absurd (hw_eq ▸ hw) not_isCycReduced_sandwich
  | nil =>
    simp only [List.nil_append, wordInv_def, List.map_nil, List.reverse_nil,
      List.append_nil] at hw_eq
    have hc_sh := hLsh rfl
    rw [show shiftWord w 0 = 1 by simp [shiftWord, evalFreeWord_def, FreeGroup.one_eq_mk],
      inv_one, mul_one] at hc_sh
    have hr0 : (m' % (w.length : ℤ)).toNat = 0 := by
      by_contra hne
      have hr_lt : (m' % (w.length : ℤ)).toNat < w.length := by
        have := Int.emod_lt_of_pos m' hposZ; omega
      exact (List.isPrimitive_iff.mp hprim).2 _ (Nat.pos_of_ne_zero hne) hr_lt hw_eq.symm
    rw [show shiftWord w m' = (evalFreeWord w) ^ (m' / (w.length : ℤ)) by
      simp [shiftWord, hr0, evalFreeWord_def, FreeGroup.one_eq_mk], ← zpow_neg] at hc_sh
    exact Subgroup.mem_zpowers_iff.mpr ⟨-(m' / (w.length : ℤ)), hc_sh.symm⟩

/-! ### 2. Puncture loop word, `GenRenaming`, and parabolicity -/

private theorem evalFreeWord_singleton_letA : evalFreeWord [letA] = FreeGroup.of 0 := by
  rw [evalFreeWord_def, letA_def]; rfl

private theorem evalFreeWord_singleton_letAInv : evalFreeWord [letAInv] = (FreeGroup.of 0)⁻¹ := by
  rw [evalFreeWord_def, letAInv_def, FreeGroup.of, FreeGroup.inv_mk]; rfl

private theorem evalFreeWord_singleton_letB : evalFreeWord [letB] = FreeGroup.of 1 := by
  rw [evalFreeWord_def, letB_def]; rfl

private theorem evalFreeWord_singleton_letBInv : evalFreeWord [letBInv] = (FreeGroup.of 1)⁻¹ := by
  rw [evalFreeWord_def, letBInv_def, FreeGroup.of, FreeGroup.inv_mk]; rfl

private theorem evalFreeWord_four (p q r s : Letter) :
    evalFreeWord [p, q, r, s] =
      evalFreeWord [p] * evalFreeWord [q] * evalFreeWord [r] * evalFreeWord [s] := by
  rw [show [p, q, r, s] = [p] ++ [q] ++ [r] ++ [s] from rfl,
    evalFreeWord_append, evalFreeWord_append, evalFreeWord_append]

/-- `punctureLoop` is the image of `[letAInv, letBInv, letA, letB]` under
`freeGroupEquivModularTorus`. -/
theorem punctureLoop_eq_evalFreeWord :
    punctureLoop = freeGroupEquivModularTorus (evalFreeWord [letAInv, letBInv, letA, letB]) := by
  rw [punctureLoop_def, evalFreeWord_four, evalFreeWord_singleton_letAInv,
    evalFreeWord_singleton_letBInv, evalFreeWord_singleton_letA, evalFreeWord_singleton_letB]

/-- The commutator word `[letA, letB, letAInv, letBInv]` evaluates to a conjugate of
`punctureLoop` in `modularTorusGroup`. -/
theorem evalFreeWord_commutator_isConj_punctureLoop :
    IsConj (freeGroupEquivModularTorus (evalFreeWord [letA, letB, letAInv, letBInv]))
      punctureLoop := by
  rw [punctureLoop_eq_evalFreeWord, isConj_iff]
  refine ⟨freeGroupEquivModularTorus (evalFreeWord [letAInv, letBInv]), ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul]; congr 1
  rw [evalFreeWord_four, evalFreeWord_four,
    show [letAInv, letBInv] = [letAInv] ++ [letBInv] from rfl,
    evalFreeWord_append, evalFreeWord_singleton_letA, evalFreeWord_singleton_letAInv,
    evalFreeWord_singleton_letB, evalFreeWord_singleton_letBInv]; group

private theorem isConj_commutator_free {x y : Letter} (hxy : x ≠ y) (hxy' : x ≠ letterInv y) :
    IsConj (evalFreeWord [x, y, letterInv x, letterInv y])
      (evalFreeWord [letAInv, letBInv, letA, letB]) ∨
    IsConj (evalFreeWord [x, y, letterInv x, letterInv y])
      (evalFreeWord [letAInv, letBInv, letA, letB])⁻¹ := by
  rcases letter_cases x with rfl | rfl | rfl | rfl <;>
    rcases letter_cases y with rfl | rfl | rfl | rfl <;>
    simp only [letterInv_letA, letterInv_letAInv, letterInv_letB, letterInv_letBInv] at hxy' ⊢ <;>
    try exact absurd rfl hxy
  all_goals try exact absurd rfl hxy'
  all_goals
    simp only [evalFreeWord_four, evalFreeWord_singleton_letA, evalFreeWord_singleton_letAInv,
      evalFreeWord_singleton_letB, evalFreeWord_singleton_letBInv]
  · left; exact isConj_iff.mpr ⟨(FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹, by group⟩
  · right; exact isConj_iff.mpr ⟨(FreeGroup.of 0)⁻¹, by group⟩
  · right; exact isConj_iff.mpr ⟨(FreeGroup.of 1)⁻¹, by group⟩
  · left; exact IsConj.refl _
  · right; exact isConj_iff.mpr ⟨(FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹, by group⟩
  · left; exact isConj_iff.mpr ⟨(FreeGroup.of 1)⁻¹, by group⟩
  · left; exact isConj_iff.mpr ⟨(FreeGroup.of 0)⁻¹, by group⟩
  · right; exact isConj_iff.mpr ⟨1, by group⟩

/-- Every `GenRenaming` and cyclic rotation of `[letA, letB, letAInv, letBInv]` evaluates to a
conjugate of `punctureLoop` or `punctureLoop⁻¹` in `modularTorusGroup`. -/
theorem evalFreeWord_punctureWord_isConj (σ : GenRenaming) (k : ℕ) :
    IsConj
      (freeGroupEquivModularTorus
        (evalFreeWord (([letA, letB, letAInv, letBInv].map σ).rotate k)))
      punctureLoop ∨
    IsConj
      (freeGroupEquivModularTorus
        (evalFreeWord (([letA, letB, letAInv, letBInv].map σ).rotate k)))
      punctureLoop⁻¹ := by
  set u := [letA, letB, letAInv, letBInv].map σ
  have hrot_conj : IsConj (evalFreeWord (u.rotate k)) (evalFreeWord u) := by
    rw [evalFreeWord_rotate, isConj_iff]; exact ⟨evalFreeWord (u.take (k % u.length)), by group⟩
  have hu_eq : u = [σ letA, σ letB, letterInv (σ letA), letterInv (σ letB)] := by
    simp only [u, List.map_cons, List.map_nil, ← letterInv_letA, ← letterInv_letB, σ.map_inv]
  have hne1 : σ letA ≠ σ letB := fun h ↦ by
    have := σ.bijective.1 h; simp [letA_def, letB_def] at this
  have hne2 : σ letA ≠ letterInv (σ letB) := fun h ↦ by
    rw [← σ.map_inv] at h; have := σ.bijective.1 h
    simp [letA_def, letB_def, letterInv_def] at this
  have hcomm := isConj_commutator_free hne1 hne2
  rw [← hu_eq] at hcomm; rw [punctureLoop_eq_evalFreeWord, ← map_inv]
  have hmap : ∀ {x y : FreeGroup (Fin 2)}, IsConj x y →
      IsConj (freeGroupEquivModularTorus x) (freeGroupEquivModularTorus y) := fun h ↦ by
    obtain ⟨c, hc⟩ := isConj_iff.mp h
    exact isConj_iff.mpr ⟨freeGroupEquivModularTorus c, by
      rw [← map_inv, ← map_mul, ← map_mul, hc]⟩
  rcases hcomm with h1 | h2
  · exact Or.inl (hmap (hrot_conj.trans h1))
  · exact Or.inr (hmap (hrot_conj.trans h2))

/-- Every `GenRenaming` and cyclic rotation of `[letA, letB, letAInv, letBInv]` evaluates to a
parabolic element of `PSL(2, ℝ)`. -/
theorem isParabolic_evalFreeWord_punctureWord (σ : GenRenaming) (k : ℕ) :
    Matrix.ProjectiveSpecialLinearGroup.IsParabolic
      ((freeGroupEquivModularTorus
        (evalFreeWord (([letA, letB, letAInv, letBInv].map σ).rotate k)) :
          modularTorusGroup) : PSL(2, ℝ)) := by
  have hconj_par : ∀ {a b : modularTorusGroup}, IsConj a b →
      Matrix.ProjectiveSpecialLinearGroup.IsParabolic (b : PSL(2, ℝ)) →
      Matrix.ProjectiveSpecialLinearGroup.IsParabolic (a : PSL(2, ℝ)) := fun {a b} hab hb ↦ by
    obtain ⟨c, hc⟩ := isConj_iff.mp hab
    have h1 := congrArg (fun x : modularTorusGroup ↦ (x : PSL(2, ℝ))) hc
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h1
    obtain ⟨σ₀, x, hx, hbx⟩ :=
      Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_conj_upperRightHom.mp hb
    have ha : (a : PSL(2, ℝ)) = (c : PSL(2, ℝ))⁻¹ * (b : PSL(2, ℝ)) * (c : PSL(2, ℝ)) := by
      rw [← h1]; group
    rw [ha, Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_conj_upperRightHom]
    exact ⟨(c : PSL(2, ℝ))⁻¹ * σ₀, x, hx, by rw [hbx]; group⟩
  rcases evalFreeWord_punctureWord_isConj σ k with h | h
  · exact hconj_par h (by simpa using isParabolic_punctureLoop_zpow (k := 1) (by decide))
  · exact hconj_par h (by simpa using isParabolic_punctureLoop_zpow (k := -1) (by decide))

/-- No `GenRenaming` and cyclic rotation of `[letA, letB, letAInv, letBInv]` evaluates to a
hyperbolic element of `PSL(2, ℝ)`. -/
theorem not_isHyperbolic_evalFreeWord_punctureWord (σ : GenRenaming) (k : ℕ) :
    ¬ TauCeti.UpperHalfPlane.IsHyperbolic
      ((freeGroupEquivModularTorus
        (evalFreeWord (([letA, letB, letAInv, letBInv].map σ).rotate k)) :
          modularTorusGroup) : PSL(2, ℝ)) := by
  rw [TauCeti.UpperHalfPlane.isHyperbolic_iff_pslIsHyperbolic]
  exact (isParabolic_evalFreeWord_punctureWord σ k).not_isHyperbolic

/-! ### 3. Real Möbius action of `{A, A⁻¹, B, B⁻¹}` and Klein ping-pong order preservation -/

/-- The `SL(2, ℤ)` generator matrix corresponding to a signed letter. -/
def letterSL : Letter → SL(2, ℤ)
  | (0, true)  => genA
  | (0, false) => genA⁻¹
  | (1, true)  => genB
  | (1, false) => genB⁻¹

/-- `letterSL` sends `letA` to `genA`. -/
@[simp] theorem letterSL_letA : letterSL letA = genA := by rw [letA_def]; rfl

/-- `letterSL` sends `letAInv` to `genA⁻¹`. -/
@[simp] theorem letterSL_letAInv : letterSL letAInv = genA⁻¹ := by rw [letAInv_def]; rfl

/-- `letterSL` sends `letB` to `genB`. -/
@[simp] theorem letterSL_letB : letterSL letB = genB := by rw [letB_def]; rfl

/-- `letterSL` sends `letBInv` to `genB⁻¹`. -/
@[simp] theorem letterSL_letBInv : letterSL letBInv = genB⁻¹ := by rw [letBInv_def]; rfl

/-- `letterSL` intertwines `letterInv` with matrix inversion. -/
@[simp]
theorem letterSL_letterInv (x : Letter) : letterSL (letterInv x) = (letterSL x)⁻¹ := by
  rcases letter_cases x with rfl | rfl | rfl | rfl <;> simp

/-- Product of `letterSL` along a word of signed letters. -/
def wordSL (w : List Letter) : SL(2, ℤ) :=
  (w.map letterSL).prod

/-- Defining equation for `wordSL`. -/
theorem wordSL_def (w : List Letter) : wordSL w = (w.map letterSL).prod := by rfl

/-- `wordSL` of the empty word is the identity matrix. -/
@[simp] theorem wordSL_nil : wordSL [] = 1 := by simp [wordSL_def]

/-- `wordSL` on a cons word multiplies on the left by `letterSL`. -/
@[simp] theorem wordSL_cons (x : Letter) (w : List Letter) :
    wordSL (x :: w) = letterSL x * wordSL w := by simp [wordSL_def]

/-- `wordSL` respects word concatenation. -/
@[simp] theorem wordSL_append (u v : List Letter) :
    wordSL (u ++ v) = wordSL u * wordSL v := by simp [wordSL_def]

/-- `wordSL` intertwines `wordInv` with matrix inversion. -/
@[simp] theorem wordSL_wordInv (w : List Letter) : wordSL (wordInv w) = (wordSL w)⁻¹ := by
  induction w with
  | nil => simp [wordInv_def]
  | cons a t ih =>
    rw [wordInv_def, List.map_cons, List.reverse_cons, wordSL_append, wordSL_cons, wordSL_nil,
      mul_one, ← wordInv_def, ih, wordSL_cons, letterSL_letterInv, mul_inv_rev]

/-- `sl2zToPSL2R (wordSL w)` coincides with the `PSL(2, ℝ)` image of `evalFreeWord w`. -/
theorem sl2zToPSL2R_wordSL (w : List Letter) :
    sl2zToPSL2R (wordSL w) = (freeGroupEquivModularTorus (evalFreeWord w) : PSL(2, ℝ)) := by
  induction w with
  | nil =>
    rw [wordSL_nil, map_one, evalFreeWord_def, ← FreeGroup.one_eq_mk, map_one, Subgroup.coe_one]
  | cons x t ih =>
    rw [wordSL_cons, map_mul, ih, show x :: t = [x] ++ t from rfl, evalFreeWord_append, map_mul,
      Subgroup.coe_mul]; congr 1
    rcases letter_cases x with rfl | rfl | rfl | rfl
    · rw [letterSL_letA, evalFreeWord_singleton_letA, freeGroupEquivModularTorus_of_zero,
        pslGenA_def, psl2zToPSL2R_mk]
    · rw [letterSL_letAInv, evalFreeWord_singleton_letAInv, map_inv, map_inv, Subgroup.coe_inv,
        freeGroupEquivModularTorus_of_zero, pslGenA_def, psl2zToPSL2R_mk]
    · rw [letterSL_letB, evalFreeWord_singleton_letB, freeGroupEquivModularTorus_of_one,
        pslGenB_def, psl2zToPSL2R_mk]
    · rw [letterSL_letBInv, evalFreeWord_singleton_letBInv, map_inv, map_inv, Subgroup.coe_inv,
        freeGroupEquivModularTorus_of_one, pslGenB_def, psl2zToPSL2R_mk]

/-- The real fractional linear transformation `(a x + b) / (c x + d)` of `A ∈ SL(2, ℤ)`. -/
noncomputable def mobiusReal (A : SL(2, ℤ)) (x : ℝ) : ℝ :=
  (((A 0 0 : ℤ) : ℝ) * x + (A 0 1 : ℤ)) / (((A 1 0 : ℤ) : ℝ) * x + (A 1 1 : ℤ))

/-- Defining equation for `mobiusReal`. -/
theorem mobiusReal_def (A : SL(2, ℤ)) (x : ℝ) :
    mobiusReal A x =
      (((A 0 0 : ℤ) : ℝ) * x + (A 0 1 : ℤ)) / (((A 1 0 : ℤ) : ℝ) * x + (A 1 1 : ℤ)) := by rfl

/-- The identity matrix acts as the identity under `mobiusReal`. -/
@[simp] theorem mobiusReal_one (x : ℝ) : mobiusReal 1 x = x := by simp [mobiusReal_def]

/-- When the denominator `c x + d` is nonzero, the `PSL(2, ℝ)` action of `sl2zToPSL2R A` on
`(x : OnePoint ℝ)` agrees with `mobiusReal A x`. -/
theorem sl2zToPSL2R_smul_coe_of_denom_ne_zero (A : SL(2, ℤ)) {x : ℝ}
    (hden : ((A 1 0 : ℤ) : ℝ) * x + (A 1 1 : ℤ) ≠ 0) :
    sl2zToPSL2R A • (x : OnePoint ℝ) = (mobiusReal A x : OnePoint ℝ) := by
  rw [sl2zToPSL2R_apply, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
  have h : ∀ i j : Fin 2, ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) i j = ((A i j : ℤ) : ℝ) := fun i j ↦ by simp
  rw [h 0 0, h 0 1, h 1 0, h 1 1, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hden), mobiusReal_def]

private theorem mobiusReal_letA (x : ℝ) : mobiusReal (letterSL letA) x = (x + 1) / (x + 2) := by
  rw [mobiusReal_def, letterSL_letA, coe_genA]; simp

private theorem mobiusReal_letAInv (x : ℝ) :
    mobiusReal (letterSL letAInv) x = (2 * x - 1) / (-x + 1) := by
  rw [mobiusReal_def, letterSL_letAInv, coe_genA_inv]; simp; ring

private theorem mobiusReal_letB (x : ℝ) : mobiusReal (letterSL letB) x = (x - 1) / (-x + 2) := by
  rw [mobiusReal_def, letterSL_letB, coe_genB]; simp; ring

private theorem mobiusReal_letBInv (x : ℝ) :
    mobiusReal (letterSL letBInv) x = (2 * x + 1) / (x + 1) := by
  rw [mobiusReal_def, letterSL_letBInv, coe_genB_inv]; simp

private theorem letterSL_denom_ne_zero {ℓ ℓ' : Letter} (hne : ℓ' ≠ letterInv ℓ) {x : ℝ}
    (hx : x ∈ pingPongInterval ℓ'.1 ℓ'.2) :
    ((letterSL ℓ 1 0 : ℤ) : ℝ) * x + (letterSL ℓ 1 1 : ℤ) ≠ 0 := by
  rcases letter_cases ℓ with rfl | rfl | rfl | rfl <;>
    rcases letter_cases ℓ' with rfl | rfl | rfl | rfl <;>
    simp only [letterInv_letA, letterInv_letAInv, letterInv_letB, letterInv_letBInv] at hne <;>
    try exact absurd rfl hne
  all_goals
    simp only [letterSL_letA, letterSL_letAInv, letterSL_letB, letterSL_letBInv,
      coe_genA, coe_genA_inv, coe_genB, coe_genB_inv, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    simp only [letA_def, letAInv_def, letB_def, letBInv_def, pingPongInterval_zero_true,
      pingPongInterval_zero_false, pingPongInterval_one_true, pingPongInterval_one_false,
      Set.mem_Ioo, Set.mem_Iio, Set.mem_Ioi] at hx
    norm_num
    linarith

private theorem letterSL_mobiusReal_mem_pingPongInterval {ℓ ℓ' : Letter} (hne : ℓ' ≠ letterInv ℓ)
    {x : ℝ} (hx : x ∈ pingPongInterval ℓ'.1 ℓ'.2) :
    mobiusReal (letterSL ℓ) x ∈ pingPongInterval ℓ.1 ℓ.2 := by
  rcases letter_cases ℓ with rfl | rfl | rfl | rfl <;>
    rcases letter_cases ℓ' with rfl | rfl | rfl | rfl <;>
    simp only [letterInv_letA, letterInv_letAInv, letterInv_letB, letterInv_letBInv] at hne <;>
    try exact absurd rfl hne
  all_goals
    simp only [mobiusReal_letA, mobiusReal_letAInv, mobiusReal_letB, mobiusReal_letBInv]
    simp only [letA_def, letAInv_def, letB_def, letBInv_def, pingPongInterval_zero_true,
      pingPongInterval_zero_false, pingPongInterval_one_true, pingPongInterval_one_false,
      Set.mem_Ioo, Set.mem_Iio, Set.mem_Ioi] at hx ⊢
    first
    | exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    | exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
        div_neg_of_neg_of_pos (by linarith) (by linarith)⟩
    | (rw [div_lt_iff₀ (by linarith)]; linarith)
    | (rw [div_lt_iff_of_neg (by linarith)]; linarith)
    | (rw [lt_div_iff₀ (by linarith)]; linarith)
    | (rw [lt_div_iff_of_neg (by linarith)]; linarith)

private theorem div_flip_one (t : ℝ) (ht : t ≠ 1) :
    (2 * t - 1) / (-t + 1) = (1 - 2 * t) / (t - 1) := by
  have : -t + 1 ≠ 0 := fun h ↦ ht (by linarith)
  have : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  field_simp; ring

private theorem div_flip_neg_one (t : ℝ) (ht : t ≠ -1) :
    (2 * t + 1) / (t + 1) = (-2 * t - 1) / (-t - 1) := by
  have : t + 1 ≠ 0 := fun h ↦ ht (by linarith)
  have : -t - 1 ≠ 0 := fun h ↦ ht (by linarith)
  field_simp; ring

/-- On any ping-pong interval `I_{ℓ'}` with `ℓ' ≠ ℓ⁻¹`, `mobiusReal (letterSL ℓ)` is strictly
increasing. -/
theorem letterSL_mobiusReal_strictMono {ℓ ℓ' : Letter} (hne : ℓ' ≠ letterInv ℓ)
    {x y : ℝ} (hx : x ∈ pingPongInterval ℓ'.1 ℓ'.2) (hy : y ∈ pingPongInterval ℓ'.1 ℓ'.2)
    (hxy : x < y) : mobiusReal (letterSL ℓ) x < mobiusReal (letterSL ℓ) y := by
  rcases letter_cases ℓ with rfl | rfl | rfl | rfl <;>
    rcases letter_cases ℓ' with rfl | rfl | rfl | rfl <;>
    simp only [letterInv_letA, letterInv_letAInv, letterInv_letB, letterInv_letBInv] at hne <;>
    try exact absurd rfl hne
  all_goals
    simp only [mobiusReal_letA, mobiusReal_letAInv, mobiusReal_letB, mobiusReal_letBInv]
    simp only [letA_def, letAInv_def, letB_def, letBInv_def, pingPongInterval_zero_true,
      pingPongInterval_zero_false, pingPongInterval_one_true, pingPongInterval_one_false,
      Set.mem_Ioo, Set.mem_Iio, Set.mem_Ioi] at hx hy ⊢
    first
    | (rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith)
    | (rw [div_flip_one x (by linarith), div_flip_one y (by linarith),
        div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith)
    | (rw [div_flip_neg_one x (by linarith), div_flip_neg_one y (by linarith),
        div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith)

/-- If `stepRank ℓ ℓ₁ < stepRank ℓ ℓ₂`, then `mobiusReal (letterSL ℓ)` maps `I_{ℓ₁}` strictly to
the left of `I_{ℓ₂}`. -/
theorem letterSL_mobiusReal_lt_of_stepRank_lt {ℓ ℓ₁ ℓ₂ : Letter}
    (h1 : ℓ₁ ≠ letterInv ℓ) (h2 : ℓ₂ ≠ letterInv ℓ) (hsr : stepRank ℓ ℓ₁ < stepRank ℓ ℓ₂)
    {x y : ℝ} (hx : x ∈ pingPongInterval ℓ₁.1 ℓ₁.2) (hy : y ∈ pingPongInterval ℓ₂.1 ℓ₂.2) :
    mobiusReal (letterSL ℓ) x < mobiusReal (letterSL ℓ) y := by
  rcases letter_cases ℓ with rfl | rfl | rfl | rfl <;>
    rcases letter_cases ℓ₁ with rfl | rfl | rfl | rfl <;>
    rcases letter_cases ℓ₂ with rfl | rfl | rfl | rfl <;>
    simp only [letterInv_letA, letterInv_letAInv, letterInv_letB, letterInv_letBInv] at h1 h2 <;>
    try exact absurd rfl h1
  all_goals try exact absurd rfl h2
  all_goals
    simp only [stepRank_def, letterRank_letA, letterRank_letAInv, letterRank_letB,
      letterRank_letBInv] at hsr
    try (exfalso; revert hsr; decide)
  all_goals
    simp only [mobiusReal_letA, mobiusReal_letAInv, mobiusReal_letB, mobiusReal_letBInv]
    simp only [letA_def, letAInv_def, letB_def, letBInv_def, pingPongInterval_zero_true,
      pingPongInterval_zero_false, pingPongInterval_one_true, pingPongInterval_one_false,
      Set.mem_Ioo, Set.mem_Iio, Set.mem_Ioi] at hx hy ⊢
    first
    | (rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith)
    | (rw [div_flip_one x (by linarith),
        div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith)
    | (rw [div_flip_neg_one y (by linarith),
        div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith)

/-- If `letterRank ℓ₁ < letterRank ℓ₂`, then every point of `I_{ℓ₁}` lies strictly to the left of
every point of `I_{ℓ₂}`. -/
theorem lt_of_letterRank_lt {ℓ₁ ℓ₂ : Letter}
    (hrk : (letterRank ℓ₁).val < (letterRank ℓ₂).val)
    {x y : ℝ} (hx : x ∈ pingPongInterval ℓ₁.1 ℓ₁.2) (hy : y ∈ pingPongInterval ℓ₂.1 ℓ₂.2) :
    x < y := by
  rcases letter_cases ℓ₁ with rfl | rfl | rfl | rfl <;>
    rcases letter_cases ℓ₂ with rfl | rfl | rfl | rfl <;>
    simp only [letterRank_letA, letterRank_letAInv, letterRank_letB, letterRank_letBInv] at hrk <;>
    try (exfalso; revert hrk; decide)
  all_goals
    simp only [letA_def, letAInv_def, letB_def, letBInv_def, pingPongInterval_zero_true,
      pingPongInterval_zero_false, pingPongInterval_one_true, pingPongInterval_one_false,
      Set.mem_Ioo, Set.mem_Iio, Set.mem_Ioi] at hx hy
    linarith

/-- Iterated Klein ping-pong: a nonempty reduced word `L` maps every point of `I_{ℓ'}` (for
`ℓ' ≠ (L.getLast)⁻¹`) into the ping-pong interval of `L.head`. -/
theorem wordSL_smul_mem_pingPongInterval :
    ∀ (L : List Letter), FreeGroup.IsReduced L → ∀ (hne : L ≠ []) {ℓ' : Letter},
      ℓ' ≠ letterInv (L.getLast hne) → ∀ {x : ℝ}, x ∈ pingPongInterval ℓ'.1 ℓ'.2 →
      ∃ y : ℝ, sl2zToPSL2R (wordSL L) • (x : OnePoint ℝ) = (y : OnePoint ℝ) ∧
        y ∈ pingPongInterval (L.head hne).1 (L.head hne).2
  | [], _, hne, _, _, _, _ => absurd rfl hne
  | [a], _, _, ℓ', hlast, x, hx =>
    ⟨mobiusReal (letterSL a) x, by
      simp only [wordSL_cons, wordSL_nil, mul_one]
      exact sl2zToPSL2R_smul_coe_of_denom_ne_zero _ (letterSL_denom_ne_zero hlast hx),
      letterSL_mobiusReal_mem_pingPongInterval hlast hx⟩
  | a :: b :: t, hred, _, ℓ', hlast, x, hx => by
    obtain ⟨y, hy_eq, hy_mem⟩ :=
      wordSL_smul_mem_pingPongInterval (b :: t) (hred.infix ⟨[a], [], by simp⟩)
        (List.cons_ne_nil b t) (by simpa using hlast) hx
    have hab : b ≠ letterInv a := fun h ↦
      (isReduced_iff_forall_ne_inv.mp hred) 0 (by simp) h.symm
    exact ⟨mobiusReal (letterSL a) y, by
      rw [wordSL_cons, map_mul, mul_smul, hy_eq]
      exact sl2zToPSL2R_smul_coe_of_denom_ne_zero _ (letterSL_denom_ne_zero hab hy_mem),
      letterSL_mobiusReal_mem_pingPongInterval hab hy_mem⟩

end

end Papers.arxiv_2501_15550
