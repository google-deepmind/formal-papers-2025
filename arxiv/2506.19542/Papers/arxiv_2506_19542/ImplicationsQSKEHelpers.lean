module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Morimae, Yuki Shirakawa, Takashi
   Yamakawa, "From Worst-Case Hardness of $\mathsf{NP}$ to Quantum Cryptography via Quantum
   Indistinguishability Obfuscation", arXiv:2506.19542, https://arxiv.org/abs/2506.19542, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.143. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19542.ObfFeed
public import Papers.arxiv_2506_19542.Primitives
import Papers.arxiv_2506_19542.ImplicationsHelpers
import CslibFrontier.Probability.PMF.Bind
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Slot-Packed Quantum Register Helpers for `(Q, Q, Q)`-iO to `QSKE`

This module provides the density-matrix, block-swap, and list-sampling utilities used by
`Papers.arxiv_2506_19542.ImplicationsQSKESim` and `Papers.arxiv_2506_19542.ImplicationsQSKE` to
prove Theorem `thm:QQQ_QSKE` and Corollary `cor:QQQ_OWSG_EFI` (`implication.tex:6-90`).

## Main definitions

* `sampleBitList`: sample an `α`-list driven by a bit-string from two distributions `μ₁, μ₀`.
* `packSlots`: pack a list of `w`-qubit states into `l.length * slotW` qubits (`w ≤ slotW`).
* `decSlotList`: independently evaluate a `QuantumEncObf` on each state in a list.
* `padSupply`: `used * w` zero qubits tensored with `tensorTuple g` for remaining supply copies.

## Main results

* `packSlots_append`: `packSlots` distributes over list append via `QuantumState.tensor`.
* `decSlotList_err_le`: union bound on bit-by-bit quantum decryption error.
* `runWith_shiftProgram_swap_reset_bind`: generate a quantum state in a scratch register, swap it
  into an empty target block, and reset scratch.
* `runWith_swap_eval_reset_bind`: swap a packed slot into scratch, run `O.eval`, and reset scratch.
* `runWith_channel_at_offset_reset_bind`: run a `QuantumChannelQPT` at a nonzero offset `q_in`,
  preserving a prefix supply state on `[0, q_in)`.
* `runWith_quantumInput_at_offset`: run a `QuantumInputQPT` at a nonzero offset `q_in`.
* `permDevice_swapBlock_supply_to_adv`: move the next supply copy `hd` from `[used * w, ...)` into
  adversary workspace `[q_in + pos, ...)`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped Kronecker NNReal ComplexOrder

/-! ### Indicator-Product Algebra Helpers -/

private theorem mul_ite_one_zero {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : (P ∧ Q) ↔ R) :
    (if P then (1 : ℂ) else 0) * (if Q then 1 else 0) = if R then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q
  · have hR : R := h.mp ⟨hP, hQ⟩; simp [hP, hQ, hR]
  · have hR : ¬ R := fun hr => hQ (h.mpr hr).2; simp [hP, hQ, hR]
  · have hR : ¬ R := fun hr => hP (h.mpr hr).1; simp [hP, hQ, hR]
  · have hR : ¬ R := fun hr => hP (h.mpr hr).1; simp [hP, hQ, hR]

private theorem star_ite_one_zero {P : Prop} [Decidable P] :
    star (if P then (1 : ℂ) else 0) = if P then 1 else 0 := by
  split_ifs <;> simp

private theorem mul3_ite_one_zero_iff_mul2 {A B C D E : Prop}
    [Decidable A] [Decidable B] [Decidable C] [Decidable D] [Decidable E]
    (h : ((A ∧ B) ∧ C) ↔ (D ∧ E)) :
    (if A then (1 : ℂ) else 0) * (if B then 1 else 0) * (if C then 1 else 0) =
      (if D then 1 else 0) * (if E then 1 else 0) := by
  rw [mul_ite_one_zero Iff.rfl, mul_ite_one_zero h, ← mul_ite_one_zero Iff.rfl]

private theorem mul2_ite_one_zero_iff_mul2 {A B C D : Prop}
    [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    (h : (A ∧ B) ↔ (C ∧ D)) :
    (if A then (1 : ℂ) else 0) * (if B then 1 else 0) =
      (if C then 1 else 0) * (if D then 1 else 0) := by
  rw [mul_ite_one_zero h, ← mul_ite_one_zero Iff.rfl]

private theorem mul_reassoc_3_2 {x y z a b c d e f g h : ℂ}
    (h1 : a * b = e * f) (h2 : c * d = g * h) :
    a * c * (x * y) * z * (b * d) = e * g * y * (z * x) * (f * h) := by
  calc a * c * (x * y) * z * (b * d)
      = (x * y * z) * ((a * b) * (c * d)) := by ring
    _ = (x * y * z) * ((e * f) * (g * h)) := by rw [h1, h2]
    _ = e * g * y * (z * x) * (f * h) := by ring

private theorem ite_one_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℂ) else 0) = if Q then 1 else 0 := by
  by_cases hP : P
  · simp [hP, h.mp hP]
  · simp [hP, mt h.mpr hP]

/-! ### Bit-Driven Sampling, `packSlots`, and `decSlotList` -/

/-- Sample a list of `msg.length` elements, drawing from `μ₁` on `true` and `μ₀` on `false`. -/
@[expose] noncomputable def sampleBitList {α : Type*} (μ₁ μ₀ : PMF α) :
    List Bool → PMF (List α)
  | [] => PMF.pure []
  | b :: bs => (if b then μ₁ else μ₀).bind fun a => (sampleBitList μ₁ μ₀ bs).map (a :: ·)

/-- Base equation for `sampleBitList` on the empty list. -/
theorem sampleBitList_nil {α : Type*} (μ₁ μ₀ : PMF α) :
    sampleBitList μ₁ μ₀ [] = PMF.pure [] := rfl

/-- Recursive step equation for `sampleBitList` on `b :: bs`. -/
theorem sampleBitList_cons {α : Type*} (μ₁ μ₀ : PMF α) (b : Bool) (bs : List Bool) :
    sampleBitList μ₁ μ₀ (b :: bs) =
      (if b then μ₁ else μ₀).bind fun a => (sampleBitList μ₁ μ₀ bs).map (a :: ·) := rfl

/-- `sampleBitList` distributes over list append. -/
theorem sampleBitList_append {α : Type*} (μ₁ μ₀ : PMF α) (m₁ m₂ : List Bool) :
    sampleBitList μ₁ μ₀ (m₁ ++ m₂) =
      (sampleBitList μ₁ μ₀ m₁).bind fun l₁ =>
        (sampleBitList μ₁ μ₀ m₂).map (l₁ ++ ·) := by
  induction m₁ with
  | nil =>
    simp only [List.nil_append, sampleBitList, PMF.pure_bind]
    exact (PMF.map_id _).symm
  | cons b bs ih =>
    simp only [List.cons_append, sampleBitList, ih, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
      PMF.map_comp, Function.comp_def]

/-- When `μ₁ = μ₀`, `sampleBitList` depends only on the message length. -/
theorem sampleBitList_same {α : Type*} (μ : PMF α) {m₀ m₁ : List Bool}
    (hlen : m₀.length = m₁.length) :
    sampleBitList μ μ m₀ = sampleBitList μ μ m₁ := by
  induction m₀ generalizing m₁ with
  | nil =>
    cases m₁ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b₀ bs₀ ih =>
    cases m₁ with
    | nil => simp at hlen
    | cons b₁ bs₁ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [sampleBitList, ite_self, ih hlen]

/-- Every list in `(sampleBitList μ₁ μ₀ msg).support` has length `msg.length`. -/
theorem length_of_mem_support_sampleBitList {α : Type*} {μ₁ μ₀ : PMF α} {msg : List Bool}
    {l : List α} (hl : l ∈ (sampleBitList μ₁ μ₀ msg).support) :
    l.length = msg.length := by
  induction msg generalizing l with
  | nil =>
    simp only [sampleBitList, PMF.support_pure, Set.mem_singleton_iff] at hl
    subst hl; rfl
  | cons b bs ih =>
    simp only [sampleBitList, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hl
    obtain ⟨_, _, rest, hrest, rfl⟩ := hl
    simp only [List.length_cons, ih hrest]

/-- Pack a list of `w`-qubit quantum states into `l.length * slotW` qubits (`w ≤ slotW`), padding
each state with `|0⟩` to `slotW` qubits. -/
noncomputable def packSlots {w slotW : ℕ} (hw : w ≤ slotW) :
    (l : List (QuantumState w)) → QuantumState (l.length * slotW)
  | [] => (QuantumState.zero 0).cast (by simp)
  | σ :: rest =>
    ((σ.embedPrefix hw).tensor (packSlots hw rest)).cast
      (by rw [List.length_cons, Nat.succ_mul, Nat.add_comm])

/-- `packSlots` on the empty list is `(QuantumState.zero 0).cast _`. -/
theorem packSlots_nil {w slotW : ℕ} (hw : w ≤ slotW) :
    packSlots hw ([] : List (QuantumState w)) = (QuantumState.zero 0).cast (by simp) := by
  rfl

/-- `packSlots` on a cons list. -/
theorem packSlots_cons {w slotW : ℕ} (hw : w ≤ slotW) (σ : QuantumState w)
    (rest : List (QuantumState w)) :
    packSlots hw (σ :: rest) =
      ((σ.embedPrefix hw).tensor (packSlots hw rest)).cast
        (by rw [List.length_cons, Nat.succ_mul, Nat.add_comm]) := by
  rfl

/-- Entrywise density-matrix formula for `packSlots`. -/
theorem packSlots_density {w slotW : ℕ} (hw : w ≤ slotW) (l : List (QuantumState w))
    (u v : Fin (l.length * slotW) → Bool) :
    (packSlots hw l).density u v =
      ∏ i : Fin l.length,
        (l[i].embedPrefix hw).density
          (fun r : Fin slotW => u ⟨i.val * slotW + r.val, by
            have := i.isLt; have := r.isLt; nlinarith⟩)
          (fun r : Fin slotW => v ⟨i.val * slotW + r.val, by
            have := i.isLt; have := r.isLt; nlinarith⟩) := by
  induction l with
  | nil =>
    rw [packSlots_nil, QuantumState.cast_density, QuantumState.zero_density]
    simp only [pureState_apply, ket_apply, List.length_nil, Finset.univ_eq_empty, Finset.prod_empty]
    have h0 (z : Fin 0 → Bool) : z = fun _ => false := funext fun i => Fin.elim0 i
    rw [h0 (u ∘ Fin.cast _), h0 (v ∘ Fin.cast _)]; simp
  | cons σ rest ih =>
    rw [packSlots_cons, QuantumState.cast_density, QuantumState.tensor_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply]
    have hfin : (∏ i : Fin (σ :: rest).length,
        ((σ :: rest)[i].embedPrefix hw).density
          (fun r : Fin slotW => u ⟨i.val * slotW + r.val, by
            have := i.isLt; have := r.isLt; nlinarith⟩)
          (fun r : Fin slotW => v ⟨i.val * slotW + r.val, by
            have := i.isLt; have := r.isLt; nlinarith⟩)) =
      (σ.embedPrefix hw).density
        (fun r : Fin slotW => u ⟨r.val, by have := r.isLt; simp; nlinarith⟩)
        (fun r : Fin slotW => v ⟨r.val, by have := r.isLt; simp; nlinarith⟩) *
      ∏ i : Fin rest.length,
        (rest[i].embedPrefix hw).density
          (fun r : Fin slotW => u ⟨(i.val + 1) * slotW + r.val, by
            have := i.isLt; have := r.isLt; simp; nlinarith⟩)
          (fun r : Fin slotW => v ⟨(i.val + 1) * slotW + r.val, by
            have := i.isLt; have := r.isLt; simp; nlinarith⟩) := by
      have hp := Fin.prod_univ_succ (n := rest.length)
        (fun i : Fin (rest.length + 1) =>
          ((σ :: rest)[i].embedPrefix hw).density
            (fun r : Fin slotW => u ⟨i.val * slotW + r.val, by
              have := i.isLt; have := r.isLt; simp only [List.length_cons]; nlinarith⟩)
            (fun r : Fin slotW => v ⟨i.val * slotW + r.val, by
              have := i.isLt; have := r.isLt; simp only [List.length_cons]; nlinarith⟩))
      refine hp.trans (congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ => ?_))
      · congr 1 <;> (funext r; exact congrArg _ (Fin.ext (by simp)))
      · congr 1
    rw [hfin, ih]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ => ?_)
    · congr 1
    · congr 1 <;>
        (funext r; dsimp [QuantumState.splitAdd_apply]; congr 1; apply Fin.ext; dsimp; ring)

/-- `packSlots` distributes over list append via `QuantumState.tensor`. -/
theorem packSlots_append {w slotW : ℕ} (hw : w ≤ slotW) (l₁ l₂ : List (QuantumState w)) :
    packSlots hw (l₁ ++ l₂) =
      ((packSlots hw l₁).tensor (packSlots hw l₂)).cast
        (by simp [List.length_append, Nat.add_mul]) := by
  ext u v
  rw [packSlots_density, QuantumState.cast_density, QuantumState.tensor_density]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, packSlots_density]
  let e : Fin (l₁ ++ l₂).length ≃ Fin l₁.length ⊕ Fin l₂.length :=
    (finCongr (List.length_append)).trans finSumFinEquiv.symm
  rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
    (Finset.prod_congr rfl fun j _ => ?_)
  · have hlt : i.val < l₁.length := i.isLt
    have hev : (e.symm (Sum.inl i)).val = i.val := by simp [e]
    have hel : (l₁ ++ l₂)[e.symm (Sum.inl i)] = l₁[i] := by
      simp [hev, List.getElem_append_left hlt]
    rw [hel]
    congr 1
  · have hev : (e.symm (Sum.inr j)).val = l₁.length + j.val := by simp [e]
    have hel : (l₁ ++ l₂)[e.symm (Sum.inr j)] = l₂[j] := by
      simp [hev]
    rw [hel]
    congr 1 <;> (funext r; exact congrArg _ (Fin.ext (by
      simp only [Fin.val_cast, Fin.val_natAdd, hev]
      ring)))

/-- Independently evaluate a `QuantumEncObf` on each obfuscated state in a list. -/
@[expose] noncomputable def decSlotList (O : QuantumEncObf) (k : List Bool) {w : ℕ} :
    List (QuantumState w) → PMF (List Bool)
  | [] => PMF.pure []
  | σ :: rest => (O.evalBit k σ).bind fun b => (decSlotList O k rest).map (b :: ·)

/-- Base equation for `decSlotList` on the empty list. -/
theorem decSlotList_nil (O : QuantumEncObf) (k : List Bool) {w : ℕ} :
    decSlotList O k ([] : List (QuantumState w)) = PMF.pure [] := rfl

/-- Recursive step equation for `decSlotList` on `σ :: rest`. -/
theorem decSlotList_cons (O : QuantumEncObf) (k : List Bool) {w : ℕ}
    (σ : QuantumState w) (rest : List (QuantumState w)) :
    decSlotList O k (σ :: rest) =
      (O.evalBit k σ).bind fun b => (decSlotList O k rest).map (b :: ·) := rfl

/-- Union bound on the bit-by-bit quantum decryption error of `decSlotList` over `sampleBitList`. -/
theorem decSlotList_err_le (O : QuantumEncObf) {w : ℕ} (μ₁ μ₀ : PMF (QuantumState w))
    (k msg : List Bool) :
    (((sampleBitList μ₁ μ₀ msg).bind fun os =>
      (decSlotList O k os).map fun msg' => decide (msg' ≠ msg)) true).toReal ≤
      ∑ i : Fin msg.length,
        ((((if msg[i] then μ₁ else μ₀).bind fun σ =>
          (O.evalBit k σ).map fun b' => decide (b' ≠ msg[i])) true).toReal) := by
  induction msg with
  | nil => simp [sampleBitList, decSlotList, PMF.pure_bind]
  | cons b bs ih =>
    have hsum_cons :
        (∑ i : Fin (b :: bs).length,
          (((if (b :: bs)[i] then μ₁ else μ₀).bind fun σ =>
            (O.evalBit k σ).map fun b' => decide (b' ≠ (b :: bs)[i])) true).toReal) =
        (((if b then μ₁ else μ₀).bind fun σ =>
          (O.evalBit k σ).map fun b' => decide (b' ≠ b)) true).toReal +
        ∑ i : Fin bs.length,
          (((if bs[i] then μ₁ else μ₀).bind fun σ =>
            (O.evalBit k σ).map fun b' => decide (b' ≠ bs[i])) true).toReal :=
      Fin.sum_univ_succ (n := bs.length) _
    rw [hsum_cons]
    simp only [sampleBitList, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    have hsplit (σ : QuantumState w) (os : List (QuantumState w)) :
        (((decSlotList O k (σ :: os)).map fun msg' => decide (msg' ≠ b :: bs)) true).toReal ≤
          (((O.evalBit k σ).map fun b' => decide (b' ≠ b)) true).toReal +
          (((decSlotList O k os).map fun bs' => decide (bs' ≠ bs)) true).toReal := by
      simp only [decSlotList, PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [PMF.bind_apply, tsum_bool]
      have h1 : ∀ b' : Bool,
          (O.evalBit k σ b' * ((decSlotList O k os).map
            (fun bs' => decide (b' :: bs' ≠ b :: bs))) true) ≤
          (if b' ≠ b then O.evalBit k σ b' else
            ((decSlotList O k os).map fun bs' => decide (bs' ≠ bs)) true) := by
        intro b'
        by_cases hbb : b' = b
        · subst hbb
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.cons.injEq, true_and]
          exact mul_le_of_le_one_left zero_le (PMF.coe_le_one _ _)
        · simp only [ne_eq, hbb, not_false_eq_true, ↓reduceIte]
          exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
      have htrue_eq : (((O.evalBit k σ).map fun b' => decide (b' ≠ b)) true) =
          O.evalBit k σ (!b) := by
        rw [PMF.map_apply, tsum_bool]; cases b <;> simp
      have hle_enn :
          O.evalBit k σ false * ((decSlotList O k os).map
              (fun bs' => decide (false :: bs' ≠ b :: bs))) true +
            O.evalBit k σ true * ((decSlotList O k os).map
              (fun bs' => decide (true :: bs' ≠ b :: bs))) true ≤
          (((O.evalBit k σ).map fun b' => decide (b' ≠ b)) true) +
            (((decSlotList O k os).map fun bs' => decide (bs' ≠ bs)) true) := by
        rw [htrue_eq]
        have hf := h1 false; have ht := h1 true
        cases b
        · simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.not_false] at hf ht ⊢
          exact (add_le_add hf ht).trans_eq (add_comm _ _)
        · simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, not_true_eq_false,
            Bool.not_true] at hf ht ⊢
          exact add_le_add hf ht
      have hne1 : (((O.evalBit k σ).map fun b' => decide (b' ≠ b)) true) ≠ ⊤ :=
        PMF.apply_ne_top _ _
      have hne2 : (((decSlotList O k os).map fun bs' => decide (bs' ≠ bs)) true) ≠ ⊤ :=
        PMF.apply_ne_top _ _
      calc _ ≤ ((((O.evalBit k σ).map fun b' => decide (b' ≠ b)) true) +
                (((decSlotList O k os).map fun bs' => decide (bs' ≠ bs)) true)).toReal :=
              ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hle_enn
        _ = _ := ENNReal.toReal_add hne1 hne2
    set μb := if b then μ₁ else μ₀
    have hstep_enn :
        ((μb.bind fun σ => (sampleBitList μ₁ μ₀ bs).bind fun os =>
          (decSlotList O k (σ :: os)).map fun msg' => decide (msg' ≠ b :: bs)) true) ≤
        ((μb.bind fun σ => (O.evalBit k σ).map fun b' => decide (b' ≠ b)) true) +
        (((sampleBitList μ₁ μ₀ bs).bind fun os =>
          (decSlotList O k os).map fun bs' => decide (bs' ≠ bs)) true) := by
      have hinner (σ : QuantumState w) :
          (((sampleBitList μ₁ μ₀ bs).bind fun os =>
            (decSlotList O k (σ :: os)).map fun msg' => decide (msg' ≠ b :: bs)) true) ≤
          (((O.evalBit k σ).map fun b' => decide (b' ≠ b)) true) +
          (((sampleBitList μ₁ μ₀ bs).bind fun os =>
            (decSlotList O k os).map fun bs' => decide (bs' ≠ bs)) true) := by
        rw [PMF.bind_apply, PMF.bind_apply]
        have hconst : (((O.evalBit k σ).map fun b' => decide (b' ≠ b)) true) =
            ∑' os, sampleBitList μ₁ μ₀ bs os *
              (((O.evalBit k σ).map fun b' => decide (b' ≠ b)) true) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rw [hconst, ← tsum_add]
        refine tsum_le_tsum fun os => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        have hne_l : (((decSlotList O k (σ :: os)).map
            fun msg' => decide (msg' ≠ b :: bs)) true) ≠ ⊤ := PMF.apply_ne_top _ _
        have hne_r : (((O.evalBit k σ).map fun b' => decide (b' ≠ b)) true) +
            (((decSlotList O k os).map fun bs' => decide (bs' ≠ bs)) true) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩
        rw [← ENNReal.toReal_le_toReal hne_l hne_r,
          ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
        exact hsplit σ os
      rw [PMF.bind_apply, PMF.bind_apply]
      have hconst : (((sampleBitList μ₁ μ₀ bs).bind fun os =>
            (decSlotList O k os).map fun bs' => decide (bs' ≠ bs)) true) =
          ∑' σ, μb σ * (((sampleBitList μ₁ μ₀ bs).bind fun os =>
            (decSlotList O k os).map fun bs' => decide (bs' ≠ bs)) true) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [hconst, ← tsum_add]
      refine tsum_le_tsum fun σ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hinner σ) zero_le
    have hne1 : ((μb.bind fun σ => (O.evalBit k σ).map fun b' => decide (b' ≠ b)) true) ≠ ⊤ :=
      PMF.apply_ne_top _ _
    have hne2 : (((sampleBitList μ₁ μ₀ bs).bind fun os =>
        (decSlotList O k os).map fun bs' => decide (bs' ≠ bs)) true) ≠ ⊤ :=
      PMF.apply_ne_top _ _
    have hstep_r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hstep_enn
    rw [ENNReal.toReal_add hne1 hne2] at hstep_r
    linarith

/-! ### Quantum Register Prefix, Tensor, Block-Swap, and Offset-Channel Identities -/

/-- Embedding a `QuantumState` twice via `embedPrefix` collapses to a single `embedPrefix`. -/
theorem embedPrefix_embedPrefix {q m M : ℕ} (hqm : q ≤ m) (hmM : m ≤ M) (ρ : QuantumState q) :
    (ρ.embedPrefix hqm).embedPrefix hmM = ρ.embedPrefix (le_trans hqm hmM) := by
  ext u v
  rw [QuantumState.embedPrefix_density, QuantumState.embedPrefix_density,
    QuantumState.embedPrefix_density]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply,
    star_ite_one_zero]
  have h1 (x : Fin M → Bool) :
      (QuantumState.splitPrefix hqm (QuantumState.splitPrefix hmM x).1).1 =
        (QuantumState.splitPrefix (le_trans hqm hmM) x).1 := by
    funext i; exact congrArg x (Fin.ext (by simp))
  have hz (x : Fin M → Bool) :
      ((QuantumState.splitPrefix hqm (QuantumState.splitPrefix hmM x).1).2 = (fun _ => false) ∧
        (QuantumState.splitPrefix hmM x).2 = (fun _ => false)) ↔
      (QuantumState.splitPrefix (le_trans hqm hmM) x).2 = (fun _ => false) := by
    constructor
    · rintro ⟨ha, hb⟩; funext i
      by_cases hi : i.val < m - q
      · exact congrFun ha ⟨i.val, hi⟩
      · have := congrFun hb ⟨i.val - (m - q), by omega⟩
        simpa [QuantumState.splitPrefix_apply,
          show m + (i.val - (m - q)) = q + i.val by omega] using this
    · intro h; refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · exact congrFun h ⟨i.val, by omega⟩
      · have := congrFun h ⟨m - q + i.val, by omega⟩
        simpa [QuantumState.splitPrefix_apply,
          show q + (m - q + i.val) = m + i.val by omega] using this
  rw [h1 u, h1 v]
  have hu := mul_ite_one_zero (hz u); have hv := mul_ite_one_zero (hz v)
  rw [← hu, ← hv]; ring

/-- `toDevice` on an `embedPrefix` state collapses to `toDevice`. -/
theorem toDevice_embedPrefix {q m M : ℕ} (hqm : q ≤ m) (hmM : m ≤ M) (ρ : QuantumState q) :
    (ρ.embedPrefix hqm).toDevice hmM = ρ.toDevice (le_trans hqm hmM) := by
  apply DeviceState.ext
  · ext p r
    rw [QuantumState.toDevice_density, QuantumState.toDevice_density,
      embedPrefix_embedPrefix hqm hmM ρ]
  · exact Subsingleton.elim _ _

/-- `toDevice` on a `cast` state equals `toDevice`. -/
theorem toDevice_cast {q₁ q₂ M : ℕ} (hq : q₁ = q₂) (hM : q₂ ≤ M) (ρ : QuantumState q₁) :
    (ρ.cast hq).toDevice hM = ρ.toDevice (hq ▸ hM) := by
  subst hq; rfl

/-- Padding the right factor of a tensor product with zeros equals embedding the tensor product. -/
theorem embedPrefix_tensor_embedPrefix {q w slotW M : ℕ} (hw : w ≤ slotW)
    (hM : q + slotW ≤ M) (ρ : QuantumState q) (σ : QuantumState w) :
    (ρ.tensor (σ.embedPrefix hw)).embedPrefix hM =
      (ρ.tensor σ).embedPrefix (by omega : q + w ≤ M) := by
  ext u v
  rw [QuantumState.embedPrefix_density, QuantumState.embedPrefix_density]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, QuantumState.tensor_density, QuantumState.embedPrefix_density,
    QuantumState.zero_density, pureState_apply, ket_apply, star_ite_one_zero]
  have hL (x : Fin M → Bool) :
      (QuantumState.splitAdd q slotW (QuantumState.splitPrefix hM x).1).1 =
        (QuantumState.splitAdd q w (QuantumState.splitPrefix (by omega : q + w ≤ M) x).1).1 := by
    funext i; exact congrArg x (Fin.ext (by simp))
  have hR (x : Fin M → Bool) :
      (QuantumState.splitPrefix hw
        (QuantumState.splitAdd q slotW (QuantumState.splitPrefix hM x).1).2).1 =
      (QuantumState.splitAdd q w (QuantumState.splitPrefix (by omega : q + w ≤ M) x).1).2 := by
    funext i; exact congrArg x (Fin.ext (by simp))
  have hZ (x : Fin M → Bool) :
      ((QuantumState.splitPrefix hw
          (QuantumState.splitAdd q slotW (QuantumState.splitPrefix hM x).1).2).2 =
          (fun _ => false) ∧
        (QuantumState.splitPrefix hM x).2 = (fun _ => false)) ↔
      (QuantumState.splitPrefix (by omega : q + w ≤ M) x).2 = (fun _ => false) := by
    constructor
    · rintro ⟨h1, h2⟩; funext i
      by_cases hi : i.val < slotW - w
      · have := congrFun h1 ⟨i.val, hi⟩
        simpa [QuantumState.splitAdd_apply, QuantumState.splitPrefix_apply,
          show q + (w + i.val) = q + w + i.val by omega] using this
      · have := congrFun h2 ⟨i.val - (slotW - w), by omega⟩
        simpa [QuantumState.splitPrefix_apply,
          show q + slotW + (i.val - (slotW - w)) = q + w + i.val by omega] using this
    · intro h; refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · have := congrFun h ⟨i.val, by omega⟩
        simpa [QuantumState.splitAdd_apply, QuantumState.splitPrefix_apply,
          show q + (w + i.val) = q + w + i.val by omega] using this
      · have := congrFun h ⟨slotW - w + i.val, by omega⟩
        simpa [QuantumState.splitPrefix_apply,
          show q + w + (slotW - w + i.val) = q + slotW + i.val by omega] using this
  rw [hL u, hL v, hR u, hR v]
  have hu := mul_ite_one_zero (hZ u); have hv := mul_ite_one_zero (hZ v)
  rw [← hu, ← hv]; ring

/-- `toDevice` on `ρ₁.tensor (ρ₂.embedPrefix hq)` collapses the inner `embedPrefix`. -/
theorem toDevice_tensor_embedPrefix {q₁ q₂ q₂' M : ℕ} (hq : q₂ ≤ q₂') (hM : q₁ + q₂' ≤ M)
    (ρ₁ : QuantumState q₁) (ρ₂ : QuantumState q₂) :
    (ρ₁.tensor (ρ₂.embedPrefix hq)).toDevice hM =
      (ρ₁.tensor ρ₂).toDevice (by omega : q₁ + q₂ ≤ M) := by
  apply DeviceState.ext
  · ext p r
    rw [QuantumState.toDevice_density, QuantumState.toDevice_density,
      embedPrefix_tensor_embedPrefix hq hM ρ₁ ρ₂]
  · exact Subsingleton.elim _ _

/-- Associativity of `QuantumState.tensor` inside `toDevice`. -/
theorem toDevice_tensor_assoc {q₁ q₂ q₃ M : ℕ} (hM : q₁ + q₂ + q₃ ≤ M)
    (ρ₁ : QuantumState q₁) (ρ₂ : QuantumState q₂) (ρ₃ : QuantumState q₃) :
    ((ρ₁.tensor ρ₂).tensor ρ₃).toDevice hM =
      (ρ₁.tensor (ρ₂.tensor ρ₃)).toDevice (by omega : q₁ + (q₂ + q₃) ≤ M) := by
  apply DeviceState.ext
  · ext p r
    rw [QuantumState.toDevice_density, QuantumState.toDevice_density,
      QuantumState.embedPrefix_density, QuantumState.embedPrefix_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, QuantumState.tensor_density, QuantumState.zero_density,
      pureState_apply, ket_apply]
    have h1 (x : Fin M → Bool) :
        (QuantumState.splitAdd q₁ q₂ (QuantumState.splitAdd (q₁ + q₂) q₃
          (QuantumState.splitPrefix hM x).1).1).1 =
        (QuantumState.splitAdd q₁ (q₂ + q₃)
          (QuantumState.splitPrefix (by omega : q₁ + (q₂ + q₃) ≤ M) x).1).1 := by
      funext i; exact congrArg x (Fin.ext (by simp))
    have h2 (x : Fin M → Bool) :
        (QuantumState.splitAdd q₁ q₂ (QuantumState.splitAdd (q₁ + q₂) q₃
          (QuantumState.splitPrefix hM x).1).1).2 =
        (QuantumState.splitAdd q₂ q₃ (QuantumState.splitAdd q₁ (q₂ + q₃)
          (QuantumState.splitPrefix (by omega : q₁ + (q₂ + q₃) ≤ M) x).1).2).1 := by
      funext i; exact congrArg x (Fin.ext (by simp))
    have h3 (x : Fin M → Bool) :
        (QuantumState.splitAdd (q₁ + q₂) q₃ (QuantumState.splitPrefix hM x).1).2 =
        (QuantumState.splitAdd q₂ q₃ (QuantumState.splitAdd q₁ (q₂ + q₃)
          (QuantumState.splitPrefix (by omega : q₁ + (q₂ + q₃) ≤ M) x).1).2).2 := by
      funext i; exact congrArg x (Fin.ext (by
        simp only [Fin.val_castLE, Fin.val_natAdd]; omega))
    have hz (x : Fin M → Bool) :
        (QuantumState.splitPrefix hM x).2 = (fun _ => false) ↔
          (QuantumState.splitPrefix (by omega : q₁ + (q₂ + q₃) ≤ M) x).2 = (fun _ => false) := by
      constructor
      · intro hx; funext i
        have := congrFun hx ⟨i.val, by omega⟩
        simpa [QuantumState.splitPrefix_apply,
          show q₁ + (q₂ + q₃) + i.val = q₁ + q₂ + q₃ + i.val by omega] using this
      · intro hx; funext i
        have := congrFun hx ⟨i.val, by omega⟩
        simpa [QuantumState.splitPrefix_apply,
          show q₁ + (q₂ + q₃) + i.val = q₁ + q₂ + q₃ + i.val by omega] using this
    rw [h1 p.1, h1 r.1, h2 p.1, h2 r.1, h3 p.1, h3 r.1, ite_one_zero_congr (hz p.1),
      ite_one_zero_congr (hz r.1)]
    ring
  · exact Subsingleton.elim _ _

/-- Swapping empty wires `[q, q + w)` (after `ρ : QuantumState q`) with `[off, off + w)` inside
`productDevice (off := off) hM s_dev (ρ.embedPrefix _)`, then tracing out `[off, M)`, produces
`(ρ.tensor ((deviceToQuantumState s_dev).traceSuffix hw)).embedPrefix (q + w ≤ off)`. -/
theorem traceSuffix_permDevice_swapBlock_append {q w wS off M : ℕ} (hqw : q + w ≤ off)
    (hw : w ≤ wS) (hM : off + wS ≤ M) (ρ : QuantumState q) (s_dev : DeviceState wS Unit Unit) :
    (deviceToQuantumState (permDevice
      (blockSwapEquiv q off w (by omega) (by omega) (Or.inl hqw))
      (productDevice (off := off) hM s_dev (ρ.embedPrefix (by omega : q ≤ M - wS))))).traceSuffix
      (by omega : off ≤ M) =
    (ρ.tensor ((deviceToQuantumState s_dev).traceSuffix hw)).embedPrefix hqw := by
  let e : Fin M ≃ Fin M := blockSwapEquiv (m := M) q off w (by omega) (by omega) (Or.inl hqw)
  change (deviceToQuantumState (permDevice e _)).traceSuffix (by omega : off ≤ M) = _
  ext u v
  rw [QuantumState.traceSuffix_density, partialTraceRight_apply, QuantumState.embedPrefix_density]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    deviceToQuantumState_density, permDevice_density, productDevice_density,
    QuantumState.embedPrefix_density, QuantumState.tensor_density, QuantumState.traceSuffix_density,
    partialTraceRight_apply, Matrix.kroneckerMap_apply, QuantumState.zero_density,
    pureState_apply, ket_apply]
  let eZ : (Fin (M - off) → Bool) ≃
      (Fin w → Bool) × ((Fin (wS - w) → Bool) × (Fin (M - off - wS) → Bool)) :=
    { toFun := fun z =>
        (fun a => z ⟨a.val, by omega⟩,
         (fun b => z ⟨w + b.val, by omega⟩,
          fun c => z ⟨wS + c.val, by omega⟩))
      invFun := fun abc i =>
        if h1 : i.val < w then abc.1 ⟨i.val, h1⟩
        else if h2 : i.val < wS then abc.2.1 ⟨i.val - w, by omega⟩
        else abc.2.2 ⟨i.val - wS, by omega⟩
      left_inv := fun z => by
        funext i
        by_cases h1 : i.val < w
        · simp [h1]
        · by_cases h2 : i.val < wS
          · simp only [h1, h2, ↓reduceDIte]; exact congrArg z (Fin.ext (by dsimp; omega))
          · simp only [h1, h2, ↓reduceDIte]; exact congrArg z (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨a, b, c⟩ => by
        refine Prod.ext (funext fun i => by simp [i.isLt]) (Prod.ext ?_ ?_)
        · funext i
          have hn1 : ¬ (w + i.val < w) := by omega
          have h2 : w + i.val < wS := by omega
          simp only [hn1, h2, ↓reduceDIte]; exact congrArg b (Fin.ext (by dsimp; omega))
        · funext i
          have hn1 : ¬ (wS + i.val < w) := by omega
          have hn2 : ¬ (wS + i.val < wS) := by omega
          simp only [hn1, hn2, ↓reduceDIte]; exact congrArg c (Fin.ext (by dsimp; omega)) }
  rw [← Equiv.sum_comp eZ.symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hs1 (x : Fin off → Bool) (a : Fin w → Bool) (b : Fin (wS - w) → Bool)
      (c : Fin (M - off - wS) → Bool) :
      (splitBlock hM (((QuantumState.splitPrefix (by omega : off ≤ M)).symm
        (x, eZ.symm (a, b, c))) ∘ e)).1 =
      (QuantumState.splitPrefix hw).symm
        ((QuantumState.splitAdd q w (QuantumState.splitPrefix hqw x).1).2, b) := by
    funext i
    simp only [Function.comp_apply, splitBlock_apply,
      QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
      QuantumState.splitAdd_apply, Equiv.coe_fn_symm_mk, e, blockSwapEquiv_apply, eZ]
    by_cases hi : i.val < w
    · have h1 : ¬ (q ≤ off + i.val ∧ off + i.val < q + w) := by omega
      have h2 : off ≤ off + i.val ∧ off + i.val < off + w := by omega
      have hlt : q + (off + i.val - off) < off := by omega
      simp only [h1, h2, and_self, hi, hlt, ↓reduceDIte]
      exact congrArg x (Fin.ext (by simp))
    · have h1 : ¬ (q ≤ off + i.val ∧ off + i.val < q + w) := by omega
      have h2 : ¬ (off ≤ off + i.val ∧ off + i.val < off + w) := by omega
      have hn : ¬ (off + i.val < off) := by omega
      have hlt : off + i.val - off < wS := by omega
      have hn' : ¬ (off + i.val - off < w) := by omega
      simp only [h1, h2, hi, hn, hn', hlt, ↓reduceDIte]
      exact congrArg b (Fin.ext (by dsimp; omega))
  have hs2_1 (x : Fin off → Bool) (a : Fin w → Bool) (b : Fin (wS - w) → Bool)
      (c : Fin (M - off - wS) → Bool) :
      (QuantumState.splitPrefix (by omega : q ≤ M - wS)
        (splitBlock hM (((QuantumState.splitPrefix (by omega : off ≤ M)).symm
          (x, eZ.symm (a, b, c))) ∘ e)).2).1 =
      (QuantumState.splitAdd q w (QuantumState.splitPrefix hqw x).1).1 := by
    funext i
    simp only [Function.comp_apply, splitBlock_apply,
      QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
      QuantumState.splitAdd_apply, e, blockSwapEquiv_apply, Fin.val_castLE]
    have hlt_off : i.val < off := by omega
    have h1 : ¬ (q ≤ i.val ∧ i.val < q + w) := by omega
    have h2 : ¬ (off ≤ i.val ∧ i.val < off + w) := by omega
    simp only [hlt_off, h1, h2, ↓reduceIte, ↓reduceDIte]
    exact congrArg x (Fin.ext rfl)
  have hs2_2 (x : Fin off → Bool) (a : Fin w → Bool) (b : Fin (wS - w) → Bool)
      (c : Fin (M - off - wS) → Bool) :
      (QuantumState.splitPrefix (by omega : q ≤ M - wS)
        (splitBlock hM (((QuantumState.splitPrefix (by omega : off ≤ M)).symm
          (x, eZ.symm (a, b, c))) ∘ e)).2).2 = (fun _ => false) ↔
      a = (fun _ => false) ∧ (QuantumState.splitPrefix hqw x).2 = (fun _ => false) ∧
        c = (fun _ => false) := by
    constructor
    · intro hx
      refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
      · have := congrFun hx ⟨i.val, by omega⟩
        have hlt1 : q + i.val < off := by omega
        have h1 : q ≤ q + i.val ∧ q + i.val < q + w := by omega
        have hn : ¬ (off + (q + i.val - q) < off) := by omega
        have hlt2 : off + (q + i.val - q) - off < w := by omega
        simp only [Function.comp_apply, splitBlock_apply,
          QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
          Equiv.coe_fn_symm_mk, e, blockSwapEquiv_apply, eZ, hlt1, h1, and_self, hn, hlt2,
          ↓reduceIte, ↓reduceDIte] at this
        simpa [show off + (q + i.val - q) - off = i.val by omega] using this
      · have := congrFun hx ⟨w + i.val, by omega⟩
        have hlt1 : q + (w + i.val) < off := by omega
        have h1 : ¬ (q ≤ q + (w + i.val) ∧ q + (w + i.val) < q + w) := by omega
        have h2 : ¬ (off ≤ q + (w + i.val) ∧ q + (w + i.val) < off + w) := by omega
        simp only [Function.comp_apply, splitBlock_apply,
          QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
          e, blockSwapEquiv_apply, hlt1, h1, h2, ↓reduceIte, ↓reduceDIte]
          at this
        simpa [QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
          show q + (w + i.val) = q + w + i.val by omega] using this
      · have := congrFun hx ⟨off - q + i.val, by omega⟩
        have hn1 : ¬ (q + (off - q + i.val) < off) := by omega
        have h1 : ¬ (q ≤ q + (off - q + i.val) + wS ∧ q + (off - q + i.val) + wS < q + w) := by
          omega
        have h2 : ¬ (off ≤ q + (off - q + i.val) + wS ∧ q + (off - q + i.val) + wS < off + w) := by
          omega
        have hn2 : ¬ (q + (off - q + i.val) + wS < off) := by omega
        have hn3 : ¬ (q + (off - q + i.val) + wS - off < w) := by omega
        have hn4 : ¬ (q + (off - q + i.val) + wS - off < wS) := by omega
        simp only [Function.comp_apply, splitBlock_apply,
          QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
          Equiv.coe_fn_symm_mk, e, blockSwapEquiv_apply, eZ, hn1, h1, h2, hn2, hn3, hn4,
          ↓reduceIte, ↓reduceDIte] at this
        simpa [show q + (off - q + i.val) + wS - off - wS = i.val by omega] using this
    · rintro ⟨ha, hrem, hc⟩
      funext i
      simp only [Function.comp_apply, splitBlock_apply,
        QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
        Equiv.coe_fn_symm_mk, e, blockSwapEquiv_apply, eZ]
      by_cases hlt : q + i.val < off
      · simp only [hlt, ↓reduceIte]
        by_cases hiw : i.val < w
        · have h1 : q ≤ q + i.val ∧ q + i.val < q + w := by omega
          have hn : ¬ (off + (q + i.val - q) < off) := by omega
          have hlt2 : off + (q + i.val - q) - off < w := by omega
          simp only [h1, and_self, hn, hlt2, ↓reduceDIte]
          exact congrFun ha ⟨off + (q + i.val - q) - off, hlt2⟩
        · have h1 : ¬ (q ≤ q + i.val ∧ q + i.val < q + w) := by omega
          have h2 : ¬ (off ≤ q + i.val ∧ q + i.val < off + w) := by omega
          simp only [h1, h2, hlt, ↓reduceDIte]
          have := congrFun hrem ⟨i.val - w, by omega⟩
          simpa [QuantumState.splitPrefix_apply,
            show q + w + (i.val - w) = q + i.val by omega] using this
      · have h1 : ¬ (q ≤ q + i.val + wS ∧ q + i.val + wS < q + w) := by omega
        have h2 : ¬ (off ≤ q + i.val + wS ∧ q + i.val + wS < off + w) := by omega
        have hn2 : ¬ (q + i.val + wS < off) := by omega
        have hn3 : ¬ (q + i.val + wS - off < w) := by omega
        have hn4 : ¬ (q + i.val + wS - off < wS) := by omega
        simp only [hlt, h1, h2, hn2, hn3, hn4, ↓reduceIte, ↓reduceDIte]
        exact congrFun hc ⟨q + i.val + wS - off - wS, by omega⟩
  simp_rw [hs1, hs2_1, fun a b c => ite_one_zero_congr (hs2_2 u a b c),
    fun a b c => ite_one_zero_congr (hs2_2 v a b c)]
  rw [Finset.sum_eq_single (fun _ : Fin w => false)]
  · rw [Finset.sum_comm, Finset.sum_eq_single (fun _ : Fin (M - off - wS) => false)]
    · simp only [true_and, and_true]
      rw [← Finset.sum_mul]
      ring
    · intro c _ hc
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Run a `wS`-qubit quantum-state preparation program `P` in scratch `[off, off + wS)`, swap its
`w`-qubit output into `[q, q + w)` (after `ρ : QuantumState q`), reset `[off, M)`, and continue
with `cont`. -/
theorem runWith_shiftProgram_swap_reset_bind {β : Type} {q w wS off M : ℕ}
    (hqw : q + w ≤ off) (hw : w ≤ wS) (hM : off + wS ≤ M)
    (P : WordOracleComp DeviceOp Unit) (cont : WordOracleComp DeviceOp β) (ρ : QuantumState q) :
    (ProbOracleComp.runWith (qHandler M)
      (do
        shiftProgram off wS P
        swapBlock q off w
        resetRange off (M - off)
        cont)
      (ρ.toDevice (by omega : q ≤ M))).map Prod.fst =
    ((ProbOracleComp.runWith (qHandler wS) P (zeroDevice wS)).map
      fun p => (deviceToQuantumState p.2).traceSuffix hw).bind fun σ =>
      (ProbOracleComp.runWith (qHandler M) cont
        ((ρ.tensor σ).toDevice (by omega : q + w ≤ M))).map Prod.fst := by
  have h1 : ρ.toDevice (by omega : q ≤ M) =
      productDevice (off := off) hM (zeroDevice wS) (ρ.embedPrefix (by omega : q ≤ M - wS)) :=
    toDevice_eq_productDevice_right (by omega : q ≤ off) hM ρ
  rw [h1, ProbOracleComp.runWith_bind, runWith_shiftProgram_product (off := off) hM,
    PMF.map_bind, PMF.bind_map, PMF.bind_map]
  congr 1; funext ⟨_, s_dev⟩
  dsimp only [Function.comp_apply]
  rw [ProbOracleComp.runWith_bind,
    runWith_swapBlock q off w (by omega) (by omega) (Or.inl hqw), PMF.pure_bind,
    runWith_resetRange_suffix_bind (by omega : off ≤ M) cont,
    traceSuffix_permDevice_swapBlock_append hqw hw hM ρ s_dev,
    toDevice_embedPrefix]

/-- Swapping slot `0` of `(zero off_slot).tensor ((σ.embedPrefix hw).tensor ρ_tail)` into scratch
`[q, q + w)` leaves `(zero (off_slot + slotW)).tensor ρ_tail` on `[0, q)` and puts `σ` into
`[q, q + w)`. -/
theorem permDevice_swapBlock_extract_slot {off_slot w slotW q_tail q M : ℕ}
    (hw : w ≤ slotW) (hq : off_slot + (slotW + q_tail) ≤ q) (hM : q + w ≤ M)
    (σ : QuantumState w) (ρ_tail : QuantumState q_tail) :
    permDevice (blockSwapEquiv off_slot q w (by omega) hM (Or.inl (by omega)))
      (((QuantumState.zero off_slot).tensor ((σ.embedPrefix hw).tensor ρ_tail)).toDevice
        (by omega : off_slot + (slotW + q_tail) ≤ M)) =
    productDevice (off := q) hM (σ.toDevice le_rfl)
      ((((QuantumState.zero (off_slot + slotW)).tensor ρ_tail).embedPrefix
        (by omega : off_slot + slotW + q_tail ≤ M - w))) := by
  let e : Fin M ≃ Fin M := blockSwapEquiv (m := M) off_slot q w (by omega) hM (Or.inl (by omega))
  apply DeviceState.ext
  · ext p r
    rw [permDevice_density]
    change (((QuantumState.zero off_slot).tensor ((σ.embedPrefix hw).tensor ρ_tail)).toDevice
        (by omega : off_slot + (slotW + q_tail) ≤ M)).density (p.1 ∘ e, p.2) (r.1 ∘ e, r.2) = _
    rw [QuantumState.toDevice_density, productDevice_density, QuantumState.toDevice_density,
      QuantumState.embedPrefix_density, QuantumState.embedPrefix_density,
      QuantumState.embedPrefix_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, QuantumState.tensor_density, QuantumState.embedPrefix_density,
      QuantumState.zero_density, pureState_apply, ket_apply, star_ite_one_zero]
    have hσ (x : Fin M → Bool) :
        (QuantumState.splitPrefix hw
          (QuantumState.splitAdd slotW q_tail
            (QuantumState.splitAdd off_slot (slotW + q_tail)
              (QuantumState.splitPrefix (by omega : off_slot + (slotW + q_tail) ≤ M)
                (x ∘ e)).1).2).1).1 =
        (QuantumState.splitPrefix le_rfl (splitBlock hM x).1).1 := by
      funext i
      simp only [Function.comp_apply, QuantumState.splitPrefix_apply, QuantumState.splitAdd_apply,
        splitBlock_apply, e, blockSwapEquiv_apply, Fin.val_castLE, Fin.val_natAdd, Fin.val_castAdd]
      have h1 : off_slot ≤ off_slot + i.val ∧ off_slot + i.val < off_slot + w := by omega
      simp only [h1]
      exact congrArg x (Fin.ext (by dsimp; omega))
    have htail (x : Fin M → Bool) :
        (QuantumState.splitAdd slotW q_tail
          (QuantumState.splitAdd off_slot (slotW + q_tail)
            (QuantumState.splitPrefix (by omega : off_slot + (slotW + q_tail) ≤ M)
              (x ∘ e)).1).2).2 =
        (QuantumState.splitAdd (off_slot + slotW) q_tail
          (QuantumState.splitPrefix (by omega : off_slot + slotW + q_tail ≤ M - w)
            (splitBlock hM x).2).1).2 := by
      funext i
      simp only [Function.comp_apply, QuantumState.splitPrefix_apply, QuantumState.splitAdd_apply,
        splitBlock_apply, e, blockSwapEquiv_apply, Fin.val_castLE, Fin.val_natAdd]
      have h1 : ¬ (off_slot ≤ off_slot + (slotW + i.val) ∧
          off_slot + (slotW + i.val) < off_slot + w) := by omega
      have h2 : ¬ (q ≤ off_slot + (slotW + i.val) ∧ off_slot + (slotW + i.val) < q + w) := by
        omega
      have hlt : off_slot + slotW + i.val < q := by omega
      simp only [h1, h2, hlt, ↓reduceIte, ↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp; omega))
    have hzero_iff (x : Fin M → Bool) :
        (((QuantumState.splitAdd off_slot (slotW + q_tail)
            (QuantumState.splitPrefix (by omega : off_slot + (slotW + q_tail) ≤ M)
              (x ∘ e)).1).1 = (fun _ => false) ∧
          (QuantumState.splitPrefix hw
            (QuantumState.splitAdd slotW q_tail
              (QuantumState.splitAdd off_slot (slotW + q_tail)
                (QuantumState.splitPrefix (by omega : off_slot + (slotW + q_tail) ≤ M)
                  (x ∘ e)).1).2).1).2 = (fun _ => false)) ∧
          (QuantumState.splitPrefix (by omega : off_slot + (slotW + q_tail) ≤ M)
            (x ∘ e)).2 = (fun _ => false)) ↔
        ((QuantumState.splitAdd (off_slot + slotW) q_tail
            (QuantumState.splitPrefix (by omega : off_slot + slotW + q_tail ≤ M - w)
              (splitBlock hM x).2).1).1 = (fun _ => false) ∧
          (QuantumState.splitPrefix (by omega : off_slot + slotW + q_tail ≤ M - w)
            (splitBlock hM x).2).2 = (fun _ => false)) := by
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨funext fun i => ?_, funext fun i => ?_⟩
        · simp only [QuantumState.splitAdd_apply, QuantumState.splitPrefix_apply, splitBlock_apply,
            Fin.val_castLE, Fin.val_castAdd]
          have hltq : i.val < q := by omega
          simp only [hltq, ↓reduceIte]
          by_cases hi1 : i.val < off_slot
          · have := congrFun h1 ⟨i.val, hi1⟩
            have hn1 : ¬ (off_slot ≤ i.val ∧ i.val < off_slot + w) := by omega
            have hn2 : ¬ (q ≤ i.val ∧ i.val < q + w) := by omega
            simpa [QuantumState.splitAdd_apply, QuantumState.splitPrefix_apply, e,
              blockSwapEquiv_apply, hn1, hn2] using this
          · by_cases hi2 : i.val < off_slot + w
            · have := congrFun h3 ⟨q - (off_slot + (slotW + q_tail)) + (i.val - off_slot),
                by omega⟩
              have hn1 : ¬ (off_slot ≤ off_slot + (slotW + q_tail) +
                  (q - (off_slot + (slotW + q_tail)) + (i.val - off_slot)) ∧
                  off_slot + (slotW + q_tail) +
                    (q - (off_slot + (slotW + q_tail)) + (i.val - off_slot)) < off_slot + w) := by
                omega
              have hq2 : q ≤ off_slot + (slotW + q_tail) +
                  (q - (off_slot + (slotW + q_tail)) + (i.val - off_slot)) ∧
                  off_slot + (slotW + q_tail) +
                    (q - (off_slot + (slotW + q_tail)) + (i.val - off_slot)) < q + w := by omega
              simp only [Function.comp_apply, QuantumState.splitPrefix_apply, e,
                blockSwapEquiv_apply, hn1, hq2, ↓reduceDIte] at this
              simpa [show off_slot + (off_slot + (slotW + q_tail) +
                (q - (off_slot + (slotW + q_tail)) + (i.val - off_slot)) - q) = i.val by omega]
                using this
            · have := congrFun h2 ⟨i.val - off_slot - w, by omega⟩
              have hn1 : ¬ (off_slot ≤ off_slot + (w + (i.val - off_slot - w)) ∧
                  off_slot + (w + (i.val - off_slot - w)) < off_slot + w) := by omega
              have hn2 : ¬ (q ≤ off_slot + (w + (i.val - off_slot - w)) ∧
                  off_slot + (w + (i.val - off_slot - w)) < q + w) := by omega
              simp only [Function.comp_apply, QuantumState.splitPrefix_apply,
                QuantumState.splitAdd_apply,
                e, blockSwapEquiv_apply, Fin.val_castLE, Fin.val_natAdd,
                Fin.val_castAdd, hn1, hn2, ↓reduceDIte] at this
              simpa [show off_slot + (w + (i.val - off_slot - w)) = i.val by omega] using this
        · simp only [QuantumState.splitPrefix_apply, splitBlock_apply]
          by_cases hltq : off_slot + slotW + q_tail + i.val < q
          · simp only [hltq, ↓reduceIte]
            have := congrFun h3 ⟨i.val, by omega⟩
            have hn1 : ¬ (off_slot ≤ off_slot + (slotW + q_tail) + i.val ∧
                off_slot + (slotW + q_tail) + i.val < off_slot + w) := by omega
            have hn2 : ¬ (q ≤ off_slot + (slotW + q_tail) + i.val ∧
                off_slot + (slotW + q_tail) + i.val < q + w) := by omega
            simp only [Function.comp_apply, QuantumState.splitPrefix_apply, e,
              blockSwapEquiv_apply, hn1, hn2, ↓reduceDIte] at this
            simpa [show off_slot + (slotW + q_tail) + i.val =
              off_slot + slotW + q_tail + i.val by omega] using this
          · simp only [hltq, ↓reduceIte]
            have := congrFun h3 ⟨i.val + w, by omega⟩
            have hn1 : ¬ (off_slot ≤ off_slot + (slotW + q_tail) + (i.val + w) ∧
                off_slot + (slotW + q_tail) + (i.val + w) < off_slot + w) := by omega
            have hn2 : ¬ (q ≤ off_slot + (slotW + q_tail) + (i.val + w) ∧
                off_slot + (slotW + q_tail) + (i.val + w) < q + w) := by omega
            simp only [Function.comp_apply, QuantumState.splitPrefix_apply, e,
              blockSwapEquiv_apply, hn1, hn2, ↓reduceDIte] at this
            simpa [show off_slot + (slotW + q_tail) + (i.val + w) =
              off_slot + slotW + q_tail + i.val + w by omega] using this
      · rintro ⟨ha, hb⟩
        refine ⟨⟨funext fun i => ?_, funext fun i => ?_⟩, funext fun i => ?_⟩
        · have := congrFun ha ⟨i.val, by omega⟩
          have hn1 : ¬ (off_slot ≤ i.val ∧ i.val < off_slot + w) := by omega
          have hn2 : ¬ (q ≤ i.val ∧ i.val < q + w) := by omega
          have hltq : i.val < q := by omega
          simp only [QuantumState.splitAdd_apply, QuantumState.splitPrefix_apply, splitBlock_apply,
            Fin.val_castLE, Fin.val_castAdd, hltq, ↓reduceIte] at this
          simp only [Function.comp_apply, QuantumState.splitAdd_apply,
            QuantumState.splitPrefix_apply,
            e, blockSwapEquiv_apply, Fin.val_castLE, Fin.val_castAdd, hn1, hn2, ↓reduceDIte]
          convert this using 2
          exact Fin.ext (by simp)
        · have := congrFun ha ⟨off_slot + w + i.val, by omega⟩
          have hn1 : ¬ (off_slot ≤ off_slot + (w + i.val) ∧
              off_slot + (w + i.val) < off_slot + w) := by omega
          have hn2 : ¬ (q ≤ off_slot + (w + i.val) ∧ off_slot + (w + i.val) < q + w) := by omega
          have hltq : off_slot + w + i.val < q := by omega
          simp only [QuantumState.splitAdd_apply, QuantumState.splitPrefix_apply, splitBlock_apply,
            Fin.val_castLE, Fin.val_castAdd, hltq, ↓reduceIte] at this
          simp only [Function.comp_apply, QuantumState.splitAdd_apply,
            QuantumState.splitPrefix_apply, e, blockSwapEquiv_apply, Fin.val_castLE, Fin.val_natAdd,
            Fin.val_castAdd, hn1, hn2, ↓reduceDIte]
          convert this using 2
          exact Fin.ext (by dsimp; omega)
        · simp only [Function.comp_apply, QuantumState.splitPrefix_apply, e, blockSwapEquiv_apply]
          have hn1 : ¬ (off_slot ≤ off_slot + (slotW + q_tail) + i.val ∧
              off_slot + (slotW + q_tail) + i.val < off_slot + w) := by omega
          simp only [hn1, ↓reduceDIte]
          by_cases hq2 : q ≤ off_slot + (slotW + q_tail) + i.val ∧
              off_slot + (slotW + q_tail) + i.val < q + w
          · simp only [hq2]
            have := congrFun ha ⟨off_slot + (off_slot + (slotW + q_tail) + i.val - q), by omega⟩
            have hltq : off_slot + (off_slot + (slotW + q_tail) + i.val - q) < q := by omega
            simpa [QuantumState.splitAdd_apply, QuantumState.splitPrefix_apply, splitBlock_apply,
              hltq] using this
          · simp only [hq2, ↓reduceDIte]
            by_cases hltq : off_slot + (slotW + q_tail) + i.val < q
            · have := congrFun hb ⟨i.val, by omega⟩
              have hltq' : off_slot + slotW + q_tail + i.val < q := by omega
              simp only [QuantumState.splitPrefix_apply, splitBlock_apply, hltq', ↓reduceIte]
                at this
              simpa [show off_slot + (slotW + q_tail) + i.val =
                off_slot + slotW + q_tail + i.val by omega] using this
            · have := congrFun hb ⟨i.val - w, by omega⟩
              have hltq' : ¬ (off_slot + slotW + q_tail + (i.val - w) < q) := by omega
              simp only [QuantumState.splitPrefix_apply, splitBlock_apply, hltq', ↓reduceIte]
                at this
              simpa [show off_slot + slotW + q_tail + (i.val - w) + w =
                off_slot + (slotW + q_tail) + i.val by omega] using this
    have h0w (x : Fin w → Bool) : (QuantumState.splitPrefix le_rfl x).2 = fun _ => false :=
      funext fun i => Fin.elim0 (Fin.cast (Nat.sub_self w) i)
    rw [hσ p.1, hσ r.1, htail p.1, htail r.1, h0w, h0w]
    simp only [↓reduceIte, mul_one]
    have hp := mul3_ite_one_zero_iff_mul2 (hzero_iff p.1)
    have hr := mul3_ite_one_zero_iff_mul2 (hzero_iff r.1)
    have hmul := congrArg
      (fun z =>
        σ.density (QuantumState.splitPrefix le_rfl (splitBlock hM p.1).1).1
          (QuantumState.splitPrefix le_rfl (splitBlock hM r.1).1).1 *
        ρ_tail.density
          (QuantumState.splitAdd (off_slot + slotW) q_tail
            (QuantumState.splitPrefix (by omega : off_slot + slotW + q_tail ≤ M - w)
              (splitBlock hM p.1).2).1).2
          (QuantumState.splitAdd (off_slot + slotW) q_tail
            (QuantumState.splitPrefix (by omega : off_slot + slotW + q_tail ≤ M - w)
              (splitBlock hM r.1).2).1).2 * z)
      (congrArg₂ (· * ·) hp hr)
    convert hmul using 1 <;> ring
  · exact Subsingleton.elim _ _

/-- Swap slot `off_slot` into scratch `[q, q + w)`, evaluate a `QuantumInputQPT` `E` on `(x, σ)`
at offset `q`, reset `[q, M)`, and continue with `cont`. -/
theorem runWith_swap_eval_reset_bind {β : Type} {off_slot w slotW q_tail q M : ℕ}
    (E : QuantumInputQPT) (x : List Bool) (hw : w ≤ slotW)
    (hq : off_slot + (slotW + q_tail) ≤ q) (hE : q + E.width x.length w ≤ M)
    (cont : List Bool → WordOracleComp DeviceOp β)
    (σ : QuantumState w) (ρ_tail : QuantumState q_tail) :
    (ProbOracleComp.runWith (qHandler M)
      (do
        swapBlock off_slot q w
        let ans ← shiftProgram q (E.width x.length w) (E.program (x, w))
        resetRange q (M - q)
        cont ans)
      (((QuantumState.zero off_slot).tensor ((σ.embedPrefix hw).tensor ρ_tail)).toDevice
        (by omega : off_slot + (slotW + q_tail) ≤ M))).map Prod.fst =
    (E.eval x σ).bind fun ans =>
      (ProbOracleComp.runWith (qHandler M) (cont ans)
        (((QuantumState.zero (off_slot + slotW)).tensor ρ_tail).toDevice
          (by omega : off_slot + slotW + q_tail ≤ M))).map Prod.fst := by
  have hwE : w ≤ E.width x.length w := E.inWidth_le x.length w
  rw [ProbOracleComp.runWith_bind,
    runWith_swapBlock off_slot q w (by omega) (by omega) (Or.inl (by omega)), PMF.pure_bind]
  rw [permDevice_swapBlock_extract_slot hw hq (by omega) σ ρ_tail]
  have hprod :
      productDevice (off := q) (by omega : q + w ≤ M) (σ.toDevice le_rfl)
        (((QuantumState.zero (off_slot + slotW)).tensor ρ_tail).embedPrefix
          (by omega : off_slot + slotW + q_tail ≤ M - w)) =
      productDevice (off := q) hE (σ.toDevice hwE)
        (((QuantumState.zero (off_slot + slotW)).tensor ρ_tail).embedPrefix
          (by omega : off_slot + slotW + q_tail ≤ M - E.width x.length w)) := by
    apply DeviceState.ext
    · ext p r
      rw [productDevice_density, productDevice_density, QuantumState.toDevice_density,
        QuantumState.toDevice_density, QuantumState.embedPrefix_density,
        QuantumState.embedPrefix_density, QuantumState.embedPrefix_density,
        QuantumState.embedPrefix_density]
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply,
        star_ite_one_zero]
      have h1 (u : Fin M → Bool) :
          (QuantumState.splitPrefix le_rfl (splitBlock (by omega : q + w ≤ M) u).1).1 =
          (QuantumState.splitPrefix hwE (splitBlock hE u).1).1 := by
        funext i; exact congrArg u (Fin.ext (by simp))
      have h2 (u : Fin M → Bool) :
          (QuantumState.splitPrefix (by omega : off_slot + slotW + q_tail ≤ M - w)
            (splitBlock (by omega : q + w ≤ M) u).2).1 =
          (QuantumState.splitPrefix (by omega : off_slot + slotW + q_tail ≤ M - E.width x.length w)
            (splitBlock hE u).2).1 := by
        funext i
        have hlt : i.val < q := by omega
        exact congrArg u (Fin.ext (by simp [hlt]))
      have hz (u : Fin M → Bool) :
          ((QuantumState.splitPrefix hwE (splitBlock hE u).1).2 = (fun _ => false) ∧
            (QuantumState.splitPrefix
              (by omega : off_slot + slotW + q_tail ≤ M - E.width x.length w)
              (splitBlock hE u).2).2 = (fun _ => false)) ↔
          (QuantumState.splitPrefix (by omega : off_slot + slotW + q_tail ≤ M - w)
              (splitBlock (by omega : q + w ≤ M) u).2).2 = (fun _ => false) := by
        constructor
        · rintro ⟨h1', h2'⟩; funext i
          simp only [QuantumState.splitPrefix_apply, splitBlock_apply]
          by_cases hlt : off_slot + slotW + q_tail + i.val < q
          · simp only [hlt, ↓reduceIte]
            have := congrFun h2' ⟨i.val, by omega⟩
            simpa [QuantumState.splitPrefix_apply, splitBlock_apply, hlt] using this
          · simp only [hlt, ↓reduceIte]
            by_cases hltE : off_slot + slotW + q_tail + i.val + w < q + E.width x.length w
            · have := congrFun h1' ⟨off_slot + slotW + q_tail + i.val - q, by omega⟩
              simpa [QuantumState.splitPrefix_apply, splitBlock_apply,
                show q + (w + (off_slot + slotW + q_tail + i.val - q)) =
                  off_slot + slotW + q_tail + i.val + w by omega] using this
            · have := congrFun h2' ⟨i.val - (E.width x.length w - w), by omega⟩
              have hn : ¬ (off_slot + slotW + q_tail +
                  (i.val - (E.width x.length w - w)) < q) := by omega
              simp only [QuantumState.splitPrefix_apply, splitBlock_apply, hn, ↓reduceIte]
                at this
              simpa [show off_slot + slotW + q_tail + (i.val - (E.width x.length w - w)) +
                E.width x.length w = off_slot + slotW + q_tail + i.val + w by omega] using this
        · intro hu; refine ⟨funext fun i => ?_, funext fun i => ?_⟩
          · have := congrFun hu ⟨q - (off_slot + slotW + q_tail) + i.val, by omega⟩
            have hn : ¬ (off_slot + slotW + q_tail +
                (q - (off_slot + slotW + q_tail) + i.val) < q) := by omega
            simp only [QuantumState.splitPrefix_apply, splitBlock_apply, hn, ↓reduceIte]
              at this ⊢
            simpa [show off_slot + slotW + q_tail + (q - (off_slot + slotW + q_tail) + i.val) + w =
              q + (w + i.val) by omega] using this
          · simp only [QuantumState.splitPrefix_apply, splitBlock_apply]
            by_cases hlt : off_slot + slotW + q_tail + i.val < q
            · simp only [hlt, ↓reduceIte]
              have := congrFun hu ⟨i.val, by omega⟩
              simpa [QuantumState.splitPrefix_apply, splitBlock_apply, hlt] using this
            · simp only [hlt, ↓reduceIte]
              have := congrFun hu ⟨i.val + (E.width x.length w - w), by omega⟩
              have hn : ¬ (off_slot + slotW + q_tail + (i.val + (E.width x.length w - w)) < q) := by
                omega
              simp only [QuantumState.splitPrefix_apply, splitBlock_apply, hn, ↓reduceIte]
                at this
              simpa [show off_slot + slotW + q_tail + (i.val + (E.width x.length w - w)) + w =
                off_slot + slotW + q_tail + i.val + E.width x.length w by omega] using this
      have h0w (u : Fin w → Bool) : (QuantumState.splitPrefix le_rfl u).2 = fun _ => false :=
        funext fun i => Fin.elim0 (Fin.cast (Nat.sub_self w) i)
      rw [h1 p.1, h1 r.1, h2 p.1, h2 r.1, h0w, h0w]
      simp only [↓reduceIte, mul_one]
      have hp := mul_ite_one_zero (hz p.1); have hr := mul_ite_one_zero (hz r.1)
      rw [← hp, ← hr]; ring
    · exact Subsingleton.elim _ _
  rw [hprod, ProbOracleComp.runWith_bind, runWith_shiftProgram_product (off := q) hE,
    PMF.map_bind, PMF.bind_map, QuantumInputQPT.eval_eq, PMF.bind_map]
  congr 1; funext ⟨ans, s_dev⟩
  dsimp only [Function.comp_apply]
  rw [runWith_resetRange_suffix_bind (by omega : q ≤ M) (cont ans),
    traceSuffix_productDevice_right (by omega : off_slot + slotW + q_tail ≤ q) hE s_dev _,
    toDevice_embedPrefix]

/-- Embed `(ρ_sup.tensor ρ_A).toDevice` as `productDevice` at offset `q_in`. -/
private theorem toDevice_tensor_eq_productDevice {q_in q_A w M : ℕ} (hqw : q_A ≤ w)
    (hM : q_in + w ≤ M) (ρ_sup : QuantumState q_in) (ρ_A : QuantumState q_A) :
    (ρ_sup.tensor ρ_A).toDevice (by omega : q_in + q_A ≤ M) =
      productDevice (off := q_in) hM (ρ_A.toDevice hqw)
        (ρ_sup.embedPrefix (by omega : q_in ≤ M - w)) := by
  apply DeviceState.ext
  · ext p r
    rw [QuantumState.toDevice_density, productDevice_density, QuantumState.toDevice_density,
      QuantumState.embedPrefix_density, QuantumState.embedPrefix_density,
      QuantumState.embedPrefix_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, QuantumState.tensor_density, QuantumState.zero_density,
      pureState_apply, ket_apply, star_ite_one_zero]
    have hsup (u : Fin M → Bool) :
        (QuantumState.splitAdd q_in q_A
          (QuantumState.splitPrefix (by omega : q_in + q_A ≤ M) u).1).1 =
        (QuantumState.splitPrefix (by omega : q_in ≤ M - w) (splitBlock hM u).2).1 := by
      funext i
      exact congrArg u (Fin.ext (by simp [i.isLt]))
    have hA (u : Fin M → Bool) :
        (QuantumState.splitAdd q_in q_A
          (QuantumState.splitPrefix (by omega : q_in + q_A ≤ M) u).1).2 =
        (QuantumState.splitPrefix hqw (splitBlock hM u).1).1 := by
      funext i
      exact congrArg u (Fin.ext (by simp))
    have hz (u : Fin M → Bool) :
        ((QuantumState.splitPrefix hqw (splitBlock hM u).1).2 = (fun _ => false) ∧
          (QuantumState.splitPrefix (by omega : q_in ≤ M - w) (splitBlock hM u).2).2 =
            (fun _ => false)) ↔
        (QuantumState.splitPrefix (by omega : q_in + q_A ≤ M) u).2 = (fun _ => false) := by
      constructor
      · rintro ⟨h1', h2'⟩; funext i
        by_cases hlt : i.val < w - q_A
        · have := congrFun h1' ⟨i.val, hlt⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply,
            show q_in + (q_A + i.val) = q_in + q_A + i.val by omega] using this
        · have := congrFun h2' ⟨i.val - (w - q_A), by omega⟩
          have hn : ¬ (q_in + (i.val - (w - q_A)) < q_in) := by omega
          simp only [QuantumState.splitPrefix_apply, splitBlock_apply, hn, ↓reduceIte] at this
          simpa [QuantumState.splitPrefix_apply,
            show q_in + (i.val - (w - q_A)) + w = q_in + q_A + i.val by omega] using this
      · intro hu; refine ⟨funext fun i => ?_, funext fun i => ?_⟩
        · have := congrFun hu ⟨i.val, by omega⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply,
            show q_in + (q_A + i.val) = q_in + q_A + i.val by omega] using this
        · have := congrFun hu ⟨w - q_A + i.val, by omega⟩
          have hn : ¬ (q_in + i.val < q_in) := by omega
          simp only [QuantumState.splitPrefix_apply, splitBlock_apply, hn, ↓reduceIte]
          simpa [QuantumState.splitPrefix_apply,
            show q_in + q_A + (w - q_A + i.val) = q_in + i.val + w by omega] using this
    rw [hsup p.1, hsup r.1, hA p.1, hA r.1]
    have hp := mul_ite_one_zero (hz p.1); have hr := mul_ite_one_zero (hz r.1)
    rw [← hp, ← hr]; ring
  · exact Subsingleton.elim _ _

/-- Run a `QuantumChannelQPT` `C` at offset `q_in` on `(ρ_sup.tensor ρ_A)`, preserving `ρ_sup` on
`[0, q_in)`, then reset `[q_in + C.outWidth |cls| q_A, M)` and continue with `cont`. -/
theorem runWith_channel_at_offset_reset_bind {β : Type} (C : QuantumChannelQPT)
    (cls : List Bool) {q_in q_A M : ℕ} (hM : q_in + C.width cls.length q_A ≤ M)
    (cont : List Bool → WordOracleComp DeviceOp β)
    (ρ_sup : QuantumState q_in) (ρ_A : QuantumState q_A) :
    (ProbOracleComp.runWith (qHandler M)
      (do
        let out ← shiftProgram q_in (C.width cls.length q_A) (C.program (cls, q_A))
        let q' := C.outWidth cls.length q_A
        resetRange (q_in + q') (M - (q_in + q'))
        cont out)
      ((ρ_sup.tensor ρ_A).toDevice
        (by have := C.inWidth_le cls.length q_A; omega : q_in + q_A ≤ M))).map Prod.fst =
    (C.eval cls ρ_A).bind fun ⟨out, ρ'⟩ =>
      (ProbOracleComp.runWith (qHandler M) (cont out)
        ((ρ_sup.tensor ρ').toDevice
          (by have := C.outWidth_le cls.length q_A; omega :
            q_in + C.outWidth cls.length q_A ≤ M))).map Prod.fst := by
  have htrace (s_dev : DeviceState (C.width cls.length q_A) Unit Unit) :
      (deviceToQuantumState (productDevice (off := q_in) hM s_dev
        (ρ_sup.embedPrefix (by omega : q_in ≤ M - C.width cls.length q_A)))).traceSuffix
        (by have := C.outWidth_le cls.length q_A; omega : q_in + C.outWidth cls.length q_A ≤ M) =
      ρ_sup.tensor ((deviceToQuantumState s_dev).traceSuffix (C.outWidth_le cls.length q_A)) := by
    set q' := C.outWidth cls.length q_A
    ext u v
    have hq'w : q' ≤ C.width cls.length q_A := C.outWidth_le cls.length q_A
    rw [QuantumState.traceSuffix_density, partialTraceRight_apply, QuantumState.tensor_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      deviceToQuantumState_density, productDevice_density, QuantumState.embedPrefix_density,
      QuantumState.traceSuffix_density, partialTraceRight_apply, Matrix.kroneckerMap_apply,
      QuantumState.zero_density, pureState_apply, ket_apply]
    let eZ : (Fin (M - (q_in + q')) → Bool) ≃
        (Fin (C.width cls.length q_A - q') → Bool) ×
          (Fin (M - (q_in + C.width cls.length q_A)) → Bool) :=
      { toFun := fun z =>
          (fun a => z ⟨a.val, by omega⟩,
           fun b => z ⟨C.width cls.length q_A - q' + b.val, by omega⟩)
        invFun := fun ab i =>
          if hi : i.val < C.width cls.length q_A - q' then ab.1 ⟨i.val, hi⟩
          else ab.2 ⟨i.val - (C.width cls.length q_A - q'), by omega⟩
        left_inv := fun z => by
          funext i
          by_cases hi : i.val < C.width cls.length q_A - q'
          · simp [hi]
          · simp only [hi, ↓reduceDIte]; exact congrArg z (Fin.ext (by dsimp; omega))
        right_inv := fun ⟨a, b⟩ => by
          refine Prod.ext (funext fun i => by simp [i.isLt]) (funext fun i => ?_)
          have hn : ¬ (C.width cls.length q_A - q' + i.val < C.width cls.length q_A - q') := by
            omega
          simp only [hn, ↓reduceDIte]; exact congrArg b (Fin.ext (by dsimp; omega)) }
    rw [← Equiv.sum_comp eZ.symm, Fintype.sum_prod_type]
    have hs1 (x : Fin (q_in + q') → Bool) (a : Fin (C.width cls.length q_A - q') → Bool)
        (b : Fin (M - (q_in + C.width cls.length q_A)) → Bool) :
        (splitBlock hM ((QuantumState.splitPrefix (by omega : q_in + q' ≤ M)).symm
          (x, eZ.symm (a, b)))).1 =
        (QuantumState.splitPrefix hq'w).symm ((QuantumState.splitAdd q_in q' x).2, a) := by
      funext i
      simp only [splitBlock_apply, QuantumState.splitPrefix_symm_apply, QuantumState.splitAdd_apply,
        Equiv.coe_fn_symm_mk, eZ]
      by_cases hi : i.val < q'
      · have hlt : q_in + i.val < q_in + q' := by omega
        simp only [hi, hlt, ↓reduceDIte]
        exact congrArg x (Fin.ext (by simp))
      · have hn : ¬ (q_in + i.val < q_in + q') := by omega
        have hlt : q_in + i.val - (q_in + q') < C.width cls.length q_A - q' := by omega
        simp only [hi, hn, hlt, ↓reduceDIte]
        exact congrArg a (Fin.ext (by dsimp; omega))
    have hs2_1 (x : Fin (q_in + q') → Bool) (a : Fin (C.width cls.length q_A - q') → Bool)
        (b : Fin (M - (q_in + C.width cls.length q_A)) → Bool) :
        (QuantumState.splitPrefix (by omega : q_in ≤ M - C.width cls.length q_A)
          (splitBlock hM ((QuantumState.splitPrefix (by omega : q_in + q' ≤ M)).symm
            (x, eZ.symm (a, b)))).2).1 = (QuantumState.splitAdd q_in q' x).1 := by
      funext i
      have hlt1 : i.val < q_in := i.isLt
      have hlt2 : i.val < q_in + q' := by omega
      simp only [splitBlock_apply, QuantumState.splitPrefix_apply,
        QuantumState.splitPrefix_symm_apply, QuantumState.splitAdd_apply,
        Fin.val_castLE, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]
      exact congrArg x (Fin.ext rfl)
    have hs2_2 (x : Fin (q_in + q') → Bool) (a : Fin (C.width cls.length q_A - q') → Bool)
        (b : Fin (M - (q_in + C.width cls.length q_A)) → Bool) :
        (QuantumState.splitPrefix (by omega : q_in ≤ M - C.width cls.length q_A)
          (splitBlock hM ((QuantumState.splitPrefix (by omega : q_in + q' ≤ M)).symm
            (x, eZ.symm (a, b)))).2).2 = (fun _ => false) ↔ b = (fun _ => false) := by
      have hpt (i : ℕ) (hi1 : i < M - C.width cls.length q_A - q_in)
          (hi2 : i < M - (q_in + C.width cls.length q_A)) :
          (QuantumState.splitPrefix (by omega : q_in ≤ M - C.width cls.length q_A)
            (splitBlock hM ((QuantumState.splitPrefix (by omega : q_in + q' ≤ M)).symm
              (x, eZ.symm (a, b)))).2).2 ⟨i, hi1⟩ = b ⟨i, hi2⟩ := by
        have hn1 : ¬ (q_in + i < q_in) := by omega
        have hn2 : ¬ (q_in + i + C.width cls.length q_A < q_in + q') := by omega
        have hn3 : ¬ (q_in + i + C.width cls.length q_A - (q_in + q') <
            C.width cls.length q_A - q') := by omega
        simp only [splitBlock_apply, QuantumState.splitPrefix_apply,
          QuantumState.splitPrefix_symm_apply, Equiv.coe_fn_symm_mk, eZ,
          hn1, hn2, hn3, ↓reduceIte, ↓reduceDIte]
        exact congrArg b (Fin.ext (by dsimp; omega))
      constructor
      · intro hx; funext i
        have := congrFun hx ⟨i.val, by omega⟩
        rwa [hpt i.val (by omega) i.isLt] at this
      · intro hb; funext i
        rw [hpt i.val i.isLt (by omega)]
        exact congrFun hb ⟨i.val, by omega⟩
    have hsum_eq :
        (∑ a : Fin (C.width cls.length q_A - q') → Bool,
          ∑ b : Fin (M - (q_in + C.width cls.length q_A)) → Bool,
            s_dev.density
              ((splitBlock hM ((QuantumState.splitPrefix (by omega : q_in + q' ≤ M)).symm
                (u, eZ.symm (a, b)))).1, ())
              ((splitBlock hM ((QuantumState.splitPrefix (by omega : q_in + q' ≤ M)).symm
                (v, eZ.symm (a, b)))).1, ()) *
            (ρ_sup.density
              (QuantumState.splitPrefix (by omega : q_in ≤ M - C.width cls.length q_A)
                (splitBlock hM ((QuantumState.splitPrefix (by omega : q_in + q' ≤ M)).symm
                  (u, eZ.symm (a, b)))).2).1
              (QuantumState.splitPrefix (by omega : q_in ≤ M - C.width cls.length q_A)
                (splitBlock hM ((QuantumState.splitPrefix (by omega : q_in + q' ≤ M)).symm
                  (v, eZ.symm (a, b)))).2).1 *
             ((if (QuantumState.splitPrefix (by omega : q_in ≤ M - C.width cls.length q_A)
                  (splitBlock hM ((QuantumState.splitPrefix (by omega : q_in + q' ≤ M)).symm
                    (u, eZ.symm (a, b)))).2).2 = (fun _ => false) then (1 : ℂ) else 0) *
              star (if (QuantumState.splitPrefix (by omega : q_in ≤ M - C.width cls.length q_A)
                  (splitBlock hM ((QuantumState.splitPrefix (by omega : q_in + q' ≤ M)).symm
                    (v, eZ.symm (a, b)))).2).2 = (fun _ => false) then (1 : ℂ) else 0)))) =
        ∑ a : Fin (C.width cls.length q_A - q') → Bool,
          ∑ b : Fin (M - (q_in + C.width cls.length q_A)) → Bool,
            s_dev.density
              ((QuantumState.splitPrefix hq'w).symm ((QuantumState.splitAdd q_in q' u).2, a), ())
              ((QuantumState.splitPrefix hq'w).symm ((QuantumState.splitAdd q_in q' v).2, a), ()) *
            (ρ_sup.density (QuantumState.splitAdd q_in q' u).1 (QuantumState.splitAdd q_in q' v).1 *
             ((if b = (fun _ => false) then (1 : ℂ) else 0) *
              star (if b = (fun _ => false) then (1 : ℂ) else 0))) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hs1 u a b, hs1 v a b, hs2_1 u a b, hs2_1 v a b,
        ite_one_zero_congr (hs2_2 u a b), ite_one_zero_congr (hs2_2 v a b)]
    rw [hsum_eq, Finset.sum_comm, Finset.sum_eq_single (fun _ => false)]
    · simp only [↓reduceIte, star_one, mul_one]
      rw [← Finset.sum_mul, mul_comm]
    · intro b _ hb; exact Finset.sum_eq_zero fun a _ => by simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [toDevice_tensor_eq_productDevice (C.inWidth_le cls.length q_A) hM ρ_sup ρ_A,
    ProbOracleComp.runWith_bind, runWith_shiftProgram_product (off := q_in) hM,
    PMF.map_bind, PMF.bind_map, QuantumChannelQPT.eval_eq, PMF.bind_map]
  congr 1; funext ⟨out, s_dev⟩
  dsimp only [Function.comp_apply]
  rw [runWith_resetRange_suffix_bind
      (by have := C.outWidth_le cls.length q_A; omega : q_in + C.outWidth cls.length q_A ≤ M)
      (cont out),
    htrace s_dev]

/-- Run a `QuantumInputQPT` `Q` at offset `q_in` on `(ρ_sup.tensor ρ_A)`, obtaining `Q.eval cls ρ_A`
regardless of `ρ_sup`. -/
theorem runWith_quantumInput_at_offset (Q : QuantumInputQPT) (cls : List Bool) {q_in q_A M : ℕ}
    (hM : q_in + Q.width cls.length q_A ≤ M)
    (ρ_sup : QuantumState q_in) (ρ_A : QuantumState q_A) :
    (ProbOracleComp.runWith (qHandler M)
      (shiftProgram q_in (Q.width cls.length q_A) (Q.program (cls, q_A)))
      ((ρ_sup.tensor ρ_A).toDevice
        (by have := Q.inWidth_le cls.length q_A; omega : q_in + q_A ≤ M))).map Prod.fst =
    Q.eval cls ρ_A := by
  rw [toDevice_tensor_eq_productDevice (Q.inWidth_le cls.length q_A) hM ρ_sup ρ_A,
    runWith_shiftProgram_product (off := q_in) hM, PMF.map_comp, QuantumInputQPT.eval_eq]
  rfl

/-- Supply register with `used` consumed copies (`|0^{used * w}⟩`) followed by `remLen` remaining
copies `g : Fin remLen → QuantumState w`. -/
noncomputable def padSupply {w : ℕ} (used : ℕ) {remLen : ℕ}
    (g : Fin remLen → QuantumState w) : QuantumState ((used + remLen) * w) :=
  ((QuantumState.zero (used * w)).tensor (QuantumState.tensorTuple g)).cast (by rw [Nat.add_mul])

/-- `padSupply 0 f = tensorTuple f` up to `QuantumState.cast`. -/
theorem padSupply_zero {w ℓ : ℕ} (f : Fin ℓ → QuantumState w) :
    padSupply 0 f = (QuantumState.tensorTuple f).cast (by simp) := by
  ext u v
  rw [padSupply, QuantumState.cast_density, QuantumState.cast_density, QuantumState.tensor_density,
    QuantumState.zero_density]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, pureState_apply, ket_apply]
  have h0 (z : Fin (0 * w) → Bool) : z = fun _ => false :=
    funext fun i => Fin.elim0 (Fin.cast (Nat.zero_mul w) i)
  rw [h0 (QuantumState.splitAdd (0 * w) (ℓ * w) (u ∘ Fin.cast _)).1,
    h0 (QuantumState.splitAdd (0 * w) (ℓ * w) (v ∘ Fin.cast _)).1]
  simp only [↓reduceIte, star_one, one_mul]
  congr 1 <;> (funext i; dsimp [QuantumState.splitAdd_apply]; congr 1; apply Fin.ext; simp)

/-- Swapping copy `used` (`hd` at `[used * w, (used + 1) * w)`) from
`padSupply used (Fin.cons hd tl)` into empty adversary slot `[q_in + pos, q_in + pos + w)` (after
`ρ_A : QuantumState pos`) advances the supply to `padSupply (used + 1) tl` and tensors `hd` onto
`ρ_A`. -/
theorem permDevice_swapBlock_supply_to_adv {w used remLen pos M : ℕ}
    (hM : (used + (remLen + 1)) * w + pos + w ≤ M)
    (hd : QuantumState w) (tl : Fin remLen → QuantumState w) (ρ_A : QuantumState pos) :
    permDevice (blockSwapEquiv (used * w) ((used + (remLen + 1)) * w + pos) w
        (by nlinarith) hM (Or.inl (by nlinarith)))
      (((padSupply used (Fin.cons hd tl)).tensor ρ_A).toDevice
        (by omega : (used + (remLen + 1)) * w + pos ≤ M)) =
    (((padSupply (used + 1) tl).cast (by ring_nf)).tensor (ρ_A.tensor hd)).toDevice
      (by omega : (used + (remLen + 1)) * w + (pos + w) ≤ M) := by
  set q_in : ℕ := (used + (remLen + 1)) * w with hqin_def
  have hqin_ge : used * w + w ≤ q_in := by rw [hqin_def]; nlinarith
  let e : Fin M ≃ Fin M := blockSwapEquiv (m := M) (used * w) (q_in + pos) w
    (by omega) hM (Or.inl (by omega))
  apply DeviceState.ext
  · ext p r
    rw [permDevice_density]
    change (((padSupply used (Fin.cons hd tl)).tensor ρ_A).toDevice
      (by omega : q_in + pos ≤ M)).density (p.1 ∘ e, p.2) (r.1 ∘ e, r.2) = _
    rw [QuantumState.toDevice_density, QuantumState.toDevice_density,
      QuantumState.embedPrefix_density, QuantumState.embedPrefix_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, QuantumState.tensor_density, padSupply,
      QuantumState.cast_density, tensorTuple_density, QuantumState.zero_density,
      pureState_apply, ket_apply, star_ite_one_zero]
    have hprod_split (x y : Fin M → Bool) :
        (∏ i : Fin (remLen + 1),
          ((Fin.cons (α := fun _ => QuantumState w) hd tl) i).density
            (fun j : Fin w => ((QuantumState.splitAdd (used * w) ((remLen + 1) * w)
              ((QuantumState.splitAdd q_in pos
                (QuantumState.splitPrefix (by omega : q_in + pos ≤ M) (x ∘ e)).1).1 ∘
                Fin.cast (Nat.add_mul used (remLen + 1) w).symm)).2)
              ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)
            (fun j : Fin w => ((QuantumState.splitAdd (used * w) ((remLen + 1) * w)
              ((QuantumState.splitAdd q_in pos
                (QuantumState.splitPrefix (by omega : q_in + pos ≤ M) (y ∘ e)).1).1 ∘
                Fin.cast (Nat.add_mul used (remLen + 1) w).symm)).2)
              ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)) =
        hd.density
          (QuantumState.splitAdd pos w (QuantumState.splitAdd q_in (pos + w)
            (QuantumState.splitPrefix (by omega : q_in + (pos + w) ≤ M) x).1).2).2
          (QuantumState.splitAdd pos w (QuantumState.splitAdd q_in (pos + w)
            (QuantumState.splitPrefix (by omega : q_in + (pos + w) ≤ M) y).1).2).2 *
        ∏ i : Fin remLen,
          (tl i).density
            (fun j : Fin w => ((QuantumState.splitAdd ((used + 1) * w) (remLen * w)
              ((QuantumState.splitAdd q_in (pos + w)
                (QuantumState.splitPrefix (by omega : q_in + (pos + w) ≤ M) x).1).1 ∘
                Fin.cast (by rw [hqin_def]; ring_nf) ∘
                Fin.cast (Nat.add_mul (used + 1) remLen w).symm)).2)
              ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)
            (fun j : Fin w => ((QuantumState.splitAdd ((used + 1) * w) (remLen * w)
              ((QuantumState.splitAdd q_in (pos + w)
                (QuantumState.splitPrefix (by omega : q_in + (pos + w) ≤ M) y).1).1 ∘
                Fin.cast (by rw [hqin_def]; ring_nf) ∘
                Fin.cast (Nat.add_mul (used + 1) remLen w).symm)).2)
              ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ => ?_)
      · congr 1
        · funext j
          simp only [Function.comp_apply, QuantumState.splitAdd_apply,
            QuantumState.splitPrefix_apply, e, blockSwapEquiv_apply, Fin.val_cast, Fin.val_castLE,
            Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Nat.zero_mul, Nat.zero_add]
          have h1 : used * w ≤ used * w + j.val ∧ used * w + j.val < used * w + w := by omega
          simp only [h1]
          exact congrArg x (Fin.ext (by dsimp; omega))
        · funext j
          simp only [Function.comp_apply, QuantumState.splitAdd_apply,
            QuantumState.splitPrefix_apply, e, blockSwapEquiv_apply, Fin.val_cast, Fin.val_castLE,
            Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Nat.zero_mul, Nat.zero_add]
          have h1 : used * w ≤ used * w + j.val ∧ used * w + j.val < used * w + w := by omega
          simp only [h1]
          exact congrArg y (Fin.ext (by dsimp; omega))
      · congr 1
        · funext j
          simp only [Function.comp_apply, QuantumState.splitAdd_apply,
            QuantumState.splitPrefix_apply, e, blockSwapEquiv_apply, Fin.val_cast, Fin.val_castLE,
            Fin.val_castAdd, Fin.val_natAdd, Fin.val_succ]
          have h1 : ¬ (used * w ≤ used * w + ((i.val + 1) * w + j.val) ∧
              used * w + ((i.val + 1) * w + j.val) < used * w + w) := fun ⟨_, hlt⟩ => by nlinarith
          have h2 : ¬ (q_in + pos ≤ used * w + ((i.val + 1) * w + j.val) ∧
              used * w + ((i.val + 1) * w + j.val) < q_in + pos + w) := fun ⟨hge, _⟩ => by
            have := i.isLt; have := j.isLt; rw [hqin_def] at hge; nlinarith
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg x (Fin.ext (by dsimp; ring))
        · funext j
          simp only [Function.comp_apply, QuantumState.splitAdd_apply,
            QuantumState.splitPrefix_apply, e, blockSwapEquiv_apply, Fin.val_cast, Fin.val_castLE,
            Fin.val_castAdd, Fin.val_natAdd, Fin.val_succ]
          have h1 : ¬ (used * w ≤ used * w + ((i.val + 1) * w + j.val) ∧
              used * w + ((i.val + 1) * w + j.val) < used * w + w) := fun ⟨_, hlt⟩ => by nlinarith
          have h2 : ¬ (q_in + pos ≤ used * w + ((i.val + 1) * w + j.val) ∧
              used * w + ((i.val + 1) * w + j.val) < q_in + pos + w) := fun ⟨hge, _⟩ => by
            have := i.isLt; have := j.isLt; rw [hqin_def] at hge; nlinarith
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg y (Fin.ext (by dsimp; ring))
    have hρA (x : Fin M → Bool) :
        (QuantumState.splitAdd q_in pos
          (QuantumState.splitPrefix (by omega : q_in + pos ≤ M) (x ∘ e)).1).2 =
        (QuantumState.splitAdd pos w (QuantumState.splitAdd q_in (pos + w)
          (QuantumState.splitPrefix (by omega : q_in + (pos + w) ≤ M) x).1).2).1 := by
      funext i
      simp only [Function.comp_apply, QuantumState.splitAdd_apply, QuantumState.splitPrefix_apply,
        e, blockSwapEquiv_apply, Fin.val_castLE, Fin.val_natAdd, Fin.val_castAdd]
      have h1 : ¬ (used * w ≤ q_in + i.val ∧ q_in + i.val < used * w + w) := by omega
      have h2 : ¬ (q_in + pos ≤ q_in + i.val ∧ q_in + i.val < q_in + pos + w) := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg x (Fin.ext (by simp))
    have hz (x : Fin M → Bool) :
        ((QuantumState.splitAdd (used * w) ((remLen + 1) * w)
            ((QuantumState.splitAdd q_in pos
              (QuantumState.splitPrefix (by omega : q_in + pos ≤ M) (x ∘ e)).1).1 ∘
              Fin.cast (Nat.add_mul used (remLen + 1) w).symm)).1 = (fun _ => false) ∧
          (QuantumState.splitPrefix (by omega : q_in + pos ≤ M) (x ∘ e)).2 = (fun _ => false)) ↔
        ((QuantumState.splitAdd ((used + 1) * w) (remLen * w)
            ((QuantumState.splitAdd q_in (pos + w)
              (QuantumState.splitPrefix (by omega : q_in + (pos + w) ≤ M) x).1).1 ∘
              Fin.cast (by rw [hqin_def]; ring_nf) ∘
              Fin.cast (Nat.add_mul (used + 1) remLen w).symm)).1 = (fun _ => false) ∧
          (QuantumState.splitPrefix (by omega : q_in + (pos + w) ≤ M) x).2 = (fun _ => false)) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨funext fun i => ?_, funext fun i => ?_⟩
        · simp only [Function.comp_apply, QuantumState.splitAdd_apply,
          QuantumState.splitPrefix_apply]
          by_cases hi : i.val < used * w
          · have := congrFun h1 ⟨i.val, hi⟩
            have hn1 : ¬ (used * w ≤ i.val ∧ i.val < used * w + w) := by omega
            have hn2 : ¬ (q_in + pos ≤ i.val ∧ i.val < q_in + pos + w) := by omega
            simp only [Function.comp_apply, QuantumState.splitAdd_apply,
              QuantumState.splitPrefix_apply, e, blockSwapEquiv_apply, Fin.val_cast, Fin.val_castLE,
              Fin.val_castAdd, hn1, hn2, ↓reduceDIte] at this
            convert this using 2
            exact Fin.ext (by simp)
          · have hi_lt : i.val < used * w + w := by have := i.isLt; nlinarith
            have := congrFun h2 ⟨i.val - used * w, by omega⟩
            have hn1 : ¬ (used * w ≤ q_in + pos + (i.val - used * w) ∧
                q_in + pos + (i.val - used * w) < used * w + w) := by omega
            have hq2 : q_in + pos ≤ q_in + pos + (i.val - used * w) ∧
                q_in + pos + (i.val - used * w) < q_in + pos + w := by omega
            simp only [Function.comp_apply, QuantumState.splitPrefix_apply, e,
              blockSwapEquiv_apply, hn1, hq2, ↓reduceDIte] at this
            convert this using 2
            exact Fin.ext (by simp; omega)
        · have := congrFun h2 ⟨w + i.val, by omega⟩
          have hn1 : ¬ (used * w ≤ q_in + pos + (w + i.val) ∧
              q_in + pos + (w + i.val) < used * w + w) := by omega
          have hn2 : ¬ (q_in + pos ≤ q_in + pos + (w + i.val) ∧
              q_in + pos + (w + i.val) < q_in + pos + w) := by omega
          simp only [Function.comp_apply, QuantumState.splitPrefix_apply, e,
            blockSwapEquiv_apply, hn1, hn2, ↓reduceDIte] at this
          simpa [QuantumState.splitPrefix_apply,
            show q_in + pos + (w + i.val) = q_in + (pos + w) + i.val by omega] using this
      · rintro ⟨h1, h2⟩
        refine ⟨funext fun i => ?_, funext fun i => ?_⟩
        · have hi_lt : i.val < used * w := i.isLt
          have := congrFun h1 ⟨i.val, by rw [Nat.succ_mul]; omega⟩
          have hn1 : ¬ (used * w ≤ i.val ∧ i.val < used * w + w) := by omega
          have hn2 : ¬ (q_in + pos ≤ i.val ∧ i.val < q_in + pos + w) := by omega
          simp only [Function.comp_apply, QuantumState.splitAdd_apply,
            QuantumState.splitPrefix_apply, e, blockSwapEquiv_apply, Fin.val_cast, Fin.val_castLE,
            Fin.val_castAdd, hn1, hn2, ↓reduceDIte] at this ⊢
          convert this using 2
          exact Fin.ext (by simp)
        · simp only [Function.comp_apply, QuantumState.splitPrefix_apply, e, blockSwapEquiv_apply]
          have hn1 : ¬ (used * w ≤ q_in + pos + i.val ∧ q_in + pos + i.val < used * w + w) := by
            omega
          simp only [hn1, ↓reduceDIte]
          by_cases hi : i.val < w
          · have hq2 : q_in + pos ≤ q_in + pos + i.val ∧ q_in + pos + i.val < q_in + pos + w := by
              omega
            simp only [hq2]
            have := congrFun h1 ⟨used * w + i.val, by rw [Nat.succ_mul]; omega⟩
            simp only [Function.comp_apply, QuantumState.splitAdd_apply,
              QuantumState.splitPrefix_apply] at this
            convert this using 2
            exact Fin.ext (by simp)
          · have hq2 : ¬ (q_in + pos ≤ q_in + pos + i.val ∧
                q_in + pos + i.val < q_in + pos + w) := by omega
            simp only [hq2, ↓reduceDIte]
            have := congrFun h2 ⟨i.val - w, by omega⟩
            simpa [QuantumState.splitPrefix_apply,
              show q_in + (pos + w) + (i.val - w) = q_in + pos + i.val by omega] using this
    rw [hprod_split p.1 r.1, hρA p.1, hρA r.1]
    exact mul_reassoc_3_2 (mul2_ite_one_zero_iff_mul2 (hz p.1))
      (mul2_ite_one_zero_iff_mul2 (hz r.1))
  · exact Subsingleton.elim _ _

end Papers.arxiv_2506_19542
