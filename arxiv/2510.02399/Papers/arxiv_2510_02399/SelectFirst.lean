module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruhan Habib, "Simple Quantum Algorithm for
   Approximate $k$-Mismatch Problem", arXiv:2510.02399 (v1), https://arxiv.org/abs/2510.02399.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02399.ReversibleGadgets
import Mathlib.Tactic.Linarith

/-!
# Reversible First-Match Slot Selector Circuit

This module constructs the clean-ancilla reversible first-match selector circuit
`selectFirstCircuit` over `ElementaryGateSet`, selecting the first flagged output among `S`
parallel quantum registers without intermediate measurement.

## Main definitions

- `Papers.arxiv_2510_02399.selectSlotStep`: single slot check-and-copy step.
- `Papers.arxiv_2510_02399.selectFirstCircuit`: full `S`-slot reversible first-match selector.

## Main results

- `Papers.arxiv_2510_02399.eval_selectFirstCircuit_ket`: exact basis-state action copying the
  first flagged slot to `(outReg, outFlag)` while preserving slot contents and restoring ancillas.
- `Papers.arxiv_2510_02399.length_selectFirstCircuit_le`, `isOver_selectFirstCircuit`:
  elementary gate count `≤ S * (m + 8 * S + 7)`.
-/

public section

namespace Papers.arxiv_2510_02399

open Cslib Cslib.Quantum Finset

/-! ### Reversible first-match selector for `S` parallel slots -/

/-- One slot step of the reversible first-match selector: given `s : Fin S`, sets `winBit` iff
`slotFlag s = true` and `∀ r < s, slotFlag r = false`, copies `slotOut s` into `outReg` and
`winBit` into `outFlag`, and uncomputes `winBit`. Uses at most `m + 4 * S + 10` elementary gates. -/
noncomputable def selectSlotStep {S m W : ℕ} (s : Fin S)
    (slotOut : Fin S → Fin m ↪ Fin W) (slotFlag : Fin S ↪ Fin W)
    (outReg : Fin m ↪ Fin W) (outFlag winBit : Fin W) (mcxAnc : Fin (S + 1) ↪ Fin W)
    (hSO_O : ∀ a i j, slotOut a i ≠ outReg j)
    (hSO_W : ∀ a i, slotOut a i ≠ winBit)
    (hF_W : ∀ a, slotFlag a ≠ winBit)
    (hF_A : ∀ a b, slotFlag a ≠ mcxAnc b)
    (hO_W : ∀ i, outReg i ≠ winBit)
    (hOF_W : outFlag ≠ winBit)
    (hW_A : ∀ b, winBit ≠ mcxAnc b) : Circuit W :=
  let prevEmb : Fin s.val ↪ Fin W :=
    ⟨fun r ↦ slotFlag ⟨r.val, lt_trans r.isLt s.isLt⟩, fun r₁ r₂ h ↦ by
      have := slotFlag.injective h; exact Fin.ext (by simpa using congrArg Fin.val this)⟩
  let ctrlEmb : Fin (s.val + 1) ↪ Fin W :=
    appendEmb prevEmb (wire1 (slotFlag s)) (fun r _ h ↦ by
      have := congrArg Fin.val (slotFlag.injective h)
      simp at this; omega)
  let ancEmb : Fin (s.val + 1) ↪ Fin W :=
    ⟨fun r ↦ mcxAnc ⟨r.val, by omega⟩, fun r₁ r₂ h ↦ by
      have := mcxAnc.injective h; exact Fin.ext (by simpa using congrArg Fin.val this)⟩
  have hct (k : Fin (s.val + 1)) : ctrlEmb k ≠ winBit :=
    Fin.addCases
      (fun r ↦ by rw [show ctrlEmb (Fin.castAdd 1 r) = prevEmb r from appendEmb_castAdd ..]
                  exact hF_W _)
      (fun _ ↦ by rw [show ctrlEmb (Fin.natAdd s.val _) = slotFlag s from by
                    rw [appendEmb_natAdd, wire1_apply]]
                  exact hF_W s) k
  have hat (k : Fin (s.val + 1)) : ancEmb k ≠ winBit := fun h ↦ hW_A _ h.symm
  have hca (k₁ k₂ : Fin (s.val + 1)) : ctrlEmb k₁ ≠ ancEmb k₂ :=
    Fin.addCases
      (fun r ↦ by rw [show ctrlEmb (Fin.castAdd 1 r) = prevEmb r from appendEmb_castAdd ..]
                  exact hF_A _ _)
      (fun _ ↦ by rw [show ctrlEmb (Fin.natAdd s.val _) = slotFlag s from by
                    rw [appendEmb_natAdd, wire1_apply]]
                  exact hF_A s _) k₁
  let computeWin : Circuit W :=
    notLayer prevEmb ++ mcxCircuit ctrlEmb winBit ancEmb hct hat hca ++ notLayer prevEmb
  let copyOut : Circuit W :=
    placeCnot hOF_W.symm ::
      (List.finRange m).map fun i ↦
        placeToffoli (hSO_W s i).symm (hO_W i).symm (hSO_O s i i)
  computeWin ++ copyOut ++ computeWin

/-- Length of `selectSlotStep s` is at most `m + 8 * S + 7`. -/
theorem length_selectSlotStep_le {S m W : ℕ} (s : Fin S)
    (slotOut : Fin S → Fin m ↪ Fin W) (slotFlag : Fin S ↪ Fin W)
    (outReg : Fin m ↪ Fin W) (outFlag winBit : Fin W) (mcxAnc : Fin (S + 1) ↪ Fin W)
    (hSO_O : ∀ a i j, slotOut a i ≠ outReg j)
    (hSO_W : ∀ a i, slotOut a i ≠ winBit)
    (hF_W : ∀ a, slotFlag a ≠ winBit)
    (hF_A : ∀ a b, slotFlag a ≠ mcxAnc b)
    (hO_W : ∀ i, outReg i ≠ winBit)
    (hOF_W : outFlag ≠ winBit)
    (hW_A : ∀ b, winBit ≠ mcxAnc b) :
    (selectSlotStep s slotOut slotFlag outReg outFlag winBit mcxAnc
      hSO_O hSO_W hF_W hF_A hO_W hOF_W hW_A).length ≤ m + 8 * S + 7 := by
  unfold selectSlotStep
  simp only [List.length_append, List.length_cons, List.length_map, List.length_finRange,
    length_notLayer, length_mcxCircuit]
  have hs : s.val < S := s.isLt
  omega

/-- Every gate in `selectSlotStep` belongs to `ElementaryGateSet`. -/
theorem isOver_selectSlotStep {S m W : ℕ} (s : Fin S)
    (slotOut : Fin S → Fin m ↪ Fin W) (slotFlag : Fin S ↪ Fin W)
    (outReg : Fin m ↪ Fin W) (outFlag winBit : Fin W) (mcxAnc : Fin (S + 1) ↪ Fin W)
    (hSO_O : ∀ a i j, slotOut a i ≠ outReg j)
    (hSO_W : ∀ a i, slotOut a i ≠ winBit)
    (hF_W : ∀ a, slotFlag a ≠ winBit)
    (hF_A : ∀ a b, slotFlag a ≠ mcxAnc b)
    (hO_W : ∀ i, outReg i ≠ winBit)
    (hOF_W : outFlag ≠ winBit)
    (hW_A : ∀ b, winBit ≠ mcxAnc b) :
    (selectSlotStep s slotOut slotFlag outReg outFlag winBit mcxAnc
      hSO_O hSO_W hF_W hF_A hO_W hOF_W hW_A).IsOver ElementaryGateSet := by
  unfold selectSlotStep
  rw [isOver_append, isOver_append, isOver_append, isOver_append]
  refine ⟨⟨⟨⟨isOver_notLayer _, isOver_mcxCircuit _ _ _ _ _ _⟩, isOver_notLayer _⟩, ?_⟩,
    ⟨⟨isOver_notLayer _, isOver_mcxCircuit _ _ _ _ _ _⟩, isOver_notLayer _⟩⟩
  intro g hg
  simp only [List.mem_cons, List.mem_map] at hg
  rcases hg with rfl | ⟨_, _, rfl⟩
  · exact IsElementaryGate.cnot
  · exact IsElementaryGate.toffoli

private theorem eval_toffoliCopy_ket {m W : ℕ} (winBit : Fin W) (src dst : Fin m ↪ Fin W)
    (hWS : ∀ i, winBit ≠ src i) (hWD : ∀ i, winBit ≠ dst i)
    (hSD : ∀ i j, src i ≠ dst j) (x : Fin W → Bool) :
    Circuit.eval ((List.finRange m).map fun i ↦ placeToffoli (hWS i) (hWD i) (hSD i i)) (ket x) =
      ket (glue dst (fun i ↦ x (dst i) ^^ (x winBit && x (src i))) x) := by
  induction m generalizing x with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, Circuit.eval_nil]
    have h0 : glue dst (fun i ↦ x (dst i) ^^ (x winBit && x (src i))) x = x := by
      ext j; exact glue_of_not dst _ x fun i ↦ Fin.elim0 i
    rw [h0]
  | succ k ih =>
    let src0 : Fin k ↪ Fin W := (Fin.castSuccEmb).trans src
    let dst0 : Fin k ↪ Fin W := (Fin.castSuccEmb).trans dst
    have hWS0 : ∀ i : Fin k, winBit ≠ src0 i := fun i ↦ hWS i.castSucc
    have hWD0 : ∀ i : Fin k, winBit ≠ dst0 i := fun i ↦ hWD i.castSucc
    have hSD0 : ∀ i j : Fin k, src0 i ≠ dst0 j := fun i j ↦ hSD i.castSucc j.castSucc
    have hsplit :
        ((List.finRange (k + 1)).map fun i ↦ placeToffoli (hWS i) (hWD i) (hSD i i)) =
        ((List.finRange k).map fun i ↦ placeToffoli (hWS0 i) (hWD0 i) (hSD0 i i)) ++
          [placeToffoli (hWS (Fin.last k)) (hWD (Fin.last k))
            (hSD (Fin.last k) (Fin.last k))] := by
      simp only [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
      rfl
    rw [hsplit, Circuit.eval_append, ih src0 dst0 hWS0 hWD0 hSD0 x, Circuit.eval_cons,
      Circuit.eval_nil, eval_placeToffoli_ket]
    congr 1; ext j
    have hdl_not (i : Fin k) : dst0 i ≠ dst (Fin.last k) := fun h ↦
      Fin.castSucc_ne_last i (dst.injective h)
    have hwl_not (i : Fin k) : dst0 i ≠ winBit := fun h ↦ hWD i.castSucc h.symm
    have hsl_not (i : Fin k) : dst0 i ≠ src (Fin.last k) := fun h ↦
      hSD (Fin.last k) i.castSucc h.symm
    by_cases hjl : j = dst (Fin.last k)
    · subst hjl
      rw [Function.update_self, glue_of_not dst0 _ x hdl_not, glue_of_not dst0 _ x hwl_not,
        glue_of_not dst0 _ x hsl_not, glue_apply_emb]
    · rw [Function.update_of_ne hjl]
      by_cases hj0 : ∃ i : Fin k, dst0 i = j
      · obtain ⟨i, rfl⟩ := hj0
        change glue dst0 (fun i ↦ x (dst0 i) ^^ (x winBit && x (src0 i))) x (dst0 i) =
          glue dst (fun i ↦ x (dst i) ^^ (x winBit && x (src i))) x (dst i.castSucc)
        rw [glue_apply_emb dst0, glue_apply_emb dst]; rfl
      · rw [glue_of_not dst0 _ x (forall_not_of_not_exists hj0)]
        symm; refine glue_of_not dst _ x fun i hi ↦ ?_
        revert hi
        exact Fin.lastCases (fun hi ↦ hjl hi.symm) (fun i' hi ↦ hj0 ⟨i', hi⟩) i

/-- Exact ket action of `selectSlotStep s`: when `x winBit = false` and `mcxAnc = 0`, if slot
`s` is the first slot with `slotFlag s = true`, XORs `true` into `outFlag` and `x ∘ slotOut s`
into `outReg`; otherwise leaves `ket x` unchanged. -/
theorem eval_selectSlotStep_ket {S m W : ℕ} (s : Fin S)
    (slotOut : Fin S → Fin m ↪ Fin W) (slotFlag : Fin S ↪ Fin W)
    (outReg : Fin m ↪ Fin W) (outFlag winBit : Fin W) (mcxAnc : Fin (S + 1) ↪ Fin W)
    (hSO_O : ∀ a i j, slotOut a i ≠ outReg j)
    (hSO_OF : ∀ a i, slotOut a i ≠ outFlag)
    (hSO_W : ∀ a i, slotOut a i ≠ winBit)
    (hF_O : ∀ a i, slotFlag a ≠ outReg i)
    (hF_OF : ∀ a, slotFlag a ≠ outFlag)
    (hF_W : ∀ a, slotFlag a ≠ winBit)
    (hF_A : ∀ a b, slotFlag a ≠ mcxAnc b)
    (hO_OF : ∀ i, outReg i ≠ outFlag)
    (hO_W : ∀ i, outReg i ≠ winBit)
    (hO_A : ∀ i b, outReg i ≠ mcxAnc b)
    (hOF_W : outFlag ≠ winBit)
    (hOF_A : ∀ b, outFlag ≠ mcxAnc b)
    (hW_A : ∀ b, winBit ≠ mcxAnc b)
    {x : Fin W → Bool} (hwin : x winBit = false) (hanc : ∀ b, x (mcxAnc b) = false) :
    let isFirst : Bool := decide ((∀ r : Fin S, r < s → x (slotFlag r) = false) ∧
      x (slotFlag s) = true)
    Circuit.eval (selectSlotStep s slotOut slotFlag outReg outFlag winBit mcxAnc
        hSO_O hSO_W hF_W hF_A hO_W hOF_W hW_A) (ket x) =
      ket (if isFirst then
        glue outReg (fun i ↦ x (outReg i) ^^ x (slotOut s i))
          (Function.update x outFlag (!x outFlag))
      else x) := by
  intro isFirst
  unfold selectSlotStep
  set prevEmb : Fin s.val ↪ Fin W :=
    ⟨fun r ↦ slotFlag ⟨r.val, lt_trans r.isLt s.isLt⟩, fun r₁ r₂ h ↦ by
      have := slotFlag.injective h; exact Fin.ext (by simpa using congrArg Fin.val this)⟩
  set ctrlEmb : Fin (s.val + 1) ↪ Fin W :=
    appendEmb prevEmb (wire1 (slotFlag s)) (fun r _ h ↦ by
      have := congrArg Fin.val (slotFlag.injective h)
      simp at this; omega)
  set ancEmb : Fin (s.val + 1) ↪ Fin W :=
    ⟨fun r ↦ mcxAnc ⟨r.val, by omega⟩, fun r₁ r₂ h ↦ by
      have := mcxAnc.injective h; exact Fin.ext (by simpa using congrArg Fin.val this)⟩
  have hct (k : Fin (s.val + 1)) : ctrlEmb k ≠ winBit :=
    Fin.addCases
      (fun r ↦ by rw [show ctrlEmb (Fin.castAdd 1 r) = prevEmb r from appendEmb_castAdd ..]
                  exact hF_W _)
      (fun _ ↦ by rw [show ctrlEmb (Fin.natAdd s.val _) = slotFlag s from by
                    rw [appendEmb_natAdd, wire1_apply]]
                  exact hF_W s) k
  have hat (k : Fin (s.val + 1)) : ancEmb k ≠ winBit := fun h ↦ hW_A _ h.symm
  have hca (k₁ k₂ : Fin (s.val + 1)) : ctrlEmb k₁ ≠ ancEmb k₂ :=
    Fin.addCases
      (fun r ↦ by rw [show ctrlEmb (Fin.castAdd 1 r) = prevEmb r from appendEmb_castAdd ..]
                  exact hF_A _ _)
      (fun _ ↦ by rw [show ctrlEmb (Fin.natAdd s.val _) = slotFlag s from by
                    rw [appendEmb_natAdd, wire1_apply]]
                  exact hF_A s _) k₁
  have hcompWin (z : Fin W → Bool) (hz_anc : ∀ b, z (mcxAnc b) = false)
      (hz_flag : ∀ r : Fin S, z (slotFlag r) = x (slotFlag r)) :
      Circuit.eval (notLayer prevEmb ++ mcxCircuit ctrlEmb winBit ancEmb hct hat hca ++
          notLayer prevEmb) (ket z) =
        ket (Function.update z winBit (z winBit ^^ isFirst)) := by
    have hanc1 : ∀ r : Fin (s.val + 1),
        glue prevEmb (fun i ↦ !z (prevEmb i)) z (ancEmb r) = false := fun r ↦ by
      rw [glue_of_not prevEmb _ z (fun i ↦ hF_A ⟨i.val, lt_trans i.isLt s.isLt⟩ ⟨r.val, by omega⟩)]
      exact hz_anc ⟨r.val, by omega⟩
    have hcond :
        (∀ k : Fin (s.val + 1),
          glue prevEmb (fun i ↦ !z (prevEmb i)) z (ctrlEmb k) = true) ↔
        (∀ r : Fin S, r < s → x (slotFlag r) = false) ∧ x (slotFlag s) = true := by
      constructor
      · intro h
        refine ⟨fun r hr ↦ ?_, ?_⟩
        · have h1 := h (Fin.castAdd 1 ⟨r.val, hr⟩)
          rw [show ctrlEmb (Fin.castAdd 1 ⟨r.val, hr⟩) = prevEmb ⟨r.val, hr⟩ from
            appendEmb_castAdd .., glue_apply_emb] at h1
          change !z (slotFlag r) = true at h1
          rw [Bool.not_eq_true', hz_flag] at h1
          exact h1
        · have h1 := h (Fin.natAdd s.val 0)
          rw [show ctrlEmb (Fin.natAdd s.val 0) = slotFlag s from by
            rw [appendEmb_natAdd, wire1_apply]] at h1
          rw [glue_of_not prevEmb _ z (fun r h' ↦ by
            have := congrArg Fin.val (slotFlag.injective h'); simp at this; omega), hz_flag] at h1
          exact h1
      · rintro ⟨hprev, hs⟩ k
        refine Fin.addCases (fun r ↦ ?_) (fun _ ↦ ?_) k
        · rw [show ctrlEmb (Fin.castAdd 1 r) = prevEmb r from appendEmb_castAdd .., glue_apply_emb]
          change !z (slotFlag ⟨r.val, lt_trans r.isLt s.isLt⟩) = true
          rw [hz_flag, hprev ⟨r.val, lt_trans r.isLt s.isLt⟩ r.isLt]; rfl
        · rw [show ctrlEmb (Fin.natAdd s.val _) = slotFlag s from by
            rw [appendEmb_natAdd, wire1_apply]]
          rw [glue_of_not prevEmb _ z (fun r h' ↦ by
            have := congrArg Fin.val (slotFlag.injective h'); simp at this; omega), hz_flag]
          exact hs
    rw [Circuit.eval_append, Circuit.eval_append, eval_notLayer_ket,
      eval_mcxCircuit_ket _ _ _ _ _ _ hanc1, eval_notLayer_ket]
    congr 1; ext j
    have hdec : decide (∀ k : Fin (s.val + 1),
        glue prevEmb (fun i ↦ !z (prevEmb i)) z (ctrlEmb k) = true) = isFirst :=
      decide_eq_decide.mpr hcond
    rw [hdec]
    by_cases hjw : j = winBit
    · subst hjw
      rw [glue_of_not prevEmb _ _ (fun i ↦ hF_W _), Function.update_self, Function.update_self,
        glue_of_not prevEmb _ z (fun i ↦ hF_W _)]
    · rw [Function.update_of_ne hjw]
      by_cases hjp : ∃ i, prevEmb i = j
      · obtain ⟨i, rfl⟩ := hjp
        rw [glue_apply_emb prevEmb, Function.update_of_ne hjw, glue_apply_emb prevEmb, Bool.not_not]
      · rw [glue_of_not prevEmb _ _ (forall_not_of_not_exists hjp), Function.update_of_ne hjw,
          glue_of_not prevEmb _ z (forall_not_of_not_exists hjp)]
  let computeWin : Circuit W :=
    notLayer prevEmb ++ mcxCircuit ctrlEmb winBit ancEmb hct hat hca ++ notLayer prevEmb
  let copyOut : Circuit W :=
    placeCnot hOF_W.symm ::
      (List.finRange m).map fun i ↦
        placeToffoli (hSO_W s i).symm (hO_W i).symm (hSO_O s i i)
  change Circuit.eval (computeWin ++ copyOut ++ computeWin) (ket x) = _
  rw [Circuit.eval_append (C := computeWin ++ copyOut) (D := computeWin),
    Circuit.eval_append (C := computeWin) (D := copyOut),
    hcompWin x hanc (fun _ ↦ rfl), hwin, Bool.false_xor,
    Circuit.eval_cons, eval_placeCnot_ket, eval_toffoliCopy_ket]
  let z1 := Function.update x winBit isFirst
  let z2 := Function.update z1 outFlag (z1 outFlag ^^ z1 winBit)
  let z3 := glue outReg (fun i ↦ z2 (outReg i) ^^ (z2 winBit && z2 (slotOut s i))) z2
  have hz3_anc : ∀ b, z3 (mcxAnc b) = false := fun b ↦ by
    dsimp only [z3]
    rw [glue_of_not outReg _ z2 (fun i ↦ hO_A i b)]
    simp [z2, z1, Function.update_of_ne (hOF_A b).symm, Function.update_of_ne (hW_A b).symm, hanc b]
  have hz3_flag : ∀ r : Fin S, z3 (slotFlag r) = x (slotFlag r) := fun r ↦ by
    dsimp only [z3]
    rw [glue_of_not outReg _ z2 (fun i h ↦ hF_O r i h.symm)]
    simp [z2, z1, Function.update_of_ne (hF_OF r), Function.update_of_ne (hF_W r)]
  change Circuit.eval _ (ket z3) = _
  rw [hcompWin z3 hz3_anc hz3_flag]
  congr 1; ext j
  have hz3_win : z3 winBit = isFirst := by
    dsimp only [z3]
    rw [glue_of_not outReg _ z2 hO_W]
    simp [z2, z1, Function.update_of_ne hOF_W.symm]
  have hz2_win : z2 winBit = isFirst := by simp [z2, z1, Function.update_of_ne hOF_W.symm]
  have hz2_slot (i : Fin m) : z2 (slotOut s i) = x (slotOut s i) := by
    simp [z2, z1, Function.update_of_ne (hSO_OF s i), Function.update_of_ne (hSO_W s i)]
  have hz2_out (i : Fin m) : z2 (outReg i) = x (outReg i) := by
    simp [z2, z1, Function.update_of_ne (hO_OF i), Function.update_of_ne (hO_W i)]
  have hz1_of : z1 outFlag = x outFlag := by simp [z1, Function.update_of_ne hOF_W]
  have hz1_win : z1 winBit = isFirst := by simp [z1]
  by_cases hjw : j = winBit
  · subst hjw
    rw [Function.update_self, hz3_win, Bool.xor_self]
    cases isFirst
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hwin.symm
    · simp only [↓reduceIte]
      rw [glue_of_not outReg _ _ hO_W, Function.update_of_ne hOF_W.symm]; exact hwin.symm
  · rw [Function.update_of_ne hjw]
    dsimp only [z3]
    cases hf : isFirst
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hjo : ∃ i, outReg i = j
      · obtain ⟨i, rfl⟩ := hjo
        rw [glue_apply_emb outReg, hz2_out, hz2_win, hf, Bool.false_and, Bool.xor_false]
      · rw [glue_of_not outReg _ z2 (forall_not_of_not_exists hjo)]
        by_cases hjof : j = outFlag
        · subst hjof; simp [z2, hz1_of, hz1_win, hf]
        · simp [z2, z1, Function.update_of_ne hjof, Function.update_of_ne hjw]
    · simp only [↓reduceIte]
      by_cases hjo : ∃ i, outReg i = j
      · obtain ⟨i, rfl⟩ := hjo
        rw [glue_apply_emb outReg, glue_apply_emb outReg, hz2_out, hz2_win, hf, Bool.true_and,
          hz2_slot]
      · rw [glue_of_not outReg _ z2 (forall_not_of_not_exists hjo),
          glue_of_not outReg _ _ (forall_not_of_not_exists hjo)]
        by_cases hjof : j = outFlag
        · subst hjof; simp [z2, hz1_of, hz1_win, hf]
        · simp [z2, z1, Function.update_of_ne hjof, Function.update_of_ne hjw]

/-- Full reversible first-match selector over `S` slots. -/
noncomputable def selectFirstCircuit {S m W : ℕ}
    (slotOut : Fin S → Fin m ↪ Fin W) (slotFlag : Fin S ↪ Fin W)
    (outReg : Fin m ↪ Fin W) (outFlag winBit : Fin W) (mcxAnc : Fin (S + 1) ↪ Fin W)
    (hSO_O : ∀ a i j, slotOut a i ≠ outReg j)
    (hSO_W : ∀ a i, slotOut a i ≠ winBit)
    (hF_W : ∀ a, slotFlag a ≠ winBit)
    (hF_A : ∀ a b, slotFlag a ≠ mcxAnc b)
    (hO_W : ∀ i, outReg i ≠ winBit)
    (hOF_W : outFlag ≠ winBit)
    (hW_A : ∀ b, winBit ≠ mcxAnc b) : Circuit W :=
  (List.finRange S).flatMap fun s ↦
    selectSlotStep s slotOut slotFlag outReg outFlag winBit mcxAnc
      hSO_O hSO_W hF_W hF_A hO_W hOF_W hW_A

/-- Gate count bound for `selectFirstCircuit`: at most `S * (m + 8 * S + 7)` elementary gates. -/
theorem length_selectFirstCircuit_le {S m W : ℕ}
    (slotOut : Fin S → Fin m ↪ Fin W) (slotFlag : Fin S ↪ Fin W)
    (outReg : Fin m ↪ Fin W) (outFlag winBit : Fin W) (mcxAnc : Fin (S + 1) ↪ Fin W)
    (hSO_O : ∀ a i j, slotOut a i ≠ outReg j)
    (hSO_W : ∀ a i, slotOut a i ≠ winBit)
    (hF_W : ∀ a, slotFlag a ≠ winBit)
    (hF_A : ∀ a b, slotFlag a ≠ mcxAnc b)
    (hO_W : ∀ i, outReg i ≠ winBit)
    (hOF_W : outFlag ≠ winBit)
    (hW_A : ∀ b, winBit ≠ mcxAnc b) :
    (selectFirstCircuit slotOut slotFlag outReg outFlag winBit mcxAnc
      hSO_O hSO_W hF_W hF_A hO_W hOF_W hW_A).length ≤ S * (m + 8 * S + 7) := by
  unfold selectFirstCircuit
  rw [List.length_flatMap]
  have hle :
      ((List.finRange S).map fun s ↦
        (selectSlotStep s slotOut slotFlag outReg outFlag winBit mcxAnc
          hSO_O hSO_W hF_W hF_A hO_W hOF_W hW_A).length).sum ≤
      ((List.finRange S).map fun _ ↦ m + 8 * S + 7).sum :=
    List.sum_le_sum fun s _ ↦ length_selectSlotStep_le s _ _ _ _ _ _ _ _ _ _ _ _ _
  simpa using hle

/-- Every gate in `selectFirstCircuit` belongs to `ElementaryGateSet`. -/
theorem isOver_selectFirstCircuit {S m W : ℕ}
    (slotOut : Fin S → Fin m ↪ Fin W) (slotFlag : Fin S ↪ Fin W)
    (outReg : Fin m ↪ Fin W) (outFlag winBit : Fin W) (mcxAnc : Fin (S + 1) ↪ Fin W)
    (hSO_O : ∀ a i j, slotOut a i ≠ outReg j)
    (hSO_W : ∀ a i, slotOut a i ≠ winBit)
    (hF_W : ∀ a, slotFlag a ≠ winBit)
    (hF_A : ∀ a b, slotFlag a ≠ mcxAnc b)
    (hO_W : ∀ i, outReg i ≠ winBit)
    (hOF_W : outFlag ≠ winBit)
    (hW_A : ∀ b, winBit ≠ mcxAnc b) :
    (selectFirstCircuit slotOut slotFlag outReg outFlag winBit mcxAnc
      hSO_O hSO_W hF_W hF_A hO_W hOF_W hW_A).IsOver ElementaryGateSet := by
  intro g hg
  simp only [selectFirstCircuit, List.mem_flatMap] at hg
  obtain ⟨s, _, hgs⟩ := hg
  exact isOver_selectSlotStep s _ _ _ _ _ _ _ _ _ _ _ _ _ g hgs

/-- Exact ket action of `selectFirstCircuit`: given clean `outReg = 0^m`, `outFlag = false`,
`winBit = false`, `mcxAnc = 0`, writes `(x ∘ slotOut s*, true)` to `(outReg, outFlag)` for the
least `s*` with `x (slotFlag s*) = true`, or leaves `(0^m, false)` if all flags are `false`. -/
theorem eval_selectFirstCircuit_ket {S m W : ℕ}
    (slotOut : Fin S → Fin m ↪ Fin W) (slotFlag : Fin S ↪ Fin W)
    (outReg : Fin m ↪ Fin W) (outFlag winBit : Fin W) (mcxAnc : Fin (S + 1) ↪ Fin W)
    (hSO_O : ∀ a i j, slotOut a i ≠ outReg j)
    (hSO_OF : ∀ a i, slotOut a i ≠ outFlag)
    (hSO_W : ∀ a i, slotOut a i ≠ winBit)
    (hF_O : ∀ a i, slotFlag a ≠ outReg i)
    (hF_OF : ∀ a, slotFlag a ≠ outFlag)
    (hF_W : ∀ a, slotFlag a ≠ winBit)
    (hF_A : ∀ a b, slotFlag a ≠ mcxAnc b)
    (hO_OF : ∀ i, outReg i ≠ outFlag)
    (hO_W : ∀ i, outReg i ≠ winBit)
    (hO_A : ∀ i b, outReg i ≠ mcxAnc b)
    (hOF_W : outFlag ≠ winBit)
    (hOF_A : ∀ b, outFlag ≠ mcxAnc b)
    (hW_A : ∀ b, winBit ≠ mcxAnc b)
    {x : Fin W → Bool} (hout : ∀ i, x (outReg i) = false) (hof : x outFlag = false)
    (hwin : x winBit = false) (hanc : ∀ b, x (mcxAnc b) = false) :
    ∃ y : Fin W → Bool,
      Circuit.eval (selectFirstCircuit slotOut slotFlag outReg outFlag winBit mcxAnc
        hSO_O hSO_W hF_W hF_A hO_W hOF_W hW_A) (ket x) = ket y ∧
      (y outFlag = true ↔ ∃ s : Fin S, x (slotFlag s) = true) ∧
      (∀ s : Fin S, (∀ r : Fin S, r < s → x (slotFlag r) = false) → x (slotFlag s) = true →
        y ∘ outReg = x ∘ slotOut s) ∧
      (∀ (a : Fin S) (i : Fin m), y (slotOut a i) = x (slotOut a i)) ∧
      (∀ a : Fin S, y (slotFlag a) = x (slotFlag a)) := by
  -- Prove by induction on prefix `k ≤ S`
  have hprefix (k : ℕ) (hk : k ≤ S) :
      ∃ y : Fin W → Bool,
        Circuit.eval
            (((List.finRange S).take k).flatMap fun s ↦
              selectSlotStep s slotOut slotFlag outReg outFlag winBit mcxAnc
                hSO_O hSO_W hF_W hF_A hO_W hOF_W hW_A) (ket x) = ket y ∧
        y winBit = false ∧ (∀ b, y (mcxAnc b) = false) ∧
        (∀ a i, y (slotOut a i) = x (slotOut a i)) ∧
        (∀ a, y (slotFlag a) = x (slotFlag a)) ∧
        (if h : ∃ s : Fin S, s.val < k ∧ x (slotFlag s) = true then
          y outFlag = true ∧
            ∀ s : Fin S, s.val < k → (∀ r : Fin S, r < s → x (slotFlag r) = false) →
              x (slotFlag s) = true → y ∘ outReg = x ∘ slotOut s
        else y outFlag = false ∧ ∀ i, y (outReg i) = false) := by
    induction k with
    | zero =>
      refine ⟨x, by simp, hwin, hanc, fun _ _ ↦ rfl, fun _ ↦ rfl, ?_⟩
      simp [hof, hout]
    | succ k ih =>
      obtain ⟨y, hev, hyw, hya, hyso, hyf, hspec⟩ := ih (by omega)
      let s0 : Fin S := ⟨k, hk⟩
      have htake : (List.finRange S).take (k + 1) = (List.finRange S).take k ++ [s0] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp [s0]
      rw [htake, List.flatMap_append, List.flatMap_singleton, Circuit.eval_append, hev,
        eval_selectSlotStep_ket s0 slotOut slotFlag outReg outFlag winBit mcxAnc
          hSO_O hSO_OF hSO_W hF_O hF_OF hF_W hF_A hO_OF hO_W hO_A hOF_W hOF_A hW_A hyw hya]
      set isF : Bool := decide ((∀ r : Fin S, r < s0 → y (slotFlag r) = false) ∧
        y (slotFlag s0) = true)
      refine ⟨if isF then glue outReg (fun i ↦ y (outReg i) ^^ y (slotOut s0 i))
          (Function.update y outFlag (!y outFlag)) else y, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · cases isF
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hyw
        · simp only [↓reduceIte]
          rw [glue_of_not outReg _ _ hO_W, Function.update_of_ne hOF_W.symm]; exact hyw
      · intro b
        cases isF
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hya b
        · simp only [↓reduceIte]
          rw [glue_of_not outReg _ _ (fun i ↦ hO_A i b), Function.update_of_ne (hOF_A b).symm]
          exact hya b
      · intro a i
        cases isF
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hyso a i
        · simp only [↓reduceIte]
          rw [glue_of_not outReg _ _ (fun j h ↦ hSO_O a i j h.symm),
            Function.update_of_ne (hSO_OF a i)]
          exact hyso a i
      · intro a
        cases isF
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hyf a
        · simp only [↓reduceIte]
          rw [glue_of_not outReg _ _ (fun i h ↦ hF_O a i h.symm), Function.update_of_ne (hF_OF a)]
          exact hyf a
      · by_cases hprev : ∃ s : Fin S, s.val < k ∧ x (slotFlag s) = true
        · have hne : isF = false := by
            simp only [isF, decide_eq_false_iff_not, not_and]
            intro hall
            obtain ⟨s, hslt, hs⟩ := hprev
            have := hall s hslt
            rw [hyf] at this
            simp [hs] at this
          have hcur : ∃ s : Fin S, s.val < k + 1 ∧ x (slotFlag s) = true := by
            obtain ⟨s, hslt, hs⟩ := hprev; exact ⟨s, by omega, hs⟩
          simp only [hprev, ↓reduceDIte] at hspec
          simp only [hne, Bool.false_eq_true, ↓reduceIte, hcur, ↓reduceDIte]
          refine ⟨hspec.1, fun s hslt hmin hs ↦ ?_⟩
          have hsltk : s.val < k := by
            by_contra hge
            obtain ⟨s', hs'lt, hs'⟩ := hprev
            have := hmin s' (by change s'.val < s.val; omega)
            simp [hs'] at this
          exact hspec.2 s hsltk hmin hs
        · simp only [hprev, ↓reduceDIte] at hspec
          by_cases hs0 : x (slotFlag s0) = true
          · have his : isF = true := by
              simp only [isF, decide_eq_true_eq, hyf, hs0, and_true]
              intro r hr
              cases hr_val : x (slotFlag r)
              · rfl
              · exact absurd ⟨r, hr, hr_val⟩ hprev
            have hcur : ∃ s : Fin S, s.val < k + 1 ∧ x (slotFlag s) = true :=
              ⟨s0, by simp [s0], hs0⟩
            simp only [his, ↓reduceIte, hcur, ↓reduceDIte]
            refine ⟨?_, fun s hslt hmin hs ↦ ?_⟩
            · rw [glue_of_not outReg _ _ hO_OF, Function.update_self, hspec.1]; rfl
            · have hss0 : s = s0 := by
                ext
                have hlt_false : ¬s.val < k := fun h ↦ hprev ⟨s, h, hs⟩
                change s.val = k; omega
              subst hss0
              ext i
              simp only [Function.comp_apply, glue_apply_emb, hspec.2 i, Bool.false_xor, hyso]
          · have hne : isF = false := by simp [isF, hyf, hs0]
            have hncur : ¬∃ s : Fin S, s.val < k + 1 ∧ x (slotFlag s) = true := by
              rintro ⟨s, hslt, hs⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hslt with hlt | heq
              · exact hprev ⟨s, hlt, hs⟩
              · have hss0 : s = s0 := Fin.ext heq
                exact hs0 (hss0 ▸ hs)
            simp only [hne, Bool.false_eq_true, ↓reduceIte, hncur, ↓reduceDIte]
            exact hspec
  obtain ⟨y, hev, _, _, hyso, hyf, hspec⟩ := hprefix S le_rfl
  rw [List.take_of_length_le (by simp)] at hev
  refine ⟨y, hev, ?_, ?_, hyso, hyf⟩
  · by_cases hex : ∃ s : Fin S, x (slotFlag s) = true
    · have hex' : ∃ s : Fin S, s.val < S ∧ x (slotFlag s) = true := by
        obtain ⟨s, hs⟩ := hex; exact ⟨s, s.isLt, hs⟩
      simp only [hex', ↓reduceDIte] at hspec
      simp [hex, hspec.1]
    · have hnex' : ¬∃ s : Fin S, s.val < S ∧ x (slotFlag s) = true := by
        rintro ⟨s, _, hs⟩; exact hex ⟨s, hs⟩
      simp only [hnex', ↓reduceDIte] at hspec
      simp [hex, hspec.1]
  · intro s hmin hs
    have hex' : ∃ s : Fin S, s.val < S ∧ x (slotFlag s) = true := ⟨s, s.isLt, hs⟩
    simp only [hex', ↓reduceDIte] at hspec
    exact hspec.2 s s.isLt hmin hs


end Papers.arxiv_2510_02399
