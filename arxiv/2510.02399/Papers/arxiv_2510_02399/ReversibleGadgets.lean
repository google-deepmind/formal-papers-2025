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

public import CslibFrontier.Computability.Circuit.Boolean.AtLeast
public import CslibFrontier.Computability.Circuit.Boolean.CarryLookahead
public import CslibFrontier.Computability.Circuit.Boolean.Comparison
public import CslibFrontier.Computability.Circuit.Quantum.Reversible
public import Papers.arxiv_2510_02399.CircuitPrimitives
import CslibFrontier.Computability.Circuit.Quantum.Reversible.Resources
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clean-Ancilla Reversible Classical Gadgets

This module provides a general clean-ancilla reversible quantum compiler `cleanReversible`
turning any De Morgan Boolean circuit `c : Cslib.Circuits.Circuit signature inp out` into an
elementary quantum circuit over `ElementaryGateSet` of size `≤ 6 * c.size + out` that XORs
`c.eval interpretation` into target wires while restoring all ancillas to `0`.

Using `cleanReversible` and existing `CslibFrontier` Boolean circuits (`leCircuit`,
`carryLookaheadAdd`, and `complexity_threshold_le`), it builds the elementary reversible gadgets
used throughout the paper:

- `neqCircuit`: bitstring inequality `u ≠ v` (`6 * w + 2` elementary gates).
- `ltConstCircuit`: constant upper-bound comparison `equivFin x < bound` (`O(w)` gates).
- `addModCircuit`: modular binary addition `(equivFin x + equivFin y) % 2^w` (`O(w^2)` gates).
- `majorityCircuit`: majority vote of `r` bits (`O(r^2)` gates).
- `xorConstLayer`: XOR a constant `BitString w` onto wires.
-/

public section

namespace Papers.arxiv_2510_02399

open Cslib Cslib.Quantum Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Elementary gate membership for `Circuit.ofCodes` -/

/-- Every placed gate produced by `GateCode.toPlacedGate?` belongs to `ElementaryGateSet`. -/
theorem isOver_ofCodes (m : ℕ) (gs : List GateCode) :
    (Circuit.ofCodes m gs).IsOver ElementaryGateSet := by
  intro pg hpg
  simp only [Circuit.ofCodes, List.mem_filterMap] at hpg
  obtain ⟨g, _, hsome⟩ := hpg
  match g with
  | (true, t, []) =>
    simp only [GateCode.toPlacedGate?] at hsome
    split_ifs at hsome with h
    · cases hsome; exact IsElementaryGate.hadamard
  | (true, _, _ :: _) => simp [GateCode.toPlacedGate?] at hsome
  | (false, t, []) =>
    simp only [GateCode.toPlacedGate?] at hsome
    split_ifs at hsome with h
    · cases hsome; exact IsElementaryGate.not
  | (false, t, [c]) =>
    simp only [GateCode.toPlacedGate?] at hsome
    split_ifs at hsome with h
    · cases hsome; exact IsElementaryGate.cnot
  | (false, t, [c₁, c₂]) =>
    simp only [GateCode.toPlacedGate?] at hsome
    split_ifs at hsome with h
    · cases hsome; exact IsElementaryGate.toffoli
  | (false, _, _ :: _ :: _ :: _) => simp [GateCode.toPlacedGate?] at hsome

/-- Length of `Circuit.ofCodes m gs` is at most `gs.length`. -/
private theorem length_ofCodes_le (m : ℕ) (gs : List GateCode) :
    (Circuit.ofCodes m gs).length ≤ gs.length :=
  List.length_filterMap_le _ _

/-! ### Clean-ancilla reversible compilation of De Morgan Boolean circuits -/

/-- Combine two disjoint wire embeddings `e₁ : Fin a ↪ Fin n` and `e₂ : Fin b ↪ Fin n` into
`Fin (a + b) ↪ Fin n`. -/
@[expose] def appendEmb {a b n : ℕ} (e₁ : Fin a ↪ Fin n) (e₂ : Fin b ↪ Fin n)
    (hdisj : ∀ i j, e₁ i ≠ e₂ j) : Fin (a + b) ↪ Fin n where
  toFun k := Fin.addCases e₁ e₂ k
  inj' k₁ k₂ := by
    revert k₂
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun i₂ h ↦ ?_) (fun j₂ h ↦ ?_))
      (fun j₁ ↦ Fin.addCases (fun i₂ h ↦ ?_) (fun j₂ h ↦ ?_)) k₁
    · simp only [Fin.addCases_left] at h
      exact congrArg (Fin.castAdd b) (e₁.injective h)
    · simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact absurd h (hdisj i₁ j₂)
    · simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact absurd h.symm (hdisj i₂ j₁)
    · simp only [Fin.addCases_right] at h
      exact congrArg (Fin.natAdd a) (e₂.injective h)

@[simp] theorem appendEmb_castAdd {a b n : ℕ} (e₁ : Fin a ↪ Fin n) (e₂ : Fin b ↪ Fin n)
    (hdisj : ∀ i j, e₁ i ≠ e₂ j) (i : Fin a) :
    appendEmb e₁ e₂ hdisj (Fin.castAdd b i) = e₁ i := by
  change Fin.addCases e₁ e₂ (Fin.castAdd b i) = e₁ i
  exact Fin.addCases_left i

@[simp] theorem appendEmb_natAdd {a b n : ℕ} (e₁ : Fin a ↪ Fin n) (e₂ : Fin b ↪ Fin n)
    (hdisj : ∀ i j, e₁ i ≠ e₂ j) (j : Fin b) :
    appendEmb e₁ e₂ hdisj (Fin.natAdd a j) = e₂ j := by
  change Fin.addCases e₁ e₂ (Fin.natAdd a j) = e₂ j
  exact Fin.addCases_right j

@[simp] theorem appendEmb_addNat {w n : ℕ} (e₁ e₂ : Fin w ↪ Fin n)
    (hdisj : ∀ i j, e₁ i ≠ e₂ j) (j : Fin w) :
    appendEmb e₁ e₂ hdisj (j.addNat w) = e₂ j := by
  have h : j.addNat w = Fin.natAdd w j := by ext; simp
  rw [h]
  exact appendEmb_natAdd e₁ e₂ hdisj j

/-- Clean-ancilla reversible quantum circuit for a De Morgan Boolean circuit `c` on input wires
`eIn`, XORing outputs onto `eOut`, and using `c.size + 1` clean zero ancillas `eAnc`. -/
noncomputable def cleanReversible {inp out n : ℕ} (c : Circuits.Circuit signature inp out)
    (eIn : Fin inp ↪ Fin n) (eOut : Fin out ↪ Fin n) (eAnc : Fin (c.size + 1) ↪ Fin n)
    (hIO : ∀ i j, eIn i ≠ eOut j) (hIA : ∀ i j, eIn i ≠ eAnc j)
    (hOA : ∀ i j, eOut i ≠ eAnc j) : Quantum.Circuit n :=
  let eWork : Fin (inp + (c.size + 1)) ↪ Fin n := appendEmb eIn eAnc hIA
  let gs := Quantum.Reversible.codes inp (inp + c.size) c.code.1
  let fwd := (Quantum.Circuit.ofCodes (inp + (c.size + 1)) gs).mapWires eWork
  let copy : Quantum.Circuit n :=
    (List.finRange out).map fun j ↦
      placeCnot (a := eWork ⟨(c.outputs j).toNat, by
        have hlt := Wire.toNat_lt (c.outputs j)
        omega⟩) (b := eOut j) (by
        intro h
        have hmem : ∀ k : Fin (inp + (c.size + 1)), eWork k ≠ eOut j := fun k ↦
          Fin.addCases (fun i ↦ by simpa [eWork] using hIO i j)
            (fun a ↦ by simpa [eWork] using (hOA j a).symm) k
        exact hmem _ h)
  fwd ++ copy ++ circuitInv fwd

/-- Gate count bound for `cleanReversible`: at most `6 * c.size + out` elementary gates. -/
theorem length_cleanReversible_le {inp out n : ℕ} (c : Circuits.Circuit signature inp out)
    (eIn : Fin inp ↪ Fin n) (eOut : Fin out ↪ Fin n) (eAnc : Fin (c.size + 1) ↪ Fin n)
    (hIO : ∀ i j, eIn i ≠ eOut j) (hIA : ∀ i j, eIn i ≠ eAnc j)
    (hOA : ∀ i j, eOut i ≠ eAnc j) :
    (cleanReversible c eIn eOut eAnc hIO hIA hOA).length ≤ 6 * c.size + out := by
  dsimp only [cleanReversible]
  simp only [List.length_append, length_circuitInv, length_mapWires, List.length_map,
    List.length_finRange]
  have hlen1 := length_ofCodes_le (inp + (c.size + 1))
    (Quantum.Reversible.codes inp (inp + c.size) c.code.1)
  have hlen2 := Quantum.Reversible.length_codes_le inp (inp + c.size) c.code.1
  have hcode : c.code.1.length = c.size := Program.length_code c.program
  omega

/-- Every gate in `cleanReversible` belongs to `ElementaryGateSet`. -/
theorem isOver_cleanReversible {inp out n : ℕ} (c : Circuits.Circuit signature inp out)
    (eIn : Fin inp ↪ Fin n) (eOut : Fin out ↪ Fin n) (eAnc : Fin (c.size + 1) ↪ Fin n)
    (hIO : ∀ i j, eIn i ≠ eOut j) (hIA : ∀ i j, eIn i ≠ eAnc j)
    (hOA : ∀ i j, eOut i ≠ eAnc j) :
    (cleanReversible c eIn eOut eAnc hIO hIA hOA).IsOver ElementaryGateSet := by
  dsimp only [cleanReversible]
  rw [isOver_append, isOver_append]
  have hfwd := isOver_mapWires (e := appendEmb eIn eAnc hIA)
    (isOver_ofCodes (inp + (c.size + 1)) (Quantum.Reversible.codes inp (inp + c.size) c.code.1))
  refine ⟨⟨hfwd, ?_⟩, isOver_circuitInv mem_elementaryGateSet_inv hfwd⟩
  intro g hg
  simp only [List.mem_map] at hg
  obtain ⟨_, _, rfl⟩ := hg
  exact IsElementaryGate.cnot

private theorem eval_cnotList_ket {out n : ℕ} (src : Fin out → Fin n) (dst : Fin out ↪ Fin n)
    (hdisj : ∀ i j, src i ≠ dst j) (x : Fin n → Bool) :
    Quantum.Circuit.eval
        ((List.finRange out).map fun j ↦ placeCnot (hdisj j j)) (ket x) =
      ket (glue dst (fun j ↦ x (dst j) ^^ x (src j)) x) := by
  induction out generalizing x with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, Quantum.Circuit.eval_nil]
    have h0 : glue dst (fun j ↦ x (dst j) ^^ x (src j)) x = x := by
      ext j; exact glue_of_not dst _ x fun i ↦ Fin.elim0 i
    rw [h0]
  | succ k ih =>
    let src0 : Fin k → Fin n := fun i ↦ src i.castSucc
    let dst0 : Fin k ↪ Fin n := (Fin.castSuccEmb).trans dst
    have hdisj0 : ∀ i j, src0 i ≠ dst0 j := fun i j ↦ hdisj i.castSucc j.castSucc
    have hsplit :
        ((List.finRange (k + 1)).map fun j ↦ placeCnot (hdisj j j)) =
        ((List.finRange k).map fun j ↦ placeCnot (hdisj0 j j)) ++
          [placeCnot (hdisj (Fin.last k) (Fin.last k))] := by
      simp only [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
      rfl
    rw [hsplit, Quantum.Circuit.eval_append, ih src0 dst0 hdisj0 x,
      Quantum.Circuit.eval_cons, Quantum.Circuit.eval_nil, eval_placeCnot_ket]
    congr 1; ext j
    have hdl_not (i : Fin k) : dst0 i ≠ dst (Fin.last k) := fun h ↦
      Fin.castSucc_ne_last i (dst.injective h)
    have hsl_not (i : Fin k) : dst0 i ≠ src (Fin.last k) := fun h ↦
      hdisj (Fin.last k) i.castSucc h.symm
    by_cases hjl : j = dst (Fin.last k)
    · subst hjl
      rw [Function.update_self, glue_of_not dst0 _ x hdl_not, glue_of_not dst0 _ x hsl_not,
        glue_apply_emb]
    · rw [Function.update_of_ne hjl]
      by_cases hj0 : ∃ i : Fin k, dst0 i = j
      · obtain ⟨i, rfl⟩ := hj0
        change glue dst0 (fun i ↦ x (dst0 i) ^^ x (src0 i)) x (dst0 i) =
          glue dst (fun i ↦ x (dst i) ^^ x (src i)) x (dst i.castSucc)
        rw [glue_apply_emb dst0, glue_apply_emb dst]
        rfl
      · rw [glue_of_not dst0 _ x (forall_not_of_not_exists hj0)]
        symm
        refine glue_of_not dst _ x fun i ↦ ?_
        refine Fin.lastCases (fun hi ↦ hjl hi.symm) (fun i' hi ↦ hj0 ⟨i', hi⟩) i

/-- Exact ket action of `cleanReversible`: XORs `c.eval interpretation (x ∘ eIn)` onto `eOut`,
leaving all inputs, ancillas (`false`), and other wires completely intact. -/
theorem eval_cleanReversible_ket {inp out n : ℕ} (c : Circuits.Circuit signature inp out)
    (eIn : Fin inp ↪ Fin n) (eOut : Fin out ↪ Fin n) (eAnc : Fin (c.size + 1) ↪ Fin n)
    (hIO : ∀ i j, eIn i ≠ eOut j) (hIA : ∀ i j, eIn i ≠ eAnc j)
    (hOA : ∀ i j, eOut i ≠ eAnc j) {x : Fin n → Bool} (hanc : ∀ i, x (eAnc i) = false) :
    Quantum.Circuit.eval (cleanReversible c eIn eOut eAnc hIO hIA hOA) (ket x) =
      ket (glue eOut (fun j ↦ x (eOut j) ^^ c.eval interpretation (x ∘ eIn) j) x) := by
  dsimp only [cleanReversible]
  let eWork : Fin (inp + (c.size + 1)) ↪ Fin n := appendEmb eIn eAnc hIA
  let gs := Quantum.Reversible.codes inp (inp + c.size) c.code.1
  have hcode : c.code.1.length = c.size := Program.length_code c.program
  have hcls : GateCode.IsClassical (inp + (c.size + 1)) gs :=
    Quantum.Reversible.isClassical_codes (by omega) (by omega)
  have hwork_out (k : Fin (inp + (c.size + 1))) (j : Fin out) : eWork k ≠ eOut j :=
    Fin.addCases (fun i ↦ by simpa [eWork] using hIO i j)
      (fun a ↦ by simpa [eWork] using (hOA j a).symm) k
  have hfwd_ket (z : Fin n → Bool) :
      Quantum.Circuit.eval ((Quantum.Circuit.ofCodes (inp + (c.size + 1)) gs).mapWires eWork)
          (ket z) =
        ket (glue eWork (GateCode.classicalRun gs (z ∘ eWork)) z) := by
    rw [eval_mapWires_ket, Quantum.Circuit.eval_ofCodes_ket hcls, embedKet_ket]
  let y := glue eWork (GateCode.classicalRun gs (x ∘ eWork)) x
  let x' := glue eOut (fun j ↦ x (eOut j) ^^ c.eval interpretation (x ∘ eIn) j) x
  have hX : ∀ p, Quantum.readBit (x ∘ eWork) p = (List.ofFn (x ∘ eIn)).getD p false := by
    intro p
    rw [List.getD_eq_getElem?_getD]
    by_cases hp : p < inp
    · have hp' : p < inp + (c.size + 1) := by omega
      rw [Quantum.readBit_of_lt (x ∘ eWork) hp']
      simp only [Function.comp_apply, List.getElem?_ofFn, hp, ↓reduceDIte, Option.getD_some]
      have hcast : (⟨p, hp'⟩ : Fin (inp + (c.size + 1))) = Fin.castAdd (c.size + 1) ⟨p, hp⟩ := rfl
      rw [hcast, appendEmb_castAdd]
    · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]
      by_cases hp' : p < inp + (c.size + 1)
      · rw [Quantum.readBit_of_lt (x ∘ eWork) hp']
        have hnat : (⟨p, hp'⟩ : Fin (inp + (c.size + 1))) =
            Fin.natAdd inp ⟨p - inp, by omega⟩ := by ext; simp; omega
        simp only [Function.comp_apply, hnat, eWork, appendEmb_natAdd, hanc]
      · exact Quantum.readBit_of_le (x ∘ eWork) (not_lt.mp hp')
  have hread (j : Fin out) :
      y (eWork ⟨(c.outputs j).toNat, by have := Wire.toNat_lt (c.outputs j); omega⟩) =
        c.eval interpretation (x ∘ eIn) j := by
    have hlt := Wire.toNat_lt (c.outputs j)
    rw [show y (eWork ⟨(c.outputs j).toNat, by omega⟩) =
        GateCode.classicalRun gs (x ∘ eWork) ⟨(c.outputs j).toNat, by omega⟩ from
        glue_apply_emb eWork _ x _]
    have hr := Quantum.Reversible.readBit_classicalRun_codes (W := inp + (c.size + 1))
      (n := inp) (z := inp + c.size) (gates := c.code.1) (by omega) (by omega)
      (List.length_ofFn (f := x ∘ eIn)) hX (c.outputs j).toNat
    rw [Quantum.readBit_fin (GateCode.classicalRun gs (x ∘ eWork))
      ⟨(c.outputs j).toNat, by omega⟩] at hr
    rw [hr, c.eval_eq_evalOutput, evalOutput]
  have hy_out (j : Fin out) : y (eOut j) = x (eOut j) :=
    glue_of_not eWork _ x fun k ↦ hwork_out k j
  have hcomp_eq : x' ∘ eWork = x ∘ eWork := funext fun k ↦ by
    dsimp only [x', Function.comp_apply]
    exact glue_of_not eOut _ x fun j h ↦ hwork_out k j h.symm
  have hglue_step :
      glue eOut (fun j ↦ y (eOut j) ^^
        y (eWork ⟨(c.outputs j).toNat, by have := Wire.toNat_lt (c.outputs j); omega⟩)) y =
        glue eWork (GateCode.classicalRun gs (x' ∘ eWork)) x' := by
    rw [hcomp_eq]
    ext q
    by_cases hqo : ∃ j, eOut j = q
    · obtain ⟨j, rfl⟩ := hqo
      rw [glue_apply_emb eOut, hy_out, hread, glue_of_not eWork _ x' (fun k ↦ hwork_out k j)]
      dsimp only [x']
      rw [glue_apply_emb eOut]
    · rw [glue_of_not eOut _ y (forall_not_of_not_exists hqo)]
      by_cases hqw : ∃ k, eWork k = q
      · obtain ⟨k, rfl⟩ := hqw
        dsimp only [y]
        rw [glue_apply_emb eWork, glue_apply_emb eWork]
      · dsimp only [y, x']
        rw [glue_of_not eWork _ x (forall_not_of_not_exists hqw),
          glue_of_not eWork _ _ (forall_not_of_not_exists hqw),
          glue_of_not eOut _ x (forall_not_of_not_exists hqo)]
  rw [Quantum.Circuit.eval_append, Quantum.Circuit.eval_append, hfwd_ket x]
  change Quantum.Circuit.eval (circuitInv _)
      (Quantum.Circuit.eval ((List.finRange out).map fun j ↦
        placeCnot (hwork_out ⟨(c.outputs j).toNat, _⟩ j)) (ket y)) = ket x'
  rw [eval_cnotList_ket _ eOut (fun i j ↦ hwork_out _ j), hglue_step, ← hfwd_ket x',
    eval_circuitInv, LinearIsometryEquiv.symm_apply_apply]

/-! ### Concrete reversible arithmetic and comparison gadgets -/

/-- XOR a constant bitstring `c : BitString w` onto wires `e : Fin w ↪ Fin n`. -/
noncomputable def xorConstLayer {w n : ℕ} (c : BitString w) (e : Fin w ↪ Fin n) :
    Quantum.Circuit n :=
  ((List.finRange w).filter fun i ↦ c i).map fun i ↦ placeNot (e i)

/-- Length of `xorConstLayer` is at most `w`. -/
theorem length_xorConstLayer_le {w n : ℕ} (c : BitString w) (e : Fin w ↪ Fin n) :
    (xorConstLayer c e).length ≤ w := by
  simpa [xorConstLayer] using List.length_filter_le (fun i : Fin w ↦ c i) (List.finRange w)

/-- Every gate in `xorConstLayer` belongs to `ElementaryGateSet`. -/
theorem isOver_xorConstLayer {w n : ℕ} (c : BitString w) (e : Fin w ↪ Fin n) :
    (xorConstLayer c e).IsOver ElementaryGateSet := by
  intro g hg
  simp only [xorConstLayer, List.mem_map] at hg
  obtain ⟨_, _, rfl⟩ := hg
  exact IsElementaryGate.not

/-- Exact ket action of `xorConstLayer`: XORs `c i` onto wire `e i`. -/
theorem eval_xorConstLayer_ket {w n : ℕ} (c : BitString w) (e : Fin w ↪ Fin n)
    (x : Fin n → Bool) :
    Quantum.Circuit.eval (xorConstLayer c e) (ket x) =
      ket (glue e (fun i ↦ x (e i) ^^ c i) x) := by
  induction w generalizing x with
  | zero =>
    simp only [xorConstLayer, List.finRange_zero, List.filter_nil, List.map_nil,
      Quantum.Circuit.eval_nil]
    have h0 : glue e (fun i ↦ x (e i) ^^ c i) x = x := by
      ext j; exact glue_of_not e _ x fun i ↦ Fin.elim0 i
    rw [h0]
  | succ k ih =>
    let c0 : BitString k := Fin.init c
    let e0 : Fin k ↪ Fin n := (Fin.castSuccEmb).trans e
    have hsplit : xorConstLayer c e =
        xorConstLayer c0 e0 ++
          if c (Fin.last k) then [placeNot (e (Fin.last k))] else [] := by
      simp only [xorConstLayer, List.finRange_succ_last, List.filter_append, List.map_append,
        List.filter_cons, List.filter_nil]
      congr 1
      · rw [List.filter_map, List.map_map]; rfl
      · cases c (Fin.last k) <;> simp
    rw [hsplit, Quantum.Circuit.eval_append, ih c0 e0 x]
    have hlast_not (i : Fin k) : e0 i ≠ e (Fin.last k) := fun h ↦
      Fin.castSucc_ne_last i (e.injective h)
    cases hcl : c (Fin.last k)
    · simp only [Bool.false_eq_true, ↓reduceIte, Quantum.Circuit.eval_nil]
      congr 1; ext j
      by_cases hj : ∃ i : Fin k, e0 i = j
      · obtain ⟨i, rfl⟩ := hj
        change glue e0 (fun i ↦ x (e0 i) ^^ c0 i) x (e0 i) =
          glue e (fun i ↦ x (e i) ^^ c i) x (e i.castSucc)
        rw [glue_apply_emb e0, glue_apply_emb e]; rfl
      · rw [glue_of_not e0 _ x (forall_not_of_not_exists hj)]
        by_cases hjl : j = e (Fin.last k)
        · subst hjl; rw [glue_apply_emb, hcl, Bool.xor_false]
        · symm; refine glue_of_not e _ x fun i ↦ ?_
          exact Fin.lastCases (fun hi ↦ hjl hi.symm) (fun i' hi ↦ hj ⟨i', hi⟩) i
    · simp only [↓reduceIte, Quantum.Circuit.eval_cons, Quantum.Circuit.eval_nil,
        eval_placeNot_ket]
      congr 1; ext j
      by_cases hjl : j = e (Fin.last k)
      · subst hjl
        rw [Function.update_self, glue_of_not e0 _ x hlast_not, glue_apply_emb, hcl,
          Bool.xor_true]
      · rw [Function.update_of_ne hjl]
        by_cases hj : ∃ i : Fin k, e0 i = j
        · obtain ⟨i, rfl⟩ := hj
          change glue e0 (fun i ↦ x (e0 i) ^^ c0 i) x (e0 i) =
            glue e (fun i ↦ x (e i) ^^ c i) x (e i.castSucc)
          rw [glue_apply_emb e0, glue_apply_emb e]; rfl
        · rw [glue_of_not e0 _ x (forall_not_of_not_exists hj)]
          symm; refine glue_of_not e _ x fun i ↦ ?_
          exact Fin.lastCases (fun hi ↦ hjl hi.symm) (fun i' hi ↦ hj ⟨i', hi⟩) i

/-- Clean-ancilla bitstring inequality circuit checking `(x ∘ u) ≠ (x ∘ v)` and XORing the result
into `tgt`, using `w` clean ancillas `anc` and `6 * w + 2` elementary gates. -/
noncomputable def neqCircuit {w n : ℕ} (u v anc : Fin w ↪ Fin n) (tgt : Fin n)
    (huv : ∀ i j, u i ≠ v j) (hvt : ∀ i, v i ≠ tgt)
    (hat : ∀ i, anc i ≠ tgt) (hva : ∀ i j, v i ≠ anc j) : Quantum.Circuit n :=
  cnotCopy u v huv ++
    notLayer v ++
    mcxCircuit v tgt anc hvt hat hva ++
    [placeNot tgt] ++
    notLayer v ++
    cnotCopy u v huv

/-- Length of `neqCircuit` is `6 * w + 2`. -/
theorem length_neqCircuit {w n : ℕ} (u v anc : Fin w ↪ Fin n) (tgt : Fin n)
    (huv : ∀ i j, u i ≠ v j) (hvt : ∀ i, v i ≠ tgt)
    (hat : ∀ i, anc i ≠ tgt) (hva : ∀ i j, v i ≠ anc j) :
    (neqCircuit u v anc tgt huv hvt hat hva).length = 6 * w + 2 := by
  simp only [neqCircuit, List.length_append, List.length_singleton, length_cnotCopy,
    length_notLayer, length_mcxCircuit]
  omega

/-- Every gate in `neqCircuit` belongs to `ElementaryGateSet`. -/
theorem isOver_neqCircuit {w n : ℕ} (u v anc : Fin w ↪ Fin n) (tgt : Fin n)
    (huv : ∀ i j, u i ≠ v j) (hvt : ∀ i, v i ≠ tgt)
    (hat : ∀ i, anc i ≠ tgt) (hva : ∀ i j, v i ≠ anc j) :
    (neqCircuit u v anc tgt huv hvt hat hva).IsOver ElementaryGateSet := by
  rw [neqCircuit, isOver_append, isOver_append, isOver_append, isOver_append, isOver_append]
  refine ⟨⟨⟨⟨⟨isOver_cnotCopy u v huv, isOver_notLayer v⟩,
    isOver_mcxCircuit v tgt anc hvt hat hva⟩, ?_⟩, isOver_notLayer v⟩, isOver_cnotCopy u v huv⟩
  intro g hg; simp only [List.mem_singleton] at hg; rw [hg]
  exact IsElementaryGate.not

/-- Exact ket action of `neqCircuit`: XORs `decide (x ∘ u ≠ x ∘ v)` into `tgt`, restoring `v`
and clean ancillas `anc`. -/
theorem eval_neqCircuit_ket {w n : ℕ} (u v anc : Fin w ↪ Fin n) (tgt : Fin n)
    (huv : ∀ i j, u i ≠ v j) (hut : ∀ i, u i ≠ tgt) (hvt : ∀ i, v i ≠ tgt)
    (hat : ∀ i, anc i ≠ tgt) (hva : ∀ i j, v i ≠ anc j)
    {x : Fin n → Bool} (hanc : ∀ i, x (anc i) = false) :
    Quantum.Circuit.eval (neqCircuit u v anc tgt huv hvt hat hva) (ket x) =
      ket (Function.update x tgt (x tgt ^^ decide (x ∘ u ≠ x ∘ v))) := by
  let x1 := glue v (fun i ↦ x (v i) ^^ x (u i)) x
  let x2 := glue v (fun i ↦ !x1 (v i)) x1
  have hanc2 : ∀ i, x2 (anc i) = false := fun i ↦ by
    dsimp only [x2, x1]
    rw [glue_of_not v _ _ (fun j ↦ hva j i), glue_of_not v _ x (fun j ↦ hva j i), hanc i]
  have hcond : (∀ i, x2 (v i) = true) ↔ x ∘ u = x ∘ v := by
    constructor
    · intro h; ext i
      have hi := h i
      simp only [x2, x1, glue_apply_emb, Function.comp_apply] at hi ⊢
      cases hx : x (u i) <;> cases hv : x (v i) <;> simp [hx, hv] at hi ⊢
    · intro h i
      have hi : x (u i) = x (v i) := congrFun h i
      simp [x2, x1, glue_apply_emb, hi]
  rw [neqCircuit, Quantum.Circuit.eval_append, Quantum.Circuit.eval_append,
    Quantum.Circuit.eval_append, Quantum.Circuit.eval_append, Quantum.Circuit.eval_append,
    eval_cnotCopy_ket, eval_notLayer_ket, eval_mcxCircuit_ket v tgt anc hvt hat hva hanc2,
    Quantum.Circuit.eval_cons, Quantum.Circuit.eval_nil, eval_placeNot_ket,
    eval_notLayer_ket, eval_cnotCopy_ket]
  congr 1; ext j
  have hdec : (!((x2 tgt) ^^ decide (∀ i, x2 (v i) = true))) =
      (x tgt ^^ decide (x ∘ u ≠ x ∘ v)) := by
    have htgt : x2 tgt = x tgt := by
      dsimp only [x2, x1]
      rw [glue_of_not v _ _ hvt, glue_of_not v _ x hvt]
    rw [htgt]
    by_cases heq : x ∘ u = x ∘ v
    · have hall : ∀ i, x2 (v i) = true := hcond.mpr heq
      simp [heq, hall]
    · have hnot : ¬∀ i, x2 (v i) = true := fun h ↦ heq (hcond.mp h)
      simp [heq, hnot]
  by_cases hjt : j = tgt
  · subst hjt
    rw [glue_of_not v _ _ hvt, glue_of_not v _ _ hvt, Function.update_self, Function.update_self,
      Function.update_self]
    exact hdec
  · rw [Function.update_of_ne hjt]
    by_cases hjv : ∃ i, v i = j
    · obtain ⟨i, rfl⟩ := hjv
      rw [glue_apply_emb v, glue_apply_emb v, glue_of_not v _ _ (fun k ↦ (huv i k).symm),
        Function.update_of_ne (hvt i), Function.update_of_ne (hvt i),
        Function.update_of_ne (hut i), Function.update_of_ne (hut i)]
      dsimp only [x2, x1]
      rw [glue_of_not v _ _ (fun k ↦ (huv i k).symm), glue_of_not v _ x (fun k ↦ (huv i k).symm)]
      simp [glue_apply_emb]
    · rw [glue_of_not v _ _ (forall_not_of_not_exists hjv),
        glue_of_not v _ _ (forall_not_of_not_exists hjv),
        Function.update_of_ne hjt, Function.update_of_ne hjt]
      dsimp only [x2, x1]
      rw [glue_of_not v _ _ (forall_not_of_not_exists hjv),
        glue_of_not v _ x (forall_not_of_not_exists hjv)]

/-- Extract a De Morgan circuit computing `Cslib.majority r` of size `≤ 2 + r * (2 * (r + 2))`. -/
noncomputable def majorityDeMorganCircuit (r : ℕ) : Circuits.Circuit signature r 1 :=
  Classical.choose
    (exists_computes_size_eq_complexity (I := interpretation) (f := single (Cslib.majority r)))

/-- `majorityDeMorganCircuit r` computes `Cslib.majority r`. -/
theorem eval_majorityDeMorganCircuit (r : ℕ) (x : Fin r → Bool) :
    (majorityDeMorganCircuit r).eval interpretation x 0 = Cslib.majority r x := by
  have hspec := Classical.choose_spec
    (exists_computes_size_eq_complexity (I := interpretation) (f := single (Cslib.majority r)))
  exact congrFun (hspec.1 x) 0

/-- Size bound for `majorityDeMorganCircuit r`: at most `2 + r * (2 * (r + 2))`. -/
theorem size_majorityDeMorganCircuit_le (r : ℕ) :
    (majorityDeMorganCircuit r).size ≤ 2 + r * (2 * (r + 2)) := by
  have hspec := Classical.choose_spec
    (exists_computes_size_eq_complexity (I := interpretation) (f := single (Cslib.majority r)))
  unfold majorityDeMorganCircuit
  rw [hspec.2]
  exact complexity_threshold_le r ((r + 1) / 2)

/-- Clean-ancilla constant upper-bound comparison circuit: XORs
`decide ((BitString.equivFin w (x ∘ eIn) : ℕ) < bound)` into `tgt`, using `w` scratch wires
`eConst` and `(leCircuit w).size + 1 = 5 * w + 2` ancillas `eAnc`, with `≤ 32 * w + 7` gates. -/
noncomputable def ltConstCircuit {w n : ℕ} (bound : ℕ)
    (eIn eConst : Fin w ↪ Fin n) (tgt : Fin n) (eAnc : Fin ((leCircuit w).size + 1) ↪ Fin n)
    (hIC : ∀ i j, eIn i ≠ eConst j) (hIT : ∀ i, eIn i ≠ tgt) (hCT : ∀ i, eConst i ≠ tgt)
    (hIA : ∀ i j, eIn i ≠ eAnc j) (hCA : ∀ i j, eConst i ≠ eAnc j)
    (hTA : ∀ j, tgt ≠ eAnc j) : Quantum.Circuit n :=
  if h0 : bound = 0 then []
  else if hhi : 2 ^ w ≤ bound then [placeNot tgt]
  else
    let cBits : BitString w := (BitString.equivFin w).symm ⟨bound - 1, by omega⟩
    let eBoth : Fin (w + w) ↪ Fin n := appendEmb eIn eConst hIC
    xorConstLayer cBits eConst ++
      cleanReversible (leCircuit w) eBoth (wire1 tgt) eAnc
        (fun k _ ↦ Fin.addCases (fun i ↦ by simpa [eBoth] using hIT i)
          (fun j ↦ by simpa [eBoth] using hCT j) k)
        (fun k a ↦ Fin.addCases (fun i ↦ by simpa [eBoth] using hIA i a)
          (fun j ↦ by simpa [eBoth] using hCA j a) k)
        (fun _ a ↦ by simpa using hTA a) ++
      xorConstLayer cBits eConst

/-- Gate count bound for `ltConstCircuit`: at most `32 * w + 7` elementary gates. -/
theorem length_ltConstCircuit_le {w n : ℕ} (bound : ℕ)
    (eIn eConst : Fin w ↪ Fin n) (tgt : Fin n) (eAnc : Fin ((leCircuit w).size + 1) ↪ Fin n)
    (hIC : ∀ i j, eIn i ≠ eConst j) (hIT : ∀ i, eIn i ≠ tgt) (hCT : ∀ i, eConst i ≠ tgt)
    (hIA : ∀ i j, eIn i ≠ eAnc j) (hCA : ∀ i j, eConst i ≠ eAnc j)
    (hTA : ∀ j, tgt ≠ eAnc j) :
    (ltConstCircuit bound eIn eConst tgt eAnc hIC hIT hCT hIA hCA hTA).length ≤ 32 * w + 7 := by
  unfold ltConstCircuit
  split_ifs
  · simp
  · simp
  · simp only [List.length_append]
    have h1 := length_xorConstLayer_le ((BitString.equivFin w).symm ⟨bound - 1, by omega⟩) eConst
    have h2 := length_cleanReversible_le (leCircuit w) (appendEmb eIn eConst hIC) (wire1 tgt) eAnc
      (fun k _ ↦ Fin.addCases (fun i ↦ by simpa using hIT i) (fun j ↦ by simpa using hCT j) k)
      (fun k a ↦ Fin.addCases (fun i ↦ by simpa using hIA i a) (fun j ↦ by simpa using hCA j a) k)
      (fun _ a ↦ by simpa using hTA a)
    have hsz := size_leCircuit w
    omega

/-- Every gate in `ltConstCircuit` belongs to `ElementaryGateSet`. -/
theorem isOver_ltConstCircuit {w n : ℕ} (bound : ℕ)
    (eIn eConst : Fin w ↪ Fin n) (tgt : Fin n) (eAnc : Fin ((leCircuit w).size + 1) ↪ Fin n)
    (hIC : ∀ i j, eIn i ≠ eConst j) (hIT : ∀ i, eIn i ≠ tgt) (hCT : ∀ i, eConst i ≠ tgt)
    (hIA : ∀ i j, eIn i ≠ eAnc j) (hCA : ∀ i j, eConst i ≠ eAnc j)
    (hTA : ∀ j, tgt ≠ eAnc j) :
    (ltConstCircuit bound eIn eConst tgt eAnc hIC hIT hCT hIA hCA hTA).IsOver
      ElementaryGateSet := by
  unfold ltConstCircuit
  split_ifs
  · intro _ hg; simp at hg
  · intro g hg; simp only [List.mem_singleton] at hg; rw [hg]; exact IsElementaryGate.not
  · rw [isOver_append, isOver_append]
    exact ⟨⟨isOver_xorConstLayer _ _, isOver_cleanReversible _ _ _ _ _ _ _⟩,
      isOver_xorConstLayer _ _⟩

/-- Exact ket action of `ltConstCircuit`: XORs `decide ((equivFin w (x ∘ eIn) : ℕ) < bound)`
into `tgt`, leaving clean ancillas `eConst` and `eAnc` at `false`. -/
theorem eval_ltConstCircuit_ket {w n : ℕ} (bound : ℕ)
    (eIn eConst : Fin w ↪ Fin n) (tgt : Fin n) (eAnc : Fin ((leCircuit w).size + 1) ↪ Fin n)
    (hIC : ∀ i j, eIn i ≠ eConst j) (hIT : ∀ i, eIn i ≠ tgt) (hCT : ∀ i, eConst i ≠ tgt)
    (hIA : ∀ i j, eIn i ≠ eAnc j) (hCA : ∀ i j, eConst i ≠ eAnc j)
    (hTA : ∀ j, tgt ≠ eAnc j) {x : Fin n → Bool}
    (hconst : ∀ i, x (eConst i) = false) (hanc : ∀ i, x (eAnc i) = false) :
    Quantum.Circuit.eval
        (ltConstCircuit bound eIn eConst tgt eAnc hIC hIT hCT hIA hCA hTA) (ket x) =
      ket (Function.update x tgt
        (x tgt ^^ decide ((BitString.equivFin w (x ∘ eIn) : ℕ) < bound))) := by
  unfold ltConstCircuit
  split_ifs with h0 hhi
  · subst h0
    simp only [Nat.not_lt_zero, decide_false, Bool.xor_false, Function.update_eq_self,
      Quantum.Circuit.eval_nil]
  · have hlt : (BitString.equivFin w (x ∘ eIn) : ℕ) < bound :=
      lt_of_lt_of_le (BitString.equivFin w (x ∘ eIn)).isLt hhi
    simp only [hlt, decide_true, Bool.xor_true, Quantum.Circuit.eval_cons,
      Quantum.Circuit.eval_nil, eval_placeNot_ket]
  · set cBits : BitString w := (BitString.equivFin w).symm ⟨bound - 1, by omega⟩
    let x1 := glue eConst (fun i ↦ x (eConst i) ^^ cBits i) x
    have hx1_anc : ∀ i, x1 (eAnc i) = false := fun i ↦ by
      dsimp only [x1]
      rw [glue_of_not eConst _ x (fun j ↦ hCA j i), hanc i]
    have hx1_both : x1 ∘ appendEmb eIn eConst hIC = Fin.append (x ∘ eIn) cBits := by
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp only [Function.comp_apply, appendEmb_castAdd, Fin.append_left]
        exact glue_of_not eConst _ x fun j h ↦ hIC i j h.symm
      · simp only [Function.comp_apply, appendEmb_natAdd, Fin.append_right, x1, glue_apply_emb,
          hconst j, Bool.false_xor]
    have heval : (leCircuit w).eval interpretation (x1 ∘ appendEmb eIn eConst hIC) 0 =
        decide ((BitString.equivFin w (x ∘ eIn) : ℕ) < bound) := by
      rw [hx1_both, eval_leCircuit]
      simp only [cBits, Equiv.apply_symm_apply]
      exact decide_eq_decide.mpr
        (by change (BitString.equivFin w (x ∘ eIn) : ℕ) ≤ bound - 1 ↔ _; omega)
    rw [Quantum.Circuit.eval_append, Quantum.Circuit.eval_append, eval_xorConstLayer_ket]
    have hcr := eval_cleanReversible_ket (leCircuit w) (appendEmb eIn eConst hIC) (wire1 tgt) eAnc
      (fun k _ ↦ Fin.addCases (fun i ↦ by simpa using hIT i) (fun j ↦ by simpa using hCT j) k)
      (fun k a ↦ Fin.addCases (fun i ↦ by simpa using hIA i a) (fun j ↦ by simpa using hCA j a) k)
      (fun _ a ↦ by simpa using hTA a) hx1_anc
    rw [hcr, eval_xorConstLayer_ket]
    congr 1; ext j
    by_cases hjt : j = tgt
    · subst hjt
      rw [glue_of_not eConst _ _ hCT]
      change glue (wire1 j) _ x1 (wire1 j 0) = _
      rw [glue_apply_emb (wire1 j), heval, wire1_apply]
      dsimp only [x1]
      rw [glue_of_not eConst _ x hCT, Function.update_self]
    · rw [Function.update_of_ne hjt]
      by_cases hjc : ∃ i, eConst i = j
      · obtain ⟨i, rfl⟩ := hjc
        rw [glue_apply_emb eConst, glue_of_not (wire1 tgt) _ x1 (fun _ h ↦ hCT i h.symm)]
        simp [x1, glue_apply_emb, hconst i]
      · rw [glue_of_not eConst _ _ (forall_not_of_not_exists hjc),
          glue_of_not (wire1 tgt) _ x1 (fun _ h ↦ hjt h.symm)]
        dsimp only [x1]
        exact glue_of_not eConst _ x (forall_not_of_not_exists hjc)

/-! ### Structured oracle/subroutine call accounting (`QueryOp`) -/

/-- A structured quantum circuit operation distinguishing elementary gates (`elem`) from tagged
oracle or subroutine calls (`call`), enabling formal query-complexity accounting tied directly
to the compiled `Quantum.Circuit W`. -/
inductive QueryOp (W : ℕ) (Tag : Type*) where
  | elem (g : PlacedGate W)
  | call (tag : Tag) (C : Quantum.Circuit W)

/-- Compile a `List (QueryOp W Tag)` to its flattened `Quantum.Circuit W`. -/
@[expose] def QueryOp.toCircuit {W : ℕ} {Tag : Type*} :
    List (QueryOp W Tag) → Quantum.Circuit W
  | [] => []
  | .elem g :: rest => g :: toCircuit rest
  | .call _ C :: rest => C ++ toCircuit rest

@[simp] theorem QueryOp.toCircuit_nil {W : ℕ} {Tag : Type*} :
    QueryOp.toCircuit ([] : List (QueryOp W Tag)) = [] := rfl

@[simp] theorem QueryOp.toCircuit_cons_elem {W : ℕ} {Tag : Type*}
    (g : PlacedGate W) (rest : List (QueryOp W Tag)) :
    QueryOp.toCircuit (.elem g :: rest) = g :: QueryOp.toCircuit rest := rfl

@[simp] theorem QueryOp.toCircuit_cons_call {W : ℕ} {Tag : Type*}
    (t : Tag) (C : Quantum.Circuit W) (rest : List (QueryOp W Tag)) :
    QueryOp.toCircuit (.call t C :: rest) = C ++ QueryOp.toCircuit rest := rfl

@[simp] theorem QueryOp.toCircuit_append {W : ℕ} {Tag : Type*}
    (ops₁ ops₂ : List (QueryOp W Tag)) :
    QueryOp.toCircuit (ops₁ ++ ops₂) =
      QueryOp.toCircuit ops₁ ++ QueryOp.toCircuit ops₂ := by
  induction ops₁ with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp [QueryOp.toCircuit, ih, List.append_assoc]

@[simp] theorem QueryOp.toCircuit_flatten {W : ℕ} {Tag : Type*}
    (l : List (List (QueryOp W Tag))) :
    QueryOp.toCircuit l.flatten = (l.map QueryOp.toCircuit).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem QueryOp.toCircuit_flatMap {α : Type*} {W : ℕ} {Tag : Type*}
    (l : List α) (f : α → List (QueryOp W Tag)) :
    QueryOp.toCircuit (l.flatMap f) = l.flatMap (fun a ↦ QueryOp.toCircuit (f a)) := by
  simp [List.flatMap, QueryOp.toCircuit_flatten, List.map_map, Function.comp_def]

/-- Count the number of `.call` entries satisfying predicate `p`. -/
@[expose] def QueryOp.callCountPred {W : ℕ} {Tag : Type*}
    (p : Tag → Bool) : List (QueryOp W Tag) → ℕ
  | [] => 0
  | .elem _ :: rest => callCountPred p rest
  | .call t _ :: rest => (if p t then 1 else 0) + callCountPred p rest

/-- Count the number of `.call` entries with tag `tag`. -/
@[expose] def QueryOp.callCount {W : ℕ} {Tag : Type*} [DecidableEq Tag]
    (tag : Tag) (ops : List (QueryOp W Tag)) : ℕ :=
  QueryOp.callCountPred (fun t ↦ decide (t = tag)) ops

theorem QueryOp.callCount_eq_callCountPred {W : ℕ} {Tag : Type*} [DecidableEq Tag]
    (tag : Tag) (ops : List (QueryOp W Tag)) :
    QueryOp.callCount tag ops = QueryOp.callCountPred (fun t ↦ decide (t = tag)) ops := rfl

@[simp] theorem QueryOp.callCountPred_nil {W : ℕ} {Tag : Type*} (p : Tag → Bool) :
    QueryOp.callCountPred p ([] : List (QueryOp W Tag)) = 0 := rfl

@[simp] theorem QueryOp.callCountPred_cons_elem {W : ℕ} {Tag : Type*}
    (p : Tag → Bool) (g : PlacedGate W) (rest : List (QueryOp W Tag)) :
    QueryOp.callCountPred p (.elem g :: rest) = QueryOp.callCountPred p rest := rfl

@[simp] theorem QueryOp.callCountPred_cons_call {W : ℕ} {Tag : Type*}
    (p : Tag → Bool) (t : Tag) (C : Quantum.Circuit W) (rest : List (QueryOp W Tag)) :
    QueryOp.callCountPred p (.call t C :: rest) =
      (if p t then 1 else 0) + QueryOp.callCountPred p rest := rfl

@[simp] theorem QueryOp.callCount_nil {W : ℕ} {Tag : Type*} [DecidableEq Tag] (tag : Tag) :
    QueryOp.callCount tag ([] : List (QueryOp W Tag)) = 0 := rfl

@[simp] theorem QueryOp.callCount_cons_elem {W : ℕ} {Tag : Type*} [DecidableEq Tag]
    (tag : Tag) (g : PlacedGate W) (rest : List (QueryOp W Tag)) :
    QueryOp.callCount tag (.elem g :: rest) = QueryOp.callCount tag rest := rfl

@[simp] theorem QueryOp.callCount_cons_call {W : ℕ} {Tag : Type*} [DecidableEq Tag]
    (tag t : Tag) (C : Quantum.Circuit W) (rest : List (QueryOp W Tag)) :
    QueryOp.callCount tag (.call t C :: rest) =
      (if t = tag then 1 else 0) + QueryOp.callCount tag rest := by
  simp [QueryOp.callCount, QueryOp.callCountPred]

@[simp] theorem QueryOp.callCountPred_append {W : ℕ} {Tag : Type*} (p : Tag → Bool)
    (ops₁ ops₂ : List (QueryOp W Tag)) :
    QueryOp.callCountPred p (ops₁ ++ ops₂) =
      QueryOp.callCountPred p ops₁ + QueryOp.callCountPred p ops₂ := by
  induction ops₁ with
  | nil => simp
  | cons op rest ih =>
    cases op <;> simp [QueryOp.callCountPred, ih, Nat.add_assoc]

@[simp] theorem QueryOp.callCount_append {W : ℕ} {Tag : Type*} [DecidableEq Tag] (tag : Tag)
    (ops₁ ops₂ : List (QueryOp W Tag)) :
    QueryOp.callCount tag (ops₁ ++ ops₂) =
      QueryOp.callCount tag ops₁ + QueryOp.callCount tag ops₂ :=
  QueryOp.callCountPred_append _ ops₁ ops₂

theorem QueryOp.callCountPred_flatMap {α : Type*} {W : ℕ} {Tag : Type*}
    (p : Tag → Bool) (l : List α) (f : α → List (QueryOp W Tag)) :
    QueryOp.callCountPred p (l.flatMap f) =
      (l.map fun a ↦ QueryOp.callCountPred p (f a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [QueryOp.callCountPred_append, ih]

theorem QueryOp.callCount_flatMap {α : Type*} {W : ℕ} {Tag : Type*} [DecidableEq Tag]
    (tag : Tag) (l : List α) (f : α → List (QueryOp W Tag)) :
    QueryOp.callCount tag (l.flatMap f) = (l.map fun a ↦ QueryOp.callCount tag (f a)).sum :=
  QueryOp.callCountPred_flatMap _ l f

theorem QueryOp.callCount_add_eq_callCountPred {W : ℕ} {Tag : Type*} [DecidableEq Tag]
    {t₁ t₂ : Tag} (hne : t₁ ≠ t₂) (ops : List (QueryOp W Tag)) :
    QueryOp.callCount t₁ ops + QueryOp.callCount t₂ ops =
      QueryOp.callCountPred (fun t ↦ decide (t = t₁ ∨ t = t₂)) ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | elem g => simpa [QueryOp.callCount, QueryOp.callCountPred] using ih
    | call t C =>
      simp only [QueryOp.callCount, QueryOp.callCountPred] at ih ⊢
      by_cases h1 : t = t₁ <;> by_cases h2 : t = t₂ <;> simp_all <;> omega

/-- Every `.elem` gate in `ops` belongs to gate set `B`. -/
@[expose] def QueryOp.AllElemOver {W : ℕ} {Tag : Type*}
    (B : Set (Σ k, Gate k)) : List (QueryOp W Tag) → Prop
  | [] => True
  | .elem g :: rest => (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B ∧ AllElemOver B rest
  | .call _ _ :: rest => AllElemOver B rest

@[simp] theorem QueryOp.allElemOver_nil {W : ℕ} {Tag : Type*} (B : Set (Σ k, Gate k)) :
    QueryOp.AllElemOver B ([] : List (QueryOp W Tag)) := trivial

@[simp] theorem QueryOp.allElemOver_cons_elem {W : ℕ} {Tag : Type*} {B : Set (Σ k, Gate k)}
    (g : PlacedGate W) (rest : List (QueryOp W Tag)) :
    QueryOp.AllElemOver B (.elem g :: rest) ↔
      (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B ∧ QueryOp.AllElemOver B rest := Iff.rfl

@[simp] theorem QueryOp.allElemOver_cons_call {W : ℕ} {Tag : Type*} {B : Set (Σ k, Gate k)}
    (t : Tag) (C : Quantum.Circuit W) (rest : List (QueryOp W Tag)) :
    QueryOp.AllElemOver B (.call t C :: rest) ↔ QueryOp.AllElemOver B rest := Iff.rfl

@[simp] theorem QueryOp.allElemOver_append {W : ℕ} {Tag : Type*} {B : Set (Σ k, Gate k)}
    {ops₁ ops₂ : List (QueryOp W Tag)} :
    QueryOp.AllElemOver B (ops₁ ++ ops₂) ↔
      QueryOp.AllElemOver B ops₁ ∧ QueryOp.AllElemOver B ops₂ := by
  induction ops₁ with
  | nil => simp [QueryOp.AllElemOver]
  | cons op rest ih =>
    cases op <;> simp [QueryOp.AllElemOver, ih, and_assoc]

theorem QueryOp.allElemOver_flatMap {α : Type*} {W : ℕ} {Tag : Type*} {B : Set (Σ k, Gate k)}
    {l : List α} {f : α → List (QueryOp W Tag)} :
    QueryOp.AllElemOver B (l.flatMap f) ↔ ∀ a ∈ l, QueryOp.AllElemOver B (f a) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [QueryOp.allElemOver_append, ih]

/-- Every `.call t C` entry in `ops` satisfies specification `P t C`. -/
@[expose] def QueryOp.AllCallsSat {W : ℕ} {Tag : Type*}
    (P : Tag → Quantum.Circuit W → Prop) : List (QueryOp W Tag) → Prop
  | [] => True
  | .elem _ :: rest => AllCallsSat P rest
  | .call t C :: rest => P t C ∧ AllCallsSat P rest

@[simp] theorem QueryOp.allCallsSat_nil {W : ℕ} {Tag : Type*}
    (P : Tag → Quantum.Circuit W → Prop) :
    QueryOp.AllCallsSat P ([] : List (QueryOp W Tag)) := trivial

@[simp] theorem QueryOp.allCallsSat_cons_elem {W : ℕ} {Tag : Type*}
    {P : Tag → Quantum.Circuit W → Prop} (g : PlacedGate W) (rest : List (QueryOp W Tag)) :
    QueryOp.AllCallsSat P (.elem g :: rest) ↔ QueryOp.AllCallsSat P rest := Iff.rfl

@[simp] theorem QueryOp.allCallsSat_cons_call {W : ℕ} {Tag : Type*}
    {P : Tag → Quantum.Circuit W → Prop}
    (t : Tag) (C : Quantum.Circuit W) (rest : List (QueryOp W Tag)) :
    QueryOp.AllCallsSat P (.call t C :: rest) ↔ P t C ∧ QueryOp.AllCallsSat P rest := Iff.rfl

@[simp] theorem QueryOp.allCallsSat_append {W : ℕ} {Tag : Type*}
    {P : Tag → Quantum.Circuit W → Prop} {ops₁ ops₂ : List (QueryOp W Tag)} :
    QueryOp.AllCallsSat P (ops₁ ++ ops₂) ↔
      QueryOp.AllCallsSat P ops₁ ∧ QueryOp.AllCallsSat P ops₂ := by
  induction ops₁ with
  | nil => simp [QueryOp.AllCallsSat]
  | cons op rest ih =>
    cases op <;> simp [QueryOp.AllCallsSat, ih, and_assoc]

theorem QueryOp.allCallsSat_flatMap {α : Type*} {W : ℕ} {Tag : Type*}
    {P : Tag → Quantum.Circuit W → Prop} {l : List α} {f : α → List (QueryOp W Tag)} :
    QueryOp.AllCallsSat P (l.flatMap f) ↔ ∀ a ∈ l, QueryOp.AllCallsSat P (f a) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [QueryOp.allCallsSat_append, ih]

theorem QueryOp.allCallsSat_mono {W : ℕ} {Tag : Type*}
    {P Q : Tag → Quantum.Circuit W → Prop} (hPQ : ∀ t C, P t C → Q t C)
    {ops : List (QueryOp W Tag)} (h : QueryOp.AllCallsSat P ops) :
    QueryOp.AllCallsSat Q ops := by
  induction ops with
  | nil => trivial
  | cons op rest ih =>
    cases op with
    | elem _ => exact ih h
    | call t C => exact ⟨hPQ t C h.1, ih h.2⟩

/-- Lift an elementary circuit to `List (QueryOp W Tag)`. -/
@[expose] def QueryOp.ofElemCircuit {W : ℕ} {Tag : Type*} (C : Quantum.Circuit W) :
    List (QueryOp W Tag) :=
  C.map QueryOp.elem

@[simp] theorem QueryOp.toCircuit_ofElemCircuit {W : ℕ} {Tag : Type*} (C : Quantum.Circuit W) :
    QueryOp.toCircuit (QueryOp.ofElemCircuit C : List (QueryOp W Tag)) = C := by
  induction C with
  | nil => rfl
  | cons g rest ih =>
    simp only [QueryOp.ofElemCircuit, List.map_cons, QueryOp.toCircuit]
    rw [← QueryOp.ofElemCircuit, ih]

@[simp] theorem QueryOp.callCountPred_ofElemCircuit {W : ℕ} {Tag : Type*}
    (p : Tag → Bool) (C : Quantum.Circuit W) :
    QueryOp.callCountPred p (QueryOp.ofElemCircuit C : List (QueryOp W Tag)) = 0 := by
  induction C with
  | nil => rfl
  | cons g rest ih =>
    simp only [QueryOp.ofElemCircuit, List.map_cons, QueryOp.callCountPred]
    rw [← QueryOp.ofElemCircuit, ih]

@[simp] theorem QueryOp.callCount_ofElemCircuit {W : ℕ} {Tag : Type*} [DecidableEq Tag]
    (tag : Tag) (C : Quantum.Circuit W) :
    QueryOp.callCount tag (QueryOp.ofElemCircuit C : List (QueryOp W Tag)) = 0 :=
  QueryOp.callCountPred_ofElemCircuit _ C

theorem QueryOp.allElemOver_ofElemCircuit {W : ℕ} {Tag : Type*} {B : Set (Σ k, Gate k)}
    {C : Quantum.Circuit W} (hC : C.IsOver B) :
    QueryOp.AllElemOver B (QueryOp.ofElemCircuit C : List (QueryOp W Tag)) := by
  induction C with
  | nil => trivial
  | cons g rest ih =>
    refine ⟨hC g (by simp), ih (fun g' hg' ↦ hC g' (by simp [hg']))⟩

theorem QueryOp.allCallsSat_ofElemCircuit {W : ℕ} {Tag : Type*}
    (P : Tag → Quantum.Circuit W → Prop) (C : Quantum.Circuit W) :
    QueryOp.AllCallsSat P (QueryOp.ofElemCircuit C : List (QueryOp W Tag)) := by
  induction C with
  | nil => trivial
  | cons _ _ ih => exact ih

/-- Remap wires across a `List (QueryOp m Tag)`. -/
@[expose] def QueryOp.mapWires {m n : ℕ} {Tag : Type*} (e : Fin m ↪ Fin n) :
    List (QueryOp m Tag) → List (QueryOp n Tag)
  | [] => []
  | .elem g :: rest => .elem (g.mapWires e) :: mapWires e rest
  | .call t C :: rest => .call t (C.mapWires e) :: mapWires e rest

@[simp] theorem QueryOp.toCircuit_mapWires {m n : ℕ} {Tag : Type*} (e : Fin m ↪ Fin n)
    (ops : List (QueryOp m Tag)) :
    QueryOp.toCircuit (QueryOp.mapWires e ops) = (QueryOp.toCircuit ops).mapWires e := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | elem g => simp [QueryOp.mapWires, QueryOp.toCircuit, ih]
    | call t C =>
      simp only [QueryOp.mapWires, QueryOp.toCircuit, ih]
      rw [← mapWires_append]

@[simp] theorem QueryOp.callCountPred_mapWires {m n : ℕ} {Tag : Type*}
    (p : Tag → Bool) (e : Fin m ↪ Fin n) (ops : List (QueryOp m Tag)) :
    QueryOp.callCountPred p (QueryOp.mapWires e ops) = QueryOp.callCountPred p ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih => cases op <;> simp [QueryOp.mapWires, QueryOp.callCountPred, ih]

@[simp] theorem QueryOp.callCount_mapWires {m n : ℕ} {Tag : Type*} [DecidableEq Tag]
    (tag : Tag) (e : Fin m ↪ Fin n) (ops : List (QueryOp m Tag)) :
    QueryOp.callCount tag (QueryOp.mapWires e ops) = QueryOp.callCount tag ops :=
  QueryOp.callCountPred_mapWires _ e ops

theorem QueryOp.allElemOver_mapWires {m n : ℕ} {Tag : Type*} {B : Set (Σ k, Gate k)}
    (e : Fin m ↪ Fin n) {ops : List (QueryOp m Tag)} (h : QueryOp.AllElemOver B ops) :
    QueryOp.AllElemOver B (QueryOp.mapWires e ops) := by
  induction ops with
  | nil => trivial
  | cons op rest ih =>
    cases op with
    | elem g => exact ⟨h.1, ih h.2⟩
    | call t C => exact ih h

theorem QueryOp.allCallsSat_mapWires {m n : ℕ} {Tag : Type*}
    {P : Tag → Quantum.Circuit m → Prop} {Q : Tag → Quantum.Circuit n → Prop}
    (e : Fin m ↪ Fin n) (hPQ : ∀ t C, P t C → Q t (C.mapWires e))
    {ops : List (QueryOp m Tag)} (h : QueryOp.AllCallsSat P ops) :
    QueryOp.AllCallsSat Q (QueryOp.mapWires e ops) := by
  induction ops with
  | nil => trivial
  | cons op rest ih =>
    cases op with
    | elem g => exact ih h
    | call t C => exact ⟨hPQ t C h.1, ih h.2⟩

/-- Repeat a `List (QueryOp W Tag)` `k` times sequentially. -/
@[expose] def QueryOp.repeatOp {W : ℕ} {Tag : Type*} (k : ℕ)
    (ops : List (QueryOp W Tag)) : List (QueryOp W Tag) :=
  (List.replicate k ops).flatten

@[simp] theorem QueryOp.toCircuit_repeatOp {W : ℕ} {Tag : Type*} (k : ℕ)
    (ops : List (QueryOp W Tag)) :
    QueryOp.toCircuit (QueryOp.repeatOp k ops) =
      (List.replicate k (QueryOp.toCircuit ops)).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [QueryOp.repeatOp, List.replicate_succ, List.flatten_cons,
      QueryOp.toCircuit_append]
    rw [← QueryOp.repeatOp, ih]

@[simp] theorem QueryOp.callCountPred_repeatOp {W : ℕ} {Tag : Type*}
    (p : Tag → Bool) (k : ℕ) (ops : List (QueryOp W Tag)) :
    QueryOp.callCountPred p (QueryOp.repeatOp k ops) = k * QueryOp.callCountPred p ops := by
  induction k with
  | zero => simp [QueryOp.repeatOp]
  | succ k ih =>
    simp only [QueryOp.repeatOp, List.replicate_succ, List.flatten_cons,
      QueryOp.callCountPred_append]
    rw [← QueryOp.repeatOp, ih, Nat.succ_mul]
    omega

@[simp] theorem QueryOp.callCount_repeatOp {W : ℕ} {Tag : Type*} [DecidableEq Tag]
    (tag : Tag) (k : ℕ) (ops : List (QueryOp W Tag)) :
    QueryOp.callCount tag (QueryOp.repeatOp k ops) = k * QueryOp.callCount tag ops :=
  QueryOp.callCountPred_repeatOp _ k ops

theorem QueryOp.allElemOver_repeatOp {W : ℕ} {Tag : Type*} {B : Set (Σ k, Gate k)}
    (k : ℕ) {ops : List (QueryOp W Tag)} (h : QueryOp.AllElemOver B ops) :
    QueryOp.AllElemOver B (QueryOp.repeatOp k ops) := by
  induction k with
  | zero => simp [QueryOp.repeatOp]
  | succ k ih =>
    simp only [QueryOp.repeatOp, List.replicate_succ, List.flatten_cons,
      QueryOp.allElemOver_append] at ih ⊢
    exact ⟨h, ih⟩

theorem QueryOp.allCallsSat_repeatOp {W : ℕ} {Tag : Type*} {P : Tag → Quantum.Circuit W → Prop}
    (k : ℕ) {ops : List (QueryOp W Tag)} (h : QueryOp.AllCallsSat P ops) :
    QueryOp.AllCallsSat P (QueryOp.repeatOp k ops) := by
  induction k with
  | zero => simp [QueryOp.repeatOp]
  | succ k ih =>
    simp only [QueryOp.repeatOp, List.replicate_succ, List.flatten_cons,
      QueryOp.allCallsSat_append] at ih ⊢
    exact ⟨h, ih⟩

/-- Unitary inversion of `List (QueryOp W Tag)` with tag map `invTag`. -/
@[expose] noncomputable def QueryOp.invOp {W : ℕ} {Tag : Type*} (invTag : Tag → Tag) :
    List (QueryOp W Tag) → List (QueryOp W Tag)
  | [] => []
  | .elem g :: rest => invOp invTag rest ++ [.elem (placedGateInv g)]
  | .call t C :: rest => invOp invTag rest ++ [.call (invTag t) (circuitInv C)]

@[simp] theorem QueryOp.invOp_nil {W : ℕ} {Tag : Type*} (invTag : Tag → Tag) :
    QueryOp.invOp invTag ([] : List (QueryOp W Tag)) = [] := rfl

@[simp] theorem QueryOp.invOp_cons_elem {W : ℕ} {Tag : Type*} (invTag : Tag → Tag)
    (g : PlacedGate W) (rest : List (QueryOp W Tag)) :
    QueryOp.invOp invTag (.elem g :: rest) =
      QueryOp.invOp invTag rest ++ [.elem (placedGateInv g)] := rfl

@[simp] theorem QueryOp.invOp_cons_call {W : ℕ} {Tag : Type*} (invTag : Tag → Tag)
    (t : Tag) (C : Quantum.Circuit W) (rest : List (QueryOp W Tag)) :
    QueryOp.invOp invTag (.call t C :: rest) =
      QueryOp.invOp invTag rest ++ [.call (invTag t) (circuitInv C)] := rfl

@[simp] theorem QueryOp.toCircuit_invOp {W : ℕ} {Tag : Type*} (invTag : Tag → Tag)
    (ops : List (QueryOp W Tag)) :
    QueryOp.toCircuit (QueryOp.invOp invTag ops) = circuitInv (QueryOp.toCircuit ops) := by
  induction ops with
  | nil => simp [QueryOp.invOp, QueryOp.toCircuit]
  | cons op rest ih =>
    cases op with
    | elem g =>
      simp only [QueryOp.invOp, QueryOp.toCircuit_append, ih, QueryOp.toCircuit, circuitInv_cons]
    | call t C =>
      simp only [QueryOp.invOp, QueryOp.toCircuit_append, ih, QueryOp.toCircuit, List.append_nil,
        circuitInv_append]

theorem QueryOp.allElemOver_invOp {W : ℕ} {Tag : Type*} {B : Set (Σ k, Gate k)}
    (hB : ∀ {k} {U : Gate k}, (⟨k, U⟩ : Σ k, Gate k) ∈ B → (⟨k, U⁻¹⟩ : Σ k, Gate k) ∈ B)
    (invTag : Tag → Tag) {ops : List (QueryOp W Tag)} (h : QueryOp.AllElemOver B ops) :
    QueryOp.AllElemOver B (QueryOp.invOp invTag ops) := by
  induction ops with
  | nil => trivial
  | cons op rest ih =>
    cases op with
    | elem g =>
      simp only [QueryOp.invOp, QueryOp.allElemOver_append, QueryOp.AllElemOver]
      exact ⟨ih h.2, by simpa only [arity_placedGateInv, gate_placedGateInv] using hB h.1, trivial⟩
    | call t C =>
      simp only [QueryOp.invOp, QueryOp.allElemOver_append, QueryOp.AllElemOver]
      exact ⟨ih h, trivial⟩

theorem QueryOp.allCallsSat_invOp' {W : ℕ} {Tag : Type*}
    {P Q : Tag → Quantum.Circuit W → Prop} {invTag : Tag → Tag}
    (hPQ : ∀ t C, P t C → Q (invTag t) (circuitInv C))
    {ops : List (QueryOp W Tag)} (h : QueryOp.AllCallsSat P ops) :
    QueryOp.AllCallsSat Q (QueryOp.invOp invTag ops) := by
  induction ops with
  | nil => trivial
  | cons op rest ih =>
    cases op with
    | elem g =>
      simpa only [QueryOp.invOp, QueryOp.allCallsSat_append, QueryOp.AllCallsSat, and_true]
        using ih h
    | call t C =>
      simp only [QueryOp.invOp, QueryOp.allCallsSat_append, QueryOp.AllCallsSat]
      exact ⟨ih h.2, hPQ t C h.1, trivial⟩

theorem QueryOp.allCallsSat_invOp {W : ℕ} {Tag : Type*}
    {P : Tag → Quantum.Circuit W → Prop} {invTag : Tag → Tag}
    (hP : ∀ t C, P t C → P (invTag t) (circuitInv C))
    {ops : List (QueryOp W Tag)} (h : QueryOp.AllCallsSat P ops) :
    QueryOp.AllCallsSat P (QueryOp.invOp invTag ops) :=
  QueryOp.allCallsSat_invOp' hP h

theorem QueryOp.callCountPred_invOp {W : ℕ} {Tag : Type*}
    (p : Tag → Bool) (invTag : Tag → Tag) (ops : List (QueryOp W Tag)) :
    QueryOp.callCountPred p (QueryOp.invOp invTag ops) =
      QueryOp.callCountPred (fun t ↦ p (invTag t)) ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | elem g => simpa [QueryOp.invOp, QueryOp.callCountPred] using ih
    | call t C =>
      simp [QueryOp.invOp, QueryOp.callCountPred_append, QueryOp.callCountPred, ih]
      omega

theorem QueryOp.callCount_invOp_of_equiv {W : ℕ} {Tag : Type*} [DecidableEq Tag]
    {invTag : Tag → Tag} (t₁ t₂ : Tag) (hiff : ∀ t, invTag t = t₁ ↔ t = t₂)
    (ops : List (QueryOp W Tag)) :
    QueryOp.callCount t₁ (QueryOp.invOp invTag ops) = QueryOp.callCount t₂ ops := by
  rw [QueryOp.callCount, QueryOp.callCountPred_invOp, QueryOp.callCount]
  congr 1; ext t; simp [hiff t]

/-- Substitute every `.call t C` in `ops` by a lower-level `List (QueryOp W Tag')`. -/
@[expose] def QueryOp.bind {W : ℕ} {Tag Tag' : Type*}
    (f : Tag → Quantum.Circuit W → List (QueryOp W Tag')) :
    List (QueryOp W Tag) → List (QueryOp W Tag')
  | [] => []
  | .elem g :: rest => .elem g :: bind f rest
  | .call t C :: rest => f t C ++ bind f rest

theorem QueryOp.toCircuit_bind {W : ℕ} {Tag Tag' : Type*}
    (f : Tag → Quantum.Circuit W → List (QueryOp W Tag'))
    (hf : ∀ t C, QueryOp.toCircuit (f t C) = C) (ops : List (QueryOp W Tag)) :
    QueryOp.toCircuit (QueryOp.bind f ops) = QueryOp.toCircuit ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | elem g => simp [QueryOp.bind, QueryOp.toCircuit, ih]
    | call t C => simp [QueryOp.bind, QueryOp.toCircuit_append, hf, QueryOp.toCircuit, ih]

theorem QueryOp.allElemOver_bind {W : ℕ} {Tag Tag' : Type*} {B : Set (Σ k, Gate k)}
    (f : Tag → Quantum.Circuit W → List (QueryOp W Tag'))
    (hf : ∀ t C, QueryOp.AllElemOver B (f t C)) {ops : List (QueryOp W Tag)}
    (h : QueryOp.AllElemOver B ops) :
    QueryOp.AllElemOver B (QueryOp.bind f ops) := by
  induction ops with
  | nil => trivial
  | cons op rest ih =>
    cases op with
    | elem g => exact ⟨h.1, ih h.2⟩
    | call t C => simp [QueryOp.bind, QueryOp.allElemOver_append, hf, ih h]

theorem QueryOp.allCallsSat_bind {W : ℕ} {Tag Tag' : Type*}
    {P : Tag → Quantum.Circuit W → Prop} {Q : Tag' → Quantum.Circuit W → Prop}
    (f : Tag → Quantum.Circuit W → List (QueryOp W Tag'))
    (hf : ∀ t C, P t C → QueryOp.AllCallsSat Q (f t C)) {ops : List (QueryOp W Tag)}
    (h : QueryOp.AllCallsSat P ops) :
    QueryOp.AllCallsSat Q (QueryOp.bind f ops) := by
  induction ops with
  | nil => trivial
  | cons op rest ih =>
    cases op with
    | elem g => exact ih h
    | call t C => simp [QueryOp.bind, QueryOp.allCallsSat_append, hf t C h.1, ih h.2]

theorem QueryOp.callCountPred_bind_le {W : ℕ} {Tag Tag' : Type*}
    (f : Tag → Quantum.Circuit W → List (QueryOp W Tag'))
    (p : Tag → Bool) (p' : Tag' → Bool) (K : ℕ)
    {P : Tag → Quantum.Circuit W → Prop}
    (hfc : ∀ t C, P t C →
      (if p t then QueryOp.callCountPred p' (f t C) ≤ K
        else QueryOp.callCountPred p' (f t C) = 0))
    {ops : List (QueryOp W Tag)} (h : QueryOp.AllCallsSat P ops) :
    QueryOp.callCountPred p' (QueryOp.bind f ops) ≤ QueryOp.callCountPred p ops * K := by
  induction ops with
  | nil => simp [QueryOp.bind]
  | cons op rest ih =>
    cases op with
    | elem g => simpa [QueryOp.bind, QueryOp.callCountPred] using ih h
    | call t C =>
      simp only [QueryOp.bind, QueryOp.callCountPred_append, QueryOp.callCountPred]
      have h1 := hfc t C h.1
      have h2 := ih h.2
      cases hpt : p t <;> simp only [hpt, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> nlinarith

end Papers.arxiv_2510_02399
