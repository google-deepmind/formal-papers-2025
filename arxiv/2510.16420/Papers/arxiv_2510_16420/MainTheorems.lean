module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Husted Kjelstrøm, Andreas
   Pavlogiannis, Jaco van de Pol, "Exact Quantum Circuit Optimization is co-NQP-hard",
   arXiv:2510.16420v1, https://arxiv.org/abs/2510.16420. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Papers.arxiv_2510_16420.CliffordAffine
public import Papers.arxiv_2510_16420.ConcreteGateSets
public import Papers.arxiv_2510_16420.PureHTOFSynthesis
import Papers.arxiv_2510_16420.ReductionPolyTime
import Papers.arxiv_2510_16420.IdentityUpperBound
import CslibFrontier.Computability.Circuit.Quantum.Code
import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeFinitePrimitives
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Theorem 1 and Corollary 1

This module establishes the main results of Kjelstrøm, Pavlogiannis, and van de Pol
(`arXiv:2510.16420v1`, *"Exact Quantum Circuit Optimization is co-NQP-hard"*):

1. **Gate-set compilation (`FiniteGateSet.ImplementsHAndTOF`, `compileHTOF`)**: Any finite gate
   set `A` capable of implementing `H` and `TOF` (up to global phase, possibly using restored
   ancilla qubits) accepts a polynomial-time circuit compiler `compileHTOF : HTOFCircuit →
   CircuitDesc A` preserving well-formedness and semantic equivalence (`CircuitEquiv` up to unused
   ancilla wires).
2. **Concrete gate sets (`htofFiniteGateSet`, `cliffordTFiniteGateSet`)**: Explicit realizations
   of both `{H, TOF}` and Clifford+T (`{S, H, CX, T}`, with an exact 24-gate Toffoli
   decomposition) implementing `H` and `TOF` and admitting exact dyadic presentations over
   `ℤ[1/2, e^{iπ/4}]`.
3. **Theorem 1 (`theorem_1_promiseIsIdentity_coNQPHard`,
   `theorem_1_promiseIsIdentity_coNQPComplete`)**:
   For any finite gate set `A` implementing `H` and `TOF`, the promise identity-testing problem
   `PromiseIsIdentity A` (distinguishing exact identity circuits from circuits that generate both
   superposition and non-affine measurement correlations) is `co-NQP`-hard; when `A` is exact
   dyadic, it is `co-NQP`-complete.
4. **Corollary 1 (`corollary_1_*`)**: For any finite input gate set `A` implementing `H` and `TOF`
   and any target gate set `B`, exact optimization of count or depth of all gates, non-identity
   gates, non-Clifford gates, superposition-generating gates, or entanglement-generating gates is
   `co-NQP`-hard (including concrete instantiations to `T`/`H`/`CX` over Clifford+T, `H`/`TOF`
   over `{H, TOF}`, and total gate count/depth).
-/

public section

namespace Papers.arxiv_2510_16420

open Cslib.Complexity Cslib.Logic.PL Cslib.Quantum Turing.MultiTapeTM
open scoped BigOperators Matrix

/-! ### Section 1: Gate-Set Compilation from Pure `{H, TOF}` -/

/-- A finite gate set `A` implements `H` and `TOF` when it has well-formed constant-size
circuits over `A` semantically equivalent (up to global phase) to `Gate.hadamard ⊗ I_{hAnc}` on
`1 + hAnc` qubits and `Gate.toffoli ⊗ I_{tofAnc}` on `3 + tofAnc` qubits (with `hAnc = tofAnc = 0`
for ancilla-free implementations). -/
structure FiniteGateSet.ImplementsHAndTOF (A : FiniteGateSet) where
  /-- Number of ancilla qubits used by `hGadget` (`0` for ancilla-free implementations). -/
  hAnc : ℕ := 0
  /-- Constant-size `(1 + hAnc)`-qubit gadget over `A` implementing Hadamard. -/
  hGadget : List (PlacedGateDesc A)
  /-- Well-formedness of `hGadget` on `1 + hAnc` qubits. -/
  hGadget_wf : (CircuitDesc.mk (1 + hAnc) hGadget).WellFormed
  /-- Semantic equivalence of `hGadget` to `Gate.hadamard ⊗ I_{hAnc}` up to global phase. -/
  hGadget_equiv : CircuitEquiv (CircuitDesc.mk (1 + hAnc) hGadget).toCircuit
    [⟨1, Gate.hadamard, ⟨Fin.castAdd hAnc, Fin.castAdd_injective 1 hAnc⟩⟩]
  /-- Number of ancilla qubits used by `tofGadget` (`0` for ancilla-free implementations). -/
  tofAnc : ℕ := 0
  /-- Constant-size `(3 + tofAnc)`-qubit gadget over `A` implementing Toffoli. -/
  tofGadget : List (PlacedGateDesc A)
  /-- Well-formedness of `tofGadget` on `3 + tofAnc` qubits. -/
  tofGadget_wf : (CircuitDesc.mk (3 + tofAnc) tofGadget).WellFormed
  /-- Semantic equivalence of `tofGadget` to `Gate.toffoli ⊗ I_{tofAnc}` up to global phase. -/
  tofGadget_equiv : CircuitEquiv (CircuitDesc.mk (3 + tofAnc) tofGadget).toCircuit
    [⟨3, Gate.toffoli, ⟨Fin.castAdd tofAnc, Fin.castAdd_injective 3 tofAnc⟩⟩]

/-- Shared ancilla register width `max hAnc tofAnc` appended by `compileHTOF`. -/
@[expose] def FiniteGateSet.ImplementsHAndTOF.ancWidth {A : FiniteGateSet}
    (hA : A.ImplementsHAndTOF) : ℕ :=
  max hA.hAnc hA.tofAnc

/-- Remap wire indices of a syntactic gate placement through `wireMap`. -/
@[expose] def remapPlacedGateDesc {A : FiniteGateSet} (wireMap : List ℕ)
    (g : PlacedGateDesc A) : PlacedGateDesc A :=
  ⟨g.idx, g.wires.map fun i => wireMap.getD i 0⟩

/-- Compile a single `HTOFGate` over a `base`-qubit register into a gate list over `A` using the
constant-size gadgets in `hA` and ancilla wires `base, base + 1, ...`. -/
@[expose] def compileHTOFGate (A : FiniteGateSet) (hA : A.ImplementsHAndTOF) (base : ℕ) :
    HTOFGate → List (PlacedGateDesc A)
  | .h t => hA.hGadget.map (remapPlacedGateDesc (t :: (List.range hA.hAnc).map (base + ·)))
  | .tof c₁ c₂ t =>
    hA.tofGadget.map (remapPlacedGateDesc ([c₁, c₂, t] ++ (List.range hA.tofAnc).map (base + ·)))

/-- Compile a pure `{H, TOF}` circuit into a `CircuitDesc A` over any finite gate set `A`
implementing `H` and `TOF`. -/
@[expose] def compileHTOF (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (C : HTOFCircuit) : CircuitDesc A :=
  ⟨C.width + hA.ancWidth, C.gates.flatMap (compileHTOFGate A hA C.width)⟩

private theorem remapPlacedGateDesc_wellFormed {A : FiniteGateSet} {m W : ℕ}
    {wireMap : List ℕ} (e : Fin m ↪ Fin W)
    (he : ∀ i : Fin m, wireMap.getD i.1 0 = (e i).1)
    {g : PlacedGateDesc A} (hg : g.WellFormed m) :
    (remapPlacedGateDesc wireMap g).WellFormed W := by
  obtain ⟨hlen, hnodup, hlt⟩ := hg
  refine ⟨by simp [remapPlacedGateDesc, hlen], ?_, ?_⟩
  · simp only [remapPlacedGateDesc]
    rw [List.nodup_map_iff_inj_on hnodup]
    intro a ha b hb hab
    have ha' : a < m := hlt a ha
    have hb' : b < m := hlt b hb
    have h1 := he ⟨a, ha'⟩
    have h2 := he ⟨b, hb'⟩
    rw [h1, h2] at hab
    exact congrArg Fin.val (e.injective (Fin.ext hab))
  · intro w hw
    simp only [remapPlacedGateDesc, List.mem_map] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    rw [he ⟨i, hlt i hi⟩]
    exact (e ⟨i, hlt i hi⟩).isLt

private theorem remap_toCircuit_eq_mapWires {A : FiniteGateSet} {m W : ℕ}
    {wireMap : List ℕ} (e : Fin m ↪ Fin W)
    (he : ∀ i : Fin m, wireMap.getD i.1 0 = (e i).1)
    (gs : List (PlacedGateDesc A)) (hwf : (CircuitDesc.mk m gs).WellFormed) :
    (CircuitDesc.mk W (gs.map (remapPlacedGateDesc wireMap))).toCircuit =
      ((CircuitDesc.mk m gs).toCircuit).mapWires e := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg : g.WellFormed m := hwf g (List.mem_cons_self ..)
    have hgs : (CircuitDesc.mk m gs).WellFormed :=
      fun g' hg' => hwf g' (List.mem_cons_of_mem _ hg')
    have hg' : (remapPlacedGateDesc wireMap g).WellFormed W :=
      remapPlacedGateDesc_wellFormed e he hg
    simp only [CircuitDesc.toCircuit_def, List.map_cons, List.filterMap_cons]
    classical
    have h1 : PlacedGateDesc.toPlacedGate? m g = some ⟨A.arity g.idx, A.gate g.idx,
        ⟨fun q => ⟨g.wires[q.1]'(by have := hg.1; omega), hg.2.2 _ (List.getElem_mem _)⟩,
         fun a b hab => by
           have hval : g.wires[a.1]'(by have := hg.1; omega) =
               g.wires[b.1]'(by have := hg.1; omega) := congrArg Fin.val hab
           have hfin := (List.nodup_iff_injective_getElem.mp hg.2.1)
             (a₁ := ⟨a.1, by have := hg.1; omega⟩) (a₂ := ⟨b.1, by have := hg.1; omega⟩) hval
           exact Fin.ext (congrArg (Fin.val : Fin g.wires.length → ℕ) hfin)⟩⟩ := by
      rw [PlacedGateDesc.toPlacedGate?_def]; simp only [hg, ↓reduceDIte]
    have h2 : PlacedGateDesc.toPlacedGate? W (remapPlacedGateDesc wireMap g) =
        some ⟨A.arity (remapPlacedGateDesc wireMap g).idx,
          A.gate (remapPlacedGateDesc wireMap g).idx,
          ⟨fun q => ⟨(remapPlacedGateDesc wireMap g).wires[q.1]'(by have := hg'.1; omega),
              hg'.2.2 _ (List.getElem_mem _)⟩,
           fun a b hab => by
             have hval := congrArg Fin.val hab
             have hfin := (List.nodup_iff_injective_getElem.mp hg'.2.1)
               (a₁ := ⟨a.1, by have := hg'.1; omega⟩)
               (a₂ := ⟨b.1, by have := hg'.1; omega⟩) hval
             exact Fin.ext (congrArg
               (Fin.val : Fin (remapPlacedGateDesc wireMap g).wires.length → ℕ) hfin)⟩⟩ := by
      rw [PlacedGateDesc.toPlacedGate?_def, dite_eq_left hg']
    rw [h1, h2]
    change _ :: (CircuitDesc.mk W (gs.map (remapPlacedGateDesc wireMap))).toCircuit =
      _ :: ((CircuitDesc.mk m gs).toCircuit).mapWires e
    rw [ih hgs]
    congr 1
    simp only [PlacedGate.mapWires]
    change PlacedGate.mk (A.arity g.idx) (A.gate g.idx) _ =
      PlacedGate.mk (A.arity g.idx) (A.gate g.idx) _
    congr 1
    ext q
    have hq : q.1 < A.arity g.idx := q.2
    simp only [remapPlacedGateDesc, List.getElem_map]
    exact he ⟨g.wires[q.1]'(by have := hg.1; omega), hg.2.2 _ (List.getElem_mem _)⟩

private noncomputable def hEmb (W anc t : ℕ) {hAnc : ℕ} (ht : t < W) (hanc : hAnc ≤ anc) :
    Fin (1 + hAnc) ↪ Fin (W + anc) where
  toFun i := if h : i.1 < 1 then ⟨t, by omega⟩
    else ⟨W + (i.1 - 1), by have := i.isLt; omega⟩
  inj' a b hab := by
    by_cases ha : a.1 < 1 <;> by_cases hb : b.1 < 1
    · exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceDIte, Fin.ext_iff] at hab; omega
    · simp only [ha, hb, ↓reduceDIte, Fin.ext_iff] at hab; omega
    · simp only [ha, hb, ↓reduceDIte, Fin.ext_iff] at hab
      exact Fin.ext (by omega)

private theorem hEmb_wireMap {W anc t hAnc : ℕ} (ht : t < W) (hanc : hAnc ≤ anc)
    (i : Fin (1 + hAnc)) :
    (t :: (List.range hAnc).map (W + ·)).getD i.1 0 = (hEmb W anc t ht hanc i).1 := by
  rcases i with ⟨k, hk⟩
  cases k with
  | zero => simp [hEmb]
  | succ k =>
    have hklt : k < hAnc := by omega
    simp [hEmb, List.getD_eq_getElem?_getD, hklt]

private noncomputable def tofEmb (W anc c₁ c₂ t : ℕ) {tofAnc : ℕ}
    (h1 : c₁ < W) (h2 : c₂ < W) (h3 : t < W)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ t) (h23 : c₂ ≠ t) (hanc : tofAnc ≤ anc) :
    Fin (3 + tofAnc) ↪ Fin (W + anc) where
  toFun i :=
    if h0 : i.1 = 0 then ⟨c₁, by omega⟩
    else if h1' : i.1 = 1 then ⟨c₂, by omega⟩
    else if h2' : i.1 = 2 then ⟨t, by omega⟩
    else ⟨W + (i.1 - 3), by have := i.isLt; omega⟩
  inj' a b hab := by
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    simp only [Fin.ext_iff] at hab ⊢
    split_ifs at hab <;> dsimp only at hab <;> omega

private theorem tofEmb_wireMap {W anc c₁ c₂ t tofAnc : ℕ}
    (h1 : c₁ < W) (h2 : c₂ < W) (h3 : t < W)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ t) (h23 : c₂ ≠ t) (hanc : tofAnc ≤ anc)
    (i : Fin (3 + tofAnc)) :
    ([c₁, c₂, t] ++ (List.range tofAnc).map (W + ·)).getD i.1 0 =
      (tofEmb W anc c₁ c₂ t h1 h2 h3 h12 h13 h23 hanc i).1 := by
  rcases i with ⟨k, hk⟩
  rcases k with _ | _ | _ | k
  · simp [tofEmb]
  · simp [tofEmb]
  · simp [tofEmb]
  · have hklt : k < tofAnc := by omega
    simp [tofEmb, List.getD_eq_getElem?_getD, hklt]

theorem compileHTOF_wellFormed (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    {C : HTOFCircuit} (hC : C.WellFormed) : (compileHTOF A hA C).WellFormed := by
  intro d hd
  simp only [compileHTOF, List.mem_flatMap] at hd
  obtain ⟨g, hg_mem, hd_mem⟩ := hd
  have hgw := hC g hg_mem
  cases g with
  | h t =>
    simp only [compileHTOFGate, List.mem_map] at hd_mem
    obtain ⟨g0, hg0, rfl⟩ := hd_mem
    exact remapPlacedGateDesc_wellFormed
      (hEmb C.width hA.ancWidth t hgw (le_max_left _ _))
      (hEmb_wireMap hgw (le_max_left _ _)) (hA.hGadget_wf g0 hg0)
  | tof c₁ c₂ t =>
    simp only [compileHTOFGate, List.mem_map] at hd_mem
    obtain ⟨g0, hg0, rfl⟩ := hd_mem
    obtain ⟨h1, h2, h3, h12, h13, h23⟩ := hgw
    exact remapPlacedGateDesc_wellFormed
      (tofEmb C.width hA.ancWidth c₁ c₂ t h1 h2 h3 h12 h13 h23 (le_max_right _ _))
      (tofEmb_wireMap h1 h2 h3 h12 h13 h23 (le_max_right _ _)) (hA.tofGadget_wf g0 hg0)

theorem compileHTOF_circuitEquiv (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    {C : HTOFCircuit} (hC : C.WellFormed) :
    CircuitEquiv (compileHTOF A hA C).toCircuit
      (C.toCircuit.mapWires
        ⟨Fin.castAdd hA.ancWidth, Fin.castAdd_injective C.width hA.ancWidth⟩) := by
  rcases C with ⟨W, gs⟩
  rw [HTOFCircuit.wellFormed_iff] at hC
  let eAnc : Fin W ↪ Fin (W + hA.ancWidth) :=
    ⟨Fin.castAdd hA.ancWidth, Fin.castAdd_injective W hA.ancWidth⟩
  induction gs with
  | nil => exact CircuitEquiv.refl []
  | cons g gs ih =>
    have hg : g.WellFormed W := hC g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.WellFormed W := fun g' hg' => hC g' (List.mem_cons_of_mem _ hg')
    have hstep : CircuitEquiv
        (CircuitDesc.mk (W + hA.ancWidth) (compileHTOFGate A hA W g)).toCircuit
        ((Circuit.ofCodes W [g.toGateCode]).mapWires eAnc) := by
      cases g with
      | h t =>
        rw [HTOFGate.wellFormed_h] at hg
        let e : Fin 1 ↪ Fin W := ⟨![⟨t, hg⟩], fun a b _ => Subsingleton.elim a b⟩
        have he_apply : ∀ i : Fin 1, e i = ⟨t, hg⟩ := fun i => by fin_cases i; rfl
        let eH := hEmb W hA.ancWidth t hg (le_max_left _ _)
        have hmap := remap_toCircuit_eq_mapWires
          (wireMap := t :: (List.range hA.hAnc).map (W + ·)) eH
          (hEmb_wireMap hg (le_max_left _ _)) hA.hGadget hA.hGadget_wf
        have heq_code : CircuitEquiv
            (Circuit.mapWires e ([⟨1, Gate.hadamard, Function.Embedding.refl _⟩] : Circuit 1))
            (Circuit.ofCodes W [(HTOFGate.h t).toGateCode]) := by
          apply CircuitEquiv.of_matrix_eq
          apply Subtype.ext; ext y x
          rw [← Circuit.eval_ket_apply, ← Circuit.eval_ket_apply]
          obtain ⟨gH, hgH⟩ : ∃ gH, GateCode.toPlacedGate? W (true, t, []) = some gH :=
            Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨hg, rfl⟩)
          have hrhs : Circuit.eval (Circuit.ofCodes W [(HTOFGate.h t).toGateCode]) (ket x) =
              gH.eval (ket x) := by
            simp [HTOFGate.toGateCode_h, Circuit.ofCodes, hgH, Circuit.eval, PlacedGate.eval]
          rw [hrhs, GateCode.eval_toPlacedGate_hadamard_ket hgH hg]
          simp only [Circuit.mapWires, List.map_cons, List.map_nil, PlacedGate.mapWires,
            Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval_ket_apply, PlacedGate.matrix_apply,
            Gate.hadamard_apply, Function.comp_apply, Function.Embedding.trans_apply,
            Function.Embedding.refl_apply, Fintype.sum_bool, WithLp.ofLp_add, WithLp.ofLp_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply, Bool.and_false, Bool.and_true,
            Bool.false_eq_true, ↓reduceIte, one_mul, he_apply]
          set qt : Fin W := ⟨t, hg⟩
          have hout : (∀ j : Fin W, (¬ ∃ _ : Fin 1, qt = j) → y j = x j) ↔
              (∀ j : Fin W, j ≠ qt → y j = x j) :=
            ⟨fun h1 j hj => h1 j fun ⟨_, hi⟩ => hj hi.symm,
             fun h1 j hj => h1 j fun hEq => hj ⟨0, hEq.symm⟩⟩
          rw [if_congr hout rfl rfl]
          by_cases h1 : ∀ j : Fin W, j ≠ qt → y j = x j
          · rw [ite_eq_left h1]
            have hyb (b : Bool) : (y = Function.update x qt b) ↔ y qt = b :=
              ⟨fun hEq => by rw [hEq, Function.update_self], fun hb => funext fun j => by
                by_cases hj : j = qt
                · subst hj; simpa [Function.update_self] using hb
                · rw [Function.update_of_ne hj]; exact h1 j hj⟩
            cases hy : y qt <;> simp [hyb, hy]
          · rw [ite_eq_right h1]
            have hne (b : Bool) : y ≠ Function.update x qt b := fun hEq => h1 fun j hj => by
              rw [hEq, Function.update_of_ne hj]
            simp [hne false, hne true]
        have heq_wires : Circuit.mapWires eH
              ([⟨1, Gate.hadamard, ⟨Fin.castAdd hA.hAnc, Fin.castAdd_injective 1 hA.hAnc⟩⟩] :
                Circuit (1 + hA.hAnc)) =
            Circuit.mapWires eAnc
              (Circuit.mapWires e
                ([⟨1, Gate.hadamard, Function.Embedding.refl _⟩] : Circuit 1)) := by
          simp only [Circuit.mapWires, List.map_cons, List.map_nil, PlacedGate.mapWires]
          congr 1; congr 1
          ext i; fin_cases i; rfl
        rw [compileHTOFGate, hmap]
        refine (CircuitEquiv.mapWires eH hA.hGadget_equiv).trans ?_
        rw [heq_wires]
        exact CircuitEquiv.mapWires eAnc heq_code
      | tof c₁ c₂ t =>
        obtain ⟨h1, h2, h3, h12, h13, h23⟩ := hg
        let e : Fin 3 ↪ Fin W :=
          ⟨![⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨t, h3⟩], fun a b hab => by
            fin_cases a <;> fin_cases b <;> first | rfl | (simp [Fin.ext_iff] at hab; omega)⟩
        have he0 : e 0 = ⟨c₁, h1⟩ := rfl
        have he1 : e 1 = ⟨c₂, h2⟩ := rfl
        have he2 : e 2 = ⟨t, h3⟩ := rfl
        let eT := tofEmb W hA.ancWidth c₁ c₂ t h1 h2 h3 h12 h13 h23 (le_max_right _ _)
        have hmap := remap_toCircuit_eq_mapWires
          (wireMap := [c₁, c₂, t] ++ (List.range hA.tofAnc).map (W + ·)) eT
          (tofEmb_wireMap h1 h2 h3 h12 h13 h23 (le_max_right _ _)) hA.tofGadget hA.tofGadget_wf
        have heq_code : CircuitEquiv
            (Circuit.mapWires e ([⟨3, Gate.toffoli, Function.Embedding.refl _⟩] : Circuit 3))
            (Circuit.ofCodes W [(HTOFGate.tof c₁ c₂ t).toGateCode]) := by
          apply CircuitEquiv.of_matrix_eq
          apply Subtype.ext; ext y x
          rw [← Circuit.eval_ket_apply, ← Circuit.eval_ket_apply]
          have hcl : GateCode.IsClassical W [(HTOFGate.tof c₁ c₂ t).toGateCode] :=
            HTOFGate.WellFormed.isClassical_tof ⟨h1, h2, h3, h12, h13, h23⟩
          rw [Circuit.eval_ofCodes_ket hcl]
          have hlhs : Circuit.eval
              (Circuit.mapWires e ([⟨3, Gate.toffoli, Function.Embedding.refl _⟩] : Circuit 3))
              (ket x) =
              ket (Function.update x ⟨t, h3⟩ (x ⟨t, h3⟩ ^^ (x ⟨c₁, h1⟩ && x ⟨c₂, h2⟩))) := by
            simp only [Circuit.mapWires, List.map_cons, List.map_nil, PlacedGate.mapWires,
              Circuit.eval_cons, Circuit.eval_nil]
            have h := PlacedGate.eval_ofPerm_ket_of_update
              (σ := (show Function.Involutive
                (fun z : Fin 3 → Bool => Function.update z 2 (z 2 ^^ (z 0 && z 1))) from
                fun z => by funext i; fin_cases i <;> simp [Function.update]).toPerm _)
              ((Function.Embedding.refl (Fin 3)).trans e) (2 : Fin 3)
              (fun z => z 2 ^^ (z 0 && z 1)) (fun _ => rfl) x
            simpa [Gate.toffoli, Gate.ofInvolutive, Function.Embedding.trans_apply,
              Function.Embedding.refl_apply, he0, he1, he2] using h
          rw [hlhs]
          have hrun : GateCode.classicalRun [(HTOFGate.tof c₁ c₂ t).toGateCode] x =
              Function.update x ⟨t, h3⟩ (x ⟨t, h3⟩ ^^ (x ⟨c₁, h1⟩ && x ⟨c₂, h2⟩)) := by
            refine funext_readBit fun q => ?_
            rw [HTOFGate.toGateCode_tof, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
              GateCode.readBit_classicalStep]
            by_cases hqt : q = t
            · subst hqt
              simp [GateCode.target, GateCode.controls, h3, readBit_of_lt _ h1, readBit_of_lt _ h2,
                readBit_of_lt _ h3]
            · by_cases hqW : q < W
              · simp [GateCode.target, hqt, readBit_of_lt _ hqW]
              · simp [GateCode.target, hqt, readBit_of_le _ (not_lt.mp hqW)]
          rw [hrun]
        have heq_wires : Circuit.mapWires eT
              ([⟨3, Gate.toffoli, ⟨Fin.castAdd hA.tofAnc, Fin.castAdd_injective 3 hA.tofAnc⟩⟩] :
                Circuit (3 + hA.tofAnc)) =
            Circuit.mapWires eAnc
              (Circuit.mapWires e
                ([⟨3, Gate.toffoli, Function.Embedding.refl _⟩] : Circuit 3)) := by
          simp only [Circuit.mapWires, List.map_cons, List.map_nil, PlacedGate.mapWires]
          congr 1; congr 1
          ext i; fin_cases i <;> rfl
        rw [compileHTOFGate, hmap]
        refine (CircuitEquiv.mapWires eT hA.tofGadget_equiv).trans ?_
        rw [heq_wires]
        exact CircuitEquiv.mapWires eAnc heq_code
    have hhead_append :
        (CircuitDesc.mk (W + hA.ancWidth)
          ((g :: gs).flatMap (compileHTOFGate A hA W))).toCircuit =
        (CircuitDesc.mk (W + hA.ancWidth) (compileHTOFGate A hA W g)).toCircuit ++
          (CircuitDesc.mk (W + hA.ancWidth)
            (gs.flatMap (compileHTOFGate A hA W))).toCircuit := by
      simp [CircuitDesc.toCircuit_def, List.flatMap_cons, List.filterMap_append]
    have hrhs_append : ((HTOFCircuit.mk W (g :: gs)).toCircuit).mapWires eAnc =
        ((Circuit.ofCodes W [g.toGateCode]).mapWires eAnc) ++
          ((HTOFCircuit.mk W gs).toCircuit.mapWires eAnc) := by
      rw [HTOFCircuit.toCircuit_def]
      change Circuit.mapWires eAnc
          (Circuit.ofCodes W ([g.toGateCode] ++ gs.map HTOFGate.toGateCode)) = _
      rw [Circuit.ofCodes_append, HTOFCircuit.toCircuit_def]
      simp [Circuit.mapWires]
    have ih' := ih hgs
    dsimp only [compileHTOF] at ih' ⊢
    rw [hhead_append, hrhs_append]
    exact CircuitEquiv.append hstep ih'

private theorem poly_of_encOut_eq' {α β β' : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encB' : β' ↪ List Bool}
    {f : α → β} {g : α → β'} (h : ∀ a, encB (f a) = encB' (g a))
    (hg : ComputableInPolyTime g encA encB') : ComputableInPolyTime f encA encB := by
  obtain ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩ := hg
  exact ⟨t, s, ht, hs, k, S, hfin, tm, fun a => by rw [h a]; exact htm a⟩

private theorem poly_placedGateDesc_mk (A : FiniteGateSet) {γ : Type} {encIn : γ ↪ List Bool}
    {idx : γ → A.Index} {wires : γ → List ℕ}
    (hidx : ComputableInPolyTime idx encIn A.encIndex)
    (hwires : ComputableInPolyTime wires encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => PlacedGateDesc.mk (A := A) (idx x) (wires x))
      encIn (encPlacedGateDesc A) :=
  poly_of_encOut_eq' (g := fun x => (idx x, wires x))
    (encB' := encPair A.encIndex (encList encUnary)) (fun _ => rfl) (hidx.prod hwires)

private theorem poly_circuitDesc_mk (A : FiniteGateSet) {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → ℕ} {gs : γ → List (PlacedGateDesc A)}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hgs : ComputableInPolyTime gs encIn (encList (encPlacedGateDesc A))) :
    ComputableInPolyTime (fun x => CircuitDesc.mk (A := A) (w x) (gs x))
      encIn (encCircuitDesc A) :=
  poly_of_encOut_eq' (g := fun x => (w x, gs x))
    (encB' := encPair encUnary (encList (encPlacedGateDesc A))) (fun _ => rfl) (hw.prod hgs)

private theorem poly_remap_const_list (A : FiniteGateSet) {γ : Type} {encIn : γ ↪ List Bool}
    (gs : List (PlacedGateDesc A)) {wireMap : γ → List ℕ}
    (hw : ComputableInPolyTime wireMap encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => gs.map (remapPlacedGateDesc (wireMap x)))
      encIn (encList (encPlacedGateDesc A)) := by
  have hsingle (g : PlacedGateDesc A) :
      ComputableInPolyTime (fun x => remapPlacedGateDesc (wireMap x) g)
        encIn (encPlacedGateDesc A) := by
    have hmapW : ∀ (ws : List ℕ),
        ComputableInPolyTime (fun x => ws.map fun i => (wireMap x).getD i 0)
          encIn (encList encUnary) := by
      intro ws
      induction ws with
      | nil => exact ComputableInPolyTime.const []
      | cons w ws ih =>
        have hhd : ComputableInPolyTime (fun x => (wireMap x).getD w 0) encIn encUnary :=
          ComputableInPolyTime.listGetDWithInput hw (ComputableInPolyTime.const w) 0
        exact ComputableInPolyTime.cons' hhd ih
    exact poly_placedGateDesc_mk A (ComputableInPolyTime.const g.idx) (hmapW g.wires)
  induction gs with
  | nil => exact ComputableInPolyTime.const []
  | cons g gs ih =>
    simp only [List.map_cons]
    exact ComputableInPolyTime.cons' (hsingle g) ih

private theorem poly_range_shift {γ : Type} {encIn : γ ↪ List Bool}
    {base : γ → ℕ} (hbase : ComputableInPolyTime base encIn encUnary) (k offset : ℕ) :
    ComputableInPolyTime (fun x => (List.range k).map fun j => base x + (offset + j))
      encIn (encList encUnary) := by
  induction k generalizing offset with
  | zero => exact ComputableInPolyTime.const []
  | succ k ih =>
    have hhd : ComputableInPolyTime (fun x => base x + offset) encIn encUnary :=
      ComputableInPolyTime.unary_add' hbase (ComputableInPolyTime.const offset)
    have htl := ih (offset + 1)
    have hcons := ComputableInPolyTime.cons' hhd htl
    have heq : (fun x => (base x + offset) ::
          (List.range k).map fun j => base x + (offset + 1 + j)) =
        (fun x => (List.range (k + 1)).map fun j => base x + (offset + j)) := by
      funext x
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      dsimp only [Function.comp_apply]
      omega
    rwa [heq] at hcons

theorem computableInPolyTime_compileHTOF (A : FiniteGateSet) (hA : A.ImplementsHAndTOF) :
    ComputableInPolyTime (compileHTOF A hA) HTOFCircuit.enc (encCircuitDesc A) := by
  let encP := encPair HTOFCircuit.enc HTOFGate.enc
  have hcprod : ComputableInPolyTime (fun C : HTOFCircuit => (C.width, C.gates))
      HTOFCircuit.enc (encPair encUnary (encList HTOFGate.enc)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hbase : ComputableInPolyTime (fun p : HTOFCircuit × HTOFGate => p.1.width)
      encP encUnary :=
    hcprod.fst'.comp (ComputableInPolyTime.fst HTOFCircuit.enc HTOFGate.enc)
  have hprod : ComputableInPolyTime (fun p : HTOFCircuit × HTOFGate => p.2.toProd) encP
      (encPair encBool (encPair encUnary (encPair encUnary encUnary))) :=
    (ComputableInPolyTime.of_eq fun _ => rfl).comp
      (ComputableInPolyTime.snd HTOFCircuit.enc HTOFGate.enc)
  have hisH : ComputableInPolyTime (fun p => p.2.toProd.1) encP encBool := hprod.fst'
  have hc1 : ComputableInPolyTime (fun p => p.2.toProd.2.1) encP encUnary := hprod.snd'.fst'
  have hc2 : ComputableInPolyTime (fun p => p.2.toProd.2.2.1) encP encUnary := hprod.snd'.snd'.fst'
  have ht : ComputableInPolyTime (fun p => p.2.toProd.2.2.2) encP encUnary := hprod.snd'.snd'.snd'
  have hnil : ComputableInPolyTime (fun _ : HTOFCircuit × HTOFGate => ([] : List ℕ))
      encP (encList encUnary) := ComputableInPolyTime.const []
  have hrH : ComputableInPolyTime
      (fun p : HTOFCircuit × HTOFGate => (List.range hA.hAnc).map (p.1.width + ·))
      encP (encList encUnary) := by
    simpa using poly_range_shift hbase hA.hAnc 0
  have hrT : ComputableInPolyTime
      (fun p : HTOFCircuit × HTOFGate => (List.range hA.tofAnc).map (p.1.width + ·))
      encP (encList encUnary) := by
    simpa using poly_range_shift hbase hA.tofAnc 0
  have hmapH : ComputableInPolyTime
      (fun p : HTOFCircuit × HTOFGate =>
        p.2.toProd.2.2.2 :: (List.range hA.hAnc).map (p.1.width + ·))
      encP (encList encUnary) :=
    ComputableInPolyTime.cons' ht hrH
  have hmapT : ComputableInPolyTime
      (fun p : HTOFCircuit × HTOFGate =>
        [p.2.toProd.2.1, p.2.toProd.2.2.1, p.2.toProd.2.2.2] ++
          (List.range hA.tofAnc).map (p.1.width + ·))
      encP (encList encUnary) :=
    ComputableInPolyTime.cons' hc1
      (ComputableInPolyTime.cons' hc2 (ComputableInPolyTime.cons' ht hrT))
  have hbrH := poly_remap_const_list A hA.hGadget hmapH
  have hbrT := poly_remap_const_list A hA.tofGadget hmapT
  have hite := hisH.ite hbrH hbrT
  have hgate : ComputableInPolyTime
      (fun p : HTOFCircuit × HTOFGate => compileHTOFGate A hA p.1.width p.2)
      encP (encList (encPlacedGateDesc A)) := by
    have heq : (fun p : HTOFCircuit × HTOFGate => if p.2.toProd.1 = true then
          hA.hGadget.map (remapPlacedGateDesc
            (p.2.toProd.2.2.2 :: (List.range hA.hAnc).map (p.1.width + ·)))
        else hA.tofGadget.map (remapPlacedGateDesc
          ([p.2.toProd.2.1, p.2.toProd.2.2.1, p.2.toProd.2.2.2] ++
            (List.range hA.tofAnc).map (p.1.width + ·)))) =
        (fun p : HTOFCircuit × HTOFGate => compileHTOFGate A hA p.1.width p.2) := by
      funext ⟨C, g⟩; cases g <;> rfl
    rwa [heq] at hite
  have hwidth : ComputableInPolyTime (fun C : HTOFCircuit => C.width + hA.ancWidth)
      HTOFCircuit.enc encUnary :=
    ComputableInPolyTime.unary_add' hcprod.fst' (ComputableInPolyTime.const hA.ancWidth)
  have hgs : ComputableInPolyTime
      (fun C : HTOFCircuit => C.gates.flatMap (compileHTOFGate A hA C.width))
      HTOFCircuit.enc (encList (encPlacedGateDesc A)) :=
    ComputableInPolyTime.flatMapWithInput hcprod.snd' hgate
  exact poly_circuitDesc_mk A hwidth hgs

/-! ### Section 2: Concrete Gate Sets `{H, TOF}` and Clifford+T -/

/-- `{H, TOF}` trivially implements `H` and `TOF`. -/
noncomputable def htofFiniteGateSetImplementsHAndTOF :
    htofFiniteGateSet.ImplementsHAndTOF where
  hAnc := 0
  hGadget := [⟨true, [0]⟩]
  hGadget_wf := by
    intro g hg; obtain rfl := List.mem_singleton.mp hg
    refine ⟨rfl, by simp, fun w hw => by dsimp only; simp at hw; omega⟩
  hGadget_equiv := by
    apply CircuitEquiv.of_matrix_eq
    have hwf : (PlacedGateDesc.mk (A := htofFiniteGateSet) true [0]).WellFormed 1 :=
      ⟨rfl, by simp, fun w hw => by simp at hw; omega⟩
    have hcirc : (CircuitDesc.mk (A := htofFiniteGateSet) 1 [⟨true, [0]⟩]).toCircuit =
        [⟨1, Gate.hadamard, ⟨Fin.castAdd 0, Fin.castAdd_injective 1 0⟩⟩] := by
      classical
      simp only [CircuitDesc.toCircuit_def, List.filterMap_cons, List.filterMap_nil,
        PlacedGateDesc.toPlacedGate?_def, hwf, ↓reduceDIte]
      congr 1; congr 1; ext i; fin_cases i; rfl
    rw [hcirc]
  tofAnc := 0
  tofGadget := [⟨false, [0, 1, 2]⟩]
  tofGadget_wf := by
    intro g hg; obtain rfl := List.mem_singleton.mp hg
    refine ⟨rfl, by decide, fun w hw => by
      dsimp only
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      omega⟩
  tofGadget_equiv := by
    apply CircuitEquiv.of_matrix_eq
    have hwf : (PlacedGateDesc.mk (A := htofFiniteGateSet) false [0, 1, 2]).WellFormed 3 :=
      ⟨rfl, by decide, fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        omega⟩
    have hcirc : (CircuitDesc.mk (A := htofFiniteGateSet) 3 [⟨false, [0, 1, 2]⟩]).toCircuit =
        [⟨3, Gate.toffoli, ⟨Fin.castAdd 0, Fin.castAdd_injective 3 0⟩⟩] := by
      classical
      simp only [CircuitDesc.toCircuit_def, List.filterMap_cons, List.filterMap_nil,
        PlacedGateDesc.toPlacedGate?_def, hwf, ↓reduceDIte]
      congr 1; congr 1; ext i; fin_cases i <;> rfl
    rw [hcirc]

/-- Non-vacuity witness showing `FiniteGateSet.ImplementsHAndTOF` is inhabited with positive
ancilla counts (`hAnc = 1`, `tofAnc = 1`). -/
noncomputable example : htofFiniteGateSet.ImplementsHAndTOF where
  hAnc := 1
  hGadget := [⟨true, [0]⟩]
  hGadget_wf := by
    intro g hg; obtain rfl := List.mem_singleton.mp hg
    refine ⟨rfl, by simp, fun w hw => by dsimp only; simp at hw; omega⟩
  hGadget_equiv := by
    apply CircuitEquiv.of_matrix_eq
    have hwf : (PlacedGateDesc.mk (A := htofFiniteGateSet) true [0]).WellFormed 2 :=
      ⟨rfl, by simp, fun w hw => by simp at hw; omega⟩
    have hcirc : (CircuitDesc.mk (A := htofFiniteGateSet) 2 [⟨true, [0]⟩]).toCircuit =
        [⟨1, Gate.hadamard, ⟨Fin.castAdd 1, Fin.castAdd_injective 1 1⟩⟩] := by
      classical
      simp only [CircuitDesc.toCircuit_def, List.filterMap_cons, List.filterMap_nil,
        PlacedGateDesc.toPlacedGate?_def, hwf, ↓reduceDIte]
      congr 1; congr 1; ext i; fin_cases i; rfl
    rw [hcirc]
  tofAnc := 1
  tofGadget := [⟨false, [0, 1, 2]⟩]
  tofGadget_wf := by
    intro g hg; obtain rfl := List.mem_singleton.mp hg
    refine ⟨rfl, by decide, fun w hw => by
      dsimp only
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      omega⟩
  tofGadget_equiv := by
    apply CircuitEquiv.of_matrix_eq
    have hwf : (PlacedGateDesc.mk (A := htofFiniteGateSet) false [0, 1, 2]).WellFormed 4 :=
      ⟨rfl, by decide, fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        omega⟩
    have hcirc : (CircuitDesc.mk (A := htofFiniteGateSet) 4 [⟨false, [0, 1, 2]⟩]).toCircuit =
        [⟨3, Gate.toffoli, ⟨Fin.castAdd 1, Fin.castAdd_injective 3 1⟩⟩] := by
      classical
      simp only [CircuitDesc.toCircuit_def, List.filterMap_cons, List.filterMap_nil,
        PlacedGateDesc.toPlacedGate?_def, hwf, ↓reduceDIte]
      congr 1; congr 1; ext i; fin_cases i <;> rfl
    rw [hcirc]

/-- Clifford+T implements both `H` and `TOF` (via the exact 24-gate Toffoli circuit). -/
noncomputable def cliffordTFiniteGateSetImplementsHAndTOF :
    cliffordTFiniteGateSet.ImplementsHAndTOF where
  hGadget := [⟨1, [0]⟩]
  hGadget_wf := by
    intro g hg; obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp, fun w hw => by dsimp only; simp at hw; omega⟩
  hGadget_equiv := by
    apply CircuitEquiv.of_matrix_eq
    have hwf : (PlacedGateDesc.mk (A := cliffordTFiniteGateSet) 1 [0]).WellFormed 1 :=
      ⟨rfl, by simp, fun w hw => by simp at hw; omega⟩
    have hcirc : (CircuitDesc.mk (A := cliffordTFiniteGateSet) 1 [⟨1, [0]⟩]).toCircuit =
        [⟨1, Gate.hadamard, ⟨Fin.castAdd 0, Fin.castAdd_injective 1 0⟩⟩] := by
      classical
      simp only [CircuitDesc.toCircuit_def, List.filterMap_cons, List.filterMap_nil,
        PlacedGateDesc.toPlacedGate?_def, hwf, ↓reduceDIte]
      congr 1; congr 1; ext i; fin_cases i; rfl
    rw [hcirc]
  tofGadget := cliffordTToffoliDesc
  tofGadget_wf := cliffordTToffoliDesc_wellFormed
  tofGadget_equiv := by
    apply CircuitEquiv.of_matrix_eq
    apply Subtype.ext
    ext y x
    have heval :
        (Circuit.eval (CircuitDesc.mk 3 cliffordTToffoliDesc).toCircuit (ket x)).ofLp y =
        (Circuit.eval
          ([⟨3, Gate.toffoli, ⟨Fin.castAdd 0, Fin.castAdd_injective 3 0⟩⟩] : Circuit 3)
          (ket x)).ofLp y := by
      rw [cliffordTToffoli_desc_toCircuit]
      have hH2_sq : ∀ ψ : Qubits 3,
          (PlacedGate.mk 1 Gate.hadamard (emb1 (2 : Fin 3))).eval
            ((PlacedGate.mk 1 Gate.hadamard (emb1 (2 : Fin 3))).eval ψ) = ψ := fun ψ => by
        have h := congrArg (fun M : Gate 3 => (unitaryEquiv M) ψ)
          (show (PlacedGate.mk 1 Gate.hadamard (emb1 (2 : Fin 3))).matrix *
              (PlacedGate.mk 1 Gate.hadamard (emb1 (2 : Fin 3))).matrix = 1 by
            simp [PlacedGate.matrix, ← map_mul, Gate.hadamard_mul_self])
        simpa [PlacedGate.eval, unitaryEquiv_mul] using h
      have hccz :
          cliffordTCczCircuit.eval
            ((PlacedGate.mk 1 Gate.hadamard (emb1 (2 : Fin 3))).eval (ket x)) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (ket (Function.update x 2 false) +
              (if (x 2 ^^ (x 0 && x 1)) = true then (-1 : ℂ) else 1) •
                ket (Function.update x 2 true)) := by
        rw [eval_hadamard_ket, map_smul, map_add, map_smul,
          cliffordTCczCircuit_eval_ket, cliffordTCczCircuit_eval_ket]
        have hu0 : Function.update x 2 false 0 = x 0 := by simp
        have hu1 : Function.update x 2 false 1 = x 1 := by simp
        have hu2 : Function.update x 2 false 2 = false := by simp
        have hv0 : Function.update x 2 true 0 = x 0 := by simp
        have hv1 : Function.update x 2 true 1 = x 1 := by simp
        have hv2 : Function.update x 2 true 2 = true := by simp
        rw [hu0, hu1, hu2, hv0, hv1, hv2]
        simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_smul,
          smul_smul]
        have hsign : (if x 2 = true then (-1 : ℂ) else 1) *
            (if (x 0 && x 1) = true then (-1 : ℂ) else 1) =
            (if (x 2 ^^ (x 0 && x 1)) = true then (-1 : ℂ) else 1) := by
          cases x 2 <;> cases x 0 <;> cases x 1 <;> simp
        rw [hsign]
      have hstep :
          Circuit.eval ([⟨1, Gate.hadamard, emb1 (2 : Fin 3)⟩] ++ cliffordTCczCircuit ++
              [⟨1, Gate.hadamard, emb1 (2 : Fin 3)⟩]) (ket x) =
            ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
        simp only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
        rw [hccz]
        have hback : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (ket (Function.update x 2 false) +
              (if (x 2 ^^ (x 0 && x 1)) = true then (-1 : ℂ) else 1) •
                ket (Function.update x 2 true)) =
            (PlacedGate.mk 1 Gate.hadamard (emb1 (2 : Fin 3))).eval
              (ket (Function.update x 2 (x 2 ^^ (x 0 && x 1)))) := by
          rw [eval_hadamard_ket]
          simp only [Function.update_idem, Function.update_self]
        rw [hback, hH2_sq]
      rw [hstep]
      have htof : Circuit.eval
          ([⟨3, Gate.toffoli, ⟨Fin.castAdd 0, Fin.castAdd_injective 3 0⟩⟩] : Circuit 3)
          (ket x) = ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
        simp only [Circuit.eval_cons, Circuit.eval_nil]
        have h := PlacedGate.eval_ofPerm_ket_of_update
          (σ := (show Function.Involutive
            (fun z : Fin 3 → Bool => Function.update z 2 (z 2 ^^ (z 0 && z 1))) from
            fun z => by funext i; fin_cases i <;> simp [Function.update]).toPerm _)
          ⟨Fin.castAdd 0, Fin.castAdd_injective 3 0⟩ (2 : Fin 3)
          (fun z => z 2 ^^ (z 0 && z 1)) (fun _ => rfl) x
        simpa [Gate.toffoli, Gate.ofInvolutive] using h
      rw [htof]
    simpa [Circuit.eval_ket_apply, PlacedGate.eval_ket_apply] using heval

/-! ### Section 3: Theorem 1 — `co-NQP`-Hardness and Completeness of Promise Identity Testing -/

/-- **Theorem 1 Promise Problem (`sections_introduction.tex:47-52`)**:
- Yes-instances: well-formed circuits over `A` semantically equivalent to the identity.
- No-instances: well-formed circuits over `A` that generate both superposition and non-affine
  measurement correlations. -/
@[expose] def PromiseIsIdentity (A : FiniteGateSet) : PromiseProblem (CircuitDesc A) where
  yes := {C | C.WellFormed ∧ IsIdentityCircuit C.toCircuit}
  no := {C | C.WellFormed ∧ CircuitGeneratesSuperposition C.toCircuit ∧
    CircuitGeneratesNonAffineCorrelation C.toCircuit}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 =>
    not_generatesSuperposition_of_isIdentity h1.2 h2.2.1

private theorem isIdentity_of_mapWires_equiv {n m : ℕ} (e : Fin n ↪ Fin m)
    {C' : Circuit m} {C : Circuit n}
    (heq : CircuitEquiv C' (C.mapWires e)) (hid : IsIdentityCircuit C) :
    IsIdentityCircuit C' := by
  have h2 : CircuitEquiv (C.mapWires e) ([] : Circuit m) := by
    simpa [Circuit.mapWires] using CircuitEquiv.mapWires e hid
  exact heq.trans h2

/-- **Theorem 1 (Hardness, `sections_introduction.tex:58-61`)**: For every finite gate set `A`
implementing `H` and `TOF`, the promise identity-testing problem `PromiseIsIdentity A` is
`co-NQP`-hard. -/
theorem theorem_1_promiseIsIdentity_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF) :
    CoNQPHard (encCircuitDesc A) (PromiseIsIdentity A) := by
  refine coNQPHard_of_polyTimeReducible_IsBalancedCNF
    ⟨fun φ => compileHTOF A hA (reductionCircuitHTOF φ),
     (computableInPolyTime_compileHTOF A hA).comp computableInPolyTime_reductionCircuitHTOF,
     ?_, ?_⟩
  · intro φ hbal
    have hwf := reductionCircuitHTOF_wellFormed φ
    exact ⟨compileHTOF_wellFormed A hA hwf,
      isIdentity_of_mapWires_equiv _ (compileHTOF_circuitEquiv A hA hwf)
        (reductionCircuitHTOF_isIdentity_of_balanced hbal)⟩
  · intro φ hunbal
    have hwf := reductionCircuitHTOF_wellFormed φ
    have heq := compileHTOF_circuitEquiv A hA hwf
    obtain ⟨hsup, hna⟩ := reductionCircuitHTOF_resources_of_not_balanced hunbal
    exact ⟨compileHTOF_wellFormed A hA hwf,
      heq.generatesSuperposition_iff.mpr (hsup.mapWires_castAdd _),
      heq.generatesNonAffineCorrelation_iff.mpr (hna.mapWires_castAdd _)⟩

/-- **Theorem 1 (Completeness, `sections_introduction.tex:58-64`)**: For every finite gate set `A`
implementing `H` and `TOF` with an exact dyadic presentation over `ℤ[1/2, e^{iπ/4}]`,
`PromiseIsIdentity A` is `co-NQP`-complete. -/
theorem theorem_1_promiseIsIdentity_coNQPComplete (A : FiniteGateSet)
    (hA : A.ImplementsHAndTOF) (hd : A.IsExactDyadic) :
    CoNQPComplete (encCircuitDesc A) (PromiseIsIdentity A) :=
  ⟨mem_PromiseCoNQP_of_sep (isIdentityLang_mem_coNQP A hd) (fun _ h => h)
    (Set.disjoint_left.mpr fun _ h1 h2 => not_generatesSuperposition_of_isIdentity h1.2 h2.2.1),
   theorem_1_promiseIsIdentity_coNQPHard A hA⟩

/-- Theorem 1 instantiated to the `{H, TOF}` gate set. -/
theorem theorem_1_htof_coNQPComplete :
    CoNQPComplete (encCircuitDesc htofFiniteGateSet) (PromiseIsIdentity htofFiniteGateSet) :=
  theorem_1_promiseIsIdentity_coNQPComplete htofFiniteGateSet
    htofFiniteGateSetImplementsHAndTOF htofFiniteGateSetIsExactDyadic

/-- Theorem 1 instantiated to the Clifford+T gate set `{S, H, CX, T}`. -/
theorem theorem_1_cliffordT_coNQPComplete :
    CoNQPComplete (encCircuitDesc cliffordTFiniteGateSet)
      (PromiseIsIdentity cliffordTFiniteGateSet) :=
  theorem_1_promiseIsIdentity_coNQPComplete cliffordTFiniteGateSet
    cliffordTFiniteGateSetImplementsHAndTOF cliffordTFiniteGateSetIsExactDyadic

/-! ### Section 4: Corollary 1 — `co-NQP`-Hardness of Exact Quantum Circuit Optimization -/

/-- Exact `P`-count optimization decision problem (`sections_introduction.tex:74-88`): given a
circuit `C` over `A` and a budget `k : ℕ`, does there exist an equivalent circuit `C'` over `B`
with `resourceCount P C' ≤ k`? -/
@[expose] def OptResourceCount (A : FiniteGateSet) (B : Set (Σ k, Gate k))
    (P : ∀ {n}, PlacedGate n → Prop) : Set (CircuitDesc A × ℕ) :=
  {p | p.1.WellFormed ∧ ∃ C' : Circuit p.1.width,
    C'.IsOver B ∧ CircuitEquiv p.1.toCircuit C' ∧ resourceCount P C' ≤ p.2}

/-- Exact `P`-depth optimization decision problem (`sections_introduction.tex:74-88`): given a
circuit `C` over `A` and a budget `k : ℕ`, does there exist an equivalent circuit `C'` over `B`
with `resourceDepth P C' ≤ k`? -/
@[expose] def OptResourceDepth (A : FiniteGateSet) (B : Set (Σ k, Gate k))
    (P : ∀ {n}, PlacedGate n → Prop) : Set (CircuitDesc A × ℕ) :=
  {p | p.1.WellFormed ∧ ∃ C' : Circuit p.1.width,
    C'.IsOver B ∧ CircuitEquiv p.1.toCircuit C' ∧ resourceDepth P C' ≤ p.2}

/-- Unified `co-NQP`-hardness criterion for exact `P`-count optimization: any resource predicate `P`
whose absence rules out at least one of superposition or non-affine measurement correlations yields
a `co-NQP`-hard count-optimization problem for every input gate set `A` implementing `H` and `TOF`
and every target gate set `B`. -/
theorem optResourceCount_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) (P : ∀ {n}, PlacedGate n → Prop)
    (hsound : ∀ {n} (C' : Circuit n), (∀ g ∈ C', ¬ P g) →
      ¬ (CircuitGeneratesSuperposition C' ∧ CircuitGeneratesNonAffineCorrelation C')) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat) (OptResourceCount A B P) := by
  rw [← coNQPHard_ofSet_iff]
  refine (theorem_1_promiseIsIdentity_coNQPHard A hA).trans
    ⟨fun C => (C, 0),
     ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0),
     ?_, ?_⟩
  · rintro C ⟨hwf, hid⟩
    exact ⟨hwf, ([] : Circuit C.width), (fun _ hg => nomatch hg), hid, by simp⟩
  · rintro C ⟨_, hsup, hna⟩ ⟨_, C', _, heq, hle⟩
    have hnone : ∀ g ∈ C', ¬ P g :=
      (resourceCount_eq_zero_iff P C').mp (Nat.eq_zero_of_le_zero hle)
    exact hsound C' hnone
      ⟨heq.generatesSuperposition_iff.mp hsup, heq.generatesNonAffineCorrelation_iff.mp hna⟩

/-- Unified `co-NQP`-hardness criterion for exact `P`-depth optimization. -/
theorem optResourceDepth_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) (P : ∀ {n}, PlacedGate n → Prop)
    (harity : ∀ {n} (g : PlacedGate n), P g → 0 < g.arity)
    (hsound : ∀ {n} (C' : Circuit n), (∀ g ∈ C', ¬ P g) →
      ¬ (CircuitGeneratesSuperposition C' ∧ CircuitGeneratesNonAffineCorrelation C')) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat) (OptResourceDepth A B P) := by
  rw [← coNQPHard_ofSet_iff]
  refine (theorem_1_promiseIsIdentity_coNQPHard A hA).trans
    ⟨fun C => (C, 0),
     ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0),
     ?_, ?_⟩
  · rintro C ⟨hwf, hid⟩
    exact ⟨hwf, ([] : Circuit C.width), (fun _ hg => nomatch hg), hid, by simp⟩
  · rintro C ⟨_, hsup, hna⟩ ⟨_, C', _, heq, hle⟩
    have hnone : ∀ g ∈ C', ¬ P g :=
      (resourceDepth_eq_zero_iff fun g _ hPg => harity g hPg).mp (Nat.eq_zero_of_le_zero hle)
    exact hsound C' hnone
      ⟨heq.generatesSuperposition_iff.mp hsup, heq.generatesNonAffineCorrelation_iff.mp hna⟩

/-- **Corollary 1 (Total gate count, `sections_introduction.tex:35`, `sections_abstract.tex:6`)**:
Exact total gate count optimization (`fun _ => True`) is `co-NQP`-hard. -/
theorem corollary_1_totalCount_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceCount A B (fun _ => True)) :=
  optResourceCount_coNQPHard A hA B (fun _ => True) fun _ hnone ⟨hsup, _⟩ =>
    not_generatesSuperposition_of_forall_not (fun g hg _ => hnone g hg trivial) hsup

/-- **Corollary 1 (Total gate depth, `sections_introduction.tex:35`, `sections_abstract.tex:6`)**:
Exact total gate depth optimization (`fun _ => True`) is `co-NQP`-hard. -/
theorem corollary_1_totalDepth_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceDepth A B (fun _ => True)) := by
  rw [← coNQPHard_ofSet_iff]
  refine (theorem_1_promiseIsIdentity_coNQPHard A hA).trans
    ⟨fun C => (C, 0), ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0), ?_, ?_⟩
  · rintro C ⟨hwf, hid⟩
    exact ⟨hwf, ([] : Circuit C.width), (fun _ hg => nomatch hg), hid, by simp⟩
  · rintro C ⟨_, hsup, _⟩ ⟨_, C', _, heq, hle⟩
    exact not_generatesSuperposition_of_isIdentity
      (isIdentityCircuit_of_resourceDepth_all_eq_zero (Nat.eq_zero_of_le_zero hle))
      (heq.generatesSuperposition_iff.mp hsup)

/-- **Corollary 1 (Non-identity gate count)**: Exact non-identity gate count optimization is
`co-NQP`-hard. -/
theorem corollary_1_nonIdentityCount_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceCount A B isNonIdentityGate) :=
  optResourceCount_coNQPHard A hA B isNonIdentityGate fun _ hnone ⟨hsup, _⟩ =>
    not_generatesSuperposition_of_isIdentity
      (isIdentityCircuit_of_forall_isIdentityGate fun g hg =>
        by_contra fun hni => hnone g hg hni) hsup

/-- **Corollary 1 (Non-identity gate depth)**: Exact non-identity gate depth optimization is
`co-NQP`-hard. -/
theorem corollary_1_nonIdentityDepth_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceDepth A B isNonIdentityGate) :=
  optResourceDepth_coNQPHard A hA B isNonIdentityGate
    (fun _ h => arity_pos_of_isNonIdentityGate h)
    fun _ hnone ⟨hsup, _⟩ =>
      not_generatesSuperposition_of_isIdentity
        (isIdentityCircuit_of_forall_isIdentityGate fun g hg =>
          by_contra fun hni => hnone g hg hni) hsup

/-- **Corollary 1 (Non-Clifford gate count)**: Exact non-Clifford gate count optimization is
`co-NQP`-hard. -/
theorem corollary_1_nonCliffordCount_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceCount A B isNonCliffordGate) :=
  optResourceCount_coNQPHard A hA B isNonCliffordGate fun _ hnone ⟨_, hna⟩ =>
    not_generatesNonAffineCorrelation_of_forall_clifford
      (fun g hg => by_contra fun hnc => hnone g hg hnc) hna

/-- **Corollary 1 (Non-Clifford gate depth)**: Exact non-Clifford gate depth optimization is
`co-NQP`-hard. -/
theorem corollary_1_nonCliffordDepth_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceDepth A B isNonCliffordGate) :=
  optResourceDepth_coNQPHard A hA B isNonCliffordGate
    (fun _ h => arity_pos_of_isNonCliffordGate h)
    fun _ hnone ⟨_, hna⟩ =>
      not_generatesNonAffineCorrelation_of_forall_clifford
        (fun g hg => by_contra fun hnc => hnone g hg hnc) hna

/-- **Corollary 1 (Superposition gate count)**: Exact superposition-generating gate count
optimization is `co-NQP`-hard. -/
theorem corollary_1_superpositionCount_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceCount A B isSuperpositionGate) :=
  optResourceCount_coNQPHard A hA B isSuperpositionGate fun _ hnone ⟨hsup, _⟩ =>
    not_generatesSuperposition_of_forall_not hnone hsup

/-- **Corollary 1 (Superposition gate depth)**: Exact superposition-generating gate depth
optimization is `co-NQP`-hard. -/
theorem corollary_1_superpositionDepth_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceDepth A B isSuperpositionGate) :=
  optResourceDepth_coNQPHard A hA B isSuperpositionGate
    (fun _ h => arity_pos_of_isSuperpositionGate h)
    fun _ hnone ⟨hsup, _⟩ =>
      not_generatesSuperposition_of_forall_not hnone hsup

/-- **Corollary 1 (Entanglement gate count)**: Exact entanglement-generating gate count
optimization is `co-NQP`-hard. -/
theorem corollary_1_entanglementCount_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceCount A B isEntanglementGate) :=
  optResourceCount_coNQPHard A hA B isEntanglementGate fun _ hnone ⟨_, hna⟩ =>
    not_generatesEntanglement_of_forall_not hnone hna.generatesEntanglement

/-- **Corollary 1 (Entanglement gate depth)**: Exact entanglement-generating gate depth
optimization is `co-NQP`-hard. -/
theorem corollary_1_entanglementDepth_coNQPHard (A : FiniteGateSet) (hA : A.ImplementsHAndTOF)
    (B : Set (Σ k, Gate k)) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceDepth A B isEntanglementGate) :=
  optResourceDepth_coNQPHard A hA B isEntanglementGate
    (fun _ h => arity_pos_of_isEntanglementGate h)
    fun _ hnone ⟨_, hna⟩ =>
      not_generatesEntanglement_of_forall_not hnone hna.generatesEntanglement

/-! #### Concrete Examples: Clifford+T (`T`, `H`, `CX`) and `{H, TOF}` (`H`, `TOF`) -/

private theorem place_refl_eq {k : ℕ} (G : Gate k) :
    place (Function.Embedding.refl (Fin k)) G = G := by
  apply Subtype.ext; ext y x
  simp [place_apply]; rfl

private theorem isCliffordGate_of_mem {k : ℕ} {G : Gate k}
    (hG : (⟨k, G⟩ : Σ m, Gate m) ∈ cliffordGateSet) : IsCliffordGate G := by
  refine ⟨[⟨k, G, Function.Embedding.refl _⟩], ?_, 0, ?_⟩
  · intro g hg; obtain rfl := List.mem_singleton.mp hg; exact hG
  · simp [Circuit.matrix_cons, Circuit.matrix_nil, PlacedGate.matrix, place_refl_eq]

theorem isCliffordGate_phaseS : IsCliffordGate phaseS :=
  isCliffordGate_of_mem (Or.inl rfl)

theorem isCliffordGate_hadamard : IsCliffordGate Gate.hadamard :=
  isCliffordGate_of_mem (Or.inr (Or.inl rfl))

theorem isCliffordGate_cnot : IsCliffordGate Gate.cnot :=
  isCliffordGate_of_mem (Or.inr (Or.inr rfl))

/-- The `T` gate is non-Clifford (`T |+⟩` is not an affine-quadratic stabilizer state). -/
theorem not_isCliffordGate_phaseT : ¬ IsCliffordGate Gate.phaseT := by
  intro hT
  have hplus : IsAffineQuadratic (cliffordProductVec (fun _ : Fin 1 => (2 : Fin 3))) :=
    isAffineQuadratic_cliffordProductVec _
  have hTplus : IsAffineQuadratic
      ((PlacedGate.mk 1 Gate.phaseT (Function.Embedding.refl _)).eval
        (cliffordProductVec (fun _ : Fin 1 => (2 : Fin 3)))) :=
    hplus.eval_cliffordGate hT
  set ψ := (PlacedGate.mk 1 Gate.phaseT (Function.Embedding.refl _)).eval
    (cliffordProductVec (fun _ : Fin 1 => (2 : Fin 3)))
  have hamp (b : Bool) : ψ.ofLp (fun _ => b) =
      (if b then omega8 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    change (((PlacedGate.mk 1 Gate.phaseT (Function.Embedding.refl _)).matrix :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).mulVec
      (cliffordProductVec (fun _ : Fin 1 => (2 : Fin 3))).ofLp) (fun _ => b) = _
    rw [PlacedGate.matrix, place_refl_eq, Matrix.mulVec, dotProduct, sum_fin1_bool]
    simp only [Gate.phaseT_apply, cliffordProductVec_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton]
    cases b <;> simp [omega8_def]
  have h0 : ψ.ofLp (fun _ => false) ≠ 0 := by
    simp only [hamp false, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
  have h1 : ψ.ofLp (fun _ => true) ≠ 0 := by
    simp only [hamp true, ↓reduceIte]
    refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr
      (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))))
    rw [omega8_def]; exact Complex.exp_ne_zero _
  obtain ⟨c, a, K, _, _, _, _, hform⟩ := hTplus
  have hpow4 : ∀ z : Fin 1 → Bool, ψ.ofLp z ≠ 0 → ψ.ofLp z ^ 4 = c ^ 4 := fun z hz => by
    have hfz := hform z
    by_cases hmem : vecToZ2 z + a ∈ K
    · rw [ite_eq_left hmem] at hfz
      rw [hfz, mul_pow]
      have hi4 : ∀ b : ZMod 4, iPow b ^ 4 = 1 := fun b => by
        rw [iPow_def, ← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]
      rw [hi4, mul_one]
    · rw [ite_eq_right hmem] at hfz; exact absurd hfz hz
  have heq4 : ψ.ofLp (fun _ => true) ^ 4 = ψ.ofLp (fun _ => false) ^ 4 := by
    rw [hpow4 _ h1, hpow4 _ h0]
  simp only [hamp true, hamp false, Bool.false_eq_true, ↓reduceIte, mul_pow, one_mul,
    omega8_pow_four] at heq4
  have hnz : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4) ≠ 0 :=
    pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr
      (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))))
  have hneg : (-1 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4 =
      1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4 := by simpa using heq4
  have h1m1 : (-1 : ℂ) = 1 := mul_right_cancel₀ hnz hneg
  norm_num at h1m1

/-- The `TOF` gate is non-Clifford (`TOF |++0⟩` has non-affine support). -/
theorem not_isCliffordGate_toffoli : ¬ IsCliffordGate Gate.toffoli := by
  intro hTOF
  let s : Fin 3 → Fin 3 := ![2, 2, 0]
  have haff : IsAffineSupport {y : Fin 3 → Bool |
      ((PlacedGate.mk 3 Gate.toffoli (Function.Embedding.refl _)).eval
        (cliffordProductVec s)).ofLp y ≠ 0} :=
    ((isAffineQuadratic_cliffordProductVec s).eval_cliffordGate hTOF).affineSupport
  have hamp : ∀ y : Fin 3 → Bool,
      ((PlacedGate.mk 3 Gate.toffoli (Function.Embedding.refl _)).eval
        (cliffordProductVec s)).ofLp y =
      if y 2 = (y 0 && y 1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 else 0 := by
    intro y
    have htof_apply : ∀ v u : Fin 3 → Bool,
        (Gate.toffoli : Matrix _ _ ℂ) v u =
          if v = Function.update u 2 (u 2 ^^ (u 0 && u 1)) then 1 else 0 :=
      Gate.ofPerm_apply _
    have hmat : ((PlacedGate.mk 3 Gate.toffoli (Function.Embedding.refl _)).eval
        (cliffordProductVec s)).ofLp y =
        (cliffordProductVec s).ofLp (Function.update y 2 (y 2 ^^ (y 0 && y 1))) := by
      change (((PlacedGate.mk 3 Gate.toffoli (Function.Embedding.refl _)).matrix :
          Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ).mulVec (cliffordProductVec s).ofLp) y = _
      rw [PlacedGate.matrix, place_refl_eq, Matrix.mulVec, dotProduct]
      simp only [htof_apply, ite_mul, zero_mul]
      have hinv : ∀ u : Fin 3 → Bool,
          (y = Function.update u 2 (u 2 ^^ (u 0 && u 1))) ↔
            u = Function.update y 2 (y 2 ^^ (y 0 && y 1)) := by
        intro u
        constructor <;> intro heq <;> subst heq <;> funext i <;> fin_cases i <;> simp
      simp_rw [hinv]
      simp
    rw [hmat, cliffordProductVec_apply, Fin.prod_univ_three]
    have h0 : s 0 = 2 := rfl
    have h1 : s 1 = 2 := rfl
    have h2 : s 2 = 0 := rfl
    simp only [h0, h1, h2, Function.update_self]
    cases y 0 <;> cases y 1 <;> cases y 2 <;> simp [pow_two]
  have hmem000 : (![false, false, false] : Fin 3 → Bool) ∈ {y |
      ((PlacedGate.mk 3 Gate.toffoli (Function.Embedding.refl _)).eval
        (cliffordProductVec s)).ofLp y ≠ 0} := by
    rw [Set.mem_ofPred_eq, hamp]; simp
  have hmem010 : (![false, true, false] : Fin 3 → Bool) ∈ {y |
      ((PlacedGate.mk 3 Gate.toffoli (Function.Embedding.refl _)).eval
        (cliffordProductVec s)).ofLp y ≠ 0} := by
    rw [Set.mem_ofPred_eq, hamp]; simp
  have hmem100 : (![true, false, false] : Fin 3 → Bool) ∈ {y |
      ((PlacedGate.mk 3 Gate.toffoli (Function.Embedding.refl _)).eval
        (cliffordProductVec s)).ofLp y ≠ 0} := by
    rw [Set.mem_ofPred_eq, hamp]; simp
  have hxor := haff.2 _ hmem000 _ hmem010 _ hmem100
  rw [Set.mem_ofPred_eq, hamp] at hxor
  simp at hxor

/-- Predicate matching `T` gates (`Gate.phaseT`). -/
@[expose] def isTGate {n : ℕ} (g : PlacedGate n) : Prop :=
  (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, Gate.phaseT⟩

/-- Predicate matching Hadamard gates (`Gate.hadamard`). -/
@[expose] def isHGate {n : ℕ} (g : PlacedGate n) : Prop :=
  (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨1, Gate.hadamard⟩

/-- Predicate matching CNOT gates (`Gate.cnot`). -/
@[expose] def isCXGate {n : ℕ} (g : PlacedGate n) : Prop :=
  (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩

/-- Predicate matching Toffoli gates (`Gate.toffoli`). -/
@[expose] def isTOFGate {n : ℕ} (g : PlacedGate n) : Prop :=
  (⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨3, Gate.toffoli⟩

theorem isNonCliffordGate_iff_isTGate_of_mem_cliffordT {n : ℕ} {g : PlacedGate n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ cliffordTGateSet) :
    isNonCliffordGate g ↔ isTGate g := by
  simp only [cliffordTGateSet_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases g with ⟨k, G, w⟩
  simp only [isNonCliffordGate_iff, isTGate] at hg ⊢
  rcases hg with h | h | h | h
  · cases h
    have hne : phaseS ≠ Gate.phaseT :=
      fun he => not_isCliffordGate_phaseT (he ▸ isCliffordGate_phaseS)
    simp [isCliffordGate_phaseS, hne]
  · cases h
    have hne : Gate.hadamard ≠ Gate.phaseT :=
      fun he => not_isCliffordGate_phaseT (he ▸ isCliffordGate_hadamard)
    simp [isCliffordGate_hadamard, hne]
  · cases h; simp [isCliffordGate_cnot]
  · cases h; simp [not_isCliffordGate_phaseT]

theorem isSuperpositionGate_iff_isHGate_of_mem_cliffordT {n : ℕ} {g : PlacedGate n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ cliffordTGateSet) :
    isSuperpositionGate g ↔ isHGate g := by
  simp only [cliffordTGateSet_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases g with ⟨k, G, w⟩
  simp only [isSuperpositionGate_iff, isHGate] at hg ⊢
  rcases hg with h | h | h | h
  · cases h
    have hne : phaseS ≠ Gate.hadamard :=
      fun he => not_generatesSuperposition_phaseS (he ▸ hadamard_generatesSuperposition)
    simp [not_generatesSuperposition_phaseS, hne]
  · cases h; simp [hadamard_generatesSuperposition]
  · cases h; simp [not_generatesSuperposition_cnot]
  · cases h
    have hne : Gate.phaseT ≠ Gate.hadamard :=
      fun he => not_generatesSuperposition_phaseT (he ▸ hadamard_generatesSuperposition)
    simp [not_generatesSuperposition_phaseT, hne]

theorem isEntanglementGate_iff_isCXGate_of_mem_cliffordT {n : ℕ} {g : PlacedGate n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ cliffordTGateSet) :
    isEntanglementGate g ↔ isCXGate g := by
  simp only [cliffordTGateSet_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases g with ⟨k, G, w⟩
  simp only [isEntanglementGate_iff, isCXGate] at hg ⊢
  rcases hg with h | h | h | h
  · cases h; simp [not_generatesEntanglement_phaseS]
  · cases h; simp [not_generatesEntanglement_hadamard]
  · cases h; simp [cnot_generatesEntanglement]
  · cases h; simp [not_generatesEntanglement_phaseT]

theorem isSuperpositionGate_iff_isHGate_of_mem_htof {n : ℕ} {g : PlacedGate n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ htofGateSet) :
    isSuperpositionGate g ↔ isHGate g := by
  simp only [htofGateSet_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases g with ⟨k, G, w⟩
  simp only [isSuperpositionGate_iff, isHGate] at hg ⊢
  rcases hg with h | h
  · cases h; simp [hadamard_generatesSuperposition]
  · cases h; simp [not_generatesSuperposition_toffoli]

theorem isEntanglementGate_iff_isTOFGate_of_mem_htof {n : ℕ} {g : PlacedGate n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ htofGateSet) :
    isEntanglementGate g ↔ isTOFGate g := by
  simp only [htofGateSet_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases g with ⟨k, G, w⟩
  simp only [isEntanglementGate_iff, isTOFGate] at hg ⊢
  rcases hg with h | h
  · cases h; simp [not_generatesEntanglement_hadamard]
  · cases h; simp [toffoli_generatesEntanglement]

theorem isNonCliffordGate_iff_isTOFGate_of_mem_htof {n : ℕ} {g : PlacedGate n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ htofGateSet) :
    isNonCliffordGate g ↔ isTOFGate g := by
  simp only [htofGateSet_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases g with ⟨k, G, w⟩
  simp only [isNonCliffordGate_iff, isTOFGate] at hg ⊢
  rcases hg with h | h
  · cases h; simp [isCliffordGate_hadamard]
  · cases h; simp [not_isCliffordGate_toffoli]

private theorem optResourceCount_eq_of_mem_iff (A : FiniteGateSet) (B : Set (Σ k, Gate k))
    (P Q : ∀ {n}, PlacedGate n → Prop)
    (hiff : ∀ {n} {g : PlacedGate n}, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B → (P g ↔ Q g)) :
    OptResourceCount A B P = OptResourceCount A B Q := by
  ext ⟨C, k⟩
  simp only [OptResourceCount, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => exists_congr fun C' => and_congr_right fun hOver =>
    and_congr_right fun _ => ?_
  have hrc : resourceCount P C' = resourceCount Q C' := by
    classical
    rw [resourceCount_def, resourceCount_def]
    refine List.countP_congr fun g hg => ?_
    simp only [hiff (hOver g hg)]
  rw [hrc]

private theorem optResourceDepth_eq_of_mem_iff (A : FiniteGateSet) (B : Set (Σ k, Gate k))
    (P Q : ∀ {n}, PlacedGate n → Prop)
    (hiff : ∀ {n} {g : PlacedGate n}, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B → (P g ↔ Q g)) :
    OptResourceDepth A B P = OptResourceDepth A B Q := by
  ext ⟨C, k⟩
  simp only [OptResourceDepth, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => exists_congr fun C' => and_congr_right fun hOver =>
    and_congr_right fun _ => ?_
  have hrd : resourceDepth P C' = resourceDepth Q C' := by
    rw [resourceDepth_def, resourceDepth_def]
    have hfold : ∀ (L : Circuit C.width) (d : Fin C.width → ℕ), L.IsOver B →
        L.foldl (resourceDepthStep P) d = L.foldl (resourceDepthStep Q) d := by
      intro L
      induction L with
      | nil => intro _ _; rfl
      | cons g L ih =>
        intro d hL
        have hstep : resourceDepthStep P d g = resourceDepthStep Q d g := by
          classical
          funext q
          simp only [resourceDepthStep_def, hiff (hL g (List.mem_cons_self ..))]
        rw [List.foldl_cons, List.foldl_cons, hstep]
        exact ih _ fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
    rw [hfold C' _ hOver]
  rw [hrd]

/-- **Corollary 1 (T-count over Clifford+T for any `A` implementing `H, TOF`)**:
Exact T-count optimization over Clifford+T is `co-NQP`-hard. -/
theorem corollary_1_tCount_cliffordT_of_implementsHAndTOF (A : FiniteGateSet)
    (hA : A.ImplementsHAndTOF) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceCount A cliffordTGateSet isTGate) := by
  rw [optResourceCount_eq_of_mem_iff A cliffordTGateSet isTGate isNonCliffordGate
    (fun h => (isNonCliffordGate_iff_isTGate_of_mem_cliffordT h).symm)]
  exact corollary_1_nonCliffordCount_coNQPHard A hA cliffordTGateSet

/-- **Corollary 1 (T-depth over Clifford+T for any `A` implementing `H, TOF`)**:
Exact T-depth optimization over Clifford+T is `co-NQP`-hard. -/
theorem corollary_1_tDepth_cliffordT_of_implementsHAndTOF (A : FiniteGateSet)
    (hA : A.ImplementsHAndTOF) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceDepth A cliffordTGateSet isTGate) := by
  rw [optResourceDepth_eq_of_mem_iff A cliffordTGateSet isTGate isNonCliffordGate
    (fun h => (isNonCliffordGate_iff_isTGate_of_mem_cliffordT h).symm)]
  exact corollary_1_nonCliffordDepth_coNQPHard A hA cliffordTGateSet

/-- **Corollary 1 (H-count over Clifford+T for any `A` implementing `H, TOF`)**:
Exact H-count optimization over Clifford+T is `co-NQP`-hard. -/
theorem corollary_1_hCount_cliffordT_of_implementsHAndTOF (A : FiniteGateSet)
    (hA : A.ImplementsHAndTOF) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceCount A cliffordTGateSet isHGate) := by
  rw [optResourceCount_eq_of_mem_iff A cliffordTGateSet isHGate isSuperpositionGate
    (fun h => (isSuperpositionGate_iff_isHGate_of_mem_cliffordT h).symm)]
  exact corollary_1_superpositionCount_coNQPHard A hA cliffordTGateSet

/-- **Corollary 1 (H-depth over Clifford+T for any `A` implementing `H, TOF`)**:
Exact H-depth optimization over Clifford+T is `co-NQP`-hard. -/
theorem corollary_1_hDepth_cliffordT_of_implementsHAndTOF (A : FiniteGateSet)
    (hA : A.ImplementsHAndTOF) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceDepth A cliffordTGateSet isHGate) := by
  rw [optResourceDepth_eq_of_mem_iff A cliffordTGateSet isHGate isSuperpositionGate
    (fun h => (isSuperpositionGate_iff_isHGate_of_mem_cliffordT h).symm)]
  exact corollary_1_superpositionDepth_coNQPHard A hA cliffordTGateSet

/-- **Corollary 1 (CX-count over Clifford+T for any `A` implementing `H, TOF`)**:
Exact CX-count optimization over Clifford+T is `co-NQP`-hard. -/
theorem corollary_1_cxCount_cliffordT_of_implementsHAndTOF (A : FiniteGateSet)
    (hA : A.ImplementsHAndTOF) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceCount A cliffordTGateSet isCXGate) := by
  rw [optResourceCount_eq_of_mem_iff A cliffordTGateSet isCXGate isEntanglementGate
    (fun h => (isEntanglementGate_iff_isCXGate_of_mem_cliffordT h).symm)]
  exact corollary_1_entanglementCount_coNQPHard A hA cliffordTGateSet

/-- **Corollary 1 (CX-depth over Clifford+T for any `A` implementing `H, TOF`)**:
Exact CX-depth optimization over Clifford+T is `co-NQP`-hard. -/
theorem corollary_1_cxDepth_cliffordT_of_implementsHAndTOF (A : FiniteGateSet)
    (hA : A.ImplementsHAndTOF) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceDepth A cliffordTGateSet isCXGate) := by
  rw [optResourceDepth_eq_of_mem_iff A cliffordTGateSet isCXGate isEntanglementGate
    (fun h => (isEntanglementGate_iff_isCXGate_of_mem_cliffordT h).symm)]
  exact corollary_1_entanglementDepth_coNQPHard A hA cliffordTGateSet

/-- **Corollary 1 (H-count over `{H, TOF}` for any `A` implementing `H, TOF`)**:
Exact H-count optimization over `{H, TOF}` is `co-NQP`-hard. -/
theorem corollary_1_hCount_htof_of_implementsHAndTOF (A : FiniteGateSet)
    (hA : A.ImplementsHAndTOF) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceCount A htofGateSet isHGate) := by
  rw [optResourceCount_eq_of_mem_iff A htofGateSet isHGate isSuperpositionGate
    (fun h => (isSuperpositionGate_iff_isHGate_of_mem_htof h).symm)]
  exact corollary_1_superpositionCount_coNQPHard A hA htofGateSet

/-- **Corollary 1 (H-depth over `{H, TOF}` for any `A` implementing `H, TOF`)**:
Exact H-depth optimization over `{H, TOF}` is `co-NQP`-hard. -/
theorem corollary_1_hDepth_htof_of_implementsHAndTOF (A : FiniteGateSet)
    (hA : A.ImplementsHAndTOF) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceDepth A htofGateSet isHGate) := by
  rw [optResourceDepth_eq_of_mem_iff A htofGateSet isHGate isSuperpositionGate
    (fun h => (isSuperpositionGate_iff_isHGate_of_mem_htof h).symm)]
  exact corollary_1_superpositionDepth_coNQPHard A hA htofGateSet

/-- **Corollary 1 (TOF-count over `{H, TOF}` for any `A` implementing `H, TOF`)**:
Exact TOF-count optimization over `{H, TOF}` is `co-NQP`-hard. -/
theorem corollary_1_tofCount_htof_of_implementsHAndTOF (A : FiniteGateSet)
    (hA : A.ImplementsHAndTOF) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceCount A htofGateSet isTOFGate) := by
  rw [optResourceCount_eq_of_mem_iff A htofGateSet isTOFGate isEntanglementGate
    (fun h => (isEntanglementGate_iff_isTOFGate_of_mem_htof h).symm)]
  exact corollary_1_entanglementCount_coNQPHard A hA htofGateSet

/-- **Corollary 1 (TOF-depth over `{H, TOF}` for any `A` implementing `H, TOF`)**:
Exact TOF-depth optimization over `{H, TOF}` is `co-NQP`-hard. -/
theorem corollary_1_tofDepth_htof_of_implementsHAndTOF (A : FiniteGateSet)
    (hA : A.ImplementsHAndTOF) :
    PolyTimeHard coNQP (encPair (encCircuitDesc A) encNat)
      (OptResourceDepth A htofGateSet isTOFGate) := by
  rw [optResourceDepth_eq_of_mem_iff A htofGateSet isTOFGate isEntanglementGate
    (fun h => (isEntanglementGate_iff_isTOFGate_of_mem_htof h).symm)]
  exact corollary_1_entanglementDepth_coNQPHard A hA htofGateSet

/-- **Corollary 1 (T-count over Clifford+T, `sections_introduction.tex:87-88`)**: Exact T-count
optimization over Clifford+T is `co-NQP`-hard. -/
theorem corollary_1_tCount_cliffordT_coNQPHard :
    PolyTimeHard coNQP (encPair (encCircuitDesc cliffordTFiniteGateSet) encNat)
      (OptResourceCount cliffordTFiniteGateSet cliffordTGateSet isTGate) :=
  corollary_1_tCount_cliffordT_of_implementsHAndTOF cliffordTFiniteGateSet
    cliffordTFiniteGateSetImplementsHAndTOF

/-- **Corollary 1 (T-depth over Clifford+T, `sections_introduction.tex:87-88`)**: Exact T-depth
optimization over Clifford+T is `co-NQP`-hard. -/
theorem corollary_1_tDepth_cliffordT_coNQPHard :
    PolyTimeHard coNQP (encPair (encCircuitDesc cliffordTFiniteGateSet) encNat)
      (OptResourceDepth cliffordTFiniteGateSet cliffordTGateSet isTGate) :=
  corollary_1_tDepth_cliffordT_of_implementsHAndTOF cliffordTFiniteGateSet
    cliffordTFiniteGateSetImplementsHAndTOF

/-- **Corollary 1 (H-count over `{H, TOF}`, `sections_introduction.tex:87-88`)**: Exact H-count
optimization over `{H, TOF}` is `co-NQP`-hard. -/
theorem corollary_1_hCount_htof_coNQPHard :
    PolyTimeHard coNQP (encPair (encCircuitDesc htofFiniteGateSet) encNat)
      (OptResourceCount htofFiniteGateSet htofGateSet isHGate) :=
  corollary_1_hCount_htof_of_implementsHAndTOF htofFiniteGateSet
    htofFiniteGateSetImplementsHAndTOF

/-- **Corollary 1 (H-depth over `{H, TOF}`, `sections_introduction.tex:87-88`)**: Exact H-depth
optimization over `{H, TOF}` is `co-NQP`-hard. -/
theorem corollary_1_hDepth_htof_coNQPHard :
    PolyTimeHard coNQP (encPair (encCircuitDesc htofFiniteGateSet) encNat)
      (OptResourceDepth htofFiniteGateSet htofGateSet isHGate) :=
  corollary_1_hDepth_htof_of_implementsHAndTOF htofFiniteGateSet
    htofFiniteGateSetImplementsHAndTOF

end Papers.arxiv_2510_16420
