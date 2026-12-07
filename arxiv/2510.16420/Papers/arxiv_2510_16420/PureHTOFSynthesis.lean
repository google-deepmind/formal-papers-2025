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

public import Papers.arxiv_2510_16420.ComplexityClasses
public import Papers.arxiv_2510_16420.DeutschJozsaGadget
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Pure `{H, TOF}` Dirty-Ancilla Circuit Synthesis

This module compiles any CNF formula `φ : CNF ℕ` in polynomial time into a pure `{H, TOF}`
quantum circuit `reductionCircuitHTOF φ : HTOFCircuit` (using **no** `X` gates, **no** `CNOT`
gates, and **no** clean-ancilla assumptions):

1. **Barenco Lemma 7.2 (`mcxDirty`)**: $k$-controlled NOT (`k ≥ 2`) using $4k - 8$ pure `TOF`
   gates and $k - 2$ dirty (borrowed) ancillas, acting as exact $\Lambda^k X$ on all $2^W$
   computational basis states and restoring every dirty ancilla.
2. **Polarity-qubit balancing (`balPoly` & `extPred`)**: introduces 6 polarity qubits `z₀..z₅`
   and an explicit 18-monomial degree-$\ge 3$ Boolean polynomial `B(z)` with `B(z) = 0` when
   `z₀ = z₁ = 1` and balanced on the 48 remaining inputs, so that
   `G(z, x) := B(z) ⊕ (z₀ ∧ z₁ ∧ φ(x))` is balanced iff `φ ∈ IsBalancedCNF`.
3. **Flat balanced-binary-tree dirty-ancilla CNF toggler (`cnfToggleFlat`)**: combines deduplicated
   clauses using the 4-TOF dirty-ancilla AND combinator, flattened over `List.range (p2 * p2)`
   (`p2 = 2^⌈log₂ m⌉ ≤ 2 m + 1`) so polynomial-time computability is immediate by `fun_prop`.
4. **Full commutator circuit (`reductionCircuitHTOF`)**: compiles both blocks of
   `repairedSemanticCircuit (extPred φ)` into pure `{H, TOF}` with exact all-inputs matrix
   equality.
-/

public section

namespace Papers.arxiv_2510_16420

open Cslib.Complexity Cslib.Logic.PL Cslib.Quantum Finset Matrix Turing.MultiTapeTM
open scoped BigOperators

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Pure `{H, TOF}` gate and circuit syntax -/

/-- A gate in the pure `{H, TOF}` basis, acting on named qubit indices. -/
inductive HTOFGate where
  | h (t : ℕ)
  | tof (c₁ c₂ t : ℕ)
  deriving DecidableEq, Repr

namespace HTOFGate

/-- Product representation used for polynomial-time encoding. -/
@[expose] def toProd : HTOFGate → Bool × ℕ × ℕ × ℕ
  | .h t => (true, 0, 0, t)
  | .tof c₁ c₂ t => (false, c₁, c₂, t)

theorem toProd_injective : Function.Injective toProd := by
  rintro (_ | _) (_ | _) h <;> simp [toProd] at h ⊢ <;> tauto

/-- Standard unary-wire encoding of `HTOFGate`. -/
@[expose] def enc : HTOFGate ↪ List Bool :=
  ⟨fun g => encPair encBool (encPair encUnary (encPair encUnary encUnary)) g.toProd,
    (encPair encBool (encPair encUnary (encPair encUnary encUnary))).injective.comp
      toProd_injective⟩

/-- Translation to `Cslib.Quantum.GateCode`. -/
@[expose] def toGateCode : HTOFGate → GateCode
  | .h t => (true, t, [])
  | .tof c₁ c₂ t => (false, t, [c₁, c₂])

/-- Well-formedness of an `HTOFGate` on a register of `W` qubits. -/
@[expose] def WellFormed (W : ℕ) : HTOFGate → Prop
  | .h t => t < W
  | .tof c₁ c₂ t => c₁ < W ∧ c₂ < W ∧ t < W ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t

theorem WellFormed.toGateCode_wellFormed {W : ℕ} {g : HTOFGate} (hg : g.WellFormed W) :
    g.toGateCode.WellFormed W := by
  cases g with
  | h t =>
    exact ⟨hg, rfl⟩
  | tof c₁ c₂ t =>
    obtain ⟨h1, h2, h3, h12, h13, h23⟩ := hg
    refine ⟨by simp, ?_, ?_⟩
    · simp [h12, h13.symm, h23.symm]
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> assumption

theorem WellFormed.isClassical_tof {W c₁ c₂ t : ℕ}
    (hg : (HTOFGate.tof c₁ c₂ t).WellFormed W) :
    GateCode.IsClassical W [(HTOFGate.tof c₁ c₂ t).toGateCode] := by
  intro g hmem
  obtain rfl := List.mem_singleton.mp hmem
  exact ⟨rfl, hg.toGateCode_wellFormed⟩

end HTOFGate

/-- A syntactic circuit over the pure `{H, TOF}` gate set. -/
structure HTOFCircuit where
  /-- Number of qubits in the register. -/
  width : ℕ
  /-- Sequence of `{H, TOF}` gates. -/
  gates : List HTOFGate
  deriving DecidableEq, Repr

namespace HTOFCircuit

/-- Encoding of `HTOFCircuit` with unary width and unary wire indices. -/
@[expose] def enc : HTOFCircuit ↪ List Bool :=
  ⟨fun C => encPair encUnary (encList HTOFGate.enc) (C.width, C.gates),
    fun C₁ C₂ h => by
      have h' := (encPair encUnary (encList HTOFGate.enc)).injective h
      cases C₁; cases C₂; simp only [Prod.mk.injEq] at h'; rw [h'.1, h'.2]⟩

/-- Every gate in the circuit is well-formed on `C.width` qubits. -/
@[expose] def WellFormed (C : HTOFCircuit) : Prop :=
  ∀ g ∈ C.gates, g.WellFormed C.width

/-- Semantic `Cslib.Quantum.Circuit` denoted by an `HTOFCircuit`. -/
@[expose] noncomputable def toCircuit (C : HTOFCircuit) : Circuit C.width :=
  Circuit.ofCodes C.width (C.gates.map HTOFGate.toGateCode)

end HTOFCircuit

/-- Polynomial-time constructors for `HTOFGate` and `HTOFCircuit`. -/
private theorem computableInPolyTime_htof_h {γ : Type} {encIn : γ ↪ List Bool} {t : γ → ℕ}
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun c => HTOFGate.h (t c)) encIn HTOFGate.enc := by
  change ComputableInPolyTime
    (fun c => ((true, 0, 0, t c) : Bool × ℕ × ℕ × ℕ)) encIn
    (encPair encBool (encPair encUnary (encPair encUnary encUnary)))
  fun_prop

private theorem computableInPolyTime_htof_tof {γ : Type} {encIn : γ ↪ List Bool}
    {c₁ c₂ t : γ → ℕ}
    (h1 : ComputableInPolyTime c₁ encIn encUnary)
    (h2 : ComputableInPolyTime c₂ encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun c => HTOFGate.tof (c₁ c) (c₂ c) (t c)) encIn HTOFGate.enc := by
  change ComputableInPolyTime
    (fun c => ((false, c₁ c, c₂ c, t c) : Bool × ℕ × ℕ × ℕ)) encIn
    (encPair encBool (encPair encUnary (encPair encUnary encUnary)))
  fun_prop

private theorem computableInPolyTime_htofCircuit_mk {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → ℕ} {gs : γ → List HTOFGate}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hgs : ComputableInPolyTime gs encIn (encList HTOFGate.enc)) :
    ComputableInPolyTime (fun c => HTOFCircuit.mk (w c) (gs c)) encIn HTOFCircuit.enc := by
  change ComputableInPolyTime (fun c => (w c, gs c)) encIn
    (encPair encUnary (encList HTOFGate.enc))
  exact hw.prod hgs

/-! ### Barenco Lemma 7.2: Dirty-ancilla multi-controlled NOT (`mcxDirty`) -/

/-- Downward cascade of Toffoli gates for the V-circuit of Barenco et al. (1995) Lemma 7.2. -/
@[expose] def vDown (cs anc : List ℕ) : List HTOFGate :=
  (List.range (cs.length - 3)).map fun j =>
    HTOFGate.tof (cs.getD (j + 2) 0) (anc.getD j 0) (anc.getD (j + 1) 0)

/-- Self-inverse half-circuit of Barenco et al. Lemma 7.2: `vDown.reverse ++ [base] ++ vDown`. -/
@[expose] def vHalf (cs anc : List ℕ) : List HTOFGate :=
  (vDown cs anc).reverse ++
    [HTOFGate.tof (cs.getD 0 0) (cs.getD 1 0) (anc.getD 0 0)] ++
    vDown cs anc

/-- Dirty-ancilla multi-controlled NOT $\Lambda^k X$ (`k = cs.length ≥ 2`) using `4k - 8` pure
`TOF` gates and `k - 2` dirty ancillas from `anc`. -/
@[expose] def mcxDirty (cs : List ℕ) (t : ℕ) (anc : List ℕ) : List HTOFGate :=
  if cs.length = 2 then
    [HTOFGate.tof (cs.getD 0 0) (cs.getD 1 0) t]
  else if 3 ≤ cs.length then
    let top := HTOFGate.tof (cs.getD (cs.length - 1) 0) (anc.getD (cs.length - 3) 0) t
    let h := vHalf cs anc
    [top] ++ h ++ [top] ++ h
  else
    []

/-- Classical helper: every `HTOFGate.tof` in a list translates to a classical `GateCode`. -/
private theorem isClassical_map_toGateCode_of_tof {W : ℕ} {gs : List HTOFGate}
    (h : ∀ g ∈ gs, g.WellFormed W ∧ ∃ c₁ c₂ t, g = HTOFGate.tof c₁ c₂ t) :
    GateCode.IsClassical W (gs.map HTOFGate.toGateCode) := by
  intro gc hgc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgc
  obtain ⟨hwf, c₁, c₂, t, rfl⟩ := h g hg
  exact ⟨rfl, hwf.toGateCode_wellFormed⟩

private theorem vDown_tof_wf {W : ℕ} {cs anc : List ℕ}
    (hcs : 3 ≤ cs.length) (hanc : cs.length - 2 ≤ anc.length)
    (hnd : (cs ++ anc.take (cs.length - 2)).Nodup)
    (hlt_cs : ∀ c ∈ cs, c < W) (hlt_anc : ∀ a ∈ anc.take (cs.length - 2), a < W) :
    ∀ g ∈ vDown cs anc, g.WellFormed W ∧ ∃ c₁ c₂ t, g = HTOFGate.tof c₁ c₂ t := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  rw [List.mem_range] at hj
  have h1 : j + 2 < cs.length := by omega
  have h2 : j < cs.length - 2 := by omega
  have h3 : j + 1 < cs.length - 2 := by omega
  have hnd_pair := List.nodup_append.mp hnd
  have hmem_c : cs.getD (j + 2) 0 ∈ cs := by
    rw [list_getD_eq_getElem _ _ h1]; exact List.getElem_mem h1
  have hmem_a1 : anc.getD j 0 ∈ anc.take (cs.length - 2) := by
    rw [list_getD_eq_getElem _ _ (by omega)]
    have : anc[j]'(by omega) = (anc.take (cs.length - 2))[j]'(by simp; omega) := by simp
    rw [this]; exact List.getElem_mem _
  have hmem_a2 : anc.getD (j + 1) 0 ∈ anc.take (cs.length - 2) := by
    rw [list_getD_eq_getElem _ _ (by omega)]
    have : anc[j + 1]'(by omega) = (anc.take (cs.length - 2))[j + 1]'(by simp; omega) := by simp
    rw [this]; exact List.getElem_mem _
  have hne_ca1 : cs.getD (j + 2) 0 ≠ anc.getD j 0 := hnd_pair.2.2 _ hmem_c _ hmem_a1
  have hne_ca2 : cs.getD (j + 2) 0 ≠ anc.getD (j + 1) 0 := hnd_pair.2.2 _ hmem_c _ hmem_a2
  have hne_a12 : anc.getD j 0 ≠ anc.getD (j + 1) 0 := by
    rw [list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega)]
    intro hEq
    have hnd_anc := hnd_pair.2.1
    have hEq' : (anc.take (cs.length - 2))[j]'(by simp; omega) =
        (anc.take (cs.length - 2))[j + 1]'(by simp; omega) := by simpa using hEq
    have := (List.Nodup.getElem_inj_iff hnd_anc).mp hEq'
    omega
  exact ⟨⟨hlt_cs _ hmem_c, hlt_anc _ hmem_a1, hlt_anc _ hmem_a2, hne_ca1, hne_ca2, hne_a12⟩,
    _, _, _, rfl⟩

theorem mcxDirty_wellFormed_and_tof {W : ℕ} {cs anc : List ℕ} {t : ℕ}
    (hcs : 2 ≤ cs.length) (hanc : cs.length - 2 ≤ anc.length)
    (hnd : (cs ++ [t] ++ anc.take (cs.length - 2)).Nodup)
    (hlt_cs : ∀ c ∈ cs, c < W) (hlt_t : t < W)
    (hlt_anc : ∀ a ∈ anc.take (cs.length - 2), a < W) :
    ∀ g ∈ mcxDirty cs t anc, g.WellFormed W ∧ ∃ c₁ c₂ t', g = HTOFGate.tof c₁ c₂ t' := by
  have hnd1 := List.nodup_append.mp hnd
  have hnd2 := List.nodup_append.mp hnd1.1
  have hnd_cs : cs.Nodup := hnd2.1
  have hnd_ca : (cs ++ anc.take (cs.length - 2)).Nodup :=
    List.nodup_append.mpr ⟨hnd_cs, hnd1.2.1, fun a ha b hb =>
      hnd1.2.2 a (List.mem_append_left _ ha) b hb⟩
  unfold mcxDirty
  split_ifs with hlen2 hlen3
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    have hmem0 : cs.getD 0 0 ∈ cs := by
      rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hmem1 : cs.getD 1 0 ∈ cs := by
      rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have h01 : cs.getD 0 0 ≠ cs.getD 1 0 := by
      rw [list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega)]
      intro hEq
      have := (List.Nodup.getElem_inj_iff hnd_cs).mp hEq
      omega
    have h0t : cs.getD 0 0 ≠ t := hnd2.2.2 _ hmem0 _ (List.mem_singleton_self t)
    have h1t : cs.getD 1 0 ≠ t := hnd2.2.2 _ hmem1 _ (List.mem_singleton_self t)
    exact ⟨⟨hlt_cs _ hmem0, hlt_cs _ hmem1, hlt_t, h01, h0t, h1t⟩, _, _, _, rfl⟩
  · have hvDown := vDown_tof_wf hlen3 hanc hnd_ca hlt_cs hlt_anc
    have hbase : (HTOFGate.tof (cs.getD 0 0) (cs.getD 1 0) (anc.getD 0 0)).WellFormed W ∧
        ∃ c₁ c₂ t', HTOFGate.tof (cs.getD 0 0) (cs.getD 1 0) (anc.getD 0 0) =
          HTOFGate.tof c₁ c₂ t' := by
      have hmem0 : cs.getD 0 0 ∈ cs := by
        rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have hmem1 : cs.getD 1 0 ∈ cs := by
        rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have hmema : anc.getD 0 0 ∈ anc.take (cs.length - 2) := by
        rw [list_getD_eq_getElem _ _ (by omega)]
        have : anc[0]'(by omega) = (anc.take (cs.length - 2))[0]'(by simp; omega) := by simp
        rw [this]; exact List.getElem_mem _
      have h01 : cs.getD 0 0 ≠ cs.getD 1 0 := by
        rw [list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega)]
        intro hEq; have := (List.Nodup.getElem_inj_iff hnd_cs).mp hEq; omega
      have h0a : cs.getD 0 0 ≠ anc.getD 0 0 := (List.nodup_append.mp hnd_ca).2.2 _ hmem0 _ hmema
      have h1a : cs.getD 1 0 ≠ anc.getD 0 0 := (List.nodup_append.mp hnd_ca).2.2 _ hmem1 _ hmema
      exact ⟨⟨hlt_cs _ hmem0, hlt_cs _ hmem1, hlt_anc _ hmema, h01, h0a, h1a⟩, _, _, _, rfl⟩
    have htop : (HTOFGate.tof (cs.getD (cs.length - 1) 0) (anc.getD (cs.length -
      3) 0) t).WellFormed W ∧
        ∃ c₁ c₂ t', HTOFGate.tof (cs.getD (cs.length - 1) 0) (anc.getD (cs.length - 3) 0) t =
          HTOFGate.tof c₁ c₂ t' := by
      have hmemc : cs.getD (cs.length - 1) 0 ∈ cs := by
        rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have hmema : anc.getD (cs.length - 3) 0 ∈ anc.take (cs.length - 2) := by
        rw [list_getD_eq_getElem _ _ (by omega)]
        have : anc[cs.length - 3]'(by omega) =
            (anc.take (cs.length - 2))[cs.length - 3]'(by simp; omega) := by simp
        rw [this]; exact List.getElem_mem _
      have hca : cs.getD (cs.length - 1) 0 ≠ anc.getD (cs.length - 3) 0 :=
        (List.nodup_append.mp hnd_ca).2.2 _ hmemc _ hmema
      have hct : cs.getD (cs.length - 1) 0 ≠ t :=
        hnd2.2.2 _ hmemc _ (List.mem_singleton_self t)
      have hat : anc.getD (cs.length - 3) 0 ≠ t :=
        (hnd1.2.2 _ (List.mem_append_right _ (List.mem_singleton_self t)) _ hmema).symm
      exact ⟨⟨hlt_cs _ hmemc, hlt_anc _ hmema, hlt_t, hca, hct, hat⟩, _, _, _, rfl⟩
    intro g hg
    simp only [vHalf, List.mem_append, List.mem_singleton, List.mem_reverse] at hg
    rcases hg with ((((rfl | ((hg | rfl) | hg)) | rfl) | ((hg | rfl) | hg)))
    all_goals first | exact htop | exact hbase | exact hvDown g hg
  · omega

theorem isClassical_mcxDirty {W : ℕ} {cs anc : List ℕ} {t : ℕ}
    (hcs : 2 ≤ cs.length) (hanc : cs.length - 2 ≤ anc.length)
    (hnd : (cs ++ [t] ++ anc.take (cs.length - 2)).Nodup)
    (hlt_cs : ∀ c ∈ cs, c < W) (hlt_t : t < W)
    (hlt_anc : ∀ a ∈ anc.take (cs.length - 2), a < W) :
    GateCode.IsClassical W ((mcxDirty cs t anc).map HTOFGate.toGateCode) :=
  isClassical_map_toGateCode_of_tof (mcxDirty_wellFormed_and_tof hcs hanc hnd hlt_cs hlt_t hlt_anc)

/-- Key invariant of `vHalf`: it toggles `anc[k-3]` by the AND of `cs[0..k-2]` and is its own
inverse (`vHalf.reverse = vHalf`). -/
private theorem vHalf_reverse (cs anc : List ℕ) : (vHalf cs anc).reverse = vHalf cs anc := by
  simp [vHalf, List.append_assoc]

/-- Action of a prefix of `vDown` on `anc[m]`: for `0 ≤ m ≤ cs.length - 3`, running
`(vDown.take m).reverse ++ [base] ++ (vDown.take m)` toggles `anc[m]` by the AND of the first
`m + 2` controls in `cs`. -/
private theorem readBit_vHalf_prefix {W : ℕ} {cs anc : List ℕ}
    (hcs : 3 ≤ cs.length) (hanc : cs.length - 2 ≤ anc.length)
    (hnd : (cs ++ anc.take (cs.length - 2)).Nodup)
    (hlt_anc : ∀ a ∈ anc.take (cs.length - 2), a < W)
    (m : ℕ) (hm : m ≤ cs.length - 3) (X : Fin W → Bool) :
    let d := (vDown cs anc).take m
    let seq := d.reverse ++ [HTOFGate.tof (cs.getD 0 0) (cs.getD 1 0) (anc.getD 0 0)] ++ d
    readBit (GateCode.classicalRun (seq.map HTOFGate.toGateCode) X) (anc.getD m 0) =
      (readBit X (anc.getD m 0) ^^ (cs.take (m + 2)).all (readBit X)) := by
  have hnd_pair := List.nodup_append.mp hnd
  have hnd_anc := hnd_pair.2.1
  induction m generalizing X with
  | zero =>
    have hlt_a0 : anc.getD 0 0 < W := by
      apply hlt_anc
      rw [list_getD_eq_getElem _ _ (by omega)]
      have : anc[0]'(by omega) = (anc.take (cs.length - 2))[0]'(by simp; omega) := by simp
      rw [this]; exact List.getElem_mem _
    have htake2 : cs.take 2 = [cs.getD 0 0, cs.getD 1 0] := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
      match i with
      | 0 => rw [List.getElem_take, List.getElem_cons_zero, list_getD_eq_getElem _ _ (by omega)]
      | 1 => rw [List.getElem_take, List.getElem_cons_succ, List.getElem_cons_zero,
                list_getD_eq_getElem _ _ (by omega)]
    simp only [List.take_zero, List.reverse_nil, List.nil_append, List.append_nil, List.map_cons,
      List.map_nil, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
      GateCode.readBit_classicalStep, HTOFGate.toGateCode, GateCode.target_mk,
      GateCode.controls_mk, htake2, List.all_cons, List.all_nil, Bool.and_true, hlt_a0,
      and_self, decide_true, Bool.true_and]
  | succ m ih =>
    have hm' : m ≤ cs.length - 3 := by omega
    have htake_succ : (vDown cs anc).take (m + 1) =
        (vDown cs anc).take m ++
          [HTOFGate.tof (cs.getD (m + 2) 0) (anc.getD m 0) (anc.getD (m + 1) 0)] := by
      have hlen_v : m < (vDown cs anc).length := by simp [vDown]; omega
      rw [List.take_succ_eq_append_getElem hlen_v]
      simp [vDown]
    set g := HTOFGate.tof (cs.getD (m + 2) 0) (anc.getD m 0) (anc.getD (m + 1) 0)
    set d := (vDown cs anc).take m
    set seq := d.reverse ++ [HTOFGate.tof (cs.getD 0 0) (cs.getD 1 0) (anc.getD 0 0)] ++ d
    have hseq_eq :
        ((vDown cs anc).take (m + 1)).reverse ++
            [HTOFGate.tof (cs.getD 0 0) (cs.getD 1 0) (anc.getD 0 0)] ++
            (vDown cs anc).take (m + 1) =
          [g] ++ seq ++ [g] := by
      rw [htake_succ, List.reverse_append, List.reverse_singleton]
      simp [seq, d, List.append_assoc]
    change readBit (GateCode.classicalRun (((((vDown cs anc).take (m + 1)).reverse ++
        [HTOFGate.tof (cs.getD 0 0) (cs.getD 1 0) (anc.getD 0 0)] ++
        (vDown cs anc).take (m + 1)).map HTOFGate.toGateCode)) X) (anc.getD (m + 1) 0) = _
    rw [hseq_eq, List.map_append, List.map_append, List.map_singleton,
      GateCode.classicalRun_append, GateCode.classicalRun_append,
      GateCode.classicalRun_cons, GateCode.classicalRun_nil]
    set X1 := GateCode.classicalStep g.toGateCode X
    set X2 := GateCode.classicalRun (seq.map HTOFGate.toGateCode) X1
    have hlt_am1 : anc.getD (m + 1) 0 < W := by
      apply hlt_anc
      rw [list_getD_eq_getElem _ _ (by omega)]
      have : anc[m + 1]'(by omega) = (anc.take (cs.length - 2))[m + 1]'(by simp; omega) := by simp
      rw [this]; exact List.getElem_mem _
    have hne_targ (q : ℕ) (hq : q ∈ cs ∨ q = anc.getD (m + 1) 0) :
        ∀ gc ∈ seq.map HTOFGate.toGateCode, gc.2.1 ≠ q := by
      intro gc hgc
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hgc
      have hidx : d = (List.range m).map fun j =>
          HTOFGate.tof (cs.getD (j + 2) 0) (anc.getD j 0) (anc.getD (j + 1) 0) := by
        dsimp only [d]
        rw [vDown, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
      have htarget_in : ∃ k ≤ m, h.toGateCode.2.1 = anc.getD k 0 := by
        simp only [seq, List.mem_append, List.mem_reverse, List.mem_singleton] at hh
        rcases hh with (hh | rfl) | hh
        · rw [hidx] at hh
          obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hh
          rw [List.mem_range] at hj'
          exact ⟨j' + 1, by omega, rfl⟩
        · exact ⟨0, Nat.zero_le m, rfl⟩
        · rw [hidx] at hh
          obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hh
          rw [List.mem_range] at hj'
          exact ⟨j' + 1, by omega, rfl⟩
      obtain ⟨k, hk, htk⟩ := htarget_in
      rw [htk]
      have hmem_ak : anc.getD k 0 ∈ anc.take (cs.length - 2) := by
        rw [list_getD_eq_getElem _ _ (by omega)]
        have : anc[k]'(by omega) = (anc.take (cs.length - 2))[k]'(by simp; omega) := by simp
        rw [this]; exact List.getElem_mem _
      rcases hq with hq | rfl
      · exact (hnd_pair.2.2 _ hq _ hmem_ak).symm
      · rw [list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega)]
        intro hEq
        have hEq' : (anc.take (cs.length - 2))[k]'(by simp; omega) =
            (anc.take (cs.length - 2))[m + 1]'(by simp; omega) := by simpa using hEq
        have := (List.Nodup.getElem_inj_iff hnd_anc).mp hEq'
        omega
    have hX1_c : ∀ c ∈ cs, readBit X1 c = readBit X c := by
      intro c hc
      dsimp only [X1]
      rw [GateCode.readBit_classicalStep]
      have hmema : anc.getD (m + 1) 0 ∈ anc.take (cs.length - 2) := by
        rw [list_getD_eq_getElem _ _ (by omega)]
        have : anc[m + 1]'(by omega) = (anc.take (cs.length - 2))[m + 1]'(by simp; omega) := by simp
        rw [this]; exact List.getElem_mem _
      have hne : c ≠ anc.getD (m + 1) 0 := hnd_pair.2.2 _ hc _ hmema
      simp only [g, HTOFGate.toGateCode, GateCode.target_mk, hne, false_and, decide_false,
        Bool.false_and, Bool.xor_false]
    have hX1_am : readBit X1 (anc.getD m 0) = readBit X (anc.getD m 0) := by
      dsimp only [X1]
      rw [GateCode.readBit_classicalStep]
      have hne : anc.getD m 0 ≠ anc.getD (m + 1) 0 := by
        rw [list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega)]
        intro hEq
        have hEq' : (anc.take (cs.length - 2))[m]'(by simp; omega) =
            (anc.take (cs.length - 2))[m + 1]'(by simp; omega) := by simpa using hEq
        have := (List.Nodup.getElem_inj_iff hnd_anc).mp hEq'
        omega
      simp only [g, HTOFGate.toGateCode, GateCode.target_mk, hne, false_and, decide_false,
        Bool.false_and, Bool.xor_false]
    have hX1_am1 : readBit X1 (anc.getD (m + 1) 0) =
        (readBit X (anc.getD (m + 1) 0) ^^ (readBit X (cs.getD (m + 2) 0) &&
          readBit X (anc.getD m 0))) := by
      dsimp only [X1]
      rw [GateCode.readBit_classicalStep]
      simp only [g, HTOFGate.toGateCode, GateCode.target_mk, GateCode.controls_mk, hlt_am1,
        and_self, decide_true, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
    have hX2_am1 : readBit X2 (anc.getD (m + 1) 0) = readBit X1 (anc.getD (m + 1) 0) :=
      GateCode.readBit_classicalRun_of_forall_ne (hne_targ _ (Or.inr rfl)) X1
    have hX2_cm2 : readBit X2 (cs.getD (m + 2) 0) = readBit X (cs.getD (m + 2) 0) := by
      have hmem : cs.getD (m + 2) 0 ∈ cs := by
        rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      rw [GateCode.readBit_classicalRun_of_forall_ne (hne_targ _ (Or.inl hmem)) X1, hX1_c _ hmem]
    have hX2_am : readBit X2 (anc.getD m 0) =
        (readBit X (anc.getD m 0) ^^ (cs.take (m + 2)).all (readBit X)) := by
      have h1 := ih hm' X1
      have hall : (cs.take (m + 2)).all (readBit X1) = (cs.take (m + 2)).all (readBit X) := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        exact forall₂_congr fun c hc => by rw [hX1_c c (List.mem_of_mem_take hc)]
      simpa only [X2, seq, d, hX1_am, hall] using h1
    have htake_succ_cs : cs.take (m + 3) = cs.take (m + 2) ++ [cs.getD (m + 2) 0] := by
      rw [List.take_succ_eq_append_getElem (by omega), list_getD_eq_getElem _ _ (by omega)]
    rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
    simp only [show g.toGateCode.target = anc.getD (m + 1) 0 from rfl,
      show g.toGateCode.controls = [cs.getD (m + 2) 0, anc.getD m 0] from rfl, hlt_am1,
      and_self, decide_true, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
    rw [show GateCode.classicalRun (List.map HTOFGate.toGateCode seq)
        (GateCode.classicalStep g.toGateCode X) = X2 from rfl,
      hX2_am1, hX1_am1, hX2_cm2, hX2_am, htake_succ_cs]
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    cases readBit X (anc.getD (m + 1) 0) <;>
      cases readBit X (cs.getD (m + 2) 0) <;>
      cases readBit X (anc.getD m 0) <;>
      cases (cs.take (m + 2)).all (readBit X) <;> rfl

/-- **Barenco et al. (1995) Lemma 7.2**: `mcxDirty cs t anc` acts as exact $\Lambda^k X$ on target
`t` and restores ALL other qubits (including all dirty ancillas!) on EVERY basis state `X`. -/
theorem readBit_classicalRun_mcxDirty {W : ℕ} {cs anc : List ℕ} {t : ℕ}
    (hcs : 2 ≤ cs.length) (hanc : cs.length - 2 ≤ anc.length)
    (hnd : (cs ++ [t] ++ anc.take (cs.length - 2)).Nodup)
    (hlt_cs : ∀ c ∈ cs, c < W) (hlt_t : t < W)
    (hlt_anc : ∀ a ∈ anc.take (cs.length - 2), a < W) (X : Fin W → Bool) (q : ℕ) :
    readBit (GateCode.classicalRun ((mcxDirty cs t anc).map HTOFGate.toGateCode) X) q =
      if q = t then readBit X t ^^ cs.all (readBit X) else readBit X q := by
  have hnd1 := List.nodup_append.mp hnd
  have hnd2 := List.nodup_append.mp hnd1.1
  have hnd_cs : cs.Nodup := hnd2.1
  have hnd_ca : (cs ++ anc.take (cs.length - 2)).Nodup :=
    List.nodup_append.mpr ⟨hnd_cs, hnd1.2.1, fun a ha b hb =>
      hnd1.2.2 a (List.mem_append_left _ ha) b hb⟩
  by_cases hlen2 : cs.length = 2
  · simp only [mcxDirty, hlen2, ↓reduceIte]
    have hcs_eq : cs = [cs.getD 0 0, cs.getD 1 0] := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
      match i with
      | 0 => rw [List.getElem_cons_zero, list_getD_eq_getElem _ _ (by omega)]
      | 1 => rw [List.getElem_cons_succ, List.getElem_cons_zero,
                list_getD_eq_getElem _ _ (by omega)]
    rw [List.map_singleton, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
      GateCode.readBit_classicalStep]
    simp only [HTOFGate.toGateCode, GateCode.target_mk, GateCode.controls_mk, hlt_t, and_true,
      List.all_cons, List.all_nil, Bool.and_true]
    by_cases hqt : q = t
    · subst hqt
      conv_rhs => rw [hcs_eq]
      simp
    · simp [hqt]
  · have hlen3 : 3 ≤ cs.length := by omega
    simp only [mcxDirty, hlen2, hlen3, ↓reduceIte]
    set top := HTOFGate.tof (cs.getD (cs.length - 1) 0) (anc.getD (cs.length - 3) 0) t
    set h := vHalf cs anc
    have hv_cl : GateCode.IsClassical W (h.map HTOFGate.toGateCode) := by
      have hwf := mcxDirty_wellFormed_and_tof hcs hanc hnd hlt_cs hlt_t hlt_anc
      refine isClassical_map_toGateCode_of_tof fun g hg => hwf g ?_
      simp only [mcxDirty, hlen2, hlen3, ↓reduceIte, List.mem_append]
      exact Or.inr hg
    have hv_rev : (h.map HTOFGate.toGateCode).reverse = h.map HTOFGate.toGateCode := by
      rw [← List.map_reverse, vHalf_reverse]
    have hne_t : ∀ gc ∈ h.map HTOFGate.toGateCode, gc.2.1 ≠ t := by
      intro gc hgc
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgc
      have hmem_a : g.toGateCode.2.1 ∈ anc.take (cs.length - 2) := by
        simp only [h, vHalf, List.mem_append, List.mem_reverse, List.mem_singleton] at hg
        rcases hg with (hg | rfl) | hg
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
          rw [List.mem_range] at hj
          rw [HTOFGate.toGateCode, list_getD_eq_getElem _ _ (by omega)]
          have : anc[j + 1]'(by omega) = (anc.take (cs.length - 2))[j + 1]'(by simp; omega) := by
            simp
          rw [this]; exact List.getElem_mem _
        · rw [HTOFGate.toGateCode, list_getD_eq_getElem _ _ (by omega)]
          have : anc[0]'(by omega) = (anc.take (cs.length - 2))[0]'(by simp; omega) := by simp
          rw [this]; exact List.getElem_mem _
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
          rw [List.mem_range] at hj
          rw [HTOFGate.toGateCode, list_getD_eq_getElem _ _ (by omega)]
          have : anc[j + 1]'(by omega) = (anc.take (cs.length - 2))[j + 1]'(by simp; omega) := by
            simp
          rw [this]; exact List.getElem_mem _
      exact (hnd1.2.2 _ (List.mem_append_right _ (List.mem_singleton_self t)) _ hmem_a).symm
    have hnot_ctrl_t : ∀ gc ∈ h.map HTOFGate.toGateCode, t ∉ gc.2.2 := by
      intro gc hgc
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgc
      have hmem_ca : ∀ w ∈ g.toGateCode.2.2, w ∈ cs ∨ w ∈ anc.take (cs.length - 2) := by
        simp only [h, vHalf, List.mem_append, List.mem_reverse, List.mem_singleton] at hg
        rcases hg with (hg | rfl) | hg
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
          rw [List.mem_range] at hj
          intro w hw
          simp only [HTOFGate.toGateCode, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · left; rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          · right; rw [list_getD_eq_getElem _ _ (by omega)]
            have : anc[j]'(by omega) = (anc.take (cs.length - 2))[j]'(by simp; omega) := by simp
            rw [this]; exact List.getElem_mem _
        · intro w hw
          simp only [HTOFGate.toGateCode, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · left; rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          · left; rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
          rw [List.mem_range] at hj
          intro w hw
          simp only [HTOFGate.toGateCode, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · left; rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          · right; rw [list_getD_eq_getElem _ _ (by omega)]
            have : anc[j]'(by omega) = (anc.take (cs.length - 2))[j]'(by simp; omega) := by simp
            rw [this]; exact List.getElem_mem _
      intro ht_mem
      rcases hmem_ca t ht_mem with ht_cs | ht_anc
      · exact hnd2.2.2 t ht_cs t (List.mem_singleton_self t) rfl
      · exact hnd1.2.2 t (List.mem_append_right _ (List.mem_singleton_self t)) t ht_anc rfl
    -- `h` commutes with any update to wire `t`!
    have hcomm_t (Y : Fin W → Bool) (b : Bool) :
        GateCode.classicalRun (h.map HTOFGate.toGateCode) (Function.update Y ⟨t, hlt_t⟩ b) =
          Function.update (GateCode.classicalRun (h.map HTOFGate.toGateCode) Y) ⟨t, hlt_t⟩ b := by
      have hstep : ∀ (gs : List GateCode),
          (∀ gc ∈ gs, gc.2.1 ≠ t ∧ t ∉ gc.2.2) →
          ∀ (Z : Fin W → Bool),
            GateCode.classicalRun gs (Function.update Z ⟨t, hlt_t⟩ b) =
              Function.update (GateCode.classicalRun gs Z) ⟨t, hlt_t⟩ b := by
        intro gs hgs
        induction gs with
        | nil => intro Z; rfl
        | cons gc gs ih =>
          intro Z
          obtain ⟨⟨hnt, hnc⟩, hgs'⟩ := List.forall_mem_cons.mp hgs
          rw [GateCode.classicalRun_cons, GateCode.classicalRun_cons, ← ih hgs']
          congr 1
          refine funext_readBit fun r => ?_
          rw [GateCode.readBit_classicalStep]
          by_cases hrt : r = t
          · subst hrt
            have hnt' : r ≠ gc.target := hnt.symm
            simp [hnt', readBit_of_lt _ hlt_t]
          · have hneq : ∀ w ∈ gc.controls,
                readBit (Function.update Z ⟨t, hlt_t⟩ b) w = readBit Z w := by
              intro w hw
              have hwt : w ≠ t := fun hEq => hnc (hEq ▸ hw)
              by_cases hwW : w < W
              · rw [readBit_of_lt _ hwW, readBit_of_lt _ hwW,
                  Function.update_of_ne (fun hEq => hwt (congrArg Fin.val hEq))]
              · rw [readBit_of_le _ (not_lt.mp hwW), readBit_of_le _ (not_lt.mp hwW)]
            have hall : gc.controls.all (readBit (Function.update Z ⟨t, hlt_t⟩ b)) =
                gc.controls.all (readBit Z) := by
              rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
              exact forall₂_congr fun w hw => by rw [hneq w hw]
            by_cases hrW : r < W
            · rw [readBit_of_lt (Function.update Z ⟨t, hlt_t⟩ b) hrW,
                Function.update_of_ne (fun hEq => hrt (congrArg Fin.val hEq)),
                readBit_of_lt (Function.update (GateCode.classicalStep gc Z) ⟨t, hlt_t⟩ b) hrW,
                Function.update_of_ne (fun hEq => hrt (congrArg Fin.val hEq)),
                ← readBit_of_lt (GateCode.classicalStep gc Z) hrW,
                GateCode.readBit_classicalStep, ← readBit_of_lt Z hrW, hall]
            · rw [readBit_of_le _ (not_lt.mp hrW), readBit_of_le _ (not_lt.mp hrW)]
              have hr_neq : ¬ (r = gc.target ∧ gc.target < W) := fun ⟨h1, h2⟩ => hrW (h1 ▸ h2)
              simp [hr_neq]
      exact hstep _ (fun gc hgc => ⟨hne_t gc hgc, hnot_ctrl_t gc hgc⟩) Y
    have hstep_top (Y : Fin W → Bool) :
        GateCode.classicalStep top.toGateCode Y =
          Function.update Y ⟨t, hlt_t⟩
            (Y ⟨t, hlt_t⟩ ^^ (readBit Y (cs.getD (cs.length - 1) 0) &&
              readBit Y (anc.getD (cs.length - 3) 0))) := by
      simp [top, HTOFGate.toGateCode, GateCode.classicalStep, hlt_t]
    rw [List.map_append, List.map_append, List.map_append, List.map_singleton,
      GateCode.classicalRun_append, GateCode.classicalRun_append, GateCode.classicalRun_append,
      GateCode.classicalRun_cons, GateCode.classicalRun_nil,
      GateCode.classicalRun_cons, GateCode.classicalRun_nil]
    rw [hstep_top X, hcomm_t, hstep_top, Function.update_idem, hcomm_t]
    have hhh : GateCode.classicalRun (h.map HTOFGate.toGateCode)
        (GateCode.classicalRun (h.map HTOFGate.toGateCode) X) = X := by
      have hinv : GateCode.classicalUnrun (h.map HTOFGate.toGateCode).reverse
          (GateCode.classicalRun (h.map HTOFGate.toGateCode) X) = X := by
        rw [hv_rev]
        exact GateCode.classicalUnrun_classicalRun hv_cl X
      rwa [GateCode.classicalUnrun_reverse] at hinv
    rw [hhh]
    by_cases hqt : q = t
    · subst q
      rw [readBit_of_lt _ hlt_t, Function.update_self, Function.update_self]
      simp only [↓reduceIte]
      set Yh := GateCode.classicalRun (h.map HTOFGate.toGateCode) X
      have hmem_last : cs.getD (cs.length - 1) 0 ∈ cs := by
        rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      have hYh_c : readBit Yh (cs.getD (cs.length - 1) 0) =
          readBit X (cs.getD (cs.length - 1) 0) := by
        refine GateCode.readBit_classicalRun_of_forall_ne (fun gc hgc => ?_) X
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgc
        have hmem_a : g.toGateCode.2.1 ∈ anc.take (cs.length - 2) := by
          simp only [h, vHalf, List.mem_append, List.mem_reverse, List.mem_singleton] at hg
          rcases hg with (hg | rfl) | hg
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
            rw [List.mem_range] at hj
            rw [HTOFGate.toGateCode, list_getD_eq_getElem _ _ (by omega)]
            have : anc[j + 1]'(by omega) = (anc.take (cs.length - 2))[j + 1]'(by simp; omega) := by
              simp
            rw [this]; exact List.getElem_mem _
          · rw [HTOFGate.toGateCode, list_getD_eq_getElem _ _ (by omega)]
            have : anc[0]'(by omega) = (anc.take (cs.length - 2))[0]'(by simp; omega) := by simp
            rw [this]; exact List.getElem_mem _
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
            rw [List.mem_range] at hj
            rw [HTOFGate.toGateCode, list_getD_eq_getElem _ _ (by omega)]
            have : anc[j + 1]'(by omega) = (anc.take (cs.length - 2))[j + 1]'(by simp; omega) := by
              simp
            rw [this]; exact List.getElem_mem _
        exact ((List.nodup_append.mp hnd_ca).2.2 _ hmem_last _ hmem_a).symm
      have hYh_a : readBit Yh (anc.getD (cs.length - 3) 0) =
          (readBit X (anc.getD (cs.length - 3) 0) ^^ (cs.take (cs.length -
            1)).all (readBit X)) := by
        have htake_all : (vDown cs anc).take (cs.length - 3) = vDown cs anc :=
          List.take_of_length_le (by simp [vDown])
        have := readBit_vHalf_prefix hlen3 hanc hnd_ca hlt_anc (cs.length - 3) le_rfl X
        rw [htake_all, show cs.length - 3 + 2 = cs.length - 1 by omega] at this
        exact this
      have hupd_c : readBit (Function.update Yh ⟨t, hlt_t⟩
          (X ⟨t, hlt_t⟩ ^^ (readBit X (cs.getD (cs.length - 1) 0) &&
            readBit X (anc.getD (cs.length - 3) 0)))) (cs.getD (cs.length - 1) 0) =
          readBit Yh (cs.getD (cs.length - 1) 0) := by
        have hne : cs.getD (cs.length - 1) 0 ≠ t :=
          hnd2.2.2 _ hmem_last _ (List.mem_singleton_self t)
        have hlt_c := hlt_cs _ hmem_last
        rw [readBit_of_lt _ hlt_c, readBit_of_lt Yh hlt_c,
          Function.update_of_ne (fun hEq => hne (congrArg Fin.val hEq))]
      have hupd_a : readBit (Function.update Yh ⟨t, hlt_t⟩
          (X ⟨t, hlt_t⟩ ^^ (readBit X (cs.getD (cs.length - 1) 0) &&
            readBit X (anc.getD (cs.length - 3) 0)))) (anc.getD (cs.length - 3) 0) =
          readBit Yh (anc.getD (cs.length - 3) 0) := by
        have hmema : anc.getD (cs.length - 3) 0 ∈ anc.take (cs.length - 2) := by
          rw [list_getD_eq_getElem _ _ (by omega)]
          have : anc[cs.length - 3]'(by omega) =
              (anc.take (cs.length - 2))[cs.length - 3]'(by simp; omega) := by simp
          rw [this]; exact List.getElem_mem _
        have hne : anc.getD (cs.length - 3) 0 ≠ t :=
          (hnd1.2.2 _ (List.mem_append_right _ (List.mem_singleton_self t)) _ hmema).symm
        have hlt_a := hlt_anc _ hmema
        rw [readBit_of_lt _ hlt_a, readBit_of_lt Yh hlt_a,
          Function.update_of_ne (fun hEq => hne (congrArg Fin.val hEq))]
      have hcs_split : cs = cs.take (cs.length - 1) ++ [cs.getD (cs.length - 1) 0] := by
        have h := List.take_succ_eq_append_getElem (l := cs) (i := cs.length - 1) (by omega)
        rw [show cs.length - 1 + 1 = cs.length by omega, List.take_length,
          ← list_getD_eq_getElem _ _ (by omega)] at h
        exact h
      rw [hupd_c, hupd_a, hYh_c, hYh_a, ← readBit_fin X ⟨t, hlt_t⟩]
      conv_rhs => rw [hcs_split, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      cases readBit X t <;> cases readBit X (cs.getD (cs.length - 1) 0) <;>
        cases readBit X (anc.getD (cs.length - 3) 0) <;>
        cases (cs.take (cs.length - 1)).all (readBit X) <;> rfl
    · simp only [hqt, ↓reduceIte]
      by_cases hqW : q < W
      · rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW,
          Function.update_of_ne (fun hEq => hqt (congrArg Fin.val hEq))]
      · rw [readBit_of_le _ (not_lt.mp hqW), readBit_of_le _ (not_lt.mp hqW)]

/-! ### Monomial phase oracle (`monoPhaseOracle`) and balancing polynomial (`balPoly`) -/

/-- Phase oracle for a monomial `S = t :: cs` (`|S| ≥ 3`) via `H_t · mcxDirty cs t anc · H_t`. -/
@[expose] def monoPhaseOracle (S : List ℕ) (anc : List ℕ) : List HTOFGate :=
  match S with
  | t :: cs => [HTOFGate.h t] ++ mcxDirty cs t anc ++ [HTOFGate.h t]
  | [] => []

/-- Helper: conjugating a classical bit-flip on wire `t` controlled by `P` by `H_t` multiplies
every basis amplitude `ψ.ofLp Y` by `if Y t && P Y then -1 else 1`. -/
theorem eval_hadamard_conj_toggle {W t : ℕ} (ht : t < W) {gs : List GateCode}
    (hcl : GateCode.IsClassical W gs) (P : (Fin W → Bool) → Bool)
    (hP_indep : ∀ Y b, P (Function.update Y ⟨t, ht⟩ b) = P Y)
    (hrun : ∀ Y q, readBit (GateCode.classicalRun gs Y) q =
      if q = t then readBit Y t ^^ P Y else readBit Y q)
    (ψ : Qubits W) (Y : Fin W → Bool) :
    (Circuit.eval (Circuit.ofCodes W ([(true, t, [])] ++ gs ++ [(true, t, [])])) ψ).ofLp Y =
      (if (Y ⟨t, ht⟩ && P Y) = true then (-1 : ℂ) else 1) * ψ.ofLp Y := by
  obtain ⟨gH, hgH⟩ : ∃ g, GateCode.toPlacedGate? W (true, t, []) = some g :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨ht, rfl⟩)
  have hH_code : Circuit.ofCodes W [(true, t, [])] = [gH] := by simp [Circuit.ofCodes, hgH]
  have hinv (Z : Fin W → Bool) :
      GateCode.classicalUnrun gs Z = Function.update Z ⟨t, ht⟩ (Z ⟨t, ht⟩ ^^ P Z) := by
    have hrun_Z : GateCode.classicalRun gs (Function.update Z ⟨t, ht⟩ (Z ⟨t, ht⟩ ^^ P Z)) = Z := by
      refine funext_readBit fun q => ?_
      rw [hrun]
      by_cases hqt : q = t
      · subst hqt
        simp only [↓reduceIte]
        rw [readBit_of_lt _ ht, Function.update_self, hP_indep,
          Bool.xor_assoc, Bool.xor_self, Bool.xor_false, readBit_of_lt _ ht]
      · simp only [hqt, ↓reduceIte]
        by_cases hqW : q < W
        · rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW,
            Function.update_of_ne (fun hEq => hqt (congrArg Fin.val hEq))]
        · rw [readBit_of_le _ (not_lt.mp hqW), readBit_of_le _ (not_lt.mp hqW)]
    calc GateCode.classicalUnrun gs Z
        = GateCode.classicalUnrun gs
            (GateCode.classicalRun gs (Function.update Z ⟨t, ht⟩ (Z ⟨t, ht⟩ ^^ P Z))) := by
          rw [hrun_Z]
      _ = Function.update Z ⟨t, ht⟩ (Z ⟨t, ht⟩ ^^ P Z) :=
          GateCode.classicalUnrun_classicalRun hcl _
  have hH_apply (φ : Qubits W) (Z : Fin W → Bool) :
      (gH.eval φ).ofLp Z =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (φ.ofLp (Function.update Z ⟨t, ht⟩ false) +
            (if Z ⟨t, ht⟩ = true then (-1 : ℂ) else 1) *
              φ.ofLp (Function.update Z ⟨t, ht⟩ true)) := by
    have hdec : φ = ∑ x : Fin W → Bool, φ.ofLp x • ket x := by ext z; simp [ket_apply]
    conv_lhs => rw [hdec]
    rw [map_sum]
    simp only [map_smul, GateCode.eval_toPlacedGate_hadamard_ket hgH ht, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, Fintype.sum_bool, WithLp.ofLp_add,
      Pi.add_apply, smul_eq_mul, ket_apply, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte, one_mul]
    let x0 := Function.update Z ⟨t, ht⟩ false
    let x1 := Function.update Z ⟨t, ht⟩ true
    have hne : x0 ≠ x1 := fun h => by
      have := congrFun h ⟨t, ht⟩; simp [x0, x1] at this
    have hsum_b (b : Bool) (c : Bool → ℂ) :
        ∑ x : Fin W → Bool,
          φ.ofLp x * (c (x ⟨t, ht⟩) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (if Z = Function.update x ⟨t, ht⟩ b then 1 else 0))) =
        if Z ⟨t, ht⟩ = b then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (c false * φ.ofLp x0 + c true * φ.ofLp x1)
        else 0 := by
      by_cases hZb : Z ⟨t, ht⟩ = b
      · simp only [hZb, ↓reduceIte]
        have hsupp : ∀ x : Fin W → Bool, x ≠ x0 → x ≠ x1 →
            Z ≠ Function.update x ⟨t, ht⟩ b := by
          intro x hx0 hx1 hEq
          cases hxt : x ⟨t, ht⟩
          · apply hx0; funext i; by_cases hi : i = ⟨t, ht⟩
            · subst hi; simp [x0, hxt]
            · simpa [x0, hi] using (congrFun hEq i).symm
          · apply hx1; funext i; by_cases hi : i = ⟨t, ht⟩
            · subst hi; simp [x1, hxt]
            · simpa [x1, hi] using (congrFun hEq i).symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x1⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase x0).erase x1,
            φ.ofLp x * (c (x ⟨t, ht⟩) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (if Z = Function.update x ⟨t, ht⟩ b then 1 else 0))) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hx1 : x ≠ x1 := (Finset.mem_erase.mp hx).1
          have hx0 : x ≠ x0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp only [hsupp x hx0 hx1, ↓reduceIte, mul_zero]
        have hx0 : Z = Function.update x0 ⟨t, ht⟩ b := by
          funext i; by_cases hi : i = ⟨t, ht⟩ <;> simp [x0, hi, hZb]
        have hx1 : Z = Function.update x1 ⟨t, ht⟩ b := by
          funext i; by_cases hi : i = ⟨t, ht⟩ <;> simp [x1, hi, hZb]
        rw [hrest, add_zero, show x0 ⟨t, ht⟩ = false by simp [x0],
          show x1 ⟨t, ht⟩ = true by simp [x1]]
        simp only [← hx0, ← hx1, ↓reduceIte]
        ring
      · simp only [hZb, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne' : Z ≠ Function.update x ⟨t, ht⟩ b := fun h => by
          have := congrFun h ⟨t, ht⟩; simp [hZb] at this
        simp only [hne', ↓reduceIte, mul_zero]
    have hsp :
        (∑ x : Fin W → Bool,
          φ.ofLp x *
            ((if x ⟨t, ht⟩ = true then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                (if Z = Function.update x ⟨t, ht⟩ true then 1 else 0) +
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                (if Z = Function.update x ⟨t, ht⟩ false then 1 else 0))) =
        (∑ x, φ.ofLp x * ((if x ⟨t, ht⟩ = true then (-1 : ℂ) else 1) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (if Z = Function.update x ⟨t, ht⟩ true then 1 else 0)))) +
        (∑ x, φ.ofLp x * ((1 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (if Z = Function.update x ⟨t, ht⟩ false then 1 else 0)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_; ring
    rw [hsp, hsum_b true (fun b => if b = true then (-1 : ℂ) else 1), hsum_b false (fun _ => 1)]
    cases Z ⟨t, ht⟩ <;> simp [x0, x1]
  rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append,
    hH_code, Circuit.eval_cons, Circuit.eval_nil, hH_apply]
  rw [Circuit.eval_ofCodes_apply hcl, Circuit.eval_ofCodes_apply hcl, hinv, hinv,
    hP_indep, hP_indep, Function.update_self, Function.update_self,
    Function.update_idem, Function.update_idem, Circuit.eval_cons, Circuit.eval_nil,
    hH_apply, hH_apply]
  simp only [Function.update_self, Function.update_idem]
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hY0 : Y ⟨t, ht⟩ = false → Function.update Y ⟨t, ht⟩ false = Y := fun h => by
    funext i; by_cases hi : i = ⟨t, ht⟩ <;> simp [hi, h]
  have hY1 : Y ⟨t, ht⟩ = true → Function.update Y ⟨t, ht⟩ true = Y := fun h => by
    funext i; by_cases hi : i = ⟨t, ht⟩ <;> simp [hi, h]
  cases hYt : Y ⟨t, ht⟩ <;> cases hPY : P Y
  · simp only [hY0 hYt, Bool.xor_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      one_mul, Complex.ofReal_inv]
    linear_combination 2 * ψ.ofLp Y * h2
  · simp only [hY0 hYt, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, one_mul, Complex.ofReal_inv]
    linear_combination 2 * ψ.ofLp Y * h2
  · simp only [hY1 hYt, Bool.xor_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      one_mul, Complex.ofReal_inv]
    linear_combination 2 * ψ.ofLp Y * h2
  · simp only [hY1 hYt, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, Complex.ofReal_inv]
    linear_combination (-2 * ψ.ofLp Y) * h2

theorem eval_monoPhaseOracle {W : ℕ} {t : ℕ} {cs anc : List ℕ}
    (hcs : 2 ≤ cs.length) (hanc : cs.length - 2 ≤ anc.length)
    (hnd : (cs ++ [t] ++ anc.take (cs.length - 2)).Nodup)
    (hlt_cs : ∀ c ∈ cs, c < W) (hlt_t : t < W)
    (hlt_anc : ∀ a ∈ anc.take (cs.length - 2), a < W)
    (ψ : Qubits W) (Y : Fin W → Bool) :
    (Circuit.eval (Circuit.ofCodes W ((monoPhaseOracle (t :: cs) anc).map HTOFGate.toGateCode))
        ψ).ofLp Y =
      (if (t :: cs).all (readBit Y) = true then (-1 : ℂ) else 1) * ψ.ofLp Y := by
  have hnd1 := List.nodup_append.mp hnd
  have hnd2 := List.nodup_append.mp hnd1.1
  have hP_indep : ∀ (Z : Fin W → Bool) (b : Bool),
      cs.all (readBit (Function.update Z ⟨t, hlt_t⟩ b)) = cs.all (readBit Z) := by
    intro Z b
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall₂_congr fun c hc => ?_
    have hct : c ≠ t := hnd2.2.2 c hc t (List.mem_singleton_self t)
    have hlt_c := hlt_cs c hc
    rw [readBit_of_lt _ hlt_c, readBit_of_lt _ hlt_c,
      Function.update_of_ne (fun hEq => hct (congrArg Fin.val hEq))]
  simp only [monoPhaseOracle, List.map_append, List.map_singleton, HTOFGate.toGateCode]
  rw [eval_hadamard_conj_toggle hlt_t (isClassical_mcxDirty hcs hanc hnd hlt_cs hlt_t hlt_anc)
    (fun Z => cs.all (readBit Z)) hP_indep
    (readBit_classicalRun_mcxDirty hcs hanc hnd hlt_cs hlt_t hlt_anc)]
  simp [List.all_cons, readBit_of_lt Y hlt_t]

/-- The 20 monomials (all of degree `3` to `6`) of the balancing polynomial
`B : (Fin 6 → Bool) → Bool`. -/
@[expose] def balPolyMonomials : List (List ℕ) :=
  [[0, 2, 4], [1, 2, 4], [0, 3, 4], [1, 3, 4], [2, 3, 4], [0, 1, 2, 3, 4],
   [0, 2, 5], [1, 2, 5], [0, 3, 5], [1, 3, 5], [2, 3, 5], [0, 1, 2, 3, 5],
   [0, 4, 5], [1, 4, 5], [3, 4, 5], [0, 3, 4, 5], [1, 3, 4, 5], [0, 1, 3, 4, 5],
   [0, 1, 3], [0, 1, 2, 3]]

/-- Evaluation of the 20-monomial balancing polynomial on `z : Fin 6 → Bool`. -/
@[expose] def balPoly (z : Fin 6 → Bool) : Bool :=
  balPolyMonomials.foldl
    (fun acc S => acc ^^ S.all (fun i => if h : i < 6 then z ⟨i, h⟩ else false)) false

private def balPoly6 (b0 b1 b2 b3 b4 b5 : Bool) : Bool :=
  balPoly fun i => match i.1 with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5

private theorem balPoly_eq_balPoly6 (z : Fin 6 → Bool) :
    balPoly z = balPoly6 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := by
  unfold balPoly6
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem balPoly6_top : ∀ b3 b4 b5 : Bool, balPoly6 true true true b3 b4 b5 = false := by
  decide

private theorem balPoly6_sum_off_top :
    (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool, ∑ b5 : Bool,
      if (b0 && b1 && b2) = true then (0 : ℤ)
      else if balPoly6 b0 b1 b2 b3 b4 b5 = true then -1 else 1) = 0 := by
  decide

theorem balPoly_of_top (z : Fin 6 → Bool) (h0 : z 0 = true) (h1 : z 1 = true) (h2 : z 2 = true) :
    balPoly z = false := by
  rw [balPoly_eq_balPoly6, h0, h1, h2]
  exact balPoly6_top (z 3) (z 4) (z 5)

theorem balPoly_sum_off_top :
    (∑ z : Fin 6 → Bool,
      if (z 0 && z 1 && z 2) = true then (0 : ℤ)
      else if balPoly z = true then -1 else 1) = 0 := by
  let e : (Fin 6 → Bool) ≃ Bool × Bool × Bool × Bool × Bool × Bool :=
    { toFun := fun z => (z 0, z 1, z 2, z 3, z 4, z 5)
      invFun := fun ⟨b0, b1, b2, b3, b4, b5⟩ i =>
        match i.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5
      left_inv := fun z => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨b0, b1, b2, b3, b4, b5⟩ => rfl }
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  exact balPoly6_sum_off_top

private theorem balPolyMonomials_props :
    ∀ S ∈ balPolyMonomials,
      ∃ t cs, S = t :: cs ∧ 2 ≤ cs.length ∧ cs.length ≤ 5 ∧ S.Nodup ∧ ∀ i ∈ S, i < 6 := by
  have hdec : ∀ S ∈ balPolyMonomials,
      3 ≤ S.length ∧ S.length ≤ 6 ∧ S.Nodup ∧ ∀ i ∈ S, i < 6 := by decide
  intro S hS
  obtain ⟨h3, h6, hnd, hlt⟩ := hdec S hS
  cases S with
  | nil => simp at h3
  | cons t cs => exact ⟨t, cs, rfl, by simp at h3; omega, by simp at h6; omega, hnd, hlt⟩

/-- Pure `{H, TOF}` phase oracle for `balPoly` on qubits `o, …, o + 5`, using `4` dirty ancillas. -/
@[expose] def balPolyPhaseOracle (o : ℕ) (anc : List ℕ) : List HTOFGate :=
  balPolyMonomials.flatMap fun S => monoPhaseOracle (S.map (o + ·)) anc

theorem balPolyPhaseOracle_wellFormed {W o : ℕ} {anc : List ℕ}
    (ho : o + 6 ≤ W) (hanc : 4 ≤ anc.length) (hnd_anc : (anc.take 4).Nodup)
    (hdisj : ∀ a ∈ anc.take 4, o + 6 ≤ a ∧ a < W) :
    ∀ g ∈ balPolyPhaseOracle o anc, g.WellFormed W := by
  intro g hg
  obtain ⟨S, hS, hgS⟩ := List.mem_flatMap.mp hg
  obtain ⟨t, cs, rfl, hcs2, hcs5, hSnd, hSlt⟩ := balPolyMonomials_props S hS
  simp only [List.map_cons, monoPhaseOracle, List.mem_append, List.mem_singleton] at hgS
  rcases hgS with (rfl | hgS) | rfl
  · exact show o + t < W by have := hSlt t (List.mem_cons_self ..); omega
  · have htake_sub : ∀ a ∈ anc.take ((cs.map (o + ·)).length - 2), a ∈ anc.take 4 := by
      intro a ha
      have hsub := List.take_subset_take_left anc (show (cs.map (o + ·)).length - 2 ≤ 4 by
        simp; omega)
      exact hsub ha
    have hnd_take : (anc.take ((cs.map (o + ·)).length - 2)).Nodup := by
      have hp : anc.take ((cs.map (o + ·)).length - 2) <+: anc.take 4 :=
        List.take_prefix_take_left (by simp; omega)
      exact hnd_anc.sublist hp.sublist
    have hnd_all : ((cs.map (o + ·)) ++ [o + t] ++ anc.take ((cs.map (o +
      ·)).length - 2)).Nodup := by
      have h1 : ((cs.map (o + ·)) ++ [o + t]).Nodup := by
        rw [List.nodup_append]
        have hnd_t := List.nodup_cons.mp hSnd
        refine ⟨hnd_t.2.map (fun _ _ h => by omega), List.nodup_singleton _, ?_⟩
        intro a ha b hb
        obtain rfl := List.mem_singleton.mp hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
        intro hEq; exact hnd_t.1 (show t ∈ cs by rwa [show t = c by omega])
      refine List.nodup_append.mpr ⟨h1, hnd_take, fun a ha b hb => ?_⟩
      have hb' := hdisj b (htake_sub b hb)
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at ha
      rcases ha with ⟨c, hc, rfl⟩ | rfl
      · have := hSlt c (List.mem_cons_of_mem _ hc); omega
      · have := hSlt t (List.mem_cons_self ..); omega
    exact (mcxDirty_wellFormed_and_tof (by simp; omega) (by simp; omega) hnd_all
      (fun c hc => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
        have := hSlt i (List.mem_cons_of_mem _ hi); omega)
      (by have := hSlt t (List.mem_cons_self ..); omega)
      (fun a ha => (hdisj a (htake_sub a ha)).2) g hgS).1
  · exact show o + t < W by have := hSlt t (List.mem_cons_self ..); omega

theorem eval_balPolyPhaseOracle {W o : ℕ} {anc : List ℕ}
    (ho : o + 6 ≤ W) (hanc : 4 ≤ anc.length) (hnd_anc : (anc.take 4).Nodup)
    (hdisj : ∀ a ∈ anc.take 4, o + 6 ≤ a ∧ a < W)
    (ψ : Qubits W) (Y : Fin W → Bool) :
    (Circuit.eval (Circuit.ofCodes W ((balPolyPhaseOracle o anc).map HTOFGate.toGateCode))
        ψ).ofLp Y =
      (if balPoly (fun i : Fin 6 => readBit Y (o + i.1)) = true then (-1 : ℂ) else 1) *
        ψ.ofLp Y := by
  have hgen : ∀ (ms : List (List ℕ)),
      (∀ S ∈ ms, ∃ t cs, S = t :: cs ∧ 2 ≤ cs.length ∧ cs.length ≤ 5 ∧ S.Nodup ∧
        ∀ i ∈ S, i < 6) →
      ∀ (φ : Qubits W) (acc : Bool),
        (if acc = true then (-1 : ℂ) else 1) *
          (Circuit.eval (Circuit.ofCodes W
            ((ms.flatMap fun S => monoPhaseOracle (S.map (o +
              ·)) anc).map HTOFGate.toGateCode)) φ).ofLp Y =
        (if ms.foldl (fun a S => a ^^ S.all (fun i =>
            if h : i < 6 then readBit Y (o + i) else false)) acc = true
          then (-1 : ℂ) else 1) * φ.ofLp Y := by
    intro ms
    induction ms with
    | nil => intro _ φ acc; simp
    | cons S ms ih =>
      intro hms φ acc
      obtain ⟨hS, hms'⟩ := List.forall_mem_cons.mp hms
      obtain ⟨t, cs, rfl, hcs2, hcs5, hSnd, hSlt⟩ := hS
      rw [List.flatMap_cons, List.map_append, Circuit.ofCodes_append, Circuit.eval_append,
        List.foldl_cons]
      have htake_sub : ∀ a ∈ anc.take ((cs.map (o + ·)).length - 2), a ∈ anc.take 4 := fun a ha =>
        List.take_subset_take_left anc (by simp; omega) ha
      have hnd_take : (anc.take ((cs.map (o + ·)).length - 2)).Nodup :=
        hnd_anc.sublist (List.take_prefix_take_left (by simp; omega)).sublist
      have hnd_all : ((cs.map (o + ·)) ++ [o + t] ++ anc.take ((cs.map (o +
        ·)).length - 2)).Nodup := by
        have h1 : ((cs.map (o + ·)) ++ [o + t]).Nodup := by
          rw [List.nodup_append]
          have hnd_t := List.nodup_cons.mp hSnd
          refine ⟨hnd_t.2.map (fun _ _ h => by omega), List.nodup_singleton _, ?_⟩
          intro a ha b hb
          obtain rfl := List.mem_singleton.mp hb
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
          intro hEq; exact hnd_t.1 (show t ∈ cs by rwa [show t = c by omega])
        refine List.nodup_append.mpr ⟨h1, hnd_take, fun a ha b hb => ?_⟩
        have hb' := hdisj b (htake_sub b hb)
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at ha
        rcases ha with ⟨c, hc, rfl⟩ | rfl
        · have := hSlt c (List.mem_cons_of_mem _ hc); omega
        · have := hSlt t (List.mem_cons_self ..); omega
      have hmono := eval_monoPhaseOracle (W := W) (t := o + t) (cs := cs.map (o + ·)) (anc := anc)
        (by simp; omega) (by simp; omega) hnd_all
        (fun c hc => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
          have := hSlt i (List.mem_cons_of_mem _ hi); omega)
        (by have := hSlt t (List.mem_cons_self ..); omega)
        (fun a ha => (hdisj a (htake_sub a ha)).2) φ Y
      have hall_eq : ((o + t) :: cs.map (o + ·)).all (readBit Y) =
          (t :: cs).all (fun i => if h : i < 6 then readBit Y (o + i) else false) := by
        rw [show ((o + t) :: cs.map (o + ·)) = (t :: cs).map (o + ·) from rfl, List.all_map,
          Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall₂_congr fun i hi => ?_
        simp [hSlt i hi]
      have hsign (a b : Bool) :
          (if a = true then (-1 : ℂ) else 1) * (if b = true then (-1 : ℂ) else 1) =
            if (a ^^ b) = true then (-1 : ℂ) else 1 := by
        cases a <;> cases b <;> norm_num
      have hstep := ih hms'
        (Circuit.eval (Circuit.ofCodes W ((monoPhaseOracle ((t :: cs).map (o + ·)) anc).map
          HTOFGate.toGateCode)) φ) acc
      rw [hstep]
      simp only [List.map_cons]
      rw [hmono, hall_eq, ← mul_assoc]
      have hfold_xor : ∀ (ls : List (List ℕ)) (a b : Bool),
          ls.foldl (fun x S => x ^^ S.all (fun i =>
            if h : i < 6 then readBit Y (o + i) else false)) (a ^^ b) =
          ((ls.foldl (fun x S => x ^^ S.all (fun i =>
            if h : i < 6 then readBit Y (o + i) else false)) a) ^^ b) := by
        intro ls
        induction ls with
        | nil => intro a b; rfl
        | cons S' ls ihls =>
          intro a b
          simp only [List.foldl_cons]
          rw [show ((a ^^ b) ^^ S'.all (fun i => if h : i < 6 then readBit Y (o + i) else false)) =
              ((a ^^ S'.all (fun i => if h : i < 6 then readBit Y (o + i) else false)) ^^ b) by
            cases a <;> cases b <;> cases S'.all _ <;> rfl]
          exact ihls _ b
      rw [hfold_xor, ← hsign]
  have h0 := hgen balPolyMonomials balPolyMonomials_props ψ false
  simpa only [balPolyPhaseOracle, balPoly, Bool.false_eq_true, ↓reduceIte, one_mul] using h0

/-! ### Balanced CNF predicate and polarity extension -/

/-- Boolean predicate on `Fin φ.vars.length → Bool` evaluating `φ` at the first-occurrence wires. -/
@[expose] def cnfPred (φ : CNF ℕ) (x : Fin φ.vars.length → Bool) : Bool :=
  φ.eval fun v => if h : φ.vars.idxOf v < φ.vars.length then x ⟨φ.vars.idxOf v, h⟩ else false

/-- Polarity-extended predicate `G(z, x) = B(z) ⊕ (z₀ ∧ z₁ ∧ z₂ ∧ cnfPred φ x)` on
`6 + φ.vars.length` variables. -/
@[expose] def extPred (φ : CNF ℕ) (u : Fin (6 + φ.vars.length) → Bool) : Bool :=
  balPoly (fun i : Fin 6 => u ⟨i.1, by omega⟩) ^^
    (u ⟨0, by omega⟩ && u ⟨1, by omega⟩ && u ⟨2, by omega⟩ &&
      cnfPred φ (fun i : Fin φ.vars.length => u ⟨6 + i.1, by omega⟩))

/-- Counting assignments to `Fin φ.vars.length → Bool` satisfying `cnfPred φ`: each dummy
(duplicate-occurrence) position contributes a factor of `2`. -/
theorem card_cnfPred_eq_two_pow_mul_sharpSAT (φ : CNF ℕ) :
    (Finset.univ.filter fun x : Fin φ.vars.length → Bool => cnfPred φ x = true).card =
      2 ^ (φ.vars.length - φ.vars.toFinset.card) * SharpSAT φ := by
  let S : Finset (Fin φ.vars.length) :=
    Finset.univ.filter fun i => SharpSAT.isFirst φ i.1 = true
  have hgetD_idxOf {v : ℕ} (hv : v ∈ φ.vars) : φ.vars.getD (φ.vars.idxOf v) 0 = v := by
    have hlt := List.idxOf_lt_length_iff.mpr hv
    rw [list_getD_eq_getElem _ _ hlt, List.getElem_idxOf]
  have hScard : S.card = φ.vars.toFinset.card := by
    refine Finset.card_bij (fun i _ => φ.vars.getD i.1 0) ?_ ?_ ?_
    · intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, SharpSAT.isFirst,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
      rw [List.mem_toFinset, list_getD_eq_getElem _ _ hi.1]
      exact List.getElem_mem hi.1
    · intro i hi j hj hEq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, SharpSAT.isFirst,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi hj
      exact Fin.ext (by rw [← hi.2, hEq, hj.2])
    · intro v hv
      have hv' : v ∈ φ.vars := List.mem_toFinset.mp hv
      refine ⟨⟨φ.vars.idxOf v, List.idxOf_lt_length_iff.mpr hv'⟩, ?_, hgetD_idxOf hv'⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact SharpSAT.isFirst_idxOf hv'
  -- Decompose `Fin φ.vars.length → Bool` into `(S → Bool) × ({i // i ∉ S} → Bool)`
  let e : (Fin φ.vars.length → Bool) ≃ (S → Bool) × ({i : Fin φ.vars.length // i ∉ S} → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p i => if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      left_inv := fun x => by funext i; by_cases h : i ∈ S <;> simp [h]
      right_inv := fun p => Prod.ext (funext fun i => by simp [i.2])
        (funext fun i => by simp [i.2]) }
  -- Bijection between `S` and `φ.vars.toFinset`
  let eS : S ≃ φ.vars.toFinset :=
    { toFun := fun i => ⟨φ.vars.getD i.1.1 0, by
        have hi := (Finset.mem_filter.mp i.2).2
        simp only [SharpSAT.isFirst, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
        rw [List.mem_toFinset, list_getD_eq_getElem _ _ hi.1]
        exact List.getElem_mem hi.1⟩
      invFun := fun v => ⟨⟨φ.vars.idxOf v.1,
        List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp v.2)⟩,
        by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
           exact SharpSAT.isFirst_idxOf (List.mem_toFinset.mp v.2)⟩
      left_inv := fun i => by
        have hi := (Finset.mem_filter.mp i.2).2
        simp only [SharpSAT.isFirst, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
        exact Subtype.ext (Fin.ext hi.2)
      right_inv := fun v => Subtype.ext (hgetD_idxOf (List.mem_toFinset.mp v.2)) }
  have hpred (p : (S → Bool) × ({i : Fin φ.vars.length // i ∉ S} → Bool)) :
      cnfPred φ (e.symm p) = φ.eval (φ.extendAssignment (p.1 ∘ eS.symm)) := by
    refine CNF.eval_congr fun v hv => ?_
    have hlt : φ.vars.idxOf v < φ.vars.length := List.idxOf_lt_length_iff.mpr hv
    have hmem : (⟨φ.vars.idxOf v, hlt⟩ : Fin φ.vars.length) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact SharpSAT.isFirst_idxOf hv
    rw [CNF.extendAssignment_of_mem _ hv]
    simp only [e, eS, Equiv.coe_fn_symm_mk, hlt, ↓reduceDIte, hmem, Function.comp_apply]
  have hcard1 :
      (Finset.univ.filter fun x : Fin φ.vars.length → Bool => cnfPred φ x = true).card =
      (Finset.univ.filter fun p : (S → Bool) × ({i : Fin φ.vars.length // i ∉ S} → Bool) =>
        φ.eval (φ.extendAssignment (p.1 ∘ eS.symm)) = true).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hpred (e x), Equiv.symm_apply_apply]
      exact hx.2
    · intro x₁ _ x₂ _ hEq; exact e.injective hEq
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
      rw [hpred p]; exact hp.2
  rw [hcard1]
  have hprod :
      (Finset.univ.filter fun p : (S → Bool) × ({i : Fin φ.vars.length // i ∉ S} → Bool) =>
        φ.eval (φ.extendAssignment (p.1 ∘ eS.symm)) = true) =
      (Finset.univ.filter fun f : S → Bool =>
        φ.eval (φ.extendAssignment (f ∘ eS.symm)) = true) ×ˢ
        (Finset.univ : Finset ({i : Fin φ.vars.length // i ∉ S} → Bool)) := by
    ext ⟨f, g⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have hcompl_card : Fintype.card {i : Fin φ.vars.length // i ∉ S} =
      φ.vars.length - φ.vars.toFinset.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
  rw [hcompl_card, mul_comm]
  congr 1
  rw [SharpSAT, CNF.modelCount]
  refine Finset.card_bij (fun f _ => f ∘ eS.symm) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    exact ⟨Finset.mem_univ _, hf.2⟩
  · intro f₁ _ f₂ _ hEq
    funext i
    have := congrFun hEq (eS i)
    simpa using this
  · intro g hg
    rw [Finset.mem_filter] at hg
    refine ⟨g ∘ eS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have : (g ∘ eS) ∘ eS.symm = g := by funext v; simp
      rw [this]; exact hg.2
    · funext v; simp

/-- **Balancedness preservation**: the polarity-extended predicate `extPred φ` is balanced if and
only if `φ ∈ IsBalancedCNF`. -/
theorem isBalancedPred_extPred_iff (φ : CNF ℕ) :
    IsBalancedPred (extPred φ) ↔ φ ∈ IsBalancedCNF := by
  let e : (Fin (6 + φ.vars.length) → Bool) ≃ (Fin 6 → Bool) × (Fin φ.vars.length → Bool) :=
    { toFun := fun u => (fun i => u ⟨i.1, by omega⟩, fun j => u ⟨6 + j.1, by omega⟩)
      invFun := fun p i => if h : i.1 < 6 then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - 6, by omega⟩
      left_inv := fun u => by
        funext i
        by_cases h : i.1 < 6
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun p => Prod.ext
        (funext fun i => by simp [i.2])
        (funext fun j => by simp [show ¬(6 + j.1 < 6) by omega]) }
  have hsum :
      (∑ u : Fin (6 + φ.vars.length) → Bool, if extPred φ u = true then (-1 : ℤ) else 1) =
        8 * (∑ x : Fin φ.vars.length → Bool, if cnfPred φ x = true then (-1 : ℤ) else 1) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hsplit (z : Fin 6 → Bool) (x : Fin φ.vars.length → Bool) :
        extPred φ (e.symm (z, x)) = (balPoly z ^^ (z 0 && z 1 && z 2 && cnfPred φ x)) := by
      simp only [extPred, e, Equiv.coe_fn_symm_mk]
      have h1 : (fun i : Fin 6 => if h : i.1 < 6 then z ⟨i.1, h⟩ else x ⟨i.1 - 6, by omega⟩) = z :=
        funext fun i => by simp [i.2]
      have h2 : (fun i : Fin φ.vars.length =>
          if h : 6 + i.1 < 6 then z ⟨6 + i.1, h⟩ else x ⟨6 + i.1 - 6, by omega⟩) = x :=
        funext fun j => by simp [show ¬(6 + j.1 < 6) by omega]
      rw [h1, h2]
      simp only [show (0 : ℕ) < 6 by omega, show (1 : ℕ) < 6 by omega,
        show (2 : ℕ) < 6 by omega, ↓reduceDIte]
      rfl
    simp only [hsplit]
    have hterm (z : Fin 6 → Bool) :
        (∑ x : Fin φ.vars.length → Bool,
          if (balPoly z ^^ (z 0 && z 1 && z 2 && cnfPred φ x)) = true then (-1 : ℤ) else 1) =
        if (z 0 && z 1 && z 2) = true then
          ∑ x : Fin φ.vars.length → Bool, if cnfPred φ x = true then (-1 : ℤ) else 1
        else
          (2 : ℤ) ^ φ.vars.length * (if balPoly z = true then (-1 : ℤ) else 1) := by
      by_cases hz : (z 0 && z 1 && z 2) = true
      · simp only [hz, ↓reduceIte]
        have h01 : (z 0 && z 1) = true := (Bool.and_eq_true _ _).mp hz |>.1
        have h2 : z 2 = true := (Bool.and_eq_true _ _).mp hz |>.2
        have h0 : z 0 = true := (Bool.and_eq_true _ _).mp h01 |>.1
        have h1 : z 1 = true := (Bool.and_eq_true _ _).mp h01 |>.2
        simp [balPoly_of_top z h0 h1 h2]
      · simp [hz]
    simp only [hterm]
    have hadd :
        (∑ z : Fin 6 → Bool,
          if (z 0 && z 1 && z 2) = true then
            ∑ x : Fin φ.vars.length → Bool, if cnfPred φ x = true then (-1 : ℤ) else 1
          else
            (2 : ℤ) ^ φ.vars.length * (if balPoly z = true then (-1 : ℤ) else 1)) =
        (∑ z : Fin 6 → Bool,
          if (z 0 && z 1 && z 2) = true then
            ∑ x : Fin φ.vars.length → Bool, if cnfPred φ x = true then (-1 : ℤ) else 1
          else 0) +
        (2 : ℤ) ^ φ.vars.length *
          (∑ z : Fin 6 → Bool,
            if (z 0 && z 1 && z 2) = true then (0 : ℤ) else if balPoly z =
              true then -1 else 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    rw [hadd, balPoly_sum_off_top, mul_zero, add_zero, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
    have hcard8 : (Finset.univ.filter fun z : Fin 6 → Bool => (z 0 && z 1 && z 2) = true).card =
        8 := by
      decide
    rw [hcard8]
    norm_cast
  have hcnf_sum :
      (∑ x : Fin φ.vars.length → Bool, if cnfPred φ x = true then (-1 : ℤ) else 1) =
        (2 : ℤ) ^ (φ.vars.length - φ.vars.toFinset.card) *
          ((2 : ℤ) ^ φ.vars.toFinset.card - 2 * (SharpSAT φ : ℤ)) := by
    have h1 : ∀ x : Fin φ.vars.length → Bool,
        (if cnfPred φ x = true then (-1 : ℤ) else 1) =
          1 - 2 * (if cnfPred φ x = true then (1 : ℤ) else 0) := by
      intro x; split_ifs <;> ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      Finset.sum_boole, card_cnfPred_eq_two_pow_mul_sharpSAT]
    have hle : φ.vars.toFinset.card ≤ φ.vars.length := List.toFinset_card_le φ.vars
    have hpow : (2 : ℤ) ^ φ.vars.length =
        (2 : ℤ) ^ (φ.vars.length - φ.vars.toFinset.card) * (2 : ℤ) ^ φ.vars.toFinset.card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    push_cast
    rw [hpow]
    ring
  have hext_sum :
      (∑ u : Fin (6 + φ.vars.length) → Bool, if extPred φ u = true then (-1 : ℤ) else 1) =
        (2 : ℤ) ^ (6 + φ.vars.length) -
          2 * ((Finset.univ.filter fun u : Fin (6 + φ.vars.length) → Bool =>
            extPred φ u = true).card : ℤ) := by
    have h1 : ∀ u : Fin (6 + φ.vars.length) → Bool,
        (if extPred φ u = true then (-1 : ℤ) else 1) =
          1 - 2 * (if extPred φ u = true then (1 : ℤ) else 0) := by
      intro u; split_ifs <;> ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      Finset.sum_boole]
    push_cast; ring
  have hzero_iff :
      (∑ u : Fin (6 + φ.vars.length) → Bool, if extPred φ u = true then (-1 : ℤ) else 1) = 0 ↔
        IsBalancedPred (extPred φ) := by
    rw [hext_sum, sub_eq_zero, isBalancedPred_iff]
    constructor
    · intro h
      have h' : 2 ^ (6 + φ.vars.length) =
          2 * (Finset.univ.filter fun u : Fin (6 + φ.vars.length) → Bool =>
            extPred φ u = true).card := by exact_mod_cast h
      exact h'.symm
    · intro h
      exact_mod_cast h.symm
  rw [← hzero_iff, hsum, hcnf_sum]
  have hpos : (8 : ℤ) * (2 : ℤ) ^ (φ.vars.length - φ.vars.toFinset.card) ≠ 0 := by positivity
  rw [← mul_assoc, mul_eq_zero]
  simp only [hpos, false_or, sub_eq_zero, mem_IsBalancedCNF_iff]
  constructor
  · intro h
    have h' : 2 ^ φ.vars.toFinset.card = 2 * SharpSAT φ := by exact_mod_cast h
    exact h'.symm
  · intro h
    exact_mod_cast h.symm

theorem HTOFGate.toGateCode_h (t : ℕ) : (HTOFGate.h t).toGateCode = (true, t, []) := rfl

theorem HTOFGate.toGateCode_tof (c₁ c₂ t : ℕ) :
    (HTOFGate.tof c₁ c₂ t).toGateCode = (false, t, [c₁, c₂]) :=
  rfl

theorem HTOFGate.wellFormed_h (W t : ℕ) : (HTOFGate.h t).WellFormed W ↔ t < W := Iff.rfl

theorem HTOFGate.wellFormed_tof (W c₁ c₂ t : ℕ) :
    (HTOFGate.tof c₁ c₂ t).WellFormed W ↔
      c₁ < W ∧ c₂ < W ∧ t < W ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t :=
  Iff.rfl

theorem HTOFCircuit.wellFormed_iff (C : HTOFCircuit) :
    C.WellFormed ↔ ∀ g ∈ C.gates, g.WellFormed C.width := by rfl

theorem HTOFCircuit.toCircuit_def (C : HTOFCircuit) :
    C.toCircuit = Circuit.ofCodes C.width (C.gates.map HTOFGate.toGateCode) :=
  rfl

theorem vDown_def (cs anc : List ℕ) :
    vDown cs anc = (List.range (cs.length - 3)).map fun j =>
      HTOFGate.tof (cs.getD (j + 2) 0) (anc.getD j 0) (anc.getD (j + 1) 0) :=
  rfl

theorem vHalf_def (cs anc : List ℕ) :
    vHalf cs anc = (vDown cs anc).reverse ++
      [HTOFGate.tof (cs.getD 0 0) (cs.getD 1 0) (anc.getD 0 0)] ++ vDown cs anc :=
  rfl

theorem mcxDirty_def (cs : List ℕ) (t : ℕ) (anc : List ℕ) :
    mcxDirty cs t anc =
      if cs.length = 2 then
        [HTOFGate.tof (cs.getD 0 0) (cs.getD 1 0) t]
      else if 3 ≤ cs.length then
        let top := HTOFGate.tof (cs.getD (cs.length - 1) 0) (anc.getD (cs.length - 3) 0) t
        let h := vHalf cs anc
        [top] ++ h ++ [top] ++ h
      else [] :=
  rfl

theorem monoPhaseOracle_nil (anc : List ℕ) : monoPhaseOracle [] anc = [] := rfl

theorem monoPhaseOracle_cons (t : ℕ) (cs anc : List ℕ) :
    monoPhaseOracle (t :: cs) anc = [HTOFGate.h t] ++ mcxDirty cs t anc ++ [HTOFGate.h t] :=
  rfl

theorem balPolyPhaseOracle_def (o : ℕ) (anc : List ℕ) :
    balPolyPhaseOracle o anc =
      balPolyMonomials.flatMap fun S => monoPhaseOracle (S.map (o + ·)) anc :=
  rfl

theorem cnfPred_def (φ : CNF ℕ) (x : Fin φ.vars.length → Bool) :
    cnfPred φ x =
      φ.eval fun v => if h : φ.vars.idxOf v < φ.vars.length then x ⟨φ.vars.idxOf v, h⟩ else false :=
  rfl

theorem extPred_def (φ : CNF ℕ) (u : Fin (6 + φ.vars.length) → Bool) :
    extPred φ u =
      (balPoly (fun i : Fin 6 => u ⟨i.1, by omega⟩) ^^
        (u ⟨0, by omega⟩ && u ⟨1, by omega⟩ && u ⟨2, by omega⟩ &&
          cnfPred φ (fun i : Fin φ.vars.length => u ⟨6 + i.1, by omega⟩))) :=
  rfl

end Papers.arxiv_2510_16420
