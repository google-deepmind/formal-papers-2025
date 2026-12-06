module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carolyn Mayer, Anand Ganti, Uzoma Onunkwo,
   Tzvetan Metodi, Benjamin Anker, Jacek Skryzalin, "Rare Event Simulation of Quantum
   Error-Correcting Circuits", arXiv:2509.13678 (v4), https://arxiv.org/abs/2509.13678, DOI:
   https://doi.org/10.22331/q-2026-10-15-2237. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13678.CircuitEvents
public import Papers.arxiv_2509_13678.SurfaceCodeParameters

import Mathlib.Tactic.FinCases

/-!
# Syndrome-Extraction Circuits, Spacetime Decoding, and Hook-Error Safety

Formalizes the circuit-level syndrome-extraction portion of Section 4 (`simulation.tex:19-40`)
and Figures 5–6 (`xstab_ckt.tex`, `zstab_ckt.tex`) of Mayer et al., *Rare Event Simulation of
Quantum Error-Correcting Circuits* (`arXiv:2509.13678v4`), building on
`Papers.arxiv_2509_13678.SurfaceCodeParameters`:

- Elementary gate kinds (`CircuitGateKind`) and Pauli fault spaces (`CircuitGateFault`).
- Standard 40-gate syndrome-extraction round (`RotatedSC3Gate`, Figures 5–6).
- Exact Clifford Pauli error propagation (`propagateRotatedSC3Fault`,
  `propagateRotatedSC3FaultPauli`, `propagateRotatedSC3Event`, `propagateRotatedSC3MeasFault`).
- Single-round minimum-weight logical failure predicate (`CausesLogicalFailure`), full single-fault
  tolerance `rotatedSurfaceCode3_single_fault_correctable` across all 408 single-gate fault
  instances, and the hook-error counterexample `badXStabCircuit_hook_logical_failure`.
- `2d = 6`-round noisy-measurement spacetime decoding circuit (`RotatedSC3SpacetimeGate`, 240
  gates, 2448 single faults) with buffer-round decoding (`rotatedSC3SpacetimeCausesFailure`) and
  full single-fault tolerance (`rotatedSurfaceCode3_spacetime_single_fault_correctable`).
- General odd-distance `[[(2k+1)^2, 1, 2k+1]]` `2d`-round spacetime circuits are formalized in
  `Papers.arxiv_2509_13678.GeneralRotatedCircuits`.
-/

public section

open scoped BigOperators Matrix
open Finset QuantumCoding QuantumInformation PaperLib.QuantumInformation

namespace Papers.arxiv_2509_13678

private lemma notMem_generatedBy_of_dot_one {H : Matrix (Fin 4) (Fin 9) (ZMod 2)}
    {v w : Fin 9 → ZMod 2} (hw : H *ᵥ w = 0) (hvw : v ⬝ᵥ w = 1) : v ∉ H.generatedBy := by
  rw [Matrix.mem_generatedBy_iff]
  rintro ⟨a, ha⟩
  have hdot : (a ᵥ* H) ⬝ᵥ w = v ⬝ᵥ w := congrArg (· ⬝ᵥ w) ha
  rw [← Matrix.dotProduct_mulVec, hw, dotProduct_zero, hvw] at hdot
  revert hdot; decide

private def vecOfNat (n m : ℕ) : Fin n → ZMod 2 := fun i ↦ if Nat.testBit m i.1 then 1 else 0
private def all512 (f : ℕ → Bool) : Bool :=
  (List.range 16).all fun q ↦ (List.range 32).all fun r ↦ f (32 * q + r)
private def any512 (f : ℕ → Bool) : Bool :=
  (List.range 16).any fun q ↦ (List.range 32).any fun r ↦ f (32 * q + r)

private lemma all512_spec {f : ℕ → Bool} (h : all512 f = true) {m : ℕ} (hm : m < 512) :
    f m = true := by
  have h1 := List.all_eq_true.mp h (m / 32) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (m % 32) (List.mem_range.mpr (by omega))
  rwa [Nat.div_add_mod] at h2

private lemma any512_spec {f : ℕ → Bool} (h : any512 f = true) :
    ∃ m : ℕ, m < 512 ∧ f m = true := by
  simp only [any512, List.any_eq_true, List.mem_range] at h
  obtain ⟨q, _, r, _, hfr⟩ := h; exact ⟨32 * q + r, by omega, hfr⟩

private lemma exists_vecOfNat9 (v : Fin 9 → ZMod 2) : ∃ m : ℕ, m < 512 ∧ vecOfNat 9 m = v := by
  have hall : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ZMod 2),
      let w : Fin 9 → ZMod 2 := ![x0, x1, x2, x3, x4, x5, x6, x7, x8]
      let m : ℕ := ∑ j : Fin 9, if w j = 1 then 2 ^ j.1 else 0
      m < 512 ∧ vecOfNat 9 m = w := by decide
  have hv : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] := by ext j; fin_cases j <;> rfl
  have h := hall (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
  exact ⟨_, h.1, hv ▸ h.2⟩

/-! ### 3. Syndrome-extraction circuits & hook-error safety (`simulation.tex:19-40`, Figs. 5–6) -/

section SyndromeExtractionCircuits

/-- Elementary gate kinds in CSS syndrome-extraction circuits (`simulation.tex`, Figures 5–6). -/
inductive CircuitGateKind : Type
  | prepPlus | prepZero | measX | measZ | cnot
  deriving DecidableEq, Repr

instance : Fintype CircuitGateKind where
  elems := {.prepPlus, .prepZero, .measX, .measZ, .cnot}
  complete k := by cases k <;> simp

instance : Nonempty CircuitGateKind := ⟨.prepPlus⟩

/-- Non-identity Pauli fault space for each gate kind: 3 single-qubit Pauli errors on 1-qubit
gates and 15 two-qubit Pauli errors `(control, target)` on `cnot`. -/
@[expose] def CircuitGateFault : CircuitGateKind → Type
  | .prepPlus | .prepZero | .measX | .measZ => {p : SinglePauli // p ≠ .I}
  | .cnot => {p : SinglePauli × SinglePauli // p ≠ (.I, .I)}

instance (k : CircuitGateKind) : DecidableEq (CircuitGateFault k) := match k with
  | .prepPlus | .prepZero | .measX | .measZ => inferInstanceAs (DecidableEq {p : SinglePauli // p ≠
    .I})
  | .cnot => inferInstanceAs (DecidableEq {p : SinglePauli × SinglePauli // p ≠ (.I, .I)})

instance (k : CircuitGateKind) : Fintype (CircuitGateFault k) := match k with
  | .prepPlus | .prepZero | .measX | .measZ => inferInstanceAs (Fintype {p : SinglePauli // p ≠ .I})
  | .cnot => inferInstanceAs (Fintype {p : SinglePauli × SinglePauli // p ≠ (.I, .I)})

instance (k : CircuitGateKind) : Nonempty (CircuitGateFault k) := match k with
  | .prepPlus | .prepZero | .measX | .measZ => ⟨⟨.X, by decide⟩⟩
  | .cnot => ⟨⟨(.X, .I), by decide⟩⟩

theorem card_circuitGateFault_prepPlus : Fintype.card (CircuitGateFault .prepPlus) = 3 := by decide
theorem card_circuitGateFault_prepZero : Fintype.card (CircuitGateFault .prepZero) = 3 := by decide
theorem card_circuitGateFault_measX : Fintype.card (CircuitGateFault .measX) = 3 := by decide
theorem card_circuitGateFault_measZ : Fintype.card (CircuitGateFault .measZ) = 3 := by decide
theorem card_circuitGateFault_cnot : Fintype.card (CircuitGateFault .cnot) = 15 := by decide

/-- The 40 gates in one round of syndrome extraction on `rotatedSurfaceCode3`
(`simulation.tex:19-27`, Figures 5–6): two weight-4 `X`-plaquettes (6 gates each), two weight-2
`X`-checks (4 gates each), two weight-4 `Z`-plaquettes (6 gates each), and two weight-2 `Z`-checks
(4 gates each). -/
inductive RotatedSC3Gate : Type
  | xPlaqPrep (idx : Fin 2) | xPlaqCnot (idx : Fin 2) (step : Fin 4) | xPlaqMeas (idx : Fin 2)
  | xBdyPrep (idx : Fin 2) | xBdyCnot (idx : Fin 2) (step : Fin 2) | xBdyMeas (idx : Fin 2)
  | zPlaqPrep (idx : Fin 2) | zPlaqCnot (idx : Fin 2) (step : Fin 4) | zPlaqMeas (idx : Fin 2)
  | zBdyPrep (idx : Fin 2) | zBdyCnot (idx : Fin 2) (step : Fin 2) | zBdyMeas (idx : Fin 2)
  deriving DecidableEq, Repr

/-- Gate operation kind of each gate in `RotatedSC3Gate`. -/
@[expose] def RotatedSC3Gate.kind : RotatedSC3Gate → CircuitGateKind
  | .xPlaqPrep _ | .xBdyPrep _ => .prepPlus
  | .zPlaqPrep _ | .zBdyPrep _ => .prepZero
  | .xPlaqMeas _ | .xBdyMeas _ => .measX
  | .zPlaqMeas _ | .zBdyMeas _ => .measZ
  | .xPlaqCnot _ _ | .xBdyCnot _ _ | .zPlaqCnot _ _ | .zBdyCnot _ _ => .cnot

namespace RotatedSC3Gate
theorem kind_xPlaqPrep (idx) : (xPlaqPrep idx).kind = .prepPlus := rfl
theorem kind_xPlaqCnot (idx s) : (xPlaqCnot idx s).kind = .cnot := rfl
theorem kind_xPlaqMeas (idx) : (xPlaqMeas idx).kind = .measX := rfl
theorem kind_xBdyPrep (idx) : (xBdyPrep idx).kind = .prepPlus := rfl
theorem kind_xBdyCnot (idx s) : (xBdyCnot idx s).kind = .cnot := rfl
theorem kind_xBdyMeas (idx) : (xBdyMeas idx).kind = .measX := rfl
theorem kind_zPlaqPrep (idx) : (zPlaqPrep idx).kind = .prepZero := rfl
theorem kind_zPlaqCnot (idx s) : (zPlaqCnot idx s).kind = .cnot := rfl
theorem kind_zPlaqMeas (idx) : (zPlaqMeas idx).kind = .measZ := rfl
theorem kind_zBdyPrep (idx) : (zBdyPrep idx).kind = .prepZero := rfl
theorem kind_zBdyCnot (idx s) : (zBdyCnot idx s).kind = .cnot := rfl
theorem kind_zBdyMeas (idx) : (zBdyMeas idx).kind = .measZ := rfl
end RotatedSC3Gate

/-- Explicit list of all 40 gates in one syndrome-extraction round on `rotatedSurfaceCode3`. -/
@[expose, nolint defsWithUnderscore] def rotatedSC3GateList : List RotatedSC3Gate :=
  [.xPlaqPrep 0, .xPlaqCnot 0 0, .xPlaqCnot 0 1, .xPlaqCnot 0 2, .xPlaqCnot 0 3, .xPlaqMeas 0,
   .xPlaqPrep 1, .xPlaqCnot 1 0, .xPlaqCnot 1 1, .xPlaqCnot 1 2, .xPlaqCnot 1 3, .xPlaqMeas 1,
   .xBdyPrep 0, .xBdyCnot 0 0, .xBdyCnot 0 1, .xBdyMeas 0,
   .xBdyPrep 1, .xBdyCnot 1 0, .xBdyCnot 1 1, .xBdyMeas 1,
   .zPlaqPrep 0, .zPlaqCnot 0 0, .zPlaqCnot 0 1, .zPlaqCnot 0 2, .zPlaqCnot 0 3, .zPlaqMeas 0,
   .zPlaqPrep 1, .zPlaqCnot 1 0, .zPlaqCnot 1 1, .zPlaqCnot 1 2, .zPlaqCnot 1 3, .zPlaqMeas 1,
   .zBdyPrep 0, .zBdyCnot 0 0, .zBdyCnot 0 1, .zBdyMeas 0,
   .zBdyPrep 1, .zBdyCnot 1 0, .zBdyCnot 1 1, .zBdyMeas 1]

instance : Fintype RotatedSC3Gate where
  elems := ⟨rotatedSC3GateList, by decide⟩
  complete g := by
    rcases g with i | ⟨i, s⟩ | i | i | ⟨i, s⟩ | i | i | ⟨i, s⟩ | i | i | ⟨i, s⟩ | i <;>
      fin_cases i <;> first | decide | (fin_cases s <;> decide)

instance : Nonempty RotatedSC3Gate := ⟨.xPlaqPrep 0⟩

theorem card_rotatedSC3Gate : Fintype.card RotatedSC3Gate = 40 := rfl
theorem total_single_faults_rotatedSC3 :
    (∑ g : RotatedSC3Gate, Fintype.card (CircuitGateFault g.kind)) = 408 := by decide

/-- Data-qubit CNOT schedule `NW → NE → SW → SE` for weight-4 `X`-plaquettes (`Fig. 5`). -/
@[expose] def xPlaqSchedule : Fin 2 → List (Fin 9) | 0 => [1, 2, 4, 5] | 1 => [3, 4, 6, 7]
/-- Data-qubit CNOT schedule for weight-2 boundary `X`-checks. -/
@[expose] def xBdySchedule : Fin 2 → List (Fin 9) | 0 => [0, 1] | 1 => [7, 8]
/-- Data-qubit CNOT schedule `NW → SW → NE → SE` for weight-4 `Z`-plaquettes (`Fig. 6`). -/
@[expose] def zPlaqSchedule : Fin 2 → List (Fin 9) | 0 => [0, 3, 1, 4] | 1 => [4, 7, 5, 8]
/-- Data-qubit CNOT schedule for weight-2 boundary `Z`-checks. -/
@[expose] def zBdySchedule : Fin 2 → List (Fin 9) | 0 => [2, 5] | 1 => [3, 6]

/-- Propagate a `prepPlus` ancilla Pauli fault through an `X`-check CNOT schedule `qs`. -/
@[expose] def propagateXCheckPrep (qs : List (Fin 9)) (p : SinglePauli) :
    (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) := (fun q ↦ if q ∈ qs then p.xBit else 0, 0)

/-- Propagate a `cnot` fault `(ancilla, data)` at step `s` through an `X`-check CNOT schedule
`qs`. -/
@[expose] def propagateXCheckCnot (qs : List (Fin 9)) (s : ℕ)
    (pq : SinglePauli × SinglePauli) : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) :=
  match qs[s]? with
  | none => (0, 0)
  | some q₀ =>
    (fun q ↦ (if q = q₀ then pq.2.xBit else 0) +
        (if q ∈ qs.drop (s + 1) then pq.1.xBit else 0),
     fun q ↦ if q = q₀ then pq.2.zBit else 0)

/-- Out-of-bounds steps produce zero error in `propagateXCheckCnot`. -/
@[simp] theorem propagateXCheckCnot_of_length_le {qs : List (Fin 9)} {s : ℕ}
    {pq : SinglePauli × SinglePauli} (hs : qs.length ≤ s) :
    propagateXCheckCnot qs s pq = (0, 0) := by
  rw [propagateXCheckCnot, List.getElem?_eq_none hs]

/-- Propagate a `prepZero` ancilla Pauli fault through a `Z`-check CNOT schedule `qs`. -/
@[expose] def propagateZCheckPrep (qs : List (Fin 9)) (p : SinglePauli) :
    (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) := (0, fun q ↦ if q ∈ qs then p.zBit else 0)

/-- Propagate a `cnot` fault `(data, ancilla)` at step `s` through a `Z`-check CNOT schedule
`qs`. -/
@[expose] def propagateZCheckCnot (qs : List (Fin 9)) (s : ℕ)
    (pq : SinglePauli × SinglePauli) : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) :=
  match qs[s]? with
  | none => (0, 0)
  | some q₀ =>
    (fun q ↦ if q = q₀ then pq.1.xBit else 0,
     fun q ↦ (if q = q₀ then pq.1.zBit else 0) +
        (if q ∈ qs.drop (s + 1) then pq.2.zBit else 0))

/-- Out-of-bounds steps produce zero error in `propagateZCheckCnot`. -/
@[simp] theorem propagateZCheckCnot_of_length_le {qs : List (Fin 9)} {s : ℕ}
    {pq : SinglePauli × SinglePauli} (hs : qs.length ≤ s) :
    propagateZCheckCnot qs s pq = (0, 0) := by
  rw [propagateZCheckCnot, List.getElem?_eq_none hs]

theorem propagateXCheckPrep_fst_eq {qs : List (Fin 9)} {p₁ p₂ : SinglePauli}
    (hp : p₁.xBit = p₂.xBit) : (propagateXCheckPrep qs p₁).1 = (propagateXCheckPrep qs p₂).1 := by
  ext q; simp [propagateXCheckPrep, hp]

theorem propagateZCheckPrep_snd_eq {qs : List (Fin 9)} {p₁ p₂ : SinglePauli}
    (hp : p₁.zBit = p₂.zBit) : (propagateZCheckPrep qs p₁).2 = (propagateZCheckPrep qs p₂).2 := by
  ext q; simp [propagateZCheckPrep, hp]

theorem propagateXCheckCnot_fst_eq {qs : List (Fin 9)} {s : ℕ} {pq₁ pq₂ : SinglePauli × SinglePauli}
    (h1 : pq₁.1.xBit = pq₂.1.xBit) (h2 : pq₁.2.xBit = pq₂.2.xBit) :
    (propagateXCheckCnot qs s pq₁).1 = (propagateXCheckCnot qs s pq₂).1 := by
  simp only [propagateXCheckCnot]; cases qs[s]? <;> simp [h1, h2]

theorem propagateXCheckCnot_snd_eq {qs : List (Fin 9)} {s : ℕ} {pq₁ pq₂ : SinglePauli × SinglePauli}
    (h2 : pq₁.2.zBit = pq₂.2.zBit) :
    (propagateXCheckCnot qs s pq₁).2 = (propagateXCheckCnot qs s pq₂).2 := by
  simp only [propagateXCheckCnot]; cases qs[s]? <;> simp [h2]

theorem propagateZCheckCnot_fst_eq {qs : List (Fin 9)} {s : ℕ} {pq₁ pq₂ : SinglePauli × SinglePauli}
    (h1 : pq₁.1.xBit = pq₂.1.xBit) :
    (propagateZCheckCnot qs s pq₁).1 = (propagateZCheckCnot qs s pq₂).1 := by
  simp only [propagateZCheckCnot]; cases qs[s]? <;> simp [h1]

theorem propagateZCheckCnot_snd_eq {qs : List (Fin 9)} {s : ℕ} {pq₁ pq₂ : SinglePauli × SinglePauli}
    (h1 : pq₁.1.zBit = pq₂.1.zBit) (h2 : pq₁.2.zBit = pq₂.2.zBit) :
    (propagateZCheckCnot qs s pq₁).2 = (propagateZCheckCnot qs s pq₂).2 := by
  simp only [propagateZCheckCnot]; cases qs[s]? <;> simp [h1, h2]

theorem propagateXCheckPrep_fst_I (qs : List (Fin 9)) : (propagateXCheckPrep qs .I).1 = 0 := by
  ext q; simp [propagateXCheckPrep, SinglePauli.xBit]

theorem propagateZCheckPrep_snd_I (qs : List (Fin 9)) : (propagateZCheckPrep qs .I).2 = 0 := by
  ext q; simp [propagateZCheckPrep, SinglePauli.zBit]

theorem propagateXCheckCnot_fst_I (qs : List (Fin 9)) (s : ℕ) :
    (propagateXCheckCnot qs s (.I, .I)).1 = 0 := by
  simp only [propagateXCheckCnot]; cases qs[s]? <;> ext q <;> simp [SinglePauli.xBit]

theorem propagateXCheckCnot_snd_I (qs : List (Fin 9)) (s : ℕ) :
    (propagateXCheckCnot qs s (.I, .I)).2 = 0 := by
  simp only [propagateXCheckCnot]; cases qs[s]? <;> ext q <;> simp [SinglePauli.zBit]

theorem propagateZCheckCnot_fst_I (qs : List (Fin 9)) (s : ℕ) :
    (propagateZCheckCnot qs s (.I, .I)).1 = 0 := by
  simp only [propagateZCheckCnot]; cases qs[s]? <;> ext q <;> simp [SinglePauli.xBit]

theorem propagateZCheckCnot_snd_I (qs : List (Fin 9)) (s : ℕ) :
    (propagateZCheckCnot qs s (.I, .I)).2 = 0 := by
  simp only [propagateZCheckCnot]; cases qs[s]? <;> ext q <;> simp [SinglePauli.zBit]

/-- Exact data-qubit `(eX, eZ)` Pauli error produced at the end of a syndrome-extraction round
by a single fault `f` on gate `g : RotatedSC3Gate`. -/
@[expose, nolint defsWithUnderscore] def propagateRotatedSC3Fault (g : RotatedSC3Gate)
    (f : CircuitGateFault g.kind) : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) :=
  match g, f with
  | .xPlaqPrep idx, ⟨p, _⟩ => propagateXCheckPrep (xPlaqSchedule idx) p
  | .xPlaqCnot idx step, ⟨pq, _⟩ => propagateXCheckCnot (xPlaqSchedule idx) step.1 pq
  | .xPlaqMeas _, _ => (0, 0)
  | .xBdyPrep idx, ⟨p, _⟩ => propagateXCheckPrep (xBdySchedule idx) p
  | .xBdyCnot idx step, ⟨pq, _⟩ => propagateXCheckCnot (xBdySchedule idx) step.1 pq
  | .xBdyMeas _, _ => (0, 0)
  | .zPlaqPrep idx, ⟨p, _⟩ => propagateZCheckPrep (zPlaqSchedule idx) p
  | .zPlaqCnot idx step, ⟨pq, _⟩ => propagateZCheckCnot (zPlaqSchedule idx) step.1 pq
  | .zPlaqMeas _, _ => (0, 0)
  | .zBdyPrep idx, ⟨p, _⟩ => propagateZCheckPrep (zBdySchedule idx) p
  | .zBdyCnot idx step, ⟨pq, _⟩ => propagateZCheckCnot (zBdySchedule idx) step.1 pq
  | .zBdyMeas _, _ => (0, 0)

theorem propagateRotatedSC3Fault_xPlaqPrep (idx) (p : SinglePauli) (hp) :
    propagateRotatedSC3Fault (.xPlaqPrep idx) ⟨p, hp⟩ = propagateXCheckPrep (xPlaqSchedule idx) p :=
  rfl
theorem propagateRotatedSC3Fault_xPlaqCnot (idx s) (pq : SinglePauli × SinglePauli) (hpq) :
    propagateRotatedSC3Fault (.xPlaqCnot idx s) ⟨pq, hpq⟩ =
      propagateXCheckCnot (xPlaqSchedule idx) s.1 pq := rfl
theorem propagateRotatedSC3Fault_xPlaqMeas (idx f) :
    propagateRotatedSC3Fault (.xPlaqMeas idx) f = (0, 0) := rfl
theorem propagateRotatedSC3Fault_xBdyPrep (idx) (p : SinglePauli) (hp) :
    propagateRotatedSC3Fault (.xBdyPrep idx) ⟨p, hp⟩ = propagateXCheckPrep (xBdySchedule idx) p :=
  rfl
theorem propagateRotatedSC3Fault_xBdyCnot (idx s) (pq : SinglePauli × SinglePauli) (hpq) :
    propagateRotatedSC3Fault (.xBdyCnot idx s) ⟨pq, hpq⟩ =
      propagateXCheckCnot (xBdySchedule idx) s.1 pq := rfl
theorem propagateRotatedSC3Fault_xBdyMeas (idx f) :
    propagateRotatedSC3Fault (.xBdyMeas idx) f = (0, 0) := rfl
theorem propagateRotatedSC3Fault_zPlaqPrep (idx) (p : SinglePauli) (hp) :
    propagateRotatedSC3Fault (.zPlaqPrep idx) ⟨p, hp⟩ = propagateZCheckPrep (zPlaqSchedule idx) p :=
  rfl
theorem propagateRotatedSC3Fault_zPlaqCnot (idx s) (pq : SinglePauli × SinglePauli) (hpq) :
    propagateRotatedSC3Fault (.zPlaqCnot idx s) ⟨pq, hpq⟩ =
      propagateZCheckCnot (zPlaqSchedule idx) s.1 pq := rfl
theorem propagateRotatedSC3Fault_zPlaqMeas (idx f) :
    propagateRotatedSC3Fault (.zPlaqMeas idx) f = (0, 0) := rfl
theorem propagateRotatedSC3Fault_zBdyPrep (idx) (p : SinglePauli) (hp) :
    propagateRotatedSC3Fault (.zBdyPrep idx) ⟨p, hp⟩ = propagateZCheckPrep (zBdySchedule idx) p :=
  rfl
theorem propagateRotatedSC3Fault_zBdyCnot (idx s) (pq : SinglePauli × SinglePauli) (hpq) :
    propagateRotatedSC3Fault (.zBdyCnot idx s) ⟨pq, hpq⟩ =
      propagateZCheckCnot (zBdySchedule idx) s.1 pq := rfl
theorem propagateRotatedSC3Fault_zBdyMeas (idx f) :
    propagateRotatedSC3Fault (.zBdyMeas idx) f = (0, 0) := rfl

/-- Canonical `QuantumInformation.PauliString` representation of the data-qubit error produced by
a single fault `f` on gate `g : RotatedSC3Gate`. -/
@[expose, nolint defsWithUnderscore] def propagateRotatedSC3FaultPauli (g : RotatedSC3Gate)
    (f : CircuitGateFault g.kind) : PauliString (Fin 9) :=
  pauliOfXZ (propagateRotatedSC3Fault g f).1 (propagateRotatedSC3Fault g f).2

theorem propagateRotatedSC3FaultPauli_def (g : RotatedSC3Gate) (f : CircuitGateFault g.kind) :
    propagateRotatedSC3FaultPauli g f =
      pauliOfXZ (propagateRotatedSC3Fault g f).1 (propagateRotatedSC3Fault g f).2 := rfl

@[simp] theorem pauliXPart_propagateRotatedSC3FaultPauli (g : RotatedSC3Gate)
    (f : CircuitGateFault g.kind) :
    pauliXPart (propagateRotatedSC3FaultPauli g f) = (propagateRotatedSC3Fault g f).1 :=
  pauliXPart_pauliOfXZ _ _

@[simp] theorem pauliZPart_propagateRotatedSC3FaultPauli (g : RotatedSC3Gate)
    (f : CircuitGateFault g.kind) :
    pauliZPart (propagateRotatedSC3FaultPauli g f) = (propagateRotatedSC3Fault g f).2 :=
  pauliZPart_pauliOfXZ _ _

/-- Accumulated GF(2) data-qubit Pauli error `(eX, eZ)` over a circuit fault configuration
`E : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind)`. -/
@[expose, nolint defsWithUnderscore] def propagateRotatedSC3Event
    (E : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind)) :
    (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) :=
  (∑ x ∈ E.pairs, (propagateRotatedSC3Fault x.1 x.2).1,
   ∑ x ∈ E.pairs, (propagateRotatedSC3Fault x.1 x.2).2)

theorem propagateRotatedSC3Event_def
    (E : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind)) :
    propagateRotatedSC3Event E =
      (∑ x ∈ E.pairs, (propagateRotatedSC3Fault x.1 x.2).1,
       ∑ x ∈ E.pairs, (propagateRotatedSC3Fault x.1 x.2).2) := rfl

theorem singleton_unique {G : Type*} {F : G → Type*} (x : Σ g : G, F g) :
    ∀ g f₁ f₂, (⟨g, f₁⟩ : Σ g, F g) ∈ ({x} : Finset _) →
      ⟨g, f₂⟩ ∈ ({x} : Finset _) → f₁ = f₂ := by
  intro _ _ _ h1 h2; simp only [Finset.mem_singleton] at h1 h2
  exact eq_of_heq (Sigma.mk.inj_iff.mp (h1.trans h2.symm)).2

private lemma pair_unique {G : Type*} {F : G → Type*} [DecidableEq (Σ g : G, F g)]
    {x₁ x₂ : Σ g : G, F g} (hne : x₁.1 ≠ x₂.1) :
    ∀ g f₁ f₂, (⟨g, f₁⟩ : Σ g, F g) ∈ ({x₁, x₂} : Finset _) →
      ⟨g, f₂⟩ ∈ ({x₁, x₂} : Finset _) → f₁ = f₂ := by
  intro _ _ _ h1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact eq_of_heq (Sigma.mk.inj_iff.mp (h1.trans h2.symm)).2
  · have h1' := congrArg Sigma.fst h1; have h2' := congrArg Sigma.fst h2
    exact absurd (h1'.symm.trans h2') hne
  · have h1' := congrArg Sigma.fst h1; have h2' := congrArg Sigma.fst h2
    exact absurd (h2'.symm.trans h1') hne
  · exact eq_of_heq (Sigma.mk.inj_iff.mp (h1.trans h2.symm)).2

@[simp] theorem propagateRotatedSC3Event_singleton (g : RotatedSC3Gate)
    (f : CircuitGateFault g.kind) :
    propagateRotatedSC3Event ⟨{⟨g, f⟩}, singleton_unique _⟩ = propagateRotatedSC3Fault g f := by
  simp [propagateRotatedSC3Event]

/-- Minimum-weight syndrome-compatible `X`-correction predicate on `C`. -/
@[expose, nolint defsWithUnderscore] def IsMinWeightXCorrection {Q C_X C_Z : Type*} [Fintype Q]
    (C : CSSCode Q C_X C_Z) (eX cX : Q → ZMod 2) : Prop :=
  C.xSyndrome cX = C.xSyndrome eX ∧
    ∀ c' : Q → ZMod 2, C.xSyndrome c' = C.xSyndrome eX → hammingNorm cX ≤ hammingNorm c'

/-- Minimum-weight syndrome-compatible `Z`-correction predicate on `C`. -/
@[expose, nolint defsWithUnderscore] def IsMinWeightZCorrection {Q C_X C_Z : Type*} [Fintype Q]
    (C : CSSCode Q C_X C_Z) (eZ cZ : Q → ZMod 2) : Prop :=
  C.zSyndrome cZ = C.zSyndrome eZ ∧
    ∀ c' : Q → ZMod 2, C.zSyndrome c' = C.zSyndrome eZ → hammingNorm cZ ≤ hammingNorm c'

/-- Error pair `(eX, eZ)` causes a logical failure under minimum-weight decoding of `C` when some
minimum-weight syndrome-compatible correction leaves a non-trivial logical `X` or `Z` residual
error. -/
@[expose] def CausesLogicalFailure {Q C_X C_Z : Type*} [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : CSSCode Q C_X C_Z) (eX eZ : Q → ZMod 2) : Prop :=
  (∃ cX, IsMinWeightXCorrection C eX cX ∧ eX + cX ∉ C.xStabilizerCode) ∨
  (∃ cZ, IsMinWeightZCorrection C eZ cZ ∧ eZ + cZ ∉ C.zStabilizerCode)

/-- Adding `X`- and `Z`-stabilizers does not change whether `(eX, eZ)` causes a logical failure. -/
theorem causesLogicalFailure_add_stabilizer {Q C_X C_Z : Type*}
    [Fintype Q] [Fintype C_X] [Fintype C_Z] {C : CSSCode Q C_X C_Z} (hC : C.Commutes)
    {eX eZ sX sZ : Q → ZMod 2} (hsX : sX ∈ C.xStabilizerCode) (hsZ : sZ ∈ C.zStabilizerCode) :
    CausesLogicalFailure C (eX + sX) (eZ + sZ) ↔ CausesLogicalFailure C eX eZ := by
  have hsynX : C.xSyndrome (eX + sX) = C.xSyndrome eX := by
    rw [CSSCode.xSyndrome_add, (CSSCode.mem_xNormalizerCode_iff_xSyndrome C sX).mp
      (hC.xStabilizerCode_le_xNormalizerCode hsX), add_zero]
  have hsynZ : C.zSyndrome (eZ + sZ) = C.zSyndrome eZ := by
    rw [CSSCode.zSyndrome_add, (CSSCode.mem_zNormalizerCode_iff_zSyndrome C sZ).mp
      (hC.zStabilizerCode_le_zNormalizerCode hsZ), add_zero]
  have hx_mem : ∀ cX, (eX + sX) + cX ∈ C.xStabilizerCode ↔ eX + cX ∈ C.xStabilizerCode := by
    intro cX; rw [add_right_comm eX sX cX]
    exact ⟨fun h ↦ by simpa using C.xStabilizerCode.sub_mem h hsX,
      fun h ↦ C.xStabilizerCode.add_mem h hsX⟩
  have hz_mem : ∀ cZ, (eZ + sZ) + cZ ∈ C.zStabilizerCode ↔ eZ + cZ ∈ C.zStabilizerCode := by
    intro cZ; rw [add_right_comm eZ sZ cZ]
    exact ⟨fun h ↦ by simpa using C.zStabilizerCode.sub_mem h hsZ,
      fun h ↦ C.zStabilizerCode.add_mem h hsZ⟩
  simp only [CausesLogicalFailure, IsMinWeightXCorrection, IsMinWeightZCorrection,
    hsynX, hsynZ, hx_mem, hz_mem]

private lemma zmod2_add_eq_sub {Q : Type*} (u v : Q → ZMod 2) : u + v = u - v := by
  ext i; simp only [Pi.add_apply, Pi.sub_apply]
  generalize u i = a; generalize v i = b; fin_cases a <;> fin_cases b <;> decide

/-- Any error pair `(eX, eZ)` of weight strictly below half the CSS distance is correctable. -/
theorem not_causesLogicalFailure_of_two_mul_lt_dist {Q C_X C_Z : Type*}
    [Fintype Q] [Fintype C_X] [Fintype C_Z] {C : CSSCode Q C_X C_Z} {eX eZ : Q → ZMod 2}
    (hX : 2 * (hammingNorm eX : ℕ∞) < C.xDistENat)
    (hZ : 2 * (hammingNorm eZ : ℕ∞) < C.zDistENat) :
    ¬ CausesLogicalFailure C eX eZ := by
  rintro (⟨cX, ⟨hsynX, hminX⟩, hnotX⟩ | ⟨cZ, ⟨hsynZ, hminZ⟩, hnotZ⟩)
  · have hcX_le : 2 * (hammingNorm cX : ℕ∞) < C.xDistENat :=
      lt_of_le_of_lt (by gcongr; exact hminX eX rfl) hX
    exact hnotX (zmod2_add_eq_sub eX cX ▸
      CSSCode.two_mul_hammingNorm_lt_zDistENat_implies_mem_zStabilizerCode
        (C := ⟨C.hZ, C.hX⟩) hsynX.symm hX hcX_le)
  · have hcZ_le : 2 * (hammingNorm cZ : ℕ∞) < C.zDistENat :=
      lt_of_le_of_lt (by gcongr; exact hminZ eZ rfl) hZ
    exact hnotZ (zmod2_add_eq_sub eZ cZ ▸
      CSSCode.two_mul_hammingNorm_lt_zDistENat_implies_mem_zStabilizerCode hsynZ.symm hZ hcZ_le)

/-- Every single-qubit error pair `(eX, eZ)` (`hammingNorm ≤ 1`) is correctable on
`rotatedSurfaceCode3` (`d = 3`). -/
theorem not_causesLogicalFailure_of_weight_le_one {eX eZ : Fin 9 → ZMod 2}
    (hX : hammingNorm eX ≤ 1) (hZ : hammingNorm eZ ≤ 1) :
    ¬ CausesLogicalFailure rotatedSurfaceCode3 eX eZ := by
  have hk : 0 < rotatedSurfaceCode3.logicalDim := by
    rw [rotatedSurfaceCode3_logicalDim]; exact Nat.one_pos
  have hdist : min rotatedSurfaceCode3.xDist rotatedSurfaceCode3.zDist = 3 :=
    rotatedSurfaceCode3_dist
  have hx_ge : (3 : ℕ∞) ≤ rotatedSurfaceCode3.xDistENat := by
    rw [CSSCode.xDistENat_eq_coe_xDist (CSSCode.xDistENat_ne_top_of_logicalDim_pos hk)]
    exact Nat.cast_le.mpr (le_trans (le_of_eq hdist.symm) (min_le_left _ _))
  have hz_ge : (3 : ℕ∞) ≤ rotatedSurfaceCode3.zDistENat := by
    rw [CSSCode.zDistENat_eq_coe_zDist (CSSCode.zDistENat_ne_top_of_logicalDim_pos hk)]
    exact Nat.cast_le.mpr (le_trans (le_of_eq hdist.symm) (min_le_right _ _))
  have hlt23 : ∀ w : ℕ, w ≤ 1 → (2 : ℕ∞) * (w : ℕ∞) < 3 := fun w hw ↦ by
    have hw' : (w : ℕ∞) ≤ 1 := Nat.cast_le.mpr hw
    calc (2 : ℕ∞) * (w : ℕ∞) ≤ 2 * 1 := by gcongr
      _ < 3 := by decide
  exact not_causesLogicalFailure_of_two_mul_lt_dist
    (lt_of_lt_of_le (hlt23 _ hX) hx_ge) (lt_of_lt_of_le (hlt23 _ hZ) hz_ge)

private def noLogicalFailure (Hcheck Hstab : Matrix (Fin 4) (Fin 9) (ZMod 2))
    (e : Fin 9 → ZMod 2) : Bool :=
  all512 fun mc ↦
    let c := vecOfNat 9 mc
    !(decide (Hcheck *ᵥ c = Hcheck *ᵥ e)) ||
      (any512 fun mc' ↦
        let c' := vecOfNat 9 mc'
        decide (Hcheck *ᵥ c' = Hcheck *ᵥ e) && decide (hammingNorm c' < hammingNorm c)) ||
      ((List.range 16).any fun a ↦ decide (vecOfNat 4 a ᵥ* Hstab = e + c))

private lemma not_exists_minWeight_of_noLogicalFailure
    {Hcheck Hstab : Matrix (Fin 4) (Fin 9) (ZMod 2)} {e : Fin 9 → ZMod 2}
    (h : noLogicalFailure Hcheck Hstab e = true) :
    ¬ ∃ c, (Hcheck *ᵥ c = Hcheck *ᵥ e ∧
        ∀ c', Hcheck *ᵥ c' = Hcheck *ᵥ e → hammingNorm c ≤ hammingNorm c') ∧
      e + c ∉ Hstab.generatedBy := by
  rintro ⟨c, ⟨hsyn, hmin⟩, hnot⟩
  obtain ⟨mc, hmc, rfl⟩ := exists_vecOfNat9 c
  have hrow := all512_spec h hmc
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
    List.mem_range, decide_eq_true_eq] at hrow
  rcases hrow with (hsyn_ne | hany) | ⟨a, _, ha⟩
  · exact absurd hsyn hsyn_ne
  · obtain ⟨mc', _, hband⟩ := any512_spec hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hband
    exact absurd (hmin (vecOfNat 9 mc') hband.1) (not_le_of_gt hband.2)
  · exact hnot ((Matrix.mem_generatedBy_iff (G := Hstab)).mpr ⟨vecOfNat 4 a, ha⟩)

private def isGoodError (Hstab : Matrix (Fin 4) (Fin 9) (ZMod 2))
    (h1 h2 e : Fin 9 → ZMod 2) : Bool :=
  decide (hammingNorm e ≤ 1) || decide (e = h1) || decide (e = h2) ||
    (List.finRange 4).any fun j ↦ decide (hammingNorm (e + Hstab.row j) ≤ 1)

private lemma not_causes_of_isGood {Hcheck Hstab : Matrix (Fin 4) (Fin 9) (ZMod 2)}
    (h1 h2 : Fin 9 → ZMod 2) (hf1 : noLogicalFailure Hcheck Hstab h1 = true)
    (hf2 : noLogicalFailure Hcheck Hstab h2 = true)
    (hsafe : ∀ e : Fin 9 → ZMod 2, hammingNorm e ≤ 1 →
      ¬ ∃ c, (Hcheck *ᵥ c = Hcheck *ᵥ e ∧
          ∀ c', Hcheck *ᵥ c' = Hcheck *ᵥ e → hammingNorm c ≤ hammingNorm c') ∧
        e + c ∉ Hstab.generatedBy)
    (hcomm : ∀ j : Fin 4, Hcheck *ᵥ Hstab.row j = 0)
    {e : Fin 9 → ZMod 2} (h : isGoodError Hstab h1 h2 e = true) :
    ¬ ∃ c, (Hcheck *ᵥ c = Hcheck *ᵥ e ∧
        ∀ c', Hcheck *ᵥ c' = Hcheck *ᵥ e → hammingNorm c ≤ hammingNorm c') ∧
      e + c ∉ Hstab.generatedBy := by
  simp only [isGoodError, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_finRange, true_and] at h
  rcases h with ((hw | rfl) | rfl) | ⟨j, hj⟩
  · exact hsafe e hw
  · exact not_exists_minWeight_of_noLogicalFailure hf1
  · exact not_exists_minWeight_of_noLogicalFailure hf2
  · have hsyn : Hcheck *ᵥ (e + Hstab.row j) = Hcheck *ᵥ e := by
      rw [Matrix.mulVec_add, hcomm j, add_zero]
    rintro ⟨c, hc, hnot⟩
    refine hsafe (e + Hstab.row j) hj ⟨c, hsyn ▸ hc, fun hmem ↦ hnot ?_⟩
    rw [add_right_comm e (Hstab.row j) c] at hmem
    simpa using Hstab.generatedBy.sub_mem hmem (Hstab.row_mem_generatedBy j)

private def faultRes (g : RotatedSC3Gate) (p : SinglePauli) (pq : SinglePauli × SinglePauli) :
    (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2) :=
  match g with
  | .xPlaqPrep idx => propagateXCheckPrep (xPlaqSchedule idx) p
  | .xPlaqCnot idx step => propagateXCheckCnot (xPlaqSchedule idx) step.1 pq
  | .xPlaqMeas _ => (0, 0)
  | .xBdyPrep idx => propagateXCheckPrep (xBdySchedule idx) p
  | .xBdyCnot idx step => propagateXCheckCnot (xBdySchedule idx) step.1 pq
  | .xBdyMeas _ => (0, 0)
  | .zPlaqPrep idx => propagateZCheckPrep (zPlaqSchedule idx) p
  | .zPlaqCnot idx step => propagateZCheckCnot (zPlaqSchedule idx) step.1 pq
  | .zPlaqMeas _ => (0, 0)
  | .zBdyPrep idx => propagateZCheckPrep (zBdySchedule idx) p
  | .zBdyCnot idx step => propagateZCheckCnot (zBdySchedule idx) step.1 pq
  | .zBdyMeas _ => (0, 0)

/-- **Single-fault tolerance of the 40-gate rotated surface code syndrome-extraction circuit**:
every single-gate fault `(g, f)` across all 40 gates (`408` total fault instances) produces a
data-qubit error pair `(eX, eZ)` that causes no logical failure under minimum-weight decoding. -/
theorem rotatedSurfaceCode3_single_fault_correctable (g : RotatedSC3Gate)
    (f : CircuitGateFault g.kind) :
    let (eX, eZ) := propagateRotatedSC3Fault g f
    ¬ CausesLogicalFailure rotatedSurfaceCode3 eX eZ := by
  let hx0 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 1, 1, 0, 0, 0]
  let hx1 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 0, 0, 1, 1, 0]
  let hz0 : Fin 9 → ZMod 2 := ![0, 1, 0, 0, 1, 0, 0, 0, 0]
  let hz1 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 0, 1, 0, 0, 1]
  let singlePaulis : List SinglePauli := [.I, .X, .Z, .Y]
  let ok (res : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2)) : Bool :=
    isGoodError rotatedSurfaceCode3HX hx0 hx1 res.1 &&
      isGoodError rotatedSurfaceCode3HZ hz0 hz1 res.2
  have hall : rotatedSC3GateList.all (fun g' ↦
      match g' with
      | .xPlaqPrep _ | .xBdyPrep _ | .zPlaqPrep _ | .zBdyPrep _
      | .xPlaqMeas _ | .xBdyMeas _ | .zPlaqMeas _ | .zBdyMeas _ =>
        singlePaulis.all fun p ↦ ok (faultRes g' p (.I, .I))
      | .xPlaqCnot _ _ | .xBdyCnot _ _ | .zPlaqCnot _ _ | .zBdyCnot _ _ =>
        singlePaulis.all fun a ↦ singlePaulis.all fun b ↦ ok (faultRes g' .I (a, b))) =
      true := by decide
  have hok : ok (propagateRotatedSC3Fault g f) = true := by
    have hgate := List.all_eq_true.mp hall g (Fintype.complete g)
    have hmem : ∀ p : SinglePauli, p ∈ singlePaulis := fun p ↦ by cases p <;> decide
    cases g with
    | xPlaqPrep _ | xBdyPrep _ | zPlaqPrep _ | zBdyPrep _
    | xPlaqMeas _ | xBdyMeas _ | zPlaqMeas _ | zBdyMeas _ =>
      exact List.all_eq_true.mp hgate f.1 (hmem f.1)
    | xPlaqCnot _ _ | xBdyCnot _ _ | zPlaqCnot _ _ | zBdyCnot _ _ =>
      exact List.all_eq_true.mp
        (List.all_eq_true.mp hgate f.1.1 (hmem f.1.1)) f.1.2 (hmem f.1.2)
  obtain ⟨hgoodX, hgoodZ⟩ := (Bool.and_eq_true _ _).mp hok
  have h0 : hammingNorm (0 : Fin 9 → ZMod 2) ≤ 1 := by decide
  rintro (hx | hz)
  · exact not_causes_of_isGood hx0 hx1 (by decide) (by decide)
      (fun e he h ↦ not_causesLogicalFailure_of_weight_le_one he h0 (Or.inl h))
      (fun j ↦ (CSSCode.mem_xNormalizerCode_iff _ _).mp
        (rotatedSurfaceCode3_commutes.xStabilizerCode_le_xNormalizerCode
          (rotatedSurfaceCode3.hX.row_mem_generatedBy j)))
      hgoodX hx
  · exact not_causes_of_isGood hz0 hz1 (by decide) (by decide)
      (fun e he h ↦ not_causesLogicalFailure_of_weight_le_one h0 he (Or.inr h))
      (fun k ↦ (CSSCode.mem_zNormalizerCode_iff _ _).mp
        (rotatedSurfaceCode3_commutes.zStabilizerCode_le_zNormalizerCode
          (rotatedSurfaceCode3.hZ.row_mem_generatedBy k)))
      hgoodZ hz

/-- Reversed CNOT schedule `NW → SW → NE → SE` on plaquette `X₀ = (1, 2, 4, 5)` (`[1, 4, 2, 5]`),
which violates hook-error safety. -/
@[expose, nolint defsWithUnderscore] def badX0Schedule : List (Fin 9) := [1, 4, 2, 5]

/-- Single CNOT fault `(X, I)` on the second CNOT (`SW = 4`) of `badX0Schedule`. -/
@[expose, nolint defsWithUnderscore]
def badX0CnotFault : CircuitGateFault .cnot := ⟨(.X, .I), by decide⟩

/-- **Hook-error counterexample (`simulation.tex:19-21`, Fig. 5)**: reversing the CNOT schedule on
plaquette `X₀ = (1, 2, 4, 5)` to `NW → SW → NE → SE` (`[1, 4, 2, 5]`) causes a single CNOT fault
`(X, I)` on the second CNOT to propagate to the vertical hook error `X_{\{2, 5\}}`, which decodes
under minimum-weight decoding to the weight-1 error `X_8` and induces the nontrivial logical `X`
failure `X_{\{2, 5, 8\}}`. -/
theorem badXStabCircuit_hook_logical_failure :
    let (eX, eZ) := propagateXCheckCnot badX0Schedule 1 badX0CnotFault.1
    eX = CSSCode.ofSupport {2, 5} ∧ eZ = 0 ∧
    IsMinWeightXCorrection rotatedSurfaceCode3 eX (CSSCode.ofSupport {8}) ∧
    eX + CSSCode.ofSupport {8} = CSSCode.ofSupport {2, 5, 8} ∧
    CSSCode.ofSupport ({2, 5, 8} : Finset (Fin 9)) ∈
      (rotatedSurfaceCode3.xNormalizerCode : Set (Fin 9 → ZMod 2)) \
        rotatedSurfaceCode3.xStabilizerCode ∧
    CausesLogicalFailure rotatedSurfaceCode3 eX eZ := by
  dsimp only
  set e := propagateXCheckCnot badX0Schedule 1 badX0CnotFault.1
  have heX : e.1 = CSSCode.ofSupport {2, 5} := by ext q; fin_cases q <;> decide
  have heZ : e.2 = 0 := by ext q; fin_cases q <;> decide
  have hsyn : rotatedSurfaceCode3.xSyndrome (CSSCode.ofSupport {8}) =
      rotatedSurfaceCode3.xSyndrome e.1 := by rw [heX]; ext k; fin_cases k <;> decide
  have hmin : ∀ c' : Fin 9 → ZMod 2,
      rotatedSurfaceCode3.xSyndrome c' = rotatedSurfaceCode3.xSyndrome e.1 →
      hammingNorm (CSSCode.ofSupport ({8} : Finset (Fin 9))) ≤ hammingNorm c' := by
    intro c' hc'
    rw [show hammingNorm (CSSCode.ofSupport ({8} : Finset (Fin 9))) = 1 by decide]
    by_contra hlt
    have hc0 : c' = 0 := by by_contra hnz; have := hammingNorm_pos_iff.mpr hnz; omega
    rw [hc0, heX] at hc'
    exact (by decide : rotatedSurfaceCode3.xSyndrome (0 : Fin 9 → ZMod 2) ≠
      rotatedSurfaceCode3.xSyndrome (CSSCode.ofSupport {2, 5})) hc'
  have hisMin : IsMinWeightXCorrection rotatedSurfaceCode3 e.1 (CSSCode.ofSupport {8}) :=
    ⟨hsyn, hmin⟩
  have hsum : e.1 + CSSCode.ofSupport {8} = CSSCode.ofSupport {2, 5, 8} := by
    rw [heX]; ext q; fin_cases q <;> decide
  have hnorm : CSSCode.ofSupport ({2, 5, 8} : Finset (Fin 9)) ∈
      rotatedSurfaceCode3.xNormalizerCode := by
    rw [CSSCode.mem_xNormalizerCode_iff]; ext k; fin_cases k <;> decide
  have hnotStab : CSSCode.ofSupport ({2, 5, 8} : Finset (Fin 9)) ∉
      rotatedSurfaceCode3.xStabilizerCode :=
    notMem_generatedBy_of_dot_one
      ((CSSCode.mem_zNormalizerCode_iff _ _).mp rotatedSurfaceCode3LogicalZ_mem_zNormalizerCode)
      (by decide)
  exact ⟨heX, heZ, hisMin, hsum, ⟨hnorm, hnotStab⟩,
    Or.inl ⟨CSSCode.ofSupport {8}, hisMin, hsum ▸ hnotStab⟩⟩

end SyndromeExtractionCircuits

/-! ### 4. `2d = 6`-round noisy-measurement spacetime circuit (`simulation.tex:27-40`) -/

section SpacetimeSyndromeExtraction

/-- Gates of the `2d = 6`-round syndrome-extraction spacetime circuit on `rotatedSurfaceCode3`
(`simulation.tex:27-34`, `6 × 40 = 240` gates). -/
abbrev RotatedSC3SpacetimeGate : Type :=
  Fin (syndromeExtractionRounds 3) × RotatedSC3Gate

/-- Gate kind of a spacetime gate `(r, g)`. -/
abbrev RotatedSC3SpacetimeGate.kind (rg : RotatedSC3SpacetimeGate) : CircuitGateKind :=
  rg.2.kind

theorem card_rotatedSC3SpacetimeGate : Fintype.card RotatedSC3SpacetimeGate = 240 := by
  rw [Fintype.card_prod, syndromeExtractionRounds_def, card_rotatedSC3Gate]
  simp

theorem total_single_faults_rotatedSC3Spacetime :
    (∑ rg : RotatedSC3SpacetimeGate, Fintype.card (CircuitGateFault rg.kind)) = 2448 := by
  rw [Fintype.sum_prod_type]
  change ∑ _ : Fin (syndromeExtractionRounds 3),
    ∑ g : RotatedSC3Gate, Fintype.card (CircuitGateFault g.kind) = 2448
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, total_single_faults_rotatedSC3,
    syndromeExtractionRounds_def]
  simp

/-- Ancilla measurement-flip `(mX, mZ)` induced in the current round by a single fault `f` on
`g : RotatedSC3Gate`: ancilla `Z`-errors flip `M_X` (`X`-checks, detecting `Z` errors), and
ancilla `X`-errors flip `M_Z` (`Z`-checks, detecting `X` errors). -/
@[expose, nolint defsWithUnderscore] def propagateRotatedSC3MeasFault (g : RotatedSC3Gate)
    (f : CircuitGateFault g.kind) : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) :=
  match g, f with
  | .xPlaqPrep idx, ⟨p, _⟩ => (Pi.single ⟨idx.1, by omega⟩ p.zBit, 0)
  | .xPlaqCnot idx _, ⟨pq, _⟩ => (Pi.single ⟨idx.1, by omega⟩ pq.1.zBit, 0)
  | .xPlaqMeas idx, ⟨p, _⟩ => (Pi.single ⟨idx.1, by omega⟩ p.zBit, 0)
  | .xBdyPrep idx, ⟨p, _⟩ => (Pi.single ⟨idx.1 + 2, by omega⟩ p.zBit, 0)
  | .xBdyCnot idx _, ⟨pq, _⟩ => (Pi.single ⟨idx.1 + 2, by omega⟩ pq.1.zBit, 0)
  | .xBdyMeas idx, ⟨p, _⟩ => (Pi.single ⟨idx.1 + 2, by omega⟩ p.zBit, 0)
  | .zPlaqPrep idx, ⟨p, _⟩ => (0, Pi.single ⟨idx.1, by omega⟩ p.xBit)
  | .zPlaqCnot idx _, ⟨pq, _⟩ => (0, Pi.single ⟨idx.1, by omega⟩ pq.2.xBit)
  | .zPlaqMeas idx, ⟨p, _⟩ => (0, Pi.single ⟨idx.1, by omega⟩ p.xBit)
  | .zBdyPrep idx, ⟨p, _⟩ => (0, Pi.single ⟨idx.1 + 2, by omega⟩ p.xBit)
  | .zBdyCnot idx _, ⟨pq, _⟩ => (0, Pi.single ⟨idx.1 + 2, by omega⟩ pq.2.xBit)
  | .zBdyMeas idx, ⟨p, _⟩ => (0, Pi.single ⟨idx.1 + 2, by omega⟩ p.xBit)

theorem propagateRotatedSC3MeasFault_xPlaqPrep (idx) (p : SinglePauli) (hp) :
    propagateRotatedSC3MeasFault (.xPlaqPrep idx) ⟨p, hp⟩ =
      (Pi.single ⟨idx.1, by omega⟩ p.zBit, 0) := rfl
theorem propagateRotatedSC3MeasFault_xPlaqCnot (idx s) (pq : SinglePauli × SinglePauli) (hpq) :
    propagateRotatedSC3MeasFault (.xPlaqCnot idx s) ⟨pq, hpq⟩ =
      (Pi.single ⟨idx.1, by omega⟩ pq.1.zBit, 0) := rfl
theorem propagateRotatedSC3MeasFault_xPlaqMeas (idx) (p : SinglePauli) (hp) :
    propagateRotatedSC3MeasFault (.xPlaqMeas idx) ⟨p, hp⟩ =
      (Pi.single ⟨idx.1, by omega⟩ p.zBit, 0) := rfl
theorem propagateRotatedSC3MeasFault_xBdyPrep (idx) (p : SinglePauli) (hp) :
    propagateRotatedSC3MeasFault (.xBdyPrep idx) ⟨p, hp⟩ =
      (Pi.single ⟨idx.1 + 2, by omega⟩ p.zBit, 0) := rfl
theorem propagateRotatedSC3MeasFault_xBdyCnot (idx s) (pq : SinglePauli × SinglePauli) (hpq) :
    propagateRotatedSC3MeasFault (.xBdyCnot idx s) ⟨pq, hpq⟩ =
      (Pi.single ⟨idx.1 + 2, by omega⟩ pq.1.zBit, 0) := rfl
theorem propagateRotatedSC3MeasFault_xBdyMeas (idx) (p : SinglePauli) (hp) :
    propagateRotatedSC3MeasFault (.xBdyMeas idx) ⟨p, hp⟩ =
      (Pi.single ⟨idx.1 + 2, by omega⟩ p.zBit, 0) := rfl
theorem propagateRotatedSC3MeasFault_zPlaqPrep (idx) (p : SinglePauli) (hp) :
    propagateRotatedSC3MeasFault (.zPlaqPrep idx) ⟨p, hp⟩ =
      (0, Pi.single ⟨idx.1, by omega⟩ p.xBit) := rfl
theorem propagateRotatedSC3MeasFault_zPlaqCnot (idx s) (pq : SinglePauli × SinglePauli) (hpq) :
    propagateRotatedSC3MeasFault (.zPlaqCnot idx s) ⟨pq, hpq⟩ =
      (0, Pi.single ⟨idx.1, by omega⟩ pq.2.xBit) := rfl
theorem propagateRotatedSC3MeasFault_zPlaqMeas (idx) (p : SinglePauli) (hp) :
    propagateRotatedSC3MeasFault (.zPlaqMeas idx) ⟨p, hp⟩ =
      (0, Pi.single ⟨idx.1, by omega⟩ p.xBit) := rfl
theorem propagateRotatedSC3MeasFault_zBdyPrep (idx) (p : SinglePauli) (hp) :
    propagateRotatedSC3MeasFault (.zBdyPrep idx) ⟨p, hp⟩ =
      (0, Pi.single ⟨idx.1 + 2, by omega⟩ p.xBit) := rfl
theorem propagateRotatedSC3MeasFault_zBdyCnot (idx s) (pq : SinglePauli × SinglePauli) (hpq) :
    propagateRotatedSC3MeasFault (.zBdyCnot idx s) ⟨pq, hpq⟩ =
      (0, Pi.single ⟨idx.1 + 2, by omega⟩ pq.2.xBit) := rfl
theorem propagateRotatedSC3MeasFault_zBdyMeas (idx) (p : SinglePauli) (hp) :
    propagateRotatedSC3MeasFault (.zBdyMeas idx) ⟨p, hp⟩ =
      (0, Pi.single ⟨idx.1 + 2, by omega⟩ p.xBit) := rfl

/-- Data-qubit `X`-error injected in round `r` by spacetime fault configuration `E`. -/
@[expose, nolint defsWithUnderscore] def roundDataX
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) : Fin 9 → ZMod 2 :=
  ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), (propagateRotatedSC3Fault x.1.2 x.2).1

/-- Data-qubit `Z`-error injected in round `r` by spacetime fault configuration `E`. -/
@[expose, nolint defsWithUnderscore] def roundDataZ
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) : Fin 9 → ZMod 2 :=
  ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), (propagateRotatedSC3Fault x.1.2 x.2).2

/-- `X`-check measurement flips in round `r` caused by spacetime fault configuration `E`. -/
@[expose, nolint defsWithUnderscore] def roundMeasX
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) : Fin 4 → ZMod 2 :=
  ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), (propagateRotatedSC3MeasFault x.1.2 x.2).1

/-- `Z`-check measurement flips in round `r` caused by spacetime fault configuration `E`. -/
@[expose, nolint defsWithUnderscore] def roundMeasZ
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) : Fin 4 → ZMod 2 :=
  ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), (propagateRotatedSC3MeasFault x.1.2 x.2).2

/-- Cumulative data-qubit `X`-error present at the end of round `r`. -/
@[expose, nolint defsWithUnderscore] def cumDataX
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) : Fin 9 → ZMod 2 :=
  ∑ r' ∈ Finset.univ.filter (fun r' ↦ r' ≤ r), roundDataX E r'

/-- Cumulative data-qubit `Z`-error present at the end of round `r`. -/
@[expose, nolint defsWithUnderscore] def cumDataZ
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) : Fin 9 → ZMod 2 :=
  ∑ r' ∈ Finset.univ.filter (fun r' ↦ r' ≤ r), roundDataZ E r'

/-- Noisy `Z`-check syndrome (detecting `X`-errors) in round `r`. -/
@[expose, nolint defsWithUnderscore] def spacetimeXSyndrome
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) : Fin 4 → ZMod 2 :=
  rotatedSurfaceCode3.xSyndrome (cumDataX E r) + roundMeasZ E r

/-- Noisy `X`-check syndrome (detecting `Z`-errors) in round `r`. -/
@[expose, nolint defsWithUnderscore] def spacetimeZSyndrome
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) : Fin 4 → ZMod 2 :=
  rotatedSurfaceCode3.zSyndrome (cumDataZ E r) + roundMeasX E r

/-- Spacetime `Z`-check detector (round-to-round syndrome difference) at round `r`. -/
@[expose, nolint defsWithUnderscore] def spacetimeXDetector
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) : Fin 4 → ZMod 2 :=
  if _ : r.1 = 0 then spacetimeXSyndrome E r
  else spacetimeXSyndrome E r + spacetimeXSyndrome E ⟨r.1 - 1, by omega⟩

/-- Spacetime `X`-check detector (round-to-round syndrome difference) at round `r`. -/
@[expose, nolint defsWithUnderscore] def spacetimeZDetector
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) : Fin 4 → ZMod 2 :=
  if _ : r.1 = 0 then spacetimeZSyndrome E r
  else spacetimeZSyndrome E r + spacetimeZSyndrome E ⟨r.1 - 1, by omega⟩

private lemma zmod2_add_self {α : Type*} (a : α → ZMod 2) : a + a = 0 := by
  ext x; simp only [Pi.add_apply, Pi.zero_apply]
  generalize a x = u; fin_cases u <;> decide

theorem spacetimeXDetector_eq_iff
    (C E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)) :
    spacetimeXDetector C = spacetimeXDetector E ↔
      spacetimeXSyndrome C = spacetimeXSyndrome E := by
  constructor
  · intro h; funext r
    obtain ⟨n, hn⟩ := r
    induction n with
    | zero => simpa [spacetimeXDetector] using congrFun h ⟨0, hn⟩
    | succ n ih =>
      have h' := congrFun h ⟨n + 1, hn⟩
      simp only [spacetimeXDetector, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel] at h'
      have ih' := ih (by omega)
      rw [ih'] at h'
      have := congrArg (· + spacetimeXSyndrome E ⟨n, by omega⟩) h'
      simpa [add_assoc, zmod2_add_self] using this
  · intro h; funext r; simp [spacetimeXDetector, h]

theorem spacetimeZDetector_eq_iff
    (C E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)) :
    spacetimeZDetector C = spacetimeZDetector E ↔
      spacetimeZSyndrome C = spacetimeZSyndrome E := by
  constructor
  · intro h; funext r
    obtain ⟨n, hn⟩ := r
    induction n with
    | zero => simpa [spacetimeZDetector] using congrFun h ⟨0, hn⟩
    | succ n ih =>
      have h' := congrFun h ⟨n + 1, hn⟩
      simp only [spacetimeZDetector, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel] at h'
      have ih' := ih (by omega)
      rw [ih'] at h'
      have := congrArg (· + spacetimeZSyndrome E ⟨n, by omega⟩) h'
      simpa [add_assoc, zmod2_add_self] using this
  · intro h; funext r; simp [spacetimeZDetector, h]

/-- Cumulative data-qubit `X`-error from the first `d = 3` rounds (`simulation.tex:33`). -/
@[expose, nolint defsWithUnderscore] def firstDRoundsDataX
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)) :
    Fin 9 → ZMod 2 :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin (syndromeExtractionRounds 3) ↦ r.1 < 3), roundDataX E r

/-- Cumulative data-qubit `Z`-error from the first `d = 3` rounds (`simulation.tex:33`). -/
@[expose, nolint defsWithUnderscore] def firstDRoundsDataZ
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)) :
    Fin 9 → ZMod 2 :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin (syndromeExtractionRounds 3) ↦ r.1 < 3), roundDataZ E r

/-- Minimum-weight spacetime `X`-syndrome explanation over the `2d = 6`-round circuit. -/
@[expose, nolint defsWithUnderscore] def IsMinWeightSpacetimeXCorrection
    (E CX : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)) : Prop :=
  spacetimeXSyndrome CX = spacetimeXSyndrome E ∧
    ∀ C', spacetimeXSyndrome C' = spacetimeXSyndrome E → CX.pairs.card ≤ C'.pairs.card

/-- Minimum-weight spacetime `Z`-syndrome explanation over the `2d = 6`-round circuit. -/
@[expose, nolint defsWithUnderscore] def IsMinWeightSpacetimeZCorrection
    (E CZ : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)) : Prop :=
  spacetimeZSyndrome CZ = spacetimeZSyndrome E ∧
    ∀ C', spacetimeZSyndrome C' = spacetimeZSyndrome E → CZ.pairs.card ≤ C'.pairs.card

/-- Residual `X` logical failure after correcting the first `d = 3` rounds via a minimum-weight
`2d = 6`-round spacetime explanation (`simulation.tex:30-40`). -/
@[expose, nolint defsWithUnderscore] def rotatedSC3SpacetimeCausesXFailure
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)) : Prop :=
  ∃ CX, IsMinWeightSpacetimeXCorrection E CX ∧
    ∃ cX,
      IsMinWeightXCorrection rotatedSurfaceCode3 (firstDRoundsDataX E + firstDRoundsDataX CX) cX ∧
      (firstDRoundsDataX E + firstDRoundsDataX CX) + cX ∉ rotatedSurfaceCode3.xStabilizerCode

/-- Residual `Z` logical failure after correcting the first `d = 3` rounds via a minimum-weight
`2d = 6`-round spacetime explanation (`simulation.tex:30-40`). -/
@[expose, nolint defsWithUnderscore] def rotatedSC3SpacetimeCausesZFailure
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)) : Prop :=
  ∃ CZ, IsMinWeightSpacetimeZCorrection E CZ ∧
    ∃ cZ,
      IsMinWeightZCorrection rotatedSurfaceCode3 (firstDRoundsDataZ E + firstDRoundsDataZ CZ) cZ ∧
      (firstDRoundsDataZ E + firstDRoundsDataZ CZ) + cZ ∉ rotatedSurfaceCode3.zStabilizerCode

/-- Spacetime logical failure predicate on the `2d = 6`-round (`240`-gate) noisy-measurement
syndrome-extraction circuit (`simulation.tex:27-40`). -/
@[expose, nolint defsWithUnderscore] def rotatedSC3SpacetimeCausesFailure
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)) : Prop :=
  rotatedSC3SpacetimeCausesXFailure E ∨ rotatedSC3SpacetimeCausesZFailure E

theorem roundDataX_def
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) : roundDataX E r =
      ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), (propagateRotatedSC3Fault x.1.2 x.2).1 := rfl
theorem roundDataZ_def
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) : roundDataZ E r =
      ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), (propagateRotatedSC3Fault x.1.2 x.2).2 := rfl
theorem roundMeasX_def
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) : roundMeasX E r =
      ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), (propagateRotatedSC3MeasFault x.1.2 x.2).1 := rfl
theorem roundMeasZ_def
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) : roundMeasZ E r =
      ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), (propagateRotatedSC3MeasFault x.1.2 x.2).2 := rfl
theorem cumDataX_def (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) :
    cumDataX E r = ∑ r' ∈ Finset.univ.filter (fun r' ↦ r' ≤ r), roundDataX E r' := rfl
theorem cumDataZ_def (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) :
    cumDataZ E r = ∑ r' ∈ Finset.univ.filter (fun r' ↦ r' ≤ r), roundDataZ E r' := rfl
theorem spacetimeXSyndrome_def
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) :
    spacetimeXSyndrome E r = rotatedSurfaceCode3.xSyndrome (cumDataX E r) + roundMeasZ E r := rfl
theorem spacetimeZSyndrome_def
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds 3)) :
    spacetimeZSyndrome E r = rotatedSurfaceCode3.zSyndrome (cumDataZ E r) + roundMeasX E r := rfl
theorem firstDRoundsDataX_def
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)) :
    firstDRoundsDataX E = ∑ r ∈ Finset.univ.filter
      (fun r : Fin (syndromeExtractionRounds 3) ↦ r.1 < 3), roundDataX E r := rfl
theorem firstDRoundsDataZ_def
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)) :
    firstDRoundsDataZ E = ∑ r ∈ Finset.univ.filter
      (fun r : Fin (syndromeExtractionRounds 3) ↦ r.1 < 3), roundDataZ E r := rfl
theorem IsMinWeightSpacetimeXCorrection_def
    (E CX : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)) :
    IsMinWeightSpacetimeXCorrection E CX ↔ spacetimeXSyndrome CX = spacetimeXSyndrome E ∧
      ∀ C', spacetimeXSyndrome C' = spacetimeXSyndrome E → CX.pairs.card ≤ C'.pairs.card := Iff.rfl
theorem IsMinWeightSpacetimeZCorrection_def
    (E CZ : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)) :
    IsMinWeightSpacetimeZCorrection E CZ ↔ spacetimeZSyndrome CZ = spacetimeZSyndrome E ∧
      ∀ C', spacetimeZSyndrome C' = spacetimeZSyndrome E → CZ.pairs.card ≤ C'.pairs.card := Iff.rfl
theorem rotatedSC3SpacetimeCausesXFailure_def
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)) :
    rotatedSC3SpacetimeCausesXFailure E ↔ ∃ CX, IsMinWeightSpacetimeXCorrection E CX ∧ ∃ cX,
      IsMinWeightXCorrection rotatedSurfaceCode3 (firstDRoundsDataX E + firstDRoundsDataX CX) cX ∧
      (firstDRoundsDataX E + firstDRoundsDataX CX) + cX ∉
        rotatedSurfaceCode3.xStabilizerCode := by rfl
theorem rotatedSC3SpacetimeCausesZFailure_def
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)) :
    rotatedSC3SpacetimeCausesZFailure E ↔ ∃ CZ, IsMinWeightSpacetimeZCorrection E CZ ∧ ∃ cZ,
      IsMinWeightZCorrection rotatedSurfaceCode3 (firstDRoundsDataZ E + firstDRoundsDataZ CZ) cZ ∧
      (firstDRoundsDataZ E + firstDRoundsDataZ CZ) + cZ ∉
        rotatedSurfaceCode3.zStabilizerCode := by rfl

private lemma xGoodError_table_eq_syndrome_mem :
    let hx0 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 1, 1, 0, 0, 0]
    let hx1 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 0, 0, 1, 1, 0]
    let reps : List (Fin 9 → ZMod 2) :=
      [0, hx0, hx1] ++ (List.finRange 9).map fun q ↦ CSSCode.ofSupport {q}
    reps.all (fun u ↦ reps.all fun v ↦
      !(decide (rotatedSurfaceCode3.xSyndrome u = rotatedSurfaceCode3.xSyndrome v)) ||
        ((List.range 16).any fun a ↦ decide (vecOfNat 4 a ᵥ* rotatedSurfaceCode3HX = u + v))) =
      true := by decide

private lemma zGoodError_table_eq_syndrome_mem :
    let hz0 : Fin 9 → ZMod 2 := ![0, 1, 0, 0, 1, 0, 0, 0, 0]
    let hz1 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 0, 1, 0, 0, 1]
    let reps : List (Fin 9 → ZMod 2) :=
      [0, hz0, hz1] ++ (List.finRange 9).map fun q ↦ CSSCode.ofSupport {q}
    reps.all (fun u ↦ reps.all fun v ↦
      !(decide (rotatedSurfaceCode3.zSyndrome u = rotatedSurfaceCode3.zSyndrome v)) ||
        ((List.range 16).any fun a ↦ decide (vecOfNat 4 a ᵥ* rotatedSurfaceCode3HZ = u + v))) =
      true := by decide

private lemma propagateRotatedSC3Fault_isGood (g : RotatedSC3Gate)
    (f : CircuitGateFault g.kind) :
    let hx0 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 1, 1, 0, 0, 0]
    let hx1 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 0, 0, 1, 1, 0]
    let hz0 : Fin 9 → ZMod 2 := ![0, 1, 0, 0, 1, 0, 0, 0, 0]
    let hz1 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 0, 1, 0, 0, 1]
    isGoodError rotatedSurfaceCode3HX hx0 hx1 (propagateRotatedSC3Fault g f).1 = true ∧
      isGoodError rotatedSurfaceCode3HZ hz0 hz1 (propagateRotatedSC3Fault g f).2 = true := by
  let hx0 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 1, 1, 0, 0, 0]
  let hx1 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 0, 0, 1, 1, 0]
  let hz0 : Fin 9 → ZMod 2 := ![0, 1, 0, 0, 1, 0, 0, 0, 0]
  let hz1 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 0, 1, 0, 0, 1]
  let singlePaulis : List SinglePauli := [.I, .X, .Z, .Y]
  let ok (res : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2)) : Bool :=
    isGoodError rotatedSurfaceCode3HX hx0 hx1 res.1 &&
      isGoodError rotatedSurfaceCode3HZ hz0 hz1 res.2
  have hall : rotatedSC3GateList.all (fun g' ↦
      match g' with
      | .xPlaqPrep _ | .xBdyPrep _ | .zPlaqPrep _ | .zBdyPrep _
      | .xPlaqMeas _ | .xBdyMeas _ | .zPlaqMeas _ | .zBdyMeas _ =>
        singlePaulis.all fun p ↦ ok (faultRes g' p (.I, .I))
      | .xPlaqCnot _ _ | .xBdyCnot _ _ | .zPlaqCnot _ _ | .zBdyCnot _ _ =>
        singlePaulis.all fun a ↦ singlePaulis.all fun b ↦ ok (faultRes g' .I (a, b))) =
      true := by decide
  have hgate := List.all_eq_true.mp hall g (Fintype.complete g)
  have hmem : ∀ p : SinglePauli, p ∈ singlePaulis := fun p ↦ by cases p <;> decide
  have hok : ok (propagateRotatedSC3Fault g f) = true := by
    cases g with
    | xPlaqPrep _ | xBdyPrep _ | zPlaqPrep _ | zBdyPrep _
    | xPlaqMeas _ | xBdyMeas _ | zPlaqMeas _ | zBdyMeas _ =>
      exact List.all_eq_true.mp hgate f.1 (hmem f.1)
    | xPlaqCnot _ _ | xBdyCnot _ _ | zPlaqCnot _ _ | zBdyCnot _ _ =>
      exact List.all_eq_true.mp
        (List.all_eq_true.mp hgate f.1.1 (hmem f.1.1)) f.1.2 (hmem f.1.2)
  exact (Bool.and_eq_true _ _).mp hok

private lemma exists_rep_of_isGood {Hcheck Hstab : Matrix (Fin 4) (Fin 9) (ZMod 2)}
    (h1 h2 e : Fin 9 → ZMod 2) (hcomm : ∀ j : Fin 4, Hcheck *ᵥ Hstab.row j = 0)
    (hgood : isGoodError Hstab h1 h2 e = true) :
    ∃ u ∈ [0, h1, h2] ++ (List.finRange 9).map (fun q ↦ CSSCode.ofSupport {q}),
      Hcheck *ᵥ u = Hcheck *ᵥ e ∧ u + e ∈ Hstab.generatedBy := by
  let reps := [0, h1, h2] ++ (List.finRange 9).map (fun q ↦ CSSCode.ofSupport {q})
  have hweight1 : ∀ w : Fin 9 → ZMod 2, hammingNorm w ≤ 1 →
      ∃ u ∈ reps, u = w := by
    intro w hw
    by_cases hw0 : hammingNorm w = 0
    · refine ⟨0, by simp [reps], ?_⟩
      ext q; by_contra hne
      have hpos : 0 < hammingNorm w :=
        hammingNorm_pos_iff.mpr (fun heq ↦ hne (congrFun heq q).symm)
      omega
    · have hw1 : hammingNorm w = 1 := by omega
      have hcard : (CSSCode.support w).card = 1 := by
        rwa [CSSCode.card_support_eq_hammingNorm]
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
      refine ⟨CSSCode.ofSupport {q}, ?_, ?_⟩
      · simp [reps, List.mem_finRange]
      · rw [← CSSCode.ofSupport_support w, hq]
  simp only [isGoodError, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_finRange, true_and] at hgood
  rcases hgood with ((hw | rfl) | rfl) | ⟨j, hj⟩
  · obtain ⟨u, hu, rfl⟩ := hweight1 e hw
    exact ⟨u, hu, rfl, by simp [zmod2_add_eq_sub, Hstab.generatedBy.zero_mem]⟩
  · exact ⟨e, by simp only [List.mem_append, List.mem_cons, true_or, or_true], rfl,
      by simp [zmod2_add_eq_sub, Hstab.generatedBy.zero_mem]⟩
  · exact ⟨e, by simp only [List.mem_append, List.mem_cons, true_or, or_true], rfl,
      by simp [zmod2_add_eq_sub, Hstab.generatedBy.zero_mem]⟩
  · obtain ⟨u, hu, hu_eq⟩ := hweight1 (e + Hstab.row j) hj
    refine ⟨u, hu, ?_, ?_⟩
    · rw [hu_eq, Matrix.mulVec_add, hcomm j, add_zero]
    · rw [hu_eq, add_right_comm]
      simpa [zmod2_add_self] using Hstab.row_mem_generatedBy j

private lemma single_fault_x_syndrome_eq_implies_sub_mem {g₁ g₂ : RotatedSC3Gate}
    {f₁ : CircuitGateFault g₁.kind} {f₂ : CircuitGateFault g₂.kind}
    (hsyn : rotatedSurfaceCode3.xSyndrome (propagateRotatedSC3Fault g₁ f₁).1 =
      rotatedSurfaceCode3.xSyndrome (propagateRotatedSC3Fault g₂ f₂).1) :
    (propagateRotatedSC3Fault g₁ f₁).1 + (propagateRotatedSC3Fault g₂ f₂).1 ∈
      rotatedSurfaceCode3.xStabilizerCode := by
  let hx0 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 1, 1, 0, 0, 0]
  let hx1 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 0, 0, 1, 1, 0]
  have hcomm : ∀ j : Fin 4, rotatedSurfaceCode3HZ *ᵥ rotatedSurfaceCode3HX.row j = 0 := fun j ↦
    (CSSCode.mem_xNormalizerCode_iff _ _).mp
      (rotatedSurfaceCode3_commutes.xStabilizerCode_le_xNormalizerCode
        (rotatedSurfaceCode3.hX.row_mem_generatedBy j))
  obtain ⟨u, hu, husyn, hustab⟩ := exists_rep_of_isGood hx0 hx1
    (propagateRotatedSC3Fault g₁ f₁).1 hcomm (propagateRotatedSC3Fault_isGood g₁ f₁).1
  obtain ⟨v, hv, hvsyn, hvstab⟩ := exists_rep_of_isGood hx0 hx1
    (propagateRotatedSC3Fault g₂ f₂).1 hcomm (propagateRotatedSC3Fault_isGood g₂ f₂).1
  have huv_syn : rotatedSurfaceCode3.xSyndrome u = rotatedSurfaceCode3.xSyndrome v := by
    change rotatedSurfaceCode3HZ *ᵥ u = rotatedSurfaceCode3HZ *ᵥ v
    rw [husyn, hvsyn]; exact hsyn
  have htab := List.all_eq_true.mp (List.all_eq_true.mp xGoodError_table_eq_syndrome_mem u hu) v hv
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
    List.mem_range, decide_eq_true_eq] at htab
  rcases htab with hne | ⟨a, _, ha⟩
  · exact absurd huv_syn hne
  · have huv_stab : u + v ∈ rotatedSurfaceCode3.xStabilizerCode :=
      (Matrix.mem_generatedBy_iff (G := rotatedSurfaceCode3HX)).mpr ⟨vecOfNat 4 a, ha⟩
    have hsum : (propagateRotatedSC3Fault g₁ f₁).1 + (propagateRotatedSC3Fault g₂ f₂).1 =
        (u + (propagateRotatedSC3Fault g₁ f₁).1) +
        (v + (propagateRotatedSC3Fault g₂ f₂).1) + (u + v) := by
      ext q; simp only [Pi.add_apply]
      generalize u q = uq; generalize v q = vq
      generalize (propagateRotatedSC3Fault g₁ f₁).1 q = x1
      generalize (propagateRotatedSC3Fault g₂ f₂).1 q = x2
      fin_cases uq <;> fin_cases vq <;> fin_cases x1 <;> fin_cases x2 <;> decide
    rw [hsum]
    exact rotatedSurfaceCode3.xStabilizerCode.add_mem
      (rotatedSurfaceCode3.xStabilizerCode.add_mem hustab hvstab) huv_stab

private lemma single_fault_z_syndrome_eq_implies_sub_mem {g₁ g₂ : RotatedSC3Gate}
    {f₁ : CircuitGateFault g₁.kind} {f₂ : CircuitGateFault g₂.kind}
    (hsyn : rotatedSurfaceCode3.zSyndrome (propagateRotatedSC3Fault g₁ f₁).2 =
      rotatedSurfaceCode3.zSyndrome (propagateRotatedSC3Fault g₂ f₂).2) :
    (propagateRotatedSC3Fault g₁ f₁).2 + (propagateRotatedSC3Fault g₂ f₂).2 ∈
      rotatedSurfaceCode3.zStabilizerCode := by
  let hz0 : Fin 9 → ZMod 2 := ![0, 1, 0, 0, 1, 0, 0, 0, 0]
  let hz1 : Fin 9 → ZMod 2 := ![0, 0, 0, 0, 0, 1, 0, 0, 1]
  have hcomm : ∀ j : Fin 4, rotatedSurfaceCode3HX *ᵥ rotatedSurfaceCode3HZ.row j = 0 := fun j ↦
    (CSSCode.mem_zNormalizerCode_iff _ _).mp
      (rotatedSurfaceCode3_commutes.zStabilizerCode_le_zNormalizerCode
        (rotatedSurfaceCode3.hZ.row_mem_generatedBy j))
  obtain ⟨u, hu, husyn, hustab⟩ := exists_rep_of_isGood hz0 hz1
    (propagateRotatedSC3Fault g₁ f₁).2 hcomm (propagateRotatedSC3Fault_isGood g₁ f₁).2
  obtain ⟨v, hv, hvsyn, hvstab⟩ := exists_rep_of_isGood hz0 hz1
    (propagateRotatedSC3Fault g₂ f₂).2 hcomm (propagateRotatedSC3Fault_isGood g₂ f₂).2
  have huv_syn : rotatedSurfaceCode3.zSyndrome u = rotatedSurfaceCode3.zSyndrome v := by
    change rotatedSurfaceCode3HX *ᵥ u = rotatedSurfaceCode3HX *ᵥ v
    rw [husyn, hvsyn]; exact hsyn
  have htab := List.all_eq_true.mp (List.all_eq_true.mp zGoodError_table_eq_syndrome_mem u hu) v hv
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
    List.mem_range, decide_eq_true_eq] at htab
  rcases htab with hne | ⟨a, _, ha⟩
  · exact absurd huv_syn hne
  · have huv_stab : u + v ∈ rotatedSurfaceCode3.zStabilizerCode :=
      (Matrix.mem_generatedBy_iff (G := rotatedSurfaceCode3HZ)).mpr ⟨vecOfNat 4 a, ha⟩
    have hsum : (propagateRotatedSC3Fault g₁ f₁).2 + (propagateRotatedSC3Fault g₂ f₂).2 =
        (u + (propagateRotatedSC3Fault g₁ f₁).2) +
        (v + (propagateRotatedSC3Fault g₂ f₂).2) + (u + v) := by
      ext q; simp only [Pi.add_apply]
      generalize u q = uq; generalize v q = vq
      generalize (propagateRotatedSC3Fault g₁ f₁).2 q = z1
      generalize (propagateRotatedSC3Fault g₂ f₂).2 q = z2
      fin_cases uq <;> fin_cases vq <;> fin_cases z1 <;> fin_cases z2 <;> decide
    rw [hsum]
    exact rotatedSurfaceCode3.zStabilizerCode.add_mem
      (rotatedSurfaceCode3.zStabilizerCode.add_mem hustab hvstab) huv_stab

private lemma roundDataX_empty (r : Fin (syndromeExtractionRounds 3)) :
    roundDataX (emptyCircuitEvent (G := RotatedSC3SpacetimeGate)
      (F := fun rg ↦ CircuitGateFault rg.kind)) r = 0 := by simp [roundDataX]

private lemma roundDataZ_empty (r : Fin (syndromeExtractionRounds 3)) :
    roundDataZ (emptyCircuitEvent (G := RotatedSC3SpacetimeGate)
      (F := fun rg ↦ CircuitGateFault rg.kind)) r = 0 := by simp [roundDataZ]

private lemma roundMeasX_empty (r : Fin (syndromeExtractionRounds 3)) :
    roundMeasX (emptyCircuitEvent (G := RotatedSC3SpacetimeGate)
      (F := fun rg ↦ CircuitGateFault rg.kind)) r = 0 := by simp [roundMeasX]

private lemma roundMeasZ_empty (r : Fin (syndromeExtractionRounds 3)) :
    roundMeasZ (emptyCircuitEvent (G := RotatedSC3SpacetimeGate)
      (F := fun rg ↦ CircuitGateFault rg.kind)) r = 0 := by simp [roundMeasZ]

@[simp] private lemma spacetimeXSyndrome_empty :
    spacetimeXSyndrome (emptyCircuitEvent (G := RotatedSC3SpacetimeGate)
      (F := fun rg ↦ CircuitGateFault rg.kind)) = 0 := by
  funext r
  simp [spacetimeXSyndrome, cumDataX, roundDataX_empty, roundMeasZ_empty,
    CSSCode.xSyndrome, Matrix.mulVec_zero]

@[simp] private lemma spacetimeZSyndrome_empty :
    spacetimeZSyndrome (emptyCircuitEvent (G := RotatedSC3SpacetimeGate)
      (F := fun rg ↦ CircuitGateFault rg.kind)) = 0 := by
  funext r
  simp [spacetimeZSyndrome, cumDataZ, roundDataZ_empty, roundMeasX_empty,
    CSSCode.zSyndrome, Matrix.mulVec_zero]

private lemma singleton_roundDataX (rg : RotatedSC3SpacetimeGate) (f : CircuitGateFault rg.kind)
    (r : Fin (syndromeExtractionRounds 3)) : roundDataX ⟨{⟨rg, f⟩}, singleton_unique _⟩ r =
      if rg.1 = r then (propagateRotatedSC3Fault rg.2 f).1 else 0 := by
  rw [roundDataX, Finset.filter_singleton]; split_ifs with h <;> simp

private lemma singleton_roundDataZ (rg : RotatedSC3SpacetimeGate) (f : CircuitGateFault rg.kind)
    (r : Fin (syndromeExtractionRounds 3)) : roundDataZ ⟨{⟨rg, f⟩}, singleton_unique _⟩ r =
      if rg.1 = r then (propagateRotatedSC3Fault rg.2 f).2 else 0 := by
  rw [roundDataZ, Finset.filter_singleton]; split_ifs with h <;> simp

private lemma singleton_roundMeasX (rg : RotatedSC3SpacetimeGate) (f : CircuitGateFault rg.kind)
    (r : Fin (syndromeExtractionRounds 3)) : roundMeasX ⟨{⟨rg, f⟩}, singleton_unique _⟩ r =
      if rg.1 = r then (propagateRotatedSC3MeasFault rg.2 f).1 else 0 := by
  rw [roundMeasX, Finset.filter_singleton]; split_ifs with h <;> simp

private lemma singleton_roundMeasZ (rg : RotatedSC3SpacetimeGate) (f : CircuitGateFault rg.kind)
    (r : Fin (syndromeExtractionRounds 3)) : roundMeasZ ⟨{⟨rg, f⟩}, singleton_unique _⟩ r =
      if rg.1 = r then (propagateRotatedSC3MeasFault rg.2 f).2 else 0 := by
  rw [roundMeasZ, Finset.filter_singleton]; split_ifs with h <;> simp

private lemma singleton_cumDataX (rg : RotatedSC3SpacetimeGate) (f : CircuitGateFault rg.kind)
    (r : Fin (syndromeExtractionRounds 3)) : cumDataX ⟨{⟨rg, f⟩}, singleton_unique _⟩ r =
      if rg.1 ≤ r then (propagateRotatedSC3Fault rg.2 f).1 else 0 := by
  simp only [cumDataX, singleton_roundDataX]; rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma singleton_cumDataZ (rg : RotatedSC3SpacetimeGate) (f : CircuitGateFault rg.kind)
    (r : Fin (syndromeExtractionRounds 3)) : cumDataZ ⟨{⟨rg, f⟩}, singleton_unique _⟩ r =
      if rg.1 ≤ r then (propagateRotatedSC3Fault rg.2 f).2 else 0 := by
  simp only [cumDataZ, singleton_roundDataZ]; rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma singleton_firstDRoundsDataX (rg : RotatedSC3SpacetimeGate)
    (f : CircuitGateFault rg.kind) : firstDRoundsDataX ⟨{⟨rg, f⟩}, singleton_unique _⟩ =
      if rg.1.1 < 3 then (propagateRotatedSC3Fault rg.2 f).1 else 0 := by
  simp only [firstDRoundsDataX, singleton_roundDataX]; rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma singleton_firstDRoundsDataZ (rg : RotatedSC3SpacetimeGate)
    (f : CircuitGateFault rg.kind) : firstDRoundsDataZ ⟨{⟨rg, f⟩}, singleton_unique _⟩ =
      if rg.1.1 < 3 then (propagateRotatedSC3Fault rg.2 f).2 else 0 := by
  simp only [firstDRoundsDataZ, singleton_roundDataZ]; rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma not_causes_of_xSingleFault_sum {g : RotatedSC3Gate}
    (f : CircuitGateFault g.kind) {s : Fin 9 → ZMod 2}
    (hs : s ∈ rotatedSurfaceCode3.xStabilizerCode) :
    ¬ ∃ cX, IsMinWeightXCorrection rotatedSurfaceCode3 ((propagateRotatedSC3Fault g f).1 + s) cX ∧
      ((propagateRotatedSC3Fault g f).1 + s) + cX ∉ rotatedSurfaceCode3.xStabilizerCode := by
  have h0 : ¬ CausesLogicalFailure rotatedSurfaceCode3 (propagateRotatedSC3Fault g f).1
      (propagateRotatedSC3Fault g f).2 := rotatedSurfaceCode3_single_fault_correctable g f
  have h1 : ¬ CausesLogicalFailure rotatedSurfaceCode3 ((propagateRotatedSC3Fault g f).1 + s)
      ((propagateRotatedSC3Fault g f).2 + 0) := by
    rw [causesLogicalFailure_add_stabilizer rotatedSurfaceCode3_commutes hs
      rotatedSurfaceCode3.zStabilizerCode.zero_mem]
    exact h0
  exact fun hx ↦ h1 (Or.inl hx)

private lemma not_causes_of_zSingleFault_sum {g : RotatedSC3Gate}
    (f : CircuitGateFault g.kind) {s : Fin 9 → ZMod 2}
    (hs : s ∈ rotatedSurfaceCode3.zStabilizerCode) :
    ¬ ∃ cZ, IsMinWeightZCorrection rotatedSurfaceCode3 ((propagateRotatedSC3Fault g f).2 + s) cZ ∧
      ((propagateRotatedSC3Fault g f).2 + s) + cZ ∉ rotatedSurfaceCode3.zStabilizerCode := by
  have h0 : ¬ CausesLogicalFailure rotatedSurfaceCode3 (propagateRotatedSC3Fault g f).1
      (propagateRotatedSC3Fault g f).2 := rotatedSurfaceCode3_single_fault_correctable g f
  have h1 : ¬ CausesLogicalFailure rotatedSurfaceCode3 ((propagateRotatedSC3Fault g f).1 + 0)
      ((propagateRotatedSC3Fault g f).2 + s) := by
    rw [causesLogicalFailure_add_stabilizer rotatedSurfaceCode3_commutes
      rotatedSurfaceCode3.xStabilizerCode.zero_mem hs]
    exact h0
  exact fun hz ↦ h1 (Or.inr hz)

/-- The empty spacetime fault event causes no logical failure. -/
theorem not_rotatedSC3SpacetimeCausesFailure_empty :
    ¬ rotatedSC3SpacetimeCausesFailure emptyCircuitEvent := by
  have hw0 : hammingNorm (0 : Fin 9 → ZMod 2) ≤ 1 := by decide
  have hfX : firstDRoundsDataX emptyCircuitEvent = 0 := by
    simp [firstDRoundsDataX, roundDataX_empty]
  have hfZ : firstDRoundsDataZ emptyCircuitEvent = 0 := by
    simp [firstDRoundsDataZ, roundDataZ_empty]
  rintro (⟨CX, hCX, cX, hcX, hnotX⟩ | ⟨CZ, hCZ, cZ, hcZ, hnotZ⟩)
  · have hcard0 : CX.pairs.card ≤ 0 := by
      have hmin := hCX.2 emptyCircuitEvent rfl
      simpa using hmin
    have hemp : CX = emptyCircuitEvent := by
      ext x; simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard0)]
    have hres : firstDRoundsDataX emptyCircuitEvent + firstDRoundsDataX CX = 0 := by
      rw [hemp, hfX, add_zero]
    rw [hres] at hcX hnotX
    exact not_causesLogicalFailure_of_weight_le_one hw0 hw0 (Or.inl ⟨cX, hcX, hnotX⟩)
  · have hcard0 : CZ.pairs.card ≤ 0 := by
      have hmin := hCZ.2 emptyCircuitEvent rfl
      simpa using hmin
    have hemp : CZ = emptyCircuitEvent := by
      ext x; simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard0)]
    have hres : firstDRoundsDataZ emptyCircuitEvent + firstDRoundsDataZ CZ = 0 := by
      rw [hemp, hfZ, add_zero]
    rw [hres] at hcZ hnotZ
    exact not_causesLogicalFailure_of_weight_le_one hw0 hw0 (Or.inr ⟨cZ, hcZ, hnotZ⟩)

/-- **Single-fault tolerance of the `2d = 6`-round (`240`-gate) rotated surface code
spacetime syndrome-extraction circuit (`simulation.tex:27-40`)**: every single-gate fault across
all `240` gates (`2448` fault instances) causes no logical failure under minimum-weight `2d`-round
spacetime decoding with first-`d`-rounds correction. -/
theorem rotatedSurfaceCode3_spacetime_single_fault_correctable
    (rg : RotatedSC3SpacetimeGate) (f : CircuitGateFault rg.kind) :
    let E : CircuitEvent RotatedSC3SpacetimeGate (fun x ↦ CircuitGateFault x.kind) :=
      ⟨{⟨rg, f⟩}, singleton_unique _⟩
    ¬ rotatedSC3SpacetimeCausesFailure E := by
  intro E
  have hw0 : hammingNorm (0 : Fin 9 → ZMod 2) ≤ 1 := by decide
  have hzero : ¬ CausesLogicalFailure rotatedSurfaceCode3 (0 : Fin 9 → ZMod 2) 0 :=
    not_causesLogicalFailure_of_weight_le_one hw0 hw0
  let r5 : Fin (syndromeExtractionRounds 3) := ⟨5, by rw [syndromeExtractionRounds_def]; decide⟩
  have hle_r5 : ∀ r : Fin (syndromeExtractionRounds 3), r ≤ r5 := fun _ ↦ Fin.is_le _
  have hne_r5 : ∀ r : Fin (syndromeExtractionRounds 3), r.1 < 3 → r ≠ r5 := fun r hr h ↦ by
    have := congrArg Fin.val h; simp only [r5] at this; omega
  have hE_card : E.pairs.card = 1 := Finset.card_singleton _
  rintro (⟨CX, ⟨hCXsyn, hCXmin⟩, cX, hcX, hnotX⟩ | ⟨CZ, ⟨hCZsyn, hCZmin⟩, cZ, hcZ, hnotZ⟩)
  · have hle : CX.pairs.card ≤ 1 := hE_card ▸ hCXmin E rfl
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · have hemp : CX = emptyCircuitEvent := by ext x; simp [Finset.card_eq_zero.mp h0]
      rw [hemp, spacetimeXSyndrome_empty] at hCXsyn
      have hfC : firstDRoundsDataX emptyCircuitEvent = 0 := by
        simp [firstDRoundsDataX, roundDataX_empty]
      dsimp only [E] at hcX hnotX
      rw [hemp, hfC, add_zero, singleton_firstDRoundsDataX] at hcX hnotX
      split_ifs at hcX hnotX with hr
      · have h5 := congrFun hCXsyn r5
        dsimp only [E] at h5
        simp only [Pi.zero_apply, spacetimeXSyndrome, singleton_cumDataX,
          singleton_roundMeasZ, hle_r5, hne_r5 _ hr, ↓reduceIte, add_zero] at h5
        have hs0 : rotatedSurfaceCode3.xSyndrome (propagateRotatedSC3Fault rg.2 f).1 =
            rotatedSurfaceCode3.xSyndrome
              (propagateRotatedSC3Fault (.xPlaqMeas 0) ⟨.X, by decide⟩).1 := by
          rw [← h5]; simp [propagateRotatedSC3Fault, CSSCode.xSyndrome, Matrix.mulVec_zero]
        have hmem := single_fault_x_syndrome_eq_implies_sub_mem hs0
        simp only [propagateRotatedSC3Fault, add_zero] at hmem
        have hz := hzero
        rw [← causesLogicalFailure_add_stabilizer rotatedSurfaceCode3_commutes hmem
          rotatedSurfaceCode3.zStabilizerCode.zero_mem, zero_add] at hz
        exact hz (Or.inl ⟨cX, hcX, hnotX⟩)
      · exact hzero (Or.inl ⟨cX, hcX, hnotX⟩)
    · obtain ⟨⟨rg₂, f₂⟩, hsing⟩ := Finset.card_eq_one.mp h1
      have hCXeq : CX = ⟨{⟨rg₂, f₂⟩}, singleton_unique _⟩ := by ext x; simp [hsing]
      dsimp only [E] at hcX hnotX
      rw [hCXeq, singleton_firstDRoundsDataX, singleton_firstDRoundsDataX] at hcX hnotX
      by_cases hr₁ : rg.1.1 < 3 <;> by_cases hr₂ : rg₂.1.1 < 3
      · simp only [hr₁, hr₂, ↓reduceIte] at hcX hnotX
        have h5 := congrFun hCXsyn r5
        rw [hCXeq] at h5; dsimp only [E] at h5
        simp only [spacetimeXSyndrome, singleton_cumDataX, singleton_roundMeasZ, hle_r5,
          hne_r5 _ hr₁, hne_r5 _ hr₂, ↓reduceIte, add_zero] at h5
        have hmem := single_fault_x_syndrome_eq_implies_sub_mem h5.symm
        have hz := hzero
        rw [← causesLogicalFailure_add_stabilizer rotatedSurfaceCode3_commutes hmem
          rotatedSurfaceCode3.zStabilizerCode.zero_mem, zero_add] at hz
        exact hz (Or.inl ⟨cX, hcX, hnotX⟩)
      · simp only [hr₁, hr₂, ↓reduceIte] at hcX hnotX
        exact not_causes_of_xSingleFault_sum f rotatedSurfaceCode3.xStabilizerCode.zero_mem
          ⟨cX, hcX, hnotX⟩
      · simp only [hr₁, hr₂, ↓reduceIte, zero_add] at hcX hnotX
        rw [← add_zero (propagateRotatedSC3Fault rg₂.2 f₂).1] at hcX hnotX
        exact not_causes_of_xSingleFault_sum f₂ rotatedSurfaceCode3.xStabilizerCode.zero_mem
          ⟨cX, hcX, hnotX⟩
      · simp only [hr₁, hr₂, ↓reduceIte, add_zero] at hcX hnotX
        exact hzero (Or.inl ⟨cX, hcX, hnotX⟩)
  · have hle : CZ.pairs.card ≤ 1 := hE_card ▸ hCZmin E rfl
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · have hemp : CZ = emptyCircuitEvent := by ext x; simp [Finset.card_eq_zero.mp h0]
      rw [hemp, spacetimeZSyndrome_empty] at hCZsyn
      have hfC : firstDRoundsDataZ emptyCircuitEvent = 0 := by
        simp [firstDRoundsDataZ, roundDataZ_empty]
      dsimp only [E] at hcZ hnotZ
      rw [hemp, hfC, add_zero, singleton_firstDRoundsDataZ] at hcZ hnotZ
      split_ifs at hcZ hnotZ with hr
      · have h5 := congrFun hCZsyn r5
        dsimp only [E] at h5
        simp only [Pi.zero_apply, spacetimeZSyndrome, singleton_cumDataZ,
          singleton_roundMeasX, hle_r5, hne_r5 _ hr, ↓reduceIte, add_zero] at h5
        have hs0 : rotatedSurfaceCode3.zSyndrome (propagateRotatedSC3Fault rg.2 f).2 =
            rotatedSurfaceCode3.zSyndrome
              (propagateRotatedSC3Fault (.xPlaqMeas 0) ⟨.X, by decide⟩).2 := by
          rw [← h5]; simp [propagateRotatedSC3Fault, CSSCode.zSyndrome, Matrix.mulVec_zero]
        have hmem := single_fault_z_syndrome_eq_implies_sub_mem hs0
        simp only [propagateRotatedSC3Fault, add_zero] at hmem
        have hz := hzero
        rw [← causesLogicalFailure_add_stabilizer rotatedSurfaceCode3_commutes
          rotatedSurfaceCode3.xStabilizerCode.zero_mem hmem] at hz
        simp only [zero_add] at hz
        exact hz (Or.inr ⟨cZ, hcZ, hnotZ⟩)
      · exact hzero (Or.inr ⟨cZ, hcZ, hnotZ⟩)
    · obtain ⟨⟨rg₂, f₂⟩, hsing⟩ := Finset.card_eq_one.mp h1
      have hCZeq : CZ = ⟨{⟨rg₂, f₂⟩}, singleton_unique _⟩ := by ext x; simp [hsing]
      dsimp only [E] at hcZ hnotZ
      rw [hCZeq, singleton_firstDRoundsDataZ, singleton_firstDRoundsDataZ] at hcZ hnotZ
      by_cases hr₁ : rg.1.1 < 3 <;> by_cases hr₂ : rg₂.1.1 < 3
      · simp only [hr₁, hr₂, ↓reduceIte] at hcZ hnotZ
        have h5 := congrFun hCZsyn r5
        rw [hCZeq] at h5; dsimp only [E] at h5
        simp only [spacetimeZSyndrome, singleton_cumDataZ, singleton_roundMeasX, hle_r5,
          hne_r5 _ hr₁, hne_r5 _ hr₂, ↓reduceIte, add_zero] at h5
        have hmem := single_fault_z_syndrome_eq_implies_sub_mem h5.symm
        have hz := hzero
        rw [← causesLogicalFailure_add_stabilizer rotatedSurfaceCode3_commutes
          rotatedSurfaceCode3.xStabilizerCode.zero_mem hmem] at hz
        simp only [zero_add] at hz
        exact hz (Or.inr ⟨cZ, hcZ, hnotZ⟩)
      · simp only [hr₁, hr₂, ↓reduceIte] at hcZ hnotZ
        exact not_causes_of_zSingleFault_sum f rotatedSurfaceCode3.zStabilizerCode.zero_mem
          ⟨cZ, hcZ, hnotZ⟩
      · simp only [hr₁, hr₂, ↓reduceIte, zero_add] at hcZ hnotZ
        rw [← add_zero (propagateRotatedSC3Fault rg₂.2 f₂).2] at hcZ hnotZ
        exact not_causes_of_zSingleFault_sum f₂ rotatedSurfaceCode3.zStabilizerCode.zero_mem
          ⟨cZ, hcZ, hnotZ⟩
      · simp only [hr₁, hr₂, ↓reduceIte, add_zero] at hcZ hnotZ
        exact hzero (Or.inr ⟨cZ, hcZ, hnotZ⟩)

/-- Every failing spacetime fault configuration on `RotatedSC3SpacetimeGate` has weight at least
`faultThreshold rotatedSurfaceCode3.dist = 2`. -/
theorem mem_thresholdEvents_of_rotatedSC3SpacetimeCausesFailure
    (E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind))
    (hfail : rotatedSC3SpacetimeCausesFailure E) :
    E ∈ thresholdEvents RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)
      (faultThreshold rotatedSurfaceCode3.dist) := by
  rw [mem_thresholdEvents_iff, rotatedSurfaceCode3_dist, faultThreshold_def]
  by_contra hlt
  have hle : E.pairs.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have hemp : E = emptyCircuitEvent := by
      ext x; simp [Finset.card_eq_zero.mp h0]
    exact not_rotatedSC3SpacetimeCausesFailure_empty (hemp ▸ hfail)
  · obtain ⟨⟨rg, f⟩, hsing⟩ := Finset.card_eq_one.mp h1
    have hEeq : E = ⟨{⟨rg, f⟩}, singleton_unique _⟩ := by ext x; simp [hsing]
    exact rotatedSurfaceCode3_spacetime_single_fault_correctable rg f (hEeq ▸ hfail)

/-- Concrete weight-2 spacetime logical failure witness on `RotatedSC3SpacetimeGate` (240 gates):
two single-qubit `X` data faults in round `0` on `.xBdyCnot 0 0` (qubit `0`) and `.zPlaqCnot 0 1`
(qubit `3`) produce `firstDRoundsDataX E = CSSCode.ofSupport {0, 3}`, whose minimum-weight
spacetime correction has weight `1` in round `0` (equivalent to `X_6`), leaving
`rotatedSurfaceCode3LogicalX`. -/
theorem exists_rotatedSC3SpacetimeCausesFailure_card_two :
    ∃ E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind),
      E.pairs.card = 2 ∧
        E ∈ thresholdEvents RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)
          (faultThreshold rotatedSurfaceCode3.dist) ∧
        rotatedSC3SpacetimeCausesFailure E := by
  let r₀ : Fin (syndromeExtractionRounds 3) := ⟨0, by rw [syndromeExtractionRounds_def]; decide⟩
  let g₁ : RotatedSC3SpacetimeGate := (r₀, .xBdyCnot 0 0)
  let f₁ : CircuitGateFault g₁.kind := ⟨(.I, .X), by decide⟩
  let g₂ : RotatedSC3SpacetimeGate := (r₀, .zPlaqCnot 0 1)
  let f₂ : CircuitGateFault g₂.kind := ⟨(.X, .I), by decide⟩
  let e₁ : Σ rg : RotatedSC3SpacetimeGate, CircuitGateFault rg.kind := ⟨g₁, f₁⟩
  let e₂ : Σ rg : RotatedSC3SpacetimeGate, CircuitGateFault rg.kind := ⟨g₂, f₂⟩
  have hgne : g₁ ≠ g₂ := fun h ↦ by
    have := congrArg Prod.snd h; dsimp [g₁, g₂] at this; cases this
  have hne : e₁ ≠ e₂ := fun h ↦ hgne (congrArg Sigma.fst h)
  let E : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind) :=
    ⟨{e₁, e₂}, pair_unique hgne⟩
  have hcard : E.pairs.card = 2 := Finset.card_pair hne
  have hmem : E ∈ thresholdEvents RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind)
      (faultThreshold rotatedSurfaceCode3.dist) := by
    rw [mem_thresholdEvents_iff, rotatedSurfaceCode3_dist, faultThreshold_def, hcard]
  have hround0 : ∀ x ∈ E.pairs, x.1.1 = r₀ := fun x hx ↦ by
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rfl
  have hfilt0 : E.pairs.filter (fun x ↦ x.1.1 = r₀) = E.pairs :=
    Finset.filter_true_of_mem hround0
  have hr0X : roundDataX E r₀ = CSSCode.ofSupport {0, 3} := by
    rw [roundDataX, hfilt0]
    change ∑ x ∈ ({e₁, e₂} : Finset _), (propagateRotatedSC3Fault x.1.2 x.2).1 =
      CSSCode.ofSupport {0, 3}
    rw [Finset.sum_pair hne]; ext q; fin_cases q <;> decide
  have hr0_other : ∀ r ≠ r₀, roundDataX E r = 0 := fun r hr ↦ by
    have : E.pairs.filter (fun x ↦ x.1.1 = r) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx hEq ↦ hr (hEq.symm.trans (hround0 x hx))
    simp [roundDataX, this]
  have hmZ : ∀ r, roundMeasZ E r = 0 := fun r ↦ by
    apply Finset.sum_eq_zero; intro x hx
    have hx' := (Finset.mem_filter.mp hx).1
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl <;>
      simp [e₁, e₂, g₁, g₂, f₁, f₂, propagateRotatedSC3MeasFault, SinglePauli.xBit,
        SinglePauli.zBit]
  have hfX : firstDRoundsDataX E = CSSCode.ofSupport {0, 3} := by
    rw [firstDRoundsDataX, Finset.sum_eq_single r₀]
    · exact hr0X
    · intro r _ hr; exact hr0_other r hr
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) h
  have hsynE : ∀ r, spacetimeXSyndrome E r =
      rotatedSurfaceCode3.xSyndrome (CSSCode.ofSupport {0, 3}) := fun r ↦ by
    rw [spacetimeXSyndrome, hmZ r, add_zero, cumDataX, Finset.sum_eq_single r₀]
    · rw [hr0X]
    · intro r' _ hr'; exact hr0_other r' hr'
    · intro h
      have hle : r₀ ≤ r := Nat.zero_le r.1
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hle⟩) h
  let gC : RotatedSC3SpacetimeGate := (r₀, .xPlaqCnot 1 2)
  let fC : CircuitGateFault gC.kind := ⟨(.I, .X), by decide⟩
  let CX : CircuitEvent RotatedSC3SpacetimeGate (fun rg ↦ CircuitGateFault rg.kind) :=
    ⟨{⟨gC, fC⟩}, singleton_unique _⟩
  have hCXsyn : spacetimeXSyndrome CX = spacetimeXSyndrome E := by
    funext r
    rw [hsynE r]
    dsimp only [CX]
    simp only [spacetimeXSyndrome, singleton_cumDataX, singleton_roundMeasZ]
    have hle : gC.1 ≤ r := Nat.zero_le r.1
    simp only [hle, ↓reduceIte]
    have hmZ_C : (propagateRotatedSC3MeasFault gC.2 fC).2 = 0 := by
      simp [gC, fC, propagateRotatedSC3MeasFault]
    have hdX_C : (propagateRotatedSC3Fault gC.2 fC).1 = CSSCode.ofSupport {6} := by
      ext q; fin_cases q <;> decide
    have hsyn6 : rotatedSurfaceCode3.xSyndrome (CSSCode.ofSupport ({6} : Finset (Fin 9))) =
        rotatedSurfaceCode3.xSyndrome (CSSCode.ofSupport {0, 3}) := by
      ext k; fin_cases k <;> decide
    split_ifs <;> simp [hmZ_C, hdX_C, hsyn6]
  have hCXmin : ∀ C', spacetimeXSyndrome C' = spacetimeXSyndrome E →
      CX.pairs.card ≤ C'.pairs.card := by
    intro C' hC'
    have hC'pos : 0 < C'.pairs.card := by
      by_contra h0
      have hemp : C' = emptyCircuitEvent := by
        ext x; simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)]
      have hz := congrFun hC' r₀
      rw [hemp, spacetimeXSyndrome_empty, Pi.zero_apply, hsynE r₀] at hz
      exact (by decide : (0 : Fin 4 → ZMod 2) ≠
        rotatedSurfaceCode3.xSyndrome (CSSCode.ofSupport {0, 3})) hz
    simpa [CX] using hC'pos
  have hfC : firstDRoundsDataX CX = CSSCode.ofSupport {6} := by
    dsimp only [CX]
    rw [singleton_firstDRoundsDataX]
    have hlt : gC.1.1 < 3 := by simp [gC, r₀]
    simp only [hlt, ↓reduceIte]
    ext q; fin_cases q <;> decide
  have hsum : firstDRoundsDataX E + firstDRoundsDataX CX = rotatedSurfaceCode3LogicalX := by
    rw [hfX, hfC]; ext q; fin_cases q <;> decide
  have hmin0 : IsMinWeightXCorrection rotatedSurfaceCode3 rotatedSurfaceCode3LogicalX 0 := by
    refine ⟨?_, fun c' _ ↦ ?_⟩
    · change rotatedSurfaceCode3.hZ *ᵥ 0 = rotatedSurfaceCode3.hZ *ᵥ rotatedSurfaceCode3LogicalX
      rw [Matrix.mulVec_zero, (CSSCode.mem_xNormalizerCode_iff _ _).mp
        rotatedSurfaceCode3LogicalX_mem_xNormalizerCode]
    · rw [show hammingNorm (0 : Fin 9 → ZMod 2) = 0 by decide]; exact Nat.zero_le _
  exact ⟨E, hcard, hmem, Or.inl ⟨CX, ⟨hCXsyn, hCXmin⟩, 0, hsum ▸ hmin0, by
    rw [hsum, add_zero]; exact rotatedSurfaceCode3LogicalX_notMem_xStabilizerCode⟩⟩

end SpacetimeSyndromeExtraction
attribute [nolint defsWithUnderscore] instReprCircuitGateKind instDecidableEqCircuitGateKind
  instReprCircuitGateKind.repr instFintypeCircuitGateKind CircuitGateFault
  instDecidableEqCircuitGateFault instFintypeCircuitGateFault instReprRotatedSC3Gate.repr
  instDecidableEqRotatedSC3Gate.decEq instReprRotatedSC3Gate instDecidableEqRotatedSC3Gate
  RotatedSC3Gate.kind instFintypeRotatedSC3Gate xPlaqSchedule xBdySchedule zPlaqSchedule
  zBdySchedule propagateXCheckPrep propagateXCheckCnot propagateZCheckPrep propagateZCheckCnot
  CausesLogicalFailure RotatedSC3SpacetimeGate RotatedSC3SpacetimeGate.kind
end Papers.arxiv_2509_13678
