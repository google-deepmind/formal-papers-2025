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

public import Papers.arxiv_2509_13678.SurfaceCodeCircuits

/-!
# General Odd-Distance Rotated Surface Code `2d`-Round Spacetime Circuits

Formalizes the `2d`-round noisy-measurement syndrome-extraction spacetime circuit for general
odd-distance `[[(2k+1)^2, 1, 2k+1]]` rotated surface codes (`simulation.tex:3, 15-40`,
`result.tex:66-67`) of Mayer et al., *Rare Event Simulation of Quantum Error-Correcting Circuits*
(`arXiv:2509.13678v4`), including:

- Round gates `RotatedSCRoundGate k` and `2d = 2(2k+1)`-round spacetime gates
  `RotatedSCSpacetimeGate k`.
- Exact data-qubit Pauli and ancilla measurement-flip propagation (`propagateRotatedSCFault`,
  `propagateRotatedSCMeasFault`), spacetime syndromes (`spacetimeXSyndromeK`,
  `spacetimeZSyndromeK`), and first-`d`-rounds correction decoding
  (`rotatedSCSpacetimeCausesFailure`).
- Empty-event soundness `not_rotatedSCSpacetimeCausesFailure_empty`, canonical joint `X/Z` failing
  witness `canonicalLogicalXZEvent_fails_both`, and non-monotonicity
  `not_activeMono_rotatedSCSpacetimeCausesFailure` for all `1 ≤ k` (`d = 2k + 1 ≥ 3`, including
  `k = 5`, `d = 11`).
-/

public section

open scoped BigOperators Matrix
open Finset QuantumCoding QuantumInformation PaperLib.QuantumInformation

namespace Papers.arxiv_2509_13678

section GeneralRotatedSCCircuit

/-- Check index type of `rotatedSurfaceCode k`
(`(Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ Fin k ⊕ Fin k`). -/
abbrev RotatedSCCheck (k : ℕ) : Type := (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ Fin k ⊕ Fin k

/-- Elementary gates in one round of syndrome extraction on `rotatedSurfaceCode k`. -/
inductive RotatedSCRoundGate (k : ℕ) : Type
  | xPlaqPrep (idx : (Fin k × Fin k) ⊕ (Fin k × Fin k))
  | xPlaqCnot (idx : (Fin k × Fin k) ⊕ (Fin k × Fin k)) (step : Fin 4)
  | xPlaqMeas (idx : (Fin k × Fin k) ⊕ (Fin k × Fin k))
  | xBdyPrep (idx : Fin k ⊕ Fin k)
  | xBdyCnot (idx : Fin k ⊕ Fin k) (step : Fin 2)
  | xBdyMeas (idx : Fin k ⊕ Fin k)
  | zPlaqPrep (idx : (Fin k × Fin k) ⊕ (Fin k × Fin k))
  | zPlaqCnot (idx : (Fin k × Fin k) ⊕ (Fin k × Fin k)) (step : Fin 4)
  | zPlaqMeas (idx : (Fin k × Fin k) ⊕ (Fin k × Fin k))
  | zBdyPrep (idx : Fin k ⊕ Fin k)
  | zBdyCnot (idx : Fin k ⊕ Fin k) (step : Fin 2)
  | zBdyMeas (idx : Fin k ⊕ Fin k)
  deriving DecidableEq

/-- Sum-of-products equivalence used to synthesize `Fintype (RotatedSCRoundGate k)`. -/
@[expose, nolint defsWithUnderscore] def rotatedSCRoundGateEquiv (k : ℕ) :
    RotatedSCRoundGate k ≃
      ((((Fin k × Fin k) ⊕ (Fin k × Fin k)) ⊕
        (((Fin k × Fin k) ⊕ (Fin k × Fin k)) × Fin 4) ⊕
        ((Fin k × Fin k) ⊕ (Fin k × Fin k))) ⊕
       ((Fin k ⊕ Fin k) ⊕ ((Fin k ⊕ Fin k) × Fin 2) ⊕ (Fin k ⊕ Fin k))) ⊕
      ((((Fin k × Fin k) ⊕ (Fin k × Fin k)) ⊕
        (((Fin k × Fin k) ⊕ (Fin k × Fin k)) × Fin 4) ⊕
        ((Fin k × Fin k) ⊕ (Fin k × Fin k))) ⊕
       ((Fin k ⊕ Fin k) ⊕ ((Fin k ⊕ Fin k) × Fin 2) ⊕ (Fin k ⊕ Fin k))) where
  toFun
    | .xPlaqPrep idx => .inl (.inl (.inl idx))
    | .xPlaqCnot idx s => .inl (.inl (.inr (.inl (idx, s))))
    | .xPlaqMeas idx => .inl (.inl (.inr (.inr idx)))
    | .xBdyPrep idx => .inl (.inr (.inl idx))
    | .xBdyCnot idx s => .inl (.inr (.inr (.inl (idx, s))))
    | .xBdyMeas idx => .inl (.inr (.inr (.inr idx)))
    | .zPlaqPrep idx => .inr (.inl (.inl idx))
    | .zPlaqCnot idx s => .inr (.inl (.inr (.inl (idx, s))))
    | .zPlaqMeas idx => .inr (.inl (.inr (.inr idx)))
    | .zBdyPrep idx => .inr (.inr (.inl idx))
    | .zBdyCnot idx s => .inr (.inr (.inr (.inl (idx, s))))
    | .zBdyMeas idx => .inr (.inr (.inr (.inr idx)))
  invFun
    | .inl (.inl (.inl idx)) => .xPlaqPrep idx
    | .inl (.inl (.inr (.inl (idx, s)))) => .xPlaqCnot idx s
    | .inl (.inl (.inr (.inr idx))) => .xPlaqMeas idx
    | .inl (.inr (.inl idx)) => .xBdyPrep idx
    | .inl (.inr (.inr (.inl (idx, s)))) => .xBdyCnot idx s
    | .inl (.inr (.inr (.inr idx))) => .xBdyMeas idx
    | .inr (.inl (.inl idx)) => .zPlaqPrep idx
    | .inr (.inl (.inr (.inl (idx, s)))) => .zPlaqCnot idx s
    | .inr (.inl (.inr (.inr idx))) => .zPlaqMeas idx
    | .inr (.inr (.inl idx)) => .zBdyPrep idx
    | .inr (.inr (.inr (.inl (idx, s)))) => .zBdyCnot idx s
    | .inr (.inr (.inr (.inr idx))) => .zBdyMeas idx
  left_inv g := by cases g <;> rfl
  right_inv x := by
    rcases x with (x | x) | (x | x) <;> rcases x with _ | (⟨_, _⟩ | _) <;> rfl

instance (k : ℕ) : Fintype (RotatedSCRoundGate k) :=
  Fintype.ofEquiv _ (rotatedSCRoundGateEquiv k).symm

/-- Elementary gate kind of `g : RotatedSCRoundGate k`. -/
@[expose] def RotatedSCRoundGate.kind {k : ℕ} : RotatedSCRoundGate k → CircuitGateKind
  | .xPlaqPrep _ | .xBdyPrep _ => .prepPlus
  | .zPlaqPrep _ | .zBdyPrep _ => .prepZero
  | .xPlaqMeas _ | .xBdyMeas _ => .measX
  | .zPlaqMeas _ | .zBdyMeas _ => .measZ
  | .xPlaqCnot _ _ | .xBdyCnot _ _ | .zPlaqCnot _ _ | .zBdyCnot _ _ => .cnot

namespace RotatedSCRoundGate
theorem kind_xPlaqPrep {k : ℕ} (idx) : (xPlaqPrep (k := k) idx).kind = .prepPlus := rfl
theorem kind_xPlaqCnot {k : ℕ} (idx s) : (xPlaqCnot (k := k) idx s).kind = .cnot := rfl
theorem kind_xPlaqMeas {k : ℕ} (idx) : (xPlaqMeas (k := k) idx).kind = .measX := rfl
theorem kind_xBdyPrep {k : ℕ} (idx) : (xBdyPrep (k := k) idx).kind = .prepPlus := rfl
theorem kind_xBdyCnot {k : ℕ} (idx s) : (xBdyCnot (k := k) idx s).kind = .cnot := rfl
theorem kind_xBdyMeas {k : ℕ} (idx) : (xBdyMeas (k := k) idx).kind = .measX := rfl
theorem kind_zPlaqPrep {k : ℕ} (idx) : (zPlaqPrep (k := k) idx).kind = .prepZero := rfl
theorem kind_zPlaqCnot {k : ℕ} (idx s) : (zPlaqCnot (k := k) idx s).kind = .cnot := rfl
theorem kind_zPlaqMeas {k : ℕ} (idx) : (zPlaqMeas (k := k) idx).kind = .measZ := rfl
theorem kind_zBdyPrep {k : ℕ} (idx) : (zBdyPrep (k := k) idx).kind = .prepZero := rfl
theorem kind_zBdyCnot {k : ℕ} (idx s) : (zBdyCnot (k := k) idx s).kind = .cnot := rfl
theorem kind_zBdyMeas {k : ℕ} (idx) : (zBdyMeas (k := k) idx).kind = .measZ := rfl
end RotatedSCRoundGate

/-- Gates of the `2d = 2(2k+1)`-round syndrome-extraction spacetime circuit on
`rotatedSurfaceCode k` (`simulation.tex:27-34`). -/
abbrev RotatedSCSpacetimeGate (k : ℕ) : Type :=
  Fin (syndromeExtractionRounds (2 * k + 1)) × RotatedSCRoundGate k

/-- Gate kind of `(r, g) : RotatedSCSpacetimeGate k`. -/
abbrev RotatedSCSpacetimeGate.kind {k : ℕ} (rg : RotatedSCSpacetimeGate k) : CircuitGateKind :=
  rg.2.kind

/-- Bounded coordinate pair on the `(2k + 1) × (2k + 1)` data-qubit grid. -/
@[expose, nolint defsWithUnderscore] def mkGrid (k r c : ℕ) (hr : r < 2 * k + 1)
    (hc : c < 2 * k + 1) :
    Fin (2 * k + 1) × Fin (2 * k + 1) :=
  (⟨r, hr⟩, ⟨c, hc⟩)

/-- Data-qubit CNOT schedule `NW → NE → SW → SE` for weight-4 `X`-plaquettes on
`rotatedSurfaceCode k`. -/
@[expose, nolint defsWithUnderscore] def xPlaqScheduleK (k : ℕ) :
    (Fin k × Fin k) ⊕ (Fin k × Fin k) → List (Fin (2 * k + 1) × Fin (2 * k + 1))
  | .inl (i, j) =>
    [mkGrid k (2 * i.1) (2 * j.1 + 1) (by omega) (by omega),
     mkGrid k (2 * i.1) (2 * j.1 + 2) (by omega) (by omega),
     mkGrid k (2 * i.1 + 1) (2 * j.1 + 1) (by omega) (by omega),
     mkGrid k (2 * i.1 + 1) (2 * j.1 + 2) (by omega) (by omega)]
  | .inr (i, j) =>
    [mkGrid k (2 * i.1 + 1) (2 * j.1) (by omega) (by omega),
     mkGrid k (2 * i.1 + 1) (2 * j.1 + 1) (by omega) (by omega),
     mkGrid k (2 * i.1 + 2) (2 * j.1) (by omega) (by omega),
     mkGrid k (2 * i.1 + 2) (2 * j.1 + 1) (by omega) (by omega)]

/-- Data-qubit CNOT schedule for weight-2 boundary `X`-checks on `rotatedSurfaceCode k`. -/
@[expose, nolint defsWithUnderscore] def xBdyScheduleK (k : ℕ) :
    Fin k ⊕ Fin k → List (Fin (2 * k + 1) × Fin (2 * k + 1))
  | .inl j =>
    [mkGrid k 0 (2 * j.1) (by omega) (by omega),
     mkGrid k 0 (2 * j.1 + 1) (by omega) (by omega)]
  | .inr j =>
    [mkGrid k (2 * k) (2 * j.1 + 1) (by omega) (by omega),
     mkGrid k (2 * k) (2 * j.1 + 2) (by omega) (by omega)]

/-- Data-qubit CNOT schedule `NW → SW → NE → SE` for weight-4 `Z`-plaquettes on
`rotatedSurfaceCode k`. -/
@[expose, nolint defsWithUnderscore] def zPlaqScheduleK (k : ℕ) :
    (Fin k × Fin k) ⊕ (Fin k × Fin k) → List (Fin (2 * k + 1) × Fin (2 * k + 1))
  | .inl (i, j) =>
    [mkGrid k (2 * i.1) (2 * j.1) (by omega) (by omega),
     mkGrid k (2 * i.1 + 1) (2 * j.1) (by omega) (by omega),
     mkGrid k (2 * i.1) (2 * j.1 + 1) (by omega) (by omega),
     mkGrid k (2 * i.1 + 1) (2 * j.1 + 1) (by omega) (by omega)]
  | .inr (i, j) =>
    [mkGrid k (2 * i.1 + 1) (2 * j.1 + 1) (by omega) (by omega),
     mkGrid k (2 * i.1 + 2) (2 * j.1 + 1) (by omega) (by omega),
     mkGrid k (2 * i.1 + 1) (2 * j.1 + 2) (by omega) (by omega),
     mkGrid k (2 * i.1 + 2) (2 * j.1 + 2) (by omega) (by omega)]

/-- Data-qubit CNOT schedule for weight-2 boundary `Z`-checks on `rotatedSurfaceCode k`. -/
@[expose, nolint defsWithUnderscore] def zBdyScheduleK (k : ℕ) :
    Fin k ⊕ Fin k → List (Fin (2 * k + 1) × Fin (2 * k + 1))
  | .inl i =>
    [mkGrid k (2 * i.1) (2 * k) (by omega) (by omega),
     mkGrid k (2 * i.1 + 1) (2 * k) (by omega) (by omega)]
  | .inr i =>
    [mkGrid k (2 * i.1 + 1) 0 (by omega) (by omega),
     mkGrid k (2 * i.1 + 2) 0 (by omega) (by omega)]

/-- Generic `prepPlus` propagation along CNOT schedule `qs`. -/
@[expose] def propagateXCheckPrepGen {Q : Type*} [DecidableEq Q] (qs : List Q)
    (p : SinglePauli) : (Q → ZMod 2) × (Q → ZMod 2) :=
  (fun q ↦ if q ∈ qs then p.xBit else 0, 0)

/-- Generic `X`-check CNOT propagation along schedule `qs` at step `s`. -/
@[expose] def propagateXCheckCnotGen {Q : Type*} [DecidableEq Q] (qs : List Q) (s : ℕ)
    (pq : SinglePauli × SinglePauli) : (Q → ZMod 2) × (Q → ZMod 2) :=
  match qs[s]? with
  | none => (0, 0)
  | some q₀ =>
    (fun q ↦ (if q = q₀ then pq.2.xBit else 0) +
        (if q ∈ qs.drop (s + 1) then pq.1.xBit else 0),
     fun q ↦ if q = q₀ then pq.2.zBit else 0)

/-- Generic `prepZero` propagation along CNOT schedule `qs`. -/
@[expose] def propagateZCheckPrepGen {Q : Type*} [DecidableEq Q] (qs : List Q)
    (p : SinglePauli) : (Q → ZMod 2) × (Q → ZMod 2) :=
  (0, fun q ↦ if q ∈ qs then p.zBit else 0)

/-- Generic `Z`-check CNOT propagation along schedule `qs` at step `s`. -/
@[expose] def propagateZCheckCnotGen {Q : Type*} [DecidableEq Q] (qs : List Q) (s : ℕ)
    (pq : SinglePauli × SinglePauli) : (Q → ZMod 2) × (Q → ZMod 2) :=
  match qs[s]? with
  | none => (0, 0)
  | some q₀ =>
    (fun q ↦ if q = q₀ then pq.1.xBit else 0,
     fun q ↦ (if q = q₀ then pq.1.zBit else 0) +
        (if q ∈ qs.drop (s + 1) then pq.2.zBit else 0))

theorem propagateXCheckPrepGen_fst_eq {Q : Type*} [DecidableEq Q] {qs : List Q}
    {p₁ p₂ : SinglePauli} (hp : p₁.xBit = p₂.xBit) :
    (propagateXCheckPrepGen qs p₁).1 = (propagateXCheckPrepGen qs p₂).1 := by
  ext q; simp [propagateXCheckPrepGen, hp]

theorem propagateZCheckPrepGen_snd_eq {Q : Type*} [DecidableEq Q] {qs : List Q}
    {p₁ p₂ : SinglePauli} (hp : p₁.zBit = p₂.zBit) :
    (propagateZCheckPrepGen qs p₁).2 = (propagateZCheckPrepGen qs p₂).2 := by
  ext q; simp [propagateZCheckPrepGen, hp]

theorem propagateXCheckCnotGen_fst_eq {Q : Type*} [DecidableEq Q] {qs : List Q} {s : ℕ}
    {pq₁ pq₂ : SinglePauli × SinglePauli}
    (h1 : pq₁.1.xBit = pq₂.1.xBit) (h2 : pq₁.2.xBit = pq₂.2.xBit) :
    (propagateXCheckCnotGen qs s pq₁).1 = (propagateXCheckCnotGen qs s pq₂).1 := by
  simp only [propagateXCheckCnotGen]; cases qs[s]? <;> simp [h1, h2]

theorem propagateXCheckCnotGen_snd_eq {Q : Type*} [DecidableEq Q] {qs : List Q} {s : ℕ}
    {pq₁ pq₂ : SinglePauli × SinglePauli} (h2 : pq₁.2.zBit = pq₂.2.zBit) :
    (propagateXCheckCnotGen qs s pq₁).2 = (propagateXCheckCnotGen qs s pq₂).2 := by
  simp only [propagateXCheckCnotGen]; cases qs[s]? <;> simp [h2]

theorem propagateZCheckCnotGen_fst_eq {Q : Type*} [DecidableEq Q] {qs : List Q} {s : ℕ}
    {pq₁ pq₂ : SinglePauli × SinglePauli} (h1 : pq₁.1.xBit = pq₂.1.xBit) :
    (propagateZCheckCnotGen qs s pq₁).1 = (propagateZCheckCnotGen qs s pq₂).1 := by
  simp only [propagateZCheckCnotGen]; cases qs[s]? <;> simp [h1]

theorem propagateZCheckCnotGen_snd_eq {Q : Type*} [DecidableEq Q] {qs : List Q} {s : ℕ}
    {pq₁ pq₂ : SinglePauli × SinglePauli}
    (h1 : pq₁.1.zBit = pq₂.1.zBit) (h2 : pq₁.2.zBit = pq₂.2.zBit) :
    (propagateZCheckCnotGen qs s pq₁).2 = (propagateZCheckCnotGen qs s pq₂).2 := by
  simp only [propagateZCheckCnotGen]; cases qs[s]? <;> simp [h1, h2]

theorem propagateXCheckPrepGen_fst_I {Q : Type*} [DecidableEq Q] (qs : List Q) :
    (propagateXCheckPrepGen qs .I).1 = 0 := by
  ext q; simp [propagateXCheckPrepGen, SinglePauli.xBit]

theorem propagateZCheckPrepGen_snd_I {Q : Type*} [DecidableEq Q] (qs : List Q) :
    (propagateZCheckPrepGen qs .I).2 = 0 := by
  ext q; simp [propagateZCheckPrepGen, SinglePauli.zBit]

theorem propagateXCheckCnotGen_fst_I {Q : Type*} [DecidableEq Q] (qs : List Q) (s : ℕ) :
    (propagateXCheckCnotGen qs s (.I, .I)).1 = 0 := by
  simp only [propagateXCheckCnotGen]; cases qs[s]? <;> ext q <;> simp [SinglePauli.xBit]

theorem propagateXCheckCnotGen_snd_I {Q : Type*} [DecidableEq Q] (qs : List Q) (s : ℕ) :
    (propagateXCheckCnotGen qs s (.I, .I)).2 = 0 := by
  simp only [propagateXCheckCnotGen]; cases qs[s]? <;> ext q <;> simp [SinglePauli.zBit]

theorem propagateZCheckCnotGen_fst_I {Q : Type*} [DecidableEq Q] (qs : List Q) (s : ℕ) :
    (propagateZCheckCnotGen qs s (.I, .I)).1 = 0 := by
  simp only [propagateZCheckCnotGen]; cases qs[s]? <;> ext q <;> simp [SinglePauli.xBit]

theorem propagateZCheckCnotGen_snd_I {Q : Type*} [DecidableEq Q] (qs : List Q) (s : ℕ) :
    (propagateZCheckCnotGen qs s (.I, .I)).2 = 0 := by
  simp only [propagateZCheckCnotGen]; cases qs[s]? <;> ext q <;> simp [SinglePauli.zBit]

private lemma propagateZCheckCnotGen_fst_ZI {Q : Type*} [DecidableEq Q] (qs : List Q) (s : ℕ) :
    (propagateZCheckCnotGen qs s (.Z, .I)).1 = 0 :=
  (propagateZCheckCnotGen_fst_eq (pq₁ := (.Z, .I)) (pq₂ := (.I, .I)) rfl).trans
    (propagateZCheckCnotGen_fst_I qs s)

private lemma propagateXCheckCnotGen_snd_IX {Q : Type*} [DecidableEq Q] (qs : List Q) (s : ℕ) :
    (propagateXCheckCnotGen qs s (.I, .X)).2 = 0 :=
  (propagateXCheckCnotGen_snd_eq (pq₁ := (.I, .X)) (pq₂ := (.I, .I)) rfl).trans
    (propagateXCheckCnotGen_snd_I qs s)

private lemma propagateXCheckCnotGen_fst_IX {Q : Type*} [DecidableEq Q] (qs : List Q) (s : ℕ)
    (q : Q) : (propagateXCheckCnotGen qs s (.I, .X)).1 q =
      match qs[s]? with | none => 0 | some q₀ => if q = q₀ then 1 else 0 := by
  simp only [propagateXCheckCnotGen, SinglePauli.xBit]; cases qs[s]? <;> simp

@[simp]
theorem propagateXCheckPrepGen_snd {Q : Type*} [DecidableEq Q] (qs : List Q) (p : SinglePauli) :
    (propagateXCheckPrepGen qs p).2 = 0 := rfl

@[simp]
theorem propagateZCheckPrepGen_fst {Q : Type*} [DecidableEq Q] (qs : List Q) (p : SinglePauli) :
    (propagateZCheckPrepGen qs p).1 = 0 := rfl

/-- Data-qubit `(eX, eZ)` error produced in one round by fault `f` on `g : RotatedSCRoundGate k`. -/
@[expose, nolint defsWithUnderscore] def propagateRotatedSCFault {k : ℕ} (g : RotatedSCRoundGate k)
    (f : CircuitGateFault g.kind) :
    (Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2) ×
      (Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2) :=
  match g, f with
  | .xPlaqPrep idx, ⟨p, _⟩ => propagateXCheckPrepGen (xPlaqScheduleK k idx) p
  | .xPlaqCnot idx s, ⟨pq, _⟩ => propagateXCheckCnotGen (xPlaqScheduleK k idx) s.1 pq
  | .xPlaqMeas _, _ => (0, 0)
  | .xBdyPrep idx, ⟨p, _⟩ => propagateXCheckPrepGen (xBdyScheduleK k idx) p
  | .xBdyCnot idx s, ⟨pq, _⟩ => propagateXCheckCnotGen (xBdyScheduleK k idx) s.1 pq
  | .xBdyMeas _, _ => (0, 0)
  | .zPlaqPrep idx, ⟨p, _⟩ => propagateZCheckPrepGen (zPlaqScheduleK k idx) p
  | .zPlaqCnot idx s, ⟨pq, _⟩ => propagateZCheckCnotGen (zPlaqScheduleK k idx) s.1 pq
  | .zPlaqMeas _, _ => (0, 0)
  | .zBdyPrep idx, ⟨p, _⟩ => propagateZCheckPrepGen (zBdyScheduleK k idx) p
  | .zBdyCnot idx s, ⟨pq, _⟩ => propagateZCheckCnotGen (zBdyScheduleK k idx) s.1 pq
  | .zBdyMeas _, _ => (0, 0)

/-- Embed a plaquette check index into `RotatedSCCheck k`. -/
@[expose] def plaqCheckIdx {k : ℕ} : (Fin k × Fin k) ⊕ (Fin k × Fin k) → RotatedSCCheck k
  | .inl ij => .inl ij
  | .inr ij => .inr (.inl ij)

/-- Embed a boundary check index into `RotatedSCCheck k`. -/
@[expose, nolint defsWithUnderscore] def bdyCheckIdx {k : ℕ} : Fin k ⊕ Fin k → RotatedSCCheck k
  | .inl i => .inr (.inr (.inl i))
  | .inr i => .inr (.inr (.inr i))

/-- Ancilla measurement-flip `(mX, mZ)` in the current round for `g : RotatedSCRoundGate k`. -/
@[expose] def propagateRotatedSCMeasFault {k : ℕ} (g : RotatedSCRoundGate k)
    (f : CircuitGateFault g.kind) :
    (RotatedSCCheck k → ZMod 2) × (RotatedSCCheck k → ZMod 2) :=
  match g, f with
  | .xPlaqPrep idx, ⟨p, _⟩ => (Pi.single (plaqCheckIdx idx) p.zBit, 0)
  | .xPlaqCnot idx _, ⟨pq, _⟩ => (Pi.single (plaqCheckIdx idx) pq.1.zBit, 0)
  | .xPlaqMeas idx, ⟨p, _⟩ => (Pi.single (plaqCheckIdx idx) p.zBit, 0)
  | .xBdyPrep idx, ⟨p, _⟩ => (Pi.single (bdyCheckIdx idx) p.zBit, 0)
  | .xBdyCnot idx _, ⟨pq, _⟩ => (Pi.single (bdyCheckIdx idx) pq.1.zBit, 0)
  | .xBdyMeas idx, ⟨p, _⟩ => (Pi.single (bdyCheckIdx idx) p.zBit, 0)
  | .zPlaqPrep idx, ⟨p, _⟩ => (0, Pi.single (plaqCheckIdx idx) p.xBit)
  | .zPlaqCnot idx _, ⟨pq, _⟩ => (0, Pi.single (plaqCheckIdx idx) pq.2.xBit)
  | .zPlaqMeas idx, ⟨p, _⟩ => (0, Pi.single (plaqCheckIdx idx) p.xBit)
  | .zBdyPrep idx, ⟨p, _⟩ => (0, Pi.single (bdyCheckIdx idx) p.xBit)
  | .zBdyCnot idx _, ⟨pq, _⟩ => (0, Pi.single (bdyCheckIdx idx) pq.2.xBit)
  | .zBdyMeas idx, ⟨p, _⟩ => (0, Pi.single (bdyCheckIdx idx) p.xBit)

/-- Data-qubit `X`-error injected in round `r` on `RotatedSCSpacetimeGate k`. -/
@[expose, nolint defsWithUnderscore] def roundDataXK {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) :
    Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2 :=
  ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), (propagateRotatedSCFault x.1.2 x.2).1

/-- Data-qubit `Z`-error injected in round `r` on `RotatedSCSpacetimeGate k`. -/
@[expose, nolint defsWithUnderscore] def roundDataZK {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) :
    Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2 :=
  ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), (propagateRotatedSCFault x.1.2 x.2).2

/-- `X`-check measurement flips in round `r` on `RotatedSCSpacetimeGate k`. -/
@[expose, nolint defsWithUnderscore] def roundMeasXK {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) : RotatedSCCheck k → ZMod 2 :=
  ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), (propagateRotatedSCMeasFault x.1.2 x.2).1

/-- `Z`-check measurement flips in round `r` on `RotatedSCSpacetimeGate k`. -/
@[expose, nolint defsWithUnderscore] def roundMeasZK {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) : RotatedSCCheck k → ZMod 2 :=
  ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), (propagateRotatedSCMeasFault x.1.2 x.2).2

/-- Cumulative `X` data-qubit error up to round `r` on `RotatedSCSpacetimeGate k`. -/
@[expose, nolint defsWithUnderscore] def cumDataXK {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) :
    Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2 :=
  ∑ r' ∈ Finset.univ.filter (fun r' ↦ r' ≤ r), roundDataXK E r'

/-- Cumulative `Z` data-qubit error up to round `r` on `RotatedSCSpacetimeGate k`. -/
@[expose, nolint defsWithUnderscore] def cumDataZK {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) :
    Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2 :=
  ∑ r' ∈ Finset.univ.filter (fun r' ↦ r' ≤ r), roundDataZK E r'

/-- Noisy `Z`-check spacetime syndrome (detecting `X`-errors) at round `r`. -/
@[expose, nolint defsWithUnderscore] def spacetimeXSyndromeK {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) : RotatedSCCheck k → ZMod 2 :=
  (rotatedSurfaceCode k).xSyndrome (cumDataXK E r) + roundMeasZK E r

/-- Noisy `X`-check spacetime syndrome (detecting `Z`-errors) at round `r`. -/
@[expose, nolint defsWithUnderscore] def spacetimeZSyndromeK {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) : RotatedSCCheck k → ZMod 2 :=
  (rotatedSurfaceCode k).zSyndrome (cumDataZK E r) + roundMeasXK E r

/-- Cumulative `X`-data error from the first `d = 2k + 1` rounds (`simulation.tex:33`). -/
@[expose, nolint defsWithUnderscore] def firstDRoundsDataXK {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind)) :
    Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2 :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin (syndromeExtractionRounds (2 * k + 1)) ↦
    r.1 < 2 * k + 1), roundDataXK E r

/-- Cumulative `Z`-data error from the first `d = 2k + 1` rounds (`simulation.tex:33`). -/
@[expose, nolint defsWithUnderscore] def firstDRoundsDataZK {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind)) :
    Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2 :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin (syndromeExtractionRounds (2 * k + 1)) ↦
    r.1 < 2 * k + 1), roundDataZK E r

/-- Minimum-weight spacetime `X`-syndrome explanation on `RotatedSCSpacetimeGate k`. -/
@[expose, nolint defsWithUnderscore] def IsMinWeightSpacetimeXCorrectionK {k : ℕ}
    (E CX : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind)) : Prop :=
  spacetimeXSyndromeK CX = spacetimeXSyndromeK E ∧
    ∀ C', spacetimeXSyndromeK C' = spacetimeXSyndromeK E → CX.pairs.card ≤ C'.pairs.card

/-- Minimum-weight spacetime `Z`-syndrome explanation on `RotatedSCSpacetimeGate k`. -/
@[expose, nolint defsWithUnderscore] def IsMinWeightSpacetimeZCorrectionK {k : ℕ}
    (E CZ : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind)) : Prop :=
  spacetimeZSyndromeK CZ = spacetimeZSyndromeK E ∧
    ∀ C', spacetimeZSyndromeK C' = spacetimeZSyndromeK E → CZ.pairs.card ≤ C'.pairs.card

/-- Residual `X` logical failure on the `2d`-round spacetime circuit for `rotatedSurfaceCode k`. -/
@[expose, nolint defsWithUnderscore] def rotatedSCSpacetimeCausesXFailure (k : ℕ)
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind)) : Prop :=
  ∃ CX, IsMinWeightSpacetimeXCorrectionK E CX ∧
    ∃ cX, IsMinWeightXCorrection (rotatedSurfaceCode k)
        (firstDRoundsDataXK E + firstDRoundsDataXK CX) cX ∧
      (firstDRoundsDataXK E + firstDRoundsDataXK CX) + cX ∉
        (rotatedSurfaceCode k).xStabilizerCode

/-- Residual `Z` logical failure on the `2d`-round spacetime circuit for `rotatedSurfaceCode k`. -/
@[expose, nolint defsWithUnderscore] def rotatedSCSpacetimeCausesZFailure (k : ℕ)
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind)) : Prop :=
  ∃ CZ, IsMinWeightSpacetimeZCorrectionK E CZ ∧
    ∃ cZ, IsMinWeightZCorrection (rotatedSurfaceCode k)
        (firstDRoundsDataZK E + firstDRoundsDataZK CZ) cZ ∧
      (firstDRoundsDataZK E + firstDRoundsDataZK CZ) + cZ ∉
        (rotatedSurfaceCode k).zStabilizerCode

/-- Spacetime logical failure predicate on `RotatedSCSpacetimeGate k` (`simulation.tex:27-40`). -/
@[expose, nolint defsWithUnderscore] def rotatedSCSpacetimeCausesFailure (k : ℕ)
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind)) : Prop :=
  rotatedSCSpacetimeCausesXFailure k E ∨ rotatedSCSpacetimeCausesZFailure k E

theorem propagateRotatedSCFault_xPlaqPrep {k : ℕ} (idx) (p : SinglePauli) (hp) :
    propagateRotatedSCFault (.xPlaqPrep (k := k) idx) ⟨p, hp⟩ =
      propagateXCheckPrepGen (xPlaqScheduleK k idx) p := rfl
theorem propagateRotatedSCFault_xPlaqCnot {k : ℕ} (idx s) (pq : SinglePauli × SinglePauli) (hpq) :
    propagateRotatedSCFault (.xPlaqCnot (k := k) idx s) ⟨pq, hpq⟩ =
      propagateXCheckCnotGen (xPlaqScheduleK k idx) s.1 pq := rfl
theorem propagateRotatedSCFault_xPlaqMeas {k : ℕ} (idx) (f) :
    propagateRotatedSCFault (.xPlaqMeas (k := k) idx) f = (0, 0) := rfl
theorem propagateRotatedSCFault_xBdyPrep {k : ℕ} (idx) (p : SinglePauli) (hp) :
    propagateRotatedSCFault (.xBdyPrep (k := k) idx) ⟨p, hp⟩ =
      propagateXCheckPrepGen (xBdyScheduleK k idx) p := rfl
theorem propagateRotatedSCFault_xBdyCnot {k : ℕ} (idx s) (pq : SinglePauli × SinglePauli) (hpq) :
    propagateRotatedSCFault (.xBdyCnot (k := k) idx s) ⟨pq, hpq⟩ =
      propagateXCheckCnotGen (xBdyScheduleK k idx) s.1 pq := rfl
theorem propagateRotatedSCFault_xBdyMeas {k : ℕ} (idx) (f) :
    propagateRotatedSCFault (.xBdyMeas (k := k) idx) f = (0, 0) := rfl
theorem propagateRotatedSCFault_zPlaqPrep {k : ℕ} (idx) (p : SinglePauli) (hp) :
    propagateRotatedSCFault (.zPlaqPrep (k := k) idx) ⟨p, hp⟩ =
      propagateZCheckPrepGen (zPlaqScheduleK k idx) p := rfl
theorem propagateRotatedSCFault_zPlaqCnot {k : ℕ} (idx s) (pq : SinglePauli × SinglePauli) (hpq) :
    propagateRotatedSCFault (.zPlaqCnot (k := k) idx s) ⟨pq, hpq⟩ =
      propagateZCheckCnotGen (zPlaqScheduleK k idx) s.1 pq := rfl
theorem propagateRotatedSCFault_zPlaqMeas {k : ℕ} (idx) (f) :
    propagateRotatedSCFault (.zPlaqMeas (k := k) idx) f = (0, 0) := rfl
theorem propagateRotatedSCFault_zBdyPrep {k : ℕ} (idx) (p : SinglePauli) (hp) :
    propagateRotatedSCFault (.zBdyPrep (k := k) idx) ⟨p, hp⟩ =
      propagateZCheckPrepGen (zBdyScheduleK k idx) p := rfl
theorem propagateRotatedSCFault_zBdyCnot {k : ℕ} (idx s) (pq : SinglePauli × SinglePauli) (hpq) :
    propagateRotatedSCFault (.zBdyCnot (k := k) idx s) ⟨pq, hpq⟩ =
      propagateZCheckCnotGen (zBdyScheduleK k idx) s.1 pq := rfl
theorem propagateRotatedSCFault_zBdyMeas {k : ℕ} (idx) (f) :
    propagateRotatedSCFault (.zBdyMeas (k := k) idx) f = (0, 0) := rfl

theorem propagateRotatedSCMeasFault_xPlaqPrep {k : ℕ} (idx) (p : SinglePauli) (hp) :
    propagateRotatedSCMeasFault (.xPlaqPrep (k := k) idx) ⟨p, hp⟩ =
      (Pi.single (plaqCheckIdx idx) p.zBit, 0) := rfl
theorem propagateRotatedSCMeasFault_xPlaqCnot {k : ℕ} (idx s)
    (pq : SinglePauli × SinglePauli) (hpq) :
    propagateRotatedSCMeasFault (.xPlaqCnot (k := k) idx s) ⟨pq, hpq⟩ =
      (Pi.single (plaqCheckIdx idx) pq.1.zBit, 0) := rfl
theorem propagateRotatedSCMeasFault_xPlaqMeas {k : ℕ} (idx) (p : SinglePauli) (hp) :
    propagateRotatedSCMeasFault (.xPlaqMeas (k := k) idx) ⟨p, hp⟩ =
      (Pi.single (plaqCheckIdx idx) p.zBit, 0) := rfl
theorem propagateRotatedSCMeasFault_xBdyPrep {k : ℕ} (idx) (p : SinglePauli) (hp) :
    propagateRotatedSCMeasFault (.xBdyPrep (k := k) idx) ⟨p, hp⟩ =
      (Pi.single (bdyCheckIdx idx) p.zBit, 0) := rfl
theorem propagateRotatedSCMeasFault_xBdyCnot {k : ℕ} (idx s)
    (pq : SinglePauli × SinglePauli) (hpq) :
    propagateRotatedSCMeasFault (.xBdyCnot (k := k) idx s) ⟨pq, hpq⟩ =
      (Pi.single (bdyCheckIdx idx) pq.1.zBit, 0) := rfl
theorem propagateRotatedSCMeasFault_xBdyMeas {k : ℕ} (idx) (p : SinglePauli) (hp) :
    propagateRotatedSCMeasFault (.xBdyMeas (k := k) idx) ⟨p, hp⟩ =
      (Pi.single (bdyCheckIdx idx) p.zBit, 0) := rfl
theorem propagateRotatedSCMeasFault_zPlaqPrep {k : ℕ} (idx) (p : SinglePauli) (hp) :
    propagateRotatedSCMeasFault (.zPlaqPrep (k := k) idx) ⟨p, hp⟩ =
      (0, Pi.single (plaqCheckIdx idx) p.xBit) := rfl
theorem propagateRotatedSCMeasFault_zPlaqCnot {k : ℕ} (idx s)
    (pq : SinglePauli × SinglePauli) (hpq) :
    propagateRotatedSCMeasFault (.zPlaqCnot (k := k) idx s) ⟨pq, hpq⟩ =
      (0, Pi.single (plaqCheckIdx idx) pq.2.xBit) := rfl
theorem propagateRotatedSCMeasFault_zPlaqMeas {k : ℕ} (idx) (p : SinglePauli) (hp) :
    propagateRotatedSCMeasFault (.zPlaqMeas (k := k) idx) ⟨p, hp⟩ =
      (0, Pi.single (plaqCheckIdx idx) p.xBit) := rfl
theorem propagateRotatedSCMeasFault_zBdyPrep {k : ℕ} (idx) (p : SinglePauli) (hp) :
    propagateRotatedSCMeasFault (.zBdyPrep (k := k) idx) ⟨p, hp⟩ =
      (0, Pi.single (bdyCheckIdx idx) p.xBit) := rfl
theorem propagateRotatedSCMeasFault_zBdyCnot {k : ℕ} (idx s)
    (pq : SinglePauli × SinglePauli) (hpq) :
    propagateRotatedSCMeasFault (.zBdyCnot (k := k) idx s) ⟨pq, hpq⟩ =
      (0, Pi.single (bdyCheckIdx idx) pq.2.xBit) := rfl
theorem propagateRotatedSCMeasFault_zBdyMeas {k : ℕ} (idx) (p : SinglePauli) (hp) :
    propagateRotatedSCMeasFault (.zBdyMeas (k := k) idx) ⟨p, hp⟩ =
      (0, Pi.single (bdyCheckIdx idx) p.xBit) := rfl

theorem roundDataXK_def {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) :
    roundDataXK E r =
      ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), (propagateRotatedSCFault x.1.2 x.2).1 := rfl
theorem roundDataZK_def {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) :
    roundDataZK E r =
      ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), (propagateRotatedSCFault x.1.2 x.2).2 := rfl
theorem roundMeasXK_def {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) :
    roundMeasXK E r =
      ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), (propagateRotatedSCMeasFault x.1.2 x.2).1 := rfl
theorem roundMeasZK_def {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) :
    roundMeasZK E r =
      ∑ x ∈ E.pairs.filter (fun x ↦ x.1.1 = r), (propagateRotatedSCMeasFault x.1.2 x.2).2 := rfl
theorem cumDataXK_def {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) :
    cumDataXK E r = ∑ r' ∈ Finset.univ.filter (fun r' ↦ r' ≤ r), roundDataXK E r' := rfl
theorem cumDataZK_def {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) :
    cumDataZK E r = ∑ r' ∈ Finset.univ.filter (fun r' ↦ r' ≤ r), roundDataZK E r' := rfl
theorem spacetimeXSyndromeK_def {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) :
    spacetimeXSyndromeK E r =
      (rotatedSurfaceCode k).xSyndrome (cumDataXK E r) + roundMeasZK E r := rfl
theorem spacetimeZSyndromeK_def {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) :
    spacetimeZSyndromeK E r =
      (rotatedSurfaceCode k).zSyndrome (cumDataZK E r) + roundMeasXK E r := rfl
theorem firstDRoundsDataXK_def {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind)) :
    firstDRoundsDataXK E =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (syndromeExtractionRounds (2 * k + 1)) ↦
        r.1 < 2 * k + 1), roundDataXK E r := rfl
theorem firstDRoundsDataZK_def {k : ℕ}
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind)) :
    firstDRoundsDataZK E =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (syndromeExtractionRounds (2 * k + 1)) ↦
        r.1 < 2 * k + 1), roundDataZK E r := rfl
theorem IsMinWeightSpacetimeXCorrectionK_def {k : ℕ}
    (E CX : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind)) :
    IsMinWeightSpacetimeXCorrectionK E CX ↔
      spacetimeXSyndromeK CX = spacetimeXSyndromeK E ∧
        ∀ C', spacetimeXSyndromeK C' = spacetimeXSyndromeK E → CX.pairs.card ≤ C'.pairs.card :=
  Iff.rfl
theorem IsMinWeightSpacetimeZCorrectionK_def {k : ℕ}
    (E CZ : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind)) :
    IsMinWeightSpacetimeZCorrectionK E CZ ↔
      spacetimeZSyndromeK CZ = spacetimeZSyndromeK E ∧
        ∀ C', spacetimeZSyndromeK C' = spacetimeZSyndromeK E → CZ.pairs.card ≤ C'.pairs.card :=
  Iff.rfl
theorem rotatedSCSpacetimeCausesXFailure_def (k : ℕ)
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind)) :
    rotatedSCSpacetimeCausesXFailure k E ↔
      ∃ CX, IsMinWeightSpacetimeXCorrectionK E CX ∧
        ∃ cX, IsMinWeightXCorrection (rotatedSurfaceCode k)
            (firstDRoundsDataXK E + firstDRoundsDataXK CX) cX ∧
          (firstDRoundsDataXK E + firstDRoundsDataXK CX) + cX ∉
            (rotatedSurfaceCode k).xStabilizerCode := by rfl
theorem rotatedSCSpacetimeCausesZFailure_def (k : ℕ)
    (E : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind)) :
    rotatedSCSpacetimeCausesZFailure k E ↔
      ∃ CZ, IsMinWeightSpacetimeZCorrectionK E CZ ∧
        ∃ cZ, IsMinWeightZCorrection (rotatedSurfaceCode k)
            (firstDRoundsDataZK E + firstDRoundsDataZK CZ) cZ ∧
          (firstDRoundsDataZK E + firstDRoundsDataZK CZ) + cZ ∉
            (rotatedSurfaceCode k).zStabilizerCode := by rfl

private lemma not_causesLogicalFailure_rotatedSurfaceCode_zero (k : ℕ) :
    ¬ CausesLogicalFailure (rotatedSurfaceCode k) 0 0 := by
  have hk : 0 < (rotatedSurfaceCode k).logicalDim := by
    rw [rotatedSurfaceCode_logicalDim]; exact Nat.one_pos
  have hx_ge : (0 : ℕ∞) < (rotatedSurfaceCode k).xDistENat := by
    rw [CSSCode.xDistENat_eq_coe_xDist (CSSCode.xDistENat_ne_top_of_logicalDim_pos hk),
      rotatedSurfaceCode_xDist]; exact_mod_cast Nat.succ_pos (2 * k)
  have hz_ge : (0 : ℕ∞) < (rotatedSurfaceCode k).zDistENat := by
    rw [CSSCode.zDistENat_eq_coe_zDist (CSSCode.zDistENat_ne_top_of_logicalDim_pos hk),
      rotatedSurfaceCode_zDist]; exact_mod_cast Nat.succ_pos (2 * k)
  have hw0 : hammingNorm (0 : Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2) = 0 := by
    simp [hammingNorm]
  exact not_causesLogicalFailure_of_two_mul_lt_dist (C := rotatedSurfaceCode k)
    (eX := 0) (eZ := 0) (by simpa [hw0] using hx_ge) (by simpa [hw0] using hz_ge)

theorem not_rotatedSCSpacetimeCausesFailure_empty (k : ℕ) :
    ¬ rotatedSCSpacetimeCausesFailure k emptyCircuitEvent := by
  have hfX : firstDRoundsDataXK (k := k) emptyCircuitEvent = 0 := by
    simp [firstDRoundsDataXK, roundDataXK]
  have hfZ : firstDRoundsDataZK (k := k) emptyCircuitEvent = 0 := by
    simp [firstDRoundsDataZK, roundDataZK]
  rintro (⟨CX, hCX, cX, hcX, hnotX⟩ | ⟨CZ, hCZ, cZ, hcZ, hnotZ⟩)
  · have hcard0 : CX.pairs.card ≤ 0 := by simpa using hCX.2 emptyCircuitEvent rfl
    have hemp : CX = emptyCircuitEvent := by
      ext x; simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard0)]
    rw [hemp, hfX, add_zero] at hcX hnotX
    exact not_causesLogicalFailure_rotatedSurfaceCode_zero k (Or.inl ⟨cX, hcX, hnotX⟩)
  · have hcard0 : CZ.pairs.card ≤ 0 := by simpa using hCZ.2 emptyCircuitEvent rfl
    have hemp : CZ = emptyCircuitEvent := by
      ext x; simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard0)]
    rw [hemp, hfZ, add_zero] at hcZ hnotZ
    exact not_causesLogicalFailure_rotatedSurfaceCode_zero k (Or.inr ⟨cZ, hcZ, hnotZ⟩)

/-- Summing a function over `optionToCircuitEvent φ` reduces to a sum over `G`. -/
theorem sum_optionToCircuitEvent_pairs {G : Type*} {F : G → Type*} {M : Type*}
    [Fintype G] [∀ g, Fintype (F g)] [AddCommMonoid M]
    (φ : (g : G) → Option (F g)) (h : (g : G) → F g → M) :
    ∑ x ∈ (optionToCircuitEvent φ).pairs, h x.1 x.2 =
      ∑ g : G, match φ g with | none => 0 | some f => h g f := by
  classical
  have h1 : ∑ x ∈ (optionToCircuitEvent φ).pairs, h x.1 x.2 =
      ∑ g : G, ∑ f : F g, if φ g = some f then h g f else 0 := by
    have hbij : (optionToCircuitEvent φ).pairs =
        Finset.univ.filter (fun x : Σ g : G, F g ↦ φ x.1 = some x.2) := by
      ext x; simp [mem_optionToCircuitEvent]
    rw [hbij, Finset.sum_filter, Fintype.sum_sigma]
  rw [h1]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  cases hφ : φ g with
  | none => simp
  | some f₀ =>
    rw [Finset.sum_eq_single f₀]
    · simp
    · intro f _ hf; simp [hf.symm]
    · intro hf; exact absurd (Finset.mem_univ f₀) hf

private lemma sum_filter_round_optionToCircuitEvent {k : ℕ} {M : Type*} [AddCommMonoid M]
    (φ : (rg : RotatedSCSpacetimeGate k) → Option (CircuitGateFault rg.kind))
    (r : Fin (syndromeExtractionRounds (2 * k + 1)))
    (h : (rg : RotatedSCSpacetimeGate k) → CircuitGateFault rg.kind → M) :
    ∑ x ∈ (optionToCircuitEvent φ).pairs.filter (fun x ↦ x.1.1 = r), h x.1 x.2 =
      ∑ g : RotatedSCRoundGate k, match φ (r, g) with | none => 0 | some f => h (r, g) f := by
  classical
  have hf : ∑ x ∈ (optionToCircuitEvent φ).pairs.filter (fun x ↦ x.1.1 = r), h x.1 x.2 =
      ∑ x ∈ (optionToCircuitEvent φ).pairs, if x.1.1 = r then h x.1 x.2 else 0 := by
    rw [Finset.sum_filter]
  rw [hf, sum_optionToCircuitEvent_pairs φ (fun rg f ↦ if rg.1 = r then h rg f else 0),
    Fintype.sum_prod_type, Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    cases φ (r, g) <;> simp
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    cases φ (r', g) <;> simp [hr']
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Per-gate fault assignment producing `rotatedSurfaceCodeLogicalX k` (`colIndicator k 0`) on
`X`-check CNOTs and `rotatedSurfaceCodeLogicalZ k` (`rowIndicator k 0`) on `Z`-check CNOTs in
round `0` (`1 ≤ k`). -/
@[expose] noncomputable def canonicalLogicalXZAssign (k : ℕ) (_hk : 1 ≤ k) :
    (rg : RotatedSCSpacetimeGate k) → Option (CircuitGateFault rg.kind)
  | (r, .xBdyCnot (.inl j) s) =>
    if r.1 = 0 ∧ j.1 = 0 ∧ s.1 = 0 then some ⟨(.I, .X), by decide⟩ else none
  | (r, .xPlaqCnot (.inr (i, j)) s) =>
    if r.1 = 0 ∧ j.1 = 0 ∧ (s.1 = 0 ∨ s.1 = 2) then some ⟨(.I, .X), by decide⟩ else none
  | (r, .zPlaqCnot (.inl (i, j)) s) =>
    if r.1 = 0 ∧ i.1 = 0 ∧ (s.1 = 0 ∨ s.1 = 2) then some ⟨(.Z, .I), by decide⟩ else none
  | (r, .zBdyCnot (.inl i) s) =>
    if r.1 = 0 ∧ i.1 = 0 ∧ s.1 = 0 then some ⟨(.Z, .I), by decide⟩ else none
  | _ => none

/-- Canonical spacetime fault configuration in round `0` inducing both `LogicalX` and `LogicalZ`
failures on `rotatedSurfaceCode k` (`1 ≤ k`). -/
@[expose] noncomputable def canonicalLogicalXZEvent (k : ℕ) (hk : 1 ≤ k) :
    CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind) :=
  optionToCircuitEvent (canonicalLogicalXZAssign k hk)

private lemma roundDataXK_canonicalLogicalXZEvent {k : ℕ} (hk : 1 ≤ k)
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) :
    roundDataXK (canonicalLogicalXZEvent k hk) r =
      if r.1 = 0 then rotatedSurfaceCodeLogicalX k else 0 := by
  rw [canonicalLogicalXZEvent, roundDataXK, sum_filter_round_optionToCircuitEvent
    (h := fun rg f ↦ (propagateRotatedSCFault rg.2 f).1)]
  by_cases hr : r.1 = 0
  · simp only [hr, ↓reduceIte]
    funext q
    have hsplit : (∑ g : RotatedSCRoundGate k,
        match canonicalLogicalXZAssign k hk (r, g) with
        | none => (0 : Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2)
        | some f => (propagateRotatedSCFault g f).1) q =
        ∑ g : RotatedSCRoundGate k,
          (match canonicalLogicalXZAssign k hk (r, g) with
          | none => (0 : Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2)
          | some f => (propagateRotatedSCFault g f).1) q := by
      simp [Finset.sum_apply]
    rw [hsplit]
    have heq_equiv : ∑ g : RotatedSCRoundGate k,
        (match canonicalLogicalXZAssign k hk (r, g) with
        | none => (0 : Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2)
        | some f => (propagateRotatedSCFault g f).1) q =
        ((if q = (⟨0, by omega⟩, ⟨0, by omega⟩) then (1 : ZMod 2) else 0) +
         ∑ i : Fin k,
           ((if q = (⟨2 * i.1 + 1, by omega⟩, ⟨0, by omega⟩) then (1 : ZMod 2) else 0) +
            (if q = (⟨2 * i.1 + 2, by omega⟩, ⟨0, by omega⟩) then (1 : ZMod 2) else 0))) := by
      let fsum : RotatedSCRoundGate k → ZMod 2 := fun g ↦
        (match canonicalLogicalXZAssign k hk (r, g) with
        | none => (0 : Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2)
        | some f => (propagateRotatedSCFault g f).1) q
      have hbdy : fsum (.xBdyCnot (.inl ⟨0, hk⟩) 0) =
          if q = (⟨0, by omega⟩, ⟨0, by omega⟩) then (1 : ZMod 2) else 0 := by
        simp [fsum, canonicalLogicalXZAssign, hr, propagateRotatedSCFault, propagateXCheckCnotGen,
          xBdyScheduleK, mkGrid, SinglePauli.xBit]; rfl
      have hplaq0 : ∀ i : Fin k, fsum (.xPlaqCnot (.inr (i, ⟨0, hk⟩)) 0) =
          if q = (⟨2 * i.1 + 1, by omega⟩, ⟨0, by omega⟩) then (1 : ZMod 2) else 0 := fun i ↦ by
        simp [fsum, canonicalLogicalXZAssign, hr, propagateRotatedSCFault, propagateXCheckCnotGen,
          xPlaqScheduleK, mkGrid, SinglePauli.xBit]; rfl
      have hplaq2 : ∀ i : Fin k, fsum (.xPlaqCnot (.inr (i, ⟨0, hk⟩)) 2) =
          if q = (⟨2 * i.1 + 2, by omega⟩, ⟨0, by omega⟩) then (1 : ZMod 2) else 0 := fun i ↦ by
        simp [fsum, canonicalLogicalXZAssign, hr, propagateRotatedSCFault, propagateXCheckCnotGen,
          xPlaqScheduleK, mkGrid, SinglePauli.xBit]; rfl
      have hother : ∀ g : RotatedSCRoundGate k,
          g ≠ .xBdyCnot (.inl ⟨0, hk⟩) 0 →
          (∀ i : Fin k, g ≠ .xPlaqCnot (.inr (i, ⟨0, hk⟩)) 0 ∧
            g ≠ .xPlaqCnot (.inr (i, ⟨0, hk⟩)) 2) → fsum g = 0 := by
        intro g hg0 hgi
        cases g with
        | xBdyCnot idx s =>
          rcases idx with j | j
          · by_cases hj : j.1 = 0 ∧ s.1 = 0
            · have hj' : j = ⟨0, hk⟩ := Fin.ext hj.1
              have hs' : s = 0 := Fin.ext hj.2
              subst hj' hs'; exact absurd rfl hg0
            · simp only [fsum, canonicalLogicalXZAssign]; split_ifs with h'
              · exact absurd ⟨h'.2.1, by simpa using h'.2.2⟩ hj
              · rfl
          · simp [fsum, canonicalLogicalXZAssign]
        | xPlaqCnot idx s =>
          rcases idx with ⟨i, j⟩ | ⟨i, j⟩
          · simp [fsum, canonicalLogicalXZAssign]
          · by_cases hjs : j.1 = 0 ∧ (s.1 = 0 ∨ s.1 = 2)
            · have hj' : j = ⟨0, hk⟩ := Fin.ext hjs.1
              rcases hjs.2 with hs0 | hs2
              · have hs' : s = 0 := Fin.ext hs0
                subst hj' hs'; exact absurd rfl (hgi i).1
              · have hs' : s = 2 := Fin.ext hs2
                subst hj' hs'; exact absurd rfl (hgi i).2
            · simp only [fsum, canonicalLogicalXZAssign]; split_ifs with h'
              · rcases h'.2.2 with hs | hs <;> exact absurd ⟨h'.2.1, by simp [hs]⟩ hjs
              · rfl
        | zPlaqCnot idx s =>
          rcases idx with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [fsum, canonicalLogicalXZAssign]
          split_ifs <;> simp [propagateRotatedSCFault, propagateZCheckCnotGen_fst_ZI]
        | zBdyCnot idx s =>
          rcases idx with i | i <;> simp [fsum, canonicalLogicalXZAssign]
          split_ifs <;> simp [propagateRotatedSCFault, propagateZCheckCnotGen_fst_ZI]
        | _ => simp [fsum, canonicalLogicalXZAssign]
      let S : Finset (RotatedSCRoundGate k) :=
        insert (.xBdyCnot (.inl ⟨0, hk⟩) 0)
          (Finset.univ.image (fun i : Fin k ↦ RotatedSCRoundGate.xPlaqCnot (.inr (i, ⟨0, hk⟩)) 0) ∪
           Finset.univ.image (fun i : Fin k ↦ RotatedSCRoundGate.xPlaqCnot (.inr (i, ⟨0, hk⟩)) 2))
      have hS_sub : ∀ g ∈ Finset.univ, g ∉ S → fsum g = 0 := by
        intro g _ hgS
        apply hother g
        · intro heq; exact hgS (by simp [S, heq])
        · intro i; constructor <;> intro heq <;> exact hgS (by simp [S, heq])
      rw [← Finset.sum_subset (Finset.subset_univ S) hS_sub]
      have hnot0 : RotatedSCRoundGate.xBdyCnot (.inl ⟨0, hk⟩) 0 ∉
          Finset.univ.image
            (fun i : Fin k ↦ RotatedSCRoundGate.xPlaqCnot (.inr (i, ⟨0, hk⟩)) 0) ∪
          Finset.univ.image
            (fun i : Fin k ↦ RotatedSCRoundGate.xPlaqCnot (.inr (i, ⟨0, hk⟩)) 2) := by
        simp
      have hdisj : Disjoint
          (Finset.univ.image fun i : Fin k ↦
            RotatedSCRoundGate.xPlaqCnot (.inr (i, ⟨0, hk⟩)) 0)
          (Finset.univ.image fun i : Fin k ↦
            RotatedSCRoundGate.xPlaqCnot (.inr (i, ⟨0, hk⟩)) 2) := by
        rw [Finset.disjoint_left]; simp
      have hinj0 : Function.Injective
          (fun i : Fin k ↦ RotatedSCRoundGate.xPlaqCnot (.inr (i, ⟨0, hk⟩)) 0) := by
        intro i₁ i₂ h; cases h; rfl
      have hinj2 : Function.Injective
          (fun i : Fin k ↦ RotatedSCRoundGate.xPlaqCnot (.inr (i, ⟨0, hk⟩)) 2) := by
        intro i₁ i₂ h; cases h; rfl
      rw [Finset.sum_insert hnot0, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h ↦ hinj0 h),
        Finset.sum_image (fun a _ b _ h ↦ hinj2 h),
        hbdy, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hplaq0 i, hplaq2 i]
    rw [heq_equiv, rotatedSurfaceCodeLogicalX_apply]
    by_cases hq2 : q.2 = 0
    · simp only [hq2, ↓reduceIte]
      by_cases hq1 : q.1.1 = 0
      · have hqeq : q = (⟨0, by omega⟩, ⟨0, by omega⟩) := Prod.ext (Fin.ext hq1) hq2
        conv_lhs => arg 1; simp only [hqeq, ↓reduceIte]
        rw [Finset.sum_eq_zero, add_zero]
        intro i _
        have h1 : q ≠ (⟨2 * i.1 + 1, by omega⟩, ⟨0, by omega⟩) :=
          fun h ↦ absurd (congrArg (fun x ↦ x.1.1) h) (by dsimp; omega)
        have h2 : q ≠ (⟨2 * i.1 + 2, by omega⟩, ⟨0, by omega⟩) :=
          fun h ↦ absurd (congrArg (fun x ↦ x.1.1) h) (by dsimp; omega)
        simp only [h1, h2, ↓reduceIte, add_zero]
      · have hne0 : q ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := fun h ↦ hq1 (congrArg (fun x ↦ x.1.1) h)
        simp only [hne0, ↓reduceIte, zero_add]
        let i₀ : Fin k := ⟨(q.1.1 - 1) / 2, by omega⟩
        rw [Finset.sum_eq_single i₀]
        · by_cases hodd : q.1.1 % 2 = 1
          · have h1 : q = (⟨2 * i₀.1 + 1, by omega⟩, ⟨0, by omega⟩) :=
              Prod.ext (Fin.ext (by dsimp [i₀]; omega)) hq2
            have h2 : q ≠ (⟨2 * i₀.1 + 2, by omega⟩, ⟨0, by omega⟩) :=
              fun h ↦ absurd (congrArg (fun x ↦ x.1.1) h) (by dsimp [i₀]; omega)
            simp only [h2, ↓reduceIte, add_zero]; simp only [h1, ↓reduceIte]
          · have h1 : q ≠ (⟨2 * i₀.1 + 1, by omega⟩, ⟨0, by omega⟩) :=
              fun h ↦ absurd (congrArg (fun x ↦ x.1.1) h) (by dsimp [i₀]; omega)
            have h2 : q = (⟨2 * i₀.1 + 2, by omega⟩, ⟨0, by omega⟩) :=
              Prod.ext (Fin.ext (by dsimp [i₀]; omega)) hq2
            simp only [h1, ↓reduceIte, zero_add]; simp only [h2, ↓reduceIte]
        · intro i _ hi
          have h1 : q ≠ (⟨2 * i.1 + 1, by omega⟩, ⟨0, by omega⟩) := fun h ↦
            hi (Fin.ext (by have := congrArg (fun x ↦ x.1.1) h; dsimp [i₀] at *; omega))
          have h2 : q ≠ (⟨2 * i.1 + 2, by omega⟩, ⟨0, by omega⟩) := fun h ↦
            hi (Fin.ext (by have := congrArg (fun x ↦ x.1.1) h; dsimp [i₀] at *; omega))
          simp only [h1, h2, ↓reduceIte, add_zero]
        · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
    · simp only [hq2, ↓reduceIte]
      have h0 : q ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := fun h ↦ hq2 (congrArg Prod.snd h)
      simp only [h0, ↓reduceIte, zero_add]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h1 : q ≠ (⟨2 * i.1 + 1, by omega⟩, ⟨0, by omega⟩) := fun h ↦ hq2 (congrArg Prod.snd h)
      have h2 : q ≠ (⟨2 * i.1 + 2, by omega⟩, ⟨0, by omega⟩) := fun h ↦ hq2 (congrArg Prod.snd h)
      simp only [h1, h2, ↓reduceIte, add_zero]
  · simp only [hr, ↓reduceIte]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    cases g with
    | xBdyCnot idx _ => rcases idx with _ | _ <;> simp [canonicalLogicalXZAssign, hr]
    | xPlaqCnot idx _ => rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [canonicalLogicalXZAssign, hr]
    | zPlaqCnot idx _ => rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [canonicalLogicalXZAssign, hr]
    | zBdyCnot idx _ => rcases idx with _ | _ <;> simp [canonicalLogicalXZAssign, hr]
    | _ => simp [canonicalLogicalXZAssign]

private lemma roundDataZK_canonicalLogicalXZEvent {k : ℕ} (hk : 1 ≤ k)
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) :
    roundDataZK (canonicalLogicalXZEvent k hk) r =
      if r.1 = 0 then rotatedSurfaceCodeLogicalZ k else 0 := by
  rw [canonicalLogicalXZEvent, roundDataZK, sum_filter_round_optionToCircuitEvent
    (h := fun rg f ↦ (propagateRotatedSCFault rg.2 f).2)]
  by_cases hr : r.1 = 0
  · simp only [hr, ↓reduceIte]
    funext q
    have hsplit : (∑ g : RotatedSCRoundGate k,
        match canonicalLogicalXZAssign k hk (r, g) with
        | none => (0 : Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2)
        | some f => (propagateRotatedSCFault g f).2) q =
        ∑ g : RotatedSCRoundGate k,
          (match canonicalLogicalXZAssign k hk (r, g) with
          | none => (0 : Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2)
          | some f => (propagateRotatedSCFault g f).2) q := by
      simp [Finset.sum_apply]
    rw [hsplit]
    have heq_equiv : ∑ g : RotatedSCRoundGate k,
        (match canonicalLogicalXZAssign k hk (r, g) with
        | none => (0 : Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2)
        | some f => (propagateRotatedSCFault g f).2) q =
        ((if q = (⟨0, by omega⟩, ⟨2 * k, by omega⟩) then (1 : ZMod 2) else 0) +
         ∑ j : Fin k,
           ((if q = (⟨0, by omega⟩, ⟨2 * j.1, by omega⟩) then (1 : ZMod 2) else 0) +
            (if q = (⟨0, by omega⟩, ⟨2 * j.1 + 1, by omega⟩) then (1 : ZMod 2) else 0))) := by
      let fsum : RotatedSCRoundGate k → ZMod 2 := fun g ↦
        (match canonicalLogicalXZAssign k hk (r, g) with
        | none => (0 : Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2)
        | some f => (propagateRotatedSCFault g f).2) q
      have hbdy : fsum (.zBdyCnot (.inl ⟨0, hk⟩) 0) =
          if q = (⟨0, by omega⟩, ⟨2 * k, by omega⟩) then (1 : ZMod 2) else 0 := by
        simp [fsum, canonicalLogicalXZAssign, hr, propagateRotatedSCFault, propagateZCheckCnotGen,
          zBdyScheduleK, mkGrid, SinglePauli.zBit]; rfl
      have hplaq0 : ∀ j : Fin k, fsum (.zPlaqCnot (.inl (⟨0, hk⟩, j)) 0) =
          if q = (⟨0, by omega⟩, ⟨2 * j.1, by omega⟩) then (1 : ZMod 2) else 0 := fun j ↦ by
        simp [fsum, canonicalLogicalXZAssign, hr, propagateRotatedSCFault, propagateZCheckCnotGen,
          zPlaqScheduleK, mkGrid, SinglePauli.zBit]; rfl
      have hplaq2 : ∀ j : Fin k, fsum (.zPlaqCnot (.inl (⟨0, hk⟩, j)) 2) =
          if q = (⟨0, by omega⟩, ⟨2 * j.1 + 1, by omega⟩) then (1 : ZMod 2) else 0 := fun j ↦ by
        simp [fsum, canonicalLogicalXZAssign, hr, propagateRotatedSCFault, propagateZCheckCnotGen,
          zPlaqScheduleK, mkGrid, SinglePauli.zBit]; rfl
      have hother : ∀ g : RotatedSCRoundGate k,
          g ≠ .zBdyCnot (.inl ⟨0, hk⟩) 0 →
          (∀ j : Fin k, g ≠ .zPlaqCnot (.inl (⟨0, hk⟩, j)) 0 ∧
            g ≠ .zPlaqCnot (.inl (⟨0, hk⟩, j)) 2) → fsum g = 0 := by
        intro g hg0 hgj
        cases g with
        | zBdyCnot idx s =>
          rcases idx with i | i
          · by_cases hi : i.1 = 0 ∧ s.1 = 0
            · have hi' : i = ⟨0, hk⟩ := Fin.ext hi.1
              have hs' : s = 0 := Fin.ext hi.2
              subst hi' hs'; exact absurd rfl hg0
            · simp only [fsum, canonicalLogicalXZAssign]; split_ifs with h'
              · exact absurd ⟨h'.2.1, by simpa using h'.2.2⟩ hi
              · rfl
          · simp [fsum, canonicalLogicalXZAssign]
        | zPlaqCnot idx s =>
          rcases idx with ⟨i, j⟩ | ⟨i, j⟩
          · by_cases his : i.1 = 0 ∧ (s.1 = 0 ∨ s.1 = 2)
            · have hi' : i = ⟨0, hk⟩ := Fin.ext his.1
              rcases his.2 with hs0 | hs2
              · have hs' : s = 0 := Fin.ext hs0
                subst hi' hs'; exact absurd rfl (hgj j).1
              · have hs' : s = 2 := Fin.ext hs2
                subst hi' hs'; exact absurd rfl (hgj j).2
            · simp only [fsum, canonicalLogicalXZAssign]; split_ifs with h'
              · rcases h'.2.2 with hs | hs <;> exact absurd ⟨h'.2.1, by simp [hs]⟩ his
              · rfl
          · simp [fsum, canonicalLogicalXZAssign]
        | xPlaqCnot idx s =>
          rcases idx with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [fsum, canonicalLogicalXZAssign]
          split_ifs <;> simp [propagateRotatedSCFault, propagateXCheckCnotGen_snd_IX]
        | xBdyCnot idx s =>
          rcases idx with j | j <;> simp [fsum, canonicalLogicalXZAssign]
          split_ifs <;> simp [propagateRotatedSCFault, propagateXCheckCnotGen_snd_IX]
        | _ => simp [fsum, canonicalLogicalXZAssign]
      let S : Finset (RotatedSCRoundGate k) :=
        insert (.zBdyCnot (.inl ⟨0, hk⟩) 0)
          (Finset.univ.image (fun j : Fin k ↦ RotatedSCRoundGate.zPlaqCnot (.inl (⟨0, hk⟩, j)) 0) ∪
           Finset.univ.image (fun j : Fin k ↦ RotatedSCRoundGate.zPlaqCnot (.inl (⟨0, hk⟩, j)) 2))
      have hS_sub : ∀ g ∈ Finset.univ, g ∉ S → fsum g = 0 := by
        intro g _ hgS
        apply hother g
        · intro heq; exact hgS (by simp [S, heq])
        · intro j; constructor <;> intro heq <;> exact hgS (by simp [S, heq])
      rw [← Finset.sum_subset (Finset.subset_univ S) hS_sub]
      have hnot0 : RotatedSCRoundGate.zBdyCnot (.inl ⟨0, hk⟩) 0 ∉
          Finset.univ.image
            (fun j : Fin k ↦ RotatedSCRoundGate.zPlaqCnot (.inl (⟨0, hk⟩, j)) 0) ∪
          Finset.univ.image
            (fun j : Fin k ↦ RotatedSCRoundGate.zPlaqCnot (.inl (⟨0, hk⟩, j)) 2) := by
        simp
      have hdisj : Disjoint
          (Finset.univ.image fun j : Fin k ↦
            RotatedSCRoundGate.zPlaqCnot (.inl (⟨0, hk⟩, j)) 0)
          (Finset.univ.image fun j : Fin k ↦
            RotatedSCRoundGate.zPlaqCnot (.inl (⟨0, hk⟩, j)) 2) := by
        rw [Finset.disjoint_left]; simp
      have hinj0 : Function.Injective
          (fun j : Fin k ↦ RotatedSCRoundGate.zPlaqCnot (.inl (⟨0, hk⟩, j)) 0) := by
        intro j₁ j₂ h; cases h; rfl
      have hinj2 : Function.Injective
          (fun j : Fin k ↦ RotatedSCRoundGate.zPlaqCnot (.inl (⟨0, hk⟩, j)) 2) := by
        intro j₁ j₂ h; cases h; rfl
      rw [Finset.sum_insert hnot0, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h ↦ hinj0 h),
        Finset.sum_image (fun a _ b _ h ↦ hinj2 h),
        hbdy, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hplaq0 j, hplaq2 j]
    rw [heq_equiv, rotatedSurfaceCodeLogicalZ_apply]
    by_cases hq1 : q.1 = 0
    · simp only [hq1, ↓reduceIte]
      by_cases hq2 : q.2.1 = 2 * k
      · have hqeq : q = (⟨0, by omega⟩, ⟨2 * k, by omega⟩) :=
          Prod.ext hq1 (Fin.ext hq2)
        conv_lhs => arg 1; simp only [hqeq, ↓reduceIte]
        rw [Finset.sum_eq_zero, add_zero]
        intro j _
        have h1 : q ≠ (⟨0, by omega⟩, ⟨2 * j.1, by omega⟩) :=
          fun h ↦ absurd (congrArg (fun x ↦ x.2.1) h) (by dsimp; omega)
        have h2 : q ≠ (⟨0, by omega⟩, ⟨2 * j.1 + 1, by omega⟩) :=
          fun h ↦ absurd (congrArg (fun x ↦ x.2.1) h) (by dsimp; omega)
        simp only [h1, h2, ↓reduceIte, add_zero]
      · have hne0 : q ≠ (⟨0, by omega⟩, ⟨2 * k, by omega⟩) :=
          fun h ↦ hq2 (congrArg (fun x ↦ x.2.1) h)
        simp only [hne0, ↓reduceIte, zero_add]
        let j₀ : Fin k := ⟨q.2.1 / 2, by omega⟩
        rw [Finset.sum_eq_single j₀]
        · by_cases heven : q.2.1 % 2 = 0
          · have h1 : q = (⟨0, by omega⟩, ⟨2 * j₀.1, by omega⟩) :=
              Prod.ext hq1 (Fin.ext (by dsimp [j₀]; omega))
            have h2 : q ≠ (⟨0, by omega⟩, ⟨2 * j₀.1 + 1, by omega⟩) :=
              fun h ↦ absurd (congrArg (fun x ↦ x.2.1) h) (by dsimp [j₀]; omega)
            simp only [h2, ↓reduceIte, add_zero]; simp only [h1, ↓reduceIte]
          · have h1 : q ≠ (⟨0, by omega⟩, ⟨2 * j₀.1, by omega⟩) :=
              fun h ↦ absurd (congrArg (fun x ↦ x.2.1) h) (by dsimp [j₀]; omega)
            have h2 : q = (⟨0, by omega⟩, ⟨2 * j₀.1 + 1, by omega⟩) :=
              Prod.ext hq1 (Fin.ext (by dsimp [j₀]; omega))
            simp only [h1, ↓reduceIte, zero_add]; simp only [h2, ↓reduceIte]
        · intro j _ hj
          have h1 : q ≠ (⟨0, by omega⟩, ⟨2 * j.1, by omega⟩) := fun h ↦
            hj (Fin.ext (by have := congrArg (fun x ↦ x.2.1) h; dsimp [j₀] at *; omega))
          have h2 : q ≠ (⟨0, by omega⟩, ⟨2 * j.1 + 1, by omega⟩) := fun h ↦
            hj (Fin.ext (by have := congrArg (fun x ↦ x.2.1) h; dsimp [j₀] at *; omega))
          simp only [h1, h2, ↓reduceIte, add_zero]
        · intro hj0; exact absurd (Finset.mem_univ j₀) hj0
    · simp only [hq1, ↓reduceIte]
      have h0 : q ≠ (⟨0, by omega⟩, ⟨2 * k, by omega⟩) := fun h ↦ hq1 (congrArg Prod.fst h)
      simp only [h0, ↓reduceIte, zero_add]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h1 : q ≠ (⟨0, by omega⟩, ⟨2 * j.1, by omega⟩) := fun h ↦ hq1 (congrArg Prod.fst h)
      have h2 : q ≠ (⟨0, by omega⟩, ⟨2 * j.1 + 1, by omega⟩) := fun h ↦ hq1 (congrArg Prod.fst h)
      simp only [h1, h2, ↓reduceIte, add_zero]
  · simp only [hr, ↓reduceIte]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    cases g with
    | xBdyCnot idx _ => rcases idx with _ | _ <;> simp [canonicalLogicalXZAssign, hr]
    | xPlaqCnot idx _ => rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [canonicalLogicalXZAssign, hr]
    | zPlaqCnot idx _ => rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [canonicalLogicalXZAssign, hr]
    | zBdyCnot idx _ => rcases idx with _ | _ <;> simp [canonicalLogicalXZAssign, hr]
    | _ => simp [canonicalLogicalXZAssign]

private lemma roundMeasXK_canonicalLogicalXZEvent {k : ℕ} (hk : 1 ≤ k)
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) :
    roundMeasXK (canonicalLogicalXZEvent k hk) r = 0 := by
  rw [canonicalLogicalXZEvent, roundMeasXK, sum_filter_round_optionToCircuitEvent
    (h := fun rg f ↦ (propagateRotatedSCMeasFault rg.2 f).1)]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  cases g with
  | xBdyCnot idx _ =>
    rcases idx with _ | _ <;> simp [canonicalLogicalXZAssign]
    split_ifs <;> simp [propagateRotatedSCMeasFault, SinglePauli.zBit]
  | xPlaqCnot idx _ =>
    rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [canonicalLogicalXZAssign]
    split_ifs <;> simp [propagateRotatedSCMeasFault, SinglePauli.zBit]
  | zPlaqCnot idx _ =>
    rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [canonicalLogicalXZAssign]
    split_ifs <;> simp [propagateRotatedSCMeasFault]
  | zBdyCnot idx _ =>
    rcases idx with _ | _ <;> simp [canonicalLogicalXZAssign]
    split_ifs <;> simp [propagateRotatedSCMeasFault]
  | _ => simp [canonicalLogicalXZAssign]

private lemma roundMeasZK_canonicalLogicalXZEvent {k : ℕ} (hk : 1 ≤ k)
    (r : Fin (syndromeExtractionRounds (2 * k + 1))) :
    roundMeasZK (canonicalLogicalXZEvent k hk) r = 0 := by
  rw [canonicalLogicalXZEvent, roundMeasZK, sum_filter_round_optionToCircuitEvent
    (h := fun rg f ↦ (propagateRotatedSCMeasFault rg.2 f).2)]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  cases g with
  | xBdyCnot idx _ =>
    rcases idx with _ | _ <;> simp [canonicalLogicalXZAssign]
    split_ifs <;> simp [propagateRotatedSCMeasFault]
  | xPlaqCnot idx _ =>
    rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [canonicalLogicalXZAssign]
    split_ifs <;> simp [propagateRotatedSCMeasFault]
  | zPlaqCnot idx _ =>
    rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [canonicalLogicalXZAssign]
    split_ifs <;> simp [propagateRotatedSCMeasFault, SinglePauli.xBit]
  | zBdyCnot idx _ =>
    rcases idx with _ | _ <;> simp [canonicalLogicalXZAssign]
    split_ifs <;> simp [propagateRotatedSCMeasFault, SinglePauli.xBit]
  | _ => simp [canonicalLogicalXZAssign]

private lemma notMem_generatedBy_of_dot_ne_zero {Q C : Type*} [Fintype Q] [Fintype C]
    {H : Matrix C Q (ZMod 2)} {v w : Q → ZMod 2} (hw : H *ᵥ w = 0) (hvw : v ⬝ᵥ w ≠ 0) :
    v ∉ H.generatedBy := by
  rw [Matrix.mem_generatedBy_iff]
  rintro ⟨a, rfl⟩
  rw [← Matrix.dotProduct_mulVec, hw, dotProduct_zero] at hvw
  exact hvw rfl

/-- `canonicalLogicalXZEvent k hk` causes both `X` and `Z` spacetime logical failures for every
`1 ≤ k` (`d = 2*k + 1 ≥ 3`). -/
theorem canonicalLogicalXZEvent_fails_both (k : ℕ) (hk : 1 ≤ k) :
    rotatedSCSpacetimeCausesXFailure k (canonicalLogicalXZEvent k hk) ∧
      rotatedSCSpacetimeCausesZFailure k (canonicalLogicalXZEvent k hk) := by
  let r₀ : Fin (syndromeExtractionRounds (2 * k + 1)) :=
    ⟨0, by simp [syndromeExtractionRounds_def]⟩
  have hr₀_lt : r₀.1 < 2 * k + 1 := by simp [r₀]
  have hX_syn0 : ∀ r, spacetimeXSyndromeK (canonicalLogicalXZEvent k hk) r = 0 := by
    intro r
    rw [spacetimeXSyndromeK, roundMeasZK_canonicalLogicalXZEvent, add_zero, cumDataXK]
    have hcum : ∑ r' ∈ Finset.univ.filter (fun r' ↦ r' ≤ r),
        roundDataXK (canonicalLogicalXZEvent k hk) r' = rotatedSurfaceCodeLogicalX k := by
      rw [Finset.sum_eq_single r₀]
      · simp [roundDataXK_canonicalLogicalXZEvent, r₀]
      · intro r' _ hr'
        rw [roundDataXK_canonicalLogicalXZEvent]
        have hne : r'.1 ≠ 0 := fun h ↦ hr' (Fin.ext h)
        simp [hne]
      · intro h
        have hle : r₀ ≤ r := Nat.zero_le r.1
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hle⟩) h
    rw [hcum]
    exact (CSSCode.mem_xNormalizerCode_iff _ _).mp
      (colIndicator_mem_xNormalizerCode k 0)
  have hZ_syn0 : ∀ r, spacetimeZSyndromeK (canonicalLogicalXZEvent k hk) r = 0 := by
    intro r
    rw [spacetimeZSyndromeK, roundMeasXK_canonicalLogicalXZEvent, add_zero, cumDataZK]
    have hcum : ∑ r' ∈ Finset.univ.filter (fun r' ↦ r' ≤ r),
        roundDataZK (canonicalLogicalXZEvent k hk) r' = rotatedSurfaceCodeLogicalZ k := by
      rw [Finset.sum_eq_single r₀]
      · simp [roundDataZK_canonicalLogicalXZEvent, r₀]
      · intro r' _ hr'
        rw [roundDataZK_canonicalLogicalXZEvent]
        have hne : r'.1 ≠ 0 := fun h ↦ hr' (Fin.ext h)
        simp [hne]
      · intro h
        have hle : r₀ ≤ r := Nat.zero_le r.1
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hle⟩) h
    rw [hcum]
    exact (CSSCode.mem_zNormalizerCode_iff _ _).mp
      (rowIndicator_mem_zNormalizerCode k 0)
  have hfX : firstDRoundsDataXK (canonicalLogicalXZEvent k hk) = rotatedSurfaceCodeLogicalX k := by
    rw [firstDRoundsDataXK, Finset.sum_eq_single r₀]
    · simp [roundDataXK_canonicalLogicalXZEvent, r₀]
    · intro r' _ hr'
      rw [roundDataXK_canonicalLogicalXZEvent]
      have hne : r'.1 ≠ 0 := fun h ↦ hr' (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀_lt⟩) h
  have hfZ : firstDRoundsDataZK (canonicalLogicalXZEvent k hk) = rotatedSurfaceCodeLogicalZ k := by
    rw [firstDRoundsDataZK, Finset.sum_eq_single r₀]
    · simp [roundDataZK_canonicalLogicalXZEvent, r₀]
    · intro r' _ hr'
      rw [roundDataZK_canonicalLogicalXZEvent]
      have hne : r'.1 ≠ 0 := fun h ↦ hr' (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀_lt⟩) h
  have hx_notStab : rotatedSurfaceCodeLogicalX k ∉ (rotatedSurfaceCode k).xStabilizerCode :=
    notMem_generatedBy_of_dot_ne_zero
      ((CSSCode.mem_zNormalizerCode_iff _ _).mp (rowIndicator_mem_zNormalizerCode k 0))
      (by rw [dotProduct_comm, rotatedSurfaceCodeLogicalX_def, rowIndicator_dot_colIndicator]
          exact one_ne_zero)
  have hz_notStab : rotatedSurfaceCodeLogicalZ k ∉ (rotatedSurfaceCode k).zStabilizerCode :=
    notMem_generatedBy_of_dot_ne_zero
      ((CSSCode.mem_xNormalizerCode_iff _ _).mp (colIndicator_mem_xNormalizerCode k 0))
      (by rw [rotatedSurfaceCodeLogicalZ_def, rowIndicator_dot_colIndicator]; exact one_ne_zero)
  have heX_syn0 : spacetimeXSyndromeK (k := k) emptyCircuitEvent = 0 := by
    funext r c; simp [spacetimeXSyndromeK, cumDataXK, roundDataXK, roundMeasZK,
      CSSCode.xSyndrome, Matrix.mulVec_zero]
  have heZ_syn0 : spacetimeZSyndromeK (k := k) emptyCircuitEvent = 0 := by
    funext r c; simp [spacetimeZSyndromeK, cumDataZK, roundDataZK, roundMeasXK,
      CSSCode.zSyndrome, Matrix.mulVec_zero]
  constructor
  · refine ⟨emptyCircuitEvent, ⟨funext hX_syn0 ▸ heX_syn0, fun _ _ ↦ Nat.zero_le _⟩, 0, ?_, ?_⟩
    · have hfC : firstDRoundsDataXK (k := k) emptyCircuitEvent = 0 := by
        simp [firstDRoundsDataXK, roundDataXK]
      rw [hfX, hfC, add_zero]
      refine ⟨?_, fun c' _ ↦ by simp [hammingNorm]⟩
      rw [show (rotatedSurfaceCode k).xSyndrome 0 = 0 by
        simp [CSSCode.xSyndrome, Matrix.mulVec_zero]]
      exact ((CSSCode.mem_xNormalizerCode_iff _ _).mp (colIndicator_mem_xNormalizerCode k 0)).symm
    · have hfC : firstDRoundsDataXK (k := k) emptyCircuitEvent = 0 := by
        simp [firstDRoundsDataXK, roundDataXK]
      simpa [hfX, hfC] using hx_notStab
  · refine ⟨emptyCircuitEvent, ⟨funext hZ_syn0 ▸ heZ_syn0, fun _ _ ↦ Nat.zero_le _⟩, 0, ?_, ?_⟩
    · have hfC : firstDRoundsDataZK (k := k) emptyCircuitEvent = 0 := by
        simp [firstDRoundsDataZK, roundDataZK]
      rw [hfZ, hfC, add_zero]
      refine ⟨?_, fun c' _ ↦ by simp [hammingNorm]⟩
      rw [show (rotatedSurfaceCode k).zSyndrome 0 = 0 by
        simp [CSSCode.zSyndrome, Matrix.mulVec_zero]]
      exact ((CSSCode.mem_zNormalizerCode_iff _ _).mp (rowIndicator_mem_zNormalizerCode k 0)).symm
    · have hfC : firstDRoundsDataZK (k := k) emptyCircuitEvent = 0 := by
        simp [firstDRoundsDataZK, roundDataZK]
      simpa [hfZ, hfC] using hz_notStab

private noncomputable def canonicalStabXZAssign (k : ℕ) :
    (rg : RotatedSCSpacetimeGate k) → Option (CircuitGateFault rg.kind)
  | (r, .xBdyCnot (.inl j) s) =>
    if r.1 = 0 ∧ j.1 = 0 ∧ (s.1 = 0 ∨ s.1 = 1) then some ⟨(.I, .X), by decide⟩ else none
  | (r, .xPlaqCnot (.inr (_, j)) _) =>
    if r.1 = 0 ∧ j.1 = 0 then some ⟨(.I, .X), by decide⟩ else none
  | _ => none

/-- Non-monotonicity of `rotatedSCSpacetimeCausesFailure k` for every `1 ≤ k` (`d = 2k + 1 ≥ 3`):
extending the `LogicalX` fault set on column `0` by the faults on column `1` yields a sum of
`X`-stabilizer rows, which causes no logical failure. -/
theorem not_activeMono_rotatedSCSpacetimeCausesFailure (k : ℕ) (hk : 1 ≤ k) :
    ¬ ∀ E E' : CircuitEvent (RotatedSCSpacetimeGate k) (fun rg ↦ CircuitGateFault rg.kind),
      rotatedSCSpacetimeCausesFailure k E → E.activeGates ⊆ E'.activeGates →
        rotatedSCSpacetimeCausesFailure k E' := by
  let assignX : (rg : RotatedSCSpacetimeGate k) → Option (CircuitGateFault rg.kind)
    | (r, .xBdyCnot (.inl j) s) =>
      if r.1 = 0 ∧ j.1 = 0 ∧ s.1 = 0 then some ⟨(.I, .X), by decide⟩ else none
    | (r, .xPlaqCnot (.inr (_, j)) s) =>
      if r.1 = 0 ∧ j.1 = 0 ∧ (s.1 = 0 ∨ s.1 = 2) then some ⟨(.I, .X), by decide⟩ else none
    | _ => none
  let E := optionToCircuitEvent assignX
  let E' := optionToCircuitEvent (canonicalStabXZAssign k)
  have hsub : E.activeGates ⊆ E'.activeGates := by
    intro rg hrg
    rw [mem_activeGates] at hrg ⊢
    obtain ⟨f, hf⟩ := hrg
    rw [mem_optionToCircuitEvent] at hf
    rcases rg with ⟨r, g⟩
    cases g with
    | xBdyCnot idx s =>
      rcases idx with j | j
      · dsimp only [assignX] at hf; split_ifs at hf with hc
        refine ⟨⟨(.I, .X), by decide⟩, (mem_optionToCircuitEvent _ _).mpr ?_⟩
        simp [canonicalStabXZAssign, hc.1, hc.2.1, hc.2.2]
      · simp [assignX] at hf
    | xPlaqCnot idx s =>
      rcases idx with ⟨i, j⟩ | ⟨i, j⟩
      · simp [assignX] at hf
      · dsimp only [assignX] at hf; split_ifs at hf with hc
        refine ⟨⟨(.I, .X), by decide⟩, (mem_optionToCircuitEvent _ _).mpr ?_⟩
        simp [canonicalStabXZAssign, hc.1, hc.2.1]
    | xPlaqPrep _ | xPlaqMeas _ | xBdyPrep _ | xBdyMeas _
    | zPlaqPrep _ | zPlaqCnot _ _ | zPlaqMeas _ | zBdyPrep _ | zBdyCnot _ _ | zBdyMeas _ =>
      simp [assignX] at hf
  have hEX_eq : roundDataXK E = roundDataXK (canonicalLogicalXZEvent k hk) := by
    funext r
    dsimp only [E]
    rw [roundDataXK, roundDataXK,
      sum_filter_round_optionToCircuitEvent (h := fun rg f ↦ (propagateRotatedSCFault rg.2 f).1),
      canonicalLogicalXZEvent,
      sum_filter_round_optionToCircuitEvent (h := fun rg f ↦ (propagateRotatedSCFault rg.2 f).1)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    cases g with
    | xBdyCnot idx s => rcases idx with j | j <;> simp [assignX, canonicalLogicalXZAssign]
    | xPlaqCnot idx s =>
      rcases idx with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [assignX, canonicalLogicalXZAssign]
    | zPlaqCnot idx s =>
      rcases idx with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [assignX, canonicalLogicalXZAssign]
      split_ifs <;> simp [propagateRotatedSCFault, propagateZCheckCnotGen_fst_ZI]
    | zBdyCnot idx s =>
      rcases idx with i | i <;> simp [assignX, canonicalLogicalXZAssign]
      split_ifs <;> simp [propagateRotatedSCFault, propagateZCheckCnotGen_fst_ZI]
    | _ => simp [assignX, canonicalLogicalXZAssign]
  have hmZ_eq : roundMeasZK E = roundMeasZK (canonicalLogicalXZEvent k hk) := by
    funext r
    dsimp only [E]
    rw [roundMeasZK, roundMeasZK,
      sum_filter_round_optionToCircuitEvent
        (h := fun rg f ↦ (propagateRotatedSCMeasFault rg.2 f).2),
      canonicalLogicalXZEvent,
      sum_filter_round_optionToCircuitEvent
        (h := fun rg f ↦ (propagateRotatedSCMeasFault rg.2 f).2)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    cases g with
    | xBdyCnot idx s => rcases idx with j | j <;> simp [assignX, canonicalLogicalXZAssign]
    | xPlaqCnot idx s =>
      rcases idx with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [assignX, canonicalLogicalXZAssign]
    | zPlaqCnot idx s =>
      rcases idx with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [assignX, canonicalLogicalXZAssign]
      split_ifs <;> simp [propagateRotatedSCMeasFault, SinglePauli.xBit]
    | zBdyCnot idx s =>
      rcases idx with i | i <;> simp [assignX, canonicalLogicalXZAssign]
      split_ifs <;> simp [propagateRotatedSCMeasFault, SinglePauli.xBit]
    | _ => simp [assignX, canonicalLogicalXZAssign]
  have hfailE : rotatedSCSpacetimeCausesFailure k E := by
    obtain ⟨CX, hCX, cX, hcX, hnotX⟩ := (canonicalLogicalXZEvent_fails_both k hk).1
    have hsynE : spacetimeXSyndromeK E = spacetimeXSyndromeK (canonicalLogicalXZEvent k hk) := by
      funext r c
      simp [spacetimeXSyndromeK, cumDataXK, hEX_eq, hmZ_eq,
        roundMeasZK_canonicalLogicalXZEvent]
    have hfE : firstDRoundsDataXK E = firstDRoundsDataXK (canonicalLogicalXZEvent k hk) := by
      simp [firstDRoundsDataXK, hEX_eq]
    exact Or.inl ⟨CX, ⟨hsynE ▸ hCX.1, fun C' hC' ↦ hCX.2 C' (hsynE ▸ hC')⟩,
      cX, hfE ▸ hcX, hfE ▸ hnotX⟩
  have hE'_data : ∀ r, roundDataXK E' r = if r.1 = 0 then
      ((rotatedSurfaceCodeHX k).row (.inr (.inr (.inl ⟨0, hk⟩))) +
        ∑ i : Fin k, (rotatedSurfaceCodeHX k).row (.inr (.inl (i, ⟨0, hk⟩)))) else 0 := by
    intro r
    dsimp only [E']
    rw [roundDataXK, sum_filter_round_optionToCircuitEvent
      (h := fun rg f ↦ (propagateRotatedSCFault rg.2 f).1)]
    by_cases hr : r.1 = 0
    · simp only [hr, ↓reduceIte]
      funext q
      have hsplit : (∑ g : RotatedSCRoundGate k,
          match canonicalStabXZAssign k (r, g) with
          | none => (0 : Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2)
          | some f => (propagateRotatedSCFault g f).1) q =
          ∑ g : RotatedSCRoundGate k,
            (match canonicalStabXZAssign k (r, g) with
            | none => (0 : Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2)
            | some f => (propagateRotatedSCFault g f).1) q := by
        simp [Finset.sum_apply]
      rw [hsplit]
      let fsum : RotatedSCRoundGate k → ZMod 2 := fun g ↦
        (match canonicalStabXZAssign k (r, g) with
        | none => (0 : Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2)
        | some f => (propagateRotatedSCFault g f).1) q
      let S : Finset (RotatedSCRoundGate k) :=
        Finset.univ.image (fun s : Fin 2 ↦ RotatedSCRoundGate.xBdyCnot (.inl ⟨0, hk⟩) s) ∪
          Finset.univ.image (fun p : Fin k × Fin 4 ↦
            RotatedSCRoundGate.xPlaqCnot (.inr (p.1, ⟨0, hk⟩)) p.2)
      have hS_sub : ∀ g ∈ Finset.univ, g ∉ S → fsum g = 0 := by
        intro g _ hgS
        cases g with
        | xBdyCnot idx s =>
          rcases idx with j | j
          · by_cases hj : j.1 = 0
            · have hj' : j = ⟨0, hk⟩ := Fin.ext hj
              subst hj'; exact absurd (by simp [S]) hgS
            · simp [fsum, canonicalStabXZAssign, hj]
          · simp [fsum, canonicalStabXZAssign]
        | xPlaqCnot idx s =>
          rcases idx with ⟨i, j⟩ | ⟨i, j⟩
          · simp [fsum, canonicalStabXZAssign]
          · by_cases hj : j.1 = 0
            · have hj' : j = ⟨0, hk⟩ := Fin.ext hj
              subst hj'; exact absurd (by simp [S]) hgS
            · simp [fsum, canonicalStabXZAssign, hj]
        | _ => simp [fsum, canonicalStabXZAssign]
      have hdisj : Disjoint
          (Finset.univ.image fun s : Fin 2 ↦ RotatedSCRoundGate.xBdyCnot (.inl ⟨0, hk⟩) s)
          (Finset.univ.image fun p : Fin k × Fin 4 ↦
            RotatedSCRoundGate.xPlaqCnot (.inr (p.1, ⟨0, hk⟩)) p.2) := by
        rw [Finset.disjoint_left]; rintro _ h₁ h₂
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at h₁ h₂
        obtain ⟨_, h1⟩ := h₁; obtain ⟨_, h2⟩ := h₂; cases h1.trans h2.symm
      have hinjB : Function.Injective
          (fun s : Fin 2 ↦ RotatedSCRoundGate.xBdyCnot (.inl ⟨0, hk⟩) s) := by
        intro s₁ s₂ h; cases h; rfl
      have hinjP : Function.Injective
          (fun p : Fin k × Fin 4 ↦ RotatedSCRoundGate.xPlaqCnot (.inr (p.1, ⟨0, hk⟩)) p.2) := by
        rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ h; cases h; rfl
      rw [← Finset.sum_subset (Finset.subset_univ S) hS_sub, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h ↦ hinjB h),
        Finset.sum_image (fun a _ b _ h ↦ hinjP h), Fintype.sum_prod_type]
      have hq_iff : ∀ a b (ha : a < 2 * k + 1) (hb : b < 2 * k + 1),
          (q = (⟨a, ha⟩, ⟨b, hb⟩)) ↔ (q.1.1 = a ∧ q.2.1 = b) := fun a b ha hb ↦
        ⟨fun h ↦ ⟨congrArg (fun x ↦ x.1.1) h, congrArg (fun x ↦ x.2.1) h⟩,
         fun ⟨ha', hb'⟩ ↦ Prod.ext (Fin.ext ha') (Fin.ext hb')⟩
      have hbdy_sum : ∑ s : Fin 2, fsum (.xBdyCnot (.inl ⟨0, hk⟩) s) =
          (rotatedSurfaceCodeHX k).row (.inr (.inr (.inl ⟨0, hk⟩))) q := by
        rw [Fin.sum_univ_two]
        have hmat : (rotatedSurfaceCodeHX k).row (.inr (.inr (.inl ⟨0, hk⟩))) q =
            rectIndicator k 0 0 (2 * 0) (2 * 0 + 1) q := rfl
        rw [hmat, rectIndicator_apply]
        simp only [fsum, canonicalStabXZAssign, hr, Fin.val_zero, Fin.val_one, true_and,
          or_true, true_or, ↓reduceIte, propagateRotatedSCFault, propagateXCheckCnotGen_fst_IX,
          xBdyScheduleK, mkGrid, List.getElem?_cons_zero, List.getElem?_cons_succ]
        by_cases hcond : 0 ≤ q.1.1 ∧ q.1.1 ≤ 0 ∧ 2 * 0 ≤ q.2.1 ∧ q.2.1 ≤ 2 * 0 + 1
        · simp only [hcond]
          have hq1 : q.1.1 = 0 := by omega
          rcases (by omega : q.2.1 = 0 ∨ q.2.1 = 1) with h2 | h2 <;>
            simp only [hq_iff, hq1, h2] <;> norm_num
        · simp only [hcond]
          have hn0 : q ≠ (⟨0, by omega⟩, ⟨2 * 0, by omega⟩) := fun h ↦ hcond (by
            have ha := congrArg (fun x ↦ x.1.1) h; have hb := congrArg (fun x ↦ x.2.1) h
            dsimp at ha hb; omega)
          have hn1 : q ≠ (⟨0, by omega⟩, ⟨2 * 0 + 1, by omega⟩) := fun h ↦ hcond (by
            have ha := congrArg (fun x ↦ x.1.1) h; have hb := congrArg (fun x ↦ x.2.1) h
            dsimp at ha hb; omega)
          simp only [hn0, hn1, ↓reduceIte, add_zero]
      have hplaq_sum : ∀ i : Fin k, ∑ s : Fin 4, fsum (.xPlaqCnot (.inr (i, ⟨0, hk⟩)) s) =
          (rotatedSurfaceCodeHX k).row (.inr (.inl (i, ⟨0, hk⟩))) q := fun i ↦ by
        rw [Fin.sum_univ_four]
        have hmat : (rotatedSurfaceCodeHX k).row (.inr (.inl (i, ⟨0, hk⟩))) q =
            rectIndicator k (2 * i.1 + 1) (2 * i.1 + 2) (2 * 0) (2 * 0 + 1) q := rfl
        rw [hmat, rectIndicator_apply]
        have h3 : (3 : Fin 4).1 = 3 := rfl
        have h20 : 2 * 0 = 0 := rfl
        have h21 : 2 * 0 + 1 = 1 := rfl
        simp only [fsum, canonicalStabXZAssign, hr, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
          h20, h21, and_self, ↓reduceIte, propagateRotatedSCFault, propagateXCheckCnotGen_fst_IX,
          xPlaqScheduleK, mkGrid, List.getElem?_cons_zero, List.getElem?_cons_succ]
        by_cases hcond : 2 * i.1 + 1 ≤ q.1.1 ∧ q.1.1 ≤ 2 * i.1 + 2 ∧ 0 ≤ q.2.1 ∧ q.2.1 ≤ 1
        · simp only [hcond]
          rcases (by omega : q.1.1 = 2 * i.1 + 1 ∨ q.1.1 = 2 * i.1 + 2) with h1 | h1 <;>
            rcases (by omega : q.2.1 = 0 ∨ q.2.1 = 1) with h2 | h2 <;>
            simp [hq_iff, h1, h2]
        · simp only [hcond]
          have hn_aux : ∀ a b (ha : a < 2 * k + 1) (hb : b < 2 * k + 1),
              (2 * i.1 + 1 ≤ a ∧ a ≤ 2 * i.1 + 2 ∧ b ≤ 1) → q ≠ (⟨a, ha⟩, ⟨b, hb⟩) :=
            fun a b ha hb hab h ↦ hcond (by
              obtain ⟨rfl, rfl⟩ := (hq_iff a b ha hb).mp h; omega)
          have hn1 := hn_aux (2 * i.1 + 1) 0 (by omega) (by omega) (by omega)
          have hn2 := hn_aux (2 * i.1 + 1) 1 (by omega) (by omega) (by omega)
          have hn3 := hn_aux (2 * i.1 + 2) 0 (by omega) (by omega) (by omega)
          have hn4 := hn_aux (2 * i.1 + 2) 1 (by omega) (by omega) (by omega)
          simp only [hn1, hn2, hn3, hn4, ↓reduceIte, add_zero]
      rw [hbdy_sum, Finset.sum_congr rfl (fun i _ ↦ hplaq_sum i)]
      simp [Finset.sum_apply]
    · simp only [hr, ↓reduceIte]
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      cases g with
      | xBdyCnot idx _ => rcases idx with _ | _ <;> simp [canonicalStabXZAssign, hr]
      | xPlaqCnot idx _ => rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [canonicalStabXZAssign, hr]
      | _ => simp [canonicalStabXZAssign]
  have hE'_Z0 : ∀ r, roundDataZK E' r = 0 := fun r ↦ by
    dsimp only [E']; rw [roundDataZK, sum_filter_round_optionToCircuitEvent
      (h := fun rg f ↦ (propagateRotatedSCFault rg.2 f).2)]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    cases g with
    | xBdyCnot idx _ =>
      rcases idx with _ | _ <;> simp [canonicalStabXZAssign]
      split_ifs <;> simp [propagateRotatedSCFault, propagateXCheckCnotGen_snd_IX]
    | xPlaqCnot idx _ =>
      rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [canonicalStabXZAssign]
      split_ifs <;> simp [propagateRotatedSCFault, propagateXCheckCnotGen_snd_IX]
    | _ => simp [canonicalStabXZAssign]
  have hE'_mX0 : ∀ r, roundMeasXK E' r = 0 := fun r ↦ by
    dsimp only [E']; rw [roundMeasXK, sum_filter_round_optionToCircuitEvent
      (h := fun rg f ↦ (propagateRotatedSCMeasFault rg.2 f).1)]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    cases g with
    | xBdyCnot idx _ =>
      rcases idx with _ | _ <;> simp [canonicalStabXZAssign]
      split_ifs <;> simp [propagateRotatedSCMeasFault, SinglePauli.zBit]
    | xPlaqCnot idx _ =>
      rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [canonicalStabXZAssign]
      split_ifs <;> simp [propagateRotatedSCMeasFault, SinglePauli.zBit]
    | _ => simp [canonicalStabXZAssign]
  have hE'_mZ0 : ∀ r, roundMeasZK E' r = 0 := fun r ↦ by
    dsimp only [E']; rw [roundMeasZK, sum_filter_round_optionToCircuitEvent
      (h := fun rg f ↦ (propagateRotatedSCMeasFault rg.2 f).2)]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    cases g with
    | xBdyCnot idx _ =>
      rcases idx with _ | _ <;> simp [canonicalStabXZAssign]
      split_ifs <;> simp [propagateRotatedSCMeasFault]
    | xPlaqCnot idx _ =>
      rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [canonicalStabXZAssign]
      split_ifs <;> simp [propagateRotatedSCMeasFault]
    | _ => simp [canonicalStabXZAssign]
  have hstab : (rotatedSurfaceCodeHX k).row (.inr (.inr (.inl ⟨0, hk⟩))) +
      ∑ i : Fin k, (rotatedSurfaceCodeHX k).row (.inr (.inl (i, ⟨0, hk⟩))) ∈
      (rotatedSurfaceCode k).xStabilizerCode :=
    (rotatedSurfaceCode k).xStabilizerCode.add_mem
      ((rotatedSurfaceCodeHX k).row_mem_generatedBy _)
      (Submodule.sum_mem _ fun i _ ↦ (rotatedSurfaceCodeHX k).row_mem_generatedBy _)
  have hnot_fail : ¬ rotatedSCSpacetimeCausesFailure k E' := by
    let r₀ : Fin (syndromeExtractionRounds (2 * k + 1)) :=
      ⟨0, by rw [syndromeExtractionRounds_def]; omega⟩
    have hfX' : firstDRoundsDataXK E' =
        (rotatedSurfaceCodeHX k).row (.inr (.inr (.inl ⟨0, hk⟩))) +
          ∑ i : Fin k, (rotatedSurfaceCodeHX k).row (.inr (.inl (i, ⟨0, hk⟩))) := by
      rw [firstDRoundsDataXK, Finset.sum_eq_single r₀]
      · simp [hE'_data, r₀]
      · intro r _ hr; rw [hE'_data]; have hne : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, by simp [r₀]⟩) h
    have hfZ' : firstDRoundsDataZK E' = 0 := by simp [firstDRoundsDataZK, hE'_Z0]
    have hsynX' : spacetimeXSyndromeK E' = 0 := by
      funext r c
      rw [spacetimeXSyndromeK, Pi.add_apply, hE'_mZ0, Pi.zero_apply, add_zero, cumDataXK]
      have hcum : ∑ r' ∈ Finset.univ.filter (fun r' ↦ r' ≤ r), roundDataXK E' r' =
          firstDRoundsDataXK E' := by
        rw [hfX', Finset.sum_eq_single r₀]
        · simp [hE'_data, r₀]
        · intro r' _ hr'; rw [hE'_data]; have hne : r'.1 ≠ 0 := fun h ↦ hr' (Fin.ext h); simp [hne]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, Nat.zero_le r.1⟩) h
      rw [hcum, hfX']
      exact congrFun ((CSSCode.mem_xNormalizerCode_iff _ _).mp
        ((rotatedSurfaceCode_commutes k).xStabilizerCode_le_xNormalizerCode hstab)) c
    have hsynZ' : spacetimeZSyndromeK E' = 0 := by
      funext r c; simp [spacetimeZSyndromeK, cumDataZK, hE'_Z0, hE'_mX0,
        CSSCode.zSyndrome, Matrix.mulVec_zero]
    rintro (⟨CX, hCX, cX, hcX, hnotX⟩ | ⟨CZ, hCZ, cZ, hcZ, hnotZ⟩)
    · have heq : spacetimeXSyndromeK (k := k) emptyCircuitEvent = spacetimeXSyndromeK E' := by
        rw [hsynX']; funext r c; simp [spacetimeXSyndromeK, cumDataXK, roundDataXK, roundMeasZK,
          CSSCode.xSyndrome, Matrix.mulVec_zero]
      have hemp : CX = emptyCircuitEvent := by
        ext x
        simp [Finset.card_eq_zero.mp (Nat.le_zero.mp (by simpa using hCX.2 emptyCircuitEvent heq))]
      have hfCX0 : firstDRoundsDataXK CX = 0 := by
        rw [hemp]; simp [firstDRoundsDataXK, roundDataXK]
      rw [hfCX0, add_zero, hfX'] at hcX hnotX
      have hno0 := not_causesLogicalFailure_rotatedSurfaceCode_zero k
      rw [← causesLogicalFailure_add_stabilizer (rotatedSurfaceCode_commutes k) hstab
        (rotatedSurfaceCode k).zStabilizerCode.zero_mem, zero_add] at hno0
      exact hno0 (Or.inl ⟨cX, hcX, hnotX⟩)
    · have heq : spacetimeZSyndromeK (k := k) emptyCircuitEvent = spacetimeZSyndromeK E' := by
        rw [hsynZ']; funext r c; simp [spacetimeZSyndromeK, cumDataZK, roundDataZK, roundMeasXK,
          CSSCode.zSyndrome, Matrix.mulVec_zero]
      have hemp : CZ = emptyCircuitEvent := by
        ext x
        simp [Finset.card_eq_zero.mp (Nat.le_zero.mp (by simpa using hCZ.2 emptyCircuitEvent heq))]
      have hfCZ0 : firstDRoundsDataZK CZ = 0 := by
        rw [hemp]; simp [firstDRoundsDataZK, roundDataZK]
      rw [hfCZ0, add_zero, hfZ'] at hcZ hnotZ
      exact not_causesLogicalFailure_rotatedSurfaceCode_zero k (Or.inr ⟨cZ, hcZ, hnotZ⟩)
  intro hmono
  exact hnot_fail (hmono E E' hfailE hsub)

end GeneralRotatedSCCircuit
attribute [nolint defsWithUnderscore] RotatedSCCheck instDecidableEqRotatedSCRoundGate
  instDecidableEqRotatedSCRoundGate.decEq instFintypeRotatedSCRoundGate RotatedSCRoundGate.kind
  RotatedSCSpacetimeGate RotatedSCSpacetimeGate.kind plaqCheckIdx propagateXCheckPrepGen
  propagateXCheckCnotGen propagateZCheckPrepGen propagateZCheckCnotGen
  propagateRotatedSCMeasFault canonicalLogicalXZAssign canonicalLogicalXZEvent
end Papers.arxiv_2509_13678
