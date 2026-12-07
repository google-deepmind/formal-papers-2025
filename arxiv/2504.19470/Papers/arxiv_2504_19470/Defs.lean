module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2504_19470.DefsCore

/-!
# Core Definitions for Non-Standard Oracles and Bounded-Error Complexity Classes

This module re-exports `DefsCore` and formalizes `OracleQBF`, quantum Turing machines, classical
oracle space/time machines, and bounded-error complexity classes from Sections 2–5 of Agarwal and
Kundu, *Non-Standard Oracles for Bounded-Error Complexity Classes* (`arXiv:2504.19470`).

## Main definitions

* `Papers.arxiv_2504_19470.TQBF`, `OracleQBF`, `OracleTQBF`: Definition 2.1 (`TQBF`) recalled
  from `Cslib.Complexity.TQBF` and its relativized version with oracle atoms.
* `Papers.arxiv_2504_19470.OracleQTM`, `PromiseBQPSPACEWithOracle`: Definitions 2.2 and 2.3
  (quantum Turing machines with intermediate measurements and `BQPSPACE`).
* `Papers.arxiv_2504_19470.PromisePQPWithOracle`, `PromiseQMAWithOracle`: Definitions 2.4 and 2.5
  (`PQP` and `QMA`).
* `Papers.arxiv_2504_19470.PromiseQCSigmaWithOracle`, `PromiseQCPiWithOracle`,
  `PromiseQCPHWithOracle`, `PromisePolyQCSigmaWithOracle`, `PromisePolyQCPiWithOracle`,
  `PromisePolyQCPHWithOracle`: Definitions 2.6–2.11 (`QCPH` and `polyQCPH`).
* `Papers.arxiv_2504_19470.OracleSpaceMachine`, `OracleTimeMachine`,
  `PromisePSPACEWithOracle`, `PromisePolyPHWithOracle`: classical relativized `PSPACE^O` and
  `polyPH^O`.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Complexity Matrix Finset Turing.MultiTapeTM

/-! ### Definition 2.1: TQBF and Relativized Oracle TQBF -/

/-- **Definition 2.1 (`TQBF`)**: True Quantified Boolean Formulas, recalled from `Cslib`. -/
abbrev TQBF := Cslib.Complexity.TQBF

/-- Quantified Boolean formulas augmented with classical oracle atoms over variable tuples. -/
inductive OracleQBF where
  | var (i : ℕ)
  | top
  | bot
  | not (φ : OracleQBF)
  | and (φ ψ : OracleQBF)
  | or (φ ψ : OracleQBF)
  | ex (i : ℕ) (φ : OracleQBF)
  | all (i : ℕ) (φ : OracleQBF)
  | oracle (vars : List ℕ)
  deriving DecidableEq

/-- Evaluate an `OracleQBF` under a classical oracle `O` and variable assignment `ρ`. -/
@[expose] def evalOracleQBF (O : ClassicalOracle) : (ℕ → Bool) → OracleQBF → Bool
  | ρ, .var i => ρ i
  | _, .top => true
  | _, .bot => false
  | ρ, .not φ => !(evalOracleQBF O ρ φ)
  | ρ, .and φ ψ => evalOracleQBF O ρ φ && evalOracleQBF O ρ ψ
  | ρ, .or φ ψ => evalOracleQBF O ρ φ || evalOracleQBF O ρ ψ
  | ρ, .ex i φ =>
    evalOracleQBF O (Function.update ρ i false) φ ||
      evalOracleQBF O (Function.update ρ i true) φ
  | ρ, .all i φ =>
    evalOracleQBF O (Function.update ρ i false) φ &&
      evalOracleQBF O (Function.update ρ i true) φ
  | ρ, .oracle vars => O (vars.map ρ)

theorem evalOracleQBF_var (O : ClassicalOracle) (ρ : ℕ → Bool) (i : ℕ) :
    evalOracleQBF O ρ (.var i) = ρ i := rfl

theorem evalOracleQBF_top (O : ClassicalOracle) (ρ : ℕ → Bool) :
    evalOracleQBF O ρ .top = true := rfl

theorem evalOracleQBF_bot (O : ClassicalOracle) (ρ : ℕ → Bool) :
    evalOracleQBF O ρ .bot = false := rfl

theorem evalOracleQBF_not (O : ClassicalOracle) (ρ : ℕ → Bool) (φ : OracleQBF) :
    evalOracleQBF O ρ (.not φ) = !(evalOracleQBF O ρ φ) := rfl

theorem evalOracleQBF_and (O : ClassicalOracle) (ρ : ℕ → Bool) (φ ψ : OracleQBF) :
    evalOracleQBF O ρ (.and φ ψ) = (evalOracleQBF O ρ φ && evalOracleQBF O ρ ψ) := rfl

theorem evalOracleQBF_or (O : ClassicalOracle) (ρ : ℕ → Bool) (φ ψ : OracleQBF) :
    evalOracleQBF O ρ (.or φ ψ) = (evalOracleQBF O ρ φ || evalOracleQBF O ρ ψ) := rfl

theorem evalOracleQBF_ex (O : ClassicalOracle) (ρ : ℕ → Bool) (i : ℕ) (φ : OracleQBF) :
    evalOracleQBF O ρ (.ex i φ) =
      (evalOracleQBF O (Function.update ρ i false) φ ||
        evalOracleQBF O (Function.update ρ i true) φ) := rfl

theorem evalOracleQBF_all (O : ClassicalOracle) (ρ : ℕ → Bool) (i : ℕ) (φ : OracleQBF) :
    evalOracleQBF O ρ (.all i φ) =
      (evalOracleQBF O (Function.update ρ i false) φ &&
        evalOracleQBF O (Function.update ρ i true) φ) := rfl

theorem evalOracleQBF_oracle (O : ClassicalOracle) (ρ : ℕ → Bool) (vars : List ℕ) :
    evalOracleQBF O ρ (.oracle vars) = O (vars.map ρ) := rfl

/-- Relativized `TQBF^O`: closed oracle-QBF formulas evaluating to `true` under oracle `O`. -/
@[expose] def OracleTQBF (O : ClassicalOracle) : Set OracleQBF :=
  {φ | evalOracleQBF O (fun _ => false) φ = true}

/-! ### Definitions 2.2 and 2.3: Quantum Turing Machines and `BQPSPACE` -/

/-- Single step of a quantum Turing machine's classical controller: apply a quantum/oracle gate,
measure a single qubit in the computational basis and branch classically, or halt. -/
inductive QTMOperation where
  | applyGate (g : UnitaryOracleGateCode) (nextMem : List Bool)
  | measure (wire : ℕ) (nextFalse nextTrue : List Bool)
  | halt (accept : Bool)
  deriving DecidableEq

/-- Binary encoding of `QTMOperation`. -/
@[expose] def encQTMOperation : QTMOperation ↪ List Bool :=
  encOfEquiv
    { toFun := fun
        | .applyGate g mem => Sum.inl (g, mem)
        | .measure w m0 m1 => Sum.inr (Sum.inl (w, m0, m1))
        | .halt b => Sum.inr (Sum.inr b)
      invFun := fun
        | Sum.inl (g, mem) => .applyGate g mem
        | Sum.inr (Sum.inl (w, m0, m1)) => .measure w m0 m1
        | Sum.inr (Sum.inr b) => .halt b
      left_inv := fun op => by cases op <;> rfl
      right_inv := fun s => by rcases s with ⟨_, _⟩ | ⟨⟨_, _, _⟩ | _⟩ <;> rfl }
    (encSum (encPair encUnitaryOracleGateCode encBits)
      (encSum (encPair encUnary (encPair encBits encBits)) encBool))

/-- Orthogonal projection of an `m`-qubit state onto the computational-basis subspace where qubit
`wire` has value `b`. -/
noncomputable def projWire {m : ℕ} (wire : Fin m) (b : Bool) (ψ : Qubits m) : Qubits m :=
  WithLp.toLp 2 fun x => if x wire = b then ψ.ofLp x else 0

theorem projWire_apply {m : ℕ} (wire : Fin m) (b : Bool) (ψ : Qubits m) (x : Fin m → Bool) :
    (projWire wire b ψ).ofLp x = if x wire = b then ψ.ofLp x else 0 := by
  unfold projWire; rfl

theorem projWire_smul {m : ℕ} (wire : Fin m) (b : Bool) (c : ℂ) (ψ : Qubits m) :
    projWire wire b (c • ψ) = c • projWire wire b ψ := by
  ext x
  simp only [projWire_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem norm_sq_projWire_add {m : ℕ} (wire : Fin m) (ψ : Qubits m) :
    ‖projWire wire false ψ‖ ^ 2 + ‖projWire wire true ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [projWire_apply]
  cases x wire <;> simp

/-- **Definition 2.2**: A Quantum Turing Machine (QTM) with classical work tape, quantum work tape
initialized to `|0…0⟩`, elementary/oracle unitary operations, and single-qubit measurements. Total
space is `classicalSpace n + quantumSpace n`, polynomially bounded in `n`. -/
structure OracleQTM where
  /-- Classical work-tape bit bound as a function of input length. -/
  classicalSpace : ℕ → ℕ
  /-- Number of quantum work-tape qubits as a function of input length. -/
  quantumSpace : ℕ → ℕ
  /-- Initial classical work-tape contents for input `x`. -/
  initMem : List Bool → List Bool
  /-- Classical transition function reading input `x` and current classical memory. -/
  step : List Bool × List Bool → QTMOperation
  /-- Polynomial exponent `p(n)` bounding the step budget by `2^{p(n)}`. -/
  timeBoundExp : Polynomial ℕ
  computableInPolyTime_classicalSpace : ComputableInPolyTime classicalSpace encUnary encUnary
  computableInPolyTime_quantumSpace : ComputableInPolyTime quantumSpace encUnary encUnary
  computableInPolyTime_initMem : ComputableInPolyTime initMem encBits encBits
  computableInPolyTime_step : ComputableInPolyTime step (encPair encBits encBits) encQTMOperation
  polyClassicalSpace : ∃ p : Polynomial ℕ, ∀ n, classicalSpace n ≤ p.eval n
  polyQuantumSpace : ∃ p : Polynomial ℕ, ∀ n, quantumSpace n ≤ p.eval n
  initMem_len : ∀ x, (initMem x).length ≤ classicalSpace x.length
  step_wf : ∀ x mem, mem.length ≤ classicalSpace x.length →
    match step (x, mem) with
    | .applyGate g nextMem =>
      g.WellFormed (quantumSpace x.length) ∧ nextMem.length ≤ classicalSpace x.length
    | .measure wire nextFalse nextTrue =>
      wire < quantumSpace x.length ∧
        nextFalse.length ≤ classicalSpace x.length ∧
        nextTrue.length ≤ classicalSpace x.length
    | .halt _ => True

namespace OracleQTM

/-- Apply a single unitary oracle gate code to an `m`-qubit state (identity if malformed). -/
@[expose] noncomputable def evalGate {m : ℕ} (U : QuantumOracle) (g : UnitaryOracleGateCode)
    (ψ : Qubits m) : Qubits m :=
  match g.toPlacedGate? m U with
  | some p => p.eval ψ
  | none => ψ

theorem evalGate_eq {m : ℕ} (U : QuantumOracle) (g : UnitaryOracleGateCode) (ψ : Qubits m) :
    evalGate U g ψ = match g.toPlacedGate? m U with | some p => p.eval ψ | none => ψ := rfl

theorem evalGate_of_some {m : ℕ} (U : QuantumOracle) (g : UnitaryOracleGateCode)
    {p : PlacedGate m} (hp : g.toPlacedGate? m U = some p) (ψ : Qubits m) :
    evalGate U g ψ = p.eval ψ := by
  simp [evalGate, hp]

theorem evalGate_of_none {m : ℕ} (U : QuantumOracle) (g : UnitaryOracleGateCode)
    (hp : g.toPlacedGate? m U = none) (ψ : Qubits m) :
    evalGate U g ψ = ψ := by
  simp [evalGate, hp]

theorem norm_evalGate {m : ℕ} (U : QuantumOracle) (g : UnitaryOracleGateCode) (ψ : Qubits m) :
    ‖evalGate U g ψ‖ = ‖ψ‖ := by
  unfold evalGate
  cases g.toPlacedGate? m U with
  | none => rfl
  | some p => exact p.eval.norm_map ψ

theorem evalGate_smul {m : ℕ} (U : QuantumOracle) (g : UnitaryOracleGateCode)
    (c : ℂ) (ψ : Qubits m) : evalGate U g (c • ψ) = c • evalGate U g ψ := by
  unfold evalGate
  cases g.toPlacedGate? m U with
  | none => rfl
  | some p => exact map_smul p.eval c ψ

/-- Exact recursive acceptance probability from an unnormalized quantum branch state `ψ`
(whose squared norm `‖ψ‖²` records the branch weight) over `fuel` steps. -/
@[expose] noncomputable def evalProb (M : OracleQTM) (U : QuantumOracle) (x : List Bool) :
    ℕ → List Bool → Qubits (M.quantumSpace x.length) → ℝ
  | 0, _, _ => 0
  | fuel + 1, mem, ψ =>
    match M.step (x, mem) with
    | .halt b => if b then ‖ψ‖ ^ 2 else 0
    | .applyGate g nextMem => evalProb M U x fuel nextMem (evalGate U g ψ)
    | .measure wire nextFalse nextTrue =>
      if h : wire < M.quantumSpace x.length then
        evalProb M U x fuel nextFalse (projWire ⟨wire, h⟩ false ψ) +
          evalProb M U x fuel nextTrue (projWire ⟨wire, h⟩ true ψ)
      else 0

theorem evalProb_zero (M : OracleQTM) (U : QuantumOracle) (x : List Bool) (mem : List Bool)
    (ψ : Qubits (M.quantumSpace x.length)) :
    M.evalProb U x 0 mem ψ = 0 := rfl

theorem evalProb_succ (M : OracleQTM) (U : QuantumOracle) (x : List Bool) (fuel : ℕ)
    (mem : List Bool) (ψ : Qubits (M.quantumSpace x.length)) :
    M.evalProb U x (fuel + 1) mem ψ =
      match M.step (x, mem) with
      | .halt b => if b then ‖ψ‖ ^ 2 else 0
      | .applyGate g nextMem => M.evalProb U x fuel nextMem (evalGate U g ψ)
      | .measure wire nextFalse nextTrue =>
        if h : wire < M.quantumSpace x.length then
          M.evalProb U x fuel nextFalse (projWire ⟨wire, h⟩ false ψ) +
            M.evalProb U x fuel nextTrue (projWire ⟨wire, h⟩ true ψ)
        else 0 := rfl

theorem evalProb_nonneg (M : OracleQTM) (U : QuantumOracle) (x : List Bool) :
    ∀ fuel mem ψ, 0 ≤ M.evalProb U x fuel mem ψ := by
  intro fuel
  induction fuel with
  | zero => intro _ _; exact le_rfl
  | succ fuel ih =>
    intro mem ψ
    unfold evalProb
    cases M.step (x, mem) with
    | halt b => dsimp only; cases b <;> positivity
    | applyGate g nextMem => dsimp only; exact ih nextMem _
    | measure wire nextFalse nextTrue =>
      dsimp only
      split_ifs with h
      · exact add_nonneg (ih nextFalse _) (ih nextTrue _)
      · exact le_rfl

theorem evalProb_le_norm_sq (M : OracleQTM) (U : QuantumOracle) (x : List Bool) :
    ∀ fuel mem ψ, M.evalProb U x fuel mem ψ ≤ ‖ψ‖ ^ 2
  | 0, _, _ => by simp [evalProb]
  | fuel + 1, mem, ψ => by
    unfold evalProb
    cases M.step (x, mem) with
    | halt b => dsimp only; cases b <;> simp
    | applyGate g nextMem =>
      dsimp only
      calc M.evalProb U x fuel nextMem (evalGate U g ψ)
          ≤ ‖evalGate U g ψ‖ ^ 2 := evalProb_le_norm_sq M U x fuel nextMem _
        _ = ‖ψ‖ ^ 2 := by rw [norm_evalGate]
    | measure wire nextFalse nextTrue =>
      dsimp only
      split_ifs with h
      · calc M.evalProb U x fuel nextFalse (projWire ⟨wire, h⟩ false ψ) +
              M.evalProb U x fuel nextTrue (projWire ⟨wire, h⟩ true ψ)
            ≤ ‖projWire ⟨wire, h⟩ false ψ‖ ^ 2 + ‖projWire ⟨wire, h⟩ true ψ‖ ^ 2 :=
              add_le_add (evalProb_le_norm_sq M U x fuel _ _) (evalProb_le_norm_sq M U x fuel _ _)
          _ = ‖ψ‖ ^ 2 := norm_sq_projWire_add ⟨wire, h⟩ ψ
      · positivity

theorem evalProb_smul (M : OracleQTM) (U : QuantumOracle) (x : List Bool) :
    ∀ fuel mem (c : ℂ) ψ,
      M.evalProb U x fuel mem (c • ψ) = ‖c‖ ^ 2 * M.evalProb U x fuel mem ψ := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; simp [evalProb]
  | succ fuel ih =>
    intro mem c ψ
    unfold evalProb
    cases M.step (x, mem) with
    | halt b =>
      dsimp only
      cases b
      · simp
      · simp [norm_smul, mul_pow]
    | applyGate g nextMem =>
      dsimp only
      rw [evalGate_smul, ih nextMem c]
    | measure wire nextFalse nextTrue =>
      dsimp only
      split_ifs with h
      · rw [projWire_smul, projWire_smul, ih, ih, mul_add]
      · simp

/-- Acceptance probability of a QTM `M` on input `x` with oracle `U`, starting with the quantum
tape in `|0…0⟩`. -/
@[expose] noncomputable def acceptProb (M : OracleQTM) (U : QuantumOracle) (x : List Bool) : ℝ :=
  M.evalProb U x (2 ^ (M.timeBoundExp.eval x.length)) (M.initMem x) (ket fun _ => false)

theorem acceptProb_nonneg (M : OracleQTM) (U : QuantumOracle) (x : List Bool) :
    0 ≤ M.acceptProb U x :=
  M.evalProb_nonneg U x _ _ _

theorem acceptProb_le_one (M : OracleQTM) (U : QuantumOracle) (x : List Bool) :
    M.acceptProb U x ≤ 1 := by
  unfold acceptProb
  have h := M.evalProb_le_norm_sq U x (2 ^ (M.timeBoundExp.eval x.length))
    (M.initMem x) (ket fun _ => false)
  simpa [norm_ket] using h

end OracleQTM

/-- **Definition 2.3 (`BQPSPACE^U`)**: Promise problems decided with bounded error `(2/3, 1/3)` by
a polynomial-space QTM with access to quantum oracle `U`. -/
@[expose] def PromiseBQPSPACEWithOracle (U : QuantumOracle) : Set (PromiseProblem (List Bool)) :=
  {L | ∃ M : OracleQTM,
    (∀ x ∈ L.yes, (2 : ℝ) / 3 ≤ M.acceptProb U x) ∧
    (∀ x ∈ L.no, M.acceptProb U x ≤ 1 / 3)}

/-- Unrelativized `BQPSPACE` on promise problems. -/
@[expose] noncomputable def PromiseBQPSPACE : Set (PromiseProblem (List Bool)) :=
  PromiseBQPSPACEWithOracle idQuantumOracle

/-! ### Definitions 2.4 and 2.5: `PQP` and `QMA` -/

/-- **Definition 2.4 (`PQP^U`)**: Promise problems decided by a polynomial-time uniform quantum
oracle circuit family with acceptance probability `≥ 1/2 + 2^{-q(n)}` on yes-instances and
`≤ 1/2` on no-instances. -/
@[expose] def PromisePQPWithOracle (U : QuantumOracle) : Set (PromiseProblem (List Bool)) :=
  {L | ∃ (q : Polynomial ℕ) (V : UniformUnitaryOracleCircuitFamily),
    (∀ x ∈ L.yes, (1 : ℝ) / 2 + (1 : ℝ) / 2 ^ (q.eval x.length) ≤ V.acceptProb U x) ∧
    (∀ x ∈ L.no, V.acceptProb U x ≤ 1 / 2)}

/-- Unrelativized `PQP` on promise problems. -/
@[expose] noncomputable def PromisePQP : Set (PromiseProblem (List Bool)) :=
  PromisePQPWithOracle idQuantumOracle

/-- **Definition 2.5 (`QMA^U`)**: Promise problems decided with completeness `2/3` and soundness
`1/3` by a polynomial-time uniform quantum verifier family with access to oracle `U`. -/
@[expose] def PromiseQMAWithOracle (U : QuantumOracle) : Set (PromiseProblem (List Bool)) :=
  {L | ∃ V : UniformUnitaryOracleVerifierFamily,
    (∀ x ∈ L.yes, ∃ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 ∧
      (2 : ℝ) / 3 ≤ V.acceptProb U x ψ) ∧
    (∀ x ∈ L.no, ∀ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 →
      V.acceptProb U x ψ ≤ 1 / 3)}

/-- Decision-language `QMA^U` (promise problems of the form `PromiseProblem.ofSet A`). -/
@[expose] def QMAWithOracle (U : QuantumOracle) : Set (Set (List Bool)) :=
  {A | PromiseProblem.ofSet A ∈ PromiseQMAWithOracle U}

/-- Unrelativized `QMA` on promise problems. -/
@[expose] noncomputable def PromiseQMA : Set (PromiseProblem (List Bool)) :=
  PromiseQMAWithOracle idQuantumOracle

theorem PromiseQMA_eq : PromiseQMA = PromiseQMAWithOracle idQuantumOracle := rfl

/-- Unrelativized `QMA` on decision languages. -/
@[expose] noncomputable def QMA : Set (Set (List Bool)) :=
  QMAWithOracle idQuantumOracle

/-! ### Definitions 2.6–2.11: `QCPH` and `polyQCPH` -/

/-- A uniform verifier family accepts a promise problem `L` under `k(n)` alternating classical proof
blocks of length `p(n)`, starting with `∃` if `q = true` and `∀` if `q = false`. -/
@[expose] def IsQuantumAlternatingVerifier (U : QuantumOracle) (q : Bool) (k : ℕ → ℕ)
    (p : Polynomial ℕ) (V : UniformUnitaryOracleVerifierFamily)
    (L : PromiseProblem (List Bool)) : Prop :=
  (∀ n, V.witnessLength n = k n * p.eval n) ∧
  (∀ x ∈ L.yes, Alternation q (List.replicate (k x.length) (p.eval x.length))
    (fun w => (2 : ℝ) / 3 ≤ V.classicalAcceptProb U x w)) ∧
  (∀ x ∈ L.no, Alternation (!q) (List.replicate (k x.length) (p.eval x.length))
    (fun w => V.classicalAcceptProb U x w ≤ 1 / 3))

/-- **Definition 2.6 (`QCΣ_i^U`)**: `i` alternating classical proof blocks starting with `∃`. -/
@[expose] def PromiseQCSigmaWithOracle (U : QuantumOracle) (i : ℕ) :
    Set (PromiseProblem (List Bool)) :=
  {L | ∃ (p : Polynomial ℕ) (V : UniformUnitaryOracleVerifierFamily),
    IsQuantumAlternatingVerifier U true (fun _ => i) p V L}

theorem mem_PromiseQCSigmaWithOracle_iff {U : QuantumOracle} {i : ℕ}
    {L : PromiseProblem (List Bool)} :
    L ∈ PromiseQCSigmaWithOracle U i ↔
      ∃ (p : Polynomial ℕ) (V : UniformUnitaryOracleVerifierFamily),
        IsQuantumAlternatingVerifier U true (fun _ => i) p V L := by rfl

/-- **Definition 2.7 (`QCΠ_i^U`)**: `i` alternating classical proof blocks starting with `∀`. -/
@[expose] def PromiseQCPiWithOracle (U : QuantumOracle) (i : ℕ) :
    Set (PromiseProblem (List Bool)) :=
  {L | ∃ (p : Polynomial ℕ) (V : UniformUnitaryOracleVerifierFamily),
    IsQuantumAlternatingVerifier U false (fun _ => i) p V L}

theorem mem_PromiseQCPiWithOracle_iff {U : QuantumOracle} {i : ℕ}
    {L : PromiseProblem (List Bool)} :
    L ∈ PromiseQCPiWithOracle U i ↔
      ∃ (p : Polynomial ℕ) (V : UniformUnitaryOracleVerifierFamily),
        IsQuantumAlternatingVerifier U false (fun _ => i) p V L := by rfl

/-- **Definition 2.8 (`QCPH^U`)**: Union of `QCΣ_i^U` over all `i : ℕ`. -/
@[expose] def PromiseQCPHWithOracle (U : QuantumOracle) : Set (PromiseProblem (List Bool)) :=
  ⋃ i : ℕ, PromiseQCSigmaWithOracle U i

theorem mem_PromiseQCPHWithOracle_iff {U : QuantumOracle} {L : PromiseProblem (List Bool)} :
    L ∈ PromiseQCPHWithOracle U ↔ ∃ i : ℕ, L ∈ PromiseQCSigmaWithOracle U i := Set.mem_iUnion

/-- **Definition 2.9 (`polyQCΣ_i^U`)**: `n^i` alternating classical proof blocks (`∃` first). -/
@[expose] def PromisePolyQCSigmaWithOracle (U : QuantumOracle) (i : ℕ) :
    Set (PromiseProblem (List Bool)) :=
  {L | ∃ (p : Polynomial ℕ) (V : UniformUnitaryOracleVerifierFamily),
    IsQuantumAlternatingVerifier U true (fun n => n ^ i) p V L}

theorem mem_PromisePolyQCSigmaWithOracle_iff {U : QuantumOracle} {i : ℕ}
    {L : PromiseProblem (List Bool)} :
    L ∈ PromisePolyQCSigmaWithOracle U i ↔
      ∃ (p : Polynomial ℕ) (V : UniformUnitaryOracleVerifierFamily),
        IsQuantumAlternatingVerifier U true (fun n => n ^ i) p V L := by rfl

/-- **Definition 2.10 (`polyQCΠ_i^U`)**: `n^i` alternating classical proof blocks (`∀` first). -/
@[expose] def PromisePolyQCPiWithOracle (U : QuantumOracle) (i : ℕ) :
    Set (PromiseProblem (List Bool)) :=
  {L | ∃ (p : Polynomial ℕ) (V : UniformUnitaryOracleVerifierFamily),
    IsQuantumAlternatingVerifier U false (fun n => n ^ i) p V L}

theorem mem_PromisePolyQCPiWithOracle_iff {U : QuantumOracle} {i : ℕ}
    {L : PromiseProblem (List Bool)} :
    L ∈ PromisePolyQCPiWithOracle U i ↔
      ∃ (p : Polynomial ℕ) (V : UniformUnitaryOracleVerifierFamily),
        IsQuantumAlternatingVerifier U false (fun n => n ^ i) p V L := by rfl

/-- **Definition 2.11 (`polyQCPH^U`)**: Union of `polyQCΣ_i^U` over all `i : ℕ`. -/
@[expose] def PromisePolyQCPHWithOracle (U : QuantumOracle) : Set (PromiseProblem (List Bool)) :=
  ⋃ i : ℕ, PromisePolyQCSigmaWithOracle U i

theorem mem_PromisePolyQCPHWithOracle_iff {U : QuantumOracle} {L : PromiseProblem (List Bool)} :
    L ∈ PromisePolyQCPHWithOracle U ↔ ∃ i : ℕ, L ∈ PromisePolyQCSigmaWithOracle U i :=
      Set.mem_iUnion

/-- Decision-language `polyQCPH^U`. -/
@[expose] def PolyQCPHWithOracle (U : QuantumOracle) : Set (Set (List Bool)) :=
  {A | PromiseProblem.ofSet A ∈ PromisePolyQCPHWithOracle U}

theorem mem_PolyQCPHWithOracle_iff {U : QuantumOracle} {A : Set (List Bool)} :
    A ∈ PolyQCPHWithOracle U ↔ PromiseProblem.ofSet A ∈ PromisePolyQCPHWithOracle U := Iff.rfl

/-- Unrelativized `QCPH` on promise problems. -/
@[expose] noncomputable def PromiseQCPH : Set (PromiseProblem (List Bool)) :=
  PromiseQCPHWithOracle idQuantumOracle

/-- Unrelativized `polyQCPH` on promise problems. -/
@[expose] noncomputable def PromisePolyQCPH : Set (PromiseProblem (List Bool)) :=
  PromisePolyQCPHWithOracle idQuantumOracle

theorem PromisePolyQCPH_eq : PromisePolyQCPH = PromisePolyQCPHWithOracle idQuantumOracle := rfl

/-- Unrelativized `polyQCPH` on decision languages. -/
@[expose] noncomputable def PolyQCPH : Set (Set (List Bool)) :=
  PolyQCPHWithOracle idQuantumOracle

/-! ### Classical Oracle Space/Time Machines: `PSPACE^O` and `polyPH^O` -/

/-- One transition step of a classical deterministic oracle space-bounded machine. -/
inductive OracleSpaceAction where
  | next (mem : List Bool)
  | query (q : List Bool) (memFalse memTrue : List Bool)
  | halt (accept : Bool)
  deriving DecidableEq

/-- Binary encoding of `OracleSpaceAction`. -/
@[expose] def encOracleSpaceAction : OracleSpaceAction ↪ List Bool :=
  encOfEquiv
    { toFun := fun
        | .next mem => Sum.inl mem
        | .query q m0 m1 => Sum.inr (Sum.inl (q, m0, m1))
        | .halt b => Sum.inr (Sum.inr b)
      invFun := fun
        | Sum.inl mem => .next mem
        | Sum.inr (Sum.inl (q, m0, m1)) => .query q m0 m1
        | Sum.inr (Sum.inr b) => .halt b
      left_inv := fun a => by cases a <;> rfl
      right_inv := fun s => by rcases s with _ | ⟨⟨_, _, _⟩ | _⟩ <;> rfl }
    (encSum encBits (encSum (encPair encBits (encPair encBits encBits)) encBool))

theorem encOracleSpaceAction_next (mem : List Bool) :
    encOracleSpaceAction (.next mem) =
      encSum encBits (encSum (encPair encBits (encPair encBits encBits)) encBool)
        (Sum.inl mem) := rfl

theorem encOracleSpaceAction_query (q m0 m1 : List Bool) :
    encOracleSpaceAction (.query q m0 m1) =
      encSum encBits (encSum (encPair encBits (encPair encBits encBits)) encBool)
        (Sum.inr (Sum.inl (q, m0, m1))) := rfl

theorem encOracleSpaceAction_halt (b : Bool) :
    encOracleSpaceAction (.halt b) =
      encSum encBits (encSum (encPair encBits (encPair encBits encBits)) encBool)
        (Sum.inr (Sum.inr b)) := rfl

/-- A classical deterministic polynomial-space oracle Turing machine. -/
structure OracleSpaceMachine where
  /-- Space bound on work memory and oracle query length as a function of input length. -/
  space : ℕ → ℕ
  /-- Initial work memory as a function of the input `x`. -/
  initMem : List Bool → List Bool
  /-- Single transition step reading `(x, mem)`. -/
  step : List Bool × List Bool → OracleSpaceAction
  computableInPolyTime_initMem : ComputableInPolyTime initMem encBits encBits
  computableInPolyTime_step :
    ComputableInPolyTime step (encPair encBits encBits) encOracleSpaceAction
  polySpace : ∃ p : Polynomial ℕ, ∀ n, space n ≤ p.eval n
  initMem_len : ∀ x, (initMem x).length ≤ space x.length
  step_len : ∀ x mem, mem.length ≤ space x.length →
    match step (x, mem) with
    | .next mem' => mem'.length ≤ space x.length
    | .query q m0 m1 =>
      q.length ≤ space x.length ∧ m0.length ≤ space x.length ∧ m1.length ≤ space x.length
    | .halt _ => True

namespace OracleSpaceMachine

/-- Execute `M` with classical oracle `O` on input `x` for up to `fuel` steps. -/
@[expose] def runSteps (M : OracleSpaceMachine) (O : ClassicalOracle) (x : List Bool) :
    ℕ → List Bool → Option Bool
  | 0, _ => none
  | fuel + 1, mem =>
    match M.step (x, mem) with
    | .halt b => some b
    | .next mem' => M.runSteps O x fuel mem'
    | .query q m0 m1 => M.runSteps O x fuel (if O q then m1 else m0)

theorem runSteps_zero (M : OracleSpaceMachine) (O : ClassicalOracle) (x mem : List Bool) :
    M.runSteps O x 0 mem = none := rfl

theorem runSteps_succ (M : OracleSpaceMachine) (O : ClassicalOracle) (x : List Bool)
    (fuel : ℕ) (mem : List Bool) :
    M.runSteps O x (fuel + 1) mem =
      match M.step (x, mem) with
      | .halt b => some b
      | .next mem' => M.runSteps O x fuel mem'
      | .query q m0 m1 => M.runSteps O x fuel (if O q then m1 else m0) := rfl

/-- Maximum number of distinct configurations within `space n` bits (plus 1): `2^{space n + 1}`. -/
@[expose] def maxSteps (M : OracleSpaceMachine) (n : ℕ) : ℕ :=
  2 ^ (M.space n + 1)

/-- Canonical run of `M` on `x` with oracle `O` up to the configuration-space bound. -/
@[expose] def run (M : OracleSpaceMachine) (O : ClassicalOracle) (x : List Bool) : Option Bool :=
  M.runSteps O x (M.maxSteps x.length) (M.initMem x)

theorem run_eq (M : OracleSpaceMachine) (O : ClassicalOracle) (x : List Bool) :
    M.run O x = M.runSteps O x (M.maxSteps x.length) (M.initMem x) := rfl

end OracleSpaceMachine

/-- A classical deterministic polynomial-time oracle machine (an `OracleSpaceMachine` with a
polynomial step bound). -/
structure OracleTimeMachine extends OracleSpaceMachine where
  /-- Polynomial step bound as a function of input length. -/
  timeBound : Polynomial ℕ

namespace OracleTimeMachine

/-- Output of `M` on input `x` with classical oracle `O` within its polynomial time bound. -/
@[expose] def eval (M : OracleTimeMachine) (O : ClassicalOracle) (x : List Bool) : Bool :=
  (M.runSteps O x (M.timeBound.eval x.length) (M.initMem x)).getD false

theorem eval_eq (M : OracleTimeMachine) (O : ClassicalOracle) (x : List Bool) :
    M.eval O x = (M.runSteps O x (M.timeBound.eval x.length) (M.initMem x)).getD false := rfl

end OracleTimeMachine

/-- Promise `PSPACE^O`: promise problems decided by a classical polynomial-space oracle machine. -/
@[expose] def PromisePSPACEWithOracle (O : ClassicalOracle) : Set (PromiseProblem (List Bool)) :=
  {L | ∃ M : OracleSpaceMachine,
    (∀ x ∈ L.yes, M.run O x = some true) ∧
    (∀ x ∈ L.no, M.run O x = some false)}

/-- Decision-language `PSPACE^O`. -/
@[expose] def PSPACEWithOracle (O : ClassicalOracle) : Set (Set (List Bool)) :=
  {A | PromiseProblem.ofSet A ∈ PromisePSPACEWithOracle O}

theorem mem_PSPACEWithOracle_iff {O : ClassicalOracle} {A : Set (List Bool)} :
    A ∈ PSPACEWithOracle O ↔ PromiseProblem.ofSet A ∈ PromisePSPACEWithOracle O := Iff.rfl

/-- Promise `polyΣ_i^O`: `n^i` alternating classical proofs of length `p(n)` verified by a
polynomial-time classical oracle machine. -/
@[expose] def PromisePolySigmaPWithOracle (O : ClassicalOracle) (i : ℕ) :
    Set (PromiseProblem (List Bool)) :=
  {L | ∃ (p : Polynomial ℕ) (V : OracleTimeMachine),
    (∀ x ∈ L.yes, Alternation true (List.replicate (x.length ^ i) (p.eval x.length))
      (fun w => V.eval O (x ++ w) = true)) ∧
    (∀ x ∈ L.no, Alternation false (List.replicate (x.length ^ i) (p.eval x.length))
      (fun w => V.eval O (x ++ w) = false))}

/-- Promise `polyPH^O = ⋃_i polyΣ_i^O`. -/
@[expose] def PromisePolyPHWithOracle (O : ClassicalOracle) : Set (PromiseProblem (List Bool)) :=
  ⋃ i : ℕ, PromisePolySigmaPWithOracle O i

theorem mem_PromisePolyPHWithOracle_iff {O : ClassicalOracle} {L : PromiseProblem (List Bool)} :
    L ∈ PromisePolyPHWithOracle O ↔ ∃ i : ℕ, L ∈ PromisePolySigmaPWithOracle O i := Set.mem_iUnion

/-- Decision-language `polyPH^O`. -/
@[expose] def PolyPHWithOracle (O : ClassicalOracle) : Set (Set (List Bool)) :=
  {A | PromiseProblem.ofSet A ∈ PromisePolyPHWithOracle O}

theorem mem_PolyPHWithOracle_iff {O : ClassicalOracle} {A : Set (List Bool)} :
    A ∈ PolyPHWithOracle O ↔ PromiseProblem.ofSet A ∈ PromisePolyPHWithOracle O := Iff.rfl

end Papers.arxiv_2504_19470
