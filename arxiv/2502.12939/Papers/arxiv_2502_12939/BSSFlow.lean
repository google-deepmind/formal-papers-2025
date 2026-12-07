module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.BSSMachine
import Mathlib.Data.Fintype.EquivFin

/-!
# Compositional Flowchart Builder for `BSS_K` Machines (`BSSFlow`)

This module provides a structured compositional flowchart builder (`BSSFlow`) that compiles into
canonical `Fin N`-indexed `BSSMachine K bo` instances while preserving exact step counts and
coordinate bands (`BSSFlow.toMachine_halts_and_space`), together with verified combinators for
sequencing, branching, loops, shifts, copying, and scratch-based equality/order branching.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

/-- A single non-halting transition action in a structured `BSS` flowchart over internal state
type `S`, where `none : Option S` denotes exiting the flowchart and `some s` continues at `s`. -/
inductive BSSFlowInst (K : Type u) (S : Type) : Type u
  /-- Computation step followed by target `next : Option S`. -/
  | compute (op : BSSCompOp K) (next : Option S)
  /-- Branch on `x_1 = x_2` (unordered) or `x_1 ≤ x_2` (ordered). -/
  | branch (negNext posNext : Option S)
  /-- Shift left or right followed by target `next : Option S`. -/
  | shift (dir : BSSShiftDir) (next : Option S)

/-- Map target states in a `BSSFlowInst`. -/
@[expose] def BSSFlowInst.map {K : Type u} {S₁ S₂ : Type} (f : Option S₁ → Option S₂) :
    BSSFlowInst K S₁ → BSSFlowInst K S₂
  | .compute op next => .compute op (f next)
  | .branch n p => .branch (f n) (f p)
  | .shift dir next => .shift dir (f next)

@[simp] theorem BSSFlowInst.map_compute {K : Type u} {S₁ S₂ : Type} (f : Option S₁ → Option S₂)
    (op : BSSCompOp K) (next : Option S₁) :
    (BSSFlowInst.compute op next).map f = .compute op (f next) := rfl
@[simp] theorem BSSFlowInst.map_branch {K : Type u} {S₁ S₂ : Type} (f : Option S₁ → Option S₂)
    (n p : Option S₁) : (BSSFlowInst.branch (K := K) n p).map f = .branch (f n) (f p) := rfl
@[simp] theorem BSSFlowInst.map_shift {K : Type u} {S₁ S₂ : Type} (f : Option S₁ → Option S₂)
    (dir : BSSShiftDir) (next : Option S₁) :
    (BSSFlowInst.shift (K := K) dir next).map f = .shift dir (f next) := rfl

/-- A structured `BSS` flowchart over an internal state type `S`. `entry = none` is the 0-step
no-op; every internal state `s : S` executes `inst s`. -/
structure BSSFlow (K : Type u) (bo : BranchOrder K) (S : Type) : Type u where
  /-- Initial target (`none` exits immediately). -/
  entry : Option S
  /-- Instruction at each internal state. -/
  inst : S → BSSFlowInst K S

namespace BSSFlow

variable {K : Type u} {bo : BranchOrder K} {S S₁ S₂ : Type}

/-- Single step from an internal state `s : S`, yielding `(nextState : Option S, tape, pos)`. -/
@[expose] noncomputable def stepState [Semiring K] (F : BSSFlow K bo S) (s : S) (x : Tape K)
    (pos : ℤ) : Option S × Tape K × ℤ := by
  classical
  exact match F.inst s with
  | .compute op next => (next, op.apply x, pos)
  | .branch negNext posNext =>
    if bo.branchCond (x 1) (x 2) then (negNext, x, pos) else (posNext, x, pos)
  | .shift dir next => (next, dir.apply x, pos + dir.delta)

/-- Single step from `Option S` (with `none` staying at `none`). -/
@[expose] noncomputable def step [Semiring K] (F : BSSFlow K bo S) (s : Option S) (x : Tape K)
    (pos : ℤ) : Option S × Tape K × ℤ :=
  match s with
  | none => (none, x, pos)
  | some s' => F.stepState s' x pos

/-- Relative coordinates accessed at an internal state `s : S`. -/
@[expose] def stateCoords (F : BSSFlow K bo S) (s : S) : Finset ℤ :=
  match F.inst s with
  | .compute op _ => op.coords
  | .branch _ _ => {1, 2}
  | .shift _ _ => {0}

/-- Relative coordinates accessed at `s : Option S` (`∅` when exited). -/
@[expose] def optCoords (F : BSSFlow K bo S) : Option S → Finset ℤ
  | none => ∅
  | some s => F.stateCoords s

theorem stepState_eq_of_compute [Semiring K] {F : BSSFlow K bo S} {s : S}
    {op : BSSCompOp K} {next : Option S} (h : F.inst s = .compute op next) (x : Tape K) (pos : ℤ) :
    F.stepState s x pos = (next, op.apply x, pos) := by
  simp [stepState, h]

theorem stepState_eq_of_branch [Semiring K] {F : BSSFlow K bo S} {s : S}
    {negNext posNext : Option S} (h : F.inst s = .branch negNext posNext) (x : Tape K) (pos : ℤ)
    [Decidable (bo.branchCond (x 1) (x 2))] :
    F.stepState s x pos =
      if bo.branchCond (x 1) (x 2) then (negNext, x, pos) else (posNext, x, pos) := by
  classical
  simp only [stepState, h]
  by_cases hc : bo.branchCond (x 1) (x 2) <;> simp [hc]

theorem stepState_eq_of_shift [Semiring K] {F : BSSFlow K bo S} {s : S}
    {dir : BSSShiftDir} {next : Option S} (h : F.inst s = .shift dir next) (x : Tape K) (pos : ℤ) :
    F.stepState s x pos = (next, dir.apply x, pos + dir.delta) := by
  simp [stepState, h]

theorem stateCoords_eq_of_compute {F : BSSFlow K bo S} {s : S}
    {op : BSSCompOp K} {next : Option S} (h : F.inst s = .compute op next) :
    F.stateCoords s = op.coords := by
  simp [stateCoords, h]

theorem stateCoords_eq_of_branch {F : BSSFlow K bo S} {s : S}
    {negNext posNext : Option S} (h : F.inst s = .branch negNext posNext) :
    F.stateCoords s = {1, 2} := by
  simp [stateCoords, h]

theorem stateCoords_eq_of_shift {F : BSSFlow K bo S} {s : S}
    {dir : BSSShiftDir} {next : Option S} (h : F.inst s = .shift dir next) :
    F.stateCoords s = {0} := by
  simp [stateCoords, h]

theorem stepState_match [Semiring K] (F : BSSFlow K bo S) (s : S) (x : Tape K) (pos : ℤ) :
    F.stepState s x pos = match F.inst s with
      | .compute op next => (next, op.apply x, pos)
      | .branch negNext posNext =>
        @ite _ (bo.branchCond (x 1) (x 2)) (Classical.propDecidable _)
          (negNext, x, pos) (posNext, x, pos)
      | .shift dir next => (next, dir.apply x, pos + dir.delta) := rfl

theorem stateCoords_match (F : BSSFlow K bo S) (s : S) :
    F.stateCoords s = match F.inst s with
      | .compute op _ => op.coords
      | .branch _ _ => {1, 2}
      | .shift _ _ => {0} := rfl

/-- Execute `t` steps of `F` starting from `(s, x, pos)`. -/
noncomputable def run [Semiring K] (F : BSSFlow K bo S) :
    ℕ → Option S → Tape K → ℤ → Option S × Tape K × ℤ
  | 0, s, x, pos => (s, x, pos)
  | t + 1, s, x, pos =>
    let r := F.step s x pos
    F.run t r.1 r.2.1 r.2.2

/-- Absolute coordinates accessed during `t` steps of `F` starting from `(s, x, pos)`. -/
noncomputable def traceCoords [Semiring K] (F : BSSFlow K bo S) :
    ℕ → Option S → Tape K → ℤ → Finset ℤ
  | 0, _, _, _ => ∅
  | t + 1, s, x, pos =>
    let r := F.step s x pos
    (F.optCoords s).image (fun j => pos + j) ∪ F.traceCoords t r.1 r.2.1 r.2.2

@[simp]
theorem run_zero [Semiring K] (F : BSSFlow K bo S) (s : Option S) (x : Tape K) (pos : ℤ) :
    F.run 0 s x pos = (s, x, pos) := by rfl

@[simp]
theorem run_none [Semiring K] (F : BSSFlow K bo S) (t : ℕ) (x : Tape K) (pos : ℤ) :
    F.run t none x pos = (none, x, pos) := by
  induction t with
  | zero => rfl
  | succ t ih => exact (ih : F.run t none x pos = (none, x, pos))

@[simp]
theorem traceCoords_none [Semiring K] (F : BSSFlow K bo S) (t : ℕ) (x : Tape K) (pos : ℤ) :
    F.traceCoords t none x pos = ∅ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let _ := F
    simp [traceCoords, optCoords, step, ih]

theorem run_add [Semiring K] (F : BSSFlow K bo S) (t₁ t₂ : ℕ) (s : Option S) (x : Tape K)
    (pos : ℤ) :
    F.run (t₁ + t₂) s x pos =
      let r := F.run t₁ s x pos
      F.run t₂ r.1 r.2.1 r.2.2 := by
  induction t₁ generalizing s x pos with
  | zero => simp [run]
  | succ t₁ ih =>
    rw [Nat.succ_add]
    exact ih (F.step s x pos).1 (F.step s x pos).2.1 (F.step s x pos).2.2

theorem traceCoords_add [Semiring K] (F : BSSFlow K bo S) (t₁ t₂ : ℕ) (s : Option S) (x : Tape K)
    (pos : ℤ) :
    F.traceCoords (t₁ + t₂) s x pos =
      let r := F.run t₁ s x pos
      F.traceCoords t₁ s x pos ∪ F.traceCoords t₂ r.1 r.2.1 r.2.2 := by
  induction t₁ generalizing s x pos with
  | zero => simp [traceCoords, run]
  | succ t₁ ih =>
    rw [Nat.succ_add]
    simp only [traceCoords, run]
    rw [ih, Finset.union_assoc]

/-- Every accessed coordinate during `t` steps lies in `[lo, hi]`. -/
def InBand [Semiring K] (F : BSSFlow K bo S) (t : ℕ) (s : Option S) (x : Tape K) (pos lo hi : ℤ) :
    Prop :=
  ∀ c ∈ F.traceCoords t s x pos, lo ≤ c ∧ c ≤ hi

theorem InBand.mono [Semiring K] {F : BSSFlow K bo S} {t : ℕ} {s : Option S} {x : Tape K}
    {pos lo hi lo' hi' : ℤ} (h : F.InBand t s x pos lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    F.InBand t s x pos lo' hi' := fun c hc =>
  let ⟨h1, h2⟩ := h c hc
  ⟨hlo.trans h1, h2.trans hhi⟩

/-- Execution predicate: starting from `(F.entry, x, pos)`, `F` exits with `(x', pos')` in `t`
steps while keeping every accessed coordinate in `[lo, hi]`. -/
def Execs [Semiring K] (F : BSSFlow K bo S) (x x' : Tape K) (pos pos' lo hi : ℤ) (t : ℕ) : Prop :=
  F.run t F.entry x pos = (none, x', pos') ∧ F.InBand t F.entry x pos lo hi

theorem Execs.mono_time [Semiring K] {F : BSSFlow K bo S} {x x' : Tape K} {pos pos' lo hi : ℤ}
    {t₁ t₂ : ℕ} (h : F.Execs x x' pos pos' lo hi t₁) (hle : t₁ ≤ t₂) :
    F.Execs x x' pos pos' lo hi t₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨hrun, hband⟩ := h
  refine ⟨?_, ?_⟩
  · rw [run_add, hrun, run_none]
  · intro c hc
    rw [traceCoords_add, hrun] at hc
    dsimp only at hc
    rw [traceCoords_none, Finset.union_empty] at hc
    exact hband c hc

theorem Execs.mono_band [Semiring K] {F : BSSFlow K bo S} {x x' : Tape K}
    {pos pos' lo hi lo' hi' : ℤ} {t : ℕ} (h : F.Execs x x' pos pos' lo hi t)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    F.Execs x x' pos pos' lo' hi' t :=
  ⟨h.1, h.2.mono hlo hhi⟩

/-- Encode `Option S` into `Fin (Fintype.card S + 2)`: `some s ↦ 1 + idx s`, `none ↦ card S + 1`. -/
noncomputable def encodeOpt [Fintype S] (s : Option S) : Fin (Fintype.card S + 2) :=
  match s with
  | none => ⟨Fintype.card S + 1, by omega⟩
  | some s' => ⟨(Fintype.equivFin S s').val + 1, by
      have := (Fintype.equivFin S s').isLt
      omega⟩

/-- Compile any finite-state `BSSFlow` into a canonical `Fin N`-indexed `BSSMachine K bo`. -/
noncomputable def toMachine [Fintype S] (F : BSSFlow K bo S) : BSSMachine K bo :=
  let m := Fintype.card S
  let e : S ≃ Fin m := Fintype.equivFin S
  { numNodes := m + 2
    two_le_numNodes := by omega
    nodes := fun v =>
      if hv0 : v.val = 0 then .input (encodeOpt F.entry)
      else if hvN : v.val = m + 1 then .output
      else
        let s : S := e.symm ⟨v.val - 1, by omega⟩
        match F.inst s with
        | .compute op next => .compute op (encodeOpt next)
        | .branch negNext posNext => .branch (encodeOpt negNext) (encodeOpt posNext)
        | .shift dir next => .shift dir (encodeOpt next)
    input_node := ⟨encodeOpt F.entry, by simp⟩
    output_node := by simp
    unique_input := fun v hv => by
      by_contra h0
      rcases hv with ⟨next, hnode⟩
      by_cases hN : v.val = m + 1
      · simp [hN] at hnode
      · simp only [h0, hN, ↓reduceDIte] at hnode
        cases hinst : F.inst (e.symm ⟨v.val - 1, by omega⟩) <;> simp [hinst] at hnode
    unique_output := fun v hv => by
      by_cases h0 : v.val = 0
      · simp [h0] at hv
      · by_cases hN : v.val = m + 1
        · exact hN
        · exfalso
          simp only [h0, hN, ↓reduceDIte] at hv
          cases hinst : F.inst (e.symm ⟨v.val - 1, by omega⟩) <;> simp [hinst] at hv }

private theorem toMachine_nodes_encodeOpt [Fintype S] (F : BSSFlow K bo S) (s : Option S) :
    F.toMachine.nodes (encodeOpt s) =
      match s with
      | none => .output
      | some s' =>
        match F.inst s' with
        | .compute op next => .compute op (encodeOpt next)
        | .branch negNext posNext => .branch (encodeOpt negNext) (encodeOpt posNext)
        | .shift dir next => .shift dir (encodeOpt next) := by
  cases s with
  | none =>
    simp [toMachine, encodeOpt]
  | some s' =>
    unfold toMachine encodeOpt
    have h0 : ¬ ((Fintype.equivFin S s').val + 1 = 0) := by omega
    have hN : ¬ ((Fintype.equivFin S s').val + 1 = Fintype.card S + 1) := by
      have := (Fintype.equivFin S s').isLt
      omega
    simp only [h0, hN, ↓reduceDIte]
    have hfin : (⟨(Fintype.equivFin S s').val + 1 - 1, by omega⟩ : Fin (Fintype.card S)) =
        Fintype.equivFin S s' := by
      ext
      simp
    rw [hfin, Equiv.symm_apply_apply]

private noncomputable def encodeNode [Fintype S] (F : BSSFlow K bo S) (s : Option S) :
    Fin F.toMachine.numNodes :=
  encodeOpt s

private theorem toMachine_nodes_encodeNode [Fintype S] (F : BSSFlow K bo S) (s : Option S) :
    F.toMachine.nodes (F.encodeNode s) =
      match s with
      | none => .output
      | some s' =>
        match F.inst s' with
        | .compute op next => .compute op (F.encodeNode next)
        | .branch negNext posNext => .branch (F.encodeNode negNext) (F.encodeNode posNext)
        | .shift dir next => .shift dir (F.encodeNode next) :=
  toMachine_nodes_encodeOpt F s

/-- `F.toMachine` simulates `F` step-for-step with identical positions and accessed coordinates. -/
private theorem toMachine_run_encode [Semiring K] [Fintype S] (F : BSSFlow K bo S)
    (t : ℕ) (s : Option S) (x : Tape K) (pos : ℤ) :
    F.toMachine.run t ⟨F.encodeNode s, x⟩ =
      ⟨F.encodeNode (F.run t s x pos).1, (F.run t s x pos).2.1⟩ ∧
    F.toMachine.tracePos t ⟨F.encodeNode s, x⟩ pos = (F.run t s x pos).2.2 ∧
    F.toMachine.traceCoords t ⟨F.encodeNode s, x⟩ pos = F.traceCoords t s x pos := by
  classical
  induction t generalizing s x pos with
  | zero =>
    simp [run, traceCoords]
  | succ t ih =>
    have hstep : F.toMachine.step ⟨F.encodeNode s, x⟩ =
        ⟨F.encodeNode (F.step s x pos).1, (F.step s x pos).2.1⟩ := by
      cases s with
      | none =>
        exact F.toMachine.step_of_output ⟨F.encodeNode none, x⟩ (toMachine_nodes_encodeNode F none)
      | some s' =>
        have hn := toMachine_nodes_encodeNode F (some s')
        simp only [step, stepState]
        cases hinst : F.inst s' with
        | compute op next =>
          simp only [hinst] at hn
          exact F.toMachine.step_of_compute ⟨F.encodeNode (some s'), x⟩ hn
        | branch negNext posNext =>
          simp only [hinst] at hn
          rw [F.toMachine.step_of_branch ⟨F.encodeNode (some s'), x⟩ hn]
          split_ifs <;> rfl
        | shift dir next =>
          simp only [hinst] at hn
          exact F.toMachine.step_of_shift ⟨F.encodeNode (some s'), x⟩ hn
    have hcoords : F.toMachine.nodeCoords (F.encodeNode s) = F.optCoords s := by
      cases s with
      | none =>
        exact F.toMachine.nodeCoords_of_output (toMachine_nodes_encodeNode F none)
      | some s' =>
        have hn := toMachine_nodes_encodeNode F (some s')
        simp only [optCoords, stateCoords]
        cases hinst : F.inst s' with
        | compute op next =>
          simp only [hinst] at hn
          exact F.toMachine.nodeCoords_of_compute hn
        | branch negNext posNext =>
          simp only [hinst] at hn
          exact F.toMachine.nodeCoords_of_branch hn
        | shift dir next =>
          simp only [hinst] at hn
          exact F.toMachine.nodeCoords_of_shift hn
    obtain ⟨ih1, ih2, ih3⟩ := ih (F.step s x pos).1 (F.step s x pos).2.1 (F.step s x pos).2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [BSSMachine.run_succ, hstep, ih1]
      rfl
    · rw [BSSMachine.tracePos_succ, hstep]
      change F.toMachine.tracePos t _ _ =
        (F.run t (F.step s x pos).1 (F.step s x pos).2.1 (F.step s x pos).2.2).2.2
      convert ih2 using 1
      rw [toMachine_nodes_encodeNode]
      cases s with
      | none => simp [step]
      | some s' =>
        simp only [step, stepState]
        cases F.inst s' with
        | compute _ _ => simp
        | branch _ _ => split_ifs <;> simp
        | shift _ _ => simp
    · rw [BSSMachine.traceCoords_succ, hstep]
      change (F.toMachine.nodeCoords (F.encodeNode s)).image (fun j => pos + j) ∪
          F.toMachine.traceCoords t _ _ =
        (F.optCoords s).image (fun j => pos + j) ∪
          F.traceCoords t (F.step s x pos).1 (F.step s x pos).2.1 (F.step s x pos).2.2
      rw [hcoords]
      congr 1
      convert ih3 using 1
      rw [toMachine_nodes_encodeNode]
      cases s with
      | none => simp [step]
      | some s' =>
        simp only [step, stepState]
        cases F.inst s' with
        | compute _ _ => simp
        | branch _ _ => split_ifs <;> simp
        | shift _ _ => simp

/-- Compile a verified `BSSFlow` execution into `BSSMachine.HaltsWith` and an explicit space
bound. -/
theorem toMachine_halts_and_space [Semiring K] [Nontrivial K] [Fintype S]
    (F : BSSFlow K bo S) (xs : List K) (x' : Tape K) (pos' lo hi : ℤ) (t : ℕ)
    (h : F.Execs (inputMap xs) x' 0 pos' lo hi t) :
    F.toMachine.HaltsWith xs (outputMap x') (t + 1) ∧
    F.toMachine.spaceUsed xs (t + 1) ≤
      (2 * xs.length + 1) + ((hi - lo + 1).toNat) + (2 * outputLength x' + 2) := by
  have h0nodes :
      F.toMachine.nodes (F.toMachine.initConfig xs).node = .input (F.encodeNode F.entry) := by
    rw [BSSMachine.initConfig_node]
    simp [toMachine, encodeNode]
  have hstep0 : F.toMachine.step (F.toMachine.initConfig xs) =
      ⟨F.encodeNode F.entry, inputMap xs⟩ := by
    rw [F.toMachine.step_of_input _ h0nodes, BSSMachine.initConfig_tape]
  obtain ⟨hrun, hband⟩ := h
  obtain ⟨hr1, hr2, hr3⟩ := F.toMachine_run_encode t F.entry (inputMap xs) 0
  have hfinal : F.toMachine.run (t + 1) (F.toMachine.initConfig xs) =
      ⟨F.toMachine.haltNode, x'⟩ := by
    rw [BSSMachine.run_succ, hstep0, hr1, hrun]
    ext
    · rw [BSSMachine.haltNode_val]
      simp [encodeNode, encodeOpt, toMachine]
    · rfl
  refine ⟨BSSMachine.haltsWith_iff.mpr ⟨by simp [hfinal], by simp [hfinal]⟩, ?_⟩
  have hpos_final : F.toMachine.tracePos (t + 1) (F.toMachine.initConfig xs) 0 = pos' := by
    rw [BSSMachine.tracePos_succ, h0nodes, hstep0]
    simpa [hr2] using congrArg (fun p => p.2.2) hrun
  have htc : F.toMachine.traceCoords (t + 1) (F.toMachine.initConfig xs) 0 =
      F.traceCoords t F.entry (inputMap xs) 0 := by
    rw [BSSMachine.traceCoords_succ, F.toMachine.nodeCoords_of_input h0nodes, h0nodes, hstep0]
    simpa using hr3
  exact F.toMachine.spaceUsed_le_of_traceCoords_subset xs (t + 1) x' pos' lo hi
    (by simp [hfinal]) hpos_final (fun c hc => by
      rw [htc] at hc
      exact Finset.mem_Icc.mpr (hband c hc))

/-- Compile a verified `BSSFlow` execution starting from an arbitrary tape `x₀` into a halted
`BSSMachine` configuration with explicit `traceCoords` cardinality bound. -/
theorem toMachine_run_from_tape [Semiring K] [Fintype S]
    (F : BSSFlow K bo S) (x₀ x' : Tape K) (pos' lo hi : ℤ) (t : ℕ)
    (h : F.Execs x₀ x' 0 pos' lo hi t) :
    F.toMachine.run (t + 1) ⟨F.toMachine.startNode, x₀⟩ = ⟨F.toMachine.haltNode, x'⟩ ∧
    (F.toMachine.traceCoords (t + 1) ⟨F.toMachine.startNode, x₀⟩ 0).card ≤
      (hi - lo + 1).toNat := by
  have h0nodes : F.toMachine.nodes F.toMachine.startNode = .input (F.encodeNode F.entry) := by
    simp [toMachine, encodeNode]
  have hstep0 : F.toMachine.step ⟨F.toMachine.startNode, x₀⟩ = ⟨F.encodeNode F.entry, x₀⟩ :=
    F.toMachine.step_of_input _ h0nodes
  obtain ⟨hrun, hband⟩ := h
  obtain ⟨hr1, _, hr3⟩ := F.toMachine_run_encode t F.entry x₀ 0
  have hfinal : F.toMachine.run (t + 1) ⟨F.toMachine.startNode, x₀⟩ =
      ⟨F.toMachine.haltNode, x'⟩ := by
    rw [BSSMachine.run_succ, hstep0, hr1, hrun]
    ext
    · rw [BSSMachine.haltNode_val]
      simp [encodeNode, encodeOpt, toMachine]
    · rfl
  refine ⟨hfinal, ?_⟩
  have htc : F.toMachine.traceCoords (t + 1) ⟨F.toMachine.startNode, x₀⟩ 0 =
      F.traceCoords t F.entry x₀ 0 := by
    rw [BSSMachine.traceCoords_succ, F.toMachine.nodeCoords_of_input h0nodes, h0nodes, hstep0]
    simpa using hr3
  have hsub : F.toMachine.traceCoords (t + 1) ⟨F.toMachine.startNode, x₀⟩ 0 ⊆ Finset.Icc lo hi := by
    intro c hc
    rw [htc] at hc
    exact Finset.mem_Icc.mpr (hband c hc)
  calc
    (F.toMachine.traceCoords (t + 1) ⟨F.toMachine.startNode, x₀⟩ 0).card
      ≤ (Finset.Icc lo hi).card := Finset.card_le_card hsub
    _ = (hi + 1 - lo).toNat := Int.card_Icc lo hi
    _ = (hi - lo + 1).toNat := by congr 1; omega

/-! ### Flowchart Combinators -/

/-- Zero-step no-op flowchart. -/
def nop : BSSFlow K bo Empty where
  entry := none
  inst e := e.elim

theorem execs_nop [Semiring K] (x : Tape K) (pos lo hi : ℤ) :
    (nop (K := K) (bo := bo)).Execs x x pos pos lo hi 0 :=
  ⟨rfl, fun _ hc => by simp [traceCoords] at hc⟩

/-- Single computation operation flowchart. -/
def compute (op : BSSCompOp K) : BSSFlow K bo Unit where
  entry := some ()
  inst _ := .compute op none

theorem execs_compute [Semiring K] (op : BSSCompOp K) (x : Tape K) (pos lo hi : ℤ)
    (hband : ∀ j ∈ op.coords, lo ≤ pos + j ∧ pos + j ≤ hi) :
    (compute (bo := bo) op).Execs x (op.apply x) pos pos lo hi 1 := by
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [traceCoords, optCoords, stateCoords, compute,
    Finset.union_empty, Finset.mem_image] at hc
  rcases hc with ⟨j, hj, rfl⟩
  exact hband j hj

/-- Single shift flowchart. -/
def shift (dir : BSSShiftDir) : BSSFlow K bo Unit where
  entry := some ()
  inst _ := .shift dir none

theorem execs_shift [Semiring K] (dir : BSSShiftDir) (x : Tape K) (pos lo hi : ℤ)
    (hpos : lo ≤ pos ∧ pos ≤ hi) :
    (shift (K := K) (bo := bo) dir).Execs x (dir.apply x) pos (pos + dir.delta) lo hi 1 := by
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [traceCoords, optCoords, stateCoords, shift,
    Finset.union_empty, Finset.image_singleton, Finset.mem_singleton] at hc
  subst hc
  simpa using hpos

/-- Sequential composition of `F₁` followed by `F₂`. -/
def seq (F₁ : BSSFlow K bo S₁) (F₂ : BSSFlow K bo S₂) : BSSFlow K bo (S₁ ⊕ S₂) where
  entry :=
    match F₁.entry with
    | some s₁ => some (Sum.inl s₁)
    | none => F₂.entry.map Sum.inr
  inst s :=
    match s with
    | Sum.inl s₁ =>
      (F₁.inst s₁).map fun o =>
        match o with
        | some s₁' => some (Sum.inl s₁')
        | none => F₂.entry.map Sum.inr
    | Sum.inr s₂ => (F₂.inst s₂).map (Option.map Sum.inr)

/-- Exact big-step evaluation of a `BSSFlow`: starting from `(s, x, pos)`, `F` exits after
exactly `t` steps with `(x', pos')`, accessing only absolute coordinates in `[lo, hi]`. -/
inductive Eval [Semiring K] (F : BSSFlow K bo S) (lo hi : ℤ) :
    Option S → Tape K → ℤ → Tape K → ℤ → ℕ → Prop
  | exit (x : Tape K) (pos : ℤ) : Eval F lo hi none x pos x pos 0
  | step {s : S} {x x' : Tape K} {pos pos' : ℤ} {t : ℕ}
      (hband : ∀ j ∈ F.stateCoords s, lo ≤ pos + j ∧ pos + j ≤ hi)
      (hrest : Eval F lo hi (F.stepState s x pos).1 (F.stepState s x pos).2.1
        (F.stepState s x pos).2.2 x' pos' t) :
      Eval F lo hi (some s) x pos x' pos' (t + 1)

/-- Big-step evaluation implies `Execs` (both `run` reaching `none` and `InBand`). -/
theorem Eval.toExecs [Semiring K] {F : BSSFlow K bo S} {lo hi : ℤ} {s : Option S}
    {x x' : Tape K} {pos pos' : ℤ} {t : ℕ} (h : F.Eval lo hi s x pos x' pos' t) :
    F.run t s x pos = (none, x', pos') ∧ F.InBand t s x pos lo hi := by
  induction h with
  | exit x pos =>
    exact ⟨rfl, fun _ hc => by simp [traceCoords] at hc⟩
  | @step s x x' pos pos' t hband _ ih =>
    refine ⟨ih.1, fun c hc => ?_⟩
    simp only [traceCoords, optCoords, Finset.mem_union, Finset.mem_image] at hc
    rcases hc with ⟨j, hj, rfl⟩ | hc
    · exact hband j hj
    · exact ih.2 c hc

/-- Big-step evaluation from `F.entry`. -/
@[expose] def RunsTo [Semiring K] (F : BSSFlow K bo S) (x x' : Tape K) (pos pos' lo hi : ℤ)
    (t : ℕ) : Prop :=
  F.Eval lo hi F.entry x pos x' pos' t

theorem runsTo_iff [Semiring K] (F : BSSFlow K bo S) (x x' : Tape K) (pos pos' lo hi : ℤ)
    (t : ℕ) :
    F.RunsTo x x' pos pos' lo hi t ↔ F.Eval lo hi F.entry x pos x' pos' t := by rfl

theorem RunsTo.toExecs [Semiring K] {F : BSSFlow K bo S} {x x' : Tape K} {pos pos' lo hi : ℤ}
    {t : ℕ} (h : F.RunsTo x x' pos pos' lo hi t) : F.Execs x x' pos pos' lo hi t :=
  Eval.toExecs h

theorem Eval.mono_band [Semiring K] {F : BSSFlow K bo S} {lo hi lo' hi' : ℤ} {s : Option S}
    {x x' : Tape K} {pos pos' : ℤ} {t : ℕ} (h : F.Eval lo hi s x pos x' pos' t)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : F.Eval lo' hi' s x pos x' pos' t := by
  induction h with
  | exit x pos => exact .exit x pos
  | step hband _ ih =>
    exact .step (fun j hj => let ⟨h1, h2⟩ := hband j hj; ⟨hlo.trans h1, h2.trans hhi⟩) ih

theorem RunsTo.mono_band [Semiring K] {F : BSSFlow K bo S} {x x' : Tape K}
    {pos pos' lo hi lo' hi' : ℤ} {t : ℕ} (h : F.RunsTo x x' pos pos' lo hi t)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    F.RunsTo x x' pos pos' lo' hi' t :=
  Eval.mono_band h hlo hhi

theorem runsTo_nop [Semiring K] (x : Tape K) (pos lo hi : ℤ) :
    (nop (K := K) (bo := bo)).RunsTo x x pos pos lo hi 0 :=
  .exit x pos

theorem runsTo_compute [Semiring K] (op : BSSCompOp K) (x : Tape K) (pos lo hi : ℤ)
    (hband : ∀ j ∈ op.coords, lo ≤ pos + j ∧ pos + j ≤ hi) :
    (compute (bo := bo) op).RunsTo x (op.apply x) pos pos lo hi 1 :=
  .step hband (.exit _ _)

theorem runsTo_shift [Semiring K] (dir : BSSShiftDir) (x : Tape K) (pos lo hi : ℤ)
    (hpos : lo ≤ pos ∧ pos ≤ hi) :
    (shift (K := K) (bo := bo) dir).RunsTo x (dir.apply x) pos (pos + dir.delta) lo hi 1 :=
  .step (fun j hj => by
    simp only [stateCoords, shift, Finset.mem_singleton] at hj
    subst hj
    simpa using hpos) (.exit _ _)

private theorem eval_seq_inr [Semiring K] (F₁ : BSSFlow K bo S₁) (F₂ : BSSFlow K bo S₂)
    {lo hi : ℤ} {s₂ : Option S₂} {x x' : Tape K} {pos pos' : ℤ} {t : ℕ}
    (h : F₂.Eval lo hi s₂ x pos x' pos' t) :
    (F₁.seq F₂).Eval lo hi (s₂.map Sum.inr) x pos x' pos' t := by
  classical
  induction h with
  | exit x pos => exact .exit x pos
  | @step s x x' pos pos' t hband _ ih =>
    have hstep : (F₁.seq F₂).stepState (Sum.inr s) x pos =
        ((F₂.stepState s x pos).1.map Sum.inr, (F₂.stepState s x pos).2.1,
          (F₂.stepState s x pos).2.2) := by
      simp only [stepState, seq]
      cases F₂.inst s with
      | compute op next => rfl
      | branch n p => simp only [BSSFlowInst.map]; split_ifs <;> rfl
      | shift dir next => rfl
    have hcoords : (F₁.seq F₂).stateCoords (Sum.inr s) = F₂.stateCoords s := by
      simp only [stateCoords, seq]
      cases F₂.inst s <;> rfl
    refine .step (hcoords ▸ hband) ?_
    rw [hstep]
    exact ih

private def seqTarget (e₂ : Option S₂) : Option S₁ → Option (S₁ ⊕ S₂)
  | some a => some (Sum.inl a)
  | none => e₂.map Sum.inr

private theorem eval_seq_inl [Semiring K] (F₁ : BSSFlow K bo S₁) (F₂ : BSSFlow K bo S₂)
    {lo hi : ℤ} {s₁ : Option S₁} {x x₁ x₂ : Tape K} {pos pos₁ pos₂ : ℤ} {t₁ t₂ : ℕ}
    (h₁ : F₁.Eval lo hi s₁ x pos x₁ pos₁ t₁)
    (h₂ : F₂.Eval lo hi F₂.entry x₁ pos₁ x₂ pos₂ t₂) :
    (F₁.seq F₂).Eval lo hi (seqTarget F₂.entry s₁) x pos x₂ pos₂ (t₁ + t₂) := by
  classical
  induction h₁ with
  | exit x pos =>
    simpa [seqTarget] using eval_seq_inr F₁ F₂ h₂
  | @step s x x₁ pos pos₁ t₁ hband _ ih =>
    have hstep : (F₁.seq F₂).stepState (Sum.inl s) x pos =
        (seqTarget F₂.entry (F₁.stepState s x pos).1,
         (F₁.stepState s x pos).2.1, (F₁.stepState s x pos).2.2) := by
      simp only [stepState, seq, seqTarget]
      cases F₁.inst s with
      | compute op next => cases next <;> rfl
      | branch n p =>
        simp only [BSSFlowInst.map]
        split_ifs
        · cases n <;> rfl
        · cases p <;> rfl
      | shift dir next => cases next <;> rfl
    have hcoords : (F₁.seq F₂).stateCoords (Sum.inl s) = F₁.stateCoords s := by
      simp only [stateCoords, seq]
      cases F₁.inst s <;> rfl
    rw [Nat.succ_add]
    refine .step (hcoords ▸ hband) ?_
    simp only [hstep]
    exact ih h₂

/-- Sequential composition rule for `BSSFlow.RunsTo`. -/
theorem RunsTo.seq [Semiring K] {F₁ : BSSFlow K bo S₁} {F₂ : BSSFlow K bo S₂}
    {x x₁ x₂ : Tape K} {pos pos₁ pos₂ lo hi : ℤ} {t₁ t₂ : ℕ}
    (h₁ : F₁.RunsTo x x₁ pos pos₁ lo hi t₁)
    (h₂ : F₂.RunsTo x₁ x₂ pos₁ pos₂ lo hi t₂) :
    (F₁.seq F₂).RunsTo x x₂ pos pos₂ lo hi (t₁ + t₂) := by
  have heq : (F₁.seq F₂).entry = seqTarget F₂.entry F₁.entry := by
    cases h : F₁.entry <;> simp [BSSFlow.seq, seqTarget, h]
  unfold RunsTo
  rw [heq]
  exact eval_seq_inl F₁ F₂ h₁ h₂

/-- Conditional branch on `bo.branchCond (x 1) (x 2)`: runs `Fneg` if true, `Fpos` if false. -/
def iteBranch (Fneg : BSSFlow K bo S₁) (Fpos : BSSFlow K bo S₂) :
    BSSFlow K bo (Unit ⊕ (S₁ ⊕ S₂)) where
  entry := some (Sum.inl ())
  inst s :=
    match s with
    | Sum.inl () =>
      .branch (Fneg.entry.map (fun a => Sum.inr (Sum.inl a)))
              (Fpos.entry.map (fun b => Sum.inr (Sum.inr b)))
    | Sum.inr (Sum.inl s₁) => (Fneg.inst s₁).map (Option.map (fun a => Sum.inr (Sum.inl a)))
    | Sum.inr (Sum.inr s₂) => (Fpos.inst s₂).map (Option.map (fun b => Sum.inr (Sum.inr b)))

private theorem eval_ite_left [Semiring K] (Fneg : BSSFlow K bo S₁) (Fpos : BSSFlow K bo S₂)
    {lo hi : ℤ} {s₁ : Option S₁} {x x' : Tape K} {pos pos' : ℤ} {t : ℕ}
    (h : Fneg.Eval lo hi s₁ x pos x' pos' t) :
    (iteBranch Fneg Fpos).Eval lo hi
      (s₁.map (fun a => Sum.inr (Sum.inl a))) x pos x' pos' t := by
  classical
  induction h with
  | exit x pos => exact .exit x pos
  | @step s x x' pos pos' t hband _ ih =>
    have hstep : (iteBranch Fneg Fpos).stepState (Sum.inr (Sum.inl s)) x pos =
        ((Fneg.stepState s x pos).1.map (fun a => Sum.inr (Sum.inl a)),
         (Fneg.stepState s x pos).2.1, (Fneg.stepState s x pos).2.2) := by
      simp only [stepState, iteBranch]
      cases Fneg.inst s with
      | compute op next => rfl
      | branch n p => simp only [BSSFlowInst.map]; split_ifs <;> rfl
      | shift dir next => rfl
    have hcoords :
        (iteBranch Fneg Fpos).stateCoords (Sum.inr (Sum.inl s)) = Fneg.stateCoords s := by
      simp only [stateCoords, iteBranch]
      cases Fneg.inst s <;> rfl
    refine .step (hcoords ▸ hband) ?_
    rw [hstep]
    exact ih

private theorem eval_ite_right [Semiring K] (Fneg : BSSFlow K bo S₁) (Fpos : BSSFlow K bo S₂)
    {lo hi : ℤ} {s₂ : Option S₂} {x x' : Tape K} {pos pos' : ℤ} {t : ℕ}
    (h : Fpos.Eval lo hi s₂ x pos x' pos' t) :
    (iteBranch Fneg Fpos).Eval lo hi
      (s₂.map (fun b => Sum.inr (Sum.inr b))) x pos x' pos' t := by
  classical
  induction h with
  | exit x pos => exact .exit x pos
  | @step s x x' pos pos' t hband _ ih =>
    have hstep : (iteBranch Fneg Fpos).stepState (Sum.inr (Sum.inr s)) x pos =
        ((Fpos.stepState s x pos).1.map (fun b => Sum.inr (Sum.inr b)),
         (Fpos.stepState s x pos).2.1, (Fpos.stepState s x pos).2.2) := by
      simp only [stepState, iteBranch]
      cases Fpos.inst s with
      | compute op next => rfl
      | branch n p => simp only [BSSFlowInst.map]; split_ifs <;> rfl
      | shift dir next => rfl
    have hcoords :
        (iteBranch Fneg Fpos).stateCoords (Sum.inr (Sum.inr s)) = Fpos.stateCoords s := by
      simp only [stateCoords, iteBranch]
      cases Fpos.inst s <;> rfl
    refine .step (hcoords ▸ hband) ?_
    rw [hstep]
    exact ih

theorem runsTo_iteBranch_pos [Semiring K] (Fneg : BSSFlow K bo S₁) (Fpos : BSSFlow K bo S₂)
    {x x' : Tape K} {pos pos' lo hi : ℤ} {t : ℕ}
    (hcond : bo.branchCond (x 1) (x 2))
    (hband : lo ≤ pos + 1 ∧ pos + 2 ≤ hi)
    (h : Fneg.RunsTo x x' pos pos' lo hi t) :
    (iteBranch Fneg Fpos).RunsTo x x' pos pos' lo hi (t + 1) := by
  classical
  refine .step (fun j hj => ?_) ?_
  · simp only [stateCoords, iteBranch, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> omega
  · simp only [stepState, iteBranch, hcond, ↓reduceIte]
    exact eval_ite_left Fneg Fpos h

theorem runsTo_iteBranch_neg [Semiring K] (Fneg : BSSFlow K bo S₁) (Fpos : BSSFlow K bo S₂)
    {x x' : Tape K} {pos pos' lo hi : ℤ} {t : ℕ}
    (hcond : ¬ bo.branchCond (x 1) (x 2))
    (hband : lo ≤ pos + 1 ∧ pos + 2 ≤ hi)
    (h : Fpos.RunsTo x x' pos pos' lo hi t) :
    (iteBranch Fneg Fpos).RunsTo x x' pos pos' lo hi (t + 1) := by
  classical
  refine .step (fun j hj => ?_) ?_
  · simp only [stateCoords, iteBranch, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> omega
  · simp only [stepState, iteBranch, hcond, ↓reduceIte]
    exact eval_ite_right Fneg Fpos h

/-- While-loop governed by `bo.branchCond (x 1) (x 2)`: repeats `body` while the branch condition
holds (`trueBranch = true`) or while it fails (`trueBranch = false`). -/
def whileBranch (trueBranch : Bool) (body : BSSFlow K bo S) : BSSFlow K bo (Unit ⊕ S) where
  entry := some (Sum.inl ())
  inst s :=
    match s with
    | Sum.inl () =>
      let loopTarget := match body.entry with
        | some s₀ => some (Sum.inr s₀)
        | none => some (Sum.inl ())
      if trueBranch then .branch loopTarget none else .branch none loopTarget
    | Sum.inr s' =>
      (body.inst s').map fun o =>
        match o with
        | some s'' => some (Sum.inr s'')
        | none => some (Sum.inl ())

private def whileTarget : Option S → Option (Unit ⊕ S)
  | some a => some (Sum.inr a)
  | none => some (Sum.inl ())

private theorem eval_while_body [Semiring K] (tb : Bool) (body : BSSFlow K bo S)
    {lo hi : ℤ} {s : Option S} {x x₁ x₂ : Tape K} {pos pos₁ pos₂ : ℤ} {t₁ t₂ : ℕ}
    (h₁ : body.Eval lo hi s x pos x₁ pos₁ t₁)
    (h₂ : (whileBranch tb body).Eval lo hi (some (Sum.inl ())) x₁ pos₁ x₂ pos₂ t₂) :
    (whileBranch tb body).Eval lo hi (whileTarget s) x pos x₂ pos₂ (t₁ + t₂) := by
  classical
  induction h₁ with
  | exit x pos => simpa [whileTarget] using h₂
  | @step s x x₁ pos pos₁ t₁ hband _ ih =>
    have hstep : (whileBranch tb body).stepState (Sum.inr s) x pos =
        (whileTarget (body.stepState s x pos).1,
         (body.stepState s x pos).2.1, (body.stepState s x pos).2.2) := by
      simp only [stepState, whileBranch, whileTarget]
      cases body.inst s with
      | compute op next => cases next <;> rfl
      | branch n p =>
        simp only [BSSFlowInst.map]
        split_ifs
        · cases n <;> rfl
        · cases p <;> rfl
      | shift dir next => cases next <;> rfl
    have hcoords : (whileBranch tb body).stateCoords (Sum.inr s) = body.stateCoords s := by
      simp only [stateCoords, whileBranch]
      cases body.inst s <;> rfl
    rw [Nat.succ_add]
    refine .step (hcoords ▸ hband) ?_
    simp only [hstep]
    exact ih h₂

/-- Exit rule for `whileBranch true`: stops in 1 step when `¬ branchCond (x 1) (x 2)`. -/
theorem runsTo_whileBranch_true_exit [Semiring K] (body : BSSFlow K bo S)
    {x : Tape K} {pos lo hi : ℤ} (hcond : ¬ bo.branchCond (x 1) (x 2))
    (hband : lo ≤ pos + 1 ∧ pos + 2 ≤ hi) :
    (whileBranch true body).RunsTo x x pos pos lo hi 1 := by
  classical
  let _ := body
  refine .step (fun j hj => ?_) ?_
  · simp only [stateCoords, whileBranch, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> omega
  · simp only [stepState, whileBranch, ↓reduceIte, hcond]
    exact .exit x pos

/-- Step rule for `whileBranch true`: executes `body` and loops when `branchCond (x 1) (x 2)`. -/
theorem runsTo_whileBranch_true_step [Semiring K] (body : BSSFlow K bo S)
    {x x₁ x₂ : Tape K} {pos pos₁ pos₂ lo hi : ℤ} {t₁ t₂ : ℕ}
    (hcond : bo.branchCond (x 1) (x 2))
    (hband : lo ≤ pos + 1 ∧ pos + 2 ≤ hi)
    (h₁ : body.RunsTo x x₁ pos pos₁ lo hi t₁)
    (h₂ : (whileBranch true body).RunsTo x₁ x₂ pos₁ pos₂ lo hi t₂) :
    (whileBranch true body).RunsTo x x₂ pos pos₂ lo hi (t₁ + t₂ + 1) := by
  classical
  refine .step (fun j hj => ?_) ?_
  · simp only [stateCoords, whileBranch, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> omega
  · have hstep : (whileBranch true body).stepState (Sum.inl ()) x pos =
        (whileTarget body.entry, x, pos) := by
      simp only [stepState, whileBranch, ↓reduceIte, hcond]
      cases body.entry <;> rfl
    simp only [hstep]
    exact eval_while_body true body h₁ h₂

/-- Exit rule for `whileBranch false`: stops in 1 step when `branchCond (x 1) (x 2)`. -/
theorem runsTo_whileBranch_false_exit [Semiring K] (body : BSSFlow K bo S)
    {x : Tape K} {pos lo hi : ℤ} (hcond : bo.branchCond (x 1) (x 2))
    (hband : lo ≤ pos + 1 ∧ pos + 2 ≤ hi) :
    (whileBranch false body).RunsTo x x pos pos lo hi 1 := by
  classical
  let _ := body
  refine .step (fun j hj => ?_) ?_
  · simp only [stateCoords, whileBranch, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> omega
  · simp only [stepState, whileBranch, Bool.false_eq_true, ↓reduceIte, hcond]
    exact .exit x pos

/-- Step rule for `whileBranch false`: executes `body` and loops when `¬ branchCond (x 1) (x 2)`. -/
theorem runsTo_whileBranch_false_step [Semiring K] (body : BSSFlow K bo S)
    {x x₁ x₂ : Tape K} {pos pos₁ pos₂ lo hi : ℤ} {t₁ t₂ : ℕ}
    (hcond : ¬ bo.branchCond (x 1) (x 2))
    (hband : lo ≤ pos + 1 ∧ pos + 2 ≤ hi)
    (h₁ : body.RunsTo x x₁ pos pos₁ lo hi t₁)
    (h₂ : (whileBranch false body).RunsTo x₁ x₂ pos₁ pos₂ lo hi t₂) :
    (whileBranch false body).RunsTo x x₂ pos pos₂ lo hi (t₁ + t₂ + 1) := by
  classical
  refine .step (fun j hj => ?_) ?_
  · simp only [stateCoords, whileBranch, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> omega
  · have hstep : (whileBranch false body).stepState (Sum.inl ()) x pos =
        (whileTarget body.entry, x, pos) := by
      simp only [stepState, whileBranch, Bool.false_eq_true, ↓reduceIte, hcond]
      cases body.entry <;> rfl
    simp only [hstep]
    exact eval_while_body false body h₁ h₂

/-- Two-step copy `x_i ← x_j` (when `i ≠ j`: `x_i ← 0; x_i ← x_j + x_i`). -/
def copy [Semiring K] (i j : ℤ) : BSSFlow K bo (Unit ⊕ Unit) :=
  (compute (.const i 0)).seq (compute (.add i j i))

/-- When `i ≠ j`, `copy i j` sets coordinate `i` to `x j` in 2 steps without altering any other
coordinate. -/
theorem runsTo_copy [Semiring K] {i j : ℤ} (hne : i ≠ j) (x : Tape K) (pos lo hi : ℤ)
    (hiB : lo ≤ pos + i ∧ pos + i ≤ hi) (hjB : lo ≤ pos + j ∧ pos + j ≤ hi) :
    (copy (K := K) (bo := bo) i j).RunsTo x (tapeSet x i (x j)) pos pos lo hi 2 := by
  have h1 : (compute (bo := bo) (.const i (0 : K))).RunsTo x (tapeSet x i 0) pos pos lo hi 1 := by
    simpa only [BSSCompOp.apply_const] using
      runsTo_compute (bo := bo) (.const i (0 : K)) x pos lo hi fun c hc => by
        simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hc
        subst hc
        exact hiB
  have h2 : (compute (bo := bo) (.add i j i)).RunsTo (tapeSet x i 0) (tapeSet x i (x j))
      pos pos lo hi 1 := by
    have heq : (BSSCompOp.add i j i).apply (tapeSet x i 0) = tapeSet x i (x j) := by
      ext c
      by_cases hci : c = i
      · subst hci
        simp [BSSCompOp.apply_add, tapeSet_apply, hne.symm]
      · simp [BSSCompOp.apply_add, tapeSet_apply, hci]
    rw [← heq]
    exact runsTo_compute _ _ _ _ _ fun c hc => by
      simp only [BSSCompOp.coords_add, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> assumption
  exact h1.seq h2

/-- Shift left `n` times in `n` steps (using `Fin n` states). -/
def shiftLeftN (n : ℕ) : BSSFlow K bo (Fin n) where
  entry := if h : 0 < n then some ⟨0, h⟩ else none
  inst i := .shift .left (if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none)

/-- Shift right `n` times in `n` steps (using `Fin n` states). -/
def shiftRightN (n : ℕ) : BSSFlow K bo (Fin n) where
  entry := if h : 0 < n then some ⟨0, h⟩ else none
  inst i := .shift .right (if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none)

private theorem eval_shiftLeftN_from [Semiring K] (n k : ℕ) (hk : k ≤ n) (x : Tape K)
    (pos lo hi : ℤ) (hband : lo ≤ pos ∧ pos + (n - k : ℕ) ≤ hi) :
    (shiftLeftN (K := K) (bo := bo) n).Eval lo hi
      (if h : k < n then some ⟨k, h⟩ else none) x pos
      (shiftBy (n - k : ℕ) x) (pos + (n - k : ℕ)) (n - k) := by
  induction hrem : n - k generalizing k x pos with
  | zero =>
    have hkn : ¬ k < n := by omega
    simp only [hkn, ↓reduceDIte, Nat.cast_zero, shiftBy_zero, add_zero]
    exact .exit x pos
  | succ r ih =>
    have hklt : k < n := by omega
    simp only [hklt, ↓reduceDIte]
    refine .step (fun j hj => ?_) ?_
    · simp only [stateCoords, shiftLeftN, Finset.mem_singleton] at hj
      subst hj
      omega
    · simp only [stepState, shiftLeftN, BSSShiftDir.apply_left, BSSShiftDir.delta_left]
      have hsub := ih (k + 1) (by omega) (shiftLeft x) (pos + 1) (by omega) (by omega)
      have heq1 : shiftBy (r : ℕ) (shiftLeft x) = shiftBy ((r + 1 : ℕ) : ℤ) x := by
        rw [shiftLeft_eq_shiftBy, shiftBy_shiftBy]
        rfl
      have heq2 : pos + 1 + (r : ℕ) = pos + ((r + 1 : ℕ) : ℤ) := by omega
      rw [heq1, heq2] at hsub
      exact hsub

theorem runsTo_shiftLeftN [Semiring K] (n : ℕ) (x : Tape K) (pos lo hi : ℤ)
    (hband : lo ≤ pos ∧ pos + n ≤ hi) :
    (shiftLeftN (K := K) (bo := bo) n).RunsTo x (shiftBy n x) pos (pos + n) lo hi n := by
  simpa [RunsTo, shiftLeftN] using
    eval_shiftLeftN_from (K := K) (bo := bo) n 0 (Nat.zero_le n) x pos lo hi (by simpa using hband)

private theorem eval_shiftRightN_from [Semiring K] (n k : ℕ) (hk : k ≤ n) (x : Tape K)
    (pos lo hi : ℤ) (hband : lo + (n - k : ℕ) ≤ pos ∧ pos ≤ hi) :
    (shiftRightN (K := K) (bo := bo) n).Eval lo hi
      (if h : k < n then some ⟨k, h⟩ else none) x pos
      (shiftBy (-(n - k : ℕ)) x) (pos - (n - k : ℕ)) (n - k) := by
  induction hrem : n - k generalizing k x pos with
  | zero =>
    have hkn : ¬ k < n := by omega
    simp only [hkn, ↓reduceDIte, Nat.cast_zero, neg_zero, shiftBy_zero, sub_zero]
    exact .exit x pos
  | succ r ih =>
    have hklt : k < n := by omega
    simp only [hklt, ↓reduceDIte]
    refine .step (fun j hj => ?_) ?_
    · simp only [stateCoords, shiftRightN, Finset.mem_singleton] at hj
      subst hj
      omega
    · simp only [stepState, shiftRightN, BSSShiftDir.apply_right, BSSShiftDir.delta_right]
      have hsub := ih (k + 1) (by omega) (shiftRight x) (pos + -1) (by omega) (by omega)
      have heq1 : shiftBy (-(r : ℕ)) (shiftRight x) = shiftBy (-((r + 1 : ℕ) : ℤ)) x := by
        rw [shiftRight_eq_shiftBy, shiftBy_shiftBy]
        congr 1
        omega
      have heq2 : pos + -1 - (r : ℕ) = pos - ((r + 1 : ℕ) : ℤ) := by omega
      rw [heq1, heq2] at hsub
      exact hsub

theorem runsTo_shiftRightN [Semiring K] (n : ℕ) (x : Tape K) (pos lo hi : ℤ)
    (hband : lo + n ≤ pos ∧ pos ≤ hi) :
    (shiftRightN (K := K) (bo := bo) n).RunsTo x (shiftBy (-n) x) pos (pos - n) lo hi n := by
  simpa [RunsTo, shiftRightN] using
    eval_shiftRightN_from (K := K) (bo := bo) n 0 (Nat.zero_le n) x pos lo hi (by simpa using hband)

/-- Reset scratch cells `1` and `2` to `0` in 2 steps. -/
def clearScratch [Semiring K] : BSSFlow K bo (Unit ⊕ Unit) :=
  (compute (.const 1 (0 : K))).seq (compute (.const 2 (0 : K)))

theorem runsTo_clearScratch [Semiring K] (x : Tape K) (pos lo hi : ℤ)
    (hband : lo ≤ pos + 1 ∧ pos + 2 ≤ hi) :
    (clearScratch (K := K) (bo := bo)).RunsTo x (tapeSet (tapeSet x 1 0) 2 0) pos pos lo hi 2 := by
  have h1 : (compute (bo := bo) (.const 1 (0 : K))).RunsTo x (tapeSet x 1 0) pos pos lo hi 1 := by
    simpa only [BSSCompOp.apply_const] using
      runsTo_compute (K := K) (bo := bo) (.const 1 0) x pos lo hi (fun j hj => by
        simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hj; subst hj; omega)
  have h2 : (compute (bo := bo) (.const 2 (0 : K))).RunsTo (tapeSet x 1 0)
      (tapeSet (tapeSet x 1 0) 2 0) pos pos lo hi 1 := by
    simpa only [BSSCompOp.apply_const] using
      runsTo_compute (K := K) (bo := bo) (.const 2 0) (tapeSet x 1 0) pos lo hi (fun j hj => by
        simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hj; subst hj; omega)
  exact h1.seq h2

/-- State type of `iteEqScratch`. -/
abbrev IteEqScratchState (S₁ S₂ : Type) : Type :=
  ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ⊕
    (Unit ⊕
      ((((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ⊕
        (Unit ⊕ (((Unit ⊕ Unit) ⊕ S₁) ⊕ ((Unit ⊕ Unit) ⊕ S₂)))) ⊕
       ((Unit ⊕ Unit) ⊕ S₂)))

/-- Branch on `x i = x j` using scratch cells `1` and `2` (`i, j ∉ {1, 2}`), working uniformly in
both unordered and ordered modes via `a = b ↔ branchCond a b ∧ branchCond b a`. Both branches
receive the tape with `x 1 = 0` and `x 2 = 0` and all other coordinates unchanged. -/
def iteEqScratch [Semiring K] (i j : ℤ) (Ftrue : BSSFlow K bo S₁) (Ffalse : BSSFlow K bo S₂) :
    BSSFlow K bo (IteEqScratchState S₁ S₂) :=
  let load12 := (copy (K := K) (bo := bo) 1 i).seq (copy (K := K) (bo := bo) 2 j)
  let load21 := (copy (K := K) (bo := bo) 1 j).seq (copy (K := K) (bo := bo) 2 i)
  load12.seq (iteBranch
    (load21.seq (iteBranch ((clearScratch (K := K) (bo := bo)).seq Ftrue)
                           ((clearScratch (K := K) (bo := bo)).seq Ffalse)))
    ((clearScratch (K := K) (bo := bo)).seq Ffalse))

theorem runsTo_iteEqScratch [Semiring K] {i j : ℤ}
    (hi1 : i ≠ 1) (hi2 : i ≠ 2) (hj1 : j ≠ 1) (hj2 : j ≠ 2)
    (Ftrue : BSSFlow K bo S₁) (Ffalse : BSSFlow K bo S₂)
    {x x' : Tape K} {pos pos' lo hi : ℤ} {t : ℕ}
    (h12 : lo ≤ pos + 1 ∧ pos + 2 ≤ hi)
    (hiB : lo ≤ pos + i ∧ pos + i ≤ hi)
    (hjB : lo ≤ pos + j ∧ pos + j ≤ hi)
    (htrue : x i = x j → Ftrue.RunsTo (tapeSet (tapeSet x 1 0) 2 0) x' pos pos' lo hi t)
    (hfalse : x i ≠ x j → Ffalse.RunsTo (tapeSet (tapeSet x 1 0) 2 0) x' pos pos' lo hi t) :
    ∃ t' ≤ t + 12, (iteEqScratch i j Ftrue Ffalse).RunsTo x x' pos pos' lo hi t' := by
  let load21 := (copy (K := K) (bo := bo) 1 j).seq (copy (K := K) (bo := bo) 2 i)
  let bTrue := (clearScratch (K := K) (bo := bo)).seq Ftrue
  let bFalse := (clearScratch (K := K) (bo := bo)).seq Ffalse
  have hcopy12 : ((copy (K := K) (bo := bo) 1 i).seq (copy (K := K) (bo := bo) 2 j)).RunsTo
      x (tapeSet (tapeSet x 1 (x i)) 2 (x j)) pos pos lo hi 4 := by
    have c1 := runsTo_copy (K := K) (bo := bo) hi1.symm x pos lo hi (by omega) hiB
    have c2 := runsTo_copy (K := K) (bo := bo) hj2.symm (tapeSet x 1 (x i)) pos lo hi (by omega) hjB
    have hxj : tapeSet x 1 (x i) j = x j := tapeSet_apply_ne x hj1 (x i)
    rw [hxj] at c2
    exact c1.seq c2
  have hclear_eq (a b : K) :
      tapeSet (tapeSet (tapeSet (tapeSet x 1 a) 2 b) 1 0) 2 0 =
        tapeSet (tapeSet x 1 0) 2 0 := by
    ext c
    simp only [tapeSet_apply]
    split_ifs <;> rfl
  by_cases hcond1 : bo.branchCond (x i) (x j)
  · have hcond1' : bo.branchCond (tapeSet (tapeSet x 1 (x i)) 2 (x j) 1)
        (tapeSet (tapeSet x 1 (x i)) 2 (x j) 2) := by
      have h1 : tapeSet (tapeSet x 1 (x i)) 2 (x j) 1 = x i := by simp [tapeSet_apply]
      have h2 : tapeSet (tapeSet x 1 (x i)) 2 (x j) 2 = x j := by simp
      rw [h1, h2]; exact hcond1
    have hcopy21 : load21.RunsTo (tapeSet (tapeSet x 1 (x i)) 2 (x j))
        (tapeSet (tapeSet x 1 (x j)) 2 (x i)) pos pos lo hi 4 := by
      have c1 := runsTo_copy (K := K) (bo := bo) hj1.symm
        (tapeSet (tapeSet x 1 (x i)) 2 (x j)) pos lo hi (by omega) hjB
      have hxj : tapeSet (tapeSet x 1 (x i)) 2 (x j) j = x j := by
        rw [tapeSet_apply_ne _ hj2, tapeSet_apply_ne _ hj1]
      rw [hxj] at c1
      have c2 := runsTo_copy (K := K) (bo := bo) hi2.symm
        (tapeSet (tapeSet (tapeSet x 1 (x i)) 2 (x j)) 1 (x j)) pos lo hi (by omega) hiB
      have hxi : tapeSet (tapeSet (tapeSet x 1 (x i)) 2 (x j)) 1 (x j) i = x i := by
        rw [tapeSet_apply_ne _ hi1, tapeSet_apply_ne _ hi2, tapeSet_apply_ne _ hi1]
      rw [hxi] at c2
      have hfinal : tapeSet (tapeSet (tapeSet (tapeSet x 1 (x i)) 2 (x j)) 1 (x j)) 2 (x i) =
          tapeSet (tapeSet x 1 (x j)) 2 (x i) := by
        ext c; simp only [tapeSet_apply]; split_ifs <;> rfl
      rw [hfinal] at c2
      exact c1.seq c2
    by_cases hcond2 : bo.branchCond (x j) (x i)
    · have heq : x i = x j := (bo.eq_iff_branchCond_and (x i) (x j)).mpr ⟨hcond1, hcond2⟩
      have hcond2' : bo.branchCond (tapeSet (tapeSet x 1 (x j)) 2 (x i) 1)
          (tapeSet (tapeSet x 1 (x j)) 2 (x i) 2) := by
        have h1 : tapeSet (tapeSet x 1 (x j)) 2 (x i) 1 = x j := by simp [tapeSet_apply]
        have h2 : tapeSet (tapeSet x 1 (x j)) 2 (x i) 2 = x i := by simp
        rw [h1, h2]; exact hcond2
      have hcl := runsTo_clearScratch (K := K) (bo := bo)
        (tapeSet (tapeSet x 1 (x j)) 2 (x i)) pos lo hi h12
      rw [hclear_eq] at hcl
      have hinner := runsTo_iteBranch_pos bTrue bFalse hcond2' h12 (hcl.seq (htrue heq))
      have houter :=
        runsTo_iteBranch_pos (load21.seq (iteBranch bTrue bFalse)) bFalse hcond1' h12
          (hcopy21.seq hinner)
      exact ⟨4 + (4 + (2 + t + 1) + 1), by omega, hcopy12.seq houter⟩
    · have hne : x i ≠ x j := fun h => hcond2 ((bo.eq_iff_branchCond_and (x i) (x j)).mp h).2
      have hcond2' : ¬ bo.branchCond (tapeSet (tapeSet x 1 (x j)) 2 (x i) 1)
          (tapeSet (tapeSet x 1 (x j)) 2 (x i) 2) := by
        have h1 : tapeSet (tapeSet x 1 (x j)) 2 (x i) 1 = x j := by simp [tapeSet_apply]
        have h2 : tapeSet (tapeSet x 1 (x j)) 2 (x i) 2 = x i := by simp
        rw [h1, h2]; exact hcond2
      have hcl := runsTo_clearScratch (K := K) (bo := bo)
        (tapeSet (tapeSet x 1 (x j)) 2 (x i)) pos lo hi h12
      rw [hclear_eq] at hcl
      have hinner := runsTo_iteBranch_neg bTrue bFalse hcond2' h12 (hcl.seq (hfalse hne))
      have houter :=
        runsTo_iteBranch_pos (load21.seq (iteBranch bTrue bFalse)) bFalse hcond1' h12
          (hcopy21.seq hinner)
      exact ⟨4 + (4 + (2 + t + 1) + 1), by omega, hcopy12.seq houter⟩
  · have hne : x i ≠ x j := fun h => hcond1 ((bo.eq_iff_branchCond_and (x i) (x j)).mp h).1
    have hcond1' : ¬ bo.branchCond (tapeSet (tapeSet x 1 (x i)) 2 (x j) 1)
        (tapeSet (tapeSet x 1 (x i)) 2 (x j) 2) := by
      have h1 : tapeSet (tapeSet x 1 (x i)) 2 (x j) 1 = x i := by simp [tapeSet_apply]
      have h2 : tapeSet (tapeSet x 1 (x i)) 2 (x j) 2 = x j := by simp
      rw [h1, h2]; exact hcond1
    have hcl := runsTo_clearScratch (K := K) (bo := bo)
      (tapeSet (tapeSet x 1 (x i)) 2 (x j)) pos lo hi h12
    rw [hclear_eq] at hcl
    have houter :=
      runsTo_iteBranch_neg (load21.seq (iteBranch bTrue bFalse)) bFalse hcond1' h12
        (hcl.seq (hfalse hne))
    exact ⟨4 + (2 + t + 1), by omega, hcopy12.seq houter⟩

/-- State type of `iteEqConstScratch`. -/
abbrev IteEqConstScratchState (S₁ S₂ : Type) : Type :=
  ((Unit ⊕ Unit) ⊕ Unit) ⊕
    (Unit ⊕
      (((Unit ⊕ (Unit ⊕ Unit)) ⊕
        (Unit ⊕ (((Unit ⊕ Unit) ⊕ S₁) ⊕ ((Unit ⊕ Unit) ⊕ S₂)))) ⊕
       ((Unit ⊕ Unit) ⊕ S₂)))

/-- Branch on `x i = c` using scratch cells `1` and `2` (`i ∉ {1, 2}`), working uniformly in both
unordered and ordered modes and leaving `x 1 = 0, x 2 = 0` on entry to both branches. -/
def iteEqConstScratch [Semiring K] (i : ℤ) (c : K) (Ftrue : BSSFlow K bo S₁)
    (Ffalse : BSSFlow K bo S₂) : BSSFlow K bo (IteEqConstScratchState S₁ S₂) :=
  let load12 := (copy (K := K) (bo := bo) 1 i).seq (compute (.const 2 c))
  let load21 := (compute (.const 1 c)).seq (copy (K := K) (bo := bo) 2 i)
  load12.seq (iteBranch
    (load21.seq (iteBranch ((clearScratch (K := K) (bo := bo)).seq Ftrue)
                           ((clearScratch (K := K) (bo := bo)).seq Ffalse)))
    ((clearScratch (K := K) (bo := bo)).seq Ffalse))

theorem runsTo_iteEqConstScratch [Semiring K] {i : ℤ} (hi1 : i ≠ 1) (hi2 : i ≠ 2) (c : K)
    (Ftrue : BSSFlow K bo S₁) (Ffalse : BSSFlow K bo S₂)
    {x x' : Tape K} {pos pos' lo hi : ℤ} {t : ℕ}
    (h12 : lo ≤ pos + 1 ∧ pos + 2 ≤ hi)
    (hiB : lo ≤ pos + i ∧ pos + i ≤ hi)
    (htrue : x i = c → Ftrue.RunsTo (tapeSet (tapeSet x 1 0) 2 0) x' pos pos' lo hi t)
    (hfalse : x i ≠ c → Ffalse.RunsTo (tapeSet (tapeSet x 1 0) 2 0) x' pos pos' lo hi t) :
    ∃ t' ≤ t + 10, (iteEqConstScratch i c Ftrue Ffalse).RunsTo x x' pos pos' lo hi t' := by
  let load21 := (compute (bo := bo) (.const 1 c)).seq (copy (K := K) (bo := bo) 2 i)
  let bTrue := (clearScratch (K := K) (bo := bo)).seq Ftrue
  let bFalse := (clearScratch (K := K) (bo := bo)).seq Ffalse
  have hcopy12 : ((copy (K := K) (bo := bo) 1 i).seq (compute (.const 2 c))).RunsTo
      x (tapeSet (tapeSet x 1 (x i)) 2 c) pos pos lo hi 3 := by
    have c1 := runsTo_copy (K := K) (bo := bo) hi1.symm x pos lo hi (by omega) hiB
    have c2 : (compute (bo := bo) (.const 2 c)).RunsTo (tapeSet x 1 (x i))
        (tapeSet (tapeSet x 1 (x i)) 2 c) pos pos lo hi 1 := by
      simpa only [BSSCompOp.apply_const] using
        runsTo_compute (K := K) (bo := bo) (.const 2 c) (tapeSet x 1 (x i)) pos lo hi
          (fun j hj => by
            simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hj; subst hj; omega)
    exact c1.seq c2
  have hclear_eq (a b : K) :
      tapeSet (tapeSet (tapeSet (tapeSet x 1 a) 2 b) 1 0) 2 0 =
        tapeSet (tapeSet x 1 0) 2 0 := by
    ext d; simp only [tapeSet_apply]; split_ifs <;> rfl
  by_cases hcond1 : bo.branchCond (x i) c
  · have hcond1' : bo.branchCond (tapeSet (tapeSet x 1 (x i)) 2 c 1)
        (tapeSet (tapeSet x 1 (x i)) 2 c 2) := by
      have h1 : tapeSet (tapeSet x 1 (x i)) 2 c 1 = x i := by simp [tapeSet_apply]
      have h2 : tapeSet (tapeSet x 1 (x i)) 2 c 2 = c := by simp
      rw [h1, h2]; exact hcond1
    have hcopy21 : load21.RunsTo (tapeSet (tapeSet x 1 (x i)) 2 c)
        (tapeSet (tapeSet x 1 c) 2 (x i)) pos pos lo hi 3 := by
      have c1 : (compute (bo := bo) (.const 1 c)).RunsTo (tapeSet (tapeSet x 1 (x i)) 2 c)
          (tapeSet (tapeSet (tapeSet x 1 (x i)) 2 c) 1 c) pos pos lo hi 1 := by
        simpa only [BSSCompOp.apply_const] using
          runsTo_compute (K := K) (bo := bo) (.const 1 c)
            (tapeSet (tapeSet x 1 (x i)) 2 c) pos lo hi
            (fun j hj => by
              simp only [BSSCompOp.coords_const, Finset.mem_singleton] at hj; subst hj; omega)
      have c2 := runsTo_copy (K := K) (bo := bo) hi2.symm
        (tapeSet (tapeSet (tapeSet x 1 (x i)) 2 c) 1 c) pos lo hi (by omega) hiB
      have hxi : tapeSet (tapeSet (tapeSet x 1 (x i)) 2 c) 1 c i = x i := by
        rw [tapeSet_apply_ne _ hi1, tapeSet_apply_ne _ hi2, tapeSet_apply_ne _ hi1]
      rw [hxi] at c2
      have hfinal : tapeSet (tapeSet (tapeSet (tapeSet x 1 (x i)) 2 c) 1 c) 2 (x i) =
          tapeSet (tapeSet x 1 c) 2 (x i) := by
        ext d; simp only [tapeSet_apply]; split_ifs <;> rfl
      rw [hfinal] at c2
      exact c1.seq c2
    by_cases hcond2 : bo.branchCond c (x i)
    · have heq : x i = c := (bo.eq_iff_branchCond_and (x i) c).mpr ⟨hcond1, hcond2⟩
      have hcond2' : bo.branchCond (tapeSet (tapeSet x 1 c) 2 (x i) 1)
          (tapeSet (tapeSet x 1 c) 2 (x i) 2) := by
        have h1 : tapeSet (tapeSet x 1 c) 2 (x i) 1 = c := by simp [tapeSet_apply]
        have h2 : tapeSet (tapeSet x 1 c) 2 (x i) 2 = x i := by simp
        rw [h1, h2]; exact hcond2
      have hcl := runsTo_clearScratch (K := K) (bo := bo)
        (tapeSet (tapeSet x 1 c) 2 (x i)) pos lo hi h12
      rw [hclear_eq] at hcl
      have hinner := runsTo_iteBranch_pos bTrue bFalse hcond2' h12 (hcl.seq (htrue heq))
      have houter :=
        runsTo_iteBranch_pos (load21.seq (iteBranch bTrue bFalse)) bFalse hcond1' h12
          (hcopy21.seq hinner)
      exact ⟨3 + (3 + (2 + t + 1) + 1), by omega, hcopy12.seq houter⟩
    · have hne : x i ≠ c := fun h => hcond2 ((bo.eq_iff_branchCond_and (x i) c).mp h).2
      have hcond2' : ¬ bo.branchCond (tapeSet (tapeSet x 1 c) 2 (x i) 1)
          (tapeSet (tapeSet x 1 c) 2 (x i) 2) := by
        have h1 : tapeSet (tapeSet x 1 c) 2 (x i) 1 = c := by simp [tapeSet_apply]
        have h2 : tapeSet (tapeSet x 1 c) 2 (x i) 2 = x i := by simp
        rw [h1, h2]; exact hcond2
      have hcl := runsTo_clearScratch (K := K) (bo := bo)
        (tapeSet (tapeSet x 1 c) 2 (x i)) pos lo hi h12
      rw [hclear_eq] at hcl
      have hinner := runsTo_iteBranch_neg bTrue bFalse hcond2' h12 (hcl.seq (hfalse hne))
      have houter :=
        runsTo_iteBranch_pos (load21.seq (iteBranch bTrue bFalse)) bFalse hcond1' h12
          (hcopy21.seq hinner)
      exact ⟨3 + (3 + (2 + t + 1) + 1), by omega, hcopy12.seq houter⟩
  · have hne : x i ≠ c := fun h => hcond1 ((bo.eq_iff_branchCond_and (x i) c).mp h).1
    have hcond1' : ¬ bo.branchCond (tapeSet (tapeSet x 1 (x i)) 2 c 1)
        (tapeSet (tapeSet x 1 (x i)) 2 c 2) := by
      have h1 : tapeSet (tapeSet x 1 (x i)) 2 c 1 = x i := by simp [tapeSet_apply]
      have h2 : tapeSet (tapeSet x 1 (x i)) 2 c 2 = c := by simp
      rw [h1, h2]; exact hcond1
    have hcl := runsTo_clearScratch (K := K) (bo := bo)
      (tapeSet (tapeSet x 1 (x i)) 2 c) pos lo hi h12
    rw [hclear_eq] at hcl
    have houter :=
      runsTo_iteBranch_neg (load21.seq (iteBranch bTrue bFalse)) bFalse hcond1' h12
        (hcl.seq (hfalse hne))
    exact ⟨3 + (2 + t + 1), by omega, hcopy12.seq houter⟩

/-- State type of `iteCondScratch`. -/
abbrev IteCondScratchState (S₁ S₂ : Type) : Type :=
  ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ⊕
    (Unit ⊕ (((Unit ⊕ Unit) ⊕ S₁) ⊕ ((Unit ⊕ Unit) ⊕ S₂)))

/-- Branch on `bo.branchCond (x i) (x j)` using scratch cells `1` and `2` (`i, j ∉ {1, 2}`),
leaving `x 1 = 0, x 2 = 0` on entry to both branches. -/
def iteCondScratch [Semiring K] (i j : ℤ) (Ftrue : BSSFlow K bo S₁) (Ffalse : BSSFlow K bo S₂) :
    BSSFlow K bo (IteCondScratchState S₁ S₂) :=
  ((copy (K := K) (bo := bo) 1 i).seq (copy (K := K) (bo := bo) 2 j)).seq
    (iteBranch ((clearScratch (K := K) (bo := bo)).seq Ftrue)
               ((clearScratch (K := K) (bo := bo)).seq Ffalse))

theorem runsTo_iteCondScratch [Semiring K] {i j : ℤ}
    (hi1 : i ≠ 1) (hj1 : j ≠ 1) (hj2 : j ≠ 2)
    (Ftrue : BSSFlow K bo S₁) (Ffalse : BSSFlow K bo S₂)
    {x x' : Tape K} {pos pos' lo hi : ℤ} {t : ℕ}
    (h12 : lo ≤ pos + 1 ∧ pos + 2 ≤ hi)
    (hiB : lo ≤ pos + i ∧ pos + i ≤ hi)
    (hjB : lo ≤ pos + j ∧ pos + j ≤ hi)
    (htrue : bo.branchCond (x i) (x j) →
      Ftrue.RunsTo (tapeSet (tapeSet x 1 0) 2 0) x' pos pos' lo hi t)
    (hfalse : ¬ bo.branchCond (x i) (x j) →
      Ffalse.RunsTo (tapeSet (tapeSet x 1 0) 2 0) x' pos pos' lo hi t) :
    (iteCondScratch i j Ftrue Ffalse).RunsTo x x' pos pos' lo hi (t + 7) := by
  let bTrue := (clearScratch (K := K) (bo := bo)).seq Ftrue
  let bFalse := (clearScratch (K := K) (bo := bo)).seq Ffalse
  have hcopy12 : ((copy (K := K) (bo := bo) 1 i).seq (copy (K := K) (bo := bo) 2 j)).RunsTo
      x (tapeSet (tapeSet x 1 (x i)) 2 (x j)) pos pos lo hi 4 := by
    have c1 := runsTo_copy (K := K) (bo := bo) hi1.symm x pos lo hi (by omega) hiB
    have c2 := runsTo_copy (K := K) (bo := bo) hj2.symm (tapeSet x 1 (x i)) pos lo hi (by omega) hjB
    have hxj : tapeSet x 1 (x i) j = x j := tapeSet_apply_ne x hj1 (x i)
    rw [hxj] at c2
    exact c1.seq c2
  have hclear_eq :
      tapeSet (tapeSet (tapeSet (tapeSet x 1 (x i)) 2 (x j)) 1 0) 2 0 =
        tapeSet (tapeSet x 1 0) 2 0 := by
    ext d; simp only [tapeSet_apply]; split_ifs <;> rfl
  have hcl := runsTo_clearScratch (K := K) (bo := bo)
    (tapeSet (tapeSet x 1 (x i)) 2 (x j)) pos lo hi h12
  rw [hclear_eq] at hcl
  have h1 : tapeSet (tapeSet x 1 (x i)) 2 (x j) 1 = x i := by simp [tapeSet_apply]
  have h2 : tapeSet (tapeSet x 1 (x i)) 2 (x j) 2 = x j := by simp
  by_cases hcond : bo.branchCond (x i) (x j)
  · have hcond' : bo.branchCond (tapeSet (tapeSet x 1 (x i)) 2 (x j) 1)
        (tapeSet (tapeSet x 1 (x i)) 2 (x j) 2) := by rw [h1, h2]; exact hcond
    have hres := hcopy12.seq (runsTo_iteBranch_pos bTrue bFalse hcond' h12 (hcl.seq (htrue hcond)))
    unfold iteCondScratch
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
  · have hcond' : ¬ bo.branchCond (tapeSet (tapeSet x 1 (x i)) 2 (x j) 1)
        (tapeSet (tapeSet x 1 (x i)) 2 (x j) 2) := by rw [h1, h2]; exact hcond
    have hres := hcopy12.seq (runsTo_iteBranch_neg bTrue bFalse hcond' h12 (hcl.seq (hfalse hcond)))
    unfold iteCondScratch
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

end BSSFlow

end Papers.arxiv_2502_12939
