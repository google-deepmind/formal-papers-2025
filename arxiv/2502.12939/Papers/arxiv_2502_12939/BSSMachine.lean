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

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Finset.Interval
public import Papers.arxiv_2502_12939.Semirings
import Mathlib.Data.Fintype.Sum

/-!
# BSS Machines over Semirings (`BSS_K`)

This module formalizes Blum–Shub–Smale machines generalized to arbitrary (ordered) semirings `K`
(`main.tex:293-377`, Definition `def:BSSK`): the bi-infinite finitely supported state space
`K_*` (`ℤ →₀ K`), left and right shifts `σ_l` and `σ_r`, the five node types, the input and output
mappings `g_I` and `g_O`, operational semantics, deterministic time and space complexity, the
complexity classes `P_K` and `PSPACE_K`, and a compositional flowchart builder `BSSFlow` that
compiles structured control-flow graphs into `Fin N`-indexed `BSSMachine`s.

## Main definitions

* `Papers.arxiv_2502_12939.Tape`: bi-infinite state space `K_* := ℤ →₀ K` (`main.tex:295`).
* `Papers.arxiv_2502_12939.shiftLeft`, `shiftRight`, `shiftBy`: tape shifts (`main.tex:301`).
* `Papers.arxiv_2502_12939.inputMap`, `outputMap`: BSS input/output maps `g_I`, `g_O`
  (`main.tex:345-352`).
* `Papers.arxiv_2502_12939.BSSMachine`: `BSS_K` machines (`main.tex:310-356`).
* `Papers.arxiv_2502_12939.BSSMachine.RunsInTime`, `RunsInSpace`, `InPK`, `InPSPACEK`:
  deterministic time/space bounds and classes `P_K`, `PSPACE_K` (`main.tex:368-377`).
-/

public section

namespace Papers.arxiv_2502_12939

universe u

/-! ### State Space `K_*` and Shifts -/

/-- The bi-infinite finitely supported state space `K_*` (`main.tex:295`), represented canonically
as `ℤ →₀ K`. -/
abbrev Tape (K : Type u) [Zero K] : Type u := ℤ →₀ K

/-- Shift the state space left by `d` cells: `(shiftBy d x) i = x (i + d)`. -/
def shiftBy {K : Type u} [Zero K] (d : ℤ) (x : Tape K) : Tape K :=
  x.equivMapDomain (Equiv.subRight d)

/-- Shift left `σ_l`: `(shiftLeft x) i = x (i + 1)` (`main.tex:301`). -/
def shiftLeft {K : Type u} [Zero K] (x : Tape K) : Tape K :=
  shiftBy 1 x

/-- Shift right `σ_r`: `(shiftRight x) i = x (i - 1)` (`main.tex:301`). -/
def shiftRight {K : Type u} [Zero K] (x : Tape K) : Tape K :=
  shiftBy (-1) x

theorem shiftLeft_eq_shiftBy {K : Type u} [Zero K] (x : Tape K) :
    shiftLeft x = shiftBy 1 x := by rfl

theorem shiftRight_eq_shiftBy {K : Type u} [Zero K] (x : Tape K) :
    shiftRight x = shiftBy (-1) x := by rfl

@[simp]
theorem shiftBy_apply {K : Type u} [Zero K] (d : ℤ) (x : Tape K) (i : ℤ) :
    shiftBy d x i = x (i + d) := by
  simp [shiftBy, Finsupp.equivMapDomain_apply]

@[simp]
theorem shiftLeft_apply {K : Type u} [Zero K] (x : Tape K) (i : ℤ) :
    shiftLeft x i = x (i + 1) :=
  shiftBy_apply 1 x i

@[simp]
theorem shiftRight_apply {K : Type u} [Zero K] (x : Tape K) (i : ℤ) :
    shiftRight x i = x (i - 1) := by
  rw [shiftRight, shiftBy_apply, ← sub_eq_add_neg]

@[simp]
theorem shiftBy_zero {K : Type u} [Zero K] (x : Tape K) : shiftBy 0 x = x := by
  ext i
  simp

theorem shiftBy_shiftBy {K : Type u} [Zero K] (d₁ d₂ : ℤ) (x : Tape K) :
    shiftBy d₁ (shiftBy d₂ x) = shiftBy (d₁ + d₂) x := by
  ext i
  simp [add_assoc]

@[simp]
theorem shiftLeft_shiftRight {K : Type u} [Zero K] (x : Tape K) :
    shiftLeft (shiftRight x) = x := by
  ext i
  simp

@[simp]
theorem shiftRight_shiftLeft {K : Type u} [Zero K] (x : Tape K) :
    shiftRight (shiftLeft x) = x := by
  ext i
  simp

/-- Write `v` at coordinate `i` of a tape, leaving all other coordinates unchanged. -/
noncomputable def tapeSet {K : Type u} [Zero K] (x : Tape K) (i : ℤ) (v : K) : Tape K := by
  classical
  exact x.update i v

@[simp]
theorem tapeSet_apply_same {K : Type u} [Zero K] (x : Tape K) (i : ℤ) (v : K) :
    tapeSet x i v i = v := by
  classical
  simp [tapeSet]

theorem tapeSet_apply_ne {K : Type u} [Zero K] (x : Tape K) {i j : ℤ} (h : j ≠ i) (v : K) :
    tapeSet x i v j = x j := by
  classical
  simp [tapeSet, Finsupp.update_apply, h]

theorem tapeSet_apply {K : Type u} [Zero K] (x : Tape K) (i j : ℤ) (v : K) :
    tapeSet x i v j = if j = i then v else x j := by
  classical
  simp [tapeSet, Finsupp.update_apply]

theorem shiftBy_tapeSet {K : Type u} [Zero K] (d : ℤ) (x : Tape K) (i : ℤ) (v : K) :
    shiftBy d (tapeSet x i v) = tapeSet (shiftBy d x) (i - d) v := by
  ext j
  simp only [shiftBy_apply, tapeSet_apply]
  have hiff : j + d = i ↔ j = i - d := by omega
  simp [hiff]

/-! ### Input Mapping `g_I` and Output Mapping `g_O` -/

/-- Build a finitely supported tape from a function vanishing outside `[lo, hi]`. -/
noncomputable def tapeOfBounded {K : Type u} [Zero K] (lo hi : ℤ) (f : ℤ → K)
    (hf : ∀ i : ℤ, i < lo ∨ hi < i → f i = 0) : Tape K := by
  classical
  exact Finsupp.onFinset (Finset.Icc lo hi) f fun i hi' => by
    by_contra hmem
    rw [Finset.mem_Icc] at hmem
    exact hi' (hf i (by omega))

@[simp]
theorem tapeOfBounded_apply {K : Type u} [Zero K] (lo hi : ℤ) (f : ℤ → K)
    (hf : ∀ i : ℤ, i < lo ∨ hi < i → f i = 0) (i : ℤ) :
    tapeOfBounded lo hi f hf i = f i := by
  classical
  simp [tapeOfBounded]

/-- The `BSS_K` input mapping `g_I : K^* → K_*` (`main.tex:345-350`), placing
`(..., 0, 1, ..., 1, 0 . x_1, ..., x_n, 0, ...)` with `n` ones in coordinates `-n, ..., -1`,
`0` at coordinate `0`, and `x_1, ..., x_n` in coordinates `1, ..., n`. -/
noncomputable def inputMap {K : Type u} [Semiring K] (xs : List K) : Tape K :=
  tapeOfBounded (-(xs.length : ℤ)) (xs.length : ℤ)
    (fun i =>
      if hneg : -(xs.length : ℤ) ≤ i ∧ i ≤ -1 then 1
      else if hpos : 1 ≤ i ∧ i ≤ (xs.length : ℤ) then
        xs[(i - 1).toNat]'(by omega)
      else 0)
    (fun i hi => by
      have h1 : ¬ (-(xs.length : ℤ) ≤ i ∧ i ≤ -1) := by omega
      have h2 : ¬ (1 ≤ i ∧ i ≤ (xs.length : ℤ)) := by omega
      simp [h1, h2])

theorem inputMap_apply_neg {K : Type u} [Semiring K] (xs : List K) {i : ℤ}
    (h1 : -(xs.length : ℤ) ≤ i) (h2 : i ≤ -1) : inputMap xs i = 1 := by
  simp [inputMap, h1, h2]

theorem inputMap_apply_zero {K : Type u} [Semiring K] (xs : List K) : inputMap xs 0 = 0 := by
  simp [inputMap]

theorem inputMap_apply_pos {K : Type u} [Semiring K] (xs : List K) {k : ℕ}
    (hk : k < xs.length) : inputMap xs (k + 1 : ℤ) = xs[k] := by
  have hneg : ¬ (-(xs.length : ℤ) ≤ (k + 1 : ℤ) ∧ (k + 1 : ℤ) ≤ -1) := by omega
  have hpos : (1 : ℤ) ≤ (k + 1 : ℤ) ∧ (k + 1 : ℤ) ≤ (xs.length : ℤ) := by omega
  simp [inputMap, hneg, hpos]

theorem inputMap_apply_lt {K : Type u} [Semiring K] (xs : List K) {i : ℤ}
    (hi : i < -(xs.length : ℤ)) : inputMap xs i = 0 := by
  have h1 : ¬ (-(xs.length : ℤ) ≤ i ∧ i ≤ -1) := by omega
  have h2 : ¬ (1 ≤ i ∧ i ≤ (xs.length : ℤ)) := by omega
  simp [inputMap, h1, h2]

theorem inputMap_apply_gt {K : Type u} [Semiring K] (xs : List K) {i : ℤ}
    (hi : (xs.length : ℤ) < i) : inputMap xs i = 0 := by
  have h1 : ¬ (-(xs.length : ℤ) ≤ i ∧ i ≤ -1) := by omega
  have h2 : ¬ (1 ≤ i ∧ i ≤ (xs.length : ℤ)) := by omega
  simp [inputMap, h1, h2]

/-- Because a tape `x : K_*` has finite support and `1 ≠ 0` in a nontrivial semiring, there is
always a negative index `- (m + 1)` where `x` is not `1`. -/
theorem exists_neg_ne_one {K : Type u} [Semiring K] [Nontrivial K] (x : Tape K) :
    ∃ m : ℕ, x (-(m + 1 : ℤ)) ≠ 1 := by
  let M : ℕ := x.support.sup Int.natAbs
  refine ⟨M, ?_⟩
  have hnot : (-(M + 1 : ℤ)) ∉ x.support := by
    intro hmem
    have hle : (-(M + 1 : ℤ)).natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hmem
    omega
  rw [Finsupp.notMem_support_iff.mp hnot]
  exact zero_ne_one

/-- The output length `l` read by `g_O` (`main.tex:351`): the number of consecutive `1`s stored in
the negative coordinates `-1, -2, ...`. -/
noncomputable def outputLength {K : Type u} [Semiring K] [Nontrivial K] (x : Tape K) : ℕ := by
  classical
  exact Nat.find (exists_neg_ne_one x)

/-- Characterization of `outputLength x`: `outputLength x = l` iff coordinates `-1, ..., -l` are
`1` and coordinate `-(l + 1)` is not `1`. -/
theorem outputLength_eq_iff {K : Type u} [Semiring K] [Nontrivial K] (x : Tape K) (l : ℕ) :
    outputLength x = l ↔
      (∀ j : ℕ, j < l → x (-(j + 1 : ℤ)) = 1) ∧ x (-(l + 1 : ℤ)) ≠ 1 := by
  classical
  unfold outputLength
  rw [Nat.find_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun j hj => of_not_not (h2 j hj), h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun j hj hne => hne (h1 j hj)⟩

/-- The `BSS_K` output mapping `g_O : K_* → K^*` (`main.tex:351`): extracts `[x 1, ..., x l]`
where `l = outputLength x`. -/
noncomputable def outputMap {K : Type u} [Semiring K] [Nontrivial K] (x : Tape K) : List K :=
  List.ofFn fun i : Fin (outputLength x) => x (i.1 + 1 : ℤ)

@[simp]
theorem outputMap_length {K : Type u} [Semiring K] [Nontrivial K] (x : Tape K) :
    (outputMap x).length = outputLength x := by
  simp [outputMap]

theorem outputMap_getElem {K : Type u} [Semiring K] [Nontrivial K] (x : Tape K) (i : ℕ)
    (hi : i < (outputMap x).length) :
    (outputMap x)[i] = x (i + 1 : ℤ) := by
  simp [outputMap]

@[simp]
theorem outputLength_inputMap {K : Type u} [Semiring K] [Nontrivial K] (xs : List K) :
    outputLength (inputMap xs) = xs.length := by
  rw [outputLength_eq_iff]
  refine ⟨fun j hj => inputMap_apply_neg xs (by omega) (by omega), ?_⟩
  rw [inputMap_apply_lt xs (by omega)]
  exact zero_ne_one

@[simp]
theorem outputMap_inputMap {K : Type u} [Semiring K] [Nontrivial K] (xs : List K) :
    outputMap (inputMap xs) = xs := by
  apply List.ext_getElem
  · simp [outputMap]
  · intro i h1 h2
    simp only [outputMap, List.getElem_ofFn]
    exact inputMap_apply_pos xs h2

/-- Example from `main.tex:358-364`: `g_O` maps `(..., 2, 1, 1, 1, 0 . x_1, x_2, x_3, x_4, ...)`
to `[x_1, x_2, x_3]`. -/
theorem example_outputMap_nat (x₁ x₂ x₃ x₄ : ℕ) :
    let t : Tape ℕ :=
      tapeOfBounded (-4) 4
        (fun i =>
          if i = -4 then 2
          else if i = -3 ∨ i = -2 ∨ i = -1 then 1
          else if i = 1 then x₁
          else if i = 2 then x₂
          else if i = 3 then x₃
          else if i = 4 then x₄
          else 0)
        (fun i hi => by
          have : i ≠ -4 ∧ i ≠ -3 ∧ i ≠ -2 ∧ i ≠ -1 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 := by omega
          simp [this])
    outputMap t = [x₁, x₂, x₃] := by
  intro t
  have hlen : outputLength t = 3 := by
    rw [outputLength_eq_iff]
    refine ⟨fun j hj => ?_, ?_⟩
    · have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [t]
    · simp [t]
  apply List.ext_getElem
  · simp [outputMap, hlen]
  · intro i h1 h2
    simp only [outputMap, List.getElem_ofFn]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by simp at h2; omega
    rcases hi with rfl | rfl | rfl <;> simp [t]

/-! ### `BSS_K` Machine Definition and Semantics -/

/-- Arithmetic computation operations at a `BSS_K` computation node (`main.tex:324-330`). -/
inductive BSSCompOp (K : Type u) : Type u
  /-- `x_i ← x_j + x_k`. -/
  | add (i j k : ℤ)
  /-- `x_i ← x_j * x_k`. -/
  | mul (i j k : ℤ)
  /-- `x_i ← c`. -/
  | const (i : ℤ) (c : K)

/-- Apply a computation operation to a tape. -/
noncomputable def BSSCompOp.apply {K : Type u} [Semiring K] (op : BSSCompOp K) (x : Tape K) :
    Tape K :=
  match op with
  | .add i j k => tapeSet x i (x j + x k)
  | .mul i j k => tapeSet x i (x j * x k)
  | .const i c => tapeSet x i c

@[simp]
theorem BSSCompOp.apply_add {K : Type u} [Semiring K] (i j k : ℤ) (x : Tape K) :
    (BSSCompOp.add i j k).apply x = tapeSet x i (x j + x k) := by rfl

@[simp]
theorem BSSCompOp.apply_mul {K : Type u} [Semiring K] (i j k : ℤ) (x : Tape K) :
    (BSSCompOp.mul i j k).apply x = tapeSet x i (x j * x k) := by rfl

@[simp]
theorem BSSCompOp.apply_const {K : Type u} [Semiring K] (i : ℤ) (c : K) (x : Tape K) :
    (BSSCompOp.const i c).apply x = tapeSet x i c := by rfl

/-- Relative coordinates accessed by a computation operation. -/
def BSSCompOp.coords {K : Type u} : BSSCompOp K → Finset ℤ
  | .add i j k => {i, j, k}
  | .mul i j k => {i, j, k}
  | .const i _ => {i}

@[simp]
theorem BSSCompOp.coords_add {K : Type u} (i j k : ℤ) :
    (BSSCompOp.add (K := K) i j k).coords = {i, j, k} := by rfl

@[simp]
theorem BSSCompOp.coords_mul {K : Type u} (i j k : ℤ) :
    (BSSCompOp.mul (K := K) i j k).coords = {i, j, k} := by rfl

@[simp]
theorem BSSCompOp.coords_const {K : Type u} (i : ℤ) (c : K) :
    (BSSCompOp.const i c).coords = {i} := by rfl

/-- Shift direction at a `BSS_K` shift node (`main.tex:342`). -/
inductive BSSShiftDir : Type
  /-- Shift state space left (`σ_l`). -/
  | left
  /-- Shift state space right (`σ_r`). -/
  | right
  deriving DecidableEq

/-- Apply a shift direction to a tape. -/
def BSSShiftDir.apply {K : Type u} [Zero K] : BSSShiftDir → Tape K → Tape K
  | .left, x => shiftLeft x
  | .right, x => shiftRight x

@[simp]
theorem BSSShiftDir.apply_left {K : Type u} [Zero K] (x : Tape K) :
    BSSShiftDir.left.apply x = shiftLeft x := by rfl

@[simp]
theorem BSSShiftDir.apply_right {K : Type u} [Zero K] (x : Tape K) :
    BSSShiftDir.right.apply x = shiftRight x := by rfl

/-- Displacement of the origin under a shift direction (`+1` for `σ_l`, `-1` for `σ_r`). -/
def BSSShiftDir.delta : BSSShiftDir → ℤ
  | .left => 1
  | .right => -1

@[simp]
theorem BSSShiftDir.delta_left : BSSShiftDir.left.delta = 1 := by rfl

@[simp]
theorem BSSShiftDir.delta_right : BSSShiftDir.right.delta = -1 := by rfl

/-- The five node types of a `BSS_K` machine (`main.tex:318-343`) on node set `Fin N`. -/
inductive BSSNode (K : Type u) (N : ℕ) : Type u
  /-- Unique input node (node `0`, corresponding to `1` in `main.tex:321`). -/
  | input (next : Fin N)
  /-- Unique output node (node `N - 1`, corresponding to `N` in `main.tex:322`). -/
  | output
  /-- Computation node updating one tape coordinate (`main.tex:324-330`). -/
  | compute (op : BSSCompOp K) (next : Fin N)
  /-- Branch node testing `x_1 = x_2` (unordered) or `x_1 ≤ x_2` (ordered) (`main.tex:331-333`). -/
  | branch (negNext posNext : Fin N)
  /-- Shift node applying `σ_l` or `σ_r` (`main.tex:342`). -/
  | shift (dir : BSSShiftDir) (next : Fin N)

/-- A `BSS_K` machine (`main.tex:310-356`, Definition `def:BSSK`) over a semiring `K` with
branching mode `bo : BranchOrder K`. Node `0` is the unique input node and node `numNodes - 1` is
the unique output node. -/
structure BSSMachine (K : Type u) (bo : BranchOrder K) : Type u where
  /-- Number of nodes `N ≥ 2`. -/
  numNodes : ℕ
  /-- At least two nodes (input and output). -/
  two_le_numNodes : 2 ≤ numNodes
  /-- Node table indexed by `Fin numNodes`. -/
  nodes : Fin numNodes → BSSNode K numNodes
  /-- Node `0` is an input node. -/
  input_node : ∃ next, nodes ⟨0, by omega⟩ = .input next
  /-- Node `numNodes - 1` is an output node. -/
  output_node : nodes ⟨numNodes - 1, by omega⟩ = .output
  /-- No node other than `0` is an input node. -/
  unique_input : ∀ v : Fin numNodes, (∃ next, nodes v = .input next) → v.val = 0
  /-- No node other than `numNodes - 1` is an output node. -/
  unique_output : ∀ v : Fin numNodes, nodes v = .output → v.val = numNodes - 1

/-- Configuration of a `BSS_K` machine (`main.tex:353`): current node and current state tape. -/
@[ext]
structure BSSConfig (K : Type u) [Zero K] (N : ℕ) : Type u where
  /-- Current control-flow node. -/
  node : Fin N
  /-- Current tape state in `K_*`. -/
  tape : Tape K

namespace BSSMachine

variable {K : Type u} {bo : BranchOrder K}

/-- The unique input node `0`. -/
def startNode (M : BSSMachine K bo) : Fin M.numNodes :=
  ⟨0, by have := M.two_le_numNodes; omega⟩

/-- The unique output node `numNodes - 1`. -/
def haltNode (M : BSSMachine K bo) : Fin M.numNodes :=
  ⟨M.numNodes - 1, by have := M.two_le_numNodes; omega⟩

@[simp]
theorem startNode_val (M : BSSMachine K bo) : M.startNode.val = 0 := by rfl

@[simp]
theorem haltNode_val (M : BSSMachine K bo) : M.haltNode.val = M.numNodes - 1 := by rfl

/-- Initial configuration on input `xs : List K` (`main.tex:345-353`). -/
noncomputable def initConfig [Semiring K] (M : BSSMachine K bo) (xs : List K) :
    BSSConfig K M.numNodes :=
  ⟨M.startNode, inputMap xs⟩

@[simp]
theorem initConfig_node [Semiring K] (M : BSSMachine K bo) (xs : List K) :
    (M.initConfig xs).node = M.startNode := by rfl

@[simp]
theorem initConfig_tape [Semiring K] (M : BSSMachine K bo) (xs : List K) :
    (M.initConfig xs).tape = inputMap xs := by rfl

/-- Single deterministic transition step of a `BSS_K` machine. At the output node, the
configuration stays fixed. -/
noncomputable def step [Semiring K] (M : BSSMachine K bo) (cfg : BSSConfig K M.numNodes) :
    BSSConfig K M.numNodes := by
  classical
  exact match M.nodes cfg.node with
  | .input next => ⟨next, cfg.tape⟩
  | .output => cfg
  | .compute op next => ⟨next, op.apply cfg.tape⟩
  | .branch negNext posNext =>
    if bo.branchCond (cfg.tape 1) (cfg.tape 2) then ⟨negNext, cfg.tape⟩
    else ⟨posNext, cfg.tape⟩
  | .shift dir next => ⟨next, dir.apply cfg.tape⟩

theorem step_of_input [Semiring K] (M : BSSMachine K bo) (cfg : BSSConfig K M.numNodes)
    {next : Fin M.numNodes} (h : M.nodes cfg.node = .input next) :
    M.step cfg = ⟨next, cfg.tape⟩ := by
  classical
  let _ := (M, cfg)
  simp [step, h]

theorem step_of_output [Semiring K] (M : BSSMachine K bo) (cfg : BSSConfig K M.numNodes)
    (h : M.nodes cfg.node = .output) :
    M.step cfg = cfg := by
  classical
  let _ := (M, cfg)
  simp [step, h]

theorem step_of_compute [Semiring K] (M : BSSMachine K bo) (cfg : BSSConfig K M.numNodes)
    {op : BSSCompOp K} {next : Fin M.numNodes} (h : M.nodes cfg.node = .compute op next) :
    M.step cfg = ⟨next, op.apply cfg.tape⟩ := by
  classical
  let _ := (M, cfg)
  simp [step, h]

theorem step_of_branch [Semiring K] (M : BSSMachine K bo) (cfg : BSSConfig K M.numNodes)
    {negNext posNext : Fin M.numNodes} (h : M.nodes cfg.node = .branch negNext posNext)
    [Decidable (bo.branchCond (cfg.tape 1) (cfg.tape 2))] :
    M.step cfg =
      if bo.branchCond (cfg.tape 1) (cfg.tape 2) then ⟨negNext, cfg.tape⟩
      else ⟨posNext, cfg.tape⟩ := by
  classical
  let _ := (M, cfg)
  simp only [step, h]
  split_ifs <;> rfl

theorem step_of_shift [Semiring K] (M : BSSMachine K bo) (cfg : BSSConfig K M.numNodes)
    {dir : BSSShiftDir} {next : Fin M.numNodes} (h : M.nodes cfg.node = .shift dir next) :
    M.step cfg = ⟨next, dir.apply cfg.tape⟩ := by
  classical
  let _ := (M, cfg)
  simp [step, h]

/-- Run a `BSS_K` machine for `t` steps from configuration `cfg`. -/
noncomputable def run [Semiring K] (M : BSSMachine K bo) (t : ℕ) (cfg : BSSConfig K M.numNodes) :
    BSSConfig K M.numNodes :=
  (M.step)^[t] cfg

@[simp]
theorem run_zero [Semiring K] (M : BSSMachine K bo) (cfg : BSSConfig K M.numNodes) :
    M.run 0 cfg = cfg := by rfl

theorem run_succ [Semiring K] (M : BSSMachine K bo) (t : ℕ) (cfg : BSSConfig K M.numNodes) :
    M.run (t + 1) cfg = M.run t (M.step cfg) :=
  Function.iterate_succ_apply M.step t cfg

theorem run_add [Semiring K] (M : BSSMachine K bo) (t₁ t₂ : ℕ) (cfg : BSSConfig K M.numNodes) :
    M.run (t₁ + t₂) cfg = M.run t₂ (M.run t₁ cfg) := by
  let _ := (M, cfg)
  unfold run
  rw [add_comm, Function.iterate_add_apply]

/-- Once at the output node, `step` leaves the configuration unchanged. -/
theorem step_halt [Semiring K] (M : BSSMachine K bo) (x : Tape K) :
    M.step ⟨M.haltNode, x⟩ = ⟨M.haltNode, x⟩ := by
  classical
  simp [step, haltNode, M.output_node]

/-- Once at the output node, `run t` leaves the configuration unchanged. -/
theorem run_halt [Semiring K] (M : BSSMachine K bo) (t : ℕ) (x : Tape K) :
    M.run t ⟨M.haltNode, x⟩ = ⟨M.haltNode, x⟩ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [M.run_succ, M.step_halt, ih]

/-- `M` halts on input `xs` within `t` steps with output `ys`. -/
def HaltsWith [Semiring K] [Nontrivial K] (M : BSSMachine K bo) (xs ys : List K) (t : ℕ) : Prop :=
  (M.run t (M.initConfig xs)).node = M.haltNode ∧
  outputMap (M.run t (M.initConfig xs)).tape = ys

theorem haltsWith_iff [Semiring K] [Nontrivial K] {M : BSSMachine K bo} {xs ys : List K} {t : ℕ} :
    M.HaltsWith xs ys t ↔
      (M.run t (M.initConfig xs)).node = M.haltNode ∧
      outputMap (M.run t (M.initConfig xs)).tape = ys := by rfl

/-- Monotonicity of halting in step count. -/
theorem HaltsWith.mono [Semiring K] [Nontrivial K] {M : BSSMachine K bo} {xs ys : List K}
    {t₁ t₂ : ℕ} (h : M.HaltsWith xs ys t₁) (hle : t₁ ≤ t₂) : M.HaltsWith xs ys t₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨hn, ho⟩ := h
  have hrun : M.run (t₁ + k) (M.initConfig xs) = M.run t₁ (M.initConfig xs) := by
    rw [run_add]
    have hcfg : M.run t₁ (M.initConfig xs) = ⟨M.haltNode, (M.run t₁ (M.initConfig xs)).tape⟩ :=
      BSSConfig.ext hn rfl
    rw [hcfg, run_halt]
  exact ⟨hrun ▸ hn, hrun ▸ ho⟩

/-- `M` computes the total function `f : List K → List K` (`main.tex:355`). -/
def Computes [Semiring K] [Nontrivial K] (M : BSSMachine K bo) (f : List K → List K) : Prop :=
  ∀ xs : List K, ∃ t : ℕ, M.HaltsWith xs (f xs) t

/-- `M` computes `f` in deterministic time `t : ℕ → ℕ` (`main.tex:368-370`). -/
def ComputesInTime [Semiring K] [Nontrivial K] (M : BSSMachine K bo) (f : List K → List K)
    (t : ℕ → ℕ) : Prop :=
  ∀ xs : List K, M.HaltsWith xs (f xs) (t xs.length)

/-! ### Space Complexity Tracking -/

/-- Absolute tape shift position after `t` steps starting from configuration `cfg` at offset
`pos`. -/
noncomputable def tracePos [Semiring K] (M : BSSMachine K bo) :
    ℕ → BSSConfig K M.numNodes → ℤ → ℤ
  | 0, _, pos => pos
  | t + 1, cfg, pos =>
    let d : ℤ := match M.nodes cfg.node with
      | .shift dir _ => dir.delta
      | _ => 0
    M.tracePos t (M.step cfg) (pos + d)

@[simp]
theorem tracePos_zero [Semiring K] (M : BSSMachine K bo) (cfg : BSSConfig K M.numNodes)
    (pos : ℤ) : M.tracePos 0 cfg pos = pos := by rfl

theorem tracePos_succ [Semiring K] (M : BSSMachine K bo) (t : ℕ) (cfg : BSSConfig K M.numNodes)
    (pos : ℤ) :
    M.tracePos (t + 1) cfg pos =
      M.tracePos t (M.step cfg)
        (pos + match M.nodes cfg.node with | .shift dir _ => dir.delta | _ => 0) := by rfl

/-- Relative coordinates accessed at a single node. -/
def nodeCoords (M : BSSMachine K bo) (v : Fin M.numNodes) : Finset ℤ :=
  match M.nodes v with
  | .input _ => ∅
  | .output => ∅
  | .compute op _ => op.coords
  | .branch _ _ => {1, 2}
  | .shift _ _ => {0}

theorem nodeCoords_of_input (M : BSSMachine K bo) {v next : Fin M.numNodes}
    (h : M.nodes v = .input next) : M.nodeCoords v = ∅ := by
  let _ := M; simp [nodeCoords, h]

theorem nodeCoords_of_output (M : BSSMachine K bo) {v : Fin M.numNodes}
    (h : M.nodes v = .output) : M.nodeCoords v = ∅ := by
  let _ := M; simp [nodeCoords, h]

theorem nodeCoords_of_compute (M : BSSMachine K bo) {v next : Fin M.numNodes} {op : BSSCompOp K}
    (h : M.nodes v = .compute op next) : M.nodeCoords v = op.coords := by
  let _ := M; simp [nodeCoords, h]

theorem nodeCoords_of_branch (M : BSSMachine K bo) {v n p : Fin M.numNodes}
    (h : M.nodes v = .branch n p) : M.nodeCoords v = {1, 2} := by
  let _ := M; simp [nodeCoords, h]

theorem nodeCoords_of_shift (M : BSSMachine K bo) {v next : Fin M.numNodes} {dir : BSSShiftDir}
    (h : M.nodes v = .shift dir next) : M.nodeCoords v = {0} := by
  let _ := M; simp [nodeCoords, h]

/-- Absolute coordinates accessed during `t` steps starting from `(cfg, pos)`. -/
noncomputable def traceCoords [Semiring K] (M : BSSMachine K bo) :
    ℕ → BSSConfig K M.numNodes → ℤ → Finset ℤ
  | 0, _, _ => ∅
  | t + 1, cfg, pos =>
    let d : ℤ := match M.nodes cfg.node with
      | .shift dir _ => dir.delta
      | _ => 0
    (M.nodeCoords cfg.node).image (fun j => pos + j) ∪ M.traceCoords t (M.step cfg) (pos + d)

@[simp]
theorem traceCoords_zero [Semiring K] (M : BSSMachine K bo) (cfg : BSSConfig K M.numNodes)
    (pos : ℤ) : M.traceCoords 0 cfg pos = ∅ := by rfl

theorem traceCoords_succ [Semiring K] (M : BSSMachine K bo) (t : ℕ) (cfg : BSSConfig K M.numNodes)
    (pos : ℤ) :
    M.traceCoords (t + 1) cfg pos =
      (M.nodeCoords cfg.node).image (fun j => pos + j) ∪
        M.traceCoords t (M.step cfg)
          (pos + match M.nodes cfg.node with | .shift dir _ => dir.delta | _ => 0) := by rfl

/-- Total set of absolute coordinates used on input `xs` within `t` steps (initial input band,
all accessed cells, and final output band). -/
noncomputable def usedCoords [Semiring K] [Nontrivial K] (M : BSSMachine K bo) (xs : List K)
    (t : ℕ) : Finset ℤ :=
  let finalCfg := M.run t (M.initConfig xs)
  let finalPos := M.tracePos t (M.initConfig xs) 0
  let outLen : ℤ := (outputLength finalCfg.tape : ℤ)
  Finset.Icc (-(xs.length : ℤ)) (xs.length : ℤ) ∪
    M.traceCoords t (M.initConfig xs) 0 ∪
    Finset.Icc (finalPos - (outLen + 1)) (finalPos + outLen)

/-- Number of state-space coordinates used on input `xs` within `t` steps. -/
noncomputable def spaceUsed [Semiring K] [Nontrivial K] (M : BSSMachine K bo) (xs : List K)
    (t : ℕ) : ℕ :=
  (M.usedCoords xs t).card

theorem spaceUsed_eq_card_usedCoords [Semiring K] [Nontrivial K] (M : BSSMachine K bo)
    (xs : List K) (t : ℕ) : M.spaceUsed xs t = (M.usedCoords xs t).card := by rfl

theorem input_Icc_subset_usedCoords [Semiring K] [Nontrivial K] (M : BSSMachine K bo)
    (xs : List K) (t : ℕ) :
    Finset.Icc (-(xs.length : ℤ)) (xs.length : ℤ) ⊆ M.usedCoords xs t := fun _ hp => by
  let _ := M
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)

theorem traceCoords_subset_usedCoords [Semiring K] [Nontrivial K] (M : BSSMachine K bo)
    (xs : List K) (t : ℕ) :
    M.traceCoords t (M.initConfig xs) 0 ⊆ M.usedCoords xs t := fun _ hp => by
  let _ := M
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)

theorem tracePos_mem_usedCoords [Semiring K] [Nontrivial K] (M : BSSMachine K bo)
    (xs : List K) (t : ℕ) :
    M.tracePos t (M.initConfig xs) 0 ∈ M.usedCoords xs t :=
  Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Bound `spaceUsed` directly from a coordinate band `[lo, hi]` containing `traceCoords`. -/
theorem spaceUsed_le_of_traceCoords_subset [Semiring K] [Nontrivial K] (M : BSSMachine K bo)
    (xs : List K) (t : ℕ) (x' : Tape K) (pos' lo hi : ℤ)
    (htape : (M.run t (M.initConfig xs)).tape = x')
    (hpos : M.tracePos t (M.initConfig xs) 0 = pos')
    (hsub : M.traceCoords t (M.initConfig xs) 0 ⊆ Finset.Icc lo hi) :
    M.spaceUsed xs t ≤
      (2 * xs.length + 1) + (hi - lo + 1).toNat + (2 * outputLength x' + 2) := by
  unfold spaceUsed usedCoords
  dsimp only
  rw [htape, hpos]
  calc
    ((Finset.Icc (-(xs.length : ℤ)) (xs.length : ℤ) ∪ M.traceCoords t (M.initConfig xs) 0) ∪
        Finset.Icc (pos' - ((outputLength x' : ℤ) + 1)) (pos' + (outputLength x' : ℤ))).card
      ≤ (Finset.Icc (-(xs.length : ℤ)) (xs.length : ℤ) ∪
            M.traceCoords t (M.initConfig xs) 0).card +
          (Finset.Icc (pos' - ((outputLength x' : ℤ) + 1)) (pos' + (outputLength x' : ℤ))).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.Icc (-(xs.length : ℤ)) (xs.length : ℤ)).card +
          (M.traceCoords t (M.initConfig xs) 0).card +
          (Finset.Icc (pos' - ((outputLength x' : ℤ) + 1))
            (pos' + (outputLength x' : ℤ))).card := by
        gcongr
        exact Finset.card_union_le _ _
    _ ≤ (Finset.Icc (-(xs.length : ℤ)) (xs.length : ℤ)).card +
          (Finset.Icc lo hi).card +
          (Finset.Icc (pos' - ((outputLength x' : ℤ) + 1))
            (pos' + (outputLength x' : ℤ))).card := by
        gcongr
    _ = (2 * xs.length + 1) + (hi - lo + 1).toNat + (2 * outputLength x' + 2) := by
        simp only [Int.card_Icc]
        omega

/-- `M` computes `f` in deterministic time `t` and space `s` (`main.tex:368-376`). -/
def ComputesInTimeAndSpace [Semiring K] [Nontrivial K] (M : BSSMachine K bo)
    (f : List K → List K) (t s : ℕ → ℕ) : Prop :=
  ∀ xs : List K, M.HaltsWith xs (f xs) (t xs.length) ∧ M.spaceUsed xs (t xs.length) ≤ s xs.length

/-- `M` computes `f` using space at most `s` (`main.tex:373-376`). -/
def ComputesInSpace [Semiring K] [Nontrivial K] (M : BSSMachine K bo)
    (f : List K → List K) (s : ℕ → ℕ) : Prop :=
  ∀ xs : List K, ∃ t : ℕ, M.HaltsWith xs (f xs) t ∧ M.spaceUsed xs t ≤ s xs.length

/-- Characteristic function `χ_L : K^* → K^*` of a language `L ⊆ K^*` (`main.tex:355`),
returning `[1]` for `xs ∈ L` and `[0]` for `xs ∉ L`. -/
@[expose] noncomputable def charFun [Semiring K] (L : Set (List K)) (xs : List K) : List K := by
  classical
  exact if xs ∈ L then [1] else [0]

@[simp]
theorem charFun_length [Semiring K] (L : Set (List K)) (xs : List K) :
    (charFun L xs).length = 1 := by
  unfold charFun; split_ifs <;> rfl

theorem charFun_of_mem [Semiring K] {L : Set (List K)} {xs : List K} (h : xs ∈ L) :
    charFun L xs = [1] := by
  classical simp [charFun, h]

theorem charFun_of_not_mem [Semiring K] {L : Set (List K)} {xs : List K} (h : xs ∉ L) :
    charFun L xs = [0] := by
  classical simp [charFun, h]

theorem charFun_eq_ite [Semiring K] (L : Set (List K)) (xs : List K) [Decidable (xs ∈ L)] :
    charFun L xs = if xs ∈ L then [1] else [0] := by
  by_cases h : xs ∈ L
  · simp [charFun_of_mem h, h]
  · simp [charFun_of_not_mem h, h]

/-- A language `L ⊆ K^*` is decided by `M` if `M` computes `χ_L` (`main.tex:355`). -/
def Decides [Semiring K] [Nontrivial K] (M : BSSMachine K bo) (L : Set (List K)) : Prop :=
  M.Computes (charFun L)

/-- The polynomial-time class `P_K` (`main.tex:371`). -/
def InPK [Semiring K] [Nontrivial K] (bo : BranchOrder K) (L : Set (List K)) : Prop :=
  ∃ (M : BSSMachine K bo) (t : ℕ → ℕ),
    Cslib.PolynomiallyBounded t ∧ M.ComputesInTime (charFun L) t

/-- The polynomial-space class `PSPACE_K` (`main.tex:376`). -/
def InPSPACEK [Semiring K] [Nontrivial K] (bo : BranchOrder K) (L : Set (List K)) : Prop :=
  ∃ (M : BSSMachine K bo) (s : ℕ → ℕ),
    Cslib.PolynomiallyBounded s ∧ M.ComputesInSpace (charFun L) s

/-- A function `f : K^* → K^*` is computable by some `BSS_K` machine (`main.tex:355`). -/
def BSSComputable [Semiring K] [Nontrivial K] (bo : BranchOrder K) (f : List K → List K) : Prop :=
  ∃ M : BSSMachine K bo, M.Computes f

/-- A function `f : K^* → K^*` is computable in polynomial space on a `BSS_K` machine. -/
def BSSPolySpaceComputable [Semiring K] [Nontrivial K] (bo : BranchOrder K)
    (f : List K → List K) : Prop :=
  ∃ (M : BSSMachine K bo) (s : ℕ → ℕ), Cslib.PolynomiallyBounded s ∧ M.ComputesInSpace f s

theorem computesInTime_iff [Semiring K] [Nontrivial K] (M : BSSMachine K bo)
    {f : List K → List K} {t : ℕ → ℕ} :
    M.ComputesInTime f t ↔ ∀ xs : List K, M.HaltsWith xs (f xs) (t xs.length) := by rfl

theorem computesInSpace_iff [Semiring K] [Nontrivial K] (M : BSSMachine K bo)
    {f : List K → List K} {s : ℕ → ℕ} :
    M.ComputesInSpace f s ↔
      ∀ xs : List K, ∃ t : ℕ, M.HaltsWith xs (f xs) t ∧ M.spaceUsed xs t ≤ s xs.length := by rfl

theorem inPK_iff [Semiring K] [Nontrivial K] (bo : BranchOrder K) (L : Set (List K)) :
    InPK bo L ↔
      ∃ (M : BSSMachine K bo) (t : ℕ → ℕ),
        Cslib.PolynomiallyBounded t ∧ M.ComputesInTime (charFun L) t := by rfl

theorem bssPolySpaceComputable_iff [Semiring K] [Nontrivial K] (bo : BranchOrder K)
    (f : List K → List K) :
    BSSPolySpaceComputable bo f ↔
      ∃ (M : BSSMachine K bo) (s : ℕ → ℕ),
        Cslib.PolynomiallyBounded s ∧ M.ComputesInSpace f s := by rfl

theorem inPSPACEK_iff [Semiring K] [Nontrivial K] (bo : BranchOrder K) (L : Set (List K)) :
    InPSPACEK bo L ↔ BSSPolySpaceComputable bo (charFun L) := Iff.rfl

end BSSMachine


end Papers.arxiv_2502_12939
