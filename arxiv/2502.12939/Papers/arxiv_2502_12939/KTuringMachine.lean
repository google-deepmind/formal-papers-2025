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

public import Papers.arxiv_2502_12939.Semirings
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-!
# Semiring Turing Machines (`K`-TMs, Definition `def:KTM`)

This module formalizes Definition `def:KTM` (`main.tex:558-637`): a hybrid of a `BSS_K` machine
and a Turing machine over an arbitrary (unordered or ordered) semiring `K`, equipped with:

* A finite state set `Q` (`q₀ ∈ Q`), finite register set `R` (initialized to `0 : K`), and finite
  tape alphabet `Γ` with blank symbol `b ∈ Γ` (disjoint from `K`, modeled as `Γ ⊕ K`).
* A branch predicate function `P : Q → O × R` where `O ⊆ {=, ≤}` if `K` is ordered and `O ⊆ {=}`
  otherwise (`BranchOrder.AllowsOp`).
* A partial transition function
  `δ : Q × (Γ ⊕ Bool) → Option (Q × KTMWrite Γ K R × Finset R × KTMShift)`
  supporting writing symbols of `Γ`, constants of `K`, keeping the current cell unchanged (`id`),
  and in-place semiring arithmetic (`a + reg r`, `a * reg r`), storing the current `K`-cell into
  a subset of registers, and shifting the tape left (`σ_l`), right (`σ_r`), or staying in place.
* Input alphabet `Σ ⊆ (Γ \ {b}) ∪ K` (`inputAlphabet` with `blank_notMem_inputAlphabet`,
  defaulting to `Σ = K` as used in `lemma:turing` and Section 3), general `Σ`-alphabet input/output
  and complexity (`inputTapeSigma`, `HasSigmaOutput`, `HaltsWithSigma`, `spaceUsedSigma`,
  `ComputesSigmaInTimeAndSpace`), plus the `Σ = K` specializations (`inputTape`, `outputMap`,
  `HaltsWith`, `spaceUsed`, `ComputesInTimeAndSpace`, including the contiguous-interval invariant).
-/

public section

namespace Papers.arxiv_2502_12939

universe u

/-! ### Operations and Syntax of `K`-Turing Machines -/

/-- Branch comparison operators available to a `K`-Turing machine (`main.tex:566`):
`=` (always allowed) and `≤` (allowed when `K` is ordered). -/
inductive KTMRelOp : Type
  /-- Equality test `a = reg r`. -/
  | eq
  /-- Order test `a ≤ reg r` (ordered mode only). -/
  | le
  deriving DecidableEq

namespace KTMRelOp

/-- Embed a `KTMRelOp` into `RelOp`. -/
@[expose]
def toRelOp : KTMRelOp → RelOp
  | .eq => .eq
  | .le => .le

@[simp] theorem toRelOp_eq : toRelOp .eq = .eq := rfl
@[simp] theorem toRelOp_le : toRelOp .le = .le := rfl

end KTMRelOp

/-- Binary semiring arithmetic operation for `K`-Turing machine writes (`main.tex:600`). -/
inductive KTMArithOp : Type
  /-- Addition `a + reg r`. -/
  | add
  /-- Multiplication `a * reg r`. -/
  | mul
  deriving DecidableEq

namespace KTMArithOp

/-- Apply an arithmetic operation to two elements of `K`. -/
@[expose]
def apply {K : Type u} [Semiring K] : KTMArithOp → K → K → K
  | .add, a, b => a + b
  | .mul, a, b => a * b

@[simp] theorem apply_add {K : Type u} [Semiring K] (a b : K) :
    apply .add a b = a + b := rfl
@[simp] theorem apply_mul {K : Type u} [Semiring K] (a b : K) :
    apply .mul a b = a * b := rfl

end KTMArithOp

/-- Write action of a `K`-Turing machine transition (`main.tex:600`, `main.tex:617-622`). -/
inductive KTMWrite (Γ : Type) (K : Type u) (R : Type) : Type u
  /-- Write a finite alphabet symbol `g ∈ Γ`. -/
  | sym (g : Γ)
  /-- Write a semiring constant `c ∈ K`. -/
  | val (c : K)
  /-- Keep the current tape symbol unchanged (`id`). -/
  | keep
  /-- Replace a `K`-valued cell `a` by `a ⋆ reg r` (halts if the current cell is in `Γ`). -/
  | arith (op : KTMArithOp) (r : R)

/-- Head shift action of a `K`-Turing machine (`main.tex:602`, `main.tex:625-626`). -/
inductive KTMShift : Type
  /-- Shift tape left `σ_l`: `(σ_l t) i = t (i + 1)` (head moves right by `+1`). -/
  | left
  /-- Keep tape in place `id`. -/
  | stay
  /-- Shift tape right `σ_r`: `(σ_r t) i = t (i - 1)` (head moves left by `-1`). -/
  | right
  deriving DecidableEq

namespace KTMShift

/-- Displacement of the head's absolute tape coordinate under a shift. -/
@[expose]
def delta : KTMShift → ℤ
  | .left => 1
  | .stay => 0
  | .right => -1

/-- Action of a shift on a bi-infinite `K`-TM tape. -/
@[expose]
def apply {Γ : Type} {K : Type u} (sh : KTMShift) (t : ℤ → Γ ⊕ K) : ℤ → Γ ⊕ K :=
  fun i => t (i + sh.delta)

@[simp] theorem delta_left : delta .left = 1 := rfl
@[simp] theorem delta_stay : delta .stay = 0 := rfl
@[simp] theorem delta_right : delta .right = -1 := rfl

@[simp] theorem apply_apply {Γ : Type} {K : Type u} (sh : KTMShift) (t : ℤ → Γ ⊕ K) (i : ℤ) :
    sh.apply t i = t (i + sh.delta) := rfl

@[simp] theorem apply_stay {Γ : Type} {K : Type u} (t : ℤ → Γ ⊕ K) :
    apply .stay t = t := by
  funext i; simp [apply, delta]

end KTMShift

/-! ### `K`-Turing Machine Definition (`def:KTM`) -/

/-- A `K`-Turing machine (`def:KTM`, `main.tex:558-633`) over semiring `K` with branching mode
`bo : BranchOrder K`. The tape holds elements of `Γ ⊕ K` (ensuring `Γ ∩ K = ∅`), the input
alphabet `Σ` is an arbitrary subset of `(Γ \ {b}) ∪ K` (defaulting to `K`), and the head reads and
writes coordinate `1` while shifts act on the tape via `σ_l` / `σ_r` / `id`. -/
structure KTuringMachine (K : Type u) [Semiring K] (bo : BranchOrder K) where
  /-- Finite set of control states `Q`. -/
  Q : Type
  /-- Finiteness of `Q`. -/
  [fintypeQ : Fintype Q]
  /-- Decidable equality on `Q`. -/
  [decEqQ : DecidableEq Q]
  /-- Initial control state `q₀ ∈ Q`. -/
  q₀ : Q
  /-- Finite set of `K`-valued registers `R`. -/
  R : Type
  /-- Finiteness of `R`. -/
  [fintypeR : Fintype R]
  /-- Decidable equality on `R`. -/
  [decEqR : DecidableEq R]
  /-- Branch predicate function `P : Q → O × R`. -/
  branchPred : Q → KTMRelOp × R
  /-- Every branch predicate operator is allowed by `bo` (`O ⊆ {=, ≤}` if ordered, else `{=}`). -/
  branchPred_allowed : ∀ q : Q, bo.AllowsOp (branchPred q).1.toRelOp
  /-- Finite tape alphabet `Γ`. -/
  Γ : Type
  /-- Finiteness of `Γ`. -/
  [fintypeΓ : Fintype Γ]
  /-- Decidable equality on `Γ`. -/
  [decEqΓ : DecidableEq Γ]
  /-- Blank symbol `b ∈ Γ`. -/
  blank : Γ
  /-- Input alphabet `Σ ⊆ (Γ \ {b}) ∪ K` (`main.tex:571`), defaulting to `K`. -/
  inputAlphabet : Set (Γ ⊕ K) := Set.range Sum.inr
  /-- The blank symbol `b` is excluded from `Σ` (`main.tex:571`). -/
  blank_notMem_inputAlphabet : .inl blank ∉ inputAlphabet := by
    rintro ⟨_, h⟩
    exact Sum.inr_ne_inl h
  /-- Partial transition function `δ : Q × (Γ ⊕ Bool) ⇀ Q × write × 𝒫(R) × shift`. -/
  delta : Q → (Γ ⊕ Bool) → Option (Q × KTMWrite Γ K R × Finset R × KTMShift)

namespace KTuringMachine

variable {K : Type u} [Semiring K] {bo : BranchOrder K}

instance instFintypeQ (M : KTuringMachine K bo) : Fintype M.Q := M.fintypeQ
instance instDecidableEqQ (M : KTuringMachine K bo) : DecidableEq M.Q := M.decEqQ
instance instFintypeR (M : KTuringMachine K bo) : Fintype M.R := M.fintypeR
instance instDecidableEqR (M : KTuringMachine K bo) : DecidableEq M.R := M.decEqR
instance instFintypeΓ (M : KTuringMachine K bo) : Fintype M.Γ := M.fintypeΓ
instance instDecidableEqΓ (M : KTuringMachine K bo) : DecidableEq M.Γ := M.decEqΓ

/-- Tape of a `K`-Turing machine: `ℤ → Γ ⊕ K`. -/
abbrev Tape (M : KTuringMachine K bo) : Type u := ℤ → M.Γ ⊕ K

/-- Input tape `g_I(x_1, ..., x_n) = (..., b . x_1, ..., x_n, b, ...)` (`main.tex:628-629`):
coordinate `i ∈ {1, ..., n}` stores `xs[i - 1] ∈ K`, and every other coordinate stores `M.blank`. -/
def inputTape (M : KTuringMachine K bo) (xs : List K) : M.Tape :=
  fun i =>
    if h : 1 ≤ i ∧ i ≤ (xs.length : ℤ) then
      .inr (xs[(i - 1).toNat]'(by omega))
    else
      .inl M.blank

theorem inputTape_apply_pos (M : KTuringMachine K bo) (xs : List K) {k : ℕ} (hk : k < xs.length) :
    M.inputTape xs ((k : ℤ) + 1) = .inr (xs[k]'hk) := by
  have h1 : 1 ≤ (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ (xs.length : ℤ) := by omega
  let _ := M
  simp only [inputTape, h1, and_self, ↓reduceDIte]
  congr 1
  have hk' : ((k : ℤ) + 1 - 1).toNat = k := by omega
  simp only [hk']

theorem inputTape_apply_le_zero (M : KTuringMachine K bo) (xs : List K) {i : ℤ} (hi : i ≤ 0) :
    M.inputTape xs i = .inl M.blank := by
  have h : ¬ (1 ≤ i ∧ i ≤ (xs.length : ℤ)) := by omega
  let _ := M
  simp only [inputTape, h, ↓reduceDIte]

theorem inputTape_apply_gt (M : KTuringMachine K bo) (xs : List K) {i : ℤ}
    (hi : (xs.length : ℤ) < i) : M.inputTape xs i = .inl M.blank := by
  have h : ¬ (1 ≤ i ∧ i ≤ (xs.length : ℤ)) := by omega
  let _ := M
  simp only [inputTape, h, ↓reduceDIte]

/-- Length of the output prefix on a `K`-TM tape (`main.tex:630-631`): the number of leading
non-blank symbols at positive coordinates `1, 2, ...` before the first `M.blank` (or `0` if none
exists). -/
noncomputable def outputLength (M : KTuringMachine K bo) (t : M.Tape) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, t ((n : ℤ) + 1) = .inl M.blank then Nat.find h else 0

theorem outputLength_eq_iff (M : KTuringMachine K bo) {t : M.Tape} {n : ℕ}
    (hfin : ∃ m : ℕ, t ((m : ℤ) + 1) = .inl M.blank) :
    M.outputLength t = n ↔
      (∀ k < n, t ((k : ℤ) + 1) ≠ .inl M.blank) ∧ t ((n : ℤ) + 1) = .inl M.blank := by
  classical
  simp only [outputLength, hfin, ↓reduceDIte, Nat.find_eq_iff]
  constructor
  · rintro ⟨hn, hlt⟩
    exact ⟨hlt, hn⟩
  · rintro ⟨hlt, hn⟩
    exact ⟨hn, hlt⟩

/-- Raw output list in `(M.Γ ⊕ K)*` extracted from coordinates `1 .. outputLength t`
(`main.tex:630-631`). -/
noncomputable def outputSymbols (M : KTuringMachine K bo) (t : M.Tape) : List (M.Γ ⊕ K) :=
  List.ofFn fun k : Fin (M.outputLength t) => t ((k.val : ℤ) + 1)

/-- Predicate stating that a tape's output prefix consists solely of `K`-values matching `ys`
followed by `M.blank` at coordinate `ys.length + 1` (`main.tex:630-632`). -/
def HasKOutput (M : KTuringMachine K bo) (t : M.Tape) (ys : List K) : Prop :=
  (∀ k : ℕ, (hk : k < ys.length) → t ((k : ℤ) + 1) = .inr (ys[k]'hk)) ∧
  t ((ys.length : ℤ) + 1) = .inl M.blank

theorem hasKOutput_iff (M : KTuringMachine K bo) {t : M.Tape} {ys : List K} :
    M.HasKOutput t ys ↔
      (∀ k : ℕ, (hk : k < ys.length) → t ((k : ℤ) + 1) = .inr (ys[k]'hk)) ∧
      t ((ys.length : ℤ) + 1) = .inl M.blank := by rfl

theorem outputLength_of_hasKOutput (M : KTuringMachine K bo) {t : M.Tape} {ys : List K}
    (h : M.HasKOutput t ys) : M.outputLength t = ys.length := by
  rw [M.outputLength_eq_iff ⟨ys.length, h.2⟩]
  refine ⟨fun k hk => ?_, h.2⟩
  rw [h.1 k hk]
  exact Sum.inr_ne_inl

theorem outputSymbols_of_hasKOutput (M : KTuringMachine K bo) {t : M.Tape} {ys : List K}
    (h : M.HasKOutput t ys) : M.outputSymbols t = ys.map Sum.inr := by
  apply List.ext_getElem
  · simp [outputSymbols, M.outputLength_of_hasKOutput h]
  · intro i hi1 hi2
    simp only [outputSymbols, List.getElem_ofFn, List.getElem_map]
    exact h.1 i (by simpa using hi2)

/-- Extract the `K`-valued output list `g_O(t) ∈ K^*` from a tape (mapping any unexpected `Γ`
symbol before the first blank to `0 : K`; exact on tapes satisfying `HasKOutput`). -/
noncomputable def outputMap (M : KTuringMachine K bo) (t : M.Tape) : List K :=
  (M.outputSymbols t).map fun s => match s with | .inr a => a | .inl _ => 0

theorem outputMap_of_hasKOutput (M : KTuringMachine K bo) {t : M.Tape} {ys : List K}
    (h : M.HasKOutput t ys) : M.outputMap t = ys := by
  rw [outputMap, M.outputSymbols_of_hasKOutput h, List.map_map]
  exact List.map_id ys

/-! ### Configurations, Single-Step Transition, and Runs -/

/-- Configuration of a `K`-Turing machine: active state (`none` = halted), register valuation
`R → K`, and tape `ℤ → Γ ⊕ K`. -/
@[ext]
structure Config (M : KTuringMachine K bo) : Type u where
  /-- Current control state (`none` indicates the machine has halted). -/
  state : Option M.Q
  /-- Values currently stored in the registers `R`. -/
  regs : M.R → K
  /-- Current shifted tape contents (coordinate `1` is under the head). -/
  tape : M.Tape

/-- Initial configuration on input `xs ∈ K^*`: state `some q₀`, all registers `0`, and
`inputTape xs` (`main.tex:565`, `main.tex:628-629`). -/
@[expose] def initConfig (M : KTuringMachine K bo) (xs : List K) : M.Config where
  state := some M.q₀
  regs := fun _ => 0
  tape := M.inputTape xs

@[simp] theorem initConfig_state (M : KTuringMachine K bo) (xs : List K) :
    (M.initConfig xs).state = some M.q₀ := rfl
@[simp] theorem initConfig_regs (M : KTuringMachine K bo) (xs : List K) :
    (M.initConfig xs).regs = fun _ => 0 := rfl
@[simp] theorem initConfig_tape (M : KTuringMachine K bo) (xs : List K) :
    (M.initConfig xs).tape = M.inputTape xs := rfl

/-- Single-step transition semantics of a `K`-Turing machine (`main.tex:609-627`).
Returns `cfg` unchanged once halted (`cfg.state = none`). -/
noncomputable def step (M : KTuringMachine K bo) (cfg : M.Config) : M.Config := by
  classical
  exact match cfg.state with
  | none => cfg
  | some q =>
    match cfg.tape 1 with
    | .inl g =>
      match M.delta q (.inl g) with
      | none => { cfg with state := none }
      | some (q', wr, regSet, sh) =>
        if regSet ≠ ∅ then
          { cfg with state := none }
        else
          match wr with
          | .arith _ _ => { cfg with state := none }
          | .sym g' =>
            { state := some q'
              regs := cfg.regs
              tape := sh.apply (Function.update cfg.tape 1 (.inl g')) }
          | .val c =>
            { state := some q'
              regs := cfg.regs
              tape := sh.apply (Function.update cfg.tape 1 (.inr c)) }
          | .keep =>
            { state := some q'
              regs := cfg.regs
              tape := sh.apply cfg.tape }
    | .inr a =>
      let (op, rPred) := M.branchPred q
      let cond : Bool := decide (bo.evalRel op.toRelOp a (cfg.regs rPred))
      match M.delta q (.inr cond) with
      | none => { cfg with state := none }
      | some (q', wr, regSet, sh) =>
        let newCell : M.Γ ⊕ K :=
          match wr with
          | .sym g' => .inl g'
          | .val c => .inr c
          | .keep => .inr a
          | .arith aop rArg => .inr (aop.apply a (cfg.regs rArg))
        let newRegs : M.R → K := fun r => if r ∈ regSet then a else cfg.regs r
        { state := some q'
          regs := newRegs
          tape := sh.apply (Function.update cfg.tape 1 newCell) }

/-- Shift displacement performed by `M.step cfg` (`0` if halted or transitioning to halt). -/
noncomputable def stepDelta (M : KTuringMachine K bo) (cfg : M.Config) : ℤ := by
  classical
  exact match cfg.state with
  | none => 0
  | some q =>
    match cfg.tape 1 with
    | .inl g =>
      match M.delta q (.inl g) with
      | none => 0
      | some (_, wr, regSet, sh) =>
        if regSet ≠ ∅ then 0
        else match wr with
          | .arith _ _ => 0
          | _ => sh.delta
    | .inr a =>
      let (op, rPred) := M.branchPred q
      let cond : Bool := decide (bo.evalRel op.toRelOp a (cfg.regs rPred))
      match M.delta q (.inr cond) with
      | none => 0
      | some (_, _, _, sh) => sh.delta

@[simp]
theorem step_halted (M : KTuringMachine K bo) (regs : M.R → K) (tape : M.Tape) :
    M.step ⟨none, regs, tape⟩ = ⟨none, regs, tape⟩ := by rfl

@[simp]
theorem stepDelta_halted (M : KTuringMachine K bo) (regs : M.R → K) (tape : M.Tape) :
    M.stepDelta ⟨none, regs, tape⟩ = 0 := by rfl

theorem step_some_inl (M : KTuringMachine K bo) (cfg : M.Config) {q : M.Q} {g : M.Γ}
    (hq : cfg.state = some q) (hcell : cfg.tape 1 = .inl g) :
    M.step cfg =
      match M.delta q (.inl g) with
      | none => { cfg with state := none }
      | some (q', wr, regSet, sh) =>
        if regSet ≠ ∅ then { cfg with state := none }
        else match wr with
          | .arith _ _ => { cfg with state := none }
          | .sym g' =>
            { state := some q', regs := cfg.regs,
              tape := sh.apply (Function.update cfg.tape 1 (.inl g')) }
          | .val c =>
            { state := some q', regs := cfg.regs,
              tape := sh.apply (Function.update cfg.tape 1 (.inr c)) }
          | .keep =>
            { state := some q', regs := cfg.regs, tape := sh.apply cfg.tape } := by
  classical
  let _ := M
  unfold step; rw [hq, hcell]; rfl

theorem stepDelta_some_inl (M : KTuringMachine K bo) (cfg : M.Config) {q : M.Q} {g : M.Γ}
    (hq : cfg.state = some q) (hcell : cfg.tape 1 = .inl g) :
    M.stepDelta cfg =
      match M.delta q (.inl g) with
      | none => 0
      | some (_, wr, regSet, sh) =>
        if regSet ≠ ∅ then 0
        else match wr with
          | .arith _ _ => 0
          | _ => sh.delta := by
  classical
  let _ := M
  unfold stepDelta; rw [hq, hcell]; rfl

theorem step_some_inr (M : KTuringMachine K bo) (cfg : M.Config) {q : M.Q} {a : K}
    (hq : cfg.state = some q) (hcell : cfg.tape 1 = .inr a) :
    M.step cfg =
      let cond : Bool := by
        classical
        exact decide (bo.evalRel (M.branchPred q).1.toRelOp a (cfg.regs (M.branchPred q).2))
      match M.delta q (.inr cond) with
      | none => { cfg with state := none }
      | some (q', wr, regSet, sh) =>
        let newCell : M.Γ ⊕ K :=
          match wr with
          | .sym g' => .inl g'
          | .val c => .inr c
          | .keep => .inr a
          | .arith aop rArg => .inr (aop.apply a (cfg.regs rArg))
        let newRegs : M.R → K := fun r => if r ∈ regSet then a else cfg.regs r
        { state := some q', regs := newRegs,
          tape := sh.apply (Function.update cfg.tape 1 newCell) } := by
  classical
  unfold step; rw [hq, hcell]; rfl

theorem stepDelta_some_inr (M : KTuringMachine K bo) (cfg : M.Config) {q : M.Q} {a : K}
    (hq : cfg.state = some q) (hcell : cfg.tape 1 = .inr a) :
    M.stepDelta cfg =
      let cond : Bool := by
        classical
        exact decide (bo.evalRel (M.branchPred q).1.toRelOp a (cfg.regs (M.branchPred q).2))
      match M.delta q (.inr cond) with
      | none => 0
      | some (_, _, _, sh) => sh.delta := by
  classical
  unfold stepDelta; rw [hq, hcell]; rfl

theorem stepDelta_abs_le_one (M : KTuringMachine K bo) (cfg : M.Config) :
    -1 ≤ M.stepDelta cfg ∧ M.stepDelta cfg ≤ 1 := by
  classical
  unfold stepDelta
  rcases hst : cfg.state with _ | q
  · dsimp only; omega
  · dsimp only
    rcases hcell : cfg.tape 1 with g | a
    · dsimp only
      rcases hδ : M.delta q (.inl g) with _ | ⟨q', wr, regSet, sh⟩
      · dsimp only; omega
      · dsimp only
        split_ifs
        · omega
        · cases wr <;> cases sh <;> simp [KTMShift.delta]
    · dsimp only
      rcases hδ : M.delta q (.inr (decide (bo.evalRel (M.branchPred q).1.toRelOp a
          (cfg.regs (M.branchPred q).2)))) with _ | ⟨q', wr, regSet, sh⟩
      · dsimp only; omega
      · dsimp only; cases sh <;> simp [KTMShift.delta]

/-- Run `M` for `t` steps from configuration `cfg`. -/
noncomputable def run (M : KTuringMachine K bo) (t : ℕ) (cfg : M.Config) : M.Config :=
  (M.step)^[t] cfg

@[simp] theorem run_zero (M : KTuringMachine K bo) (cfg : M.Config) :
    M.run 0 cfg = cfg := by rfl

theorem run_succ (M : KTuringMachine K bo) (t : ℕ) (cfg : M.Config) :
    M.run (t + 1) cfg = M.run t (M.step cfg) :=
  Function.iterate_succ_apply M.step t cfg

theorem run_add (M : KTuringMachine K bo) (t₁ t₂ : ℕ) (cfg : M.Config) :
    M.run (t₁ + t₂) cfg = M.run t₂ (M.run t₁ cfg) := by
  let _ := M
  unfold run; rw [add_comm, Function.iterate_add_apply]

theorem run_halted (M : KTuringMachine K bo) (t : ℕ) (regs : M.R → K) (tape : M.Tape) :
    M.run t ⟨none, regs, tape⟩ = ⟨none, regs, tape⟩ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [M.run_succ, M.step_halted, ih]

/-! ### Space Tracking and Contiguous-Interval Bounds -/

/-- Absolute shift offset after `t` steps starting from `(cfg, pos)`. -/
noncomputable def tracePos (M : KTuringMachine K bo) : ℕ → M.Config → ℤ → ℤ
  | 0, _, pos => pos
  | t + 1, cfg, pos => M.tracePos t (M.step cfg) (pos + M.stepDelta cfg)

@[simp] theorem tracePos_zero (M : KTuringMachine K bo) (cfg : M.Config) (pos : ℤ) :
    M.tracePos 0 cfg pos = pos := by rfl

theorem tracePos_succ (M : KTuringMachine K bo) (t : ℕ) (cfg : M.Config) (pos : ℤ) :
    M.tracePos (t + 1) cfg pos = M.tracePos t (M.step cfg) (pos + M.stepDelta cfg) := by rfl

/-- Set of absolute tape coordinates `pos + 1` visited by the head during `t` steps from
`(cfg, pos)` (including both initial and final head coordinates). -/
noncomputable def traceCells (M : KTuringMachine K bo) : ℕ → M.Config → ℤ → Finset ℤ
  | 0, _, pos => {pos + 1}
  | t + 1, cfg, pos => insert (pos + 1) (M.traceCells t (M.step cfg) (pos + M.stepDelta cfg))

@[simp] theorem traceCells_zero (M : KTuringMachine K bo) (cfg : M.Config) (pos : ℤ) :
    M.traceCells 0 cfg pos = {pos + 1} := by rfl

theorem traceCells_succ (M : KTuringMachine K bo) (t : ℕ) (cfg : M.Config) (pos : ℤ) :
    M.traceCells (t + 1) cfg pos =
      insert (pos + 1) (M.traceCells t (M.step cfg) (pos + M.stepDelta cfg)) := by rfl

theorem start_mem_traceCells (M : KTuringMachine K bo) (t : ℕ) (cfg : M.Config) (pos : ℤ) :
    pos + 1 ∈ M.traceCells t cfg pos := by
  let _ := M
  cases t <;> simp [traceCells]

theorem end_mem_traceCells (M : KTuringMachine K bo) (t : ℕ) (cfg : M.Config) (pos : ℤ) :
    M.tracePos t cfg pos + 1 ∈ M.traceCells t cfg pos := by
  induction t generalizing cfg pos with
  | zero => simp [tracePos, traceCells]
  | succ t ih =>
    rw [tracePos_succ, traceCells_succ]
    exact Finset.mem_insert_of_mem (ih (M.step cfg) (pos + M.stepDelta cfg))

/-- Because each `K`-TM step shifts by `-1`, `0`, or `+1`, `traceCells t cfg pos` is always a
contiguous integer interval `Finset.Icc lo hi` containing `pos + 1` and `tracePos t cfg pos + 1`. -/
theorem exists_Icc_traceCells (M : KTuringMachine K bo) (t : ℕ) (cfg : M.Config) (pos : ℤ) :
    ∃ lo hi : ℤ, lo ≤ pos + 1 ∧ pos + 1 ≤ hi ∧ M.traceCells t cfg pos = Finset.Icc lo hi := by
  induction t generalizing cfg pos with
  | zero =>
    refine ⟨pos + 1, pos + 1, le_rfl, le_rfl, ?_⟩
    ext x; simp
  | succ t ih =>
    obtain ⟨lo, hi, hlo, hhi, hEq⟩ := ih (M.step cfg) (pos + M.stepDelta cfg)
    have hd := M.stepDelta_abs_le_one cfg
    refine ⟨min (pos + 1) lo, max (pos + 1) hi, min_le_left _ _, le_max_left _ _, ?_⟩
    rw [traceCells_succ, hEq]
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega

/-- Any cell outside the visited interval `[lo, hi]` keeps its initial value across `t` steps. -/
theorem run_tape_eq_outside (M : KTuringMachine K bo) (t : ℕ) (cfg : M.Config) (pos lo hi : ℤ)
    (hsub : M.traceCells t cfg pos ⊆ Finset.Icc lo hi) :
    ∀ a : ℤ, (a < lo ∨ hi < a) →
      (M.run t cfg).tape (a - M.tracePos t cfg pos) = cfg.tape (a - pos) := by
  induction t generalizing cfg pos with
  | zero =>
    intro a _; rfl
  | succ t ih =>
    intro a ha
    have hpos_mem : pos + 1 ∈ Finset.Icc lo hi :=
      hsub (by rw [traceCells_succ]; exact Finset.mem_insert_self _ _)
    simp only [Finset.mem_Icc] at hpos_mem
    have hsub' : M.traceCells t (M.step cfg) (pos + M.stepDelta cfg) ⊆ Finset.Icc lo hi := by
      intro x hx
      exact hsub (by rw [traceCells_succ]; exact Finset.mem_insert_of_mem hx)
    rw [run_succ, tracePos_succ, ih (M.step cfg) (pos + M.stepDelta cfg) hsub' a ha]
    have hne : a - pos ≠ 1 := by omega
    classical
    unfold step stepDelta
    rcases hst : cfg.state with _ | q
    · simp
    · dsimp only
      rcases hcell : cfg.tape 1 with g | v
      · dsimp only
        rcases hδ : M.delta q (.inl g) with _ | ⟨q', wr, regSet, sh⟩
        · simp
        · dsimp only
          split_ifs
          · simp
          · cases wr with
            | arith _ _ => simp
            | keep =>
              simp only [KTMShift.apply_apply]
              congr 1; omega
            | sym g' =>
              simp only [KTMShift.apply_apply]
              have hidx : a - (pos + sh.delta) + sh.delta = a - pos := by omega
              rw [hidx, Function.update_of_ne hne]
            | val c =>
              simp only [KTMShift.apply_apply]
              have hidx : a - (pos + sh.delta) + sh.delta = a - pos := by omega
              rw [hidx, Function.update_of_ne hne]
      · dsimp only
        rcases hδ : M.delta q (.inr (decide (bo.evalRel (M.branchPred q).1.toRelOp v
            (cfg.regs (M.branchPred q).2)))) with _ | ⟨q', wr, regSet, sh⟩
        · simp
        · dsimp only
          simp only [KTMShift.apply_apply]
          have hidx : a - (pos + sh.delta) + sh.delta = a - pos := by omega
          rw [hidx, Function.update_of_ne hne]

/-- Total set of absolute tape coordinates used on input `xs` within `t` steps:
the input cells `[1 .. |xs|]`, all head-visited cells, and the output cells
`[finalPos + 1 .. finalPos + outLen]`. -/
noncomputable def usedCells (M : KTuringMachine K bo) (xs : List K) (t : ℕ) : Finset ℤ :=
  let finalCfg := M.run t (M.initConfig xs)
  let finalPos := M.tracePos t (M.initConfig xs) 0
  let outLen : ℤ := (M.outputLength finalCfg.tape : ℤ)
  Finset.Icc 1 (xs.length : ℤ) ∪
    M.traceCells t (M.initConfig xs) 0 ∪
    Finset.Icc (finalPos + 1) (finalPos + outLen)

/-- Space used by `M` on input `xs` within `t` steps (`main.tex:636-637`). -/
noncomputable def spaceUsed (M : KTuringMachine K bo) (xs : List K) (t : ℕ) : ℕ :=
  (M.usedCells xs t).card

/-- `usedCells` is always a contiguous interval `Finset.Icc lo hi` whose width `hi - lo + 1`
equals `spaceUsed M xs t` (and contains `[1, |xs|]`, all visited cells, and the output band). -/
theorem exists_Icc_usedCells (M : KTuringMachine K bo) (xs : List K) (t : ℕ) :
    ∃ lo hi : ℤ,
      lo ≤ 1 ∧ 1 ≤ hi ∧
      Finset.Icc 1 (xs.length : ℤ) ⊆ Finset.Icc lo hi ∧
      M.traceCells t (M.initConfig xs) 0 ⊆ Finset.Icc lo hi ∧
      Finset.Icc (M.tracePos t (M.initConfig xs) 0 + 1)
        (M.tracePos t (M.initConfig xs) 0 + (M.outputLength (M.run t (M.initConfig xs)).tape : ℤ))
        ⊆ Finset.Icc lo hi ∧
      (hi - lo + 1).toNat = M.spaceUsed xs t := by
  obtain ⟨lo, hi, hlo1, hhi1, hEq⟩ := M.exists_Icc_traceCells t (M.initConfig xs) 0
  have h01 : (0 : ℤ) + 1 = 1 := by omega
  rw [h01] at hlo1 hhi1
  set fPos := M.tracePos t (M.initConfig xs) 0
  set outL : ℤ := (M.outputLength (M.run t (M.initConfig xs)).tape : ℤ)
  have hfmem : fPos + 1 ∈ Finset.Icc lo hi := by
    rw [← hEq]; exact M.end_mem_traceCells t (M.initConfig xs) 0
  simp only [Finset.mem_Icc] at hfmem
  set hi' := max hi (max (xs.length : ℤ) (fPos + outL))
  have hused : M.usedCells xs t = Finset.Icc lo hi' := by
    unfold usedCells
    dsimp only
    rw [hEq]
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    have hle_out : 0 ≤ outL := Nat.cast_nonneg _
    have hle_len : 0 ≤ (xs.length : ℤ) := Nat.cast_nonneg _
    omega
  refine ⟨lo, hi', hlo1, le_trans hhi1 (le_max_left _ _), ?_, ?_, ?_, ?_⟩
  · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  · rw [hEq]; intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  · unfold spaceUsed
    rw [hused, Int.card_Icc]
    congr 1; omega

/-! ### Halting and Computability Definitions (`main.tex:632-637`) -/

/-- `M` halts on `xs` within `t` steps with `K`-valued output `ys`. -/
def HaltsWith (M : KTuringMachine K bo) (xs ys : List K) (t : ℕ) : Prop :=
  (M.run t (M.initConfig xs)).state = none ∧
  M.HasKOutput (M.run t (M.initConfig xs)).tape ys

theorem haltsWith_iff (M : KTuringMachine K bo) {xs ys : List K} {t : ℕ} :
    M.HaltsWith xs ys t ↔
      (M.run t (M.initConfig xs)).state = none ∧
      M.HasKOutput (M.run t (M.initConfig xs)).tape ys := by rfl

theorem spaceUsed_le_of_traceCells_subset (M : KTuringMachine K bo) (xs : List K) {t : ℕ}
    {lo hi : ℤ} (hsub : M.traceCells t (M.initConfig xs) 0 ⊆ Finset.Icc lo hi) :
    M.spaceUsed xs t ≤
      (max hi (max (xs.length : ℤ)
        (M.tracePos t (M.initConfig xs) 0 +
          (M.outputLength (M.run t (M.initConfig xs)).tape : ℤ))) - min lo 1 + 1).toNat := by
  unfold spaceUsed usedCells
  dsimp only
  set LO : ℤ := min lo 1
  set HI : ℤ := max hi (max (xs.length : ℤ)
    (M.tracePos t (M.initConfig xs) 0 +
      (M.outputLength (M.run t (M.initConfig xs)).tape : ℤ)))
  have hsubAll :
      Finset.Icc 1 (xs.length : ℤ) ∪ M.traceCells t (M.initConfig xs) 0 ∪
      Finset.Icc (M.tracePos t (M.initConfig xs) 0 + 1)
        (M.tracePos t (M.initConfig xs) 0 +
          (M.outputLength (M.run t (M.initConfig xs)).tape : ℤ)) ⊆ Finset.Icc LO HI := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_Icc] at hx ⊢
    rcases hx with (⟨h1, h2⟩ | htr) | ⟨h1, h2⟩
    · exact ⟨by dsimp only [LO]; omega, by dsimp only [HI]; omega⟩
    · have := Finset.mem_Icc.mp (hsub htr)
      exact ⟨by dsimp only [LO]; omega, by dsimp only [HI]; omega⟩
    · have hEnd := Finset.mem_Icc.mp (hsub (M.end_mem_traceCells t (M.initConfig xs) 0))
      exact ⟨by dsimp only [LO]; omega, by dsimp only [HI]; omega⟩
  have hcard := Finset.card_le_card hsubAll
  rw [Int.card_Icc] at hcard
  simpa only [show HI + 1 - LO = HI - LO + 1 by omega] using hcard

theorem HaltsWith.mono {M : KTuringMachine K bo} {xs ys : List K} {t₁ t₂ : ℕ}
    (h : M.HaltsWith xs ys t₁) (hle : t₁ ≤ t₂) : M.HaltsWith xs ys t₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨hs, ho⟩ := h
  have hrun : M.run (t₁ + k) (M.initConfig xs) = M.run t₁ (M.initConfig xs) := by
    rw [run_add]
    have hcfg : M.run t₁ (M.initConfig xs) =
        ⟨none, (M.run t₁ (M.initConfig xs)).regs, (M.run t₁ (M.initConfig xs)).tape⟩ :=
      Config.ext hs rfl rfl
    rw [hcfg, run_halted]
  exact ⟨hrun ▸ hs, hrun ▸ ho⟩

/-- `M` computes `f : List K → List K` within time bound `t : ℕ → ℕ` and space bound `s : ℕ → ℕ`
(`main.tex:644-648`). -/
def ComputesInTimeAndSpace (M : KTuringMachine K bo) (f : List K → List K)
    (t s : ℕ → ℕ) : Prop :=
  ∀ xs : List K,
    M.HaltsWith xs (f xs) (t xs.length) ∧ M.spaceUsed xs (t xs.length) ≤ s xs.length

theorem computesInTimeAndSpace_iff (M : KTuringMachine K bo) {f : List K → List K}
    {t s : ℕ → ℕ} :
    M.ComputesInTimeAndSpace f t s ↔
      ∀ xs : List K,
        M.HaltsWith xs (f xs) (t xs.length) ∧ M.spaceUsed xs (t xs.length) ≤ s xs.length := by rfl

/-! ### General Input Alphabet `Σ ⊆ (Γ \ {b}) ∪ K` (`main.tex:571, 628-637`) -/

/-- Type of input symbols `Σ ⊆ (Γ \ {b}) ∪ K` of a `K`-Turing machine (`main.tex:571`). -/
abbrev InputSym (M : KTuringMachine K bo) : Type u :=
  { s : M.Γ ⊕ K // s ∈ M.inputAlphabet }

/-- General input tape `g_I(x_1, ..., x_n) = (..., b . x_1, ..., x_n, b, ...)` for `xs : Σ^*`
(`main.tex:628-629`). -/
@[expose] def inputTapeSigma (M : KTuringMachine K bo) (xs : List M.InputSym) : M.Tape :=
  fun i =>
    if h : 1 ≤ i ∧ i ≤ (xs.length : ℤ) then
      (xs[(i - 1).toNat]'(by omega)).1
    else
      .inl M.blank

theorem inputTapeSigma_apply_pos (M : KTuringMachine K bo) (xs : List M.InputSym) {k : ℕ}
    (hk : k < xs.length) :
    M.inputTapeSigma xs ((k : ℤ) + 1) = (xs[k]'hk).1 := by
  have h1 : 1 ≤ (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ (xs.length : ℤ) := by omega
  let _ := M
  simp only [inputTapeSigma, h1, and_self, ↓reduceDIte]
  congr 1
  have hk' : ((k : ℤ) + 1 - 1).toNat = k := by omega
  simp only [hk']

theorem inputTapeSigma_apply_le_zero (M : KTuringMachine K bo) (xs : List M.InputSym) {i : ℤ}
    (hi : i ≤ 0) :
    M.inputTapeSigma xs i = .inl M.blank := by
  have h : ¬ (1 ≤ i ∧ i ≤ (xs.length : ℤ)) := by omega
  let _ := M
  simp only [inputTapeSigma, h, ↓reduceDIte]

theorem inputTapeSigma_apply_gt (M : KTuringMachine K bo) (xs : List M.InputSym) {i : ℤ}
    (hi : (xs.length : ℤ) < i) :
    M.inputTapeSigma xs i = .inl M.blank := by
  have h : ¬ (1 ≤ i ∧ i ≤ (xs.length : ℤ)) := by omega
  let _ := M
  simp only [inputTapeSigma, h, ↓reduceDIte]

/-- Initial configuration on an arbitrary `Σ^*` input (`main.tex:565, 628-629`). -/
@[expose] def initConfigSigma (M : KTuringMachine K bo) (xs : List M.InputSym) : M.Config where
  state := some M.q₀
  regs := fun _ => 0
  tape := M.inputTapeSigma xs

/-- Predicate stating that a tape's output prefix consists of `Σ`-symbols matching `ys : Σ^*`
followed by `M.blank` at coordinate `|ys| + 1` (`main.tex:630-632`). -/
@[expose] def HasSigmaOutput (M : KTuringMachine K bo) (t : M.Tape) (ys : List M.InputSym) :
    Prop :=
  (∀ k : ℕ, (hk : k < ys.length) → t ((k : ℤ) + 1) = (ys[k]'hk).1) ∧
  t ((ys.length : ℤ) + 1) = .inl M.blank

theorem hasSigmaOutput_iff (M : KTuringMachine K bo) {t : M.Tape} {ys : List M.InputSym} :
    M.HasSigmaOutput t ys ↔
      (∀ k : ℕ, (hk : k < ys.length) → t ((k : ℤ) + 1) = (ys[k]'hk).1) ∧
      t ((ys.length : ℤ) + 1) = .inl M.blank := by rfl

theorem outputLength_of_hasSigmaOutput (M : KTuringMachine K bo) {t : M.Tape}
    {ys : List M.InputSym} (h : M.HasSigmaOutput t ys) :
    M.outputLength t = ys.length := by
  rw [M.outputLength_eq_iff ⟨ys.length, h.2⟩]
  refine ⟨fun k hk => ?_, h.2⟩
  rw [h.1 k hk]
  intro heq
  exact M.blank_notMem_inputAlphabet (heq ▸ (ys[k]'hk).2)

theorem outputSymbols_of_hasSigmaOutput (M : KTuringMachine K bo) {t : M.Tape}
    {ys : List M.InputSym} (h : M.HasSigmaOutput t ys) :
    M.outputSymbols t = ys.map Subtype.val := by
  apply List.ext_getElem
  · simp [outputSymbols, M.outputLength_of_hasSigmaOutput h]
  · intro i hi1 hi2
    simp only [outputSymbols, List.getElem_ofFn, List.getElem_map]
    exact h.1 i (by simpa using hi2)

/-- Total set of absolute tape coordinates used on `Σ^*` input `xs` within `t` steps. -/
@[expose] noncomputable def usedCellsSigma (M : KTuringMachine K bo) (xs : List M.InputSym)
    (t : ℕ) : Finset ℤ :=
  let finalCfg := M.run t (M.initConfigSigma xs)
  let finalPos := M.tracePos t (M.initConfigSigma xs) 0
  let outLen : ℤ := (M.outputLength finalCfg.tape : ℤ)
  Finset.Icc 1 (xs.length : ℤ) ∪
    M.traceCells t (M.initConfigSigma xs) 0 ∪
    Finset.Icc (finalPos + 1) (finalPos + outLen)

theorem usedCellsSigma_eq (M : KTuringMachine K bo) (xs : List M.InputSym) (t : ℕ) :
    M.usedCellsSigma xs t =
      Finset.Icc 1 (xs.length : ℤ) ∪
        M.traceCells t (M.initConfigSigma xs) 0 ∪
        Finset.Icc (M.tracePos t (M.initConfigSigma xs) 0 + 1)
          (M.tracePos t (M.initConfigSigma xs) 0 +
            (M.outputLength (M.run t (M.initConfigSigma xs)).tape : ℤ)) := by rfl

/-- Space used by `M` on `Σ^*` input `xs` within `t` steps (`main.tex:636-637`). -/
@[expose] noncomputable def spaceUsedSigma (M : KTuringMachine K bo) (xs : List M.InputSym)
    (t : ℕ) : ℕ :=
  (M.usedCellsSigma xs t).card

theorem spaceUsedSigma_eq (M : KTuringMachine K bo) (xs : List M.InputSym) (t : ℕ) :
    M.spaceUsedSigma xs t = (M.usedCellsSigma xs t).card := by rfl

/-- `M` halts on `xs : Σ^*` within `t` steps with `Σ^*`-valued output `ys`. -/
@[expose] def HaltsWithSigma (M : KTuringMachine K bo) (xs ys : List M.InputSym) (t : ℕ) : Prop :=
  (M.run t (M.initConfigSigma xs)).state = none ∧
  M.HasSigmaOutput (M.run t (M.initConfigSigma xs)).tape ys

theorem haltsWithSigma_iff (M : KTuringMachine K bo) {xs ys : List M.InputSym} {t : ℕ} :
    M.HaltsWithSigma xs ys t ↔
      (M.run t (M.initConfigSigma xs)).state = none ∧
      M.HasSigmaOutput (M.run t (M.initConfigSigma xs)).tape ys := by rfl

theorem HaltsWithSigma.mono {M : KTuringMachine K bo} {xs ys : List M.InputSym} {t₁ t₂ : ℕ}
    (h : M.HaltsWithSigma xs ys t₁) (hle : t₁ ≤ t₂) : M.HaltsWithSigma xs ys t₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨hs, ho⟩ := h
  have hrun : M.run (t₁ + k) (M.initConfigSigma xs) = M.run t₁ (M.initConfigSigma xs) := by
    rw [run_add]
    have hcfg : M.run t₁ (M.initConfigSigma xs) =
        ⟨none, (M.run t₁ (M.initConfigSigma xs)).regs,
          (M.run t₁ (M.initConfigSigma xs)).tape⟩ :=
      Config.ext hs rfl rfl
    rw [hcfg, run_halted]
  exact ⟨hrun ▸ hs, hrun ▸ ho⟩

/-- `M` computes `f : Σ^* → Σ^*` within time bound `t` and space bound `s`
(`main.tex:635-637`). -/
@[expose] def ComputesSigmaInTimeAndSpace (M : KTuringMachine K bo)
    (f : List M.InputSym → List M.InputSym) (t s : ℕ → ℕ) : Prop :=
  ∀ xs : List M.InputSym,
    M.HaltsWithSigma xs (f xs) (t xs.length) ∧
    M.spaceUsedSigma xs (t xs.length) ≤ s xs.length

theorem computesSigmaInTimeAndSpace_iff (M : KTuringMachine K bo)
    {f : List M.InputSym → List M.InputSym} {t s : ℕ → ℕ} :
    M.ComputesSigmaInTimeAndSpace f t s ↔
      ∀ xs : List M.InputSym,
        M.HaltsWithSigma xs (f xs) (t xs.length) ∧
        M.spaceUsedSigma xs (t xs.length) ≤ s xs.length := by rfl

/-- Embed `xs : List K` into `List M.InputSym` whenever `K ⊆ Σ`. -/
@[expose] def liftKList (M : KTuringMachine K bo) (hK : Set.range Sum.inr ⊆ M.inputAlphabet)
    (xs : List K) : List M.InputSym :=
  xs.map fun a => ⟨.inr a, hK ⟨a, rfl⟩⟩

theorem liftKList_eq (M : KTuringMachine K bo) (hK : Set.range Sum.inr ⊆ M.inputAlphabet)
    (xs : List K) :
    M.liftKList hK xs = xs.map fun a => ⟨.inr a, hK ⟨a, rfl⟩⟩ := by rfl

@[simp]
theorem liftKList_length (M : KTuringMachine K bo) (hK : Set.range Sum.inr ⊆ M.inputAlphabet)
    (xs : List K) : (M.liftKList hK xs).length = xs.length := by
  let _ := M
  exact List.length_map _

theorem inputTapeSigma_liftKList (M : KTuringMachine K bo)
    (hK : Set.range Sum.inr ⊆ M.inputAlphabet) (xs : List K) :
    M.inputTapeSigma (M.liftKList hK xs) = M.inputTape xs := by
  let _ := M
  funext i
  simp only [inputTapeSigma, inputTape, liftKList, List.length_map]
  split_ifs with h <;> simp

theorem initConfigSigma_liftKList (M : KTuringMachine K bo)
    (hK : Set.range Sum.inr ⊆ M.inputAlphabet) (xs : List K) :
    M.initConfigSigma (M.liftKList hK xs) = M.initConfig xs := by
  let _ := M
  ext <;> simp [initConfigSigma, initConfig, inputTapeSigma_liftKList]

theorem hasSigmaOutput_liftKList_iff (M : KTuringMachine K bo)
    (hK : Set.range Sum.inr ⊆ M.inputAlphabet) (t : M.Tape) (ys : List K) :
    M.HasSigmaOutput t (M.liftKList hK ys) ↔ M.HasKOutput t ys := by
  let _ := M
  simp [HasSigmaOutput, HasKOutput, liftKList]

theorem haltsWithSigma_liftKList_iff (M : KTuringMachine K bo)
    (hK : Set.range Sum.inr ⊆ M.inputAlphabet) (xs ys : List K) (t : ℕ) :
    M.HaltsWithSigma (M.liftKList hK xs) (M.liftKList hK ys) t ↔ M.HaltsWith xs ys t := by
  let _ := M
  simp [HaltsWithSigma, HaltsWith, initConfigSigma_liftKList, hasSigmaOutput_liftKList_iff]

theorem spaceUsedSigma_liftKList (M : KTuringMachine K bo)
    (hK : Set.range Sum.inr ⊆ M.inputAlphabet) (xs : List K) (t : ℕ) :
    M.spaceUsedSigma (M.liftKList hK xs) t = M.spaceUsed xs t := by
  let _ := M
  simp [spaceUsedSigma, usedCellsSigma, spaceUsed, usedCells, initConfigSigma_liftKList]

end KTuringMachine

/-- Non-vacuity witness of a `K`-TM with mixed input alphabet `Σ ⊆ (Γ \ {b}) ∪ K` containing a
non-blank symbol of `Γ \ {b}` (`true : Bool`) alongside `K = ℕ`, computing the identity on `Σ^*`. -/
example :
    ∃ (M : KTuringMachine ℕ .unordered),
      (∃ g : M.Γ, g ≠ M.blank ∧ .inl g ∈ M.inputAlphabet) ∧
      (.inr 0 ∈ M.inputAlphabet) ∧
      M.ComputesSigmaInTimeAndSpace id (fun _ => 1) (fun n => max n 1) := by
  let M : KTuringMachine ℕ .unordered :=
    { Q := Unit
      q₀ := ()
      R := Unit
      branchPred := fun _ => (.eq, ())
      branchPred_allowed := fun _ => by simp
      Γ := Bool
      blank := false
      inputAlphabet := {.inl true} ∪ Set.range Sum.inr
      blank_notMem_inputAlphabet := by
        rintro (h | ⟨_, h⟩)
        · exact Bool.false_ne_true (Sum.inl.inj h)
        · exact Sum.inr_ne_inl h
      delta := fun _ _ => none }
  refine ⟨M, ⟨true, by decide, Or.inl rfl⟩, Or.inr ⟨0, rfl⟩, fun xs => ?_⟩
  have hrun : M.run 1 (M.initConfigSigma xs) =
      ⟨none, fun _ => 0, M.inputTapeSigma xs⟩ := by
    rw [KTuringMachine.run_succ, KTuringMachine.run_zero]
    rcases h1 : M.inputTapeSigma xs 1 with g | a
    · rw [M.step_some_inl _ rfl h1]; rfl
    · rw [M.step_some_inr _ rfl h1]; rfl
  have hpos : M.tracePos 1 (M.initConfigSigma xs) 0 = 0 := by
    rw [KTuringMachine.tracePos_succ, KTuringMachine.tracePos_zero]
    rcases h1 : M.inputTapeSigma xs 1 with g | a
    · rw [M.stepDelta_some_inl _ rfl h1]; rfl
    · rw [M.stepDelta_some_inr _ rfl h1]; rfl
  have hcells : M.traceCells 1 (M.initConfigSigma xs) 0 = {1} := by
    rw [KTuringMachine.traceCells_succ, KTuringMachine.traceCells_zero]
    rcases h1 : M.inputTapeSigma xs 1 with g | a
    · rw [M.stepDelta_some_inl _ rfl h1]
      simp [M]
    · rw [M.stepDelta_some_inr _ rfl h1]
      simp [M]
  have hout : M.HasSigmaOutput (M.inputTapeSigma xs) xs := by
    refine ⟨fun k hk => ?_, ?_⟩
    · have h : 1 ≤ (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ (xs.length : ℤ) := by omega
      simp [KTuringMachine.inputTapeSigma, h]
    · simp [KTuringMachine.inputTapeSigma]
  refine ⟨⟨by simp [hrun], by simp [hrun, hout]⟩, ?_⟩
  have houtLen : M.outputLength (M.inputTapeSigma xs) = xs.length :=
    M.outputLength_of_hasSigmaOutput hout
  have hsub : M.usedCellsSigma xs 1 ⊆ Finset.Icc 1 (max (xs.length : ℤ) 1) := by
    intro z hz
    simp only [KTuringMachine.usedCellsSigma, hrun, hpos, houtLen, hcells,
      Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hz ⊢
    rcases hz with (⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩ <;> omega
  have hcard : (M.usedCellsSigma xs 1).card ≤ (Finset.Icc 1 (max (xs.length : ℤ) 1)).card :=
    Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  change (M.usedCellsSigma xs 1).card ≤ max xs.length 1
  omega

end Papers.arxiv_2502_12939
