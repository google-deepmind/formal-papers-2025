module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Geißler, Tobias Winkler, "Weighted
   Automata for Exact Inference in Discrete Probabilistic Programs", arXiv:2509.15074,
   https://arxiv.org/abs/2509.15074. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15074.WeightedAutomata
public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Rectangular Guards, Guard DFAs, and `ReDiP` Syntax (Section 3, Definitions 3–4, Lemma 2)

This module formalizes Section 3 (`main.tex:703-788`) of Geißler & Winkler (`arXiv:2509.15074`):
rectangular guards `Guard V`, finite guard DFAs `guardDFA` (Table 1, Figure `fig:guardAutomata`),
Definition 4 (`def:modelingGuard`), Lemma 2 (`guardDFA_modelsGuard`), and Definition 3
(`def:syntax-redip`: loop-free `ReDiP` syntax and syntactic size parameters).

## Main definitions

* `Papers.arxiv_2509_15074.Guard`, `Papers.arxiv_2509_15074.Guard.eval`: rectangular guards
  (`X < n`, `X ≡_m n` with `n < m`, conjunction, negation) and their valuation semantics (Table 1).
* `Papers.arxiv_2509_15074.FinDFA`, `Papers.arxiv_2509_15074.guardDFA`: finite DFAs over
  `Fin numStates` (`numStates > 0`) implementing Table 1 and Figure `fig:guardAutomata`.
* `Papers.arxiv_2509_15074.nfaModelsGuard`, `Papers.arxiv_2509_15074.dfaModelsGuard`:
  Definition 4 (`def:modelingGuard`).
* `Papers.arxiv_2509_15074.ReDiP`: Definition 3 (`def:syntax-redip`), loop-free `ReDiP`
  probabilistic program syntax together with syntactic size metrics (`size`, `maxConst`,
  `maxGuardSize`, `maxDistSize`, `maxDistFullSize`) and the `iid`-free predicate `HasNoIID`.

## Main results

* `Papers.arxiv_2509_15074.nfaModelsGuard_perm_closed`,
  `Papers.arxiv_2509_15074.dfaModelsGuard_perm_closed`: any automaton modeling a guard accepts a
  permutation-closed language (`main.tex:779`).
* `Papers.arxiv_2509_15074.guardDFA_modelsGuard`: Lemma 2 (`main.tex:781-787`) — `guardDFA φ` is a
  DFA modeling `φ` in the sense of Definition 4.
* `Papers.arxiv_2509_15074.guardDFA_numStates_le`: state-count bound
  `(guardDFA φ).numStates ≤ (φ.maxConst + 1) ^ φ.size`.
-/

public section

namespace Papers.arxiv_2509_15074

open scoped NNReal

/-! ### Rectangular Guards and Semantics (`def:syntax-redip`, `tab:guards`) -/

/-- Rectangular guards `φ` of `ReDiP` (Definition 3, `main.tex:726`). -/
inductive Guard (V : Type) where
  /-- Strict upper bound `X < n`. -/
  | lt (X : V) (n : ℕ)
  /-- Modular congruence `X ≡_m n` with `n < m`. -/
  | modEq (X : V) (m n : ℕ) (h : n < m)
  /-- Conjunction `φ₁ ∧ φ₂`. -/
  | and (φ₁ φ₂ : Guard V)
  /-- Negation `¬φ`. -/
  | not (φ : Guard V)

namespace Guard

variable {V : Type}

/-- Valuation semantics `σ ⊨ φ` (Table 1, `main.tex:752-767`). -/
@[expose] def eval : Guard V → (V →₀ ℕ) → Prop
  | .lt X n, σ => σ X < n
  | .modEq X m n _, σ => σ X % m = n
  | .and φ₁ φ₂, σ => φ₁.eval σ ∧ φ₂.eval σ
  | .not φ, σ => ¬ φ.eval σ

/-- Decidable Boolean evaluator for guards. -/
@[expose] def evalBool : Guard V → (V →₀ ℕ) → Bool
  | .lt X n, σ => decide (σ X < n)
  | .modEq X m n _, σ => decide (σ X % m = n)
  | .and φ₁ φ₂, σ => φ₁.evalBool σ && φ₂.evalBool σ
  | .not φ, σ => !φ.evalBool σ

theorem evalBool_eq_true (φ : Guard V) (σ : V →₀ ℕ) :
    φ.evalBool σ = true ↔ φ.eval σ := by
  induction φ with
  | lt X n => simp [evalBool, eval]
  | modEq X m n h => simp [evalBool, eval]
  | and φ₁ φ₂ ih₁ ih₂ => simp [evalBool, eval, ih₁, ih₂]
  | not φ ih => simp [evalBool, eval, ← Bool.not_eq_true, ih]

theorem evalBool_eq_false (φ : Guard V) (σ : V →₀ ℕ) :
    φ.evalBool σ = false ↔ ¬ φ.eval σ := by
  rw [← Bool.not_eq_true, evalBool_eq_true]

/-- Number of atomic guards in `φ` (`η` in `main.tex:1087`). -/
@[expose] def size : Guard V → ℕ
  | .lt _ _ => 1
  | .modEq _ _ _ _ => 1
  | .and φ₁ φ₂ => φ₁.size + φ₂.size
  | .not φ => φ.size

theorem size_pos (φ : Guard V) : 0 < φ.size := by
  induction φ with
  | lt _ _ => exact Nat.one_pos
  | modEq _ _ _ _ => exact Nat.one_pos
  | and _ _ ih₁ _ => exact Nat.add_pos_left ih₁ _
  | not _ ih => exact ih

/-- Maximum numeric constant occurring in `φ`. -/
@[expose] def maxConst : Guard V → ℕ
  | .lt _ n => n
  | .modEq _ m _ _ => m
  | .and φ₁ φ₂ => max φ₁.maxConst φ₂.maxConst
  | .not φ => φ.maxConst

/-- Syntactic sugar `X ≥ n := ¬(X < n)`. -/
@[expose] def ge (X : V) (n : ℕ) : Guard V := .not (.lt X n)

/-- Syntactic sugar `X ≤ n := X < n + 1`. -/
@[expose] def le (X : V) (n : ℕ) : Guard V := .lt X (n + 1)

/-- Syntactic sugar `X > n := ¬(X < n + 1)`. -/
@[expose] def gt (X : V) (n : ℕ) : Guard V := .not (.lt X (n + 1))

/-- Syntactic sugar `X = n := (X < n + 1) ∧ ¬(X < n)`. -/
@[expose] def eq (X : V) (n : ℕ) : Guard V := .and (.lt X (n + 1)) (.not (.lt X n))

/-- Syntactic sugar `φ₁ ∨ φ₂ := ¬(¬φ₁ ∧ ¬φ₂)`. -/
@[expose] def or (φ₁ φ₂ : Guard V) : Guard V := .not (.and (.not φ₁) (.not φ₂))

/-- Syntactic sugar `φ₁ → φ₂ := ¬(φ₁ ∧ ¬φ₂)`. -/
@[expose] def imp (φ₁ φ₂ : Guard V) : Guard V := .not (.and φ₁ (.not φ₂))

/-- Syntactic sugar `false := X < 0` (`fig:guardAutomata`). -/
@[expose] def ff (X : V) : Guard V := .lt X 0

/-- Syntactic sugar `true := ¬(X < 0)`. -/
@[expose] def tt (X : V) : Guard V := .not (.lt X 0)

@[simp] theorem eval_lt (X : V) (n : ℕ) (σ : V →₀ ℕ) : (lt X n).eval σ ↔ σ X < n := Iff.rfl

@[simp] theorem eval_not (φ : Guard V) (σ : V →₀ ℕ) : (not φ).eval σ ↔ ¬ φ.eval σ := Iff.rfl

@[simp] theorem eval_and (φ₁ φ₂ : Guard V) (σ : V →₀ ℕ) :
    (and φ₁ φ₂).eval σ ↔ φ₁.eval σ ∧ φ₂.eval σ := Iff.rfl

@[simp] theorem size_lt (X : V) (n : ℕ) : (lt X n).size = 1 := rfl

@[simp] theorem maxConst_lt (X : V) (n : ℕ) : (lt X n).maxConst = n := rfl

@[simp] theorem eval_ge (X : V) (n : ℕ) (σ : V →₀ ℕ) : (ge X n).eval σ ↔ n ≤ σ X := by
  simp [ge, eval]

@[simp] theorem eval_le (X : V) (n : ℕ) (σ : V →₀ ℕ) : (le X n).eval σ ↔ σ X ≤ n := by
  simp [le]

@[simp] theorem eval_gt (X : V) (n : ℕ) (σ : V →₀ ℕ) : (gt X n).eval σ ↔ n < σ X := by
  simp [gt, eval]

@[simp] theorem eval_eq (X : V) (n : ℕ) (σ : V →₀ ℕ) : (eq X n).eval σ ↔ σ X = n := by
  simp only [eq, eval, Nat.lt_succ_iff, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨le_of_eq h, le_of_eq h.symm⟩⟩

@[simp] theorem eval_or (φ₁ φ₂ : Guard V) (σ : V →₀ ℕ) :
    (or φ₁ φ₂).eval σ ↔ φ₁.eval σ ∨ φ₂.eval σ := by
  simp only [or, eval]
  tauto

@[simp] theorem eval_imp (φ₁ φ₂ : Guard V) (σ : V →₀ ℕ) :
    (imp φ₁ φ₂).eval σ ↔ (φ₁.eval σ → φ₂.eval σ) := by
  simp only [imp, eval]
  tauto

@[simp] theorem eval_ff (X : V) (σ : V →₀ ℕ) : (ff X).eval σ ↔ False := by
  simp [ff]

@[simp] theorem eval_tt (X : V) (σ : V →₀ ℕ) : (tt X).eval σ ↔ True := by
  simp [tt, eval]

end Guard

/-! ### Definition 4: Automata Modeling a Guard (`def:modelingGuard`) -/

/-- Definition 4 (`def:modelingGuard`, `main.tex:770-777`): an NFA `B` over alphabet `V` models
guard `φ` iff `∀ w ∈ V*, w ∈ L(B) ↔ Ψ(w) ⊨ φ`. -/
@[expose] def nfaModelsGuard {V : Type} {Q : Type*} (B : NFA V Q) (φ : Guard V) : Prop :=
  ∀ w : List V, w ∈ B.accepts ↔ φ.eval (FinLinAut.parikh w)

/-- Definition 4 (`def:modelingGuard`) specialized to a DFA `B` over alphabet `V`. -/
@[expose] def dfaModelsGuard {V : Type} {Q : Type*} (B : DFA V Q) (φ : Guard V) : Prop :=
  ∀ w : List V, w ∈ B.accepts ↔ φ.eval (FinLinAut.parikh w)

/-- A DFA models `φ` iff its underlying NFA `B.toNFA` models `φ`. -/
theorem dfaModelsGuard_iff_toNFA {V : Type} {Q : Type*} (B : DFA V Q) (φ : Guard V) :
    dfaModelsGuard B φ ↔ nfaModelsGuard B.toNFA φ := by
  simp only [dfaModelsGuard, nfaModelsGuard, DFA.toNFA_correct]

/-- Permutation closure (`main.tex:779`): the language accepted by any NFA modeling a guard is
closed under word permutations. -/
theorem nfaModelsGuard_perm_closed {V : Type} {Q : Type*} {B : NFA V Q} {φ : Guard V}
    (hB : nfaModelsGuard B φ) {u v : List V} (huv : u.Perm v) :
    u ∈ B.accepts ↔ v ∈ B.accepts := by
  rw [hB u, hB v, (FinLinAut.parikh_eq_iff_perm u v).mpr huv]

/-- Permutation closure (`main.tex:779`) for a DFA modeling a guard. -/
theorem dfaModelsGuard_perm_closed {V : Type} {Q : Type*} {B : DFA V Q} {φ : Guard V}
    (hB : dfaModelsGuard B φ) {u v : List V} (huv : u.Perm v) :
    u ∈ B.accepts ↔ v ∈ B.accepts := by
  rw [hB u, hB v, (FinLinAut.parikh_eq_iff_perm u v).mpr huv]

/-! ### Finite Guard DFAs (`fig:guardAutomata`, `tab:guards`, Lemma 2) -/

/-- A concrete finite DFA with nonempty state set `Fin numStates`. -/
structure FinDFA (V : Type) where
  /-- Number of states `|Q| > 0`. -/
  numStates : ℕ
  /-- Nonemptiness of the state space. -/
  numStates_pos : 0 < numStates
  /-- Underlying Mathlib DFA on `Fin numStates`. -/
  dfa : DFA V (Fin numStates)

namespace FinDFA

variable {V : Type}

/-- Atomic guard DFA `ℬ_{X < n}` on `Fin (n + 1)` (`fig:guardAutomata`): states `0, …, n - 1`
accept, state `n` is an absorbing rejecting sink, `X` transitions `i ↦ min (i + 1) n`, and all
other variables loop. For `n = 0`, this is the 1-state rejecting automaton `ℬ_false`. -/
@[expose] def lt [DecidableEq V] (X : V) (n : ℕ) : FinDFA V where
  numStates := n + 1
  numStates_pos := Nat.succ_pos n
  dfa :=
    { step := fun q Y => if Y = X then ⟨min (q.1 + 1) n, by omega⟩ else q
      start := ⟨0, Nat.succ_pos n⟩
      accept := {q : Fin (n + 1) | q.1 < n} }

theorem lt_step_val [DecidableEq V] (X : V) (n : ℕ) (q : Fin (lt X n).numStates) (Y : V) :
    ((lt X n).dfa.step q Y).1 = if Y = X then min (q.1 + 1) n else q.1 := by
  by_cases h : Y = X <;> simp [lt, h]

theorem eval_lt_val [DecidableEq V] (X : V) (n : ℕ) (w : List V) :
    ((lt X n).dfa.eval w).1 = min (FinLinAut.parikh w X) n := by
  induction w using List.reverseRecOn with
  | nil => simp [lt]
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, FinLinAut.parikh_append, Finsupp.add_apply,
      FinLinAut.parikh_singleton]
    have hstep : ∀ q : Fin (lt X n).numStates, ((lt X n).dfa.step q a).1 =
        if a = X then min (q.1 + 1) n else q.1 := fun q => by
      by_cases h : a = X <;> simp [lt, h]
    rw [hstep]
    by_cases h : a = X
    · subst h
      simp only [ite_true, Finsupp.single_eq_same, ih]
      omega
    · simp only [h, ite_false, Finsupp.single_eq_of_ne (Ne.symm h), add_zero, ih]

theorem lt_modelsGuard [DecidableEq V] (X : V) (n : ℕ) :
    dfaModelsGuard (lt X n).dfa (.lt X n) := by
  intro w
  rw [DFA.mem_accepts]
  change ((lt X n).dfa.eval w).1 < n ↔ FinLinAut.parikh w X < n
  rw [eval_lt_val]
  omega

/-- Atomic guard DFA `ℬ_{X ≡_m n}` (`n < m`) on `Fin m` (`fig:guardAutomata`): cyclic counter
modulo `m` on `X`, self-loops on other variables, accepting state `n`. -/
@[expose] def modEq [DecidableEq V] (X : V) (m n : ℕ) (h : n < m) : FinDFA V where
  numStates := m
  numStates_pos := Nat.pos_of_ne_zero (by omega)
  dfa :=
    { step := fun q Y => if Y = X then ⟨(q.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ else q
      start := ⟨0, by omega⟩
      accept := {q : Fin m | q.1 = n} }

theorem eval_modEq_val [DecidableEq V] (X : V) (m n : ℕ) (h : n < m) (w : List V) :
    ((modEq X m n h).dfa.eval w).1 = FinLinAut.parikh w X % m := by
  induction w using List.reverseRecOn with
  | nil => simp [modEq]
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, FinLinAut.parikh_append, Finsupp.add_apply,
      FinLinAut.parikh_singleton]
    have hstep : ∀ q : Fin (modEq X m n h).numStates, ((modEq X m n h).dfa.step q a).1 =
        if a = X then (q.1 + 1) % m else q.1 := fun q => by
      by_cases ha : a = X <;> simp [modEq, ha]
    rw [hstep]
    by_cases ha : a = X
    · subst ha
      simp only [ite_true, Finsupp.single_eq_same, ih, Nat.mod_add_mod]
    · simp only [ha, ite_false, Finsupp.single_eq_of_ne (Ne.symm ha), add_zero, ih]

theorem modEq_modelsGuard [DecidableEq V] (X : V) (m n : ℕ) (h : n < m) :
    dfaModelsGuard (modEq X m n h).dfa (.modEq X m n h) := by
  intro w
  rw [DFA.mem_accepts]
  change ((modEq X m n h).dfa.eval w).1 = n ↔ FinLinAut.parikh w X % m = n
  rw [eval_modEq_val]

/-- Standard product (intersection) of two `FinDFA`s via Mathlib's `DFA.inter` and
`finProdFinEquiv`. -/
@[expose] def inter (B₁ B₂ : FinDFA V) : FinDFA V where
  numStates := B₁.numStates * B₂.numStates
  numStates_pos := Nat.mul_pos B₁.numStates_pos B₂.numStates_pos
  dfa := (B₁.dfa.inter B₂.dfa).reindex finProdFinEquiv

theorem accepts_inter (B₁ B₂ : FinDFA V) :
    (B₁.inter B₂).dfa.accepts = B₁.dfa.accepts ⊓ B₂.dfa.accepts := by
  simp [inter]

/-- Standard complement of a `FinDFA` via Mathlib's `DFA` complement `B.dfaᶜ`. -/
@[expose] def compl (B : FinDFA V) : FinDFA V where
  numStates := B.numStates
  numStates_pos := B.numStates_pos
  dfa := B.dfaᶜ

theorem accepts_compl (B : FinDFA V) :
    B.compl.dfa.accepts = B.dfa.acceptsᶜ :=
  DFA.accepts_compl B.dfa

end FinDFA

/-- Inductive translation `φ ↦ ℬ_φ` from rectangular guards to finite DFAs (Table 1,
`main.tex:752-767`). -/
@[expose] def guardDFA {V : Type} [DecidableEq V] : Guard V → FinDFA V
  | .lt X n => FinDFA.lt X n
  | .modEq X m n h => FinDFA.modEq X m n h
  | .and φ₁ φ₂ => (guardDFA φ₁).inter (guardDFA φ₂)
  | .not φ => (guardDFA φ).compl

/-- Lemma 2 (`main.tex:781-787`): for every rectangular guard `φ`, `guardDFA φ` is a DFA modeling
`φ` in the sense of Definition 4 (`def:modelingGuard`). -/
theorem guardDFA_modelsGuard {V : Type} [DecidableEq V] (φ : Guard V) :
    dfaModelsGuard (guardDFA φ).dfa φ := by
  induction φ with
  | lt X n => exact FinDFA.lt_modelsGuard X n
  | modEq X m n h => exact FinDFA.modEq_modelsGuard X m n h
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro w
    change w ∈ ((guardDFA φ₁).inter (guardDFA φ₂)).dfa.accepts ↔
      φ₁.eval (FinLinAut.parikh w) ∧ φ₂.eval (FinLinAut.parikh w)
    rw [FinDFA.accepts_inter, Language.mem_inf, ih₁ w, ih₂ w]
  | not φ ih =>
    intro w
    change w ∈ (guardDFA φ).compl.dfa.accepts ↔ ¬ φ.eval (FinLinAut.parikh w)
    rw [FinDFA.accepts_compl]
    exact not_congr (ih w)

/-- State-count upper bound for guard DFAs (`main.tex:1093-1095`):
`|Q(ℬ_φ)| ≤ (maxConst(φ) + 1)^{|φ|}`. -/
theorem guardDFA_numStates_le {V : Type} [DecidableEq V] (φ : Guard V) :
    (guardDFA φ).numStates ≤ (φ.maxConst + 1) ^ φ.size := by
  induction φ with
  | lt X n =>
    simp [guardDFA, FinDFA.lt, Guard.maxConst, Guard.size]
  | modEq X m n h =>
    simp only [guardDFA, FinDFA.modEq, Guard.maxConst, Guard.size, pow_one]
    omega
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [guardDFA, FinDFA.inter, Guard.maxConst, Guard.size, pow_add]
    have h1 : (φ₁.maxConst + 1) ^ φ₁.size ≤ (max φ₁.maxConst φ₂.maxConst + 1) ^ φ₁.size :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_left _ _) 1) _
    have h2 : (φ₂.maxConst + 1) ^ φ₂.size ≤ (max φ₁.maxConst φ₂.maxConst + 1) ^ φ₂.size :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_right _ _) 1) _
    exact Nat.mul_le_mul (ih₁.trans h1) (ih₂.trans h2)
  | not φ ih =>
    simpa [guardDFA, FinDFA.compl, Guard.maxConst, Guard.size] using ih

/-! ### Definition 3: Syntax of Loop-Free `ReDiP` (`def:syntax-redip`) -/

/-- Definition 3 (`def:syntax-redip`, `main.tex:709-729`): syntax of loop-free `ReDiP`
probabilistic programs over variable alphabet `V`. -/
inductive ReDiP (V : Type) where
  /-- Set variable `X` to `0` (`X := 0`). -/
  | assignZero (X : V)
  /-- Increment `X` by constant `n ∈ ℕ` (`X += n`). -/
  | incrConst (X : V) (n : ℕ)
  /-- Increment `X` by a random sample from PGA-definable distribution `D` (`X += D`). -/
  | incrDist (X : V) (D : DistPGA)
  /-- Increment `X` by the value of variable `Y` (`X += Y`). -/
  | incrVar (X Y : V)
  /-- Increment `X` by the sum of `Y` i.i.d. samples from `D` (`X += iid(D, Y)`). -/
  | incrIID (X : V) (D : DistPGA) (Y : V)
  /-- Random branching `{P₁}[p]{P₂}` with probability `p ∈ [0, 1]`. -/
  | coinFlip (P₁ : ReDiP V) (p : ℝ≥0) (hp : p ≤ 1) (P₂ : ReDiP V)
  /-- Conditional branching `if (φ) {P₁} else {P₂}`. -/
  | ite (φ : Guard V) (P₁ P₂ : ReDiP V)
  /-- Monus decrement `X--` (`X := max(X - 1, 0)`). -/
  | decr (X : V)
  /-- Conditioning `observe(φ)`. -/
  | observe (φ : Guard V)
  /-- Sequential composition `P₁ ; P₂`. -/
  | seq (P₁ P₂ : ReDiP V)

namespace ReDiP

variable {V : Type}

/-- Shorthand `skip := (X += 0)` (`main.tex:735`). -/
@[expose] def skip (X : V) : ReDiP V := .incrConst X 0

/-- Program size `|P|` (number of instructions / AST nodes, `main.tex:1086`). -/
@[expose] def size : ReDiP V → ℕ
  | .assignZero _ => 1
  | .incrConst _ _ => 1
  | .incrDist _ _ => 1
  | .incrVar _ _ => 1
  | .incrIID _ _ _ => 1
  | .coinFlip P₁ _ _ P₂ => 1 + P₁.size + P₂.size
  | .ite _ P₁ P₂ => 1 + P₁.size + P₂.size
  | .decr _ => 1
  | .observe _ => 1
  | .seq P₁ P₂ => P₁.size + P₂.size

theorem size_pos (P : ReDiP V) : 0 < P.size := by
  induction P with
  | assignZero _ => exact Nat.one_pos
  | incrConst _ _ => exact Nat.one_pos
  | incrDist _ _ => exact Nat.one_pos
  | incrVar _ _ => exact Nat.one_pos
  | incrIID _ _ _ => exact Nat.one_pos
  | coinFlip _ _ _ _ _ _ => simp only [size]; omega
  | ite _ _ _ _ _ => simp only [size]; omega
  | decr _ => exact Nat.one_pos
  | observe _ => exact Nat.one_pos
  | seq _ _ ih₁ _ => exact Nat.add_pos_left ih₁ _

/-- Largest numeric constant `n` occurring in `P` (`main.tex:1087`). -/
@[expose] def maxConst : ReDiP V → ℕ
  | .assignZero _ => 0
  | .incrConst _ n => n
  | .incrDist _ _ => 0
  | .incrVar _ _ => 0
  | .incrIID _ _ _ => 0
  | .coinFlip P₁ _ _ P₂ => max P₁.maxConst P₂.maxConst
  | .ite φ P₁ P₂ => max φ.maxConst (max P₁.maxConst P₂.maxConst)
  | .decr _ => 0
  | .observe φ => φ.maxConst
  | .seq P₁ P₂ => max P₁.maxConst P₂.maxConst

/-- Maximum number of atomic guards `η` occurring in any guard of `P` (`main.tex:1087`). -/
@[expose] def maxGuardSize : ReDiP V → ℕ
  | .assignZero _ => 0
  | .incrConst _ _ => 0
  | .incrDist _ _ => 0
  | .incrVar _ _ => 0
  | .incrIID _ _ _ => 0
  | .coinFlip P₁ _ _ P₂ => max P₁.maxGuardSize P₂.maxGuardSize
  | .ite φ P₁ P₂ => max φ.size (max P₁.maxGuardSize P₂.maxGuardSize)
  | .decr _ => 0
  | .observe φ => φ.size
  | .seq P₁ P₂ => max P₁.maxGuardSize P₂.maxGuardSize

/-- Maximum transition count `|𝒜_D|` among distributions `D` appearing in `P`, with baseline `1`
if none appear (`main.tex:1086`). -/
@[expose] noncomputable def maxDistSize : ReDiP V → ℕ
  | .assignZero _ => 1
  | .incrConst _ _ => 1
  | .incrDist _ D => max 1 D.aut.size
  | .incrVar _ _ => 1
  | .incrIID _ D _ => max 1 D.aut.size
  | .coinFlip P₁ _ _ P₂ => max P₁.maxDistSize P₂.maxDistSize
  | .ite _ P₁ P₂ => max P₁.maxDistSize P₂.maxDistSize
  | .decr _ => 1
  | .observe _ => 1
  | .seq P₁ P₂ => max P₁.maxDistSize P₂.maxDistSize

/-- Maximum full size `|Q(𝒜_D)| + |𝒜_D|` among distributions `D` appearing in `P`, with baseline
`1`. -/
@[expose] noncomputable def maxDistFullSize : ReDiP V → ℕ
  | .assignZero _ => 1
  | .incrConst _ _ => 1
  | .incrDist _ D => max 1 (D.aut.numStates + D.aut.size)
  | .incrVar _ _ => 1
  | .incrIID _ D _ => max 1 (D.aut.numStates + D.aut.size)
  | .coinFlip P₁ _ _ P₂ => max P₁.maxDistFullSize P₂.maxDistFullSize
  | .ite _ P₁ P₂ => max P₁.maxDistFullSize P₂.maxDistFullSize
  | .decr _ => 1
  | .observe _ => 1
  | .seq P₁ P₂ => max P₁.maxDistFullSize P₂.maxDistFullSize

theorem one_le_maxDistFullSize (P : ReDiP V) : 1 ≤ P.maxDistFullSize := by
  induction P with
  | assignZero _ => exact le_rfl
  | incrConst _ _ => exact le_rfl
  | incrDist _ _ => exact le_max_left _ _
  | incrVar _ _ => exact le_rfl
  | incrIID _ _ _ => exact le_max_left _ _
  | coinFlip _ _ _ _ ih₁ _ => exact ih₁.trans (le_max_left _ _)
  | ite _ _ _ ih₁ _ => exact ih₁.trans (le_max_left _ _)
  | decr _ => exact le_rfl
  | observe _ => exact le_rfl
  | seq _ _ ih₁ _ => exact ih₁.trans (le_max_left _ _)

/-- Predicate asserting that `P` contains no `iid` statements (`main.tex:1141`). -/
@[expose] def HasNoIID : ReDiP V → Prop
  | .assignZero _ => True
  | .incrConst _ _ => True
  | .incrDist _ _ => True
  | .incrVar _ _ => True
  | .incrIID _ _ _ => False
  | .coinFlip P₁ _ _ P₂ => P₁.HasNoIID ∧ P₂.HasNoIID
  | .ite _ P₁ P₂ => P₁.HasNoIID ∧ P₂.HasNoIID
  | .decr _ => True
  | .observe _ => True
  | .seq P₁ P₂ => P₁.HasNoIID ∧ P₂.HasNoIID

theorem skip_eq (X : V) : (skip X : ReDiP V) = .incrConst X 0 := rfl

@[simp] theorem size_assignZero (X : V) : (assignZero X).size = 1 := rfl
@[simp] theorem size_incrConst (X : V) (n : ℕ) : (incrConst X n).size = 1 := rfl
@[simp] theorem size_incrDist (X : V) (D : DistPGA) : (incrDist X D).size = 1 := rfl
@[simp] theorem size_incrVar (X Y : V) : (incrVar X Y).size = 1 := rfl
@[simp] theorem size_incrIID (X : V) (D : DistPGA) (Y : V) : (incrIID X D Y).size = 1 := rfl
@[simp] theorem size_coinFlip (P₁ : ReDiP V) (p : ℝ≥0) (hp : p ≤ 1) (P₂ : ReDiP V) :
    (coinFlip P₁ p hp P₂).size = 1 + P₁.size + P₂.size := rfl
@[simp] theorem size_ite (φ : Guard V) (P₁ P₂ : ReDiP V) :
    (ite φ P₁ P₂).size = 1 + P₁.size + P₂.size := rfl
@[simp] theorem size_decr (X : V) : (decr X).size = 1 := rfl
@[simp] theorem size_observe (φ : Guard V) : (observe φ).size = 1 := rfl
@[simp] theorem size_seq (P₁ P₂ : ReDiP V) : (seq P₁ P₂).size = P₁.size + P₂.size := rfl

@[simp] theorem maxConst_incrConst (X : V) (n : ℕ) : (incrConst X n).maxConst = n := rfl
@[simp] theorem maxConst_incrDist (X : V) (D : DistPGA) : (incrDist X D).maxConst = 0 := rfl
@[simp] theorem maxConst_incrIID (X : V) (D : DistPGA) (Y : V) :
    (incrIID X D Y).maxConst = 0 := rfl
@[simp] theorem maxConst_observe (φ : Guard V) : (observe φ).maxConst = φ.maxConst := rfl
@[simp] theorem maxConst_seq (P₁ P₂ : ReDiP V) :
    (seq P₁ P₂).maxConst = max P₁.maxConst P₂.maxConst := rfl

@[simp] theorem maxGuardSize_incrConst (X : V) (n : ℕ) : (incrConst X n).maxGuardSize = 0 := rfl
@[simp] theorem maxGuardSize_incrDist (X : V) (D : DistPGA) :
    (incrDist X D).maxGuardSize = 0 := rfl
@[simp] theorem maxGuardSize_incrIID (X : V) (D : DistPGA) (Y : V) :
    (incrIID X D Y).maxGuardSize = 0 := rfl
@[simp] theorem maxGuardSize_observe (φ : Guard V) : (observe φ).maxGuardSize = φ.size := rfl
@[simp] theorem maxGuardSize_seq (P₁ P₂ : ReDiP V) :
    (seq P₁ P₂).maxGuardSize = max P₁.maxGuardSize P₂.maxGuardSize := rfl

@[simp] theorem maxDistSize_observe (φ : Guard V) : (observe φ).maxDistSize = 1 := rfl
@[simp] theorem maxDistSize_seq (P₁ P₂ : ReDiP V) :
    (seq P₁ P₂).maxDistSize = max P₁.maxDistSize P₂.maxDistSize := rfl

@[simp] theorem maxDistFullSize_incrConst (X : V) (n : ℕ) :
    (incrConst X n).maxDistFullSize = 1 := rfl
@[simp] theorem maxDistFullSize_incrDist (X : V) (D : DistPGA) :
    (incrDist X D).maxDistFullSize = max 1 (D.aut.numStates + D.aut.size) := rfl
@[simp] theorem maxDistFullSize_incrIID (X : V) (D : DistPGA) (Y : V) :
    (incrIID X D Y).maxDistFullSize = max 1 (D.aut.numStates + D.aut.size) := rfl

end ReDiP

end Papers.arxiv_2509_15074
