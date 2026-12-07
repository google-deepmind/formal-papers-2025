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

public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Computability.Circuit.Quantum.PhaseOracle
public import CslibFrontier.Computability.Circuit.Quantum.Reversible.Circuit
public import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
public import CslibFrontier.Computability.Complexity.Classes.CeqP
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Classes.QMA.NP
public import CslibFrontier.Computability.Complexity.Problems.CountingSAT
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Classes (`NQP`, `coNQP`, `C=P`, `PH`) and Balanced-CNF Completeness

This module formalizes the complexity-theoretic foundations from Section 2
(`sections_definitions.tex`) and Section 3 (`sections_lower_bounds.tex`) of Kjelstrøm,
Pavlogiannis, and van de Pol, building directly on `Cslib.Complexity` and `Cslib.Quantum`:

* `NQP`, `coNQP`, `PromiseNQP`, `PromiseCoNQP`, `CoNQPHard`, `CoNQPComplete`, together with
  aliases `CEQP := Cslib.Complexity.CeqP`, `coCEQP := Cslib.Complexity.coCeqP`, and
  `PH := Cslib.Complexity.PH`.
* `IsBalancedCNF`: the language of CNF formulas satisfied by exactly half of all truth assignments
  to their occurring variables (`2 * SharpSAT φ = 2 ^ φ.vars.toFinset.card`).
* Wagner (1986): `IsBalancedCNF_ceqPComplete` proves unconditionally that `IsBalancedCNF` is
  `C=P`-complete, via `padMajority` from `CslibFrontier`.
* Yamakami–Yao (1999): `NQP_eq_coCeqP` and `coNQP_eq_CeqP` prove unconditionally that
  `NQP = coC=P` and `coNQP = C=P`, via path-sum `GapP` simulation (`acceptGap_mem_GapP`) in one
  direction and a uniform Deutsch–Jozsa circuit family in the other.
* Combining these gives `IsBalancedCNF_coNQPComplete` and
  `coNQPHard_of_polyTimeReducible_IsBalancedCNF`.
-/

public section

namespace Papers.arxiv_2510_16420

open Cslib.Complexity Cslib.Logic.PL Cslib.Quantum Finset Turing.MultiTapeTM
open scoped BigOperators

/-! ### Complexity classes -/

/-- Exact counting polynomial time `C=P`, directly referencing `Cslib.Complexity.CeqP`. -/
abbrev CEQP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  Cslib.Complexity.CeqP enc

/-- Complement exact counting polynomial time `coC=P`, directly referencing
`Cslib.Complexity.coCeqP`. -/
abbrev coCEQP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  Cslib.Complexity.coCeqP enc

/-- The polynomial hierarchy `PH`, directly referencing `Cslib.Complexity.PH`. -/
abbrev PH {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  Cslib.Complexity.PH enc

/-- **`NQP`**: the class of decision problems decided with nonzero acceptance probability by a
polynomial-time uniform family of quantum circuits over Hadamard, NOT, CNOT, and Toffoli
(`sections_definitions.tex:94-96`). -/
@[expose] def NQP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ F : UniformCircuitFamily, ∀ a, a ∈ A ↔ 0 < F.acceptProb (enc a)}

/-- **`coNQP`**: complements of `NQP` languages (`a ∈ A ↔ F.acceptProb (enc a) = 0`). -/
@[expose] def coNQP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | Aᶜ ∈ NQP enc}

theorem mem_NQP {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ NQP enc ↔ ∃ F : UniformCircuitFamily, ∀ a, a ∈ A ↔ 0 < F.acceptProb (enc a) :=
  Iff.rfl

theorem mem_coNQP {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ coNQP enc ↔ Aᶜ ∈ NQP enc :=
  Iff.rfl

theorem mem_coNQP_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ coNQP enc ↔ ∃ F : UniformCircuitFamily, ∀ a, a ∈ A ↔ F.acceptProb (enc a) = 0 := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F, fun a => ?_⟩
    have hnn := F.acceptProb_nonneg (enc a)
    have hnot : a ∉ A ↔ 0 < F.acceptProb (enc a) := hF a
    constructor
    · intro ha
      have hle : F.acceptProb (enc a) ≤ 0 := not_lt.mp (fun h => absurd ha (hnot.mpr h))
      linarith
    · intro h0
      by_contra ha
      exact absurd (hnot.mp ha) (by linarith)
  · rintro ⟨F, hF⟩
    refine ⟨F, fun a => ?_⟩
    have hnn := F.acceptProb_nonneg (enc a)
    constructor
    · intro ha
      have hne : F.acceptProb (enc a) ≠ 0 := fun h0 => ha ((hF a).mpr h0)
      exact lt_of_le_of_ne hnn hne.symm
    · intro hpos ha
      linarith [(hF a).mp ha]

/-- **Promise `NQP`**: yes-instances are accepted with positive probability and no-instances with
probability zero. -/
@[expose] def PromiseNQP {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {X | ∃ F : UniformCircuitFamily,
    (∀ a ∈ X.yes, 0 < F.acceptProb (enc a)) ∧ (∀ a ∈ X.no, F.acceptProb (enc a) = 0)}

/-- **Promise `coNQP`**: yes-instances are accepted with probability zero and no-instances with
positive probability. -/
@[expose] def PromiseCoNQP {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {X | ∃ F : UniformCircuitFamily,
    (∀ a ∈ X.yes, F.acceptProb (enc a) = 0) ∧ (∀ a ∈ X.no, 0 < F.acceptProb (enc a))}

theorem ofSet_mem_PromiseCoNQP_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    PromiseProblem.ofSet A ∈ PromiseCoNQP enc ↔ A ∈ coNQP enc := by
  rw [PromiseCoNQP, mem_coNQP_iff]
  constructor
  · rintro ⟨F, hyes, hno⟩
    refine ⟨F, fun a => ⟨fun ha => hyes a ha, fun h0 => ?_⟩⟩
    by_contra ha
    exact (ne_of_gt (hno a ha)) h0
  · rintro ⟨F, hF⟩
    refine ⟨F, fun a ha => (hF a).mp ha, fun a ha => ?_⟩
    have hnn := F.acceptProb_nonneg (enc a)
    exact lt_of_le_of_ne hnn (fun h0 => ha ((hF a).mpr h0.symm))

theorem mem_PromiseCoNQP_of_sep {α : Type} {enc : α ↪ List Bool} {X : PromiseProblem α}
    {B : Set α} (hB : B ∈ coNQP enc) (hyes : X.yes ⊆ B) (hno : Disjoint B X.no) :
    X ∈ PromiseCoNQP enc := by
  obtain ⟨F, hF⟩ := mem_coNQP_iff.mp hB
  refine ⟨F, fun a ha => (hF a).mp (hyes ha), fun a ha => ?_⟩
  have hnotB : a ∉ B := fun h => Set.disjoint_left.mp hno h ha
  have hnn := F.acceptProb_nonneg (enc a)
  exact lt_of_le_of_ne hnn (fun h0 => hnotB ((hF a).mpr h0.symm))

/-- A promise problem is **`coNQP`-hard** when every decision problem in `coNQP` reduces to it in
polynomial time. -/
@[expose] def CoNQPHard {β : Type} (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  HardUnder (fun enc A Y => PromiseProblem.PolyTimeReducible enc encB (PromiseProblem.ofSet A) Y)
    @coNQP Y

/-- A promise problem is **`coNQP`-complete** when it belongs to `PromiseCoNQP` and is
`coNQP`-hard. -/
@[expose] def CoNQPComplete {β : Type} (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  Y ∈ PromiseCoNQP encB ∧ CoNQPHard encB Y

theorem coNQPHard_ofSet_iff {β : Type} {encB : β ↪ List Bool} {B : Set β} :
    CoNQPHard encB (PromiseProblem.ofSet B) ↔ PolyTimeHard coNQP encB B :=
  ⟨fun h _ enc A hA => PromiseProblem.polyTimeReducible_ofSet_iff.mp (h enc A hA),
    fun h _ enc A hA => PromiseProblem.polyTimeReducible_ofSet_iff.mpr (h enc A hA)⟩

theorem CoNQPHard.trans {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β}
    (hX : CoNQPHard encA X) (h : PromiseProblem.PolyTimeReducible encA encB X Y) :
    CoNQPHard encB Y :=
  HardUnder.trans (fun _ _ h' h'' => h'.trans h'') hX h

theorem CoNQPHard.mono {β : Type} {encB : β ↪ List Bool} {Y Y' : PromiseProblem β}
    (hY : CoNQPHard encB Y) (hyes : Y.yes ⊆ Y'.yes) (hno : Y.no ⊆ Y'.no) :
    CoNQPHard encB Y' :=
  hY.trans (.of_subset hyes hno)

/-! ### Balanced CNF and Wagner's `C=P`-completeness theorem -/

/-- **Balanced CNF** (`sections_definitions.tex:111-113`): CNF formulas satisfied by exactly half of
all truth assignments to their occurring variables (`2 * SharpSAT φ = 2 ^ |vars φ|`). -/
@[expose] def IsBalancedCNF : Set (CNF ℕ) :=
  {φ | 2 * SharpSAT φ = 2 ^ φ.vars.toFinset.card}

theorem mem_IsBalancedCNF_iff (φ : CNF ℕ) :
    φ ∈ IsBalancedCNF ↔ 2 * SharpSAT φ = 2 ^ φ.vars.toFinset.card :=
  Iff.rfl

private theorem two_pow_card_vars_mem_SharpP' :
    (fun φ : CNF ℕ => 2 ^ φ.vars.toFinset.card) ∈ SharpP encCNF :=
  mem_SharpP_of_polyTime (ComputableInPolyTime.binary_two_pow.comp
    SharpSAT.computableInPolyTime_card_vars)

theorem IsBalancedCNF_mem_CeqP : IsBalancedCNF ∈ CeqP encCNF := by
  refine mem_CeqP_iff_exists_SharpP.mpr ⟨_, SharpP.add_mem SharpSAT.mem_SharpP SharpSAT.mem_SharpP,
    _, two_pow_card_vars_mem_SharpP', fun φ => ?_⟩
  simp only [IsBalancedCNF, Set.mem_ofPred_eq, Pi.add_apply]
  omega

/-- **Wagner (1986)**: `IsBalancedCNF` is `C=P`-hard via `padMajority`. -/
theorem IsBalancedCNF_ceqPHard : PolyTimeHard CeqP encCNF IsBalancedCNF := by
  intro α enc A hA
  obtain ⟨f₁, hf₁, f₂, hf₂, hA⟩ := mem_CeqP_iff_exists_SharpP.mp hA
  obtain ⟨p, hle, hsub⟩ := SharpP.exists_two_pow_sub_mem hf₂
  obtain ⟨r, hr, hfr⟩ := CookLevin.SharpSAT_sharpPHard enc _ (SharpP.add_mem hf₁ hsub)
  refine ⟨fun a => padMajority (r a) (p.eval (enc a).length),
    computableInPolyTime_padMajority.comp
      (hr.prod ((ComputableInPolyTime.unary_eval p).comp (.encoding_length enc))), fun a => ?_⟩
  have h1 : SharpSAT (r a) = f₁ a + (2 ^ p.eval (enc a).length - f₂ a) := by
    simpa [Pi.add_apply] using (hfr a).symm
  have h2 := hle a
  have hpow : 2 ^ p.eval (enc a).length ≤ 2 ^ (p.eval (enc a).length + (r a).vars.toFinset.card) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.pow_add] at hpow
  simp only [IsBalancedCNF, Set.mem_ofPred_eq, card_vars_padMajority, sharpSAT_padMajority, hA a]
  rw [show 1 + p.eval (enc a).length + (r a).vars.toFinset.card =
      (p.eval (enc a).length + (r a).vars.toFinset.card) + 1 by omega,
    Nat.pow_succ, Nat.pow_add]
  omega

/-- **Wagner (1986)**: `IsBalancedCNF` is `C=P`-complete. -/
theorem IsBalancedCNF_ceqPComplete : PolyTimeComplete CeqP encCNF IsBalancedCNF :=
  ⟨IsBalancedCNF_mem_CeqP, IsBalancedCNF_ceqPHard⟩

/-! ### Yamakami–Yao (1999): `NQP = coC=P` and `coNQP = C=P` -/

/-- First inclusion of Yamakami–Yao (1999): `NQP ⊆ coC=P`, directly via `acceptGap_mem_GapP`. -/
theorem NQP_subset_coCeqP {α : Type} {enc : α ↪ List Bool} : NQP enc ⊆ coCeqP enc := by
  rintro A ⟨F, hF⟩
  refine mem_coCeqP_iff_exists_GapP.mpr ⟨_, acceptGap_mem_GapP F, fun a => ?_⟩
  rw [hF a]
  have hp : F.acceptProb (enc a) = _ :=
    acceptProb_eq_acceptGap _ (F.wellFormed (enc a).length) (enc a)
  set g := acceptGap (F.gates (enc a).length)
    (List.ofFn (inputState (F.width (enc a).length) (enc a)))
  set r := hadamardCount (F.gates (enc a).length)
  have hpos : (0 : ℝ) < 2 ^ r := by positivity
  have hnn : (0 : ℝ) ≤ g := by
    have := (le_div_iff₀ hpos).mp (hp ▸ F.acceptProb_nonneg (enc a))
    linarith
  have hg_nn : (0 : ℤ) ≤ g := by exact_mod_cast hnn
  rw [hp, div_pos_iff_of_pos_right hpos]
  constructor
  · intro hgt
    have : (0 : ℤ) < g := by exact_mod_cast hgt
    omega
  · intro hne
    have : (0 : ℤ) < g := by omega
    exact_mod_cast this

/-! #### Uniform Deutsch–Jozsa helpers for `coC=P ⊆ NQP` -/

/-- A single Hadamard gate on wire `t` acts on any state `ψ` by averaging the two values of bit `t`
with a minus sign when bit `t` is `true`. -/
private theorem eval_toPlacedGate_hadamard_apply {N t : ℕ} {g : PlacedGate N}
    (hg : GateCode.toPlacedGate? N (true, t, []) = some g) (ht : t < N)
    (ψ : Qubits N) (Y : Fin N → Bool) :
    (g.eval ψ).ofLp Y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update Y ⟨t, ht⟩ false) +
          (if Y ⟨t, ht⟩ then (-1 : ℂ) else 1) * ψ.ofLp (Function.update Y ⟨t, ht⟩ true)) := by
  have hdecomp : ψ = ∑ x : Fin N → Bool, ψ.ofLp x • ket x := by
    ext z
    simp [ket_apply]
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  simp only [map_smul, GateCode.eval_toPlacedGate_hadamard_ket hg ht, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, Fintype.sum_bool, WithLp.ofLp_add,
    Pi.add_apply, smul_eq_mul, ket_apply, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    ↓reduceIte, one_mul]
  let x0 := Function.update Y ⟨t, ht⟩ false
  let x1 := Function.update Y ⟨t, ht⟩ true
  have hne : x0 ≠ x1 := fun h => by
    have := congrFun h ⟨t, ht⟩
    simp [x0, x1] at this
  have hsum_target (b : Bool) (c : Bool → ℂ) :
      ∑ x : Fin N → Bool,
        ψ.ofLp x * (c (x ⟨t, ht⟩) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (if Y = Function.update x ⟨t, ht⟩ b then 1 else 0))) =
      if Y ⟨t, ht⟩ = b then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (c false * ψ.ofLp x0 + c true * ψ.ofLp x1)
      else 0 := by
    by_cases hYt : Y ⟨t, ht⟩ = b
    · simp only [hYt, ↓reduceIte]
      have hsupp : ∀ x : Fin N → Bool, x ≠ x0 → x ≠ x1 →
          Y ≠ Function.update x ⟨t, ht⟩ b := by
        intro x hx0 hx1 hEq
        cases hxt : x ⟨t, ht⟩
        · apply hx0
          funext i
          by_cases hi : i = ⟨t, ht⟩
          · subst hi; simp [x0, hxt]
          · have := congrFun hEq i
            simpa [x0, hi] using this.symm
        · apply hx1
          funext i
          by_cases hi : i = ⟨t, ht⟩
          · subst hi; simp [x1, hxt]
          · have := congrFun hEq i
            simpa [x1, hi] using this.symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x1⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase x0).erase x1,
          ψ.ofLp x * (c (x ⟨t, ht⟩) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (if Y = Function.update x ⟨t, ht⟩ b then 1 else 0))) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx1 : x ≠ x1 := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ x0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hsupp x hx0 hx1]
      rw [hrest, add_zero]
      have hx0 : Y = Function.update x0 ⟨t, ht⟩ b := by
        funext i; by_cases hi : i = ⟨t, ht⟩ <;> simp [x0, hi, hYt]
      have hx1 : Y = Function.update x1 ⟨t, ht⟩ b := by
        funext i; by_cases hi : i = ⟨t, ht⟩ <;> simp [x1, hi, hYt]
      have hx0_bit : x0 ⟨t, ht⟩ = false := by simp [x0]
      have hx1_bit : x1 ⟨t, ht⟩ = true := by simp [x1]
      rw [hx0_bit, hx1_bit]
      simp only [← hx0, ← hx1, ↓reduceIte]
      ring
    · simp only [hYt, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne' : Y ≠ Function.update x ⟨t, ht⟩ b := fun h => by
        have := congrFun h ⟨t, ht⟩
        simp [hYt] at this
      simp [hne']
  have hsplit :
      (∑ x : Fin N → Bool,
        ψ.ofLp x *
          ((if x ⟨t, ht⟩ = true then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (if Y = Function.update x ⟨t, ht⟩ true then 1 else 0) +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (if Y = Function.update x ⟨t, ht⟩ false then 1 else 0))) =
      (∑ x : Fin N → Bool, ψ.ofLp x * ((if x ⟨t, ht⟩ = true then (-1 : ℂ) else 1) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (if Y = Function.update x ⟨t, ht⟩ true then 1 else 0)))) +
      (∑ x : Fin N → Bool, ψ.ofLp x * ((1 : ℂ) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (if Y = Function.update x ⟨t, ht⟩ false then 1 else 0)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hsplit, hsum_target true (fun b => if b = true then (-1 : ℂ) else 1),
    hsum_target false (fun _ => 1)]
  cases hYt : Y ⟨t, ht⟩ <;> simp [x0, x1]

/-- Exact amplitude formula for a Hadamard layer on qubits `o, …, o + p - 1` applied to an
arbitrary state `ψ`. -/
private theorem eval_hadamardCodes_apply {N o p : ℕ} (h : o + p ≤ N)
    (ψ : Qubits N) (Y : Fin N → Bool) :
    (Circuit.eval (Circuit.ofCodes N (hadamardCodes o p)) ψ).ofLp Y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p *
        ∑ r : Fin p → Bool,
          (∏ i : Fin p, if (Y (blockEmb o h i) && r i) = true then (-1 : ℂ) else 1) *
            ψ.ofLp (glue (blockEmb o h) r Y) := by
  induction p generalizing Y with
  | zero =>
    have hg (r : Fin 0 → Bool) : glue (blockEmb o h) r Y = Y := by
      funext i
      rw [glue_blockEmb_apply]
      exact dite_eq_right_iff.mpr fun h' => by omega
    simp [hadamardCodes, hg]
  | succ p ih =>
    have h' : o + p ≤ N := by omega
    have ht : o + p < N := by omega
    rw [hadamardCodes, List.range_succ, List.map_append, Circuit.ofCodes_append,
      Circuit.eval_append]
    rw [show (List.range p).map (fun j => ((true, o + j, []) : GateCode)) = hadamardCodes o p
      from rfl]
    obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? N (true, o + p, []) = some g :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨ht, rfl⟩)
    have hC : Circuit.ofCodes N [(true, o + p, [])] = [g] := by
      simp [Circuit.ofCodes, hg]
    simp only [List.map_cons, List.map_nil, hC, Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_toPlacedGate_hadamard_apply hg ht, ih h', ih h']
    have hupd (r : Fin p → Bool) (b : Bool) :
        glue (blockEmb o h') r (Function.update Y ⟨o + p, ht⟩ b) =
          glue (blockEmb o h) (Fin.snoc r b) Y := by
      funext i
      rw [glue_blockEmb_apply, glue_blockEmb_apply]
      by_cases hi : o ≤ (i : ℕ) ∧ (i : ℕ) < o + p
      · have hi' : o ≤ (i : ℕ) ∧ (i : ℕ) < o + (p + 1) := ⟨hi.1, by omega⟩
        rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hi')]
        have hio : i.1 - o < p := by omega
        have hcast : (⟨i.1 - o, by omega⟩ : Fin (p + 1)) = Fin.castSucc ⟨i.1 - o, hio⟩ := rfl
        rw [hcast, Fin.snoc_castSucc]
      · rw [dite_eq_right_of_eq_false (eq_false hi)]
        by_cases hip : (i : ℕ) = o + p
        · have hi' : o ≤ (i : ℕ) ∧ (i : ℕ) < o + (p + 1) := ⟨by omega, by omega⟩
          rw [dite_eq_left_of_eq_true (eq_true hi')]
          have hip' : i = ⟨o + p, ht⟩ := Fin.ext hip
          rw [show Function.update Y ⟨o + p, ht⟩ b i = b by rw [hip', Function.update_self]]
          have hidx : (⟨i.1 - o, by omega⟩ : Fin (p + 1)) = Fin.last p :=
            Fin.ext (by simp [Fin.last]; omega)
          rw [hidx, Fin.snoc_last]
        · have hnot : ¬ (o ≤ (i : ℕ) ∧ (i : ℕ) < o + (p + 1)) := by omega
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
          exact Function.update_of_ne (fun hEq => hip (congrArg Fin.val hEq)) _ _
    have hbit (i : Fin p) (b : Bool) :
        Function.update Y ⟨o + p, ht⟩ b (blockEmb o h' i) = Y (blockEmb o h (Fin.castSucc i)) := by
      have hne : blockEmb o h' i ≠ ⟨o + p, ht⟩ := by
        intro hEq
        have hval : i.1 + o = o + p := congrArg Fin.val hEq
        have hi := i.2
        omega
      rw [Function.update_of_ne hne]
      rfl
    have hlast : blockEmb o h (Fin.last p) = ⟨o + p, ht⟩ :=
      Fin.ext (show p + o = o + p by omega)
    rw [← (Fin.snocEquiv fun _ : Fin (p + 1) => Bool).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, Fintype.sum_bool, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, hlast, hupd, hbit, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte, mul_one, Finset.mul_sum, pow_succ]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases Y ⟨o + p, ht⟩ <;> simp <;> ring

/-- Shifting a classical list of gate codes by `o` yields a classical list on any register of size
at least `o + w`. -/
private theorem isClassical_map_shift {w o W : ℕ} {gs : List GateCode}
    (hgs : GateCode.IsClassical w gs) (h : o + w ≤ W) :
    GateCode.IsClassical W (gs.map (GateCode.shift o)) := by
  intro g hg
  obtain ⟨⟨b, t, cs⟩, hg₀, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hfalse, hwf⟩ := hgs (b, t, cs) hg₀
  change b = false at hfalse
  subst hfalse
  obtain ⟨hlen, hnd, hlt⟩ := hwf
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simpa [GateCode.shift] using hlen
  · dsimp only [GateCode.shift]
    simpa [List.map_cons] using hnd.map (add_left_injective o)
  · intro q hq
    dsimp only [GateCode.shift] at hq
    simp only [List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨c, hc, rfl⟩
    · have := hlt t (List.mem_cons_self ..)
      omega
    · have := hlt c (List.mem_cons_of_mem _ hc)
      omega

/-- Running shifted classical gate codes on a register updates only the shifted block, where it acts
identically to the unshifted codes. -/
private theorem classicalRun_map_shift_comp {w o W : ℕ} {gs : List GateCode}
    (hgs : GateCode.IsClassical w gs) (h : o + w ≤ W) (X : Fin W → Bool) :
    GateCode.classicalRun (gs.map (GateCode.shift o)) X ∘ blockEmb o h =
      GateCode.classicalRun gs (X ∘ blockEmb o h) := by
  induction gs generalizing X with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨b, t, cs⟩
    obtain ⟨⟨hfalse, hwf⟩, hgs'⟩ := GateCode.IsClassical.cons.mp hgs
    change b = false at hfalse
    subst hfalse
    obtain ⟨_, _, hlt_mem⟩ := hwf
    simp only [List.map_cons, GateCode.classicalRun_cons]
    rw [ih hgs']
    congr 1
    funext i
    have hlt : t < w := hlt_mem t (List.mem_cons_self ..)
    have hlt_all : ∀ c ∈ cs, c < w := fun c hc => hlt_mem c (List.mem_cons_of_mem _ hc)
    rw [Function.comp_apply,
      ← readBit_fin (GateCode.classicalStep (GateCode.shift o (false, t, cs)) X) (blockEmb o h i),
      GateCode.readBit_classicalStep,
      ← readBit_fin (GateCode.classicalStep (false, t, cs) (X ∘ blockEmb o h)) i,
      GateCode.readBit_classicalStep]
    simp only [GateCode.shift, GateCode.target_mk, GateCode.controls_mk, readBit_fin]
    have hall : (cs.map (· + o)).all (readBit X) = cs.all (readBit (X ∘ blockEmb o h)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_map, List.all_eq_true, Function.comp_apply]
      constructor
      · intro hAll c hc
        have hc' : c < w := hlt_all c hc
        have h1 := hAll c hc
        rw [readBit_of_lt X (by omega)] at h1
        rw [readBit_of_lt (X ∘ blockEmb o h) hc']
        exact h1
      · intro hAll c hc
        have hc' : c < w := hlt_all c hc
        have h1 := hAll c hc
        rw [readBit_of_lt (X ∘ blockEmb o h) hc'] at h1
        rw [readBit_of_lt X (by omega)]
        exact h1
    have hval : (blockEmb o h i : ℕ) = i.1 + o := rfl
    have hto : t + o < W := by omega
    by_cases hit : i.1 = t
    · simp [hall, hval, hit, hlt, hto]
    · simp [hall, hval, hit]

/-- Explicit closed form for `andCodes` on a contiguous range `n, …, n + m - 1`, making polynomial
time computability immediate by `fun_prop`. -/
private theorem andCodes_range_eq (n m z : ℕ) :
    GateCode.andCodes ((List.range m).map (n + ·)) z =
      (false, z + m, []) ::
        ((List.range m).reverse.map fun j => (false, z + j, [n + j, z + j + 1])) := by
  induction m generalizing n z with
  | zero => simp [GateCode.andCodes]
  | succ m ih =>
    have hshift : (List.range (m + 1)).map (n + ·) =
        n :: (List.range m).map ((n + 1) + ·) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply]
      omega
    rw [hshift, GateCode.andCodes, ih (n + 1) (z + 1), List.cons_append]
    congr 1
    · congr 2; omega
    · rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_singleton,
        ← List.map_reverse, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply]
      have h1 : z + 1 + j = z + j.succ := by omega
      have h2 : n + 1 + j = n + j.succ := by omega
      rw [h1, h2]

private theorem computableInPolyTime_andCodes_range {γ : Type} {enc : γ ↪ List Bool}
    {n m z : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hz : ComputableInPolyTime z enc encUnary) :
    ComputableInPolyTime (fun c => GateCode.andCodes ((List.range (m c)).map (n c + ·)) (z c))
      enc (encList encGateCode) := by
  simp only [andCodes_range_eq]
  fun_prop

private theorem computableInPolyTime_zeroTestCodes_range {γ : Type} {enc : γ ↪ List Bool}
    {n m z : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hz : ComputableInPolyTime z enc encUnary) :
    ComputableInPolyTime (fun c => GateCode.zeroTestCodes ((List.range (m c)).map (n c + ·)) (z c))
      enc (encList encGateCode) := by
  unfold GateCode.zeroTestCodes
  have h1 : ComputableInPolyTime
      (fun c => ((List.range (m c)).map (n c + ·)).map (fun q => ((false, q, []) : GateCode)))
      enc (encList encGateCode) := by fun_prop
  have h2 := computableInPolyTime_andCodes_range hn hm hz
  exact ComputableInPolyTime.listAppend' h1 h2

private theorem computableInPolyTime_phaseOracleCodes {γ : Type} {enc : γ ↪ List Bool}
    {gs : γ → List GateCode} {t : γ → ℕ}
    (hgs : ComputableInPolyTime gs enc (encList encGateCode))
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun c => GateCode.phaseOracleCodes (gs c) (t c))
      enc (encList encGateCode) := by
  unfold GateCode.phaseOracleCodes GateCode.zCodes
  fun_prop

/-- Padding a `#P` verifier from polynomial `p₁` to `p₁ + p₂` by requiring extra bits to be
`false` preserves its accepting count. -/
private theorem acceptCount_pad_right {α : Type} (V : α × List Bool → Bool) (a : α) (m k : ℕ) :
    acceptCount (fun p : α × List Bool => V (p.1, p.2.take m) && (p.2.drop m).all (!·)) a (m + k) =
      acceptCount V a m := by
  rw [acceptCount_add]
  have hterm (u : Fin m → Bool) :
      acceptCount (fun x : α × List Bool =>
        V (x.1, (List.ofFn u ++ x.2).take m) && ((List.ofFn u ++ x.2).drop m).all (!·)) a k =
      if V (a, List.ofFn u) = true then 1 else 0 := by
    unfold acceptCount
    have hpred (v : Fin k → Bool) :
        (V (a, (List.ofFn u ++ List.ofFn v).take m) &&
          ((List.ofFn u ++ List.ofFn v).drop m).all (!·)) = true ↔
          V (a, List.ofFn u) = true ∧ v = fun _ => false := by
      rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn, Bool.and_eq_true,
        List.all_eq_true]
      refine and_congr_right fun _ => ?_
      constructor
      · intro hv
        funext i
        have hmem : v i ∈ List.ofFn v := List.mem_ofFn.mpr ⟨i, rfl⟩
        have := hv (v i) hmem
        simpa using this
      · rintro rfl b hb
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
        rfl
    simp only [hpred]
    by_cases hV : V (a, List.ofFn u) = true
    · simp [hV, Finset.filter_eq']
    · simp [hV]
  simp only [hterm, Finset.sum_boole, Nat.cast_id]
  rfl

/-- Signed sum of `(-1)^{V(a, u)}` over all `u : Fin m → Bool` equals `2^m - 2 * acceptCount`. -/
private theorem signed_sum_eq_two_pow_sub_two_mul {α : Type} (V : α × List Bool → Bool)
    (a : α) (m : ℕ) :
    ∑ u : Fin m → Bool, (if V (a, List.ofFn u) = true then (-1 : ℤ) else 1) =
      (2 : ℤ) ^ m - 2 * (acceptCount V a m : ℤ) := by
  have h1 : ∀ u : Fin m → Bool,
      (if V (a, List.ofFn u) = true then (-1 : ℤ) else 1) =
        1 - 2 * (if V (a, List.ofFn u) = true then (1 : ℤ) else 0) := by
    intro u; split_ifs <;> ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
    Finset.sum_boole]
  rfl

/-- Helper: `l.all (!·)` equals checking `!l.getD i false` over `List.range l.length`, enabling
poly-time computability on raw bitstrings (`encBits`). -/
private theorem bits_all_not_eq_range (l : List Bool) :
    l.all (!·) = (List.range l.length).all (fun i => !l.getD i false) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · intro h i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact h l[i] (List.getElem_mem hi)
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have := h i hi
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this

private theorem computableInPolyTime_bitsAllNot {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → List Bool} (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun x => (f x).all (!·)) enc encBool := by
  have heq : (fun x => (f x).all (!·)) =
      fun x => (List.range (f x).length).all (fun i => !(f x).getD i false) :=
    funext fun x => bits_all_not_eq_range (f x)
  rw [heq]
  refine ComputableInPolyTime.allWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.length_bits.comp hf)) ?_
  exact ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsGetDWithInput (hf.comp (ComputableInPolyTime.fst enc encUnary))
      (ComputableInPolyTime.snd enc encUnary) false)

/-! #### Uniform Deutsch–Jozsa circuit family -/

private def djM (p : Polynomial ℕ) (n : ℕ) : ℕ := p.eval n + 1
private def djLenF (p : Polynomial ℕ) (n : ℕ) : ℕ := 2 * n + 1 + djM p n
private def djO (p : Polynomial ℕ) (n : ℕ) : ℕ := n + djM p n + 1
private noncomputable def djWF
    (circuits : (N : ℕ) → Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature N 1)
    (p : Polynomial ℕ) (n : ℕ) : ℕ :=
  djLenF p n + (circuits (djLenF p n)).code.1.length + 1
private noncomputable def djZ
    (circuits : (N : ℕ) → Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature N 1)
    (p : Polynomial ℕ) (n : ℕ) : ℕ :=
  djO p n + djWF circuits p n

private theorem computableInPolyTime_djM (p : Polynomial ℕ) :
    ComputableInPolyTime (djM p) encUnary encUnary := by
  unfold djM; fun_prop

private theorem computableInPolyTime_djLenF (p : Polynomial ℕ) :
    ComputableInPolyTime (djLenF p) encUnary encUnary := by
  unfold djLenF
  have hm := computableInPolyTime_djM p
  fun_prop

private theorem computableInPolyTime_djO (p : Polynomial ℕ) :
    ComputableInPolyTime (djO p) encUnary encUnary := by
  unfold djO
  have hm := computableInPolyTime_djM p
  fun_prop

private theorem computableInPolyTime_djWF
    (circuits : (N : ℕ) → Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature N 1)
    (hcode : ComputableInPolyTime (fun N => (circuits N).code) encUnary
      Cslib.Circuits.Boolean.encCode)
    (p : Polynomial ℕ) :
    ComputableInPolyTime (djWF circuits p) encUnary encUnary := by
  unfold djWF
  have hlenF := computableInPolyTime_djLenF p
  have hc : ComputableInPolyTime (fun n => (circuits (djLenF p n)).code)
      encUnary Cslib.Circuits.Boolean.encCode := hcode.comp hlenF
  fun_prop

private theorem computableInPolyTime_djZ
    (circuits : (N : ℕ) → Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature N 1)
    (hcode : ComputableInPolyTime (fun N => (circuits N).code) encUnary
      Cslib.Circuits.Boolean.encCode)
    (p : Polynomial ℕ) :
    ComputableInPolyTime (djZ circuits p) encUnary encUnary := by
  unfold djZ
  exact ComputableInPolyTime.unary_add'
    (computableInPolyTime_djO p) (computableInPolyTime_djWF circuits hcode p)

/-- Uniform Deutsch–Jozsa quantum circuit family for a polynomial-time Boolean function
`h : α × List Bool → Bool` with witness length `m(n) = p.eval n + 1`. -/
private noncomputable def djUniformFamily
    (circuits : (N : ℕ) → Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature N 1)
    (hcode : ComputableInPolyTime (fun N => (circuits N).code) encUnary
      Cslib.Circuits.Boolean.encCode)
    (p : Polynomial ℕ) : UniformCircuitFamily where
  width n := djZ circuits p n + djM p n + 1
  gates n :=
    let m := djM p n
    let lenF := djLenF p n
    let o := djO p n
    let z := djZ circuits p n
    let pre := NPVerifier.frameCodes n m o ++
      (Reversible.circuitCodes lenF (circuits lenF).code).map (GateCode.shift o)
    hadamardCodes n m ++ GateCode.phaseOracleCodes pre o ++ hadamardCodes n m ++
      GateCode.zeroTestCodes ((List.range m).map (n + ·)) z ++ GateCode.swapCodes z
  computableInPolyTime_width :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (computableInPolyTime_djZ circuits hcode p)
        (computableInPolyTime_djM p))
      (ComputableInPolyTime.const 1)
  computableInPolyTime_gates := by
    have hm := computableInPolyTime_djM p
    have hlenF := computableInPolyTime_djLenF p
    have ho := computableInPolyTime_djO p
    have hz := computableInPolyTime_djZ circuits hcode p
    have hc : ComputableInPolyTime (fun n => (circuits (djLenF p n)).code)
        encUnary Cslib.Circuits.Boolean.encCode := hcode.comp hlenF
    have hH : ComputableInPolyTime (fun n => hadamardCodes n (djM p n)) encUnary
        (encList encGateCode) := computableInPolyTime_hadamardCodes (by fun_prop) hm
    have hfr : ComputableInPolyTime
        (fun n => NPVerifier.frameCodes n (djM p n) (djO p n))
        encUnary (encList encGateCode) :=
      NPVerifier.computableInPolyTime_frameCodes (by fun_prop) hm ho
    have hrev : ComputableInPolyTime
        (fun n => Reversible.circuitCodes (djLenF p n) (circuits (djLenF p n)).code)
        encUnary (encList encGateCode) :=
      Reversible.computableInPolyTime_circuitCodes hlenF hc
    have hsh : ComputableInPolyTime
        (fun n => (Reversible.circuitCodes (djLenF p n) (circuits (djLenF p n)).code).map
          (GateCode.shift (djO p n))) encUnary (encList encGateCode) := by
      refine ComputableInPolyTime.mapWithInput hrev ?_
      unfold GateCode.shift
      fun_prop
    have hpre : ComputableInPolyTime
        (fun n => NPVerifier.frameCodes n (djM p n) (djO p n) ++
          (Reversible.circuitCodes (djLenF p n) (circuits (djLenF p n)).code).map
            (GateCode.shift (djO p n))) encUnary (encList encGateCode) :=
      ComputableInPolyTime.listAppend' hfr hsh
    have hpo := computableInPolyTime_phaseOracleCodes hpre ho
    have hzt := computableInPolyTime_zeroTestCodes_range ComputableInPolyTime.id' hm hz
    have hsw : ComputableInPolyTime (fun n => GateCode.swapCodes (djZ circuits p n))
        encUnary (encList encGateCode) := by
      unfold GateCode.swapCodes GateCode.swapWireCodes
      fun_prop
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend' hH hpo) hH) hzt) hsw
  le_width n := by unfold djZ djO djWF djLenF djM; omega
  width_pos n := by unfold djZ djO djWF djLenF djM; omega
  wellFormed n g hg := by
    dsimp only at hg ⊢
    set m := djM p n
    set lenF := djLenF p n
    set o := djO p n
    set wF := djWF circuits p n
    set z := djZ circuits p n
    set W := z + m + 1
    have hdefs : m = p.eval n + 1 ∧ lenF = 2 * n + 1 + m ∧ o = n + m + 1 ∧
        wF = lenF + (circuits lenF).code.1.length + 1 ∧ z = o + wF :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hpre : GateCode.IsClassical W
        (NPVerifier.frameCodes n m o ++
          (Reversible.circuitCodes lenF (circuits lenF).code).map (GateCode.shift o)) :=
      GateCode.IsClassical.append.mpr
        ⟨NPVerifier.isClassical_frameCodes (by omega) (by omega),
         isClassical_map_shift (Reversible.isClassical_circuitCodes lenF _) (by omega)⟩
    have hzt : GateCode.IsClassical W (GateCode.zeroTestCodes ((List.range m).map (n + ·)) z) :=
      GateCode.isClassical_zeroTestCodes (fun c hc => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
        rw [List.mem_range] at hj
        omega) (by simp; omega)
    have hsw : GateCode.IsClassical W (GateCode.swapCodes z) :=
      GateCode.isClassical_swapCodes (by omega) (by omega)
    simp only [List.mem_append] at hg
    rcases hg with (((hg | hg) | hg) | hg) | hg
    · exact wellFormed_hadamardCodes (by omega) g hg
    · rw [GateCode.phaseOracleCodes] at hg
      simp only [List.mem_append, List.mem_reverse] at hg
      rcases hg with ((hg | hg) | hg) | (hg | hg)
      · exact (hpre g (List.mem_append.mpr (Or.inl hg))).2
      · exact (hpre g (List.mem_append.mpr (Or.inr hg))).2
      · exact GateCode.wellFormed_zCodes (by omega) g hg
      · exact (hpre g (List.mem_append.mpr (Or.inl hg))).2
      · exact (hpre g (List.mem_append.mpr (Or.inr hg))).2
    · exact wellFormed_hadamardCodes (by omega) g hg
    · exact (hzt g hg).2
    · exact (hsw g hg).2

private theorem readBit_reversible_circuitCodes_zero
    (circuits : (N : ℕ) → Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature N 1)
    (hcode : ComputableInPolyTime (fun N => (circuits N).code) encUnary
      Cslib.Circuits.Boolean.encCode)
    (N : ℕ) (bits : List Bool) (hlen : bits.length = N) :
    readBit (GateCode.classicalRun (Reversible.circuitCodes N (circuits N).code)
      (inputState (N + (circuits N).code.1.length + 1) bits)) 0 =
      (circuits bits.length).eval Cslib.Circuits.Boolean.interpretation
        (fun i => bits[i]) 0 := by
  subst hlen
  have hacc := UniformCircuitFamily.acceptProb_ofBooleanCircuits circuits hcode bits
  rw [UniformCircuitFamily.acceptProb] at hacc
  change acceptProb (bits.length + (circuits bits.length).code.1.length + 1)
    (Reversible.circuitCodes bits.length (circuits bits.length).code) bits = _ at hacc
  rw [acceptProb, Circuit.run_ofCodes (Reversible.isClassical_circuitCodes bits.length _),
    measureProb_ket] at hacc
  have h0_lt : 0 < bits.length + (circuits bits.length).code.1.length + 1 := by omega
  simp only [mem_accepting h0_lt,
    ← readBit_fin (GateCode.classicalRun (Reversible.circuitCodes bits.length
      (circuits bits.length).code)
      (inputState (bits.length + (circuits bits.length).code.1.length + 1) bits))
      ⟨0, h0_lt⟩] at hacc
  by_cases hb : readBit (GateCode.classicalRun (Reversible.circuitCodes bits.length
      (circuits bits.length).code)
      (inputState (bits.length + (circuits bits.length).code.1.length + 1) bits)) 0 = true <;>
    by_cases hh : (circuits bits.length).eval Cslib.Circuits.Boolean.interpretation
      (fun i => bits[i]) 0 = true <;> simp_all

/-- Exact acceptance probability of `djUniformFamily`: squared normalized Deutsch–Jozsa sum. -/
private theorem acceptProb_djUniformFamily {α : Type} {enc : α ↪ List Bool}
    {h : α × List Bool → Bool}
    (circuits : (N : ℕ) → Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature N 1)
    (hcode : ComputableInPolyTime (fun N => (circuits N).code) encUnary
      Cslib.Circuits.Boolean.encCode)
    (hcorrect : ∀ p : α × List Bool,
      (circuits (encPair enc encBits p).length).eval Cslib.Circuits.Boolean.interpretation
        (fun i => (encPair enc encBits p)[i]) 0 = h p)
    (p : Polynomial ℕ) (a : α) :
    (djUniformFamily circuits hcode p).acceptProb (enc a) =
      ((∑ r : Fin (p.eval (enc a).length + 1) → Bool,
          (if h (a, List.ofFn r) = true then (-1 : ℝ) else 1)) /
        (2 : ℝ) ^ (p.eval (enc a).length + 1)) ^ 2 := by
  set x := enc a
  set n := x.length
  set m := djM p n
  set lenF := djLenF p n
  set o := djO p n
  set wF := djWF circuits p n
  set z := djZ circuits p n
  set W := z + m + 1
  have hdefs : m = p.eval n + 1 ∧ lenF = 2 * n + 1 + m ∧ o = n + m + 1 ∧
      wF = lenF + (circuits lenF).code.1.length + 1 ∧ z = o + wF :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  set pre := NPVerifier.frameCodes n m o ++
    (Reversible.circuitCodes lenF (circuits lenF).code).map (GateCode.shift o)
  set post := GateCode.zeroTestCodes ((List.range m).map (n + ·)) z ++ GateCode.swapCodes z
  have hnm : n + m ≤ W := by omega
  have howF : o + wF ≤ W := by omega
  have hpre_cl : GateCode.IsClassical W pre :=
    GateCode.IsClassical.append.mpr
      ⟨NPVerifier.isClassical_frameCodes (by omega) (by omega),
       isClassical_map_shift (Reversible.isClassical_circuitCodes lenF _) howF⟩
  have hzt_cl : GateCode.IsClassical W (GateCode.zeroTestCodes ((List.range m).map (n + ·)) z) :=
    GateCode.isClassical_zeroTestCodes (fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      rw [List.mem_range] at hj
      omega) (by simp; omega)
  have hpost_cl : GateCode.IsClassical W post :=
    GateCode.IsClassical.append.mpr ⟨hzt_cl, GateCode.isClassical_swapCodes (by omega) (by omega)⟩
  set X0 : Fin W → Bool := inputState W x
  have hX0_mid (i : Fin m) : X0 (blockEmb n hnm i) = false := by
    rw [← readBit_fin X0 (blockEmb n hnm i)]
    exact readBit_inputState_of_le (show n ≤ i.1 + n by omega)
  -- Step 1: state after `H^{\otimes m}`
  set ψ₁ := Circuit.eval (Circuit.ofCodes W (hadamardCodes n m)) (ket X0)
  have hψ₁ : ψ₁ = ∑ r : Fin m → Bool,
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m • ket (glue (blockEmb n hnm) r X0) :=
    eval_hadamardCodes_ket hnm X0 hX0_mid
  -- Step 2: classical evaluation of `pre` on `glue (blockEmb n hnm) r X0`
  have hglue_eq (r : Fin m → Bool) :
      glue (blockEmb n hnm) r X0 = inputState W (x ++ List.ofFn r) :=
    glue_blockEmb_inputState hnm x rfl r
  have hpre_eval (r : Fin m → Bool) :
      readBit (GateCode.classicalRun pre (glue (blockEmb n hnm) r X0)) o =
        h (a, List.ofFn r) := by
    rw [hglue_eq r, GateCode.classicalRun_append]
    set X1 := GateCode.classicalRun (NPVerifier.frameCodes n m o) (inputState W (x ++ List.ofFn r))
    have hX1_block : X1 ∘ blockEmb o howF = inputState wF (frame x ++ List.ofFn r) := by
      funext i
      rw [Function.comp_apply, ← readBit_fin X1 (blockEmb o howF i),
        show (blockEmb o howF i : ℕ) = o + i.1 from Nat.add_comm i.1 o,
        NPVerifier.readBit_classicalRun_frameCodes (by omega) (by omega) rfl r i.1]
      rfl
    have hbit0 : readBit (GateCode.classicalRun
        ((Reversible.circuitCodes lenF (circuits lenF).code).map (GateCode.shift o)) X1) o =
        readBit (GateCode.classicalRun (Reversible.circuitCodes lenF (circuits lenF).code)
          (inputState wF (frame x ++ List.ofFn r))) 0 := by
      have ho_lt : o < W := by omega
      have h0_lt : 0 < wF := by omega
      rw [readBit_of_lt _ ho_lt, readBit_of_lt _ h0_lt]
      have hcomp := congrFun (classicalRun_map_shift_comp (w := wF)
        (Reversible.isClassical_circuitCodes lenF (circuits lenF).code) howF X1) ⟨0, h0_lt⟩
      have hidx : blockEmb o howF ⟨0, h0_lt⟩ = ⟨o, ho_lt⟩ := Fin.ext (Nat.zero_add o)
      rw [Function.comp_apply, hidx] at hcomp
      rw [hcomp, hX1_block]
    rw [hbit0]
    have hpair_eq : encPair enc encBits (a, List.ofFn r) = frame x ++ List.ofFn r := rfl
    have hlen_fr : (frame x ++ List.ofFn r).length = lenF := by
      simp only [List.length_append, length_frame, List.length_ofFn]
      omega
    have hrb := readBit_reversible_circuitCodes_zero circuits hcode lenF (frame x ++ List.ofFn r)
      hlen_fr
    exact hrb.trans (by simpa [hpair_eq] using hcorrect (a, List.ofFn r))
  -- Step 3: state after phase oracle
  set ψ₂ := Circuit.eval (Circuit.ofCodes W (GateCode.phaseOracleCodes pre o)) ψ₁
  have hψ₂_apply (Y : Fin W → Bool) :
      ψ₂.ofLp Y = (if readBit (GateCode.classicalRun pre Y) o then (-1 : ℂ) else 1) * ψ₁.ofLp Y :=
    Circuit.eval_ofCodes_phaseOracleCodes hpre_cl (by omega) ψ₁ Y
  have hψ₁_apply (Y : Fin W → Bool) :
      ψ₁.ofLp Y = if ∃ r : Fin m → Bool, Y = glue (blockEmb n hnm) r X0 then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m else 0 := by
    rw [hψ₁, WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    by_cases hY : ∃ r : Fin m → Bool, Y = glue (blockEmb n hnm) r X0
    · obtain ⟨r0, rfl⟩ := hY
      have hex : ∃ r : Fin m → Bool,
          glue (blockEmb n hnm) r0 X0 = glue (blockEmb n hnm) r X0 := ⟨r0, rfl⟩
      simp only [hex, ↓reduceIte]
      rw [Finset.sum_eq_single r0]
      · simp
      · intro r _ hr
        have hne : glue (blockEmb n hnm) r0 X0 ≠ glue (blockEmb n hnm) r X0 := fun hEq => by
          apply hr
          funext i
          have := congrFun hEq (blockEmb n hnm i)
          simpa [glue_apply_emb] using this.symm
        simp [hne]
      · simp
    · simp only [hY, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : Y ≠ glue (blockEmb n hnm) r X0 := fun hEq => hY ⟨r, hEq⟩
      simp [hne]
  -- Step 4: state after second `H^{\otimes m}`
  set ψ₃ := Circuit.eval (Circuit.ofCodes W (hadamardCodes n m)) ψ₂
  have hψ₃_zero_of_ne (Y : Fin W → Bool)
      (hzero : ∀ i : Fin m, Y (blockEmb n hnm i) = false) (hne : Y ≠ X0) :
      ψ₃.ofLp Y = 0 := by
    rw [eval_hadamardCodes_apply hnm]
    suffices hsum : ∀ r : Fin m → Bool, ψ₂.ofLp (glue (blockEmb n hnm) r Y) = 0 by
      simp [hsum]
    intro r
    rw [hψ₂_apply, hψ₁_apply]
    have hnot : ¬ ∃ r' : Fin m → Bool,
        glue (blockEmb n hnm) r Y = glue (blockEmb n hnm) r' X0 := by
      rintro ⟨r', hEq⟩
      apply hne
      funext j
      by_cases hj : n ≤ (j : ℕ) ∧ (j : ℕ) < n + m
      · have h1 := hzero ⟨j.1 - n, by omega⟩
        have h2 := hX0_mid ⟨j.1 - n, by omega⟩
        have hj_eq : blockEmb n hnm ⟨j.1 - n, by omega⟩ = j :=
          Fin.ext (show j.1 - n + n = j.1 by omega)
        rw [hj_eq] at h1 h2
        rw [h1, h2]
      · have h3 := congrFun hEq j
        rw [glue_blockEmb_apply, glue_blockEmb_apply, dite_eq_right_of_eq_false (eq_false hj),
          dite_eq_right_of_eq_false (eq_false hj)] at h3
        exact h3
    simp [hnot]
  have hψ₃_X0 :
      ψ₃.ofLp X0 =
        (((2 : ℝ) ^ m : ℂ)⁻¹) *
          ∑ r : Fin m → Bool, (if h (a, List.ofFn r) = true then (-1 : ℂ) else 1) := by
    rw [eval_hadamardCodes_apply hnm]
    have hprod_one (r : Fin m → Bool) :
        (∏ i : Fin m, if (X0 (blockEmb n hnm i) && r i) = true then (-1 : ℂ) else 1) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      simp [hX0_mid i]
    have hterm (r : Fin m → Bool) :
        ψ₂.ofLp (glue (blockEmb n hnm) r X0) =
          (if h (a, List.ofFn r) = true then (-1 : ℂ) else 1) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m := by
      have hex : ∃ r' : Fin m → Bool,
          glue (blockEmb n hnm) r X0 = glue (blockEmb n hnm) r' X0 := ⟨r, rfl⟩
      rw [hψ₂_apply, hpre_eval r, hψ₁_apply]
      simp only [hex, ↓reduceIte]
    simp only [hprod_one, one_mul, hterm, ← Finset.sum_mul]
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m =
        (((2 : ℝ) ^ m : ℂ)⁻¹) := by
      rw [← mul_pow, ← Complex.ofReal_mul, ← mul_inv_rev, Real.mul_self_sqrt (by norm_num)]
      push_cast
      rw [inv_pow]
    rw [mul_comm, mul_assoc, hsq, mul_comm]
  -- Step 5: final classical `zeroTestCodes` + `swapCodes` and measurement of qubit 0
  have hψ₃_zero_tail (Y : Fin W → Bool) (hhi : ∃ j : ℕ, z ≤ j ∧ j < W ∧ readBit Y j = true) :
      ψ₃.ofLp Y = 0 := by
    rw [eval_hadamardCodes_apply hnm]
    suffices hsum : ∀ r : Fin m → Bool, ψ₂.ofLp (glue (blockEmb n hnm) r Y) = 0 by
      simp [hsum]
    intro r
    rw [hψ₂_apply, hψ₁_apply]
    obtain ⟨j, hjz, hjW, hYj⟩ := hhi
    have hnot : ¬ ∃ r' : Fin m → Bool,
        glue (blockEmb n hnm) r Y = glue (blockEmb n hnm) r' X0 := by
      rintro ⟨r', hEq⟩
      have h3 := congrFun hEq ⟨j, hjW⟩
      have hnj : ¬ (n ≤ j ∧ j < n + m) := by omega
      rw [glue_blockEmb_apply, glue_blockEmb_apply, dite_eq_right_of_eq_false (eq_false hnj),
        dite_eq_right_of_eq_false (eq_false hnj)] at h3
      rw [readBit_of_lt Y hjW] at hYj
      have hX0j : X0 ⟨j, hjW⟩ = false := by
        rw [← readBit_fin X0 ⟨j, hjW⟩]
        exact readBit_inputState_of_le (show n ≤ j by omega)
      rw [hYj, hX0j] at h3
      exact Bool.false_ne_true h3.symm
    simp [hnot]
  have hacc_post (Y : Fin W → Bool)
      (hlo : ∀ i, z ≤ i → i ≤ z + m → readBit Y i = false) :
      GateCode.classicalRun post Y ∈ accepting W ↔ ∀ i : Fin m, Y (blockEmb n hnm i) = false := by
    rw [mem_accepting (by omega),
      ← readBit_fin (GateCode.classicalRun post Y) ⟨0, by omega⟩,
      GateCode.classicalRun_append,
      GateCode.readBit_classicalRun_swapCodes (by omega) (by omega),
      GateCode.readBit_classicalRun_zeroTestCodes
        (List.nodup_range.map fun _ _ hEq => by omega)
        (fun c hc => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
          rw [List.mem_range] at hj
          omega)
        (by simp; omega) Y (by simpa using hlo)]
    rw [List.all_map, List.all_eq_true]
    constructor
    · intro hAll i
      have hi := hAll i.1 (List.mem_range.mpr i.2)
      simp only [Function.comp_apply, Bool.not_eq_true'] at hi
      rw [readBit_of_lt Y (by omega)] at hi
      have hidx : (⟨n + i.1, by omega⟩ : Fin W) = blockEmb n hnm i :=
        Fin.ext (Nat.add_comm n i.1)
      rwa [hidx] at hi
    · intro hAll j hj
      rw [List.mem_range] at hj
      simp only [Function.comp_apply, Bool.not_eq_true']
      rw [readBit_of_lt Y (by omega)]
      have hidx : (⟨n + j, by omega⟩ : Fin W) = blockEmb n hnm ⟨j, hj⟩ :=
        Fin.ext (Nat.add_comm n j)
      rw [hidx]
      exact hAll ⟨j, hj⟩
  -- Combine Steps 1–5
  have hgates : (djUniformFamily circuits hcode p).gates x.length =
      ((hadamardCodes n m ++ GateCode.phaseOracleCodes pre o) ++ hadamardCodes n m) ++ post := by
    simp only [djUniformFamily, n, m, lenF, o, z, pre, post, List.append_assoc]
  have hmeas : (djUniformFamily circuits hcode p).acceptProb x =
      measureProb ((Circuit.ofCodes W post).eval ψ₃) (accepting W) := by
    rw [UniformCircuitFamily.acceptProb, acceptProb, hgates]
    change measureProb ((Circuit.ofCodes W
      (((hadamardCodes n m ++ GateCode.phaseOracleCodes pre o) ++ hadamardCodes n m) ++ post)).run
        X0) (accepting W) = _
    rw [Circuit.run, Circuit.ofCodes_append, Circuit.eval_append]
    congr 2
    rw [Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.ofCodes_append, Circuit.eval_append]
  rw [hmeas, Circuit.measureProb_eval_ofCodes hpost_cl]
  rw [Finset.sum_eq_single X0]
  · have hX0_tail : ∀ i, z ≤ i → i ≤ z + m → readBit X0 i = false := fun i hi1 _ =>
      readBit_inputState_of_le (show n ≤ i by omega)
    have haccX0 : GateCode.classicalRun post X0 ∈ accepting W :=
      (hacc_post X0 hX0_tail).mpr hX0_mid
    simp only [haccX0, ↓reduceIte, hψ₃_X0]
    have hsum_cast :
        (∑ r : Fin m → Bool, (if h (a, List.ofFn r) = true then (-1 : ℂ) else 1)) =
          ((∑ r : Fin m → Bool, (if h (a, List.ofFn r) = true then (-1 : ℝ) else 1) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    rw [hsum_cast, norm_mul, Complex.norm_real, norm_inv, ← Complex.ofReal_pow,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, sq_abs,
      div_pow, ← div_eq_inv_mul]
    rfl
  · intro Y _ hYX0
    by_cases htail : ∀ i, z ≤ i → i ≤ z + m → readBit Y i = false
    · by_cases hmid : ∀ i : Fin m, Y (blockEmb n hnm i) = false
      · have haccY : GateCode.classicalRun post Y ∈ accepting W :=
          (hacc_post Y htail).mpr hmid
        simp only [haccY, ↓reduceIte, hψ₃_zero_of_ne Y hmid hYX0, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0)]
      · have hnaccY : GateCode.classicalRun post Y ∉ accepting W := by
          rw [hacc_post Y htail]; exact hmid
        simp only [hnaccY, ↓reduceIte]
    · push Not at htail
      obtain ⟨j, hj1, hj2, hYj⟩ := htail
      have hYj' : readBit Y j = true := by cases hrb : readBit Y j <;> simp_all
      rw [hψ₃_zero_tail Y ⟨j, hj1, by omega, hYj'⟩, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), ite_self]
  · simp

/-- Second inclusion of Yamakami–Yao (1999): `coC=P ⊆ NQP`, proved unconditionally via a uniform
Deutsch–Jozsa circuit family over Hadamard, NOT, CNOT, and Toffoli. -/
theorem coCeqP_subset_NQP {α : Type} {enc : α ↪ List Bool} : coCeqP enc ⊆ NQP enc := by
  intro A hA
  obtain ⟨f₁, hf₁, f₂, hf₂, hAc⟩ := mem_CeqP_iff_exists_SharpP.mp hA
  obtain ⟨p₁, V₁, hV₁, hf₁_eq⟩ := hf₁
  obtain ⟨p₂, V₂, hV₂, hf₂_eq⟩ := hf₂
  let p := p₁ + p₂
  let V₁' : α × List Bool → Bool := fun x =>
    V₁ (x.1, x.2.take (p₁.eval (enc x.1).length)) &&
      (x.2.drop (p₁.eval (enc x.1).length)).all (!·)
  let V₂' : α × List Bool → Bool := fun x =>
    V₂ (x.1, x.2.take (p₂.eval (enc x.1).length)) &&
      (x.2.drop (p₂.eval (enc x.1).length)).all (!·)
  have hp₁ : ComputableInPolyTime (fun x : α × List Bool => p₁.eval (enc x.1).length)
      (encPair enc encBits) encUnary :=
    (ComputableInPolyTime.unary_eval p₁).comp
      ((ComputableInPolyTime.encoding_length enc).comp (ComputableInPolyTime.fst enc encBits))
  have hp₂ : ComputableInPolyTime (fun x : α × List Bool => p₂.eval (enc x.1).length)
      (encPair enc encBits) encUnary :=
    (ComputableInPolyTime.unary_eval p₂).comp
      ((ComputableInPolyTime.encoding_length enc).comp (ComputableInPolyTime.fst enc encBits))
  have hV₁' : ComputableInPolyTime V₁' (encPair enc encBits) encBool := by
    have htake : ComputableInPolyTime
        (fun x : α × List Bool => x.2.take (p₁.eval (enc x.1).length))
        (encPair enc encBits) encBits :=
      ComputableInPolyTime.bitsTake.comp ((ComputableInPolyTime.snd enc encBits).prod hp₁)
    have hdrop : ComputableInPolyTime
        (fun x : α × List Bool => x.2.drop (p₁.eval (enc x.1).length))
        (encPair enc encBits) encBits :=
      ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd enc encBits) hp₁
    have hall : ComputableInPolyTime
        (fun x : α × List Bool => (x.2.drop (p₁.eval (enc x.1).length)).all (!·))
        (encPair enc encBits) encBool :=
      computableInPolyTime_bitsAllNot hdrop
    exact ComputableInPolyTime.bool_and'
      (hV₁.comp ((ComputableInPolyTime.fst enc encBits).prod htake)) hall
  have hV₂' : ComputableInPolyTime V₂' (encPair enc encBits) encBool := by
    have htake : ComputableInPolyTime
        (fun x : α × List Bool => x.2.take (p₂.eval (enc x.1).length))
        (encPair enc encBits) encBits :=
      ComputableInPolyTime.bitsTake.comp ((ComputableInPolyTime.snd enc encBits).prod hp₂)
    have hdrop : ComputableInPolyTime
        (fun x : α × List Bool => x.2.drop (p₂.eval (enc x.1).length))
        (encPair enc encBits) encBits :=
      ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd enc encBits) hp₂
    have hall : ComputableInPolyTime
        (fun x : α × List Bool => (x.2.drop (p₂.eval (enc x.1).length)).all (!·))
        (encPair enc encBits) encBool :=
      computableInPolyTime_bitsAllNot hdrop
    exact ComputableInPolyTime.bool_and'
      (hV₂.comp ((ComputableInPolyTime.fst enc encBits).prod htake)) hall
  let h : α × List Bool → Bool := fun x =>
    if x.2.headD false then !V₂' (x.1, x.2.tail) else V₁' (x.1, x.2.tail)
  have hh : ComputableInPolyTime h (encPair enc encBits) encBool := by
    have hhd : ComputableInPolyTime (fun x : α × List Bool => x.2.headD false)
        (encPair enc encBits) encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
        (ComputableInPolyTime.snd enc encBits)
    have htl : ComputableInPolyTime (fun x : α × List Bool => (x.1, x.2.tail))
        (encPair enc encBits) (encPair enc encBits) := by fun_prop
    exact hhd.ite' (ComputableInPolyTime.bool_not.comp (hV₂'.comp htl)) (hV₁'.comp htl)
  obtain ⟨circuits, hcode, hcorrect⟩ := CircuitValue.exists_uniformCircuits hh
  refine ⟨djUniformFamily circuits hcode p, fun a => ?_⟩
  rw [acceptProb_djUniformFamily circuits hcode hcorrect p a]
  set n := (enc a).length
  have hsum_int :
      ∑ r : Fin (p.eval n + 1) → Bool, (if h (a, List.ofFn r) = true then (-1 : ℤ) else 1) =
        2 * (f₂ a : ℤ) - 2 * (f₁ a : ℤ) := by
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse (u : Fin (p.eval n) → Bool) :
        h (a, List.ofFn (Fin.cons false u)) = V₁' (a, List.ofFn u) := by
      simp [h, List.ofFn_succ]
    have htrue (u : Fin (p.eval n) → Bool) :
        h (a, List.ofFn (Fin.cons true u)) = !V₂' (a, List.ofFn u) := by
      simp [h, List.ofFn_succ]
    simp only [Fin.consEquiv_apply, hfalse, htrue]
    rw [signed_sum_eq_two_pow_sub_two_mul V₁' a (p.eval n),
      signed_sum_eq_two_pow_sub_two_mul (fun x => !V₂' x) a (p.eval n),
      acceptCount_not]
    have hcnt1 : acceptCount V₁' a (p.eval n) = f₁ a := by
      rw [hf₁_eq a, show p.eval n = p₁.eval n + p₂.eval n from Polynomial.eval_add]
      exact acceptCount_pad_right V₁ a (p₁.eval n) (p₂.eval n)
    have hcnt2 : acceptCount V₂' a (p.eval n) = f₂ a := by
      rw [hf₂_eq a, show p.eval n = p₂.eval n + p₁.eval n by rw [Polynomial.eval_add, Nat.add_comm]]
      exact acceptCount_pad_right V₂ a (p₂.eval n) (p₁.eval n)
    have hle2 : acceptCount V₂' a (p.eval n) ≤ 2 ^ p.eval n := acceptCount_le_two_pow
    rw [hcnt2] at hle2
    rw [hcnt1, hcnt2, Nat.cast_sub hle2, Nat.cast_pow, Nat.cast_ofNat]
    omega
  have hsum_real :
      (∑ r : Fin (p.eval n + 1) → Bool, (if h (a, List.ofFn r) = true then (-1 : ℝ) else 1)) =
        ((2 * (f₂ a : ℤ) - 2 * (f₁ a : ℤ) : ℤ) : ℝ) := by
    rw [← hsum_int]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [hsum_real]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (p.eval n + 1) := by positivity
  have hsq_pos : 0 < ((((2 * (f₂ a : ℤ) - 2 * (f₁ a : ℤ) : ℤ) : ℝ)) /
      (2 : ℝ) ^ (p.eval n + 1)) ^ 2 ↔ f₁ a ≠ f₂ a := by
    rw [sq_pos_iff, div_ne_zero_iff]
    refine ⟨fun ⟨hne, _⟩ hEq => hne (by simp [hEq]), fun hne => ⟨?_, ne_of_gt hpos⟩⟩
    exact_mod_cast (show (2 * (f₂ a : ℤ) - 2 * (f₁ a : ℤ)) ≠ 0 by omega)
  rw [hsq_pos]
  have hnot : a ∉ A ↔ f₁ a = f₂ a := hAc a
  tauto

/-- **Yamakami–Yao (1999)**: `NQP = coC=P`. -/
theorem NQP_eq_coCeqP {α : Type} (enc : α ↪ List Bool) : NQP enc = coCeqP enc :=
  Set.Subset.antisymm NQP_subset_coCeqP coCeqP_subset_NQP

/-- **Yamakami–Yao (1999)**: `coNQP = C=P`. -/
theorem coNQP_eq_CeqP {α : Type} (enc : α ↪ List Bool) : coNQP enc = CeqP enc := by
  ext A
  rw [mem_coNQP, NQP_eq_coCeqP enc, compl_mem_coCeqP]

/-- **`IsBalancedCNF` is `coNQP`-complete** (Wagner 1986 + Yamakami–Yao 1999). -/
theorem IsBalancedCNF_coNQPComplete : PolyTimeComplete coNQP encCNF IsBalancedCNF := by
  refine ⟨?_, ?_⟩
  · change IsBalancedCNF ∈ coNQP encCNF
    rw [coNQP_eq_CeqP]
    exact IsBalancedCNF_mem_CeqP
  · intro α enc A hA
    change A ∈ coNQP enc at hA
    rw [coNQP_eq_CeqP] at hA
    exact IsBalancedCNF_ceqPHard enc A hA

/-- Any promise problem to which `IsBalancedCNF` reduces in polynomial time is `coNQP`-hard. -/
theorem coNQPHard_of_polyTimeReducible_IsBalancedCNF {β : Type} {encB : β ↪ List Bool}
    {Y : PromiseProblem β}
    (h : PromiseProblem.PolyTimeReducible encCNF encB (PromiseProblem.ofSet IsBalancedCNF) Y) :
    CoNQPHard encB Y :=
  CoNQPHard.trans (coNQPHard_ofSet_iff.mpr IsBalancedCNF_coNQPComplete.2) h

end Papers.arxiv_2510_16420
