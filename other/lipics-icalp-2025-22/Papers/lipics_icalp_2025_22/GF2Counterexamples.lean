module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amik Raj Behera, Nutan Limaye, Varun
   Ramanathan, and Srikanth Srinivasan, "New Bounds for the Ideal Proof System in Positive
   Characteristic", lipics-icalp-2025-22, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2025.22.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Razborov.MiddleSlice
public import Papers.lipics_icalp_2025_22.Defs
import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.MapLines
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GF(2) Field-Size Counterexamples for Lemma 11 and Theorem 10

Formalizes compiling `ZMod 2` counterexamples showing via Razborov's `AC⁰[2]` middle-slice lower
bound that the field-size assumption `|F| > n` (inherited from Ben-Or's Theorem 12) is necessary
in both Lemma 11 and Theorem 10 of Behera, Limaye, Ramanathan, and Srinivasan (LIPIcs ICALP 2025).

## Main definitions

* `spCircuitToAC0Mod2`: 1-to-1 gate compilation of an `SPCircuit (ZMod 2) n` into an `AC⁰[2]`
  circuit (`Circuit Unbounded.extSignature n 1`) preserving size and depth.

## Main results

* `lemma_11_gf2_forces_exactWeight`, `lemma_11_counterexample_gf2`: over `ZMod 2`, Lemma 11's
  multipliers for `e_{2^r}²` force `exactWeight (2^r - 1)` and hence have no constant-depth
  `poly(n)`-size `ZMod 2`-circuit.
* `theorem_10_counterexample_gf2`: over `ZMod 2`, the 2-polynomial symmetric threshold system
  `(1[|x| ≥ k], 1[|x| ≤ k])` has no constant-depth `poly(n)`-size `IPS_{LIN}` refutation.
-/

public section

namespace Papers.lipics_icalp_2025_22

open Finset MvPolynomial
open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic
open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Razborov
open Cslib.Logic.PL.Algebraic
open scoped Polynomial

private theorem sum_fin_getElem {α β : Type*} [AddCommMonoid β] (L : List α) (g : α → β) :
    (∑ i : Fin L.length, g L[i]) = (L.map g).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) (fun i h1 h2 => by simp)

private theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  match z with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; rfl

private theorem zmod2_iff_of_add_eq_one {a b : ZMod 2} (h : a + b = 1) :
    (1 : ZMod 2) + b = 1 ↔ a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    revert h <;> decide

private theorem polynomiallyBounded_of_le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n)
    (hg : PolynomiallyBounded g) : PolynomiallyBounded f :=
  let ⟨d, hd⟩ := hg
  ⟨d, hd.mono fun n hn => (h n).trans hn⟩

/-! ### GF(2) Counterexamples to Literal Lemma 11 and Theorem 10 (Necessity of `|F| > n`) -/

/-- Line-by-line compilation of a `ZMod 2` arithmetic gate into an `AC⁰[2]` gate. -/
private def spLineToAC0Mod2 {n g : ℕ} (line : Line (sigmaPiSignature (ZMod 2)) n g) :
    Line Unbounded.extSignature n g :=
  match line with
  | ⟨.add m c, wires⟩ =>
    let active : List (Fin m) := (List.finRange m).filter (fun j => c j = 1)
    ⟨.gate active.length, fun t => wires active[t]⟩
  | ⟨.mul m, wires⟩ => ⟨.ac (.and m), wires⟩
  | ⟨.const a, _⟩ =>
    if a = 1 then ⟨.ac (.and 0), Fin.elim0⟩ else ⟨.ac (.or 0), Fin.elim0⟩

/-- Exact 1-to-1 gate compilation of an `SPCircuit (ZMod 2) n` into an `AC⁰[2]` circuit
(`Circuit Unbounded.extSignature n 1`) preserving gate count and depth. -/
@[nolint defsWithUnderscore]
def spCircuitToAC0Mod2 {n : ℕ} (C : SPCircuit (ZMod 2) n) : Circuit Unbounded.extSignature n 1 :=
  C.mapLines spLineToAC0Mod2

/-- `spCircuitToAC0Mod2 C` has the same size as `C`. -/
theorem size_spCircuitToAC0Mod2 {n : ℕ} (C : SPCircuit (ZMod 2) n) :
    (spCircuitToAC0Mod2 C).size = C.size := by simp [spCircuitToAC0Mod2]

/-- `spCircuitToAC0Mod2 C` has depth at most `C.depth`. -/
theorem depth_spCircuitToAC0Mod2_le {n : ℕ} (C : SPCircuit (ZMod 2) n) :
    (spCircuitToAC0Mod2 C).depth ≤ C.depth := by
  refine Circuit.depth_mapLines_le (f := spLineToAC0Mod2) (fun {g} line depths => ?_) C
  cases line with
  | mk op wires =>
    cases op with
    | add m c =>
      let L : Line (sigmaPiSignature (ZMod 2)) n g := ⟨SigmaPiOp.add m c, wires⟩
      have hpos := Line.depth_pos L depths
      have hle := (Line.depth_le_add_one_iff L depths (d := L.depth depths - 1)).1 (by omega)
      have hstep : (spLineToAC0Mod2 L).depth depths ≤ (L.depth depths - 1) + 1 :=
        (Line.depth_le_add_one_iff _ _).2 fun t =>
          hle ((List.finRange m).filter (fun j => c j = 1))[t]
      change (spLineToAC0Mod2 L).depth depths ≤ L.depth depths
      omega
    | mul m => exact le_rfl
    | const a =>
      simp only [spLineToAC0Mod2]
      split_ifs <;>
        exact (Line.depth_le_add_one_iff _ _).2 (fun t => Fin.elim0 t)

/-- `spCircuitToAC0Mod2 C` computes the Boolean truth table of `C.polynomial` over `ZMod 2`. -/
theorem eval_spCircuitToAC0Mod2 {n : ℕ} (C : SPCircuit (ZMod 2) n) (x : BitString n) :
    bitVal (ZMod 2) ((spCircuitToAC0Mod2 C).eval (Unbounded.extInterpretation (modGate 2)) x 0) =
      MvPolynomial.eval (bitPoint x) C.polynomial := by
  classical
  have hprog : ∀ {g : ℕ} (p : Program (sigmaPiSignature (ZMod 2)) n g) (k : Fin g),
      bitVal (ZMod 2) ((p.mapLines spLineToAC0Mod2).eval
        (Unbounded.extInterpretation (modGate 2)) x k) =
      p.eval (sigmaPiInterpretation (ZMod 2)) (bitPoint x) k := by
    intro g p
    induction p with
    | empty => intro k; exact k.elim0
    | @gate g p line ih =>
      intro k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [Program.mapLines_gate, Program.eval_gate_last, Program.eval_gate_last]
        have hwire : ∀ w : Wire n g,
            bitVal (ZMod 2) (Wire.elim x
              ((p.mapLines spLineToAC0Mod2).eval (Unbounded.extInterpretation (modGate 2)) x) w) =
            Wire.elim (bitPoint x) (p.eval (sigmaPiInterpretation (ZMod 2)) (bitPoint x)) w := by
          intro w
          cases w with
          | input i => rfl
          | gate j => exact ih j
        cases line with
        | mk op wires =>
          cases op with
          | add m c =>
            have hsig : sigmaPiInterpretation (ZMod 2) (SigmaPiOp.add m c)
                (Wire.elim (bitPoint x) (p.eval (sigmaPiInterpretation (ZMod 2)) (bitPoint x)) ∘
                  wires) =
                ∑ j : Fin m, c j * Wire.elim (bitPoint x)
                  (p.eval (sigmaPiInterpretation (ZMod 2)) (bitPoint x)) (wires j) := by
              simp only [sigmaPiInterpretation, sigmaPiInterpretationWith_add, id_eq,
                Function.comp_apply]
            rw [Line.eval, Line.eval, hsig]
            simp only [spLineToAC0Mod2, Unbounded.extInterpretation_gate]
            let active : List (Fin m) := (List.finRange m).filter (fun j => c j = 1)
            let vals : Fin active.length → Bool := fun t =>
              Wire.elim x ((p.mapLines spLineToAC0Mod2).eval
                (Unbounded.extInterpretation (modGate 2)) x) (wires active[t])
            have hmod : bitVal (ZMod 2) (modGate 2 active.length vals) =
                ∑ t : Fin active.length, bitVal (ZMod 2) (vals t) := by
              have hwt : (∑ t : Fin active.length, bitVal (ZMod 2) (vals t)) =
                  (weight vals : ZMod 2) := by
                rw [weight_eq_sum_toNat, Nat.cast_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                cases vals t <;> simp [bitVal]
              rw [hwt]
              change bitVal (ZMod 2) (decide (weight vals % 2 ≠ 0)) = _
              rw [← ZMod.natCast_mod]
              rcases Nat.mod_two_eq_zero_or_one (weight vals) with h0 | h1
              · simp [h0, bitVal]
              · simp [h1, bitVal]
            change bitVal (ZMod 2) (modGate 2 active.length vals) = _
            rw [hmod]
            simp_rw [vals, hwire]
            rw [sum_fin_getElem active (fun j =>
              Wire.elim (bitPoint x) (p.eval (sigmaPiInterpretation (ZMod 2)) (bitPoint x))
                (wires j))]
            have hnodup : active.Nodup := (List.nodup_finRange m).filter _
            rw [← List.sum_toFinset _ hnodup]
            have htoFin : active.toFinset = (Finset.univ : Finset (Fin m)).filter (fun j => c j =
              1) := by
              ext j; simp [active]
            rw [htoFin, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            rcases zmod2_cases (c j) with hcj | hcj <;> simp [hcj]
          | mul m =>
            have hsig : sigmaPiInterpretation (ZMod 2) (SigmaPiOp.mul m)
                (Wire.elim (bitPoint x) (p.eval (sigmaPiInterpretation (ZMod 2)) (bitPoint x)) ∘
                  wires) =
                ∏ j : Fin m, Wire.elim (bitPoint x)
                  (p.eval (sigmaPiInterpretation (ZMod 2)) (bitPoint x)) (wires j) := by
              simp only [sigmaPiInterpretation, sigmaPiInterpretationWith_mul, Function.comp_apply]
            rw [Line.eval, Line.eval, hsig]
            simp only [spLineToAC0Mod2, Unbounded.extInterpretation_ac,
              Unbounded.interpretation_and, Function.comp_apply]
            by_cases hall : ∀ j : Fin m,
                Wire.elim x ((p.mapLines spLineToAC0Mod2).eval
                  (Unbounded.extInterpretation (modGate 2)) x) (wires j) = true
            · rw [decide_eq_true hall, bitVal_true]
              exact (Finset.prod_eq_one fun j _ => by rw [← hwire, hall j, bitVal_true]).symm
            · rw [decide_eq_false hall, bitVal_false]
              push Not at hall
              obtain ⟨j, hj⟩ := hall
              have hfalse : Wire.elim x ((p.mapLines spLineToAC0Mod2).eval
                  (Unbounded.extInterpretation (modGate 2)) x) (wires j) = false := by
                cases h : Wire.elim x _ (wires j) <;> simp_all
              exact (Finset.prod_eq_zero (mem_univ j) (by rw [← hwire, hfalse, bitVal_false])).symm
          | const a =>
            have hsig : sigmaPiInterpretation (ZMod 2) (SigmaPiOp.const a)
                (Wire.elim (bitPoint x) (p.eval (sigmaPiInterpretation (ZMod 2)) (bitPoint x)) ∘
                  wires) = a := by
              simp only [sigmaPiInterpretation, sigmaPiInterpretationWith_const, id_eq]
            rw [Line.eval, Line.eval, hsig]
            rcases zmod2_cases a with rfl | rfl <;>
              simp [spLineToAC0Mod2, Unbounded.extInterpretation_ac,
                Unbounded.interpretation_and, Unbounded.interpretation_or, bitVal]
      · rw [Program.mapLines_gate, Program.eval_gate_castSucc, Program.eval_gate_castSucc]
        exact ih j
  have hpoly : MvPolynomial.eval (bitPoint x) C.polynomial =
      C.eval (sigmaPiInterpretation (ZMod 2)) (bitPoint x) 0 := by
    rw [← SPCircuit.polynomial_toFormula, SPFormula.eval_polynomial, Circuit.eval_toFormula]
  rw [hpoly]
  simp only [Circuit.eval, spCircuitToAC0Mod2, Circuit.mapLines_program, Circuit.mapLines_outputs,
    Program.trace, Function.comp_apply]
  cases h0 : C.outputs 0 with
  | input i => simp [h0, bitPoint]
  | gate k => simp [h0, hprog C.program k]

/-- Continuation preserves the depths of earlier wires. -/
private theorem wireDepths_append_castAdd {σ : Signature} {n k g₁ g₂ : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂) (w : Wire n g₁) :
    (p.append feed q).wireDepths (w.castAdd g₂) = p.wireDepths w := by
  induction q with
  | empty => cases w <;> rfl
  | gate q line ih =>
    cases w <;> exact (Program.wireDepths_gate_castSucc _ _ _).trans ih

/-- Appending a program adds at most the depth of the feeding circuit to every wire depth. -/
private theorem wireDepths_append_appendedWire_le {σ : Signature} {n k g₁ g₂ : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂) (D : ℕ)
    (hD : ∀ i, p.wireDepths (feed i) ≤ D) (w : Wire k g₂) :
    (p.append feed q).wireDepths (Program.appendedWire feed w) ≤ q.wireDepths w + D := by
  induction q with
  | empty =>
    cases w with
    | input i =>
      rw [Program.appendedWire_input, Program.wireDepths_input, zero_add]
      have hcast : (feed i).castAdd 0 = feed i := by cases feed i <;> rfl
      rw [hcast]
      exact hD i
    | gate j => exact j.elim0
  | gate q line ih =>
    cases w with
    | input i =>
      rw [Program.appendedWire_input, Program.wireDepths_input, zero_add]
      exact (wireDepths_append_castAdd p feed (q.gate line) (feed i)).trans_le (hD i)
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [Program.appendedWire_gate, Program.wireDepths_gateWire, Fin.natAdd_last]
        change (Program.gate (p.append feed q)
          (line.mapWires (Program.appendedWire feed))).depths (Fin.last _) ≤
          (q.gate line).depths (Fin.last _) + D
        rw [Program.depths_gate_last, Program.depths_gate_last]
        have hstep : (line.mapWires (Program.appendedWire feed)).depth
            (p.append feed q).wireDepths =
            line.depth (fun w => (p.append feed q).wireDepths (Program.appendedWire feed w)) := rfl
        rw [hstep, ← Line.depthWith_one, ← Line.depthWith_one]
        exact Line.depthWith_le_add 1 line (fun a => ih (line.wires a))
      · rw [Program.appendedWire_gate, Program.wireDepths_gateWire, Fin.natAdd_castSucc]
        change (Program.gate (p.append feed q)
          (line.mapWires (Program.appendedWire feed))).depths (Fin.castSucc _) ≤
          (q.gate line).depths (Fin.castSucc _) + D
        rw [Program.depths_gate_castSucc, Program.depths_gate_castSucc]
        exact ih (.gate j')

/-- Sequential circuit composition adds depths at most linearly. -/
private theorem depth_comp_le {σ : Signature} {n m p : ℕ}
    (d : Circuit σ m p) (c : Circuit σ n m) : (d.comp c).depth ≤ d.depth + c.depth := by
  refine (Circuit.depth_le_iff _).2 fun j => ?_
  have h1 := wireDepths_append_appendedWire_le c.program c.outputs d.program c.depth
    (fun i => c.outputDepths_le_depth i) (d.outputs j)
  exact h1.trans (Nat.add_le_add_right (d.outputDepths_le_depth j) c.depth)

/-- Depth-1 `AC⁰[2]` program of size `2 + k` computing `false` (gate `0`), `true` (gate `1`),
and `!y_0, …, !y_{k-1}` (gates `2, …, 1 + k`). -/
private def negPrefixProg (m : ℕ) : (k : ℕ) → k ≤ m → Program Unbounded.extSignature m (2 + k)
  | 0, _ =>
    (Program.empty.gate ⟨Unbounded.ExtOp.ac (.or 0), Fin.elim0⟩).gate
      ⟨Unbounded.ExtOp.ac (.and 0), Fin.elim0⟩
  | k + 1, hk =>
    (negPrefixProg m k (by omega)).gate
      ⟨Unbounded.ExtOp.ac .not, fun _ => .input ⟨k, by omega⟩⟩

private theorem depths_negPrefixProg_le_one (m : ℕ) (k : ℕ) (hk : k ≤ m) (g : Fin (2 + k)) :
    (negPrefixProg m k hk).depths g ≤ 1 := by
  induction k with
  | zero =>
    refine Fin.lastCases ?_ (fun j => ?_) g
    · rw [negPrefixProg, Program.depths_gate_last]
      exact (Line.depth_le_add_one_iff _ _ (d := 0)).2 fun t => t.elim0
    · have hj : j = Fin.last 0 := Subsingleton.elim _ _
      subst hj
      rw [negPrefixProg, Program.depths_gate_castSucc, Program.depths_gate_last]
      exact (Line.depth_le_add_one_iff _ _ (d := 0)).2 fun t => t.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) g
    · erw [negPrefixProg, Program.depths_gate_last]
      exact (Line.depth_le_add_one_iff _ _ (d := 0)).2 fun _ => by simp
    · simpa [negPrefixProg] using ih (by omega) j

private theorem eval_negPrefixProg (m : ℕ) (k : ℕ) (hk : k ≤ m) (y : BitString m)
    (g : Fin (2 + k)) :
    (negPrefixProg m k hk).eval (Unbounded.extInterpretation (modGate 2)) y g =
      if h0 : g.1 = 0 then false
      else if h1 : g.1 = 1 then true
      else !(y ⟨g.1 - 2, by omega⟩) := by
  induction k with
  | zero =>
    refine Fin.lastCases ?_ (fun j => ?_) g
    · rw [negPrefixProg, Program.eval_gate_last]; rfl
    · have hj : j = Fin.last 0 := Subsingleton.elim _ _
      subst hj
      rw [negPrefixProg, Program.eval_gate_castSucc, Program.eval_gate_last]; rfl
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) g
    · have h0 : Nat.add 2 k ≠ 0 := by change 2 + k ≠ 0; omega
      have h1 : Nat.add 2 k ≠ 1 := by change 2 + k ≠ 1; omega
      erw [negPrefixProg, Program.eval_gate_last]
      simp only [Line.eval, Unbounded.extInterpretation_ac, Unbounded.interpretation_not,
        Function.comp_apply, Wire.elim_input, Fin.val_last, h0, h1, ↓reduceDIte]
      congr 2; ext; change k = (2 + k) - 2; omega
    · erw [negPrefixProg, Program.eval_gate_castSucc, ih (by omega) j]
      rfl

/-- Depth-1 `AC⁰[2]` adapter circuit mapping `m` inputs to `N` outputs, each either a constant
`b : Bool` or a literal `(j, flip)` on input `j : Fin m`. -/
private def literalAdapterCircuit {m N : ℕ} (spec : Fin N → Bool ⊕ (Fin m × Bool)) :
    Circuit Unbounded.extSignature m N where
  size := 2 + m
  program := negPrefixProg m m le_rfl
  outputs := fun v =>
    match spec v with
    | .inl false => .gate ⟨0, by omega⟩
    | .inl true => .gate ⟨1, by omega⟩
    | .inr (j, false) => .input j
    | .inr (j, true) => .gate ⟨2 + j.1, by omega⟩

private theorem depth_literalAdapterCircuit_le_one {m N : ℕ}
    (spec : Fin N → Bool ⊕ (Fin m × Bool)) :
    (literalAdapterCircuit spec).depth ≤ 1 := by
  refine (Circuit.depth_le_iff _).2 fun v => ?_
  simp only [Circuit.outputDepths, Function.comp_apply, literalAdapterCircuit]
  cases h : spec v with
  | inl b => cases b <;> exact depths_negPrefixProg_le_one m m le_rfl _
  | inr jf =>
    cases jf with
    | mk j flip =>
      cases flip
      · simp
      · exact depths_negPrefixProg_le_one m m le_rfl _

private theorem eval_literalAdapterCircuit {m N : ℕ} (spec : Fin N → Bool ⊕ (Fin m × Bool))
    (y : BitString m) (v : Fin N) :
    (literalAdapterCircuit spec).eval (Unbounded.extInterpretation (modGate 2)) y v =
      match spec v with
      | .inl b => b
      | .inr (j, flip) => if flip then !(y j) else y j := by
  simp only [Circuit.eval, Function.comp_apply, literalAdapterCircuit, Program.trace]
  cases h : spec v with
  | inl b =>
    cases b <;> simp [eval_negPrefixProg]
  | inr jf =>
    cases jf with
    | mk j flip =>
      cases flip
      · simp
      · have h2 : ¬ (2 + j.1 = 1) := by omega
        simp [eval_negPrefixProg, h2]

/-- 1-gate `AC⁰[2]` output negation circuit (or 0-gate identity if `negOut = false`). -/
private def optNegCircuit (negOut : Bool) : Circuit Unbounded.extSignature 1 1 :=
  if negOut then
    ⟨Program.empty.gate ⟨.ac .not, fun _ => .input 0⟩, fun _ => .gate 0⟩
  else Circuit.id Unbounded.extSignature 1

private theorem size_optNegCircuit_le (negOut : Bool) : (optNegCircuit negOut).size ≤ 1 := by
  cases negOut <;> simp [optNegCircuit]

private theorem depth_optNegCircuit_le (negOut : Bool) : (optNegCircuit negOut).depth ≤ 1 := by
  cases negOut
  · simp [optNegCircuit]
  · refine (Circuit.depth_le_iff _).2 fun j => ?_
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    change (Program.empty.gate
      (⟨Unbounded.ExtOp.ac .not, fun _ => .input 0⟩ : Line Unbounded.extSignature 1 0)).depths
        (Fin.last 0) ≤ 1
    rw [Program.depths_gate_last]
    exact (Line.depth_le_add_one_iff _ _ (d := 0)).2 fun _ => by simp

private theorem eval_optNegCircuit (negOut : Bool) (u : BitString 1) :
    (optNegCircuit negOut).eval (Unbounded.extInterpretation (modGate 2)) u 0 =
      if negOut then !(u 0) else u 0 := by
  cases negOut
  · simp [optNegCircuit, Circuit.eval, Program.trace]
  · change (Program.empty.gate
      (⟨Unbounded.ExtOp.ac .not, fun _ => .input 0⟩ : Line Unbounded.extSignature 1 0)).eval
        (Unbounded.extInterpretation (modGate 2)) u (Fin.last 0) = !(u 0)
    rw [Program.eval_gate_last]
    rfl

/-- **Counterexample to literal Lemma 11 over `ZMod 2` (`paper.md:231-237`)**:
over `ZMod 2`, for `n = 2^(r + 1) - 1`, `ℓ = 2`, `α = ![2^r, 2^r]`, *every* tuple of polynomials
`B₀, …, B_{n-1} ∈ (ZMod 2)[x]` satisfying `e_{2^r}(x)² = ml[e_{2^r}(x)²] + ∑ⱼ Bⱼ(x)(xⱼ² - xⱼ)`
forces `B₀(0, a) = e_{2^r - 1}(a) = exactWeight (2^r - 1) a` for all `a ∈ {0, 1}^{n-1}`. -/
theorem lemma_11_gf2_forces_exactWeight (r : ℕ) (B : Fin (2 ^ (r + 1) - 1) →
    MvPolynomial (Fin (2 ^ (r + 1) - 1)) (ZMod 2))
    (hB : esymm (Fin (2 ^ (r + 1) - 1)) (ZMod 2) (2 ^ r) *
          esymm (Fin (2 ^ (r + 1) - 1)) (ZMod 2) (2 ^ r) =
        ml (esymm (Fin (2 ^ (r + 1) - 1)) (ZMod 2) (2 ^ r) *
          esymm (Fin (2 ^ (r + 1) - 1)) (ZMod 2) (2 ^ r)) +
        ∑ j : Fin (2 ^ (r + 1) - 1), B j * boolAxiom j)
    (a : BitString (2 ^ (r + 1) - 2)) :
    MvPolynomial.eval (bitPoint fun j : Fin (2 ^ (r + 1) - 1) =>
        if h : j.1 = 0 then false else a ⟨j.1 - 1, by have := j.2; omega⟩)
      (B ⟨0, by have := Nat.one_le_two_pow (n := r); rw [pow_succ]; omega⟩) =
      bitVal (ZMod 2) (exactWeight (2 ^ r - 1) a) := by
  classical
  let n := 2 ^ (r + 1) - 1
  have hn_pos : 0 < n := by
    have := Nat.one_le_two_pow (n := r); dsimp only [n]; rw [pow_succ]; omega
  let i0 : Fin n := ⟨0, hn_pos⟩
  have hn1 : n - 1 = 2 ^ (r + 1) - 2 := by dsimp only [n]; omega
  let φ : Fin n → (ZMod 2)[X] := fun j =>
    if h : j.1 = 0 then Polynomial.X
    else Polynomial.C (bitVal (ZMod 2) (a ⟨j.1 - 1, by omega⟩))
  have hml_sq : ml (esymm (Fin n) (ZMod 2) (2 ^ r) * esymm (Fin n) (ZMod 2) (2 ^ r)) =
      esymm (Fin n) (ZMod 2) (2 ^ r) := by
    refine (eq_ml_of_isMultilinear ?_ fun x => ?_).symm
    · intro i
      rw [esymm_eq_sum_monomial]
      refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun t _ => ?_)
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun d hd => ?_
      have hdeq := Finset.mem_singleton.1 (support_monomial_subset hd)
      subst hdeq
      simp only [finsupp_sum_apply, Finsupp.single_apply]
      by_cases hi : i ∈ t <;> simp [hi]
    · rw [map_mul]
      have hz2 : ∀ z : ZMod 2, z * z = z := by decide
      exact (hz2 _).symm
  rw [hml_sq] at hB
  have he_phi : aeval φ (esymm (Fin n) (ZMod 2) (2 ^ r)) =
      Polynomial.C ((Nat.choose (weight a) (2 ^ r) : ZMod 2)) +
      Polynomial.C ((Nat.choose (weight a) (2 ^ r - 1) : ZMod 2)) * Polynomial.X := by
    rw [esymm_eq_sum_monomial, map_sum]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (powersetCard (2 ^ r) (Finset.univ : Finset (Fin n))) (fun t => i0 ∈ t)
      (fun t => aeval φ (monomial (∑ i ∈ t, Finsupp.single i 1) (1 : ZMod 2)))
    rw [← hsplit, add_comm]
    have hprod_t : ∀ t : Finset (Fin n),
        aeval φ (monomial (∑ i ∈ t, Finsupp.single i 1) (1 : ZMod 2)) = ∏ i ∈ t, φ i := fun t => by
      rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rw [← Finset.prod_subset (Finset.subset_univ t)]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have : (∑ j ∈ t, Finsupp.single j 1) i = 1 := by
          simp [finsupp_sum_apply, Finsupp.single_apply, hi]
        rw [this, pow_one]
      · intro i _ hi
        have : (∑ j ∈ t, Finsupp.single j 1) i = 0 := by
          simp [finsupp_sum_apply, Finsupp.single_apply, hi]
        rw [this, pow_zero]
    simp_rw [hprod_t]
    let emb : Fin (2 ^ (r + 1) - 2) ↪ Fin n :=
      ⟨fun j => ⟨j.1 + 1, by have := j.2; omega⟩,
        fun j₁ j₂ h => Fin.ext (by have hv : j₁.1 + 1 = j₂.1 + 1 := congrArg Fin.val h; omega)⟩
    have hphi_emb : ∀ j : Fin (2 ^ (r + 1) - 2), φ (emb j) =
      Polynomial.C (bitVal (ZMod 2) (a j)) := fun j => by
      have hval : (emb j).1 = j.1 + 1 := rfl
      have hne : (emb j).1 ≠ 0 := by rw [hval]; omega
      simp only [φ, hne, ↓reduceDIte]
      congr 2
    have hphi_0 : φ i0 = Polynomial.X := by simp [φ, i0]
    congr 1
    · have hbij : (∑ t ∈ (powersetCard (2 ^ r) Finset.univ).filter (fun t => i0 ∉ t), ∏ i ∈ t,
      φ i) =
          ∑ s ∈ powersetCard (2 ^ r) (Finset.univ : Finset (Fin (2 ^ (r + 1) - 2))),
            Polynomial.C (∏ j ∈ s, bitVal (ZMod 2) (a j)) := by
        refine (Finset.sum_bij (fun s _ => s.map emb) ?_ ?_ ?_ ?_).symm
        · intro s hs
          refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨subset_univ _,
            by rw [Finset.card_map]; exact (Finset.mem_powersetCard.1 hs).2⟩, ?_⟩
          intro hmem
          obtain ⟨j, _, hj⟩ := Finset.mem_map.1 hmem
          have hv : j.1 + 1 = 0 := congrArg Fin.val hj
          omega
        · intro s₁ _ s₂ _ h; exact Finset.map_injective _ h
        · intro t ht
          obtain ⟨htc, hi0⟩ := Finset.mem_filter.1 ht
          let s := (Finset.univ : Finset (Fin (2 ^ (r + 1) - 2))).filter (fun j => emb j ∈ t)
          have hsmap : s.map emb = t := by
            ext i
            simp only [Finset.mem_map, s, Finset.mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · intro hi
              have hi_ne : i.1 ≠ 0 := fun h0 => hi0 (by
                have heq : i = i0 := Fin.ext h0
                exact heq ▸ hi)
              have hi2 : i.1 < 2 ^ (r + 1) - 1 := i.2
              have hsub : (i.1 - 1) + 1 = i.1 := by omega
              exact ⟨⟨i.1 - 1, by omega⟩, by convert hi; exact Fin.ext hsub, Fin.ext hsub⟩
          refine ⟨s, Finset.mem_powersetCard.2 ⟨subset_univ _, ?_⟩, hsmap⟩
          have := congrArg Finset.card hsmap
          rw [Finset.card_map] at this
          exact this.trans (Finset.mem_powersetCard.1 htc).2
        · intro s _
          rw [Finset.prod_map, map_prod]
          exact Finset.prod_congr rfl fun j _ => (hphi_emb j).symm
      rw [hbij, ← map_sum]
      congr 1
      have hterm : ∀ s ∈ powersetCard (2 ^ r) (Finset.univ : Finset (Fin (2 ^ (r + 1) - 2))),
          (∏ j ∈ s, bitVal (ZMod 2) (a j)) =
            if s ⊆ univ.filter (fun j => a j = true) then 1 else 0 := fun s _ => by
        split_ifs with hsub
        · exact Finset.prod_eq_one fun j hj => by rw [(Finset.mem_filter.1 (hsub hj)).2,
          bitVal_true]
        · obtain ⟨j, hjs, hjnot⟩ := Finset.not_subset.1 hsub
          have hjf : a j = false := by cases h : a j <;> simp_all
          exact Finset.prod_eq_zero hjs (by rw [hjf, bitVal_false])
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (powersetCard (2 ^ r) Finset.univ).filter
          (fun s => s ⊆ univ.filter (fun j => a j = true)) =
          powersetCard (2 ^ r) (univ.filter (fun j => a j = true)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_powersetCard, subset_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
      rw [hfilt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one, weight]
    · have hi0_not_mem : ∀ s : Finset (Fin (2 ^ (r + 1) - 2)), i0 ∉ s.map emb := fun s hmem => by
        obtain ⟨j, _, hj⟩ := Finset.mem_map.1 hmem
        have hv : j.1 + 1 = 0 := congrArg Fin.val hj
        omega
      have hbij : (∑ t ∈ (powersetCard (2 ^ r) Finset.univ).filter (fun t => i0 ∈ t), ∏ i ∈ t,
      φ i) =
          (∑ s ∈ powersetCard (2 ^ r - 1) (Finset.univ : Finset (Fin (2 ^ (r + 1) - 2))),
            Polynomial.C (∏ j ∈ s, bitVal (ZMod 2) (a j))) * Polynomial.X := by
        rw [Finset.sum_mul]
        refine (Finset.sum_bij (fun s _ => insert i0 (s.map emb)) ?_ ?_ ?_ ?_).symm
        · intro s hs
          have hnot : i0 ∉ s.map emb := hi0_not_mem s
          refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨subset_univ _, ?_⟩,
            Finset.mem_insert_self _ _⟩
          rw [Finset.card_insert_of_notMem hnot, Finset.card_map, (Finset.mem_powersetCard.1 hs).2]
          have := Nat.one_le_two_pow (n := r); omega
        · intro s₁ _ s₂ _ hEq
          have h1 : i0 ∉ s₁.map emb := hi0_not_mem s₁
          have h2 : i0 ∉ s₂.map emb := hi0_not_mem s₂
          have := congrArg (fun S => S.erase i0) hEq
          rw [Finset.erase_insert h1, Finset.erase_insert h2] at this
          exact Finset.map_injective _ this
        · intro t ht
          obtain ⟨htc, hi0⟩ := Finset.mem_filter.1 ht
          let s := (Finset.univ : Finset (Fin (2 ^ (r + 1) - 2))).filter (fun j => emb j ∈ t)
          have hsmap : insert i0 (s.map emb) = t := by
            ext i
            simp only [Finset.mem_insert, Finset.mem_map, s, Finset.mem_filter, mem_univ, true_and]
            constructor
            · rintro (rfl | ⟨j, hj, rfl⟩); exacts [hi0, hj]
            · intro hi
              by_cases hi_eq : i = i0
              · exact Or.inl hi_eq
              · have hi_ne : i.1 ≠ 0 := fun h0 => hi_eq (Fin.ext h0)
                have hi2 : i.1 < 2 ^ (r + 1) - 1 := i.2
                have hsub : (i.1 - 1) + 1 = i.1 := by omega
                exact Or.inr ⟨⟨i.1 - 1, by omega⟩, by convert hi; exact Fin.ext hsub, Fin.ext hsub⟩
          have hnot : i0 ∉ s.map emb := hi0_not_mem s
          refine ⟨s, Finset.mem_powersetCard.2 ⟨subset_univ _, ?_⟩, hsmap⟩
          have := congrArg Finset.card hsmap
          rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at this
          have htc2 := (Finset.mem_powersetCard.1 htc).2
          omega
        · intro s _
          have hnot : i0 ∉ s.map emb := hi0_not_mem s
          rw [Finset.prod_insert hnot, hphi_0, Finset.prod_map, map_prod, mul_comm Polynomial.X]
          exact congrArg (· * Polynomial.X) (Finset.prod_congr rfl fun j _ => (hphi_emb j).symm)
      rw [hbij, ← map_sum]
      congr 2
      have hterm : ∀ s ∈ powersetCard (2 ^ r - 1) (Finset.univ : Finset (Fin (2 ^ (r + 1) - 2))),
          (∏ j ∈ s, bitVal (ZMod 2) (a j)) =
            if s ⊆ univ.filter (fun j => a j = true) then 1 else 0 := fun s _ => by
        split_ifs with hsub
        · exact Finset.prod_eq_one fun j hj => by rw [(Finset.mem_filter.1 (hsub hj)).2,
          bitVal_true]
        · obtain ⟨j, hjs, hjnot⟩ := Finset.not_subset.1 hsub
          have hjf : a j = false := by cases h : a j <;> simp_all
          exact Finset.prod_eq_zero hjs (by rw [hjf, bitVal_false])
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (powersetCard (2 ^ r - 1) Finset.univ).filter
          (fun s => s ⊆ univ.filter (fun j => a j = true)) =
          powersetCard (2 ^ r - 1) (univ.filter (fun j => a j = true)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_powersetCard, subset_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
      rw [hfilt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one, weight]
  have hB_phi := congrArg (aeval φ) hB
  change aeval φ (esymm (Fin n) (ZMod 2) (2 ^ r) * esymm (Fin n) (ZMod 2) (2 ^ r)) =
      aeval φ (esymm (Fin n) (ZMod 2) (2 ^ r) + ∑ j : Fin n, B j * boolAxiom j) at hB_phi
  simp only [map_mul, map_add, map_sum, he_phi] at hB_phi
  have hbool_phi : ∀ j : Fin n, aeval φ (boolAxiom (R := ZMod 2) j) =
      if j = i0 then Polynomial.X ^ 2 - Polynomial.X else 0 := fun j => by
    simp only [boolAxiom, map_sub, map_pow, aeval_X, φ]
    by_cases hj : j.1 = 0
    · have hjeq : j = i0 := Fin.ext hj
      rw [hjeq]; simp [i0]
    · have hne : j ≠ i0 := fun h => hj (congrArg Fin.val h)
      simp only [hj, hne, ↓reduceDIte, ↓reduceIte, ← map_pow, ← map_sub]
      have hz2 : ∀ z : ZMod 2, z ^ 2 - z = 0 := by decide
      rw [hz2, map_zero]
  simp_rw [hbool_phi] at hB_phi
  rw [Finset.sum_eq_single i0 (fun j _ hne => by simp [hne])
    (fun h => absurd (mem_univ i0) h)] at hB_phi
  simp only [↓reduceIte] at hB_phi
  set u : ZMod 2 := (Nat.choose (weight a) (2 ^ r) : ZMod 2)
  set v : ZMod 2 := (Nat.choose (weight a) (2 ^ r - 1) : ZMod 2)
  have hlhs_sub : (Polynomial.C u + Polynomial.C v * Polynomial.X) *
      (Polynomial.C u + Polynomial.C v * Polynomial.X) -
      (Polynomial.C u + Polynomial.C v * Polynomial.X) =
      Polynomial.C v * (Polynomial.X ^ 2 - Polynomial.X) := by
    have hz2 : ∀ z : ZMod 2, z * z = z := by decide
    have hsub : (Polynomial.C u + Polynomial.C v * Polynomial.X) *
        (Polynomial.C u + Polynomial.C v * Polynomial.X) -
        (Polynomial.C u + Polynomial.C v * Polynomial.X) =
        Polynomial.C (u * u - u) + Polynomial.C ((2 : ZMod 2) * (u * v)) * Polynomial.X +
          Polynomial.C (v * v) * Polynomial.X ^ 2 - Polynomial.C v * Polynomial.X := by
      simp only [map_sub, map_mul, map_ofNat]; ring
    rw [hsub, hz2 u, sub_self, map_zero, zero_add, show (2 : ZMod 2) = 0 from rfl,
      zero_mul, map_zero, zero_mul, zero_add, hz2 v]; ring
  have hcancel : aeval φ (B i0) * (Polynomial.X ^ 2 - Polynomial.X) =
      Polynomial.C v * (Polynomial.X ^ 2 - Polynomial.X) := by rw [← hlhs_sub, hB_phi]; ring
  have hX2_ne : (Polynomial.X ^ 2 - Polynomial.X : (ZMod 2)[X]) ≠ 0 := fun h0 => by
    have := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_zero, ↓reduceIte] at this
    exact absurd this (by decide)
  have hBeq : aeval φ (B i0) = Polynomial.C v := mul_right_cancel₀ hX2_ne hcancel
  have hev0 := congrArg (Polynomial.eval (0 : ZMod 2)) hBeq
  rw [Polynomial.eval_C] at hev0
  have hev_lhs : Polynomial.eval 0 (aeval φ (B i0)) =
      MvPolynomial.eval (bitPoint fun j : Fin n =>
        if h : j.1 = 0 then false else a ⟨j.1 - 1, by have := j.2; omega⟩) (B i0) := by
    change Polynomial.evalRingHom 0 (aeval φ (B i0)) = eval₂ (RingHom.id (ZMod 2)) _ (B i0)
    rw [aeval_def, MvPolynomial.hom_eval₂]
    have hhom : (Polynomial.evalRingHom (0 : ZMod 2)).comp
        (algebraMap (ZMod 2) (ZMod 2)[X]) = RingHom.id (ZMod 2) := by
      ext c; simp
    rw [hhom]
    congr 1
    funext j
    by_cases hj : j.1 = 0 <;> simp [φ, bitPoint, hj]
  rw [← hev_lhs, hev0]
  have hw_le : weight a ≤ 2 ^ (r + 1) - 2 := (Finset.card_le_univ _).trans (by simp)
  have hchoose_mod2 : ∀ w ≤ 2 ^ (r + 1) - 2,
      (Nat.choose w (2 ^ r - 1) : ZMod 2) = if w = 2 ^ r - 1 then 1 else 0 := by
    intro w hw
    have hlucas : ∀ k m : ℕ, m < 2 ^ (k + 1) - 1 →
        Nat.choose m (2 ^ k - 1) % 2 = if m = 2 ^ k - 1 then 1 else 0 := by
      intro k
      induction k with
      | zero =>
        intro m hm
        have hm0 : m = 0 := by omega
        subst hm0; simp
      | succ k ih =>
        intro m hm
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hstep := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := m)
          (k := 2 ^ (k + 1) - 1)
        have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hmod_k : (2 ^ (k + 1) - 1) % 2 = 1 := by rw [pow_succ]; omega
        have hdiv_k : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by rw [pow_succ]; omega
        rw [Nat.ModEq, hmod_k, hdiv_k] at hstep
        rw [hstep, Nat.mul_mod]
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · rw [hm0]
          have hne : m ≠ 2 ^ (k + 1) - 1 := by rw [pow_succ]; omega
          simp [hne]
        · rw [hm1, Nat.choose_self, Nat.one_mod, one_mul, Nat.mod_mod]
          have hdiv_lt : m / 2 < 2 ^ (k + 1) - 1 := by rw [pow_succ] at hm ⊢; omega
          rw [ih (m / 2) hdiv_lt]
          have hiff : m / 2 = 2 ^ k - 1 ↔ m = 2 ^ (k + 1) - 1 := by
            rw [pow_succ]; omega
          by_cases hEq : m = 2 ^ (k + 1) - 1
          · have hdiv_eq : m / 2 = 2 ^ k - 1 := hiff.2 hEq
            simp only [hdiv_eq, ↓reduceIte]
            simp only [hEq, ↓reduceIte]
          · have hdiv_ne : m / 2 ≠ 2 ^ k - 1 := mt hiff.1 hEq
            simp only [hdiv_ne, ↓reduceIte]
            simp only [hEq, ↓reduceIte]
    have hlt : w < 2 ^ (r + 1) - 1 := by
      have := Nat.one_le_two_pow (n := r); rw [pow_succ] at hw ⊢; omega
    have hmod := hlucas r w hlt
    rw [← ZMod.natCast_mod, hmod]
    split_ifs <;> simp
  dsimp only [v]
  rw [hchoose_mod2 (weight a) hw_le]
  by_cases hEq : weight a = 2 ^ r - 1
  · simp only [hEq, ↓reduceIte, exactWeight_eq_true_iff.2 hEq, bitVal_true]
  · simp only [hEq, ↓reduceIte]
    have hf : exactWeight (2 ^ r - 1) a = false := by
      cases h : exactWeight (2 ^ r - 1) a
      · rfl
      · exact absurd (exactWeight_eq_true_iff.1 h) hEq
    rw [hf, bitVal_false]

/-- **Circuit lower bound refuting literal Lemma 11 over `ZMod 2` (`paper.md:231-237`)**:
for every fixed depth `d` and polynomial size bound `size`, there exists `r : ℕ`
(`n = 2^(r + 1) - 1`) such that no tuple of `SPCircuit (ZMod 2) n`s of depth `≤ d` and size
`≤ size n` can witness the multilinearization of `e_{2^r} · e_{2^r}` modulo `xⱼ² - xⱼ`. -/
theorem lemma_11_counterexample_gf2 (d : ℕ) {size : ℕ → ℕ} (hsize : PolynomiallyBounded size) :
    ∃ r : ℕ,
      let n := 2 ^ (r + 1) - 1
      ∀ B : Fin n → SPCircuit (ZMod 2) n,
        esymm (Fin n) (ZMod 2) (2 ^ r) * esymm (Fin n) (ZMod 2) (2 ^ r) =
          ml (esymm (Fin n) (ZMod 2) (2 ^ r) * esymm (Fin n) (ZMod 2) (2 ^ r)) +
          ∑ j : Fin n, (B j).polynomial * boolAxiom j →
        (B ⟨0, by dsimp [n]; have := Nat.one_le_two_pow (n := r); rw [pow_succ]; omega⟩).depth ≤ d →
        size n < (B ⟨0, by
          dsimp [n]; have := Nat.one_le_two_pow (n := r); rw [pow_succ]; omega⟩).size := by
  classical
  let sFun : ℕ → ℕ := fun ℓ => ℓ ^ (d + 1) + 1
  let NFun : ℕ → ℕ := fun ℓ => 100 * sFun ℓ ^ 2 + 2 * sFun ℓ + 2
  let rFun : ℕ → ℕ := fun ℓ => Nat.log 2 (NFun ℓ)
  let nFun : ℕ → ℕ := fun ℓ => 2 ^ (rFun ℓ + 1) - 1
  have hn_le : ∀ ℓ, nFun ℓ ≤ 2 * NFun ℓ := fun ℓ => by
    have hpow : 2 ^ rFun ℓ ≤ NFun ℓ := Nat.pow_log_le_self 2 (by simp [NFun])
    dsimp only [nFun]
    rw [pow_succ]
    omega
  have hpoly : PolynomiallyBounded fun ℓ =>
      5 * (2 * NFun ℓ + 1) * (size (nFun ℓ) + 2 + 2 * NFun ℓ) := by
    have hN : PolynomiallyBounded NFun := by dsimp [NFun, sFun]; fun_prop
    have h1 : PolynomiallyBounded fun ℓ => 5 * (2 * NFun ℓ + 1) := by
      dsimp [NFun, sFun]; fun_prop
    have hn_pb : PolynomiallyBounded nFun :=
      polynomiallyBounded_of_le hn_le (by dsimp [NFun, sFun]; fun_prop)
    have h2 : PolynomiallyBounded fun ℓ => size (nFun ℓ) + 2 + 2 * NFun ℓ :=
      PolynomiallyBounded.add (PolynomiallyBounded.add (hsize.comp hn_pb) (by fun_prop))
        (by dsimp [NFun, sFun]; fun_prop)
    exact PolynomiallyBounded.mul h1 h2
  obtain ⟨ℓ, hlt, hℓ⟩ := (hpoly.eventually_lt_two_pow.and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨s, hs_def⟩ : ∃ s, s = sFun ℓ := ⟨_, rfl⟩
  obtain ⟨N, hN_def⟩ : ∃ N, N = NFun ℓ := ⟨_, rfl⟩
  obtain ⟨r, hr_def⟩ : ∃ r, r = rFun ℓ := ⟨_, rfl⟩
  set n := 2 ^ (r + 1) - 1 with hn_def
  have hpow_gt : N < 2 ^ (r + 1) := by
    rw [hN_def, hr_def]; exact Nat.lt_pow_succ_log_self (by norm_num) (NFun ℓ)
  have hs_pos : 1 ≤ s := by rw [hs_def]; dsimp only [sFun]; omega
  have hN_eq : N = 100 * s ^ 2 + 2 * s + 2 := by rw [hN_def, hs_def]
  have h2r_ge : 2 * s + 100 * s ^ 2 ≤ 2 ^ (r + 1) - 2 := by omega
  obtain ⟨m, hm_def⟩ : ∃ m, m = (2 ^ (r + 1) - 2) - 2 * s := ⟨_, rfl⟩
  have hm_ge : 100 * s ^ 2 ≤ m + 1 := by omega
  have h2r_even : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
  have h1_le_2r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hs_le_sq : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
  have hm_eq : m = 2 * (2 ^ r - 1 - s) := by omega
  have hdiv : (m + 1) / 2 = 2 ^ r - 1 - s := by omega
  have hm_sub : m - ((m + 1) / 2 - s) = 2 ^ r - 1 := by omega
  refine ⟨r, ?_⟩
  dsimp only
  intro B hB hBdepth
  by_contra hBsize
  have hn_pos : 0 < n := by rw [hn_def]; omega
  let i0 : Fin n := ⟨0, hn_pos⟩
  have hBs_le : (B i0).size ≤ size n := not_lt.1 hBsize
  let spec : Fin n → Bool ⊕ (Fin m × Bool) := fun i =>
    if h1 : 1 ≤ i.1 ∧ i.1 < 1 + m then .inr (⟨i.1 - 1, by omega⟩, false) else .inl false
  let D : Circuit Unbounded.extSignature m 1 :=
    (spCircuitToAC0Mod2 (B i0)).comp (literalAdapterCircuit spec)
  have hDsize : D.size ≤ (B i0).size + 2 + m := by
    simp only [D, Circuit.size_comp, size_spCircuitToAC0Mod2, literalAdapterCircuit]
    omega
  have hDdepth : D.depth ≤ d + 1 :=
    (depth_comp_le _ _).trans (Nat.add_le_add
      ((depth_spCircuitToAC0Mod2_le (B i0)).trans hBdepth)
      (depth_literalAdapterCircuit_le_one spec))
  have hDcomp : D.Computes (Unbounded.extInterpretation (modGate 2))
      (single (exactWeight (m - ((m + 1) / 2 - s)))) := by
    intro y
    funext out
    have hout : out = 0 := Subsingleton.elim out 0
    subst hout
    simp only [D, Circuit.eval_comp, single_apply]
    let a : BitString (2 ^ (r + 1) - 2) := fun j =>
      if hj : j.1 < m then y ⟨j.1, hj⟩ else false
    have hwa : weight a = weight y := by
      simp only [weight]
      refine Finset.card_bij (fun j hj => ⟨j.1, by
          have hjt := (Finset.mem_filter.1 hj).2
          by_contra hge
          simp [a, hge] at hjt⟩) ?_ ?_ ?_
      · intro j hj
        have hjt := (Finset.mem_filter.1 hj).2
        have hltm : j.1 < m := by by_contra hge; simp [a, hge] at hjt
        exact Finset.mem_filter.2 ⟨mem_univ _, by simpa [a, hltm] using hjt⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val (n := m)) h)
      · intro j hj
        refine ⟨⟨j.1, by have := j.2; omega⟩, Finset.mem_filter.2 ⟨mem_univ _, by
          simp [a, j.2, (Finset.mem_filter.1 hj).2]⟩, rfl⟩
    let pt : BitString n := fun i =>
      if h : i.1 = 0 then false else a ⟨i.1 - 1, by have := i.2; omega⟩
    have hinp : (literalAdapterCircuit spec).eval (Unbounded.extInterpretation (modGate 2)) y =
        pt := by
      funext i
      rw [eval_literalAdapterCircuit]
      by_cases hi0 : i.1 = 0
      · simp [spec, pt, hi0]
      · by_cases hltm : i.1 < 1 + m
        · have h1 : 1 ≤ i.1 ∧ i.1 < 1 + m := ⟨by omega, hltm⟩
          have h2 : i.1 - 1 < m := by omega
          simp [spec, pt, hi0, h1, a, h2]
        · have h1 : ¬ (1 ≤ i.1 ∧ i.1 < 1 + m) := by omega
          have h2 : ¬ i.1 - 1 < m := by omega
          simp [spec, pt, hi0, h1, a, h2]
    rw [hinp]
    have hbit := eval_spCircuitToAC0Mod2 (B i0) pt
    have hfor := lemma_11_gf2_forces_exactWeight r (fun j => (B j).polynomial) hB a
    have heqBit : bitVal (ZMod 2)
        ((spCircuitToAC0Mod2 (B i0)).eval (Unbounded.extInterpretation (modGate 2)) pt 0) =
        bitVal (ZMod 2) (exactWeight (m - ((m + 1) / 2 - s)) y) := by
      rw [hbit]
      change MvPolynomial.eval (bitPoint pt) (B i0).polynomial = _
      rw [hfor, hm_sub]
      congr 1
      by_cases hwy : weight y = 2 ^ r - 1
      · rw [exactWeight_eq_true_iff.2 (hwa.trans hwy), exactWeight_eq_true_iff.2 hwy]
      · have h1 : exactWeight (2 ^ r - 1) a = false := by
          cases h : exactWeight (2 ^ r - 1) a
          · rfl
          · exact absurd (hwa.symm.trans (exactWeight_eq_true_iff.1 h)) hwy
        have h2 : exactWeight (2 ^ r - 1) y = false := by
          cases h : exactWeight (2 ^ r - 1) y
          · rfl
          · exact absurd (exactWeight_eq_true_iff.1 h) hwy
        rw [h1, h2]
    cases h1 : (spCircuitToAC0Mod2 (B i0)).eval (Unbounded.extInterpretation (modGate 2)) pt 0 <;>
      cases h2 : exactWeight (m - ((m + 1) / 2 - s)) y <;>
      simp [h1, h2, bitVal] at heqBit ⊢
  have htrade := two_mul_two_pow_le_size_of_mem_rankTest hs_pos hm_ge
    (exactWeight_mem_rankTest ((m + 1) / 2 - s)) hDcomp hℓ
    (by
      have hpow : ℓ ^ D.depth ≤ ℓ ^ (d + 1) := Nat.pow_le_pow_right hℓ hDdepth
      rw [hs_def]; dsimp only [sFun]; omega)
  have hn_eq_fn : n = nFun ℓ := by rw [hn_def, hr_def]
  have hm_le_2N : m ≤ 2 * N := by
    have hle := hn_le ℓ
    rw [← hn_eq_fn, ← hN_def] at hle
    omega
  have hsz : 5 * (m + 1) * D.size ≤ 5 * (2 * N + 1) * (size n + 2 + 2 * N) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 5 (by omega)) (by omega)
  have hlt' : 5 * (2 * N + 1) * (size n + 2 + 2 * N) < 2 ^ ℓ := by
    rw [hN_def, hn_eq_fn]; exact hlt
  omega

/-- If `h : BitString m → ZMod 2` vanishes on all inputs of weight `< m - a`, then
`zeroSumMatrix a h` is diagonal with entries `h (fun j => !decide (j ∈ I))`. -/
private theorem rank_zeroSumMatrix_of_lt_zero {m a : ℕ} (ha : a ≤ m)
    {h : BitString m → ZMod 2} (hzero : ∀ y : BitString m, weight y < m - a → h y = 0) :
    (zeroSumMatrix a h).rank =
      Fintype.card {I : {I : Finset (Fin m) // #I = a} //
        h (fun j => !decide (j ∈ I.1)) ≠ 0} := by
  classical
  have hdiag : zeroSumMatrix a h =
      Matrix.diagonal (fun I : {I : Finset (Fin m) // #I = a} =>
        h (fun j => !decide (j ∈ I.1))) := by
    ext I J
    rw [zeroSumMatrix_apply, Matrix.diagonal_apply]
    by_cases hIJ : I = J
    · subst hIJ
      simp only [↓reduceIte, Finset.union_idempotent]
      let yI : BitString m := fun j => !decide (j ∈ I.1)
      have hyI_mem : yI ∈ (Finset.univ : Finset (BitString m)).filter
          (fun y => ∀ j ∈ I.1, y j = false) := by
        simp [yI]
      rw [Finset.sum_eq_single yI]
      · intro y hy hne
        have hy0 : ∀ j ∈ I.1, y j = false := (Finset.mem_filter.1 hy).2
        have hsub : (univ.filter fun j => y j = true) ⊂ (I.1)ᶜ := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun hEq => hne ?_⟩
          · simp only [Finset.mem_compl]
            intro hjI
            have h1 := (Finset.mem_filter.1 hj).2
            have h2 := hy0 j hjI
            simp_all
          · funext j
            by_cases hjI : j ∈ I.1
            · simp [yI, hjI, hy0 j hjI]
            · have hjc : j ∈ (I.1)ᶜ := Finset.mem_compl.2 hjI
              rw [← hEq] at hjc
              simp [yI, hjI, (Finset.mem_filter.1 hjc).2]
        have hcard : weight y < m - a := by
          have := Finset.card_lt_card hsub
          rw [Finset.card_compl, Fintype.card_fin, I.2] at this
          exact this
        exact hzero y hcard
      · intro hnot; exact absurd hyI_mem hnot
    · simp only [hIJ, ↓reduceIte]
      refine Finset.sum_eq_zero fun y hy => ?_
      simp only [Finset.mem_filter, mem_univ, true_and] at hy
      have hy0 : ∀ j ∈ I.1 ∪ J.1, y j = false := hy
      have hcard_union : a < #(I.1 ∪ J.1) := by
        have hne : I.1 ≠ J.1 := fun h => hIJ (Subtype.ext h)
        by_contra hle
        have hsub : I.1 ⊆ I.1 ∪ J.1 := Finset.subset_union_left
        have heqI : I.1 = I.1 ∪ J.1 := Finset.eq_of_subset_of_card_le hsub (by rw [I.2]; omega)
        have hJI : J.1 ⊆ I.1 := heqI ▸ Finset.subset_union_right
        exact hne (Finset.eq_of_subset_of_card_le hJI (by rw [I.2, J.2])).symm
      have hsub : (univ.filter fun j => y j = true) ⊆ (I.1 ∪ J.1)ᶜ := by
        intro j hj
        rw [Finset.mem_compl]
        intro hjU
        have h1 := (Finset.mem_filter.1 hj).2
        have h2 := hy0 j hjU
        simp_all
      have hwt : weight y < m - a := by
        have hle := Finset.card_le_card hsub
        rw [Finset.card_compl, Fintype.card_fin] at hle
        change weight y ≤ m - #(I.1 ∪ J.1) at hle
        have hle_m : #(I.1 ∪ J.1) ≤ m := (Finset.card_le_univ _).trans (by simp)
        have hcu := hcard_union
        omega
      exact hzero y hwt
  rw [hdiag, Matrix.rank_diagonal]

/-- Averaging lemma over `s2 = n - m` fixed-zero coordinates: if `g : BitString (2 * k) → ZMod 2`
vanishes below weight `k = m - a` and takes value `1` on at least half of the weight-`k` slice,
then some restriction fixing `2 * k - m` coordinates to `false` passes `rankTest m a`. -/
private theorem exists_embedding_mem_rankTest_of_half_slice {m a k n : ℕ}
    (hk : k = m - a) (ha : a ≤ m) (hn : n = 2 * k) (hmn : m ≤ n)
    (g : BitString n → ZMod 2)
    (hzero : ∀ x : BitString n, weight x < k → g x = 0)
    (hhalf : #{x : BitString n | weight x = k} ≤
      2 * #{x : BitString n | weight x = k ∧ g x = 1}) :
    ∃ emb : Fin m ↪ Fin n,
      (fun y : BitString m => decide (g (fun i =>
        if h : ∃ j : Fin m, emb j = i then y (Classical.choose h) else false) = 1)) ∈
      rankTest m a := by
  classical
  set s2 := n - m
  have hs2a : s2 + a = k := by omega
  have hs2n : s2 ≤ n := by omega
  -- For each `S ∈ powersetCard s2 univ`, pick an embedding `embS S : Fin m ↪ Fin n` onto `Sᶜ`.
  have hcardC : ∀ S ∈ powersetCard s2 (Finset.univ : Finset (Fin n)),
      Fintype.card {i : Fin n // i ∉ S} = m := fun S hS => by
    have hSc : #S = s2 := (Finset.mem_powersetCard.1 hS).2
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hSc]
    omega
  let embOf (S : Finset (Fin n)) (hS : S ∈ powersetCard s2 Finset.univ) : Fin m ↪ Fin n :=
    ⟨fun j => ((Fintype.equivFinOfCardEq (hcardC S hS)).symm j).1,
      fun j₁ j₂ h => (Fintype.equivFinOfCardEq (hcardC S hS)).symm.injective (Subtype.ext h)⟩
  have hemb_notMem : ∀ S (hS : S ∈ powersetCard s2 Finset.univ) (j : Fin m),
      embOf S hS j ∉ S := fun S hS j =>
    ((Fintype.equivFinOfCardEq (hcardC S hS)).symm j).2
  have hemb_range : ∀ S (hS : S ∈ powersetCard s2 Finset.univ) (i : Fin n),
      (∃ j : Fin m, embOf S hS j = i) ↔ i ∉ S := fun S hS i => by
    constructor
    · rintro ⟨j, rfl⟩; exact hemb_notMem S hS j
    · intro hi
      refine ⟨Fintype.equivFinOfCardEq (hcardC S hS) ⟨i, hi⟩, ?_⟩
      change ((Fintype.equivFinOfCardEq (hcardC S hS)).symm
        ((Fintype.equivFinOfCardEq (hcardC S hS)) ⟨i, hi⟩)).1 = i
      simp
  let extY (emb : Fin m ↪ Fin n) (y : BitString m) : BitString n := fun i =>
    if h : ∃ j : Fin m, emb j = i then y (Classical.choose h) else false
  -- Double counting lemma for any predicate `P : BitString n → Prop` on the weight-`k` slice:
  have hcount : ∀ (P : BitString n → Prop) [DecidablePred P],
      ∑ S ∈ powersetCard s2 (Finset.univ : Finset (Fin n)),
        (if hS : S ∈ powersetCard s2 Finset.univ then
          #{I : {I : Finset (Fin m) // #I = a} |
            P (extY (embOf S hS) (fun j => !decide (j ∈ I.1)))}
         else 0) =
      k.choose s2 * #{x : BitString n | weight x = k ∧ P x} := by
    intro P _
    -- Both sides count pairs `(S, x)` with `S ∈ powersetCard s2 univ`, `weight x = k`, `P x`,
    -- and `∀ i ∈ S, x i = false`.
    let pairs := ((powersetCard s2 (Finset.univ : Finset (Fin n))) ×ˢ
      ((Finset.univ : Finset (BitString n)).filter fun x => weight x = k ∧ P x)).filter
        fun p => ∀ i ∈ p.1, p.2 i = false
    have hlhs : (∑ S ∈ powersetCard s2 (Finset.univ : Finset (Fin n)),
        (if hS : S ∈ powersetCard s2 Finset.univ then
          #{I : {I : Finset (Fin m) // #I = a} |
            P (extY (embOf S hS) (fun j => !decide (j ∈ I.1)))}
         else 0)) = #pairs := by
      rw [show #pairs = ∑ S ∈ powersetCard s2 (Finset.univ : Finset (Fin n)),
          #(((Finset.univ : Finset (BitString n)).filter fun x => weight x = k ∧ P x).filter
            fun x => ∀ i ∈ S, x i = false) by
        simp only [pairs, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]]
      refine Finset.sum_congr rfl fun S hS => ?_
      simp only [hS, ↓reduceDIte]
      refine Finset.card_bij (fun I _ => extY (embOf S hS) (fun j => !decide (j ∈ I.1))) ?_ ?_ ?_
      · intro I hI
        have hPI : P (extY (embOf S hS) (fun j => !decide (j ∈ I.1))) := (Finset.mem_filter.1 hI).2
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_univ _, ?_, hPI⟩, fun i hi => ?_⟩
        · -- `weight (extY (embOf S hS) y_I) = m - a = k`.
          have hwt : weight (extY (embOf S hS) (fun j => !decide (j ∈ I.1))) = #(I.1)ᶜ := by
            simp only [weight]
            refine (Finset.card_bij (fun j _ => embOf S hS j) ?_ ?_ ?_).symm
            · intro j hj
              have hjnot : j ∉ I.1 := Finset.mem_compl.1 hj
              refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
              have hex : ∃ j', embOf S hS j' = embOf S hS j := ⟨j, rfl⟩
              have hch : Classical.choose hex = j :=
                (embOf S hS).injective (Classical.choose_spec hex)
              simp only [extY, hex, ↓reduceDIte, hch]
              simp [hjnot]
            · intro j₁ _ j₂ _ h; exact (embOf S hS).injective h
            · intro i hi
              have hit := (Finset.mem_filter.1 hi).2
              have hex : ∃ j, embOf S hS j = i := by
                by_contra hno; simp [extY, hno] at hit
              obtain ⟨j, rfl⟩ := hex
              have hex' : ∃ j', embOf S hS j' = embOf S hS j := ⟨j, rfl⟩
              have hch : Classical.choose hex' = j :=
                (embOf S hS).injective (Classical.choose_spec hex')
              simp only [extY, hex', ↓reduceDIte, hch,
                Bool.not_eq_true', decide_eq_false_iff_not] at hit
              exact ⟨j, Finset.mem_compl.2 hit, rfl⟩
          rw [hwt, Finset.card_compl, Fintype.card_fin, I.2, hk]
        · have hno : ¬ ∃ j, embOf S hS j = i := by
            rw [hemb_range S hS]; exact not_not.2 hi
          simp [extY, hno]
      · intro I₁ _ I₂ _ hEq
        apply Subtype.ext
        ext j
        have h1 := congrFun hEq (embOf S hS j)
        have hex : ∃ j', embOf S hS j' = embOf S hS j := ⟨j, rfl⟩
        have hch : Classical.choose hex = j := (embOf S hS).injective (Classical.choose_spec hex)
        simp only [extY, hex, ↓reduceDIte, hch] at h1
        simpa using h1
      · intro x hx
        obtain ⟨hx1, hxS⟩ := Finset.mem_filter.1 hx
        obtain ⟨_, hwx, hPx⟩ := Finset.mem_filter.1 hx1
        let I0 : Finset (Fin m) :=
          (Finset.univ : Finset (Fin m)).filter fun j => x (embOf S hS j) = false
        have hI0_card : #I0 = a := by
          -- Zeros of `x` split disjointly into `S` (size `s2`) and `I0.map (embOf S hS)` (size
          -- `#I0`).
          have hdisj : Disjoint S (I0.map (embOf S hS)) :=
            Finset.disjoint_left.2 fun i hiS hiM => by
            obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hiM
            exact hemb_notMem S hS j hiS
          have hunion : S ∪ I0.map (embOf S hS) =
            (Finset.univ : Finset (Fin n)).filter fun i => x i = false := by
            ext i
            simp only [Finset.mem_union, Finset.mem_map, I0, Finset.mem_filter, mem_univ, true_and]
            constructor
            · rintro (hiS | ⟨j, hj, rfl⟩); exacts [hxS i hiS, hj]
            · intro hxi
              by_cases hiS : i ∈ S
              · exact Or.inl hiS
              · obtain ⟨j, rfl⟩ := (hemb_range S hS i).2 hiS
                exact Or.inr ⟨j, hxi, rfl⟩
          have hzeros : #{i : Fin n | x i = false} = k := by
            have htot := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin n))) (fun i => x i = true)
            have hfls : (Finset.univ.filter fun i : Fin n => ¬ x i = true) =
                Finset.univ.filter fun i : Fin n => x i = false := by ext i; simp
            rw [hfls, Finset.card_univ, Fintype.card_fin] at htot
            change weight x + #{i : Fin n | x i = false} = n at htot; omega
          have hcu := congrArg Finset.card hunion
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_map,
            (Finset.mem_powersetCard.1 hS).2, hzeros] at hcu
          omega
        have hx_eq : extY (embOf S hS) (fun j => !decide (j ∈ I0)) = x := by
          funext i
          by_cases hiS : i ∈ S
          · have hno : ¬ ∃ j, embOf S hS j = i := by rw [hemb_range S hS]; exact not_not.2 hiS
            simp [extY, hno, hxS i hiS]
          · have hex : ∃ j, embOf S hS j = i := (hemb_range S hS i).2 hiS
            simp only [extY, hex, ↓reduceDIte]
            have hspec := Classical.choose_spec hex
            simp only [I0, Finset.mem_filter, mem_univ, true_and, hspec]
            cases x i <;> rfl
        exact ⟨⟨I0, hI0_card⟩, Finset.mem_filter.2 ⟨mem_univ _, hx_eq.symm ▸ hPx⟩, hx_eq⟩
    have hrhs : #pairs = k.choose s2 * #{x : BitString n | weight x = k ∧ P x} := by
      rw [show #pairs = ∑ x ∈ ((Finset.univ : Finset (BitString n)).filter fun x => weight x = k ∧
        P x),
          #((powersetCard s2 (Finset.univ : Finset (Fin n))).filter fun S => ∀ i ∈ S, x i =
            false) by
        simp only [pairs, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]]
      have hterm : ∀ x ∈ ((Finset.univ : Finset (BitString n)).filter fun x => weight x = k ∧ P x),
          #((powersetCard s2 (Finset.univ : Finset (Fin n))).filter fun S => ∀ i ∈ S, x i = false) =
          k.choose s2 := fun x hx => by
        have hwx : weight x = k := (Finset.mem_filter.1 hx).2.1
        have hfilt : (powersetCard s2 (Finset.univ : Finset (Fin n))).filter
            (fun S => ∀ i ∈ S, x i = false) =
            powersetCard s2 ((Finset.univ : Finset (Fin n)).filter fun i => x i = false) := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
          exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨fun i hi => ⟨mem_univ i, h2 i hi⟩, h1⟩,
            fun ⟨h2, h1⟩ => ⟨⟨fun i _ => mem_univ i, h1⟩, fun i hi => (h2 hi).2⟩⟩
        rw [hfilt, Finset.card_powersetCard]
        have hzeros : #{i : Fin n | x i = false} = k := by
          have htot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n))) (fun i => x i = true)
          have hfls : (Finset.univ.filter fun i : Fin n => ¬ x i = true) =
              Finset.univ.filter fun i : Fin n => x i = false := by ext i; simp
          rw [hfls, Finset.card_univ, Fintype.card_fin] at htot
          change weight x + #{i : Fin n | x i = false} = n at htot; omega
        rw [hzeros]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    exact hlhs.trans hrhs
  -- Apply `hcount` to `P := fun x => g x = 1` and to `P := fun _ => True`!
  have hc1 := hcount (fun x => g x = 1)
  have hcT := hcount (fun _ => True)
  have hsum_le : ∑ S ∈ powersetCard s2 (Finset.univ : Finset (Fin n)), m.choose a ≤
      ∑ S ∈ powersetCard s2 (Finset.univ : Finset (Fin n)),
        2 * (if hS : S ∈ powersetCard s2 Finset.univ then
          #{I : {I : Finset (Fin m) // #I = a} |
            g (extY (embOf S hS) (fun j => !decide (j ∈ I.1))) = 1}
         else 0) := by
    have hT_eq : ∑ S ∈ powersetCard s2 (Finset.univ : Finset (Fin n)), m.choose a =
        k.choose s2 * #{x : BitString n | weight x = k} := by
      have hcard_sub : Fintype.card {I : Finset (Fin m) // #I = a} = m.choose a := by
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ : Finset (Finset (Fin m))).filter (fun I => #I = a) =
            powersetCard a Finset.univ := by ext I; simp [Finset.mem_powersetCard]
        rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hlhs_eq : ∑ S ∈ powersetCard s2 (Finset.univ : Finset (Fin n)), m.choose a =
          ∑ S ∈ powersetCard s2 (Finset.univ : Finset (Fin n)),
            if hS : S ∈ powersetCard s2 Finset.univ then
              #{I : {I : Finset (Fin m) // #I = a} | True}
            else 0 :=
        Finset.sum_congr rfl fun S hS => by
          simp only [hS, ↓reduceDIte, Finset.filter_true, Finset.card_univ, hcard_sub]
      rw [hlhs_eq, hcT]
      simp
    rw [hT_eq, ← Finset.mul_sum, hc1, ← mul_assoc, mul_comm 2 (k.choose s2), mul_assoc]
    exact Nat.mul_le_mul_left _ hhalf
  have hne : (powersetCard s2 (Finset.univ : Finset (Fin n))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have := congrArg Finset.card h0
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Finset.card_empty] at this
    exact (Nat.choose_pos hs2n).ne' this
  have hexS : ∃ S ∈ powersetCard s2 (Finset.univ : Finset (Fin n)),
      m.choose a ≤ 2 * (if hS : S ∈ powersetCard s2 Finset.univ then
        #{I : {I : Finset (Fin m) // #I = a} |
          g (extY (embOf S hS) (fun j => !decide (j ∈ I.1))) = 1}
        else 0) := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hne hall
    omega
  obtain ⟨S, hS, hS_ge⟩ := hexS
  simp only [hS, ↓reduceDIte] at hS_ge
  refine ⟨embOf S hS, ?_⟩
  rw [mem_rankTest]
  let hfun : BitString m → ZMod 2 := fun y =>
    bitVal (ZMod 2) (decide (g (extY (embOf S hS) y) = 1))
  have hfun_eq : ∀ y, hfun y = g (extY (embOf S hS) y) := fun y => by
    simp only [hfun]
    rcases zmod2_cases (g (extY (embOf S hS) y)) with hg | hg <;> simp [hg, bitVal]
  have hfun_zero : ∀ y : BitString m, weight y < m - a → hfun y = 0 := fun y hy => by
    rw [hfun_eq]
    refine hzero _ ?_
    have hwt : weight (extY (embOf S hS) y) = weight y := by
      simp only [weight]
      refine (Finset.card_bij (fun j _ => embOf S hS j) ?_ ?_ ?_).symm
      · intro j hj
        refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
        have hex : ∃ j', embOf S hS j' = embOf S hS j := ⟨j, rfl⟩
        have hch : Classical.choose hex = j := (embOf S hS).injective (Classical.choose_spec hex)
        simp only [extY, hex, ↓reduceDIte, hch]
        exact (Finset.mem_filter.1 hj).2
      · intro j₁ _ j₂ _ h; exact (embOf S hS).injective h
      · intro i hi
        have hit := (Finset.mem_filter.1 hi).2
        have hex : ∃ j, embOf S hS j = i := by by_contra hno; simp [extY, hno] at hit
        obtain ⟨j, rfl⟩ := hex
        have hex' : ∃ j', embOf S hS j' = embOf S hS j := ⟨j, rfl⟩
        have hch : Classical.choose hex' = j :=
          (embOf S hS).injective (Classical.choose_spec hex')
        simp only [extY, hex', ↓reduceDIte, hch] at hit
        exact ⟨j, Finset.mem_filter.2 ⟨mem_univ _, hit⟩, rfl⟩
    rw [hwt, hk]; exact hy
  have hrank := rank_zeroSumMatrix_of_lt_zero ha hfun_zero
  change m.choose a ≤ 2 * (zeroSumMatrix a hfun).rank
  rw [hrank, Fintype.card_subtype]
  have hcard_eq : #{I : {I : Finset (Fin m) // #I = a} |
      hfun (fun j => !decide (j ∈ I.1)) ≠ 0} =
      #{I : {I : Finset (Fin m) // #I = a} |
        g (extY (embOf S hS) (fun j => !decide (j ∈ I.1))) = 1} := by
    congr 1; ext I
    simp only [Finset.mem_filter, mem_univ, true_and, hfun_eq]
    rcases zmod2_cases (g (extY (embOf S hS) (fun j => !decide (j ∈ I.1)))) with hg | hg <;>
      simp [hg]
  rw [hcard_eq]
  exact hS_ge

/-- **Counterexample to literal Theorem 10 over `ZMod 2` (`paper.md:188`)**:
for every fixed depth `d` (in particular `d = 8`) and every polynomial size bound `size`, there
exists `n : ℕ` and two multilinear symmetric polynomials `f₁, f₂ ∈ (ZMod 2)[x₁, …, xₙ]` with no
common Boolean solution such that no `SPCircuit (ZMod 2) (n + 2 + n)` of depth `≤ d` and size
`≤ size n` is an `IPS_{LIN}` refutation of `![f₁, f₂]` (confirming `|F| > n` is necessary). -/
theorem theorem_10_counterexample_gf2 (d : ℕ) {size : ℕ → ℕ} (hsize : PolynomiallyBounded size) :
    ∃ (n : ℕ) (f : Fin 2 → MvPolynomial (Fin n) (ZMod 2)),
      (∀ i, IsMultilinear (f i)) ∧
      (∀ i, (f i).IsSymmetric) ∧
      HasNoBoolSolution f ∧
      ∀ C : SPCircuit (ZMod 2) (n + 2 + n),
        IsIPSLinRefutation f C.polynomial →
        C.depth ≤ d →
        size n < C.size := by
  classical
  have hpoly : PolynomiallyBounded fun ℓ : ℕ =>
      5 * (100 * (ℓ ^ (d + 2) + 1) ^ 2 + 1) *
        (size (2 * (100 * (ℓ ^ (d + 2) + 1) ^ 2 - sliceLevel (100 * (ℓ ^ (d + 2) + 1) ^ 2))) +
          100 * (ℓ ^ (d + 2) + 1) ^ 2 + 4) := by
    have h1 : PolynomiallyBounded fun ℓ : ℕ => 5 * (100 * (ℓ ^ (d + 2) + 1) ^ 2 + 1) := by fun_prop
    have harg : PolynomiallyBounded fun ℓ : ℕ =>
        2 * (100 * (ℓ ^ (d + 2) + 1) ^ 2 - sliceLevel (100 * (ℓ ^ (d + 2) + 1) ^ 2)) :=
      polynomiallyBounded_of_le (g := fun ℓ => 2 * (100 * (ℓ ^ (d + 2) + 1) ^ 2))
        (fun ℓ => Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) (by fun_prop)
    have h2 : PolynomiallyBounded fun ℓ : ℕ =>
        size (2 * (100 * (ℓ ^ (d + 2) + 1) ^ 2 - sliceLevel (100 * (ℓ ^ (d + 2) + 1) ^ 2))) +
          100 * (ℓ ^ (d + 2) + 1) ^ 2 + 4 :=
      PolynomiallyBounded.add (PolynomiallyBounded.add (hsize.comp harg) (by fun_prop))
        (by fun_prop)
    exact PolynomiallyBounded.mul h1 h2
  obtain ⟨ℓ, hlt, hℓ⟩ := (hpoly.eventually_lt_two_pow.and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨m, hm_def⟩ : ∃ m, m = 100 * (ℓ ^ (d + 2) + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨a, ha_def⟩ : ∃ a, a = sliceLevel m := ⟨_, rfl⟩
  obtain ⟨k, hk_def⟩ : ∃ k, k = m - a := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n, n = 2 * k := ⟨_, rfl⟩
  have hm_even : m % 2 = 0 := by rw [hm_def]; omega
  have ha_le : a ≤ m / 2 := by
    rw [ha_def, sliceLevel_eq]
    have : (m + 1) / 2 = m / 2 := by omega
    omega
  have ha_le_m : a ≤ m := by omega
  have hmn : m ≤ n := by omega
  let g₁ : (Fin n → Bool) → ZMod 2 := fun x => if k ≤ weight x then 1 else 0
  let g₂ : (Fin n → Bool) → ZMod 2 := fun x => if weight x ≤ k then 1 else 0
  let f : Fin 2 → MvPolynomial (Fin n) (ZMod 2) :=
    ![multilinearExtension g₁, multilinearExtension g₂]
  have hf_ml : ∀ i : Fin 2, IsMultilinear (f i) := fun i => by
    fin_cases i <;>
      exact (isMultilinear_iff_mem_restrictDegree _).2 (multilinearExtension_mem_restrictDegree _)
  have hf_sym : ∀ i : Fin 2, (f i).IsSymmetric := fun i π => by
    have hweight_comp : ∀ x : Fin n → Bool, weight (x ∘ π) = weight x := fun x => by
      simp only [weight]
      refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hj).2⟩
      · intro j₁ _ j₂ _ h; exact π.injective h
      · intro j hj; exact ⟨π.symm j, Finset.mem_filter.2 ⟨mem_univ _, by
          simpa using (Finset.mem_filter.1 hj).2⟩, by simp⟩
    fin_cases i
    · change rename π (multilinearExtension g₁) = multilinearExtension g₁
      rw [rename_multilinearExtension]
      congr 1; funext x; simp [g₁, hweight_comp x]
    · change rename π (multilinearExtension g₂) = multilinearExtension g₂
      rw [rename_multilinearExtension]
      congr 1; funext x; simp [g₂, hweight_comp x]
  have hf_no : HasNoBoolSolution f := fun x => by
    by_cases hkx : k ≤ weight x
    · exact ⟨0, by simp [f, eval_multilinearExtension, g₁, hkx]⟩
    · exact ⟨1, by simp [f, eval_multilinearExtension, g₂, (by omega : weight x ≤ k)]⟩
  refine ⟨n, f, hf_ml, hf_sym, hf_no, fun C hIPS hCdepth => ?_⟩
  by_contra hCsize
  have hCs_le : C.size ≤ size n := not_lt.1 hCsize
  let C_bool := spCircuitToAC0Mod2 C
  have hCb_size : C_bool.size = C.size := size_spCircuitToAC0Mod2 C
  have hCb_depth : C_bool.depth ≤ d := (depth_spCircuitToAC0Mod2_le C).trans hCdepth
  obtain ⟨A, B, hCform, hcert⟩ := hIPS.exists_linear_certificate
  let evalA0 (x : BitString n) : ZMod 2 := MvPolynomial.eval (bitPoint x) (A 0)
  let evalA1 (x : BitString n) : ZMod 2 := MvPolynomial.eval (bitPoint x) (A 1)
  have hA_ident : ∀ x : BitString n, evalA0 x * g₁ x + evalA1 x * g₂ x = 1 := fun x => by
    have h := congrArg (MvPolynomial.eval (bitPoint x)) hcert
    rw [map_add, map_one, map_sum, map_sum, Fin.sum_univ_two] at h
    have hB0 : ∑ j : Fin n, MvPolynomial.eval (bitPoint x) (B j * boolAxiom j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [map_mul, eval_boolAxiom, mul_zero]
    rw [hB0, add_zero] at h
    simpa [evalA0, evalA1, f, eval_multilinearExtension] using h
  have hA1_lt : ∀ x : BitString n, weight x < k → evalA1 x = 1 := fun x hx => by
    have h := hA_ident x
    have h1 : ¬ k ≤ weight x := by omega
    have h2 : weight x ≤ k := by omega
    simp only [g₁, g₂, h1, h2, ↓reduceIte, mul_zero, zero_add, mul_one] at h
    exact h
  have hA0_gt : ∀ x : BitString n, k < weight x → evalA0 x = 1 := fun x hx => by
    have h := hA_ident x
    have h1 : k ≤ weight x := by omega
    have h2 : ¬ weight x ≤ k := by omega
    simp only [g₁, g₂, h1, h2, ↓reduceIte, mul_zero, add_zero, mul_one] at h
    exact h
  have hA_eq : ∀ x : BitString n, weight x = k → evalA0 x + evalA1 x = 1 := fun x hx => by
    have h := hA_ident x
    simp only [g₁, g₂, hx, le_refl, ↓reduceIte, mul_one] at h
    exact h
  -- Evaluating `C` at `(x, δ_{pickY}, 0)` recovers `eval (bitPoint x) (A pickY)`.
  have hC_eval_A : ∀ (x : BitString n) (pickY : Fin 2),
      MvPolynomial.eval (bitPoint fun v : Fin (n + 2 + n) =>
        if h1 : v.1 < n then x ⟨v.1, h1⟩
        else if h2 : v.1 < n + 2 then decide ((⟨v.1 - n, by omega⟩ : Fin 2) = pickY)
        else false) C.polynomial = MvPolynomial.eval (bitPoint x) (A pickY) := by
    intro x pickY
    let w : BitString (n + 2 + n) := fun v =>
      if h1 : v.1 < n then x ⟨v.1, h1⟩
      else if h2 : v.1 < n + 2 then decide ((⟨v.1 - n, by omega⟩ : Fin 2) = pickY)
      else false
    change MvPolynomial.eval (bitPoint w) C.polynomial = _
    rw [hCform, map_add, map_sum, map_sum]
    have hBz : ∑ j : Fin n, MvPolynomial.eval (bitPoint w)
        (rename (xVar n 2) (B j) * X (zVar n 2 j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [map_mul, eval_X]
        have h1 : ¬ (zVar n 2 j).1 < n := by rw [zVar_val]; omega
        have h2 : ¬ (zVar n 2 j).1 < n + 2 := by rw [zVar_val]; omega
        have hwf : w (zVar n 2 j) = false := by simp only [w, h1, h2, ↓reduceDIte]
        simp [bitPoint, hwf]
    rw [hBz, add_zero]
    rw [Finset.sum_eq_single pickY]
    · rw [map_mul, eval_X]
      have h1 : ¬ (yVar n 2 pickY).1 < n := by rw [yVar_val]; omega
      have h2 : (yVar n 2 pickY).1 < n + 2 := by rw [yVar_val]; have := pickY.2; omega
      have hwt : w (yVar n 2 pickY) = true := by
        simp only [w, h1, h2, ↓reduceDIte, decide_eq_true_eq]
        apply Fin.ext; dsimp; rw [yVar_val]; omega
      rw [bitPoint, hwt, bitVal_true, mul_one, eval_rename]
      exact congrArg (fun g => MvPolynomial.eval g (A pickY))
        (funext fun i => by
          have hlt : (xVar n 2 i).1 < n := by rw [xVar_val]; exact i.2
          change bitVal (ZMod 2) (w (xVar n 2 i)) = bitVal (ZMod 2) (x i)
          simp only [w, hlt, ↓reduceDIte]
          exact congrArg (fun k => bitVal (ZMod 2) (x k)) (Fin.ext (xVar_val n 2 i)))
    · intro i _ hne
      rw [map_mul, eval_X]
      have h1 : ¬ (yVar n 2 i).1 < n := by rw [yVar_val]; omega
      have h2 : (yVar n 2 i).1 < n + 2 := by rw [yVar_val]; have := i.2; omega
      have hwf : w (yVar n 2 i) = false := by
        simp only [w, h1, h2, ↓reduceDIte, decide_eq_false_iff_not]
        intro hEq
        have hval : (yVar n 2 i).1 - n = pickY.1 := congrArg Fin.val hEq
        rw [yVar_val, Nat.add_sub_cancel_left] at hval
        exact hne (Fin.ext hval)
      rw [bitPoint, hwf, bitVal_false, mul_zero]
    · intro hnot; exact absurd (mem_univ pickY) hnot
  -- Helper: compile restricted `1 + A_{pickY}` into an `AC⁰[2]` circuit of size `≤ C.size + m + 3`
  -- and depth `≤ d + 2`.
  have hcompile_restrict : ∀ (emb : Fin m ↪ Fin n) (valOut flip : Bool) (pickY : Fin 2),
      ∃ D : Circuit Unbounded.extSignature m 1,
        D.size ≤ C.size + m + 3 ∧ D.depth ≤ d + 2 ∧
        D.Computes (Unbounded.extInterpretation (modGate 2))
          (single fun y : BitString m => decide ((1 : ZMod 2) +
            MvPolynomial.eval (bitPoint fun i : Fin n =>
            if h : ∃ j : Fin m, emb j = i then
              if flip then !(y (Classical.choose h)) else y (Classical.choose h)
            else valOut) (A pickY) = 1)) := by
    intro emb valOut flip pickY
    let spec : Fin (n + 2 + n) → Bool ⊕ (Fin m × Bool) := fun v =>
      if h1 : v.1 < n then
        if h2 : ∃ j : Fin m, emb j = ⟨v.1, h1⟩ then .inr (Classical.choose h2, flip)
        else .inl valOut
      else if h2 : v.1 < n + 2 then
        .inl (decide ((⟨v.1 - n, by omega⟩ : Fin 2) = pickY))
      else .inl false
    let D := (optNegCircuit true).comp (C_bool.comp (literalAdapterCircuit spec))
    refine ⟨D, ?_, ?_, fun y => ?_⟩
    · simp only [D, Circuit.size_comp, hCb_size, literalAdapterCircuit]
      have := size_optNegCircuit_le true
      omega
    · have hD_eq : D = (optNegCircuit true).comp (C_bool.comp (literalAdapterCircuit spec)) := rfl
      have h1 := depth_comp_le (optNegCircuit true) (C_bool.comp (literalAdapterCircuit spec))
      have h2 := depth_comp_le C_bool (literalAdapterCircuit spec)
      have h3 := depth_optNegCircuit_le true
      have h4 := depth_literalAdapterCircuit_le_one spec
      rw [hD_eq]
      omega
    · funext out
      have hout : out = 0 := Subsingleton.elim out 0
      subst hout
      simp only [D, Circuit.eval_comp, eval_optNegCircuit, ↓reduceIte, single_apply]
      let x' : BitString n := fun i =>
        if h : ∃ j : Fin m, emb j = i then
          if flip then !(y (Classical.choose h)) else y (Classical.choose h)
        else valOut
      have hprep : (literalAdapterCircuit spec).eval (Unbounded.extInterpretation (modGate 2)) y =
          fun v : Fin (n + 2 + n) =>
            if h1 : v.1 < n then x' ⟨v.1, h1⟩
            else if h2 : v.1 < n + 2 then decide ((⟨v.1 - n, by omega⟩ : Fin 2) = pickY)
            else false := by
        funext v
        rw [eval_literalAdapterCircuit]
        by_cases h1 : v.1 < n
        · by_cases h2 : ∃ j : Fin m, emb j = ⟨v.1, h1⟩
          · simp only [spec, h1, h2, ↓reduceDIte, x']
          · simp only [spec, h1, h2, ↓reduceDIte, x']
        · by_cases h2 : v.1 < n + 2 <;> simp [spec, h1, h2]
      rw [hprep]
      have hbit := eval_spCircuitToAC0Mod2 C (fun v : Fin (n + 2 + n) =>
        if h1 : v.1 < n then x' ⟨v.1, h1⟩
        else if h2 : v.1 < n + 2 then decide ((⟨v.1 - n, by omega⟩ : Fin 2) = pickY)
        else false)
      rw [hC_eval_A x' pickY] at hbit
      change (!(C_bool.eval (Unbounded.extInterpretation (modGate 2)) _ 0)) =
        decide ((1 : ZMod 2) + MvPolynomial.eval (bitPoint x') (A pickY) = 1)
      rw [← hbit]
      cases C_bool.eval (Unbounded.extInterpretation (modGate 2)) _ 0 <;> decide
  have hwnot : ∀ x : BitString n, weight (fun i => !(x i)) = n - weight x := fun x => by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => x i = true)
    have hfls : (Finset.univ.filter fun i : Fin n => ¬ x i = true) =
        Finset.univ.filter fun i : Fin n => !(x i) = true := by ext i; simp
    rw [hfls, Finset.card_univ, Fintype.card_fin] at htot
    change weight x + weight (fun i => !(x i)) = n at htot; omega
  let sliceN := (Finset.univ : Finset (BitString n)).filter (fun x => weight x = k)
  have hslice_sum : #{x ∈ sliceN | evalA0 x = 1} + #{x ∈ sliceN | evalA1 x = 1} = #sliceN := by
    have hcompl : ∀ x ∈ sliceN, (evalA1 x = 1 ↔ evalA0 x ≠ 1) := fun x hx => by
      have h := hA_eq x (Finset.mem_filter.1 hx).2
      rcases zmod2_cases (evalA0 x) with h0 | h0 <;>
        rcases zmod2_cases (evalA1 x) with h1 | h1 <;>
        rw [h0, h1] at h ⊢ <;> revert h <;> decide
    have hfilt : sliceN.filter (fun x => evalA1 x = 1) = sliceN.filter (fun x => ¬ evalA0 x = 1) :=
      Finset.filter_congr hcompl
    rw [hfilt, Finset.card_filter_add_card_filter_not]
  have hcase : #sliceN ≤ 2 * #{x : BitString n | weight x = k ∧ (1 : ZMod 2) + evalA1 x = 1} ∨
      #sliceN ≤ 2 * #{x : BitString n | weight x = k ∧
        (1 : ZMod 2) + evalA0 (fun i => !(x i)) = 1} := by
    have h1_eq : #{x : BitString n | weight x = k ∧ (1 : ZMod 2) + evalA1 x = 1} =
        #{x ∈ sliceN | evalA0 x = 1} := by
      rw [Finset.filter_filter]; congr 1; ext x
      simp only [Finset.mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hwx, h1⟩ => ⟨hwx, (zmod2_iff_of_add_eq_one (hA_eq x hwx)).1 h1⟩,
        fun ⟨hwx, h0⟩ => ⟨hwx, (zmod2_iff_of_add_eq_one (hA_eq x hwx)).2 h0⟩⟩
    have h2_eq : #{x : BitString n | weight x = k ∧ (1 : ZMod 2) + evalA0 (fun i => !(x i)) = 1} =
        #{x ∈ sliceN | evalA1 x = 1} := by
      rw [Finset.filter_filter]
      refine Finset.card_bij (fun x _ => fun i => !(x i)) (fun x hx => ?_)
        (fun _ _ _ _ hEq => funext fun i => by simpa using congrFun hEq i) (fun x hx => ?_)
      · obtain ⟨_, hwx, h1⟩ := Finset.mem_filter.1 hx
        have h := hA_eq (fun i => !(x i)) (by rw [hwnot]; omega); rw [add_comm] at h
        exact Finset.mem_filter.2 ⟨mem_univ _, by rw [hwnot]; omega,
          (zmod2_iff_of_add_eq_one h).1 h1⟩
      · obtain ⟨_, hwx, h1⟩ := Finset.mem_filter.1 hx
        refine ⟨fun i => !(x i), Finset.mem_filter.2 ⟨mem_univ _, by rw [hwnot]; omega, ?_⟩,
          funext fun i => by simp⟩
        have h := hA_eq x hwx; rw [add_comm] at h
        simpa [Bool.not_not] using (zmod2_iff_of_add_eq_one h).2 h1
    rw [h1_eq, h2_eq]; omega
  have hcontra : ∃ (f_res : BooleanFunction m) (D : Circuit Unbounded.extSignature m 1),
      f_res ∈ rankTest m a ∧ D.size ≤ C.size + m + 3 ∧ D.depth ≤ d + 2 ∧
      D.Computes (Unbounded.extInterpretation (modGate 2)) (single f_res) := by
    rcases hcase with h1 | h2
    · have hzero1 : ∀ x : BitString n, weight x < k → (1 : ZMod 2) + evalA1 x = 0 := fun x hx => by
        rw [hA1_lt x hx]; decide
      obtain ⟨emb, hemb⟩ := exists_embedding_mem_rankTest_of_half_slice hk_def ha_le_m hn_def hmn
        (fun x => (1 : ZMod 2) + evalA1 x) hzero1 h1
      obtain ⟨D, hDs, hDd, hDc⟩ := hcompile_restrict emb false false 1
      refine ⟨_, D, hemb, hDs, hDd, ?_⟩
      simpa [evalA1] using hDc
    · have hzero2 : ∀ x : BitString n, weight x < k →
          (1 : ZMod 2) + evalA0 (fun i => !(x i)) = 0 := fun x hx => by
        rw [hA0_gt _ (by rw [hwnot]; omega)]; decide
      obtain ⟨emb, hemb⟩ := exists_embedding_mem_rankTest_of_half_slice hk_def ha_le_m hn_def hmn
        (fun x => (1 : ZMod 2) + evalA0 (fun i => !(x i))) hzero2 h2
      obtain ⟨D, hDs, hDd, hDc⟩ := hcompile_restrict emb true true 0
      refine ⟨_, D, hemb, hDs, hDd, ?_⟩
      have heq_fn : (fun y : BitString m => decide ((1 : ZMod 2) +
        MvPolynomial.eval (bitPoint fun i : Fin n =>
            if h : ∃ j : Fin m, emb j = i then !(y (Classical.choose h)) else true) (A 0) = 1)) =
          (fun y : BitString m => decide ((1 : ZMod 2) + evalA0 (fun i =>
            !(if h : ∃ j : Fin m, emb j = i then y (Classical.choose h) else false)) = 1)) := by
        funext y
        exact congrArg (fun g => decide ((1 : ZMod 2) + MvPolynomial.eval g (A 0) = 1))
          (funext fun i => by simp only [bitPoint]; split_ifs <;> rfl)
      simpa only [↓reduceIte, heq_fn] using hDc
  obtain ⟨f_res, D, hf_rank, hDs, hDd, hDc⟩ := hcontra
  rw [ha_def] at hf_rank
  have htrade := two_mul_two_pow_le_size_of_mem_rankTest_sliceLevel (d := d + 2) hℓ
    (by rw [hm_def]; omega) hf_rank hDc hDd
  have hsz : 5 * (m + 1) * D.size ≤ 5 * (m + 1) * (size n + m + 4) :=
    Nat.mul_le_mul_left _ (by omega)
  have hlt' : 5 * (m + 1) * (size n + m + 4) < 2 ^ ℓ := by
    rw [hn_def, hk_def, ha_def, hm_def]; exact hlt
  omega

end Papers.lipics_icalp_2025_22
