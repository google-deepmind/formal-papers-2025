module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Morimae, Yuki Shirakawa, Takashi
   Yamakawa, "From Worst-Case Hardness of $\mathsf{NP}$ to Quantum Cryptography via Quantum
   Indistinguishability Obfuscation", arXiv:2506.19542, https://arxiv.org/abs/2506.19542, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.143. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Papers.arxiv_2506_19542.QPTCombinators

/-!
# Canonical Boolean Circuit Constructions

This module provides polynomial-time constructible classical De Morgan circuits
(`Circuit Boolean.signature n 1`) used for quantum indistinguishability obfuscation:

## Main definitions

* `padCircuit`: pads any Boolean circuit with dummy constant gates to reach a target size.
* `sMin`: minimum canonical circuit size `2 * m + 2` for `m`-bit point and zero functions.
* `zeroCircuit`: canonical size-`s` circuit `Z_{m, s}` computing the constant-`false` function.
* `pointCircuit`: canonical size-`s` circuit `P_{k, s}` computing the point function at `k`.
* `toNatBE`, `natToBitsBE`: big-endian binary conversion between `List Bool` and `ℕ`.
* `lexLtCircuit`, `muxCircuit`, `hybridCircuit`: threshold hybrid circuit `H_t` interpolating
  between `C₀` and `C₁`.

## Main results

* `computableInPolyTime_padCircuit`, `computableInPolyTime_zeroCircuit`,
  `computableInPolyTime_pointCircuit`: classical poly-time constructibility of padded, zero, and
  point circuits.
* `computableInPolyTime_natToBitsBE`, `computableInPolyTime_hybridCode`, `eval_hybridCircuit`,
  `size_hybridCircuit`: uniform-size hybrid circuits for the iO-to-single-point-diO reduction.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-! ### Helper Constructors for Small Encoded Lists -/

/-- Transport `ComputableInPolyTime` across pointwise function equality. -/
theorem poly_congr {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, f a = g a) :
    ComputableInPolyTime g encIn encOut := by
  rwa [show g = f from funext fun a => (h a).symm]

private theorem poly_sing {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encIn encA) :
    ComputableInPolyTime (fun a => [f a]) encIn (encList encA) :=
  ComputableInPolyTime.cons' hf (.const [])

private theorem poly_pairList {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encA)
    (hg : ComputableInPolyTime g encIn encA) :
    ComputableInPolyTime (fun a => [f a, g a]) encIn (encList encA) :=
  ComputableInPolyTime.cons' hf (poly_sing hg)

private theorem poly_quadList {α β : Type} {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {f₁ f₂ f₃ f₄ : α → β}
    (h₁ : ComputableInPolyTime f₁ encIn encA) (h₂ : ComputableInPolyTime f₂ encIn encA)
    (h₃ : ComputableInPolyTime f₃ encIn encA) (h₄ : ComputableInPolyTime f₄ encIn encA) :
    ComputableInPolyTime (fun a => [f₁ a, f₂ a, f₃ a, f₄ a]) encIn (encList encA) :=
  ComputableInPolyTime.cons' h₁ (ComputableInPolyTime.cons' h₂ (poly_pairList h₃ h₄))

/-! ### Boolean Gate Evaluation Lemmas -/

/-- Evaluation of a constant gate under `Boolean.interpretation`. -/
theorem boolean_interpretation_const (b : Bool)
    (x : Fin (Boolean.signature.Arity (.const b)) → Bool) :
    Boolean.interpretation (.const b) x = b := rfl

/-- Evaluation of a NOT gate under `Boolean.interpretation`. -/
theorem boolean_interpretation_not (x : Fin (Boolean.signature.Arity .not) → Bool) :
    Boolean.interpretation .not x = !x 0 := rfl

/-- Evaluation of an AND gate under `Boolean.interpretation`. -/
theorem boolean_interpretation_and (x : Fin (Boolean.signature.Arity .and) → Bool) :
    Boolean.interpretation .and x = (x 0 && x 1) := rfl

/-- Evaluation of an OR gate under `Boolean.interpretation`. -/
theorem boolean_interpretation_or (x : Fin (Boolean.signature.Arity .or) → Bool) :
    Boolean.interpretation .or x = (x 0 || x 1) := rfl

/-- Arity of a constant gate in `Boolean.signature`. -/
theorem boolean_arity_const (b : Bool) : Boolean.signature.Arity (.const b) = 0 := rfl

/-- Arity of a NOT gate in `Boolean.signature`. -/
theorem boolean_arity_not : Boolean.signature.Arity .not = 1 := rfl

/-- Arity of an AND gate in `Boolean.signature`. -/
theorem boolean_arity_and : Boolean.signature.Arity .and = 2 := rfl

/-- Arity of an OR gate in `Boolean.signature`. -/
theorem boolean_arity_or : Boolean.signature.Arity .or = 2 := rfl

/-! ### Circuit Padding -/

/-- Append `d` dummy `(Op.const false)` gates to a De Morgan program. -/
def padProgram {n : ℕ} : {k : ℕ} → Program Boolean.signature n k → (d : ℕ) →
    Program Boolean.signature n (k + d)
  | _, p, 0 => p
  | _, p, d + 1 => (padProgram p d).gate ⟨Op.const false, fun a => Fin.elim0 a⟩

private theorem code_padProgram {n k : ℕ} (p : Program Boolean.signature n k) (d : ℕ) :
    (padProgram p d).code = p.code ++ List.replicate d (Op.const false, []) := by
  induction d with
  | zero => simp [padProgram]
  | succ d ih =>
    simp only [padProgram, Program.code_gate, ih, List.replicate_succ', List.append_assoc]
    rfl

private def wireAddRight {n k : ℕ} (d : ℕ) : Wire n k → Wire n (k + d)
  | .input i => .input i
  | .gate g => .gate (Fin.castAdd d g)

private theorem toNat_wireAddRight {n k : ℕ} (d : ℕ) (w : Wire n k) :
    (wireAddRight d w).toNat = w.toNat := by
  cases w <;> rfl

private theorem trace_padProgram_wireAddRight {n k : ℕ} (p : Program Boolean.signature n k)
    (d : ℕ) (x : BitString n) (w : Wire n k) :
    (padProgram p d).trace Boolean.interpretation x (wireAddRight d w) =
      p.trace Boolean.interpretation x w := by
  induction d with
  | zero =>
    cases w <;> rfl
  | succ d ih =>
    cases w with
    | input i => rfl
    | gate g =>
      dsimp only [Program.trace, Wire.elim, padProgram, wireAddRight] at ih ⊢
      have hcast : (Fin.castAdd (d + 1) g : Fin (k + d + 1)) = (Fin.castAdd d g).castSucc := rfl
      rw [hcast, Program.eval_gate_castSucc]
      exact ih

/-- Pad a De Morgan circuit with dummy constant gates so its size is `max c.size target`. -/
def padCircuit {n m : ℕ} (c : Circuit Boolean.signature n m) (target : ℕ) :
    Circuit Boolean.signature n m where
  size := c.size + (target - c.size)
  program := padProgram c.program (target - c.size)
  outputs j := wireAddRight (target - c.size) (c.outputs j)

/-- The size of `padCircuit c target` is `max c.size target`. -/
theorem size_padCircuit {n m : ℕ} (c : Circuit Boolean.signature n m) (target : ℕ) :
    (padCircuit c target).size = max c.size target := by
  dsimp [padCircuit]; omega

/-- When `c.size ≤ target`, `padCircuit c target` has exact size `target`. -/
theorem size_padCircuit_of_le {n m : ℕ} (c : Circuit Boolean.signature n m) {target : ℕ}
    (h : c.size ≤ target) : (padCircuit c target).size = target := by
  rw [size_padCircuit]; omega

/-- Padding a circuit preserves its evaluation on every input. -/
theorem eval_padCircuit {n m : ℕ} (c : Circuit Boolean.signature n m) (target : ℕ)
    (x : BitString n) :
    (padCircuit c target).eval Boolean.interpretation x = c.eval Boolean.interpretation x := by
  funext j
  exact trace_padProgram_wireAddRight c.program (target - c.size) x (c.outputs j)

/-- The raw gate-list code of `padCircuit c target`. -/
theorem code_padCircuit {n m : ℕ} (c : Circuit Boolean.signature n m) (target : ℕ) :
    (padCircuit c target).code =
      (c.code.1 ++ List.replicate (target - c.size) (Op.const false, []), c.code.2) := by
  apply Prod.ext
  · exact code_padProgram c.program (target - c.size)
  · simp only [Circuit.code, padCircuit]
    congr 1 with j
    exact toNat_wireAddRight (target - c.size) (c.outputs j)

/-- Padding a single-output circuit to a unary target size is polynomial-time computable. -/
theorem computableInPolyTime_padCircuit {α : Type} {encIn : α ↪ List Bool}
    {c : α → Σ n, Circuit Boolean.signature n 1} {target : α → ℕ}
    (hc : ComputableInPolyTime c encIn (Boolean.encCircuit 1))
    (htarget : ComputableInPolyTime target encIn encUnary) :
    ComputableInPolyTime (fun a => (⟨(c a).1, padCircuit (c a).2 (target a)⟩ :
      Σ n, Circuit Boolean.signature n 1)) encIn (Boolean.encCircuit 1) := by
  have hparts : ComputableInPolyTime (fun a => ((c a).1, (c a).2.code)) encIn
      (encPair encUnary Boolean.encCode) :=
    (Boolean.computableInPolyTime_arity_code 1).comp hc
  have hn : ComputableInPolyTime (fun a => (c a).1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary Boolean.encCode).comp hparts
  have hcode : ComputableInPolyTime (fun a => (c a).2.code) encIn Boolean.encCode :=
    (ComputableInPolyTime.snd encUnary Boolean.encCode).comp hparts
  have hgates : ComputableInPolyTime (fun a => (c a).2.code.1) encIn (encList Boolean.encGate) :=
    (ComputableInPolyTime.fst (encList Boolean.encGate) (encList encNat)).comp hcode
  have houts : ComputableInPolyTime (fun a => (c a).2.code.2) encIn (encList encNat) :=
    (ComputableInPolyTime.snd (encList Boolean.encGate) (encList encNat)).comp hcode
  have hsize : ComputableInPolyTime (fun a => (c a).2.size) encIn encUnary := by
    have hlen : ComputableInPolyTime (fun a => (c a).2.code.1.length) encIn encUnary :=
      (ComputableInPolyTime.length Boolean.encGate).comp hgates
    exact poly_congr hlen (fun a => Circuit.length_code_fst (c a).2)
  have hdiff : ComputableInPolyTime (fun a => target a - (c a).2.size) encIn encUnary :=
    htarget.unary_sub' hsize
  have hrep : ComputableInPolyTime
      (fun a => List.replicate (target a - (c a).2.size) (Op.const false, ([] : List ℕ)))
      encIn (encList Boolean.encGate) :=
    ComputableInPolyTime.replicate hdiff (.const (Op.const false, []))
  have hgates' : ComputableInPolyTime
      (fun a => (c a).2.code.1 ++
        List.replicate (target a - (c a).2.size) (Op.const false, ([] : List ℕ)))
      encIn (encList Boolean.encGate) :=
    (ComputableInPolyTime.listAppend Boolean.encGate).comp (hgates.prod hrep)
  have hcode' : ComputableInPolyTime (fun a => (padCircuit (c a).2 (target a)).code)
      encIn Boolean.encCode :=
    poly_congr (hgates'.prod houts) (fun a => (code_padCircuit _ _).symm)
  exact ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.encoding_comp (hn.prod hcode'))
    (fun a => Boolean.encCircuit_apply _)

/-! ### Canonical Zero and Point Circuits (`Z_{m, s}` and `P_{k, s}`) -/

/-- Minimum canonical circuit size `s_min(m) = 2 * m + 2` for `m`-bit point and zero circuits. -/
def sMin (m : ℕ) : ℕ := 2 * m + 2

/-- Polynomial-time computability of `sMin`. -/
theorem computableInPolyTime_sMin : ComputableInPolyTime sMin encUnary encUnary :=
  ((ComputableInPolyTime.const 2).unary_mul'
    (ComputableInPolyTime.id' (encIn := encUnary))).unary_add' (.const 2)

private def zeroCircuitBase (m : ℕ) : Circuit Boolean.signature m 1 where
  size := 1
  program := Program.empty.gate ⟨Op.const false, fun a => Fin.elim0 a⟩
  outputs _ := .gate ⟨0, by omega⟩

/-- Canonical zero circuit `Z_{m, s}` of size `max 1 s` (equal to `s` for `s ≥ 1`) on `m` bits. -/
def zeroCircuit (m s : ℕ) : Circuit Boolean.signature m 1 :=
  padCircuit (zeroCircuitBase m) s

/-- Size of `zeroCircuit m s` when `1 ≤ s`. -/
theorem size_zeroCircuit {m s : ℕ} (hs : 1 ≤ s) : (zeroCircuit m s).size = s :=
  size_padCircuit_of_le (zeroCircuitBase m) hs

/-- `zeroCircuit m s` evaluates to `false` on every `m`-bit input. -/
theorem eval_zeroCircuit (m s : ℕ) (x : BitString m) :
    (zeroCircuit m s).eval Boolean.interpretation x 0 = false := by
  rw [zeroCircuit, eval_padCircuit]
  rfl

/-- `zeroCircuit` is computable in classical polynomial time from `(1^m, 1^s)`. -/
theorem computableInPolyTime_zeroCircuit :
    ComputableInPolyTime (fun p : ℕ × ℕ => (⟨p.1, zeroCircuit p.1 p.2⟩ :
      Σ n, Circuit Boolean.signature n 1))
      (encPair encUnary encUnary) (Boolean.encCircuit 1) := by
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst encUnary encUnary
  have hs : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd encUnary encUnary
  have hbase : ComputableInPolyTime
      (fun p : ℕ × ℕ => (⟨p.1, zeroCircuitBase p.1⟩ : Σ n, Circuit Boolean.signature n 1))
      (encPair encUnary encUnary) (Boolean.encCircuit 1) := by
    have hgates : ComputableInPolyTime
        (fun _ : ℕ × ℕ => [(Op.const false, ([] : List ℕ))])
        (encPair encUnary encUnary) (encList Boolean.encGate) := .const _
    have houts : ComputableInPolyTime (fun p : ℕ × ℕ => [p.1])
        (encPair encUnary encUnary) (encList encNat) :=
      poly_sing (ComputableInPolyTime.unary_to_binary.comp hm)
    have hcode : ComputableInPolyTime (fun p : ℕ × ℕ => (zeroCircuitBase p.1).code)
        (encPair encUnary encUnary) Boolean.encCode :=
      poly_congr (hgates.prod houts) fun p => by
        simp [zeroCircuitBase, Circuit.code, Program.code, Line.code]
    exact ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.encoding_comp (hm.prod hcode))
      (fun p => Boolean.encCircuit_apply _)
  exact computableInPolyTime_padCircuit hbase hs

/-- Auxiliary step program for the point function on `m` inputs up to coordinate `j ≤ m`.
Gate `2 * j` holds `∀ i < j, x i = k.getD i false`. -/
private def pointProgram (m : ℕ) (k : List Bool) : (j : ℕ) → j ≤ m →
    Program Boolean.signature m (2 * j + 1)
  | 0, _ => Program.empty.gate ⟨Op.const true, fun a => Fin.elim0 a⟩
  | j + 1, hj =>
    let prev := pointProgram m k j (by omega)
    let lit : Line Boolean.signature m (2 * j + 1) :=
      if k.getD j false then
        ⟨Op.or, fun _ => .input ⟨j, by omega⟩⟩
      else
        ⟨Op.not, fun _ => .input ⟨j, by omega⟩⟩
    let p1 : Program Boolean.signature m (2 * j + 2) := prev.gate lit
    let conj : Line Boolean.signature m (2 * j + 2) :=
      ⟨Op.and, fun a =>
        if a.val = 0 then .gate ⟨2 * j, by omega⟩
        else .gate ⟨2 * j + 1, by omega⟩⟩
    p1.gate conj

private theorem eval_pointProgram_last (m : ℕ) (k : List Bool) (x : BitString m)
    (j : ℕ) (hj : j ≤ m) :
    (pointProgram m k j hj).eval Boolean.interpretation x ⟨2 * j, by omega⟩ =
      decide (∀ i : Fin m, i.val < j → x i = k.getD i.val false) := by
  induction j with
  | zero =>
    have h0 : (⟨2 * 0, by omega⟩ : Fin (2 * 0 + 1)) = Fin.last 0 := Fin.ext rfl
    rw [h0, pointProgram, Program.eval_gate_last]
    simp [Line.eval, boolean_interpretation_const]
  | succ j ih =>
    have hlast : (⟨2 * (j + 1), by omega⟩ : Fin (2 * (j + 1) + 1)) = Fin.last (2 * j + 2) :=
      Fin.ext (by simp [Fin.last]; omega)
    rw [hlast]
    dsimp only [pointProgram]
    rw [Program.eval_gate_last]
    simp only [Line.eval,
      boolean_interpretation_and, Function.comp_apply]
    have h0 : (⟨2 * j, by omega⟩ : Fin (2 * j + 2)) =
        (⟨2 * j, by omega⟩ : Fin (2 * j + 1)).castSucc := Fin.ext rfl
    have h1 : (⟨2 * j + 1, by omega⟩ : Fin (2 * j + 2)) = Fin.last (2 * j + 1) := Fin.ext rfl
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Wire.elim, one_ne_zero]
    rw [h0, Program.eval_gate_castSucc, ih (by omega), h1, Program.eval_gate_last]
    have hlit :
        (if k.getD j false = true then
          Line.mk (σ := Boolean.signature) Op.or (fun _ => Wire.input ⟨j, by omega⟩)
        else
          Line.mk (σ := Boolean.signature) Op.not (fun _ => Wire.input ⟨j, by omega⟩)).eval
          Boolean.interpretation x ((pointProgram m k j (by omega)).eval Boolean.interpretation x) =
        (x ⟨j, by omega⟩ == k.getD j false) := by
      cases hk : k.getD j false <;>
        simp [Line.eval, boolean_interpretation_not,
          boolean_interpretation_or, Wire.elim]
    rw [hlit, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨hprev, hcurr⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact hprev i hlt
      · have : i = ⟨j, by omega⟩ := Fin.ext heq
        rw [this]; exact hcurr
    · intro hall
      exact ⟨fun i hi => hall i (by omega), hall ⟨j, by omega⟩ (Nat.lt_succ_self j)⟩

private theorem code_pointProgram (m : ℕ) (k : List Bool) (j : ℕ) (hj : j ≤ m) :
    (pointProgram m k j hj).code =
      [(Op.const true, ([] : List ℕ))] ++
        (List.range j).flatMap fun i =>
          [if k.getD i false then (Op.or, [i, i]) else (Op.not, [i]),
           (Op.and, [m + 2 * i, m + 2 * i + 1])] := by
  induction j with
  | zero =>
    simp [pointProgram, Program.code, Line.code]
  | succ j ih =>
    simp only [pointProgram, Program.code_gate, ih (by omega), List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.append_assoc]
    congr 2
    have hlit_code :
        (if k.getD j false = true then
          (⟨Op.or, fun _ => Wire.input ⟨j, by omega⟩⟩ : Line Boolean.signature m (2 * j + 1))
        else
          (⟨Op.not, fun _ => Wire.input ⟨j, by omega⟩⟩ :
            Line Boolean.signature m (2 * j + 1))).code =
        if k.getD j false then (Op.or, [j, j]) else (Op.not, [j]) := by
      cases hk : k.getD j false <;>
        simp [Line.code, List.ofFn_succ, Wire.toNat]
    have hconj_code :
        (⟨Op.and, fun a => if a.val = 0 then Wire.gate ⟨2 * j, by omega⟩
            else Wire.gate ⟨2 * j + 1, by omega⟩⟩ : Line Boolean.signature m (2 * j + 2)).code =
        (Op.and, [m + 2 * j, m + 2 * j + 1]) := by
      simp [Line.code, List.ofFn_succ, Wire.toNat, Nat.add_assoc]
    rw [hlit_code, hconj_code]
    rfl

private def pointCircuitBase (k : List Bool) : Circuit Boolean.signature k.length 1 where
  size := 2 * k.length + 1
  program := pointProgram k.length k k.length le_rfl
  outputs _ := .gate ⟨2 * k.length, by omega⟩

/-- Canonical point circuit `P_{k, s}` of size `max (2 * k.length + 1) s` (equal to `s` when
`sMin k.length ≤ s`) outputting `true` iff the input equals `k`. -/
def pointCircuit (k : List Bool) (s : ℕ) : Circuit Boolean.signature k.length 1 :=
  padCircuit (pointCircuitBase k) s

/-- Size of `pointCircuit k s` when `sMin k.length ≤ s`. -/
theorem size_pointCircuit {k : List Bool} {s : ℕ} (hs : sMin k.length ≤ s) :
    (pointCircuit k s).size = s :=
  size_padCircuit_of_le (pointCircuitBase k) (by dsimp [pointCircuitBase, sMin] at hs ⊢; omega)

/-- `pointCircuit k s` outputs `true` iff `List.ofFn x = k`. -/
theorem eval_pointCircuit (k : List Bool) (s : ℕ) (x : BitString k.length) :
    (pointCircuit k s).eval Boolean.interpretation x 0 = decide (List.ofFn x = k) := by
  rw [pointCircuit, eval_padCircuit]
  change (pointProgram k.length k k.length le_rfl).eval Boolean.interpretation x
      ⟨2 * k.length, by omega⟩ = decide (List.ofFn x = k)
  rw [eval_pointProgram_last, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro hall
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    rw [List.getElem_ofFn]
    have h := hall ⟨i, hi2⟩ hi2
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] using h
  · intro heq i _
    have hget := congrArg (fun l => l.getD i.val false) heq
    simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt] using hget

/-- `pointCircuit` is computable in classical polynomial time from `(k, 1^s)`. -/
theorem computableInPolyTime_pointCircuit :
    ComputableInPolyTime (fun p : List Bool × ℕ => (⟨p.1.length, pointCircuit p.1 p.2⟩ :
      Σ n, Circuit Boolean.signature n 1))
      (encPair encBits encUnary) (Boolean.encCircuit 1) := by
  have hk : ComputableInPolyTime (fun p : List Bool × ℕ => p.1)
      (encPair encBits encUnary) encBits := ComputableInPolyTime.fst encBits encUnary
  have hs : ComputableInPolyTime (fun p : List Bool × ℕ => p.2)
      (encPair encBits encUnary) encUnary := ComputableInPolyTime.snd encBits encUnary
  have hlen : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length)
      (encPair encBits encUnary) encUnary := ComputableInPolyTime.length_bits.comp hk
  have hbase : ComputableInPolyTime
      (fun p : List Bool × ℕ => (⟨p.1.length, pointCircuitBase p.1⟩ :
        Σ n, Circuit Boolean.signature n 1))
      (encPair encBits encUnary) (Boolean.encCircuit 1) := by
    have hrange : ComputableInPolyTime (fun p : List Bool × ℕ => List.range p.1.length)
        (encPair encBits encUnary) (encList encUnary) :=
      ComputableInPolyTime.unary_range' hlen
    have hstep : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × ℕ =>
          [if q.1.1.getD q.2 false then (Op.or, [q.2, q.2]) else (Op.not, [q.2]),
           (Op.and, [q.1.1.length + 2 * q.2, q.1.1.length + 2 * q.2 + 1])])
        (encPair (encPair encBits encUnary) encUnary) (encList Boolean.encGate) := by
      have hq1 : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.1.1)
          (encPair (encPair encBits encUnary) encUnary) encBits :=
        (ComputableInPolyTime.fst encBits encUnary).comp
          (ComputableInPolyTime.fst (encPair encBits encUnary) encUnary)
      have hi : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.2)
          (encPair (encPair encBits encUnary) encUnary) encUnary :=
        ComputableInPolyTime.snd (encPair encBits encUnary) encUnary
      have hcond : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.1.1.getD q.2 false)
          (encPair (encPair encBits encUnary) encUnary) encBool :=
        ComputableInPolyTime.bitsGetDWithInput hq1 hi false
      have hi_bin : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.2)
          (encPair (encPair encBits encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp hi
      have hm_u : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.1.1.length)
          (encPair (encPair encBits encUnary) encUnary) encUnary :=
        ComputableInPolyTime.length_bits.comp hq1
      have hw1_bin : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.1.1.length + 2 * q.2)
          (encPair (encPair encBits encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          (hm_u.unary_add' ((ComputableInPolyTime.const 2).unary_mul' hi))
      have hw2_bin : ComputableInPolyTime
          (fun q : (List Bool × ℕ) × ℕ => q.1.1.length + 2 * q.2 + 1)
          (encPair (encPair encBits encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          ((hm_u.unary_add' ((ComputableInPolyTime.const 2).unary_mul' hi)).unary_add' (.const 1))
      have hg1_t : ComputableInPolyTime
          (fun q : (List Bool × ℕ) × ℕ => (Op.or, [q.2, q.2]))
          (encPair (encPair encBits encUnary) encUnary) Boolean.encGate :=
        (ComputableInPolyTime.const Op.or).prod (poly_pairList hi_bin hi_bin)
      have hg1_f : ComputableInPolyTime
          (fun q : (List Bool × ℕ) × ℕ => (Op.not, [q.2]))
          (encPair (encPair encBits encUnary) encUnary) Boolean.encGate :=
        (ComputableInPolyTime.const Op.not).prod (poly_sing hi_bin)
      have hg1 : ComputableInPolyTime
          (fun q : (List Bool × ℕ) × ℕ =>
            if q.1.1.getD q.2 false then (Op.or, [q.2, q.2]) else (Op.not, [q.2]))
          (encPair (encPair encBits encUnary) encUnary) Boolean.encGate :=
        ComputableInPolyTime.ite' hcond hg1_t hg1_f
      have hg2 : ComputableInPolyTime
          (fun q : (List Bool × ℕ) × ℕ =>
            (Op.and, [q.1.1.length + 2 * q.2, q.1.1.length + 2 * q.2 + 1]))
          (encPair (encPair encBits encUnary) encUnary) Boolean.encGate :=
        (ComputableInPolyTime.const Op.and).prod (poly_pairList hw1_bin hw2_bin)
      exact poly_pairList hg1 hg2
    have hflat : ComputableInPolyTime
        (fun p : List Bool × ℕ => (List.range p.1.length).flatMap fun i =>
          [if p.1.getD i false then (Op.or, [i, i]) else (Op.not, [i]),
           (Op.and, [p.1.length + 2 * i, p.1.length + 2 * i + 1])])
        (encPair encBits encUnary) (encList Boolean.encGate) :=
      ComputableInPolyTime.flatMapWith hstep
        (ComputableInPolyTime.id' (encIn := encPair encBits encUnary)) hrange
    have hgates : ComputableInPolyTime
        (fun p : List Bool × ℕ => (pointCircuitBase p.1).code.1)
        (encPair encBits encUnary) (encList Boolean.encGate) :=
      poly_congr
        ((ComputableInPolyTime.listAppend Boolean.encGate).comp
          ((ComputableInPolyTime.const [(Op.const true, ([] : List ℕ))]).prod hflat))
        (fun p => (code_pointProgram p.1.length p.1 p.1.length le_rfl).symm)
    have houts : ComputableInPolyTime
        (fun p : List Bool × ℕ => (pointCircuitBase p.1).code.2)
        (encPair encBits encUnary) (encList encNat) :=
      poly_congr
        (poly_sing (ComputableInPolyTime.unary_to_binary.comp
          (hlen.unary_add' ((ComputableInPolyTime.const 2).unary_mul' hlen))))
        (fun p => by simp [pointCircuitBase, Circuit.code, Wire.toNat_gate])
    exact ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.encoding_comp (hlen.prod (hgates.prod houts)))
      (fun p => Boolean.encCircuit_apply _)
  exact computableInPolyTime_padCircuit hbase hs

/-! ### Big-Endian Bit Conversion and Hybrid Threshold Circuits (`H_t`) -/

/-- Big-endian natural value of a bit list (`toNatBE [b₀, ..., b_{n-1}] = ∑ b_i 2^{n-1-i}`). -/
def toNatBE : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat * 2 ^ bs.length + toNatBE bs

/-- `toNatBE bits < 2 ^ bits.length`. -/
theorem toNatBE_lt (bits : List Bool) : toNatBE bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [toNatBE]
  | cons b bs ih =>
    simp only [toNatBE, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- `toNatBE` on an appended bit at the least-significant end. -/
theorem toNatBE_append_singleton (bs : List Bool) (b : Bool) :
    toNatBE (bs ++ [b]) = 2 * toNatBE bs + b.toNat := by
  induction bs with
  | nil => simp [toNatBE]
  | cons a tl ih =>
    simp only [List.cons_append, toNatBE, List.length_append, List.length_singleton, ih, pow_succ]
    cases a <;> cases b <;> simp <;> ring

/-- Big-endian `n`-bit representation of a natural number `t`. -/
def natToBitsBE : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, t => natToBitsBE n (t / 2) ++ [decide (t % 2 = 1)]

/-- `natToBitsBE n t` has length `n`. -/
theorem length_natToBitsBE (n t : ℕ) : (natToBitsBE n t).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [natToBitsBE, ih]

/-- `toNatBE (natToBitsBE n t) = t % 2 ^ n`. -/
theorem toNatBE_natToBitsBE (n t : ℕ) : toNatBE (natToBitsBE n t) = t % 2 ^ n := by
  induction n generalizing t with
  | zero => simp [natToBitsBE, toNatBE, Nat.mod_one]
  | succ n ih =>
    rw [natToBitsBE, toNatBE_append_singleton, ih]
    have hmod : t % 2 ^ (n + 1) = 2 * ((t / 2) % 2 ^ n) + t % 2 := by
      have h1 : t = 2 * (t / 2) + t % 2 := (Nat.div_add_mod t 2).symm
      have h2 : t / 2 = 2 ^ n * ((t / 2) / 2 ^ n) + (t / 2) % 2 ^ n :=
        (Nat.div_add_mod (t / 2) (2 ^ n)).symm
      have h3 : t = 2 ^ (n + 1) * ((t / 2) / 2 ^ n) + (2 * ((t / 2) % 2 ^ n) + t % 2) := by
        rw [pow_succ]; linarith
      have hlt : 2 * ((t / 2) % 2 ^ n) + t % 2 < 2 ^ (n + 1) := by
        have ha : (t / 2) % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
        have hb : t % 2 < 2 := Nat.mod_lt _ (by norm_num)
        rw [pow_succ]; omega
      conv_lhs => rw [h3]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have hrem : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases hrem with h0 | h1
    · simp [h0]
    · simp [h1]

/-- For `t < 2 ^ n`, `toNatBE (natToBitsBE n t) = t`. -/
theorem toNatBE_natToBitsBE_of_lt {n t : ℕ} (ht : t < 2 ^ n) :
    toNatBE (natToBitsBE n t) = t := by
  rw [toNatBE_natToBitsBE, Nat.mod_eq_of_lt ht]

/-- `natToBitsBE n (toNatBE bits) = bits` when `bits.length = n`. -/
theorem natToBitsBE_toNatBE {bits : List Bool} {n : ℕ} (h : bits.length = n) :
    natToBitsBE n (toNatBE bits) = bits := by
  subst h
  induction bits using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
    rw [List.length_append, List.length_singleton, natToBitsBE, toNatBE_append_singleton]
    have hdiv : (2 * toNatBE bs + b.toNat) / 2 = toNatBE bs := by cases b <;> simp; omega
    have hmod : decide ((2 * toNatBE bs + b.toNat) % 2 = 1) = b := by cases b <;> simp
    rw [hdiv, hmod, ih]

/-- `toNatBE` is injective on bit lists of equal length. -/
theorem toNatBE_injective {a b : List Bool} (hlen : a.length = b.length)
    (heq : toNatBE a = toNatBE b) : a = b := by
  have ha := natToBitsBE_toNatBE (bits := a) rfl
  have hb := natToBitsBE_toNatBE (bits := b) hlen.symm
  rw [← ha, heq, hb]

/-- `natToBitsBE n t` is polynomial-time computable from `(1^n, t_bin)`. -/
theorem computableInPolyTime_natToBitsBE :
    ComputableInPolyTime (fun p : ℕ × ℕ => natToBitsBE p.1 p.2)
      (encPair encUnary encNat) encBits := by
  let step : ℕ × List Bool → ℕ × List Bool :=
    fun s => (s.1 / 2, decide (s.1 % 2 = 1) :: s.2)
  have hstep_iter (k : ℕ) (t : ℕ) (acc : List Bool) :
      step^[k] (t, acc) = (t / 2 ^ k, natToBitsBE k t ++ acc) := by
    induction k generalizing t acc with
    | zero => simp [natToBitsBE]
    | succ k ih =>
      rw [Function.iterate_succ_apply, ih]
      simp only [natToBitsBE, List.append_assoc, List.singleton_append]
      congr 1
      rw [Nat.div_div_eq_div_mul, pow_succ']
  have hstep_poly :
      ComputableInPolyTime step (encPair encNat encBits) (encPair encNat encBits) := by
    have ht := ComputableInPolyTime.fst encNat encBits
    have hacc := ComputableInPolyTime.snd encNat encBits
    have hdiv : ComputableInPolyTime (fun s : ℕ × List Bool => s.1 / 2)
        (encPair encNat encBits) encNat :=
      ComputableInPolyTime.binary_div' ht (.const 2)
    have hmod : ComputableInPolyTime (fun s : ℕ × List Bool => s.1 % 2)
        (encPair encNat encBits) encNat :=
      ComputableInPolyTime.binary_mod' ht (.const 2)
    have hbit : ComputableInPolyTime (fun s : ℕ × List Bool => [decide (s.1 % 2 = 1)])
        (encPair encNat encBits) encBits := by
      have hbeq : ComputableInPolyTime (fun s : ℕ × List Bool => decide (s.1 % 2 = 1))
          (encPair encNat encBits) encBool :=
        poly_congr
          ((ComputableInPolyTime.binary_le' hmod (.const 1)).bool_and'
            (ComputableInPolyTime.binary_le' (.const 1) hmod))
          (fun s => by
            rw [Bool.eq_iff_iff]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            omega)
      exact (bits_encList_polyTime encBool).2.comp (poly_sing hbeq)
    have hcons : ComputableInPolyTime
        (fun s : ℕ × List Bool => decide (s.1 % 2 = 1) :: s.2)
        (encPair encNat encBits) encBits :=
      poly_congr (ComputableInPolyTime.bitsAppend hbit hacc) (fun _ => rfl)
    exact hdiv.prod hcons
  have hiter : ComputableInPolyTime (fun p : ℕ × ℕ => step^[p.1] (p.2, []))
      (encPair encUnary encNat) (encPair encNat encBits) := by
    refine ComputableInPolyTime.iterate_of_bounded_growth
      (ComputableInPolyTime.fst encUnary encNat)
      ((ComputableInPolyTime.snd encUnary encNat).prod (.const []))
      hstep_poly (growth := 1) ?_
    intro s
    have hdiv_le : (encNat (s.1 / 2)).length ≤ (encNat s.1).length := by
      change (s.1 / 2).bits.length ≤ s.1.bits.length
      rw [Nat.size_eq_bits_len (s.1 / 2), Nat.size_eq_bits_len s.1]
      exact Nat.size_le_size (Nat.div_le_self s.1 2)
    simp only [step, length_encPair, encBits, Function.Embedding.coe_refl, id_eq, List.length_cons]
    omega
  exact poly_congr ((ComputableInPolyTime.snd encNat encBits).comp hiter) fun p => by
    dsimp only [Function.comp_apply]; rw [hstep_iter]; simp

/-- Lexicographic `<` step program on `n` inputs up to coordinate `j ≤ n`.
Wire `n + 4 * j` carries `eq_j` and wire `n + 4 * j + 1` carries `lt_j`. -/
private def lexLtProgram (n : ℕ) (t : List Bool) : (j : ℕ) → j ≤ n →
    Program Boolean.signature n (4 * j + 2)
  | 0, _ =>
    (Program.empty.gate ⟨Op.const true, fun a => Fin.elim0 a⟩).gate
      ⟨Op.const false, fun a => Fin.elim0 a⟩
  | j + 1, hj =>
    let prev := lexLtProgram n t j (by omega)
    let p1 : Program Boolean.signature n (4 * j + 3) :=
      prev.gate ⟨Op.not, fun _ => .input ⟨j, by omega⟩⟩
    let gStep : Line Boolean.signature n (4 * j + 3) :=
      if t.getD j false then
        ⟨Op.and, fun a =>
          if a.val = 0 then .gate ⟨4 * j, by omega⟩ else .gate ⟨4 * j + 2, by omega⟩⟩
      else
        ⟨Op.const false, fun a => Fin.elim0 a⟩
    let p2 : Program Boolean.signature n (4 * j + 4) := p1.gate gStep
    let gEq : Line Boolean.signature n (4 * j + 4) :=
      if t.getD j false then
        ⟨Op.and, fun a =>
          if a.val = 0 then .gate ⟨4 * j, by omega⟩ else .input ⟨j, by omega⟩⟩
      else
        ⟨Op.and, fun a =>
          if a.val = 0 then .gate ⟨4 * j, by omega⟩ else .gate ⟨4 * j + 2, by omega⟩⟩
    let p3 : Program Boolean.signature n (4 * j + 5) := p2.gate gEq
    let gLt : Line Boolean.signature n (4 * j + 5) :=
      ⟨Op.or, fun a =>
        if a.val = 0 then .gate ⟨4 * j + 1, by omega⟩ else .gate ⟨4 * j + 3, by omega⟩⟩
    p3.gate gLt

private theorem eval_lexLtProgram (n : ℕ) (t : List Bool) (x : BitString n)
    (j : ℕ) (hj : j ≤ n) :
    (lexLtProgram n t j hj).eval Boolean.interpretation x ⟨4 * j, by omega⟩ =
      decide (toNatBE ((List.ofFn x).take j) =
        toNatBE ((t ++ List.replicate n false).take j)) ∧
    (lexLtProgram n t j hj).eval Boolean.interpretation x ⟨4 * j + 1, by omega⟩ =
      decide (toNatBE ((List.ofFn x).take j) <
        toNatBE ((t ++ List.replicate n false).take j)) := by
  induction j with
  | zero =>
    constructor <;> rfl
  | succ j ih =>
    obtain ⟨ih_eq, ih_lt⟩ := ih (by omega)
    have htake_x : (List.ofFn x).take (j + 1) = (List.ofFn x).take j ++ [x ⟨j, by omega⟩] := by
      rw [List.take_add_one, List.getElem?_ofFn]
      simp [show j < n by omega]
    have htake_t : (t ++ List.replicate n false).take (j + 1) =
        (t ++ List.replicate n false).take j ++ [t.getD j false] := by
      rw [List.take_add_one]
      have hlen : j < (t ++ List.replicate n false).length := by simp; omega
      rw [List.getElem?_eq_getElem hlen]
      simp only [Option.toList_some]
      congr 2
      by_cases hjt : j < t.length
      · rw [List.getElem_append_left hjt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjt]
        rfl
      · rw [List.getElem_append_right (Nat.le_of_not_lt hjt), List.getElem_replicate,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hjt)]
        rfl
    have hA : toNatBE ((List.ofFn x).take (j + 1)) =
        2 * toNatBE ((List.ofFn x).take j) + (x ⟨j, by omega⟩).toNat := by
      rw [htake_x, toNatBE_append_singleton]
    have hB : toNatBE ((t ++ List.replicate n false).take (j + 1)) =
        2 * toNatBE ((t ++ List.replicate n false).take j) + (t.getD j false).toNat := by
      rw [htake_t, toNatBE_append_singleton]
    set p0 := lexLtProgram n t j (by omega)
    let p1 : Program Boolean.signature n (4 * j + 3) :=
      p0.gate ⟨Op.not, fun _ => .input ⟨j, by omega⟩⟩
    let gStep : Line Boolean.signature n (4 * j + 3) :=
      if t.getD j false then
        ⟨Op.and, fun a =>
          if a.val = 0 then .gate ⟨4 * j, by omega⟩ else .gate ⟨4 * j + 2, by omega⟩⟩
      else
        ⟨Op.const false, fun a => Fin.elim0 a⟩
    let p2 : Program Boolean.signature n (4 * j + 4) := p1.gate gStep
    let gEq : Line Boolean.signature n (4 * j + 4) :=
      if t.getD j false then
        ⟨Op.and, fun a =>
          if a.val = 0 then .gate ⟨4 * j, by omega⟩ else .input ⟨j, by omega⟩⟩
      else
        ⟨Op.and, fun a =>
          if a.val = 0 then .gate ⟨4 * j, by omega⟩ else .gate ⟨4 * j + 2, by omega⟩⟩
    let p3 : Program Boolean.signature n (4 * j + 5) := p2.gate gEq
    let gLt : Line Boolean.signature n (4 * j + 5) :=
      ⟨Op.or, fun a =>
        if a.val = 0 then .gate ⟨4 * j + 1, by omega⟩ else .gate ⟨4 * j + 3, by omega⟩⟩
    have hp_eq : lexLtProgram n t (j + 1) hj = p3.gate gLt := rfl
    have hnx : p1.eval Boolean.interpretation x ⟨4 * j + 2, by omega⟩ = !(x ⟨j, by omega⟩) := by
      have : (⟨4 * j + 2, by omega⟩ : Fin (4 * j + 3)) = Fin.last (4 * j + 2) := Fin.ext rfl
      rw [this]; simp [p1, Program.eval_gate_last, Line.eval,
        boolean_interpretation_not,
        Wire.elim]
    have hpeq0 : p1.eval Boolean.interpretation x ⟨4 * j, by omega⟩ =
        p0.eval Boolean.interpretation x ⟨4 * j, by omega⟩ :=
      Program.eval_gate_castSucc p0 _ Boolean.interpretation x ⟨4 * j, by omega⟩
    have hstep_val : p2.eval Boolean.interpretation x ⟨4 * j + 3, by omega⟩ =
        (t.getD j false && p0.eval Boolean.interpretation x ⟨4 * j, by omega⟩ &&
          !(x ⟨j, by omega⟩)) := by
      have : (⟨4 * j + 3, by omega⟩ : Fin (4 * j + 4)) = Fin.last (4 * j + 3) := Fin.ext rfl
      rw [this]
      dsimp only [p2, gStep]
      rw [Program.eval_gate_last]
      cases htj : t.getD j false
      · simp [Line.eval, boolean_interpretation_const]
      · simp [Line.eval,
        boolean_interpretation_and, Wire.elim, hpeq0, hnx]
    have heq_val : p3.eval Boolean.interpretation x ⟨4 * j + 4, by omega⟩ =
        (p0.eval Boolean.interpretation x ⟨4 * j, by omega⟩ &&
          (x ⟨j, by omega⟩ == t.getD j false)) := by
      have : (⟨4 * j + 4, by omega⟩ : Fin (4 * j + 5)) = Fin.last (4 * j + 4) := Fin.ext rfl
      rw [this]
      dsimp only [p3, gEq]
      rw [Program.eval_gate_last]
      have hpeq2 : p2.eval Boolean.interpretation x ⟨4 * j, by omega⟩ =
          p0.eval Boolean.interpretation x ⟨4 * j, by omega⟩ := by
        rw [show (⟨4 * j, by omega⟩ : Fin (4 * j + 4)) =
          (⟨4 * j, by omega⟩ : Fin (4 * j + 3)).castSucc from Fin.ext rfl,
          Program.eval_gate_castSucc, hpeq0]
      have hnx2 : p2.eval Boolean.interpretation x ⟨4 * j + 2, by omega⟩ = !(x ⟨j, by omega⟩) := by
        rw [show (⟨4 * j + 2, by omega⟩ : Fin (4 * j + 4)) =
          (⟨4 * j + 2, by omega⟩ : Fin (4 * j + 3)).castSucc from Fin.ext rfl,
          Program.eval_gate_castSucc, hnx]
      cases htj : t.getD j false <;>
        simp [Line.eval,
          boolean_interpretation_and, Wire.elim, hpeq2, hnx2]
    have hlt_prev3 : p3.eval Boolean.interpretation x ⟨4 * j + 1, by omega⟩ =
        p0.eval Boolean.interpretation x ⟨4 * j + 1, by omega⟩ := by
      change (p2.gate gEq).eval Boolean.interpretation x
        ((⟨4 * j + 1, by omega⟩ : Fin (4 * j + 4)).castSucc) = _
      rw [Program.eval_gate_castSucc]
      change (p1.gate gStep).eval Boolean.interpretation x
        ((⟨4 * j + 1, by omega⟩ : Fin (4 * j + 3)).castSucc) = _
      rw [Program.eval_gate_castSucc]
      exact Program.eval_gate_castSucc p0 _ Boolean.interpretation x ⟨4 * j + 1, by omega⟩
    have hstep3 : p3.eval Boolean.interpretation x ⟨4 * j + 3, by omega⟩ =
        p2.eval Boolean.interpretation x ⟨4 * j + 3, by omega⟩ :=
      Program.eval_gate_castSucc p2 gEq Boolean.interpretation x ⟨4 * j + 3, by omega⟩
    rw [hp_eq]
    constructor
    · have hidx : (⟨4 * (j + 1), by omega⟩ : Fin (4 * (j + 1) + 2)) =
          (⟨4 * j + 4, by omega⟩ : Fin (4 * j + 5)).castSucc :=
        Fin.ext (by simp [Fin.castSucc]; omega)
      rw [hidx, Program.eval_gate_castSucc, heq_val, ih_eq, hA, hB]
      cases x ⟨j, by omega⟩ <;> cases t.getD j false <;> simp <;> omega
    · have hidx : (⟨4 * (j + 1) + 1, by omega⟩ : Fin (4 * (j + 1) + 2)) =
          Fin.last (4 * j + 5) := Fin.ext (by simp [Fin.last]; omega)
      rw [hidx, Program.eval_gate_last]
      simp only [gLt, Line.eval,
        boolean_interpretation_or, Function.comp_apply, Fin.val_zero,
        ↓reduceIte, Fin.val_one, one_ne_zero, Wire.elim]
      rw [hlt_prev3, hstep3, hstep_val, ih_eq, ih_lt, hA, hB, Bool.eq_iff_iff]
      cases x ⟨j, by omega⟩ <;> cases t.getD j false <;>
        simp [Bool.or_eq_true, decide_eq_true_eq] <;> omega

private theorem code_lexLtProgram (n : ℕ) (t : List Bool) (j : ℕ) (hj : j ≤ n) :
    (lexLtProgram n t j hj).code =
      [(Op.const true, ([] : List ℕ)), (Op.const false, [])] ++
        (List.range j).flatMap fun i =>
          [(Op.not, [i]),
           if t.getD i false then (Op.and, [n + 4 * i, n + 4 * i + 2]) else (Op.const false, []),
           if t.getD i false then (Op.and, [n + 4 * i, i])
             else (Op.and, [n + 4 * i, n + 4 * i + 2]),
           (Op.or, [n + 4 * i + 1, n + 4 * i + 3])] := by
  induction j with
  | zero =>
    simp [lexLtProgram, Program.code, Line.code]
  | succ j ih =>
    simp only [lexLtProgram, Program.code_gate, ih (by omega), List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.append_assoc]
    congr 2
    cases htj : t.getD j false <;>
      simp [Line.code, List.ofFn_succ, Wire.toNat, Nat.add_assoc]

/-- Comparison circuit of exact size `4 * n + 4` deciding `top || (toNatBE x < toNatBE t)`. -/
def lexLtCircuit (n : ℕ) (top : Bool) (t : List Bool) : Circuit Boolean.signature n 1 where
  size := 4 * n + 4
  program :=
    ((lexLtProgram n t n le_rfl).gate ⟨Op.const top, fun a => Fin.elim0 a⟩).gate
      ⟨Op.or, fun a =>
        if a.val = 0 then .gate ⟨4 * n + 1, by omega⟩ else .gate ⟨4 * n + 2, by omega⟩⟩
  outputs _ := .gate ⟨4 * n + 3, by omega⟩

/-- Exact size of `lexLtCircuit n top t` (independent of `top` and `t`). -/
theorem size_lexLtCircuit (n : ℕ) (top : Bool) (t : List Bool) :
    (lexLtCircuit n top t).size = 4 * n + 4 := by
  dsimp [lexLtCircuit]

/-- Evaluation of `lexLtCircuit n top t` when `t.length = n`. -/
theorem eval_lexLtCircuit {n : ℕ} (top : Bool) {t : List Bool} (ht : t.length = n)
    (x : BitString n) :
    (lexLtCircuit n top t).eval Boolean.interpretation x 0 =
      (top || decide (toNatBE (List.ofFn x) < toNatBE t)) := by
  change (((lexLtProgram n t n le_rfl).gate ⟨Op.const top, fun a => Fin.elim0 a⟩).gate _).eval
      Boolean.interpretation x (Fin.last (4 * n + 3)) = _
  rw [Program.eval_gate_last]
  simp only [Line.eval,
    boolean_interpretation_or, Function.comp_apply, Fin.val_zero,
    ↓reduceIte,
    Fin.val_one, one_ne_zero, Wire.elim]
  have h1 : ((lexLtProgram n t n le_rfl).gate ⟨Op.const top, fun a => Fin.elim0 a⟩).eval
      Boolean.interpretation x ⟨4 * n + 1, by omega⟩ =
      (lexLtProgram n t n le_rfl).eval Boolean.interpretation x ⟨4 * n + 1, by omega⟩ :=
    Program.eval_gate_castSucc _ _ Boolean.interpretation x ⟨4 * n + 1, by omega⟩
  have h2 : ((lexLtProgram n t n le_rfl).gate ⟨Op.const top, fun a => Fin.elim0 a⟩).eval
      Boolean.interpretation x ⟨4 * n + 2, by omega⟩ = top := by
    have : (⟨4 * n + 2, by omega⟩ : Fin (4 * n + 3)) = Fin.last (4 * n + 2) := Fin.ext rfl
    rw [this, Program.eval_gate_last]; rfl
  rw [h1, h2, (eval_lexLtProgram n t x n le_rfl).2]
  have htx : (List.ofFn x).take n = List.ofFn x := by simp
  have htt : (t ++ List.replicate n false).take n = t := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [htx, htt, Bool.or_comm]

private theorem code_lexLtCircuit (n : ℕ) (top : Bool) (t : List Bool) :
    (lexLtCircuit n top t).code =
      ([(Op.const true, ([] : List ℕ)), (Op.const false, [])] ++
        ((List.range n).flatMap fun i =>
          [(Op.not, [i]),
           if t.getD i false then (Op.and, [n + 4 * i, n + 4 * i + 2]) else (Op.const false, []),
           if t.getD i false then (Op.and, [n + 4 * i, i])
             else (Op.and, [n + 4 * i, n + 4 * i + 2]),
           (Op.or, [n + 4 * i + 1, n + 4 * i + 3])]) ++
        [(Op.const top, []), (Op.or, [n + 4 * n + 1, n + 4 * n + 2])],
       [n + 4 * n + 3]) := by
  apply Prod.ext
  · simp [lexLtCircuit, Circuit.code, Program.code_gate, code_lexLtProgram, Line.code,
      List.ofFn_succ, Wire.toNat, List.append_assoc, Nat.add_assoc]
  · simp [lexLtCircuit, Circuit.code, Wire.toNat_gate, Nat.add_assoc]

/-- 2-to-1 multiplexer circuit `(c0, c1, sel) ↦ if sel then c0 else c1` of exact size `4`. -/
def muxCircuit : Circuit Boolean.signature 3 1 where
  size := 4
  program :=
    (((Program.empty.gate ⟨Op.not, fun _ => .input ⟨2, by omega⟩⟩).gate
      ⟨Op.and, fun a => if a.val = 0 then .input ⟨2, by omega⟩ else .input ⟨0, by omega⟩⟩).gate
      ⟨Op.and, fun a => if a.val = 0 then .gate ⟨0, by omega⟩ else .input ⟨1, by omega⟩⟩).gate
      ⟨Op.or, fun a => if a.val = 0 then .gate ⟨1, by omega⟩ else .gate ⟨2, by omega⟩⟩
  outputs _ := .gate ⟨3, by omega⟩

/-- Exact size of `muxCircuit`. -/
theorem size_muxCircuit : muxCircuit.size = 4 := by
  dsimp [muxCircuit]

/-- Evaluation of `muxCircuit` on `(c0, c1, sel)`. -/
theorem eval_muxCircuit (x : BitString 3) :
    muxCircuit.eval Boolean.interpretation x 0 = if x 2 then x 0 else x 1 := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    (simp [muxCircuit, Circuit.eval, Program.trace, Program.eval, Line.eval,
      boolean_interpretation_not, boolean_interpretation_and,
      boolean_interpretation_or,
      Wire.elim, h0, h1, h2]; rfl)

/-- Hybrid threshold circuit `H_{top, t}(x) = if top || x <_{lex} t then C₀(x) else C₁(x)`. -/
def hybridCircuit {n : ℕ} (C₀ C₁ : Circuit Boolean.signature n 1) (top : Bool) (t : List Bool) :
    Circuit Boolean.signature n 1 :=
  muxCircuit.comp (C₀.append (C₁.append (lexLtCircuit n top t)))

/-- Exact size of `hybridCircuit C₀ C₁ top t` (completely independent of `top` and `t`). -/
theorem size_hybridCircuit {n : ℕ} (C₀ C₁ : Circuit Boolean.signature n 1) (top : Bool)
    (t : List Bool) :
    (hybridCircuit C₀ C₁ top t).size = C₀.size + C₁.size + (4 * n + 4) + 4 := by
  simp only [hybridCircuit, Circuit.size_comp, Circuit.size_append, size_lexLtCircuit,
    size_muxCircuit]
  omega

/-- Evaluation of `hybridCircuit C₀ C₁ top t` when `t.length = n`. -/
theorem eval_hybridCircuit {n : ℕ} (C₀ C₁ : Circuit Boolean.signature n 1) (top : Bool)
    {t : List Bool} (ht : t.length = n) (x : BitString n) :
    (hybridCircuit C₀ C₁ top t).eval Boolean.interpretation x 0 =
      if top || decide (toNatBE (List.ofFn x) < toNatBE t) then
        C₀.eval Boolean.interpretation x 0
      else
        C₁.eval Boolean.interpretation x 0 := by
  rw [hybridCircuit, Circuit.eval_comp, eval_muxCircuit]
  have h0 : (C₀.append (C₁.append (lexLtCircuit n top t))).eval Boolean.interpretation x 0 =
      C₀.eval Boolean.interpretation x 0 := by
    rw [Circuit.eval_append]
    exact Fin.append_left _ _ ⟨0, by omega⟩
  have h1 : (C₀.append (C₁.append (lexLtCircuit n top t))).eval Boolean.interpretation x 1 =
      C₁.eval Boolean.interpretation x 0 := by
    rw [Circuit.eval_append]
    have : (1 : Fin 3) = Fin.natAdd 1 (0 : Fin 2) := rfl
    rw [this, Fin.append_right, Circuit.eval_append]
    exact Fin.append_left _ _ ⟨0, by omega⟩
  have h2 : (C₀.append (C₁.append (lexLtCircuit n top t))).eval Boolean.interpretation x 2 =
      (top || decide (toNatBE (List.ofFn x) < toNatBE t)) := by
    rw [Circuit.eval_append]
    have : (2 : Fin 3) = Fin.natAdd 1 (1 : Fin 2) := rfl
    rw [this, Fin.append_right, Circuit.eval_append]
    have : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := rfl
    rw [this, Fin.append_right, eval_lexLtCircuit top ht x]
  rw [h0, h1, h2]

/-- Raw code of `hybridCircuit`. -/
theorem code_hybridCircuit {n : ℕ} (C₀ C₁ : Circuit Boolean.signature n 1) (top : Bool)
    (t : List Bool) :
    (hybridCircuit C₀ C₁ top t).code =
      Boolean.compCode n muxCircuit.code
        (Boolean.appendCode n C₀.code
          (Boolean.appendCode n C₁.code (lexLtCircuit n top t).code)) := by
  rw [hybridCircuit, ← Boolean.compCode_code, ← Boolean.appendCode_code,
    ← Boolean.appendCode_code]

/-- `lexLtCircuit` code is polynomial-time computable from `(1^n, top, t)`. -/
theorem computableInPolyTime_lexLtCode {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {top : α → Bool} {t : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (htop : ComputableInPolyTime top encIn encBool)
    (ht : ComputableInPolyTime t encIn encBits) :
    ComputableInPolyTime (fun a => (lexLtCircuit (n a) (top a) (t a)).code)
      encIn Boolean.encCode := by
  have hrange : ComputableInPolyTime (fun a => List.range (n a)) encIn (encList encUnary) :=
    ComputableInPolyTime.unary_range' hn
  have hstep : ComputableInPolyTime
      (fun q : α × ℕ =>
        [(Op.not, [q.2]),
         if (t q.1).getD q.2 false then (Op.and, [n q.1 + 4 * q.2, n q.1 + 4 * q.2 + 2])
           else (Op.const false, []),
         if (t q.1).getD q.2 false then (Op.and, [n q.1 + 4 * q.2, q.2])
           else (Op.and, [n q.1 + 4 * q.2, n q.1 + 4 * q.2 + 2]),
         (Op.or, [n q.1 + 4 * q.2 + 1, n q.1 + 4 * q.2 + 3])])
      (encPair encIn encUnary) (encList Boolean.encGate) := by
    have ha := ComputableInPolyTime.fst encIn encUnary
    have hi := ComputableInPolyTime.snd encIn encUnary
    have hna := hn.comp ha
    have hta := ht.comp ha
    have hcond := ComputableInPolyTime.bitsGetDWithInput hta hi false
    have hi_b := ComputableInPolyTime.unary_to_binary.comp hi
    have h4i := (ComputableInPolyTime.const 4).unary_mul' hi
    have hb0 := ComputableInPolyTime.unary_to_binary.comp (hna.unary_add' h4i)
    have hb1 := ComputableInPolyTime.unary_to_binary.comp
      ((hna.unary_add' h4i).unary_add' (.const 1))
    have hb2 := ComputableInPolyTime.unary_to_binary.comp
      ((hna.unary_add' h4i).unary_add' (.const 2))
    have hb3 := ComputableInPolyTime.unary_to_binary.comp
      ((hna.unary_add' h4i).unary_add' (.const 3))
    have hg0 : ComputableInPolyTime (fun q : α × ℕ => (Op.not, [q.2]))
        (encPair encIn encUnary) Boolean.encGate :=
      (ComputableInPolyTime.const Op.not).prod (poly_sing hi_b)
    have hg1_t : ComputableInPolyTime
        (fun q : α × ℕ => (Op.and, [n q.1 + 4 * q.2, n q.1 + 4 * q.2 + 2]))
        (encPair encIn encUnary) Boolean.encGate :=
      (ComputableInPolyTime.const Op.and).prod (poly_pairList hb0 hb2)
    have hg1 : ComputableInPolyTime
        (fun q : α × ℕ =>
          if (t q.1).getD q.2 false then (Op.and, [n q.1 + 4 * q.2, n q.1 + 4 * q.2 + 2])
          else (Op.const false, []))
        (encPair encIn encUnary) Boolean.encGate :=
      ComputableInPolyTime.ite' hcond hg1_t (.const (Op.const false, []))
    have hg2_t : ComputableInPolyTime
        (fun q : α × ℕ => (Op.and, [n q.1 + 4 * q.2, q.2]))
        (encPair encIn encUnary) Boolean.encGate :=
      (ComputableInPolyTime.const Op.and).prod (poly_pairList hb0 hi_b)
    have hg2 : ComputableInPolyTime
        (fun q : α × ℕ =>
          if (t q.1).getD q.2 false then (Op.and, [n q.1 + 4 * q.2, q.2])
          else (Op.and, [n q.1 + 4 * q.2, n q.1 + 4 * q.2 + 2]))
        (encPair encIn encUnary) Boolean.encGate :=
      ComputableInPolyTime.ite' hcond hg2_t hg1_t
    have hg3 : ComputableInPolyTime
        (fun q : α × ℕ => (Op.or, [n q.1 + 4 * q.2 + 1, n q.1 + 4 * q.2 + 3]))
        (encPair encIn encUnary) Boolean.encGate :=
      (ComputableInPolyTime.const Op.or).prod (poly_pairList hb1 hb3)
    exact poly_quadList hg0 hg1 hg2 hg3
  have hflat : ComputableInPolyTime
      (fun a => (List.range (n a)).flatMap fun i =>
        [(Op.not, [i]),
         if (t a).getD i false then (Op.and, [n a + 4 * i, n a + 4 * i + 2])
           else (Op.const false, []),
         if (t a).getD i false then (Op.and, [n a + 4 * i, i])
           else (Op.and, [n a + 4 * i, n a + 4 * i + 2]),
         (Op.or, [n a + 4 * i + 1, n a + 4 * i + 3])])
      encIn (encList Boolean.encGate) :=
    ComputableInPolyTime.flatMapWith hstep (ComputableInPolyTime.id' (encIn := encIn)) hrange
  have h4n := (ComputableInPolyTime.const 4).unary_mul' hn
  have hf1 := ComputableInPolyTime.unary_to_binary.comp ((hn.unary_add' h4n).unary_add' (.const 1))
  have hf2 := ComputableInPolyTime.unary_to_binary.comp ((hn.unary_add' h4n).unary_add' (.const 2))
  have hf3 := ComputableInPolyTime.unary_to_binary.comp ((hn.unary_add' h4n).unary_add' (.const 3))
  have htop_op : ComputableInPolyTime (fun a => Op.const (top a)) encIn Boolean.encOp :=
    poly_congr
      (ComputableInPolyTime.ite' htop (.const (Op.const true)) (.const (Op.const false)))
      (fun a => by cases top a <;> rfl)
  have htail : ComputableInPolyTime
      (fun a => [(Op.const (top a), ([] : List ℕ)),
        (Op.or, [n a + 4 * n a + 1, n a + 4 * n a + 2])])
      encIn (encList Boolean.encGate) :=
    poly_pairList (htop_op.prod (.const []))
      ((ComputableInPolyTime.const Op.or).prod (poly_pairList hf1 hf2))
  have hgates : ComputableInPolyTime
      (fun a => ([(Op.const true, ([] : List ℕ)), (Op.const false, [])] ++
        (List.range (n a)).flatMap fun i =>
          [(Op.not, [i]),
           if (t a).getD i false then (Op.and, [n a + 4 * i, n a + 4 * i + 2])
             else (Op.const false, []),
           if (t a).getD i false then (Op.and, [n a + 4 * i, i])
             else (Op.and, [n a + 4 * i, n a + 4 * i + 2]),
           (Op.or, [n a + 4 * i + 1, n a + 4 * i + 3])]) ++
        [(Op.const (top a), []), (Op.or, [n a + 4 * n a + 1, n a + 4 * n a + 2])])
      encIn (encList Boolean.encGate) :=
    (ComputableInPolyTime.listAppend Boolean.encGate).comp
      (((ComputableInPolyTime.listAppend Boolean.encGate).comp
        ((ComputableInPolyTime.const
          [(Op.const true, ([] : List ℕ)), (Op.const false, [])]).prod hflat)).prod htail)
  have houts := poly_sing hf3
  exact poly_congr (hgates.prod houts)
    (fun a => (code_lexLtCircuit (n a) (top a) (t a)).symm)

/-- `hybridCircuit` (acting on two circuits of matching arity `n`) is polynomial-time computable. -/
theorem computableInPolyTime_hybridCode {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {c0 c1 : α → List (Op × List ℕ) × List ℕ}
    {top : α → Bool} {t : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hc0 : ComputableInPolyTime c0 encIn Boolean.encCode)
    (hc1 : ComputableInPolyTime c1 encIn Boolean.encCode)
    (htop : ComputableInPolyTime top encIn encBool)
    (ht : ComputableInPolyTime t encIn encBits) :
    ComputableInPolyTime
      (fun a => Boolean.compCode (n a) muxCircuit.code
        (Boolean.appendCode (n a) (c0 a)
          (Boolean.appendCode (n a) (c1 a) (lexLtCircuit (n a) (top a) (t a)).code)))
      encIn Boolean.encCode := by
  have hn_b := ComputableInPolyTime.unary_to_binary.comp hn
  have hlex := computableInPolyTime_lexLtCode hn htop ht
  have happ1 := Boolean.computableInPolyTime_appendCode hn_b hc1 hlex
  have happ2 := Boolean.computableInPolyTime_appendCode hn_b hc0 happ1
  exact Boolean.computableInPolyTime_compCode hn_b (.const muxCircuit.code) happ2

end Papers.arxiv_2506_19542
