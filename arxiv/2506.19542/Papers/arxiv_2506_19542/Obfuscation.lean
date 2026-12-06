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

public import Papers.arxiv_2506_19542.QPTBlocks
public import Papers.arxiv_2506_19542.Circuits
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import Mathlib.Data.Nat.Size

/-!
# Quantum Indistinguishability Obfuscation and Variants

This module formalizes the core definitions of Section 3 (`def_obf.tex`) of Morimae, Shirakawa,
and Yamakawa (`arXiv:2506.19542`): quantum indistinguishability obfuscation (`def:qiO`), its
`(X, Y, Z)` variants (`def:variant_qiO`), single-point differing-inputs obfuscation (`def:diO`),
and the standard Boyle–Chung–Pass `2|C| + 4n + 8` circuit-padding wrapper (`ObfScheme.pad`).

## Main definitions

* `Mode`: algorithm/encoding mode (`Q` quantum or `C` classical).
* `BoolCircuit`: single-output classical Boolean circuit `Σ n, Circuit Boolean.signature n 1`.
* `ClassicalEncObf`, `QuantumEncObf`, `ObfScheme`: `(X, Y, Z)`-obfuscation schemes for classical
  circuits.
* `ObfScheme.IsCorrect`, `ObfScheme.IsIOSecure`, `ObfScheme.IsIO`: exact correctness and
  non-uniform QPT same-size indistinguishability (`def:qiO`, `def:variant_qiO`).
* `ObfScheme.IsSinglePointDiOSecure`, `ObfScheme.IsSinglePointDiO`: exact single-point
  extractability against QPT adversaries with classical advice (`def:diO`).
* `ObfScheme.pad`: `2|C| + 4n + 8` circuit-padding wrapper preserving `(X, Y, Z)`-iO.

## Main results

* `ObfScheme.isIO_pad`: padding preserves `(X, Y, Z)`-iO.
* `polyBounded_length_encCircuit`: polynomial-size circuit families have polynomially bounded
  `Boolean.encCircuit 1` bit lengths.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Quantum Cslib.Probability Cslib.Crypto
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Modes and Boolean Circuits -/

/-- Computation/encoding mode for `(X, Y, Z)`-obfuscation (`def_obf.tex:45`):
`Q` denotes quantum (QPT / quantum state) and `C` denotes classical (PPT / bit string). -/
inductive Mode where
  /-- Quantum mode (`\mathtt{Q}`). -/
  | Q
  /-- Classical mode (`\mathtt{C}`). -/
  | C
  deriving DecidableEq, Repr

/-- A single-output classical Boolean circuit with its input length bundled. -/
abbrev BoolCircuit : Type := Σ n : ℕ, Circuit Boolean.signature n 1

/-- Evaluate a bundled `BoolCircuit` on an input `BitString`. -/
@[expose] def BoolCircuit.eval (C : BoolCircuit) (x : BitString C.1) : Bool :=
  C.2.eval Boolean.interpretation x 0

/-- Standard Boyle–Chung–Pass padding size `2 * |C| + 4 * n + 8` matching `hybridCircuit`. -/
@[expose] def BoolCircuit.padDiO (C : BoolCircuit) : BoolCircuit :=
  ⟨C.1, padCircuit C.2 (2 * C.2.size + 4 * C.1 + 8)⟩

/-- `BoolCircuit.padDiO` preserves input length. -/
@[simp] theorem BoolCircuit.padDiO_fst (C : BoolCircuit) : C.padDiO.1 = C.1 := rfl

/-- `BoolCircuit.padDiO` produces a circuit of exact size `2 * C.2.size + 4 * C.1 + 8`. -/
theorem BoolCircuit.size_padDiO (C : BoolCircuit) :
    C.padDiO.2.size = 2 * C.2.size + 4 * C.1 + 8 :=
  size_padCircuit_of_le C.2 (by omega)

/-- `BoolCircuit.padDiO` preserves circuit functionality. -/
theorem BoolCircuit.eval_padDiO (C : BoolCircuit) (x : BitString C.1) :
    C.padDiO.eval x = C.eval x :=
  congrFun (eval_padCircuit C.2 (2 * C.2.size + 4 * C.1 + 8) x) 0

/-- Extracting `C.1` from an encoded `BoolCircuit` is polynomial-time computable in unary. -/
theorem computableInPolyTime_circuit_inLen :
    ComputableInPolyTime (fun C : BoolCircuit => C.1) (Boolean.encCircuit 1) encUnary := by
  have h := ComputableInPolyTime.fst encUnary Boolean.encCode
  have h1 : ComputableInPolyTime (fun C : BoolCircuit => (C.1, C.2.code))
      (Boolean.encCircuit 1) (encPair encUnary Boolean.encCode) :=
    ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.id' (encIn := Boolean.encCircuit 1))
      (fun C => (Boolean.encCircuit_apply C).symm)
  exact h.comp h1

/-- Extracting `C.2.size` from an encoded `BoolCircuit` is polynomial-time computable in unary. -/
theorem computableInPolyTime_circuit_size :
    ComputableInPolyTime (fun C : BoolCircuit => C.2.size) (Boolean.encCircuit 1) encUnary := by
  have h1 : ComputableInPolyTime (fun C : BoolCircuit => (C.1, C.2.code))
      (Boolean.encCircuit 1) (encPair encUnary Boolean.encCode) :=
    ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.id' (encIn := Boolean.encCircuit 1))
      (fun C => (Boolean.encCircuit_apply C).symm)
  have hgates : ComputableInPolyTime (fun C : BoolCircuit => C.2.code.1)
      (Boolean.encCircuit 1) (encList Boolean.encGate) :=
    (ComputableInPolyTime.fst (encList Boolean.encGate) (encList encNat)).comp
      ((ComputableInPolyTime.snd encUnary Boolean.encCode).comp h1)
  exact poly_congr ((ComputableInPolyTime.length Boolean.encGate).comp hgates)
    (fun C => Circuit.length_code_fst C.2)

/-- `BoolCircuit.padDiO` is classical polynomial-time computable. -/
theorem computableInPolyTime_padDiO :
    ComputableInPolyTime BoolCircuit.padDiO (Boolean.encCircuit 1) (Boolean.encCircuit 1) := by
  have hsz : ComputableInPolyTime (fun C : BoolCircuit => 2 * C.2.size + 4 * C.1 + 8)
      (Boolean.encCircuit 1) encUnary :=
    (((ComputableInPolyTime.const 2).unary_mul' computableInPolyTime_circuit_size).unary_add'
      ((ComputableInPolyTime.const 4).unary_mul' computableInPolyTime_circuit_inLen)).unary_add'
      (.const 8)
  exact computableInPolyTime_padCircuit (ComputableInPolyTime.id' (encIn := Boolean.encCircuit 1))
    hsz

/-- A circuit's gate count is bounded by the bit length of its `Boolean.encCircuit 1` encoding. -/
theorem size_le_length_encCircuit (C : BoolCircuit) :
    C.2.size ≤ (Boolean.encCircuit 1 C).length := by
  rw [Boolean.encCircuit_apply, length_encPair]
  have hlen_list : ∀ (l : List (Op × List ℕ)), l.length ≤ (encList Boolean.encGate l).length := by
    intro l
    induction l with
    | nil => simp
    | cons g gs ih =>
      rw [encList_cons, List.length_append, length_frame]
      simp only [List.length_cons]
      omega
  have hcode : C.2.code.1.length ≤ (Boolean.encCode C.2.code).length := by
    change C.2.code.1.length ≤
      (encPair (encList Boolean.encGate) (encList encNat) C.2.code).length
    rw [length_encPair]
    have := hlen_list C.2.code.1
    omega
  rw [Circuit.length_code_fst] at hcode
  dsimp only
  omega

/-- A circuit's input count is bounded by the bit length of its `Boolean.encCircuit 1` encoding. -/
theorem inLen_le_length_encCircuit (C : BoolCircuit) :
    C.1 ≤ (Boolean.encCircuit 1 C).length :=
  Boolean.le_length_encCircuit C

/-- Any polynomial-size family of `BoolCircuit`s has polynomially bounded `encCircuit 1` length. -/
theorem polyBounded_length_encCircuit {n : ℕ → ℕ}
    (C : ∀ lam, Circuit Boolean.signature (n lam) 1)
    (hn : PolynomiallyBounded n)
    (hs : PolynomiallyBounded (fun lam => (C lam).size)) :
    PolynomiallyBounded (fun lam => (Boolean.encCircuit 1 ⟨n lam, C lam⟩).length) := by
  obtain ⟨c1, d1, h1⟩ := polynomiallyBounded_iff_le.mp hn
  obtain ⟨c2, d2, h2⟩ := polynomiallyBounded_iff_le.mp hs
  have hlen_nat : ∀ k : ℕ, (encNat k).length ≤ k := by
    intro k
    change k.bits.length ≤ k
    rw [Nat.size_eq_bits_len k]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hlen_op (op : Op) : (Boolean.encOp op).length ≤ 4 := by
    cases op with
    | const b => cases b <;> simp [Boolean.encOp, Op.toNat, encUnary_apply]
    | not => simp [Boolean.encOp, Op.toNat, encUnary_apply]
    | and => simp [Boolean.encOp, Op.toNat, encUnary_apply]
    | or => simp [Boolean.encOp, Op.toNat, encUnary_apply]
  have hlen_prog (m : ℕ) : ∀ (k : ℕ) (p : Program Boolean.signature m k),
      (encList Boolean.encGate p.code).length ≤ k * (16 * (m + k) + 32) := by
    intro k p
    induction p with
    | empty => simp [Program.code, encList_nil]
    | @gate k p line ih =>
      rw [Program.code_gate]
      have hline_code : line.code.2.length ≤ 2 := by
        cases h : line.op with
        | const _ => simp [Line.code, h]
        | not => simp [Line.code, h]
        | and => simp [Line.code, h]
        | or => simp [Line.code, h]
      have hline_wires : ∀ w ∈ line.code.2, w ≤ m + k := by
        intro w hw
        simp only [Line.code, List.mem_ofFn] at hw
        obtain ⟨a, rfl⟩ := hw
        cases hw' : line.wires a with
        | input i => simp only [Wire.toNat]; omega
        | gate j => simp only [Wire.toNat]; omega
      have hlen_list_nat : ∀ (l : List ℕ), l.length ≤ 2 → (∀ w ∈ l, w ≤ m + k) →
          (encList encNat l).length ≤ 4 * (m + k) + 6 := by
        intro l hl hw
        match l with
        | [] => simp [encList_nil]
        | [a] =>
          simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil]
          have := hlen_nat a
          have := hw a (by simp)
          omega
        | [a, b] =>
          simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil]
          have := hlen_nat a; have := hlen_nat b
          have := hw a (by simp); have := hw b (by simp)
          omega
        | _ :: _ :: _ :: _ => simp at hl
      have hgate_len : (Boolean.encGate line.code).length ≤ 4 * (m + k) + 15 := by
        change (encPair Boolean.encOp (encList encNat) line.code).length ≤ _
        rw [length_encPair]
        have := hlen_op line.code.1
        have := hlen_list_nat line.code.2 hline_code hline_wires
        omega
      have happ_len : ∀ (l : List (Op × List ℕ)) (g : Op × List ℕ),
          (encList Boolean.encGate (l ++ [g])).length =
            (encList Boolean.encGate l).length + (2 * (Boolean.encGate g).length + 1) := by
        intro l g
        induction l with
        | nil => simp [encList_cons, encList_nil, length_frame]
        | cons x xs ihx =>
          simp only [List.cons_append, encList_cons, List.length_append, ihx]; omega
      rw [happ_len]
      calc (encList Boolean.encGate p.code).length + (2 * (Boolean.encGate line.code).length + 1)
          ≤ k * (16 * (m + k) + 32) + (2 * (4 * (m + k) + 15) + 1) := by omega
        _ ≤ (k + 1) * (16 * (m + (k + 1)) + 32) := by nlinarith
  have hlen_circuit (m : ℕ) (c : Circuit Boolean.signature m 1) :
      (Boolean.encCircuit 1 ⟨m, c⟩).length ≤
        2 * m + 1 + 2 * (c.size * (16 * (m + c.size) + 32)) + 1 + 2 * (m + c.size) + 1 := by
    rw [Boolean.encCircuit_apply, length_encPair]
    change 2 * (encUnary m).length + 1 +
      (encPair (encList Boolean.encGate) (encList encNat) c.code).length ≤ _
    rw [length_encPair, encUnary_apply, List.length_replicate]
    have hp := hlen_prog m c.size c.program
    have hout : (encList encNat c.code.2).length ≤ 2 * (m + c.size) + 1 := by
      have hc2 : c.code.2 = [(c.outputs 0).toNat] := by
        simp [Circuit.code, List.ofFn_succ, List.ofFn_zero]
      rw [hc2, encList_cons, encList_nil, List.length_append, length_frame, List.length_nil]
      have hw : (c.outputs 0).toNat ≤ m + c.size := by
        cases h0 : c.outputs 0 with
        | input i => simp only [Wire.toNat]; omega
        | gate j => simp only [Wire.toNat]; omega
      have := hlen_nat (c.outputs 0).toNat
      omega
    have hc1 : c.code.1 = c.program.code := rfl
    rw [hc1]
    omega
  rw [polynomiallyBounded_iff_le]
  let D := max d1 d2
  refine ⟨64 * (c1 + c2 + 1) * (c1 + c2 + 1) + 100, 2 * D, fun lam => ?_⟩
  have hn' : n lam ≤ c1 * (lam + 1) ^ D :=
    (h1 lam).trans (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have hs' : (C lam).size ≤ c2 * (lam + 1) ^ D :=
    (h2 lam).trans (Nat.mul_le_mul_left c2 (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  have hpow : (lam + 1) ^ D ≤ (lam + 1) ^ (2 * D) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h1p : 1 ≤ (lam + 1) ^ (2 * D) := one_le_pow₀ (by omega)
  have hsq : ((lam + 1) ^ D) * ((lam + 1) ^ D) = (lam + 1) ^ (2 * D) := by
    rw [← pow_add, two_mul]
  have hlc := hlen_circuit (n lam) (C lam)
  set P := (lam + 1) ^ D
  have hsum_le : n lam + (C lam).size ≤ (c1 + c2) * P := by nlinarith
  have hprod_le : (C lam).size * (n lam + (C lam).size) ≤ (c1 + c2) * (c1 + c2) * (P * P) := by
    calc (C lam).size * (n lam + (C lam).size)
        ≤ (c2 * P) * ((c1 + c2) * P) := Nat.mul_le_mul hs' hsum_le
      _ ≤ ((c1 + c2) * P) * ((c1 + c2) * P) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (c1 + c2) * (c1 + c2) * (P * P) := by ring
  rw [hsq] at hprod_le
  nlinarith

/-! ### `(X, Y, Z)`-Obfuscation Schemes (`def:qiO`, `def:variant_qiO`, `def:diO`) -/

/-- A classical-encoding obfuscation scheme (`Z = .C`) with mode `(X, Y)`. When `X = .C`, `obf`
is certified PPT; when `Y = .C`, `eval` is certified PPT. -/
structure ClassicalEncObf (X Y : Mode) where
  /-- Workspace qubit width for `obf` as a function of `(lam, C.1, C.2.size)`. -/
  obfWidth : ℕ → ℕ → ℕ → ℕ
  /-- Strict oracle PPT obfuscation controller taking `(lam, C)` and outputting classical `obfC`. -/
  obfProgram : ℕ × BoolCircuit → WordOracleComp DeviceOp (List Bool)
  /-- `obfWidth` is computable in unary polynomial time. -/
  polyTime_obfWidth : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => obfWidth p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) encUnary) encUnary
  /-- `obfProgram` is strict oracle PPT. -/
  obfOraclePPT : IsOraclePPTOn (encPair encUnary (Boolean.encCircuit 1)) encBits obfProgram
  /-- Evaluation QPT algorithm taking `encPair encBits encBits (obfC, x)` and outputting a bit. -/
  eval : ClassicalQPT
  /-- Classical PPT certificate for `obf` when `X = .C`. -/
  obfPPT : X = .C → ∃ P : ℕ × BoolCircuit → ProbComp (List Bool),
    IsPPTOn (encPair encUnary (Boolean.encCircuit 1)) encBits P ∧
    ∀ lam C,
      (ProbOracleComp.runWith (qHandler (obfWidth lam C.1 C.2.size)) (obfProgram (lam, C))
        (zeroDevice (obfWidth lam C.1 C.2.size))).map Prod.fst = ProbComp.eval (P (lam, C))
  /-- Classical PPT certificate for `eval` when `Y = .C`. -/
  evalPPT : Y = .C → ∃ P : List Bool × List Bool → ProbComp (List Bool),
    IsPPTOn (encPair encBits encBits) encBits P ∧
    ∀ obfC x, eval.eval (encPair encBits encBits (obfC, x)) = ProbComp.eval (P (obfC, x))

namespace ClassicalEncObf

/-- Obfuscate a circuit `C` at security parameter `lam`. -/
noncomputable def obfEval {X Y : Mode} (O : ClassicalEncObf X Y) (lam : ℕ) (C : BoolCircuit) :
    PMF (List Bool) :=
  (ProbOracleComp.runWith (qHandler (O.obfWidth lam C.1 C.2.size)) (O.obfProgram (lam, C))
    (zeroDevice (O.obfWidth lam C.1 C.2.size))).map Prod.fst

/-- Semantic unfolding of `ClassicalEncObf.obfEval`. -/
theorem obfEval_eq {X Y : Mode} (O : ClassicalEncObf X Y) (lam : ℕ) (C : BoolCircuit) :
    O.obfEval lam C =
      (ProbOracleComp.runWith (qHandler (O.obfWidth lam C.1 C.2.size)) (O.obfProgram (lam, C))
        (zeroDevice (O.obfWidth lam C.1 C.2.size))).map Prod.fst := by rfl

/-- Evaluate a classical obfuscated circuit `obfC` on bit string `x`. -/
noncomputable def evalBit {X Y : Mode} (O : ClassicalEncObf X Y) (obfC x : List Bool) :
    PMF Bool :=
  O.eval.evalBit (encPair encBits encBits (obfC, x))

/-- Semantic unfolding of `ClassicalEncObf.evalBit`. -/
theorem evalBit_eq {X Y : Mode} (O : ClassicalEncObf X Y) (obfC x : List Bool) :
    O.evalBit obfC x = O.eval.evalBit (encPair encBits encBits (obfC, x)) := by rfl

/-- Boyle–Chung–Pass `2|C| + 4n + 8` padding wrapper for `ClassicalEncObf`. -/
def pad {X Y : Mode} (O : ClassicalEncObf X Y) : ClassicalEncObf X Y where
  obfWidth lam n s := O.obfWidth lam n (2 * s + 4 * n + 8)
  obfProgram p := O.obfProgram (p.1, p.2.padDiO)
  polyTime_obfWidth := by
    have hp1 := ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary
    have hlam := (ComputableInPolyTime.fst encUnary encUnary).comp hp1
    have hn := (ComputableInPolyTime.snd encUnary encUnary).comp hp1
    have hs := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
    have hpadSz :=
      (((ComputableInPolyTime.const 2).unary_mul' hs).unary_add'
        ((ComputableInPolyTime.const 4).unary_mul' hn)).unary_add' (.const 8)
    exact O.polyTime_obfWidth.comp ((hlam.prod hn).prod hpadSz)
  obfOraclePPT :=
    O.obfOraclePPT.preprocess
      ((ComputableInPolyTime.fst encUnary (Boolean.encCircuit 1)).prod
        (computableInPolyTime_padDiO.comp
          (ComputableInPolyTime.snd encUnary (Boolean.encCircuit 1))))
  eval := O.eval
  obfPPT hX := by
    obtain ⟨P, hP, hPeval⟩ := O.obfPPT hX
    have hcomp : IsPPTOn (encPair encUnary (Boolean.encCircuit 1)) encBits
        (fun p : ℕ × BoolCircuit => P (p.1, p.2.padDiO)) :=
      ((((ComputableInPolyTime.fst encUnary (Boolean.encCircuit 1)).prod
          (computableInPolyTime_padDiO.comp
            (ComputableInPolyTime.snd encUnary (Boolean.encCircuit 1)))).isPPTOn).bind hP).congr
        fun p => by simp
    refine ⟨fun p => P (p.1, p.2.padDiO), hcomp, fun lam C => ?_⟩
    have hsz : C.padDiO.2.size = 2 * C.2.size + 4 * C.1 + 8 := C.size_padDiO
    have h := hPeval lam C.padDiO
    rw [hsz] at h
    exact h
  evalPPT := O.evalPPT

/-- `O.pad.obfEval lam C` equals `O.obfEval lam C.padDiO`. -/
@[simp] theorem obfEval_pad {X Y : Mode} (O : ClassicalEncObf X Y) (lam : ℕ) (C : BoolCircuit) :
    O.pad.obfEval lam C = O.obfEval lam C.padDiO := by
  rw [obfEval_eq, obfEval_eq]
  dsimp only [pad]
  rw [C.size_padDiO, BoolCircuit.padDiO_fst]

/-- Simultaneous all-inputs correctness (`def:qiO`, `def_obf.tex:12-20`) for `ClassicalEncObf`. -/
@[expose] def IsCorrect {X Y : Mode} (O : ClassicalEncObf X Y) : Prop :=
  ∀ (n : ℕ → ℕ) (C : ∀ lam, Circuit Boolean.signature (n lam) 1),
    PolynomiallyBounded n →
    PolynomiallyBounded (fun lam => (C lam).size) →
    ∀ p : Polynomial ℕ, ∃ N : ℕ, ∀ lam ≥ N,
      1 - 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
        ((O.obfEval lam ⟨n lam, C lam⟩).toOuterMeasure
          { obfC | ∀ x : BitString (n lam),
            1 - 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
              (O.evalBit obfC (List.ofFn x) ((C lam).eval Boolean.interpretation x 0)).toReal }
        ).toReal

/-- Non-uniform QPT same-size iO security (`def:qiO`, `def_obf.tex:21-29`) for `ClassicalEncObf`. -/
@[expose] def IsIOSecure {X Y : Mode} (O : ClassicalEncObf X Y) : Prop :=
  ∀ (n : ℕ → ℕ) (C₀ C₁ : ∀ lam, Circuit Boolean.signature (n lam) 1),
    PolynomiallyBounded n →
    PolynomiallyBounded (fun lam => (C₀ lam).size) →
    (∀ lam, (C₀ lam).size = (C₁ lam).size) →
    (∀ lam x, (C₀ lam).eval Boolean.interpretation x 0 =
      (C₁ lam).eval Boolean.interpretation x 0) →
    ∀ A : NonUniformQPT, Negligible fun lam =>
      Real.toNNReal
        |(((O.obfEval lam ⟨n lam, C₀ lam⟩).bind fun obfC =>
            A.evalBit lam obfC (QuantumState.zero 0)) true).toReal -
         (((O.obfEval lam ⟨n lam, C₁ lam⟩).bind fun obfC =>
            A.evalBit lam obfC (QuantumState.zero 0)) true).toReal|

/-- An `(X, Y, C)`-iO scheme (`IsCorrect ∧ IsIOSecure`) for `ClassicalEncObf`. -/
@[expose] def IsIO {X Y : Mode} (O : ClassicalEncObf X Y) : Prop :=
  O.IsCorrect ∧ O.IsIOSecure

/-- Single-point diO extractability (`def:diO`, `def_obf.tex:64-82`) for `ClassicalEncObf`. -/
@[expose] def IsSinglePointDiOSecure {X Y : Mode} (O : ClassicalEncObf X Y) : Prop :=
  ∀ (A : ClassicalQPT) (p : Polynomial ℕ),
    ∃ (Ext : ClassicalQPT) (q : Polynomial ℕ),
      ∀ (n : ℕ → ℕ) (C₀ C₁ : ∀ lam, Circuit Boolean.signature (n lam) 1),
        PolynomiallyBounded n →
        PolynomiallyBounded (fun lam => (C₀ lam).size) →
        (∀ lam, (C₀ lam).size = (C₁ lam).size) →
        (∀ lam (x y : BitString (n lam)),
          (C₀ lam).eval Boolean.interpretation x 0 ≠ (C₁ lam).eval Boolean.interpretation x 0 →
          (C₀ lam).eval Boolean.interpretation y 0 ≠ (C₁ lam).eval Boolean.interpretation y 0 →
          x = y) →
        ∀ (z : ℕ → List Bool), PolynomiallyBounded (fun lam => (z lam).length) →
        ∃ N : ℕ, ∀ lam ≥ N,
          (1 / 2 : ℝ) + 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
            (1 / 2 : ℝ) * (1 - (((O.obfEval lam ⟨n lam, C₀ lam⟩).bind fun obfC =>
              A.evalBit (encPair encUnary (encPair encBits
                (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits)))
                (lam, (obfC, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, z lam)))))) true).toReal) +
            (1 / 2 : ℝ) * (((O.obfEval lam ⟨n lam, C₁ lam⟩).bind fun obfC =>
              A.evalBit (encPair encUnary (encPair encBits
                (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits)))
                (lam, (obfC, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, z lam)))))) true).toReal →
          1 / (((q.eval lam : ℕ) : ℝ) + 1) ≤
            ((Ext.eval (encPair encUnary
                (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
                (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, z lam))))).toOuterMeasure
              { w | ∃ x : BitString (n lam), w = List.ofFn x ∧
                (C₀ lam).eval Boolean.interpretation x 0 ≠
                  (C₁ lam).eval Boolean.interpretation x 0 }).toReal

end ClassicalEncObf

/-- A quantum-encoding obfuscation scheme (`(Q, Q, Q)`-obfuscator, `def:qiO`).
Its output qubit count `outWidth lam n s` depends only on `(lam, C.1, C.2.size)` so that
same-size circuits always produce states of identical dimension. -/
structure QuantumEncObf where
  /-- Total workspace qubit count for `obf` as a function of `(lam, C.1, C.2.size)`. -/
  width : ℕ → ℕ → ℕ → ℕ
  /-- Output register qubit count for `obf` as a function of `(lam, C.1, C.2.size)`. -/
  outWidth : ℕ → ℕ → ℕ → ℕ
  /-- Strict oracle PPT controller preparing the obfuscated state on `[0, outWidth)`. -/
  program : ℕ × BoolCircuit → WordOracleComp DeviceOp Unit
  /-- `width` is computable in unary polynomial time. -/
  polyTime_width : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => width p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) encUnary) encUnary
  /-- `outWidth` is computable in unary polynomial time. -/
  polyTime_outWidth : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => outWidth p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) encUnary) encUnary
  /-- Output register fits inside workspace. -/
  outWidth_le : ∀ lam n s, outWidth lam n s ≤ width lam n s
  /-- Obfuscator controller is strict oracle PPT. -/
  oraclePPT : IsOraclePPTOn (encPair encUnary (Boolean.encCircuit 1)) encUnit program
  /-- Quantum evaluation algorithm taking classical input `x` and quantum state `obfC`. -/
  eval : QuantumInputQPT

namespace QuantumEncObf

/-- Obfuscate a circuit `C` at security parameter `lam`, returning a distribution over
`outWidth lam C.1 C.2.size`-qubit quantum states. -/
noncomputable def obfEval (O : QuantumEncObf) (lam : ℕ) (C : BoolCircuit) :
    PMF (QuantumState (O.outWidth lam C.1 C.2.size)) :=
  (ProbOracleComp.runWith (qHandler (O.width lam C.1 C.2.size)) (O.program (lam, C))
    (zeroDevice (O.width lam C.1 C.2.size))).map
    (fun p => (deviceToQuantumState p.2).traceSuffix (O.outWidth_le lam C.1 C.2.size))

/-- Semantic unfolding of `QuantumEncObf.obfEval`. -/
theorem obfEval_eq (O : QuantumEncObf) (lam : ℕ) (C : BoolCircuit) :
    O.obfEval lam C =
      (ProbOracleComp.runWith (qHandler (O.width lam C.1 C.2.size)) (O.program (lam, C))
        (zeroDevice (O.width lam C.1 C.2.size))).map
        (fun p => (deviceToQuantumState p.2).traceSuffix (O.outWidth_le lam C.1 C.2.size)) := by
  rfl

/-- Evaluate a quantum obfuscated circuit `ρ` on classical input `x`. -/
noncomputable def evalBit (O : QuantumEncObf) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    PMF Bool :=
  O.eval.evalBit x ρ

/-- Semantic unfolding of `QuantumEncObf.evalBit`. -/
theorem evalBit_eq (O : QuantumEncObf) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    O.evalBit x ρ = O.eval.evalBit x ρ := by rfl

/-- Boyle–Chung–Pass `2|C| + 4n + 8` padding wrapper for `QuantumEncObf`. -/
def pad (O : QuantumEncObf) : QuantumEncObf where
  width lam n s := O.width lam n (2 * s + 4 * n + 8)
  outWidth lam n s := O.outWidth lam n (2 * s + 4 * n + 8)
  program p := O.program (p.1, p.2.padDiO)
  polyTime_width := by
    have hp1 := ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary
    have hlam := (ComputableInPolyTime.fst encUnary encUnary).comp hp1
    have hn := (ComputableInPolyTime.snd encUnary encUnary).comp hp1
    have hs := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
    have hpadSz :=
      (((ComputableInPolyTime.const 2).unary_mul' hs).unary_add'
        ((ComputableInPolyTime.const 4).unary_mul' hn)).unary_add' (.const 8)
    exact O.polyTime_width.comp ((hlam.prod hn).prod hpadSz)
  polyTime_outWidth := by
    have hp1 := ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary
    have hlam := (ComputableInPolyTime.fst encUnary encUnary).comp hp1
    have hn := (ComputableInPolyTime.snd encUnary encUnary).comp hp1
    have hs := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
    have hpadSz :=
      (((ComputableInPolyTime.const 2).unary_mul' hs).unary_add'
        ((ComputableInPolyTime.const 4).unary_mul' hn)).unary_add' (.const 8)
    exact O.polyTime_outWidth.comp ((hlam.prod hn).prod hpadSz)
  outWidth_le lam n s := O.outWidth_le lam n (2 * s + 4 * n + 8)
  oraclePPT :=
    O.oraclePPT.preprocess
      ((ComputableInPolyTime.fst encUnary (Boolean.encCircuit 1)).prod
        (computableInPolyTime_padDiO.comp
          (ComputableInPolyTime.snd encUnary (Boolean.encCircuit 1))))
  eval := O.eval

/-- `O.pad.obfEval lam C` equals `O.obfEval lam C.padDiO` up to the definitional size equality. -/
theorem obfEval_pad (O : QuantumEncObf) (lam : ℕ) (C : BoolCircuit) :
    (O.pad.obfEval lam C).map (QuantumState.cast (by
      change O.outWidth lam C.1 (2 * C.2.size + 4 * C.1 + 8) =
        O.outWidth lam C.padDiO.1 C.padDiO.2.size
      rw [C.size_padDiO, BoolCircuit.padDiO_fst])) = O.obfEval lam C.padDiO := by
  have hcast : ∀ {n₁ s₁ n₂ s₂ : ℕ} (hn : n₁ = n₂) (hs : s₁ = s₂)
      (P : WordOracleComp DeviceOp Unit),
      ((ProbOracleComp.runWith (qHandler (O.width lam n₁ s₁)) P
          (zeroDevice (O.width lam n₁ s₁))).map
        (fun p => (deviceToQuantumState p.2).traceSuffix (O.outWidth_le lam n₁ s₁))).map
        (QuantumState.cast (by subst hn; subst hs; rfl)) =
      (ProbOracleComp.runWith (qHandler (O.width lam n₂ s₂)) P
          (zeroDevice (O.width lam n₂ s₂))).map
        (fun p => (deviceToQuantumState p.2).traceSuffix (O.outWidth_le lam n₂ s₂)) := by
    intro n₁ s₁ n₂ s₂ hn hs P
    subst hn; subst hs
    have hcid : QuantumState.cast (rfl : O.outWidth lam n₁ s₁ = O.outWidth lam n₁ s₁) = id :=
      funext fun ρ => QuantumState.cast_rfl ρ
    rw [hcid, PMF.map_id]
  rw [obfEval_eq, obfEval_eq]
  exact hcast rfl C.size_padDiO.symm (O.program (lam, C.padDiO))

/-- Simultaneous all-inputs correctness (`def:qiO`, `def_obf.tex:12-20`) for `QuantumEncObf`. -/
@[expose] def IsCorrect (O : QuantumEncObf) : Prop :=
  ∀ (n : ℕ → ℕ) (C : ∀ lam, Circuit Boolean.signature (n lam) 1),
    PolynomiallyBounded n →
    PolynomiallyBounded (fun lam => (C lam).size) →
    ∀ p : Polynomial ℕ, ∃ N : ℕ, ∀ lam ≥ N,
      1 - 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
        ((O.obfEval lam ⟨n lam, C lam⟩).toOuterMeasure
          { ρ | ∀ x : BitString (n lam),
            1 - 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
              (O.evalBit (List.ofFn x) ρ ((C lam).eval Boolean.interpretation x 0)).toReal }
        ).toReal

/-- Non-uniform QPT same-size iO security (`def:qiO`, `def_obf.tex:21-29`) for `QuantumEncObf`. -/
@[expose] def IsIOSecure (O : QuantumEncObf) : Prop :=
  ∀ (n : ℕ → ℕ) (C₀ C₁ : ∀ lam, Circuit Boolean.signature (n lam) 1),
    PolynomiallyBounded n →
    PolynomiallyBounded (fun lam => (C₀ lam).size) →
    (∀ lam, (C₀ lam).size = (C₁ lam).size) →
    (∀ lam x, (C₀ lam).eval Boolean.interpretation x 0 =
      (C₁ lam).eval Boolean.interpretation x 0) →
    ∀ A : NonUniformQPT, Negligible fun lam =>
      Real.toNNReal
        |(((O.obfEval lam ⟨n lam, C₀ lam⟩).bind fun ρ => A.evalBit lam [] ρ) true).toReal -
         (((O.obfEval lam ⟨n lam, C₁ lam⟩).bind fun ρ => A.evalBit lam [] ρ) true).toReal|

/-- A `(Q, Q, Q)`-iO scheme (`IsCorrect ∧ IsIOSecure`) for `QuantumEncObf`. -/
@[expose] def IsIO (O : QuantumEncObf) : Prop :=
  O.IsCorrect ∧ O.IsIOSecure

/-- Single-point diO extractability (`def:diO`, `def_obf.tex:64-82`) for `QuantumEncObf`. -/
@[expose] def IsSinglePointDiOSecure (O : QuantumEncObf) : Prop :=
  ∀ (A : QuantumInputQPT) (p : Polynomial ℕ),
    ∃ (Ext : ClassicalQPT) (q : Polynomial ℕ),
      ∀ (n : ℕ → ℕ) (C₀ C₁ : ∀ lam, Circuit Boolean.signature (n lam) 1),
        PolynomiallyBounded n →
        PolynomiallyBounded (fun lam => (C₀ lam).size) →
        (∀ lam, (C₀ lam).size = (C₁ lam).size) →
        (∀ lam (x y : BitString (n lam)),
          (C₀ lam).eval Boolean.interpretation x 0 ≠ (C₁ lam).eval Boolean.interpretation x 0 →
          (C₀ lam).eval Boolean.interpretation y 0 ≠ (C₁ lam).eval Boolean.interpretation y 0 →
          x = y) →
        ∀ (z : ℕ → List Bool), PolynomiallyBounded (fun lam => (z lam).length) →
        ∃ N : ℕ, ∀ lam ≥ N,
          (1 / 2 : ℝ) + 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
            (1 / 2 : ℝ) * (1 - (((O.obfEval lam ⟨n lam, C₀ lam⟩).bind fun ρ =>
              A.evalBit (encPair encUnary
                (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
                (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, z lam)))) ρ) true).toReal) +
            (1 / 2 : ℝ) * (((O.obfEval lam ⟨n lam, C₁ lam⟩).bind fun ρ =>
              A.evalBit (encPair encUnary
                (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
                (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, z lam)))) ρ) true).toReal →
          1 / (((q.eval lam : ℕ) : ℝ) + 1) ≤
            ((Ext.eval (encPair encUnary
                (encPair (Boolean.encCircuit 1) (encPair (Boolean.encCircuit 1) encBits))
                (lam, (⟨n lam, C₀ lam⟩, (⟨n lam, C₁ lam⟩, z lam))))).toOuterMeasure
              { w | ∃ x : BitString (n lam), w = List.ofFn x ∧
                (C₀ lam).eval Boolean.interpretation x 0 ≠
                  (C₁ lam).eval Boolean.interpretation x 0 }).toReal

end QuantumEncObf

/-- Unified `(X, Y, Z)`-obfuscation scheme for classical circuits (`def_obf.tex:44-56`).
When `Z = .Q`, `X = .Q ∧ Y = .Q` is required because classical algorithms cannot output or input
quantum states (`def_obf.tex:53`). -/
@[expose] def ObfScheme (X Y Z : Mode) : Type :=
  match Z with
  | .C => ClassicalEncObf X Y
  | .Q => PLift (X = .Q ∧ Y = .Q) × QuantumEncObf

namespace ObfScheme

/-- Standard Boyle–Chung–Pass `2|C| + 4n + 8` padding wrapper for any `(X, Y, Z)`-scheme. -/
@[expose] def pad {X Y Z : Mode} : ObfScheme X Y Z → ObfScheme X Y Z :=
  match Z with
  | .C => fun O => ClassicalEncObf.pad O
  | .Q => fun O => (O.1, QuantumEncObf.pad O.2)

/-- Correctness of an `(X, Y, Z)`-obfuscation scheme. -/
@[expose] def IsCorrect {X Y Z : Mode} : ObfScheme X Y Z → Prop :=
  match Z with
  | .C => ClassicalEncObf.IsCorrect
  | .Q => fun O => O.2.IsCorrect

/-- Non-uniform QPT iO security of an `(X, Y, Z)`-obfuscation scheme. -/
@[expose] def IsIOSecure {X Y Z : Mode} : ObfScheme X Y Z → Prop :=
  match Z with
  | .C => ClassicalEncObf.IsIOSecure
  | .Q => fun O => O.2.IsIOSecure

/-- An `(X, Y, Z)`-iO for classical circuits (`def:qiO`, `def:variant_qiO`). -/
@[expose] def IsIO {X Y Z : Mode} (O : ObfScheme X Y Z) : Prop :=
  O.IsCorrect ∧ O.IsIOSecure

/-- Single-point diO extractability of an `(X, Y, Z)`-obfuscation scheme (`def:diO`). -/
@[expose] def IsSinglePointDiOSecure {X Y Z : Mode} : ObfScheme X Y Z → Prop :=
  match Z with
  | .C => ClassicalEncObf.IsSinglePointDiOSecure
  | .Q => fun O => O.2.IsSinglePointDiOSecure

/-- An `(X, Y, Z)`-single-point diO for classical circuits (`def:diO`). -/
@[expose] def IsSinglePointDiO {X Y Z : Mode} (O : ObfScheme X Y Z) : Prop :=
  O.IsCorrect ∧ O.IsSinglePointDiOSecure

/-- Helper: padding a polynomial-size family preserves polynomial size. -/
private theorem polyBounded_padDiO_size {n : ℕ → ℕ}
    (C : ∀ lam, Circuit Boolean.signature (n lam) 1)
    (hn : PolynomiallyBounded n)
    (hs : PolynomiallyBounded (fun lam => (C lam).size)) :
    PolynomiallyBounded (fun lam => (BoolCircuit.padDiO ⟨n lam, C lam⟩).2.size) := by
  obtain ⟨c1, d1, h1⟩ := polynomiallyBounded_iff_le.mp hn
  obtain ⟨c2, d2, h2⟩ := polynomiallyBounded_iff_le.mp hs
  rw [polynomiallyBounded_iff_le]
  refine ⟨2 * c2 + 4 * c1 + 8, max d1 d2, fun lam => ?_⟩
  rw [BoolCircuit.size_padDiO]
  have h1' := (h1 lam).trans
    (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right (by omega) (le_max_left d1 d2)))
  have h2' := (h2 lam).trans
    (Nat.mul_le_mul_left c2 (Nat.pow_le_pow_right (by omega) (le_max_right d1 d2)))
  have hp : 1 ≤ (lam + 1) ^ max d1 d2 := one_le_pow₀ (by omega)
  nlinarith

/-- Padding preserves `(X, Y, Z)`-iO correctness and security. -/
theorem isIO_pad {X Y Z : Mode} {O : ObfScheme X Y Z} (hO : O.IsIO) : O.pad.IsIO := by
  cases Z with
  | C =>
    dsimp only [ObfScheme] at O
    rcases hO with ⟨hcorr, hsec⟩
    refine ⟨?_, ?_⟩
    · intro n C hn hs p
      obtain ⟨N, hN⟩ := hcorr n
        (fun lam => padCircuit (C lam) (2 * (C lam).size + 4 * n lam + 8)) hn
        (polyBounded_padDiO_size C hn hs) p
      refine ⟨N, fun lam hlam => ?_⟩
      have h := hN lam hlam
      have hev : ∀ x : BitString (n lam),
          (padCircuit (C lam) (2 * (C lam).size + 4 * n lam + 8)).eval Boolean.interpretation x 0 =
            (C lam).eval Boolean.interpretation x 0 :=
        fun x => congrFun (eval_padCircuit (C lam) (2 * (C lam).size + 4 * n lam + 8) x) 0
      change 1 - 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
        (((ClassicalEncObf.pad O).obfEval lam ⟨n lam, C lam⟩).toOuterMeasure
          { obfC | ∀ x : BitString (n lam),
            1 - 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
              (O.evalBit obfC (List.ofFn x) ((C lam).eval Boolean.interpretation x 0)).toReal }
        ).toReal
      rw [ClassicalEncObf.obfEval_pad]
      simpa only [BoolCircuit.padDiO, hev] using h
    · intro n C₀ C₁ hn hs hsize hequiv A
      have h := hsec n (fun lam => (BoolCircuit.padDiO ⟨n lam, C₀ lam⟩).2)
        (fun lam => (BoolCircuit.padDiO ⟨n lam, C₁ lam⟩).2)
        hn (polyBounded_padDiO_size C₀ hn hs)
        (fun lam => by
          rw [BoolCircuit.size_padDiO, BoolCircuit.size_padDiO, hsize lam])
        (fun lam x => by
          change (BoolCircuit.padDiO ⟨n lam, C₀ lam⟩).eval x =
            (BoolCircuit.padDiO ⟨n lam, C₁ lam⟩).eval x
          rw [BoolCircuit.eval_padDiO, BoolCircuit.eval_padDiO]
          exact hequiv lam x)
        A
      change Negligible fun lam =>
        Real.toNNReal
          |((((ClassicalEncObf.pad O).obfEval lam ⟨n lam, C₀ lam⟩).bind fun obfC =>
              A.evalBit lam obfC (QuantumState.zero 0)) true).toReal -
           ((((ClassicalEncObf.pad O).obfEval lam ⟨n lam, C₁ lam⟩).bind fun obfC =>
              A.evalBit lam obfC (QuantumState.zero 0)) true).toReal|
      simp_rw [ClassicalEncObf.obfEval_pad]
      exact h
  | Q =>
    rcases hO with ⟨hcorr, hsec⟩
    refine ⟨?_, ?_⟩
    · intro n C hn hs p
      obtain ⟨N, hN⟩ := hcorr n (fun lam => (BoolCircuit.padDiO ⟨n lam, C lam⟩).2) hn
        (polyBounded_padDiO_size C hn hs) p
      refine ⟨N, fun lam hlam => ?_⟩
      have h := hN lam hlam
      have heq := O.2.obfEval_pad lam ⟨n lam, C lam⟩
      have hcast_eq : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂) (μ : PMF (QuantumState q₁))
          (S₁ : Set (QuantumState q₁)) (S₂ : Set (QuantumState q₂)),
          (∀ ρ, ρ ∈ S₁ ↔ ρ.cast hq ∈ S₂) →
          (μ.toOuterMeasure S₁).toReal = ((μ.map (QuantumState.cast hq)).toOuterMeasure S₂).toReal
          := by
        intro q₁ q₂ hq μ S₁ S₂ hiff
        subst hq
        have : S₁ = S₂ := Set.ext fun ρ => by simpa [QuantumState.cast_rfl] using hiff ρ
        subst this
        have hcid : QuantumState.cast (rfl : q₁ = q₁) = id :=
          funext fun ρ => QuantumState.cast_rfl ρ
        rw [hcid, PMF.map_id]
      have hev : ∀ x : BitString (n lam),
          (BoolCircuit.padDiO ⟨n lam, C lam⟩).2.eval Boolean.interpretation x 0 =
            (C lam).eval Boolean.interpretation x 0 :=
        fun x => BoolCircuit.eval_padDiO ⟨n lam, C lam⟩ x
      have hsame := hcast_eq (by
        change O.2.outWidth lam (n lam) (2 * (C lam).size + 4 * n lam + 8) =
          O.2.outWidth lam (BoolCircuit.padDiO ⟨n lam, C lam⟩).1
            (BoolCircuit.padDiO ⟨n lam, C lam⟩).2.size
        rw [BoolCircuit.size_padDiO, BoolCircuit.padDiO_fst])
        (O.2.pad.obfEval lam ⟨n lam, C lam⟩)
        { ρ | ∀ x : BitString (n lam), 1 - 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
            (O.2.evalBit (List.ofFn x) ρ ((C lam).eval Boolean.interpretation x 0)).toReal }
        { ρ | ∀ x : BitString (n lam), 1 - 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
            (O.2.evalBit (List.ofFn x) ρ
              ((BoolCircuit.padDiO ⟨n lam, C lam⟩).2.eval Boolean.interpretation x 0)).toReal }
        (fun ρ => by
          have hcast_eval : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂) (σ : QuantumState q₁) (x : List Bool),
              O.2.evalBit x (σ.cast hq) = O.2.evalBit x σ := by
            intro q₁ q₂ hq σ x; subst hq; rfl
          simp only [Set.mem_ofPred_eq, hcast_eval, hev])
      change 1 - 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
        ((O.2.pad.obfEval lam ⟨n lam, C lam⟩).toOuterMeasure
          { ρ | ∀ x : BitString (n lam), 1 - 1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
            (O.2.evalBit (List.ofFn x) ρ ((C lam).eval Boolean.interpretation x 0)).toReal }
        ).toReal
      rw [hsame, heq]
      exact h
    · intro n C₀ C₁ hn hs hsize hequiv A
      have h := hsec n (fun lam => (BoolCircuit.padDiO ⟨n lam, C₀ lam⟩).2)
        (fun lam => (BoolCircuit.padDiO ⟨n lam, C₁ lam⟩).2)
        hn (polyBounded_padDiO_size C₀ hn hs)
        (fun lam => by
          rw [BoolCircuit.size_padDiO, BoolCircuit.size_padDiO, hsize lam])
        (fun lam x => by
          change (BoolCircuit.padDiO ⟨n lam, C₀ lam⟩).eval x =
            (BoolCircuit.padDiO ⟨n lam, C₁ lam⟩).eval x
          rw [BoolCircuit.eval_padDiO, BoolCircuit.eval_padDiO]
          exact hequiv lam x)
        A
      have hcast_bind : ∀ (lam : ℕ) (C : BoolCircuit),
          ((O.2.pad.obfEval lam C).bind fun ρ => A.evalBit lam [] ρ) =
          ((O.2.obfEval lam C.padDiO).bind fun ρ => A.evalBit lam [] ρ) := by
        intro lam C
        rw [← O.2.obfEval_pad lam C, PMF.bind_map]
        congr 1; funext ρ
        have : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂) (σ : QuantumState q₁),
            A.evalBit lam [] (σ.cast hq) = A.evalBit lam [] σ := by
          intro q₁ q₂ hq σ; subst hq; rfl
        exact (this _ ρ).symm
      change Negligible fun lam =>
        Real.toNNReal
          |(((O.2.pad.obfEval lam ⟨n lam, C₀ lam⟩).bind fun ρ => A.evalBit lam [] ρ) true).toReal -
           (((O.2.pad.obfEval lam ⟨n lam, C₁ lam⟩).bind fun ρ => A.evalBit lam [] ρ) true).toReal|
      simp_rw [hcast_bind]
      exact h

end ObfScheme

end Papers.arxiv_2506_19542
