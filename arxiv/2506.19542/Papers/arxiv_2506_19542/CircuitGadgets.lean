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

public import Papers.arxiv_2506_19542.Circuits
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives

/-!
# Uniform Classical Circuit Gadgets (`V_λ[x, v]` and `C[pk, r, msg]`)

This module constructs the uniform classical Boolean circuit families required by `thm:main`
(`main_theorem.tex`) and `thm:QCC_QCCC_PKE` (`implication.tex`):

## Main definitions

* `xorConstCircuit`: `m`-gate circuit computing `z ↦ v ⊕ z`.
* `constAndCircuit`: 2-gate circuit computing `b ↦ msg && b`.

## Main results

* `exists_verifierShiftCircuit`: uniform-size circuits `V_λ[x, v](z) = M(x, v ⊕ z)` for `thm:main`.
* `exists_selectMsgCircuit`: uniform-size circuits `C[pk, r, msg](k') = msg && evalDet((pk,r), k')`
  for `thm:QCC_QCCC_PKE`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

private def castCircuit {a b m : ℕ} (h : a = b) (c : Circuit Boolean.signature a m) :
    Circuit Boolean.signature b m := h ▸ c

private theorem size_castCircuit {a b m : ℕ} (h : a = b) (c : Circuit Boolean.signature a m) :
    (castCircuit h c).size = c.size := by
  subst h; rfl

private theorem code_castCircuit {a b m : ℕ} (h : a = b) (c : Circuit Boolean.signature a m) :
    (castCircuit h c).code = c.code := by
  subst h; rfl

private theorem eval_castCircuit {a b m : ℕ} (h : a = b) (c : Circuit Boolean.signature a m)
    (x : BitString b) :
    (castCircuit h c).eval Boolean.interpretation x =
      c.eval Boolean.interpretation (x ∘ Fin.cast h) := by
  subst h; rfl

/-! ### Bit-wise XOR Circuit and Verifier-Shift Circuit (`V_λ[x, v]`) -/

private def xorConstProgram (m : ℕ) (v : List Bool) : (j : ℕ) → j ≤ m →
    Program Boolean.signature m j
  | 0, _ => Program.empty
  | j + 1, hj =>
    let prev := xorConstProgram m v j (by omega)
    let g : Line Boolean.signature m j :=
      if v.getD j false then ⟨Op.not, fun _ => .input ⟨j, by omega⟩⟩
      else ⟨Op.or, fun _ => .input ⟨j, by omega⟩⟩
    prev.gate g

private theorem eval_xorConstProgram (m : ℕ) (v : List Bool) (z : BitString m)
    (j : ℕ) (hj : j ≤ m) (i : Fin j) :
    (xorConstProgram m v j hj).eval Boolean.interpretation z i =
      xor (v.getD i.val false) (z ⟨i.val, by omega⟩) := by
  induction j with
  | zero => exact Fin.elim0 i
  | succ j ih =>
    cases i using Fin.lastCases with
    | last =>
      dsimp only [xorConstProgram]
      rw [Program.eval_gate_last]
      simp only [Fin.val_last]
      cases hv : v.getD j false <;>
        simp [Line.eval, boolean_interpretation_not, boolean_interpretation_or, Wire.elim]
    | cast i =>
      dsimp only [xorConstProgram]
      rw [Program.eval_gate_castSucc]
      exact ih (by omega) i

private theorem code_xorConstProgram (m : ℕ) (v : List Bool) (j : ℕ) (hj : j ≤ m) :
    (xorConstProgram m v j hj).code =
      (List.range j).map fun i =>
        if v.getD i false then (Op.not, [i]) else (Op.or, [i, i]) := by
  induction j with
  | zero => simp [xorConstProgram]
  | succ j ih =>
    simp only [xorConstProgram, Program.code_gate, ih (by omega), List.range_succ, List.map_append,
      List.map_singleton]
    congr 2
    cases hv : v.getD j false <;> simp [Line.code, List.ofFn_succ, Wire.toNat]

/-- Circuit of exact size `m` computing `z ↦ v ⊕ z` on `m`-bit inputs. -/
def xorConstCircuit (m : ℕ) (v : List Bool) : Circuit Boolean.signature m m where
  size := m
  program := xorConstProgram m v m le_rfl
  outputs i := .gate i

/-- Size of `xorConstCircuit m v`. -/
theorem size_xorConstCircuit (m : ℕ) (v : List Bool) : (xorConstCircuit m v).size = m := by
  dsimp [xorConstCircuit]

/-- Evaluation of `xorConstCircuit m v`. -/
theorem eval_xorConstCircuit (m : ℕ) (v : List Bool) (z : BitString m) (i : Fin m) :
    (xorConstCircuit m v).eval Boolean.interpretation z i = xor (v.getD i.val false) (z i) :=
  eval_xorConstProgram m v z m le_rfl i

private theorem code_xorConstCircuit (m : ℕ) (v : List Bool) :
    (xorConstCircuit m v).code =
      ((List.range m).map fun i => if v.getD i false then (Op.not, [i]) else (Op.or, [i, i]),
       (List.range m).map fun i => m + i) := by
  apply Prod.ext
  · exact code_xorConstProgram m v m le_rfl
  · simp only [xorConstCircuit, Circuit.code, Wire.toNat_gate]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp

/-- `xorConstCircuit` code is polynomial-time computable from `(1^m, v)`. -/
theorem computableInPolyTime_xorConstCode {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {v : α → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hv : ComputableInPolyTime v encIn encBits) :
    ComputableInPolyTime (fun a => (xorConstCircuit (m a) (v a)).code)
      encIn Boolean.encCode := by
  have hrange := ComputableInPolyTime.unary_range' hm
  have hgate_step : ComputableInPolyTime
      (fun q : α × ℕ => if (v q.1).getD q.2 false then (Op.not, [q.2]) else (Op.or, [q.2, q.2]))
      (encPair encIn encUnary) Boolean.encGate := by
    have ha := ComputableInPolyTime.fst encIn encUnary
    have hi := ComputableInPolyTime.snd encIn encUnary
    have hcond := ComputableInPolyTime.bitsGetDWithInput (hv.comp ha) hi false
    have hi_b := ComputableInPolyTime.unary_to_binary.comp hi
    have hsing := ComputableInPolyTime.cons' hi_b (.const [])
    have hpair := ComputableInPolyTime.cons' hi_b hsing
    exact ComputableInPolyTime.ite' hcond
      ((ComputableInPolyTime.const Op.not).prod hsing)
      ((ComputableInPolyTime.const Op.or).prod hpair)
  have hgates : ComputableInPolyTime
      (fun a => (List.range (m a)).map fun i =>
        if (v a).getD i false then (Op.not, [i]) else (Op.or, [i, i]))
      encIn (encList Boolean.encGate) :=
    ComputableInPolyTime.mapWith hgate_step (ComputableInPolyTime.id' (encIn := encIn)) hrange
  have hout_step : ComputableInPolyTime (fun q : α × ℕ => m q.1 + q.2)
      (encPair encIn encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((hm.comp (ComputableInPolyTime.fst encIn encUnary)).unary_add'
        (ComputableInPolyTime.snd encIn encUnary))
  have houts : ComputableInPolyTime
      (fun a => (List.range (m a)).map fun i => m a + i)
      encIn (encList encNat) :=
    ComputableInPolyTime.mapWith hout_step (ComputableInPolyTime.id' (encIn := encIn)) hrange
  exact poly_congr (hgates.prod houts)
    (fun a => (code_xorConstCircuit (m a) (v a)).symm)

/-- Transport circuit evaluation across an input-length equality. -/
private theorem eval_circuitFamily_congr {U : (n : ℕ) → Circuit Boolean.signature n 1}
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) {x₁ : BitString n₁} {x₂ : BitString n₂}
    (hx : ∀ i : Fin n₁, x₁ i = x₂ ⟨i.val, by omega⟩) :
    (U n₁).eval Boolean.interpretation x₁ 0 = (U n₂).eval Boolean.interpretation x₂ 0 := by
  subst hn
  congr 1
  funext i
  exact hx i

/-- **Verifier-shift circuit family** `V_λ[x, v](z) = M(x, v ⊕ z)` (`main_theorem.tex:73-83`):
given a deterministic poly-time verifier `M` and poly-time witness length `m`, produces a
poly-time size function `s(λ) ≥ sMin (m λ)`, an unpadded base circuit family `Vbase`, and a
padded circuit family `V` of exact size `s λ = (Vbase λ x v).size + sMin (m λ) + 4 * m λ + 8`
so that `V`, `Z_{m, s}`, `P_{k, s}`, and all zero-hybrids `hybridCircuit Vbase Z t` have exact
size `s λ`. -/
theorem exists_verifierShiftCircuit
    {M : List Bool × List Bool → Bool}
    (hM : ComputableInPolyTime M (encPair encBits encBits) encBool)
    {m : ℕ → ℕ} (hm : ComputableInPolyTime m encUnary encUnary) :
    ∃ (s : ℕ → ℕ)
      (Vbase : (lam : ℕ) → List Bool → List Bool → Circuit Boolean.signature (m lam) 1)
      (V : (lam : ℕ) → List Bool → List Bool → Circuit Boolean.signature (m lam) 1),
      ComputableInPolyTime s encUnary encUnary ∧
      (∀ lam, sMin (m lam) ≤ s lam) ∧
      (∀ lam x v, (Vbase lam x v).size + sMin (m lam) + 4 * m lam + 8 = s lam) ∧
      (∀ lam x v, (V lam x v).size = s lam) ∧
      (∀ lam (x v : List Bool) (z : BitString (m lam)),
        x.length = lam → v.length = m lam →
        (Vbase lam x v).eval Boolean.interpretation z 0 =
          M (x, List.ofFn fun i : Fin (m lam) => xor (v.getD i.val false) (z i))) ∧
      (∀ lam (x v : List Bool) (z : BitString (m lam)),
        x.length = lam → v.length = m lam →
        (V lam x v).eval Boolean.interpretation z 0 =
          M (x, List.ofFn fun i : Fin (m lam) => xor (v.getD i.val false) (z i))) ∧
      ComputableInPolyTime
        (fun p : List Bool × List Bool => (⟨m p.1.length, Vbase p.1.length p.1 p.2⟩ :
          Σ n, Circuit Boolean.signature n 1))
        (encPair encBits encBits) (Boolean.encCircuit 1) ∧
      ComputableInPolyTime
        (fun p : List Bool × List Bool => (⟨m p.1.length, V p.1.length p.1 p.2⟩ :
          Σ n, Circuit Boolean.signature n 1))
        (encPair encBits encBits) (Boolean.encCircuit 1) := by
  obtain ⟨U, hU_poly, hU_eval⟩ := CircuitValue.exists_uniformCircuits hM
  let N (lam : ℕ) : ℕ := 2 * lam + 1 + m lam
  have hN_poly : ComputableInPolyTime N encUnary encUnary :=
    (((ComputableInPolyTime.const 2).unary_mul'
      (ComputableInPolyTime.id' (encIn := encUnary))).unary_add' (.const 1)).unary_add' hm
  let s (lam : ℕ) : ℕ := (2 + (U (N lam)).size + m lam) + sMin (m lam) + 4 * m lam + 8
  have hU_size_poly : ComputableInPolyTime (fun lam => (U (N lam)).size) encUnary encUnary := by
    have hc : ComputableInPolyTime (fun lam => (U (N lam)).code.1) encUnary
        (encList Boolean.encGate) :=
      (ComputableInPolyTime.fst (encList Boolean.encGate) (encList encNat)).comp
        (hU_poly.comp hN_poly)
    exact poly_congr ((ComputableInPolyTime.length Boolean.encGate).comp hc)
      (fun lam => Circuit.length_code_fst (U (N lam)))
  have hs_poly : ComputableInPolyTime s encUnary encUnary :=
    poly_congr
      (((((ComputableInPolyTime.const 2).unary_add' hU_size_poly).unary_add' hm).unary_add'
        (computableInPolyTime_sMin.comp hm)).unary_add'
          (((ComputableInPolyTime.const 4).unary_mul' hm).unary_add' (.const 8)))
      (fun lam => by dsimp [s]; omega)
  let prefBits (lam : ℕ) (x : List Bool) : List Bool :=
    (Turing.MultiTapeTM.frame x ++ List.replicate (2 * lam + 1) false).take (2 * lam + 1)
  have hpref_len (lam : ℕ) (x : List Bool) : (prefBits lam x).length = 2 * lam + 1 := by
    simp [prefBits]
  let Vbase (lam : ℕ) (x v : List Bool) : Circuit Boolean.signature (m lam) 1 :=
    let cPref : Circuit Boolean.signature (m lam) 1 :=
      Boolean.prefixCircuit (prefBits lam x)
        (castCircuit (show N lam = (prefBits lam x).length + m lam by rw [hpref_len]) (U (N lam)))
    cPref.comp (xorConstCircuit (m lam) v)
  let V (lam : ℕ) (x v : List Bool) : Circuit Boolean.signature (m lam) 1 :=
    padCircuit (Vbase lam x v) (s lam)
  have hVbase_size (lam : ℕ) (x v : List Bool) :
      (Vbase lam x v).size = 2 + (U (N lam)).size + m lam := by
    dsimp [Vbase]
    rw [Boolean.size_prefixCircuit, size_castCircuit, size_xorConstCircuit]
    omega
  have hVbase_eval (lam : ℕ) (x v : List Bool) (z : BitString (m lam))
      (hxlen : x.length = lam) (_ : v.length = m lam) :
      (Vbase lam x v).eval Boolean.interpretation z 0 =
        M (x, List.ofFn fun i : Fin (m lam) => xor (v.getD i.val false) (z i)) := by
    dsimp [Vbase]
    rw [Circuit.eval_comp, Boolean.eval_prefixCircuit, eval_castCircuit]
    have hpref_eq : prefBits lam x = Turing.MultiTapeTM.frame x := by
      have hflen : (Turing.MultiTapeTM.frame x).length = 2 * lam + 1 := by
        rw [Turing.MultiTapeTM.length_frame, hxlen]
      simp [prefBits, hflen]
    let w : List Bool := List.ofFn fun i : Fin (m lam) => xor (v.getD i.val false) (z i)
    have henc_len : (encPair encBits encBits (x, w)).length = N lam := by
      rw [length_encPair]
      simp [encBits, N, w, hxlen]
    have hfin_eq :
        Fin.append (fun i : Fin (prefBits lam x).length => (prefBits lam x)[i.val])
          ((xorConstCircuit (m lam) v).eval Boolean.interpretation z) =
        fun i : Fin ((prefBits lam x).length + m lam) =>
          (encPair encBits encBits (x, w))[i.val]'(by
            have := hpref_len lam x; have := henc_len; dsimp [N] at *; omega) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        simp only [Fin.val_castAdd, encPair_apply, encBits, Function.Embedding.coe_refl, id_eq]
        have hjl : j.val < (Turing.MultiTapeTM.frame x).length := by
          rw [← hpref_eq]; exact j.isLt
        rw [List.getElem_append_left hjl]
        simp [hpref_eq]
      · rw [Fin.append_right, eval_xorConstCircuit]
        simp only [Fin.val_natAdd, encPair_apply, encBits, Function.Embedding.coe_refl, id_eq]
        have hge : (Turing.MultiTapeTM.frame x).length ≤ (prefBits lam x).length + j.val := by
          rw [← hpref_eq]; omega
        rw [List.getElem_append_right hge]
        have hsub : (prefBits lam x).length + j.val - (Turing.MultiTapeTM.frame x).length =
            j.val := by
          rw [← hpref_eq]; omega
        simp only [w, hsub, List.getElem_ofFn]
    have hcongr := eval_circuitFamily_congr (U := U) henc_len.symm
      (x₁ := Fin.append (fun i : Fin (prefBits lam x).length => (prefBits lam x)[i.val])
          ((xorConstCircuit (m lam) v).eval Boolean.interpretation z) ∘
          Fin.cast (show N lam = (prefBits lam x).length + m lam by rw [hpref_len]))
      (x₂ := fun i => (encPair encBits encBits (x, w))[i])
      (fun i => by rw [Function.comp_apply, hfin_eq]; rfl)
    rw [hcongr]
    exact hU_eval (x, w)
  have hbase : ComputableInPolyTime
      (fun p : List Bool × List Bool => (⟨m p.1.length, Vbase p.1.length p.1 p.2⟩ :
        Σ n, Circuit Boolean.signature n 1))
      (encPair encBits encBits) (Boolean.encCircuit 1) := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have hv := ComputableInPolyTime.snd encBits encBits
    have hlam := ComputableInPolyTime.length_bits.comp hx
    have hm_x := hm.comp hlam
    have h2lam1 : ComputableInPolyTime (fun p : List Bool × List Bool => 2 * p.1.length + 1)
        (encPair encBits encBits) encUnary :=
      ((ComputableInPolyTime.const 2).unary_mul' hlam).unary_add' (.const 1)
    have hpref : ComputableInPolyTime
        (fun p : List Bool × List Bool => prefBits p.1.length p.1)
        (encPair encBits encBits) encBits := by
      have hfr := ComputableInPolyTime.frame.comp hx
      have hrep : ComputableInPolyTime
          (fun p : List Bool × List Bool => List.replicate (2 * p.1.length + 1) false)
          (encPair encBits encBits) encBits :=
        (bits_encList_polyTime encBool).2.comp
          (ComputableInPolyTime.replicate h2lam1 (.const false))
      exact ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsAppend hfr hrep)
        h2lam1
    have hU_code : ComputableInPolyTime (fun p : List Bool × List Bool => (U (N p.1.length)).code)
        (encPair encBits encBits) Boolean.encCode :=
      (hU_poly.comp hN_poly).comp hlam
    have hm_b := ComputableInPolyTime.unary_to_binary.comp hm_x
    have hpref_code := Boolean.computableInPolyTime_prefixCode hpref hm_b hU_code
    have hxor_code := computableInPolyTime_xorConstCode hm_x hv
    have hcomp := Boolean.computableInPolyTime_compCode hm_b hpref_code hxor_code
    have hcode' : ComputableInPolyTime
        (fun p : List Bool × List Bool => (Vbase p.1.length p.1 p.2).code)
        (encPair encBits encBits) Boolean.encCode :=
      poly_congr hcomp fun p => by
        dsimp [Vbase]
        rw [← Boolean.compCode_code, Boolean.code_prefixCircuit, code_castCircuit]
    exact ComputableInPolyTime.of_enc_eq
      (ComputableInPolyTime.encoding_comp (hm_x.prod hcode'))
      (fun p => Boolean.encCircuit_apply _)
  refine ⟨s, Vbase, V, hs_poly, fun lam => by dsimp [s]; omega,
    fun lam x v => by rw [hVbase_size], ?_, hVbase_eval, ?_, hbase, ?_⟩
  · intro lam x v
    exact size_padCircuit_of_le (Vbase lam x v) (by rw [hVbase_size]; dsimp [s]; omega)
  · intro lam x v z hxlen hvlen
    rw [eval_padCircuit]
    exact hVbase_eval lam x v z hxlen hvlen
  · have hlam := ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encBits)
    exact computableInPolyTime_padCircuit hbase (hs_poly.comp hlam)

/-! ### Message-Selector Circuit Family (`C[pk, r, msg]`) -/

/-- Single-bit AND-with-constant circuit `b ↦ msg && b` of exact size `2`. -/
def constAndCircuit (msg : Bool) : Circuit Boolean.signature 1 1 where
  size := 2
  program :=
    (Program.empty.gate ⟨Op.const msg, fun a => Fin.elim0 a⟩).gate
      ⟨Op.and, fun a => if a.val = 0 then .gate ⟨0, by omega⟩ else .input ⟨0, by omega⟩⟩
  outputs _ := .gate ⟨1, by omega⟩

/-- Size of `constAndCircuit msg`. -/
theorem size_constAndCircuit (msg : Bool) : (constAndCircuit msg).size = 2 := by
  dsimp [constAndCircuit]

/-- Evaluation of `constAndCircuit msg`. -/
theorem eval_constAndCircuit (msg : Bool) (x : BitString 1) :
    (constAndCircuit msg).eval Boolean.interpretation x 0 = (msg && x 0) := by
  cases msg <;> cases h : x 0 <;>
    (simp [constAndCircuit, Circuit.eval, Program.trace, Program.eval, Line.eval,
      boolean_interpretation_const, boolean_interpretation_and, Wire.elim, h]; rfl)

/-- **Message-selector circuit family** `C[pk, r, msg](k') = msg && evalDet((pk, r), k')`
used in the $(\QQ, \CC, \CC)$-iO to QCCC PKE construction (`implication.tex:173-198`). -/
theorem exists_selectMsgCircuit
    {evalDet : (List Bool × List Bool) × List Bool → Bool}
    (heval : ComputableInPolyTime evalDet (encPair (encPair encBits encBits) encBits) encBool)
    {m Bpref : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hBpref : ComputableInPolyTime Bpref encUnary encUnary) :
    ∃ (s' : ℕ → ℕ)
      (C : (lam : ℕ) → List Bool → List Bool → Bool → Circuit Boolean.signature (m lam) 1),
      ComputableInPolyTime s' encUnary encUnary ∧
      (∀ lam, sMin (m lam) ≤ s' lam) ∧
      (∀ lam pk r msg, (C lam pk r msg).size = s' lam) ∧
      (∀ lam (pk r : List Bool) (msg : Bool) (k' : BitString (m lam)),
        (encPair encBits encBits (pk, r)).length ≤ Bpref lam →
        (C lam pk r msg).eval Boolean.interpretation k' 0 =
          (msg && evalDet ((pk, r), List.ofFn k'))) ∧
      ComputableInPolyTime
        (fun q : (ℕ × (List Bool × List Bool)) × Bool =>
          (⟨m q.1.1, C q.1.1 q.1.2.1 q.1.2.2 q.2⟩ : Σ n, Circuit Boolean.signature n 1))
        (encPair (encPair encUnary (encPair encBits encBits)) encBool) (Boolean.encCircuit 1) := by
  let evalPadded : List Bool × List Bool → Bool := fun p =>
    let inner := unframe p.1
    evalDet ((unframe inner, dropFrame inner), p.2)
  have hevalPadded : ComputableInPolyTime evalPadded (encPair encBits encBits) encBool := by
    have hp1 := ComputableInPolyTime.fst encBits encBits
    have hp2 := ComputableInPolyTime.snd encBits encBits
    have hinner := ComputableInPolyTime.unframe.comp hp1
    have hpk := ComputableInPolyTime.unframe.comp hinner
    have hr := ComputableInPolyTime.dropFrame.comp hinner
    exact heval.comp ((hpk.prod hr).prod hp2)
  obtain ⟨U, hU_poly, hU_eval⟩ := CircuitValue.exists_uniformCircuits hevalPadded
  let Lpad (lam : ℕ) : ℕ := 2 * Bpref lam + 1
  let Lframe (lam : ℕ) : ℕ := 2 * Lpad lam + 1
  let N (lam : ℕ) : ℕ := Lframe lam + m lam
  have hLpad_poly : ComputableInPolyTime Lpad encUnary encUnary :=
    ((ComputableInPolyTime.const 2).unary_mul' hBpref).unary_add' (.const 1)
  have hLframe_poly : ComputableInPolyTime Lframe encUnary encUnary :=
    ((ComputableInPolyTime.const 2).unary_mul' hLpad_poly).unary_add' (.const 1)
  have hN_poly : ComputableInPolyTime N encUnary encUnary := hLframe_poly.unary_add' hm
  have hU_size_poly : ComputableInPolyTime (fun lam => (U (N lam)).size) encUnary encUnary := by
    have hc := (ComputableInPolyTime.fst (encList Boolean.encGate) (encList encNat)).comp
      (hU_poly.comp hN_poly)
    exact poly_congr ((ComputableInPolyTime.length Boolean.encGate).comp hc)
      (fun lam => Circuit.length_code_fst (U (N lam)))
  let s' (lam : ℕ) : ℕ := max (sMin (m lam)) (2 + (U (N lam)).size + 2)
  have hs'_poly : ComputableInPolyTime s' encUnary encUnary := by
    have h1 := computableInPolyTime_sMin.comp hm
    have h2 := ((ComputableInPolyTime.const 2).unary_add' hU_size_poly).unary_add' (.const 2)
    exact poly_congr (ComputableInPolyTime.ite' (h1.unary_le' h2) h2 h1) fun lam => by
      dsimp [s']
      by_cases h : sMin (m lam) ≤ 2 + (U (N lam)).size + 2
      · simp [h]
      · simp [h, Nat.le_of_not_le]
  let padPair (lam : ℕ) (pk r : List Bool) : List Bool :=
    let pr := encPair encBits encBits (pk, r)
    encPair encBits encBits (pr, List.replicate (Lpad lam - (2 * pr.length + 1)) false)
  let prefBits (lam : ℕ) (pk r : List Bool) : List Bool :=
    (Turing.MultiTapeTM.frame (padPair lam pk r) ++ List.replicate (Lframe lam) false).take
      (Lframe lam)
  have hpref_len (lam : ℕ) (pk r : List Bool) : (prefBits lam pk r).length = Lframe lam := by
    simp [prefBits]
  let Cbase (lam : ℕ) (pk r : List Bool) (msg : Bool) : Circuit Boolean.signature (m lam) 1 :=
    let cPref : Circuit Boolean.signature (m lam) 1 :=
      Boolean.prefixCircuit (prefBits lam pk r)
        (castCircuit (show N lam = (prefBits lam pk r).length + m lam by rw [hpref_len])
          (U (N lam)))
    (constAndCircuit msg).comp cPref
  let C (lam : ℕ) (pk r : List Bool) (msg : Bool) : Circuit Boolean.signature (m lam) 1 :=
    padCircuit (Cbase lam pk r msg) (s' lam)
  have hCbase_size (lam : ℕ) (pk r : List Bool) (msg : Bool) :
      (Cbase lam pk r msg).size = 2 + (U (N lam)).size + 2 := by
    dsimp [Cbase]
    rw [Boolean.size_prefixCircuit, size_castCircuit, size_constAndCircuit]
  refine ⟨s', C, hs'_poly, fun lam => le_max_left _ _, ?_, ?_, ?_⟩
  · intro lam pk r msg
    exact size_padCircuit_of_le (Cbase lam pk r msg) (by rw [hCbase_size]; exact le_max_right _ _)
  · intro lam pk r msg k' hlen
    rw [eval_padCircuit]
    dsimp [Cbase]
    rw [Circuit.eval_comp, eval_constAndCircuit, Boolean.eval_prefixCircuit, eval_castCircuit]
    have hpad_len : (padPair lam pk r).length = Lpad lam := by
      simp only [length_encPair, encBits, Function.Embedding.coe_refl, id_eq] at hlen
      simp only [padPair, length_encPair, encBits, Function.Embedding.coe_refl, id_eq,
        List.length_replicate, Lpad]
      omega
    have hpref_eq : prefBits lam pk r = Turing.MultiTapeTM.frame (padPair lam pk r) := by
      have hfl : (Turing.MultiTapeTM.frame (padPair lam pk r)).length = Lframe lam := by
        rw [Turing.MultiTapeTM.length_frame, hpad_len]
      simp [prefBits, hfl]
    have henc_len : (encPair encBits encBits (padPair lam pk r, List.ofFn k')).length = N lam := by
      rw [length_encPair]
      simp [encBits, N, Lframe, hpad_len]
    have hfin_eq :
        Fin.append (fun i : Fin (prefBits lam pk r).length => (prefBits lam pk r)[i.val]) k' =
        fun i : Fin ((prefBits lam pk r).length + m lam) =>
          (encPair encBits encBits (padPair lam pk r, List.ofFn k'))[i.val]'(by
            have := hpref_len lam pk r; have := henc_len; dsimp [N] at *; omega) := by
      funext i
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i
      · rw [Fin.append_left]
        simp only [Fin.val_castAdd, encPair_apply, encBits, Function.Embedding.coe_refl, id_eq]
        have hal : a.val < (Turing.MultiTapeTM.frame (padPair lam pk r)).length := by
          rw [← hpref_eq]; exact a.isLt
        rw [List.getElem_append_left hal]
        simp [hpref_eq]
      · rw [Fin.append_right]
        simp only [Fin.val_natAdd, encPair_apply, encBits, Function.Embedding.coe_refl, id_eq]
        have hge : (Turing.MultiTapeTM.frame (padPair lam pk r)).length ≤
            (prefBits lam pk r).length + a.val := by
          rw [← hpref_eq]; omega
        rw [List.getElem_append_right hge]
        have hsub : (prefBits lam pk r).length + a.val -
            (Turing.MultiTapeTM.frame (padPair lam pk r)).length = a.val := by
          rw [← hpref_eq]; omega
        simp only [hsub, List.getElem_ofFn]
    have hcongr := eval_circuitFamily_congr (U := U) henc_len.symm
      (x₁ := Fin.append (fun i : Fin (prefBits lam pk r).length => (prefBits lam pk r)[i.val]) k' ∘
          Fin.cast (show N lam = (prefBits lam pk r).length + m lam by rw [hpref_len]))
      (x₂ := fun i => (encPair encBits encBits (padPair lam pk r, List.ofFn k'))[i])
      (fun i => by rw [Function.comp_apply, hfin_eq]; rfl)
    rw [hcongr, hU_eval (padPair lam pk r, List.ofFn k')]
    have hdec1 : unframe (padPair lam pk r) = encPair encBits encBits (pk, r) :=
      unframe_encPair_encBits encBits _ _
    have hdec_pk : unframe (unframe (padPair lam pk r)) = pk := by
      rw [hdec1]; exact unframe_encPair_encBits encBits _ _
    have hdec_r : dropFrame (unframe (padPair lam pk r)) = r := by
      rw [hdec1]; exact dropFrame_encPair encBits encBits pk r
    simp [evalPadded, hdec_pk, hdec_r]
  · let E0 := encPair encUnary (encPair encBits encBits)
    let E := encPair E0 encBool
    have hq1 := ComputableInPolyTime.fst E0 encBool
    have hmsg := ComputableInPolyTime.snd E0 encBool
    have hlam := (ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hq1
    have hpr_pair := (ComputableInPolyTime.snd encUnary (encPair encBits encBits)).comp hq1
    have hm_q := hm.comp hlam
    have hbase : ComputableInPolyTime
        (fun q : (ℕ × (List Bool × List Bool)) × Bool =>
          (⟨m q.1.1, Cbase q.1.1 q.1.2.1 q.1.2.2 q.2⟩ : Σ n, Circuit Boolean.signature n 1))
        E (Boolean.encCircuit 1) := by
      have hpr_bits : ComputableInPolyTime
          (fun q : (ℕ × (List Bool × List Bool)) × Bool => encPair encBits encBits q.1.2)
          E encBits :=
        ComputableInPolyTime.encoding_comp hpr_pair
      have hpad_len : ComputableInPolyTime
          (fun q : (ℕ × (List Bool × List Bool)) × Bool =>
            Lpad q.1.1 - (2 * (encPair encBits encBits q.1.2).length + 1))
          E encUnary :=
        (hLpad_poly.comp hlam).unary_sub'
          (((ComputableInPolyTime.const 2).unary_mul'
            (ComputableInPolyTime.length_bits.comp hpr_bits)).unary_add' (.const 1))
      have hpad_rep : ComputableInPolyTime
          (fun q : (ℕ × (List Bool × List Bool)) × Bool =>
            List.replicate (Lpad q.1.1 - (2 * (encPair encBits encBits q.1.2).length + 1)) false)
          E encBits :=
        (bits_encList_polyTime encBool).2.comp
          (ComputableInPolyTime.replicate hpad_len (.const false))
      have hpadPair : ComputableInPolyTime
          (fun q : (ℕ × (List Bool × List Bool)) × Bool => padPair q.1.1 q.1.2.1 q.1.2.2)
          E encBits :=
        ComputableInPolyTime.encoding_comp (hpr_bits.prod hpad_rep)
      have hLfr_q := hLframe_poly.comp hlam
      have hprefBits : ComputableInPolyTime
          (fun q : (ℕ × (List Bool × List Bool)) × Bool => prefBits q.1.1 q.1.2.1 q.1.2.2)
          E encBits :=
        ComputableInPolyTime.bitsTakeWithInput
          (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hpadPair)
            ((bits_encList_polyTime encBool).2.comp
              (ComputableInPolyTime.replicate hLfr_q (.const false))))
          hLfr_q
      have hU_code := (hU_poly.comp hN_poly).comp hlam
      have hm_b := ComputableInPolyTime.unary_to_binary.comp hm_q
      have hpref_code := Boolean.computableInPolyTime_prefixCode hprefBits hm_b hU_code
      have hcand_code : ComputableInPolyTime
          (fun q : (ℕ × (List Bool × List Bool)) × Bool => (constAndCircuit q.2).code)
          E Boolean.encCode :=
        poly_congr
          (ComputableInPolyTime.ite' hmsg (.const (constAndCircuit true).code)
            (.const (constAndCircuit false).code))
          (fun q => by cases q.2 <;> rfl)
      have hcomp := Boolean.computableInPolyTime_compCode hm_b hcand_code hpref_code
      have hcode' : ComputableInPolyTime
          (fun q : (ℕ × (List Bool × List Bool)) × Bool => (Cbase q.1.1 q.1.2.1 q.1.2.2 q.2).code)
          E Boolean.encCode :=
        poly_congr hcomp fun q => by
          dsimp [Cbase]
          rw [← Boolean.compCode_code, Boolean.code_prefixCircuit, code_castCircuit]
      exact ComputableInPolyTime.of_enc_eq
        (ComputableInPolyTime.encoding_comp (hm_q.prod hcode'))
        (fun q => Boolean.encCircuit_apply _)
    exact computableInPolyTime_padCircuit hbase (hs'_poly.comp hlam)

end Papers.arxiv_2506_19542
