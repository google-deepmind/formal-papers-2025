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

public import Papers.arxiv_2506_19542.ImplicationsPKE
public import Papers.arxiv_2506_19542.MainTheorem
public import Papers.arxiv_2506_19542.PKEUpgrade
public import Papers.arxiv_2506_19542.PostQuantumHILL
import Papers.arxiv_2506_19542.CircuitGadgets
import Papers.arxiv_2506_19542.ImplicationsHelpers
import Papers.arxiv_2506_19542.NonUniformHybrid
import Papers.arxiv_2506_19542.PuncturablePRF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind

/-!
# Implications of $(\CC, \QQ, \CC)$-iO and $(\CC, \CC, \CC)$-iO

This module formalizes Section 5.4 and Section 5.5 of `arXiv:2506.19542`
(`implication.tex:214-300`), including the Sahai–Waters public-key encryption construction from
classical-obfuscation iO plus one-way functions (instantiated both for classical-evaluation
`ClassicalPKE` and quantum-evaluation `QCCCPKE`), the EFID-pair construction from
$(\CC, \cdot, \CC)$-iO and `NP ⊈ i.o.BQP`, and the resulting combined consequences.

## Main results

* `Papers.arxiv_2506_19542.lem_PKE`: Lemma `lem:PKE` (`implication.tex:229-231`) —
  $(\CC, \CC, \CC)$-iO and `QuantumOWF` imply IND-CPA secure `ClassicalPKE`.
* `Papers.arxiv_2506_19542.cor_QCCCPKE`: Corollary `cor:QCCCPKE` (`implication.tex:234-236`) —
  $(\CC, \QQ, \CC)$-iO and `QuantumOWF` imply IND-CPA secure `QCCCPKE`.
* `Papers.arxiv_2506_19542.exists_efidPair_of_classicalObf_io`: EFID pairs from
  $(\CC, Y, \CC)$-iO and `NP ⊈ i.o.BQP` (`implication.tex:238-254`).
* `Papers.arxiv_2506_19542.thm_CQC_OWF_QCCC_PKE`: Theorem `thm:CQC_OWF_QCCC_PKE`
  (`implication.tex:217-219`) — `NP ⊈ i.o.BQP` and $(\CC, \QQ, \CC)$-iO imply both `QuantumOWF`
  and `QCCCPKE`.
* `Papers.arxiv_2506_19542.thm_CCC_OWF_PKE`: Theorem `thm:CCC_OWF_PKE`
  (`implication.tex:284-291`) — `NP ⊈ i.o.BQP` and $(\CC, \CC, \CC)$-iO imply both `QuantumOWF`
  and `ClassicalPKE`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Quantum
open Cslib.Probability Cslib.Crypto Turing.MultiTapeTM Filter
open scoped NNReal BigOperators

/-! ### Elementary Helpers for Negligibility, List Encodings, and Uniform Bit Strings -/

/-- Eventual domination by a negligible function implies negligibility. -/
private theorem negligible_of_eventually_le {ε δ : ℕ → ℝ≥0} (hε : Negligible ε)
    (hle : ∀ᶠ lam in atTop, δ lam ≤ ε lam) : Negligible δ := by
  rw [negligible_iff_coe] at hε ⊢
  intro deg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hε deg)
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hle] with lam hlam
  exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hlam) (by positivity)

/-- Length upper bound on `encList encBits L` when every entry has length `≤ K`. -/
private theorem length_encList_bits_le_sw (L : List (List Bool)) (K : ℕ)
    (hK : ∀ w ∈ L, w.length ≤ K) :
    (encList encBits L).length ≤ L.length * (2 * K + 1) := by
  induction L with
  | nil => simp [encList_nil]
  | cons w ws ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons, encBits_apply]
    have hw : w.length ≤ K := hK w (by simp)
    have hws : (encList encBits ws).length ≤ ws.length * (2 * K + 1) :=
      ih fun u hu => hK u (by simp [hu])
    nlinarith

/-- For `lam ≥ 1`, XORing the first bit of a uniform `lam`-bit string with `b` leaves the
first-bit distribution invariant. -/
private theorem uniformList_map_headD_xor {lam : ℕ} (hlam : 1 ≤ lam) (b : Bool) :
    (BitString.uniformList lam).map (fun y => xor (y.headD false) b) =
      (BitString.uniformList lam).map (fun y => y.headD false) := by
  let i0 : Fin lam := ⟨0, by omega⟩
  let σ : BitString lam ≃ BitString lam :=
    { toFun := fun v i => if i = i0 then xor (v i) b else v i
      invFun := fun v i => if i = i0 then xor (v i) b else v i
      left_inv := fun v => funext fun i => by
        by_cases hi : i = i0
        · subst hi; simp only [↓reduceIte]; cases v i0 <;> cases b <;> rfl
        · simp [hi]
      right_inv := fun v => funext fun i => by
        by_cases hi : i = i0
        · subst hi; simp only [↓reduceIte]; cases v i0 <;> cases b <;> rfl
        · simp [hi] }
  have hhead (v : BitString lam) : (List.ofFn v).headD false = v i0 := by
    cases h : List.ofFn v with
    | nil =>
      have := congrArg List.length h
      simp at this; omega
    | cons a as =>
      have h0 : (List.ofFn v)[0]'(by simp; omega) = a := by simp [h]
      simpa [List.getElem_ofFn, i0] using h0.symm
  simp only [BitString.uniformList, PMF.map_comp]
  ext c
  rw [PMF.map_apply, PMF.map_apply, ← Equiv.tsum_eq σ]
  refine tsum_congr fun v => ?_
  simp only [PMF.uniformOfFintype_apply, Function.comp_apply, hhead, σ, Equiv.coe_fn_mk,
    ↓reduceIte]
  cases v i0 <;> cases b <;> rfl

/-- Probability that `BitString.uniformList n` falls into a finite set `S` is at most
`|S| / 2^n`. -/
private theorem uniformList_toOuterMeasure_finset_le (n : ℕ) (S : Finset (List Bool)) :
    ((BitString.uniformList n).toOuterMeasure (S : Set (List Bool))).toReal ≤
      (S.card : ℝ) / (2 ^ n : ℝ) := by
  classical
  have hpt (w : List Bool) : BitString.uniformList n w ≤ ((2 ^ n : ℕ) : ENNReal)⁻¹ := by
    rw [BitString.uniformList, PMF.map_apply]
    by_cases hex : ∃ v : BitString n, w = List.ofFn v
    · obtain ⟨v, hv⟩ := hex
      rw [tsum_eq_single v]
      · simp only [hv, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, le_rfl]
      · intro v' hv'
        have hne : w ≠ List.ofFn v' := fun h => hv' (List.ofFn_injective (hv.symm.trans h)).symm
        simp [hne]
    · push Not at hex
      simp [hex]
  have hle : (BitString.uniformList n).toOuterMeasure (S : Set (List Bool)) ≤
      (S.card : ENNReal) * ((2 ^ n : ℕ) : ENNReal)⁻¹ := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_sum (s := S) (fun w hw => by
      simp [Set.indicator, hw])]
    calc ∑ w ∈ S, (S : Set (List Bool)).indicator (fun x => BitString.uniformList n x) w
        = ∑ w ∈ S, BitString.uniformList n w := Finset.sum_congr rfl fun w hw => by
          simp [Set.indicator, hw]
      _ ≤ ∑ _w ∈ S, ((2 ^ n : ℕ) : ENNReal)⁻¹ := Finset.sum_le_sum fun w _ => hpt w
      _ = (S.card : ENNReal) * ((2 ^ n : ℕ) : ENNReal)⁻¹ := by simp
  have hne : (S.card : ENNReal) * ((2 ^ n : ℕ) : ENNReal)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (by positivity))
  calc ((BitString.uniformList n).toOuterMeasure (S : Set (List Bool))).toReal
      ≤ ((S.card : ENNReal) * ((2 ^ n : ℕ) : ENNReal)⁻¹).toReal := ENNReal.toReal_mono hne hle
    _ = (S.card : ℝ) / (2 ^ n : ℝ) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]

/-- Deterministic polynomial-time certificate for `xor : Bool × Bool → Bool`. -/
private theorem computableInPolyTime_bool_xor :
    ComputableInPolyTime (fun p : Bool × Bool => xor p.1 p.2) (encPair encBool encBool) encBool :=
  ComputableInPolyTime.of_enc_eq
    ((ComputableInPolyTime.fst encBool encBool).ite
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd encBool encBool))
      (ComputableInPolyTime.snd encBool encBool))
    fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl

/-- Deterministic polynomial-time certificate for `List.isEmpty : List Bool → Bool`. -/
private theorem computableInPolyTime_isEmpty :
    ComputableInPolyTime (fun w : List Bool => w.isEmpty) encBits encBool :=
  ComputableInPolyTime.of_enc_eq
    (ComputableInPolyTime.length_bits.unary_lt' (.const 1))
    fun w => by cases w <;> simp

/-! ### Unified Sahai–Waters Single-Bit Construction -/

/-- Unified Sahai–Waters single-bit construction from any `(C, Y, C)`-iO scheme `O` and any
`QuantumOWF`: yields classical PPT `genP`, `ClassicalQPT` `enc1Q` (evaluating `O.evalBit` on a
fresh `r ← {0, 1}^λ` and masking with `G(r)`), and deterministic polytime `dec1P`, satisfying
single-bit correctness and single-bit IND-CPA security. -/
private theorem exists_sw_singleBit {Y : Mode} {O : ClassicalEncObf .C Y} (hO : O.IsIO)
    (W : QuantumOWF) :
    ∃ (G : QuantumPRG (fun n => 2 * n + 1))
      (genP : ℕ → ProbComp (List Bool × List Bool))
      (enc1Q : ClassicalQPT)
      (dec1P : List Bool × List Bool → ProbComp Bool),
      IsPPTOn encUnary (encPair encBits encBits) genP ∧
      IsPPTOn (encPair encBits encBits) encBool dec1P ∧
      (∀ (lam : ℕ) (pkObf : List Bool) (b : Bool),
        enc1Q.eval (encPair encBits encBits (encPair encUnary encBits (lam, pkObf), [b])) =
          (BitString.uniformList lam).bind fun r =>
            (O.evalBit pkObf r).map fun y => encPair encBits encBool (G.G r, xor y b)) ∧
      (∀ (lam : ℕ) (pksk : List Bool × List Bool),
        pksk ∈ (ProbComp.eval (genP lam)).support →
          ∃ pkObf : List Bool, pksk.1 = encPair encUnary encBits (lam, pkObf)) ∧
      (∀ b : Bool, Negligible fun lam =>
        (((ProbComp.eval (genP lam)).bind fun pksk =>
          (enc1Q.eval (encPair encBits encBits (pksk.1, [b]))).bind fun ct =>
            (ProbComp.eval (dec1P (pksk.2, ct))).map fun b' =>
              decide (b' ≠ b)) true).toNNReal) ∧
      (∀ D : ClassicalQPT, Negligible fun lam =>
        Real.toNNReal
          |(((ProbComp.eval (genP lam)).bind fun pksk =>
              (enc1Q.eval (encPair encBits encBits (pksk.1, [true]))).bind fun ct =>
                D.evalBit (encPair encUnary (encPair encBits encBits)
                  (lam, (pksk.1, ct)))) true).toReal -
           (((ProbComp.eval (genP lam)).bind fun pksk =>
              (enc1Q.eval (encPair encBits encBits (pksk.1, [false]))).bind fun ct =>
                D.evalBit (encPair encUnary (encPair encBits encBits)
                  (lam, (pksk.1, ct)))) true).toReal|) := by
  classical
  obtain ⟨obfP, hobfP_pt, hobfP_eq⟩ := O.obfPPT rfl
  obtain ⟨G⟩ := W.exists_quantumPRG_double
  let decList : Decoder (encList encBits) := Decoder.list Decoder.bits
  let evalSW : (List Bool × List Bool) × List Bool → Bool := fun p =>
    if p.1.1.isEmpty then
      (GGM.eval G.G p.1.2 (G.G p.2)).headD false
    else
      (ggmPuncEval G.G (decList.decode p.1.2) p.1.1 (G.G p.2)).headD false
  have hevalSW : ComputableInPolyTime evalSW
      (encPair (encPair encBits encBits) encBits) encBool := by
    let eIn := encPair (encPair encBits encBits) encBits
    have hp1 := ComputableInPolyTime.fst (encPair encBits encBits) encBits
    have hr := ComputableInPolyTime.snd (encPair encBits encBits) encBits
    have htag := (ComputableInPolyTime.fst encBits encBits).comp hp1
    have hdata := (ComputableInPolyTime.snd encBits encBits).comp hp1
    have hGr := G.polyTime_G.comp hr
    have hcond := computableInPolyTime_isEmpty.comp htag
    have hnorm := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      ((GGM.computableInPolyTime_eval G.polyTime_G).comp (hdata.prod hGr))
    have hpunc := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      ((computableInPolyTime_ggmPuncEval G.polyTime_G).comp
        ((decList.computableInPolyTime.comp hdata).prod (htag.prod hGr)))
    exact hcond.ite hnorm hpunc
  let Bpref (lam : ℕ) : ℕ := 2 * (2 * lam + 1) + 1 + (2 * lam + 1) * (2 * lam + 1) + lam + 1
  have hBpref_pt : ComputableInPolyTime Bpref encUnary encUnary := by
    have hl := ComputableInPolyTime.id' (encIn := encUnary)
    have h2l1 := ((ComputableInPolyTime.const 2).unary_mul' hl).unary_add' (.const 1)
    have hsq := h2l1.unary_mul' h2l1
    exact (((((ComputableInPolyTime.const 2).unary_mul' h2l1).unary_add' (.const 1)).unary_add'
      hsq).unary_add' hl).unary_add' (.const 1)
  obtain ⟨s', Csw, hs'_pt, _hs'_ge, hCsw_sz, hCsw_eval, hCsw_pt⟩ :=
    exists_selectMsgCircuit hevalSW (ComputableInPolyTime.id' (encIn := encUnary)) hBpref_pt
  have hs'_pb : PolynomiallyBounded s' := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hs'_pt
    rw [polynomiallyBounded_iff_le]
    exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  have hid_pb : PolynomiallyBounded (fun lam : ℕ => lam) := by
    rw [polynomiallyBounded_iff_le]
    exact ⟨1, 1, fun lam => by simp⟩
  have hpref_norm (lam : ℕ) (k : List Bool) (hk : k.length = lam) :
      (encPair encBits encBits ([], k)).length ≤ Bpref lam := by
    simp only [length_encPair, encBits_apply, List.length_nil, hk, Bpref]; omega
  have hpref_punc (lam : ℕ) (tStar : List Bool) (pk : List (List Bool))
      (ht : tStar.length = 2 * lam + 1) (hpk_len : pk.length = 2 * lam + 1)
      (hpk_w : ∀ w ∈ pk, w.length ≤ lam) :
      (encPair encBits encBits (tStar, encList encBits pk)).length ≤ Bpref lam := by
    have hlist := length_encList_bits_le_sw pk lam hpk_w
    rw [hpk_len] at hlist
    rw [length_encPair, encBits_apply, encBits_apply, ht]
    dsimp only [Bpref]; omega
  have hCsw_norm (lam : ℕ) (k : List Bool) (hk : k.length = lam) (r : BitString lam) :
      (Csw lam [] k true).eval Boolean.interpretation r 0 =
        (GGM.eval G.G k (G.G (List.ofFn r))).headD false := by
    rw [hCsw_eval lam [] k true r (hpref_norm lam k hk)]
    simp [evalSW]
  have hCsw_punc (lam : ℕ) (tStar : List Bool) (pk : List (List Bool))
      (ht : tStar.length = 2 * lam + 1) (hpk_len : pk.length = 2 * lam + 1)
      (hpk_w : ∀ w ∈ pk, w.length ≤ lam) (r : BitString lam) :
      (Csw lam tStar (encList encBits pk) true).eval Boolean.interpretation r 0 =
        (ggmPuncEval G.G pk tStar (G.G (List.ofFn r))).headD false := by
    rw [hCsw_eval lam tStar (encList encBits pk) true r (hpref_punc lam tStar pk ht hpk_len hpk_w)]
    cases tStar with
    | nil => simp at ht
    | cons _ _ => simp [evalSW, decList.decode_enc]
  -- Define `genP`, `enc1Q`, and `dec1P`.
  let genP : ℕ → ProbComp (List Bool × List Bool) := fun lam => do
    let k ← BitString.sampleList lam
    let pkObf ← obfP (lam, ⟨lam, Csw lam [] k true⟩)
    pure (encPair encUnary encBits (lam, pkObf), k)
  have hgenP : IsPPTOn encUnary (encPair encBits encBits) genP := by
    have h1 : IsPPTOn encUnary encBits (fun lam => BitString.sampleList lam) :=
      (ComputableInPolyTime.id' (encIn := encUnary)).sampleList
    let e1 := encPair encUnary encBits
    have hlam1 := ComputableInPolyTime.fst encUnary encBits
    have hk1 := ComputableInPolyTime.snd encUnary encBits
    have hcirc1 := hCsw_pt.comp
      ((hlam1.prod ((ComputableInPolyTime.const (encOut := encBits) []).prod hk1)).prod
        (ComputableInPolyTime.const (encOut := encBool) true))
    have h2 : IsPPTOn e1 encBits
        (fun p : ℕ × List Bool => obfP (p.1, ⟨p.1, Csw p.1 [] p.2 true⟩)) :=
      hobfP_pt.preprocess (hlam1.prod hcirc1)
    have hpost : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool =>
          (encPair encUnary encBits (q.1.1, q.2), q.1.2))
        (encPair e1 encBits) (encPair encBits encBits) := by
      have hp := ComputableInPolyTime.fst e1 encBits
      have hpkObf := ComputableInPolyTime.snd e1 encBits
      exact (ComputableInPolyTime.encoding_comp ((hlam1.comp hp).prod hpkObf)).prod (hk1.comp hp)
    exact h1.bind_with (h2.bind_with hpost.isPPTOn)
  have hgenP_eval (lam : ℕ) :
      ProbComp.eval (genP lam) =
        (BitString.uniformList lam).bind fun k =>
          (O.obfEval lam ⟨lam, Csw lam [] k true⟩).map fun pkObf =>
            (encPair encUnary encBits (lam, pkObf), k) := by
    dsimp only [genP]
    rw [ProbComp.eval_bind, BitString.eval_sampleList]
    congr 1; funext k
    rw [ProbComp.eval_bind, ← hobfP_eq, ← ClassicalEncObf.obfEval_eq]
    simp only [ProbComp.eval_pure, PMF.map]
    rfl
  let decPk : Decoder (encPair encUnary encBits) := Decoder.unary.pair Decoder.bits
  obtain ⟨cwe, dwe, hpbWe⟩ := exists_poly_bound O.eval.polyTime_width
  let enc1Q : ClassicalQPT :=
    { width := fun n => cwe * (3 * n + 2) ^ dwe
      program := fun raw =>
        let pk := unframe raw
        let b := (dropFrame raw).headD false
        let lam := (decPk.decode pk).1
        let pkObf := (decPk.decode pk).2
        do
          let r ← ProbOracleComp.sample (BitString.sampleList lam)
          let inp := encPair encBits encBits (pkObf, r)
          let y ← shiftProgram 0 (O.eval.width inp.length) (O.eval.program inp)
          pure (encPair encBits encBool (G.G r, xor (y.headD false) b))
      polyTime_width :=
        (ComputableInPolyTime.const cwe).unary_mul'
          ((ComputableInPolyTime.unary_pow dwe).comp
            (((ComputableInPolyTime.const 3).unary_mul'
              (ComputableInPolyTime.id' (encIn := encUnary))).unary_add' (.const 2)))
      oraclePPT := by
        have hpk := ComputableInPolyTime.unframe
        have hb := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
          ComputableInPolyTime.dropFrame
        have hdec := decPk.computableInPolyTime.comp hpk
        have hlam := (ComputableInPolyTime.fst encUnary encBits).comp hdec
        have hpkObf := (ComputableInPolyTime.snd encUnary encBits).comp hdec
        have h1 : IsOraclePPTOn (Operation := DeviceOp) encBits encBits
            (fun raw => ProbOracleComp.sample (BitString.sampleList (decPk.decode (unframe raw)).1))
            := hlam.sampleList.isOraclePPTOn
        let e1 := encPair encBits encBits
        have hraw1 := ComputableInPolyTime.fst encBits encBits
        have hr1 := ComputableInPolyTime.snd encBits encBits
        have hinp1 := ComputableInPolyTime.encoding_comp ((hpkObf.comp hraw1).prod hr1)
        have h2 := isOraclePPTOn_shiftProgram O.eval.oraclePPT hinp1 (.const 0)
          (O.eval.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp1))
        have hpost : ComputableInPolyTime
            (fun q : (List Bool × List Bool) × List Bool =>
              encPair encBits encBool
                (G.G q.1.2, xor (q.2.headD false) ((dropFrame q.1.1).headD false)))
            (encPair e1 encBits) encBits := by
          have hp := ComputableInPolyTime.fst e1 encBits
          have hy := ComputableInPolyTime.snd e1 encBits
          have hGr := G.polyTime_G.comp (hr1.comp hp)
          have hyb := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hy
          have hbit := computableInPolyTime_bool_xor.comp (hyb.prod (hb.comp (hraw1.comp hp)))
          exact ComputableInPolyTime.encoding_comp (hGr.prod hbit)
        exact h1.bind_with (h2.bind_with hpost.isOraclePPTOn) }
  have henc1Q_eval (lam : ℕ) (pkObf : List Bool) (b : Bool) :
      enc1Q.eval (encPair encBits encBits (encPair encUnary encBits (lam, pkObf), [b])) =
        (BitString.uniformList lam).bind fun r =>
          (O.evalBit pkObf r).map fun y => encPair encBits encBool (G.G r, xor y b) := by
    rw [ClassicalQPT.eval_eq]
    set raw := encPair encBits encBits (encPair encUnary encBits (lam, pkObf), [b])
    have hraw_len : raw.length = 2 * (2 * lam + 1 + pkObf.length) + 1 + 1 := by
      simp [raw, encUnary_apply, encBits_apply]
    dsimp only [enc1Q]
    rw [unframe_encPair_encBits, dropFrame_encPair_encBits, decPk.decode_enc, List.headD_cons,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
      PMF.bind_map, PMF.map_bind]
    refine pmf_bind_congr_support _ _ _ fun r hr => ?_
    have hr_len : r.length = lam := BitString.length_of_mem_support_uniformList hr
    set inp := encPair encBits encBits (pkObf, r)
    have hinp_le : inp.length ≤ 3 * raw.length + 1 := by
      have : inp.length = 2 * pkObf.length + 1 + r.length := by simp [inp, encBits_apply]
      omega
    have hw_le : 0 + O.eval.width inp.length ≤ cwe * (3 * raw.length + 2) ^ dwe := by
      have h1 := hpbWe inp.length; rw [encUnary_apply, List.length_replicate] at h1
      rw [Nat.zero_add]
      exact h1.trans (Nat.mul_le_mul_left cwe (Nat.pow_le_pow_left (by omega) dwe))
    dsimp only [Function.comp_apply]
    rw [ProbOracleComp.runWith_bind, PMF.map_bind]
    simp only [ProbOracleComp.runWith_pure, pmf_map_pure]
    have hrew : (fun p : List Bool × DeviceState (cwe * (3 * raw.length + 2) ^ dwe) Unit Unit =>
          PMF.pure (encPair encBits encBool (G.G r, xor (p.1.headD false) b))) =
        PMF.pure ∘ (fun y : Bool => encPair encBits encBool (G.G r, xor y b)) ∘
          (fun w : List Bool => w.headD false) ∘ Prod.fst := rfl
    rw [hrew, PMF.bind_pure_comp, ← PMF.map_comp, ← PMF.map_comp,
      runWith_shiftProgram_zeroDevice hw_le, ← ClassicalQPT.eval_eq, ← ClassicalQPT.evalBit_eq,
      ← ClassicalEncObf.evalBit_eq]
  let dec1P : List Bool × List Bool → ProbComp Bool := fun p =>
    pure (xor ((dropFrame p.2).headD false) ((GGM.eval G.G p.1 (unframe p.2)).headD false))
  have hdec1P : IsPPTOn (encPair encBits encBits) encBool dec1P := by
    have hsk := ComputableInPolyTime.fst encBits encBits
    have hct := ComputableInPolyTime.snd encBits encBits
    have hc2 := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      (ComputableInPolyTime.dropFrame.comp hct)
    have hval := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      ((GGM.computableInPolyTime_eval G.polyTime_G).comp
        (hsk.prod (ComputableInPolyTime.unframe.comp hct)))
    exact (computableInPolyTime_bool_xor.comp (hc2.prod hval)).isPPTOn
  have hdec1P_eval (k t : List Bool) (c : Bool) :
      ProbComp.eval (dec1P (k, encPair encBits encBool (t, c))) =
        PMF.pure (xor c ((GGM.eval G.G k t).headD false)) := by
    simp [dec1P, encBits_apply, encBool_apply]
  -- Shared evaluation-error bound: `Pr_{k, r, pkObf, y}[y ≠ F_k(G(r))_0]` is negligible.
  let evalErr (lam : ℕ) (kr : BitString lam × BitString lam) : ℝ :=
    (((O.obfEval lam ⟨lam, Csw lam [] (List.ofFn kr.1) true⟩).bind fun pkObf =>
      (O.evalBit pkObf (List.ofFn kr.2)).map fun y =>
        decide (y ≠ (GGM.eval G.G (List.ofFn kr.1) (G.G (List.ofFn kr.2))).headD false)) true
    ).toReal
  have hex_kr (lam : ℕ) :
      ∃ kr : BitString lam × BitString lam, ∀ p, evalErr lam p ≤ evalErr lam kr :=
    Finset.exists_max_image Finset.univ (evalErr lam) Finset.univ_nonempty |>
      fun ⟨kr, _, hkr⟩ => ⟨kr, fun p => hkr p (Finset.mem_univ p)⟩
  let krW (lam : ℕ) : BitString lam × BitString lam := (hex_kr lam).choose
  have hkrW_max (lam : ℕ) (p : BitString lam × BitString lam) :
      evalErr lam p ≤ evalErr lam (krW lam) := (hex_kr lam).choose_spec p
  have hevalErr_negl : Negligible fun lam => Real.toNNReal (evalErr lam (krW lam)) := by
    rw [negligible_iff_coe]
    intro deg
    let pBig : Polynomial ℕ := Polynomial.C 4 * (Polynomial.X + Polynomial.C 1) ^ (deg + 1)
    obtain ⟨N, hN⟩ := single_eval_err_le_of_isCorrect hO.1 (fun lam => lam)
      (fun lam => Csw lam [] (List.ofFn (krW lam).1) true) hid_pb
      (by simpa only [fun lam => hCsw_sz lam [] (List.ofFn (krW lam).1) true] using hs'_pb) pBig
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun _ => by positivity) ?_
    rw [eventually_atTop]
    refine ⟨max 1 N, fun lam hlam => ?_⟩
    have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hlam
    have hlamN : N ≤ lam := le_trans (le_max_right _ _) hlam
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (show 0 < lam by omega)
    dsimp only [Function.comp_apply]
    have hbd := hN lam hlamN (krW lam).2
    rw [hCsw_norm lam (List.ofFn (krW lam).1) (List.length_ofFn) (krW lam).2] at hbd
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    have hdiv : 2 / (((pBig.eval lam : ℕ) : ℝ) + 1) ≤ 1 / ((lam : ℝ) ^ (deg + 1)) := by
      have hpv : pBig.eval lam = 4 * (lam + 1) ^ (deg + 1) := by
        simp [pBig, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X]
      have hpow : (lam : ℝ) ^ (deg + 1) ≤ ((lam + 1 : ℕ) : ℝ) ^ (deg + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) _
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, hpv]
      have hcast : (((4 * (lam + 1) ^ (deg + 1) : ℕ) : ℝ) + 1) =
          4 * ((lam + 1 : ℕ) : ℝ) ^ (deg + 1) + 1 := by push_cast; ring
      rw [hcast]
      nlinarith [pow_nonneg hlam_pos.le (deg + 1)]
    calc (lam : ℝ) ^ deg * evalErr lam (krW lam)
        ≤ (lam : ℝ) ^ deg * (1 / ((lam : ℝ) ^ (deg + 1))) :=
          mul_le_mul_of_nonneg_left (hbd.trans hdiv) (by positivity)
      _ = (lam : ℝ)⁻¹ := by rw [pow_succ]; field_simp
  have havg_evalErr (lam : ℕ) :
      (((BitString.uniformList lam).bind fun k =>
        (BitString.uniformList lam).bind fun r =>
          (O.obfEval lam ⟨lam, Csw lam [] k true⟩).bind fun pkObf =>
            (O.evalBit pkObf r).map fun y =>
              decide (y ≠ (GGM.eval G.G k (G.G r)).headD false)) true).toReal ≤
        evalErr lam (krW lam) := by
    have hall :
        ((BitString.uniformList lam).bind fun k =>
          (BitString.uniformList lam).bind fun r =>
            (O.obfEval lam ⟨lam, Csw lam [] k true⟩).bind fun pkObf =>
              (O.evalBit pkObf r).map fun y =>
                decide (y ≠ (GGM.eval G.G k (G.G r)).headD false)) true ≤
        ENNReal.ofReal (evalErr lam (krW lam)) := by
      simp only [BitString.uniformList, PMF.bind_map, PMF.bind_apply]
      calc ∑' k : BitString lam, PMF.uniformOfFintype (BitString lam) k *
            ∑' r : BitString lam, PMF.uniformOfFintype (BitString lam) r *
              (((O.obfEval lam ⟨lam, Csw lam [] (List.ofFn k) true⟩).bind fun pkObf =>
                (O.evalBit pkObf (List.ofFn r)).map fun y =>
                  decide (y ≠ (GGM.eval G.G (List.ofFn k) (G.G (List.ofFn r))).headD false)) true)
          ≤ ∑' k : BitString lam, PMF.uniformOfFintype (BitString lam) k *
            ∑' r : BitString lam, PMF.uniformOfFintype (BitString lam) r *
              ENNReal.ofReal (evalErr lam (krW lam)) := by
            refine tsum_le_tsum fun k => mul_le_mul_of_nonneg_left ?_ zero_le
            refine tsum_le_tsum fun r => mul_le_mul_of_nonneg_left ?_ zero_le
            exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _)
              ENNReal.toReal_nonneg).mpr (hkrW_max lam (k, r))
        _ = ENNReal.ofReal (evalErr lam (krW lam)) := by
            simp_rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg hall
  -- Single-bit correctness (`hcorr`).
  have hcorr (b : Bool) : Negligible fun lam =>
      (((ProbComp.eval (genP lam)).bind fun pksk =>
        (enc1Q.eval (encPair encBits encBits (pksk.1, [b]))).bind fun ct =>
          (ProbComp.eval (dec1P (pksk.2, ct))).map fun b' => decide (b' ≠ b)) true).toNNReal := by
    refine negligible_of_le hevalErr_negl fun lam => ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    have hrew :
        ((ProbComp.eval (genP lam)).bind fun pksk =>
          (enc1Q.eval (encPair encBits encBits (pksk.1, [b]))).bind fun ct =>
            (ProbComp.eval (dec1P (pksk.2, ct))).map fun b' => decide (b' ≠ b)) =
        ((BitString.uniformList lam).bind fun k =>
          (BitString.uniformList lam).bind fun r =>
            (O.obfEval lam ⟨lam, Csw lam [] k true⟩).bind fun pkObf =>
              (O.evalBit pkObf r).map fun y =>
                decide (y ≠ (GGM.eval G.G k (G.G r)).headD false)) := by
      rw [hgenP_eval lam, PMF.bind_bind]
      congr 1; funext k
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      simp_rw [henc1Q_eval lam _ b, PMF.bind_bind]
      rw [PMF.bind_comm]
      congr 1; funext r; congr 1; funext pkObf
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      simp_rw [hdec1P_eval, pmf_map_pure]
      change (O.evalBit pkObf r).bind
        (PMF.pure ∘ fun y => decide (xor (xor y b) ((GGM.eval G.G k (G.G r)).headD false) ≠ b)) = _
      rw [PMF.bind_pure_comp]
      congr 1; funext y
      cases y <;> cases (GGM.eval G.G k (G.G r)).headD false <;> cases b <;> rfl
    change (((ProbComp.eval (genP lam)).bind _) true).toReal ≤ evalErr lam (krW lam)
    rw [hrew]
    exact havg_evalErr lam
  -- Single-bit IND-CPA (`hind`) via Hybrids 0..4.
  have hind (D : ClassicalQPT) : Negligible fun lam =>
      Real.toNNReal
        |(((ProbComp.eval (genP lam)).bind fun pksk =>
            (enc1Q.eval (encPair encBits encBits (pksk.1, [true]))).bind fun ct =>
              D.evalBit (encPair encUnary (encPair encBits encBits)
                (lam, (pksk.1, ct)))) true).toReal -
         (((ProbComp.eval (genP lam)).bind fun pksk =>
            (enc1Q.eval (encPair encBits encBits (pksk.1, [false]))).bind fun ct =>
              D.evalBit (encPair encUnary (encPair encBits encBits)
                (lam, (pksk.1, ct)))) true).toReal| := by
    let H0 (b : Bool) (lam : ℕ) : PMF Bool :=
      (ProbComp.eval (genP lam)).bind fun pksk =>
        (enc1Q.eval (encPair encBits encBits (pksk.1, [b]))).bind fun ct =>
          D.evalBit (encPair encUnary (encPair encBits encBits) (lam, (pksk.1, ct)))
    let H1 (b : Bool) (lam : ℕ) : PMF Bool :=
      (BitString.uniformList lam).bind fun r =>
        (BitString.uniformList lam).bind fun k =>
          (O.obfEval lam ⟨lam, Csw lam [] k true⟩).bind fun pkObf =>
            D.evalBit (encPair encUnary (encPair encBits encBits)
              (lam, (encPair encUnary encBits (lam, pkObf),
                encPair encBits encBool (G.G r, xor ((GGM.eval G.G k (G.G r)).headD false) b))))
    let H2 (b : Bool) (lam : ℕ) : PMF Bool :=
      (BitString.uniformList (2 * lam + 1)).bind fun t =>
        (BitString.uniformList lam).bind fun k =>
          (O.obfEval lam ⟨lam, Csw lam [] k true⟩).bind fun pkObf =>
            D.evalBit (encPair encUnary (encPair encBits encBits)
              (lam, (encPair encUnary encBits (lam, pkObf),
                encPair encBits encBool (t, xor ((GGM.eval G.G k t).headD false) b))))
    let H3 (b : Bool) (lam : ℕ) : PMF Bool :=
      (BitString.uniformList (2 * lam + 1)).bind fun t =>
        (BitString.uniformList lam).bind fun k =>
          (O.obfEval lam ⟨lam, Csw lam t (encList encBits (ggmPuncKey G.G k t)) true⟩).bind
            fun pkObf =>
              D.evalBit (encPair encUnary (encPair encBits encBits)
                (lam, (encPair encUnary encBits (lam, pkObf),
                  encPair encBits encBool (t, xor ((GGM.eval G.G k t).headD false) b))))
    let H4 (b : Bool) (lam : ℕ) : PMF Bool :=
      (BitString.uniformList (2 * lam + 1)).bind fun t =>
        (BitString.uniformList ((2 * lam + 1) * lam)).bind fun pkBits =>
          (BitString.uniformList lam).bind fun y =>
            (O.obfEval lam ⟨lam,
              Csw lam t (encList encBits (BitString.listRows (2 * lam + 1) lam pkBits)) true⟩).bind
              fun pkObf =>
                D.evalBit (encPair encUnary (encPair encBits encBits)
                  (lam, (encPair encUnary encBits (lam, pkObf),
                    encPair encBits encBool (t, xor (y.headD false) b))))
    -- Hybrid 0 ≈ Hybrid 1 (correctness of `O.evalBit`).
    have h01 (b : Bool) : Negligible fun lam =>
        Real.toNNReal |((H0 b lam) true).toReal - ((H1 b lam) true).toReal| := by
      refine negligible_of_le hevalErr_negl fun lam => ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (abs_nonneg _),
        Real.coe_toNNReal _ ENNReal.toReal_nonneg]
      let μ := (BitString.uniformList lam).bind fun k =>
        (BitString.uniformList lam).bind fun r =>
          (O.obfEval lam ⟨lam, Csw lam [] k true⟩).bind fun pkObf =>
            (O.evalBit pkObf r).map fun y => (k, (r, (pkObf, y)))
      let Gset : Set (List Bool × List Bool × List Bool × Bool) :=
        { q | q.2.2.2 = (GGM.eval G.G q.1 (G.G q.2.1)).headD false }
      have hH0_eq : H0 b lam = μ.bind fun q =>
          D.evalBit (encPair encUnary (encPair encBits encBits)
            (lam, (encPair encUnary encBits (lam, q.2.2.1),
              encPair encBits encBool (G.G q.2.1, xor q.2.2.2 b)))) := by
        dsimp only [H0, μ]
        rw [hgenP_eval lam, PMF.bind_bind, PMF.bind_bind]
        congr 1; funext k
        rw [PMF.bind_map, PMF.bind_bind]
        dsimp only [Function.comp_def]
        simp_rw [henc1Q_eval lam _ b, PMF.bind_bind]
        rw [PMF.bind_comm]
        congr 1; funext r
        congr 1; funext pkObf
        rw [PMF.bind_map, PMF.bind_map]; rfl
      have hH1_eq : H1 b lam = μ.bind fun q =>
          D.evalBit (encPair encUnary (encPair encBits encBits)
            (lam, (encPair encUnary encBits (lam, q.2.2.1),
              encPair encBits encBool (G.G q.2.1,
                xor ((GGM.eval G.G q.1 (G.G q.2.1)).headD false) b)))) := by
        dsimp only [H1, μ]
        rw [PMF.bind_comm, PMF.bind_bind]
        congr 1; funext k
        rw [PMF.bind_bind]
        congr 1; funext r
        rw [PMF.bind_bind]
        congr 1; funext pkObf
        rw [PMF.bind_map]; dsimp only [Function.comp_def]; rw [PMF.bind_const]
      rw [hH0_eq, hH1_eq]
      have hbound := abs_bind_sub_le_bad_add_good μ
        (fun q => D.evalBit (encPair encUnary (encPair encBits encBits)
          (lam, (encPair encUnary encBits (lam, q.2.2.1),
            encPair encBits encBool (G.G q.2.1, xor q.2.2.2 b)))))
        (fun q => D.evalBit (encPair encUnary (encPair encBits encBits)
          (lam, (encPair encUnary encBits (lam, q.2.2.1),
            encPair encBits encBool (G.G q.2.1,
              xor ((GGM.eval G.G q.1 (G.G q.2.1)).headD false) b)))))
        Gset le_rfl (fun q hq => by rw [show q.2.2.2 = _ from hq, sub_self, abs_zero])
      rw [add_zero] at hbound
      have hbad_eq : μ.toOuterMeasure Gsetᶜ =
          ((BitString.uniformList lam).bind fun k =>
            (BitString.uniformList lam).bind fun r =>
              (O.obfEval lam ⟨lam, Csw lam [] k true⟩).bind fun pkObf =>
                (O.evalBit pkObf r).map fun y =>
                  decide (y ≠ (GGM.eval G.G k (G.G r)).headD false)) true := by
        rw [PMF.toOuterMeasure_apply]
        have hmap : ∑' q, Gsetᶜ.indicator (fun x => μ x) q =
            (μ.map fun q => decide (q ∈ Gsetᶜ)) true := by
          rw [PMF.map_apply]
          refine tsum_congr fun q => by by_cases h : q ∈ Gsetᶜ <;> simp [Set.indicator, h]
        rw [hmap]
        dsimp only [μ]
        simp only [PMF.map_bind, PMF.map_comp]
        rfl
      rw [hbad_eq] at hbound
      exact hbound.trans (havg_evalErr lam)
    -- Hybrid 1 ≈ Hybrid 2 (`G.indistinguishable` using classical PPT `obfP`).
    have h12 (b : Bool) : Negligible fun lam =>
        Real.toNNReal |((H1 b lam) true).toReal - ((H2 b lam) true).toReal| := by
      let decIn : Decoder (encPair encUnary encBits) := Decoder.unary.pair Decoder.bits
      let prep12 : List Bool → ProbComp (List Bool) := fun raw =>
        let lam := (decIn.decode raw).1
        let t := (decIn.decode raw).2
        do
          let k ← BitString.sampleList lam
          let pkObf ← obfP (lam, ⟨lam, Csw lam [] k true⟩)
          pure (encPair encUnary (encPair encBits encBits)
            (lam, (encPair encUnary encBits (lam, pkObf),
              encPair encBits encBool (t, xor ((GGM.eval G.G k t).headD false) b))))
      have hprep12 : IsPPTOn encBits encBits prep12 := by
        have hd := decIn.computableInPolyTime
        have hlam := (ComputableInPolyTime.fst encUnary encBits).comp hd
        have ht := (ComputableInPolyTime.snd encUnary encBits).comp hd
        have h1 : IsPPTOn encBits encBits
            (fun raw => BitString.sampleList (decIn.decode raw).1) := hlam.sampleList
        let e1 := encPair encBits encBits
        have hraw1 := ComputableInPolyTime.fst encBits encBits
        have hk1 := ComputableInPolyTime.snd encBits encBits
        have hlam1 := hlam.comp hraw1
        have hcirc1 := hCsw_pt.comp
          ((hlam1.prod ((ComputableInPolyTime.const (encOut := encBits) []).prod hk1)).prod
            (ComputableInPolyTime.const (encOut := encBool) true))
        have h2 : IsPPTOn e1 encBits
            (fun p : List Bool × List Bool =>
              let lam := (decIn.decode p.1).1
              obfP (lam, ⟨lam, Csw lam [] p.2 true⟩)) :=
          hobfP_pt.preprocess (hlam1.prod hcirc1)
        have hpost : ComputableInPolyTime
            (fun q : (List Bool × List Bool) × List Bool =>
              let lam := (decIn.decode q.1.1).1
              let t := (decIn.decode q.1.1).2
              encPair encUnary (encPair encBits encBits)
                (lam, (encPair encUnary encBits (lam, q.2),
                  encPair encBits encBool (t, xor ((GGM.eval G.G q.1.2 t).headD false) b))))
            (encPair e1 encBits) encBits := by
          have hp := ComputableInPolyTime.fst e1 encBits
          have hpkObf := ComputableInPolyTime.snd e1 encBits
          have hraw2 := hraw1.comp hp
          have hk2 := hk1.comp hp
          have hlam2 := hlam.comp hraw2
          have ht2 := ht.comp hraw2
          have hpk := ComputableInPolyTime.encoding_comp (hlam2.prod hpkObf)
          have hval := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
            ((GGM.computableInPolyTime_eval G.polyTime_G).comp (hk2.prod ht2))
          have hbit := computableInPolyTime_bool_xor.comp
            (hval.prod (ComputableInPolyTime.const (encOut := encBool) b))
          have hct := ComputableInPolyTime.encoding_comp (ht2.prod hbit)
          exact ComputableInPolyTime.encoding_comp (hlam2.prod (hpk.prod hct))
        exact h1.bind_with (h2.bind_with hpost.isPPTOn)
      let A12 : ClassicalQPT := D.bindProb prep12 hprep12
      have hA12 (lam : ℕ) (t : List Bool) :
          A12.evalBit (encPair encUnary encBits (lam, t)) =
            (BitString.uniformList lam).bind fun k =>
              (O.obfEval lam ⟨lam, Csw lam [] k true⟩).bind fun pkObf =>
                D.evalBit (encPair encUnary (encPair encBits encBits)
                  (lam, (encPair encUnary encBits (lam, pkObf),
                    encPair encBits encBool (t, xor ((GGM.eval G.G k t).headD false) b)))) := by
        rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_bindProb]
        dsimp only [prep12]
        rw [decIn.decode_enc, ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_bind,
          PMF.map_bind]
        congr 1; funext k
        rw [ProbComp.eval_bind, ← hobfP_eq, ← ClassicalEncObf.obfEval_eq, PMF.bind_bind,
          PMF.map_bind]
        congr 1; funext pkObf
        rw [ProbComp.eval_pure, PMF.pure_bind, ← ClassicalQPT.evalBit_eq]
      refine (G.indistinguishable A12).congr fun lam => ?_
      simp_rw [hA12]
      rfl
    -- Hybrid 2 ≈ Hybrid 3 (PRG sparsity `|Im(G_λ)| / 2^{2λ+1} ≤ 2^{-λ}` + `O.IsIOSecure`).
    have h23 (b : Bool) : Negligible fun lam =>
        Real.toNNReal |((H2 b lam) true).toReal - ((H3 b lam) true).toReal| := by
      let imG (lam : ℕ) : Finset (List Bool) :=
        Finset.univ.image fun r : BitString lam => G.G (List.ofFn r)
      let goodKT (lam : ℕ) : Finset (List Bool × List Bool) :=
        (finsetBitsEq lam ×ˢ finsetBitsEq (2 * lam + 1)).filter fun kt => kt.2 ∉ imG lam
      let gapKT (lam : ℕ) (kt : List Bool × List Bool) : ℝ :=
        |(((O.obfEval lam ⟨lam, Csw lam [] kt.1 true⟩).bind fun pkObf =>
            D.evalBit (encPair encUnary (encPair encBits encBits)
              (lam, (encPair encUnary encBits (lam, pkObf),
                encPair encBits encBool
                  (kt.2, xor ((GGM.eval G.G kt.1 kt.2).headD false) b))))) true).toReal -
         (((O.obfEval lam ⟨lam,
            Csw lam kt.2 (encList encBits (ggmPuncKey G.G kt.1 kt.2)) true⟩).bind fun pkObf =>
            D.evalBit (encPair encUnary (encPair encBits encBits)
              (lam, (encPair encUnary encBits (lam, pkObf),
                encPair encBits encBool
                  (kt.2, xor ((GGM.eval G.G kt.1 kt.2).headD false) b))))) true).toReal|
      let worstKT (lam : ℕ) : List Bool × List Bool :=
        if hne : (goodKT lam).Nonempty then
          (Finset.exists_max_image (goodKT lam) (gapKT lam) hne).choose
        else ([], [])
      have hworst_spec (lam : ℕ) (kt : List Bool × List Bool) (hkt : kt ∈ goodKT lam) :
          gapKT lam kt ≤ gapKT lam (worstKT lam) ∧ worstKT lam ∈ goodKT lam := by
        have hne : (goodKT lam).Nonempty := ⟨kt, hkt⟩
        dsimp only [worstKT]; rw [dite_eq_left hne]
        have hs := (Finset.exists_max_image (goodKT lam) (gapKT lam) hne).choose_spec
        exact ⟨hs.2 kt hkt, hs.1⟩
      -- Wrapper `Dwrap` taking `(lam, (ct, pkObf))` and invoking `D(lam, ((lam, pkObf), ct))`.
      let decW : Decoder (encPair encUnary (encPair encBits encBits)) :=
        Decoder.unary.pair (Decoder.bits.pair Decoder.bits)
      let Dwrap : ClassicalQPT := D.bindProb
        (fun raw =>
          let lam := (decW.decode raw).1
          let ct := (decW.decode raw).2.1
          let pkObf := (decW.decode raw).2.2
          pure (encPair encUnary (encPair encBits encBits)
            (lam, (encPair encUnary encBits (lam, pkObf), ct))))
        (by
          have hd := decW.computableInPolyTime
          have hlam := (ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hd
          have hp2 := (ComputableInPolyTime.snd encUnary (encPair encBits encBits)).comp hd
          have hct := (ComputableInPolyTime.fst encBits encBits).comp hp2
          have hpkObf := (ComputableInPolyTime.snd encBits encBits).comp hp2
          have hpk := ComputableInPolyTime.encoding_comp (hlam.prod hpkObf)
          exact (ComputableInPolyTime.encoding_comp (hlam.prod (hpk.prod hct))).isPPTOn)
      have hDwrap (lam : ℕ) (ct pkObf : List Bool) :
          Dwrap.evalBit (encPair encUnary (encPair encBits encBits) (lam, (ct, pkObf))) =
            D.evalBit (encPair encUnary (encPair encBits encBits)
              (lam, (encPair encUnary encBits (lam, pkObf), ct))) := by
        rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_bindProb, decW.decode_enc,
          ProbComp.eval_pure, PMF.pure_bind, ← ClassicalQPT.evalBit_eq]
      let zAdv (lam : ℕ) : List Bool :=
        encPair encBits encBool
          ((worstKT lam).2, xor ((GGM.eval G.G (worstKT lam).1 (worstKT lam).2).headD false) b)
      have hzAdv_pb : PolynomiallyBounded fun lam => (zAdv lam).length := by
        rw [polynomiallyBounded_iff_le]
        refine ⟨4, 1, fun lam => ?_⟩
        have htlen : (worstKT lam).2.length ≤ 2 * lam + 1 := by
          by_cases hne : (goodKT lam).Nonempty
          · obtain ⟨_, hmem⟩ := hworst_spec lam hne.choose hne.choose_spec
            simp only [goodKT, Finset.mem_filter, Finset.mem_product, mem_finsetBitsEq] at hmem
            omega
          · dsimp only [worstKT]; rw [dite_eq_right hne]; simp
        have hlen : (zAdv lam).length = 2 * (worstKT lam).2.length + 1 + 1 := by
          simp [zAdv, encBits_apply, encBool_apply]
        simp only [pow_one]
        omega
      obtain ⟨Bnu, hBnu⟩ := exists_nonUniformQPT_of_classicalQPT_advice Dwrap zAdv hzAdv_pb
      let C0 (lam : ℕ) : Circuit Boolean.signature lam 1 :=
        Csw lam [] (worstKT lam).1 true
      let C1 (lam : ℕ) : Circuit Boolean.signature lam 1 :=
        if (goodKT lam).Nonempty then
          Csw lam (worstKT lam).2
            (encList encBits (ggmPuncKey G.G (worstKT lam).1 (worstKT lam).2)) true
        else Csw lam [] (worstKT lam).1 true
      have hC0_sz (lam : ℕ) : (C0 lam).size = s' lam := hCsw_sz lam _ _ true
      have hC1_sz (lam : ℕ) : (C1 lam).size = s' lam := by
        dsimp only [C1]; split_ifs <;> exact hCsw_sz lam _ _ true
      have hC_equiv (lam : ℕ) (r : BitString lam) :
          (C0 lam).eval Boolean.interpretation r 0 = (C1 lam).eval Boolean.interpretation r 0 := by
        dsimp only [C0, C1]
        by_cases hne : (goodKT lam).Nonempty
        · rw [ite_eq_left hne]
          obtain ⟨_, hmem⟩ := hworst_spec lam hne.choose hne.choose_spec
          simp only [goodKT, Finset.mem_filter, Finset.mem_product, mem_finsetBitsEq] at hmem
          have hk_len : (worstKT lam).1.length = lam := hmem.1.1
          have ht_len : (worstKT lam).2.length = 2 * lam + 1 := hmem.1.2
          have hpk_len : (ggmPuncKey G.G (worstKT lam).1 (worstKT lam).2).length = 2 * lam + 1 := by
            rw [length_ggmPuncKey, ht_len]
          have hpk_w : ∀ w ∈ ggmPuncKey G.G (worstKT lam).1 (worstKT lam).2, w.length ≤ lam :=
            fun w hw => (length_le_of_mem_ggmPuncKey G.G _ _ w hw).trans (by omega)
          rw [hCsw_norm lam _ hk_len r, hCsw_punc lam _ _ ht_len hpk_len hpk_w r]
          have hGr_len : (G.G (List.ofFn r)).length = (worstKT lam).2.length := by
            rw [G.length_G, List.length_ofFn, ht_len]
          have hGr_ne : G.G (List.ofFn r) ≠ (worstKT lam).2 := fun heq =>
            hmem.2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, heq⟩)
          rw [ggmPuncEval_eq_eval G.G (worstKT lam).1 (worstKT lam).2 (G.G (List.ofFn r))
            hGr_len hGr_ne]
        · rw [ite_eq_right hne]
      have hio_negl := hO.2 (fun lam => lam) C0 C1 hid_pb
        (by simpa only [hC0_sz] using hs'_pb) (fun lam => by rw [hC0_sz, hC1_sz]) hC_equiv Bnu
      have hgap_negl : Negligible fun lam =>
          Real.toNNReal (if (goodKT lam).Nonempty then gapKT lam (worstKT lam) else 0) := by
        refine hio_negl.congr fun lam => ?_
        by_cases hne : (goodKT lam).Nonempty
        · simp only [hne, ↓reduceIte, C0, C1, gapKT]
          simp_rw [hBnu lam, hDwrap lam]
          rfl
        · simp only [hne, ↓reduceIte, C0, C1, sub_self, abs_zero]
      have hgeom_negl : Negligible fun lam => ((1 / 2 : ℝ≥0)) ^ lam :=
        negligible_geometric (by norm_num)
      refine negligible_of_le (hgeom_negl.add hgap_negl) fun lam => ?_
      dsimp only [Pi.add_apply]
      rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_pow,
        Real.coe_toNNReal _ (abs_nonneg _),
        Real.coe_toNNReal _ (by split_ifs <;> [exact abs_nonneg _; exact le_rfl])]
      let μ := (BitString.uniformList (2 * lam + 1)).bind fun t =>
        (BitString.uniformList lam).map fun k => (k, t)
      let Gset : Set (List Bool × List Bool) := { kt | kt ∈ goodKT lam }
      have hH2_eq : H2 b lam = μ.bind fun kt =>
          (O.obfEval lam ⟨lam, Csw lam [] kt.1 true⟩).bind fun pkObf =>
            D.evalBit (encPair encUnary (encPair encBits encBits)
              (lam, (encPair encUnary encBits (lam, pkObf),
                encPair encBits encBool
                  (kt.2, xor ((GGM.eval G.G kt.1 kt.2).headD false) b)))) := by
        dsimp only [H2, μ]; rw [PMF.bind_bind]
        congr 1; funext t; rw [PMF.bind_map]; rfl
      have hH3_eq : H3 b lam = μ.bind fun kt =>
          (O.obfEval lam ⟨lam,
            Csw lam kt.2 (encList encBits (ggmPuncKey G.G kt.1 kt.2)) true⟩).bind fun pkObf =>
            D.evalBit (encPair encUnary (encPair encBits encBits)
              (lam, (encPair encUnary encBits (lam, pkObf),
                encPair encBits encBool
                  (kt.2, xor ((GGM.eval G.G kt.1 kt.2).headD false) b)))) := by
        dsimp only [H3, μ]; rw [PMF.bind_bind]
        congr 1; funext t; rw [PMF.bind_map]; rfl
      rw [hH2_eq, hH3_eq]
      have hgood_bd : ∀ kt ∈ Gset,
          gapKT lam kt ≤ (if (goodKT lam).Nonempty then gapKT lam (worstKT lam) else 0) := by
        intro kt hkt
        have hne : (goodKT lam).Nonempty := ⟨kt, hkt⟩
        rw [ite_eq_left hne]
        exact (hworst_spec lam kt hkt).1
      have hbad_le : (μ.toOuterMeasure Gsetᶜ).toReal ≤ ((1 / 2 : ℝ≥0) : ℝ) ^ lam := by
        have hsub : μ.toOuterMeasure Gsetᶜ ≤
            (BitString.uniformList (2 * lam + 1)).toOuterMeasure (imG lam : Set (List Bool)) := by
          rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
          have hL : ∑' kt, Gsetᶜ.indicator (fun x => μ x) kt =
              (μ.map fun kt => decide (kt ∈ Gsetᶜ)) true := by
            rw [PMF.map_apply]
            refine tsum_congr fun kt => by by_cases h : kt ∈ Gsetᶜ <;> simp [Set.indicator, h]
          have hR : ∑' t, (imG lam : Set (List Bool)).indicator
              (fun x => BitString.uniformList (2 * lam + 1) x) t =
              ((BitString.uniformList (2 * lam + 1)).map fun t => decide (t ∈ imG lam)) true := by
            rw [PMF.map_apply]
            refine tsum_congr fun t => by by_cases h : t ∈ imG lam <;> simp [Set.indicator, h]
          rw [hL, hR]
          dsimp only [μ]
          rw [PMF.map_bind, PMF.bind_apply, PMF.map_apply]
          refine tsum_le_tsum fun t => ?_
          by_cases ht : t ∈ (BitString.uniformList (2 * lam + 1)).support
          · have ht_len := BitString.length_of_mem_support_uniformList ht
            by_cases him : t ∈ imG lam
            · simp only [him, decide_true, ↓reduceIte]
              exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
            · have hfalse : decide (t ∈ imG lam) = false := decide_eq_false him
              rw [hfalse, ite_eq_right (by decide : (true : Bool) ≠ false)]
              have hzero : ((BitString.uniformList lam).map (fun k => (k, t))).map
                  (fun kt => decide (kt ∈ Gsetᶜ)) true = 0 := by
                rw [PMF.map_comp, PMF.map_apply]
                refine tsum_eq_zero_iff.mpr fun k => ?_
                by_cases hk : k ∈ (BitString.uniformList lam).support
                · have hk_len := BitString.length_of_mem_support_uniformList hk
                  have hmem : (k, t) ∈ Gset := by
                    simp only [Gset, Set.mem_ofPred_eq, goodKT, Finset.mem_filter,
                      Finset.mem_product, mem_finsetBitsEq]
                    exact ⟨⟨hk_len, ht_len⟩, him⟩
                  simp [hmem]
                · simp [(PMF.apply_eq_zero_iff _ _).mpr hk]
              rw [hzero, mul_zero]
          · simp [(PMF.apply_eq_zero_iff _ _).mpr ht]
        have hne_top : (BitString.uniformList (2 * lam + 1)).toOuterMeasure
            (imG lam : Set (List Bool)) ≠ ⊤ := by
          have hle1 : (BitString.uniformList (2 * lam + 1)).toOuterMeasure
              (imG lam : Set (List Bool)) ≤ 1 := by
            rw [PMF.toOuterMeasure_apply, ← (BitString.uniformList (2 * lam + 1)).tsum_coe]
            refine tsum_le_tsum fun t => by
              by_cases h : t ∈ (imG lam : Set (List Bool)) <;> simp [Set.indicator, h]
          exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
        have hcard : (imG lam).card ≤ 2 ^ lam := by
          calc (imG lam).card ≤ (Finset.univ : Finset (BitString lam)).card := Finset.card_image_le
            _ = 2 ^ lam := by simp
        calc (μ.toOuterMeasure Gsetᶜ).toReal
            ≤ ((BitString.uniformList (2 * lam + 1)).toOuterMeasure
                (imG lam : Set (List Bool))).toReal := ENNReal.toReal_mono hne_top hsub
          _ ≤ ((imG lam).card : ℝ) / (2 ^ (2 * lam + 1) : ℝ) :=
                uniformList_toOuterMeasure_finset_le (2 * lam + 1) (imG lam)
          _ ≤ (2 ^ lam : ℝ) / (2 ^ (2 * lam + 1) : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ ≤ ((1 / 2 : ℝ≥0) : ℝ) ^ lam := by
                have h2 : (2 : ℝ) ^ (2 * lam + 1) = (2 : ℝ) ^ lam * (2 : ℝ) ^ lam * 2 := by
                  rw [← pow_add, ← pow_succ]; ring_nf
                rw [h2]
                push_cast
                rw [one_div, inv_pow, div_le_iff₀ (by positivity)]
                have hpos : (0 : ℝ) < (2 : ℝ) ^ lam := by positivity
                field_simp
                nlinarith
      exact (abs_bind_sub_le_bad_add_good μ _ _ Gset
        (by split_ifs <;> [exact abs_nonneg _; exact le_rfl]) hgood_bd).trans
        (add_le_add hbad_le le_rfl)
    -- Hybrid 3 ≈ Hybrid 4 (`G.ggmPunc_indistinguishable` using classical PPT `obfP`).
    have h34 (b : Bool) : Negligible fun lam =>
        Real.toNNReal |((H3 b lam) true).toReal - ((H4 b lam) true).toReal| := by
      let eIn := encPair encUnary (encPair encBits (encPair (encList encBits) encBits))
      let decIn : Decoder eIn :=
        Decoder.unary.pair (Decoder.bits.pair ((Decoder.list Decoder.bits).pair Decoder.bits))
      let prep34 : List Bool → ProbComp (List Bool) := fun raw =>
        let lam := (decIn.decode raw).1
        let t := (decIn.decode raw).2.1
        let pk := (decIn.decode raw).2.2.1
        let y := (decIn.decode raw).2.2.2
        do
          let pkObf ← obfP (lam, ⟨lam, Csw lam t (encList encBits pk) true⟩)
          pure (encPair encUnary (encPair encBits encBits)
            (lam, (encPair encUnary encBits (lam, pkObf),
              encPair encBits encBool (t, xor (y.headD false) b))))
      have hprep34 : IsPPTOn encBits encBits prep34 := by
        have hd := decIn.computableInPolyTime
        have hlam := (ComputableInPolyTime.fst encUnary _).comp hd
        have hp2 := (ComputableInPolyTime.snd encUnary _).comp hd
        have ht := (ComputableInPolyTime.fst encBits _).comp hp2
        have hp3 := (ComputableInPolyTime.snd encBits _).comp hp2
        have hpkL := (ComputableInPolyTime.fst (encList encBits) encBits).comp hp3
        have hy := (ComputableInPolyTime.snd (encList encBits) encBits).comp hp3
        have hpkEnc := ComputableInPolyTime.encoding_comp hpkL
        have hcirc := hCsw_pt.comp
          ((hlam.prod (ht.prod hpkEnc)).prod (ComputableInPolyTime.const (encOut := encBool) true))
        have h1 : IsPPTOn encBits encBits
            (fun raw =>
              let lam := (decIn.decode raw).1
              let t := (decIn.decode raw).2.1
              let pk := (decIn.decode raw).2.2.1
              obfP (lam, ⟨lam, Csw lam t (encList encBits pk) true⟩)) :=
          hobfP_pt.preprocess (hlam.prod hcirc)
        have hpost : ComputableInPolyTime
            (fun q : List Bool × List Bool =>
              let lam := (decIn.decode q.1).1
              let t := (decIn.decode q.1).2.1
              let y := (decIn.decode q.1).2.2.2
              encPair encUnary (encPair encBits encBits)
                (lam, (encPair encUnary encBits (lam, q.2),
                  encPair encBits encBool (t, xor (y.headD false) b))))
            (encPair encBits encBits) encBits := by
          have hraw := ComputableInPolyTime.fst encBits encBits
          have hpkObf := ComputableInPolyTime.snd encBits encBits
          have hlam' := hlam.comp hraw
          have ht' := ht.comp hraw
          have hy' := hy.comp hraw
          have hpk := ComputableInPolyTime.encoding_comp (hlam'.prod hpkObf)
          have hyb := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
            hy'
          have hbit := computableInPolyTime_bool_xor.comp
            (hyb.prod (ComputableInPolyTime.const (encOut := encBool) b))
          have hct := ComputableInPolyTime.encoding_comp (ht'.prod hbit)
          exact ComputableInPolyTime.encoding_comp (hlam'.prod (hpk.prod hct))
        exact h1.bind_with hpost.isPPTOn
      let A34 : ClassicalQPT := D.bindProb prep34 hprep34
      have hA34 (lam : ℕ) (t : List Bool) (pk : List (List Bool)) (y : List Bool) :
          A34.evalBit (encPair encUnary (encPair encBits (encPair (encList encBits) encBits))
            (lam, (t, (pk, y)))) =
            (O.obfEval lam ⟨lam, Csw lam t (encList encBits pk) true⟩).bind fun pkObf =>
              D.evalBit (encPair encUnary (encPair encBits encBits)
                (lam, (encPair encUnary encBits (lam, pkObf),
                  encPair encBits encBool (t, xor (y.headD false) b)))) := by
        rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_bindProb]
        dsimp only [prep34]
        have hdec : decIn.decode (encPair encUnary (encPair encBits
            (encPair (encList encBits) encBits)) (lam, (t, (pk, y)))) = (lam, (t, (pk, y))) :=
          decIn.decode_enc (lam, (t, (pk, y)))
        rw [hdec, ProbComp.eval_bind, ← hobfP_eq, ← ClassicalEncObf.obfEval_eq, PMF.bind_bind,
          PMF.map_bind]
        congr 1; funext pkObf
        rw [ProbComp.eval_pure, PMF.pure_bind, ← ClassicalQPT.evalBit_eq]
      have hL_pt : ComputableInPolyTime (fun lam => 2 * lam + 1) encUnary encUnary :=
        ((ComputableInPolyTime.const 2).unary_mul'
          (ComputableInPolyTime.id' (encIn := encUnary))).unary_add' (.const 1)
      refine (G.ggmPunc_indistinguishable (fun lam => 2 * lam + 1) hL_pt A34).congr fun lam => ?_
      rw [game_advantage_eq_toNNReal]
      simp_rw [hA34]
      rfl
    -- Hybrid 4 (`b = true` vs `b = false`) is identically zero for `lam ≥ 1`.
    have h4_eq (lam : ℕ) (hlam : 1 ≤ lam) : H4 true lam = H4 false lam := by
      dsimp only [H4]
      congr 1; funext t; congr 1; funext pkBits
      have hrew (b : Bool) :
          ((BitString.uniformList lam).bind fun y =>
            (O.obfEval lam ⟨lam,
              Csw lam t (encList encBits (BitString.listRows (2 * lam + 1) lam pkBits)) true⟩).bind
              fun pkObf =>
                D.evalBit (encPair encUnary (encPair encBits encBits)
                  (lam, (encPair encUnary encBits (lam, pkObf),
                    encPair encBits encBool (t, xor (y.headD false) b))))) =
          ((BitString.uniformList lam).map fun y => xor (y.headD false) b).bind fun bit =>
            (O.obfEval lam ⟨lam,
              Csw lam t (encList encBits (BitString.listRows (2 * lam + 1) lam pkBits)) true⟩).bind
              fun pkObf =>
                D.evalBit (encPair encUnary (encPair encBits encBits)
                  (lam, (encPair encUnary encBits (lam, pkObf),
                    encPair encBits encBool (t, bit)))) := by
        rw [PMF.bind_map]; rfl
      rw [hrew true, hrew false, uniformList_map_headD_xor hlam true,
        uniformList_map_headD_xor hlam false]
    -- Combine Hybrids 0..4 via triangle inequality for `lam ≥ 1`.
    refine negligible_of_eventually_le
      ((((h01 true).add (h12 true)).add ((h23 true).add (h34 true))).add
        (((h34 false).add (h23 false)).add ((h12 false).add (h01 false))))
      (eventually_atTop.mpr ⟨1, fun lam hlam => ?_⟩)
    dsimp only [Pi.add_apply]
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_add, Real.coe_toNNReal _ (abs_nonneg _)]
    set p0t := ((H0 true lam) true).toReal
    set p1t := ((H1 true lam) true).toReal
    set p2t := ((H2 true lam) true).toReal
    set p3t := ((H3 true lam) true).toReal
    set p4 := ((H4 true lam) true).toReal
    set p3f := ((H3 false lam) true).toReal
    set p2f := ((H2 false lam) true).toReal
    set p1f := ((H1 false lam) true).toReal
    set p0f := ((H0 false lam) true).toReal
    have hp4f : ((H4 false lam) true).toReal = p4 := by
      dsimp only [p4]; rw [h4_eq lam hlam]
    rw [hp4f]
    linarith [abs_sub_le p0t p1t p0f, abs_sub_le p1t p2t p0f, abs_sub_le p2t p3t p0f,
      abs_sub_le p3t p4 p0f, abs_sub_le p4 p3f p0f, abs_sub_le p3f p2f p0f,
      abs_sub_le p2f p1f p0f, abs_sub_comm p4 p3f, abs_sub_comm p3f p2f,
      abs_sub_comm p2f p1f, abs_sub_comm p1f p0f]
  refine ⟨G, genP, enc1Q, dec1P, hgenP, hdec1P, henc1Q_eval, ?_, hcorr, hind⟩
  intro lam pksk hpksk
  rw [hgenP_eval lam, PMF.mem_support_bind_iff] at hpksk
  obtain ⟨k, _, hmk⟩ := hpksk
  rw [PMF.mem_support_map_iff] at hmk
  obtain ⟨pkObf, _, heq⟩ := hmk
  exact ⟨pkObf, congrArg Prod.fst heq.symm⟩

/-! ### Lemma `lem:PKE` and Corollary `cor:QCCCPKE` -/

/-- **Lemma `lem:PKE`** (`implication.tex:229-231`, Sahai–Waters): assuming $(\CC, \CC, \CC)$-iO
for classical circuits and post-quantum one-way functions (`QuantumOWF`), there exists an IND-CPA
secure classical public-key encryption scheme (`ClassicalPKE`). -/
theorem lem_PKE {O : ClassicalEncObf .C .C} (hO : O.IsIO) (hOWF : Nonempty QuantumOWF) :
    Nonempty ClassicalPKE := by
  obtain ⟨W⟩ := hOWF
  obtain ⟨G, genP, enc1Q, dec1P, hgenP, hdec1P, henc1Q_eval, hpk_fmt, hcorrQ, hindQ⟩ :=
    exists_sw_singleBit hO W
  obtain ⟨evalP, hevalP_pt, hevalP_eq⟩ := O.evalPPT rfl
  let decPk : Decoder (encPair encUnary encBits) := Decoder.unary.pair Decoder.bits
  let enc1P : List Bool × Bool → ProbComp (List Bool) := fun p =>
    let lam := (decPk.decode p.1).1
    let pkObf := (decPk.decode p.1).2
    do
      let r ← BitString.sampleList lam
      let y ← evalP (pkObf, r)
      pure (encPair encBits encBool (G.G r, xor (y.headD false) p.2))
  have henc1P : IsPPTOn (encPair encBits encBool) encBits enc1P := by
    have hpk := ComputableInPolyTime.fst encBits encBool
    have hb := ComputableInPolyTime.snd encBits encBool
    have hdec := decPk.computableInPolyTime.comp hpk
    have hlam := (ComputableInPolyTime.fst encUnary encBits).comp hdec
    have hpkObf := (ComputableInPolyTime.snd encUnary encBits).comp hdec
    have h1 : IsPPTOn (encPair encBits encBool) encBits
        (fun p : List Bool × Bool => BitString.sampleList (decPk.decode p.1).1) := hlam.sampleList
    let e1 := encPair (encPair encBits encBool) encBits
    have hp1 := ComputableInPolyTime.fst (encPair encBits encBool) encBits
    have hr1 := ComputableInPolyTime.snd (encPair encBits encBool) encBits
    have h2 : IsPPTOn e1 encBits
        (fun q : (List Bool × Bool) × List Bool => evalP ((decPk.decode q.1.1).2, q.2)) :=
      hevalP_pt.preprocess ((hpkObf.comp hp1).prod hr1)
    have hpost : ComputableInPolyTime
        (fun q : ((List Bool × Bool) × List Bool) × List Bool =>
          encPair encBits encBool (G.G q.1.2, xor (q.2.headD false) q.1.1.2))
        (encPair e1 encBits) encBits := by
      have hp := ComputableInPolyTime.fst e1 encBits
      have hy := ComputableInPolyTime.snd e1 encBits
      have hGr := G.polyTime_G.comp (hr1.comp hp)
      have hyb := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hy
      have hbit := computableInPolyTime_bool_xor.comp (hyb.prod (hb.comp (hp1.comp hp)))
      exact ComputableInPolyTime.encoding_comp (hGr.prod hbit)
    exact h1.bind_with (h2.bind_with hpost.isPPTOn)
  have henc1P_eq (lam : ℕ) (pkObf : List Bool) (b : Bool) :
      ProbComp.eval (enc1P (encPair encUnary encBits (lam, pkObf), b)) =
        enc1Q.eval (encPair encBits encBits (encPair encUnary encBits (lam, pkObf), [b])) := by
    rw [henc1Q_eval lam pkObf b]
    dsimp only [enc1P]
    rw [decPk.decode_enc, ProbComp.eval_bind, BitString.eval_sampleList]
    congr 1; funext r
    rw [ProbComp.eval_bind, ← hevalP_eq, ClassicalEncObf.evalBit_eq, ClassicalQPT.evalBit_eq,
      PMF.map_comp]
    simp only [ProbComp.eval_pure]
    rfl
  refine ClassicalPKE.ofSingleBit genP enc1P dec1P hgenP henc1P hdec1P ?_ ?_
  · intro b
    refine (hcorrQ b).congr fun lam => ?_
    congr 2
    refine pmf_bind_congr_support _ _ _ fun pksk hpksk => ?_
    obtain ⟨pkObf, hpk⟩ := hpk_fmt lam pksk hpksk
    rw [hpk, henc1P_eq lam pkObf b]
  · intro D
    refine (hindQ D).congr fun lam => ?_
    have hside (b : Bool) :
        ((ProbComp.eval (genP lam)).bind fun pksk =>
          (enc1Q.eval (encPair encBits encBits (pksk.1, [b]))).bind fun ct =>
            D.evalBit (encPair encUnary (encPair encBits encBits) (lam, (pksk.1, ct)))) =
        ((ProbComp.eval (genP lam)).bind fun pksk =>
          (ProbComp.eval (enc1P (pksk.1, b))).bind fun ct =>
            D.evalBit (encPair encUnary (encPair encBits encBits) (lam, (pksk.1, ct)))) := by
      refine pmf_bind_congr_support _ _ _ fun pksk hpksk => ?_
      obtain ⟨pkObf, hpk⟩ := hpk_fmt lam pksk hpksk
      rw [hpk, henc1P_eq lam pkObf b]
    rw [hside true, hside false]

/-- **Corollary `cor:QCCCPKE`** (`implication.tex:234-236`): assuming $(\CC, \QQ, \CC)$-iO for
classical circuits and post-quantum one-way functions (`QuantumOWF`), there exists an IND-CPA
secure QCCC public-key encryption scheme (`QCCCPKE`). -/
theorem cor_QCCCPKE {O : ClassicalEncObf .C .Q} (hO : O.IsIO) (hOWF : Nonempty QuantumOWF) :
    Nonempty QCCCPKE := by
  obtain ⟨W⟩ := hOWF
  obtain ⟨_, genP, enc1Q, dec1P, hgenP, hdec1P, _, _, hcorrQ, hindQ⟩ :=
    exists_sw_singleBit hO W
  let genQ : ClassicalQPT := ClassicalQPT.ofProbComp
    (fun raw => (encPair encBits encBits) <$> genP raw.length)
    ((hgenP.preprocess ComputableInPolyTime.length_bits).map
      (ComputableInPolyTime.encoding_comp
        (ComputableInPolyTime.id' (encIn := encPair encBits encBits))))
  let dec1Q : ClassicalQPT := ClassicalQPT.ofProbComp
    (fun raw => (fun b => [b]) <$> dec1P (unframe raw, dropFrame raw))
    ((hdec1P.preprocess (ComputableInPolyTime.unframe.prod ComputableInPolyTime.dropFrame)).map
      (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := encBool))))
  have hgenQ (lam : ℕ) :
      genQ.eval (encUnary lam) = (ProbComp.eval (genP lam)).map (encPair encBits encBits) := by
    dsimp only [genQ]
    rw [ClassicalQPT.eval_ofProbComp, encUnary_apply, List.length_replicate, ProbComp.eval_map]
  have hdec1Q (sk ct : List Bool) :
      dec1Q.evalBit (encPair encBits encBits (sk, ct)) = ProbComp.eval (dec1P (sk, ct)) := by
    rw [ClassicalQPT.evalBit_eq]
    dsimp only [dec1Q]
    rw [ClassicalQPT.eval_ofProbComp, unframe_encPair_encBits, dropFrame_encPair_encBits,
      ProbComp.eval_map, PMF.map_comp]
    have hid : ((fun w : List Bool => w.headD false) ∘ fun b : Bool => [b]) = id :=
      funext fun _ => rfl
    rw [hid, PMF.map_id]
  obtain ⟨S, -, -, -⟩ := QCCCPKE.ofSingleBit genQ enc1Q dec1Q
    (fun b => (hcorrQ b).congr fun lam => by
      congr 2
      rw [hgenQ lam, PMF.bind_map]
      congr 1; funext pksk
      dsimp only [Function.comp_apply]
      rw [unframe_encPair_encBits, dropFrame_encPair_encBits]
      congr 1; funext ct; rw [hdec1Q])
    (fun D => (hindQ D).congr fun lam => by
      have hside (b : Bool) :
          ((genQ.eval (encUnary lam)).bind fun pksk =>
            (enc1Q.eval (encPair encBits encBits (unframe pksk, [b]))).bind fun ct =>
              D.evalBit (encPair encUnary (encPair encBits encBits) (lam, (unframe pksk, ct)))) =
          ((ProbComp.eval (genP lam)).bind fun pksk =>
            (enc1Q.eval (encPair encBits encBits (pksk.1, [b]))).bind fun ct =>
              D.evalBit (encPair encUnary (encPair encBits encBits) (lam, (pksk.1, ct)))) := by
        rw [hgenQ lam, PMF.bind_map]
        congr 1; funext pksk
        dsimp only [Function.comp_apply]
        rw [unframe_encPair_encBits]
      rw [hside true, hside false])
  exact ⟨S⟩

/-! ### EFID Pairs and Combined Theorems (`thm:CQC_OWF_QCCC_PKE`, `thm:CCC_OWF_PKE`) -/

/-- Constructing a classical-PPT `EFIDPair` from `NP ⊈ i.o.BQP` and any $(\CC, Y, \CC)$-iO scheme
(`implication.tex:238-254`). -/
theorem exists_efidPair_of_classicalObf_io {Y : Mode} {O : ClassicalEncObf .C Y} (hO : O.IsIO)
    (hNP : ¬ ∀ L ∈ Cslib.Complexity.NP encBits, PromiseProblem.ofSet L ∈ ioBQP) :
    Nonempty EFIDPair := by
  classical
  obtain ⟨obfP, hobfP_pt, hobfP_eq⟩ := O.obfPPT rfl
  obtain ⟨m, s, hm_pt, hs_pt, hs_ge, hmain⟩ := thm_main_classical hO hNP
  have hm_pb : PolynomiallyBounded m := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hm_pt
    rw [polynomiallyBounded_iff_le]
    exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  have hs_pb : PolynomiallyBounded s := by
    obtain ⟨c, d, hcd⟩ := exists_poly_bound hs_pt
    rw [polynomiallyBounded_iff_le]
    exact ⟨c, d, fun lam => by simpa [encUnary_apply] using hcd lam⟩
  have hs_pos (lam : ℕ) : 1 ≤ s lam := by
    have h1 : 1 ≤ sMin (m lam) := by
      by_contra h
      have h0 : sMin (m lam) = 0 := by omega
      set c := pointCircuit (List.replicate (m lam) false) (sMin (m lam))
      have hsz : c.size = 0 := by rw [size_pointCircuit (by simp [h0]), h0]
      have hev : c.eval Boolean.interpretation (fun _ => false) 0 = true := by
        rw [eval_pointCircuit]; simp
      cases hwire : c.outputs 0 with
      | input i =>
        have hfalse : c.eval Boolean.interpretation (fun _ => false) 0 = false := by
          simp [Circuits.Circuit.eval, Program.trace_input, hwire]
        exact Bool.noConfusion (hev.symm.trans hfalse)
      | gate j => exact absurd j.isLt (by omega)
    exact le_trans h1 (hs_ge lam)
  let d0 : ℕ → ProbComp (List Bool) := fun lam => do
    let k ← BitString.sampleList (m lam)
    obfP (lam, ⟨k.length, pointCircuit k (s lam)⟩)
  let d1 : ℕ → ProbComp (List Bool) := fun lam =>
    obfP (lam, ⟨m lam, zeroCircuit (m lam) (s lam)⟩)
  have hd0_ppt : IsPPTOn encUnary encBits d0 := by
    have h1 : IsPPTOn encUnary encBits (fun lam => BitString.sampleList (m lam)) :=
      hm_pt.sampleList
    let e1 := encPair encUnary encBits
    have hlam1 := ComputableInPolyTime.fst encUnary encBits
    have hk1 := ComputableInPolyTime.snd encUnary encBits
    have hcirc1 : ComputableInPolyTime
        (fun p : ℕ × List Bool => (⟨p.2.length, pointCircuit p.2 (s p.1)⟩ : BoolCircuit))
        e1 (Boolean.encCircuit 1) :=
      computableInPolyTime_pointCircuit.comp (hk1.prod (hs_pt.comp hlam1))
    exact h1.bind_with (hobfP_pt.preprocess (hlam1.prod hcirc1))
  have hd1_ppt : IsPPTOn encUnary encBits d1 := by
    have hcircZ : ComputableInPolyTime
        (fun lam : ℕ => (⟨m lam, zeroCircuit (m lam) (s lam)⟩ : BoolCircuit))
        encUnary (Boolean.encCircuit 1) :=
      computableInPolyTime_zeroCircuit.comp (hm_pt.prod hs_pt)
    exact hobfP_pt.preprocess ((ComputableInPolyTime.id' (encIn := encUnary)).prod hcircZ)
  have hd0_eval (lam : ℕ) :
      ProbComp.eval (d0 lam) =
        (PMF.uniformOfFintype (BitString (m lam))).bind fun k =>
          O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩ := by
    dsimp only [d0]
    rw [ProbComp.eval_bind, BitString.eval_sampleList, BitString.uniformList, PMF.bind_map]
    congr 1; funext k
    dsimp only [Function.comp_apply]
    rw [← hobfP_eq, ← ClassicalEncObf.obfEval_eq, ← boolCircuit_pointCircuitBit k (s lam)]
  have hd1_eval (lam : ℕ) :
      ProbComp.eval (d1 lam) = O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩ := by
    dsimp only [d1]
    rw [← hobfP_eq, ← ClassicalEncObf.obfEval_eq]
  -- Statistical distance `≥ 1 / 2` via unbounded distinguisher checking `∃ x, Pr[Eval(C, x)=1] ≥
  -- 1/2`.
  have hstatFar : ∃ p : Polynomial ℕ, ∃ N : ℕ, ∀ lam ≥ N,
      1 / (((p.eval lam : ℕ) : ℝ) + 1) ≤
        statDist (ProbComp.eval (d0 lam)) (ProbComp.eval (d1 lam)) := by
    let dist (lam : ℕ) (obfC : List Bool) : Bool :=
      decide (∃ x : BitString (m lam), (1 / 2 : ℝ) ≤ (O.evalBit obfC (List.ofFn x) true).toReal)
    let pAcc (lam : ℕ) (k : BitString (m lam)) : ℝ :=
      (((O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩).map (dist lam)) true).toReal
    have hex_k (lam : ℕ) : ∃ kMin : BitString (m lam), ∀ k, pAcc lam kMin ≤ pAcc lam k :=
      Finset.exists_min_image Finset.univ (pAcc lam) Finset.univ_nonempty |>
        fun ⟨kMin, _, hkMin⟩ => ⟨kMin, fun k => hkMin k (Finset.mem_univ k)⟩
    let kMin (lam : ℕ) : BitString (m lam) := (hex_k lam).choose
    have hkMin_le (lam : ℕ) (k : BitString (m lam)) : pAcc lam (kMin lam) ≤ pAcc lam k :=
      (hex_k lam).choose_spec k
    obtain ⟨N0, hN0⟩ := hO.1 m (fun lam => pointCircuitBit (kMin lam) (s lam)) hm_pb
      (by simpa only [fun lam => size_pointCircuitBit (kMin lam) (hs_ge lam)] using hs_pb)
      (Polynomial.C 4)
    obtain ⟨N1, hN1⟩ := hO.1 m (fun lam => zeroCircuit (m lam) (s lam)) hm_pb
      (by simpa only [fun lam => size_zeroCircuit (hs_pos lam)] using hs_pb)
      (Polynomial.C 4)
    refine ⟨Polynomial.C 1, max N0 N1, fun lam hlam => ?_⟩
    have hlam0 : N0 ≤ lam := le_trans (le_max_left _ _) hlam
    have hlam1 : N1 ≤ lam := le_trans (le_max_right _ _) hlam
    have hgood0 := hN0 lam hlam0
    have hgood1 := hN1 lam hlam1
    simp only [Polynomial.eval_C, Nat.cast_ofNat] at hgood0 hgood1 ⊢
    -- Lower bound `((ProbComp.eval (d0 lam)).map (dist lam) true).toReal ≥ 4 / 5`.
    have hp0_ge : (4 / 5 : ℝ) ≤ (((ProbComp.eval (d0 lam)).map (dist lam)) true).toReal := by
      have hkMin_ge : (4 / 5 : ℝ) ≤ pAcc lam (kMin lam) := by
        let G0 : Set (List Bool) :=
          { obfC | ∀ x : BitString (m lam),
            1 - 1 / ((4 : ℝ) + 1) ≤
              (O.evalBit obfC (List.ofFn x)
                ((pointCircuitBit (kMin lam) (s lam)).eval Boolean.interpretation x 0)).toReal }
        have hsub : (O.obfEval lam ⟨m lam, pointCircuitBit (kMin lam) (s lam)⟩).toOuterMeasure G0 ≤
            ((O.obfEval lam ⟨m lam, pointCircuitBit (kMin lam) (s lam)⟩).map (dist lam)) true := by
          rw [PMF.toOuterMeasure_apply, PMF.map_apply]
          refine tsum_le_tsum fun obfC => ?_
          by_cases hG : obfC ∈ G0
          · have h1 : (4 / 5 : ℝ) ≤ (O.evalBit obfC (List.ofFn (kMin lam)) true).toReal := by
              have hx := hG (kMin lam)
              rw [eval_pointCircuitBit] at hx
              simp only [decide_true] at hx
              linarith
            have hdist : dist lam obfC = true := by
              simp only [dist, decide_eq_true_eq]
              exact ⟨kMin lam, by linarith⟩
            simp [Set.indicator, hG, hdist]
          · simp [Set.indicator, hG]
        have hle := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hsub
        dsimp only [G0] at hle
        change (4 / 5 : ℝ) ≤ ((O.obfEval lam _).map (dist lam) true).toReal
        linarith
      have hge_enn : ENNReal.ofReal (4 / 5 : ℝ) ≤
        ((ProbComp.eval (d0 lam)).map (dist lam)) true := by
        rw [hd0_eval lam, PMF.map_bind, PMF.bind_apply]
        calc ENNReal.ofReal (4 / 5 : ℝ)
            = ∑' k : BitString (m lam),
                PMF.uniformOfFintype (BitString (m lam)) k * ENNReal.ofReal (4 / 5 : ℝ) := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          _ ≤ ∑' k : BitString (m lam),
                PMF.uniformOfFintype (BitString (m lam)) k *
                  ((O.obfEval lam ⟨m lam, pointCircuitBit k (s lam)⟩).map (dist lam)) true := by
              refine tsum_le_tsum fun k => mul_le_mul_of_nonneg_left ?_ zero_le
              exact (ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).mpr
                (hkMin_ge.trans (hkMin_le lam k))
      have := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hge_enn
      rwa [ENNReal.toReal_ofReal (by norm_num)] at this
    -- Upper bound `((ProbComp.eval (d1 lam)).map (dist lam) true).toReal ≤ 1 / 5`.
    have hp1_le : (((ProbComp.eval (d1 lam)).map (dist lam)) true).toReal ≤ 1 / 5 := by
      let G1 : Set (List Bool) :=
        { obfC | ∀ x : BitString (m lam),
          1 - 1 / ((4 : ℝ) + 1) ≤
            (O.evalBit obfC (List.ofFn x)
              ((zeroCircuit (m lam) (s lam)).eval Boolean.interpretation x 0)).toReal }
      have hsub : (O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).toOuterMeasure G1 ≤
          ((O.obfEval lam ⟨m lam, zeroCircuit (m lam) (s lam)⟩).map (dist lam)) false := by
        rw [PMF.toOuterMeasure_apply, PMF.map_apply]
        refine tsum_le_tsum fun obfC => ?_
        by_cases hG : obfC ∈ G1
        · have hdist : dist lam obfC = false := by
            simp only [dist, decide_eq_false_iff_not, not_exists, not_le]
            intro x
            have hx := hG x
            rw [eval_zeroCircuit] at hx
            have hsum : (O.evalBit obfC (List.ofFn x) true).toReal +
                (O.evalBit obfC (List.ofFn x) false).toReal = 1 := by
              have hts := (O.evalBit obfC (List.ofFn x)).tsum_coe
              rw [tsum_bool] at hts
              have h1 := congrArg ENNReal.toReal hts
              rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
                ENNReal.toReal_one] at h1
              linarith
            linarith
          simp [Set.indicator, hG, hdist]
        · simp [Set.indicator, hG]
      have hfalse_ge : (4 / 5 : ℝ) ≤ (((ProbComp.eval (d1 lam)).map (dist lam)) false).toReal := by
        rw [hd1_eval lam]
        have hle := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hsub
        dsimp only [G1] at hle
        linarith
      have hsum : (((ProbComp.eval (d1 lam)).map (dist lam)) true).toReal +
          (((ProbComp.eval (d1 lam)).map (dist lam)) false).toReal = 1 := by
        have hts := ((ProbComp.eval (d1 lam)).map (dist lam)).tsum_coe
        rw [tsum_bool] at hts
        have h1 := congrArg ENNReal.toReal hts
        rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at h1
        linarith
      linarith
    have hsd := abs_sub_map_bool_le_statDist (ProbComp.eval (d0 lam)) (ProbComp.eval (d1 lam))
      (dist lam)
    have hdiff : (3 / 5 : ℝ) ≤ |(((ProbComp.eval (d0 lam)).map (dist lam)) true).toReal -
        (((ProbComp.eval (d1 lam)).map (dist lam)) true).toReal| := by
      have : (3 / 5 : ℝ) ≤ (((ProbComp.eval (d0 lam)).map (dist lam)) true).toReal -
          (((ProbComp.eval (d1 lam)).map (dist lam)) true).toReal := by linarith
      exact this.trans (le_abs_self _)
    linarith
  -- Computational indistinguishability from `thm_main_classical` with `ℓ = 1`.
  have hcompInd (A : ClassicalQPT) : Negligible fun lam =>
      Real.toNNReal
        |(((ProbComp.eval (d0 lam)).bind fun x =>
            A.evalBit (encPair encUnary encBits (lam, x))) true).toReal -
         (((ProbComp.eval (d1 lam)).bind fun x =>
            A.evalBit (encPair encUnary encBits (lam, x))) true).toReal| := by
    let decIn : Decoder (encPair encUnary (encList encBits)) :=
      Decoder.unary.pair (Decoder.list Decoder.bits)
    let A1 : ClassicalQPT := A.bindProb
      (fun raw =>
        pure (encPair encUnary encBits ((decIn.decode raw).1, ((decIn.decode raw).2).headD [])))
      (by
        have hd := decIn.computableInPolyTime
        have hlam := (ComputableInPolyTime.fst encUnary (encList encBits)).comp hd
        have hhead := (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits)
          []).comp ((ComputableInPolyTime.snd encUnary (encList encBits)).comp hd)
        exact (ComputableInPolyTime.encoding_comp (hlam.prod hhead)).isPPTOn)
    have hA1 (lam : ℕ) (x : List Bool) :
        A1.evalBit (encPair encUnary (encList encBits) (lam, [x])) =
          A.evalBit (encPair encUnary encBits (lam, x)) := by
      rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_bindProb, decIn.decode_enc, List.headD_cons,
        ProbComp.eval_pure, PMF.pure_bind, ← ClassicalQPT.evalBit_eq]
    have hiid1 : ∀ {n : ℕ} (_ : n = 1) (μ : PMF (List Bool)) (f : List (List Bool) → PMF Bool),
        (PMF.iid μ n).bind (fun v => f (List.ofFn v)) = μ.bind fun x => f [x] := by
      rintro _ rfl μ f
      change (PMF.iid μ 1).bind (f ∘ List.ofFn) = _
      rw [← PMF.bind_map, map_ofFn_iid_eq_iidList, iidList_succ, iidList_zero]
      simp only [PMF.bind_bind, pmf_map_pure, PMF.pure_bind]
    refine (hmain (Polynomial.C 1) A1).congr fun lam => ?_
    have h1_eval : ∀ μ : PMF (List Bool),
        ((PMF.iid μ (Polynomial.eval lam (Polynomial.C 1))).bind fun v =>
          A1.evalBit (encPair encUnary (encList encBits) (lam, List.ofFn v))) =
        μ.bind fun x => A.evalBit (encPair encUnary encBits (lam, x)) := fun μ => by
      rw [hiid1 (Polynomial.eval_C (a := 1) (x := lam)) μ
        (fun xs => A1.evalBit (encPair encUnary (encList encBits) (lam, xs)))]
      simp_rw [hA1]
    simp_rw [h1_eval, hd0_eval lam, hd1_eval lam, PMF.bind_bind]
  exact ⟨{
    d₀ := d0
    d₁ := d1
    ppt_d₀ := hd0_ppt
    ppt_d₁ := hd1_ppt
    statFar := hstatFar
    compInd := hcompInd }⟩

/-- **Theorem `thm:CQC_OWF_QCCC_PKE`** (`implication.tex:217-219`): assuming `NP ⊈ i.o.BQP` and
the existence of $(\CC, \QQ, \CC)$-iO for classical circuits, both post-quantum one-way functions
(`QuantumOWF`) and IND-CPA secure QCCC public-key encryption (`QCCCPKE`) exist. -/
theorem thm_CQC_OWF_QCCC_PKE {O : ClassicalEncObf .C .Q} (hO : O.IsIO)
    (hNP : ¬ ∀ L ∈ Cslib.Complexity.NP encBits, PromiseProblem.ofSet L ∈ ioBQP) :
    Nonempty QuantumOWF ∧ Nonempty QCCCPKE := by
  have hOWF : Nonempty QuantumOWF := lem_EFID_OWF.mpr (exists_efidPair_of_classicalObf_io hO hNP)
  exact ⟨hOWF, cor_QCCCPKE hO hOWF⟩

/-- **Theorem `thm:CCC_OWF_PKE`** (`implication.tex:284-291`): assuming `NP ⊈ i.o.BQP` and the
existence of $(\CC, \CC, \CC)$-iO for classical circuits, both post-quantum one-way functions
(`QuantumOWF`) and IND-CPA secure classical public-key encryption (`ClassicalPKE`) exist. -/
theorem thm_CCC_OWF_PKE {O : ClassicalEncObf .C .C} (hO : O.IsIO)
    (hNP : ¬ ∀ L ∈ Cslib.Complexity.NP encBits, PromiseProblem.ofSet L ∈ ioBQP) :
    Nonempty QuantumOWF ∧ Nonempty ClassicalPKE := by
  have hOWF : Nonempty QuantumOWF := lem_EFID_OWF.mpr (exists_efidPair_of_classicalObf_io hO hNP)
  exact ⟨hOWF, lem_PKE hO hOWF⟩

end Papers.arxiv_2506_19542
