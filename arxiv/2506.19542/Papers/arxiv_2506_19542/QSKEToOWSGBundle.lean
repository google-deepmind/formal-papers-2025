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

public import Papers.arxiv_2506_19542.QSKEToOWSGHelpers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Bind

/-!
# QSKE-to-OWSG Construction Bundle

This module constructs the `(KeyGen, StateGen, Ver)` bundle with correctness for reducing
multi-copy `MixedOWSG` one-wayness to adaptive `QSKE` IND-CPA security (`TQC:MorYam24`,
`cor:QQQ_OWSG_EFI`).

## Main definitions

* `Papers.arxiv_2506_19542.qskeOutW`, `Papers.arxiv_2506_19542.qskeStateOfCt`: padded
  ciphertext-plus-metadata quantum state encoding.
* `Papers.arxiv_2506_19542.QSKEOWSGBundle`: bundled `KeyGen`, `StateGen`, `Ver`, bounds, and
  correctness proof for a `QSKE` scheme.

## Main results

* `Papers.arxiv_2506_19542.exists_qskeOWSGBundle`: builds `QSKEOWSGBundle S` for any `QSKE`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped Kronecker NNReal ComplexOrder

private theorem unframe_encPair_encUnary (a : ℕ) (b : List Bool) :
    unframe (encPair encUnary encBits (a, b)) = encUnary a :=
  unframe_frame_append _ _

private theorem dropFrame_encPair_encUnary (a : ℕ) (b : List Bool) :
    dropFrame (encPair encUnary encBits (a, b)) = b :=
  dropFrame_frame_append _ _

private theorem unframe_length_le (w : List Bool) : (unframe w).length ≤ w.length := by
  induction w using unframe.induct with
  | case1 b v ih => simp [unframe]; omega
  | case2 => simp [unframe]

private theorem dropFrame_length_le (w : List Bool) : (dropFrame w).length ≤ w.length := by
  induction w using dropFrame.induct with
  | case1 b v ih => simp [dropFrame]; omega
  | case2 v => simp [dropFrame]
  | case3 => simp [dropFrame]

/-- Output qubit width `Q_cap n + (2 * (2 * n + 1 + Q_cap n) + 1)` of `QSKEOWSGBundle.stateGen`. -/
@[expose] def qskeOutW (Q_cap : ℕ → ℕ) (n : ℕ) : ℕ :=
  Q_cap n + (2 * (2 * n + 1 + Q_cap n) + 1)

/-- Explicit formula for `qskeOutW`. -/
theorem qskeOutW_eq (Q_cap : ℕ → ℕ) (n : ℕ) :
    qskeOutW Q_cap n = Q_cap n + (2 * (2 * n + 1 + Q_cap n) + 1) := rfl

/-- Encode a `q_ct`-qubit ciphertext `ct` alongside classical metadata `(m, q_ct)` into a
fixed-width `qskeOutW Q_cap n`-qubit state. -/
@[expose] noncomputable def qskeStateOfCt (Q_cap : ℕ → ℕ) (n : ℕ) (m : List Bool) {q_ct : ℕ}
    (hq : q_ct ≤ Q_cap n) (hm : m.length ≤ n) (ct : QuantumState q_ct) :
    QuantumState (qskeOutW Q_cap n) :=
  let suf := BitString.padWord (2 * n + 1 + Q_cap n) (encPair encBits encUnary (m, q_ct))
  have hsuf : suf.length = 2 * (2 * n + 1 + Q_cap n) + 1 :=
    BitString.length_padWord (by
      rw [length_encPair, encBits_apply, encUnary_apply, List.length_replicate]; dsimp only; omega)
  (ct.embedPrefix hq).tensor ((QuantumState.ofBits suf).cast hsuf)

/-- Bundles `KeyGen`, `StateGen`, `Ver`, polynomial bounds, and correctness for constructing a
`MixedOWSG` from a `QSKE` scheme `S`. -/
structure QSKEOWSGBundle (S : QSKE) where
  /-- Upper bound on raw secret-key length. -/
  L_sk : ℕ → ℕ
  /-- `L_sk` is computable in polynomial time. -/
  polyTime_L_sk : ComputableInPolyTime L_sk encUnary encUnary
  /-- `L_sk` is monotone. -/
  mono_L_sk : Monotone L_sk
  /-- Every supported secret key has length at most `L_sk lam`. -/
  sk_bound : ∀ lam sk, sk ∈ (S.gen.eval (encUnary lam)).support → sk.length ≤ L_sk lam
  /-- Upper bound on ciphertext qubit width. -/
  Q_cap : ℕ → ℕ
  /-- `Q_cap` is computable in polynomial time. -/
  polyTime_Q_cap : ComputableInPolyTime Q_cap encUnary encUnary
  /-- `Q_cap` is monotone. -/
  mono_Q_cap : Monotone Q_cap
  /-- Ciphertext width bound for all framed `(1^λ, k)` inputs and length-`λ` messages. -/
  enc_out_le : ∀ x m : List Bool, m.length = (unframe x).length →
    S.enc.outWidth (encPair encBits encBits (unframe (dropFrame x), m)).length ≤ Q_cap x.length
  /-- Padded key generator `KeyGen`. -/
  keyGen : ClassicalQPT
  /-- Exact evaluation law of `keyGen`. -/
  eval_keyGen : ∀ lam, keyGen.eval (encUnary lam) =
    (S.gen.eval (encUnary lam)).map (BitString.padWord (L_sk lam))
  /-- Quantum state generator `StateGen`. -/
  stateGen : QuantumOutputQPT
  /-- Output width of `stateGen` equals `qskeOutW Q_cap`. -/
  outWidth_stateGen : ∀ n, stateGen.outWidth n = qskeOutW Q_cap n
  /-- Exact evaluation law of `stateGen`. -/
  eval_stateGen : ∀ lam k,
    let x := encPair encUnary encBits (lam, k)
    (stateGen.eval x).map (QuantumState.cast (outWidth_stateGen x.length)) =
      (BitString.uniformList lam).bind fun m =>
        (S.enc.eval (encPair encBits encBits (unframe k, m))).map fun ct =>
          if hm : m.length = lam then
            qskeStateOfCt Q_cap x.length m
              (by
                have h1 := enc_out_le x m
                  (by rw [unframe_encPair_encUnary, encUnary_apply,
                    List.length_replicate]; exact hm)
                rwa [dropFrame_encPair_encUnary] at h1)
              (by
                rw [hm, length_encPair, encUnary_apply, List.length_replicate]; dsimp only; omega)
              ct
          else QuantumState.zero (qskeOutW Q_cap x.length)
  /-- Verification algorithm `Ver`. -/
  ver : QuantumInputQPT
  /-- Exact evaluation law of `ver` on encoded ciphertext states. -/
  evalBit_ver : ∀ lam k' m {q_ct : ℕ}
    (hq : q_ct ≤ Q_cap (2 * lam + 1 + (2 * L_sk lam + 1)))
    (hm : m.length ≤ 2 * lam + 1 + (2 * L_sk lam + 1)) (ct : QuantumState q_ct),
    ver.evalBit (encPair encUnary encBits (lam, k'))
      (qskeStateOfCt Q_cap (2 * lam + 1 + (2 * L_sk lam + 1)) m hq hm ct) =
      (S.dec.eval (unframe k') ct).map fun m' => decide (m' = m)
  /-- Correctness of the constructed `MixedOWSG`. -/
  correct : Negligible fun lam =>
    (((keyGen.eval (encUnary lam)).bind fun k =>
      (stateGen.eval (encPair encUnary encBits (lam, k))).bind fun ϕ =>
        (ver.evalBit (encPair encUnary encBits (lam, k)) ϕ).map not) true).toNNReal

/-- Build `QSKEOWSGBundle S` for any `QSKE` scheme `S`. -/
theorem exists_qskeOWSGBundle (S : QSKE) : Nonempty (QSKEOWSGBundle S) := by
  obtain ⟨cg, dg, hlenG⟩ := S.gen.exists_output_length_bound
  obtain ⟨co, do_, hpbO⟩ := exists_poly_bound S.enc.polyTime_outWidth
  obtain ⟨cwe, dwe, hpbWe⟩ := exists_poly_bound S.enc.polyTime_width
  obtain ⟨cwd, dwd, hpbWd⟩ := exists_poly_bound S.dec.polyTime_width
  let L_sk (n : ℕ) : ℕ := cg * (n + 1) ^ dg
  let n_in (lam : ℕ) : ℕ := 2 * lam + 1 + (2 * L_sk lam + 1)
  let Q_cap (n : ℕ) : ℕ := co * (3 * n + 2) ^ do_
  let W_enc (n : ℕ) : ℕ := cwe * (3 * n + 2) ^ dwe
  let P_len (n : ℕ) : ℕ := 2 * n + 1 + Q_cap n
  let S_len (n : ℕ) : ℕ := 2 * P_len n + 1
  let outW (n : ℕ) : ℕ := qskeOutW Q_cap n
  let W_sg (n : ℕ) : ℕ := outW n + W_enc n
  have hL_sk_pt : ComputableInPolyTime L_sk encUnary encUnary :=
    (ComputableInPolyTime.const cg).unary_mul'
      ((ComputableInPolyTime.unary_pow dg).comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)))
  have hn_in_pt : ComputableInPolyTime n_in encUnary encUnary := by
    have hn := ComputableInPolyTime.id' (encIn := encUnary)
    exact (((ComputableInPolyTime.const 2).unary_mul' hn).unary_add' (.const 1)).unary_add'
      (((ComputableInPolyTime.const 2).unary_mul' hL_sk_pt).unary_add' (.const 1))
  have hQ_cap_pt : ComputableInPolyTime Q_cap encUnary encUnary :=
    (ComputableInPolyTime.const co).unary_mul'
      ((ComputableInPolyTime.unary_pow do_).comp
        (((ComputableInPolyTime.const 3).unary_mul'
          (ComputableInPolyTime.id' (encIn := encUnary))).unary_add' (.const 2)))
  have hW_enc_pt : ComputableInPolyTime W_enc encUnary encUnary :=
    (ComputableInPolyTime.const cwe).unary_mul'
      ((ComputableInPolyTime.unary_pow dwe).comp
        (((ComputableInPolyTime.const 3).unary_mul'
          (ComputableInPolyTime.id' (encIn := encUnary))).unary_add' (.const 2)))
  have hP_len_pt : ComputableInPolyTime P_len encUnary encUnary :=
    (((ComputableInPolyTime.const 2).unary_mul'
      (ComputableInPolyTime.id' (encIn := encUnary))).unary_add' (.const 1)).unary_add' hQ_cap_pt
  have hS_len_pt : ComputableInPolyTime S_len encUnary encUnary :=
    ((ComputableInPolyTime.const 2).unary_mul' hP_len_pt).unary_add' (.const 1)
  have houtW_pt : ComputableInPolyTime outW encUnary encUnary := hQ_cap_pt.unary_add' hS_len_pt
  have hW_sg_pt : ComputableInPolyTime W_sg encUnary encUnary := houtW_pt.unary_add' hW_enc_pt
  have hQ_cap_mono : Monotone Q_cap := fun a b hab =>
    Nat.mul_le_mul_left co (Nat.pow_le_pow_left (by omega) do_)
  have hL_sk_mono : Monotone L_sk := fun a b hab =>
    Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) dg)
  have hsk_bound (lam : ℕ) (sk : List Bool) (hsk : sk ∈ (S.gen.eval (encUnary lam)).support) :
      sk.length ≤ L_sk lam := by
    simpa [encUnary_apply, L_sk] using hlenG (encUnary lam) sk hsk
  have hnin_eq (lam : ℕ) (sk : List Bool) (hsk : sk.length ≤ L_sk lam) :
      (encPair encUnary encBits (lam, BitString.padWord (L_sk lam) sk)).length = n_in lam := by
    rw [length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
      BitString.length_padWord hsk]
  have henc_out_le (x m : List Bool) (hm : m.length = (unframe x).length) :
      S.enc.outWidth (encPair encBits encBits (unframe (dropFrame x), m)).length ≤
        Q_cap x.length := by
    have h1 := hpbO (encPair encBits encBits (unframe (dropFrame x), m)).length
    rw [encUnary_apply, List.length_replicate] at h1
    have hlam : (unframe x).length ≤ x.length := unframe_length_le x
    have hsk : (unframe (dropFrame x)).length ≤ x.length :=
      le_trans (unframe_length_le _) (dropFrame_length_le _)
    have harg : (encPair encBits encBits (unframe (dropFrame x), m)).length + 1 ≤
        3 * x.length + 2 := by
      rw [length_encPair, encBits_apply, encBits_apply]; dsimp only; rw [hm]; omega
    exact le_trans h1 (Nat.mul_le_mul_left co (Nat.pow_le_pow_left harg do_))
  have henc_w_le (x m : List Bool) (hm : m.length = (unframe x).length) :
      S.enc.width (encPair encBits encBits (unframe (dropFrame x), m)).length ≤ W_enc x.length := by
    have h1 := hpbWe (encPair encBits encBits (unframe (dropFrame x), m)).length
    rw [encUnary_apply, List.length_replicate] at h1
    have hlam : (unframe x).length ≤ x.length := unframe_length_le x
    have hsk : (unframe (dropFrame x)).length ≤ x.length :=
      le_trans (unframe_length_le _) (dropFrame_length_le _)
    have harg : (encPair encBits encBits (unframe (dropFrame x), m)).length + 1 ≤
        3 * x.length + 2 := by
      rw [length_encPair, encBits_apply, encBits_apply]; dsimp only; rw [hm]; omega
    exact le_trans h1 (Nat.mul_le_mul_left cwe (Nat.pow_le_pow_left harg dwe))
  -- 1. KeyGen: pad `sk ← S.gen(1^λ)` to fixed length `2 * L_sk lam + 1`.
  let padKeyFn (p : List Bool × List Bool) : List Bool := BitString.padWord (L_sk p.1.length) p.2
  have hpadKey_pt : ComputableInPolyTime padKeyFn (encPair encBits encBits) encBits :=
    ComputableInPolyTime.bitsPadWord
      (hL_sk_pt.comp (ComputableInPolyTime.length_bits.comp
        (ComputableInPolyTime.fst encBits encBits)))
      (ComputableInPolyTime.snd encBits encBits)
  let keyGen : ClassicalQPT := S.gen.postprocessWithInput padKeyFn hpadKey_pt
  have heval_keyGen (lam : ℕ) :
      keyGen.eval (encUnary lam) = (S.gen.eval (encUnary lam)).map (BitString.padWord (L_sk lam)) :=
    by
    rw [ClassicalQPT.eval_postprocessWithInput]
    congr 1; funext sk; simp [padKeyFn, encUnary_apply]
  -- 2. StateGen: encrypt `m ← {0,1}^λ` on scratch space, swap into `[0, q_ct)`, write `|suf⟩`.
  let sgProg (x : List Bool) : WordOracleComp DeviceOp Unit := do
    let lam := (unframe x).length
    let sk := unframe (dropFrame x)
    let m ← ProbOracleComp.sample (BitString.sampleList lam)
    let inp := encPair encBits encBits (sk, m)
    let w_e := S.enc.width inp.length
    let q_ct := S.enc.outWidth inp.length
    _ ← shiftProgram (outW x.length) w_e (S.enc.program inp)
    swapBlock 0 (outW x.length) q_ct
    let suf := BitString.padWord (P_len x.length) (encPair encBits encUnary (m, q_ct))
    prepareBitsAt (Q_cap x.length) suf
  have hsg_pt : IsOraclePPTOn (Operation := DeviceOp) encBits encUnit sgProg := by
    have hlam : ComputableInPolyTime (fun x : List Bool => (unframe x).length) encBits encUnary :=
      ComputableInPolyTime.length_bits.comp ComputableInPolyTime.unframe
    have hs1 : IsOraclePPTOn (Operation := DeviceOp) encBits encBits
        (fun x => ProbOracleComp.sample (BitString.sampleList (unframe x).length)) :=
      hlam.sampleList.isOraclePPTOn
    let e1 := encPair encBits encBits
    let e2 := encPair e1 encUnit
    let e3 := encPair e2 encUnit
    have hx1 := ComputableInPolyTime.fst encBits encBits
    have hm1 := ComputableInPolyTime.snd encBits encBits
    have hsk1 : ComputableInPolyTime (fun p : List Bool × List Bool => unframe (dropFrame p.1))
        e1 encBits :=
      ComputableInPolyTime.unframe.comp (ComputableInPolyTime.dropFrame.comp hx1)
    have hinp1 : ComputableInPolyTime
        (fun p : List Bool × List Bool => encPair encBits encBits (unframe (dropFrame p.1), p.2))
        e1 encBits := ComputableInPolyTime.encoding_comp (hsk1.prod hm1)
    have hwe1 := S.enc.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp1)
    have hqct1 := S.enc.polyTime_outWidth.comp (ComputableInPolyTime.length_bits.comp hinp1)
    have hout1 := houtW_pt.comp (ComputableInPolyTime.length_bits.comp hx1)
    have hs2 : IsOraclePPTOn (Operation := DeviceOp) e1 encUnit
        (fun p => shiftProgram (outW p.1.length)
          (S.enc.width (encPair encBits encBits (unframe (dropFrame p.1), p.2)).length)
          (S.enc.program (encPair encBits encBits (unframe (dropFrame p.1), p.2)))) :=
      isOraclePPTOn_shiftProgram S.enc.oraclePPT hinp1 hout1 hwe1
    have hp2 := ComputableInPolyTime.fst e1 encUnit
    have hs3 : IsOraclePPTOn (Operation := DeviceOp) e2 encUnit
        (fun q => swapBlock 0 (outW q.1.1.length)
          (S.enc.outWidth (encPair encBits encBits (unframe (dropFrame q.1.1), q.1.2)).length)) :=
      isOraclePPTOn_swapBlock (.const 0) (hout1.comp hp2) (hqct1.comp hp2)
    have hp3 := hp2.comp (ComputableInPolyTime.fst e2 encUnit)
    have hs4 : IsOraclePPTOn (Operation := DeviceOp) e3 encUnit
        (fun r => prepareBitsAt (Q_cap r.1.1.1.length)
          (BitString.padWord (P_len r.1.1.1.length)
            (encPair encBits encUnary (r.1.1.2,
              S.enc.outWidth (encPair encBits encBits
                (unframe (dropFrame r.1.1.1), r.1.1.2)).length)))) :=
      isOraclePPTOn_prepareBitsAt
        (hQ_cap_pt.comp (ComputableInPolyTime.length_bits.comp (hx1.comp hp3)))
        (ComputableInPolyTime.bitsPadWord
          (hP_len_pt.comp (ComputableInPolyTime.length_bits.comp (hx1.comp hp3)))
          (ComputableInPolyTime.encoding_comp ((hm1.comp hp3).prod (hqct1.comp hp3))))
    exact hs1.bind_with (hs2.bind_with (hs3.bind_with hs4))
  let stateGen : QuantumOutputQPT :=
    { width := W_sg
      outWidth := outW
      program := sgProg
      polyTime_width := hW_sg_pt
      polyTime_outWidth := houtW_pt
      outWidth_le := fun n => Nat.le_add_right (outW n) (W_enc n)
      oraclePPT := hsg_pt }
  let stateOfCt (n : ℕ) (m : List Bool) {q_ct : ℕ} (hq : q_ct ≤ Q_cap n) (hm : m.length ≤ n)
      (ct : QuantumState q_ct) : QuantumState (qskeOutW Q_cap n) :=
    qskeStateOfCt Q_cap n m hq hm ct
  have heval_stateGen (lam : ℕ) (k : List Bool) :
      let x := encPair encUnary encBits (lam, k)
      stateGen.eval x =
        (BitString.uniformList lam).bind fun m =>
          (S.enc.eval (encPair encBits encBits (unframe k, m))).map fun ct =>
            if hm : m.length = lam then
              stateOfCt x.length m
                (by
                  have h1 := henc_out_le x m
                    (by rw [unframe_encPair_encUnary, encUnary_apply,
                      List.length_replicate]; exact hm)
                  rwa [dropFrame_encPair_encUnary] at h1)
                (by
                  rw [hm, length_encPair, encUnary_apply, List.length_replicate]
                  dsimp only; omega) ct
            else QuantumState.zero (outW x.length) := by
    intro x
    rw [QuantumOutputQPT.eval_eq]
    dsimp only [stateGen, sgProg]
    have hlam_x : (unframe x).length = lam := by
      rw [unframe_encPair_encUnary, encUnary_apply, List.length_replicate]
    have hsk_x : unframe (dropFrame x) = unframe k := by rw [dropFrame_encPair_encUnary]
    conv_lhs => rw [hlam_x, hsk_x]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      BitString.eval_sampleList, PMF.bind_map, PMF.map_bind]
    refine pmf_bind_congr_support _ _ _ fun m hm_supp => ?_
    have hm : m.length = lam := by
      rw [BitString.uniformList, PMF.mem_support_map_iff] at hm_supp
      obtain ⟨v, -, rfl⟩ := hm_supp; exact List.length_ofFn
    have hif_eq (ct : QuantumState (S.enc.outWidth (encPair encBits encBits (unframe k,
      m)).length)) :
        (if hm' : m.length = lam then
          stateOfCt x.length m
            (by
              have h1 := henc_out_le x m
                (by rw [unframe_encPair_encUnary, encUnary_apply,
                  List.length_replicate]; exact hm')
              rwa [dropFrame_encPair_encUnary] at h1)
            (by
              rw [hm', length_encPair, encUnary_apply, List.length_replicate]
              dsimp only; omega) ct
        else QuantumState.zero (outW x.length)) =
        stateOfCt x.length m
          (by
            have h1 := henc_out_le x m
              (by rw [unframe_encPair_encUnary, encUnary_apply,
                List.length_replicate]; exact hm)
            rwa [dropFrame_encPair_encUnary] at h1)
          (by
            rw [hm, length_encPair, encUnary_apply, List.length_replicate]
            dsimp only; omega) ct := dite_eq_left hm
    simp_rw [hif_eq]
    dsimp only [Function.comp_apply]
    set inp := encPair encBits encBits (unframe k, m)
    have hwe : S.enc.width inp.length ≤ W_enc x.length := by
      have h1 := henc_w_le x m (by rw [hlam_x]; exact hm)
      rwa [dropFrame_encPair_encUnary] at h1
    have hqcap : S.enc.outWidth inp.length ≤ Q_cap x.length := by
      have h1 := henc_out_le x m (by rw [hlam_x]; exact hm)
      rwa [dropFrame_encPair_encUnary] at h1
    have hfit : outW x.length + S.enc.width inp.length ≤ W_sg x.length := by dsimp [W_sg]; omega
    rw [ProbOracleComp.runWith_bind, ← productDevice_zero hfit,
      runWith_shiftProgram_product hfit, PMF.bind_map, PMF.map_bind, QuantumOutputQPT.eval_eq,
      PMF.map_comp]
    congr 1; funext p
    dsimp only [Function.comp_apply]
    have hsw1 : 0 + S.enc.outWidth inp.length ≤ W_sg x.length := by
      dsimp [W_sg, outW, qskeOutW]; omega
    have hsw2 : outW x.length + S.enc.outWidth inp.length ≤ W_sg x.length := by
      have := S.enc.outWidth_le inp.length; dsimp [W_sg]; omega
    have hdisj : 0 + S.enc.outWidth inp.length ≤ outW x.length ∨
        outW x.length + S.enc.outWidth inp.length ≤ 0 := Or.inl (by dsimp [outW, qskeOutW]; omega)
    set suf := BitString.padWord (P_len x.length)
      (encPair encBits encUnary (m, S.enc.outWidth inp.length))
    have hsuf : suf.length = S_len x.length :=
      BitString.length_padWord (by
        rw [length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
        have hxlen : lam ≤ x.length := by simp [x, encUnary_apply]; omega
        dsimp [P_len]; omega)
    have hprep : Q_cap x.length + suf.length ≤ W_sg x.length := by
      rw [hsuf]; dsimp [W_sg, outW, qskeOutW, S_len, P_len]; omega
    rw [ProbOracleComp.runWith_bind, runWith_swapBlock 0 (outW x.length) _ hsw1 hsw2 hdisj,
      PMF.pure_bind, runWith_prepareBitsAt (Q_cap x.length) suf hprep, pmf_map_pure]
    congr 1
    exact traceSuffix_swap_xor_stateGen hqcap (S.enc.outWidth_le inp.length) hwe suf hsuf p.2
  -- 3. Ver: measure `[Q0, Q0 + S0)`, decode `(m, q_ct)`, uncompute `suf`, run `S.dec(sk', ct)`.
  let W_ver (n q : ℕ) : ℕ := max q (cwd * (2 * n + 1 + q + 1) ^ dwd)
  have hW_ver_pt : ComputableInPolyTime (fun p : ℕ × ℕ => W_ver p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have hn := ComputableInPolyTime.fst encUnary encUnary
    have hq := ComputableInPolyTime.snd encUnary encUnary
    have harg := ((((ComputableInPolyTime.const 2).unary_mul' hn).unary_add'
      (.const 1)).unary_add' hq).unary_add' (.const 1)
    exact ComputableInPolyTime.unary_max.comp
      (hq.prod ((ComputableInPolyTime.const cwd).unary_mul'
        ((ComputableInPolyTime.unary_pow dwd).comp harg)))
  let verProg (p : List Bool × ℕ) : WordOracleComp DeviceOp (List Bool) :=
    let lam := (unframe p.1).length
    let sk' := unframe (dropFrame p.1)
    let n0 := n_in lam
    let Q0 := Q_cap n0
    let S0 := S_len n0
    if p.2 == Q0 + S0 then do
      let suf ← measureRange Q0 S0
      let mc := unframe suf
      let m := unframe mc
      let q_ct := (dropFrame mc).length
      if decide (q_ct ≤ Q0) = true then do
        prepareBitsAt Q0 suf
        let m' ← shiftProgram 0 (S.dec.width sk'.length q_ct) (S.dec.program (sk', q_ct))
        pure [decide (m' = m)]
      else pure [false]
    else pure [false]
  have hver_pt : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnary) encBits
      verProg := by
    let e0 := encPair encBits encUnary
    let e1 := encPair e0 encBits
    let e2 := encPair e1 encUnit
    let e3 := encPair e2 encBits
    have hx0 := ComputableInPolyTime.fst encBits encUnary
    have hq0 := ComputableInPolyTime.snd encBits encUnary
    have hlam0 := ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.unframe.comp hx0)
    have hsk0 := ComputableInPolyTime.unframe.comp (ComputableInPolyTime.dropFrame.comp hx0)
    have hn0 := hn_in_pt.comp hlam0
    have hQ0 := hQ_cap_pt.comp hn0
    have hS0 := hS_len_pt.comp hn0
    have hcond1 := ComputableInPolyTime.unary_beq hq0 (hQ0.unary_add' hS0)
    have hmeas := isOraclePPTOn_measureRange hQ0 hS0
    have hp1 := ComputableInPolyTime.fst e0 encBits
    have hsuf1 := ComputableInPolyTime.snd e0 encBits
    have hmc1 := ComputableInPolyTime.unframe.comp hsuf1
    have hm1 := ComputableInPolyTime.unframe.comp hmc1
    have hqct1 := ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.dropFrame.comp hmc1)
    have hcond2 : ComputableInPolyTime
        (fun r : (List Bool × ℕ) × List Bool =>
          decide ((dropFrame (unframe r.2)).length ≤ Q_cap (n_in (unframe r.1.1).length)))
        e1 encBool :=
      ComputableInPolyTime.unary_le.comp (hqct1.prod (hQ0.comp hp1))
    have hprep : IsOraclePPTOn (Operation := DeviceOp) e1 encUnit
        (fun r => prepareBitsAt (Q_cap (n_in (unframe r.1.1).length)) r.2) :=
      isOraclePPTOn_prepareBitsAt (hQ0.comp hp1) hsuf1
    have hr2 := ComputableInPolyTime.fst e1 encUnit
    have hsk2 := hsk0.comp (hp1.comp hr2)
    have hqct2 := hqct1.comp hr2
    have hdec := isOraclePPTOn_shiftProgram S.dec.oraclePPT (hsk2.prod hqct2) (.const 0)
      (S.dec.polyTime_width.comp ((ComputableInPolyTime.length_bits.comp hsk2).prod hqct2))
    have hres : IsOraclePPTOn (Operation := DeviceOp) e3 encBits
        (fun u => pure [decide (u.2 = unframe (unframe u.1.1.2))]) := by
      have hm' := ComputableInPolyTime.snd e2 encBits
      have hm_u := hm1.comp (hr2.comp (ComputableInPolyTime.fst e2 encBits))
      have hbeq : ComputableInPolyTime
          (fun u : (((List Bool × ℕ) × List Bool) × Unit) × List Bool =>
            decide (u.2 = unframe (unframe u.1.1.2))) e3 encBool :=
        (ComputableInPolyTime.beq hm' hm_u).of_enc_eq fun _ => by
          apply congrArg encBool; apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq]; exact decide_eq_true_iff
      have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
      exact (hsing.comp hbeq).isOraclePPTOn
    let verDec (r : (List Bool × ℕ) × List Bool) (_ : Unit) :
        WordOracleComp DeviceOp (List Bool) :=
      (shiftProgram 0
        (S.dec.width (unframe (dropFrame r.1.1)).length (dropFrame (unframe r.2)).length)
        (S.dec.program (unframe (dropFrame r.1.1), (dropFrame (unframe r.2)).length))).bind
        fun m' => pure [decide (m' = unframe (unframe r.2))]
    have hverDec_pt :
        IsOraclePPTOn (Operation := DeviceOp) e2 encBits (fun u => verDec u.1 u.2) :=
      hdec.bind_with hres
    let verInner (p : List Bool × ℕ) (suf : List Bool) : WordOracleComp DeviceOp (List Bool) :=
      if decide ((dropFrame (unframe suf)).length ≤ Q_cap (n_in (unframe p.1).length)) = true
      then (prepareBitsAt (Q_cap (n_in (unframe p.1).length)) suf).bind (verDec (p, suf))
      else pure [false]
    have hbranch2 :
        IsOraclePPTOn (Operation := DeviceOp) e1 encBits (fun r => verInner r.1 r.2) :=
      IsOraclePPTOn.cond hcond2
        (hprep.bind_with (second := verDec) hverDec_pt)
        (ComputableInPolyTime.const [false]).isOraclePPTOn
    exact (IsOraclePPTOn.cond hcond1
      (hmeas.bind_with (second := verInner) hbranch2)
      (ComputableInPolyTime.const [false]).isOraclePPTOn).congr fun p => by
      dsimp only [verProg, verInner, verDec, Function.comp_apply]
      intro _ _ _; rfl
  let ver : QuantumInputQPT :=
    { width := W_ver
      program := verProg
      polyTime_width := hW_ver_pt
      inWidth_le := fun _ _ => le_max_left _ _
      oraclePPT := hver_pt }
  have hevalBit_ver (lam : ℕ) (k' m : List Bool) {q_ct : ℕ}
      (hq : q_ct ≤ Q_cap (n_in lam)) (hm : m.length ≤ n_in lam) (ct : QuantumState q_ct) :
      ver.evalBit (encPair encUnary encBits (lam, k')) (stateOfCt (n_in lam) m hq hm ct) =
        (S.dec.eval (unframe k') ct).map fun m' => decide (m' = m) := by
    rw [QuantumInputQPT.evalBit_eq, QuantumInputQPT.eval_eq]
    dsimp only [ver, verProg]
    set x' := encPair encUnary encBits (lam, k')
    have hlam' : (unframe x').length = lam := by
      rw [unframe_encPair_encUnary, encUnary_apply, List.length_replicate]
    have hsk' : unframe (dropFrame x') = unframe k' := by rw [dropFrame_encPair_encUnary]
    rw [hlam', hsk']
    set n0 := n_in lam
    set Q0 := Q_cap n0
    set S0 := S_len n0
    set suf := BitString.padWord (P_len n0) (encPair encBits encUnary (m, q_ct))
    have hsuf : suf.length = S0 :=
      BitString.length_padWord (by
        rw [length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
        dsimp [P_len]; omega)
    have hq_eq : (qskeOutW Q_cap n0 == Q0 + S0) = true := beq_iff_eq.mpr rfl
    rw [ite_eq_left hq_eq]
    have hM_fit : Q0 + suf.length ≤ W_ver x'.length (qskeOutW Q_cap n0) := by
      rw [hsuf]; exact le_max_left _ _
    have hcast_dev :
        (stateOfCt n0 m hq hm ct).toDevice (le_max_left _ _) =
          ((ct.embedPrefix hq).tensor (QuantumState.ofBits suf)).toDevice hM_fit :=
      toDevice_tensor_cast_right hsuf hM_fit (le_max_left _ _) (ct.embedPrefix hq)
        (QuantumState.ofBits suf)
    have hmeas_eq :
        ProbOracleComp.runWith (qHandler (W_ver x'.length (qskeOutW Q_cap n0))) (measureRange Q0 S0)
          ((stateOfCt n0 m hq hm ct).toDevice (le_max_left _ _)) =
        PMF.pure (suf, ((ct.embedPrefix hq).tensor (QuantumState.ofBits suf)).toDevice hM_fit) := by
      rw [hcast_dev, ← hsuf]
      exact runWith_measureRange_tensor_ofBits (ct.embedPrefix hq) suf hM_fit
    rw [ProbOracleComp.runWith_bind, hmeas_eq, PMF.pure_bind]
    have hdec_suf : unframe suf = encPair encBits encUnary (m, q_ct) := unframe_padWord _ _
    have hdec_m : unframe (unframe suf) = m := by rw [hdec_suf]; exact unframe_frame_append _ _
    have hdec_q : (dropFrame (unframe suf)).length = q_ct := by
      rw [hdec_suf]
      change (dropFrame (frame m ++ encUnary q_ct)).length = q_ct
      rw [dropFrame_frame_append, encUnary_apply, List.length_replicate]
    simp only [hdec_m, hdec_q, hq, decide_true, ↓reduceIte]
    rw [ProbOracleComp.runWith_bind, runWith_prepareBitsAt Q0 suf hM_fit, PMF.pure_bind,
      xorRangeDevice_uncompute_suffix hq suf hM_fit ct]
    have hdec_w : S.dec.width (unframe k').length q_ct ≤ W_ver x'.length (qskeOutW Q_cap n0) := by
      have h1 := hpbWd ((unframe k').length, q_ct)
      rw [length_encPair, encUnary_apply, encUnary_apply, List.length_replicate,
        List.length_replicate] at h1
      dsimp only at h1
      have hsk_le : (unframe k').length ≤ x'.length := by
        have := unframe_length_le k'
        dsimp only [x']; rw [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
        dsimp only; omega
      have hq_le : q_ct ≤ qskeOutW Q_cap n0 := by dsimp [qskeOutW]; omega
      exact le_trans h1 (le_trans (Nat.mul_le_mul_left cwd (Nat.pow_le_pow_left (by omega) dwd))
        (le_max_right _ _))
    rw [ProbOracleComp.runWith_bind, PMF.map_bind, PMF.map_bind]
    simp only [ProbOracleComp.runWith_pure, pmf_map_pure, List.headD_cons]
    change (ProbOracleComp.runWith _ _ _).bind ((fun m' => PMF.pure (decide (m' = m))) ∘ Prod.fst) =
      _
    rw [← PMF.bind_map, runWith_shiftProgram_zero_quantumInput_eval S.dec (unframe k')
      (by omega) hdec_w ct]
    rfl
  -- 4. Correctness of the constructed `MixedOWSG`.
  have hcorrect : Negligible fun lam =>
      (((keyGen.eval (encUnary lam)).bind fun k =>
        (stateGen.eval (encPair encUnary encBits (lam, k))).bind fun ϕ =>
          (ver.evalBit (encPair encUnary encBits (lam, k)) ϕ).map not) true).toNNReal := by
    let err (lam : ℕ) (m : List Bool) : ℝ :=
      (((S.gen.eval (encUnary lam)).bind fun sk =>
        (S.enc.eval (encPair encBits encBits (sk, m))).bind fun ct =>
          (S.dec.eval sk ct).map fun m' => decide (m' ≠ m)) true).toReal
    obtain ⟨mMax, hmMax_len, hmMax_ge⟩ := exists_max_error_msg err
    have hmax_negl := S.correct mMax (by
      rw [polynomiallyBounded_iff_le]; exact ⟨1, 1, fun lam => by rw [hmMax_len lam]; simp⟩)
    intro deg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hmax_negl deg)
      (Filter.Eventually.of_forall fun _ => zero_le)
      (Filter.Eventually.of_forall fun lam => mul_le_mul_of_nonneg_left ?_ zero_le)
    dsimp only
    rw [heval_keyGen lam, PMF.bind_map]
    have hprob_eq :
        (((S.gen.eval (encUnary lam)).bind fun sk =>
          (stateGen.eval (encPair encUnary encBits (lam, BitString.padWord (L_sk lam) sk))).bind
            fun ϕ => (ver.evalBit (encPair encUnary encBits (lam, BitString.padWord (L_sk lam) sk))
              ϕ).map not)) =
        (BitString.uniformList lam).bind fun m =>
          (S.gen.eval (encUnary lam)).bind fun sk =>
            (S.enc.eval (encPair encBits encBits (sk, m))).bind fun ct =>
              (S.dec.eval sk ct).map fun m' => decide (m' ≠ m) := by
      have h1 :
          ((S.gen.eval (encUnary lam)).bind fun sk =>
            (stateGen.eval (encPair encUnary encBits (lam, BitString.padWord (L_sk lam) sk))).bind
              fun ϕ => (ver.evalBit (encPair encUnary encBits
                (lam, BitString.padWord (L_sk lam) sk)) ϕ).map not) =
          (S.gen.eval (encUnary lam)).bind fun sk =>
            (BitString.uniformList lam).bind fun m =>
              (S.enc.eval (encPair encBits encBits (sk, m))).bind fun ct =>
                (S.dec.eval sk ct).map fun m' => decide (m' ≠ m) := by
        refine pmf_bind_congr_support _ _ _ fun sk hsk => ?_
        rw [heval_stateGen lam (BitString.padWord (L_sk lam) sk), PMF.bind_bind]
        refine pmf_bind_congr_support _ _ _ fun m hm_supp => ?_
        have hm : m.length = lam := by
          rw [BitString.uniformList, PMF.mem_support_map_iff] at hm_supp
          obtain ⟨v, -, rfl⟩ := hm_supp; exact List.length_ofFn
        rw [PMF.bind_map]
        have hup : unframe (BitString.padWord (L_sk lam) sk) = sk := unframe_padWord _ _
        have hlen_x : (encPair encUnary encBits (lam, BitString.padWord (L_sk lam) sk)).length =
            n_in lam := hnin_eq lam sk (hsk_bound lam sk hsk)
        let xP := encPair encUnary encBits (lam, BitString.padWord (L_sk lam) sk)
        have hmain (sk1 : List Bool) (hsk1 : sk1 = sk)
            (hq_fn : ∀ _hm' : m.length = lam,
              S.enc.outWidth (encPair encBits encBits (sk1, m)).length ≤ Q_cap xP.length) :
            (S.enc.eval (encPair encBits encBits (sk1, m))).bind
              (fun ct => (ver.evalBit xP
                (if hm' : m.length = lam then
                  stateOfCt xP.length m (hq_fn hm')
                    (by rw [hm', length_encPair, encUnary_apply, List.length_replicate];
                        dsimp only; omega) ct
                else QuantumState.zero (outW xP.length))).map not) =
            (S.enc.eval (encPair encBits encBits (sk, m))).bind fun ct =>
              (S.dec.eval sk ct).map fun m' => decide (m' ≠ m) := by
          subst hsk1
          refine pmf_bind_congr_support _ _ _ fun ct _ => ?_
          rw [dite_eq_left hm]
          have hst_eq :
              stateOfCt xP.length m (hq_fn hm)
                (by rw [hm, length_encPair, encUnary_apply, List.length_replicate];
                    dsimp only; omega) ct =
              (stateOfCt (n_in lam) m (by rw [← hlen_x]; exact hq_fn hm)
                (by dsimp [n_in]; omega) ct).cast (congrArg outW hlen_x.symm) := by
            generalize_proofs h1 h2 h3 h4
            revert h1 h2 h3 h4; rw [hlen_x]; intro h1 h2 h3 h4; rfl
          rw [hst_eq, QuantumInputQPT.evalBit_cast, hevalBit_ver, unframe_padWord, PMF.map_comp]
          rfl
        exact hmain (unframe (BitString.padWord (L_sk lam) sk)) hup (fun hm' => by
          have h1 := henc_out_le xP m
            (by rw [unframe_encPair_encUnary, encUnary_apply, List.length_replicate]; exact hm')
          rwa [dropFrame_encPair_encUnary] at h1)
      rw [h1, PMF.bind_comm]
    dsimp only [Function.comp_def]
    rw [hprob_eq, ← NNReal.coe_le_coe]
    have htoR : ∀ a : ENNReal, (a.toNNReal : ℝ) = a.toReal := fun _ => rfl
    rw [htoR, htoR]
    have hle_enn :
        (((BitString.uniformList lam).bind fun m =>
          (S.gen.eval (encUnary lam)).bind fun sk =>
            (S.enc.eval (encPair encBits encBits (sk, m))).bind fun ct =>
              (S.dec.eval sk ct).map fun m' => decide (m' ≠ m)) true) ≤
        ENNReal.ofReal (err lam (mMax lam)) := by
      rw [PMF.bind_apply]
      calc ∑' m, BitString.uniformList lam m * _
          ≤ ∑' m, BitString.uniformList lam m * ENNReal.ofReal (err lam (mMax lam)) := by
            refine tsum_le_tsum fun m => ?_
            by_cases hm_supp : m ∈ (BitString.uniformList lam).support
            · rw [BitString.uniformList, PMF.mem_support_map_iff] at hm_supp
              obtain ⟨v, -, rfl⟩ := hm_supp
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _)
                ENNReal.toReal_nonneg).mpr (hmMax_ge lam v)
            · simp [(PMF.apply_eq_zero_iff _ m).mpr hm_supp]
        _ = ENNReal.ofReal (err lam (mMax lam)) := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg hle_enn
  refine ⟨{ L_sk := L_sk
            polyTime_L_sk := hL_sk_pt
            mono_L_sk := hL_sk_mono
            sk_bound := hsk_bound
            Q_cap := Q_cap
            polyTime_Q_cap := hQ_cap_pt
            mono_Q_cap := hQ_cap_mono
            enc_out_le := henc_out_le
            keyGen := keyGen
            eval_keyGen := heval_keyGen
            stateGen := stateGen
            outWidth_stateGen := fun _ => rfl
            eval_stateGen := fun lam k => by
              intro x
              have h := heval_stateGen lam k
              have hcast : (QuantumState.cast (rfl : stateGen.outWidth x.length =
                  qskeOutW Q_cap x.length)) = id :=
                funext fun ρ => QuantumState.cast_rfl ρ
              rw [hcast, PMF.map_id]
              exact h
            ver := ver
            evalBit_ver := fun lam k' m {q_ct} hq hm ct => hevalBit_ver lam k' m hq hm ct
            correct := hcorrect }⟩

end Papers.arxiv_2506_19542
