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

public import Papers.arxiv_2506_19542.EncryptionMultiBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# QEFID Pairs and EV-OWPuzz from QCCC SKE and QCCC PKE

This module derives `QEFIDPair` and `EVOWPuzz` (and hence `OWPuzz` and `EFIPair`) from the
multi-bit IND-CPA security of `QCCCSKE` and `QCCCPKE` established in
`Papers.arxiv_2506_19542.EncryptionMultiBit`:

## Main results

* `QCCCSKE.exists_qefidPair`, `QCCCSKE.exists_evowPuzz`: `QEFIDPair` and `EVOWPuzz` from
  `QCCCSKE`.
* `QCCCPKE.exists_qefidPair`, `QCCCPKE.exists_evowPuzz`: `QEFIDPair` and `EVOWPuzz` from
  `QCCCPKE`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped NNReal ComplexOrder

/-! ### Unified `QEFIDPair` and `EVOWPuzz` Constructions from Multi-Bit IND-CPA -/

/-- Helper: constructing a `ClassicalQPT` sampler that draws `ks ← gen(1^λ)`, `m ← {0,1}^{K λ}`,
encrypts `m` (if `real = true`) or `0^{K λ}` (if `real = false`) under `ek ks`, and outputs
`encPair encBits (encList encBits) (m, cts)` (if `includeDk = false`) or
`encPair encBits (encPair encBits (encList encBits)) (dk ks, (m, cts))` (if `includeDk = true`). -/
private theorem exists_multiBitSamplerQPT (gen enc : ClassicalQPT)
    (ek dk : List Bool → List Bool)
    (hek_pt : ComputableInPolyTime ek encBits encBits)
    (hdk_pt : ComputableInPolyTime dk encBits encBits)
    (K : ℕ → ℕ) (hK_pt : ComputableInPolyTime K encUnary encUnary)
    (real includeDk : Bool) :
    ∃ Q : ClassicalQPT, ∀ lam : ℕ,
      Q.eval (encUnary lam) =
        (gen.eval (encUnary lam)).bind fun ks =>
          (BitString.uniformList (K lam)).bind fun m =>
            (encBitList enc (ek ks) (if real then m else List.replicate (K lam) false)).map
              fun cts =>
                if includeDk then
                  encPair encBits (encPair encBits (encList encBits)) (dk ks, (m, cts))
                else
                  encPair encBits (encList encBits) (m, cts) := by
  obtain ⟨Qenc, hQenc⟩ := exists_encBitListQPT enc
  obtain ⟨cg, dg, hlenG⟩ := gen.exists_output_length_bound
  obtain ⟨cek, dek, hpbEk⟩ := exists_poly_bound (ComputableInPolyTime.length_bits.comp hek_pt)
  obtain ⟨cK, dK, hpbK⟩ := exists_poly_bound hK_pt
  obtain ⟨cw, dw, hpbW⟩ := exists_poly_bound Qenc.polyTime_width
  let ekBound (n : ℕ) : ℕ := cek * (cg * (n + 1) ^ dg + 1) ^ dek
  let W (n : ℕ) : ℕ := max (gen.width n) (cw * (2 * ekBound n + 1 + cK * (n + 1) ^ dK + 1) ^ dw)
  have hW_pt : ComputableInPolyTime W encUnary encUnary := by
    have hn := ComputableInPolyTime.id' (encIn := encUnary)
    have hgB := (ComputableInPolyTime.const cg).unary_mul'
      ((ComputableInPolyTime.unary_pow dg).comp (hn.unary_add' (.const 1)))
    have hekB := (ComputableInPolyTime.const cek).unary_mul'
      ((ComputableInPolyTime.unary_pow dek).comp (hgB.unary_add' (.const 1)))
    have hKB := (ComputableInPolyTime.const cK).unary_mul'
      ((ComputableInPolyTime.unary_pow dK).comp (hn.unary_add' (.const 1)))
    have harg :=
      ((((ComputableInPolyTime.const 2).unary_mul' hekB).unary_add' (.const 1)).unary_add'
        hKB).unary_add' (.const 1)
    exact ComputableInPolyTime.unary_max.comp
      (gen.polyTime_width.prod
        ((ComputableInPolyTime.const cw).unary_mul'
          ((ComputableInPolyTime.unary_pow dw).comp harg)))
  let prog (lam : ℕ) : WordOracleComp DeviceOp (List Bool) := do
    let ks ← shiftProgram 0 (gen.width (encUnary lam).length) (gen.program (encUnary lam))
    resetRange 0 (W (encUnary lam).length)
    let m ← ProbOracleComp.sample (BitString.sampleList (K lam))
    let plain := if real then m else List.replicate (K lam) false
    let inp := encPair encBits encBits (ek ks, plain)
    (fun ctsRaw =>
      if includeDk then encPair encBits (encPair encBits encBits) (dk ks, (m, ctsRaw))
      else encPair encBits encBits (m, ctsRaw)) <$>
      shiftProgram 0 (Qenc.width inp.length) (Qenc.program inp)
  have hprog_pt : IsOraclePPTOn (Operation := DeviceOp) encUnary encBits prog := by
    have hlam := ComputableInPolyTime.id' (encIn := encUnary)
    have h1 : IsOraclePPTOn (Operation := DeviceOp) encUnary encBits
        (fun lam => shiftProgram 0 (gen.width (encUnary lam).length) (gen.program (encUnary lam)))
          :=
      isOraclePPTOn_shiftProgram gen.oraclePPT (ComputableInPolyTime.encoding_comp hlam) (.const 0)
        (gen.polyTime_width.comp (ComputableInPolyTime.length_bits.comp
          (ComputableInPolyTime.encoding_comp hlam)))
    have h2 : IsOraclePPTOn (Operation := DeviceOp) (encPair encUnary encBits) encUnit
        (fun p : ℕ × List Bool => resetRange 0 (W (encUnary p.1).length)) :=
      isOraclePPTOn_resetRange (.const 0)
        (hW_pt.comp (ComputableInPolyTime.length_bits.comp
          (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst encUnary encBits))))
    have h3 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair encUnary encBits) encUnit) encBits
        (fun q : (ℕ × List Bool) × Unit =>
          ProbOracleComp.sample (BitString.sampleList (K q.1.1))) :=
      ((hK_pt.comp ((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encUnit))).sampleList).isOraclePPTOn
    have h4 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair (encPair encUnary encBits) encUnit) encBits) encBits
        (fun r : ((ℕ × List Bool) × Unit) × List Bool =>
          let plain := if real then r.2 else List.replicate (K r.1.1.1) false
          let inp := encPair encBits encBits (ek r.1.1.2, plain)
          (fun ctsRaw =>
            if includeDk then encPair encBits (encPair encBits encBits) (dk r.1.1.2, (r.2, ctsRaw))
            else encPair encBits encBits (r.2, ctsRaw)) <$>
            shiftProgram 0 (Qenc.width inp.length) (Qenc.program inp)) := by
      have hr1 := ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encUnit) encBits
      have hm := ComputableInPolyTime.snd (encPair (encPair encUnary encBits) encUnit) encBits
      have hp := (ComputableInPolyTime.fst (encPair encUnary encBits) encUnit).comp hr1
      have hlam' := (ComputableInPolyTime.fst encUnary encBits).comp hp
      have hks := (ComputableInPolyTime.snd encUnary encBits).comp hp
      have hplain : ComputableInPolyTime
          (fun r : ((ℕ × List Bool) × Unit) × List Bool =>
            if real then r.2 else List.replicate (K r.1.1.1) false)
          (encPair (encPair (encPair encUnary encBits) encUnit) encBits) encBits := by
        cases real
        · exact (ComputableInPolyTime.bitsReplicate false).comp (hK_pt.comp hlam')
        · exact hm
      have hinp := ComputableInPolyTime.encoding_comp ((hek_pt.comp hks).prod hplain)
      have hsh := isOraclePPTOn_shiftProgram Qenc.oraclePPT hinp (.const 0)
        (Qenc.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp))
      have hpost : ComputableInPolyTime
          (fun q : (((ℕ × List Bool) × Unit) × List Bool) × List Bool =>
            if includeDk then
              encPair encBits (encPair encBits encBits) (dk q.1.1.1.2, (q.1.2, q.2))
            else encPair encBits encBits (q.1.2, q.2))
          (encPair (encPair (encPair (encPair encUnary encBits) encUnit) encBits) encBits)
          encBits := by
        have hq1 := ComputableInPolyTime.fst
          (encPair (encPair (encPair encUnary encBits) encUnit) encBits) encBits
        have hcts := ComputableInPolyTime.snd
          (encPair (encPair (encPair encUnary encBits) encUnit) encBits) encBits
        cases includeDk
        · exact ComputableInPolyTime.encoding_comp ((hm.comp hq1).prod hcts)
        · exact ComputableInPolyTime.encoding_comp
            ((hdk_pt.comp (hks.comp hq1)).prod
              (ComputableInPolyTime.encoding_comp ((hm.comp hq1).prod hcts)))
      exact hsh.map_with hpost
    exact h1.bind_with (h2.bind_with (h3.bind_with h4))
  obtain ⟨Q, hQ⟩ := exists_classicalQPT_ofOraclePPTOn W hW_pt prog hprog_pt
  refine ⟨Q, fun lam => ?_⟩
  have hlen_u : (encUnary lam).length = lam := by simp [encUnary_apply]
  rw [hQ lam]
  dsimp only [prog]
  rw [hlen_u, ProbOracleComp.runWith_bind]
  have hdw : 0 + gen.width lam ≤ W lam := by dsimp [W]; omega
  rw [← productDevice_zero hdw, runWith_shiftProgram_product hdw, PMF.map_bind, PMF.bind_map,
    ClassicalQPT.eval_eq, hlen_u, PMF.bind_map]
  refine pmf_bind_congr_support _ _ _ fun p hp => ?_
  have hks_mem : p.1 ∈ (gen.eval (encUnary lam)).support := by
    rw [ClassicalQPT.eval_eq, hlen_u, PMF.mem_support_map_iff]
    exact ⟨p, hp, rfl⟩
  have hks_len : p.1.length ≤ cg * (lam + 1) ^ dg := by
    have := hlenG (encUnary lam) p.1 hks_mem
    rwa [hlen_u] at this
  have hek_len : (ek p.1).length ≤ ekBound lam := by
    have h1 := hpbEk p.1
    simp only [encBits, Function.Embedding.coe_refl, id_eq] at h1
    exact le_trans h1 (Nat.mul_le_mul_left cek (Nat.pow_le_pow_left (by omega) dek))
  dsimp only [Function.comp_apply]
  rw [ProbOracleComp.runWith_bind, runWith_resetRange_eq_zeroDevice, PMF.pure_bind,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
    PMF.map_bind, PMF.bind_map]
  refine pmf_bind_congr_support _ _ _ fun m hm => ?_
  have hmlen : m.length = K lam := by
    rw [BitString.uniformList, PMF.mem_support_map_iff] at hm
    obtain ⟨v, -, rfl⟩ := hm; simp
  set plain := if real then m else List.replicate (K lam) false
  have hplain_len : plain.length = K lam := by cases real <;> simp [plain, hmlen]
  have hw_le : Qenc.width (encPair encBits encBits (ek p.1, plain)).length ≤ W lam := by
    have h1 := hpbW (encPair encBits encBits (ek p.1, plain)).length
    rw [encUnary_apply, List.length_replicate] at h1
    have hKb := hpbK lam
    rw [encUnary_apply, List.length_replicate] at hKb
    have hlen_le : (encPair encBits encBits (ek p.1, plain)).length + 1 ≤
        2 * ekBound lam + 1 + cK * (lam + 1) ^ dK + 1 := by
      simp only [length_encPair, encBits, Function.Embedding.coe_refl, id_eq]
      omega
    exact le_trans (le_trans h1 (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left hlen_le dw)))
      (le_max_right _ _)
  dsimp only [Function.comp_apply]
  rw [ProbOracleComp.runWith_map, PMF.map_comp]
  have hcomp_eq :
      (Prod.fst ∘ Prod.map (fun ctsRaw : List Bool =>
        if includeDk then encPair encBits (encPair encBits encBits) (dk p.1, (m, ctsRaw))
        else encPair encBits encBits (m, ctsRaw))
        (id : DeviceState (W lam) Unit Unit → _)) =
      (fun ctsRaw : List Bool =>
        if includeDk then encPair encBits (encPair encBits encBits) (dk p.1, (m, ctsRaw))
        else encPair encBits encBits (m, ctsRaw)) ∘ Prod.fst := rfl
  rw [hcomp_eq, ← PMF.map_comp, runWith_shiftProgram_zero_classical_eval Qenc _ hw_le,
    hQenc (ek p.1) plain, PMF.map_comp]
  cases includeDk <;> simp [encPair_apply, Function.comp_def]

/-- Helper: for any `PMF Bool`, `μ(false).toReal + μ(true).toReal = 1`. -/
private theorem pmf_bool_add_toReal (μ : PMF Bool) :
    (μ false).toReal + (μ true).toReal = 1 := by
  have h := μ.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2
  linarith

/-- Unified construction of a `QEFIDPair` from any key-generation/encryption/decryption triple
satisfying bit correctness and multi-bit IND-CPA security. -/
private theorem exists_qefidPair_of_multiBit (gen enc dec : ClassicalQPT)
    (ek dk : List Bool → List Bool)
    (hek_pt : ComputableInPolyTime ek encBits encBits)
    (hdk_pt : ComputableInPolyTime dk encBits encBits)
    (hcorr : ∀ b : Bool, Negligible fun lam =>
      (((gen.eval (encUnary lam)).bind fun ks =>
        (enc.eval (encPair encBits encBits (ek ks, [b]))).bind fun ct =>
          (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
            decide (m' ≠ [b])) true).toNNReal)
    (hmulti : ∀ K : ℕ → ℕ, ComputableInPolyTime K encUnary encUnary → (∀ lam, 2 ≤ K lam) →
      ∀ A : ClassicalQPT, Negligible fun lam =>
        Real.toNNReal
          |(((gen.eval (encUnary lam)).bind fun ks =>
              (BitString.uniformList (K lam)).bind fun m =>
                (encBitList enc (ek ks) m).bind fun cts =>
                  A.evalBit (encPair encUnary (encPair encBits (encList encBits))
                    (lam, (m, cts)))) true).toReal -
           (((gen.eval (encUnary lam)).bind fun ks =>
              (BitString.uniformList (K lam)).bind fun m =>
                (encBitList enc (ek ks) (List.replicate (K lam) false)).bind fun cts =>
                  A.evalBit (encPair encUnary (encPair encBits (encList encBits))
                    (lam, (m, cts)))) true).toReal|) :
    Nonempty QEFIDPair := by
  classical
  obtain ⟨cg, dg, hlenG⟩ := gen.exists_output_length_bound
  obtain ⟨cd, dd, hpbD⟩ := exists_poly_bound (ComputableInPolyTime.length_bits.comp hdk_pt)
  let Ldk (lam : ℕ) : ℕ := cd * (cg * (lam + 1) ^ dg + 1) ^ dd
  let K (lam : ℕ) : ℕ := Ldk lam + lam + 3
  have hK_pt : ComputableInPolyTime K encUnary encUnary := by
    have hn := ComputableInPolyTime.id' (encIn := encUnary)
    have hgB := (ComputableInPolyTime.const cg).unary_mul'
      ((ComputableInPolyTime.unary_pow dg).comp (hn.unary_add' (.const 1)))
    have hLdk := (ComputableInPolyTime.const cd).unary_mul'
      ((ComputableInPolyTime.unary_pow dd).comp (hgB.unary_add' (.const 1)))
    exact (hLdk.unary_add' hn).unary_add' (.const 3)
  have hK_ge : ∀ lam, 2 ≤ K lam := fun lam => by dsimp [K]; omega
  have hdk_bound (lam : ℕ) (ks : List Bool) (hks : ks ∈ (gen.eval (encUnary lam)).support) :
      (dk ks).length ≤ Ldk lam := by
    have h1 := hlenG (encUnary lam) ks hks
    simp only [encUnary_apply, List.length_replicate] at h1
    have h2 := hpbD ks
    simp only [encBits, Function.Embedding.coe_refl, id_eq] at h2
    exact le_trans h2 (Nat.mul_le_mul_left cd (Nat.pow_le_pow_left (by omega) dd))
  obtain ⟨D0, hD0⟩ := exists_multiBitSamplerQPT gen enc ek dk hek_pt hdk_pt K hK_pt true false
  obtain ⟨D1, hD1⟩ := exists_multiBitSamplerQPT gen enc ek dk hek_pt hdk_pt K hK_pt false false
  refine ⟨{ d₀ := D0, d₁ := D1, statFar := ?_, compInd := ?_ }⟩
  · -- Statistical distance `≥ 1/2` via unbounded key-search distinguisher `T`.
    have herr_sum : Negligible fun lam =>
        ((((gen.eval (encUnary lam)).bind fun ks =>
            (enc.eval (encPair encBits encBits (ek ks, [false]))).bind fun ct =>
              (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                decide (m' ≠ [false])) true).toNNReal +
         (((gen.eval (encUnary lam)).bind fun ks =>
            (enc.eval (encPair encBits encBits (ek ks, [true]))).bind fun ct =>
              (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                decide (m' ≠ [true])) true).toNNReal) * ((2 * K lam : ℕ) : ℝ≥0) :=
      ((hcorr false).add (hcorr true)).mul_polynomiallyBounded
        (((ComputableInPolyTime.const 2).unary_mul' hK_pt).polynomiallyBounded)
    have hev := herr_sum.eventually_le_inv_polynomial (p := fun _ => 4)
      (polynomiallyBounded_iff_le.mpr ⟨4, 0, fun _ => by simp⟩) (fun _ => by omega)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨Polynomial.C 1, N, fun lam hlam => ?_⟩
    let decL := Decoder.list Decoder.bits
    let T (w : List Bool) : Bool :=
      decide (∃ sk' ∈ bitStringsLe (Ldk lam),
        (1 / 2 : ℝ) < (decCheckList dec sk' (unframe w) (decL.decode (dropFrame w)) true).toReal)
    -- Under `D1`, `Pr[T = true] ≤ 1/4`.
    have hT1 : (((D1.eval (encUnary lam)).map T) true).toReal ≤ 1 / 4 := by
      rw [hD1 lam]
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_bind, PMF.map_comp]
      have hinner (ks : List Bool) :
          (((BitString.uniformList (K lam)).bind fun m =>
            (encBitList enc (ek ks) (List.replicate (K lam) false)).map fun cts =>
              T (encPair encBits (encList encBits) (m, cts))) true).toReal ≤ 1 / 4 := by
        have hswap :
            ((BitString.uniformList (K lam)).bind fun m =>
              (encBitList enc (ek ks) (List.replicate (K lam) false)).map fun cts =>
                T (encPair encBits (encList encBits) (m, cts))) =
            (encBitList enc (ek ks) (List.replicate (K lam) false)).bind fun cts =>
              (BitString.uniformList (K lam)).map fun m =>
                T (encPair encBits (encList encBits) (m, cts)) := by
          simp_rw [← PMF.bind_pure_comp]
          exact PMF.bind_comm _ _ _
        rw [hswap]
        have hcts (cts : List (List Bool)) :
            (((BitString.uniformList (K lam)).map fun m =>
              T (encPair encBits (encList encBits) (m, cts))) true).toReal ≤ 1 / 4 := by
          rw [BitString.uniformList, PMF.map_comp, PMF.map_apply, tsum_fintype]
          let Good : Finset (BitString (K lam)) :=
            Finset.univ.filter fun m : BitString (K lam) =>
              ∃ sk' ∈ bitStringsLe (Ldk lam),
                (1 / 2 : ℝ) < (decCheckList dec sk' (List.ofFn m) cts true).toReal
          refine le_trans (le_of_eq (congrArg ENNReal.toReal
            (show _ = ((Good.card : ℕ) : ENNReal) * ((2 ^ K lam : ℕ) : ENNReal)⁻¹ by
              calc _ = ∑ b : BitString (K lam),
                      if b ∈ Good then ((2 ^ K lam : ℕ) : ENNReal)⁻¹ else 0 := by
                    refine Finset.sum_congr rfl fun b _ => ?_
                    have hT_eq : (T (encPair encBits (encList encBits) (List.ofFn b, cts))) =
                        decide (b ∈ Good) := by
                      simp only [T, Good, Finset.mem_filter, Finset.mem_univ, true_and,
                        unframe_encPair_encBits, dropFrame_encPair, decL.decode_enc]
                    by_cases hb : b ∈ Good
                    · simp only [Function.comp_apply, hT_eq, hb, decide_true, ↓reduceIte,
                        PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
                        Fintype.card_fin]
                    · simp only [Function.comp_apply, hT_eq, hb, decide_false, Bool.true_eq_false,
                        ↓reduceIte]
                _ = ((Good.card : ℕ) : ENNReal) * ((2 ^ K lam : ℕ) : ENNReal)⁻¹ := by
                    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul])))
            ?_
          rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
            ENNReal.toReal_natCast]
          have hcard_le : Good.card ≤ (bitStringsLe (Ldk lam)).card := by
            let GoodFor (sk' : List Bool) : Finset (BitString (K lam)) :=
              Finset.univ.filter fun m : BitString (K lam) =>
                (1 / 2 : ℝ) < (decCheckList dec sk' (List.ofFn m) cts true).toReal
            have hsub : Good ⊆ (bitStringsLe (Ldk lam)).biUnion GoodFor := by
              intro m hm
              obtain ⟨sk', hsk', hgt⟩ := (Finset.mem_filter.mp hm).2
              exact Finset.mem_biUnion.mpr ⟨sk', hsk', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hgt⟩⟩
            have hle1 (sk' : List Bool) : (GoodFor sk').card ≤ 1 := by
              by_contra hgt1
              have h2 : 2 ≤ (GoodFor sk').card := by omega
              have hsum_gt : (1 : ℝ) < ∑ m ∈ GoodFor sk',
                  (decCheckList dec sk' (List.ofFn m) cts true).toReal := by
                have hgt_each : ∀ m ∈ GoodFor sk',
                    (1 / 2 : ℝ) < (decCheckList dec sk' (List.ofFn m) cts true).toReal :=
                  fun m hm => (Finset.mem_filter.mp hm).2
                have hne : (GoodFor sk').Nonempty := Finset.card_pos.mp (by omega)
                have hlt := Finset.sum_lt_sum_of_nonempty hne hgt_each
                rw [Finset.sum_const, nsmul_eq_mul] at hlt
                have h2R : (2 : ℝ) ≤ ((GoodFor sk').card : ℝ) := by exact_mod_cast h2
                linarith
              have hsum_le : ∑ m ∈ GoodFor sk',
                  (decCheckList dec sk' (List.ofFn m) cts true).toReal ≤ 1 :=
                (Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans
                  (sum_decCheckList_le_one dec sk' (K lam) cts)
              linarith
            calc Good.card ≤ ((bitStringsLe (Ldk lam)).biUnion GoodFor).card :=
                  Finset.card_le_card hsub
              _ ≤ ∑ sk' ∈ bitStringsLe (Ldk lam), (GoodFor sk').card := Finset.card_biUnion_le
              _ ≤ ∑ _sk' ∈ bitStringsLe (Ldk lam), 1 := Finset.sum_le_sum fun sk' _ => hle1 sk'
              _ = (bitStringsLe (Ldk lam)).card := by simp
          have hcard_lt : Good.card < 2 ^ (Ldk lam + 1) :=
            lt_of_le_of_lt hcard_le (card_bitStringsLe_lt (Ldk lam))
          have hpow : 4 * (Good.card : ℝ) ≤ (2 ^ K lam : ℝ) := by
            have h1 : 4 * Good.card ≤ 2 ^ (Ldk lam + 3) := by
              have : 2 ^ (Ldk lam + 3) = 4 * 2 ^ (Ldk lam + 1) := by ring
              omega
            have h2 : 2 ^ (Ldk lam + 3) ≤ 2 ^ K lam :=
              Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega)
            exact_mod_cast le_trans h1 h2
          rw [← div_eq_mul_inv]
          push_cast
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K lam) (by norm_num)]
          linarith
        -- Average `hcts` over `cts` via `PMF.bind` monotonicity.
        have hle_enn :
            ((encBitList enc (ek ks) (List.replicate (K lam) false)).bind fun cts =>
              (BitString.uniformList (K lam)).map fun m =>
                T (encPair encBits (encList encBits) (m, cts))) true ≤ ENNReal.ofReal (1 / 4) := by
          rw [PMF.bind_apply]
          calc ∑' cts, encBitList enc (ek ks) (List.replicate (K lam) false) cts *
                  ((BitString.uniformList (K lam)).map fun m =>
                    T (encPair encBits (encList encBits) (m, cts))) true
              ≤ ∑' cts, encBitList enc (ek ks) (List.replicate (K lam) false) cts *
                  ENNReal.ofReal (1 / 4) := by
                refine tsum_le_tsum fun cts => mul_le_mul_of_nonneg_left ?_ zero_le
                exact ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by norm_num) |>.mpr
                  (hcts cts)
            _ = ENNReal.ofReal (1 / 4) := by
                rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hle_enn
      have hle_enn :
          ((gen.eval (encUnary lam)).bind fun ks =>
            (BitString.uniformList (K lam)).bind fun m =>
              (encBitList enc (ek ks) (List.replicate (K lam) false)).map fun cts =>
                T (encPair encBits (encList encBits) (m, cts))) true ≤ ENNReal.ofReal (1 / 4) := by
        rw [PMF.bind_apply]
        calc ∑' ks, gen.eval (encUnary lam) ks * _
            ≤ ∑' ks, gen.eval (encUnary lam) ks * ENNReal.ofReal (1 / 4) := by
              refine tsum_le_tsum fun ks => mul_le_mul_of_nonneg_left ?_ zero_le
              exact ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by norm_num) |>.mpr
                (hinner ks)
          _ = ENNReal.ofReal (1 / 4) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hle_enn
    -- Under `D0`, `Pr[T = false] ≤ 2 * Pr[decCheckList fails] ≤ 1/4`, so `Pr[T = true] ≥ 3/4`.
    have hT0_false : (((D0.eval (encUnary lam)).map T) false).toReal ≤ 1 / 4 := by
      have hmarkov :
          ((D0.eval (encUnary lam)).map T) false ≤
          (2 : ENNReal) * (((gen.eval (encUnary lam)).bind fun ks =>
            (BitString.uniformList (K lam)).bind fun m =>
              (encBitList enc (ek ks) m).bind fun cts =>
                (decCheckList dec (dk ks) m cts).map not) true) := by
        rw [hD0 lam]
        simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_bind, PMF.map_comp, PMF.bind_apply]
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun ks => ?_
        by_cases hks : ks ∈ (gen.eval (encUnary lam)).support
        · rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun m => ?_
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun cts => ?_
          dsimp only [Function.comp_apply]
          by_cases hT : false = T (encPair encBits (encList encBits) (m, cts))
          · rw [ite_eq_left hT, mul_left_comm]
            have hT_false : T (encPair encBits (encList encBits) (m, cts)) = false := hT.symm
            have hle_half : (decCheckList dec (dk ks) m cts true).toReal ≤ 1 / 2 := by
              by_contra hgt
              push Not at hgt
              have htrue : T (encPair encBits (encList encBits) (m, cts)) = true := by
                simp only [T, decide_eq_true_eq, unframe_encPair_encBits, dropFrame_encPair,
                  decL.decode_enc]
                exact ⟨dk ks, mem_bitStringsLe_of_length_le (hdk_bound lam ks hks), hgt⟩
              rw [htrue] at hT_false; exact Bool.noConfusion hT_false
            have hnot_eq : ((decCheckList dec (dk ks) m cts).map not true).toReal =
                1 - (decCheckList dec (dk ks) m cts true).toReal := by
              have hsum := pmf_bool_add_toReal (decCheckList dec (dk ks) m cts)
              have hmap : ((decCheckList dec (dk ks) m cts).map not) true =
                  decCheckList dec (dk ks) m cts false := by
                rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
              rw [hmap]; linarith
            have hge_half : (1 / 2 : ℝ) ≤ ((decCheckList dec (dk ks) m cts).map not true).toReal :=
              by linarith
            have hge_one : (1 : ℝ) ≤
                ((2 : ENNReal) * (decCheckList dec (dk ks) m cts).map not true).toReal := by
              have h2R : (2 : ENNReal).toReal = 2 := by norm_num
              rw [ENNReal.toReal_mul, h2R]; linarith
            have hne : (2 : ENNReal) * (decCheckList dec (dk ks) m cts).map not true ≠ ⊤ :=
              ENNReal.mul_ne_top ENNReal.ofNat_ne_top (PMF.apply_ne_top _ _)
            calc encBitList enc (ek ks) m cts
                = encBitList enc (ek ks) m cts * 1 := (mul_one _).symm
              _ ≤ encBitList enc (ek ks) m cts *
                    ((2 : ENNReal) * (decCheckList dec (dk ks) m cts).map not true) := by
                  refine mul_le_mul_of_nonneg_left ?_ zero_le
                  rw [← ENNReal.ofReal_one]
                  exact (ENNReal.ofReal_le_iff_le_toReal hne).mpr hge_one
          · rw [ite_eq_right hT]; exact zero_le
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hks, zero_mul, zero_mul, mul_zero]
      have hfail_le :
          (((gen.eval (encUnary lam)).bind fun ks =>
            (BitString.uniformList (K lam)).bind fun m =>
              (encBitList enc (ek ks) m).bind fun cts =>
                (decCheckList dec (dk ks) m cts).map not) true).toReal ≤
          (K lam : ℝ) *
            ((((gen.eval (encUnary lam)).bind fun ks =>
                (enc.eval (encPair encBits encBits (ek ks, [false]))).bind fun ct =>
                  (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                    decide (m' ≠ [false])) true).toReal +
             (((gen.eval (encUnary lam)).bind fun ks =>
                (enc.eval (encPair encBits encBits (ek ks, [true]))).bind fun ct =>
                  (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                    decide (m' ≠ [true])) true).toReal) := by
        let e (b : Bool) (ks : List Bool) : ENNReal :=
          ((enc.eval (encPair encBits encBits (ek ks, [b]))).bind fun ct =>
            (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
              decide (m' ≠ [b])) true
        have hks_le (ks : List Bool) (m : List Bool) (hm : m.length = K lam) :
            ((encBitList enc (ek ks) m).bind fun cts =>
              (decCheckList dec (dk ks) m cts).map not) true ≤
            (K lam : ENNReal) * (e false ks + e true ks) := by
          have h1 := decCheckList_not_prob_le enc dec (ek ks) (dk ks) m
          have h2 : ∑ i : Fin m.length, (e (m[i]) ks).toReal ≤
              (K lam : ℝ) * ((e false ks).toReal + (e true ks).toReal) := by
            calc ∑ i : Fin m.length, (e (m[i]) ks).toReal
                ≤ ∑ _i : Fin m.length, ((e false ks).toReal + (e true ks).toReal) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  cases m[i] <;> linarith [ENNReal.toReal_nonneg (a := e false ks),
                    ENNReal.toReal_nonneg (a := e true ks)]
              _ = (K lam : ℝ) * ((e false ks).toReal + (e true ks).toReal) := by
                  rw [Finset.sum_const, Finset.card_fin, hm, nsmul_eq_mul]
          have hne_rhs : (K lam : ENNReal) * (e false ks + e true ks) ≠ ⊤ :=
            ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
              (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
          rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) hne_rhs,
            ENNReal.toReal_mul, ENNReal.toReal_natCast,
            ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
          exact h1.trans h2
        have henn :
            ((gen.eval (encUnary lam)).bind fun ks =>
              (BitString.uniformList (K lam)).bind fun m =>
                (encBitList enc (ek ks) m).bind fun cts =>
                  (decCheckList dec (dk ks) m cts).map not) true ≤
            (K lam : ENNReal) *
              (((gen.eval (encUnary lam)).bind fun ks =>
                  (enc.eval (encPair encBits encBits (ek ks, [false]))).bind fun ct =>
                    (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                      decide (m' ≠ [false])) true +
               ((gen.eval (encUnary lam)).bind fun ks =>
                  (enc.eval (encPair encBits encBits (ek ks, [true]))).bind fun ct =>
                    (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                      decide (m' ≠ [true])) true) := by
          simp only [PMF.bind_apply]
          rw [← tsum_add, ← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun ks => ?_
          rw [← mul_add, mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          calc ∑' m, BitString.uniformList (K lam) m *
                  ((encBitList enc (ek ks) m).bind fun cts =>
                    (decCheckList dec (dk ks) m cts).map not) true
              ≤ ∑' m, BitString.uniformList (K lam) m *
                  ((K lam : ENNReal) * (e false ks + e true ks)) := by
                refine tsum_le_tsum fun m => ?_
                by_cases hm : m ∈ (BitString.uniformList (K lam)).support
                · have hmlen : m.length = K lam := by
                    rw [BitString.uniformList, PMF.mem_support_map_iff] at hm
                    obtain ⟨v, -, rfl⟩ := hm; exact List.length_ofFn
                  exact mul_le_mul_of_nonneg_left (hks_le ks m hmlen) zero_le
                · rw [(PMF.apply_eq_zero_iff _ _).mpr hm, zero_mul, zero_mul]
            _ = (K lam : ENNReal) * (e false ks + e true ks) := by
                rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        have hne_rhs : (K lam : ENNReal) *
            (((gen.eval (encUnary lam)).bind fun ks =>
                (enc.eval (encPair encBits encBits (ek ks, [false]))).bind fun ct =>
                  (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                    decide (m' ≠ [false])) true +
             ((gen.eval (encUnary lam)).bind fun ks =>
                (enc.eval (encPair encBits encBits (ek ks, [true]))).bind fun ct =>
                  (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                    decide (m' ≠ [true])) true) ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
        have hreal := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) hne_rhs).mpr henn
        rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
          ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hreal
      have hmarkovR : (((D0.eval (encUnary lam)).map T) false).toReal ≤
          2 * (((gen.eval (encUnary lam)).bind fun ks =>
            (BitString.uniformList (K lam)).bind fun m =>
              (encBitList enc (ek ks) m).bind fun cts =>
                (decCheckList dec (dk ks) m cts).map not) true).toReal := by
        have hne : (2 : ENNReal) * (((gen.eval (encUnary lam)).bind fun ks =>
            (BitString.uniformList (K lam)).bind fun m =>
              (encBitList enc (ek ks) m).bind fun cts =>
                (decCheckList dec (dk ks) m cts).map not) true) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofNat_ne_top (PMF.apply_ne_top _ _)
        have h := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) hne).mpr hmarkov
        simpa [ENNReal.toReal_mul] using h
      have hN_lam := hN lam hlam
      have htoR : ∀ a : ENNReal, (a.toNNReal : ℝ) = a.toReal := fun _ => rfl
      have hN_real : ((((gen.eval (encUnary lam)).bind fun ks =>
            (enc.eval (encPair encBits encBits (ek ks, [false]))).bind fun ct =>
              (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                decide (m' ≠ [false])) true).toReal +
          (((gen.eval (encUnary lam)).bind fun ks =>
            (enc.eval (encPair encBits encBits (ek ks, [true]))).bind fun ct =>
              (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                decide (m' ≠ [true])) true).toReal) * (2 * (K lam : ℝ)) ≤ 1 / 4 := by
        simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, htoR,
          Nat.cast_mul, Nat.cast_ofNat] at hN_lam
        exact hN_lam
      linarith
    have hT0 : 3 / 4 ≤ (((D0.eval (encUnary lam)).map T) true).toReal := by
      have hsum := pmf_bool_add_toReal ((D0.eval (encUnary lam)).map T)
      linarith
    have habs := abs_sub_map_bool_le_statDist (D0.eval (encUnary lam)) (D1.eval (encUnary lam)) T
    have hpoly_val : 1 / ((((Polynomial.C 1).eval lam : ℕ) : ℝ) + 1) = 1 / 2 := by simp; norm_num
    rw [hpoly_val]
    linarith [(le_abs_self _).trans habs]
  · intro A
    have h0 (lam : ℕ) :
        ((D0.eval (encUnary lam)).bind fun x => A.evalBit (encPair encUnary encBits (lam, x))) =
        (gen.eval (encUnary lam)).bind fun ks =>
          (BitString.uniformList (K lam)).bind fun m =>
            (encBitList enc (ek ks) m).bind fun cts =>
              A.evalBit (encPair encUnary (encPair encBits (encList encBits)) (lam, (m, cts))) := by
      rw [hD0 lam]
      simp only [↓reduceIte, PMF.bind_bind, PMF.bind_map]
      rfl
    have h1 (lam : ℕ) :
        ((D1.eval (encUnary lam)).bind fun x => A.evalBit (encPair encUnary encBits (lam, x))) =
        (gen.eval (encUnary lam)).bind fun ks =>
          (BitString.uniformList (K lam)).bind fun m =>
            (encBitList enc (ek ks) (List.replicate (K lam) false)).bind fun cts =>
              A.evalBit (encPair encUnary (encPair encBits (encList encBits)) (lam, (m, cts))) := by
      rw [hD1 lam]
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_bind, PMF.bind_map]
      rfl
    simpa only [h0, h1] using hmulti K hK_pt hK_ge A

/-- Unified construction of an `EVOWPuzz` from any key-generation/encryption/decryption triple
satisfying bit correctness and multi-bit IND-CPA security. -/
private theorem exists_evowPuzz_of_multiBit (gen enc dec : ClassicalQPT)
    (ek dk : List Bool → List Bool)
    (hek_pt : ComputableInPolyTime ek encBits encBits)
    (hdk_pt : ComputableInPolyTime dk encBits encBits)
    (hcorr : ∀ b : Bool, Negligible fun lam =>
      (((gen.eval (encUnary lam)).bind fun ks =>
        (enc.eval (encPair encBits encBits (ek ks, [b]))).bind fun ct =>
          (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
            decide (m' ≠ [b])) true).toNNReal)
    (hmulti : ∀ K : ℕ → ℕ, ComputableInPolyTime K encUnary encUnary → (∀ lam, 2 ≤ K lam) →
      ∀ A : ClassicalQPT, Negligible fun lam =>
        Real.toNNReal
          |(((gen.eval (encUnary lam)).bind fun ks =>
              (BitString.uniformList (K lam)).bind fun m =>
                (encBitList enc (ek ks) m).bind fun cts =>
                  A.evalBit (encPair encUnary (encPair encBits (encList encBits))
                    (lam, (m, cts)))) true).toReal -
           (((gen.eval (encUnary lam)).bind fun ks =>
              (BitString.uniformList (K lam)).bind fun m =>
                (encBitList enc (ek ks) (List.replicate (K lam) false)).bind fun cts =>
                  A.evalBit (encPair encUnary (encPair encBits (encList encBits))
                    (lam, (m, cts)))) true).toReal|) :
    Nonempty EVOWPuzz := by
  classical
  obtain ⟨cg, dg, hlenG⟩ := gen.exists_output_length_bound
  obtain ⟨cd, dd, hpbD⟩ := exists_poly_bound (ComputableInPolyTime.length_bits.comp hdk_pt)
  let Ldk (lam : ℕ) : ℕ := cd * (cg * (lam + 1) ^ dg + 1) ^ dd
  let K (lam : ℕ) : ℕ := Ldk lam + lam + 3
  have hLdk_pt : ComputableInPolyTime Ldk encUnary encUnary := by
    have hn := ComputableInPolyTime.id' (encIn := encUnary)
    have hgB := (ComputableInPolyTime.const cg).unary_mul'
      ((ComputableInPolyTime.unary_pow dg).comp (hn.unary_add' (.const 1)))
    exact (ComputableInPolyTime.const cd).unary_mul'
      ((ComputableInPolyTime.unary_pow dd).comp (hgB.unary_add' (.const 1)))
  have hK_pt : ComputableInPolyTime K encUnary encUnary :=
    (hLdk_pt.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))).unary_add' (.const 3)
  have hK_ge : ∀ lam, 2 ≤ K lam := fun lam => by dsimp [K]; omega
  have hdk_bound (lam : ℕ) (ks : List Bool) (hks : ks ∈ (gen.eval (encUnary lam)).support) :
      (dk ks).length ≤ Ldk lam := by
    have h1 := hlenG (encUnary lam) ks hks
    simp only [encUnary_apply, List.length_replicate] at h1
    have h2 := hpbD ks
    simp only [encBits, Function.Embedding.coe_refl, id_eq] at h2
    exact le_trans h2 (Nat.mul_le_mul_left cd (Nat.pow_le_pow_left (by omega) dd))
  obtain ⟨Samp, hSamp⟩ := exists_multiBitSamplerQPT gen enc ek dk hek_pt hdk_pt K hK_pt true true
  obtain ⟨Qdec, hQdec⟩ := exists_decCheckListQPT dec
  -- Build `Ver`: checks `sk'.length ≤ Ldk lam` and delegates to `Qdec`.
  let decVer := Decoder.pair Decoder.unary (Decoder.pair Decoder.bits Decoder.bits)
  obtain ⟨cw, dw, hpbW⟩ := exists_poly_bound Qdec.polyTime_width
  let Wver (n : ℕ) : ℕ := cw * (n + 1) ^ dw
  have hWver_pt : ComputableInPolyTime Wver encUnary encUnary :=
    (ComputableInPolyTime.const cw).unary_mul'
      ((ComputableInPolyTime.unary_pow dw).comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)))
  let verProg (p : ℕ × (List Bool × List Bool)) : WordOracleComp DeviceOp (List Bool) :=
    if decide (p.2.1.length ≤ Ldk p.1) = true then
      let inp := encPair encBits encBits (p.2.1, p.2.2)
      shiftProgram 0 (Qdec.width inp.length) (Qdec.program inp)
    else
      pure [false]
  have hver_pt : IsOraclePPTOn (Operation := DeviceOp)
      (encPair encUnary (encPair encBits encBits)) encBits verProg := by
    have hlam := ComputableInPolyTime.fst encUnary (encPair encBits encBits)
    have hks := ComputableInPolyTime.snd encUnary (encPair encBits encBits)
    have hsk' := (ComputableInPolyTime.fst encBits encBits).comp hks
    have hcond : ComputableInPolyTime
        (fun p : ℕ × (List Bool × List Bool) => decide (p.2.1.length ≤ Ldk p.1))
        (encPair encUnary (encPair encBits encBits)) encBool :=
      ComputableInPolyTime.of_enc_eq
        (ComputableInPolyTime.unary_le.comp
          ((ComputableInPolyTime.length_bits.comp hsk').prod (hLdk_pt.comp hlam)))
        fun _ => by simp
    have hinp := ComputableInPolyTime.encoding_comp hks
    have htrue := isOraclePPTOn_shiftProgram Qdec.oraclePPT hinp (.const 0)
      (Qdec.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp))
    exact IsOraclePPTOn.cond hcond htrue
      (ComputableInPolyTime.const (encIn := encPair encUnary (encPair encBits encBits))
        (encOut := encBits) ([false] : List Bool)).isOraclePPTOn
  obtain ⟨Ver, hVer⟩ := exists_classicalQPT_ofOraclePPTOn Wver hWver_pt verProg hver_pt
  have hVer_eval (lam : ℕ) (sk' m : List Bool) (cts : List (List Bool)) :
      Ver.evalBit (encPair encUnary (encPair encBits encBits)
        (lam, (sk', encPair encBits (encList encBits) (m, cts)))) =
      if sk'.length ≤ Ldk lam then decCheckList dec sk' m cts else PMF.pure false := by
    rw [ClassicalQPT.evalBit_eq, hVer (lam, (sk', encPair encBits (encList encBits) (m, cts)))]
    dsimp only [verProg]
    by_cases hle : sk'.length ≤ Ldk lam
    · simp only [hle, decide_true, ↓reduceIte]
      have hw_le :
          Qdec.width (encPair encBits encBits
            (sk', encPair encBits (encList encBits) (m, cts))).length ≤
          Wver (encPair encUnary (encPair encBits encBits)
            (lam, (sk', encPair encBits (encList encBits) (m, cts)))).length := by
        have h1 := hpbW (encPair encBits encBits
          (sk', encPair encBits (encList encBits) (m, cts))).length
        rw [encUnary_apply, List.length_replicate] at h1
        have h2 : (encPair encBits encBits
            (sk', encPair encBits (encList encBits) (m, cts))).length ≤
            (encPair encUnary (encPair encBits encBits)
              (lam, (sk', encPair encBits (encList encBits) (m, cts)))).length := by
          simp
        exact le_trans h1 (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) dw))
      rw [runWith_shiftProgram_zero_classical_eval Qdec _ hw_le, ← ClassicalQPT.evalBit_eq]
      have henc_eq : encPair encBits encBits (sk', encPair encBits (encList encBits) (m, cts)) =
          encPair encBits (encPair encBits (encList encBits)) (sk', (m, cts)) := by
        simp [encPair_apply]
      rw [henc_eq, hQdec sk' m cts]
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        pmf_map_pure]
      rfl
  refine ⟨{ samp := Samp, ver := Ver, correct := ?_, oneWay := ?_ }⟩
  · -- Correctness from union bound `decCheckList_not_prob_le`.
    have hnegl : Negligible fun lam =>
        ((((gen.eval (encUnary lam)).bind fun ks =>
            (enc.eval (encPair encBits encBits (ek ks, [false]))).bind fun ct =>
              (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                decide (m' ≠ [false])) true).toNNReal +
         (((gen.eval (encUnary lam)).bind fun ks =>
            (enc.eval (encPair encBits encBits (ek ks, [true]))).bind fun ct =>
              (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                decide (m' ≠ [true])) true).toNNReal) * ((K lam : ℕ) : ℝ≥0) :=
      ((hcorr false).add (hcorr true)).mul_polynomiallyBounded hK_pt.polynomiallyBounded
    have hle_all : ∀ lam,
        (((Samp.eval (encUnary lam)).bind fun ks =>
          (Ver.evalBit (encPair encUnary (encPair encBits encBits)
            (lam, (unframe ks, dropFrame ks)))).map not) true).toNNReal ≤
        ((((gen.eval (encUnary lam)).bind fun ks =>
            (enc.eval (encPair encBits encBits (ek ks, [false]))).bind fun ct =>
              (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                decide (m' ≠ [false])) true).toNNReal +
         (((gen.eval (encUnary lam)).bind fun ks =>
            (enc.eval (encPair encBits encBits (ek ks, [true]))).bind fun ct =>
              (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                decide (m' ≠ [true])) true).toNNReal) * ((K lam : ℕ) : ℝ≥0) := fun lam => by
      have heq_lhs :
          ((Samp.eval (encUnary lam)).bind fun ks =>
            (Ver.evalBit (encPair encUnary (encPair encBits encBits)
              (lam, (unframe ks, dropFrame ks)))).map not) =
          (gen.eval (encUnary lam)).bind fun ks =>
            (BitString.uniformList (K lam)).bind fun m =>
              (encBitList enc (ek ks) m).bind fun cts =>
                (decCheckList dec (dk ks) m cts).map not := by
        rw [hSamp lam]
        simp only [↓reduceIte, PMF.bind_bind, PMF.bind_map]
        refine pmf_bind_congr_support _ _ _ fun ks hks => ?_
        congr 1; funext m; congr 1; funext cts
        dsimp only [Function.comp_apply]
        rw [unframe_encPair_encBits, dropFrame_encPair, hVer_eval lam (dk ks) m cts,
          ite_eq_left (hdk_bound lam ks hks)]
      rw [heq_lhs]
      let e (b : Bool) (ks : List Bool) : ENNReal :=
        ((enc.eval (encPair encBits encBits (ek ks, [b]))).bind fun ct =>
          (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
            decide (m' ≠ [b])) true
      have hks_le (ks : List Bool) (m : List Bool) (hm : m.length = K lam) :
          ((encBitList enc (ek ks) m).bind fun cts =>
            (decCheckList dec (dk ks) m cts).map not) true ≤
          (K lam : ENNReal) * (e false ks + e true ks) := by
        have h1 := decCheckList_not_prob_le enc dec (ek ks) (dk ks) m
        have h2 : ∑ i : Fin m.length, (e (m[i]) ks).toReal ≤
            (K lam : ℝ) * ((e false ks).toReal + (e true ks).toReal) := by
          calc ∑ i : Fin m.length, (e (m[i]) ks).toReal
              ≤ ∑ _i : Fin m.length, ((e false ks).toReal + (e true ks).toReal) := by
                refine Finset.sum_le_sum fun i _ => ?_
                cases m[i] <;> linarith [ENNReal.toReal_nonneg (a := e false ks),
                  ENNReal.toReal_nonneg (a := e true ks)]
            _ = (K lam : ℝ) * ((e false ks).toReal + (e true ks).toReal) := by
                rw [Finset.sum_const, Finset.card_fin, hm, nsmul_eq_mul]
        have hne_rhs : (K lam : ENNReal) * (e false ks + e true ks) ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
        rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) hne_rhs,
          ENNReal.toReal_mul, ENNReal.toReal_natCast,
          ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
        exact h1.trans h2
      have henn :
          ((gen.eval (encUnary lam)).bind fun ks =>
            (BitString.uniformList (K lam)).bind fun m =>
              (encBitList enc (ek ks) m).bind fun cts =>
                (decCheckList dec (dk ks) m cts).map not) true ≤
          (K lam : ENNReal) *
            (((gen.eval (encUnary lam)).bind fun ks =>
                (enc.eval (encPair encBits encBits (ek ks, [false]))).bind fun ct =>
                  (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                    decide (m' ≠ [false])) true +
             ((gen.eval (encUnary lam)).bind fun ks =>
                (enc.eval (encPair encBits encBits (ek ks, [true]))).bind fun ct =>
                  (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                    decide (m' ≠ [true])) true) := by
        simp only [PMF.bind_apply]
        rw [← tsum_add, ← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun ks => ?_
        rw [← mul_add, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        calc ∑' m, BitString.uniformList (K lam) m *
                ((encBitList enc (ek ks) m).bind fun cts =>
                  (decCheckList dec (dk ks) m cts).map not) true
            ≤ ∑' m, BitString.uniformList (K lam) m *
                ((K lam : ENNReal) * (e false ks + e true ks)) := by
              refine tsum_le_tsum fun m => ?_
              by_cases hm : m ∈ (BitString.uniformList (K lam)).support
              · have hmlen : m.length = K lam := by
                  rw [BitString.uniformList, PMF.mem_support_map_iff] at hm
                  obtain ⟨v, -, rfl⟩ := hm; exact List.length_ofFn
                exact mul_le_mul_of_nonneg_left (hks_le ks m hmlen) zero_le
              · rw [(PMF.apply_eq_zero_iff _ _).mpr hm, zero_mul, zero_mul]
          _ = (K lam : ENNReal) * (e false ks + e true ks) := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [← NNReal.coe_le_coe]
      have hne_rhs : (K lam : ENNReal) *
          (((gen.eval (encUnary lam)).bind fun ks =>
              (enc.eval (encPair encBits encBits (ek ks, [false]))).bind fun ct =>
                (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                  decide (m' ≠ [false])) true +
           ((gen.eval (encUnary lam)).bind fun ks =>
              (enc.eval (encPair encBits encBits (ek ks, [true]))).bind fun ct =>
                (dec.eval (encPair encBits encBits (dk ks, ct))).map fun m' =>
                  decide (m' ≠ [true])) true) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
      have hr := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) hne_rhs).mpr henn
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hr
      have htoR : ∀ a : ENNReal, (a.toNNReal : ℝ) = a.toReal := fun _ => rfl
      simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, htoR]
      linarith
    intro deg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hnegl deg)
      (Filter.Eventually.of_forall fun _ => zero_le)
      (Filter.Eventually.of_forall fun lam => mul_le_mul_of_nonneg_left (hle_all lam) zero_le)
  · -- One-wayness: reduce via `hmulti` to the all-false ciphertext world, then sum over `sk''`.
    intro A
    let repack (x : List Bool) : List Bool :=
      let inp := unframe x
      let sk' := dropFrame x
      encPair encUnary (encPair encBits encBits) (unframe inp |>.length, (sk', dropFrame inp))
    have hrepack_pt : ComputableInPolyTime repack encBits encBits := by
      have hinp := ComputableInPolyTime.unframe
      have hsk' := ComputableInPolyTime.dropFrame
      have hlam := ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.unframe.comp hinp)
      have hs := ComputableInPolyTime.dropFrame.comp hinp
      exact ComputableInPolyTime.encoding_comp
        (hlam.prod (ComputableInPolyTime.encoding_comp (hsk'.prod hs)))
    let D : ClassicalQPT := A.bindSeq (Ver.preprocess repack hrepack_pt)
    have hD_eval (lam : ℕ) (m : List Bool) (cts : List (List Bool)) :
        D.evalBit (encPair encUnary (encPair encBits (encList encBits)) (lam, (m, cts))) =
        (A.eval (encPair encUnary encBits (lam, encPair encBits (encList encBits) (m, cts)))).bind
          fun sk' => Ver.evalBit (encPair encUnary (encPair encBits encBits)
            (lam, (sk', encPair encBits (encList encBits) (m, cts)))) := by
      have henc1 : encPair encUnary (encPair encBits (encList encBits)) (lam, (m, cts)) =
          encPair encUnary encBits (lam, encPair encBits (encList encBits) (m, cts)) := by
        simp [encPair_apply]
      rw [henc1, ClassicalQPT.evalBit_eq, ClassicalQPT.eval_bindSeq, PMF.map_bind]
      congr 1; funext sk'
      rw [ClassicalQPT.eval_preprocess, ← ClassicalQPT.evalBit_eq]
      dsimp only [repack]
      rw [unframe_encPair_encBits, dropFrame_encPair_encBits, unframe_encPair, dropFrame_encPair,
        encUnary_apply, List.length_replicate]
      rfl
    have hreal_eq (lam : ℕ) :
        ((Samp.eval (encUnary lam)).bind fun ks =>
          (A.eval (encPair encUnary encBits (lam, dropFrame ks))).bind fun k' =>
            Ver.evalBit (encPair encUnary (encPair encBits encBits) (lam, (k', dropFrame ks)))) =
        (gen.eval (encUnary lam)).bind fun ks =>
          (BitString.uniformList (K lam)).bind fun m =>
            (encBitList enc (ek ks) m).bind fun cts =>
              D.evalBit (encPair encUnary (encPair encBits (encList encBits)) (lam, (m, cts))) := by
      rw [hSamp lam]
      simp only [↓reduceIte, PMF.bind_bind, PMF.bind_map]
      congr 1; funext ks; congr 1; funext m; congr 1; funext cts
      dsimp only [Function.comp_apply]
      rw [dropFrame_encPair, hD_eval lam m cts]
    have hfake_le (lam : ℕ) :
        (((gen.eval (encUnary lam)).bind fun ks =>
          (BitString.uniformList (K lam)).bind fun m =>
            (encBitList enc (ek ks) (List.replicate (K lam) false)).bind fun cts =>
              D.evalBit (encPair encUnary (encPair encBits (encList encBits))
                (lam, (m, cts)))) true).toReal ≤ (1 / 2 : ℝ) ^ lam := by
      have hks_cts (ks : List Bool) (cts : List (List Bool)) :
          (((BitString.uniformList (K lam)).bind fun m =>
            D.evalBit (encPair encUnary (encPair encBits (encList encBits))
              (lam, (m, cts)))) true).toReal ≤ (1 / 2 : ℝ) ^ lam := by
        have hm_le (m : BitString (K lam)) :
            (D.evalBit (encPair encUnary (encPair encBits (encList encBits))
              (lam, (List.ofFn m, cts))) true).toReal ≤
            ∑ sk'' ∈ bitStringsLe (Ldk lam),
              (decCheckList dec sk'' (List.ofFn m) cts true).toReal := by
          rw [hD_eval lam (List.ofFn m) cts]
          have hpt (sk' : List Bool) :
              Ver.evalBit (encPair encUnary (encPair encBits encBits)
                (lam, (sk', encPair encBits (encList encBits) (List.ofFn m, cts)))) true ≤
              ∑ sk'' ∈ bitStringsLe (Ldk lam), decCheckList dec sk'' (List.ofFn m) cts true := by
            rw [hVer_eval lam sk' (List.ofFn m) cts]
            by_cases hle : sk'.length ≤ Ldk lam
            · rw [ite_eq_left hle]
              exact Finset.single_le_sum (f := fun sk'' =>
                decCheckList dec sk'' (List.ofFn m) cts true)
                (fun _ _ => bot_le) (mem_bitStringsLe_of_length_le hle)
            · simp [hle]
          have henn :
              ((A.eval (encPair encUnary encBits
                (lam, encPair encBits (encList encBits) (List.ofFn m, cts)))).bind fun sk' =>
                Ver.evalBit (encPair encUnary (encPair encBits encBits)
                  (lam, (sk', encPair encBits (encList encBits) (List.ofFn m, cts))))) true ≤
              ∑ sk'' ∈ bitStringsLe (Ldk lam), decCheckList dec sk'' (List.ofFn m) cts true := by
            rw [PMF.bind_apply]
            calc ∑' sk', _ * _ ≤ ∑' sk',
                    A.eval (encPair encUnary encBits
                      (lam, encPair encBits (encList encBits) (List.ofFn m, cts))) sk' *
                    ∑ sk'' ∈ bitStringsLe (Ldk lam),
                      decCheckList dec sk'' (List.ofFn m) cts true :=
                  tsum_le_tsum fun sk' => mul_le_mul_of_nonneg_left (hpt sk') zero_le
              _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          have hne : (∑ sk'' ∈ bitStringsLe (Ldk lam),
              decCheckList dec sk'' (List.ofFn m) cts true) ≠ ⊤ :=
            ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _
          have hr := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) hne).mpr henn
          rwa [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)] at hr
        rw [BitString.uniformList, PMF.bind_map, PMF.bind_apply, tsum_fintype]
        simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, Function.comp_apply]
        rw [← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
        calc ((2 ^ K lam : ℕ) : ℝ)⁻¹ * ∑ m : BitString (K lam),
                (D.evalBit (encPair encUnary (encPair encBits (encList encBits))
                  (lam, (List.ofFn m, cts))) true).toReal
            ≤ ((2 ^ K lam : ℕ) : ℝ)⁻¹ * ∑ m : BitString (K lam),
                ∑ sk'' ∈ bitStringsLe (Ldk lam),
                  (decCheckList dec sk'' (List.ofFn m) cts true).toReal :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hm_le m) (by positivity)
          _ = ((2 ^ K lam : ℕ) : ℝ)⁻¹ * ∑ sk'' ∈ bitStringsLe (Ldk lam),
                ∑ m : BitString (K lam), (decCheckList dec sk'' (List.ofFn m) cts true).toReal :=
              by rw [Finset.sum_comm]
          _ ≤ ((2 ^ K lam : ℕ) : ℝ)⁻¹ * ∑ _sk'' ∈ bitStringsLe (Ldk lam), (1 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun sk'' _ => sum_decCheckList_le_one dec sk'' (K lam) cts)
                (by positivity)
          _ = ((bitStringsLe (Ldk lam)).card : ℝ) / (2 : ℝ) ^ K lam := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← div_eq_inv_mul]; push_cast; rfl
          _ ≤ (1 / 2 : ℝ) ^ lam := by
              have hlt := card_bitStringsLe_lt (Ldk lam)
              have hpow : (2 : ℝ) ^ (Ldk lam + 1) * (2 : ℝ) ^ lam ≤ (2 : ℝ) ^ K lam := by
                rw [← pow_add]
                exact pow_le_pow_right₀ (by norm_num) (by dsimp [K]; omega)
              have hcardR : ((bitStringsLe (Ldk lam)).card : ℝ) ≤ (2 : ℝ) ^ (Ldk lam + 1) := by
                exact_mod_cast hlt.le
              rw [one_div, inv_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K lam)]
              have hinv : ((2 : ℝ) ^ lam)⁻¹ * (2 : ℝ) ^ K lam ≥ (2 : ℝ) ^ (Ldk lam + 1) := by
                rw [ge_iff_le, ← div_eq_inv_mul, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ lam)]
                exact hpow
              linarith
      have hks_le (ks : List Bool) :
          ((BitString.uniformList (K lam)).bind fun m =>
            (encBitList enc (ek ks) (List.replicate (K lam) false)).bind fun cts =>
              D.evalBit (encPair encUnary (encPair encBits (encList encBits))
                (lam, (m, cts)))) true ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
        rw [PMF.bind_comm, PMF.bind_apply]
        calc ∑' cts, _ * _ ≤ ∑' cts,
                encBitList enc (ek ks) (List.replicate (K lam) false) cts *
                ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
              refine tsum_le_tsum fun cts => mul_le_mul_of_nonneg_left ?_ zero_le
              exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).mpr
                (hks_cts ks cts)
          _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      have hall :
          ((gen.eval (encUnary lam)).bind fun ks =>
            (BitString.uniformList (K lam)).bind fun m =>
              (encBitList enc (ek ks) (List.replicate (K lam) false)).bind fun cts =>
                D.evalBit (encPair encUnary (encPair encBits (encList encBits))
                  (lam, (m, cts)))) true ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
        rw [PMF.bind_apply]
        calc ∑' ks, _ * _ ≤ ∑' ks, gen.eval (encUnary lam) ks *
                ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) :=
              tsum_le_tsum fun ks => mul_le_mul_of_nonneg_left (hks_le ks) zero_le
          _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ lam) := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hall
    have hgap := hmulti K hK_pt hK_ge D
    have hsum_negl := hgap.add (negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1))
    intro deg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsum_negl deg)
      (Filter.Eventually.of_forall fun _ => zero_le)
      (Filter.Eventually.of_forall fun lam => mul_le_mul_of_nonneg_left ?_ zero_le)
    dsimp only [Pi.add_apply]
    rw [hreal_eq lam, ← NNReal.coe_le_coe]
    have htoR : ∀ a : ENNReal, (a.toNNReal : ℝ) = a.toReal := fun _ => rfl
    simp only [NNReal.coe_add, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      htoR, Real.coe_toNNReal _ (abs_nonneg _)]
    linarith [le_abs_self
      ((((gen.eval (encUnary lam)).bind fun ks =>
          (BitString.uniformList (K lam)).bind fun m =>
            (encBitList enc (ek ks) m).bind fun cts =>
              D.evalBit (encPair encUnary (encPair encBits (encList encBits))
                (lam, (m, cts)))) true).toReal -
       (((gen.eval (encUnary lam)).bind fun ks =>
          (BitString.uniformList (K lam)).bind fun m =>
            (encBitList enc (ek ks) (List.replicate (K lam) false)).bind fun cts =>
              D.evalBit (encPair encUnary (encPair encBits (encList encBits))
                (lam, (m, cts)))) true).toReal), hfake_le lam]

/-- Every IND-CPA secure `QCCCSKE` yields a `QEFIDPair`. -/
theorem QCCCSKE.exists_qefidPair (S : QCCCSKE) : Nonempty QEFIDPair :=
  exists_qefidPair_of_multiBit S.gen S.enc S.dec id id
    (ComputableInPolyTime.id' (encIn := encBits)) (ComputableInPolyTime.id' (encIn := encBits))
    (fun b => S.correct (fun _ => [b]) (polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ => by simp⟩))
    (fun K hK hge A => S.indCpa_multiBit K hK hge A)

/-- Every IND-CPA secure `QCCCSKE` yields an `EVOWPuzz` (`STOC:KhuTom24`, `C:ChuGolGra24`). -/
theorem QCCCSKE.exists_evowPuzz (S : QCCCSKE) : Nonempty EVOWPuzz :=
  exists_evowPuzz_of_multiBit S.gen S.enc S.dec id id
    (ComputableInPolyTime.id' (encIn := encBits)) (ComputableInPolyTime.id' (encIn := encBits))
    (fun b => S.correct (fun _ => [b]) (polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ => by simp⟩))
    (fun K hK hge A => S.indCpa_multiBit K hK hge A)

/-- Every IND-CPA secure `QCCCPKE` yields a `QEFIDPair`. -/
theorem QCCCPKE.exists_qefidPair (S : QCCCPKE) : Nonempty QEFIDPair :=
  exists_qefidPair_of_multiBit S.gen S.enc S.dec unframe dropFrame
    ComputableInPolyTime.unframe ComputableInPolyTime.dropFrame
    (fun b => S.correct (fun _ => [b]) (polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ => by simp⟩))
    (fun K hK hge A => S.indCpa_multiBit K hK hge A)

/-- Every IND-CPA secure `QCCCPKE` yields an `EVOWPuzz` (`STOC:KhuTom24`, `C:ChuGolGra24`). -/
theorem QCCCPKE.exists_evowPuzz (S : QCCCPKE) : Nonempty EVOWPuzz :=
  exists_evowPuzz_of_multiBit S.gen S.enc S.dec unframe dropFrame
    ComputableInPolyTime.unframe ComputableInPolyTime.dropFrame
    (fun b => S.correct (fun _ => [b]) (polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ => by simp⟩))
    (fun K hK hge A => S.indCpa_multiBit K hK hge A)

end Papers.arxiv_2506_19542
