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

public import Papers.arxiv_2506_19542.EncryptionReductions
import Papers.arxiv_2506_19542.ClassicalQPTLoop
import Papers.arxiv_2506_19542.ImplicationsHelpers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Bind

/-!
# Single-Bit to Multi-Bit IND-CPA Upgrade for QCCC PKE and Post-Quantum Classical PKE

This module upgrades any single-bit IND-CPA secure public-key encryption scheme (whose single-bit
ciphertext distributions for `false` and `true` are computationally indistinguishable against
uniform QPT adversaries) to a full multi-bit IND-CPA secure `QCCCPKE` (or `ClassicalPKE` when the
algorithms are classical strict-PPT) via bit-by-bit independent encryption and a uniform QPT
single-index hybrid reduction.

## Main definitions

* `decBitList`: bit-by-bit independent decryption distribution over a list of single-bit
  ciphertexts.

## Main results

* `exists_decBitListQPT`: uniform `ClassicalQPT` realization of `decBitList`.
* `decBitList_err_le`: union bound on bit-by-bit decryption error.
* `QCCCPKE.ofSingleBit`: upgrades any single-bit IND-CPA secure QCCC PKE to a full multi-bit
  `QCCCPKE`.
* `ClassicalPKE.ofSingleBit`: upgrades any single-bit IND-CPA secure classical PPT PKE to a full
  multi-bit post-quantum `ClassicalPKE`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped NNReal BigOperators

/-! ### Bit-by-Bit Decryption Kernel and Union Bound -/

/-- Independent bit-by-bit decryption of a ciphertext list `cts` under secret key `sk`. -/
@[expose] noncomputable def decBitList (dec1 : ClassicalQPT) (sk : List Bool) :
    List (List Bool) → PMF (List Bool)
  | [] => PMF.pure []
  | ct :: cts =>
    (dec1.evalBit (encPair encBits encBits (sk, ct))).bind fun b =>
      (decBitList dec1 sk cts).map (b :: ·)

/-- Append law for `decBitList`. -/
theorem decBitList_append (dec1 : ClassicalQPT) (sk : List Bool) (c₁ c₂ : List (List Bool)) :
    decBitList dec1 sk (c₁ ++ c₂) =
      (decBitList dec1 sk c₁).bind fun m₁ => (decBitList dec1 sk c₂).map (m₁ ++ ·) := by
  induction c₁ with
  | nil =>
    rw [List.nil_append, decBitList, PMF.pure_bind]
    exact (PMF.map_id _).symm
  | cons c cs ih =>
    simp only [List.cons_append, decBitList, ih, PMF.bind_bind, PMF.map_bind, PMF.bind_map]
    congr 1; funext b
    congr 1; funext m₁
    rw [PMF.map_comp]; rfl

/-- Length of `encList encBits l` dominates `l.length` and every element length. -/
private theorem length_le_encList_bits (l : List (List Bool)) :
    l.length ≤ (encList encBits l).length ∧ ∀ w ∈ l, w.length ≤ (encList encBits l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a as ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons, encBits_apply]
    refine ⟨by omega, fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · omega
    · have := ih.2 w hw; omega

/-- Uniform `ClassicalQPT` evaluating `decBitList dec1 sk cts` on input
`encPair encBits encBits (sk, encList encBits cts)`. -/
theorem exists_decBitListQPT (dec1 : ClassicalQPT) :
    ∃ Q : ClassicalQPT, ∀ (sk : List Bool) (cts : List (List Bool)),
      Q.eval (encPair encBits encBits (sk, encList encBits cts)) = decBitList dec1 sk cts := by
  obtain ⟨cw, dw, hpbW⟩ := exists_poly_bound dec1.polyTime_width
  let W (n : ℕ) : ℕ := cw * (3 * n + 2) ^ dw
  have hW_pt : ComputableInPolyTime W encUnary encUnary :=
    (ComputableInPolyTime.const cw).unary_mul'
      ((ComputableInPolyTime.unary_pow dw).comp
        (((ComputableInPolyTime.const 3).unary_mul'
          (ComputableInPolyTime.id' (encIn := encUnary))).unary_add' (.const 2)))
  let decList : Decoder (encList encBits) := Decoder.list Decoder.bits
  let step (x : List Bool) (acc : List Bool) : WordOracleComp DeviceOp (List Bool) :=
    let sk := unframe x
    let cts := (decList.decode (dropFrame x)).take (dropFrame x).length
    let inp := encPair encBits encBits (sk, cts.getD acc.length [])
    do
      let out ← shiftProgram 0 (dec1.width inp.length) (dec1.program inp)
      (fun _ => acc ++ [out.headD false]) <$> resetRange 0 (W x.length)
  let prog (x : List Bool) : WordOracleComp DeviceOp (List Bool) :=
    let cts := (decList.decode (dropFrame x)).take (dropFrame x).length
    OracleComp.iterate cts.length (step x) []
  have hprog_pt : IsOraclePPTOn (Operation := DeviceOp) encBits encBits prog := by
    have hid := ComputableInPolyTime.id' (encIn := encBits)
    have hcts0 : ComputableInPolyTime
        (fun x : List Bool => (decList.decode (dropFrame x)).take (dropFrame x).length)
        encBits (encList encBits) :=
      ComputableInPolyTime.listTakeWithInput
        (decList.computableInPolyTime.comp ComputableInPolyTime.dropFrame)
        (ComputableInPolyTime.length_bits.comp ComputableInPolyTime.dropFrame)
    have hstep_pt : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encBits) encBits
        (fun p : List Bool × List Bool => step p.1 p.2) := by
      have hx := ComputableInPolyTime.fst encBits encBits
      have hacc := ComputableInPolyTime.snd encBits encBits
      have hsk := ComputableInPolyTime.unframe.comp hx
      have hcts := hcts0.comp hx
      have hct := ComputableInPolyTime.listGetDWithInput hcts
        (ComputableInPolyTime.length_bits.comp hacc) []
      have hinp := ComputableInPolyTime.encoding_comp (hsk.prod hct)
      have h1 := isOraclePPTOn_shiftProgram dec1.oraclePPT hinp (.const 0)
        (dec1.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp))
      have hp1 := ComputableInPolyTime.fst (encPair encBits encBits) encBits
      have h2 := isOraclePPTOn_resetRange (.const 0)
        (hW_pt.comp (ComputableInPolyTime.length_bits.comp (hx.comp hp1)))
      have happ : ComputableInPolyTime
          (fun r : ((List Bool × List Bool) × List Bool) × Unit =>
            r.1.1.2 ++ [r.1.2.headD false])
          (encPair (encPair (encPair encBits encBits) encBits) encUnit) encBits := by
        have hr := ComputableInPolyTime.fst (encPair (encPair encBits encBits) encBits) encUnit
        have ha' := hacc.comp ((ComputableInPolyTime.fst (encPair encBits encBits) encBits).comp hr)
        have hout := (ComputableInPolyTime.snd (encPair encBits encBits) encBits).comp hr
        have hb := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hout
        have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
        exact ComputableInPolyTime.bitsAppend ha' (hsing.comp hb)
      exact h1.bind_with (h2.map_with happ)
    exact IsOraclePPTOn.iterateWith_of_bounded_growth (Operation := DeviceOp)
      (input := encBits) (stateEncoding := encBits)
      (count := fun x => ((decList.decode (dropFrame x)).take (dropFrame x).length).length)
      (initial := fun _ => []) (step := step)
      ((ComputableInPolyTime.length encBits).comp hcts0) (.const []) hstep_pt
      (PolyBounded.const 1)
      (fun x acc next hnext => by
        dsimp only [step] at hnext
        obtain ⟨out, -, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨_, -, hrest⟩ := OracleComp.mem_supportWith_map_iff.mp hrest
        subst hrest
        simp [encBits_apply])
  obtain ⟨Q, hQ⟩ := exists_classicalQPT_ofOraclePPTOn W hW_pt prog hprog_pt
  refine ⟨Q, fun sk cts => ?_⟩
  set x := encPair encBits encBits (sk, encList encBits cts)
  have huf : unframe x = sk := unframe_encPair_encBits encBits _ _
  have hdf : dropFrame x = encList encBits cts := dropFrame_encPair_encBits encBits _ _
  have hdec : (decList.decode (dropFrame x)).take (dropFrame x).length = cts := by
    rw [hdf, decList.decode_enc cts, List.take_of_length_le (length_le_encList_bits cts).1]
  have hw_le (ct : List Bool) (hct : ct ∈ cts) :
      dec1.width (encPair encBits encBits (sk, ct)).length ≤ W x.length := by
    have h1 := hpbW (encPair encBits encBits (sk, ct)).length
    rw [encUnary_apply, List.length_replicate] at h1
    have hskL : sk.length ≤ x.length := by rw [← huf]; exact length_unframe_le x
    have hctL : ct.length ≤ x.length := by
      have h2 := (length_le_encList_bits cts).2 ct hct
      have h3 : (encList encBits cts).length ≤ x.length := by
        simp only [x, length_encPair, encBits_apply]; omega
      omega
    have hlen : (encPair encBits encBits (sk, ct)).length + 1 ≤ 3 * x.length + 2 := by
      simp only [length_encPair, encBits_apply]; omega
    exact le_trans h1 (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left hlen dw))
  have hloop : ∀ r (hr : r ≤ cts.length),
      ProbOracleComp.runWith (qHandler (W x.length))
        (OracleComp.iterate r (step x) []) (zeroDevice (W x.length)) =
      (decBitList dec1 sk (cts.take r)).map (fun bs => (bs, zeroDevice (W x.length))) := by
    intro r
    induction r with
    | zero => intro _; simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, decBitList]
    | succ r ih =>
      intro hr
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih (by omega), PMF.bind_map]
      have htake_succ : cts.take (r + 1) = cts.take r ++ [cts[r]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
      rw [htake_succ, decBitList_append, PMF.map_bind]
      refine pmf_bind_congr_support _ _ _ fun bs hbs => ?_
      have hlen_bs : bs.length = r := by
        have hlen_gen : ∀ (l : List (List Bool)) (m : List Bool),
            m ∈ (decBitList dec1 sk l).support → m.length = l.length := by
          intro l
          induction l with
          | nil =>
            intro m hm
            simp only [decBitList, PMF.mem_support_pure_iff] at hm
            subst hm; rfl
          | cons c cs ihl =>
            intro m hm
            rw [decBitList, PMF.mem_support_bind_iff] at hm
            obtain ⟨b, -, hm⟩ := hm
            rw [PMF.mem_support_map_iff] at hm
            obtain ⟨m', hm', rfl⟩ := hm
            simp [ihl m' hm']
        have := hlen_gen (cts.take r) bs hbs
        simpa [List.length_take_of_le (show r ≤ cts.length by omega)] using this
      dsimp only [Function.comp_apply, step]
      rw [huf, hdec, hlen_bs]
      have hget : cts.getD r [] = cts[r] := by
        simp [List.getD_eq_getElem?_getD, show r < cts.length by omega]
      rw [hget, ProbOracleComp.runWith_bind]
      have hstep_reset (p : List Bool × DeviceState (W x.length) Unit Unit) :
          ProbOracleComp.runWith (qHandler (W x.length))
            ((fun _ => bs ++ [p.1.headD false]) <$> resetRange 0 (W x.length)) p.2 =
          PMF.pure (bs ++ [p.1.headD false], zeroDevice (W x.length)) := by
        rw [ProbOracleComp.runWith_map, runWith_resetRange_eq_zeroDevice, pmf_map_pure]; rfl
      simp_rw [hstep_reset]
      rw [show (fun p : List Bool × DeviceState (W x.length) Unit Unit =>
            PMF.pure (bs ++ [p.1.headD false], zeroDevice (W x.length))) =
          PMF.pure ∘ (fun b : Bool => (bs ++ [b], zeroDevice (W x.length))) ∘
            (fun w : List Bool => w.headD false) ∘ Prod.fst from rfl,
        PMF.bind_pure_comp, ← PMF.map_comp, ← PMF.map_comp,
        runWith_shiftProgram_zero_classical_eval dec1 _ (hw_le cts[r] (List.getElem_mem _)),
        ← ClassicalQPT.evalBit_eq]
      simp only [decBitList, pmf_map_pure, PMF.map_comp, Function.comp_def]
      rw [show (fun b : Bool => PMF.pure [b]) = PMF.pure ∘ (fun b => [b]) from rfl,
        PMF.bind_pure_comp, PMF.map_comp]
      rfl
  have hQx := hQ x
  simp only [encBits_apply] at hQx
  rw [hQx]
  dsimp only [prog]
  rw [hdec, hloop cts.length le_rfl, List.take_length, PMF.map_comp]
  have hid : (Prod.fst ∘ fun bs : List Bool => (bs, zeroDevice (W x.length))) = id := rfl
  rw [hid, PMF.map_id]

/-- Union bound on bit-by-bit decryption error for `encBitList` + `decBitList`. -/
theorem decBitList_err_le (enc1 dec1 : ClassicalQPT) (pk sk : List Bool) (m : List Bool) :
    (((encBitList enc1 pk m).bind fun cts =>
      (decBitList dec1 sk cts).map fun m' => decide (m' ≠ m)) true).toReal ≤
    ∑ i : Fin m.length,
      (((enc1.eval (encPair encBits encBits (pk, [m[i]]))).bind fun ct =>
        (dec1.evalBit (encPair encBits encBits (sk, ct))).map fun b' =>
          decide (b' ≠ m[i])) true).toReal := by
  induction m with
  | nil => simp [encBitList_nil, decBitList]
  | cons b bs ih =>
    have hsplit :
        (((encBitList enc1 pk (b :: bs)).bind fun cts =>
          (decBitList dec1 sk cts).map fun m' => decide (m' ≠ b :: bs)) true).toReal ≤
        (((enc1.eval (encPair encBits encBits (pk, [b]))).bind fun ct =>
          (dec1.evalBit (encPair encBits encBits (sk, ct))).map fun b' =>
            decide (b' ≠ b)) true).toReal +
        (((encBitList enc1 pk bs).bind fun cts =>
          (decBitList dec1 sk cts).map fun m' => decide (m' ≠ bs)) true).toReal := by
      have heq :
          ((encBitList enc1 pk (b :: bs)).bind fun cts =>
            (decBitList dec1 sk cts).map fun m' => decide (m' ≠ b :: bs)) =
          ((enc1.eval (encPair encBits encBits (pk, [b]))).bind fun ct =>
            (dec1.evalBit (encPair encBits encBits (sk, ct))).bind fun b' =>
              (encBitList enc1 pk bs).bind fun cts =>
                (decBitList dec1 sk cts).map fun bs' =>
                  decide (b' ≠ b) || decide (bs' ≠ bs)) := by
        simp only [encBitList_cons, PMF.bind_bind, PMF.bind_map]
        congr 1; funext ct
        simp only [Function.comp_def, decBitList, PMF.map_bind]
        rw [PMF.bind_comm]
        congr 1; funext b'
        congr 1; funext cts
        rw [PMF.map_comp]
        congr 1; funext bs'
        by_cases h1 : b' = b <;> by_cases h2 : bs' = bs <;> simp [h1, h2]
      rw [heq]
      set μ1 := (enc1.eval (encPair encBits encBits (pk, [b]))).bind fun ct =>
        (dec1.evalBit (encPair encBits encBits (sk, ct))).map fun b' => decide (b' ≠ b)
      set μ2 := (encBitList enc1 pk bs).bind fun cts =>
        (decBitList dec1 sk cts).map fun bs' => decide (bs' ≠ bs)
      have hprod :
          ((enc1.eval (encPair encBits encBits (pk, [b]))).bind fun ct =>
            (dec1.evalBit (encPair encBits encBits (sk, ct))).bind fun b' =>
              (encBitList enc1 pk bs).bind fun cts =>
                (decBitList dec1 sk cts).map fun bs' =>
                  decide (b' ≠ b) || decide (bs' ≠ bs)) =
          (μ1.bind fun e1 => μ2.map fun e2 => e1 || e2) := by
        dsimp only [μ1, μ2]
        simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
        congr 1; funext ct; congr 1; funext b'; congr 1; funext cts; rw [PMF.map_comp]; rfl
      rw [hprod, PMF.bind_apply, tsum_bool]
      have h1 : (μ2.map (fun e2 => true || e2)) true = 1 := by
        rw [PMF.map_apply]; simp only [Bool.true_or, ↓reduceIte]; exact μ2.tsum_coe
      have h2 : (μ2.map (fun e2 => false || e2)) true = μ2 true := by
        simp
      rw [h1, h2, mul_one,
        ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
          (PMF.apply_ne_top _ _), ENNReal.toReal_mul]
      have hle1 : (μ1 false).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
      nlinarith [ENNReal.toReal_nonneg (a := μ2 true)]
    have hsum_eq :
        (∑ i : Fin (b :: bs).length,
          (((enc1.eval (encPair encBits encBits (pk, [(b :: bs)[i]]))).bind fun ct =>
            (dec1.evalBit (encPair encBits encBits (sk, ct))).map fun b' =>
              decide (b' ≠ (b :: bs)[i])) true).toReal) =
        (((enc1.eval (encPair encBits encBits (pk, [b]))).bind fun ct =>
          (dec1.evalBit (encPair encBits encBits (sk, ct))).map fun b' =>
            decide (b' ≠ b)) true).toReal +
        ∑ i : Fin bs.length,
          (((enc1.eval (encPair encBits encBits (pk, [bs[i]]))).bind fun ct =>
            (dec1.evalBit (encPair encBits encBits (sk, ct))).map fun b' =>
              decide (b' ≠ bs[i])) true).toReal := by
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ (f := fun i : Fin (bs.length + 1) =>
        (((enc1.eval (encPair encBits encBits (pk, [(b :: bs)[i]]))).bind fun ct =>
          (dec1.evalBit (encPair encBits encBits (sk, ct))).map fun b' =>
            decide (b' ≠ (b :: bs)[i])) true).toReal)]
      rfl
    rw [hsum_eq]; linarith

/-! ### Difference-Form Telescoping Helper -/

/-- Generalization of `negligible_hybrid_gap` where the per-index advantage
`(F lam true i true).toReal - (F lam false i true).toReal` equals `H lam (i + 1) - H lam i`
(supporting output-bit flipping when `m₀[i] = true ∧ m₁[i] = false`). -/
private theorem negligible_hybrid_diff {K : ℕ → ℕ}
    (hK_pt : ComputableInPolyTime K encUnary encUnary) (hK_ge : ∀ lam, 2 ≤ K lam)
    {H : ℕ → ℕ → ℝ} {F : ℕ → Bool → ℕ → PMF Bool} {game : ℕ → Bool → PMF Bool}
    (hgame : ∀ lam b, game lam b =
      (ProbComp.eval (ProbComp.sampleUniformInterval (K lam) (lam + 2))).bind fun j? =>
        F lam b (j?.getD 0))
    (hF_diff : ∀ lam (i : Fin (K lam)),
      (F lam true i.val true).toReal - (F lam false i.val true).toReal =
        H lam (i.val + 1) - H lam i.val)
    (hsec : Negligible fun lam =>
      Real.toNNReal |(game lam true true).toReal - (game lam false true).toReal|) :
    Negligible fun lam => Real.toNNReal |H lam (K lam) - H lam 0| := by
  have hnegl_half : Negligible (fun lam => (1 / 2 : ℝ≥0) ^ lam) :=
    negligible_geometric (by norm_num)
  have hnegl_sum : Negligible (fun lam =>
      Real.toNNReal |(game lam true true).toReal - (game lam false true).toReal| +
      (1 / 2 : ℝ≥0) ^ lam) := hsec.add hnegl_half
  have hnegl_mul := hnegl_sum.mul_polynomiallyBounded hK_pt.polynomiallyBounded
  have hsum_tele : ∀ (k : ℕ) (f : ℕ → ℝ),
      ∑ i : Fin k, (f (i.val + 1) - f i.val) = f k - f 0 := by
    intro k f
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]; ring
  have hunif : ∀ {k : ℕ} [NeZero k] (g : Fin k → PMF Bool),
      (((PMF.uniformOfFintype (Fin k)).bind g) true).toReal =
        (1 / (k : ℝ)) * ∑ i : Fin k, (g i true).toReal := by
    intro k _ g
    rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top _ _), one_div]
  refine negligible_of_le hnegl_mul fun lam => ?_
  have hKpos : 0 < K lam := by have := hK_ge lam; omega
  have : NeZero (K lam) := ⟨Nat.ne_of_gt hKpos⟩
  have herr_t := sampleUniformInterval_bind_error_le (K lam) (lam + 2)
    (fun o => F lam true (o.getD 0))
  have herr_f := sampleUniformInterval_bind_error_le (K lam) (lam + 2)
    (fun o => F lam false (o.getD 0))
  rw [← hgame lam true] at herr_t
  rw [← hgame lam false] at herr_f
  simp only [Option.getD_some] at herr_t herr_f
  have htele :
      (((PMF.uniformOfFintype (Fin (K lam))).bind fun i => F lam true i.val) true).toReal -
      (((PMF.uniformOfFintype (Fin (K lam))).bind fun i => F lam false i.val) true).toReal =
        (1 / (K lam : ℝ)) * (H lam (K lam) - H lam 0) := by
    rw [hunif, hunif, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_congr rfl fun i _ => hF_diff lam i, hsum_tele]
  have hdiff_le :
      |(1 / (K lam : ℝ)) * (H lam (K lam) - H lam 0)| ≤
        |(game lam true true).toReal - (game lam false true).toReal| + (1 / 2 : ℝ) ^ lam := by
    rw [← htele]
    have hpow2 : (1 / 2 : ℝ) ^ (lam + 2) + (1 / 2 : ℝ) ^ (lam + 2) ≤ (1 / 2 : ℝ) ^ lam := by
      have : (1 / 2 : ℝ) ^ (lam + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ lam := by ring
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ lam := by positivity
      linarith
    have h1 := abs_sub_le
      (((PMF.uniformOfFintype (Fin (K lam))).bind fun i => F lam true i.val) true).toReal
      (game lam true true).toReal
      (((PMF.uniformOfFintype (Fin (K lam))).bind fun i => F lam false i.val) true).toReal
    have h2 := abs_sub_le (game lam true true).toReal (game lam false true).toReal
      (((PMF.uniformOfFintype (Fin (K lam))).bind fun i => F lam false i.val) true).toReal
    rw [abs_sub_comm (game lam true true).toReal] at herr_t
    linarith
  have hKR : (0 : ℝ) < (K lam : ℝ) := by exact_mod_cast hKpos
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (K lam : ℝ)), one_div,
    inv_mul_le_iff₀ hKR] at hdiff_le
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal _ (abs_nonneg _), Real.coe_toNNReal _ (abs_nonneg _)]
  linarith

/-! ### Single-Bit to Multi-Bit IND-CPA Upgrade for `QCCCPKE` -/

/-- Upgrading any single-bit IND-CPA secure QCCC PKE `(gen, enc1, dec1)` to a full multi-bit
IND-CPA secure `QCCCPKE` via bit-by-bit independent encryption and a uniform QPT single-index
hybrid reduction. -/
theorem QCCCPKE.ofSingleBit (gen enc1 dec1 : ClassicalQPT)
    (hcorr : ∀ b : Bool, Negligible fun lam =>
      (((gen.eval (encUnary lam)).bind fun pksk =>
        (enc1.eval (encPair encBits encBits (unframe pksk, [b]))).bind fun ct =>
          (dec1.evalBit (encPair encBits encBits (dropFrame pksk, ct))).map fun b' =>
            decide (b' ≠ b)) true).toNNReal)
    (hind : ∀ D : ClassicalQPT, Negligible fun lam =>
      Real.toNNReal
        |(((gen.eval (encUnary lam)).bind fun pksk =>
            (enc1.eval (encPair encBits encBits (unframe pksk, [true]))).bind fun ct =>
              D.evalBit (encPair encUnary (encPair encBits encBits)
                (lam, (unframe pksk, ct)))) true).toReal -
         (((gen.eval (encUnary lam)).bind fun pksk =>
            (enc1.eval (encPair encBits encBits (unframe pksk, [false]))).bind fun ct =>
              D.evalBit (encPair encUnary (encPair encBits encBits)
                (lam, (unframe pksk, ct)))) true).toReal|) :
    ∃ S : QCCCPKE,
      S.gen = gen ∧
      (∀ pk m, S.enc.eval (encPair encBits encBits (pk, m)) =
        (encBitList enc1 pk m).map (encList encBits)) ∧
      (∀ sk cts, S.dec.eval (encPair encBits encBits (sk, encList encBits cts)) =
        decBitList dec1 sk cts) := by
  obtain ⟨Qenc, hQenc⟩ := exists_encBitListQPT enc1
  obtain ⟨Qdec, hQdec⟩ := exists_decBitListQPT dec1
  let scheme : QCCCPKEScheme := { gen := gen, enc := Qenc, dec := Qdec }
  have hS_corr : scheme.IsCorrect := by
    intro msg hmsg
    have hsum_neg : Negligible fun lam =>
        ((msg lam).length : ℝ≥0) *
          ((((gen.eval (encUnary lam)).bind fun pksk =>
            (enc1.eval (encPair encBits encBits (unframe pksk, [false]))).bind fun ct =>
              (dec1.evalBit (encPair encBits encBits (dropFrame pksk, ct))).map fun b' =>
                decide (b' ≠ false)) true).toNNReal +
           (((gen.eval (encUnary lam)).bind fun pksk =>
            (enc1.eval (encPair encBits encBits (unframe pksk, [true]))).bind fun ct =>
              (dec1.evalBit (encPair encBits encBits (dropFrame pksk, ct))).map fun b' =>
                decide (b' ≠ true)) true).toNNReal) :=
      ((hcorr false).add (hcorr true)).polynomiallyBounded_mul hmsg
    refine negligible_of_le hsum_neg fun lam => ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    change (((gen.eval (encUnary lam)).bind fun pksk =>
        (Qenc.eval (encPair encBits encBits (unframe pksk, msg lam))).bind fun ct =>
          (Qdec.eval (encPair encBits encBits (dropFrame pksk, ct))).map fun m' =>
            decide (m' ≠ msg lam)) true).toReal ≤ _
    have hrew (pksk : List Bool) :
        ((Qenc.eval (encPair encBits encBits (unframe pksk, msg lam))).bind fun ct =>
          (Qdec.eval (encPair encBits encBits (dropFrame pksk, ct))).map fun m' =>
            decide (m' ≠ msg lam)) =
        ((encBitList enc1 (unframe pksk) (msg lam)).bind fun cts =>
          (decBitList dec1 (dropFrame pksk) cts).map fun m' => decide (m' ≠ msg lam)) := by
      rw [hQenc, PMF.bind_map]
      congr 1; funext cts; exact congrArg (PMF.map _) (hQdec (dropFrame pksk) cts)
    simp_rw [hrew]
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    have hpt (pksk : List Bool) :
        (gen.eval (encUnary lam) pksk *
          ((encBitList enc1 (unframe pksk) (msg lam)).bind fun cts =>
            (decBitList dec1 (dropFrame pksk) cts).map fun m' =>
              decide (m' ≠ msg lam)) true).toReal ≤
        ∑ i : Fin (msg lam).length,
          (gen.eval (encUnary lam) pksk).toReal *
            (((enc1.eval (encPair encBits encBits (unframe pksk, [(msg lam)[i]]))).bind fun ct =>
              (dec1.evalBit (encPair encBits encBits (dropFrame pksk, ct))).map fun b' =>
                decide (b' ≠ (msg lam)[i])) true).toReal := by
      rw [ENNReal.toReal_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (decBitList_err_le enc1 dec1 (unframe pksk) (dropFrame pksk) (msg lam))
        ENNReal.toReal_nonneg
    have hsum_bd (b : Bool) :
        (∑' pksk, (gen.eval (encUnary lam) pksk).toReal *
          (((enc1.eval (encPair encBits encBits (unframe pksk, [b]))).bind fun ct =>
            (dec1.evalBit (encPair encBits encBits (dropFrame pksk, ct))).map fun b' =>
              decide (b' ≠ b)) true).toReal) =
        (((gen.eval (encUnary lam)).bind fun pksk =>
          (enc1.eval (encPair encBits encBits (unframe pksk, [b]))).bind fun ct =>
            (dec1.evalBit (encPair encBits encBits (dropFrame pksk, ct))).map fun b' =>
              decide (b' ≠ b)) true).toReal := by
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      exact tsum_congr fun _ => ENNReal.toReal_mul.symm
    have hsumm (f : List Bool → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
        Summable fun pksk => (gen.eval (encUnary lam) pksk).toReal * f pksk :=
      Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (hf0 a))
        (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf1 a))
        (summable_pmf_toReal _)
    have hpmf_le1 : ∀ (ν : PMF Bool), (ν true).toReal ≤ 1 := fun ν =>
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
    have hs_lhs : Summable fun pksk =>
        (gen.eval (encUnary lam) pksk *
          ((encBitList enc1 (unframe pksk) (msg lam)).bind fun cts =>
            (decBitList dec1 (dropFrame pksk) cts).map fun m' =>
              decide (m' ≠ msg lam)) true).toReal := by
      simp_rw [ENNReal.toReal_mul]
      exact hsumm _ (fun _ => ENNReal.toReal_nonneg) (fun _ => hpmf_le1 _)
    have hs_i (i : Fin (msg lam).length) : Summable fun pksk =>
        (gen.eval (encUnary lam) pksk).toReal *
          (((enc1.eval (encPair encBits encBits (unframe pksk, [(msg lam)[i]]))).bind fun ct =>
            (dec1.evalBit (encPair encBits encBits (dropFrame pksk, ct))).map fun b' =>
              decide (b' ≠ (msg lam)[i])) true).toReal :=
      hsumm _ (fun _ => ENNReal.toReal_nonneg) (fun _ => hpmf_le1 _)
    have hle1 := Summable.tsum_le_tsum hpt hs_lhs (summable_sum fun i _ => hs_i i)
    rw [Summable.tsum_finsetSum (fun i _ => hs_i i)] at hle1
    refine le_trans hle1 ?_
    have hterm_i (i : Fin (msg lam).length) :
        (∑' pksk, (gen.eval (encUnary lam) pksk).toReal *
          (((enc1.eval (encPair encBits encBits (unframe pksk, [(msg lam)[i]]))).bind fun ct =>
            (dec1.evalBit (encPair encBits encBits (dropFrame pksk, ct))).map fun b' =>
              decide (b' ≠ (msg lam)[i])) true).toReal) ≤
        (((gen.eval (encUnary lam)).bind fun pksk =>
          (enc1.eval (encPair encBits encBits (unframe pksk, [false]))).bind fun ct =>
            (dec1.evalBit (encPair encBits encBits (dropFrame pksk, ct))).map fun b' =>
              decide (b' ≠ false)) true).toReal +
        (((gen.eval (encUnary lam)).bind fun pksk =>
          (enc1.eval (encPair encBits encBits (unframe pksk, [true]))).bind fun ct =>
            (dec1.evalBit (encPair encBits encBits (dropFrame pksk, ct))).map fun b' =>
              decide (b' ≠ true)) true).toReal := by
      rw [hsum_bd]
      cases (msg lam)[i] <;> linarith [ENNReal.toReal_nonneg (a :=
        ((gen.eval (encUnary lam)).bind fun pksk =>
        (enc1.eval (encPair encBits encBits (unframe pksk, [false]))).bind fun ct =>
          (dec1.evalBit (encPair encBits encBits (dropFrame pksk, ct))).map fun b' =>
            decide (b' ≠ false)) true), ENNReal.toReal_nonneg (a :=
              ((gen.eval (encUnary lam)).bind fun pksk =>
        (enc1.eval (encPair encBits encBits (unframe pksk, [true]))).bind fun ct =>
          (dec1.evalBit (encPair encBits encBits (dropFrame pksk, ct))).map fun b' =>
            decide (b' ≠ true)) true)]
    calc ∑ i : Fin (msg lam).length, _
        ≤ ∑ _i : Fin (msg lam).length, _ := Finset.sum_le_sum fun i _ => hterm_i i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS_ind : scheme.IsIndCpaSecure := by
    intro A
    obtain ⟨cg, dg, hlenG⟩ := gen.exists_output_length_bound
    obtain ⟨cch, dch, hlenCh⟩ := A.chooseChallenge.oraclePPT.length_le
    obtain ⟨cwCh, dwCh, hpbCh⟩ := exists_poly_bound A.chooseChallenge.polyTime_width
    obtain ⟨cwE, dwE, hpbE⟩ := exists_poly_bound Qenc.polyTime_width
    obtain ⟨ceO, deO, hlenE⟩ := Qenc.exists_output_length_bound
    obtain ⟨cwF, dwF, hpbF⟩ := exists_poly_bound A.finish.polyTime_width
    let pkB (lam : ℕ) : ℕ := cg * (lam + 1) ^ dg
    let K (lam : ℕ) : ℕ := max 2 (cch * (2 * (2 * lam + 1 + pkB lam) + 2) ^ dch)
    have hK_pt : ComputableInPolyTime K encUnary encUnary := by
      have hl := ComputableInPolyTime.id' (encIn := encUnary)
      have hpkB := (ComputableInPolyTime.const cg).unary_mul'
        ((ComputableInPolyTime.unary_pow dg).comp (hl.unary_add' (.const 1)))
      have harg := ((ComputableInPolyTime.const 2).unary_mul'
        ((((ComputableInPolyTime.const 2).unary_mul' hl).unary_add' (.const 1)).unary_add'
          hpkB)).unary_add' (.const 2)
      exact ComputableInPolyTime.unary_max.comp
        ((ComputableInPolyTime.const 2).prod
          ((ComputableInPolyTime.const cch).unary_mul'
            ((ComputableInPolyTime.unary_pow dch).comp harg)))
    let wChB (L : ℕ) : ℕ := cwCh * (2 * (3 * L + 1) + 2) ^ dwCh
    let chB (L : ℕ) : ℕ := cch * (2 * (3 * L + 1) + 2) ^ dch
    let encInB (L : ℕ) : ℕ := 2 * L + 1 + chB L
    let wEncB (L : ℕ) : ℕ := cwE * (encInB L + 1) ^ dwE
    let encOutB (L : ℕ) : ℕ := ceO * (encInB L + 1) ^ deO
    let ctsB (L : ℕ) : ℕ := 2 * encOutB L + (2 * L + 1)
    let finInB (L : ℕ) : ℕ := 2 * ctsB L + 1 + chB L
    let wFinB (L : ℕ) : ℕ := cwF * (2 * finInB L + 1 + wChB L + 1) ^ dwF
    let W (L : ℕ) : ℕ := max (wChB L + wEncB L) (wFinB L)
    have hW_pt : ComputableInPolyTime W encUnary encUnary := by
      have hL := ComputableInPolyTime.id' (encIn := encUnary)
      have h3L := ((ComputableInPolyTime.const 2).unary_mul'
        (((ComputableInPolyTime.const 3).unary_mul' hL).unary_add' (.const 1))).unary_add'
          (.const 2)
      have hwCh := (ComputableInPolyTime.const cwCh).unary_mul'
        ((ComputableInPolyTime.unary_pow dwCh).comp h3L)
      have hch := (ComputableInPolyTime.const cch).unary_mul'
        ((ComputableInPolyTime.unary_pow dch).comp h3L)
      have heIn := (((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1)).unary_add'
        hch
      have hwE := (ComputableInPolyTime.const cwE).unary_mul'
        ((ComputableInPolyTime.unary_pow dwE).comp (heIn.unary_add' (.const 1)))
      have heOut := (ComputableInPolyTime.const ceO).unary_mul'
        ((ComputableInPolyTime.unary_pow deO).comp (heIn.unary_add' (.const 1)))
      have hcts := ((ComputableInPolyTime.const 2).unary_mul' heOut).unary_add'
        (((ComputableInPolyTime.const 2).unary_mul' hL).unary_add' (.const 1))
      have hfIn := (((ComputableInPolyTime.const 2).unary_mul' hcts).unary_add'
        (.const 1)).unary_add' hch
      have hwF := (ComputableInPolyTime.const cwF).unary_mul'
        ((ComputableInPolyTime.unary_pow dwF).comp
          (((((ComputableInPolyTime.const 2).unary_mul' hfIn).unary_add' (.const 1)).unary_add'
            hwCh).unary_add' (.const 1)))
      exact ComputableInPolyTime.unary_max.comp ((hwCh.unary_add' hwE).prod hwF)
    let decIn := Decoder.pair Decoder.unary (Decoder.pair Decoder.bits Decoder.bits)
    let prog (x : List Bool) : WordOracleComp DeviceOp (List Bool) :=
      let (lam, (pk, ctStar)) := decIn.decode x
      do
        let j? ← ProbOracleComp.sample (ProbComp.sampleUniformInterval (K lam) (lam + 2))
        let j := j?.getD 0
        let cls0 := encPair encUnary encBits (lam, pk)
        let chOut ← shiftProgram 0 (A.chooseChallenge.width cls0.length 0)
          (A.chooseChallenge.program (cls0, 0))
        let qc := A.chooseChallenge.outWidth cls0.length 0
        resetRange qc (W x.length - qc)
        let m₀ := unframe chOut
        let rest := dropFrame chOut
        let m₁ := unframe rest
        let cls' := dropFrame rest
        if m₀.length == m₁.length && decide (j < m₀.length) &&
            (m₀.getD j false != m₁.getD j false) then
          let inpL := encPair encBits encBits (pk, m₁.take j)
          let outL ← shiftProgram qc (Qenc.width inpL.length) (Qenc.program inpL)
          resetRange qc (W x.length - qc)
          let inpR := encPair encBits encBits (pk, m₀.drop (j + 1))
          let outR ← shiftProgram qc (Qenc.width inpR.length) (Qenc.program inpR)
          resetRange qc (W x.length - qc)
          let finIn := encPair encBits encBits (outL ++ frame ctStar ++ outR, cls')
          let finOut ← shiftProgram 0 (A.finish.width finIn.length qc)
            (A.finish.program (finIn, qc))
          pure [if m₀.getD j false then !(finOut.headD false) else finOut.headD false]
        else
          pure [false]
    have hprog_pt : IsOraclePPTOn (Operation := DeviceOp) encBits encBits prog := by
      have hdec := decIn.computableInPolyTime
      have hlam := (ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hdec
      have hpc := (ComputableInPolyTime.snd encUnary (encPair encBits encBits)).comp hdec
      have hpk := (ComputableInPolyTime.fst encBits encBits).comp hpc
      have hct := (ComputableInPolyTime.snd encBits encBits).comp hpc
      have hcls0 := ComputableInPolyTime.encoding_comp (hlam.prod hpk)
      have hcls0L := ComputableInPolyTime.length_bits.comp hcls0
      have hqc := A.chooseChallenge.polyTime_outWidth.comp (hcls0L.prod (.const 0))
      have hsamp : IsOraclePPTOn (Operation := DeviceOp) encBits (encOption encUnary)
          (fun x => ProbOracleComp.sample (ProbComp.sampleUniformInterval
            (K (decIn.decode x).1) ((decIn.decode x).1 + 2))) :=
        (isPPTOn_sampleUniformInterval (hK_pt.comp hlam)
          (hlam.unary_add' (.const 2))).isOraclePPTOn
      -- Stage 2: run `chooseChallenge` + reset suffix.
      let e1 := encPair encBits (encOption encUnary)
      have hx1 := ComputableInPolyTime.fst encBits (encOption encUnary)
      have hj1 : ComputableInPolyTime (fun p : List Bool × Option ℕ => p.2.getD 0) e1 encUnary :=
        (ComputableInPolyTime.optionGetD encUnary).comp
          ((ComputableInPolyTime.snd encBits (encOption encUnary)).prod (.const 0))
      have hch : IsOraclePPTOn (Operation := DeviceOp) e1 encBits
          (fun p =>
            let cls0 := encPair encUnary encBits ((decIn.decode p.1).1, (decIn.decode p.1).2.1)
            shiftProgram 0 (A.chooseChallenge.width cls0.length 0)
              (A.chooseChallenge.program (cls0, 0))) :=
        isOraclePPTOn_shiftProgram A.chooseChallenge.oraclePPT ((hcls0.comp hx1).prod (.const 0))
          (.const 0) (A.chooseChallenge.polyTime_width.comp ((hcls0L.comp hx1).prod (.const 0)))
      let e2 := encPair e1 encBits
      have hp12 := ComputableInPolyTime.fst e1 encBits
      have hchOut2 := ComputableInPolyTime.snd e1 encBits
      have hx2 := hx1.comp hp12
      have hreset1 : IsOraclePPTOn (Operation := DeviceOp) e2 encUnit
          (fun p =>
            let qc := A.chooseChallenge.outWidth
              (encPair encUnary encBits ((decIn.decode p.1.1).1, (decIn.decode p.1.1).2.1)).length 0
            resetRange qc (W p.1.1.length - qc)) :=
        isOraclePPTOn_resetRange (hqc.comp hx2)
          ((hW_pt.comp (ComputableInPolyTime.length_bits.comp hx2)).unary_sub' (hqc.comp hx2))
      -- Stage 3: branch on challenge validity, encrypt prefix & suffix, run `finish`.
      let e3 := encPair e2 encUnit
      have hp23 := ComputableInPolyTime.fst e2 encUnit
      have hx3 := hx2.comp hp23
      have hj3 := hj1.comp (hp12.comp hp23)
      have hch3 := hchOut2.comp hp23
      have hm0 := ComputableInPolyTime.unframe.comp hch3
      have hrest := ComputableInPolyTime.dropFrame.comp hch3
      have hm1 := ComputableInPolyTime.unframe.comp hrest
      have hcls' := ComputableInPolyTime.dropFrame.comp hrest
      have hm0L := ComputableInPolyTime.length_bits.comp hm0
      have hm1L := ComputableInPolyTime.length_bits.comp hm1
      have hm0j := ComputableInPolyTime.bitsGetDWithInput hm0 hj3 false
      have hm1j := ComputableInPolyTime.bitsGetDWithInput hm1 hj3 false
      have hcond : ComputableInPolyTime
          (fun p : ((List Bool × Option ℕ) × List Bool) × Unit =>
            let m₀ := unframe p.1.2
            let m₁ := unframe (dropFrame p.1.2)
            let j := p.1.1.2.getD 0
            m₀.length == m₁.length && decide (j < m₀.length) &&
              (m₀.getD j false != m₁.getD j false)) e3 encBool := by
        have hbne : ComputableInPolyTime
            (fun p : ((List Bool × Option ℕ) × List Bool) × Unit =>
              (unframe p.1.2).getD (p.1.1.2.getD 0) false !=
                (unframe (dropFrame p.1.2)).getD (p.1.1.2.getD 0) false) e3 encBool := by
          have hite := ComputableInPolyTime.ite' hm0j
            (ComputableInPolyTime.bool_not.comp hm1j) hm1j
          convert hite using 1
          funext p
          have haux (a b : Bool) : (a != b) = if a = true then !b else b := by
            cases a <;> cases b <;> rfl
          exact haux _ _
        exact ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp ((hm0L.beq hm1L).prod (hj3.unary_lt' hm0L))).prod
            hbne)
      have htrue : IsOraclePPTOn (Operation := DeviceOp) e3 encBits
          (fun p =>
            let (_, (pk, ctStar)) := decIn.decode p.1.1.1
            let j := p.1.1.2.getD 0
            let m₀ := unframe p.1.2
            let rest := dropFrame p.1.2
            let m₁ := unframe rest
            let cls' := dropFrame rest
            let qc := A.chooseChallenge.outWidth
              (encPair encUnary encBits ((decIn.decode p.1.1.1).1, pk)).length 0
            do
              let inpL := encPair encBits encBits (pk, m₁.take j)
              let outL ← shiftProgram qc (Qenc.width inpL.length) (Qenc.program inpL)
              resetRange qc (W p.1.1.1.length - qc)
              let inpR := encPair encBits encBits (pk, m₀.drop (j + 1))
              let outR ← shiftProgram qc (Qenc.width inpR.length) (Qenc.program inpR)
              resetRange qc (W p.1.1.1.length - qc)
              let finIn := encPair encBits encBits (outL ++ frame ctStar ++ outR, cls')
              let finOut ← shiftProgram 0 (A.finish.width finIn.length qc)
                (A.finish.program (finIn, qc))
              pure [if m₀.getD j false then !(finOut.headD false) else finOut.headD false]) := by
        have hinpL := ComputableInPolyTime.encoding_comp
          ((hpk.comp hx3).prod (ComputableInPolyTime.bitsTakeWithInput hm1 hj3))
        have hencL := isOraclePPTOn_shiftProgram Qenc.oraclePPT hinpL (hqc.comp hx3)
          (Qenc.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinpL))
        let e4 := encPair e3 encBits
        have hp34 := ComputableInPolyTime.fst e3 encBits
        have houtL4 := ComputableInPolyTime.snd e3 encBits
        have hresL := isOraclePPTOn_resetRange (hqc.comp (hx3.comp hp34))
          ((hW_pt.comp (ComputableInPolyTime.length_bits.comp (hx3.comp hp34))).unary_sub'
            (hqc.comp (hx3.comp hp34)))
        let e5 := encPair e4 encUnit
        have hp45 := ComputableInPolyTime.fst e4 encUnit
        have hp35 := hp34.comp hp45
        have hinpR := ComputableInPolyTime.encoding_comp
          ((hpk.comp (hx3.comp hp35)).prod
            (ComputableInPolyTime.bitsDropWithInput (hm0.comp hp35)
              ((hj3.comp hp35).unary_add' (.const 1))))
        have hencR := isOraclePPTOn_shiftProgram Qenc.oraclePPT hinpR (hqc.comp (hx3.comp hp35))
          (Qenc.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinpR))
        let e6 := encPair e5 encBits
        have hp56 := ComputableInPolyTime.fst e5 encBits
        have houtR6 := ComputableInPolyTime.snd e5 encBits
        have hp36 := hp35.comp hp56
        have hresR := isOraclePPTOn_resetRange (hqc.comp (hx3.comp hp36))
          ((hW_pt.comp (ComputableInPolyTime.length_bits.comp (hx3.comp hp36))).unary_sub'
            (hqc.comp (hx3.comp hp36)))
        let e7 := encPair e6 encUnit
        have hp67 := ComputableInPolyTime.fst e6 encUnit
        have hp37 := hp36.comp hp67
        have houtL7 := houtL4.comp (hp45.comp (hp56.comp hp67))
        have houtR7 := houtR6.comp hp67
        have hcts7 := ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.bitsAppend houtL7 (ComputableInPolyTime.frame.comp
            (hct.comp (hx3.comp hp37)))) houtR7
        have hfinIn := ComputableInPolyTime.encoding_comp (hcts7.prod (hcls'.comp hp37))
        have hqc7 := hqc.comp (hx3.comp hp37)
        have hfin := isOraclePPTOn_shiftProgram A.finish.oraclePPT (hfinIn.prod hqc7) (.const 0)
          (A.finish.polyTime_width.comp ((ComputableInPolyTime.length_bits.comp hfinIn).prod hqc7))
        have hpost : ComputableInPolyTime
            (fun r : ((((((((List Bool × Option ℕ) × List Bool) × Unit) × List Bool) × Unit) ×
                List Bool) × Unit) × List Bool) =>
              [if (unframe r.1.1.1.1.1.1.2).getD (r.1.1.1.1.1.1.1.2.getD 0) false then
                !(r.2.headD false) else r.2.headD false])
            (encPair e7 encBits) encBits := by
          have hr1 := ComputableInPolyTime.fst e7 encBits
          have hfo := ComputableInPolyTime.snd e7 encBits
          have hbit := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
            hfo
          have hflip := ComputableInPolyTime.ite' (hm0j.comp (hp37.comp hr1))
            (ComputableInPolyTime.bool_not.comp hbit) hbit
          have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
          exact hsing.comp hflip
        exact hencL.bind_with (hresL.bind_with (hencR.bind_with (hresR.bind_with
          (hfin.bind_with hpost.isOraclePPTOn))))
      exact hsamp.bind_with (hch.bind_with (hreset1.bind_with
        (IsOraclePPTOn.cond hcond htrue (ComputableInPolyTime.const [false]).isOraclePPTOn)))
    obtain ⟨D, hD⟩ := exists_classicalQPT_ofOraclePPTOn W hW_pt prog hprog_pt
    -- Exact evaluation of `D.evalBit` on `(lam, (pk, ctStar))`.
    have hD_eval (lam : ℕ) (pk ctStar : List Bool) :
        D.evalBit (encPair encUnary (encPair encBits encBits) (lam, (pk, ctStar))) =
          (ProbComp.eval (ProbComp.sampleUniformInterval (K lam) (lam + 2))).bind fun j? =>
            let j := j?.getD 0
            (A.chooseChallenge.eval (encPair encUnary encBits (lam, pk))
              (QuantumState.zero 0)).bind fun ⟨chOut, ρc⟩ =>
              let m₀ := unframe chOut
              let rest := dropFrame chOut
              let m₁ := unframe rest
              let cls' := dropFrame rest
              if m₀.length = m₁.length ∧ j < m₀.length ∧ m₀.getD j false ≠ m₁.getD j false then
                (encBitList enc1 pk (m₁.take j)).bind fun ctsL =>
                  (encBitList enc1 pk (m₀.drop (j + 1))).bind fun ctsR =>
                    (A.finish.evalBit (encPair encBits encBits
                      (encList encBits (ctsL ++ [ctStar] ++ ctsR), cls')) ρc).map
                      fun bit => if m₀.getD j false then !bit else bit
              else
                PMF.pure false := by
      set x := encPair encUnary (encPair encBits encBits) (lam, (pk, ctStar))
      set L := x.length
      have hdecx : decIn.decode x = (lam, (pk, ctStar)) := decIn.decode_enc _
      have hlamL : lam ≤ L := by
        simp only [L, x, length_encPair, encUnary_apply, List.length_replicate,
          encBits_apply]; omega
      have hpkL : pk.length ≤ L := by
        simp only [L, x, length_encPair, encUnary_apply, List.length_replicate,
          encBits_apply]; omega
      have hctL : ctStar.length ≤ L := by
        simp only [L, x, length_encPair, encUnary_apply, List.length_replicate,
          encBits_apply]; omega
      set cls0 := encPair encUnary encBits (lam, pk)
      have hcls0L : cls0.length ≤ 3 * L + 1 := by
        simp only [cls0, length_encPair, encUnary_apply, List.length_replicate,
          encBits_apply]; omega
      have hwCh : A.chooseChallenge.width cls0.length 0 ≤ wChB L := by
        have h1 := hpbCh (cls0.length, 0)
        simp only [length_encPair, encUnary_apply, List.length_replicate] at h1
        exact le_trans h1 (Nat.mul_le_mul_left cwCh (Nat.pow_le_pow_left (by omega) dwCh))
      have hqc_le : A.chooseChallenge.outWidth cls0.length 0 ≤ wChB L :=
        le_trans (A.chooseChallenge.outWidth_le cls0.length 0) hwCh
      have hwCh_W : A.chooseChallenge.width cls0.length 0 ≤ W L :=
        le_trans hwCh (le_trans (Nat.le_add_right _ _) (le_max_left _ _))
      rw [ClassicalQPT.evalBit_eq]
      have hDx := hD x
      simp only [encBits_apply] at hDx
      rw [hDx]
      dsimp only [prog]
      simp only [hdecx]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind, PMF.map_bind,
        PMF.bind_map]
      congr 1; funext j?
      set j := j?.getD 0
      dsimp only [Function.comp_apply]
      have hzdev : zeroDevice (W L) = (QuantumState.zero 0).toDevice (by omega) := by
        apply DeviceState.ext
        · ext u v
          rw [zeroDevice_density, QuantumState.toDevice_density, QuantumState.embedPrefix_zero]
        · exact Subsingleton.elim _ _
      rw [hzdev, runWith_channel_reset_bind A.chooseChallenge cls0 hwCh_W _ (QuantumState.zero 0),
        PMF.map_bind]
      refine pmf_bind_congr_support _ _ _ fun ⟨chOut, ρc⟩ hch_supp => ?_
      dsimp only
      have hchOut_len : chOut.length ≤ chB L := by
        rw [QuantumChannelQPT.eval_eq, PMF.mem_support_map_iff] at hch_supp
        obtain ⟨⟨y, s1⟩, hrun, hy⟩ := hch_supp
        have hy' : y = chOut := congrArg Prod.fst hy
        subst hy'
        have hly := hlenCh (cls0, 0) _ (qHandler _) ((QuantumState.zero 0).toDevice _) s1 y hrun
        simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply] at hly
        exact le_trans hly (Nat.mul_le_mul_left cch (Nat.pow_le_pow_left (by omega) dch))
      set m₀ := unframe chOut
      set rest := dropFrame chOut
      set m₁ := unframe rest
      set cls' := dropFrame rest
      set qc := A.chooseChallenge.outWidth cls0.length 0
      have hm0_le : m₀.length ≤ chB L := le_trans (length_unframe_le chOut) hchOut_len
      have hm1_le : m₁.length ≤ chB L :=
        le_trans (length_unframe_le rest) (le_trans (length_dropFrame_le chOut) hchOut_len)
      have hcls'_le : cls'.length ≤ chB L :=
        le_trans (length_dropFrame_le rest) (le_trans (length_dropFrame_le chOut) hchOut_len)
      have hcond_iff :
          (m₀.length == m₁.length && decide (j < m₀.length) &&
            (m₀.getD j false != m₁.getD j false)) = true ↔
          (m₀.length = m₁.length ∧ j < m₀.length ∧ m₀.getD j false ≠ m₁.getD j false) := by
        simp [Bool.and_eq_true, bne_iff_ne, and_assoc]
      by_cases hc : m₀.length = m₁.length ∧ j < m₀.length ∧ m₀.getD j false ≠ m₁.getD j false
      · have hctrue := hcond_iff.mpr hc
        rw [ite_eq_left hctrue, ite_eq_left hc]
        set inpL := encPair encBits encBits (pk, m₁.take j)
        set inpR := encPair encBits encBits (pk, m₀.drop (j + 1))
        have hinpL_le : inpL.length ≤ encInB L := by
          simp only [inpL, length_encPair, encBits_apply, List.length_take, encInB]; omega
        have hinpR_le : inpR.length ≤ encInB L := by
          simp only [inpR, length_encPair, encBits_apply, List.length_drop, encInB]; omega
        have hwEncL : qc + Qenc.width inpL.length ≤ W L := by
          have h1 := hpbE inpL.length; rw [encUnary_apply, List.length_replicate] at h1
          have h2 : Qenc.width inpL.length ≤ wEncB L :=
            le_trans h1 (Nat.mul_le_mul_left cwE (Nat.pow_le_pow_left (by omega) dwE))
          exact le_trans (Nat.add_le_add hqc_le h2) (le_max_left _ _)
        have hwEncR : qc + Qenc.width inpR.length ≤ W L := by
          have h1 := hpbE inpR.length; rw [encUnary_apply, List.length_replicate] at h1
          have h2 : Qenc.width inpR.length ≤ wEncB L :=
            le_trans h1 (Nat.mul_le_mul_left cwE (Nat.pow_le_pow_left (by omega) dwE))
          exact le_trans (Nat.add_le_add hqc_le h2) (le_max_left _ _)
        rw [runWith_shiftProgram_right_reset_bind (q := qc) (off := qc) le_rfl hwEncL,
          ← ClassicalQPT.eval_eq, hQenc, PMF.bind_map, PMF.map_bind]
        refine pmf_bind_congr_support _ _ _ fun ctsL hctsL => ?_
        have houtL_le : (encList encBits ctsL).length ≤ encOutB L := by
          have hsupp : encList encBits ctsL ∈ (Qenc.eval inpL).support := by
            rw [hQenc, PMF.mem_support_map_iff]; exact ⟨ctsL, hctsL, rfl⟩
          exact le_trans (hlenE inpL _ hsupp)
            (Nat.mul_le_mul_left ceO (Nat.pow_le_pow_left (by omega) deO))
        dsimp only [Function.comp_apply]
        rw [runWith_shiftProgram_right_reset_bind (q := qc) (off := qc) le_rfl hwEncR,
          ← ClassicalQPT.eval_eq, hQenc, PMF.bind_map, PMF.map_bind]
        refine pmf_bind_congr_support _ _ _ fun ctsR hctsR => ?_
        have houtR_le : (encList encBits ctsR).length ≤ encOutB L := by
          have hsupp : encList encBits ctsR ∈ (Qenc.eval inpR).support := by
            rw [hQenc, PMF.mem_support_map_iff]; exact ⟨ctsR, hctsR, rfl⟩
          exact le_trans (hlenE inpR _ hsupp)
            (Nat.mul_le_mul_left ceO (Nat.pow_le_pow_left (by omega) deO))
        dsimp only [Function.comp_apply]
        have hcat_eq : encList encBits ctsL ++ frame ctStar ++ encList encBits ctsR =
            encList encBits (ctsL ++ [ctStar] ++ ctsR) := by
          rw [encList_append, encList_append, encList_cons, encList_nil, List.append_nil,
            encBits_apply]
        set finIn := encPair encBits encBits
          (encList encBits ctsL ++ frame ctStar ++ encList encBits ctsR, cls')
        have hfinIn_le : finIn.length ≤ finInB L := by
          simp only [finIn, length_encPair, encBits_apply, List.length_append, length_frame,
            finInB, ctsB]; omega
        have hwFin : A.finish.width finIn.length qc ≤ W L := by
          have h1 := hpbF (finIn.length, qc)
          simp only [length_encPair, encUnary_apply, List.length_replicate] at h1
          exact le_trans (le_trans h1 (Nat.mul_le_mul_left cwF
            (Nat.pow_le_pow_left (by omega) dwF))) (le_max_right _ _)
        have h0wFin : 0 + A.finish.width finIn.length qc ≤ W L := by simpa using hwFin
        rw [ProbOracleComp.runWith_bind,
          toDevice_eq_productDevice_zero_aux (A.finish.inWidth_le finIn.length qc) hwFin,
          runWith_shiftProgram_product (off := 0) h0wFin, PMF.map_bind, PMF.bind_map]
        simp only [ProbOracleComp.runWith_pure, pmf_map_pure, Function.comp_def, PMF.map_bind,
          List.headD_cons]
        rw [show (fun p : List Bool × DeviceState _ Unit Unit =>
              PMF.pure (if m₀.getD j false then !(p.1.headD false) else p.1.headD false)) =
            PMF.pure ∘ (fun bit => if m₀.getD j false then !bit else bit) ∘
              (fun w : List Bool => w.headD false) ∘ Prod.fst from rfl,
          PMF.bind_pure_comp, ← PMF.map_comp, ← PMF.map_comp, ← QuantumInputQPT.eval_eq,
          ← QuantumInputQPT.evalBit_eq]
        dsimp only [finIn]; rw [hcat_eq]
      · have hcfalse : ¬ (m₀.length == m₁.length && decide (j < m₀.length) &&
            (m₀.getD j false != m₁.getD j false)) = true := fun h => hc (hcond_iff.mp h)
        rw [ite_eq_right hcfalse, ite_eq_right hc, ProbOracleComp.runWith_pure, pmf_map_pure,
          pmf_map_pure, List.headD_cons]
    -- Apply `negligible_hybrid_diff` to `D`!
    let H (lam k : ℕ) : ℝ :=
      (((gen.eval (encUnary lam)).bind fun pksk =>
        let pk := unframe pksk
        (A.chooseChallenge.eval (encPair encUnary encBits (lam, pk)) (QuantumState.zero 0)).bind
          fun ⟨chOut, ρc⟩ =>
            let m₀ := unframe chOut
            let rest := dropFrame chOut
            let m₁ := unframe rest
            let cls' := dropFrame rest
            if m₀.length = m₁.length then
              (encBitList enc1 pk (m₁.take k ++ m₀.drop k)).bind fun cts =>
                A.finish.evalBit (encPair encBits encBits (encList encBits cts, cls')) ρc
            else PMF.pure false) true).toReal
    let F (lam : ℕ) (b : Bool) (j : ℕ) : PMF Bool :=
      (gen.eval (encUnary lam)).bind fun pksk =>
        let pk := unframe pksk
        (A.chooseChallenge.eval (encPair encUnary encBits (lam, pk)) (QuantumState.zero 0)).bind
          fun ⟨chOut, ρc⟩ =>
            let m₀ := unframe chOut
            let rest := dropFrame chOut
            let m₁ := unframe rest
            let cls' := dropFrame rest
            if m₀.length = m₁.length ∧ j < m₀.length ∧ m₀.getD j false ≠ m₁.getD j false then
              (encBitList enc1 pk (m₁.take j ++ [b] ++ m₀.drop (j + 1))).bind fun cts =>
                (A.finish.evalBit (encPair encBits encBits (encList encBits cts, cls')) ρc).map
                  fun bit => if m₀.getD j false then !bit else bit
            else PMF.pure false
    let game (lam : ℕ) (b : Bool) : PMF Bool :=
      (gen.eval (encUnary lam)).bind fun pksk =>
        (enc1.eval (encPair encBits encBits (unframe pksk, [b]))).bind fun ct =>
          D.evalBit (encPair encUnary (encPair encBits encBits) (lam, (unframe pksk, ct)))
    have hgame (lam : ℕ) (b : Bool) :
        game lam b =
          (ProbComp.eval (ProbComp.sampleUniformInterval (K lam) (lam + 2))).bind fun j? =>
            F lam b (j?.getD 0) := by
      dsimp only [game, F]
      simp_rw [hD_eval]
      rw [PMF.bind_comm]
      congr 1; funext pksk
      rw [PMF.bind_comm]
      congr 1; funext j?
      rw [PMF.bind_comm]
      congr 1; funext ⟨chOut, ρc⟩
      by_cases hc : (unframe chOut).length = (unframe (dropFrame chOut)).length ∧
          j?.getD 0 < (unframe chOut).length ∧
          (unframe chOut).getD (j?.getD 0) false ≠
            (unframe (dropFrame chOut)).getD (j?.getD 0) false
      · dsimp only
        simp_rw [ite_eq_left hc]
        rw [encBitList_append, encBitList_append]
        simp only [encBitList_cons, encBitList_nil, PMF.bind_bind, PMF.bind_map, PMF.pure_bind,
          PMF.map_bind, pmf_map_pure]
        rw [PMF.bind_comm]
        rfl
      · dsimp only
        simp_rw [ite_eq_right hc]
        exact PMF.bind_const _ _
    have hF_diff (lam : ℕ) (i : Fin (K lam)) :
        (F lam true i.val true).toReal - (F lam false i.val true).toReal =
          H lam (i.val + 1) - H lam i.val := by
      -- Both sides are expectations over `(pk, (chOut, ⟨q, ρc⟩))` of pointwise identical
      -- differences.
      let μ (lam : ℕ) : PMF (List Bool × List Bool × (q : ℕ) × QuantumState q) :=
        (gen.eval (encUnary lam)).bind fun pksk =>
          (A.chooseChallenge.eval (encPair encUnary encBits (lam, unframe pksk))
            (QuantumState.zero 0)).map fun p => (unframe pksk, p.1, ⟨_, p.2⟩)
      have hbind_toReal {α : Type} (ν : PMF α) (K1 K2 : α → PMF Bool) :
          ((ν.bind K1) true).toReal - ((ν.bind K2) true).toReal =
            ∑' a, (ν a).toReal * ((K1 a true).toReal - (K2 a true).toReal) := by
        have hs (K0 : α → PMF Bool) : Summable fun a => (ν a).toReal * (K0 a true).toReal :=
          Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg
              (ENNReal.toReal_le_of_le_ofReal zero_le_one
                (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)))
            (summable_pmf_toReal ν)
        rw [PMF.bind_apply, PMF.bind_apply,
          ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _)),
          ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
        simp_rw [ENNReal.toReal_mul]
        rw [← Summable.tsum_sub (hs K1) (hs K2)]
        exact tsum_congr fun a => by ring
      have hF_rew (b : Bool) : F lam b i.val = (μ lam).bind fun t =>
          let pk := t.1
          let chOut := t.2.1
          let ρc := t.2.2.2
          let m₀ := unframe chOut
          let rest := dropFrame chOut
          let m₁ := unframe rest
          let cls' := dropFrame rest
          if m₀.length = m₁.length ∧ i.val < m₀.length ∧ m₀.getD i.val false ≠ m₁.getD i.val false
          then
            (encBitList enc1 pk (m₁.take i.val ++ [b] ++ m₀.drop (i.val + 1))).bind fun cts =>
              (A.finish.evalBit (encPair encBits encBits (encList encBits cts, cls')) ρc).map
                fun bit => if m₀.getD i.val false then !bit else bit
          else PMF.pure false := by
        dsimp only [μ, F]; rw [PMF.bind_bind]
        congr 1; funext pksk; rw [PMF.bind_map]; rfl
      have hH_rew (k : ℕ) : H lam k = (((μ lam).bind fun t =>
          let pk := t.1
          let chOut := t.2.1
          let ρc := t.2.2.2
          let m₀ := unframe chOut
          let rest := dropFrame chOut
          let m₁ := unframe rest
          let cls' := dropFrame rest
          if m₀.length = m₁.length then
            (encBitList enc1 pk (m₁.take k ++ m₀.drop k)).bind fun cts =>
              A.finish.evalBit (encPair encBits encBits (encList encBits cts, cls')) ρc
          else PMF.pure false) true).toReal := by
        dsimp only [μ, H]; rw [PMF.bind_bind]
        congr 2; congr 1; funext pksk; rw [PMF.bind_map]; rfl
      rw [hF_rew true, hF_rew false, hH_rew (i.val + 1), hH_rew i.val,
        hbind_toReal, hbind_toReal]
      refine tsum_congr fun t => ?_
      congr 1
      dsimp only
      set pk := t.1; set chOut := t.2.1; set ρc := t.2.2.2
      set m₀ := unframe chOut; set rest := dropFrame chOut
      set m₁ := unframe rest; set cls' := dropFrame rest
      by_cases hlen : m₀.length = m₁.length
      · by_cases hi : i.val < m₀.length
        · have htake_succ : m₁.take (i.val + 1) = m₁.take i.val ++ [m₁.getD i.val false] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
            simp [List.getD_eq_getElem?_getD, show i.val < m₁.length by omega]
          have hdrop_eq : m₀.drop i.val = m₀.getD i.val false :: m₀.drop (i.val + 1) := by
            rw [← List.cons_getElem_drop_succ (h := hi)]
            simp [List.getD_eq_getElem?_getD, hi]
          have hlist_m1 : m₁.take i.val ++ [m₁.getD i.val false] ++ m₀.drop (i.val + 1) =
              m₁.take (i.val + 1) ++ m₀.drop (i.val + 1) := by rw [htake_succ]
          have hlist_m0 : m₁.take i.val ++ [m₀.getD i.val false] ++ m₀.drop (i.val + 1) =
              m₁.take i.val ++ m₀.drop i.val := by rw [hdrop_eq]; simp [List.append_assoc]
          cases hb0 : m₀.getD i.val false <;> cases hb1 : m₁.getD i.val false
          · have hno : ¬ (m₀.length = m₁.length ∧ i.val < m₀.length ∧ false ≠ false) := by simp
            rw [ite_eq_right hno, ite_eq_right hno, ite_eq_left hlen, ite_eq_left hlen]
            have hsame : m₁.take (i.val + 1) ++ m₀.drop (i.val + 1) =
                m₁.take i.val ++ m₀.drop i.val := by
              rw [← hlist_m1, ← hlist_m0, hb0, hb1]
            rw [hsame, sub_self, sub_self]
          · have hyes : m₀.length = m₁.length ∧ i.val < m₀.length ∧ false ≠ true :=
              ⟨hlen, hi, by decide⟩
            rw [ite_eq_left hyes, ite_eq_left hyes, ite_eq_left hlen, ite_eq_left hlen]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hb1] at hlist_m1; rw [hb0] at hlist_m0
            rw [hlist_m1, hlist_m0]
            have hmap_id : ∀ (ν : PMF Bool), ν.map (fun bit => bit) = ν := PMF.map_id
            simp_rw [hmap_id]
          · have hyes : m₀.length = m₁.length ∧ i.val < m₀.length ∧ true ≠ false :=
              ⟨hlen, hi, by decide⟩
            rw [ite_eq_left hyes, ite_eq_left hyes, ite_eq_left hlen, ite_eq_left hlen]
            simp only [↓reduceIte]
            rw [hb0] at hlist_m0; rw [hb1] at hlist_m1
            rw [hlist_m0, hlist_m1]
            have hnot (ν : PMF Bool) : ((ν.map (fun bit => !bit)) true).toReal =
                1 - (ν true).toReal := by
              have h1 : (ν.map (fun bit => !bit)) true = ν false := by
                rw [PMF.map_apply, tsum_bool]; simp
              have hsum := congrArg ENNReal.toReal (by simpa [tsum_bool] using ν.tsum_coe)
              rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
                ENNReal.toReal_one] at hsum
              rw [h1]; linarith
            simp_rw [← PMF.map_bind, hnot]
            ring
          · have hno : ¬ (m₀.length = m₁.length ∧ i.val < m₀.length ∧ true ≠ true) := by simp
            rw [ite_eq_right hno, ite_eq_right hno, ite_eq_left hlen, ite_eq_left hlen]
            have hsame : m₁.take (i.val + 1) ++ m₀.drop (i.val + 1) =
                m₁.take i.val ++ m₀.drop i.val := by
              rw [← hlist_m1, ← hlist_m0, hb0, hb1]
            rw [hsame, sub_self, sub_self]
        · have hno : ¬ (m₀.length = m₁.length ∧ i.val < m₀.length ∧
              m₀.getD i.val false ≠ m₁.getD i.val false) := fun h => hi h.2.1
          rw [ite_eq_right hno, ite_eq_right hno, ite_eq_left hlen, ite_eq_left hlen]
          have hge0 : m₀.length ≤ i.val := by omega
          have hge1 : m₁.length ≤ i.val := by omega
          rw [List.take_of_length_le (by omega), List.take_of_length_le hge1,
            List.drop_of_length_le (by omega), List.drop_of_length_le hge0, sub_self, sub_self]
      · simp only [hlen, false_and, ↓reduceIte, sub_self]
    have hgap := negligible_hybrid_diff hK_pt (fun _ => le_max_left _ _) hgame hF_diff (hind D)
    refine hgap.congr fun lam => ?_
    have hH0 : H lam 0 = (scheme.indCpaGame A lam false true).toReal := by
      dsimp only [H, QCCCPKEScheme.indCpaGame_eq, scheme]
      congr 2; congr 1; funext pksk; congr 1; funext ⟨chOut, ρc⟩
      by_cases hc : (unframe chOut).length = (unframe (dropFrame chOut)).length
      · simp only [hc, ↓reduceIte, List.take_zero, List.drop_zero, List.nil_append, hQenc,
          PMF.bind_map]; rfl
      · simp [hc]
    have hHK : H lam (K lam) = (scheme.indCpaGame A lam true true).toReal := by
      dsimp only [H, QCCCPKEScheme.indCpaGame_eq, scheme]
      congr 2
      refine pmf_bind_congr_support _ _ _ fun pksk hpksk => ?_
      have hpk_le : (unframe pksk).length ≤ pkB lam := by
        have h1 := hlenG (encUnary lam) pksk hpksk
        rw [encUnary_apply, List.length_replicate] at h1
        exact le_trans (length_unframe_le pksk) h1
      refine pmf_bind_congr_support _ _ _ fun ⟨chOut, ρc⟩ hch => ?_
      have hm0_le : (unframe chOut).length ≤ K lam := by
        rw [QuantumChannelQPT.eval_eq, PMF.mem_support_map_iff] at hch
        obtain ⟨⟨y, s1⟩, hrun, hy⟩ := hch
        have hy' : y = chOut := congrArg Prod.fst hy
        subst hy'
        have hly := hlenCh (encPair encUnary encBits (lam, unframe pksk), 0) _ (qHandler _)
          ((QuantumState.zero 0).toDevice _) s1 y hrun
        simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply] at hly
        have h1 : y.length ≤ cch * (2 * (2 * lam + 1 + pkB lam) + 2) ^ dch :=
          le_trans hly (Nat.mul_le_mul_left cch (Nat.pow_le_pow_left (by omega) dch))
        exact le_trans (length_unframe_le y) (le_trans h1 (le_max_right _ _))
      by_cases hc : (unframe chOut).length = (unframe (dropFrame chOut)).length
      · simp only [hc, ↓reduceIte, hQenc, PMF.bind_map]
        rw [List.take_of_length_le (by omega), List.drop_of_length_le hm0_le, List.append_nil]
        rfl
      · simp [hc]
    rw [hH0, hHK]
  exact ⟨{ toQCCCPKEScheme := scheme, correct := hS_corr, indCpa := hS_ind }, rfl, hQenc, hQdec⟩

/-! ### Single-Bit to Multi-Bit IND-CPA Upgrade for Post-Quantum `ClassicalPKE` -/

/-- `ProbOracleComp.sample` commutes with `OracleComp.iterate`. -/
private theorem sample_iterate {α : Type} (n : ℕ) (f : α → ProbComp α) (a : α) :
    (ProbOracleComp.sample (OracleComp.iterate n f a) : WordOracleComp Empty α) =
      OracleComp.iterate n (fun s => (ProbOracleComp.sample (f s) : WordOracleComp Empty α)) a := by
  induction n with
  | zero => simp [OracleComp.iterate_zero, ProbOracleComp.sample_pure]
  | succ n ih => simp [OracleComp.iterate_succ, ProbOracleComp.sample_bind, ih]

/-- Upgrading any single-bit IND-CPA secure classical PPT PKE `(gen, enc1, dec1)` to a full
multi-bit post-quantum `ClassicalPKE`. -/
theorem ClassicalPKE.ofSingleBit
    (gen : ℕ → ProbComp (List Bool × List Bool))
    (enc1 : List Bool × Bool → ProbComp (List Bool))
    (dec1 : List Bool × List Bool → ProbComp Bool)
    (hgen : IsPPTOn encUnary (encPair encBits encBits) gen)
    (henc1 : IsPPTOn (encPair encBits encBool) encBits enc1)
    (hdec1 : IsPPTOn (encPair encBits encBits) encBool dec1)
    (hcorr : ∀ b : Bool, Negligible fun lam =>
      (((ProbComp.eval (gen lam)).bind fun pksk =>
        (ProbComp.eval (enc1 (pksk.1, b))).bind fun ct =>
          (ProbComp.eval (dec1 (pksk.2, ct))).map fun b' =>
            decide (b' ≠ b)) true).toNNReal)
    (hind : ∀ D : ClassicalQPT, Negligible fun lam =>
      Real.toNNReal
        |(((ProbComp.eval (gen lam)).bind fun pksk =>
            (ProbComp.eval (enc1 (pksk.1, true))).bind fun ct =>
              D.evalBit (encPair encUnary (encPair encBits encBits)
                (lam, (pksk.1, ct)))) true).toReal -
         (((ProbComp.eval (gen lam)).bind fun pksk =>
            (ProbComp.eval (enc1 (pksk.1, false))).bind fun ct =>
              D.evalBit (encPair encUnary (encPair encBits encBits)
                (lam, (pksk.1, ct)))) true).toReal|) :
    Nonempty ClassicalPKE := by
  -- Wrap `(gen, enc1, dec1)` as `ClassicalQPT`s and invoke `QCCCPKE.ofSingleBit`.
  let genQ : ClassicalQPT := ClassicalQPT.ofProbComp
    (fun raw => (encPair encBits encBits) <$> gen raw.length)
    ((hgen.preprocess (ComputableInPolyTime.length_bits)).map
      (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn :=
        encPair encBits encBits))))
  let enc1Q : ClassicalQPT := ClassicalQPT.ofProbComp
    (fun raw => enc1 (unframe raw, (dropFrame raw).headD false))
    (henc1.preprocess (ComputableInPolyTime.unframe.prod
      ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
        ComputableInPolyTime.dropFrame)))
  let dec1Q : ClassicalQPT := ClassicalQPT.ofProbComp
    (fun raw => (fun b => [b]) <$> dec1 (unframe raw, dropFrame raw))
    ((hdec1.preprocess (ComputableInPolyTime.unframe.prod ComputableInPolyTime.dropFrame)).map
      (by fun_prop))
  have hgenQ (lam : ℕ) : genQ.eval (encUnary lam) =
      (ProbComp.eval (gen lam)).map (encPair encBits encBits) := by
    dsimp only [genQ]
    rw [ClassicalQPT.eval_ofProbComp, ProbComp.eval_map, encUnary_apply, List.length_replicate]
  have henc1Q (pk : List Bool) (b : Bool) :
      enc1Q.eval (encPair encBits encBits (pk, [b])) = ProbComp.eval (enc1 (pk, b)) := by
    dsimp only [enc1Q]
    rw [ClassicalQPT.eval_ofProbComp, unframe_encPair_encBits, dropFrame_encPair_encBits,
      List.headD_cons]
  have hdec1Q (sk ct : List Bool) :
      dec1Q.evalBit (encPair encBits encBits (sk, ct)) = ProbComp.eval (dec1 (sk, ct)) := by
    dsimp only [dec1Q]
    rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_ofProbComp, unframe_encPair_encBits,
      dropFrame_encPair_encBits, ProbComp.eval_map, PMF.map_comp]
    have hid : ((fun w : List Bool => w.headD false) ∘ fun b => [b]) = id := rfl
    rw [hid, PMF.map_id]
  obtain ⟨S, hSgen, hSenc, hSdec⟩ := QCCCPKE.ofSingleBit genQ enc1Q dec1Q
    (fun b => (hcorr b).congr fun lam => by
      rw [hgenQ, PMF.bind_map]
      congr 3; funext pksk
      dsimp only [Function.comp_apply]
      rw [unframe_encPair_encBits, dropFrame_encPair_encBits, henc1Q]
      simp_rw [hdec1Q])
    (fun D => (hind D).congr fun lam => by
      rw [hgenQ, PMF.bind_map, PMF.bind_map]
      congr 2; congr 1
      · congr 2; congr 1; funext pksk
        dsimp only [Function.comp_apply]
        rw [unframe_encPair_encBits, henc1Q]
      · congr 2; congr 1; funext pksk
        dsimp only [Function.comp_apply]
        rw [unframe_encPair_encBits, henc1Q])
  -- Build classical strict-PPT multi-bit `encM` and `decM` matching `encBitList` / `decBitList`.
  obtain ⟨ce, de, hlenE⟩ := IsPPTOn.exists_output_length_bound henc1
  let encStep (p : List Bool × List Bool) (cts : List (List Bool)) :
      ProbComp (List (List Bool)) := do
    let ct ← enc1 (p.1, p.2.getD cts.length false)
    pure (cts ++ [ct])
  let encM (p : List Bool × List Bool) : ProbComp (List Bool) :=
    (encList encBits) <$> OracleComp.iterate p.2.length (encStep p) []
  have hencM_ppt : IsPPTOn (encPair encBits encBits) encBits encM := by
    let E := encPair encBits encBits
    have hpk := ComputableInPolyTime.fst encBits encBits
    have hm := ComputableInPolyTime.snd encBits encBits
    have hstep_o : IsOraclePPTOn (Operation := Empty) (encPair E (encList encBits))
        (encList encBits) (fun q => ProbOracleComp.sample (encStep q.1 q.2)) := by
      have hp := ComputableInPolyTime.fst E (encList encBits)
      have hcts := ComputableInPolyTime.snd E (encList encBits)
      have hb := ComputableInPolyTime.bitsGetDWithInput (hm.comp hp)
        ((ComputableInPolyTime.length encBits).comp hcts) false
      have h1 := (henc1.preprocess ((hpk.comp hp).prod hb)).isOraclePPTOn (Operation := Empty)
      have hsing : ComputableInPolyTime (fun y : List Bool => [y]) encBits (encList encBits) :=
        (ComputableInPolyTime.cons encBits).comp
          ((ComputableInPolyTime.id' (encIn := encBits)).prod (.const []))
      have happ : ComputableInPolyTime
          (fun r : ((List Bool × List Bool) × List (List Bool)) × List Bool =>
            r.1.2 ++ [r.2]) (encPair (encPair E (encList encBits)) encBits) (encList encBits) :=
        (ComputableInPolyTime.listAppend encBits).comp
          ((hcts.comp (ComputableInPolyTime.fst (encPair E (encList encBits)) encBits)).prod
            (hsing.comp (ComputableInPolyTime.snd (encPair E (encList encBits)) encBits)))
      have hbw := h1.bind_with (second := fun q ct => pure (q.2 ++ [ct])) happ.isOraclePPTOn
      exact hbw.congr fun q => by
        intro State oracle s
        simp [encStep]
    have hgr : PolyBounded (fun p : List Bool × List Bool => (E p).length)
        (fun p => 2 * (ce * ((E p).length + 3) ^ de) + 3) := by
      refine ⟨fun n => 2 * (ce * (n + 3) ^ de) + 3, ?_, fun _ => le_rfl⟩
      rw [polynomiallyBounded_iff_le]
      refine ⟨2 * ce * 3 ^ de + 3, de, fun n => ?_⟩
      have h1 : (n + 3) ^ de ≤ (3 * (n + 1)) ^ de :=
        Nat.pow_le_pow_left (by omega) de
      rw [mul_pow] at h1
      have h2 : 1 ≤ (n + 1) ^ de := one_le_pow₀ (by omega)
      nlinarith
    have hiter_o := IsOraclePPTOn.iterateWith_of_bounded_growth (Operation := Empty)
      (input := E) (stateEncoding := encList encBits)
      (count := fun p => p.2.length) (initial := fun _ => [])
      (step := fun p cts => ProbOracleComp.sample (encStep p cts))
      (ComputableInPolyTime.length_bits.comp hm) (.const []) hstep_o hgr
      (fun p acc next hnext => by
        rw [show (ProbOracleComp.sample (encStep p acc) : WordOracleComp Empty _) =
            (ProbOracleComp.sample (enc1 (p.1, p.2.getD acc.length false)) :
              WordOracleComp Empty _) >>= fun ct => pure (acc ++ [ct]) from by
          simp [encStep]] at hnext
        obtain ⟨ct, hct, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        rw [OracleComp.eq_of_mem_supportWith_pure hrest]
        have hct_s : ct ∈ (ProbComp.eval (enc1 (p.1, p.2.getD acc.length false))).support := by
          obtain ⟨S', o', s0, s1, hrun⟩ := ProbOracleComp.mem_support_iff_exists.mp hct
          rw [← ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_sample,
            PMF.support_map] at hrun
          obtain ⟨y, hy, heq⟩ := hrun
          have hyct : y = ct := congrArg Prod.fst heq
          rwa [← hyct]
        have hctL := hlenE (p.1, p.2.getD acc.length false) ct hct_s
        have hpair : (encPair encBits encBool (p.1, p.2.getD acc.length false)).length + 1 ≤
            (E p).length + 3 := by
          simp only [E, length_encPair, encBits_apply, encBool_apply, List.length_singleton]; omega
        have hct_le : ct.length ≤ ce * ((E p).length + 3) ^ de :=
          le_trans hctL (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left hpair de))
        rw [encList_append, List.length_append, encList_cons, encList_nil, List.append_nil,
          length_frame, encBits_apply]
        omega)
    refine IsOraclePPTOn.isPPTOn ?_
    have hmap := hiter_o.map (ComputableInPolyTime.encoding_comp
      (ComputableInPolyTime.id' (encIn := encList encBits)))
    exact hmap.congr fun p => by
      intro State oracle s
      dsimp only [encM]
      rw [ProbOracleComp.sample_map, sample_iterate]
  let decList : Decoder (encList encBits) := Decoder.list Decoder.bits
  let decStep (p : List Bool × List Bool) (acc : List Bool) : ProbComp (List Bool) :=
    let cts := (decList.decode p.2).take p.2.length
    do
      let b ← dec1 (p.1, cts.getD acc.length [])
      pure (acc ++ [b])
  let decM (p : List Bool × List Bool) : ProbComp (List Bool) :=
    let cts := (decList.decode p.2).take p.2.length
    OracleComp.iterate cts.length (decStep p) []
  have hdecM_ppt : IsPPTOn (encPair encBits encBits) encBits decM := by
    let E := encPair encBits encBits
    have hsk := ComputableInPolyTime.fst encBits encBits
    have hctRaw := ComputableInPolyTime.snd encBits encBits
    have hcts0 := ComputableInPolyTime.listTakeWithInput
      (decList.computableInPolyTime.comp hctRaw) (ComputableInPolyTime.length_bits.comp hctRaw)
    have hstep_o : IsOraclePPTOn (Operation := Empty) (encPair E encBits) encBits
        (fun q => ProbOracleComp.sample (decStep q.1 q.2)) := by
      have hp := ComputableInPolyTime.fst E encBits
      have hacc := ComputableInPolyTime.snd E encBits
      have hct := ComputableInPolyTime.listGetDWithInput (hcts0.comp hp)
        (ComputableInPolyTime.length_bits.comp hacc) []
      have h1 := (hdec1.preprocess ((hsk.comp hp).prod hct)).isOraclePPTOn (Operation := Empty)
      have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
      have happ : ComputableInPolyTime
          (fun r : ((List Bool × List Bool) × List Bool) × Bool => r.1.2 ++ [r.2])
          (encPair (encPair E encBits) encBool) encBits :=
        ComputableInPolyTime.bitsAppend
          (hacc.comp (ComputableInPolyTime.fst (encPair E encBits) encBool))
          (hsing.comp (ComputableInPolyTime.snd (encPair E encBits) encBool))
      exact (h1.bind_with (second :=
        fun q b => pure (q.2 ++ [b])) happ.isOraclePPTOn).congr fun q => by
        intro State oracle s
        simp [decStep]
    have hiter_o := IsOraclePPTOn.iterateWith_of_bounded_growth (Operation := Empty)
      (input := E) (stateEncoding := encBits)
      (count := fun p => ((decList.decode p.2).take p.2.length).length) (initial := fun _ => [])
      (step := fun p acc => ProbOracleComp.sample (decStep p acc))
      ((ComputableInPolyTime.length encBits).comp hcts0) (.const []) hstep_o (PolyBounded.const 1)
      (fun p acc next hnext => by
        rw [show (ProbOracleComp.sample (decStep p acc) : WordOracleComp Empty _) =
            (ProbOracleComp.sample (dec1 (p.1,
              ((decList.decode p.2).take p.2.length).getD acc.length [])) :
              WordOracleComp Empty _) >>= fun b => pure (acc ++ [b]) from by
          simp [decStep]] at hnext
        obtain ⟨b, -, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        rw [OracleComp.eq_of_mem_supportWith_pure hrest]; simp [encBits_apply])
    exact IsOraclePPTOn.isPPTOn (hiter_o.congr fun p => by
      intro State oracle s
      dsimp only [decM]; rw [sample_iterate])
  have hencM_eval (pk m : List Bool) :
      ProbComp.eval (encM (pk, m)) = (encBitList enc1Q pk m).map (encList encBits) := by
    dsimp only [encM]; rw [ProbComp.eval_map]; congr 1
    have hloop : ∀ r ≤ m.length,
        ProbComp.eval (OracleComp.iterate r (encStep (pk, m)) []) =
          encBitList enc1Q pk (m.take r) := by
      intro r; induction r with
      | zero => intro _; simp [OracleComp.iterate_zero, ProbComp.eval_pure, encBitList_nil]
      | succ r ih =>
        intro hr
        rw [OracleComp.iterate_succ, ProbComp.eval_bind, ih (by omega)]
        have hts : m.take (r + 1) = m.take r ++ [m[r]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
        rw [hts, encBitList_append]
        refine pmf_bind_congr_support _ _ _ fun cts hcts => ?_
        have hlen := length_of_mem_support_encBitList enc1Q pk (m.take r) cts hcts
        rw [List.length_take_of_le (by omega)] at hlen
        dsimp only [encStep]
        rw [hlen, show m.getD r false =
          m[r] by simp [List.getD_eq_getElem?_getD, show r < m.length by omega],
          ProbComp.eval_bind, ← henc1Q,
          show (fun ct => ProbComp.eval (pure (cts ++ [ct]))) =
            PMF.pure ∘ (fun ct => cts ++ [ct]) from funext fun _ => ProbComp.eval_pure _,
          PMF.bind_pure_comp, encBitList_cons, PMF.map_bind]
        simp only [encBitList_nil, pmf_map_pure]
        rw [show (fun ct => PMF.pure (cts ++ [ct])) = PMF.pure ∘ (fun ct => cts ++ [ct]) from rfl,
          PMF.bind_pure_comp]
    simpa [List.take_length] using hloop m.length le_rfl
  have hdecM_eval (sk : List Bool) (cts : List (List Bool)) :
      ProbComp.eval (decM (sk, encList encBits cts)) = decBitList dec1Q sk cts := by
    have hdec : (decList.decode (encList encBits cts)).take (encList encBits cts).length = cts := by
      rw [decList.decode_enc cts, List.take_of_length_le (length_le_encList_bits cts).1]
    dsimp only [decM]; rw [hdec]
    have hloop : ∀ r ≤ cts.length,
        ProbComp.eval (OracleComp.iterate r (decStep (sk, encList encBits cts)) []) =
          decBitList dec1Q sk (cts.take r) := by
      intro r; induction r with
      | zero => intro _; simp [OracleComp.iterate_zero, ProbComp.eval_pure, decBitList]
      | succ r ih =>
        intro hr
        rw [OracleComp.iterate_succ, ProbComp.eval_bind, ih (by omega)]
        have hts : cts.take (r + 1) = cts.take r ++ [cts[r]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
        rw [hts, decBitList_append]
        refine pmf_bind_congr_support _ _ _ fun bs hbs => ?_
        have hlen : bs.length = r := by
          have hgen : ∀ (l : List (List Bool)) (m : List Bool),
              m ∈ (decBitList dec1Q sk l).support → m.length = l.length := by
            intro l; induction l with
            | nil =>
              intro m hm
              simp only [decBitList, PMF.mem_support_pure_iff] at hm
              subst hm; rfl
            | cons c cs ihl =>
              intro m hm; rw [decBitList, PMF.mem_support_bind_iff] at hm
              obtain ⟨_, -, hm⟩ := hm; rw [PMF.mem_support_map_iff] at hm
              obtain ⟨m', hm', rfl⟩ := hm; simp [ihl m' hm']
          simpa [List.length_take_of_le (show r ≤ cts.length by omega)] using
            hgen (cts.take r) bs hbs
        dsimp only [decStep]
        rw [hdec, hlen, show cts.getD r [] = cts[r] by
            simp [List.getD_eq_getElem?_getD, show r < cts.length by omega],
          ProbComp.eval_bind, ← hdec1Q,
          show (fun b => ProbComp.eval (pure (bs ++ [b]))) =
            PMF.pure ∘ (fun b => bs ++ [b]) from funext fun _ => ProbComp.eval_pure _,
          PMF.bind_pure_comp, decBitList, PMF.map_bind]
        simp only [decBitList, pmf_map_pure]
        rw [show (fun b => PMF.pure (bs ++ [b])) = PMF.pure ∘ (fun b => bs ++ [b]) from rfl,
          PMF.bind_pure_comp]
    simpa [List.take_length] using hloop cts.length le_rfl
  refine ⟨{
    gen := gen
    enc := encM
    dec := decM
    ppt_gen := hgen
    ppt_enc := hencM_ppt
    ppt_dec := hdecM_ppt
    correct := fun msg hmsg => (S.correct msg hmsg).congr fun lam => by
      rw [hSgen, hgenQ, PMF.bind_map]
      congr 3; funext pksk
      dsimp only [Function.comp_apply]
      rw [unframe_encPair_encBits, dropFrame_encPair_encBits, hSenc, hencM_eval, PMF.bind_map,
        PMF.bind_map]
      congr 1; funext cts
      dsimp only [Function.comp_apply]
      rw [hSdec, hdecM_eval]
    indCpa := fun A => (S.indCpa A).congr fun lam => by
      have hge (b : Bool) : S.indCpaGame A lam b =
          ((ProbComp.eval (gen lam)).bind fun pksk =>
            (A.chooseChallenge.eval (encPair encUnary encBits (lam, pksk.1))
              (QuantumState.zero 0)).bind fun ⟨chOut, ρc⟩ =>
              let m₀ := unframe chOut
              let rest := dropFrame chOut
              let m₁ := unframe rest
              let cls' := dropFrame rest
              if m₀.length = m₁.length then
                (ProbComp.eval (encM (pksk.1, if b then m₁ else m₀))).bind fun ctStar =>
                  A.finish.evalBit (encPair encBits encBits (ctStar, cls')) ρc
              else PMF.pure false) := by
        dsimp only [QCCCPKEScheme.indCpaGame_eq]
        rw [hSgen, hgenQ, PMF.bind_map]
        congr 1; funext pksk
        dsimp only [Function.comp_apply]
        rw [unframe_encPair_encBits]
        congr 1; funext ⟨chOut, ρc⟩
        by_cases hc : (unframe chOut).length = (unframe (dropFrame chOut)).length
        · simp only [hc, ↓reduceIte, hSenc, hencM_eval]
        · simp [hc]
      rw [hge true, hge false] }⟩

end Papers.arxiv_2506_19542
