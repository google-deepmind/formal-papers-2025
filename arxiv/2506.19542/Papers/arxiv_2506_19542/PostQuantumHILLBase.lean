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

public import Papers.arxiv_2506_19542.PostQuantumBoosting
public import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.Pseudoentropy.MaskedExtraction
import CslibFrontier.Crypto.Computational.Pseudoentropy.RepeatedExtraction
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.UniformNat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Post-Quantum Indistinguishability, Calibration, and Three-Source Extraction

This module provides the post-quantum indistinguishability relations (`PQIndistinguishable`,
`PQIndistinguishableIndexed`), the uniform-choice calibration theorem for `ClassicalQPT`
distinguishers (`PQIndistinguishable.uniform_bound`), and the post-quantum word-label and
three-source extraction theorems (`PQHasGap.extract_indexed_word_labels`,
`PQHasGap.extract_indexed_three`) used by `PostQuantumHILL.lean`.

## Main definitions

* `Papers.arxiv_2506_19542.PQIndistinguishable`: computational indistinguishability against all
  uniform `ClassicalQPT` distinguishers.
* `Papers.arxiv_2506_19542.PQIndistinguishableIndexed`: indexed post-quantum computational
  indistinguishability along a proof-only choice sequence `choose : ℕ → ℕ`.

## Main results

* `Papers.arxiv_2506_19542.game_advantage_eq_toNNReal`: relates `Game.advantage` to
  `Real.toNNReal |Pr[p] - Pr[q]|`.
* `Papers.arxiv_2506_19542.PQIndistinguishable.uniform_bound`: calibrated uniform-choice bound
  for `ClassicalQPT` distinguishers across a polynomially bounded index range.
* `Papers.arxiv_2506_19542.PQHasGap.eventually_entropy_add_gap_le_one`: upper bound
  `H(b | x) + gap n ≤ 1` from `PQHasGap`.
* `Papers.arxiv_2506_19542.PQHasGap.extract_indexed_word_labels`,
  `Papers.arxiv_2506_19542.PQHasGap.extract_indexed_three`: post-quantum computational extraction
  for indexed word labels and three-source extractors.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Probability.PMF Cslib.Crypto ProbComp
open Cslib.Crypto.Pseudoentropy BitString Turing.MultiTapeTM Filter
open scoped NNReal BigOperators

/-! ### Post-Quantum Indistinguishability and Uniform Calibration -/

/-- Two bit-string ensembles are post-quantum computationally indistinguishable if every uniform
`ClassicalQPT` distinguisher has negligible advantage. -/
@[expose] def PQIndistinguishable (D₀ D₁ : ℕ → PMF (List Bool)) : Prop :=
  ∀ A : ClassicalQPT, Negligible fun n =>
    Game.advantage
      ((D₀ n).bind fun w => A.evalBit (encPair encUnary encBits (n, w)))
      ((D₁ n).bind fun w => A.evalBit (encPair encUnary encBits (n, w)))

/-- Indexed post-quantum computational indistinguishability along a (possibly noncomputable)
choice sequence `choose : ℕ → ℕ`, where the distinguisher receives `(n, choose n)` and the word. -/
@[expose] def PQIndistinguishableIndexed (choose : ℕ → ℕ) (D₀ D₁ : ℕ → PMF (List Bool)) : Prop :=
  ∀ A : ClassicalQPT, Negligible fun n =>
    Game.advantage
      ((D₀ n).bind fun w => A.evalBit (encPair encNI encBits ((n, choose n), w)))
      ((D₁ n).bind fun w => A.evalBit (encPair encNI encBits ((n, choose n), w)))

/-- `Game.advantage p q` equals `Real.toNNReal |(p true).toReal - (q true).toReal|`. -/
theorem game_advantage_eq_toNNReal (p q : PMF Bool) :
    Game.advantage p q = Real.toNNReal |(p true).toReal - (q true).toReal| := by
  apply NNReal.eq
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    Real.coe_toNNReal _ (abs_nonneg _)]

private theorem calibrated_pmf_true_eq (pR pI pC : PMF Bool) :
    (((PMF.uniformOfFintype Bool).bind fun trial =>
      ((if trial then pR else pI).bind fun accept =>
        pC.map fun res => res == (if accept then trial else !trial))) true).toReal =
    1 / 2 + ((pR true).toReal - (pI true).toReal) * ((pC true).toReal - 1 / 2) := by
  rw [Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ↓reduceIte, Bool.false_eq_true]
  have hC := Probability.PMF.toReal_true_add_toReal_false pC
  have hm1 : ((pC.map fun res => res == true) true).toReal = (pC true).toReal := by
    congr 1; rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
  have hm0 : ((pC.map fun res => res == false) true).toReal = (pC false).toReal := by
    congr 1; rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
  have hT :
      ((pR.bind fun accept => pC.map fun res => res == (if accept then true else !true))
        true).toReal =
      (pR true).toReal * (pC true).toReal + (1 - (pR true).toReal) * (1 - (pC true).toReal) := by
    rw [Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
    have hR := Probability.PMF.toReal_true_add_toReal_false pR
    simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rw [hm1, hm0]
    linear_combination (pC false).toReal * hR + (1 - (pR true).toReal) * hC
  have hF :
      ((pI.bind fun accept => pC.map fun res => res == (if accept then false else !false))
        true).toReal =
      (pI true).toReal * (1 - (pC true).toReal) + (1 - (pI true).toReal) * (pC true).toReal := by
    rw [Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
    have hI := Probability.PMF.toReal_true_add_toReal_false pI
    simp only [↓reduceIte, Bool.not_false, Bool.false_eq_true]
    rw [hm1, hm0]
    linear_combination (pC true).toReal * hI + (pI true).toReal * hC
  rw [hT, hF]; ring

private theorem calibrated_uniform_advantage {m : ℕ} [NeZero m] (pR pI : Fin m → PMF Bool) :
    Game.advantage
      ((PMF.uniformOfFintype (Fin m)).bind fun idx =>
        (PMF.uniformOfFintype Bool).bind fun trial =>
          ((if trial then pR idx else pI idx).bind fun accept =>
            (pR idx).map fun res => res == (if accept then trial else !trial)))
      ((PMF.uniformOfFintype (Fin m)).bind fun idx =>
        (PMF.uniformOfFintype Bool).bind fun trial =>
          ((if trial then pR idx else pI idx).bind fun accept =>
            (pI idx).map fun res => res == (if accept then trial else !trial))) =
    (∑ idx : Fin m, Game.advantage (pR idx) (pI idx) ^ 2) / m := by
  apply NNReal.eq
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  have hterm (idx : Fin m) :
      (((PMF.uniformOfFintype Bool).bind fun trial =>
          ((if trial then pR idx else pI idx).bind fun accept =>
            (pR idx).map fun res => res == (if accept then trial else !trial))) true).toReal -
      (((PMF.uniformOfFintype Bool).bind fun trial =>
          ((if trial then pR idx else pI idx).bind fun accept =>
            (pI idx).map fun res => res == (if accept then trial else !trial))) true).toReal =
      (Game.advantage (pR idx) (pI idx) : ℝ) ^ 2 := by
    rw [calibrated_pmf_true_eq, calibrated_pmf_true_eq, Game.coe_advantage,
      Game.coe_succProbability, Game.coe_succProbability, sq_abs]
    ring
  simp_rw [hterm]
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  push_cast
  rw [div_eq_inv_mul]

private def calEMid : ((ℕ × ℕ) × Bool × List Bool × List Bool) ↪ List Bool :=
  encPair encNI (encPair encBool (encPair encBits encBits))

private def calDecMid : Decoder calEMid :=
  Decoder.pair decNI (Decoder.pair Decoder.bool (Decoder.pair Decoder.bits Decoder.bits))

private def calDecIn : Decoder (encPair encUnary encBits) :=
  Decoder.pair Decoder.unary Decoder.bits

private def calDecPair : Decoder (encPair encBits encBits) :=
  Decoder.pair Decoder.bits Decoder.bits

private noncomputable def buildCalibQPT (real ideal : ℕ → ProbComp (List Bool))
    (bound : ℕ → ℕ) (hreal : IsPPTOn encUnary encBits real)
    (hideal : IsPPTOn encUnary encBits ideal)
    (hbound : ComputableInPolyTime bound encUnary encUnary) (A : ClassicalQPT) : ClassicalQPT :=
  let prepCalib (raw : List Bool) : ProbComp (List Bool) :=
    sampleDyadicIndex (bound (calDecIn.decode raw).1) >>= fun idx =>
      ProbComp.uniform Bool >>= fun trial =>
        (if trial then real (calDecIn.decode raw).1 else ideal (calDecIn.decode raw).1) >>=
          fun ref =>
            pure (calEMid (((calDecIn.decode raw).1, idx), (trial, (ref, (calDecIn.decode raw).2))))
  have hprepCalib : IsPPTOn encBits encBits prepCalib := by
    let e1 := encPair encBits encUnary
    let e2 := encPair e1 encBool
    let e3 := encPair e2 encBits
    have hn0 : ComputableInPolyTime (fun raw => (calDecIn.decode raw).1) encBits encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp calDecIn.computableInPolyTime
    have hch0 : ComputableInPolyTime (fun raw => (calDecIn.decode raw).2) encBits encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp calDecIn.computableInPolyTime
    have hidx : IsPPTOn encBits encUnary
        (fun raw => sampleDyadicIndex (bound (calDecIn.decode raw).1)) :=
      isPPTOn_sampleDyadicIndex (hbound.comp hn0)
    have htr : IsPPTOn e1 encBool (fun _ : List Bool × ℕ => ProbComp.uniform Bool) :=
      isPPTOn_uniform_bool e1
    have hn2 : ComputableInPolyTime (fun p : (List Bool × ℕ) × Bool => (calDecIn.decode p.1.1).1)
        e2 encUnary := hn0.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
    have href : IsPPTOn e2 encBits (fun p : (List Bool × ℕ) × Bool =>
        if p.2 then real (calDecIn.decode p.1.1).1 else ideal (calDecIn.decode p.1.1).1) :=
      IsPPTOn.ite (ComputableInPolyTime.snd _ _) (hreal.preprocess hn2) (hideal.preprocess hn2)
    have hret : ComputableInPolyTime
        (fun p : ((List Bool × ℕ) × Bool) × List Bool =>
          calEMid (((calDecIn.decode p.1.1.1).1, p.1.1.2),
            (p.1.2, (p.2, (calDecIn.decode p.1.1.1).2)))) e3 encBits := by
      have hp0 : ComputableInPolyTime
          (fun p : ((List Bool × ℕ) × Bool) × List Bool => p.1.1.1) e3 encBits :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
      have hp1 : ComputableInPolyTime
          (fun p : ((List Bool × ℕ) × Bool) × List Bool => p.1.1.2) e3 encUnary :=
        (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
      have hp2 : ComputableInPolyTime
          (fun p : ((List Bool × ℕ) × Bool) × List Bool => p.1.2) e3 encBool :=
        (ComputableInPolyTime.snd _ _).comp (.fst _ _)
      have hp3 : ComputableInPolyTime
          (fun p : ((List Bool × ℕ) × Bool) × List Bool => p.2) e3 encBits :=
        ComputableInPolyTime.snd _ _
      exact (ComputableInPolyTime.of_eq (f := calEMid) (encOut := encBits) fun _ => rfl).comp
        (((hn0.comp hp0).prod hp1).prod (hp2.prod (hp3.prod (hch0.comp hp0))))
    exact hidx.bind_with (htr.bind_with (href.bind_with hret.isPPTOn))
  let prepQ1 (midRaw : List Bool) : ProbComp (List Bool) :=
    pure (encPair encNI encBits ((calDecMid.decode midRaw).1, (calDecMid.decode midRaw).2.2.1))
  have hprepQ1 : IsPPTOn encBits encBits prepQ1 := by
    have hd := calDecMid.computableInPolyTime
    have hni := (ComputableInPolyTime.fst _ _).comp hd
    have href := (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hd))
    exact ((ComputableInPolyTime.of_eq (f := encPair encNI encBits) (encOut := encBits)
      fun _ => rfl).comp (hni.prod href)).isPPTOn
  let Q1 : ClassicalQPT := A.bindProb prepQ1 hprepQ1
  let prepQ2 (pairRaw : List Bool) : ProbComp (List Bool) :=
    let midRaw := (calDecPair.decode pairRaw).1
    pure (encPair encNI encBits ((calDecMid.decode midRaw).1, (calDecMid.decode midRaw).2.2.2))
  have hprepQ2 : IsPPTOn encBits encBits prepQ2 := by
    have hm := calDecMid.computableInPolyTime.comp
      ((ComputableInPolyTime.fst _ _).comp calDecPair.computableInPolyTime)
    have hni := (ComputableInPolyTime.fst _ _).comp hm
    have hch := (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hm))
    exact ((ComputableInPolyTime.of_eq (f := encPair encNI encBits) (encOut := encBits)
      fun _ => rfl).comp (hni.prod hch)).isPPTOn
  let postQ2 (p : List Bool × List Bool) : ProbComp (List Bool) :=
    let midRaw := (calDecPair.decode p.1).1
    let refAns := (calDecPair.decode p.1).2
    let trial := (calDecMid.decode midRaw).2.1
    let dir := if refAns.headD false then trial else !trial
    pure [p.2.headD false == dir]
  have hpostQ2 : IsPPTOn (encPair encBits encBits) encBits postQ2 := by
    have hp1 := calDecPair.computableInPolyTime.comp (ComputableInPolyTime.fst encBits encBits)
    have hm := calDecMid.computableInPolyTime.comp ((ComputableInPolyTime.fst _ _).comp hp1)
    have htr := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hm)
    have hacc := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      ((ComputableInPolyTime.snd encBits encBits).comp hp1)
    have hres := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      (ComputableInPolyTime.snd encBits encBits)
    have hdir : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          if (calDecPair.decode p.1).2.headD false then
            (calDecMid.decode (calDecPair.decode p.1).1).2.1
          else !(calDecMid.decode (calDecPair.decode p.1).1).2.1)
        (encPair encBits encBits) encBool :=
      hacc.ite htr (ComputableInPolyTime.bool_not.comp htr)
    have hbit : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          p.2.headD false == if (calDecPair.decode p.1).2.headD false then
            (calDecMid.decode (calDecPair.decode p.1).1).2.1
          else !(calDecMid.decode (calDecPair.decode p.1).1).2.1)
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.of_enc_eq
        (hres.ite hdir (ComputableInPolyTime.bool_not.comp hdir))
        fun p => by simp only [Function.comp_apply]; cases p.2.headD false <;> simp
    exact ((ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool)
      (encOut := encBits) fun _ => rfl).comp hbit).isPPTOn
  let Q2 : ClassicalQPT := (A.bindProb prepQ2 hprepQ2).postProb postQ2 hpostQ2
  (Q1.bindQPT Q2).bindProb prepCalib hprepCalib

private theorem evalBit_buildCalibQPT (real ideal : ℕ → ProbComp (List Bool))
    (bound : ℕ → ℕ) (hreal : IsPPTOn encUnary encBits real)
    (hideal : IsPPTOn encUnary encBits ideal)
    (hbound : ComputableInPolyTime bound encUnary encUnary) (A : ClassicalQPT)
    (n : ℕ) (ch : List Bool) :
    (buildCalibQPT real ideal bound hreal hideal hbound A).evalBit
      (encPair encUnary encBits (n, ch)) =
    (PMF.uniformOfFintype (Fin (dyadicSize (bound n)))).bind fun idx =>
      (PMF.uniformOfFintype Bool).bind fun trial =>
        ((if trial then (ProbComp.eval (real n)).bind fun w =>
            A.evalBit (encPair encNI encBits ((n, idx.val), w))
          else (ProbComp.eval (ideal n)).bind fun w =>
            A.evalBit (encPair encNI encBits ((n, idx.val), w))).bind fun accept =>
          (A.evalBit (encPair encNI encBits ((n, idx.val), ch))).map
            fun res => res == (if accept then trial else !trial)) := by
  rw [ClassicalQPT.evalBit_eq]
  have hdecIn : calDecIn.1 (encPair encUnary encBits (n, ch)) = (n, ch) := calDecIn.decode_enc _
  dsimp only [buildCalibQPT]
  rw [ClassicalQPT.eval_bindProb]
  simp only [hdecIn, ProbComp.eval_bind, eval_sampleDyadicIndex, ProbComp.eval_uniform,
    PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
  congr 1; funext idx
  congr 1; funext trial
  have hdecM (b : Bool) (ref : List Bool) :
      calDecMid.1 (calEMid ((n, idx.val), (b, (ref, ch)))) =
      ((n, idx.val), (b, (ref, ch))) := calDecMid.decode_enc _
  have hdecP (b : Bool) (ref refAns : List Bool) :
      calDecPair.1 (encPair encBits encBits (calEMid ((n, idx.val), (b, (ref, ch))), refAns)) =
      (calEMid ((n, idx.val), (b, (ref, ch))), refAns) := calDecPair.decode_enc _
  cases trial <;>
  · simp only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
    congr 1; funext ref
    rw [ClassicalQPT.eval_bindQPT, PMF.map_bind, ClassicalQPT.eval_bindProb]
    simp only [hdecM, ProbComp.eval_pure, PMF.pure_bind]
    rw [ClassicalQPT.evalBit_eq, PMF.bind_map]
    congr 1; funext refAns
    rw [ClassicalQPT.eval_postProb, ClassicalQPT.eval_bindProb]
    simp only [hdecP, hdecM, ProbComp.eval_pure, PMF.pure_bind, PMF.map_bind]
    simp only [ClassicalQPT.evalBit_eq, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def, List.headD_cons]

private theorem nnreal_le_sqrt_of_avg_sq {m : ℕ} [NeZero m] (g : Fin m → ℝ≥0) (v : ℝ≥0)
    (hv : v = (∑ j : Fin m, g j ^ 2) / m) (i : Fin m) :
    g i ≤ NNReal.sqrt (m * v) := by
  refine NNReal.le_sqrt_iff_sq_le.mpr ?_
  rw [hv]
  have hpos : (0 : ℝ≥0) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [← mul_div_assoc, mul_comm (m : ℝ≥0), mul_div_cancel_right₀ _ hpos.ne']
  exact Finset.single_le_sum (f := fun j => g j ^ 2) (fun _ _ => zero_le) (Finset.mem_univ i)

private theorem uniform_bound_of_calib {real ideal : ℕ → ProbComp (List Bool)}
    {bound : ℕ → ℕ}
    (hsecure : PQIndistinguishable
      (fun n => ProbComp.eval (real n)) (fun n => ProbComp.eval (ideal n)))
    (hbound : ComputableInPolyTime bound encUnary encUnary) (A Qcal : ClassicalQPT)
    (hQcal_bit : ∀ n ch,
      Qcal.evalBit (encPair encUnary encBits (n, ch)) =
      (PMF.uniformOfFintype (Fin (dyadicSize (bound n)))).bind fun idx =>
        (PMF.uniformOfFintype Bool).bind fun trial =>
          ((if trial then (ProbComp.eval (real n)).bind fun w =>
              A.evalBit (encPair encNI encBits ((n, idx.val), w))
            else (ProbComp.eval (ideal n)).bind fun w =>
              A.evalBit (encPair encNI encBits ((n, idx.val), w))).bind fun accept =>
            (A.evalBit (encPair encNI encBits ((n, idx.val), ch))).map
              fun res => res == (if accept then trial else !trial))) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n idx, idx ≤ bound n →
      Game.advantage
        ((ProbComp.eval (real n)).bind fun w => A.evalBit (encPair encNI encBits ((n, idx), w)))
        ((ProbComp.eval (ideal n)).bind fun w => A.evalBit (encPair encNI encBits ((n, idx), w))) ≤
        ε n := by
  have hQcal_eval (n : ℕ) (D : PMF (List Bool)) :
      (D.bind fun ch => Qcal.evalBit (encPair encUnary encBits (n, ch))) =
      (PMF.uniformOfFintype (Fin (dyadicSize (bound n)))).bind fun idx =>
        (PMF.uniformOfFintype Bool).bind fun trial =>
          ((if trial then (ProbComp.eval (real n)).bind fun w =>
              A.evalBit (encPair encNI encBits ((n, idx.val), w))
            else (ProbComp.eval (ideal n)).bind fun w =>
              A.evalBit (encPair encNI encBits ((n, idx.val), w))).bind fun accept =>
            (D.bind fun w => A.evalBit (encPair encNI encBits ((n, idx.val), w))).map
              fun res => res == (if accept then trial else !trial)) := by
    simp_rw [hQcal_bit]
    rw [PMF.bind_comm D]
    congr 1; funext idx
    rw [PMF.bind_comm D]
    congr 1; funext trial
    rw [PMF.bind_comm D]
    congr 1; funext accept
    rw [PMF.map_bind]
  have hadv_eq (n : ℕ) :
      Game.advantage
        ((ProbComp.eval (real n)).bind fun ch => Qcal.evalBit (encPair encUnary encBits (n, ch)))
        ((ProbComp.eval (ideal n)).bind fun ch => Qcal.evalBit (encPair encUnary encBits (n, ch))) =
      (∑ idx : Fin (dyadicSize (bound n)),
        Game.advantage
          ((ProbComp.eval (real n)).bind fun w => A.evalBit (encPair encNI encBits ((n, idx.val),
            w)))
          ((ProbComp.eval (ideal n)).bind fun w =>
            A.evalBit (encPair encNI encBits ((n, idx.val), w))) ^ 2) / dyadicSize (bound n) := by
    rw [hQcal_eval n (ProbComp.eval (real n)), hQcal_eval n (ProbComp.eval (ideal n))]
    exact calibrated_uniform_advantage
      (fun idx : Fin (dyadicSize (bound n)) =>
        (ProbComp.eval (real n)).bind fun w => A.evalBit (encPair encNI encBits ((n, idx.val), w)))
      (fun idx : Fin (dyadicSize (bound n)) =>
        (ProbComp.eval (ideal n)).bind fun w => A.evalBit (encPair encNI encBits ((n, idx.val), w)))
  have hneg := hsecure Qcal
  have hscaled := hneg.polynomiallyBounded_mul
    (dyadicSize_polynomiallyBounded.comp hbound.polynomiallyBounded)
  refine ⟨_, hscaled.sqrt, fun n idx hidx => ?_⟩
  exact nnreal_le_sqrt_of_avg_sq
    (fun j : Fin (dyadicSize (bound n)) =>
      Game.advantage
        ((ProbComp.eval (real n)).bind fun w => A.evalBit (encPair encNI encBits ((n, j.val), w)))
        ((ProbComp.eval (ideal n)).bind fun w => A.evalBit (encPair encNI encBits ((n, j.val), w))))
    _ (hadv_eq n) ⟨idx, hidx.trans_lt (lt_dyadicSize (bound n))⟩

/-- Uniform-choice calibration for `ClassicalQPT` distinguishers: given efficiently samplable
indistinguishable ensembles `real` and `ideal` and a polynomial index bound `bound`, one
negligible function bounds the advantage of `A` simultaneously across all `idx ≤ bound n`. -/
theorem PQIndistinguishable.uniform_bound {real ideal : ℕ → ProbComp (List Bool)}
    {bound : ℕ → ℕ}
    (hsecure : PQIndistinguishable
      (fun n => ProbComp.eval (real n)) (fun n => ProbComp.eval (ideal n)))
    (hreal : IsPPTOn encUnary encBits real) (hideal : IsPPTOn encUnary encBits ideal)
    (hbound : ComputableInPolyTime bound encUnary encUnary) (A : ClassicalQPT) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n idx, idx ≤ bound n →
      Game.advantage
        ((ProbComp.eval (real n)).bind fun w => A.evalBit (encPair encNI encBits ((n, idx), w)))
        ((ProbComp.eval (ideal n)).bind fun w => A.evalBit (encPair encNI encBits ((n, idx), w))) ≤
        ε n :=
  uniform_bound_of_calib hsecure hbound A
    (buildCalibQPT real ideal bound hreal hideal hbound A)
    (evalBit_buildCalibQPT real ideal bound hreal hideal hbound A)

/-! ### Post-Quantum Label Extraction and Three-Source Extraction -/

/-- A `SamplablePair` with `PQHasGap pair gap` eventually satisfies `H(b | x) + gap n ≤ 1`,
witnessed by the trivial uniform-bit predictor. -/
theorem PQHasGap.eventually_entropy_add_gap_le_one {pair : SamplablePair} {gap : ℕ → ℝ}
    (hpair : PQHasGap pair gap) :
    ∀ᶠ n in atTop, PMF.conditionalEntropy (pair.joint n) + gap n ≤ 1 := by
  let A0 : ClassicalQPT :=
    { width := fun _ => 0
      program := fun _ => ProbOracleComp.sample ((fun b : Bool => [b]) <$> ProbComp.uniform Bool)
      polyTime_width := ComputableInPolyTime.const 0
      oraclePPT :=
        ((isPPTOn_uniform_bool encBits).map
          (ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool)
            (encOut := encBits) fun _ => rfl)).isOraclePPTOn }
  have hA0 (x : List Bool) : A0.evalBit x = PMF.uniformOfFintype Bool := by
    rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_eq]
    dsimp only [A0]
    rw [ProbOracleComp.runWith_sample, PMF.map_comp, PMF.map_comp, ProbComp.eval_map,
      ProbComp.eval_uniform, PMF.map_comp]
    have hfun : ((((fun bits : List Bool => bits.headD false) ∘ Prod.fst) ∘
        (fun a : List Bool => (a, zeroDevice 0))) ∘ fun b : Bool => [b]) = id := rfl
    rw [hfun, PMF.map_id]
  filter_upwards [hpair A0] with n hn
  have hhalf :
      (((ProbComp.eval (pair.sample n)).bind fun xb =>
        (A0.evalBit (encPair encUnary encBits (n, xb.1))).map fun b =>
          decide (b = xb.2)) true).toReal = 1 / 2 := by
    have hpt (xb : List Bool × Bool) :
        ((A0.evalBit (encPair encUnary encBits (n, xb.1))).map fun b => decide (b = xb.2)) =
        PMF.uniformOfFintype Bool := by
      rw [hA0]
      ext c
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      cases xb.2 <;> cases c <;> simp [PMF.uniformOfFintype_apply]
    simp_rw [hpt, PMF.bind_const, PMF.uniformOfFintype_apply, Fintype.card_bool]
    norm_num
  linarith

/-- Post-quantum indexed word-label extraction for uniform `ClassicalQPT` tests. -/
theorem PQHasGap.extract_indexed_word_labels {pair : SamplablePair} {gap : ℕ → ℝ}
    (hpair : PQHasGap pair gap) (realization : pair.SeedRealization) (choose : ℕ → ℕ)
    {candidates inverseSlack densityBound : ℕ → ℕ} {outputBits numerator : ℕ → ℕ → ℕ}
    (hcandidates : ComputableInPolyTime candidates encUnary encUnary)
    (houtput : ComputableInPolyTime (fun input => outputBits input.1 input.2)
      (encPair encUnary encUnary) encUnary)
    (hslack : ComputableInPolyTime inverseSlack encUnary encUnary)
    (hnumerator : ComputableInPolyTime (fun input => numerator input.1 input.2)
      (encPair encUnary encUnary) encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hchoose : ∀ᶠ n in atTop, choose n < candidates n)
    (hvalid : ∀ᶠ n in atTop, 0 < numerator n (choose n) ∧
      numerator n (choose n) ≤ dyadicSize (densityBound n) ∧
      (numerator n (choose n) : ℝ) / dyadicSize (densityBound n) ≤
        PMF.conditionalEntropy (pair.joint n) + gap n)
    (hbudget : ∀ᶠ n in atTop,
      outputBits n (choose n) +
        2 * (realization.sampleSlack inverseSlack n : ℝ) ≤
        realization.sampleCount inverseSlack n *
          ((numerator n (choose n) : ℝ) / dyadicSize (densityBound n)))
    (A : ClassicalQPT) :
    let count := realization.sampleCount inverseSlack
    Negligible (fun n => Game.advantage
      ((ProbComp.eval (do
        let samples ← OracleComp.replicate (count n) (pair.sample n)
        extractWordLabels (count n) (outputBits n (choose n)) samples)).bind fun result =>
          A.evalBit (encPair encNI encWordExtractionOutput ((n, choose n), result)))
      ((ProbComp.eval (extractWordLabelsIdeal (Prod.fst <$> pair.sample n) (count n)
        (outputBits n (choose n)))).bind fun result =>
          A.evalBit (encPair encNI encWordExtractionOutput ((n, choose n), result)))) := by
  classical
  let count := realization.sampleCount inverseSlack
  have hcount : ComputableInPolyTime count encUnary encUnary :=
    realization.isPolyTime_sampleCount hslack
  let decSeq : Decoder (encPair encNI encLabeledSamples) :=
    Decoder.pair decNI (Decoder.list (Decoder.pair Decoder.bits Decoder.bool))
  let prepSeq (raw : List Bool) : ProbComp (List Bool) := do
    let result ← extractWordLabels (count (decSeq.decode raw).1.1)
      (outputBits (decSeq.decode raw).1.1 (decSeq.decode raw).1.2)
      (decSeq.decode raw).2
    pure (encPair encNI encWordExtractionOutput ((decSeq.decode raw).1, result))
  have hprepSeq : IsPPTOn encBits encBits prepSeq := by
    have hd := decSeq.computableInPolyTime
    have hni := (ComputableInPolyTime.fst _ _).comp hd
    have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hni
    have hs := (ComputableInPolyTime.snd _ _).comp hd
    have hex := isPPTOn_extractWordLabels (hcount.comp hn) (houtput.comp hni) hs
    have hret : ComputableInPolyTime
        (fun p : List Bool × (List (List Bool) × List Bool × List Bool) =>
          encPair encNI encWordExtractionOutput ((decSeq.decode p.1).1, p.2))
        (encPair encBits encWordExtractionOutput) encBits :=
      (ComputableInPolyTime.of_eq (f := encPair encNI encWordExtractionOutput) (encOut := encBits)
        fun _ => rfl).comp ((hni.comp (.fst _ _)).prod (.snd _ _))
    exact hex.bind_with hret.isPPTOn
  let testQ : ClassicalQPT := A.bindProb prepSeq hprepSeq
  have htestQ_eval (n i : ℕ) (samples : List (List Bool × Bool)) :
      testQ.evalBit (encPair encNI encLabeledSamples ((n, i), samples)) =
      (ProbComp.eval (extractWordLabels (count n) (outputBits n i) samples)).bind fun result =>
        A.evalBit (encPair encNI encWordExtractionOutput ((n, i), result)) := by
    rw [ClassicalQPT.evalBit_eq]
    have hdecS : decSeq.1 (encPair encNI encLabeledSamples ((n, i), samples)) =
        ((n, i), samples) := decSeq.decode_enc _
    dsimp only [testQ]
    rw [ClassicalQPT.eval_bindProb]
    dsimp only [prepSeq]
    rw [hdecS, ProbComp.eval_bind, PMF.bind_bind, PMF.map_bind]
    congr 1; funext result
    rw [ProbComp.eval_pure, PMF.pure_bind, ClassicalQPT.evalBit_eq]
  let slack (n : ℕ) : ℝ := realization.sampleSlack inverseSlack n
  let error (n : ℕ) : ℝ :=
    2 * Real.exp (-2 * slack n ^ 2 / (count n * (realization.length n + n + 2 : ℕ) ^ 2)) +
      Real.sqrt (Fintype.card (BitString (outputBits n (choose n))) * (2 * (2 : ℝ) ^
        (-(count n * ((numerator n (choose n) : ℝ) / dyadicSize (densityBound n)) - slack n)))) / 2
  have herror_neg : Negligible (fun n => Real.toNNReal (error n)) := by
    apply negligible_of_eventually_le ExtractionSchedule.error_negligible
    filter_upwards [hbudget] with n hn
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (by positivity)]
    simpa only [error, slack, count, BitString, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
      ExtractionSchedule.error_le n (realization.length n) (inverseSlack n)
        (outputBits n (choose n)) ((numerator n (choose n) : ℝ) / dyadicSize (densityBound n)) hn
  apply negligible_iff_coe.mpr
  apply (Asymptotics.superpolynomialDecay_iff_abs_isBoundedUnder _
    tendsto_natCast_atTop_atTop).mpr
  intro degree
  have herror' : Asymptotics.SuperpolynomialDecay atTop (fun n : ℕ => (n : ℝ)) error :=
    (negligible_iff_coe.mp herror_neg).congr fun _ => Real.coe_toNNReal _ (by positivity)
  let inverseGap (n : ℕ) : ℕ := dyadicSize (count n) * (n + 1) ^ degree
  have hinverseGap : ComputableInPolyTime inverseGap encUnary encUnary :=
    (hcount.trans .unary_dyadicSize).unary_mul'
      (ComputableInPolyTime.unary_succ.trans (.unary_pow degree))
  have hgap_pos (n : ℕ) : 0 < inverseGap n :=
    Nat.mul_pos (dyadicSize_pos _) (Nat.pow_pos (by omega))
  have hmasks := hpair.eventually_exists_indexed_mask testQ hcandidates hcount
    hnumerator hdensity hinverseGap hgap_pos
  let maskBound (n : ℕ) : ℕ :=
    1024 * (count n + 1) * inverseGap n *
      dyadicSize (8 * inverseGap n * dyadicSize (densityBound n)) *
      dyadicSize (densityBound n) ^ 2
  have hmaskBound_pb : PolynomiallyBounded maskBound := by
    have hc := hcount.polynomiallyBounded
    have hg := hinverseGap.polynomiallyBounded
    have hd := (hdensity.trans .unary_dyadicSize).polynomiallyBounded
    have hr := dyadicSize_polynomiallyBounded.comp
      (((PolynomiallyBounded.const 8).mul hg).mul hd)
    exact (((((PolynomiallyBounded.const 1024).mul (hc.add (.const 1))).mul hg).mul hr).mul
      (hd.pow 2))
  have hmass := maskedSample_dyadic_mass_ge_eventually
    (fun n => pair.latentSample n) (fun _ => id) (fun _ => Prod.snd)
    realization.length maskBound hmaskBound_pb
    (by simpa only [pair.eval_latentSample] using realization.mass_ge)
  refine ⟨2, Filter.eventually_map.mpr ?_⟩
  filter_upwards [hmasks, hmass, hchoose, hvalid,
    (herror' degree).eventually_le_const (by norm_num : (0 : ℝ) < 1)] with
    n hmask hmass hindex ⟨hnumPos, hnumLe, hnumRatio⟩ hsmall
  obtain ⟨mask, hdense, hpositive, hdistinguish⟩ :=
    hmask (choose n) hindex hnumPos hnumLe hnumRatio
  let cont (output : List (List Bool) × BitString (outputBits n (choose n) * count n) ×
      BitString (outputBits n (choose n))) : PMF Bool :=
    A.evalBit (encPair encNI encWordExtractionOutput
      ((n, choose n), (output.1, List.ofFn output.2.1, List.ofFn output.2.2)))
  have hclose := maskedSample_extract_dist_bind_le (pair.latentSample n)
    (fun value => pair.encode n value.1) Prod.snd mask (count n) (realization.length n + n + 2)
    (hmass mask (fun value _ => hpositive value))
    (ProbComp.uniform (BitString (outputBits n (choose n) * count n)))
    (fun seed bits => LinearHash.hash
      (blocksEquiv (m := outputBits n (choose n)) (k := count n) seed) (ofList (count n) bits))
    (by simpa only [ProbComp.eval_uniform, ofList_ofFn] using
      LinearHash.isTwoUniversal_flat (count n) (outputBits n (choose n)))
    (slack := slack n) hdense (Nat.cast_nonneg _) cont
  rw [← coe_nndist, ← Game.advantage_eq_nndist] at hclose
  have hpublic : ProbComp.eval ((fun value => pair.encode n value.1) <$> pair.latentSample n) =
      ProbComp.eval (Prod.fst <$> pair.sample n) := by
    rw [ProbComp.eval_map, ProbComp.eval_map, pair.eval_latentSample, pair.eval_sample,
      PMF.map_comp]
    rfl
  have hreal_eq :
      (ProbComp.eval (do
        let samples ← OracleComp.replicate (count n) (pair.sample n)
        extractWordLabels (count n) (outputBits n (choose n)) samples)).bind (fun result =>
          A.evalBit (encPair encNI encWordExtractionOutput ((n, choose n), result))) =
      (ProbComp.eval (OracleComp.replicate (count n) (pair.sample n))).bind fun samples =>
        testQ.evalBit (encPair encNI encLabeledSamples ((n, choose n), samples)) := by
    rw [ProbComp.eval_bind, PMF.bind_bind]
    congr 1; funext samples
    exact (htestQ_eval n (choose n) samples).symm
  have hmask_eq :
      (ProbComp.eval (extractLabelsReal (maskedSample (pair.latentSample n)
        (fun value => pair.encode n value.1) Prod.snd mask) (count n)
        (ProbComp.uniform (BitString (outputBits n (choose n) * count n)))
        (fun seed bits => LinearHash.hash
          (blocksEquiv (m := outputBits n (choose n)) (k := count n) seed)
          (ofList (count n) bits)))).bind cont =
      (ProbComp.eval (OracleComp.replicate (count n) (maskedSample (pair.latentSample n)
        (fun value => pair.encode n value.1) Prod.snd mask))).bind fun samples =>
        testQ.evalBit (encPair encNI encLabeledSamples ((n, choose n), samples)) := by
    rw [extractLabelsReal, ProbComp.eval_bind, PMF.bind_bind]
    congr 1; funext samples
    rw [htestQ_eval, eval_extractWordLabels, PMF.bind_map]
    rfl
  have hideal_eq :
      (extractLabelsIdeal (Output := BitString (outputBits n (choose n)))
        ((fun value => pair.encode n value.1) <$> pair.latentSample n) (count n)
        (ProbComp.uniform (BitString (outputBits n (choose n) * count n)))).bind cont =
      (ProbComp.eval (extractWordLabelsIdeal (Prod.fst <$> pair.sample n) (count n)
        (outputBits n (choose n)))).bind fun result =>
          A.evalBit (encPair encNI encWordExtractionOutput ((n, choose n), result)) := by
    rw [eval_extractWordLabelsIdeal, PMF.bind_map]
    have hrep := ProbComp.eval_replicate_congr hpublic (count n)
    have hid_eq :
        extractLabelsIdeal (Output := BitString (outputBits n (choose n)))
          ((fun value => pair.encode n value.1) <$> pair.latentSample n) (count n)
          (ProbComp.uniform (BitString (outputBits n (choose n) * count n))) =
        extractLabelsIdeal (Output := BitString (outputBits n (choose n)))
          (Prod.fst <$> pair.sample n) (count n)
          (ProbComp.uniform (BitString (outputBits n (choose n) * count n))) := by
      simp only [extractLabelsIdeal, hrep]
    rw [hid_eq]
    rfl
  rw [hmask_eq, hideal_eq] at hclose
  have htri := NNReal.coe_le_coe.mpr (Game.advantage_triangle
    ((ProbComp.eval (OracleComp.replicate (count n) (pair.sample n))).bind fun samples =>
      testQ.evalBit (encPair encNI encLabeledSamples ((n, choose n), samples)))
    ((ProbComp.eval (OracleComp.replicate (count n) (maskedSample (pair.latentSample n)
      (fun value => pair.encode n value.1) Prod.snd mask))).bind fun samples =>
      testQ.evalBit (encPair encNI encLabeledSamples ((n, choose n), samples)))
    ((ProbComp.eval (extractWordLabelsIdeal (Prod.fst <$> pair.sample n) (count n)
      (outputBits n (choose n)))).bind fun result =>
        A.evalBit (encPair encNI encWordExtractionOutput ((n, choose n), result))))
  rw [NNReal.coe_add] at htri
  have htotal :
      (Game.advantage
        ((ProbComp.eval (do
          let samples ← OracleComp.replicate (count n) (pair.sample n)
          extractWordLabels (count n) (outputBits n (choose n)) samples)).bind fun result =>
            A.evalBit (encPair encNI encWordExtractionOutput ((n, choose n), result)))
        ((ProbComp.eval (extractWordLabelsIdeal (Prod.fst <$> pair.sample n) (count n)
          (outputBits n (choose n)))).bind fun result =>
            A.evalBit (encPair encNI encWordExtractionOutput ((n, choose n), result))) : ℝ) ≤
      (dyadicSize (count n) : ℝ) / inverseGap n + error n := by
    rw [hreal_eq]
    have hclose' :
        (Game.advantage
          ((ProbComp.eval (OracleComp.replicate (count n) (maskedSample (pair.latentSample n)
            (fun value => pair.encode n value.1) Prod.snd mask))).bind fun samples =>
            testQ.evalBit (encPair encNI encLabeledSamples ((n, choose n), samples)))
          ((ProbComp.eval (extractWordLabelsIdeal (Prod.fst <$> pair.sample n) (count n)
            (outputBits n (choose n)))).bind fun result =>
              A.evalBit (encPair encNI encWordExtractionOutput ((n, choose n), result))) : ℝ) ≤
        error n := hclose
    linarith [hdistinguish, hclose', htri]
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (Game.advantage _ _).coe_nonneg)]
  have hprecision : (n : ℝ) ^ degree * ((dyadicSize (count n) : ℝ) / inverseGap n) ≤ 1 := by
    have hdyadic : (dyadicSize (count n) : ℝ) ≠ 0 := by exact_mod_cast (dyadicSize_pos _).ne'
    simp only [inverseGap, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      div_mul_eq_div_div, div_self hdyadic, mul_one_div]
    refine (div_le_one (by positivity)).mpr ?_
    gcongr; linarith
  have h := mul_le_mul_of_nonneg_left htotal (pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) degree)
  rw [mul_add] at h
  change (n : ℝ) ^ degree * error n ≤ 1 at hsmall
  linarith only [h, hprecision, hsmall]

/-- Post-quantum three-source extraction for an indexed candidate choice. -/
theorem PQHasGap.extract_indexed_three {pair : SamplablePair} {gap : ℕ → ℝ}
    (hpair : PQHasGap pair gap) (saved : pair.SeedRealization) (choose : ℕ → ℕ)
    {candidates bound inverseSlack densityBound : ℕ → ℕ}
    {observationBits labelBits remainingBits numerator : ℕ → ℕ → ℕ}
    (efficient : ThreeSource.Efficient candidates bound inverseSlack densityBound
      observationBits labelBits remainingBits numerator)
    (hfits : ∀ n observation, observation ∈ ((pair.joint n).map Prod.fst).support →
      (pair.encode n observation).length ≤ bound n)
    (hchoose : ∀ᶠ n in atTop, choose n < candidates n)
    (hvalid : ∀ᶠ n in atTop, 0 < numerator n (choose n) ∧
      numerator n (choose n) ≤ dyadicSize (densityBound n) ∧
      (numerator n (choose n) : ℝ) / dyadicSize (densityBound n) ≤
        conditionalEntropy (pair.joint n) + gap n)
    (hfirst : ∀ᶠ n in atTop, observationBits n (choose n) = 0 ∨
      observationBits n (choose n) + 2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n * entropy ((pair.joint n).map Prod.fst))
    (hmiddle : ∀ᶠ n in atTop,
      labelBits n (choose n) + 2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          ((numerator n (choose n) : ℝ) / dyadicSize (densityBound n)))
    (hlast : ∀ᶠ n in atTop, remainingBits n (choose n) = 0 ∨
      remainingBits n (choose n) + 2 * (saved.sampleSlack inverseSlack n : ℝ) ≤
        saved.sampleCount inverseSlack n *
          (saved.length n - entropy ((pair.joint n).map Prod.fst) -
            conditionalEntropy (pair.joint n)))
    (A : ClassicalQPT) :
    let count := saved.sampleCount inverseSlack
    Negligible (fun n => Game.advantage
      ((ProbComp.eval (ThreeSource.extract (count n) (saved.length n) (bound n)
        (observationBits n (choose n)) (labelBits n (choose n)) (remainingBits n (choose n))
        (saved.sampleWithSeed n))).bind fun w =>
          A.evalBit (encPair encNI encBits ((n, choose n), w)))
      ((uniformList (ThreeSource.outputLength (count n) (saved.length n) (bound n)
        (observationBits n (choose n)) (labelBits n (choose n))
        (remainingBits n (choose n)))).bind fun w =>
          A.evalBit (encPair encNI encBits ((n, choose n), w)))) := by
  let count := saved.sampleCount inverseSlack
  have hcount := saved.isPolyTime_sampleCount efficient.slack_isPolyTime
  let continuation (n : ℕ) (w : List Bool) : Game :=
    A.evalBit (encPair encNI encBits ((n, choose n), w))
  have third := (ThreeSource.replace_remaining saved bound inverseSlack
    (fun n => observationBits n (choose n)) (fun n => labelBits n (choose n))
    (fun n => remainingBits n (choose n)) hlast) continuation trivial
  have first := (ThreeSource.replace_observations saved bound inverseSlack
    (fun n => observationBits n (choose n)) (fun n => labelBits n (choose n))
    (fun n => remainingBits n (choose n)) hfits hfirst) continuation trivial
  let decMid : Decoder (encPair encNI encWordExtractionOutput) := Decoder.pair decNI
    (Decoder.pair (Decoder.list Decoder.bits) (Decoder.pair Decoder.bits Decoder.bits))
  let prepMid (raw : List Bool) : ProbComp (List Bool) := do
    let front ← ThreeSource.finish (bound (decMid.decode raw).1.1)
      (observationBits (decMid.decode raw).1.1 (decMid.decode raw).1.2)
      (decMid.decode raw).2
    let suffix ← BitString.sampleList
      (remainingBits (decMid.decode raw).1.1 (decMid.decode raw).1.2 *
        (count (decMid.decode raw).1.1 * saved.length (decMid.decode raw).1.1) +
        remainingBits (decMid.decode raw).1.1 (decMid.decode raw).1.2)
    pure (encPair encNI encBits ((decMid.decode raw).1, front ++ suffix))
  have hprepMid : IsPPTOn encBits encBits prepMid := by
    have hd := decMid.computableInPolyTime
    have hni := (ComputableInPolyTime.fst _ _).comp hd
    have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hni
    have hm := (ComputableInPolyTime.snd _ _).comp hd
    have hfin := ThreeSource.isPPTOn_finish (efficient.bound_isPolyTime.comp hn)
      (efficient.observation_isPolyTime.comp hni) hm
    have hrem : ComputableInPolyTime
        (fun p : List Bool × List Bool => remainingBits (decMid.decode p.1).1.1
          (decMid.decode p.1).1.2) (encPair encBits encBits) encUnary :=
      efficient.remaining_isPolyTime.comp (hni.comp (.fst _ _))
    have hcs : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          count (decMid.decode p.1).1.1 * saved.length (decMid.decode p.1).1.1)
        (encPair encBits encBits) encUnary :=
      (hcount.unary_mul' saved.length_isPolyTime).comp (hn.comp (.fst _ _))
    have hsuf : IsPPTOn (encPair encBits encBits) encBits
        (fun p : List Bool × List Bool =>
          BitString.sampleList (remainingBits (decMid.decode p.1).1.1 (decMid.decode p.1).1.2 *
            (count (decMid.decode p.1).1.1 * saved.length (decMid.decode p.1).1.1) +
            remainingBits (decMid.decode p.1).1.1 (decMid.decode p.1).1.2)) :=
      ((hrem.unary_mul' hcs).unary_add' hrem).sampleList
    have hret : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool =>
          encPair encNI encBits ((decMid.decode p.1.1).1, p.1.2 ++ p.2))
        (encPair (encPair encBits encBits) encBits) encBits :=
      (ComputableInPolyTime.of_eq (f := encPair encNI encBits) (encOut := encBits)
        fun _ => rfl).comp
        ((hni.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))).prod
          (ComputableInPolyTime.bitsAppend
            ((ComputableInPolyTime.snd _ _).comp (.fst _ _)) (.snd _ _)))
    exact hfin.bind_with (hsuf.bind_with hret.isPPTOn)
  let Amid : ClassicalQPT := A.bindProb prepMid hprepMid
  have hAmid_eval (n i : ℕ) (middle : List (List Bool) × List Bool × List Bool) :
      Amid.evalBit (encPair encNI encWordExtractionOutput ((n, i), middle)) =
      (ProbComp.eval (ThreeSource.finish (bound n) (observationBits n i) middle)).bind
        fun front =>
          (BitString.uniformList
            (remainingBits n i * (count n * saved.length n) + remainingBits n i)).bind
            fun suffix => A.evalBit (encPair encNI encBits ((n, i), front ++ suffix)) := by
    rw [ClassicalQPT.evalBit_eq]
    have hdecM : decMid.1 (encPair encNI encWordExtractionOutput ((n, i), middle)) =
        ((n, i), middle) := decMid.decode_enc _
    dsimp only [Amid]
    rw [ClassicalQPT.eval_bindProb]
    dsimp only [prepMid]
    rw [hdecM, ProbComp.eval_bind, PMF.bind_bind, PMF.map_bind]
    congr 1; funext front
    rw [ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_bind, PMF.map_bind]
    congr 1; funext suffix
    rw [ProbComp.eval_pure, PMF.pure_bind, ClassicalQPT.evalBit_eq]
  have hmid_raw := hpair.extract_indexed_word_labels saved choose efficient.candidates_isPolyTime
    efficient.label_isPolyTime efficient.slack_isPolyTime efficient.numerator_isPolyTime
    efficient.density_isPolyTime hchoose hvalid hmiddle Amid
  have middle : Negligible (fun n => Game.advantage
      ((ProbComp.eval (ThreeSource.withoutSeeds (count n) (saved.length n) (bound n)
        (observationBits n (choose n)) (labelBits n (choose n)) (remainingBits n (choose n))
        (pair.sample n))).bind (continuation n))
      ((ProbComp.eval (ThreeSource.withoutLabels (count n) (saved.length n) (bound n)
        (observationBits n (choose n)) (labelBits n (choose n)) (remainingBits n (choose n))
        (Prod.fst <$> pair.sample n))).bind (continuation n))) := by
    refine hmid_raw.congr fun n => ?_
    have hlhs :
        (ProbComp.eval (do
          let samples ← OracleComp.replicate (count n) (pair.sample n)
          extractWordLabels (count n) (labelBits n (choose n)) samples)).bind (fun result =>
            Amid.evalBit (encPair encNI encWordExtractionOutput ((n, choose n), result))) =
        (ProbComp.eval (ThreeSource.withoutSeeds (count n) (saved.length n) (bound n)
          (observationBits n (choose n)) (labelBits n (choose n)) (remainingBits n (choose n))
          (pair.sample n))).bind (continuation n) := by
      simp only [ThreeSource.withoutSeeds, ProbComp.eval_bind, ProbComp.eval_pure,
        BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind, hAmid_eval, continuation]
    have hrhs :
        (ProbComp.eval (extractWordLabelsIdeal (Prod.fst <$> pair.sample n) (count n)
          (labelBits n (choose n)))).bind (fun result =>
            Amid.evalBit (encPair encNI encWordExtractionOutput ((n, choose n), result))) =
        (ProbComp.eval (ThreeSource.withoutLabels (count n) (saved.length n) (bound n)
          (observationBits n (choose n)) (labelBits n (choose n)) (remainingBits n (choose n))
          (Prod.fst <$> pair.sample n))).bind (continuation n) := by
      have h1 :
          (ProbComp.eval (extractWordLabelsIdeal (Prod.fst <$> pair.sample n) (count n)
            (labelBits n (choose n)))).bind (fun result =>
              Amid.evalBit (encPair encNI encWordExtractionOutput ((n, choose n), result))) =
          (ProbComp.eval (extractWordLabelsIdeal (Prod.fst <$> pair.sample n) (count n)
            (labelBits n (choose n)) >>=
            ThreeSource.finish (bound n) (observationBits n (choose n)))).bind fun front =>
              (BitString.uniformList
                (remainingBits n (choose n) * (count n * saved.length n) +
                  remainingBits n (choose n))).bind fun suffix =>
                continuation n (front ++ suffix) := by
        simp only [ProbComp.eval_bind, PMF.bind_bind, hAmid_eval, continuation]
      rw [h1, ThreeSource.eval_ideal_labels]
      simp only [ThreeSource.withoutLabels, ProbComp.eval_bind, ProbComp.eval_pure,
        BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
    rw [hlhs, hrhs]
  exact negligible_of_le (third.add (middle.add first)) fun n =>
    (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl (Game.advantage_triangle _ _ _))

end Papers.arxiv_2506_19542
