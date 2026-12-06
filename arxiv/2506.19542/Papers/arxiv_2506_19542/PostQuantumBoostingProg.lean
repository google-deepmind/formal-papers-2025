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

public import Papers.arxiv_2506_19542.PostQuantumBoostingAnalytic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform `ClassicalQPT` Boosting Candidates and Empirical Voting

This module constructs Stages 1–4 of the uniform `ClassicalQPT` boosting predictor used in the
post-quantum Holenstein hard-core boosting reduction (`PostQuantumBoosting.lean`): candidate
representation (`BoostCode`), clocked boosting state (`BoostState`), problem schedule
(`BoostSpec`), candidate evaluation (`evalCodeQPT`), empirical vote collection (`evalVotesQPT`),
empirical weight masking (`approxMaskQPT`, `sampleMaskedQPT`), and candidate sampling
(`sampleCandQPT`). Stages 5–7 live in `PostQuantumBoostingTrain.lean`.

## Main definitions

* `Papers.arxiv_2506_19542.BoostCode`, `BoostState`, `BoostSpec`: candidate representation,
  clocked boosting state, and problem-parameter bundle.
* `Papers.arxiv_2506_19542.BoostSpec.evalCodeQPT`, `evalVotesQPT`, `approxMaskQPT`,
  `sampleMaskedQPT`, `sampleCandQPT`: Stages 1–4 of the uniform `ClassicalQPT` boosting pipeline.

## Main results

* `Papers.arxiv_2506_19542.bindIterate_append_eq_pmfReplicate`: generic list-collection law for
  `bindIterate`.
* `Papers.arxiv_2506_19542.BoostSpec.evalBit_evalCodeQPT`, `eval_evalVotesQPT`,
  `evalBit_approxMaskQPT`, `eval_sampleMaskedQPT`, `eval_sampleCandQPT`: exact `PMF` semantics
  for Stages 1–4 of the uniform `ClassicalQPT` boosting predictor.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Probability.PMF Cslib.Crypto ProbComp
open Cslib.Crypto.Pseudoentropy Cslib.Crypto.Pseudoentropy.Boosting BitString
open Turing.MultiTapeTM Filter
open scoped NNReal BigOperators

/-! ### Generic List-Collection Law for `bindIterate` -/

/-- Collecting `k` independent draws from `p : PMF α` by appending to a list equals
`pmfReplicate k p`. -/
theorem bindIterate_append_eq_pmfReplicate {α : Type} (p : PMF α) (k : ℕ) :
    bindIterate k (fun l : List α => p.map fun a => l ++ [a]) [] = pmfReplicate k p := by
  induction k with
  | zero => rw [bindIterate_zero, pmfReplicate_zero]
  | succ k ih => rw [bindIterate_succ, ih, pmfReplicate_snoc]

/-- Helper for `encList` length when every element has encoded length at most `B`. -/
theorem length_encList_le_of_forall {α : Type*} (enc : α ↪ List Bool) {l : List α} {B : ℕ}
    (hB : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha : (enc a).length ≤ B := hB a (List.mem_cons_self ..)
    have hl := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    have hmul : (l.length + 1) * (2 * B + 1) = (2 * B + 1) + l.length * (2 * B + 1) := by ring
    omega

/-! ### Encodings for Signed Candidates and Boosting States -/

/-- A signed sequence-hybrid candidate `(neg, (split, (pre, suf)))`. -/
abbrev BoostCode :=
  Bool × (ℕ × List (List Bool × Bool) × List (List Bool × Bool))

/-- Canonical encoding of `BoostCode`. -/
abbrev encBoostCode : BoostCode ↪ List Bool :=
  encPair encBool (encPair encUnary (encPair encLabeledSamples encLabeledSamples))

/-- Total polynomial-time decoder for `encBoostCode`. -/
@[expose] def decBoostCode : Decoder encBoostCode :=
  Decoder.bool.pair (Decoder.unary.pair
    ((Decoder.list (Decoder.bits.pair Decoder.bool)).pair
      (Decoder.list (Decoder.bits.pair Decoder.bool))))

/-- Fallback candidate code used for out-of-range indexing. -/
@[expose] def fallbackBoostCode : BoostCode := (false, (0, ([], [])))

/-- Boosting state `(codes, threshold, stopped)`. -/
abbrev BoostState := List BoostCode × ℕ × Bool

/-- Canonical encoding of `BoostState`. -/
abbrev encBoostState : BoostState ↪ List Bool :=
  encPair (encList encBoostCode) (encPair encUnary encBool)

/-- Total polynomial-time decoder for `encBoostState`. -/
@[expose] def decBoostState : Decoder encBoostState :=
  (Decoder.list decBoostCode).pair (Decoder.unary.pair Decoder.bool)

/-- Encoding of a single labeled sample `(obs, truth)`. -/
abbrev encSample : List Bool × Bool ↪ List Bool := encPair encBits encBool

/-- Total polynomial-time decoder for `encSample`. -/
@[expose] def decSample : Decoder encSample := Decoder.bits.pair Decoder.bool

/-- Encoding of the `(n, i)` parameter pair. -/
abbrev encNI : ℕ × ℕ ↪ List Bool := encPair encUnary encUnary

/-- Total polynomial-time decoder for `encNI`. -/
@[expose] def decNI : Decoder encNI := Decoder.unary.pair Decoder.unary

/-! ### Boosting Problem Specification & Parameter Schedules -/

/-- Problem data for an indexed post-quantum sequence-masking instance. -/
structure BoostSpec where
  /-- Underlying samplable observation-label pair. -/
  pair : SamplablePair
  /-- Uniform `ClassicalQPT` indexed sequence distinguisher receiving `((n, i), samples)`. -/
  test : ClassicalQPT
  /-- Repetition count `count n`. -/
  count : ℕ → ℕ
  /-- Dyadic density resolution parameter `densityBound n`. -/
  densityBound : ℕ → ℕ
  /-- Inverse distinguishing gap parameter `inverseGap n`. -/
  inverseGap : ℕ → ℕ
  /-- Indexed density numerator `numerator n i`. -/
  numerator : ℕ → ℕ → ℕ
  /-- `count` is unary polynomial-time. -/
  hcount : ComputableInPolyTime count encUnary encUnary
  /-- `numerator` is unary polynomial-time. -/
  hnumerator : ComputableInPolyTime (fun p : ℕ × ℕ => numerator p.1 p.2) encNI encUnary
  /-- `densityBound` is unary polynomial-time. -/
  hdensity : ComputableInPolyTime densityBound encUnary encUnary
  /-- `inverseGap` is unary polynomial-time. -/
  hinverseGap : ComputableInPolyTime inverseGap encUnary encUnary
  /-- `inverseGap` is strictly positive. -/
  hgap_pos : ∀ n, 0 < inverseGap n

namespace BoostSpec

variable (S : BoostSpec)

/-- Dyadic denominator `D n = dyadicSize (densityBound n)`. -/
@[expose] def D (n : ℕ) : ℕ := dyadicSize (S.densityBound n)

/-- Rate bound `8 * inverseGap n * D n`. -/
@[expose] def rateBound (n : ℕ) : ℕ := 8 * S.inverseGap n * S.D n

/-- Inverse learning rate `invRate n = dyadicSize (rateBound n)`. -/
@[expose] def invRate (n : ℕ) : ℕ := dyadicSize (S.rateBound n)

/-- Clock bound `7 * (invRate n)^2 * D n`. -/
@[expose] def clock (n : ℕ) : ℕ := 7 * S.invRate n ^ 2 * S.D n

/-- Slope-grid bound `256 * clock n * invRate n * (D n)^2`. -/
@[expose] def precBound (n : ℕ) : ℕ := 256 * S.clock n * S.invRate n * S.D n ^ 2

/-- Slope-grid denominator `invPrec n = dyadicSize (precBound n)`. -/
@[expose] def invPrec (n : ℕ) : ℕ := dyadicSize (S.precBound n)

/-- Unified empirical-margin inverse accuracy `1024 * (count n + 1) * inverseGap n * invRate n *
(D n)^2`. -/
@[expose] def invEps (n : ℕ) : ℕ :=
  1024 * (S.count n + 1) * S.inverseGap n * S.invRate n * S.D n ^ 2

/-- Pre-dyadic copy-count bound `4 * (clock n + 1) * (invEps n)^3`. -/
@[expose] def kBound (n : ℕ) : ℕ := 4 * (S.clock n + 1) * S.invEps n ^ 3

/-- Power-of-two empirical vote copy count `K n = dyadicSize (kBound n)`. -/
@[expose] def K (n : ℕ) : ℕ := dyadicSize (S.kBound n)

/-- Candidate pool size `(n + 1) * (4 * inverseGap n)^2`. -/
@[expose] def poolSize (n : ℕ) : ℕ := (n + 1) * (4 * S.inverseGap n) ^ 2

/-- Candidate validation trials `(n + 1) * (16 * inverseGap n)^2`. -/
@[expose] def candTrials (n : ℕ) : ℕ := (n + 1) * (16 * S.inverseGap n) ^ 2

/-- Density-shift test trials `(n + 1) * (64 * invRate n * D n)^2`. -/
@[expose] def shiftTrials (n : ℕ) : ℕ := (n + 1) * (64 * S.invRate n * S.D n) ^ 2

/-- Majority-stopping test trials `(n + 1) * (64 * D n)^2`. -/
@[expose] def stopTrials (n : ℕ) : ℕ := (n + 1) * (64 * S.D n) ^ 2

/-- Final slope-selection trials `(n + 1) * (512 * invRate n * (D n)^2)^2`. -/
@[expose] def slopeTrials (n : ℕ) : ℕ := (n + 1) * (512 * S.invRate n * S.D n ^ 2) ^ 2

/-- Parameter formula for `rateBound`. -/
theorem rateBound_eq (n : ℕ) : S.rateBound n = 8 * S.inverseGap n * S.D n := rfl

/-- Parameter formula for `invRate`. -/
theorem invRate_eq (n : ℕ) : S.invRate n = dyadicSize (S.rateBound n) := rfl

/-- Parameter formula for `clock`. -/
theorem clock_eq (n : ℕ) : S.clock n = 7 * S.invRate n ^ 2 * S.D n := rfl

/-- Parameter formula for `precBound`. -/
theorem precBound_eq (n : ℕ) : S.precBound n = 256 * S.clock n * S.invRate n * S.D n ^ 2 := rfl

/-- Parameter formula for `invPrec`. -/
theorem invPrec_eq (n : ℕ) : S.invPrec n = dyadicSize (S.precBound n) := rfl

/-- Parameter formula for `invEps`. -/
theorem invEps_eq (n : ℕ) :
    S.invEps n = 1024 * (S.count n + 1) * S.inverseGap n * S.invRate n * S.D n ^ 2 := rfl

/-- Parameter formula for `kBound`. -/
theorem kBound_eq (n : ℕ) : S.kBound n = 4 * (S.clock n + 1) * S.invEps n ^ 3 := rfl

/-- Parameter formula for `K`. -/
theorem K_eq (n : ℕ) : S.K n = dyadicSize (S.kBound n) := rfl

/-- Parameter formula for `poolSize`. -/
theorem poolSize_eq (n : ℕ) : S.poolSize n = (n + 1) * (4 * S.inverseGap n) ^ 2 := rfl

/-- Parameter formula for `slopeTrials`. -/
theorem slopeTrials_eq (n : ℕ) : S.slopeTrials n = (n + 1) * (512 * S.invRate n * S.D n ^ 2) ^ 2 :=
  rfl

/-- Polynomial upper bound (at least `2`) on `(encSample xb).length` for every
`xb ∈ (pair.sample n).support`. -/
noncomputable def obsBound (n : ℕ) : ℕ :=
  let h := IsPPTOn.exists_output_length_bound S.pair.efficient
  Classical.choose h * (n + 1) ^ Classical.choose (Classical.choose_spec h) + 2

theorem obsBound_ge_two (n : ℕ) : 2 ≤ S.obsBound n := by
  dsimp only [obsBound]; omega

theorem obsBound_spec (n : ℕ) {xb : List Bool × Bool}
    (hxb : xb ∈ (ProbComp.eval (S.pair.sample n)).support) :
    (encSample xb).length ≤ S.obsBound n := by
  unfold obsBound
  dsimp only
  refine le_trans ?_ (Nat.le_add_right _ 2)
  simpa only [encUnary_apply, List.length_replicate] using
    Classical.choose_spec (Classical.choose_spec
      (IsPPTOn.exists_output_length_bound S.pair.efficient)) n xb hxb

theorem obsBound_flip (n : ℕ) {obs : List Bool} {b b' : Bool}
    (hxb : (obs, b) ∈ (ProbComp.eval (S.pair.sample n)).support) :
    (encSample (obs, b')).length ≤ S.obsBound n := by
  have h := S.obsBound_spec n hxb
  simpa only [length_encPair, encBool_apply, List.length_singleton] using h

theorem polyTime_D : ComputableInPolyTime S.D encUnary encUnary :=
  ComputableInPolyTime.unary_dyadicSize.comp S.hdensity

theorem polyTime_rateBound : ComputableInPolyTime S.rateBound encUnary encUnary :=
  ((ComputableInPolyTime.const 8).unary_mul' S.hinverseGap).unary_mul' S.polyTime_D

theorem polyTime_invRate : ComputableInPolyTime S.invRate encUnary encUnary :=
  ComputableInPolyTime.unary_dyadicSize.comp S.polyTime_rateBound

theorem polyTime_clock : ComputableInPolyTime S.clock encUnary encUnary :=
  ((ComputableInPolyTime.const 7).unary_mul'
    ((ComputableInPolyTime.unary_pow 2).comp S.polyTime_invRate)).unary_mul' S.polyTime_D

theorem polyTime_precBound : ComputableInPolyTime S.precBound encUnary encUnary :=
  (((ComputableInPolyTime.const 256).unary_mul' S.polyTime_clock).unary_mul'
    S.polyTime_invRate).unary_mul' ((ComputableInPolyTime.unary_pow 2).comp S.polyTime_D)

theorem polyTime_invPrec : ComputableInPolyTime S.invPrec encUnary encUnary :=
  ComputableInPolyTime.unary_dyadicSize.comp S.polyTime_precBound

theorem polyTime_invEps : ComputableInPolyTime S.invEps encUnary encUnary :=
  ((((ComputableInPolyTime.const 1024).unary_mul'
    (S.hcount.unary_add' (.const 1))).unary_mul' S.hinverseGap).unary_mul'
    S.polyTime_invRate).unary_mul' ((ComputableInPolyTime.unary_pow 2).comp S.polyTime_D)

theorem polyTime_kBound : ComputableInPolyTime S.kBound encUnary encUnary :=
  ((ComputableInPolyTime.const 4).unary_mul'
    (S.polyTime_clock.unary_add' (.const 1))).unary_mul'
    ((ComputableInPolyTime.unary_pow 3).comp S.polyTime_invEps)

theorem polyTime_K : ComputableInPolyTime S.K encUnary encUnary :=
  ComputableInPolyTime.unary_dyadicSize.comp S.polyTime_kBound

theorem polyTime_poolSize : ComputableInPolyTime S.poolSize encUnary encUnary :=
  (ComputableInPolyTime.id'.unary_add' (.const 1)).unary_mul'
    ((ComputableInPolyTime.unary_pow 2).comp
      ((ComputableInPolyTime.const 4).unary_mul' S.hinverseGap))

theorem polyTime_candTrials : ComputableInPolyTime S.candTrials encUnary encUnary :=
  (ComputableInPolyTime.id'.unary_add' (.const 1)).unary_mul'
    ((ComputableInPolyTime.unary_pow 2).comp
      ((ComputableInPolyTime.const 16).unary_mul' S.hinverseGap))

theorem polyTime_shiftTrials : ComputableInPolyTime S.shiftTrials encUnary encUnary :=
  (ComputableInPolyTime.id'.unary_add' (.const 1)).unary_mul'
    ((ComputableInPolyTime.unary_pow 2).comp
      (((ComputableInPolyTime.const 64).unary_mul' S.polyTime_invRate).unary_mul' S.polyTime_D))

theorem polyTime_stopTrials : ComputableInPolyTime S.stopTrials encUnary encUnary :=
  (ComputableInPolyTime.id'.unary_add' (.const 1)).unary_mul'
    ((ComputableInPolyTime.unary_pow 2).comp
      ((ComputableInPolyTime.const 64).unary_mul' S.polyTime_D))

theorem polyTime_slopeTrials : ComputableInPolyTime S.slopeTrials encUnary encUnary :=
  (ComputableInPolyTime.id'.unary_add' (.const 1)).unary_mul'
    ((ComputableInPolyTime.unary_pow 2).comp
      (((ComputableInPolyTime.const 512).unary_mul' S.polyTime_invRate).unary_mul'
        ((ComputableInPolyTime.unary_pow 2).comp S.polyTime_D)))

theorem polyTime_obsBound : ComputableInPolyTime S.obsBound encUnary encUnary := by
  unfold obsBound
  exact ((ComputableInPolyTime.const _).unary_mul'
    ((ComputableInPolyTime.unary_pow _).comp
      (ComputableInPolyTime.id'.unary_add' (.const 1)))).unary_add' (.const 2)

/-- Polynomial upper bound on `(encBoostCode c).length` for valid sampled codes at parameter `n`. -/
noncomputable def codeLenBound (n : ℕ) : ℕ :=
  6 + 2 * dyadicSize (S.count n) +
    (4 * dyadicSize (S.count n) + S.count n) * (2 * S.obsBound n + 1)

theorem polyTime_codeLenBound : ComputableInPolyTime S.codeLenBound encUnary encUnary := by
  have hd : ComputableInPolyTime (fun n => dyadicSize (S.count n)) encUnary encUnary :=
    ComputableInPolyTime.unary_dyadicSize.comp S.hcount
  have h1 := ((ComputableInPolyTime.const 6).unary_add'
    ((ComputableInPolyTime.const 2).unary_mul' hd))
  have h2 := (((ComputableInPolyTime.const 4).unary_mul' hd).unary_add' S.hcount).unary_mul'
    (((ComputableInPolyTime.const 2).unary_mul' S.polyTime_obsBound).unary_add' (.const 1))
  exact h1.unary_add' h2

theorem length_encBoostCode_fallback_le (n : ℕ) :
    (encBoostCode fallbackBoostCode).length ≤ S.codeLenBound n := by
  simp only [fallbackBoostCode, encBoostCode, length_encPair, encBool_apply, List.length_singleton,
    encUnary_apply, List.length_replicate, encLabeledSamples, encList_nil, List.length_nil,
    codeLenBound]
  omega

theorem length_encBoostCode_le {n : ℕ} {c : BoostCode}
    (hsplit : c.2.1 ≤ dyadicSize (S.count n))
    (hpre_len : c.2.2.1.length ≤ dyadicSize (S.count n))
    (hsuf_len : c.2.2.2.length ≤ S.count n)
    (hpre : ∀ p ∈ c.2.2.1, (encSample p).length ≤ S.obsBound n)
    (hsuf : ∀ p ∈ c.2.2.2, (encSample p).length ≤ S.obsBound n) :
    (encBoostCode c).length ≤ S.codeLenBound n := by
  rcases c with ⟨neg, split, pre, suf⟩
  dsimp only at hsplit hpre_len hsuf_len hpre hsuf
  have hp : (encLabeledSamples pre).length ≤ dyadicSize (S.count n) * (2 * S.obsBound n + 1) :=
    (length_encList_le_of_forall encSample hpre).trans
      (Nat.mul_le_mul_right _ hpre_len)
  have hs : (encLabeledSamples suf).length ≤ S.count n * (2 * S.obsBound n + 1) :=
    (length_encList_le_of_forall encSample hsuf).trans
      (Nat.mul_le_mul_right _ hsuf_len)
  simp only [encBoostCode, length_encPair, encBool_apply, List.length_singleton, encUnary_apply,
    List.length_replicate, codeLenBound]
  have hmul :
      2 * (dyadicSize (S.count n) * (2 * S.obsBound n + 1)) +
        S.count n * (2 * S.obsBound n + 1) ≤
      (4 * dyadicSize (S.count n) + S.count n) * (2 * S.obsBound n + 1) := by
    have : (4 * dyadicSize (S.count n) + S.count n) * (2 * S.obsBound n + 1) =
        4 * (dyadicSize (S.count n) * (2 * S.obsBound n + 1)) +
          S.count n * (2 * S.obsBound n + 1) := by ring
    omega
  omega

/-! ### Stage 1: Evaluating One Signed Candidate (`evalCodeQPT`) -/

/-- Exact `PMF` semantics of evaluating signed candidate `code` on observation `obs`. -/
@[expose] noncomputable def evalCodePMF (n i : ℕ) (code : BoostCode) (obs : List Bool) : PMF Bool :=
  (pmfBitPredictor fun trial =>
    if code.2.1 < S.count n then
      S.test.evalBit (encPair encNI encLabeledSamples ((n, i),
        code.2.2.1 ++ (obs, trial) :: code.2.2.2))
    else PMF.pure false).map (Bool.xor code.1)

/-- Distribution expansion of `evalCodePMF`. -/
theorem evalCodePMF_eq (n i : ℕ) (code : BoostCode) (obs : List Bool) :
    S.evalCodePMF n i code obs =
      (pmfBitPredictor fun trial =>
        if code.2.1 < S.count n then
          S.test.evalBit (encPair encNI encLabeledSamples ((n, i),
            code.2.2.1 ++ (obs, trial) :: code.2.2.2))
        else PMF.pure false).map (Bool.xor code.1) := rfl

/-- Uniform `ClassicalQPT` evaluating a signed candidate on `((n, i), (code, obs))`. -/
noncomputable def evalCodeQPT : ClassicalQPT :=
  let decIn := decNI.pair (decBoostCode.pair Decoder.bits)
  have hni := (ComputableInPolyTime.fst encNI (encPair encBoostCode encBits)).comp
    decIn.computableInPolyTime
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hni
  have hco := (ComputableInPolyTime.snd encNI (encPair encBoostCode encBits)).comp
    decIn.computableInPolyTime
  have hcode := (ComputableInPolyTime.fst encBoostCode encBits).comp hco
  have hobs := (ComputableInPolyTime.snd encBoostCode encBits).comp hco
  have hneg := (ComputableInPolyTime.fst encBool _).comp hcode
  have hrest := (ComputableInPolyTime.snd encBool _).comp hcode
  have hsplit := (ComputableInPolyTime.fst encUnary _).comp hrest
  have hps := (ComputableInPolyTime.snd encUnary _).comp hrest
  have hpre := (ComputableInPolyTime.fst encLabeledSamples encLabeledSamples).comp hps
  have hsuf := (ComputableInPolyTime.snd encLabeledSamples encLabeledSamples).comp hps
  -- Active branch (`split < count n`): sample `trial ← uniform Bool`, call `S.test`, XOR with
  -- `neg`.
  let eAux := encPair encBool encBool
  let decAux := Decoder.bool.pair Decoder.bool
  let decWrap := Decoder.pair decAux Decoder.bits
  let prepActive (w : List Bool) : ProbComp (List Bool) := do
    let ((n, i), ((neg, (_, (pre, suf))), obs)) := decIn.decode w
    let trial ← ProbComp.uniform Bool
    let q := encPair encNI encLabeledSamples ((n, i), pre ++ (obs, trial) :: suf)
    pure (encPair eAux encBits ((neg, trial), q))
  have hprepActive : IsPPTOn encBits encBits prepActive := by
    have hunif : IsPPTOn encBits encBool (fun _ => ProbComp.uniform Bool) :=
      isPPTOn_uniform_bool encBits
    have hbody : ComputableInPolyTime
        (fun p : List Bool × Bool =>
          let ((n, i), ((neg, (_, (pre, suf))), obs)) := decIn.decode p.1
          let q := encPair encNI encLabeledSamples ((n, i), pre ++ (obs, p.2) :: suf)
          encPair eAux encBits ((neg, p.2), q))
        (encPair encBits encBool) encBits := by
      have hp1 := ComputableInPolyTime.fst encBits encBool
      have hp2 := ComputableInPolyTime.snd encBits encBool
      have hpair := (hobs.comp hp1).prod hp2
      have hcons := (ComputableInPolyTime.cons encSample).comp (hpair.prod (hsuf.comp hp1))
      have happ := (ComputableInPolyTime.listAppend encSample).comp ((hpre.comp hp1).prod hcons)
      have hq : ComputableInPolyTime
          (fun p : List Bool × Bool =>
            encPair encNI encLabeledSamples
              ((decIn.decode p.1).1,
                (decIn.decode p.1).2.1.2.2.1 ++
                  ((decIn.decode p.1).2.2, p.2) :: (decIn.decode p.1).2.1.2.2.2))
          (encPair encBits encBool) encBits :=
        (ComputableInPolyTime.of_eq (f := encPair encNI encLabeledSamples) (encOut := encBits)
          fun _ => encBits_apply _).comp ((hni.comp hp1).prod happ)
      have hret := (ComputableInPolyTime.of_eq (f := encPair eAux encBits) (encOut := encBits)
        fun _ => encBits_apply _).comp (((hneg.comp hp1).prod hp2).prod hq)
      exact Eq.mp (congrArg (fun fn => ComputableInPolyTime fn (encPair encBits encBool) encBits)
        (funext fun _ => by dsimp only [Function.comp_apply])) hret
    exact hunif.bind_with hbody.isPPTOn
  let activeBase : ClassicalQPT :=
    (S.test.bindProb (fun z => pure (decWrap.decode z).2)
      ((ComputableInPolyTime.snd eAux encBits).comp decWrap.computableInPolyTime).isPPTOn).postProb
      (fun p =>
        let (neg, trial) := (decWrap.decode p.1).1
        let out := p.2.headD false
        let pred := if out then trial else !trial
        pure [Bool.xor neg pred])
      (by
        have haux := (ComputableInPolyTime.fst eAux encBits).comp
          (decWrap.computableInPolyTime.comp (ComputableInPolyTime.fst encBits encBits))
        have hneg' := (ComputableInPolyTime.fst encBool encBool).comp haux
        have htr' := (ComputableInPolyTime.snd encBool encBool).comp haux
        have hout : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.headD false)
            (encPair encBits encBits) encBool :=
          (ComputableInPolyTime.headD false).comp (ComputableInPolyTime.snd encBits encBits)
        have hnot : ComputableInPolyTime
            (fun p : List Bool × List Bool => !(decWrap.decode p.1).1.2)
            (encPair encBits encBits) encBool :=
          ComputableInPolyTime.bool_not.comp htr'
        have hpred := hout.ite htr' hnot
        have hxor := (ComputableInPolyTime.bool_xor).comp (hneg'.prod hpred)
        have hsing := (ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool)
          (encOut := encBits) fun b => by rw [encBits_apply, encBool_apply]).comp hxor
        exact (Eq.mp (congrArg (fun fn => ComputableInPolyTime fn (encPair encBits encBits) encBits)
          (funext fun _ => by dsimp only [Function.comp_apply])) hsing).isPPTOn)
  let activeQ : ClassicalQPT := activeBase.bindProb prepActive hprepActive
  let inactiveQ : ClassicalQPT := ClassicalQPT.ofProbComp
    (fun _ => (fun b : Bool => [b]) <$> ProbComp.uniform Bool)
    ((isPPTOn_uniform_bool encBits).map
      (ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool)
        (encOut := encBits) fun b => by rw [encBits_apply, encBool_apply]))
  ClassicalQPT.condQPT (fun w => decide ((decIn.decode w).2.1.2.1 < S.count (decIn.decode w).1.1))
    (hsplit.unary_lt' (S.hcount.comp hn)) activeQ inactiveQ

/-- Exact bit output distribution of `evalCodeQPT`. -/
theorem evalBit_evalCodeQPT (n i : ℕ) (code : BoostCode) (obs : List Bool) :
    S.evalCodeQPT.evalBit (encPair encNI (encPair encBoostCode encBits) ((n, i), (code, obs))) =
      S.evalCodePMF n i code obs := by
  dsimp only [evalCodeQPT, evalCodePMF]
  rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_condQPT]
  have hdec := (decNI.pair (decBoostCode.pair Decoder.bits)).decode_enc ((n, i), (code, obs))
  simp only [hdec]
  by_cases hlt : code.2.1 < S.count n
  · simp only [hlt, decide_true, ↓reduceIte]
    rw [ClassicalQPT.eval_bindProb, PMF.map_bind]
    simp only [hdec, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind,
      PMF.pure_bind]
    rw [pmfBitPredictor_eq, PMF.map_bind]
    congr 1; funext trial
    rw [ClassicalQPT.eval_postProb, ClassicalQPT.eval_bindProb, ProbComp.eval_pure, PMF.pure_bind]
    have hdw := (Decoder.pair (Decoder.bool.pair Decoder.bool) Decoder.bits).decode_enc
      ((code.1, trial),
        encPair encNI encLabeledSamples ((n, i), code.2.2.1 ++ (obs, trial) :: code.2.2.2))
    simp only [hdw, ProbComp.eval_pure, PMF.map_bind, ClassicalQPT.evalBit_eq, PMF.map_comp]
    simp only [PMF.map]
    congr 1; funext ans
    rw [PMF.pure_bind]
    rfl
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [ClassicalQPT.eval_ofProbComp, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
    rw [pmfBitPredictor_eq, PMF.map_bind]
    have hnot : (PMF.uniformOfFintype Bool).map (fun b : Bool => Bool.xor code.1 !b) =
        PMF.uniformOfFintype Bool := by
      ext b
      rw [PMF.map_apply, tsum_bool]
      cases code.1 <;> cases b <;> simp [PMF.uniformOfFintype_apply]
    have hL : (PMF.uniformOfFintype Bool).map ((fun w : List Bool => w.headD false) ∘
        fun b : Bool => [b]) = PMF.uniformOfFintype Bool := by
      have : ((fun w : List Bool => w.headD false) ∘ fun b : Bool => [b]) = id := rfl
      rw [this, PMF.map_id]
    conv_lhs => rw [hL, ← hnot]
    simp only [PMF.map, Function.comp_apply, PMF.pure_bind]
    rfl

/-! ### Stage 2: Evaluating `K`-Copy Votes (`evalVotesQPT`) -/

/-- Exact `PMF` semantics of collecting `codes.length * K n` independent votes. -/
@[expose] noncomputable def evalVotesPMF (n i : ℕ) (codes : List BoostCode) (obs : List Bool) :
    PMF (List Bool) :=
  (finPi fun idx : Fin (codes.length * S.K n) =>
    S.evalCodePMF n i (codes.getD (idx.val / S.K n) fallbackBoostCode) obs).map List.ofFn

/-- Distribution expansion of `evalVotesPMF`. -/
theorem evalVotesPMF_eq (n i : ℕ) (codes : List BoostCode) (obs : List Bool) :
    S.evalVotesPMF n i codes obs =
      (finPi fun idx : Fin (codes.length * S.K n) =>
        S.evalCodePMF n i (codes.getD (idx.val / S.K n) fallbackBoostCode) obs).map List.ofFn :=
  rfl

/-- Uniform `ClassicalQPT` collecting `codes.length * K n` votes for `((n, i), (codes, obs))`. -/
noncomputable def evalVotesQPT : ClassicalQPT :=
  let eIn := encPair encNI (encPair (encList encBoostCode) encBits)
  let decIn := decNI.pair ((Decoder.list decBoostCode).pair Decoder.bits)
  let eSt := encPair encUnary encBits
  have hni := (ComputableInPolyTime.fst encNI (encPair (encList encBoostCode) encBits)).comp
    decIn.computableInPolyTime
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hni
  have hco := (ComputableInPolyTime.snd encNI (encPair (encList encBoostCode) encBits)).comp
    decIn.computableInPolyTime
  have hcodes := (ComputableInPolyTime.fst (encList encBoostCode) encBits).comp hco
  have hobs := (ComputableInPolyTime.snd (encList encBoostCode) encBits).comp hco
  have hlen := (ComputableInPolyTime.length encBoostCode).comp hcodes
  let countFn (w : List Bool) : ℕ :=
    let ((n, _), (codes, _)) := decIn.decode w
    codes.length * S.K n
  have hcountFn : ComputableInPolyTime countFn encBits encUnary :=
    Eq.mp (congrArg (fun fn => ComputableInPolyTime fn encBits encUnary)
      (funext fun _ => by dsimp only [countFn, Function.comp_apply]))
      (hlen.unary_mul' (S.polyTime_K.comp hn))
  have hcp : ∃ C D : ℕ, ∀ w : List Bool, countFn w ≤ C * (w.length + 1) ^ D := by
    obtain ⟨C, D, hCD⟩ := hcountFn.polyBounded_length.exists_le
    exact ⟨C, D, fun w => by simpa [encUnary_apply, List.length_replicate] using hCD w⟩
  let C := Classical.choose hcp
  let D := Classical.choose (Classical.choose_spec hcp)
  S.evalCodeQPT.evalLoop countFn hcountFn (fun _ => (0, []))
    ((ComputableInPolyTime.const 0).prod (.const []))
    (fun p : List Bool × (ℕ × List Bool) =>
      let ((n, i), (codes, obs)) := decIn.decode p.1
      let c := codes.getD (p.2.1 / S.K n) fallbackBoostCode
      pure (encPair encNI (encPair encBoostCode encBits) ((n, i), (c, obs)), p.2))
    (by
      have hp1 := ComputableInPolyTime.fst encBits eSt
      have hp2 := ComputableInPolyTime.snd encBits eSt
      have ht := (ComputableInPolyTime.fst encUnary encBits).comp hp2
      have hidx := ComputableInPolyTime.unary_div' ht ((S.polyTime_K.comp hn).comp hp1)
      have hc := ComputableInPolyTime.listGetDWithInput (hcodes.comp hp1) hidx fallbackBoostCode
      have hq := (ComputableInPolyTime.of_eq
        (f := encPair encNI (encPair encBoostCode encBits)) (encOut := encBits)
        fun _ => encBits_apply _).comp ((hni.comp hp1).prod (hc.prod (hobs.comp hp1)))
      have hpair := hq.prod hp2
      exact (Eq.mp (congrArg (fun fn => ComputableInPolyTime fn (encPair encBits eSt)
        (encPair encBits eSt)) (funext fun _ => by dsimp only [Function.comp_apply]))
        hpair).isPPTOn)
    (fun p : (List Bool × (ℕ × List Bool)) × List Bool =>
      pure (p.1.2.1 + 1, p.1.2.2 ++ [p.2.headD false]))
    (by
      have hst := (ComputableInPolyTime.snd encBits eSt).comp
        (ComputableInPolyTime.fst (encPair encBits eSt) encBits)
      have ht := ((ComputableInPolyTime.fst encUnary encBits).comp hst).unary_add' (.const 1)
      have hacc := (ComputableInPolyTime.snd encUnary encBits).comp hst
      have hb : ComputableInPolyTime
          (fun p : (List Bool × (ℕ × List Bool)) × List Bool => p.2.headD false)
          (encPair (encPair encBits eSt) encBits) encBool :=
        (ComputableInPolyTime.headD false).comp
          (ComputableInPolyTime.snd (encPair encBits eSt) encBits)
      have hsing := (ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool)
        (encOut := encBits) fun b => by rw [encBits_apply, encBool_apply]).comp hb
      exact (ht.prod (ComputableInPolyTime.bitsAppend hacc hsing)).isPPTOn)
    (fun p : List Bool × (ℕ × List Bool) => p.2.2)
    ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.snd encBits eSt))
    (fun _ r st => st.1 = r ∧ st.2.length = r) (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ _ _ hinv _ _ hqa _ _ hst' => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hqa hst'
      subst hst'; rw [hqa.2]; exact ⟨by simp [hinv.1], by simp [hinv.2]⟩)
    (3 * C + 1) D (fun w r st hr hinv => by
      have hC : countFn w ≤ C * (w.length + 1) ^ D :=
        Classical.choose_spec (Classical.choose_spec hcp) w
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
        hinv.1, hinv.2]
      have hpow : 1 ≤ (w.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hcalc : (3 * C + 1) * (w.length + 1) ^ D =
          3 * (C * (w.length + 1) ^ D) + (w.length + 1) ^ D := by ring
      omega)

/-- Exact output distribution of `evalVotesQPT`. -/
theorem eval_evalVotesQPT (n i : ℕ) (codes : List BoostCode) (obs : List Bool) :
    S.evalVotesQPT.eval (encPair encNI (encPair (encList encBoostCode) encBits)
      ((n, i), (codes, obs))) = S.evalVotesPMF n i codes obs := by
  dsimp only [evalVotesQPT, evalVotesPMF]
  rw [ClassicalQPT.eval_evalLoop]
  have hdec := (decNI.pair ((Decoder.list decBoostCode).pair Decoder.bits)).decode_enc
    ((n, i), (codes, obs))
  let qBit (t : ℕ) : PMF Bool :=
    S.evalCodePMF n i (codes.getD (t / S.K n) fallbackBoostCode) obs
  have hstep :
      (fun st : ℕ × List Bool =>
        (ProbComp.eval (pure (encPair encNI (encPair encBoostCode encBits)
            (((decNI.pair ((Decoder.list decBoostCode).pair Decoder.bits)).decode
                (encPair encNI (encPair (encList encBoostCode) encBits)
                  ((n, i), (codes, obs)))).1,
              (((decNI.pair ((Decoder.list decBoostCode).pair Decoder.bits)).decode
                  (encPair encNI (encPair (encList encBoostCode) encBits)
                    ((n, i), (codes, obs)))).2.1.getD (st.1 / S.K
                    ((decNI.pair ((Decoder.list decBoostCode).pair Decoder.bits)).decode
                      (encPair encNI (encPair (encList encBoostCode) encBits)
                        ((n, i), (codes, obs)))).1.1) fallbackBoostCode,
                ((decNI.pair ((Decoder.list decBoostCode).pair Decoder.bits)).decode
                  (encPair encNI (encPair (encList encBoostCode) encBits)
                    ((n, i), (codes, obs)))).2.2)), st))).bind fun qa =>
          (S.evalCodeQPT.eval qa.1).bind fun ans =>
            ProbComp.eval (pure (qa.2.1 + 1, qa.2.2 ++ [ans.headD false]))) =
      (fun st : ℕ × List Bool => (qBit st.1).map fun b => (st.1 + 1, st.2 ++ [b])) := by
    funext st
    simp only [hdec, ProbComp.eval_pure, PMF.pure_bind]
    dsimp only [qBit]
    rw [← S.evalBit_evalCodeQPT, ClassicalQPT.evalBit_eq, PMF.map_comp]
    rfl
  have hcnt : ((decNI.pair ((Decoder.list decBoostCode).pair Decoder.bits)).decode
      (encPair encNI (encPair (encList encBoostCode) encBits)
        ((n, i), (codes, obs)))).2.1.length *
      S.K ((decNI.pair ((Decoder.list decBoostCode).pair Decoder.bits)).decode
        (encPair encNI (encPair (encList encBoostCode) encBits)
          ((n, i), (codes, obs)))).1.1 = codes.length * S.K n := by
    simp only [hdec]
  dsimp only
  rw [hcnt, hstep]
  exact bindIterate_collect_eq_finPi qBit (codes.length * S.K n)

/-! ### Stage 3: Approximate Weight Mask & Masked Sampler -/

/-- Exact `PMF` semantics of the empirical weight mask coin on `(st, (obs, truth))`. -/
@[expose] noncomputable def approxMaskPMF (n i : ℕ) (st : BoostState) (xb : List Bool × Bool)
  : PMF Bool :=
  (S.evalVotesPMF n i st.1 xb.1).bind fun votes =>
    ProbComp.eval (sampleWeight (S.K n * S.invRate n) 2 (st.2.1 * S.K n) votes xb.2)

/-- Distribution expansion of `approxMaskPMF`. -/
theorem approxMaskPMF_eq (n i : ℕ) (st : BoostState) (xb : List Bool × Bool) :
    S.approxMaskPMF n i st xb =
      (S.evalVotesPMF n i st.1 xb.1).bind fun votes =>
        ProbComp.eval (sampleWeight (S.K n * S.invRate n) 2 (st.2.1 * S.K n) votes xb.2) := rfl

/-- Uniform `ClassicalQPT` computing the empirical weight coin on `((n, i), (st, (obs, truth)))`. -/
noncomputable def approxMaskQPT : ClassicalQPT :=
  let decIn := decNI.pair (decBoostState.pair decSample)
  have hni := (ComputableInPolyTime.fst encNI (encPair encBoostState encSample)).comp
    decIn.computableInPolyTime
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hni
  have hstx := (ComputableInPolyTime.snd encNI (encPair encBoostState encSample)).comp
    decIn.computableInPolyTime
  have hst := (ComputableInPolyTime.fst encBoostState encSample).comp hstx
  have hxb := (ComputableInPolyTime.snd encBoostState encSample).comp hstx
  have hcodes := (ComputableInPolyTime.fst (encList encBoostCode) _).comp hst
  have hthresh := (ComputableInPolyTime.fst encUnary encBool).comp
    ((ComputableInPolyTime.snd (encList encBoostCode) _).comp hst)
  have hobs := (ComputableInPolyTime.fst encBits encBool).comp hxb
  have htruth := (ComputableInPolyTime.snd encBits encBool).comp hxb
  let fwd : ClassicalQPT := S.evalVotesQPT.bindProb
    (fun w =>
      let ((n, i), ((codes, _, _), (obs, _))) := decIn.decode w
      pure (encPair encNI (encPair (encList encBoostCode) encBits) ((n, i), (codes, obs))))
    ((ComputableInPolyTime.of_eq
      (f := encPair encNI (encPair (encList encBoostCode) encBits)) (encOut := encBits)
      fun _ => encBits_apply _).comp (hni.prod (hcodes.prod hobs))).isPPTOn
  fwd.postProb
    (fun p =>
      let ((n, _), ((_, thresh, _), (_, truth))) := decIn.decode p.1
      do
        let b ← sampleWeight (S.K n * S.invRate n) 2 (thresh * S.K n) p.2 truth
        pure [b])
    (by
      have hp1 := ComputableInPolyTime.fst encBits encBits
      have hp2 := ComputableInPolyTime.snd encBits encBits
      have hK := (S.polyTime_K.comp hn).comp hp1
      have hR := (S.polyTime_invRate.comp hn).comp hp1
      have hsw := isPPTOn_sampleWeight (hK.unary_mul' hR) (.const 2)
        ((hthresh.comp hp1).unary_mul' hK) hp2 (htruth.comp hp1)
      have hm := hsw.map (ComputableInPolyTime.of_eq (f := fun b : Bool => [b])
        (encIn := encBool) (encOut := encBits) fun b => by rw [encBits_apply, encBool_apply])
      exact hm.congr fun _ => by simp [ProbComp.eval_map])

/-- Exact bit output distribution of `approxMaskQPT`. -/
theorem evalBit_approxMaskQPT (n i : ℕ) (st : BoostState) (xb : List Bool × Bool) :
    S.approxMaskQPT.evalBit (encPair encNI (encPair encBoostState encSample) ((n, i), (st, xb))) =
      S.approxMaskPMF n i st xb := by
  dsimp only [approxMaskQPT, approxMaskPMF]
  have hdec := (decNI.pair (decBoostState.pair decSample)).decode_enc ((n, i), (st, xb))
  rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_postProb, ClassicalQPT.eval_bindProb]
  simp only [hdec, ProbComp.eval_pure, PMF.pure_bind, S.eval_evalVotesQPT, PMF.map_bind]
  congr 1; funext votes
  rw [ProbComp.eval_bind, PMF.map_bind]
  simp only [ProbComp.eval_pure, PMF.pure_map]
  exact PMF.bind_pure _

/-- Exact `PMF` semantics of the approximate masked sample `(obs, b)`. -/
@[expose] noncomputable def maskedSamplePMF (n i : ℕ) (st : BoostState) : PMF (List Bool × Bool) :=
  (ProbComp.eval (S.pair.sample n)).bind fun xb =>
    (pmfMaskBit (S.approxMaskPMF n i st xb) xb.2).map (xb.1, ·)

/-- Distribution expansion of `maskedSamplePMF`. -/
theorem maskedSamplePMF_eq (n i : ℕ) (st : BoostState) :
    S.maskedSamplePMF n i st =
      (ProbComp.eval (S.pair.sample n)).bind fun xb =>
        (pmfMaskBit (S.approxMaskPMF n i st xb) xb.2).map (xb.1, ·) := rfl

/-- Uniform `ClassicalQPT` producing one encoded sample from `maskedSamplePMF n i st`. -/
noncomputable def sampleMaskedQPT : ClassicalQPT :=
  let decIn := decNI.pair decBoostState
  have hni := (ComputableInPolyTime.fst encNI encBoostState).comp decIn.computableInPolyTime
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hni
  have hst := (ComputableInPolyTime.snd encNI encBoostState).comp decIn.computableInPolyTime
  let prep (w : List Bool) : ProbComp (List Bool) := do
    let ((n, i), st) := decIn.decode w
    let xb ← S.pair.sample n
    pure (encPair encNI (encPair encBoostState encSample) ((n, i), (st, xb)))
  have hprep : IsPPTOn encBits encBits prep := by
    have hsamp := S.pair.efficient.preprocess hn
    have hret : ComputableInPolyTime
        (fun p : List Bool × (List Bool × Bool) =>
          encPair encNI (encPair encBoostState encSample)
            ((decIn.decode p.1).1, ((decIn.decode p.1).2, p.2)))
        (encPair encBits encSample) encBits := by
      have hp1 := ComputableInPolyTime.fst encBits encSample
      have hp2 := ComputableInPolyTime.snd encBits encSample
      exact (ComputableInPolyTime.of_eq
        (f := encPair encNI (encPair encBoostState encSample)) (encOut := encBits)
        fun _ => encBits_apply _).comp ((hni.comp hp1).prod ((hst.comp hp1).prod hp2))
    exact hsamp.bind_with hret.isPPTOn
  let decQ := decNI.pair (decBoostState.pair decSample)
  let base : ClassicalQPT := S.approxMaskQPT.postProb
    (fun p => do
      let (_, (_, (obs, truth))) := decQ.decode p.1
      let r ← ProbComp.uniform Bool
      let b := if p.2.headD false then r else truth
      pure (encSample (obs, b)))
    (by
      have hunif : IsPPTOn (encPair encBits encBits) encBool (fun _ => ProbComp.uniform Bool) :=
        isPPTOn_uniform_bool (encPair encBits encBits)
      have hbody : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × Bool =>
            let (_, (_, (obs, truth))) := decQ.decode q.1.1
            let b := if q.1.2.headD false then q.2 else truth
            encSample (obs, b))
          (encPair (encPair encBits encBits) encBool) encBits := by
        have hq1 := ComputableInPolyTime.fst (encPair encBits encBits) encBool
        have hq2 := ComputableInPolyTime.snd (encPair encBits encBits) encBool
        have hxb := (ComputableInPolyTime.snd encBoostState encSample).comp
          ((ComputableInPolyTime.snd encNI (encPair encBoostState encSample)).comp
            (decQ.computableInPolyTime.comp
              ((ComputableInPolyTime.fst encBits encBits).comp hq1)))
        have hobs := (ComputableInPolyTime.fst encBits encBool).comp hxb
        have htruth := (ComputableInPolyTime.snd encBits encBool).comp hxb
        have hrep : ComputableInPolyTime
            (fun q : (List Bool × List Bool) × Bool => q.1.2.headD false)
            (encPair (encPair encBits encBits) encBool) encBool :=
          (ComputableInPolyTime.headD false).comp
            ((ComputableInPolyTime.snd encBits encBits).comp hq1)
        have hb := hrep.ite hq2 htruth
        have hret := (ComputableInPolyTime.of_eq (f := encSample) (encOut := encBits)
          fun _ => encBits_apply _).comp (hobs.prod hb)
        exact Eq.mp (congrArg (fun fn => ComputableInPolyTime fn
          (encPair (encPair encBits encBits) encBool) encBits)
          (funext fun _ => by dsimp only [Function.comp_apply])) hret
      exact hunif.bind_with hbody.isPPTOn)
  base.bindProb prep hprep

/-- Exact output distribution of `sampleMaskedQPT`. -/
theorem eval_sampleMaskedQPT (n i : ℕ) (st : BoostState) :
    S.sampleMaskedQPT.eval (encPair encNI encBoostState ((n, i), st)) =
      (S.maskedSamplePMF n i st).map encSample := by
  dsimp only [sampleMaskedQPT, maskedSamplePMF]
  have hdec := (decNI.pair decBoostState).decode_enc ((n, i), st)
  rw [ClassicalQPT.eval_bindProb, PMF.map_bind]
  simp only [hdec, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  congr 1; funext xb
  rw [ClassicalQPT.eval_postProb, pmfMaskBit_eq, PMF.map_bind, PMF.map_bind,
    ← S.evalBit_approxMaskQPT n i st xb, ClassicalQPT.evalBit_eq, PMF.bind_map]
  congr 1; funext ans
  have hdq := (decNI.pair (decBoostState.pair decSample)).decode_enc ((n, i), (st, xb))
  simp only [Function.comp_apply, hdq, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  cases ans.headD false <;> simp [PMF.map, PMF.bind_const]

/-- Every supported output of `sampleMaskedQPT` decodes to a sample of length `≤ obsBound n`. -/
theorem length_decSample_of_mem_support_sampleMaskedQPT (n i : ℕ) (st : BoostState) {w : List Bool}
    (hw : w ∈ (S.sampleMaskedQPT.eval (encPair encNI encBoostState ((n, i), st))).support) :
    (encSample (decSample.decode w)).length ≤ S.obsBound n := by
  rw [S.eval_sampleMaskedQPT, PMF.mem_support_map_iff] at hw
  obtain ⟨p, hp, rfl⟩ := hw
  rw [decSample.decode_enc]
  rw [maskedSamplePMF, PMF.mem_support_bind_iff] at hp
  obtain ⟨xb, hxb, hp'⟩ := hp
  rw [PMF.mem_support_map_iff] at hp'
  obtain ⟨b', -, rfl⟩ := hp'
  exact S.obsBound_flip n hxb

/-! ### Stage 4: Sampling Signed Candidates (`sampleCandQPT`) -/

/-- Exact `PMF` semantics of drawing one signed sequence-hybrid candidate. -/
@[expose] noncomputable def signedCandPMF (n i : ℕ) (st : BoostState) : PMF BoostCode :=
  (PMF.uniformOfFintype Bool).bind fun neg =>
    (PMF.uniformOfFintype (Fin (dyadicSize (S.count n)))).bind fun split =>
      (pmfReplicate split.val (S.maskedSamplePMF n i st)).bind fun pre =>
        (pmfReplicate (S.count n - split.val - 1) (ProbComp.eval (S.pair.sample n))).map
          fun suf => (neg, (split.val, (pre, suf)))

/-- Distribution expansion of `signedCandPMF`. -/
theorem signedCandPMF_eq (n i : ℕ) (st : BoostState) :
    S.signedCandPMF n i st =
      (PMF.uniformOfFintype Bool).bind fun neg =>
        (PMF.uniformOfFintype (Fin (dyadicSize (S.count n)))).bind fun split =>
          (pmfReplicate split.val (S.maskedSamplePMF n i st)).bind fun pre =>
            (pmfReplicate (S.count n - split.val - 1) (ProbComp.eval (S.pair.sample n))).map
              fun suf => (neg, (split.val, (pre, suf))) := rfl

/-- Uniform `ClassicalQPT` drawing one encoded `BoostCode` from `signedCandPMF n i st`. -/
noncomputable def sampleCandQPT : ClassicalQPT :=
  let decIn := decNI.pair decBoostState
  have hni := (ComputableInPolyTime.fst encNI encBoostState).comp decIn.computableInPolyTime
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp hni
  have hst := (ComputableInPolyTime.snd encNI encBoostState).comp decIn.computableInPolyTime
  -- Pre-sample `(neg, split, suf)` classically and package with `((n, i), st)`.
  let ePre := encPair encNI (encPair encBoostState
    (encPair encBool (encPair encUnary encLabeledSamples)))
  let decPre := decNI.pair (decBoostState.pair
    (Decoder.bool.pair (Decoder.unary.pair (Decoder.list decSample))))
  let preSample (w : List Bool) : ProbComp (List Bool) := do
    let ((n, i), st) := decIn.decode w
    let neg ← ProbComp.uniform Bool
    let split ← sampleDyadicIndex (S.count n)
    let suf ← OracleComp.replicate (S.count n - split - 1) (S.pair.sample n)
    pure (ePre ((n, i), (st, (neg, (split, suf)))))
  have hpreSample : IsPPTOn encBits encBits preSample := by
    have h1 : IsPPTOn encBits encBool (fun _ => ProbComp.uniform Bool) :=
      isPPTOn_uniform_bool encBits
    have h2 : IsPPTOn (encPair encBits encBool) encUnary
        (fun p => sampleDyadicIndex (S.count (decIn.decode p.1).1.1)) :=
      isPPTOn_sampleDyadicIndex ((S.hcount.comp hn).comp (ComputableInPolyTime.fst _ _))
    have h3 : IsPPTOn (encPair (encPair encBits encBool) encUnary) encLabeledSamples
        (fun p => OracleComp.replicate
          (S.count (decIn.decode p.1.1).1.1 - p.2 - 1)
          (S.pair.sample (decIn.decode p.1.1).1.1)) := by
      have hp1 := (ComputableInPolyTime.fst encBits encBool).comp
        (ComputableInPolyTime.fst (encPair encBits encBool) encUnary)
      have hp2 := ComputableInPolyTime.snd (encPair encBits encBool) encUnary
      have hcnt := ((S.hcount.comp hn).comp hp1).unary_sub' hp2 |>.unary_sub' (.const 1)
      exact (S.pair.efficient.preprocess (hn.comp hp1)).replicate hcnt
    have hret : ComputableInPolyTime
        (fun p : ((List Bool × Bool) × ℕ) × List (List Bool × Bool) =>
          ePre ((decIn.decode p.1.1.1).1,
            ((decIn.decode p.1.1.1).2, (p.1.1.2, (p.1.2, p.2)))))
        (encPair (encPair (encPair encBits encBool) encUnary) encLabeledSamples) encBits := by
      have hq1 := ComputableInPolyTime.fst (encPair (encPair encBits encBool) encUnary)
        encLabeledSamples
      have hq11 := (ComputableInPolyTime.fst (encPair encBits encBool) encUnary).comp hq1
      have hw := (ComputableInPolyTime.fst encBits encBool).comp hq11
      have hneg := (ComputableInPolyTime.snd encBits encBool).comp hq11
      have hsp := (ComputableInPolyTime.snd (encPair encBits encBool) encUnary).comp hq1
      have hsuf := ComputableInPolyTime.snd (encPair (encPair encBits encBool) encUnary)
        encLabeledSamples
      exact (ComputableInPolyTime.of_eq (f := ePre) (encOut := encBits)
        fun _ => encBits_apply _).comp
        ((hni.comp hw).prod ((hst.comp hw).prod (hneg.prod (hsp.prod hsuf))))
    exact h1.bind_with (h2.bind_with (h3.bind_with hret.isPPTOn))
  -- Inner loop collecting `split` masked samples using `S.sampleMaskedQPT`.
  have hdecPre_ni := (ComputableInPolyTime.fst encNI _).comp decPre.computableInPolyTime
  have hdecPre_n := (ComputableInPolyTime.fst encUnary encUnary).comp hdecPre_ni
  have hdecPre_r1 := (ComputableInPolyTime.snd encNI _).comp decPre.computableInPolyTime
  have hdecPre_st := (ComputableInPolyTime.fst encBoostState _).comp hdecPre_r1
  have hdecPre_r2 := (ComputableInPolyTime.snd encBoostState _).comp hdecPre_r1
  have hdecPre_neg := (ComputableInPolyTime.fst encBool _).comp hdecPre_r2
  have hdecPre_r3 := (ComputableInPolyTime.snd encBool _).comp hdecPre_r2
  have hdecPre_sp := (ComputableInPolyTime.fst encUnary encLabeledSamples).comp hdecPre_r3
  have hdecPre_suf := (ComputableInPolyTime.snd encUnary encLabeledSamples).comp hdecPre_r3
  have hbd : ∃ C D : ℕ, ∀ x : List Bool,
      (decPre.decode x).2.2.2.1 * (2 * S.obsBound (decPre.decode x).1.1 + 1) ≤
        C * (x.length + 1) ^ D := by
    have hpt := hdecPre_sp.unary_mul'
      (((ComputableInPolyTime.const 2).unary_mul' (S.polyTime_obsBound.comp hdecPre_n)).unary_add'
        (.const 1))
    obtain ⟨C, D, hCD⟩ := hpt.polyBounded_length.exists_le
    exact ⟨C, D, fun x => by simpa [encUnary_apply, List.length_replicate] using hCD x⟩
  let C := Classical.choose hbd
  let D := Classical.choose (Classical.choose_spec hbd)
  let loopQ : ClassicalQPT := S.sampleMaskedQPT.evalLoop
    (fun x => (decPre.decode x).2.2.2.1) hdecPre_sp
    (fun _ => ([] : List (List Bool × Bool))) (.const [])
    (fun p : List Bool × List (List Bool × Bool) =>
      let ((n, i), (st, _)) := decPre.decode p.1
      pure (encPair encNI encBoostState ((n, i), st), p.2))
    (by
      have hp1 := ComputableInPolyTime.fst encBits encLabeledSamples
      have hp2 := ComputableInPolyTime.snd encBits encLabeledSamples
      have hq := (ComputableInPolyTime.of_eq (f := encPair encNI encBoostState)
        (encOut := encBits) fun _ => encBits_apply _).comp
        ((hdecPre_ni.comp hp1).prod (hdecPre_st.comp hp1))
      exact (hq.prod hp2).isPPTOn)
    (fun p : (List Bool × List (List Bool × Bool)) × List Bool =>
      let item := decSample.decode p.2
      let bound := S.obsBound (decPre.decode p.1.1).1.1
      let safe := if (encSample item).length ≤ bound then item else ([], false)
      pure (p.1.2 ++ [safe]))
    (by
      have hp1 := ComputableInPolyTime.fst (encPair encBits encLabeledSamples) encBits
      have hpre := (ComputableInPolyTime.snd encBits encLabeledSamples).comp hp1
      have hitem := decSample.computableInPolyTime.comp
        (ComputableInPolyTime.snd (encPair encBits encLabeledSamples) encBits)
      have hitemLen := ComputableInPolyTime.length_bits.comp
        ((ComputableInPolyTime.of_eq (f := encSample) (encOut := encBits)
          fun _ => encBits_apply _).comp hitem)
      have hbdn := (S.polyTime_obsBound.comp hdecPre_n).comp
        ((ComputableInPolyTime.fst encBits encLabeledSamples).comp hp1)
      have hsafe := (hitemLen.unary_le' hbdn).ite hitem
        ((ComputableInPolyTime.const ([] : List Bool)).prod (.const false))
      have hsing := (ComputableInPolyTime.cons encSample).comp (hsafe.prod (.const []))
      have happ := (ComputableInPolyTime.listAppend encSample).comp (hpre.prod hsing)
      exact (Eq.mp (congrArg (fun fn => ComputableInPolyTime fn
        (encPair (encPair encBits encLabeledSamples) encBits) encLabeledSamples)
        (funext fun _ => by simp only [Function.comp_apply, decide_eq_true_eq])) happ).isPPTOn)
    (fun p : List Bool × List (List Bool × Bool) =>
      let (_, (_, (neg, (split, suf)))) := decPre.decode p.1
      encBoostCode (neg, (split, (p.2, suf))))
    (by
      have hp1 := ComputableInPolyTime.fst encBits encLabeledSamples
      have hp2 := ComputableInPolyTime.snd encBits encLabeledSamples
      exact (ComputableInPolyTime.of_eq (f := encBoostCode) (encOut := encBits)
        fun _ => encBits_apply _).comp
        ((hdecPre_neg.comp hp1).prod ((hdecPre_sp.comp hp1).prod
          (hp2.prod (hdecPre_suf.comp hp1)))))
    (fun x r pre => pre.length = r ∧ ∀ p ∈ pre, (encSample p).length ≤
      S.obsBound (decPre.decode x).1.1)
    (fun _ => ⟨rfl, fun _ h => by simp at h⟩)
    (fun x r pre _ hinv _ _ hqa ans st' hst' => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hqa hst'
      subst hst'; rw [hqa.2]
      refine ⟨by simp [hinv.1], fun p hp => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hinv.2 p hp
      · split_ifs with hle
        · exact hle
        · have h2 := S.obsBound_ge_two (decPre.decode x).1.1
          simp only [encSample, length_encPair, encBits_apply, List.length_nil, encBool_apply,
            List.length_singleton]
          omega)
    C D (fun x r pre hr hinv => by
      have hC := Classical.choose_spec (Classical.choose_spec hbd) x
      have hlen := length_encList_le_of_forall encSample hinv.2
      rw [hinv.1] at hlen
      have hmul : r * (2 * S.obsBound (decPre.decode x).1.1 + 1) ≤
          (decPre.decode x).2.2.2.1 * (2 * S.obsBound (decPre.decode x).1.1 + 1) :=
        Nat.mul_le_mul_right _ hr
      change (encList encSample pre).length ≤ C * (x.length + 1) ^ D
      dsimp only [C, D]
      omega)
  loopQ.bindProb preSample hpreSample

/-- Exact output distribution of `sampleCandQPT`. -/
theorem eval_sampleCandQPT (n i : ℕ) (st : BoostState) :
    S.sampleCandQPT.eval (encPair encNI encBoostState ((n, i), st)) =
      (S.signedCandPMF n i st).map encBoostCode := by
  dsimp only [sampleCandQPT, signedCandPMF]
  let ePre := encPair encNI (encPair encBoostState
    (encPair encBool (encPair encUnary encLabeledSamples)))
  have hdec := (decNI.pair decBoostState).decode_enc ((n, i), st)
  rw [ClassicalQPT.eval_bindProb]
  simp only [hdec, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    eval_sampleDyadicIndex, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.map_bind,
    Function.comp_apply]
  congr 1; funext neg
  congr 1; funext split
  rw [← pmfReplicate_eq_eval_replicate]
  trans (pmfReplicate (S.count n - split.val - 1) (ProbComp.eval (S.pair.sample n))).bind fun suf =>
      (pmfReplicate split.val (S.maskedSamplePMF n i st)).map
        fun pre => encBoostCode (neg, (split.val, (pre, suf)))
  · congr 1; funext suf
    rw [ClassicalQPT.eval_evalLoop]
    have hdp := (decNI.pair (decBoostState.pair
      (Decoder.bool.pair (Decoder.unary.pair (Decoder.list decSample))))).decode_enc
        ((n, i), (st, (neg, (split.val, suf))))
    dsimp only
    simp only [hdp]
    have hstep :
        (fun pre : List (List Bool × Bool) =>
          (ProbComp.eval (pure (encPair encNI encBoostState ((n, i), st), pre))).bind
            fun qa => (S.sampleMaskedQPT.eval qa.1).bind fun ans =>
              ProbComp.eval (pure (qa.2 ++ [if (encSample (decSample.decode ans)).length ≤
                S.obsBound n then decSample.decode ans else ([], false)]))) =
        (fun pre : List (List Bool × Bool) =>
          (S.maskedSamplePMF n i st).map fun p => pre ++ [p]) := by
      funext pre
      simp only [ProbComp.eval_pure, PMF.pure_bind]
      rw [S.eval_sampleMaskedQPT, PMF.bind_map]
      simp only [PMF.map]
      refine pmf_bind_congr_support _ _ _ fun p hp => ?_
      dsimp only [Function.comp_apply]
      have hds := decSample.decode_enc p
      rw [hds]
      have hlen : (encSample p).length ≤ S.obsBound n := by
        rw [maskedSamplePMF, PMF.mem_support_bind_iff] at hp
        obtain ⟨xb, hxb, hp'⟩ := hp
        rw [PMF.mem_support_map_iff] at hp'
        obtain ⟨b', -, rfl⟩ := hp'
        exact S.obsBound_flip n hxb
      simp only [hlen, ↓reduceIte]
    rw [hstep, bindIterate_append_eq_pmfReplicate]
  · simp only [PMF.map]
    rw [PMF.bind_comm]
    congr 1; funext pre
    simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_apply]

/-- Every supported output of `sampleCandQPT` decodes to a code of length `≤ codeLenBound n`. -/
theorem length_decBoostCode_of_mem_support_sampleCandQPT (n i : ℕ) (st : BoostState)
    {w : List Bool}
    (hw : w ∈ (S.sampleCandQPT.eval (encPair encNI encBoostState ((n, i), st))).support) :
    (encBoostCode (decBoostCode.decode w)).length ≤ S.codeLenBound n := by
  rw [S.eval_sampleCandQPT, PMF.mem_support_map_iff] at hw
  obtain ⟨c, hc, rfl⟩ := hw
  rw [decBoostCode.decode_enc]
  rw [signedCandPMF, PMF.mem_support_bind_iff] at hc
  obtain ⟨neg, -, hc⟩ := hc
  rw [PMF.mem_support_bind_iff] at hc
  obtain ⟨split, -, hc⟩ := hc
  rw [PMF.mem_support_bind_iff] at hc
  obtain ⟨pre, hpre, hc⟩ := hc
  rw [PMF.mem_support_map_iff] at hc
  obtain ⟨suf, hsuf, rfl⟩ := hc
  have hrep_supp : ∀ {α : Type} (k : ℕ) (p : PMF α) (l : List α),
      l ∈ (pmfReplicate k p).support → l.length = k ∧ ∀ a ∈ l, a ∈ p.support := by
    intro α k p
    induction k with
    | zero =>
      intro l hl
      rw [pmfReplicate_zero, PMF.mem_support_pure_iff] at hl
      subst hl; exact ⟨rfl, fun _ h => by simp at h⟩
    | succ k ih =>
      intro l hl
      rw [pmfReplicate_succ, PMF.mem_support_bind_iff] at hl
      obtain ⟨a, ha, hl⟩ := hl
      rw [PMF.mem_support_map_iff] at hl
      obtain ⟨tl, htl, rfl⟩ := hl
      obtain ⟨htlen, htl_mem⟩ := ih tl htl
      refine ⟨by simp [htlen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact htl_mem x hx
  have hpre_mem : pre.length = split.val ∧ ∀ p ∈ pre, (encSample p).length ≤ S.obsBound n := by
    obtain ⟨hlen, hmem⟩ := hrep_supp split.val (S.maskedSamplePMF n i st) pre hpre
    refine ⟨hlen, fun p hp => ?_⟩
    have hfk := hmem p hp
    rw [maskedSamplePMF, PMF.mem_support_bind_iff] at hfk
    obtain ⟨xb, hxb, hfk⟩ := hfk
    rw [PMF.mem_support_map_iff] at hfk
    obtain ⟨b', -, rfl⟩ := hfk
    exact S.obsBound_flip n hxb
  have hsuf_mem : suf.length = S.count n - split.val - 1 ∧
      ∀ p ∈ suf, (encSample p).length ≤ S.obsBound n := by
    rw [pmfReplicate_eq_eval_replicate, ProbComp.mem_support_replicate_iff] at hsuf
    exact ⟨hsuf.1, fun p hp => S.obsBound_spec n (hsuf.2 p hp)⟩
  exact S.length_encBoostCode_le split.isLt.le
    (by dsimp only; omega) (by dsimp only; omega) hpre_mem.2 hsuf_mem.2

end BoostSpec

end Papers.arxiv_2506_19542
