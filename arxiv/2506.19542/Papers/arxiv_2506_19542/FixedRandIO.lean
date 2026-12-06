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

public import Papers.arxiv_2506_19542.NonUniformHybrid
import Papers.arxiv_2506_19542.ClassicalQPTLoop
import Papers.arxiv_2506_19542.ImplicationsHelpers
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fixed-Randomness Correctness Amplification for $(\QQ, \CC, \CC)$-iO

This module formalizes Lemma `lem:fixed_randomness_correctness` (`implication.tex:128-159`) of
Morimae, Shirakawa, and Yamakawa (`arXiv:2506.19542`): any $(\QQ, \CC, \CC)$-iO scheme for
classical circuits can be amplified by `M(λ, n) = 18(λ + n + 2) + 1` parallel obfuscations with
majority-vote evaluation so that its classical PPT evaluator satisfies simultaneous fixed-randomness
correctness over all `x ∈ {0, 1}^{n_λ}` while preserving non-uniform QPT iO security.

## Main definitions

* `ClassicalEncObf.HasFixedRandomnessCorrectness`: simultaneous all-inputs correctness under a
  single shared random tape `r ← {0, 1}^{rLen λ}` (`implication.tex:132-143`).

## Main results

* `lem_fixed_randomness_correctness`: Lemma `lem:fixed_randomness_correctness`
  (`implication.tex:128-159`).
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Quantum Cslib.Probability Cslib.Crypto
open Matrix Turing.MultiTapeTM
open scoped NNReal ENNReal BigOperators

/-! ### Fixed-Randomness Correctness Definition (`implication.tex:132-143`) -/

/-- **Fixed-randomness correctness** (`lem:fixed_randomness_correctness`,
`implication.tex:132-143`) for a classical-evaluation classical-encoding obfuscation scheme
`O : ClassicalEncObf X .C`: there exists a deterministic polynomial-time evaluator
`evalDet((obfC, r), x)` with polynomial coin budget `cR * (|enc(obfC, x)| + 1)^dR` that realizes
`O.evalBit obfC x` on any sufficiently long uniform coin string `r` and simultaneously agrees with
`C_λ(x)` on all inputs `x ∈ {0, 1}^{n_λ}` with overwhelming probability over `obfC ← Obf(1^λ, C_λ)`
and a single shared random tape `r ← {0, 1}^{rLen λ}`. -/
@[expose] def ClassicalEncObf.HasFixedRandomnessCorrectness {X : Mode}
    (O : ClassicalEncObf X .C) : Prop :=
  ∃ (cR dR : ℕ) (evalDet : (List Bool × List Bool) × List Bool → Bool),
    ComputableInPolyTime evalDet (encPair (encPair encBits encBits) encBits) encBool ∧
    (∀ (obfC x : List Bool) (L : ℕ),
      cR * ((encPair encBits encBits (obfC, x)).length + 1) ^ dR ≤ L →
      O.evalBit obfC x = (BitString.uniformList L).map fun r => evalDet ((obfC, r), x)) ∧
    (∀ (n : ℕ → ℕ) (C : ∀ lam, Circuit Boolean.signature (n lam) 1),
      PolynomiallyBounded n →
      PolynomiallyBounded (fun lam => (C lam).size) →
      ∀ rLen : ℕ → ℕ,
        (∀ lam, ∀ obfC ∈ (O.obfEval lam ⟨n lam, C lam⟩).support, ∀ x : BitString (n lam),
          cR * ((encPair encBits encBits (obfC, List.ofFn x)).length + 1) ^ dR ≤ rLen lam) →
        Negligible fun lam =>
          (((O.obfEval lam ⟨n lam, C lam⟩).bind fun obfC =>
            (BitString.uniformList (rLen lam)).map fun r => (obfC, r)).toOuterMeasure
            { p | ∃ x : BitString (n lam),
              evalDet ((p.1, p.2), List.ofFn x) ≠
                (C lam).eval Boolean.interpretation x 0 }).toNNReal)

/-! ### Concentration and Majority-Vote Helpers -/

/-- `Real.exp (-1) ≤ 1 / 2`, hence `Real.exp (-(k : ℝ)) ≤ (2 : ℝ)⁻¹ ^ k`. -/
private theorem exp_neg_nat_le_inv_two_pow (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ ((2 : ℝ)⁻¹) ^ k := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h2 : Real.exp (-1) ≤ (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) h1
  have h3 : Real.exp (-(k : ℝ)) = (Real.exp (-1)) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h3]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) h2 k

/-- Majority-vote tail bound: for `M = 18 * K + 1` i.i.d. Boolean trials each equal to `target`
with probability `≥ 2 / 3`, the strict majority fails with probability `≤ (2 : ℝ)⁻¹ ^ K`. -/
private theorem majority_fail_le_inv_two_pow (K : ℕ) (μ : PMF Bool) (target : Bool)
    (hp : (2 / 3 : ℝ) ≤ (μ target).toReal) :
    ((PMF.pi (fun _ : Fin (18 * K + 1) => μ)).toOuterMeasure
      { v | decide (18 * K + 1 < 2 * (List.ofFn v).count true) ≠ target }).toReal ≤
      ((2 : ℝ)⁻¹) ^ K := by
  classical
  set M := 18 * K + 1
  let score : Fin M → Bool → ℝ := fun _ b => if b = target then 1 else 0
  have hscore : ∀ i a, a ∈ μ.support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ a _; dsimp only [score]; split_ifs <;> norm_num
  have hmean : ∑ i : Fin M, ∑ a : Bool, (μ a).toReal * score i a = (M : ℝ) * (μ target).toReal := by
    dsimp only [score]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [Fintype.sum_bool]
    cases target <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      mul_one, mul_zero, add_zero, zero_add]
  have hsub : { v : Fin M → Bool | decide (M < 2 * (List.ofFn v).count true) ≠ target } ⊆
      { v : Fin M → Bool | ∑ i : Fin M, score i (v i) ≤
        (∑ i : Fin M, ∑ a : Bool, (μ a).toReal * score i a) -
          (Fintype.card (Fin M) : ℝ) * (1 / 6) } := by
    intro v hv
    change decide (M < 2 * (List.ofFn v).count true) ≠ target at hv
    change ∑ i : Fin M, score i (v i) ≤ _
    rw [hmean, Fintype.card_fin]
    have hcount_true : (List.ofFn v).count true =
        (Finset.univ.filter (fun i : Fin M => v i = true)).card := by
      have h1 : ∀ (k : ℕ) (w : Fin k → Bool),
          (List.ofFn w).count true = (Finset.univ.filter (fun i : Fin k => w i = true)).card := by
        intro k
        induction k with
        | zero => intro w; simp
        | succ k ih =>
          intro w
          rw [List.ofFn_succ, List.count_cons, ih (fun i => w i.succ)]
          rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
          cases w 0 <;> simp [Nat.add_comm]
      exact h1 M v
    have hsum_eq : ∑ i : Fin M, score i (v i) =
        ((Finset.univ.filter (fun i : Fin M => v i = target)).card : ℝ) := by
      simp only [score, Finset.sum_boole]
    rw [hsum_eq]
    have hcard_le : 2 * (Finset.univ.filter (fun i : Fin M => v i = target)).card ≤ M := by
      cases target
      · simp only [decide_eq_false_iff_not, ne_eq, not_not] at hv
        rw [hcount_true] at hv
        have hcomp : (Finset.univ.filter (fun i : Fin M => v i = false)).card +
            (Finset.univ.filter (fun i : Fin M => v i = true)).card = M := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
          have hpt : ∀ i : Fin M, (if v i = false then 1 else 0) +
              (if v i = true then 1 else 0) = 1 := fun i => by cases v i <;> simp
          simp_rw [hpt]; simp
        omega
      · simp only [decide_eq_true_eq, ne_eq] at hv
        rw [hcount_true] at hv
        omega
    have hcard_leR : (2 : ℝ) * ((Finset.univ.filter (fun i : Fin M => v i = target)).card : ℝ) ≤
        (M : ℝ) := by exact_mod_cast hcard_le
    nlinarith
  have hmono : ((PMF.pi (fun _ : Fin M => μ)).toOuterMeasure
      { v | decide (M < 2 * (List.ofFn v).count true) ≠ target }).toReal ≤
      ((PMF.pi (fun _ : Fin M => μ)).toOuterMeasure
        { v | ∑ i : Fin M, score i (v i) ≤
          (∑ i : Fin M, ∑ a : Bool, (μ a).toReal * score i a) -
            (Fintype.card (Fin M) : ℝ) * (1 / 6) }).toReal :=
    ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
  have hhoeff := PMF.pi_sum_le_mean_sub_card_mul (fun _ : Fin M => μ) score hscore
    (γ := 1 / 6) (by norm_num)
  have hexp : Real.exp (-2 * (Fintype.card (Fin M) : ℝ) * (1 / 6 : ℝ) ^ 2) ≤
      Real.exp (-(K : ℝ)) := by
    apply Real.exp_le_exp.mpr
    simp only [Fintype.card_fin, M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  exact le_trans (le_trans hmono hhoeff) (le_trans hexp (exp_neg_nat_le_inv_two_pow K))

/-- Length of `encList encBits l` is at least `l.length` and dominates every element length. -/
private theorem length_le_length_encList_bits (l : List (List Bool)) :
    l.length ≤ (encList encBits l).length ∧ ∀ w ∈ l, w.length ≤ (encList encBits l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a as ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons, encBits_apply]
    refine ⟨by omega, fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · omega
    · have := ih.2 w hw; omega

/-- Folding `((B, (r, x)), (idx, cnt))` over a list of obfuscations to count `true` votes under
`rawEval` on fixed-width slices `BitString.listRow B idx r`. -/
private def countVotesStep (rawEval : List Bool → List Bool → List Bool)
    (st : (ℕ × (List Bool × List Bool)) × (ℕ × ℕ)) (obf : List Bool) :
    (ℕ × (List Bool × List Bool)) × (ℕ × ℕ) :=
  (st.1,
    (st.2.1 + 1,
      st.2.2 + if (rawEval (BitString.listRow st.1.1 st.2.1 st.1.2.1)
        (encPair encBits encBits (obf, st.1.2.2))).headD false then 1 else 0))

private def countVotes (rawEval : List Bool → List Bool → List Bool) (B : ℕ) (r x : List Bool)
    (obfs : List (List Bool)) : ℕ :=
  (obfs.foldl (countVotesStep rawEval) ((B, (r, x)), (0, 0))).2.2

/-- Exact characterization of the `countVotesStep` accumulator starting from `(i₀, c₀)`. -/
private theorem foldl_countVotesStep (rawEval : List Bool → List Bool → List Bool) (B : ℕ)
    (r x : List Bool) (obfs : List (List Bool)) (i₀ c₀ : ℕ) :
    obfs.foldl (countVotesStep rawEval) ((B, (r, x)), (i₀, c₀)) =
    ((B, (r, x)),
      (i₀ + obfs.length,
        c₀ + (List.ofFn fun j : Fin obfs.length =>
          (rawEval (BitString.listRow B (i₀ + j.val) r)
            (encPair encBits encBits (obfs[j.val], x))).headD false).count true)) := by
  induction obfs generalizing i₀ c₀ with
  | nil => simp
  | cons obf rest ih =>
    simp only [List.foldl_cons, countVotesStep, List.length_cons, List.ofFn_succ, List.count_cons,
      Fin.val_zero, Nat.add_zero, List.getElem_cons_zero]
    rw [ih]
    refine Prod.ext rfl (Prod.ext (by dsimp; omega) ?_)
    dsimp only
    have hshift :
        (List.ofFn fun j : Fin rest.length =>
          (rawEval (BitString.listRow B (i₀ + 1 + j.val) r)
            (encPair encBits encBits (rest[j.val], x))).headD false) =
        (List.ofFn fun j : Fin rest.length =>
          (rawEval (BitString.listRow B (i₀ + j.succ.val) r)
            (encPair encBits encBits ((obf :: rest)[j.succ.val], x))).headD false) := by
      congr 1; funext j
      simp [show i₀ + 1 + j.val = i₀ + (j.val + 1) by omega]
    rw [hshift]
    generalize (rawEval (BitString.listRow B i₀ r) (encPair encBits encBits (obf, x))).headD false
      = b
    cases b <;> simp; omega

/-- Exact formula for `countVotes`. -/
private theorem countVotes_eq (rawEval : List Bool → List Bool → List Bool) (B : ℕ)
    (r x : List Bool) (obfs : List (List Bool)) :
    countVotes rawEval B r x obfs =
      (List.ofFn fun j : Fin obfs.length =>
        (rawEval (BitString.listRow B j.val r)
          (encPair encBits encBits (obfs[j.val], x))).headD false).count true := by
  unfold countVotes
  rw [foldl_countVotesStep]
  simp

/-- `BitString.listRow B j r` depends only on `r.take (k * B)` whenever `j < k`. -/
private theorem listRow_take_mul {B k j : ℕ} (hj : j < k) (r : List Bool) :
    BitString.listRow B j (r.take (k * B)) = BitString.listRow B j r := by
  refine List.ext_getElem (by simp [BitString.length_listRow]) fun i hi _ => ?_
  rw [BitString.length_listRow] at hi
  rw [BitString.getElem_listRow hi, BitString.getElem_listRow hi]
  have hlt : j * B + i < k * B := by
    have h1 : (j + 1) * B ≤ k * B := Nat.mul_le_mul_right B hj
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]

/-- Vote-distribution identity for an abstract repetition count `M : ℕ`: keeps `PMF.iid μO M`
opaque during elaboration so Lean never unfolds recursive `PMF.iid` on concrete offsets. -/
private theorem fixedRand_vote_dist {X : Mode} (O : ClassicalEncObf X .C)
    (rawEval : List Bool → List Bool → List Bool) (c0 d0 M rL : ℕ)
    (hraw_law : ∀ (obfC x : List Bool) (L : ℕ),
      c0 * ((encPair encBits encBits (obfC, x)).length + 1) ^ d0 ≤ L →
      O.evalBit obfC x =
        (BitString.uniformList L).map fun coins =>
          (rawEval coins (encPair encBits encBits (obfC, x))).headD false)
    (μO : PMF (List Bool)) (x : List Bool)
    (hrL : ∀ obfC' ∈ ((PMF.iid μO M).map fun f => encList encBits (List.ofFn f)).support,
      c0 * ((encPair encBits encBits (obfC', x)).length + 1) ^ (d0 + 1) ≤ rL) :
    let decList : Decoder (encList encBits) := Decoder.list Decoder.bits
    let perB (obfC' x : List Bool) : ℕ :=
      c0 * ((encPair encBits encBits (obfC', x)).length + 1) ^ d0
    let evalDet' (q : (List Bool × List Bool) × List Bool) : Bool :=
      let obfs := (decList.decode q.1.1).take q.1.1.length
      decide (obfs.length < 2 * countVotes rawEval (perB q.1.1 q.2) q.1.2 q.2 obfs)
    ((((PMF.iid μO M).map fun f => encList encBits (List.ofFn f)).bind fun obfC' =>
      (BitString.uniformList rL).map fun r => (obfC', r)).map
        fun p => evalDet' ((p.1, p.2), x)) =
    (PMF.pi (fun _ : Fin M => μO.bind fun obf => O.evalBit obf x)).map
      (fun v => decide (M < 2 * (List.ofFn v).count true)) := by
  classical
  intro decList perB evalDet'
  rw [PMF.bind_map, PMF.map_bind]
  have hstep_f (f : Fin M → List Bool) (hf : f ∈ (PMF.iid μO M).support) :
      ((BitString.uniformList rL).map fun r =>
        evalDet' ((encList encBits (List.ofFn f), r), x)) =
      (PMF.pi (fun j : Fin M => O.evalBit (f j) x)).map
        (fun v => decide (M < 2 * (List.ofFn v).count true)) := by
    let obfC' := encList encBits (List.ofFn f)
    let B := perB obfC' x
    have hdec : (decList.decode obfC').take obfC'.length = List.ofFn f := by
      have hd : decList.decode obfC' = List.ofFn f := decList.decode_enc (List.ofFn f)
      rw [hd, List.take_of_length_le (length_le_length_encList_bits (List.ofFn f)).1]
    have hMB_le : M * B ≤ rL := by
      have h1 := hrL obfC' (by rw [PMF.support_map]; exact ⟨f, hf, rfl⟩)
      have h2 : M ≤ (encPair encBits encBits (obfC', x)).length + 1 := by
        have hl : M ≤ obfC'.length := by
          have := (length_le_length_encList_bits (List.ofFn f)).1
          rwa [List.length_ofFn] at this
        have hlp : (encPair encBits encBits (obfC', x)).length =
            2 * obfC'.length + 1 + x.length := by
          simp only [length_encPair, encBits_apply]
        rw [hlp]; omega
      have h3 : M * B ≤ ((encPair encBits encBits (obfC', x)).length + 1) * B :=
        Nat.mul_le_mul_right B h2
      have h4 : ((encPair encBits encBits (obfC', x)).length + 1) * B =
          c0 * ((encPair encBits encBits (obfC', x)).length + 1) ^ (d0 + 1) := by
        dsimp only [B, perB]; rw [pow_succ]; ring
      omega
    have hB_ge (j : Fin M) : c0 * ((encPair encBits encBits (f j, x)).length + 1) ^ d0 ≤ B := by
      have hfj : (f j).length ≤ obfC'.length :=
        (length_le_length_encList_bits (List.ofFn f)).2 (f j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
      have hlen_le : (encPair encBits encBits (f j, x)).length ≤
          (encPair encBits encBits (obfC', x)).length := by
        simp only [length_encPair, encBits_apply]; omega
      exact Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left (by omega) d0)
    have heval_eq (j : Fin M) :
        O.evalBit (f j) x =
          (PMF.uniformOfFintype (BitString B)).map fun bj =>
            (rawEval (List.ofFn bj) (encPair encBits encBits (f j, x))).headD false := by
      rw [hraw_law (f j) x B (hB_ge j), BitString.uniformList, PMF.map_comp]
      rfl
    have htake_pt (r : List Bool) :
        evalDet' ((obfC', r), x) = evalDet' ((obfC', r.take (M * B)), x) := by
      dsimp only [evalDet']
      rw [hdec, List.length_ofFn, countVotes_eq, countVotes_eq]
      congr 1; congr 1; congr 1; congr 1; congr 1; funext j
      have hj : j.1 < M := by simpa using j.isLt
      exact congrArg (fun z => (rawEval z _).headD false)
        (listRow_take_mul (B := B) hj r).symm
    have htake_eq :
        ((BitString.uniformList rL).map fun r => evalDet' ((obfC', r), x)) =
        ((BitString.uniformList rL).map (List.take (M * B))).map fun r =>
          evalDet' ((obfC', r), x) := by
      rw [PMF.map_comp]
      exact congrArg (PMF.map · (BitString.uniformList rL)) (funext htake_pt)
    rw [htake_eq, BitString.uniformList_take hMB_le]
    have hfun_eq :
        (fun r : List Bool => evalDet' ((obfC', r), x)) =
        (fun v : Fin M → Bool => decide (M < 2 * (List.ofFn v).count true)) ∘
        (fun blocks : Fin M → BitString B => fun j : Fin M =>
          (rawEval (List.ofFn (blocks j)) (encPair encBits encBits (f j, x))).headD false) ∘
        (fun r : List Bool => BitString.block (BitString.ofList (M * B) r)) := by
      funext r
      dsimp only [evalDet', Function.comp_apply]
      rw [hdec, List.length_ofFn, countVotes_eq]
      refine congrArg (fun l => decide (M < 2 * List.count true l)) ?_
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_ofFn]
      rw [BitString.listRow_eq_ofFn B ⟨i, by simpa using hi2⟩ r]
    have hpi_map :
        (PMF.pi (fun _ : Fin M => PMF.uniformOfFintype (BitString B))).map
          (fun blocks j =>
            (rawEval (List.ofFn (blocks j)) (encPair encBits encBits (f j, x))).headD false) =
        PMF.pi (fun j : Fin M =>
          (PMF.uniformOfFintype (BitString B)).map fun bj =>
            (rawEval (List.ofFn bj) (encPair encBits encBits (f j, x))).headD false) := by
      simpa using (PMF.pi_map (fun _ : Fin M => PMF.uniformOfFintype (BitString B))
        (fun j bj =>
          (rawEval (List.ofFn bj) (encPair encBits encBits (f j, x))).headD false)).symm
    rw [hfun_eq, ← PMF.map_comp, ← PMF.map_comp, BitString.uniformList_blocks,
      ← PMF.pi_uniformOfFintype, hpi_map]
    congr 1; congr 1; funext j
    exact (heval_eq j).symm
  have hcomp_lhs :
      ((PMF.iid μO M).bind fun f =>
        ((BitString.uniformList rL).map fun r =>
          (encList encBits (List.ofFn f), r)).map fun p => evalDet' ((p.1, p.2), x)) =
      ((PMF.iid μO M).bind fun f =>
        (BitString.uniformList rL).map fun r =>
          evalDet' ((encList encBits (List.ofFn f), r), x)) := by
    congr 1; funext f; rw [PMF.map_comp]; rfl
  dsimp only [Function.comp_apply]
  rw [hcomp_lhs, PMF.bind_congr_on_support _ _ _ hstep_f, ← PMF.map_bind]
  congr 1
  ext v
  rw [PMF.bind_apply, PMF.pi_apply]
  simp_rw [PMF.iid_apply, PMF.pi_apply, PMF.bind_apply]
  have hgen : ∀ k (G : Fin k → List Bool → ℝ≥0∞),
      (∑' f : Fin k → List Bool, ∏ j : Fin k, G j (f j)) =
      ∏ j : Fin k, ∑' a : List Bool, G j a := by
    intro k
    induction k with
    | zero =>
      intro G
      rw [Finset.univ_eq_empty, Finset.prod_empty, tsum_eq_single Fin.elim0]
      · simp
      · intro f hf; exact absurd (Subsingleton.elim f Fin.elim0) hf
    | succ k ih =>
      intro G
      rw [Fin.prod_univ_succ, ← ih (fun j => G j.succ)]
      rw [← Equiv.tsum_eq (Fin.consEquiv (fun _ : Fin (k + 1) => List Bool))]
      have hcons (p : List Bool × (Fin k → List Bool)) :
          (∏ j : Fin (k + 1), G j (Fin.consEquiv (fun _ : Fin (k + 1) => List Bool) p j)) =
          G 0 p.1 * ∏ j : Fin k, G j.succ (p.2 j) := by
        rw [Fin.prod_univ_succ]; simp [Fin.consEquiv]
      simp_rw [hcons, tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have hmul (f : Fin M → List Bool) :
      (∏ j : Fin M, μO (f j)) * (∏ j : Fin M, O.evalBit (f j) x (v j)) =
      ∏ j : Fin M, (μO (f j) * O.evalBit (f j) x (v j)) :=
    (Finset.prod_mul_distrib).symm
  simp_rw [hmul]
  exact hgen M (fun j obf => μO obf * O.evalBit obf x (v j))

/-! ### Lemma `lem:fixed_randomness_correctness` (`implication.tex:128-159`) -/

/-- Irreducible wrapper for the odd parallel repetition count `18 * (lam + n + 2) + 1`, preventing
`whnf` from unfolding `OracleComp.iterate` or `PMF.iid` 37 times during elaboration. -/
private irreducible_def fixedRandReps (lam n : ℕ) : ℕ := 18 * (lam + n + 2) + 1

private theorem fixedRandReps_eq (lam n : ℕ) : fixedRandReps lam n = 18 * (lam + n + 2) + 1 := by
  rw [fixedRandReps]

/-- **Lemma `lem:fixed_randomness_correctness`** (`implication.tex:128-159`): any
$(\QQ, \CC, \CC)$-iO scheme for classical circuits yields a $(\QQ, \CC, \CC)$-iO scheme satisfying
simultaneous fixed-randomness correctness over all inputs `x ∈ {0, 1}^{n_λ}`. -/
theorem lem_fixed_randomness_correctness (O : ClassicalEncObf .Q .C) (hO : O.IsIO) :
    ∃ O' : ClassicalEncObf .Q .C, O'.IsIO ∧ O'.HasFixedRandomnessCorrectness := by
  classical
  -- Step 1: Extract padded coin-tape evaluator for `O.evalBit`.
  obtain ⟨P0, hP0_ppt, hP0_eq⟩ := O.evalPPT rfl
  let Pbit : List Bool × List Bool → ProbComp Bool :=
    fun p => (fun w => w.headD false) <$> P0 p
  have hPbit_ppt : IsPPTOn (encPair encBits encBits) encBool Pbit :=
    hP0_ppt.map (ComputableInPolyTime.headD false)
  have hPbit_eval (obfC x : List Bool) : ProbComp.eval (Pbit (obfC, x)) = O.evalBit obfC x := by
    rw [ClassicalEncObf.evalBit_eq, ClassicalQPT.evalBit_eq, hP0_eq obfC x]
    simp [Pbit, ProbComp.eval_map]
  obtain ⟨c0, d0, rawEval, hraw_pt, hraw_law⟩ := hPbit_ppt.exists_padded_bool_coin_evaluator
  -- Step 2: Parallel repetition count `M(lam, n) = 18 * (lam + n + 2) + 1` (odd).
  let Mrep (lam n : ℕ) : ℕ := fixedRandReps lam n
  have hMrep_pt : ComputableInPolyTime (fun p : ℕ × ℕ => Mrep p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have hfun : (fun p : ℕ × ℕ => Mrep p.1 p.2) = fun p => 18 * (p.1 + p.2 + 2) + 1 :=
      funext fun p => fixedRandReps_eq p.1 p.2
    rw [hfun]
    exact ((ComputableInPolyTime.const 18).unary_mul'
      (((ComputableInPolyTime.fst encUnary encUnary).unary_add'
        (ComputableInPolyTime.snd encUnary encUnary)).unary_add' (.const 2))).unary_add' (.const 1)
  -- Step 3: Amplified obfuscator `obf'` running `O.obf` `Mrep lam C.1` times and outputting
  -- `encList encBits obfs`.
  obtain ⟨cL, dL, hlenO⟩ := O.obfOraclePPT.length_le
  let stepObf (p : ℕ × BoolCircuit) (acc : List (List Bool)) :
      WordOracleComp DeviceOp (List (List Bool)) := do
    let y ← O.obfProgram p
    resetRange 0 (O.obfWidth p.1 p.2.1 p.2.2.size)
    pure (acc ++ [y])
  let obfProg' (p : ℕ × BoolCircuit) : WordOracleComp DeviceOp (List Bool) :=
    (encList encBits) <$> OracleComp.iterate (Mrep p.1 p.2.1) (stepObf p) []
  have hobfProg'_ppt :
      IsOraclePPTOn (Operation := DeviceOp) (encPair encUnary (Boolean.encCircuit 1)) encBits
        obfProg' := by
    let E := encPair encUnary (Boolean.encCircuit 1)
    have hlam := ComputableInPolyTime.fst encUnary (Boolean.encCircuit 1)
    have hC := ComputableInPolyTime.snd encUnary (Boolean.encCircuit 1)
    have hn := computableInPolyTime_circuit_inLen.comp hC
    have hs := computableInPolyTime_circuit_size.comp hC
    have hcnt := hMrep_pt.comp (hlam.prod hn)
    have hsing : ComputableInPolyTime (fun y : List Bool => [y]) encBits (encList encBits) :=
      (ComputableInPolyTime.cons encBits).comp
        ((ComputableInPolyTime.id' (encIn := encBits)).prod (.const []))
    have hstep : IsOraclePPTOn (Operation := DeviceOp) (encPair E (encList encBits))
        (encList encBits) (fun q => stepObf q.1 q.2) := by
      have hp := ComputableInPolyTime.fst E (encList encBits)
      have hacc := ComputableInPolyTime.snd E (encList encBits)
      have h1 := O.obfOraclePPT.preprocess hp
      have hp1 := ComputableInPolyTime.fst (encPair E (encList encBits)) encBits
      have h2 := isOraclePPTOn_resetRange (.const 0)
        (O.polyTime_obfWidth.comp
          ((((hlam.comp hp).comp hp1).prod ((hn.comp hp).comp hp1)).prod ((hs.comp hp).comp hp1)))
      have h3 : ComputableInPolyTime
          (fun r : (((ℕ × BoolCircuit) × List (List Bool)) × List Bool) × Unit =>
            r.1.1.2 ++ [r.1.2])
          (encPair (encPair (encPair E (encList encBits)) encBits) encUnit)
          (encList encBits) := by
        have hr := ComputableInPolyTime.fst (encPair (encPair E (encList encBits)) encBits) encUnit
        have ha' := hacc.comp ((ComputableInPolyTime.fst (encPair E (encList encBits))
          encBits).comp hr)
        have hy := (ComputableInPolyTime.snd (encPair E (encList encBits)) encBits).comp hr
        exact (ComputableInPolyTime.listAppend encBits).comp (ha'.prod (hsing.comp hy))
      exact h1.bind_with (h2.bind_with h3.isOraclePPTOn)
    have hlen_app : ∀ (l : List (List Bool)) (a : List Bool),
        (encList encBits (l ++ [a])).length ≤ (encList encBits l).length + (2 * a.length + 3) := by
      intro l a
      induction l with
      | nil =>
        simp only [List.nil_append, encList_cons, encList_nil, List.length_append, length_frame,
          encBits_apply, List.length_nil]
        omega
      | cons b bs ih => simp only [List.cons_append, encList_cons, List.length_append]; omega
    have hgr : PolyBounded (fun p : ℕ × BoolCircuit => (E p).length)
        (fun p => 2 * (cL * ((E p).length + 1) ^ dL) + 3) := by
      refine ⟨fun n => 2 * (cL * (n + 1) ^ dL) + 3, ?_, fun _ => le_rfl⟩
      rw [polynomiallyBounded_iff_le]
      refine ⟨2 * cL + 3, dL, fun n => ?_⟩
      have h1 : 1 ≤ (n + 1) ^ dL := one_le_pow₀ (by omega)
      nlinarith
    have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth (Operation := DeviceOp)
      (input := E) (stateEncoding := encList encBits)
      (count := fun p => Mrep p.1 p.2.1) (initial := fun _ => []) (step := stepObf)
      hcnt (.const []) hstep hgr
      (fun p acc next hnext => by
        dsimp only [stepObf] at hnext
        obtain ⟨y, hy, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨_, -, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hrest
        rw [OracleComp.eq_of_mem_supportWith_pure hrest]
        obtain ⟨S', o', s0, s1, hrun⟩ := ProbOracleComp.mem_support_iff_exists.mp hy
        rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
        have hly := hlenO p S' o' s0 s1 y hrun
        simp only [encBits_apply] at hly
        have hlen_a := hlen_app acc y
        dsimp only [E] at hlen_a ⊢
        omega)
    exact hiter.map (ComputableInPolyTime.encoding_comp
      (ComputableInPolyTime.id' (encIn := encList encBits)))
  -- Step 4: Deterministic majority-vote evaluator `evalDet'` and classical PPT `P'`.
  let decList : Decoder (encList encBits) := Decoder.list Decoder.bits
  let perB (obfC' x : List Bool) : ℕ :=
    c0 * ((encPair encBits encBits (obfC', x)).length + 1) ^ d0
  let evalDet' (q : (List Bool × List Bool) × List Bool) : Bool :=
    let obfC' := q.1.1
    let r := q.1.2
    let x := q.2
    let obfs := (decList.decode obfC').take obfC'.length
    let B := perB obfC' x
    decide (obfs.length < 2 * countVotes rawEval B r x obfs)
  have hevalDet'_pt :
      ComputableInPolyTime evalDet' (encPair (encPair encBits encBits) encBits) encBool := by
    let Ein := encPair (encPair encBits encBits) encBits
    have hq1 := ComputableInPolyTime.fst (encPair encBits encBits) encBits
    have hobfC' := (ComputableInPolyTime.fst encBits encBits).comp hq1
    have hr := (ComputableInPolyTime.snd encBits encBits).comp hq1
    have hx := ComputableInPolyTime.snd (encPair encBits encBits) encBits
    have hobfs : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool => (decList.decode q.1.1).take q.1.1.length)
        Ein (encList encBits) :=
      ComputableInPolyTime.listTakeWithInput (decList.computableInPolyTime.comp hobfC')
        (ComputableInPolyTime.length_bits.comp hobfC')
    have hpairLen : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool =>
          (encPair encBits encBits (q.1.1, q.2)).length) Ein encUnary :=
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.encoding_comp (hobfC'.prod hx))
    have hB : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool => perB q.1.1 q.2) Ein encUnary :=
      (ComputableInPolyTime.const c0).unary_mul'
        ((ComputableInPolyTime.unary_pow d0).comp (hpairLen.unary_add' (.const 1)))
    let eCtx := encPair encUnary (encPair encBits encBits)
    let stEnc := encPair eCtx (encPair encUnary encUnary)
    have hstep_pt : ComputableInPolyTime
        (fun p : ((ℕ × (List Bool × List Bool)) × (ℕ × ℕ)) × List Bool =>
          countVotesStep rawEval p.1 p.2)
        (encPair stEnc encBits) stEnc := by
      have hst := ComputableInPolyTime.fst stEnc encBits
      have hobf := ComputableInPolyTime.snd stEnc encBits
      have hctx := (ComputableInPolyTime.fst eCtx (encPair encUnary encUnary)).comp hst
      have hic := (ComputableInPolyTime.snd eCtx (encPair encUnary encUnary)).comp hst
      have hB' := (ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hctx
      have hrx' := (ComputableInPolyTime.snd encUnary (encPair encBits encBits)).comp hctx
      have hr' := (ComputableInPolyTime.fst encBits encBits).comp hrx'
      have hx' := (ComputableInPolyTime.snd encBits encBits).comp hrx'
      have hidx := (ComputableInPolyTime.fst encUnary encUnary).comp hic
      have hcnt := (ComputableInPolyTime.snd encUnary encUnary).comp hic
      have hrow := ComputableInPolyTime.bitsRowWithInput hB' hidx hr'
      have hword := ComputableInPolyTime.encoding_comp (hobf.prod hx')
      have hbit := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
        (hraw_pt.comp (hrow.prod hword))
      have hinc := ComputableInPolyTime.ite' (encMid := encUnary) hbit (.const 1) (.const 0)
      exact hctx.prod ((hidx.unary_add' (.const 1)).prod (hcnt.unary_add' hinc))
    have hinit_pt : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool =>
          ((perB q.1.1 q.2, (q.1.2, q.2)), (0, 0))) Ein stEnc :=
      (hB.prod (hr.prod hx)).prod (.const (0, 0))
    have hfold_pt : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool =>
          ((decList.decode q.1.1).take q.1.1.length).foldl (countVotesStep rawEval)
            ((perB q.1.1 q.2, (q.1.2, q.2)), (0, 0)))
        Ein stEnc := by
      refine ComputableInPolyTime.foldl' (encA := encBits) (encL := encList encBits) (encB := stEnc)
        hobfs hinit_pt hstep_pt
        (B := fun q => 2 * (2 * perB q.1.1 q.2 + 1 + (2 * q.1.2.length + 1 + q.2.length)) + 1 +
          (2 * q.1.1.length + 1 + q.1.1.length))
        ?_ fun q i _ => ?_
      · refine ⟨fun n => 4 * (c0 * (n + 1) ^ d0) + 9 * n + 6, ?_, fun q => ?_⟩
        · rw [polynomiallyBounded_iff_le]
          refine ⟨4 * c0 + 15, max d0 1, fun n => ?_⟩
          have h1 : (n + 1) ^ d0 ≤ (n + 1) ^ max d0 1 :=
            Nat.pow_le_pow_right (by omega) (le_max_left d0 1)
          have h2 : n ≤ (n + 1) ^ max d0 1 :=
            le_trans (by simp : n ≤ (n + 1) ^ 1)
              (Nat.pow_le_pow_right (by omega) (le_max_right d0 1))
          have h3 : 1 ≤ (n + 1) ^ max d0 1 := one_le_pow₀ (by omega)
          nlinarith
        · have hEin : (Ein q).length =
              2 * (2 * q.1.1.length + 1 + q.1.2.length) + 1 + q.2.length := by
            simp only [Ein, length_encPair, encBits_apply]
          have hpair : (encPair encBits encBits (q.1.1, q.2)).length ≤ (Ein q).length := by
            simp only [length_encPair, encBits_apply]; omega
          have hper : perB q.1.1 q.2 ≤ c0 * ((Ein q).length + 1) ^ d0 :=
            Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left (by omega) d0)
          dsimp only
          omega
      · rw [foldl_countVotesStep]
        simp only [stEnc, eCtx, length_encPair, encUnary_apply, List.length_replicate,
          encBits_apply, Nat.zero_add]
        have h1 : (((decList.decode q.1.1).take q.1.1.length).take i).length ≤ q.1.1.length := by
          simp only [List.length_take]; omega
        have h2 : (List.ofFn fun j :
            Fin (((decList.decode q.1.1).take q.1.1.length).take i).length =>
            (rawEval (BitString.listRow (perB q.1.1 q.2) j.val q.1.2)
              (encPair encBits encBits ((((decList.decode q.1.1).take q.1.1.length).take i)[j.val],
                q.2))).headD false).count true ≤
            (((decList.decode q.1.1).take q.1.1.length).take i).length := by
          have := List.count_le_length (a := true) (l := List.ofFn fun j :
            Fin (((decList.decode q.1.1).take q.1.1.length).take i).length =>
            (rawEval (BitString.listRow (perB q.1.1 q.2) j.val q.1.2)
              (encPair encBits encBits ((((decList.decode q.1.1).take q.1.1.length).take i)[j.val],
                q.2))).headD false)
          rwa [List.length_ofFn] at this
        omega
    have hcnt_pt := (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd eCtx (encPair encUnary encUnary)).comp hfold_pt)
    have hlen_pt := (ComputableInPolyTime.length encBits).comp hobfs
    exact hlen_pt.unary_lt' ((ComputableInPolyTime.const 2).unary_mul' hcnt_pt)
  -- Classical PPT evaluation program `P'` sampling `r` of length `totB(obfC', x)` and running
  -- `evalDet'`.
  let totB (obfC' x : List Bool) : ℕ :=
    ((decList.decode obfC').take obfC'.length).length * perB obfC' x
  let P' (p : List Bool × List Bool) : ProbComp (List Bool) := do
    let r ← BitString.sampleList (totB p.1 p.2)
    pure [evalDet' ((p.1, r), p.2)]
  have hP'_ppt : IsPPTOn (encPair encBits encBits) encBits P' := by
    have hp1 := ComputableInPolyTime.fst encBits encBits
    have hp2 := ComputableInPolyTime.snd encBits encBits
    have hobfs := ComputableInPolyTime.listTakeWithInput (decList.computableInPolyTime.comp hp1)
      (ComputableInPolyTime.length_bits.comp hp1)
    have hpairLen := ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.encoding_comp (hp1.prod hp2))
    have hB := (ComputableInPolyTime.const c0).unary_mul'
      ((ComputableInPolyTime.unary_pow d0).comp (hpairLen.unary_add' (.const 1)))
    have htot := ((ComputableInPolyTime.length encBits).comp hobfs).unary_mul' hB
    have hsamp : IsPPTOn (encPair encBits encBits) encBits
        (fun p => BitString.sampleList (totB p.1 p.2)) := htot.sampleList
    have hpost : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool => [evalDet' ((q.1.1, q.2), q.1.2)])
        (encPair (encPair encBits encBits) encBits) encBits := by
      have hq1 := ComputableInPolyTime.fst (encPair encBits encBits) encBits
      have hq2 := ComputableInPolyTime.snd (encPair encBits encBits) encBits
      have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
      exact hsing.comp (hevalDet'_pt.comp (((hp1.comp hq1).prod hq2).prod (hp2.comp hq1)))
    exact hsamp.bind_with hpost.isPPTOn
  let evalQPT' : ClassicalQPT := ClassicalQPT.ofProbComp
    (fun raw => P' (unframe raw, dropFrame raw))
    (hP'_ppt.preprocess (ComputableInPolyTime.unframe.prod ComputableInPolyTime.dropFrame))
  -- Step 5: Assemble `O' : ClassicalEncObf .Q .C`.
  let O' : ClassicalEncObf .Q .C :=
    { obfWidth := O.obfWidth
      obfProgram := obfProg'
      polyTime_obfWidth := O.polyTime_obfWidth
      obfOraclePPT := hobfProg'_ppt
      eval := evalQPT'
      obfPPT := fun h => by cases h
      evalPPT := fun _ => ⟨P', hP'_ppt, fun obfC' x => by
        dsimp only [evalQPT']
        rw [ClassicalQPT.eval_ofProbComp, unframe_encPair_encBits, dropFrame_encPair_encBits]⟩ }
  -- Exact distribution of `O'.obfEval`.
  have hobf'_eval (lam : ℕ) (C : BoolCircuit) :
      O'.obfEval lam C =
        (PMF.iid (O.obfEval lam C) (Mrep lam C.1)).map
          (fun f => encList encBits (List.ofFn f)) := by
    rw [ClassicalEncObf.obfEval_eq]
    dsimp only [O', obfProg']
    rw [ProbOracleComp.runWith_map, PMF.map_comp]
    have hfst_map : (Prod.fst ∘ Prod.map (encList encBits)
        (id : DeviceState (O.obfWidth lam C.1 C.2.size) Unit Unit → _)) =
        (encList encBits) ∘ Prod.fst := rfl
    rw [hfst_map, ← PMF.map_comp]
    have hiter_eq : ∀ k,
        (ProbOracleComp.runWith (qHandler (O.obfWidth lam C.1 C.2.size))
          (OracleComp.iterate k (stepObf (lam, C)) [])
          (zeroDevice (O.obfWidth lam C.1 C.2.size))).map Prod.fst =
        (PMF.iid (O.obfEval lam C) k).map List.ofFn := by
      intro k
      induction k with
      | zero =>
        rw [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, pmf_map_pure]
        change PMF.pure [] = (PMF.pure Fin.elim0).map List.ofFn
        rw [pmf_map_pure]; simp
      | succ k ih =>
        have hfront : ∀ n a, OracleComp.iterate (n + 1) (stepObf (lam, C)) a =
            stepObf (lam, C) a >>= OracleComp.iterate n (stepObf (lam, C)) := by
          intro n
          induction n with
          | zero =>
            intro a
            rw [OracleComp.iterate_succ, OracleComp.iterate_zero, pure_bind,
              show OracleComp.iterate 0 (stepObf (lam, C)) = pure from
                funext (OracleComp.iterate_zero (stepObf (lam, C))), bind_pure]
          | succ n ihn => intro a; rw [OracleComp.iterate_succ, ihn a, bind_assoc]; rfl
        have hshift_acc : ∀ n (pre : List (List Bool)),
            (ProbOracleComp.runWith (qHandler (O.obfWidth lam C.1 C.2.size))
              (OracleComp.iterate n (stepObf (lam, C)) pre)
              (zeroDevice (O.obfWidth lam C.1 C.2.size))).map Prod.fst =
            ((ProbOracleComp.runWith (qHandler (O.obfWidth lam C.1 C.2.size))
              (OracleComp.iterate n (stepObf (lam, C)) [])
              (zeroDevice (O.obfWidth lam C.1 C.2.size))).map Prod.fst).map (pre ++ ·) := by
          intro n
          induction n with
          | zero =>
            intro pre
            simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, pmf_map_pure,
              List.append_nil]
          | succ n ihn =>
            intro pre
            rw [hfront n pre, hfront n [], ProbOracleComp.runWith_bind]
            conv_rhs => rw [ProbOracleComp.runWith_bind]
            have hstep_pre (a : List (List Bool)) :
                ProbOracleComp.runWith (qHandler (O.obfWidth lam C.1 C.2.size))
                  (stepObf (lam, C) a) (zeroDevice (O.obfWidth lam C.1 C.2.size)) =
                (ProbOracleComp.runWith (qHandler (O.obfWidth lam C.1 C.2.size))
                  (O.obfProgram (lam, C)) (zeroDevice (O.obfWidth lam C.1 C.2.size))).map
                  fun x => (a ++ [x.1], zeroDevice (O.obfWidth lam C.1 C.2.size)) := by
              dsimp only [stepObf]
              simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
                runWith_resetRange_eq_zeroDevice, PMF.pure_bind]
              rw [show (fun x : List Bool × DeviceState (O.obfWidth lam C.1 C.2.size) Unit Unit =>
                    PMF.pure (a ++ [x.1], zeroDevice (O.obfWidth lam C.1 C.2.size))) =
                  PMF.pure ∘ fun x => (a ++ [x.1], zeroDevice (O.obfWidth lam C.1 C.2.size))
                  from rfl, PMF.bind_pure_comp]
            rw [hstep_pre pre, hstep_pre [], PMF.bind_map, PMF.bind_map, PMF.map_bind,
              PMF.map_bind, PMF.map_bind]
            congr 1; funext ⟨y, _⟩
            dsimp only [Function.comp_apply, List.nil_append]
            rw [ihn (pre ++ [y]), ihn [y], PMF.map_comp, PMF.map_comp, PMF.map_comp]
            exact congrArg (PMF.map · _) (funext fun p => by simp [List.append_assoc])
        rw [hfront k [], ProbOracleComp.runWith_bind]
        have hstep_nil :
            ProbOracleComp.runWith (qHandler (O.obfWidth lam C.1 C.2.size))
              (stepObf (lam, C) []) (zeroDevice (O.obfWidth lam C.1 C.2.size)) =
            (ProbOracleComp.runWith (qHandler (O.obfWidth lam C.1 C.2.size))
              (O.obfProgram (lam, C)) (zeroDevice (O.obfWidth lam C.1 C.2.size))).map
              fun x => ([x.1], zeroDevice (O.obfWidth lam C.1 C.2.size)) := by
          dsimp only [stepObf]
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
            runWith_resetRange_eq_zeroDevice, PMF.pure_bind, List.nil_append]
          rw [show (fun x : List Bool × DeviceState (O.obfWidth lam C.1 C.2.size) Unit Unit =>
                PMF.pure ([x.1], zeroDevice (O.obfWidth lam C.1 C.2.size))) =
              PMF.pure ∘ fun x => ([x.1], zeroDevice (O.obfWidth lam C.1 C.2.size))
              from rfl, PMF.bind_pure_comp]
        rw [hstep_nil, PMF.bind_map, PMF.map_bind, PMF.iid]
        change _ = (((O.obfEval lam C).bind fun a =>
          (PMF.iid (O.obfEval lam C) k).map (Fin.cons a)).map List.ofFn)
        rw [PMF.map_bind, ClassicalEncObf.obfEval_eq, PMF.bind_map]
        congr 1; funext ⟨y, _⟩
        dsimp only [Function.comp_apply]
        rw [hshift_acc k [y], ih, PMF.map_comp, PMF.map_comp, ← ClassicalEncObf.obfEval_eq]
        exact congrArg (PMF.map · _) (funext fun f => by simp [List.ofFn_succ])
    rw [hiter_eq (Mrep lam C.1), PMF.map_comp]
    rfl
  -- Exact coin-tape realization of `O'.evalBit` for all `L ≥ c0 * (|enc(obfC', x)| + 1)^(d0 + 1)`.
  have heval'_law (obfC' x : List Bool) (L : ℕ)
      (hL : c0 * ((encPair encBits encBits (obfC', x)).length + 1) ^ (d0 + 1) ≤ L) :
      O'.evalBit obfC' x = (BitString.uniformList L).map fun r => evalDet' ((obfC', r), x) := by
    have htot_le_L : totB obfC' x ≤ L := by
      have hlen1 : ((decList.decode obfC').take obfC'.length).length ≤
          (encPair encBits encBits (obfC', x)).length + 1 := by
        simp only [List.length_take, length_encPair, encBits_apply]; omega
      have hmul : totB obfC' x ≤
          ((encPair encBits encBits (obfC', x)).length + 1) * perB obfC' x :=
        Nat.mul_le_mul_right _ hlen1
      have hpow : ((encPair encBits encBits (obfC', x)).length + 1) *
          (c0 * ((encPair encBits encBits (obfC', x)).length + 1) ^ d0) =
          c0 * ((encPair encBits encBits (obfC', x)).length + 1) ^ (d0 + 1) := by
        rw [pow_succ]; ring
      dsimp only [totB, perB] at hmul ⊢; omega
    rw [ClassicalEncObf.evalBit_eq, ClassicalQPT.evalBit_eq]
    dsimp only [O', evalQPT']
    rw [ClassicalQPT.eval_ofProbComp, unframe_encPair_encBits, dropFrame_encPair_encBits]
    dsimp only [P']
    rw [ProbComp.eval_bind, BitString.eval_sampleList, PMF.map_bind]
    simp only [ProbComp.eval_pure, pmf_map_pure, List.headD_cons]
    rw [show (fun a : List Bool => PMF.pure (evalDet' ((obfC', a), x))) =
        PMF.pure ∘ (fun a => evalDet' ((obfC', a), x)) from rfl, PMF.bind_pure_comp,
      ← BitString.uniformList_take htot_le_L, PMF.map_comp]
    congr 1; funext r
    dsimp only [evalDet', Function.comp_apply]
    congr 1; congr 1; congr 1
    rw [countVotes_eq, countVotes_eq]
    congr 1; congr 1; funext j
    rw [listRow_take_mul j.isLt]
  -- Core fixed-randomness failure probability bound: for any polynomial-size family `(n, C)` and
  -- any valid `rLen`, `Pr[∃ x, evalDet'((obfC', r), x) ≠ C(x)] ≤ (2 : ℝ)⁻¹ ^ (lam + 2)` eventually.
  have hfixed_bound (n : ℕ → ℕ) (C : ∀ lam, Circuit Boolean.signature (n lam) 1)
      (hn : PolynomiallyBounded n) (hs : PolynomiallyBounded (fun lam => (C lam).size))
      (rLen : ℕ → ℕ)
      (hrLen : ∀ lam, ∀ obfC' ∈ (O'.obfEval lam ⟨n lam, C lam⟩).support, ∀ x : BitString (n lam),
        c0 * ((encPair encBits encBits (obfC', List.ofFn x)).length + 1) ^ (d0 + 1) ≤ rLen lam) :
      ∃ N : ℕ, ∀ lam ≥ N,
        (((O'.obfEval lam ⟨n lam, C lam⟩).bind fun obfC' =>
          (BitString.uniformList (rLen lam)).map fun r => (obfC', r)).toOuterMeasure
          { p | ∃ x : BitString (n lam),
            evalDet' ((p.1, p.2), List.ofFn x) ≠
              (C lam).eval Boolean.interpretation x 0 }).toReal ≤
        ((2 : ℝ)⁻¹) ^ (lam + 2) := by
    obtain ⟨N, hN⟩ := single_eval_err_le_of_isCorrect hO.1 n C hn hs (Polynomial.C 5)
    refine ⟨N, fun lam hlam => ?_⟩
    set M := Mrep lam (n lam)
    set μO := O.obfEval lam ⟨n lam, C lam⟩
    set μjoint := (O'.obfEval lam ⟨n lam, C lam⟩).bind fun obfC' =>
      (BitString.uniformList (rLen lam)).map fun r => (obfC', r)
    -- Per-input failure probability bound: `≤ 2^{-(lam + n lam + 2)}`.
    have hsingle (x : BitString (n lam)) :
        (μjoint.toOuterMeasure
          { p | evalDet' ((p.1, p.2), List.ofFn x) ≠
            (C lam).eval Boolean.interpretation x 0 }).toReal ≤
        ((2 : ℝ)⁻¹) ^ (lam + n lam + 2) := by
      set μbit : PMF Bool := μO.bind fun obf => O.evalBit obf (List.ofFn x)
      have hcorr_x : (2 / 3 : ℝ) ≤ (μbit ((C lam).eval Boolean.interpretation x 0)).toReal := by
        have h1 := hN lam hlam x
        simp only [Polynomial.eval_C, Nat.cast_ofNat] at h1
        have hsum := μbit.tsum_coe
        rw [tsum_bool] at hsum
        have hr := congrArg ENNReal.toReal hsum
        rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at hr
        have hmap : ((μO.bind fun obf => (O.evalBit obf (List.ofFn x)).map fun b' =>
              decide (b' ≠ (C lam).eval Boolean.interpretation x 0)) true) =
            μbit (!((C lam).eval Boolean.interpretation x 0)) := by
          rw [← PMF.map_bind]; change (μbit.map _) true = _
          rw [PMF.map_apply, tsum_bool]
          cases (C lam).eval Boolean.interpretation x 0 <;> simp
        rw [hmap] at h1
        cases htarget : (C lam).eval Boolean.interpretation x 0 <;> simp [htarget] at h1 hr ⊢ <;>
          linarith
      -- Identify the vote output distribution under `μjoint` with the majority of `M` i.i.d.
      -- draws from `μbit`.
      have hvote_dist :
          μjoint.map (fun p => evalDet' ((p.1, p.2), List.ofFn x)) =
          (PMF.pi (fun _ : Fin M => μbit)).map
            (fun v => decide (M < 2 * (List.ofFn v).count true)) := by
        dsimp only [μjoint]
        have hrL_all :
            ∀ obfC' ∈ ((PMF.iid μO M).map fun f => encList encBits (List.ofFn f)).support,
              c0 * ((encPair encBits encBits (obfC', List.ofFn x)).length + 1) ^ (d0 + 1) ≤
                rLen lam := by
          intro obfC' hobfC'
          refine hrLen lam obfC' ?_ x
          rw [hobf'_eval lam ⟨n lam, C lam⟩]
          exact hobfC'
        rw [hobf'_eval lam ⟨n lam, C lam⟩]
        exact fixedRand_vote_dist O rawEval c0 d0 M (rLen lam)
          (fun obfC y L hL => by rw [← hPbit_eval obfC y]; exact hraw_law (obfC, y) L hL)
          μO (List.ofFn x) hrL_all
      have hmeas_eq :
          μjoint.toOuterMeasure
            { p | evalDet' ((p.1, p.2), List.ofFn x) ≠ (C lam).eval Boolean.interpretation x 0 } =
          (PMF.pi (fun _ : Fin M => μbit)).toOuterMeasure
            { v | decide (M < 2 * (List.ofFn v).count true) ≠
              (C lam).eval Boolean.interpretation x 0 } := by
        have h1 {α : Type} (ν : PMF α) (g : α → Bool) (t : Bool) :
            ν.toOuterMeasure { a | g a ≠ t } = (ν.map g) (!t) := by
          rw [PMF.toOuterMeasure_apply, PMF.map_apply]
          refine tsum_congr fun a => ?_
          cases hga : g a <;> cases t <;> simp [hga, Set.indicator]
        rw [h1 μjoint _ _, h1 (PMF.pi (fun _ : Fin M => μbit)) _ _, hvote_dist]
      rw [hmeas_eq]
      have hMeq : M = 18 * (lam + n lam + 2) + 1 := fixedRandReps_eq lam (n lam)
      rw [hMeq]
      exact majority_fail_le_inv_two_pow (lam + n lam + 2) μbit
        ((C lam).eval Boolean.interpretation x 0) hcorr_x
    -- Union bound over all `2^{n lam}` inputs `x : BitString (n lam)`.
    have hunion :
        μjoint.toOuterMeasure
          { p | ∃ x : BitString (n lam),
            evalDet' ((p.1, p.2), List.ofFn x) ≠ (C lam).eval Boolean.interpretation x 0 } ≤
        ∑ x : BitString (n lam), μjoint.toOuterMeasure
          { p | evalDet' ((p.1, p.2), List.ofFn x) ≠ (C lam).eval Boolean.interpretation x 0 } := by
      have hset : { p : List Bool × List Bool | ∃ x : BitString (n lam),
            evalDet' ((p.1, p.2), List.ofFn x) ≠ (C lam).eval Boolean.interpretation x 0 } =
          ⋃ x ∈ (Finset.univ : Finset (BitString (n lam))),
            { p : List Bool × List Bool | evalDet' ((p.1, p.2), List.ofFn x) ≠
              (C lam).eval Boolean.interpretation x 0 } := by
        ext p; simp
      rw [hset]
      exact MeasureTheory.measure_biUnion_finset_le _ _
    have hunionR :
        (μjoint.toOuterMeasure
          { p | ∃ x : BitString (n lam),
            evalDet' ((p.1, p.2), List.ofFn x) ≠ (C lam).eval Boolean.interpretation x 0 }).toReal ≤
        ∑ x : BitString (n lam), (μjoint.toOuterMeasure
          { p | evalDet' ((p.1, p.2), List.ofFn x) ≠
            (C lam).eval Boolean.interpretation x 0 }).toReal := by
      rw [← ENNReal.toReal_sum (fun x _ => PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun x _ => PMF.toOuterMeasure_ne_top _ _)
        hunion
    have hsum_le :
        (∑ x : BitString (n lam), (μjoint.toOuterMeasure
          { p | evalDet' ((p.1, p.2), List.ofFn x) ≠
            (C lam).eval Boolean.interpretation x 0 }).toReal) ≤
        ((2 : ℝ)⁻¹) ^ (lam + 2) := by
      calc ∑ x : BitString (n lam), (μjoint.toOuterMeasure
            { p | evalDet' ((p.1, p.2), List.ofFn x) ≠
              (C lam).eval Boolean.interpretation x 0 }).toReal
          ≤ ∑ _x : BitString (n lam), ((2 : ℝ)⁻¹) ^ (lam + n lam + 2) :=
            Finset.sum_le_sum fun x _ => hsingle x
        _ = (2 : ℝ) ^ (n lam) * ((2 : ℝ)⁻¹) ^ (lam + n lam + 2) := by
            simp [Finset.sum_const, BitString]
        _ = ((2 : ℝ)⁻¹) ^ (lam + 2) := by
            rw [show lam + n lam + 2 = (lam + 2) + n lam by omega, pow_add, ← mul_assoc,
              mul_comm ((2 : ℝ) ^ n lam), mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num),
              one_pow, mul_one]
    exact le_trans hunionR hsum_le
  -- Step 6: Deduce `O'.IsCorrect`, `O'.IsIOSecure`, and `O'.HasFixedRandomnessCorrectness`.
  have hO'_fixed : O'.HasFixedRandomnessCorrectness := by
    refine ⟨c0, d0 + 1, evalDet', hevalDet'_pt, heval'_law, fun n C hn hs rLen hrLen => ?_⟩
    obtain ⟨N, hN⟩ := hfixed_bound n C hn hs rLen hrLen
    refine negligible_of_eventually_le (δ := fun lam => ((2 : ℝ≥0) ^ lam)⁻¹)
      negligible_inv_two_pow (Filter.eventually_atTop.mpr ⟨N, fun lam hlam => ?_⟩)
    rw [← NNReal.coe_le_coe]
    have hle := hN lam hlam
    have hcoe : ((((O'.obfEval lam ⟨n lam, C lam⟩).bind fun obfC =>
        (BitString.uniformList (rLen lam)).map fun r => (obfC, r)).toOuterMeasure
        { p | ∃ x : BitString (n lam),
          evalDet' ((p.1, p.2), List.ofFn x) ≠
            (C lam).eval Boolean.interpretation x 0 }).toNNReal : ℝ) =
        (((O'.obfEval lam ⟨n lam, C lam⟩).bind fun obfC =>
          (BitString.uniformList (rLen lam)).map fun r => (obfC, r)).toOuterMeasure
          { p | ∃ x : BitString (n lam),
            evalDet' ((p.1, p.2), List.ofFn x) ≠
              (C lam).eval Boolean.interpretation x 0 }).toReal := rfl
    rw [hcoe]
    refine le_trans hle ?_
    push_cast
    rw [← inv_pow]
    exact pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (by norm_num) (by norm_num) (by omega)
  have hO'_corr : O'.IsCorrect := by
    intro n C hn hs p
    obtain ⟨cO', dO', hlenO'⟩ := hobfProg'_ppt.length_le
    obtain ⟨cC, dC, hCpb⟩ := polynomiallyBounded_iff_le.mp (polyBounded_length_encCircuit C hn hs)
    obtain ⟨cn, dn, hnpb⟩ := polynomiallyBounded_iff_le.mp hn
    let maxObf (lam : ℕ) : ℕ := cO' * (2 * lam + 1 + cC * (lam + 1) ^ dC + 1) ^ dO'
    let rLen (lam : ℕ) : ℕ := c0 * (2 * maxObf lam + 1 + cn * (lam + 1) ^ dn + 1) ^ (d0 + 1)
    have hrLen : ∀ lam, ∀ obfC' ∈ (O'.obfEval lam ⟨n lam, C lam⟩).support, ∀ x : BitString (n lam),
        c0 * ((encPair encBits encBits (obfC', List.ofFn x)).length + 1) ^ (d0 + 1) ≤ rLen lam := by
      intro lam obfC' hobfC' x
      rw [ClassicalEncObf.obfEval_eq, PMF.support_map] at hobfC'
      obtain ⟨⟨y, s1⟩, hrun, rfl⟩ := hobfC'
      have hly := hlenO' (lam, ⟨n lam, C lam⟩)
        (DeviceState (O.obfWidth lam (n lam) (C lam).size) Unit Unit)
        (qHandler (O.obfWidth lam (n lam) (C lam).size))
        (zeroDevice (O.obfWidth lam (n lam) (C lam).size)) s1 y hrun
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply] at hly ⊢
      have h1 := hCpb lam
      have h2 := hnpb lam
      have hyl : y.length ≤ maxObf lam :=
        le_trans hly (Nat.mul_le_mul_left cO' (Nat.pow_le_pow_left (by omega) dO'))
      rw [List.length_ofFn]
      exact Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left (by omega) (d0 + 1))
    obtain ⟨N1, hN1⟩ := hfixed_bound n C hn hs rLen hrLen
    have hneg_sq : Negligible fun lam =>
        (((p.eval lam + 1) * (p.eval lam + 1) : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ lam)⁻¹ := by
      have hpb : PolynomiallyBounded (fun lam => (p.eval lam + 1) * (p.eval lam + 1)) := by
        obtain ⟨c, d, hcd⟩ := exists_poly_bound (computableInPolyTime_poly_eval p)
        rw [polynomiallyBounded_iff_le]
        refine ⟨(c + 1) * (c + 1), 2 * d, fun lam => ?_⟩
        have h1 := hcd lam; simp only [encUnary_apply, List.length_replicate] at h1
        have hp1 : 1 ≤ (lam + 1) ^ d := one_le_pow₀ (by omega)
        have hsq : ((lam + 1) ^ d) * ((lam + 1) ^ d) = (lam + 1) ^ (2 * d) := by
          rw [← pow_add, two_mul]
        nlinarith
      exact negligible_inv_two_pow.polynomiallyBounded_mul hpb
    obtain ⟨N2, hN2⟩ := (negligible_iff _).mp hneg_sq 0 1 one_pos
    refine ⟨max N1 N2, fun lam hlam => ?_⟩
    set ε : ℝ := 1 / (((p.eval lam : ℕ) : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    set μO' := O'.obfEval lam ⟨n lam, C lam⟩
    let badProb (obfC' : List Bool) : ℝ :=
      ((BitString.uniformList (rLen lam)).toOuterMeasure
        { r | ∃ x : BitString (n lam),
          evalDet' ((obfC', r), List.ofFn x) ≠ (C lam).eval Boolean.interpretation x 0 }).toReal
    have hexp_bad :
        (∑' obfC' : List Bool, (μO' obfC').toReal * badProb obfC') ≤ ((2 : ℝ)⁻¹) ^ (lam + 2) := by
      have h1 := hN1 lam (le_trans (le_max_left _ _) hlam)
      have heq :
          ((μO'.bind fun obfC' => (BitString.uniformList (rLen lam)).map fun r =>
            (obfC', r)).toOuterMeasure
            { q | ∃ x : BitString (n lam),
              evalDet' ((q.1, q.2), List.ofFn x) ≠
                (C lam).eval Boolean.interpretation x 0 }).toReal =
          ∑' obfC' : List Bool, (μO' obfC').toReal * badProb obfC' := by
        rw [PMF.toOuterMeasure_bind_apply]
        have hpt (obfC' : List Bool) :
            ((BitString.uniformList (rLen lam)).map fun r => (obfC', r)).toOuterMeasure
              { q | ∃ x : BitString (n lam),
                evalDet' ((q.1, q.2), List.ofFn x) ≠ (C lam).eval Boolean.interpretation x 0 } =
            (BitString.uniformList (rLen lam)).toOuterMeasure
              { r | ∃ x : BitString (n lam),
                evalDet' ((obfC', r), List.ofFn x) ≠ (C lam).eval Boolean.interpretation x 0 } := by
          rw [PMF.toOuterMeasure_map_apply]; rfl
        simp_rw [hpt]
        rw [ENNReal.tsum_toReal_eq (fun obfC' =>
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _))]
        exact tsum_congr fun obfC' => ENNReal.toReal_mul
      rwa [heq] at h1
    set Good : Set (List Bool) := { obfC' | ∀ x : BitString (n lam),
      1 - ε ≤ (O'.evalBit obfC' (List.ofFn x) ((C lam).eval Boolean.interpretation x 0)).toReal }
    have hbad_compl : (μO'.toOuterMeasure Goodᶜ).toReal ≤ ε := by
      have hsub : Goodᶜ ∩ μO'.support ⊆ { obfC' | ε < badProb obfC' } := by
        intro obfC' ⟨hng, hsupp⟩
        simp only [Set.mem_ofPred_eq, Good, Set.mem_compl_iff, not_forall, not_le] at hng ⊢
        obtain ⟨x, hx⟩ := hng
        have hev := heval'_law obfC' (List.ofFn x) (rLen lam) (hrLen lam obfC' hsupp x)
        have hcomp :
            1 - (O'.evalBit obfC' (List.ofFn x) ((C lam).eval Boolean.interpretation x 0)).toReal =
            ((BitString.uniformList (rLen lam)).toOuterMeasure
              { r | evalDet' ((obfC', r), List.ofFn x) ≠
                (C lam).eval Boolean.interpretation x 0 }).toReal := by
          have hadd := PMF.toOuterMeasure_toReal_add_compl (BitString.uniformList (rLen lam))
            { r | evalDet' ((obfC', r), List.ofFn x) = (C lam).eval Boolean.interpretation x 0 }
          have heq1 :
              ((BitString.uniformList (rLen lam)).toOuterMeasure
                { r | evalDet' ((obfC', r), List.ofFn x) =
                  (C lam).eval Boolean.interpretation x 0 }).toReal =
              (O'.evalBit obfC' (List.ofFn x)
                ((C lam).eval Boolean.interpretation x 0)).toReal := by
            rw [hev, PMF.map_apply, PMF.toOuterMeasure_apply]
            congr 1; refine tsum_congr fun r => ?_
            by_cases hr : evalDet' ((obfC', r), List.ofFn x) =
                (C lam).eval Boolean.interpretation x 0
            · simp [Set.indicator, hr]
            · simp [Set.indicator, hr, Ne.symm hr]
          have hc_eq : { r | evalDet' ((obfC', r), List.ofFn x) =
                (C lam).eval Boolean.interpretation x 0 }ᶜ =
              { r | evalDet' ((obfC', r), List.ofFn x) ≠
                (C lam).eval Boolean.interpretation x 0 } := rfl
          rw [heq1, hc_eq] at hadd; linarith
        have hmono :
            ((BitString.uniformList (rLen lam)).toOuterMeasure
              { r | evalDet' ((obfC', r), List.ofFn x) ≠
                (C lam).eval Boolean.interpretation x 0 }).toReal ≤ badProb obfC' :=
          ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono fun r hr => ⟨x, hr⟩)
        linarith
      have hmarkov : ε * (μO'.toOuterMeasure Goodᶜ).toReal ≤
          ∑' obfC' : List Bool, (μO' obfC').toReal * badProb obfC' := by
        have hGc : (μO'.toOuterMeasure Goodᶜ).toReal =
            ∑' obfC', if obfC' ∈ Goodᶜ ∩ μO'.support then (μO' obfC').toReal else 0 := by
          rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq (fun obfC' => by
            by_cases h : obfC' ∈ Goodᶜ
            · simp only [Set.indicator_of_mem h]; exact PMF.apply_ne_top _ _
            · simp only [Set.indicator_of_notMem h, ne_eq, ENNReal.zero_ne_top,
                not_false_eq_true])]
          refine tsum_congr fun obfC' => ?_
          by_cases h1 : obfC' ∈ Goodᶜ
          · by_cases h2 : obfC' ∈ μO'.support
            · simp only [Set.indicator_of_mem h1, Set.mem_inter_iff, h1, h2, and_self, ↓reduceIte]
            · have hz : μO' obfC' = 0 := (PMF.apply_eq_zero_iff μO' obfC').mpr h2
              simp only [Set.indicator_of_mem h1, hz, ENNReal.toReal_zero, Set.mem_inter_iff, h2,
                and_false, ↓reduceIte]
          · simp only [Set.indicator_of_notMem h1, ENNReal.toReal_zero, Set.mem_inter_iff, h1,
              false_and, ↓reduceIte]
        rw [hGc, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun obfC' => ?_) ?_ ?_
        · by_cases h : obfC' ∈ Goodᶜ ∩ μO'.support
          · simp only [h, ↓reduceIte]
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (le_of_lt (hsub h)) ENNReal.toReal_nonneg
          · simp only [h, ↓reduceIte, mul_zero]
            exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        · refine Summable.mul_left _ (Summable.of_nonneg_of_le
            (fun _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
            (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
            (summable_pmf_toReal μO'))
        · refine Summable.of_nonneg_of_le
            (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (fun obfC' => mul_le_of_le_one_right ENNReal.toReal_nonneg
              (ENNReal.toReal_le_of_le_ofReal zero_le_one (by
                rw [ENNReal.ofReal_one]; exact PMF.toOuterMeasure_le_one _ _)))
            (summable_pmf_toReal μO')
      have h2 := le_of_lt (hN2 lam (le_trans (le_max_right _ _) hlam))
      simp only [pow_zero, one_mul] at h2
      have h2R : (((p.eval lam + 1) * (p.eval lam + 1) : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ lam ≤ 1 := by
        have := NNReal.coe_le_coe.mpr h2
        push_cast at this
        simpa [inv_pow] using this
      have hpow_le : ((2 : ℝ)⁻¹) ^ (lam + 2) ≤ ((2 : ℝ)⁻¹) ^ lam :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hle_eps2 : ((2 : ℝ)⁻¹) ^ (lam + 2) ≤ ε * ε := by
        dsimp only [ε]
        have hpos1 : (0 : ℝ) < ((p.eval lam : ℕ) : ℝ) + 1 := by positivity
        rw [div_mul_div_comm, one_mul, le_div_iff₀ (mul_pos hpos1 hpos1)]
        have hcast : (((p.eval lam : ℕ) : ℝ) + 1) * (((p.eval lam : ℕ) : ℝ) + 1) =
            (((p.eval lam + 1) * (p.eval lam + 1) : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, mul_comm]
        exact le_trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)) h2R
      nlinarith
    have hadd := PMF.toOuterMeasure_toReal_add_compl μO' Good
    linarith
  have hO'_sec : O'.IsIOSecure := by
    intro n C₀ C₁ hn hs hsize hequiv A
    have hMpb : PolynomiallyBounded (fun lam => Mrep lam (n lam)) := by
      obtain ⟨cn, dn, hnpb⟩ := polynomiallyBounded_iff_le.mp hn
      rw [polynomiallyBounded_iff_le]
      refine ⟨18 * (cn + 1) + 37, max dn 1, fun lam => ?_⟩
      dsimp only [Mrep]
      rw [fixedRandReps_eq]
      have h1 := (hnpb lam).trans (Nat.mul_le_mul_left cn
        (Nat.pow_le_pow_right (by omega) (le_max_left dn 1)))
      have hlamD : lam ≤ (lam + 1) ^ max dn 1 :=
        le_trans (by simp : lam ≤
          (lam + 1) ^ 1) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      have h1D : 1 ≤ (lam + 1) ^ max dn 1 := one_le_pow₀ (by omega)
      nlinarith
    have hmc := O.multiCopy_indistinguishable_nonUniform hO.2 C₀ C₁ hn hs hsize hequiv hMpb A
    refine hmc.congr fun lam => ?_
    simp_rw [hobf'_eval, PMF.bind_map]
    rfl
  exact ⟨O', ⟨hO'_corr, hO'_sec⟩, hO'_fixed⟩

end Papers.arxiv_2506_19542
