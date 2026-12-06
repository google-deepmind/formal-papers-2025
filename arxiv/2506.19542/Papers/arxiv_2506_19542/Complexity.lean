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

public import Papers.arxiv_2506_19542.QPTCombinators
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.UP
import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani.Reduction
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.USAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.BoundedUniform
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Infinitely-Often Quantum Complexity (`i.o.BQP`), Promise `UP`, and Valiant–Vazirani

This module formalizes Section 2.2 of the paper (`preliminaries.tex`):

## Main definitions

* `ioBQP`: infinitely-often bounded-error quantum polynomial-time promise problems.
* `PromiseUP`: unambiguous non-deterministic polynomial-time promise problems.

## Main results

* `BQP_subset_ioBQP`, `UP_subset_PromiseUP`: embeddings of standard decision classes.
* `ioBQP_of_one_sided_inv_poly`: one-sided `1 / poly` amplification into `ioBQP`.
* `amplify_two_sided_inv_linear`: two-sided majority amplification to error `≤ 1 / (4 (n + 1))`.
* `cor_VV` (Lemma `cor:VV`): if `NP ⊈ i.o.BQP`, then `PromiseUP ⊈ i.o.BQP`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Complexity Cslib.Quantum Cslib.Probability Cslib.Crypto Logic.PL Turing.MultiTapeTM
open scoped NNReal

/-! ### Complexity Classes `i.o.BQP` and `PromiseUP` -/

/-- A promise problem `P = (P_yes, P_no)` on bit strings is in `i.o.BQP` if there exists a uniform
QPT algorithm `Q` that decides `P` with error at most `1/3` on infinitely many input lengths. -/
@[expose] def ioBQP : Set (PromiseProblem (List Bool)) :=
  { P | ∃ Q : ClassicalQPT, ∀ N : ℕ, ∃ n ≥ N,
    (∀ x ∈ P.yes, x.length = n → (2 : ℝ) / 3 ≤ Q.acceptProb x) ∧
    (∀ x ∈ P.no, x.length = n → Q.acceptProb x ≤ (1 : ℝ) / 3) }

/-- A promise problem `P = (P_yes, P_no)` on bit strings is in `PromiseUP` if there exist a
polynomial `m` and a deterministic polynomial-time verifier `M` such that every YES-instance has a
unique witness in `{0, 1}^{m(|x|)}` and NO-instances have no witness. -/
@[expose] def PromiseUP : Set (PromiseProblem (List Bool)) :=
  { P | ∃ (m : Polynomial ℕ) (M : List Bool × List Bool → Bool),
    ComputableInPolyTime M (encPair encBits encBits) encBool ∧
    (∀ x ∈ P.yes, ∃! w : BitString (m.eval x.length), M (x, List.ofFn w) = true) ∧
    (∀ x ∈ P.no, ∀ w : BitString (m.eval x.length), M (x, List.ofFn w) = false) }

/-- Every `BQP` language (as a promise problem via `PromiseProblem.ofSet`) lies in `ioBQP`. -/
theorem BQP_subset_ioBQP {L : Set (List Bool)} (hL : L ∈ BQP encBits) :
    PromiseProblem.ofSet L ∈ ioBQP := by
  obtain ⟨F, hF⟩ := (mem_BQP (enc := encBits)).mp hL
  refine ⟨ClassicalQPT.ofUniformCircuitFamily F, fun N => ⟨N, le_rfl, ?_, ?_⟩⟩
  · intro x hx _
    rw [ClassicalQPT.acceptProb_ofUniformCircuitFamily]
    exact (hF x).1 hx
  · intro x hx _
    rw [ClassicalQPT.acceptProb_ofUniformCircuitFamily]
    exact (hF x).2 hx

/-- Every `UP` language (as a promise problem via `PromiseProblem.ofSet`) lies in `PromiseUP`. -/
theorem UP_subset_PromiseUP {L : Set (List Bool)} (hL : L ∈ UP encBits) :
    PromiseProblem.ofSet L ∈ PromiseUP := by
  obtain ⟨p, V, hV, hle, hiff⟩ := (mem_UP (enc := encBits)).mp hL
  refine ⟨p, V, hV, ?_, ?_⟩
  · intro x hx
    have hcard : (Finset.univ.filter fun w : BitString (p.eval x.length) =>
        V (x, List.ofFn w) = true).card = 1 := by
      have h1 : acceptCount V x (p.eval x.length) = 1 := (hiff x).mp hx
      simpa [acceptCount] using h1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    refine ⟨w, ?_, ?_⟩
    · have hmem : w ∈ Finset.univ.filter (fun u : BitString (p.eval x.length) =>
          V (x, List.ofFn u) = true) := by rw [hw]; exact Finset.mem_singleton_self w
      exact (Finset.mem_filter.mp hmem).2
    · intro u hu
      have hmem : u ∈ Finset.univ.filter (fun v : BitString (p.eval x.length) =>
          V (x, List.ofFn v) = true) := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
      rw [hw] at hmem
      exact Finset.mem_singleton.mp hmem
  · intro x hx w
    have h0 : acceptCount V x (p.eval x.length) = 0 := by
      by_contra hne
      have hle1 : acceptCount V x (p.eval x.length) ≤ 1 := by
        simpa [encBits] using hle x
      have h1 : acceptCount V x (p.eval x.length) = 1 := by omega
      exact hx ((hiff x).mpr (by simpa [encBits] using h1))
    by_contra hne
    have htrue : V (x, List.ofFn w) = true := Bool.eq_true_of_not_eq_false hne
    have hmem : w ∈ Finset.univ.filter (fun u : BitString (p.eval x.length) =>
        V (x, List.ofFn u) = true) := Finset.mem_filter.mpr ⟨Finset.mem_univ w, htrue⟩
    have hpos : 0 < (Finset.univ.filter fun u : BitString (p.eval x.length) =>
        V (x, List.ofFn u) = true).card := Finset.card_pos.mpr ⟨w, hmem⟩
    have h0' : (Finset.univ.filter fun u : BitString (p.eval x.length) =>
        V (x, List.ofFn u) = true).card = 0 := by simpa [acceptCount] using h0
    omega

/-! ### Amplification for `i.o.BQP` -/

/-- Helper: elementary exponential bound `(1 - 1 / r) ^ (2 * r) ≤ 1 / 3` for `r ≥ 1`. -/
private theorem one_sub_inv_pow_two_mul_le_third (r : ℕ) (hr : 1 ≤ r) :
    (1 - (1 : ℝ) / r) ^ (2 * r) ≤ (1 : ℝ) / 3 := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : 1 - (1 : ℝ) / r ≤ Real.exp (-(1 / (r : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (r : ℝ)))
    linarith
  have hnn : 0 ≤ 1 - (1 : ℝ) / r := by
    rw [sub_nonneg, div_le_one hr_pos]
    exact_mod_cast hr
  calc (1 - (1 : ℝ) / r) ^ (2 * r)
      ≤ (Real.exp (-(1 / (r : ℝ)))) ^ (2 * r) := pow_le_pow_left₀ hnn h1 _
    _ = Real.exp (((2 * r : ℕ) : ℝ) * -(1 / (r : ℝ))) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-2) := by
        congr 1
        push_cast
        field_simp [hr_pos.ne']
    _ ≤ (1 : ℝ) / 3 := by
        rw [Real.exp_neg, inv_eq_one_div]
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2 : ℝ)
          linarith
        exact one_div_le_one_div_of_le (by norm_num) h3

/-- Helper: Bernoulli bound `(8 / 9 : ℝ) ^ (8 * (n + 2)) ≤ 1 / (4 * (n + 1))`. -/
private theorem eight_ninths_pow_le_inv_four_mul (n : ℕ) :
    ((8 : ℝ) / 9) ^ (8 * (n + 2)) ≤ 1 / (4 * ((n : ℝ) + 1)) := by
  have hbase : ((8 : ℝ) / 9) ^ 8 ≤ (1 : ℝ) / 2 := by norm_num
  have hpow : ((8 : ℝ) / 9) ^ (8 * (n + 2)) ≤ ((1 : ℝ) / 2) ^ (n + 2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hbase _
  have hnat : 4 * (n + 1) ≤ 2 ^ (n + 2) := by
    clear hpow
    induction n with
    | zero => norm_num
    | succ k ih =>
      calc 4 * (k + 1 + 1) = 4 * (k + 1) + 4 := by ring
        _ ≤ 2 ^ (k + 2) + 2 ^ (k + 2) := by
            have h4 : 4 ≤ 2 ^ (k + 2) := calc
              4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
            exact Nat.add_le_add ih h4
        _ = 2 ^ (k + 1 + 2) := by rw [pow_succ]; ring
  calc ((8 : ℝ) / 9) ^ (8 * (n + 2))
      ≤ ((1 : ℝ) / 2) ^ (n + 2) := hpow
    _ = 1 / ((2 ^ (n + 2) : ℕ) : ℝ) := by rw [one_div_pow]; push_cast; rfl
    _ ≤ 1 / (4 * ((n : ℝ) + 1)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast hnat

/-- One-sided `1 / poly` amplification into `ioBQP`: if a QPT algorithm accepts YES-instances with
probability at least `1 / (p(|x|) + 1)` and never accepts NO-instances on infinitely many input
lengths, then the promise problem belongs to `ioBQP`. -/
theorem ioBQP_of_one_sided_inv_poly {P : PromiseProblem (List Bool)}
    (Q : ClassicalQPT) (p : Polynomial ℕ)
    (hio : ∀ N : ℕ, ∃ n ≥ N,
      (∀ x ∈ P.yes, x.length = n → 1 / ((↑(p.eval n) : ℝ) + 1) ≤ Q.acceptProb x) ∧
      (∀ x ∈ P.no, x.length = n → Q.acceptProb x = 0)) :
    P ∈ ioBQP := by
  let k : ℕ → ℕ := fun n => 2 * (p.eval n + 1)
  have hk : ComputableInPolyTime k encUnary encUnary :=
    (ComputableInPolyTime.const 2).unary_mul'
      ((ComputableInPolyTime.unary_eval p).unary_add' (.const 1))
  have hany : ComputableInPolyTime (fun bits : List Bool => [bits.any id]) encBits encBits := by
    have h1 : ComputableInPolyTime (fun bits : List Bool => bits.any id) encBits encBool := by
      have hconv := (bits_encList_polyTime encBool).1
      have h2 := ComputableInPolyTime.anyWith (encIn := encBits) (encP := encUnit)
        (encA := encBool) (test := fun p : Unit × Bool => p.2)
        (ComputableInPolyTime.snd encUnit encBool) (.const ()) hconv
      exact h2
    have hs : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
    exact hs.comp h1
  let Qamp : ClassicalQPT := (Q.repeatBitCount k hk).postprocess (fun bits => [bits.any id]) hany
  refine ⟨Qamp, fun N => ?_⟩
  obtain ⟨n, hn, hyes, hno⟩ := hio N
  refine ⟨n, hn, ?_, ?_⟩
  · intro x hx hlen
    have hprob : Qamp.acceptProb x = 1 - (1 - Q.acceptProb x) ^ (k n) := by
      rw [ClassicalQPT.acceptProb_eq, ClassicalQPT.evalBit_eq]
      simp only [Qamp, ClassicalQPT.eval_postprocess, ClassicalQPT.eval_repeatBitCount,
        PMF.map_comp]
      rw [hlen]
      have hf : ((fun w : List Bool => w.headD false) ∘ (fun bits : List Bool => [bits.any id]) ∘
          List.ofFn) = fun v : Fin (k n) → Bool => decide (∃ i, v i = true) := by
        funext v
        dsimp only [Function.comp_apply, List.headD_cons]
        rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
        constructor
        · rintro ⟨b, hb, rfl⟩
          obtain ⟨i, hi⟩ := List.mem_ofFn.mp hb
          exact ⟨i, hi⟩
        · rintro ⟨i, hi⟩
          exact ⟨true, List.mem_ofFn.mpr ⟨i, hi⟩, rfl⟩
      rw [hf]
      have hcomp_true :
          ((PMF.iid (Q.evalBit x) (k n)).map (fun v => decide (∃ i, v i = true)) true).toReal =
          1 - ((PMF.iid (Q.evalBit x) (k n)).map
            (fun v => decide (∃ i, v i = true)) false).toReal := by
        have hsum := ((PMF.iid (Q.evalBit x) (k n)).map
          (fun v => decide (∃ i, v i = true))).tsum_coe
        rw [tsum_bool] at hsum
        have hreal := congrArg ENNReal.toReal hsum
        rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at hreal
        linarith
      rw [hcomp_true]
      congr 1
      have hfalse :
          ((PMF.iid (Q.evalBit x) (k n)).map (fun v => decide (∃ i, v i = true)) false) =
          PMF.iid (Q.evalBit x) (k n) (fun _ => false) := by
        rw [PMF.map_apply, tsum_eq_single (fun _ => false)]
        · simp
        · intro v hv
          rw [ite_eq_right]
          intro hdec
          apply hv
          funext i
          have hfalse_dec : decide (∃ j, v j = true) = false := hdec.symm
          have hnot : ¬ ∃ j, v j = true := of_decide_eq_false hfalse_dec
          exact Bool.eq_false_iff.mpr fun ht => hnot ⟨i, ht⟩
      rw [hfalse, PMF.iid_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.toReal_pow]
      have hqfalse : (Q.evalBit x false).toReal = 1 - Q.acceptProb x := by
        have hsum := (Q.evalBit x).tsum_coe
        rw [tsum_bool] at hsum
        have hreal := congrArg ENNReal.toReal hsum
        rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at hreal
        rw [ClassicalQPT.acceptProb_eq]
        linarith
      rw [hqfalse]
    rw [hprob]
    have hacc := hyes x hx hlen
    have h1 : (1 - Q.acceptProb x) ^ (k n) ≤ (1 - 1 / ((p.eval n + 1 : ℕ) : ℝ)) ^ (k n) := by
      refine pow_le_pow_left₀ (by linarith [Q.acceptProb_le_one x]) ?_ _
      push_cast
      linarith
    have h2 := one_sub_inv_pow_two_mul_le_third (p.eval n + 1) (by omega)
    have hkn : k n = 2 * (p.eval n + 1) := rfl
    rw [hkn] at h1 ⊢
    linarith
  · intro x hx hlen
    have hq0 : Q.evalBit x true = 0 := by
      have h0 := hno x hx hlen
      rw [ClassicalQPT.acceptProb_eq] at h0
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (PMF.apply_ne_top _ _)
    rw [ClassicalQPT.acceptProb_eq, ClassicalQPT.evalBit_eq]
    simp only [Qamp, ClassicalQPT.eval_postprocess, ClassicalQPT.eval_repeatBitCount, PMF.map_comp]
    rw [hlen]
    have hzero : ((PMF.iid (Q.evalBit x) (k n)).map
        ((fun w : List Bool => w.headD false) ∘ (fun bits : List Bool => [bits.any id]) ∘
          List.ofFn) true) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro v
      by_cases hv : ∃ i, v i = true
      · obtain ⟨i, hi⟩ := hv
        have hprod : PMF.iid (Q.evalBit x) (k n) v = 0 := by
          rw [PMF.iid_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, hq0])
        simp [hprod]
      · have hall : ∀ i, v i = false := fun i =>
          Bool.eq_false_iff.mpr fun ht => hv ⟨i, ht⟩
        have hfalse : (((fun w : List Bool => w.headD false) ∘
            (fun bits : List Bool => [bits.any id]) ∘ List.ofFn) v) = false := by
          dsimp only [Function.comp_apply, List.headD_cons]
          rw [Bool.eq_false_iff]
          intro htrue
          rw [List.any_eq_true] at htrue
          rcases htrue with ⟨b, hb, rfl⟩
          obtain ⟨i, hi⟩ := List.mem_ofFn.mp hb
          rw [hall i] at hi
          exact Bool.false_ne_true hi
        rw [hfalse]
        simp
    rw [hzero, ENNReal.toReal_zero]
    norm_num

/-- Two-sided majority amplification on any `ClassicalQPT` algorithm: repeating `16 * (n + 2)`
times and taking majority reduces error from `1/3` to at most `1 / (4 * (n + 1))`. -/
theorem amplify_two_sided_inv_linear (Q : ClassicalQPT) :
    ∃ Qamp : ClassicalQPT, ∀ x : List Bool,
      ((2 : ℝ) / 3 ≤ Q.acceptProb x →
        1 - 1 / (4 * ((x.length : ℝ) + 1)) ≤ Qamp.acceptProb x) ∧
      (Q.acceptProb x ≤ (1 : ℝ) / 3 →
        Qamp.acceptProb x ≤ 1 / (4 * ((x.length : ℝ) + 1))) := by
  let r : ℕ → ℕ := fun n => 8 * (n + 2)
  let k : ℕ → ℕ := fun n => 2 * r n
  have hr : ComputableInPolyTime r encUnary encUnary :=
    (ComputableInPolyTime.const 8).unary_mul'
      ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 2))
  have hk : ComputableInPolyTime k encUnary encUnary :=
    (ComputableInPolyTime.const 2).unary_mul' hr
  have hmaj : ComputableInPolyTime
      (fun p : List Bool × List Bool => [decide (r p.1.length ≤ p.2.count true)])
      (encPair encBits encBits) encBits := by
    have hcnt :
        ComputableInPolyTime (fun bits : List Bool => bits.count true) encBits encUnary := by
      have hconv := (bits_encList_polyTime encBool).1
      have hfold : ComputableInPolyTime
          (fun bits : List Bool => bits.foldl (fun acc b => acc + b.toNat) 0)
          encBits encUnary := by
        refine ComputableInPolyTime.foldl_of_bounded_growth
          (encA := encBool) (encL := encList encBool) (encB := encUnary)
          (list := fun bits : List Bool => bits) (init := fun _ => 0)
          (step := fun acc b => acc + b.toNat) hconv (.const 0)
          ((ComputableInPolyTime.fst encUnary encBool).unary_add'
            (ComputableInPolyTime.bool_toUnary.comp (ComputableInPolyTime.snd encUnary encBool)))
          (growth := 1)
          (fun acc b => by
            cases b <;> simp [encUnary_apply])
      have heq : (fun bits : List Bool => bits.count true) =
          (fun bits : List Bool => bits.foldl (fun acc b => acc + b.toNat) 0) := by
        funext bits
        have hgen (n : ℕ) : bits.foldl (fun acc b => acc + b.toNat) n = n + bits.count true := by
          induction bits generalizing n with
          | nil => simp
          | cons b tl ih =>
            simp only [List.foldl_cons, ih, List.count_cons]
            cases b <;> simp; omega
        simpa using (hgen 0).symm
      rw [heq]
      exact hfold
    have hr_in : ComputableInPolyTime (fun p : List Bool × List Bool => r p.1.length)
        (encPair encBits encBits) encUnary :=
      hr.comp (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encBits))
    have hcnt_in : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.count true)
        (encPair encBits encBits) encUnary :=
      hcnt.comp (ComputableInPolyTime.snd encBits encBits)
    have hle : ComputableInPolyTime
        (fun p : List Bool × List Bool => decide (r p.1.length ≤ p.2.count true))
        (encPair encBits encBits) encBool :=
      hr_in.unary_le' hcnt_in
    have hs : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
    exact hs.comp hle
  let Qamp : ClassicalQPT :=
    (Q.repeatBitCount k hk).postprocessWithInput
      (fun p => [decide (r p.1.length ≤ p.2.count true)]) hmaj
  refine ⟨Qamp, fun x => ?_⟩
  have hacc_eq :
      Qamp.acceptProb x =
      ((PMF.iid (Q.evalBit x) (2 * r x.length)).toOuterMeasure
        {v | r x.length ≤ (Finset.univ.filter fun i => v i = true).card}).toReal := by
    rw [ClassicalQPT.acceptProb_eq, ClassicalQPT.evalBit_eq]
    simp only [Qamp, ClassicalQPT.eval_postprocessWithInput, ClassicalQPT.eval_repeatBitCount,
      PMF.map_comp]
    have hcnt_ofFn : ∀ {m : ℕ} (v : Fin m → Bool),
        (List.ofFn v).count true = (Finset.univ.filter fun i => v i = true).card := by
      intro m
      induction m with
      | zero =>
        intro v
        simp
      | succ m ih =>
        intro v
        rw [List.ofFn_succ', List.concat_eq_append, List.count_append, ih (fun i => v i.castSucc)]
        have hcard :
            (Finset.univ.filter fun i : Fin (m + 1) => v i = true).card =
            (Finset.univ.filter fun i : Fin m => v i.castSucc = true).card +
              if v (Fin.last m) = true then 1 else 0 := by
          rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        rw [hcard]
        cases h : v (Fin.last m) <;> simp
    have hf : ((fun w : List Bool => w.headD false) ∘
        (fun bits : List Bool => [decide (r x.length ≤ bits.count true)]) ∘ List.ofFn) =
        fun v : Fin (2 * r x.length) → Bool =>
          decide (r x.length ≤ (Finset.univ.filter fun i => v i = true).card) := by
      funext v
      dsimp only [Function.comp_apply, List.headD_cons]
      rw [hcnt_ofFn]
    rw [hf, PMF.map_apply, PMF.toOuterMeasure_apply]
    congr 1
    refine tsum_congr fun v => ?_
    simp only [Set.indicator, Set.mem_ofPred_eq, true_eq_decide_iff]
    split_ifs <;> rfl
  constructor
  · intro hyes
    have hnot :
        ((Q.evalBit x).map (!·) true).toReal ≤ (1 : ℝ) / 3 := by
      have hmap : (Q.evalBit x).map (!·) true = Q.evalBit x false := by
        rw [PMF.map_apply, tsum_eq_single false]
        · simp
        · intro b hb; cases b <;> simp at hb ⊢
      rw [hmap]
      have hsum := (Q.evalBit x).tsum_coe
      rw [tsum_bool] at hsum
      have hreal := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ENNReal.toReal_one] at hreal
      rw [ClassicalQPT.acceptProb_eq] at hyes
      linarith
    have hbound := PMF.iid_card_ge_le hnot (by norm_num : (1 : ℝ) / 3 ≤ 1 / 2) (r x.length)
    have hcompl :
        1 - Qamp.acceptProb x ≤
        ((PMF.iid ((Q.evalBit x).map (!·)) (2 * r x.length)).toOuterMeasure
          {v | r x.length ≤ (Finset.univ.filter fun i => v i = true).card}).toReal := by
      let Sge : Finset (Fin (2 * r x.length) → Bool) :=
        Finset.univ.filter fun v => r x.length ≤ (Finset.univ.filter fun i => v i = true).card
      let Slt : Finset (Fin (2 * r x.length) → Bool) :=
        Finset.univ.filter fun v => (Finset.univ.filter fun i => v i = true).card < r x.length
      have hS (p : PMF (Fin (2 * r x.length) → Bool)) :
          (p.toOuterMeasure
            {v | r x.length ≤ (Finset.univ.filter fun i => v i = true).card}).toReal =
          ∑ v ∈ Sge, (p v).toReal := by
        have hset : ({v : Fin (2 * r x.length) → Bool |
              r x.length ≤ (Finset.univ.filter fun i => v i = true).card} : Set _) = ↑Sge := by
          ext v; simp [Sge]
        rw [hset, PMF.toOuterMeasure_apply_finset,
          ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
      rw [hacc_eq, PMF.iid_map, hS, hS]
      have htot : ∑ v : Fin (2 * r x.length) → Bool,
          (PMF.iid (Q.evalBit x) (2 * r x.length) v).toReal = 1 := by
        have h := (PMF.iid (Q.evalBit x) (2 * r x.length)).tsum_coe
        rw [tsum_fintype] at h
        have hr := congrArg ENNReal.toReal h
        rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at hr
        exact hr
      have h1 :
          1 - ∑ v ∈ Sge, (PMF.iid (Q.evalBit x) (2 * r x.length) v).toReal =
          ∑ v ∈ Slt, (PMF.iid (Q.evalBit x) (2 * r x.length) v).toReal := by
        have hdisj : Disjoint Sge Slt := by
          rw [Finset.disjoint_left]
          intro v h1 h2
          simp only [Sge, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          omega
        have hunion : Sge ∪ Slt = Finset.univ := by
          ext v
          simp only [Sge, Slt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          omega
        have hadd := Finset.sum_union hdisj (f := fun v =>
          (PMF.iid (Q.evalBit x) (2 * r x.length) v).toReal)
        rw [hunion, htot] at hadd
        linarith
      rw [h1]
      let boolNot : Bool ≃ Bool :=
        ⟨(!·), (!·), fun b => by cases b <;> rfl, fun b => by cases b <;> rfl⟩
      let negMap : (Fin (2 * r x.length) → Bool) ≃ (Fin (2 * r x.length) → Bool) :=
        Equiv.piCongrRight fun _ => boolNot
      rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp negMap]
      refine Finset.sum_le_sum fun v _ => ?_
      have hpmf : ((PMF.iid (Q.evalBit x) (2 * r x.length)).map (fun w i => !w i)) v =
          PMF.iid (Q.evalBit x) (2 * r x.length) (negMap v) := by
        rw [PMF.map_apply, tsum_eq_single (negMap v)]
        · have heq : v = fun i => !(negMap v i) := by
            funext i; simp [negMap, boolNot]
          rw [ite_eq_left heq]
        · intro u hu
          rw [ite_eq_right]
          intro heq
          apply hu
          funext i
          have := congrFun heq i
          simpa [negMap, boolNot] using congrArg (!·) this.symm
      rw [hpmf]
      by_cases hlt : (Finset.univ.filter fun i => negMap v i = true).card < r x.length
      · have hge : r x.length ≤ (Finset.univ.filter fun i => v i = true).card := by
          have htot' := Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (p := fun i : Fin (2 * r x.length) => v i = true)
          simp only [Finset.card_univ, Fintype.card_fin] at htot'
          have heqf : (Finset.univ.filter fun i => negMap v i = true) =
              Finset.univ.filter fun i => ¬ v i = true := by
            ext i; cases hvi : v i <;> simp [negMap, boolNot, hvi]
          rw [heqf] at hlt; omega
        · simp only [hlt, ↓reduceIte, hge]
          exact le_rfl
      · simp only [hlt, ↓reduceIte]
        split_ifs
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
    have hcalc : (4 * ((1 : ℝ) / 3) * (1 - 1 / 3)) ^ (r x.length) =
        ((8 : ℝ) / 9) ^ (8 * (x.length + 2)) := by
      norm_num [r]
    have h89 := eight_ninths_pow_le_inv_four_mul x.length
    linarith
  · intro hno
    rw [hacc_eq]
    rw [ClassicalQPT.acceptProb_eq] at hno
    have hbound := PMF.iid_card_ge_le (q := Q.evalBit x) (ε := (1 : ℝ) / 3) hno
      (by norm_num) (r x.length)
    have hcalc : (4 * ((1 : ℝ) / 3) * (1 - 1 / 3)) ^ (r x.length) =
        ((8 : ℝ) / 9) ^ (8 * (x.length + 2)) := by
      norm_num [r]
    have h89 := eight_ninths_pow_le_inv_four_mul x.length
    linarith

/-! ### Valiant–Vazirani Corollary -/

/-- Helper: bit-by-bit variable-assignment query tuple `(x, r, i)` encoded via `encPair`. -/
private def vvTuple (x r : List Bool) (i : ℕ) : List Bool :=
  encPair encBits (encPair encBits encUnary) (x, (r, i))

/-- Helper: pad `vvTuple x r i` to exact length `target` (when `2 * |vvTuple| + 1 ≤ target`). -/
private def padVVTuple (x r : List Bool) (i target : ℕ) : List Bool :=
  let c := vvTuple x r i
  encPair encBits encBits (c, List.replicate (target - (2 * c.length + 1)) false)

private theorem length_padVVTuple {x r : List Bool} {i target : ℕ}
    (ht : 2 * (vvTuple x r i).length + 1 ≤ target) :
    (padVVTuple x r i target).length = target := by
  simp only [padVVTuple, length_encPair, encBits, Function.Embedding.coe_refl, id_eq,
    List.length_replicate]
  omega

/-- Helper: Valiant–Vazirani reduction preserves unsatisfiability; contrapositively, any
satisfying assignment of `reduce (φ, r)` witnesses `φ ∈ SAT`. -/
private theorem sat_of_verifier_reduce {φ : CNF ℕ} {r w : List Bool}
    (h : SAT.verifier (ValiantVazirani.reduce (φ, r), w) = true) : φ ∈ SAT := by
  by_contra hnot
  have hun : ValiantVazirani.reduce (φ, r) ∈ UNSAT :=
    ValiantVazirani.reduce_mem_UNSAT hnot r
  exact hun ⟨SAT.assignment (ValiantVazirani.reduce (φ, r)) w, h⟩

/-- **Lemma `cor:VV`** (`preliminaries.tex:170-172`, via Valiant–Vazirani):
if `NP ⊈ i.o.BQP`, then `PromiseUP ⊈ i.o.BQP`. -/
theorem cor_VV :
    (¬ ∀ L ∈ Cslib.Complexity.NP encBits, PromiseProblem.ofSet L ∈ ioBQP) →
    ¬ (PromiseUP ⊆ ioBQP) := by
  classical
  intro hNP hUP
  apply hNP
  intro L hL
  obtain ⟨f, hf, hred⟩ := (polyTimeReducible_iff_manyOneReducibleBy.mp
    (CookLevin.SAT_npHard encBits L hL))
  -- Polynomial bound `M0 n ≥ (encCNF (f x)).length` for all `|x| = n`.
  have hlen_f : ComputableInPolyTime (fun x : List Bool => (encCNF (f x)).length)
      encBits encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.encoding_comp hf)
  obtain ⟨c0, d0, hc0⟩ := exists_poly_bound hlen_f
  let M0 : ℕ → ℕ := fun n => c0 * (n + 1) ^ d0
  have hM0_poly : ComputableInPolyTime M0 encUnary encUnary :=
    (ComputableInPolyTime.const c0).unary_mul'
      ((ComputableInPolyTime.unary_pow d0).comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1)))
  have hM0_mono : ∀ {a b}, a ≤ b → M0 a ≤ M0 b := fun h =>
    Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left (by omega) d0)
  have hM0_ge : ∀ x : List Bool, (encCNF (f x)).length ≤ M0 x.length := fun x => hc0 x
  let rbits : ℕ → ℕ := fun n => (M0 n + 2) ^ 2
  have hrbits_poly : ComputableInPolyTime rbits encUnary encUnary :=
    (ComputableInPolyTime.unary_pow 2).comp (hM0_poly.unary_add' (.const 2))
  have hrbits_mono : ∀ {a b}, a ≤ b → rbits a ≤ rbits b := fun h =>
    Nat.pow_le_pow_left (by have := hM0_mono h; omega) 2
  have hrbits_ge : ∀ x : List Bool, ValiantVazirani.randomBits (f x) ≤ rbits x.length := fun x =>
    le_trans (ValiantVazirani.randomBits_le (f x))
      (Nat.pow_le_pow_left (by have := SAT.length_vars_le (f x); have := hM0_ge x; omega) 2)
  -- Polynomial bound `Vbound n ≥ (ValiantVazirani.reduce (f x, r)).vars.length` for
  -- `|x| ≤ n`, `|r| ≤ rbits n`.
  have hred_poly : ComputableInPolyTime
      (fun p : List Bool × List Bool => (ValiantVazirani.reduce (f p.1, p.2)).vars.length)
      (encPair encBits encBits) encUnary :=
    SAT.computableInPolyTime_vars_length
      (ValiantVazirani.computableInPolyTime_reduce.comp
        ((hf.comp (ComputableInPolyTime.fst encBits encBits)).prod
          (ComputableInPolyTime.snd encBits encBits)))
  obtain ⟨cv, dv, hcv⟩ := exists_poly_bound hred_poly
  let Vbound : ℕ → ℕ := fun n => cv * (2 * n + 1 + rbits n + 1) ^ dv
  have hVbound_poly : ComputableInPolyTime Vbound encUnary encUnary :=
    (ComputableInPolyTime.const cv).unary_mul'
      ((ComputableInPolyTime.unary_pow dv).comp
        (((((ComputableInPolyTime.const 2).unary_mul'
          (ComputableInPolyTime.id' (encIn := encUnary))).unary_add' (.const 1)).unary_add'
            hrbits_poly).unary_add' (.const 1)))
  have hVbound_mono : ∀ {a b}, a ≤ b → Vbound a ≤ Vbound b := fun h =>
    Nat.mul_le_mul_left cv (Nat.pow_le_pow_left (by have := hrbits_mono h; omega) dv)
  have hVbound_ge : ∀ (x r : List Bool), r.length = rbits x.length →
      (ValiantVazirani.reduce (f x, r)).vars.length ≤ Vbound x.length := by
    intro x r hr
    have hle := hcv (x, r)
    rw [length_encPair] at hle
    simpa [encBits, Vbound, hr] using hle
  -- Strictly increasing polynomial base length `L0 n`.
  let L0 : ℕ → ℕ := fun n => 2 * (2 * n + 1 + (2 * rbits n + 1 + Vbound n)) + 2 + n
  have hL0_poly : ComputableInPolyTime L0 encUnary encUnary := by
    have hid := ComputableInPolyTime.id' (encIn := encUnary)
    have hinner :=
      (((ComputableInPolyTime.const 2).unary_mul' hid).unary_add' (.const 1)).unary_add'
        ((((ComputableInPolyTime.const 2).unary_mul' hrbits_poly).unary_add' (.const 1)).unary_add'
          hVbound_poly)
    exact (((ComputableInPolyTime.const 2).unary_mul' hinner).unary_add' (.const 2)).unary_add' hid
  have hL0_strictMono : ∀ n, L0 n < L0 (n + 1) := by
    intro n
    have h1 := hrbits_mono (Nat.le_add_right n 1)
    have h2 := hVbound_mono (Nat.le_add_right n 1)
    simp only [L0]; omega
  -- Define the padded unique-SAT bit-query promise problem `P_bit ∈ PromiseUP`.
  let φOf (x r : List Bool) : CNF ℕ := ValiantVazirani.reduce (f x, r)
  let P_bit : PromiseProblem (List Bool) :=
    { yes := { y | ∃ (x r pad : List Bool) (i : ℕ) (hi : i < (φOf x r).vars.length),
        y = encPair encBits encBits (vvTuple x r i, pad) ∧
        r.length = rbits x.length ∧
        φOf x r ∈ USAT ∧
        ∃ σ : ℕ → Bool, (φOf x r).eval σ = true ∧ σ ((φOf x r).vars[i]'hi) = true }
      no := { y | ∃ (x r pad : List Bool) (i : ℕ) (hi : i < (φOf x r).vars.length),
        y = encPair encBits encBits (vvTuple x r i, pad) ∧
        r.length = rbits x.length ∧
        (φOf x r ∈ UNSAT ∨
          (φOf x r ∈ USAT ∧
            ∀ σ : ℕ → Bool, (φOf x r).eval σ = true → σ ((φOf x r).vars[i]'hi) = false)) }
      disjoint := by
        rw [Set.disjoint_left]
        rintro y ⟨x₁, r₁, pad₁, i₁, hi₁, hy₁, _, hus₁, σ₁, hσ₁, ht₁⟩
          ⟨x₂, r₂, pad₂, i₂, hi₂, hy₂, _, hcase⟩
        have hpair := (encPair encBits encBits).injective (hy₁.symm.trans hy₂)
        rcases Prod.mk.inj hpair with ⟨hp1, _⟩
        have htup := (encPair encBits (encPair encBits encUnary)).injective hp1
        rcases Prod.mk.inj htup with ⟨rfl, ht2⟩
        rcases Prod.mk.inj ht2 with ⟨rfl, rfl⟩
        rcases hcase with hun | ⟨_, hfalse⟩
        · exact hun ⟨σ₁, hσ₁⟩
        · have hf := hfalse σ₁ hσ₁
          rw [ht₁] at hf
          exact Bool.noConfusion hf }
  -- Prove `P_bit ∈ PromiseUP` with polynomial witness length `m_bit`.
  have hP_UP : P_bit ∈ PromiseUP := by
    -- Extract polynomial `m_bit` upper bounding `Vbound n`.
    let m_bit : Polynomial ℕ :=
      Polynomial.C cv * (Polynomial.C 2 * Polynomial.X + Polynomial.C 1 +
        (Polynomial.C c0 * (Polynomial.X + Polynomial.C 1) ^ d0 + Polynomial.C 2) ^ 2 +
        Polynomial.C 1) ^ dv
    have hm_bit_eval : ∀ n, m_bit.eval n = Vbound n := by
      intro n
      simp [m_bit, Vbound, rbits, M0]
    let M_bit : List Bool × List Bool → Bool := fun p =>
      let y := p.1
      let w := p.2
      let c := unframe y
      let x := unframe c
      let ri := dropFrame c
      let r := unframe ri
      let i := (dropFrame ri).length
      let φ := φOf x r
      SAT.verifier (φ, w) &&
        ((φ.vars.zipIdx).all fun q => w.getD q.2 false == SAT.assignment φ w q.1) &&
        (w.drop φ.vars.length).all (fun b => !b) &&
        w.getD i false
    have hM_poly : ComputableInPolyTime M_bit (encPair encBits encBits) encBool := by
      have hy : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
          (encPair encBits encBits) encBits := ComputableInPolyTime.fst encBits encBits
      have hw : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
          (encPair encBits encBits) encBits := ComputableInPolyTime.snd encBits encBits
      have hc : ComputableInPolyTime (fun p : List Bool × List Bool => unframe p.1)
          (encPair encBits encBits) encBits := ComputableInPolyTime.unframe.comp hy
      have hx : ComputableInPolyTime (fun p : List Bool × List Bool => unframe (unframe p.1))
          (encPair encBits encBits) encBits := ComputableInPolyTime.unframe.comp hc
      have hri : ComputableInPolyTime (fun p : List Bool × List Bool => dropFrame (unframe p.1))
          (encPair encBits encBits) encBits := ComputableInPolyTime.dropFrame.comp hc
      have hr : ComputableInPolyTime
          (fun p : List Bool × List Bool => unframe (dropFrame (unframe p.1)))
          (encPair encBits encBits) encBits := ComputableInPolyTime.unframe.comp hri
      have hi : ComputableInPolyTime
          (fun p : List Bool × List Bool => (dropFrame (dropFrame (unframe p.1))).length)
          (encPair encBits encBits) encUnary :=
        ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.dropFrame.comp hri)
      have hφ : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            φOf (unframe (unframe p.1)) (unframe (dropFrame (unframe p.1))))
          (encPair encBits encBits) encCNF :=
        ValiantVazirani.computableInPolyTime_reduce.comp ((hf.comp hx).prod hr)
      have h1 : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            SAT.verifier (φOf (unframe (unframe p.1)) (unframe (dropFrame (unframe p.1))), p.2))
          (encPair encBits encBits) encBool :=
        SAT.computableInPolyTime_verifier.comp (hφ.prod hw)
      have hvars : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            (φOf (unframe (unframe p.1)) (unframe (dropFrame (unframe p.1)))).vars.zipIdx)
          (encPair encBits encBits) (encList (encPair encNat encUnary)) :=
        (ComputableInPolyTime.zipIdx encNat).comp (SAT.computableInPolyTime_vars.comp hφ)
      have hcheck_elem : ComputableInPolyTime
          (fun q : (CNF ℕ × List Bool) × (ℕ × ℕ) =>
            q.1.2.getD q.2.2 false == SAT.assignment q.1.1 q.1.2 q.2.1)
          (encPair (encPair encCNF encBits) (encPair encNat encUnary)) encBool := by
        have hget : ComputableInPolyTime
            (fun q : (CNF ℕ × List Bool) × (ℕ × ℕ) => q.1.2.getD q.2.2 false)
            (encPair (encPair encCNF encBits) (encPair encNat encUnary)) encBool :=
          ComputableInPolyTime.bitsGetDWithInput
            ((ComputableInPolyTime.snd encCNF encBits).comp (ComputableInPolyTime.fst _ _))
            ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _)) false
        have hass : ComputableInPolyTime
            (fun q : (CNF ℕ × List Bool) × (ℕ × ℕ) => SAT.assignment q.1.1 q.1.2 q.2.1)
            (encPair (encPair encCNF encBits) (encPair encNat encUnary)) encBool :=
          SAT.computableInPolyTime_assignment.comp
            ((ComputableInPolyTime.fst _ _).prod
              ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd _ _)))
        exact ComputableInPolyTime.beq hget hass
      have h2 : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            ((φOf (unframe (unframe p.1)) (unframe (dropFrame (unframe p.1)))).vars.zipIdx).all
              fun q => p.2.getD q.2 false ==
                SAT.assignment
                  (φOf (unframe (unframe p.1)) (unframe (dropFrame (unframe p.1)))) p.2 q.1)
          (encPair encBits encBits) encBool :=
        ComputableInPolyTime.allWith hcheck_elem (hφ.prod hw) hvars
      have hdrop : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            p.2.drop (φOf (unframe (unframe p.1)) (unframe (dropFrame (unframe p.1)))).vars.length)
          (encPair encBits encBits) encBits :=
        ComputableInPolyTime.bitsDropWithInput hw (SAT.computableInPolyTime_vars_length hφ)
      have h3 : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            (p.2.drop (φOf (unframe (unframe p.1))
              (unframe (dropFrame (unframe p.1)))).vars.length).all fun b => !b)
          (encPair encBits encBits) encBool := by
        have hnot : ComputableInPolyTime (fun q : Unit × Bool => !q.2)
            (encPair encUnit encBool) encBool :=
          ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd encUnit encBool)
        exact ComputableInPolyTime.allWith hnot (.const ())
          ((bits_encList_polyTime encBool).1.comp hdrop)
      have h4 : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            p.2.getD (dropFrame (dropFrame (unframe p.1))).length false)
          (encPair encBits encBits) encBool :=
        ComputableInPolyTime.bitsGetDWithInput hw hi false
      exact ((h1.bool_and' h2).bool_and' h3).bool_and' h4
    refine ⟨m_bit, M_bit, hM_poly, ?_, ?_⟩
    · intro y hy
      rcases hy with ⟨x, r, pad, i, hi, hy_eq, hrlen, hus, σ, hσ, hσi⟩
      have hdec_c : unframe y = vvTuple x r i := by
        rw [hy_eq]; exact unframe_encPair_encBits encBits _ _
      have hdec_x : unframe (unframe y) = x := by
        rw [hdec_c, vvTuple, unframe_encPair_encBits]
      have hdec_r : unframe (dropFrame (unframe y)) = r := by
        rw [hdec_c, vvTuple, dropFrame_encPair, unframe_encPair_encBits]
      have hdec_i : (dropFrame (dropFrame (unframe y))).length = i := by
        rw [hdec_c, vvTuple, dropFrame_encPair, dropFrame_encPair, encUnary_apply,
          List.length_replicate]
      have hx_le_y : x.length ≤ y.length := by
        have h1 : x.length ≤ (vvTuple x r i).length := by
          simp only [vvTuple, length_encPair, encBits, Function.Embedding.coe_refl, id_eq]
          omega
        have h2 : (vvTuple x r i).length ≤ y.length := by
          simp only [hy_eq, length_encPair, encBits, Function.Embedding.coe_refl, id_eq]
          omega
        exact le_trans h1 h2
      have hvars_le : (φOf x r).vars.length ≤ m_bit.eval y.length := by
        rw [hm_bit_eval]
        exact le_trans (hVbound_ge x r hrlen) (hVbound_mono hx_le_y)
      let w0 : BitString (m_bit.eval y.length) := fun j =>
        if hj : j.val < (φOf x r).vars.length then σ ((φOf x r).vars[j.val]'hj) else false
      have hw0_eq : List.ofFn w0 =
          (φOf x r).vars.map σ ++ List.replicate (m_bit.eval y.length - (φOf x r).vars.length)
            false := by
        refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
        simp only [List.getElem_ofFn, w0]
        by_cases hj : j < (φOf x r).vars.length
        · rw [dite_eq_left hj, List.getElem_append_left (by simpa using hj), List.getElem_map]
        · rw [dite_eq_right hj, List.getElem_append_right (by simpa using Nat.le_of_not_lt hj)]
          simp
      refine ⟨w0, ?_, ?_⟩
      · simp only [M_bit, hdec_x, hdec_r, hdec_i, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
          Bool.not_eq_true']
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rw [hw0_eq]
          exact (CNF.eval_congr fun _ hv => SAT.assignment_vars_map_append _ σ _ hv).trans hσ
        · intro q hq
          obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.mp hq
          rw [List.length_zipIdx] at hj
          rw [List.getElem_zipIdx] at hqj
          have hq1 : q.1 = (φOf x r).vars[j]'hj := by
            simpa using congrArg Prod.fst hqj.symm
          have hq2 : q.2 = j := by
            simpa using congrArg Prod.snd hqj.symm
          rw [hq1, hq2, hw0_eq, SAT.assignment_vars_map_append _ σ _ (List.getElem_mem hj)]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj),
            List.getElem?_map, List.getElem?_eq_getElem hj]
          simp
        · intro b hb
          rw [hw0_eq, List.drop_left' (by simp)] at hb
          exact List.eq_of_mem_replicate hb
        · rw [hw0_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi),
            List.getElem?_map, List.getElem?_eq_getElem hi]
          simp [hσi]
      · intro w hw
        simp only [M_bit, hdec_x, hdec_r, hdec_i, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
          Bool.not_eq_true'] at hw
        obtain ⟨⟨⟨hsat, hcons⟩, hdrop⟩, _⟩ := hw
        have huniq := (mem_USAT.mp hus)
        obtain ⟨σu, hσu, hσu_uniq⟩ := huniq
        have hσ_eq : ∀ v ∈ (φOf x r).vars, σ v = σu v := hσu_uniq σ hσ
        have hass_eq : ∀ v ∈ (φOf x r).vars, SAT.assignment (φOf x r) (List.ofFn w) v = σu v :=
          hσu_uniq _ hsat
        funext j
        simp only [w0]
        by_cases hj : j.val < (φOf x r).vars.length
        · rw [dite_eq_left hj]
          have hmem : ((φOf x r).vars[j.val]'hj, j.val) ∈ (φOf x r).vars.zipIdx := by
            rw [List.mem_iff_getElem]
            exact ⟨j.val, by rw [List.length_zipIdx]; exact hj, by simp [List.getElem_zipIdx]⟩
          have hcj := hcons _ hmem
          have hget : (List.ofFn w).getD j.val false = w j := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
            simp [j.isLt]
          rw [hget] at hcj
          rw [hcj, hass_eq _ (List.getElem_mem hj), hσ_eq _ (List.getElem_mem hj)]
        · rw [dite_eq_right hj]
          have hmem : w j ∈ (List.ofFn w).drop (φOf x r).vars.length := by
            rw [List.mem_iff_getElem]
            refine ⟨j.val - (φOf x r).vars.length, by simp; omega, ?_⟩
            rw [List.getElem_drop, List.getElem_ofFn]
            exact congrArg w (Fin.ext (by dsimp only; omega))
          exact hdrop _ hmem
    · intro y hy w
      rcases hy with ⟨x, r, pad, i, hi, hy_eq, _, hcase⟩
      have hdec_c : unframe y = vvTuple x r i := by
        rw [hy_eq]; exact unframe_encPair_encBits encBits _ _
      have hdec_x : unframe (unframe y) = x := by
        rw [hdec_c, vvTuple, unframe_encPair_encBits]
      have hdec_r : unframe (dropFrame (unframe y)) = r := by
        rw [hdec_c, vvTuple, dropFrame_encPair, unframe_encPair_encBits]
      have hdec_i : (dropFrame (dropFrame (unframe y))).length = i := by
        rw [hdec_c, vvTuple, dropFrame_encPair, dropFrame_encPair, encUnary_apply,
          List.length_replicate]
      rw [Bool.eq_false_iff]
      intro htrue
      simp only [M_bit, hdec_x, hdec_r, hdec_i, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        Bool.not_eq_true'] at htrue
      obtain ⟨⟨⟨hsat, hcons⟩, _⟩, hwi⟩ := htrue
      rcases hcase with hun | ⟨_, hfalse⟩
      · exact hun ⟨SAT.assignment (φOf x r) (List.ofFn w), hsat⟩
      · have hmem : ((φOf x r).vars[i]'hi, i) ∈ (φOf x r).vars.zipIdx := by
          rw [List.mem_iff_getElem]
          exact ⟨i, by rw [List.length_zipIdx]; exact hi, by simp [List.getElem_zipIdx]⟩
        have hci := hcons _ hmem
        have hf := hfalse (SAT.assignment (φOf x r) (List.ofFn w)) hsat
        rw [hwi, hf] at hci
        exact Bool.noConfusion hci
  -- Obtain a QPT solver `Q` for `P_bit` on infinitely many lengths, and amplify it to `Qstar`.
  obtain ⟨Q, hQ⟩ := hUP hP_UP
  obtain ⟨Qstar, hQstar⟩ := amplify_two_sided_inv_linear Q
  -- Polynomial upper bound `Wmax n` on `Qstar.width m` for all `m ≤ L0 (n + 1)`.
  obtain ⟨cq, dq, hcq⟩ := exists_poly_bound Qstar.polyTime_width
  let Wmax : ℕ → ℕ := fun n => cq * (L0 (n + 1) + 1) ^ dq
  have hWmax_poly : ComputableInPolyTime Wmax encUnary encUnary :=
    (ComputableInPolyTime.const cq).unary_mul'
      ((ComputableInPolyTime.unary_pow dq).comp
        ((hL0_poly.comp ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add'
          (.const 1))).unary_add' (.const 1)))
  have hWmax_ge : ∀ n m, m ≤ L0 (n + 1) → Qstar.width m ≤ Wmax n := fun n m hm => by
    have h := hcq m
    rw [encUnary_apply, List.length_replicate] at h
    exact le_trans h (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq))
  -- Construct one-shot QPT solver `A0` for `L`.
  let sampleParams (x : List Bool) : ProbComp (ℕ × List Bool) := do
    let off ← ProbComp.sampleBoundedIndex (L0 (x.length + 1) - L0 x.length)
    let r ← encBitString (rbits x.length) <$> ProbComp.uniform (BitString (rbits x.length))
    return (off, r)
  have hsampleParams : IsPPTOn encBits (encPair encUnary encBits) sampleParams := by
    have h1 : IsPPTOn encBits encUnary
        (fun x : List Bool => ProbComp.sampleBoundedIndex (L0 (x.length + 1) - L0 x.length)) :=
      isPPTOn_sampleBoundedIndex
        ((hL0_poly.comp (ComputableInPolyTime.length_bits.unary_add' (.const 1))).unary_sub'
          (hL0_poly.comp ComputableInPolyTime.length_bits))
    have h2 : IsPPTOn (encPair encBits encUnary) encBits
        (fun p : List Bool × ℕ =>
          encBitString (rbits p.1.length) <$> ProbComp.uniform (BitString (rbits p.1.length))) :=
      ComputableInPolyTime.uniformBitString
        (hrbits_poly.comp (ComputableInPolyTime.length_bits.comp
          (ComputableInPolyTime.fst encBits encUnary)))
    exact h1.bind_with (h2.map_with (f := fun p r => (p.2, r))
      (((ComputableInPolyTime.snd encBits encUnary).comp
        (ComputableInPolyTime.fst (encPair encBits encUnary) encBits)).prod
          (ComputableInPolyTime.snd (encPair encBits encUnary) encBits)))
  let A0 : ClassicalQPT :=
    { width := fun n => Wmax n
      program := fun x => do
        let pr ← ProbOracleComp.sample (sampleParams x)
        (fun w => [SAT.verifier (φOf x pr.2, w)]) <$>
          OracleComp.iterate (φOf x pr.2).vars.length
            (fun acc =>
              let y := padVVTuple x pr.2 acc.length (L0 x.length + pr.1)
              shiftProgram 0 (Qstar.width y.length) (Qstar.program y) >>= fun out =>
                (fun _ => acc ++ [out.headD false]) <$> resetRange 0 (Wmax x.length))
            []
      polyTime_width := hWmax_poly
      oraclePPT := by
        have hs : IsOraclePPTOn (Operation := DeviceOp) encBits (encPair encUnary encBits)
            (fun x => ProbOracleComp.sample (sampleParams x)) :=
          hsampleParams.isOraclePPTOn
        have hpad_poly : ComputableInPolyTime
            (fun p : (List Bool × (ℕ × List Bool)) × List Bool =>
              padVVTuple p.1.1 p.1.2.2 p.2.length (L0 p.1.1.length + p.1.2.1))
            (encPair (encPair encBits (encPair encUnary encBits)) encBits) encBits := by
          have hp1 := ComputableInPolyTime.fst (encPair encBits (encPair encUnary encBits)) encBits
          have hx := (ComputableInPolyTime.fst encBits (encPair encUnary encBits)).comp hp1
          have hpair := (ComputableInPolyTime.snd encBits (encPair encUnary encBits)).comp hp1
          have hoff := (ComputableInPolyTime.fst encUnary encBits).comp hpair
          have hr := (ComputableInPolyTime.snd encUnary encBits).comp hpair
          have hacc := ComputableInPolyTime.snd (encPair encBits (encPair encUnary encBits)) encBits
          have hi := ComputableInPolyTime.length_bits.comp hacc
          have htarget := (hL0_poly.comp (ComputableInPolyTime.length_bits.comp hx)).unary_add' hoff
          have hc : ComputableInPolyTime
              (fun p : (List Bool × (ℕ × List Bool)) × List Bool =>
                vvTuple p.1.1 p.1.2.2 p.2.length)
              (encPair (encPair encBits (encPair encUnary encBits)) encBits) encBits :=
            ComputableInPolyTime.encoding_comp (hx.prod (hr.prod hi))
          have hpadlen := htarget.unary_sub'
            (((ComputableInPolyTime.const 2).unary_mul'
              (ComputableInPolyTime.length_bits.comp hc)).unary_add' (.const 1))
          have hrep : ComputableInPolyTime
              (fun p : (List Bool × (ℕ × List Bool)) × List Bool =>
                List.replicate
                  ((L0 p.1.1.length + p.1.2.1) -
                    (2 * (vvTuple p.1.1 p.1.2.2 p.2.length).length + 1))
                  false)
              (encPair (encPair encBits (encPair encUnary encBits)) encBits) encBits :=
            (bits_encList_polyTime encBool).2.comp
              (ComputableInPolyTime.replicate hpadlen (.const false))
          exact ComputableInPolyTime.encoding_comp (hc.prod hrep)
        have hqstep : IsOraclePPTOn (Operation := DeviceOp)
            (encPair (encPair encBits (encPair encUnary encBits)) encBits) encBits
            (fun p =>
              let y := padVVTuple p.1.1 p.1.2.2 p.2.length (L0 p.1.1.length + p.1.2.1)
              shiftProgram 0 (Qstar.width y.length) (Qstar.program y)) :=
          isOraclePPTOn_shiftProgram Qstar.oraclePPT hpad_poly (.const 0)
            (Qstar.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hpad_poly))
        have hrstep : IsOraclePPTOn (Operation := DeviceOp)
            (encPair (encPair (encPair encBits (encPair encUnary encBits)) encBits) encBits)
            encUnit
            (fun p => resetRange 0 (Wmax p.1.1.1.length)) :=
          isOraclePPTOn_resetRange (.const 0)
            (hWmax_poly.comp (ComputableInPolyTime.length_bits.comp
              ((ComputableInPolyTime.fst encBits (encPair encUnary encBits)).comp
                ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))))
        have happ : ComputableInPolyTime
            (fun p : (((List Bool × (ℕ × List Bool)) × List Bool) × List Bool) × Unit =>
              p.1.1.2 ++ [p.1.2.headD false])
            (encPair (encPair (encPair (encPair encBits (encPair encUnary encBits)) encBits)
              encBits) encUnit) encBits := by
          let E0 := encPair encBits (encPair encUnary encBits)
          let E1 := encPair E0 encBits
          let E2 := encPair E1 encBits
          have hacc := (ComputableInPolyTime.snd E0 encBits).comp
            ((ComputableInPolyTime.fst E1 encBits).comp (ComputableInPolyTime.fst E2 encUnit))
          have hout := (ComputableInPolyTime.snd E1 encBits).comp
            (ComputableInPolyTime.fst E2 encUnit)
          have hhd : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
            ComputableInPolyTime.headD false
          have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
          exact ComputableInPolyTime.bitsAppend hacc ((hsing.comp hhd).comp hout)
        have hstep : IsOraclePPTOn (Operation := DeviceOp)
            (encPair (encPair encBits (encPair encUnary encBits)) encBits) encBits
            (fun p =>
              let y := padVVTuple p.1.1 p.1.2.2 p.2.length (L0 p.1.1.length + p.1.2.1)
              shiftProgram 0 (Qstar.width y.length) (Qstar.program y) >>= fun out =>
                (fun _ => p.2 ++ [out.headD false]) <$> resetRange 0 (Wmax p.1.1.length)) :=
          hqstep.bind_with (hrstep.map_with happ)
        have hφ_in : ComputableInPolyTime (fun p : List Bool × (ℕ × List Bool) => φOf p.1 p.2.2)
            (encPair encBits (encPair encUnary encBits)) encCNF :=
          ValiantVazirani.computableInPolyTime_reduce.comp
            ((hf.comp (ComputableInPolyTime.fst _ _)).prod
              ((ComputableInPolyTime.snd encUnary encBits).comp
                (ComputableInPolyTime.snd _ _)))
        have hiter : IsOraclePPTOn (Operation := DeviceOp)
            (encPair encBits (encPair encUnary encBits)) encBits
            (fun p =>
              OracleComp.iterate (φOf p.1 p.2.2).vars.length
                (fun acc =>
                  let y := padVVTuple p.1 p.2.2 acc.length (L0 p.1.length + p.2.1)
                  shiftProgram 0 (Qstar.width y.length) (Qstar.program y) >>= fun out =>
                    (fun _ => acc ++ [out.headD false]) <$> resetRange 0 (Wmax p.1.length))
                []) :=
          IsOraclePPTOn.iterateWith_of_bounded_growth
            (Operation := DeviceOp) (input := encPair encBits (encPair encUnary encBits))
            (stateEncoding := encBits)
            (count := fun p => (φOf p.1 p.2.2).vars.length) (initial := fun _ => [])
            (step := fun p acc =>
              let y := padVVTuple p.1 p.2.2 acc.length (L0 p.1.length + p.2.1)
              shiftProgram 0 (Qstar.width y.length) (Qstar.program y) >>= fun out =>
                (fun _ => acc ++ [out.headD false]) <$> resetRange 0 (Wmax p.1.length))
            (SAT.computableInPolyTime_vars_length hφ_in) (.const []) hstep
            (growth := fun _ => 1) (PolyBounded.const 1)
            (fun _ _ _ hnext => by
              obtain ⟨_, _, h1⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
              obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h1
              simp [encBits])
        have hver : ComputableInPolyTime
            (fun p : (List Bool × (ℕ × List Bool)) × List Bool =>
              [SAT.verifier (φOf p.1.1 p.1.2.2, p.2)])
            (encPair (encPair encBits (encPair encUnary encBits)) encBits) encBits := by
          have hs : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
          exact hs.comp (SAT.computableInPolyTime_verifier.comp
            ((hφ_in.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
        exact hs.bind_with (hiter.map_with hver) }
  -- Polynomial `p_tot` lower-bounding one-shot acceptance probability on good input lengths.
  let p_tot : Polynomial ℕ :=
    Polynomial.C 128 *
      (Polynomial.C 2 * (Polynomial.C 2 * (Polynomial.X + Polynomial.C 1) + Polynomial.C 1 +
        (Polynomial.C 2 * (Polynomial.C c0 * (Polynomial.X + Polynomial.C 2) ^ d0 +
          Polynomial.C 2) ^ 2 + Polynomial.C 1 +
          Polynomial.C cv * (Polynomial.C 2 * (Polynomial.X + Polynomial.C 1) + Polynomial.C 1 +
            (Polynomial.C c0 * (Polynomial.X + Polynomial.C 2) ^ d0 + Polynomial.C 2) ^ 2 +
            Polynomial.C 1) ^ dv)) + Polynomial.C 2 + (Polynomial.X + Polynomial.C 1)) *
      (Polynomial.C c0 * (Polynomial.X + Polynomial.C 1) ^ d0 + Polynomial.C 3)
  have hp_tot_ge (n : ℕ) :
      128 * (L0 (n + 1) - L0 n) * (M0 n + 3) ≤ p_tot.eval n + 1 := by
    have hL : L0 (n + 1) - L0 n ≤ L0 (n + 1) := Nat.sub_le _ _
    have heval : p_tot.eval n = 128 * L0 (n + 1) * (M0 n + 3) := by
      simp [p_tot, L0, rbits, Vbound, M0, Nat.add_assoc]
    rw [heval]
    have h1 := Nat.mul_le_mul_left 128 hL
    have h2 := Nat.mul_le_mul_right (M0 n + 3) h1
    omega
  refine ioBQP_of_one_sided_inv_poly A0 p_tot fun N => ?_
  -- Find a good length `lamStar ≥ L0 N` where `Q` (hence `Qstar`) succeeds on `P_bit`.
  obtain ⟨lamStar, hlamN, hQyes, hQno⟩ := hQ (L0 N)
  have hL0_mono : Monotone L0 := (strictMono_nat_of_lt_succ hL0_strictMono).monotone
  -- Find the unique `n ≥ N` with `L0 n ≤ lamStar < L0 (n + 1)`.
  have hex_n : ∃ n, N ≤ n ∧ L0 n ≤ lamStar ∧ lamStar < L0 (n + 1) := by
    have hlt_top : ∃ k, lamStar < L0 k := by
      refine ⟨lamStar + 1, ?_⟩
      simp only [L0]; omega
    let k := Nat.find hlt_top
    have hk_gt : lamStar < L0 k := Nat.find_spec hlt_top
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_gt
      have h0N : L0 0 ≤ L0 N := hL0_mono (Nat.zero_le N)
      omega
    refine ⟨k - 1, ?_, ?_, ?_⟩
    · by_contra hlt
      have hk_le : k ≤ N := by omega
      have hmono : L0 k ≤ L0 N := hL0_mono hk_le
      omega
    · have hnot := Nat.find_min hlt_top (show k - 1 < k by omega)
      omega
    · simpa [Nat.sub_add_cancel hk_pos] using hk_gt
  obtain ⟨n, hnN, hL_le, hL_lt⟩ := hex_n
  refine ⟨n, hnN, ?_, ?_⟩
  · -- Completeness on `x ∈ L` with `x.length = n`.
    intro x hx hxlen
    have hfx : f x ∈ SAT := (hred x).mp hx
    set bound := L0 (n + 1) - L0 n
    have hbound_pos : 0 < bound := by
      have := hL0_strictMono n; omega
    set offStar := lamStar - L0 n
    have hoffStar_lt : offStar < bound := by omega
    -- Compute the inner `OracleComp.iterate` distribution for any fixed `(offStar, r)` with
    -- `φOf x r ∈ USAT` (so every query `padVVTuple x r i lamStar` has exact length `lamStar`).
    have hiter_prob (r : List Bool) (hrlen : r.length = rbits n) (hus : φOf x r ∈ USAT) :
        (3 : ℝ) / 4 ≤
        ((ProbOracleComp.runWith (qHandler (Wmax n))
          (OracleComp.iterate (φOf x r).vars.length
            (fun acc =>
              let y := padVVTuple x r acc.length lamStar
              shiftProgram 0 (Qstar.width y.length) (Qstar.program y) >>= fun out =>
                (fun _ => acc ++ [out.headD false]) <$> resetRange 0 (Wmax n))
            [])
          (zeroDevice (Wmax n))).map (fun p => SAT.verifier (φOf x r, p.1)) true).toReal := by
      obtain ⟨σu, hσu, hσu_uniq⟩ := mem_USAT.mp hus
      have hvars_le_V : (φOf x r).vars.length ≤ Vbound n := by
        simpa [hxlen] using hVbound_ge x r (by simpa [hxlen] using hrlen)
      have hlen_y (i : ℕ) (hi : i < (φOf x r).vars.length) :
          (padVVTuple x r i lamStar).length = lamStar := by
        apply length_padVVTuple
        simp only [vvTuple, length_encPair, encBits, Function.Embedding.coe_refl, id_eq,
          encUnary_apply, List.length_replicate, hxlen, hrlen]
        have : L0 n ≤ lamStar := hL_le
        simp only [L0] at this
        omega
      have hloop : ∀ m (hm : m ≤ (φOf x r).vars.length),
          ProbOracleComp.runWith (qHandler (Wmax n))
            (OracleComp.iterate m
              (fun acc =>
                let y := padVVTuple x r acc.length lamStar
                shiftProgram 0 (Qstar.width y.length) (Qstar.program y) >>= fun out =>
                  (fun _ => acc ++ [out.headD false]) <$> resetRange 0 (Wmax n))
              [])
            (zeroDevice (Wmax n)) =
          (PMF.piFin fun j : Fin m => Qstar.evalBit (padVVTuple x r j.val lamStar)).map
            (fun v => (List.ofFn v, zeroDevice (Wmax n))) := by
        intro m
        induction m with
        | zero =>
          intro _
          simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.piFin, pmf_map_pure]
          rfl
        | succ m ih =>
          intro hm
          rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih (by omega), PMF.bind_map]
          have hstep (v : Fin m → Bool) :
              ProbOracleComp.runWith (qHandler (Wmax n))
                (let y := padVVTuple x r (List.ofFn v).length lamStar
                 shiftProgram 0 (Qstar.width y.length) (Qstar.program y) >>= fun out =>
                   (fun _ => List.ofFn v ++ [out.headD false]) <$> resetRange 0 (Wmax n))
                (zeroDevice (Wmax n)) =
              (Qstar.evalBit (padVVTuple x r m lamStar)).map
                (fun b => (List.ofFn v ++ [b], zeroDevice (Wmax n))) := by
            simp only [List.length_ofFn]
            have hwm : Qstar.width (padVVTuple x r m lamStar).length ≤ Wmax n := by
              rw [hlen_y m (by omega)]
              exact hWmax_ge n lamStar (le_of_lt hL_lt)
            rw [ProbOracleComp.runWith_bind]
            nth_rw 1 [← productDevice_zero (off := 0)
              (w := Qstar.width (padVVTuple x r m lamStar).length) (m := Wmax n)
              (by simpa using hwm)]
            rw [runWith_shiftProgram_product (off := 0) (by simpa using hwm), PMF.bind_map]
            have hreset (p : List Bool ×
                DeviceState (Qstar.width (padVVTuple x r m lamStar).length) Unit Unit) :
                ProbOracleComp.runWith (qHandler (Wmax n))
                  ((fun _ => List.ofFn v ++ [p.1.headD false]) <$> resetRange 0 (Wmax n))
                  (productDevice (off := 0) (by simpa using hwm) p.2
                    (QuantumState.zero (Wmax n - Qstar.width (padVVTuple x r m lamStar).length))) =
                PMF.pure (List.ofFn v ++ [p.1.headD false], zeroDevice (Wmax n)) := by
              rw [ProbOracleComp.runWith_map, runWith_resetRange_eq_zeroDevice, pmf_map_pure]
              rfl
            have hstep' :
                ((ProbOracleComp.runWith (qHandler (Qstar.width (padVVTuple x r m lamStar).length))
                  (Qstar.program (padVVTuple x r m lamStar))
                  (zeroDevice (Qstar.width (padVVTuple x r m lamStar).length))).bind
                  ((fun p => ProbOracleComp.runWith (qHandler (Wmax n))
                    ((fun _ => List.ofFn v ++ [p.1.headD false]) <$> resetRange 0 (Wmax n)) p.2) ∘
                    fun p => (p.1, productDevice (off := 0) (by simpa using hwm) p.2
                      (QuantumState.zero
                        (Wmax n - Qstar.width (padVVTuple x r m lamStar).length))))) =
                (ProbOracleComp.runWith (qHandler (Qstar.width (padVVTuple x r m lamStar).length))
                  (Qstar.program (padVVTuple x r m lamStar))
                  (zeroDevice (Qstar.width (padVVTuple x r m lamStar).length))).bind
                  (fun p => PMF.pure (List.ofFn v ++ [p.1.headD false], zeroDevice (Wmax n))) := by
              congr 1; funext p; exact hreset p
            rw [hstep', ClassicalQPT.evalBit_eq, ClassicalQPT.eval_eq, PMF.map_comp, PMF.map_comp]
            exact PMF.bind_pure_comp _ _
          have hpi :
              PMF.piFin (fun j : Fin (m + 1) => Qstar.evalBit (padVVTuple x r j.val lamStar)) =
              (PMF.piFin (fun j : Fin m => Qstar.evalBit (padVVTuple x r j.val lamStar))).bind
                (fun v => (Qstar.evalBit (padVVTuple x r m lamStar)).map
                  (fun b => Fin.snoc (α := fun _ => Bool) v b)) := by
            ext w
            rw [PMF.piFin_apply, PMF.bind_apply]
            simp_rw [PMF.map_apply, PMF.piFin_apply]
            symm
            rw [tsum_eq_single (Fin.init w)]
            · rw [tsum_eq_single (w (Fin.last m))]
              · rw [Fin.snoc_init_self w, ite_eq_left rfl, Fin.prod_univ_castSucc]
                rfl
              · intro b hb
                rw [ite_eq_right]
                intro heq
                apply hb
                have := congrFun heq (Fin.last m)
                simpa [Fin.snoc_last] using this.symm
            · intro v hv
              rw [mul_eq_zero]
              right
              rw [tsum_eq_zero_iff]
              intro b
              rw [ite_eq_right]
              intro heq
              apply hv
              funext i
              have := congrFun heq i.castSucc
              simpa [Fin.init, Fin.snoc_castSucc] using this.symm
          rw [hpi, PMF.map_bind]
          congr 1; funext v
          exact (hstep v).trans (by
            rw [PMF.map_comp]
            congr 1; funext b
            dsimp only [Function.comp_apply]
            rw [List.ofFn_succ']
            simp [Fin.snoc_castSucc, Fin.snoc_last])
      rw [hloop (φOf x r).vars.length le_rfl, PMF.map_comp]
      let targetVec : Fin (φOf x r).vars.length → Bool :=
        fun j => σu ((φOf x r).vars[j.val]'j.isLt)
      have htarget_ver : SAT.verifier (φOf x r, List.ofFn targetVec) = true := by
        have hlist : List.ofFn targetVec = (φOf x r).vars.map σu := by
          refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
          simp [targetVec]
        rw [hlist]
        exact (CNF.eval_congr fun _ hv => SAT.assignment_vars_map _ σu hv).trans hσu
      have hge_target :
          (PMF.piFin (fun j : Fin (φOf x r).vars.length =>
            Qstar.evalBit (padVVTuple x r j.val lamStar)) targetVec).toReal ≤
          (((PMF.piFin fun j : Fin (φOf x r).vars.length =>
            Qstar.evalBit (padVVTuple x r j.val lamStar)).map
              ((fun p : List Bool × DeviceState (Wmax n) Unit Unit =>
                SAT.verifier (φOf x r, p.1)) ∘
              fun v => (List.ofFn v, zeroDevice (Wmax n)))) true).toReal := by
        refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
        rw [PMF.map_apply]
        have hle := le_tsum (a := targetVec) (f := fun v =>
          if true = ((fun p : List Bool × DeviceState (Wmax n) Unit Unit =>
              SAT.verifier (φOf x r, p.1)) ∘ fun v => (List.ofFn v, zeroDevice (Wmax n))) v then
            PMF.piFin (fun j : Fin (φOf x r).vars.length =>
              Qstar.evalBit (padVVTuple x r j.val lamStar)) v
          else 0)
        simpa [Function.comp_apply, htarget_ver] using hle
      have hbit_good (j : Fin (φOf x r).vars.length) :
          1 - 1 / (4 * ((lamStar : ℝ) + 1)) ≤
          (Qstar.evalBit (padVVTuple x r j.val lamStar) (targetVec j)).toReal := by
        have hlenj := hlen_y j.val j.isLt
        by_cases hbj : targetVec j = true
        · rw [hbj]
          have hyes_j : padVVTuple x r j.val lamStar ∈ P_bit.yes :=
            ⟨x, r, _, j.val, j.isLt, rfl, by simpa [hxlen] using hrlen, hus, σu, hσu, hbj⟩
          have hq := hQyes _ hyes_j hlenj
          have hqs := (hQstar _).1 hq
          rw [hlenj, ClassicalQPT.acceptProb_eq] at hqs
          exact hqs
        · have hbf : targetVec j = false := Bool.eq_false_iff.mpr hbj
          rw [hbf]
          have hno_j : padVVTuple x r j.val lamStar ∈ P_bit.no :=
            ⟨x, r, _, j.val, j.isLt, rfl, by simpa [hxlen] using hrlen,
              Or.inr ⟨hus, fun τ hτ => by
                rw [hσu_uniq τ hτ _ (List.getElem_mem j.isLt)]; exact hbf⟩⟩
          have hq := hQno _ hno_j hlenj
          have hqs := (hQstar _).2 hq
          rw [hlenj, ClassicalQPT.acceptProb_eq] at hqs
          have hsum := (Qstar.evalBit (padVVTuple x r j.val lamStar)).tsum_coe
          rw [tsum_bool] at hsum
          have hreal := congrArg ENNReal.toReal hsum
          rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
            ENNReal.toReal_one] at hreal
          linarith
      -- Product lower bound: `∏_{j < m} (1 - ε) ≥ 1 - m * ε`.
      have hprod_lb :
          1 - ((φOf x r).vars.length : ℝ) / (4 * ((lamStar : ℝ) + 1)) ≤
          (PMF.piFin (fun j : Fin (φOf x r).vars.length =>
            Qstar.evalBit (padVVTuple x r j.val lamStar)) targetVec).toReal := by
        rw [PMF.piFin_apply, ENNReal.toReal_prod]
        set ε : ℝ := 1 / (4 * ((lamStar : ℝ) + 1))
        have hε_nn : 0 ≤ ε := by positivity
        have hε_le : ε ≤ 1 := by
          dsimp [ε]
          rw [div_le_one (by positivity)]
          linarith
        have h1 : (1 - ε) ^ (φOf x r).vars.length ≤
            ∏ j : Fin (φOf x r).vars.length,
              (Qstar.evalBit (padVVTuple x r j.val lamStar) (targetVec j)).toReal := by
          have hfin : ∀ s : Finset (Fin (φOf x r).vars.length),
              ∏ _j ∈ s, (1 - ε) ≤
              ∏ j ∈ s, (Qstar.evalBit (padVVTuple x r j.val lamStar) (targetVec j)).toReal := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.prod_cons, Finset.prod_cons]
              exact mul_le_mul (hbit_good a) ih (Finset.prod_nonneg fun _ _ => by linarith)
                (by linarith [hbit_good a])
          calc (1 - ε) ^ (φOf x r).vars.length
              = ∏ _j : Fin (φOf x r).vars.length, (1 - ε) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ ∏ j : Fin (φOf x r).vars.length,
                  (Qstar.evalBit (padVVTuple x r j.val lamStar) (targetVec j)).toReal :=
                hfin Finset.univ
        have hbern : 1 - ((φOf x r).vars.length : ℝ) * ε ≤ (1 - ε) ^ (φOf x r).vars.length := by
          have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -ε) (φOf x r).vars.length
          simpa [sub_eq_add_neg, mul_neg] using this
        have hmul_div : ((φOf x r).vars.length : ℝ) * ε =
            ((φOf x r).vars.length : ℝ) / (4 * ((lamStar : ℝ) + 1)) := by
          dsimp [ε]; ring
        linarith
      have hvars_le_lam : ((φOf x r).vars.length : ℝ) ≤ (lamStar : ℝ) + 1 := by
        have h0 : (φOf x r).vars.length ≤ lamStar := by
          have : L0 n ≤ lamStar := hL_le
          simp only [L0] at this
          omega
        exact_mod_cast (by omega : (φOf x r).vars.length ≤ lamStar + 1)
      have hquarter : ((φOf x r).vars.length : ℝ) / (4 * ((lamStar : ℝ) + 1)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    -- Now combine the sampling probability of `offStar` and isolating `r`.
    have hA0_eq :
        A0.acceptProb x =
        (((ProbComp.eval (sampleParams x)).bind fun pr =>
          (ProbOracleComp.runWith (qHandler (Wmax n))
            (OracleComp.iterate (φOf x pr.2).vars.length
              (fun acc =>
                let y := padVVTuple x pr.2 acc.length (L0 n + pr.1)
                shiftProgram 0 (Qstar.width y.length) (Qstar.program y) >>= fun out =>
                  (fun _ => acc ++ [out.headD false]) <$> resetRange 0 (Wmax n))
              [])
            (zeroDevice (Wmax n))).map (fun p => SAT.verifier (φOf x pr.2, p.1))) true).toReal := by
      rw [ClassicalQPT.acceptProb_eq, ClassicalQPT.evalBit_eq, ClassicalQPT.eval_eq]
      dsimp only [A0]
      rw [hxlen]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind,
        PMF.map_bind, PMF.bind_map]
      congr 2
      ext b
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun pr => ?_
      congr 1
      dsimp only [Function.comp_apply]
      rw [ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp]
      rfl
    rw [hA0_eq]
    have hsp_eval : ProbComp.eval (sampleParams x) =
        (ProbComp.eval (ProbComp.sampleBoundedIndex bound)).bind fun off =>
          (PMF.uniformOfFintype (BitString (rbits n))).map fun r => (off, List.ofFn r) := by
      dsimp only [sampleParams]
      rw [hxlen]
      simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform, ProbComp.eval_pure]
      congr 1; funext off
      rw [PMF.bind_map, ← PMF.bind_pure_comp]
      rfl
    rw [hsp_eval, PMF.bind_bind]
    set goodR : Finset (BitString (rbits n)) :=
      Finset.univ.filter fun r : BitString (rbits n) => φOf x (List.ofFn r) ∈ USAT
    have hVV : (3 : ℝ) / (32 * ((f x).vars.length + 3 : ℝ)) ≤
        (goodR.card : ℝ) / (2 ^ (rbits n) : ℝ) := by
      have hcard := ValiantVazirani.three_mul_two_pow_le_card_reduce_mem_USAT hfx
        (by simpa [hxlen] using hrbits_ge x)
      have hcardR : (3 : ℝ) * (2 ^ rbits n : ℝ) ≤
          32 * ((f x).vars.length + 3 : ℝ) * (goodR.card : ℝ) := by
        exact_mod_cast hcard
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hVV_M0 : (3 : ℝ) / (32 * ((M0 n : ℝ) + 3)) ≤ (goodR.card : ℝ) / (2 ^ (rbits n) : ℝ) := by
      have hvarsM : (f x).vars.length ≤ M0 n := by
        have h1 := SAT.length_vars_le (f x)
        have h2 := hM0_ge x
        rw [hxlen] at h2
        omega
      refine le_trans ?_ hVV
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have : ((f x).vars.length : ℝ) ≤ (M0 n : ℝ) := by exact_mod_cast hvarsM
      linarith
    -- Restrict the `bind` over `off` to `off = offStar` and `r ∈ goodR`.
    have hlb_enn :
        (ProbComp.eval (ProbComp.sampleBoundedIndex bound) offStar) *
          ∑ r ∈ goodR, (PMF.uniformOfFintype (BitString (rbits n)) r) *
            ENNReal.ofReal ((3 : ℝ) / 4) ≤
        ((ProbComp.eval (ProbComp.sampleBoundedIndex bound)).bind fun off =>
          ((PMF.uniformOfFintype (BitString (rbits n))).map fun r => (off, List.ofFn r)).bind
            fun pr =>
              (ProbOracleComp.runWith (qHandler (Wmax n))
                (OracleComp.iterate (φOf x pr.2).vars.length
                  (fun acc =>
                    let y := padVVTuple x pr.2 acc.length (L0 n + pr.1)
                    shiftProgram 0 (Qstar.width y.length) (Qstar.program y) >>= fun out =>
                      (fun _ => acc ++ [out.headD false]) <$> resetRange 0 (Wmax n))
                  [])
                (zeroDevice (Wmax n))).map (fun p => SAT.verifier (φOf x pr.2, p.1))) true := by
      rw [PMF.bind_apply]
      refine le_trans ?_ (le_tsum (a := offStar) (f := fun off =>
        ProbComp.eval (ProbComp.sampleBoundedIndex bound) off *
          (((PMF.uniformOfFintype (BitString (rbits n))).map fun r => (off, List.ofFn r)).bind
            fun pr =>
              (ProbOracleComp.runWith (qHandler (Wmax n))
                (OracleComp.iterate (φOf x pr.2).vars.length
                  (fun acc =>
                    let y := padVVTuple x pr.2 acc.length (L0 n + pr.1)
                    shiftProgram 0 (Qstar.width y.length) (Qstar.program y) >>= fun out =>
                      (fun _ => acc ++ [out.headD false]) <$> resetRange 0 (Wmax n))
                  [])
                (zeroDevice (Wmax n))).map (fun p => SAT.verifier (φOf x pr.2, p.1))) true))
      refine mul_le_mul' le_rfl ?_
      rw [PMF.bind_map, PMF.bind_apply, tsum_fintype]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ goodR))
      refine Finset.sum_le_sum fun r hr => ?_
      refine mul_le_mul' le_rfl ?_
      have hr_usat : φOf x (List.ofFn r) ∈ USAT := (Finset.mem_filter.mp hr).2
      have hlam : L0 n + offStar = lamStar := by omega
      dsimp only [Function.comp_apply]
      rw [hlam]
      have h34 := hiter_prob (List.ofFn r) (by simp) hr_usat
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal h34
    have hlb_real := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hlb_enn
    have hdyad_le : dyadicSize bound ≤ 2 * bound := by
      have hlt : 2 ^ Nat.log 2 bound ≤ bound := Nat.pow_log_le_self 2 hbound_pos.ne'
      simp only [dyadicSize, pow_succ]
      omega
    have hoff_prob :
        (1 : ℝ) / (2 * (bound : ℝ)) ≤
        (ProbComp.eval (ProbComp.sampleBoundedIndex bound) offStar).toReal := by
      rw [ProbComp.eval_sampleBoundedIndex_lt bound offStar hoffStar_lt, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by exact_mod_cast dyadicSize_pos bound) ?_
      exact_mod_cast hdyad_le
    have hsum_real :
        (∑ r ∈ goodR, (PMF.uniformOfFintype (BitString (rbits n)) r) *
          ENNReal.ofReal ((3 : ℝ) / 4)).toReal =
        ((goodR.card : ℝ) / (2 ^ rbits n : ℝ)) * (3 / 4) := by
      rw [ENNReal.toReal_sum (fun r _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        ENNReal.ofReal_ne_top)]
      simp only [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4), Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring
    rw [ENNReal.toReal_mul, hsum_real] at hlb_real
    have hbound_posR : (0 : ℝ) < bound := by exact_mod_cast hbound_pos
    have hfinal :
        (1 : ℝ) / ((↑(p_tot.eval n) : ℝ) + 1) ≤
        (1 / (2 * (bound : ℝ))) * (((goodR.card : ℝ) / (2 ^ rbits n : ℝ)) * (3 / 4)) := by
      have hstep1 :
          (1 : ℝ) / (2 * (bound : ℝ)) * ((3 / (32 * ((M0 n : ℝ) + 3))) * (3 / 4)) ≤
          (1 / (2 * (bound : ℝ))) * (((goodR.card : ℝ) / (2 ^ rbits n : ℝ)) * (3 / 4)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hVV_M0 (by norm_num)
      refine le_trans ?_ hstep1
      have hpt : (128 * (bound : ℝ) * ((M0 n : ℝ) + 3)) ≤ (↑(p_tot.eval n) : ℝ) + 1 := by
        exact_mod_cast hp_tot_ge n
      have h9 : (9 : ℝ) / (256 * (bound : ℝ) * ((M0 n : ℝ) + 3)) =
          (1 / (2 * (bound : ℝ))) * ((3 / (32 * ((M0 n : ℝ) + 3))) * (3 / 4)) := by
        field_simp
        ring
      rw [← h9, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hmono2 :
        (1 / (2 * (bound : ℝ))) * (((goodR.card : ℝ) / (2 ^ rbits n : ℝ)) * (3 / 4)) ≤
        (ProbComp.eval (ProbComp.sampleBoundedIndex bound) offStar).toReal *
          (((goodR.card : ℝ) / (2 ^ rbits n : ℝ)) * (3 / 4)) :=
      mul_le_mul_of_nonneg_right hoff_prob (by positivity)
    linarith
  · -- Perfect soundness on `x ∉ L`: `SAT.verifier (φOf x r, w)` is ALWAYS `false`.
    intro x hx hxlen
    have hfx : f x ∈ UNSAT := fun hsat => hx ((hred x).mpr hsat)
    rw [ClassicalQPT.acceptProb_eq, ClassicalQPT.evalBit_eq, ClassicalQPT.eval_eq]
    dsimp only [A0]
    rw [hxlen]
    have hzero :
        ((ProbOracleComp.runWith (qHandler (Wmax n))
          (do
            let pr ← ProbOracleComp.sample (sampleParams x)
            (fun w => [SAT.verifier (φOf x pr.2, w)]) <$>
              OracleComp.iterate (φOf x pr.2).vars.length
                (fun acc =>
                  let y := padVVTuple x pr.2 acc.length (L0 n + pr.1)
                  shiftProgram 0 (Qstar.width y.length) (Qstar.program y) >>= fun out =>
                    (fun _ => acc ++ [out.headD false]) <$> resetRange 0 (Wmax n))
                [])
          (zeroDevice (Wmax n))).map Prod.fst).map (fun w => w.headD false) true = 0 := by
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind,
        PMF.map_bind, PMF.bind_map, PMF.bind_apply, tsum_eq_zero_iff]
      intro pr
      rw [mul_eq_zero]
      right
      dsimp only [Function.comp_apply]
      rw [ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp, PMF.map_apply,
        tsum_eq_zero_iff]
      intro p
      have hvf : SAT.verifier (φOf x pr.2, p.1) = false := by
        rw [Bool.eq_false_iff]
        intro ht
        exact hfx (sat_of_verifier_reduce ht)
      simp [Function.comp_apply, hvf]
    rw [hzero, ENNReal.toReal_zero]

end Papers.arxiv_2506_19542
