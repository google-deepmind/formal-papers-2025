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

public import Papers.arxiv_2506_19542.ClassicalQPTLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Crypto.Computational.OneWay.Amplification
import CslibFrontier.Crypto.Computational.OneWay.Normalize
import CslibFrontier.Crypto.Computational.OneWay.Weak
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.BitString.List.All
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Post-Quantum Yao Amplification: Weak One-Way Functions to Strong One-Way Functions

This module defines post-quantum weak one-way functions (`WeakQuantumOWF`) against uniform
`ClassicalQPT` inverters and proves Yao's hardness amplification theorem against quantum
adversaries (`WeakQuantumOWF.exists_quantumOWF`), along with output-length normalization and
schedule reindexing via `ClassicalQPT.evalLoop`.

## Main definitions

* `Papers.arxiv_2506_19542.WeakQuantumOWF`: a classical polynomial-time function that no uniform
  QPT inverter can invert with probability `≥ 1 - 1 / q(λ)` for some positive polynomial `q`.

## Main results

* `Papers.arxiv_2506_19542.WeakQuantumOWF.exists_fixedOutputLength`: self-delimiting padding
  produces a fixed-output-length `WeakQuantumOWF`.
* `Papers.arxiv_2506_19542.reindex_quantumOWF`: schedule reindexing lifts a post-quantum
  one-way family on input lengths `m(n) ≥ n + 1` to a `QuantumOWF` on all input lengths.
* `Papers.arxiv_2506_19542.WeakQuantumOWF.exists_quantumOWF`: every post-quantum weak OWF
  yields a post-quantum strong OWF (`QuantumOWF`).
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Turing.MultiTapeTM Filter
open scoped NNReal BigOperators

/-! ### Post-Quantum Weak One-Way Functions -/

/-- A post-quantum weak one-way function: a deterministic polynomial-time function
`f : {0,1}* → {0,1}*` with a positive polynomial `q` such that every uniform QPT inverter succeeds
with probability strictly less than `1 - 1 / q(λ)` for all sufficiently large `λ`. -/
structure WeakQuantumOWF where
  /-- The deterministic function `f : {0,1}* → {0,1}*`. -/
  f : List Bool → List Bool
  /-- `f` is computable in deterministic polynomial time. -/
  polyTime_f : ComputableInPolyTime f encBits encBits
  /-- Polynomial reciprocal gap `q`. -/
  q : Polynomial ℕ
  /-- Positivity of `q` at all security parameters. -/
  q_pos : ∀ lam, 0 < q.eval lam
  /-- Every uniform QPT inverter succeeds with probability `< 1 - 1 / q(λ)` eventually. -/
  weakOneWay : ∀ A : ClassicalQPT,
    ∀ᶠ lam in atTop,
      (((BitString.uniformList lam).bind fun x =>
        (A.eval (encPair encUnary encBits (lam, f x))).map fun x' =>
          decide (f x' = f x)) true).toReal <
        1 - 1 / ((q.eval lam : ℕ) : ℝ)

/-- Build a `WeakQuantumOWF` from a non-strict upper bound `≤ 1 - 1 / q(λ)` by doubling `q`. -/
noncomputable def WeakQuantumOWF.of_le (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits) (q : Polynomial ℕ)
    (hq : ∀ lam, 0 < q.eval lam)
    (hweak : ∀ A : ClassicalQPT,
      ∀ᶠ lam in atTop,
        (((BitString.uniformList lam).bind fun x =>
          (A.eval (encPair encUnary encBits (lam, f x))).map fun x' =>
            decide (f x' = f x)) true).toReal ≤
          1 - 1 / ((q.eval lam : ℕ) : ℝ)) :
    WeakQuantumOWF :=
  ⟨f, hf, 2 * q, fun lam => by simp [hq lam], fun A => by
    filter_upwards [hweak A] with lam hlam
    have hpos : (0 : ℝ) < (q.eval lam : ℕ) := Nat.cast_pos.mpr (hq lam)
    have hlt : 1 / (((2 * q).eval lam : ℕ) : ℝ) < 1 / ((q.eval lam : ℕ) : ℝ) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Nat.cast_mul, Nat.cast_ofNat]
      exact one_div_lt_one_div_of_lt hpos (by linarith)
    linarith⟩

/-! ### Fixed-Output-Length Normalization -/

/-- Every `WeakQuantumOWF` yields a `WeakQuantumOWF` whose output length depends only on the input
length via a unary polynomial-time function `outLen`. -/
theorem WeakQuantumOWF.exists_fixedOutputLength (W : WeakQuantumOWF) :
    ∃ (W' : WeakQuantumOWF) (outLen : ℕ → ℕ),
      (∀ x : List Bool, (W'.f x).length = outLen x.length) ∧
      ComputableInPolyTime outLen encUnary encUnary := by
  obtain ⟨c, d, hsize⟩ := W.polyTime_f.polyBounded_length.exists_le
  let bound (n : ℕ) : ℕ := c * (n + 1) ^ d
  have hbound : ComputableInPolyTime bound encUnary encUnary := by
    unfold bound; fun_prop
  let g := OneWayNormalization.normalize W.f bound
  let outLen (n : ℕ) : ℕ := 2 * bound n + 1
  have hg_pt : ComputableInPolyTime g encBits encBits :=
    OneWayNormalization.computableInPolyTime_normalize W.polyTime_f hbound
  have houtLen_pt : ComputableInPolyTime outLen encUnary encUnary := by
    unfold outLen; fun_prop
  let dec := Decoder.unary.pair Decoder.bits
  have hweak : ∀ A : ClassicalQPT,
      ∀ᶠ lam in atTop,
        (((BitString.uniformList lam).bind fun x =>
          (A.eval (encPair encUnary encBits (lam, g x))).map fun x' =>
            decide (g x' = g x)) true).toReal <
          1 - 1 / ((W.q.eval lam : ℕ) : ℝ) := by
    intro A
    let prep (z : List Bool) : List Bool :=
      let p := dec.decode z
      encPair encUnary encBits (p.1, BitString.padWord (bound p.1) p.2)
    have hprep : ComputableInPolyTime prep encBits encBits := by
      have hp1 : ComputableInPolyTime (fun z => (dec.decode z).1) encBits encUnary :=
        (ComputableInPolyTime.fst encUnary encBits).comp dec.computableInPolyTime
      have hp2 : ComputableInPolyTime (fun z => (dec.decode z).2) encBits encBits :=
        (ComputableInPolyTime.snd encUnary encBits).comp dec.computableInPolyTime
      have hpad : ComputableInPolyTime
          (fun z => BitString.padWord (bound (dec.decode z).1) (dec.decode z).2)
          encBits encBits := by
        fun_prop
      exact ComputableInPolyTime.encoding_comp (hp1.prod hpad)
    let A' : ClassicalQPT := A.preprocess prep hprep
    filter_upwards [W.weakOneWay A'] with lam hlam
    have hle :
        (((BitString.uniformList lam).bind fun x =>
          (A.eval (encPair encUnary encBits (lam, g x))).map fun x' =>
            decide (g x' = g x)) true) ≤
        (((BitString.uniformList lam).bind fun x =>
          (A'.eval (encPair encUnary encBits (lam, W.f x))).map fun x' =>
            decide (W.f x' = W.f x)) true) := by
      refine PMF.bind_apply_mono_on_support _ true fun x hx => ?_
      have hx_len : x.length = lam := BitString.length_of_mem_support_uniformList hx
      have hA' : A'.eval (encPair encUnary encBits (lam, W.f x)) =
          A.eval (encPair encUnary encBits (lam, g x)) := by
        rw [ClassicalQPT.eval_preprocess]
        dsimp only [prep, g, OneWayNormalization.normalize]
        rw [dec.decode_enc, hx_len]
      rw [hA']
      refine PMF.map_true_mono _ fun x' _ hx' => ?_
      rw [decide_eq_true_eq] at hx' ⊢
      exact BitString.word_eq_of_padWord_eq hx'
    exact lt_of_le_of_lt
      (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle) hlam
  exact ⟨⟨g, hg_pt, W.q, W.q_pos, hweak⟩, outLen,
    fun x => BitString.length_padWord (hsize x), houtLen_pt⟩

/-! ### Sticky-Success Iteration Lemmas for `bindIterate` -/

private theorem bindIterate_step_fst {μ : ℕ → PMF (List Bool)} {P : List Bool → Bool} :
    let step (st : ℕ × List Bool) : PMF (ℕ × List Bool) :=
      (μ st.1).map fun cand => (st.1 + 1, if P cand then cand else st.2)
    ∀ (k : ℕ) (st : ℕ × List Bool),
      st ∈ (bindIterate k step (0, [])).support → st.1 = k := by
  intro step k
  induction k with
  | zero =>
    intro st hst
    rw [bindIterate_zero, PMF.mem_support_pure_iff] at hst
    rw [hst]
  | succ k ih =>
    intro st hst
    rw [bindIterate_succ, PMF.mem_support_bind_iff] at hst
    obtain ⟨st0, hst0, h1⟩ := hst
    dsimp only [step] at h1
    rw [PMF.mem_support_map_iff] at h1
    obtain ⟨cand, -, rfl⟩ := h1
    simp [ih st0 hst0]

private theorem bindIterate_fail_mul (μ : ℕ → PMF (List Bool)) (P : List Bool → Bool) (k : ℕ) :
    let step (st : ℕ × List Bool) : PMF (ℕ × List Bool) :=
      (μ st.1).map fun cand => (st.1 + 1, if P cand then cand else st.2)
    ((bindIterate (k + 1) step (0, [])).map fun st => !P st.2) true =
      ((bindIterate k step (0, [])).map fun st => !P st.2) true *
        ((μ k).map fun cand => !P cand) true := by
  intro step
  rw [bindIterate_succ, PMF.map_bind]
  have hcongr :
      (bindIterate k step (0, [])).bind (fun st => (step st).map fun st' => !P st'.2) =
      (bindIterate k step (0, [])).bind fun st =>
        (μ k).map fun cand => !P st.2 && !P cand := by
    refine pmf_bind_congr_support _ _ _ fun st hst => ?_
    have h1 : st.1 = k := bindIterate_step_fst (μ := μ) (P := P) k st hst
    dsimp only [step]
    rw [h1, PMF.map_comp]
    congr 1; funext cand
    dsimp only [Function.comp_apply]
    by_cases hc : P cand = true <;> simp [hc]
  rw [hcongr, PMF.bind_apply, PMF.map_apply]
  have hinner (st : ℕ × List Bool) :
      ((μ k).map fun cand => !P st.2 && !P cand) true =
        (if true = !P st.2 then (1 : ENNReal) else 0) * ((μ k).map fun cand => !P cand) true := by
    cases P st.2 <;> simp
  simp_rw [hinner, ← mul_assoc, ENNReal.tsum_mul_right]
  congr 1; refine tsum_congr fun st => by cases P st.2 <;> simp

private theorem bindIterate_fail_antitone (μ : ℕ → PMF (List Bool)) (P : List Bool → Bool)
    {a b : ℕ} (hab : a ≤ b) :
    let step (st : ℕ × List Bool) : PMF (ℕ × List Bool) :=
      (μ st.1).map fun cand => (st.1 + 1, if P cand then cand else st.2)
    ((bindIterate b step (0, [])).map fun st => !P st.2) true ≤
      ((bindIterate a step (0, [])).map fun st => !P st.2) true := by
  intro step
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc, bindIterate_fail_mul μ P (a + d)]
    exact (mul_le_of_le_one_right' (PMF.coe_le_one _ _)).trans ih

private theorem bindIterate_succ_ge_step (μ : ℕ → PMF (List Bool)) (P : List Bool → Bool)
    {k total : ℕ} (hk : k < total) :
    let step (st : ℕ × List Bool) : PMF (ℕ × List Bool) :=
      (μ st.1).map fun cand => (st.1 + 1, if P cand then cand else st.2)
    ((μ k).map P) true ≤ ((bindIterate total step (0, [])).map fun st => P st.2) true := by
  intro step
  have hfail_le :
      ((bindIterate total step (0, [])).map fun st => !P st.2) true ≤
        ((μ k).map fun cand => !P cand) true := by
    calc ((bindIterate total step (0, [])).map fun st => !P st.2) true
        ≤ ((bindIterate (k + 1) step (0, [])).map fun st => !P st.2) true :=
          bindIterate_fail_antitone μ P hk
      _ = ((bindIterate k step (0, [])).map fun st => !P st.2) true *
            ((μ k).map fun cand => !P cand) true :=
          bindIterate_fail_mul μ P k
      _ ≤ 1 * ((μ k).map fun cand => !P cand) true :=
          mul_le_mul_of_nonneg_right (PMF.coe_le_one _ _) zero_le
      _ = ((μ k).map fun cand => !P cand) true := one_mul _
  rw [PMF.map_not_true, PMF.map_not_true] at hfail_le
  have h1 : ((μ k).map P) true ≤ 1 := PMF.coe_le_one _ _
  have h2 : ((bindIterate total step (0, [])).map fun st => P st.2) true ≤ 1 := PMF.coe_le_one _ _
  have h1_top : ((μ k).map P) true ≠ ⊤ := PMF.apply_ne_top _ _
  have h2_top : ((bindIterate total step (0, [])).map fun st => P st.2) true ≠ ⊤ :=
    PMF.apply_ne_top _ _
  rw [← ENNReal.toReal_le_toReal h1_top h2_top]
  have hleR := ENNReal.toReal_mono (tsub_le_self.trans_lt ENNReal.one_lt_top).ne hfail_le
  rw [ENNReal.toReal_sub_of_le h2 ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le h1 ENNReal.one_ne_top, ENNReal.toReal_one] at hleR
  linarith

private theorem bindIterate_fail_le_pow (μ : ℕ → PMF (List Bool)) (P : List Bool → Bool)
    {K jStar : ℕ} (hj : jStar < K) (b : ENNReal)
    (hb : ∀ r : ℕ, ((μ (r * K + jStar)).map fun cand => !P cand) true ≤ b) (t : ℕ) :
    let step (st : ℕ × List Bool) : PMF (ℕ × List Bool) :=
      (μ st.1).map fun cand => (st.1 + 1, if P cand then cand else st.2)
    ((bindIterate (t * K) step (0, [])).map fun st => !P st.2) true ≤ b ^ t := by
  intro step
  induction t with
  | zero =>
    rw [zero_mul, bindIterate_zero, pow_zero]
    exact PMF.coe_le_one _ _
  | succ r ih =>
    have h1 : r * K + jStar + 1 ≤ (r + 1) * K := by rw [add_one_mul]; omega
    calc ((bindIterate ((r + 1) * K) step (0, [])).map fun st => !P st.2) true
        ≤ ((bindIterate (r * K + jStar + 1) step (0, [])).map fun st => !P st.2) true :=
          bindIterate_fail_antitone μ P h1
      _ = ((bindIterate (r * K + jStar) step (0, [])).map fun st => !P st.2) true *
            ((μ (r * K + jStar)).map fun cand => !P cand) true :=
          bindIterate_fail_mul μ P (r * K + jStar)
      _ ≤ ((bindIterate (r * K) step (0, [])).map fun st => !P st.2) true * b :=
          mul_le_mul' (bindIterate_fail_antitone μ P (Nat.le_add_right _ _)) (hb r)
      _ ≤ b ^ r * b := mul_le_mul_of_nonneg_right ih zero_le
      _ = b ^ (r + 1) := by rw [pow_succ]

/-! ### Schedule Reindexing for Post-Quantum One-Way Functions -/

/-- If a parameter-indexed polynomial-time family `core` on input lengths `m(n) ≥ n + 1` is hard
to invert for every uniform QPT adversary in the truncated family inversion game, then
`OneWayReindex.reindex m core` is a `QuantumOWF` on all input lengths. -/
theorem reindex_quantumOWF {m : ℕ → ℕ} {core : ℕ → List Bool → List Bool}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hge : ∀ n, n + 1 ≤ m n)
    (hcore : ComputableInPolyTime (fun p : ℕ × List Bool => core p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hsecure : ∀ A : ClassicalQPT,
      Negligible fun n =>
        (((BitString.uniformList (m n)).bind fun x =>
          (A.eval (encPair encUnary encBits (n, core n x))).map fun x' =>
            decide (core n (x'.take (m n)) = core n x)) true).toNNReal) :
    Nonempty QuantumOWF := by
  let F := OneWayReindex.reindex m core
  have hF_pt : ComputableInPolyTime F encBits encBits :=
    OneWayReindex.computableInPolyTime_reindex hm hcore
  obtain ⟨cm, dm, hpbM⟩ := exists_poly_bound hm
  let dec := Decoder.unary.pair Decoder.bits
  have hdec1 : ComputableInPolyTime (fun z => (dec.decode z).1) encBits encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp dec.computableInPolyTime
  have hdec2 : ComputableInPolyTime (fun z => (dec.decode z).2) encBits encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp dec.computableInPolyTime
  obtain ⟨cd, dd, hpbDec1⟩ := exists_poly_bound hdec1
  refine ⟨⟨F, hF_pt, fun A => ?_⟩⟩
  let stEnc := encPair encUnary encBits
  let count (z : List Bool) : ℕ := m ((dec.decode z).1 + 1) + 1
  have hcount : ComputableInPolyTime count encBits encUnary :=
    (hm.comp (hdec1.unary_add' (.const 1))).unary_add' (.const 1)
  let init (_ : List Bool) : ℕ × List Bool := (0, [])
  have hinit : ComputableInPolyTime init encBits stEnc :=
    (ComputableInPolyTime.const 0).prod (.const [])
  let prepQuery (p : List Bool × (ℕ × List Bool)) : ProbComp (List Bool × (ℕ × List Bool)) :=
    let n := (dec.decode p.1).1
    let y := (dec.decode p.1).2
    pure (encPair encUnary encBits (p.2.1, OneWayReindex.wrappedImage n y), p.2)
  have hprep : IsPPTOn (encPair encBits stEnc) (encPair encBits stEnc) prepQuery := by
    have hz := ComputableInPolyTime.fst encBits stEnc
    have hst := ComputableInPolyTime.snd encBits stEnc
    have hn := hdec1.comp hz
    have hy := hdec2.comp hz
    have hM := (ComputableInPolyTime.fst encUnary encBits).comp hst
    have hwrap : ComputableInPolyTime
        (fun p : List Bool × (ℕ × List Bool) =>
          OneWayReindex.wrappedImage (dec.decode p.1).1 (dec.decode p.1).2)
        (encPair encBits stEnc) encBits :=
      ComputableInPolyTime.encoding_comp (hn.prod hy)
    have hq : ComputableInPolyTime
        (fun p : List Bool × (ℕ × List Bool) =>
          encPair encUnary encBits (p.2.1,
            OneWayReindex.wrappedImage (dec.decode p.1).1 (dec.decode p.1).2))
        (encPair encBits stEnc) encBits :=
      ComputableInPolyTime.encoding_comp (hM.prod hwrap)
    exact (hq.prod hst).isPPTOn
  let update (p : (List Bool × (ℕ × List Bool)) × List Bool) : ProbComp (ℕ × List Bool) :=
    let n := (dec.decode p.1.1).1
    let y := (dec.decode p.1.1).2
    let st := p.1.2
    let cand := p.2.take (m n)
    pure (st.1 + 1, if core n cand == y then cand else st.2)
  have hupd : IsPPTOn (encPair (encPair encBits stEnc) encBits) stEnc update := by
    let E1 := encPair encBits stEnc
    have h1 := ComputableInPolyTime.fst E1 encBits
    have hz := (ComputableInPolyTime.fst encBits stEnc).comp h1
    have hst := (ComputableInPolyTime.snd encBits stEnc).comp h1
    have hans := ComputableInPolyTime.snd E1 encBits
    have hn := hdec1.comp hz
    have hy := hdec2.comp hz
    have hM := (ComputableInPolyTime.fst encUnary encBits).comp hst
    have hbest := (ComputableInPolyTime.snd encUnary encBits).comp hst
    have hcand : ComputableInPolyTime
        (fun p : (List Bool × (ℕ × List Bool)) × List Bool =>
          p.2.take (m (dec.decode p.1.1).1))
        (encPair E1 encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hans (hm.comp hn)
    have hnext : ComputableInPolyTime
        (fun p : (List Bool × (ℕ × List Bool)) × List Bool =>
          if core (dec.decode p.1.1).1 (p.2.take (m (dec.decode p.1.1).1)) == (dec.decode p.1.1).2
          then p.2.take (m (dec.decode p.1.1).1) else p.1.2.2)
        (encPair E1 encBits) encBits := by
      have hcore' : ComputableInPolyTime
          (fun p : (List Bool × (ℕ × List Bool)) × List Bool =>
            core (dec.decode p.1.1).1 (p.2.take (m (dec.decode p.1.1).1)))
          (encPair E1 encBits) encBits := hcore.comp (hn.prod hcand)
      have hy' : ComputableInPolyTime
          (fun p : (List Bool × (ℕ × List Bool)) × List Bool => (dec.decode p.1.1).2)
          (encPair E1 encBits) encBits := hy
      have hbest' : ComputableInPolyTime
          (fun p : (List Bool × (ℕ × List Bool)) × List Bool => p.1.2.2)
          (encPair E1 encBits) encBits := hbest
      fun_prop
    exact ((hM.unary_add' (.const 1)).prod hnext).isPPTOn
  let finish (p : List Bool × (ℕ × List Bool)) : List Bool := p.2.2
  have hfin : ComputableInPolyTime finish (encPair encBits stEnc) encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.snd encBits stEnc)
  let inv (z : List Bool) (i : ℕ) (st : ℕ × List Bool) : Prop :=
    st.1 = i ∧ st.2.length ≤ m (dec.decode z).1
  have hinv_init (z : List Bool) : inv z 0 (init z) := ⟨rfl, Nat.zero_le _⟩
  have hinv_step (z : List Bool) (i : ℕ) (st : ℕ × List Bool) (_hi : i < count z)
      (hst : inv z i st) (q : List Bool) (aux : ℕ × List Bool)
      (hqa : (q, aux) ∈ (ProbComp.eval (prepQuery (z, st))).support)
      (ans : List Bool) (st' : ℕ × List Bool)
      (hnext : st' ∈ (ProbComp.eval (update ((z, aux), ans))).support) :
      inv z (i + 1) st' := by
    dsimp only [prepQuery] at hqa
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hqa
    obtain ⟨-, rfl⟩ := hqa
    dsimp only [update] at hnext
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
    subst hnext
    refine ⟨by simp [hst.1], ?_⟩
    split_ifs
    · exact List.length_take_le _ _
    · exact hst.2
  have hbound_st : ComputableInPolyTime
      (fun z : List Bool => 2 * count z + 1 + m (dec.decode z).1) encBits encUnary :=
    (((ComputableInPolyTime.const 2).unary_mul' hcount).unary_add' (.const 1)).unary_add'
      (hm.comp hdec1)
  obtain ⟨cS, dS, hpbS⟩ := exists_poly_bound hbound_st
  have hinv_bound (z : List Bool) (i : ℕ) (st : ℕ × List Bool) (hi : i ≤ count z)
      (hst : inv z i st) : (stEnc st).length ≤ cS * (z.length + 1) ^ dS := by
    have h1 := hpbS z
    rw [encBits_apply] at h1
    rw [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    have h2 : 2 * st.1 + 1 + st.2.length ≤ 2 * count z + 1 + m (dec.decode z).1 := by
      have := hst.1; have := hst.2; omega
    exact h2.trans h1
  let B : ClassicalQPT :=
    A.evalLoop count hcount init hinit prepQuery hprep update hupd finish hfin
      inv hinv_init hinv_step cS dS hinv_bound
  have hred (M : ℕ) (hM0 : m 0 ≤ M) :
      (((BitString.uniformList M).bind fun x =>
        (A.eval (encPair encUnary encBits (M, F x))).map fun x' =>
          decide (F x' = F x)) true).toNNReal ≤
      (((BitString.uniformList (m (GeneratorReindex.parameter m M))).bind fun x₀ =>
        (B.eval (encPair encUnary encBits (GeneratorReindex.parameter m M,
          core (GeneratorReindex.parameter m M) x₀))).map fun cand =>
          decide (core (GeneratorReindex.parameter m M)
            (cand.take (m (GeneratorReindex.parameter m M))) =
              core (GeneratorReindex.parameter m M) x₀)) true).toNNReal := by
    let n := GeneratorReindex.parameter m M
    have hfits : m n ≤ M := GeneratorReindex.parameter_fits hM0
    have hlt : M < m (n + 1) := GeneratorReindex.lt_length_succ_parameter hge M
    refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
    have hlhs :
        (BitString.uniformList M).bind (fun x =>
          (A.eval (encPair encUnary encBits (M, F x))).map fun x' => decide (F x' = F x)) =
        (BitString.uniformList (m n)).bind fun x₀ =>
          (A.eval (encPair encUnary encBits (M, OneWayReindex.wrappedImage n (core n x₀)))).map
            fun x' => decide (F x' = OneWayReindex.wrappedImage n (core n x₀)) := by
      rw [← BitString.uniformList_take hfits, PMF.bind_map]
      refine pmf_bind_congr_support _ _ _ fun x hx => ?_
      have hxlen : x.length = M := BitString.length_of_mem_support_uniformList hx
      simp only [Function.comp_apply, F, OneWayReindex.reindex, hxlen, n]
    rw [hlhs]
    refine PMF.bind_apply_mono_on_support _ true fun x₀ _ => ?_
    set y := core n x₀
    let z := encPair encUnary encBits (n, y)
    have hBz := ClassicalQPT.eval_evalLoop A count hcount init hinit prepQuery hprep update hupd
      finish hfin inv hinv_init hinv_step cS dS hinv_bound z
    rw [hBz, PMF.map_comp]
    let μ (M' : ℕ) : PMF (List Bool) :=
      (A.eval (encPair encUnary encBits (M', OneWayReindex.wrappedImage n y))).map
        fun cand => cand.take (m n)
    let P (w : List Bool) : Bool := decide (core n (w.take (m n)) = y)
    have hdec_z : dec.decode z = (n, y) := dec.decode_enc (n, y)
    have hstep_eq :
        (fun st : ℕ × List Bool =>
          (ProbComp.eval (prepQuery (z, st))).bind fun qa =>
            (A.eval qa.1).bind fun ans => ProbComp.eval (update ((z, qa.2), ans))) =
        (fun st : ℕ × List Bool =>
          (μ st.1).map fun cand => (st.1 + 1, if P cand then cand else st.2)) := by
      funext st
      dsimp only [prepQuery, update, μ, P]
      rw [PMF.map_comp]
      simp only [hdec_z, ProbComp.eval_pure, PMF.pure_bind, PMF.map]
      congr 1; funext ans
      dsimp only [Function.comp_apply]
      have htk : (ans.take (m n)).take (m n) = ans.take (m n) := by
        rw [List.take_take, min_self]
      simp only [htk, beq_iff_eq, decide_eq_true_eq]
    have hcnt : count z = m (n + 1) + 1 := by dsimp only [count]; rw [hdec_z]
    rw [hstep_eq, hcnt]
    have hA_le :
        ((A.eval (encPair encUnary encBits (M, OneWayReindex.wrappedImage n y))).map
          fun x' => decide (F x' = OneWayReindex.wrappedImage n y)) true ≤
        ((μ M).map P) true := by
      dsimp only [μ, P]
      rw [PMF.map_comp]
      refine PMF.map_true_mono _ fun x' _ hx' => ?_
      dsimp only [Function.comp_apply]
      rw [decide_eq_true_eq] at hx' ⊢
      obtain ⟨hn_eq, hcore_eq⟩ := OneWayReindex.wrappedImage_inj.mp hx'
      rw [List.take_take, min_self]
      exact hn_eq ▸ hcore_eq
    have hge_M := bindIterate_succ_ge_step μ P (k := M) (total := m (n + 1) + 1) (by omega)
    exact hA_le.trans hge_M
  refine negligible_of_eventually_le
    ((hsecure B).comp_of_polynomial_bound
      (GeneratorReindex.parameter_tendsto m)
      (hm.polynomiallyBounded.comp (PolynomiallyBounded.id.add (.const 1)))
      (Eventually.of_forall fun M => (GeneratorReindex.lt_length_succ_parameter hge M).le))
    ((eventually_ge_atTop (m 0)).mono fun M hM => hred M hM)

/-! ### Post-Quantum Yao Hardness Amplification -/

private theorem inv_two_mul_le_one {m : ℕ} (hm : 0 < m) : 1 / (2 * (m : ℝ)) ≤ 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_le_one_of_le₀ (by linarith) (by positivity)

private theorem pow_one_sub_inv_two_mul_le {q : ℕ} (hq : 0 < q) (r : ℕ) :
    (1 - 1 / (2 * (q : ℝ))) ^ (2 * q * r) ≤ (1 / 2 : ℝ) ^ r := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hα1 : 1 / (2 * (q : ℝ)) ≤ 1 := inv_two_mul_le_one hq
  have hbase : (1 - 1 / (2 * (q : ℝ))) ^ (2 * q) ≤ 1 / 2 := by
    have h := Real.one_sub_pow_le_one_div_one_add_mul (by positivity) hα1 (2 * q)
    have hmul : ((2 * q : ℕ) : ℝ) * (1 / (2 * (q : ℝ))) = 1 := by push_cast; field_simp
    rw [hmul] at h
    have hrhs : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
    rwa [hrhs] at h
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hα1) _) hbase r

private theorem pow_one_sub_le_inv_two_mul {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    (1 - 1 / (2 * (m : ℝ))) ^ (4 * q * m) ≤ 1 / (2 * (q : ℝ)) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h := Real.one_sub_pow_le_one_div_one_add_mul (by positivity) (inv_two_mul_le_one hm)
    (4 * q * m)
  have hmul : ((4 * q * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) = 2 * (q : ℝ) := by
    push_cast; field_simp; ring
  rw [hmul] at h
  exact h.trans (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left zero_le_one))

private theorem yao_real_bound {n q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    {famProb invProb gProb : ENNReal} (hinv_top : invProb ≠ ⊤) (hg_top : gProb ≠ ⊤)
    (hpar : famProb ≤ gProb ^ (2 * q * (n + 1)) +
      (2 * q * (n + 1) : ℕ) * ENNReal.ofReal (1 / (2 * ((2 * q * (n + 1) * p : ℕ) : ℝ))))
    (hgood : gProb ≤ invProb +
      (1 - ENNReal.ofReal (1 / (2 * ((2 * q * (n + 1) * p : ℕ) : ℝ)))) ^
        (4 * q * (2 * q * (n + 1) * p)))
    (hweak : invProb.toReal < 1 - 1 / (q : ℝ))
    (hgeom : ((1 / 2 : ℝ≥0) ^ n : ℝ) ≤ 1 / (p : ℝ)) :
    famProb.toReal ≤ 1 / (p : ℝ) := by
  let k : ℕ := 2 * q * (n + 1)
  let m_np : ℕ := k * p
  have hk_pos : 0 < k := Nat.mul_pos (Nat.mul_pos (by decide) hq) (Nat.succ_pos n)
  have hm_pos : 0 < m_np := Nat.mul_pos hk_pos hp
  let θ : ℝ := 1 / (2 * (m_np : ℝ))
  have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_le_one : θ ≤ 1 := inv_two_mul_le_one hm_pos
  let c : ENNReal := ENNReal.ofReal θ
  have h1mc_top : (1 - c) ^ (4 * q * m_np) ≠ ⊤ :=
    ENNReal.pow_ne_top (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have hgood_real : gProb.toReal ≤ invProb.toReal + (1 - θ) ^ (4 * q * m_np) := by
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hinv_top, h1mc_top⟩) hgood
    rwa [ENNReal.toReal_add hinv_top h1mc_top, ENNReal.toReal_pow, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hθ_nonneg, ENNReal.toReal_ofReal (sub_nonneg.mpr hθ_le_one)] at hle
  have ht_pow : (1 - θ) ^ (4 * q * m_np) ≤ 1 / (2 * (q : ℝ)) :=
    pow_one_sub_le_inv_two_mul hq hm_pos
  have hgood_lt : gProb.toReal ≤ 1 - 1 / (2 * (q : ℝ)) :=
    hgood_real.trans ((add_le_add hweak.le ht_pow).trans_eq (by ring))
  have hgood_pow_le : gProb.toReal ^ k ≤ (1 / 2 : ℝ) ^ (n + 1) :=
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hgood_lt k).trans
      (pow_one_sub_inv_two_mul_le hq (n + 1))
  have hk_top : (k : ENNReal) * c ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) ENNReal.ofReal_ne_top
  have hg_pow_top : gProb ^ k ≠ ⊤ := ENNReal.pow_ne_top hg_top
  have hpar_real : famProb.toReal ≤ gProb.toReal ^ k + (k : ℝ) * θ := by
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg_pow_top, hk_top⟩) hpar
    rwa [ENNReal.toReal_add hg_pow_top hk_top, ENNReal.toReal_pow,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hθ_nonneg] at hle
  have hk_θ : (k : ℝ) * θ = 1 / (2 * (p : ℝ)) := by
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    dsimp [θ, m_np]; push_cast; field_simp
  have hgeom_w : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / (2 * (p : ℝ)) := by
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hgeom) (by norm_num)).trans_eq (by ring)
  exact hpar_real.trans ((add_le_add (hgood_pow_le.trans hgeom_w) hk_θ.le).trans_eq (by ring))

private theorem negligible_of_eventually_le_inv_pow {ε : ℕ → ℝ≥0}
    (h : ∀ deg : ℕ, ∀ᶠ n in atTop, (ε n : ℝ) ≤ 1 / (((n + 1) ^ (deg + 1) : ℕ) : ℝ)) :
    Negligible ε := by
  apply negligible_iff_coe.mpr fun deg => ?_
  have hzero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hzero
  filter_upwards [h deg] with n hn
  have h1 : (n : ℝ) ^ deg ≤ ((n + 1 : ℕ) : ℝ) ^ deg := by gcongr; exact_mod_cast Nat.le_succ n
  refine (mul_le_mul h1 hn (by positivity) (by positivity)).trans_eq ?_
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast; rw [pow_succ]; field_simp

private theorem computable_plantedImage_aux {α : Type} {input : α ↪ List Bool}
    {k w : ℕ → ℕ} {f : List Bool → List Bool}
    {n j : α → ℕ} {y Z : α → List Bool}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hf : ComputableInPolyTime f encBits encBits)
    (hn : ComputableInPolyTime n input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hy : ComputableInPolyTime y input encBits)
    (hZ : ComputableInPolyTime Z input encBits) :
    ComputableInPolyTime
      (fun a => OneWayAmplification.plantedImage k w f (n a) (j a) (y a) (Z a))
      input encBits := by
  unfold OneWayAmplification.plantedImage
  apply ComputableInPolyTime.flatMapToBitsWithInput
    (ComputableInPolyTime.range.comp (hk.comp hn))
  have hfst := ComputableInPolyTime.fst input encUnary
  have hsnd := ComputableInPolyTime.snd input encUnary
  have hrow := ComputableInPolyTime.bitsRowWithInput
    ((hw.comp hn).comp hfst) hsnd (hZ.comp hfst)
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_beq' hsnd (hj.comp hfst))
    (hy.comp hfst) (hf.comp hrow)

/-- **Post-Quantum Yao Hardness Amplification**: every post-quantum weak one-way function
(`WeakQuantumOWF`) yields a post-quantum strong one-way function (`QuantumOWF`). -/
theorem WeakQuantumOWF.exists_quantumOWF (W0 : WeakQuantumOWF) : Nonempty QuantumOWF := by
  classical
  obtain ⟨W, outLen, hlen, houtLen⟩ := W0.exists_fixedOutputLength
  let g := W.f
  let q := W.q
  have hq_pos := W.q_pos
  let w (n : ℕ) : ℕ := n + 1
  let k (n : ℕ) : ℕ := 2 * q.eval (w n) * w n
  let m (n : ℕ) : ℕ := k n * w n
  have hk_pos (n : ℕ) : 0 < k n :=
    Nat.mul_pos (Nat.mul_pos (by decide) (hq_pos (w n))) (Nat.succ_pos n)
  have hm_ge (n : ℕ) : n + 1 ≤ m n := Nat.le_mul_of_pos_left (w n) (hk_pos n)
  have hw_pt : ComputableInPolyTime w encUnary encUnary :=
    ComputableInPolyTime.unary_add' .id' (.const 1)
  have hq_pt : ComputableInPolyTime (fun N => q.eval N) encUnary encUnary :=
    ComputableInPolyTime.unary_eval q
  have hk_pt : ComputableInPolyTime k encUnary encUnary :=
    ((ComputableInPolyTime.const 2).unary_mul' (hq_pt.comp hw_pt)).unary_mul' hw_pt
  have hm_pt : ComputableInPolyTime m encUnary encUnary := hk_pt.unary_mul' hw_pt
  let core := OneWayAmplification.parallelCore k w g
  have hcore_pt : ComputableInPolyTime (fun p : ℕ × List Bool => core p.1 p.2)
      (encPair encUnary encBits) encBits := by
    unfold core OneWayAmplification.parallelCore
    have hfst := ComputableInPolyTime.fst encUnary encBits
    have hsnd := ComputableInPolyTime.snd encUnary encBits
    apply ComputableInPolyTime.flatMapToBitsWithInput
      (ComputableInPolyTime.range.comp (hk_pt.comp hfst))
    have hfst2 := ComputableInPolyTime.fst (encPair encUnary encBits) encUnary
    have hsnd2 := ComputableInPolyTime.snd (encPair encUnary encBits) encUnary
    have hrow := ComputableInPolyTime.bitsRowWithInput
      ((hw_pt.comp hfst).comp hfst2) hsnd2 (hsnd.comp hfst2)
    exact W.polyTime_f.comp hrow
  apply reindex_quantumOWF hm_pt hm_ge hcore_pt
  intro A
  refine negligible_of_eventually_le_inv_pow fun deg => ?_
  let p (n : ℕ) : ℕ := (n + 1) ^ (deg + 1)
  have hp_pos (n : ℕ) : 0 < p n := by dsimp [p]; positivity
  let t (n : ℕ) : ℕ := 4 * q.eval (w n) * (k n * p n)
  have ht_pt : ComputableInPolyTime t encUnary encUnary :=
    ((ComputableInPolyTime.const 4).unary_mul' (hq_pt.comp hw_pt)).unary_mul'
      (hk_pt.unary_mul' ((ComputableInPolyTime.unary_pow (deg + 1)).comp hw_pt))
  -- Build the single-block QPT inverter `B_inv` via `ClassicalQPT.evalLoop`.
  let dec := Decoder.unary.pair Decoder.bits
  have hdec1 : ComputableInPolyTime (fun z => (dec.decode z).1) encBits encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp dec.computableInPolyTime
  have hdec2 : ComputableInPolyTime (fun z => (dec.decode z).2) encBits encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp dec.computableInPolyTime
  have hn_pt : ComputableInPolyTime (fun z => (dec.decode z).1 - 1) encBits encUnary :=
    ComputableInPolyTime.unary_sub.comp (hdec1.prod (.const 1))
  let stEnc := encPair encUnary encBits
  let count (z : List Bool) : ℕ := t ((dec.decode z).1 - 1) * k ((dec.decode z).1 - 1)
  have hcount : ComputableInPolyTime count encBits encUnary :=
    (ht_pt.comp hn_pt).unary_mul' (hk_pt.comp hn_pt)
  let init (_ : List Bool) : ℕ × List Bool := (0, [])
  have hinit : ComputableInPolyTime init encBits stEnc :=
    (ComputableInPolyTime.const 0).prod (.const [])
  let prepQuery (p0 : List Bool × (ℕ × List Bool)) : ProbComp (List Bool × (ℕ × List Bool)) := do
    let n := (dec.decode p0.1).1 - 1
    let y := (dec.decode p0.1).2
    let j := p0.2.1 % k n
    let Z ← BitString.sampleList (m n)
    pure (encPair encUnary encBits (n, OneWayAmplification.plantedImage k w g n j y Z), p0.2)
  have hprep : IsPPTOn (encPair encBits stEnc) (encPair encBits stEnc) prepQuery := by
    let E1 := encPair encBits stEnc
    have hz := ComputableInPolyTime.fst encBits stEnc
    have hst := ComputableInPolyTime.snd encBits stEnc
    have hn := hn_pt.comp hz
    have hsamp := (hm_pt.comp hn).sampleList
    have hfst2 := ComputableInPolyTime.fst E1 encBits
    have hZ := ComputableInPolyTime.snd E1 encBits
    have hz2 := hz.comp hfst2
    have hst2 := hst.comp hfst2
    have hn2 := hn.comp hfst2
    have hy2 := hdec2.comp hz2
    have hstep2 := (ComputableInPolyTime.fst encUnary encBits).comp hst2
    have hj2 := hstep2.unary_mod' (hk_pt.comp hn2)
    have hplant := computable_plantedImage_aux hk_pt hw_pt W.polyTime_f hn2 hj2 hy2 hZ
    have hq := ComputableInPolyTime.encoding_comp (hn2.prod hplant)
    exact hsamp.bind_with (hq.prod hst2).isPPTOn
  let update (p0 : (List Bool × (ℕ × List Bool)) × List Bool) : ProbComp (ℕ × List Bool) :=
    let n := (dec.decode p0.1.1).1 - 1
    let y := (dec.decode p0.1.1).2
    let st := p0.1.2
    let j := st.1 % k n
    let cand := BitString.listRow (w n) j p0.2
    pure (st.1 + 1, if g cand == y then cand else st.2)
  have hupd : IsPPTOn (encPair (encPair encBits stEnc) encBits) stEnc update := by
    let E1 := encPair encBits stEnc
    have h1 := ComputableInPolyTime.fst E1 encBits
    have hz := (ComputableInPolyTime.fst encBits stEnc).comp h1
    have hst := (ComputableInPolyTime.snd encBits stEnc).comp h1
    have hout := ComputableInPolyTime.snd E1 encBits
    have hn := hn_pt.comp hz
    have hy := hdec2.comp hz
    have hstep := (ComputableInPolyTime.fst encUnary encBits).comp hst
    have hbest := (ComputableInPolyTime.snd encUnary encBits).comp hst
    have hj := hstep.unary_mod' (hk_pt.comp hn)
    have hcand : ComputableInPolyTime
        (fun p0 : (List Bool × (ℕ × List Bool)) × List Bool =>
          BitString.listRow (w ((dec.decode p0.1.1).1 - 1))
            (p0.1.2.1 % k ((dec.decode p0.1.1).1 - 1)) p0.2)
        (encPair E1 encBits) encBits :=
      ComputableInPolyTime.bitsRowWithInput (hw_pt.comp hn) hj hout
    have hnext : ComputableInPolyTime
        (fun p0 : (List Bool × (ℕ × List Bool)) × List Bool =>
          if g (BitString.listRow (w ((dec.decode p0.1.1).1 - 1))
              (p0.1.2.1 % k ((dec.decode p0.1.1).1 - 1)) p0.2) == (dec.decode p0.1.1).2
          then BitString.listRow (w ((dec.decode p0.1.1).1 - 1))
            (p0.1.2.1 % k ((dec.decode p0.1.1).1 - 1)) p0.2
          else p0.1.2.2)
        (encPair E1 encBits) encBits := by
      have hg' : ComputableInPolyTime
          (fun p0 : (List Bool × (ℕ × List Bool)) × List Bool =>
            g (BitString.listRow (w ((dec.decode p0.1.1).1 - 1))
              (p0.1.2.1 % k ((dec.decode p0.1.1).1 - 1)) p0.2))
          (encPair E1 encBits) encBits := W.polyTime_f.comp hcand
      have hy' : ComputableInPolyTime
          (fun p0 : (List Bool × (ℕ × List Bool)) × List Bool => (dec.decode p0.1.1).2)
          (encPair E1 encBits) encBits := hy
      have hbest' : ComputableInPolyTime
          (fun p0 : (List Bool × (ℕ × List Bool)) × List Bool => p0.1.2.2)
          (encPair E1 encBits) encBits := hbest
      exact (ComputableInPolyTime.beq hg' hy').ite hcand hbest'
    exact ((hstep.unary_add' (.const 1)).prod hnext).isPPTOn
  let finish (p0 : List Bool × (ℕ × List Bool)) : List Bool := p0.2.2
  have hfin : ComputableInPolyTime finish (encPair encBits stEnc) encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.snd encBits stEnc)
  let inv (z : List Bool) (i : ℕ) (st : ℕ × List Bool) : Prop :=
    st.1 = i ∧ st.2.length ≤ w ((dec.decode z).1 - 1)
  have hinv_init (z : List Bool) : inv z 0 (init z) := ⟨rfl, Nat.zero_le _⟩
  have hinv_step (z : List Bool) (i : ℕ) (st : ℕ × List Bool) (_hi : i < count z)
      (hst : inv z i st) (q0 : List Bool) (aux : ℕ × List Bool)
      (hqa : (q0, aux) ∈ (ProbComp.eval (prepQuery (z, st))).support)
      (ans : List Bool) (st' : ℕ × List Bool)
      (hnext : st' ∈ (ProbComp.eval (update ((z, aux), ans))).support) :
      inv z (i + 1) st' := by
    dsimp only [prepQuery] at hqa
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hqa
    obtain ⟨Z, -, hZ⟩ := hqa
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hZ
    obtain ⟨-, rfl⟩ := hZ
    dsimp only [update] at hnext
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
    subst hnext
    refine ⟨by simp [hst.1], ?_⟩
    split_ifs
    · exact (BitString.length_listRow _ _ _).le
    · exact hst.2
  have hbound_st : ComputableInPolyTime
      (fun z : List Bool => 2 * count z + 1 + w ((dec.decode z).1 - 1)) encBits encUnary :=
    (((ComputableInPolyTime.const 2).unary_mul' hcount).unary_add' (.const 1)).unary_add'
      (hw_pt.comp hn_pt)
  obtain ⟨cS, dS, hpbS⟩ := exists_poly_bound hbound_st
  have hinv_bound (z : List Bool) (i : ℕ) (st : ℕ × List Bool) (hi : i ≤ count z)
      (hst : inv z i st) : (stEnc st).length ≤ cS * (z.length + 1) ^ dS := by
    have h1 := hpbS z
    rw [encBits_apply] at h1
    rw [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    have h2 : 2 * st.1 + 1 + st.2.length ≤ 2 * count z + 1 + w ((dec.decode z).1 - 1) := by
      have := hst.1; have := hst.2; omega
    exact h2.trans h1
  let B_inv : ClassicalQPT :=
    A.evalLoop count hcount init hinit prepQuery hprep update hupd finish hfin
      inv hinv_init hinv_step cS dS hinv_bound
  have hweak_w : ∀ᶠ n in atTop,
      (((BitString.uniformList (w n)).bind fun x =>
        (B_inv.eval (encPair encUnary encBits (w n, g x))).map fun x' =>
          decide (g x' = g x)) true).toReal <
        1 - 1 / ((q.eval (w n) : ℕ) : ℝ) :=
    (Filter.tendsto_add_atTop_nat 1).eventually (W.weakOneWay B_inv)
  have hgeom : ∀ᶠ n in atTop, ((1 / 2 : ℝ≥0) ^ n : ℝ) ≤ 1 / (p n : ℝ) :=
    (negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)).eventually_le_inv_polynomial
      ((PolynomiallyBounded.id.add (.const 1)).pow (deg + 1)) hp_pos
  filter_upwards [hweak_w, hgeom] with n hn_weak hn_geom
  let c : ENNReal := ENNReal.ofReal (1 / (2 * ((k n * p n : ℕ) : ℝ)))
  let slotDist (j : ℕ) (x : List Bool) : PMF (List Bool) :=
    (BitString.uniformList (m n)).bind fun Z =>
      (A.eval (encPair encUnary encBits (n,
        OneWayAmplification.plantedImage k w g n j (g x) Z))).map fun out =>
          BitString.listRow (w n) j out
  let good (x : List Bool) : Bool :=
    decide (∃ j < k n, c ≤ ((slotDist j x).map fun cand => decide (g cand = g x)) true)
  -- Bound 1: `famProb ≤ gProb ^ (k n) + k n * c`.
  have hpar_le :
      (((BitString.uniformList (m n)).bind fun X =>
        (A.eval (encPair encUnary encBits (n, core n X))).map fun out =>
          decide (core n (out.take (m n)) = core n X)) true) ≤
      (((BitString.uniformList (w n)).map good) true) ^ (k n) + (k n : ENNReal) * c := by
    let joint : PMF (List Bool × List Bool) :=
      (BitString.uniformList (m n)).bind fun X =>
        (A.eval (encPair encUnary encBits (n, core n X))).map fun out => (X, out)
    let E (p0 : List Bool × List Bool) : Bool :=
      decide (core n (p0.2.take (m n)) = core n p0.1)
    let E₀ (p0 : List Bool × List Bool) : Bool :=
      (List.range (k n)).all fun j => good (BitString.listRow (w n) j p0.1)
    let F_ev (j : ℕ) (p0 : List Bool × List Bool) : Bool :=
      !good (BitString.listRow (w n) j p0.1) &&
        decide (g (BitString.listRow (w n) j p0.2) = g (BitString.listRow (w n) j p0.1))
    have hjoint_map (H : List Bool × List Bool → Bool) :
        (joint.map H) true =
          ((BitString.uniformList (m n)).bind fun X =>
            (A.eval (encPair encUnary encBits (n, core n X))).map fun out => H (X, out)) true := by
      simp [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hsplit : ∀ p0 ∈ joint.support, E p0 = true →
        E₀ p0 = true ∨ ((List.range (k n)).any fun j => F_ev j p0) = true := by
      rintro ⟨X, out⟩ _ hE
      by_cases h0 : E₀ (X, out) = true
      · exact Or.inl h0
      · right
        obtain ⟨j, hj_mem, hj_bad⟩ := List.all_eq_false.mp (Bool.eq_false_iff.mpr h0)
        rw [List.any_eq_true]
        refine ⟨j, hj_mem, ?_⟩
        have hE' : core n out = core n X := by
          dsimp only [core]
          rw [← OneWayAmplification.parallelCore_take k w g n out]
          exact decide_eq_true_eq.mp hE
        have hrow_eq := OneWayAmplification.parallelCore_eq_imp_row_eq hlen hE'
          (List.mem_range.mp hj_mem)
        simp only [F_ev, Bool.eq_false_iff.mpr hj_bad, Bool.not_false, Bool.true_and,
          decide_eq_true_eq]
        exact hrow_eq
    have hle1 : (joint.map E) true ≤
        (joint.map E₀) true + ∑ j ∈ Finset.range (k n), (joint.map (F_ev j)) true :=
      (PMF.map_true_le_add joint hsplit).trans
        (add_le_add_right (PMF.map_any_range_true_le_sum joint (k n) F_ev) _)
    have hE0_eq : (joint.map E₀) true =
        (((BitString.uniformList (w n)).map good) true) ^ (k n) := by
      rw [hjoint_map E₀]
      have hbind : ((BitString.uniformList (m n)).bind fun X =>
          (A.eval (encPair encUnary encBits (n, core n X))).map fun out => E₀ (X, out)) =
        (BitString.uniformList (k n * w n)).map fun X =>
          (List.range (k n)).all fun j => good (BitString.listRow (w n) j X) := by
        simp only [E₀, m, PMF.map, Function.comp_def, PMF.bind_const]
      rw [hbind, BitString.uniformList_all_listRow_true]
    have hF_le : ∀ j ∈ Finset.range (k n), (joint.map (F_ev j)) true ≤ c := by
      intro j hj
      have hj_lt : j < k n := Finset.mem_range.mp hj
      rw [hjoint_map (F_ev j)]
      have hplanted :
          ((BitString.uniformList (m n)).bind fun X =>
            (A.eval (encPair encUnary encBits (n, core n X))).map fun out => F_ev j (X, out)) =
          (BitString.uniformList (w n)).bind fun x =>
            (slotDist j x).map fun cand => !good x && decide (g cand = g x) := by
        dsimp only [m]
        conv_lhs => rw [← BitString.uniformList_replaceRow (w n) (k n) ⟨j, hj_lt⟩, PMF.bind_bind]
        refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
        have hx_len : x.length = w n := BitString.length_of_mem_support_uniformList hx
        rw [PMF.bind_map]
        dsimp only [slotDist, m]
        rw [PMF.map_bind]
        refine PMF.bind_congr_on_support _ _ _ fun Z _ => ?_
        dsimp only [Function.comp_apply, F_ev, core]
        simp only [OneWayAmplification.parallelCore_replaceRow g n j hx_len Z,
          BitString.listRow_replaceRow hx_len Z hj_lt, PMF.map_comp]
        rfl
      rw [hplanted]
      refine PMF.bind_apply_le_on_support _ fun x _ => ?_
      by_cases hgx : good x = true
      · simp [hgx]
      · have hgf : good x = false := Bool.eq_false_iff.mpr hgx
        simpa [hgf] using le_of_not_ge fun hlt =>
          decide_eq_false_iff_not.mp hgf ⟨j, hj_lt, hlt⟩
    have hsum_le : ∑ j ∈ Finset.range (k n), (joint.map (F_ev j)) true ≤ (k n : ENNReal) * c := by
      simpa using Finset.sum_le_sum hF_le
    rw [← hjoint_map E]
    exact hle1.trans (by rw [hE0_eq]; exact add_le_add_right hsum_le _)
  -- Bound 2: `gProb ≤ invProb + (1 - c) ^ (t n)`.
  have hgood_le :
      (((BitString.uniformList (w n)).map good) true) ≤
        (((BitString.uniformList (w n)).bind fun x =>
          (B_inv.eval (encPair encUnary encBits (w n, g x))).map fun x' =>
            decide (g x' = g x)) true) + (1 - c) ^ (t n) := by
    let joint : PMF (List Bool × List Bool) :=
      (BitString.uniformList (w n)).bind fun x =>
        (B_inv.eval (encPair encUnary encBits (w n, g x))).map fun x' => (x, x')
    let G_ev (p0 : List Bool × List Bool) : Bool := good p0.1
    let S_ev (p0 : List Bool × List Bool) : Bool := decide (g p0.2 = g p0.1)
    let R_ev (p0 : List Bool × List Bool) : Bool := good p0.1 && !decide (g p0.2 = g p0.1)
    have hjoint_map (H : List Bool × List Bool → Bool) :
        (joint.map H) true =
          ((BitString.uniformList (w n)).bind fun x =>
            (B_inv.eval (encPair encUnary encBits (w n, g x))).map fun x' => H (x, x')) true := by
      simp [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hsplit : ∀ p0 ∈ joint.support, G_ev p0 = true → S_ev p0 = true ∨ R_ev p0 = true := by
      rintro ⟨x, x'⟩ _ hG
      by_cases hS : S_ev (x, x') = true
      · exact Or.inl hS
      · exact Or.inr (by simp [G_ev, R_ev, S_ev, hG, Bool.eq_false_iff.mpr hS])
    have hG_eq : (joint.map G_ev) true = ((BitString.uniformList (w n)).map good) true := by
      rw [hjoint_map G_ev]
      simp only [G_ev, PMF.map, Function.comp_def, PMF.bind_const]
    have hR_le : (joint.map R_ev) true ≤ (1 - c) ^ (t n) := by
      rw [hjoint_map R_ev]
      refine PMF.bind_apply_le_on_support _ fun x _ => ?_
      by_cases hgx : good x = true
      · obtain ⟨jStar, hjStar_lt, hjStar_c⟩ := of_decide_eq_true hgx
        let z := encPair encUnary encBits (w n, g x)
        have hBz := ClassicalQPT.eval_evalLoop A count hcount init hinit prepQuery hprep update
          hupd finish hfin inv hinv_init hinv_step cS dS hinv_bound z
        have hdec_z : dec.decode z = (w n, g x) := dec.decode_enc (w n, g x)
        have hcnt : count z = t n * k n := by dsimp only [count]; rw [hdec_z]; simp [w]
        let μ (s : ℕ) : PMF (List Bool) := slotDist (s % k n) x
        let P (cand : List Bool) : Bool := decide (g cand = g x)
        have hstep_eq :
            (fun st : ℕ × List Bool =>
              (ProbComp.eval (prepQuery (z, st))).bind fun qa =>
                (A.eval qa.1).bind fun ans => ProbComp.eval (update ((z, qa.2), ans))) =
            (fun st : ℕ × List Bool =>
              (μ st.1).map fun cand => (st.1 + 1, if P cand then cand else st.2)) := by
          funext st
          dsimp only [prepQuery, update, μ, slotDist, P]
          simp only [hdec_z, w, Nat.add_sub_cancel, ProbComp.eval_bind, BitString.eval_sampleList,
            ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
          congr 1; funext Z
          rw [PMF.map_comp]
          simp only [PMF.map, beq_iff_eq, decide_eq_true_eq]
          rfl
        have hRx :
            ((B_inv.eval z).map fun x' => R_ev (x, x')) true =
            ((bindIterate (t n * k n)
              (fun st : ℕ × List Bool =>
                (μ st.1).map fun cand => (st.1 + 1, if P cand then cand else st.2)) (0, [])).map
              fun st => !P st.2) true := by
          rw [hBz, hstep_eq, hcnt, PMF.map_comp]
          congr 2; funext st
          simp [Function.comp_apply, R_ev, hgx, finish, P]
        rw [hRx]
        refine bindIterate_fail_le_pow μ P hjStar_lt (1 - c) (fun r => ?_) (t n)
        have hmod : (r * k n + jStar) % k n = jStar := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjStar_lt]
        dsimp only [μ]; rw [hmod, PMF.map_not_true]
        exact tsub_le_tsub_left hjStar_c 1
      · simp [R_ev, Bool.eq_false_iff.mpr hgx]
    have h1 := PMF.map_true_le_add joint hsplit
    rw [hG_eq, hjoint_map S_ev] at h1
    exact h1.trans (add_le_add_right hR_le _)
  -- Combine both bounds via `yao_real_bound`.
  exact yao_real_bound (hq_pos (w n)) (hp_pos n)
    (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    hpar_le hgood_le hn_weak hn_geom

end Papers.arxiv_2506_19542
