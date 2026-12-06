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

public import Papers.arxiv_2506_19542.Primitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Probability.PMF.Bind

/-!
# Reset-Based Classical-Loop Combinators for Uniform QPT Algorithms

This module provides reusable classical-control combinators for `ClassicalQPT` algorithms:
embedding classical strict-PPT `ProbComp` samplers into `ClassicalQPT`, pre-sampling inputs with
classical PPT samplers, and executing a polynomially bounded adaptive loop of sequential queries
to a `ClassicalQPT` subroutine while resetting the quantum workspace to `|0…0⟩` between calls.

## Main definitions

* `ClassicalQPT.ofProbComp`: embed any classical strict-PPT sampler
  `List Bool → ProbComp (List Bool)` into `ClassicalQPT` using `0` qubits.
* `ClassicalQPT.bindProb`: run a classical PPT sampler `prep x` and feed its output into a
  `ClassicalQPT` algorithm.
* `ClassicalQPT.evalLoop`: run `count x` adaptive iterations of `prepQuery → A → reset → update`,
  keeping quantum register width polynomial in `|x|` via `resetRange` between calls.

## Main results

* `IsPPTOn.exists_output_length_bound`: every classical strict-PPT program has polynomially
  bounded encoded output lengths on its support.
* `ClassicalQPT.eval_ofProbComp`, `ClassicalQPT.eval_bindProb`, `ClassicalQPT.eval_evalLoop`:
  exact `PMF` semantics for each combinator.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

/-! ### Support and Output-Length Bounds for Classical Strict-PPT Programs -/

/-- The support of `ProbOracleComp.sample p` over any oracle coincides with
`(ProbComp.eval p).support`. -/
theorem mem_support_sample_iff {α : Type} (p : ProbComp α) (a : α) :
    a ∈ OracleComp.support (ProbOracleComp.sample
      (spec := fun _ : DeviceOp × List Bool => List Bool) p) ↔
    a ∈ (ProbComp.eval p).support := by
  have h1 : OracleComp.support (ProbOracleComp.sample
      (spec := fun _ : DeviceOp × List Bool => List Bool) p) = OracleComp.support p := by
    unfold ProbOracleComp.sample OracleComp.support
    rw [OracleComp.supportWith_substitute]
    congr 1; funext q
    exact OracleComp.supportWith_query (fun _ => Set.univ) (Sum.inl q)
  have h2 : (ProbComp.eval p).support = OracleComp.support p := by
    change (OracleComp.evalWith ProbComp.unifOracle p).support = _
    rw [OracleComp.support_evalWith]
    congr 1; funext n
    ext i
    simp [ProbComp.unifOracle]
  rw [h1, h2]

/-- Every classical strict-PPT program has polynomially bounded encoded output length on its
support. -/
theorem IsPPTOn.exists_output_length_bound {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {p : α → ProbComp β}
    (hp : IsPPTOn encIn encOut p) :
    ∃ c d : ℕ, ∀ a b, b ∈ (ProbComp.eval (p a)).support →
      (encOut b).length ≤ c * ((encIn a).length + 1) ^ d := by
  have ho : IsOraclePPTOn (Operation := DeviceOp) encIn encOut
      (fun a => ProbOracleComp.sample (p a)) := hp.isOraclePPTOn
  obtain ⟨c, d, hcd⟩ := ho.length_le
  refine ⟨c, d, fun a b hb => ?_⟩
  have hmem : (b, zeroDevice 0) ∈ (ProbOracleComp.runWith (qHandler 0)
      (ProbOracleComp.sample (p a)) (zeroDevice 0)).support := by
    rw [ProbOracleComp.runWith_sample, PMF.mem_support_iff, PMF.map_apply]
    intro h0
    have hb0 := (tsum_eq_zero_iff.mp h0) b
    simp only [ite_true] at hb0
    exact (PMF.mem_support_iff (ProbComp.eval (p a)) b).mp hb hb0
  exact hcd a _ (qHandler 0) (zeroDevice 0) (zeroDevice 0) b hmem

/-! ### Classical PPT Embedding and Pre-Sampling -/

/-- Embed any classical strict-PPT sampler `p : List Bool → ProbComp (List Bool)` into
`ClassicalQPT` with zero qubits. -/
def ClassicalQPT.ofProbComp (p : List Bool → ProbComp (List Bool))
    (hp : IsPPTOn encBits encBits p) : ClassicalQPT where
  width := fun _ => 0
  program x := ProbOracleComp.sample (p x)
  polyTime_width := ComputableInPolyTime.const 0
  oraclePPT := hp.isOraclePPTOn

/-- Exact output distribution of `ClassicalQPT.ofProbComp`. -/
@[simp] theorem ClassicalQPT.eval_ofProbComp (p : List Bool → ProbComp (List Bool))
    (hp : IsPPTOn encBits encBits p) (x : List Bool) :
    (ClassicalQPT.ofProbComp p hp).eval x = ProbComp.eval (p x) := by
  rw [ClassicalQPT.eval_eq]
  change (ProbOracleComp.runWith (qHandler 0) (ProbOracleComp.sample (p x))
    (zeroDevice 0)).map Prod.fst = ProbComp.eval (p x)
  rw [ProbOracleComp.runWith_sample, PMF.map_comp]
  have hid : (Prod.fst ∘ fun y : List Bool => (y, zeroDevice 0)) = id := rfl
  rw [hid, PMF.map_id]

/-- Sample an input `y ← prep x` using a classical strict-PPT sampler and feed it into a
`ClassicalQPT` algorithm `Q`. -/
noncomputable def ClassicalQPT.bindProb (Q : ClassicalQPT)
    (prep : List Bool → ProbComp (List Bool))
    (hprep : IsPPTOn encBits encBits prep) : ClassicalQPT :=
  let hlen := IsPPTOn.exists_output_length_bound hprep
  let c1 := Classical.choose hlen
  let d1 := Classical.choose (Classical.choose_spec hlen)
  let hpb := exists_poly_bound Q.polyTime_width
  let c2 := Classical.choose hpb
  let d2 := Classical.choose (Classical.choose_spec hpb)
  let wBound (n : ℕ) : ℕ := c2 * (c1 * (n + 1) ^ d1 + 1) ^ d2
  have hwBound : ComputableInPolyTime wBound encUnary encUnary := by
    have hid := ComputableInPolyTime.id' (encIn := encUnary)
    have h1 : ComputableInPolyTime (fun n => c1 * (n + 1) ^ d1 + 1) encUnary encUnary :=
      ((ComputableInPolyTime.const c1).unary_mul'
        ((ComputableInPolyTime.unary_pow d1).comp (hid.unary_add' (.const 1)))).unary_add'
          (.const 1)
    exact (ComputableInPolyTime.const c2).unary_mul'
      ((ComputableInPolyTime.unary_pow d2).comp h1)
  { width := wBound
    program := fun x => do
      let y ← ProbOracleComp.sample (prep x)
      shiftProgram 0 (Q.width y.length) (Q.program y)
    polyTime_width := hwBound
    oraclePPT := by
      have h1 : IsOraclePPTOn (Operation := DeviceOp) encBits encBits
          (fun x => ProbOracleComp.sample (prep x)) := hprep.isOraclePPTOn
      have h2 : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encBits) encBits
          (fun p : List Bool × List Bool => shiftProgram 0 (Q.width p.2.length) (Q.program p.2)) :=
        isOraclePPTOn_shiftProgram Q.oraclePPT (ComputableInPolyTime.snd encBits encBits)
          (.const 0) (Q.polyTime_width.comp
            (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encBits encBits)))
      exact h1.bind_with h2 }

/-- Exact output distribution of `ClassicalQPT.bindProb`. -/
@[simp] theorem ClassicalQPT.eval_bindProb (Q : ClassicalQPT)
    (prep : List Bool → ProbComp (List Bool))
    (hprep : IsPPTOn encBits encBits prep) (x : List Bool) :
    (Q.bindProb prep hprep).eval x = (ProbComp.eval (prep x)).bind Q.eval := by
  set hlen := IsPPTOn.exists_output_length_bound hprep
  set c1 := Classical.choose hlen
  set d1 := Classical.choose (Classical.choose_spec hlen)
  have h1_le := Classical.choose_spec (Classical.choose_spec hlen)
  set hpb := exists_poly_bound Q.polyTime_width
  set c2 := Classical.choose hpb
  set d2 := Classical.choose (Classical.choose_spec hpb)
  have hw_le : ∀ m, Q.width m ≤ c2 * (m + 1) ^ d2 := fun m => by
    have h := Classical.choose_spec (Classical.choose_spec hpb) m
    rw [encUnary_apply, List.length_replicate] at h
    exact h
  set M := c2 * (c1 * (x.length + 1) ^ d1 + 1) ^ d2
  rw [ClassicalQPT.eval_eq]
  change (ProbOracleComp.runWith (qHandler M)
    (do
      let y ← ProbOracleComp.sample (prep x)
      shiftProgram 0 (Q.width y.length) (Q.program y)) (zeroDevice M)).map Prod.fst = _
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_bind]
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ (ProbComp.eval (prep x)).support
  · congr 1
    dsimp only [Function.comp_apply]
    have hylen : y.length ≤ c1 * (x.length + 1) ^ d1 := h1_le x y hy
    have hfit : 0 + Q.width y.length ≤ M := by
      rw [Nat.zero_add]
      exact le_trans (hw_le y.length) (Nat.mul_le_mul_left c2
        (Nat.pow_le_pow_left (Nat.add_le_add_right hylen 1) d2))
    rw [runWith_shiftProgram_zeroDevice hfit, ClassicalQPT.eval_eq]
  · simp [(PMF.apply_eq_zero_iff _ y).mpr hy]

/-! ### Adaptive Reset-Based Sequential Loop over a `ClassicalQPT` Subroutine -/

/-- Run `count x` adaptive iterations of `prepQuery → A → resetRange → update` starting from
`init x` and post-processing the final state with `finish`, reusing the same polynomial-size
quantum workspace across iterations via `resetRange`. -/
noncomputable def ClassicalQPT.evalLoop {σ τ : Type}
    {stateEnc : σ ↪ List Bool} {auxEnc : τ ↪ List Bool}
    (A : ClassicalQPT)
    (count : List Bool → ℕ) (hcount : ComputableInPolyTime count encBits encUnary)
    (init : List Bool → σ) (hinit : ComputableInPolyTime init encBits stateEnc)
    (prepQuery : List Bool × σ → ProbComp (List Bool × τ))
    (hprep : IsPPTOn (encPair encBits stateEnc) (encPair encBits auxEnc) prepQuery)
    (update : (List Bool × τ) × List Bool → ProbComp σ)
    (hupd : IsPPTOn (encPair (encPair encBits auxEnc) encBits) stateEnc update)
    (finish : List Bool × σ → List Bool)
    (hfin : ComputableInPolyTime finish (encPair encBits stateEnc) encBits)
    (inv : List Bool → ℕ → σ → Prop)
    (hinv_init : ∀ x, inv x 0 (init x))
    (hinv_step : ∀ x i st, i < count x → inv x i st →
      ∀ q aux, (q, aux) ∈ (ProbComp.eval (prepQuery (x, st))).support →
        ∀ ans : List Bool, ∀ st' ∈ (ProbComp.eval (update ((x, aux), ans))).support,
          inv x (i + 1) st')
    (cS dS : ℕ)
    (hinv_bound : ∀ x i st, i ≤ count x → inv x i st →
      (stateEnc st).length ≤ cS * (x.length + 1) ^ dS) : ClassicalQPT :=
  let hlenQ := IsPPTOn.exists_output_length_bound hprep
  let cQ := Classical.choose hlenQ
  let dQ := Classical.choose (Classical.choose_spec hlenQ)
  let hpbA := exists_poly_bound A.polyTime_width
  let cA := Classical.choose hpbA
  let dA := Classical.choose (Classical.choose_spec hpbA)
  let wBound (n : ℕ) : ℕ :=
    cA * (cQ * (2 * n + 1 + cS * (n + 1) ^ dS + 1) ^ dQ + 1) ^ dA
  have hwBound : ComputableInPolyTime wBound encUnary encUnary := by
    have hid := ComputableInPolyTime.id' (encIn := encUnary)
    have hS : ComputableInPolyTime (fun n => cS * (n + 1) ^ dS) encUnary encUnary :=
      (ComputableInPolyTime.const cS).unary_mul'
        ((ComputableInPolyTime.unary_pow dS).comp (hid.unary_add' (.const 1)))
    have hIn : ComputableInPolyTime
        (fun n => 2 * n + 1 + cS * (n + 1) ^ dS + 1) encUnary encUnary :=
      ((((ComputableInPolyTime.const 2).unary_mul' hid).unary_add' (.const 1)).unary_add'
        hS).unary_add' (.const 1)
    have hQ : ComputableInPolyTime
        (fun n => cQ * (2 * n + 1 + cS * (n + 1) ^ dS + 1) ^ dQ + 1) encUnary encUnary :=
      ((ComputableInPolyTime.const cQ).unary_mul'
        ((ComputableInPolyTime.unary_pow dQ).comp hIn)).unary_add' (.const 1)
    exact (ComputableInPolyTime.const cA).unary_mul'
      ((ComputableInPolyTime.unary_pow dA).comp hQ)
  let stepProg (x : List Bool) (st : σ) : WordOracleComp DeviceOp σ := do
    let qa ← ProbOracleComp.sample (prepQuery (x, st))
    let ans ← shiftProgram 0 (A.width qa.1.length) (A.program qa.1)
    resetRange 0 (wBound x.length)
    ProbOracleComp.sample (update ((x, qa.2), ans))
  { width := wBound
    program := fun x =>
      (fun st => finish (x, st)) <$> OracleComp.iterate (count x) (stepProg x) (init x)
    polyTime_width := hwBound
    oraclePPT := by
      have hstep_prep : IsOraclePPTOn (Operation := DeviceOp)
          (encPair encBits stateEnc) (encPair encBits auxEnc)
          (fun p => ProbOracleComp.sample (prepQuery p)) :=
        hprep.isOraclePPTOn
      have hq_pt : ComputableInPolyTime
          (fun p : (List Bool × σ) × (List Bool × τ) => p.2.1)
          (encPair (encPair encBits stateEnc) (encPair encBits auxEnc)) encBits :=
        (ComputableInPolyTime.fst encBits auxEnc).comp
          (ComputableInPolyTime.snd (encPair encBits stateEnc) (encPair encBits auxEnc))
      have hstep_A : IsOraclePPTOn (Operation := DeviceOp)
          (encPair (encPair encBits stateEnc) (encPair encBits auxEnc)) encBits
          (fun p => shiftProgram 0 (A.width p.2.1.length) (A.program p.2.1)) :=
        isOraclePPTOn_shiftProgram A.oraclePPT hq_pt (.const 0)
          (A.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hq_pt))
      have hx_3 : ComputableInPolyTime
          (fun p : ((List Bool × σ) × (List Bool × τ)) × List Bool => p.1.1.1)
          (encPair (encPair (encPair encBits stateEnc) (encPair encBits auxEnc)) encBits)
          encBits :=
        (ComputableInPolyTime.fst encBits stateEnc).comp
          ((ComputableInPolyTime.fst (encPair encBits stateEnc) (encPair encBits auxEnc)).comp
            (ComputableInPolyTime.fst _ _))
      have hstep_reset : IsOraclePPTOn (Operation := DeviceOp)
          (encPair (encPair (encPair encBits stateEnc) (encPair encBits auxEnc)) encBits) encUnit
          (fun p => resetRange 0 (wBound p.1.1.1.length)) :=
        isOraclePPTOn_resetRange (.const 0)
          (hwBound.comp (ComputableInPolyTime.length_bits.comp hx_3))
      have hupd_arg : ComputableInPolyTime
          (fun p : (((List Bool × σ) × (List Bool × τ)) × List Bool) × Unit =>
            ((p.1.1.1.1, p.1.1.2.2), p.1.2))
          (encPair (encPair (encPair (encPair encBits stateEnc) (encPair encBits auxEnc)) encBits)
            encUnit)
          (encPair (encPair encBits auxEnc) encBits) := by
        have hfst : ComputableInPolyTime
            (fun p : (((List Bool × σ) × (List Bool × τ)) × List Bool) × Unit => p.1)
            (encPair (encPair (encPair (encPair encBits stateEnc) (encPair encBits auxEnc)) encBits)
              encUnit)
            (encPair (encPair (encPair encBits stateEnc) (encPair encBits auxEnc)) encBits) :=
          ComputableInPolyTime.fst _ _
        have hx : ComputableInPolyTime
            (fun p : (((List Bool × σ) × (List Bool × τ)) × List Bool) × Unit => p.1.1.1.1)
            (encPair (encPair (encPair (encPair encBits stateEnc) (encPair encBits auxEnc)) encBits)
              encUnit) encBits :=
          hx_3.comp hfst
        have haux : ComputableInPolyTime
            (fun p : (((List Bool × σ) × (List Bool × τ)) × List Bool) × Unit => p.1.1.2.2)
            (encPair (encPair (encPair (encPair encBits stateEnc) (encPair encBits auxEnc)) encBits)
              encUnit) auxEnc :=
          (ComputableInPolyTime.snd encBits auxEnc).comp
            ((ComputableInPolyTime.snd (encPair encBits stateEnc) (encPair encBits auxEnc)).comp
              ((ComputableInPolyTime.fst _ encBits).comp hfst))
        have hans : ComputableInPolyTime
            (fun p : (((List Bool × σ) × (List Bool × τ)) × List Bool) × Unit => p.1.2)
            (encPair (encPair (encPair (encPair encBits stateEnc) (encPair encBits auxEnc)) encBits)
              encUnit) encBits :=
          (ComputableInPolyTime.snd _ encBits).comp hfst
        exact (hx.prod haux).prod hans
      have hstep_upd : IsOraclePPTOn (Operation := DeviceOp)
          (encPair (encPair (encPair (encPair encBits stateEnc) (encPair encBits auxEnc)) encBits)
            encUnit) stateEnc
          (fun p => ProbOracleComp.sample (update ((p.1.1.1.1, p.1.1.2.2), p.1.2))) :=
        hupd.isOraclePPTOn.preprocess hupd_arg
      have hstep : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits stateEnc) stateEnc
          (fun p => stepProg p.1 p.2) :=
        hstep_prep.bind_with (hstep_A.bind_with (hstep_reset.bind_with hstep_upd))
      have hiter := (IsOraclePPTOn.iterateWith_spec
        (Operation := DeviceOp) (input := encBits) (stateEncoding := stateEnc)
        (count := count) (initial := init) (step := stepProg)
        hcount hinit hstep inv hinv_init
        (fun x i st hi hinv next hnext => by
          obtain ⟨qa, hqa, h1⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
          obtain ⟨ans, -, h2⟩ := OracleComp.mem_supportWith_bind_iff.mp h1
          obtain ⟨_, -, h3⟩ := OracleComp.mem_supportWith_bind_iff.mp h2
          exact hinv_step x i st hi hinv qa.1 qa.2
            ((mem_support_sample_iff (prepQuery (x, st)) qa).mp hqa)
            ans next ((mem_support_sample_iff (update ((x, qa.2), ans)) next).mp h3))
        (size := fun x => cS * (x.length + 1) ^ dS)
        (by
          have hS_x : ComputableInPolyTime (fun x : List Bool => cS * (x.length + 1) ^ dS)
              encBits encUnary :=
            ((ComputableInPolyTime.const cS).unary_mul'
              ((ComputableInPolyTime.unary_pow dS).comp
                (ComputableInPolyTime.length_bits.unary_add' (.const 1))))
          exact hS_x.polyBounded)
        hinv_bound).1
      exact hiter.map_with hfin }

/-- Exact `PMF` semantics of `ClassicalQPT.evalLoop`. -/
theorem ClassicalQPT.eval_evalLoop {σ τ : Type}
    {stateEnc : σ ↪ List Bool} {auxEnc : τ ↪ List Bool}
    (A : ClassicalQPT)
    (count : List Bool → ℕ) (hcount : ComputableInPolyTime count encBits encUnary)
    (init : List Bool → σ) (hinit : ComputableInPolyTime init encBits stateEnc)
    (prepQuery : List Bool × σ → ProbComp (List Bool × τ))
    (hprep : IsPPTOn (encPair encBits stateEnc) (encPair encBits auxEnc) prepQuery)
    (update : (List Bool × τ) × List Bool → ProbComp σ)
    (hupd : IsPPTOn (encPair (encPair encBits auxEnc) encBits) stateEnc update)
    (finish : List Bool × σ → List Bool)
    (hfin : ComputableInPolyTime finish (encPair encBits stateEnc) encBits)
    (inv : List Bool → ℕ → σ → Prop)
    (hinv_init : ∀ x, inv x 0 (init x))
    (hinv_step : ∀ x i st, i < count x → inv x i st →
      ∀ q aux, (q, aux) ∈ (ProbComp.eval (prepQuery (x, st))).support →
        ∀ ans : List Bool, ∀ st' ∈ (ProbComp.eval (update ((x, aux), ans))).support,
          inv x (i + 1) st')
    (cS dS : ℕ)
    (hinv_bound : ∀ x i st, i ≤ count x → inv x i st →
      (stateEnc st).length ≤ cS * (x.length + 1) ^ dS)
    (x : List Bool) :
    (A.evalLoop count hcount init hinit prepQuery hprep update hupd finish hfin
      inv hinv_init hinv_step cS dS hinv_bound).eval x =
      (bindIterate (count x) (fun st =>
        (ProbComp.eval (prepQuery (x, st))).bind fun qa =>
          (A.eval qa.1).bind fun ans =>
            ProbComp.eval (update ((x, qa.2), ans))) (init x)).map
        fun st => finish (x, st) := by
  classical
  set hlenQ := IsPPTOn.exists_output_length_bound hprep
  set cQ := Classical.choose hlenQ
  set dQ := Classical.choose (Classical.choose_spec hlenQ)
  have hQ_le := Classical.choose_spec (Classical.choose_spec hlenQ)
  set hpbA := exists_poly_bound A.polyTime_width
  set cA := Classical.choose hpbA
  set dA := Classical.choose (Classical.choose_spec hpbA)
  have hwA_le : ∀ m, A.width m ≤ cA * (m + 1) ^ dA := fun m => by
    have h := Classical.choose_spec (Classical.choose_spec hpbA) m
    rw [encUnary_apply, List.length_replicate] at h
    exact h
  set M := cA * (cQ * (2 * x.length + 1 + cS * (x.length + 1) ^ dS + 1) ^ dQ + 1) ^ dA
  let stepPMF (st : σ) : PMF σ :=
    (ProbComp.eval (prepQuery (x, st))).bind fun qa =>
      (A.eval qa.1).bind fun ans =>
        ProbComp.eval (update ((x, qa.2), ans))
  let stepProg (st : σ) : WordOracleComp DeviceOp σ := do
    let qa ← ProbOracleComp.sample (prepQuery (x, st))
    let ans ← shiftProgram 0 (A.width qa.1.length) (A.program qa.1)
    resetRange 0 M
    ProbOracleComp.sample (update ((x, qa.2), ans))
  have hloop : ∀ k (_hk : k ≤ count x),
      (∀ st ∈ (bindIterate k stepPMF (init x)).support, inv x k st) ∧
      ProbOracleComp.runWith (qHandler M) (OracleComp.iterate k stepProg (init x)) (zeroDevice M) =
        (bindIterate k stepPMF (init x)).map fun st => (st, zeroDevice M) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun st hst => ?_, ?_⟩
      · simp only [bindIterate_zero, PMF.mem_support_iff, PMF.pure_apply] at hst
        have : st = init x := by by_contra hne; exact hst (ite_eq_right hne)
        subst this; exact hinv_init x
      · simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, bindIterate_zero]
    | succ k ih =>
      intro hk
      obtain ⟨hinv_k, hrun_k⟩ := ih (by omega)
      refine ⟨fun st' hst' => ?_, ?_⟩
      · rw [bindIterate_succ, PMF.mem_support_bind_iff] at hst'
        obtain ⟨st, hst, hstep'⟩ := hst'
        dsimp only [stepPMF] at hstep'
        rw [PMF.mem_support_bind_iff] at hstep'
        obtain ⟨qa, hqa, hstep''⟩ := hstep'
        rw [PMF.mem_support_bind_iff] at hstep''
        obtain ⟨ans, -, hupd'⟩ := hstep''
        exact hinv_step x k st (by omega) (hinv_k st hst) qa.1 qa.2 hqa ans st' hupd'
      · rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, hrun_k, PMF.bind_map,
          bindIterate_succ, PMF.map_bind]
        refine pmf_bind_congr_support _ _ _ fun st hst => ?_
        dsimp only [Function.comp_apply, stepProg, stepPMF]
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
          PMF.map_bind]
        refine pmf_bind_congr_support _ _ _ fun qa hqa => ?_
        dsimp only [Function.comp_apply]
        have hst_len : (stateEnc st).length ≤ cS * (x.length + 1) ^ dS :=
          hinv_bound x k st (by omega) (hinv_k st hst)
        have hpair_len : (encPair encBits stateEnc (x, st)).length ≤
            2 * x.length + 1 + cS * (x.length + 1) ^ dS := by
          rw [length_encPair]; dsimp only [encBits, Function.Embedding.coe_refl, id_eq]; omega
        have hqa_len : qa.1.length ≤
            cQ * (2 * x.length + 1 + cS * (x.length + 1) ^ dS + 1) ^ dQ := by
          have h1 := hQ_le (x, st) qa hqa
          have h2 : qa.1.length ≤ (encPair encBits auxEnc qa).length := by
            rw [length_encPair]; dsimp only [encBits, Function.Embedding.coe_refl, id_eq]; omega
          exact le_trans h2 (le_trans h1
            (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (Nat.add_le_add_right hpair_len 1) dQ)))
        have hfit : 0 + A.width qa.1.length ≤ M := by
          rw [Nat.zero_add]
          exact le_trans (hwA_le qa.1.length)
            (Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (Nat.add_le_add_right hqa_len 1) dA))
        rw [ProbOracleComp.runWith_bind,
          ← productDevice_zero (off := 0) (w := A.width qa.1.length) (m := M) hfit,
          runWith_shiftProgram_product (off := 0) (w := A.width qa.1.length) (m := M) hfit,
          PMF.bind_map, ClassicalQPT.eval_eq, PMF.bind_map, PMF.map_bind]
        congr 1; funext r
        dsimp only [Function.comp_apply]
        rw [ProbOracleComp.runWith_bind, runWith_resetRange_eq_zeroDevice, PMF.pure_bind,
          ProbOracleComp.runWith_sample, productDevice_zero]
  rw [ClassicalQPT.eval_eq]
  change (ProbOracleComp.runWith (qHandler M)
    ((fun st => finish (x, st)) <$> OracleComp.iterate (count x) stepProg (init x))
    (zeroDevice M)).map Prod.fst = _
  rw [ProbOracleComp.runWith_map, (hloop (count x) le_rfl).2, PMF.map_comp, PMF.map_comp]
  rfl

end Papers.arxiv_2506_19542
