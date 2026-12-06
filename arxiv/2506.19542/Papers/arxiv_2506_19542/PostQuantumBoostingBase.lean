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

public import Papers.arxiv_2506_19542.PostQuantumGLBase
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Sampling
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Clipped
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Masking
public import CslibFrontier.Languages.Probabilistic.Selection
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Post-Quantum Boosting Combinators and PMF Concentration Bounds

This module provides the uniform `ClassicalQPT` control combinators (`postProb`, `bindQPT`,
`condQPT`, `countTrueQPT`, `selectBestQPT`), `PMF`-level Hoeffding concentration and empirical
selection bounds (`pmfCountTrue`, `pmfTestProbLT`, `pmfSelectBest`, `pmfSampleBest`), and the
indexed error-lower-bound form of `PQHasGap`.

## Main definitions

* `Papers.arxiv_2506_19542.ClassicalQPT.postProb`, `ClassicalQPT.bindQPT`,
  `ClassicalQPT.condQPT`, `ClassicalQPT.countTrueQPT`, `ClassicalQPT.selectBestQPT`: compositional
  classical-control combinators for uniform `ClassicalQPT` algorithms.
* `Papers.arxiv_2506_19542.pmfCountTrue`, `pmfTestProbLT`, `pmfSelectBest`, `pmfSampleBest`:
  abstract `PMF` counter, threshold test, and empirical candidate selection.

## Main results

* `Papers.arxiv_2506_19542.pmfCountTrue_average_deviation_pow`,
  `pmfTestProbLT_error_pow_of_bounds`, `pmfSelectBest_error_pow`,
  `pmfSelectBest_test_error_le`, `pmfSampleBest_error_pow`: finite-sample Hoeffding concentration
  and empirical selection bounds for arbitrary `PMF`s.
* `Papers.arxiv_2506_19542.PQHasGap.eventually_indexed_error_ge`: indexed prediction-error lower
  bound from `PQHasGap`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Probability.PMF Cslib.Crypto ProbComp
open Cslib.Crypto.Pseudoentropy Cslib.Crypto.Pseudoentropy.Boosting BitString
open Turing.MultiTapeTM Filter
open scoped NNReal BigOperators

/-! ### Additional `ClassicalQPT` Control Combinators -/

private theorem ClassicalQPT.exists_output_length_bound_boost (Q : ClassicalQPT) :
    ∃ c d : ℕ, ∀ x y, y ∈ (Q.eval x).support → y.length ≤ c * (x.length + 1) ^ d := by
  obtain ⟨c, d, hcd⟩ := Q.oraclePPT.length_le
  refine ⟨c, d, fun x y hy => ?_⟩
  rw [ClassicalQPT.eval_eq, PMF.mem_support_map_iff] at hy
  obtain ⟨⟨y', st'⟩, hmem, rfl⟩ := hy
  have h := hcd x _ (qHandler (Q.width x.length))
    (zeroDevice (Q.width x.length)) st' y' hmem
  simpa [encBits_apply] using h

/-- Post-process the classical output of a `ClassicalQPT` algorithm with a classical strict-PPT
sampler that also sees the original input. -/
def ClassicalQPT.postProb (Q : ClassicalQPT)
    (post : List Bool × List Bool → ProbComp (List Bool))
    (hpost : IsPPTOn (encPair encBits encBits) encBits post) : ClassicalQPT where
  width := Q.width
  program x := do
    let y ← Q.program x
    ProbOracleComp.sample (post (x, y))
  polyTime_width := Q.polyTime_width
  oraclePPT := Q.oraclePPT.bind_with hpost.isOraclePPTOn

/-- Exact output distribution of `ClassicalQPT.postProb`. -/
@[simp] theorem ClassicalQPT.eval_postProb (Q : ClassicalQPT)
    (post : List Bool × List Bool → ProbComp (List Bool))
    (hpost : IsPPTOn (encPair encBits encBits) encBits post) (x : List Bool) :
    (Q.postProb post hpost).eval x = (Q.eval x).bind fun y => ProbComp.eval (post (x, y)) := by
  rw [ClassicalQPT.eval_eq, ClassicalQPT.eval_eq]
  change (ProbOracleComp.runWith (qHandler (Q.width x.length))
    (Q.program x >>= fun y => ProbOracleComp.sample (post (x, y)))
    (zeroDevice (Q.width x.length))).map Prod.fst = _
  rw [ProbOracleComp.runWith_bind, PMF.map_bind, PMF.bind_map]
  congr 1; funext r
  dsimp only [Function.comp_apply]
  rw [ProbOracleComp.runWith_sample, PMF.map_comp]
  exact PMF.map_id _

/-- Sequentially run `Q1` on `x`, reset the quantum workspace, and run `Q2` on
`encPair encBits encBits (x, y)`. -/
noncomputable def ClassicalQPT.bindQPT (Q1 Q2 : ClassicalQPT) : ClassicalQPT :=
  let hlen1 := Q1.exists_output_length_bound_boost
  let c1o := Classical.choose hlen1
  let d1o := Classical.choose (Classical.choose_spec hlen1)
  let hpb1 := exists_poly_bound Q1.polyTime_width
  let c1w := Classical.choose hpb1
  let d1w := Classical.choose (Classical.choose_spec hpb1)
  let hpb2 := exists_poly_bound Q2.polyTime_width
  let c2w := Classical.choose hpb2
  let d2w := Classical.choose (Classical.choose_spec hpb2)
  let wBound (n : ℕ) : ℕ :=
    c1w * (n + 1) ^ d1w + c2w * (2 * n + 1 + c1o * (n + 1) ^ d1o + 1) ^ d2w
  have hwBound : ComputableInPolyTime wBound encUnary encUnary := by
    have hid := ComputableInPolyTime.id' (encIn := encUnary)
    have hw1 : ComputableInPolyTime (fun n => c1w * (n + 1) ^ d1w) encUnary encUnary :=
      (ComputableInPolyTime.const c1w).unary_mul'
        ((ComputableInPolyTime.unary_pow d1w).comp (hid.unary_add' (.const 1)))
    have ho1 : ComputableInPolyTime (fun n => c1o * (n + 1) ^ d1o) encUnary encUnary :=
      (ComputableInPolyTime.const c1o).unary_mul'
        ((ComputableInPolyTime.unary_pow d1o).comp (hid.unary_add' (.const 1)))
    have hin2 : ComputableInPolyTime
        (fun n => 2 * n + 1 + c1o * (n + 1) ^ d1o + 1) encUnary encUnary :=
      ((((ComputableInPolyTime.const 2).unary_mul' hid).unary_add' (.const 1)).unary_add'
        ho1).unary_add' (.const 1)
    have hw2 : ComputableInPolyTime
        (fun n => c2w * (2 * n + 1 + c1o * (n + 1) ^ d1o + 1) ^ d2w) encUnary encUnary :=
      (ComputableInPolyTime.const c2w).unary_mul'
        ((ComputableInPolyTime.unary_pow d2w).comp hin2)
    exact hw1.unary_add' hw2
  { width := wBound
    program := fun x => do
      let y ← shiftProgram 0 (Q1.width x.length) (Q1.program x)
      resetRange 0 (wBound x.length)
      let z := encPair encBits encBits (x, y)
      shiftProgram 0 (Q2.width z.length) (Q2.program z)
    polyTime_width := hwBound
    oraclePPT := by
      have h1 : IsOraclePPTOn (Operation := DeviceOp) encBits encBits
          (fun x => shiftProgram 0 (Q1.width x.length) (Q1.program x)) :=
        isOraclePPTOn_shiftProgram Q1.oraclePPT (.id' (encIn := encBits)) (.const 0)
          (Q1.polyTime_width.comp ComputableInPolyTime.length_bits)
      have hreset : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encBits) encUnit
          (fun p => resetRange 0 (wBound p.1.length)) :=
        isOraclePPTOn_resetRange (.const 0)
          (hwBound.comp (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst _ _)))
      have hz : ComputableInPolyTime
          (fun p : (List Bool × List Bool) × Unit => encPair encBits encBits p.1)
          (encPair (encPair encBits encBits) encUnit) encBits :=
        (ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits)
          fun _ => rfl).comp (ComputableInPolyTime.fst _ _)
      have h2 : IsOraclePPTOn (Operation := DeviceOp)
          (encPair (encPair encBits encBits) encUnit) encBits
          (fun p => shiftProgram 0 (Q2.width (encPair encBits encBits p.1).length)
            (Q2.program (encPair encBits encBits p.1))) :=
        isOraclePPTOn_shiftProgram Q2.oraclePPT hz (.const 0)
          (Q2.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hz))
      exact h1.bind_with (hreset.bind_with h2) }

/-- Exact output distribution of `ClassicalQPT.bindQPT`. -/
@[simp] theorem ClassicalQPT.eval_bindQPT (Q1 Q2 : ClassicalQPT) (x : List Bool) :
    (Q1.bindQPT Q2).eval x =
      (Q1.eval x).bind fun y => Q2.eval (encPair encBits encBits (x, y)) := by
  set hlen1 := Q1.exists_output_length_bound_boost
  set c1o := Classical.choose hlen1
  set d1o := Classical.choose (Classical.choose_spec hlen1)
  have h1o := Classical.choose_spec (Classical.choose_spec hlen1)
  set hpb1 := exists_poly_bound Q1.polyTime_width
  set c1w := Classical.choose hpb1
  set d1w := Classical.choose (Classical.choose_spec hpb1)
  have hw1 : ∀ m, Q1.width m ≤ c1w * (m + 1) ^ d1w := fun m => by
    have h := Classical.choose_spec (Classical.choose_spec hpb1) m
    rw [encUnary_apply, List.length_replicate] at h
    exact h
  set hpb2 := exists_poly_bound Q2.polyTime_width
  set c2w := Classical.choose hpb2
  set d2w := Classical.choose (Classical.choose_spec hpb2)
  have hw2 : ∀ m, Q2.width m ≤ c2w * (m + 1) ^ d2w := fun m => by
    have h := Classical.choose_spec (Classical.choose_spec hpb2) m
    rw [encUnary_apply, List.length_replicate] at h
    exact h
  set M := c1w * (x.length + 1) ^ d1w +
    c2w * (2 * x.length + 1 + c1o * (x.length + 1) ^ d1o + 1) ^ d2w
  have hfit1 : 0 + Q1.width x.length ≤ M := by
    have := hw1 x.length; omega
  rw [ClassicalQPT.eval_eq]
  change (ProbOracleComp.runWith (qHandler M)
    (do
      let y ← shiftProgram 0 (Q1.width x.length) (Q1.program x)
      resetRange 0 M
      let z := encPair encBits encBits (x, y)
      shiftProgram 0 (Q2.width z.length) (Q2.program z)) (zeroDevice M)).map Prod.fst = _
  rw [ProbOracleComp.runWith_bind,
    ← productDevice_zero (off := 0) (w := Q1.width x.length) (m := M) hfit1,
    runWith_shiftProgram_product (off := 0) (w := Q1.width x.length) (m := M) hfit1,
    PMF.bind_map, PMF.map_bind, ClassicalQPT.eval_eq, PMF.bind_map]
  refine pmf_bind_congr_support _ _ _ fun r hr => ?_
  dsimp only [Function.comp_apply]
  have hy_supp : r.1 ∈ (Q1.eval x).support := by
    rw [ClassicalQPT.eval_eq, PMF.mem_support_map_iff]; exact ⟨r, hr, rfl⟩
  have hylen : r.1.length ≤ c1o * (x.length + 1) ^ d1o := h1o x r.1 hy_supp
  have hzlen : (encPair encBits encBits (x, r.1)).length ≤
      2 * x.length + 1 + c1o * (x.length + 1) ^ d1o := by
    rw [length_encPair]; dsimp only [encBits_apply]; omega
  have hfit2 : 0 + Q2.width (encPair encBits encBits (x, r.1)).length ≤ M := by
    have h := hw2 (encPair encBits encBits (x, r.1)).length
    have hpow := Nat.mul_le_mul_left c2w (Nat.pow_le_pow_left (Nat.add_le_add_right hzlen 1) d2w)
    omega
  rw [ProbOracleComp.runWith_bind, runWith_resetRange_eq_zeroDevice, PMF.pure_bind,
    runWith_shiftProgram_zeroDevice hfit2, ClassicalQPT.eval_eq]

/-- Branch between two `ClassicalQPT` algorithms according to a polynomial-time Boolean
predicate. -/
def ClassicalQPT.condQPT (cond : List Bool → Bool)
    (hcond : ComputableInPolyTime cond encBits encBool)
    (Qtrue Qfalse : ClassicalQPT) : ClassicalQPT where
  width n := Qtrue.width n + Qfalse.width n
  program x :=
    if cond x then shiftProgram 0 (Qtrue.width x.length) (Qtrue.program x)
    else shiftProgram 0 (Qfalse.width x.length) (Qfalse.program x)
  polyTime_width := Qtrue.polyTime_width.unary_add' Qfalse.polyTime_width
  oraclePPT := IsOraclePPTOn.cond hcond
    (isOraclePPTOn_shiftProgram Qtrue.oraclePPT (.id' (encIn := encBits)) (.const 0)
      (Qtrue.polyTime_width.comp ComputableInPolyTime.length_bits))
    (isOraclePPTOn_shiftProgram Qfalse.oraclePPT (.id' (encIn := encBits)) (.const 0)
      (Qfalse.polyTime_width.comp ComputableInPolyTime.length_bits))

/-- Exact output distribution of `ClassicalQPT.condQPT`. -/
@[simp] theorem ClassicalQPT.eval_condQPT (cond : List Bool → Bool)
    (hcond : ComputableInPolyTime cond encBits encBool)
    (Qtrue Qfalse : ClassicalQPT) (x : List Bool) :
    (ClassicalQPT.condQPT cond hcond Qtrue Qfalse).eval x =
      if cond x then Qtrue.eval x else Qfalse.eval x := by
  rw [ClassicalQPT.eval_eq]
  change (ProbOracleComp.runWith (qHandler (Qtrue.width x.length + Qfalse.width x.length))
    (if cond x then shiftProgram 0 (Qtrue.width x.length) (Qtrue.program x)
      else shiftProgram 0 (Qfalse.width x.length) (Qfalse.program x))
    (zeroDevice _)).map Prod.fst = _
  cases hc : cond x <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [runWith_shiftProgram_zeroDevice (by omega), ClassicalQPT.eval_eq]
  · rw [runWith_shiftProgram_zeroDevice (by omega), ClassicalQPT.eval_eq]

/-! ### `PMF` Concentration, Threshold Testing, and Empirical Selection -/

/-- Zero-length `finPi` is `PMF.pure Fin.elim0`. -/
theorem finPi_zero {α : Type*} (p : Fin 0 → PMF α) : finPi p = PMF.pure Fin.elim0 := by
  ext f
  rw [finPi_apply, PMF.pure_apply]
  have hf : f = Fin.elim0 := funext fun i => i.elim0
  subst hf; simp

/-- Successor unfolding of `finPi`. -/
theorem finPi_succ {α : Type*} {m : ℕ} (p : Fin (m + 1) → PMF α) :
    finPi p = (finPi (fun i => p i.castSucc)).bind fun f =>
      (p (Fin.last m)).map fun a => Fin.snoc (α := fun _ => α) f a := by
  ext f
  rw [finPi_apply, PMF.bind_apply, Fin.prod_univ_castSucc, tsum_eq_single (Fin.init f)]
  · rw [finPi_apply, PMF.map_apply, tsum_eq_single (f (Fin.last m))]
    · have hsnoc : Fin.snoc (α := fun _ => α) (Fin.init f) (f (Fin.last m)) = f :=
        Fin.snoc_init_self f
      simp [hsnoc, Fin.init]
    · intro a ha
      have hne : f ≠ Fin.snoc (α := fun _ => α) (Fin.init f) a := fun h => by
        have := congrFun h (Fin.last m); rw [Fin.snoc_last] at this; exact ha this.symm
      simp [hne]
  · intro g hg
    have hz : ((p (Fin.last m)).map fun a => Fin.snoc (α := fun _ => α) g a) f = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]; intro a
      have hne : f ≠ Fin.snoc (α := fun _ => α) g a := fun h => by
        apply hg; funext i
        have := congrFun h i.castSucc; rw [Fin.snoc_castSucc] at this; exact this.symm
      simp [hne]
    rw [hz, mul_zero]

/-- Coordinatewise `map` commutes with `finPi`. -/
theorem finPi_map {α β : Type*} : ∀ {m : ℕ} (p : Fin m → PMF α) (g : Fin m → α → β),
    (finPi p).map (fun f i => g i (f i)) = finPi (fun i => (p i).map (g i))
  | 0, p, g => by
    rw [finPi_zero, finPi_zero, PMF.pure_map]
    congr 1; funext i; exact i.elim0
  | m + 1, p, g => by
    rw [finPi_succ, finPi_succ, PMF.map_bind, ← finPi_map (fun i => p i.castSucc)
      (fun i => g i.castSucc), PMF.bind_map]
    congr 1; funext f
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp, PMF.map_comp]
    congr 1; funext a
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]

/-- Count the number of `true` outcomes in `k` independent draws from a Boolean `PMF`. -/
@[expose] noncomputable def pmfCountTrue (k : ℕ) (p : PMF Bool) : PMF ℕ :=
  (Probability.PMF.pi (fun _ : Fin k => p)).map fun f => (List.ofFn f).count true

/-- `bindIterate` accumulating a success counter agrees with `pmfCountTrue`. -/
theorem bindIterate_countTrue_eq (k : ℕ) (p : PMF Bool) :
    bindIterate k (fun c : ℕ => p.map fun b => c + if b then 1 else 0) 0 = pmfCountTrue k p := by
  have hgen : ∀ m : ℕ,
      bindIterate m (fun c : ℕ => p.map fun b => c + if b then 1 else 0) 0 =
        (finPi (fun _ : Fin m => p)).map fun f => (List.ofFn f).count true := by
    intro m
    induction m with
    | zero =>
      simp only [bindIterate_zero, finPi_zero, PMF.pure_map, List.ofFn_zero, List.count_nil]
    | succ m ih =>
      rw [bindIterate_succ, ih, PMF.bind_map, finPi_succ, PMF.map_bind]
      congr 1; funext f
      dsimp only [Function.comp_apply]
      rw [PMF.map_comp]
      congr 1; funext b
      dsimp only [Function.comp_apply]
      rw [List.ofFn_succ', Fin.snoc_last, List.concat_eq_append, List.count_append,
        List.count_singleton]
      have hinit :
          List.ofFn (fun i : Fin m => Fin.snoc (α := fun _ => Bool) f b i.castSucc) =
            List.ofFn f := by
        congr 1; funext i; exact Fin.snoc_castSucc (α := fun _ => Bool) b f i
      rw [hinit]; cases b <;> simp
  rw [hgen k]
  unfold pmfCountTrue
  congr 1
  ext f
  rw [finPi_apply, Probability.PMF.pi_apply]

/-- A repeated `PMF` success counter stays within `1 / invTol` of its mean except with
probability at most `(1 / 2) ^ confidence`. -/
theorem pmfCountTrue_average_deviation_pow (confidence invTol : ℕ) (hTol : 0 < invTol)
    (p : PMF Bool) :
    ((pmfCountTrue ((confidence + 1) * invTol ^ 2) p).toOuterMeasure
      {c | (1 : ℝ) / invTol ≤
        |(c : ℝ) / ((confidence + 1) * invTol ^ 2 : ℕ) - (p true).toReal|}).toReal ≤
      (1 / 2 : ℝ) ^ confidence := by
  set k := (confidence + 1) * invTol ^ 2
  have hk_pos : 0 < k := by positivity
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have htR : (0 : ℝ) < invTol := Nat.cast_pos.mpr hTol
  have hcount_sum (f : Fin k → Bool) :
      ((List.ofFn f).count true : ℝ) = ∑ i : Fin k, ((f i).toNat : ℝ) := by
    have hnat : (List.ofFn f).count true = ∑ i : Fin k, (f i).toNat := by
      rw [List.count_eq_countP, List.countP_eq_length_filter]
      have h1 : ∀ l : List Bool, (l.filter (· == true)).length = (l.map Bool.toNat).sum := by
        intro l; induction l with
        | nil => rfl
        | cons b bs ih =>
          cases b
          · change (bs.filter (· == true)).length = 0 + (bs.map Bool.toNat).sum
            omega
          · change (true :: bs.filter (· == true)).length = 1 + (bs.map Bool.toNat).sum
            rw [List.length_cons]
            omega
      rw [h1, List.map_ofFn, List.sum_ofFn]; rfl
    exact_mod_cast hnat
  have hmean : (∑ _i : Fin k, ∑ b : Bool, (p b).toReal * (b.toNat : ℝ)) =
      (k : ℝ) * (p true).toReal := by
    simp
  have hhoeff := Probability.PMF.pi_sum_abs_sub_mean_ge (fun _ : Fin k => p)
    (fun _ bit => (bit.toNat : ℝ)) (bound := 1) (ε := (k : ℝ) * (1 / invTol))
    (by norm_num) (fun _ bit _ => by cases bit <;> norm_num) (by positivity)
  rw [pmfCountTrue, PMF.toOuterMeasure_map_apply]
  have hset :
      (fun f : Fin k → Bool => (List.ofFn f).count true) ⁻¹'
        {c | (1 : ℝ) / invTol ≤ |(c : ℝ) / (k : ℝ) - (p true).toReal|} =
      {f : Fin k → Bool | (k : ℝ) * (1 / invTol) ≤
        |(∑ i : Fin k, ((f i).toNat : ℝ)) -
          ∑ _i : Fin k, ∑ b : Bool, (p b).toReal * (b.toNat : ℝ)|} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcount_sum, hmean]
    rw [show (∑ i : Fin k, ((f i).toNat : ℝ)) / (k : ℝ) - (p true).toReal =
      ((∑ i : Fin k, ((f i).toNat : ℝ)) - (k : ℝ) * (p true).toReal) / (k : ℝ) by field_simp,
      abs_div, abs_of_pos hkR, le_div_iff₀ hkR, mul_comm (1 / (invTol : ℝ))]
  rw [hset]
  refine hhoeff.trans ?_
  have hexp_eq :
      -2 * ((k : ℝ) * (1 / invTol)) ^ 2 / ((Fintype.card (Fin k) : ℝ) * 1 ^ 2) =
        -2 * ((confidence : ℝ) + 1) := by
    simp only [Fintype.card_fin, one_pow, mul_one, k, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_pow]
    field_simp
  rw [hexp_eq]
  have hexp2 : Real.exp (-2) ≤ (1 : ℝ) / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 2)]
    linarith [Real.add_one_le_exp 2]
  rw [mul_comm (-2), ← Nat.cast_add_one, Real.exp_nat_mul]
  calc 2 * Real.exp (-2) ^ (confidence + 1)
      ≤ 2 * (1 / 2 : ℝ) ^ (confidence + 1) := by gcongr
    _ = (1 / 2 : ℝ) ^ confidence := by rw [pow_succ]; ring

/-- Rational threshold test on a Boolean `PMF`. -/
@[expose] noncomputable def pmfTestProbLT (count num den : ℕ) (p : PMF Bool) : PMF Bool :=
  (pmfCountTrue count p).map fun c => decide (c * den < count * num)

/-- Distribution expansion of `pmfTestProbLT`. -/
theorem pmfTestProbLT_eq (count num den : ℕ) (p : PMF Bool) :
    pmfTestProbLT count num den p =
      (pmfCountTrue count p).map fun c => decide (c * den < count * num) := rfl

/-- Overlapping postcondition bound for `pmfTestProbLT`. -/
theorem pmfTestProbLT_error_pow_of_bounds (confidence invTol num den : ℕ)
    (hTol : 0 < invTol) (hden : 0 < den) (p : PMF Bool) {lower upper : ℝ}
    (hlower : lower ≤ (num : ℝ) / den - 1 / invTol)
    (hupper : (num : ℝ) / den + 1 / invTol ≤ upper) :
    ((pmfTestProbLT ((confidence + 1) * invTol ^ 2) num den p).toOuterMeasure
      {below | ¬ if below then (p true).toReal ≤ upper else lower ≤ (p true).toReal}).toReal ≤
      (1 / 2 : ℝ) ^ confidence := by
  set k := (confidence + 1) * invTol ^ 2
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by positivity)
  have hdR : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  rw [pmfTestProbLT, PMF.toOuterMeasure_map_apply]
  refine (Probability.PMF.toOuterMeasure_toReal_mono _ fun c hbad => ?_).trans
    (pmfCountTrue_average_deviation_pow confidence invTol hTol p)
  have hcmp : c * den < k * num ↔ (c : ℝ) / k < (num : ℝ) / den := by
    rw [div_lt_div_iff₀ hkR hdR]; norm_cast; rw [Nat.mul_comm k]
  change (1 : ℝ) / invTol ≤ |(c : ℝ) / k - (p true).toReal|
  by_cases htest : c * den < k * num
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, htest, decide_true, ite_true, not_le] at hbad
    exact le_abs.mpr (.inr (by linarith [hcmp.mp htest]))
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, htest, decide_false, Bool.false_eq_true,
      ite_false, not_le] at hbad
    exact le_abs.mpr (.inl (by linarith [le_of_not_gt (hcmp.not.mp htest)]))

/-- Failure accumulation over `bindIterate` with a per-step invariant and error bound. -/
theorem bindIterate_failure_toReal_le_mul {σ : Type*} (steps : ℕ) (step : σ → PMF σ) (init : σ)
    (inv : ℕ → σ → Prop) (hinit : inv 0 init) {err : ℝ} (herr : 0 ≤ err)
    (hstep : ∀ i < steps, ∀ st, inv i st →
      ((step st).toOuterMeasure {st' | ¬ inv (i + 1) st'}).toReal ≤ err) :
    ((bindIterate steps step init).toOuterMeasure {st | ¬ inv steps st}).toReal ≤
      steps * err := by
  induction steps with
  | zero =>
    simp [bindIterate_zero, PMF.toOuterMeasure_pure_apply, hinit]
  | succ k ih =>
    have hprev := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    rw [bindIterate_succ]
    have hbind := Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (bindIterate k step init) step {st | inv k st} {st' | ¬ inv (k + 1) st'} (error := err)
      herr (fun st _ hst => hstep k (Nat.lt_succ_self k) st hst)
    simp only [Set.compl_ofPred] at hbind
    push_cast
    linarith

/-- Empirical best-index selection over `count` Boolean `PMF` tests. -/
@[expose] noncomputable def pmfSelectBest (count trials : ℕ) (test : ℕ → PMF Bool) : PMF ℕ :=
  (bindIterate count
    (fun st : ℕ × ℕ × ℕ => (pmfCountTrue trials (test st.1)).map (OracleComp.selectUpdate st))
    (0, 0, 0)).map fun (_, best, _) => best

private def pmfSelInv (trials : ℕ) (rate : ℕ → ℝ) (ε : ℝ) (i : ℕ) (st : ℕ × ℕ × ℕ) : Prop :=
  st.1 = i ∧ (i = 0 → st.2 = (0, 0)) ∧
    (0 < i → st.2.1 < i ∧ (st.2.2 : ℝ) / trials ≤ rate st.2.1 + ε) ∧
    ∀ j < i, rate j ≤ (st.2.2 : ℝ) / trials + ε

private theorem pmfSelInv_update {trials i : ℕ} {rate : ℕ → ℝ} {ε : ℝ} {st : ℕ × ℕ × ℕ}
    (hst : pmfSelInv trials rate ε i st) (c : ℕ) (hacc : |(c : ℝ) / trials - rate i| ≤ ε) :
    pmfSelInv trials rate ε (i + 1) (OracleComp.selectUpdate st c) := by
  rcases st with ⟨next, best, cnt⟩
  obtain ⟨hidx, hzero, hchosen, hall⟩ := hst
  obtain ⟨hlo, hhi⟩ := abs_le.mp hacc
  have htr : (0 : ℝ) ≤ trials := Nat.cast_nonneg _
  dsimp only [pmfSelInv, OracleComp.selectUpdate] at hidx hzero hchosen hall ⊢
  split_ifs with hsc
  · have hcmp : (cnt : ℝ) / trials ≤ (c : ℝ) / trials :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hsc) htr
    refine ⟨by omega, by simp, fun _ => ⟨by omega, ?_⟩, fun j hj => ?_⟩
    · simpa [hidx] using (show (c : ℝ) / trials ≤ rate i + ε by linarith)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hji | rfl
      · linarith [hall j hji]
      · linarith
  · have hi : 0 < i := by
      by_contra h0; obtain ⟨rfl, rfl⟩ := hzero (by omega); simp at hsc
    have hcmp : (c : ℝ) / trials ≤ (cnt : ℝ) / trials :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) htr
    obtain ⟨hbi, hbr⟩ := hchosen hi
    refine ⟨by omega, by simp, fun _ => ⟨by omega, hbr⟩, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hji | rfl
    · exact hall j hji
    · linarith

/-- Selection bound for `pmfSelectBest` over `count` Boolean `PMF` tests. -/
theorem pmfSelectBest_error_pow (count confidence invTol : ℕ) (hcount : 0 < count)
    (hTol : 0 < invTol) (test : ℕ → PMF Bool) :
    ((pmfSelectBest count ((confidence + 1) * invTol ^ 2) test).toOuterMeasure
      {chosen | ¬ (chosen < count ∧ ∀ i < count,
        (test i true).toReal ≤ (test chosen true).toReal + 2 / invTol)}).toReal ≤
      count * (1 / 2 : ℝ) ^ confidence := by
  let trials := (confidence + 1) * invTol ^ 2
  let rate := fun i => (test i true).toReal
  have hrun := bindIterate_failure_toReal_le_mul count
    (fun st : ℕ × ℕ × ℕ => (pmfCountTrue trials (test st.1)).map (OracleComp.selectUpdate st))
    (0, 0, 0) (pmfSelInv trials rate (1 / invTol)) (by simp [pmfSelInv])
    (by positivity : 0 ≤ (1 / 2 : ℝ) ^ confidence) fun i hi st hst => by
      rw [PMF.toOuterMeasure_map_apply, hst.1]
      refine (Probability.PMF.toOuterMeasure_toReal_mono _ fun c hbad => ?_).trans
        (pmfCountTrue_average_deviation_pow confidence invTol hTol (test i))
      by_contra hlt
      exact hbad (pmfSelInv_update hst c (lt_of_not_ge hlt).le)
  rw [pmfSelectBest, PMF.toOuterMeasure_map_apply]
  refine (Probability.PMF.toOuterMeasure_toReal_mono _ ?_).trans hrun
  rintro ⟨_, best, _⟩ hbad ⟨_, _, hch, hall⟩
  obtain ⟨hbi, hbr⟩ := hch hcount
  dsimp only [rate] at hbi hbr hall
  change ¬ (best < count ∧ ∀ i < count,
    (test i true).toReal ≤ (test best true).toReal + 2 / invTol) at hbad
  have h2 : (1 : ℝ) / invTol + 1 / invTol = 2 / invTol := by ring
  exact hbad ⟨hbi, fun i hi => by linarith [hall i hi, hbr, h2]⟩

/-- Fresh-test failure bound for `pmfSelectBest`. -/
theorem pmfSelectBest_test_error_le (count confidence invTol : ℕ) (hTol : 0 < invTol)
    (test : ℕ → PMF Bool) (i : ℕ) (hi : i < count) :
    (((pmfSelectBest count ((confidence + 1) * invTol ^ 2) test).bind test) false).toReal ≤
      (test i false).toReal + 2 / invTol + count * (1 / 2 : ℝ) ^ confidence := by
  have hsel := pmfSelectBest_error_pow count confidence invTol (by omega) hTol test
  have hfail := Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (pmfSelectBest count ((confidence + 1) * invTol ^ 2) test) test
    {chosen | chosen < count ∧ ∀ j < count,
      (test j true).toReal ≤ (test chosen true).toReal + 2 / invTol}
    {false} (error := (test i false).toReal + 2 / invTol) (by positivity) fun chosen _ hgood => by
      simp only [PMF.toOuterMeasure_apply_singleton]
      linarith [Probability.PMF.toReal_true_add_toReal_false (test chosen),
        Probability.PMF.toReal_true_add_toReal_false (test i), hgood.2 i hi]
  simp only [Set.compl_ofPred, PMF.toOuterMeasure_apply_singleton] at hfail
  linarith

/-- Draw a candidate pool from `source : PMF α` and empirically select the highest-scoring
candidate under `test : α → PMF Bool`. -/
@[expose] noncomputable def pmfSampleBest {α : Type} (poolSize trials : ℕ) (source : PMF α)
    (test : α → PMF Bool) (fallback : α) : PMF α :=
  (finPi (fun _ : Fin poolSize => source)).bind fun vals =>
    (pmfSelectBest poolSize trials fun i => test ((List.ofFn vals)[i]?.getD fallback)).map
      fun idx => (List.ofFn vals)[idx]?.getD fallback

/-- Distribution expansion of `pmfSampleBest`. -/
theorem pmfSampleBest_eq {α : Type} (poolSize trials : ℕ) (source : PMF α)
    (test : α → PMF Bool) (fallback : α) :
    pmfSampleBest poolSize trials source test fallback =
      (finPi (fun _ : Fin poolSize => source)).bind fun vals =>
        (pmfSelectBest poolSize trials fun i => test ((List.ofFn vals)[i]?.getD fallback)).map
          fun idx => (List.ofFn vals)[idx]?.getD fallback := rfl

/-- Discovery + selection bound for `pmfSampleBest`. -/
theorem pmfSampleBest_error_pow {α : Type} (source : PMF α) (test : α → PMF Bool)
    (fallback : α) (confidence invSucc invTol : ℕ) (hSucc : 0 < invSucc) (hTol : 0 < invTol)
    (threshold : ℝ)
    (hgood : (1 : ℝ) / invSucc ≤ (source.toOuterMeasure
      {v | threshold ≤ (test v true).toReal}).toReal) :
    ((pmfSampleBest ((confidence + 1) * invSucc ^ 2) ((confidence + 1) * invTol ^ 2)
        source test fallback).toOuterMeasure
      {chosen | ¬ threshold - 2 / invTol ≤ (test chosen true).toReal}).toReal ≤
      (1 + ((confidence + 1) * invSucc ^ 2 : ℝ)) * (1 / 2 : ℝ) ^ confidence := by
  classical
  set P := (confidence + 1) * invSucc ^ 2
  set T := (confidence + 1) * invTol ^ 2
  have hP_pos : 0 < P := by positivity
  let good (v : α) : Prop := threshold ≤ (test v true).toReal
  have hdisc :
      ((finPi (fun _ : Fin P => source)).toOuterMeasure
        {vals | ¬ ∃ i : Fin P, good (vals i)}).toReal ≤ (1 / 2 : ℝ) ^ confidence := by
    have hbool : ((source.map fun v => decide (good v)) true).toReal =
        (source.toOuterMeasure {v | good v}).toReal := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      congr 2; ext v; simp
    have hct := pmfCountTrue_average_deviation_pow confidence invSucc hSucc
      (source.map fun v => decide (good v))
    have hpi : Probability.PMF.pi (fun _ : Fin P => source.map fun v => decide (good v)) =
        (finPi (fun _ : Fin P => source)).map (fun vals i => decide (good (vals i))) := by
      rw [finPi_map (fun _ : Fin P => source) (fun _ v => decide (good v))]
      ext f; rw [Probability.PMF.pi_apply, finPi_apply]
    rw [hbool, pmfCountTrue, hpi, PMF.map_comp, PMF.toOuterMeasure_map_apply] at hct
    refine (Probability.PMF.toOuterMeasure_toReal_mono _ fun vals hbad => ?_).trans hct
    have hzero : (List.ofFn (fun i : Fin P => decide (good (vals i)))).count true = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      rw [List.mem_ofFn] at hmem
      obtain ⟨i, hi⟩ := hmem
      exact hbad ⟨i, decide_eq_true_eq.mp hi⟩
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, hzero, Nat.cast_zero,
      zero_div, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg] using hgood
  rw [pmfSampleBest]
  have hbind := Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (finPi (fun _ : Fin P => source))
    (fun vals => (pmfSelectBest P T fun i => test ((List.ofFn vals)[i]?.getD fallback)).map
      fun idx => (List.ofFn vals)[idx]?.getD fallback)
    {vals | ∃ i : Fin P, good (vals i)}
    {chosen | ¬ threshold - 2 / invTol ≤ (test chosen true).toReal}
    (error := (P : ℝ) * (1 / 2 : ℝ) ^ confidence) (by positivity) fun vals _ ⟨i0, hi0⟩ => by
      rw [PMF.toOuterMeasure_map_apply]
      refine (Probability.PMF.toOuterMeasure_toReal_mono _ fun idx hbad => ?_).trans
        (pmfSelectBest_error_pow P confidence invTol hP_pos hTol
          (fun i => test ((List.ofFn vals)[i]?.getD fallback)))
      rintro ⟨hidx, hbest⟩
      have h0 := hbest i0.val i0.isLt
      change ¬ threshold - 2 / ↑invTol ≤
        ((test ((List.ofFn vals)[idx]?.getD fallback)) true).toReal at hbad
      simp only [List.getElem?_ofFn, i0.isLt, hidx, ↓reduceDIte, Option.getD_some] at h0 hbad
      exact hbad (by linarith [hi0])
  simp only [Set.compl_ofPred] at hbind
  have hP_cast : (P : ℝ) = ((confidence : ℝ) + 1) * (invSucc : ℝ) ^ 2 := by
    dsimp only [P]; push_cast; rfl
  rw [hP_cast] at hbind
  linarith

/-! ### `ClassicalQPT` Counter & Selector Combinators -/

/-- Run a Boolean `ClassicalQPT` algorithm `Q` `count x` times on `x` and output `encUnary c`. -/
noncomputable def ClassicalQPT.countTrueQPT (Q : ClassicalQPT)
    (count : List Bool → ℕ) (hcount : ComputableInPolyTime count encBits encUnary) :
    ClassicalQPT :=
  have hcp : ∃ C D : ℕ, ∀ x : List Bool, count x ≤ C * (x.length + 1) ^ D := by
    obtain ⟨C, D, hCD⟩ := hcount.polyBounded_length.exists_le
    exact ⟨C, D, fun x => by simpa [encUnary_apply, List.length_replicate] using hCD x⟩
  let C := Classical.choose hcp
  let D := Classical.choose (Classical.choose_spec hcp)
  Q.evalLoop count hcount (fun _ => 0) (.const 0)
    (fun p : List Bool × ℕ => pure (p.1, p.2))
    ((ComputableInPolyTime.fst encBits encUnary).prod (ComputableInPolyTime.snd _ _)).isPPTOn
    (fun p : (List Bool × ℕ) × List Bool => pure (p.1.2 + if p.2.headD false then 1 else 0))
    (by
      have hc := (ComputableInPolyTime.snd encBits encUnary).comp
        (ComputableInPolyTime.fst (encPair encBits encUnary) encBits)
      have hb : ComputableInPolyTime
          (fun p : (List Bool × ℕ) × List Bool => p.2.headD false)
          (encPair (encPair encBits encUnary) encBits) encBool :=
        (ComputableInPolyTime.headD false).comp
          (ComputableInPolyTime.snd (encPair encBits encUnary) encBits)
      exact (hc.unary_add' (hb.ite (.const 1) (.const 0))).isPPTOn)
    (fun p : List Bool × ℕ => encUnary p.2)
    ((ComputableInPolyTime.of_eq (f := encUnary) (encOut := encBits)
      fun _ => encBits_apply _).comp (ComputableInPolyTime.snd encBits encUnary))
    (fun _ i st => st ≤ i) (fun _ => le_rfl)
    (fun _ _ _ _ hinv _ _ hqa _ _ hst' => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hqa hst'
      subst hst'; rw [hqa.2]; split_ifs <;> omega)
    C D (fun x i st hi hinv => by
      have hC : count x ≤ C * (x.length + 1) ^ D :=
        Classical.choose_spec (Classical.choose_spec hcp) x
      simp only [encUnary_apply, List.length_replicate]; omega)

/-- Exact output distribution of `ClassicalQPT.countTrueQPT`. -/
@[simp] theorem ClassicalQPT.eval_countTrueQPT (Q : ClassicalQPT)
    (count : List Bool → ℕ) (hcount : ComputableInPolyTime count encBits encUnary)
    (x : List Bool) :
    (Q.countTrueQPT count hcount).eval x = (pmfCountTrue (count x) (Q.evalBit x)).map encUnary := by
  dsimp only [ClassicalQPT.countTrueQPT]
  rw [ClassicalQPT.eval_evalLoop]
  have hstep :
      (fun st : ℕ =>
        (ProbComp.eval (pure (x, st))).bind fun qa =>
          (Q.eval qa.1).bind fun ans =>
            ProbComp.eval (pure (qa.2 + if ans.headD false then 1 else 0))) =
      (fun c : ℕ => (Q.evalBit x).map fun b => c + if b then 1 else 0) := by
    funext c
    rw [ProbComp.eval_pure, PMF.pure_bind, ClassicalQPT.evalBit_eq, PMF.map_comp]
    simp only [ProbComp.eval_pure]
    rfl
  rw [hstep, bindIterate_countTrue_eq]

/-- Run `pmfSelectBest` over `i < numCand x` with `trials x` trials per candidate using `Q` on
`encPair encBits encUnary (x, i)`, outputting `encUnary best`. -/
noncomputable def ClassicalQPT.selectBestQPT (Q : ClassicalQPT)
    (numCand trials : List Bool → ℕ)
    (hnum : ComputableInPolyTime numCand encBits encUnary)
    (htri : ComputableInPolyTime trials encBits encUnary) : ClassicalQPT :=
  let dec := Decoder.pair Decoder.bits Decoder.unary
  let Qcnt : ClassicalQPT := Q.countTrueQPT (fun z => trials (dec.decode z).1)
    (htri.comp ((ComputableInPolyTime.fst encBits encUnary).comp dec.computableInPolyTime))
  let stEnc := encPair encUnary (encPair encUnary encUnary)
  have hbd : ∃ C D : ℕ, ∀ x : List Bool,
      2 * numCand x + 1 + (2 * numCand x + 1 + trials x) ≤ C * (x.length + 1) ^ D := by
    have hpt : ComputableInPolyTime
        (fun x => 2 * numCand x + 1 + (2 * numCand x + 1 + trials x)) encBits encUnary :=
      ((((ComputableInPolyTime.const 2).unary_mul' hnum).unary_add' (.const 1)).unary_add'
        ((((ComputableInPolyTime.const 2).unary_mul' hnum).unary_add' (.const 1)).unary_add' htri))
    obtain ⟨C, D, hCD⟩ := hpt.polyBounded_length.exists_le
    exact ⟨C, D, fun x => by simpa [encUnary_apply, List.length_replicate] using hCD x⟩
  let C := Classical.choose hbd
  let D := Classical.choose (Classical.choose_spec hbd)
  Qcnt.evalLoop numCand hnum (fun _ => (0, 0, 0))
    ((ComputableInPolyTime.const 0).prod ((ComputableInPolyTime.const 0).prod (.const 0)))
    (fun p : List Bool × (ℕ × ℕ × ℕ) => pure (encPair encBits encUnary (p.1, p.2.1), p.2))
    (((ComputableInPolyTime.of_eq (f := encPair encBits encUnary) (encOut := encBits)
      fun _ => rfl).comp ((ComputableInPolyTime.fst encBits stEnc).prod
        ((ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.snd encBits stEnc)))).prod
      (ComputableInPolyTime.snd encBits stEnc)).isPPTOn
    (fun p : (List Bool × (ℕ × ℕ × ℕ)) × List Bool =>
      pure (OracleComp.selectUpdate p.1.2 (min (Decoder.unary.decode p.2) (trials p.1.1))))
    (by
      have hf := ComputableInPolyTime.fst (encPair encBits stEnc) encBits
      have hx := (ComputableInPolyTime.fst encBits stEnc).comp hf
      have hst := (ComputableInPolyTime.snd encBits stEnc).comp hf
      have hnext := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hst
      have hbc := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp hst
      have hbest := (ComputableInPolyTime.fst encUnary encUnary).comp hbc
      have hcnt := (ComputableInPolyTime.snd encUnary encUnary).comp hbc
      have hs0 := Decoder.unary.computableInPolyTime.comp
        (ComputableInPolyTime.snd (encPair encBits stEnc) encBits)
      have htr := htri.comp hx
      have hs : ComputableInPolyTime
          (fun p : (List Bool × (ℕ × ℕ × ℕ)) × List Bool =>
            min (Decoder.unary.decode p.2) (trials p.1.1))
          (encPair (encPair encBits stEnc) encBits) encUnary :=
        Eq.mp (congrArg (fun fn => ComputableInPolyTime fn _ _) (funext fun p => by
          dsimp only [Function.comp_apply]
          by_cases h : Decoder.unary.decode p.2 ≤ trials p.1.1
          · simp [h]
          · simp [h, Nat.min_eq_right (le_of_not_ge h)]))
          ((hs0.unary_le' htr).ite hs0 htr)
      have hge := hcnt.unary_le' hs
      have hupd := (hnext.unary_add' (.const 1)).prod
        (hge.ite (hnext.prod hs) (hbest.prod hcnt))
      exact (Eq.mp (congrArg (fun fn => ComputableInPolyTime fn _ _) (funext fun p => by
        rcases p with ⟨⟨_, ⟨_, _, _⟩⟩, _⟩
        dsimp only [OracleComp.selectUpdate, Function.comp_apply]
        split_ifs with h1 h2 <;> simp_all)) hupd).isPPTOn)
    (fun p : List Bool × (ℕ × ℕ × ℕ) => encUnary p.2.2.1)
    ((ComputableInPolyTime.of_eq (f := encUnary) (encOut := encBits)
      fun _ => encBits_apply _).comp
      ((ComputableInPolyTime.fst encUnary encUnary).comp
        ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp
          (ComputableInPolyTime.snd encBits stEnc))))
    (fun x i st => st.1 = i ∧ st.2.1 ≤ i ∧ st.2.2 ≤ trials x)
    (fun _ => ⟨rfl, le_rfl, Nat.zero_le _⟩)
    (fun x i st _ hinv _ aux hqa ans st' hst' => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hqa hst'
      subst hst'; rw [hqa.2]
      rcases st with ⟨next, best, cnt⟩
      dsimp only [OracleComp.selectUpdate] at hinv ⊢
      split_ifs
      · exact ⟨by omega, by omega, Nat.min_le_right _ _⟩
      · exact ⟨by omega, by omega, hinv.2.2⟩)
    C D (fun x i st hi hinv => by
      have hC : 2 * numCand x + 1 + (2 * numCand x + 1 + trials x) ≤ C * (x.length + 1) ^ D :=
        Classical.choose_spec (Classical.choose_spec hbd) x
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega)

/-- Every supported count of `pmfCountTrue k p` is at most `k`. -/
theorem le_of_mem_support_pmfCountTrue {k : ℕ} {p : PMF Bool} {c : ℕ}
    (hc : c ∈ (pmfCountTrue k p).support) : c ≤ k := by
  rw [pmfCountTrue, PMF.mem_support_map_iff] at hc
  obtain ⟨f, -, rfl⟩ := hc
  exact List.count_le_length.trans (by simp)

/-- Exact output distribution of `ClassicalQPT.selectBestQPT`. -/
@[simp] theorem ClassicalQPT.eval_selectBestQPT (Q : ClassicalQPT)
    (numCand trials : List Bool → ℕ)
    (hnum : ComputableInPolyTime numCand encBits encUnary)
    (htri : ComputableInPolyTime trials encBits encUnary) (x : List Bool) :
    (Q.selectBestQPT numCand trials hnum htri).eval x =
      (pmfSelectBest (numCand x) (trials x) fun i =>
        Q.evalBit (encPair encBits encUnary (x, i))).map encUnary := by
  dsimp only [ClassicalQPT.selectBestQPT]
  rw [ClassicalQPT.eval_evalLoop]
  let dec := Decoder.pair Decoder.bits Decoder.unary
  have htr' : ComputableInPolyTime (fun z => trials (dec.decode z).1) encBits encUnary :=
    htri.comp ((ComputableInPolyTime.fst encBits encUnary).comp dec.computableInPolyTime)
  have hstep :
      (fun st : ℕ × ℕ × ℕ =>
        (ProbComp.eval (pure (encPair encBits encUnary (x, st.1), st))).bind fun qa =>
          ((Q.countTrueQPT (fun z => trials (dec.decode z).1) htr').eval qa.1).bind fun ans =>
            ProbComp.eval (pure (OracleComp.selectUpdate qa.2
              (min (Decoder.unary.decode ans) (trials x))))) =
      (fun st : ℕ × ℕ × ℕ =>
        (pmfCountTrue (trials x) (Q.evalBit (encPair encBits encUnary (x, st.1)))).map
          (OracleComp.selectUpdate st)) := by
    funext st
    rw [ProbComp.eval_pure, PMF.pure_bind, ClassicalQPT.eval_countTrueQPT]
    have hdec : dec.decode (encPair encBits encUnary (x, st.1)) = (x, st.1) := dec.decode_enc _
    rw [hdec, PMF.bind_map]
    simp only [PMF.map]
    refine pmf_bind_congr_support _ _ _ fun c hc => ?_
    dsimp only [Function.comp_apply]
    rw [ProbComp.eval_pure, Decoder.unary.decode_enc c,
      Nat.min_eq_left (le_of_mem_support_pmfCountTrue hc)]
  dsimp only
  rw [hstep, pmfSelectBest, PMF.map_comp]
  rfl

/-! ### Indexed Error Lower Bound from `PQHasGap` -/

/-- If `pair` satisfies `PQHasGap pair gap`, then every uniform `ClassicalQPT` indexed family of
predictors `A` (receiving `(n, i, obs)`) eventually incurs prediction error at least
`(H(b | x) + gap n) / 2 - 1 / invTol n` simultaneously for all `i < candidates n`. -/
theorem PQHasGap.eventually_indexed_error_ge {pair : SamplablePair} {gap : ℕ → ℝ}
    (hpair : PQHasGap pair gap) (A : ClassicalQPT)
    {candidates invTol : ℕ → ℕ}
    (hcandidates : ComputableInPolyTime candidates encUnary encUnary)
    (hinvTol : ComputableInPolyTime invTol encUnary encUnary)
    (hinvTol_pos : ∀ n, 0 < invTol n) :
    ∀ᶠ n in atTop, ∀ i < candidates n,
      (PMF.conditionalEntropy (pair.joint n) + gap n) / 2 ≤
        (((ProbComp.eval (pair.sample n)).bind fun xb =>
          (A.evalBit (encPair (encPair encUnary encUnary) encBits ((n, i), xb.1))).map
            fun b => b == xb.2) false).toReal + 1 / (invTol n : ℝ) := by
  classical
  -- Build a single uniform `ClassicalQPT` predictor that empirically selects the best `i < cand n`
  -- using `selectBestQPT` on `trials n = (n + 1) * (4 * invTol n)^2` fresh samples, then runs `A`.
  let decIn := Decoder.pair Decoder.unary Decoder.bits
  have hnIn : ComputableInPolyTime (fun z => (decIn.decode z).1) encBits encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp decIn.computableInPolyTime
  have hobsIn : ComputableInPolyTime (fun z => (decIn.decode z).2) encBits encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp decIn.computableInPolyTime
  let decTest := Decoder.pair Decoder.bits Decoder.unary
  have hzT : ComputableInPolyTime (fun w => (decTest.decode w).1) encBits encBits :=
    (ComputableInPolyTime.fst encBits encUnary).comp decTest.computableInPolyTime
  have hiT : ComputableInPolyTime (fun w => (decTest.decode w).2) encBits encUnary :=
    (ComputableInPolyTime.snd encBits encUnary).comp decTest.computableInPolyTime
  have hnT : ComputableInPolyTime (fun w => (decIn.decode (decTest.decode w).1).1)
      encBits encUnary := hnIn.comp hzT
  -- Single trial for index `i` on parameter `n`: sample `(obs, truth) ← pair.sample n`,
  -- query `A` on `((n, i), obs)`, and output `[ans == truth]`.
  let trialPrep (w : List Bool) : ProbComp (List Bool) := do
    let z := (decTest.decode w).1
    let i := (decTest.decode w).2
    let n := (decIn.decode z).1
    let xb ← pair.sample n
    pure (encPair (encPair (encPair encUnary encUnary) encBits) encBool (((n, i), xb.1), xb.2))
  have htrialPrep : IsPPTOn encBits encBits trialPrep := by
    have hsamp : IsPPTOn encBits (encPair encBits encBool)
        (fun w => pair.sample (decIn.decode (decTest.decode w).1).1) :=
      pair.efficient.preprocess hnT
    have hret : ComputableInPolyTime
        (fun p : List Bool × (List Bool × Bool) =>
          encPair (encPair (encPair encUnary encUnary) encBits) encBool
            ((((decIn.decode (decTest.decode p.1).1).1, (decTest.decode p.1).2), p.2.1), p.2.2))
        (encPair encBits (encPair encBits encBool)) encBits := by
      have hp1 := ComputableInPolyTime.fst encBits (encPair encBits encBool)
      have hp2 := ComputableInPolyTime.snd encBits (encPair encBits encBool)
      exact (ComputableInPolyTime.of_eq
        (f := encPair (encPair (encPair encUnary encUnary) encBits) encBool) (encOut := encBits)
        fun _ => encBits_apply _).comp
        ((((hnT.comp hp1).prod (hiT.comp hp1)).prod
          ((ComputableInPolyTime.fst encBits encBool).comp hp2)).prod
          ((ComputableInPolyTime.snd encBits encBool).comp hp2))
    exact hsamp.bind_with hret.isPPTOn
  let decQ := Decoder.pair (Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) Decoder.bits)
    Decoder.bool
  let A_trial0 : ClassicalQPT :=
    (A.bindProb (fun q => pure (encPair (encPair encUnary encUnary) encBits (decQ.decode q).1))
      ((ComputableInPolyTime.of_eq (f := encPair (encPair encUnary encUnary) encBits)
        (encOut := encBits) fun _ => encBits_apply _).comp
        ((ComputableInPolyTime.fst _ encBool).comp decQ.computableInPolyTime)).isPPTOn).postProb
      (fun p => pure [p.2.headD false == (decQ.decode p.1).2])
      (by
        have htruth := (ComputableInPolyTime.snd _ encBool).comp
          (decQ.computableInPolyTime.comp (ComputableInPolyTime.fst encBits encBits))
        have hans : ComputableInPolyTime
            (fun p : List Bool × List Bool => p.2.headD false)
            (encPair encBits encBits) encBool :=
          (ComputableInPolyTime.headD false).comp (ComputableInPolyTime.snd encBits encBits)
        have hcmp := ComputableInPolyTime.beq hans htruth
        exact ((ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool)
          (encOut := encBits) fun b => by rw [encBits_apply, encBool_apply]).comp hcmp).isPPTOn)
  let A_trial : ClassicalQPT := A_trial0.bindProb trialPrep htrialPrep
  let trialsFn (z : List Bool) : ℕ :=
    let n := (decIn.decode z).1
    (n + 1) * (4 * invTol n) ^ 2
  have htrialsFn : ComputableInPolyTime trialsFn encBits encUnary :=
    (hnIn.unary_add' (.const 1)).unary_mul'
      ((ComputableInPolyTime.unary_pow 2).comp
        ((ComputableInPolyTime.const 4).unary_mul' (hinvTol.comp hnIn)))
  let selQ : ClassicalQPT :=
    A_trial.selectBestQPT (fun z => candidates (decIn.decode z).1) trialsFn
      (hcandidates.comp hnIn) htrialsFn
  let decPairBB := Decoder.pair Decoder.bits Decoder.bits
  let evalSel : ClassicalQPT :=
    A.bindProb (fun p =>
      let (z, bestRaw) := decPairBB.decode p
      let (n, obs) := decIn.decode z
      let i := Decoder.unary.decode bestRaw
      pure (encPair (encPair encUnary encUnary) encBits ((n, i), obs)))
      (by
        have hz := (ComputableInPolyTime.fst encBits encBits).comp decPairBB.computableInPolyTime
        have hb := (ComputableInPolyTime.snd encBits encBits).comp decPairBB.computableInPolyTime
        have hn := hnIn.comp hz
        have hobs := hobsIn.comp hz
        have hi := Decoder.unary.computableInPolyTime.comp hb
        exact ((ComputableInPolyTime.of_eq (f := encPair (encPair encUnary encUnary) encBits)
          (encOut := encBits) fun _ => encBits_apply _).comp ((hn.prod hi).prod hobs)).isPPTOn)
  let combined : ClassicalQPT := selQ.bindQPT evalSel
  -- Compute `combined.evalBit (n, obs)` exactly.
  have htrial_eval (n i : ℕ) (obs : List Bool) :
      A_trial.evalBit (encPair encBits encUnary (encPair encUnary encBits (n, obs), i)) =
        (ProbComp.eval (pair.sample n)).bind fun xb =>
          (A.evalBit (encPair (encPair encUnary encUnary) encBits ((n, i), xb.1))).map
            fun b => b == xb.2 := by
    dsimp only [A_trial, A_trial0]
    rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_bindProb, PMF.map_bind]
    dsimp only [trialPrep]
    rw [decTest.decode_enc, decIn.decode_enc]
    dsimp only
    rw [ProbComp.eval_bind, PMF.bind_bind]
    congr 1; funext xb
    rw [ProbComp.eval_pure, PMF.pure_bind, ClassicalQPT.eval_postProb, ClassicalQPT.eval_bindProb,
      ProbComp.eval_pure, PMF.pure_bind, decQ.decode_enc]
    dsimp only
    rw [decQ.decode_enc, PMF.map_bind, ClassicalQPT.evalBit_eq, PMF.map_comp]
    simp only [PMF.map]
    congr 1; funext ans
    rw [ProbComp.eval_pure, PMF.pure_bind]
    rfl
  have hcomb_eval (n : ℕ) (obs : List Bool) :
      combined.evalBit (encPair encUnary encBits (n, obs)) =
        (pmfSelectBest (candidates n) ((n + 1) * (4 * invTol n) ^ 2) fun i =>
          (ProbComp.eval (pair.sample n)).bind fun xb =>
            (A.evalBit (encPair (encPair encUnary encUnary) encBits ((n, i), xb.1))).map
              fun b => b == xb.2).bind fun i =>
          A.evalBit (encPair (encPair encUnary encUnary) encBits ((n, i), obs)) := by
    dsimp only [combined, selQ, evalSel]
    rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_bindQPT, ClassicalQPT.eval_selectBestQPT,
      PMF.bind_map, PMF.map_bind]
    have hcnt : candidates (decIn.decode (encPair encUnary encBits (n, obs))).1 = candidates n := by
      rw [decIn.decode_enc]
    have htri : trialsFn (encPair encUnary encBits (n, obs)) = (n + 1) * (4 * invTol n) ^ 2 := by
      dsimp only [trialsFn]; rw [decIn.decode_enc]
    rw [hcnt, htri]
    have htest_eq :
        (fun i => A_trial.evalBit
          (encPair encBits encUnary (encPair encUnary encBits (n, obs), i))) =
        (fun i => (ProbComp.eval (pair.sample n)).bind fun xb =>
          (A.evalBit (encPair (encPair encUnary encUnary) encBits ((n, i), xb.1))).map
            fun b => b == xb.2) := funext fun i => htrial_eval n i obs
    rw [htest_eq]
    congr 1; funext i
    dsimp only [Function.comp_apply]
    have h1 := decPairBB.decode_enc (encPair encUnary encBits (n, obs), encUnary i)
    have h2 := decIn.decode_enc (n, obs)
    have h3 := Decoder.unary.decode_enc i
    rw [ClassicalQPT.eval_bindProb]
    simp only [h1, h2, h3, ProbComp.eval_pure, PMF.pure_bind, ClassicalQPT.evalBit_eq]
  -- Tail bound: `candidates n * (1 / 2)^n * (2 * invTol n) ≤ 1` eventually.
  have hneg : Negligible (fun n =>
      (candidates n : ℝ≥0) * (2 * invTol n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n) :=
    ((negligible_geometric (ratio := (1 / 2 : ℝ≥0)) (by norm_num)).polynomiallyBounded_mul
      (hcandidates.polynomiallyBounded.mul
        ((PolynomiallyBounded.const 2).mul hinvTol.polynomiallyBounded))).congr
      (fun n => by push_cast; ring)
  have hsmall : ∀ᶠ n in atTop,
      (candidates n : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 / (2 * (invTol n : ℝ)) := by
    have h0 := (negligible_iff_coe.mp hneg 0).eventually_le_const (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h0] with n hn
    have ht : (0 : ℝ) < 2 * (invTol n : ℝ) := by exact_mod_cast Nat.mul_pos two_pos (hinvTol_pos n)
    rw [le_div_iff₀ ht]
    simp only [pow_zero, one_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hn
    linarith
  filter_upwards [hpair.eventually_error_ge combined, hsmall] with n herr hsm
  intro i hi
  let test (j : ℕ) : PMF Bool :=
    (ProbComp.eval (pair.sample n)).bind fun xb =>
      (A.evalBit (encPair (encPair encUnary encUnary) encBits ((n, j), xb.1))).map
        fun b => b == xb.2
  have hcomb_err :
      (((ProbComp.eval (pair.sample n)).bind fun xb =>
        (combined.evalBit (encPair encUnary encBits (n, xb.1))).map fun b =>
          decide (b ≠ xb.2)) true).toReal =
      (((pmfSelectBest (candidates n) ((n + 1) * (4 * invTol n) ^ 2) test).bind test)
        false).toReal := by
    congr 1
    have hrew :
        ((ProbComp.eval (pair.sample n)).bind fun xb =>
          (combined.evalBit (encPair encUnary encBits (n, xb.1))).map fun b =>
            decide (b ≠ xb.2)) =
        (ProbComp.eval (pair.sample n)).bind fun xb =>
          (pmfSelectBest (candidates n) ((n + 1) * (4 * invTol n) ^ 2) test).bind fun j =>
            (A.evalBit (encPair (encPair encUnary encUnary) encBits ((n, j), xb.1))).map
              fun b => decide (b ≠ xb.2) := by
      congr 1; funext xb; rw [hcomb_eval n xb.1, PMF.map_bind]
    rw [hrew, PMF.bind_comm]
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun j => congrArg _ ?_
    dsimp only [test]
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun xb => congrArg _ ?_
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun b => ?_
    cases b <;> cases xb.2 <;> simp
  have hsel := pmfSelectBest_test_error_le (candidates n) n (4 * invTol n)
    (Nat.mul_pos (by decide) (hinvTol_pos n)) test i hi
  have hinv_eq : (2 : ℝ) / ((4 * invTol n : ℕ) : ℝ) = 1 / (2 * (invTol n : ℝ)) := by
    push_cast; ring
  have hhalf : 1 / (2 * (invTol n : ℝ)) + 1 / (2 * (invTol n : ℝ)) = 1 / (invTol n : ℝ) := by
    ring
  rw [hcomb_err] at herr
  linarith


end Papers.arxiv_2506_19542
