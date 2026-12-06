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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Probability.PMF.Bind
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Quantum Producer–Consumer Composition Combinators

This module provides quantum-state producer/consumer composition combinators for `QuantumOutputQPT`
and `QuantumInputQPT` on top of `Papers.arxiv_2506_19542.QPTCombinators`:

## Main definitions

* `QuantumInputQPT.preprocess`, `QuantumInputQPT.postprocess`: classical input/output wrapping for
  quantum-input QPT algorithms.
* `QuantumOutputQPT.feedToInput`: feed a single quantum output state from `Q_out` into `Q_in`.
* `QuantumOutputQPT.feedParallelToInput`: prepare `ℓ |x|` independent tensor copies of `Q_out` on
  `x` and feed their `tensorTuple` into `Q_in`.

## Main results

* `QuantumInputQPT.eval_preprocess`, `QuantumInputQPT.eval_postprocess`: exact distribution laws.
* `QuantumOutputQPT.eval_feedToInput`, `QuantumOutputQPT.eval_feedParallelToInput`: exact
  single-copy and `PMF.iid` multi-copy tensor composition laws.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped Kronecker NNReal ComplexOrder

/-- Embedding a prefix state `ρ` on `[0, q)` inside `M` qubits factors through any intermediate
width `w` (`q ≤ w ≤ M`) via `productDevice` at offset `0`. -/
private theorem toDevice_eq_productDevice_zero {q w M : ℕ} (hqw : q ≤ w) (hwM : w ≤ M)
    (ρ : QuantumState q) :
    ρ.toDevice (le_trans hqw hwM) =
      productDevice (off := 0) (by simpa using hwM) (ρ.toDevice hqw)
        (QuantumState.zero (M - w)) := by
  apply DeviceState.ext
  · ext p r
    rw [productDevice_density, QuantumState.toDevice_density, QuantumState.toDevice_density,
      QuantumState.embedPrefix_density, QuantumState.embedPrefix_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply]
    have hp1 : (QuantumState.splitPrefix hqw (splitBlock (off := 0) (by simpa using hwM) p.1).1).1 =
        (QuantumState.splitPrefix (le_trans hqw hwM) p.1).1 := by
      funext i
      simp only [QuantumState.splitPrefix_apply,
        splitBlock_apply]
      exact congrArg p.1 (Fin.ext (by simp))
    have hr1 : (QuantumState.splitPrefix hqw (splitBlock (off := 0) (by simpa using hwM) r.1).1).1 =
        (QuantumState.splitPrefix (le_trans hqw hwM) r.1).1 := by
      funext i
      simp only [QuantumState.splitPrefix_apply, splitBlock_apply]
      exact congrArg r.1 (Fin.ext (by simp))
    have hzero_iff (y : Fin M → Bool) :
        (QuantumState.splitPrefix (le_trans hqw hwM) y).2 = (fun _ => false) ↔
        (QuantumState.splitPrefix hqw (splitBlock (off := 0) (by simpa using hwM) y).1).2 =
            (fun _ => false) ∧
          (splitBlock (off := 0) (by simpa using hwM) y).2 = (fun _ => false) := by
      constructor
      · intro hy
        refine ⟨funext fun i => ?_, funext fun i => ?_⟩
        · have := congrFun hy ⟨i.val, by omega⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply] using this
        · have := congrFun hy ⟨w - q + i.val, by omega⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply,
            show q + (w - q + i.val) = i.val + w by
            omega] using this
      · rintro ⟨h1, h2⟩
        funext i
        by_cases hi : q + i.val < w
        · have := congrFun h1 ⟨i.val, by omega⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply] using this
        · have := congrFun h2 ⟨q + i.val - w, by omega⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply,
            show q + i.val - w + w = q + i.val by
            omega] using this
    rw [hp1, hr1]
    by_cases hp : (QuantumState.splitPrefix (le_trans hqw hwM) p.1).2 = fun _ => false <;>
      by_cases hr : (QuantumState.splitPrefix (le_trans hqw hwM) r.1).2 = fun _ => false
    · have hp' := (hzero_iff p.1).mp hp
      have hr' := (hzero_iff r.1).mp hr
      simp [hp, hr, hp'.1, hp'.2, hr'.1, hr'.2]
    · have hr' := mt (hzero_iff r.1).mpr hr
      by_cases h1 : (QuantumState.splitPrefix hqw
          (splitBlock (off := 0) (by simpa using hwM) r.1).1).2 = fun _ => false
      · have h2 : (splitBlock (off := 0) (by simpa using hwM) r.1).2 ≠ fun _ => false :=
          fun h2 => hr' ⟨h1, h2⟩
        simp [hr, h2]
      · simp [hr, h1]
    · have hp' := mt (hzero_iff p.1).mpr hp
      by_cases h1 : (QuantumState.splitPrefix hqw
          (splitBlock (off := 0) (by simpa using hwM) p.1).1).2 = fun _ => false
      · have h2 : (splitBlock (off := 0) (by simpa using hwM) p.1).2 ≠ fun _ => false :=
          fun h2 => hp' ⟨h1, h2⟩
        simp [hp, h2]
      · simp [hp, h1]
    · have hp' := mt (hzero_iff p.1).mpr hp
      by_cases h1 : (QuantumState.splitPrefix hqw
          (splitBlock (off := 0) (by simpa using hwM) p.1).1).2 = fun _ => false
      · have h2 : (splitBlock (off := 0) (by simpa using hwM) p.1).2 ≠ fun _ => false :=
          fun h2 => hp' ⟨h1, h2⟩
        simp [hp, h2]
      · simp [hp, h1]
  · rfl

/-- Pre-compose a `QuantumInputQPT` algorithm with a polynomial-time classical map `f`. -/
noncomputable def QuantumInputQPT.preprocess (Q : QuantumInputQPT) (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits) : QuantumInputQPT :=
  have hcomp : ComputableInPolyTime (fun p : List Bool × ℕ => Q.width (f p.1).length p.2)
      (encPair encBits encUnary) encUnary :=
    Q.polyTime_width.comp
      ((ComputableInPolyTime.length_bits.comp (hf.comp (ComputableInPolyTime.fst encBits
        encUnary))).prod (ComputableInPolyTime.snd encBits encUnary))
  let hpb := exists_poly_bound hcomp
  let c := Classical.choose hpb
  let d := Classical.choose (Classical.choose_spec hpb)
  { width := fun n q => max q (c * (2 * n + 1 + q + 1) ^ d)
    program := fun p => shiftProgram 0 (Q.width (f p.1).length p.2) (Q.program (f p.1, p.2))
    polyTime_width := by
      have hf1 := ComputableInPolyTime.fst encUnary encUnary
      have hf2 := ComputableInPolyTime.snd encUnary encUnary
      have hinner : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.1 + 1 + p.2 + 1)
          (encPair encUnary encUnary) encUnary :=
        ((((ComputableInPolyTime.const 2).unary_mul' hf1).unary_add' (.const 1)).unary_add'
          hf2).unary_add' (.const 1)
      have hpoly : ComputableInPolyTime (fun p : ℕ × ℕ => c * (2 * p.1 + 1 + p.2 + 1) ^ d)
          (encPair encUnary encUnary) encUnary :=
        (ComputableInPolyTime.const c).unary_mul' ((ComputableInPolyTime.unary_pow d).comp hinner)
      exact ComputableInPolyTime.unary_max.comp (hf2.prod hpoly)
    inWidth_le := fun _ _ => le_max_left _ _
    oraclePPT := by
      have hf' : ComputableInPolyTime (fun p : List Bool × ℕ => (f p.1, p.2))
          (encPair encBits encUnary) (encPair encBits encUnary) :=
        (hf.comp (ComputableInPolyTime.fst encBits encUnary)).prod
          (ComputableInPolyTime.snd encBits encUnary)
      exact isOraclePPTOn_shiftProgram Q.oraclePPT hf' (.const 0) hcomp }

/-- Exact output distribution of `QuantumInputQPT.preprocess`. -/
@[simp] theorem QuantumInputQPT.eval_preprocess (Q : QuantumInputQPT) (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    (Q.preprocess f hf).eval x ρ = Q.eval (f x) ρ := by
  classical
  have hcomp : ComputableInPolyTime (fun p : List Bool × ℕ => Q.width (f p.1).length p.2)
      (encPair encBits encUnary) encUnary :=
    Q.polyTime_width.comp
      ((ComputableInPolyTime.length_bits.comp (hf.comp (ComputableInPolyTime.fst encBits
        encUnary))).prod (ComputableInPolyTime.snd encBits encUnary))
  set hpb := exists_poly_bound hcomp
  set c := Classical.choose hpb
  set d := Classical.choose (Classical.choose_spec hpb)
  have hbound : Q.width (f x).length q ≤ c * (2 * x.length + 1 + q + 1) ^ d := by
    have hle := Classical.choose_spec (Classical.choose_spec hpb) (x, q)
    rw [length_encPair, encUnary_apply, List.length_replicate] at hle
    exact hle
  have hw_le : Q.width (f x).length q ≤ max q (c * (2 * x.length + 1 + q + 1) ^ d) :=
    le_trans hbound (le_max_right _ _)
  rw [QuantumInputQPT.eval_eq, QuantumInputQPT.eval_eq]
  change (ProbOracleComp.runWith (qHandler (max q (c * (2 * x.length + 1 + q + 1) ^ d)))
      (shiftProgram 0 (Q.width (f x).length q) (Q.program (f x, q)))
      (ρ.toDevice (le_max_left _ _))).map Prod.fst = _
  rw [toDevice_eq_productDevice_zero (Q.inWidth_le (f x).length q) hw_le,
    runWith_shiftProgram_product (off := 0) (by simpa using hw_le), PMF.map_comp]
  rfl

/-- Post-compose a `QuantumInputQPT` algorithm with a polynomial-time function `g`. -/
def QuantumInputQPT.postprocess (Q : QuantumInputQPT) (g : List Bool → List Bool)
    (hg : ComputableInPolyTime g encBits encBits) : QuantumInputQPT where
  width := Q.width
  program p := g <$> Q.program p
  polyTime_width := Q.polyTime_width
  inWidth_le := Q.inWidth_le
  oraclePPT := Q.oraclePPT.map hg

/-- Exact output distribution of `QuantumInputQPT.postprocess`. -/
@[simp] theorem QuantumInputQPT.eval_postprocess (Q : QuantumInputQPT) (g : List Bool → List Bool)
    (hg : ComputableInPolyTime g encBits encBits) (x : List Bool) {q : ℕ} (ρ : QuantumState q) :
    (Q.postprocess g hg).eval x ρ = (Q.eval x ρ).map g := by
  rw [QuantumInputQPT.eval_eq, QuantumInputQPT.eval_eq]
  simp only [QuantumInputQPT.postprocess, ProbOracleComp.runWith_map, PMF.map_comp]
  rfl

/-- Feed the quantum state produced by `Q_out` on `x` directly into `Q_in` on `x`, resetting all
ancilla qubits of `Q_out` between the two stages. -/
def QuantumOutputQPT.feedToInput (Q_out : QuantumOutputQPT) (Q_in : QuantumInputQPT) :
    ClassicalQPT where
  width n := max (Q_out.width n) (Q_in.width n (Q_out.outWidth n))
  program x := do
    let M := max (Q_out.width x.length) (Q_in.width x.length (Q_out.outWidth x.length))
    shiftProgram 0 (Q_out.width x.length) (Q_out.program x)
    resetRange (Q_out.outWidth x.length) (M - Q_out.outWidth x.length)
    shiftProgram 0 (Q_in.width x.length (Q_out.outWidth x.length))
      (Q_in.program (x, Q_out.outWidth x.length))
  polyTime_width := by
    have hq_in : ComputableInPolyTime (fun n => Q_in.width n (Q_out.outWidth n)) encUnary
        encUnary :=
      Q_in.polyTime_width.comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).prod Q_out.polyTime_outWidth)
    exact ComputableInPolyTime.unary_max.comp (Q_out.polyTime_width.prod hq_in)
  oraclePPT := by
    have hq_in : ComputableInPolyTime (fun n => Q_in.width n (Q_out.outWidth n)) encUnary
        encUnary :=
      Q_in.polyTime_width.comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).prod Q_out.polyTime_outWidth)
    have hM : ComputableInPolyTime
        (fun x : List Bool =>
          max (Q_out.width x.length) (Q_in.width x.length (Q_out.outWidth x.length)))
        encBits encUnary :=
      (ComputableInPolyTime.unary_max.comp (Q_out.polyTime_width.prod hq_in)).comp
        ComputableInPolyTime.length_bits
    have h1 : IsOraclePPTOn (Operation := DeviceOp) encBits encUnit
        (fun x => shiftProgram 0 (Q_out.width x.length) (Q_out.program x)) :=
      isOraclePPTOn_shiftProgram Q_out.oraclePPT (ComputableInPolyTime.id' (encIn := encBits))
        (.const 0) (Q_out.polyTime_width.comp ComputableInPolyTime.length_bits)
    have h2 : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnit) encUnit
        (fun p : List Bool × Unit =>
          resetRange (Q_out.outWidth p.1.length)
            (max (Q_out.width p.1.length) (Q_in.width p.1.length (Q_out.outWidth p.1.length)) -
              Q_out.outWidth p.1.length)) := by
      have hout : ComputableInPolyTime (fun p : List Bool × Unit => Q_out.outWidth p.1.length)
          (encPair encBits encUnit) encUnary :=
        Q_out.polyTime_outWidth.comp
          (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encUnit))
      exact isOraclePPTOn_resetRange hout
        ((hM.comp (ComputableInPolyTime.fst encBits encUnit)).unary_sub' hout)
    have h3 : IsOraclePPTOn (Operation := DeviceOp) (encPair (encPair encBits encUnit) encUnit)
        encBits
        (fun p : (List Bool × Unit) × Unit =>
          shiftProgram 0 (Q_in.width p.1.1.length (Q_out.outWidth p.1.1.length))
            (Q_in.program (p.1.1, Q_out.outWidth p.1.1.length))) := by
      have hx : ComputableInPolyTime (fun p : (List Bool × Unit) × Unit => p.1.1)
          (encPair (encPair encBits encUnit) encUnit) encBits :=
        (ComputableInPolyTime.fst encBits encUnit).comp
          (ComputableInPolyTime.fst (encPair encBits encUnit) encUnit)
      have hout : ComputableInPolyTime
          (fun p : (List Bool × Unit) × Unit => Q_out.outWidth p.1.1.length)
          (encPair (encPair encBits encUnit) encUnit) encUnary :=
        Q_out.polyTime_outWidth.comp (ComputableInPolyTime.length_bits.comp hx)
      have hwin : ComputableInPolyTime
          (fun p : (List Bool × Unit) × Unit =>
            Q_in.width p.1.1.length (Q_out.outWidth p.1.1.length))
          (encPair (encPair encBits encUnit) encUnit) encUnary :=
        Q_in.polyTime_width.comp ((ComputableInPolyTime.length_bits.comp hx).prod hout)
      exact isOraclePPTOn_shiftProgram Q_in.oraclePPT (hx.prod hout) (.const 0) hwin
    exact h1.bind_with (h2.bind_with h3)

/-- Exact composition law for `QuantumOutputQPT.feedToInput`: sampling `ρ ← Q_out.eval x` and
evaluating `Q_in.eval x ρ`. -/
@[simp] theorem QuantumOutputQPT.eval_feedToInput (Q_out : QuantumOutputQPT)
    (Q_in : QuantumInputQPT) (x : List Bool) :
    (Q_out.feedToInput Q_in).eval x = (Q_out.eval x).bind (Q_in.eval x) := by
  set M := max (Q_out.width x.length) (Q_in.width x.length (Q_out.outWidth x.length))
  have hw_out : Q_out.width x.length ≤ M := le_max_left _ _
  have hw_in : Q_in.width x.length (Q_out.outWidth x.length) ≤ M := le_max_right _ _
  have hqM : Q_out.outWidth x.length ≤ M := le_trans (Q_out.outWidth_le x.length) hw_out
  rw [ClassicalQPT.eval_eq, QuantumOutputQPT.eval_eq, PMF.bind_map]
  simp only [QuantumOutputQPT.feedToInput]
  rw [ProbOracleComp.runWith_bind,
    ← productDevice_zero (off := 0) (w := Q_out.width x.length) (m := M) (by simpa using hw_out),
    runWith_shiftProgram_product (off := 0) (w := Q_out.width x.length) (m := M)
      (by simpa using hw_out),
    PMF.map_bind, PMF.bind_map]
  congr 1; funext p
  dsimp only [Function.comp_apply]
  rw [runWith_resetRange_suffix_bind hqM]
  have htrace_eq :
      (deviceToQuantumState (productDevice (off := 0) (by simpa using hw_out) p.2
        (QuantumState.zero (M - Q_out.width x.length)))).traceSuffix hqM =
      (deviceToQuantumState p.2).traceSuffix (Q_out.outWidth_le x.length) := by
    ext u v
    rw [QuantumState.traceSuffix_density, QuantumState.traceSuffix_density]
    simp only [partialTraceRight_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, deviceToQuantumState_density, productDevice_density]
    let eZ : (Fin (M - Q_out.outWidth x.length) → Bool) ≃
        (Fin (Q_out.width x.length - Q_out.outWidth x.length) → Bool) ×
          (Fin (M - Q_out.width x.length) → Bool) :=
      { toFun := fun z =>
          (fun i => z ⟨i.val, by have := Q_out.outWidth_le x.length; omega⟩,
           fun j => z ⟨Q_out.width x.length - Q_out.outWidth x.length + j.val, by
             have := Q_out.outWidth_le x.length; omega⟩)
        invFun := fun ab i =>
          if hi : i.val < Q_out.width x.length - Q_out.outWidth x.length then ab.1 ⟨i.val, hi⟩
          else ab.2 ⟨i.val - (Q_out.width x.length - Q_out.outWidth x.length), by
            have := Q_out.outWidth_le x.length; omega⟩
        left_inv := fun z => by
          funext i
          by_cases hi : i.val < Q_out.width x.length - Q_out.outWidth x.length
          · simp [hi]
          · simp only [hi, ↓reduceDIte]
            exact congrArg z (Fin.ext (by dsimp; omega))
        right_inv := fun ⟨a, b⟩ => by
          ext i
          · simp [i.isLt]
          · have hnot : ¬ (Q_out.width x.length - Q_out.outWidth x.length + i.val <
                Q_out.width x.length - Q_out.outWidth x.length) := by omega
            simp only [hnot, ↓reduceDIte]
            exact congrArg b (Fin.ext (by dsimp; omega)) }
    rw [← Equiv.sum_comp eZ.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z1 _ => ?_
    have hsplit1 (w : Fin (Q_out.outWidth x.length) → Bool)
        (z2 : Fin (M - Q_out.width x.length) → Bool) :
        (splitBlock (off := 0) (by simpa using hw_out)
          ((QuantumState.splitPrefix hqM).symm (w, eZ.symm (z1, z2)))).1 =
        (QuantumState.splitPrefix (Q_out.outWidth_le x.length)).symm (w, z1) := by
      funext i
      simp only [splitBlock_apply,
        QuantumState.splitPrefix_symm_apply, Equiv.coe_fn_symm_mk,
        Nat.zero_add, eZ]
      by_cases hi : i.val < Q_out.outWidth x.length
      · simp [hi]
      · have hi2 : i.val - Q_out.outWidth x.length <
            Q_out.width x.length - Q_out.outWidth x.length := by omega
        simp [hi, hi2]
    have hsplit2 (w : Fin (Q_out.outWidth x.length) → Bool)
        (z2 : Fin (M - Q_out.width x.length) → Bool) :
        (splitBlock (off := 0) (by simpa using hw_out)
          ((QuantumState.splitPrefix hqM).symm (w, eZ.symm (z1, z2)))).2 = z2 := by
      funext i
      simp only [splitBlock_apply,
        QuantumState.splitPrefix_symm_apply, Equiv.coe_fn_symm_mk,
        Nat.not_lt_zero, ↓reduceIte, eZ]
      have h1 : ¬ (i.val + Q_out.width x.length < Q_out.outWidth x.length) := by
        have := Q_out.outWidth_le x.length; omega
      have h2 : ¬ (i.val + Q_out.width x.length - Q_out.outWidth x.length <
          Q_out.width x.length - Q_out.outWidth x.length) := by
        have := Q_out.outWidth_le x.length; omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg z2 (Fin.ext (by have := Q_out.outWidth_le x.length; dsimp; omega))
    simp_rw [hsplit1, hsplit2]
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [QuantumState.zero_density, pureState_apply, ket_apply]
    · intro z2 _ hz2
      simp [QuantumState.zero_density, pureState_apply, ket_apply, hz2]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [htrace_eq,
    toDevice_eq_productDevice_zero (Q_in.inWidth_le x.length (Q_out.outWidth x.length)) hw_in,
    runWith_shiftProgram_product (off := 0) (by simpa using hw_in), PMF.map_comp,
    QuantumInputQPT.eval_eq]
  rfl

/-- Tracing out wires `[(j + 1) * q, m)` after running a `w`-qubit state `s` on `[j * q, j * q + w)`
beside `ρ_pref` on `[0, j * q)` and `|0⟩` on `[j * q + w, m)` yields
`(ρ_pref.tensor ((deviceToQuantumState s).traceSuffix hqw)).cast _`. -/
private theorem traceSuffix_productDevice_step {j q w m : ℕ}
    (hqw : q ≤ w) (hjm : j * q + w ≤ m)
    (ρ_pref : QuantumState (j * q)) (s : DeviceState w Unit Unit) :
    (deviceToQuantumState
      (productDevice (off := j * q) hjm s
        (ρ_pref.embedPrefix (by omega : j * q ≤ m - w)))).traceSuffix
      (by rw [Nat.add_mul, one_mul]; omega : (j + 1) * q ≤ m) =
    (ρ_pref.tensor ((deviceToQuantumState s).traceSuffix hqw)).cast
      (by rw [Nat.add_mul, one_mul]) := by
  have h1 : (j + 1) * q ≤ m := by rw [Nat.add_mul, one_mul]; omega
  ext u v
  rw [QuantumState.traceSuffix_density, QuantumState.cast_density, QuantumState.tensor_density]
  simp only [partialTraceRight_apply, Matrix.reindex_apply, Equiv.symm_symm,
    Matrix.submatrix_apply, deviceToQuantumState_density, productDevice_density,
    QuantumState.embedPrefix_density, Matrix.kroneckerMap_apply, QuantumState.traceSuffix_density,
    Finset.mul_sum]
  let eZ : (Fin (m - (j + 1) * q) → Bool) ≃
      (Fin (w - q) → Bool) × (Fin (m - w - j * q) → Bool) :=
    { toFun := fun z =>
        (fun i => z ⟨i.val, by rw [Nat.add_mul, one_mul]; omega⟩,
         fun i => z ⟨(w - q) + i.val, by rw [Nat.add_mul, one_mul]; omega⟩)
      invFun := fun ab i =>
        if hi : i.val < w - q then ab.1 ⟨i.val, hi⟩
        else ab.2 ⟨i.val - (w - q), by
          have hiLt := i.isLt
          have hmul : (j + 1) * q = j * q + q := by rw [Nat.add_mul, one_mul]
          omega⟩
      left_inv := fun z => by
        funext i
        by_cases hi : i.val < w - q
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          exact congrArg z (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨a, b⟩ => by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (w - q + i.val < w - q) := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg b (Fin.ext (by dsimp; omega)) }
  rw [← Equiv.sum_comp eZ.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z1 _ => ?_
  have hcast_eq : j * q + q = (j + 1) * q := by rw [Nat.add_mul, one_mul]
  have hsp1 (x : Fin ((j + 1) * q) → Bool) (z2 : Fin (m - w - j * q) → Bool) :
      (splitBlock (off := j * q) hjm ((QuantumState.splitPrefix h1).symm (x, eZ.symm (z1, z2)))).1 =
      (QuantumState.splitPrefix hqw).symm
        ((QuantumState.splitAdd (j * q) q (x ∘ Fin.cast hcast_eq)).2, z1) := by
    funext i
    simp only [splitBlock_apply,
      QuantumState.splitPrefix_symm_apply, QuantumState.splitAdd_apply,
      Equiv.coe_fn_symm_mk, Function.comp_apply, eZ]
    by_cases hi : i.val < q
    · have hi1 : j * q + i.val < (j + 1) * q := by rw [Nat.add_mul, one_mul]; omega
      simp only [hi, hi1, ↓reduceDIte]
      exact congrArg x (Fin.ext (by simp))
    · have hi1 : ¬ (j * q + i.val < (j + 1) * q) := by rw [Nat.add_mul, one_mul]; omega
      have hi2 : j * q + i.val - (j + 1) * q < w - q := by rw [Nat.add_mul, one_mul]; omega
      simp only [hi, hi1, hi2, ↓reduceDIte]
      exact congrArg z1 (Fin.ext (by dsimp; rw [Nat.add_mul, one_mul]; omega))
  have hsp2_1 (x : Fin ((j + 1) * q) → Bool) (z2 : Fin (m - w - j * q) → Bool) :
      (QuantumState.splitPrefix (by omega : j * q ≤ m - w)
        (splitBlock (off := j * q) hjm
          ((QuantumState.splitPrefix h1).symm (x, eZ.symm (z1, z2)))).2).1 =
      (QuantumState.splitAdd (j * q) q (x ∘ Fin.cast hcast_eq)).1 := by
    funext i
    simp only [QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
      splitBlock_apply, QuantumState.splitAdd_apply,
      Function.comp_apply]
    have hi1 : i.val < j * q := i.isLt
    have hi2 : i.val < (j + 1) * q := by rw [Nat.add_mul, one_mul]; omega
    simp only [Fin.castLE, hi1, hi2, ↓reduceIte, ↓reduceDIte]
    exact congrArg x (Fin.ext (by simp))
  have hsp2_2 (x : Fin ((j + 1) * q) → Bool) (z2 : Fin (m - w - j * q) → Bool) :
      (QuantumState.splitPrefix (by omega : j * q ≤ m - w)
        (splitBlock (off := j * q) hjm
          ((QuantumState.splitPrefix h1).symm (x, eZ.symm (z1, z2)))).2).2 = z2 := by
    funext i
    simp only [QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
      splitBlock_apply, Equiv.coe_fn_symm_mk, eZ]
    have hnot1 : ¬ (j * q + i.val < j * q) := by omega
    have hnot2 : ¬ (j * q + i.val + w < (j + 1) * q) := by rw [Nat.add_mul, one_mul]; omega
    have hnot3 : ¬ (j * q + i.val + w - (j + 1) * q < w - q) := by rw [Nat.add_mul, one_mul]; omega
    simp only [hnot1, hnot2, hnot3, ↓reduceIte, ↓reduceDIte]
    exact congrArg z2 (Fin.ext (by dsimp; rw [Nat.add_mul, one_mul]; omega))
  simp_rw [hsp1, hsp2_1, hsp2_2]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp only [QuantumState.zero_density, pureState_apply, ket_apply, ↓reduceIte, star_one,
      mul_one]
    rw [mul_comm]
  · intro z2 _ hz2
    simp [QuantumState.zero_density, pureState_apply, ket_apply, hz2]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Embedding `ρ_pref` on `[0, j * q)` inside `M` qubits factors as `productDevice` with
`zeroDevice w` at offset `j * q` whenever `j * q + w ≤ M`. -/
private theorem toDevice_eq_productDevice_offset {j q w M : ℕ} (hjm : j * q + w ≤ M)
    (ρ_pref : QuantumState (j * q)) :
    ρ_pref.toDevice (by omega : j * q ≤ M) =
      productDevice (off := j * q) hjm (zeroDevice w)
        (ρ_pref.embedPrefix (by omega : j * q ≤ M - w)) := by
  apply DeviceState.ext
  · ext p r
    rw [productDevice_density, QuantumState.toDevice_density, zeroDevice_density,
      QuantumState.embedPrefix_density, QuantumState.embedPrefix_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply]
    have hp1 : (QuantumState.splitPrefix (by omega : j * q ≤ M - w)
        (splitBlock (off := j * q) hjm p.1).2).1 =
        (QuantumState.splitPrefix (by omega : j * q ≤ M) p.1).1 := by
      funext i
      simp only [QuantumState.splitPrefix_apply,
        splitBlock_apply, Fin.castLE, i.isLt,
        ↓reduceIte]
    have hr1 : (QuantumState.splitPrefix (by omega : j * q ≤ M - w)
        (splitBlock (off := j * q) hjm r.1).2).1 =
        (QuantumState.splitPrefix (by omega : j * q ≤ M) r.1).1 := by
      funext i
      simp only [QuantumState.splitPrefix_apply, splitBlock_apply, Fin.castLE,
        i.isLt,
        ↓reduceIte]
    have hzero_iff (y : Fin M → Bool) :
        (QuantumState.splitPrefix (by omega : j * q ≤ M) y).2 = (fun _ => false) ↔
        (splitBlock (off := j * q) hjm y).1 = (fun _ => false) ∧
          (QuantumState.splitPrefix (by omega : j * q ≤ M - w)
            (splitBlock (off := j * q) hjm y).2).2 = (fun _ => false) := by
      constructor
      · intro hy
        refine ⟨funext fun i => ?_, funext fun i => ?_⟩
        · have := congrFun hy ⟨i.val, by omega⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply] using this
        · have := congrFun hy ⟨w + i.val, by omega⟩
          have hnot : ¬ (j * q + i.val < j * q) := by omega
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply, hnot, show j * q + i.val + w =
            j * q + (w + i.val) by omega] using this
      · rintro ⟨h1, h2⟩
        funext i
        by_cases hi : i.val < w
        · have := congrFun h1 ⟨i.val, hi⟩
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply] using this
        · have := congrFun h2 ⟨i.val - w, by omega⟩
          have hnot : ¬ (j * q + (i.val - w) < j * q) := by omega
          simpa [QuantumState.splitPrefix_apply, splitBlock_apply, hnot,
            show j * q + (i.val - w) + w =
            j * q + i.val by omega] using this
    rw [hp1, hr1]
    by_cases hp : (QuantumState.splitPrefix (by omega : j * q ≤ M) p.1).2 = fun _ => false <;>
      by_cases hr : (QuantumState.splitPrefix (by omega : j * q ≤ M) r.1).2 = fun _ => false
    · have hp' := (hzero_iff p.1).mp hp
      have hr' := (hzero_iff r.1).mp hr
      simp [hp, hr, hp'.1, hp'.2, hr'.1, hr'.2]
    · have hr' := mt (hzero_iff r.1).mpr hr
      by_cases h1 : (splitBlock (off := j * q) hjm r.1).1 = fun _ => false
      · have h2 : (QuantumState.splitPrefix (by omega : j * q ≤ M - w)
            (splitBlock (off := j * q) hjm r.1).2).2 ≠ fun _ => false :=
          fun h2 => hr' ⟨h1, h2⟩
        simp [hr, h2]
      · simp [hr, h1]
    · have hp' := mt (hzero_iff p.1).mpr hp
      by_cases h1 : (splitBlock (off := j * q) hjm p.1).1 = fun _ => false
      · have h2 : (QuantumState.splitPrefix (by omega : j * q ≤ M - w)
            (splitBlock (off := j * q) hjm p.1).2).2 ≠ fun _ => false :=
          fun h2 => hp' ⟨h1, h2⟩
        simp [hp, h2]
      · simp [hp, h1]
    · have hp' := mt (hzero_iff p.1).mpr hp
      by_cases h1 : (splitBlock (off := j * q) hjm p.1).1 = fun _ => false
      · have h2 : (QuantumState.splitPrefix (by omega : j * q ≤ M - w)
            (splitBlock (off := j * q) hjm p.1).2).2 ≠ fun _ => false :=
          fun h2 => hp' ⟨h1, h2⟩
        simp [hp, h2]
      · simp [hp, h1]
  · rfl

/-- Prepare `ℓ |x|` independent tensor copies of `Q_out` on `x` (each of `Q_out.outWidth |x|`
qubits) and feed the resulting `tensorTuple` into `Q_in` on `x`. -/
def QuantumOutputQPT.feedParallelToInput (Q_out : QuantumOutputQPT)
    (ℓ : ℕ → ℕ) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (Q_in : QuantumInputQPT) : ClassicalQPT where
  width n := max (ℓ n * Q_out.outWidth n + Q_out.width n) (Q_in.width n (ℓ n * Q_out.outWidth n))
  program x :=
    let n := x.length
    let q := Q_out.outWidth n
    let w := Q_out.width n
    let k := ℓ n
    let M := max (k * q + w) (Q_in.width n (k * q))
    OracleComp.iterate k
      (fun idx =>
        shiftProgram (idx * q) w (Q_out.program x) >>= fun _ =>
          (fun _ => idx + 1) <$> resetRange ((idx + 1) * q) (M - (idx + 1) * q))
      0 >>= fun _ =>
        shiftProgram 0 (Q_in.width n (k * q)) (Q_in.program (x, k * q))
  polyTime_width := by
    have hid := ComputableInPolyTime.id' (encIn := encUnary)
    have hkq : ComputableInPolyTime (fun n => ℓ n * Q_out.outWidth n) encUnary encUnary :=
      hℓ.unary_mul' Q_out.polyTime_outWidth
    exact ComputableInPolyTime.unary_max.comp
      ((hkq.unary_add' Q_out.polyTime_width).prod (Q_in.polyTime_width.comp (hid.prod hkq)))
  oraclePPT := by
    have hn : ComputableInPolyTime List.length encBits encUnary := ComputableInPolyTime.length_bits
    have hq : ComputableInPolyTime (fun x : List Bool => Q_out.outWidth x.length)
        encBits encUnary :=
      Q_out.polyTime_outWidth.comp hn
    have hw : ComputableInPolyTime (fun x : List Bool => Q_out.width x.length) encBits encUnary :=
      Q_out.polyTime_width.comp hn
    have hk : ComputableInPolyTime (fun x : List Bool => ℓ x.length) encBits encUnary := hℓ.comp hn
    have hkq : ComputableInPolyTime (fun x : List Bool => ℓ x.length * Q_out.outWidth x.length)
        encBits encUnary := hk.unary_mul' hq
    have hwin : ComputableInPolyTime
        (fun x : List Bool => Q_in.width x.length (ℓ x.length * Q_out.outWidth x.length))
        encBits encUnary := Q_in.polyTime_width.comp (hn.prod hkq)
    have hM : ComputableInPolyTime
        (fun x : List Bool =>
          max (ℓ x.length * Q_out.outWidth x.length + Q_out.width x.length)
            (Q_in.width x.length (ℓ x.length * Q_out.outWidth x.length)))
        encBits encUnary := ComputableInPolyTime.unary_max.comp ((hkq.unary_add' hw).prod hwin)
    have hstep1 : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnary) encUnit
        (fun p : List Bool × ℕ =>
          shiftProgram (p.2 * Q_out.outWidth p.1.length) (Q_out.width p.1.length)
            (Q_out.program p.1)) :=
      isOraclePPTOn_shiftProgram Q_out.oraclePPT (ComputableInPolyTime.fst encBits encUnary)
        ((ComputableInPolyTime.snd encBits encUnary).unary_mul'
          (hq.comp (ComputableInPolyTime.fst encBits encUnary)))
        (hw.comp (ComputableInPolyTime.fst encBits encUnary))
    have hstep2 : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair encBits encUnary) encUnit) encUnit
        (fun p : (List Bool × ℕ) × Unit =>
          resetRange ((p.1.2 + 1) * Q_out.outWidth p.1.1.length)
            (max (ℓ p.1.1.length * Q_out.outWidth p.1.1.length + Q_out.width p.1.1.length)
                (Q_in.width p.1.1.length (ℓ p.1.1.length * Q_out.outWidth p.1.1.length)) -
              (p.1.2 + 1) * Q_out.outWidth p.1.1.length)) := by
      have hp1 := ComputableInPolyTime.fst (encPair encBits encUnary) encUnit
      have hx := (ComputableInPolyTime.fst encBits encUnary).comp hp1
      have hidx := (ComputableInPolyTime.snd encBits encUnary).comp hp1
      have hoff := (hidx.unary_add' (.const 1)).unary_mul' (hq.comp hx)
      exact isOraclePPTOn_resetRange hoff ((hM.comp hx).unary_sub' hoff)
    have hstep : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnary) encUnary
        (fun p : List Bool × ℕ =>
          shiftProgram (p.2 * Q_out.outWidth p.1.length) (Q_out.width p.1.length)
            (Q_out.program p.1) >>= fun _ =>
            (fun _ => p.2 + 1) <$>
              resetRange ((p.2 + 1) * Q_out.outWidth p.1.length)
                (max (ℓ p.1.length * Q_out.outWidth p.1.length + Q_out.width p.1.length)
                    (Q_in.width p.1.length (ℓ p.1.length * Q_out.outWidth p.1.length)) -
                  (p.2 + 1) * Q_out.outWidth p.1.length)) :=
      hstep1.bind_with
        (hstep2.map_with (middle := encUnit) (f := fun p _ => p.1.2 + 1)
          (((ComputableInPolyTime.snd encBits encUnary).comp
            ((ComputableInPolyTime.fst (encPair encBits encUnary) encUnit).comp
              (ComputableInPolyTime.fst _ _))).unary_add' (.const 1)))
    have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth
      (Operation := DeviceOp) (input := encBits) (stateEncoding := encUnary)
      (count := fun x => ℓ x.length) (initial := fun _ => 0)
      (step := fun x idx =>
        shiftProgram (idx * Q_out.outWidth x.length) (Q_out.width x.length)
          (Q_out.program x) >>= fun _ =>
          (fun _ => idx + 1) <$>
            resetRange ((idx + 1) * Q_out.outWidth x.length)
              (max (ℓ x.length * Q_out.outWidth x.length + Q_out.width x.length)
                  (Q_in.width x.length (ℓ x.length * Q_out.outWidth x.length)) -
                (idx + 1) * Q_out.outWidth x.length))
      hk (.const 0) hstep (growth := fun _ => 1) (PolyBounded.const 1)
      (fun x state next hnext => by
        obtain ⟨_, _, h1⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h1
        simp [encUnary_apply])
    have htail : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnary) encBits
        (fun p : List Bool × ℕ =>
          shiftProgram 0 (Q_in.width p.1.length (ℓ p.1.length * Q_out.outWidth p.1.length))
            (Q_in.program (p.1, ℓ p.1.length * Q_out.outWidth p.1.length))) :=
      isOraclePPTOn_shiftProgram Q_in.oraclePPT
        ((ComputableInPolyTime.fst encBits encUnary).prod
          (hkq.comp (ComputableInPolyTime.fst encBits encUnary)))
        (.const 0) (hwin.comp (ComputableInPolyTime.fst encBits encUnary))
    exact hiter.bind_with htail

/-- Exact composition law for `QuantumOutputQPT.feedParallelToInput`: sampling `ℓ |x|` independent
states `ρs ← PMF.iid (Q_out.eval x) (ℓ |x|)` and running `Q_in` on `QuantumState.tensorTuple ρs`. -/
@[simp] theorem QuantumOutputQPT.eval_feedParallelToInput (Q_out : QuantumOutputQPT)
    (ℓ : ℕ → ℕ) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (Q_in : QuantumInputQPT) (x : List Bool) :
    (Q_out.feedParallelToInput ℓ hℓ Q_in).eval x =
      (PMF.iid (Q_out.eval x) (ℓ x.length)).bind (fun ρs =>
        Q_in.eval x (QuantumState.tensorTuple ρs)) := by
  classical
  set n := x.length
  set q := Q_out.outWidth n
  set w := Q_out.width n
  set k := ℓ n
  set M := max (k * q + w) (Q_in.width n (k * q))
  have hqw : q ≤ w := Q_out.outWidth_le n
  let iterStep : ℕ → WordOracleComp DeviceOp ℕ := fun idx =>
    shiftProgram (idx * q) w (Q_out.program x) >>= fun _ =>
      (fun _ => idx + 1) <$> resetRange ((idx + 1) * q) (M - (idx + 1) * q)
  have hstep_cnt : ∀ j (st₀ : DeviceState M Unit Unit) (r : ℕ) (st₁ : DeviceState M Unit Unit),
      (r, st₁) ∈ (ProbOracleComp.runWith (qHandler M)
        (OracleComp.iterate j iterStep 0) st₀).support → r = j := by
    intro j
    induction j with
    | zero =>
      intro _ _ _ hm
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      exact hm.1
    | succ j ihj =>
      intro st₀ r st₁ hm
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind] at hm
      obtain ⟨⟨r₀, sm⟩, hsm, hst⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
      have hr0 := ihj st₀ r₀ sm hsm
      rw [hr0] at hst
      simp only [iterStep, ProbOracleComp.runWith_bind] at hst
      obtain ⟨⟨_, sm2⟩, _, hst2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hst
      rw [ProbOracleComp.runWith_map] at hst2
      obtain ⟨⟨_, _⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hst2
      exact (Prod.mk.inj heq).1.symm
  have hind : ∀ j (hj : j ≤ k) (cont : WordOracleComp DeviceOp (List Bool)),
      (ProbOracleComp.runWith (qHandler M)
        (OracleComp.iterate j iterStep 0 >>= fun _ => cont) (zeroDevice M)).map Prod.fst =
      (PMF.iid (Q_out.eval x) j).bind (fun ρs =>
        (ProbOracleComp.runWith (qHandler M) cont
          ((QuantumState.tensorTuple ρs).toDevice
            (le_trans (Nat.mul_le_mul_right q hj) (le_trans (Nat.le_add_right _ _)
              (le_max_left _ _))))).map Prod.fst) := by
    intro j
    induction j with
    | zero =>
      intro _ cont
      simp only [OracleComp.iterate_zero, pure_bind, PMF.iid, PMF.pure_bind]
      congr 2
      apply DeviceState.ext
      · ext p r
        rw [zeroDevice_density, QuantumState.toDevice_density, QuantumState.embedPrefix_density,
          QuantumState.tensorTuple_zero]
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          Matrix.kroneckerMap_apply, QuantumState.cast_density,
          QuantumState.zero_density, pureState_apply, ket_apply]
        have h0 (f : Fin 0 → Bool) : f = fun _ => false := funext fun i => Fin.elim0 i
        have hiff (z : Fin M → Bool) (h : 0 * q ≤ M) :
            (QuantumState.splitPrefix h z).2 = (fun _ => false) ↔ z = (fun _ => false) := by
          constructor
          · intro hz; funext i
            simpa [QuantumState.splitPrefix_apply] using congrFun hz ⟨i.val, by omega⟩
          · intro hz; funext i; simp [QuantumState.splitPrefix_apply, hz]
        rw [h0 (_ ∘ _), h0 (_ ∘ _)]
        simp only [hiff, ↓reduceIte, star_one, one_mul]
      · rfl
    | succ j ih =>
      intro hj cont
      rw [OracleComp.iterate_succ, bind_assoc, ProbOracleComp.runWith_bind, PMF.map_bind]
      have hcongr :
          ((ProbOracleComp.runWith (qHandler M)
            (OracleComp.iterate j iterStep 0) (zeroDevice M)).bind fun p =>
              (ProbOracleComp.runWith (qHandler M)
                (iterStep p.1 >>= fun _ => cont) p.2).map Prod.fst) =
          (ProbOracleComp.runWith (qHandler M)
            (OracleComp.iterate j iterStep 0 >>= fun _ =>
              (shiftProgram (j * q) w (Q_out.program x) >>= fun _ =>
                resetRange ((j + 1) * q) (M - (j + 1) * q) >>= fun _ => cont))
            (zeroDevice M)).map Prod.fst := by
        rw [ProbOracleComp.runWith_bind, PMF.map_bind]
        ext b
        rw [PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun p => ?_
        by_cases hp : p ∈ (ProbOracleComp.runWith (qHandler M)
            (OracleComp.iterate j iterStep 0) (zeroDevice M)).support
        · rw [hstep_cnt j (zeroDevice M) p.1 p.2 hp]
          simp only [iterStep, bind_assoc, bind_map_left]
        · simp [(PMF.apply_eq_zero_iff _ p).mpr hp]
      rw [hcongr, ih (by omega)]
      have hjm : j * q + w ≤ M := by
        have h1 : j * q ≤ k * q := Nat.mul_le_mul_right q (by omega)
        exact le_trans (Nat.add_le_add_right h1 w) (le_max_left _ _)
      have hj1 : (j + 1) * q ≤ M :=
        le_trans (Nat.mul_le_mul_right q hj)
          (le_trans (Nat.le_add_right _ _) (le_max_left _ _))
      have hstep_eval (ρs : Fin j → QuantumState q) :
          (ProbOracleComp.runWith (qHandler M)
            (shiftProgram (j * q) w (Q_out.program x) >>= fun _ =>
              resetRange ((j + 1) * q) (M - (j + 1) * q) >>= fun _ => cont)
            ((QuantumState.tensorTuple ρs).toDevice
              (le_trans (Nat.mul_le_mul_right q (by omega : j ≤ k))
                (le_trans (Nat.le_add_right _ _) (le_max_left _ _))))).map Prod.fst =
          (Q_out.eval x).bind (fun ρ_new =>
            (ProbOracleComp.runWith (qHandler M) cont
              ((QuantumState.tensorTuple
                (Fin.snoc (α := fun _ => QuantumState q) ρs ρ_new)).toDevice hj1)).map
                Prod.fst) := by
        rw [toDevice_eq_productDevice_offset hjm, ProbOracleComp.runWith_bind,
          runWith_shiftProgram_product hjm, PMF.map_bind, PMF.bind_map, QuantumOutputQPT.eval_eq,
          PMF.bind_map]
        congr 1; funext p
        dsimp only [Function.comp_apply]
        rw [runWith_resetRange_suffix_bind hj1, traceSuffix_productDevice_step hqw hjm]
        have hten :
            ((QuantumState.tensorTuple ρs).tensor
              ((deviceToQuantumState p.2).traceSuffix hqw)).cast (by rw [Nat.add_mul, one_mul]) =
            QuantumState.tensorTuple
              (Fin.snoc (α := fun _ => QuantumState q) ρs
                ((deviceToQuantumState p.2).traceSuffix hqw)) := by
          rw [QuantumState.tensorTuple_succ]
          simp only [Fin.snoc_last]
          congr 3
          funext i
          simp [Fin.snoc_castSucc]
        rw [hten]
      simp_rw [hstep_eval]
      have hiid : PMF.iid (Q_out.eval x) (j + 1) =
          (PMF.iid (Q_out.eval x) j).bind (fun ρs =>
            (Q_out.eval x).map (fun ρ_new =>
              Fin.snoc (α := fun _ => QuantumState q) ρs ρ_new)) := by
        ext f
        rw [PMF.iid_apply, PMF.bind_apply]
        simp_rw [PMF.map_apply, PMF.iid_apply]
        symm
        rw [tsum_eq_single (Fin.init f)]
        · rw [tsum_eq_single (f (Fin.last j))]
          · rw [Fin.snoc_init_self f, ite_eq_left rfl, Fin.prod_univ_castSucc]
            rfl
          · intro ρ_new hne
            rw [ite_eq_right]
            intro heq
            apply hne
            have := congrFun heq (Fin.last j)
            simpa [Fin.snoc_last] using this.symm
        · intro ρs hne
          rw [mul_eq_zero]
          right
          rw [tsum_eq_zero_iff]
          intro ρ_new
          rw [ite_eq_right]
          intro heq
          apply hne
          funext i
          have := congrFun heq i.castSucc
          simpa [Fin.init, Fin.snoc_castSucc] using this.symm
      rw [hiid, PMF.bind_bind]
      congr 1; funext ρs
      rw [PMF.bind_map]
      rfl
  rw [ClassicalQPT.eval_eq]
  change (ProbOracleComp.runWith (qHandler M)
    (OracleComp.iterate k iterStep 0 >>= fun _ =>
      shiftProgram 0 (Q_in.width n (k * q)) (Q_in.program (x, k * q))) (zeroDevice M)).map
      Prod.fst = _
  rw [hind k le_rfl]
  congr 1; funext ρs
  have hwinM : Q_in.width n (k * q) ≤ M := le_max_right _ _
  rw [toDevice_eq_productDevice_zero (Q_in.inWidth_le n (k * q)) hwinM,
    runWith_shiftProgram_product (off := 0) (by simpa using hwinM), PMF.map_comp,
    QuantumInputQPT.eval_eq]
  rfl

end Papers.arxiv_2506_19542
