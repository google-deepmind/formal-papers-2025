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

public import Papers.arxiv_2506_19542.QPTFeed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Probability.PMF.Bind
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Classical-Advice Lifting into Non-Uniform QPT

This module implements a self-delimiting classical-advice encoding (`selfDelimSuffix`) and
non-disturbing right-to-left register readout (`readSelfDelimSuffix`), lifting any uniform
`QuantumInputQPT` or `ClassicalQPT` algorithm with a polynomially bounded classical advice family
into `NonUniformQPT` without disturbing arbitrary quantum inputs.

## Main definitions

* `selfDelimSuffix`: reverse self-delimiting bit encoding of length `2 * w.length + 1`.
* `readSelfDelimSuffix`: strict oracle PPT readout recovering `(q, w)` from the suffix of a
  `total`-qubit register without disturbing wires `[0, q)`.

## Main results

* `runWith_readSelfDelimSuffix_tensor`: exact non-disturbing readout semantics.
* `exists_nonUniformQPT_of_classicalAdvice`: embed any uniform `QuantumInputQPT` with poly-bounded
  classical advice into `NonUniformQPT`.
* `exists_nonUniformQPT_classical_of_classicalAdvice`: embed any uniform `ClassicalQPT` with
  poly-bounded classical advice into `NonUniformQPT`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped Kronecker NNReal ComplexOrder

/-- Reverse self-delimiting encoding of a bit string `w`: reading from right to left yields each
bit of `w` preceded by a `true` continuation flag, terminated by a single `false` flag at offset
`0`. Its length is `2 * w.length + 1`. -/
def selfDelimSuffix : List Bool → List Bool
  | [] => [false]
  | b :: bs => selfDelimSuffix bs ++ [b, true]

/-- Length of `selfDelimSuffix w`. -/
@[simp] theorem length_selfDelimSuffix (w : List Bool) :
    (selfDelimSuffix w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    simp only [selfDelimSuffix, List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- Reading `selfDelimSuffix` at its rightmost position yields `false` iff `w = []`. -/
private theorem selfDelimSuffix_getElem_last (w : List Bool) :
    (selfDelimSuffix w)[2 * w.length]'(by rw [length_selfDelimSuffix]; omega) =
      !w.isEmpty := by
  cases w with
  | nil => rfl
  | cons b bs =>
    simp only [selfDelimSuffix, List.length_cons, List.isEmpty_cons, Bool.not_false]
    have hlen : (selfDelimSuffix bs).length = 2 * bs.length + 1 := length_selfDelimSuffix bs
    have hge : (selfDelimSuffix bs).length ≤ 2 * (bs.length + 1) := by omega
    rw [List.getElem_append_right hge]
    have hsub : 2 * (bs.length + 1) - (selfDelimSuffix bs).length = 1 := by omega
    simp only [hsub]
    rfl

/-- For nonempty `b :: bs`, the penultimate bit of `selfDelimSuffix (b :: bs)` is `b`. -/
private theorem selfDelimSuffix_cons_penult (b : Bool) (bs : List Bool) :
    (selfDelimSuffix (b :: bs))[2 * bs.length + 1]'(by simp) = b := by
  simp only [selfDelimSuffix]
  have hlen : (selfDelimSuffix bs).length = 2 * bs.length + 1 := length_selfDelimSuffix bs
  rw [List.getElem_append_right (by omega)]
  have hsub : 2 * bs.length + 1 - (selfDelimSuffix bs).length = 0 := by omega
  simp only [hsub]
  rfl

/-- One step of right-to-left readout of a `selfDelimSuffix` register: state is
`((done, pos), acc)`. Once `done = true`, the step is a no-op. -/
def readSelfDelimStep (st : (Bool × ℕ) × List Bool) :
    WordOracleComp DeviceOp ((Bool × ℕ) × List Bool) :=
  if st.1.1 then
    pure st
  else do
    let flag ← DeviceProgram.requestBit (.inl .measure) (encUnary st.1.2)
    if flag then do
      let bit ← DeviceProgram.requestBit (.inl .measure) (encUnary (st.1.2 - 1))
      pure ((false, st.1.2 - 2), st.2 ++ [bit])
    else
      pure ((true, st.1.2), st.2)

/-- Read a `selfDelimSuffix` classical register sitting at the right end of `[0, total)` by
iterating `readSelfDelimStep` `total` times starting at `pos = total - 1`. Returns `(q, w)`
where `q` is the start wire of the suffix and `w` is the decoded classical bit string. -/
def readSelfDelimSuffix (total : ℕ) : WordOracleComp DeviceOp (ℕ × List Bool) :=
  (fun st => (st.1.2, st.2)) <$>
    OracleComp.iterate total readSelfDelimStep ((false, total - 1), [])

/-- Semantic unfolding of `readSelfDelimSuffix`. -/
theorem readSelfDelimSuffix_eq (total : ℕ) :
    readSelfDelimSuffix total =
      (fun st => (st.1.2, st.2)) <$>
        OracleComp.iterate total readSelfDelimStep ((false, total - 1), []) := by rfl

/-- Splitting `OracleComp.iterate (a + b)` into `a` iterations followed by `b` iterations. -/
private theorem oracleComp_iterate_add {ι : Type*} {spec : OracleSpec ι} {α : Type*}
    (a b : ℕ) (step : α → OracleComp spec α) (init : α) :
    OracleComp.iterate (a + b) step init =
      OracleComp.iterate a step init >>= fun st => OracleComp.iterate b step st := by
  induction b with
  | zero =>
    simp [OracleComp.iterate_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, OracleComp.iterate_succ, ih, bind_assoc]
    rfl

/-- `readSelfDelimSuffix` is strict oracle PPT in unary `total`. -/
theorem isOraclePPTOn_readSelfDelimSuffix {α : Type} {enc : α ↪ List Bool} {total : α → ℕ}
    (htotal : ComputableInPolyTime total enc encUnary) :
    IsOraclePPTOn (Operation := DeviceOp) enc (encPair encUnary encBits)
      (fun a => readSelfDelimSuffix (total a)) := by
  let ESt := encPair (encPair encBool encUnary) encBits
  have hstep : IsOraclePPTOn (Operation := DeviceOp) (encPair enc ESt) ESt
      (fun p : α × ((Bool × ℕ) × List Bool) => readSelfDelimStep p.2) := by
    have hst := ComputableInPolyTime.snd enc ESt
    have hpair := (ComputableInPolyTime.fst (encPair encBool encUnary) encBits).comp hst
    have hdone := (ComputableInPolyTime.fst encBool encUnary).comp hpair
    have hpos := (ComputableInPolyTime.snd encBool encUnary).comp hpair
    have hacc := (ComputableInPolyTime.snd (encPair encBool encUnary) encBits).comp hst
    have hflag : IsOraclePPTOn (Operation := DeviceOp) (encPair enc ESt) encBool
        (fun p : α × ((Bool × ℕ) × List Bool) =>
          DeviceProgram.requestBit (Operation := Empty) (.inl .measure) (encUnary p.2.1.2)) :=
      DeviceProgram.isOraclePPTOn_requestBit (Operation := Empty) (encPair enc ESt) (.inl .measure)
        (ComputableInPolyTime.encoding_comp hpos)
    have hbit : IsOraclePPTOn (Operation := DeviceOp) (encPair (encPair enc ESt) encBool) encBool
        (fun q : (α × ((Bool × ℕ) × List Bool)) × Bool =>
          DeviceProgram.requestBit (Operation := Empty) (.inl .measure)
            (encUnary (q.1.2.1.2 - 1))) :=
      DeviceProgram.isOraclePPTOn_requestBit (Operation := Empty)
        (encPair (encPair enc ESt) encBool) (.inl .measure)
        (ComputableInPolyTime.encoding_comp
          ((hpos.comp (ComputableInPolyTime.fst (encPair enc ESt) encBool)).unary_sub'
            (.const 1)))
    have hnext_true : ComputableInPolyTime
        (fun r : ((α × ((Bool × ℕ) × List Bool)) × Bool) × Bool =>
          ((false, r.1.1.2.1.2 - 2), r.1.1.2.2 ++ [r.2]))
        (encPair (encPair (encPair enc ESt) encBool) encBool) ESt := by
      have hr1 := ComputableInPolyTime.fst (encPair (encPair enc ESt) encBool) encBool
      have hr11 := (ComputableInPolyTime.fst (encPair enc ESt) encBool).comp hr1
      have hpos' := hpos.comp hr11
      have hacc' := hacc.comp hr11
      have hb := ComputableInPolyTime.snd (encPair (encPair enc ESt) encBool) encBool
      have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
      exact ((ComputableInPolyTime.const false).prod (hpos'.unary_sub' (.const 2))).prod
        (ComputableInPolyTime.bitsAppend hacc' (hsing.comp hb))
    have hbranch_true : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair enc ESt) encBool) ESt
        (fun q : (α × ((Bool × ℕ) × List Bool)) × Bool =>
          (fun bit => ((false, q.1.2.1.2 - 2), q.1.2.2 ++ [bit])) <$>
            DeviceProgram.requestBit (Operation := Empty) (.inl .measure)
              (encUnary (q.1.2.1.2 - 1))) :=
      hbit.map_with hnext_true
    have hbranch_false : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair enc ESt) encBool) ESt
        (fun q : (α × ((Bool × ℕ) × List Bool)) × Bool =>
          pure ((true, q.1.2.1.2), q.1.2.2)) :=
      (((ComputableInPolyTime.const true).prod
        (hpos.comp (ComputableInPolyTime.fst (encPair enc ESt) encBool))).prod
        (hacc.comp (ComputableInPolyTime.fst (encPair enc ESt) encBool))).isOraclePPTOn
    have hinner : IsOraclePPTOn (Operation := DeviceOp) (encPair (encPair enc ESt) encBool) ESt
        (fun q : (α × ((Bool × ℕ) × List Bool)) × Bool =>
          if q.2 then
            (fun bit => ((false, q.1.2.1.2 - 2), q.1.2.2 ++ [bit])) <$>
              DeviceProgram.requestBit (Operation := Empty) (.inl .measure)
                (encUnary (q.1.2.1.2 - 1))
          else
            pure ((true, q.1.2.1.2), q.1.2.2)) :=
      IsOraclePPTOn.cond (ComputableInPolyTime.snd (encPair enc ESt) encBool)
        hbranch_true hbranch_false
    have hactive : IsOraclePPTOn (Operation := DeviceOp) (encPair enc ESt) ESt
        (fun p : α × ((Bool × ℕ) × List Bool) =>
          DeviceProgram.requestBit (Operation := Empty) (.inl .measure) (encUnary p.2.1.2) >>=
            fun flag =>
              if flag then
                (fun bit => ((false, p.2.1.2 - 2), p.2.2 ++ [bit])) <$>
                  DeviceProgram.requestBit (Operation := Empty) (.inl .measure)
                    (encUnary (p.2.1.2 - 1))
              else
                pure ((true, p.2.1.2), p.2.2)) :=
      hflag.bind_with hinner
    have hcond := IsOraclePPTOn.cond hdone hst.isOraclePPTOn hactive
    exact hcond.congr fun p => by
      intro State oracle s
      congr 1
  have hinit : ComputableInPolyTime (fun a => ((false, total a - 1), ([] : List Bool))) enc ESt :=
    ((ComputableInPolyTime.const false).prod (htotal.unary_sub' (.const 1))).prod (.const [])
  have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth
    (Operation := DeviceOp) (input := enc) (stateEncoding := ESt)
    (count := total) (initial := fun a => ((false, total a - 1), []))
    (step := fun _ st => readSelfDelimStep st)
    htotal hinit hstep (growth := fun _ => 1) (PolyBounded.const 1)
    (fun a st next hnext => by
      dsimp only [readSelfDelimStep] at hnext
      have henc_len (b : Bool) (n : ℕ) (acc : List Bool) :
          (ESt ((b, n), acc)).length = 2 * (3 + n) + 1 + acc.length := by
        simp only [ESt, length_encPair, encBool_apply, encUnary_apply, encBits,
          Function.Embedding.coe_refl, id_eq, List.length_singleton, List.length_replicate]
      by_cases hd : st.1.1 = true
      · rw [ite_eq_left hd] at hnext
        rw [OracleComp.eq_of_mem_supportWith_pure hnext]; omega
      · rw [ite_eq_right hd] at hnext
        obtain ⟨flag, -, hflag⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        by_cases hf : flag = true
        · rw [ite_eq_left hf] at hflag
          obtain ⟨bit, -, hbit⟩ := OracleComp.mem_supportWith_bind_iff.mp hflag
          rw [OracleComp.eq_of_mem_supportWith_pure hbit]
          rw [henc_len false (st.1.2 - 2) (st.2 ++ [bit]), henc_len st.1.1 st.1.2 st.2]
          simp only [List.length_append, List.length_singleton]
          omega
        · rw [ite_eq_right hf] at hflag
          rw [OracleComp.eq_of_mem_supportWith_pure hflag]
          rw [henc_len true st.1.2 st.2, henc_len st.1.1 st.1.2 st.2]
          omega)
  have hproj : ComputableInPolyTime (fun st : (Bool × ℕ) × List Bool => (st.1.2, st.2))
      ESt (encPair encUnary encBits) :=
    ((ComputableInPolyTime.snd encBool encUnary).comp
      (ComputableInPolyTime.fst (encPair encBool encUnary) encBits)).prod
      (ComputableInPolyTime.snd (encPair encBool encUnary) encBits)
  exact hiter.map hproj

/-- Measuring a single wire inside the classical suffix `QuantumState.ofBits s` leaves the entire
device state `(ρ.tensor (QuantumState.ofBits s)).toDevice h` undisturbed and returns `s[k]`. -/
private theorem runWith_measure_tensor_ofBits_at {q m : ℕ} (ρ : QuantumState q) (s : List Bool)
    (h : q + s.length ≤ m) (k : ℕ) (hk : k < s.length) :
    ProbOracleComp.runWith (qHandler m)
      (DeviceProgram.requestBit (Operation := Empty) (.inl .measure) (encUnary (q + k)))
      ((ρ.tensor (QuantumState.ofBits s)).toDevice h) =
    PMF.pure (s[k], (ρ.tensor (QuantumState.ofBits s)).toDevice h) := by
  set st := (ρ.tensor (QuantumState.ofBits s)).toDevice h
  have hbranch :
      classicalDensityBranch ((fun x : Fin m → Bool => x ⟨q + k, by omega⟩) ∘ Prod.fst)
        s[k] st.density = st.density := by
    ext p r
    simp only [classicalDensityBranch_apply, Function.comp_apply]
    by_cases hboth : p.1 ⟨q + k, by omega⟩ = s[k] ∧ r.1 ⟨q + k, by omega⟩ = s[k]
    · rw [ite_eq_left hboth]
    · rw [ite_eq_right hboth]
      symm
      rw [QuantumState.toDevice_density, QuantumState.embedPrefix_density]
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, QuantumState.tensor_density, QuantumState.ofBits_density,
        pureState_apply, ket_apply]
      have hcoord (x : Fin m → Bool) :
          (QuantumState.splitAdd q s.length ((QuantumState.splitPrefix h x).1)).2 ⟨k, hk⟩ =
            x ⟨q + k, by omega⟩ := by
        simp [QuantumState.splitAdd_apply,
          QuantumState.splitPrefix_apply]
      have hne : (QuantumState.splitAdd q s.length ((QuantumState.splitPrefix h p.1).1)).2 ≠
            (fun i : Fin s.length => s[i.val]) ∨
          (QuantumState.splitAdd q s.length ((QuantumState.splitPrefix h r.1).1)).2 ≠
            (fun i : Fin s.length => s[i.val]) := by
        by_contra hall
        push Not at hall
        apply hboth
        exact ⟨by simpa [hcoord p.1] using congrFun hall.1 ⟨k, hk⟩,
               by simpa [hcoord r.1] using congrFun hall.2 ⟨k, hk⟩⟩
      rcases hne with hp | hr
      · simp [hp]
      · simp [hr]
  rw [runWith_requestBit_measure ⟨q + k, by omega⟩,
    DeviceState.measure_eq_pure_of_branch _ st s[k] hbranch]

/-- Running `readSelfDelimSuffix (q + (selfDelimSuffix w).length)` on
`(ρ.tensor (QuantumState.ofBits (selfDelimSuffix w))).toDevice h` deterministically recovers
`(q, w)` without disturbing the quantum register. -/
theorem runWith_readSelfDelimSuffix_tensor {q m : ℕ} (ρ : QuantumState q) (w : List Bool)
    (h : q + (selfDelimSuffix w).length ≤ m) :
    ProbOracleComp.runWith (qHandler m)
      (readSelfDelimSuffix (q + (selfDelimSuffix w).length))
      ((ρ.tensor (QuantumState.ofBits (selfDelimSuffix w))).toDevice h) =
    PMF.pure ((q, w), (ρ.tensor (QuantumState.ofBits (selfDelimSuffix w))).toDevice h) := by
  set s := selfDelimSuffix w
  set st := (ρ.tensor (QuantumState.ofBits s)).toDevice h
  have hlen_s : s.length = 2 * w.length + 1 := length_selfDelimSuffix w
  have hdone_noop : ∀ r (pos : ℕ) (acc : List Bool),
      ProbOracleComp.runWith (qHandler m)
        (OracleComp.iterate r readSelfDelimStep ((true, pos), acc)) st =
      PMF.pure (((true, pos), acc), st) := by
    intro r pos acc
    induction r with
    | zero => simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure]
    | succ r ih =>
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih, PMF.pure_bind]
      simp [readSelfDelimStep, ProbOracleComp.runWith_pure]
  have hprefix_get (k : ℕ) (hk : k ≤ w.length) :
      ∀ j (hj : j < (selfDelimSuffix (w.drop k)).length),
        s[j]'(by
          have h1 := length_selfDelimSuffix (w.drop k)
          rw [List.length_drop] at h1
          omega) =
          (selfDelimSuffix (w.drop k))[j] := by
    induction k with
    | zero =>
      intro j _; simp [s]
    | succ k ih =>
      intro j hj
      have hdrop : w.drop k = w[k] :: w.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
      have hlt : j < (selfDelimSuffix (w.drop k)).length := by
        rw [hdrop, selfDelimSuffix, List.length_append]
        omega
      rw [ih (by omega) j hlt]
      simp only [hdrop, selfDelimSuffix]
      exact List.getElem_append_left hj
  have hwalk : ∀ k (hk : k ≤ w.length),
      ProbOracleComp.runWith (qHandler m)
        (OracleComp.iterate k readSelfDelimStep ((false, q + 2 * w.length), [])) st =
      PMF.pure (((false, q + 2 * (w.length - k)), w.take k), st) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure]
    | succ k ih =>
      intro hk
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih (by omega), PMF.pure_bind]
      dsimp only [readSelfDelimStep]
      rw [ite_eq_right Bool.false_ne_true, ProbOracleComp.runWith_bind]
      have hdrop : w.drop k = w[k] :: w.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
      have hlen_dk : (selfDelimSuffix (w.drop k)).length = 2 * (w.length - k) + 1 := by
        rw [length_selfDelimSuffix, List.length_drop]
      have hidx_flag : 2 * (w.length - k) < s.length := by rw [hlen_s]; omega
      have hflag_eq : s[2 * (w.length - k)]'hidx_flag = true := by
        rw [hprefix_get k (by omega) (2 * (w.length - k)) (by omega)]
        have hpos_eq : 2 * (w.length - k) = 2 * (w.drop k).length := by
          rw [List.length_drop]
        have hlast := selfDelimSuffix_getElem_last (w.drop k)
        have hne : (w.drop k).isEmpty = false := by rw [hdrop]; rfl
        rw [hne, Bool.not_false] at hlast
        simpa [hpos_eq] using hlast
      rw [runWith_measure_tensor_ofBits_at ρ s h (2 * (w.length - k)) hidx_flag, PMF.pure_bind,
        hflag_eq, ite_eq_left rfl, ProbOracleComp.runWith_bind]
      have hsub1 : q + 2 * (w.length - k) - 1 = q + (2 * (w.length - (k + 1)) + 1) := by omega
      have hidx_bit : 2 * (w.length - (k + 1)) + 1 < s.length := by rw [hlen_s]; omega
      have hbit_eq : s[2 * (w.length - (k + 1)) + 1]'hidx_bit = w[k] := by
        rw [hprefix_get k (by omega) (2 * (w.length - (k + 1)) + 1) (by omega)]
        have hpos_eq : 2 * (w.length - (k + 1)) + 1 = 2 * (w.drop (k + 1)).length + 1 := by
          rw [List.length_drop]
        have hpen := selfDelimSuffix_cons_penult w[k] (w.drop (k + 1))
        have hcongr : ∀ {l₁ l₂ : List Bool} {i₁ i₂ : ℕ} (hl : l₁ = l₂) (hi : i₁ = i₂)
            (h₁ : i₁ < l₁.length) (h₂ : i₂ < l₂.length), l₁[i₁]'h₁ = l₂[i₂]'h₂ := by
          intro l₁ l₂ i₁ i₂ hl hi _ _; subst hl; subst hi; rfl
        exact (hcongr (congrArg selfDelimSuffix hdrop) hpos_eq (by omega)
          (by rw [length_selfDelimSuffix]; simp only [List.length_cons, List.length_drop]
              omega)).trans hpen
      rw [hsub1, runWith_measure_tensor_ofBits_at ρ s h (2 * (w.length - (k + 1)) + 1) hidx_bit,
        PMF.pure_bind, hbit_eq, ProbOracleComp.runWith_pure]
      have hsub2 : q + 2 * (w.length - k) - 2 = q + 2 * (w.length - (k + 1)) := by omega
      have htake : w.take k ++ [w[k]] = w.take (k + 1) := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
        rfl
      rw [hsub2, htake]
  have hstop :
      ProbOracleComp.runWith (qHandler m)
        (OracleComp.iterate (w.length + 1) readSelfDelimStep ((false, q + 2 * w.length), [])) st =
      PMF.pure (((true, q), w), st) := by
    rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, hwalk w.length le_rfl, PMF.pure_bind]
    simp only [Nat.sub_self, mul_zero, add_zero, List.take_length]
    dsimp only [readSelfDelimStep]
    rw [ite_eq_right Bool.false_ne_true, ProbOracleComp.runWith_bind]
    have hidx0 : 0 < s.length := by rw [hlen_s]; omega
    have hs0 : s[0]'hidx0 = false := by
      rw [hprefix_get w.length le_rfl 0 (by simp [List.drop_length, selfDelimSuffix])]
      have hdl : w.drop w.length = [] := List.drop_length
      simp only [hdl, selfDelimSuffix]
      rfl
    have hmeas := runWith_measure_tensor_ofBits_at ρ s h 0 hidx0
    simp only [add_zero] at hmeas
    rw [hmeas, PMF.pure_bind, hs0, ite_eq_right Bool.false_ne_true, ProbOracleComp.runWith_pure]
  have htotal_eq : q + s.length = (w.length + 1) + (q + w.length) := by omega
  have hpos_init : q + s.length - 1 = q + 2 * w.length := by omega
  rw [readSelfDelimSuffix_eq, ProbOracleComp.runWith_map, hpos_init]
  have hsplit :
      OracleComp.iterate (q + s.length) readSelfDelimStep ((false, q + 2 * w.length), []) =
      (OracleComp.iterate (w.length + 1) readSelfDelimStep ((false, q + 2 * w.length), []) >>=
        fun st0 => OracleComp.iterate (q + w.length) readSelfDelimStep st0) := by
    rw [htotal_eq, oracleComp_iterate_add]
  rw [hsplit, ProbOracleComp.runWith_bind, hstop, PMF.pure_bind,
    hdone_noop (q + w.length) q w, pmf_map_pure]
  rfl

/-- Tracing out `[q₁, M)` of `(ρ.tensor σ).toDevice h` recovers `ρ`. -/
private theorem traceSuffix_deviceToQuantumState_tensor {q₁ q₂ m : ℕ} (ρ : QuantumState q₁)
    (σ : QuantumState q₂) (h : q₁ + q₂ ≤ m) :
    (deviceToQuantumState ((ρ.tensor σ).toDevice h)).traceSuffix (le_trans (Nat.le_add_right _ _) h)
      = ρ := by
  rw [deviceToQuantumState_toDevice]
  ext p r
  rw [QuantumState.traceSuffix_density, partialTraceRight_apply]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    QuantumState.embedPrefix_density, Matrix.kroneckerMap_apply, QuantumState.tensor_density]
  let e : (Fin (m - q₁) → Bool) ≃ (Fin q₂ → Bool) × (Fin (m - (q₁ + q₂)) → Bool) :=
    { toFun := fun z =>
        (fun i => z ⟨i.val, by omega⟩, fun j => z ⟨q₂ + j.val, by omega⟩)
      invFun := fun bc i =>
        if hi : i.val < q₂ then bc.1 ⟨i.val, hi⟩ else bc.2 ⟨i.val - q₂, by omega⟩
      left_inv := fun z => by
        funext i
        by_cases hi : i.val < q₂
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          exact congrArg z (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨b, c⟩ => by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (q₂ + i.val < q₂) := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg c (Fin.ext (by dsimp; omega)) }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm (b : Fin q₂ → Bool) (c : Fin (m - (q₁ + q₂)) → Bool) :
      ((ρ.density
          (QuantumState.splitAdd q₁ q₂
            (QuantumState.splitPrefix h
              ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
                (p, e.symm (b, c)))).1).1
          (QuantumState.splitAdd q₁ q₂
            (QuantumState.splitPrefix h
              ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
                (r, e.symm (b, c)))).1).1 *
        σ.density
          (QuantumState.splitAdd q₁ q₂
            (QuantumState.splitPrefix h
              ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
                (p, e.symm (b, c)))).1).2
          (QuantumState.splitAdd q₁ q₂
            (QuantumState.splitPrefix h
              ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
                (r, e.symm (b, c)))).1).2) *
        (QuantumState.zero (m - (q₁ + q₂))).density
          (QuantumState.splitPrefix h
            ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
              (p, e.symm (b, c)))).2
          (QuantumState.splitPrefix h
            ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
              (r, e.symm (b, c)))).2) =
      (ρ.density p r * σ.density b b) * (QuantumState.zero (m - (q₁ + q₂))).density c c := by
    have h1 (u : Fin q₁ → Bool) :
        (QuantumState.splitAdd q₁ q₂
          (QuantumState.splitPrefix h
            ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
              (u, e.symm (b, c)))).1).1 = u := by
      funext i
      simp [QuantumState.splitAdd_apply,
        QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply]
    have h2 (u : Fin q₁ → Bool) :
        (QuantumState.splitAdd q₁ q₂
          (QuantumState.splitPrefix h
            ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
              (u, e.symm (b, c)))).1).2 = b := by
      funext i
      simp only [QuantumState.splitAdd_apply,
        QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
        Equiv.coe_fn_symm_mk, Fin.val_castLE, Fin.val_natAdd, e]
      have hnot : ¬ (q₁ + i.val < q₁) := by omega
      have hlt : q₁ + i.val - q₁ < q₂ := by omega
      simp only [hnot, hlt, ↓reduceDIte]
      exact congrArg b (Fin.ext (by dsimp; omega))
    have h3 (u : Fin q₁ → Bool) :
        (QuantumState.splitPrefix h
          ((QuantumState.splitPrefix (le_trans (Nat.le_add_right _ _) h)).symm
            (u, e.symm (b, c)))).2 = c := by
      funext i
      simp only [QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
        Equiv.coe_fn_symm_mk, e]
      have hnot1 : ¬ (q₁ + q₂ + i.val < q₁) := by omega
      have hnot2 : ¬ (q₁ + q₂ + i.val - q₁ < q₂) := by omega
      simp only [hnot1, hnot2, ↓reduceDIte]
      exact congrArg c (Fin.ext (by dsimp; omega))
    rw [h1 p, h1 r, h2 p, h2 r, h3 p, h3 r]
  simp_rw [hterm, ← Finset.mul_sum]
  have htr0 : (∑ c : Fin (m - (q₁ + q₂)) → Bool,
      (QuantumState.zero (m - (q₁ + q₂))).density c c) = 1 :=
    (QuantumState.zero (m - (q₁ + q₂))).isDensityMatrix.trace_eq_one
  simp_rw [htr0, mul_one, ← Finset.mul_sum]
  rw [show (∑ b : Fin q₂ → Bool, σ.density b b) = σ.density.trace from rfl,
    σ.isDensityMatrix.trace_eq_one, mul_one]

/-- **Classical-advice lifting for quantum-input QPT**: any uniform `QuantumInputQPT` algorithm `Q`
expecting `(1^n, z n)` and quantum input `ρ`, paired with any poly-bounded classical advice family
`z : ℕ → List Bool`, embeds into `NonUniformQPT` with exact output distribution preservation for
every quantum input width `q` and every `ρ : QuantumState q`. -/
theorem exists_nonUniformQPT_of_classicalAdvice
    (Q : QuantumInputQPT) (z : ℕ → List Bool)
    (hz : PolynomiallyBounded (fun n => (z n).length)) :
    ∃ A : NonUniformQPT, ∀ (n : ℕ) {q : ℕ} (ρ : QuantumState q),
      A.eval n [] ρ = Q.eval (encPair encUnary encBits (n, z n)) ρ := by
  obtain ⟨c, d, hcd⟩ := exists_poly_bound Q.polyTime_width
  have hwQ_le (m q : ℕ) : Q.width m q ≤ c * (2 * m + 1 + q + 1) ^ d := by
    have h := hcd (m, q)
    simpa only [length_encPair, encUnary_apply, List.length_replicate] using h
  let wA (lenX total : ℕ) : ℕ :=
    max total (c * (2 * (lenX + total) + 1 + total + 1) ^ d)
  have hwA_poly : ComputableInPolyTime (fun p : ℕ × ℕ => wA p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have hx := ComputableInPolyTime.fst encUnary encUnary
    have ht := ComputableInPolyTime.snd encUnary encUnary
    have hinner : ComputableInPolyTime
        (fun p : ℕ × ℕ => 2 * (p.1 + p.2) + 1 + p.2 + 1)
        (encPair encUnary encUnary) encUnary :=
      ((((ComputableInPolyTime.const 2).unary_mul' (hx.unary_add' ht)).unary_add'
        (.const 1)).unary_add' ht).unary_add' (.const 1)
    have hpoly : ComputableInPolyTime
        (fun p : ℕ × ℕ => c * (2 * (p.1 + p.2) + 1 + p.2 + 1) ^ d)
        (encPair encUnary encUnary) encUnary :=
      (ComputableInPolyTime.const c).unary_mul' ((ComputableInPolyTime.unary_pow d).comp hinner)
    exact ComputableInPolyTime.unary_max.comp (ht.prod hpoly)
  let alg : QuantumInputQPT :=
    { width := wA
      program := fun p => do
        let qw ← readSelfDelimSuffix p.2
        resetRange qw.1 (wA p.1.length p.2 - qw.1)
        let n := (unframe p.1).length
        let cls := encPair encUnary encBits (n, qw.2)
        shiftProgram 0 (Q.width cls.length qw.1) (Q.program (cls, qw.1))
      polyTime_width := hwA_poly
      inWidth_le := fun _ _ => le_max_left _ _
      oraclePPT := by
        have hp1 := ComputableInPolyTime.fst encBits encUnary
        have hp2 := ComputableInPolyTime.snd encBits encUnary
        have hread := isOraclePPTOn_readSelfDelimSuffix hp2
        have hreset : IsOraclePPTOn (Operation := DeviceOp)
            (encPair (encPair encBits encUnary) (encPair encUnary encBits)) encUnit
            (fun r : (List Bool × ℕ) × (ℕ × List Bool) =>
              resetRange r.2.1 (wA r.1.1.length r.1.2 - r.2.1)) := by
          have hr1 := ComputableInPolyTime.fst (encPair encBits encUnary)
            (encPair encUnary encBits)
          have hr2 := ComputableInPolyTime.snd (encPair encBits encUnary)
            (encPair encUnary encBits)
          have hq := (ComputableInPolyTime.fst encUnary encBits).comp hr2
          have hxlen := ComputableInPolyTime.length_bits.comp (hp1.comp hr1)
          have htot := hp2.comp hr1
          have hw := hwA_poly.comp (hxlen.prod htot)
          exact isOraclePPTOn_resetRange hq (hw.unary_sub' hq)
        have hrun : IsOraclePPTOn (Operation := DeviceOp)
            (encPair (encPair (encPair encBits encUnary) (encPair encUnary encBits)) encUnit)
            encBits
            (fun r : ((List Bool × ℕ) × (ℕ × List Bool)) × Unit =>
              let n := (unframe r.1.1.1).length
              let cls := encPair encUnary encBits (n, r.1.2.2)
              shiftProgram 0 (Q.width cls.length r.1.2.1) (Q.program (cls, r.1.2.1))) := by
          have hr1 := ComputableInPolyTime.fst
            (encPair (encPair encBits encUnary) (encPair encUnary encBits)) encUnit
          have hr11 := (ComputableInPolyTime.fst (encPair encBits encUnary)
            (encPair encUnary encBits)).comp hr1
          have hr12 := (ComputableInPolyTime.snd (encPair encBits encUnary)
            (encPair encUnary encBits)).comp hr1
          have hn := ComputableInPolyTime.length_bits.comp
            (ComputableInPolyTime.unframe.comp (hp1.comp hr11))
          have hq := (ComputableInPolyTime.fst encUnary encBits).comp hr12
          have hw := (ComputableInPolyTime.snd encUnary encBits).comp hr12
          have hcls : ComputableInPolyTime
              (fun r : ((List Bool × ℕ) × (ℕ × List Bool)) × Unit =>
                encPair encUnary encBits ((unframe r.1.1.1).length, r.1.2.2))
              (encPair (encPair (encPair encBits encUnary) (encPair encUnary encBits)) encUnit)
              encBits :=
            ComputableInPolyTime.encoding_comp (hn.prod hw)
          have hcls_len := ComputableInPolyTime.length_bits.comp hcls
          exact isOraclePPTOn_shiftProgram Q.oraclePPT (hcls.prod hq) (.const 0)
            (Q.polyTime_width.comp (hcls_len.prod hq))
        exact hread.bind_with (hreset.bind_with hrun) }
  have hadv_pb : PolynomiallyBounded (fun n => (selfDelimSuffix (z n)).length) := by
    obtain ⟨c0, d0, h0⟩ := polynomiallyBounded_iff_le.mp hz
    rw [polynomiallyBounded_iff_le]
    refine ⟨2 * c0 + 1, d0, fun n => ?_⟩
    rw [length_selfDelimSuffix]
    have h1 : 1 ≤ (n + 1) ^ d0 := one_le_pow₀ (by omega)
    have h2 := h0 n
    nlinarith
  refine ⟨{ alg := alg
            advWidth := fun n => (selfDelimSuffix (z n)).length
            poly_advWidth := hadv_pb
            advice := fun n => QuantumState.ofBits (selfDelimSuffix (z n)) }, ?_⟩
  intro n q ρ
  rw [NonUniformQPT.eval_eq, QuantumInputQPT.eval_eq]
  set x0 := encPair encUnary encBits (n, ([] : List Bool))
  set s := selfDelimSuffix (z n)
  set total := q + s.length
  set M := wA x0.length total
  have htot_le : total ≤ M := le_max_left _ _
  have hunf : (unframe x0).length = n := by
    have : unframe x0 = encUnary n := unframe_encPair encUnary encBits n []
    rw [this, encUnary_apply, List.length_replicate]
  set cls := encPair encUnary encBits (n, z n)
  have hcls_le : cls.length ≤ x0.length + total := by
    have h1 : cls.length = 2 * n + 1 + (z n).length := by
      simp [cls, encUnary_apply, encBits]
    have h2 : x0.length = 2 * n + 1 := by
      simp [x0, encUnary_apply, encBits]
    have h3 : s.length = 2 * (z n).length + 1 := length_selfDelimSuffix (z n)
    omega
  have hwQ_M : Q.width cls.length q ≤ M := by
    calc Q.width cls.length q
        ≤ c * (2 * cls.length + 1 + q + 1) ^ d := hwQ_le _ _
      _ ≤ c * (2 * (x0.length + total) + 1 + total + 1) ^ d :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
      _ ≤ M := le_max_right _ _
  have hqM : q ≤ M := le_trans (Nat.le_add_right _ _) htot_le
  have hqw : q ≤ Q.width cls.length q := Q.inWidth_le cls.length q
  change (ProbOracleComp.runWith (qHandler M)
    (do
      let qw ← readSelfDelimSuffix total
      resetRange qw.1 (M - qw.1)
      let n' := (unframe x0).length
      let cls' := encPair encUnary encBits (n', qw.2)
      shiftProgram 0 (Q.width cls'.length qw.1) (Q.program (cls', qw.1)))
    ((ρ.tensor (QuantumState.ofBits s)).toDevice htot_le)).map Prod.fst = _
  rw [ProbOracleComp.runWith_bind, runWith_readSelfDelimSuffix_tensor ρ (z n) htot_le,
    PMF.pure_bind, hunf, runWith_resetRange_suffix_bind hqM,
    traceSuffix_deviceToQuantumState_tensor ρ (QuantumState.ofBits s) htot_le]
  have h0wM : 0 + Q.width cls.length q ≤ M := by simpa using hwQ_M
  have hprod : ρ.toDevice hqM =
      productDevice (off := 0) h0wM (ρ.toDevice hqw)
        (QuantumState.zero (M - Q.width cls.length q)) := by
    apply DeviceState.ext
    · ext p r
      rw [productDevice_density, QuantumState.toDevice_density, QuantumState.toDevice_density,
        QuantumState.embedPrefix_density, QuantumState.embedPrefix_density]
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply]
      have hp1 : (QuantumState.splitPrefix hqw
          (splitBlock (off := 0) h0wM p.1).1).1 =
          (QuantumState.splitPrefix hqM p.1).1 := by
        funext i
        simp only [QuantumState.splitPrefix_apply,
          splitBlock_apply]
        exact congrArg p.1 (Fin.ext (by simp))
      have hr1 : (QuantumState.splitPrefix hqw
          (splitBlock (off := 0) h0wM r.1).1).1 =
          (QuantumState.splitPrefix hqM r.1).1 := by
        funext i
        simp only [QuantumState.splitPrefix_apply, splitBlock_apply]
        exact congrArg r.1 (Fin.ext (by simp))
      have hiff (y : Fin M → Bool) :
          (QuantumState.splitPrefix hqM y).2 = (fun _ => false) ↔
          (QuantumState.splitPrefix hqw (splitBlock (off := 0) h0wM y).1).2 = (fun _ => false) ∧
            (splitBlock (off := 0) h0wM y).2 = (fun _ => false) := by
        constructor
        · intro hy
          refine ⟨funext fun i => ?_, funext fun i => ?_⟩
          · simpa [QuantumState.splitPrefix_apply, splitBlock_apply] using congrFun hy ⟨i.val,
            by omega⟩
          · have hiLt := i.isLt
            have := congrFun hy ⟨Q.width cls.length q - q + i.val, by omega⟩
            simpa [QuantumState.splitPrefix_apply, splitBlock_apply,
              show q + (Q.width cls.length q - q + i.val) = i.val + Q.width cls.length q by
                omega] using this
        · rintro ⟨h1, h2⟩
          funext i
          by_cases hi : q + i.val < Q.width cls.length q
          · simpa [QuantumState.splitPrefix_apply, splitBlock_apply] using congrFun h1 ⟨i.val,
            by omega⟩
          · have hiLt := i.isLt
            have := congrFun h2 ⟨q + i.val - Q.width cls.length q, by omega⟩
            simpa [QuantumState.splitPrefix_apply, splitBlock_apply,
              show q + i.val - Q.width cls.length q + Q.width cls.length q = q + i.val by
                omega] using this
      rw [hp1, hr1]
      by_cases hp : (QuantumState.splitPrefix hqM p.1).2 = fun _ => false <;>
        by_cases hr : (QuantumState.splitPrefix hqM r.1).2 = fun _ => false
      · have hp' := (hiff p.1).mp hp; have hr' := (hiff r.1).mp hr
        simp [hp, hr, hp'.1, hp'.2, hr'.1, hr'.2]
      · have hr' := mt (hiff r.1).mpr hr
        by_cases h1 : (QuantumState.splitPrefix hqw
            (splitBlock (off := 0) h0wM r.1).1).2 = fun _ => false
        · have h2 : (splitBlock (off := 0) h0wM r.1).2 ≠ fun _ => false :=
            fun h2 => hr' ⟨h1, h2⟩
          simp [hp, hr, h2]
        · simp [hp, hr, h1]
      · have hp' := mt (hiff p.1).mpr hp
        by_cases h1 : (QuantumState.splitPrefix hqw
            (splitBlock (off := 0) h0wM p.1).1).2 = fun _ => false
        · have h2 : (splitBlock (off := 0) h0wM p.1).2 ≠ fun _ => false :=
            fun h2 => hp' ⟨h1, h2⟩
          simp [hp, hr, h2]
        · simp [hp, hr, h1]
      · have hp' := mt (hiff p.1).mpr hp
        by_cases h1 : (QuantumState.splitPrefix hqw
            (splitBlock (off := 0) h0wM p.1).1).2 = fun _ => false
        · have h2 : (splitBlock (off := 0) h0wM p.1).2 ≠ fun _ => false :=
            fun h2 => hp' ⟨h1, h2⟩
          simp [hp, hr, h2]
        · simp [hp, hr, h1]
    · exact Subsingleton.elim _ _
  rw [hprod, runWith_shiftProgram_product (off := 0) h0wM, PMF.map_comp, QuantumInputQPT.eval_eq]
  rfl

/-- **Classical-advice lifting for classical-input QPT**: any uniform `ClassicalQPT` algorithm `Q`
expecting `(1^n, (x, z n))`, paired with any poly-bounded classical advice family `z`, embeds into
`NonUniformQPT` acting on classical input `x` and `QuantumState.zero 0`. -/
theorem exists_nonUniformQPT_classical_of_classicalAdvice
    (Q : ClassicalQPT) (z : ℕ → List Bool)
    (hz : PolynomiallyBounded (fun n => (z n).length)) :
    ∃ A : NonUniformQPT, ∀ (n : ℕ) (x : List Bool),
      A.eval n x (QuantumState.zero 0) =
        Q.eval (encPair encUnary (encPair encBits encBits) (n, (x, z n))) := by
  obtain ⟨c, d, hcd⟩ := exists_poly_bound Q.polyTime_width
  have hwQ_le (m : ℕ) : Q.width m ≤ c * (m + 1) ^ d := by
    have h := hcd m
    simpa only [encUnary_apply, List.length_replicate] using h
  let wA (lenX qAdv : ℕ) : ℕ :=
    max qAdv (c * (lenX + 2 * lenX + 1 + qAdv + 1) ^ d)
  have hwA_poly : ComputableInPolyTime (fun p : ℕ × ℕ => wA p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have hx := ComputableInPolyTime.fst encUnary encUnary
    have hq := ComputableInPolyTime.snd encUnary encUnary
    have hinner : ComputableInPolyTime
        (fun p : ℕ × ℕ => p.1 + 2 * p.1 + 1 + p.2 + 1)
        (encPair encUnary encUnary) encUnary :=
      (((hx.unary_add' ((ComputableInPolyTime.const 2).unary_mul' hx)).unary_add'
        (.const 1)).unary_add' hq).unary_add' (.const 1)
    have hpoly : ComputableInPolyTime
        (fun p : ℕ × ℕ => c * (p.1 + 2 * p.1 + 1 + p.2 + 1) ^ d)
        (encPair encUnary encUnary) encUnary :=
      (ComputableInPolyTime.const c).unary_mul' ((ComputableInPolyTime.unary_pow d).comp hinner)
    exact ComputableInPolyTime.unary_max.comp (hq.prod hpoly)
  let alg : QuantumInputQPT :=
    { width := wA
      program := fun p => do
        let adv ← measureRange 0 p.2
        resetRange 0 (wA p.1.length p.2)
        let n := (unframe p.1).length
        let x := dropFrame p.1
        let inp := encPair encUnary (encPair encBits encBits) (n, (x, adv))
        shiftProgram 0 (Q.width inp.length) (Q.program inp)
      polyTime_width := hwA_poly
      inWidth_le := fun _ _ => le_max_left _ _
      oraclePPT := by
        have hp1 := ComputableInPolyTime.fst encBits encUnary
        have hp2 := ComputableInPolyTime.snd encBits encUnary
        have hmeas := isOraclePPTOn_measureRange (.const 0) hp2
        have hreset : IsOraclePPTOn (Operation := DeviceOp)
            (encPair (encPair encBits encUnary) encBits) encUnit
            (fun r : (List Bool × ℕ) × List Bool => resetRange 0 (wA r.1.1.length r.1.2)) := by
          have hr1 := ComputableInPolyTime.fst (encPair encBits encUnary) encBits
          exact isOraclePPTOn_resetRange (.const 0)
            (hwA_poly.comp ((ComputableInPolyTime.length_bits.comp (hp1.comp hr1)).prod
              (hp2.comp hr1)))
        have hrun : IsOraclePPTOn (Operation := DeviceOp)
            (encPair (encPair (encPair encBits encUnary) encBits) encUnit) encBits
            (fun r : ((List Bool × ℕ) × List Bool) × Unit =>
              let n := (unframe r.1.1.1).length
              let x := dropFrame r.1.1.1
              let inp := encPair encUnary (encPair encBits encBits) (n, (x, r.1.2))
              shiftProgram 0 (Q.width inp.length) (Q.program inp)) := by
          have hr1 := ComputableInPolyTime.fst
            (encPair (encPair encBits encUnary) encBits) encUnit
          have hr11 := (ComputableInPolyTime.fst (encPair encBits encUnary) encBits).comp hr1
          have hadv := (ComputableInPolyTime.snd (encPair encBits encUnary) encBits).comp hr1
          have hn := ComputableInPolyTime.length_bits.comp
            (ComputableInPolyTime.unframe.comp (hp1.comp hr11))
          have hx := ComputableInPolyTime.dropFrame.comp (hp1.comp hr11)
          have hinp : ComputableInPolyTime
              (fun r : ((List Bool × ℕ) × List Bool) × Unit =>
                encPair encUnary (encPair encBits encBits)
                  ((unframe r.1.1.1).length, (dropFrame r.1.1.1, r.1.2)))
              (encPair (encPair (encPair encBits encUnary) encBits) encUnit) encBits :=
            ComputableInPolyTime.encoding_comp (hn.prod (hx.prod hadv))
          exact isOraclePPTOn_shiftProgram Q.oraclePPT hinp (.const 0)
            (Q.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hinp))
        exact hmeas.bind_with (hreset.bind_with hrun) }
  refine ⟨{ alg := alg
            advWidth := fun n => (z n).length
            poly_advWidth := hz
            advice := fun n => QuantumState.ofBits (z n) }, ?_⟩
  intro n x
  rw [NonUniformQPT.eval_eq, QuantumInputQPT.eval_eq]
  set nx := encPair encUnary encBits (n, x)
  set inp := encPair encUnary (encPair encBits encBits) (n, (x, z n))
  set M := wA nx.length (0 + (z n).length)
  have h0z : 0 + (z n).length ≤ M := le_max_left _ _
  have hunf : (unframe nx).length = n := by
    have : unframe nx = encUnary n := unframe_encPair encUnary encBits n x
    rw [this, encUnary_apply, List.length_replicate]
  have hdrop : dropFrame nx = x := dropFrame_encPair encUnary encBits n x
  have hinp_le : inp.length ≤ nx.length + 2 * nx.length + 1 + (0 + (z n).length) := by
    have h1 : inp.length = 2 * n + 1 + (2 * x.length + 1 + (z n).length) := by
      simp [inp, encUnary_apply, encBits]
    have h2 : nx.length = 2 * n + 1 + x.length := by
      simp [nx, encUnary_apply, encBits]
    omega
  have hwQ_M : Q.width inp.length ≤ M := by
    calc Q.width inp.length
        ≤ c * (inp.length + 1) ^ d := hwQ_le _
      _ ≤ c * (nx.length + 2 * nx.length + 1 + (0 + (z n).length) + 1) ^ d :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
      _ ≤ M := le_max_right _ _
  change (ProbOracleComp.runWith (qHandler M)
    (do
      let adv ← measureRange 0 (0 + (z n).length)
      resetRange 0 M
      let n' := (unframe nx).length
      let x' := dropFrame nx
      let inp' := encPair encUnary (encPair encBits encBits) (n', (x', adv))
      shiftProgram 0 (Q.width inp'.length) (Q.program inp'))
    (((QuantumState.zero 0).tensor (QuantumState.ofBits (z n))).toDevice h0z)).map Prod.fst = _
  have hmeas := runWith_measureRange_tensor_ofBits (QuantumState.zero 0) (z n) h0z
  have hmeas' :
      ProbOracleComp.runWith (qHandler M) (measureRange 0 (0 + (z n).length))
        (((QuantumState.zero 0).tensor (QuantumState.ofBits (z n))).toDevice h0z) =
      PMF.pure (z n,
        ((QuantumState.zero 0).tensor (QuantumState.ofBits (z n))).toDevice h0z) := by
    simpa only [zero_add] using hmeas
  have h0wM : 0 + Q.width inp.length ≤ M := by simpa using hwQ_M
  rw [ProbOracleComp.runWith_bind, hmeas',
    PMF.pure_bind, ProbOracleComp.runWith_bind, runWith_resetRange_eq_zeroDevice, PMF.pure_bind,
    hunf, hdrop, runWith_shiftProgram_zeroDevice (off := 0) h0wM,
    ClassicalQPT.eval_eq]

end Papers.arxiv_2506_19542
