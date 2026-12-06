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

public import Papers.arxiv_2506_19542.QPTComposition
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Circuit.Quantum.Code
import CslibFrontier.Computability.Circuit.Quantum.Oracle.Code
import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Probability.PMF.Bind
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# QPT Circuit Embedding, Repetition, and Classical-Advice Measurement

This module builds the core classical-I/O QPT combinators on top of
`Papers.arxiv_2506_19542.QPTComposition`:

## Main definitions

* `prepareInput`, `runGateCodes`, `ClassicalQPT.ofUniformCircuitFamily`: faithful embedding of
  `Cslib.Quantum.UniformCircuitFamily` (`Cslib.Complexity.BQP`) into `ClassicalQPT`.
* `ClassicalQPT.preprocessWithBound`, `ClassicalQPT.preprocess`, `ClassicalQPT.postprocess`,
  `ClassicalQPT.postprocessWithInput`, `ClassicalQPT.repeatBitCount`, `ClassicalQPT.bindSeq`.
* `measureRange`: measure a contiguous block of qubits into a classical bit string.

## Main results

* `pmf_map_pure`: mapping a Dirac `PMF.pure`.
* `ClassicalQPT.acceptProb_ofUniformCircuitFamily`: exact acceptance-probability preservation for
  embedded `UniformCircuitFamily` circuits.
* `ClassicalQPT.eval_repeatBitCount`: exact `PMF.iid` distribution for repeated independent runs.
* `runWith_measureRange_tensor_ofBits`: measuring appended classical advice qubits recovers the
  exact advice bit string without disturbing the preceding quantum input register.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped Kronecker NNReal ComplexOrder

/-! ### Auxiliary Polynomial-Bound and Measurement Lemmas -/

/-- Extract explicit polynomial constants `(c, d)` from any unary poly-time function. -/
theorem exists_poly_bound {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ∃ c d : ℕ, ∀ a, f a ≤ c * ((enc a).length + 1) ^ d := by
  obtain ⟨g, hg, hle⟩ := hf.polyBounded
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hg
  exact ⟨c, d, fun a => le_trans (hle a) (hcd _)⟩

/-- Mapping a Dirac `PMF.pure`. -/
theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  rw [← PMF.bind_pure_comp, PMF.pure_bind]; rfl

/-- Executing `DeviceProgram.requestBit (.inl .measure) (encUnary w)` measures qubit `w`. -/
theorem runWith_requestBit_measure {m : ℕ} (w : Fin m) (s : DeviceState m Unit Unit) :
    ProbOracleComp.runWith (qHandler m)
      (DeviceProgram.requestBit (Operation := Empty) (.inl .measure) (encUnary w.val)) s =
      s.measure (fun x => x w) := by
  rw [DeviceProgram.requestBit, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, qHandler_eq]
  have hs := congrFun (deviceWordHandler_encode (m := m) (κ := Unit) emptyOracle emptyService
    (DeviceRequest.measure (Operation := Empty) w)) s
  simp only [DeviceRequest.encode, deviceHandler_measure] at hs
  rw [hs, PMF.map_comp, PMF.map_comp]
  have hid : ((Prod.map (fun reply : List Bool => reply.headD false) id ∘
      Prod.map (List.take 1) id) ∘
      fun p : Bool × DeviceState m Unit Unit => ([p.1], p.2)) = id := by
    funext ⟨b, st⟩; rfl
  rw [hid, PMF.map_id]

/-! ### Classical QPT Embedding of `UniformCircuitFamily` -/

/-- Prepare `|x 0^{m - |x|}⟩` from `|0^m⟩` by applying Pauli `X` on each `i < x.length` with
`x[i] = true`. -/
def prepareInput (x : List Bool) : WordOracleComp DeviceOp Unit :=
  (fun _ => ()) <$> OracleComp.iterate x.length
    (fun idx => (fun _ => idx + 1) <$>
      (if x.getD idx false then DeviceProgram.gate (false, false, idx, []) else pure ())) 0

/-- Execute a list of `GateCode`s sequentially through the quantum device gate channel. -/
def runGateCodes (gs : List GateCode) : WordOracleComp DeviceOp Unit :=
  (fun _ => ()) <$> OracleComp.iterate gs.length
    (fun idx => (fun _ => idx + 1) <$>
      DeviceProgram.gate (false, gs.getD idx (false, 0, []))) 0

/-- Dynamic gate emission is strict oracle PPT whenever the gate code is poly-time computable. -/
theorem isOraclePPTOn_gate_with {α : Type} {enc : α ↪ List Bool} {code : α → PhaseGateCode}
    (hcode : ComputableInPolyTime code enc encPhaseGateCode) :
    IsOraclePPTOn (Operation := DeviceOp) enc encUnit
      (fun a => DeviceProgram.gate (Operation := Empty) (code a)) := by
  have hq : IsOraclePPTOn (Operation := DeviceOp) enc encBits
      (fun a => List.take 0 <$> ProbOracleComp.query
        (spec := fun _ : DeviceOp × List Bool => List Bool)
        (Sum.inl DeviceOperation.gate, encPhaseGateCode (code a))) :=
    IsOraclePPTOn.query_take (Operation := DeviceOp) (Sum.inl DeviceOperation.gate)
      (ComputableInPolyTime.encoding_comp hcode) (.const 0)
  exact hq.map (ComputableInPolyTime.const ())

/-- Preparing `|x 0^{m - |x|}⟩` is strict oracle PPT. -/
theorem isOraclePPTOn_prepareInput :
    IsOraclePPTOn (Operation := DeviceOp) encBits encUnit prepareInput := by
  unfold prepareInput
  have hstep_base : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnary) encUnit
      (fun p : List Bool × ℕ =>
        if p.1.getD p.2 false then DeviceProgram.gate (Operation := Empty) (false, false, p.2, [])
        else pure ()) := by
    refine IsOraclePPTOn.cond (Operation := DeviceOp) (by fun_prop) ?_
      (ComputableInPolyTime.const ()).isOraclePPTOn
    refine isOraclePPTOn_gate_with ?_
    have hidx : ComputableInPolyTime (fun p : List Bool × ℕ => p.2)
        (encPair encBits encUnary) encUnary :=
      ComputableInPolyTime.snd encBits encUnary
    exact (ComputableInPolyTime.const false).prod
      ((ComputableInPolyTime.const false).prod (hidx.prod (ComputableInPolyTime.const [])))
  have hstep : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encUnary) encUnary
      (fun p : List Bool × ℕ => (fun _ => p.2 + 1) <$>
        (if p.1.getD p.2 false then DeviceProgram.gate (Operation := Empty) (false, false, p.2, [])
        else pure ())) :=
    hstep_base.map_with (middle := encUnit) (f := fun p _ => p.2 + 1)
      (((ComputableInPolyTime.snd encBits encUnary).comp
        (ComputableInPolyTime.fst (encPair encBits encUnary) encUnit)).unary_add' (.const 1))
  have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth
    (Operation := DeviceOp) (input := encBits) (stateEncoding := encUnary)
    (count := List.length) (initial := fun _ => 0)
    (step := fun x idx => (fun _ => idx + 1) <$>
      (if x.getD idx false then DeviceProgram.gate (Operation := Empty) (false, false, idx, [])
      else pure ()))
    (by fun_prop) (ComputableInPolyTime.const 0) hstep
    (growth := fun _ => 1) (PolyBounded.const 1)
    (fun x state next hnext => by
      obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      simp [encUnary_apply])
  exact hiter.map (ComputableInPolyTime.const ())

/-- Running a list of `GateCode`s is strict oracle PPT. -/
theorem isOraclePPTOn_runGateCodes :
    IsOraclePPTOn (Operation := DeviceOp) (encList encGateCode) encUnit runGateCodes := by
  unfold runGateCodes
  have hstep_base : IsOraclePPTOn (Operation := DeviceOp)
      (encPair (encList encGateCode) encUnary) encUnit
      (fun p : List GateCode × ℕ =>
        DeviceProgram.gate (Operation := Empty) (false, p.1.getD p.2 (false, 0, []))) := by
    refine isOraclePPTOn_gate_with ?_
    have hget : ComputableInPolyTime
        (fun p : List GateCode × ℕ => p.1.getD p.2 (false, 0, []))
        (encPair (encList encGateCode) encUnary) encGateCode :=
      ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _) (false, 0, [])
    exact (ComputableInPolyTime.const false).prod hget
  have hstep : IsOraclePPTOn (Operation := DeviceOp)
      (encPair (encList encGateCode) encUnary) encUnary
      (fun p : List GateCode × ℕ => (fun _ => p.2 + 1) <$>
        DeviceProgram.gate (Operation := Empty) (false, p.1.getD p.2 (false, 0, []))) :=
    hstep_base.map_with (middle := encUnit) (f := fun p _ => p.2 + 1)
      (((ComputableInPolyTime.snd (encList encGateCode) encUnary).comp
        (ComputableInPolyTime.fst (encPair (encList encGateCode) encUnary) encUnit)).unary_add'
          (.const 1))
  have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth
    (Operation := DeviceOp) (input := encList encGateCode) (stateEncoding := encUnary)
    (count := List.length) (initial := fun _ => 0)
    (step := fun gs idx => (fun _ => idx + 1) <$>
      DeviceProgram.gate (Operation := Empty) (false, gs.getD idx (false, 0, [])))
    (by fun_prop) (ComputableInPolyTime.const 0) hstep
    (growth := fun _ => 1) (PolyBounded.const 1)
    (fun gs state next hnext => by
      obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      simp [encUnary_apply])
  exact hiter.map (ComputableInPolyTime.const ())

/-- Embed any `UniformCircuitFamily` (`Cslib.Complexity.BQP`) into `ClassicalQPT`. -/
def ClassicalQPT.ofUniformCircuitFamily (F : UniformCircuitFamily) : ClassicalQPT where
  width := F.width
  program x := do
    prepareInput x
    runGateCodes (F.gates x.length)
    let b ← DeviceProgram.requestBit (.inl .measure) (encUnary 0)
    return [b]
  polyTime_width := F.computableInPolyTime_width
  oraclePPT := by
    have h1 : IsOraclePPTOn encBits encUnit prepareInput := isOraclePPTOn_prepareInput
    have h2 : IsOraclePPTOn encBits encUnit (fun x => runGateCodes (F.gates x.length)) :=
      isOraclePPTOn_runGateCodes.preprocess
        (F.computableInPolyTime_gates.comp ComputableInPolyTime.length_bits)
    have h3 : IsOraclePPTOn encBits encBits (fun _ =>
        (fun b => [b]) <$> DeviceProgram.requestBit (Operation := Empty) (.inl .measure)
          (encUnary 0)) := by
      refine IsOraclePPTOn.map ?_ (by fun_prop)
      exact DeviceProgram.isOraclePPTOn_requestBit (Operation := Empty) encBits
        (.inl .measure) (ComputableInPolyTime.const (encUnary 0))
    have h23 : IsOraclePPTOn (encPair encBits encUnit) encBits (fun p => do
        runGateCodes (F.gates p.1.length)
        let b ← DeviceProgram.requestBit (Operation := Empty) (.inl .measure) (encUnary 0)
        return [b]) :=
      (h2.preprocess (ComputableInPolyTime.fst encBits encUnit)).bind_with
        (h3.preprocess ((ComputableInPolyTime.fst encBits encUnit).comp
          (ComputableInPolyTime.fst _ _)))
    exact h1.bind_with h23

/-- Pure state `|ψ⟩⟨ψ|` lifted into a `DeviceState m Unit Unit`. -/
private noncomputable def pureDevice {m : ℕ} (ψ : Qubits m) (hψ : ‖ψ‖ = 1) :
    DeviceState m Unit Unit where
  density := Matrix.reindex (Equiv.prodUnique (Fin m → Bool) Unit).symm
    (Equiv.prodUnique (Fin m → Bool) Unit).symm (pureState ψ)
  isDensityMatrix := by
    refine ⟨?_, ?_⟩
    · simpa [Matrix.reindex_apply] using
        (posSemidef_pureState ψ).submatrix (Equiv.prodUnique (Fin m → Bool) Unit)
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]
      rw [Equiv.sum_comp (Equiv.prodUnique (Fin m → Bool) Unit) (fun a => pureState ψ a a)]
      change (pureState ψ).trace = 1
      rw [trace_pureState, hψ]
      simp
  serviceState := ()

private theorem pureDevice_density {m : ℕ} (ψ : Qubits m) (hψ : ‖ψ‖ = 1)
    (p q : (Fin m → Bool) × Unit) :
    (pureDevice ψ hψ).density p q = pureState ψ p.1 q.1 := by
  simp [pureDevice, Matrix.reindex_apply]

private theorem pureDevice_ket_zero (m : ℕ) :
    pureDevice (ket (fun _ : Fin m => false)) (norm_ket _) = zeroDevice m := by
  apply DeviceState.ext
  · ext p q
    rw [pureDevice_density, zeroDevice_density, QuantumState.zero_density]
  · rfl

private theorem evolve_pureDevice {m : ℕ} (U : unitaryGroup (Fin m → Bool) ℂ)
    (ψ : Qubits m) (hψ : ‖ψ‖ = 1) :
    (pureDevice ψ hψ).evolve U = pureDevice (unitaryEquiv U ψ) (by simp [hψ]) := by
  apply DeviceState.ext
  · ext p q
    rw [DeviceState.evolve_density, densityConj_apply, pureDevice_density, pureState_apply,
      unitaryEquiv_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, pureDevice_density, pureState_apply, Matrix.mulVec, dotProduct]
    have hinner (b : (Fin m → Bool) × Unit) :
        (∑ a : (Fin m → Bool) × Unit,
          ((U : Matrix _ _ ℂ) p.1 a.1 * (if True then (1 : ℂ) else 0)) *
            (ψ.ofLp a.1 * star (ψ.ofLp b.1))) =
        (∑ a : Fin m → Bool, (U : Matrix _ _ ℂ) p.1 a * ψ.ofLp a) * star (ψ.ofLp b.1) := by
      rw [Fintype.sum_prod_type_right]
      simp only [Fintype.sum_unique, ite_true, mul_one, ← mul_assoc, ← Finset.sum_mul]
    rw [Fintype.sum_prod_type_right]
    simp only [Fintype.sum_unique]
    calc (∑ b : Fin m → Bool,
            (∑ a : (Fin m → Bool) × Unit,
              ((U : Matrix _ _ ℂ) p.1 a.1 * (if True then (1 : ℂ) else 0)) *
                (ψ.ofLp a.1 * star (ψ.ofLp b))) *
              star ((U : Matrix _ _ ℂ) q.1 b * (if True then (1 : ℂ) else 0)))
        = ∑ b : Fin m → Bool,
            ((∑ a : Fin m → Bool, (U : Matrix _ _ ℂ) p.1 a * ψ.ofLp a) * star (ψ.ofLp b)) *
              star ((U : Matrix _ _ ℂ) q.1 b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hinner (b, ()), ite_true, mul_one]
      _ = (∑ a : Fin m → Bool, (U : Matrix _ _ ℂ) p.1 a * ψ.ofLp a) *
            ∑ b : Fin m → Bool, star (ψ.ofLp b) * star ((U : Matrix _ _ ℂ) q.1 b) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
      _ = _ := by
          congr 1
          rw [star_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [star_mul]
  · rfl

private theorem runWith_prepareInput {m : ℕ} (x : List Bool) (hx : x.length ≤ m) :
    ProbOracleComp.runWith (qHandler m) (prepareInput x) (zeroDevice m) =
      PMF.pure ((), pureDevice (ket (inputState m x)) (norm_ket _)) := by
  have hloop : ∀ k (hk : k ≤ x.length),
      ProbOracleComp.runWith (qHandler m)
        (OracleComp.iterate k
          (fun idx => (fun _ => idx + 1) <$>
            (if x.getD idx false then DeviceProgram.gate (false, false, idx, []) else pure ())) 0)
        (zeroDevice m) =
      PMF.pure (k, pureDevice
        (ket (fun i : Fin m => if i.val < k then x.getD i.val false else false)) (norm_ket _)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, pureDevice_ket_zero]
    | succ k ih =>
      intro hk
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih (by omega), PMF.pure_bind,
        ProbOracleComp.runWith_map]
      by_cases hb : x.getD k false = true
      · rw [ite_eq_left hb, qHandler_eq, DeviceProgram.runWith_gate emptyOracle emptyService,
          pmf_map_pure]
        congr 1
        dsimp only [Prod.map, id_eq]
        refine Prod.ext rfl ?_
        have hlt : k < m := by omega
        apply DeviceState.ext
        · ext p q
          rw [density_instruction_not ⟨k, hlt⟩, pureDevice_density, pureDevice_density,
            pureState_apply, pureState_apply, ket_apply, ket_apply, ket_apply, ket_apply]
          have hupd (z : Fin m → Bool) :
              Function.update z ⟨k, hlt⟩ (!z ⟨k, hlt⟩) =
                (fun i : Fin m => if i.val < k then x.getD i.val false else false) ↔
              z = (fun i : Fin m => if i.val < k + 1 then x.getD i.val false else false) := by
            constructor
            · intro h
              funext i
              by_cases hik : i.val = k
              · have hi : i = ⟨k, hlt⟩ := Fin.ext hik
                have h0 := congrFun h ⟨k, hlt⟩
                simp only [Function.update_self, lt_irrefl, ↓reduceIte, Bool.not_eq_false'] at h0
                rw [hi, h0]
                simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, hb]
              · have hne : i ≠ ⟨k, hlt⟩ := fun he => hik (congrArg Fin.val he)
                have h0 := congrFun h i
                simp only [Function.update_of_ne hne] at h0
                rw [h0]
                by_cases hlt' : i.val < k
                · have hlt'' : i.val < k + 1 := by omega
                  simp [hlt', hlt'']
                · have hlt'' : ¬ (i.val < k + 1) := by omega
                  simp [hlt', hlt'']
            · intro h
              subst h
              funext i
              by_cases hik : i.val = k
              · have hi : i = ⟨k, hlt⟩ := Fin.ext hik
                rw [hi]
                simp only [Function.update_self, lt_irrefl, lt_add_iff_pos_right, zero_lt_one,
                  ↓reduceIte, hb, Bool.not_true]
              · have hne : i ≠ ⟨k, hlt⟩ := fun he => hik (congrArg Fin.val he)
                rw [Function.update_of_ne hne]
                by_cases hlt' : i.val < k
                · have hlt'' : i.val < k + 1 := by omega
                  simp [hlt', hlt'']
                · have hlt'' : ¬ (i.val < k + 1) := by omega
                  simp [hlt', hlt'']
          simp only [hupd]
        · rfl
      · have hbf : x.getD k false = false := Bool.eq_false_iff.mpr hb
        rw [ite_eq_right hb, ProbOracleComp.runWith_pure, pmf_map_pure]
        congr 1
        dsimp only [Prod.map, id_eq]
        refine Prod.ext rfl ?_
        have hfun : (fun i : Fin m => if i.val < k then x.getD i.val false else false) =
            (fun i : Fin m => if i.val < k + 1 then x.getD i.val false else false) := by
          funext i
          by_cases hik : i.val = k
          · rw [hik]
            simp only [lt_irrefl, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, hbf]
          · by_cases hlt' : i.val < k
            · have hlt'' : i.val < k + 1 := by omega
              simp [hlt', hlt'']
            · have hlt'' : ¬ (i.val < k + 1) := by omega
              simp [hlt', hlt'']
        rw [hfun]
  rw [prepareInput, ProbOracleComp.runWith_map, hloop x.length le_rfl, pmf_map_pure]
  congr 1
  dsimp only [Prod.map, id_eq]
  refine Prod.ext rfl ?_
  have hfun : (fun i : Fin m => if i.val < x.length then x.getD i.val false else false) =
      inputState m x := by
    funext i
    simp only [inputState]
    by_cases hi : i.val < x.length
    · simp [hi]
    · simp [hi, List.getD_eq_getElem?_getD]
  rw [hfun]

private theorem runWith_runGateCodes {m : ℕ} (gs : List GateCode) (s : DeviceState m Unit Unit) :
    ProbOracleComp.runWith (qHandler m) (runGateCodes gs) s =
      PMF.pure ((), s.evolve (Circuit.ofCodes m gs).matrix) := by
  have hloop : ∀ k (hk : k ≤ gs.length),
      ProbOracleComp.runWith (qHandler m)
        (OracleComp.iterate k
          (fun idx => (fun _ => idx + 1) <$>
            DeviceProgram.gate (false, gs.getD idx (false, 0, []))) 0) s =
      PMF.pure (k, s.evolve (Circuit.ofCodes m (gs.take k)).matrix) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, Circuit.ofCodes,
        Circuit.matrix_nil]
    | succ k ih =>
      intro hk
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih (by omega), PMF.pure_bind,
        ProbOracleComp.runWith_map, qHandler_eq,
        DeviceProgram.runWith_gate emptyOracle emptyService, pmf_map_pure]
      congr 1
      dsimp only [Prod.map, id_eq]
      refine Prod.ext rfl ?_
      have htake : gs.take (k + 1) = gs.take k ++ [gs.getD k (false, 0, [])] := by
        rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp
      rw [htake, Circuit.ofCodes_append, Circuit.matrix_append, DeviceState.evolve_mul,
        DeviceState.instruction_eq_evolve]
      have hsingle :
          OracleCircuit.toCircuit m emptyOracle
            [OracleGateCode.gate (false, gs.getD k (false, 0, []))] =
          Circuit.ofCodes m [gs.getD k (false, 0, [])] := by
        simpa using OracleCircuit.toCircuit_map_gateCode (m := m) (H := emptyOracle)
          [gs.getD k (false, 0, [])]
      rw [hsingle]
  rw [runGateCodes, ProbOracleComp.runWith_map, hloop gs.length le_rfl, List.take_length,
    pmf_map_pure]
  rfl

/-- Embedding a `UniformCircuitFamily` into `ClassicalQPT` preserves acceptance probability
identically on every input word. -/
theorem ClassicalQPT.acceptProb_ofUniformCircuitFamily (F : UniformCircuitFamily) (x : List Bool) :
    (ClassicalQPT.ofUniformCircuitFamily F).acceptProb x = F.acceptProb x := by
  have hm : 0 < F.width x.length := F.width_pos x.length
  have hx : x.length ≤ F.width x.length := F.le_width x.length
  rw [ClassicalQPT.acceptProb_eq, ClassicalQPT.evalBit_eq, ClassicalQPT.eval_eq]
  simp only [ClassicalQPT.ofUniformCircuitFamily]
  rw [ProbOracleComp.runWith_bind, runWith_prepareInput x hx, PMF.pure_bind,
    ProbOracleComp.runWith_bind, runWith_runGateCodes, PMF.pure_bind,
    evolve_pureDevice, ProbOracleComp.runWith_bind, runWith_requestBit_measure ⟨0, hm⟩]
  simp only [ProbOracleComp.runWith_pure, PMF.map_comp]
  have hfst : (((fun w : List Bool => w.headD false) ∘ Prod.fst) ∘
      fun p : Bool × DeviceState (F.width x.length) Unit Unit => ([p.1], p.2)) = Prod.fst := rfl
  have hbind : ((pureDevice
      (unitaryEquiv (Circuit.ofCodes (F.width x.length) (F.gates x.length)).matrix
        (ket (inputState (F.width x.length) x))) (by simp [norm_ket])).measure
      (fun y => y ⟨0, hm⟩)).bind (fun p => PMF.pure ([p.1], p.2)) =
      ((pureDevice
        (unitaryEquiv (Circuit.ofCodes (F.width x.length) (F.gates x.length)).matrix
          (ket (inputState (F.width x.length) x))) (by simp [norm_ket])).measure
        (fun y => y ⟨0, hm⟩)).map (fun p => ([p.1], p.2)) :=
    PMF.bind_pure_comp _ _
  rw [hbind, PMF.map_comp, hfst, DeviceState.measure_map_fst]
  set ψ := Circuit.run (Circuit.ofCodes (F.width x.length) (F.gates x.length))
    (inputState (F.width x.length) x)
  have hψ : ‖ψ‖ = 1 := Circuit.norm_run _ _
  have hmap : ((POVM.basis.measureDensity (pureDevice ψ hψ).density
      (pureDevice ψ hψ).isDensityMatrix).map ((fun y : Fin (F.width x.length) → Bool =>
        y ⟨0, hm⟩) ∘ Prod.fst) true) =
      ENNReal.ofReal (measureProb ψ (onesAt (F.width x.length) [0])) := by
    rw [map_measureDensity_basis_apply]
    congr 1
    rw [Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply, classicalDensityBranch_apply, Function.comp_apply,
      pureDevice_density, pureState_apply]
    rw [Fintype.sum_prod_type_right]
    simp only [Fintype.sum_unique, measureProb, onesAt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hmem : (∀ j ∈ ([0] : List ℕ), ∃ h : j < F.width x.length, y ⟨j, h⟩ = true) ↔
        y ⟨0, hm⟩ = true := by
      simp [hm]
    by_cases hy : y ⟨0, hm⟩ = true
    · rw [ite_eq_left ⟨hy, hy⟩, ite_eq_left (hmem.mpr hy)]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.mul_re]
    · rw [ite_eq_right (fun hc => hy hc.1), ite_eq_right (mt hmem.mp hy)]
      simp
  exact (congrArg ENNReal.toReal hmap).trans (ENNReal.toReal_ofReal (measureProb_nonneg _ _))

/-! ### Classical QPT Composition and Repetition Combinators -/

/-- Pre-compose a `ClassicalQPT` algorithm with a deterministic polynomial-time input map `f`
using an explicit polynomial-time width bound `w`. -/
def ClassicalQPT.preprocessWithBound (Q : ClassicalQPT) (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits)
    (w : ℕ → ℕ) (hw_poly : ComputableInPolyTime w encUnary encUnary)
    (_hw : ∀ x, Q.width (f x).length ≤ w x.length) : ClassicalQPT where
  width := w
  program x := shiftProgram 0 (Q.width (f x).length) (Q.program (f x))
  polyTime_width := hw_poly
  oraclePPT :=
    have hwidth : ComputableInPolyTime (fun x => Q.width (f x).length) encBits encUnary :=
      Q.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hf)
    isOraclePPTOn_shiftProgram Q.oraclePPT hf (.const 0) hwidth

/-- Exact output distribution of `ClassicalQPT.preprocessWithBound`. -/
@[simp] theorem ClassicalQPT.eval_preprocessWithBound (Q : ClassicalQPT) (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits)
    (w : ℕ → ℕ) (hw_poly : ComputableInPolyTime w encUnary encUnary)
    (hw : ∀ x, Q.width (f x).length ≤ w x.length) (x : List Bool) :
    (Q.preprocessWithBound f hf w hw_poly hw).eval x = Q.eval (f x) := by
  rw [ClassicalQPT.eval_eq, ClassicalQPT.eval_eq]
  simp only [ClassicalQPT.preprocessWithBound]
  exact runWith_shiftProgram_zeroDevice (off := 0) (w := Q.width (f x).length)
    (m := w x.length) (by simpa using hw x) (Q.program (f x))

/-- Pre-compose a `ClassicalQPT` algorithm with any deterministic polynomial-time map `f`,
automatically synthesizing a polynomial register-width bound. -/
noncomputable def ClassicalQPT.preprocess (Q : ClassicalQPT) (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits) : ClassicalQPT :=
  let hpb := exists_poly_bound (Q.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hf))
  let c := Classical.choose hpb
  let d := Classical.choose (Classical.choose_spec hpb)
  have hbound : ∀ x : List Bool, Q.width (f x).length ≤ c * (x.length + 1) ^ d :=
    fun x => Classical.choose_spec (Classical.choose_spec hpb) x
  Q.preprocessWithBound f hf (fun n => c * (n + 1) ^ d)
    ((ComputableInPolyTime.const c).unary_mul'
      ((ComputableInPolyTime.unary_pow d).comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add' (.const 1))))
    hbound

/-- Exact output distribution of `ClassicalQPT.preprocess`. -/
@[simp] theorem ClassicalQPT.eval_preprocess (Q : ClassicalQPT) (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits) (x : List Bool) :
    (Q.preprocess f hf).eval x = Q.eval (f x) := by
  unfold ClassicalQPT.preprocess
  exact Q.eval_preprocessWithBound f hf _ _ _ x

/-- Post-compose a `ClassicalQPT` algorithm with a deterministic polynomial-time function `g`
that may also inspect the original input `x`. -/
def ClassicalQPT.postprocessWithInput (Q : ClassicalQPT) (g : List Bool × List Bool → List Bool)
    (hg : ComputableInPolyTime g (encPair encBits encBits) encBits) : ClassicalQPT where
  width := Q.width
  program x := (fun y => g (x, y)) <$> Q.program x
  polyTime_width := Q.polyTime_width
  oraclePPT := Q.oraclePPT.map_with hg

/-- Exact output distribution of `ClassicalQPT.postprocessWithInput`. -/
@[simp] theorem ClassicalQPT.eval_postprocessWithInput (Q : ClassicalQPT)
    (g : List Bool × List Bool → List Bool)
    (hg : ComputableInPolyTime g (encPair encBits encBits) encBits) (x : List Bool) :
    (Q.postprocessWithInput g hg).eval x = (Q.eval x).map (fun y => g (x, y)) := by
  rw [ClassicalQPT.eval_eq, ClassicalQPT.eval_eq]
  simp only [ClassicalQPT.postprocessWithInput, ProbOracleComp.runWith_map, PMF.map_comp]
  rfl

/-- Post-compose a `ClassicalQPT` algorithm with a deterministic polynomial-time function `g`. -/
def ClassicalQPT.postprocess (Q : ClassicalQPT) (g : List Bool → List Bool)
    (hg : ComputableInPolyTime g encBits encBits) : ClassicalQPT :=
  Q.postprocessWithInput (fun p => g p.2) (hg.comp (ComputableInPolyTime.snd encBits encBits))

/-- Exact output distribution of `ClassicalQPT.postprocess`. -/
@[simp] theorem ClassicalQPT.eval_postprocess (Q : ClassicalQPT) (g : List Bool → List Bool)
    (hg : ComputableInPolyTime g encBits encBits) (x : List Bool) :
    (Q.postprocess g hg).eval x = (Q.eval x).map g :=
  Q.eval_postprocessWithInput _ _ x

/-- Execute a `ClassicalQPT` algorithm `Q` independently `k |x|` times, resetting all qubits
between runs, and return the `k |x|` resulting first bits as a `List Bool`. -/
def ClassicalQPT.repeatBitCount (Q : ClassicalQPT) (k : ℕ → ℕ)
    (hk : ComputableInPolyTime k encUnary encUnary) : ClassicalQPT where
  width := Q.width
  program x :=
    OracleComp.iterate (k x.length)
      (fun acc =>
        Q.program x >>= fun y =>
          (fun _ => acc ++ [y.headD false]) <$> resetRange 0 (Q.width x.length))
      []
  polyTime_width := Q.polyTime_width
  oraclePPT := by
    have hq : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encBits) encBits
        (fun p : List Bool × List Bool => Q.program p.1) :=
      Q.oraclePPT.preprocess (ComputableInPolyTime.fst encBits encBits)
    have hr : IsOraclePPTOn (Operation := DeviceOp)
        (encPair (encPair encBits encBits) encBits) encUnit
        (fun p : (List Bool × List Bool) × List Bool => resetRange 0 (Q.width p.1.1.length)) :=
      isOraclePPTOn_resetRange (ComputableInPolyTime.const 0)
        (Q.polyTime_width.comp (ComputableInPolyTime.length_bits.comp
          ((ComputableInPolyTime.fst encBits encBits).comp
            (ComputableInPolyTime.fst (encPair encBits encBits) encBits))))
    have happ : ComputableInPolyTime
        (fun p : ((List Bool × List Bool) × List Bool) × Unit => p.1.1.2 ++ [p.1.2.headD false])
        (encPair (encPair (encPair encBits encBits) encBits) encUnit) encBits := by
      have hacc : ComputableInPolyTime
          (fun p : ((List Bool × List Bool) × List Bool) × Unit => p.1.1.2)
          (encPair (encPair (encPair encBits encBits) encBits) encUnit) encBits :=
        (ComputableInPolyTime.snd encBits encBits).comp
          ((ComputableInPolyTime.fst (encPair encBits encBits) encBits).comp
            (ComputableInPolyTime.fst _ _))
      have hy : ComputableInPolyTime
          (fun p : ((List Bool × List Bool) × List Bool) × Unit => p.1.2)
          (encPair (encPair (encPair encBits encBits) encBits) encUnit) encBits :=
        (ComputableInPolyTime.snd (encPair encBits encBits) encBits).comp
          (ComputableInPolyTime.fst _ _)
      have hhd_b : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
        ComputableInPolyTime.headD false
      have hsingleton : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
      exact ComputableInPolyTime.bitsAppend hacc ((hsingleton.comp hhd_b).comp hy)
    have hstep : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encBits) encBits
        (fun p : List Bool × List Bool =>
          Q.program p.1 >>= fun y =>
            (fun _ => p.2 ++ [y.headD false]) <$> resetRange 0 (Q.width p.1.length)) :=
      hq.bind_with (hr.map_with happ)
    exact IsOraclePPTOn.iterateWith_of_bounded_growth
      (Operation := DeviceOp) (input := encBits) (stateEncoding := encBits)
      (count := fun x => k x.length) (initial := fun _ => [])
      (step := fun x acc =>
        Q.program x >>= fun y =>
          (fun _ => acc ++ [y.headD false]) <$> resetRange 0 (Q.width x.length))
      (hk.comp ComputableInPolyTime.length_bits)
      (ComputableInPolyTime.const [])
      hstep
      (growth := fun _ => 1) (PolyBounded.const 1)
      (fun x state next hnext => by
        obtain ⟨y, _, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
        simp [encBits])

/-- Repeating `Q` `k |x|` times with full qubit resets produces `k |x|` independent samples of
`Q.evalBit x`. -/
theorem ClassicalQPT.eval_repeatBitCount (Q : ClassicalQPT) (k : ℕ → ℕ)
    (hk : ComputableInPolyTime k encUnary encUnary) (x : List Bool) :
    (Q.repeatBitCount k hk).eval x = (PMF.iid (Q.evalBit x) (k x.length)).map List.ofFn := by
  have hloop : ∀ n,
      ProbOracleComp.runWith (qHandler (Q.width x.length))
        (OracleComp.iterate n
          (fun acc =>
            Q.program x >>= fun y =>
              (fun _ => acc ++ [y.headD false]) <$> resetRange 0 (Q.width x.length))
          [])
        (zeroDevice (Q.width x.length)) =
      (PMF.iid (Q.evalBit x) n).map (fun v => (List.ofFn v, zeroDevice (Q.width x.length))) := by
    intro n
    induction n with
    | zero =>
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.iid, pmf_map_pure]
      rfl
    | succ n ih =>
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih, PMF.bind_map]
      have hstep (v : Fin n → Bool) :
          ProbOracleComp.runWith (qHandler (Q.width x.length))
            (Q.program x >>= fun y =>
              (fun _ => List.ofFn v ++ [y.headD false]) <$> resetRange 0 (Q.width x.length))
            (zeroDevice (Q.width x.length)) =
          (Q.evalBit x).map (fun b =>
            (List.ofFn v ++ [b], zeroDevice (Q.width x.length))) := by
        rw [ProbOracleComp.runWith_bind]
        have hreset (p : List Bool × DeviceState (Q.width x.length) Unit Unit) :
            ProbOracleComp.runWith (qHandler (Q.width x.length))
              ((fun _ => List.ofFn v ++ [p.1.headD false]) <$> resetRange 0 (Q.width x.length))
              p.2 =
            PMF.pure (List.ofFn v ++ [p.1.headD false], zeroDevice (Q.width x.length)) := by
          rw [ProbOracleComp.runWith_map, runWith_resetRange_eq_zeroDevice, pmf_map_pure]
          rfl
        simp_rw [hreset]
        rw [ClassicalQPT.evalBit_eq, ClassicalQPT.eval_eq, PMF.map_comp, PMF.map_comp]
        exact PMF.bind_pure_comp _ _
      have hiid : PMF.iid (Q.evalBit x) (n + 1) =
          (PMF.iid (Q.evalBit x) n).bind (fun v =>
            (Q.evalBit x).map (fun b => Fin.snoc (α := fun _ => Bool) v b)) := by
        ext w
        rw [PMF.iid_apply, PMF.bind_apply]
        simp_rw [PMF.map_apply, PMF.iid_apply]
        symm
        rw [tsum_eq_single (Fin.init w)]
        · rw [tsum_eq_single (w (Fin.last n))]
          · rw [Fin.snoc_init_self w, ite_eq_left rfl, Fin.prod_univ_castSucc]
            rfl
          · intro b hb
            rw [ite_eq_right]
            intro heq
            apply hb
            have := congrFun heq (Fin.last n)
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
      rw [hiid, PMF.map_bind]
      congr 1; funext v
      exact (hstep v).trans (by
        rw [PMF.map_comp]
        congr 1; funext b
        dsimp only [Function.comp_apply]
        rw [List.ofFn_succ']
        simp [Fin.snoc_castSucc, Fin.snoc_last])
  rw [ClassicalQPT.eval_eq]
  simp only [ClassicalQPT.repeatBitCount]
  rw [hloop (k x.length), PMF.map_comp]
  rfl

/-- Sequential composition of two `ClassicalQPT` algorithms: run `Q₁` on `x`, reset all qubits,
and run `Q₂` on `encPair encBits encBits (x, y)`. -/
noncomputable def ClassicalQPT.bindSeq (Q₁ Q₂ : ClassicalQPT) : ClassicalQPT :=
  let hlen1 := Q₁.oraclePPT.length_le
  let c1 := Classical.choose hlen1
  let d1 := Classical.choose (Classical.choose_spec hlen1)
  let hpb2 := exists_poly_bound Q₂.polyTime_width
  let c2 := Classical.choose hpb2
  let d2 := Classical.choose (Classical.choose_spec hpb2)
  let wBound (n : ℕ) : ℕ :=
    max (Q₁.width n) (c2 * (2 * n + 1 + c1 * (n + 1) ^ d1 + 1) ^ d2)
  have hwBound : ComputableInPolyTime wBound encUnary encUnary := by
    have hw1 := Q₁.polyTime_width
    have hid := ComputableInPolyTime.id' (encIn := encUnary)
    have hp1 : ComputableInPolyTime (fun n => c1 * (n + 1) ^ d1) encUnary encUnary :=
      (ComputableInPolyTime.const c1).unary_mul'
        ((ComputableInPolyTime.unary_pow d1).comp (hid.unary_add' (.const 1)))
    have hinner : ComputableInPolyTime
        (fun n => 2 * n + 1 + c1 * (n + 1) ^ d1 + 1) encUnary encUnary :=
      ((((ComputableInPolyTime.const 2).unary_mul' hid).unary_add' (.const 1)).unary_add'
        hp1).unary_add' (.const 1)
    have hpoly : ComputableInPolyTime
        (fun n : ℕ => c2 * (2 * n + 1 + c1 * (n + 1) ^ d1 + 1) ^ d2) encUnary encUnary :=
      (ComputableInPolyTime.const c2).unary_mul' ((ComputableInPolyTime.unary_pow d2).comp hinner)
    exact ComputableInPolyTime.unary_max.comp (hw1.prod hpoly)
  { width := wBound
    program := fun x => do
      let y ← shiftProgram 0 (Q₁.width x.length) (Q₁.program x)
      resetRange 0 (wBound x.length)
      let z := encPair encBits encBits (x, y)
      shiftProgram 0 (Q₂.width z.length) (Q₂.program z)
    polyTime_width := hwBound
    oraclePPT := by
      have h1 : IsOraclePPTOn (Operation := DeviceOp) encBits encBits
          (fun x => shiftProgram 0 (Q₁.width x.length) (Q₁.program x)) :=
        isOraclePPTOn_shiftProgram Q₁.oraclePPT (ComputableInPolyTime.id' (encIn := encBits))
          (.const 0) (Q₁.polyTime_width.comp ComputableInPolyTime.length_bits)
      have hr : IsOraclePPTOn (Operation := DeviceOp) (encPair encBits encBits) encUnit
          (fun p : List Bool × List Bool => resetRange 0 (wBound p.1.length)) :=
        isOraclePPTOn_resetRange (.const 0)
          (hwBound.comp
            (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encBits)))
      have hz : ComputableInPolyTime
          (fun p : (List Bool × List Bool) × Unit => encPair encBits encBits p.1)
          (encPair (encPair encBits encBits) encUnit) encBits :=
        ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst (encPair encBits encBits)
          encUnit)
      have h2 : IsOraclePPTOn (Operation := DeviceOp)
          (encPair (encPair encBits encBits) encUnit) encBits
          (fun p : (List Bool × List Bool) × Unit =>
            shiftProgram 0 (Q₂.width (encPair encBits encBits p.1).length)
              (Q₂.program (encPair encBits encBits p.1))) :=
        isOraclePPTOn_shiftProgram Q₂.oraclePPT hz (.const 0)
          (Q₂.polyTime_width.comp (ComputableInPolyTime.length_bits.comp hz))
      exact h1.bind_with (hr.bind_with h2) }

/-- Exact output distribution of `ClassicalQPT.bindSeq`. -/
@[simp] theorem ClassicalQPT.eval_bindSeq (Q₁ Q₂ : ClassicalQPT) (x : List Bool) :
    (Q₁.bindSeq Q₂).eval x =
      (Q₁.eval x).bind (fun y => Q₂.eval (encPair encBits encBits (x, y))) := by
  classical
  set hlen1 := Q₁.oraclePPT.length_le
  set c1 := Classical.choose hlen1
  set d1 := Classical.choose (Classical.choose_spec hlen1)
  have h1_le := Classical.choose_spec (Classical.choose_spec hlen1)
  set hpb2 := exists_poly_bound Q₂.polyTime_width
  set c2 := Classical.choose hpb2
  set d2 := Classical.choose (Classical.choose_spec hpb2)
  have hw2_le : ∀ m, Q₂.width m ≤ c2 * (m + 1) ^ d2 := fun m => by
    have h := Classical.choose_spec (Classical.choose_spec hpb2) m
    rw [encUnary_apply, List.length_replicate] at h
    exact h
  set M := max (Q₁.width x.length) (c2 * (2 * x.length + 1 + c1 * (x.length + 1) ^ d1 + 1) ^ d2)
  rw [ClassicalQPT.eval_eq]
  change (ProbOracleComp.runWith (qHandler M)
    (do
      let y ← shiftProgram 0 (Q₁.width x.length) (Q₁.program x)
      resetRange 0 M
      let z := encPair encBits encBits (x, y)
      shiftProgram 0 (Q₂.width z.length) (Q₂.program z)) (zeroDevice M)).map Prod.fst = _
  rw [ProbOracleComp.runWith_bind,
    ← productDevice_zero (off := 0) (w := Q₁.width x.length) (m := M) (by simp [M]),
    runWith_shiftProgram_product (off := 0) (w := Q₁.width x.length) (m := M) (by simp [M]),
    PMF.map_bind, PMF.bind_map]
  rw [ClassicalQPT.eval_eq, PMF.bind_map]
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ (ProbOracleComp.runWith (qHandler (Q₁.width x.length)) (Q₁.program x)
      (zeroDevice (Q₁.width x.length))).support
  · congr 1
    dsimp only [Function.comp_apply]
    have hpy : p.1.length ≤ c1 * (x.length + 1) ^ d1 :=
      h1_le x (DeviceState (Q₁.width x.length) Unit Unit) (qHandler (Q₁.width x.length))
        (zeroDevice (Q₁.width x.length)) p.2 p.1 hp
    have hz_len : (encPair encBits encBits (x, p.1)).length ≤
        2 * x.length + 1 + c1 * (x.length + 1) ^ d1 := by
      rw [length_encPair]
      simp only [encBits, Function.Embedding.coe_refl, id_eq]
      omega
    have hw2_M : Q₂.width (encPair encBits encBits (x, p.1)).length ≤ M := by
      calc Q₂.width (encPair encBits encBits (x, p.1)).length
          ≤ c2 * ((encPair encBits encBits (x, p.1)).length + 1) ^ d2 := hw2_le _
        _ ≤ c2 * (2 * x.length + 1 + c1 * (x.length + 1) ^ d1 + 1) ^ d2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ ≤ M := le_max_right _ _
    rw [ProbOracleComp.runWith_bind, runWith_resetRange_eq_zeroDevice, PMF.pure_bind,
      runWith_shiftProgram_zeroDevice (off := 0) (by simpa using hw2_M), ClassicalQPT.eval_eq]
  · simp [(PMF.apply_eq_zero_iff _ p).mpr hp]

/-! ### Measuring Contiguous Classical-Advice Registers -/

/-- Measure wires `off, off + 1, …, off + len - 1` sequentially in the computational basis and
return the resulting `len`-bit string. -/
def measureRange (off len : ℕ) : WordOracleComp DeviceOp (List Bool) :=
  OracleComp.iterate len
    (fun acc =>
      (fun b => acc ++ [b]) <$>
        DeviceProgram.requestBit (.inl .measure) (encUnary (off + acc.length)))
    []

/-- Semantic unfolding of `measureRange`. -/
theorem measureRange_eq (off len : ℕ) :
    measureRange off len =
      OracleComp.iterate len
        (fun acc =>
          (fun b => acc ++ [b]) <$>
            DeviceProgram.requestBit (.inl .measure) (encUnary (off + acc.length)))
        [] := by rfl

/-- Measuring a contiguous block of poly-time computable offset and length is strict oracle PPT. -/
theorem isOraclePPTOn_measureRange {α : Type} {enc : α ↪ List Bool}
    {off len : α → ℕ}
    (hoff : ComputableInPolyTime off enc encUnary)
    (hlen : ComputableInPolyTime len enc encUnary) :
    IsOraclePPTOn (Operation := DeviceOp) enc encBits (fun a => measureRange (off a) (len a)) := by
  have hreq : IsOraclePPTOn (Operation := DeviceOp) (encPair enc encBits) encBool
      (fun p : α × List Bool =>
        DeviceProgram.requestBit (Operation := Empty) (.inl .measure)
          (encUnary (off p.1 + p.2.length))) :=
    DeviceProgram.isOraclePPTOn_requestBit (Operation := Empty) (encPair enc encBits)
      (.inl .measure)
      (ComputableInPolyTime.encoding_comp
        ((hoff.comp (ComputableInPolyTime.fst enc encBits)).unary_add'
          (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd enc encBits))))
  have hstep : IsOraclePPTOn (Operation := DeviceOp) (encPair enc encBits) encBits
      (fun p : α × List Bool =>
        (fun b => p.2 ++ [b]) <$>
          DeviceProgram.requestBit (Operation := Empty) (.inl .measure)
            (encUnary (off p.1 + p.2.length))) := by
    have happ : ComputableInPolyTime
        (fun q : (α × List Bool) × Bool => q.1.2 ++ [q.2])
        (encPair (encPair enc encBits) encBool) encBits := by
      have h1 : ComputableInPolyTime (fun q : (α × List Bool) × Bool => q.1.2)
          (encPair (encPair enc encBits) encBool) encBits :=
        (ComputableInPolyTime.snd enc encBits).comp
          (ComputableInPolyTime.fst (encPair enc encBits) encBool)
      have hsingleton : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by fun_prop
      have h2 : ComputableInPolyTime (fun q : (α × List Bool) × Bool => [q.2])
          (encPair (encPair enc encBits) encBool) encBits :=
        hsingleton.comp (ComputableInPolyTime.snd (encPair enc encBits) encBool)
      exact ComputableInPolyTime.bitsAppend h1 h2
    exact hreq.map_with (f := fun p b => p.2 ++ [b]) happ
  exact IsOraclePPTOn.iterateWith_of_bounded_growth
    (Operation := DeviceOp) (input := enc) (stateEncoding := encBits)
    (count := len) (initial := fun _ => [])
    (step := fun a acc =>
      (fun b => acc ++ [b]) <$>
        DeviceProgram.requestBit (Operation := Empty) (.inl .measure)
          (encUnary (off a + acc.length)))
    hlen (ComputableInPolyTime.const []) hstep
    (growth := fun _ => 1) (PolyBounded.const 1)
    (fun a state next hnext => by
      obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      simp [encBits])

/-- Measuring wires `[q, q + z.length)` of `(ρ.tensor (QuantumState.ofBits z)).toDevice h`
returns `z` with certainty and leaves the entire device state undisturbed. -/
theorem runWith_measureRange_tensor_ofBits {q m : ℕ} (ρ : QuantumState q) (z : List Bool)
    (h : q + z.length ≤ m) :
    ProbOracleComp.runWith (qHandler m) (measureRange q z.length)
      ((ρ.tensor (QuantumState.ofBits z)).toDevice h) =
    PMF.pure (z, (ρ.tensor (QuantumState.ofBits z)).toDevice h) := by
  set st := (ρ.tensor (QuantumState.ofBits z)).toDevice h
  have hbranch_bit (k : ℕ) (hk : k < z.length) :
      classicalDensityBranch ((fun x : Fin m → Bool => x ⟨q + k, by omega⟩) ∘ Prod.fst)
        z[k] st.density = st.density := by
    ext p r
    simp only [classicalDensityBranch_apply, Function.comp_apply]
    by_cases hboth : p.1 ⟨q + k, by omega⟩ = z[k] ∧ r.1 ⟨q + k, by omega⟩ = z[k]
    · rw [ite_eq_left hboth]
    · rw [ite_eq_right hboth]
      symm
      rw [QuantumState.toDevice_density, QuantumState.embedPrefix_density]
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, QuantumState.tensor_density, QuantumState.ofBits_density,
        pureState_apply, ket_apply]
      have hcoord (x : Fin m → Bool) :
          (QuantumState.splitAdd q z.length ((QuantumState.splitPrefix h x).1)).2 ⟨k, hk⟩ =
            x ⟨q + k, by omega⟩ := by
        simp [QuantumState.splitAdd_apply,
          QuantumState.splitPrefix_apply]
      have hne : (QuantumState.splitAdd q z.length ((QuantumState.splitPrefix h p.1).1)).2 ≠
            (fun i : Fin z.length => z[i.val]) ∨
          (QuantumState.splitAdd q z.length ((QuantumState.splitPrefix h r.1).1)).2 ≠
            (fun i : Fin z.length => z[i.val]) := by
        by_contra hall
        push Not at hall
        apply hboth
        exact ⟨by simpa [hcoord p.1] using congrFun hall.1 ⟨k, hk⟩,
               by simpa [hcoord r.1] using congrFun hall.2 ⟨k, hk⟩⟩
      rcases hne with hp | hr
      · simp [hp]
      · simp [hr]
  have hloop : ∀ k (hk : k ≤ z.length),
      ProbOracleComp.runWith (qHandler m)
        (OracleComp.iterate k
          (fun acc =>
            (fun b => acc ++ [b]) <$>
              DeviceProgram.requestBit (.inl .measure) (encUnary (q + acc.length)))
          []) st =
      PMF.pure (z.take k, st) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [OracleComp.iterate_zero, ProbOracleComp.runWith_pure]
    | succ k ih =>
      intro hk
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, ih (by omega), PMF.pure_bind]
      have hlen : (z.take k).length = k := List.length_take_of_le (by omega)
      rw [hlen, ProbOracleComp.runWith_map, runWith_requestBit_measure ⟨q + k, by omega⟩,
        DeviceState.measure_eq_pure_of_branch _ st z[k] (hbranch_bit k (by omega)), pmf_map_pure]
      have htake : z.take k ++ [z[k]] = z.take (k + 1) := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
        simp
      simp [htake]
  rw [measureRange_eq, hloop z.length le_rfl, List.take_length]

end Papers.arxiv_2506_19542
