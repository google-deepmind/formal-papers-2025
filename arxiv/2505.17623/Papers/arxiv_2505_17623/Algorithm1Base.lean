module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Rahimi, Babak H. Khalaj, Mohammad Ali
   Maddah-Ali, "\texttt{Range-Arithmetic}: Verifiable Deep Learning Inference on an Untrusted
   Party", arXiv:2505.17623, https://arxiv.org/abs/2505.17623. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2505_17623.MatMulProtocol
public import Papers.arxiv_2505_17623.RangeProofProtocol
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interactive Algorithm 1 (MatMul + Fixed-Point Rounding): Base Definitions

Formalizes the base specification, generator parameters, composable
`Cslib.Interactive.Reduction`, zero-error completeness, rounding arithmetic bridge, and
transcript-tree structures for Algorithm 1 (`main.tex:406-461`); computable special-soundness
extraction is in `Algorithm1Protocol.lean` and Table 1 complexity bounds are in
`ProtocolComplexity.lean`.
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.BitString Cslib.Interactive Cslib.Probability Cslib.OracleSpec
open scoped ENNReal Cslib

/-! ### Algorithm 1: Concatenated Matrix Multiplication and Fixed-Point Rounding -/

/-- Generators bundle for Algorithm 1 (`main.tex:406-461`), sharing `g_C := rpE.gM ∘ finToClog`
between `polyCommitOpenReduction` on `P_C` and the two aggregated range proofs on
`E + 2^{s-1}` (`s` bits) and `C' + 2^{t+1}` (`t + 2` bits). -/
structure Alg1Params (ℓn ℓm ℓk s t : ℕ) (G : Type) where
  /-- Left generators for `A`. -/
  gA : Fin (2 ^ (ℓn + ℓm)) → G
  /-- Right generators for `A`. -/
  hA : Fin (2 ^ (ℓn + ℓm)) → G
  /-- Left generators for `B`. -/
  gB : Fin (2 ^ (ℓm + ℓk)) → G
  /-- Right generators for `B`. -/
  hB : Fin (2 ^ (ℓm + ℓk)) → G
  /-- Right generators for `C` (`polyCommitOpenReduction`). -/
  hC : Fin (2 ^ (ℓn + ℓk)) → G
  /-- Base generator `u`. -/
  u : G
  /-- Range-proof parameters for `E + 2^{s-1} ∈ [0, 2^s)`. -/
  rpE : RangeProofParams (2 ^ (ℓn + ℓk)) s G
  /-- Range-proof parameters for `C' + 2^{t+1} ∈ [0, 2^{t+2})`. -/
  rpC' : RangeProofParams (2 ^ (ℓn + ℓk)) (t + 2) G
  /-- Consistency between the value commitment generators of `rpE` and `rpC'`. -/
  h_g_eq : rpE.gM = rpC'.gM

/-- Shared generator vector `g_C : Fin (2^(ℓn + ℓk)) → G` derived from `rpE.gM`. -/
@[expose] def Alg1Params.gC {ℓn ℓm ℓk s t : ℕ} {G : Type}
    (prm : Alg1Params ℓn ℓm ℓk s t G) : Fin (2 ^ (ℓn + ℓk)) → G :=
  prm.rpE.gM ∘ finToClog

/-- Unfolding equation for `Alg1Params.gC`. -/
theorem Alg1Params.gC_def {ℓn ℓm ℓk s t : ℕ} {G : Type} (prm : Alg1Params ℓn ℓm ℓk s t G) :
    prm.gC = prm.rpE.gM ∘ finToClog := rfl

/-- Underlying `MatMulSumcheckParams` extracted from `Alg1Params`. -/
@[expose] def Alg1Params.toMatMul {ℓn ℓm ℓk s t : ℕ} {G : Type}
    (prm : Alg1Params ℓn ℓm ℓk s t G) : MatMulSumcheckParams ℓn ℓm ℓk G :=
  ⟨prm.gA, prm.hA, prm.gB, prm.hB, prm.u⟩

/-- Explicit discrete-logarithm relation tuple among the generators of `Alg1Params`. -/
inductive Alg1DLogRelTuple (ℓn ℓm ℓk s t : ℕ) (F : Type) : Type where
  /-- Discrete-log relation among `prm.gC, prm.hC, prm.u` (`polyCommitOpenReduction` on `P_C`). -/
  | pcC : DLogRelTuple (Fin (2 ^ (ℓn + ℓk))) F → Alg1DLogRelTuple ℓn ℓm ℓk s t F
  /-- Discrete-log relation among `prm.toMatMul` (Algorithm 5). -/
  | alg5 : MatMulSumcheckDLogRelTuple ℓn ℓm ℓk F → Alg1DLogRelTuple ℓn ℓm ℓk s t F
  /-- Discrete-log relation among `prm.rpE` (`E + 2^{s-1}` range proof). -/
  | rpE : RangeProofDLogRelTuple (2 ^ (ℓn + ℓk)) s F → Alg1DLogRelTuple ℓn ℓm ℓk s t F
  /-- Discrete-log relation among `prm.rpC'` (`C' + 2^{t+1}` range proof). -/
  | rpC' : RangeProofDLogRelTuple (2 ^ (ℓn + ℓk)) (t + 2) F → Alg1DLogRelTuple ℓn ℓm ℓk s t F

/-- Validity of an `Alg1DLogRelTuple` against `Alg1Params`. -/
@[expose] def Alg1DLogRelTuple.Valid {ℓn ℓm ℓk s t : ℕ} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] (prm : Alg1Params ℓn ℓm ℓk s t G) :
    Alg1DLogRelTuple ℓn ℓm ℓk s t F → Prop
  | .pcC rel => rel.Valid prm.gC prm.hC prm.u
  | .alg5 rel => rel.Valid prm.toMatMul
  | .rpE rel => rel.Valid prm.rpE
  | .rpC' rel => rel.Valid prm.rpC'

/-- Validity characterization for `Alg1DLogRelTuple.rpE`. -/
theorem Alg1DLogRelTuple.valid_rpE_iff {ℓn ℓm ℓk s t : ℕ} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (rel : RangeProofDLogRelTuple (2 ^ (ℓn + ℓk)) s F) :
    (Alg1DLogRelTuple.rpE (ℓm := ℓm) (t := t) rel).Valid prm ↔ rel.Valid prm.rpE := Iff.rfl

/-- Validity characterization for `Alg1DLogRelTuple.rpC'`. -/
theorem Alg1DLogRelTuple.valid_rpC'_iff {ℓn ℓm ℓk s t : ℕ} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (rel : RangeProofDLogRelTuple (2 ^ (ℓn + ℓk)) (t + 2) F) :
    (Alg1DLogRelTuple.rpC' (ℓm := ℓm) (s := s) rel).Valid prm ↔ rel.Valid prm.rpC' := Iff.rfl

/-- Witness for `alg1LayerReduction` and `algorithm1Reduction`: integer matrices `(A, B)`. -/
structure Alg1Wit (ℓn ℓm ℓk : ℕ) where
  /-- Left integer matrix `A`. -/
  aInt : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) ℤ
  /-- Right integer matrix `B`. -/
  bInt : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) ℤ

/-- Output witness of Algorithm 1: `(A_int, B_int, C'_int)`. -/
structure Alg1OutWit (ℓn ℓm ℓk : ℕ) where
  /-- Left integer matrix `A`. -/
  aInt : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) ℤ
  /-- Right integer matrix `B`. -/
  bInt : Matrix (Fin (2 ^ ℓm)) (Fin (2 ^ ℓk)) ℤ
  /-- Rounded product `C'_int = R(A_int * B_int)`. -/
  cPrimeInt : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ

/-- Output statement of Algorithm 1 (`main.tex:420`): `(P_A, P_B, P_C, P_{C'})`. -/
structure Alg1OutStmt (G : Type) where
  /-- Commitment to `A`. -/
  pA : G
  /-- Commitment to `B`. -/
  pB : G
  /-- Commitment to `C = A * B mod p`. -/
  pC : G
  /-- Commitment to `C' = R(A * B)`. -/
  pC' : G

/-- Intermediate statement passed from the matrix-multiplication stage to the rounding stage. -/
structure Alg1MidStmt (G : Type) where
  /-- Commitment to `A`. -/
  pA : G
  /-- Commitment to `B`. -/
  pB : G
  /-- Commitment to `C`. -/
  pC : G

/-- Input relation for `alg1LayerReduction`: `P_A, P_B` commit to `A_int, B_int` and every entry
of `A_int * B_int` is a `(1 + t + s)`-bit fixed-point number. -/
@[expose] def alg1LayerInRel {ℓn ℓm ℓk s t : ℕ} (p : ℕ) {G : Type} [AddCommMonoid G]
    [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G) :
    G × G → Alg1Wit ℓn ℓm ℓk → Prop :=
  fun (P_A, P_B) wit =>
    P_A = matrixCommit prm.gA (matrixIntCast p wit.aInt) ∧
    P_B = matrixCommit prm.gB (matrixIntCast p wit.bInt) ∧
    ∀ i j, IsFixedPoint t s ((wit.aInt * wit.bInt) i j)

/-- Output relation for Algorithm 1: `(P_A, P_B, P_C, P_C')` commit to
`(A_int, B_int, A_int * B_int, C'_int)` with `C'_int = matrixRoundOp s (A_int * B_int)` and
`-2^(t+1) ≤ C'_int i j < 2^(t+1)`. -/
@[expose] def alg1OutRel {ℓn ℓm ℓk s t : ℕ} (p : ℕ) {G : Type} [AddCommMonoid G]
    [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G) :
    Alg1OutStmt G → Alg1OutWit ℓn ℓm ℓk → Prop :=
  fun out wit =>
    out.pA = matrixCommit prm.gA (matrixIntCast p wit.aInt) ∧
    out.pB = matrixCommit prm.gB (matrixIntCast p wit.bInt) ∧
    out.pC = matrixCommit prm.gC (matrixIntCast p (wit.aInt * wit.bInt)) ∧
    out.pC' = matrixCommit prm.gC (matrixIntCast p wit.cPrimeInt) ∧
    wit.cPrimeInt = matrixRoundOp s (wit.aInt * wit.bInt) ∧
    ∀ i j, -(2 : ℤ) ^ (t + 1) ≤ wit.cPrimeInt i j ∧ wit.cPrimeInt i j < (2 : ℤ) ^ (t + 1)

/-- Protocol specification of Algorithm 1's matrix-multiplication stage (`main.tex:422-438`). -/
@[reducible, expose] def alg1MatMulStageSpec (ℓn ℓm ℓk p : ℕ) (G : Type) : Spec :=
  ((([.prover G (OracleInterface.full G),
        .verifier ((Fin ℓn → ZMod p) × (Fin ℓk → ZMod p))] ++
      matMulSumcheckSpec ℓn ℓm ℓk (ZMod p) G) ++ ([] ++ polyCommitSpec (ZMod p) G (ℓn + ℓk))) ++ [])

/-- Protocol specification of Algorithm 1's rounding stage (`main.tex:441-456`). -/
@[reducible, expose] def alg1RoundStageSpec (ℓn ℓk s t p : ℕ) (G : Type) : Spec :=
  ((([.prover G (OracleInterface.full G)] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s) ++
    ([] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2))) ++ [])

/-- Protocol specification of `alg1LayerReduction` (Steps 2–12 of Algorithm 1). -/
@[reducible, expose] def alg1LayerSpec (ℓn ℓm ℓk s t p : ℕ) (G : Type) : Spec :=
  alg1MatMulStageSpec ℓn ℓm ℓk p G ++ alg1RoundStageSpec ℓn ℓk s t p G

/-- Full protocol specification of Algorithm 1 (`main.tex:412-459`). -/
@[reducible, expose] def algorithm1Spec (ℓn ℓm ℓk s t p : ℕ) (G : Type) : Spec :=
  [.prover (G × G) (OracleInterface.full (G × G))] ++ alg1LayerSpec ℓn ℓm ℓk s t p G

/-- Prover commits to `P_C` and verifier samples random sum-check challenges `(r₁, r₂)`. -/
@[expose] noncomputable def alg1CommitCSample {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      [.prover G (OracleInterface.full G), .verifier ((Fin ℓn → ZMod p) × (Fin ℓk → ZMod p))]
      (G × G) (Alg1Wit ℓn ℓm ℓk) (Alg1MidStmt G × MatMulSumcheckStmt ℓn ℓm ℓk (ZMod p) G)
      (Alg1Wit ℓn ℓm ℓk × MatMulSumcheckWit ℓn ℓm ℓk (ZMod p)) where
  prover st wit :=
    let A_p := matrixIntCast p wit.aInt; let B_p := matrixIntCast p wit.bInt
    let C_p := A_p * B_p; let P_C := matrixCommit prm.gC C_p
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty _ from
      pure (P_C, fun (r₁, r₂) =>
        pure ((⟨st.1, st.2, P_C⟩, ⟨st.1, st.2, r₁, r₂⟩), (wit, ⟨A_p, B_p⟩))))
  verifier :=
    { samplers := (Cslib.ProbComp.uniform ((Fin ℓn → ZMod p) × (Fin ℓk → ZMod p)), ())
      decide := fun st r => do
        let P_C : G ← Cslib.OracleComp.query
          (spec := Cslib.OracleSpec.empty ⊕ₒ Spec.msgSpec
            [.prover G (OracleInterface.full G),
              .verifier ((Fin ℓn → ZMod p) × (Fin ℓk → ZMod p))])
          (.inr (.inl ()))
        return some (⟨st.1, st.2, P_C⟩, ⟨st.1, st.2, r.1.1, r.1.2⟩) }

/-- Matrix-multiplication stage of Algorithm 1: commits `P_C`, runs Algorithm 5 and opens `P_C`. -/
@[expose] noncomputable def alg1MatMulStage {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (alg1MatMulStageSpec ℓn ℓm ℓk p G)
      (G × G) (Alg1Wit ℓn ℓm ℓk) (Alg1MidStmt G) (Alg1Wit ℓn ℓm ℓk) :=
  (((alg1CommitCSample p prm).append
    (Reduction.frame (Ctx := Alg1MidStmt G) (WCtx := Alg1Wit ℓn ℓm ℓk)
      (matMulDualSumcheckReduction prm.toMatMul))).append
    ((pureCheckReduction
      (fun (x : Alg1MidStmt G × MatMulSumcheckOut ℓn ℓm ℓk (ZMod p) G) =>
        (x, (⟨x.1.pC, matrixPoint x.2.r₁ x.2.r₂⟩ : PolyCommitStmt (ℓn + ℓk) (ZMod p) G)))
      (fun (w : Alg1Wit ℓn ℓm ℓk × MatMulSumcheckWit ℓn ℓm ℓk (ZMod p)) =>
        (w.1, matrixVecFunc (matrixIntCast p (w.1.aInt * w.1.bInt))))
      (fun _ => true)).append
      (Reduction.frame (Ctx := Alg1MidStmt G × MatMulSumcheckOut ℓn ℓm ℓk (ZMod p) G)
        (WCtx := Alg1Wit ℓn ℓm ℓk)
        (polyCommitOpenReduction (matrixBoolEquiv ℓn ℓk) prm.gC prm.hC prm.u)))).append
    (pureCheckReduction
      (fun (x : (Alg1MidStmt G × MatMulSumcheckOut ℓn ℓm ℓk (ZMod p) G) ×
          (PolyCommitOut (ℓn + ℓk) (ZMod p) G × Unit)) => x.1.1)
      (fun (w : Alg1Wit ℓn ℓm ℓk × (((Fin (ℓn + ℓk) → Bool) → ZMod p) × Unit)) => w.1)
      (fun (x : (Alg1MidStmt G × MatMulSumcheckOut ℓn ℓm ℓk (ZMod p) G) ×
          (PolyCommitOut (ℓn + ℓk) (ZMod p) G × Unit)) => decide (x.1.2.w = x.2.1.val)))

/-- Prover sends `P_{C'}` and verifier derives shifted commitments `P_{C'_sh}, P_{E_sh}`. -/
@[expose] noncomputable def alg1RoundSend {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty [.prover G (OracleInterface.full G)]
      (Alg1MidStmt G) (Alg1Wit ℓn ℓm ℓk) ((Alg1OutStmt G × G) × G)
      ((Alg1OutWit ℓn ℓm ℓk × (Fin (2 ^ (ℓn + ℓk)) → ℕ)) × (Fin (2 ^ (ℓn + ℓk)) → ℕ)) where
  prover mid wit :=
    let prod := wit.aInt * wit.bInt; let C'_int := matrixRoundOp s prod
    let E_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ := Matrix.of fun i j => roundErr s (prod i j)
    let P_C' := matrixCommit prm.gC (matrixIntCast p C'_int)
    let valsE : Fin (2 ^ (ℓn + ℓk)) → ℕ :=
      fun j => (matrixFlatFun E_int j + (2 : ℤ) ^ (s - 1)).toNat
    let valsC' : Fin (2 ^ (ℓn + ℓk)) → ℕ :=
      fun j => (matrixFlatFun C'_int j + (2 : ℤ) ^ (t + 1)).toNat
    let P_E_sh := mid.pC - ((2 : ZMod p) ^ s) • P_C' +
      vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (s - 1))
    let P_C'_sh := P_C' + vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (t + 1))
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty _ from
      pure (P_C', (((⟨mid.pA, mid.pB, mid.pC, P_C'⟩, P_C'_sh), P_E_sh),
        ((⟨wit.aInt, wit.bInt, C'_int⟩, valsC'), valsE))))
  verifier :=
    { samplers := ()
      decide := fun mid _ => do
        let P_C' : G ← Cslib.OracleComp.query
          (spec := Cslib.OracleSpec.empty ⊕ₒ Spec.msgSpec [.prover G (OracleInterface.full G)])
          (.inr (.inl ()))
        let P_E_sh := mid.pC - ((2 : ZMod p) ^ s) • P_C' +
          vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (s - 1))
        let P_C'_sh := P_C' + vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (t + 1))
        return some ((⟨mid.pA, mid.pB, mid.pC, P_C'⟩, P_C'_sh), P_E_sh) }

/-- Fixed-point rounding stage of Algorithm 1: sends `P_{C'}` and runs two range proofs. -/
@[expose] noncomputable def alg1RoundStage {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (alg1RoundStageSpec ℓn ℓk s t p G)
      (Alg1MidStmt G) (Alg1Wit ℓn ℓm ℓk) (Alg1OutStmt G) (Alg1OutWit ℓn ℓm ℓk) :=
  (((alg1RoundSend p prm).append
    (Reduction.frame
      (Ctx := Alg1OutStmt G × G)
      (WCtx := Alg1OutWit ℓn ℓm ℓk × (Fin (2 ^ (ℓn + ℓk)) → ℕ))
      (rangeProofReduction (F := ZMod p) (G := G) prm.rpE))).append
    ((pureCheckReduction
      (fun (x : (Alg1OutStmt G × G) × Unit) => x.1)
      (fun (w : (Alg1OutWit ℓn ℓm ℓk × (Fin (2 ^ (ℓn + ℓk)) → ℕ)) × Unit) => w.1)
      (fun _ => true)).append
      (Reduction.frame
        (Ctx := Alg1OutStmt G) (WCtx := Alg1OutWit ℓn ℓm ℓk)
        (rangeProofReduction (F := ZMod p) (G := G) prm.rpC')))).append
    (pureCheckReduction
      (fun (x : Alg1OutStmt G × Unit) => x.1)
      (fun (w : Alg1OutWit ℓn ℓm ℓk × Unit) => w.1)
      (fun _ => true))

/-- Composable **Algorithm 1 layer reduction** (`main.tex:422-457`) mapping input commitments
`(P_A, P_B)` to `Alg1OutStmt := ⟨P_A, P_B, P_C, P_{C'}⟩`. Used both by `algorithm1Reduction` and
by multi-layer `FixedPointNetwork` verification (Section 3.3). -/
@[expose] noncomputable def alg1LayerReduction {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (alg1LayerSpec ℓn ℓm ℓk s t p G)
      (G × G) (Alg1Wit ℓn ℓm ℓk)
      (Alg1OutStmt G) (Alg1OutWit ℓn ℓm ℓk) :=
  (alg1MatMulStage p prm).append (alg1RoundStage p prm)

/-- Initial commitment round of Algorithm 1 where the prover sends `(P_A, P_B)`. -/
@[expose] noncomputable def alg1InitSend {ℓn ℓm ℓk s t : ℕ} (p : ℕ)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      [.prover (G × G) (OracleInterface.full (G × G))]
      Unit (Alg1Wit ℓn ℓm ℓk) (G × G) (Alg1Wit ℓn ℓm ℓk) where
  prover _ wit :=
    let P_A := matrixCommit prm.gA (matrixIntCast p wit.aInt)
    let P_B := matrixCommit prm.gB (matrixIntCast p wit.bInt)
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty _ from
      pure ((P_A, P_B), (P_A, P_B), wit))
  verifier :=
    { samplers := ()
      decide := fun _ _ => do
        let P_AB ← Cslib.OracleComp.query
          (spec := Cslib.OracleSpec.empty ⊕ₒ
            Spec.msgSpec [.prover (G × G) (OracleInterface.full (G × G))])
          (.inr (.inl ()))
        return some P_AB }

/-- Full **Algorithm 1 (`main.tex:412-459`)**: prover commits `(P_A, P_B)`
and runs `alg1LayerReduction`. -/
@[expose] noncomputable def algorithm1Reduction {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (algorithm1Spec ℓn ℓm ℓk s t p G)
      Unit (Alg1Wit ℓn ℓm ℓk)
      (Alg1OutStmt G) (Alg1OutWit ℓn ℓm ℓk) :=
  (alg1InitSend p prm).append (alg1LayerReduction p prm)

/-- Fixed-witness completeness of `alg1MatMulStage` (`main.tex:422-438`). -/
theorem alg1MatMulStage_complete {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (wit₀ : Alg1Wit ℓn ℓm ℓk) :
    (alg1MatMulStage p prm).Complete World.plain
      (fun s w => alg1LayerInRel p prm s w ∧ w = wit₀)
      (fun mid wit => alg1LayerInRel p prm (mid.pA, mid.pB) wit ∧ wit = wit₀ ∧
        mid.pC = matrixCommit prm.gC (matrixIntCast p (wit.aInt * wit.bInt))) 0 := by
  intro st wit ⟨hrel₀, hwit₀⟩
  rw [hwit₀] at hrel₀ ⊢
  let mmWit₀ : MatMulSumcheckWit ℓn ℓm ℓk (ZMod p) :=
    ⟨matrixIntCast p wit₀.aInt, matrixIntCast p wit₀.bInt⟩
  let relMid : Alg1MidStmt G → Alg1Wit ℓn ℓm ℓk → Prop := fun mid wit =>
    alg1LayerInRel p prm (mid.pA, mid.pB) wit ∧ wit = wit₀ ∧
    mid.pC = matrixCommit prm.gC (matrixIntCast p (wit.aInt * wit.bInt))
  have h1 : (alg1CommitCSample p prm).Complete World.plain
      (fun s w => alg1LayerInRel p prm s w ∧ w = wit₀)
      (fun (mid, mmSt) (wit, mmWit) => relMid mid wit ∧
        (matMulSumcheckInRel prm.toMatMul mmSt mmWit ∧ mmWit = mmWit₀)) 0 := by
    intro s w ⟨hrel, hw⟩; subst hw
    rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    simp only [alg1CommitCSample, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
      _root_.PMF.pure_bind, _root_.PMF.bind_bind, PMF.toOuterMeasure_bind_apply,
      Verifier.outputOn, Spec.Transcript.challenges, Execution.result]
    refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun _ => le_of_eq <|
      (PMF.toOuterMeasure_pure_apply _ _).trans <|
        ite_eq_right fun h => h ⟨rfl, ⟨hrel, rfl, by rw [matrixIntCast_mul]⟩,
          ⟨hrel.1, hrel.2.1⟩, rfl⟩
  have h2 := Reduction.Complete.frame relMid (matMulDualSumcheck_complete_fixed prm.toMatMul mmWit₀)
  have hchkC :
      (pureCheckReduction
        (fun (x : Alg1MidStmt G × MatMulSumcheckOut ℓn ℓm ℓk (ZMod p) G) =>
          (x, (⟨x.1.pC, matrixPoint x.2.r₁ x.2.r₂⟩ : PolyCommitStmt (ℓn + ℓk) (ZMod p) G)))
        (fun (w : Alg1Wit ℓn ℓm ℓk × MatMulSumcheckWit ℓn ℓm ℓk (ZMod p)) =>
          (w.1, matrixVecFunc (matrixIntCast p (w.1.aInt * w.1.bInt))))
        (fun _ => true)).Complete World.plain
        (fun (mid, mmOut) (wit, mmWit) =>
          relMid mid wit ∧ (matMulSumcheckOutRel prm.toMatMul mmOut mmWit ∧ mmWit = mmWit₀))
        (fun ((mid, mmOut), pcSt) (wit, fC) =>
          (relMid mid wit ∧ mmOut.w = MvPolynomial.eval (Sum.elim mmOut.r₁ mmOut.r₂)
            (matrixMLE (matrixIntCast p (wit₀.aInt * wit₀.bInt)))) ∧
          (fC = matrixVecFunc (matrixIntCast p (wit₀.aInt * wit₀.bInt)) ∧
            ((mid, mmOut), pcSt).2.z = matrixPoint mmOut.r₁ mmOut.r₂ ∧
            polyCommitInRel (matrixBoolEquiv ℓn ℓk) prm.gC pcSt fC)) 0 := by
    refine pureCheckReduction_complete fun ⟨mid, mmOut⟩ ⟨wit, mmWit⟩ ⟨hrelMid, hmm, hmmw⟩ => ?_
    subst hmmw
    have hw_eq := hrelMid.2.1
    subst hw_eq
    refine ⟨rfl, ⟨hrelMid, ?_⟩, rfl, rfl, ?_⟩
    · rw [hmm.2.2, matrixIntCast_mul]
      exact (matrixMul_random_eval_complete mmWit₀.A mmWit₀.B (mmWit₀.A * mmWit₀.B) rfl
        mmOut.r₁ mmOut.r₂).symm
    · rw [polyCommitInRel_iff, matrixVecFunc_comp_symm]; exact hrelMid.2.2
  have hpcC := polyCommitOpenReduction_frame_complete (matrixBoolEquiv ℓn ℓk) prm.gC prm.hC prm.u
    (fun (x : Alg1MidStmt G × MatMulSumcheckOut ℓn ℓm ℓk (ZMod p) G) (wit : Alg1Wit ℓn ℓm ℓk) =>
      relMid x.1 wit ∧ x.2.w = MvPolynomial.eval (Sum.elim x.2.r₁ x.2.r₂)
        (matrixMLE (matrixIntCast p (wit₀.aInt * wit₀.bInt))))
    (fun _ => matrixVecFunc (matrixIntCast p (wit₀.aInt * wit₀.bInt)))
    (fun x => matrixPoint x.2.r₁ x.2.r₂)
  have hchkEq :
      (pureCheckReduction
        (fun (x : (Alg1MidStmt G × MatMulSumcheckOut ℓn ℓm ℓk (ZMod p) G) ×
            (PolyCommitOut (ℓn + ℓk) (ZMod p) G × Unit)) => x.1.1)
        (fun (w : Alg1Wit ℓn ℓm ℓk × (((Fin (ℓn + ℓk) → Bool) → ZMod p) × Unit)) => w.1)
        (fun (x : (Alg1MidStmt G × MatMulSumcheckOut ℓn ℓm ℓk (ZMod p) G) ×
            (PolyCommitOut (ℓn + ℓk) (ZMod p) G × Unit)) => decide (x.1.2.w = x.2.1.val))).Complete
        World.plain
        (fun ((mid, mmOut), outC) (wit, fC) =>
          (relMid mid wit ∧ mmOut.w = MvPolynomial.eval (Sum.elim mmOut.r₁ mmOut.r₂)
            (matrixMLE (matrixIntCast p (wit₀.aInt * wit₀.bInt)))) ∧
          (fC.1 = matrixVecFunc (matrixIntCast p (wit₀.aInt * wit₀.bInt)) ∧
            outC.1.z = matrixPoint mmOut.r₁ mmOut.r₂ ∧
            polyCommitOutRel (matrixBoolEquiv ℓn ℓk) prm.gC outC.1 fC.1))
        (fun mid wit => alg1LayerInRel p prm (mid.pA, mid.pB) wit ∧ wit = wit₀ ∧
          mid.pC = matrixCommit prm.gC (matrixIntCast p (wit.aInt * wit.bInt))) 0 := by
    refine pureCheckReduction_complete fun ⟨⟨mid, mmOut⟩, ⟨outC, _⟩⟩ ⟨wit, ⟨fC, _⟩⟩
        ⟨⟨hrm, hw⟩, ⟨hfC, hzC, _, hvalC⟩⟩ => ?_
    dsimp only at hfC hzC hvalC; rw [hfC, hzC, eval_mle_matrixVecFunc] at hvalC
    exact ⟨by simp [hw, hvalC], hrm.1, hrm.2.1, hrm.2.2⟩
  have hall := (((h1.append h2).append (hchkC.append hpcC)).append hchkEq)
  dsimp only [alg1MatMulStage]; simp only [zero_add] at hall; exact hall st wit₀ ⟨hrel₀, rfl⟩

private theorem alg1RoundStage_complete {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hs : 1 ≤ s) {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (wit₀ : Alg1Wit ℓn ℓm ℓk) :
    (alg1RoundStage p prm).Complete World.plain
      (fun mid wit => alg1LayerInRel p prm (mid.pA, mid.pB) wit ∧ wit = wit₀ ∧
        mid.pC = matrixCommit prm.gC (matrixIntCast p (wit.aInt * wit.bInt)))
      (fun out w => alg1OutRel p prm out w ∧ w.aInt = wit₀.aInt ∧ w.bInt = wit₀.bInt) 0 := by
  let relOutCtx : Alg1OutStmt G → Alg1OutWit ℓn ℓm ℓk → Prop := fun out w =>
    alg1OutRel p prm out w ∧ w.aInt = wit₀.aInt ∧ w.bInt = wit₀.bInt
  have h1 : (alg1RoundSend p prm).Complete World.plain
      (fun mid wit => alg1LayerInRel p prm (mid.pA, mid.pB) wit ∧ wit = wit₀ ∧
        mid.pC = matrixCommit prm.gC (matrixIntCast p (wit.aInt * wit.bInt)))
      (fun ((out, P_C'_sh), P_E_sh) ((wit, valsC'), valsE) =>
        (relOutCtx out wit ∧
          rangeProofInRel (n := t + 2) (F := ZMod p) prm.rpC'.gM P_C'_sh valsC') ∧
        rangeProofInRel (n := s) (F := ZMod p) prm.rpE.gM P_E_sh valsE) 0 := by
    intro mid wit ⟨hrel, hwit, hPC⟩; rw [hwit] at hrel hPC ⊢
    rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    simp only [alg1RoundSend, runStrategy, plainLaw_bind, plainLaw_pure, _root_.PMF.pure_bind,
      Verifier.outputOn, Spec.Transcript.challenges]
    refine le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ?_))
    set prod := wit₀.aInt * wit₀.bInt; set C'_int := matrixRoundOp s prod
    set E_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ := Matrix.of fun i j => roundErr s (prod i j)
    have hC'_bnds : ∀ i j, -(2 : ℤ) ^ (t + 1) ≤ C'_int i j ∧ C'_int i j < (2 : ℤ) ^ (t + 1) :=
      fun i j => roundOp_bounds_of_isFixedPoint hs (hrel.2.2 i j)
    have hE_flat : ∀ j, 0 ≤ matrixFlatFun E_int j + (2 : ℤ) ^ (s - 1) ∧
        matrixFlatFun E_int j + (2 : ℤ) ^ (s - 1) < (2 : ℤ) ^ s := fun j => by
      rw [matrixFlatFun_apply]; dsimp only [E_int]; rw [Matrix.of_apply]
      have hb := roundErr_bounds hs (prod
        (bitsToFin ℓn ((matrixSumBoolEquiv ℓn ℓk).symm j ∘ Sum.inl))
        (bitsToFin ℓk ((matrixSumBoolEquiv ℓn ℓk).symm j ∘ Sum.inr)))
      have hpow : (2 : ℤ) ^ (s - 1 + 1) = (2 : ℤ) ^ s := by congr 1; omega
      rw [← hpow]; exact (range_shift_iff (s - 1) _).mp hb
    refine ⟨rfl, ⟨⟨⟨hrel.1, hrel.2.1, hPC, rfl, rfl, hC'_bnds⟩, rfl, rfl⟩, ?_, ?_⟩, ?_, ?_⟩
    · have hflat : (fun j => (((matrixFlatFun C'_int j + (2 : ℤ) ^ (t + 1)).toNat : ℕ) :
          ZMod p)) = fun j =>
            matrixFlatFun (matrixIntCast p C'_int) j + (2 : ZMod p) ^ (t + 1) := funext fun j => by
        have hlo := (range_shift_iff (t + 1) (matrixFlatFun C'_int j)).mp (hC'_bnds _ _)
        rw [← Int.cast_natCast (R := ZMod p), Int.toNat_of_nonneg hlo.1]; push_cast; rfl
      dsimp only [Execution.result]; rw [hflat]; dsimp only [Alg1Params.gC]
      rw [matrixCommit_def, ← prm.h_g_eq, vectorCommit_add]
    · intro j
      have hsh := (range_shift_iff (t + 1) (matrixFlatFun C'_int j)).mp (hC'_bnds _ _)
      have hcast : ((matrixFlatFun C'_int j + (2 : ℤ) ^ (t + 1)).toNat : ℤ) <
          (2 : ℤ) ^ (t + 2) := by rw [Int.toNat_of_nonneg hsh.1]; exact hsh.2
      exact_mod_cast hcast
    · have hflat : (fun j => (((matrixFlatFun E_int j + (2 : ℤ) ^ (s - 1)).toNat : ℕ) :
          ZMod p)) = fun j => matrixFlatFun (matrixIntCast p prod) j -
            (2 : ZMod p) ^ s * matrixFlatFun (matrixIntCast p C'_int) j +
            (2 : ZMod p) ^ (s - 1) := funext fun j => by
        rw [← Int.cast_natCast (R := ZMod p), Int.toNat_of_nonneg (hE_flat j).1]
        have hE_eq : matrixFlatFun E_int j =
            matrixFlatFun prod j - (2 : ℤ) ^ s * matrixFlatFun C'_int j := by
          rw [matrixFlatFun_apply, matrixFlatFun_apply, matrixFlatFun_apply]
          dsimp only [E_int, C'_int, Matrix.of_apply]; rw [matrixRoundOp_entry]
          linarith [roundOp_decomp s (prod
            (bitsToFin ℓn ((matrixSumBoolEquiv ℓn ℓk).symm j ∘ Sum.inl))
            (bitsToFin ℓk ((matrixSumBoolEquiv ℓn ℓk).symm j ∘ Sum.inr)))]
        rw [hE_eq]; simp only [matrixFlatFun_intCast]; push_cast; ring
      dsimp only [Execution.result]; rw [hflat, hPC]; dsimp only [Alg1Params.gC]
      rw [matrixCommit_def, matrixCommit_def, vectorCommit_add, vectorCommit_sub, vectorCommit_smul]
    · intro j
      have hcast : ((matrixFlatFun E_int j + (2 : ℤ) ^ (s - 1)).toNat : ℤ) < (2 : ℤ) ^ s := by
        rw [Int.toNat_of_nonneg (hE_flat j).1]; exact (hE_flat j).2
      exact_mod_cast hcast
  have h2 := Reduction.Complete.frame
    (fun (x : Alg1OutStmt G × G) (w : Alg1OutWit ℓn ℓm ℓk × (Fin (2 ^ (ℓn + ℓk)) → ℕ)) =>
      relOutCtx x.1 w.1 ∧ rangeProofInRel (n := t + 2) (F := ZMod p) prm.rpC'.gM x.2 w.2)
    (rangeProofReduction_complete (F := ZMod p) (G := G) prm.rpE)
  have hchkMid : (pureCheckReduction (S₁ := (Alg1OutStmt G × G) × Unit)
      (W₁ := (Alg1OutWit ℓn ℓm ℓk × (Fin (2 ^ (ℓn + ℓk)) → ℕ)) × Unit)
      (fun x => x.1) (fun w => w.1) (fun _ => true)).Complete World.plain
      (fun (x, _) (w, _) => (relOutCtx x.1 w.1 ∧
        rangeProofInRel (n := t + 2) (F := ZMod p) prm.rpC'.gM x.2 w.2) ∧ True)
      (fun x w => relOutCtx x.1 w.1 ∧
        rangeProofInRel (n := t + 2) (F := ZMod p) prm.rpC'.gM x.2 w.2) 0 :=
    pureCheckReduction_complete fun _ _ h => ⟨rfl, h.1⟩
  have h3 := Reduction.Complete.frame relOutCtx
    (rangeProofReduction_complete (F := ZMod p) (G := G) prm.rpC')
  have hchkEnd : (pureCheckReduction (S₁ := Alg1OutStmt G × Unit) (W₁ := Alg1OutWit ℓn ℓm ℓk × Unit)
      (fun x => x.1) (fun w => w.1) (fun _ => true)).Complete World.plain
      (fun (out, _) (wit, _) => relOutCtx out wit ∧ True) relOutCtx 0 :=
    pureCheckReduction_complete fun _ _ h => ⟨rfl, h.1⟩
  have hall := ((h1.append h2).append (hchkMid.append h3)).append hchkEnd
  dsimp only [alg1RoundStage]; simpa only [zero_add] using hall

/-- Fixed-witness completeness of `alg1LayerReduction` (`main.tex:422-457`), preserving
`wit.aInt` and `wit.bInt`. -/
theorem alg1LayerReduction_complete_fixed {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hs : 1 ≤ s) {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (wit₀ : Alg1Wit ℓn ℓm ℓk) :
    (alg1LayerReduction p prm).Complete World.plain
      (fun s w => alg1LayerInRel p prm s w ∧ w = wit₀)
      (fun out w => alg1OutRel p prm out w ∧ w.aInt = wit₀.aInt ∧ w.bInt = wit₀.bInt) 0 := by
  have h := (alg1MatMulStage_complete p prm wit₀).append (alg1RoundStage_complete p hs prm wit₀)
  dsimp only [alg1LayerReduction]; simpa only [zero_add] using h

/-- **Completeness of `alg1LayerReduction` (`main.tex:422-457`)**: honest execution succeeds with
`0` error and establishes `alg1OutRel`. -/
theorem alg1LayerReduction_complete {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hs : 1 ≤ s) {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) :
    (alg1LayerReduction p prm).Complete World.plain
      (alg1LayerInRel p prm) (alg1OutRel p prm) 0 := by
  intro st wit hrel
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_)
    (alg1LayerReduction_complete_fixed p hs prm wit st wit ⟨hrel, rfl⟩)
  simp only [Set.mem_ofPred_eq] at hr ⊢; exact fun ⟨h1, h2⟩ => hr ⟨h1, h2.1⟩

/-- Definitional unfolding of `alg1RoundStage`. -/
theorem alg1RoundStage_def {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G) :
    alg1RoundStage p prm =
      (((alg1RoundSend p prm).append
        (Reduction.frame
          (Ctx := Alg1OutStmt G × G)
          (WCtx := Alg1OutWit ℓn ℓm ℓk × (Fin (2 ^ (ℓn + ℓk)) → ℕ))
          (rangeProofReduction (F := ZMod p) (G := G) prm.rpE))).append
        ((pureCheckReduction
          (fun (x : (Alg1OutStmt G × G) × Unit) => x.1)
          (fun (w : (Alg1OutWit ℓn ℓm ℓk × (Fin (2 ^ (ℓn + ℓk)) → ℕ)) × Unit) => w.1)
          (fun _ => true)).append
          (Reduction.frame
            (Ctx := Alg1OutStmt G) (WCtx := Alg1OutWit ℓn ℓm ℓk)
            (rangeProofReduction (F := ZMod p) (G := G) prm.rpC')))).append
        (pureCheckReduction
          (fun (x : Alg1OutStmt G × Unit) => x.1)
          (fun (w : Alg1OutWit ℓn ℓm ℓk × Unit) => w.1)
          (fun _ => true)) := rfl

/-- Definitional unfolding of `alg1LayerReduction`. -/
theorem alg1LayerReduction_def {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G) :
    alg1LayerReduction p prm = (alg1MatMulStage p prm).append (alg1RoundStage p prm) := rfl

/-- Witness-preserving completeness of `alg1InitSend`. -/
theorem alg1InitSend_complete_fixed {ℓn ℓm ℓk s t : ℕ} (p : ℕ)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (wit₀ : Alg1Wit ℓn ℓm ℓk) :
    (alg1InitSend p prm).Complete World.plain
      (fun _ wit => (∀ i j, IsFixedPoint t s ((wit.aInt * wit.bInt) i j)) ∧ wit = wit₀)
      (fun st wit => alg1LayerInRel p prm st wit ∧ wit = wit₀) 0 := by
  intro _ wit ⟨hfp, rfl⟩
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [alg1InitSend, runStrategy, plainLaw_bind, plainLaw_pure, _root_.PMF.pure_bind,
    Verifier.outputOn, Spec.Transcript.challenges]
  exact le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans
    (ite_eq_right fun h => h ⟨rfl, ⟨rfl, rfl, hfp⟩, rfl⟩))

/-- **Completeness of `algorithm1Reduction` (`main.tex:412-459`)**: honest execution succeeds
with `0` error whenever every entry of `A_int * B_int` is fixed-point bounded. -/
theorem algorithm1Reduction_complete {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hs : 1 ≤ s) {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) :
    (algorithm1Reduction p prm).Complete World.plain
      (fun _ wit => ∀ i j, IsFixedPoint t s ((wit.aInt * wit.bInt) i j))
      (alg1OutRel p prm) 0 := by
  have h1 : (alg1InitSend p prm).Complete World.plain
      (fun _ wit => ∀ i j, IsFixedPoint t s ((wit.aInt * wit.bInt) i j))
      (alg1LayerInRel p prm) 0 := by
    intro st wit hfp
    refine le_trans (MeasureTheory.measure_mono fun r hr => ?_)
      (alg1InitSend_complete_fixed p prm wit st wit ⟨hfp, rfl⟩)
    simp only [Set.mem_ofPred_eq] at hr ⊢
    exact fun ⟨h1, h2⟩ => hr ⟨h1, h2.1⟩
  have h := h1.append (alg1LayerReduction_complete p hs prm)
  dsimp only [algorithm1Reduction]; simpa only [zero_add] using h

/-- Output commitment `P_{C'}` extracted from an `alg1LayerSpec` transcript. -/
@[expose] def alg1LayerOutCommit {ℓn ℓm ℓk s t : ℕ} (p : ℕ) {G : Type}
    (τ : Spec.Transcript (alg1LayerSpec ℓn ℓm ℓk s t p G)) : G :=
  let sp := Spec.Transcript.split (alg1MatMulStageSpec ℓn ℓm ℓk p G)
    (alg1RoundStageSpec ℓn ℓk s t p G) τ
  let sRpE := rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s
  let sRpC' := [] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2)
  let spR12 := Spec.Transcript.split
    (([.prover G (OracleInterface.full G)] ++ sRpE) ++ sRpC') [] sp.2
  let spR1 := Spec.Transcript.split ([.prover G (OracleInterface.full G)] ++ sRpE) sRpC' spR12.1
  (Spec.Transcript.split [.prover G (OracleInterface.full G)] sRpE spR1.1).1.1

/-- Generator-span condition for a single `alg1LayerSpec` transcript: both prover-sent
commitments `P_C` and `P_{C'}` lie in `span(prm.gC)`. Verbatim Algorithm 1 does not enforce this
condition (see `alg1_zero_dlog_forgery_prob1` in `ProtocolRefutations.lean`). -/
@[expose] def Alg1LayerInGSpan {ℓn ℓm ℓk s t : ℕ} (p : ℕ) {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (τ : Spec.Transcript (alg1LayerSpec ℓn ℓm ℓk s t p G)) : Prop :=
  let sp := Spec.Transcript.split (alg1MatMulStageSpec ℓn ℓm ℓk p G)
    (alg1RoundStageSpec ℓn ℓk s t p G) τ
  let sInit : Spec := [.prover G (OracleInterface.full G),
    .verifier ((Fin ℓn → ZMod p) × (Fin ℓk → ZMod p))]
  let sAlg5 := matMulSumcheckSpec ℓn ℓm ℓk (ZMod p) G
  let sPcC := [] ++ polyCommitSpec (ZMod p) G (ℓn + ℓk)
  let spM12 := Spec.Transcript.split ((sInit ++ sAlg5) ++ sPcC) [] sp.1
  let spM1 := Spec.Transcript.split (sInit ++ sAlg5) sPcC spM12.1
  let spM0 := Spec.Transcript.split sInit sAlg5 spM1.1
  let P_C : G := spM0.1.1
  let P_C' : G := alg1LayerOutCommit p τ
  (∃ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p), P_C = matrixCommit prm.gC C₀) ∧
  (∃ c' : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_C' = vectorCommit prm.gC c')

/-- Cryptographic cheating event for `alg1LayerReduction` relative to committed integer matrices
`(A_int, B_int)`: covers cheating in Algorithm 5, Algorithm 2 (`P_C` for `P_C ∈ span(gC)`), or
Algorithm 6 (`rpE` or `rpC'` for `P_{C'} ∈ span(gC)`). Commitments outside `span(prm.gC)` do
not satisfy this predicate. -/
@[expose] def Alg1LayerCryptoCheats {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (P_A P_B : G) (wit : Alg1Wit ℓn ℓm ℓk)
    (τ : Spec.Transcript (alg1LayerSpec ℓn ℓm ℓk s t p G)) : Prop :=
  let sp := Spec.Transcript.split (alg1MatMulStageSpec ℓn ℓm ℓk p G)
    (alg1RoundStageSpec ℓn ℓk s t p G) τ
  let sInit : Spec := [.prover G (OracleInterface.full G),
    .verifier ((Fin ℓn → ZMod p) × (Fin ℓk → ZMod p))]
  let sAlg5 := matMulSumcheckSpec ℓn ℓm ℓk (ZMod p) G
  let sPcC := [] ++ polyCommitSpec (ZMod p) G (ℓn + ℓk)
  let spM12 := Spec.Transcript.split ((sInit ++ sAlg5) ++ sPcC) [] sp.1
  let spM1 := Spec.Transcript.split (sInit ++ sAlg5) sPcC spM12.1
  let spM0 := Spec.Transcript.split sInit sAlg5 spM1.1
  let P_C : G := spM0.1.1
  let r₁ : Fin ℓn → ZMod p := spM0.1.2.1.1
  let r₂ : Fin ℓk → ZMod p := spM0.1.2.1.2
  let τ_alg5 : Spec.Transcript sAlg5 := spM0.2
  let τ_pcC : Spec.Transcript (polyCommitSpec (ZMod p) G (ℓn + ℓk)) := spM1.2
  let sRpE := rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s
  let sRpC' := [] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2)
  let spR12 := Spec.Transcript.split
    (([.prover G (OracleInterface.full G)] ++ sRpE) ++ sRpC') [] sp.2
  let spR1 := Spec.Transcript.split ([.prover G (OracleInterface.full G)] ++ sRpE) sRpC' spR12.1
  let spR0 := Spec.Transcript.split [.prover G (OracleInterface.full G)] sRpE spR1.1
  let P_C' : G := alg1LayerOutCommit p τ
  let τ_rpE : Spec.Transcript sRpE := spR0.2
  let τ_rpC' : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2)) := spR1.2
  let A_p := matrixIntCast p wit.aInt
  let B_p := matrixIntCast p wit.bInt
  let C_p := A_p * B_p
  let P_E_sh := P_C - ((2 : ZMod p) ^ s) • P_C' +
    vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (s - 1))
  let P_C'_sh := P_C' + vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (t + 1))
  MatMulSumcheckCheats prm.toMatMul ⟨P_A, P_B, r₁, r₂⟩ A_p B_p τ_alg5 ∨
  ((∃ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p), P_C = matrixCommit prm.gC C₀) ∧
    ∃ outC, (polyCommitOpenReduction (matrixBoolEquiv ℓn ℓk) prm.gC prm.hC
      prm.u).verifier.outputOn ⟨P_C, matrixPoint r₁ r₂⟩ τ_pcC = some (outC, ()) ∧
    ∀ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p),
      P_C = matrixCommit prm.gC C₀ →
      outC.val ≠ MvPolynomial.eval (matrixPoint r₁ r₂) (mle (matrixVecFunc C₀))) ∨
  (P_C = matrixCommit prm.gC C_p ∧
    (∃ c' : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_C' = vectorCommit prm.gC c') ∧
    ∀ c' : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_C' = vectorCommit prm.gC c' →
      RangeProofIpaCheats prm.rpE P_E_sh
        (fun j => matrixFlatFun C_p j - (2 : ZMod p) ^ s * c' j +
          (2 : ZMod p) ^ (s - 1)) τ_rpE ∨
      RangeProofIpaCheats prm.rpC' P_C'_sh
        (fun j => c' j + (2 : ZMod p) ^ (t + 1)) τ_rpC')

theorem transcript_append_split (s₁ s₂ : Spec) (τ : Spec.Transcript (s₁ ++ s₂)) :
    Spec.Transcript.append s₁ s₂ (Spec.Transcript.split s₁ s₂ τ).1
      (Spec.Transcript.split s₁ s₂ τ).2 = τ := by
  induction s₁ with
  | nil => rfl
  | cons _ _ ih =>
    simp only [Spec.Transcript.append, Spec.Transcript.split]
    exact congrArg (τ.1, ·) (ih τ.2)

theorem alg1MatMulStage_output_sound {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (P_A P_B : G)
    (P_C : G) (r₁₂ : (Fin ℓn → ZMod p) × (Fin ℓk → ZMod p))
    (τ_alg5 : Spec.Transcript (matMulSumcheckSpec ℓn ℓm ℓk (ZMod p) G))
    (τ_pcC : Spec.Transcript (polyCommitSpec (ZMod p) G (ℓn + ℓk)))
    (mid : Alg1MidStmt G)
    (hvo : (alg1MatMulStage p prm).verifier.outputOn (P_A, P_B)
      (Spec.Transcript.append _ []
        (Spec.Transcript.append _ ([] ++ polyCommitSpec (ZMod p) G (ℓn + ℓk))
          (Spec.Transcript.append _ (matMulSumcheckSpec ℓn ℓm ℓk (ZMod p) G)
            (P_C, r₁₂, ()) τ_alg5)
          τ_pcC)
        ()) = some mid) :
    mid = ⟨P_A, P_B, P_C⟩ ∧
    ∃ (mmOut : MatMulSumcheckOut ℓn ℓm ℓk (ZMod p) G) (outC : PolyCommitOut (ℓn + ℓk) (ZMod p) G),
      (matMulDualSumcheckReduction (F := ZMod p) (G := G) prm.toMatMul).verifier.outputOn
        ⟨P_A, P_B, r₁₂.1, r₁₂.2⟩ τ_alg5 = some mmOut ∧
      (polyCommitOpenReduction (matrixBoolEquiv ℓn ℓk) prm.gC prm.hC prm.u).verifier.outputOn
        ⟨P_C, matrixPoint r₁₂.1 r₁₂.2⟩ τ_pcC = some (outC, ()) ∧
      mmOut.w = outC.val := by
  dsimp only [alg1MatMulStage, Reduction.append] at hvo
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hvo
  obtain ⟨mid3, hmid3, hchk⟩ := hvo
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hmid3
  obtain ⟨mid1, hmid1, hpc⟩ := hmid3
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hmid1
  obtain ⟨mid0, hmid0, halg5⟩ := hmid1
  have hq0 : (alg1CommitCSample p prm).verifier.outputOn (P_A, P_B) (P_C, r₁₂, ()) =
      some (⟨P_A, P_B, P_C⟩, ⟨P_A, P_B, r₁₂.1, r₁₂.2⟩) := rfl
  rw [hq0, Option.some.injEq] at hmid0; subst hmid0
  rw [Verifier.outputOn_frame] at halg5
  obtain ⟨mmOut, hmmOut, hmid1_eq⟩ := Option.map_eq_some_iff.mp halg5; subst hmid1_eq
  rw [outputOn_append, Option.bind_eq_some_iff] at hpc
  obtain ⟨mid2, hmid2, hframePc⟩ := hpc
  rw [Verifier.outputOn_pureCheckReduction] at hmid2
  simp only [ite_true, Option.some.injEq] at hmid2; subst hmid2
  rw [Verifier.outputOn_frame] at hframePc
  obtain ⟨⟨outC, uC⟩, houtC, hmid3_eq⟩ := Option.map_eq_some_iff.mp hframePc
  cases uC; subst hmid3_eq
  rw [Verifier.outputOn_pureCheckReduction] at hchk
  split_ifs at hchk with hdec
  rw [Option.some.injEq] at hchk; subst hchk; rw [decide_eq_true_eq] at hdec
  have ⟨_, _, hr1, hr2⟩ :=
    matMulDualSumcheck_output_preserves prm.toMatMul ⟨P_A, P_B, r₁₂.1, r₁₂.2⟩ τ_alg5 mmOut hmmOut
  rw [hr1, hr2] at houtC; exact ⟨rfl, mmOut, outC, hmmOut, houtC, hdec⟩

theorem alg1RoundStage_output_sound {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (mid : Alg1MidStmt G) (P_C' : G)
    (τ_rpE : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s))
    (τ_rpC' : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2)))
    (out : Alg1OutStmt G)
    (hvo : (alg1RoundStage p prm).verifier.outputOn mid
      (Spec.Transcript.append _ []
        (Spec.Transcript.append _ ([] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2))
          (Spec.Transcript.append _ (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s)
            (P_C', ()) τ_rpE) τ_rpC') ()) = some out) :
    out = ⟨mid.pA, mid.pB, mid.pC, P_C'⟩ ∧
    let P_E_sh := mid.pC - ((2 : ZMod p) ^ s) • P_C' +
      vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (s - 1))
    let P_C'_sh := P_C' + vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (t + 1))
    (rangeProofReduction (F := ZMod p) (G := G) prm.rpE).verifier.outputOn P_E_sh τ_rpE = some () ∧
    (rangeProofReduction (F := ZMod p) (G := G) prm.rpC').verifier.outputOn P_C'_sh τ_rpC' =
      some () := by
  dsimp only [alg1RoundStage, Reduction.append] at hvo
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hvo
  obtain ⟨mid3, hmid3, hchk⟩ := hvo
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hmid3
  obtain ⟨mid1, hmid1, hrpC⟩ := hmid3
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hmid1
  obtain ⟨mid0, hmid0, hrpE⟩ := hmid1
  have hq0 : (alg1RoundSend p prm).verifier.outputOn mid (P_C', ()) =
      some ((⟨mid.pA, mid.pB, mid.pC, P_C'⟩,
        P_C' + vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (t + 1))),
        mid.pC - ((2 : ZMod p) ^ s) • P_C' +
          vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (s - 1))) := rfl
  rw [hq0, Option.some.injEq] at hmid0; subst hmid0
  rw [Verifier.outputOn_frame] at hrpE
  obtain ⟨uE, huE, hmid1_eq⟩ := Option.map_eq_some_iff.mp hrpE; cases uE; subst hmid1_eq
  rw [outputOn_append, Option.bind_eq_some_iff] at hrpC
  obtain ⟨mid2, hmid2, hframeC⟩ := hrpC
  rw [Verifier.outputOn_pureCheckReduction] at hmid2
  simp only [ite_true, Option.some.injEq] at hmid2; subst hmid2
  rw [Verifier.outputOn_frame] at hframeC
  obtain ⟨uC, huC, hmid3_eq⟩ := Option.map_eq_some_iff.mp hframeC; cases uC; subst hmid3_eq
  rw [Verifier.outputOn_pureCheckReduction] at hchk
  simp only [ite_true, Option.some.injEq] at hchk; subst hchk
  exact ⟨rfl, huE, huC⟩

/-- An accepting `alg1LayerReduction` transcript outputs `out.pC' = alg1LayerOutCommit p τ`. -/
theorem alg1LayerReduction_outputOn_pC' {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (P_AB : G × G)
    (τ : Spec.Transcript (alg1LayerSpec ℓn ℓm ℓk s t p G)) (out : Alg1OutStmt G)
    (hvo : (alg1LayerReduction p prm).verifier.outputOn P_AB τ = some out) :
    out.pC' = alg1LayerOutCommit p τ := by
  dsimp only [alg1LayerReduction, Reduction.append] at hvo
  rw [outputOn_append, Option.bind_eq_some_iff] at hvo
  obtain ⟨mid, _, hvo2⟩ := hvo
  let sRpE := rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s
  let sRpC' := [] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2)
  let sp := Spec.Transcript.split (alg1MatMulStageSpec ℓn ℓm ℓk p G)
    (alg1RoundStageSpec ℓn ℓk s t p G) τ
  let spR12 := Spec.Transcript.split (([.prover G (OracleInterface.full G)] ++ sRpE) ++ sRpC') []
    sp.2
  let spR1 := Spec.Transcript.split ([.prover G (OracleInterface.full G)] ++ sRpE) sRpC' spR12.1
  let spR0 := Spec.Transcript.split [.prover G (OracleInterface.full G)] sRpE spR1.1
  have hτ2 : Spec.Transcript.append _ [] (Spec.Transcript.append _ sRpC'
      (Spec.Transcript.append _ sRpE spR0.1 spR0.2) spR1.2) spR12.2 = sp.2 := by
    simp only [spR0, spR1, spR12, transcript_append_split]
  rw [← hτ2] at hvo2
  rw [(alg1RoundStage_output_sound p prm mid spR0.1.1 spR0.2 spR1.2 out hvo2).1]; rfl

/-- An accepting `alg1LayerReduction` transcript outputs `out.pC` equal to the first prover
message `P_C` extracted from Stage 1 of `τ`. -/
theorem alg1LayerReduction_outputOn_inGSpan_iff {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (P_AB : G × G)
    (τ : Spec.Transcript (alg1LayerSpec ℓn ℓm ℓk s t p G)) (out : Alg1OutStmt G)
    (hvo : (alg1LayerReduction p prm).verifier.outputOn P_AB τ = some out) :
    Alg1LayerInGSpan p prm τ ↔
      (∃ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p), out.pC = matrixCommit prm.gC C₀) ∧
      (∃ c' : Fin (2 ^ (ℓn + ℓk)) → ZMod p, out.pC' = vectorCommit prm.gC c') := by
  have hpc' := alg1LayerReduction_outputOn_pC' p prm P_AB τ out hvo
  dsimp only [alg1LayerReduction, Reduction.append] at hvo
  rw [outputOn_append, Option.bind_eq_some_iff] at hvo
  obtain ⟨mid, hvo1, hvo2⟩ := hvo
  let sp := Spec.Transcript.split (alg1MatMulStageSpec ℓn ℓm ℓk p G)
    (alg1RoundStageSpec ℓn ℓk s t p G) τ
  let sInit : Spec := [.prover G (OracleInterface.full G),
    .verifier ((Fin ℓn → ZMod p) × (Fin ℓk → ZMod p))]
  let sAlg5 := matMulSumcheckSpec ℓn ℓm ℓk (ZMod p) G
  let sPcC := [] ++ polyCommitSpec (ZMod p) G (ℓn + ℓk)
  let spM12 := Spec.Transcript.split ((sInit ++ sAlg5) ++ sPcC) [] sp.1
  let spM1 := Spec.Transcript.split (sInit ++ sAlg5) sPcC spM12.1
  let spM0 := Spec.Transcript.split sInit sAlg5 spM1.1
  have hτ1 : Spec.Transcript.append _ [] (Spec.Transcript.append _ sPcC
      (Spec.Transcript.append _ sAlg5 spM0.1 spM0.2) spM1.2) spM12.2 = sp.1 := by
    simp only [spM0, spM1, spM12, transcript_append_split]
  rw [← hτ1] at hvo1
  have hmid := (alg1MatMulStage_output_sound p prm P_AB.1 P_AB.2 spM0.1.1 spM0.1.2.1
    spM0.2 spM1.2 mid hvo1).1
  let sRpE := rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s
  let sRpC' := [] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2)
  let spR12 := Spec.Transcript.split (([.prover G (OracleInterface.full G)] ++ sRpE) ++ sRpC') []
    sp.2
  let spR1 := Spec.Transcript.split ([.prover G (OracleInterface.full G)] ++ sRpE) sRpC' spR12.1
  let spR0 := Spec.Transcript.split [.prover G (OracleInterface.full G)] sRpE spR1.1
  have hτ2 : Spec.Transcript.append _ [] (Spec.Transcript.append _ sRpC'
      (Spec.Transcript.append _ sRpE spR0.1 spR0.2) spR1.2) spR12.2 = sp.2 := by
    simp only [spR0, spR1, spR12, transcript_append_split]
  rw [← hτ2] at hvo2
  have hout := (alg1RoundStage_output_sound p prm mid spR0.1.1 spR0.2 spR1.2 out hvo2).1
  have hpc : out.pC = spM0.1.1 := by rw [hout, hmid]
  rw [hpc, hpc']
  rfl

/-- Fixed-point rounding arithmetic bridge for Algorithm 1: if `c'` satisfies the shifted range
constraints `targetE ∈ [0, 2^s)` and `targetC' ∈ [0, 2^(t+2))` against `C_p = intCast(A * B)`
(with `A * B` fixed-point valid and `t + s + 3 ≤ p.size`), then
`vectorCommit gC c' = matrixCommit gC (matrixIntCast p (R(A*B)))`. -/
theorem alg1_round_arithmetic_eq {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (gC : Fin (2 ^ (ℓn + ℓk)) → G) (wit : Alg1Wit ℓn ℓm ℓk)
    (hfp : ∀ i j, IsFixedPoint t s ((wit.aInt * wit.bInt) i j))
    (c' : Fin (2 ^ (ℓn + ℓk)) → ZMod p)
    (hE : ∀ j : Fin (2 ^ (ℓn + ℓk)), ∃ x : ℕ, x < 2 ^ s ∧
      matrixFlatFun (matrixIntCast p (wit.aInt * wit.bInt)) j - (2 : ZMod p) ^ s * c' j +
        (2 : ZMod p) ^ (s - 1) = (x : ZMod p))
    (hC' : ∀ j : Fin (2 ^ (ℓn + ℓk)), ∃ x : ℕ, x < 2 ^ (t + 2) ∧
      c' j + (2 : ZMod p) ^ (t + 1) = (x : ZMod p)) :
    vectorCommit gC c' =
      matrixCommit gC (matrixIntCast p (matrixRoundOp s (wit.aInt * wit.bInt))) := by
  choose valsE hvalsE_lt hvalsE_eq using hE
  choose valsC' hvalsC'_lt hvalsC'_eq using hC'
  let C_p := matrixIntCast p wit.aInt * matrixIntCast p wit.bInt
  let E_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ :=
    matrixOfFlat fun j => (valsE j : ℤ) - (2 : ℤ) ^ (s - 1)
  let C'_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ :=
    matrixOfFlat fun j => (valsC' j : ℤ) - (2 : ℤ) ^ (t + 1)
  have hC'_cast : ∀ j, c' j = matrixFlatFun (matrixIntCast p C'_int) j := fun j => by
    rw [matrixFlatFun_intCast]
    have h2 : matrixFlatFun C'_int j = (valsC' j : ℤ) - (2 : ℤ) ^ (t + 1) := by
      simpa [C'_int] using congrFun (matrixFlatFun_ofFlat
        (fun k => (valsC' k : ℤ) - (2 : ℤ) ^ (t + 1))) j
    rw [h2]; push_cast; exact eq_sub_of_add_eq (hvalsC'_eq j)
  have hC'_round : C'_int = matrixRoundOp s (wit.aInt * wit.bInt) := by
    refine algorithm1_matmul_rounding_correctness hs hbits wit.aInt wit.bInt C'_int E_int hfp
      (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    · let jF := matrixSumBoolEquiv ℓn ℓk (Sum.elim ((bitsToFin ℓn).symm i) ((bitsToFin ℓk).symm j))
      have hmul : (C_p) i j = matrixFlatFun C_p jF := (matrixFlatFun_encode C_p i j).symm
      have hE_ij : E_int i j = (valsE jF : ℤ) - (2 : ℤ) ^ (s - 1) := rfl
      have hC'_ij : C'_int i j = (valsC' jF : ℤ) - (2 : ℤ) ^ (t + 1) := rfl
      rw [show (matrixIntCast p wit.aInt * matrixIntCast p wit.bInt) i j = matrixFlatFun C_p jF from
          hmul, hE_ij, hC'_ij]
      have hE_mod := hvalsE_eq jF; have hC'_mod := hvalsC'_eq jF
      rw [matrixIntCast_mul] at hE_mod; push_cast
      have hsubC : (valsC' jF : ZMod p) - (2 : ZMod p) ^ (t + 1) = c' jF := by
        rw [← hC'_mod]; ring
      rw [hsubC, ← hE_mod]; ring
    · let jF := matrixSumBoolEquiv ℓn ℓk (Sum.elim ((bitsToFin ℓn).symm i) ((bitsToFin ℓk).symm j))
      have hlt : ((valsE jF : ℕ) : ℤ) < (2 : ℤ) ^ s := by exact_mod_cast hvalsE_lt jF
      have hpow : (2 : ℤ) ^ s = (2 : ℤ) ^ (s - 1) + (2 : ℤ) ^ (s - 1) := by
        cases s with | zero => omega | succ s' => simp [pow_succ]; ring
      have hE_ij : E_int i j = (valsE jF : ℤ) - (2 : ℤ) ^ (s - 1) := rfl
      exact ⟨by rw [hE_ij]; linarith [Int.natCast_nonneg (valsE jF)],
        by rw [hE_ij]; linarith⟩
    · let jF := matrixSumBoolEquiv ℓn ℓk (Sum.elim ((bitsToFin ℓn).symm i) ((bitsToFin ℓk).symm j))
      have hlt : ((valsC' jF : ℕ) : ℤ) < (2 : ℤ) ^ (t + 2) := by exact_mod_cast hvalsC'_lt jF
      have hpow : (2 : ℤ) ^ (t + 2) = (2 : ℤ) ^ (t + 1) + (2 : ℤ) ^ (t + 1) := by
        simp [pow_succ]; ring
      have hC'_ij : C'_int i j = (valsC' jF : ℤ) - (2 : ℤ) ^ (t + 1) := rfl
      exact ⟨by rw [hC'_ij]; linarith [Int.natCast_nonneg (valsC' jF)],
        by rw [hC'_ij]; linarith⟩
  rw [matrixCommit_def]
  exact congrArg (vectorCommit gC) (funext fun j => by rw [hC'_cast j, hC'_round])

/-! ### Prime-Order-Group Tree Extraction & DLog Bridge (Algorithm 1) -/

/-- Construct a full `alg1MatMulStageSpec` transcript from `P_C`, `(r₁, r₂)`, `τ_alg5`, `τ_pcC`. -/
@[expose] def mkAlg1MatMulStageTranscript {ℓn ℓm ℓk : ℕ} (p : ℕ) {G : Type}
    (P_C : G) (r₁ : Fin ℓn → ZMod p) (r₂ : Fin ℓk → ZMod p)
    (τ_alg5 : Spec.Transcript (matMulSumcheckSpec ℓn ℓm ℓk (ZMod p) G))
    (τ_pcC : Spec.Transcript (polyCommitSpec (ZMod p) G (ℓn + ℓk))) :
    Spec.Transcript (alg1MatMulStageSpec ℓn ℓm ℓk p G) :=
  Spec.Transcript.append _ []
    (Spec.Transcript.append _ ([] ++ polyCommitSpec (ZMod p) G (ℓn + ℓk))
      (Spec.Transcript.append _ (matMulSumcheckSpec ℓn ℓm ℓk (ZMod p) G)
        (P_C, (r₁, r₂), ()) τ_alg5)
      τ_pcC)
    ()

/-- Construct a full `alg1RoundStageSpec` transcript from `P_C'`, `τ_rpE`, `τ_rpC'`. -/
@[expose] def mkAlg1RoundStageTranscript {ℓn ℓk s t : ℕ} (p : ℕ) {G : Type}
    (P_C' : G)
    (τ_rpE : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s))
    (τ_rpC' : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2))) :
    Spec.Transcript (alg1RoundStageSpec ℓn ℓk s t p G) :=
  Spec.Transcript.append _ []
    (Spec.Transcript.append _ ([] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2))
      (Spec.Transcript.append _ (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s)
        (P_C', ()) τ_rpE)
      τ_rpC')
    ()

/-- Construct a full `alg1LayerSpec` transcript. -/
@[expose] def mkAlg1LayerTranscript {ℓn ℓm ℓk s t : ℕ} (p : ℕ) {G : Type}
    (P_C : G) (r₁ : Fin ℓn → ZMod p) (r₂ : Fin ℓk → ZMod p)
    (τ_alg5 : Spec.Transcript (matMulSumcheckSpec ℓn ℓm ℓk (ZMod p) G))
    (τ_pcC : Spec.Transcript (polyCommitSpec (ZMod p) G (ℓn + ℓk)))
    (P_C' : G)
    (τ_rpE : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s))
    (τ_rpC' : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2))) :
    Spec.Transcript (alg1LayerSpec ℓn ℓm ℓk s t p G) :=
  Spec.Transcript.append (alg1MatMulStageSpec ℓn ℓm ℓk p G) (alg1RoundStageSpec ℓn ℓk s t p G)
    (mkAlg1MatMulStageTranscript p P_C r₁ r₂ τ_alg5 τ_pcC)
    (mkAlg1RoundStageTranscript p P_C' τ_rpE τ_rpC')

/-- Accepting output characterization for `alg1LayerReduction` on `mkAlg1LayerTranscript`. -/
theorem alg1Layer_outputOn_split {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (P_A P_B P_C : G)
    (r₁ : Fin ℓn → ZMod p) (r₂ : Fin ℓk → ZMod p)
    (τ_alg5 : Spec.Transcript (matMulSumcheckSpec ℓn ℓm ℓk (ZMod p) G))
    (τ_pcC : Spec.Transcript (polyCommitSpec (ZMod p) G (ℓn + ℓk)))
    (P_C' : G)
    (τ_rpE : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s))
    (τ_rpC' : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2)))
    (out : Alg1OutStmt G)
    (hvo : (alg1LayerReduction p prm).verifier.outputOn (P_A, P_B)
      (mkAlg1LayerTranscript p P_C r₁ r₂ τ_alg5 τ_pcC P_C' τ_rpE τ_rpC') = some out) :
    out = ⟨P_A, P_B, P_C, P_C'⟩ ∧
    (∃ (mmOut : MatMulSumcheckOut ℓn ℓm ℓk (ZMod p) G)
       (outC : PolyCommitOut (ℓn + ℓk) (ZMod p) G),
      (matMulDualSumcheckReduction (F := ZMod p) (G := G) prm.toMatMul).verifier.outputOn
        ⟨P_A, P_B, r₁, r₂⟩ τ_alg5 = some mmOut ∧
      (polyCommitOpenReduction (matrixBoolEquiv ℓn ℓk) prm.gC prm.hC prm.u).verifier.outputOn
        ⟨P_C, matrixPoint r₁ r₂⟩ τ_pcC = some (outC, ()) ∧
      mmOut.w = outC.val) ∧
    (let P_E_sh := P_C - ((2 : ZMod p) ^ s) • P_C' +
      vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (s - 1))
     let P_C'_sh := P_C' + vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (t + 1))
     (rangeProofReduction (F := ZMod p) (G := G) prm.rpE).verifier.outputOn P_E_sh τ_rpE =
       some () ∧
     (rangeProofReduction (F := ZMod p) (G := G) prm.rpC').verifier.outputOn P_C'_sh τ_rpC' =
       some ()) := by
  dsimp only [mkAlg1LayerTranscript, mkAlg1MatMulStageTranscript, mkAlg1RoundStageTranscript,
    alg1LayerReduction, Reduction.append] at hvo
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hvo
  obtain ⟨mid, hmid, hvo2⟩ := hvo
  have hm := alg1MatMulStage_output_sound p prm P_A P_B P_C (r₁, r₂) τ_alg5 τ_pcC mid hmid
  rcases hm with ⟨rfl, mmOut, outC, hmmOut, houtC, hweq⟩
  have hr := alg1RoundStage_output_sound p prm ⟨P_A, P_B, P_C⟩ P_C' τ_rpE τ_rpC' out hvo2
  exact ⟨hr.1, ⟨mmOut, outC, hmmOut, houtC, hweq⟩, hr.2⟩

/-- Exact `plainLaw` decomposition of `alg1CommitCSample`. -/
theorem alg1CommitCSample_plainLaw {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (alg1MatMulStageSpec ℓn ℓm ℓk p G) α)) :
    plainLaw ((ProverStrategy.split _ (matMulSumcheckSpec ℓn ℓm ℓk (ZMod p) G) ·) <$>
      ((ProverStrategy.split _ ([] ++ polyCommitSpec (ZMod p) G (ℓn + ℓk)) ·) <$>
        ((ProverStrategy.split _ [] ·) <$> P_strat)) >>=
        runStrategy _ (alg1CommitCSample p prm).verifier.samplers) =
      (plainLaw P_strat).bind fun st0 =>
        (plainLaw (ProverStrategy.split _ _ (ProverStrategy.split _ _
            (ProverStrategy.split _ _ st0)))).bind fun (P_C, k1) =>
          (Cslib.Probability.PMF.uniformOfFintype
              ((Fin ℓn → ZMod p) × (Fin ℓk → ZMod p))).bind fun r₁₂ =>
            (plainLaw (k1 r₁₂)).bind fun k_rest => PMF.pure ((P_C, r₁₂, ()), k_rest) := by
  simp only [alg1CommitCSample, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    plainLaw_map, _root_.PMF.pure_bind, _root_.PMF.bind_map, _root_.PMF.bind_bind,
    Cslib.ProbComp.eval_uniform]
  rfl

/-- Unfolding `Alg1LayerInGSpan` when Stage 1 is `mkAlg1MatMulStageTranscript`. -/
theorem alg1LayerInGSpan_mkMatMul_append_iff {ℓn ℓm ℓk s t : ℕ} (p : ℕ) {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (P_C : G) (r₁ : Fin ℓn → ZMod p) (r₂ : Fin ℓk → ZMod p)
    (τ_alg5 : Spec.Transcript (matMulSumcheckSpec ℓn ℓm ℓk (ZMod p) G))
    (τ_pcC : Spec.Transcript (polyCommitSpec (ZMod p) G (ℓn + ℓk)))
    (τ₂ : Spec.Transcript (alg1RoundStageSpec ℓn ℓk s t p G)) :
    Alg1LayerInGSpan p prm
      (Spec.Transcript.append (alg1MatMulStageSpec ℓn ℓm ℓk p G)
        (alg1RoundStageSpec ℓn ℓk s t p G)
        (mkAlg1MatMulStageTranscript p P_C r₁ r₂ τ_alg5 τ_pcC) τ₂) ↔
      let sRpE := rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s
      let sRpC' := [] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2)
      let spR12 := Spec.Transcript.split
        (([.prover G (OracleInterface.full G)] ++ sRpE) ++ sRpC') [] τ₂
      let spR1 := Spec.Transcript.split ([.prover G (OracleInterface.full G)] ++ sRpE) sRpC' spR12.1
      let spR0 := Spec.Transcript.split [.prover G (OracleInterface.full G)] sRpE spR1.1
      let P_C' : G := spR0.1.1
      (∃ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p), P_C = matrixCommit prm.gC C₀) ∧
      (∃ c' : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_C' = vectorCommit prm.gC c') := by
  simp only [Alg1LayerInGSpan, alg1LayerOutCommit, mkAlg1MatMulStageTranscript,
    Spec.Transcript.split_append]

/-- Unfolding `Alg1LayerInGSpan` on `mkAlg1LayerTranscript`. -/
theorem alg1LayerInGSpan_mk_iff {ℓn ℓm ℓk s t : ℕ} (p : ℕ) {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (P_C : G) (r₁ : Fin ℓn → ZMod p) (r₂ : Fin ℓk → ZMod p)
    (τ_alg5 : Spec.Transcript (matMulSumcheckSpec ℓn ℓm ℓk (ZMod p) G))
    (τ_pcC : Spec.Transcript (polyCommitSpec (ZMod p) G (ℓn + ℓk)))
    (P_C' : G) (τ_rpE : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s))
    (τ_rpC' : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2))) :
    Alg1LayerInGSpan p prm
      (mkAlg1LayerTranscript p P_C r₁ r₂ τ_alg5 τ_pcC P_C' τ_rpE τ_rpC') ↔
      (∃ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p), P_C = matrixCommit prm.gC C₀) ∧
      (∃ c' : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_C' = vectorCommit prm.gC c') := by
  simp only [mkAlg1LayerTranscript, mkAlg1RoundStageTranscript,
    alg1LayerInGSpan_mkMatMul_append_iff, Spec.Transcript.split_append]

/-- Unfolding `Alg1LayerCryptoCheats` when Stage 1 is `mkAlg1MatMulStageTranscript`. -/
theorem alg1LayerCryptoCheats_mkMatMul_append_iff {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (P_A P_B : G) (wit : Alg1Wit ℓn ℓm ℓk) (P_C : G)
    (r₁ : Fin ℓn → ZMod p) (r₂ : Fin ℓk → ZMod p)
    (τ_alg5 : Spec.Transcript (matMulSumcheckSpec ℓn ℓm ℓk (ZMod p) G))
    (τ_pcC : Spec.Transcript (polyCommitSpec (ZMod p) G (ℓn + ℓk)))
    (τ₂ : Spec.Transcript (alg1RoundStageSpec ℓn ℓk s t p G)) :
    Alg1LayerCryptoCheats p prm P_A P_B wit
      (Spec.Transcript.append (alg1MatMulStageSpec ℓn ℓm ℓk p G)
        (alg1RoundStageSpec ℓn ℓk s t p G)
        (mkAlg1MatMulStageTranscript p P_C r₁ r₂ τ_alg5 τ_pcC) τ₂) ↔
      let A_p := matrixIntCast p wit.aInt; let B_p := matrixIntCast p wit.bInt
      let C_p := A_p * B_p
      let sRpE := rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s
      let sRpC' := [] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2)
      let spR12 := Spec.Transcript.split
        (([.prover G (OracleInterface.full G)] ++ sRpE) ++ sRpC') [] τ₂
      let spR1 := Spec.Transcript.split ([.prover G (OracleInterface.full G)] ++ sRpE) sRpC' spR12.1
      let spR0 := Spec.Transcript.split [.prover G (OracleInterface.full G)] sRpE spR1.1
      let P_C' : G := spR0.1.1
      let P_E_sh := P_C - ((2 : ZMod p) ^ s) • P_C' +
        vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (s - 1))
      let P_C'_sh := P_C' + vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (t + 1))
      MatMulSumcheckCheats prm.toMatMul ⟨P_A, P_B, r₁, r₂⟩ A_p B_p τ_alg5 ∨
      ((∃ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p), P_C = matrixCommit prm.gC C₀) ∧
        ∃ outC, (polyCommitOpenReduction (matrixBoolEquiv ℓn ℓk) prm.gC prm.hC
          prm.u).verifier.outputOn ⟨P_C, matrixPoint r₁ r₂⟩ τ_pcC = some (outC, ()) ∧
        ∀ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p), P_C = matrixCommit prm.gC C₀ →
          outC.val ≠ MvPolynomial.eval (matrixPoint r₁ r₂) (mle (matrixVecFunc C₀))) ∨
      (P_C = matrixCommit prm.gC C_p ∧
        (∃ c' : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_C' = vectorCommit prm.gC c') ∧
        ∀ c' : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_C' = vectorCommit prm.gC c' →
          RangeProofIpaCheats prm.rpE P_E_sh
            (fun j => matrixFlatFun C_p j - (2 : ZMod p) ^ s * c' j +
              (2 : ZMod p) ^ (s - 1)) spR0.2 ∨
          RangeProofIpaCheats prm.rpC' P_C'_sh
            (fun j => c' j + (2 : ZMod p) ^ (t + 1)) spR1.2) := by
  simp only [Alg1LayerCryptoCheats, alg1LayerOutCommit, mkAlg1MatMulStageTranscript,
    Spec.Transcript.split_append]

/-- Unfolding `Alg1LayerCryptoCheats` on `mkAlg1LayerTranscript`. -/
theorem alg1LayerCryptoCheats_mk_iff {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (P_A P_B : G) (wit : Alg1Wit ℓn ℓm ℓk) (P_C : G)
    (r₁ : Fin ℓn → ZMod p) (r₂ : Fin ℓk → ZMod p)
    (τ_alg5 : Spec.Transcript (matMulSumcheckSpec ℓn ℓm ℓk (ZMod p) G))
    (τ_pcC : Spec.Transcript (polyCommitSpec (ZMod p) G (ℓn + ℓk)))
    (P_C' : G) (τ_rpE : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s))
    (τ_rpC' : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2))) :
    Alg1LayerCryptoCheats p prm P_A P_B wit
      (mkAlg1LayerTranscript p P_C r₁ r₂ τ_alg5 τ_pcC P_C' τ_rpE τ_rpC') ↔
      let A_p := matrixIntCast p wit.aInt; let B_p := matrixIntCast p wit.bInt
      let C_p := A_p * B_p
      let P_E_sh := P_C - ((2 : ZMod p) ^ s) • P_C' +
        vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (s - 1))
      let P_C'_sh := P_C' + vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (t + 1))
      MatMulSumcheckCheats prm.toMatMul ⟨P_A, P_B, r₁, r₂⟩ A_p B_p τ_alg5 ∨
      ((∃ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p), P_C = matrixCommit prm.gC C₀) ∧
        ∃ outC, (polyCommitOpenReduction (matrixBoolEquiv ℓn ℓk) prm.gC prm.hC
          prm.u).verifier.outputOn ⟨P_C, matrixPoint r₁ r₂⟩ τ_pcC = some (outC, ()) ∧
        ∀ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p), P_C = matrixCommit prm.gC C₀ →
          outC.val ≠ MvPolynomial.eval (matrixPoint r₁ r₂) (mle (matrixVecFunc C₀))) ∨
      (P_C = matrixCommit prm.gC C_p ∧
        (∃ c' : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_C' = vectorCommit prm.gC c') ∧
        ∀ c' : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_C' = vectorCommit prm.gC c' →
          RangeProofIpaCheats prm.rpE P_E_sh
            (fun j => matrixFlatFun C_p j - (2 : ZMod p) ^ s * c' j +
              (2 : ZMod p) ^ (s - 1)) τ_rpE ∨
          RangeProofIpaCheats prm.rpC' P_C'_sh
            (fun j => c' j + (2 : ZMod p) ^ (t + 1)) τ_rpC') := by
  simp only [mkAlg1LayerTranscript, mkAlg1RoundStageTranscript,
    alg1LayerCryptoCheats_mkMatMul_append_iff, Spec.Transcript.split_append]

/-- Output characterization for `algorithm1Reduction` on `(P_AB, ())` prepended to `τ_layer`. -/
theorem algorithm1Reduction_outputOn_cons {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (P_AB : G × G) (τ_layer : Spec.Transcript (alg1LayerSpec ℓn ℓm ℓk s t p G)) :
    (algorithm1Reduction p prm).verifier.outputOn () (P_AB, τ_layer) =
      (alg1LayerReduction p prm).verifier.outputOn P_AB τ_layer := by
  dsimp only [algorithm1Reduction, Reduction.append]
  rw [outputOn_append]
  dsimp only [Spec.Transcript.split]
  have hq0 : (alg1InitSend p prm).verifier.outputOn () (P_AB, ()) = some P_AB := rfl
  rw [hq0, Option.bind_some]

/-- Stage-1 leaf index type for `Alg1MatMulStageTranscriptTree`:
grid coordinates `σ : Fin ℓn ⊕ Fin ℓk → Fin 2` plus `(q, sA, pA, sB, pB, sC, pC)`. -/
@[reducible, expose] def Alg1MatMulLeafIdx (ℓn ℓm ℓk : ℕ) : Type :=
  (Fin ℓn ⊕ Fin ℓk → Fin 2) ×
  (Fin ℓm → Fin 3) × Bool × (Fin (ℓn + ℓm) → Fin 4) × Bool × (Fin (ℓm + ℓk) → Fin 4) ×
  Bool × (Fin (ℓn + ℓk) → Fin 4)

/-- Canonical nonempty inhabitant of `Alg1MatMulLeafIdx`. -/
@[expose] def Alg1MatMulLeafIdx.default (ℓn ℓm ℓk : ℕ) : Alg1MatMulLeafIdx ℓn ℓm ℓk :=
  (fun _ => 0, fun _ => 0, false, fun _ => 0, false, fun _ => 0, false, fun _ => 0)

/-- Stage-1 transcript tree of Algorithm 1: committed `P_C`, `2`-point-per-coordinate product grid
`pts` along `Fin ℓn ⊕ Fin ℓk`, and at each grid point `σ` an Algorithm 5 tree and a `P_C`
PolyCommit opening tree. -/
structure Alg1MatMulStageTranscriptTree (ℓn ℓm ℓk p : ℕ) (G : Type) where
  /-- Prover's committed product matrix `P_C`. -/
  pC : G
  /-- Two distinct challenge coordinates `pts i 0 ≠ pts i 1` along `Fin ℓn ⊕ Fin ℓk`. -/
  pts : Fin ℓn ⊕ Fin ℓk → Fin 2 → ZMod p
  /-- Algorithm 5 transcript tree at each grid point `σ`. -/
  alg5 : (Fin ℓn ⊕ Fin ℓk → Fin 2) → MatMulSumcheckTranscriptTree ℓn ℓm ℓk (ZMod p) G
  /-- PolyCommit opening tree for `P_C` at each grid point `σ`. -/
  pcC : (Fin ℓn ⊕ Fin ℓk → Fin 2) → PolyCommitTranscriptTree (ℓn + ℓk) (ZMod p) G

/-- Challenge validity predicate for `Alg1MatMulStageTranscriptTree`. -/
@[expose] def Alg1MatMulStageTranscriptTree.ValidChallenges {ℓn ℓm ℓk p : ℕ} {G : Type}
    (tr : Alg1MatMulStageTranscriptTree ℓn ℓm ℓk p G) : Prop :=
  (∀ i, tr.pts i 0 ≠ tr.pts i 1) ∧
  ∀ σ, (tr.alg5 σ).ValidChallenges ∧ (tr.pcC σ).ipa.ValidChallenges

/-- Stage-1 challenge components `(r₁, r₂)` at grid point `σ`. -/
@[expose] def Alg1MatMulStageTranscriptTree.r1 {ℓn ℓm ℓk p : ℕ} {G : Type}
    (tr : Alg1MatMulStageTranscriptTree ℓn ℓm ℓk p G) (σ : Fin ℓn ⊕ Fin ℓk → Fin 2) :
    Fin ℓn → ZMod p :=
  fun i => tr.pts (Sum.inl i) (σ (Sum.inl i))

/-- Second challenge component `r₂` at grid point `σ`. -/
@[expose] def Alg1MatMulStageTranscriptTree.r2 {ℓn ℓm ℓk p : ℕ} {G : Type}
    (tr : Alg1MatMulStageTranscriptTree ℓn ℓm ℓk p G) (σ : Fin ℓn ⊕ Fin ℓk → Fin 2) :
    Fin ℓk → ZMod p :=
  fun j => tr.pts (Sum.inr j) (σ (Sum.inr j))

/-- Stage-2 leaf index type for Algorithm 1's pair of Algorithm 6 range proofs (`rpE`, `rpC'`). -/
@[reducible, expose] def Alg1RoundLeafIdx (ℓn ℓk s t : ℕ) : Type :=
  (Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * s)) × Fin (2 ^ (ℓn + ℓk) + 2) ×
    Bool × (Fin (Nat.clog 2 (2 ^ (ℓn + ℓk))) → Fin 4) ×
    Bool × (Fin (Nat.clog 2 (2 ^ (ℓn + ℓk) * s)) → Fin 4)) ×
  (Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * (t + 2))) × Fin (2 ^ (ℓn + ℓk) + 2) ×
    Bool × (Fin (Nat.clog 2 (2 ^ (ℓn + ℓk))) → Fin 4) ×
    Bool × (Fin (Nat.clog 2 (2 ^ (ℓn + ℓk) * (t + 2))) → Fin 4))

/-- Canonical nonempty inhabitant of `Alg1RoundLeafIdx`. -/
@[expose] def Alg1RoundLeafIdx.default (ℓn ℓk s t : ℕ) : Alg1RoundLeafIdx ℓn ℓk s t :=
  ((⟨0, Nat.pow_pos (by decide)⟩, ⟨0, Nat.succ_pos _⟩, false, fun _ => 0, false, fun _ => 0),
   (⟨0, Nat.pow_pos (by decide)⟩, ⟨0, Nat.succ_pos _⟩, false, fun _ => 0, false, fun _ => 0))

/-- Stage-2 subtree of Algorithm 1 at a Stage-1 leaf: committed rounded product `P_{C'}` plus the
two Algorithm 6 `RangeProofTranscriptTree`s (`rpE` and `rpC'`). -/
structure Alg1RoundStageNode (ℓn ℓk s t p : ℕ) (G : Type) where
  /-- Prover's committed rounded product `P_{C'}`. -/
  pC' : G
  /-- Range-proof transcript tree for `E + 2^{s-1} ∈ [0, 2^s)`. -/
  rpE : RangeProofTranscriptTree (2 ^ (ℓn + ℓk)) s (ZMod p) G
  /-- Range-proof transcript tree for `C' + 2^{t+1} ∈ [0, 2^{t+2})`. -/
  rpC' : RangeProofTranscriptTree (2 ^ (ℓn + ℓk)) (t + 2) (ZMod p) G

/-- Challenge validity predicate for `Alg1RoundStageNode`. -/
@[expose] def Alg1RoundStageNode.ValidChallenges {ℓn ℓk s t p : ℕ} {G : Type}
    (node : Alg1RoundStageNode ℓn ℓk s t p G) : Prop :=
  node.rpE.ValidChallenges ∧ node.rpC'.ValidChallenges

/-- Full leaf index type of `Alg1LayerTranscriptTree`. -/
@[reducible, expose] def Alg1LayerLeafIdx (ℓn ℓm ℓk s t : ℕ) : Type :=
  Alg1MatMulLeafIdx ℓn ℓm ℓk × Alg1RoundLeafIdx ℓn ℓk s t

/-- Canonical nonempty inhabitant of `Alg1LayerLeafIdx`. -/
@[expose] def Alg1LayerLeafIdx.default (ℓn ℓm ℓk s t : ℕ) : Alg1LayerLeafIdx ℓn ℓm ℓk s t :=
  (Alg1MatMulLeafIdx.default ℓn ℓm ℓk, Alg1RoundLeafIdx.default ℓn ℓk s t)

/-- Transcript tree for `alg1LayerReduction`: Stage-1 `Alg1MatMulStageTranscriptTree` plus a
Stage-2 `Alg1RoundStageNode` at every Stage-1 leaf. -/
structure Alg1LayerTranscriptTree (ℓn ℓm ℓk s t p : ℕ) (G : Type) where
  /-- Stage-1 matrix-multiplication transcript tree. -/
  stage1 : Alg1MatMulStageTranscriptTree ℓn ℓm ℓk p G
  /-- Stage-2 rounding subtree for each Stage-1 leaf. -/
  stage2 : Alg1MatMulLeafIdx ℓn ℓm ℓk → Alg1RoundStageNode ℓn ℓk s t p G

/-- Challenge validity predicate for `Alg1LayerTranscriptTree`. -/
@[expose] def Alg1LayerTranscriptTree.ValidChallenges {ℓn ℓm ℓk s t p : ℕ} {G : Type}
    (tr : Alg1LayerTranscriptTree ℓn ℓm ℓk s t p G) : Prop :=
  tr.stage1.ValidChallenges ∧ ∀ idx₁, (tr.stage2 idx₁).ValidChallenges

/-- Concrete `Spec.Transcript (alg1LayerSpec ℓn ℓm ℓk s t p G)` at `leaf`. -/
@[expose] def Alg1LayerTranscriptTree.transcriptAt {ℓn ℓm ℓk s t p : ℕ} {G : Type}
    (tr : Alg1LayerTranscriptTree ℓn ℓm ℓk s t p G) (leaf : Alg1LayerLeafIdx ℓn ℓm ℓk s t) :
    Spec.Transcript (alg1LayerSpec ℓn ℓm ℓk s t p G) :=
  let (σ, q, sA, pA, sB, pB, sC, pC) := leaf.1
  let (iyE, izE, s₁E, p₁E, s₂E, p₂E) := leaf.2.1
  let (iyC, izC, s₁C, p₁C, s₂C, p₂C) := leaf.2.2
  let node2 := tr.stage2 leaf.1
  mkAlg1LayerTranscript p tr.stage1.pC (tr.stage1.r1 σ) (tr.stage1.r2 σ)
    ((tr.stage1.alg5 σ).transcriptAt q sA pA sB pB) ((tr.stage1.pcC σ).transcriptAt sC pC)
    node2.pC'
    (node2.rpE.transcriptAt iyE izE s₁E p₁E s₂E p₂E)
    (node2.rpC'.transcriptAt iyC izC s₁C p₁C s₂C p₂C)

/-- Unfolding equation for `Alg1LayerTranscriptTree.transcriptAt`. -/
theorem Alg1LayerTranscriptTree.transcriptAt_def {ℓn ℓm ℓk s t p : ℕ} {G : Type}
    (tr : Alg1LayerTranscriptTree ℓn ℓm ℓk s t p G)
    (leaf : Alg1LayerLeafIdx ℓn ℓm ℓk s t) :
    tr.transcriptAt leaf =
      let (σ, q, sA, pA, sB, pB, sC, pC) := leaf.1
      let (iyE, izE, s₁E, p₁E, s₂E, p₂E) := leaf.2.1
      let (iyC, izC, s₁C, p₁C, s₂C, p₂C) := leaf.2.2
      let node2 := tr.stage2 leaf.1
      mkAlg1LayerTranscript p tr.stage1.pC (tr.stage1.r1 σ) (tr.stage1.r2 σ)
        ((tr.stage1.alg5 σ).transcriptAt q sA pA sB pB) ((tr.stage1.pcC σ).transcriptAt sC pC)
        node2.pC'
        (node2.rpE.transcriptAt iyE izE s₁E p₁E s₂E p₂E)
        (node2.rpC'.transcriptAt iyC izC s₁C p₁C s₂C p₂C) := rfl

end Papers.arxiv_2505_17623
