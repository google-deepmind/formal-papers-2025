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
public import Papers.arxiv_2505_17623.ReLUSumcheckProtocol
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interactive ReLU Layer Protocol (Algorithm 8): Base Definitions & Completeness

Formalizes the base specification, parameters, composable `Cslib.Interactive.Reduction`,
zero-error completeness, and transcript-tree structures for Algorithm 8 (`main.tex:793-827`);
computable special-soundness extraction is in `ReLUProtocol.lean`.
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.BitString Cslib.Interactive Cslib.Probability Cslib.OracleSpec
open scoped ENNReal Cslib

/-! ### Algorithm 8: Verifying ReLU Activation Layer -/

/-- Generators bundle for Algorithm 8 (`main.tex:793-827`), sharing `g := rpY.gM ∘ finToClog`
between matrix commitments `P_A, P_Y, P_B` and the `r`-bit range proof `rpY`. -/
structure Alg8Params (ℓn ℓk r : ℕ) (G : Type) where
  /-- Right generators for `P_A` (`h_A`). -/
  hA : Fin (2 ^ (ℓn + ℓk)) → G
  /-- Right generators for `P_Y` (`h_Y`). -/
  hY : Fin (2 ^ (ℓn + ℓk)) → G
  /-- Base generator `u`. -/
  u : G
  /-- Range-proof parameters for `Y ∈ [0, 2^r)`. -/
  rpY : RangeProofParams (2 ^ (ℓn + ℓk)) r G

/-- Shared generator vector `g : Fin (2^(ℓn + ℓk)) → G` derived from `rpY.gM`. -/
@[expose] def Alg8Params.g {ℓn ℓk r : ℕ} {G : Type} (prm : Alg8Params ℓn ℓk r G) :
    Fin (2 ^ (ℓn + ℓk)) → G :=
  prm.rpY.gM ∘ finToClog

/-- Unfolding equation for `Alg8Params.g`. -/
theorem Alg8Params.g_def {ℓn ℓk r : ℕ} {G : Type} (prm : Alg8Params ℓn ℓk r G) :
    prm.g = prm.rpY.gM ∘ finToClog := rfl

/-- Underlying `ReLUSumcheckParams` extracted from `Alg8Params`. -/
@[expose] def Alg8Params.toReLU {ℓn ℓk r : ℕ} {G : Type} (prm : Alg8Params ℓn ℓk r G) :
    ReLUSumcheckParams (ℓn + ℓk) G :=
  ⟨prm.g, prm.hA, prm.g, prm.hY, prm.u⟩

/-- Unfolding equation for `Alg8Params.toReLU`. -/
theorem Alg8Params.toReLU_def {ℓn ℓk r : ℕ} {G : Type} (prm : Alg8Params ℓn ℓk r G) :
    prm.toReLU = ⟨prm.g, prm.hA, prm.g, prm.hY, prm.u⟩ := rfl

/-- Explicit discrete-logarithm relation tuple among the generators of `Alg8Params`. -/
inductive Alg8DLogRelTuple (ℓn ℓk r : ℕ) (F : Type) : Type where
  /-- Discrete-log relation among `prm.rpY`. -/
  | rpY : RangeProofDLogRelTuple (2 ^ (ℓn + ℓk)) r F → Alg8DLogRelTuple ℓn ℓk r F
  /-- Discrete-log relation among `prm.toReLU` (Algorithm 7). -/
  | reluSC : ReLUSumcheckDLogRelTuple (ℓn + ℓk) F → Alg8DLogRelTuple ℓn ℓk r F

/-- Validity of an `Alg8DLogRelTuple` against `Alg8Params`. -/
@[expose] def Alg8DLogRelTuple.Valid {ℓn ℓk r : ℕ} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] (prm : Alg8Params ℓn ℓk r G) :
    Alg8DLogRelTuple ℓn ℓk r F → Prop
  | .rpY rel => rel.Valid prm.rpY
  | .reluSC rel => rel.Valid prm.toReLU

/-- Validity characterization for `Alg8DLogRelTuple.rpY`. -/
theorem Alg8DLogRelTuple.valid_rpY_iff {ℓn ℓk r : ℕ} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] (prm : Alg8Params ℓn ℓk r G)
    (rel : RangeProofDLogRelTuple (2 ^ (ℓn + ℓk)) r F) :
    (Alg8DLogRelTuple.rpY rel).Valid prm ↔ rel.Valid prm.rpY := by rfl

/-- Validity characterization for `Alg8DLogRelTuple.reluSC`. -/
theorem Alg8DLogRelTuple.valid_reluSC_iff {ℓn ℓk r : ℕ} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] (prm : Alg8Params ℓn ℓk r G)
    (rel : ReLUSumcheckDLogRelTuple (ℓn + ℓk) F) :
    (Alg8DLogRelTuple.reluSC (r := r) rel).Valid prm ↔ rel.Valid prm.toReLU := by rfl

/-- Output statement of Algorithm 8 (`main.tex:805`): `(P_A, P_Y, P_B)`. -/
structure Alg8OutStmt (G : Type) where
  /-- Input commitment `P_A`. -/
  pA : G
  /-- Commitment to absolute-value matrix `P_Y`. -/
  pY : G
  /-- Output commitment `P_B` to `ReLU(A)`. -/
  pB : G

/-- Output witness of Algorithm 8: `(A_int, B_int)`. -/
structure Alg8OutWit (ℓn ℓk : ℕ) where
  /-- Input integer matrix `A`. -/
  aInt : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ
  /-- Output integer matrix `B = ReLU(A)`. -/
  bInt : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ

/-- Input relation for `alg8LayerReduction`: `P_A` commits to `A_int`, whose entries lie in the
symmetric residue set of `ZMod p` and satisfy `|A_int i j| < 2^r`. -/
@[expose] def alg8LayerInRel {ℓn ℓk r : ℕ} (p : ℕ) {G : Type} [AddCommMonoid G]
    [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G) :
    G → Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ → Prop :=
  fun P_A A_int =>
    P_A = matrixCommit prm.g (matrixIntCast p A_int) ∧
    (∀ i j, A_int i j ∈ symmetricResidueSet p) ∧
    (∀ i j, |A_int i j| < (2 : ℤ) ^ r)

/-- Output relation for Algorithm 8: `P_A, P_B` commit to `(A_int, B_int)` with
`B_int = matrixReLU A_int` and every entry of `B_int` in `symmetricResidueSet p`. -/
@[expose] def alg8OutRel {ℓn ℓk r : ℕ} (p : ℕ) {G : Type} [AddCommMonoid G]
    [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G) :
    Alg8OutStmt G → Alg8OutWit ℓn ℓk → Prop :=
  fun out wit =>
    out.pA = matrixCommit prm.g (matrixIntCast p wit.aInt) ∧
    out.pB = matrixCommit prm.g (matrixIntCast p wit.bInt) ∧
    wit.bInt = matrixReLU wit.aInt ∧
    (∀ i j, wit.bInt i j ∈ symmetricResidueSet p)

/-- Protocol specification of Algorithm 8's range-proof stage. -/
@[reducible, expose] def alg8RangeStageSpec (ℓn ℓk r p : ℕ) (G : Type) : Spec :=
  [.prover G (OracleInterface.full G)] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r

/-- Protocol specification of Algorithm 8's sum-check and homomorphic check stage. -/
@[reducible, expose] def alg8SumcheckStageSpec (ℓn ℓk p : ℕ) (G : Type) : Spec :=
  [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
    reluSumcheckSpec (ℓn + ℓk) (ZMod p) G

/-- Protocol specification of `alg8LayerReduction` (`main.tex:806-823`). -/
@[reducible, expose] def alg8LayerSpec (ℓn ℓk r p : ℕ) (G : Type) : Spec :=
  (alg8RangeStageSpec ℓn ℓk r p G ++
    ([.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
      reluSumcheckSpec (ℓn + ℓk) (ZMod p) G)) ++ []

/-- Full protocol specification of Algorithm 8 (`main.tex:799-824`). -/
@[reducible, expose] def algorithm8Spec (ℓn ℓk r p : ℕ) (G : Type) : Spec :=
  [.prover G (OracleInterface.full G)] ++ alg8LayerSpec ℓn ℓk r p G

/-- Prover commits to `P_Y` for `|A|` in the initial step of Algorithm 8's layer reduction. -/
@[expose] noncomputable def alg8SendY {ℓn ℓk r : ℕ} (p : ℕ) {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      [.prover G (OracleInterface.full G)]
      G (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
      ((G × G) × G) (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ × (Fin (2 ^ (ℓn + ℓk)) → ℕ)) where
  prover P_A A_int :=
    let Y_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ := Matrix.of fun i j => |A_int i j|
    let P_Y := matrixCommit prm.g (matrixIntCast p Y_int)
    let valsY : Fin (2 ^ (ℓn + ℓk)) → ℕ := fun j => (matrixFlatFun Y_int j).toNat
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty _ from
      pure (P_Y, ((P_A, P_Y), P_Y), (A_int, valsY)))
  verifier :=
    { samplers := ()
      decide := fun P_A _ => do
        let P_Y : G ← Cslib.OracleComp.query
          (spec := Cslib.OracleSpec.empty ⊕ₒ Spec.msgSpec [.prover G (OracleInterface.full G)])
          (.inr (.inl ()))
        return some ((P_A, P_Y), P_Y) }

/-- Prover commits to `P_B` for `ReLU(A)` and verifier samples sum-check challenge `s`. -/
@[expose] noncomputable def alg8SendBSample {ℓn ℓk r : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
      ((G × G) × Unit) (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ × Unit)
      (Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G)
      (Alg8OutWit ℓn ℓk × ReLUSumcheckWit (ℓn + ℓk) (ZMod p)) where
  prover x w :=
    let A_int := w.1
    let Y_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ := Matrix.of fun i j => |A_int i j|
    let B_int := matrixReLU A_int
    let P_B := matrixCommit prm.g (matrixIntCast p B_int)
    let out : Alg8OutStmt G := ⟨x.1.1, x.1.2, P_B⟩
    let relWit : ReLUSumcheckWit (ℓn + ℓk) (ZMod p) :=
      ⟨matrixVecFunc (matrixIntCast p A_int), matrixVecFunc (matrixIntCast p Y_int)⟩
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty _ from
      pure (P_B, fun s => pure ((out, ⟨x.1.1, x.1.2, s⟩), (⟨A_int, B_int⟩, relWit))))
  verifier :=
    { samplers := (Cslib.ProbComp.uniform (Fin (ℓn + ℓk) → ZMod p), ())
      decide := fun x r => do
        let P_B : G ← Cslib.OracleComp.query
          (spec := Cslib.OracleSpec.empty ⊕ₒ Spec.msgSpec
            [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)])
          (.inr (.inl ()))
        return some (⟨x.1.1, x.1.2, P_B⟩, ⟨x.1.1, x.1.2, r.1⟩) }

/-- Range-proof stage of Algorithm 8: commits `P_Y` and runs an `r`-bit range proof on `Y`. -/
@[expose] noncomputable def alg8Stage1 {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (alg8RangeStageSpec ℓn ℓk r p G)
      G (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
      ((G × G) × Unit) (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ × Unit) :=
  (alg8SendY p prm).append (Reduction.frame
    (Ctx := G × G) (WCtx := Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (rangeProofReduction (F := ZMod p) (G := G) prm.rpY))

/-- Sum-check stage of Algorithm 8: commits `P_B`, samples `s`, and runs Algorithm 7. -/
@[expose] noncomputable def alg8Stage2 {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      ([.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
        reluSumcheckSpec (ℓn + ℓk) (ZMod p) G)
      ((G × G) × Unit) (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ × Unit)
      (Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G)
      (Alg8OutWit ℓn ℓk × ReLUSumcheckWit (ℓn + ℓk) (ZMod p)) :=
  (alg8SendBSample p prm).append (Reduction.frame
    (Ctx := Alg8OutStmt G) (WCtx := Alg8OutWit ℓn ℓk)
    (reluDualSumcheckReduction (matrixBoolEquiv ℓn ℓk) prm.toReLU))

/-- Composable **Algorithm 8 layer reduction** (`main.tex:806-823`) mapping input commitment `P_A`
to `Alg8OutStmt := ⟨P_A, P_Y, P_B⟩`. Used both by `algorithm8Reduction` and by multi-layer
`FixedPointNetwork` verification (Section 3.3). -/
@[expose] noncomputable def alg8LayerReduction {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (alg8LayerSpec ℓn ℓk r p G)
      G (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
      (Alg8OutStmt G) (Alg8OutWit ℓn ℓk) :=
  ((alg8Stage1 p prm).append (alg8Stage2 p prm)).append (pureCheckReduction
    (fun (x : Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G) => x.1)
    (fun (w : Alg8OutWit ℓn ℓk × ReLUSumcheckWit (ℓn + ℓk) (ZMod p)) => w.1)
    (fun (x : Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G) => by
      classical
      exact decide ((2 : ZMod p) • x.1.pB = x.1.pA + x.1.pY)))

/-- Initial commitment round of Algorithm 8 where the prover sends `P_A`. -/
@[expose] noncomputable def alg8InitSend {ℓn ℓk r : ℕ} (p : ℕ)
    {G : Type} [AddCommMonoid G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      [.prover G (OracleInterface.full G)]
      Unit (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
      G (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ) where
  prover _ A_int :=
    let P_A := matrixCommit prm.g (matrixIntCast p A_int)
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty _ from pure (P_A, P_A, A_int))
  verifier :=
    { samplers := ()
      decide := fun _ _ => do
        let P_A : G ← Cslib.OracleComp.query
          (spec := Cslib.OracleSpec.empty ⊕ₒ Spec.msgSpec [.prover G (OracleInterface.full G)])
          (.inr (.inl ()))
        return some P_A }

/-- Full **Algorithm 8 (`main.tex:793-827`)**: prover commits `P_A`
and runs `alg8LayerReduction`. -/
@[expose] noncomputable def algorithm8Reduction {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (algorithm8Spec ℓn ℓk r p G)
      Unit (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
      (Alg8OutStmt G) (Alg8OutWit ℓn ℓk) :=
  (alg8InitSend p prm).append (alg8LayerReduction p prm)

/-- Output characterization for `algorithm8Reduction` on an appended layer transcript. -/
theorem algorithm8Reduction_outputOn_append {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (P_A : G) (τ_layer : Spec.Transcript (alg8LayerSpec ℓn ℓk r p G)) :
    (algorithm8Reduction p prm).verifier.outputOn ()
      (Spec.Transcript.append [.prover G (OracleInterface.full G)]
        (alg8LayerSpec ℓn ℓk r p G) (P_A, ()) τ_layer) =
      (alg8LayerReduction p prm).verifier.outputOn P_A τ_layer := by
  dsimp only [algorithm8Reduction, Reduction.append]
  rw [outputOn_append, Spec.Transcript.split_append]
  have hq0 : (alg8InitSend p prm).verifier.outputOn () (P_A, ()) = some P_A := rfl
  rw [hq0, Option.bind_some]

/-- Definitional unfolding of `alg8Stage1`. -/
theorem alg8Stage1_def {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G) :
    alg8Stage1 p prm = (alg8SendY p prm).append (Reduction.frame
      (Ctx := G × G) (WCtx := Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
      (rangeProofReduction (F := ZMod p) (G := G) prm.rpY)) := rfl

/-- Definitional unfolding of `alg8Stage2`. -/
theorem alg8Stage2_def {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G) :
    alg8Stage2 p prm = (alg8SendBSample p prm).append (Reduction.frame
      (Ctx := Alg8OutStmt G) (WCtx := Alg8OutWit ℓn ℓk)
      (reluDualSumcheckReduction (matrixBoolEquiv ℓn ℓk) prm.toReLU)) := rfl

/-- Definitional unfolding of `alg8LayerReduction`. -/
theorem alg8LayerReduction_def {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G) :
    alg8LayerReduction p prm = ((alg8Stage1 p prm).append (alg8Stage2 p prm)).append
      (pureCheckReduction
        (fun (x : Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G) => x.1)
        (fun (w : Alg8OutWit ℓn ℓk × ReLUSumcheckWit (ℓn + ℓk) (ZMod p)) => w.1)
        (fun (x : Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G) => by
          classical
          exact decide ((2 : ZMod p) • x.1.pB = x.1.pA + x.1.pY))) := rfl

/-- Fixed-witness completeness of `alg8LayerReduction` (`main.tex:806-823`), preserving
both `wit.aInt = A₀` and the honest `|A₀|` commitment `out.pY`. -/
theorem alg8LayerReduction_complete_fixed_with_pY {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ) :
    (alg8LayerReduction p prm).Complete World.plain
      (fun P_A A_int => alg8LayerInRel p prm P_A A_int ∧ A_int = A₀)
      (fun out wit => alg8OutRel p prm out wit ∧ wit.aInt = A₀ ∧
        out.pY = matrixCommit prm.g (matrixIntCast p (Matrix.of fun i j => |wit.aInt i j|))) 0 := by
  let ctxRel : G × G → Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ → Prop := fun (P_A, P_Y) A_int =>
    alg8LayerInRel p prm P_A A_int ∧ A_int = A₀ ∧
    P_Y = matrixCommit prm.g (matrixIntCast p (Matrix.of fun i j => |A_int i j|))
  have h1a : (alg8SendY p prm).Complete World.plain
      (fun P_A A_int => alg8LayerInRel p prm P_A A_int ∧ A_int = A₀)
      (fun (P_AY, P_Y) (A_int, vals) =>
        ctxRel P_AY A_int ∧
          rangeProofInRel (n := r) (F := ZMod p) prm.rpY.gM P_Y vals) 0 := by
    intro P_A A_int ⟨hrel, hA₀⟩
    rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    simp only [alg8SendY, runStrategy, plainLaw_bind, plainLaw_pure, _root_.PMF.pure_bind,
      Verifier.outputOn, Spec.Transcript.challenges]
    refine le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ?_))
    refine ⟨rfl, ⟨hrel, hA₀, rfl⟩, ?_, ?_⟩
    · have hflat : (fun j => (((matrixFlatFun (Matrix.of fun i j => |A_int i j|) j).toNat :
          ℕ) : ZMod p)) =
          matrixFlatFun (matrixIntCast p (Matrix.of fun i j => |A_int i j|)) := by
        funext j
        simp only [matrixFlatFun_apply, matrixIntCast_entry, Matrix.of_apply]
        rw [← Int.cast_natCast (R := ZMod p), Int.toNat_of_nonneg (abs_nonneg _)]
      rw [hflat]
      rfl
    · intro j
      have hlt := hrel.2.2
        ((matrixSumBoolEquiv ℓn ℓk).symm j |> fun b => bitsToFin ℓn (b ∘ Sum.inl))
        ((matrixSumBoolEquiv ℓn ℓk).symm j |> fun b => bitsToFin ℓk (b ∘ Sum.inr))
      have hnn : 0 ≤ matrixFlatFun (Matrix.of fun i j => |A_int i j|) j := by
        rw [matrixFlatFun_apply, Matrix.of_apply]
        exact abs_nonneg _
      have hcast : ((matrixFlatFun (Matrix.of fun i j => |A_int i j|) j).toNat : ℤ) <
          (2 : ℤ) ^ r := by
        rw [Int.toNat_of_nonneg hnn]
        exact hlt
      exact_mod_cast hcast
  have h1b := Reduction.Complete.frame (Ctx := G × G)
    (WCtx := Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    ctxRel (rangeProofReduction_complete (F := ZMod p) (G := G) prm.rpY)
  have h1 := h1a.append h1b
  let relOutMid : Alg8OutStmt G → Alg8OutWit ℓn ℓk → Prop := fun out wit =>
    alg8OutRel p prm out wit ∧ wit.aInt = A₀ ∧
    out.pY = matrixCommit prm.g (matrixIntCast p (Matrix.of fun i j => |wit.aInt i j|)) ∧
    (2 : ZMod p) • out.pB = out.pA + out.pY
  have h2a : (alg8SendBSample p prm).Complete World.plain
      (fun (P_AY, _) (A_int, _) => ctxRel P_AY A_int ∧ True)
      (fun (out, rsSt) (wit, rsWit) =>
        relOutMid out wit ∧ reluSumcheckRel (matrixBoolEquiv ℓn ℓk) prm.toReLU rsSt rsWit) 0 := by
    rintro ⟨⟨P_A, P_Y⟩, ⟨⟩⟩ ⟨A_int, ⟨⟩⟩ ⟨⟨hrel, hA₀, hPY⟩, _⟩
    rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    simp only [alg8SendBSample, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
      _root_.PMF.pure_bind, _root_.PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
    refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun s => le_of_eq <|
      (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun h => h ?_
    set Y_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ := Matrix.of fun i j => |A_int i j|
    set B_int := matrixReLU A_int
    refine ⟨rfl, ⟨⟨hrel.1, rfl, rfl, fun i j => intReLU_mem_symmetricResidueSet (hrel.2.1 i j)⟩,
        hA₀, hPY, ?_⟩, ?_, ?_, ?_⟩
    · rw [matrixCommit_def, hrel.1, hPY]
      refine algorithm8_relu_commit_eq prm.g _ _ _ fun j => ?_
      have h2 := two_mul_intReLU (matrixFlatFun A_int j)
      have h2_z : ((2 * intReLU (matrixFlatFun A_int j) : ℤ) : ZMod p) =
          ((matrixFlatFun A_int j + |matrixFlatFun A_int j| : ℤ) : ZMod p) :=
        congrArg Int.cast h2
      simpa only [matrixFlatFun_intCast, matrixFlatFun_apply, B_int, Y_int, matrixReLU_apply,
        matrixIntCast_entry, Matrix.of_apply, Int.cast_mul, Int.cast_ofNat, Int.cast_add] using
        h2_z
    · dsimp [Alg8Params.toReLU]
      rw [matrixVecFunc_comp_symm]
      exact hrel.1
    · dsimp [Alg8Params.toReLU]
      rw [matrixVecFunc_comp_symm]
      exact hPY
    · intro b
      simp only [matrixVecFunc_apply, matrixFunc_apply]
      have hsq_z : ((A_int (bitsToFin ℓn ((b ∘ finSumFinEquiv) ∘ Sum.inl))
          (bitsToFin ℓk ((b ∘ finSumFinEquiv) ∘ Sum.inr)) ^ 2 : ℤ) : ZMod p) =
          ((|A_int (bitsToFin ℓn ((b ∘ finSumFinEquiv) ∘ Sum.inl))
            (bitsToFin ℓk ((b ∘ finSumFinEquiv) ∘ Sum.inr))| ^ 2 : ℤ) : ZMod p) :=
        congrArg Int.cast (sq_abs _).symm
      simpa only [Y_int, matrixIntCast_entry, Matrix.of_apply, Int.cast_pow] using hsq_z
  have h2b := Reduction.Complete.frame (Ctx := Alg8OutStmt G) (WCtx := Alg8OutWit ℓn ℓk)
    relOutMid (reluDualSumcheck_complete (F := ZMod p) (G := G) (matrixBoolEquiv ℓn ℓk) prm.toReLU)
  have h2 := h2a.append h2b
  have h12 := h1.append h2
  have hchk :
      (pureCheckReduction
        (fun (x : Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G) => x.1)
        (fun (w : Alg8OutWit ℓn ℓk × ReLUSumcheckWit (ℓn + ℓk) (ZMod p)) => w.1)
        (fun (x : Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G) => by
          classical
          exact decide ((2 : ZMod p) • x.1.pB = x.1.pA + x.1.pY))).Complete World.plain
        (fun (out, rsSt) (wit, rsWit) =>
          relOutMid out wit ∧
            reluSumcheckRel (matrixBoolEquiv ℓn ℓk) prm.toReLU rsSt rsWit)
        (fun out wit => alg8OutRel p prm out wit ∧ wit.aInt = A₀ ∧
          out.pY = matrixCommit prm.g (matrixIntCast p (Matrix.of fun i j => |wit.aInt i j|)))
        0 := by
    refine pureCheckReduction_complete fun ⟨out, _⟩ ⟨wit, _⟩ ⟨⟨hout, hA₀, hPY, h2P⟩, _⟩ => ?_
    refine ⟨?_, hout, hA₀, hPY⟩
    classical
    simp [h2P]
  have hall := h12.append hchk
  dsimp only [alg8LayerReduction, alg8Stage1, alg8Stage2]
  simpa only [zero_add] using hall

/-- Fixed-witness completeness of `alg8LayerReduction` (`main.tex:806-823`), preserving
`wit.aInt = A₀`. -/
theorem alg8LayerReduction_complete_fixed {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ) :
    (alg8LayerReduction p prm).Complete World.plain
      (fun P_A A_int => alg8LayerInRel p prm P_A A_int ∧ A_int = A₀)
      (fun out wit => alg8OutRel p prm out wit ∧ wit.aInt = A₀) 0 := by
  intro P_A A_int hrel
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_)
    (alg8LayerReduction_complete_fixed_with_pY p prm A₀ P_A A_int hrel)
  simp only [Set.mem_ofPred_eq] at hr ⊢
  exact fun ⟨h1, h2, h3, _⟩ => hr ⟨h1, h2, h3⟩

/-- **Completeness of `alg8LayerReduction` (`main.tex:806-823`)**: honest execution succeeds with
`0` error and establishes `alg8OutRel`. -/
theorem alg8LayerReduction_complete {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) :
    (alg8LayerReduction p prm).Complete World.plain
      (alg8LayerInRel p prm) (alg8OutRel p prm) 0 := by
  intro P_A A_int hrel
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_)
    (alg8LayerReduction_complete_fixed p prm A_int P_A A_int ⟨hrel, rfl⟩)
  simp only [Set.mem_ofPred_eq] at hr ⊢
  exact fun ⟨h1, h2⟩ => hr ⟨h1, h2.1⟩

/-- Witness-preserving completeness of `alg8InitSend`. -/
theorem alg8InitSend_complete_fixed {ℓn ℓk r : ℕ} (p : ℕ)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ) :
    (alg8InitSend p prm).Complete World.plain
      (fun _ A_int => ((∀ i j, A_int i j ∈ symmetricResidueSet p) ∧
        (∀ i j, |A_int i j| < (2 : ℤ) ^ r)) ∧ A_int = A₀)
      (fun P_A A_int => alg8LayerInRel p prm P_A A_int ∧ A_int = A₀) 0 := by
  intro _ A_int ⟨⟨hsym, hlt⟩, rfl⟩
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [alg8InitSend, runStrategy, plainLaw_bind, plainLaw_pure, _root_.PMF.pure_bind,
    Verifier.outputOn, Spec.Transcript.challenges]
  exact le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans
    (ite_eq_right fun h => h ⟨rfl, ⟨rfl, hsym, hlt⟩, rfl⟩))

/-- **Completeness of `algorithm8Reduction` (`main.tex:799-824`)**: honest execution succeeds with
`0` error whenever entries of `A_int` lie in `symmetricResidueSet p` and `|A_int i j| < 2^r`. -/
theorem algorithm8Reduction_complete {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) :
    (algorithm8Reduction p prm).Complete World.plain
      (fun _ A_int => (∀ i j, A_int i j ∈ symmetricResidueSet p) ∧
        (∀ i j, |A_int i j| < (2 : ℤ) ^ r))
      (alg8OutRel p prm) 0 := by
  have h1 : (alg8InitSend p prm).Complete World.plain
      (fun _ A_int => (∀ i j, A_int i j ∈ symmetricResidueSet p) ∧
        (∀ i j, |A_int i j| < (2 : ℤ) ^ r))
      (alg8LayerInRel p prm) 0 := by
    intro st A_int hA
    refine le_trans (MeasureTheory.measure_mono fun r hr => ?_)
      (alg8InitSend_complete_fixed p prm A_int st A_int ⟨hA, rfl⟩)
    simp only [Set.mem_ofPred_eq] at hr ⊢
    exact fun ⟨h1, h2⟩ => hr ⟨h1, h2.1⟩
  have h := h1.append (alg8LayerReduction_complete p prm)
  dsimp only [algorithm8Reduction]
  simpa only [zero_add] using h

/-- Output commitment `P_B` extracted from an `alg8LayerSpec` transcript. -/
@[expose] def alg8LayerOutCommit {ℓn ℓk r : ℕ} (p : ℕ) {G : Type}
    (τ : Spec.Transcript (alg8LayerSpec ℓn ℓk r p G)) : G :=
  let s1 := alg8RangeStageSpec ℓn ℓk r p G
  let s2 := [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
    reluSumcheckSpec (ℓn + ℓk) (ZMod p) G
  let sp := Spec.Transcript.split s1 s2 (Spec.Transcript.split (s1 ++ s2) [] τ).1
  (Spec.Transcript.split
    [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
    (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) sp.2).1.1

/-- Generator-span condition for a single `alg8LayerSpec` transcript: the prover's commitment
`P_Y` lies in `span(prm.g)`. Verbatim Algorithm 8 does not enforce this condition (see
`alg8_zero_dlog_forgery_prob1` in `ProtocolRefutations.lean`). -/
@[expose] def Alg8LayerInGSpan {ℓn ℓk r : ℕ} (p : ℕ) {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (τ : Spec.Transcript (alg8LayerSpec ℓn ℓk r p G)) : Prop :=
  let s1 := alg8RangeStageSpec ℓn ℓk r p G
  let s2 := [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
    reluSumcheckSpec (ℓn + ℓk) (ZMod p) G
  let spTop := Spec.Transcript.split (s1 ++ s2) [] τ
  let sp := Spec.Transcript.split s1 s2 spTop.1
  let sp1 := Spec.Transcript.split [.prover G (OracleInterface.full G)]
    (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r) sp.1
  let P_Y : G := sp1.1.1
  ∃ y : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_Y = vectorCommit prm.g y

/-- Cryptographic cheating event for `alg8LayerReduction` relative to committed integer matrix
`A_int`: covers cheating in Algorithm 6 (`rpY`) or Algorithm 7 (`ReLUSumcheckCheats`) when `P_Y`
lies in `span(prm.g)`. Commitments outside `span(prm.g)` do not satisfy this predicate. -/
@[expose] def Alg8LayerCryptoCheats {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (P_A : G) (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (τ : Spec.Transcript (alg8LayerSpec ℓn ℓk r p G)) : Prop :=
  let s1 := alg8RangeStageSpec ℓn ℓk r p G
  let s2 := [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
    reluSumcheckSpec (ℓn + ℓk) (ZMod p) G
  let spTop := Spec.Transcript.split (s1 ++ s2) [] τ
  let sp := Spec.Transcript.split s1 s2 spTop.1
  let sp1 := Spec.Transcript.split [.prover G (OracleInterface.full G)]
    (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r) sp.1
  let P_Y : G := sp1.1.1
  let τ_rpY : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r) := sp1.2
  let sp2 := Spec.Transcript.split
    [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
    (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) sp.2
  let s : Fin (ℓn + ℓk) → ZMod p := sp2.1.2.1
  let τ_alg7 : Spec.Transcript (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) := sp2.2
  (∃ y : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_Y = vectorCommit prm.g y) ∧
  ∀ y : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_Y = vectorCommit prm.g y →
    RangeProofIpaCheats prm.rpY P_Y y τ_rpY ∨
    ReLUSumcheckCheats (matrixBoolEquiv ℓn ℓk) prm.toReLU ⟨P_A, P_Y, s⟩
      (matrixVecFunc (matrixIntCast p A_int)) (matrixVecFunc (matrixOfFlat y)) τ_alg7

theorem alg8Stage1_output_sound {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (P_A P_Y : G)
    (τ_rpY : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r))
    (mid : (G × G) × Unit)
    (hvo : (alg8Stage1 p prm).verifier.outputOn P_A
      (Spec.Transcript.append [.prover G (OracleInterface.full G)]
        (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r) (P_Y, ()) τ_rpY) = some mid) :
    mid = ((P_A, P_Y), ()) ∧
    (rangeProofReduction (F := ZMod p) (G := G) prm.rpY).verifier.outputOn P_Y τ_rpY = some () := by
  dsimp only [alg8Stage1, Reduction.append] at hvo
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hvo
  obtain ⟨mid0, hmid0, hrp⟩ := hvo
  have hq0 : (alg8SendY p prm).verifier.outputOn P_A (P_Y, ()) = some ((P_A, P_Y), P_Y) := by
    simp only [alg8SendY, Verifier.outputOn]
    rfl
  rw [hq0, Option.some.injEq] at hmid0
  subst hmid0
  rw [Verifier.outputOn_frame] at hrp
  obtain ⟨u, hu, hmid_eq⟩ := Option.map_eq_some_iff.mp hrp
  cases u
  exact ⟨hmid_eq.symm, hu⟩

theorem alg8Stage2_output_sound {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (P_A P_Y P_B : G)
    (s : Fin (ℓn + ℓk) → ZMod p)
    (τ_alg7 : Spec.Transcript (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G))
    (mid : Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G)
    (hvo : (alg8Stage2 p prm).verifier.outputOn ((P_A, P_Y), ())
      (Spec.Transcript.append
        [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
        (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) (P_B, s, ()) τ_alg7) = some mid) :
    mid = (⟨P_A, P_Y, P_B⟩, ⟨P_A, P_Y, s⟩) ∧
    (reluDualSumcheckReduction (F := ZMod p) (G := G)
      (matrixBoolEquiv ℓn ℓk) prm.toReLU).verifier.outputOn ⟨P_A, P_Y, s⟩ τ_alg7 =
      some ⟨P_A, P_Y, s⟩ := by
  dsimp only [alg8Stage2, Reduction.append] at hvo
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hvo
  obtain ⟨mid0, hmid0, halg7⟩ := hvo
  have hq0 : (alg8SendBSample p prm).verifier.outputOn ((P_A, P_Y), ()) (P_B, s, ()) =
      some (⟨P_A, P_Y, P_B⟩, ⟨P_A, P_Y, s⟩) := by
    simp only [alg8SendBSample, Verifier.outputOn, Spec.Transcript.challenges]
    rfl
  rw [hq0, Option.some.injEq] at hmid0
  subst hmid0
  rw [Verifier.outputOn_frame] at halg7
  obtain ⟨rsOut, hrsOut, hmid_eq⟩ := Option.map_eq_some_iff.mp halg7
  have hrs_eq := reluDualSumcheck_output_preserves (matrixBoolEquiv ℓn ℓk) prm.toReLU
    ⟨P_A, P_Y, s⟩ τ_alg7 rsOut hrsOut
  subst hrs_eq
  exact ⟨hmid_eq.symm, hrsOut⟩

/-- Exact `plainLaw` decomposition of `alg8SendY`. -/
theorem alg8SendY_plainLaw {ℓn ℓk r : ℕ} (p : ℕ) {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (alg8RangeStageSpec ℓn ℓk r p G) α)) :
    plainLaw ((ProverStrategy.split [.prover G (OracleInterface.full G)]
        (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r) ·) <$> P_strat >>=
        runStrategy _ (alg8SendY p prm).verifier.samplers) =
      (plainLaw P_strat).bind fun st0 =>
        (plainLaw (ProverStrategy.split _ _ st0)).bind fun (P_Y, k1) =>
          PMF.pure ((P_Y, ()), k1) := by
  simp only [runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_map,
    _root_.PMF.pure_bind, _root_.PMF.bind_map]
  rfl

/-- Exact `plainLaw` decomposition of `alg8InitSend`. -/
theorem alg8InitSend_plainLaw {ℓn ℓk r : ℕ} (p : ℕ) {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (algorithm8Spec ℓn ℓk r p G) α)) :
    plainLaw ((ProverStrategy.split [.prover G (OracleInterface.full G)]
        (alg8LayerSpec ℓn ℓk r p G) ·) <$> P_strat >>=
        runStrategy _ (alg8InitSend p prm).verifier.samplers) =
      (plainLaw P_strat).bind fun st0 =>
        (plainLaw (ProverStrategy.split _ _ st0)).bind fun (P_A', k0) =>
          PMF.pure ((P_A', ()), k0) := by
  simp only [runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_map,
    _root_.PMF.pure_bind, _root_.PMF.bind_map]
  rfl

/-- Exact `plainLaw` decomposition of `alg8SendBSample`. -/
theorem alg8SendBSample_plainLaw {ℓn ℓk r : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    {α : Type} (P_strat : ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
      ([.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
        reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) α) :
    plainLaw ((ProverStrategy.split
        [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
        (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) ·) <$> pure P_strat >>=
        runStrategy _ (alg8SendBSample p prm).verifier.samplers) =
      (plainLaw (ProverStrategy.split _ _ P_strat)).bind fun (P_B, kB) =>
        (Cslib.Probability.PMF.uniformOfFintype (Fin (ℓn + ℓk) → ZMod p)).bind fun s =>
          (plainLaw (kB s)).bind fun k_rest => PMF.pure ((P_B, s, ()), k_rest) := by
  simp only [alg8SendBSample, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    plainLaw_map, _root_.PMF.pure_bind, _root_.PMF.bind_map, _root_.PMF.bind_bind,
    Cslib.ProbComp.eval_uniform]
  rfl

/-- Appending the two parts of `alg8Stage1` matches `(alg8Stage1 p prm).verifier`. -/
theorem alg8Stage1_outputOn_append_eq {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (P_A P_Y : G) (τ_rp : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r)) :
    ((alg8SendY p prm).verifier.append (Reduction.frame
      (Ctx := G × G) (WCtx := Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
      (rangeProofReduction (F := ZMod p) (G := G) prm.rpY)).verifier).outputOn P_A
      (Spec.Transcript.append [.prover G (OracleInterface.full G)]
        (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r) (P_Y, ()) τ_rp) =
    (alg8Stage1 p prm).verifier.outputOn P_A
      (Spec.Transcript.append [.prover G (OracleInterface.full G)]
        (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r) (P_Y, ()) τ_rp) :=
  rfl

/-- Appending the two parts of `alg8Stage2` matches `(alg8Stage2 p prm).verifier`. -/
theorem alg8Stage2_outputOn_append_eq {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (mid : (G × G) × Unit) (P_B : G) (s : Fin (ℓn + ℓk) → ZMod p)
    (τ_alg7 : Spec.Transcript (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G)) :
    ((alg8SendBSample p prm).verifier.append (Reduction.frame
      (Ctx := Alg8OutStmt G) (WCtx := Alg8OutWit ℓn ℓk)
      (reluDualSumcheckReduction (matrixBoolEquiv ℓn ℓk) prm.toReLU)).verifier).outputOn mid
      (Spec.Transcript.append
        [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
        (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) (P_B, s, ()) τ_alg7) =
    (alg8Stage2 p prm).verifier.outputOn mid
      (Spec.Transcript.append
        [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
        (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) (P_B, s, ()) τ_alg7) :=
  rfl

/-- Extracting `P_Y = mid.1.2` from an accepting `alg8Stage1` transcript. -/
theorem alg8Stage1_mid_pY {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (P_A : G) (τ₁ : Spec.Transcript (alg8RangeStageSpec ℓn ℓk r p G))
    (mid : (G × G) × Unit)
    (hvo : (alg8Stage1 p prm).verifier.outputOn P_A τ₁ = some mid) :
    (Spec.Transcript.split [.prover G (OracleInterface.full G)]
      (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r) τ₁).1.1 = mid.1.2 := by
  rcases τ₁ with ⟨P_Y, τ_rp⟩
  have hs := (alg8Stage1_output_sound p prm P_A P_Y τ_rp mid hvo).1
  rw [hs]
  rfl

/-- Unfolding `Alg8LayerInGSpan` on an appended `(τ₁, τ₂, ())` transcript. -/
theorem alg8LayerInGSpan_append_iff {ℓn ℓk r : ℕ} (p : ℕ) {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (τ₁ : Spec.Transcript (alg8RangeStageSpec ℓn ℓk r p G))
    (P_B : G) (s : Fin (ℓn + ℓk) → ZMod p)
    (τ_alg7 : Spec.Transcript (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G)) :
    Alg8LayerInGSpan p prm
      (Spec.Transcript.append (alg8RangeStageSpec ℓn ℓk r p G ++
        ([.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
          reluSumcheckSpec (ℓn + ℓk) (ZMod p) G)) []
        (Spec.Transcript.append (alg8RangeStageSpec ℓn ℓk r p G)
          ([.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
            reluSumcheckSpec (ℓn + ℓk) (ZMod p) G)
          τ₁ (Spec.Transcript.append
            [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
            (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) (P_B, s, ()) τ_alg7)) ()) ↔
      let sp1 := Spec.Transcript.split [.prover G (OracleInterface.full G)]
        (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r) τ₁
      ∃ y : Fin (2 ^ (ℓn + ℓk)) → ZMod p, sp1.1.1 = vectorCommit prm.g y := by
  simp only [Alg8LayerInGSpan, Spec.Transcript.split_append]

/-- Unfolding `Alg8LayerCryptoCheats` on an appended `(τ₁, τ₂, ())` transcript. -/
theorem alg8LayerCryptoCheats_append_iff {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (P_A : G) (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (τ₁ : Spec.Transcript (alg8RangeStageSpec ℓn ℓk r p G))
    (P_B : G) (s : Fin (ℓn + ℓk) → ZMod p)
    (τ_alg7 : Spec.Transcript (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G)) :
    Alg8LayerCryptoCheats p prm P_A A_int
      (Spec.Transcript.append (alg8RangeStageSpec ℓn ℓk r p G ++
        ([.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
          reluSumcheckSpec (ℓn + ℓk) (ZMod p) G)) []
        (Spec.Transcript.append (alg8RangeStageSpec ℓn ℓk r p G)
          ([.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
            reluSumcheckSpec (ℓn + ℓk) (ZMod p) G)
          τ₁ (Spec.Transcript.append
            [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
            (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) (P_B, s, ()) τ_alg7)) ()) ↔
      let sp1 := Spec.Transcript.split [.prover G (OracleInterface.full G)]
        (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r) τ₁
      let P_Y := sp1.1.1
      (∃ y : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_Y = vectorCommit prm.g y) ∧
      ∀ y : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_Y = vectorCommit prm.g y →
        RangeProofIpaCheats prm.rpY P_Y y sp1.2 ∨
        ReLUSumcheckCheats (matrixBoolEquiv ℓn ℓk) prm.toReLU ⟨P_A, P_Y, s⟩
          (matrixVecFunc (matrixIntCast p A_int)) (matrixVecFunc (matrixOfFlat y)) τ_alg7 := by
  simp only [Alg8LayerCryptoCheats, Spec.Transcript.split_append]

/-- Output characterization for `algorithm8Reduction` on `(P_A, ())` prepended to `τ_layer`. -/
theorem algorithm8Reduction_outputOn_cons {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (P_A : G) (τ_layer : Spec.Transcript (alg8LayerSpec ℓn ℓk r p G)) :
    (algorithm8Reduction p prm).verifier.outputOn () (P_A, τ_layer) =
      (alg8LayerReduction p prm).verifier.outputOn P_A τ_layer := by
  dsimp only [algorithm8Reduction, Reduction.append]
  rw [outputOn_append]
  dsimp only [Spec.Transcript.split]
  have hq0 : (alg8InitSend p prm).verifier.outputOn () (P_A, ()) = some P_A := rfl
  rw [hq0, Option.bind_some]

/-- An accepting `alg8LayerReduction` transcript outputs `out.pB = alg8LayerOutCommit p τ`. -/
theorem alg8LayerReduction_outputOn_pB {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (P_A : G)
    (τ : Spec.Transcript (alg8LayerSpec ℓn ℓk r p G)) (out : Alg8OutStmt G)
    (hvo : (alg8LayerReduction p prm).verifier.outputOn P_A τ = some out) :
    out.pB = alg8LayerOutCommit p τ := by
  dsimp only [alg8LayerReduction, Reduction.append] at hvo
  rw [outputOn_append, Option.bind_eq_some_iff] at hvo
  obtain ⟨mid12, hmid12, hchk⟩ := hvo
  rw [Verifier.outputOn_pureCheckReduction] at hchk
  split_ifs at hchk
  rw [Option.some.injEq] at hchk; subst hchk
  rw [outputOn_append, Option.bind_eq_some_iff] at hmid12
  obtain ⟨mid1, _, hvo2⟩ := hmid12
  let s1 := alg8RangeStageSpec ℓn ℓk r p G
  let s2 := [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
    reluSumcheckSpec (ℓn + ℓk) (ZMod p) G
  let sp := Spec.Transcript.split s1 s2 (Spec.Transcript.split (s1 ++ s2) [] τ).1
  have hτ2 : Spec.Transcript.append
      [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
      (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) (sp.2.1, sp.2.2.1, ()) sp.2.2.2 = sp.2 := rfl
  rw [← hτ2] at hvo2
  have hsnd := alg8Stage2_output_sound p prm mid1.1.1 mid1.1.2 sp.2.1 sp.2.2.1 sp.2.2.2 mid12 hvo2
  rw [hsnd.1]; rfl

/-- Characterization of `Alg8LayerInGSpan` via the output commitment `out.pY` for any
accepting `alg8LayerReduction` transcript. -/
theorem alg8LayerReduction_outputOn_inGSpan_iff {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (P_A : G)
    (τ : Spec.Transcript (alg8LayerSpec ℓn ℓk r p G)) (out : Alg8OutStmt G)
    (hvo : (alg8LayerReduction p prm).verifier.outputOn P_A τ = some out) :
    Alg8LayerInGSpan p prm τ ↔
      ∃ y : Fin (2 ^ (ℓn + ℓk)) → ZMod p, out.pY = vectorCommit prm.g y := by
  dsimp only [alg8LayerReduction, Reduction.append] at hvo
  rw [outputOn_append, Option.bind_eq_some_iff] at hvo
  obtain ⟨mid12, hmid12, hchk⟩ := hvo
  rw [Verifier.outputOn_pureCheckReduction] at hchk
  split_ifs at hchk
  rw [Option.some.injEq] at hchk; subst hchk
  rw [outputOn_append, Option.bind_eq_some_iff] at hmid12
  obtain ⟨mid1, hvo1, hvo2⟩ := hmid12
  let s1 := alg8RangeStageSpec ℓn ℓk r p G
  let s2 := [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
    reluSumcheckSpec (ℓn + ℓk) (ZMod p) G
  let spTop := Spec.Transcript.split (s1 ++ s2) [] τ
  let sp := Spec.Transcript.split s1 s2 spTop.1
  let sp1 := Spec.Transcript.split [.prover G (OracleInterface.full G)]
    (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r) sp.1
  have hτ1 : Spec.Transcript.append [.prover G (OracleInterface.full G)]
      (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r) sp1.1 sp1.2 = sp.1 := rfl
  rw [← hτ1] at hvo1
  have hsnd1 := (alg8Stage1_output_sound p prm P_A sp1.1.1 sp1.2 mid1 hvo1).1
  have hτ2 : Spec.Transcript.append
      [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
      (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) (sp.2.1, sp.2.2.1, ()) sp.2.2.2 = sp.2 := rfl
  rw [← hτ2] at hvo2
  have hsnd2 := (alg8Stage2_output_sound p prm mid1.1.1 mid1.1.2 sp.2.1 sp.2.2.1 sp.2.2.2 mid12
    hvo2).1
  have hpy : mid12.1.pY = sp1.1.1 := by rw [hsnd2, hsnd1]
  change Alg8LayerInGSpan p prm τ ↔
    ∃ y : Fin (2 ^ (ℓn + ℓk)) → ZMod p, mid12.1.pY = vectorCommit prm.g y
  rw [hpy]; rfl

/-- Shared arithmetic bridge for Algorithm 8: if `P_Y = vectorCommit prm.g y` with every entry of
`y` in `[0, 2^r)`, `(matrixVecFunc A_p) b ^ 2 = (matrixVecFunc (matrixOfFlat y)) b ^ 2`, and
`2 • P_B = P_A + P_Y`, then `P_B = matrixCommit prm.g (matrixIntCast p (matrixReLU A_int))`. -/
theorem alg8_relu_commit_of_range {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hp2 : 2 < p) (hr : 2 ^ r - 1 ≤ (p - 1) / 2)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (P_A P_Y P_B : G)
    (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (hPA : P_A = matrixCommit prm.g (matrixIntCast p A_int))
    (hA_sym : ∀ i j, A_int i j ∈ symmetricResidueSet p)
    (y : Fin (2 ^ (ℓn + ℓk)) → ZMod p) (hPY : P_Y = vectorCommit prm.g y)
    (hy_range : ∀ j : Fin (2 ^ (ℓn + ℓk)), ∃ x : ℕ, x < 2 ^ r ∧ y j = (x : ZMod p))
    (hsq : ∀ b : Fin (ℓn + ℓk) → Bool,
      matrixVecFunc (matrixIntCast p A_int) b ^ 2 = matrixVecFunc (matrixOfFlat y) b ^ 2)
    (h2P : (2 : ZMod p) • P_B = P_A + P_Y) :
    P_B = matrixCommit prm.g (matrixIntCast p (matrixReLU A_int)) := by
  choose valsY hvalsY_lt hvalsY_eq using hy_range
  let Y_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ := matrixOfFlat fun j => (valsY j : ℤ)
  have hY_cast : matrixFlatFun (matrixIntCast p Y_int) = y := by
    funext j; rw [matrixFlatFun_intCast]
    have hf : matrixFlatFun Y_int j = (valsY j : ℤ) :=
      congrFun (matrixFlatFun_ofFlat fun k => (valsY k : ℤ)) j
    rw [hf, Int.cast_natCast]; exact (hvalsY_eq j).symm
  have hY_matrix : matrixOfFlat y = matrixIntCast p Y_int :=
    matrixFlatFun_inj (by rw [matrixFlatFun_ofFlat, hY_cast])
  have h2_ne : (2 : ZMod p) ≠ 0 := fun hz => by
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have hinv2 : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2_ne
  have hY_range_int : ∀ i j, 0 ≤ Y_int i j ∧ Y_int i j < (2 : ℤ) ^ r := fun i j => by
    let jFlat := matrixSumBoolEquiv ℓn ℓk
      (Sum.elim ((bitsToFin ℓn).symm i) ((bitsToFin ℓk).symm j))
    change 0 ≤ (valsY jFlat : ℤ) ∧ (valsY jFlat : ℤ) < (2 : ℤ) ^ r
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast hvalsY_lt jFlat⟩
  have hsq_int : ∀ i j, (matrixIntCast p A_int) i j ^ 2 = (Y_int i j : ZMod p) ^ 2 := by
    intro i j
    let bSum := Sum.elim ((bitsToFin ℓn).symm i) ((bitsToFin ℓk).symm j)
    have hsqb := hsq (bSum ∘ finSumFinEquiv.symm)
    rw [hY_matrix] at hsqb
    simpa only [matrixVecFunc_apply, matrixFunc_apply, bSum, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Equiv.apply_symm_apply, matrixIntCast_entry] using hsqb
  let B'_p : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p) :=
    Matrix.of fun i j => (2 : ZMod p)⁻¹ * ((A_int i j : ZMod p) + (Y_int i j : ZMod p))
  have hdouble :
      ∀ i j, 2 * B'_p i j = (matrixIntCast p A_int) i j + (Y_int i j : ZMod p) := by
    intro i j; dsimp only [B'_p, matrixIntCast_entry]
    calc 2 * ((2 : ZMod p)⁻¹ * ((A_int i j : ZMod p) + (Y_int i j : ZMod p)))
        = ((2 : ZMod p)⁻¹ * 2) * ((A_int i j : ZMod p) + (Y_int i j : ZMod p)) := by ring
      _ = (A_int i j : ZMod p) + (Y_int i j : ZMod p) := by rw [hinv2, one_mul]
  have halg8 := algorithm8_relu_correctness hp.out hp2 hr (matrixIntCast p A_int) B'_p Y_int
    hY_range_int hsq_int hdouble
  have hB'_cast : B'_p = matrixIntCast p (matrixReLU A_int) := by
    ext i j; have hij := halg8 i j
    rw [matrixIntCast_entry, symRep_intCast_of_mem hp.out hp2 (hA_sym i j)] at hij
    have hinj : B'_p i j = (symRep (B'_p i j) : ZMod p) :=
      (ZMod.coe_valMinAbs (B'_p i j)).symm
    rw [hinj, hij]; rfl
  have hmul : P_B = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • P_B) := by
    rw [smul_smul, hinv2, one_smul]
  rw [hmul, h2P, hPA, hPY, ← hY_cast, matrixCommit_def, matrixCommit_def]
  rw [← hB'_cast, ← vectorCommit_add, ← vectorCommit_smul]; congr 1

/-- Construct a full `alg8LayerSpec` transcript from `P_Y`, `τ_rpY`, `P_B`, `s`, and `τ_alg7`. -/
@[expose] def mkAlg8LayerTranscript {ℓn ℓk r : ℕ} (p : ℕ) {G : Type}
    (P_Y : G) (τ_rpY : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r))
    (P_B : G) (s : Fin (ℓn + ℓk) → ZMod p)
    (τ_alg7 : Spec.Transcript (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G)) :
    Spec.Transcript (alg8LayerSpec ℓn ℓk r p G) :=
  let s1 := alg8RangeStageSpec ℓn ℓk r p G
  let s2 := [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
    reluSumcheckSpec (ℓn + ℓk) (ZMod p) G
  Spec.Transcript.append (s1 ++ s2) []
    (Spec.Transcript.append s1 s2
      (Spec.Transcript.append [.prover G (OracleInterface.full G)]
        (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r) (P_Y, ()) τ_rpY)
      (Spec.Transcript.append
        [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
        (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) (P_B, s, ()) τ_alg7))
    ()

/-- Accepting output characterization for `alg8LayerReduction` on `mkAlg8LayerTranscript`. -/
theorem alg8Layer_outputOn_split {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (P_A P_Y : G)
    (τ_rpY : Spec.Transcript (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r))
    (P_B : G) (s : Fin (ℓn + ℓk) → ZMod p)
    (τ_alg7 : Spec.Transcript (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G))
    (out : Alg8OutStmt G)
    (hvo : (alg8LayerReduction p prm).verifier.outputOn P_A
      (mkAlg8LayerTranscript p P_Y τ_rpY P_B s τ_alg7) = some out) :
    out = ⟨P_A, P_Y, P_B⟩ ∧
    (rangeProofReduction (F := ZMod p) (G := G) prm.rpY).verifier.outputOn P_Y τ_rpY = some () ∧
    (reluDualSumcheckReduction (F := ZMod p) (G := G)
      (matrixBoolEquiv ℓn ℓk) prm.toReLU).verifier.outputOn ⟨P_A, P_Y, s⟩ τ_alg7 =
      some ⟨P_A, P_Y, s⟩ ∧
    (2 : ZMod p) • P_B = P_A + P_Y := by
  dsimp only [mkAlg8LayerTranscript, alg8LayerReduction, Reduction.append] at hvo
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hvo
  obtain ⟨mid12, hmid12, hchk⟩ := hvo
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hmid12
  obtain ⟨mid1, hmid1, hmid2⟩ := hmid12
  have hs1 := alg8Stage1_output_sound p prm P_A P_Y τ_rpY mid1 hmid1
  rcases hs1 with ⟨rfl, hrp⟩
  have hs2 := alg8Stage2_output_sound p prm P_A P_Y P_B s τ_alg7 mid12 hmid2
  rcases hs2 with ⟨rfl, halg7⟩
  classical
  rw [Verifier.outputOn_pureCheckReduction] at hchk
  split_ifs at hchk with hdec
  rw [Option.some.injEq] at hchk
  subst hchk
  rw [decide_eq_true_eq] at hdec
  exact ⟨rfl, hrp, halg7, hdec⟩

/-- Leaf index type for Algorithm 8's Stage-1 (`RangeProofTranscriptTree`) subtree. -/
@[reducible, expose] def Alg8Stage1LeafIdx (ℓn ℓk r : ℕ) : Type :=
  Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * r)) ×
  Fin (2 ^ (ℓn + ℓk) + 2) ×
  Bool × (Fin (Nat.clog 2 (2 ^ (ℓn + ℓk))) → Fin 4) ×
  Bool × (Fin (Nat.clog 2 (2 ^ (ℓn + ℓk) * r)) → Fin 4)

/-- Canonical nonempty inhabitant of `Alg8Stage1LeafIdx`. -/
@[expose] def Alg8Stage1LeafIdx.default (ℓn ℓk r : ℕ) : Alg8Stage1LeafIdx ℓn ℓk r :=
  (⟨0, Nat.pow_pos (by decide)⟩, ⟨0, Nat.succ_pos _⟩, false, fun _ => 0, false, fun _ => 0)

/-- Stage-2 subtree of Algorithm 8 at a Stage-1 leaf: commitment `P_B`, challenge grid `pts` along
the `(ℓn + ℓk)` boolean coordinates, and a `ReLUSumcheckTranscriptTree` at each grid point. -/
structure Alg8Stage2Node (ℓn ℓk p : ℕ) (G : Type) where
  /-- Prover's committed output `P_B`. -/
  pB : G
  /-- Two distinct challenge coordinates `pts i 0 ≠ pts i 1` for `i : Fin (ℓn + ℓk)`. -/
  pts : Fin (ℓn + ℓk) → Fin 2 → ZMod p
  /-- Algorithm 7 transcript tree at each grid point `σ : Fin (ℓn + ℓk) → Fin 2`. -/
  alg7 : (Fin (ℓn + ℓk) → Fin 2) → ReLUSumcheckTranscriptTree (ℓn + ℓk) (ZMod p) G

/-- Full leaf index type of `Alg8LayerTranscriptTree`. -/
@[reducible, expose] def Alg8LayerLeafIdx (ℓn ℓk r : ℕ) : Type :=
  Alg8Stage1LeafIdx ℓn ℓk r × (Fin (ℓn + ℓk) → Fin 2) ×
  (Fin (ℓn + ℓk) → Fin 4) × Bool × (Fin (ℓn + ℓk) → Fin 4) × Bool × (Fin (ℓn + ℓk) → Fin 4)

/-- Canonical nonempty inhabitant of `Alg8LayerLeafIdx`. -/
@[expose] def Alg8LayerLeafIdx.default (ℓn ℓk r : ℕ) : Alg8LayerLeafIdx ℓn ℓk r :=
  (Alg8Stage1LeafIdx.default ℓn ℓk r, fun _ => 0, fun _ => 0, false, fun _ => 0, false, fun _ => 0)

/-- Transcript tree for `alg8LayerReduction`: a root commitment `P_Y`, Stage-1 Algorithm 6
`RangeProofTranscriptTree`, and at every Stage-1 leaf a Stage-2 `Alg8Stage2Node` grid of
Algorithm 7 `ReLUSumcheckTranscriptTree`s. -/
structure Alg8LayerTranscriptTree (ℓn ℓk r p : ℕ) (G : Type) where
  /-- Prover's committed absolute-value matrix `P_Y`. -/
  pY : G
  /-- Stage-1 Algorithm 6 range-proof transcript tree on `P_Y`. -/
  rpY : RangeProofTranscriptTree (2 ^ (ℓn + ℓk)) r (ZMod p) G
  /-- Stage-2 subtree for each Stage-1 leaf. -/
  stage2 : Alg8Stage1LeafIdx ℓn ℓk r → Alg8Stage2Node ℓn ℓk p G

/-- Challenge validity predicate for `Alg8LayerTranscriptTree`. -/
@[expose] def Alg8LayerTranscriptTree.ValidChallenges {ℓn ℓk r p : ℕ} {G : Type}
    (tr : Alg8LayerTranscriptTree ℓn ℓk r p G) : Prop :=
  tr.rpY.ValidChallenges ∧
  ∀ idx₁, (∀ i, (tr.stage2 idx₁).pts i 0 ≠ (tr.stage2 idx₁).pts i 1) ∧
    ∀ σ, ((tr.stage2 idx₁).alg7 σ).ValidChallenges

/-- Concrete `Spec.Transcript (alg8LayerSpec ℓn ℓk r p G)` at `leaf`. -/
@[expose] def Alg8LayerTranscriptTree.transcriptAt {ℓn ℓk r p : ℕ} {G : Type}
    (tr : Alg8LayerTranscriptTree ℓn ℓk r p G) (leaf : Alg8LayerLeafIdx ℓn ℓk r) :
    Spec.Transcript (alg8LayerSpec ℓn ℓk r p G) :=
  let (iy, iz, s₁, p₁, s₂, p₂) := leaf.1
  let σ := leaf.2.1
  let (q, sA, pA, sY, pY) := leaf.2.2
  let node2 := tr.stage2 leaf.1
  mkAlg8LayerTranscript p tr.pY (tr.rpY.transcriptAt iy iz s₁ p₁ s₂ p₂)
    node2.pB (fun i => node2.pts i (σ i)) ((node2.alg7 σ).transcriptAt q sA pA sY pY)

/-- Characterization of `Alg8LayerCryptoCheats` on `Alg8LayerTranscriptTree.transcriptAt`. -/
theorem alg8LayerCryptoCheats_transcriptAt_iff {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (P_A : G) (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (tr : Alg8LayerTranscriptTree ℓn ℓk r p G) (leaf : Alg8LayerLeafIdx ℓn ℓk r) :
    Alg8LayerCryptoCheats p prm P_A A_int (tr.transcriptAt leaf) ↔
      let (iy, iz, s₁, p₁, s₂, p₂) := leaf.1
      let σ := leaf.2.1
      let (q, sA, pA, sY, pY) := leaf.2.2
      let node2 := tr.stage2 leaf.1
      (∃ y : Fin (2 ^ (ℓn + ℓk)) → ZMod p, tr.pY = vectorCommit prm.g y) ∧
      ∀ y : Fin (2 ^ (ℓn + ℓk)) → ZMod p, tr.pY = vectorCommit prm.g y →
        RangeProofIpaCheats prm.rpY tr.pY y (tr.rpY.transcriptAt iy iz s₁ p₁ s₂ p₂) ∨
        ReLUSumcheckCheats (matrixBoolEquiv ℓn ℓk) prm.toReLU
          ⟨P_A, tr.pY, fun i => node2.pts i (σ i)⟩
          (matrixVecFunc (matrixIntCast p A_int)) (matrixVecFunc (matrixOfFlat y))
          ((node2.alg7 σ).transcriptAt q sA pA sY pY) := by
  simp only [Alg8LayerCryptoCheats, Alg8LayerTranscriptTree.transcriptAt,
    mkAlg8LayerTranscript, Spec.Transcript.split_append]

end Papers.arxiv_2505_17623
