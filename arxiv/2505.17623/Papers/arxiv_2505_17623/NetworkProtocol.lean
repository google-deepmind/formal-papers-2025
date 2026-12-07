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
public import Papers.arxiv_2505_17623.NetworkBase
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Modular Interactive Neural-Network Verification Protocol (Section 3.3)

Formalizes Section 3.3 (`main.tex:502-506`) as an arbitrary-depth composable
`Cslib.Interactive.Reduction` over `FixedPointNetwork t s batch d_in d_out`:
* **`NetworkParams`, `networkLayerReduction`, `networkReduction`**: stitches layer commitments so
  every layer's output commitment `P_{C'}` or `P_B` becomes the next layer's input commitment;
* **Completeness (`networkLayerReduction_complete`, `networkReduction_complete`)**: zero-error
  acceptance of `evalNetwork net X_in` under `HonestNetworkInRange t s p r batch net X_in`;
* **Span-conditional computable extraction & DLog bridge (`networkLayerExtractOfSpan`,
  `networkLayerReduction_sound_of_inGSpan`, `networkExtractOfSpan`,
  `networkReduction_sound_of_inGSpan`, `networkCryptoCheatsExtract`,
  `networkCryptoCheats_tree_implies_dlogRel`)**: under `NetworkLayerSpanWitness.Valid`, any
  accepting `NetworkLayerTranscriptTree` / `NetworkTranscriptTree` yields either honest output
  commitments at every leaf or an explicit discrete-log relation `NetworkDLogRelTuple`;
* **Per-layer communication & `Spec` round counts (`networkLayerCommElems`, `networkCommElems`,
  `specProverRounds_networkLayerSpec`, `specProverRounds_networkSpec`)**.
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.Interactive Cslib.Probability Cslib.OracleSpec
open scoped ENNReal Cslib

/-! ### Composable Neural-Network Parameters, Protocol Spec, and Reduction -/

/-- Chain of layer cryptographic parameters matching a `FixedPointNetwork t s batch d_in d_out`
from input commitment generator `g_in` to output commitment generator `g_out`, where each layer's
output generator coincides with the subsequent layer's input generator (`main.tex:505`). -/
inductive NetworkParams (t s r batch : ℕ) {G : Type} :
    ∀ {d_in d_out : ℕ},
      FixedPointNetwork t s batch d_in d_out →
      (Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G) →
      (Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G) → Type where
  /-- Empty identity network preserves the commitment generator `g`. -/
  | nil {d : ℕ}
      (g : Fin (2 ^ (Nat.clog 2 d + Nat.clog 2 batch)) → G) :
      NetworkParams t s r batch .nil g g
  /-- Fixed-point `MatMul + Round` layer (Algorithm 1) whose output generator `prm.gC` matches
  the input generator of `restPrms`. -/
  | consMatMul {d_in d_mid d_out : ℕ}
      {W : Matrix (Fin d_mid) (Fin d_in) ℤ}
      {rest : FixedPointNetwork t s batch d_mid d_out}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
      (prm : Alg1Params (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t G)
      (restPrms : NetworkParams t s r batch rest prm.gC g_out) :
      NetworkParams t s r batch (.consMatMul W rest) prm.gB g_out
  /-- Element-wise `ReLU` layer (Algorithm 8) sharing generator `prm.g` with `restPrms`. -/
  | consReLU {d_in d_out : ℕ}
      {rest : FixedPointNetwork t s batch d_in d_out}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
      (prm : Alg8Params (Nat.clog 2 d_in) (Nat.clog 2 batch) r G)
      (restPrms : NetworkParams t s r batch rest prm.g g_out) :
      NetworkParams t s r batch (.consReLU rest) prm.g g_out

/-- Nonzero-generator condition across all layer output commitments of `NetworkParams`. -/
@[expose] def NetworkParams.HasNonzeroGen {t s r batch : ℕ} {G : Type} [Zero G] :
    ∀ {d_in d_out : ℕ}
      {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G},
      NetworkParams t s r batch net g_in g_out → Prop
  | _, _, _, _, _, .nil _ => True
  | _, _, _, _, _, .consMatMul prm restPrms => (∃ i, prm.gC i ≠ 0) ∧ restPrms.HasNonzeroGen
  | _, _, _, _, _, .consReLU prm restPrms => (∃ i, prm.g i ≠ 0) ∧ restPrms.HasNonzeroGen

/-- Interactive protocol specification of `networkLayerReduction` for a `FixedPointNetwork`. -/
@[reducible, expose] def networkLayerSpec (t s p r batch : ℕ) {G : Type} :
    ∀ {d_in d_out : ℕ}, FixedPointNetwork t s batch d_in d_out → Spec
  | _, _, .nil => []
  | d_in, _, .consMatMul (d_mid := d_mid) _ rest =>
      alg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t p G ++
        networkLayerSpec t s p r batch (G := G) rest
  | d_in, _, .consReLU rest =>
      alg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G ++
        networkLayerSpec t s p r batch (G := G) rest

/-- Full interactive protocol specification of `networkReduction` (`main.tex:502-506`),
prepending the prover's initial input commitment `P_in`. -/
@[reducible, expose] def networkSpec (t s p r batch : ℕ)
    {d_in d_out : ℕ} {G : Type} (net : FixedPointNetwork t s batch d_in d_out) : Spec :=
  [.prover G (OracleInterface.full G)] ++ networkLayerSpec t s p r batch net (G := G)

/-- Adaptation of `alg1LayerReduction` for a `consMatMul` network layer. -/
@[expose] noncomputable def matMulStepReduction {d_in d_mid s t batch : ℕ} (p : ℕ)
    [hp : Fact p.Prime] {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (W : Matrix (Fin d_mid) (Fin d_in) ℤ)
    (prm : Alg1Params (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (alg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t p G)
      G (Matrix (Fin (2 ^ Nat.clog 2 d_in)) (Fin (2 ^ Nat.clog 2 batch)) ℤ)
      G (Matrix (Fin (2 ^ Nat.clog 2 d_mid)) (Fin (2 ^ Nat.clog 2 batch)) ℤ) :=
  netMapIO
    (fun P_X => (matrixCommit prm.gA (matrixIntCast p (padMatrix W)), P_X))
    (fun X_pad => ⟨padMatrix W, X_pad⟩)
    (fun out => out.pC')
    (fun wit => wit.cPrimeInt)
    (alg1LayerReduction p prm)

/-- Adaptation of `alg8LayerReduction` for a `consReLU` network layer. -/
@[expose] noncomputable def reluStepReduction {d_in r batch : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params (Nat.clog 2 d_in) (Nat.clog 2 batch) r G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (alg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G)
      G (Matrix (Fin (2 ^ Nat.clog 2 d_in)) (Fin (2 ^ Nat.clog 2 batch)) ℤ)
      G (Matrix (Fin (2 ^ Nat.clog 2 d_in)) (Fin (2 ^ Nat.clog 2 batch)) ℤ) :=
  netMapIO id id (fun out => out.pB) (fun wit => wit.bInt) (alg8LayerReduction p prm)

/-- Composable **modular neural-network layer reduction** (`main.tex:502-506`): given an initial
commitment `P_in` to padded input `padMatrix X_in`, executes each `MatMul+Round` (Algorithm 1) and
`ReLU` (Algorithm 8) layer sequentially, passing each layer's output commitment directly as the next
layer's input commitment. -/
@[expose] noncomputable def networkLayerReduction {t s p r batch : ℕ} [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] :
    ∀ {d_in d_out : ℕ} {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G},
      NetworkParams t s r batch net g_in g_out →
      Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
        (networkLayerSpec t s p r batch net (G := G))
        G (Matrix (Fin (2 ^ Nat.clog 2 d_in)) (Fin (2 ^ Nat.clog 2 batch)) ℤ)
        G (Matrix (Fin (2 ^ Nat.clog 2 d_out)) (Fin (2 ^ Nat.clog 2 batch)) ℤ)
  | _, _, _, _, _, .nil _ => pureCheckReduction id id (fun _ => true)
  | _, _, _, _, _, .consMatMul (W := W) prm restPrms =>
      (matMulStepReduction p W prm).append (networkLayerReduction restPrms)
  | _, _, _, _, _, .consReLU prm restPrms =>
      (reluStepReduction p prm).append (networkLayerReduction restPrms)

/-- Initial prover input commitment message `P_in` for `networkReduction`. -/
@[expose] noncomputable def networkInitSend {batch d_in : ℕ} (p : ℕ)
    {G : Type} [AddCommMonoid G] [Module (ZMod p) G]
    (g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      [.prover G (OracleInterface.full G)]
      Unit (Matrix (Fin d_in) (Fin batch) ℤ)
      G (Matrix (Fin (2 ^ Nat.clog 2 d_in)) (Fin (2 ^ Nat.clog 2 batch)) ℤ) where
  prover _ X_in :=
    let X_pad := padMatrix X_in
    let P_in := matrixCommit g_in (matrixIntCast p X_pad)
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty _ from pure (P_in, P_in, X_pad))
  verifier :=
    { samplers := ()
      decide := fun _ _ => do
        let P_in : G ← Cslib.OracleComp.query
          (spec := Cslib.OracleSpec.empty ⊕ₒ Spec.msgSpec [.prover G (OracleInterface.full G)])
          (.inr (.inl ()))
        return some P_in }

/-- Full **modular neural-network verification reduction** (`main.tex:502-506`): prover commits
to `padMatrix X_in` under `g_in` and executes `networkLayerReduction prms`. -/
@[expose] noncomputable def networkReduction {t s p r batch : ℕ} [hp : Fact p.Prime]
    {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {net : FixedPointNetwork t s batch d_in d_out}
    {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prms : NetworkParams t s r batch net g_in g_out) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (networkSpec t s p r batch net (G := G))
      Unit (Matrix (Fin d_in) (Fin batch) ℤ)
      G (Matrix (Fin (2 ^ Nat.clog 2 d_out)) (Fin (2 ^ Nat.clog 2 batch)) ℤ) :=
  (networkInitSend p g_in).append (networkLayerReduction prms)

/-! ### Completeness of Modular Neural-Network Verification -/

/-- **Completeness of `networkLayerReduction` (Section 3.3, `main.tex:502-506`)**: whenever
`P_in` honestly commits to `padMatrix X_in` under `g_in` and `HonestNetworkInRange` holds for
`X_in`, honest layer-by-layer execution succeeds with `0` error and outputs the commitment to
`padMatrix (evalNetwork net X_in)` under `g_out`. -/
theorem networkLayerReduction_complete {t s p r batch : ℕ} [hp : Fact p.Prime]
    (hs : 1 ≤ s) :
    ∀ {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
      {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
      (prms : NetworkParams t s r batch net g_in g_out)
      (X_in : Matrix (Fin d_in) (Fin batch) ℤ),
      HonestNetworkInRange t s p r batch net X_in →
      (networkLayerReduction (p := p) prms).Complete World.plain
        (fun P_in X_pad =>
          P_in = matrixCommit g_in (matrixIntCast p (padMatrix X_in)) ∧ X_pad = padMatrix X_in)
        (fun P_out Y_pad =>
          P_out = matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork net X_in))) ∧
          Y_pad = padMatrix (evalNetwork net X_in))
        0 := by
  intro d_in d_out G _ _ net g_in g_out prms
  induction prms with
  | nil g =>
    intro X_in _
    dsimp only [networkLayerReduction]
    rw [evalNetwork_nil]
    exact pureCheckReduction_complete fun P_in X_pad h => ⟨rfl, h⟩
  | @consMatMul d_in d_mid d_out W rest g_out prm restPrms ih =>
    intro X_in hvalid
    obtain ⟨hfp, hrest⟩ := hvalid
    have hstep : (matMulStepReduction p W prm).Complete World.plain
        (fun P_in X_pad =>
          P_in = matrixCommit prm.gB (matrixIntCast p (padMatrix X_in)) ∧ X_pad = padMatrix X_in)
        (fun P_mid X_mid_pad =>
          P_mid = matrixCommit prm.gC (matrixIntCast p (padMatrix (matrixRoundOp s (W * X_in)))) ∧
          X_mid_pad = padMatrix (matrixRoundOp s (W * X_in)))
        0 := by
      refine netMapIO_complete ?_ ?_ (alg1LayerReduction_complete_fixed p hs prm
        ⟨padMatrix W, padMatrix X_in⟩)
      · intro P_in X_pad ⟨hP, hX⟩
        refine ⟨⟨rfl, hP.trans (by rw [hX]), ?_⟩, ?_⟩
        · rw [hX, ← padMatrix_mul]
          exact isFixedPoint_padMatrix hfp
        · rw [hX]
      · intro out wit ⟨hout, hA, hB⟩
        dsimp only at hA hB
        refine ⟨?_, ?_⟩
        · rw [hout.2.2.2.1, hout.2.2.2.2.1, hA, hB, padMatrix_roundOp hs, padMatrix_mul]
        · rw [hout.2.2.2.2.1, hA, hB, padMatrix_roundOp hs, padMatrix_mul]
    have hnext := ih (matrixRoundOp s (W * X_in)) hrest
    rw [evalNetwork_consMatMul]
    simpa only [networkLayerReduction, zero_add] using hstep.append hnext
  | @consReLU d_in d_out rest g_out prm restPrms ih =>
    intro X_in hvalid
    obtain ⟨hsym, hlt, hrest⟩ := hvalid
    have hstep : (reluStepReduction p prm).Complete World.plain
        (fun P_in X_pad =>
          P_in = matrixCommit prm.g (matrixIntCast p (padMatrix X_in)) ∧ X_pad = padMatrix X_in)
        (fun P_mid X_mid_pad =>
          P_mid = matrixCommit prm.g (matrixIntCast p (padMatrix (matrixReLU X_in))) ∧
          X_mid_pad = padMatrix (matrixReLU X_in))
        0 := by
      refine netMapIO_complete ?_ ?_ (alg8LayerReduction_complete_fixed p prm (padMatrix X_in))
      · intro P_in X_pad ⟨hP, hX⟩
        refine ⟨⟨by rw [hX]; exact hP, ?_, ?_⟩, hX⟩
        · rw [hX]; exact padMatrix_mem_symmetricResidueSet hsym
        · rw [hX]; exact padMatrix_abs_lt hlt
      · intro out wit ⟨hout, hA⟩
        refine ⟨?_, ?_⟩
        · rw [hout.2.1, hout.2.2.1, hA, padMatrix_relu]
        · rw [hout.2.2.1, hA, padMatrix_relu]
    have hnext := ih (matrixReLU X_in) hrest
    rw [evalNetwork_consReLU]
    simpa only [networkLayerReduction, zero_add] using hstep.append hnext

/-- Definitional unfolding of `reluStepReduction`. -/
theorem reluStepReduction_def {d_in r batch : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params (Nat.clog 2 d_in) (Nat.clog 2 batch) r G) :
    reluStepReduction p prm =
      netMapIO id id (fun out => out.pB) (fun wit => wit.bInt) (alg8LayerReduction p prm) :=
  rfl

/-- Definitional unfolding of `networkLayerReduction` on `.nil`. -/
theorem networkLayerReduction_nil {t s p r batch d : ℕ} [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (g : Fin (2 ^ (Nat.clog 2 d + Nat.clog 2 batch)) → G) :
    networkLayerReduction (t := t) (s := s) (p := p) (r := r) (batch := batch)
      (NetworkParams.nil g) = pureCheckReduction id id (fun _ => true) := rfl

/-- Definitional unfolding of `networkLayerReduction` on `.consMatMul`. -/
theorem networkLayerReduction_consMatMul {t s p r batch d_in d_mid d_out : ℕ}
    [hp : Fact p.Prime] {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {W : Matrix (Fin d_mid) (Fin d_in) ℤ} {rest : FixedPointNetwork t s batch d_mid d_out}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prm : Alg1Params (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t G)
    (restPrms : NetworkParams t s r batch rest prm.gC g_out) :
    networkLayerReduction (p := p) (NetworkParams.consMatMul (W := W) prm restPrms) =
      (matMulStepReduction p W prm).append (networkLayerReduction restPrms) := rfl

/-- Definitional unfolding of `networkLayerReduction` on `.consReLU`. -/
theorem networkLayerReduction_consReLU {t s p r batch d_in d_out : ℕ}
    [hp : Fact p.Prime] {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {rest : FixedPointNetwork t s batch d_in d_out}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prm : Alg8Params (Nat.clog 2 d_in) (Nat.clog 2 batch) r G)
    (restPrms : NetworkParams t s r batch rest prm.g g_out) :
    networkLayerReduction (p := p) (NetworkParams.consReLU prm restPrms) =
      (reluStepReduction p prm).append (networkLayerReduction restPrms) := rfl

/-- Definitional unfolding of `networkReduction`. -/
theorem networkReduction_def {t s p r batch d_in d_out : ℕ} [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {net : FixedPointNetwork t s batch d_in d_out}
    {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prms : NetworkParams t s r batch net g_in g_out) :
    networkReduction (p := p) prms = (networkInitSend p g_in).append (networkLayerReduction prms) :=
  rfl

/-- Witness-preserving completeness of `networkInitSend`. -/
theorem networkInitSend_complete_fixed {batch d_in : ℕ} (p : ℕ)
    {G : Type} [AddCommMonoid G] [Module (ZMod p) G]
    (g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G)
    (X_in : Matrix (Fin d_in) (Fin batch) ℤ) :
    (networkInitSend p g_in).Complete World.plain
      (fun _ wit => wit = X_in)
      (fun P_in X_pad =>
        P_in = matrixCommit g_in (matrixIntCast p (padMatrix X_in)) ∧ X_pad = padMatrix X_in)
      0 := by
  intro _ wit hw; subst hw
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [networkInitSend, runStrategy, plainLaw_bind, plainLaw_pure, _root_.PMF.pure_bind,
    Verifier.outputOn, Spec.Transcript.challenges]
  exact le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans
    (ite_eq_right fun h => h ⟨rfl, rfl, rfl⟩))

/-- **Completeness of full `networkReduction` (Section 3.3, `main.tex:502-506`)**: for any
`X_in` satisfying `HonestNetworkInRange t s p r batch net X_in`, honest execution succeeds with `0`
error and yields a commitment to `padMatrix (evalNetwork net X_in)` under `g_out`. -/
theorem networkReduction_complete {t s p r batch : ℕ} [hp : Fact p.Prime]
    (hs : 1 ≤ s) {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {net : FixedPointNetwork t s batch d_in d_out}
    {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prms : NetworkParams t s r batch net g_in g_out)
    (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
    (hvalid : HonestNetworkInRange t s p r batch net X_in) :
    (networkReduction (p := p) prms).Complete World.plain
      (fun _ wit => wit = X_in)
      (fun P_out Y_pad =>
        P_out = matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork net X_in))) ∧
        Y_pad = padMatrix (evalNetwork net X_in))
      0 := by
  have h1 := networkInitSend_complete_fixed p g_in X_in
  have h := h1.append (networkLayerReduction_complete (p := p) hs prms X_in hvalid)
  dsimp only [networkReduction]
  simpa only [zero_add] using h

/-! ### Interactive Union-Bound & Computable Soundness of Modular Neural-Network Verification -/

/-- Layer-by-layer cryptographic cheating event for `networkLayerReduction prms` relative to honest
input matrix `X_in`: true iff some layer triggers its layer cheating event after all preceding
layers produced honest output commitments `alg1LayerOutCommit` / `alg8LayerOutCommit`. -/
@[expose] def NetworkCryptoCheats {t s r batch : ℕ} (p : ℕ) [Fact p.Prime] :
    ∀ {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
      {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G},
      NetworkParams t s r batch net g_in g_out →
      Matrix (Fin d_in) (Fin batch) ℤ →
      Spec.Transcript (networkLayerSpec t s p r batch net (G := G)) → Prop
  | _, _, _, _, _, _, _, _, .nil _, _, _ => False
  | d_in, _, G, _, _, _, _, _, .consMatMul (d_mid := d_mid) (W := W) prm restPrms, X_in, τ =>
      let sLayer := alg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t p G
      let sp := Spec.Transcript.split sLayer (networkLayerSpec t s p r batch _ (G := G)) τ
      Alg1LayerCryptoCheats p prm
        (matrixCommit prm.gA (matrixIntCast p (padMatrix W)))
        (matrixCommit prm.gB (matrixIntCast p (padMatrix X_in)))
        ⟨padMatrix W, padMatrix X_in⟩ sp.1 ∨
      (alg1LayerOutCommit p sp.1 =
          matrixCommit prm.gC (matrixIntCast p (padMatrix (matrixRoundOp s (W * X_in)))) ∧
        NetworkCryptoCheats p restPrms (matrixRoundOp s (W * X_in)) sp.2)
  | d_in, _, G, _, _, _, _, _, .consReLU prm restPrms, X_in, τ =>
      let sLayer := alg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G
      let sp := Spec.Transcript.split sLayer (networkLayerSpec t s p r batch _ (G := G)) τ
      Alg8LayerCryptoCheats p prm
        (matrixCommit prm.g (matrixIntCast p (padMatrix X_in)))
        (padMatrix X_in) sp.1 ∨
      (alg8LayerOutCommit p sp.1 =
          matrixCommit prm.g (matrixIntCast p (padMatrix (matrixReLU X_in))) ∧
        NetworkCryptoCheats p restPrms (matrixReLU X_in) sp.2)

/-- Total interactive union-bound soundness error across all layers of `NetworkParams`: sum of
Algorithm 1 soundness errors on `consMatMul` layers and Algorithm 8 soundness errors on
`consReLU` layers. -/
@[expose] noncomputable def networkErrorBound {t s r batch : ℕ} (p : ℕ) :
    ∀ {d_in d_out : ℕ} {G : Type}
      {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G},
      NetworkParams t s r batch net g_in g_out → ℝ≥0∞
  | _, _, _, _, _, _, .nil _ => 0
  | d_in, _, _, _, _, _, .consMatMul (d_mid := d_mid) _ restPrms =>
      let ℓn := Nat.clog 2 d_mid
      let ℓm := Nat.clog 2 d_in
      let ℓk := Nat.clog 2 batch
      ((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + ℓm * ((2 : ℝ≥0∞) / p) +
        ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * s)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * (t + 2))) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
      networkErrorBound p restPrms
  | d_in, _, _, _, _, _, .consReLU _ restPrms =>
      let ℓn := Nat.clog 2 d_in
      let ℓk := Nat.clog 2 batch
      ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * r)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        (((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + (ℓn + ℓk : ℕ) * ((3 : ℝ≥0∞) / p)) +
      networkErrorBound p restPrms

/-- Computable list of all `Alg8LayerLeafIdx` coordinates. -/
@[expose] def listAlg8LayerLeaf (ℓn ℓk r : ℕ) : List (Alg8LayerLeafIdx ℓn ℓk r) :=
  (listAlg8Stage1 ℓn ℓk r).flatMap fun idx₁ =>
    (listFinFun 2 (ℓn + ℓk)).flatMap fun σ =>
      (listFinFun 4 (ℓn + ℓk)).flatMap fun q =>
        [false, true].flatMap fun sA =>
          (listFinFun 4 (ℓn + ℓk)).flatMap fun pA =>
            [false, true].flatMap fun sY =>
              (listFinFun 4 (ℓn + ℓk)).map fun pY =>
                (idx₁, σ, q, sA, pA, sY, pY)

theorem mem_listAlg8LayerLeaf {ℓn ℓk r : ℕ} (leaf : Alg8LayerLeafIdx ℓn ℓk r) :
    leaf ∈ listAlg8LayerLeaf ℓn ℓk r := by
  rcases leaf with ⟨idx₁, σ, q, sA, pA, sY, pY⟩
  simp only [listAlg8LayerLeaf, List.mem_flatMap, List.mem_map]
  exact ⟨idx₁, mem_listAlg8Stage1 idx₁, σ, mem_listFinFun 2 σ, q, mem_listFinFun 4 q,
    sA, by cases sA <;> simp, pA, mem_listFinFun 4 pA, sY, by cases sY <;> simp,
    pY, mem_listFinFun 4 pY, rfl⟩

/-- Explicit discrete-logarithm relation tuple across the layers of `NetworkParams`. -/
inductive NetworkDLogRelTuple (t s r batch : ℕ) (F : Type) :
    ∀ {d_in d_out : ℕ}, FixedPointNetwork t s batch d_in d_out → Type where
  /-- Discrete-log relation in the head `consMatMul` layer (Algorithm 1). -/
  | headMatMul {d_in d_mid d_out : ℕ}
      {W : Matrix (Fin d_mid) (Fin d_in) ℤ} {rest : FixedPointNetwork t s batch d_mid d_out} :
      Alg1DLogRelTuple (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t F →
      NetworkDLogRelTuple t s r batch F (.consMatMul W rest)
  /-- Discrete-log relation in the tail network after a `consMatMul` layer. -/
  | tailMatMul {d_in d_mid d_out : ℕ}
      {W : Matrix (Fin d_mid) (Fin d_in) ℤ} {rest : FixedPointNetwork t s batch d_mid d_out} :
      NetworkDLogRelTuple t s r batch F rest →
      NetworkDLogRelTuple t s r batch F (.consMatMul W rest)
  /-- Discrete-log relation in the head `consReLU` layer (Algorithm 8). -/
  | headReLU {d_in d_out : ℕ} {rest : FixedPointNetwork t s batch d_in d_out} :
      Alg8DLogRelTuple (Nat.clog 2 d_in) (Nat.clog 2 batch) r F →
      NetworkDLogRelTuple t s r batch F (.consReLU rest)
  /-- Discrete-log relation in the tail network after a `consReLU` layer. -/
  | tailReLU {d_in d_out : ℕ} {rest : FixedPointNetwork t s batch d_in d_out} :
      NetworkDLogRelTuple t s r batch F rest →
      NetworkDLogRelTuple t s r batch F (.consReLU rest)

/-- Validity of a `NetworkDLogRelTuple` against `NetworkParams`. -/
@[expose] def NetworkDLogRelTuple.Valid {t s r batch : ℕ} {F G : Type} [Field F]
    [AddCommGroup G] [Module F G] :
    ∀ {d_in d_out : ℕ} {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G},
      NetworkParams t s r batch net g_in g_out →
      NetworkDLogRelTuple t s r batch F net → Prop
  | _, _, _, _, _, .consMatMul prm _, .headMatMul rel => rel.Valid prm
  | _, _, _, _, _, .consMatMul _ restPrms, .tailMatMul rel => rel.Valid restPrms
  | _, _, _, _, _, .consReLU prm _, .headReLU rel => rel.Valid prm
  | _, _, _, _, _, .consReLU _ restPrms, .tailReLU rel => rel.Valid restPrms

/-- Leaf index type of `NetworkLayerTranscriptTree` over a `FixedPointNetwork`. -/
@[reducible, expose] def NetworkLayerLeafIdx (t s r batch : ℕ) :
    ∀ {d_in d_out : ℕ}, FixedPointNetwork t s batch d_in d_out → Type
  | _, _, .nil => Unit
  | d_in, _, .consMatMul (d_mid := d_mid) _ rest =>
      Alg1LayerLeafIdx (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t ×
        NetworkLayerLeafIdx t s r batch rest
  | d_in, _, .consReLU rest =>
      Alg8LayerLeafIdx (Nat.clog 2 d_in) (Nat.clog 2 batch) r ×
        NetworkLayerLeafIdx t s r batch rest

/-- Canonical nonempty inhabitant of `NetworkLayerLeafIdx`. -/
@[expose] def NetworkLayerLeafIdx.default (t s r batch : ℕ) :
    ∀ {d_in d_out : ℕ} (net : FixedPointNetwork t s batch d_in d_out),
      NetworkLayerLeafIdx t s r batch net
  | _, _, .nil => ()
  | d_in, _, .consMatMul (d_mid := d_mid) _ rest =>
      (Alg1LayerLeafIdx.default (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t,
        NetworkLayerLeafIdx.default t s r batch rest)
  | d_in, _, .consReLU rest =>
      (Alg8LayerLeafIdx.default (Nat.clog 2 d_in) (Nat.clog 2 batch) r,
        NetworkLayerLeafIdx.default t s r batch rest)

/-- Transcript tree for `networkLayerReduction` over `FixedPointNetwork`. -/
inductive NetworkLayerTranscriptTree (t s p r batch : ℕ) (G : Type) :
    ∀ {d_in d_out : ℕ}, FixedPointNetwork t s batch d_in d_out → Type where
  /-- Empty network transcript tree. -/
  | nil {d : ℕ} :
      NetworkLayerTranscriptTree t s p r batch G (.nil : FixedPointNetwork t s batch d d)
  /-- `MatMul + Round` layer transcript tree followed by a continuation subtree per leaf. -/
  | consMatMul {d_in d_mid d_out : ℕ} (W : Matrix (Fin d_mid) (Fin d_in) ℤ)
      {rest : FixedPointNetwork t s batch d_mid d_out}
      (layer : Alg1LayerTranscriptTree (Nat.clog 2 d_mid) (Nat.clog 2 d_in)
        (Nat.clog 2 batch) s t p G)
      (restTree : Alg1LayerLeafIdx (Nat.clog 2 d_mid) (Nat.clog 2 d_in)
        (Nat.clog 2 batch) s t → NetworkLayerTranscriptTree t s p r batch G rest) :
      NetworkLayerTranscriptTree t s p r batch G (.consMatMul W rest)
  /-- `ReLU` layer transcript tree followed by a continuation subtree per leaf. -/
  | consReLU {d_in d_out : ℕ} {rest : FixedPointNetwork t s batch d_in d_out}
      (layer : Alg8LayerTranscriptTree (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G)
      (restTree : Alg8LayerLeafIdx (Nat.clog 2 d_in) (Nat.clog 2 batch) r →
        NetworkLayerTranscriptTree t s p r batch G rest) :
      NetworkLayerTranscriptTree t s p r batch G (.consReLU rest)

/-- Challenge validity predicate for `NetworkLayerTranscriptTree`. -/
@[expose] def NetworkLayerTranscriptTree.ValidChallenges {t s p r batch : ℕ} {G : Type} :
    ∀ {d_in d_out : ℕ} {net : FixedPointNetwork t s batch d_in d_out},
      NetworkLayerTranscriptTree t s p r batch G net → Prop
  | _, _, _, .nil => True
  | _, _, _, .consMatMul _ layer restTree =>
      layer.ValidChallenges ∧ ∀ leaf₁, (restTree leaf₁).ValidChallenges
  | _, _, _, .consReLU layer restTree =>
      layer.ValidChallenges ∧ ∀ leaf₁, (restTree leaf₁).ValidChallenges

/-- Concrete `Spec.Transcript (networkLayerSpec t s p r batch net (G := G))` at `leaf`. -/
@[expose] def NetworkLayerTranscriptTree.transcriptAt {t s p r batch : ℕ} {G : Type} :
    ∀ {d_in d_out : ℕ} {net : FixedPointNetwork t s batch d_in d_out},
      NetworkLayerTranscriptTree t s p r batch G net →
      NetworkLayerLeafIdx t s r batch net →
      Spec.Transcript (networkLayerSpec t s p r batch net (G := G))
  | _, _, _, .nil, _ => ()
  | _, _, _, .consMatMul _ layer restTree, leaf =>
      Spec.Transcript.append _ _ (layer.transcriptAt leaf.1) ((restTree leaf.1).transcriptAt leaf.2)
  | _, _, _, .consReLU layer restTree, leaf =>
      Spec.Transcript.append _ _ (layer.transcriptAt leaf.1) ((restTree leaf.1).transcriptAt leaf.2)

/-- Explicit layer-by-layer `span` witnesses across `NetworkLayerTranscriptTree`. -/
inductive NetworkLayerSpanWitness (t s p r batch : ℕ) :
    ∀ {d_in d_out : ℕ}, FixedPointNetwork t s batch d_in d_out → Type where
  /-- Empty network needs no intermediate span witness. -/
  | nil {d : ℕ} :
      NetworkLayerSpanWitness t s p r batch (.nil : FixedPointNetwork t s batch d d)
  /-- Head `Alg1SpanWitness` and continuation span witness per head leaf for `consMatMul`. -/
  | consMatMul {d_in d_mid d_out : ℕ} (W : Matrix (Fin d_mid) (Fin d_in) ℤ)
      {rest : FixedPointNetwork t s batch d_mid d_out}
      (head : Alg1SpanWitness (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) (ZMod p))
      (restSw : Alg1LayerLeafIdx (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t →
        NetworkLayerSpanWitness t s p r batch rest) :
      NetworkLayerSpanWitness t s p r batch (.consMatMul W rest)
  /-- Head `Alg8SpanWitness` and continuation span witness per head leaf for `consReLU`. -/
  | consReLU {d_in d_out : ℕ} {rest : FixedPointNetwork t s batch d_in d_out}
      (head : Alg8SpanWitness (Nat.clog 2 d_in) (Nat.clog 2 batch) (ZMod p))
      (restSw : Alg8LayerLeafIdx (Nat.clog 2 d_in) (Nat.clog 2 batch) r →
        NetworkLayerSpanWitness t s p r batch rest) :
      NetworkLayerSpanWitness t s p r batch (.consReLU rest)

/-- Validity of a `NetworkLayerSpanWitness` against `NetworkParams` and
`NetworkLayerTranscriptTree`. -/
@[expose] def NetworkLayerSpanWitness.Valid {t s r batch : ℕ} (p : ℕ) {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] :
    ∀ {d_in d_out : ℕ} {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G},
      NetworkParams t s r batch net g_in g_out →
      NetworkLayerTranscriptTree t s p r batch G net →
      NetworkLayerSpanWitness t s p r batch net → Prop
  | _, _, _, _, _, .nil _, .nil, .nil => True
  | _, _, _, _, _, .consMatMul prm restPrms, .consMatMul _ layer restTree,
      .consMatMul _ head restSw =>
      head.Valid p prm layer ∧ ∀ leaf₁, (restSw leaf₁).Valid p restPrms (restTree leaf₁)
  | _, _, _, _, _, .consReLU prm restPrms, .consReLU layer restTree, .consReLU head restSw =>
      head.Valid p prm layer ∧ ∀ leaf₁, (restSw leaf₁).Valid p restPrms (restTree leaf₁)

/-- Computable extraction outcome for `networkLayerReduction` and `networkReduction`: either every
leaf outputs the honest commitment `P_out` or an explicit non-trivial `NetworkDLogRelTuple` is
returned. -/
inductive NetworkExtractResult (t s p r batch : ℕ)
    {d_in d_out : ℕ} (net : FixedPointNetwork t s batch d_in d_out) : Type where
  /-- Transcript tree certifies every leaf's output commitment `P_out`. -/
  | honest : NetworkExtractResult t s p r batch net
  /-- Transcript tree yields an explicit non-trivial `NetworkDLogRelTuple`. -/
  | dlogRel : NetworkDLogRelTuple t s r batch (ZMod p) net → NetworkExtractResult t s p r batch net

/-- Convert an `Option (NetworkDLogRelTuple ...)` into `NetworkExtractResult`. -/
@[expose] def optToNetworkExtractResult {t s r batch p : ℕ} {d_in d_out : ℕ}
    {net : FixedPointNetwork t s batch d_in d_out} :
    Option (NetworkDLogRelTuple t s r batch (ZMod p) net) → NetworkExtractResult t s p r batch net
  | none => .honest
  | some rel => .dlogRel rel

/-- Wrap a tail `NetworkExtractResult` into
`Option (NetworkDLogRelTuple ... (.consMatMul W rest))`. -/
@[expose] def resToTailMatMul {t s r batch p : ℕ} {d_in d_mid d_out : ℕ}
    {W : Matrix (Fin d_mid) (Fin d_in) ℤ} {rest : FixedPointNetwork t s batch d_mid d_out} :
    NetworkExtractResult t s p r batch rest →
    Option (NetworkDLogRelTuple t s r batch (ZMod p) (.consMatMul W rest))
  | .honest => none
  | .dlogRel rel => some (NetworkDLogRelTuple.tailMatMul rel)

/-- Computable `Type`-level span-conditional soundness extractor for `networkLayerReduction`,
operating strictly on transcript field scalars together with a `NetworkLayerSpanWitness`. -/
@[expose] def networkLayerExtractOfSpan {t s r batch : ℕ} (p : ℕ) [Fact p.Prime] {G : Type} :
    ∀ {d_in d_out : ℕ} (net : FixedPointNetwork t s batch d_in d_out),
      Matrix (Fin d_in) (Fin batch) ℤ →
      NetworkLayerSpanWitness t s p r batch net →
      NetworkLayerTranscriptTree t s p r batch G net →
      NetworkExtractResult t s p r batch net
  | _, _, .nil, _, .nil, .nil => .honest
  | _, _, .consMatMul W rest, X_in, .consMatMul _ headSw restSw,
      .consMatMul _ layer restTree =>
      match alg1LayerExtractOfSpan p ⟨padMatrix W, padMatrix X_in⟩ headSw layer with
      | .dlogRel rel => .dlogRel (.headMatMul rel)
      | .honest =>
        optToNetworkExtractResult (findSomeAlg1LayerLeaf fun leaf₁ =>
          resToTailMatMul (networkLayerExtractOfSpan p rest (matrixRoundOp s (W * X_in))
            (restSw leaf₁) (restTree leaf₁)))
  | _, _, .consReLU rest, X_in, .consReLU headSw restSw, .consReLU layer restTree =>
      match alg8LayerExtractOfSpan p (padMatrix X_in) headSw layer with
      | .dlogRel rel => .dlogRel (.headReLU rel)
      | .honest =>
        let restRes := findSomeAlg8LayerLeaf fun leaf₁ =>
          match networkLayerExtractOfSpan p rest (matrixReLU X_in)
              (restSw leaf₁) (restTree leaf₁) with
          | .honest => none
          | .dlogRel rel => some (NetworkDLogRelTuple.tailReLU rel)
        match restRes with
        | none => .honest
        | some rel => .dlogRel rel

/-- **Span-conditional computable special soundness of `networkLayerReduction` (Section 3.3,
`main.tex:502-506`)**: under `sw.Valid p prms tr`, for any accepting `NetworkLayerTranscriptTree`
on committed `padMatrix X_in` satisfying `HonestNetworkInRange`,
`networkLayerExtractOfSpan p net X_in sw tr` returns either:
* `.honest`: every leaf outputs
  `matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork net X_in)))`; or
* `.dlogRel rel`: an explicit valid `NetworkDLogRelTuple` among `prms`.

Without generator-span witnesses, verbatim composition admits a probability-1 zero-DLog forgery
(`network_zero_dlog_forgery_prob1` in `ProtocolRefutations.lean`). -/
theorem networkLayerReduction_sound_of_inGSpan {t s r batch : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hp2 : 2 < p) (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size) (hr : 2 ^ r - 1 ≤ (p - 1) / 2) :
    ∀ {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
      {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
      (prms : NetworkParams t s r batch net g_in g_out)
      (P_in : G) (X_in : Matrix (Fin d_in) (Fin batch) ℤ),
      P_in = matrixCommit g_in (matrixIntCast p (padMatrix X_in)) →
      HonestNetworkInRange t s p r batch net X_in →
      ∀ (sw : NetworkLayerSpanWitness t s p r batch net)
        (tr : NetworkLayerTranscriptTree t s p r batch G net),
      sw.Valid p prms tr →
      tr.ValidChallenges →
      (∀ leaf, ∃ P_out,
        (networkLayerReduction (p := p) prms).verifier.outputOn P_in (tr.transcriptAt leaf) =
          some P_out) →
      match networkLayerExtractOfSpan p net X_in sw tr with
      | .honest => ∀ leaf P_out,
        (networkLayerReduction (p := p) prms).verifier.outputOn P_in (tr.transcriptAt leaf) =
          some P_out →
        P_out = matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork net X_in)))
      | .dlogRel rel => rel.Valid prms := by
  intro d_in d_out G _ _ net g_in g_out prms
  induction prms with
  | nil g =>
    intro P_in X_in hP_in _ sw tr _ _ _
    cases sw with
    | nil =>
      cases tr with
      | nil =>
        dsimp only [networkLayerExtractOfSpan]
        intro leaf P_out hout
        dsimp only [networkLayerReduction] at hout
        rw [Verifier.outputOn_pureCheckReduction] at hout
        simp only [ite_true, Option.some.injEq] at hout
        rw [← hout, hP_in, evalNetwork_nil]
        rfl
  | @consMatMul d_in d_mid d_out W rest g_out prm restPrms ih =>
    intro P_in X_in hP_in hvalid sw tr hsw hval hacc
    cases sw with
    | consMatMul _ headSw restSw =>
      cases tr with
      | consMatMul _ layer restTree =>
        obtain ⟨hfp, hrest⟩ := hvalid
        let P_W := matrixCommit prm.gA (matrixIntCast p (padMatrix W))
        let X_next := matrixRoundOp s (W * X_in)
        let P_next_hon := matrixCommit prm.gC (matrixIntCast p (padMatrix X_next))
        have hlayer_acc : ∀ leaf₁, ∃ out₁,
            (alg1LayerReduction p prm).verifier.outputOn (P_W, P_in)
              (layer.transcriptAt leaf₁) = some out₁ := by
          intro leaf₁
          obtain ⟨P_out, hout⟩ := hacc (leaf₁, NetworkLayerLeafIdx.default t s r batch rest)
          dsimp only [networkLayerReduction, NetworkLayerTranscriptTree.transcriptAt,
            Reduction.append] at hout
          rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout
          obtain ⟨P_mid, hmid, _⟩ := hout
          dsimp only [matMulStepReduction] at hmid
          rw [netMapIO_outputOn] at hmid
          obtain ⟨out₁, hout₁, _⟩ := Option.map_eq_some_iff.mp hmid
          exact ⟨out₁, hout₁⟩
        have hrel1_in : alg1LayerInRel p prm (P_W, P_in) ⟨padMatrix W, padMatrix X_in⟩ := by
          refine ⟨rfl, hP_in, ?_⟩
          rw [← padMatrix_mul]
          exact isFixedPoint_padMatrix hfp
        have hsound1 := alg1LayerReduction_sound_of_inGSpan p hp2 hs hbits prm P_W P_in
          ⟨padMatrix W, padMatrix X_in⟩ hrel1_in headSw layer hsw.1 hval.1 hlayer_acc
        simp only [networkLayerExtractOfSpan]
        cases hhead : alg1LayerExtractOfSpan p ⟨padMatrix W, padMatrix X_in⟩ headSw layer with
        | dlogRel rel => rw [hhead] at hsound1; dsimp only; exact hsound1
        | honest =>
          rw [hhead] at hsound1
          dsimp only
          have h1_hon : ∀ leaf₁ out₁,
              (alg1LayerReduction p prm).verifier.outputOn (P_W, P_in)
                (layer.transcriptAt leaf₁) = some out₁ →
              out₁.pC' = P_next_hon := fun leaf₁ out₁ hout₁ => by
            refine (hsound1 leaf₁ out₁ hout₁).2.trans ?_
            dsimp only [P_next_hon, X_next]
            rw [padMatrix_roundOp hs, padMatrix_mul]
          have hrest_acc : ∀ leaf₁ leafRest', ∃ P_out',
              (networkLayerReduction (p := p) restPrms).verifier.outputOn P_next_hon
                ((restTree leaf₁).transcriptAt leafRest') = some P_out' := by
            intro leaf₁ leafRest'
            obtain ⟨P_out', hout'⟩ := hacc (leaf₁, leafRest')
            dsimp only [networkLayerReduction, NetworkLayerTranscriptTree.transcriptAt,
              Reduction.append] at hout'
            rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout'
            obtain ⟨P_mid, hmid, hrest_out⟩ := hout'
            dsimp only [matMulStepReduction] at hmid
            rw [netMapIO_outputOn] at hmid
            obtain ⟨out₁, hout₁, rfl⟩ := Option.map_eq_some_iff.mp hmid
            rw [h1_hon leaf₁ out₁ hout₁] at hrest_out
            exact ⟨P_out', hrest_out⟩
          cases hrestFind : findSomeAlg1LayerLeaf fun leaf₁ =>
              resToTailMatMul (networkLayerExtractOfSpan p rest (matrixRoundOp s (W * X_in))
                (restSw leaf₁) (restTree leaf₁)) with
          | some rel =>
            dsimp only [optToNetworkExtractResult]
            obtain ⟨leaf₁, hleaf₁⟩ := findSomeAlg1LayerLeaf_eq_some _ rel hrestFind
            have hih := ih P_next_hon X_next rfl hrest (restSw leaf₁) (restTree leaf₁)
              (hsw.2 leaf₁) (hval.2 leaf₁) (hrest_acc leaf₁)
            cases hrestRes : networkLayerExtractOfSpan p rest X_next (restSw leaf₁)
                (restTree leaf₁) with
            | honest =>
              dsimp only [X_next] at hrestRes
              rw [hrestRes] at hleaf₁; cases hleaf₁
            | dlogRel rel' =>
              dsimp only [X_next] at hrestRes
              rw [hrestRes] at hleaf₁ hih
              dsimp only [resToTailMatMul] at hleaf₁
              cases hleaf₁; exact hih
          | none =>
            dsimp only [optToNetworkExtractResult]
            rw [findSomeAlg1LayerLeaf_eq_none] at hrestFind
            intro leaf P_out hout
            rcases leaf with ⟨leaf₁, leafRest⟩
            have hleaf₁ := hrestFind leaf₁
            have hih := ih P_next_hon X_next rfl hrest (restSw leaf₁) (restTree leaf₁)
              (hsw.2 leaf₁) (hval.2 leaf₁) (hrest_acc leaf₁)
            have hrest_hon : networkLayerExtractOfSpan p rest X_next (restSw leaf₁)
                (restTree leaf₁) = .honest := by
              cases hres : networkLayerExtractOfSpan p rest X_next (restSw leaf₁)
                  (restTree leaf₁) with
              | honest => rfl
              | dlogRel _ =>
                dsimp only [X_next] at hres; rw [hres] at hleaf₁; cases hleaf₁
            rw [hrest_hon] at hih
            dsimp only [networkLayerReduction, NetworkLayerTranscriptTree.transcriptAt,
              Reduction.append] at hout
            rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout
            obtain ⟨P_mid, hmid, hrest_out⟩ := hout
            dsimp only [matMulStepReduction] at hmid
            rw [netMapIO_outputOn] at hmid
            obtain ⟨out₁, hout₁, rfl⟩ := Option.map_eq_some_iff.mp hmid
            rw [h1_hon leaf₁ out₁ hout₁] at hrest_out
            rw [evalNetwork_consMatMul]
            exact hih leafRest P_out hrest_out
  | @consReLU d_in d_out rest g_out prm restPrms ih =>
    intro P_in X_in hP_in hvalid sw tr hsw hval hacc
    cases sw with
    | consReLU headSw restSw =>
      cases tr with
      | consReLU layer restTree =>
        obtain ⟨hsym, _, hrest⟩ := hvalid
        let X_next := matrixReLU X_in
        let P_next_hon := matrixCommit prm.g (matrixIntCast p (padMatrix X_next))
        have hlayer_acc : ∀ leaf₁, ∃ out₁,
            (alg8LayerReduction p prm).verifier.outputOn P_in
              (layer.transcriptAt leaf₁) = some out₁ := by
          intro leaf₁
          obtain ⟨P_out, hout⟩ := hacc (leaf₁, NetworkLayerLeafIdx.default t s r batch rest)
          dsimp only [networkLayerReduction, NetworkLayerTranscriptTree.transcriptAt,
            Reduction.append] at hout
          rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout
          obtain ⟨P_mid, hmid, _⟩ := hout
          dsimp only [reluStepReduction] at hmid
          rw [netMapIO_outputOn] at hmid
          obtain ⟨out₁, hout₁, _⟩ := Option.map_eq_some_iff.mp hmid
          exact ⟨out₁, hout₁⟩
        have hsound1 := alg8LayerReduction_sound_of_inGSpan p hp2 hr prm P_in (padMatrix X_in)
          hP_in (padMatrix_mem_symmetricResidueSet hsym) headSw layer hsw.1 hval.1 hlayer_acc
        simp only [networkLayerExtractOfSpan]
        cases hhead : alg8LayerExtractOfSpan p (padMatrix X_in) headSw layer with
        | dlogRel rel => rw [hhead] at hsound1; dsimp only; exact hsound1
        | honest =>
          rw [hhead] at hsound1
          dsimp only
          have h1_hon : ∀ leaf₁ out₁,
              (alg8LayerReduction p prm).verifier.outputOn P_in
                (layer.transcriptAt leaf₁) = some out₁ →
              out₁.pB = P_next_hon := fun leaf₁ out₁ hout₁ => by
            refine (hsound1 leaf₁ out₁ hout₁).trans ?_
            dsimp only [P_next_hon, X_next]
            rw [padMatrix_relu]
          have hrest_acc : ∀ leaf₁ leafRest', ∃ P_out',
              (networkLayerReduction (p := p) restPrms).verifier.outputOn P_next_hon
                ((restTree leaf₁).transcriptAt leafRest') = some P_out' := by
            intro leaf₁ leafRest'
            obtain ⟨P_out', hout'⟩ := hacc (leaf₁, leafRest')
            dsimp only [networkLayerReduction, NetworkLayerTranscriptTree.transcriptAt,
              Reduction.append] at hout'
            rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout'
            obtain ⟨P_mid, hmid, hrest_out⟩ := hout'
            dsimp only [reluStepReduction] at hmid
            rw [netMapIO_outputOn] at hmid
            obtain ⟨out₁, hout₁, rfl⟩ := Option.map_eq_some_iff.mp hmid
            rw [h1_hon leaf₁ out₁ hout₁] at hrest_out
            exact ⟨P_out', hrest_out⟩
          cases hrestFind : findSomeAlg8LayerLeaf fun leaf₁ =>
              match networkLayerExtractOfSpan p rest (matrixReLU X_in)
                  (restSw leaf₁) (restTree leaf₁) with
              | .honest => none
              | .dlogRel rel => some (NetworkDLogRelTuple.tailReLU rel) with
          | some rel =>
            obtain ⟨leaf₁, hleaf₁⟩ := findSomeAlg8LayerLeaf_eq_some _ rel hrestFind
            have hih := ih P_next_hon X_next rfl hrest (restSw leaf₁) (restTree leaf₁)
              (hsw.2 leaf₁) (hval.2 leaf₁) (hrest_acc leaf₁)
            cases hrestRes : networkLayerExtractOfSpan p rest X_next (restSw leaf₁)
                (restTree leaf₁) with
            | honest =>
              dsimp only [X_next] at hrestRes; rw [hrestRes] at hleaf₁; cases hleaf₁
            | dlogRel rel' =>
              dsimp only [X_next] at hrestRes; rw [hrestRes] at hleaf₁ hih
              cases hleaf₁; exact hih
          | none =>
            rw [findSomeAlg8LayerLeaf_eq_none] at hrestFind
            intro leaf P_out hout
            rcases leaf with ⟨leaf₁, leafRest⟩
            have hleaf₁ := hrestFind leaf₁
            have hih := ih P_next_hon X_next rfl hrest (restSw leaf₁) (restTree leaf₁)
              (hsw.2 leaf₁) (hval.2 leaf₁) (hrest_acc leaf₁)
            have hrest_hon : networkLayerExtractOfSpan p rest X_next (restSw leaf₁)
                (restTree leaf₁) = .honest := by
              cases hres : networkLayerExtractOfSpan p rest X_next (restSw leaf₁)
                  (restTree leaf₁) with
              | honest => rfl
              | dlogRel _ => dsimp only [X_next] at hres; rw [hres] at hleaf₁; cases hleaf₁
            rw [hrest_hon] at hih
            dsimp only [networkLayerReduction, NetworkLayerTranscriptTree.transcriptAt,
              Reduction.append] at hout
            rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout
            obtain ⟨P_mid, hmid, hrest_out⟩ := hout
            dsimp only [reluStepReduction] at hmid
            rw [netMapIO_outputOn] at hmid
            obtain ⟨out₁, hout₁, rfl⟩ := Option.map_eq_some_iff.mp hmid
            rw [h1_hon leaf₁ out₁ hout₁] at hrest_out
            rw [evalNetwork_consReLU]
            exact hih leafRest P_out hrest_out

/-- Full transcript tree for `networkReduction`, prepending the prover's initial commitment `P_in`
to a `NetworkLayerTranscriptTree`. -/
structure NetworkTranscriptTree (t s p r batch : ℕ) (G : Type) {d_in d_out : ℕ}
    (net : FixedPointNetwork t s batch d_in d_out) where
  /-- Prover's initial input commitment `P_in`. -/
  pIn : G
  /-- Layer-by-layer transcript tree for `networkLayerReduction`. -/
  layer : NetworkLayerTranscriptTree t s p r batch G net

/-- Concrete `Spec.Transcript (networkSpec t s p r batch net (G := G))` at `leaf`. -/
@[expose] def NetworkTranscriptTree.transcriptAt {t s p r batch : ℕ} {G : Type}
    {d_in d_out : ℕ} {net : FixedPointNetwork t s batch d_in d_out}
    (tr : NetworkTranscriptTree t s p r batch G net)
    (leaf : NetworkLayerLeafIdx t s r batch net) :
    Spec.Transcript (networkSpec t s p r batch net (G := G)) :=
  Spec.Transcript.append [.prover G (OracleInterface.full G)]
    (networkLayerSpec t s p r batch net (G := G)) (tr.pIn, ()) (tr.layer.transcriptAt leaf)

/-- Computable `Type`-level span-conditional soundness extractor for full `networkReduction`. -/
@[expose] def networkExtractOfSpan {t s r batch : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    {d_in d_out : ℕ} (net : FixedPointNetwork t s batch d_in d_out)
    (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
    (sw : NetworkLayerSpanWitness t s p r batch net)
    (tr : NetworkTranscriptTree t s p r batch G net) :
    NetworkExtractResult t s p r batch net :=
  networkLayerExtractOfSpan p net X_in sw tr.layer

/-- **Span-conditional computable special soundness of full `networkReduction` (Section 3.3,
`main.tex:502-506`)**: under `sw.Valid p prms tr.layer`, for any `X_in` satisfying
`HonestNetworkInRange` and any accepting `NetworkTranscriptTree` with committed `tr.pIn`,
`networkExtractOfSpan p net X_in sw tr` returns either `.honest` (every leaf outputs
`matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork net X_in)))`) or `.dlogRel rel`. -/
theorem networkReduction_sound_of_inGSpan {t s r batch : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hp2 : 2 < p) (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size) (hr : 2 ^ r - 1 ≤ (p - 1) / 2)
    {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {net : FixedPointNetwork t s batch d_in d_out}
    {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prms : NetworkParams t s r batch net g_in g_out)
    (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
    (hvalid : HonestNetworkInRange t s p r batch net X_in)
    (sw : NetworkLayerSpanWitness t s p r batch net)
    (tr : NetworkTranscriptTree t s p r batch G net)
    (hsw : sw.Valid p prms tr.layer) (hval : tr.layer.ValidChallenges)
    (hPin : tr.pIn = matrixCommit g_in (matrixIntCast p (padMatrix X_in)))
    (hacc : ∀ leaf, ∃ P_out,
      (networkReduction (p := p) prms).verifier.outputOn () (tr.transcriptAt leaf) = some P_out) :
    match networkExtractOfSpan p net X_in sw tr with
    | .honest => ∀ leaf P_out,
      (networkReduction (p := p) prms).verifier.outputOn () (tr.transcriptAt leaf) = some P_out →
        P_out = matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork net X_in)))
    | .dlogRel rel => rel.Valid prms := by
  have hunpack : ∀ leaf P_out,
      (networkReduction (p := p) prms).verifier.outputOn () (tr.transcriptAt leaf) = some P_out →
      (networkLayerReduction (p := p) prms).verifier.outputOn tr.pIn
        (tr.layer.transcriptAt leaf) = some P_out := by
    intro leaf P_out hout
    dsimp only [networkReduction, NetworkTranscriptTree.transcriptAt, Reduction.append] at hout
    rw [outputOn_append, Spec.Transcript.split_append] at hout
    have hq0 : (networkInitSend p g_in).verifier.outputOn () (tr.pIn, ()) = some tr.pIn := rfl
    rw [hq0, Option.bind_some] at hout
    exact hout
  have hsound := networkLayerReduction_sound_of_inGSpan p hp2 hs hbits hr prms tr.pIn X_in hPin
    hvalid sw tr.layer hsw hval
    (fun leaf => let ⟨P_out, hout⟩ := hacc leaf; ⟨P_out, hunpack leaf P_out hout⟩)
  dsimp only [networkExtractOfSpan]
  cases hres : networkLayerExtractOfSpan p net X_in sw tr.layer with
  | honest =>
    rw [hres] at hsound
    exact fun leaf P_out hout => hsound leaf P_out (hunpack leaf P_out hout)
  | dlogRel rel => rw [hres] at hsound; exact hsound

/-- Zero network soundness error bound on `.nil`. -/
theorem networkErrorBound_nil {t s r batch : ℕ} (p : ℕ) {d : ℕ} {G : Type}
    (g : Fin (2 ^ (Nat.clog 2 d + Nat.clog 2 batch)) → G) :
    networkErrorBound p (.nil g : NetworkParams t s r batch .nil g g) = 0 := rfl

/-- Unfolding `networkErrorBound` on `NetworkParams.consMatMul`. -/
theorem networkErrorBound_consMatMul {t s r batch : ℕ} (p : ℕ)
    {d_in d_mid d_out : ℕ} {G : Type}
    {W : Matrix (Fin d_mid) (Fin d_in) ℤ} {rest : FixedPointNetwork t s batch d_mid d_out}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prm : Alg1Params (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t G)
    (restPrms : NetworkParams t s r batch rest prm.gC g_out) :
    networkErrorBound p (NetworkParams.consMatMul (W := W) prm restPrms) =
      let ℓn := Nat.clog 2 d_mid; let ℓm := Nat.clog 2 d_in; let ℓk := Nat.clog 2 batch
      ((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + ℓm * ((2 : ℝ≥0∞) / p) +
        ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * s)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * (t + 2))) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
      networkErrorBound p restPrms := rfl

/-- Unfolding `networkErrorBound` on `NetworkParams.consReLU`. -/
theorem networkErrorBound_consReLU {t s r batch : ℕ} (p : ℕ)
    {d_in d_out : ℕ} {G : Type}
    {rest : FixedPointNetwork t s batch d_in d_out}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prm : Alg8Params (Nat.clog 2 d_in) (Nat.clog 2 batch) r G)
    (restPrms : NetworkParams t s r batch rest prm.g g_out) :
    networkErrorBound p (NetworkParams.consReLU prm restPrms) =
      let ℓn := Nat.clog 2 d_in; let ℓk := Nat.clog 2 batch
      ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * r)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        (((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + (ℓn + ℓk : ℕ) * ((3 : ℝ≥0∞) / p)) +
      networkErrorBound p restPrms := rfl

/-- Verifier of `networkLayerReduction` on `consMatMul`. -/
theorem networkLayerReduction_consMatMul_verifier {t s r batch : ℕ} (p : ℕ) [Fact p.Prime]
    {d_in d_mid d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {W : Matrix (Fin d_mid) (Fin d_in) ℤ} {rest : FixedPointNetwork t s batch d_mid d_out}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prm : Alg1Params (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t G)
    (restPrms : NetworkParams t s r batch rest prm.gC g_out) :
    (networkLayerReduction (p := p) (NetworkParams.consMatMul (W := W) prm restPrms)).verifier =
      (matMulStepReduction p W prm).verifier.append
        (networkLayerReduction (p := p) restPrms).verifier := rfl

/-- Verifier of `networkLayerReduction` on `consReLU`. -/
theorem networkLayerReduction_consReLU_verifier {t s r batch : ℕ} (p : ℕ) [Fact p.Prime]
    {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {rest : FixedPointNetwork t s batch d_in d_out}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prm : Alg8Params (Nat.clog 2 d_in) (Nat.clog 2 batch) r G)
    (restPrms : NetworkParams t s r batch rest prm.g g_out) :
    (networkLayerReduction (p := p) (NetworkParams.consReLU prm restPrms)).verifier =
      (reluStepReduction p prm).verifier.append
        (networkLayerReduction (p := p) restPrms).verifier := rfl

/-- Verifier `outputOn` characterization for `matMulStepReduction`. -/
theorem matMulStepReduction_outputOn {d_in d_mid s t batch : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (W : Matrix (Fin d_mid) (Fin d_in) ℤ)
    (prm : Alg1Params (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t G)
    (P_X : G) (τ : Spec.Transcript (alg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in)
      (Nat.clog 2 batch) s t p G)) :
    (matMulStepReduction p W prm).verifier.outputOn P_X τ =
      ((alg1LayerReduction p prm).verifier.outputOn
        (matrixCommit prm.gA (matrixIntCast p (padMatrix W)), P_X) τ).map (·.pC') := by
  dsimp only [matMulStepReduction]; rw [netMapIO_outputOn]

/-- Verifier `outputOn` characterization for `reluStepReduction`. -/
theorem reluStepReduction_outputOn {d_in r batch : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params (Nat.clog 2 d_in) (Nat.clog 2 batch) r G)
    (P_X : G) (τ : Spec.Transcript (alg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G)) :
    (reluStepReduction p prm).verifier.outputOn P_X τ =
      ((alg8LayerReduction p prm).verifier.outputOn P_X τ).map (·.pB) := by
  dsimp only [reluStepReduction]; rw [netMapIO_outputOn]; rfl

/-- Unfolding `NetworkCryptoCheats` on `consMatMul` with an appended transcript. -/
theorem networkCryptoCheats_consMatMul_iff {t s r batch : ℕ} (p : ℕ) [Fact p.Prime]
    {d_in d_mid d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {W : Matrix (Fin d_mid) (Fin d_in) ℤ} {rest : FixedPointNetwork t s batch d_mid d_out}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prm : Alg1Params (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t G)
    (restPrms : NetworkParams t s r batch rest prm.gC g_out)
    (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
    (τ₁ : Spec.Transcript (alg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in)
      (Nat.clog 2 batch) s t p G))
    (τ₂ : Spec.Transcript (networkLayerSpec t s p r batch rest (G := G))) :
    NetworkCryptoCheats p (NetworkParams.consMatMul (W := W) prm restPrms) X_in
      (Spec.Transcript.append
        (alg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t p G)
        (networkLayerSpec t s p r batch rest (G := G)) τ₁ τ₂) ↔
      Alg1LayerCryptoCheats p prm
        (matrixCommit prm.gA (matrixIntCast p (padMatrix W)))
        (matrixCommit prm.gB (matrixIntCast p (padMatrix X_in)))
        ⟨padMatrix W, padMatrix X_in⟩ τ₁ ∨
      (alg1LayerOutCommit p τ₁ =
          matrixCommit prm.gC (matrixIntCast p (padMatrix (matrixRoundOp s (W * X_in)))) ∧
        NetworkCryptoCheats p restPrms (matrixRoundOp s (W * X_in)) τ₂) := by
  simp only [NetworkCryptoCheats, Spec.Transcript.split_append]

/-- Unfolding `NetworkCryptoCheats` on `consReLU` with an appended transcript. -/
theorem networkCryptoCheats_consReLU_iff {t s r batch : ℕ} (p : ℕ) [Fact p.Prime]
    {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {rest : FixedPointNetwork t s batch d_in d_out}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prm : Alg8Params (Nat.clog 2 d_in) (Nat.clog 2 batch) r G)
    (restPrms : NetworkParams t s r batch rest prm.g g_out)
    (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
    (τ₁ : Spec.Transcript (alg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G))
    (τ₂ : Spec.Transcript (networkLayerSpec t s p r batch rest (G := G))) :
    NetworkCryptoCheats p (NetworkParams.consReLU prm restPrms) X_in
      (Spec.Transcript.append
        (alg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G)
        (networkLayerSpec t s p r batch rest (G := G)) τ₁ τ₂) ↔
      Alg8LayerCryptoCheats p prm
        (matrixCommit prm.g (matrixIntCast p (padMatrix X_in)))
        (padMatrix X_in) τ₁ ∨
      (alg8LayerOutCommit p τ₁ =
          matrixCommit prm.g (matrixIntCast p (padMatrix (matrixReLU X_in))) ∧
        NetworkCryptoCheats p restPrms (matrixReLU X_in) τ₂) := by
  simp only [NetworkCryptoCheats, Spec.Transcript.split_append]

/-- Exact `plainLaw` decomposition of `networkInitSend`. -/
theorem networkInitSend_plainLaw {t s r batch : ℕ} (p : ℕ)
    {d_in d_out : ℕ} {G : Type} [AddCommMonoid G] [Module (ZMod p) G]
    (net : FixedPointNetwork t s batch d_in d_out)
    (g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G)
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (networkSpec t s p r batch net (G := G)) α)) :
    plainLaw ((ProverStrategy.split [.prover G (OracleInterface.full G)]
        (networkLayerSpec t s p r batch net (G := G)) ·) <$> P_strat >>=
        runStrategy _ (networkInitSend p g_in).verifier.samplers) =
      (plainLaw P_strat).bind fun st0 =>
        (plainLaw (ProverStrategy.split _ _ st0)).bind fun (P_in, kIn) =>
          PMF.pure ((P_in, ()), kIn) := by
  simp only [runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_map,
    _root_.PMF.pure_bind, _root_.PMF.bind_map]
  rfl

/-- Output characterization for `networkReduction` on `(P_in, ())` prepended to `τ_layer`. -/
theorem networkReduction_outputOn_cons {t s r batch : ℕ} (p : ℕ) [Fact p.Prime]
    {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {net : FixedPointNetwork t s batch d_in d_out}
    {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prms : NetworkParams t s r batch net g_in g_out)
    (P_in : G) (τ_layer : Spec.Transcript (networkLayerSpec t s p r batch net (G := G))) :
    (networkReduction (p := p) prms).verifier.outputOn () (P_in, τ_layer) =
      (networkLayerReduction (p := p) prms).verifier.outputOn P_in τ_layer := by
  dsimp only [networkReduction, Reduction.append]
  rw [outputOn_append]
  dsimp only [Spec.Transcript.split]
  have hq0 : (networkInitSend p g_in).verifier.outputOn () (P_in, ()) = some P_in := rfl
  rw [hq0, Option.bind_some]

/-- Computable `Type`-level candidate extractor for `NetworkCryptoCheats` over a full
`NetworkLayerTranscriptTree` equipped with a `NetworkLayerSpanWitness`, returning pure
`NetworkDLogRelTuple` candidates computed strictly from transcript field scalars. -/
@[expose] def networkCryptoCheatsExtract {t s r batch : ℕ} (p : ℕ) [Fact p.Prime] {G : Type} :
    ∀ {d_in d_out : ℕ} (net : FixedPointNetwork t s batch d_in d_out),
      Matrix (Fin d_in) (Fin batch) ℤ →
      NetworkLayerSpanWitness t s p r batch net →
      NetworkLayerTranscriptTree t s p r batch G net →
      List (NetworkDLogRelTuple t s r batch (ZMod p) net)
  | _, _, .nil, _, .nil, .nil => []
  | d_in, _, .consMatMul (d_mid := d_mid) W rest, X_in, .consMatMul _ headSw restSw,
      .consMatMul _ layer restTree =>
      (alg1LayerCryptoCheatsExtract p ⟨padMatrix W, padMatrix X_in⟩ headSw layer).map
        .headMatMul ++
      (listAlg1LayerLeaf (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t).flatMap
        fun leaf₁ =>
          (networkCryptoCheatsExtract p rest (matrixRoundOp s (W * X_in))
            (restSw leaf₁) (restTree leaf₁)).map .tailMatMul
  | d_in, _, .consReLU rest, X_in, .consReLU headSw restSw, .consReLU layer restTree =>
      (alg8LayerCryptoCheatsExtract p (padMatrix X_in) headSw layer).map .headReLU ++
      (listAlg8LayerLeaf (Nat.clog 2 d_in) (Nat.clog 2 batch) r).flatMap fun leaf₁ =>
        (networkCryptoCheatsExtract p rest (matrixReLU X_in)
          (restSw leaf₁) (restTree leaf₁)).map .tailReLU

/-- **Full-tree bridge from `NetworkCryptoCheats` to discrete-log relation extraction**: any
`NetworkLayerTranscriptTree` with valid `NetworkLayerSpanWitness` whose leaves all trigger
`NetworkCryptoCheats` yields a valid discrete-log relation `rel` (`rel.Valid prms`) in
`networkCryptoCheatsExtract p net X_in sw tr`. -/
theorem networkCryptoCheats_tree_implies_dlogRel {t s r batch : ℕ} (p : ℕ) [hp : Fact p.Prime] :
    ∀ {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
      {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
      (prms : NetworkParams t s r batch net g_in g_out),
      ∀ (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
        (sw : NetworkLayerSpanWitness t s p r batch net)
        (tr : NetworkLayerTranscriptTree t s p r batch G net),
        sw.Valid p prms tr →
        tr.ValidChallenges →
        (∀ leaf, NetworkCryptoCheats p prms X_in (tr.transcriptAt leaf)) →
        ∃ rel ∈ networkCryptoCheatsExtract p net X_in sw tr, rel.Valid prms := by
  intro d_in d_out G _ _ net g_in g_out prms
  induction prms with
  | nil g =>
    intro X_in sw tr _ _ hcheat
    cases sw with
    | nil =>
      cases tr with
      | nil => exact False.elim (hcheat ())
  | @consMatMul d_in d_mid d_out W rest g_out prm restPrms ih =>
    intro X_in sw tr hsw hval hcheat
    cases sw with
    | consMatMul _ headSw restSw =>
      cases tr with
      | consMatMul _ layer restTree =>
        let P_W := matrixCommit prm.gA (matrixIntCast p (padMatrix W))
        let P_in := matrixCommit prm.gB (matrixIntCast p (padMatrix X_in))
        by_cases hAll1 : ∀ leaf₁,
            Alg1LayerCryptoCheats p prm P_W P_in ⟨padMatrix W, padMatrix X_in⟩
              (layer.transcriptAt leaf₁)
        · obtain ⟨rel, hrel_mem, hrel_val⟩ := alg1LayerCryptoCheats_tree_implies_dlogRel p prm
            P_W P_in ⟨padMatrix W, padMatrix X_in⟩ rfl rfl headSw layer hsw.1 hval.1 hAll1
          refine ⟨.headMatMul rel, ?_, hrel_val⟩
          unfold networkCryptoCheatsExtract
          exact List.mem_append_left _ (List.mem_map.mpr ⟨rel, hrel_mem, rfl⟩)
        · push Not at hAll1
          obtain ⟨leaf₁₀, hn1⟩ := hAll1
          obtain ⟨rel, hrel_mem, hrel_val⟩ := ih (matrixRoundOp s (W * X_in)) (restSw leaf₁₀)
            (restTree leaf₁₀) (hsw.2 leaf₁₀) (hval.2 leaf₁₀) fun leafRest => by
              have hleaf := hcheat (leaf₁₀, leafRest)
              dsimp only [NetworkCryptoCheats, NetworkLayerTranscriptTree.transcriptAt] at hleaf
              rw [Spec.Transcript.split_append] at hleaf
              exact (hleaf.resolve_left hn1).2
          refine ⟨.tailMatMul rel, ?_, hrel_val⟩
          unfold networkCryptoCheatsExtract
          exact List.mem_append_right _
            (List.mem_flatMap.mpr ⟨leaf₁₀, mem_listAlg1LayerLeaf leaf₁₀,
              List.mem_map.mpr ⟨rel, hrel_mem, rfl⟩⟩)
  | @consReLU d_in d_out rest g_out prm restPrms ih =>
    intro X_in sw tr hsw hval hcheat
    cases sw with
    | consReLU headSw restSw =>
      cases tr with
      | consReLU layer restTree =>
        let P_in := matrixCommit prm.g (matrixIntCast p (padMatrix X_in))
        by_cases hAll1 : ∀ leaf₁,
            Alg8LayerCryptoCheats p prm P_in (padMatrix X_in) (layer.transcriptAt leaf₁)
        · obtain ⟨rel, hrel_mem, hrel_val⟩ := alg8LayerCryptoCheats_tree_implies_dlogRel p prm
            P_in (padMatrix X_in) rfl headSw layer hsw.1 hval.1 hAll1
          refine ⟨.headReLU rel, ?_, hrel_val⟩
          unfold networkCryptoCheatsExtract
          exact List.mem_append_left _ (List.mem_map.mpr ⟨rel, hrel_mem, rfl⟩)
        · push Not at hAll1
          obtain ⟨leaf₁₀, hn1⟩ := hAll1
          obtain ⟨rel, hrel_mem, hrel_val⟩ := ih (matrixReLU X_in) (restSw leaf₁₀)
            (restTree leaf₁₀) (hsw.2 leaf₁₀) (hval.2 leaf₁₀) fun leafRest => by
              have hleaf := hcheat (leaf₁₀, leafRest)
              dsimp only [NetworkCryptoCheats, NetworkLayerTranscriptTree.transcriptAt] at hleaf
              rw [Spec.Transcript.split_append] at hleaf
              exact (hleaf.resolve_left hn1).2
          refine ⟨.tailReLU rel, ?_, hrel_val⟩
          unfold networkCryptoCheatsExtract
          exact List.mem_append_right _
            (List.mem_flatMap.mpr ⟨leaf₁₀, mem_listAlg8LayerLeaf leaf₁₀,
              List.mem_map.mpr ⟨rel, hrel_mem, rfl⟩⟩)

/-! ### Per-Layer Complexity Accumulation & `Spec` Round Counts Across `FixedPointNetwork` -/

/-- Total communication elements across `networkLayerSpec` (without initial `P_in`). -/
@[expose] def networkLayerCommElems {t s batch : ℕ} (r : ℕ) :
    ∀ {d_in d_out : ℕ}, FixedPointNetwork t s batch d_in d_out → ℕ
  | _, _, .nil => 0
  | d_in, _, .consMatMul (d_mid := d_mid) _ rest =>
      alg1LayerCommElems d_mid d_in batch s t + networkLayerCommElems r rest
  | d_in, _, .consReLU rest =>
      alg8LayerCommElems d_in batch r + networkLayerCommElems r rest

/-- Total communication elements of full `networkSpec` (initial `P_in` plus per-layer messages). -/
@[expose] def networkCommElems {t s batch : ℕ} (r : ℕ) {d_in d_out : ℕ}
    (net : FixedPointNetwork t s batch d_in d_out) : ℕ :=
  1 + networkLayerCommElems r net

/-- `Spec` prover rounds for `networkLayerSpec` on `FixedPointNetwork.nil`. -/
theorem specProverRounds_networkLayerSpec_nil (t s p r batch d : ℕ) (G : Type) :
    specProverRounds
      (networkLayerSpec t s p r batch (.nil : FixedPointNetwork t s batch d d) (G := G)) = 0 :=
  rfl

/-- `Spec` prover rounds for `networkLayerSpec` on `FixedPointNetwork.consMatMul`. -/
theorem specProverRounds_networkLayerSpec_consMatMul {t s p r batch d_in d_mid d_out : ℕ}
    (W : Matrix (Fin d_mid) (Fin d_in) ℤ) (rest : FixedPointNetwork t s batch d_mid d_out)
    (G : Type) :
    specProverRounds (networkLayerSpec t s p r batch (.consMatMul W rest) (G := G)) =
      specProverRounds (alg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in)
        (Nat.clog 2 batch) s t p G) +
      specProverRounds (networkLayerSpec t s p r batch rest (G := G)) :=
  specProverRounds_append _ _

/-- `Spec` prover rounds for `networkLayerSpec` on `FixedPointNetwork.consReLU`. -/
theorem specProverRounds_networkLayerSpec_consReLU {t s p r batch d_in d_out : ℕ}
    (rest : FixedPointNetwork t s batch d_in d_out) (G : Type) :
    specProverRounds (networkLayerSpec t s p r batch (.consReLU rest) (G := G)) =
      specProverRounds (alg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G) +
      specProverRounds (networkLayerSpec t s p r batch rest (G := G)) :=
  specProverRounds_append _ _

/-- `Spec` prover rounds for full `networkSpec`: `1` initial commitment round plus
`networkLayerSpec` rounds. -/
theorem specProverRounds_networkSpec {t s p r batch d_in d_out : ℕ}
    (net : FixedPointNetwork t s batch d_in d_out) (G : Type) :
    specProverRounds (networkSpec t s p r batch net (G := G)) =
      1 + specProverRounds (networkLayerSpec t s p r batch net (G := G)) := rfl

/-- Total prover operations across all layers of a `FixedPointNetwork`. -/
@[expose] def networkProverOps {t s batch : ℕ} (r : ℕ) :
    ∀ {d_in d_out : ℕ}, FixedPointNetwork t s batch d_in d_out → ℕ
  | _, _, .nil => 0
  | d_in, _, .consMatMul (d_mid := d_mid) _ rest =>
      alg1ProverOps d_mid d_in batch s t + networkProverOps r rest
  | d_in, _, .consReLU rest =>
      alg8ProverOps d_in batch r + networkProverOps r rest

/-- Total verifier operations across all layers of a `FixedPointNetwork`. -/
@[expose] def networkVerifierOps {t s batch : ℕ} (r : ℕ) :
    ∀ {d_in d_out : ℕ}, FixedPointNetwork t s batch d_in d_out → ℕ
  | _, _, .nil => 0
  | d_in, _, .consMatMul (d_mid := d_mid) _ rest =>
      alg1VerifierOps d_mid d_in batch s t + networkVerifierOps r rest
  | d_in, _, .consReLU rest =>
      alg8VerifierOps d_in batch r + networkVerifierOps r rest

/-! ### Unconditional Non-Vacuity Witnesses for the Interactive Protocol Stack -/

private def witnessGen (k : ℕ) : Fin k → ZMod 65537 := fun i => (i.val + 1 : ZMod 65537)
private def witnessNetWeight : Matrix (Fin 2) (Fin 2) ℤ := !![150, -50; 25, -100]
private def witnessNetInput : Matrix (Fin 2) (Fin 2) ℤ := !![20, -10; 30, 40]
private lemma witness_three_ne_zero : (3 : ZMod 65537) ≠ 0 := by decide

private lemma witnessNet_valid :
    HonestNetworkInRange 6 8 65537 14 2
      (.consMatMul witnessNetWeight (.consReLU .nil)) witnessNetInput := by
  have hmul :
      (witnessNetWeight * witnessNetInput) 0 0 = 1500 ∧
      (witnessNetWeight * witnessNetInput) 0 1 = -3500 ∧
      (witnessNetWeight * witnessNetInput) 1 0 = -2500 ∧
      (witnessNetWeight * witnessNetInput) 1 1 = -4250 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [witnessNetWeight, witnessNetInput, Matrix.mul_apply, Fin.sum_univ_two]
  have hfp : ∀ i j, IsFixedPoint 6 8 ((witnessNetWeight * witnessNetInput) i j) := fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp only [isFixedPoint_iff, Fin.zero_eta, Fin.mk_one, hmul] <;> norm_num
  refine ⟨hfp, ?_, ?_, trivial⟩
  · intro i j
    have hb := roundOp_bounds_of_isFixedPoint (by decide : 1 ≤ 8) (hfp i j)
    rw [matrixRoundOp_entry, mem_symmetricResidueSet_iff]; omega
  · intro i j
    have hb := roundOp_bounds_of_isFixedPoint (by decide : 1 ≤ 8) (hfp i j)
    rw [matrixRoundOp_entry, abs_lt]; constructor <;> omega

/-- **Unconditional protocol non-vacuity witness**: constructs explicit non-degenerate
`RangeProofParams`, `Alg1Params`, `Alg8Params`, and `NetworkParams` over `ZMod 65537`
(`t = 6`, `s = 8`, `r = 14`, `2 × 2` matrices with mixed signs and nonzero rounding error) and
proves simultaneous joint satisfiability of `alg1LayerInRel`, `HonestNetworkInRange`, and
zero-error completeness `networkReduction_complete`. -/
theorem protocol_nonvacuity_witness :
    ∃ (_ : Fact (Nat.Prime 65537))
      (W X_in : Matrix (Fin 2) (Fin 2) ℤ)
      (gIn gOut : Fin (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) → ZMod 65537)
      (prm1 : Alg1Params (Nat.clog 2 2) (Nat.clog 2 2) (Nat.clog 2 2) 8 6 (ZMod 65537))
      (prm8 : Alg8Params (Nat.clog 2 2) (Nat.clog 2 2) 14 (ZMod 65537))
      (prms : NetworkParams 6 8 14 2 (.consMatMul W (.consReLU .nil)) gIn gOut),
      prm1.gA 0 ≠ 0 ∧ prm8.u ≠ 0 ∧
      alg1LayerInRel 65537 prm1
        (matrixCommit prm1.gA (matrixIntCast 65537 (padMatrix W)),
          matrixCommit prm1.gB (matrixIntCast 65537 (padMatrix X_in)))
        ⟨padMatrix W, padMatrix X_in⟩ ∧
      HonestNetworkInRange 6 8 65537 14 2 (.consMatMul W (.consReLU .nil)) X_in ∧
      (networkReduction (p := 65537) prms).Complete World.plain
        (fun _ w => w = X_in)
        (fun out w =>
          out = matrixCommit gOut
            (matrixIntCast 65537
              (padMatrix (evalNetwork (t := 6) (s := 8)
                (.consMatMul W (.consReLU .nil)) X_in))) ∧
            w = padMatrix (evalNetwork (t := 6) (s := 8)
              (.consMatMul W (.consReLU .nil)) X_in)) 0 := by
  have hfact : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  let gMat : Fin (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) → ZMod 65537 := witnessGen _
  let hMat : Fin (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) → ZMod 65537 :=
    fun i => (i.val + 10 : ZMod 65537)
  let rpE : RangeProofParams (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) 8 (ZMod 65537) :=
    RangeProofParams.mk gMat hMat (witnessGen _) (witnessGen _) (3 : ZMod 65537)
  let rpC' : RangeProofParams (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) (6 + 2) (ZMod 65537) :=
    RangeProofParams.mk gMat hMat (witnessGen _) (witnessGen _) (3 : ZMod 65537)
  let prm1 : Alg1Params (Nat.clog 2 2) (Nat.clog 2 2) (Nat.clog 2 2) 8 6 (ZMod 65537) :=
    Alg1Params.mk gMat hMat gMat hMat hMat (3 : ZMod 65537) rpE rpC' rfl
  let rpY : RangeProofParams (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) 14 (ZMod 65537) :=
    RangeProofParams.mk gMat hMat (witnessGen _) (witnessGen _) (3 : ZMod 65537)
  let prm8 : Alg8Params (Nat.clog 2 2) (Nat.clog 2 2) 14 (ZMod 65537) :=
    Alg8Params.mk hMat hMat (3 : ZMod 65537) rpY
  let prmsReLU : NetworkParams 6 8 14 2 (.consReLU (.nil : FixedPointNetwork 6 8 2 2 2))
      prm1.gC prm8.g := (rfl : prm8.g = prm1.gC) ▸ NetworkParams.consReLU prm8 (.nil prm8.g)
  let prms : NetworkParams 6 8 14 2 (.consMatMul witnessNetWeight (.consReLU .nil))
      prm1.gB prm8.g := NetworkParams.consMatMul prm1 prmsReLU
  have halg1In : alg1LayerInRel 65537 prm1
      (matrixCommit prm1.gA (matrixIntCast 65537 (padMatrix witnessNetWeight)),
        matrixCommit prm1.gB (matrixIntCast 65537 (padMatrix witnessNetInput)))
      ⟨padMatrix witnessNetWeight, padMatrix witnessNetInput⟩ := by
    refine ⟨rfl, rfl, ?_⟩; rw [← padMatrix_mul]; exact isFixedPoint_padMatrix witnessNet_valid.1
  refine ⟨hfact, witnessNetWeight, witnessNetInput, prm1.gB, prm8.g, prm1, prm8, prms,
    by dsimp only [prm1, gMat, witnessGen]; norm_num, witness_three_ne_zero, halg1In,
    witnessNet_valid, networkReduction_complete (hp := hfact) (by decide) prms witnessNetInput
      witnessNet_valid⟩

/-- **Span-conditional special-soundness non-vacuity witness (`G = ZMod 65537`)**: constructs
explicit non-degenerate `NetworkParams` directly over `G = ZMod 65537` satisfying
`prms.HasNonzeroGen`, arithmetic parameter bounds (`2 < p`, `1 ≤ s`, `t + s + 3 ≤ p.size`,
`2^r - 1 ≤ (p - 1)/2`), `HonestNetworkInRange`, and `networkReduction_sound_of_inGSpan`. -/
theorem protocol_soundness_nonvacuity_witness :
    ∃ (_ : Fact (Nat.Prime 65537))
      (W X_in : Matrix (Fin 2) (Fin 2) ℤ)
      (gIn gOut : Fin (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) → ZMod 65537)
      (prms : NetworkParams 6 8 14 2 (.consMatMul W (.consReLU .nil)) gIn gOut),
      prms.HasNonzeroGen ∧
      HonestNetworkInRange 6 8 65537 14 2 (.consMatMul W (.consReLU .nil)) X_in ∧
      ∀ (sw : NetworkLayerSpanWitness 6 8 65537 14 2 (.consMatMul W (.consReLU .nil)))
        (tr : NetworkTranscriptTree 6 8 65537 14 2 (ZMod 65537)
          (.consMatMul W (.consReLU .nil))),
        sw.Valid 65537 prms tr.layer →
        tr.layer.ValidChallenges →
        tr.pIn = matrixCommit gIn (matrixIntCast 65537 (padMatrix X_in)) →
        (∀ leaf, ∃ P_out,
          (networkReduction (p := 65537) prms).verifier.outputOn () (tr.transcriptAt leaf) =
            some P_out) →
        match networkExtractOfSpan 65537 (.consMatMul W (.consReLU .nil)) X_in sw tr with
        | .honest => ∀ leaf P_out,
          (networkReduction (p := 65537) prms).verifier.outputOn () (tr.transcriptAt leaf) =
            some P_out →
          P_out = matrixCommit gOut (matrixIntCast 65537 (padMatrix
            (evalNetwork (t := 6) (s := 8) (.consMatMul W (.consReLU .nil)) X_in)))
        | .dlogRel rel => rel.Valid prms := by
  have hfact : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  let gMat : Fin (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) → ZMod 65537 := witnessGen _
  let hMat : Fin (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) → ZMod 65537 :=
    fun i => (i.val + 10 : ZMod 65537)
  let rpE : RangeProofParams (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) 8 (ZMod 65537) :=
    RangeProofParams.mk gMat hMat (witnessGen _) (witnessGen _) (3 : ZMod 65537)
  let rpC' : RangeProofParams (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) (6 + 2) (ZMod 65537) :=
    RangeProofParams.mk gMat hMat (witnessGen _) (witnessGen _) (3 : ZMod 65537)
  let prm1 : Alg1Params (Nat.clog 2 2) (Nat.clog 2 2) (Nat.clog 2 2) 8 6 (ZMod 65537) :=
    Alg1Params.mk gMat hMat gMat hMat hMat (3 : ZMod 65537) rpE rpC' rfl
  let rpY : RangeProofParams (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) 14 (ZMod 65537) :=
    RangeProofParams.mk gMat hMat (witnessGen _) (witnessGen _) (3 : ZMod 65537)
  let prm8 : Alg8Params (Nat.clog 2 2) (Nat.clog 2 2) 14 (ZMod 65537) :=
    Alg8Params.mk hMat hMat (3 : ZMod 65537) rpY
  let prmsReLU : NetworkParams 6 8 14 2 (.consReLU (.nil : FixedPointNetwork 6 8 2 2 2))
      prm1.gC prm8.g := (rfl : prm8.g = prm1.gC) ▸ NetworkParams.consReLU prm8 (.nil prm8.g)
  let prms : NetworkParams 6 8 14 2 (.consMatMul witnessNetWeight (.consReLU .nil))
      prm1.gB prm8.g := NetworkParams.consMatMul prm1 prmsReLU
  have hnz : prms.HasNonzeroGen := by
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, trivial⟩
    · change gMat 0 ≠ 0; dsimp only [gMat, witnessGen]; norm_num
    · change gMat 0 ≠ 0; dsimp only [gMat, witnessGen]; norm_num
  refine ⟨hfact, witnessNetWeight, witnessNetInput, prm1.gB, prm8.g, prms,
    hnz, witnessNet_valid, fun sw tr hsw hval hPin hacc => ?_⟩
  have hsound := networkReduction_sound_of_inGSpan 65537 (hp := hfact) (by decide) (by decide)
    (by decide) (by decide) prms witnessNetInput witnessNet_valid sw tr hsw hval hPin hacc
  cases hres : networkExtractOfSpan 65537 (.consMatMul witnessNetWeight (.consReLU .nil))
      witnessNetInput sw tr with
  | honest => rw [hres] at hsound; exact hsound
  | dlogRel rel => rw [hres] at hsound; exact hsound

/-- **Cyclic-group DLog extraction witness (`G = ZMod 17`)**: explicitly constructs a valid,
accepting `2 × 4^0` `PolyCommitTranscriptTree` over the prime-order cyclic group `ZMod 17` whose
leaves trigger `PolyCommitCheats` (claiming evaluation `2 ≠ 1` on committed constant `1`), and
applies the computable extractor `polyCommitCheatsExtract` directly to return a specific valid
non-trivial discrete-log tuple `rel` with `IsNonTrivialDLogRel g h u rel.alpha rel.beta rel.gamma`
in `ZMod 17`. -/
private lemma zmod17_1ne2 : (1 : ZMod 17) ≠ 2 := by decide
private lemma zmod17_2ne1 : (2 : ZMod 17) ≠ 1 := by decide
private lemma zmod17_c1 :
    (2 : ZMod 17) + 1 * 3 + 2 * (1 * 1) = 0 * 2 + 8 * 3 + 0 * 8 * (1 * 1) := by decide
private lemma zmod17_c2 :
    (2 : ZMod 17) + 1 * 3 + 2 * (2 * 1) = 0 * 2 + 3 * 3 + 0 * 3 * (2 * 1) := by decide

theorem cyclic_dlog_extraction_witness :
    ∃ (_ : Fact (Nat.Prime 17))
      (g h : Fin (2 ^ 0) → ZMod 17) (u P₁ : ZMod 17)
      (a₀ : (Fin 0 → Bool) → ZMod 17) (z : Fin 0 → ZMod 17)
      (tr : PolyCommitTranscriptTree 0 (ZMod 17) (ZMod 17)),
      P₁ = vectorCommit g (a₀ ∘ ((Equiv.equivPUnit (Fin 0 → Bool)).trans
        finOneEquiv.symm).symm) ∧
      tr.ipa.ValidChallenges ∧
      (∀ s p, PolyCommitCheats ((Equiv.equivPUnit (Fin 0 → Bool)).trans finOneEquiv.symm)
        g h u P₁ a₀ z (tr.transcriptAt s p)) ∧
      let rel := polyCommitCheatsExtract
        ((Equiv.equivPUnit (Fin 0 → Bool)).trans finOneEquiv.symm) a₀ z tr
      IsNonTrivialDLogRel g h u rel.alpha rel.beta rel.gamma := by
  have hfact : Fact (Nat.Prime 17) := ⟨by decide⟩
  let e : (Fin 0 → Bool) ≃ Fin (2 ^ 0) :=
    (Equiv.equivPUnit (Fin 0 → Bool)).trans finOneEquiv.symm
  let g : Fin (2 ^ 0) → ZMod 17 := fun _ => (2 : ZMod 17)
  let h : Fin (2 ^ 0) → ZMod 17 := fun _ => (3 : ZMod 17)
  let u : ZMod 17 := (1 : ZMod 17)
  let a₀ : (Fin 0 → Bool) → ZMod 17 := fun _ => (1 : ZMod 17)
  let z : Fin 0 → ZMod 17 := Fin.elim0
  let P₁ : ZMod 17 := (2 : ZMod 17)
  let twoUnit : (ZMod 17)ˣ := Units.mk0 (2 : ZMod 17) (by decide +revert)
  let trIpa : IpaTranscriptTree (ZMod 17) (ZMod 17) 0 :=
    { x₀ := (1 : (ZMod 17)ˣ), x₀' := twoUnit,
      tr₁ := .base (0 : ZMod 17) (8 : ZMod 17), tr₂ := .base (0 : ZMod 17) (3 : ZMod 17) }
  let tr : PolyCommitTranscriptTree 0 (ZMod 17) (ZMod 17) := { val := (2 : ZMod 17), ipa := trIpa }
  have hP₁ : P₁ = vectorCommit g (a₀ ∘ e.symm) := by
    simp [P₁, vectorCommit_def, g, a₀, smul_eq_mul]
  have hval : tr.ipa.ValidChallenges :=
    ⟨Units.ext_iff.ne.mpr (by dsimp only [tr, trIpa]; exact zmod17_1ne2), trivial, trivial⟩
  have hcheat : ∀ s p, PolyCommitCheats e g h u P₁ a₀ z (tr.transcriptAt s p) := by
    intro s p; refine ⟨⟨P₁, z, (2 : ZMod 17)⟩, ?_, ?_⟩
    · change (polyCommitOpenReduction e g h u).verifier.outputOn ⟨P₁, z⟩
        (Spec.Transcript.append [.prover (ZMod 17) (OracleInterface.full (ZMod 17))]
          (ipaSpec (ZMod 17) (ZMod 17) 0) ((2 : ZMod 17), ()) (trIpa.transcriptAt s p)) =
        some (⟨P₁, z, (2 : ZMod 17)⟩, ())
      rw [polyCommitOpen_outputOn_iff]; refine ⟨rfl, ?_⟩; rw [ipaReduction_outputOn_iff]
      have hmle : (mleBasisVec z ∘ e.symm) = fun _ => (1 : ZMod 17) := by
        ext i
        change (∏ j : Fin 0, (z j * Cslib.BitString.bitVal (ZMod 17) ((e.symm i) j) +
          (1 - z j) * (1 - Cslib.BitString.bitVal (ZMod 17) ((e.symm i) j)))) = 1
        exact Finset.prod_eq_one fun j _ => Fin.elim0 j
      cases s
      · have hbase : ipaBodyToTranscript (trIpa.transcriptAt false p).2 =
            (IpaTranscript.base (0 : ZMod 17) (8 : ZMod 17), Fin.elim0) := rfl
        have hx : (trIpa.transcriptAt false p).1 = (1 : (ZMod 17)ˣ) := rfl
        rw [hbase, hx, ipaVerify_base, hmle]
        change polyCommitOpenP P₁ h (fun _ => (1 : ZMod 17)) +
            (2 : ZMod 17) • ((1 : (ZMod 17)ˣ) : ZMod 17) • u =
          (0 : ZMod 17) • g ⟨0, by decide⟩ + (8 : ZMod 17) • h ⟨0, by decide⟩ +
            ((0 : ZMod 17) * (8 : ZMod 17)) • (((1 : (ZMod 17)ˣ) : ZMod 17) • u)
        rw [polyCommitOpenP_def, vectorCommit_def]
        simp only [P₁, g, h, u, smul_eq_mul, Units.val_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, pow_zero, one_nsmul]
        exact zmod17_c1
      · have hbase : ipaBodyToTranscript (trIpa.transcriptAt true p).2 =
            (IpaTranscript.base (0 : ZMod 17) (3 : ZMod 17), Fin.elim0) := rfl
        have hx : (trIpa.transcriptAt true p).1 = twoUnit := rfl
        rw [hbase, hx, ipaVerify_base, hmle]
        change polyCommitOpenP P₁ h (fun _ => (1 : ZMod 17)) +
            (2 : ZMod 17) • (twoUnit : ZMod 17) • u =
          (0 : ZMod 17) • g ⟨0, by decide⟩ + (3 : ZMod 17) • h ⟨0, by decide⟩ +
            ((0 : ZMod 17) * (3 : ZMod 17)) • ((twoUnit : ZMod 17) • u)
        rw [polyCommitOpenP_def, vectorCommit_def]
        simp only [P₁, g, h, u, smul_eq_mul, twoUnit, Units.val_mk0, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, pow_zero, one_nsmul]
        exact zmod17_c2
    · have hz : z = Cslib.BitString.bitPoint Fin.elim0 := funext fun i => Fin.elim0 i
      change (2 : ZMod 17) ≠ MvPolynomial.eval z (Cslib.BitString.multilinearExtension a₀)
      rw [hz, Cslib.BitString.eval_multilinearExtension]; simp only [a₀]
      exact zmod17_2ne1
  exact ⟨hfact, g, h, u, P₁, a₀, z, tr, hP₁, hval, hcheat,
    polyCommitCheats_tree_implies_dlogRel e g h u P₁ a₀ hP₁ z tr hval hcheat⟩

end Papers.arxiv_2505_17623
