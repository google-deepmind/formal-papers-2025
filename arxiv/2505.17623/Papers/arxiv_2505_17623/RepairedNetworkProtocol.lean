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


public import Papers.arxiv_2505_17623.RepairedLayerProtocols
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Repaired Modular Neural-Network Protocol (Unconditional Soundness)

Recursively stitches `repairedAlg1LayerReduction` and `repairedAlg8LayerReduction` along
`FixedPointNetwork`, eliminating all external `NetworkLayerSpanWitness` and `NetworkLayerInGSpan`
preconditions that are vulnerable to probability-1 zero-DLog forgeries in the verbatim
shared-generator protocol (see `ProtocolRefutations.lean`).

* **`repairedNetworkLayerReduction`, `repairedNetworkReduction`**: layer-by-layer and full repaired
  interactive network reductions with zero-error completeness.
* **Unconditional computable `Type`-level special soundness**: `repairedNetworkLayerReduction_sound`
  and `repairedNetworkReduction_sound`.
* **Unconditional non-compressing vector-space soundness**:
  `repairedNetworkLayerReduction_sound_noncompressing_idealization` and
  `repairedNetworkReduction_sound_noncompressing_idealization`.
* **Joint non-vacuity witness**: `repaired_protocol_nonvacuity_witness` over `ZMod 65537`.
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.BitString Cslib.Interactive Cslib.Probability Cslib.OracleSpec
open scoped ENNReal Cslib

/-! ### Repaired Modular `FixedPointNetwork` Protocol (Unconditional Soundness) -/

/-- Layer-by-layer repaired interactive protocol specification for `FixedPointNetwork`. -/
@[reducible, expose] def repairedNetworkLayerSpec (t s p r batch : ℕ) {G : Type} :
    ∀ {d_in d_out : ℕ}, FixedPointNetwork t s batch d_in d_out → Spec
  | _, _, .nil => []
  | d_in, _, .consMatMul (d_mid := d_mid) _ rest =>
      repairedAlg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t p G ++
        repairedNetworkLayerSpec t s p r batch rest (G := G)
  | d_in, _, .consReLU rest =>
      repairedAlg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G ++
        repairedNetworkLayerSpec t s p r batch rest (G := G)

/-- Full repaired interactive protocol specification for `FixedPointNetwork`. -/
@[reducible, expose] def repairedNetworkSpec (t s p r batch : ℕ)
    {d_in d_out : ℕ} {G : Type} (net : FixedPointNetwork t s batch d_in d_out) : Spec :=
  [.prover G (OracleInterface.full G)] ++ repairedNetworkLayerSpec t s p r batch net (G := G)

/-- Adaptation of `repairedAlg1LayerReduction` for a `consMatMul` network layer. -/
@[expose] noncomputable def repairedMatMulStepReduction {d_in d_mid s t batch : ℕ} (p : ℕ)
    [hp : Fact p.Prime] {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (W : Matrix (Fin d_mid) (Fin d_in) ℤ)
    (prm : Alg1Params (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (repairedAlg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t p G)
      G (Matrix (Fin (2 ^ Nat.clog 2 d_in)) (Fin (2 ^ Nat.clog 2 batch)) ℤ)
      G (Matrix (Fin (2 ^ Nat.clog 2 d_mid)) (Fin (2 ^ Nat.clog 2 batch)) ℤ) :=
  netMapIO
    (fun P_X => (matrixCommit prm.gA (matrixIntCast p (padMatrix W)), P_X))
    (fun X_pad => ⟨padMatrix W, X_pad⟩)
    (fun out => out.pC')
    (fun wit => wit.cPrimeInt)
    (repairedAlg1LayerReduction p prm)

/-- Adaptation of `repairedAlg8LayerReduction` for a `consReLU` network layer. -/
@[expose] noncomputable def repairedReluStepReduction {d_in r batch : ℕ} (p : ℕ)
    [hp : Fact p.Prime] {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params (Nat.clog 2 d_in) (Nat.clog 2 batch) r G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (repairedAlg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G)
      G (Matrix (Fin (2 ^ Nat.clog 2 d_in)) (Fin (2 ^ Nat.clog 2 batch)) ℤ)
      G (Matrix (Fin (2 ^ Nat.clog 2 d_in)) (Fin (2 ^ Nat.clog 2 batch)) ℤ) :=
  netMapIO id id (fun out => out.pB) (fun wit => wit.bInt) (repairedAlg8LayerReduction p prm)

/-- Composable **repaired modular neural-network layer reduction**. -/
@[expose] noncomputable def repairedNetworkLayerReduction {t s p r batch : ℕ} [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] :
    ∀ {d_in d_out : ℕ} {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G},
      NetworkParams t s r batch net g_in g_out →
      Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
        (repairedNetworkLayerSpec t s p r batch net (G := G))
        G (Matrix (Fin (2 ^ Nat.clog 2 d_in)) (Fin (2 ^ Nat.clog 2 batch)) ℤ)
        G (Matrix (Fin (2 ^ Nat.clog 2 d_out)) (Fin (2 ^ Nat.clog 2 batch)) ℤ)
  | _, _, _, _, _, .nil _ => pureCheckReduction id id (fun _ => true)
  | _, _, _, _, _, .consMatMul (W := W) prm restPrms =>
      (repairedMatMulStepReduction p W prm).append (repairedNetworkLayerReduction restPrms)
  | _, _, _, _, _, .consReLU prm restPrms =>
      (repairedReluStepReduction p prm).append (repairedNetworkLayerReduction restPrms)

/-- Full **repaired modular neural-network verification reduction**. -/
@[expose] noncomputable def repairedNetworkReduction {t s p r batch : ℕ} [hp : Fact p.Prime]
    {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {net : FixedPointNetwork t s batch d_in d_out}
    {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prms : NetworkParams t s r batch net g_in g_out) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (repairedNetworkSpec t s p r batch net (G := G))
      Unit (Matrix (Fin d_in) (Fin batch) ℤ)
      G (Matrix (Fin (2 ^ Nat.clog 2 d_out)) (Fin (2 ^ Nat.clog 2 batch)) ℤ) :=
  (networkInitSend p g_in).append (repairedNetworkLayerReduction prms)

/-- **Zero-error completeness of `repairedNetworkLayerReduction`**. -/
theorem repairedNetworkLayerReduction_complete {t s p r batch : ℕ} [hp : Fact p.Prime]
    (hs : 1 ≤ s) :
    ∀ {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
      {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
      (prms : NetworkParams t s r batch net g_in g_out)
      (X_in : Matrix (Fin d_in) (Fin batch) ℤ),
      HonestNetworkInRange t s p r batch net X_in →
      (repairedNetworkLayerReduction (p := p) prms).Complete World.plain
        (fun P_in X_pad =>
          P_in = matrixCommit g_in (matrixIntCast p (padMatrix X_in)) ∧
          X_pad = padMatrix X_in)
        (fun P_out Y_pad =>
          P_out = matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork net X_in))) ∧
          Y_pad = padMatrix (evalNetwork net X_in))
        0 := by
  intro d_in d_out G _ _ net g_in g_out prms
  induction prms with
  | nil g =>
    intro X_in _
    rw [evalNetwork_nil]
    exact pureCheckReduction_complete fun _ _ ⟨hP, hX⟩ => ⟨rfl, hP, hX⟩
  | @consMatMul d_in d_mid d_out W rest g_out prm restPrms ih =>
    intro X_in ⟨hfp, hrest⟩
    have hstep : (repairedMatMulStepReduction p W prm).Complete World.plain
        (fun P_in X_pad =>
          P_in = matrixCommit prm.gB (matrixIntCast p (padMatrix X_in)) ∧
          X_pad = padMatrix X_in)
        (fun P_mid X_mid_pad =>
          P_mid = matrixCommit prm.gC (matrixIntCast p (padMatrix (matrixRoundOp s (W * X_in)))) ∧
          X_mid_pad = padMatrix (matrixRoundOp s (W * X_in)))
        0 := by
      refine netMapIO_complete ?_ ?_ (repairedAlg1LayerReduction_complete_fixed p hs prm
        ⟨padMatrix W, padMatrix X_in⟩)
      · intro P_in X_pad ⟨hP, hX⟩
        refine ⟨⟨rfl, by rw [← hX] at hP; exact hP, ?_⟩, congrArg (Alg1Wit.mk (padMatrix W)) hX⟩
        rw [hX, ← padMatrix_mul]; exact isFixedPoint_padMatrix hfp
      · intro out wit ⟨hout, hA, hB⟩
        dsimp only at hA hB
        rw [hout.2.2.2.1, hout.2.2.2.2.1, hA, hB, ← padMatrix_mul, ← padMatrix_roundOp hs]
        exact ⟨rfl, rfl⟩
    have hnext := ih (matrixRoundOp s (W * X_in)) hrest
    rw [evalNetwork_consMatMul]
    simpa only [repairedNetworkLayerReduction, zero_add] using hstep.append hnext
  | @consReLU d_in d_out rest g_out prm restPrms ih =>
    intro X_in ⟨hsym, hlt, hrest⟩
    have hstep : (repairedReluStepReduction p prm).Complete World.plain
        (fun P_in X_pad =>
          P_in = matrixCommit prm.g (matrixIntCast p (padMatrix X_in)) ∧
          X_pad = padMatrix X_in)
        (fun P_mid X_mid_pad =>
          P_mid = matrixCommit prm.g (matrixIntCast p (padMatrix (matrixReLU X_in))) ∧
          X_mid_pad = padMatrix (matrixReLU X_in))
        0 := by
      refine netMapIO_complete ?_ ?_ (repairedAlg8LayerReduction_complete_fixed p prm
        (padMatrix X_in))
      · intro P_in X_pad ⟨hP, hX⟩
        refine ⟨⟨by rw [← hX] at hP; exact hP, ?_, ?_⟩, hX⟩
        · rw [hX]; exact padMatrix_mem_symmetricResidueSet hsym
        · rw [hX]; exact padMatrix_abs_lt hlt
      · intro out wit ⟨hout, hA⟩
        rw [hout.2.1, hout.2.2.1, hA, padMatrix_relu]
        exact ⟨rfl, rfl⟩
    have hnext := ih (matrixReLU X_in) hrest
    rw [evalNetwork_consReLU]
    simpa only [repairedNetworkLayerReduction, zero_add] using hstep.append hnext

/-- **Zero-error completeness of full `repairedNetworkReduction`**. -/
theorem repairedNetworkReduction_complete {t s p r batch : ℕ} [hp : Fact p.Prime]
    (hs : 1 ≤ s) {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {net : FixedPointNetwork t s batch d_in d_out}
    {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prms : NetworkParams t s r batch net g_in g_out)
    (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
    (hvalid : HonestNetworkInRange t s p r batch net X_in) :
    (repairedNetworkReduction (p := p) prms).Complete World.plain
      (fun _ wit => wit = X_in)
      (fun P_out Y_pad =>
        P_out = matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork net X_in))) ∧
        Y_pad = padMatrix (evalNetwork net X_in))
      0 := by
  have h1 := networkInitSend_complete_fixed p g_in X_in
  have h := h1.append (repairedNetworkLayerReduction_complete (p := p) hs prms X_in hvalid)
  dsimp only [repairedNetworkReduction]
  simpa only [zero_add] using h

/-- Leaf index type for `RepairedNetworkLayerTranscriptTree`. -/
@[reducible, expose] def RepairedNetworkLayerLeafIdx (t s r batch : ℕ) :
    ∀ {d_in d_out : ℕ}, FixedPointNetwork t s batch d_in d_out → Type
  | _, _, .nil => Unit
  | d_in, _, .consMatMul (d_mid := d_mid) _ rest =>
      RepairedAlg1LayerLeafIdx (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t ×
        RepairedNetworkLayerLeafIdx t s r batch rest
  | d_in, _, .consReLU rest =>
      RepairedAlg8LayerLeafIdx (Nat.clog 2 d_in) (Nat.clog 2 batch) r ×
        RepairedNetworkLayerLeafIdx t s r batch rest

/-- Canonical nonempty inhabitant of `RepairedNetworkLayerLeafIdx`. -/
@[expose] def RepairedNetworkLayerLeafIdx.default (t s r batch : ℕ) :
    ∀ {d_in d_out : ℕ} (net : FixedPointNetwork t s batch d_in d_out),
      RepairedNetworkLayerLeafIdx t s r batch net
  | _, _, .nil => ()
  | d_in, _, .consMatMul (d_mid := d_mid) _ rest =>
      ((Alg1LayerLeafIdx.default (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t,
          (fun _ => 0, fun _ => 0)),
        RepairedNetworkLayerLeafIdx.default t s r batch rest)
  | d_in, _, .consReLU rest =>
      ((Alg8LayerLeafIdx.default (Nat.clog 2 d_in) (Nat.clog 2 batch) r, fun _ => 0),
        RepairedNetworkLayerLeafIdx.default t s r batch rest)

/-- Transcript tree for `repairedNetworkLayerReduction` (no external span witness needed). -/
inductive RepairedNetworkLayerTranscriptTree (t s p r batch : ℕ) (G : Type) :
    ∀ {d_in d_out : ℕ}, FixedPointNetwork t s batch d_in d_out → Type where
  /-- Empty network transcript tree. -/
  | nil {d : ℕ} :
      RepairedNetworkLayerTranscriptTree t s p r batch G (.nil : FixedPointNetwork t s batch d d)
  /-- Repaired `MatMul + Round` head tree and continuation subtrees. -/
  | consMatMul {d_in d_mid d_out : ℕ} (W : Matrix (Fin d_mid) (Fin d_in) ℤ)
      {rest : FixedPointNetwork t s batch d_mid d_out}
      (layer : RepairedAlg1LayerTranscriptTree (Nat.clog 2 d_mid) (Nat.clog 2 d_in)
        (Nat.clog 2 batch) s t p G)
      (restTree : RepairedAlg1LayerLeafIdx (Nat.clog 2 d_mid) (Nat.clog 2 d_in)
          (Nat.clog 2 batch) s t →
        RepairedNetworkLayerTranscriptTree t s p r batch G rest) :
      RepairedNetworkLayerTranscriptTree t s p r batch G (.consMatMul W rest)
  /-- Repaired `ReLU` head tree and continuation subtrees. -/
  | consReLU {d_in d_out : ℕ} {rest : FixedPointNetwork t s batch d_in d_out}
      (layer : RepairedAlg8LayerTranscriptTree (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G)
      (restTree : RepairedAlg8LayerLeafIdx (Nat.clog 2 d_in) (Nat.clog 2 batch) r →
        RepairedNetworkLayerTranscriptTree t s p r batch G rest) :
      RepairedNetworkLayerTranscriptTree t s p r batch G (.consReLU rest)

/-- Challenge validity predicate for `RepairedNetworkLayerTranscriptTree`. -/
@[expose] def RepairedNetworkLayerTranscriptTree.ValidChallenges {t s p r batch : ℕ} {G : Type} :
    ∀ {d_in d_out : ℕ} {net : FixedPointNetwork t s batch d_in d_out},
      RepairedNetworkLayerTranscriptTree t s p r batch G net → Prop
  | _, _, _, .nil => True
  | _, _, _, .consMatMul _ layer restTree =>
      layer.ValidChallenges ∧ ∀ leaf₁, (restTree leaf₁).ValidChallenges
  | _, _, _, .consReLU layer restTree =>
      layer.ValidChallenges ∧ ∀ leaf₁, (restTree leaf₁).ValidChallenges

/-- Concrete transcript of `RepairedNetworkLayerTranscriptTree` at `leaf`. -/
@[expose] def RepairedNetworkLayerTranscriptTree.transcriptAt {t s p r batch : ℕ} {G : Type} :
    ∀ {d_in d_out : ℕ} {net : FixedPointNetwork t s batch d_in d_out},
      RepairedNetworkLayerTranscriptTree t s p r batch G net →
      RepairedNetworkLayerLeafIdx t s r batch net →
      Spec.Transcript (repairedNetworkLayerSpec t s p r batch net (G := G))
  | _, _, _, .nil, _ => ()
  | _, _, _, .consMatMul _ layer restTree, leaf =>
      Spec.Transcript.append _ _ (layer.transcriptAt leaf.1) ((restTree leaf.1).transcriptAt leaf.2)
  | _, _, _, .consReLU layer restTree, leaf =>
      Spec.Transcript.append _ _ (layer.transcriptAt leaf.1) ((restTree leaf.1).transcriptAt leaf.2)

/-- Computable search over `RepairedAlg1LayerLeafIdx`. -/
@[expose] def findSomeRepairedAlg1LayerLeaf {α : Type*} {ℓn ℓm ℓk s t : ℕ}
    (f : RepairedAlg1LayerLeafIdx ℓn ℓm ℓk s t → Option α) : Option α :=
  findSomeAlg1LayerLeaf fun leaf₁ =>
    findSomeFinFun 3 fun p₁ =>
      findSomeFinFun 3 fun p₂ =>
        f (leaf₁, (p₁, p₂))

theorem findSomeRepairedAlg1LayerLeaf_eq_none {α : Type*} {ℓn ℓm ℓk s t : ℕ}
    (f : RepairedAlg1LayerLeafIdx ℓn ℓm ℓk s t → Option α) :
    findSomeRepairedAlg1LayerLeaf f = none ↔ ∀ leaf, f leaf = none := by
  simp only [findSomeRepairedAlg1LayerLeaf, findSomeAlg1LayerLeaf_eq_none,
    findSomeFinFun_eq_none, Prod.forall]

theorem findSomeRepairedAlg1LayerLeaf_eq_some {α : Type*} {ℓn ℓm ℓk s t : ℕ}
    (f : RepairedAlg1LayerLeafIdx ℓn ℓm ℓk s t → Option α) (a : α) :
    findSomeRepairedAlg1LayerLeaf f = some a → ∃ leaf, f leaf = some a := by
  intro h
  obtain ⟨leaf₁, h⟩ := findSomeAlg1LayerLeaf_eq_some _ a h
  obtain ⟨p₁, h⟩ := findSomeFinFun_eq_some _ a h
  obtain ⟨p₂, h⟩ := findSomeFinFun_eq_some _ a h
  exact ⟨(leaf₁, (p₁, p₂)), h⟩

/-- Computable search over `RepairedAlg8LayerLeafIdx`. -/
@[expose] def findSomeRepairedAlg8LayerLeaf {α : Type*} {ℓn ℓk r : ℕ}
    (f : RepairedAlg8LayerLeafIdx ℓn ℓk r → Option α) : Option α :=
  findSomeAlg8LayerLeaf fun leaf₁ =>
    findSomeFinFun 3 fun p₀ => f (leaf₁, p₀)

theorem findSomeRepairedAlg8LayerLeaf_eq_none {α : Type*} {ℓn ℓk r : ℕ}
    (f : RepairedAlg8LayerLeafIdx ℓn ℓk r → Option α) :
    findSomeRepairedAlg8LayerLeaf f = none ↔ ∀ leaf, f leaf = none := by
  simp only [findSomeRepairedAlg8LayerLeaf, findSomeAlg8LayerLeaf_eq_none,
    findSomeFinFun_eq_none, Prod.forall]

theorem findSomeRepairedAlg8LayerLeaf_eq_some {α : Type*} {ℓn ℓk r : ℕ}
    (f : RepairedAlg8LayerLeafIdx ℓn ℓk r → Option α) (a : α) :
    findSomeRepairedAlg8LayerLeaf f = some a → ∃ leaf, f leaf = some a := by
  intro h
  obtain ⟨leaf₁, h⟩ := findSomeAlg8LayerLeaf_eq_some _ a h
  obtain ⟨p₀, h⟩ := findSomeFinFun_eq_some _ a h
  exact ⟨(leaf₁, p₀), h⟩

/-- Convert an `Option (NetworkDLogRelTuple ...)` into `NetworkExtractResult`. -/
@[expose] def repOptToNetworkExtractResult {t s r batch p : ℕ} {d_in d_out : ℕ}
    {net : FixedPointNetwork t s batch d_in d_out} :
    Option (NetworkDLogRelTuple t s r batch (ZMod p) net) → NetworkExtractResult t s p r batch net
  | none => .honest
  | some rel => .dlogRel rel

/-- Wrap a tail `NetworkExtractResult` into
`Option (NetworkDLogRelTuple ... (.consMatMul W rest))`. -/
@[expose] def repResToTailMatMul {t s r batch p : ℕ} {d_in d_mid d_out : ℕ}
    {W : Matrix (Fin d_mid) (Fin d_in) ℤ} {rest : FixedPointNetwork t s batch d_mid d_out} :
    NetworkExtractResult t s p r batch rest →
    Option (NetworkDLogRelTuple t s r batch (ZMod p) (.consMatMul W rest))
  | .honest => none
  | .dlogRel rel => some (NetworkDLogRelTuple.tailMatMul rel)

/-- Wrap a tail `NetworkExtractResult` into `Option (NetworkDLogRelTuple ... (.consReLU rest))`. -/
@[expose] def resToTailReLU {t s r batch p : ℕ} {d_in d_out : ℕ}
    {rest : FixedPointNetwork t s batch d_in d_out} :
    NetworkExtractResult t s p r batch rest →
    Option (NetworkDLogRelTuple t s r batch (ZMod p) (.consReLU rest))
  | .honest => none
  | .dlogRel rel => some (NetworkDLogRelTuple.tailReLU rel)

/-- Unconditional computable `Type`-level soundness extractor for `repairedNetworkLayerReduction`
(no `NetworkLayerSpanWitness` required). -/
@[expose] def repairedNetworkLayerExtract {t s r batch : ℕ} (p : ℕ) [Fact p.Prime] {G : Type} :
    ∀ {d_in d_out : ℕ} (net : FixedPointNetwork t s batch d_in d_out),
      Matrix (Fin d_in) (Fin batch) ℤ →
      RepairedNetworkLayerTranscriptTree t s p r batch G net →
      NetworkExtractResult t s p r batch net
  | _, _, .nil, _, .nil => .honest
  | _, _, .consMatMul W rest, X_in, .consMatMul _ layer restTree =>
      match repairedAlg1LayerExtract p ⟨padMatrix W, padMatrix X_in⟩ layer with
      | .dlogRel rel => .dlogRel (.headMatMul rel)
      | .honest =>
          let X_next := matrixRoundOp s (W * X_in)
          repOptToNetworkExtractResult <| findSomeRepairedAlg1LayerLeaf fun leaf₁ =>
            repResToTailMatMul (repairedNetworkLayerExtract p rest X_next (restTree leaf₁))
  | _, _, .consReLU rest, X_in, .consReLU layer restTree =>
      match repairedAlg8LayerExtract p (padMatrix X_in) layer with
      | .dlogRel rel => .dlogRel (.headReLU rel)
      | .honest =>
          let X_next := matrixReLU X_in
          repOptToNetworkExtractResult <| findSomeRepairedAlg8LayerLeaf fun leaf₁ =>
            resToTailReLU (repairedNetworkLayerExtract p rest X_next (restTree leaf₁))

/-- **Unconditional computable special soundness of `repairedNetworkLayerReduction`**: zero
external span witnesses or generator-span assumptions needed. -/
theorem repairedNetworkLayerReduction_sound {t s r batch : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hp2 : 2 < p) (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size) (hr : 2 ^ r - 1 ≤ (p - 1) / 2) :
    ∀ {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
      {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
      (prms : NetworkParams t s r batch net g_in g_out)
      (P_in : G) (X_in : Matrix (Fin d_in) (Fin batch) ℤ),
      P_in = matrixCommit g_in (matrixIntCast p (padMatrix X_in)) →
      HonestNetworkInRange t s p r batch net X_in →
      ∀ (tr : RepairedNetworkLayerTranscriptTree t s p r batch G net),
      tr.ValidChallenges →
      (∀ leaf, ∃ P_out,
        (repairedNetworkLayerReduction (p := p) prms).verifier.outputOn P_in
          (tr.transcriptAt leaf) = some P_out) →
      match repairedNetworkLayerExtract p net X_in tr with
      | .honest => ∀ leaf P_out,
        (repairedNetworkLayerReduction (p := p) prms).verifier.outputOn P_in
          (tr.transcriptAt leaf) = some P_out →
        P_out = matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork net X_in)))
      | .dlogRel rel => rel.Valid prms := by
  intro d_in d_out G _ _ net g_in g_out prms
  induction prms with
  | nil g =>
    intro P_in X_in hP_in _ tr _ _
    cases tr with
    | nil =>
      dsimp only [repairedNetworkLayerExtract]
      intro leaf P_out hout
      dsimp only [repairedNetworkLayerReduction] at hout
      rw [Verifier.outputOn_pureCheckReduction] at hout
      simp only [ite_true, Option.some.injEq] at hout
      rw [← hout, hP_in, evalNetwork_nil]
      rfl
  | @consMatMul d_in d_mid d_out W rest g_out prm restPrms ih =>
    intro P_in X_in hP_in hvalid tr hval hacc
    cases tr with
    | consMatMul _ layer restTree =>
      obtain ⟨hfp, hrest⟩ := hvalid
      let P_W := matrixCommit prm.gA (matrixIntCast p (padMatrix W))
      let X_next := matrixRoundOp s (W * X_in)
      let P_next_hon := matrixCommit prm.gC (matrixIntCast p (padMatrix X_next))
      have hlayer_acc : ∀ leaf₁, ∃ out₁,
          (repairedAlg1LayerReduction p prm).verifier.outputOn (P_W, P_in)
            (layer.transcriptAt leaf₁) = some out₁ := by
        intro leaf₁
        obtain ⟨P_out, hout⟩ := hacc (leaf₁, RepairedNetworkLayerLeafIdx.default t s r batch rest)
        dsimp only [repairedNetworkLayerReduction, RepairedNetworkLayerTranscriptTree.transcriptAt,
          Reduction.append] at hout
        rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout
        obtain ⟨P_mid, hmid, _⟩ := hout
        dsimp only [repairedMatMulStepReduction] at hmid
        rw [netMapIO_outputOn] at hmid
        obtain ⟨out₁, hout₁, _⟩ := Option.map_eq_some_iff.mp hmid
        exact ⟨out₁, hout₁⟩
      have hrel1 : alg1LayerInRel p prm (P_W, P_in) ⟨padMatrix W, padMatrix X_in⟩ := by
        refine ⟨rfl, hP_in, ?_⟩
        rw [← padMatrix_mul]; exact isFixedPoint_padMatrix hfp
      have hsound1 := repairedAlg1LayerReduction_sound p hp2 hs hbits prm P_W P_in
        ⟨padMatrix W, padMatrix X_in⟩ hrel1 layer hval.1 hlayer_acc
      simp only [repairedNetworkLayerExtract]
      cases hhead : repairedAlg1LayerExtract p ⟨padMatrix W, padMatrix X_in⟩ layer with
      | dlogRel rel => rw [hhead] at hsound1; exact hsound1
      | honest =>
        rw [hhead] at hsound1
        have h1_hon : ∀ leaf₁ out₁,
            (repairedAlg1LayerReduction p prm).verifier.outputOn (P_W, P_in)
              (layer.transcriptAt leaf₁) = some out₁ →
            out₁.pC' = P_next_hon := fun leaf₁ out₁ hout₁ => by
          refine (hsound1 leaf₁ out₁ hout₁).2.trans ?_
          dsimp only [P_next_hon, X_next]
          rw [padMatrix_roundOp hs, padMatrix_mul]
        have hrest_acc : ∀ leaf₁ leafRest', ∃ P_out',
            (repairedNetworkLayerReduction (p := p) restPrms).verifier.outputOn P_next_hon
              ((restTree leaf₁).transcriptAt leafRest') = some P_out' := by
          intro leaf₁ leafRest'
          obtain ⟨P_out', hout'⟩ := hacc (leaf₁, leafRest')
          dsimp only [repairedNetworkLayerReduction,
            RepairedNetworkLayerTranscriptTree.transcriptAt, Reduction.append] at hout'
          rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout'
          obtain ⟨P_mid, hmid, hrest_out⟩ := hout'
          dsimp only [repairedMatMulStepReduction] at hmid
          rw [netMapIO_outputOn] at hmid
          obtain ⟨out₁, hout₁, rfl⟩ := Option.map_eq_some_iff.mp hmid
          rw [h1_hon leaf₁ out₁ hout₁] at hrest_out
          exact ⟨P_out', hrest_out⟩
        cases hrestFind : findSomeRepairedAlg1LayerLeaf fun leaf₁ =>
            repResToTailMatMul (repairedNetworkLayerExtract p rest X_next (restTree leaf₁)) with
        | some rel =>
          dsimp only [repOptToNetworkExtractResult]
          obtain ⟨leaf₁, hleaf₁⟩ := findSomeRepairedAlg1LayerLeaf_eq_some _ rel hrestFind
          have hih := ih P_next_hon X_next rfl hrest (restTree leaf₁) (hval.2 leaf₁)
            (hrest_acc leaf₁)
          cases hrestRes : repairedNetworkLayerExtract p rest X_next (restTree leaf₁) with
          | honest => rw [hrestRes] at hleaf₁; cases hleaf₁
          | dlogRel rel' =>
            rw [hrestRes] at hleaf₁ hih
            dsimp only [repResToTailMatMul] at hleaf₁
            cases hleaf₁; exact hih
        | none =>
          dsimp only [repOptToNetworkExtractResult]
          rw [findSomeRepairedAlg1LayerLeaf_eq_none] at hrestFind
          intro leaf P_out hout
          rcases leaf with ⟨leaf₁, leafRest⟩
          have hleaf₁ := hrestFind leaf₁
          have hih := ih P_next_hon X_next rfl hrest (restTree leaf₁) (hval.2 leaf₁)
            (hrest_acc leaf₁)
          have hrest_hon :
              repairedNetworkLayerExtract p rest X_next (restTree leaf₁) = .honest := by
            cases hres : repairedNetworkLayerExtract p rest X_next (restTree leaf₁) with
            | honest => rfl
            | dlogRel _ => rw [hres] at hleaf₁; cases hleaf₁
          rw [hrest_hon] at hih
          dsimp only [repairedNetworkLayerReduction,
            RepairedNetworkLayerTranscriptTree.transcriptAt, Reduction.append] at hout
          rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout
          obtain ⟨P_mid, hmid, hrest_out⟩ := hout
          dsimp only [repairedMatMulStepReduction] at hmid
          rw [netMapIO_outputOn] at hmid
          obtain ⟨out₁, hout₁, rfl⟩ := Option.map_eq_some_iff.mp hmid
          rw [h1_hon leaf₁ out₁ hout₁] at hrest_out
          rw [evalNetwork_consMatMul]
          exact hih leafRest P_out hrest_out
  | @consReLU d_in d_out rest g_out prm restPrms ih =>
    intro P_in X_in hP_in hvalid tr hval hacc
    cases tr with
    | consReLU layer restTree =>
      obtain ⟨hsym, _, hrest⟩ := hvalid
      let X_next := matrixReLU X_in
      let P_next_hon := matrixCommit prm.g (matrixIntCast p (padMatrix X_next))
      have hlayer_acc : ∀ leaf₁, ∃ out₁,
          (repairedAlg8LayerReduction p prm).verifier.outputOn P_in
            (layer.transcriptAt leaf₁) = some out₁ := by
        intro leaf₁
        obtain ⟨P_out, hout⟩ := hacc (leaf₁, RepairedNetworkLayerLeafIdx.default t s r batch rest)
        dsimp only [repairedNetworkLayerReduction, RepairedNetworkLayerTranscriptTree.transcriptAt,
          Reduction.append] at hout
        rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout
        obtain ⟨P_mid, hmid, _⟩ := hout
        dsimp only [repairedReluStepReduction] at hmid
        rw [netMapIO_outputOn] at hmid
        obtain ⟨out₁, hout₁, _⟩ := Option.map_eq_some_iff.mp hmid
        exact ⟨out₁, hout₁⟩
      have hsound1 := repairedAlg8LayerReduction_sound p hp2 hr prm P_in (padMatrix X_in)
        hP_in (padMatrix_mem_symmetricResidueSet hsym) layer hval.1 hlayer_acc
      simp only [repairedNetworkLayerExtract]
      cases hhead : repairedAlg8LayerExtract p (padMatrix X_in) layer with
      | dlogRel rel => rw [hhead] at hsound1; exact hsound1
      | honest =>
        rw [hhead] at hsound1
        have h1_hon : ∀ leaf₁ out₁,
            (repairedAlg8LayerReduction p prm).verifier.outputOn P_in
              (layer.transcriptAt leaf₁) = some out₁ →
            out₁.pB = P_next_hon := fun leaf₁ out₁ hout₁ => by
          refine (hsound1 leaf₁ out₁ hout₁).trans ?_
          dsimp only [P_next_hon, X_next]
          rw [padMatrix_relu]
        have hrest_acc : ∀ leaf₁ leafRest', ∃ P_out',
            (repairedNetworkLayerReduction (p := p) restPrms).verifier.outputOn P_next_hon
              ((restTree leaf₁).transcriptAt leafRest') = some P_out' := by
          intro leaf₁ leafRest'
          obtain ⟨P_out', hout'⟩ := hacc (leaf₁, leafRest')
          dsimp only [repairedNetworkLayerReduction,
            RepairedNetworkLayerTranscriptTree.transcriptAt, Reduction.append] at hout'
          rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout'
          obtain ⟨P_mid, hmid, hrest_out⟩ := hout'
          dsimp only [repairedReluStepReduction] at hmid
          rw [netMapIO_outputOn] at hmid
          obtain ⟨out₁, hout₁, rfl⟩ := Option.map_eq_some_iff.mp hmid
          rw [h1_hon leaf₁ out₁ hout₁] at hrest_out
          exact ⟨P_out', hrest_out⟩
        cases hrestFind : findSomeRepairedAlg8LayerLeaf fun leaf₁ =>
            resToTailReLU (repairedNetworkLayerExtract p rest X_next (restTree leaf₁)) with
        | some rel =>
          dsimp only [repOptToNetworkExtractResult]
          obtain ⟨leaf₁, hleaf₁⟩ := findSomeRepairedAlg8LayerLeaf_eq_some _ rel hrestFind
          have hih := ih P_next_hon X_next rfl hrest (restTree leaf₁) (hval.2 leaf₁)
            (hrest_acc leaf₁)
          cases hrestRes : repairedNetworkLayerExtract p rest X_next (restTree leaf₁) with
          | honest => rw [hrestRes] at hleaf₁; cases hleaf₁
          | dlogRel rel' =>
            rw [hrestRes] at hleaf₁ hih
            dsimp only [resToTailReLU] at hleaf₁
            cases hleaf₁; exact hih
        | none =>
          dsimp only [repOptToNetworkExtractResult]
          rw [findSomeRepairedAlg8LayerLeaf_eq_none] at hrestFind
          intro leaf P_out hout
          rcases leaf with ⟨leaf₁, leafRest⟩
          have hleaf₁ := hrestFind leaf₁
          have hih := ih P_next_hon X_next rfl hrest (restTree leaf₁) (hval.2 leaf₁)
            (hrest_acc leaf₁)
          have hrest_hon :
              repairedNetworkLayerExtract p rest X_next (restTree leaf₁) = .honest := by
            cases hres : repairedNetworkLayerExtract p rest X_next (restTree leaf₁) with
            | honest => rfl
            | dlogRel _ => rw [hres] at hleaf₁; cases hleaf₁
          rw [hrest_hon] at hih
          dsimp only [repairedNetworkLayerReduction,
            RepairedNetworkLayerTranscriptTree.transcriptAt, Reduction.append] at hout
          rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout
          obtain ⟨P_mid, hmid, hrest_out⟩ := hout
          dsimp only [repairedReluStepReduction] at hmid
          rw [netMapIO_outputOn] at hmid
          obtain ⟨out₁, hout₁, rfl⟩ := Option.map_eq_some_iff.mp hmid
          rw [h1_hon leaf₁ out₁ hout₁] at hrest_out
          rw [evalNetwork_consReLU]
          exact hih leafRest P_out hrest_out

/-- Full transcript tree for `repairedNetworkReduction`. -/
structure RepairedNetworkTranscriptTree (t s p r batch : ℕ) (G : Type) {d_in d_out : ℕ}
    (net : FixedPointNetwork t s batch d_in d_out) where
  /-- Prover's initial input commitment `P_in`. -/
  pIn : G
  /-- Repaired layer-by-layer transcript tree. -/
  layer : RepairedNetworkLayerTranscriptTree t s p r batch G net

/-- Concrete transcript of `RepairedNetworkTranscriptTree` at `leaf`. -/
@[expose] def RepairedNetworkTranscriptTree.transcriptAt {t s p r batch : ℕ} {G : Type}
    {d_in d_out : ℕ} {net : FixedPointNetwork t s batch d_in d_out}
    (tr : RepairedNetworkTranscriptTree t s p r batch G net)
    (leaf : RepairedNetworkLayerLeafIdx t s r batch net) :
    Spec.Transcript (repairedNetworkSpec t s p r batch net (G := G)) :=
  Spec.Transcript.append [.prover G (OracleInterface.full G)]
    (repairedNetworkLayerSpec t s p r batch net (G := G)) (tr.pIn, ()) (tr.layer.transcriptAt leaf)

/-- Unconditional computable `Type`-level soundness extractor for `repairedNetworkReduction`. -/
@[expose] def repairedNetworkExtract {t s r batch : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    {d_in d_out : ℕ} (net : FixedPointNetwork t s batch d_in d_out)
    (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
    (tr : RepairedNetworkTranscriptTree t s p r batch G net) :
    NetworkExtractResult t s p r batch net :=
  repairedNetworkLayerExtract p net X_in tr.layer

/-- **Unconditional computable special soundness of full `repairedNetworkReduction`**: zero
external span witnesses or generator-span assumptions needed. -/
theorem repairedNetworkReduction_sound {t s r batch : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hp2 : 2 < p) (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size) (hr : 2 ^ r - 1 ≤ (p - 1) / 2)
    {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {net : FixedPointNetwork t s batch d_in d_out}
    {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prms : NetworkParams t s r batch net g_in g_out)
    (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
    (hvalid : HonestNetworkInRange t s p r batch net X_in)
    (tr : RepairedNetworkTranscriptTree t s p r batch G net)
    (hval : tr.layer.ValidChallenges)
    (hPin : tr.pIn = matrixCommit g_in (matrixIntCast p (padMatrix X_in)))
    (hacc : ∀ leaf, ∃ P_out,
      (repairedNetworkReduction (p := p) prms).verifier.outputOn () (tr.transcriptAt leaf) =
        some P_out) :
    match repairedNetworkExtract p net X_in tr with
    | .honest => ∀ leaf P_out,
      (repairedNetworkReduction (p := p) prms).verifier.outputOn () (tr.transcriptAt leaf) =
        some P_out →
        P_out = matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork net X_in)))
    | .dlogRel rel => rel.Valid prms := by
  have hunpack : ∀ leaf P_out,
      (repairedNetworkReduction (p := p) prms).verifier.outputOn () (tr.transcriptAt leaf) =
        some P_out →
      (repairedNetworkLayerReduction (p := p) prms).verifier.outputOn tr.pIn
        (tr.layer.transcriptAt leaf) = some P_out := by
    intro leaf P_out hout
    dsimp only [repairedNetworkReduction, RepairedNetworkTranscriptTree.transcriptAt,
      Reduction.append] at hout
    rw [outputOn_append, Spec.Transcript.split_append] at hout
    have hq0 : (networkInitSend p g_in).verifier.outputOn () (tr.pIn, ()) = some tr.pIn := rfl
    rw [hq0, Option.bind_some] at hout
    exact hout
  have hsound := repairedNetworkLayerReduction_sound p hp2 hs hbits hr prms tr.pIn X_in hPin
    hvalid tr.layer hval
    (fun leaf => let ⟨P_out, hout⟩ := hacc leaf; ⟨P_out, hunpack leaf P_out hout⟩)
  dsimp only [repairedNetworkExtract]
  cases hres : repairedNetworkLayerExtract p net X_in tr.layer with
  | honest =>
    rw [hres] at hsound
    exact fun leaf P_out hout => hsound leaf P_out (hunpack leaf P_out hout)
  | dlogRel rel => rw [hres] at hsound; exact hsound

/-- Layer-by-layer cryptographic cheating predicate for `repairedNetworkLayerReduction`. -/
@[expose] def RepairedNetworkCryptoCheats {t s r batch : ℕ} (p : ℕ) [Fact p.Prime] :
    ∀ {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
      {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G},
      NetworkParams t s r batch net g_in g_out →
      Matrix (Fin d_in) (Fin batch) ℤ →
      Spec.Transcript (repairedNetworkLayerSpec t s p r batch net (G := G)) → Prop
  | _, _, _, _, _, _, _, _, .nil _, _, _ => False
  | d_in, _, G, _, _, _, _, _, .consMatMul (d_mid := d_mid) (W := W) prm restPrms, X_in, τ =>
      let sLayer :=
        repairedAlg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t p G
      let sp := Spec.Transcript.split sLayer (repairedNetworkLayerSpec t s p r batch _ (G := G)) τ
      let τ_alg1 := (Spec.Transcript.split
        (alg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t p G)
        (alg1SpanTailSpec (Nat.clog 2 d_mid) (Nat.clog 2 batch) p G) sp.1).1
      let P_W := matrixCommit prm.gA (matrixIntCast p (padMatrix W))
      let P_X := matrixCommit prm.gB (matrixIntCast p (padMatrix X_in))
      let X_next := matrixRoundOp s (W * X_in)
      Alg1LayerCryptoCheats p prm P_W P_X ⟨padMatrix W, padMatrix X_in⟩ τ_alg1 ∨
      (alg1LayerOutCommit p τ_alg1 = matrixCommit prm.gC (matrixIntCast p (padMatrix X_next)) ∧
        RepairedNetworkCryptoCheats p restPrms X_next sp.2)
  | d_in, _, G, _, _, _, _, _, .consReLU prm restPrms, X_in, τ =>
      let sLayer := repairedAlg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G
      let sp := Spec.Transcript.split sLayer (repairedNetworkLayerSpec t s p r batch _ (G := G)) τ
      let τ_alg8 := (Spec.Transcript.split
        (alg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G)
        (pureSpanSpec (ZMod p) G (Nat.clog 2 d_in + Nat.clog 2 batch)) sp.1).1
      let P_X := matrixCommit prm.g (matrixIntCast p (padMatrix X_in))
      let X_next := matrixReLU X_in
      Alg8LayerCryptoCheats p prm P_X (padMatrix X_in) τ_alg8 ∨
      (alg8LayerOutCommit p τ_alg8 = matrixCommit prm.g (matrixIntCast p (padMatrix X_next)) ∧
        RepairedNetworkCryptoCheats p restPrms X_next sp.2)

private theorem repairedNetworkCryptoCheats_consMatMul_iff {t s r batch : ℕ} (p : ℕ) [Fact p.Prime]
    {d_in d_mid d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {W : Matrix (Fin d_mid) (Fin d_in) ℤ} {rest : FixedPointNetwork t s batch d_mid d_out}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prm : Alg1Params (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t G)
    (restPrms : NetworkParams t s r batch rest prm.gC g_out)
    (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
    (τ₁ : Spec.Transcript
      (repairedAlg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t p G))
    (τ₂ : Spec.Transcript (repairedNetworkLayerSpec t s p r batch rest (G := G))) :
    RepairedNetworkCryptoCheats p (NetworkParams.consMatMul (W := W) prm restPrms) X_in
      (Spec.Transcript.append
        (repairedAlg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t p G)
        (repairedNetworkLayerSpec t s p r batch rest (G := G)) τ₁ τ₂) ↔
      let τ_alg1 := (Spec.Transcript.split
        (alg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t p G)
        (alg1SpanTailSpec (Nat.clog 2 d_mid) (Nat.clog 2 batch) p G) τ₁).1
      Alg1LayerCryptoCheats p prm
        (matrixCommit prm.gA (matrixIntCast p (padMatrix W)))
        (matrixCommit prm.gB (matrixIntCast p (padMatrix X_in)))
        ⟨padMatrix W, padMatrix X_in⟩ τ_alg1 ∨
      (alg1LayerOutCommit p τ_alg1 =
          matrixCommit prm.gC (matrixIntCast p (padMatrix (matrixRoundOp s (W * X_in)))) ∧
        RepairedNetworkCryptoCheats p restPrms (matrixRoundOp s (W * X_in)) τ₂) := by
  simp only [RepairedNetworkCryptoCheats, Spec.Transcript.split_append]

private theorem repairedNetworkCryptoCheats_consReLU_iff {t s r batch : ℕ} (p : ℕ) [Fact p.Prime]
    {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {rest : FixedPointNetwork t s batch d_in d_out}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prm : Alg8Params (Nat.clog 2 d_in) (Nat.clog 2 batch) r G)
    (restPrms : NetworkParams t s r batch rest prm.g g_out)
    (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
    (τ₁ : Spec.Transcript (repairedAlg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G))
    (τ₂ : Spec.Transcript (repairedNetworkLayerSpec t s p r batch rest (G := G))) :
    RepairedNetworkCryptoCheats p (NetworkParams.consReLU prm restPrms) X_in
      (Spec.Transcript.append
        (repairedAlg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G)
        (repairedNetworkLayerSpec t s p r batch rest (G := G)) τ₁ τ₂) ↔
      let τ_alg8 := (Spec.Transcript.split
        (alg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G)
        (pureSpanSpec (ZMod p) G (Nat.clog 2 d_in + Nat.clog 2 batch)) τ₁).1
      Alg8LayerCryptoCheats p prm
        (matrixCommit prm.g (matrixIntCast p (padMatrix X_in)))
        (padMatrix X_in) τ_alg8 ∨
      (alg8LayerOutCommit p τ_alg8 =
          matrixCommit prm.g (matrixIntCast p (padMatrix (matrixReLU X_in))) ∧
        RepairedNetworkCryptoCheats p restPrms (matrixReLU X_in) τ₂) := by
  simp only [RepairedNetworkCryptoCheats, Spec.Transcript.split_append]

/-- Combined soundness error bound for `repairedNetworkLayerReduction` and
`repairedNetworkReduction`. -/
@[expose] noncomputable def repairedNetworkErrorBound {t s r batch : ℕ} (p : ℕ) :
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
        ((4 * (ℓn + ℓk) : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) +
      repairedNetworkErrorBound p restPrms
  | d_in, _, _, _, _, _, .consReLU _ restPrms =>
      let ℓn := Nat.clog 2 d_in
      let ℓk := Nat.clog 2 batch
      ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * r)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        (((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + (ℓn + ℓk : ℕ) * ((3 : ℝ≥0∞) / p)) +
        ((4 * (ℓn + ℓk) : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) +
      repairedNetworkErrorBound p restPrms

private theorem repairedMatMulStep_noncompressing_bound {d_in d_mid s t batch : ℕ} (p : ℕ)
    [hp : Fact p.Prime] (hp2 : 2 < p) (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (W : Matrix (Fin d_mid) (Fin d_in) ℤ)
    (prm : Alg1Params (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t G)
    (hbind : prm.NonCompressingInjective p)
    (P_in : G) (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
    (hP_in : P_in = matrixCommit prm.gB (matrixIntCast p (padMatrix X_in)))
    (hfp : ∀ i j, IsFixedPoint t s ((W * X_in) i j))
    {β : Type} (Q : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (repairedAlg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t p G)
        β)) :
    let X_next := matrixRoundOp s (W * X_in)
    let P_next_hon := matrixCommit prm.gC (matrixIntCast p (padMatrix X_next))
    let P_W := matrixCommit prm.gA (matrixIntCast p (padMatrix W))
    let ℓn := Nat.clog 2 d_mid
    let ℓm := Nat.clog 2 d_in
    let ℓk := Nat.clog 2 batch
    (World.plain.eval
        ((repairedMatMulStepReduction p W prm).verifier.execute P_in Q)).toOuterMeasure
        {r₁ | ∃ P_mid, r₁.output = some P_mid ∧ ¬ (P_mid = P_next_hon ∨
          Alg1LayerCryptoCheats p prm P_W P_in ⟨padMatrix W, padMatrix X_in⟩
            (Spec.Transcript.split (alg1LayerSpec ℓn ℓm ℓk s t p G)
              (alg1SpanTailSpec ℓn ℓk p G) r₁.transcript).1)} ≤
      ((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + ℓm * ((2 : ℝ≥0∞) / p) +
        ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * s)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * (t + 2))) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        ((4 * (ℓn + ℓk) : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) := by
  intro X_next P_next_hon P_W ℓn ℓm ℓk
  have hrel1 : alg1LayerInRel p prm (P_W, P_in) ⟨padMatrix W, padMatrix X_in⟩ := by
    refine ⟨rfl, hP_in, ?_⟩; rw [← padMatrix_mul]; exact isFixedPoint_padMatrix hfp
  have hsnd1 := repairedAlg1LayerReduction_sound_noncompressing_idealization p hp2 hs hbits prm
    hbind P_W P_in ⟨padMatrix W, padMatrix X_in⟩ hrel1 Q
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hsnd1 ⊢
  have hsam : (repairedMatMulStepReduction p W prm).verifier.samplers =
      (repairedAlg1LayerReduction p prm).verifier.samplers := rfl
  rw [hsam]
  refine le_trans (MeasureTheory.measure_mono fun r₁ hr₁ => ?_) hsnd1
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.output, Execution.transcript]
    at hr₁ ⊢
  obtain ⟨P_mid, hmid, hnot⟩ := hr₁
  dsimp only [repairedMatMulStepReduction] at hmid
  rw [netMapIO_outputOn] at hmid
  obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.mp hmid
  have heq_hon :
      matrixCommit prm.gC (matrixIntCast p (matrixRoundOp s (padMatrix W * padMatrix X_in))) =
        P_next_hon := by
    dsimp only [P_next_hon, X_next]; rw [padMatrix_roundOp hs, padMatrix_mul]
  refine ⟨⟨out, hout, Or.inr ?_⟩, fun hch => hnot (Or.inr hch)⟩
  rw [heq_hon]; exact fun h => hnot (Or.inl h)

private theorem repairedReluStep_noncompressing_bound {d_in r batch : ℕ} (p : ℕ)
    [hp : Fact p.Prime] (hp2 : 2 < p) (hr : 2 ^ r - 1 ≤ (p - 1) / 2)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params (Nat.clog 2 d_in) (Nat.clog 2 batch) r G)
    (hbind : prm.NonCompressingInjective p)
    (P_in : G) (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
    (hP_in : P_in = matrixCommit prm.g (matrixIntCast p (padMatrix X_in)))
    (hsym : ∀ i j, X_in i j ∈ symmetricResidueSet p)
    {β : Type} (Q : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (repairedAlg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G) β)) :
    let X_next := matrixReLU X_in
    let P_next_hon := matrixCommit prm.g (matrixIntCast p (padMatrix X_next))
    let ℓn := Nat.clog 2 d_in
    let ℓk := Nat.clog 2 batch
    (World.plain.eval ((repairedReluStepReduction p prm).verifier.execute P_in Q)).toOuterMeasure
        {r₁ | ∃ P_mid, r₁.output = some P_mid ∧ ¬ (P_mid = P_next_hon ∨
          Alg8LayerCryptoCheats p prm P_in (padMatrix X_in)
            (Spec.Transcript.split (alg8LayerSpec ℓn ℓk r p G)
              (pureSpanSpec (ZMod p) G (ℓn + ℓk)) r₁.transcript).1)} ≤
      ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * r)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        (((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + (ℓn + ℓk : ℕ) * ((3 : ℝ≥0∞) / p)) +
        ((4 * (ℓn + ℓk) : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) := by
  intro X_next P_next_hon ℓn ℓk
  have hsnd1 := repairedAlg8LayerReduction_sound_noncompressing_idealization p hp2 hr prm hbind
    P_in (padMatrix X_in) hP_in (padMatrix_mem_symmetricResidueSet hsym) Q
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hsnd1 ⊢
  have hsam : (repairedReluStepReduction p prm).verifier.samplers =
      (repairedAlg8LayerReduction p prm).verifier.samplers := rfl
  rw [hsam]
  refine le_trans (MeasureTheory.measure_mono fun r₁ hr₁ => ?_) hsnd1
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.output, Execution.transcript]
    at hr₁ ⊢
  obtain ⟨P_mid, hmid, hnot⟩ := hr₁
  dsimp only [repairedReluStepReduction] at hmid
  rw [netMapIO_outputOn] at hmid
  obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.mp hmid
  have heq_hon :
      matrixCommit prm.g (matrixIntCast p (matrixReLU (padMatrix X_in))) = P_next_hon := by
    dsimp only [P_next_hon, X_next]; rw [padMatrix_relu]
  refine ⟨⟨out, hout, fun h => hnot (Or.inl (h.trans heq_hon))⟩, fun hch => hnot (Or.inr hch)⟩

/-- **Unconditional non-compressing vector-space idealization of `repairedNetworkLayerReduction`**:
eliminates `NetworkLayerInGSpan` from `networkLayerReduction_sound_noncompressing_idealization`. -/
theorem repairedNetworkLayerReduction_sound_noncompressing_idealization {t s r batch : ℕ} (p : ℕ)
    [hp : Fact p.Prime] (hp2 : 2 < p) (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size)
    (hr : 2 ^ r - 1 ≤ (p - 1) / 2) :
    ∀ {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
      {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
      (prms : NetworkParams t s r batch net g_in g_out),
      prms.NonCompressingInjective p →
      ∀ (P_in : G) (X_in : Matrix (Fin d_in) (Fin batch) ℤ),
      P_in = matrixCommit g_in (matrixIntCast p (padMatrix X_in)) →
      HonestNetworkInRange t s p r batch net X_in →
      ∀ {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
        (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
          (repairedNetworkLayerSpec t s p r batch net (G := G)) α)),
        (World.plain.eval ((repairedNetworkLayerReduction (p := p) prms).verifier.execute P_in
            P_strat)).toOuterMeasure
            {r | (∃ P_out, r.output = some P_out ∧
                P_out ≠ matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork net X_in)))) ∧
              ¬ RepairedNetworkCryptoCheats p prms X_in r.transcript} ≤
          repairedNetworkErrorBound p prms := by
  intro d_in d_out G _ _ net g_in g_out prms
  induction prms with
  | nil g =>
    intro _ P_in X_in hP_in _ α P_strat
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.measure_mono (t := ∅) fun r hev => ?_).trans (by simp)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
    obtain ⟨⟨P_out, hout, hne⟩, _⟩ := hev
    have hchk : (pureCheckReduction (S₁ := G) (W₁ := Matrix (Fin d_in) (Fin batch) ℤ)
        (S₂ := G) (W₂ := Matrix (Fin d_in) (Fin batch) ℤ) id id (fun _ => true)).verifier.outputOn
        P_in r.1 = some P_out := hout
    rw [Verifier.outputOn_pureCheckReduction] at hchk
    simp only [ite_true, Option.some.injEq] at hchk
    apply hne; rw [← hchk, hP_in]; rfl
  | @consMatMul d_in d_mid d_out W rest g_out prm restPrms ih =>
    intro hbind P_in X_in hP_in hvalid α P_strat
    obtain ⟨hfp, hrest⟩ := hvalid
    let X_next := matrixRoundOp s (W * X_in)
    let P_next_hon := matrixCommit prm.gC (matrixIntCast p (padMatrix X_next))
    let P_out_hon := matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork rest X_next)))
    let P_W := matrixCommit prm.gA (matrixIntCast p (padMatrix W))
    let ℓn := Nat.clog 2 d_mid
    let ℓm := Nat.clog 2 d_in
    let ℓk := Nat.clog 2 batch
    let V₁ := (repairedMatMulStepReduction p W prm).verifier
    let V₂ := (repairedNetworkLayerReduction (p := p) restPrms).verifier
    let s1 := repairedAlg1LayerSpec ℓn ℓm ℓk s t p G
    let good₁ : Spec.Transcript s1 → G → Prop := fun τ₁ P_mid =>
      P_mid = P_next_hon ∨
      Alg1LayerCryptoCheats p prm P_W P_in ⟨padMatrix W, padMatrix X_in⟩
        (Spec.Transcript.split (alg1LayerSpec ℓn ℓm ℓk s t p G)
          (alg1SpanTailSpec ℓn ℓk p G) τ₁).1
    have hV :
        (repairedNetworkLayerReduction (p := p) (.consMatMul (W := W) prm restPrms)).verifier =
          V₁.append V₂ := rfl
    rw [hV, evalNetwork_consMatMul, repairedNetworkErrorBound]
    refine Verifier.execute_append_union_le V₁ V₂ P_in P_strat good₁
      (fun r => (∃ P_out, r.output = some P_out ∧ P_out ≠ P_out_hon) ∧
        ¬ RepairedNetworkCryptoCheats p (.consMatMul (W := W) prm restPrms) X_in r.transcript)
      (fun _ _ _ ⟨⟨_, hout, _⟩, _⟩ => by simp at hout)
      (ε₂ := repairedNetworkErrorBound p restPrms)
      (repairedMatMulStep_noncompressing_bound p hp2 hs hbits W prm hbind.1 P_in X_in hP_in hfp _)
      ?_
    intro τ₁ P_mid hvo₁ hgood₁ P_strat2
    rcases hgood₁ with rfl | hch₁
    · have hmap : ((repairedAlg1LayerReduction p prm).verifier.outputOn (P_W, P_in) τ₁).map
          (fun out => out.pC') = some P_next_hon := by
        dsimp only [V₁, repairedMatMulStepReduction] at hvo₁
        rw [netMapIO_outputOn] at hvo₁; exact hvo₁
      obtain ⟨out, hout, hpc'⟩ := Option.map_eq_some_iff.mp hmap
      have hout₀ := repairedAlg1LayerReduction_outputOn_inner p prm (P_W, P_in) τ₁ out hout
      have hout_eq : alg1LayerOutCommit p (Spec.Transcript.split (alg1LayerSpec ℓn ℓm ℓk s t p G)
          (alg1SpanTailSpec ℓn ℓk p G) τ₁).1 = P_next_hon :=
        (alg1LayerReduction_outputOn_pC' p prm (P_W, P_in) _ out hout₀).symm.trans hpc'
      refine (ih hbind.2 P_next_hon X_next rfl hrest (pure P_strat2)).trans'
        (MeasureTheory.measure_mono fun r₂ hev => ?_)
      obtain ⟨hmain, hnocheat⟩ := hev
      refine ⟨hmain, fun hch => hnocheat ?_⟩
      dsimp only [Execution.transcript]
      rw [repairedNetworkCryptoCheats_consMatMul_iff, ← hP_in]
      exact Or.inr ⟨hout_eq, hch⟩
    · refine le_trans ?_ (zero_le : (0 : ℝ≥0∞) ≤ repairedNetworkErrorBound p restPrms)
      rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono (t := ∅) fun r₂ hev => ?_).trans (by simp)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
      apply hev.2
      dsimp only [Execution.transcript]
      rw [repairedNetworkCryptoCheats_consMatMul_iff, ← hP_in]
      exact Or.inl hch₁
  | @consReLU d_in d_out rest g_out prm restPrms ih =>
    intro hbind P_in X_in hP_in hvalid α P_strat
    obtain ⟨hsym, _, hrest⟩ := hvalid
    let X_next := matrixReLU X_in
    let P_next_hon := matrixCommit prm.g (matrixIntCast p (padMatrix X_next))
    let P_out_hon := matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork rest X_next)))
    let ℓn := Nat.clog 2 d_in
    let ℓk := Nat.clog 2 batch
    let V₁ := (repairedReluStepReduction p prm).verifier
    let V₂ := (repairedNetworkLayerReduction (p := p) restPrms).verifier
    let s1 := repairedAlg8LayerSpec ℓn ℓk r p G
    let good₁ : Spec.Transcript s1 → G → Prop := fun τ₁ P_mid =>
      P_mid = P_next_hon ∨
      Alg8LayerCryptoCheats p prm P_in (padMatrix X_in)
        (Spec.Transcript.split (alg8LayerSpec ℓn ℓk r p G)
          (pureSpanSpec (ZMod p) G (ℓn + ℓk)) τ₁).1
    have hV : (repairedNetworkLayerReduction (p := p) (.consReLU prm restPrms)).verifier =
        V₁.append V₂ := rfl
    rw [hV, evalNetwork_consReLU, repairedNetworkErrorBound]
    refine Verifier.execute_append_union_le V₁ V₂ P_in P_strat good₁
      (fun r => (∃ P_out, r.output = some P_out ∧ P_out ≠ P_out_hon) ∧
        ¬ RepairedNetworkCryptoCheats p (.consReLU prm restPrms) X_in r.transcript)
      (fun _ _ _ ⟨⟨_, hout, _⟩, _⟩ => by simp at hout)
      (ε₂ := repairedNetworkErrorBound p restPrms)
      (repairedReluStep_noncompressing_bound p hp2 hr prm hbind.1 P_in X_in hP_in hsym _)
      ?_
    intro τ₁ P_mid hvo₁ hgood₁ P_strat2
    rcases hgood₁ with rfl | hch₁
    · have hmap : ((repairedAlg8LayerReduction p prm).verifier.outputOn P_in τ₁).map
          (fun out => out.pB) = some P_next_hon := by
        dsimp only [V₁, repairedReluStepReduction] at hvo₁
        rw [netMapIO_outputOn] at hvo₁; exact hvo₁
      obtain ⟨out, hout, hpb⟩ := Option.map_eq_some_iff.mp hmap
      have hout₀ := repairedAlg8LayerReduction_outputOn_inner p prm P_in τ₁ out hout
      have hout_eq : alg8LayerOutCommit p (Spec.Transcript.split (alg8LayerSpec ℓn ℓk r p G)
          (pureSpanSpec (ZMod p) G (ℓn + ℓk)) τ₁).1 = P_next_hon :=
        (alg8LayerReduction_outputOn_pB p prm P_in _ out hout₀).symm.trans hpb
      refine (ih hbind.2 P_next_hon X_next rfl hrest (pure P_strat2)).trans'
        (MeasureTheory.measure_mono fun r₂ hev => ?_)
      obtain ⟨hmain, hnocheat⟩ := hev
      refine ⟨hmain, fun hch => hnocheat ?_⟩
      dsimp only [Execution.transcript]
      rw [repairedNetworkCryptoCheats_consReLU_iff, ← hP_in]
      exact Or.inr ⟨hout_eq, hch⟩
    · refine le_trans ?_ (zero_le : (0 : ℝ≥0∞) ≤ repairedNetworkErrorBound p restPrms)
      rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono (t := ∅) fun r₂ hev => ?_).trans (by simp)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
      apply hev.2
      dsimp only [Execution.transcript]
      rw [repairedNetworkCryptoCheats_consReLU_iff, ← hP_in]
      exact Or.inl hch₁

/-- **Unconditional non-compressing idealization of full `repairedNetworkReduction`**: zero
external `NetworkLayerInGSpan` condition. -/
theorem repairedNetworkReduction_sound_noncompressing_idealization {t s r batch : ℕ} (p : ℕ)
    [hp : Fact p.Prime] (hp2 : 2 < p) (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size)
    (hr : 2 ^ r - 1 ≤ (p - 1) / 2)
    {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {net : FixedPointNetwork t s batch d_in d_out}
    {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prms : NetworkParams t s r batch net g_in g_out) (hbind : prms.NonCompressingInjective p)
    (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
    (hvalid : HonestNetworkInRange t s p r batch net X_in)
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (repairedNetworkSpec t s p r batch net (G := G)) α)) :
    (World.plain.eval
        ((repairedNetworkReduction (p := p) prms).verifier.execute () P_strat)).toOuterMeasure
        {r | ∃ P_in, r.transcript.1 = P_in ∧
          P_in = matrixCommit g_in (matrixIntCast p (padMatrix X_in)) ∧
          (∃ P_out, r.output = some P_out ∧
            P_out ≠ matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork net X_in)))) ∧
          ¬ RepairedNetworkCryptoCheats p prms X_in r.transcript.2} ≤
      repairedNetworkErrorBound p prms := by
  let V₀ := (networkInitSend p g_in).verifier
  let V₁ := (repairedNetworkLayerReduction (p := p) prms).verifier
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  change (plainLaw (P_strat >>= runStrategy _ (V₀.append V₁).samplers)).toOuterMeasure _ ≤ _
  rw [Verifier.plainLaw_run_append V₀ V₁]
  have hinit : plainLaw ((ProverStrategy.split [.prover G (OracleInterface.full G)]
      (repairedNetworkLayerSpec t s p r batch net (G := G)) ·) <$> P_strat >>=
      runStrategy _ (networkInitSend p g_in).verifier.samplers) =
    (plainLaw P_strat).bind fun st0 =>
      (plainLaw (ProverStrategy.split _ _ st0)).bind fun (P_in, kIn) =>
        PMF.pure ((P_in, ()), kIn) := by
    simp only [runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_map,
      _root_.PMF.pure_bind, _root_.PMF.bind_map]
    rfl
  dsimp only [V₀]
  rw [hinit]
  simp only [_root_.PMF.bind_bind, _root_.PMF.pure_bind]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st0 => ?_
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (P_in, kIn) => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hPin : P_in = matrixCommit g_in (matrixIntCast p (padMatrix X_in))
  · have hsnd := repairedNetworkLayerReduction_sound_noncompressing_idealization p hp2 hs hbits hr
      prms hbind P_in X_in hPin hvalid (pure kIn)
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind, plainLaw_pure,
      _root_.PMF.pure_bind] at hsnd
    refine le_trans (MeasureTheory.measure_mono fun r_exec hev => ?_) hsnd
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev ⊢
    obtain ⟨P_in', htr, _, ⟨P_out, hout, hne⟩, hnocheat⟩ := hev
    have hpeq : P_in' = P_in := htr.symm
    subst hpeq
    have hcons : (repairedNetworkReduction (p := p) prms).verifier.outputOn () (P_in', r_exec.1) =
        (repairedNetworkLayerReduction (p := p) prms).verifier.outputOn P_in' r_exec.1 := by
      dsimp only [repairedNetworkReduction, Reduction.append]
      rw [outputOn_append]
      dsimp only [Spec.Transcript.split]
      have hq0 : (networkInitSend p g_in).verifier.outputOn () (P_in', ()) = some P_in' := rfl
      rw [hq0, Option.bind_some]
    dsimp only [Execution.output, Execution.transcript] at hout hnocheat
    change (repairedNetworkReduction (p := p) prms).verifier.outputOn () (P_in', r_exec.1) =
      some P_out at hout
    rw [hcons] at hout
    exact ⟨⟨P_out, hout, hne⟩, hnocheat⟩
  · refine (MeasureTheory.measure_mono (t := ∅) fun r_exec hev => ?_).trans (by simp)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
    obtain ⟨P_in', htr, h1, _⟩ := hev
    exact hPin (htr.trans h1)

/-! ### Unconditional Non-Vacuity Witness for Repaired Protocols -/

private def repWitGen (k : ℕ) : Fin k → ZMod 65537 := fun i => (i.val + 1 : ZMod 65537)
private def repWitW : Matrix (Fin 2) (Fin 2) ℤ := !![150, -50; 25, -100]
private def repWitX : Matrix (Fin 2) (Fin 2) ℤ := !![20, -10; 30, 40]

/-- **Unconditional non-vacuity witness for `repairedNetworkReduction` (`G = ZMod 65537`)**:
jointly instantiates `repairedNetworkReduction_complete` and
`repairedNetworkReduction_sound` (with **zero** external span witnesses) on a non-trivial
2-layer `consMatMul W (consReLU nil)` network (`t = 6`, `s = 8`, `r = 14`, `2 × 2` matrices with
nonzero rounding error and mixed signs). -/
theorem repaired_protocol_nonvacuity_witness :
    ∃ (_ : Fact (Nat.Prime 65537))
      (W X_in : Matrix (Fin 2) (Fin 2) ℤ)
      (gIn gOut : Fin (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) → ZMod 65537)
      (prms : NetworkParams 6 8 14 2 (.consMatMul W (.consReLU .nil)) gIn gOut),
      prms.HasNonzeroGen ∧
      HonestNetworkInRange 6 8 65537 14 2 (.consMatMul W (.consReLU .nil)) X_in ∧
      (repairedNetworkReduction (p := 65537) prms).Complete World.plain
        (fun _ w => w = X_in)
        (fun out w =>
          out = matrixCommit gOut
            (matrixIntCast 65537
              (padMatrix (evalNetwork (t := 6) (s := 8)
                (.consMatMul W (.consReLU .nil)) X_in))) ∧
            w = padMatrix (evalNetwork (t := 6) (s := 8)
              (.consMatMul W (.consReLU .nil)) X_in)) 0 ∧
      ∀ (tr : RepairedNetworkTranscriptTree 6 8 65537 14 2 (ZMod 65537)
          (.consMatMul W (.consReLU .nil))),
        tr.layer.ValidChallenges →
        tr.pIn = matrixCommit gIn (matrixIntCast 65537 (padMatrix X_in)) →
        (∀ leaf, ∃ P_out,
          (repairedNetworkReduction (p := 65537) prms).verifier.outputOn ()
            (tr.transcriptAt leaf) = some P_out) →
        match repairedNetworkExtract 65537 (.consMatMul W (.consReLU .nil)) X_in tr with
        | .honest => ∀ leaf P_out,
          (repairedNetworkReduction (p := 65537) prms).verifier.outputOn ()
            (tr.transcriptAt leaf) = some P_out →
          P_out = matrixCommit gOut (matrixIntCast 65537 (padMatrix
            (evalNetwork (t := 6) (s := 8) (.consMatMul W (.consReLU .nil)) X_in)))
        | .dlogRel rel => rel.Valid prms := by
  have hfact : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  let gMat : Fin (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) → ZMod 65537 := repWitGen _
  let hMat : Fin (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) → ZMod 65537 :=
    fun i => (i.val + 10 : ZMod 65537)
  let rpE : RangeProofParams (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) 8 (ZMod 65537) :=
    RangeProofParams.mk gMat hMat (repWitGen _) (repWitGen _) (3 : ZMod 65537)
  let rpC' : RangeProofParams (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) (6 + 2) (ZMod 65537) :=
    RangeProofParams.mk gMat hMat (repWitGen _) (repWitGen _) (3 : ZMod 65537)
  let prm1 : Alg1Params (Nat.clog 2 2) (Nat.clog 2 2) (Nat.clog 2 2) 8 6 (ZMod 65537) :=
    Alg1Params.mk gMat hMat gMat hMat hMat (3 : ZMod 65537) rpE rpC' rfl
  let rpY : RangeProofParams (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) 14 (ZMod 65537) :=
    RangeProofParams.mk gMat hMat (repWitGen _) (repWitGen _) (3 : ZMod 65537)
  let prm8 : Alg8Params (Nat.clog 2 2) (Nat.clog 2 2) 14 (ZMod 65537) :=
    Alg8Params.mk hMat hMat (3 : ZMod 65537) rpY
  let prmsReLU : NetworkParams 6 8 14 2 (.consReLU (.nil : FixedPointNetwork 6 8 2 2 2))
      prm1.gC prm8.g := (rfl : prm8.g = prm1.gC) ▸ NetworkParams.consReLU prm8 (.nil prm8.g)
  let prms : NetworkParams 6 8 14 2 (.consMatMul repWitW (.consReLU .nil))
      prm1.gB prm8.g := NetworkParams.consMatMul prm1 prmsReLU
  have hmul :
      (repWitW * repWitX) 0 0 = 1500 ∧ (repWitW * repWitX) 0 1 = -3500 ∧
      (repWitW * repWitX) 1 0 = -2500 ∧ (repWitW * repWitX) 1 1 = -4250 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [repWitW, repWitX, Matrix.mul_apply, Fin.sum_univ_two]
  have hfp : ∀ i j, IsFixedPoint 6 8 ((repWitW * repWitX) i j) := fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp only [isFixedPoint_iff, Fin.zero_eta, Fin.mk_one, hmul] <;> norm_num
  have hvalid :
      HonestNetworkInRange 6 8 65537 14 2 (.consMatMul repWitW (.consReLU .nil)) repWitX := by
    refine ⟨hfp, ?_, ?_, trivial⟩
    · intro i j
      have hb := roundOp_bounds_of_isFixedPoint (by decide : 1 ≤ 8) (hfp i j)
      rw [matrixRoundOp_entry, mem_symmetricResidueSet_iff]; omega
    · intro i j
      have hb := roundOp_bounds_of_isFixedPoint (by decide : 1 ≤ 8) (hfp i j)
      rw [matrixRoundOp_entry, abs_lt]; constructor <;> omega
  have hnz : prms.HasNonzeroGen := by
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, trivial⟩
    · change gMat 0 ≠ 0; dsimp only [gMat, repWitGen]; norm_num
    · change gMat 0 ≠ 0; dsimp only [gMat, repWitGen]; norm_num
  refine ⟨hfact, repWitW, repWitX, prm1.gB, prm8.g, prms, hnz, hvalid,
    repairedNetworkReduction_complete (hp := hfact) (by decide) prms repWitX hvalid, ?_⟩
  intro tr hval hPin hacc
  have hsound := repairedNetworkReduction_sound (t := 6) (s := 8) (r := 14) (batch := 2) 65537
    (hp := hfact) (by decide) (by decide) (by decide) (by decide) prms repWitX hvalid
    tr hval hPin hacc
  cases hres : repairedNetworkExtract 65537 (.consMatMul repWitW (.consReLU .nil)) repWitX tr with
  | honest => rw [hres] at hsound; exact hsound
  | dlogRel rel => rw [hres] at hsound; exact hsound

end Papers.arxiv_2505_17623
