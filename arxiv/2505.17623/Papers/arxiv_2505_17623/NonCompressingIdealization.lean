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
public import Papers.arxiv_2505_17623.Algorithm1Protocol
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Compressing Perfectly-Binding Idealization (Algorithms 6 and 1)

This module retains the information-theoretic, **non-compressing** vector-space idealizations
(assuming `Function.Injective` on Pedersen/vector commitments) as separate theorems alongside the
computable special-soundness transcript-tree extraction theorems in `RangeProofProtocol.lean` and
`Algorithm1Protocol.lean`:
* **`RangeProofParams.NonCompressingInjective`**, **`Alg1Params.NonCompressingInjective`**:
  information-theoretic injectivity of `pedersenVecCommit` / `vectorCommit`;
* **Span precondition (`Alg1LayerInGSpan`)**: because verbatim Algorithms 1, 2, and 6 share
  generators `(\mathbf{g}, \mathbf{h}, u)` without enforcing `P_C, P_{C'} ∈ span(\mathbf{g})`
  (see `ProtocolRefutations.lean`), commitments outside `span(prm.gC)` are explicitly excluded by
  `Alg1LayerInGSpan` rather than folded into `Alg1LayerCryptoCheats` (for unconditional soundness
  without `Alg1LayerInGSpan`, see `RepairedLayerProtocols.lean` and
  `RepairedNetworkProtocol.lean`);
* **Important domain caveat**: `NonCompressingInjective` is **provably `False`** in every
  prime-order cyclic group `G` (including `G = ZMod p`, since `|F|^(2 * 2^clog(mn)) ≥ |F|^2 > p`)
  and forces non-compressing group representations (`|G| ≥ |F|^(2 * 2^clog(mn))`). It is a
  perfectly-binding vector-space idealization, **not** computational discrete-logarithm binding in
  a prime-order group.
* For computable `Type`-level span-conditional special-soundness transcript-tree extraction without
  commitment injectivity, see `rangeProofReduction_sound_of_span` (`RangeProofProtocol.lean`),
  `alg1LayerReduction_sound_of_inGSpan`, and `algorithm1Reduction_sound_of_inGSpan`
  (`Algorithm1Protocol.lean`).
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.Interactive Cslib.Probability Cslib.OracleSpec
open scoped ENNReal Cslib

/-! ### Algorithm 6 Non-Compressing Perfectly-Binding Idealization -/

/-- **Non-compressing vector-space idealization** for `RangeProofParams`: information-theoretic
injectivity of `pedersenVecCommit prm.gMN prm.hMN`. Note: this condition is **unsatisfiable** in
every prime-order cyclic group and every compressing commitment scheme; see
`rangeProofReduction_sound` in `RangeProofProtocol.lean` for computable special-soundness extraction
without injectivity. -/
@[expose] def RangeProofParams.NonCompressingInjective {m n : ℕ} (F : Type) {G : Type}
    [CommRing F] [AddCommMonoid G] [Module F G] (prm : RangeProofParams m n G) : Prop :=
  Function.Injective (Function.uncurry (pedersenVecCommit (F := F) prm.gMN prm.hMN))

/-- **Non-compressing perfectly-binding idealization of Algorithm 6**: under the non-compressing
injectivity assumption `prm.NonCompressingInjective F`, if `P = g_m^v` where some entry `v j` is
not in `[0, 2^n)`, any prover strategy convinces the verifier without triggering
`RangeProofIpaCheats` with probability at most `max (2 ^ Nat.clog 2 (m * n)) (m + 1) / (|F| - 1)`.
-/
theorem rangeProofReduction_sound_noncompressing_idealization {m n : ℕ} {F G : Type} [Field F]
    [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G)
    (hbind : prm.NonCompressingInjective F) (P : G) (v : Fin m → F)
    (_hP : P = vectorCommit (prm.gM ∘ finToClog) v)
    (hbad : ¬ ∀ j : Fin m, ∃ x : ℕ, x < 2 ^ n ∧ v j = (x : F))
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (rangeProofSpec F G m n) α)) :
    (World.plain.eval
        ((rangeProofReduction (F := F) prm).verifier.execute P P_strat)).toOuterMeasure
        {r | r.output = some () ∧ ¬ RangeProofIpaCheats prm P v r.transcript} ≤
      ((max (2 ^ Nat.clog 2 (m * n)) (m + 1) : ℕ) : ℝ≥0∞) /
        (Fintype.card F - 1 : ℕ) := by
  let V₁ := (rangeProofPhase1 (F := F) prm).verifier
  let V₂ := (Reduction.frame
    (Ctx := RangeProofCtx m n F G × IpaClaim F G (Nat.clog 2 (m * n)))
    (WCtx := IpaWit F (Nat.clog 2 (m * n)))
    (ipaReduction (F := F) (G := G) (Nat.clog 2 m))).verifier
  let V₃ := ((pureCheckReduction
    (fun (x : (RangeProofCtx m n F G × IpaClaim F G (Nat.clog 2 (m * n))) × Unit) => x.1.2)
    (fun (w : IpaWit F (Nat.clog 2 (m * n)) × Unit) => w.1) (fun _ => true)).append
    (ipaReduction (F := F) (G := G) (Nat.clog 2 (m * n)))).verifier
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  change (plainLaw (P_strat >>= runStrategy _ ((V₁.append V₂).append V₃).samplers)).toOuterMeasure
      _ ≤ _
  rw [Verifier.plainLaw_run_append (V₁.append V₂) V₃, Verifier.plainLaw_run_append V₁ V₂]
  simp only [_root_.PMF.bind_bind]
  dsimp only [V₁]
  rw [rangeProofPhase1_plainLaw prm P_strat]
  simp only [_root_.PMF.bind_bind, _root_.PMF.bind_map, _root_.PMF.pure_bind]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st0 => ?_
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (A, k1) => ?_
  by_cases hA : ∃ aL₀ aR₀ : Fin (2 ^ Nat.clog 2 (m * n)) → F,
      A = pedersenVecCommit prm.gMN prm.hMN aL₀ aR₀
  · obtain ⟨aL₀, aR₀, hA₀⟩ := hA
    let badYZ : Set (Fˣ × F) :=
      {yz | vecInner (rangeFullL aL₀ yz.2) (rangeFullR aR₀ (yz.1 : F) yz.2) =
        rangeT n (yz.1 : F) yz.2 v}
    refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le _ _ badYZᶜ _ 0
        fun yz hyz hnot => ?_) ?_
    · refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st2 => ?_)
        le_rfl
      refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (q, k2) => ?_)
        le_rfl
      refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (τ₁, k3) => ?_)
        le_rfl
      dsimp only [Function.comp_apply]
      rw [PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono (t := ∅) fun r3 hev => ?_).trans (by simp)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
      obtain ⟨hout, hnocheat⟩ := hev
      have hfull : (rangeProofReduction (F := F) prm).verifier.outputOn P
          (mkRangeProofTranscript A yz.1 yz.2 q τ₁ r3.1) = some () := hout
      obtain ⟨hipa1, hipa2⟩ := rangeProof_outputOn_split prm P A yz.1 yz.2 q τ₁ r3.1 hfull
      change ¬ RangeProofIpaCheats prm P v
        (mkRangeProofTranscript A yz.1 yz.2 q τ₁ r3.1) at hnocheat
      rw [rangeProofIpaCheats_mk_iff, not_or] at hnocheat
      have hq : q = rangeQ yz.2 v := by_contra fun hne => hnocheat.1 ⟨hipa1, hne⟩
      have hEx : ¬ ∀ aL aR : Fin (2 ^ Nat.clog 2 (m * n)) → F,
          A = pedersenVecCommit prm.gMN prm.hMN aL aR →
          rangeDelta m n (yz.1 : F) yz.2 + yz.2 ^ 2 * q ≠
            vecInner (rangeFullL aL yz.2) (rangeFullR aR (yz.1 : F) yz.2) :=
        fun hfa => hnocheat.2 ⟨hipa2, hfa⟩
      push Not at hEx
      obtain ⟨aL, aR, hA_eq, ht_eq⟩ := hEx
      have hab : (aL, aR) = (aL₀, aR₀) := hbind (hA_eq.symm.trans hA₀)
      apply hnot
      rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
      change vecInner (rangeFullL aL yz.2) (rangeFullR aR (yz.1 : F) yz.2) =
        rangeT n (yz.1 : F) yz.2 v
      rw [← ht_eq, hq, ← rangeT_def]
    · rw [compl_compl, add_zero]
      exact rangeProof_full_soundness_bound_units aL₀ aR₀ v hbad
  · refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun yz => ?_) le_rfl
    refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st2 => ?_) le_rfl
    refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (q, k2) => ?_) le_rfl
    refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (τ₁, k3) => ?_) le_rfl
    dsimp only [Function.comp_apply]
    rw [PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.measure_mono (t := ∅) fun r3 hev => ?_).trans (by simp)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
    obtain ⟨hout, hnocheat⟩ := hev
    have hfull : (rangeProofReduction (F := F) prm).verifier.outputOn P
        (mkRangeProofTranscript A yz.1 yz.2 q τ₁ r3.1) = some () := hout
    obtain ⟨_, hipa2⟩ := rangeProof_outputOn_split prm P A yz.1 yz.2 q τ₁ r3.1 hfull
    apply hnocheat
    change RangeProofIpaCheats prm P v (mkRangeProofTranscript A yz.1 yz.2 q τ₁ r3.1)
    rw [rangeProofIpaCheats_mk_iff]
    exact Or.inr ⟨hipa2, fun aL aR h => False.elim (hA ⟨aL, aR, h⟩)⟩

/-! ### Algorithm 1 Non-Compressing Perfectly-Binding Idealization -/

/-- **Non-compressing vector-space idealization** for `Alg1Params`: information-theoretic
injectivity of `vectorCommit prm.gC`, `prm.rpE`, and `prm.rpC'`. Unsatisfiable in every
prime-order cyclic group; see `alg1LayerReduction_sound` in `Algorithm1Protocol.lean` for
prime-order-group extraction soundness. -/
@[expose] def Alg1Params.NonCompressingInjective {ℓn ℓm ℓk s t : ℕ} (p : ℕ) {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G) : Prop :=
  Function.Injective (vectorCommit (F := ZMod p) prm.gC) ∧
  prm.rpE.NonCompressingInjective (ZMod p) ∧
  prm.rpC'.NonCompressingInjective (ZMod p)

/-- **Non-compressing perfectly-binding idealization of `alg1LayerReduction`**: under
`prm.NonCompressingInjective p`, any prover strategy whose commitments satisfy
`Alg1LayerInGSpan p prm r.transcript` convinces the verifier to output `out.pC` different from
`matrixCommit prm.gC (intCast(A) * intCast(B))` or `out.pC'` different from
`matrixCommit prm.gC (matrixIntCast p (R(A * B)))` without triggering `Alg1LayerCryptoCheats` with
probability at most the Schwartz–Zippel + range-proof union bound. -/
theorem alg1LayerReduction_sound_noncompressing_idealization {ℓn ℓm ℓk s t : ℕ} (p : ℕ)
    [hp : Fact p.Prime] (_hp2 : 2 < p) (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (hbind : prm.NonCompressingInjective p)
    (P_A P_B : G) (wit : Alg1Wit ℓn ℓm ℓk)
    (hrel : alg1LayerInRel p prm (P_A, P_B) wit)
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (alg1LayerSpec ℓn ℓm ℓk s t p G) α)) :
    (World.plain.eval ((alg1LayerReduction p prm).verifier.execute (P_A, P_B)
        P_strat)).toOuterMeasure
        {r | (∃ out, r.output = some out ∧
            (out.pC ≠ matrixCommit prm.gC (matrixIntCast p wit.aInt * matrixIntCast p wit.bInt) ∨
             out.pC' ≠ matrixCommit prm.gC
               (matrixIntCast p (matrixRoundOp s (wit.aInt * wit.bInt))))) ∧
          Alg1LayerInGSpan p prm r.transcript ∧
          ¬ Alg1LayerCryptoCheats p prm P_A P_B wit r.transcript} ≤
      ((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + ℓm * ((2 : ℝ≥0∞) / p) +
        ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * s)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * (t + 2))) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) := by
  let A_p := matrixIntCast p wit.aInt
  let B_p := matrixIntCast p wit.bInt
  let C_p := A_p * B_p
  let P_C_hon := matrixCommit prm.gC C_p
  let P_C'_hon := matrixCommit prm.gC (matrixIntCast p (matrixRoundOp s (wit.aInt * wit.bInt)))
  let s1 := alg1MatMulStageSpec ℓn ℓm ℓk p G
  let s2 := alg1RoundStageSpec ℓn ℓk s t p G
  let V₁ := (alg1MatMulStage p prm).verifier
  let V₂ := (alg1RoundStage p prm).verifier
  let good₁ : Spec.Transcript s1 → Alg1MidStmt G → Prop := fun τ₁ mid =>
    ∃ P_C r₁ r₂ τ_alg5 τ_pcC,
      τ₁ = mkAlg1MatMulStageTranscript p P_C r₁ r₂ τ_alg5 τ_pcC ∧
      mid = ⟨P_A, P_B, P_C⟩ ∧
      ((¬ ∃ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p), P_C = matrixCommit prm.gC C₀) ∨
        P_C = P_C_hon ∨
        MatMulSumcheckCheats prm.toMatMul ⟨P_A, P_B, r₁, r₂⟩ A_p B_p τ_alg5 ∨
        ((∃ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p), P_C = matrixCommit prm.gC C₀) ∧
          ∃ outC, (polyCommitOpenReduction (matrixBoolEquiv ℓn ℓk) prm.gC prm.hC
              prm.u).verifier.outputOn ⟨P_C, matrixPoint r₁ r₂⟩ τ_pcC = some (outC, ()) ∧
            ∀ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p),
              P_C = matrixCommit prm.gC C₀ →
              outC.val ≠ MvPolynomial.eval (matrixPoint r₁ r₂) (mle (matrixVecFunc C₀))))
  let ε₁ : ℝ≥0∞ := ((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + ℓm * ((2 : ℝ≥0∞) / p)
  let ε₂ : ℝ≥0∞ :=
    ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * s)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
      (p - 1 : ℕ) +
    ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * (t + 2))) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
      (p - 1 : ℕ)
  have hV : (alg1LayerReduction p prm).verifier = V₁.append V₂ := rfl
  rw [hV, add_assoc]
  refine Verifier.execute_append_union_le V₁ V₂ (P_A, P_B) P_strat good₁
    (fun r => (∃ out, r.output = some out ∧ (out.pC ≠ P_C_hon ∨ out.pC' ≠ P_C'_hon)) ∧
      Alg1LayerInGSpan p prm r.transcript ∧
      ¬ Alg1LayerCryptoCheats p prm P_A P_B wit r.transcript)
    (fun _ _ _ ⟨⟨_, hout, _⟩, _⟩ => by simp at hout) (ε₁ := ε₁) (ε₂ := ε₂) ?_ ?_
  · let V_cs := (alg1CommitCSample p prm).verifier
    let V_5 := (Reduction.frame (Ctx := Alg1MidStmt G) (WCtx := Alg1Wit ℓn ℓm ℓk)
      (matMulDualSumcheckReduction (F := ZMod p) (G := G) prm.toMatMul)).verifier
    let V_pc := ((pureCheckReduction
      (fun (x : Alg1MidStmt G × MatMulSumcheckOut ℓn ℓm ℓk (ZMod p) G) =>
        (x, (⟨x.1.pC, matrixPoint x.2.r₁ x.2.r₂⟩ : PolyCommitStmt (ℓn + ℓk) (ZMod p) G)))
      (fun (w : Alg1Wit ℓn ℓm ℓk × MatMulSumcheckWit ℓn ℓm ℓk (ZMod p)) =>
        (w.1, matrixVecFunc (matrixIntCast p (w.1.aInt * w.1.bInt))))
      (fun _ => true)).append
      (Reduction.frame (Ctx := Alg1MidStmt G × MatMulSumcheckOut ℓn ℓm ℓk (ZMod p) G)
        (WCtx := Alg1Wit ℓn ℓm ℓk)
        (polyCommitOpenReduction (matrixBoolEquiv ℓn ℓk) prm.gC prm.hC prm.u))).verifier
    let V_eq := (pureCheckReduction
      (fun (x : (Alg1MidStmt G × MatMulSumcheckOut ℓn ℓm ℓk (ZMod p) G) ×
          (PolyCommitOut (ℓn + ℓk) (ZMod p) G × Unit)) => x.1.1)
      (fun (w : Alg1Wit ℓn ℓm ℓk × (((Fin (ℓn + ℓk) → Bool) → ZMod p) × Unit)) => w.1)
      (fun (x : (Alg1MidStmt G × MatMulSumcheckOut ℓn ℓm ℓk (ZMod p) G) ×
          (PolyCommitOut (ℓn + ℓk) (ZMod p) G × Unit)) =>
        decide (x.1.2.w = x.2.1.val))).verifier
    let P_strat1 := (ProverStrategy.split s1 s2 ·) <$> P_strat
    have hV1 : V₁ = ((V_cs.append V_5).append V_pc).append V_eq := rfl
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    change (plainLaw (P_strat1 >>= runStrategy _
      (((V_cs.append V_5).append V_pc).append V_eq).samplers)).toOuterMeasure _ ≤ _
    rw [Verifier.plainLaw_run_append ((V_cs.append V_5).append V_pc) V_eq P_strat1,
      Verifier.plainLaw_run_append (V_cs.append V_5) V_pc,
      Verifier.plainLaw_run_append V_cs V_5]
    simp only [_root_.PMF.bind_bind]
    dsimp only [V_cs]
    rw [alg1CommitCSample_plainLaw p prm P_strat1]
    simp only [_root_.PMF.bind_bind, _root_.PMF.bind_map, _root_.PMF.pure_bind]
    refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st0 => ?_
    refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (P_C, k1) => ?_
    by_cases hC_span : ∃ c : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_C = vectorCommit prm.gC c
    · obtain ⟨c, hc⟩ := hC_span
      let C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p) := matrixOfFlat c
      have hPC₀ : P_C = matrixCommit prm.gC C₀ := by
        rw [matrixCommit_def, matrixFlatFun_ofFlat]; exact hc
      by_cases hC_eq : C₀ = C_p
      · refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun r₁₂ => ?_)
          le_rfl
        refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun k_rest => ?_)
          le_rfl
        refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _
            fun (τ_alg5, k_pc) => ?_) le_rfl
        refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _
            fun (τ_pcC, k_eq) => ?_) le_rfl
        dsimp only [Function.comp_apply]
        rw [PMF.toOuterMeasure_map_apply]
        refine (MeasureTheory.measure_mono (t := ∅) fun rEq hev => ?_).trans (by simp)
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
        obtain ⟨mid, hout, hnot⟩ := hev
        have hfull : (alg1MatMulStage p prm).verifier.outputOn (P_A, P_B)
            (mkAlg1MatMulStageTranscript p P_C r₁₂.1 r₁₂.2 τ_alg5 τ_pcC) = some mid := hout
        obtain ⟨rfl, _⟩ := alg1MatMulStage_output_sound p prm P_A P_B P_C r₁₂ τ_alg5 τ_pcC mid hfull
        exact hnot ⟨P_C, r₁₂.1, r₁₂.2, τ_alg5, τ_pcC, rfl, rfl,
          Or.inr (Or.inl (hPC₀.trans (congrArg (matrixCommit prm.gC) hC_eq)))⟩
      · let badR : Set ((Fin ℓn → ZMod p) × (Fin ℓk → ZMod p)) :=
          {r₁₂ | MvPolynomial.eval (Sum.elim r₁₂.1 r₁₂.2) (matrixMLE C₀) =
            ∑ l : Fin ℓm → Bool,
              MvPolynomial.eval (Sum.elim r₁₂.1 (Cslib.BitString.bitPoint l)) (matrixMLE A_p) *
                MvPolynomial.eval (Sum.elim (Cslib.BitString.bitPoint l) r₁₂.2) (matrixMLE B_p)}
        refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le _ _ badRᶜ _
            (ℓm * ((2 : ℝ≥0∞) / p)) fun r₁₂ hr₁₂ hnot_bad => ?_) ?_
        · have hdiff : MvPolynomial.eval (Sum.elim r₁₂.1 r₁₂.2) (matrixMLE C₀) ≠
              ∑ l : Fin ℓm → Bool,
                MvPolynomial.eval (Sum.elim r₁₂.1 (Cslib.BitString.bitPoint l)) (matrixMLE A_p) *
                  MvPolynomial.eval (Sum.elim (Cslib.BitString.bitPoint l) r₁₂.2)
                    (matrixMLE B_p) := by
            simpa only [badR, Set.mem_compl_iff, Set.mem_ofPred_eq] using hnot_bad
          refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun k_rest => ?_
          have hmm := matMulDualSumcheck_sound prm.toMatMul ⟨P_A, P_B, r₁₂.1, r₁₂.2⟩ A_p B_p
            hrel.1 hrel.2.1 (pure k_rest)
          rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind,
            plainLaw_pure, _root_.PMF.pure_bind] at hmm
          refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le _ _
              {r5 | ¬ ((∃ out5, (matMulDualSumcheckReduction (F := ZMod p) (G := G)
                  prm.toMatMul).verifier.outputOn ⟨P_A, P_B, r₁₂.1, r₁₂.2⟩ r5.1 = some out5 ∧
                  out5.w ≠ ∑ l : Fin ℓm → Bool,
                    MvPolynomial.eval (Sum.elim r₁₂.1 (Cslib.BitString.bitPoint l))
                      (matrixMLE A_p) *
                      MvPolynomial.eval (Sum.elim (Cslib.BitString.bitPoint l) r₁₂.2)
                        (matrixMLE B_p)) ∧
                ¬ MatMulSumcheckCheats prm.toMatMul ⟨P_A, P_B, r₁₂.1, r₁₂.2⟩ A_p B_p r5.1)} _ 0
              fun (τ_alg5, k_pc) _ hok => ?_) ?_
          · refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _
                fun (τ_pcC, k_eq) => ?_) le_rfl
            dsimp only [Function.comp_apply]
            rw [PMF.toOuterMeasure_map_apply]
            refine (MeasureTheory.measure_mono (t := ∅) fun rEq hev => ?_).trans (by simp)
            simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
            obtain ⟨mid, hout, hnot⟩ := hev
            have hfull : (alg1MatMulStage p prm).verifier.outputOn (P_A, P_B)
                (mkAlg1MatMulStageTranscript p P_C r₁₂.1 r₁₂.2 τ_alg5 τ_pcC) = some mid := hout
            obtain ⟨rfl, mmOut, outC, hmmOut, houtC, hweq⟩ :=
              alg1MatMulStage_output_sound p prm P_A P_B P_C r₁₂ τ_alg5 τ_pcC mid hfull
            apply hnot
            refine ⟨P_C, r₁₂.1, r₁₂.2, τ_alg5, τ_pcC, rfl, rfl, Or.inr (Or.inr ?_)⟩
            by_cases hch5 : MatMulSumcheckCheats prm.toMatMul ⟨P_A, P_B, r₁₂.1, r₁₂.2⟩ A_p B_p
                τ_alg5
            · exact Or.inl hch5
            · by_cases hw_hon : mmOut.w = ∑ l : Fin ℓm → Bool,
                  MvPolynomial.eval (Sum.elim r₁₂.1 (Cslib.BitString.bitPoint l)) (matrixMLE A_p) *
                    MvPolynomial.eval (Sum.elim (Cslib.BitString.bitPoint l) r₁₂.2) (matrixMLE B_p)
              · refine Or.inr ⟨⟨C₀, hPC₀⟩, outC, houtC, fun C₀' hPC' hval => ?_⟩
                have hc_eq : C₀' = C₀ := by
                  have hc_flat : matrixFlatFun C₀' = matrixFlatFun C₀ :=
                    hbind.1 (by rw [← matrixCommit_def, ← matrixCommit_def, ← hPC', hPC₀])
                  ext i j
                  rw [← matrixFlatFun_encode C₀' i j, ← matrixFlatFun_encode C₀ i j, hc_flat]
                subst hc_eq
                apply hdiff
                rw [← eval_mle_matrixVecFunc C₀ r₁₂.1 r₁₂.2, ← hval, ← hweq, hw_hon]
              · exact False.elim (hok ⟨⟨mmOut, hmmOut, hw_hon⟩, hch5⟩)
          · rw [add_zero]
            have hcmp :
                (plainLaw (runStrategy _ V_5.samplers k_rest)).toOuterMeasure
                  {r5 | ¬ ((∃ out5, (matMulDualSumcheckReduction (F := ZMod p) (G := G)
                      prm.toMatMul).verifier.outputOn ⟨P_A, P_B, r₁₂.1, r₁₂.2⟩ r5.1 = some out5 ∧
                      out5.w ≠ ∑ l : Fin ℓm → Bool,
                        MvPolynomial.eval (Sum.elim r₁₂.1 (Cslib.BitString.bitPoint l))
                          (matrixMLE A_p) *
                          MvPolynomial.eval (Sum.elim (Cslib.BitString.bitPoint l) r₁₂.2)
                            (matrixMLE B_p)) ∧
                    ¬ MatMulSumcheckCheats prm.toMatMul ⟨P_A, P_B, r₁₂.1, r₁₂.2⟩ A_p B_p r5.1)}ᶜ ≤
                ℓm * ((2 : ℝ≥0∞) / p) := by
              dsimp only [V_5]; rw [Reduction.frame_samplers]
              refine le_trans (MeasureTheory.measure_mono ?_) (by simpa only [ZMod.card] using hmm)
              intro r hr
              simp only [Set.mem_compl_iff, not_not, Set.mem_ofPred_eq] at hr ⊢
              exact hr
            exact hcmp
        · rw [compl_compl]
          have hsz := matrixMul_random_eval_sound A_p B_p C₀ hC_eq
          let eR : (Fin ℓn → ZMod p) × (Fin ℓk → ZMod p) ≃ (Fin ℓn ⊕ Fin ℓk → ZMod p) :=
            ⟨fun r => Sum.elim r.1 r.2, fun f => (f ∘ Sum.inl, f ∘ Sum.inr),
              fun ⟨a, b⟩ => rfl, fun f => by funext x; cases x <;> rfl⟩
          have hunif :
              (Cslib.Probability.PMF.uniformOfFintype
                  ((Fin ℓn → ZMod p) × (Fin ℓk → ZMod p))).toOuterMeasure badR =
                (Cslib.Probability.PMF.uniformOfFintype (Fin ℓn ⊕ Fin ℓk → ZMod p)).toOuterMeasure
                  {r : Fin ℓn ⊕ Fin ℓk → ZMod p |
                    MvPolynomial.eval r (matrixMLE C₀) =
                      ∑ l : Fin ℓm → Bool,
                        MvPolynomial.eval (Sum.elim (r ∘ Sum.inl) (Cslib.BitString.bitPoint l))
                          (matrixMLE A_p) *
                          MvPolynomial.eval (Sum.elim (Cslib.BitString.bitPoint l) (r ∘ Sum.inr))
                            (matrixMLE B_p)} := by
            rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
              Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
            congr 1
            · congr 1
              refine Finset.card_bij (fun r _ => eR r) ?_ ?_ ?_
              · intro r hr; simpa [badR, eR] using hr
              · intro a _ b _ h; exact eR.injective h
              · intro f hf
                refine ⟨eR.symm f, ?_, eR.apply_symm_apply f⟩
                simpa [badR, eR] using hf
            · rw [Fintype.card_congr eR]
          rw [hunif]
          dsimp only [ε₁]
          refine add_le_add (le_trans hsz (by simp only [ZMod.card]; exact le_rfl)) le_rfl
    · refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun r₁₂ => ?_) le_rfl
      refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun k_rest => ?_) le_rfl
      refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _
          fun (τ_alg5, k_pc) => ?_) le_rfl
      refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _
          fun (τ_pcC, k_eq) => ?_) le_rfl
      dsimp only [Function.comp_apply]
      rw [PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono (t := ∅) fun rEq hev => ?_).trans (by simp)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
      obtain ⟨mid, hout, hnot⟩ := hev
      have hfull : (alg1MatMulStage p prm).verifier.outputOn (P_A, P_B)
          (mkAlg1MatMulStageTranscript p P_C r₁₂.1 r₁₂.2 τ_alg5 τ_pcC) = some mid := hout
      obtain ⟨rfl, _⟩ := alg1MatMulStage_output_sound p prm P_A P_B P_C r₁₂ τ_alg5 τ_pcC mid hfull
      exact hnot ⟨P_C, r₁₂.1, r₁₂.2, τ_alg5, τ_pcC, rfl, rfl, Or.inl fun ⟨C₀, hPC₀⟩ =>
        hC_span ⟨matrixFlatFun C₀, by rw [← matrixCommit_def]; exact hPC₀⟩⟩
  · intro τ₁ mid hvo₁ hgood₁ P_strat2
    rcases hgood₁ with ⟨P_C, r₁, r₂, τ_alg5, τ_pcC, rfl, rfl, hnotSpan | hPC_eq | hch1⟩
    · refine le_trans ?_ (zero_le : (0 : ℝ≥0∞) ≤ ε₂)
      rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono (t := ∅) fun r2Exec hev => ?_).trans (by simp)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
      have hspan := hev.2.1
      rw [alg1LayerInGSpan_mkMatMul_append_iff] at hspan
      exact hnotSpan hspan.1
    · let V_rs := (alg1RoundSend p prm).verifier
      let V_rpE := (Reduction.frame
        (Ctx := Alg1OutStmt G × G)
        (WCtx := Alg1OutWit ℓn ℓm ℓk × (Fin (2 ^ (ℓn + ℓk)) → ℕ))
        (rangeProofReduction (F := ZMod p) (G := G) prm.rpE)).verifier
      let V_rpC' := ((pureCheckReduction
        (fun (x : (Alg1OutStmt G × G) × Unit) => x.1)
        (fun (w : (Alg1OutWit ℓn ℓm ℓk × (Fin (2 ^ (ℓn + ℓk)) → ℕ)) × Unit) => w.1)
        (fun _ => true)).append
        (Reduction.frame (Ctx := Alg1OutStmt G) (WCtx := Alg1OutWit ℓn ℓm ℓk)
          (rangeProofReduction (F := ZMod p) (G := G) prm.rpC'))).verifier
      let V_chk := (pureCheckReduction
        (fun (x : Alg1OutStmt G × Unit) => x.1)
        (fun (w : Alg1OutWit ℓn ℓm ℓk × Unit) => w.1) (fun _ => true)).verifier
      rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
      change (plainLaw (pure P_strat2 >>= runStrategy _
        (((V_rs.append V_rpE).append V_rpC').append V_chk).samplers)).toOuterMeasure _ ≤ _
      rw [Verifier.plainLaw_run_append ((V_rs.append V_rpE).append V_rpC') V_chk,
        Verifier.plainLaw_run_append (V_rs.append V_rpE) V_rpC',
        Verifier.plainLaw_run_append V_rs V_rpE]
      simp only [_root_.PMF.bind_bind]
      have hVrs :
          plainLaw ((ProverStrategy.split _ (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s) ·) <$>
            ((ProverStrategy.split _
                ([] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2)) ·) <$>
              ((ProverStrategy.split _ [] ·) <$> pure P_strat2)) >>= runStrategy _ V_rs.samplers) =
            (plainLaw (ProverStrategy.split _ _ (ProverStrategy.split _ _
                (ProverStrategy.split _ _ P_strat2)))).bind fun (P_C', kE) =>
              PMF.pure ((P_C', ()), kE) := by
        simp only [runStrategy, plainLaw_bind, plainLaw_pure,
          plainLaw_map, _root_.PMF.pure_bind, _root_.PMF.bind_map]
        rfl
      rw [hVrs]
      simp only [_root_.PMF.bind_bind, _root_.PMF.bind_map, _root_.PMF.pure_bind]
      refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (P_C', kE) => ?_
      let P_E_sh := P_C - ((2 : ZMod p) ^ s) • P_C' +
        vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (s - 1))
      let P_C'_sh := P_C' + vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (t + 1))
      by_cases hC'_span : ∃ c' : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_C' = vectorCommit prm.gC c'
      · obtain ⟨c', hc'⟩ := hC'_span
        let targetE : Fin (2 ^ (ℓn + ℓk)) → ZMod p :=
          fun j => matrixFlatFun C_p j - (2 : ZMod p) ^ s * c' j + (2 : ZMod p) ^ (s - 1)
        let targetC' : Fin (2 ^ (ℓn + ℓk)) → ZMod p :=
          fun j => c' j + (2 : ZMod p) ^ (t + 1)
        have hPE_commit : P_E_sh = vectorCommit (prm.rpE.gM ∘ finToClog) targetE := by
          dsimp only [P_E_sh, targetE]; rw [hPC_eq, hc']
          change matrixCommit prm.gC C_p - ((2 : ZMod p) ^ s) • vectorCommit prm.gC c' +
            vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (s - 1)) = vectorCommit prm.gC _
          rw [matrixCommit_def, vectorCommit_add, vectorCommit_sub, vectorCommit_smul]
        have hPC'_commit : P_C'_sh = vectorCommit (prm.rpC'.gM ∘ finToClog) targetC' := by
          dsimp only [P_C'_sh, targetC']; rw [hc', ← prm.h_g_eq]
          change vectorCommit prm.gC c' + vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (t + 1)) =
            vectorCommit prm.gC _
          rw [vectorCommit_add]
        by_cases hC'_hon : P_C' = P_C'_hon
        · refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _
              fun (τ_rpE, kC') => ?_) le_rfl
          refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _
              fun (τ_rpC', kChk) => ?_) le_rfl
          dsimp only [Function.comp_apply]
          rw [PMF.toOuterMeasure_map_apply]
          refine (MeasureTheory.measure_mono (t := ∅) fun rChk hev => ?_).trans (by simp)
          simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
          obtain ⟨⟨out, hout, hne⟩, _⟩ := hev
          dsimp only [Execution.output] at hout
          obtain ⟨rfl, _⟩ := alg1RoundStage_output_sound p prm ⟨P_A, P_B, P_C⟩ P_C'
            τ_rpE τ_rpC' out hout
          rcases hne with hneC | hneC'
          · exact hneC hPC_eq
          · exact hneC' hC'_hon
        · by_cases hE_ok : ∀ j : Fin (2 ^ (ℓn + ℓk)),
              ∃ x : ℕ, x < 2 ^ s ∧ targetE j = (x : ZMod p)
          · have hC'_bad : ¬ ∀ j : Fin (2 ^ (ℓn + ℓk)),
                ∃ x : ℕ, x < 2 ^ (t + 2) ∧ targetC' j = (x : ZMod p) := by
              intro hC'_ok
              apply hC'_hon
              refine hc'.trans
                (alg1_round_arithmetic_eq p hs hbits prm.gC wit hrel.2.2 c' ?_ hC'_ok)
              intro j
              simpa only [targetE, matrixIntCast_mul] using hE_ok j
            refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _
                fun (τ_rpE, kC') => ?_) le_rfl
            have hrpC' := rangeProofReduction_sound_noncompressing_idealization prm.rpC'
              hbind.2.2 P_C'_sh targetC' hPC'_commit hC'_bad (pure kC')
            rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind,
              plainLaw_pure, _root_.PMF.pure_bind] at hrpC'
            have hkC'_plain :
                plainLaw (runStrategy ([] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2))
                  V_rpC'.samplers kC') =
                (plainLaw (runStrategy (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2))
                  (rangeProofReduction (F := ZMod p) (G := G) prm.rpC').verifier.samplers
                  kC')).map (fun x => (Spec.Transcript.append []
                    (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2)) () x.1, x.2)) := by
              dsimp only [V_rpC', Reduction.append]
              rw [← pure_bind kC' (runStrategy _ _), Verifier.plainLaw_run_append]
              have hPchk :
                  plainLaw ((ProverStrategy.split []
                      (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2)) ·) <$> pure kC' >>=
                    runStrategy [] (pureCheckReduction
                      (fun (x : (Alg1OutStmt G × G) × Unit) => x.1)
                      (fun (w : (Alg1OutWit ℓn ℓm ℓk × (Fin (2 ^ (ℓn + ℓk)) → ℕ)) × Unit) => w.1)
                      (fun _ => true)).verifier.samplers) =
                    PMF.pure ((), kC') := by
                simp only [runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_map,
                  PMF.map, Function.comp_def, _root_.PMF.pure_bind]
                rfl
              rw [hPchk, _root_.PMF.pure_bind, Reduction.frame_samplers]
            have hVchk : ∀ (x : ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty) [] α),
                plainLaw (runStrategy [] V_chk.samplers x) = PMF.pure ((), x) := fun x => by
              simp only [runStrategy, plainLaw_pure]
            simp only [Function.comp_def, hkC'_plain, hVchk]
            have hmap_eq :
                ((plainLaw (runStrategy (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2))
                    (rangeProofReduction (F := ZMod p) (G := G) prm.rpC').verifier.samplers
                    kC')).map
                  (fun x => (Spec.Transcript.append []
                    (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2)) () x.1, x.2))).bind
                  (fun x => PMF.map
                    (fun x₁ => (Spec.Transcript.append
                      ([Round.prover G (OracleInterface.full G)] ++
                        rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s ++
                        ([] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2))) []
                      (Spec.Transcript.append
                        ([Round.prover G (OracleInterface.full G)] ++
                          rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s)
                        ([] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2))
                        (Spec.Transcript.append [Round.prover G (OracleInterface.full G)]
                          (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s) (P_C', ()) τ_rpE)
                        x.1) x₁.1, x₁.2))
                    (PMF.pure ((), x.2))) =
                (plainLaw (runStrategy (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2))
                  (rangeProofReduction (F := ZMod p) (G := G) prm.rpC').verifier.samplers kC')).map
                  (fun x => (Spec.Transcript.append
                    ([Round.prover G (OracleInterface.full G)] ++
                      rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s ++
                      ([] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2))) []
                    (Spec.Transcript.append
                      ([Round.prover G (OracleInterface.full G)] ++
                        rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s)
                      ([] ++ rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2))
                      (Spec.Transcript.append [Round.prover G (OracleInterface.full G)]
                        (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) s) (P_C', ()) τ_rpE)
                      (Spec.Transcript.append []
                        (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) (t + 2)) () x.1)) (),
                    x.2)) := by
              simp only [PMF.map, _root_.PMF.bind_bind, _root_.PMF.pure_bind, Function.comp_def]
            rw [hmap_eq]
            refine le_trans ?_ (le_trans hrpC'
              (by simp only [ZMod.card]; exact le_add_left le_rfl))
            rw [PMF.toOuterMeasure_map_apply]
            refine MeasureTheory.measure_mono fun rC' hrC' => ?_
            simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hrC' ⊢
            obtain ⟨⟨out, hout, _⟩, _, hnocheat⟩ := hrC'
            dsimp only [Execution.output] at hout
            obtain ⟨rfl, _, hrpC'_out⟩ :=
              alg1RoundStage_output_sound p prm ⟨P_A, P_B, P_C⟩ P_C' τ_rpE rC'.1 out hout
            refine ⟨hrpC'_out, fun hch => hnocheat ?_⟩
            change Alg1LayerCryptoCheats p prm P_A P_B wit
              (mkAlg1LayerTranscript p P_C r₁ r₂ τ_alg5 τ_pcC P_C' τ_rpE rC'.1)
            rw [alg1LayerCryptoCheats_mk_iff]
            exact Or.inr (Or.inr ⟨hPC_eq, ⟨c', hc'⟩, fun c'' hc'' => by
              have hc_eq : c'' = c' := hbind.1 (hc''.symm.trans hc')
              subst hc_eq; exact Or.inr hch⟩)
          · have hrpE' := rangeProofReduction_sound_noncompressing_idealization prm.rpE
              hbind.2.1 P_E_sh targetE hPE_commit hE_ok (pure kE)
            rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind,
              plainLaw_pure, _root_.PMF.pure_bind] at hrpE'
            refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le _ _
                {rE | (rangeProofReduction (F := ZMod p) (G := G) prm.rpE).verifier.outputOn
                    P_E_sh rE.1 = some () ∧
                  ¬ RangeProofIpaCheats prm.rpE P_E_sh targetE rE.1}ᶜ _ 0
                fun (τ_rpE, kC') _ hnotE => ?_) ?_
            · refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _
                  fun (τ_rpC', kChk) => ?_) le_rfl
              dsimp only [Function.comp_apply]
              rw [PMF.toOuterMeasure_map_apply]
              refine (MeasureTheory.measure_mono (t := ∅) fun rChk hev => ?_).trans (by simp)
              simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
              obtain ⟨⟨out, hout, _⟩, _, hnocheat⟩ := hev
              dsimp only [Execution.output] at hout
              obtain ⟨rfl, hrpE_out, _⟩ :=
                alg1RoundStage_output_sound p prm ⟨P_A, P_B, P_C⟩ P_C' τ_rpE τ_rpC' out hout
              apply hnotE
              refine ⟨hrpE_out, fun hchE => hnocheat ?_⟩
              change Alg1LayerCryptoCheats p prm P_A P_B wit
                (mkAlg1LayerTranscript p P_C r₁ r₂ τ_alg5 τ_pcC P_C' τ_rpE τ_rpC')
              rw [alg1LayerCryptoCheats_mk_iff]
              exact Or.inr (Or.inr ⟨hPC_eq, ⟨c', hc'⟩, fun c'' hc'' => by
                have hc_eq : c'' = c' := hbind.1 (hc''.symm.trans hc')
                subst hc_eq; exact Or.inl hchE⟩)
            · rw [compl_compl, add_zero]
              refine le_trans ?_ (le_trans hrpE'
                (by simp only [ZMod.card]; exact le_add_right le_rfl))
              dsimp only [V_rpE]; rw [Reduction.frame_samplers]
              exact MeasureTheory.measure_mono fun r hr => by
                simpa only [Set.mem_preimage, Set.mem_ofPred_eq] using hr
      · refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _
            fun (τ_rpE, kC') => ?_) le_rfl
        refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _
            fun (τ_rpC', kChk) => ?_) le_rfl
        dsimp only [Function.comp_apply]
        rw [PMF.toOuterMeasure_map_apply]
        refine (MeasureTheory.measure_mono (t := ∅) fun rChk hev => ?_).trans (by simp)
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
        have hspan := hev.2.1
        change Alg1LayerInGSpan p prm
          (mkAlg1LayerTranscript p P_C r₁ r₂ τ_alg5 τ_pcC P_C' τ_rpE τ_rpC') at hspan
        rw [alg1LayerInGSpan_mk_iff] at hspan
        exact hC'_span hspan.2
    · refine le_trans ?_ (zero_le : (0 : ℝ≥0∞) ≤ ε₂)
      rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono (t := ∅) fun r2Exec hev => ?_).trans (by simp)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
      apply hev.2.2
      rw [alg1LayerCryptoCheats_mkMatMul_append_iff]
      rcases hch1 with h5 | ⟨hC_sp, outC, houtC, hneC⟩
      · exact Or.inl h5
      · exact Or.inr (Or.inl ⟨hC_sp, outC, houtC, hneC⟩)

/-- **Non-compressing perfectly-binding idealization of full `algorithm1Reduction`**: under
`prm.NonCompressingInjective p`, any prover strategy whose commitments satisfy
`Alg1LayerInGSpan p prm r.transcript.2` convinces the verifier to output `out.pC` different from
`matrixCommit prm.gC (intCast(A) * intCast(B))` or `out.pC'` different from
`matrixCommit prm.gC (matrixIntCast p (R(A * B)))` without triggering `Alg1LayerCryptoCheats` with
probability at most the Schwartz–Zippel + range-proof union bound. -/
theorem algorithm1Reduction_sound_noncompressing_idealization {ℓn ℓm ℓk s t : ℕ} (p : ℕ)
    [hp : Fact p.Prime] (hp2 : 2 < p) (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (hbind : prm.NonCompressingInjective p)
    (wit : Alg1Wit ℓn ℓm ℓk)
    (hfp : ∀ i j, IsFixedPoint t s ((wit.aInt * wit.bInt) i j))
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (algorithm1Spec ℓn ℓm ℓk s t p G) α)) :
    (World.plain.eval ((algorithm1Reduction p prm).verifier.execute () P_strat)).toOuterMeasure
        {r | r.transcript.1 =
            (matrixCommit prm.gA (matrixIntCast p wit.aInt),
             matrixCommit prm.gB (matrixIntCast p wit.bInt)) ∧
          (∃ out, r.output = some out ∧
            (out.pC ≠ matrixCommit prm.gC (matrixIntCast p wit.aInt * matrixIntCast p wit.bInt) ∨
             out.pC' ≠ matrixCommit prm.gC
               (matrixIntCast p (matrixRoundOp s (wit.aInt * wit.bInt))))) ∧
          Alg1LayerInGSpan p prm r.transcript.2 ∧
          ¬ Alg1LayerCryptoCheats p prm
            (matrixCommit prm.gA (matrixIntCast p wit.aInt))
            (matrixCommit prm.gB (matrixIntCast p wit.bInt)) wit r.transcript.2} ≤
      ((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + ℓm * ((2 : ℝ≥0∞) / p) +
        ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * s)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * (t + 2))) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) := by
  let V₀ := (alg1InitSend p prm).verifier
  let V₁ := (alg1LayerReduction p prm).verifier
  let P_A := matrixCommit prm.gA (matrixIntCast p wit.aInt)
  let P_B := matrixCommit prm.gB (matrixIntCast p wit.bInt)
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  change (plainLaw (P_strat >>= runStrategy _ (V₀.append V₁).samplers)).toOuterMeasure _ ≤ _
  rw [Verifier.plainLaw_run_append V₀ V₁]
  have hV₀ :
      plainLaw ((ProverStrategy.split [.prover (G × G) (OracleInterface.full (G × G))]
          (alg1LayerSpec ℓn ℓm ℓk s t p G) ·) <$> P_strat >>= runStrategy _ V₀.samplers) =
        (plainLaw P_strat).bind fun st0 =>
          (plainLaw (ProverStrategy.split _ _ st0)).bind fun (P_AB, k0) =>
            PMF.pure ((P_AB, ()), k0) := by
    simp only [runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_map,
      _root_.PMF.pure_bind, _root_.PMF.bind_map]
    rfl
  rw [hV₀]
  simp only [_root_.PMF.bind_bind, _root_.PMF.pure_bind]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st0 => ?_
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (P_AB, k0) => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hAB : P_AB = (P_A, P_B)
  · subst hAB
    have hsnd := alg1LayerReduction_sound_noncompressing_idealization p hp2 hs hbits prm hbind
      P_A P_B wit ⟨rfl, rfl, hfp⟩ (pure k0)
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind, plainLaw_pure,
      _root_.PMF.pure_bind] at hsnd
    refine le_trans (MeasureTheory.measure_mono fun r hev => ?_) hsnd
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev ⊢
    obtain ⟨_, ⟨out, hout, hne⟩, hspan, hnocheat⟩ := hev
    dsimp only [Execution.output] at hout
    rw [show Spec.Transcript.append [.prover (G × G) (OracleInterface.full (G × G))]
        (alg1LayerSpec ℓn ℓm ℓk s t p G) ((P_A, P_B), ()) r.1 = ((P_A, P_B), r.1) from rfl,
      algorithm1Reduction_outputOn_cons p prm (P_A, P_B)] at hout
    exact ⟨⟨out, hout, hne⟩, hspan, hnocheat⟩
  · refine (MeasureTheory.measure_mono (t := ∅) fun r hev => ?_).trans (by simp)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
    exact hAB hev.1

end Papers.arxiv_2505_17623
