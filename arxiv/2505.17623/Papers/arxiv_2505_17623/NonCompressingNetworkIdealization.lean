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

public import Papers.arxiv_2505_17623.NonCompressingIdealization
public import Papers.arxiv_2505_17623.NetworkProtocol
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Non-Compressing Perfectly-Binding Idealization (Algorithm 8 and FixedPointNetwork)

This module retains the information-theoretic, **non-compressing** vector-space idealizations
(assuming `Function.Injective` on Pedersen/vector commitments) for Algorithm 8 and
`FixedPointNetwork` as separate theorems alongside the computable `Type`-level special-soundness
extractors in `ReLUProtocol.lean` and `NetworkProtocol.lean`:
* **`Alg8Params.NonCompressingInjective`**, **`NetworkParams.NonCompressingInjective`**:
  information-theoretic injectivity of `vectorCommit` and `pedersenVecCommit`;
* **Span preconditions (`Alg8LayerInGSpan`, `NetworkLayerInGSpan`)**: because verbatim
  Algorithms 1, 2, 6, 8, and `FixedPointNetwork` share generators `(\mathbf{g}, \mathbf{h}, u)`
  without enforcing that prover commitments lie in `span(\mathbf{g})` (see
  `ProtocolRefutations.lean`), non-`span` commitments are explicitly excluded via
  `Alg8LayerInGSpan` and `NetworkLayerInGSpan` rather than folded into `*CryptoCheats` (for
  unconditional soundness without span preconditions, see `RepairedLayerProtocols.lean` and
  `RepairedNetworkProtocol.lean`);
* **Important domain caveat**: `NonCompressingInjective` is **provably `False`** in every
  prime-order cyclic group `G` and forces non-compressing plaintext-sized group representations
  (as illustrated by `protocol_soundness_noncompressing_idealization_witness` over the vector space
  `Fin 128 → ZMod 65537`). It is a perfectly-binding vector-space idealization, **not**
  computational discrete-logarithm binding in prime-order groups;
* For computable `Type`-level span-conditional special soundness without commitment injectivity,
  see `alg8LayerReduction_sound_of_inGSpan`, `algorithm8Reduction_sound_of_inGSpan`
  (`ReLUProtocol.lean`), `networkLayerReduction_sound_of_inGSpan`, and
  `networkReduction_sound_of_inGSpan` (`NetworkProtocol.lean`).
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.Interactive Cslib.Probability Cslib.OracleSpec
open scoped ENNReal Cslib

/-! ### Algorithm 8 Non-Compressing Perfectly-Binding Idealization -/

/-- **Non-compressing vector-space idealization** for `Alg8Params`: information-theoretic
injectivity of `vectorCommit prm.g` and `prm.rpY`. Unsatisfiable in every prime-order cyclic
group; see `alg8LayerExtract` and `alg8LayerReduction_sound` in `ReLUProtocol.lean` for computable
extraction without commitment injectivity. -/
@[expose] def Alg8Params.NonCompressingInjective {ℓn ℓk r : ℕ} (p : ℕ) {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G) : Prop :=
  Function.Injective (vectorCommit (F := ZMod p) prm.g) ∧
  prm.rpY.NonCompressingInjective (ZMod p)

/-- **Non-compressing perfectly-binding idealization of `alg8LayerReduction`**: under
`prm.NonCompressingInjective p`, any prover strategy whose commitments satisfy
`Alg8LayerInGSpan p prm r.transcript` convinces the verifier to output
`out.pB ≠ matrixCommit prm.g (matrixIntCast p (matrixReLU A_int))` without triggering
`Alg8LayerCryptoCheats` with probability at most the range-proof + Schwartz–Zippel + Algorithm 7
union bound. -/
theorem alg8LayerReduction_sound_noncompressing_idealization {ℓn ℓk r : ℕ} (p : ℕ)
    [hp : Fact p.Prime] (hp2 : 2 < p) (hr : 2 ^ r - 1 ≤ (p - 1) / 2)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (hbind : prm.NonCompressingInjective p)
    (P_A : G) (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (hPA : P_A = matrixCommit prm.g (matrixIntCast p A_int))
    (hA_sym : ∀ i j, A_int i j ∈ symmetricResidueSet p)
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (alg8LayerSpec ℓn ℓk r p G) α)) :
    (World.plain.eval ((alg8LayerReduction p prm).verifier.execute P_A P_strat)).toOuterMeasure
        {r | (∃ out, r.output = some out ∧
            out.pB ≠ matrixCommit prm.g (matrixIntCast p (matrixReLU A_int))) ∧
          Alg8LayerInGSpan p prm r.transcript ∧
          ¬ Alg8LayerCryptoCheats p prm P_A A_int r.transcript} ≤
      ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * r)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        (((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + (ℓn + ℓk : ℕ) * ((3 : ℝ≥0∞) / p)) := by
  let P_B_hon := matrixCommit prm.g (matrixIntCast p (matrixReLU A_int))
  let s1 := alg8RangeStageSpec ℓn ℓk r p G
  let s2 := [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
    reluSumcheckSpec (ℓn + ℓk) (ZMod p) G
  let V₁ := (alg8Stage1 p prm).verifier
  let V₂ := (alg8Stage2 p prm).verifier
  let V₃ := (pureCheckReduction
    (fun (x : Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G) => x.1)
    (fun (w : Alg8OutWit ℓn ℓk × ReLUSumcheckWit (ℓn + ℓk) (ZMod p)) => w.1)
    (fun (x : Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G) => by
      classical
      exact decide ((2 : ZMod p) • x.1.pB = x.1.pA + x.1.pY))).verifier
  let good₁ : Spec.Transcript s1 → (G × G) × Unit → Prop := fun τ₁ mid =>
    mid.1.1 = P_A ∧
    ((¬ ∃ y : Fin (2 ^ (ℓn + ℓk)) → ZMod p, mid.1.2 = vectorCommit prm.g y) ∨
      (∃ y : Fin (2 ^ (ℓn + ℓk)) → ZMod p, mid.1.2 = vectorCommit prm.g y ∧
        ∀ j : Fin (2 ^ (ℓn + ℓk)), ∃ x : ℕ, x < 2 ^ r ∧ y j = (x : ZMod p)) ∨
      let sp1 := Spec.Transcript.split [.prover G (OracleInterface.full G)]
        (rangeProofSpec (ZMod p) G (2 ^ (ℓn + ℓk)) r) τ₁
      ((∃ y : Fin (2 ^ (ℓn + ℓk)) → ZMod p, mid.1.2 = vectorCommit prm.g y) ∧
        ∀ y : Fin (2 ^ (ℓn + ℓk)) → ZMod p, mid.1.2 = vectorCommit prm.g y →
          RangeProofIpaCheats prm.rpY mid.1.2 y sp1.2))
  let ε₁ : ℝ≥0∞ :=
    ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * r)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
      (p - 1 : ℕ)
  let ε₂ : ℝ≥0∞ := ((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + (ℓn + ℓk : ℕ) * ((3 : ℝ≥0∞) / p)
  let good₁₂ : Spec.Transcript (s1 ++ s2) →
      (Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G) → Prop := fun τ₁₂ mid =>
    ¬ Alg8LayerInGSpan p prm (Spec.Transcript.append (s1 ++ s2) [] τ₁₂ ()) ∨
    ((2 : ZMod p) • mid.1.pB = mid.1.pA + mid.1.pY → mid.1.pB = P_B_hon) ∨
      Alg8LayerCryptoCheats p prm P_A A_int (Spec.Transcript.append (s1 ++ s2) [] τ₁₂ ())
  have hV : (alg8LayerReduction p prm).verifier = (V₁.append V₂).append V₃ := rfl
  rw [hV, ← add_zero (ε₁ + ε₂)]
  refine Verifier.execute_append_union_le (V₁.append V₂) V₃ P_A P_strat good₁₂
    (fun r => (∃ out, r.output = some out ∧ out.pB ≠ P_B_hon) ∧
      Alg8LayerInGSpan p prm r.transcript ∧
      ¬ Alg8LayerCryptoCheats p prm P_A A_int r.transcript)
    (fun _ _ _ ⟨⟨_, hout, _⟩, _⟩ => by simp at hout) (ε₁ := ε₁ + ε₂) (ε₂ := 0) ?_ ?_
  · refine Verifier.execute_append_union_le V₁ V₂ P_A
      ((ProverStrategy.split (s1 ++ s2) [] ·) <$> P_strat) good₁
      (fun r => ∃ mid, r.output = some mid ∧ ¬ good₁₂ r.transcript mid)
      (fun _ _ _ ⟨_, hout, _⟩ => by simp at hout) (ε₁ := ε₁) (ε₂ := ε₂) ?_ ?_
    · let V_y := (alg8SendY p prm).verifier
      let V_rp := (Reduction.frame
        (Ctx := G × G) (WCtx := Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
        (rangeProofReduction (F := ZMod p) (G := G) prm.rpY)).verifier
      let P_strat1 := (ProverStrategy.split s1 s2 ·) <$>
        ((ProverStrategy.split (s1 ++ s2) [] ·) <$> P_strat)
      have hV1 : V₁ = V_y.append V_rp := rfl
      rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
      change (plainLaw (P_strat1 >>= runStrategy _ (V_y.append V_rp).samplers)).toOuterMeasure
          _ ≤ _
      rw [Verifier.plainLaw_run_append V_y V_rp P_strat1]
      dsimp only [V_y]
      rw [alg8SendY_plainLaw]
      simp only [_root_.PMF.bind_bind, _root_.PMF.pure_bind]
      refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st0 => ?_
      refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (P_Y, k1) => ?_
      rw [Reduction.frame_samplers]
      by_cases hY_span : ∃ y : Fin (2 ^ (ℓn + ℓk)) → ZMod p, P_Y = vectorCommit prm.g y
      · obtain ⟨y, hPY⟩ := hY_span
        by_cases hy_ok :
            ∀ j : Fin (2 ^ (ℓn + ℓk)), ∃ x : ℕ, x < 2 ^ r ∧ y j = (x : ZMod p)
        · refine le_trans ?_ (zero_le : (0 : ℝ≥0∞) ≤ ε₁)
          rw [PMF.toOuterMeasure_map_apply]
          refine (MeasureTheory.measure_mono (t := ∅) fun rRp hev => ?_).trans (by simp)
          simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
          obtain ⟨mid, hout, hnot⟩ := hev
          dsimp only [Execution.output] at hout
          obtain ⟨rfl, _⟩ := alg8Stage1_output_sound p prm P_A P_Y rRp.1 mid hout
          exact hnot ⟨rfl, Or.inr (Or.inl ⟨y, hPY, hy_ok⟩)⟩
        · have hrpY := rangeProofReduction_sound_noncompressing_idealization prm.rpY hbind.2
            P_Y y hPY hy_ok (pure k1)
          rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind,
            plainLaw_pure, _root_.PMF.pure_bind] at hrpY
          rw [PMF.toOuterMeasure_map_apply]
          refine le_trans (MeasureTheory.measure_mono ?_)
            (by simpa only [ZMod.card] using hrpY)
          intro rRp hrRp
          simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hrRp ⊢
          obtain ⟨mid, hout, hnot⟩ := hrRp
          dsimp only [Execution.output] at hout
          obtain ⟨rfl, hrp_out⟩ := alg8Stage1_output_sound p prm P_A P_Y rRp.1 mid hout
          refine ⟨hrp_out, fun hch => hnot ?_⟩
          refine ⟨rfl, Or.inr (Or.inr ⟨⟨y, hPY⟩, fun y' hy' => ?_⟩)⟩
          have hy_eq : y' = y := hbind.1 (hy'.symm.trans hPY)
          subst hy_eq
          dsimp only [Execution.transcript]
          rw [Spec.Transcript.split_append]
          exact hch
      · refine le_trans ?_ (zero_le : (0 : ℝ≥0∞) ≤ ε₁)
        rw [PMF.toOuterMeasure_map_apply]
        refine (MeasureTheory.measure_mono (t := ∅) fun rRp hev => ?_).trans (by simp)
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
        obtain ⟨mid, hout, hnot⟩ := hev
        dsimp only [Execution.output] at hout
        obtain ⟨rfl, _⟩ := alg8Stage1_output_sound p prm P_A P_Y rRp.1 mid hout
        exact hnot ⟨rfl, Or.inl hY_span⟩
    · intro τ₁ mid hvo₁ hgood₁ P_strat2
      have hsp1 := alg8Stage1_mid_pY p prm P_A τ₁ mid hvo₁
      rcases hgood₁ with ⟨hpA, hnotSpan | hy_ok | hch1⟩
      · refine le_trans ?_ (zero_le : (0 : ℝ≥0∞) ≤ ε₂)
        rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
        refine (MeasureTheory.measure_mono (t := ∅) fun r₂ hev => ?_).trans (by simp)
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
        rcases r₂ with ⟨⟨P_B, s, τ_alg7⟩, _res₂⟩
        obtain ⟨mid2, _, hnot2⟩ := hev
        apply hnot2
        refine Or.inl fun hspan => hnotSpan ?_
        dsimp only [Execution.transcript, s1, s2] at hspan
        have htr2 : Spec.Transcript.append
            [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
            (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) (P_B, s, ()) τ_alg7 = (P_B, s, τ_alg7) := rfl
        rw [← htr2, alg8LayerInGSpan_append_iff] at hspan
        dsimp only at hspan
        rwa [hsp1] at hspan
      · obtain ⟨y, hPY, hy_range⟩ := hy_ok
        let V_bs := (alg8SendBSample p prm).verifier
        let V_7 := (Reduction.frame (Ctx := Alg8OutStmt G) (WCtx := Alg8OutWit ℓn ℓk)
          (reluDualSumcheckReduction (F := ZMod p) (G := G)
            (matrixBoolEquiv ℓn ℓk) prm.toReLU)).verifier
        have hV2 : V₂ = V_bs.append V_7 := rfl
        rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
        change (plainLaw
            (pure P_strat2 >>= runStrategy _ (V_bs.append V_7).samplers)).toOuterMeasure _ ≤ _
        rw [Verifier.plainLaw_run_append V_bs V_7]
        dsimp only [V_bs]
        rw [alg8SendBSample_plainLaw]
        simp only [_root_.PMF.bind_bind, _root_.PMF.pure_bind]
        refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (P_B, kB) => ?_
        rw [Reduction.frame_samplers]
        let a₀ := matrixVecFunc (matrixIntCast p A_int)
        let y₀ := matrixVecFunc (matrixOfFlat y)
        by_cases hsq : ∀ b : Fin (ℓn + ℓk) → Bool, a₀ b ^ 2 = y₀ b ^ 2
        · refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le (error := 0) _ _ _
              fun s => le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le (error := 0) _ _ _
                fun k_rest => ?_) le_rfl) (zero_le)
          dsimp only [Function.comp_apply]
          rw [PMF.toOuterMeasure_map_apply]
          refine (MeasureTheory.measure_mono (t := ∅) fun r7 hev => ?_).trans (by simp)
          simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
          obtain ⟨out2, hout2, hnot2⟩ := hev
          have hfull : (alg8Stage2 p prm).verifier.outputOn mid
              (Spec.Transcript.append
                [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
                (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) (P_B, s, ()) r7.1) = some out2 :=
            hout2
          have hm1 : mid = ((P_A, mid.1.2), ()) := by
            ext <;> simp [hpA]
          rw [hm1] at hfull
          obtain ⟨rfl, _⟩ := alg8Stage2_output_sound p prm P_A mid.1.2 P_B s r7.1 out2 hfull
          apply hnot2
          refine Or.inr (Or.inl fun h2P => ?_)
          exact alg8_relu_commit_of_range p hp2 hr prm P_A mid.1.2 P_B A_int hPA hA_sym
            y hPY hy_range hsq h2P
        · push Not at hsq
          have hsz := relu_sq_eq_random_sound a₀ y₀ hsq
          let badS : Set (Fin (ℓn + ℓk) → ZMod p) :=
            {s | MvPolynomial.eval s (reluEqPoly a₀ y₀) = 0}
          refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le _ _ badSᶜ _
              ((ℓn + ℓk : ℕ) * ((3 : ℝ≥0∞) / p)) fun s _ hnot_bad => ?_) ?_
          · refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun k_rest => ?_)
              le_rfl
            have hs_ne : MvPolynomial.eval s (reluEqPoly a₀ y₀) ≠ 0 := by
              simpa only [badS, Set.mem_compl_iff, Set.mem_ofPred_eq] using hnot_bad
            have hPA_vec : P_A =
                vectorCommit prm.toReLU.gA (a₀ ∘ (matrixBoolEquiv ℓn ℓk).symm) := by
              rw [matrixVecFunc_comp_symm]; exact hPA
            have hPY_vec : mid.1.2 =
                vectorCommit prm.toReLU.gY (y₀ ∘ (matrixBoolEquiv ℓn ℓk).symm) := by
              rw [matrixVecFunc_comp_symm, matrixFlatFun_ofFlat]; exact hPY
            have halg7 := reluDualSumcheck_sound (matrixBoolEquiv ℓn ℓk) prm.toReLU
              ⟨P_A, mid.1.2, s⟩ a₀ y₀ hPA_vec hPY_vec hs_ne (pure k_rest)
            rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind,
              plainLaw_pure, _root_.PMF.pure_bind] at halg7
            rw [PMF.toOuterMeasure_map_apply]
            refine le_trans (MeasureTheory.measure_mono ?_)
              (by simpa only [ZMod.card] using halg7)
            intro r7 hr7
            simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hr7 ⊢
            obtain ⟨out2, hout2, hnot2⟩ := hr7
            have hfull : (alg8Stage2 p prm).verifier.outputOn mid
                (Spec.Transcript.append
                  [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
                  (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) (P_B, s, ()) r7.1) = some out2 :=
              hout2
            have hm1 : mid = ((P_A, mid.1.2), ()) := by
              ext <;> simp [hpA]
            rw [hm1] at hfull
            obtain ⟨rfl, halg7_out⟩ :=
              alg8Stage2_output_sound p prm P_A mid.1.2 P_B s r7.1 out2 hfull
            refine ⟨Option.isSome_iff_exists.mpr ⟨_, halg7_out⟩, fun hch7 => hnot2 ?_⟩
            refine Or.inr (Or.inr ?_)
            change Alg8LayerCryptoCheats p prm P_A A_int
              (Spec.Transcript.append (s1 ++ s2) []
                (Spec.Transcript.append s1 s2 τ₁
                  (Spec.Transcript.append
                    [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
                    (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) (P_B, s, ()) r7.1)) ())
            rw [alg8LayerCryptoCheats_append_iff]
            refine ⟨⟨y, ?_⟩, fun y' hy' => ?_⟩
            · rw [hsp1]; exact hPY
            · rw [hsp1] at hy'
              have hy_eq : y' = y := hbind.1 (hy'.symm.trans hPY)
              subst hy_eq
              dsimp only [Execution.transcript] at hch7
              rw [hsp1]
              exact Or.inr hch7
          · rw [compl_compl]
            refine add_le_add ?_ le_rfl
            have hset : badS =
                {s : Fin (ℓn + ℓk) → ZMod p |
                  ∑ x : Fin (ℓn + ℓk) → Bool,
                    MvPolynomial.eval (Sum.elim s (Cslib.BitString.bitPoint x))
                        (idMatrixMLE (ℓn + ℓk)) *
                      (MvPolynomial.eval (Cslib.BitString.bitPoint x) (mle a₀) ^ 2 -
                        MvPolynomial.eval (Cslib.BitString.bitPoint x) (mle y₀) ^ 2) = 0} := by
              ext s
              simp only [badS, Set.mem_ofPred_eq, eval_reluEqPoly]
            rw [hset]
            simpa only [ZMod.card] using hsz
      · refine le_trans ?_ (zero_le : (0 : ℝ≥0∞) ≤ ε₂)
        rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
        refine (MeasureTheory.measure_mono (t := ∅) fun r₂ hev => ?_).trans (by simp)
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
        rcases r₂ with ⟨⟨P_B, s, τ_alg7⟩, _res₂⟩
        obtain ⟨mid2, _, hnot2⟩ := hev
        apply hnot2
        refine Or.inr (Or.inr ?_)
        change Alg8LayerCryptoCheats p prm P_A A_int
          (Spec.Transcript.append (s1 ++ s2) []
            (Spec.Transcript.append s1 s2 τ₁
              (Spec.Transcript.append
                [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
                (reluSumcheckSpec (ℓn + ℓk) (ZMod p) G) (P_B, s, ()) τ_alg7)) ())
        rw [alg8LayerCryptoCheats_append_iff]
        rcases hch1 with ⟨hsp, hfor⟩
        refine ⟨?_, fun y hy => ?_⟩
        · rw [hsp1]; exact hsp
        · rw [hsp1] at hy; rw [hsp1]; exact Or.inl (hfor y hy)
  · intro τ₁₂ mid hvo₁₂ hgood₁₂ P_strat3
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.measure_mono (t := ∅) fun r3 hev => ?_).trans (by simp)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
    obtain ⟨⟨out, hout, hne⟩, hspan, hnocheat⟩ := hev
    rw [Verifier.outputOn_pureCheckReduction] at hout
    split_ifs at hout with hdec
    rw [Option.some.injEq] at hout
    subst hout
    have hdec' : (2 : ZMod p) • mid.1.pB = mid.1.pA + mid.1.pY := by
      classical
      exact of_decide_eq_true hdec
    rcases hgood₁₂ with hnotSpan | hhon | hch
    · exact hnotSpan hspan
    · exact hne (hhon hdec')
    · exact hnocheat hch

/-- **Non-compressing perfectly-binding idealization of full `algorithm8Reduction`**: under
`prm.NonCompressingInjective p`, any prover strategy whose commitments satisfy
`Alg8LayerInGSpan p prm r.transcript.2` convinces the verifier to accept
`out.pB ≠ matrixCommit prm.g (matrixIntCast p (matrixReLU A_int))` without triggering
`Alg8LayerCryptoCheats` with probability at most the range-proof + Schwartz–Zippel + Algorithm 7
union bound. -/
theorem algorithm8Reduction_sound_noncompressing_idealization {ℓn ℓk r : ℕ} (p : ℕ)
    [hp : Fact p.Prime] (hp2 : 2 < p) (hr : 2 ^ r - 1 ≤ (p - 1) / 2)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (hbind : prm.NonCompressingInjective p)
    (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (hA_sym : ∀ i j, A_int i j ∈ symmetricResidueSet p)
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (algorithm8Spec ℓn ℓk r p G) α)) :
    (World.plain.eval ((algorithm8Reduction p prm).verifier.execute () P_strat)).toOuterMeasure
        {r | r.transcript.1 = matrixCommit prm.g (matrixIntCast p A_int) ∧
          (∃ out, r.output = some out ∧
            out.pB ≠ matrixCommit prm.g (matrixIntCast p (matrixReLU A_int))) ∧
          Alg8LayerInGSpan p prm r.transcript.2 ∧
          ¬ Alg8LayerCryptoCheats p prm (matrixCommit prm.g (matrixIntCast p A_int))
            A_int r.transcript.2} ≤
      ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * r)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        (((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + (ℓn + ℓk : ℕ) * ((3 : ℝ≥0∞) / p)) := by
  let V₀ := (alg8InitSend p prm).verifier
  let V₁ := (alg8LayerReduction p prm).verifier
  let P_A := matrixCommit prm.g (matrixIntCast p A_int)
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  change (plainLaw (P_strat >>= runStrategy _ (V₀.append V₁).samplers)).toOuterMeasure _ ≤ _
  rw [Verifier.plainLaw_run_append V₀ V₁]
  dsimp only [V₀]
  rw [alg8InitSend_plainLaw]
  simp only [_root_.PMF.bind_bind, _root_.PMF.pure_bind]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st0 => ?_
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (P_A', k0) => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hA' : P_A' = P_A
  · subst hA'
    have hsnd := alg8LayerReduction_sound_noncompressing_idealization p hp2 hr prm hbind
      P_A A_int rfl hA_sym (pure k0)
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind, plainLaw_pure,
      _root_.PMF.pure_bind] at hsnd
    refine le_trans (MeasureTheory.measure_mono fun r_exec hev => ?_) hsnd
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.output, Execution.transcript]
      at hev ⊢
    obtain ⟨_, ⟨out, hout, hne⟩, hspan, hnocheat⟩ := hev
    have htr : Spec.Transcript.append [.prover G (OracleInterface.full G)]
        (alg8LayerSpec ℓn ℓk r p G) (P_A, ()) r_exec.1 = (P_A, r_exec.1) := rfl
    change (algorithm8Reduction p prm).verifier.outputOn ()
      (Spec.Transcript.append [.prover G (OracleInterface.full G)]
        (alg8LayerSpec ℓn ℓk r p G) (P_A, ()) r_exec.1) = some out at hout
    rw [htr, algorithm8Reduction_outputOn_cons p prm P_A] at hout
    change Alg8LayerInGSpan p prm r_exec.1 at hspan
    change ¬ Alg8LayerCryptoCheats p prm P_A A_int r_exec.1 at hnocheat
    exact ⟨⟨out, hout, hne⟩, hspan, hnocheat⟩
  · refine (MeasureTheory.measure_mono (t := ∅) fun r_exec hev => ?_).trans (by simp)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.transcript] at hev
    exact hA' hev.1

/-! ### FixedPointNetwork Non-Compressing Perfectly-Binding Idealization -/

/-- Layer-by-layer non-compressing injectivity condition for `NetworkParams` over `ZMod p`.
Unsatisfiable in every prime-order cyclic group; see `networkLayerReduction_sound` and
`networkReduction_sound` in `NetworkProtocol.lean` for computable special-soundness extraction. -/
@[expose] def NetworkParams.NonCompressingInjective {t s r batch : ℕ} (p : ℕ) :
    ∀ {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
      {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G},
      NetworkParams t s r batch net g_in g_out → Prop
  | _, _, _, _, _, _, _, _, .nil _ => True
  | _, _, _, _, _, _, _, _, .consMatMul prm restPrms =>
      prm.NonCompressingInjective p ∧ restPrms.NonCompressingInjective p
  | _, _, _, _, _, _, _, _, .consReLU prm restPrms =>
      prm.NonCompressingInjective p ∧ restPrms.NonCompressingInjective p

/-- Layer-by-layer generator-span condition for `networkLayerReduction prms`: every layer's
transcript satisfies `Alg1LayerInGSpan` / `Alg8LayerInGSpan`. -/
@[expose] def NetworkLayerInGSpan {t s r batch : ℕ} (p : ℕ) :
    ∀ {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
      {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G},
      NetworkParams t s r batch net g_in g_out →
      Spec.Transcript (networkLayerSpec t s p r batch net (G := G)) → Prop
  | _, _, _, _, _, _, _, _, .nil _, _ => True
  | d_in, _, G, _, _, _, _, _, .consMatMul (d_mid := d_mid) prm restPrms, τ =>
      let sLayer := alg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t p G
      let sp := Spec.Transcript.split sLayer (networkLayerSpec t s p r batch _ (G := G)) τ
      Alg1LayerInGSpan p prm sp.1 ∧ NetworkLayerInGSpan p restPrms sp.2
  | d_in, _, G, _, _, _, _, _, .consReLU prm restPrms, τ =>
      let sLayer := alg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G
      let sp := Spec.Transcript.split sLayer (networkLayerSpec t s p r batch _ (G := G)) τ
      Alg8LayerInGSpan p prm sp.1 ∧ NetworkLayerInGSpan p restPrms sp.2

theorem networkLayerInGSpan_consMatMul_iff {t s r batch : ℕ} (p : ℕ)
    {d_in d_mid d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {W : Matrix (Fin d_mid) (Fin d_in) ℤ} {rest : FixedPointNetwork t s batch d_mid d_out}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prm : Alg1Params (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t G)
    (restPrms : NetworkParams t s r batch rest prm.gC g_out)
    (τ₁ : Spec.Transcript (alg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in)
      (Nat.clog 2 batch) s t p G))
    (τ₂ : Spec.Transcript (networkLayerSpec t s p r batch rest (G := G))) :
    NetworkLayerInGSpan p (.consMatMul (W := W) prm restPrms)
      (Spec.Transcript.append _ _ τ₁ τ₂) ↔
      Alg1LayerInGSpan p prm τ₁ ∧ NetworkLayerInGSpan p restPrms τ₂ := by
  simp only [NetworkLayerInGSpan, Spec.Transcript.split_append]

theorem networkLayerInGSpan_consReLU_iff {t s r batch : ℕ} (p : ℕ)
    {d_in d_out : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {rest : FixedPointNetwork t s batch d_in d_out}
    {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G}
    (prm : Alg8Params (Nat.clog 2 d_in) (Nat.clog 2 batch) r G)
    (restPrms : NetworkParams t s r batch rest prm.g g_out)
    (τ₁ : Spec.Transcript (alg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G))
    (τ₂ : Spec.Transcript (networkLayerSpec t s p r batch rest (G := G))) :
    NetworkLayerInGSpan p (.consReLU prm restPrms)
      (Spec.Transcript.append _ _ τ₁ τ₂) ↔
      Alg8LayerInGSpan p prm τ₁ ∧ NetworkLayerInGSpan p restPrms τ₂ := by
  simp only [NetworkLayerInGSpan, Spec.Transcript.split_append]

private theorem matMulStep_noncompressing_bound {d_in d_mid s t batch : ℕ} (p : ℕ)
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
        (alg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t p G) β)) :
    let X_next := matrixRoundOp s (W * X_in)
    let P_next_hon := matrixCommit prm.gC (matrixIntCast p (padMatrix X_next))
    let P_W := matrixCommit prm.gA (matrixIntCast p (padMatrix W))
    let ℓn := Nat.clog 2 d_mid
    let ℓm := Nat.clog 2 d_in
    let ℓk := Nat.clog 2 batch
    (World.plain.eval ((matMulStepReduction p W prm).verifier.execute P_in Q)).toOuterMeasure
        {r₁ | ∃ P_mid, r₁.output = some P_mid ∧ ¬ (¬ Alg1LayerInGSpan p prm r₁.transcript ∨
          P_mid = P_next_hon ∨
          Alg1LayerCryptoCheats p prm P_W P_in ⟨padMatrix W, padMatrix X_in⟩ r₁.transcript)} ≤
      ((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + ℓm * ((2 : ℝ≥0∞) / p) +
        ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * s)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * (t + 2))) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) := by
  intro X_next P_next_hon P_W ℓn ℓm ℓk
  have hrel1 : alg1LayerInRel p prm (P_W, P_in) ⟨padMatrix W, padMatrix X_in⟩ := by
    refine ⟨rfl, hP_in, ?_⟩
    rw [← padMatrix_mul]
    exact isFixedPoint_padMatrix hfp
  have hsnd1 := alg1LayerReduction_sound_noncompressing_idealization p hp2 hs hbits prm hbind
    P_W P_in ⟨padMatrix W, padMatrix X_in⟩ hrel1 Q
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hsnd1 ⊢
  have hsam : (matMulStepReduction p W prm).verifier.samplers =
      (alg1LayerReduction p prm).verifier.samplers := rfl
  rw [hsam]
  refine le_trans (MeasureTheory.measure_mono fun r₁ hr₁ => ?_) hsnd1
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.output, Execution.transcript]
    at hr₁ ⊢
  obtain ⟨P_mid, hmid, hnot⟩ := hr₁
  have hspan1 : Alg1LayerInGSpan p prm r₁.1 := by_contra fun hn => hnot (Or.inl hn)
  have hmap : ((alg1LayerReduction p prm).verifier.outputOn (P_W, P_in) r₁.1).map
      (fun out => out.pC') = some P_mid := by
    rw [← matMulStepReduction_outputOn]; exact hmid
  obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.mp hmap
  refine ⟨⟨out, hout, Or.inr ?_⟩, hspan1, fun hch => hnot (Or.inr (Or.inr hch))⟩
  have heq_hon :
      matrixCommit prm.gC (matrixIntCast p (matrixRoundOp s (padMatrix W * padMatrix X_in))) =
        P_next_hon := by
    dsimp only [P_next_hon, X_next]
    rw [padMatrix_roundOp hs, padMatrix_mul]
  rw [heq_hon]
  exact fun h => hnot (Or.inr (Or.inl h))

private theorem reluStep_noncompressing_bound {d_in r batch : ℕ} (p : ℕ)
    [hp : Fact p.Prime] (hp2 : 2 < p) (hr : 2 ^ r - 1 ≤ (p - 1) / 2)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params (Nat.clog 2 d_in) (Nat.clog 2 batch) r G)
    (hbind : prm.NonCompressingInjective p)
    (P_in : G) (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
    (hP_in : P_in = matrixCommit prm.g (matrixIntCast p (padMatrix X_in)))
    (hsym : ∀ i j, X_in i j ∈ symmetricResidueSet p)
    {β : Type} (Q : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (alg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G) β)) :
    let X_next := matrixReLU X_in
    let P_next_hon := matrixCommit prm.g (matrixIntCast p (padMatrix X_next))
    let ℓn := Nat.clog 2 d_in
    let ℓk := Nat.clog 2 batch
    (World.plain.eval ((reluStepReduction p prm).verifier.execute P_in Q)).toOuterMeasure
        {r₁ | ∃ P_mid, r₁.output = some P_mid ∧ ¬ (¬ Alg8LayerInGSpan p prm r₁.transcript ∨
          P_mid = P_next_hon ∨ Alg8LayerCryptoCheats p prm P_in (padMatrix X_in) r₁.transcript)} ≤
      ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * r)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        (((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + (ℓn + ℓk : ℕ) * ((3 : ℝ≥0∞) / p)) := by
  intro X_next P_next_hon ℓn ℓk
  have hsnd1 := alg8LayerReduction_sound_noncompressing_idealization p hp2 hr prm hbind
    P_in (padMatrix X_in) hP_in (padMatrix_mem_symmetricResidueSet hsym) Q
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hsnd1 ⊢
  have hsam : (reluStepReduction p prm).verifier.samplers =
      (alg8LayerReduction p prm).verifier.samplers := rfl
  rw [hsam]
  refine le_trans (MeasureTheory.measure_mono fun r₁ hr₁ => ?_) hsnd1
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.output, Execution.transcript]
    at hr₁ ⊢
  obtain ⟨P_mid, hmid, hnot⟩ := hr₁
  have hspan1 : Alg8LayerInGSpan p prm r₁.1 := by_contra fun hn => hnot (Or.inl hn)
  have hmap : ((alg8LayerReduction p prm).verifier.outputOn P_in r₁.1).map
      (fun out => out.pB) = some P_mid := by
    rw [← reluStepReduction_outputOn]; exact hmid
  obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.mp hmap
  have heq_hon :
      matrixCommit prm.g (matrixIntCast p (matrixReLU (padMatrix X_in))) = P_next_hon := by
    dsimp only [P_next_hon, X_next]
    rw [padMatrix_relu]
  exact ⟨⟨out, hout, fun h => hnot (Or.inr (Or.inl (h.trans heq_hon)))⟩,
    hspan1, fun hch => hnot (Or.inr (Or.inr hch))⟩

/-- **Non-compressing perfectly-binding idealization of `networkLayerReduction`**: under
`prms.NonCompressingInjective p`, any prover strategy whose commitments satisfy
`NetworkLayerInGSpan p prms r.transcript` convinces the verifier to accept
`P_out ≠ matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork net X_in)))` without
triggering `NetworkCryptoCheats` with probability at most `networkErrorBound p prms`. -/
theorem networkLayerReduction_sound_noncompressing_idealization {t s r batch : ℕ} (p : ℕ)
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
          (networkLayerSpec t s p r batch net (G := G)) α)),
        (World.plain.eval ((networkLayerReduction (p := p) prms).verifier.execute P_in
            P_strat)).toOuterMeasure
            {r | (∃ P_out, r.output = some P_out ∧
                P_out ≠ matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork net X_in)))) ∧
              NetworkLayerInGSpan p prms r.transcript ∧
              ¬ NetworkCryptoCheats p prms X_in r.transcript} ≤
          networkErrorBound p prms := by
  intro d_in d_out G _ _ net g_in g_out prms
  induction prms with
  | @nil d g =>
    intro _ P_in X_in hP_in _ α P_strat
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.measure_mono (t := ∅) fun r hev => ?_).trans (by simp)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
    obtain ⟨⟨P_out, hout, hne⟩, _⟩ := hev
    have hchk : (pureCheckReduction (S₁ := G) (W₁ := Matrix (Fin d) (Fin batch) ℤ)
        (S₂ := G) (W₂ := Matrix (Fin d) (Fin batch) ℤ) id id (fun _ => true)).verifier.outputOn
        P_in r.1 = some P_out := hout
    rw [Verifier.outputOn_pureCheckReduction] at hchk
    simp only [ite_true, Option.some.injEq] at hchk
    apply hne
    rw [← hchk, hP_in]
    rfl
  | @consMatMul d_in d_mid d_out W rest g_out prm restPrms ih =>
    intro hbind P_in X_in hP_in hvalid α P_strat
    obtain ⟨hfp, hrest⟩ := hvalid
    let X_next := matrixRoundOp s (W * X_in)
    let P_next_hon := matrixCommit prm.gC (matrixIntCast p (padMatrix X_next))
    let P_out_hon := matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork rest X_next)))
    let P_W := matrixCommit prm.gA (matrixIntCast p (padMatrix W))
    let V₁ := (matMulStepReduction p W prm).verifier
    let V₂ := (networkLayerReduction (p := p) restPrms).verifier
    let s1 := alg1LayerSpec (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t p G
    let s2 := networkLayerSpec t s p r batch rest (G := G)
    let good₁ : Spec.Transcript s1 → G → Prop := fun τ₁ P_mid =>
      ¬ Alg1LayerInGSpan p prm τ₁ ∨ P_mid = P_next_hon ∨
      Alg1LayerCryptoCheats p prm P_W P_in ⟨padMatrix W, padMatrix X_in⟩ τ₁
    have hV : (networkLayerReduction (p := p) (.consMatMul (W := W) prm restPrms)).verifier =
        V₁.append V₂ := rfl
    rw [hV, evalNetwork_consMatMul, networkErrorBound_consMatMul]
    refine Verifier.execute_append_union_le V₁ V₂ P_in P_strat good₁
      (fun r => (∃ P_out, r.output = some P_out ∧ P_out ≠ P_out_hon) ∧
        NetworkLayerInGSpan p (.consMatMul (W := W) prm restPrms) r.transcript ∧
        ¬ NetworkCryptoCheats p (.consMatMul (W := W) prm restPrms) X_in r.transcript)
      (fun _ _ _ ⟨⟨_, hout, _⟩, _⟩ => by simp at hout)
      (ε₂ := networkErrorBound p restPrms)
      (matMulStep_noncompressing_bound p hp2 hs hbits W prm hbind.1 P_in X_in hP_in hfp _)
      ?_
    intro τ₁ P_mid hvo₁ hgood₁ P_strat2
    rcases hgood₁ with hnotSpan | rfl | hch₁
    · refine le_trans ?_ (zero_le : (0 : ℝ≥0∞) ≤ networkErrorBound p restPrms)
      rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono (t := ∅) fun r₂ hev => ?_).trans (by simp)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
      have hspan := hev.2.1
      rw [networkLayerInGSpan_consMatMul_iff] at hspan
      exact hnotSpan hspan.1
    · have hmap : ((alg1LayerReduction p prm).verifier.outputOn (P_W, P_in) τ₁).map
          (fun out => out.pC') = some P_next_hon := by
        dsimp only [V₁] at hvo₁
        rw [← matMulStepReduction_outputOn]; exact hvo₁
      obtain ⟨out, hout, hpc'⟩ := Option.map_eq_some_iff.mp hmap
      have hout_eq : alg1LayerOutCommit p τ₁ = P_next_hon :=
        (alg1LayerReduction_outputOn_pC' p prm (P_W, P_in) τ₁ out hout).symm.trans hpc'
      refine (ih hbind.2 P_next_hon X_next rfl hrest (pure P_strat2)).trans'
        (MeasureTheory.measure_mono fun r₂ hev => ?_)
      obtain ⟨hmain, hspan, hnocheat⟩ := hev
      rw [networkLayerInGSpan_consMatMul_iff] at hspan
      refine ⟨hmain, hspan.2, fun hch => hnocheat ?_⟩
      rw [networkCryptoCheats_consMatMul_iff]
      exact Or.inr ⟨hout_eq, hch⟩
    · refine le_trans ?_ (zero_le : (0 : ℝ≥0∞) ≤ networkErrorBound p restPrms)
      rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono (t := ∅) fun r₂ hev => ?_).trans (by simp)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
      apply hev.2.2
      rw [networkCryptoCheats_consMatMul_iff]
      dsimp only [P_W] at hch₁
      rw [← hP_in]
      exact Or.inl hch₁
  | @consReLU d_in d_out rest g_out prm restPrms ih =>
    intro hbind P_in X_in hP_in hvalid α P_strat
    obtain ⟨hsym, _, hrest⟩ := hvalid
    let X_next := matrixReLU X_in
    let P_next_hon := matrixCommit prm.g (matrixIntCast p (padMatrix X_next))
    let P_out_hon := matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork rest X_next)))
    let V₁ := (reluStepReduction p prm).verifier
    let V₂ := (networkLayerReduction (p := p) restPrms).verifier
    let s1 := alg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G
    let s2 := networkLayerSpec t s p r batch rest (G := G)
    let good₁ : Spec.Transcript s1 → G → Prop := fun τ₁ P_mid =>
      ¬ Alg8LayerInGSpan p prm τ₁ ∨ P_mid = P_next_hon ∨
      Alg8LayerCryptoCheats p prm P_in (padMatrix X_in) τ₁
    have hV : (networkLayerReduction (p := p) (.consReLU prm restPrms)).verifier =
        V₁.append V₂ := rfl
    rw [hV, evalNetwork_consReLU, networkErrorBound_consReLU]
    refine Verifier.execute_append_union_le V₁ V₂ P_in P_strat good₁
      (fun r => (∃ P_out, r.output = some P_out ∧ P_out ≠ P_out_hon) ∧
        NetworkLayerInGSpan p (.consReLU prm restPrms) r.transcript ∧
        ¬ NetworkCryptoCheats p (.consReLU prm restPrms) X_in r.transcript)
      (fun _ _ _ ⟨⟨_, hout, _⟩, _⟩ => by simp at hout)
      (ε₂ := networkErrorBound p restPrms)
      (reluStep_noncompressing_bound p hp2 hr prm hbind.1 P_in X_in hP_in hsym _)
      ?_
    intro τ₁ P_mid hvo₁ hgood₁ P_strat2
    rcases hgood₁ with hnotSpan | rfl | hch₁
    · refine le_trans ?_ (zero_le : (0 : ℝ≥0∞) ≤ networkErrorBound p restPrms)
      rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono (t := ∅) fun r₂ hev => ?_).trans (by simp)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
      have hspan := hev.2.1
      rw [networkLayerInGSpan_consReLU_iff] at hspan
      exact hnotSpan hspan.1
    · have hmap : ((alg8LayerReduction p prm).verifier.outputOn P_in τ₁).map
          (fun out => out.pB) = some P_next_hon := by
        dsimp only [V₁] at hvo₁
        rw [← reluStepReduction_outputOn]; exact hvo₁
      obtain ⟨out, hout, hpb⟩ := Option.map_eq_some_iff.mp hmap
      have hout_eq : alg8LayerOutCommit p τ₁ = P_next_hon :=
        (alg8LayerReduction_outputOn_pB p prm P_in τ₁ out hout).symm.trans hpb
      refine (ih hbind.2 P_next_hon X_next rfl hrest (pure P_strat2)).trans'
        (MeasureTheory.measure_mono fun r₂ hev => ?_)
      obtain ⟨hmain, hspan, hnocheat⟩ := hev
      rw [networkLayerInGSpan_consReLU_iff] at hspan
      refine ⟨hmain, hspan.2, fun hch => hnocheat ?_⟩
      rw [networkCryptoCheats_consReLU_iff]
      exact Or.inr ⟨hout_eq, hch⟩
    · refine le_trans ?_ (zero_le : (0 : ℝ≥0∞) ≤ networkErrorBound p restPrms)
      rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono (t := ∅) fun r₂ hev => ?_).trans (by simp)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
      apply hev.2.2
      rw [networkCryptoCheats_consReLU_iff]
      rw [← hP_in]
      exact Or.inl hch₁

/-- **Non-compressing perfectly-binding idealization of full `networkReduction`**: under
`prms.NonCompressingInjective p`, any prover strategy whose commitments satisfy
`NetworkLayerInGSpan p prms r.transcript.2` convinces the verifier to accept
`P_out ≠ matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork net X_in)))` without
triggering `NetworkCryptoCheats` with probability at most `networkErrorBound p prms`. -/
theorem networkReduction_sound_noncompressing_idealization {t s r batch : ℕ} (p : ℕ)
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
        (networkSpec t s p r batch net (G := G)) α)) :
    (World.plain.eval ((networkReduction (p := p) prms).verifier.execute () P_strat)).toOuterMeasure
        {r | ∃ P_in, r.transcript.1 = P_in ∧
          P_in = matrixCommit g_in (matrixIntCast p (padMatrix X_in)) ∧
          (∃ P_out, r.output = some P_out ∧
            P_out ≠ matrixCommit g_out (matrixIntCast p (padMatrix (evalNetwork net X_in)))) ∧
          NetworkLayerInGSpan p prms r.transcript.2 ∧
          ¬ NetworkCryptoCheats p prms X_in r.transcript.2} ≤
      networkErrorBound p prms := by
  let V₀ := (networkInitSend p g_in).verifier
  let V₁ := (networkLayerReduction (p := p) prms).verifier
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  change (plainLaw (P_strat >>= runStrategy _ (V₀.append V₁).samplers)).toOuterMeasure _ ≤ _
  rw [Verifier.plainLaw_run_append V₀ V₁]
  dsimp only [V₀]
  rw [networkInitSend_plainLaw]
  simp only [_root_.PMF.bind_bind, _root_.PMF.pure_bind]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st0 => ?_
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (P_in, kIn) => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hPin : P_in = matrixCommit g_in (matrixIntCast p (padMatrix X_in))
  · have hsnd := networkLayerReduction_sound_noncompressing_idealization p hp2 hs hbits hr prms
      hbind P_in X_in hPin hvalid (pure kIn)
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind, plainLaw_pure,
      _root_.PMF.pure_bind] at hsnd
    refine le_trans (MeasureTheory.measure_mono fun r_exec hev => ?_) hsnd
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev ⊢
    obtain ⟨P_in', htr, _, ⟨P_out, hout, hne⟩, hspan, hnocheat⟩ := hev
    have hpeq : P_in' = P_in := htr.symm
    subst hpeq
    dsimp only [Execution.output, Execution.transcript] at hout hspan hnocheat
    have htr : Spec.Transcript.append [.prover G (OracleInterface.full G)]
        (networkLayerSpec t s p r batch net (G := G)) (P_in', ()) r_exec.1 =
        (P_in', r_exec.1) := rfl
    rw [htr, networkReduction_outputOn_cons (p := p) prms P_in'] at hout
    change NetworkLayerInGSpan p prms r_exec.1 at hspan
    change ¬ NetworkCryptoCheats p prms X_in r_exec.1 at hnocheat
    exact ⟨⟨P_out, hout, hne⟩, hspan, hnocheat⟩
  · refine (MeasureTheory.measure_mono (t := ∅) fun r_exec hev => ?_).trans (by simp)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
    obtain ⟨P_in', htr, h1, _⟩ := hev
    have hpeq : P_in' = P_in := htr.symm
    subst hpeq
    exact hPin h1

/-! ### Non-Compressing Vector-Space Idealization Witness (`Fin 128 → ZMod 65537`) -/

private def idealWitnessVecG (k : ℕ) (hk : k ≤ 64) : Fin k → (Fin 128 → ZMod 65537) :=
  fun i => Pi.single ⟨i.val, by omega⟩ (1 : ZMod 65537)

private def idealWitnessVecH (k : ℕ) (hk : k ≤ 64) : Fin k → (Fin 128 → ZMod 65537) :=
  fun i => Pi.single ⟨64 + i.val, by omega⟩ (1 : ZMod 65537)

private lemma idealWitnessVecG_inj {k : ℕ} (hk : k ≤ 64) :
    Function.Injective (vectorCommit (F := ZMod 65537) (idealWitnessVecG k hk)) := by
  intro a b hab
  ext i
  have h1 := congrFun hab ⟨i.val, by omega⟩
  have ha : ∀ f : Fin k → ZMod 65537,
      (∑ j : Fin k, f j • idealWitnessVecG k hk j) ⟨i.val, by omega⟩ = f i := fun f => by
    simp only [idealWitnessVecG, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Fin.ext_iff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      split_ifs with h
      · exact absurd (Fin.ext (by omega)) hj
      · simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [vectorCommit_def, vectorCommit_def, ha, ha] at h1
  exact h1

private lemma idealWitnessVecGH_inj {k : ℕ} (hk : k ≤ 64) :
    Function.Injective (Function.uncurry
      (pedersenVecCommit (F := ZMod 65537) (idealWitnessVecG k hk) (idealWitnessVecH k hk))) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
  ext i
  · have h1 := congrFun hab ⟨i.val, by omega⟩
    have hzero : ∀ (f : Fin k → ZMod 65537),
        (∑ j : Fin k, f j • idealWitnessVecH k hk j) ⟨i.val, by omega⟩ = 0 := fun f => by
      simp only [idealWitnessVecH, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Fin.ext_iff]
      exact Finset.sum_eq_zero fun j _ => by split_ifs with h <;> [omega; simp]
    simp only [Function.uncurry_def] at h1
    rw [pedersenVecCommit_def, vectorCommit_def, vectorCommit_def,
      pedersenVecCommit_def, vectorCommit_def, vectorCommit_def] at h1
    simp only [Pi.add_apply, hzero, add_zero] at h1
    have ha : ∀ f : Fin k → ZMod 65537,
        (∑ j : Fin k, f j • idealWitnessVecG k hk j) ⟨i.val, by omega⟩ = f i := fun f => by
      simp only [idealWitnessVecG, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Fin.ext_iff]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        split_ifs with h
        · exact absurd (Fin.ext (by omega)) hj
        · simp
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simpa only [ha] using h1
  · have h2 := congrFun hab ⟨64 + i.val, by omega⟩
    have hzero : ∀ (f : Fin k → ZMod 65537),
        (∑ j : Fin k, f j • idealWitnessVecG k hk j) ⟨64 + i.val, by omega⟩ = 0 := fun f => by
      simp only [idealWitnessVecG, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Fin.ext_iff]
      exact Finset.sum_eq_zero fun j _ => by split_ifs with h <;> [omega; simp]
    simp only [Function.uncurry_def] at h2
    rw [pedersenVecCommit_def, vectorCommit_def, vectorCommit_def,
      pedersenVecCommit_def, vectorCommit_def, vectorCommit_def] at h2
    simp only [Pi.add_apply, hzero, zero_add] at h2
    have hb : ∀ f : Fin k → ZMod 65537,
        (∑ j : Fin k, f j • idealWitnessVecH k hk j) ⟨64 + i.val, by omega⟩ = f i := fun f => by
      simp only [idealWitnessVecH, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Fin.ext_iff]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        split_ifs with h
        · exact absurd (Fin.ext (by omega)) hj
        · simp
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simpa only [hb] using h2

private def idealWitnessWeight : Matrix (Fin 2) (Fin 2) ℤ := !![150, -50; 25, -100]
private def idealWitnessInput : Matrix (Fin 2) (Fin 2) ℤ := !![20, -10; 30, 40]

/-- **Non-compressing vector-space idealization witness**: constructs plaintext-sized injective
embeddings over the 128-dimensional vector space `G = Fin 128 → ZMod 65537` satisfying
`prms.NonCompressingInjective 65537`, `HonestNetworkInRange`, `networkErrorBound 65537 prms < 1`,
and `networkReduction_sound_noncompressing_idealization`. Note: unlike the prime-order cyclic
witness in `NetworkProtocol.lean`, `Fin 128 → ZMod 65537` encodes vectors in plaintext size without
cryptographic compression. -/
theorem protocol_soundness_noncompressing_idealization_witness :
    ∃ (_ : Fact (Nat.Prime 65537))
      (W X_in : Matrix (Fin 2) (Fin 2) ℤ)
      (gIn gOut : Fin (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) → (Fin 128 → ZMod 65537))
      (prms : NetworkParams 6 8 14 2 (.consMatMul W (.consReLU .nil)) gIn gOut),
      prms.NonCompressingInjective 65537 ∧
      HonestNetworkInRange 6 8 65537 14 2 (.consMatMul W (.consReLU .nil)) X_in ∧
      networkErrorBound 65537 prms < 1 ∧
      ∀ {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
          (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
            (networkSpec 6 8 65537 14 2 (.consMatMul W (.consReLU .nil))
              (G := Fin 128 → ZMod 65537)) α)),
        (World.plain.eval ((networkReduction (p := 65537) prms).verifier.execute ()
            P_strat)).toOuterMeasure
            {r | ∃ P_in, r.transcript.1 = P_in ∧
              P_in = matrixCommit gIn (matrixIntCast 65537 (padMatrix X_in)) ∧
              (∃ P_out, r.output = some P_out ∧
                P_out ≠ matrixCommit gOut (matrixIntCast 65537 (padMatrix
                  (evalNetwork (t := 6) (s := 8) (.consMatMul W (.consReLU .nil)) X_in)))) ∧
              NetworkLayerInGSpan 65537 prms r.transcript.2 ∧
              ¬ NetworkCryptoCheats 65537 prms X_in r.transcript.2} ≤
          networkErrorBound 65537 prms := by
  have hp_nat : Nat.Prime 65537 := by norm_num
  have hfact : Fact (Nat.Prime 65537) := ⟨hp_nat⟩
  have h4 : 2 ^ (Nat.clog 2 2 + Nat.clog 2 2) ≤ 64 := by decide
  have h4' : 2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) ≤ 64 := by decide
  have hE : 2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 2 + Nat.clog 2 2) * 8) ≤ 64 := by decide
  have hC' : 2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 2 + Nat.clog 2 2) * (6 + 2)) ≤ 64 := by decide
  have hY : 2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 2 + Nat.clog 2 2) * 14) ≤ 64 := by decide
  let u0 : Fin 128 → ZMod 65537 := fun _ => 3
  let g4 := idealWitnessVecG _ h4
  let h4v := idealWitnessVecH _ h4
  let rpE : RangeProofParams (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) 8 (Fin 128 → ZMod 65537) :=
    ⟨idealWitnessVecG _ h4', idealWitnessVecH _ h4', idealWitnessVecG _ hE,
      idealWitnessVecH _ hE, u0⟩
  let rpC' : RangeProofParams (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) (6 + 2)
      (Fin 128 → ZMod 65537) :=
    ⟨idealWitnessVecG _ h4', idealWitnessVecH _ h4', idealWitnessVecG _ hC',
      idealWitnessVecH _ hC', u0⟩
  have hg_eq : rpC'.gM ∘ finToClog = g4 := rfl
  let prm1 : Alg1Params (Nat.clog 2 2) (Nat.clog 2 2) (Nat.clog 2 2) 8 6
      (Fin 128 → ZMod 65537) :=
    ⟨g4, h4v, g4, h4v, h4v, u0, rpE, rpC', hg_eq⟩
  let rpY : RangeProofParams (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) 14 (Fin 128 → ZMod 65537) :=
    ⟨idealWitnessVecG _ h4', idealWitnessVecH _ h4', idealWitnessVecG _ hY,
      idealWitnessVecH _ hY, u0⟩
  let prm8 : Alg8Params (Nat.clog 2 2) (Nat.clog 2 2) 14 (Fin 128 → ZMod 65537) :=
    ⟨h4v, h4v, u0, rpY⟩
  have hg8_eq : prm8.g = prm1.gC := rfl
  let prmsNil : NetworkParams 6 8 14 2
      (.nil : FixedPointNetwork 6 8 2 2 2) prm8.g prm8.g := NetworkParams.nil prm8.g
  let prmsReLU : NetworkParams 6 8 14 2
      (.consReLU (.nil : FixedPointNetwork 6 8 2 2 2)) prm1.gC prm8.g :=
    (rfl : prm8.g = prm1.gC) ▸ NetworkParams.consReLU prm8 prmsNil
  let prms : NetworkParams 6 8 14 2
      (.consMatMul idealWitnessWeight (.consReLU .nil)) prm1.gB prm8.g :=
    NetworkParams.consMatMul prm1 prmsReLU
  have hbind1 : prm1.NonCompressingInjective 65537 :=
    ⟨idealWitnessVecG_inj h4, idealWitnessVecGH_inj hE, idealWitnessVecGH_inj hC'⟩
  have hbind8 : prm8.NonCompressingInjective 65537 :=
    ⟨by rw [hg8_eq]; exact idealWitnessVecG_inj h4, idealWitnessVecGH_inj hY⟩
  have hbind : prms.NonCompressingInjective 65537 := ⟨hbind1, hbind8, trivial⟩
  have hmul_vals :
      (idealWitnessWeight * idealWitnessInput) 0 0 = 1500 ∧
      (idealWitnessWeight * idealWitnessInput) 0 1 = -3500 ∧
      (idealWitnessWeight * idealWitnessInput) 1 0 = -2500 ∧
      (idealWitnessWeight * idealWitnessInput) 1 1 = -4250 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [idealWitnessWeight, idealWitnessInput, Matrix.mul_apply, Fin.sum_univ_two]
  have hfp : ∀ i j, IsFixedPoint 6 8 ((idealWitnessWeight * idealWitnessInput) i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [isFixedPoint_iff, Fin.zero_eta, Fin.mk_one, hmul_vals] <;> norm_num
  have hvalid : HonestNetworkInRange 6 8 65537 14 2
      (.consMatMul idealWitnessWeight (.consReLU .nil)) idealWitnessInput := by
    refine ⟨hfp, ?_, ?_, trivial⟩
    · intro i j
      have hb := roundOp_bounds_of_isFixedPoint (by decide : 1 ≤ 8) (hfp i j)
      rw [matrixRoundOp_entry, mem_symmetricResidueSet_iff]; omega
    · intro i j
      have hb := roundOp_bounds_of_isFixedPoint (by decide : 1 ≤ 8) (hfp i j)
      rw [matrixRoundOp_entry, abs_lt]; constructor <;> omega
  have herr : networkErrorBound 65537 prms < 1 := by
    have hc2 : Nat.clog 2 2 = 1 := by decide
    have hc4_8 : Nat.clog 2 (2 ^ (1 + 1) * 8) = 5 := by decide
    have hc4_14 : Nat.clog 2 (2 ^ (1 + 1) * 14) = 6 := by decide
    have h1 : networkErrorBound 65537 prmsReLU =
        networkErrorBound 65537 (NetworkParams.consReLU prm8 prmsNil) := rfl
    rw [networkErrorBound_consMatMul, h1, networkErrorBound_consReLU, networkErrorBound_nil]
    simp only [hc2, hc4_8, hc4_14]
    rw [← ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top]
    repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    rw [ENNReal.toReal_mul]
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    norm_num
  refine ⟨hfact, idealWitnessWeight, idealWitnessInput, prm1.gB, prm8.g, prms,
    hbind, hvalid, herr, fun P_strat => ?_⟩
  exact networkReduction_sound_noncompressing_idealization 65537 (by decide) (by decide)
    (by decide) (by decide) prms hbind idealWitnessInput hvalid P_strat

end Papers.arxiv_2505_17623
