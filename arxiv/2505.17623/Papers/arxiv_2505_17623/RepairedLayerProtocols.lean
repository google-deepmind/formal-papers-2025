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

public import Papers.arxiv_2505_17623.PureIpaAndRepairedPrimitives
public import Papers.arxiv_2505_17623.NonCompressingNetworkIdealization
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repaired Interactive Layer Protocols (Algorithms 1 & 8, Unconditional Soundness)

Composes the pure-`g` generator-span proof primitive (`pureSpanCheckReduction` from
`PureIpaAndRepairedPrimitives.lean`) with Algorithms 1 and 8, eliminating all external
span-membership preconditions (`Alg1SpanWitness`, `Alg8SpanWitness`, `Alg1LayerInGSpan`,
`Alg8LayerInGSpan`) that are vulnerable to probability-1 zero-DLog forgeries in the verbatim
shared-generator protocols (see `ProtocolRefutations.lean`).

* **Repaired Algorithm 1 (`repairedAlg1LayerReduction`, `repairedAlgorithm1Reduction`)**: appends
  pure-`g` span checks on `out.pC` and `out.pC'` under `prm.gC`. Provides zero-error completeness,
  unconditional computable `Type`-level special soundness (`repairedAlg1LayerReduction_sound`,
  `repairedAlgorithm1Reduction_sound`), and unconditional non-compressing vector-space soundness.
* **Repaired Algorithm 8 (`repairedAlg8LayerReduction`, `repairedAlgorithm8Reduction`)**: appends a
  pure-`g` span check on `out.pY` under `prm.g`. Provides zero-error completeness, unconditional
  computable `Type`-level special soundness (`repairedAlg8LayerReduction_sound`,
  `repairedAlgorithm8Reduction_sound`), and unconditional non-compressing vector-space soundness.
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.BitString Cslib.Interactive Cslib.Probability Cslib.OracleSpec
open scoped ENNReal Cslib

/-! ### Generic Post-Execution Span-Check Soundness Combinators -/

private theorem append_tail_inGSpan_bound
    {s₁ s₂ : Spec} {S₁ W₁ S₂ W₂ : Type}
    (R₁ : Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty s₁ S₁ W₁ S₂ W₂)
    (R₂ : Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty s₂ S₂ W₂ S₂ W₂)
    (st₁ : S₁) (inGSpan : Spec.Transcript s₁ → Prop) (spanPred : S₂ → Prop)
    (badOut : S₂ → Prop) (nocheat : Spec.Transcript s₁ → Prop) (ε₁ ε₂ : ℝ≥0∞)
    (h₂_id : ∀ x₂ τ₂ x₃, R₂.verifier.outputOn x₂ τ₂ = some x₃ → x₃ = x₂)
    (hinSpan : ∀ τ₁ x₂, R₁.verifier.outputOn st₁ τ₁ = some x₂ →
      (inGSpan τ₁ ↔ spanPred x₂))
    (hbound₁ : ∀ {α : Type} (P₁ : Cslib.ProbOracleComp Cslib.OracleSpec.empty
        (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty) s₁ α)),
      (World.plain.eval (R₁.verifier.execute st₁ P₁)).toOuterMeasure
        {r | (∃ x₂, r.output = some x₂ ∧ badOut x₂) ∧ inGSpan r.transcript ∧
          nocheat r.transcript} ≤ ε₁)
    (hbound₂ : ∀ x₂, ¬ spanPred x₂ → ∀ {β : Type} (Q : Cslib.ProbOracleComp Cslib.OracleSpec.empty
        (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty) s₂ β)),
      (World.plain.eval (R₂.verifier.execute x₂ Q)).toOuterMeasure {r | r.output.isSome} ≤ ε₂)
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty) (s₁ ++ s₂) α)) :
    (World.plain.eval ((R₁.append R₂).verifier.execute st₁ P_strat)).toOuterMeasure
      {r | (∃ x₃, r.output = some x₃ ∧ badOut x₃) ∧
        nocheat (Spec.Transcript.split s₁ s₂ r.transcript).1} ≤ ε₁ + ε₂ := by
  let V₁ := R₁.verifier
  let V₂ := R₂.verifier
  have hV : (R₁.append R₂).verifier = V₁.append V₂ := rfl
  rw [hV, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  change (plainLaw (P_strat >>= runStrategy _ (V₁.append V₂).samplers)).toOuterMeasure _ ≤ _
  rw [Verifier.plainLaw_run_append V₁ V₂]
  let S : Set (Spec.Transcript s₁ ×
      ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty) s₂ α) :=
    {p | (∃ x₂, V₁.outputOn st₁ p.1 = some x₂ ∧ badOut x₂) ∧ inGSpan p.1 ∧ nocheat p.1}
  refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_le_add _ _ S _ ε₂ ?_) ?_
  · rintro ⟨τ₁, k2⟩ _ hnS
    cases h1 : V₁.outputOn st₁ τ₁ with
    | none =>
      rw [PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono (t := ∅) fun r₂ hr₂ => ?_).trans (by simp)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.output] at hr₂
      obtain ⟨⟨x₃, hx₃, _⟩, _⟩ := hr₂
      rw [outputOn_append, Spec.Transcript.split_append, h1] at hx₃
      cases hx₃
    | some x₂ =>
      by_cases hbad : badOut x₂ ∧ nocheat τ₁
      · have hnspan1 : ¬ inGSpan τ₁ := fun hs => hnS ⟨⟨x₂, h1, hbad.1⟩, hs, hbad.2⟩
        have hnspan2 : ¬ spanPred x₂ := fun hs => hnspan1 ((hinSpan τ₁ x₂ h1).mpr hs)
        have hb2 := hbound₂ x₂ hnspan2 (pure k2)
        rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind, plainLaw_pure,
          _root_.PMF.pure_bind] at hb2
        refine le_trans ?_ hb2
        rw [PMF.toOuterMeasure_map_apply]
        refine MeasureTheory.measure_mono fun r₂ hr₂ => ?_
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.output] at hr₂ ⊢
        obtain ⟨⟨x₃, hx₃, _⟩, _⟩ := hr₂
        rw [outputOn_append, Spec.Transcript.split_append, h1] at hx₃
        change (Option.bind (some x₂) fun x => V₂.outputOn x r₂.1) = some x₃ at hx₃
        rw [Option.bind_some] at hx₃
        exact hx₃ ▸ rfl
      · rw [PMF.toOuterMeasure_map_apply]
        refine (MeasureTheory.measure_mono (t := ∅) fun r₂ hr₂ => ?_).trans (by simp)
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.output, Execution.transcript]
          at hr₂
        obtain ⟨⟨x₃, hx₃, hbad3⟩, hnch⟩ := hr₂
        rw [Spec.Transcript.split_append] at hnch
        rw [outputOn_append, Spec.Transcript.split_append, h1] at hx₃
        change (Option.bind (some x₂) fun x => V₂.outputOn x r₂.1) = some x₃ at hx₃
        rw [Option.bind_some] at hx₃
        have heq := h₂_id x₂ r₂.1 x₃ hx₃
        subst heq
        exact hbad ⟨hbad3, hnch⟩
  · refine add_le_add_left ?_ ε₂
    have h1 := hbound₁ ((ProverStrategy.split s₁ s₂ ·) <$> P_strat)
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at h1
    refine le_trans (le_of_eq ?_) h1
    dsimp only [S, V₁]
    rfl

/-! ### Repaired Algorithm 1 (`repairedAlg1LayerReduction`, `repairedAlgorithm1Reduction`) -/

/-- Pure-`g` span-check tail specification checking `out.pC` and `out.pC'` in `span(prm.gC)`. -/
@[reducible, expose] def alg1SpanTailSpec (ℓn ℓk : ℕ) (p : ℕ) (G : Type) : Spec :=
  pureSpanSpec (ZMod p) G (ℓn + ℓk) ++ pureSpanSpec (ZMod p) G (ℓn + ℓk)

/-- Protocol specification of repaired Algorithm 1's layer reduction. -/
@[reducible, expose] def repairedAlg1LayerSpec (ℓn ℓm ℓk s t p : ℕ) (G : Type) : Spec :=
  alg1LayerSpec ℓn ℓm ℓk s t p G ++ alg1SpanTailSpec ℓn ℓk p G

/-- Full protocol specification of repaired Algorithm 1. -/
@[reducible, expose] def repairedAlgorithm1Spec (ℓn ℓm ℓk s t p : ℕ) (G : Type) : Spec :=
  [.prover (G × G) (OracleInterface.full (G × G))] ++ repairedAlg1LayerSpec ℓn ℓm ℓk s t p G

/-- Sequential pure-`g` span check enforcing `out.pC ∈ span(prm.gC)` and
`out.pC' ∈ span(prm.gC)`. -/
@[expose] noncomputable def alg1SpanTailReduction {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (alg1SpanTailSpec ℓn ℓk p G)
      (Alg1OutStmt G) (Alg1OutWit ℓn ℓm ℓk) (Alg1OutStmt G) (Alg1OutWit ℓn ℓm ℓk) :=
  (pureSpanCheckReduction (ℓn + ℓk) (fun _ => prm.gC) (fun out : Alg1OutStmt G => out.pC)
    (fun wit : Alg1OutWit ℓn ℓm ℓk => matrixFlatFun (matrixIntCast p (wit.aInt * wit.bInt)))).append
    (pureSpanCheckReduction (ℓn + ℓk) (fun _ => prm.gC) (fun out : Alg1OutStmt G => out.pC')
      (fun wit : Alg1OutWit ℓn ℓm ℓk => matrixFlatFun (matrixIntCast p wit.cPrimeInt)))

/-- **Repaired Algorithm 1 layer reduction**: executes `alg1LayerReduction p prm` followed by
pure-`g` span proofs certifying `out.pC ∈ span(prm.gC)` and `out.pC' ∈ span(prm.gC)`. -/
@[expose] noncomputable def repairedAlg1LayerReduction {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (repairedAlg1LayerSpec ℓn ℓm ℓk s t p G)
      (G × G) (Alg1Wit ℓn ℓm ℓk) (Alg1OutStmt G) (Alg1OutWit ℓn ℓm ℓk) :=
  (alg1LayerReduction p prm).append (alg1SpanTailReduction p prm)

/-- **Full repaired Algorithm 1**: prepends `alg1InitSend` before `repairedAlg1LayerReduction`. -/
@[expose] noncomputable def repairedAlgorithm1Reduction {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (repairedAlgorithm1Spec ℓn ℓm ℓk s t p G)
      Unit (Alg1Wit ℓn ℓm ℓk) (Alg1OutStmt G) (Alg1OutWit ℓn ℓm ℓk) :=
  (alg1InitSend p prm).append (repairedAlg1LayerReduction p prm)

private theorem alg1SpanTailReduction_outputOn_iff {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (out out' : Alg1OutStmt G) (τ : Spec.Transcript (alg1SpanTailSpec ℓn ℓk p G)) :
    (alg1SpanTailReduction p prm).verifier.outputOn out τ = some out' ↔
      out' = out ∧
      (pureSpanReduction (F := ZMod p) (G := G) (ℓn + ℓk)).verifier.outputOn ⟨prm.gC, out.pC⟩
        (Spec.Transcript.split (pureSpanSpec (ZMod p) G (ℓn + ℓk))
          (pureSpanSpec (ZMod p) G (ℓn + ℓk)) τ).1 = some () ∧
      (pureSpanReduction (F := ZMod p) (G := G) (ℓn + ℓk)).verifier.outputOn ⟨prm.gC, out.pC'⟩
        (Spec.Transcript.split (pureSpanSpec (ZMod p) G (ℓn + ℓk))
          (pureSpanSpec (ZMod p) G (ℓn + ℓk)) τ).2 = some () := by
  dsimp only [alg1SpanTailReduction, Reduction.append]
  rw [outputOn_append, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨mid, hm, ho⟩
    rw [pureSpanCheckReduction_outputOn_iff] at hm ho
    obtain ⟨rfl, hm⟩ := hm
    exact ⟨ho.1, hm, ho.2⟩
  · rintro ⟨rfl, hm, ho⟩
    refine ⟨out', ?_, ?_⟩
    · rw [pureSpanCheckReduction_outputOn_iff]; exact ⟨rfl, hm⟩
    · rw [pureSpanCheckReduction_outputOn_iff]; exact ⟨rfl, ho⟩

private theorem alg1SpanTailReduction_complete {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G) :
    (alg1SpanTailReduction p prm).Complete World.plain
      (alg1OutRel p prm) (alg1OutRel p prm) 0 := by
  have h1 := pureSpanCheckReduction_complete (F := ZMod p) (G := G) (ℓn + ℓk)
    (fun _ => prm.gC) (fun out : Alg1OutStmt G => out.pC)
    (fun wit : Alg1OutWit ℓn ℓm ℓk => matrixFlatFun (matrixIntCast p (wit.aInt * wit.bInt)))
    (alg1OutRel p prm) (fun out wit hout => by rw [hout.2.2.1, matrixCommit_def])
  have h2 := pureSpanCheckReduction_complete (F := ZMod p) (G := G) (ℓn + ℓk)
    (fun _ => prm.gC) (fun out : Alg1OutStmt G => out.pC')
    (fun wit : Alg1OutWit ℓn ℓm ℓk => matrixFlatFun (matrixIntCast p wit.cPrimeInt))
    (alg1OutRel p prm) (fun out wit hout => by rw [hout.2.2.2.1, matrixCommit_def])
  dsimp only [alg1SpanTailReduction]
  simpa only [zero_add] using h1.append h2

/-- Witness-preserving zero-error completeness of `repairedAlg1LayerReduction`. -/
theorem repairedAlg1LayerReduction_complete_fixed {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime]
    (hs : 1 ≤ s) {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (wit₀ : Alg1Wit ℓn ℓm ℓk) :
    (repairedAlg1LayerReduction p prm).Complete World.plain
      (fun st w => alg1LayerInRel p prm st w ∧ w = wit₀)
      (fun out w => alg1OutRel p prm out w ∧ w.aInt = wit₀.aInt ∧ w.bInt = wit₀.bInt) 0 := by
  have h1 := alg1LayerReduction_complete_fixed p hs prm wit₀
  have h2 := pureSpanCheckReduction_complete (F := ZMod p) (G := G) (ℓn + ℓk)
    (fun _ => prm.gC) (fun out : Alg1OutStmt G => out.pC)
    (fun wit : Alg1OutWit ℓn ℓm ℓk => matrixFlatFun (matrixIntCast p (wit.aInt * wit.bInt)))
    (fun out w => alg1OutRel p prm out w ∧ w.aInt = wit₀.aInt ∧ w.bInt = wit₀.bInt)
    (fun out wit hout => by rw [hout.1.2.2.1, matrixCommit_def])
  have h3 := pureSpanCheckReduction_complete (F := ZMod p) (G := G) (ℓn + ℓk)
    (fun _ => prm.gC) (fun out : Alg1OutStmt G => out.pC')
    (fun wit : Alg1OutWit ℓn ℓm ℓk => matrixFlatFun (matrixIntCast p wit.cPrimeInt))
    (fun out w => alg1OutRel p prm out w ∧ w.aInt = wit₀.aInt ∧ w.bInt = wit₀.bInt)
    (fun out wit hout => by rw [hout.1.2.2.2.1, matrixCommit_def])
  dsimp only [repairedAlg1LayerReduction, alg1SpanTailReduction]
  simpa only [zero_add] using h1.append (h2.append h3)

/-- **Zero-error completeness of `repairedAlg1LayerReduction`**. -/
theorem repairedAlg1LayerReduction_complete {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime]
    (hs : 1 ≤ s) {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) :
    (repairedAlg1LayerReduction p prm).Complete World.plain
      (alg1LayerInRel p prm) (alg1OutRel p prm) 0 := by
  dsimp only [repairedAlg1LayerReduction]
  simpa only [zero_add] using
    (alg1LayerReduction_complete p hs prm).append (alg1SpanTailReduction_complete p prm)

/-- **Zero-error completeness of `repairedAlgorithm1Reduction`**. -/
theorem repairedAlgorithm1Reduction_complete {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime]
    (hs : 1 ≤ s) {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) :
    (repairedAlgorithm1Reduction p prm).Complete World.plain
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
  dsimp only [repairedAlgorithm1Reduction]
  simpa only [zero_add] using h1.append (repairedAlg1LayerReduction_complete p hs prm)

private theorem alg1SpanTailReduction_sound_of_not_in_span {ℓn ℓm ℓk s t : ℕ} (p : ℕ)
    [Fact p.Prime] {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G)
    (out : Alg1OutStmt G)
    (hnospan : ¬ ((∃ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p),
        out.pC = matrixCommit prm.gC C₀) ∧
      (∃ c' : Fin (2 ^ (ℓn + ℓk)) → ZMod p, out.pC' = vectorCommit prm.gC c')))
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (alg1SpanTailSpec ℓn ℓk p G) α)) :
    (World.plain.eval ((alg1SpanTailReduction p prm).verifier.execute out P_strat)).toOuterMeasure
      {r | r.output.isSome} ≤
      ((4 * (ℓn + ℓk) : ℕ) : ℝ≥0∞) / (Fintype.card (ZMod p) - 1 : ℕ) := by
  let R₁ := pureSpanCheckReduction (F := ZMod p) (G := G) (ℓn + ℓk) (fun _ => prm.gC)
    (fun out : Alg1OutStmt G => out.pC)
    (fun wit : Alg1OutWit ℓn ℓm ℓk => matrixFlatFun (matrixIntCast p (wit.aInt * wit.bInt)))
  let R₂ := pureSpanCheckReduction (F := ZMod p) (G := G) (ℓn + ℓk) (fun _ => prm.gC)
    (fun out : Alg1OutStmt G => out.pC')
    (fun wit : Alg1OutWit ℓn ℓm ℓk => matrixFlatFun (matrixIntCast p wit.cPrimeInt))
  have hV : (alg1SpanTailReduction p prm).verifier = R₁.verifier.append R₂.verifier := rfl
  by_cases hC : ∃ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p),
      out.pC = matrixCommit prm.gC C₀
  · have hC' : ∀ c' : Fin (2 ^ (ℓn + ℓk)) → ZMod p, out.pC' ≠ vectorCommit prm.gC c' :=
      fun c' hc' => hnospan ⟨hC, ⟨c', hc'⟩⟩
    rw [hV, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    change (plainLaw
      (P_strat >>= runStrategy _ (R₁.verifier.append R₂.verifier).samplers)).toOuterMeasure _ ≤ _
    rw [Verifier.plainLaw_run_append R₁.verifier R₂.verifier]
    refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (τ₁, k2) => ?_
    cases h1 : R₁.verifier.outputOn out τ₁ with
    | none =>
      rw [PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono (t := ∅) fun r₂ hr₂ => ?_).trans (by simp)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.output] at hr₂
      rw [outputOn_append, Spec.Transcript.split_append, h1] at hr₂
      simp at hr₂
    | some out₁ =>
      have hout₁ : out₁ = out := ((pureSpanCheckReduction_outputOn_iff _ _ _ _ _ _ _).mp h1).1
      subst hout₁
      have hs2 := pureSpanCheckReduction_sound_of_not_in_span (F := ZMod p) (G := G) (ℓn + ℓk)
        (fun _ => prm.gC) (fun out : Alg1OutStmt G => out.pC')
        (fun wit : Alg1OutWit ℓn ℓm ℓk => matrixFlatFun (matrixIntCast p wit.cPrimeInt))
        out₁ hC' (pure k2)
      rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind, plainLaw_pure,
        _root_.PMF.pure_bind] at hs2
      refine le_trans ?_ hs2
      rw [PMF.toOuterMeasure_map_apply]
      refine MeasureTheory.measure_mono fun r₂ hr₂ => ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.output] at hr₂ ⊢
      rw [outputOn_append, Spec.Transcript.split_append, h1] at hr₂
      exact hr₂
  · have hnospanC : ∀ a : Fin (2 ^ (ℓn + ℓk)) → ZMod p, out.pC ≠ vectorCommit prm.gC a :=
      fun a ha =>
        hC ⟨matrixOfFlat a, by rw [matrixCommit_def, matrixFlatFun_ofFlat]; exact ha⟩
    have hs1 := pureSpanCheckReduction_sound_of_not_in_span (F := ZMod p) (G := G) (ℓn + ℓk)
      (fun _ => prm.gC) (fun out : Alg1OutStmt G => out.pC)
      (fun wit : Alg1OutWit ℓn ℓm ℓk => matrixFlatFun (matrixIntCast p (wit.aInt * wit.bInt)))
      out hnospanC ((ProverStrategy.split (pureSpanSpec (ZMod p) G (ℓn + ℓk))
        (pureSpanSpec (ZMod p) G (ℓn + ℓk)) ·) <$> P_strat)
    refine le_trans ?_ hs1
    rw [hV, World.plain_eval_execute, World.plain_eval_execute, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_map_apply, Verifier.plainLaw_run_append R₁.verifier R₂.verifier]
    refine le_trans (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le _ _
      {r₁ | (R₁.verifier.outputOn out r₁.1).isSome}ᶜ _ 0
      (fun (τ₁, k2) _ hnone => by
        rw [PMF.toOuterMeasure_map_apply]
        refine (MeasureTheory.measure_mono (t := ∅) fun r₂ hr₂ => ?_).trans (by simp)
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.output] at hr₂
        rw [outputOn_append, Spec.Transcript.split_append] at hr₂
        have hnot : R₁.verifier.outputOn out τ₁ = none := by
          cases hv1 : R₁.verifier.outputOn out τ₁ with
          | none => rfl
          | some _ => exfalso; apply hnone; simp [hv1]
        rw [hnot] at hr₂; simp at hr₂)) ?_
    rw [compl_compl, add_zero]
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hs1
    exact le_rfl

/-- Pure-`g` span-proof leaf index pair `(pC, pC')` for `alg1SpanTailReduction`. -/
@[reducible, expose] def RepairedAlg1SpanIdx (ℓn ℓk : ℕ) : Type :=
  (Fin (ℓn + ℓk) → Fin 3) × (Fin (ℓn + ℓk) → Fin 3)

/-- Leaf index type for `repairedAlg1LayerReduction`. -/
@[reducible, expose] def RepairedAlg1LayerLeafIdx (ℓn ℓm ℓk s t : ℕ) : Type :=
  Alg1LayerLeafIdx ℓn ℓm ℓk s t × RepairedAlg1SpanIdx ℓn ℓk

/-- Transcript tree for `repairedAlg1LayerReduction` (no external span witness needed). -/
structure RepairedAlg1LayerTranscriptTree (ℓn ℓm ℓk s t p : ℕ) (G : Type) where
  /-- Inner Algorithm 1 layer transcript tree. -/
  layer : Alg1LayerTranscriptTree ℓn ℓm ℓk s t p G
  /-- Pure-`g` span transcript trees `(treeC, treeC')` at each inner leaf. -/
  span : Alg1LayerLeafIdx ℓn ℓm ℓk s t →
    PureSpanTranscriptTree (ZMod p) G (ℓn + ℓk) × PureSpanTranscriptTree (ZMod p) G (ℓn + ℓk)

/-- Challenge validity predicate for `RepairedAlg1LayerTranscriptTree`. -/
@[expose] def RepairedAlg1LayerTranscriptTree.ValidChallenges {ℓn ℓm ℓk s t p : ℕ} {G : Type}
    (tr : RepairedAlg1LayerTranscriptTree ℓn ℓm ℓk s t p G) : Prop :=
  tr.layer.ValidChallenges ∧
  ∀ leaf₁, (tr.span leaf₁).1.DistinctSquares ∧ (tr.span leaf₁).2.DistinctSquares

/-- Concrete transcript of `RepairedAlg1LayerTranscriptTree` at `leaf`. -/
@[expose] def RepairedAlg1LayerTranscriptTree.transcriptAt {ℓn ℓm ℓk s t p : ℕ} {G : Type}
    (tr : RepairedAlg1LayerTranscriptTree ℓn ℓm ℓk s t p G)
    (leaf : RepairedAlg1LayerLeafIdx ℓn ℓm ℓk s t) :
    Spec.Transcript (repairedAlg1LayerSpec ℓn ℓm ℓk s t p G) :=
  Spec.Transcript.append (alg1LayerSpec ℓn ℓm ℓk s t p G) (alg1SpanTailSpec ℓn ℓk p G)
    (tr.layer.transcriptAt leaf.1)
    (Spec.Transcript.append (pureSpanSpec (ZMod p) G (ℓn + ℓk))
      (pureSpanSpec (ZMod p) G (ℓn + ℓk))
      ((tr.span leaf.1).1.transcriptAt leaf.2.1)
      ((tr.span leaf.1).2.transcriptAt leaf.2.2))

/-- Computable `Type`-level `Alg1SpanWitness` extracted directly from the `pureSpan` subtrees of
`RepairedAlg1LayerTranscriptTree` (without external generator-span assumptions). -/
@[expose] def repairedAlg1SpanWitness {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    (tr : RepairedAlg1LayerTranscriptTree ℓn ℓm ℓk s t p G) :
    Alg1SpanWitness ℓn ℓm ℓk (ZMod p) where
  c0 := matrixOfFlat (pureSpanExtract (tr.span (Alg1LayerLeafIdx.default ℓn ℓm ℓk s t)).1)
  cPrime idx₁ :=
    pureSpanExtract (tr.span (idx₁, Alg1RoundLeafIdx.default ℓn ℓk s t)).2

/-- Unconditional computable `Type`-level soundness extractor for `repairedAlg1LayerReduction`. -/
@[expose] def repairedAlg1LayerExtract {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    (wit : Alg1Wit ℓn ℓm ℓk) (tr : RepairedAlg1LayerTranscriptTree ℓn ℓm ℓk s t p G) :
    Alg1ExtractResult ℓn ℓm ℓk s t (ZMod p) :=
  alg1LayerExtractOfSpan p wit (repairedAlg1SpanWitness p tr) tr.layer

/-- **Unconditional computable special soundness of `repairedAlg1LayerReduction`**: with **zero**
external `Alg1SpanWitness` or generator-span assumptions, any accepting
`RepairedAlg1LayerTranscriptTree` yields either honest committed outputs `(out.pC, out.pC')` at
every leaf or an explicit valid `Alg1DLogRelTuple`. -/
theorem repairedAlg1LayerReduction_sound {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hp2 : 2 < p) (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (P_A P_B : G) (wit : Alg1Wit ℓn ℓm ℓk)
    (hrel : alg1LayerInRel p prm (P_A, P_B) wit)
    (tr : RepairedAlg1LayerTranscriptTree ℓn ℓm ℓk s t p G)
    (hval : tr.ValidChallenges)
    (hacc : ∀ leaf, ∃ out,
      (repairedAlg1LayerReduction p prm).verifier.outputOn (P_A, P_B)
        (tr.transcriptAt leaf) = some out) :
    match repairedAlg1LayerExtract p wit tr with
    | .honest => ∀ leaf out,
      (repairedAlg1LayerReduction p prm).verifier.outputOn (P_A, P_B)
        (tr.transcriptAt leaf) = some out →
        out.pC = matrixCommit prm.gC (matrixIntCast p (wit.aInt * wit.bInt)) ∧
        out.pC' = matrixCommit prm.gC (matrixIntCast p (matrixRoundOp s (wit.aInt * wit.bInt)))
    | .dlogRel rel => rel.Valid prm := by
  have hlayer_leaf : ∀ leaf₁ : Alg1LayerLeafIdx ℓn ℓm ℓk s t,
      ∃ out, (alg1LayerReduction p prm).verifier.outputOn (P_A, P_B)
        (tr.layer.transcriptAt leaf₁) = some out ∧
        out.pC = tr.layer.stage1.pC ∧
        out.pC' = (tr.layer.stage2 leaf₁.1).pC' ∧
        (∀ p₁, (pureSpanReduction (F := ZMod p) (G := G) (ℓn + ℓk)).verifier.outputOn
          ⟨prm.gC, out.pC⟩ ((tr.span leaf₁).1.transcriptAt p₁) = some ()) ∧
        (∀ p₂, (pureSpanReduction (F := ZMod p) (G := G) (ℓn + ℓk)).verifier.outputOn
          ⟨prm.gC, out.pC'⟩ ((tr.span leaf₁).2.transcriptAt p₂) = some ()) := by
    intro leaf₁
    obtain ⟨out₀, hout₀⟩ := hacc (leaf₁, (fun _ => 0, fun _ => 0))
    dsimp only [repairedAlg1LayerReduction, RepairedAlg1LayerTranscriptTree.transcriptAt,
      Reduction.append] at hout₀
    rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout₀
    obtain ⟨out, hvo1, hvo2⟩ := hout₀
    rw [alg1SpanTailReduction_outputOn_iff] at hvo2
    rcases hvo2 with ⟨rfl, _, _⟩
    have hout_eq : out₀ = ⟨P_A, P_B, tr.layer.stage1.pC, (tr.layer.stage2 leaf₁.1).pC'⟩ := by
      have htr := tr.layer.transcriptAt_def leaf₁
      rw [htr] at hvo1
      exact (alg1Layer_outputOn_split p prm P_A P_B tr.layer.stage1.pC
        (tr.layer.stage1.r1 leaf₁.1.1) (tr.layer.stage1.r2 leaf₁.1.1) _ _
        (tr.layer.stage2 leaf₁.1).pC' _ _ out₀ hvo1).1
    refine ⟨out₀, hvo1, ?_, ?_, ?_, ?_⟩
    · rw [hout_eq]
    · rw [hout_eq]
    · intro p₁
      obtain ⟨out', hout'⟩ := hacc (leaf₁, (p₁, fun _ => 0))
      dsimp only [repairedAlg1LayerReduction, RepairedAlg1LayerTranscriptTree.transcriptAt,
        Reduction.append] at hout'
      rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout'
      obtain ⟨out₁, hvo1', hvo2'⟩ := hout'
      rw [hvo1, Option.some.injEq] at hvo1'; subst hvo1'
      rw [alg1SpanTailReduction_outputOn_iff, Spec.Transcript.split_append] at hvo2'
      exact hvo2'.2.1
    · intro p₂
      obtain ⟨out', hout'⟩ := hacc (leaf₁, (fun _ => 0, p₂))
      dsimp only [repairedAlg1LayerReduction, RepairedAlg1LayerTranscriptTree.transcriptAt,
        Reduction.append] at hout'
      rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout'
      obtain ⟨out₁, hvo1', hvo2'⟩ := hout'
      rw [hvo1, Option.some.injEq] at hvo1'; subst hvo1'
      rw [alg1SpanTailReduction_outputOn_iff, Spec.Transcript.split_append] at hvo2'
      exact hvo2'.2.2
  have hsw : (repairedAlg1SpanWitness p tr).Valid p prm tr.layer := by
    refine ⟨?_, ?_⟩
    · let leaf₀ := Alg1LayerLeafIdx.default ℓn ℓm ℓk s t
      obtain ⟨out₀, _, hC, _, hp1, _⟩ := hlayer_leaf leaf₀
      have hsp := pureSpan_tree_extract ⟨prm.gC, out₀.pC⟩ (tr.span leaf₀).1
        (hval.2 leaf₀).1 hp1
      dsimp only at hsp
      dsimp only [repairedAlg1SpanWitness]
      rw [← hC, hsp, matrixCommit_def, matrixFlatFun_ofFlat]
    · intro idx₁
      let leaf₁ := (idx₁, Alg1RoundLeafIdx.default ℓn ℓk s t)
      obtain ⟨out₁, _, _, hC', _, hp2_acc⟩ := hlayer_leaf leaf₁
      have hsp := pureSpan_tree_extract ⟨prm.gC, out₁.pC'⟩ (tr.span leaf₁).2
        (hval.2 leaf₁).2 hp2_acc
      dsimp only at hsp
      rw [← hC', hsp]
      rfl
  have hsound := alg1LayerReduction_sound_of_inGSpan p hp2 hs hbits prm P_A P_B wit hrel
    (repairedAlg1SpanWitness p tr) tr.layer hsw hval.1
    (fun leaf₁ => by obtain ⟨out, hvo, _⟩ := hlayer_leaf leaf₁; exact ⟨out, hvo⟩)
  dsimp only [repairedAlg1LayerExtract]
  cases hres : alg1LayerExtractOfSpan p wit (repairedAlg1SpanWitness p tr) tr.layer with
  | dlogRel rel => rw [hres] at hsound; exact hsound
  | honest =>
    rw [hres] at hsound
    intro leaf out hout
    dsimp only [repairedAlg1LayerReduction, RepairedAlg1LayerTranscriptTree.transcriptAt,
      Reduction.append] at hout
    rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout
    obtain ⟨out₁, hvo1, hvo2⟩ := hout
    rw [alg1SpanTailReduction_outputOn_iff] at hvo2
    rw [hvo2.1]
    exact hsound leaf.1 out₁ hvo1

/-- Full transcript tree for `repairedAlgorithm1Reduction`. -/
structure RepairedAlg1TranscriptTree (ℓn ℓm ℓk s t p : ℕ) (G : Type) where
  /-- Prover's initial commitment `P_A`. -/
  pA : G
  /-- Prover's initial commitment `P_B`. -/
  pB : G
  /-- Repaired layer transcript tree. -/
  layer : RepairedAlg1LayerTranscriptTree ℓn ℓm ℓk s t p G

/-- Concrete transcript of `RepairedAlg1TranscriptTree` at `leaf`. -/
@[expose] def RepairedAlg1TranscriptTree.transcriptAt {ℓn ℓm ℓk s t p : ℕ} {G : Type}
    (tr : RepairedAlg1TranscriptTree ℓn ℓm ℓk s t p G)
    (leaf : RepairedAlg1LayerLeafIdx ℓn ℓm ℓk s t) :
    Spec.Transcript (repairedAlgorithm1Spec ℓn ℓm ℓk s t p G) :=
  Spec.Transcript.append [.prover (G × G) (OracleInterface.full (G × G))]
    (repairedAlg1LayerSpec ℓn ℓm ℓk s t p G) ((tr.pA, tr.pB), ()) (tr.layer.transcriptAt leaf)

/-- Unconditional computable `Type`-level soundness extractor for `repairedAlgorithm1Reduction`. -/
@[expose] def repairedAlg1Extract {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    (wit : Alg1Wit ℓn ℓm ℓk) (tr : RepairedAlg1TranscriptTree ℓn ℓm ℓk s t p G) :
    Alg1ExtractResult ℓn ℓm ℓk s t (ZMod p) :=
  repairedAlg1LayerExtract p wit tr.layer

/-- **Unconditional computable special soundness of full `repairedAlgorithm1Reduction`**: zero
external span hypotheses required. -/
theorem repairedAlgorithm1Reduction_sound {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hp2 : 2 < p) (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (wit : Alg1Wit ℓn ℓm ℓk)
    (hfp : ∀ i j, IsFixedPoint t s ((wit.aInt * wit.bInt) i j))
    (tr : RepairedAlg1TranscriptTree ℓn ℓm ℓk s t p G)
    (hval : tr.layer.ValidChallenges)
    (hPA : tr.pA = matrixCommit prm.gA (matrixIntCast p wit.aInt))
    (hPB : tr.pB = matrixCommit prm.gB (matrixIntCast p wit.bInt))
    (hacc : ∀ leaf, ∃ out,
      (repairedAlgorithm1Reduction p prm).verifier.outputOn () (tr.transcriptAt leaf) = some out) :
    match repairedAlg1Extract p wit tr with
    | .honest => ∀ leaf out,
      (repairedAlgorithm1Reduction p prm).verifier.outputOn () (tr.transcriptAt leaf) = some out →
        out.pC = matrixCommit prm.gC (matrixIntCast p (wit.aInt * wit.bInt)) ∧
        out.pC' = matrixCommit prm.gC (matrixIntCast p (matrixRoundOp s (wit.aInt * wit.bInt)))
    | .dlogRel rel => rel.Valid prm := by
  have hcons : ∀ leaf,
      (repairedAlgorithm1Reduction p prm).verifier.outputOn () (tr.transcriptAt leaf) =
        (repairedAlg1LayerReduction p prm).verifier.outputOn (tr.pA, tr.pB)
          (tr.layer.transcriptAt leaf) := by
    intro leaf
    dsimp only [repairedAlgorithm1Reduction, RepairedAlg1TranscriptTree.transcriptAt,
      Reduction.append]
    rw [outputOn_append, Spec.Transcript.split_append]
    have hq0 : (alg1InitSend p prm).verifier.outputOn () ((tr.pA, tr.pB), ()) =
        some (tr.pA, tr.pB) := rfl
    rw [hq0, Option.bind_some]
  have hsnd := repairedAlg1LayerReduction_sound p hp2 hs hbits prm tr.pA tr.pB wit
    ⟨hPA, hPB, hfp⟩ tr.layer hval
    (fun leaf => by rw [← hcons leaf]; exact hacc leaf)
  dsimp only [repairedAlg1Extract]
  cases hres : repairedAlg1LayerExtract p wit tr.layer with
  | dlogRel rel => rw [hres] at hsnd; exact hsnd
  | honest =>
    rw [hres] at hsnd
    intro leaf out hout
    rw [hcons leaf] at hout
    exact hsnd leaf out hout

/-- **Unconditional non-compressing vector-space idealization of `repairedAlg1LayerReduction`**:
eliminates the `Alg1LayerInGSpan` precondition from
`alg1LayerReduction_sound_noncompressing_idealization`. -/
theorem repairedAlg1LayerReduction_sound_noncompressing_idealization {ℓn ℓm ℓk s t : ℕ}
    (p : ℕ) [hp : Fact p.Prime] (hp2 : 2 < p) (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (hbind : prm.NonCompressingInjective p)
    (P_A P_B : G) (wit : Alg1Wit ℓn ℓm ℓk)
    (hrel : alg1LayerInRel p prm (P_A, P_B) wit)
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (repairedAlg1LayerSpec ℓn ℓm ℓk s t p G) α)) :
    (World.plain.eval ((repairedAlg1LayerReduction p prm).verifier.execute (P_A, P_B)
        P_strat)).toOuterMeasure
        {r | (∃ out, r.output = some out ∧
            (out.pC ≠ matrixCommit prm.gC (matrixIntCast p wit.aInt * matrixIntCast p wit.bInt) ∨
             out.pC' ≠ matrixCommit prm.gC
               (matrixIntCast p (matrixRoundOp s (wit.aInt * wit.bInt))))) ∧
          ¬ Alg1LayerCryptoCheats p prm P_A P_B wit
              (Spec.Transcript.split (alg1LayerSpec ℓn ℓm ℓk s t p G)
                (alg1SpanTailSpec ℓn ℓk p G) r.transcript).1} ≤
      ((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + ℓm * ((2 : ℝ≥0∞) / p) +
        ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * s)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * (t + 2))) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        ((4 * (ℓn + ℓk) : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) := by
  exact append_tail_inGSpan_bound (alg1LayerReduction p prm) (alg1SpanTailReduction p prm)
    (P_A, P_B) (Alg1LayerInGSpan p prm)
    (fun out => (∃ C₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) (ZMod p),
        out.pC = matrixCommit prm.gC C₀) ∧
      (∃ c' : Fin (2 ^ (ℓn + ℓk)) → ZMod p, out.pC' = vectorCommit prm.gC c'))
    (fun out =>
      out.pC ≠ matrixCommit prm.gC (matrixIntCast p wit.aInt * matrixIntCast p wit.bInt) ∨
      out.pC' ≠ matrixCommit prm.gC (matrixIntCast p (matrixRoundOp s (wit.aInt * wit.bInt))))
    (fun τ => ¬ Alg1LayerCryptoCheats p prm P_A P_B wit τ) _ _
    (fun x₂ τ₂ x₃ hx₃ => ((alg1SpanTailReduction_outputOn_iff p prm x₂ x₃ τ₂).mp hx₃).1)
    (fun τ₁ out hvo => alg1LayerReduction_outputOn_inGSpan_iff p prm (P_A, P_B) τ₁ out hvo)
    (fun P₁ => alg1LayerReduction_sound_noncompressing_idealization p hp2 hs hbits prm hbind
      P_A P_B wit hrel P₁)
    (fun out hnospan {β} Q => by
      have h := alg1SpanTailReduction_sound_of_not_in_span p prm out hnospan Q
      simpa only [ZMod.card] using h)
    P_strat

/-- **Unconditional non-compressing idealization of full `repairedAlgorithm1Reduction`**: zero
external `Alg1LayerInGSpan` condition. -/
theorem repairedAlgorithm1Reduction_sound_noncompressing_idealization {ℓn ℓm ℓk s t : ℕ}
    (p : ℕ) [hp : Fact p.Prime] (hp2 : 2 < p) (hs : 1 ≤ s) (hbits : t + s + 3 ≤ p.size)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (hbind : prm.NonCompressingInjective p)
    (wit : Alg1Wit ℓn ℓm ℓk)
    (hfp : ∀ i j, IsFixedPoint t s ((wit.aInt * wit.bInt) i j))
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (repairedAlgorithm1Spec ℓn ℓm ℓk s t p G) α)) :
    (World.plain.eval
        ((repairedAlgorithm1Reduction p prm).verifier.execute () P_strat)).toOuterMeasure
        {r | r.transcript.1 =
            (matrixCommit prm.gA (matrixIntCast p wit.aInt),
             matrixCommit prm.gB (matrixIntCast p wit.bInt)) ∧
          (∃ out, r.output = some out ∧
            (out.pC ≠ matrixCommit prm.gC (matrixIntCast p wit.aInt * matrixIntCast p wit.bInt) ∨
             out.pC' ≠ matrixCommit prm.gC
               (matrixIntCast p (matrixRoundOp s (wit.aInt * wit.bInt))))) ∧
          ¬ Alg1LayerCryptoCheats p prm
              (matrixCommit prm.gA (matrixIntCast p wit.aInt))
              (matrixCommit prm.gB (matrixIntCast p wit.bInt)) wit
              (Spec.Transcript.split (alg1LayerSpec ℓn ℓm ℓk s t p G)
                (alg1SpanTailSpec ℓn ℓk p G) r.transcript.2).1} ≤
      ((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + ℓm * ((2 : ℝ≥0∞) / p) +
        ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * s)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * (t + 2))) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        ((4 * (ℓn + ℓk) : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) := by
  let V₀ := (alg1InitSend p prm).verifier
  let V₁ := (repairedAlg1LayerReduction p prm).verifier
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  change (plainLaw (P_strat >>= runStrategy _ (V₀.append V₁).samplers)).toOuterMeasure _ ≤ _
  rw [Verifier.plainLaw_run_append V₀ V₁]
  have hV₀ :
      plainLaw ((ProverStrategy.split [.prover (G × G) (OracleInterface.full (G × G))]
          (repairedAlg1LayerSpec ℓn ℓm ℓk s t p G) ·) <$> P_strat >>= runStrategy _ V₀.samplers) =
        (plainLaw P_strat).bind fun st0 =>
          (plainLaw (ProverStrategy.split _ _ st0)).bind fun (P_AB, k0) =>
            PMF.pure ((P_AB, ()), k0) := by
    simp only [runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_map,
      _root_.PMF.pure_bind, _root_.PMF.bind_map]
    rfl
  rw [hV₀]
  simp only [_root_.PMF.bind_bind, _root_.PMF.pure_bind]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st0 => ?_
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (P_AB, kIn) => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hAB : P_AB = (matrixCommit prm.gA (matrixIntCast p wit.aInt),
      matrixCommit prm.gB (matrixIntCast p wit.bInt))
  · have hP_A : P_AB.1 = matrixCommit prm.gA (matrixIntCast p wit.aInt) := congrArg Prod.fst hAB
    have hP_B : P_AB.2 = matrixCommit prm.gB (matrixIntCast p wit.bInt) := congrArg Prod.snd hAB
    have hsnd := repairedAlg1LayerReduction_sound_noncompressing_idealization p hp2 hs hbits prm
      hbind P_AB.1 P_AB.2 wit ⟨hP_A, hP_B, hfp⟩ (pure kIn)
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind, plainLaw_pure,
      _root_.PMF.pure_bind] at hsnd
    refine le_trans (MeasureTheory.measure_mono fun r hev => ?_) hsnd
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.output, Execution.transcript]
      at hev ⊢
    obtain ⟨_, ⟨out, hout, hbad⟩, hnocheat⟩ := hev
    have hcons : ∀ τ,
        (repairedAlgorithm1Reduction p prm).verifier.outputOn ()
            (Spec.Transcript.append [.prover (G × G) (OracleInterface.full (G × G))]
              (repairedAlg1LayerSpec ℓn ℓm ℓk s t p G) (P_AB, ()) τ) =
          (repairedAlg1LayerReduction p prm).verifier.outputOn P_AB τ := fun τ => by
      dsimp only [repairedAlgorithm1Reduction, Reduction.append]
      rw [outputOn_append, Spec.Transcript.split_append]
      have hq0 : (alg1InitSend p prm).verifier.outputOn () (P_AB, ()) = some P_AB := rfl
      rw [hq0, Option.bind_some]
    rw [hcons r.1] at hout
    rw [← hP_A, ← hP_B] at hnocheat
    exact ⟨⟨out, hout, hbad⟩, hnocheat⟩
  · refine (MeasureTheory.measure_mono (t := ∅) fun r hev => ?_).trans (by simp)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
    exact hAB hev.1

/-! ### Repaired Algorithm 8 (`repairedAlg8LayerReduction`, `repairedAlgorithm8Reduction`) -/

/-- Protocol specification of repaired Algorithm 8's layer reduction. -/
@[reducible, expose] def repairedAlg8LayerSpec (ℓn ℓk r p : ℕ) (G : Type) : Spec :=
  alg8LayerSpec ℓn ℓk r p G ++ pureSpanSpec (ZMod p) G (ℓn + ℓk)

/-- Full protocol specification of repaired Algorithm 8. -/
@[reducible, expose] def repairedAlgorithm8Spec (ℓn ℓk r p : ℕ) (G : Type) : Spec :=
  [.prover G (OracleInterface.full G)] ++ repairedAlg8LayerSpec ℓn ℓk r p G

/-- **Repaired Algorithm 8 layer reduction**: executes `alg8LayerReduction p prm` followed by a
pure-`g` span proof certifying `out.pY ∈ span(prm.g)`. -/
@[expose] noncomputable def repairedAlg8LayerReduction {ℓn ℓk r : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (repairedAlg8LayerSpec ℓn ℓk r p G)
      G (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ) (Alg8OutStmt G) (Alg8OutWit ℓn ℓk) :=
  (alg8LayerReduction p prm).append
    (pureSpanCheckReduction (ℓn + ℓk) (fun _ => prm.g) (fun out : Alg8OutStmt G => out.pY)
      (fun wit : Alg8OutWit ℓn ℓk =>
        matrixFlatFun (matrixIntCast p (Matrix.of fun i j => |wit.aInt i j|))))

/-- **Full repaired Algorithm 8**: prepends `alg8InitSend` before `repairedAlg8LayerReduction`. -/
@[expose] noncomputable def repairedAlgorithm8Reduction {ℓn ℓk r : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (repairedAlgorithm8Spec ℓn ℓk r p G)
      Unit (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ) (Alg8OutStmt G) (Alg8OutWit ℓn ℓk) :=
  (alg8InitSend p prm).append (repairedAlg8LayerReduction p prm)

/-- Fixed-witness zero-error completeness of `repairedAlg8LayerReduction`. -/
theorem repairedAlg8LayerReduction_complete_fixed {ℓn ℓk r : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ) :
    (repairedAlg8LayerReduction p prm).Complete World.plain
      (fun P_A A_int => alg8LayerInRel p prm P_A A_int ∧ A_int = A₀)
      (fun out wit => alg8OutRel p prm out wit ∧ wit.aInt = A₀) 0 := by
  have h1 := alg8LayerReduction_complete_fixed_with_pY p prm A₀
  have h2 := pureSpanCheckReduction_complete (F := ZMod p) (G := G) (ℓn + ℓk)
    (fun _ => prm.g) (fun out : Alg8OutStmt G => out.pY)
    (fun wit : Alg8OutWit ℓn ℓk =>
      matrixFlatFun (matrixIntCast p (Matrix.of fun i j => |wit.aInt i j|)))
    (fun out wit => alg8OutRel p prm out wit ∧ wit.aInt = A₀ ∧
      out.pY = matrixCommit prm.g (matrixIntCast p (Matrix.of fun i j => |wit.aInt i j|)))
    (fun out wit hout => by rw [hout.2.2, matrixCommit_def])
  have h := h1.append h2
  intro P_A A_int hrel
  have hc := h P_A A_int hrel
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hc ⊢
  dsimp only [repairedAlg8LayerReduction]
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_) (by simpa only [zero_add] using hc)
  exact fun ⟨h1, h2, h3, _⟩ => hr ⟨h1, h2, h3⟩

/-- **Zero-error completeness of `repairedAlg8LayerReduction`**. -/
theorem repairedAlg8LayerReduction_complete {ℓn ℓk r : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G) :
    (repairedAlg8LayerReduction p prm).Complete World.plain
      (alg8LayerInRel p prm) (alg8OutRel p prm) 0 := by
  intro P_A A_int hrel
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_)
    (repairedAlg8LayerReduction_complete_fixed p prm A_int P_A A_int ⟨hrel, rfl⟩)
  simp only [Set.mem_ofPred_eq] at hr ⊢
  exact fun ⟨h1, h2⟩ => hr ⟨h1, h2.1⟩

/-- **Zero-error completeness of `repairedAlgorithm8Reduction`**. -/
theorem repairedAlgorithm8Reduction_complete {ℓn ℓk r : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G) :
    (repairedAlgorithm8Reduction p prm).Complete World.plain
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
  dsimp only [repairedAlgorithm8Reduction]
  simpa only [zero_add] using h1.append (repairedAlg8LayerReduction_complete p prm)

/-- Leaf index type for `repairedAlg8LayerReduction`. -/
@[reducible, expose] def RepairedAlg8LayerLeafIdx (ℓn ℓk r : ℕ) : Type :=
  Alg8LayerLeafIdx ℓn ℓk r × (Fin (ℓn + ℓk) → Fin 3)

/-- Transcript tree for `repairedAlg8LayerReduction` (no external span witness needed). -/
structure RepairedAlg8LayerTranscriptTree (ℓn ℓk r p : ℕ) (G : Type) where
  /-- Inner Algorithm 8 layer transcript tree. -/
  layer : Alg8LayerTranscriptTree ℓn ℓk r p G
  /-- Pure-`g` span transcript tree for `out.pY` at each inner leaf. -/
  span : Alg8LayerLeafIdx ℓn ℓk r → PureSpanTranscriptTree (ZMod p) G (ℓn + ℓk)

/-- Challenge validity predicate for `RepairedAlg8LayerTranscriptTree`. -/
@[expose] def RepairedAlg8LayerTranscriptTree.ValidChallenges {ℓn ℓk r p : ℕ} {G : Type}
    (tr : RepairedAlg8LayerTranscriptTree ℓn ℓk r p G) : Prop :=
  tr.layer.ValidChallenges ∧ ∀ leaf₁, (tr.span leaf₁).DistinctSquares

/-- Concrete transcript of `RepairedAlg8LayerTranscriptTree` at `leaf`. -/
@[expose] def RepairedAlg8LayerTranscriptTree.transcriptAt {ℓn ℓk r p : ℕ} {G : Type}
    (tr : RepairedAlg8LayerTranscriptTree ℓn ℓk r p G)
    (leaf : RepairedAlg8LayerLeafIdx ℓn ℓk r) :
    Spec.Transcript (repairedAlg8LayerSpec ℓn ℓk r p G) :=
  Spec.Transcript.append (alg8LayerSpec ℓn ℓk r p G) (pureSpanSpec (ZMod p) G (ℓn + ℓk))
    (tr.layer.transcriptAt leaf.1) ((tr.span leaf.1).transcriptAt leaf.2)

/-- Computable `Type`-level `Alg8SpanWitness` extracted from the `pureSpan` subtree of
`RepairedAlg8LayerTranscriptTree`. -/
@[expose] def repairedAlg8SpanWitness {ℓn ℓk r : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    (tr : RepairedAlg8LayerTranscriptTree ℓn ℓk r p G) : Alg8SpanWitness ℓn ℓk (ZMod p) where
  y := pureSpanExtract (tr.span (Alg8LayerLeafIdx.default ℓn ℓk r))

/-- Unconditional computable `Type`-level soundness extractor for `repairedAlg8LayerReduction`. -/
@[expose] def repairedAlg8LayerExtract {ℓn ℓk r : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (tr : RepairedAlg8LayerTranscriptTree ℓn ℓk r p G) : Alg8ExtractResult ℓn ℓk r (ZMod p) :=
  alg8LayerExtractOfSpan p A_int (repairedAlg8SpanWitness p tr) tr.layer

/-- **Unconditional computable special soundness of `repairedAlg8LayerReduction`**: with **zero**
external `Alg8SpanWitness` or generator-span assumptions, any accepting
`RepairedAlg8LayerTranscriptTree` yields either honest `out.pB` at every leaf or an explicit valid
`Alg8DLogRelTuple`. -/
theorem repairedAlg8LayerReduction_sound {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hp2 : 2 < p) (hr : 2 ^ r - 1 ≤ (p - 1) / 2)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (P_A : G) (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (hPA : P_A = matrixCommit prm.g (matrixIntCast p A_int))
    (hA_sym : ∀ i j, A_int i j ∈ symmetricResidueSet p)
    (tr : RepairedAlg8LayerTranscriptTree ℓn ℓk r p G)
    (hval : tr.ValidChallenges)
    (hacc : ∀ leaf, ∃ out,
      (repairedAlg8LayerReduction p prm).verifier.outputOn P_A (tr.transcriptAt leaf) = some out) :
    match repairedAlg8LayerExtract p A_int tr with
    | .honest => ∀ leaf out,
      (repairedAlg8LayerReduction p prm).verifier.outputOn P_A (tr.transcriptAt leaf) = some out →
        out.pB = matrixCommit prm.g (matrixIntCast p (matrixReLU A_int))
    | .dlogRel rel => rel.Valid prm := by
  have hlayer_leaf : ∀ leaf₁ : Alg8LayerLeafIdx ℓn ℓk r,
      ∃ out, (alg8LayerReduction p prm).verifier.outputOn P_A (tr.layer.transcriptAt leaf₁) =
        some out ∧ out.pY = tr.layer.pY ∧
        ∀ p₀, (pureSpanReduction (F := ZMod p) (G := G) (ℓn + ℓk)).verifier.outputOn
          ⟨prm.g, out.pY⟩ ((tr.span leaf₁).transcriptAt p₀) = some () := by
    intro leaf₁
    obtain ⟨out₀, hout₀⟩ := hacc (leaf₁, fun _ => 0)
    dsimp only [repairedAlg8LayerReduction, RepairedAlg8LayerTranscriptTree.transcriptAt,
      Reduction.append] at hout₀
    rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout₀
    obtain ⟨out, hvo1, hvo2⟩ := hout₀
    rw [pureSpanCheckReduction_outputOn_iff] at hvo2
    rcases hvo2 with ⟨rfl, _⟩
    have hout_eq : out₀ = ⟨P_A, tr.layer.pY, (tr.layer.stage2 leaf₁.1).pB⟩ := by
      let node2 := tr.layer.stage2 leaf₁.1
      change (alg8LayerReduction p prm).verifier.outputOn P_A
        (mkAlg8LayerTranscript p tr.layer.pY (tr.layer.rpY.transcriptAt leaf₁.1.1 leaf₁.1.2.1
          leaf₁.1.2.2.1 leaf₁.1.2.2.2.1 leaf₁.1.2.2.2.2.1 leaf₁.1.2.2.2.2.2)
          node2.pB (fun i => node2.pts i (leaf₁.2.1 i))
          ((node2.alg7 leaf₁.2.1).transcriptAt leaf₁.2.2.1 leaf₁.2.2.2.1 leaf₁.2.2.2.2.1
            leaf₁.2.2.2.2.2.1 leaf₁.2.2.2.2.2.2)) = some out₀ at hvo1
      exact (alg8Layer_outputOn_split p prm P_A tr.layer.pY _ node2.pB _ _ out₀ hvo1).1
    refine ⟨out₀, hvo1, by rw [hout_eq], fun p₀ => ?_⟩
    obtain ⟨out', hout'⟩ := hacc (leaf₁, p₀)
    dsimp only [repairedAlg8LayerReduction, RepairedAlg8LayerTranscriptTree.transcriptAt,
      Reduction.append] at hout'
    rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout'
    obtain ⟨out₁, hvo1', hvo2'⟩ := hout'
    rw [hvo1, Option.some.injEq] at hvo1'; subst hvo1'
    rw [pureSpanCheckReduction_outputOn_iff] at hvo2'
    exact hvo2'.2
  have hsw : (repairedAlg8SpanWitness p tr).Valid p prm tr.layer := by
    let leaf₀ := Alg8LayerLeafIdx.default ℓn ℓk r
    obtain ⟨out₀, _, hY, hp₀⟩ := hlayer_leaf leaf₀
    have hsp := pureSpan_tree_extract ⟨prm.g, out₀.pY⟩ (tr.span leaf₀) (hval.2 leaf₀) hp₀
    dsimp only at hsp
    exact hY.symm.trans hsp
  have hsound := alg8LayerReduction_sound_of_inGSpan p hp2 hr prm P_A A_int hPA hA_sym
    (repairedAlg8SpanWitness p tr) tr.layer hsw hval.1
    (fun leaf₁ => by obtain ⟨out, hvo, _⟩ := hlayer_leaf leaf₁; exact ⟨out, hvo⟩)
  dsimp only [repairedAlg8LayerExtract]
  cases hres : alg8LayerExtractOfSpan p A_int (repairedAlg8SpanWitness p tr) tr.layer with
  | dlogRel rel => rw [hres] at hsound; exact hsound
  | honest =>
    rw [hres] at hsound
    intro leaf out hout
    dsimp only [repairedAlg8LayerReduction, RepairedAlg8LayerTranscriptTree.transcriptAt,
      Reduction.append] at hout
    rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout
    obtain ⟨out₁, hvo1, hvo2⟩ := hout
    rw [pureSpanCheckReduction_outputOn_iff] at hvo2
    rw [hvo2.1]
    exact hsound leaf.1 out₁ hvo1

/-- Full transcript tree for `repairedAlgorithm8Reduction`. -/
structure RepairedAlg8TranscriptTree (ℓn ℓk r p : ℕ) (G : Type) where
  /-- Prover's initial input commitment `P_A`. -/
  pA : G
  /-- Repaired layer transcript tree. -/
  layer : RepairedAlg8LayerTranscriptTree ℓn ℓk r p G

/-- Concrete transcript of `RepairedAlg8TranscriptTree` at `leaf`. -/
@[expose] def RepairedAlg8TranscriptTree.transcriptAt {ℓn ℓk r p : ℕ} {G : Type}
    (tr : RepairedAlg8TranscriptTree ℓn ℓk r p G) (leaf : RepairedAlg8LayerLeafIdx ℓn ℓk r) :
    Spec.Transcript (repairedAlgorithm8Spec ℓn ℓk r p G) :=
  Spec.Transcript.append [.prover G (OracleInterface.full G)] (repairedAlg8LayerSpec ℓn ℓk r p G)
    (tr.pA, ()) (tr.layer.transcriptAt leaf)

/-- Unconditional computable `Type`-level soundness extractor for `repairedAlgorithm8Reduction`. -/
@[expose] def repairedAlg8Extract {ℓn ℓk r : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (tr : RepairedAlg8TranscriptTree ℓn ℓk r p G) : Alg8ExtractResult ℓn ℓk r (ZMod p) :=
  repairedAlg8LayerExtract p A_int tr.layer

/-- **Unconditional computable special soundness of full `repairedAlgorithm8Reduction`**. -/
theorem repairedAlgorithm8Reduction_sound {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hp2 : 2 < p) (hr : 2 ^ r - 1 ≤ (p - 1) / 2)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (hA_sym : ∀ i j, A_int i j ∈ symmetricResidueSet p)
    (tr : RepairedAlg8TranscriptTree ℓn ℓk r p G) (hval : tr.layer.ValidChallenges)
    (hPA : tr.pA = matrixCommit prm.g (matrixIntCast p A_int))
    (hacc : ∀ leaf, ∃ out,
      (repairedAlgorithm8Reduction p prm).verifier.outputOn () (tr.transcriptAt leaf) = some out) :
    match repairedAlg8Extract p A_int tr with
    | .honest => ∀ leaf out,
      (repairedAlgorithm8Reduction p prm).verifier.outputOn () (tr.transcriptAt leaf) = some out →
        out.pB = matrixCommit prm.g (matrixIntCast p (matrixReLU A_int))
    | .dlogRel rel => rel.Valid prm := by
  have hcons : ∀ leaf,
      (repairedAlgorithm8Reduction p prm).verifier.outputOn () (tr.transcriptAt leaf) =
        (repairedAlg8LayerReduction p prm).verifier.outputOn tr.pA
          (tr.layer.transcriptAt leaf) := by
    intro leaf
    dsimp only [repairedAlgorithm8Reduction, RepairedAlg8TranscriptTree.transcriptAt,
      Reduction.append]
    rw [outputOn_append, Spec.Transcript.split_append]
    have hq0 : (alg8InitSend p prm).verifier.outputOn () (tr.pA, ()) = some tr.pA := rfl
    rw [hq0, Option.bind_some]
  have hsnd := repairedAlg8LayerReduction_sound p hp2 hr prm tr.pA A_int hPA hA_sym tr.layer hval
    (fun leaf => by rw [← hcons leaf]; exact hacc leaf)
  dsimp only [repairedAlg8Extract]
  cases hres : repairedAlg8LayerExtract p A_int tr.layer with
  | dlogRel rel => rw [hres] at hsnd; exact hsnd
  | honest =>
    rw [hres] at hsnd
    intro leaf out hout
    rw [hcons leaf] at hout
    exact hsnd leaf out hout

/-- **Unconditional non-compressing idealization of `repairedAlg8LayerReduction`**: eliminates
`Alg8LayerInGSpan` from `alg8LayerReduction_sound_noncompressing_idealization`. -/
theorem repairedAlg8LayerReduction_sound_noncompressing_idealization {ℓn ℓk r : ℕ} (p : ℕ)
    [hp : Fact p.Prime] (hp2 : 2 < p) (hr : 2 ^ r - 1 ≤ (p - 1) / 2)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (hbind : prm.NonCompressingInjective p)
    (P_A : G) (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (hPA : P_A = matrixCommit prm.g (matrixIntCast p A_int))
    (hA_sym : ∀ i j, A_int i j ∈ symmetricResidueSet p)
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (repairedAlg8LayerSpec ℓn ℓk r p G) α)) :
    (World.plain.eval
        ((repairedAlg8LayerReduction p prm).verifier.execute P_A P_strat)).toOuterMeasure
        {ex | (∃ out, ex.output = some out ∧
            out.pB ≠ matrixCommit prm.g (matrixIntCast p (matrixReLU A_int))) ∧
          ¬ Alg8LayerCryptoCheats p prm P_A A_int
              (Spec.Transcript.split (alg8LayerSpec ℓn ℓk r p G)
                (pureSpanSpec (ZMod p) G (ℓn + ℓk)) ex.transcript).1} ≤
      ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * r)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        (((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + (ℓn + ℓk : ℕ) * ((3 : ℝ≥0∞) / p)) +
        ((4 * (ℓn + ℓk) : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) := by
  exact append_tail_inGSpan_bound (alg8LayerReduction p prm)
    (pureSpanCheckReduction (ℓn + ℓk) (fun _ => prm.g) (fun out : Alg8OutStmt G => out.pY)
      (fun wit : Alg8OutWit ℓn ℓk =>
        matrixFlatFun (matrixIntCast p (Matrix.of fun i j => |wit.aInt i j|))))
    P_A (Alg8LayerInGSpan p prm)
    (fun out => ∃ y : Fin (2 ^ (ℓn + ℓk)) → ZMod p, out.pY = vectorCommit prm.g y)
    (fun out => out.pB ≠ matrixCommit prm.g (matrixIntCast p (matrixReLU A_int)))
    (fun τ => ¬ Alg8LayerCryptoCheats p prm P_A A_int τ) _ _
    (fun x₂ τ₂ x₃ hx₃ => ((pureSpanCheckReduction_outputOn_iff _ _ _ _ _ _ _).mp hx₃).1)
    (fun τ₁ out hvo => alg8LayerReduction_outputOn_inGSpan_iff p prm P_A τ₁ out hvo)
    (fun P₁ => alg8LayerReduction_sound_noncompressing_idealization p hp2 hr prm hbind
      P_A A_int hPA hA_sym P₁)
    (fun out hnospan {β} Q => by
      have hn : ∀ a : Fin (2 ^ (ℓn + ℓk)) → ZMod p, out.pY ≠ vectorCommit prm.g a :=
        fun a ha => hnospan ⟨a, ha⟩
      have h := pureSpanCheckReduction_sound_of_not_in_span (F := ZMod p) (G := G) (ℓn + ℓk)
        (fun _ => prm.g) (fun out : Alg8OutStmt G => out.pY)
        (fun wit : Alg8OutWit ℓn ℓk =>
          matrixFlatFun (matrixIntCast p (Matrix.of fun i j => |wit.aInt i j|)))
        out hn Q
      simpa only [ZMod.card] using h)
    P_strat

/-- **Unconditional non-compressing idealization of full `repairedAlgorithm8Reduction`**. -/
theorem repairedAlgorithm8Reduction_sound_noncompressing_idealization {ℓn ℓk r : ℕ} (p : ℕ)
    [hp : Fact p.Prime] (hp2 : 2 < p) (hr : 2 ^ r - 1 ≤ (p - 1) / 2)
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params ℓn ℓk r G) (hbind : prm.NonCompressingInjective p)
    (A_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (hA_sym : ∀ i j, A_int i j ∈ symmetricResidueSet p)
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (repairedAlgorithm8Spec ℓn ℓk r p G) α)) :
    (World.plain.eval
        ((repairedAlgorithm8Reduction p prm).verifier.execute () P_strat)).toOuterMeasure
        {ex | ex.transcript.1 = matrixCommit prm.g (matrixIntCast p A_int) ∧
          (∃ out, ex.output = some out ∧
            out.pB ≠ matrixCommit prm.g (matrixIntCast p (matrixReLU A_int))) ∧
          ¬ Alg8LayerCryptoCheats p prm (matrixCommit prm.g (matrixIntCast p A_int)) A_int
              (Spec.Transcript.split (alg8LayerSpec ℓn ℓk r p G)
                (pureSpanSpec (ZMod p) G (ℓn + ℓk)) ex.transcript.2).1} ≤
      ((max (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk) * r)) (2 ^ (ℓn + ℓk) + 1) : ℕ) : ℝ≥0∞) /
          (p - 1 : ℕ) +
        (((ℓn + ℓk : ℕ) : ℝ≥0∞) / p + (ℓn + ℓk : ℕ) * ((3 : ℝ≥0∞) / p)) +
        ((4 * (ℓn + ℓk) : ℕ) : ℝ≥0∞) / (p - 1 : ℕ) := by
  let V₀ := (alg8InitSend p prm).verifier
  let V₁ := (repairedAlg8LayerReduction p prm).verifier
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  change (plainLaw (P_strat >>= runStrategy _ (V₀.append V₁).samplers)).toOuterMeasure _ ≤ _
  rw [Verifier.plainLaw_run_append V₀ V₁]
  have hV₀ :
      plainLaw ((ProverStrategy.split [.prover G (OracleInterface.full G)]
          (repairedAlg8LayerSpec ℓn ℓk r p G) ·) <$> P_strat >>= runStrategy _ V₀.samplers) =
        (plainLaw P_strat).bind fun st0 =>
          (plainLaw (ProverStrategy.split _ _ st0)).bind fun (P_A, k0) =>
            PMF.pure ((P_A, ()), k0) := by
    simp only [runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_map,
      _root_.PMF.pure_bind, _root_.PMF.bind_map]
    rfl
  rw [hV₀]
  simp only [_root_.PMF.bind_bind, _root_.PMF.pure_bind]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun st0 => ?_
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun (P_A, kIn) => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hPA : P_A = matrixCommit prm.g (matrixIntCast p A_int)
  · have hsnd := repairedAlg8LayerReduction_sound_noncompressing_idealization p hp2 hr prm hbind
      P_A A_int hPA hA_sym (pure kIn)
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, plainLaw_bind, plainLaw_pure,
      _root_.PMF.pure_bind] at hsnd
    refine le_trans (MeasureTheory.measure_mono fun ex hev => ?_) hsnd
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Execution.output, Execution.transcript]
      at hev ⊢
    obtain ⟨_, ⟨out, hout, hbad⟩, hnocheat⟩ := hev
    have hcons : ∀ τ,
        (repairedAlgorithm8Reduction p prm).verifier.outputOn ()
            (Spec.Transcript.append [.prover G (OracleInterface.full G)]
              (repairedAlg8LayerSpec ℓn ℓk r p G) (P_A, ()) τ) =
          (repairedAlg8LayerReduction p prm).verifier.outputOn P_A τ := fun τ => by
      dsimp only [repairedAlgorithm8Reduction, Reduction.append]
      rw [outputOn_append, Spec.Transcript.split_append]
      have hq0 : (alg8InitSend p prm).verifier.outputOn () (P_A, ()) = some P_A := rfl
      rw [hq0, Option.bind_some]
    rw [hcons ex.1] at hout
    rw [← hPA] at hnocheat
    exact ⟨⟨out, hout, hbad⟩, hnocheat⟩
  · refine (MeasureTheory.measure_mono (t := ∅) fun ex hev => ?_).trans (by simp)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hev
    exact hPA hev.1


/-- Project an accepting output of `repairedAlg1LayerReduction` onto the inner `alg1LayerReduction`
transcript prefix. -/
theorem repairedAlg1LayerReduction_outputOn_inner {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (st : G × G) (τ : Spec.Transcript (repairedAlg1LayerSpec ℓn ℓm ℓk s t p G))
    (out : Alg1OutStmt G)
    (hout : (repairedAlg1LayerReduction p prm).verifier.outputOn st τ = some out) :
    (alg1LayerReduction p prm).verifier.outputOn st
      (Spec.Transcript.split (alg1LayerSpec ℓn ℓm ℓk s t p G)
        (alg1SpanTailSpec ℓn ℓk p G) τ).1 = some out := by
  dsimp only [repairedAlg1LayerReduction, Reduction.append] at hout
  rw [outputOn_append, Option.bind_eq_some_iff] at hout
  obtain ⟨out₀, hout₀, htail⟩ := hout
  rw [alg1SpanTailReduction_outputOn_iff] at htail
  rw [← htail.1] at hout₀
  exact hout₀

/-- Project an accepting output of `repairedAlg8LayerReduction` onto the inner `alg8LayerReduction`
transcript prefix. -/
theorem repairedAlg8LayerReduction_outputOn_inner {ℓn ℓk r : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (st : G) (τ : Spec.Transcript (repairedAlg8LayerSpec ℓn ℓk r p G))
    (out : Alg8OutStmt G)
    (hout : (repairedAlg8LayerReduction p prm).verifier.outputOn st τ = some out) :
    (alg8LayerReduction p prm).verifier.outputOn st
      (Spec.Transcript.split (alg8LayerSpec ℓn ℓk r p G)
        (pureSpanSpec (ZMod p) G (ℓn + ℓk)) τ).1 = some out := by
  dsimp only [repairedAlg8LayerReduction, Reduction.append] at hout
  rw [outputOn_append, Option.bind_eq_some_iff] at hout
  obtain ⟨out₀, hout₀, htail⟩ := hout
  rw [pureSpanCheckReduction_outputOn_iff] at htail
  rw [← htail.1] at hout₀
  exact hout₀

end Papers.arxiv_2505_17623
