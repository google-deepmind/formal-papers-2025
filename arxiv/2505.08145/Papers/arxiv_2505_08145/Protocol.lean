module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Carlo
   Fischione, "A Generalized Hierarchical Federated Learning Framework with Theoretical
   Guarantees", arXiv:2505.08145 (v2), https://arxiv.org/abs/2505.08145v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_08145.Algorithm
public import Papers.arxiv_2505_08145.Quantization

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multi-Layer QMLHFL Protocol, Nested Randomness, and Eq. (42)

This module formalizes the recursive multi-layer randomness spaces, product probability measures,
`N`-layer QMLHFL execution protocol (Algorithm 1), dataset-size-weighted variant (Remark 1),
gradient evaluation complexity (Remark 2), and homogeneous nested gradient-sum identity (Eq. 42)
for `arXiv:2505.08145v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08145.BlockNoise`, `StepNoise`, `RoundNoise`, `blockNoiseMeasure`,
  `stepNoiseMeasure`, `roundNoiseMeasure`, `blockNoiseZeroEquiv`, `blockNoiseSuccEquiv`,
  `stepNoiseEquiv`, `roundNoiseEquiv`: recursive layer-wise sample spaces, product probability
  measures, and measure-preserving measurable equivalences.
* `Papers.arxiv_2505_08145.localStep`, `nodeBlock`, `aggStep`, `qmlhflRound`, `qmlhflState`,
  `qmlhflFinal`: exact execution of Algorithm 1 across local updates, nested edge aggregations, and
  global cloud rounds.
* `Papers.arxiv_2505_08145.weightedNodeBlock`, `weightedAggStep`, `weightedQmlhflRound`,
  `weightedQmlhflRound_const_eq`: dataset-size-weighted protocol extension (Remark 1) and its
  reduction to `qmlhflRound` under equal local sample counts.
* `Papers.arxiv_2505_08145.nodeBlockGradEvals`, `roundGradEvals`, `roundGradEvals_eq`:
  per-node and per-round gradient evaluation counts (Remark 2).
* `Papers.arxiv_2505_08145.nestedGradUpdate`, `homogBlockUpdate`, `homogNestedGradUpdate`,
  `nodeBlock_sub_eq_sum_steps`, `qmlhflRound_eq_sub_smul_homogNestedGradUpdate`,
  `qmlhflRound_qsgd_eq_sub_smul_homogNestedGradUpdate`: telescoping nested update decomposition and
  Eq. (42) homogeneous representation with instantiation to `qsgdQuantizer`.

## Source correspondence

* Section III.A (`Algorithm`, Algorithm 1, Eqs. (7)–(11)):
  `BlockNoise`, `StepNoise`, `RoundNoise`, `localStep`, `nodeBlock`, `aggStep`, `qmlhflRound`,
  `qmlhflState`, `qmlhflFinal`.
* Section III.A Remark 1 (dataset-size-weighted algorithm): `weightedNodeBlock`, `weightedAggStep`,
  `weightedQmlhflRound`, `weightedQmlhflRound_const_eq`.
* Section III.A Remark 2 (gradient computation complexity): `nodeBlockGradEvals`,
  `nodeBlockGradEvals_eq`, `roundGradEvals`, `roundGradEvals_eq`.
* Appendix A (`Proof of Theorem 1`, Eq. (42)): `nestedGradUpdate`, `nodeBlock_sub_eq_sum_steps`,
  `homogBlockUpdate`, `homogNestedGradUpdate`, `qmlhflRound_eq_sub_smul_homogNestedGradUpdate`,
  `qmlhflRound_qsgd_eq_sub_smul_homogNestedGradUpdate`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_08145

open MeasureTheory
open scoped BigOperators

universe u

/-! ### Recursive Multi-Layer Randomness and Product Probability Measures -/

section MultiLayerRandomness

noncomputable section

variable {N : ℕ} (H : Hierarchy.{u} N) (τ : Fin N → ℕ) (R_g : Type u) (R_q : Fin N → Type u)

/-- Recursive intra-block sample space for executing one complete layer-`k` block (`k < N`) on a
node at layer `k`. At device layer `0`, this is `τ 0` mini-batch draws in `R_g`; at layer `k + 1`,
it is `τ (k + 1)` child-block and quantization-randomness pairs. -/
def BlockNoise : (k : ℕ) → k < N → Type u
  | 0, h0 => LoopSample R_g (τ ⟨0, h0⟩)
  | k + 1, hk =>
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    LoopSample
      ((H.Node k'.castSucc → BlockNoise k k'.isLt) × (H.Node k'.castSucc → R_q k'))
      (τ ⟨k + 1, hk⟩)

/-- Sample space for a single aggregation step at layer `k : Fin N`, pairing each layer-`k` child's
nested block randomness with its quantization randomness. -/
def StepNoise (k : Fin N) : Type u :=
  (H.Node k.castSucc → BlockNoise H τ R_g R_q k.val k.isLt) × (H.Node k.castSucc → R_q k)

/-- Sample space for one global QMLHFL communication round across an `N`-layer hierarchy
(`0 < N`). -/
def RoundNoise (hN : 0 < N) : Type u :=
  StepNoise H τ R_g R_q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩

variable [MeasurableSpace R_g] [∀ n, MeasurableSpace (R_q n)]

/-- Recursive product `MeasurableSpace` structure on `BlockNoise H τ R_g R_q k hk`. -/
@[instance_reducible]
def measurableSpaceBlockNoise :
    (k : ℕ) → (hk : k < N) → MeasurableSpace (BlockNoise H τ R_g R_q k hk)
  | 0, h0 => @MeasurableSpace.pi (Fin (τ ⟨0, h0⟩)) (fun _ ↦ R_g) (fun _ ↦ inferInstance)
  | k + 1, hk =>
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    let mLeft := @MeasurableSpace.pi (H.Node k'.castSucc) _
      (fun _ ↦ measurableSpaceBlockNoise k k'.isLt)
    let mRight := @MeasurableSpace.pi (H.Node k'.castSucc) _ (fun _ ↦ inferInstance)
    @MeasurableSpace.pi (Fin (τ ⟨k + 1, hk⟩)) _
      (fun _ ↦ @Prod.instMeasurableSpace _ _ mLeft mRight)

instance instMeasurableSpaceBlockNoise (k : ℕ) (hk : k < N) :
    MeasurableSpace (BlockNoise H τ R_g R_q k hk) :=
  measurableSpaceBlockNoise H τ R_g R_q k hk

/-- Product `MeasurableSpace` structure on `StepNoise H τ R_g R_q k`. -/
@[instance_reducible]
def measurableSpaceStepNoise (k : Fin N) : MeasurableSpace (StepNoise H τ R_g R_q k) :=
  let mLeft := @MeasurableSpace.pi (H.Node k.castSucc) _
    (fun _ ↦ measurableSpaceBlockNoise H τ R_g R_q k.val k.isLt)
  let mRight := @MeasurableSpace.pi (H.Node k.castSucc) _ (fun _ ↦ inferInstance)
  @Prod.instMeasurableSpace _ _ mLeft mRight

instance instMeasurableSpaceStepNoise (k : Fin N) :
    MeasurableSpace (StepNoise H τ R_g R_q k) :=
  measurableSpaceStepNoise H τ R_g R_q k

/-- Product `MeasurableSpace` structure on `RoundNoise H τ R_g R_q hN`. -/
@[instance_reducible]
def measurableSpaceRoundNoise (hN : 0 < N) : MeasurableSpace (RoundNoise H τ R_g R_q hN) :=
  measurableSpaceStepNoise H τ R_g R_q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩

instance instMeasurableSpaceRoundNoise (hN : 0 < N) :
    MeasurableSpace (RoundNoise H τ R_g R_q hN) :=
  measurableSpaceRoundNoise H τ R_g R_q hN

variable {R_g R_q}

/-- Recursive product measure on `BlockNoise H τ R_g R_q k hk` induced by gradient-noise measure
`μ_g` and layer-wise quantizer-noise measures `μ_q`. -/
def blockNoiseMeasure (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n)) :
    (k : ℕ) → (hk : k < N) → Measure (BlockNoise H τ R_g R_q k hk)
  | 0, h0 => @loopSampleMeasure R_g _ μ_g (τ ⟨0, h0⟩)
  | k + 1, hk =>
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    let mPrev := measurableSpaceBlockNoise H τ R_g R_q k k'.isLt
    let mLeft := @MeasurableSpace.pi (H.Node k'.castSucc) _ (fun _ ↦ mPrev)
    let mRight := @MeasurableSpace.pi (H.Node k'.castSucc) _ (fun _ ↦ inferInstance)
    let mStep := @Prod.instMeasurableSpace _ _ mLeft mRight
    let νPrev := blockNoiseMeasure μ_g μ_q k k'.isLt
    let νLeft := @Measure.pi (H.Node k'.castSucc) _ _ (fun _ ↦ mPrev) (fun _ ↦ νPrev)
    let νRight := @Measure.pi (H.Node k'.castSucc) _ _ (fun _ ↦ inferInstance) (fun _ ↦ μ_q k')
    @Measure.pi (Fin (τ ⟨k + 1, hk⟩)) _ _ (fun _ ↦ mStep)
      (fun _ ↦ @Measure.prod _ _ mLeft mRight νLeft νRight)

/-- Product measure on `StepNoise H τ R_g R_q k`. -/
def stepNoiseMeasure (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n)) (k : Fin N) :
    Measure (StepNoise H τ R_g R_q k) :=
  (Measure.pi fun _ : H.Node k.castSucc ↦
      blockNoiseMeasure H τ μ_g μ_q k.val k.isLt).prod
    (Measure.pi fun _ : H.Node k.castSucc ↦ μ_q k)

/-- Product probability measure on `RoundNoise H τ R_g R_q hN` for one global round. -/
def roundNoiseMeasure (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n)) (hN : 0 < N) :
    Measure (RoundNoise H τ R_g R_q hN) :=
  stepNoiseMeasure H τ μ_g μ_q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩

instance instIsProbabilityMeasureBlockNoiseMeasure (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))
    [IsProbabilityMeasure μ_g] [∀ n, IsProbabilityMeasure (μ_q n)] :
    ∀ (k : ℕ) (hk : k < N), IsProbabilityMeasure (blockNoiseMeasure H τ μ_g μ_q k hk)
  | 0, h0 => instIsProbabilityMeasureLoopSampleMeasure μ_g (τ ⟨0, h0⟩)
  | k + 1, hk =>
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    have hPrev := instIsProbabilityMeasureBlockNoiseMeasure μ_g μ_q k k'.isLt
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦
      @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _
        (@Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦ hPrev)
        (@Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦ inferInstance)

instance instIsProbabilityMeasureStepNoiseMeasure (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))
    [IsProbabilityMeasure μ_g] [∀ n, IsProbabilityMeasure (μ_q n)] (k : Fin N) :
    IsProbabilityMeasure (stepNoiseMeasure H τ μ_g μ_q k) :=
  @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _
    (@Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦ inferInstance)
    (@Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦ inferInstance)

instance instIsProbabilityMeasureRoundNoiseMeasure (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))
    [IsProbabilityMeasure μ_g] [∀ n, IsProbabilityMeasure (μ_q n)] (hN : 0 < N) :
    IsProbabilityMeasure (roundNoiseMeasure H τ μ_g μ_q hN) :=
  instIsProbabilityMeasureStepNoiseMeasure H τ μ_g μ_q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩

variable (R_g R_q)

/-- Canonical measurable equivalence identifying layer-`0` `BlockNoise` with
`LoopSample R_g (τ ⟨0, h0⟩)`. -/
def blockNoiseZeroEquiv (h0 : 0 < N) :
    BlockNoise H τ R_g R_q 0 h0 ≃ᵐ LoopSample R_g (τ ⟨0, h0⟩) :=
  ⟨⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩, measurable_id, measurable_id⟩

/-- Canonical measurable equivalence identifying layer-`(k + 1)` `BlockNoise` with
`LoopSample (StepNoise H τ R_g R_q ⟨k, _⟩) (τ ⟨k + 1, hk⟩)`. -/
def blockNoiseSuccEquiv {k : ℕ} (hk : k + 1 < N) :
    BlockNoise H τ R_g R_q (k + 1) hk ≃ᵐ
      LoopSample (StepNoise H τ R_g R_q ⟨k, Nat.lt_of_succ_lt hk⟩) (τ ⟨k + 1, hk⟩) :=
  ⟨⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩, measurable_id, measurable_id⟩

/-- Canonical measurable equivalence exposing `StepNoise H τ R_g R_q k` as the product of child
`BlockNoise` profiles and layer-`k` quantizer randomness profiles. -/
def stepNoiseEquiv (k : Fin N) :
    StepNoise H τ R_g R_q k ≃ᵐ
      (H.Node k.castSucc → BlockNoise H τ R_g R_q k.val k.isLt) × (H.Node k.castSucc → R_q k) :=
  ⟨⟨@id (StepNoise H τ R_g R_q k), id, fun _ ↦ rfl, fun _ ↦ rfl⟩, measurable_id, measurable_id⟩

/-- Canonical measurable equivalence identifying `RoundNoise H τ R_g R_q hN` with
`StepNoise H τ R_g R_q ⟨N - 1, _⟩`. -/
def roundNoiseEquiv (hN : 0 < N) :
    RoundNoise H τ R_g R_q hN ≃ᵐ StepNoise H τ R_g R_q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ :=
  ⟨⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩, measurable_id, measurable_id⟩

variable {R_g R_q}

/-- `blockNoiseZeroEquiv` is measure preserving from `blockNoiseMeasure ... 0 h0` to
`loopSampleMeasure μ_g (τ ⟨0, h0⟩)`. -/
theorem measurePreserving_blockNoiseZeroEquiv (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))
    (h0 : 0 < N) :
    MeasurePreserving (blockNoiseZeroEquiv H τ R_g R_q h0)
      (blockNoiseMeasure H τ μ_g μ_q 0 h0) (loopSampleMeasure μ_g (τ ⟨0, h0⟩)) :=
  MeasurePreserving.id _

/-- `blockNoiseSuccEquiv` is measure preserving from `blockNoiseMeasure ... (k + 1) hk` to
`loopSampleMeasure (stepNoiseMeasure H τ μ_g μ_q ⟨k, _⟩) (τ ⟨k + 1, hk⟩)`. -/
theorem measurePreserving_blockNoiseSuccEquiv (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))
    {k : ℕ} (hk : k + 1 < N) :
    MeasurePreserving (blockNoiseSuccEquiv H τ R_g R_q hk)
      (blockNoiseMeasure H τ μ_g μ_q (k + 1) hk)
      (loopSampleMeasure (stepNoiseMeasure H τ μ_g μ_q ⟨k, Nat.lt_of_succ_lt hk⟩)
        (τ ⟨k + 1, hk⟩)) :=
  ⟨(blockNoiseSuccEquiv H τ R_g R_q hk).measurable, Measure.ext fun s hs ↦ by
    rw [Measure.map_apply (blockNoiseSuccEquiv H τ R_g R_q hk).measurable hs]; rfl⟩

/-- `stepNoiseEquiv` is measure preserving from `stepNoiseMeasure H τ μ_g μ_q k` to the product
of child `blockNoiseMeasure` and `μ_q k` product measures. -/
theorem measurePreserving_stepNoiseEquiv (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))
    (k : Fin N) :
    MeasurePreserving (stepNoiseEquiv H τ R_g R_q k) (stepNoiseMeasure H τ μ_g μ_q k)
      ((Measure.pi fun _ : H.Node k.castSucc ↦ blockNoiseMeasure H τ μ_g μ_q k.val k.isLt).prod
        (Measure.pi fun _ : H.Node k.castSucc ↦ μ_q k)) :=
  ⟨(stepNoiseEquiv H τ R_g R_q k).measurable, Measure.ext fun s hs ↦ by
    rw [Measure.map_apply (stepNoiseEquiv H τ R_g R_q k).measurable hs]; rfl⟩

/-- Marginal measure preservation for the child-block-noise component of `stepNoiseEquiv`. -/
theorem measurePreserving_stepNoiseEquiv_fst (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))
    [∀ n, IsProbabilityMeasure (μ_q n)] (k : Fin N) :
    MeasurePreserving (fun η ↦ (stepNoiseEquiv H τ R_g R_q k η).1)
      (stepNoiseMeasure H τ μ_g μ_q k)
      (Measure.pi fun _ : H.Node k.castSucc ↦ blockNoiseMeasure H τ μ_g μ_q k.val k.isLt) :=
  MeasurePreserving.comp measurePreserving_fst (measurePreserving_stepNoiseEquiv H τ μ_g μ_q k)

/-- Marginal measure preservation for the quantizer-noise component of `stepNoiseEquiv`. -/
theorem measurePreserving_stepNoiseEquiv_snd (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))
    [IsProbabilityMeasure μ_g] [∀ n, IsProbabilityMeasure (μ_q n)] (k : Fin N) :
    MeasurePreserving (fun η ↦ (stepNoiseEquiv H τ R_g R_q k η).2)
      (stepNoiseMeasure H τ μ_g μ_q k) (Measure.pi fun _ : H.Node k.castSucc ↦ μ_q k) :=
  MeasurePreserving.comp measurePreserving_snd (measurePreserving_stepNoiseEquiv H τ μ_g μ_q k)

/-- `roundNoiseEquiv` is measure preserving from `roundNoiseMeasure H τ μ_g μ_q hN` to
`stepNoiseMeasure H τ μ_g μ_q ⟨N - 1, _⟩`. -/
theorem measurePreserving_roundNoiseEquiv (μ_g : Measure R_g) (μ_q : ∀ n, Measure (R_q n))
    (hN : 0 < N) :
    MeasurePreserving (roundNoiseEquiv H τ R_g R_q hN) (roundNoiseMeasure H τ μ_g μ_q hN)
      (stepNoiseMeasure H τ μ_g μ_q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) :=
  ⟨(roundNoiseEquiv H τ R_g R_q hN).measurable, Measure.ext fun s hs ↦ by
    rw [Measure.map_apply (roundNoiseEquiv H τ R_g R_q hN).measurable hs]; rfl⟩

end

end MultiLayerRandomness

/-! ### Algorithm 1 Protocol Execution and Dataset-Size-Weighted Variant -/

section ProtocolExecution

noncomputable section

/-- Unique cloud node viewed at layer `(⟨N - 1, _⟩ : Fin N).succ` for `0 < N`. -/
def topCloud {N : ℕ} (H : Hierarchy.{u} N) (hN : 0 < N) :
    H.Node (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).succ :=
  (Fin.ext (Nat.sub_add_cancel hN).symm :
    Fin.last N = (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).succ) ▸ H.cloud

theorem topCloud_def {N : ℕ} (H : Hierarchy.{u} N) (hN : 0 < N) :
    topCloud H hN =
      (Fin.ext (Nat.sub_add_cancel hN).symm :
        Fin.last N = (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).succ) ▸ H.cloud := by rfl

private theorem node_cast_eq_cloud {N : ℕ} (H : Hierarchy.{u} N) {m : Fin (N + 1)}
    (hm : m = Fin.last N) (u : H.Node m) : u = hm.symm ▸ H.cloud := by
  subst hm; exact H.eq_cloud u

/-- Every node at layer `(⟨N - 1, _⟩ : Fin N).succ` equals `topCloud H hN`. -/
theorem eq_topCloud {N : ℕ} (H : Hierarchy.{u} N) (hN : 0 < N)
    (u : H.Node (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).succ) : u = topCloud H hN :=
  node_cast_eq_cloud H (Fin.ext (Nat.sub_add_cancel hN)) u

/-- Every layer-`(N - 1)` server is a child of `topCloud H hN`. -/
@[simp] theorem children_topCloud {N : ℕ} (H : Hierarchy.{u} N) (hN : 0 < N) :
    H.children ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN) = Finset.univ := by
  ext v; simp only [Hierarchy.mem_children_iff, Finset.mem_univ, iff_true]
  exact eq_topCloud H hN (H.parent ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ v)

private theorem cast_node_eval {N : ℕ} (H : Hierarchy.{u} N) {α : Type*}
    (f : ∀ m : Fin (N + 1), H.Node m → α) {m₁ m₂ : Fin (N + 1)}
    (hm : m₁ = m₂) (u : H.Node m₁) : f m₂ (hm ▸ u) = f m₁ u := by
  subst hm; rfl

/-- The device count under `topCloud H hN` equals `H.totalDevices`. -/
@[simp] theorem deviceCount_topCloud {N : ℕ} (H : Hierarchy.{u} N) (hN : 0 < N) :
    H.deviceCount (topCloud H hN) = H.totalDevices := by
  have hm : Fin.last N = (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).succ :=
    Fin.ext (Nat.sub_add_cancel hN).symm
  rw [topCloud_def, cast_node_eval H (fun _ u ↦ H.deviceCount u) hm H.cloud, H.deviceCount_cloud]

/-- The subtree sample count under `topCloud H hN` equals `H.totalSamples sampleSize`. -/
@[simp] theorem subtreeSamples_topCloud {N : ℕ} (H : Hierarchy.{u} N) (sampleSize : H.Node 0 → ℕ)
    (hN : 0 < N) : H.subtreeSamples sampleSize (topCloud H hN) = H.totalSamples sampleSize := by
  have hm : Fin.last N = (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).succ :=
    Fin.ext (Nat.sub_add_cancel hN).symm
  rw [topCloud_def, cast_node_eval H (fun _ u ↦ H.subtreeSamples sampleSize u) hm H.cloud,
    H.subtreeSamples_cloud]

variable {N d : ℕ} (H : Hierarchy.{u} N) (τ : Fin N → ℕ) (μ : ℝ)
  {R_g : Type u} [MeasurableSpace R_g] {R_q : Fin N → Type u} [∀ n, MeasurableSpace (R_q n)]
  (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
  (Q : ∀ n : Fin N, R_q n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

omit [MeasurableSpace R_g] in
/-- Single local SGD step `w ↦ w - μ • g_loc i w r` at device `i` (Eq. (7)). -/
def localStep (i : H.Node 0) (r : R_g) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  w - μ • g_loc i w r

omit [MeasurableSpace R_g] in
theorem localStep_def : localStep H μ g_loc = fun i r w ↦ w - μ • g_loc i w r := (rfl)

omit [MeasurableSpace R_g] in
@[simp] theorem localStep_apply (i : H.Node 0) (r : R_g) (w : EuclideanSpace ℝ (Fin d)) :
    localStep H μ g_loc i r w = w - μ • g_loc i w r := (rfl)

/-- Recursive intra-layer block transition `nodeBlock` at layer `k < N` and node `u`: runs `τ 0`
local SGD steps at layer `0`, and `τ (k + 1)` nested quantized aggregation steps at layer `k + 1`
(Algorithm 1, Eqs. (7)–(9)). -/
def nodeBlock :
    (k : ℕ) → (hk : k < N) → H.Node ⟨k, Nat.lt_succ_of_lt hk⟩ →
      BlockNoise H τ R_g R_q k hk → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0, h0, i, ω, w => runLoopSteps (localStep H μ g_loc i) (τ ⟨0, h0⟩) ω w
  | k + 1, hk, u, ω, w =>
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    let step : StepNoise H τ R_g R_q k' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun η x ↦ x + ∑ v ∈ H.children k' u,
        ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) •
          Q k' (η.2 v) (nodeBlock k k'.isLt v (η.1 v) x - x)
    runLoopSteps step (τ ⟨k + 1, hk⟩) ω w

/-- One quantized aggregation step at layer `k : Fin N` for server `u : H.Node k.succ`
(Eqs. (8) and (10)). -/
def aggStep (k : Fin N) (u : H.Node k.succ) (η : StepNoise H τ R_g R_q k)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + ∑ v ∈ H.children k u,
    ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) •
      Q k ((stepNoiseEquiv H τ R_g R_q k η).2 v)
        (nodeBlock H τ μ g_loc Q k.val k.isLt v ((stepNoiseEquiv H τ R_g R_q k η).1 v) x - x)

@[simp] theorem nodeBlock_zero (h0 : 0 < N) (i : H.Node 0) (ω : BlockNoise H τ R_g R_q 0 h0)
    (w : EuclideanSpace ℝ (Fin d)) :
    nodeBlock H τ μ g_loc Q 0 h0 i ω w =
      runLoopSteps (localStep H μ g_loc i) (τ ⟨0, h0⟩)
        (blockNoiseZeroEquiv H τ R_g R_q h0 ω) w := (rfl)

@[simp] theorem nodeBlock_succ {k : ℕ} (hk : k + 1 < N)
    (u : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).succ)
    (ω : BlockNoise H τ R_g R_q (k + 1) hk) (w : EuclideanSpace ℝ (Fin d)) :
    nodeBlock H τ μ g_loc Q (k + 1) hk u ω w =
      runLoopSteps (aggStep H τ μ g_loc Q ⟨k, Nat.lt_of_succ_lt hk⟩ u) (τ ⟨k + 1, hk⟩)
        (blockNoiseSuccEquiv H τ R_g R_q hk ω) w := (rfl)

theorem aggStep_def (k : Fin N) (u : H.Node k.succ) :
    aggStep H τ μ g_loc Q k u = fun η x ↦ x + ∑ v ∈ H.children k u,
      ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) •
        Q k ((stepNoiseEquiv H τ R_g R_q k η).2 v) (nodeBlock H τ μ g_loc Q k.val k.isLt v
          ((stepNoiseEquiv H τ R_g R_q k η).1 v) x - x) := (rfl)

@[simp] theorem aggStep_apply (k : Fin N) (u : H.Node k.succ) (η : StepNoise H τ R_g R_q k)
    (x : EuclideanSpace ℝ (Fin d)) :
    aggStep H τ μ g_loc Q k u η x = x + ∑ v ∈ H.children k u,
      ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) •
        Q k ((stepNoiseEquiv H τ R_g R_q k η).2 v) (nodeBlock H τ μ g_loc Q k.val k.isLt v
          ((stepNoiseEquiv H τ R_g R_q k η).1 v) x - x) := (rfl)

/-- One complete global communication round of `N`-layer QMLHFL (Eqs. (10) and (11)). -/
def qmlhflRound (hN : 0 < N) (η : RoundNoise H τ R_g R_q hN)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  aggStep H τ μ g_loc Q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN)
    (roundNoiseEquiv H τ R_g R_q hN η) w

theorem qmlhflRound_def (hN : 0 < N) :
    qmlhflRound H τ μ g_loc Q hN = fun η w ↦ aggStep H τ μ g_loc Q
      ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN)
      (roundNoiseEquiv H τ R_g R_q hN η) w := (rfl)

@[simp] theorem qmlhflRound_apply (hN : 0 < N) (η : RoundNoise H τ R_g R_q hN)
    (w : EuclideanSpace ℝ (Fin d)) :
    qmlhflRound H τ μ g_loc Q hN η w = aggStep H τ μ g_loc Q
      ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN)
      (roundNoiseEquiv H τ R_g R_q hN η) w := (rfl)

/-- Expanded cloud-layer sum formula for `qmlhflRound` over all layer-`(N - 1)` edge servers with
device-fraction weights `H.deviceCount u / H.totalDevices`. -/
theorem qmlhflRound_eq_sum (hN : 0 < N) (η : RoundNoise H τ R_g R_q hN)
    (w : EuclideanSpace ℝ (Fin d)) :
    qmlhflRound H τ μ g_loc Q hN η w =
      w + ∑ u : H.Node (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).castSucc,
        ((H.deviceCount u : ℝ) / (H.totalDevices : ℝ)) •
          Q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
            ((stepNoiseEquiv H τ R_g R_q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
              (roundNoiseEquiv H τ R_g R_q hN η)).2 u)
            (nodeBlock H τ μ g_loc Q (N - 1) (Nat.sub_lt hN zero_lt_one) u
              ((stepNoiseEquiv H τ R_g R_q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
                (roundNoiseEquiv H τ R_g R_q hN η)).1 u) w - w) := by
  simp only [qmlhflRound_apply, aggStep_apply, children_topCloud, deviceCount_topCloud]

/-- Global model trajectory `w_t` after `t ≤ T` QMLHFL communication rounds along round sample
sequence `ξ : LoopSample (RoundNoise ...) T` starting from `w₀`. -/
def qmlhflState (hN : 0 < N) {T : ℕ} (t : ℕ) (ht : t ≤ T)
    (ξ : LoopSample (RoundNoise H τ R_g R_q hN) T) (w₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  loopIntermediate (qmlhflRound H τ μ g_loc Q hN) t ht ξ w₀

/-- Final global model `w_T` after `T` QMLHFL communication rounds starting from `w₀`. -/
def qmlhflFinal (hN : 0 < N) (T : ℕ) (ξ : LoopSample (RoundNoise H τ R_g R_q hN) T)
    (w₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  runLoopSteps (qmlhflRound H τ μ g_loc Q hN) T ξ w₀

theorem qmlhflState_def (hN : 0 < N) {T : ℕ} (t : ℕ) (ht : t ≤ T)
    (ξ : LoopSample (RoundNoise H τ R_g R_q hN) T) (w₀ : EuclideanSpace ℝ (Fin d)) :
    qmlhflState H τ μ g_loc Q hN t ht ξ w₀ = loopIntermediate (qmlhflRound H τ μ g_loc Q hN)
      t ht ξ w₀ := (rfl)

theorem qmlhflFinal_def (hN : 0 < N) (T : ℕ) (ξ : LoopSample (RoundNoise H τ R_g R_q hN) T)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    qmlhflFinal H τ μ g_loc Q hN T ξ w₀ = runLoopSteps (qmlhflRound H τ μ g_loc Q hN)
      T ξ w₀ := (rfl)

@[simp] theorem qmlhflState_zero (hN : 0 < N) {T : ℕ}
    (ξ : LoopSample (RoundNoise H τ R_g R_q hN) T) (w₀ : EuclideanSpace ℝ (Fin d)) :
    qmlhflState H τ μ g_loc Q hN 0 (Nat.zero_le T) ξ w₀ = w₀ := (rfl)

@[simp] theorem qmlhflState_succ (hN : 0 < N) {T t : ℕ} (ht : t < T)
    (ξ : LoopSample (RoundNoise H τ R_g R_q hN) T) (w₀ : EuclideanSpace ℝ (Fin d)) :
    qmlhflState H τ μ g_loc Q hN (t + 1) ht ξ w₀ =
      qmlhflRound H τ μ g_loc Q hN (loopSampleStepAt t ht ξ)
        (qmlhflState H τ μ g_loc Q hN t (Nat.le_of_lt ht) ξ w₀) :=
  loopIntermediate_succ (qmlhflRound H τ μ g_loc Q hN) ht ξ w₀

@[simp] theorem qmlhflState_top (hN : 0 < N) (T : ℕ)
    (ξ : LoopSample (RoundNoise H τ R_g R_q hN) T) (w₀ : EuclideanSpace ℝ (Fin d)) :
    qmlhflState H τ μ g_loc Q hN T le_rfl ξ w₀ = qmlhflFinal H τ μ g_loc Q hN T ξ w₀ :=
  loopIntermediate_top (qmlhflRound H τ μ g_loc Q hN) ξ w₀

/-- Proof irrelevance of `qmlhflState` in `ht : t ≤ T`. -/
theorem qmlhflState_proof_irrel (hN : 0 < N) {T t : ℕ} (ht₁ ht₂ : t ≤ T)
    (ξ : LoopSample (RoundNoise H τ R_g R_q hN) T) (w₀ : EuclideanSpace ℝ (Fin d)) :
    qmlhflState H τ μ g_loc Q hN t ht₁ ξ w₀ = qmlhflState H τ μ g_loc Q hN t ht₂ ξ w₀ := (rfl)

/-- `qmlhflState` at round `t ≤ T` depends only on the `t`-round prefix of `ξ`. -/
theorem qmlhflState_eq_of_prefix_eq (hN : 0 < N) {T t : ℕ} (ht : t ≤ T)
    {ξ₁ ξ₂ : LoopSample (RoundNoise H τ R_g R_q hN) T}
    (hpref : loopSamplePrefix ht ξ₁ = loopSamplePrefix ht ξ₂) (w₀ : EuclideanSpace ℝ (Fin d)) :
    qmlhflState H τ μ g_loc Q hN t ht ξ₁ w₀ = qmlhflState H τ μ g_loc Q hN t ht ξ₂ w₀ :=
  loopIntermediate_eq_of_prefix_eq (qmlhflRound H τ μ g_loc Q hN) ht hpref w₀

/-- Dataset-size-weighted recursive block execution (Remark 1), replacing device-count ratios by
`H.subtreeSamples sampleSize v / H.subtreeSamples sampleSize u` at every layer `k`. -/
def weightedNodeBlock (sampleSize : H.Node 0 → ℕ) :
    (k : ℕ) → (hk : k < N) → H.Node ⟨k, Nat.lt_succ_of_lt hk⟩ →
      BlockNoise H τ R_g R_q k hk → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0, h0, i, ω, w => runLoopSteps (localStep H μ g_loc i) (τ ⟨0, h0⟩) ω w
  | k + 1, hk, u, ω, w =>
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    let step : StepNoise H τ R_g R_q k' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun η x ↦ x + ∑ v ∈ H.children k' u,
        ((H.subtreeSamples sampleSize v : ℝ) / (H.subtreeSamples sampleSize u : ℝ)) •
          Q k' (η.2 v) (weightedNodeBlock sampleSize k k'.isLt v (η.1 v) x - x)
    runLoopSteps step (τ ⟨k + 1, hk⟩) ω w

/-- Dataset-size-weighted aggregation step at layer `k : Fin N` (Remark 1). -/
def weightedAggStep (sampleSize : H.Node 0 → ℕ) (k : Fin N) (u : H.Node k.succ)
    (η : StepNoise H τ R_g R_q k) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + ∑ v ∈ H.children k u,
    ((H.subtreeSamples sampleSize v : ℝ) / (H.subtreeSamples sampleSize u : ℝ)) •
      Q k ((stepNoiseEquiv H τ R_g R_q k η).2 v)
        (weightedNodeBlock H τ μ g_loc Q sampleSize k.val k.isLt v
          ((stepNoiseEquiv H τ R_g R_q k η).1 v) x - x)

@[simp] theorem weightedNodeBlock_zero (sampleSize : H.Node 0 → ℕ) (h0 : 0 < N) (i : H.Node 0)
    (ω : BlockNoise H τ R_g R_q 0 h0) (w : EuclideanSpace ℝ (Fin d)) :
    weightedNodeBlock H τ μ g_loc Q sampleSize 0 h0 i ω w =
      runLoopSteps (localStep H μ g_loc i) (τ ⟨0, h0⟩)
        (blockNoiseZeroEquiv H τ R_g R_q h0 ω) w := (rfl)

@[simp] theorem weightedNodeBlock_succ (sampleSize : H.Node 0 → ℕ) {k : ℕ} (hk : k + 1 < N)
    (u : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).succ)
    (ω : BlockNoise H τ R_g R_q (k + 1) hk) (w : EuclideanSpace ℝ (Fin d)) :
    weightedNodeBlock H τ μ g_loc Q sampleSize (k + 1) hk u ω w =
      runLoopSteps (weightedAggStep H τ μ g_loc Q sampleSize ⟨k, Nat.lt_of_succ_lt hk⟩ u)
        (τ ⟨k + 1, hk⟩) (blockNoiseSuccEquiv H τ R_g R_q hk ω) w := (rfl)

theorem weightedAggStep_def (sampleSize : H.Node 0 → ℕ) (k : Fin N) (u : H.Node k.succ) :
    weightedAggStep H τ μ g_loc Q sampleSize k u = fun η x ↦ x + ∑ v ∈ H.children k u,
      ((H.subtreeSamples sampleSize v : ℝ) / (H.subtreeSamples sampleSize u : ℝ)) •
        Q k ((stepNoiseEquiv H τ R_g R_q k η).2 v)
          (weightedNodeBlock H τ μ g_loc Q sampleSize k.val k.isLt v
            ((stepNoiseEquiv H τ R_g R_q k η).1 v) x - x) := (rfl)

@[simp] theorem weightedAggStep_apply (sampleSize : H.Node 0 → ℕ) (k : Fin N) (u : H.Node k.succ)
    (η : StepNoise H τ R_g R_q k) (x : EuclideanSpace ℝ (Fin d)) :
    weightedAggStep H τ μ g_loc Q sampleSize k u η x = x + ∑ v ∈ H.children k u,
      ((H.subtreeSamples sampleSize v : ℝ) / (H.subtreeSamples sampleSize u : ℝ)) •
        Q k ((stepNoiseEquiv H τ R_g R_q k η).2 v)
          (weightedNodeBlock H τ μ g_loc Q sampleSize k.val k.isLt v
            ((stepNoiseEquiv H τ R_g R_q k η).1 v) x - x) := (rfl)

/-- Dataset-size-weighted global QMLHFL round (Remark 1). -/
def weightedQmlhflRound (sampleSize : H.Node 0 → ℕ) (hN : 0 < N)
    (η : RoundNoise H τ R_g R_q hN) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  weightedAggStep H τ μ g_loc Q sampleSize ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN)
    (roundNoiseEquiv H τ R_g R_q hN η) w

theorem weightedQmlhflRound_def (sampleSize : H.Node 0 → ℕ) (hN : 0 < N) :
    weightedQmlhflRound H τ μ g_loc Q sampleSize hN = fun η w ↦ weightedAggStep H τ μ g_loc Q
      sampleSize ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN)
      (roundNoiseEquiv H τ R_g R_q hN η) w := (rfl)

@[simp] theorem weightedQmlhflRound_apply (sampleSize : H.Node 0 → ℕ) (hN : 0 < N)
    (η : RoundNoise H τ R_g R_q hN) (w : EuclideanSpace ℝ (Fin d)) :
    weightedQmlhflRound H τ μ g_loc Q sampleSize hN η w = weightedAggStep H τ μ g_loc Q
      sampleSize ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN)
      (roundNoiseEquiv H τ R_g R_q hN η) w := (rfl)

private theorem div_subtreeSamples_const {D : ℕ} (hD : 0 < D)
    {m₁ m₂ : Fin (N + 1)} (v : H.Node m₁) (u : H.Node m₂) :
    (H.subtreeSamples (fun _ ↦ D) v : ℝ) / (H.subtreeSamples (fun _ ↦ D) u : ℝ) =
      (H.deviceCount v : ℝ) / (H.deviceCount u : ℝ) := by
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [H.subtreeSamples_const, H.subtreeSamples_const, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right (H.deviceCount v : ℝ) (H.deviceCount u : ℝ) hDne

/-- When all devices hold equal dataset size `D > 0`, `weightedNodeBlock` coincides with
`nodeBlock`. -/
theorem weightedNodeBlock_const_eq {D : ℕ} (hD : 0 < D) :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩)
      (ω : BlockNoise H τ R_g R_q k hk) (w : EuclideanSpace ℝ (Fin d)),
      weightedNodeBlock H τ μ g_loc Q (fun _ ↦ D) k hk u ω w = nodeBlock H τ μ g_loc Q k hk u ω w
  | 0, _, _, _, _ => rfl
  | k + 1, hk, u, ω, w => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    have hstep : weightedAggStep H τ μ g_loc Q (fun _ ↦ D) k' u = aggStep H τ μ g_loc Q k' u := by
      funext η x; simp only [weightedAggStep_apply, aggStep_apply]
      congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [div_subtreeSamples_const H hD v u, weightedNodeBlock_const_eq hD k k'.isLt v _ x]
    rw [weightedNodeBlock_succ, nodeBlock_succ, hstep]

/-- When all devices hold equal dataset size `D > 0`, `weightedAggStep` coincides with `aggStep`. -/
theorem weightedAggStep_const_eq {D : ℕ} (hD : 0 < D) (k : Fin N) (u : H.Node k.succ)
    (η : StepNoise H τ R_g R_q k) (x : EuclideanSpace ℝ (Fin d)) :
    weightedAggStep H τ μ g_loc Q (fun _ ↦ D) k u η x = aggStep H τ μ g_loc Q k u η x := by
  simp only [weightedAggStep_apply, aggStep_apply]
  congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [div_subtreeSamples_const H hD v u,
    weightedNodeBlock_const_eq H τ μ g_loc Q hD k.val k.isLt v _ x]

/-- When all devices hold equal dataset size `D > 0`, `weightedQmlhflRound` reduces identically to
`qmlhflRound` (Remark 1). -/
theorem weightedQmlhflRound_const_eq {D : ℕ} (hD : 0 < D) (hN : 0 < N)
    (η : RoundNoise H τ R_g R_q hN) (w : EuclideanSpace ℝ (Fin d)) :
    weightedQmlhflRound H τ μ g_loc Q (fun _ ↦ D) hN η w = qmlhflRound H τ μ g_loc Q hN η w :=
  weightedAggStep_const_eq H τ μ g_loc Q hD ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN)
    (roundNoiseEquiv H τ R_g R_q hN η) w

end

end ProtocolExecution

/-! ### Remark 2: Gradient Evaluation Complexity -/

section GradientComplexity

variable {N : ℕ} (H : Hierarchy.{u} N) (τ : Fin N → ℕ)

/-- Total number of local stochastic gradient calls `g_loc` triggered during one execution of
`nodeBlock` at layer `k < N` and node `u`. -/
def nodeBlockGradEvals :
    (k : ℕ) → (hk : k < N) → H.Node ⟨k, Nat.lt_succ_of_lt hk⟩ → ℕ
  | 0, h0, _ => τ ⟨0, h0⟩
  | k + 1, hk, u =>
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    τ ⟨k + 1, hk⟩ * ∑ v ∈ H.children k' u, nodeBlockGradEvals k k'.isLt v

@[simp] theorem nodeBlockGradEvals_zero (h0 : 0 < N) (i : H.Node 0) :
    nodeBlockGradEvals H τ 0 h0 i = τ ⟨0, h0⟩ := (rfl)

@[simp] theorem nodeBlockGradEvals_succ {k : ℕ} (hk : k + 1 < N)
    (u : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).succ) :
    nodeBlockGradEvals H τ (k + 1) hk u = τ ⟨k + 1, hk⟩ *
      ∑ v ∈ H.children ⟨k, Nat.lt_of_succ_lt hk⟩ u,
        nodeBlockGradEvals H τ k (Nat.lt_of_succ_lt hk) v := (rfl)

/-- Exact closed form for `nodeBlockGradEvals`: each layer-`k` block triggers
`H.deviceCount u * prefixSteps τ (k + 1)` device gradient evaluations (Remark 2). -/
theorem nodeBlockGradEvals_eq :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩),
      nodeBlockGradEvals H τ k hk u = H.deviceCount u * prefixSteps τ (k + 1)
  | 0, h0, i => by
    let i₀ : H.Node 0 := i
    change nodeBlockGradEvals H τ 0 h0 i₀ = H.deviceCount i₀ * prefixSteps τ (0 + 1)
    rw [nodeBlockGradEvals_zero, H.deviceCount_zero, one_mul,
      prefixSteps_succ τ ⟨0, h0⟩, prefixSteps_zero, one_mul]
  | k + 1, hk, u => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    have hsum : (∑ v ∈ H.children k' u, nodeBlockGradEvals H τ k k'.isLt v) =
        ∑ v ∈ H.children k' u, H.deviceCount v * prefixSteps τ (k + 1) :=
      Finset.sum_congr rfl fun v _ ↦ nodeBlockGradEvals_eq k k'.isLt v
    rw [nodeBlockGradEvals_succ, hsum, ← Finset.sum_mul,
      ← H.deviceCount_succ_eq_sum_children k' u, prefixSteps_succ τ ⟨k + 1, hk⟩]
    ring

/-- Total number of local gradient evaluations across the network during one global QMLHFL round
(`0 < N`). -/
def roundGradEvals (hN : 0 < N) : ℕ :=
  ∑ u ∈ H.children ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN),
    nodeBlockGradEvals H τ (N - 1) (Nat.sub_lt hN zero_lt_one) u

theorem roundGradEvals_def (hN : 0 < N) : roundGradEvals H τ hN =
    ∑ u ∈ H.children ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (topCloud H hN),
      nodeBlockGradEvals H τ (N - 1) (Nat.sub_lt hN zero_lt_one) u := (rfl)

/-- Adding intermediate hierarchy layers leaves total per-round gradient computation at
`H.totalDevices * totalLocalSteps τ` (so per-device complexity is `totalLocalSteps τ`,
Remark 2). -/
theorem roundGradEvals_eq (hN : 0 < N) :
    roundGradEvals H τ hN = H.totalDevices * totalLocalSteps τ := by
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  rw [roundGradEvals_def]
  have hsum : (∑ u ∈ H.children kTop (topCloud H hN), nodeBlockGradEvals H τ kTop.val kTop.isLt u) =
      ∑ u ∈ H.children kTop (topCloud H hN), H.deviceCount u * prefixSteps τ (N - 1 + 1) :=
    Finset.sum_congr rfl fun u _ ↦ nodeBlockGradEvals_eq H τ kTop.val kTop.isLt u
  rw [hsum, ← Finset.sum_mul, ← H.deviceCount_succ_eq_sum_children kTop (topCloud H hN),
    deviceCount_topCloud, Nat.sub_add_cancel hN, prefixSteps_ge τ le_rfl]

end GradientComplexity

/-! ### Eq. (42) Telescoping and Homogeneous Nested Gradient Representation -/

section NestedRepresentation

noncomputable section

section

variable {N d : ℕ} (H : Hierarchy.{u} N) (τ : Fin N → ℕ) (μ : ℝ)
  {R_g : Type u} [MeasurableSpace R_g] {R_q : Fin N → Type u} [∀ n, MeasurableSpace (R_q n)]
  (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
  (Q : ∀ n : Fin N, R_q n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- Recursive nested-sum increment of `nodeBlock ... k hk u ω w - w` without pulling `-μ` outside
quantizers `Q_n`. -/
def nestedGradUpdate :
    (k : ℕ) → (hk : k < N) → H.Node ⟨k, Nat.lt_succ_of_lt hk⟩ →
      BlockNoise H τ R_g R_q k hk → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0, h0, i, ω, w =>
    let ω₀ := blockNoiseZeroEquiv H τ R_g R_q h0 ω
    ∑ r : Fin (τ ⟨0, h0⟩), (-μ) • g_loc i
      (loopIntermediate (localStep H μ g_loc i) r.val (Nat.le_of_lt r.isLt) ω₀ w)
      (loopSampleStepAt r.val r.isLt ω₀)
  | k + 1, hk, u, ω, w =>
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    let ωk := blockNoiseSuccEquiv H τ R_g R_q hk ω
    ∑ r : Fin (τ ⟨k + 1, hk⟩), ∑ v ∈ H.children k' u,
      ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) •
        Q k' ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt r.val r.isLt ωk)).2 v)
          (nestedGradUpdate k k'.isLt v
            ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt r.val r.isLt ωk)).1 v)
            (loopIntermediate (aggStep H τ μ g_loc Q k' u) r.val (Nat.le_of_lt r.isLt) ωk w))

@[simp] theorem nestedGradUpdate_zero (h0 : 0 < N) (i : H.Node 0)
    (ω : BlockNoise H τ R_g R_q 0 h0) (w : EuclideanSpace ℝ (Fin d)) :
    nestedGradUpdate H τ μ g_loc Q 0 h0 i ω w = ∑ r : Fin (τ ⟨0, h0⟩), (-μ) • g_loc i
      (loopIntermediate (localStep H μ g_loc i) r.val (Nat.le_of_lt r.isLt)
        (blockNoiseZeroEquiv H τ R_g R_q h0 ω) w)
      (loopSampleStepAt r.val r.isLt (blockNoiseZeroEquiv H τ R_g R_q h0 ω)) := (rfl)

@[simp] theorem nestedGradUpdate_succ {k : ℕ} (hk : k + 1 < N)
    (u : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).succ)
    (ω : BlockNoise H τ R_g R_q (k + 1) hk) (w : EuclideanSpace ℝ (Fin d)) :
    nestedGradUpdate H τ μ g_loc Q (k + 1) hk u ω w =
      ∑ r : Fin (τ ⟨k + 1, hk⟩), ∑ v ∈ H.children ⟨k, Nat.lt_of_succ_lt hk⟩ u,
        ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) • Q ⟨k, Nat.lt_of_succ_lt hk⟩
          ((stepNoiseEquiv H τ R_g R_q ⟨k, Nat.lt_of_succ_lt hk⟩
            (loopSampleStepAt r.val r.isLt (blockNoiseSuccEquiv H τ R_g R_q hk ω))).2 v)
          (nestedGradUpdate H τ μ g_loc Q k (Nat.lt_of_succ_lt hk) v
            ((stepNoiseEquiv H τ R_g R_q ⟨k, Nat.lt_of_succ_lt hk⟩
              (loopSampleStepAt r.val r.isLt (blockNoiseSuccEquiv H τ R_g R_q hk ω))).1 v)
            (loopIntermediate (aggStep H τ μ g_loc Q ⟨k, Nat.lt_of_succ_lt hk⟩ u)
              r.val (Nat.le_of_lt r.isLt) (blockNoiseSuccEquiv H τ R_g R_q hk ω) w)) := (rfl)

/-- Exact telescoping step sum for layer-`0` `nodeBlock`. -/
theorem nodeBlock_zero_sub_eq_sum_steps (h0 : 0 < N) (i : H.Node 0)
    (ω : BlockNoise H τ R_g R_q 0 h0) (w : EuclideanSpace ℝ (Fin d)) :
    nodeBlock H τ μ g_loc Q 0 h0 i ω w - w = ∑ r : Fin (τ ⟨0, h0⟩), (-μ) • g_loc i
      (loopIntermediate (localStep H μ g_loc i) r.val (Nat.le_of_lt r.isLt)
        (blockNoiseZeroEquiv H τ R_g R_q h0 ω) w)
      (loopSampleStepAt r.val r.isLt (blockNoiseZeroEquiv H τ R_g R_q h0 ω)) := by
  have hfn : localStep H μ g_loc i = fun r state ↦ state + (-μ) • g_loc i state r := by
    funext r state; rw [localStep_apply, neg_smul, sub_eq_add_neg]
  rw [nodeBlock_zero, hfn]
  exact runLoopSteps_sub_eq_sum (fun r state ↦ (-μ) • g_loc i state r)
    (τ ⟨0, h0⟩) (blockNoiseZeroEquiv H τ R_g R_q h0 ω) w

/-- Exact telescoping step sum for layer-`(k + 1)` `nodeBlock`, decomposing
`nodeBlock (k + 1) ... - w` into the sum of intermediate child-quantized aggregation increments. -/
theorem nodeBlock_sub_eq_sum_steps {k : ℕ} (hk : k + 1 < N)
    (u : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).succ)
    (ω : BlockNoise H τ R_g R_q (k + 1) hk) (w : EuclideanSpace ℝ (Fin d)) :
    nodeBlock H τ μ g_loc Q (k + 1) hk u ω w - w =
      ∑ r : Fin (τ ⟨k + 1, hk⟩), ∑ v ∈ H.children ⟨k, Nat.lt_of_succ_lt hk⟩ u,
        ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) • Q ⟨k, Nat.lt_of_succ_lt hk⟩
          ((stepNoiseEquiv H τ R_g R_q ⟨k, Nat.lt_of_succ_lt hk⟩
            (loopSampleStepAt r.val r.isLt (blockNoiseSuccEquiv H τ R_g R_q hk ω))).2 v)
          (nodeBlock H τ μ g_loc Q k (Nat.lt_of_succ_lt hk) v
            ((stepNoiseEquiv H τ R_g R_q ⟨k, Nat.lt_of_succ_lt hk⟩
              (loopSampleStepAt r.val r.isLt (blockNoiseSuccEquiv H τ R_g R_q hk ω))).1 v)
            (loopIntermediate (aggStep H τ μ g_loc Q ⟨k, Nat.lt_of_succ_lt hk⟩ u)
              r.val (Nat.le_of_lt r.isLt) (blockNoiseSuccEquiv H τ R_g R_q hk ω) w) -
            loopIntermediate (aggStep H τ μ g_loc Q ⟨k, Nat.lt_of_succ_lt hk⟩ u)
              r.val (Nat.le_of_lt r.isLt) (blockNoiseSuccEquiv H τ R_g R_q hk ω) w) := by
  let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
  let inc : StepNoise H τ R_g R_q k' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun η x ↦ ∑ v ∈ H.children k' u, ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) •
      Q k' ((stepNoiseEquiv H τ R_g R_q k' η).2 v)
        (nodeBlock H τ μ g_loc Q k k'.isLt v ((stepNoiseEquiv H τ R_g R_q k' η).1 v) x - x)
  have hfn : aggStep H τ μ g_loc Q k' u = fun η x ↦ x + inc η x := by funext η x; rfl
  rw [nodeBlock_succ, hfn]
  exact runLoopSteps_sub_eq_sum inc (τ ⟨k + 1, hk⟩) (blockNoiseSuccEquiv H τ R_g R_q hk ω) w

/-- Exact unconditional equivalence between `nodeBlock ... - w` and `nestedGradUpdate` at every
layer `k < N`. -/
theorem nodeBlock_sub_eq_nestedGradUpdate :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩)
      (ω : BlockNoise H τ R_g R_q k hk) (w : EuclideanSpace ℝ (Fin d)),
      nodeBlock H τ μ g_loc Q k hk u ω w - w = nestedGradUpdate H τ μ g_loc Q k hk u ω w
  | 0, h0, i, ω, w => nodeBlock_zero_sub_eq_sum_steps H τ μ g_loc Q h0 i ω w
  | k + 1, hk, u, ω, w => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    rw [nodeBlock_sub_eq_sum_steps H τ μ g_loc Q hk u ω w, nestedGradUpdate_succ]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [nodeBlock_sub_eq_nestedGradUpdate k k'.isLt v _ _]

/-- Normalized recursive nested gradient sum inside `-μ` for a single node block at layer `k < N`
(Eq. (42) inner tree). -/
def homogBlockUpdate :
    (k : ℕ) → (hk : k < N) → H.Node ⟨k, Nat.lt_succ_of_lt hk⟩ →
      BlockNoise H τ R_g R_q k hk → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0, h0, i, ω, w =>
    let ω₀ := blockNoiseZeroEquiv H τ R_g R_q h0 ω
    ∑ r : Fin (τ ⟨0, h0⟩), g_loc i
      (loopIntermediate (localStep H μ g_loc i) r.val (Nat.le_of_lt r.isLt) ω₀ w)
      (loopSampleStepAt r.val r.isLt ω₀)
  | k + 1, hk, u, ω, w =>
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    let ωk := blockNoiseSuccEquiv H τ R_g R_q hk ω
    ∑ r : Fin (τ ⟨k + 1, hk⟩), ∑ v ∈ H.children k' u,
      ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) •
        Q k' ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt r.val r.isLt ωk)).2 v)
          (homogBlockUpdate k k'.isLt v
            ((stepNoiseEquiv H τ R_g R_q k' (loopSampleStepAt r.val r.isLt ωk)).1 v)
            (loopIntermediate (aggStep H τ μ g_loc Q k' u) r.val (Nat.le_of_lt r.isLt) ωk w))

@[simp] theorem homogBlockUpdate_zero (h0 : 0 < N) (i : H.Node 0)
    (ω : BlockNoise H τ R_g R_q 0 h0) (w : EuclideanSpace ℝ (Fin d)) :
    homogBlockUpdate H τ μ g_loc Q 0 h0 i ω w = ∑ r : Fin (τ ⟨0, h0⟩), g_loc i
      (loopIntermediate (localStep H μ g_loc i) r.val (Nat.le_of_lt r.isLt)
        (blockNoiseZeroEquiv H τ R_g R_q h0 ω) w)
      (loopSampleStepAt r.val r.isLt (blockNoiseZeroEquiv H τ R_g R_q h0 ω)) := (rfl)

@[simp] theorem homogBlockUpdate_succ {k : ℕ} (hk : k + 1 < N)
    (u : H.Node (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N).succ)
    (ω : BlockNoise H τ R_g R_q (k + 1) hk) (w : EuclideanSpace ℝ (Fin d)) :
    homogBlockUpdate H τ μ g_loc Q (k + 1) hk u ω w =
      ∑ r : Fin (τ ⟨k + 1, hk⟩), ∑ v ∈ H.children ⟨k, Nat.lt_of_succ_lt hk⟩ u,
        ((H.deviceCount v : ℝ) / (H.deviceCount u : ℝ)) • Q ⟨k, Nat.lt_of_succ_lt hk⟩
          ((stepNoiseEquiv H τ R_g R_q ⟨k, Nat.lt_of_succ_lt hk⟩
            (loopSampleStepAt r.val r.isLt (blockNoiseSuccEquiv H τ R_g R_q hk ω))).2 v)
          (homogBlockUpdate H τ μ g_loc Q k (Nat.lt_of_succ_lt hk) v
            ((stepNoiseEquiv H τ R_g R_q ⟨k, Nat.lt_of_succ_lt hk⟩
              (loopSampleStepAt r.val r.isLt (blockNoiseSuccEquiv H τ R_g R_q hk ω))).1 v)
            (loopIntermediate (aggStep H τ μ g_loc Q ⟨k, Nat.lt_of_succ_lt hk⟩ u)
              r.val (Nat.le_of_lt r.isLt) (blockNoiseSuccEquiv H τ R_g R_q hk ω) w)) := (rfl)

/-- Top-level homogeneous nested stochastic gradient update appearing inside `-μ • ...` in
Appendix A, Eq. (42) of the paper. -/
def homogNestedGradUpdate (hN : 0 < N) (η : RoundNoise H τ R_g R_q hN)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let kTop : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  let ηTop := stepNoiseEquiv H τ R_g R_q kTop (roundNoiseEquiv H τ R_g R_q hN η)
  ∑ u : H.Node kTop.castSucc, ((H.deviceCount u : ℝ) / (H.totalDevices : ℝ)) •
    Q kTop (ηTop.2 u) (homogBlockUpdate H τ μ g_loc Q kTop.val kTop.isLt u (ηTop.1 u) w)

theorem homogNestedGradUpdate_def (hN : 0 < N) (η : RoundNoise H τ R_g R_q hN)
    (w : EuclideanSpace ℝ (Fin d)) :
    homogNestedGradUpdate H τ μ g_loc Q hN η w =
      ∑ u : H.Node (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).castSucc,
        ((H.deviceCount u : ℝ) / (H.totalDevices : ℝ)) • Q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
          ((stepNoiseEquiv H τ R_g R_q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
            (roundNoiseEquiv H τ R_g R_q hN η)).2 u)
          (homogBlockUpdate H τ μ g_loc Q (N - 1) (Nat.sub_lt hN zero_lt_one) u
            ((stepNoiseEquiv H τ R_g R_q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
              (roundNoiseEquiv H τ R_g R_q hN η)).1 u) w) := (rfl)

/-- Under real scalar homogeneity of every quantizer `Q n`, `nestedGradUpdate` factors `-μ` outside
all nested `Q_n` evaluations. -/
theorem nestedGradUpdate_eq_neg_smul_homogBlockUpdate
    (hHomog : ∀ (n : Fin N) (ξ : R_q n) (c : ℝ) (v : EuclideanSpace ℝ (Fin d)),
      Q n ξ (c • v) = c • Q n ξ v) :
    ∀ (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩)
      (ω : BlockNoise H τ R_g R_q k hk) (w : EuclideanSpace ℝ (Fin d)),
      nestedGradUpdate H τ μ g_loc Q k hk u ω w = (-μ) • homogBlockUpdate H τ μ g_loc Q k hk u ω w
  | 0, h0, i, ω, w => by
    let i₀ : H.Node 0 := i
    change nestedGradUpdate H τ μ g_loc Q 0 h0 i₀ ω w =
      (-μ) • homogBlockUpdate H τ μ g_loc Q 0 h0 i₀ ω w
    rw [nestedGradUpdate_zero, homogBlockUpdate_zero, Finset.smul_sum]
  | k + 1, hk, u, ω, w => by
    let k' : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    rw [nestedGradUpdate_succ, homogBlockUpdate_succ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [nestedGradUpdate_eq_neg_smul_homogBlockUpdate hHomog k k'.isLt v _ _, hHomog, smul_comm]

/-- Under scalar homogeneity of every quantizer `Q n`, `nodeBlock ... - w` equals
`(-μ) • homogBlockUpdate ...`. -/
theorem nodeBlock_sub_eq_neg_smul_homogBlockUpdate
    (hHomog : ∀ (n : Fin N) (ξ : R_q n) (c : ℝ) (v : EuclideanSpace ℝ (Fin d)),
      Q n ξ (c • v) = c • Q n ξ v)
    (k : ℕ) (hk : k < N) (u : H.Node ⟨k, Nat.lt_succ_of_lt hk⟩)
    (ω : BlockNoise H τ R_g R_q k hk) (w : EuclideanSpace ℝ (Fin d)) :
    nodeBlock H τ μ g_loc Q k hk u ω w - w = (-μ) • homogBlockUpdate H τ μ g_loc Q k hk u ω w :=
  (nodeBlock_sub_eq_nestedGradUpdate H τ μ g_loc Q k hk u ω w).trans
    (nestedGradUpdate_eq_neg_smul_homogBlockUpdate H τ μ g_loc Q hHomog k hk u ω w)

/-- Appendix A, Eq. (42): whenever every layer quantizer `Q n` satisfies real scalar homogeneity
`Q n ξ (c • v) = c • Q n ξ v`, one round of QMLHFL satisfies
`w_{t+1} = w_t - μ • homogNestedGradUpdate ... η w_t`. -/
theorem qmlhflRound_eq_sub_smul_homogNestedGradUpdate
    (hHomog : ∀ (n : Fin N) (ξ : R_q n) (c : ℝ) (v : EuclideanSpace ℝ (Fin d)),
      Q n ξ (c • v) = c • Q n ξ v)
    (hN : 0 < N) (η : RoundNoise H τ R_g R_q hN) (w : EuclideanSpace ℝ (Fin d)) :
    qmlhflRound H τ μ g_loc Q hN η w = w - μ • homogNestedGradUpdate H τ μ g_loc Q hN η w := by
  rw [qmlhflRound_eq_sum, homogNestedGradUpdate_def, sub_eq_add_neg, ← neg_smul, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [nodeBlock_sub_eq_neg_smul_homogBlockUpdate H τ μ g_loc Q hHomog _ _ u _ w, hHomog, smul_comm]

end

/-- Specialization of Eq. (42) to layer-wise `s_n`-level QSGD quantizers `qsgdQuantizer (s n)`,
whose scalar homogeneity is provided by `qsgdQuantizer_smul`. -/
theorem qmlhflRound_qsgd_eq_sub_smul_homogNestedGradUpdate {N d : ℕ}
    (H : Hierarchy.{0} N) (τ : Fin N → ℕ) (μ : ℝ) {R_g : Type} [MeasurableSpace R_g]
    (g_loc : H.Node 0 → EuclideanSpace ℝ (Fin d) → R_g → EuclideanSpace ℝ (Fin d))
    (s : Fin N → ℕ) (hN : 0 < N) (η : RoundNoise H τ R_g (fun _ : Fin N ↦ (Fin d → ℝ)) hN)
    (w : EuclideanSpace ℝ (Fin d)) :
    qmlhflRound H τ μ g_loc (fun n ξ x ↦ qsgdQuantizer (s n) ξ x) hN η w =
      w - μ • homogNestedGradUpdate H τ μ g_loc (fun n ξ x ↦ qsgdQuantizer (s n) ξ x) hN η w :=
  qmlhflRound_eq_sub_smul_homogNestedGradUpdate H τ μ g_loc
    (fun n ξ x ↦ qsgdQuantizer (s n) ξ x) (fun _ ξ c v ↦ qsgdQuantizer_smul ξ c v) hN η w

end

end NestedRepresentation

end Papers.arxiv_2505_08145
