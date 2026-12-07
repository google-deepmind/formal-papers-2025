module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swantje Mahncke, Malte Ott, Lars C.
   Reining, Thomas S. A. Wallis, "Ideal Observer for Segmentation of Dead Leaves Images",
   arXiv:2512.05539 (v3), https://arxiv.org/abs/2512.05539. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05539.PosteriorIdealObserver

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Integration

/-!
# Joint Dead Leaves Distribution Instantiation and Bridge Theorems

Concrete instantiation of `DeadLeavesDistribution` (Definition 6, `dead_leaves_model.tex`)
and `HasDeadLeavesDistribution` for the Gaussian color/texture power-law disk process, together
with endogenous-to-conditional bridge theorems connecting `HasDeadLeavesDistribution` to
`orderedPosterior_eq_prod` and `gaussianDeadLeaves_hasPDF` (`arXiv:2512.05539v3`), proved under
standard Lean axioms.

## Main declarations

* `closedSquareSet`, `powerLawGaussianDistribution`, `powerLawGaussianMeasure`,
  `powerLawGaussianFullEnv`, `powerLawGaussianFullEnv_spec`: explicit probability space carrying
  independent power-law disk leaves, Gaussian leaf colors `(C_m)_{m ∈ ℕ}`, and Gaussian pixel
  textures `(T_x)_{x ∈ [0, s]^2}` satisfying `IsDeadLeavesPartition`, `HasDeadLeavesDistribution`,
  and joint independence.
* `orderedPosterior_eq_prod_of_hasDeadLeavesDistribution`: bridge deriving discrete ordered
  posterior factorization directly from `HasDeadLeavesDistribution`.
* `gaussianDeadLeaves_hasPDF_of_hasDeadLeavesDistribution`, `powerLawGaussian_joint_witness`:
  bridge deriving Gaussian `HasPDF` and joint non-vacuity on `powerLawGaussianFullEnv` under a
  nonzero-probability partition event.
-/

public section

namespace Papers.arxiv_2512_05539

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Real RealInnerProductSpace Matrix Topology
  Papers.arxiv_2512_05539

/-! ### `DeadLeavesDistribution` instantiation and joint Gaussian-leaf witness -/

section DeadLeavesDistributionRealization

/-- Closed pixel square `[0, s]^2` in `ℝ^2`. -/
@[expose] def closedSquareSet (s : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc 0 s ∧ p 1 ∈ Set.Icc 0 s}

/-- Concrete `DeadLeavesDistribution ℝ` family for power-law disk shapes on `boundedSquare s rMax`
with Gaussian leaf colors `N(μC, σC^2)` and Gaussian pixel textures `N(0, σT^2)`
(Definition 6, `dead_leaves_model.tex`, `likelihood.tex`). -/
noncomputable def powerLawGaussianDistribution (s rMin rMax μC σC σT : ℝ) (hs : 0 < s)
    (h0 : 0 < rMin) (hlt : rMin < rMax) : DeadLeavesDistribution ℝ where
  boundSet := boundedSquare s rMax
  bounded_boundSet := isBounded_boundedSquare s rMax
  measurable_boundSet := (isClosed_boundedSquare s rMax).measurableSet
  volume_boundSet_pos := by
    have hsB : 0 < s + 2 * rMax := by linarith
    rw [volume_boundedSquare hsB.le]
    exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos hsB)
  shapeDist := powerLawShapeDist rMin rMax
  shapeDist_isProb := by
    have _ := (powerLawEnvironment s rMin rMax hs h0 hlt).isProb
    exact (powerLawEnvironment_shape_hasLaw s rMin rMax hs h0 hlt 0).isProbabilityMeasure_iff.mp
      inferInstance
  colorDist := gaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩
  colorDist_isProb := instIsProbabilityMeasureGaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩
  textureDist := gaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩
  textureDist_isProb := instIsProbabilityMeasureGaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩

lemma powerLawGaussianDistribution_boundSet (s rMin rMax μC σC σT : ℝ) (hs : 0 < s)
    (h0 : 0 < rMin) (hlt : rMin < rMax) :
    (powerLawGaussianDistribution s rMin rMax μC σC σT hs h0 hlt).boundSet =
      boundedSquare s rMax := by
  rfl

lemma powerLawGaussianDistribution_shapeDist (s rMin rMax μC σC σT : ℝ) (hs : 0 < s)
    (h0 : 0 < rMin) (hlt : rMin < rMax) :
    (powerLawGaussianDistribution s rMin rMax μC σC σT hs h0 hlt).shapeDist =
      powerLawShapeDist rMin rMax := by
  rfl

lemma powerLawGaussianDistribution_colorDist (s rMin rMax μC σC σT : ℝ) (hs : 0 < s)
    (h0 : 0 < rMin) (hlt : rMin < rMax) :
    (powerLawGaussianDistribution s rMin rMax μC σC σT hs h0 hlt).colorDist =
      gaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩ := by
  rfl

lemma powerLawGaussianDistribution_textureDist (s rMin rMax μC σC σT : ℝ) (hs : 0 < s)
    (h0 : 0 < rMin) (hlt : rMin < rMax) :
    (powerLawGaussianDistribution s rMin rMax μC σC σT hs h0 hlt).textureDist =
      gaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩ := by
  rfl

/-- Joint product probability measure carrying planar positions, power-law radii, i.i.d. Gaussian
colors `(C_i)_{i ∈ ℕ}`, and i.i.d. Gaussian pixel textures `(T_x)_{x ∈ [0, s]^2}`. -/
@[expose] noncomputable def powerLawGaussianMeasure (s rMin rMax μC σC σT : ℝ) (hs : 0 < s)
    (h0 : 0 < rMin) (hlt : rMin < rMax) :
    Measure
      (((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × ((ℕ → ℝ) × (closedSquareSet s → ℝ))) :=
  let env₀ := powerLawEnvironment s rMin rMax hs h0 hlt
  have _ := env₀.isProb
  have _ := instIsProbabilityMeasureGaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩
  have _ := instIsProbabilityMeasureGaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩
  let μC_m : Measure (ℕ → ℝ) :=
    Measure.infinitePi fun _ : ℕ ↦ gaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩
  let μT_m : Measure (closedSquareSet s → ℝ) :=
    Measure.infinitePi fun _ : closedSquareSet s ↦ gaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩
  env₀.measure.prod (μC_m.prod μT_m)

private lemma isProb_powerLawGaussianMeasure (s rMin rMax μC σC σT : ℝ) (hs : 0 < s)
    (h0 : 0 < rMin) (hlt : rMin < rMax) :
    IsProbabilityMeasure (powerLawGaussianMeasure s rMin rMax μC σC σT hs h0 hlt) := by
  have _ := (powerLawEnvironment s rMin rMax hs h0 hlt).isProb
  have _ := instIsProbabilityMeasureGaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩
  have _ := instIsProbabilityMeasureGaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩
  unfold powerLawGaussianMeasure
  infer_instance

/-- Endogenous dead leaves environment lifted onto the joint position/radius/color/texture
probability space `powerLawGaussianMeasure`. -/
noncomputable def powerLawGaussianFullEnv (s rMin rMax μC σC σT : ℝ) (hs : 0 < s)
    (h0 : 0 < rMin) (hlt : rMin < rMax) :
    DeadLeavesEnvironment
      (((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × ((ℕ → ℝ) × (closedSquareSet s → ℝ))) :=
  let Ω₀ := (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)
  let Ω₁ := (ℕ → ℝ) × (closedSquareSet s → ℝ)
  let env₀ := powerLawEnvironment s rMin rMax hs h0 hlt
  have _ := env₀.isProb
  have _ := instIsProbabilityMeasureGaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩
  have _ := instIsProbabilityMeasureGaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩
  have _ : IsProbabilityMeasure (powerLawGaussianMeasure s rMin rMax μC σC σT hs h0 hlt) :=
    isProb_powerLawGaussianMeasure s rMin rMax μC σC σT hs h0 hlt
  have hm_fst : Measurable (Prod.fst : Ω₀ × Ω₁ → Ω₀) := measurable_fst
  have hmp_fst :
      MeasurePreserving (Prod.fst : Ω₀ × Ω₁ → Ω₀)
        (powerLawGaussianMeasure s rMin rMax μC σC σT hs h0 hlt) env₀.measure :=
    measurePreserving_fst
  { measure := powerLawGaussianMeasure s rMin rMax μC σC σT hs h0 hlt
    isProb := isProb_powerLawGaussianMeasure s rMin rMax μC σC σT hs h0 hlt
    boundSet := env₀.boundSet
    bounded_boundSet := env₀.bounded_boundSet
    measurable_boundSet := env₀.measurable_boundSet
    volume_boundSet_pos := env₀.volume_boundSet_pos
    pos := fun i ω ↦ env₀.pos i ω.1
    pos_measurable := fun i ↦ (env₀.pos_measurable i).comp hm_fst
    uniform_pos := fun i ↦ (env₀.uniform_pos i).comp hmp_fst.hasLaw
    shape := fun i ω ↦ env₀.shape i ω.1
    shape_connected_closed := fun i ↦ isConnectedRandomClosedSet_iff.mpr
      ⟨⟨isProb_powerLawGaussianMeasure s rMin rMax μC σC σT hs h0 hlt,
        ((isConnectedRandomClosedSet_iff.mp
          (env₀.shape_connected_closed i)).1.2).comp hm_fst⟩,
        fun ω ↦ (isConnectedRandomClosedSet_iff.mp (env₀.shape_connected_closed i)).2 ω.1⟩
    shape_identDistrib := fun i j ↦
      ((powerLawEnvironment_shape_hasLaw s rMin rMax hs h0 hlt i).comp hmp_fst.hasLaw).identDistrib
        ((powerLawEnvironment_shape_hasLaw s rMin rMax hs h0 hlt j).comp hmp_fst.hasLaw)
    indep_pairs := by
      have hm_pair : ∀ i : ℕ, Measurable (fun ω : Ω₀ × Ω₁ ↦
            (env₀.pos i ω.1, env₀.shape i ω.1)) := fun i ↦
        ((env₀.pos_measurable i).comp hm_fst).prodMk
          (((isConnectedRandomClosedSet_iff.mp
            (env₀.shape_connected_closed i)).1.2).comp hm_fst)
      have hm₀ : ∀ i : ℕ, Measurable (fun ω₀ : Ω₀ ↦ (env₀.pos i ω₀, env₀.shape i ω₀)) := fun i ↦
        (env₀.pos_measurable i).prodMk
          (isConnectedRandomClosedSet_iff.mp (env₀.shape_connected_closed i)).1.2
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm_pair]
      have h0_eq := (iIndepFun_iff_map_fun_eq_infinitePi_map hm₀).mp env₀.indep_pairs
      have hcomp_eq : (fun ω : Ω₀ × Ω₁ ↦ fun i ↦ (env₀.pos i ω.1, env₀.shape i ω.1)) =
          (fun ω₀ : Ω₀ ↦ fun i ↦ (env₀.pos i ω₀, env₀.shape i ω₀)) ∘ Prod.fst := rfl
      rw [hcomp_eq, ← Measure.map_map (measurable_pi_iff.mpr hm₀) hm_fst, hmp_fst.map_eq, h0_eq]
      congr 1; funext i
      rw [show (fun ω : Ω₀ × Ω₁ ↦ (env₀.pos i ω.1, env₀.shape i ω.1)) =
          (fun ω₀ : Ω₀ ↦ (env₀.pos i ω₀, env₀.shape i ω₀)) ∘ Prod.fst from rfl,
        ← Measure.map_map (hm₀ i) hm_fst, hmp_fst.map_eq]
    indep_pos_shape := by
      have hm_pos : Measurable (fun ω₀ : Ω₀ ↦ fun i ↦ env₀.pos i ω₀) :=
        measurable_pi_iff.mpr env₀.pos_measurable
      have hm_sh : Measurable (fun ω₀ : Ω₀ ↦ fun i ↦ env₀.shape i ω₀) :=
        measurable_pi_iff.mpr fun i ↦
          (isConnectedRandomClosedSet_iff.mp (env₀.shape_connected_closed i)).1.2
      refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun u v hu hv ↦ ?_
      change powerLawGaussianMeasure s rMin rMax μC σC σT hs h0 hlt
          (Prod.fst ⁻¹' ((fun ω₀ i ↦ env₀.pos i ω₀) ⁻¹' u ∩
            (fun ω₀ i ↦ env₀.shape i ω₀) ⁻¹' v)) =
        powerLawGaussianMeasure s rMin rMax μC σC σT hs h0 hlt
            (Prod.fst ⁻¹' ((fun ω₀ i ↦ env₀.pos i ω₀) ⁻¹' u)) *
          powerLawGaussianMeasure s rMin rMax μC σC σT hs h0 hlt
            (Prod.fst ⁻¹' ((fun ω₀ i ↦ env₀.shape i ω₀) ⁻¹' v))
      rw [hmp_fst.measure_preimage
          ((hu.preimage hm_pos).inter (hv.preimage hm_sh)).nullMeasurableSet,
        hmp_fst.measure_preimage (hu.preimage hm_pos).nullMeasurableSet,
        hmp_fst.measure_preimage (hv.preimage hm_sh).nullMeasurableSet]
      exact (indepFun_iff_measure_inter_preimage_eq_mul.mp env₀.indep_pos_shape) u v hu hv }

private lemma powerLawGaussianFullEnv_measure (s rMin rMax μC σC σT : ℝ) (hs : 0 < s)
    (h0 : 0 < rMin) (hlt : rMin < rMax) :
    (powerLawGaussianFullEnv s rMin rMax μC σC σT hs h0 hlt).measure =
      powerLawGaussianMeasure s rMin rMax μC σC σT hs h0 hlt := by
  rfl

private lemma powerLawGaussianFullEnv_boundSet (s rMin rMax μC σC σT : ℝ) (hs : 0 < s)
    (h0 : 0 < rMin) (hlt : rMin < rMax) :
    (powerLawGaussianFullEnv s rMin rMax μC σC σT hs h0 hlt).boundSet =
      boundedSquare s rMax := by
  simpa only [powerLawGaussianFullEnv] using powerLawEnvironment_boundSet s rMin rMax hs h0 hlt

private lemma powerLawGaussianFullEnv_pos (s rMin rMax μC σC σT : ℝ) (hs : 0 < s)
    (h0 : 0 < rMin) (hlt : rMin < rMax) (i : ℕ)
    (ω : ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × ((ℕ → ℝ) × (closedSquareSet s → ℝ))) :
    (powerLawGaussianFullEnv s rMin rMax μC σC σT hs h0 hlt).pos i ω =
      (powerLawEnvironment s rMin rMax hs h0 hlt).pos i ω.1 := by
  rfl

private lemma powerLawGaussianFullEnv_shape (s rMin rMax μC σC σT : ℝ) (hs : 0 < s)
    (h0 : 0 < rMin) (hlt : rMin < rMax) (i : ℕ)
    (ω : ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × ((ℕ → ℝ) × (closedSquareSet s → ℝ))) :
    (powerLawGaussianFullEnv s rMin rMax μC σC σT hs h0 hlt).shape i ω =
      (powerLawEnvironment s rMin rMax hs h0 hlt).shape i ω.1 := by
  rfl

private lemma powerLawGaussianFullEnv_leaf (s rMin rMax μC σC σT : ℝ) (hs : 0 < s)
    (h0 : 0 < rMin) (hlt : rMin < rMax) (i : ℕ)
    (ω : ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × ((ℕ → ℝ) × (closedSquareSet s → ℝ))) :
    (powerLawGaussianFullEnv s rMin rMax μC σC σT hs h0 hlt).leaf i ω =
      (powerLawEnvironment s rMin rMax hs h0 hlt).leaf i ω.1 := by
  rw [DeadLeavesEnvironment.leaf_apply, DeadLeavesEnvironment.leaf_apply,
    powerLawGaussianFullEnv_pos, powerLawGaussianFullEnv_shape]

/-- Full joint specification of `powerLawGaussianFullEnv` against `powerLawGaussianDistribution`:
`IsDeadLeavesPartition`, `HasDeadLeavesDistribution`, and full independence of leaves, colors,
and textures (Definitions 3, 5, and 6). -/
theorem powerLawGaussianFullEnv_spec (s rMin rMax μC σC σT : ℝ) (hs : 0 < s) (h0 : 0 < rMin)
    (hlt : rMin < rMax) :
    let env := powerLawGaussianFullEnv s rMin rMax μC σC σT hs h0 hlt
    let distFam := powerLawGaussianDistribution s rMin rMax μC σC σT hs h0 hlt
    let A := closedSquareSet s
    let C : ℕ →
        (((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × ((ℕ → ℝ) × (A → ℝ))) → ℝ :=
      fun i ω ↦ ω.2.1 i
    let T : A →
        (((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × ((ℕ → ℝ) × (A → ℝ))) → ℝ :=
      fun x ω ↦ ω.2.2 x
    IsDeadLeavesPartition env A ∧
      HasDeadLeavesDistribution env A C T distFam ∧
      IndepFun (fun ω m ↦ env.leaf m ω) (fun ω ↦ (fun m ↦ C m ω, fun x ↦ T x ω)) env.measure ∧
      IndepFun (fun ω m ↦ C m ω) (fun ω x ↦ T x ω) env.measure := by
  intro env distFam A C T
  let Ω₀ := (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)
  let Ω₁ := (ℕ → ℝ) × (A → ℝ)
  let env₀ := powerLawEnvironment s rMin rMax hs h0 hlt
  have _ := env₀.isProb
  have _ := env.isProb
  have _ := instIsProbabilityMeasureGaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩
  have _ := instIsProbabilityMeasureGaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩
  have hmeas_eq : env.measure =
      env₀.measure.prod
        ((Measure.infinitePi fun _ : ℕ ↦ gaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩).prod
          (Measure.infinitePi fun _ : A ↦ gaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩)) := by
    rw [powerLawGaussianFullEnv_measure]; rfl
  have hpart0 := powerLawEnvironment_isDeadLeavesPartition s rMin rMax hs h0 hlt
  have hpart : IsDeadLeavesPartition env A := by
    rw [isDeadLeavesPartition_iff_ae_isPartitionOf] at hpart0 ⊢
    have hmp_fst : MeasurePreserving (Prod.fst : Ω₀ × Ω₁ → Ω₀) env.measure env₀.measure := by
      rw [hmeas_eq]; exact measurePreserving_fst
    filter_upwards [hmp_fst.quasiMeasurePreserving.ae hpart0] with ω hω
    have hA_eq : A = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc 0 s ∧ p 1 ∈ Set.Icc 0 s} :=
      rfl
    have hleaf_eq :
        (fun k ↦ (env.leaf k ω : Set (EuclideanSpace ℝ (Fin 2)))) =
        fun k ↦ (env₀.leaf k ω.1 : Set (EuclideanSpace ℝ (Fin 2))) := by
      funext k
      exact congrArg SetLike.coe (powerLawGaussianFullEnv_leaf s rMin rMax μC σC σT hs h0 hlt k ω)
    rw [hA_eq, hleaf_eq]
    exact hω
  have hmp_C_seq : MeasurePreserving (fun ω : Ω₀ × Ω₁ ↦ ω.2.1) env.measure
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩) := by
    rw [hmeas_eq]; exact measurePreserving_fst.comp measurePreserving_snd
  have hmp_T_seq : MeasurePreserving (fun ω : Ω₀ × Ω₁ ↦ ω.2.2) env.measure
      (Measure.infinitePi fun _ : A ↦ gaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩) := by
    rw [hmeas_eq]; exact measurePreserving_snd.comp measurePreserving_snd
  have hshape_law : ∀ i : ℕ, HasLaw (env.shape i) distFam.shapeDist env.measure := fun i ↦ by
    have hmp_fst : MeasurePreserving (Prod.fst : Ω₀ × Ω₁ → Ω₀) env.measure env₀.measure := by
      rw [hmeas_eq]; exact measurePreserving_fst
    have h0_law := powerLawEnvironment_shape_hasLaw s rMin rMax hs h0 hlt i
    refine ⟨((isConnectedRandomClosedSet_iff.mp (env.shape_connected_closed i)).1.2).aemeasurable,
      ?_⟩
    change Measure.map (env₀.shape i ∘ Prod.fst) env.measure = _
    rw [← Measure.map_map
        (isConnectedRandomClosedSet_iff.mp (env₀.shape_connected_closed i)).1.2 measurable_fst,
      hmp_fst.map_eq, h0_law.map_eq, powerLawGaussianDistribution_shapeDist]
  have hC_law : ∀ i : ℕ, HasLaw (C i) distFam.colorDist env.measure := fun i ↦ by
    have hm : Measurable (C i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    refine ⟨hm.aemeasurable, ?_⟩
    change Measure.map (Function.eval i ∘ (fun ω ↦ ω.2.1)) env.measure = _
    rw [← Measure.map_map (measurable_pi_apply i) hmp_C_seq.measurable, hmp_C_seq.map_eq,
      Measure.infinitePi_map_eval, powerLawGaussianDistribution_colorDist]
  have hC_ind : iIndepFun C env.measure := by
    have hm : ∀ i : ℕ, Measurable (C i) := fun i ↦
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
    change Measure.map (fun ω ↦ ω.2.1) env.measure = _
    rw [hmp_C_seq.map_eq]
    congr 1; funext i
    rw [(hC_law i).map_eq, powerLawGaussianDistribution_colorDist]
  have hT_law : ∀ x : A, HasLaw (T x) distFam.textureDist env.measure := fun x ↦ by
    have hm : Measurable (T x) :=
      (measurable_pi_apply x).comp (measurable_snd.comp measurable_snd)
    refine ⟨hm.aemeasurable, ?_⟩
    change Measure.map (Function.eval x ∘ (fun ω ↦ ω.2.2)) env.measure = _
    rw [← Measure.map_map (measurable_pi_apply x) hmp_T_seq.measurable, hmp_T_seq.map_eq,
      Measure.infinitePi_map_eval, powerLawGaussianDistribution_textureDist]
  have hT_ind : iIndepFun T env.measure := by
    have hm : ∀ x : A, Measurable (T x) := fun x ↦
      (measurable_pi_apply x).comp (measurable_snd.comp measurable_snd)
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
    change Measure.map (fun ω ↦ ω.2.2) env.measure = _
    rw [hmp_T_seq.map_eq]
    congr 1; funext x
    rw [(hT_law x).map_eq, powerLawGaussianDistribution_textureDist]
  have hhas : HasDeadLeavesDistribution env A C T distFam :=
    { boundSet_eq := by
        rw [powerLawGaussianFullEnv_boundSet, powerLawGaussianDistribution_boundSet]
      shape_hasLaw := hshape_law
      color_hasLaw := hC_law
      color_indep := hC_ind
      texture_hasLaw := hT_law
      texture_indep := hT_ind }
  have hL_CT : IndepFun (fun ω m ↦ env.leaf m ω) (fun ω ↦ (fun m ↦ C m ω, fun x ↦ T x ω))
      env.measure := by
    have hfst_snd : IndepFun (Prod.fst : Ω₀ × Ω₁ → Ω₀) (Prod.snd : Ω₀ × Ω₁ → Ω₁) env.measure := by
      rw [hmeas_eq]
      exact indepFun_prod measurable_id measurable_id
    have hm_L : Measurable (fun ω₀ : Ω₀ ↦ fun m ↦ env₀.leaf m ω₀) := measurable_pi_iff.mpr fun m ↦
      (isConnectedRandomClosedSet_iff.mp (env₀.isConnectedRandomClosedSet_leaf m)).1.2
    have hcomp_L : (fun ω m ↦ env.leaf m ω) = (fun ω₀ m ↦ env₀.leaf m ω₀) ∘ Prod.fst := by
      funext ω m
      exact powerLawGaussianFullEnv_leaf s rMin rMax μC σC σT hs h0 hlt m ω
    rw [hcomp_L]
    exact hfst_snd.comp hm_L measurable_id
  have hCT_ind : IndepFun (fun ω m ↦ C m ω) (fun ω x ↦ T x ω) env.measure := by
    let μCT :=
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩).prod
        (Measure.infinitePi fun _ : A ↦ gaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩)
    have hmp_snd : MeasurePreserving (Prod.snd : Ω₀ × Ω₁ → Ω₁) env.measure μCT := by
      rw [hmeas_eq]; exact measurePreserving_snd
    have hind : IndepFun (Prod.fst : (ℕ → ℝ) × (A → ℝ) → ℕ → ℝ)
        (Prod.snd : (ℕ → ℝ) × (A → ℝ) → A → ℝ) μCT :=
      indepFun_prod measurable_id measurable_id
    refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun u v hu hv ↦ ?_
    change env.measure (Prod.snd ⁻¹' (Prod.fst ⁻¹' u ∩ Prod.snd ⁻¹' v)) =
      env.measure (Prod.snd ⁻¹' (Prod.fst ⁻¹' u)) * env.measure (Prod.snd ⁻¹' (Prod.snd ⁻¹' v))
    rw [hmp_snd.measure_preimage
        ((hu.preimage measurable_fst).inter (hv.preimage measurable_snd)).nullMeasurableSet,
      hmp_snd.measure_preimage (hu.preimage measurable_fst).nullMeasurableSet,
      hmp_snd.measure_preimage (hv.preimage measurable_snd).nullMeasurableSet]
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) u v hu hv
  exact ⟨hpart, hhas, hL_CT, hCT_ind⟩

/-- Bridge connecting `HasDeadLeavesDistribution` to `orderedPosterior_eq_prod`: any realization
of a `DeadLeavesDistribution E` with discrete color/texture PMFs `p_c, p_t` satisfies the exact
ordered posterior factorization. -/
theorem orderedPosterior_eq_prod_of_hasDeadLeavesDistribution {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [Fintype E] [MeasurableSingletonClass E]
    [AddCommGroup E] [MeasurableAdd₂ E]
    {env : DeadLeavesEnvironment Ω} {A : Set (EuclideanSpace ℝ (Fin 2))}
    {C : ℕ → Ω → E} {T : A → Ω → E} {distFam : DeadLeavesDistribution E}
    (hdist : HasDeadLeavesDistribution env A C T distFam)
    (hpart : IsDeadLeavesPartition env A) {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A) {n : ℕ}
    {v : Fin n → Finset (EuclideanSpace ℝ (Fin 2))} (hv : IsOrderedFinpartition a v)
    (hCm : ∀ m, Measurable (C m)) (hTm : ∀ x : a, Measurable (fun ω ↦ T ⟨x.1, haA x.2⟩ ω))
    (hL_CT : IndepFun (fun ω m ↦ env.leaf m ω)
      (fun ω ↦ (fun m ↦ C m ω, fun x : a ↦ T ⟨x.1, haA x.2⟩ ω)) env.measure)
    (hCT_ind : IndepFun (fun ω m ↦ C m ω) (fun ω (x : a) ↦ T ⟨x.1, haA x.2⟩ ω) env.measure)
    (s : a → E) :
    let T_a : a → Ω → E := fun x ω ↦ T ⟨x.1, haA x.2⟩ ω
    let p_c : E → ℝ := fun c ↦ (distFam.colorDist {c}).toReal
    let p_t : E → ℝ := fun t ↦ (distFam.textureDist {t}).toReal
    (env.measure[orderedLeafEvent env.leaf a v |
        {ω | ∀ x : a, generatedDeadLeavesImage env a C T_a x ω = s x}]).toReal =
      (∏ i : Fin n,
          (∑ c : E, p_c c * ∏ x : v i, p_t (s ⟨x.1, hv.subset i x.2⟩ - c)) *
          ((env.measure (leafHitEq env.leaf i.1 (remainingPixels a v i) (v i))).toReal /
            (env.measure (leafHitNonempty env.leaf i.1 (remainingPixels a v i))).toReal)) /
        (env.measure {ω | ∀ x : a, generatedDeadLeavesImage env a C T_a x ω = s x}).toReal := by
  intro T_a p_c p_t
  have hT_ind : iIndepFun T_a env.measure := by
    have hinj : Function.Injective (fun x : a ↦ (⟨x.1, haA x.2⟩ : A)) := fun x y h ↦
      Subtype.ext (by simpa using congrArg (fun p : A ↦ p.1) h)
    exact hdist.texture_indep.precomp hinj
  have hp_c : ∀ m c, (env.measure (C m ⁻¹' {c})).toReal = p_c c := fun m c ↦ by
    rw [← Measure.map_apply (hCm m) (MeasurableSet.singleton c), (hdist.color_hasLaw m).map_eq]
  have hp_t : ∀ x t, (env.measure (T_a x ⁻¹' {t})).toReal = p_t t := fun x t ↦ by
    rw [← Measure.map_apply (hTm x) (MeasurableSet.singleton t),
      (hdist.texture_hasLaw ⟨x.1, haA x.2⟩).map_eq]
  exact orderedPosterior_eq_prod env hpart haA hv hCm hTm hdist.color_indep hT_ind hL_CT hCT_ind
    hp_c hp_t s

/-- Bridge connecting `HasDeadLeavesDistribution` to `gaussianDeadLeaves_hasPDF`: when a
`DeadLeavesDistribution ℝ` uses Gaussian colors `N(μC, σC^2)` and Gaussian textures
`N(0, σT^2)` (`0 < σT`), conditioning on `orderedLeafEvent env.leaf a v` of positive probability
gives an image law with explicit Gaussian block PDF (`likelihood.tex:52-67`). -/
theorem gaussianDeadLeaves_hasPDF_of_hasDeadLeavesDistribution {Ω : Type*} [MeasurableSpace Ω]
    {env : DeadLeavesEnvironment Ω} {A : Set (EuclideanSpace ℝ (Fin 2))}
    {C : ℕ → Ω → ℝ} {T : A → Ω → ℝ} {distFam : DeadLeavesDistribution ℝ}
    (hdist : HasDeadLeavesDistribution env A C T distFam)
    {μC σC σT : ℝ} (hσT : 0 < σT)
    (hcol : distFam.colorDist = gaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩)
    (htex : distFam.textureDist = gaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩)
    {a : Finset (EuclideanSpace ℝ (Fin 2))} (haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A)
    {n : ℕ} {v : Fin n → Finset (EuclideanSpace ℝ (Fin 2))} (hv : IsOrderedFinpartition a v)
    (hCm : ∀ m, Measurable (C m)) (hTm : ∀ x : a, Measurable (fun ω ↦ T ⟨x.1, haA x.2⟩ ω))
    (hL_CT : IndepFun (fun ω m ↦ env.leaf m ω)
      (fun ω ↦ (fun m ↦ C m ω, fun x : a ↦ T ⟨x.1, haA x.2⟩ ω)) env.measure)
    (hCT_ind : IndepFun (fun ω m ↦ C m ω) (fun ω (x : a) ↦ T ⟨x.1, haA x.2⟩ ω) env.measure)
    (hev_pos : env.measure (orderedLeafEvent env.leaf a v) ≠ 0) :
    let P_cond := env.measure[|orderedLeafEvent env.leaf a v]
    let T_a : a → Ω → ℝ := fun x ω ↦ T ⟨x.1, haA x.2⟩ ω
    let _ : IsProbabilityMeasure P_cond := by
      have _ := env.isProb
      exact cond_isProbabilityMeasure hev_pos
    HasPDF (fun ω x ↦ generatedDeadLeavesImage env a C T_a x ω) P_cond volume := by
  intro P_cond T_a _
  have _ := env.isProb
  let ev := orderedLeafEvent env.leaf a v
  have hev_meas : MeasurableSet ev := measurableSet_orderedLeafEvent
    (fun m ↦ (isConnectedRandomClosedSet_iff.mp (env.isConnectedRandomClosedSet_leaf m)).1.2) a v
  have hT_ind : iIndepFun T_a env.measure := by
    have hinj : Function.Injective (fun x : a ↦ (⟨x.1, haA x.2⟩ : A)) := fun x y h ↦
      Subtype.ext (by simpa using congrArg (fun p : A ↦ p.1) h)
    exact hdist.texture_indep.precomp hinj
  let visSet : Fin n → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ (v i : Set _)
  let K := {k : Fin n → ℕ // StrictMono k}
  let R : K → Set (ℕ → Closeds (EuclideanSpace ℝ (Fin 2))) := fun k ↦
    {c | (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ m, (c m : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ i : Fin n, visiblePart (fun m ↦ (c m : Set (EuclideanSpace ℝ (Fin 2))))
        (a : Set (EuclideanSpace ℝ (Fin 2))) (k.1 i) = visSet i}
  let E_k : K → Set Ω := fun k ↦ (fun ω m ↦ env.leaf m ω) ⁻¹' R k
  have hm_leaf : ∀ m, Measurable (env.leaf m) := fun m ↦
    (isConnectedRandomClosedSet_iff.mp (env.isConnectedRandomClosedSet_leaf m)).1.2
  have hR_meas : ∀ k : K, MeasurableSet (R k) := fun k ↦ by
    have hcov_eq : {c : ℕ → Closeds (EuclideanSpace ℝ (Fin 2)) |
          (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ m, (c m : Set _)} =
        ⋂ x ∈ a, ⋃ m, Function.eval m ⁻¹' {C : Closeds (EuclideanSpace ℝ (Fin 2)) |
          x ∈ (C : Set _)} := by ext c; simp [Set.subset_def]
    have hvis_m : ∀ i : Fin n, MeasurableSet {c : ℕ → Closeds (EuclideanSpace ℝ (Fin 2)) |
        visiblePart (fun m ↦ (c m : Set (EuclideanSpace ℝ (Fin 2))))
          (a : Set (EuclideanSpace ℝ (Fin 2))) (k.1 i) = visSet i} := fun i ↦ by
      let memX : EuclideanSpace ℝ (Fin 2) → Set (ℕ → Closeds (EuclideanSpace ℝ (Fin 2))) :=
        fun x ↦ (Function.eval (k.1 i) ⁻¹' {C : Closeds _ | x ∈ (C : Set _)}) ∩
          ⋂ j ∈ Finset.range (k.1 i), (Function.eval j ⁻¹' {C : Closeds _ | x ∈ (C : Set _)})ᶜ
      have hm_memX : ∀ x, MeasurableSet (memX x) := fun x ↦
        ((measurableSet_mem_closeds x).preimage (measurable_pi_apply (k.1 i))).inter
          (Finset.measurableSet_biInter _ fun j _ ↦
            ((measurableSet_mem_closeds x).preimage (measurable_pi_apply j)).compl)
      have heq : {c : ℕ → Closeds (EuclideanSpace ℝ (Fin 2)) |
            visiblePart (fun m ↦ (c m : Set (EuclideanSpace ℝ (Fin 2))))
              (a : Set (EuclideanSpace ℝ (Fin 2))) (k.1 i) = visSet i} =
          (⋂ x ∈ v i, memX x) ∩ (⋂ x ∈ a \ v i, (memX x)ᶜ) := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_compl_iff, Finset.mem_sdiff, memX, Set.mem_preimage, Finset.mem_range, visSet]
        constructor
        · intro h
          refine ⟨fun x hxv ↦ ?_, fun x ⟨hxa, hxw⟩ hxmem ↦ hxw ?_⟩
          · have hx := (Set.ext_iff.mp h x).mpr hxv
            exact ⟨(mem_visiblePart_iff.mp hx).1, fun j hj ↦ (mem_visiblePart_iff.mp hx).2.1 j hj⟩
          · exact (Set.ext_iff.mp h x).mp (mem_visiblePart_iff.mpr ⟨hxmem.1, hxmem.2, hxa⟩)
        · rintro ⟨hw, haw⟩; ext x; simp only [mem_visiblePart_iff, Finset.mem_coe]
          exact ⟨fun ⟨hxm, hocc, hxa⟩ ↦ by_contra fun hxw ↦ haw x ⟨hxa, hxw⟩ ⟨hxm, hocc⟩,
            fun hxw ↦ ⟨(hw x hxw).1, (hw x hxw).2, hv.subset i hxw⟩⟩
      rw [heq]
      exact (Finset.measurableSet_biInter _ fun x _ ↦ hm_memX x).inter
        (Finset.measurableSet_biInter _ fun x _ ↦ (hm_memX x).compl)
    have hR_eq : R k = {c : ℕ → Closeds (EuclideanSpace ℝ (Fin 2)) |
          (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ m, (c m : Set _)} ∩
        ⋂ i : Fin n, {c : ℕ → Closeds (EuclideanSpace ℝ (Fin 2)) |
          visiblePart (fun m ↦ (c m : Set (EuclideanSpace ℝ (Fin 2))))
            (a : Set (EuclideanSpace ℝ (Fin 2))) (k.1 i) = visSet i} := by ext c; simp [R]
    rw [hR_eq, hcov_eq]
    exact (Finset.measurableSet_biInter _ fun x _ ↦ MeasurableSet.iUnion fun m ↦
      (measurableSet_mem_closeds x).preimage (measurable_pi_apply m)).inter
      (MeasurableSet.iInter hvis_m)
  have hEk_meas : ∀ k : K, MeasurableSet (E_k k) := fun k ↦
    (hR_meas k).preimage (measurable_pi_iff.mpr hm_leaf)
  have hdisj : Pairwise (Function.onFun Disjoint E_k) := fun k₁ k₂ hne ↦ by
    change Disjoint (E_k k₁) (E_k k₂); rw [Set.disjoint_left]; intro ω h1 h2; apply hne; ext i
    rcases (isOrderedFinpartition_iff.mp hv).1 i with ⟨x, hxi⟩
    let s_leaf : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun m ↦ (env.leaf m ω : Set _)
    have hx1 : x ∈ visiblePart s_leaf (a : Set _) (k₁.1 i) := by rw [h1.2 i]; exact hxi
    have hx2 : x ∈ visiblePart s_leaf (a : Set _) (k₂.1 i) := by rw [h2.2 i]; exact hxi
    by_contra hki
    exact Set.disjoint_left.mp (disjoint_visiblePart s_leaf (a : Set _) hki) hx1 hx2
  have hunion : ev = ⋃ k : K, E_k k := by
    ext ω
    simp only [ev, mem_orderedLeafEvent_iff, Set.mem_iUnion, E_k, Set.mem_preimage, R, visSet,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hcov, k, hk, hvis⟩ ↦ ⟨⟨k, hk⟩, hcov, hvis⟩,
      fun ⟨⟨k, hk⟩, hcov, hvis⟩ ↦ ⟨hcov, k, hk, hvis⟩⟩
  let part_v : IsPartitionOf visSet (a : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hv' := isOrderedFinpartition_iff.mp hv
    refine isPartitionOf_iff.mpr ⟨fun i j hij ↦ Finset.disjoint_coe.mpr (hv'.2.1 hij), ?_⟩
    ext x; simp only [mem_iUnion, visSet, Finset.mem_coe]
    rw [← hv'.2.2, Finset.mem_biUnion]
    exact ⟨fun ⟨i, hx⟩ ↦ ⟨i, Finset.mem_univ i, hx⟩, fun ⟨i, _, hx⟩ ↦ ⟨i, hx⟩⟩
  let μ_v : a → Fin n := fun x ↦ membershipFun part_v ⟨x.1, x.2⟩
  have hμ_v : ∀ x : a, ∀ i : Fin n, μ_v x = i ↔ x.1 ∈ v i := fun x i ↦
    membershipFun_eq_iff part_v ⟨x.1, x.2⟩ i
  let targetDens : (a → ℝ) → ℝ≥0∞ := fun s ↦
    ∏ i : Fin n, TauCeti.Probability.multivariateGaussianPDF
      (WithLp.toLp 2 fun _ ↦ μC) (gaussianLeafCov (v i) σC σT)
      (WithLp.toLp 2 fun x : v i ↦ s ⟨x.1, hv.subset i x.2⟩)
  let target : Measure (a → ℝ) := (volume : Measure (a → ℝ)).withDensity targetDens
  have hm_target : Measurable targetDens :=
    Finset.measurable_fun_prod Finset.univ fun i _ ↦
      (TauCeti.Probability.measurable_multivariateGaussianPDF
        (WithLp.toLp 2 fun _ ↦ μC) (gaussianLeafCov (v i) σC σT)).comp
        ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun (x : v i) ↦
          measurable_pi_apply (⟨x.1, hv.subset i x.2⟩ : a)))
  have hm_img : Measurable (fun ω x ↦ generatedDeadLeavesImage env a C T_a x ω) := by
    refine measurable_pi_iff.mpr fun x ↦ ?_
    simp_rw [generatedDeadLeavesImage_apply]
    refine Measurable.add ?_ (hTm x)
    intro U hU
    have hpre : (fun ω ↦ C (generatedLeafIndex env a x ω) ω) ⁻¹' U =
        ⋃ m : ℕ, (generatedLeafIndex env a x ⁻¹' {m}) ∩ (C m ⁻¹' U) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨generatedLeafIndex env a x ω, ⟨rfl, h⟩⟩, fun ⟨m, hm, hU'⟩ ↦ hm ▸ hU'⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun m ↦
      ((measurable_generatedLeafIndex env a x) (MeasurableSet.singleton m)).inter (hCm m hU)
  have hlaw_cond : HasLaw (fun ω x ↦ generatedDeadLeavesImage env a C T_a x ω) target P_cond := by
    refine ⟨hm_img.aemeasurable, ?_⟩
    have hstep : ∀ k : K, ∀ U : Set (a → ℝ), MeasurableSet U →
        env.measure ((fun ω x ↦ generatedDeadLeavesImage env a C T_a x ω) ⁻¹' U ∩ E_k k) =
          env.measure (E_k k) * target U := by
      intro k U hU
      let obs_k : Set Ω := (fun ω ↦ (fun m ↦ C m ω, fun x ↦ T_a x ω)) ⁻¹'
        ((fun p : (ℕ → ℝ) × (a → ℝ) ↦ fun x ↦ p.1 (k.1 (μ_v x)) + p.2 x) ⁻¹' U)
      have hm_sub : Measurable (fun p : (ℕ → ℝ) × (a → ℝ) ↦
          fun x : a ↦ p.1 (k.1 (μ_v x)) + p.2 x) :=
        measurable_pi_iff.mpr fun x ↦
          ((measurable_pi_apply (k.1 (μ_v x))).comp measurable_fst).add
            ((measurable_pi_apply x).comp measurable_snd)
      have hSk_meas : MeasurableSet
          ((fun p : (ℕ → ℝ) × (a → ℝ) ↦ fun x : a ↦ p.1 (k.1 (μ_v x)) + p.2 x) ⁻¹' U) :=
        hU.preimage hm_sub
      have hinter_eq : (fun ω x ↦ generatedDeadLeavesImage env a C T_a x ω) ⁻¹' U ∩ E_k k =
          E_k k ∩ obs_k := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, obs_k, generatedDeadLeavesImage_apply]
        have hid : ∀ hk : ω ∈ E_k k, ∀ x : a, generatedLeafIndex env a x ω = k.1 (μ_v x) :=
          fun hk x ↦ generatedLeafIndex_eq_of_mem_visiblePart env
            (hk.2 (μ_v x) ▸ (hμ_v x (μ_v x)).mp rfl)
        constructor
        · rintro ⟨hUω, hk⟩
          refine ⟨hk, ?_⟩
          convert hUω using 1
          funext x; rw [hid hk x]
        · rintro ⟨hk, hUω⟩
          refine ⟨?_, hk⟩
          convert hUω using 1
          funext x; rw [hid hk x]
      have hCkT : IndepFun (fun ω i ↦ C (k.1 i) ω) (fun ω x ↦ T_a x ω) env.measure :=
        hCT_ind.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (k.1 i)) measurable_id
      have hC_law_k : ∀ i : Fin n,
          HasLaw (C (k.1 i)) (gaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩) env.measure := fun i ↦ by
        rw [← hcol]; exact hdist.color_hasLaw (k.1 i)
      have hT_law_a : ∀ x : a,
          HasLaw (T_a x) (gaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩) env.measure := fun x ↦ by
        rw [← htex]; exact hdist.texture_hasLaw ⟨x.1, haA x.2⟩
      have hwd := gaussianDeadLeaves_withDensity hv hμ_v hσT
        (hdist.color_indep.precomp k.2.injective) hC_law_k hT_ind hT_law_a hCkT
      have hm_fk : Measurable (fun ω x ↦ deadLeavesImage μ_v (fun i ω ↦ C (k.1 i) ω) T_a x ω) := by
        simp_rw [deadLeavesImage_apply]
        exact measurable_pi_iff.mpr fun x ↦ (hCm (k.1 (μ_v x))).add (hTm x)
      have hpre_eq : obs_k =
          (fun ω x ↦ deadLeavesImage μ_v (fun i ω ↦ C (k.1 i) ω) T_a x ω) ⁻¹' U := by
        ext ω
        simp only [obs_k, deadLeavesImage_apply, Set.mem_preimage]
      have hobs_eq : env.measure obs_k = target U := by
        rw [hpre_eq, ← Measure.map_apply hm_fk hU, hwd.map_eq]
      rw [hinter_eq,
        (indepFun_iff_measure_inter_preimage_eq_mul.mp hL_CT) (R k) _ (hR_meas k) hSk_meas]
      exact congrArg (env.measure (E_k k) * ·) hobs_eq
    ext U hU
    dsimp only [P_cond]
    rw [Measure.map_apply hm_img hU, cond_apply hev_meas,
      show ev ∩ (fun ω x ↦ generatedDeadLeavesImage env a C T_a x ω) ⁻¹' U =
        ⋃ k : K, (fun ω x ↦ generatedDeadLeavesImage env a C T_a x ω) ⁻¹' U ∩ E_k k by
        rw [Set.inter_comm, hunion, Set.inter_iUnion],
      measure_iUnion (fun _ _ hne ↦
        (hdisj hne).mono Set.inter_subset_right Set.inter_subset_right)
        (fun k ↦ (hU.preimage hm_img).inter (hEk_meas k))]
    simp_rw [hstep _ U hU]
    rw [ENNReal.tsum_mul_right, ← measure_iUnion hdisj hEk_meas, ← hunion,
      ← mul_assoc, ENNReal.inv_mul_cancel hev_pos (measure_ne_top env.measure ev), one_mul]
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity hm_target.aemeasurable hlaw_cond

/-- Concrete joint intended-domain non-vacuity witness on `powerLawGaussianFullEnv 1 (1/4) 2`
for the two-pixel ordered partition `v = ![{(0, 0)}, {(1, 0)}]`: `orderedLeafEvent` has
strictly positive probability, `HasDeadLeavesDistribution` holds, and the conditional dead leaves
image has a genuine multivariate Gaussian block PDF. -/
theorem powerLawGaussian_joint_witness (μC σC σT : ℝ) (hσT : 0 < σT) :
    let env := powerLawGaussianFullEnv 1 (1 / 4) 2 μC σC σT (by norm_num) (by norm_num)
      (by norm_num)
    let distFam := powerLawGaussianDistribution 1 (1 / 4) 2 μC σC σT (by norm_num) (by norm_num)
      (by norm_num)
    let A := closedSquareSet 1
    let C : ℕ →
        (((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × ((ℕ → ℝ) × (A → ℝ))) → ℝ :=
      fun i ω ↦ ω.2.1 i
    let T : A →
        (((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × ((ℕ → ℝ) × (A → ℝ))) → ℝ :=
      fun x ω ↦ ω.2.2 x
    let x₀ := EuclideanGeometry.planarPoint 0 0
    let x₁ := EuclideanGeometry.planarPoint 1 0
    let a : Finset (EuclideanSpace ℝ (Fin 2)) := {x₀, x₁}
    let v : Fin 2 → Finset (EuclideanSpace ℝ (Fin 2)) := ![{x₀}, {x₁}]
    ∀ haA : (a : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A,
      let T_a : a →
          (((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)) × ((ℕ → ℝ) × (A → ℝ))) → ℝ :=
        fun x ω ↦ T ⟨x.1, haA x.2⟩ ω
      IsDeadLeavesPartition env A ∧
        HasDeadLeavesDistribution env A C T distFam ∧
        0 < (env.measure (orderedLeafEvent env.leaf a v)).toReal ∧
        (∀ hev : env.measure (orderedLeafEvent env.leaf a v) ≠ 0,
          have _ : IsProbabilityMeasure (env.measure[|orderedLeafEvent env.leaf a v]) := by
            have _ := env.isProb
            exact cond_isProbabilityMeasure hev
          HasPDF (fun ω x ↦ generatedDeadLeavesImage env a C T_a x ω)
            (env.measure[|orderedLeafEvent env.leaf a v]) volume) := by
  intro env distFam A C T x₀ x₁ a v haA T_a
  obtain ⟨hpart, hhas, hL_CT, hCT_ind⟩ :=
    powerLawGaussianFullEnv_spec 1 (1 / 4) 2 μC σC σT (by norm_num) (by norm_num) (by norm_num)
  have _ := env.isProb
  let Ω₀ := (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → ℝ)
  let Ω₁ := (ℕ → ℝ) × (A → ℝ)
  let env₀ := powerLawEnvironment 1 (1 / 4) 2 (by norm_num) (by norm_num) (by norm_num)
  have _ := env₀.isProb
  have _ := instIsProbabilityMeasureGaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩
  have _ := instIsProbabilityMeasureGaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩
  have hmeas_eq : env.measure =
      env₀.measure.prod
        ((Measure.infinitePi fun _ : ℕ ↦ gaussianReal μC ⟨σC ^ 2, sq_nonneg σC⟩).prod
          (Measure.infinitePi fun _ : A ↦ gaussianReal 0 ⟨σT ^ 2, sq_nonneg σT⟩)) := by
    rw [powerLawGaussianFullEnv_measure]; rfl
  have hmp_fst : MeasurePreserving (Prod.fst : Ω₀ × Ω₁ → Ω₀) env.measure env₀.measure := by
    rw [hmeas_eq]; exact measurePreserving_fst
  have hev_pre : orderedLeafEvent env.leaf a v =
      Prod.fst ⁻¹' orderedLeafEvent env₀.leaf a v := by
    ext ω
    simp only [mem_orderedLeafEvent_iff, Set.mem_preimage]
    have hleaf_eq : (fun k ↦ (env.leaf k ω : Set (EuclideanSpace ℝ (Fin 2)))) =
        fun k ↦ (env₀.leaf k ω.1 : Set (EuclideanSpace ℝ (Fin 2))) := by
      funext k
      exact congrArg SetLike.coe (powerLawGaussianFullEnv_leaf 1 (1 / 4) 2 μC σC σT _ _ _ k ω)
    rw [hleaf_eq]
  have hm₀ : MeasurableSet (orderedLeafEvent env₀.leaf a v) :=
    measurableSet_orderedLeafEvent
      (fun m ↦ (isConnectedRandomClosedSet_iff.mp (env₀.isConnectedRandomClosedSet_leaf m)).1.2)
      a v
  have hmeas_eq_ev : env.measure (orderedLeafEvent env.leaf a v) =
      env₀.measure (orderedLeafEvent env₀.leaf a v) := by
    rw [hev_pre, hmp_fst.measure_preimage hm₀.nullMeasurableSet]
  obtain ⟨hv, _, hpos0, _⟩ := powerLawEnvironment_twoPixel_witness
  have hpos_ev : 0 < (env.measure (orderedLeafEvent env.leaf a v)).toReal := by
    simpa only [hmeas_eq_ev] using hpos0
  refine ⟨hpart, hhas, hpos_ev, fun hev_ne ↦ ?_⟩
  have hCm : ∀ m, Measurable (C m) := fun m ↦
    (measurable_pi_apply m).comp (measurable_fst.comp measurable_snd)
  have hTm : ∀ x : a, Measurable (T_a x) := fun x ↦
    (measurable_pi_apply (⟨x.1, haA x.2⟩ : A)).comp (measurable_snd.comp measurable_snd)
  have hm_proj : Measurable (fun (f : A → ℝ) (x : a) ↦ f ⟨x.1, haA x.2⟩) :=
    measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (⟨x.1, haA x.2⟩ : A)
  have hL_CT_a : IndepFun (fun ω m ↦ env.leaf m ω)
      (fun ω ↦ (fun m ↦ C m ω, fun x : a ↦ T ⟨x.1, haA x.2⟩ ω)) env.measure :=
    hL_CT.comp measurable_id (measurable_fst.prodMk (hm_proj.comp measurable_snd))
  have hCT_a : IndepFun (fun ω m ↦ C m ω) (fun ω (x : a) ↦ T ⟨x.1, haA x.2⟩ ω) env.measure :=
    hCT_ind.comp measurable_id hm_proj
  exact gaussianDeadLeaves_hasPDF_of_hasDeadLeavesDistribution hhas hσT
    (powerLawGaussianDistribution_colorDist 1 (1 / 4) 2 μC σC σT _ _ _)
    (powerLawGaussianDistribution_textureDist 1 (1 / 4) 2 μC σC σT _ _ _)
    haA hv hCm hTm hL_CT_a hCT_a hev_ne

end DeadLeavesDistributionRealization

end Papers.arxiv_2512_05539
