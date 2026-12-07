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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.MetricSpace.Closeds
public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration

/-!
# Dead Leaves Model: Generative Process, Partitions, and Discretization

Formalization of Appendix A (`appendix.tex:4-13`) and Section 2 (`dead_leaves_model.tex`) of
Mahncke, Ott, Reining, and Wallis, *"Ideal Observer for Segmentation of Dead Leaves Images"*
(`arXiv:2512.05539v3`).

## Main declarations

* `fellTopology`, `hitOrMissMeasurableSpace`, `fellTopology_le_hausdorff`,
  `hitOrMissMeasurableSpace_le_borel`, `fellTopology_eq_hausdorff_on_compact_subset`,
  `IsRandomClosedSet`, `IsConnectedRandomClosedSet`: Molchanov's Fell hit-or-miss topology and
  σ-algebra, Hausdorff-Borel comparison, equivalence on compact-contained closed sets, and
  measurable random closed sets on `TopologicalSpace.Closeds E` (Definition 7, `appendix.tex:8-13`).
* `translateCloseds`, `continuous_translateCloseds`, `DeadLeavesEnvironment`: environment of i.i.d.
  random connected closed shapes translated by independent uniform planar positions on a bounded set
  (Definition 1, `dead_leaves_model.tex:33-44`), plus `iIndepFun_leaf`, `identDistrib_leaf`, and
  canonical `Measure.infinitePi` realization `canonicalEnvironment`.
* `visiblePart`, `occludedPart`, `IsInvisible`, `disjoint_visiblePart`,
  `boundary_belongs_to_occluding`: visible and occluded leaf regions under front-to-back occlusion
  (Definition 2 and Remark 1, `dead_leaves_model.tex:163-176`).
* `IsPartitionOf`, `IsDeadLeavesPartition`, `card_finpartition_eq_bell`, `bell_nine_eq`,
  `ncard_nonempty_visiblePart_le`: random dead leaves partition (Definition 3,
  `dead_leaves_model.tex:181-193`) and Bell-number discretization (`Nat.bell 9 = 21147`).
* `membershipFun`, `deadLeavesImage`, `DeadLeavesDistribution`, `HasDeadLeavesDistribution`:
  membership map (Definition 4, `dead_leaves_model.tex:222-227`), additive color-plus-texture
  image (Definition 5, `dead_leaves_model.tex:296-304`), and distribution family (Definition 6,
  `dead_leaves_model.tex:440-448`).
* `powerLawDensity`, `integral_powerLawDensity_eq_one`, `boundedSquare`, `volume_boundedSquare`,
  `uniformPositionDensity`, `mem_boundedSquare_of_exists_dist_le`: power-law radius distribution
  (Eq. (1), `dead_leaves_model.tex:482-487`) and padded uniform position density.
* `dlmLoopStep`, `dlmLoopRun`, `dlmLoopRun_spec`: discrete simulation algorithm
  (Algorithm 1, `dead_leaves_model.tex:508-533`) loop invariant and exact agreement with
  `visiblePart`.
* `ex1Pos`, `ex1Radius`, `ex1Leaf`, `ex1PartOne`, `ex1PartTwo`, `ex1PartThree`: explicit
  verification of the paper's three-disk running example (Examples 1–2,
  `dead_leaves_model.tex:56-123, 232-277`).

## Source correspondence

* Appendix A (`appendix.tex:4-13`): Definition 7 (random closed set).
* Section 2 (`dead_leaves_model.tex`): Definition 1 (environment), Example 1, Definition 2
  (visible parts), Definition 3 (partition), Discretization remark (`Nat.bell`), Definition 4
  (membership function), Example 2, Definition 5 (dead leaves image), Definition 6 (dead leaves
  model), Eq. (1) (power-law distribution), Algorithm 1.

## Formalization notes

* `Closeds E` is equipped with the scoped Hausdorff-metric Borel σ-algebra
  `instMeasurableSpaceCloseds` (`borel (Closeds E)`). Molchanov's Fell topology (`fellTopology E`)
  and hit-or-miss σ-algebra (`hitOrMissMeasurableSpace E`) are explicitly formalized below, where
  we prove `hitOrMissMeasurableSpace E ≤ borel (Closeds E)` and exact topological equivalence on
  any compact-contained family `{C : Closeds E // (C : Set E) ⊆ K₀}` (including compact disk
  leaves).
-/

public section

namespace Papers.arxiv_2512_05539

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise

/-! ### Scoped Borel σ-algebra and Molchanov's Fell hit-or-miss structure on `Closeds` -/

/-- Scoped Borel measurable space structure on `TopologicalSpace.Closeds E` from the Hausdorff
topology (Definition 7, `appendix.tex:8-13`). -/
scoped instance instMeasurableSpaceCloseds (E : Type*) [UniformSpace E] :
    MeasurableSpace (Closeds E) :=
  borel (Closeds E)

/-- Scoped `BorelSpace` witness pairing `instMeasurableSpaceCloseds` with the topology on
`Closeds E`. -/
scoped instance instBorelSpaceCloseds (E : Type*) [UniformSpace E] :
    BorelSpace (Closeds E) :=
  ⟨rfl⟩

/-- Molchanov's Fell hit-or-miss topology on `TopologicalSpace.Closeds E` (Definition 7,
`appendix.tex:8`), generated by miss sets `{C | Disjoint (C : Set E) K}` for compact `K` and hit
sets `{C | ((C : Set E) ∩ G).Nonempty}` for open `G`. -/
@[instance_reducible]
def fellTopology (E : Type*) [TopologicalSpace E] : TopologicalSpace (Closeds E) :=
  TopologicalSpace.generateFrom
    ({S : Set (Closeds E) | ∃ K : Set E, IsCompact K ∧
        S = {C : Closeds E | Disjoint (C : Set E) K}} ∪
     {S : Set (Closeds E) | ∃ G : Set E, IsOpen G ∧
        S = {C : Closeds E | ((C : Set E) ∩ G).Nonempty}})

/-- Molchanov's Fell hit-or-miss σ-algebra on `TopologicalSpace.Closeds E` (Definition 7,
`appendix.tex:8`), generated by compact hitting events `{C | ((C : Set E) ∩ K).Nonempty}`. -/
@[instance_reducible]
def hitOrMissMeasurableSpace (E : Type*) [TopologicalSpace E] : MeasurableSpace (Closeds E) :=
  MeasurableSpace.generateFrom
    {S : Set (Closeds E) | ∃ K : Set E, IsCompact K ∧
      S = {C : Closeds E | ((C : Set E) ∩ K).Nonempty}}

/-- Point-hitting `{C : Closeds E | x ∈ (C : Set E)}` is measurable in `hitOrMissMeasurableSpace E`
since `{x}` is compact (`appendix.tex:8`). -/
lemma measurableSet_mem_hitOrMiss {E : Type*} [TopologicalSpace E] (x : E) :
    MeasurableSet[hitOrMissMeasurableSpace E] {C : Closeds E | x ∈ (C : Set E)} := by
  have heq : {C : Closeds E | x ∈ (C : Set E)} =
      {C : Closeds E | ((C : Set E) ∩ ({x} : Set E)).Nonempty} := by
    ext C; simp
  rw [heq]
  exact MeasurableSpace.measurableSet_generateFrom ⟨{x}, isCompact_singleton, rfl⟩

/-- Every Fell hit set `{C : Closeds E | ((C : Set E) ∩ G).Nonempty}` for open `G` is open in the
Hausdorff topology on `Closeds E`. -/
lemma isOpen_fellHit_hausdorff {E : Type*} [EMetricSpace E] {G : Set E} (hG : IsOpen G) :
    IsOpen {C : Closeds E | ((C : Set E) ∩ G).Nonempty} := by
  rw [EMetric.isOpen_iff]
  intro C hC
  rcases hC with ⟨x, hxC, hxG⟩
  obtain ⟨ε, hε, hball⟩ := EMetric.isOpen_iff.mp hG x hxG
  refine ⟨ε, hε, fun C' hC' ↦ ?_⟩
  rw [Metric.mem_eball, Closeds.edist_eq] at hC'
  obtain ⟨y, hyC', hxy⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hxC (by
    rw [Metric.hausdorffEDist_comm]; exact hC')
  exact ⟨y, hyC', hball (Metric.mem_eball.mpr (by rw [edist_comm]; exact hxy))⟩

/-- Every Fell miss set `{C : Closeds E | Disjoint (C : Set E) K}` for compact `K` is open in
the Hausdorff topology on `Closeds E`. -/
lemma isOpen_fellMiss_hausdorff {E : Type*} [EMetricSpace E] {K : Set E} (hK : IsCompact K) :
    IsOpen {C : Closeds E | Disjoint (C : Set E) K} := by
  rw [EMetric.isOpen_iff]
  intro C hdisj
  obtain ⟨r, hr_pos, hr_lt⟩ := Metric.exists_pos_forall_lt_edist hK C.isClosed hdisj.symm
  refine ⟨(r : ℝ≥0∞), ENNReal.coe_pos.mpr hr_pos, fun C' hC' ↦ ?_⟩
  rw [Metric.mem_eball, Closeds.edist_eq] at hC'
  change Disjoint (C' : Set E) K
  rw [Set.disjoint_left]
  intro x hxC' hxK
  obtain ⟨y, hyC, hxy⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hxC' hC'
  exact absurd (hr_lt x hxK y hyC) (not_lt.mpr hxy.le)

/-- Every set open in Molchanov's Fell topology is open in the Hausdorff topology on `Closeds E`. -/
lemma fellTopology_le_hausdorff {E : Type*} [EMetricSpace E] :
    (inferInstance : TopologicalSpace (Closeds E)) ≤ fellTopology E := by
  refine TopologicalSpace.le_def.mpr fun U hU ↦ ?_
  induction hU with
  | basic S hS =>
    rcases hS with ⟨K, hK, rfl⟩ | ⟨G, hG, rfl⟩
    · exact isOpen_fellMiss_hausdorff hK
    · exact isOpen_fellHit_hausdorff hG
  | univ => exact isOpen_univ
  | inter _ _ _ _ ih1 ih2 => exact ih1.inter ih2
  | sUnion _ _ ih => exact isOpen_sUnion ih

/-- Molchanov's Fell hit-or-miss σ-algebra is coarser than the Hausdorff Borel σ-algebra on
`Closeds E`. -/
lemma hitOrMissMeasurableSpace_le_borel {E : Type*} [EMetricSpace E] :
    hitOrMissMeasurableSpace E ≤ borel (Closeds E) := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro S ⟨K, hK, rfl⟩
  have heq : {C : Closeds E | ((C : Set E) ∩ K).Nonempty} =
      {C : Closeds E | Disjoint (C : Set E) K}ᶜ := by
    ext C
    simp [Set.not_disjoint_iff_nonempty_inter]
  rw [heq]
  exact (isOpen_fellMiss_hausdorff hK).measurableSet.compl

/-- The Borel σ-algebra of Molchanov's Fell topology is coarser than the Hausdorff Borel
σ-algebra on `Closeds E`. -/
lemma borel_fellTopology_le_borel_hausdorff {E : Type*} [EMetricSpace E] :
    @borel (Closeds E) (fellTopology E) ≤ borel (Closeds E) :=
  MeasurableSpace.generateFrom_le fun _ hs ↦
    (TopologicalSpace.le_def.mp fellTopology_le_hausdorff _ hs).measurableSet

/-- On any compact-contained family `{C : Closeds E // (C : Set E) ⊆ K₀}` (such as compact disk
leaves inside a bounded ball), Molchanov's Fell topology coincides with the Hausdorff metric
topology. -/
theorem fellTopology_eq_hausdorff_on_compact_subset {E : Type*} [EMetricSpace E]
    {K₀ : Set E} (hK₀ : IsCompact K₀) :
    @instTopologicalSpaceSubtype (Closeds E) (fun C ↦ (C : Set E) ⊆ K₀)
      (fellTopology E) =
    (inferInstance : TopologicalSpace {C : Closeds E // (C : Set E) ⊆ K₀}) := by
  refine le_antisymm ?_ ?_
  · rw [TopologicalSpace.le_def]
    intro U hU
    rw [@isOpen_induced_iff _ _ (fellTopology E)]
    have hmem : ∀ C₀ ∈ U, ∃ V : Set (Closeds E), @IsOpen _ (fellTopology E) V ∧
        C₀.1 ∈ V ∧ ∀ C' : {C : Closeds E // (C : Set E) ⊆ K₀}, C'.1 ∈ V → C' ∈ U := by
      intro C₀ hC₀U
      obtain ⟨ε, hε_pos, hε_ball⟩ := EMetric.isOpen_iff.mp hU C₀ hC₀U
      by_cases hC₀_empty : (C₀.1 : Set E) = ∅
      · refine ⟨{C : Closeds E | Disjoint (C : Set E) K₀}, ?_, ?_, fun C' hC'V ↦ ?_⟩
        · exact TopologicalSpace.GenerateOpen.basic _ (Or.inl ⟨K₀, hK₀, rfl⟩)
        · simp [hC₀_empty]
        · have hC'_empty : (C'.1 : Set E) = ∅ :=
            Set.eq_empty_of_forall_notMem fun x hx ↦ Set.disjoint_left.mp hC'V hx (C'.2 hx)
          have hsub : C' = C₀ := Subtype.ext (Closeds.ext (hC'_empty.trans hC₀_empty.symm))
          exact hsub ▸ hC₀U
      · have hC₀_comp : IsCompact (C₀.1 : Set E) := hK₀.of_isClosed_subset C₀.1.isClosed C₀.2
        let δ : ℝ≥0∞ := min (ε / 3) 1
        have hδ_pos : 0 < δ := lt_min (ENNReal.div_pos hε_pos.ne' (by norm_num)) one_pos
        have h2δ_lt : 2 * δ < ε := by
          by_cases htop : ε = ⊤
          · subst htop
            have hle1 : 2 * δ ≤ 2 * (1 : ℝ≥0∞) := by gcongr; exact min_le_right _ _
            exact hle1.trans_lt (by norm_num)
          · have hle2 : 2 * δ ≤ 2 * (ε / 3) := by gcongr; exact min_le_left _ _
            have h23 : 2 * (ε / 3) < ε := by
              rw [mul_div_assoc', ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                mul_comm 2 ε]
              exact ENNReal.mul_lt_mul_right hε_pos.ne' htop (by norm_num)
            exact hle2.trans_lt h23
        have hcov : (C₀.1 : Set E) ⊆ ⋃ x ∈ (C₀.1 : Set E), Metric.eball x δ :=
          fun x hx ↦ Set.mem_biUnion hx (Metric.mem_eball_self hδ_pos)
        obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hC₀_comp.elim_finite_subcover_image
          (fun x _ ↦ Metric.isOpen_eball) hcov
        let G : Set E := ⋃ x ∈ t, Metric.eball x δ
        have hG_open : IsOpen G := isOpen_biUnion fun _ _ ↦ Metric.isOpen_eball
        let K_miss : Set E := K₀ \ G
        have hKm_comp : IsCompact K_miss := hK₀.diff hG_open
        let V_miss : Set (Closeds E) := {C | Disjoint (C : Set E) K_miss}
        let V_hit : Set (Closeds E) := ⋂ x ∈ t, {C | ((C : Set E) ∩ Metric.eball x δ).Nonempty}
        refine ⟨V_miss ∩ V_hit, ?_, ⟨?_, ?_⟩, fun C' ⟨hC'm, hC'h⟩ ↦ ?_⟩
        · exact @IsOpen.inter _ (fellTopology E) _ _
            (TopologicalSpace.GenerateOpen.basic _ (Or.inl ⟨K_miss, hKm_comp, rfl⟩))
            (@Set.Finite.isOpen_biInter _ _ (fellTopology E) t _ ht_fin fun x _ ↦
              TopologicalSpace.GenerateOpen.basic _
                (Or.inr ⟨Metric.eball x δ, Metric.isOpen_eball, rfl⟩))
        · exact Set.disjoint_left.mpr fun _ hx ⟨_, hng⟩ ↦ hng (ht_cov hx)
        · simp only [V_hit, Set.mem_iInter]
          intro x hxt
          exact ⟨x, ht_sub hxt, Metric.mem_eball_self hδ_pos⟩
        · refine hε_ball ?_
          change edist C'.1 C₀.1 < ε
          rw [Closeds.edist_eq]
          refine (Metric.hausdorffEDist_le_of_mem_edist ?_ ?_).trans_lt h2δ_lt
          · intro y hyC'
            have hyG : y ∈ G := by
              by_contra hynG
              exact Set.disjoint_left.mp hC'm hyC' ⟨C'.2 hyC', hynG⟩
            rcases Set.mem_iUnion₂.mp hyG with ⟨x, hxt, hyx⟩
            refine ⟨x, ht_sub hxt, ?_⟩
            exact (Metric.mem_eball.mp hyx).le.trans (le_self_add.trans_eq (two_mul δ).symm)
          · intro z hzC₀
            rcases Set.mem_iUnion₂.mp (ht_cov hzC₀) with ⟨x, hxt, hzx⟩
            rcases Set.mem_iInter₂.mp hC'h x hxt with ⟨w, hwC', hwx⟩
            refine ⟨w, hwC', (edist_triangle z x w).trans ?_⟩
            rw [two_mul]
            exact add_le_add (Metric.mem_eball.mp hzx).le
              (by rw [edist_comm]; exact (Metric.mem_eball.mp hwx).le)
    choose V hV_open hC₀V hV_sub using hmem
    refine ⟨⋃ C₀, ⋃ hC₀ : C₀ ∈ U, V C₀ hC₀, ?_, ?_⟩
    · exact @isOpen_iUnion _ _ (fellTopology E) _ fun C₀ ↦
        @isOpen_iUnion _ _ (fellTopology E) _ fun hC₀ ↦ hV_open C₀ hC₀
    · ext C
      simp only [Set.mem_preimage, Set.mem_iUnion]
      exact ⟨fun ⟨C₀, hC₀U, hCV⟩ ↦ hV_sub C₀ hC₀U C hCV, fun hCU ↦ ⟨C, hCU, hC₀V C hCU⟩⟩
  · rw [TopologicalSpace.le_def]
    intro U hU
    rw [@isOpen_induced_iff _ _ (fellTopology E)] at hU
    rw [isOpen_induced_iff]
    rcases hU with ⟨V, hV, rfl⟩
    exact ⟨V, TopologicalSpace.le_def.mp fellTopology_le_hausdorff V hV, rfl⟩

/-! ### Random closed sets and Minkowski translation -/

section RandomClosedSets

/-- A random closed set into a topological space `E` is a measurable map from a probability space
`(Ω, P)` to the space `TopologicalSpace.Closeds E` of closed subsets of `E`. -/
def IsRandomClosedSet {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace (Closeds E)] (P : Measure Ω) (X : Ω → Closeds E) : Prop :=
  IsProbabilityMeasure P ∧ Measurable X

/-- Definitional characterization of `IsRandomClosedSet`. -/
@[simp, grind =]
lemma isRandomClosedSet_iff {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace (Closeds E)] {P : Measure Ω} {X : Ω → Closeds E} :
    IsRandomClosedSet P X ↔ IsProbabilityMeasure P ∧ Measurable X :=
  Iff.rfl

/-- Every Hausdorff-Borel random closed set is also measurable with respect to Molchanov's Fell
hit-or-miss σ-algebra `hitOrMissMeasurableSpace E` and Fell Borel σ-algebra
`@borel _ (fellTopology E)`. -/
lemma isRandomClosedSet_hitOrMiss_of_isRandomClosedSet {Ω E : Type*} [MeasurableSpace Ω]
    [EMetricSpace E] {P : Measure Ω} {X : Ω → Closeds E}
    (hX : @IsRandomClosedSet Ω E _ _ (borel (Closeds E)) P X) :
    @IsRandomClosedSet Ω E _ _ (hitOrMissMeasurableSpace E) P X ∧
      @IsRandomClosedSet Ω E _ _ (@borel (Closeds E) (fellTopology E)) P X :=
  ⟨⟨hX.1, hX.2.mono le_rfl hitOrMissMeasurableSpace_le_borel⟩,
   ⟨hX.1, hX.2.mono le_rfl borel_fellTopology_le_borel_hausdorff⟩⟩

/-- A random connected closed set is a random closed set whose values are connected sets. -/
def IsConnectedRandomClosedSet {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace (Closeds E)] (P : Measure Ω) (X : Ω → Closeds E) : Prop :=
  IsRandomClosedSet P X ∧ ∀ ω, IsConnected (X ω : Set E)

/-- Definitional characterization of `IsConnectedRandomClosedSet`. -/
@[simp, grind =]
lemma isConnectedRandomClosedSet_iff {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace (Closeds E)] {P : Measure Ω} {X : Ω → Closeds E} :
    IsConnectedRandomClosedSet P X ↔
      (IsProbabilityMeasure P ∧ Measurable X) ∧ ∀ ω, IsConnected (X ω : Set E) :=
  Iff.rfl

/-- Translate a closed set in a topological additive commutative group by a vector `p`. -/
def translateCloseds {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
    (p : E) (C : Closeds E) : Closeds E where
  carrier := (fun x ↦ p + x) '' (C : Set E)
  isClosed' :=
    ((Homeomorph.addLeft p).isClosedEmbedding.isClosed_iff_image_isClosed).mp C.isClosed

/-- Definitional carrier formula for `translateCloseds`. -/
lemma coe_translateCloseds {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] (p : E) (C : Closeds E) :
    (translateCloseds p C : Set E) = (fun x ↦ p + x) '' (C : Set E) := by
  rfl

/-- Membership characterization for `translateCloseds`. -/
@[simp, grind =]
lemma mem_translateCloseds_iff {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] {p x : E} {C : Closeds E} :
    x ∈ translateCloseds p C ↔ x - p ∈ C := by
  change x ∈ (fun y ↦ p + y) '' (C : Set E) ↔ x - p ∈ C
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [add_sub_cancel_left] using hy
  · intro hx
    exact ⟨x - p, hx, add_sub_cancel p x⟩

/-- Translating a connected closed set preserves connectedness. -/
lemma isConnected_translateCloseds {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] {p : E} {C : Closeds E} (hC : IsConnected (C : Set E)) :
    IsConnected (translateCloseds p C : Set E) :=
  hC.image (Homeomorph.addLeft p) (Homeomorph.addLeft p).continuous.continuousOn

private lemma edist_translateCloseds_le {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    {C₁ C₂ : Closeds (EuclideanSpace ℝ (Fin 2))} :
    edist (translateCloseds p₁ C₁) (translateCloseds p₂ C₂) ≤ edist p₁ p₂ + edist C₁ C₂ := by
  have h1 : edist (translateCloseds p₁ C₁) (translateCloseds p₁ C₂) ≤ edist C₁ C₂ := by
    rw [Closeds.edist_eq, Closeds.edist_eq, coe_translateCloseds, coe_translateCloseds,
      Metric.hausdorffEDist_image (isometry_add_left p₁)]
  have h2 : edist (translateCloseds p₁ C₂) (translateCloseds p₂ C₂) ≤ edist p₁ p₂ := by
    rw [Closeds.edist_eq]
    refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨p₂ + x, ⟨x, hx, rfl⟩, ?_⟩
      rw [edist_dist, dist_add_right, ← edist_dist]
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨p₁ + x, ⟨x, hx, rfl⟩, ?_⟩
      rw [edist_dist, dist_add_right, dist_comm, ← edist_dist]
  calc
    edist (translateCloseds p₁ C₁) (translateCloseds p₂ C₂)
        ≤ edist (translateCloseds p₁ C₁) (translateCloseds p₁ C₂) +
            edist (translateCloseds p₁ C₂) (translateCloseds p₂ C₂) := edist_triangle _ _ _
    _ ≤ edist C₁ C₂ + edist p₁ p₂ := add_le_add h1 h2
    _ = edist p₁ p₂ + edist C₁ C₂ := add_comm _ _

/-- Minkowski translation `(p, C) ↦ p + C` is continuous on `ℝ² × Closeds ℝ²` in the Hausdorff
topology. -/
lemma continuous_translateCloseds :
    Continuous (fun q : EuclideanSpace ℝ (Fin 2) × Closeds (EuclideanSpace ℝ (Fin 2)) ↦
      translateCloseds q.1 q.2) := by
  have hlip : LipschitzWith 2
      (fun q : EuclideanSpace ℝ (Fin 2) × Closeds (EuclideanSpace ℝ (Fin 2)) ↦
        translateCloseds q.1 q.2) := by
    intro q₁ q₂
    calc
      edist (translateCloseds q₁.1 q₁.2) (translateCloseds q₂.1 q₂.2)
          ≤ edist q₁.1 q₂.1 + edist q₁.2 q₂.2 := edist_translateCloseds_le
      _ ≤ edist q₁ q₂ + edist q₁ q₂ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = ((2 : ℝ≥0) : ℝ≥0∞) * edist q₁ q₂ := by
        rw [← two_mul]
        norm_num
  exact hlip.continuous

/-- Minkowski translation `(p, C) ↦ p + C` is Borel measurable with respect to the Hausdorff Borel
σ-algebra on `Closeds ℝ²`. -/
lemma measurable_translateCloseds :
    Measurable (fun q : EuclideanSpace ℝ (Fin 2) × Closeds (EuclideanSpace ℝ (Fin 2)) ↦
      translateCloseds q.1 q.2) :=
  continuous_translateCloseds.measurable

end RandomClosedSets

/-! ### Dead leaves environment (Definition 1) -/

section Environment

/-- Random dead leaves environment (Definition 1, `dead_leaves_model.tex:33-44`): independent
uniform positions `(P_i)_{i ∈ ℕ}` on a bounded planar region `B` and i.i.d. random connected
closed shapes `(X_i)_{i ∈ ℕ}`, independent of `(P_i)`. Index `i = 0` denotes the topmost leaf. -/
structure DeadLeavesEnvironment (Ω : Type*) [MeasurableSpace Ω] where
  /-- Ambient probability measure. -/
  measure : Measure Ω
  /-- `measure` is a probability measure. -/
  isProb : IsProbabilityMeasure measure
  /-- Bounded sampling domain `B ⊆ ℝ²` for leaf positions. -/
  boundSet : Set (EuclideanSpace ℝ (Fin 2))
  /-- Boundedness of `boundSet`. -/
  bounded_boundSet : Bornology.IsBounded boundSet
  /-- Measurability of `boundSet`. -/
  measurable_boundSet : MeasurableSet boundSet
  /-- `boundSet` has strictly positive planar Lebesgue measure. -/
  volume_boundSet_pos : 0 < MeasureTheory.volume boundSet
  /-- Random leaf positions `(P_i)_{i ∈ ℕ}`. -/
  pos : ℕ → Ω → EuclideanSpace ℝ (Fin 2)
  /-- Each position random variable `P_i` is measurable. -/
  pos_measurable : ∀ i, Measurable (pos i)
  /-- Each `P_i` is uniformly distributed on `boundSet`. -/
  uniform_pos : ∀ i, MeasureTheory.pdf.IsUniform (pos i) boundSet measure MeasureTheory.volume
  /-- Random connected closed shapes `(X_i)_{i ∈ ℕ}`. -/
  shape : ℕ → Ω → Closeds (EuclideanSpace ℝ (Fin 2))
  /-- Each `X_i` is a random connected closed set. -/
  shape_connected_closed : ∀ i, IsConnectedRandomClosedSet measure (shape i)
  /-- All `X_i` are identically distributed. -/
  shape_identDistrib : ∀ i j, IdentDistrib (shape i) (shape j) measure measure
  /-- The pairs `(P_i, X_i)` are mutually independent across indices `i ∈ ℕ`. -/
  indep_pairs : iIndepFun (fun i ω ↦ (pos i ω, shape i ω)) measure
  /-- The full position sequence `(P_i)` is independent of the full shape sequence `(X_i)`. -/
  indep_pos_shape : IndepFun (fun ω i ↦ pos i ω) (fun ω i ↦ shape i ω) measure

namespace DeadLeavesEnvironment

variable {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)

/-- The `i`-th random leaf `L_i = P_i + X_i` as a closed set in `ℝ²`. -/
def leaf (i : ℕ) (ω : Ω) : Closeds (EuclideanSpace ℝ (Fin 2)) :=
  translateCloseds (env.pos i ω) (env.shape i ω)

/-- Definitional formula for `DeadLeavesEnvironment.leaf`. -/
@[simp, grind =]
lemma leaf_apply (i : ℕ) (ω : Ω) :
    env.leaf i ω = translateCloseds (env.pos i ω) (env.shape i ω) := by
  rfl

/-- Every random leaf `L_i` is connected for every outcome `ω`. -/
lemma isConnected_leaf (i : ℕ) (ω : Ω) :
    IsConnected (env.leaf i ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  isConnected_translateCloseds ((env.shape_connected_closed i).2 ω)

/-- `env.boundSet` has finite planar Lebesgue measure. -/
lemma volume_boundSet_ne_top : MeasureTheory.volume env.boundSet ≠ ⊤ :=
  env.bounded_boundSet.measure_lt_top.ne

/-- Every random leaf `L_i` is a random connected closed set. -/
lemma isConnectedRandomClosedSet_leaf (i : ℕ) :
    IsConnectedRandomClosedSet env.measure (env.leaf i) := by
  refine ⟨⟨env.isProb, ?_⟩, env.isConnected_leaf i⟩
  have hm : Measurable (fun ω ↦ (env.pos i ω, env.shape i ω)) :=
    (env.pos_measurable i).prodMk (env.shape_connected_closed i).1.2
  exact measurable_translateCloseds.comp hm

/-- The sequence of random leaves `(L_i)_{i ∈ ℕ}` is mutually independent. -/
lemma iIndepFun_leaf : iIndepFun env.leaf env.measure := by
  have hm := measurable_translateCloseds
  exact env.indep_pairs.comp (fun _ p ↦ translateCloseds p.1 p.2) (fun _ ↦ hm)

/-- Any two random leaves `L_i` and `L_j` are identically distributed. -/
lemma identDistrib_leaf (i j : ℕ) :
    IdentDistrib (env.leaf i) (env.leaf j) env.measure env.measure := by
  have := env.isProb
  have hpi : ∀ k : ℕ, IndepFun (env.pos k) (env.shape k) env.measure := fun k ↦
    env.indep_pos_shape.comp (measurable_pi_apply k) (measurable_pi_apply k)
  have hid_pair : IdentDistrib (fun ω ↦ (env.pos i ω, env.shape i ω))
      (fun ω ↦ (env.pos j ω, env.shape j ω)) env.measure env.measure := by
    have hmi := (env.pos_measurable i).prodMk (env.shape_connected_closed i).1.2
    have hmj := (env.pos_measurable j).prodMk (env.shape_connected_closed j).1.2
    refine ⟨hmi.aemeasurable, hmj.aemeasurable, ?_⟩
    rw [(hpi i).map_prod_eq_prod_map_map (env.pos_measurable i).aemeasurable
      (env.shape_connected_closed i).1.2.aemeasurable,
      (hpi j).map_prod_eq_prod_map_map (env.pos_measurable j).aemeasurable
      (env.shape_connected_closed j).1.2.aemeasurable,
      (env.uniform_pos i).map_eq, (env.uniform_pos j).map_eq,
      (env.shape_identDistrib i j).map_eq]
  exact hid_pair.comp measurable_translateCloseds

end DeadLeavesEnvironment

private noncomputable def canonicalEnvironmentAux {S : Type*} [MeasurableSpace S]
    (B : Set (EuclideanSpace ℝ (Fin 2))) (hB_bdd : Bornology.IsBounded B)
    (hB_meas : MeasurableSet B) (hB_pos : 0 < MeasureTheory.volume B)
    (μB : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μB]
    (hμB : μB = MeasureTheory.volume[|B])
    (shapeDist : Measure S) [IsProbabilityMeasure shapeDist]
    (shapeMap : S → Closeds (EuclideanSpace ℝ (Fin 2))) (hshapeMeas : Measurable shapeMap)
    (hshapeConn : ∀ s, IsConnected (shapeMap s : Set (EuclideanSpace ℝ (Fin 2)))) :
    DeadLeavesEnvironment ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → S)) :=
  let μPos : Measure (ℕ → EuclideanSpace ℝ (Fin 2)) := Measure.infinitePi (fun _ ↦ μB)
  let μShape : Measure (ℕ → S) := Measure.infinitePi (fun _ ↦ shapeDist)
  { measure := μPos.prod μShape
    isProb := inferInstance
    boundSet := B
    bounded_boundSet := hB_bdd
    measurable_boundSet := hB_meas
    volume_boundSet_pos := hB_pos
    pos := fun i ω ↦ ω.1 i
    pos_measurable := fun i ↦ (measurable_pi_apply i).comp measurable_fst
    uniform_pos := fun i ↦ {
      aemeasurable := ((measurable_pi_apply i).comp measurable_fst).aemeasurable
      map_eq := by
        change Measure.map (Function.eval i ∘ Prod.fst) (μPos.prod μShape) =
          MeasureTheory.volume[|B]
        rw [← hμB, ← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul, Measure.infinitePi_map_eval] }
    shape := fun i ω ↦ shapeMap (ω.2 i)
    shape_connected_closed := fun i ↦
      ⟨⟨inferInstance, hshapeMeas.comp ((measurable_pi_apply i).comp measurable_snd)⟩,
        fun ω ↦ hshapeConn (ω.2 i)⟩
    shape_identDistrib := fun i j ↦ by
      have hm (k : ℕ) : Measurable (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → S) ↦
          shapeMap (ω.2 k)) :=
        hshapeMeas.comp ((measurable_pi_apply k).comp measurable_snd)
      refine ⟨(hm i).aemeasurable, (hm j).aemeasurable, ?_⟩
      change Measure.map (shapeMap ∘ (Function.eval i ∘ Prod.snd)) (μPos.prod μShape) =
        Measure.map (shapeMap ∘ (Function.eval j ∘ Prod.snd)) (μPos.prod μShape)
      rw [← Measure.map_map hshapeMeas ((measurable_pi_apply i).comp measurable_snd),
        ← Measure.map_map hshapeMeas ((measurable_pi_apply j).comp measurable_snd),
        ← Measure.map_map (measurable_pi_apply i) measurable_snd,
        ← Measure.map_map (measurable_pi_apply j) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul,
        Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    indep_pairs := by
      have hbase : iIndepFun (fun (i : ℕ) (ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → S)) ↦
            (ω.1 i, ω.2 i)) (μPos.prod μShape) := by
        have hm_pair : ∀ i : ℕ, Measurable (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → S) ↦
              (ω.1 i, ω.2 i)) := fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd)
        rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm_pair]
        refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
        have hm_all : Measurable (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → S) ↦
              fun i ↦ (ω.1 i, ω.2 i)) :=
          measurable_pi_iff.2 hm_pair
        have hm_pi : MeasurableSet (Set.pi (s : Set ℕ) t) :=
          .pi s.countable_toSet fun _ _ ↦ ht _
        rw [Measure.map_apply hm_all hm_pi]
        have hm_i : ∀ i : ℕ,
            Measure.map (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → S) ↦ (ω.1 i, ω.2 i))
              (μPos.prod μShape) = μB.prod shapeDist := fun i ↦ by
          have hcomp : (fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → S) ↦ (ω.1 i, ω.2 i)) =
              Prod.map (Function.eval i) (Function.eval i) := rfl
          rw [hcomp, ← Measure.map_prod_map _ _ (measurable_pi_apply i) (measurable_pi_apply i),
            Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
        simp_rw [hm_i]
        have hpre : ((fun ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → S) ↦ fun i ↦ (ω.1 i, ω.2 i)) ⁻¹'
            (Set.pi (s : Set ℕ) t)) =
            {ω | ∀ i ∈ s, (ω.1 i, ω.2 i) ∈ t i} := rfl
        rw [Measure.prod_apply (hm_pi.preimage hm_all), hpre]
        have hsl : ∀ p : ℕ → EuclideanSpace ℝ (Fin 2),
            μShape (Prod.mk p ⁻¹' {ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → S) |
              ∀ i ∈ s, (ω.1 i, ω.2 i) ∈ t i}) =
              ∏ i ∈ s, shapeDist {y | (p i, y) ∈ t i} := fun p ↦ by
          have hset : Prod.mk p ⁻¹' {ω : (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → S) |
              ∀ i ∈ s, (ω.1 i, ω.2 i) ∈ t i} =
              Set.pi (s : Set ℕ) (fun i ↦ {y | (p i, y) ∈ t i}) := rfl
          rw [hset, Measure.infinitePi_pi]
          intro i _
          exact (ht i).preimage (measurable_const.prodMk measurable_id)
        rw [lintegral_congr hsl]
        let X : (i : ℕ) → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun i u ↦ shapeDist {y | (u, y) ∈ t i}
        have hm_X : ∀ i : ℕ, Measurable (X i) := fun i ↦ measurable_measure_prodMk_left (ht i)
        have h_indep :
            iIndepFun (fun (i : ℕ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) ↦ X i (p i)) μPos :=
          iIndepFun_infinitePi hm_X
        have h_int :
            (∫⁻ p, ∏ i ∈ s, shapeDist {y | (p i, y) ∈ t i} ∂μPos) =
              ∏ i ∈ s, ∫⁻ p, shapeDist {y | (p i, y) ∈ t i} ∂μPos :=
          lintegral_prod_eq_prod_lintegral_of_indepFun s
            (fun (i : ℕ) (p : ℕ → EuclideanSpace ℝ (Fin 2)) ↦ X i (p i)) h_indep
            (fun i ↦ (hm_X i).comp (measurable_pi_apply i))
        rw [h_int]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        change (∫⁻ p, X i (Function.eval i p) ∂μPos) = (μB.prod shapeDist) (t i)
        rw [← lintegral_map (hm_X i) (measurable_pi_apply i), Measure.infinitePi_map_eval]
        exact (Measure.prod_apply (μ := μB) (ν := shapeDist) (ht i)).symm
      exact hbase.comp (fun _ q ↦ (q.1, shapeMap q.2))
        (fun _ ↦ measurable_fst.prodMk (hshapeMeas.comp measurable_snd))
    indep_pos_shape := (indepFun_prod measurable_id measurable_id).comp measurable_id
      (measurable_pi_iff.mpr fun i ↦ hshapeMeas.comp (measurable_pi_apply i)) }

/-- Canonical `Measure.infinitePi` realization of `DeadLeavesEnvironment` for any bounded positive-
measure planar region `B`, measurable shape-parameter probability space `(S, shapeDist)`, and
measurable connected-closed-set parametrization `shapeMap : S → Closeds ℝ²`. -/
noncomputable def canonicalEnvironment {S : Type*} [MeasurableSpace S]
    (B : Set (EuclideanSpace ℝ (Fin 2))) (hB_bdd : Bornology.IsBounded B)
    (hB_meas : MeasurableSet B) (hB_pos : 0 < MeasureTheory.volume B)
    (shapeDist : Measure S) [hshapeProb : IsProbabilityMeasure shapeDist]
    (shapeMap : S → Closeds (EuclideanSpace ℝ (Fin 2))) (hshapeMeas : Measurable shapeMap)
    (hshapeConn : ∀ s, IsConnected (shapeMap s : Set (EuclideanSpace ℝ (Fin 2)))) :
    DeadLeavesEnvironment ((ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → S)) :=
  @canonicalEnvironmentAux S _ B hB_bdd hB_meas hB_pos (MeasureTheory.volume[|B])
    (cond_isProbabilityMeasure_of_finite hB_pos.ne' hB_bdd.measure_lt_top.ne) rfl shapeDist
    hshapeProb shapeMap hshapeMeas hshapeConn

/-- Sampling domain of `canonicalEnvironment`. -/
@[simp]
lemma canonicalEnvironment_boundSet {S : Type*} [MeasurableSpace S]
    (B : Set (EuclideanSpace ℝ (Fin 2))) (hB_bdd : Bornology.IsBounded B)
    (hB_meas : MeasurableSet B) (hB_pos : 0 < MeasureTheory.volume B)
    (shapeDist : Measure S) [IsProbabilityMeasure shapeDist]
    (shapeMap : S → Closeds (EuclideanSpace ℝ (Fin 2))) (hshapeMeas : Measurable shapeMap)
    (hshapeConn : ∀ s, IsConnected (shapeMap s : Set (EuclideanSpace ℝ (Fin 2)))) :
    (canonicalEnvironment B hB_bdd hB_meas hB_pos shapeDist shapeMap hshapeMeas
      hshapeConn).boundSet = B := by
  rfl

end Environment

/-! ### Visible parts and partitions (Definitions 2–3, Bell discretization) -/

section VisibleParts

/-- Visible part of the `i`-th leaf `L_i` inside visible domain `A` under front-to-back occlusion
(Definition 2, `dead_leaves_model.tex:163-172`): `V_i = (L_i \ ⋃_{j < i} L_j) ∩ A`. -/
def visiblePart {α : Type*} (L : ℕ → Set α) (A : Set α) (i : ℕ) : Set α :=
  (L i \ ⋃ j < i, L j) ∩ A

/-- Definitional unfolding of `visiblePart`. -/
lemma visiblePart_def {α : Type*} (L : ℕ → Set α) (A : Set α) (i : ℕ) :
    visiblePart L A i = (L i \ ⋃ j < i, L j) ∩ A := by
  rfl

/-- Membership characterization for `visiblePart`. -/
@[simp, grind =]
lemma mem_visiblePart_iff {α : Type*} {L : ℕ → Set α} {A : Set α} {i : ℕ} {x : α} :
    x ∈ visiblePart L A i ↔ x ∈ L i ∧ (∀ j < i, x ∉ L j) ∧ x ∈ A := by
  simp only [visiblePart_def, mem_inter_iff, mem_sdiff, mem_iUnion, exists_prop, not_exists,
    not_and]
  tauto

/-- Occluded part of the `i`-th leaf `L_i`: `L_i \ V_i`. -/
def occludedPart {α : Type*} (L : ℕ → Set α) (A : Set α) (i : ℕ) : Set α :=
  L i \ visiblePart L A i

/-- Definitional unfolding of `occludedPart`. -/
@[simp, grind =]
lemma occludedPart_def {α : Type*} (L : ℕ → Set α) (A : Set α) (i : ℕ) :
    occludedPart L A i = L i \ visiblePart L A i := by
  rfl

/-- A leaf `L_i` is invisible on `A` iff its visible part `V_i` is empty. -/
def IsInvisible {α : Type*} (L : ℕ → Set α) (A : Set α) (i : ℕ) : Prop :=
  visiblePart L A i = ∅

/-- Definitional characterization of `IsInvisible`. -/
@[simp, grind =]
lemma isInvisible_iff {α : Type*} {L : ℕ → Set α} {A : Set α} {i : ℕ} :
    IsInvisible L A i ↔ visiblePart L A i = ∅ :=
  Iff.rfl

/-- Visible parts of distinct leaves are pairwise disjoint. -/
lemma disjoint_visiblePart {α : Type*} (L : ℕ → Set α) (A : Set α) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (visiblePart L A i) (visiblePart L A j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [mem_visiblePart_iff] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hxj.2.1 i hlt hxi.1
  · exact hxi.2.1 j hgt hxj.1

/-- The union of all visible parts equals the union of all leaves intersected with `A`. -/
lemma iUnion_visiblePart {α : Type*} (L : ℕ → Set α) (A : Set α) :
    (⋃ i, visiblePart L A i) = (⋃ i, L i) ∩ A := by
  ext x
  simp only [mem_iUnion, mem_visiblePart_iff, mem_inter_iff]
  constructor
  · rintro ⟨i, hxi, -, hxA⟩
    exact ⟨⟨i, hxi⟩, hxA⟩
  · rintro ⟨⟨n, hxn⟩, hxA⟩
    classical
    have hex : ∃ m : ℕ, x ∈ L m := ⟨n, hxn⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj, hxA⟩

/-- Boundary occlusion remark (Remark 1, `dead_leaves_model.tex:174-176`): if `L_j` (`j < i`) is a
closed set containing a point `x` on the boundary (frontier) of a closed leaf `L_i`, then `x`
belongs to the occluded part of `L_i` (not `visiblePart L A i`). -/
lemma boundary_belongs_to_occluding {E : Type*} [TopologicalSpace E] {L : ℕ → Closeds E}
    {A : Set E} {i j : ℕ} (hij : j < i) {x : E} (hx_front : x ∈ frontier (L i : Set E))
    (hx_occ : x ∈ L j) :
    x ∉ visiblePart (fun k ↦ (L k : Set E)) A i ∧
      x ∈ occludedPart (fun k ↦ (L k : Set E)) A i := by
  have hxLi : x ∈ (L i : Set E) := (L i).isClosed.frontier_subset hx_front
  have hnot : x ∉ visiblePart (fun k ↦ (L k : Set E)) A i := fun hv ↦
    (mem_visiblePart_iff.mp hv).2.1 j hij hx_occ
  exact ⟨hnot, ⟨hxLi, hnot⟩⟩

/-- Predicate asserting that an indexed family `(v_i)_{i ∈ ι}` partitions `A`. -/
def IsPartitionOf {ι α : Type*} (v : ι → Set α) (A : Set α) : Prop :=
  Pairwise (Function.onFun Disjoint v) ∧ (⋃ i, v i) = A

/-- Definitional characterization of `IsPartitionOf`. -/
@[simp, grind =]
lemma isPartitionOf_iff {ι α : Type*} {v : ι → Set α} {A : Set α} :
    IsPartitionOf v A ↔ Pairwise (Function.onFun Disjoint v) ∧ (⋃ i, v i) = A :=
  Iff.rfl

/-- The visible parts of a random environment form a random dead leaves partition of `A`
(Definition 3, `dead_leaves_model.tex:181-193`) if they cover `A` almost surely. -/
def IsDeadLeavesPartition {Ω : Type*} [MeasurableSpace Ω] (env : DeadLeavesEnvironment Ω)
    (A : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ᵐ ω ∂env.measure, (⋃ i, visiblePart (fun k ↦ (env.leaf k ω : Set _)) A i) = A

/-- Equivalence between `IsDeadLeavesPartition` and almost-surely forming a partition of `A`. -/
lemma isDeadLeavesPartition_iff_ae_isPartitionOf {Ω : Type*} [MeasurableSpace Ω]
    {env : DeadLeavesEnvironment Ω} {A : Set (EuclideanSpace ℝ (Fin 2))} :
    IsDeadLeavesPartition env A ↔
      ∀ᵐ ω ∂env.measure,
        IsPartitionOf (fun i ↦ visiblePart (fun k ↦ (env.leaf k ω : Set _)) A i) A := by
  refine ⟨fun h ↦ h.mono fun ω hω ↦ ⟨fun i j hij ↦ disjoint_visiblePart _ A hij, hω⟩,
    fun h ↦ h.mono fun ω hω ↦ hω.2⟩

/-- Discretization remark (`dead_leaves_model.tex:204-218`): a partition on a finite subset
`a : Finset α` has at most `a.card` nonempty visible parts. -/
lemma ncard_nonempty_visiblePart_le {α : Type*} (V : ℕ → Set α) (a : Finset α)
    (hdisj : Pairwise (Function.onFun Disjoint V)) :
    ({i : ℕ | (V i ∩ (a : Set α)).Nonempty}).Finite ∧
      ({i : ℕ | (V i ∩ (a : Set α)).Nonempty}).ncard ≤ a.card := by
  classical
  let S : Set ℕ := {i : ℕ | (V i ∩ (a : Set α)).Nonempty}
  have hex : ∀ i : S, ∃ x ∈ a, x ∈ V i.1 := fun i ↦ by
    rcases i.2 with ⟨x, hVx, hxa⟩
    exact ⟨x, hxa, hVx⟩
  choose f hfa hfV using hex
  have hf_inj : Function.Injective (fun i : S ↦ (⟨f i, hfa i⟩ : a)) := by
    intro i₁ i₂ heq
    have hfx : f i₁ = f i₂ := congrArg Subtype.val heq
    by_contra hne
    have hij : i₁.1 ≠ i₂.1 := fun h ↦ hne (Subtype.ext h)
    exact Set.disjoint_left.mp (hdisj hij) (hfV i₁) (hfx ▸ hfV i₂)
  have hfin : S.Finite := by
    have hcard : Finite S := Finite.of_injective (fun i : S ↦ (⟨f i, hfa i⟩ : a)) hf_inj
    exact Set.toFinite S
  have hle : Nat.card S ≤ Fintype.card a := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective _ hf_inj
  refine ⟨hfin, ?_⟩
  rw [← Nat.card_coe_set_eq]
  exact hle.trans_eq (Fintype.card_coe a)

/-- Discretization remark (`dead_leaves_model.tex:204-218`): the number of partitions
`Finpartition a` of a finite set `a` equals `Nat.bell a.card`. -/
theorem card_finpartition_eq_bell {α : Type*} [DecidableEq α] (a : Finset α) :
    Fintype.card (Finpartition a) = Nat.bell a.card :=
  Finpartition.card_finpartition a

private lemma bell_succ_range (n : ℕ) :
    Nat.bell (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * Nat.bell (n - k) := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]

/-- Exact Bell number calculation for the 9-pixel grid: `B_9 = 21147`
(Example 2, `dead_leaves_model.tex:232-277`). -/
theorem bell_nine_eq : Nat.bell 9 = 21147 := by
  have hb0 : Nat.bell 0 = 1 := Nat.bell_zero
  have hb1 : Nat.bell 1 = 1 := Nat.bell_one
  have hb2 : Nat.bell 2 = 2 := Nat.bell_two
  have hb3 : Nat.bell 3 = 5 := by
    rw [bell_succ_range 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb0, hb1, hb2]
    decide
  have hb4 : Nat.bell 4 = 15 := by
    rw [bell_succ_range 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb0, hb1, hb2, hb3]
    decide
  have hb5 : Nat.bell 5 = 52 := by
    rw [bell_succ_range 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb0, hb1, hb2, hb3, hb4]
    decide
  have hb6 : Nat.bell 6 = 203 := by
    rw [bell_succ_range 5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb0, hb1, hb2, hb3, hb4,
      hb5]
    decide
  have hb7 : Nat.bell 7 = 877 := by
    rw [bell_succ_range 6]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb0, hb1, hb2, hb3, hb4,
      hb5, hb6]
    decide
  have hb8 : Nat.bell 8 = 4140 := by
    rw [bell_succ_range 7]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb0, hb1, hb2, hb3, hb4,
      hb5, hb6, hb7]
    decide
  rw [bell_succ_range 8]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb0, hb1, hb2, hb3, hb4, hb5,
    hb6, hb7, hb8]
  decide

end VisibleParts

/-! ### Membership function, image, and model (`def:membership function`, `def:image`,
`def:model`) -/

section ImageAndDistribution

/-- Membership function `μ : A → I` of a partition `v` of `A` (Definition 4,
`dead_leaves_model.tex:222-227`), mapping each point `x ∈ A` to the unique index `i` such that
`x ∈ v i`. -/
noncomputable def membershipFun {ι α : Type*} {v : ι → Set α} {A : Set α}
    (hp : IsPartitionOf v A) (x : A) : ι :=
  Classical.choose (mem_iUnion.mp (hp.2 ▸ x.2 : (x : α) ∈ ⋃ i, v i))

/-- Every point `x ∈ A` lies in the leaf indexed by `membershipFun hp x`. -/
@[simp]
lemma membershipFun_mem {ι α : Type*} {v : ι → Set α} {A : Set α}
    (hp : IsPartitionOf v A) (x : A) :
    (x : α) ∈ v (membershipFun hp x) :=
  Classical.choose_spec (mem_iUnion.mp (hp.2 ▸ x.2 : (x : α) ∈ ⋃ i, v i))

/-- Characterization of `membershipFun hp x = i`. -/
lemma membershipFun_eq_iff {ι α : Type*} {v : ι → Set α} {A : Set α}
    (hp : IsPartitionOf v A) (x : A) (i : ι) :
    membershipFun hp x = i ↔ (x : α) ∈ v i := by
  constructor
  · rintro rfl
    exact membershipFun_mem hp x
  · intro hxi
    by_contra hne
    exact Set.disjoint_left.mp (hp.1 hne) (membershipFun_mem hp x) hxi

/-- The range of the membership function equals the index set of leaves meeting `A`. -/
lemma range_membershipFun {ι α : Type*} {v : ι → Set α} {A : Set α} (hp : IsPartitionOf v A) :
    Set.range (membershipFun hp) = {i | (v i ∩ A).Nonempty} := by
  ext i
  simp only [mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, membershipFun_mem hp x, x.2⟩
  · rintro ⟨x, hxv, hxA⟩
    exact ⟨⟨x, hxA⟩, (membershipFun_eq_iff hp ⟨x, hxA⟩ i).mpr hxv⟩

/-- Random dead leaves image (Definition 5, `dead_leaves_model.tex:296-304`):
`S_x = C_{μ(x)} + T_x`. -/
def deadLeavesImage {A ι Ω E : Type*} [Add E] (μ : A → ι) (C : ι → Ω → E)
    (T : A → Ω → E) (x : A) (ω : Ω) : E :=
  C (μ x) ω + T x ω

/-- Definitional formula for `deadLeavesImage`. -/
@[simp, grind =]
lemma deadLeavesImage_apply {A ι Ω E : Type*} [Add E] (μ : A → ι) (C : ι → Ω → E)
    (T : A → Ω → E) (x : A) (ω : Ω) :
    deadLeavesImage μ C T x ω = C (μ x) ω + T x ω := by
  rfl

/-- Generative dead leaves distribution family `ℳ = {U(B), X, C, T}`
(Definition 6, `dead_leaves_model.tex:440-448`). -/
structure DeadLeavesDistribution (E : Type*) [MeasurableSpace E] where
  /-- Sampling region `B ⊆ ℝ²` for uniform leaf centers. -/
  boundSet : Set (EuclideanSpace ℝ (Fin 2))
  /-- Boundedness of `boundSet`. -/
  bounded_boundSet : Bornology.IsBounded boundSet
  /-- Measurability of `boundSet`. -/
  measurable_boundSet : MeasurableSet boundSet
  /-- Positivity of planar Lebesgue measure of `boundSet`. -/
  volume_boundSet_pos : 0 < MeasureTheory.volume boundSet
  /-- Probability distribution `X` of random connected closed leaf shapes. -/
  shapeDist : Measure (Closeds (EuclideanSpace ℝ (Fin 2)))
  /-- `shapeDist` is a probability measure. -/
  shapeDist_isProb : IsProbabilityMeasure shapeDist
  /-- Probability distribution `C` of leaf base colors. -/
  colorDist : Measure E
  /-- `colorDist` is a probability measure. -/
  colorDist_isProb : IsProbabilityMeasure colorDist
  /-- Probability distribution `T` of per-pixel additive texture. -/
  textureDist : Measure E
  /-- `textureDist` is a probability measure. -/
  textureDist_isProb : IsProbabilityMeasure textureDist

/-- Compatibility predicate tying a concrete `DeadLeavesEnvironment` and i.i.d. color/texture
random variables `(C_i)` and `(T_x)` to a `DeadLeavesDistribution`. -/
structure HasDeadLeavesDistribution {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (env : DeadLeavesEnvironment Ω) (A : Set (EuclideanSpace ℝ (Fin 2)))
    (C : ℕ → Ω → E) (T : A → Ω → E) (distFamily : DeadLeavesDistribution E) : Prop where
  /-- Common position sampling domain `B`. -/
  boundSet_eq : env.boundSet = distFamily.boundSet
  /-- Each shape `X_i` follows `shapeDist`. -/
  shape_hasLaw : ∀ i, HasLaw (env.shape i) distFamily.shapeDist env.measure
  /-- Each leaf color `C_i` follows `colorDist`. -/
  color_hasLaw : ∀ i, HasLaw (C i) distFamily.colorDist env.measure
  /-- Colors are mutually independent. -/
  color_indep : iIndepFun C env.measure
  /-- Each pixel texture `T_x` follows `textureDist`. -/
  texture_hasLaw : ∀ x, HasLaw (T x) distFamily.textureDist env.measure
  /-- Textures are mutually independent across pixels `x ∈ A`. -/
  texture_indep : iIndepFun T env.measure

end ImageAndDistribution

/-! ### Power-law radius density and padded position square (Eq. (1)) -/

section PowerLawAndSquare

/-- Power-law radius probability density function (Eq. (1), `dead_leaves_model.tex:482-487`):
`f_X(r) = (2 / (rMin⁻² - rMax⁻²)) * r⁻³` on `[rMin, rMax]` and `0` elsewhere. -/
noncomputable def powerLawDensity (rMin rMax r : ℝ) : ℝ :=
  if r ∈ Set.Icc rMin rMax then (2 / (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2)) * r ^ (-3 : ℤ) else 0

/-- Definitional formula for `powerLawDensity`. -/
lemma powerLawDensity_def (rMin rMax r : ℝ) :
    powerLawDensity rMin rMax r =
      if r ∈ Set.Icc rMin rMax then (2 / (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2)) * r ^ (-3 : ℤ) else 0 := by
  rfl

/-- Evaluation of `powerLawDensity` inside `[rMin, rMax]`. -/
@[simp, grind =]
lemma powerLawDensity_of_mem {rMin rMax r : ℝ} (hr : r ∈ Set.Icc rMin rMax) :
    powerLawDensity rMin rMax r = (2 / (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2)) * r ^ (-3 : ℤ) :=
  ite_eq_left hr

/-- Evaluation of `powerLawDensity` outside `[rMin, rMax]`. -/
@[simp, grind =]
lemma powerLawDensity_of_notMem {rMin rMax r : ℝ} (hr : r ∉ Set.Icc rMin rMax) :
    powerLawDensity rMin rMax r = 0 :=
  ite_eq_right hr

/-- Nonnegativity of `powerLawDensity` when `0 < rMin < rMax`. -/
lemma powerLawDensity_nonneg {rMin rMax : ℝ} (h0 : 0 < rMin) (hlt : rMin < rMax) (r : ℝ) :
    0 ≤ powerLawDensity rMin rMax r := by
  by_cases hr : r ∈ Set.Icc rMin rMax
  · rw [powerLawDensity_of_mem hr]
    have hinv : rMax⁻¹ ^ 2 < rMin⁻¹ ^ 2 := by
      have hlt_inv : rMax⁻¹ < rMin⁻¹ := inv_strictAnti₀ h0 hlt
      exact sq_lt_sq' (by linarith [inv_pos.mpr (h0.trans hlt)]) hlt_inv
    have hcoeff : 0 < 2 / (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2) := div_pos zero_lt_two (sub_pos.mpr hinv)
    have hrpos : 0 < r := h0.trans_le hr.1
    exact mul_nonneg hcoeff.le (zpow_nonneg hrpos.le _)
  · rw [powerLawDensity_of_notMem hr]

/-- Exact normalization `∫ r, f_X(r) dr = 1` (`dead_leaves_model.tex:480`). -/
theorem integral_powerLawDensity_eq_one {rMin rMax : ℝ} (h0 : 0 < rMin) (hlt : rMin < rMax) :
    Integrable (powerLawDensity rMin rMax) ∧ ∫ r : ℝ, powerLawDensity rMin rMax r = 1 := by
  have hIcc : powerLawDensity rMin rMax =
      (Set.Icc rMin rMax).indicator (fun r ↦ (2 / (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2)) * r ^ (-3 : ℤ)) := by
    ext r
    simp [powerLawDensity_def, Set.indicator_apply]
  have hcont : ContinuousOn (fun r : ℝ ↦ (2 / (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2)) * r ^ (-3 : ℤ))
      (Set.Icc rMin rMax) := by
    refine ContinuousOn.mul continuousOn_const ?_
    exact continuousOn_zpow₀ (-3) |>.mono fun r hr ↦
      Set.mem_compl_singleton_iff.mpr (h0.trans_le hr.1).ne'
  have hint_icc : IntegrableOn (fun r : ℝ ↦ (2 / (rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2)) * r ^ (-3 : ℤ))
      (Set.Icc rMin rMax) :=
    hcont.integrableOn_Icc
  have hint : Integrable (powerLawDensity rMin rMax) := by
    rw [hIcc]
    exact (integrable_indicator_iff measurableSet_Icc).mpr hint_icc
  refine ⟨hint, ?_⟩
  rw [hIcc, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hlt.le]
  let c : ℝ := rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2
  have hc_ne : c ≠ 0 := by
    have hlt_inv : rMax⁻¹ < rMin⁻¹ := inv_strictAnti₀ h0 hlt
    exact sub_ne_zero.mpr (sq_lt_sq' (by linarith [inv_pos.mpr (h0.trans hlt)]) hlt_inv).ne'
  have hderiv : ∀ r ∈ Set.uIcc rMin rMax,
      HasDerivAt (fun x : ℝ ↦ -(c⁻¹) * x ^ (-2 : ℤ)) ((2 / c) * r ^ (-3 : ℤ)) r := by
    intro r hr
    rw [Set.uIcc_of_le hlt.le] at hr
    have hr_ne : r ≠ 0 := (h0.trans_le hr.1).ne'
    have hz := hasDerivAt_zpow (-2) r (Or.inl hr_ne)
    convert hz.const_mul (-(c⁻¹)) using 1
    dsimp only [c]
    have hexp : (-2 : ℤ) - 1 = -3 := by norm_num
    rw [hexp, Int.cast_neg, Int.cast_ofNat]
    ring
  have hint_iv : IntervalIntegrable (fun r : ℝ ↦ (2 / c) * r ^ (-3 : ℤ)) volume rMin rMax :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr hint_icc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
  have hp1 : rMax ^ (-2 : ℤ) = rMax⁻¹ ^ 2 := by rw [zpow_neg, inv_pow]; norm_cast
  have hp2 : rMin ^ (-2 : ℤ) = rMin⁻¹ ^ 2 := by rw [zpow_neg, inv_pow]; norm_cast
  rw [hp1, hp2]
  have hne : rMax ^ 2 - rMin ^ 2 ≠ 0 := sub_ne_zero.mpr (sq_lt_sq' (by linarith) hlt).ne'
  have hrmin_ne : rMin ≠ 0 := h0.ne'
  have hrmax_ne : rMax ≠ 0 := (h0.trans hlt).ne'
  have hsub : rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2 = (rMax ^ 2 - rMin ^ 2) / (rMin ^ 2 * rMax ^ 2) := by
    field_simp
  change -(rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2)⁻¹ * rMax⁻¹ ^ 2 -
    -(rMin⁻¹ ^ 2 - rMax⁻¹ ^ 2)⁻¹ * rMin⁻¹ ^ 2 = 1
  rw [hsub]
  field_simp
  ring

/-- Padded sampling square `B = [-rMax, s + rMax]^2` (`dead_leaves_model.tex:492`). -/
def boundedSquare (s rMax : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (-rMax) (s + rMax) ∧ p 1 ∈ Set.Icc (-rMax) (s + rMax)}

/-- Definitional unfolding of `boundedSquare`. -/
lemma boundedSquare_def (s rMax : ℝ) :
    boundedSquare s rMax =
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Set.Icc (-rMax) (s + rMax) ∧ p 1 ∈ Set.Icc (-rMax) (s + rMax)} := by
  rfl

/-- Membership characterization for `boundedSquare`. -/
@[simp, grind =]
lemma mem_boundedSquare_iff {s rMax : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ boundedSquare s rMax ↔
      p 0 ∈ Set.Icc (-rMax) (s + rMax) ∧ p 1 ∈ Set.Icc (-rMax) (s + rMax) :=
  Iff.rfl

/-- `boundedSquare s rMax` is closed and hence Borel measurable. -/
lemma isClosed_boundedSquare (s rMax : ℝ) : IsClosed (boundedSquare s rMax) :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

/-- `boundedSquare s rMax` is bounded. -/
lemma isBounded_boundedSquare (s rMax : ℝ) : Bornology.IsBounded (boundedSquare s rMax) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨max |(-rMax)| |s + rMax| * 2, fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h0 : |p 0| ≤ max |(-rMax)| |s + rMax| :=
    abs_le_max_abs_abs hp.1.1 hp.1.2
  have h1 : |p 1| ≤ max |(-rMax)| |s + rMax| :=
    abs_le_max_abs_abs hp.2.1 hp.2.2
  have hsq : ‖p‖ ^ 2 ≤ (max |(-rMax)| |s + rMax| * 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_le.mp h0, abs_le.mp h1, abs_nonneg (p 0), abs_nonneg (p 1)]
  have hnn : 0 ≤ max |(-rMax)| |s + rMax| * 2 := by positivity
  nlinarith [norm_nonneg p]

/-- Exact planar Lebesgue measure
`volume (boundedSquare s rMax) = ENNReal.ofReal ((s + 2 * rMax)^2)` for `0 ≤ s + 2 * rMax`. -/
theorem volume_boundedSquare {s rMax : ℝ} (hs : 0 ≤ s + 2 * rMax) :
    MeasureTheory.volume (boundedSquare s rMax) = ENNReal.ofReal ((s + 2 * rMax) ^ 2) := by
  rw [boundedSquare_def, EuclideanGeometry.volume_box, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-- Real-valued area `(s + 2 * rMax)^2` of `boundedSquare s rMax` (`dead_leaves_model.tex:495`). -/
theorem volume_real_boundedSquare {s rMax : ℝ} (hs : 0 ≤ s + 2 * rMax) :
    MeasureTheory.volume.real (boundedSquare s rMax) = (s + 2 * rMax) ^ 2 := by
  rw [measureReal_def, volume_boundedSquare hs, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Uniform position density `f_P(p) = (s + 2 * rMax)⁻²` on `B = [-rMax, s + rMax]^2`. -/
noncomputable def uniformPositionDensity (s rMax : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Set.indicator (boundedSquare s rMax) (fun _ ↦ ((s + 2 * rMax) ^ 2)⁻¹) p

/-- Agreement between `uniformPositionDensity` and Mathlib's `MeasureTheory.pdf.uniformPDF` on
`boundedSquare s rMax`. -/
lemma uniformPositionDensity_eq_uniformPDF {s rMax : ℝ} (hs : 0 < s + 2 * rMax)
    (p : EuclideanSpace ℝ (Fin 2)) :
    uniformPositionDensity s rMax p =
      (MeasureTheory.pdf.uniformPDF (boundedSquare s rMax) p MeasureTheory.volume).toReal := by
  classical
  rw [MeasureTheory.pdf.uniformPDF_ite, uniformPositionDensity, Set.indicator_apply]
  by_cases hp : p ∈ boundedSquare s rMax
  · rw [ite_eq_left hp, ite_eq_left hp, volume_boundedSquare hs.le,
      ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hs),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _))]
  · rw [ite_eq_right hp, ite_eq_right hp, ENNReal.toReal_zero]

/-- Padding containment (`dead_leaves_model.tex:490-492`): if `0 ≤ s`, `0 ≤ rMax`, `r ≤ rMax`, and a
disk of radius `r` centered at `p` meets `[0, s]^2`, then `p ∈ boundedSquare s rMax`. -/
lemma mem_boundedSquare_of_exists_dist_le {s rMax r : ℝ} (hr : r ≤ rMax)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hex : ∃ x : EuclideanSpace ℝ (Fin 2),
      x 0 ∈ Set.Icc 0 s ∧ x 1 ∈ Set.Icc 0 s ∧ dist p x ≤ r) :
    p ∈ boundedSquare s rMax := by
  rcases hex with ⟨x, hx0, hx1, hdx⟩
  have hsq : (p 0 - x 0) ^ 2 + (p 1 - x 1) ^ 2 ≤ r ^ 2 := by
    rw [← EuclideanGeometry.dist_sq_eq]
    exact pow_le_pow_left₀ dist_nonneg hdx 2
  have hp0 : |p 0 - x 0| ≤ rMax := by
    have h0 : |p 0 - x 0| ≤ r := by
      have : (p 0 - x 0) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg (p 1 - x 1)]
      nlinarith [sq_abs (p 0 - x 0), abs_nonneg (p 0 - x 0), dist_nonneg.trans hdx]
    exact h0.trans hr
  have hp1 : |p 1 - x 1| ≤ rMax := by
    have h1 : |p 1 - x 1| ≤ r := by
      have : (p 1 - x 1) ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg (p 0 - x 0)]
      nlinarith [sq_abs (p 1 - x 1), abs_nonneg (p 1 - x 1), dist_nonneg.trans hdx]
    exact h1.trans hr
  rw [abs_le] at hp0 hp1
  exact ⟨⟨by linarith [hx0.1], by linarith [hx0.2]⟩, ⟨by linarith [hx1.1], by linarith [hx1.2]⟩⟩

end PowerLawAndSquare

/-! ### Discrete generation algorithm (Algorithm 1) -/

section SimulationAlgorithm

/-- State of the discrete dead leaves generation loop (Algorithm 1,
`dead_leaves_model.tex:508-533`): pixel assignment (`0` denotes unassigned) together with the next
available visible leaf index `nextIdx`. -/
structure DlmLoopState (a : Finset (EuclideanSpace ℝ (Fin 2))) where
  /-- Current pixel-to-leaf-number map (`0` for uncovered pixels). -/
  assign : a → ℕ
  /-- Next visible leaf label to assign (starts at `1`). -/
  nextIdx : ℕ

/-- One iteration of the while loop in Algorithm 1 (`dead_leaves_model.tex:512-523`). -/
def dlmLoopStep {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (st : DlmLoopState a) (leafSet : Set (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred (· ∈ leafSet)] : DlmLoopState a :=
  if ∃ x : a, st.assign x = 0 ∧ x.1 ∈ leafSet then
    { assign := fun x ↦ if st.assign x = 0 ∧ x.1 ∈ leafSet then st.nextIdx else st.assign x
      nextIdx := st.nextIdx + 1 }
  else
    st

/-- Execute `m` iterations of `dlmLoopStep` along the leaf stream `L 0, ..., L (m - 1)`. -/
def dlmLoopRun {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (L : ℕ → Set (EuclideanSpace ℝ (Fin 2))) [∀ k, DecidablePred (· ∈ L k)] :
    ℕ → DlmLoopState a
  | 0 => { assign := fun _ ↦ 0, nextIdx := 1 }
  | m + 1 => dlmLoopStep (dlmLoopRun L m) (L m)

/-- Loop invariant and exact visible-part specification for `dlmLoopRun` (Algorithm 1,
`dead_leaves_model.tex:508-533`): at step `m`, a pixel `x ∈ a` is assigned a nonzero label iff
`x ∈ ⋃ k < m, L k`, distinct nonzero labels correspond to the first leaf covering `x`, and once
`(a : Set _) ⊆ ⋃ k < m, L k` all pixels are nonzero so the loop guard `∃ x, assign x = 0`
terminates. -/
theorem dlmLoopRun_spec {a : Finset (EuclideanSpace ℝ (Fin 2))}
    (L : ℕ → Set (EuclideanSpace ℝ (Fin 2))) [∀ k, DecidablePred (· ∈ L k)] :
    ∀ m : ℕ,
      1 ≤ (dlmLoopRun (a := a) L m).nextIdx ∧
      (∀ x : a, (dlmLoopRun (a := a) L m).assign x < (dlmLoopRun (a := a) L m).nextIdx) ∧
      (∀ x : a, (dlmLoopRun (a := a) L m).assign x = 0 ↔ ∀ k < m, x.1 ∉ L k) ∧
      (∀ x y : a, (dlmLoopRun (a := a) L m).assign x ≠ 0 →
        ((dlmLoopRun (a := a) L m).assign x = (dlmLoopRun (a := a) L m).assign y ↔
          ∃ k < m, x.1 ∈ visiblePart L (a : Set _) k ∧ y.1 ∈ visiblePart L (a : Set _) k)) := by
  intro m
  induction m with
  | zero =>
    refine ⟨le_rfl, fun _ ↦ zero_lt_one, fun _ ↦ by simp [dlmLoopRun], fun x _ hx ↦ ?_⟩
    exact False.elim (hx rfl)
  | succ m ih =>
    rcases ih with ⟨hpos, hlt, hzero, hpart⟩
    simp only [dlmLoopRun, dlmLoopStep]
    by_cases hguard : ∃ x : a, (dlmLoopRun L m).assign x = 0 ∧ x.1 ∈ L m
    · rw [ite_eq_left hguard]
      refine ⟨by dsimp only; omega, fun x ↦ ?_, fun x ↦ ?_, fun x y hx ↦ ?_⟩
      · dsimp only
        split_ifs
        · omega
        · exact (hlt x).trans (Nat.lt_succ_self _)
      · dsimp only
        by_cases hx_new : (dlmLoopRun L m).assign x = 0 ∧ x.1 ∈ L m
        · rw [ite_eq_left hx_new]
          constructor
          · intro h0
            omega
          · intro hall
            exact False.elim (hall m (Nat.lt_succ_self m) hx_new.2)
        · rw [ite_eq_right hx_new, hzero x]
          constructor
          · intro hall k hk
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
            · exact hall k hkm
            · intro hxLm
              exact hx_new ⟨(hzero x).mpr hall, hxLm⟩
          · intro hall k hk
            exact hall k (Nat.lt_succ_of_lt hk)
      · dsimp only at hx ⊢
        by_cases hxm : (dlmLoopRun L m).assign x = 0 ∧ x.1 ∈ L m
        · by_cases hym : (dlmLoopRun L m).assign y = 0 ∧ y.1 ∈ L m
          · rw [ite_eq_left hxm, ite_eq_left hym]
            have hxvis : x.1 ∈ visiblePart L (a : Set _) m :=
              mem_visiblePart_iff.mpr ⟨hxm.2, (hzero x).mp hxm.1, x.2⟩
            have hyvis : y.1 ∈ visiblePart L (a : Set _) m :=
              mem_visiblePart_iff.mpr ⟨hym.2, (hzero y).mp hym.1, y.2⟩
            simp only [true_iff]
            exact ⟨m, Nat.lt_succ_self m, hxvis, hyvis⟩
          · rw [ite_eq_left hxm, ite_eq_right hym]
            constructor
            · intro heq
              exact False.elim ((hlt y).ne heq.symm)
            · rintro ⟨k, hk, hxk, hyk⟩
              rw [mem_visiblePart_iff] at hxk hyk
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
              · exact False.elim ((hzero x).mp hxm.1 k hkm hxk.1)
              · exact False.elim (hym ⟨(hzero y).mpr hyk.2.1, hyk.1⟩)
        · by_cases hym : (dlmLoopRun L m).assign y = 0 ∧ y.1 ∈ L m
          · rw [ite_eq_right hxm, ite_eq_left hym]
            constructor
            · intro heq
              exact False.elim ((hlt x).ne heq)
            · rintro ⟨k, hk, hxk, hyk⟩
              rw [mem_visiblePart_iff] at hxk hyk
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
              · exact False.elim ((hzero y).mp hym.1 k hkm hyk.1)
              · exact False.elim (hxm ⟨(hzero x).mpr hxk.2.1, hxk.1⟩)
          · rw [ite_eq_right hxm] at hx ⊢
            rw [ite_eq_right hym, hpart x y hx]
            constructor
            · rintro ⟨k, hk, hxk, hyk⟩
              exact ⟨k, Nat.lt_succ_of_lt hk, hxk, hyk⟩
            · rintro ⟨k, hk, hxk, hyk⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
              · exact ⟨k, hkm, hxk, hyk⟩
              · rw [mem_visiblePart_iff] at hxk
                exact False.elim (hxm ⟨(hzero x).mpr hxk.2.1, hxk.1⟩)
    · rw [ite_eq_right hguard]
      push Not at hguard
      refine ⟨hpos, hlt, fun x ↦ ?_, fun x y hx ↦ ?_⟩
      · rw [hzero x]
        constructor
        · intro hall k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
          · exact hall k hkm
          · exact hguard x ((hzero x).mpr hall)
        · intro hall k hk
          exact hall k (Nat.lt_succ_of_lt hk)
      · rw [hpart x y hx]
        constructor
        · rintro ⟨k, hk, hxk, hyk⟩
          exact ⟨k, Nat.lt_succ_of_lt hk, hxk, hyk⟩
        · rintro ⟨k, hk, hxk, hyk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
          · exact ⟨k, hkm, hxk, hyk⟩
          · rw [mem_visiblePart_iff] at hxk
            exact False.elim (hguard x ((hzero x).mpr hxk.2.1) hxk.1)

end SimulationAlgorithm

/-! ### Running example (Examples 1–2) -/

section RunningExample

/-- Leaf centers for Example 1 (`dead_leaves_model.tex:56-123`): `(1.7, 1.7)`, `(0.3, 0.6)`,
`(2.3, 0.6)`. -/
@[expose] noncomputable def ex1Pos : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanGeometry.planarPoint (17 / 10) (17 / 10)
  | 1 => EuclideanGeometry.planarPoint (3 / 10) (6 / 10)
  | 2 => EuclideanGeometry.planarPoint (23 / 10) (6 / 10)

/-- Leaf radii for Example 1 (`dead_leaves_model.tex:56-123`): `1.1`, `1.5`, `1.8`. -/
@[expose] noncomputable def ex1Radius : Fin 3 → ℝ
  | 0 => 11 / 10
  | 1 => 3 / 2
  | 2 => 9 / 5

/-- Leaf closed sets for Example 1 (`dead_leaves_model.tex:56-123`), indexed `0, 1, 2`. -/
@[expose] noncomputable def ex1Leaf : ℕ → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => Metric.closedBall (ex1Pos 0) (ex1Radius 0)
  | 1 => Metric.closedBall (ex1Pos 1) (ex1Radius 1)
  | 2 => Metric.closedBall (ex1Pos 2) (ex1Radius 2)
  | _ + 3 => ∅

/-- Continuous visible square `A = [0, 2]^2` in Example 2 (`dead_leaves_model.tex:232-277`). -/
@[expose] def ex1Domain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc 0 2 ∧ p 1 ∈ Set.Icc 0 2}

/-- Discrete 9-pixel grid `a = {0, 1, 2}^2` in Example 2 (`dead_leaves_model.tex:232-277`). -/
@[expose] noncomputable def ex1Pixels : Finset (EuclideanSpace ℝ (Fin 2)) :=
  ({0, 1, 2} : Finset ℕ).biUnion fun i ↦
    ({0, 1, 2} : Finset ℕ).image fun (j : ℕ) ↦ EuclideanGeometry.planarPoint (i : ℝ) (j : ℝ)

/-- Visible part `v_1 = {(1, 1), (1, 2), (2, 1), (2, 2)}` in Example 2. -/
@[expose] noncomputable def ex1PartOne : Finset (EuclideanSpace ℝ (Fin 2)) :=
  { EuclideanGeometry.planarPoint 1 1,
    EuclideanGeometry.planarPoint 1 2,
    EuclideanGeometry.planarPoint 2 1,
    EuclideanGeometry.planarPoint 2 2 }

/-- Visible part `v_2 = {(0, 0), (0, 1), (1, 0), (0, 2)}` in Example 2. -/
@[expose] noncomputable def ex1PartTwo : Finset (EuclideanSpace ℝ (Fin 2)) :=
  { EuclideanGeometry.planarPoint 0 0,
    EuclideanGeometry.planarPoint 0 1,
    EuclideanGeometry.planarPoint 1 0,
    EuclideanGeometry.planarPoint 0 2 }

/-- Visible part `v_3 = {(2, 0)}` in Example 2. -/
@[expose] noncomputable def ex1PartThree : Finset (EuclideanSpace ℝ (Fin 2)) :=
  { EuclideanGeometry.planarPoint 2 0 }

/-- All three centers in Example 1 lie in the sampling square `B = [-2.5, 4.5]^2`
(`dead_leaves_model.tex:56-123`). -/
theorem ex1Pos_mem_boundSet (i : Fin 3) :
    ex1Pos i ∈ {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Set.Icc (-5 / 2 : ℝ) (9 / 2) ∧ p 1 ∈ Set.Icc (-5 / 2 : ℝ) (9 / 2)} := by
  fin_cases i <;>
    simp only [ex1Pos, Set.mem_ofPred_eq, Set.mem_Icc, EuclideanGeometry.planarPoint_apply_zero,
      EuclideanGeometry.planarPoint_apply_one] <;>
    constructor <;> constructor <;> norm_num

private lemma mem_ex1Leaf_iff_sq (i : Fin 3) (k : ℕ) (hik : i.1 = k) (x y : ℝ) :
    EuclideanGeometry.planarPoint x y ∈ ex1Leaf k ↔
      (x - ex1Pos i 0) ^ 2 + (y - ex1Pos i 1) ^ 2 ≤ ex1Radius i ^ 2 := by
  subst hik
  have hnn : 0 ≤ ex1Radius i := by fin_cases i <;> norm_num [ex1Radius]
  have hdef : ex1Leaf i.1 = Metric.closedBall (ex1Pos i) (ex1Radius i) := by
    fin_cases i <;> rfl
  rw [hdef, Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg hnn, EuclideanGeometry.dist_sq_eq]
  simp

private lemma mem_ex1Pixels_cases {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ ex1Pixels) :
    p = EuclideanGeometry.planarPoint 0 0 ∨ p = EuclideanGeometry.planarPoint 0 1 ∨
    p = EuclideanGeometry.planarPoint 0 2 ∨ p = EuclideanGeometry.planarPoint 1 0 ∨
    p = EuclideanGeometry.planarPoint 1 1 ∨ p = EuclideanGeometry.planarPoint 1 2 ∨
    p = EuclideanGeometry.planarPoint 2 0 ∨ p = EuclideanGeometry.planarPoint 2 1 ∨
    p = EuclideanGeometry.planarPoint 2 2 := by
  simp only [ex1Pixels, Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton] at hp
  rcases hp with ⟨i, rfl | rfl | rfl, j, rfl | rfl | rfl, rfl⟩ <;> simp

/-- Exact visible leaf verification for Example 2 (`dead_leaves_model.tex:232-277`): restricting
the visible parts of the three closed disks to `{0, 1, 2}^2` produces `v_1`, `v_2`, `v_3`. -/
theorem ex1_visible_parts_eq :
    (∀ p : EuclideanSpace ℝ (Fin 2),
      (p ∈ visiblePart ex1Leaf ex1Domain 0 ∧ p ∈ ex1Pixels) ↔ p ∈ ex1PartOne) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2),
      (p ∈ visiblePart ex1Leaf ex1Domain 1 ∧ p ∈ ex1Pixels) ↔ p ∈ ex1PartTwo) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2),
      (p ∈ visiblePart ex1Leaf ex1Domain 2 ∧ p ∈ ex1Pixels) ↔ p ∈ ex1PartThree) := by
  have h0 (x y : ℝ) : EuclideanGeometry.planarPoint x y ∈ ex1Leaf 0 ↔
      (x - 17 / 10) ^ 2 + (y - 17 / 10) ^ 2 ≤ (11 / 10) ^ 2 := by
    rw [mem_ex1Leaf_iff_sq 0 0 rfl]; norm_num [ex1Pos, ex1Radius]
  have h1 (x y : ℝ) : EuclideanGeometry.planarPoint x y ∈ ex1Leaf 1 ↔
      (x - 3 / 10) ^ 2 + (y - 6 / 10) ^ 2 ≤ (3 / 2) ^ 2 := by
    rw [mem_ex1Leaf_iff_sq 1 1 rfl]; norm_num [ex1Pos, ex1Radius]
  have h2 (x y : ℝ) : EuclideanGeometry.planarPoint x y ∈ ex1Leaf 2 ↔
      (x - 23 / 10) ^ 2 + (y - 6 / 10) ^ 2 ≤ (9 / 5) ^ 2 := by
    rw [mem_ex1Leaf_iff_sq 2 2 rfl]; norm_num [ex1Pos, ex1Radius]
  have hmem_pix : ∀ x y : ℕ, x ≤ 2 → y ≤ 2 →
      EuclideanGeometry.planarPoint (x : ℝ) (y : ℝ) ∈ ex1Pixels := fun x y hx hy ↦ by
    simp only [ex1Pixels, Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨x, by omega, y, by omega, rfl⟩
  have hmem_dom : ∀ x y : ℝ, x ∈ Set.Icc 0 2 → y ∈ Set.Icc 0 2 →
      EuclideanGeometry.planarPoint x y ∈ ex1Domain := fun _ _ hx hy ↦
    ⟨by simpa using hx, by simpa using hy⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p; constructor
    · rintro ⟨hpv, hpp⟩
      rw [mem_visiblePart_iff] at hpv
      rcases mem_ex1Pixels_cases hpp with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (simp [ex1PartOne]; done) | exact absurd hpv.1 (by rw [h0]; norm_num)
    · intro hp1
      simp only [ex1PartOne, Finset.mem_insert, Finset.mem_singleton] at hp1
      rcases hp1 with rfl | rfl | rfl | rfl <;>
        refine ⟨mem_visiblePart_iff.mpr ⟨by rw [h0]; norm_num, fun _ _ ↦ by omega,
          hmem_dom _ _ (by norm_num) (by norm_num)⟩, ?_⟩
      · simpa using hmem_pix 1 1 (by decide) (by decide)
      · simpa using hmem_pix 1 2 (by decide) (by decide)
      · simpa using hmem_pix 2 1 (by decide) (by decide)
      · simpa using hmem_pix 2 2 (by decide) (by decide)
  · intro p; constructor
    · rintro ⟨hpv, hpp⟩
      rw [mem_visiblePart_iff] at hpv
      rcases mem_ex1Pixels_cases hpp with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (simp [ex1PartTwo]; done)
        | (apply absurd hpv.1; rw [h1]; norm_num; done)
        | (apply absurd _ (hpv.2.1 0 zero_lt_one); rw [h0]; norm_num)
    · intro hp2
      simp only [ex1PartTwo, Finset.mem_insert, Finset.mem_singleton] at hp2
      rcases hp2 with rfl | rfl | rfl | rfl <;>
        refine ⟨mem_visiblePart_iff.mpr ⟨by rw [h1]; norm_num,
          fun j _ ↦ by rw [show j = 0 by omega, h0]; norm_num,
          hmem_dom _ _ (by norm_num) (by norm_num)⟩, ?_⟩
      · simpa using hmem_pix 0 0 (by decide) (by decide)
      · simpa using hmem_pix 0 1 (by decide) (by decide)
      · simpa using hmem_pix 1 0 (by decide) (by decide)
      · simpa using hmem_pix 0 2 (by decide) (by decide)
  · intro p; constructor
    · rintro ⟨hpv, hpp⟩
      rw [mem_visiblePart_iff] at hpv
      rcases mem_ex1Pixels_cases hpp with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (simp [ex1PartThree]; done)
        | (apply absurd _ (hpv.2.1 1 (by decide)); rw [h1]; norm_num; done)
        | (apply absurd _ (hpv.2.1 0 (by decide)); rw [h0]; norm_num)
    · intro hp3
      simp only [ex1PartThree, Finset.mem_singleton] at hp3; subst hp3
      exact ⟨mem_visiblePart_iff.mpr ⟨by rw [h2]; norm_num, fun j _ ↦ by
        rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;> [rw [h0]; rw [h1]] <;> norm_num,
        hmem_dom 2 0 (by norm_num) (by norm_num)⟩,
        by simpa using hmem_pix 2 0 (by decide) (by decide)⟩

/-- `ex1PartOne`, `ex1PartTwo`, and `ex1PartThree` cover all 9 grid pixels `{0, 1, 2}^2` and are
pairwise disjoint. -/
theorem ex1_partition_union_and_disjoint :
    ex1PartOne ∪ ex1PartTwo ∪ ex1PartThree = ex1Pixels ∧
    Disjoint ex1PartOne ex1PartTwo ∧
    Disjoint ex1PartOne ex1PartThree ∧
    Disjoint ex1PartTwo ex1PartThree := by
  have h12 : Disjoint ex1PartOne ex1PartTwo := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [ex1PartOne, ex1PartTwo, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with rfl | rfl | rfl | rfl <;> rcases hp2 with h | h | h | h <;>
      rw [EuclideanGeometry.planarPoint_inj] at h <;> norm_num at h
  have h13 : Disjoint ex1PartOne ex1PartThree := by
    rw [Finset.disjoint_left]; intro p hp1 hp3
    simp only [ex1PartOne, ex1PartThree, Finset.mem_insert, Finset.mem_singleton] at hp1 hp3
    rw [hp3] at hp1
    rcases hp1 with h | h | h | h <;> rw [EuclideanGeometry.planarPoint_inj] at h <;> norm_num at h
  have h23 : Disjoint ex1PartTwo ex1PartThree := by
    rw [Finset.disjoint_left]; intro p hp2 hp3
    simp only [ex1PartTwo, ex1PartThree, Finset.mem_insert, Finset.mem_singleton] at hp2 hp3
    rw [hp3] at hp2
    rcases hp2 with h | h | h | h <;> rw [EuclideanGeometry.planarPoint_inj] at h <;> norm_num at h
  refine ⟨?_, h12, h13, h23⟩
  ext p; constructor
  · intro hp
    simp only [Finset.mem_union, ex1PartOne, ex1PartTwo, ex1PartThree, Finset.mem_insert,
      Finset.mem_singleton] at hp
    have hmem_pix : ∀ x y : ℕ, x ≤ 2 → y ≤ 2 →
        EuclideanGeometry.planarPoint (x : ℝ) (y : ℝ) ∈ ex1Pixels := by
      intro x y hx hy
      simp only [ex1Pixels, Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨x, by omega, y, by omega, rfl⟩
    rcases hp with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | rfl <;>
      [simpa using hmem_pix 1 1 (by decide) (by decide);
       simpa using hmem_pix 1 2 (by decide) (by decide);
       simpa using hmem_pix 2 1 (by decide) (by decide);
       simpa using hmem_pix 2 2 (by decide) (by decide);
       simpa using hmem_pix 0 0 (by decide) (by decide);
       simpa using hmem_pix 0 1 (by decide) (by decide);
       simpa using hmem_pix 1 0 (by decide) (by decide);
       simpa using hmem_pix 0 2 (by decide) (by decide);
       simpa using hmem_pix 2 0 (by decide) (by decide)]
  · intro hp
    rcases mem_ex1Pixels_cases hp with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ex1PartOne, ex1PartTwo, ex1PartThree]

lemma ex1Pixels_def :
    ex1Pixels =
      ({0, 1, 2} : Finset ℕ).biUnion fun i ↦
        ({0, 1, 2} : Finset ℕ).image fun (j : ℕ) ↦ EuclideanGeometry.planarPoint (i : ℝ) (j : ℝ) :=
  rfl

lemma ex1PartOne_def :
    ex1PartOne =
      { EuclideanGeometry.planarPoint 1 1,
        EuclideanGeometry.planarPoint 1 2,
        EuclideanGeometry.planarPoint 2 1,
        EuclideanGeometry.planarPoint 2 2 } :=
  rfl

lemma ex1PartTwo_def :
    ex1PartTwo =
      { EuclideanGeometry.planarPoint 0 0,
        EuclideanGeometry.planarPoint 0 1,
        EuclideanGeometry.planarPoint 1 0,
        EuclideanGeometry.planarPoint 0 2 } :=
  rfl

lemma ex1PartThree_def :
    ex1PartThree = { EuclideanGeometry.planarPoint 2 0 } :=
  rfl

/-- Cardinality of `ex1PartOne` (`#v_1 = 4`). -/
theorem ex1PartOne_card : ex1PartOne.card = 4 := by
  rw [ex1PartOne_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton, EuclideanGeometry.planarPoint_inj]
      norm_num

/-- Cardinality of `ex1PartTwo` (`#v_2 = 4`). -/
theorem ex1PartTwo_card : ex1PartTwo.card = 4 := by
  rw [ex1PartTwo_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton, EuclideanGeometry.planarPoint_inj]
      norm_num

/-- Cardinality of `ex1PartThree` (`#v_3 = 1`). -/
theorem ex1PartThree_card : ex1PartThree.card = 1 := by
  rw [ex1PartThree_def, Finset.card_singleton]

/-- Cardinality of the 9-pixel grid `ex1Pixels` in Example 2 (`dead_leaves_model.tex:232-277`). -/
theorem ex1Pixels_card : ex1Pixels.card = 9 := by
  obtain ⟨hun, h12, h13, h23⟩ := ex1_partition_union_and_disjoint
  rw [← hun, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12, ex1PartOne_card, ex1PartTwo_card, ex1PartThree_card]

end RunningExample

end Papers.arxiv_2512_05539
