module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander I. Bufetov, "Uniform Continuity
   in Distribution for Borel Transformations of Random Fields", arXiv:2512.24441,
   https://arxiv.org/abs/2512.24441. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24441.SeqSpaceMain

import Mathlib.Topology.MetricSpace.PiNat

/-!
# Limit Uniform Continuity and Coordinate Subspace Embeddings on `ℂ^ℕ`

Formalization of Corollary 2.4 (`cor:2.4`) and Proposition 2.5 (`prop:2.5`) from Section 2
of Bufetov's paper *Uniform Continuity in Distribution for Borel Transformations of Random
Fields* (`arXiv:2512.24441`).

## Main declarations

* `Papers.«arxiv-2512.24441».cor2_4_uniformContinuous_of_tendsto`: Corollary 2.4 (`cor:2.4`),
  showing that if `g_n → g` in $\mathscr{B}(\mathfrak{N} \times V, \mathbb{C}^{\mathbb{N}})$
  and each `(g_n)_*` is continuous on the compact set $\mathfrak{N}$, then `g_*` is
  uniformly continuous.
* `Papers.«arxiv-2512.24441».subCoordProj`, `Papers.«arxiv-2512.24441».subCoordProjMeasure`,
  `Papers.«arxiv-2512.24441».HasUniformCoordApprox`, and
  `Papers.«arxiv-2512.24441».prop2_5_isEmbedding`: Proposition 2.5 (`prop:2.5`), showing that
  under the uniform coordinate approximation condition `(eq:cond)`, the projection
  $\mathbb{C}^{\mathbb{N}} \to \mathbb{C}^{S_0}$ induces a topological embedding of the
  compact set $\mathfrak{N} \subset \mathfrak{M}_1(\mathbb{C}^{\mathbb{N}})$ onto its image.

## Source correspondence

* Section 2 (`cor:2.4`, `eq:cond`, `prop:2.5`, lines 287–309)
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2512_24441

attribute [local instance] seqComplexMetricSpace

/-! ### Corollary 2.4 (`cor:2.4`) -/

/-- **Corollary 2.4 (`cor:2.4`)**: Let $\mathfrak{N} \subset \mathfrak{M}_1(W)$ be compact and
let $g_n \in \mathscr{B}(\mathfrak{N} \times V, \mathbb{C}^{\mathbb{N}})$ converge to $g$ in
$\mathscr{B}(\mathfrak{N} \times V, \mathbb{C}^{\mathbb{N}})$. If $(g_n)_*$ is continuous on
$\mathfrak{N}$ for every $n \in \mathbb{N}$, then $g_* : \mathfrak{N} \to
\mathfrak{M}_1(\mathbb{C}^{\mathbb{N}})$ is uniformly continuous with respect to the
Lévy–Prokhorov metrics. -/
theorem cor2_4_uniformContinuous_of_tendsto {W : Type*} [PseudoMetricSpace W]
    [TopologicalSpace.SeparableSpace W] [MeasurableSpace W] [OpensMeasurableSpace W]
    [BorelSpace W]
    {𝔑 : Set (ProbabilityMeasure W)} (h𝔑 : IsCompact 𝔑)
    {V : Set W} (hV : MeasurableSet V) (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1)
    (gSeq : ℕ → BorelKernelMap 𝔑 V (ℕ → ℂ)) (g : BorelKernelMap 𝔑 V (ℕ → ℂ))
    (hcont : ∀ n : ℕ, Continuous (pushforwardMap hV h𝔑V (gSeq n)))
    (htend :
      let _ : PseudoMetricSpace (BorelKernelMap 𝔑 V (ℕ → ℂ)) :=
        coordProbPseudoMetricSpace hV h𝔑V
      Tendsto gSeq atTop (𝓝 g)) :
    let _ : MetricSpace (ProbabilityMeasure W) :=
      MetricSpace.induced LevyProkhorov.ofMeasure
        (fun _ _ h ↦ congrArg LevyProkhorov.toMeasure h)
        LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure
    let _ : MetricSpace (ProbabilityMeasure (ℕ → ℂ)) :=
      MetricSpace.induced LevyProkhorov.ofMeasure
        (fun _ _ h ↦ congrArg LevyProkhorov.toMeasure h)
        LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure
    UniformContinuous (pushforwardMap hV h𝔑V g) := by
  let instCoord : PseudoMetricSpace (BorelKernelMap 𝔑 V (ℕ → ℂ)) :=
    coordProbPseudoMetricSpace hV h𝔑V
  let instProb : PseudoMetricSpace (BorelKernelMap 𝔑 V (ℕ → ℂ)) :=
    probPseudoMetricSpace hV h𝔑V
  have htend' :
      @Tendsto ℕ (BorelKernelMap 𝔑 V (ℕ → ℂ)) gSeq atTop
        (@nhds _ instCoord.toUniformSpace.toTopologicalSpace g) := htend
  have htend_prob :
      @Tendsto ℕ (BorelKernelMap 𝔑 V (ℕ → ℂ)) gSeq atTop
        (@nhds _ instProb.toUniformSpace.toTopologicalSpace g) :=
    (@Continuous.tendsto _ _ instCoord.toUniformSpace.toTopologicalSpace
      instProb.toUniformSpace.toTopologicalSpace id
      (@UniformContinuous.continuous _ _ instCoord.toUniformSpace instProb.toUniformSpace id
        (uniformContinuous_id_coordProb_to_prob hV h𝔑V)) g).comp htend'
  have hpush_tend : Tendsto (fun n ↦ pushforwardBorelMap hV h𝔑V (gSeq n)) atTop
      (@nhds _ borelMeasureMapMetricSpace.toUniformSpace.toTopologicalSpace
        (pushforwardBorelMap hV h𝔑V g)) := by
    let instBM : MetricSpace (BorelMeasureMap 𝔑 (ℕ → ℂ)) := borelMeasureMapMetricSpace
    rw [@Metric.tendsto_nhds _ _ instBM.toPseudoMetricSpace _ _ _]
    intro ε hε
    let ε₀ : ℝ := min (ε / 2) (1 / 2)
    have hε₀_pos : 0 < ε₀ := lt_min (half_pos hε) (by norm_num)
    filter_upwards [(@Metric.tendsto_nhds _ _ instProb _ _ _).mp htend_prob ε₀ hε₀_pos] with n hn
    change kyFanDist hV h𝔑V (gSeq n) g < ε₀ at hn
    have hsup : probSupTail hV h𝔑V (gSeq n) g ε₀ ≤ ε₀ :=
      probSupTail_le_of_kyFanDist_lt hV h𝔑V hn
    have hcheb : chebyshevLPDist (pushforwardBorelMap hV h𝔑V (gSeq n))
        (pushforwardBorelMap hV h𝔑V g) ≤ ε₀ := by
      refine chebyshevLPDist_le_of_forall _ _ hε₀_pos.le fun η ↦ ?_
      let μV := restrictToSubtype hV η.1 (h𝔑V η.1 η.2)
      have hf1 : Measurable (fun v : V ↦ gSeq n η v) :=
        (gSeq n).measurable_toFun.comp measurable_prodMk_left
      have hf2 : Measurable (fun v : V ↦ g η v) :=
        g.measurable_toFun.comp measurable_prodMk_left
      rw [pushforwardBorelMap_apply, pushforwardBorelMap_apply,
        pushforwardMap_def, pushforwardMap_def]
      exact (levyProkhorovDist_map_le_of_measure_dist_gt_le μV hf1 hf2 hε₀_pos.le
        ((probSupTail_apply_le hV h𝔑V (gSeq n) g ε₀ η).trans hsup))
    exact hcheb.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  let instLPW := LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure (Ω := W)
  let instLPC := LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure (Ω := ℕ → ℂ)
  let instW : MetricSpace (ProbabilityMeasure W) :=
    MetricSpace.induced LevyProkhorov.ofMeasure
      (fun _ _ h ↦ congrArg LevyProkhorov.toMeasure h) instLPW
  let instC : MetricSpace (ProbabilityMeasure (ℕ → ℂ)) :=
    MetricSpace.induced LevyProkhorov.ofMeasure
      (fun _ _ h ↦ congrArg LevyProkhorov.toMeasure h) instLPC
  let instSubW : MetricSpace 𝔑 := MetricSpace.induced Subtype.val Subtype.val_injective instW
  have htopW : (ProbabilityMeasure.instTopologicalSpace : TopologicalSpace (ProbabilityMeasure W)) =
      instW.toUniformSpace.toTopologicalSpace :=
    LevyProkhorov.probabilityMeasureHomeomorph.isInducing.1
  have htopSubW :
      (@instTopologicalSpaceSubtype (ProbabilityMeasure W) (· ∈ 𝔑)
        ProbabilityMeasure.instTopologicalSpace) =
      instSubW.toUniformSpace.toTopologicalSpace :=
    congrArg (TopologicalSpace.induced (Subtype.val : 𝔑 → ProbabilityMeasure W)) htopW
  have hcont_g : @Continuous 𝔑 (ProbabilityMeasure (ℕ → ℂ))
      instSubW.toUniformSpace.toTopologicalSpace instC.toUniformSpace.toTopologicalSpace
      (pushforwardMap hV h𝔑V g) := by
    rw [@continuous_iff_continuousAt _ _
      instSubW.toUniformSpace.toTopologicalSpace instC.toUniformSpace.toTopologicalSpace]
    intro η
    rw [@Metric.continuousAt_iff _ _ instSubW.toPseudoMetricSpace instC.toPseudoMetricSpace _]
    intro ε hε
    let instBM : MetricSpace (BorelMeasureMap 𝔑 (ℕ → ℂ)) := borelMeasureMapMetricSpace
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((@Metric.tendsto_nhds _ _ instBM.toPseudoMetricSpace _ _ _).mp hpush_tend
        (ε / 3) (by positivity))
    have hN' : chebyshevLPDist (pushforwardBorelMap hV h𝔑V (gSeq N))
        (pushforwardBorelMap hV h𝔑V g) < ε / 3 := hN N le_rfl
    have hcontN : Continuous (fun κ : 𝔑 ↦
        LevyProkhorov.ofMeasure (pushforwardMap hV h𝔑V (gSeq N) κ)) :=
      LevyProkhorov.probabilityMeasureHomeomorph.continuous.comp (hcont N)
    have hmemN :
        {κ : 𝔑 | levyProkhorovDist (pushforwardMap hV h𝔑V (gSeq N) κ : Measure (ℕ → ℂ))
          (pushforwardMap hV h𝔑V (gSeq N) η : Measure (ℕ → ℂ)) < ε / 3} ∈
        @nhds 𝔑 instSubW.toUniformSpace.toTopologicalSpace η := by
      rw [← htopSubW]
      exact hcontN.continuousAt.preimage_mem_nhds
        (@Metric.ball_mem_nhds _ instLPC.toPseudoMetricSpace
          (LevyProkhorov.ofMeasure (pushforwardMap hV h𝔑V (gSeq N) η)) (ε / 3) (by positivity))
    obtain ⟨δ, hδ, hδ_sub⟩ :=
      (@Metric.nhds_basis_ball _ instSubW.toPseudoMetricSpace η).mem_iff.mp hmemN
    refine ⟨δ, hδ, fun {κ} hκ ↦ ?_⟩
    have hmid : levyProkhorovDist (pushforwardMap hV h𝔑V (gSeq N) κ : Measure (ℕ → ℂ))
        (pushforwardMap hV h𝔑V (gSeq N) η : Measure (ℕ → ℂ)) < ε / 3 := hδ_sub hκ
    have h1 : levyProkhorovDist (pushforwardMap hV h𝔑V g κ : Measure (ℕ → ℂ))
        (pushforwardMap hV h𝔑V (gSeq N) κ : Measure (ℕ → ℂ)) < ε / 3 := by
      rw [levyProkhorovDist_comm]
      exact (chebyshevLPDist_apply_le _ _ κ).trans_lt hN'
    have h3 : levyProkhorovDist (pushforwardMap hV h𝔑V (gSeq N) η : Measure (ℕ → ℂ))
        (pushforwardMap hV h𝔑V g η : Measure (ℕ → ℂ)) < ε / 3 :=
      (chebyshevLPDist_apply_le _ _ η).trans_lt hN'
    change levyProkhorovDist (pushforwardMap hV h𝔑V g κ : Measure (ℕ → ℂ))
      (pushforwardMap hV h𝔑V g η : Measure (ℕ → ℂ)) < ε
    calc
      levyProkhorovDist (pushforwardMap hV h𝔑V g κ : Measure (ℕ → ℂ))
          (pushforwardMap hV h𝔑V g η : Measure (ℕ → ℂ))
        ≤ levyProkhorovDist (pushforwardMap hV h𝔑V g κ : Measure (ℕ → ℂ))
            (pushforwardMap hV h𝔑V (gSeq N) κ : Measure (ℕ → ℂ)) +
          (levyProkhorovDist (pushforwardMap hV h𝔑V (gSeq N) κ : Measure (ℕ → ℂ))
            (pushforwardMap hV h𝔑V (gSeq N) η : Measure (ℕ → ℂ)) +
           levyProkhorovDist (pushforwardMap hV h𝔑V (gSeq N) η : Measure (ℕ → ℂ))
            (pushforwardMap hV h𝔑V g η : Measure (ℕ → ℂ))) :=
          (levyProkhorovDist_triangle _ _ _).trans
            (add_le_add_right (levyProkhorovDist_triangle _ _ _) _)
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add hmid h3)
      _ = ε := by ring
  have hcpt : @CompactSpace 𝔑 instSubW.toUniformSpace.toTopologicalSpace := by
    have hc := isCompact_iff_compactSpace.mp h𝔑
    change @CompactSpace 𝔑 (@instTopologicalSpaceSubtype (ProbabilityMeasure W) (· ∈ 𝔑)
      ProbabilityMeasure.instTopologicalSpace) at hc
    rwa [htopSubW] at hc
  exact @CompactSpace.uniformContinuous_of_continuous 𝔑 (ProbabilityMeasure (ℕ → ℂ))
    instSubW.toUniformSpace instC.toUniformSpace hcpt (pushforwardMap hV h𝔑V g) hcont_g

/-! ### Proposition 2.5 (`prop:2.5`) -/

/-- Coordinate restriction `(ℕ → ℂ) → (S₀ → ℂ)` onto a subset `S₀ ⊆ ℕ`. -/
def subCoordProj (S₀ : Set ℕ) (t : ℕ → ℂ) : S₀ → ℂ :=
  fun s ↦ t s.1

@[simp]
lemma subCoordProj_apply (S₀ : Set ℕ) (t : ℕ → ℂ) (s : S₀) : subCoordProj S₀ t s = t s.1 := by rfl

lemma continuous_subCoordProj (S₀ : Set ℕ) : Continuous (subCoordProj S₀) :=
  continuous_pi fun s ↦ continuous_apply s.1

lemma measurable_subCoordProj (S₀ : Set ℕ) : Measurable (subCoordProj S₀) :=
  (continuous_subCoordProj S₀).measurable

/-- Pushforward of a probability measure on `ℕ → ℂ` along `subCoordProj S₀`. -/
noncomputable def subCoordProjMeasure (S₀ : Set ℕ) (η : ProbabilityMeasure (ℕ → ℂ)) :
    ProbabilityMeasure (S₀ → ℂ) :=
  η.map (subCoordProj S₀)

lemma subCoordProjMeasure_def (S₀ : Set ℕ) (η : ProbabilityMeasure (ℕ → ℂ)) :
    subCoordProjMeasure S₀ η = η.map (subCoordProj S₀) := by rfl

lemma continuous_subCoordProjMeasure (S₀ : Set ℕ) : Continuous (subCoordProjMeasure S₀) :=
  ProbabilityMeasure.continuous_map (continuous_subCoordProj S₀)

/-- Uniform coordinate approximation condition `(eq:cond)` on `S₀ ⊆ ℕ` and
$\mathfrak{N} \subset \mathfrak{M}_1(\mathbb{C}^{\mathbb{N}})$ (Section 2, line 297). -/
@[expose]
def HasUniformCoordApprox (S₀ : Set ℕ) (𝔑 : Set (ProbabilityMeasure (ℕ → ℂ))) : Prop :=
  ∀ (n : ℕ) {δ ε : ℝ}, 0 < δ → 0 < ε →
    ∃ s₀ ∈ S₀, ∀ η : 𝔑,
      (η.1 : Measure (ℕ → ℂ)).real {t : ℕ → ℂ | δ < dist (t n) (t s₀)} < ε

/-- **Proposition 2.5 (`prop:2.5`)**: Under condition `(eq:cond)`, the projection
$\mathbb{C}^{\mathbb{N}} \to \mathbb{C}^{S_0}$ induces a topological embedding of the compact
set $\mathfrak{N} \subset \mathfrak{M}_1(\mathbb{C}^{\mathbb{N}})$ onto its image. -/
theorem prop2_5_isEmbedding {S₀ : Set ℕ} {𝔑 : Set (ProbabilityMeasure (ℕ → ℂ))}
    (h𝔑 : IsCompact 𝔑) (hcond : HasUniformCoordApprox S₀ 𝔑) :
    Topology.IsEmbedding (fun η : 𝔑 ↦ subCoordProjMeasure S₀ η.1) := by
  have hcpt : CompactSpace 𝔑 := isCompact_iff_compactSpace.mp h𝔑
  have henc : Encodable S₀ := Encodable.ofCountable S₀
  let instS₀ : MetricSpace (S₀ → ℂ) := PiCountable.metricSpace
  have hops : OpensMeasurableSpace (S₀ → ℂ) := BorelSpace.opensMeasurable
  have ht2 : T2Space (ProbabilityMeasure (S₀ → ℂ)) :=
    (@LevyProkhorov.probabilityMeasureHomeomorph (S₀ → ℂ)
      instS₀.toPseudoMetricSpace _ _).symm.t2Space
  refine (((continuous_subCoordProjMeasure S₀).comp continuous_subtype_val).isClosedEmbedding
    ?_).isEmbedding
  intro η₁ η₂ heq
  dsimp only [Function.comp_apply] at heq
  apply Subtype.ext
  refine eq_of_finProjMeasure_eq fun l ↦ ?_
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · ext A _
    rcases Set.eq_empty_or_nonempty A with rfl | ⟨x, hx⟩
    · simp
    · have hA : A = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
      subst hA
      simp
  · let instLP := LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure (Ω := Fin l → ℂ)
    have hlp_zero :
        levyProkhorovDist (finProjMeasure l η₁.1 : Measure (Fin l → ℂ))
          (finProjMeasure l η₂.1 : Measure (Fin l → ℂ)) = 0 := by
      refine le_antisymm ?_ (levyProkhorovDist_prob_nonneg _ _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      let γ : ℝ := δ / (l : ℝ)
      have hγ_pos : 0 < γ := div_pos hδ_pos (Nat.cast_pos.mpr hl_pos)
      have happrox : ∀ i : Fin l, ∃ s₀ ∈ S₀,
          (η₁.1 : Measure (ℕ → ℂ)).real {t : ℕ → ℂ | δ < dist (t i.1) (t s₀)} ≤ γ ∧
          (η₂.1 : Measure (ℕ → ℂ)).real {t : ℕ → ℂ | δ < dist (t i.1) (t s₀)} ≤ γ := by
        intro i
        obtain ⟨s₀, hs₀, hbound⟩ := hcond i.1 hδ_pos hγ_pos
        exact ⟨s₀, hs₀, (hbound η₁).le, (hbound η₂).le⟩
      choose s₀ hs₀ hbound1 hbound2 using happrox
      let φ : (S₀ → ℂ) → (Fin l → ℂ) := fun u i ↦ u ⟨s₀ i, hs₀ i⟩
      have hφ : Measurable φ :=
        (continuous_pi fun i ↦ continuous_apply (⟨s₀ i, hs₀ i⟩ : S₀)).measurable
      let ψ : (ℕ → ℂ) → (Fin l → ℂ) := fun t i ↦ t (s₀ i)
      have hψ : Measurable ψ :=
        (continuous_pi fun i ↦ continuous_apply (s₀ i)).measurable
      have hmap_eq : ∀ η : ProbabilityMeasure (ℕ → ℂ),
          (subCoordProjMeasure S₀ η).map φ = η.map ψ := by
        intro η
        ext A hA
        rw [ProbabilityMeasure.map_apply' _ hφ.aemeasurable hA,
          subCoordProjMeasure,
          ProbabilityMeasure.map_apply' _ (measurable_subCoordProj S₀).aemeasurable (hφ hA),
          ProbabilityMeasure.map_apply' _ hψ.aemeasurable hA]
        rfl
      have hclose : ∀ (η : 𝔑)
          (hb : ∀ i : Fin l, (η.1 : Measure (ℕ → ℂ)).real {t | δ < dist (t i.1) (t (s₀ i))} ≤ γ),
          levyProkhorovDist (finProjMeasure l η.1 : Measure (Fin l → ℂ))
            ((η.1.map ψ : ProbabilityMeasure (Fin l → ℂ)) : Measure (Fin l → ℂ)) ≤ ε / 2 := by
        intro η hb
        rw [finProjMeasure_def]
        refine (levyProkhorovDist_map_le_of_measure_dist_gt_le η.1
          (measurable_finProj l) hψ hδ_pos.le ?_).trans (min_le_left _ _)
        have hsub : {t : ℕ → ℂ | δ < dist (finProj l t) (ψ t)} ⊆
            ⋃ i : Fin l, {t : ℕ → ℂ | δ < dist (t i.1) (t (s₀ i))} := by
          intro t ht
          simp only [mem_ofPred_eq, mem_iUnion] at ht ⊢
          by_contra! hall
          have hle : dist (finProj l t) (ψ t) ≤ δ :=
            (dist_pi_le_iff hδ_pos.le).mpr fun i ↦ by simpa [finProj_apply] using hall i
          linarith
        calc
          (η.1 : Measure (ℕ → ℂ)).real {t : ℕ → ℂ | δ < dist (finProj l t) (ψ t)}
            ≤ (η.1 : Measure (ℕ → ℂ)).real
                (⋃ i : Fin l, {t : ℕ → ℂ | δ < dist (t i.1) (t (s₀ i))}) :=
              measureReal_mono hsub (measure_ne_top _ _)
          _ ≤ ∑ i : Fin l, (η.1 : Measure (ℕ → ℂ)).real
                {t : ℕ → ℂ | δ < dist (t i.1) (t (s₀ i))} :=
              measureReal_iUnion_fintype_le _
          _ ≤ ∑ _i : Fin l, γ := Finset.sum_le_sum fun i _ ↦ hb i
          _ = (l : ℝ) * (δ / (l : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = δ := mul_div_cancel₀ δ (Nat.cast_ne_zero.mpr hl_pos.ne')
      have heq_ψ : ((η₁.1.map ψ : ProbabilityMeasure (Fin l → ℂ)) : Measure (Fin l → ℂ)) =
          ((η₂.1.map ψ : ProbabilityMeasure (Fin l → ℂ)) : Measure (Fin l → ℂ)) := by
        have hm := congrArg (fun ν : ProbabilityMeasure (S₀ → ℂ) ↦
          ((ν.map φ : ProbabilityMeasure (Fin l → ℂ)) : Measure (Fin l → ℂ))) heq
        rw [hmap_eq, hmap_eq] at hm
        exact hm
      calc
        levyProkhorovDist (finProjMeasure l η₁.1 : Measure (Fin l → ℂ))
            (finProjMeasure l η₂.1 : Measure (Fin l → ℂ))
          ≤ levyProkhorovDist (finProjMeasure l η₁.1 : Measure (Fin l → ℂ))
              ((η₁.1.map ψ : ProbabilityMeasure (Fin l → ℂ)) : Measure (Fin l → ℂ)) +
            levyProkhorovDist ((η₁.1.map ψ : ProbabilityMeasure (Fin l → ℂ)) : Measure (Fin l → ℂ))
              (finProjMeasure l η₂.1 : Measure (Fin l → ℂ)) :=
            levyProkhorovDist_triangle _ _ _
        _ = levyProkhorovDist (finProjMeasure l η₁.1 : Measure (Fin l → ℂ))
              ((η₁.1.map ψ : ProbabilityMeasure (Fin l → ℂ)) : Measure (Fin l → ℂ)) +
            levyProkhorovDist (finProjMeasure l η₂.1 : Measure (Fin l → ℂ))
              ((η₂.1.map ψ : ProbabilityMeasure (Fin l → ℂ)) : Measure (Fin l → ℂ)) := by
            rw [heq_ψ, levyProkhorovDist_comm ((η₂.1.map ψ : ProbabilityMeasure (Fin l → ℂ)) :
              Measure (Fin l → ℂ))]
        _ ≤ ε / 2 + ε / 2 := add_le_add (hclose η₁ hbound1) (hclose η₂ hbound2)
        _ = ε := add_halves ε
    have hlp : (LevyProkhorov.ofMeasure (finProjMeasure l η₁.1) :
        LevyProkhorov (ProbabilityMeasure (Fin l → ℂ))) =
        LevyProkhorov.ofMeasure (finProjMeasure l η₂.1) := by
      refine (@dist_eq_zero (LevyProkhorov (ProbabilityMeasure (Fin l → ℂ))) instLP _ _).mp ?_
      rw [LevyProkhorov.dist_probabilityMeasure_def]
      exact hlp_zero
    exact congrArg LevyProkhorov.toMeasure hlp

end Papers.arxiv_2512_24441
