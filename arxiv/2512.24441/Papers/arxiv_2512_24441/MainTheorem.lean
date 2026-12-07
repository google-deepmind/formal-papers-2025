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

public import Papers.arxiv_2512_24441.GeneralPolish
public import Papers.arxiv_2512_24441.SeqSpaceMain

import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Main Uniform Continuity Theorem on Complete Separable Metric Spaces

Formalization of Theorem 1.1 (`thm:main`, lines 178–182) of Bufetov's paper *Uniform Continuity
in Distribution for Borel Transformations of Random Fields* (`arXiv:2512.24441`).

## Main declarations

* `Papers.«arxiv-2512.24441».thm1_1_uniformContinuous`: Theorem 1.1 (`thm:main`), proving that for
  any complete separable metric space $W$, compact subsets $\mathfrak{N}, \widetilde{\mathfrak{N}}
  \subset \mathfrak{M}_1(W)$, and Borel subset $V \subset W$ with $\eta(V) = 1$ for all
  $\eta \in \mathfrak{N}$, the pushforward correspondence $g \mapsto g_*$ is uniformly continuous
  from $\mathscr{B}_{\widetilde{\mathfrak{N}}}(\mathfrak{N} \times V, W)$ (endowed with the
  topology $\mathfrak{T}_{\mathrm{prob}}$ of uniform convergence in probability) to
  $\mathscr{B}(\mathfrak{N}, \widetilde{\mathfrak{N}})$ (endowed with the Tchebycheff uniform
  metric with respect to the Lévy–Prokhorov distance).

## Source correspondence

* Section 1 (`thm:main`, lines 178–182)
* Section 2 (reduction to $W = \mathbb{C}^{\mathbb{N}}$, lines 226–228 and line 285)
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2512_24441

attribute [local instance] seqComplexMetricSpace

/-! ### Theorem 1.1 (`thm:main`) -/

/-- **Theorem 1.1 (`thm:main`)**: Let $W$ be a complete separable metric space, let $\mathfrak{N},
\widetilde{\mathfrak{N}} \subset \mathfrak{M}_1(W)$ be compact subsets, and let $V \subset W$ be a
Borel subset with $\eta(V) = 1$ for every $\eta \in \mathfrak{N}$. Then the correspondence
$g \mapsto g_*$ induces a uniformly continuous map from
$\mathscr{B}_{\widetilde{\mathfrak{N}}}(\mathfrak{N} \times V, W)$ to
$\mathscr{B}(\mathfrak{N}, \widetilde{\mathfrak{N}})$. -/
theorem thm1_1_uniformContinuous {W : Type*} [MetricSpace W] [CompleteSpace W]
    [TopologicalSpace.SeparableSpace W]
    [MeasurableSpace W] [OpensMeasurableSpace W] [BorelSpace W]
    {𝔑 𝔑tilde : Set (ProbabilityMeasure W)} (h𝔑tilde : IsCompact 𝔑tilde)
    {V : Set W} (hV : MeasurableSet V) (h𝔑V : ∀ η ∈ 𝔑, (η : Measure W) V = 1) :
    let _ : PseudoMetricSpace (BorelKernelMap 𝔑 V W) := probPseudoMetricSpace hV h𝔑V
    let _ : MetricSpace (BorelMeasureMap 𝔑 W) := borelMeasureMapMetricSpace
    UniformContinuous
      (fun g : BorelTargetKernelMap hV h𝔑V 𝔑tilde ↦
        (⟨pushforwardBorelMap hV h𝔑V g.1, g.2⟩ : BorelTargetMeasureMap 𝔑 𝔑tilde)) := by
  obtain ⟨φ, _, hlip_Φ, hΦ_inj, _⟩ :=
    prop2_1_topological_embedding (W := W) isCompact_empty
  let Φ : W → (ℕ → ℂ) := fun w n ↦ φ n w
  have hΦ_cont : Continuous Φ := hlip_Φ.continuous
  have hΦ_emb : MeasurableEmbedding Φ := hΦ_cont.measurable.measurableEmbedding hΦ_inj
  have hΦ_map_cont : Continuous (fun μ : ProbabilityMeasure W ↦ μ.map Φ) :=
    ProbabilityMeasure.continuous_map hΦ_cont
  have hΦ_map_inj : Function.Injective (fun μ : ProbabilityMeasure W ↦ μ.map Φ) := by
    intro μ₁ μ₂ heq
    ext A hA
    have him : MeasurableSet (Φ '' A) := hΦ_emb.measurableSet_image.mpr hA
    have h1 : (μ₁ : Measure W) A =
        ((μ₁.map Φ : ProbabilityMeasure (ℕ → ℂ)) : Measure (ℕ → ℂ)) (Φ '' A) := by
      rw [ProbabilityMeasure.map_apply' _ hΦ_cont.aemeasurable him]
      congr 1
      exact (hΦ_inj.preimage_image A).symm
    have h2 : (μ₂ : Measure W) A =
        ((μ₂.map Φ : ProbabilityMeasure (ℕ → ℂ)) : Measure (ℕ → ℂ)) (Φ '' A) := by
      rw [ProbabilityMeasure.map_apply' _ hΦ_cont.aemeasurable him]
      congr 1
      exact (hΦ_inj.preimage_image A).symm
    have heqM : ((μ₁.map Φ : ProbabilityMeasure (ℕ → ℂ)) : Measure (ℕ → ℂ)) =
        (μ₂.map Φ : ProbabilityMeasure (ℕ → ℂ)) := congrArg ProbabilityMeasure.toMeasure heq
    rw [h1, h2, heqM]
  let K : Set (ProbabilityMeasure (ℕ → ℂ)) := (fun μ : ProbabilityMeasure W ↦ μ.map Φ) '' 𝔑tilde
  have hK : IsCompact K := h𝔑tilde.image hΦ_map_cont
  let toK : 𝔑tilde → K := fun μ ↦ ⟨μ.1.map Φ, ⟨μ.1, μ.2, rfl⟩⟩
  have h_toK_cont : Continuous toK :=
    (hΦ_map_cont.comp continuous_subtype_val).subtype_mk _
  have h_toK_bij : Function.Bijective toK := by
    refine ⟨fun μ₁ μ₂ h ↦ Subtype.ext (hΦ_map_inj (congrArg Subtype.val h)), ?_⟩
    rintro ⟨ν, μ, hμ, rfl⟩
    exact ⟨⟨μ, hμ⟩, rfl⟩
  have hcpt_nt : CompactSpace 𝔑tilde := isCompact_iff_compactSpace.mp h𝔑tilde
  have hcpt_K : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let instLPW := LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure (Ω := W)
  let instLPC := LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure (Ω := ℕ → ℂ)
  let instSubNt : MetricSpace 𝔑tilde :=
    MetricSpace.induced (fun μ : 𝔑tilde ↦ LevyProkhorov.ofMeasure μ.1)
      (fun _ _ h ↦ Subtype.ext (congrArg LevyProkhorov.toMeasure h)) instLPW
  let instSubK : MetricSpace K :=
    MetricSpace.induced (fun ν : K ↦ LevyProkhorov.ofMeasure ν.1)
      (fun _ _ h ↦ Subtype.ext (congrArg LevyProkhorov.toMeasure h)) instLPC
  have htopNt : (instTopologicalSpaceSubtype : TopologicalSpace 𝔑tilde) =
      instSubNt.toUniformSpace.toTopologicalSpace :=
    (LevyProkhorov.probabilityMeasureHomeomorph.isEmbedding.comp
      Topology.IsEmbedding.subtypeVal).eq_induced
  have htopK : (instTopologicalSpaceSubtype : TopologicalSpace K) =
      instSubK.toUniformSpace.toTopologicalSpace :=
    (LevyProkhorov.probabilityMeasureHomeomorph.isEmbedding.comp
      Topology.IsEmbedding.subtypeVal).eq_induced
  have h_toK_cont_m : @Continuous 𝔑tilde K
      instSubNt.toUniformSpace.toTopologicalSpace instSubK.toUniformSpace.toTopologicalSpace
      toK := by
    rw [← htopNt, ← htopK]
    exact h_toK_cont
  have hcpt_nt' : @CompactSpace 𝔑tilde instSubNt.toUniformSpace.toTopologicalSpace := by
    rwa [← htopNt]
  have hcpt_K' : @CompactSpace K instSubK.toUniformSpace.toTopologicalSpace := by
    rwa [← htopK]
  let e : 𝔑tilde ≃ K := Equiv.ofBijective toK h_toK_bij
  have hsymm_cont : @Continuous K 𝔑tilde
      instSubK.toUniformSpace.toTopologicalSpace instSubNt.toUniformSpace.toTopologicalSpace
      e.symm := by
    rw [@continuous_iff_isClosed _ _ instSubK.toUniformSpace.toTopologicalSpace
      instSubNt.toUniformSpace.toTopologicalSpace]
    intro F hF
    have hF_cpt : @IsCompact 𝔑tilde instSubNt.toUniformSpace.toTopologicalSpace F :=
      @IsClosed.isCompact _ instSubNt.toUniformSpace.toTopologicalSpace _ hcpt_nt' hF
    have h_im_cpt : @IsCompact K instSubK.toUniformSpace.toTopologicalSpace (toK '' F) :=
      @IsCompact.image _ _ instSubNt.toUniformSpace.toTopologicalSpace
        instSubK.toUniformSpace.toTopologicalSpace _ _ hF_cpt h_toK_cont_m
    have heq_pre : e.symm ⁻¹' F = toK '' F := by
      ext y
      simp only [mem_preimage, mem_image]
      constructor
      · intro hy
        exact ⟨e.symm y, hy, Equiv.apply_symm_apply e y⟩
      · rintro ⟨x, hx, rfl⟩
        simpa [e] using hx
    rw [heq_pre]
    have ht2_K_sub : T2Space K := Topology.IsEmbedding.subtypeVal.t2Space
    have ht2_subK : @T2Space K instSubK.toUniformSpace.toTopologicalSpace := by
      rwa [← htopK]
    exact @IsCompact.isClosed _ instSubK.toUniformSpace.toTopologicalSpace ht2_subK _ h_im_cpt
  have hsymm_uc : @UniformContinuous K 𝔑tilde
      instSubK.toUniformSpace instSubNt.toUniformSpace e.symm :=
    @CompactSpace.uniformContinuous_of_continuous K 𝔑tilde
      instSubK.toUniformSpace instSubNt.toUniformSpace hcpt_K' e.symm hsymm_cont
  have hsymm_cont_sub : Continuous e.symm := by
    rw [htopK, htopNt]
    exact hsymm_cont
  let mapKernel : BorelKernelMap 𝔑 V W → BorelKernelMap 𝔑 V (ℕ → ℂ) :=
    fun g ↦ ⟨fun η v ↦ Φ (g η v), hΦ_cont.measurable.comp g.measurable_toFun⟩
  have hmap_push : ∀ (g : BorelKernelMap 𝔑 V W) (η : 𝔑),
      pushforwardMap hV h𝔑V (mapKernel g) η = (pushforwardMap hV h𝔑V g η).map Φ := by
    intro g η
    ext A hA
    have hgη : Measurable (g η) := g.measurable_apply η
    let μV := restrictToSubtype hV η.1 (h𝔑V η.1 η.2)
    have hcomp_fn : (fun v : V ↦ Φ (g η v)) = Φ ∘ g η := rfl
    rw [pushforwardMap_def, pushforwardMap_def]
    change ((μV.map (fun v : V ↦ Φ (g η v)) : ProbabilityMeasure (ℕ → ℂ)) : Measure (ℕ → ℂ)) A =
      (((μV.map (g η)).map Φ : ProbabilityMeasure (ℕ → ℂ)) : Measure (ℕ → ℂ)) A
    rw [hcomp_fn, ProbabilityMeasure.map_apply' μV (hΦ_cont.measurable.comp hgη).aemeasurable hA,
      ProbabilityMeasure.map_apply' (μV.map (g η)) hΦ_cont.aemeasurable hA,
      ProbabilityMeasure.map_apply' μV hgη.aemeasurable (hΦ_cont.measurable hA)]
    rfl
  let mapTarget : BorelTargetKernelMap hV h𝔑V 𝔑tilde → BorelTargetKernelMap hV h𝔑V K :=
    fun g ↦ ⟨mapKernel g.1, fun η ↦ by
      rw [hmap_push g.1 η]
      exact ⟨pushforwardMap hV h𝔑V g.1 η, g.2 η, rfl⟩⟩
  let instKW : PseudoMetricSpace (BorelKernelMap 𝔑 V W) := probPseudoMetricSpace hV h𝔑V
  let instKC : PseudoMetricSpace (BorelKernelMap 𝔑 V (ℕ → ℂ)) := probPseudoMetricSpace hV h𝔑V
  let instSubKW : PseudoMetricSpace (BorelTargetKernelMap hV h𝔑V 𝔑tilde) :=
    PseudoMetricSpace.induced Subtype.val instKW
  let instSubKC : PseudoMetricSpace (BorelTargetKernelMap hV h𝔑V K) :=
    PseudoMetricSpace.induced Subtype.val instKC
  have hmapTarget_uc : @UniformContinuous (BorelTargetKernelMap hV h𝔑V 𝔑tilde)
      (BorelTargetKernelMap hV h𝔑V K) instSubKW.toUniformSpace instSubKC.toUniformSpace
      mapTarget := by
    rw [@Metric.uniformContinuous_iff _ _ instSubKW instSubKC]
    intro r hr
    refine ⟨r, hr, fun {g₁ g₂} hg ↦ ?_⟩
    have hle_ky : kyFanDist hV h𝔑V (mapKernel g₁.1) (mapKernel g₂.1) ≤
        kyFanDist hV h𝔑V g₁.1 g₂.1 := by
      refine le_csInf (kyFanDist_set_nonempty hV h𝔑V g₁.1 g₂.1) fun ε hε ↦ ?_
      refine csInf_le (kyFanDist_set_bddBelow hV h𝔑V (mapKernel g₁.1) (mapKernel g₂.1))
        ⟨hε.1, ?_⟩
      refine le_trans ?_ hε.2
      rw [probSupTail_def, probSupTail_def]
      by_cases hne : Nonempty 𝔑
      · refine ciSup_mono (probSupTail_bddAbove hV h𝔑V g₁.1 g₂.1 ε) fun η ↦ ?_
        have hsub : {v : V | ε < dist (mapKernel g₁.1 η v) (mapKernel g₂.1 η v)} ⊆
            {v : V | ε < dist (g₁.1 η v) (g₂.1 η v)} := by
          intro v hv
          simp only [mem_ofPred_eq, mapKernel] at hv ⊢
          have hlip1 : dist (Φ (g₁.1 η v)) (Φ (g₂.1 η v)) ≤ dist (g₁.1 η v) (g₂.1 η v) := by
            simpa [NNReal.coe_one, one_mul] using hlip_Φ.dist_le_mul (g₁.1 η v) (g₂.1 η v)
          exact hv.trans_le hlip1
        exact measureReal_mono hsub (measure_ne_top _ _)
      · simp [not_nonempty_iff.mp hne]
    exact hle_ky.trans_lt hg
  let instBMW : MetricSpace (BorelMeasureMap 𝔑 W) := borelMeasureMapMetricSpace
  let instBMC : MetricSpace (BorelMeasureMap 𝔑 (ℕ → ℂ)) := borelMeasureMapMetricSpace
  let instSubBMW : PseudoMetricSpace (BorelTargetMeasureMap 𝔑 𝔑tilde) :=
    PseudoMetricSpace.induced Subtype.val instBMW.toPseudoMetricSpace
  let instSubBMC : PseudoMetricSpace (BorelTargetMeasureMap 𝔑 K) :=
    PseudoMetricSpace.induced Subtype.val instBMC.toPseudoMetricSpace
  let _ : MetricSpace K :=
    { instSubK with
      toUniformSpace :=
        { instSubK.toUniformSpace with
          toTopologicalSpace := instTopologicalSpaceSubtype
          nhds_eq_comap_uniformity := fun x ↦ by
            rw [htopK]
            exact instSubK.toUniformSpace.nhds_eq_comap_uniformity x } }
  have hsc_K : SecondCountableTopology K := inferInstance
  have hops_K : OpensMeasurableSpace K :=
    ⟨MeasurableSpace.generateFrom_le fun O hO ↦ by
      obtain ⟨V_open, hV_open, hO_eq⟩ := isOpen_induced_iff.mp hO
      let g : ProbabilityMeasure (ℕ → ℂ) → (((ℕ → ℂ) →ᵇ ℝ≥0) → ℝ≥0) :=
        fun P f ↦ P.toFiniteMeasure.testAgainstNN f
      have htop_eq : (ProbabilityMeasure.instTopologicalSpace :
          TopologicalSpace (ProbabilityMeasure (ℕ → ℂ))) =
          TopologicalSpace.induced g Pi.topologicalSpace :=
        induced_compose.trans induced_compose
      have hV' : @IsOpen (ProbabilityMeasure (ℕ → ℂ))
          (TopologicalSpace.induced g Pi.topologicalSpace) V_open := htop_eq ▸ hV_open
      obtain ⟨W_pi, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hV'
      have hchoice : ∀ x : V_open, ∃ (I : Finset ((ℕ → ℂ) →ᵇ ℝ≥0))
          (U : ((ℕ → ℂ) →ᵇ ℝ≥0) → Set ℝ≥0),
          (∀ f ∈ I, IsOpen (U f)) ∧ g x.1 ∈ Set.pi (↑I) U ∧ Set.pi (↑I) U ⊆ W_pi := by
        intro x
        have hx : W_pi ∈ nhds (g x.1) := hW_open.mem_nhds (hW_eq ▸ x.2)
        rw [nhds_pi, Filter.mem_pi'] at hx
        obtain ⟨I, U, hU_nhds, hIU⟩ := hx
        refine ⟨I, fun f ↦ interior (U f), fun f _ ↦ isOpen_interior, ?_, ?_⟩
        · intro f _
          exact mem_interior_iff_mem_nhds.mpr (hU_nhds f)
        · exact (Set.pi_mono fun f _ ↦ interior_subset).trans hIU
      choose I U hU_open hx_mem hIU_sub using hchoice
      let B : V_open → Set (ProbabilityMeasure (ℕ → ℂ)) :=
        fun x ↦ g ⁻¹' Set.pi (↑(I x)) (U x)
      have hB_open : ∀ x : V_open, IsOpen (B x) := by
        intro x
        rw [htop_eq]
        exact isOpen_induced (isOpen_set_pi (I x).finite_toSet (hU_open x))
      have hB_meas : ∀ x : V_open, MeasurableSet (B x) := by
        intro x
        have heqB : B x = ⋂ f ∈ I x, {Q : ProbabilityMeasure (ℕ → ℂ) | g Q f ∈ U x f} := by
          ext Q; simp [B]
        rw [heqB]
        refine Finset.measurableSet_biInter (I x) fun f hf ↦ ?_
        have hg_meas : Measurable (fun Q : ProbabilityMeasure (ℕ → ℂ) ↦ g Q f) :=
          ((Measure.measurable_lintegral
            (ENNReal.continuous_coe.comp f.continuous).measurable).comp
              measurable_subtype_coe).ennreal_toNNReal
        exact hg_meas (hU_open x f hf).measurableSet
      have hV_eq : V_open = ⋃ x : V_open, B x := by
        ext Q
        simp only [mem_iUnion]
        constructor
        · intro hQ
          exact ⟨⟨Q, hQ⟩, hx_mem ⟨Q, hQ⟩⟩
        · rintro ⟨x, hxQ⟩
          rw [← hW_eq]
          exact hIU_sub x hxQ
      have hO_union : O = ⋃ x : V_open, Subtype.val ⁻¹' B x := by
        rw [← hO_eq, ← preimage_iUnion]
        exact congrArg (Subtype.val ⁻¹' ·) hV_eq
      obtain ⟨T, hT_cnt, hT_eq⟩ :=
        @TopologicalSpace.isOpen_iUnion_countable K instTopologicalSpaceSubtype
          hsc_K V_open (fun x ↦ Subtype.val ⁻¹' B x)
          (fun x ↦ isOpen_induced (hB_open x))
      rw [hO_union, ← hT_eq]
      exact MeasurableSet.biUnion hT_cnt fun x _ ↦ measurable_subtype_coe (hB_meas x)⟩
  have hmeas_symm_val : Measurable (fun ν : K ↦ (e.symm ν).1) := by
    have : OpensMeasurableSpace K := hops_K
    have hcont : Continuous (fun ν : K ↦ (e.symm ν).1) :=
      continuous_subtype_val.comp hsymm_cont_sub
    refine Measurable.subtype_mk ?_
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    induction A, hA using MeasurableSpace.induction_on_inter with
    | h_eq =>
      exact (BorelSpace.measurable_eq (α := W)).trans
        (TopologicalSpace.isTopologicalBasis_opens (α := W)).borel_eq_generateFrom
    | h_inter => exact isPiSystem_isOpen
    | empty => simp
    | basic U hU =>
      refine measurable_of_Ioi fun c ↦ ?_
      refine (hcont.isOpen_preimage {P : ProbabilityMeasure W | c < P.toMeasure U}
        ?_).measurableSet
      rw [isOpen_iff_mem_nhds]
      intro P hP
      have hP' : c < P.toMeasure U := hP
      have hpos : 0 < P.toMeasure U - c := tsub_pos_of_lt hP'
      filter_upwards [ProbabilityMeasure.toMeasure_add_pos_gt_mem_nhds P hU hpos] with Q hQ
      change P.toMeasure U < Q.toMeasure U + (P.toMeasure U - c) at hQ
      have h1 : P.toMeasure U + c < Q.toMeasure U + P.toMeasure U := by
        calc
          P.toMeasure U + c < (Q.toMeasure U + (P.toMeasure U - c)) + c :=
            ENNReal.add_lt_add_right (ne_top_of_lt hP') hQ
          _ = Q.toMeasure U + ((P.toMeasure U - c) + c) := add_assoc _ _ _
          _ = Q.toMeasure U + P.toMeasure U := by rw [tsub_add_cancel_of_le hP'.le]
      exact (ENNReal.add_lt_add_iff_right (measure_ne_top _ _)).mp (by simpa [add_comm c] using h1)
    | compl A hA ih =>
      have heq : (fun ν : K ↦ (e.symm ν).1.toMeasure Aᶜ) =
          fun ν : K ↦ 1 - (e.symm ν).1.toMeasure A := by
        ext ν
        exact prob_compl_eq_one_sub hA
      change Measurable fun ν : K ↦ (e.symm ν).1.toMeasure Aᶜ
      rw [heq]
      exact measurable_const.sub ih
    | iUnion g hdisj hg ih =>
      have heq : (fun ν : K ↦ (e.symm ν).1.toMeasure (⋃ i, g i)) =
          fun ν : K ↦ ∑' i, (e.symm ν).1.toMeasure (g i) := by
        ext ν
        exact measure_iUnion hdisj hg
      change Measurable fun ν : K ↦ (e.symm ν).1.toMeasure (⋃ i, g i)
      rw [heq]
      exact Measurable.tsum ih
  let postSymm : BorelTargetMeasureMap 𝔑 K → BorelTargetMeasureMap 𝔑 𝔑tilde :=
    fun h ↦
      ⟨⟨fun η ↦ (e.symm ⟨h.1 η, h.2 η⟩).1,
        hmeas_symm_val.comp (h.1.measurable.subtype_mk)⟩,
       fun η ↦ (e.symm ⟨h.1 η, h.2 η⟩).2⟩
  have hpost_uc : @UniformContinuous (BorelTargetMeasureMap 𝔑 K)
      (BorelTargetMeasureMap 𝔑 𝔑tilde) instSubBMC.toUniformSpace instSubBMW.toUniformSpace
      postSymm := by
    rw [@Metric.uniformContinuous_iff _ _ instSubBMC instSubBMW]
    intro r hr
    let r2 : ℝ := r / 2
    have hr2_pos : 0 < r2 := half_pos hr
    obtain ⟨δ, hδ, hstep⟩ :=
      (@Metric.uniformContinuous_iff _ _ instSubK.toPseudoMetricSpace
        instSubNt.toPseudoMetricSpace).mp hsymm_uc r2 hr2_pos
    refine ⟨δ, hδ, fun {h₁ h₂} hh ↦ ?_⟩
    have hcheb : chebyshevLPDist (postSymm h₁).1 (postSymm h₂).1 ≤ r2 := by
      refine chebyshevLPDist_le_of_forall _ _ hr2_pos.le fun η ↦ ?_
      have hη_lt : @dist K instSubK.toDist ⟨h₁.1 η, h₁.2 η⟩ ⟨h₂.1 η, h₂.2 η⟩ < δ :=
        (chebyshevLPDist_apply_le h₁.1 h₂.1 η).trans_lt hh
      exact (hstep hη_lt).le
    exact hcheb.trans_lt (half_lt_self hr)
  have hcomp_eq :
      (fun g : BorelTargetKernelMap hV h𝔑V 𝔑tilde ↦
        (⟨pushforwardBorelMap hV h𝔑V g.1, g.2⟩ : BorelTargetMeasureMap 𝔑 𝔑tilde)) =
      postSymm ∘
        (fun g' : BorelTargetKernelMap hV h𝔑V K ↦
          (⟨pushforwardBorelMap hV h𝔑V g'.1, g'.2⟩ : BorelTargetMeasureMap 𝔑 K)) ∘
        mapTarget := by
    ext1 g
    ext1
    ext1
    funext η
    have harg : (⟨pushforwardBorelMap hV h𝔑V (mapTarget g).1 η,
          (mapTarget g).2 η⟩ : K) =
        e ⟨pushforwardMap hV h𝔑V g.1 η, g.2 η⟩ := by
      apply Subtype.ext
      exact hmap_push g.1 η
    change pushforwardMap hV h𝔑V g.1 η =
      (e.symm ⟨pushforwardBorelMap hV h𝔑V (mapTarget g).1 η, (mapTarget g).2 η⟩).1
    rw [harg, e.symm_apply_apply]
  rw [hcomp_eq]
  exact @UniformContinuous.comp _ _ _ instSubKW.toUniformSpace instSubBMC.toUniformSpace
    instSubBMW.toUniformSpace _ _ hpost_uc
    (@UniformContinuous.comp _ _ _ instSubKW.toUniformSpace instSubKC.toUniformSpace
      instSubBMC.toUniformSpace _ _ (thm2_3_uniformContinuous hV h𝔑V hK) hmapTarget_uc)

end Papers.arxiv_2512_24441
