module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. L. Kozlov, A. G. Leiderman, "On two
   methods of constructing compactifications of topological groups", arXiv:2507.10353,
   https://arxiv.org/abs/2507.10353v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.RoelckeUniformity
public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.Compactification.Equivariant
public import PaperLib.Topology.Compactification.Poset
public import PaperLib.Topology.Hyperspace.ClosedRelations
public import Papers.arxiv_2507_10353.ClosedRelationCompactifications
public import Papers.arxiv_2507_10353.CompactificationClasses
public import Papers.arxiv_2507_10353.Defs
public import Papers.arxiv_2507_10353.EllisCompactifications
public import Papers.arxiv_2507_10353.SemigroupCompactifications

/-!
# Comparison of Graph and Ellis Compactifications and Canonical Examples

Formalization of Section 5.5 (`\label{propBcomp}` and Example 5.9) of K. L. Kozlov and
A. G. Leiderman, *"On two methods of constructing compactifications of topological groups"*
(`arXiv:2507.10353v2`), under standard Lean axioms: comparison inequalities between the graph map
$\mathfrak{G}$ and the Ellis map $\mathfrak{E}$, and complete verification of
$\mathfrak{G}(bG) = \mathfrak{E}(bG) = bG$ for the Alexandroff one-point compactification
$\alpha G$ of a locally compact noncompact Hausdorff group and the ordered two-point
compactification $b\mathbb{Z}$ of $\mathbb{Z}$.

## Main declarations

- `roelcke_le_graphPosetMap_and_ellisPosetMap`, `maximalG_graphPosetMap_and_ellisPosetMap`,
  `maximalG_graphPosetMap_and_ellisPosetMap_of_isSINGroup`,
  `graphPosetMap_eq_ellisPosetMap_of_roelcke_mem_ellis`,
  `ellisPosetMap_le_graphPosetMap_of_isGStar_and_isEllis`: order relations between $b_r G$,
  $\beta_G G$, $\mathfrak{G}(bG)$, and $\mathfrak{E}(bG)$ (`\label{propBcomp}` (a)--(d)).
- `onePointInftyRel`, `onePoint_graphPosetMap_and_ellisPosetMap`: explicit characterization of
  $\mathfrak{G}(\alpha G)$ and equality $\alpha G = \mathfrak{G}(\alpha G) = \mathfrak{E}(\alpha G)$
  for locally compact noncompact Hausdorff groups (Example 5.9 (1)).
- `isGraphUniformSubspace_twoPointIntCompactification`,
  `twoPointInt_graphPosetMap_and_ellisPosetMap`: Condition `(F)` and equality
  $\mathfrak{E}(b\mathbb{Z}) = \mathfrak{G}(b\mathbb{Z}) = b\mathbb{Z}$ for the ordered two-point
  compactification of $\mathbb{Z}$ (Example 5.9 (2)).

## Source correspondence

- `versionArchivKozLiedII.tex` (`arXiv:2507.10353v2`), §5.5:
  Corollary `\label{propBcomp}` and Example 5.9 (1)--(2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_10353
open Filter Function Set Topology
open scoped Uniformity SetRel
open TopologicalSpace (Compacts HausdorffCompactification CompactificationClass
  RoelckeCompactification MaximalGCompactification)
universe u

section ComparisonWithEllis
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T0Space G]

/-- Comparison chains when $b_r G \le bG$: $b_r G = \mathfrak{G}(bG) \le bG \le \mathfrak{E}(bG)$
and $b_r G = \mathfrak{G}(bG) \le \mathfrak{E}(b_r G) \le \mathfrak{E}(bG)$. -/
theorem roelcke_le_graphPosetMap_and_ellisPosetMap {bG : GCompactificationPoset G}
    (h : CompactificationClass.mk (RoelckeCompactification.hausdorffCompactification G) ≤
      (bG : CompactificationClass G)) :
    CompactificationClass.mk (RoelckeCompactification.hausdorffCompactification G) =
        (graphPosetMap bG : CompactificationClass G) ∧
      (graphPosetMap bG : CompactificationClass G) ≤ (bG : CompactificationClass G) ∧
      (bG : CompactificationClass G) ≤ (ellisPosetMap bG : CompactificationClass G) ∧
      (graphPosetMap bG : CompactificationClass G) ≤
        (ellisPosetMap (roelckeCompactificationGPoset G) : CompactificationClass G) ∧
      (ellisPosetMap (roelckeCompactificationGPoset G) : CompactificationClass G) ≤
        (ellisPosetMap bG : CompactificationClass G) := by
  have hGeq := graphPosetMap_eq_roelcke_of_roelcke_le h
  refine ⟨hGeq.symm, hGeq.trans_le h, le_ellisPosetMap bG, ?_,
    ellisPosetMap_mono (by rwa [GCompactificationPoset.le_iff, coe_roelckeCompactificationGPoset])⟩
  rw [hGeq, ← coe_roelckeCompactificationGPoset]; exact le_ellisPosetMap _
/-- Comparison on $\beta_G G$: $b_r G = \mathfrak{G}(\beta_G G) \le \beta_G G =
\mathfrak{E}(\beta_G G)$. -/
theorem maximalG_graphPosetMap_and_ellisPosetMap :
    CompactificationClass.mk (RoelckeCompactification.hausdorffCompactification G) =
        (graphPosetMap (⊤ : GCompactificationPoset G) : CompactificationClass G) ∧
      (graphPosetMap (⊤ : GCompactificationPoset G) : CompactificationClass G) ≤
        ((⊤ : GCompactificationPoset G) : CompactificationClass G) ∧
      ((⊤ : GCompactificationPoset G) : CompactificationClass G) =
        (ellisPosetMap (⊤ : GCompactificationPoset G) : CompactificationClass G) := by
  obtain ⟨h1, h2, -⟩ := roelcke_le_graphPosetMap_and_ellisPosetMap
    (bG := (⊤ : GCompactificationPoset G))
    (coe_roelckeCompactificationGPoset (G := G) ▸ (le_top : roelckeCompactificationGPoset G ≤ ⊤))
  exact ⟨h1, h2, by rw [ellisPosetMap_top, EllisCompactificationPoset.coe_top G,
    GCompactificationPoset.coe_top G]⟩
/-- When $G$ is SIN, $b_r G = \mathfrak{G}(\beta_G G) = \beta_G G = \mathfrak{E}(\beta_G G)$. -/
theorem maximalG_graphPosetMap_and_ellisPosetMap_of_isSINGroup [TopologicalGroup.IsSINGroup G] :
    CompactificationClass.mk (RoelckeCompactification.hausdorffCompactification G) =
        (graphPosetMap (⊤ : GCompactificationPoset G) : CompactificationClass G) ∧
      (graphPosetMap (⊤ : GCompactificationPoset G) : CompactificationClass G) =
        ((⊤ : GCompactificationPoset G) : CompactificationClass G) ∧
      ((⊤ : GCompactificationPoset G) : CompactificationClass G) =
        (ellisPosetMap (⊤ : GCompactificationPoset G) : CompactificationClass G) := by
  obtain ⟨h1, _, h3⟩ := maximalG_graphPosetMap_and_ellisPosetMap (G := G)
  exact ⟨h1, h1.symm.trans (by rw [GCompactificationPoset.coe_top G,
    CompactificationClass.mk_eq_mk_iff]; exact ⟨(maximalGCompactificationEquivRoelcke G).symm⟩), h3⟩
/-- If $b_r G \in \mathbb{E}(G)$, then $\mathfrak{G}(b_r G) = \mathfrak{E}(b_r G) = b_r G$. -/
theorem graphPosetMap_eq_ellisPosetMap_of_roelcke_mem_ellis
    (hE : IsEllisCompactificationClass
      (CompactificationClass.mk (RoelckeCompactification.hausdorffCompactification G))) :
    (graphPosetMap (roelckeCompactificationGPoset G) : CompactificationClass G) =
        (ellisPosetMap (roelckeCompactificationGPoset G) : CompactificationClass G) ∧
      (ellisPosetMap (roelckeCompactificationGPoset G) : CompactificationClass G) =
        CompactificationClass.mk (RoelckeCompactification.hausdorffCompactification G) := by
  have hellis : (ellisPosetMap (roelckeCompactificationGPoset G) : CompactificationClass G) =
      CompactificationClass.mk (RoelckeCompactification.hausdorffCompactification G) := by
    rw [← coe_roelckeCompactificationGPoset]
    exact (isEllisCompactificationClass_iff_ellisPosetMap_eq _).mp
      (by rwa [coe_roelckeCompactificationGPoset])
  exact ⟨graphPosetMap_roelckeCompactification.trans hellis.symm, hellis⟩
/-- If $bG \in \mathbb{G}^*(G) \cap \mathbb{E}(G)$, then
$bG = \mathfrak{E}(bG) \le \mathfrak{G}(bG) \le b_r G$. -/
theorem ellisPosetMap_le_graphPosetMap_of_isGStar_and_isEllis {bG : GCompactificationPoset G}
    (hS : IsGStarCompactificationClass (bG : CompactificationClass G))
    (hE : IsEllisCompactificationClass (bG : CompactificationClass G)) :
    (bG : CompactificationClass G) = (ellisPosetMap bG : CompactificationClass G) ∧
      (ellisPosetMap bG : CompactificationClass G) ≤
        (graphPosetMap bG : CompactificationClass G) ∧
      (graphPosetMap bG : CompactificationClass G) ≤
        CompactificationClass.mk (RoelckeCompactification.hausdorffCompactification G) := by
  have hellis := ((isEllisCompactificationClass_iff_ellisPosetMap_eq bG).mp hE).symm
  let bBi : GBiCompactificationPoset G := ⟨(bG : CompactificationClass G),
    IsGStarCompactificationClass.isGBiCompactificationClass hS⟩
  refine ⟨hellis, ?_, graphPosetMap_le_roelcke bG⟩
  rw [← hellis]
  have hbi_eq : bBi.toGCompactificationPoset = bG :=
    GCompactificationPoset.ext (GBiCompactificationPoset.coe_toGCompactificationPoset bBi)
  have hle := le_graphPosetMap_of_isGBiCompactification bBi
  rwa [← GBiCompactificationPoset.coe_toGCompactificationPoset bBi, hbi_eq] at hle
end ComparisonWithEllis

section AlexandroffGroupExample

/-- Infinity cross relation $((\alpha G) \times \{\infty\}) \cup (\{\infty\} \times (\alpha G))$. -/
def onePointInftyRel (G : Type u) [TopologicalSpace G] : Compacts (OnePoint G × OnePoint G) :=
  (⊤ ×ˢ ({OnePoint.infty} : Compacts (OnePoint G))) ⊔
    (({OnePoint.infty} : Compacts (OnePoint G)) ×ˢ ⊤)
theorem onePointInftyRel_def (G : Type u) [TopologicalSpace G] : onePointInftyRel G =
    (⊤ ×ˢ ({OnePoint.infty} : Compacts (OnePoint G))) ⊔
      (({OnePoint.infty} : Compacts (OnePoint G)) ×ˢ ⊤) := by rfl
@[simp, grind =] theorem mem_onePointInftyRel_iff {G : Type u} [TopologicalSpace G]
    {p : OnePoint G × OnePoint G} :
    p ∈ onePointInftyRel G ↔ p.2 = OnePoint.infty ∨ p.1 = OnePoint.infty := by
  rw [onePointInftyRel_def, ← SetLike.mem_coe, Compacts.coe_sup, mem_union, Compacts.coe_prod,
    Compacts.coe_prod]; rcases p with ⟨a, b⟩; simp

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [WeaklyLocallyCompactSpace G] [T2Space G] [NoncompactSpace G]

private lemma tendsto_graphRel_cocompact_onePoint :
    Tendsto (fun g : G ↦ (isSIMCompactification_onePoint.isGCompactification.graphRel g :
      Compacts (OnePoint G × OnePoint G))) (cocompact G) (𝓝 (onePointInftyRel G)) := by
  let hOne := isSIMCompactification_onePoint (G := G).isGCompactification
  let gr : G → Compacts (OnePoint G × OnePoint G) := fun g ↦ hOne.graphRel g
  change Tendsto gr (cocompact G) (𝓝 (onePointInftyRel G))
  have hact_eq : ∀ g : G, (hOne.action g : OnePoint G → OnePoint G) =
      (Homeomorph.mulLeft g).onePointCongr := fun g ↦
    Continuous.ext_on (HausdorffCompactification.onePoint G).denseRange_emb
      (hOne.continuous_action g) (Homeomorph.mulLeft g).onePointCongr.continuous
      fun _ ⟨k, hk⟩ ↦ hk ▸ hOne.action_emb g k
  have hact_infty : ∀ g : G, (hOne.action g : OnePoint G → OnePoint G) OnePoint.infty =
      OnePoint.infty := fun g ↦ by rw [hact_eq g]; rfl
  have hact_coe : ∀ g x : G, (hOne.action g : OnePoint G → OnePoint G) (x : OnePoint G) =
      ((g * x : G) : OnePoint G) := hOne.action_emb
  have hmem_gr : ∀ (g : G) (p : OnePoint G × OnePoint G),
      p ∈ (gr g : Set (OnePoint G × OnePoint G)) ↔
        p.2 = (hOne.action g : OnePoint G → OnePoint G) p.1 := fun _ _ ↦ hOne.mem_graphRel_iff
  refine (Compacts.isTopologicalBasis_vietorisSplitBasis
    (X := OnePoint G × OnePoint G)).nhds_hasBasis.tendsto_right_iff.mpr ?_
  rintro B ⟨⟨k, U₀, U, hU₀_open, hU_open, rfl⟩, hmem⟩
  rcases Compacts.mem_vietorisBasicOpen_iff.mp hmem with ⟨hsub₀, hhit⟩
  simp only [Compacts.mem_vietorisBasicOpen_iff, Filter.eventually_and, Filter.eventually_all]
  refine ⟨?_, fun i ↦ ?_⟩
  · have hf : Topology.IsInducing
        (Prod.map (OnePoint.some : G → OnePoint G) (OnePoint.some : G → OnePoint G)) :=
      OnePoint.isOpenEmbedding_coe.isInducing.prodMap OnePoint.isOpenEmbedding_coe.isInducing
    have hP := hf.isCompact_preimage' hU₀_open.isClosed_compl.isCompact fun ⟨a, b⟩ hab ↦ by
      have hnot : (a, b) ∉ onePointInftyRel G := fun h ↦ hab (hsub₀ h)
      rw [mem_onePointInftyRel_iff, not_or] at hnot; dsimp only at hnot
      exact OnePoint.rec (fun h ↦ False.elim (h rfl)) (fun x _ ↦
        OnePoint.rec (fun h ↦ False.elim (h rfl)) (fun y _ ↦ ⟨(x, y), rfl⟩) b hnot.1) a hnot.2
    filter_upwards [(hP.image (continuous_snd.mul continuous_fst.inv)).compl_mem_cocompact]
      with g hg ⟨a, b⟩ hab
    rw [hmem_gr] at hab; dsimp only at hab; subst hab
    exact OnePoint.rec (by rw [hact_infty]; exact hsub₀ (mem_onePointInftyRel_iff.mpr (Or.inl rfl)))
      (fun x ↦ by
        rw [hact_coe]; by_contra hnot; exact hg ⟨(x, g * x), hnot, mul_inv_cancel_right g x⟩) a
  · rcases hhit i with ⟨⟨a, b⟩, habK, habU⟩
    rcases mem_onePointInftyRel_iff.mp habK with hb | ha
    · subst hb; refine OnePoint.rec (fun hU_inf ↦ Filter.Eventually.of_forall fun g ↦
          ⟨(OnePoint.infty, OnePoint.infty), by rw [hmem_gr, hact_infty], hU_inf⟩)
        (fun x hxU ↦ ?_) a habU
      have hL := ((OnePoint.isOpen_iff_of_mem hxU).mp
        ((hU_open i).preimage (continuous_const.prodMk continuous_id))).2
      filter_upwards [(hL.image (continuous_mul_const x⁻¹)).compl_mem_cocompact] with g hg
      exact ⟨((x : OnePoint G), ((g * x : G) : OnePoint G)), by rw [hmem_gr, hact_coe],
        by by_contra hnot; exact hg ⟨g * x, hnot, mul_inv_cancel_right g x⟩⟩
    · subst ha; refine OnePoint.rec (fun hU_inf ↦ Filter.Eventually.of_forall fun g ↦
          ⟨(OnePoint.infty, OnePoint.infty), by rw [hmem_gr, hact_infty], hU_inf⟩)
        (fun y hyU ↦ ?_) b habU
      have hM := ((OnePoint.isOpen_iff_of_mem hyU).mp
        ((hU_open i).preimage (continuous_id.prodMk continuous_const))).2
      filter_upwards [(hM.image (show Continuous (fun k : G ↦ y * k⁻¹) from
        continuous_const.mul continuous_inv)).compl_mem_cocompact] with g hg
      exact ⟨(((g⁻¹ * y : G) : OnePoint G), (y : OnePoint G)),
        by rw [hmem_gr, hact_coe, mul_inv_cancel_left],
        by by_contra hnot; exact hg ⟨g⁻¹ * y, hnot, by simp⟩⟩

/-- Explicit description $\mathrm{cl}(\imath^{\alpha G}_\Gamma(G)) = \imath^{\alpha G}_\Gamma(G)
\cup \{(\alpha G \times \{\infty\}) \cup (\{\infty\} \times \alpha G)\}$ and coincidence
$\alpha G = \mathfrak{G}(\alpha G) = \mathfrak{E}(\alpha G)$. -/
theorem onePoint_graphPosetMap_and_ellisPosetMap :
    let αG := HausdorffCompactification.onePoint G; let hSIM := isSIMCompactification_onePoint
    let bα := GCompactificationPoset.mk αG hSIM.isGCompactification
    IsSIMCompactification αG ∧
      (hSIM.isGCompactification.graphEnvelopeSet : Set (Compacts (OnePoint G × OnePoint G))) =
        Set.range hSIM.isGCompactification.graphRel ∪ {onePointInftyRel G} ∧
      CompactificationClass.mk αG = (graphPosetMap bα : CompactificationClass G) ∧
      (graphPosetMap bα : CompactificationClass G) =
        (ellisPosetMap bα : CompactificationClass G) := by
  intro αG hSIM bα; let hOne := hSIM.isGCompactification
  have hne : (cocompact G).NeBot := Filter.cocompact_neBot_iff.mpr inferInstance
  have hinf_mem : (onePointInftyRel G : Compacts (αG × αG)) ∈ hOne.graphEnvelopeSet :=
    mem_closure_of_tendsto tendsto_graphRel_cocompact_onePoint
      (Filter.Eventually.of_forall fun g ↦ ⟨g, rfl⟩)
  let ψ : OnePoint G → graphEnvelope αG hOne :=
    OnePoint.rec ⟨onePointInftyRel G, hinf_mem⟩ fun g ↦ (graphEnvelope αG hOne).emb g
  have hψ_cont : Continuous ψ := (OnePoint.continuous_iff _).mpr <|
    Filter.coclosedCompact_eq_cocompact (X := G) ▸
      ⟨Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr tendsto_graphRel_cocompact_onePoint,
        (graphEnvelope αG hOne).continuous_emb⟩
  let φHom : αG.Hom (graphEnvelope αG hOne) := ⟨⟨ψ, hψ_cont⟩, fun _ ↦ rfl⟩
  have heqG : CompactificationClass.mk αG = (graphPosetMap bα : CompactificationClass G) := by
    rw [graphPosetMap_mk, GStarCompactificationPoset.coe_mk]
    exact le_antisymm (CompactificationClass.mk_mono (le_graphEnvelope_of_isGBiCompactification
      hSIM.isSMStarCompactification.isGStarCompactification.isGBiCompactification))
      (CompactificationClass.mk_mono ⟨φHom⟩)
  have hset : (hOne.graphEnvelopeSet : Set (Compacts (OnePoint G × OnePoint G))) =
      Set.range hOne.graphRel ∪ {onePointInftyRel G} := by
    ext R; refine ⟨fun hR ↦ ?_, fun h ↦ h.elim (fun ⟨g, hg⟩ ↦ hg ▸ subset_closure ⟨g, rfl⟩)
      fun h ↦ h.symm ▸ hinf_mem⟩
    rcases φHom.surjective ⟨R, hR⟩ with ⟨z, hz⟩
    exact OnePoint.rec (fun hz ↦ Or.inr (mem_singleton_iff.mpr (congrArg Subtype.val hz).symm))
      (fun g hz ↦ Or.inl ⟨g, congrArg Subtype.val hz⟩) z hz
  have hEOne : IsEllisCompactification αG :=
    hSIM.isSMStarCompactification.isSMCompactification.isEllisCompactification
  have heqE : (ellisPosetMap bα : CompactificationClass G) = CompactificationClass.mk αG :=
    ((isEllisCompactificationClass_iff_ellisPosetMap_eq bα).mp
      (by rw [GCompactificationPoset.coe_mk, isEllisCompactificationClass_mk]; exact hEOne)).trans
      (GCompactificationPoset.coe_mk αG hOne)
  exact ⟨hSIM, hset, heqG, heqG.symm.trans heqE.symm⟩

end AlexandroffGroupExample

section TwoPointIntExample

/-- Local order topology on `WithBot (WithTop ℤ)`. -/
local instance instTopologicalSpaceTwoPointInt : TopologicalSpace (WithBot (WithTop ℤ)) :=
  Preorder.topology (WithBot (WithTop ℤ))
/-- Local `OrderTopology` witness on `WithBot (WithTop ℤ)`. -/
local instance instOrderTopologyTwoPointInt : OrderTopology (WithBot (WithTop ℤ)) := ⟨rfl⟩
/-- Local `CompactSpace` witness on `WithBot (WithTop ℤ)`. -/
local instance instCompactSpaceTwoPointInt : CompactSpace (WithBot (WithTop ℤ)) :=
  compactSpace_of_completeLinearOrder
private abbrev zCoe (k : ℤ) : WithBot (WithTop ℤ) := WithBot.some (WithTop.some k)
private lemma zCoe_lt_zCoe {a b : ℤ} : zCoe a < zCoe b ↔ a < b :=
  WithBot.coe_lt_coe.trans WithTop.coe_lt_coe

/-- The subspace uniformity on $\mathbb{Z}$ induced by $b\mathbb{Z}$ satisfies Condition `(F)`. -/
theorem isGraphUniformSubspace_twoPointIntCompactification :
    IsGraphUniformSubspace twoPointIntCompactification := by
  let emb : Multiplicative ℤ → WithBot (WithTop ℤ) := twoPointIntCompactification.emb
  have hemb_eq : ∀ g : Multiplicative ℤ, emb g = zCoe (Multiplicative.toAdd g) := fun _ ↦ rfl
  rw [isGraphUniformSubspace_iff]; intro u hu
  let uC : UniformSpace (WithBot (WithTop ℤ)) := uniformSpaceOfCompactR1
  let uZ : UniformSpace (Multiplicative ℤ) := UniformSpace.comap emb uC
  rcases Filter.mem_comap.mp (hu : u ∈ 𝓤[uZ]) with ⟨U, hU, hpreU⟩
  obtain ⟨U₁, hU₁, _, _, hU₁U₁⟩ := @comp_open_symm_mem_uniformity_sets (WithBot (WithTop ℤ)) uC U hU
  rcases nhds_bot_basis.mem_iff.mp (@SetRel.ball_mem_nhds (WithBot (WithTop ℤ)) uC ⊥ U₁ hU₁) with
    ⟨aB, haB, hsubB⟩
  rcases nhds_top_basis.mem_iff.mp (@SetRel.ball_mem_nhds (WithBot (WithTop ℤ)) uC ⊤ U₁ hU₁) with
    ⟨aT, haT, hsubT⟩
  obtain ⟨nB, hnB_mem⟩ : ∃ nB : ℤ, ∀ k ≤ -nB, zCoe k ∈ SetRel.ball U₁ ⊥ :=
    WithBot.recBotCoe (fun h _ ↦ absurd h (lt_irrefl ⊥))
      (WithTop.recTopCoe (fun _ hsubB ↦ ⟨1, fun k _ ↦
          hsubB (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top k))⟩)
        fun b _ hsubB ↦ ⟨1 - b, fun k hk ↦ hsubB (zCoe_lt_zCoe.mpr (by omega))⟩) aB haB hsubB
  obtain ⟨nT, hnT_mem⟩ : ∃ nT : ℤ, ∀ k ≥ nT, zCoe k ∈ SetRel.ball U₁ ⊤ :=
    WithBot.recBotCoe (fun _ hsubT ↦ ⟨1, fun _ _ ↦ hsubT (WithBot.bot_lt_coe _)⟩)
      (WithTop.recTopCoe (fun h _ ↦ absurd h (lt_irrefl ⊤))
        fun t _ hsubT ↦ ⟨t + 1, fun _ hk ↦ hsubT (zCoe_lt_zCoe.mpr (by omega))⟩) aT haT hsubT
  let n : ℤ := max 1 (max nB nT); have hn1 : 1 ≤ n := le_max_left _ _
  have hnB : nB ≤ n := (le_max_left nB nT).trans (le_max_right 1 _)
  have hnT : nT ≤ n := (le_max_right nB nT).trans (le_max_right 1 _)
  have hmem_bot : ∀ k ≤ -n, zCoe k ∈ SetRel.ball U₁ ⊥ := fun k hk ↦
    hnB_mem k (hk.trans (neg_le_neg hnB))
  have hmem_top : ∀ k ≥ n, zCoe k ∈ SetRel.ball U₁ ⊤ := fun k hk ↦
    hnT_mem k (hnT.trans hk)
  have hball_u : ∀ p q : ℤ, ((p ≤ -n ∧ q ≤ -n) ∨ (n ≤ p ∧ n ≤ q) ∨ p = q) →
      Multiplicative.ofAdd p ∈ SetRel.ball u (Multiplicative.ofAdd q) := by
    rintro p q (⟨hp, hq⟩ | ⟨hp, hq⟩ | rfl)
    · exact SetRel.mem_ball.mpr (hpreU (hU₁U₁ ⟨⊥, SetRel.mem_ball.mp (hmem_bot p hp),
        SetRel.symm U₁ (SetRel.mem_ball.mp (hmem_bot q hq))⟩))
    · exact SetRel.mem_ball.mpr (hpreU (hU₁U₁ ⟨⊤, SetRel.mem_ball.mp (hmem_top p hp),
        SetRel.symm U₁ (SetRel.mem_ball.mp (hmem_top q hq))⟩))
    · exact SetRel.mem_ball.mpr (@refl_mem_uniformity _ uZ (Multiplicative.ofAdd p) u hu)
  let m : ℤ := 2 * n
  let V : Set (WithBot (WithTop ℤ) × WithBot (WithTop ℤ)) :=
    (Set.Iio (zCoe (-m + 1)) ×ˢ Set.Iio (zCoe (-m + 1))) ∪
      (Set.Ioi (zCoe (m - 1)) ×ˢ Set.Ioi (zCoe (m - 1))) ∪
      ⋃ k : ℤ, Set.Ioo (zCoe (k - 1)) (zCoe (k + 1)) ×ˢ Set.Ioo (zCoe (k - 1)) (zCoe (k + 1))
  have hV_open : IsOpen V := ((isOpen_Iio.prod isOpen_Iio).union
    (isOpen_Ioi.prod isOpen_Ioi)).union (isOpen_iUnion fun _ ↦ isOpen_Ioo.prod isOpen_Ioo)
  have hV_mem : V ∈ 𝓤[uC] := hV_open.mem_nhdsSet.mpr fun ⟨z, z'⟩ hzz' ↦ by
    rw [mem_diagonal_iff] at hzz'; dsimp only at hzz'; subst hzz'
    exact WithBot.recBotCoe (Or.inl (Or.inl ⟨WithBot.bot_lt_coe _, WithBot.bot_lt_coe _⟩))
      (WithTop.recTopCoe (Or.inl (Or.inr ⟨WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _),
          WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩))
        fun k ↦ Or.inr (mem_iUnion.mpr ⟨k, ⟨zCoe_lt_zCoe.mpr (by omega),
          zCoe_lt_zCoe.mpr (by omega)⟩, zCoe_lt_zCoe.mpr (by omega),
          zCoe_lt_zCoe.mpr (by omega)⟩)) z
  refine ⟨Prod.map emb emb ⁻¹' V, Filter.preimage_mem_comap hV_mem, fun h g hgh ↦ ?_⟩
  let ha := Multiplicative.toAdd h; let ga := Multiplicative.toAdd g
  have htri : (ha ≤ -2 * n ∧ ga ≤ -2 * n) ∨ (2 * n ≤ ha ∧ 2 * n ≤ ga) ∨ ha = ga := by
    have hgh' : (zCoe ga, zCoe ha) ∈ V := by
      have h0 : (emb g, emb h) ∈ V := SetRel.mem_ball.mp hgh
      rwa [hemb_eq g, hemb_eq h] at h0
    rcases hgh' with ((⟨hg, hh⟩ | ⟨hg, hh⟩) | hmid)
    · have := zCoe_lt_zCoe.mp hg; have := zCoe_lt_zCoe.mp hh
      exact Or.inl (by dsimp [m] at *; omega)
    · have := zCoe_lt_zCoe.mp hg; have := zCoe_lt_zCoe.mp hh
      exact Or.inr (Or.inl (by dsimp [m] at *; omega))
    · rcases mem_iUnion.mp hmid with ⟨k, ⟨hgl, hgr⟩, hhl, hhr⟩
      have := zCoe_lt_zCoe.mp hgl; have := zCoe_lt_zCoe.mp hgr
      have := zCoe_lt_zCoe.mp hhl; have := zCoe_lt_zCoe.mp hhr; exact Or.inr (Or.inr (by omega))
  have hstep : ∀ (p q w : ℤ), ((p ≤ -2 * n ∧ q ≤ -2 * n) ∨ (2 * n ≤ p ∧ 2 * n ≤ q) ∨ p = q) →
      ∃ t : ℤ, Multiplicative.ofAdd w ∈ SetRel.ball u (Multiplicative.ofAdd t) ∧
        Multiplicative.ofAdd (p + w) ∈ SetRel.ball u (Multiplicative.ofAdd (q + t)) := by
    rintro p q w (⟨hp, hq⟩ | ⟨hp, hq⟩ | rfl)
    · by_cases hw : w ≤ n
      · exact ⟨w, hball_u _ _ (Or.inr (Or.inr rfl)), hball_u _ _ (Or.inl (by omega))⟩
      · by_cases hpw : p + w ≤ -n
        · exact ⟨n, hball_u _ _ (Or.inr (Or.inl (by omega))), hball_u _ _ (Or.inl (by omega))⟩
        · exact ⟨w + p - q, hball_u _ _ (Or.inr (Or.inl (by omega))),
            hball_u _ _ (Or.inr (Or.inr (by omega)))⟩
    · by_cases hw : -n ≤ w
      · exact ⟨w, hball_u _ _ (Or.inr (Or.inr rfl)), hball_u _ _ (Or.inr (Or.inl (by omega)))⟩
      · by_cases hpw : n ≤ p + w
        · exact ⟨-n, hball_u _ _ (Or.inl (by omega)), hball_u _ _ (Or.inr (Or.inl (by omega)))⟩
        · exact ⟨w + p - q, hball_u _ _ (Or.inl (by omega)),
            hball_u _ _ (Or.inr (Or.inr (by omega)))⟩
    · exact ⟨w, hball_u _ _ (Or.inr (Or.inr rfl)), hball_u _ _ (Or.inr (Or.inr rfl))⟩
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · rcases hstep ha ga (Multiplicative.toAdd y) htri with ⟨t, h1, h2⟩
    exact ⟨Multiplicative.ofAdd t, by simpa using h1, by simpa [ha, ga, ofAdd_add] using h2⟩
  · rcases hstep ga ha (Multiplicative.toAdd x) (htri.imp And.symm (Or.imp And.symm Eq.symm)) with
      ⟨t, h1, h2⟩
    exact ⟨Multiplicative.ofAdd t, by simpa using h1, by simpa [ha, ga, ofAdd_add] using h2⟩

/-- Coincidence $\mathfrak{E}(b\mathbb{Z}) = \mathfrak{G}(b\mathbb{Z}) = b\mathbb{Z}$. -/
theorem twoPointInt_graphPosetMap_and_ellisPosetMap :
    let hES := isEllisWithSelfInverse_twoPointIntCompactification
    let hE := (isEllisWithSelfInverse_iff_isEllis_and_isGStar.mp hES).1
    let bZ := GCompactificationPoset.mk twoPointIntCompactification hE.isGCompactification
    IsEllisWithSelfInverse twoPointIntCompactification ∧
      IsGraphUniformSubspace twoPointIntCompactification ∧
      (ellisPosetMap bZ : CompactificationClass (Multiplicative ℤ)) =
        (graphPosetMap bZ : CompactificationClass (Multiplicative ℤ)) ∧
      (graphPosetMap bZ : CompactificationClass (Multiplicative ℤ)) =
        CompactificationClass.mk twoPointIntCompactification := by
  intro hES hE bZ
  have heqG : (graphPosetMap bZ : CompactificationClass (Multiplicative ℤ)) =
      CompactificationClass.mk twoPointIntCompactification :=
    (graphPosetMap_eq_self_iff_conditionF
      (isEllisWithSelfInverse_iff_isEllis_and_isGStar.mp hES).2.isGBiCompactification).mpr
      (isGraphUniformSubspace_iff.mp isGraphUniformSubspace_twoPointIntCompactification)
  have heqE : (ellisPosetMap bZ : CompactificationClass (Multiplicative ℤ)) =
      CompactificationClass.mk twoPointIntCompactification :=
    ((isEllisCompactificationClass_iff_ellisPosetMap_eq bZ).mp
      (by rw [GCompactificationPoset.coe_mk, isEllisCompactificationClass_mk]; exact hE)).trans
      (GCompactificationPoset.coe_mk _ _)
  exact ⟨hES, isGraphUniformSubspace_twoPointIntCompactification, heqE.trans heqG.symm, heqG⟩

end TwoPointIntExample

end Papers.arxiv_2507_10353
