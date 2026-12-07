module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "Measure transport via
   pseudo-cones", arXiv:2503.10449, https://arxiv.org/abs/2503.10449. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10449.ReverseRadialGaussMap
public import Papers.arxiv_2503_10449.PseudoConjugate
public import Papers.arxiv_2503_10449.KantorovichDuality
public import PaperLib.Geometry.Convex.PseudoCone.Convergence

import PaperLib.Geometry.Convex.PseudoCone.Wulff
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Measure Transport via Pseudo-Cones and the Gauss Image Problem

This module formalizes Section 3 (Part II, lines 286–356) and Theorem 1 of Rolf
Schneider's *"Measure transport via pseudo-cones"* (`arXiv:2503.10449v2`) in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2503_10449.revRadialGaussMapSphere`,
  `Papers.arxiv_2503_10449.revRadialGaussMapWithin`,
  `Papers.arxiv_2503_10449.aemeasurable_revRadialGaussMapSphere`:
  sphere-valued and `Ω_C`-valued reverse radial Gauss maps on `Ω_{C°}`, and `AEMeasurable`
  properties when `μ` vanishes on subsets of Hausdorff dimension `≤ finrank ℝ E - 2`.
- `Papers.arxiv_2503_10449.exists_pseudoCone_map_revRadialGaussMap_of_compact_support`:
  Gauss image transport for compactly supported target measures `ν` in `Ω_C` via Kantorovich
  duality, double pseudo-conjugation, and Fenchel–Young equality.
- `Papers.arxiv_2503_10449.TendstoPseudoConeBall`,
  `Papers.arxiv_2503_10449.tendstoPseudoConeBall_iff_tendstoPseudoCone`:
  equivalence between Schneider's closed-ball truncation convergence and `Convex.TendstoPseudoCone`.
- `Papers.arxiv_2503_10449.tendsto_revRadialGaussMap_of_tendstoPseudoCone`:
  pointwise convergence of `revRadialGaussMap (Kseq j) u` off `⋃ j, singularDualDirections`.
- `Papers.arxiv_2503_10449.gauss_image_transport_pseudoCone`,
  `Papers.arxiv_2503_10449.gauss_image_transport_pseudoCone_sphere`:
  full Gauss image measure transport theorem for `C`-pseudo-cones.
- `Papers.arxiv_2503_10449.nonvacuity_gauss_image_transport_finTwo`:
  joint intended-domain non-vacuity witness in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

`Transport.pseudocones.tex`:
- Section 1 (`\label{T1.1}`, line 154) and Section 3 (lines 286–356):
  `exists_pseudoCone_map_revRadialGaussMap_of_compact_support`,
  `TendstoPseudoConeBall`, `tendstoPseudoConeBall_iff_tendstoPseudoCone`,
  `tendsto_revRadialGaussMap_of_tendstoPseudoCone`,
  `gauss_image_transport_pseudoCone`.

## Formalization Notes

- Section 3, p. 7, line 349: the paper writes "$x_0 \notin \partial C$, since
  $u \in \Omega_{C^\circ} \setminus \omega_{K_0}$". As shown by
  `Papers.arxiv_2503_10449.exists_nonsingular_revRadialGaussMap_notMem_omegaCone`, `x₀` can
  lie on `∂C` (`α_{K₀}^*(u) ∈ cl Ω_C \ Ω_C`). Accordingly, we pass to the limit using the
  sphere-valued map `revRadialGaussMapSphere C K : Ω_{C°} → S_E`, deduce from the limiting
  pushforward equality `Measure.map (revRadialGaussMapSphere C K₀) μ = ν.map Subtype.val`
  that `revRadialGaussMap K₀ u.1 ∈ Ω_C` for `μ`-a.e. `u`, and obtain
  `Measure.map (revRadialGaussMapWithin C K₀ hω) μ = ν`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2503_10449

/-! ### Section 1: Reverse radial Gauss maps on $\Omega_{C^\circ}$ and a.e. measurability -/

section ReverseRadialGaussMapOnDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Restriction of `revRadialGaussMap K` to `Convex.omegaDualCone C`, valued in `S_E`. -/
def revRadialGaussMapSphere (C : ProperCone ℝ E) (K : Set E)
    (u : Convex.omegaDualCone C) : Metric.sphere (0 : E) 1 :=
  revRadialGaussMap K u.1

/-- Definitional unfolding of `revRadialGaussMapSphere`. -/
theorem revRadialGaussMapSphere_def (C : ProperCone ℝ E) (K : Set E)
    (u : Convex.omegaDualCone C) :
    revRadialGaussMapSphere C K u = revRadialGaussMap K u.1 := rfl

/-- Restriction of `revRadialGaussMap K` to `Convex.omegaDualCone C` as a map into
`Convex.omegaCone C`, taking a default basepoint in `Convex.omegaCone C` whenever
`revRadialGaussMap K u.1 ∉ Convex.omegaCone C`. -/
def revRadialGaussMapWithin (C : ProperCone ℝ E) (K : Set E)
    (hω : (Convex.omegaCone C).Nonempty) (u : Convex.omegaDualCone C) : Convex.omegaCone C := by
  classical
  exact if hmem : revRadialGaussMap K u.1 ∈ Convex.omegaCone C then
    ⟨revRadialGaussMap K u.1, hmem⟩
  else ⟨hω.some, hω.some_mem⟩

/-- Definitional unfolding of `revRadialGaussMapWithin`. -/
theorem revRadialGaussMapWithin_def (C : ProperCone ℝ E) (K : Set E)
    (hω : (Convex.omegaCone C).Nonempty) (u : Convex.omegaDualCone C) :
    revRadialGaussMapWithin C K hω u = by
      classical
      exact if hmem : revRadialGaussMap K u.1 ∈ Convex.omegaCone C then
        ⟨revRadialGaussMap K u.1, hmem⟩
      else ⟨hω.some, hω.some_mem⟩ := rfl

omit [FiniteDimensional ℝ E] in
private lemma nonempty_omegaCone_of_interior_nonempty [Nontrivial E] {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) : (Convex.omegaCone C).Nonempty := by
  obtain ⟨p, hp⟩ := hint
  have hex : ∃ q ∈ interior (C : Set E), q ≠ 0 := by
    by_cases hp0 : p = 0
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds (hp0 ▸ hp))
      obtain ⟨e, he⟩ := exists_ne (0 : E)
      refine ⟨(r / (2 * ‖e‖)) • e, hball ?_,
        smul_ne_zero (div_pos hr (by positivity)).ne' he⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        ← div_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he)]
      exact half_lt_self hr
    · exact ⟨p, hp, hp0⟩
  obtain ⟨q, hq, hq0⟩ := hex
  have hqp : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  refine ⟨⟨‖q‖⁻¹ • q, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqp.le), inv_mul_cancel₀ hqp.ne'])⟩, ?_⟩
  rw [Convex.mem_omegaCone]
  exact interior_maximal
    (fun _ hmem ↦ by
      rcases hmem with ⟨x, hx, rfl⟩; exact C.smul_mem (interior_subset hx) (inv_pos.mpr hqp).le)
    ((Homeomorph.smulOfNeZero ‖q‖⁻¹ (inv_ne_zero hqp.ne')).isOpenMap _ isOpen_interior) ⟨q, hq, rfl⟩

private lemma nontrivial_of_two_le_finrank_here {F : Type*} [AddCommGroup F] [Module ℝ F]
    (hdim : 2 ≤ Module.finrank ℝ F) : Nontrivial F :=
  Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by norm_num) hdim)

private lemma null_preimage_singularDualDirections_of_dimH [MeasurableSpace E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) (hdim : 2 ≤ Module.finrank ℝ E)
    {μ : Measure (Convex.omegaDualCone C)}
    (hμ_dim : ∀ s : Set (Convex.omegaDualCone C),
      dimH s ≤ ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) → μ s = 0)
    {K : Set E} (hK : Convex.IsCPseudoCone C K) :
    μ (Subtype.val ⁻¹' Convex.singularDualDirections C K) = 0 := by
  refine hμ_dim _ ?_
  calc dimH ((Subtype.val : Convex.omegaDualCone C → Metric.sphere (0 : E) 1) ⁻¹'
          Convex.singularDualDirections C K)
      = dimH (Subtype.val '' ((Subtype.val : Convex.omegaDualCone C → Metric.sphere (0 : E) 1) ⁻¹'
          Convex.singularDualDirections C K)) := (Isometry.dimH_image isometry_subtype_coe _).symm
    _ ≤ dimH (Convex.singularDualDirections C K) := dimH_mono (image_preimage_subset _ _)
    _ ≤ ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) :=
        dimH_singularDualDirections_le hsal hint hdim hK

/-- Under the singular-nullity hypothesis on `μ`, `revRadialGaussMapSphere C K` is `AEMeasurable`
with respect to `μ`. -/
theorem aemeasurable_revRadialGaussMapSphere [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) (hdim : 2 ≤ Module.finrank ℝ E)
    {μ : Measure (Convex.omegaDualCone C)}
    (hμ_dim : ∀ s : Set (Convex.omegaDualCone C),
      dimH s ≤ ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) → μ s = 0)
    {K : Set E} (hK : Convex.IsCPseudoCone C K) :
    AEMeasurable (revRadialGaussMapSphere C K) μ := by
  classical
  have : Nontrivial E := nontrivial_of_two_le_finrank_here hdim
  obtain ⟨e₀, he₀_norm, _, _⟩ :=
    Convex.exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
  have hS_meas : MeasurableSet (Subtype.val ⁻¹' Convex.singularDualDirections C K :
      Set (Convex.omegaDualCone C)) :=
    (measurableSet_singularDualDirections hK).preimage measurable_subtype_coe
  have hS_zero := null_preimage_singularDualDirections_of_dimH hsal hint hdim hμ_dim hK
  have hcont : ContinuousOn (revRadialGaussMapSphere C K)
      (Subtype.val ⁻¹' Convex.singularDualDirections C K : Set (Convex.omegaDualCone C))ᶜ :=
    (continuousOn_revRadialGaussMap hK).comp continuous_subtype_val.continuousOn
      fun u hu ↦ ⟨u.2, by simpa using hu⟩
  have hf_meas : Measurable ((Subtype.val ⁻¹' Convex.singularDualDirections C K :
      Set (Convex.omegaDualCone C))ᶜ.piecewise (revRadialGaussMapSphere C K)
      (fun _ ↦ ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm⟩)) :=
    hcont.measurable_piecewise continuousOn_const hS_meas.compl
  refine ⟨_, hf_meas, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS_zero] with u hu
  simp [Set.piecewise, hu]

private def restrictSphereToOmega (C : ProperCone ℝ E) (hω : (Convex.omegaCone C).Nonempty)
    (v : Metric.sphere (0 : E) 1) : Convex.omegaCone C := by
  classical
  exact if hv : v ∈ Convex.omegaCone C then ⟨v, hv⟩ else ⟨hω.some, hω.some_mem⟩

omit [FiniteDimensional ℝ E] in
private lemma measurable_restrictSphereToOmega [MeasurableSpace E] [BorelSpace E]
    (C : ProperCone ℝ E) (hω : (Convex.omegaCone C).Nonempty) :
    Measurable (restrictSphereToOmega C hω) := by
  classical
  let A : Set (Metric.sphere (0 : E) 1) := Convex.omegaCone C
  have hA_meas : MeasurableSet A := (Convex.isOpen_omegaCone C).measurableSet
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hU
  have hd_mem : ∀ (v : Metric.sphere (0 : E) 1) (hv : v ∈ A),
      restrictSphereToOmega C hω v = ⟨v, hv⟩ := fun v hv ↦ by
    dsimp [restrictSphereToOmega]; split_ifs with h
    · rfl
    · exact absurd hv h
  have hd_nmem : ∀ (v : Metric.sphere (0 : E) 1), v ∉ A →
      restrictSphereToOmega C hω v = ⟨hω.some, hω.some_mem⟩ := fun v hv ↦ by
    dsimp [restrictSphereToOmega]; split_ifs with h
    · exact absurd h hv
    · rfl
  by_cases hsome : (⟨hω.some, hω.some_mem⟩ : Convex.omegaCone C) ∈ U
  · rw [show restrictSphereToOmega C hω ⁻¹' U = (A ∩ W) ∪ Aᶜ by
      ext v; by_cases hv : v ∈ A
      · simp only [mem_preimage, hd_mem v hv, mem_union, mem_inter_iff, mem_compl_iff, hv,
          true_and, not_true_eq_false, or_false]; rw [← hW_eq]; rfl
      · simp [mem_preimage, hd_nmem v hv, hsome, hv]]
    exact (hA_meas.inter hW_open.measurableSet).union hA_meas.compl
  · rw [show restrictSphereToOmega C hω ⁻¹' U = A ∩ W by
      ext v; by_cases hv : v ∈ A
      · simp only [mem_preimage, hd_mem v hv, mem_inter_iff, hv, true_and]; rw [← hW_eq]; rfl
      · simp [mem_preimage, hd_nmem v hv, hsome, hv]]
    exact hA_meas.inter hW_open.measurableSet

/-- Under `∀ᵐ u ∂μ, revRadialGaussMap K u.1 ∈ Convex.omegaCone C`, both `AEMeasurable` and the
pushforward along `revRadialGaussMapWithin C K hω` follow from the sphere-level pushforward along
`revRadialGaussMapSphere C K`. -/
theorem map_revRadialGaussMapWithin_eq_of_map_sphere [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {μ : Measure (Convex.omegaDualCone C)}
    {K : Set E} {ν : Measure (Convex.omegaCone C)} (hω : (Convex.omegaCone C).Nonempty)
    (hsphere_ae : AEMeasurable (revRadialGaussMapSphere C K) μ)
    (hsphere_map : Measure.map (revRadialGaussMapSphere C K) μ = ν.map Subtype.val) :
    (∀ᵐ u ∂μ, revRadialGaussMap K u.1 ∈ Convex.omegaCone C) ∧
      AEMeasurable (revRadialGaussMapWithin C K hω) μ ∧
      Measure.map (revRadialGaussMapWithin C K hω) μ = ν := by
  have hA_meas : MeasurableSet (Convex.omegaCone C) := (Convex.isOpen_omegaCone C).measurableSet
  have hae_sph : ∀ᵐ v ∂Measure.map (revRadialGaussMapSphere C K) μ, v ∈ Convex.omegaCone C := by
    rw [hsphere_map]
    exact (ae_map_iff measurable_subtype_coe.aemeasurable hA_meas).mpr
      (Eventually.of_forall fun v ↦ v.2)
  have hae_mem : ∀ᵐ u ∂μ, revRadialGaussMap K u.1 ∈ Convex.omegaCone C :=
    ae_of_ae_map hsphere_ae hae_sph
  have hcomp_ae : restrictSphereToOmega C hω ∘ revRadialGaussMapSphere C K =ᵐ[μ]
      revRadialGaussMapWithin C K hω := by
    filter_upwards [hae_mem] with u hu
    simp [restrictSphereToOmega, revRadialGaussMapSphere, revRadialGaussMapWithin, hu]
  have hwithin_ae : AEMeasurable (revRadialGaussMapWithin C K hω) μ :=
    ((measurable_restrictSphereToOmega C hω).comp_aemeasurable hsphere_ae).congr hcomp_ae
  refine ⟨hae_mem, hwithin_ae, ?_⟩
  rw [← Measure.map_congr hcomp_ae,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_restrictSphereToOmega C hω).aemeasurable
      hsphere_ae,
    hsphere_map,
    AEMeasurable.map_map_of_aemeasurable (measurable_restrictSphereToOmega C hω).aemeasurable
      measurable_subtype_coe.aemeasurable]
  have hid : restrictSphereToOmega C hω ∘
      (Subtype.val : Convex.omegaCone C → Metric.sphere (0 : E) 1) = id := by
    ext v; simp [restrictSphereToOmega, v.2]
  rw [hid, Measure.map_id]

end ReverseRadialGaussMapOnDomain

/-! ### Section 2: Compactly supported target measure transport -/

section CompactSupportTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Gauss image transport for compactly supported target measures**: if `ν` is concentrated on a
compact subset `K_ν ⊆ Ω_C` and `μ` vanishes on subsets of Hausdorff dimension at most
`finrank ℝ E - 2`, there exists a `C`-pseudo-cone `K` at unit distance from the origin whose
reverse radial Gauss map pushes `μ` forward to `ν`. -/
theorem exists_pseudoCone_map_revRadialGaussMap_of_compact_support
    [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) (hdim : 2 ≤ Module.finrank ℝ E)
    (μ : Measure (Convex.omegaDualCone C)) [IsProbabilityMeasure μ]
    (hμ_dim : ∀ s : Set (Convex.omegaDualCone C),
      dimH s ≤ ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) → μ s = 0)
    (ν : Measure (Convex.omegaCone C)) [IsProbabilityMeasure ν]
    {K_ν : Set (Convex.omegaCone C)} (hK_cpt : IsCompact K_ν) (hνK : ν K_νᶜ = 0) :
    ∃ K : Set E, Convex.IsCPseudoCone C K ∧ Convex.pseudoConeDist K = 1 ∧
      (∀ᵐ u ∂μ, revRadialGaussMap K u.1 ∈ Convex.omegaCone C) ∧
      ∀ hω : (Convex.omegaCone C).Nonempty,
        Measure.map (revRadialGaussMapWithin C K hω) μ = ν := by
  classical
  have : Nontrivial E := nontrivial_of_two_le_finrank_here hdim
  have hsal_star : ((Convex.polarCone C : PointedCone ℝ E) : ConvexCone ℝ E).Salient :=
    Convex.salient_polarCone_of_interior_nonempty hint
  have hint_star : (interior (Convex.polarCone C : Set E)).Nonempty :=
    Convex.interior_polarCone_nonempty_of_salient hsal
  obtain ⟨π, h, g, hπ, hc_int, hadm, _, _, _, hint_eq, hsum_ae⟩ :=
    kantorovich_duality_of_compact_support hsal hint μ ν hK_cpt hνK
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨v₀, hv₀⟩ := nonempty_omegaCone_of_interior_nonempty hint
  obtain ⟨u₀, hu₀⟩ := nonempty_omegaCone_of_interior_nonempty (C := Convex.polarCone C) hint_star
  let φ : Metric.sphere (0 : E) 1 → ℝ := fun u ↦
    if hu : u ∈ Convex.omegaDualCone C then Real.exp (h ⟨u, hu⟩) else 1
  let ψ : Metric.sphere (0 : E) 1 → ℝ := fun v ↦
    if hv : v ∈ Convex.omegaCone C then Real.exp (g ⟨v, hv⟩) else 1
  have hφ_bdd : IsBoundedAwayFromZero (Convex.polarCone C) φ := by
    refine ⟨Real.exp (-g ⟨v₀, hv₀⟩), Real.exp_pos _, fun u hu ↦ ?_⟩
    have hu_om : u ∈ Convex.omegaDualCone C := by
      rwa [Convex.omegaDualCone_eq_omegaCone_polarCone]
    have hφu : φ u = Real.exp (h ⟨u, hu_om⟩) := by dsimp [φ]; split_ifs; rfl
    rw [hφu]
    refine Real.exp_le_exp.mpr ?_
    have hle := hadm.2.2 ⟨u, hu_om⟩ ⟨v₀, hv₀⟩
    have hnn := logInnerCost_nonneg (C := C) (⟨u, hu_om⟩, ⟨v₀, hv₀⟩)
    linarith
  let f : Metric.sphere (0 : E) 1 → ℝ :=
    pseudoConjugate C (pseudoConjugate (Convex.polarCone C) φ)
  have hf_bdd : IsBoundedAwayFromZero (Convex.polarCone C) f := by
    have h1 := isBoundedAwayFromZero_pseudoConjugate hint_star hφ_bdd
    rw [Convex.polarCone_polarCone] at h1
    exact isBoundedAwayFromZero_pseudoConjugate hint h1
  have hφstar_le_ψ : ∀ v ∈ Convex.omegaCone C,
      pseudoConjugate (Convex.polarCone C) φ v ≤ ψ v := by
    intro v hv
    have hψv : ψ v = Real.exp (g ⟨v, hv⟩) := by dsimp [ψ]; split_ifs; rfl
    have hnonneg : 0 < ψ v := hψv ▸ Real.exp_pos _
    have : Nonempty (Convex.omegaCone (Convex.polarCone C)) := ⟨⟨u₀, hu₀⟩⟩
    rw [pseudoConjugate_def]
    have hinf_ge : (ψ v)⁻¹ ≤
        ⨅ u : Convex.omegaCone (Convex.polarCone C), |⟪u.1.1, v.1⟫| * φ u.1 := by
      refine le_ciInf fun u ↦ ?_
      have hu_om : u.1 ∈ Convex.omegaDualCone C := u.2
      have hdom := hadm.2.2 ⟨u.1, hu_om⟩ ⟨v, hv⟩
      have huv_pos : 0 < |⟪u.1.1, v.1⟫| := by
        have h1 : ⟪u.1.1, v.1⟫ < 0 := (Convex.interior_polarCone_iff C u.1.1).mp hu_om v.1
          (interior_subset hv) (fun h0 ↦ by have h2 := norm_eq_of_mem_sphere v; simp [h0] at h2)
        exact abs_pos.mpr h1.ne
      have hexp : Real.exp (logInnerCost C (⟨u.1, hu_om⟩, ⟨v, hv⟩)) ≤
          Real.exp (h ⟨u.1, hu_om⟩ + g ⟨v, hv⟩) := Real.exp_le_exp.mpr hdom
      rw [logInnerCost_def] at hexp
      simp only at hexp
      rw [Real.exp_neg, Real.exp_log huv_pos, Real.exp_add] at hexp
      have hφu : φ u.1 = Real.exp (h ⟨u.1, hu_om⟩) := by dsimp [φ]; split_ifs; rfl
      rw [← hφu, ← hψv] at hexp
      rw [inv_le_iff_one_le_mul₀ huv_pos] at hexp
      rw [inv_le_iff_one_le_mul₀ hnonneg]
      nlinarith
    have hinv := inv_anti₀ (inv_pos.mpr hnonneg) hinf_ge
    rwa [inv_inv] at hinv
  have hf_le_φ : ∀ u ∈ Convex.omegaDualCone C, f u ≤ φ u := fun u hu ↦ by
    have h1 := pseudoConjugate_pseudoConjugate_le hsal_star hint_star hφ_bdd
      (by rwa [← Convex.omegaDualCone_eq_omegaCone_polarCone])
    rwa [Convex.polarCone_polarCone] at h1
  have hfstar_eq_φstar : ∀ v ∈ Convex.omegaCone C,
      pseudoConjugate (Convex.polarCone C) f v = pseudoConjugate (Convex.polarCone C) φ v :=
    fun v hv ↦ by
      have h1 := pseudoConjugate_three hsal_star hint_star hφ_bdd
        (by rwa [Convex.omegaDualCone_eq_omegaCone_polarCone, Convex.polarCone_polarCone])
      rwa [Convex.polarCone_polarCone] at h1
  let Kstar₀ : Set E := convexify (Convex.polarCone C) φ
  have hKstar₀ : Convex.IsCPseudoCone (Convex.polarCone C) Kstar₀ :=
    isCPseudoCone_convexify hsal_star hint_star hφ_bdd
  let K₁ : Set E := Convex.copolar Kstar₀
  have hK₁' : Convex.IsCPseudoCone (Convex.polarCone (Convex.polarCone C)) K₁ :=
    Convex.isCPseudoCone_copolar hsal_star hKstar₀
  have hK₁ : Convex.IsCPseudoCone C K₁ := by rwa [Convex.polarCone_polarCone] at hK₁'
  let b : ℝ := Convex.pseudoConeDist K₁
  have hb_pos : 0 < b := hK₁.isPseudoCone.pseudoConeDist_pos
  let K : Set E := b⁻¹ • K₁
  have hK : Convex.IsCPseudoCone C K := hK₁.smul_pos (inv_pos.mpr hb_pos)
  have hK_dist : Convex.pseudoConeDist K = 1 := by
    rw [Convex.pseudoConeDist_smul_pos (inv_pos.mpr hb_pos), inv_mul_cancel₀ hb_pos.ne']
  let h' : Convex.omegaDualCone C → ℝ := fun u ↦ Real.log (f u.1)
  let g' : Convex.omegaCone C → ℝ := fun v ↦ Real.log (pseudoConjugate (Convex.polarCone C) f v.1)
  have hf_pos : ∀ u : Convex.omegaDualCone C, 0 < f u.1 := fun u ↦ by
    obtain ⟨c, hc, hle⟩ := hf_bdd
    exact lt_of_lt_of_le hc (hle u.1 (by
      rw [← Convex.omegaDualCone_eq_omegaCone_polarCone]; exact u.2))
  have hfstar_pos : ∀ v : Convex.omegaCone C,
      0 < pseudoConjugate (Convex.polarCone C) f v.1 := fun v ↦ by
    have hbdd_fstar := isBoundedAwayFromZero_pseudoConjugate hint_star hf_bdd
    rw [Convex.polarCone_polarCone] at hbdd_fstar
    obtain ⟨c, hc, hle⟩ := hbdd_fstar
    exact lt_of_lt_of_le hc (hle v.1 v.2)
  have hh'_le : ∀ u : Convex.omegaDualCone C, h' u ≤ h u := fun u ↦ by
    have h1 := Real.log_le_log (hf_pos u) (hf_le_φ u.1 u.2)
    have hφu : φ u.1 = Real.exp (h u) := by
      dsimp [φ]; split_ifs with hmem
      · rfl
      · exact absurd u.2 hmem
    exact h1.trans_eq (by rw [hφu, Real.log_exp])
  have hg'_le : ∀ v : Convex.omegaCone C, g' v ≤ g v := fun v ↦ by
    have hφstar_le := hφstar_le_ψ v.1 v.2
    rw [← hfstar_eq_φstar v.1 v.2] at hφstar_le
    have h1 := Real.log_le_log (hfstar_pos v) hφstar_le
    have hψv : ψ v.1 = Real.exp (g v) := by
      dsimp [ψ]; split_ifs with hmem
      · rfl
      · exact absurd v.2 hmem
    exact h1.trans_eq (by rw [hψv, Real.log_exp])
  have hcost_le_sum : ∀ (u : Convex.omegaDualCone C) (v : Convex.omegaCone C),
      logInnerCost C (u, v) ≤ h' u + g' v := fun u v ↦ by
    have hu_om : u.1 ∈ Convex.omegaCone (Convex.polarCone C) := by
      rw [← Convex.omegaDualCone_eq_omegaCone_polarCone]; exact u.2
    have hv_om : v.1 ∈ Convex.omegaDualCone (Convex.polarCone C) := by
      have hv_c : v.1 ∈ Convex.omegaCone C := v.2
      rwa [Convex.omegaDualCone_eq_omegaCone_polarCone, Convex.polarCone_polarCone]
    have hineq := mul_pseudoConjugate_ge_inv_abs_inner hf_bdd hu_om hv_om
    have huv_pos : 0 < |⟪u.1.1, v.1.1⟫| := by
      have h1 : ⟪u.1.1, v.1.1⟫ < 0 := (Convex.interior_polarCone_iff C u.1.1).mp u.2 v.1.1
        (interior_subset v.2) (fun h0 ↦ by have h2 := norm_eq_of_mem_sphere v.1; simp [h0] at h2)
      exact abs_pos.mpr h1.ne
    have hlog := Real.log_le_log (inv_pos.mpr huv_pos) hineq
    rw [Real.log_inv, Real.log_mul (hf_pos u).ne' (hfstar_pos v).ne'] at hlog
    simpa [logInnerCost_def, h', g'] using hlog
  have hsum_eq_ae : ∀ᵐ p ∂π,
      f p.1.1 * pseudoConjugate (Convex.polarCone C) f p.2.1 = (|⟪p.1.1.1, p.2.1.1⟫|)⁻¹ := by
    filter_upwards [hsum_ae] with p hp
    have h1 := hcost_le_sum p.1 p.2
    have h2 : h' p.1 + g' p.2 ≤ h p.1 + g p.2 := add_le_add (hh'_le p.1) (hg'_le p.2)
    have heq_log : h' p.1 + g' p.2 = logInnerCost C p := by linarith
    have huv_pos : 0 < |⟪p.1.1.1, p.2.1.1⟫| := by
      have hlt : ⟪p.1.1.1, p.2.1.1⟫ < 0 := (Convex.interior_polarCone_iff C p.1.1.1).mp p.1.2
        p.2.1.1 (interior_subset p.2.2)
        (fun h0 ↦ by have h3 := norm_eq_of_mem_sphere p.2.1; simp [h0] at h3)
      exact abs_pos.mpr hlt.ne
    have hexp := congrArg Real.exp heq_log
    dsimp [h', g'] at hexp
    rw [Real.exp_add, Real.exp_log (hf_pos p.1), Real.exp_log (hfstar_pos p.2),
      logInnerCost_def, Real.exp_neg, Real.exp_log huv_pos] at hexp
    exact hexp
  have hp_subdiff_ae : ∀ᵐ p ∂π, (p.1.1, p.2.1) ∈ revPseudoSubdiff C K := by
    filter_upwards [hsum_eq_ae] with p hp
    have hu_om : p.1.1 ∈ Convex.omegaCone (Convex.polarCone C) := by
      rw [← Convex.omegaDualCone_eq_omegaCone_polarCone]; exact p.1.2
    have hv_om : p.2.1 ∈ Convex.omegaDualCone (Convex.polarCone C) := by
      have hv_c : p.2.1 ∈ Convex.omegaCone C := p.2.2
      rwa [Convex.omegaDualCone_eq_omegaCone_polarCone, Convex.polarCone_polarCone]
    have hlemma := (mul_pseudoConjugate_eq_inv_abs_inner_iff hsal_star hint_star hf_bdd
      hu_om hv_om).mp hp
    have hconv_eq : convexify (Convex.polarCone C) f = Kstar₀ := by
      have hsub1 : ∀ u ∈ Convex.omegaCone (Convex.polarCone C),
          f u = Convex.pseudoRadialFun Kstar₀ u.1 := fun u hu ↦ by
        have h2 := pseudoConjugate_pseudoConjugate_eq_pseudoRadialFun_convexify
          hsal_star hint_star hφ_bdd hu
        simpa [f, Convex.polarCone_polarCone] using h2
      rw [convexify_def]
      have hcongr : {y : E | ∃ v ∈ Convex.omegaCone (Convex.polarCone C), ∃ r : ℝ,
          f v ≤ r ∧ y = r • v.1} =
          {y : E | ∃ v ∈ Convex.omegaCone (Convex.polarCone C), ∃ r : ℝ,
          Convex.pseudoRadialFun Kstar₀ v.1 ≤ r ∧ y = r • v.1} := by
        ext y; simp only [mem_ofPred_eq]
        constructor <;> rintro ⟨w, hw, r, hle, rfl⟩
        · exact ⟨w, hw, r, hsub1 w hw ▸ hle, rfl⟩
        · exact ⟨w, hw, r, (hsub1 w hw).symm ▸ hle, rfl⟩
      rw [hcongr]
      exact convexify_pseudoRadialFun hint_star hKstar₀
    have hcop_sub : (p.1.1, p.2.1) ∈ revPseudoSubdiff C K₁ := by
      rw [← mem_pseudoSubdiff_copolar_iff hsal hint hK₁]
      rw [Convex.copolar_copolar hsal_star hKstar₀]
      rw [← hconv_eq]
      exact hlemma.1
    rw [mem_revPseudoSubdiff, mem_pseudoSubdiff] at hcop_sub ⊢
    refine ⟨hcop_sub.1, hcop_sub.2.1, ?_⟩
    have hnorm_smul : Convex.IsPseudoOuterNormal (b⁻¹ • K₁)
        (b⁻¹ • Convex.pseudoRadialMap K₁ p.2.1) p.1.1.1 := by
      let hhomeo : E ≃ₜ E := Homeomorph.smulOfNeZero b⁻¹ (inv_pos.mpr hb_pos).ne'
      have hfr_eq : frontier (b⁻¹ • K₁) = b⁻¹ • frontier K₁ := by
        change frontier (hhomeo '' K₁) = hhomeo '' frontier K₁
        exact (hhomeo.image_frontier K₁).symm
      refine ⟨hfr_eq ▸ Set.smul_mem_smul_set hcop_sub.2.2.mem_frontier,
        hcop_sub.2.2.norm_eq_one, fun z hz ↦ ?_⟩
      obtain ⟨w, hwK₁, rfl⟩ := Set.mem_smul_set.mp hz
      rw [← smul_sub, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hb_pos).le
        (hcop_sub.2.2.inner_sub_le hwK₁)
    have hrad_smul : Convex.pseudoRadialMap (b⁻¹ • K₁) p.2.1 =
        b⁻¹ • Convex.pseudoRadialMap K₁ p.2.1 := by
      rw [Convex.pseudoRadialMap_def, Convex.pseudoRadialMap_def,
        Convex.pseudoRadialFun_set_smul (inv_pos.mpr hb_pos), smul_smul]
    rwa [hrad_smul]
  have hμ_sing : ∀ᵐ u ∂μ, u.1 ∉ Convex.singularDualDirections C K :=
    measure_eq_zero_iff_ae_notMem.mp
      (null_preimage_singularDualDirections_of_dimH hsal hint hdim hμ_dim hK)
  have hpi_sing : ∀ᵐ p ∂π, p.1.1 ∉ Convex.singularDualDirections C K :=
    hπ.measurePreserving_fst.quasiMeasurePreserving.ae hμ_sing
  have hpi_gauss : ∀ᵐ p ∂π, revRadialGaussMapSphere C K p.1 = p.2.1 := by
    filter_upwards [hp_subdiff_ae, hpi_sing] with p hp_sub hp_ns
    rw [mem_revPseudoSubdiff, mem_pseudoSubdiff] at hp_sub
    exact (eq_revRadialGaussMap_of_isPseudoOuterNormal hK ⟨p.1.2, hp_ns⟩
      (Convex.omegaCone_subset_omegaConeSet hK hp_sub.1) hp_sub.2.2).symm
  have hsphere_ae : AEMeasurable (revRadialGaussMapSphere C K) μ :=
    aemeasurable_revRadialGaussMapSphere hsal hint hdim hμ_dim hK
  have hsphere_map : Measure.map (revRadialGaussMapSphere C K) μ = ν.map Subtype.val := by
    have hfst : Measure.map Prod.fst π = μ := hπ.fst_eq
    have hsnd : Measure.map Prod.snd π = ν := hπ.snd_eq
    have hsphere_ae_pi : AEMeasurable (revRadialGaussMapSphere C K) (Measure.map Prod.fst π) := by
      rwa [hfst]
    rw [← hfst, AEMeasurable.map_map_of_aemeasurable hsphere_ae_pi measurable_fst.aemeasurable]
    have hcomp_ae : (revRadialGaussMapSphere C K ∘ Prod.fst) =ᵐ[π]
        ((Subtype.val : Convex.omegaCone C → Metric.sphere (0 : E) 1) ∘ Prod.snd) :=
      hpi_gauss
    rw [Measure.map_congr hcomp_ae,
      ← AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable
        measurable_snd.aemeasurable,
      hsnd]
  obtain ⟨hae_mem, _, _⟩ :=
    map_revRadialGaussMapWithin_eq_of_map_sphere ⟨v₀, hv₀⟩ hsphere_ae hsphere_map
  refine ⟨K, hK, hK_dist, hae_mem, fun hω ↦ ?_⟩
  exact (map_revRadialGaussMapWithin_eq_of_map_sphere hω hsphere_ae hsphere_map).2.2

end CompactSupportTransport

/-! ### Section 3: Ball-truncation convergence and convergence of reverse radial Gauss maps -/

section PseudoConeConvergenceAndGaussLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Closed-ball truncation convergence of pseudo-cones**: `Kseq j → K₀` if there is `t₀ > 0`
such that `Kseq j ∩ t₀ B` and `K₀ ∩ t₀ B` are nonempty and for every `t ≥ t₀`,
`hausdorffDist (Kseq j ∩ closedBall 0 t) (K₀ ∩ closedBall 0 t) → 0`. -/
def TendstoPseudoConeBall (Kseq : ℕ → Set E) (K₀ : Set E) : Prop :=
  ∃ t₀ > 0, (∀ j, (Kseq j ∩ Metric.closedBall (0 : E) t₀).Nonempty) ∧
    (K₀ ∩ Metric.closedBall (0 : E) t₀).Nonempty ∧
    ∀ t ≥ t₀, Tendsto
      (fun j ↦ hausdorffDist (Kseq j ∩ Metric.closedBall (0 : E) t)
        (K₀ ∩ Metric.closedBall (0 : E) t))
      atTop (nhds 0)

omit [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `TendstoPseudoConeBall`. -/
theorem tendstoPseudoConeBall_def (Kseq : ℕ → Set E) (K₀ : Set E) :
    TendstoPseudoConeBall Kseq K₀ ↔
      ∃ t₀ > 0, (∀ j, (Kseq j ∩ Metric.closedBall (0 : E) t₀).Nonempty) ∧
        (K₀ ∩ Metric.closedBall (0 : E) t₀).Nonempty ∧
        ∀ t ≥ t₀, Tendsto
          (fun j ↦ hausdorffDist (Kseq j ∩ Metric.closedBall (0 : E) t)
            (K₀ ∩ Metric.closedBall (0 : E) t))
          atTop (nhds 0) := Iff.rfl

private lemma exists_mem_inter_closedBall_dist_le
    {B : Set E} {t R δ η : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hη : 0 < η)
    (hB_conv : Convex ℝ B) (hB_bdd : B ⊆ Metric.closedBall (0 : E) R)
    {q z x : E} (hq : q ∈ B) (hq_lt : ‖q‖ < t - δ)
    (hz : z ∈ B) (hxB : ‖x‖ ≤ t) (hxz : dist x z < η) :
    ∃ w ∈ B ∩ Metric.closedBall (0 : E) t, dist x w ≤ η * (1 + 2 * R / δ) := by
  by_cases hzB : ‖z‖ ≤ t
  · refine ⟨z, ⟨hz, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hzB)⟩,
      hxz.le.trans ?_⟩
    have hnn : 0 ≤ 2 * R / δ := by positivity
    nlinarith
  · push Not at hzB
    have hdiff : ‖z‖ - t ≤ η := by
      have h1 : ‖z‖ - ‖x‖ ≤ ‖z - x‖ := by linarith [norm_sub_norm_le z x]
      have h2 : ‖z - x‖ < η := by rwa [← dist_eq_norm, dist_comm]
      linarith
    set denom : ℝ := ‖z‖ - ‖q‖
    have hdenom : δ < denom := by dsimp [denom]; linarith
    have hdenom_pos : 0 < denom := hδ.trans hdenom
    set lam : ℝ := (‖z‖ - t) / denom
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hdenom_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one hdenom_pos).mpr (by dsimp [denom]; linarith)
    have hlam_le : lam ≤ η / δ :=
      (div_le_div_of_nonneg_right hdiff hdenom_pos.le).trans
        (div_le_div_of_nonneg_left hη.le hδ hdenom.le)
    set w : E := (1 - lam) • z + lam • q
    have hwB : w ∈ B := hB_conv hz hq (by linarith) hlam0 (by ring)
    have hwBall : w ∈ Metric.closedBall (0 : E) t := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hcomb : (1 - lam) * ‖z‖ + lam * ‖q‖ = t := by
        dsimp [lam, denom]
        have hnz : ‖z‖ - ‖q‖ ≠ 0 := hdenom_pos.ne'
        calc (1 - (‖z‖ - t) / (‖z‖ - ‖q‖)) * ‖z‖ + ((‖z‖ - t) / (‖z‖ - ‖q‖)) * ‖q‖
            = ‖z‖ - (‖z‖ - t) * (‖z‖ - ‖q‖) / (‖z‖ - ‖q‖) := by ring
          _ = ‖z‖ - (‖z‖ - t) := by rw [mul_div_cancel_right₀ _ hnz]
          _ = t := by ring
      calc ‖(1 - lam) • z + lam • q‖ ≤ ‖(1 - lam) • z‖ + ‖lam • q‖ := norm_add_le _ _
        _ = (1 - lam) * ‖z‖ + lam * ‖q‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg hlam0]
        _ = t := hcomb
    have hdiam : ‖z - q‖ ≤ 2 * R := by
      have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hB_bdd hz
      have hqR : ‖q‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hB_bdd hq
      linarith [norm_sub_le z q]
    have hzw : dist z w ≤ 2 * R * lam := by
      rw [dist_eq_norm, show z - w = lam • (z - q) by dsimp [w]; module,
        norm_smul, Real.norm_of_nonneg hlam0, mul_comm]
      exact mul_le_mul_of_nonneg_right hdiam hlam0
    refine ⟨w, ⟨hwB, hwBall⟩, ?_⟩
    calc dist x w ≤ dist x z + dist z w := dist_triangle x z w
      _ ≤ η + 2 * R * lam := add_le_add hxz.le hzw
      _ ≤ η + 2 * R * (η / δ) := by gcongr
      _ = η * (1 + 2 * R / δ) := by ring

private lemma tendsto_hausdorffDist_inter_closedBall
    {Aseq : ℕ → Set E} {A₀ : Set E} {t R : ℝ}
    (hR : 0 < R)
    (hAseq_ne : ∀ j, (Aseq j).Nonempty) (hAseq_conv : ∀ j, Convex ℝ (Aseq j))
    (hAseq_bdd : ∀ j, Aseq j ⊆ Metric.closedBall (0 : E) R)
    (hA₀_ne : A₀.Nonempty) (hA₀_conv : Convex ℝ A₀)
    (hA₀_bdd : A₀ ⊆ Metric.closedBall (0 : E) R)
    (hlim : Tendsto (fun j ↦ hausdorffDist (Aseq j) A₀) atTop (nhds 0))
    {p : E} (hp : p ∈ A₀) (hp_lt : ‖p‖ < t) :
    Tendsto
      (fun j ↦ hausdorffDist (Aseq j ∩ Metric.closedBall (0 : E) t)
        (A₀ ∩ Metric.closedBall (0 : E) t))
      atTop (nhds 0) := by
  set B_t : Set E := Metric.closedBall (0 : E) t
  set δ₀ : ℝ := t - ‖p‖
  have hδ₀ : 0 < δ₀ := sub_pos.mpr hp_lt
  rw [Metric.tendsto_nhds]
  intro ε hε
  set Cfac : ℝ := 1 + 2 * R / (δ₀ / 2)
  have hCfac : 0 < Cfac := by positivity
  set η : ℝ := min (ε / (2 * Cfac)) (δ₀ / 2)
  have hη : 0 < η := lt_min (div_pos hε (by positivity)) (half_pos hδ₀)
  filter_upwards [(Metric.tendsto_nhds.mp hlim) η hη] with j hj
  have hj_lt : hausdorffDist (Aseq j) A₀ < η := by
    simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hj
  have hfin : hausdorffEDist (Aseq j) A₀ ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hAseq_ne j) hA₀_ne
      (isBounded_closedBall.subset (hAseq_bdd j)) (isBounded_closedBall.subset hA₀_bdd)
  have hη_lt : η ≤ δ₀ / 2 := min_le_right _ _
  have hstep : η * Cfac ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hCfac.le).trans_eq (by field_simp [hCfac.ne'])
  have hdist_le : hausdorffDist (Aseq j ∩ B_t) (A₀ ∩ B_t) ≤ ε / 2 := by
    refine hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_
    · intro x ⟨hxA, hxB⟩
      obtain ⟨y', hy'A, hxy'⟩ := exists_dist_lt_of_hausdorffDist_lt hxA hj_lt hfin
      have hp_lt' : ‖p‖ < t - δ₀ / 2 := by dsimp [δ₀]; linarith
      have hx_norm : ‖x‖ ≤ t := by simpa [B_t, Metric.mem_closedBall, dist_zero_right] using hxB
      obtain ⟨w, hw, hxw⟩ := exists_mem_inter_closedBall_dist_le hR (half_pos hδ₀) hη
        hA₀_conv hA₀_bdd hp hp_lt' hy'A hx_norm hxy'
      exact ⟨w, hw, hxw.trans hstep⟩
    · intro y ⟨hyA, hyB⟩
      obtain ⟨pj, hpjA, hpj_dist⟩ := exists_dist_lt_of_hausdorffDist_lt' hp hj_lt hfin
      have hpj_lt : ‖pj‖ < t - δ₀ / 2 := by
        have h1 : ‖pj‖ ≤ ‖p‖ + dist pj p := by
          simpa [dist_eq_norm] using norm_add_le p (pj - p)
        have h2 : dist pj p < η := hpj_dist
        dsimp [δ₀] at hη_lt ⊢
        linarith
      obtain ⟨x', hx'A, hyx'⟩ := exists_dist_lt_of_hausdorffDist_lt' hyA hj_lt hfin
      have hy_norm : ‖y‖ ≤ t := by simpa [B_t, Metric.mem_closedBall, dist_zero_right] using hyB
      obtain ⟨w, hw, hyw⟩ := exists_mem_inter_closedBall_dist_le hR (half_pos hδ₀) hη
        (hAseq_conv j) (hAseq_bdd j) hpjA hpj_lt hx'A hy_norm (by rwa [dist_comm])
      exact ⟨w, hw, hyw.trans hstep⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
  linarith

private lemma tendsto_hausdorffDist_inter_coneCap_from_ball
    {v : E} {Aseq : ℕ → Set E} {A₀ : Set E} {t R : ℝ}
    (hR : 0 < R)
    (hAseq_ne : ∀ j, (Aseq j).Nonempty) (hAseq_conv : ∀ j, Convex ℝ (Aseq j))
    (hAseq_bdd : ∀ j, Aseq j ⊆ Metric.closedBall (0 : E) R)
    (hA₀_ne : A₀.Nonempty) (hA₀_conv : Convex ℝ A₀)
    (hA₀_bdd : A₀ ⊆ Metric.closedBall (0 : E) R)
    (hlim : Tendsto (fun j ↦ hausdorffDist (Aseq j) A₀) atTop (nhds 0))
    {p : E} (hp : p ∈ A₀) (hp_lt : ⟪p, v⟫ < t) :
    Tendsto
      (fun j ↦ hausdorffDist (Aseq j ∩ {y : E | ⟪y, v⟫ ≤ t}) (A₀ ∩ {y : E | ⟪y, v⟫ ≤ t}))
      atTop (nhds 0) := by
  set H : Set E := {y : E | ⟪y, v⟫ ≤ t}
  set δ₀ : ℝ := t - ⟪p, v⟫
  have hδ₀ : 0 < δ₀ := sub_pos.mpr hp_lt
  rw [Metric.tendsto_nhds]
  intro ε hε
  set Cfac : ℝ := 1 + 2 * ‖v‖ * R / (δ₀ / 2)
  have hCfac : 0 < Cfac := by positivity
  set η : ℝ := min (ε / (2 * Cfac)) (δ₀ / (2 * (‖v‖ + 1)))
  have hη : 0 < η := lt_min (div_pos hε (by positivity)) (div_pos hδ₀ (by positivity))
  filter_upwards [(Metric.tendsto_nhds.mp hlim) η hη] with j hj
  have hj_lt : hausdorffDist (Aseq j) A₀ < η := by
    simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hj
  have hfin : hausdorffEDist (Aseq j) A₀ ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hAseq_ne j) hA₀_ne
      (isBounded_closedBall.subset (hAseq_bdd j)) (isBounded_closedBall.subset hA₀_bdd)
  have hηv : η * ‖v‖ < δ₀ / 2 := by
    have hv1 : 0 < ‖v‖ + 1 := by positivity
    have hmul : η * (‖v‖ + 1) ≤ δ₀ / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hv1.le).trans_eq (by field_simp [hv1.ne'])
    nlinarith
  have hstep : η * Cfac ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hCfac.le).trans_eq (by field_simp [hCfac.ne'])
  have hproj : ∀ {B : Set E} {q z x : E},
      Convex ℝ B → B ⊆ Metric.closedBall (0 : E) R →
      q ∈ B → ⟪q, v⟫ < t - δ₀ / 2 → z ∈ B → ⟪x, v⟫ ≤ t → dist x z < η →
      ∃ w ∈ B ∩ H, dist x w ≤ ε / 2 := fun {B q z x} hBc hBb hq hq_lt hz hxH hxz ↦ by
    by_cases hzH : ⟪z, v⟫ ≤ t
    · refine ⟨z, ⟨hz, hzH⟩, hxz.le.trans ?_⟩
      have hCfac_ge : 1 ≤ Cfac := by
        dsimp [Cfac]
        exact le_add_of_nonneg_right (by positivity)
      exact (le_mul_of_one_le_right hη.le hCfac_ge).trans hstep
    · push Not at hzH
      have hdiff : ⟪z, v⟫ - t ≤ η * ‖v‖ := by
        have h1 : ⟪z - x, v⟫ ≤ ‖z - x‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        have h2 : ‖z - x‖ < η := by rwa [← dist_eq_norm, dist_comm]
        rw [inner_sub_left] at h1
        exact (by linarith : ⟪z, v⟫ - t ≤ ⟪z, v⟫ - ⟪x, v⟫).trans
          (by linarith [mul_le_mul_of_nonneg_right h2.le (norm_nonneg v)])
      set denom : ℝ := ⟪z, v⟫ - ⟪q, v⟫
      have hdenom : δ₀ / 2 < denom := by dsimp [denom]; linarith
      have hdenom_pos : 0 < denom := (half_pos hδ₀).trans hdenom
      set lam : ℝ := (⟪z, v⟫ - t) / denom
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hdenom_pos.le
      have hlam1 : lam ≤ 1 := (div_le_one hdenom_pos).mpr (by dsimp [denom]; linarith)
      have hlam_le : lam ≤ η * ‖v‖ / (δ₀ / 2) :=
        (div_le_div_of_nonneg_right hdiff hdenom_pos.le).trans
          (div_le_div_of_nonneg_left (mul_nonneg hη.le (norm_nonneg v)) (half_pos hδ₀) hdenom.le)
      set w : E := (1 - lam) • z + lam • q
      have hwB : w ∈ B := hBc hz hq (by linarith) hlam0 (by ring)
      have hwH : ⟪w, v⟫ ≤ t := by
        dsimp [w]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have hval : (1 - lam) * ⟪z, v⟫ + lam * ⟪q, v⟫ = t := by
          dsimp [lam, denom]
          have hnz : ⟪z, v⟫ - ⟪q, v⟫ ≠ 0 := hdenom_pos.ne'
          calc (1 - (⟪z, v⟫ - t) / (⟪z, v⟫ - ⟪q, v⟫)) * ⟪z, v⟫ +
                ((⟪z, v⟫ - t) / (⟪z, v⟫ - ⟪q, v⟫)) * ⟪q, v⟫
              = ⟪z, v⟫ - (⟪z, v⟫ - t) * (⟪z, v⟫ - ⟪q, v⟫) / (⟪z, v⟫ - ⟪q, v⟫) := by ring
            _ = ⟪z, v⟫ - (⟪z, v⟫ - t) := by rw [mul_div_cancel_right₀ _ hnz]
            _ = t := by ring
        linarith
      have hdiam : ‖z - q‖ ≤ 2 * R := by
        have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hBb hz
        have hqR : ‖q‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hBb hq
        linarith [norm_sub_le z q]
      have hzw : dist z w ≤ 2 * R * lam := by
        rw [dist_eq_norm, show z - w = lam • (z - q) by dsimp [w]; module,
          norm_smul, Real.norm_of_nonneg hlam0, mul_comm]
        exact mul_le_mul_of_nonneg_right hdiam hlam0
      refine ⟨w, ⟨hwB, hwH⟩, ?_⟩
      have hfac_eq : η + 2 * R * (η * ‖v‖ / (δ₀ / 2)) = η * Cfac := by
        dsimp [Cfac]; field_simp [(half_pos hδ₀).ne']
      calc dist x w ≤ dist x z + dist z w := dist_triangle x z w
        _ ≤ η + 2 * R * lam := add_le_add hxz.le hzw
        _ ≤ η + 2 * R * (η * ‖v‖ / (δ₀ / 2)) := by gcongr
        _ = η * Cfac := hfac_eq
        _ ≤ ε / 2 := hstep
  have hdist_le : hausdorffDist (Aseq j ∩ H) (A₀ ∩ H) ≤ ε / 2 := by
    refine hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_
    · intro x ⟨hxA, hxH⟩
      obtain ⟨y', hy'A, hxy'⟩ := exists_dist_lt_of_hausdorffDist_lt hxA hj_lt hfin
      exact hproj hA₀_conv hA₀_bdd hp (by dsimp [δ₀]; linarith) hy'A hxH hxy'
    · intro y ⟨hyA, hyH⟩
      obtain ⟨pj, hpjA, hpj_dist⟩ := exists_dist_lt_of_hausdorffDist_lt' hp hj_lt hfin
      have hpj_lt : ⟪pj, v⟫ < t - δ₀ / 2 := by
        have h1 : ⟪pj - p, v⟫ ≤ ‖pj - p‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        rw [inner_sub_left, ← dist_eq_norm] at h1
        have h2 : ⟪pj, v⟫ - ⟪p, v⟫ ≤ η * ‖v‖ :=
          h1.trans (mul_le_mul_of_nonneg_right hpj_dist.le (norm_nonneg v))
        dsimp [δ₀] at hηv ⊢
        linarith
      obtain ⟨x', hx'A, hyx'⟩ := exists_dist_lt_of_hausdorffDist_lt' hyA hj_lt hfin
      exact hproj (hAseq_conv j) (hAseq_bdd j) hpjA hpj_lt hx'A hyH (by rwa [dist_comm])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
  linarith

/-- **Equivalence of ball-truncation convergence and cone-cap convergence**: for `C`-pseudo-cones
and any direction `v` with `-v ∈ interior (polarCone C)`, `TendstoPseudoConeBall Kseq K₀` holds
if and only if `Convex.TendstoPseudoCone C v Kseq K₀` holds. -/
theorem tendstoPseudoConeBall_iff_tendstoPseudoCone [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} {v : E} (hv : -v ∈ interior (Convex.polarCone C : Set E))
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, Convex.IsCPseudoCone C (Kseq j)) (hK₀ : Convex.IsCPseudoCone C K₀) :
    TendstoPseudoConeBall Kseq K₀ ↔ Convex.TendstoPseudoCone C v Kseq K₀ := by
  constructor
  · rintro ⟨t₀, ht₀, hseq_ne, h₀_ne, hlim⟩
    obtain ⟨p, hpK₀, hpBall⟩ := h₀_ne
    have hp_norm : ‖p‖ ≤ t₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hpBall
    set t₁ : ℝ := t₀ * ‖v‖ + 1
    have ht₁ : 0 < t₁ := by positivity
    have hball_sub_cap : ∀ s : ℝ, Metric.closedBall (0 : E) s ∩ (C : Set E) ⊆
        Convex.coneCap C v (s * ‖v‖ + 1) := by
      intro s y ⟨hyB, hyC⟩
      refine ⟨hyC, ?_⟩
      have hyn : ‖y‖ ≤ s := by simpa [Metric.mem_closedBall, dist_zero_right] using hyB
      have hcs : ⟪y, v⟫ ≤ ‖y‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm y v)
      linarith [mul_le_mul_of_nonneg_right hyn (norm_nonneg v)]
    have hseq_cap_ne : ∀ j, (Kseq j ∩ Convex.coneCap C v t₁).Nonempty := fun j ↦ by
      obtain ⟨y, hyK, hyB⟩ := hseq_ne j
      exact ⟨y, hyK, hball_sub_cap t₀ ⟨hyB, (hKseq j).subset hyK⟩⟩
    have h₀_cap_ne : (K₀ ∩ Convex.coneCap C v t₁).Nonempty :=
      ⟨p, hpK₀, hball_sub_cap t₀ ⟨hpBall, hK₀.subset hpK₀⟩⟩
    refine ⟨t₁, ht₁, hseq_cap_ne, h₀_cap_ne, fun t ht ↦ ?_⟩
    obtain ⟨M, _, hM_bound⟩ := (Convex.isCompact_coneCap hv t).isBounded.exists_pos_norm_le
    set R : ℝ := max t₀ (M + 1)
    have hR₀ : t₀ ≤ R := le_max_left _ _
    have hR_pos : 0 < R := ht₀.trans_le hR₀
    have hcap_sub_ball : Convex.coneCap C v t ⊆ Metric.closedBall (0 : E) R := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hM_bound y hy).trans (le_max_of_le_right (by linarith))
    have hrew : ∀ K : Set E, K ⊆ (C : Set E) →
        K ∩ Convex.coneCap C v t =
          (K ∩ Metric.closedBall (0 : E) R) ∩ {y : E | ⟪y, v⟫ ≤ t} := fun K hKC ↦ by
      ext y
      simp only [mem_inter_iff, Convex.mem_coneCap, mem_ofPred_eq]
      exact ⟨fun ⟨hyK, hyC, hyt⟩ ↦ ⟨⟨hyK, hcap_sub_ball ⟨hyC, hyt⟩⟩, hyt⟩,
        fun ⟨⟨hyK, _⟩, hyt⟩ ↦ ⟨hyK, hKC hyK, hyt⟩⟩
    have hp_lt : ⟪p, v⟫ < t := by
      have hcs : ⟪p, v⟫ ≤ ‖p‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm p v)
      have h1 : ⟪p, v⟫ < t₁ := by
        calc ⟪p, v⟫ ≤ ‖p‖ * ‖v‖ := hcs
          _ ≤ t₀ * ‖v‖ := mul_le_mul_of_nonneg_right hp_norm (norm_nonneg v)
          _ < t₁ := by dsimp [t₁]; linarith
      exact h1.trans_le ht
    have hfun_eq : (fun j ↦ hausdorffDist (Kseq j ∩ Convex.coneCap C v t)
          (K₀ ∩ Convex.coneCap C v t)) =
        fun j ↦ hausdorffDist ((Kseq j ∩ Metric.closedBall (0 : E) R) ∩ {y : E | ⟪y, v⟫ ≤ t})
          ((K₀ ∩ Metric.closedBall (0 : E) R) ∩ {y : E | ⟪y, v⟫ ≤ t}) := by
      ext j; rw [hrew (Kseq j) (hKseq j).subset, hrew K₀ hK₀.subset]
    rw [hfun_eq]
    refine tendsto_hausdorffDist_inter_coneCap_from_ball hR_pos
      (fun j ↦ (hseq_ne j).mono (Set.inter_subset_inter_right _
        (Metric.closedBall_subset_closedBall hR₀)))
      (fun j ↦ (hKseq j).convex.inter (convex_closedBall 0 R))
      (fun j ↦ Set.inter_subset_right)
      (Set.Nonempty.mono (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall hR₀))
        ⟨p, hpK₀, hpBall⟩)
      (hK₀.convex.inter (convex_closedBall 0 R))
      Set.inter_subset_right
      (hlim R hR₀)
      ⟨hpK₀, (Metric.closedBall_subset_closedBall hR₀) hpBall⟩
      hp_lt
  · rintro ⟨t₀, ht₀, hseq_ne, h₀_ne, hlim⟩
    obtain ⟨M₀, _, hM₀⟩ := (Convex.isCompact_coneCap hv t₀).isBounded.exists_pos_norm_le
    obtain ⟨p, hpK₀, hpCap⟩ := h₀_ne
    have hp_norm : ‖p‖ ≤ M₀ := hM₀ p hpCap
    set R₀ : ℝ := M₀ + 1
    have hR₀ : 0 < R₀ := by positivity
    have hcap_sub_ball : Convex.coneCap C v t₀ ⊆ Metric.closedBall (0 : E) R₀ := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hM₀ y hy).trans (by dsimp [R₀]; linarith)
    refine ⟨R₀, hR₀, fun j ↦ (hseq_ne j).mono (Set.inter_subset_inter_right _ hcap_sub_ball),
      ⟨p, hpK₀, hcap_sub_ball hpCap⟩, fun t ht ↦ ?_⟩
    set R : ℝ := max t₀ (t * ‖v‖ + 1)
    have hR_le : t₀ ≤ R := le_max_left _ _
    obtain ⟨BR, hBR_pos, hBR⟩ := (Convex.isCompact_coneCap hv R).isBounded.exists_pos_norm_le
    have hball_sub_cap : ∀ K : Set E, K ⊆ (C : Set E) →
        K ∩ Metric.closedBall (0 : E) t =
          (K ∩ Convex.coneCap C v R) ∩ Metric.closedBall (0 : E) t := fun K hKC ↦ by
      ext y
      simp only [mem_inter_iff, Convex.mem_coneCap, Metric.mem_closedBall, dist_zero_right]
      refine ⟨fun ⟨hyK, hyt⟩ ↦ ⟨⟨hyK, hKC hyK, ?_⟩, hyt⟩, fun ⟨⟨hyK, _⟩, hyt⟩ ↦ ⟨hyK, hyt⟩⟩
      have hcs : ⟪y, v⟫ ≤ ‖y‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm y v)
      exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_right hyt (norm_nonneg v)])
    have hfun_eq : (fun j ↦ hausdorffDist (Kseq j ∩ Metric.closedBall (0 : E) t)
          (K₀ ∩ Metric.closedBall (0 : E) t)) =
        fun j ↦ hausdorffDist
          ((Kseq j ∩ Convex.coneCap C v R) ∩ Metric.closedBall (0 : E) t)
          ((K₀ ∩ Convex.coneCap C v R) ∩ Metric.closedBall (0 : E) t) := by
      ext j; rw [hball_sub_cap (Kseq j) (hKseq j).subset, hball_sub_cap K₀ hK₀.subset]
    rw [hfun_eq]
    refine tendsto_hausdorffDist_inter_closedBall hBR_pos
      (fun j ↦ (hseq_ne j).mono (Set.inter_subset_inter_right _ (Convex.coneCap_mono C v hR_le)))
      (fun j ↦ (hKseq j).convex.inter (Convex.convex_coneCap C v R))
      (fun j y hy ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hBR y hy.2)
      ⟨p, hpK₀, Convex.coneCap_mono C v hR_le hpCap⟩
      (hK₀.convex.inter (Convex.convex_coneCap C v R))
      (fun y hy ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hBR y hy.2)
      (hlim R hR_le)
      ⟨hpK₀, Convex.coneCap_mono C v hR_le hpCap⟩
      (by dsimp [R₀] at ht; linarith)

/-- **Pointwise convergence of reverse radial Gauss maps**: if `Kseq j` is a sequence of
`C`-pseudo-cones converging to a `C`-pseudo-cone `K₀` under `TendstoPseudoConeBall`, and
`u ∈ Ω_{C°}` avoids `singularDualDirections C K₀` and every `singularDualDirections C (Kseq j)`,
then `revRadialGaussMap (Kseq j) u → revRadialGaussMap K₀ u` in `S_E`. -/
theorem tendsto_revRadialGaussMap_of_tendstoPseudoCone [FiniteDimensional ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, Convex.IsCPseudoCone C (Kseq j)) (hK₀ : Convex.IsCPseudoCone C K₀)
    (hconv : TendstoPseudoConeBall Kseq K₀)
    {u : Metric.sphere (0 : E) 1} (hu_om : u ∈ Convex.omegaDualCone C)
    (hu₀_ns : u ∉ Convex.singularDualDirections C K₀)
    (huj_ns : ∀ j, u ∉ Convex.singularDualDirections C (Kseq j)) :
    Tendsto (fun j ↦ revRadialGaussMap (Kseq j) u) atTop (𝓝 (revRadialGaussMap K₀ u)) := by
  have : Nontrivial E := by
    obtain ⟨x, hx⟩ := hK₀.nonempty
    exact ⟨⟨x, 0, fun h0 ↦ hK₀.zero_notMem (h0 ▸ hx)⟩⟩
  obtain ⟨e₀, _, _, hne₀_intP⟩ :=
    Convex.exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
  have hconv_cap : Convex.TendstoPseudoCone C e₀ Kseq K₀ :=
    (tendstoPseudoConeBall_iff_tendstoPseudoCone (v := e₀) hne₀_intP hKseq hK₀).mp hconv
  let x₀ : E := Convex.revSphericalImageMap K₀ u
  let xseq : ℕ → E := fun j ↦ Convex.revSphericalImageMap (Kseq j) u
  have hx₀_mem := Convex.revSphericalImageMap_mem hK₀ hu_om
  have hx₀_K₀ : x₀ ∈ K₀ := hK₀.isClosed.closure_eq ▸ frontier_subset_closure hx₀_mem.1
  have hx₀_ne : x₀ ≠ 0 := revSphericalImageMap_ne_zero hK₀ hu_om
  obtain ⟨t_cap, _, _, _, _⟩ := hconv_cap
  obtain ⟨t_b, _, hball_seq, hball_0, hball_lim⟩ := hconv
  set t₀ : ℝ := max (max t_b (‖x₀‖ + 1)) (max t_cap 2)
  have ht₀_b : t_b ≤ t₀ := (le_max_left _ _).trans (le_max_left _ _)
  have ht₀_norm : ‖x₀‖ < t₀ := by
    have : ‖x₀‖ + 1 ≤ t₀ := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hball_lim_t₀ : Tendsto
      (fun j ↦ hausdorffDist (Kseq j ∩ Metric.closedBall (0 : E) t₀)
        (K₀ ∩ Metric.closedBall (0 : E) t₀))
      atTop (nhds 0) := hball_lim t₀ ht₀_b
  have hfin_t₀ : ∀ j, hausdorffEDist (Kseq j ∩ Metric.closedBall (0 : E) t₀)
      (K₀ ∩ Metric.closedBall (0 : E) t₀) ≠ ⊤ := fun j ↦
    hausdorffEDist_ne_top_of_nonempty_of_bounded
      ((hball_seq j).mono (Set.inter_subset_inter_right _
        (Metric.closedBall_subset_closedBall ht₀_b)))
      (hball_0.mono (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall ht₀_b)))
      (isBounded_closedBall.subset Set.inter_subset_right)
      (isBounded_closedBall.subset Set.inter_subset_right)
  have hinner_u_cont : Continuous (fun y : E ↦ ⟪y, u.1⟫) := continuous_id.inner continuous_const
  have hmax_ex : ∀ j, ∃ y ∈ Kseq j ∩ Metric.closedBall (0 : E) t₀,
      ∀ z ∈ Kseq j ∩ Metric.closedBall (0 : E) t₀, ⟪z, u.1⟫ ≤ ⟪y, u.1⟫ := fun j ↦ by
    have hcpt : IsCompact (Kseq j ∩ Metric.closedBall (0 : E) t₀) :=
      (isCompact_closedBall 0 t₀).of_isClosed_subset
        ((hKseq j).isClosed.inter isClosed_closedBall) Set.inter_subset_right
    have hne : (Kseq j ∩ Metric.closedBall (0 : E) t₀).Nonempty :=
      (hball_seq j).mono (Set.inter_subset_inter_right _
        (Metric.closedBall_subset_closedBall ht₀_b))
    obtain ⟨y, hy_mem, hy_max⟩ := hcpt.exists_isMaxOn hne hinner_u_cont.continuousOn
    exact ⟨y, hy_mem, fun z hz ↦ hy_max hz⟩
  choose yMax hyMax_mem hyMax_max using hmax_ex
  let yseq : ℕ → E := fun j ↦ if ‖xseq j‖ ≤ t₀ then xseq j else yMax j
  have hyseq_mem : ∀ j, yseq j ∈ Kseq j ∩ Metric.closedBall (0 : E) t₀ := fun j ↦ by
    dsimp [yseq]
    split_ifs with hnorm
    · have hmem := Convex.revSphericalImageMap_mem (hKseq j) hu_om
      have hxK : xseq j ∈ Kseq j :=
        (hKseq j).isClosed.closure_eq ▸ frontier_subset_closure hmem.1
      exact ⟨hxK, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hnorm)⟩
    · exact hyMax_mem j
  have hyseq_max : ∀ j, ∀ z ∈ Kseq j ∩ Metric.closedBall (0 : E) t₀, ⟪z, u.1⟫ ≤ ⟪yseq j, u.1⟫ := by
    intro j z hz; dsimp [yseq]; split_ifs with hnorm
    · have hmem := Convex.revSphericalImageMap_mem (hKseq j) hu_om
      obtain ⟨w, hw, hx_eq⟩ := hmem.2
      rw [mem_singleton_iff] at hw
      have hsup : Convex.pseudoSupportFun (Kseq j) u.1 = ⟪xseq j, u.1⟫ := hw ▸ hx_eq.symm
      rw [← hsup, real_inner_comm]
      exact Convex.inner_le_pseudoSupportFun (hKseq j).subset (interior_subset hu_om) hz.1
    · exact hyMax_max j z hz
  have hsubseq_eq : ∀ {φ : ℕ → ℕ} {x : E}, StrictMono φ → Tendsto (yseq ∘ φ) atTop (𝓝 x) →
      x = x₀ := by
    intro φ x hφ_mono hx_lim
    have hx_mem_B₀ : x ∈ K₀ ∩ Metric.closedBall (0 : E) t₀ := by
      have hcl : IsClosed (K₀ ∩ Metric.closedBall (0 : E) t₀) :=
        hK₀.isClosed.inter isClosed_closedBall
      rw [hcl.mem_iff_infDist_zero
        (hball_0.mono (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall ht₀_b)))]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) infDist_nonneg
      rw [zero_add]
      have hev1 := (Metric.tendsto_nhds.mp hx_lim) (ε / 2) (half_pos hε)
      have hev2 := (Metric.tendsto_nhds.mp (hball_lim_t₀.comp hφ_mono.tendsto_atTop))
        (ε / 2) (half_pos hε)
      obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
      have hd : hausdorffDist (Kseq (φ k) ∩ Metric.closedBall (0 : E) t₀)
          (K₀ ∩ Metric.closedBall (0 : E) t₀) < ε / 2 := by
        simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hk2
      obtain ⟨w, hw, hxw⟩ := exists_dist_lt_of_hausdorffDist_lt (hyseq_mem (φ k)) hd (hfin_t₀ (φ k))
      refine (infDist_le_dist_of_mem hw).trans ?_
      calc dist x w ≤ dist x (yseq (φ k)) + dist (yseq (φ k)) w := dist_triangle _ _ _
        _ = dist (yseq (φ k)) x + dist (yseq (φ k)) w := by rw [dist_comm]
        _ ≤ ε / 2 + ε / 2 := add_le_add hk1.le hxw.le
        _ = ε := add_halves ε
    have hx_max : ⟪x₀, u.1⟫ ≤ ⟪x, u.1⟫ := by
      have hx₀_B : x₀ ∈ K₀ ∩ Metric.closedBall (0 : E) t₀ :=
        ⟨hx₀_K₀, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using ht₀_norm.le)⟩
      have hex : ∀ j, ∃ z ∈ Kseq j ∩ Metric.closedBall (0 : E) t₀,
          dist z x₀ < hausdorffDist (Kseq j ∩ Metric.closedBall (0 : E) t₀)
            (K₀ ∩ Metric.closedBall (0 : E) t₀) + ((j : ℝ) + 1)⁻¹ := fun j ↦
        exists_dist_lt_of_hausdorffDist_lt' hx₀_B
          (lt_add_of_pos_right _ (by positivity)) (hfin_t₀ j)
      choose zseq hzseq_mem hzseq_dist using hex
      have hz_lim : Tendsto (zseq ∘ φ) atTop (𝓝 x₀) := by
        refine tendsto_iff_dist_tendsto_zero.mpr ?_
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hzseq_dist (φ k)).le) ?_
        have h2 : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
        simpa using (hball_lim_t₀.comp hφ_mono.tendsto_atTop).add h2
      have hinner_le : ∀ k, ⟪zseq (φ k), u.1⟫ ≤ ⟪yseq (φ k), u.1⟫ := fun k ↦
        hyseq_max (φ k) (zseq (φ k)) (hzseq_mem (φ k))
      exact le_of_tendsto_of_tendsto (hinner_u_cont.continuousAt.tendsto.comp hz_lim)
        (hinner_u_cont.continuousAt.tendsto.comp hx_lim) (Eventually.of_forall hinner_le)
    have hx_sup : ⟪x, u.1⟫ = Convex.pseudoSupportFun K₀ u.1 := by
      have hle1 : ⟪x, u.1⟫ ≤ Convex.pseudoSupportFun K₀ u.1 := by
        rw [real_inner_comm]
        exact Convex.inner_le_pseudoSupportFun hK₀.subset (interior_subset hu_om) hx_mem_B₀.1
      have hx₀_sup : ⟪x₀, u.1⟫ = Convex.pseudoSupportFun K₀ u.1 := by
        obtain ⟨w, hw, heq⟩ := hx₀_mem.2
        rw [mem_singleton_iff] at hw; exact hw ▸ heq
      linarith
    have hx_fr : x ∈ frontier K₀ := by
      refine ⟨subset_closure hx_mem_B₀.1, fun hx_int ↦ ?_⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx_int)
      have hpert : x + (r / 2) • u.1 ∈ K₀ := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hr).le, norm_eq_of_mem_sphere u, mul_one]
        exact half_lt_self hr
      have hle := Convex.inner_le_pseudoSupportFun hK₀.subset (interior_subset hu_om) hpert
      rw [real_inner_comm, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere u, one_pow, mul_one, hx_sup] at hle
      linarith
    exact Convex.eq_revSphericalImageMap_of_mem hK₀ ⟨hu_om, hu₀_ns⟩ ⟨hx_fr, u, rfl, hx_sup⟩
  have hy_tend : Tendsto yseq atTop (𝓝 x₀) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfre : ∃ᶠ j in atTop, ε ≤ dist (yseq j) x₀ := Filter.frequently_atTop.mpr hfreq
    obtain ⟨φ, hφ_mono, hφ_sep⟩ := extraction_of_frequently_atTop hfre
    have hφ_mem : ∀ k, yseq (φ k) ∈ Metric.closedBall (0 : E) t₀ := fun k ↦ (hyseq_mem (φ k)).2
    obtain ⟨x, _, ψ, hψ_mono, hψ_lim⟩ := (isCompact_closedBall (0 : E) t₀).tendsto_subseq hφ_mem
    have hx_eq := hsubseq_eq (hφ_mono.comp hψ_mono) hψ_lim
    rw [hx_eq, Metric.tendsto_atTop] at hψ_lim
    obtain ⟨k, hk⟩ := hψ_lim ε hε
    exact (hφ_sep (ψ k)).not_gt (hk k le_rfl)
  have hxseq_ev : ∀ᶠ j in atTop, xseq j = yseq j := by
    have hev_norm : ∀ᶠ j in atTop, ‖yseq j‖ < t₀ :=
      (continuous_norm.continuousAt.tendsto.comp hy_tend).eventually (gt_mem_nhds ht₀_norm)
    filter_upwards [hev_norm] with j hj_norm
    dsimp [yseq]; split_ifs with hx_le
    · rfl
    · exfalso
      have hy_lt : ‖yMax j‖ < t₀ := by simpa [yseq, hx_le] using hj_norm
      have hy_K : yMax j ∈ Kseq j := (hyMax_mem j).1
      have hy_glob : ∀ z ∈ Kseq j, ⟪z, u.1⟫ ≤ ⟪yMax j, u.1⟫ := fun z hz ↦ by
        by_cases hzeq : z = yMax j
        · simp [hzeq]
        have hpos_d : 0 < ‖z - yMax j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzeq)
        set s : ℝ := min 1 ((t₀ - ‖yMax j‖) / (2 * ‖z - yMax j‖))
        have hs_pos : 0 < s := lt_min zero_lt_one (div_pos (sub_pos.mpr hy_lt) (by positivity))
        let w : E := (1 - s) • yMax j + s • z
        have hw_K : w ∈ Kseq j :=
          (hKseq j).convex hy_K hz
            (by linarith [min_le_left 1 ((t₀ - ‖yMax j‖) / (2 * ‖z - yMax j‖))])
            hs_pos.le (by ring)
        have hw_ball : w ∈ Metric.closedBall (0 : E) t₀ := by
          rw [Metric.mem_closedBall, dist_zero_right,
            show w = yMax j + s • (z - yMax j) by dsimp [w]; module]
          have hnorm_s : s * ‖z - yMax j‖ ≤ (t₀ - ‖yMax j‖) / 2 :=
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos_d.le).trans_eq
              (by field_simp [hpos_d.ne'])
          calc ‖yMax j + s • (z - yMax j)‖
              ≤ ‖yMax j‖ + ‖s • (z - yMax j)‖ := norm_add_le _ _
            _ = ‖yMax j‖ + s * ‖z - yMax j‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
            _ ≤ ‖yMax j‖ + (t₀ - ‖yMax j‖) / 2 := add_le_add_right hnorm_s _
            _ ≤ t₀ := by linarith
        have hle := hyMax_max j w ⟨hw_K, hw_ball⟩
        have hw_in : ⟪w, u.1⟫ = (1 - s) * ⟪yMax j, u.1⟫ + s * ⟪z, u.1⟫ := by
          dsimp [w]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        rw [hw_in] at hle; nlinarith
      have hy_sup : ⟪yMax j, u.1⟫ = Convex.pseudoSupportFun (Kseq j) u.1 := by
        refine le_antisymm ?_ ?_
        · rw [real_inner_comm]
          exact Convex.inner_le_pseudoSupportFun (hKseq j).subset (interior_subset hu_om) hy_K
        · rw [Convex.pseudoSupportFun_le_iff (hKseq j).nonempty (hKseq j).subset
              (interior_subset hu_om)]
          intro z hz; rw [real_inner_comm]; exact hy_glob z hz
      have hy_fr : yMax j ∈ frontier (Kseq j) := by
        refine ⟨subset_closure hy_K, fun hy_int ↦ ?_⟩
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy_int)
        have hpert : yMax j + (r / 2) • u.1 ∈ Kseq j := interior_subset <| hball <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (half_pos hr).le, norm_eq_of_mem_sphere u, mul_one]
          exact half_lt_self hr
        have hle := hy_glob _ hpert
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere u, one_pow, mul_one] at hle
        linarith
      have heq_x := Convex.eq_revSphericalImageMap_of_mem (hKseq j) ⟨hu_om, huj_ns j⟩
        ⟨hy_fr, u, rfl, hy_sup⟩
      exact hx_le (by
        change ‖Convex.revSphericalImageMap (Kseq j) u‖ ≤ t₀; rw [← heq_x]; exact hy_lt.le)
  have hxseq_tend : Tendsto xseq atTop (𝓝 x₀) :=
    hy_tend.congr' (Eventually.mono hxseq_ev fun _ h ↦ h.symm)
  have hunit_cont : ContinuousAt (fun x : E ↦ ‖x‖⁻¹ • x) x₀ :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx₀_ne)).smul continuousAt_id
  have hcoe_tend : Tendsto (fun j ↦ (revRadialGaussMap (Kseq j) u : E)) atTop
      (𝓝 (revRadialGaussMap K₀ u : E)) := by
    rw [coe_revRadialGaussMap_of_mem_omegaDualCone hK₀ hu_om]
    refine (hunit_cont.tendsto.comp hxseq_tend).congr fun j ↦ ?_
    exact (coe_revRadialGaussMap_of_mem_omegaDualCone (hKseq j) hu_om).symm
  exact IsInducing.subtypeVal.tendsto_nhds_iff.mpr hcoe_tend

end PseudoConeConvergenceAndGaussLimit

/-! ### Section 4: Full Gauss image transport theorem and non-vacuity -/

section GaussImageTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Gauss image measure transport for pseudo-cones**:
Let `C ⊂ E` be a salient proper cone with nonempty interior in a finite-dimensional Euclidean
space `E` with `2 ≤ finrank ℝ E`. Let `μ` be a Borel probability measure on `Ω_{C°}` that
vanishes on subsets of Hausdorff dimension at most `finrank ℝ E - 2`, and let `ν` be any Borel
probability measure on `Ω_C`. Then there exists a `C`-pseudo-cone `K` with `pseudoConeDist K = 1`
such that `revRadialGaussMap K u.1 ∈ Ω_C` holds `μ`-almost everywhere and
`Measure.map (revRadialGaussMapWithin C K hω) μ = ν`. -/
theorem gauss_image_transport_pseudoCone [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) (hdim : 2 ≤ Module.finrank ℝ E)
    (μ : Measure (Convex.omegaDualCone C)) [IsProbabilityMeasure μ]
    (hμ_dim : ∀ s : Set (Convex.omegaDualCone C),
      dimH s ≤ ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) → μ s = 0)
    (ν : Measure (Convex.omegaCone C)) [IsProbabilityMeasure ν] :
    ∃ K : Set E, Convex.IsCPseudoCone C K ∧ Convex.pseudoConeDist K = 1 ∧
      (∀ᵐ u ∂μ, revRadialGaussMap K u.1 ∈ Convex.omegaCone C) ∧
      ∀ hω : (Convex.omegaCone C).Nonempty,
        Measure.map (revRadialGaussMapWithin C K hω) μ = ν := by
  classical
  have : Nontrivial E := nontrivial_of_two_le_finrank_here hdim
  have : LocallyCompactSpace ↥(Convex.omegaCone C) :=
    (Convex.isOpen_omegaCone C).locallyCompactSpace
  have : SigmaCompactSpace ↥(Convex.omegaCone C) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  let exh : CompactExhaustion ↥(Convex.omegaCone C) :=
    CompactExhaustion.choice ↥(Convex.omegaCone C)
  have hν_lim : Tendsto (fun j ↦ ν (exh j)) atTop (𝓝 (ν univ)) :=
    tendsto_measure_iUnion_atTop (fun _ _ h ↦ exh.subset h) |>.trans (by rw [exh.iUnion_eq])
  rw [measure_univ] at hν_lim
  obtain ⟨j₀, hj₀⟩ :=
    (hν_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))).exists
  let η : ℕ → Set (Convex.omegaCone C) := fun j ↦ exh (j + j₀)
  have hη_cpt : ∀ j, IsCompact (η j) := fun j ↦ exh.isCompact (j + j₀)
  have hη_mono : Monotone η := fun _ _ h ↦ exh.subset (Nat.add_le_add_right h j₀)
  have hη_iUnion : ⋃ j, η j = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exh.exists_mem x
    exact ⟨n, exh.subset (Nat.le_add_right n j₀) hn⟩
  have hη_pos : ∀ j, 0 < ν (η j) := fun j ↦ by
    have h1 : (1 / 2 : ℝ≥0∞) < ν (η 0) := by simpa [η] using hj₀
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 2) h1.le).trans_le
      (measure_mono (hη_mono (Nat.zero_le j)))
  have hη_ne_top : ∀ j, ν (η j) ≠ ⊤ := fun j ↦ measure_ne_top ν (η j)
  let νseq : ℕ → Measure (Convex.omegaCone C) := fun j ↦ (ν (η j))⁻¹ • ν.restrict (η j)
  have hνseq_prob : ∀ j, IsProbabilityMeasure (νseq j) := fun j ↦
    ⟨by simp [νseq, ENNReal.inv_mul_cancel (hη_pos j).ne' (hη_ne_top j)]⟩
  have hνseq_conc : ∀ j, (νseq j) (η j)ᶜ = 0 := fun j ↦ by
    simp [νseq, Measure.restrict_apply (hη_cpt j).isClosed.measurableSet.compl]
  have hstep : ∀ j : ℕ, ∃ K : Set E, Convex.IsCPseudoCone C K ∧ Convex.pseudoConeDist K = 1 ∧
      (∀ᵐ u ∂μ, revRadialGaussMap K u.1 ∈ Convex.omegaCone C) ∧
      Measure.map (revRadialGaussMapWithin C K (nonempty_omegaCone_of_interior_nonempty hint)) μ =
        νseq j := fun j ↦ by
    have := hνseq_prob j
    obtain ⟨K, hK, hK_dist, hae, hmap⟩ :=
      exists_pseudoCone_map_revRadialGaussMap_of_compact_support hsal hint hdim μ hμ_dim
        (νseq j) (hη_cpt j) (hνseq_conc j)
    exact ⟨K, hK, hK_dist, hae, hmap (nonempty_omegaCone_of_interior_nonempty hint)⟩
  choose Kseq hKseq hKseq_dist hKseq_ae hKseq_map using hstep
  obtain ⟨e₀, _, _, hne₀_intP⟩ :=
    Convex.exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
  obtain ⟨K₀, φ, hK₀, hφ_mono, hφ_conv⟩ :=
    Convex.pseudoCone_blaschke_selection (v := e₀) hne₀_intP
      hKseq zero_lt_one (fun j ↦ (hKseq_dist j).ge) (fun j ↦ (hKseq_dist j).le)
  have hφ_ball : TendstoPseudoConeBall (Kseq ∘ φ) K₀ :=
    (tendstoPseudoConeBall_iff_tendstoPseudoCone (v := e₀) hne₀_intP
      (fun k ↦ hKseq (φ k)) hK₀).mpr hφ_conv
  have hK₀_dist : Convex.pseudoConeDist K₀ = 1 := by
    obtain ⟨t_b, _, hball_seq, hball_0, hball_lim⟩ := hφ_ball
    have hmin_seq : ∀ k, ∃ x ∈ Kseq (φ k), ‖x‖ = 1 := fun k ↦ by
      obtain ⟨x, hx, hnorm, _⟩ := (hKseq (φ k)).isPseudoCone.exists_norm_eq_pseudoConeDist
      exact ⟨x, hx, hnorm.trans (hKseq_dist (φ k))⟩
    choose xMin hxMin_mem hxMin_norm using hmin_seq
    set t₁ : ℝ := max t_b 1
    have ht₁_b : t_b ≤ t₁ := le_max_left _ _
    have hfin₁ : ∀ k, hausdorffEDist ((Kseq ∘ φ) k ∩ Metric.closedBall (0 : E) t₁)
        (K₀ ∩ Metric.closedBall (0 : E) t₁) ≠ ⊤ := fun k ↦
      hausdorffEDist_ne_top_of_nonempty_of_bounded
        ((hball_seq k).mono
          (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall ht₁_b)))
        (hball_0.mono
          (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall ht₁_b)))
        (isBounded_closedBall.subset Set.inter_subset_right)
        (isBounded_closedBall.subset Set.inter_subset_right)
    have hxMin_ball : ∀ k, xMin k ∈ (Kseq ∘ φ) k ∩ Metric.closedBall (0 : E) t₁ := fun k ↦
      ⟨hxMin_mem k, Metric.mem_closedBall.mpr
        (by rw [dist_zero_right, hxMin_norm k]; exact le_max_right _ _)⟩
    have hle1 : Convex.pseudoConeDist K₀ ≤ 1 := by
      obtain ⟨x₀, _, ψ, hψ_mono, hx₀_lim⟩ :=
        (isCompact_closedBall (0 : E) t₁).tendsto_subseq fun k ↦ (hxMin_ball k).2
      have hx₀_K₀ : x₀ ∈ K₀ ∩ Metric.closedBall (0 : E) t₁ := by
        have hcl : IsClosed (K₀ ∩ Metric.closedBall (0 : E) t₁) :=
          hK₀.isClosed.inter isClosed_closedBall
        rw [hcl.mem_iff_infDist_zero (hball_0.mono
          (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall ht₁_b)))]
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) infDist_nonneg
        rw [zero_add]
        have hev1 := (Metric.tendsto_nhds.mp hx₀_lim) (ε / 2) (half_pos hε)
        have hev2 := (Metric.tendsto_nhds.mp ((hball_lim t₁ ht₁_b).comp hψ_mono.tendsto_atTop))
          (ε / 2) (half_pos hε)
        obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
        have hd : hausdorffDist ((Kseq ∘ φ) (ψ m) ∩ Metric.closedBall (0 : E) t₁)
            (K₀ ∩ Metric.closedBall (0 : E) t₁) < ε / 2 := by
          simpa [Real.dist_eq, abs_of_nonneg hausdorffDist_nonneg] using hm2
        obtain ⟨w, hw, hxw⟩ :=
          exists_dist_lt_of_hausdorffDist_lt (hxMin_ball (ψ m)) hd (hfin₁ (ψ m))
        refine (infDist_le_dist_of_mem hw).trans ?_
        calc dist x₀ w ≤ dist x₀ (xMin (ψ m)) + dist (xMin (ψ m)) w := dist_triangle _ _ _
          _ = dist (xMin (ψ m)) x₀ + dist (xMin (ψ m)) w := by rw [dist_comm]
          _ ≤ ε / 2 + ε / 2 := add_le_add hm1.le hxw.le
          _ = ε := add_halves ε
      have hnorm_x₀ : ‖x₀‖ = 1 := by
        have h1 : Tendsto (fun m ↦ ‖xMin (ψ m)‖) atTop (𝓝 ‖x₀‖) :=
          continuous_norm.continuousAt.tendsto.comp hx₀_lim
        exact tendsto_nhds_unique h1 (by simp [hxMin_norm])
      exact (Convex.pseudoConeDist_le_norm hx₀_K₀.1).trans_eq hnorm_x₀
    have hge1 : 1 ≤ Convex.pseudoConeDist K₀ := by
      obtain ⟨y₀, hy₀_K₀, hy₀_norm, _⟩ := hK₀.isPseudoCone.exists_norm_eq_pseudoConeDist
      set t₂ : ℝ := max t_b (‖y₀‖ + 1)
      have ht₂_b : t_b ≤ t₂ := le_max_left _ _
      have hy₀_B : y₀ ∈ K₀ ∩ Metric.closedBall (0 : E) t₂ :=
        ⟨hy₀_K₀, Metric.mem_closedBall.mpr (by
          rw [dist_zero_right]; linarith [le_max_right t_b (‖y₀‖ + 1)])⟩
      have hfin₂ : ∀ k, hausdorffEDist ((Kseq ∘ φ) k ∩ Metric.closedBall (0 : E) t₂)
          (K₀ ∩ Metric.closedBall (0 : E) t₂) ≠ ⊤ := fun k ↦
        hausdorffEDist_ne_top_of_nonempty_of_bounded
          ((hball_seq k).mono
            (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall ht₂_b)))
          (hball_0.mono
            (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall ht₂_b)))
          (isBounded_closedBall.subset Set.inter_subset_right)
          (isBounded_closedBall.subset Set.inter_subset_right)
      have hex : ∀ k, ∃ z ∈ (Kseq ∘ φ) k ∩ Metric.closedBall (0 : E) t₂,
          dist z y₀ < hausdorffDist ((Kseq ∘ φ) k ∩ Metric.closedBall (0 : E) t₂)
            (K₀ ∩ Metric.closedBall (0 : E) t₂) + ((k : ℝ) + 1)⁻¹ := fun k ↦
        exists_dist_lt_of_hausdorffDist_lt' hy₀_B (lt_add_of_pos_right _ (by positivity)) (hfin₂ k)
      choose zseq hzseq_mem hzseq_dist using hex
      have hz_lim : Tendsto zseq atTop (𝓝 y₀) := by
        refine tendsto_iff_dist_tendsto_zero.mpr ?_
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hzseq_dist k).le) ?_
        have h2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (hball_lim t₂ ht₂_b).add h2
      have hge_z : ∀ k, 1 ≤ ‖zseq k‖ := fun k ↦ by
        rw [← hKseq_dist (φ k)]
        exact Convex.pseudoConeDist_le_norm (hzseq_mem k).1
      have hle_y₀ : 1 ≤ ‖y₀‖ :=
        ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp hz_lim)
          (Eventually.of_forall hge_z)
      exact hy₀_norm ▸ hle_y₀
    exact le_antisymm hle1 hge1
  have hμ_sing_all : ∀ᵐ u ∂μ, u.1 ∉ Convex.singularDualDirections C K₀ ∧
      ∀ k, u.1 ∉ Convex.singularDualDirections C (Kseq (φ k)) := by
    rw [eventually_and]
    refine ⟨measure_eq_zero_iff_ae_notMem.mp
        (null_preimage_singularDualDirections_of_dimH hsal hint hdim hμ_dim hK₀), ?_⟩
    rw [ae_all_iff]
    intro k
    exact measure_eq_zero_iff_ae_notMem.mp
      (null_preimage_singularDualDirections_of_dimH hsal hint hdim hμ_dim (hKseq (φ k)))
  have hae_tend : ∀ᵐ u ∂μ,
      Tendsto (fun k ↦ revRadialGaussMapSphere C (Kseq (φ k)) u) atTop
        (𝓝 (revRadialGaussMapSphere C K₀ u)) := by
    filter_upwards [hμ_sing_all] with u ⟨hu₀, huk⟩
    exact tendsto_revRadialGaussMap_of_tendstoPseudoCone hsal hint (fun k ↦ hKseq (φ k)) hK₀
      hφ_ball u.2 hu₀ huk
  have hsphere_K₀_ae : AEMeasurable (revRadialGaussMapSphere C K₀) μ :=
    aemeasurable_revRadialGaussMapSphere hsal hint hdim hμ_dim hK₀
  have hsphere_Kφ_ae : ∀ k, AEMeasurable (revRadialGaussMapSphere C (Kseq (φ k))) μ := fun k ↦
    aemeasurable_revRadialGaussMapSphere hsal hint hdim hμ_dim (hKseq (φ k))
  have hint_eq_sphere : ∀ g : Metric.sphere (0 : E) 1 →ᵇ ℝ,
      ∫ v, g v ∂Measure.map (revRadialGaussMapSphere C K₀) μ =
        ∫ v, g v ∂Measure.map Subtype.val ν := by
    intro g
    have hLHS_lim : Tendsto (fun k ↦ ∫ u, g (revRadialGaussMapSphere C (Kseq (φ k)) u) ∂μ) atTop
        (𝓝 (∫ u, g (revRadialGaussMapSphere C K₀ u) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
        (fun k ↦ (g.continuous.measurable.comp_aemeasurable
          (hsphere_Kφ_ae k)).aestronglyMeasurable)
        (integrable_const ‖g‖)
        (fun k ↦ Eventually.of_forall fun u ↦ by
          simpa [Real.norm_eq_abs] using g.norm_coe_le_norm _)
        ?_
      filter_upwards [hae_tend] with u hu
      exact g.continuous.continuousAt.tendsto.comp hu
    have hLHS_eq : ∀ k, ∫ u, g (revRadialGaussMapSphere C (Kseq (φ k)) u) ∂μ =
        ∫ v, g v ∂Measure.map (revRadialGaussMapSphere C (Kseq (φ k))) μ := fun k ↦
      (integral_map (hsphere_Kφ_ae k) g.continuous.aestronglyMeasurable).symm
    have hLHS_eq₀ : ∫ u, g (revRadialGaussMapSphere C K₀ u) ∂μ =
        ∫ v, g v ∂Measure.map (revRadialGaussMapSphere C K₀) μ :=
      (integral_map hsphere_K₀_ae g.continuous.aestronglyMeasurable).symm
    have hmap_k : ∀ k, Measure.map (revRadialGaussMapSphere C (Kseq (φ k))) μ =
        (νseq (φ k)).map Subtype.val := fun k ↦ by
      have hω_ne := nonempty_omegaCone_of_interior_nonempty hint
      have hwithin_ae_k : AEMeasurable (revRadialGaussMapWithin C (Kseq (φ k)) hω_ne) μ := by
        have hcomp_out : restrictSphereToOmega C hω_ne ∘
            revRadialGaussMapSphere C (Kseq (φ k)) =ᵐ[μ]
            revRadialGaussMapWithin C (Kseq (φ k)) hω_ne := by
          filter_upwards [hKseq_ae (φ k)] with u hu
          simp [restrictSphereToOmega, revRadialGaussMapSphere, revRadialGaussMapWithin, hu]
        exact ((measurable_restrictSphereToOmega C hω_ne).comp_aemeasurable
          (hsphere_Kφ_ae k)).congr hcomp_out
      have hcomp : ((Subtype.val : Convex.omegaCone C → Metric.sphere (0 : E) 1) ∘
          revRadialGaussMapWithin C (Kseq (φ k)) hω_ne) =ᵐ[μ]
          revRadialGaussMapSphere C (Kseq (φ k)) := by
        filter_upwards [hKseq_ae (φ k)] with u hu
        simp [revRadialGaussMapWithin, hu, revRadialGaussMapSphere]
      rw [← Measure.map_congr hcomp,
        ← AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable hwithin_ae_k,
        hKseq_map (φ k)]
    have hRHS_lim : Tendsto (fun k ↦ ∫ v, g v ∂(νseq (φ k)).map Subtype.val) atTop
        (𝓝 (∫ v, g v ∂ν.map Subtype.val)) := by
      have h2 : Tendsto (fun j ↦ ν (exh j)) atTop (𝓝 1) := hν_lim
      have h1 : Tendsto (fun j ↦ ν (η j)) atTop (𝓝 1) := h2.comp (tendsto_add_atTop_nat j₀)
      have h1' : Tendsto (fun k ↦ ν (η (φ k))) atTop (𝓝 1) := h1.comp hφ_mono.tendsto_atTop
      have hmass_lim : Tendsto (fun k ↦ (ν (η (φ k))).toReal) atTop (𝓝 1) :=
        ((ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h1').trans (by simp)
      have hlim_ind : Tendsto
          (fun k ↦ ∫ v, (η (φ k)).indicator (fun v : Convex.omegaCone C ↦ g v.1) v ∂ν)
          atTop (𝓝 (∫ v, g v.1 ∂ν)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
          (fun k ↦ (g.continuous.comp
            continuous_subtype_val).measurable.aestronglyMeasurable.indicator
            (hη_cpt (φ k)).isClosed.measurableSet)
          (integrable_const ‖g‖) (fun k ↦ Eventually.of_forall fun v ↦ by
            rw [norm_indicator_eq_indicator_norm]
            by_cases hv : v ∈ η (φ k)
            · simp only [Set.indicator_of_mem hv, Real.norm_eq_abs]; exact g.norm_coe_le_norm v.1
            · simp [hv]) (Eventually.of_forall fun v ↦ ?_)
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hη_iUnion.symm ▸ mem_univ v)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop j] with k hk
        simp [hη_mono (hk.trans (hφ_mono.id_le k)) hj]
      have hint_g_lim : Tendsto (fun k ↦ ∫ v in η (φ k), g v.1 ∂ν) atTop (𝓝 (∫ v, g v.1 ∂ν)) :=
        hlim_ind.congr fun k ↦ integral_indicator (hη_cpt (φ k)).isClosed.measurableSet
      have hRHS_eq : ∀ k, ∫ v, g v ∂(νseq (φ k)).map Subtype.val =
          ((ν (η (φ k))).toReal)⁻¹ * ∫ v in η (φ k), g v.1 ∂ν := fun k ↦ by
        rw [integral_map measurable_subtype_coe.aemeasurable g.continuous.aestronglyMeasurable]
        simp only [νseq, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
      rw [integral_map measurable_subtype_coe.aemeasurable g.continuous.aestronglyMeasurable]
      have hprod := (hmass_lim.inv₀ one_ne_zero).mul hint_g_lim
      rw [inv_one, one_mul] at hprod
      exact hprod.congr fun k ↦ (hRHS_eq k).symm
    rw [← hLHS_eq₀]
    exact tendsto_nhds_unique
      (hLHS_lim.congr fun k ↦ by rw [hLHS_eq k, hmap_k k]) hRHS_lim
  have hsphere_map : Measure.map (revRadialGaussMapSphere C K₀) μ = ν.map Subtype.val :=
    ext_of_forall_integral_eq_of_IsFiniteMeasure hint_eq_sphere
  have hω₀ := nonempty_omegaCone_of_interior_nonempty hint
  obtain ⟨hae₀, _, _⟩ :=
    map_revRadialGaussMapWithin_eq_of_map_sphere hω₀ hsphere_K₀_ae hsphere_map
  refine ⟨K₀, hK₀, hK₀_dist, hae₀, fun hω ↦ ?_⟩
  exact (map_revRadialGaussMapWithin_eq_of_map_sphere hω hsphere_K₀_ae hsphere_map).2.2

/-- **Sphere-level transport formulation** of `gauss_image_transport_pseudoCone`. -/
theorem gauss_image_transport_pseudoCone_sphere [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) (hdim : 2 ≤ Module.finrank ℝ E)
    (μ : Measure (Convex.omegaDualCone C)) [IsProbabilityMeasure μ]
    (hμ_dim : ∀ s : Set (Convex.omegaDualCone C),
      dimH s ≤ ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) → μ s = 0)
    (ν : Measure (Convex.omegaCone C)) [IsProbabilityMeasure ν] :
    ∃ K : Set E, Convex.IsCPseudoCone C K ∧ Convex.pseudoConeDist K = 1 ∧
      Measure.map (revRadialGaussMapSphere C K) μ = ν.map Subtype.val := by
  have : Nontrivial E := nontrivial_of_two_le_finrank_here hdim
  obtain ⟨K, hK, hK_dist, hae, hmap⟩ :=
    gauss_image_transport_pseudoCone hsal hint hdim μ hμ_dim ν
  have hω := nonempty_omegaCone_of_interior_nonempty hint
  have hcomp : ((Subtype.val : Convex.omegaCone C → Metric.sphere (0 : E) 1) ∘
      revRadialGaussMapWithin C K hω) =ᵐ[μ] revRadialGaussMapSphere C K := by
    filter_upwards [hae] with u hu
    simp [revRadialGaussMapWithin, hu, revRadialGaussMapSphere]
  have hsphere_ae : AEMeasurable (revRadialGaussMapSphere C K) μ :=
    aemeasurable_revRadialGaussMapSphere hsal hint hdim hμ_dim hK
  have hwithin_ae : AEMeasurable (revRadialGaussMapWithin C K hω) μ := by
    have hcomp_out : restrictSphereToOmega C hω ∘ revRadialGaussMapSphere C K =ᵐ[μ]
        revRadialGaussMapWithin C K hω := by
      filter_upwards [hae] with u hu
      simp [restrictSphereToOmega, revRadialGaussMapSphere, revRadialGaussMapWithin, hu]
    exact ((measurable_restrictSphereToOmega C hω).comp_aemeasurable hsphere_ae).congr hcomp_out
  refine ⟨K, hK, hK_dist, ?_⟩
  rw [← Measure.map_congr hcomp,
    ← AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable hwithin_ae,
    hmap hω]

end GaussImageTransport

/-! ### Section 5: Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityFinTwo

/-- **Joint intended-domain non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` (`n = 2 ≥ 2`)**. -/
theorem nonvacuity_gauss_image_transport_finTwo :
    let C := Convex.nonnegQuadrantFinTwo
    ∃ (μ : Measure (Convex.omegaDualCone C)) (ν : Measure (Convex.omegaCone C)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ s : Set (Convex.omegaDualCone C),
        dimH s ≤ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 2 : ℕ) : ℝ≥0∞) → μ s = 0) ∧
      ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
        Convex.IsCPseudoCone C K ∧ Convex.pseudoConeDist K = 1 ∧
        (∀ᵐ u ∂μ, revRadialGaussMap K u.1 ∈ Convex.omegaCone C) ∧
        ∀ hω : (Convex.omegaCone C).Nonempty,
          Measure.map (revRadialGaussMapWithin C K hω) μ = ν := by
  intro C
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by rw [finrank_euclideanSpace_fin]
  let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := Convex.negDiagUnitFinTwo
  have hu₀_om : u₀ ∈ Convex.omegaDualCone C := Convex.mem_omegaDualCone_negDiagUnitFinTwo
  let v₀_pt : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sqrt 2 / 2, Real.sqrt 2 / 2]
  have hv₀_norm : ‖v₀_pt‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : v₀_pt 0 = Real.sqrt 2 / 2 := rfl
    have h1 : v₀_pt 1 = Real.sqrt 2 / 2 := rfl
    rw [h0, h1, Real.norm_of_nonneg (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let v₀ : Convex.omegaCone C :=
    ⟨⟨v₀_pt, mem_sphere_zero_iff_norm.mpr hv₀_norm⟩, by
      rw [Convex.mem_omegaCone]
      let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ 0 < x 1}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
          (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
      exact interior_maximal
        (fun x (hx : x ∈ U) ↦ Convex.mem_nonnegQuadrantFinTwo.mpr ⟨hx.1.le, hx.2.le⟩)
        hU_open ⟨by change 0 < Real.sqrt 2 / 2; positivity,
          by change 0 < Real.sqrt 2 / 2; positivity⟩⟩
  let sphMeas : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
  let μ₀ : Measure (Convex.omegaDualCone C) := sphMeas.comap
    (Subtype.val : Convex.omegaDualCone C → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hemb := MeasurableEmbedding.subtype_coe (Convex.isOpen_omegaDualCone C).measurableSet
  have hμ₀_pos : 0 < μ₀ univ := by
    rw [hemb.comap_apply, image_univ, Subtype.range_coe]
    exact (Convex.isOpen_omegaDualCone C).measure_pos sphMeas ⟨u₀, hu₀_om⟩
  have hμ₀_ne_top : μ₀ univ ≠ ⊤ := by
    rw [hemb.comap_apply, image_univ, Subtype.range_coe]
    exact ne_top_of_le_ne_top (measure_ne_top sphMeas univ) (measure_mono (subset_univ _))
  let μ : Measure (Convex.omegaDualCone C) := (μ₀ univ)⁻¹ • μ₀
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by simp [μ, ENNReal.inv_mul_cancel hμ₀_pos.ne' hμ₀_ne_top]⟩
  have hμ_dim : ∀ s : Set (Convex.omegaDualCone C),
      dimH s ≤ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 2 : ℕ) : ℝ≥0∞) → μ s = 0 := by
    intro s hs_dim
    have hs_lt : dimH s < ((1 : ℝ≥0) : ℝ≥0∞) := by
      have : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 2 : ℕ) : ℝ≥0∞) = 0 := by
        rw [finrank_euclideanSpace_fin]; simp
      rw [this] at hs_dim; exact hs_dim.trans_lt (by norm_num)
    let S₁ := (Subtype.val : Convex.omegaDualCone C →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) '' s
    let S₂ := (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      EuclideanSpace ℝ (Fin 2)) '' S₁
    have hcoe2_lt : dimH S₂ < ((1 : ℝ≥0) : ℝ≥0∞) := by
      rwa [Isometry.dimH_image isometry_subtype_coe _, Isometry.dimH_image isometry_subtype_coe _]
    have hH1_zero : μH[(1 : ℝ≥0)] S₂ = 0 := hausdorffMeasure_of_dimH_lt hcoe2_lt
    have hHE_zero : μHE[(1 : ℕ)] S₂ = 0 := by
      rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure 1, smul_apply, smul_eq_mul]
      change (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) / 2 ^ 1) *
        μH[((1 : ℕ) : ℝ≥0)] S₂ = 0
      rw [Nat.cast_one]
      simpa using Or.inr hH1_zero
    have hsph_zero : sphMeas S₁ = 0 := by
      dsimp [sphMeas]
      rw [TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure,
        (MeasurableEmbedding.subtype_coe (Metric.isClosed_sphere
          (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1)).measurableSet).comap_apply,
        finrank_euclideanSpace_fin]
      exact hHE_zero
    have hμ₀_zero : μ₀ s = 0 := by dsimp [μ₀]; rw [hemb.comap_apply]; exact hsph_zero
    simp [μ, hμ₀_zero]
  let ν : Measure (Convex.omegaCone C) := Measure.dirac v₀
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  obtain ⟨K, hK, hK_dist, hae, hmap⟩ :=
    gauss_image_transport_pseudoCone Convex.salient_nonnegQuadrantFinTwo
      Convex.interior_nonnegQuadrantFinTwo_nonempty hdim μ hμ_dim ν
  exact ⟨μ, ν, hμ_prob, hν_prob, hμ_dim, K, hK, hK_dist, hae, hmap⟩

end NonVacuityFinTwo

end Papers.arxiv_2503_10449
end

