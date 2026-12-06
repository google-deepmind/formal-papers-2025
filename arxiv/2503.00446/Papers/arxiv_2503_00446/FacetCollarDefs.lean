module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Erokhovets, Elena Erokhovets, "On
   uniqueness of the equivariant smooth structure on a real moment-angle manifold",
   arXiv:2503.00446, https://arxiv.org/abs/2503.00446. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.ToricTopology.PolytopeCorners
public import PaperLib.Combinatorics.SimplePolytope.NormalFan
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Consistent Facet Collars and Multi-Collar Maps (`arXiv:2503.00446`, Definition 3.6)

Formalizes Section 3 Definition 3.6 (`main.tex` lines 404–437 and 452–463):
- `IsFacetCollar`: smooth collar `φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ)` of `P.facet f` with
  ambient smooth inverse `ψ`, carrier mapping, and face invariance (`P.faceSet τ`);
- `IsFacetCollar.mono`, `IsFacetCollar.exists_homeomorph`, `contDiffOn_linearChart_of_ambient`,
  `IsFacetCollar.exists_linearChart_smooth`, and `inducedCollar`;
- `IsConsistentCollarPair` and `IsConsistentCollarSystem` (including the nerve condition on
  intersecting collar images);
- Iterated multi-collar maps `multiCollarList`, `multiCollar`, and unconditional permutation
  invariance `multiCollar_perm_invariant_of_system` for any consistent collar system.

## Formalization notes

None in Definition 3.6 or multi-collar permutation invariance.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_00446

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

section FacetCollars

/-- A smooth collar of a facet `P.facet f`: `φ` extends smoothly to an ambient
open neighborhood `U ×ˢ Ioo (-δ) δ`, restricts to `id` on `P.facet f × {0}`, maps
`P.facet f ×ˢ Ico 0 δ` onto an open neighborhood `Ω ∩ P.carrier` of `P.facet f` with ambient
smooth inverse `ψ`, and preserves every face `P.faceSet τ` meeting `P.facet f` (`f ∉ τ`). -/
structure IsFacetCollar {F : Type*} {n : ℕ} (P : GeomHPolytope F n) (f : F) (δ : ℝ)
    (φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) : Prop where
  delta_pos : 0 < δ
  ambient_smooth_inverse : ∃ (U Ω : Set (Fin n → ℝ)) (ψ : (Fin n → ℝ) → (Fin n → ℝ) × ℝ),
    IsOpen U ∧ P.facet f ⊆ U ∧ ContDiffOn ℝ ∞ (Function.uncurry φ) (U ×ˢ Set.Ioo (-δ) δ) ∧
    IsOpen Ω ∧ P.facet f ⊆ Ω ∧
    Function.uncurry φ '' (P.facet f ×ˢ Set.Ico 0 δ) = Ω ∩ P.carrier ∧
    ContDiffOn ℝ ∞ ψ Ω ∧ Set.MapsTo ψ (Ω ∩ P.carrier) (P.facet f ×ˢ Set.Ico 0 δ) ∧
    (∀ x ∈ P.facet f, ∀ t ∈ Set.Ico 0 δ, ψ (φ x t) = (x, t)) ∧
    (∀ y ∈ Ω ∩ P.carrier, Function.uncurry φ (ψ y) = y)
  id_zero : ∀ x ∈ P.facet f, φ x 0 = x
  mapsTo_carrier : ∀ x ∈ P.facet f, ∀ t ∈ Set.Ico 0 δ, φ x t ∈ P.carrier
  face_invariant : ∀ τ : Finset F, f ∉ τ → (P.faceSet τ ∩ P.facet f).Nonempty →
    ∀ x ∈ P.faceSet τ ∩ P.facet f, ∀ t ∈ Set.Ico 0 δ, φ x t ∈ P.faceSet τ

/-- Restricting a facet collar `φ` from `[0, δ)` to a smaller interval `[0, δ')` (`0 < δ' ≤ δ`).
-/
theorem IsFacetCollar.mono {F : Type*} {n : ℕ} {P : GeomHPolytope F n} {f : F} {δ δ' : ℝ}
    {φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} (h : IsFacetCollar P f δ φ) (hδ' : 0 < δ')
    (hle : δ' ≤ δ) : IsFacetCollar P f δ' φ := by
  obtain ⟨U, Ω, ψ, hU_op, hU_sub, hφ_diff, hΩ_op, hΩ_sub, himg, hψ_diff, hψ_maps, hleft, hright⟩ :=
    h.ambient_smooth_inverse
  let Ω' : Set (Fin n → ℝ) := Ω ∩ (fun y ↦ (ψ y).2) ⁻¹' Set.Iio δ'
  refine ⟨hδ', ⟨U, Ω', ψ, hU_op, hU_sub,
    hφ_diff.mono (Set.prod_mono Subset.rfl (Set.Ioo_subset_Ioo (neg_le_neg hle) hle)),
    (continuous_snd.comp_continuousOn hψ_diff.continuousOn).isOpen_inter_preimage hΩ_op isOpen_Iio,
    fun x hx ↦ ⟨hΩ_sub hx, ?_⟩, ?_, hψ_diff.mono inter_subset_left, ?_,
    fun x hx t ht ↦ hleft x hx t ⟨ht.1, ht.2.trans_le hle⟩,
    fun y hy ↦ hright y ⟨hy.1.1, hy.2⟩⟩,
    h.id_zero, fun x hx t ht ↦ h.mapsTo_carrier x hx t ⟨ht.1, ht.2.trans_le hle⟩,
    fun τ hfτ hne x hx t ht ↦ h.face_invariant τ hfτ hne x hx t ⟨ht.1, ht.2.trans_le hle⟩⟩
  · have hψ0 : ψ x = (x, 0) := by
      simpa [h.id_zero x hx] using hleft x hx 0 ⟨le_rfl, h.delta_pos⟩
    change (ψ x).2 < δ'
    simpa [hψ0] using hδ'
  · ext y
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht' : t ∈ Set.Ico 0 δ := ⟨ht.1, ht.2.trans_le hle⟩
      have hy : φ x t ∈ Ω ∩ P.carrier :=
        himg ▸ Set.mem_image_of_mem (Function.uncurry φ) (Set.mk_mem_prod hx ht')
      exact ⟨⟨hy.1, by change (ψ (φ x t)).2 < δ'; simpa [hleft x hx t ht'] using ht.2⟩, hy.2⟩
    · rintro ⟨⟨hyΩ, hy_lt⟩, hyP⟩
      obtain ⟨hx_fac, ht_ico⟩ := hψ_maps ⟨hyΩ, hyP⟩
      exact ⟨ψ y, ⟨hx_fac, ht_ico.1, hy_lt⟩, hright y ⟨hyΩ, hyP⟩⟩
  · intro y ⟨⟨hyΩ, hy_lt⟩, hyP⟩
    have hm := hψ_maps ⟨hyΩ, hyP⟩
    exact ⟨hm.1, hm.2.1, hy_lt⟩

/-- Any facet collar restricts to a homeomorphism from `P.facet f ×ˢ Ico 0 δ` onto an open
neighborhood of `P.facet f` in `P.carrier`. -/
theorem IsFacetCollar.exists_homeomorph {F : Type*} {n : ℕ} {P : GeomHPolytope F n} {f : F}
    {δ : ℝ} {φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} (h : IsFacetCollar P f δ φ) :
    ∃ Ω : Set (Fin n → ℝ), IsOpen Ω ∧ P.facet f ⊆ Ω ∧
      ∃ e : (↥(P.facet f) × ↥(Set.Ico 0 δ)) ≃ₜ
        ↥((Subtype.val : P.carrier → Fin n → ℝ) ⁻¹' Ω),
        ∀ p, (e p).1.1 = φ p.1.1 p.2.1 := by
  obtain ⟨U, Ω, ψ, _, hU_sub, hφ_diff, hΩ_op, hΩ_sub, himg, hψ_diff, hψ_maps, hleft, hright⟩ :=
    h.ambient_smooth_inverse
  refine ⟨Ω, hΩ_op, hΩ_sub,
    { toFun := fun p ↦ ⟨⟨φ p.1.1 p.2.1, h.mapsTo_carrier p.1.1 p.1.2 p.2.1 p.2.2⟩,
        (himg ▸ Set.mem_image_of_mem (Function.uncurry φ)
          (Set.mk_mem_prod p.1.2 p.2.2)).1⟩
      invFun := fun y ↦
        (⟨(ψ y.1.1).1, (hψ_maps ⟨y.2, y.1.2⟩).1⟩, ⟨(ψ y.1.1).2, (hψ_maps ⟨y.2, y.1.2⟩).2⟩)
      left_inv := fun p ↦ Prod.ext
        (Subtype.ext (congr_arg Prod.fst (hleft p.1.1 p.1.2 p.2.1 p.2.2)))
        (Subtype.ext (congr_arg Prod.snd (hleft p.1.1 p.1.2 p.2.1 p.2.2)))
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (hright y.1.1 ⟨y.2, y.1.2⟩))
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact hφ_diff.continuousOn.comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))
          fun p ↦ ⟨hU_sub p.1.2, by change -δ < p.2.1; linarith [h.delta_pos, p.2.2.1], p.2.2.2⟩
      continuous_invFun := by
        have hψc : Continuous fun y : ↥((Subtype.val : P.carrier → Fin n → ℝ) ⁻¹' Ω) ↦ ψ y.1.1 :=
          hψ_diff.continuousOn.comp_continuous
            (continuous_subtype_val.comp continuous_subtype_val) fun y ↦ y.2
        exact (Continuous.subtype_mk (continuous_fst.comp hψc) _).prodMk
          (Continuous.subtype_mk (continuous_snd.comp hψc) _) },
    fun _ ↦ rfl⟩

/-- Any ambient smooth map `ψ` on `Ω` restricts to a $C^\infty$ map in every linear vertex chart
of `P.LinearPolytopeCorners`. -/
theorem contDiffOn_linearChart_of_ambient {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) {Ω : Set (Fin n → ℝ)} {ψ : (Fin n → ℝ) → (Fin n → ℝ) × ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (s : Set P.LinearPolytopeCorners)
    (hs : s ⊆ GeomHPolytope.LinearPolytopeCorners.toCarrier ⁻¹'
        ((Subtype.val : P.carrier → Fin n → ℝ) ⁻¹' Ω) ∩
      (P.linearVertexChart hP hv).source) :
    ContDiffOn ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        ψ (((P.linearVertexChart hP hv).extend (𝓡c n)).symm z).toCarrier.1)
      ((P.linearVertexChart hP hv).extend (𝓡c n) '' s) := by
  let g : EuclideanSpace ℝ (Fin n) → Fin n → ℝ :=
    fun z ↦ (P.vertexSlackHomeomorph hP hv).symm (fun i ↦ z i)
  have hg : ContDiff ℝ ∞ g :=
    (GeomHPolytope.contDiff_vertexSlackHomeomorph_symm hP hv).comp
      (EuclideanSpace.equiv (Fin n) ℝ).contDiff
  have hcomp : ContDiffOn ℝ ∞ (ψ ∘ g) ((P.linearVertexChart hP hv).extend (𝓡c n) '' s) := by
    refine hψ.comp hg.contDiffOn ?_
    rintro z ⟨x, hx, rfl⟩
    have hslack : (fun i ↦ ((P.linearVertexChart hP hv).extend (𝓡c n) x) i) =
        P.vertexSlackHomeomorph hP hv x.toCarrier.1 := by
      ext i
      rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
        modelWithCornersEuclideanQuadrant_apply, GeomHPolytope.linearVertexChart_apply,
        GeomHPolytope.vertexSlackHomeomorph_apply]
    change (P.vertexSlackHomeomorph hP hv).symm
      (fun i ↦ ((P.linearVertexChart hP hv).extend (𝓡c n) x) i) ∈ Ω
    rw [hslack, Homeomorph.symm_apply_apply]
    exact (hs hx).1
  refine hcomp.congr fun z ⟨x, hx, hz⟩ ↦ ?_
  subst hz
  have hsymm := (P.linearVertexChart hP hv).extend_left_inv (I := 𝓡c n) (hs hx).2
  have hslack : (fun i ↦ ((P.linearVertexChart hP hv).extend (𝓡c n) x) i) =
      P.vertexSlackHomeomorph hP hv x.toCarrier.1 := by
    ext i
    rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      modelWithCornersEuclideanQuadrant_apply, GeomHPolytope.linearVertexChart_apply,
      GeomHPolytope.vertexSlackHomeomorph_apply]
  change ψ (((P.linearVertexChart hP hv).extend (𝓡c n)).symm
      ((P.linearVertexChart hP hv).extend (𝓡c n) x)).toCarrier.1 =
    ψ ((P.vertexSlackHomeomorph hP hv).symm
      (fun i ↦ ((P.linearVertexChart hP hv).extend (𝓡c n) x) i))
  rw [hsymm, hslack, Homeomorph.symm_apply_apply]

/-- Smoothness of a facet collar and its inverse in every linear vertex chart on
`P.LinearPolytopeCorners`. -/
theorem IsFacetCollar.exists_linearChart_smooth {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) {f : F} {δ : ℝ}
    {φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} (h : IsFacetCollar P f δ φ) :
    ∃ (U Ω : Set (Fin n → ℝ)) (ψ : (Fin n → ℝ) → (Fin n → ℝ) × ℝ),
      IsOpen U ∧ P.facet f ⊆ U ∧ IsOpen Ω ∧ P.facet f ⊆ Ω ∧
      Function.uncurry φ '' (P.facet f ×ˢ Set.Ico 0 δ) = Ω ∩ P.carrier ∧
      (∀ x ∈ P.facet f, ∀ t ∈ Set.Ico 0 δ, ψ (φ x t) = (x, t)) ∧
      (∀ y ∈ Ω ∩ P.carrier, Function.uncurry φ (ψ y) = y) ∧
      ∀ {v : Fin n → ℝ} (hv : v ∈ P.vertices),
        ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦
            (EuclideanSpace.equiv (Fin n) ℝ).symm fun s ↦
              P.slack (φ p.1 p.2) (P.vertexActiveEquiv hv s).1)
          (U ×ˢ Set.Ioo (-δ) δ) ∧
        ContDiffOn ℝ ∞
          (fun z : EuclideanSpace ℝ (Fin n) ↦
            ψ (((P.linearVertexChart hP hv).extend (𝓡c n)).symm z).toCarrier.1)
          ((P.linearVertexChart hP hv).extend (𝓡c n) ''
            (GeomHPolytope.LinearPolytopeCorners.toCarrier ⁻¹'
                ((Subtype.val : P.carrier → Fin n → ℝ) ⁻¹' Ω) ∩
              (P.linearVertexChart hP hv).source)) := by
  obtain ⟨U, Ω, ψ, hU_op, hU_sub, hφ_diff, hΩ_op, hΩ_sub, himg, hψ_diff, _, hleft, hright⟩ :=
    h.ambient_smooth_inverse
  refine ⟨U, Ω, ψ, hU_op, hU_sub, hΩ_op, hΩ_sub, himg, hleft, hright, fun hv ↦ ⟨?_, ?_⟩⟩
  · have hpi : ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ fun s : Fin n ↦
        P.slack (Function.uncurry φ p) (P.vertexActiveEquiv hv s).1) (U ×ˢ Set.Ioo (-δ) δ) :=
      contDiffOn_pi.mpr fun s ↦ by
        have hsl : ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦
            P.slack x (P.vertexActiveEquiv hv s).1) := by
          simp_rw [GeomHPolytope.slack_apply, dotProduct]
          exact contDiff_const.sub (ContDiff.sum fun j _ ↦
            contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j))
        exact hsl.comp_contDiffOn hφ_diff
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp_contDiffOn hpi
  · exact contDiffOn_linearChart_of_ambient hP hv hψ_diff _ Subset.rfl

/-- Induced collar on `P.faceSet τ ∩ P.facet f`. -/
def inducedCollar {F : Type*} {n : ℕ} (P : GeomHPolytope F n) (f : F) (τ : Finset F)
    (φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ↥(P.faceSet τ ∩ P.facet f)) (t : ℝ) :
    Fin n → ℝ :=
  φ x.1 t

lemma inducedCollar_def {F : Type*} {n : ℕ} (P : GeomHPolytope F n) (f : F) (τ : Finset F)
    (φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    inducedCollar P f τ φ = fun x t ↦ φ x.1 t := by rfl

@[simp, grind =]
lemma inducedCollar_apply {F : Type*} {n : ℕ} (P : GeomHPolytope F n) (f : F) (τ : Finset F)
    (φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x : ↥(P.faceSet τ ∩ P.facet f)) (t : ℝ) :
    inducedCollar P f τ φ x t = φ x.1 t := by rfl

theorem inducedCollar_mem_faceSet {F : Type*} {n : ℕ} {P : GeomHPolytope F n}
    {f : F} {τ : Finset F} {δ : ℝ} {φ : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    (h : IsFacetCollar P f δ φ) (hf : f ∉ τ)
    (x : ↥(P.faceSet τ ∩ P.facet f)) {t : ℝ} (ht : t ∈ Set.Ico 0 δ) :
    inducedCollar P f τ φ x t ∈ P.faceSet τ :=
  h.face_invariant τ hf ⟨x.1, x.2⟩ x.1 x.2 t ht

/-- Consistency of two facet collars `φ₁` (on `f`) and `φ₂` (on `g`). -/
structure IsConsistentCollarPair {F : Type*} {n : ℕ} (P : GeomHPolytope F n) (δ : ℝ)
    (φ₁ φ₂ : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (f g : F) : Prop where
  collar_left : IsFacetCollar P f δ φ₁
  collar_right : IsFacetCollar P g δ φ₂
  commute : f ≠ g → (P.facet f ∩ P.facet g).Nonempty →
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
      ∀ x ∈ P.facet f ∩ P.facet g, ∀ t₁ ∈ Set.Ico 0 δ', ∀ t₂ ∈ Set.Ico 0 δ',
        φ₂ (φ₁ x t₁) t₂ = φ₁ (φ₂ x t₂) t₁

/-- A consistent system of facet collars of uniform width `δ > 0`:
every facet has a collar `φ f`, distinct intersecting facets commute on `[0, δ)`, and any
nonempty intersection of collar images forces the facets to intersect (`S ∈ P.geomNerve`). -/
structure IsConsistentCollarSystem {F : Type*} [Fintype F] {n : ℕ} (P : GeomHPolytope F n) (δ : ℝ)
    (φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ)) : Prop where
  delta_pos : 0 < δ
  isCollar : ∀ f : F, IsFacetCollar P f δ (φ f)
  commute : ∀ f g : F, f ≠ g → (P.facet f ∩ P.facet g).Nonempty →
    ∀ x ∈ P.facet f ∩ P.facet g, ∀ t₁ ∈ Set.Ico 0 δ, ∀ t₂ ∈ Set.Ico 0 δ,
      φ g (φ f x t₁) t₂ = φ f (φ g x t₂) t₁
  nerve_of_inter_images : ∀ S : Finset F,
    (⋂ f ∈ S, Function.uncurry (φ f) '' (P.facet f ×ˢ Set.Ico 0 δ)).Nonempty →
    S ∈ P.geomNerve

theorem IsConsistentCollarSystem.consistentPair {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} {δ : ℝ} {φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    (h : IsConsistentCollarSystem P δ φ) (f g : F) :
    IsConsistentCollarPair P δ (φ f) (φ g) f g :=
  ⟨h.isCollar f, h.isCollar g,
    fun hne hne_int ↦ ⟨δ, h.delta_pos, le_rfl, h.commute f g hne hne_int⟩⟩

theorem IsConsistentCollarSystem.mono {F : Type*} [Fintype F] {n : ℕ} {P : GeomHPolytope F n}
    {δ δ' : ℝ} {φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ)} (h : IsConsistentCollarSystem P δ φ)
    (hδ' : 0 < δ') (hle : δ' ≤ δ) : IsConsistentCollarSystem P δ' φ :=
  ⟨hδ', fun f ↦ (h.isCollar f).mono hδ' hle,
    fun f g hne hne_int x hx t₁ ht₁ t₂ ht₂ ↦
      h.commute f g hne hne_int x hx t₁ ⟨ht₁.1, ht₁.2.trans_le hle⟩ t₂ ⟨ht₂.1, ht₂.2.trans_le hle⟩,
    fun S ⟨y, hy⟩ ↦ h.nerve_of_inter_images S ⟨y, Set.mem_iInter₂.mpr fun f hf ↦ by
      obtain ⟨p, ⟨hp₁, hp₂⟩, rfl⟩ := Set.mem_iInter₂.mp hy f hf
      exact ⟨p, ⟨hp₁, hp₂.1, hp₂.2.trans_le hle⟩, rfl⟩⟩⟩

/-- Iterated collar composition `φ_{i₁} ∘ ... ∘ φ_{i_k}` along `[(i₁, t₁), ..., (i_k, t_k)]`. -/
def multiCollarList {F : Type*} {n : ℕ} (φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x : Fin n → ℝ) : List (F × ℝ) → Fin n → ℝ
  | [] => x
  | (f, t) :: rest => φ f (multiCollarList φ x rest) t

@[simp, grind =]
lemma multiCollarList_nil {F : Type*} {n : ℕ} (φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x : Fin n → ℝ) : multiCollarList φ x [] = x := by rfl

@[simp, grind =]
lemma multiCollarList_cons {F : Type*} {n : ℕ} (φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x : Fin n → ℝ) (f : F) (t : ℝ) (rest : List (F × ℝ)) :
    multiCollarList φ x ((f, t) :: rest) = φ f (multiCollarList φ x rest) t := by rfl

/-- Multi-collar mapping `φ_{ι(0), ..., ι(k-1)}(x, t)`. -/
def multiCollar {F : Type*} {n : ℕ} {k : ℕ} (φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (ι : Fin k → F) (x : Fin n → ℝ) (t : Fin k → ℝ) : Fin n → ℝ :=
  multiCollarList φ x (List.ofFn fun s : Fin k ↦ (ι s, t s))

lemma multiCollar_def {F : Type*} {n : ℕ} {k : ℕ} (φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (ι : Fin k → F) :
    multiCollar φ ι = fun x t ↦ multiCollarList φ x (List.ofFn fun s : Fin k ↦ (ι s, t s)) := by
  rfl

@[simp, grind =]
lemma multiCollar_apply {F : Type*} {n : ℕ} {k : ℕ} (φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (ι : Fin k → F) (x : Fin n → ℝ) (t : Fin k → ℝ) :
    multiCollar φ ι x t = multiCollarList φ x (List.ofFn fun s : Fin k ↦ (ι s, t s)) := by rfl

private lemma multiCollarList_mem_faceSet {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} {δ : ℝ} {φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    (hsys : IsConsistentCollarSystem P δ φ) {x : Fin n → ℝ} (l : List (F × ℝ)) :
    ∀ τ : Finset F, (l.map Prod.fst).Nodup → (∀ p ∈ l, p.1 ∉ τ) →
      (∀ p ∈ l, x ∈ P.facet p.1) → (∀ p ∈ l, p.2 ∈ Set.Ico 0 δ) →
      x ∈ P.faceSet τ → multiCollarList φ x l ∈ P.faceSet τ := by
  classical
  induction l with
  | nil => intro τ _ _ _ _ hx; exact hx
  | cons p rest ih =>
    intro τ hnodup havoid hfac ht hxτ
    obtain ⟨f, t⟩ := p
    have hnodup' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnodup).2
    have hf_not_rest : f ∉ rest.map Prod.fst := (List.nodup_cons.mp hnodup).1
    have hf_not_τ : f ∉ τ := havoid (f, t) List.mem_cons_self
    have hy : multiCollarList φ x rest ∈ P.faceSet (insert f τ) := by
      refine ih (insert f τ) hnodup' (fun q hq hc ↦ ?_)
        (fun q hq ↦ hfac q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ ht q (List.mem_cons_of_mem _ hq)) ?_
      · rcases Finset.mem_insert.mp hc with rfl | hqτ
        · exact hf_not_rest (List.mem_map_of_mem hq)
        · exact havoid q (List.mem_cons_of_mem _ hq) hqτ
      · have hxf := hfac (f, t) List.mem_cons_self
        rw [GeomHPolytope.mem_faceSet_iff] at hxτ ⊢
        refine ⟨hxτ.1, fun g hg ↦ ?_⟩
        rcases Finset.mem_insert.mp hg with rfl | hgτ
        · exact (GeomHPolytope.mem_facet_iff.mp hxf).2
        · exact hxτ.2 g hgτ
    have hy' : multiCollarList φ x rest ∈ P.faceSet τ ∩ P.facet f := by
      rw [GeomHPolytope.mem_faceSet_iff] at hy
      exact ⟨GeomHPolytope.mem_faceSet_iff.mpr
          ⟨hy.1, fun g hg ↦ hy.2 g (Finset.mem_insert_of_mem hg)⟩,
        GeomHPolytope.mem_facet_iff.mpr ⟨hy.1, hy.2 f (Finset.mem_insert_self f τ)⟩⟩
    exact (hsys.isCollar f).face_invariant τ hf_not_τ ⟨_, hy'⟩ _ hy' t
      (ht (f, t) List.mem_cons_self)

private lemma multiCollarList_perm_invariant {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} {δ : ℝ} {φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    (hsys : IsConsistentCollarSystem P δ φ) {x : Fin n → ℝ}
    {l₁ l₂ : List (F × ℝ)} (hperm : l₁.Perm l₂) :
    (l₁.map Prod.fst).Nodup → (∀ p ∈ l₁, x ∈ P.facet p.1) →
      (∀ p ∈ l₁, p.2 ∈ Set.Ico 0 δ) →
      multiCollarList φ x l₁ = multiCollarList φ x l₂ := by
  classical
  induction hperm with
  | nil => intro _ _ _; rfl
  | cons p _ ih =>
    intro hnd hfac ht
    obtain ⟨f, t⟩ := p
    rw [multiCollarList_cons, multiCollarList_cons, ih (List.nodup_cons.mp hnd).2
      (fun q hq ↦ hfac q (List.mem_cons_of_mem _ hq))
      (fun q hq ↦ ht q (List.mem_cons_of_mem _ hq))]
  | swap p₂ p₁ l =>
    intro hnd hfac ht
    obtain ⟨f₁, t₁⟩ := p₁
    obtain ⟨f₂, t₂⟩ := p₂
    have hnd1 : f₁ ∉ (f₂ :: l.map Prod.fst) := (List.nodup_cons.mp hnd).1
    have hnd2 : (f₂ :: l.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hne : f₁ ≠ f₂ := fun heq ↦ hnd1 (heq ▸ List.mem_cons_self)
    have hf₁_not_l : f₁ ∉ l.map Prod.fst := fun hc ↦ hnd1 (List.mem_cons_of_mem _ hc)
    have hf₂_not_l : f₂ ∉ l.map Prod.fst := (List.nodup_cons.mp hnd2).1
    have hrest_nd : (l.map Prod.fst).Nodup := (List.nodup_cons.mp hnd2).2
    have hy_f₁ : multiCollarList φ x l ∈ P.facet f₁ := by
      have h := multiCollarList_mem_faceSet hsys l {f₁} hrest_nd
        (fun q hq hc ↦ hf₁_not_l ((Finset.mem_singleton.mp hc) ▸ List.mem_map_of_mem hq))
        (fun q hq ↦ hfac q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
        (fun q hq ↦ ht q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
        (by rw [GeomHPolytope.faceSet_singleton]; exact hfac (f₁, t₁) List.mem_cons_self)
      rwa [GeomHPolytope.faceSet_singleton] at h
    have hy_f₂ : multiCollarList φ x l ∈ P.facet f₂ := by
      have h := multiCollarList_mem_faceSet hsys l {f₂} hrest_nd
        (fun q hq hc ↦ hf₂_not_l ((Finset.mem_singleton.mp hc) ▸ List.mem_map_of_mem hq))
        (fun q hq ↦ hfac q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
        (fun q hq ↦ ht q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
        (by
          rw [GeomHPolytope.faceSet_singleton]
          exact hfac (f₂, t₂) (List.mem_cons_of_mem _ List.mem_cons_self))
      rwa [GeomHPolytope.faceSet_singleton] at h
    have hy : multiCollarList φ x l ∈ P.facet f₁ ∩ P.facet f₂ := ⟨hy_f₁, hy_f₂⟩
    exact (hsys.commute f₁ f₂ hne ⟨_, hy⟩ _ hy t₁
      (ht (f₁, t₁) List.mem_cons_self) t₂
      (ht (f₂, t₂) (List.mem_cons_of_mem _ List.mem_cons_self))).symm
  | trans h₁₂ h₂₃ ih₁₂ ih₂₃ =>
    intro hnd hfac ht
    have hnd2 := (h₁₂.map Prod.fst).nodup_iff.mp hnd
    exact (ih₁₂ hnd hfac ht).trans (ih₂₃ hnd2
      (fun q hq ↦ hfac q (h₁₂.mem_iff.mpr hq)) (fun q hq ↦ ht q (h₁₂.mem_iff.mpr hq)))

/-- Permutation invariance of the multi-collar map for any consistent collar system. -/
theorem multiCollar_perm_invariant_of_system {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} {δ : ℝ} {φ : F → (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    (hsys : IsConsistentCollarSystem P δ φ) {k : ℕ} (ι : Fin k ↪ F) {x : Fin n → ℝ}
    (hx : ∀ s : Fin k, x ∈ P.facet (ι s)) {t : Fin k → ℝ}
    (ht : ∀ s : Fin k, t s ∈ Set.Ico 0 δ) (π : Equiv.Perm (Fin k)) :
    multiCollar φ (ι ∘ π) x (t ∘ π) = multiCollar φ ι x t := by
  refine multiCollarList_perm_invariant hsys (Equiv.Perm.ofFn_comp_perm π fun s ↦ (ι s, t s))
    ?_ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · rw [List.map_ofFn]
    exact List.nodup_ofFn.mpr (ι.injective.comp π.injective)
  · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp; exact hx (π s)
  · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp; exact ht (π s)

end FacetCollars

end Papers.arxiv_2503_00446
