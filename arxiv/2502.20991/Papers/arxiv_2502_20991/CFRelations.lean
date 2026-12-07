module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter Spreen, "Domains, Information
   Frames, Rough Sets: An Equivalence of Categories", arXiv:2502.20991 (v2),
   https://arxiv.org/abs/2502.20991v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20991.RoughSets
public import Papers.arxiv_2502_20991.ApproximableMaps

/-!
# CF-Approximable Relations and the Functors `CCC` and `EEE`

This module formalizes the first half of Section 6 (`\label{sect-CFapp}`, lines 958--1130) of
Dieter Spreen, *Domains, Information Frames, Rough Sets: An Equivalence of Categories*
(`arXiv:2502.20991v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_20991.CFApproxRel`, `CFApproxRel.id`, `CFApproxRel.comp`, `lem_cfrelprop_4`:
  CF-approximable relations, identity, composition, and categorical laws.
- `Papers.arxiv_2502_20991.CFApproxSpaceCat` (`CFA`), `tCFA`, `CFAM`, `tCFAM`: the category of
  CF-approximation spaces and its full subcategories.
- `Papers.arxiv_2502_20991.appMapOfCFApproxRel`, `pn_ar_am_respectsTruthElements`, `pn_ar_am`,
  `CCC_inf`, `CCC`, `CCC_t`, `CCC_M`, `CCC_tM`, `lem_funcC`: the functor `\CCC : CFA ⥤ sINF` and
  its restrictions.
- `Papers.arxiv_2502_20991.singleToken`, `frameTokenOfSingleton`, `cfApproxRelOfAppMap`,
  `pn_am_ar`, `EEE`, `EEE_s`, `EEE_t`, `EEE_st`, `EEE_a`, `EEE_as`, `EEE_at`, `EEE_ast`,
  `lem_funcIC`: the functor `\EEE : INF ⥤ CFA` and its restrictions.

## Source correspondence

- `dom-ifr-rough-rev.tex`: Section `\label{sect-CFapp}` (lines 958--1130):
  Definition `\label{dn-apprel}`, Lemma `\label{lem-cfrelprop}`, Propositions `\label{pn-ar-am}`
  and `\label{pn-am-ar}`, and Lemmas `\label{lem-funcC}` and `\label{lem-funcIC}`.
  Note that in Proposition `\label{pn-ar-am}`, the empty-`LF` case uses
  Condition `(CF)` (`U.cf`) together with seriality.

## Formalization Notes

None in this section.
-/

public section

universe u

namespace Papers.arxiv_2502_20991

open CategoryTheory Set

/-! ### CF-Approximable Relations -/

/-- A *CF-approximable relation* `Δ : U → V` between CF-approximation spaces. -/
@[ext]
structure CFApproxRel (U V : CFApproxSpace.{u}) : Type u where
  /-- The underlying relation `Δ ⊆ U.family × V.family`. -/
  rel : U.family → V.family → Prop
  /-- Seriality: every `F ∈ U.family` relates to some `G ∈ V.family`. -/
  serial : ∀ F : U.family, ∃ G : V.family, rel F G
  /-- Left upper-approximation closure. -/
  upper_left : ∀ {F F' : U.family} {G : V.family},
    (F.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F'.1 : Set U.carrier) → rel F G → rel F' G
  /-- Right upper-approximation closure. -/
  upper_right : ∀ {F : U.family} {G G' : V.family},
    rel F G → (G'.1 : Set V.carrier) ⊆ V.toGASpace.upperApprox (G.1 : Set V.carrier) → rel F G'
  /-- Interpolation. -/
  interp : ∀ {F : U.family} {G : V.family}, rel F G →
    ∃ F' : U.family, ∃ G' : V.family,
      (F'.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) ∧
        (G.1 : Set V.carrier) ⊆ V.toGASpace.upperApprox (G'.1 : Set V.carrier) ∧ rel F' G'
  /-- Right directedness. -/
  directed : ∀ {F : U.family} {G G' : V.family}, rel F G → rel F G' →
    ∃ H : V.family,
      (G.1 : Set V.carrier) ⊆ V.toGASpace.upperApprox (H.1 : Set V.carrier) ∧
        (G'.1 : Set V.carrier) ⊆ V.toGASpace.upperApprox (H.1 : Set V.carrier) ∧ rel F H

namespace CFApproxRel

theorem ext_rel {U V : CFApproxSpace.{u}} {Δ Ω : CFApproxRel U V}
    (h : ∀ F G, Δ.rel F G ↔ Ω.rel F G) : Δ = Ω := by
  ext F G; exact h F G

/-! ### Identity, Composition, and `lem-cfrelprop` -/

/-- Identity CF-approximable relation `Id_U` on `U`. -/
def id (U : CFApproxSpace.{u}) : CFApproxRel U U where
  rel F G := (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier)
  serial F := by
    obtain ⟨G, hGm, _, hGF⟩ := U.cf F.2 (K := ∅) fun _ hx ↦
      False.elim (Finset.notMem_empty _ (Finset.mem_coe.mp hx))
    exact ⟨⟨G, hGm⟩, hGF⟩
  upper_left hFF' hGF := Subset.trans hGF (lem_rsprop_4 U.toGASpace U.trans hFF')
  upper_right hGF hG'G := Subset.trans hG'G (lem_rsprop_4 U.toGASpace U.trans hGF)
  interp {F _G} hGF := by
    obtain ⟨F', hF'm, hGF', hF'F⟩ := U.cf F.2 hGF
    obtain ⟨G', hG'm, hGG', hG'F'⟩ := U.cf hF'm hGF'
    exact ⟨⟨F', hF'm⟩, ⟨G', hG'm⟩, hF'F, hGG', hG'F'⟩
  directed {F G G'} hGF hG'F := by
    classical
    have hKF : ((G.1 ∪ G'.1 : Finset U.carrier) : Set U.carrier) ⊆
        U.toGASpace.upperApprox (F.1 : Set U.carrier) := fun x hx ↦
      Finset.mem_union.mp (Finset.mem_coe.mp hx) |>.elim (fun h ↦ hGF h) (fun h ↦ hG'F h)
    obtain ⟨H, hHm, hKH, hHF⟩ := U.cf F.2 hKF
    exact ⟨⟨H, hHm⟩,
      fun x hx ↦ hKH (Finset.mem_coe.mpr (Finset.mem_union_left _ hx)),
      fun x hx ↦ hKH (Finset.mem_coe.mpr (Finset.mem_union_right _ hx)), hHF⟩

theorem id_rel_def (U : CFApproxSpace.{u}) (F G : U.family) :
    (CFApproxRel.id U).rel F G =
      ((G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier)) := by
  unfold CFApproxRel.id; rfl
@[simp, grind =] theorem id_rel_iff {U : CFApproxSpace.{u}} {F G : U.family} :
    (CFApproxRel.id U).rel F G ↔
      (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) := by rw [id_rel_def]

/-- Composition `Δ ∘ Ω` of CF-approximable relations. -/
def comp {U V W : CFApproxSpace.{u}} (Δ : CFApproxRel U V) (Ω : CFApproxRel V W) :
    CFApproxRel U W where
  rel F G := ∃ E : V.family, Δ.rel F E ∧ Ω.rel E G
  serial F := by
    obtain ⟨E, hFE⟩ := Δ.serial F; obtain ⟨G, hEG⟩ := Ω.serial E; exact ⟨G, E, hFE, hEG⟩
  upper_left hFF' := fun ⟨E, hFE, hEG⟩ ↦ ⟨E, Δ.upper_left hFF' hFE, hEG⟩
  upper_right := fun ⟨E, hFE, hEG⟩ hG'G ↦ ⟨E, hFE, Ω.upper_right hEG hG'G⟩
  interp := fun ⟨E, hFE, hEG⟩ ↦ by
    obtain ⟨F', E₁, hF'F, hEE₁, hF'E₁⟩ := Δ.interp hFE
    obtain ⟨E₂, G', hE₂E₁, hGG', hE₂G'⟩ := Ω.interp (Ω.upper_left hEE₁ hEG)
    exact ⟨F', G', hF'F, hGG', E₂, Δ.upper_right hF'E₁ hE₂E₁, hE₂G'⟩
  directed := fun ⟨E, hFE, hEG⟩ ⟨E', hFE', hEG'⟩ ↦ by
    obtain ⟨E₀, hEE₀, hE'E₀, hFE₀⟩ := Δ.directed hFE hFE'
    obtain ⟨H, hGH, hG'H, hE₀H⟩ :=
      Ω.directed (Ω.upper_left hEE₀ hEG) (Ω.upper_left hE'E₀ hEG')
    exact ⟨H, hGH, hG'H, E₀, hFE₀, hE₀H⟩

theorem comp_rel_def {U V W : CFApproxSpace.{u}} (Δ : CFApproxRel U V) (Ω : CFApproxRel V W)
    (F : U.family) (G : W.family) :
    (Δ.comp Ω).rel F G = ∃ E : V.family, Δ.rel F E ∧ Ω.rel E G := by
  unfold CFApproxRel.comp; rfl
@[simp, grind =] theorem comp_rel_iff {U V W : CFApproxSpace.{u}} {Δ : CFApproxRel U V}
    {Ω : CFApproxRel V W} {F : U.family} {G : W.family} :
    (Δ.comp Ω).rel F G ↔ ∃ E : V.family, Δ.rel F E ∧ Ω.rel E G := by rw [comp_rel_def]

/-- Left unit law: `Id_U ∘ Δ = Δ`. -/
@[simp] theorem id_comp {U V : CFApproxSpace.{u}} (Δ : CFApproxRel U V) :
    (CFApproxRel.id U).comp Δ = Δ := by
  apply ext_rel; intro F G; rw [comp_rel_iff]
  refine ⟨fun ⟨E, hFE, hEG⟩ ↦ Δ.upper_left (id_rel_iff.mp hFE) hEG, fun hFG ↦ ?_⟩
  obtain ⟨F', G', hF'F, hGG', hF'G'⟩ := Δ.interp hFG
  exact ⟨F', id_rel_iff.mpr hF'F, Δ.upper_right hF'G' hGG'⟩

/-- Right unit law: `Δ ∘ Id_V = Δ`. -/
@[simp] theorem comp_id {U V : CFApproxSpace.{u}} (Δ : CFApproxRel U V) :
    Δ.comp (CFApproxRel.id V) = Δ := by
  apply ext_rel; intro F G; rw [comp_rel_iff]
  refine ⟨fun ⟨E, hFE, hEG⟩ ↦ Δ.upper_right hFE (id_rel_iff.mp hEG), fun hFG ↦ ?_⟩
  obtain ⟨F', G', hF'F, hGG', hF'G'⟩ := Δ.interp hFG
  exact ⟨G', Δ.upper_left hF'F hF'G', id_rel_iff.mpr hGG'⟩

/-- Associativity of composition: `(Δ ∘ Ω) ∘ Γ = Δ ∘ (Ω ∘ Γ)`. -/
theorem comp_assoc {U V W X : CFApproxSpace.{u}} (Δ : CFApproxRel U V) (Ω : CFApproxRel V W)
    (Γ : CFApproxRel W X) : (Δ.comp Ω).comp Γ = Δ.comp (Ω.comp Γ) := by
  apply ext_rel; intro F G; simp only [comp_rel_iff]
  exact ⟨fun ⟨E₂, ⟨E₁, h₁, h₂⟩, h₃⟩ ↦ ⟨E₁, h₁, E₂, h₂, h₃⟩,
    fun ⟨E₁, h₁, E₂, h₂, h₃⟩ ↦ ⟨E₂, ⟨E₁, h₁, h₂⟩, h₃⟩⟩

end CFApproxRel

/-- Lemma `lem-cfrelprop-4`: unit laws for identity and composition of CF-approximable
relations. -/
theorem lem_cfrelprop_4 {U V : CFApproxSpace.{u}} (Δ : CFApproxRel U V) :
    (CFApproxRel.id U).comp Δ = Δ ∧ Δ.comp (CFApproxRel.id V) = Δ :=
  ⟨CFApproxRel.id_comp Δ, CFApproxRel.comp_id Δ⟩

/-! ### Categories `CFA`, `tCFA`, `CFAM`, and `tCFAM` -/

/-- Wrapper structure for the category `CFA` of CF-approximation spaces and CF-approximable
relations. -/
structure CFApproxSpaceCat : Type (u + 1) where
  /-- The underlying CF-approximation space. -/
  obj : CFApproxSpace.{u}

/-- Category `CFA` of CF-approximation spaces and CF-approximable relations. -/
abbrev CFA := CFApproxSpaceCat.{u}

namespace CFApproxSpaceCat

/-- Bundle a `CFApproxSpace` as an object of `CFA`. -/
@[expose] def of (U : CFApproxSpace.{u}) : CFA.{u} := ⟨U⟩
@[simp] theorem of_obj (U : CFApproxSpace.{u}) : (of U).obj = U := rfl

instance instCategory : Category CFA.{u} where
  Hom U V := CFApproxRel U.obj V.obj
  id U := CFApproxRel.id U.obj
  comp Δ Ω := CFApproxRel.comp Δ Ω
  id_comp Δ := CFApproxRel.id_comp Δ
  comp_id Δ := CFApproxRel.comp_id Δ
  assoc Δ Ω Γ := CFApproxRel.comp_assoc Δ Ω Γ

@[simp] theorem id_eq (U : CFA.{u}) : (𝟙 U : U ⟶ U) = CFApproxRel.id U.obj := rfl
@[simp] theorem comp_eq {U V W : CFA.{u}} (Δ : U ⟶ V) (Ω : V ⟶ W) :
    (Δ ≫ Ω : U ⟶ W) = CFApproxRel.comp Δ Ω := rfl
@[ext] theorem hom_ext {U V : CFA.{u}} {Δ Ω : U ⟶ V} (h : ∀ F G, Δ.rel F G ↔ Ω.rel F G) :
    Δ = Ω := CFApproxRel.ext_rel h

/-- Construct an isomorphism in `CFA` from mutually inverse CF-approximable relations. -/
@[expose] def isoMk {U V : CFA.{u}} (hom : CFApproxRel U.obj V.obj) (inv : CFApproxRel V.obj U.obj)
    (h₁ : hom.comp inv = CFApproxRel.id U.obj)
    (h₂ : inv.comp hom = CFApproxRel.id V.obj) : U ≅ V := ⟨hom, inv, h₁, h₂⟩
@[simp] theorem isoMk_hom {U V : CFA.{u}} (hom : CFApproxRel U.obj V.obj)
    (inv : CFApproxRel V.obj U.obj) (h₁ h₂) : (isoMk hom inv h₁ h₂).hom = hom := rfl
@[simp] theorem isoMk_inv {U V : CFA.{u}} (hom : CFApproxRel U.obj V.obj)
    (inv : CFApproxRel V.obj U.obj) (h₁ h₂) : (isoMk hom inv h₁ h₂).inv = inv := rfl

end CFApproxSpaceCat

/-- Object property on `CFA` cutting out *topological* CF-approximation spaces. -/
@[expose] def topologicalCFProperty : ObjectProperty CFA.{u} := fun U ↦ U.obj.IsTopological
theorem topologicalCFProperty_def (U : CFA.{u}) :
    topologicalCFProperty U = U.obj.IsTopological := rfl
@[simp, grind =] theorem topologicalCFProperty_apply (U : CFA.{u}) :
    topologicalCFProperty U ↔ U.obj.IsTopological := Iff.rfl

/-- Full subcategory `tCFA` of topological CF-approximation spaces. -/
abbrev tCFA := topologicalCFProperty.{u}.FullSubcategory

/-- Object property on `CFA` cutting out CF-approximation spaces satisfying Condition `(M)`. -/
@[expose] def conditionMCFProperty : ObjectProperty CFA.{u} := fun U ↦ U.obj.HasConditionM
theorem conditionMCFProperty_def (U : CFA.{u}) :
    conditionMCFProperty U = U.obj.HasConditionM := rfl
@[simp, grind =] theorem conditionMCFProperty_apply (U : CFA.{u}) :
    conditionMCFProperty U ↔ U.obj.HasConditionM := Iff.rfl

/-- Full subcategory `CFAM` of CF-approximation spaces satisfying Condition `(M)`. -/
abbrev CFAM := conditionMCFProperty.{u}.FullSubcategory

/-- Object property on `CFA` cutting out topological CF-approximation spaces satisfying
Condition `(M)`. -/
@[expose] def topologicalConditionMCFProperty : ObjectProperty CFA.{u} :=
  fun U ↦ U.obj.IsTopological ∧ U.obj.HasConditionM
theorem topologicalConditionMCFProperty_def (U : CFA.{u}) :
    topologicalConditionMCFProperty U = (U.obj.IsTopological ∧ U.obj.HasConditionM) := rfl
@[simp, grind =] theorem topologicalConditionMCFProperty_apply (U : CFA.{u}) :
    topologicalConditionMCFProperty U ↔ U.obj.IsTopological ∧ U.obj.HasConditionM := Iff.rfl

/-- Full subcategory `tCFAM` of topological CF-approximation spaces satisfying Condition `(M)`. -/
abbrev tCFAM := topologicalConditionMCFProperty.{u}.FullSubcategory

/-- Construct an isomorphism in a full subcategory `P.FullSubcategory` of `CFA`. -/
@[expose] def cfaFullSubcategoryIsoMk (P : ObjectProperty CFA.{u}) {U V : P.FullSubcategory}
    (hom : CFApproxRel U.obj.obj V.obj.obj) (inv : CFApproxRel V.obj.obj U.obj.obj)
    (h₁ : hom.comp inv = CFApproxRel.id U.obj.obj)
    (h₂ : inv.comp hom = CFApproxRel.id V.obj.obj) : U ≅ V :=
  ObjectProperty.isoMk P (CFApproxSpaceCat.isoMk hom inv h₁ h₂)
@[simp] theorem cfaFullSubcategoryIsoMk_hom (P : ObjectProperty CFA.{u}) {U V : P.FullSubcategory}
    (hom : CFApproxRel U.obj.obj V.obj.obj) (inv : CFApproxRel V.obj.obj U.obj.obj) (h₁ h₂) :
    (cfaFullSubcategoryIsoMk P hom inv h₁ h₂).hom = ObjectProperty.homMk hom := rfl
@[simp] theorem cfaFullSubcategoryIsoMk_inv (P : ObjectProperty CFA.{u}) {U V : P.FullSubcategory}
    (hom : CFApproxRel U.obj.obj V.obj.obj) (inv : CFApproxRel V.obj.obj U.obj.obj) (h₁ h₂) :
    (cfaFullSubcategoryIsoMk P hom inv h₁ h₂).inv = ObjectProperty.homMk inv := rfl
theorem cfaFullSubcategory_ext_rel {P : ObjectProperty CFA.{u}} {U V : P.FullSubcategory}
    {Δ Ω : U ⟶ V} (h : ∀ F G, Δ.hom.rel F G ↔ Ω.hom.rel F G) : Δ = Ω :=
  ObjectProperty.hom_ext _ (CFApproxSpaceCat.hom_ext h)

/-! ### From CF-Approximable Relations to Approximable Mappings -/

private theorem subset_upperApprox_of_con_mem {U : CFApproxSpace.{u}}
    {F Z M : U.family} {XF : Finset U.family}
    (hXF : XF ∈ (frameOfCFApproxSpace U).con F) (hZ : Z = F ∨ Z ∈ XF)
    (hMZ : (M.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (Z.1 : Set U.carrier)) :
    (M.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) := by
  rcases hZ with rfl | hZXF
  · exact hMZ
  · rcases frameOfCFApproxSpace_con_iff.mp hXF with rfl | hXF'
    · rw [Finset.mem_singleton.mp hZXF] at hMZ; exact hMZ
    · exact Subset.trans hMZ (lem_rsprop_4 U.toGASpace U.trans (hXF' Z hZXF))

private theorem cfApproxRel_directed_finset {U V : CFApproxSpace.{u}} (Δ : CFApproxRel U V)
    (C : U.family) (S : Finset V.family) (hS : ∀ N ∈ S, Δ.rel C N) :
    ∃ Q : V.family,
      (∀ N ∈ S, (N.1 : Set V.carrier) ⊆ V.toGASpace.upperApprox (Q.1 : Set V.carrier)) ∧
        Δ.rel C Q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨Q, hCQ⟩ := Δ.serial C
    exact ⟨Q, fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem), hCQ⟩
  | @insert a s _ ih =>
    obtain ⟨Q₀, hsQ₀, hCQ₀⟩ := ih fun N hN ↦ hS N (Finset.mem_insert_of_mem hN)
    obtain ⟨Q, haQ, hQ₀Q, hCQ⟩ := Δ.directed (hS a (Finset.mem_insert_self a s)) hCQ₀
    refine ⟨Q, fun N hN ↦ ?_, hCQ⟩
    rcases Finset.mem_insert.mp hN with rfl | hNs
    · exact haQ
    · exact Subset.trans (hsQ₀ N hNs) (lem_rsprop_4 V.toGASpace V.trans hQ₀Q)

/-- Approximable mapping `H_Δ : C(U) → C(V)` induced by a CF-approximable relation
`Δ : U → V`. -/
def appMapOfCFApproxRel {U V : CFApproxSpace.{u}} (Δ : CFApproxRel U V) :
    ApproximableMap (frameOfCFApproxSpace U) (frameOfCFApproxSpace V) where
  rel F XF G :=
    XF ∈ (frameOfCFApproxSpace U).con F ∧ ∃ Z : U.family, (Z = F ∨ Z ∈ XF) ∧ Δ.rel Z G
  rel_con h := h.1
  entails_right := by
    rintro F XF K YF E ⟨hXF, Z, hZ, hZK⟩ hXY hYb
    obtain ⟨_, T, hTK | hTYF, hET⟩ := frameOfCFApproxSpace_entails_iff.mp hYb
    · subst hTK; exact ⟨hXF, Z, hZ, Δ.upper_right hZK hET⟩
    · obtain ⟨_, Z_T, hZT, hZTT⟩ := hXY T hTYF
      exact ⟨hXF, Z_T, hZT, Δ.upper_right hZTT hET⟩
  subset_left := by
    rintro F XF XF' E hXF' hsub ⟨_, Z, hZ | hZXF, hZE⟩
    · exact ⟨hXF', Z, Or.inl hZ, hZE⟩
    · exact ⟨hXF', Z, Or.inr (hsub hZXF), hZE⟩
  entails_left := by
    rintro F XF XF' E hXF _ hXX' ⟨_, Z, hZF | hZXF', hZE⟩
    · exact ⟨hXF, Z, Or.inl hZF, hZE⟩
    · obtain ⟨_, T, hTF | hTXF, hZT⟩ := frameOfCFApproxSpace_entails_iff.mp (hXX' Z hZXF')
      · exact ⟨hXF, T, Or.inl hTF, Δ.upper_left hZT hZE⟩
      · exact ⟨hXF, T, Or.inr hTXF, Δ.upper_left hZT hZE⟩
  acc_left {F F'} := by
    rintro XF E hFF' ⟨hXF, Z, hZF | hZXF, hZE⟩
    · have hXF' := (frameOfCFApproxSpace U).con_transfer hFF' hXF
      rw [hZF] at hZE
      rcases frameOfCFApproxSpace_con_iff.mp hFF' with hEq | hSub
      · obtain rfl := Finset.singleton_injective hEq; exact ⟨hXF', F, Or.inl rfl, hZE⟩
      · exact ⟨hXF', F', Or.inl rfl, Δ.upper_left (hSub F (Finset.mem_singleton_self F)) hZE⟩
    · exact ⟨(frameOfCFApproxSpace U).con_transfer hFF' hXF, Z, Or.inr hZXF, hZE⟩
  interp := by
    classical
    intro F XF LF hXF hXLF
    have hL_wit : ∀ L ∈ LF, ∃ M : U.family, ∃ N : V.family,
        (M.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) ∧
          (∃ Z : U.family, (Z = F ∨ Z ∈ XF) ∧
            (M.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (Z.1 : Set U.carrier)) ∧
          (L.1 : Set V.carrier) ⊆ V.toGASpace.upperApprox (N.1 : Set V.carrier) ∧ Δ.rel M N := by
      intro L hL
      obtain ⟨_, Z, hZ, hZL⟩ := hXLF L hL
      obtain ⟨M, N, hMZ, hLN, hMN⟩ := Δ.interp hZL
      exact ⟨M, N, subset_upperApprox_of_con_mem hXF hZ hMZ, ⟨Z, hZ, hMZ⟩, hLN, hMN⟩
    choose M_L N_L hMF hMZ hLN hMN using fun L (hL : L ∈ LF) ↦ hL_wit L hL
    let fM : {L // L ∈ LF} → (frameOfCFApproxSpace U).carrier := fun L ↦ M_L L.1 L.2
    let fN : {L // L ∈ LF} → (frameOfCFApproxSpace V).carrier := fun L ↦ N_L L.1 L.2
    let UF : Finset (frameOfCFApproxSpace U).carrier := LF.attach.image fM
    let VF : Finset (frameOfCFApproxSpace V).carrier := LF.attach.image fN
    let UM : Finset U.carrier := (UF : Finset U.family).biUnion Subtype.val
    have hUM : (UM : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) := by
      intro x hx
      obtain ⟨M, hMUF, hxM⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
      obtain ⟨⟨L, hL⟩, _, hML⟩ := Finset.mem_image.mp hMUF
      have hM_eq : M = M_L L hL := hML.symm
      rw [hM_eq] at hxM
      exact hMF L hL hxM
    obtain ⟨C_raw, hCm, hUMC, hCF⟩ := U.cf (F : U.family).2 hUM
    let C : U.family := ⟨C_raw, hCm⟩
    have hUFC : UF ∈ (frameOfCFApproxSpace U).con C :=
      frameOfCFApproxSpace_con_iff.mpr (Or.inr fun M hM x hx ↦
        hUMC (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨M, hM, hx⟩)))
    have hCN : ∀ N ∈ (VF : Finset V.family), Δ.rel C N := by
      intro N hNVF
      obtain ⟨⟨L, hL⟩, _, hNL⟩ := Finset.mem_image.mp hNVF
      have hN_eq : N = N_L L hL := hNL.symm
      have hMC : ((M_L L hL).1 : Set U.carrier) ⊆
          U.toGASpace.upperApprox (C.1 : Set U.carrier) := fun x hx ↦
        hUMC (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨fM ⟨L, hL⟩, Finset.mem_image_of_mem fM (Finset.mem_attach _ _), hx⟩))
      rw [hN_eq]
      exact Δ.upper_left hMC (hMN L hL)
    obtain ⟨Q, hVFQ, hCQ⟩ := cfApproxRel_directed_finset Δ C VF hCN
    have hVF_con : VF ∈ (frameOfCFApproxSpace V).con Q :=
      frameOfCFApproxSpace_con_iff.mpr (Or.inr hVFQ)
    refine ⟨C, Q, UF, hUFC, VF, hVF_con,
      frameOfCFApproxSpace_entails_iff.mpr ⟨hXF, F, Or.inl rfl, hCF⟩,
      fun M hM ↦ ?_, ⟨hUFC, C, Or.inl rfl, hCQ⟩, fun N hN ↦ ?_, fun L hL ↦ ?_⟩
    · obtain ⟨⟨L, hL⟩, _, hML⟩ := Finset.mem_image.mp hM
      rw [← hML]
      exact frameOfCFApproxSpace_entails_iff.mpr ⟨hXF, hMZ L hL⟩
    · obtain ⟨⟨L, hL⟩, _, hNL⟩ := Finset.mem_image.mp hN
      rw [← hNL]
      exact ⟨hUFC, M_L L hL,
        Or.inr (Finset.mem_image_of_mem fM (Finset.mem_attach _ ⟨L, hL⟩)), hMN L hL⟩
    · exact frameOfCFApproxSpace_entails_iff.mpr ⟨hVF_con, N_L L hL,
        Or.inr (Finset.mem_image_of_mem fN (Finset.mem_attach _ ⟨L, hL⟩)), hLN L hL⟩

theorem appMapOfCFApproxRel_rel_def {U V : CFApproxSpace.{u}} (Δ : CFApproxRel U V)
    (F : U.family) (XF : Finset U.family) (G : V.family) :
    (appMapOfCFApproxRel Δ).rel F XF G =
      (XF ∈ (frameOfCFApproxSpace U).con F ∧
        ∃ Z : U.family, (Z = F ∨ Z ∈ XF) ∧ Δ.rel Z G) := by
  unfold appMapOfCFApproxRel; rfl
@[simp, grind =] theorem appMapOfCFApproxRel_rel_iff {U V : CFApproxSpace.{u}}
    {Δ : CFApproxRel U V} {F : U.family} {XF : Finset U.family} {G : V.family} :
    (appMapOfCFApproxRel Δ).rel F XF G ↔
      XF ∈ (frameOfCFApproxSpace U).con F ∧ ∃ Z : U.family, (Z = F ∨ Z ∈ XF) ∧ Δ.rel Z G := by
  rw [appMapOfCFApproxRel_rel_def]

/-- Second part of Proposition `pn-ar-am`: `appMapOfCFApproxRel Δ` respects truth elements. -/
theorem pn_ar_am_respectsTruthElements {U V : CFApproxSpace.{u}} (Δ : CFApproxRel U V) :
    (appMapOfCFApproxRel Δ).RespectsTruthElements := by
  intro t _ t' ht'
  obtain ⟨G, hGt⟩ := Δ.serial t
  obtain ⟨_, E, hEt' | hEemp, ht'E⟩ := frameOfCFApproxSpace_entails_iff.mp (ht' G)
  · subst hEt'
    exact appMapOfCFApproxRel_rel_iff.mpr
      ⟨Or.inr fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem),
        t, Or.inl rfl, Δ.upper_right hGt ht'E⟩
  · exact False.elim (Finset.notMem_empty _ hEemp)

/-- Proposition `pn-ar-am`: when `U` and `V` satisfy Condition `(M)`, `frameOfCFApproxSpace U`
and `frameOfCFApproxSpace V` admit truth elements related by `appMapOfCFApproxRel Δ`. -/
theorem pn_ar_am {U V : CFApproxSpace.{u}} (Δ : CFApproxRel U V) :
    (appMapOfCFApproxRel Δ).RespectsTruthElements ∧
      (U.HasConditionM → V.HasConditionM →
        ∃ t : (frameOfCFApproxSpace U).carrier, (frameOfCFApproxSpace U).IsTruthElement t ∧
          ∃ t' : (frameOfCFApproxSpace V).carrier, (frameOfCFApproxSpace V).IsTruthElement t' ∧
          (appMapOfCFApproxRel Δ).rel t ∅ t') := by
  refine ⟨pn_ar_am_respectsTruthElements Δ, fun hU hV ↦ ?_⟩
  obtain ⟨t, ht⟩ := (thm_cfa_inf U).2.2 hU
  obtain ⟨t', ht'⟩ := (thm_cfa_inf V).2.2 hV
  exact ⟨t, ht, t', ht', pn_ar_am_respectsTruthElements Δ t ht t' ht'⟩

theorem appMapOfCFApproxRel_id (U : CFApproxSpace.{u}) :
    appMapOfCFApproxRel (CFApproxRel.id U) = ApproximableMap.id (frameOfCFApproxSpace U) := by
  apply ApproximableMap.ext_rel; intro F XF G
  rw [ApproximableMap.id_rel_iff]
  constructor
  · intro h
    obtain ⟨hXF, Z, hZ, hZG⟩ := appMapOfCFApproxRel_rel_iff.mp h
    exact frameOfCFApproxSpace_entails_iff.mpr ⟨hXF, Z, hZ, CFApproxRel.id_rel_iff.mp hZG⟩
  · intro h
    obtain ⟨hXF, Z, hZ, hZG⟩ := frameOfCFApproxSpace_entails_iff.mp h
    exact appMapOfCFApproxRel_rel_iff.mpr ⟨hXF, Z, hZ, CFApproxRel.id_rel_iff.mpr hZG⟩

theorem appMapOfCFApproxRel_comp {U V W : CFApproxSpace.{u}} (Δ : CFApproxRel U V)
    (Ω : CFApproxRel V W) :
    appMapOfCFApproxRel (Δ.comp Ω) =
      (appMapOfCFApproxRel Δ).comp (appMapOfCFApproxRel Ω) := by
  apply ApproximableMap.ext_rel; intro F XF G
  rw [ApproximableMap.comp_rel_iff]
  constructor
  · intro h
    obtain ⟨hXF, Z, hZ, hZG⟩ := appMapOfCFApproxRel_rel_iff.mp h
    obtain ⟨E, hZE, hEG⟩ := CFApproxRel.comp_rel_iff.mp hZG
    exact ⟨E, {E}, Or.inl rfl, appMapOfCFApproxRel_rel_iff.mpr ⟨hXF, Z, hZ, hZE⟩,
      fun D hD ↦ Finset.mem_singleton.mp hD ▸ appMapOfCFApproxRel_rel_iff.mpr ⟨hXF, Z, hZ, hZE⟩,
      appMapOfCFApproxRel_rel_iff.mpr ⟨Or.inl rfl, E, Or.inl rfl, hEG⟩⟩
  · rintro ⟨E, _, _, hFE, hFYE, hEG⟩
    obtain ⟨_, W₀, hW₀E | hW₀YE, hW₀G⟩ := appMapOfCFApproxRel_rel_iff.mp hEG
    · subst hW₀E
      obtain ⟨hXF, Z, hZ, hZW₀⟩ := appMapOfCFApproxRel_rel_iff.mp hFE
      exact appMapOfCFApproxRel_rel_iff.mpr
        ⟨hXF, Z, hZ, CFApproxRel.comp_rel_iff.mpr ⟨W₀, hZW₀, hW₀G⟩⟩
    · obtain ⟨hXF, Z, hZ, hZW₀⟩ := appMapOfCFApproxRel_rel_iff.mp (hFYE W₀ hW₀YE)
      exact appMapOfCFApproxRel_rel_iff.mpr
        ⟨hXF, Z, hZ, CFApproxRel.comp_rel_iff.mpr ⟨W₀, hZW₀, hW₀G⟩⟩

/-! ### The Functor `CCC : CFA ⥤ sINF` -/

/-- Functor `CCC_inf : CFA ⥤ INF` sending `U` to `frameOfCFApproxSpace U`. -/
@[expose] def CCC_inf : CFA.{u} ⥤ INF.{u} where
  obj U := InfoFrameCat.of (frameOfCFApproxSpace U.obj)
  map Δ := appMapOfCFApproxRel Δ
  map_id U := appMapOfCFApproxRel_id U.obj
  map_comp Δ Ω := appMapOfCFApproxRel_comp Δ Ω
@[simp] theorem CCC_inf_obj (U : CFA.{u}) :
    CCC_inf.obj U = InfoFrameCat.of (frameOfCFApproxSpace U.obj) := rfl
@[simp] theorem CCC_inf_map {U V : CFA.{u}} (Δ : U ⟶ V) :
    CCC_inf.map Δ = appMapOfCFApproxRel Δ := rfl

/-- `CCC[CFA] ⊆ sINF`. -/
theorem CCC_strong (U : CFA.{u}) : strongInfoFrameProperty (CCC_inf.obj U) :=
  (thm_cfa_inf U.obj).1
/-- `CCC[tCFA] ⊆ asINF`. -/
theorem CCC_top_alg_strong (U : tCFA.{u}) :
    algebraicStrongInfoFrameProperty (CCC_inf.obj U.obj) :=
  ⟨(thm_cfa_inf U.obj.obj).2.1 U.property, (thm_cfa_inf U.obj.obj).1⟩
/-- `CCC[CFAM]` consists of frames admitting truth elements. -/
theorem CCC_truth (U : CFAM.{u}) :
    ∃ t : (frameOfCFApproxSpace U.obj.obj).carrier,
      (frameOfCFApproxSpace U.obj.obj).IsTruthElement t :=
  (thm_cfa_inf U.obj.obj).2.2 U.property

/-- The functor `CCC : CFA ⥤ sINF`. -/
@[expose] def CCC : CFA.{u} ⥤ sINF.{u} :=
  strongInfoFrameProperty.lift CCC_inf CCC_strong
/-- Restriction `CCC_t : tCFA ⥤ asINF`. -/
@[expose] def CCC_t : tCFA.{u} ⥤ asINF.{u} :=
  algebraicStrongInfoFrameProperty.lift (topologicalCFProperty.ι ⋙ CCC_inf) CCC_top_alg_strong

/-- Functor `CFAM ⥤ INFT` equipping `frameOfCFApproxSpace U` with its truth-element witness. -/
@[expose] def CCC_toINFT : CFAM.{u} ⥤ INFT.{u} where
  obj U := TruthInfoFrameCat.of (frameOfCFApproxSpace U.obj.obj) (CCC_truth U)
  map Δ := TruthInfoFrameCat.ofHom (appMapOfCFApproxRel Δ.hom)
  map_id U := TruthInfoFrameCat.hom_ext (appMapOfCFApproxRel_id U.obj.obj)
  map_comp Δ Ω := TruthInfoFrameCat.hom_ext (appMapOfCFApproxRel_comp Δ.hom Ω.hom)
@[simp] theorem CCC_toINFT_obj (U : CFAM.{u}) :
    CCC_toINFT.obj U = TruthInfoFrameCat.of (frameOfCFApproxSpace U.obj.obj) (CCC_truth U) := rfl
@[simp] theorem CCC_toINFT_map {U V : CFAM.{u}} (Δ : U ⟶ V) :
    CCC_toINFT.map Δ = TruthInfoFrameCat.ofHom (appMapOfCFApproxRel Δ.hom) := rfl

/-- Inclusion functor `tCFAM ⥤ CFAM`. -/
@[expose] def tCFAMToCFAM : tCFAM.{u} ⥤ CFAM.{u} where
  obj U := ⟨U.obj, U.property.2⟩
  map Δ := ObjectProperty.homMk Δ.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction `CCC_M : CFAM ⥤ sINFT`. -/
@[expose] def CCC_M : CFAM.{u} ⥤ sINFT.{u} :=
  strongTruthInfoFrameProperty.lift CCC_toINFT fun U ↦ CCC_strong U.obj
/-- Restriction `CCC_tM : tCFAM ⥤ asINFT`. -/
@[expose] def CCC_tM : tCFAM.{u} ⥤ asINFT.{u} :=
  algebraicStrongTruthInfoFrameProperty.lift (tCFAMToCFAM ⋙ CCC_toINFT)
    fun U ↦ CCC_top_alg_strong ⟨U.obj, U.property.1⟩

/-- Lemma `lem-funcC` summary: `CCC_inf` takes values in `sINF`, maps `tCFA` into `asINF`,
`CFAM` into `sINFT`, and `tCFAM` into `asINFT`. -/
theorem lem_funcC :
    (∀ U : CFA.{u}, strongInfoFrameProperty (CCC_inf.obj U)) ∧
      (∀ U : tCFA.{u}, algebraicStrongInfoFrameProperty (CCC_inf.obj U.obj)) ∧
      (∀ U : CFAM.{u},
        ∃ t : (frameOfCFApproxSpace U.obj.obj).carrier,
          (frameOfCFApproxSpace U.obj.obj).IsTruthElement t) ∧
      (∀ U : tCFAM.{u},
        algebraicStrongInfoFrameProperty (CCC_inf.obj U.obj) ∧
          ∃ t : (frameOfCFApproxSpace U.obj.obj).carrier,
            (frameOfCFApproxSpace U.obj.obj).IsTruthElement t) :=
  ⟨CCC_strong, CCC_top_alg_strong, CCC_truth, fun U ↦
    ⟨CCC_top_alg_strong ⟨U.obj, U.property.1⟩, CCC_truth ⟨U.obj, U.property.2⟩⟩⟩

/-! ### From Approximable Mappings to CF-Approximable Relations -/

/-- The singleton element `{(X, i)}` of `(cfApproxSpaceOfInfoFrame A).family` for a
`FrameToken A`. -/
@[expose] def singleToken {A : InfoFrame.{u}} (p : FrameToken A) :
    (cfApproxSpaceOfInfoFrame A).family := ⟨{p}, p, rfl⟩
@[simp] theorem singleToken_fst {A : InfoFrame.{u}} (p : FrameToken A) :
    (singleToken p).1 = {p} := rfl
theorem singleToken_injective {A : InfoFrame.{u}} :
    Function.Injective (@singleToken A) := fun _ _ h ↦
  Finset.singleton_injective (congrArg Subtype.val h)
theorem singleToken_surjective {A : InfoFrame.{u}} :
    Function.Surjective (@singleToken A) := fun F ↦
  let ⟨p, hp⟩ := F.2; ⟨p, Subtype.ext hp.symm⟩

/-- Extract the unique `FrameToken A` from an element of `(cfApproxSpaceOfInfoFrame A).family`. -/
noncomputable def frameTokenOfSingleton (A : InfoFrame.{u})
    (F : (cfApproxSpaceOfInfoFrame A).family) : FrameToken A := Classical.choose F.2
theorem frameTokenOfSingleton_spec (A : InfoFrame.{u})
    (F : (cfApproxSpaceOfInfoFrame A).family) :
    F.1 = {frameTokenOfSingleton A F} := Classical.choose_spec F.2
@[simp] theorem singleToken_frameTokenOfSingleton (A : InfoFrame.{u})
    (F : (cfApproxSpaceOfInfoFrame A).family) :
    singleToken (frameTokenOfSingleton A F) = F :=
  Subtype.ext (frameTokenOfSingleton_spec A F).symm
@[simp] theorem frameTokenOfSingleton_singleToken {A : InfoFrame.{u}} (p : FrameToken A) :
    frameTokenOfSingleton A (singleToken p) = p :=
  singleToken_injective (singleToken_frameTokenOfSingleton A (singleToken p))

private theorem cfApproxSpaceOfInfoFrame_singleToken_subset_iff {A : InfoFrame.{u}}
    {p q : FrameToken A} :
    ((singleToken q).1 : Set (cfApproxSpaceOfInfoFrame A).carrier) ⊆
        (cfApproxSpaceOfInfoFrame A).toGASpace.upperApprox
          ((singleToken p).1 : Set (cfApproxSpaceOfInfoFrame A).carrier) ↔
      A.entails p.node p.set q.node ∧ A.entailsFin p.node p.set q.set := by
  constructor
  · intro h
    obtain ⟨y, hy1, hy2⟩ := (GASpace.mem_upperApprox_iff _).mp
      (h (Finset.mem_coe.mpr (Finset.mem_singleton_self q)))
    obtain rfl : y = p := Finset.mem_singleton.mp (Finset.mem_coe.mp hy1)
    exact cfApproxSpaceOfInfoFrame_rel_iff.mp hy2
  · intro h x hx
    obtain rfl : x = q := Finset.mem_singleton.mp (Finset.mem_coe.mp hx)
    exact (GASpace.mem_upperApprox_iff _).mpr
      ⟨p, Finset.mem_coe.mpr (Finset.mem_singleton_self p),
        cfApproxSpaceOfInfoFrame_rel_iff.mpr h⟩

/-- CF-approximable relation `Δ_H : E(A) → E(B)` induced by an approximable mapping
`H : A → B`. -/
def cfApproxRelOfAppMap {A B : InfoFrame.{u}} (H : ApproximableMap A B) :
    CFApproxRel (cfApproxSpaceOfInfoFrame A) (cfApproxSpaceOfInfoFrame B) where
  rel F G := ∃ p : FrameToken A, ∃ q : FrameToken B,
    F.1 = {p} ∧ G.1 = {q} ∧ H.rel p.node p.set q.node ∧ ∀ d ∈ q.set, H.rel p.node p.set d
  serial F := by
    obtain ⟨p, rfl⟩ := singleToken_surjective F
    obtain ⟨e, V, hVe, hpe, hpV, _⟩ := (pn_amint H).2 p.mem_con (F := ∅)
      fun _ hb ↦ False.elim (Finset.notMem_empty _ hb)
    exact ⟨singleToken ⟨V, e, hVe⟩, p, ⟨V, e, hVe⟩, rfl, rfl, hpe, hpV⟩
  upper_left {F F' G} hFF' := by
    rintro ⟨p, q, hFp, hGq, hq, hqset⟩
    obtain ⟨p', rfl⟩ := singleToken_surjective F'
    obtain ⟨p₀, rfl⟩ := singleToken_surjective F
    obtain rfl := Finset.singleton_injective hFp
    have hsub := cfApproxSpaceOfInfoFrame_singleToken_subset_iff.mp hFF'
    exact ⟨p', q, rfl, hGq,
      lem_amstrong3 H p'.mem_con p₀.mem_con hsub.1 hsub.2 hq,
      fun d hd ↦ lem_amstrong3 H p'.mem_con p₀.mem_con hsub.1 hsub.2 (hqset d hd)⟩
  upper_right {F G G'} := by
    rintro ⟨p, q, hFp, hGq, hq, hqset⟩ hG'G
    obtain ⟨q₀, rfl⟩ := singleToken_surjective G
    obtain ⟨q', rfl⟩ := singleToken_surjective G'
    obtain rfl := Finset.singleton_injective hGq
    have hsub := cfApproxSpaceOfInfoFrame_singleToken_subset_iff.mp hG'G
    exact ⟨p, q', hFp, rfl, H.entails_right hq hqset hsub.1,
      fun d hd ↦ H.entails_right hq hqset (hsub.2 d hd)⟩
  interp {F G} := by
    classical
    rintro ⟨p, q, hFp, hGq, hq, hqset⟩
    obtain ⟨p₀, rfl⟩ := singleToken_surjective F
    obtain ⟨q₀, rfl⟩ := singleToken_surjective G
    obtain rfl := Finset.singleton_injective hFp
    obtain rfl := Finset.singleton_injective hGq
    have hS : ∀ b ∈ insert q₀.node q₀.set, H.rel p₀.node p₀.set b := fun b hb ↦
      Finset.mem_insert.mp hb |>.elim (fun h ↦ h ▸ hq) (fun h ↦ hqset b h)
    obtain ⟨c, e, U, hUc, V, hVe, hpc, hpU, hce, hcV, hVS⟩ := H.interp p₀.mem_con hS
    let p' : FrameToken A := ⟨U, c, hUc⟩; let q' : FrameToken B := ⟨V, e, hVe⟩
    refine ⟨singleToken p', singleToken q', ?_, ?_, p', q', rfl, rfl, hce, hcV⟩
    · exact (cfApproxSpaceOfInfoFrame_singleToken_subset_iff (p := p₀) (q := p')).mpr ⟨hpc, hpU⟩
    · exact (cfApproxSpaceOfInfoFrame_singleToken_subset_iff (p := q') (q := q₀)).mpr
        ⟨hVS q₀.node (Finset.mem_insert_self _ _),
          fun d hd ↦ hVS d (Finset.mem_insert_of_mem hd)⟩
  directed {F G G'} := by
    classical
    rintro ⟨p, q₁, hFp, hGq₁, hq₁, hq₁set⟩ ⟨p', q₂, hFp', hG'q₂, hq₂, hq₂set⟩
    obtain ⟨p₀, rfl⟩ := singleToken_surjective F
    obtain ⟨q₁₀, rfl⟩ := singleToken_surjective G
    obtain ⟨q₂₀, rfl⟩ := singleToken_surjective G'
    obtain rfl := Finset.singleton_injective hFp
    obtain rfl := Finset.singleton_injective hFp'
    obtain rfl := Finset.singleton_injective hGq₁
    obtain rfl := Finset.singleton_injective hG'q₂
    let S : Finset B.carrier := insert q₁₀.node q₁₀.set ∪ insert q₂₀.node q₂₀.set
    have hS : ∀ b ∈ S, H.rel p₀.node p₀.set b := fun b hb ↦
      Finset.mem_union.mp hb |>.elim
        (fun h ↦ Finset.mem_insert.mp h |>.elim (fun e ↦ e ▸ hq₁) (fun e ↦ hq₁set b e))
        (fun h ↦ Finset.mem_insert.mp h |>.elim (fun e ↦ e ▸ hq₂) (fun e ↦ hq₂set b e))
    obtain ⟨e, V, hVe, hpe, hpV, hVS⟩ := (pn_amint H).2 p₀.mem_con hS
    let q : FrameToken B := ⟨V, e, hVe⟩
    refine ⟨singleToken q, ?_, ?_, p₀, q, rfl, rfl, hpe, hpV⟩
    · exact (cfApproxSpaceOfInfoFrame_singleToken_subset_iff (p := q) (q := q₁₀)).mpr
        ⟨hVS q₁₀.node (Finset.mem_union_left _ (Finset.mem_insert_self _ _)),
          fun d hd ↦ hVS d (Finset.mem_union_left _ (Finset.mem_insert_of_mem hd))⟩
    · exact (cfApproxSpaceOfInfoFrame_singleToken_subset_iff (p := q) (q := q₂₀)).mpr
        ⟨hVS q₂₀.node (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
          fun d hd ↦ hVS d (Finset.mem_union_right _ (Finset.mem_insert_of_mem hd))⟩

theorem cfApproxRelOfAppMap_rel_def {A B : InfoFrame.{u}} (H : ApproximableMap A B)
    (F : (cfApproxSpaceOfInfoFrame A).family) (G : (cfApproxSpaceOfInfoFrame B).family) :
    (cfApproxRelOfAppMap H).rel F G = (∃ p : FrameToken A, ∃ q : FrameToken B,
      F.1 = {p} ∧ G.1 = {q} ∧ H.rel p.node p.set q.node ∧ ∀ d ∈ q.set, H.rel p.node p.set d) := by
  unfold cfApproxRelOfAppMap; rfl
theorem cfApproxRelOfAppMap_rel_iff {A B : InfoFrame.{u}} {H : ApproximableMap A B}
    {F : (cfApproxSpaceOfInfoFrame A).family} {G : (cfApproxSpaceOfInfoFrame B).family} :
    (cfApproxRelOfAppMap H).rel F G ↔ ∃ p : FrameToken A, ∃ q : FrameToken B,
      F.1 = {p} ∧ G.1 = {q} ∧ H.rel p.node p.set q.node ∧ ∀ d ∈ q.set, H.rel p.node p.set d := by
  rw [cfApproxRelOfAppMap_rel_def]

@[simp, grind =] theorem cfApproxRelOfAppMap_singleToken_iff {A B : InfoFrame.{u}}
    {H : ApproximableMap A B} {p : FrameToken A} {q : FrameToken B} :
    (cfApproxRelOfAppMap H).rel (singleToken p) (singleToken q) ↔
      H.rel p.node p.set q.node ∧ ∀ d ∈ q.set, H.rel p.node p.set d := by
  rw [cfApproxRelOfAppMap_rel_iff]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨p, q, rfl, rfl, h1, h2⟩⟩
  rintro ⟨p', q', hp', hq', h1, h2⟩
  obtain rfl := Finset.singleton_injective hp'; obtain rfl := Finset.singleton_injective hq'
  exact ⟨h1, h2⟩

/-- Second part of Proposition `pn-am-ar`: when `H` respects truth elements `t` and `t'`,
`cfApproxRelOfAppMap H` relates `{(∅, t)}` and `{(∅, t')}`. -/
theorem pn_am_ar {A B : InfoFrame.{u}} (H : ApproximableMap A B)
    (hH : H.RespectsTruthElements) {t : A.carrier} (ht : A.IsTruthElement t)
    {t' : B.carrier} (ht' : B.IsTruthElement t') :
    (cfApproxRelOfAppMap H).rel
      (singleToken ⟨∅, t, A.empty_mem_con t⟩)
      (singleToken ⟨∅, t', B.empty_mem_con t'⟩) :=
  cfApproxRelOfAppMap_singleToken_iff.mpr
    ⟨hH t ht t' ht', fun _ hb ↦ False.elim (Finset.notMem_empty _ hb)⟩

theorem cfApproxRelOfAppMap_id (A : InfoFrame.{u}) :
    cfApproxRelOfAppMap (ApproximableMap.id A) =
      CFApproxRel.id (cfApproxSpaceOfInfoFrame A) := by
  apply CFApproxRel.ext_rel; intro F G
  obtain ⟨p, rfl⟩ := singleToken_surjective F
  obtain ⟨q, rfl⟩ := singleToken_surjective G
  rw [cfApproxRelOfAppMap_singleToken_iff, CFApproxRel.id_rel_iff,
    cfApproxSpaceOfInfoFrame_singleToken_subset_iff]
  simp only [ApproximableMap.id_rel_iff]
  rfl

theorem cfApproxRelOfAppMap_comp {A B C : InfoFrame.{u}} (G : ApproximableMap A B)
    (H : ApproximableMap B C) :
    cfApproxRelOfAppMap (G.comp H) =
      (cfApproxRelOfAppMap G).comp (cfApproxRelOfAppMap H) := by
  classical
  apply CFApproxRel.ext_rel; intro F₁ F₃
  obtain ⟨p, rfl⟩ := singleToken_surjective F₁
  obtain ⟨r, rfl⟩ := singleToken_surjective F₃
  rw [cfApproxRelOfAppMap_singleToken_iff, CFApproxRel.comp_rel_iff]
  constructor
  · rintro ⟨hGHr, hGHset⟩
    let S : Finset C.carrier := insert r.node r.set
    have hS : ∀ s ∈ S, ∃ e : B.carrier, ∃ V ∈ B.con e,
        G.rel p.node p.set e ∧ (∀ d ∈ V, G.rel p.node p.set d) ∧ H.rel e V s := fun s hs ↦
      ApproximableMap.comp_rel_iff.mp
        (Finset.mem_insert.mp hs |>.elim (fun h ↦ h ▸ hGHr) (fun h ↦ hGHset s h))
    choose e_s V_s hVs hGes hGVs hHs using fun s (hs : s ∈ S) ↦ hS s hs
    let M : Finset B.carrier := S.attach.biUnion fun s ↦ insert (e_s s.1 s.2) (V_s s.1 s.2)
    have hGM : ∀ m ∈ M, G.rel p.node p.set m := fun m hm ↦ by
      obtain ⟨⟨s, hs⟩, _, hsm⟩ := Finset.mem_biUnion.mp hm
      exact Finset.mem_insert.mp hsm |>.elim (fun h ↦ h ▸ hGes s hs) (fun h ↦ hGVs s hs m h)
    obtain ⟨e, V, hVe, hGe, hGV, hVM⟩ := (pn_amint G).2 p.mem_con hGM
    let q : FrameToken B := ⟨V, e, hVe⟩
    refine ⟨singleToken q, cfApproxRelOfAppMap_singleToken_iff.mpr ⟨hGe, hGV⟩,
      cfApproxRelOfAppMap_singleToken_iff.mpr ⟨?_, fun d hd ↦ ?_⟩⟩
    · have hrs : r.node ∈ S := Finset.mem_insert_self _ _
      exact lem_amstrong3 H hVe (hVs r.node hrs)
        (hVM _ (Finset.mem_biUnion.mpr
          ⟨⟨r.node, hrs⟩, Finset.mem_attach _ _, Finset.mem_insert_self _ _⟩))
        (fun b hb ↦ hVM b (Finset.mem_biUnion.mpr
          ⟨⟨r.node, hrs⟩, Finset.mem_attach _ _, Finset.mem_insert_of_mem hb⟩)) (hHs r.node hrs)
    · have hds : d ∈ S := Finset.mem_insert_of_mem hd
      exact lem_amstrong3 H hVe (hVs d hds)
        (hVM _ (Finset.mem_biUnion.mpr
          ⟨⟨d, hds⟩, Finset.mem_attach _ _, Finset.mem_insert_self _ _⟩))
        (fun b hb ↦ hVM b (Finset.mem_biUnion.mpr
          ⟨⟨d, hds⟩, Finset.mem_attach _ _, Finset.mem_insert_of_mem hb⟩)) (hHs d hds)
  · rintro ⟨F₂, hG, hH⟩
    obtain ⟨q, rfl⟩ := singleToken_surjective F₂
    obtain ⟨hGq, hGqset⟩ := cfApproxRelOfAppMap_singleToken_iff.mp hG
    obtain ⟨hHr, hHrset⟩ := cfApproxRelOfAppMap_singleToken_iff.mp hH
    exact ⟨ApproximableMap.comp_rel_iff.mpr ⟨q.node, q.set, q.mem_con, hGq, hGqset, hHr⟩,
      fun d hd ↦
        ApproximableMap.comp_rel_iff.mpr ⟨q.node, q.set, q.mem_con, hGq, hGqset, hHrset d hd⟩⟩

/-! ### The Functor `EEE : INF ⥤ CFA` -/

/-- The CF-approximation space functor `EEE : INF ⥤ CFA`. -/
@[expose] def EEE : INF.{u} ⥤ CFA.{u} where
  obj A := CFApproxSpaceCat.of (cfApproxSpaceOfInfoFrame A.obj)
  map H := cfApproxRelOfAppMap H
  map_id A := cfApproxRelOfAppMap_id A.obj
  map_comp G H := cfApproxRelOfAppMap_comp G H
@[simp] theorem EEE_obj (A : INF.{u}) :
    EEE.obj A = CFApproxSpaceCat.of (cfApproxSpaceOfInfoFrame A.obj) := rfl
@[simp] theorem EEE_map {A B : INF.{u}} (H : A ⟶ B) : EEE.map H = cfApproxRelOfAppMap H := rfl

/-- Restriction `EEE_s : sINF ⥤ CFA`. -/
@[expose] def EEE_s : sINF.{u} ⥤ CFA.{u} := strongInfoFrameProperty.ι ⋙ EEE
/-- Restriction `EEE_t : INFT ⥤ CFAM`. -/
@[expose] def EEE_t : INFT.{u} ⥤ CFAM.{u} :=
  conditionMCFProperty.lift (TruthInfoFrameCat.forget ⋙ EEE)
    fun A ↦ (thm_inf_cfa A.obj).2 A.hasTruth
/-- Restriction `EEE_st : sINFT ⥤ CFAM`. -/
@[expose] def EEE_st : sINFT.{u} ⥤ CFAM.{u} :=
  conditionMCFProperty.lift (strongTruthInfoFrameProperty.ι ⋙ TruthInfoFrameCat.forget ⋙ EEE)
    fun A ↦ (thm_inf_cfa A.obj.obj).2 A.obj.hasTruth
/-- Restriction `EEE_a : aINF ⥤ tCFA`. -/
@[expose] def EEE_a : aINF.{u} ⥤ tCFA.{u} :=
  topologicalCFProperty.lift (algebraicInfoFrameProperty.ι ⋙ EEE)
    fun A ↦ ((thm_inf_cfa A.obj.obj).1).mpr A.property
/-- Restriction `EEE_as : asINF ⥤ tCFA`. -/
@[expose] def EEE_as : asINF.{u} ⥤ tCFA.{u} :=
  topologicalCFProperty.lift (algebraicStrongInfoFrameProperty.ι ⋙ EEE)
    fun A ↦ ((thm_inf_cfa A.obj.obj).1).mpr A.property.1
/-- Restriction `EEE_at : aINFT ⥤ tCFAM`. -/
@[expose] def EEE_at : aINFT.{u} ⥤ tCFAM.{u} :=
  topologicalConditionMCFProperty.lift
    (algebraicTruthInfoFrameProperty.ι ⋙ TruthInfoFrameCat.forget ⋙ EEE)
    fun A ↦ ⟨((thm_inf_cfa A.obj.obj).1).mpr A.property,
      (thm_inf_cfa A.obj.obj).2 A.obj.hasTruth⟩
/-- Restriction `EEE_ast : asINFT ⥤ tCFAM`. -/
@[expose] def EEE_ast : asINFT.{u} ⥤ tCFAM.{u} :=
  topologicalConditionMCFProperty.lift
    (algebraicStrongTruthInfoFrameProperty.ι ⋙ TruthInfoFrameCat.forget ⋙ EEE)
    fun A ↦ ⟨((thm_inf_cfa A.obj.obj).1).mpr A.property.1,
      (thm_inf_cfa A.obj.obj).2 A.obj.hasTruth⟩

/-- Lemma `lem-funcIC` summary: `EEE` maps `INFT` into `CFAM`, `aINF` into `tCFA`, and
`aINFT` into `tCFAM`. -/
theorem lem_funcIC :
    (∀ A : INFT.{u}, conditionMCFProperty (EEE.obj (TruthInfoFrameCat.forget.obj A))) ∧
      (∀ A : aINF.{u}, topologicalCFProperty (EEE.obj A.obj)) ∧
      (∀ A : aINFT.{u},
        topologicalConditionMCFProperty (EEE.obj (TruthInfoFrameCat.forget.obj A.obj))) :=
  ⟨fun A ↦ (thm_inf_cfa A.obj).2 A.hasTruth,
    fun A ↦ ((thm_inf_cfa A.obj.obj).1).mpr A.property,
    fun A ↦ ⟨((thm_inf_cfa A.obj.obj).1).mpr A.property,
      (thm_inf_cfa A.obj.obj).2 A.obj.hasTruth⟩⟩

end Papers.arxiv_2502_20991
