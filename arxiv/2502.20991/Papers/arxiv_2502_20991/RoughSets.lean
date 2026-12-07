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

public import Papers.arxiv_2502_20991.InfoFrames
public import PaperLib.Order.Closure.RoughSet.RelationalApprox

/-!
# Rough Sets and CF-Approximation Spaces

This module formalizes Section 5 of Dieter Spreen,
*Domains, Information Frames, Rough Sets: An Equivalence of Categories* (`arXiv:2502.20991v2`):
generalized approximation spaces (`GASpace`, delegating relational approximation operators to
`PaperLib.Order.RoughSet.RelationalApprox`), basic upper-approximation properties
(`lem_rsprop`), CF-approximation spaces (`CFApproxSpace`), the information frame
`frameOfCFApproxSpace` induced by a CF-approximation space (`thm_cfa_inf`), and the
CF-approximation space `cfApproxSpaceOfInfoFrame` induced by an information frame (`thm_inf_cfa`).

## Main declarations

- `Papers.arxiv_2502_20991.GASpace`, `GASpace.successorSet`, `GASpace.lowerApprox`,
  `GASpace.upperApprox`, `GASpace.successorSet_eq_afterSet`, `GASpace.lowerApprox_eq_roughSet`,
  `GASpace.upperApprox_eq_roughSet`: generalized approximation spaces and
  bridges to `PaperLib.Order.RoughSet.RelationalApprox`.
- `Papers.arxiv_2502_20991.lem_rsprop_1`, `lem_rsprop_2`, `lem_rsprop_3`, `lem_rsprop_4`:
  basic properties of upper approximations.
- `Papers.arxiv_2502_20991.CFApproxSpace`, `CFApproxSpace.IsTopological`,
  `CFApproxSpace.HasConditionM`: CF-approximation spaces and Condition `(M)`.
- `Papers.arxiv_2502_20991.frameOfCFApproxSpace`, `thm_cfa_inf`,
  `hasConditionM_of_empty_mem`: information frame from a CF-approximation space.
- `Papers.arxiv_2502_20991.FrameToken`, `cfApproxSpaceOfInfoFrame`, `thm_inf_cfa`:
  CF-approximation space from an information frame.
- `Papers.arxiv_2502_20991.nonvacuity_cfApproxSpace`: nontrivial finite topological
  CF-approximation space satisfying Condition `(M)`.

## Source correspondence

- `dom-ifr-rough-rev.tex`: Section `\label{sect-rset}` (lines 786--950):
  Definitions `\label{dn-rs}`, Lemma `\label{lem-rsprop}`,
  Theorems `\label{thm-cfa-inf}` and `\label{thm-inf-cfa}`, and Condition `\label{cn-M}`.
  Note that `dom-ifr-rough-rev.tex:857` writes `{F}` as shorthand for `{{F}}`, as confirmed by
  lines 894, 1196, and 1212 where elements of `\consc_F` are finite subsets of `\FF`.

## Formalization notes

None in this section.
-/

public section

universe u

namespace Papers.arxiv_2502_20991

open Set PaperLib

/-! ### Generalized Approximation Spaces -/

/-- A generalized approximation space `(U, Θ)`. -/
@[ext]
structure GASpace : Type (u + 1) where
  /-- The underlying set `U` of objects. -/
  carrier : Type u
  /-- An arbitrary binary relation `Θ` on `U`. -/
  rel : carrier → carrier → Prop

namespace GASpace

/-- Successor set `Θ_s(x) = {y ∈ U | x Θ y}`. -/
def successorSet (G : GASpace.{u}) (x : G.carrier) : Set G.carrier :=
  RoughSet.afterSet G.rel x

theorem successorSet_eq_afterSet (G : GASpace.{u}) (x : G.carrier) :
    G.successorSet x = RoughSet.afterSet G.rel x := by
  unfold successorSet; rfl

theorem successorSet_def (G : GASpace.{u}) (x : G.carrier) :
    G.successorSet x = {y : G.carrier | G.rel x y} := by
  rw [successorSet_eq_afterSet]
  exact RoughSet.afterSet_def G.rel x

@[simp, grind =]
theorem mem_successorSet_iff (G : GASpace.{u}) {x y : G.carrier} :
    y ∈ G.successorSet x ↔ G.rel x y := by
  rw [successorSet_eq_afterSet]
  exact RoughSet.mem_afterSet

/-- Lower approximation `Θ̲(X) = {x ∈ U | Θ_s(x) ⊆ X}`. -/
def lowerApprox (G : GASpace.{u}) (X : Set G.carrier) : Set G.carrier :=
  RoughSet.lowerApprox G.rel X

theorem lowerApprox_eq_roughSet (G : GASpace.{u}) (X : Set G.carrier) :
    G.lowerApprox X = RoughSet.lowerApprox G.rel X := by
  unfold lowerApprox; rfl

theorem lowerApprox_def (G : GASpace.{u}) (X : Set G.carrier) :
    G.lowerApprox X = {x : G.carrier | G.successorSet x ⊆ X} := by
  rw [lowerApprox_eq_roughSet, RoughSet.lowerApprox_eq_setOf_subset]
  simp only [successorSet_eq_afterSet]

@[simp, grind =]
theorem mem_lowerApprox_iff (G : GASpace.{u}) {X : Set G.carrier} {x : G.carrier} :
    x ∈ G.lowerApprox X ↔ G.successorSet x ⊆ X := by
  rw [lowerApprox_eq_roughSet, successorSet_eq_afterSet]
  exact RoughSet.mem_lowerApprox_iff_afterSet_subset

/-- Upper approximation `Θ̄(X) = {x ∈ U | (Θ_s(x) ∩ X).Nonempty}`. -/
def upperApprox (G : GASpace.{u}) (X : Set G.carrier) : Set G.carrier :=
  RoughSet.upperApprox G.rel X

theorem upperApprox_eq_roughSet (G : GASpace.{u}) (X : Set G.carrier) :
    G.upperApprox X = RoughSet.upperApprox G.rel X := by
  unfold upperApprox; rfl

theorem upperApprox_def (G : GASpace.{u}) (X : Set G.carrier) :
    G.upperApprox X = {x : G.carrier | (G.successorSet x ∩ X).Nonempty} := by
  ext x
  rw [upperApprox_eq_roughSet, RoughSet.mem_upperApprox_iff_afterSet_inter_nonempty,
    ← successorSet_eq_afterSet]
  rfl

@[simp, grind =]
theorem mem_upperApprox_iff (G : GASpace.{u}) {X : Set G.carrier} {x : G.carrier} :
    x ∈ G.upperApprox X ↔ ∃ y ∈ X, G.rel x y := by
  rw [upperApprox_eq_roughSet, RoughSet.mem_upperApprox]
  exact ⟨fun ⟨y, hxy, hy⟩ ↦ ⟨y, hy, hxy⟩, fun ⟨y, hy, hxy⟩ ↦ ⟨y, hxy, hy⟩⟩

end GASpace

/-- Lemma `\label{lem-rsprop-1}`: `G.upperApprox` is monotone and maps `∅` to `∅`. -/
theorem lem_rsprop_1 (G : GASpace.{u}) :
    Monotone G.upperApprox ∧ G.upperApprox ∅ = ∅ := by
  have h : G.upperApprox = RoughSet.upperApprox G.rel :=
    funext G.upperApprox_eq_roughSet
  rw [h]
  exact ⟨RoughSet.upperApprox_mono G.rel, RoughSet.upperApprox_empty G.rel⟩

/-- Lemma `\label{lem-rsprop-2}`: `G.rel` is reflexive iff `X ⊆ G.upperApprox X` for all `X`. -/
theorem lem_rsprop_2 (G : GASpace.{u}) :
    (∀ x : G.carrier, G.rel x x) ↔ ∀ X : Set G.carrier, X ⊆ G.upperApprox X := by
  constructor
  · intro hrefl X x hx
    exact (G.mem_upperApprox_iff).mpr ⟨x, hx, hrefl x⟩
  · intro h x
    obtain ⟨y, hy, hxy⟩ := (G.mem_upperApprox_iff).mp (h {x} (Set.mem_singleton x))
    rw [Set.mem_singleton_iff.mp hy] at hxy
    exact hxy

/-- Lemma `\label{lem-rsprop-3}`: `G.rel` is transitive iff
`G.upperApprox (G.upperApprox X) ⊆ G.upperApprox X` for all `X`. -/
theorem lem_rsprop_3 (G : GASpace.{u}) :
    (∀ x y z : G.carrier, G.rel x y → G.rel y z → G.rel x z) ↔
      ∀ X : Set G.carrier, G.upperApprox (G.upperApprox X) ⊆ G.upperApprox X := by
  constructor
  · intro htrans X x hx
    obtain ⟨y, hy, hxy⟩ := (G.mem_upperApprox_iff).mp hx
    obtain ⟨z, hzX, hyz⟩ := (G.mem_upperApprox_iff).mp hy
    exact (G.mem_upperApprox_iff).mpr ⟨z, hzX, htrans x y z hxy hyz⟩
  · intro h x y z hxy hyz
    have hy : y ∈ G.upperApprox {z} := (G.mem_upperApprox_iff).mpr ⟨z, Set.mem_singleton z, hyz⟩
    have hx : x ∈ G.upperApprox (G.upperApprox {z}) :=
      (G.mem_upperApprox_iff).mpr ⟨y, hy, hxy⟩
    obtain ⟨w, hw, hxw⟩ := (G.mem_upperApprox_iff).mp (h {z} hx)
    rw [Set.mem_singleton_iff.mp hw] at hxw
    exact hxw

/-- Lemma `\label{lem-rsprop-4}`: if `G.rel` is transitive and `Y ⊆ G.upperApprox X`, then
`G.upperApprox Y ⊆ G.upperApprox X`. -/
theorem lem_rsprop_4 (G : GASpace.{u})
    (htrans : ∀ x y z : G.carrier, G.rel x y → G.rel y z → G.rel x z)
    {X Y : Set G.carrier} (hYX : Y ⊆ G.upperApprox X) :
    G.upperApprox Y ⊆ G.upperApprox X :=
  Subset.trans ((lem_rsprop_1 G).1 hYX) ((lem_rsprop_3 G).mp htrans X)

/-! ### CF-Approximation Spaces -/

/-- A generalized approximation space with a consistent family of finite subsets
(*CF-approximation space*). -/
structure CFApproxSpace extends GASpace.{u} where
  /-- Transitivity of the underlying relation `Θ`. -/
  trans : ∀ ⦃x y z : carrier⦄, rel x y → rel y z → rel x z
  /-- The consistent family `FF` of finite subsets of `U`. -/
  family : Set (Finset carrier)
  /-- Condition `(CF)`: finite upper-bounded interpolation in `family`. -/
  cf : ∀ ⦃F : Finset carrier⦄, F ∈ family → ∀ ⦃K : Finset carrier⦄,
    (K : Set carrier) ⊆ toGASpace.upperApprox (F : Set carrier) →
      ∃ G ∈ family, (K : Set carrier) ⊆ toGASpace.upperApprox (G : Set carrier) ∧
        (G : Set carrier) ⊆ toGASpace.upperApprox (F : Set carrier)

namespace CFApproxSpace

/-- A CF-approximation space is *topological* if its relation is reflexive. -/
@[expose]
def IsTopological (U : CFApproxSpace.{u}) : Prop :=
  ∀ x : U.carrier, U.rel x x

theorem isTopological_def (U : CFApproxSpace.{u}) :
    U.IsTopological = (∀ x : U.carrier, U.rel x x) :=
  rfl

@[simp, grind =]
theorem isTopological_iff {U : CFApproxSpace.{u}} :
    U.IsTopological ↔ ∀ x : U.carrier, U.rel x x :=
  Iff.rfl

/-- Condition `(M)`: there is `T ∈ U.family` with `T ⊆ Θ̄(F)` for all
`F ∈ U.family`. -/
@[expose]
def HasConditionM (U : CFApproxSpace.{u}) : Prop :=
  ∃ T ∈ U.family, ∀ F ∈ U.family,
    (T : Set U.carrier) ⊆ U.toGASpace.upperApprox (F : Set U.carrier)

theorem hasConditionM_def (U : CFApproxSpace.{u}) :
    U.HasConditionM =
      (∃ T ∈ U.family, ∀ F ∈ U.family,
        (T : Set U.carrier) ⊆ U.toGASpace.upperApprox (F : Set U.carrier)) :=
  rfl

@[simp, grind =]
theorem hasConditionM_iff {U : CFApproxSpace.{u}} :
    U.HasConditionM ↔
      ∃ T ∈ U.family, ∀ F ∈ U.family,
        (T : Set U.carrier) ⊆ U.toGASpace.upperApprox (F : Set U.carrier) :=
  Iff.rfl

end CFApproxSpace

/-! ### Information Frame Generated by a CF-Approximation Space -/

/-- The information frame `C(U)` associated with a CF-approximation space `U`. -/
@[expose]
def frameOfCFApproxSpace (U : CFApproxSpace.{u}) : InfoFrame.{u} where
  carrier := U.family
  con F := {XF : Finset U.family |
    XF = {F} ∨ ∀ G ∈ XF, (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier)}
  entails F XF G :=
    (XF = {F} ∨
      ∀ H ∈ XF, (H.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier)) ∧
    (∃ E : U.family, (E = F ∨ E ∈ XF) ∧
      (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (E.1 : Set U.carrier))
  entails_con h := h.1
  self_con _ := Or.inl rfl
  con_subset {F YF XF} hYX hX := by
    rcases hX with rfl | hX
    · rcases Finset.subset_singleton_iff.mp hYX with rfl | rfl
      · exact Or.inr fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem)
      · exact Or.inl rfl
    · exact Or.inr fun G hG ↦ hX G (hYX hG)
  soundness {F XF YF} hX hXY := by
    right
    intro K hK
    obtain ⟨_, E, hEF | hEXF, hKE⟩ := hXY K hK
    · subst hEF; exact hKE
    · rcases hX with rfl | hX
      · rw [Finset.mem_singleton.mp hEXF] at hKE; exact hKE
      · exact Subset.trans hKE (lem_rsprop_4 U.toGASpace U.trans (hX E hEXF))
  weakening _ hY hsub hXG :=
    ⟨hY, let ⟨E, hE, hGE⟩ := hXG.2; ⟨E, hE.elim Or.inl fun h ↦ Or.inr (hsub h), hGE⟩⟩
  cut {F XF YF G} hX hXY hYG := by
    refine ⟨hX, ?_⟩
    obtain ⟨Z, hZF | hZYF, hGZ⟩ := hYG.2
    · exact ⟨F, Or.inl rfl, by subst hZF; exact hGZ⟩
    · obtain ⟨_, T, hTF | hTXF, hZT⟩ := hXY Z hZYF
      · refine ⟨F, Or.inl rfl, Subset.trans hGZ (lem_rsprop_4 U.toGASpace U.trans ?_)⟩
        subst hTF; exact hZT
      · exact ⟨T, Or.inr hTXF, Subset.trans hGZ (lem_rsprop_4 U.toGASpace U.trans hZT)⟩
  con_transfer {F G YF} hFG hYF := by
    rcases hYF with rfl | hYF
    · exact hFG
    · rcases hFG with hFG | hFG
      · have hEq : F = G := Finset.singleton_injective hFG
        subst hEq
        exact Or.inr hYF
      · have hFGsub : (F.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (G.1 : Set U.carrier) :=
          hFG F (Finset.mem_singleton_self F)
        exact Or.inr fun K hK ↦
          Subset.trans (hYF K hK) (lem_rsprop_4 U.toGASpace U.trans hFGsub)
  entails_transfer {F G XF K} hFG hXF hXK := by
    refine ⟨?_, ?_⟩
    · rcases hXF with rfl | hXF
      · exact hFG
      · rcases hFG with hFG | hFG
        · have hEq : F = G := Finset.singleton_injective hFG
          subst hEq
          exact Or.inr hXF
        · have hFGsub : (F.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (G.1 : Set U.carrier) :=
            hFG F (Finset.mem_singleton_self F)
          exact Or.inr fun H hH ↦
            Subset.trans (hXF H hH) (lem_rsprop_4 U.toGASpace U.trans hFGsub)
    · obtain ⟨Z, hZF | hZXF, hKZ⟩ := hXK.2
      · rw [hZF] at hKZ
        rcases hFG with hFG | hFG
        · have hEq : F = G := Finset.singleton_injective hFG
          exact ⟨G, Or.inl rfl, by rw [← hEq]; exact hKZ⟩
        · have hFGsub : (F.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (G.1 : Set U.carrier) :=
            hFG F (Finset.mem_singleton_self F)
          exact ⟨G, Or.inl rfl, Subset.trans hKZ (lem_rsprop_4 U.toGASpace U.trans hFGsub)⟩
      · exact ⟨Z, Or.inr hZXF, hKZ⟩
  interpolation {F XF YF} hXF hXY := by
    classical
    have hYF_sub : ∀ K ∈ YF,
        (K.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) := by
      intro K hK
      obtain ⟨_, Z, hZF | hZXF, hKZ⟩ := hXY K hK
      · subst hZF; exact hKZ
      · rcases hXF with rfl | hXF
        · rw [Finset.mem_singleton.mp hZXF] at hKZ; exact hKZ
        · exact Subset.trans hKZ (lem_rsprop_4 U.toGASpace U.trans (hXF Z hZXF))
    let UY : Finset U.carrier := YF.biUnion Subtype.val
    have hUY : (UY : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) := by
      intro x hx
      obtain ⟨K, hKYF, hxK⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
      exact hYF_sub K hKYF hxK
    obtain ⟨E, hEmem, hUYE, hEF⟩ := U.cf F.2 hUY
    let E' : U.family := ⟨E, hEmem⟩
    refine ⟨E', {E'}, Or.inl rfl, ⟨hXF, ⟨F, Or.inl rfl, hEF⟩⟩, ?_, ?_⟩
    · intro b hb
      rw [Finset.mem_singleton.mp hb]
      exact ⟨hXF, ⟨F, Or.inl rfl, hEF⟩⟩
    · intro K hK
      refine ⟨Or.inl rfl, ⟨E', Or.inl rfl, fun x hx ↦ hUYE ?_⟩⟩
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨K, hK, hx⟩)

@[simp]
theorem frameOfCFApproxSpace_con_iff {U : CFApproxSpace.{u}}
    {F : U.family} {XF : Finset U.family} :
    XF ∈ (frameOfCFApproxSpace U).con F ↔
      XF = {F} ∨
        ∀ G ∈ XF, (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier) :=
  Iff.rfl

@[simp]
theorem frameOfCFApproxSpace_entails_iff {U : CFApproxSpace.{u}}
    {F : U.family} {XF : Finset U.family} {G : U.family} :
    (frameOfCFApproxSpace U).entails F XF G ↔
      (XF = {F} ∨
        ∀ H ∈ XF, (H.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (F.1 : Set U.carrier)) ∧
      (∃ E : U.family, (E = F ∨ E ∈ XF) ∧
        (G.1 : Set U.carrier) ⊆ U.toGASpace.upperApprox (E.1 : Set U.carrier)) :=
  Iff.rfl

/-- If `∅ ∈ U.family`, then `U` satisfies Condition `(M)`. -/
theorem hasConditionM_of_empty_mem (U : CFApproxSpace.{u})
    (h : (∅ : Finset U.carrier) ∈ U.family) : U.HasConditionM :=
  ⟨∅, h, fun _ _ _ hx ↦ False.elim (Finset.notMem_empty _ (Finset.mem_coe.mp hx))⟩

/-- Theorem `thm-cfa-inf`: `frameOfCFApproxSpace U` is a strong information frame, algebraic when
`U` is topological, and possessing a truth element when `U` satisfies Condition `(M)`. -/
theorem thm_cfa_inf (U : CFApproxSpace.{u}) :
    (frameOfCFApproxSpace U).IsStrong ∧
      (U.IsTopological → (frameOfCFApproxSpace U).IsAlgebraic) ∧
      (U.HasConditionM →
        ∃ t : (frameOfCFApproxSpace U).carrier, (frameOfCFApproxSpace U).IsTruthElement t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F XF hXF hne G hG
    rcases (frameOfCFApproxSpace_con_iff.mp hXF) with rfl | hXF'
    · exact absurd rfl hne
    · exact frameOfCFApproxSpace_entails_iff.mpr
        ⟨Or.inl rfl, ⟨F, Or.inl rfl, hXF' G hG⟩⟩
  · intro hTop F XF hXF
    have hrefl := (lem_rsprop_2 U.toGASpace).mp hTop
    refine ⟨frameOfCFApproxSpace_entails_iff.mpr
        ⟨frameOfCFApproxSpace_con_iff.mp hXF, ⟨F, Or.inl rfl, hrefl (F.1 : Set U.carrier)⟩⟩,
      fun G hG ↦ frameOfCFApproxSpace_entails_iff.mpr
        ⟨frameOfCFApproxSpace_con_iff.mp hXF, ⟨G, Or.inr hG, hrefl (G.1 : Set U.carrier)⟩⟩⟩
  · rintro ⟨T, hTm, hM⟩
    refine ⟨⟨T, hTm⟩, fun F ↦ frameOfCFApproxSpace_entails_iff.mpr ?_⟩
    exact ⟨Or.inr fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem),
      ⟨F, Or.inl rfl, hM F.1 F.2⟩⟩

/-! ### CF-Approximation Space Generated by an Information Frame -/

/-- Elements `(X, i)` of `U = ⋃ {con_i × {i} | i ∈ A}` in `E(A)`. -/
@[ext]
structure FrameToken (A : InfoFrame.{u}) : Type u where
  /-- The consistent finite subset `X ∈ con_i`. -/
  set : Finset A.carrier
  /-- The base node `i ∈ A`. -/
  node : A.carrier
  /-- Consistency of `set` at `node`. -/
  mem_con : set ∈ A.con node

/-- The CF-approximation space `E(A)` generated by an information frame `A`. -/
@[expose]
def cfApproxSpaceOfInfoFrame (A : InfoFrame.{u}) : CFApproxSpace.{u} where
  carrier := FrameToken A
  rel p q := A.entails q.node q.set p.node ∧ A.entailsFin q.node q.set p.set
  trans {p q r} hpq hqr :=
    ⟨A.strong_cut r.mem_con hqr.1 hqr.2 hpq.1,
      fun b hb ↦ A.strong_cut r.mem_con hqr.1 hqr.2 (hpq.2 b hb)⟩
  family := {F : Finset (FrameToken A) | ∃ p : FrameToken A, F = {p}}
  cf {F} hF {K} hKF := by
    classical
    obtain ⟨p, rfl⟩ := hF
    have hK_ent : ∀ q ∈ K, A.entails p.node p.set q.node ∧ A.entailsFin p.node p.set q.set := by
      intro q hq
      obtain ⟨r, hr, hqr⟩ := (GASpace.mem_upperApprox_iff _).mp (hKF hq)
      rw [Finset.mem_coe, Finset.mem_singleton] at hr
      subst hr
      exact hqr
    let Y : Finset A.carrier := K.image FrameToken.node ∪ K.biUnion FrameToken.set
    have hYp : ∀ b ∈ Y, A.entails p.node p.set b := by
      intro b hb
      rcases Finset.mem_union.mp hb with hbNode | hbSet
      · obtain ⟨q, hqK, rfl⟩ := Finset.mem_image.mp hbNode
        exact (hK_ent q hqK).1
      · obtain ⟨q, hqK, hbq⟩ := Finset.mem_biUnion.mp hbSet
        exact (hK_ent q hqK).2 b hbq
    obtain ⟨e, Z, hZe, hpe, hpZ, hZY⟩ := A.interpolation p.mem_con hYp
    let r : FrameToken A := ⟨Z, e, hZe⟩
    refine ⟨{r}, ⟨r, rfl⟩, fun q hqK ↦ ?_, fun s hs ↦ ?_⟩
    · refine (GASpace.mem_upperApprox_iff _).mpr ⟨r, Finset.mem_singleton_self r, ?_⟩
      exact ⟨hZY q.node (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hqK)),
        fun b hb ↦ hZY b (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqK, hb⟩))⟩
    · rw [Finset.mem_coe, Finset.mem_singleton] at hs
      subst hs
      exact (GASpace.mem_upperApprox_iff _).mpr
        ⟨p, Finset.mem_singleton_self p, hpe, fun b hb ↦ hpZ b hb⟩

@[simp]
theorem cfApproxSpaceOfInfoFrame_rel_iff {A : InfoFrame.{u}} {p q : FrameToken A} :
    (cfApproxSpaceOfInfoFrame A).rel p q ↔
      A.entails q.node q.set p.node ∧ A.entailsFin q.node q.set p.set :=
  Iff.rfl

@[simp]
theorem cfApproxSpaceOfInfoFrame_mem_family_iff {A : InfoFrame.{u}}
    {F : Finset (FrameToken A)} :
    F ∈ (cfApproxSpaceOfInfoFrame A).family ↔ ∃ p : FrameToken A, F = {p} :=
  Iff.rfl

@[simp]
theorem cfApproxSpaceOfInfoFrame_mem_upperApprox_singleton_iff {A : InfoFrame.{u}}
    {p q : FrameToken A} :
    q ∈ (cfApproxSpaceOfInfoFrame A).toGASpace.upperApprox ({p} : Set (FrameToken A)) ↔
      A.entails p.node p.set q.node ∧ A.entailsFin p.node p.set q.set := by
  constructor
  · intro h
    obtain ⟨y, hy, hqy⟩ :=
      (GASpace.mem_upperApprox_iff (cfApproxSpaceOfInfoFrame A).toGASpace).mp h
    rw [Set.mem_singleton_iff.mp hy] at hqy
    exact cfApproxSpaceOfInfoFrame_rel_iff.mp hqy
  · intro h
    exact (GASpace.mem_upperApprox_iff (cfApproxSpaceOfInfoFrame A).toGASpace).mpr
      ⟨p, Set.mem_singleton p, cfApproxSpaceOfInfoFrame_rel_iff.mpr h⟩

/-- Theorem `thm-inf-cfa`: `cfApproxSpaceOfInfoFrame A` is topological iff `A` is algebraic, and
satisfies Condition `(M)` whenever `A` has a truth element. -/
theorem thm_inf_cfa (A : InfoFrame.{u}) :
    ((cfApproxSpaceOfInfoFrame A).IsTopological ↔ A.IsAlgebraic) ∧
      ((∃ t : A.carrier, A.IsTruthElement t) → (cfApproxSpaceOfInfoFrame A).HasConditionM) := by
  constructor
  · constructor
    · intro hTop i X hX
      exact cfApproxSpaceOfInfoFrame_rel_iff.mp (hTop ⟨X, i, hX⟩)
    · intro hAlg p
      exact cfApproxSpaceOfInfoFrame_rel_iff.mpr (hAlg p.mem_con)
  · rintro ⟨t, ht⟩
    let p₀ : (cfApproxSpaceOfInfoFrame A).carrier :=
      (⟨∅, t, A.empty_mem_con t⟩ : FrameToken A)
    refine ⟨{p₀}, ⟨p₀, rfl⟩, fun F hF q hq ↦ ?_⟩
    obtain ⟨p, hFp⟩ := hF
    have hq_eq : q = p₀ := by
      rw [Finset.mem_coe, Finset.mem_singleton] at hq
      exact hq
    subst hq_eq
    have hmem : (p : (cfApproxSpaceOfInfoFrame A).carrier) ∈
        (F : Set (cfApproxSpaceOfInfoFrame A).carrier) := by
      have hmem_fin : (p : (cfApproxSpaceOfInfoFrame A).carrier) ∈ F := by
        rw [show F = {(p : (cfApproxSpaceOfInfoFrame A).carrier)} from hFp]
        exact Finset.mem_singleton_self _
      exact Finset.mem_coe.mpr hmem_fin
    refine (GASpace.mem_upperApprox_iff (cfApproxSpaceOfInfoFrame A).toGASpace).mpr
      ⟨p, hmem, cfApproxSpaceOfInfoFrame_rel_iff.mpr ⟨?_, ?_⟩⟩
    · exact A.weakening (A.empty_mem_con p.node) p.mem_con (Finset.empty_subset p.set) (ht p.node)
    · exact fun _ hb ↦ False.elim (Finset.notMem_empty _ hb)

/-! ### Non-Vacuity Check -/

/-- Finite non-vacuity check: there exists a nontrivial topological CF-approximation space on
`Bool` with non-symmetric relation and proper consistent family satisfying Condition `(M)` (and
whose induced information frame `frameOfCFApproxSpace U` is strong, algebraic, and pointed). -/
theorem nonvacuity_cfApproxSpace :
    ∃ U : CFApproxSpace.{0},
      U.IsTopological ∧
      U.HasConditionM ∧
      (∃ x y : U.carrier, U.rel x y ∧ ¬ U.rel y x) ∧
      (∃ F ∈ U.family, F.Nonempty) ∧
      (frameOfCFApproxSpace U).IsStrong ∧
      (frameOfCFApproxSpace U).IsAlgebraic ∧
      (∃ t : (frameOfCFApproxSpace U).carrier, (frameOfCFApproxSpace U).IsTruthElement t) := by
  let U : CFApproxSpace.{0} :=
    { carrier := Bool
      rel := fun x y ↦ x = false → y = false
      trans := fun _ _ _ hxy hyz hx ↦ hyz (hxy hx)
      family := {F : Finset Bool | F = ∅ ∨ F = {false} ∨ F = {true}}
      cf := by
        intro F hF K hKF
        rcases hF with rfl | rfl | rfl
        · have hK : K = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
            obtain ⟨y, hy, _⟩ := (GASpace.mem_upperApprox_iff _).mp (hKF hx)
            exact Finset.notMem_empty y (Finset.mem_coe.mp hy)
          subst hK
          exact ⟨∅, Or.inl rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
            fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
        · refine ⟨{false}, Or.inr (Or.inl rfl), fun x _ ↦ ?_, fun x hx ↦ ?_⟩
          · exact (GASpace.mem_upperApprox_iff _).mpr
              ⟨false, Finset.mem_coe.mpr (Finset.mem_singleton_self false), fun _ ↦ rfl⟩
          · exact (GASpace.mem_upperApprox_iff _).mpr
              ⟨false, Finset.mem_coe.mpr (Finset.mem_singleton_self false), fun _ ↦ rfl⟩
        · by_cases hmem : true ∈ K
          · refine ⟨{true}, Or.inr (Or.inr rfl), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
            · obtain ⟨y, hy, hxy⟩ := (GASpace.mem_upperApprox_iff _).mp (hKF hx)
              rw [Finset.mem_coe, Finset.mem_singleton] at hy
              subst hy
              exact (GASpace.mem_upperApprox_iff _).mpr
                ⟨true, Finset.mem_coe.mpr (Finset.mem_singleton_self true), hxy⟩
            · rw [Finset.mem_coe, Finset.mem_singleton] at hx
              subst hx
              exact (GASpace.mem_upperApprox_iff _).mpr
                ⟨true, Finset.mem_coe.mpr (Finset.mem_singleton_self true),
                  fun h ↦ absurd h (by decide)⟩
          · have hK : K = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
              obtain ⟨y, hy, hxy⟩ := (GASpace.mem_upperApprox_iff _).mp (hKF hx)
              rw [Finset.mem_coe, Finset.mem_singleton] at hy
              subst hy
              cases x
              · exact Bool.noConfusion (hxy rfl)
              · exact hmem hx
            subst hK
            exact ⟨∅, Or.inl rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
              fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩ }
  have hTop : U.IsTopological := fun _ hx ↦ hx
  have hM : U.HasConditionM := hasConditionM_of_empty_mem U (Or.inl rfl)
  obtain ⟨hStrong, hAlg, hTruth⟩ := thm_cfa_inf U
  refine ⟨U, hTop, hM, ⟨true, false, fun _ ↦ rfl, fun h ↦ Bool.noConfusion (h rfl)⟩,
    ⟨{false}, Or.inr (Or.inl rfl), Finset.singleton_nonempty false⟩,
    hStrong, hAlg hTop, hTruth hM⟩

end Papers.arxiv_2502_20991
