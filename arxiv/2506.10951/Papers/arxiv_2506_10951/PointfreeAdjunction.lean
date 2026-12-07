module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Mynard, "On (pre)-approach
   spaces within convergence approach spaces", arXiv:2506.10951v1,
   https://arxiv.org/abs/2506.10951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.CoframeHom
public import PaperLib.Order.Frame.ConvergenceFramePoints
public import PaperLib.Topology.ApproachSpace.ConvergenceApproach
public import PaperLib.Topology.ApproachSpace.Pointfree
public import Papers.arxiv_2506_10951.Defs


/-!
# Pointfree Convergence, the Powerset Adjunction, and `V^{(-)}-Cap`

This module formalizes Section 3.1 of Frédéric Mynard's *"On (pre)-approach spaces within
convergence approach spaces"* (`arXiv:2506.10951v1`), excluding the point-space identification
`pt (V^X)`. Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`:

1. **Pointfree convergence, `P ⊣ pt` adjunction, and refutation of `pt ⊣ P` (Discrepancy #2)**:
   - Identification of `C.Point` with continuous morphisms `C → P(PUnit)`
     (`pointEquivContinuousHomPUnit`), naturality of `powersetHomEquivContinuous` in both
     arguments, the unit isomorphism `pt (P X) ≅ X` (`ptPowerset_isInitial`), and injectivity
     of `preimageFrameHom` and `powersetFrame`.
   - Explicit disproof of the reversed `pt ⊣ P` adjunction on the atomless Boolean frame
     `TopologicalSpace.Opens.regularOpensSublocale ℚ` with constant-`⊥` convergence frame
     `constBotConvergenceFrameRat` and `Bool` equipped with
     `FilterConvergence.topologicalLimit Bool`.
2. **The contravariant embedding `V^{(-)}`**:
   - Injectivity of `compFrameHom`, the contravariant functor
     `pointfreeFunctor : CapCat ⥤ (ConvergenceFrameCat)ᵒᵖ` (`prop:Vfunctor`, `eq:limlambda`), and
     its faithfulness (`pointfreeFunctor_faithful`).
3. **Regularity, adherence, and `V^{(-)}-Cap`**:
   - Adherence identities (`adh_eq_formulas`, `eq:adh`), the characterization of `V^{(-)}-Cap`
     via `**`-regularity and centeredness (`characterization_V_cap`, `cor:Vcapcharacterization`,
     `eq:lambdalim`), and a separation witness on `Bool → unitInterval` showing centeredness
     alone does not force `lambdaOfFrame C (pure true) true = 1`.

## Main declarations

- `Papers.arxiv_2506_10951.pointEquivContinuousHomPUnit`,
  `Papers.arxiv_2506_10951.powersetHomEquivContinuous_natural_frame`,
  `Papers.arxiv_2506_10951.powersetHomEquivContinuous_natural_kent`,
  `Papers.arxiv_2506_10951.ptPowerset_isInitial`,
  `Papers.arxiv_2506_10951.preimageFrameHom_injective`,
  `Papers.arxiv_2506_10951.powersetFrame_injective`: `P ⊣ pt` adjunction naturality, unit
  initiality, and injectivity of `preimageFrameHom` and `powersetFrame`.
- `Papers.arxiv_2506_10951.constBotConvergenceFrameRat`,
  `Papers.arxiv_2506_10951.isEmpty_point_constBotConvergenceFrameRat`,
  `Papers.arxiv_2506_10951.subsingleton_continuous_point_to_bool`,
  `Papers.arxiv_2506_10951.boolIndicatorFrameHom`,
  `Papers.arxiv_2506_10951.boolIndicatorContinuousHom`,
  `Papers.arxiv_2506_10951.nontrivial_continuousHom_powerset_bool_to_constBot`,
  `Papers.arxiv_2506_10951.isEmpty_equiv_refuting_pt_left_adj_powerset`,
  `Papers.arxiv_2506_10951.ConvergenceCoframe`,
  `Papers.arxiv_2506_10951.ConvergenceCoframe.coframePowersetHomEquivContinuous`,
  `Papers.arxiv_2506_10951.ConvergenceCoframe.coframePowersetHomEquivContinuous_natural_coframe`,
  `Papers.arxiv_2506_10951.ConvergenceCoframe.coframePowersetHomEquivContinuous_natural_kent`,
  `Papers.arxiv_2506_10951.ConvergenceCoframe.coframePtPowerset_isInitial`,
  `Papers.arxiv_2506_10951.ConvergenceCoframe.isEmpty_equiv_refuting_coframe_pt_left_adj_powerset`:
  Discrepancy #2 frame and coframe `P ⊣ pt` adjunctions and refutation of `pt ⊣ P` on regular
  opens of `ℚ` and `Bool`.
- `Papers.arxiv_2506_10951.compFrameHom_injective`,
  `Papers.arxiv_2506_10951.pointfreeFunctor`,
  `Papers.arxiv_2506_10951.pointfreeFunctor_faithful`: contravariant embedding `V^{(-)}` and
  faithfulness (`prop:Vfunctor`).
- `Papers.arxiv_2506_10951.adh_eq_formulas`,
  `Papers.arxiv_2506_10951.characterization_V_cap`,
  `Papers.arxiv_2506_10951.exists_isCentered_lambdaOfFrame_pure_ne_one`: adherence calculus,
  `V^{(-)}-Cap` characterization (`cor:Vcapcharacterization`, `eq:lambdalim`), and centered
  non-`**`-regular witness on `Bool → unitInterval`.

## Source correspondence

- `APinCaprevisedApril25.tex` (`arXiv:2506.10951v1`), Section 3.1
  (lines 1227–1419, excluding lines 1310–1328 on `pt (V^X)`):
  - Lines 1249–1279: `eq:ptfreeCont`, `eq:ptconv`, `P ⊣ pt` adjunction
    (`pointEquivContinuousHomPUnit`, `powersetHomEquivContinuous_natural_frame`,
    `powersetHomEquivContinuous_natural_kent`, `ptPowerset_isInitial`,
    `preimageFrameHom_injective`, `powersetFrame_injective`, and Discrepancy #2 refutation
    `isEmpty_equiv_refuting_pt_left_adj_powerset`).
  - Lines 1280–1306: `prop:Vfunctor` and `eq:limlambda` (`compFrameHom_injective`,
    `pointfreeFunctor`, `pointfreeFunctor_faithful`).
  - Lines 1330–1419: `eq:filter**`, `eq:doublestarlim`, `eq:adh`,
    `cor:Vcapcharacterization`, and `eq:lambdalim` (`adh_eq_formulas`, `characterization_V_cap`,
    `exists_isCentered_lambdaOfFrame_pure_ne_one`).

## Formalization notes

- Lines 1263–1270 (Discrepancy #2): the source text reverses the adjunction between Kent
  convergence spaces and `(ConvergenceFrameCat)ᵒᵖ`, writing `pt ⊣ P` and calling `Conv`
  coreflective. In fact `P ⊣ pt` for both frames (`ConvergenceFrame.powersetHomEquivContinuous`)
  and coframes (`ConvergenceCoframe.coframePowersetHomEquivContinuous`), and `pt ⊣ P` is refuted
  in both settings on `TopologicalSpace.Opens.regularOpensSublocale ℚ` with constant-`⊥` limit
  (`isEmpty_equiv_refuting_pt_left_adj_powerset`,
  `ConvergenceCoframe.isEmpty_equiv_refuting_coframe_pt_left_adj_powerset`).
-/

public section

namespace Papers.arxiv_2506_10951

open Filter Topology Topology.ConvergenceApproachSpace Order Order.ConvergenceFrame

universe u v

section PointfreeConvergenceAndAdjunction

/-- Points of a convergence frame `C` correspond bijectively to continuous homomorphisms
`C → P(PUnit)`. -/
@[expose]
def pointEquivContinuousHomPUnit {L : Type u} [Order.Frame L] (C : ConvergenceFrame L) :
    C.Point ≃
      ConvergenceFrame.ContinuousHom C
        (ConvergenceFrame.powersetFrame
          (FilterConvergence.isKentSpace_topologicalLimit (X := PUnit)).1) :=
  let h1 := FilterConvergence.isKentSpace_topologicalLimit (X := PUnit)
  { toFun p :=
      (ConvergenceFrame.powersetHomEquivContinuous h1 C).symm
        ⟨fun _ ↦ p, fun {F} _ _ hmap ↦ by
          have hle : Filter.map (fun _ : PUnit ↦ p) F ≤ pure p := by
            intro s hs
            rw [Filter.mem_map]
            have huniv : (fun _ : PUnit ↦ p) ⁻¹' s = Set.univ := by
              ext u
              exact iff_true_intro (Filter.mem_pure.mp hs)
            rw [huniv]
            exact Filter.univ_mem
          exact (ConvergenceFrame.isKentSpace_ptLimit C).1 hle
            ((ConvergenceFrame.isKentSpace_ptLimit C).2 p) hmap⟩
    invFun φ := (ConvergenceFrame.powersetHomEquivContinuous h1 C φ).1 PUnit.unit
    left_inv _ := Point.ext fun _ ↦ Iff.rfl
    right_inv _ := ContinuousHom.ext fun _ ↦ by
      ext u
      cases u
      rfl }

/-- Evaluation of `pointEquivContinuousHomPUnit`. -/
@[simp]
lemma pointEquivContinuousHomPUnit_apply {L : Type u} [Order.Frame L] (C : ConvergenceFrame L)
    (p : C.Point) (l : L) :
    pointEquivContinuousHomPUnit C p l = { _u : PUnit | p.1 l } := rfl

/-- Evaluation of `(pointEquivContinuousHomPUnit C).symm`. -/
@[simp]
lemma pointEquivContinuousHomPUnit_symm_apply_coe {L : Type u} [Order.Frame L]
    (C : ConvergenceFrame L)
    (φ : ConvergenceFrame.ContinuousHom C
      (ConvergenceFrame.powersetFrame
        (FilterConvergence.isKentSpace_topologicalLimit (X := PUnit)).1))
    (l : L) :
    ((pointEquivContinuousHomPUnit C).symm φ).1 l ↔ PUnit.unit ∈ φ l := Iff.rfl

/-- Naturality of the `P ⊣ pt` adjunction bijection `powersetHomEquivContinuous` in the
convergence-frame argument. -/
lemma powersetHomEquivContinuous_natural_frame {X : Type*} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) {L : Type*} {L' : Type*} [Order.Frame L]
    [Order.Frame L'] {C : ConvergenceFrame L} {C' : ConvergenceFrame L'}
    (g : ConvergenceFrame.ContinuousHom C' C)
    (φ : ConvergenceFrame.ContinuousHom C (ConvergenceFrame.powersetFrame hX.1)) :
    (ConvergenceFrame.powersetHomEquivContinuous hX C' (φ.comp g)).1 =
      ConvergenceFrame.ptMap g ∘ (ConvergenceFrame.powersetHomEquivContinuous hX C φ).1 :=
  funext fun _ ↦ Point.ext fun _ ↦ Iff.rfl

/-- Naturality of the `P ⊣ pt` adjunction bijection `powersetHomEquivContinuous` in the Kent
convergence-space argument. -/
lemma powersetHomEquivContinuous_natural_kent {X : Type*} {X' : Type*}
    {L_X : Filter X → Set X} {L_X' : Filter X' → Set X'}
    (hX : FilterConvergence.IsKentSpace L_X) (hX' : FilterConvergence.IsKentSpace L_X')
    {k : X' → X} (hk : FilterConvergence.IsContinuous L_X' L_X k)
    {L : Type*} [Order.Frame L] (C : ConvergenceFrame L)
    (φ : ConvergenceFrame.ContinuousHom C (ConvergenceFrame.powersetFrame hX.1)) :
    let pk : ConvergenceFrame.ContinuousHom
        (ConvergenceFrame.powersetFrame hX.1) (ConvergenceFrame.powersetFrame hX'.1) :=
      ⟨ConvergenceFrame.preimageFrameHom k,
        (ConvergenceFrame.isContinuous_powersetFrame_iff hX'.1 hX k).mpr hk⟩
    (ConvergenceFrame.powersetHomEquivContinuous hX' C (pk.comp φ)).1 =
      (ConvergenceFrame.powersetHomEquivContinuous hX C φ).1 ∘ k :=
  funext fun _ ↦ Point.ext fun _ ↦ Iff.rfl

/-- The unit `ptPowersetEquiv hX : Point (powersetFrame hX.1) ≃ X` is a convergence
isomorphism in Kent convergence spaces (`pt (P X) ≅ X`). -/
theorem ptPowerset_isInitial {X : Type*} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) :
    Function.Bijective (ConvergenceFrame.ptPowersetEquiv hX) ∧
      FilterConvergence.IsInitial (ConvergenceFrame.powersetFrame hX.1).ptLimit L_X
        (ConvergenceFrame.ptPowersetEquiv hX) :=
  ⟨(ConvergenceFrame.ptPowersetEquiv hX).bijective,
    ConvergenceFrame.isInitial_ptPowersetEquiv hX⟩

/-- `preimageFrameHom` is injective on maps `X → Y`. -/
lemma preimageFrameHom_injective {X Y : Type*} :
    Function.Injective (@ConvergenceFrame.preimageFrameHom X Y) := by
  intro f g h
  funext x
  have hx : x ∈ ConvergenceFrame.preimageFrameHom f {f x} := Set.mem_singleton (f x)
  rw [h, ConvergenceFrame.preimageFrameHom_apply] at hx
  exact (Set.mem_singleton_iff.mp hx).symm

/-- `powersetFrame` is injective on Kent convergence structures on `X`. -/
lemma powersetFrame_injective {X : Type*} {L₁ L₂ : Filter X → Set X}
    (h₁ : FilterConvergence.IsKentSpace L₁) (h₂ : FilterConvergence.IsKentSpace L₂)
    (h : ConvergenceFrame.powersetFrame h₁.1 = ConvergenceFrame.powersetFrame h₂.1) :
    L₁ = L₂ := by
  funext F
  by_cases hF : F.NeBot
  · have hlim := congrArg (fun C : ConvergenceFrame (Set X) ↦
      C.lim (Order.ProperPFilter.ofFilter F)) h
    rw [ConvergenceFrame.powersetFrame_lim, ConvergenceFrame.powersetFrame_lim,
      Order.ProperPFilter.toFilter_ofFilter] at hlim
    exact hlim
  · rw [Filter.not_neBot.mp hF, h₁.apply_bot, h₂.apply_bot]

/-- The constant-`⊥` convergence frame on the atomless Boolean frame of regular opens of `ℚ`. -/
@[expose]
def constBotConvergenceFrameRat :
    ConvergenceFrame (TopologicalSpace.Opens.regularOpensSublocale ℚ) where
  lim _ := ⊥
  monotone_lim _ _ _ := le_rfl

/-- Evaluation formula for `constBotConvergenceFrameRat`. -/
@[simp]
lemma constBotConvergenceFrameRat_lim
    (F : Order.ProperPFilter (TopologicalSpace.Opens.regularOpensSublocale ℚ)) :
    constBotConvergenceFrameRat.lim F = ⊥ := rfl

/-- `constBotConvergenceFrameRat` has no convergence-frame points. -/
theorem isEmpty_point_constBotConvergenceFrameRat :
    IsEmpty constBotConvergenceFrameRat.Point :=
  ⟨fun p ↦ TopologicalSpace.Opens.instIsEmptyPTRegularOpensSublocaleRat.false p.1⟩

/-- Every type of continuous maps from `constBotConvergenceFrameRat.Point` to `Bool` is a
subsingleton. -/
theorem subsingleton_continuous_point_to_bool :
    Subsingleton
      {f : constBotConvergenceFrameRat.Point → Bool //
        FilterConvergence.IsContinuous constBotConvergenceFrameRat.ptLimit
          (FilterConvergence.topologicalLimit Bool) f} :=
  ⟨fun _ _ ↦ Subtype.ext (funext fun p ↦ isEmpty_point_constBotConvergenceFrameRat.elim p)⟩

/-- Frame homomorphism `Set Bool → regularOpensSublocale ℚ` sending `s` to `⊤` iff `b ∈ s`. -/
@[expose]
noncomputable def boolIndicatorFrameHom (b : Bool) :
    FrameHom (Set Bool) (TopologicalSpace.Opens.regularOpensSublocale ℚ) where
  toFun s := by
    classical
    exact if b ∈ s then ⊤ else ⊥
  map_inf' s t := by
    classical
    by_cases hs : b ∈ s <;> by_cases ht : b ∈ t
    · have hst : b ∈ s ⊓ t := ⟨hs, ht⟩
      rw [ite_eq_left hst, ite_eq_left hs, ite_eq_left ht, top_inf_eq]
    · have hst : b ∉ s ⊓ t := fun h ↦ ht h.2
      rw [ite_eq_right hst, ite_eq_left hs, ite_eq_right ht, inf_bot_eq]
    · have hst : b ∉ s ⊓ t := fun h ↦ hs h.1
      rw [ite_eq_right hst, ite_eq_right hs, ite_eq_left ht, bot_inf_eq]
    · have hst : b ∉ s ⊓ t := fun h ↦ hs h.1
      rw [ite_eq_right hst, ite_eq_right hs, ite_eq_right ht, bot_inf_eq]
  map_top' := by
    classical
    exact ite_eq_left (Set.mem_univ b)
  map_sSup' S := by
    classical
    by_cases hb : b ∈ sSup S
    · obtain ⟨s, hsS, hbs⟩ := Set.mem_sUnion.mp hb
      conv_lhs => rw [ite_eq_left hb]
      refine (top_unique ?_).symm
      have htop : (if b ∈ s then
          (⊤ : TopologicalSpace.Opens.regularOpensSublocale ℚ) else ⊥) = ⊤ := ite_eq_left hbs
      exact htop.symm.le.trans (le_sSup ⟨s, hsS, rfl⟩)
    · rw [ite_eq_right hb]
      refine (le_bot_iff.mp (sSup_le ?_)).symm
      rintro _ ⟨s, hsS, rfl⟩
      have hbs : b ∉ s := fun h ↦ hb (Set.mem_sUnion.mpr ⟨s, hsS, h⟩)
      have hbot : (if b ∈ s then
          (⊤ : TopologicalSpace.Opens.regularOpensSublocale ℚ) else ⊥) = ⊥ := ite_eq_right hbs
      exact hbot.le

/-- Evaluation formula for `boolIndicatorFrameHom`. -/
lemma boolIndicatorFrameHom_apply (b : Bool) (s : Set Bool) :
    boolIndicatorFrameHom b s =
      @ite (TopologicalSpace.Opens.regularOpensSublocale ℚ) (b ∈ s)
        (Classical.propDecidable _) ⊤ ⊥ := rfl

/-- Continuous frame homomorphism from `powersetFrame (topologicalLimit Bool)` to
`constBotConvergenceFrameRat` induced by `b : Bool`. -/
@[expose]
noncomputable def boolIndicatorContinuousHom (b : Bool) :
    ConvergenceFrame.ContinuousHom
      (ConvergenceFrame.powersetFrame
        (FilterConvergence.isKentSpace_topologicalLimit (X := Bool)).1)
      constBotConvergenceFrameRat where
  toFrameHom := boolIndicatorFrameHom b
  continuous' _ := bot_le

/-- Evaluation formula for `boolIndicatorContinuousHom`. -/
@[simp]
lemma boolIndicatorContinuousHom_apply (b : Bool) (s : Set Bool) :
    boolIndicatorContinuousHom b s = boolIndicatorFrameHom b s := rfl

/-- There are at least two distinct continuous frame homomorphisms from
`powersetFrame (topologicalLimit Bool)` to `constBotConvergenceFrameRat`. -/
theorem nontrivial_continuousHom_powerset_bool_to_constBot :
    Nontrivial
      (ConvergenceFrame.ContinuousHom
        (ConvergenceFrame.powersetFrame
          (FilterConvergence.isKentSpace_topologicalLimit (X := Bool)).1)
        constBotConvergenceFrameRat) := by
  refine ⟨⟨boolIndicatorContinuousHom true, boolIndicatorContinuousHom false, fun heq ↦ ?_⟩⟩
  have h := congrArg
    (fun φ : ConvergenceFrame.ContinuousHom
      (ConvergenceFrame.powersetFrame
        (FilterConvergence.isKentSpace_topologicalLimit (X := Bool)).1)
      constBotConvergenceFrameRat ↦ φ {true}) heq
  have htrue : boolIndicatorContinuousHom true {true} = ⊤ := by
    classical
    exact ite_eq_left (Set.mem_singleton true)
  have hfalse : boolIndicatorContinuousHom false {true} = ⊥ := by
    classical
    exact ite_eq_right (by decide : false ∉ ({true} : Set Bool))
  rw [htrue, hfalse] at h
  have hne : (⊤ : TopologicalSpace.Opens.regularOpensSublocale ℚ) ≠ ⊥ :=
    @top_ne_bot (TopologicalSpace.Opens.regularOpensSublocale ℚ) _ _
      TopologicalSpace.Opens.nontrivial_regularOpensSublocale_rat
  exact hne h

/-- Refutation of `pt ⊣ P`: there is no bijection between continuous frame homomorphisms
`P(Bool) → C_B` and continuous maps `pt(C_B) → Bool` for
`C_B = constBotConvergenceFrameRat`. -/
theorem isEmpty_equiv_refuting_pt_left_adj_powerset :
    IsEmpty
      (ConvergenceFrame.ContinuousHom
        (ConvergenceFrame.powersetFrame
          (FilterConvergence.isKentSpace_topologicalLimit (X := Bool)).1)
        constBotConvergenceFrameRat ≃
        {f : constBotConvergenceFrameRat.Point → Bool //
          FilterConvergence.IsContinuous constBotConvergenceFrameRat.ptLimit
            (FilterConvergence.topologicalLimit Bool) f}) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨φ₁, φ₂, hne⟩ := nontrivial_continuousHom_powerset_bool_to_constBot
  exact hne (e.injective (subsingleton_continuous_point_to_bool.elim (e φ₁) (e φ₂)))

end PointfreeConvergenceAndAdjunction

section PointfreeFunctor

/-- `compFrameHom` is injective on functions `X → Y`. -/
lemma compFrameHom_injective {X Y : Type*} :
    Function.Injective (@compFrameHom X Y) := by
  intro f g h
  funext x
  have hx := congrFun (congrArg (fun φ : FrameHom (Y → unitInterval) (X → unitInterval) ↦
    φ (theta {f x})) h) x
  rw [compFrameHom_apply, compFrameHom_apply, Function.comp_apply, Function.comp_apply,
    theta_apply_mem (Set.mem_singleton (f x))] at hx
  by_contra hne
  have h0 : theta {f x} (g x) = 0 :=
    theta_apply_notMem (fun hmem ↦ hne (Set.mem_singleton_iff.mp hmem).symm)
  rw [h0] at hx
  exact one_ne_zero hx

/-- Contravariant functor `V^{(-)} : CapCat ⥤ (ConvergenceFrameCat)ᵒᵖ`. -/
@[expose]
noncomputable def pointfreeFunctor :
    CategoryTheory.Functor CategoryTheory.CapCat.{u}
      (CategoryTheory.ConvergenceFrameCat.{u})ᵒᵖ where
  obj X := Opposite.op (CategoryTheory.ConvergenceFrameCat.of (pointfreeLimit X))
  map f :=
    Quiver.Hom.op
      (⟨compFrameHom f.toFun,
        (isContraction_iff_isContinuous_compFrameHom f.toFun).mp f.isContraction⟩ :
        ConvergenceFrame.ContinuousHom (pointfreeLimit _) (pointfreeLimit _))
  map_id _ := Quiver.Hom.unop_inj (CategoryTheory.ConvergenceFrameCat.hom_ext fun _ ↦ rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (CategoryTheory.ConvergenceFrameCat.hom_ext fun _ ↦ rfl)

/-- `pointfreeFunctor` is faithful. -/
theorem pointfreeFunctor_faithful : pointfreeFunctor.{u}.Faithful where
  map_injective {X Y f g} h := by
    have hunop : (pointfreeFunctor.map f).unop = (pointfreeFunctor.map g).unop := by rw [h]
    change (⟨compFrameHom f.toFun,
      (isContraction_iff_isContinuous_compFrameHom f.toFun).mp f.isContraction⟩ :
      ConvergenceFrame.ContinuousHom (pointfreeLimit Y) (pointfreeLimit X)) =
      ⟨compFrameHom g.toFun,
        (isContraction_iff_isContinuous_compFrameHom g.toFun).mp g.isContraction⟩ at hunop
    have hframe : compFrameHom f.toFun = compFrameHom g.toFun := by
      refine FrameHom.ext fun k ↦ ?_
      exact congrArg (fun φ : ConvergenceFrame.ContinuousHom
        (pointfreeLimit Y) (pointfreeLimit X) ↦ φ k) hunop
    exact Contraction.ext (compFrameHom_injective hframe)

end PointfreeFunctor

section RegularityCenterednessAndVcap

/-- Adherence identities in any convergence frame `C`: `adhFilter F` equals the join over
meshing proper filters, over finer proper filters, and over maximal proper filters containing `F`,
with `adhFilter U = C.lim U` on maximal proper filters and
`adhElem l = ⨆ (U maximal, l ∈ U), lim U`. -/
theorem adh_eq_formulas {L : Type*} [Order.Frame L] (C : ConvergenceFrame L)
    (F : Order.ProperPFilter L) (l : L) :
    C.adhFilter F = (⨆ H : Order.ProperPFilter L, ⨆ (_ : H.Mesh F), C.lim H) ∧
    C.adhFilter F = (⨆ H : Order.ProperPFilter L, ⨆ (_ : F ≤ H), C.lim H) ∧
    C.adhFilter F =
      (⨆ U : Order.ProperPFilter L, ⨆ (_ : U.IsMaximal), ⨆ (_ : F ≤ U), C.lim U) ∧
    (∀ U : Order.ProperPFilter L, U.IsMaximal → C.adhFilter U = C.lim U) ∧
    C.adhElem l =
      (⨆ U : Order.ProperPFilter L, ⨆ (_ : U.IsMaximal), ⨆ (_ : l ∈ U), C.lim U) :=
  ⟨C.adhFilter_eq_iSup_mesh F, C.adhFilter_eq_iSup_le F, C.adhFilter_eq_iSup_isMaximal F,
    fun _ hU ↦ C.adhFilter_isMaximal hU, C.adhElem_eq_iSup_isMaximal l⟩

/-- When `C` is `**`-regular and centered, `lambdaOfFrame C` gives the `limit` of
`approachOfPointfree C hreg hcent` and satisfies `(pointfreeLimit _).lim = C`. -/
theorem characterization_V_cap {X : Type u} (C : ConvergenceFrame (X → unitInterval)) :
    (C.IsDoubleStarRegular ∧ C.IsCentered ↔
      ∃ inst : ConvergenceApproachSpace X, @pointfreeLimit X inst = C) ∧
    (∀ (hreg : C.IsDoubleStarRegular) (hcent : C.IsCentered),
      @limit X (approachOfPointfree C hreg hcent) = lambdaOfFrame C ∧
      (∀ x : X, lambdaOfFrame C (pure x) x = 1) ∧
      @pointfreeLimit X (approachOfPointfree C hreg hcent) = C) :=
  ⟨isDoubleStarRegular_and_isCentered_iff_exists_approach C,
    fun hreg hcent ↦
      ⟨rfl, fun x ↦ @pure_limit X (approachOfPointfree C hreg hcent) x,
        pointfreeLimit_approachOfPointfree C hreg hcent⟩⟩

/-- Separation witness showing centeredness alone (without `**`-regularity) does not ensure
`lambdaOfFrame C (pure x) x = 1`: `maximalTopFrame (Bool → unitInterval)` is centered, yet
`lambdaOfFrame C (pure true) true = 0`. -/
theorem exists_isCentered_lambdaOfFrame_pure_ne_one :
    ∃ C : ConvergenceFrame (Bool → unitInterval),
      C.IsCentered ∧ lambdaOfFrame C (pure true) true ≠ 1 := by
  let C := ConvergenceFrame.maximalTopFrame (Bool → unitInterval)
  refine ⟨C, ConvergenceFrame.isCentered_maximalTopFrame (Bool → unitInterval), ?_⟩
  rw [lambdaOfFrame_of_neBot C Filter.pure_neBot, thetaImage_pure]
  let f : Bool → unitInterval := fun b ↦ if b then ⟨1 / 2, by norm_num, by norm_num⟩ else 0
  have hf_ne : f ≠ ⊥ := fun h ↦ by
    have ht := congrFun h true
    rw [Pi.bot_apply] at ht
    have hval := congrArg Subtype.val ht
    norm_num [f] at hval
  let P := Order.ProperPFilter.principal (theta ({true} : Set Bool))
    (theta_ne_bot (Set.singleton_nonempty true))
  let Q := Order.ProperPFilter.principal f hf_ne
  have hPQ : P ≤ Q := by
    rw [Order.ProperPFilter.principal_le_principal_iff]
    intro b
    cases b
    · rw [theta_apply_notMem (by decide : false ∉ ({true} : Set Bool))]
      exact bot_le
    · rw [theta_apply_mem (Set.mem_singleton true)]
      exact unitInterval.le_one _
  have hnotmax : ¬ P.IsMaximal := fun hmax ↦ by
    have heq : P = Q := hmax Q hPQ
    have hfP : f ∈ P := heq ▸ Order.ProperPFilter.mem_principal.mpr le_rfl
    have hle := Order.ProperPFilter.mem_principal.mp hfP true
    rw [theta_apply_mem (Set.mem_singleton true)] at hle
    have hval := Subtype.coe_le_coe.mpr hle
    norm_num [f] at hval
  have hbot : C.lim P = ⊥ := by
    classical
    exact ite_eq_right hnotmax
  rw [hbot, Pi.bot_apply]
  exact zero_ne_one

end RegularityCenterednessAndVcap

section CoframePowersetAdjunction

/-- A convergence coframe `(L, lim)` consists of a coframe `L` together with a monotone limit
operator `lim : Order.ProperPFilter L → L`. -/
structure ConvergenceCoframe (L : Type u) [Order.Coframe L] where
  /-- Limit operator sending each proper order filter on `L` to an element of `L`. -/
  lim : Order.ProperPFilter L → L
  /-- Monotonicity of `lim` with respect to proper filter inclusion. -/
  monotone_lim : Monotone lim

namespace ConvergenceCoframe

section Basic

variable {L : Type u} [Order.Coframe L]

/-- Extensionality for `ConvergenceCoframe`. -/
@[ext]
lemma ext {C₁ C₂ : ConvergenceCoframe L} (h : ∀ F, C₁.lim F = C₂.lim F) : C₁ = C₂ := by
  cases C₁; cases C₂; congr; exact funext h

/-- Monotonicity of `C.lim`. -/
lemma lim_mono (C : ConvergenceCoframe L) {F G : Order.ProperPFilter L} (h : F ≤ G) :
    C.lim F ≤ C.lim G :=
  C.monotone_lim h

/-- Preimage proper filter along a `CoframeHom`. -/
@[expose]
def comapFilter {L' : Type v} [Order.Coframe L'] (φ : CoframeHom L L')
    (F : Order.ProperPFilter L') : Order.ProperPFilter L where
  toPFilter :=
    { dual :=
        { carrier := {x : Lᵒᵈ | φ (OrderDual.ofDual x) ∈ F}
          lower' := fun _ _ h hx ↦ F.mem_of_le (OrderHomClass.mono φ h) hx
          nonempty' := ⟨OrderDual.toDual ⊤, by simp⟩
          directed' := fun a ha b hb ↦
            ⟨OrderDual.toDual (OrderDual.ofDual a ⊓ OrderDual.ofDual b), by
              change φ (OrderDual.ofDual a ⊓ OrderDual.ofDual b) ∈ F
              rw [InfHomClass.map_inf]
              exact F.inf_mem ha hb, le_sup_left, le_sup_right⟩ } }
  bot_notMem' h := by
    change φ ⊥ ∈ F at h
    rw [BotHomClass.map_bot] at h
    exact F.bot_notMem h

@[simp, grind =]
lemma mem_comapFilter_iff {L' : Type v} [Order.Coframe L'] (φ : CoframeHom L L')
    (F : Order.ProperPFilter L') (x : L) :
    x ∈ comapFilter φ F ↔ φ x ∈ F := Iff.rfl

/-- Proper filter `{l : L | φ l}` associated to a coframe point `φ : CoframeHom L Prop`. -/
@[expose]
def ofCoframeHom (φ : CoframeHom L Prop) : Order.ProperPFilter L where
  toPFilter :=
    { dual :=
        { carrier := {l : Lᵒᵈ | φ (OrderDual.ofDual l)}
          lower' := fun _ _ h ha ↦ (OrderHomClass.mono φ h : _ → _) ha
          nonempty' := ⟨OrderDual.toDual ⊤, by simp⟩
          directed' := fun a ha b hb ↦
            ⟨OrderDual.toDual (OrderDual.ofDual a ⊓ OrderDual.ofDual b), by
              change φ (OrderDual.ofDual a ⊓ OrderDual.ofDual b)
              rw [InfHomClass.map_inf]
              exact ⟨ha, hb⟩, le_sup_left, le_sup_right⟩ } }
  bot_notMem' h := by
    change φ ⊥ at h
    rw [BotHomClass.map_bot] at h
    exact h

@[simp, grind =]
lemma mem_ofCoframeHom_iff (φ : CoframeHom L Prop) (l : L) :
    l ∈ ofCoframeHom φ ↔ φ l := Iff.rfl

/-- Pointfree continuity condition for a coframe homomorphism `φ : CoframeHom L₁ L₂`. -/
@[expose]
def IsContinuous {L₁ : Type u} {L₂ : Type v} [Order.Coframe L₁] [Order.Coframe L₂]
    (C₁ : ConvergenceCoframe L₁) (C₂ : ConvergenceCoframe L₂) (φ : CoframeHom L₁ L₂) : Prop :=
  ∀ F : Order.ProperPFilter L₂, C₂.lim F ≤ φ (C₁.lim (comapFilter φ F))

/-- Bundled continuous coframe homomorphism between convergence coframes. -/
@[ext]
structure ContinuousHom {L₁ : Type u} {L₂ : Type v} [Order.Coframe L₁] [Order.Coframe L₂]
    (C₁ : ConvergenceCoframe L₁) (C₂ : ConvergenceCoframe L₂) where
  /-- Underlying coframe homomorphism. -/
  toCoframeHom : CoframeHom L₁ L₂
  /-- Pointfree continuity condition. -/
  continuous' : C₁.IsContinuous C₂ toCoframeHom

/-- Function coercion for `ConvergenceCoframe.ContinuousHom`. -/
scoped instance instFunLikeContinuousHom {L₁ : Type u} {L₂ : Type v}
    [Order.Coframe L₁] [Order.Coframe L₂]
    {C₁ : ConvergenceCoframe L₁} {C₂ : ConvergenceCoframe L₂} :
    FunLike (ContinuousHom C₁ C₂) L₁ L₂ where
  coe f := f.toCoframeHom
  coe_injective _ _ h := ContinuousHom.ext (DFunLike.coe_injective h)

@[simp]
lemma ContinuousHom.coe_mk {L₁ : Type u} {L₂ : Type v}
    [Order.Coframe L₁] [Order.Coframe L₂]
    {C₁ : ConvergenceCoframe L₁} {C₂ : ConvergenceCoframe L₂}
    (φ : CoframeHom L₁ L₂) (hφ : C₁.IsContinuous C₂ φ) :
    ⇑(ContinuousHom.mk φ hφ) = φ := rfl

/-- Composition of continuous coframe homomorphisms. -/
@[expose]
def ContinuousHom.comp {L₁ L₂ L₃ : Type*} [Order.Coframe L₁] [Order.Coframe L₂]
    [Order.Coframe L₃] {C₁ : ConvergenceCoframe L₁} {C₂ : ConvergenceCoframe L₂}
    {C₃ : ConvergenceCoframe L₃} (g : ContinuousHom C₂ C₃) (f : ContinuousHom C₁ C₂) :
    ContinuousHom C₁ C₃ where
  toCoframeHom := g.toCoframeHom.comp f.toCoframeHom
  continuous' F := by
    have h1 := g.continuous' F
    have h2 := f.continuous' (comapFilter g.toCoframeHom F)
    have hle : comapFilter (g.toCoframeHom.comp f.toCoframeHom) F =
        comapFilter f.toCoframeHom (comapFilter g.toCoframeHom F) :=
      Order.ProperPFilter.ext fun _ ↦ Iff.rfl
    rw [hle]
    exact h1.trans (OrderHomClass.mono g.toCoframeHom h2)

end Basic

section Points

variable {L : Type u} [Order.Coframe L]

/-- Points of a convergence coframe `C`: coframe homomorphisms `φ : CoframeHom L Prop`
satisfying centeredness `φ (C.lim (ofCoframeHom φ))`. -/
@[expose]
def Point (C : ConvergenceCoframe L) : Type u :=
  {φ : CoframeHom L Prop // φ (C.lim (ofCoframeHom φ))}

/-- Extensionality for `ConvergenceCoframe.Point`. -/
@[ext]
lemma Point.ext {C : ConvergenceCoframe L} {φ₁ φ₂ : Point C}
    (h : ∀ l : L, φ₁.1 l ↔ φ₂.1 l) : φ₁ = φ₂ :=
  Subtype.ext (CoframeHom.ext fun l ↦ propext (h l))

/-- Dual filter `F^∘ = {l : L | {φ : Point C | φ.1 l} ∈ F}` on a convergence coframe. -/
@[expose]
def circFilter (C : ConvergenceCoframe L) (F : Filter (Point C)) (hF : F.NeBot) :
    Order.ProperPFilter L where
  toPFilter :=
    { dual :=
        { carrier := {l : Lᵒᵈ | {φ : Point C | φ.1 (OrderDual.ofDual l)} ∈ F}
          lower' := fun _ _ h hx ↦ Filter.mem_of_superset hx fun φ hφ ↦
            (OrderHomClass.mono φ.1 h : _ → _) hφ
          nonempty' := ⟨OrderDual.toDual ⊤, by
            have huniv : {φ : Point C | φ.1 ⊤} = Set.univ := by
              ext φ; simp [TopHomClass.map_top]
            change {φ : Point C | φ.1 ⊤} ∈ F
            rw [huniv]
            exact Filter.univ_mem⟩
          directed' := fun a ha b hb ↦
            ⟨OrderDual.toDual (OrderDual.ofDual a ⊓ OrderDual.ofDual b), by
              have hinter : {φ : Point C | φ.1 (OrderDual.ofDual a ⊓ OrderDual.ofDual b)} =
                  {φ : Point C | φ.1 (OrderDual.ofDual a)} ∩
                    {φ : Point C | φ.1 (OrderDual.ofDual b)} := by
                ext φ
                change φ.1 (OrderDual.ofDual a ⊓ OrderDual.ofDual b) ↔
                  φ.1 (OrderDual.ofDual a) ∧ φ.1 (OrderDual.ofDual b)
                rw [InfHomClass.map_inf]
                rfl
              change {φ : Point C | φ.1 (OrderDual.ofDual a ⊓ OrderDual.ofDual b)} ∈ F
              rw [hinter]
              exact Filter.inter_mem ha hb, le_sup_left, le_sup_right⟩ } }
  bot_notMem' h := by
    have hempty : {φ : Point C | φ.1 ⊥} = ∅ := by
      ext φ
      change φ.1 ⊥ ↔ False
      rw [BotHomClass.map_bot]
      rfl
    change {φ : Point C | φ.1 ⊥} ∈ F at h
    rw [hempty] at h
    exact hF.ne (Filter.empty_mem_iff_bot.mp h)

@[simp, grind =]
lemma mem_circFilter_iff (C : ConvergenceCoframe L) (F : Filter (Point C)) (hF : F.NeBot)
    (l : L) :
    l ∈ C.circFilter F hF ↔ {φ : Point C | φ.1 l} ∈ F := by rfl

/-- Kent convergence limit operator on `ConvergenceCoframe.Point C`. -/
@[expose]
def ptLimit (C : ConvergenceCoframe L) (F : Filter (Point C)) : Set (Point C) :=
  {φ : Point C | ∀ hF : F.NeBot, φ.1 (C.lim (C.circFilter F hF))}

lemma mem_ptLimit_iff_of_neBot (C : ConvergenceCoframe L) {F : Filter (Point C)} (hF : F.NeBot)
    {φ : Point C} :
    φ ∈ C.ptLimit F ↔ φ.1 (C.lim (C.circFilter F hF)) := ⟨fun h ↦ h hF, fun h _ ↦ h⟩

/-- `(C.Point, C.ptLimit)` is a Kent convergence space. -/
theorem isKentSpace_ptLimit (C : ConvergenceCoframe L) :
    FilterConvergence.IsKentSpace C.ptLimit := by
  refine ⟨fun {F G} hFG φ hφ hF ↦ ?_, fun φ _ ↦ ?_⟩
  · have hG : G.NeBot := hF.mono hFG
    have hcirc : C.circFilter G hG ≤ C.circFilter F hF := fun l hl ↦ hFG hl
    exact (OrderHomClass.mono φ.1 (C.lim_mono hcirc) : _ → _) (hφ hG)
  · have hcirc : C.circFilter (pure φ) Filter.pure_neBot = ofCoframeHom φ.1 :=
      Order.ProperPFilter.ext fun _ ↦ Iff.rfl
    rw [hcirc]
    exact φ.2

/-- Contravariant action `ptMap φ : C₂.Point → C₁.Point` on coframe points. -/
@[expose]
def ptMap {L₁ : Type u} {L₂ : Type v} [Order.Coframe L₁] [Order.Coframe L₂]
    {C₁ : ConvergenceCoframe L₁} {C₂ : ConvergenceCoframe L₂}
    (φ : ContinuousHom C₁ C₂) (ψ : Point C₂) : Point C₁ :=
  ⟨ψ.1.comp φ.toCoframeHom, by
    have hcont := φ.continuous' (ofCoframeHom ψ.1)
    have hcomap : ofCoframeHom (ψ.1.comp φ.toCoframeHom) = comapFilter φ.toCoframeHom
        (ofCoframeHom ψ.1) :=
      Order.ProperPFilter.ext fun _ ↦ Iff.rfl
    rw [hcomap, CoframeHom.comp_apply]
    exact (OrderHomClass.mono ψ.1 hcont : _ → _) ψ.2⟩

lemma ptMap_apply_coe {L₁ : Type u} {L₂ : Type v} [Order.Coframe L₁] [Order.Coframe L₂]
    {C₁ : ConvergenceCoframe L₁} {C₂ : ConvergenceCoframe L₂}
    (φ : ContinuousHom C₁ C₂) (ψ : Point C₂) (l : L₁) :
    (ptMap φ ψ).1 l = ψ.1 (φ l) := rfl

end Points

section Adjunction

private lemma prop_sInf_image_iff {α : Type*} {P : α → Prop} {S : Set α} :
    sInf (P '' S) ↔ ∀ a ∈ S, P a := by
  simp only [sInf_Prop_eq, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

private lemma set_mem_sInf_iff {α : Type*} {x : α} {S : Set (Set α)} :
    x ∈ sInf S ↔ ∀ s ∈ S, x ∈ s := by
  rw [Set.sInf_eq_sInter, Set.mem_sInter]

/-- Preimage along `f : X → Y` as a `CoframeHom (Set Y) (Set X)`. -/
@[expose]
def preimageCoframeHom {X : Type u} {Y : Type v} (f : X → Y) : CoframeHom (Set Y) (Set X) where
  toFun s := f ⁻¹' s
  map_sup' _ _ := rfl
  map_bot' := rfl
  map_sInf' S := by ext x; simp

@[simp]
lemma preimageCoframeHom_apply {X : Type u} {Y : Type v} (f : X → Y) (s : Set Y) :
    preimageCoframeHom f s = f ⁻¹' s := rfl

/-- Powerset convergence coframe `P(X, L_X)` on `Set X`. -/
@[expose]
def powersetCoframe {X : Type u} {L_X : Filter X → Set X}
    (hL : FilterConvergence.IsPreconvergence L_X) : ConvergenceCoframe (Set X) where
  lim F := L_X F.toFilter
  monotone_lim _ _ hFG := hL (Order.ProperPFilter.toFilter_le_iff.mp hFG)

@[simp]
lemma powersetCoframe_lim {X : Type u} {L_X : Filter X → Set X}
    (hL : FilterConvergence.IsPreconvergence L_X) (F : Order.ProperPFilter (Set X)) :
    (powersetCoframe hL).lim F = L_X F.toFilter := rfl

/-- Continuity of `preimageCoframeHom f` between powerset convergence coframes matches
`FilterConvergence.IsContinuous L_X L_Y f`. -/
theorem isContinuous_powersetCoframe_iff {X : Type u} {Y : Type v} {L_X : Filter X → Set X}
    {L_Y : Filter Y → Set Y} (hX : FilterConvergence.IsPreconvergence L_X)
    (hY : FilterConvergence.IsKentSpace L_Y) (f : X → Y) :
    (powersetCoframe hY.1).IsContinuous (powersetCoframe hX) (preimageCoframeHom f) ↔
      FilterConvergence.IsContinuous L_X L_Y f := by
  rw [FilterConvergence.isContinuous_iff]
  refine ⟨fun hc F x hx ↦ ?_, fun hf G x hx ↦ ?_⟩
  · by_cases hF : F.NeBot
    · let P := @Order.ProperPFilter.ofFilter X F hF
      have hcomap : comapFilter (preimageCoframeHom f) P =
          @Order.ProperPFilter.ofFilter Y (Filter.map f F) (hF.map f) :=
        Order.ProperPFilter.ext fun _ ↦ Iff.rfl
      have hle := hc P
      rw [powersetCoframe_lim, powersetCoframe_lim, hcomap,
        Order.ProperPFilter.toFilter_ofFilter, Order.ProperPFilter.toFilter_ofFilter] at hle
      exact hle hx
    · rw [Filter.not_neBot.mp hF, Filter.map_bot, hY.apply_bot]
      trivial
  · have hcomap : (comapFilter (preimageCoframeHom f) G).toFilter = Filter.map f G.toFilter :=
      Filter.ext fun _ ↦ Iff.rfl
    rw [powersetCoframe_lim] at hx ⊢
    rw [hcomap]
    exact hf hx

/-- `P ⊣ pt` adjunction over coframes: continuous coframe homomorphisms `C → P(X)`
correspond bijectively to continuous maps `X → pt(C)`. -/
@[expose]
def coframePowersetHomEquivContinuous {X : Type v} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) {L : Type u} [Order.Coframe L]
    (C : ConvergenceCoframe L) :
    ContinuousHom C (powersetCoframe hX.1) ≃
      {f : X → Point C // FilterConvergence.IsContinuous L_X C.ptLimit f} where
  toFun φ :=
    ⟨fun x ↦
      let ψ : CoframeHom L Prop :=
        { toFun l := x ∈ φ l
          map_sup' a b := propext (by
            change x ∈ (φ.toCoframeHom (a ⊔ b)) ↔ x ∈ φ.toCoframeHom a ∨ x ∈ φ.toCoframeHom b
            rw [SupHomClass.map_sup]
            rfl)
          map_bot' := propext (by
            change x ∈ (φ.toCoframeHom ⊥) ↔ False
            rw [BotHomClass.map_bot]
            rfl)
          map_sInf' S := propext (by
            change x ∈ (φ.toCoframeHom (sInf S)) ↔ sInf ((fun l ↦ x ∈ φ l) '' S)
            rw [sInfHomClass.map_sInf, Set.sInf_eq_sInter, Set.mem_sInter, sInf_Prop_eq]
            simp only [Set.mem_image, forall_exists_index, and_imp,
              forall_apply_eq_imp_iff₂]
            rfl) }
      ⟨ψ, by
        let P := Order.ProperPFilter.ofFilter (pure x)
        have hcomap : comapFilter φ.toCoframeHom P = ofCoframeHom ψ :=
          Order.ProperPFilter.ext fun _ ↦ Iff.rfl
        rw [← hcomap]
        exact φ.continuous' P (hX.isCentered x)⟩, fun F x hx hmap ↦ by
      let P := @Order.ProperPFilter.ofFilter X F hmap.of_map
      have hcomap : comapFilter φ.toCoframeHom P = C.circFilter (Filter.map _ F) hmap :=
        Order.ProperPFilter.ext fun _ ↦ Iff.rfl
      have hcont := φ.continuous' P
      rw [powersetCoframe_lim, Order.ProperPFilter.toFilter_ofFilter, hcomap] at hcont
      exact hcont hx⟩
  invFun f :=
    let ψ : CoframeHom L (Set X) :=
      { toFun l := {x : X | (f.1 x).1 l}
        map_sup' a b := by
          ext x
          change (f.1 x).1 (a ⊔ b) ↔ (f.1 x).1 a ∨ (f.1 x).1 b
          rw [SupHomClass.map_sup]
          rfl
        map_bot' := by
          ext x
          change (f.1 x).1 ⊥ ↔ False
          rw [BotHomClass.map_bot]
          rfl
        map_sInf' S := by
          ext x
          simp only [sInfHomClass.map_sInf, Set.sInf_eq_sInter, Set.mem_sInter, sInf_Prop_eq,
            Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
            Set.mem_ofPred_eq] }
    ⟨ψ, fun G x hx ↦ by
      have hmap : (Filter.map f.1 G.toFilter).NeBot := G.toFilter_neBot.map f.1
      have hcirc : comapFilter ψ G = C.circFilter (Filter.map f.1 G.toFilter) hmap :=
        Order.ProperPFilter.ext fun _ ↦ Iff.rfl
      have hcont := f.2 hx hmap
      rw [← hcirc] at hcont
      exact hcont⟩
  left_inv φ := by ext l x; rfl
  right_inv f := Subtype.ext <| funext fun x ↦ Point.ext fun l ↦ Iff.rfl

/-- Forward evaluation of `coframePowersetHomEquivContinuous`. -/
@[simp]
lemma coframePowersetHomEquivContinuous_apply {X : Type v} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) {L : Type u} [Order.Coframe L]
    (C : ConvergenceCoframe L) (φ : ContinuousHom C (powersetCoframe hX.1)) (x : X) (l : L) :
    ((coframePowersetHomEquivContinuous hX C φ).1 x).1 l ↔ x ∈ φ l := by rfl

/-- Inverse evaluation of `coframePowersetHomEquivContinuous`. -/
@[simp]
lemma coframePowersetHomEquivContinuous_symm_apply {X : Type v} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) {L : Type u} [Order.Coframe L]
    (C : ConvergenceCoframe L)
    (f : {f : X → Point C // FilterConvergence.IsContinuous L_X C.ptLimit f}) (l : L) :
    ((coframePowersetHomEquivContinuous hX C).symm f) l = {x : X | (f.1 x).1 l} := rfl

/-- Naturality of `coframePowersetHomEquivContinuous` in the convergence-coframe argument. -/
lemma coframePowersetHomEquivContinuous_natural_coframe {X : Type*} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) {L L' : Type*} [Order.Coframe L] [Order.Coframe L']
    {C : ConvergenceCoframe L} {C' : ConvergenceCoframe L'}
    (g : ContinuousHom C' C) (φ : ContinuousHom C (powersetCoframe hX.1)) :
    (coframePowersetHomEquivContinuous hX C' (φ.comp g)).1 =
      ptMap g ∘ (coframePowersetHomEquivContinuous hX C φ).1 :=
  funext fun x ↦ Point.ext fun l ↦ by
    change x ∈ φ (g.toCoframeHom l) ↔ x ∈ φ (g.toCoframeHom l)
    rfl

/-- Naturality of `coframePowersetHomEquivContinuous` in the Kent space argument. -/
lemma coframePowersetHomEquivContinuous_natural_kent {X X' : Type*}
    {L_X : Filter X → Set X} {L_X' : Filter X' → Set X'}
    (hX : FilterConvergence.IsKentSpace L_X) (hX' : FilterConvergence.IsKentSpace L_X')
    {k : X' → X} (hk : FilterConvergence.IsContinuous L_X' L_X k)
    {L : Type*} [Order.Coframe L] (C : ConvergenceCoframe L)
    (φ : ContinuousHom C (powersetCoframe hX.1)) :
    let pk : ContinuousHom (powersetCoframe hX.1) (powersetCoframe hX'.1) :=
      ⟨preimageCoframeHom k, (isContinuous_powersetCoframe_iff hX'.1 hX k).mpr hk⟩
    (coframePowersetHomEquivContinuous hX' C (pk.comp φ)).1 =
      (coframePowersetHomEquivContinuous hX C φ).1 ∘ k :=
  funext fun _ ↦ Point.ext fun _ ↦ Iff.rfl

private lemma exists_singleton_of_coframeHom {X : Type u} (φ : CoframeHom (Set X) Prop) :
    ∃ x : X, φ {x} := by
  let A₀ : Set X := sInf {A : Set X | φ A}
  have hφA₀ : φ A₀ := by
    change φ (sInf {A : Set X | φ A})
    rw [sInfHomClass.map_sInf, prop_sInf_image_iff]
    exact fun A hA ↦ hA
  have hne : A₀.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    change φ A₀ at hφA₀
    rw [h] at hφA₀
    change φ ⊥ at hφA₀
    rw [BotHomClass.map_bot] at hφA₀
    exact hφA₀
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, ?_⟩
  have hsub : A₀ ⊆ ({x} : Set X) := fun y hy ↦ by
    by_contra hyx
    have hunion : A₀ ⊆ ({x} : Set X)ᶜ ∪ (A₀ \ {y}) := fun z hz ↦ by
      by_cases hzx : z = x
      · right; exact ⟨hz, fun hzy ↦ hyx (hzx ▸ hzy).symm⟩
      · left; exact hzx
    have hsplit : A₀ = (A₀ ∩ ({x} : Set X)ᶜ) ⊔ (A₀ \ {y}) := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · rcases hunion hz with h1 | h2
        · left; exact ⟨hz, h1⟩
        · right; exact h2
      · rcases hz with ⟨hz, _⟩ | ⟨hz, _⟩ <;> exact hz
    rw [hsplit, SupHomClass.map_sup] at hφA₀
    rcases hφA₀ with h1 | h2
    · have hle : A₀ ⊆ A₀ ∩ ({x} : Set X)ᶜ := sInf_le h1
      exact (hle hx).2 rfl
    · have hle : A₀ ⊆ A₀ \ {y} := sInf_le h2
      exact (hle hy).2 rfl
  have hsing : A₀ = {x} := Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hx)
  exact hsing ▸ hφA₀

private lemma singleton_unique_of_coframeHom {X : Type u} (φ : CoframeHom (Set X) Prop)
    {x y : X} (hx : φ {x}) (hy : φ {y}) : x = y := by
  by_contra hne
  have hinter : ({x} : Set X) ⊓ ({y} : Set X) = ⊥ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.bot_eq_empty,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl rfl
    exact hne rfl
  have hbot : φ (({x} : Set X) ⊓ {y}) := by
    rw [InfHomClass.map_inf]
    exact ⟨hx, hy⟩
  rw [hinter, BotHomClass.map_bot] at hbot
  exact hbot

/-- Canonical bijection `pt_{CoFrm} (P X) ≃ X` for any Kent convergence space `(X, L_X)`. -/
noncomputable def coframePtPowersetEquiv {X : Type u} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) :
    Point (powersetCoframe hX.1) ≃ X where
  toFun φ := Classical.choose (exists_singleton_of_coframeHom φ.1)
  invFun x :=
    let ψ : CoframeHom (Set X) Prop :=
      { toFun A := x ∈ A
        map_sup' _ _ := rfl
        map_bot' := rfl
        map_sInf' S := propext (by simp only [set_mem_sInf_iff, prop_sInf_image_iff]) }
    ⟨ψ, by
      have hfilter : (ofCoframeHom ψ).toFilter = pure x := Filter.ext fun _ ↦ Iff.rfl
      change x ∈ (powersetCoframe hX.1).lim (ofCoframeHom ψ)
      rw [powersetCoframe_lim, hfilter]
      exact hX.isCentered x⟩
  left_inv φ := by
    refine Point.ext fun A ↦ ?_
    have hex := exists_singleton_of_coframeHom φ.1
    let x₀ := Classical.choose hex
    have hx₀ : φ.1 {x₀} := Classical.choose_spec hex
    refine ⟨fun hx₀A ↦ ?_, fun hφA ↦ ?_⟩
    · exact OrderHomClass.mono φ.1 (Set.singleton_subset_iff.mpr hx₀A) hx₀
    · change x₀ ∈ A
      by_contra hx₀nA
      have hdisj : A ⊓ ({x₀} : Set X) = ⊥ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.bot_eq_empty,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro hy rfl
        exact hx₀nA hy
      have hbot : φ.1 (A ⊓ {x₀}) := by
        rw [InfHomClass.map_inf]
        exact ⟨hφA, hx₀⟩
      rw [hdisj, BotHomClass.map_bot] at hbot
      exact hbot
  right_inv x :=
    singleton_unique_of_coframeHom _
      (Classical.choose_spec (exists_singleton_of_coframeHom _)) (Set.mem_singleton x)

/-- Characterization of `coframePtPowersetEquiv` by singleton evaluation. -/
lemma coframePtPowersetEquiv_eq_iff {X : Type u} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) (φ : Point (powersetCoframe hX.1)) (x : X) :
    coframePtPowersetEquiv hX φ = x ↔ φ.1 {x} :=
  ⟨fun h ↦ h ▸ Classical.choose_spec (exists_singleton_of_coframeHom φ.1),
    fun hx ↦ singleton_unique_of_coframeHom φ.1
      (Classical.choose_spec (exists_singleton_of_coframeHom φ.1)) hx⟩

/-- Inverse evaluation of `coframePtPowersetEquiv`. -/
@[simp]
lemma coframePtPowersetEquiv_symm_apply_coe {X : Type u} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) (x : X) (A : Set X) :
    ((coframePtPowersetEquiv hX).symm x).1 A ↔ x ∈ A := Iff.rfl

/-- Unit convergence isomorphism `pt_{CoFrm} (P X) ≅ X` in Kent convergence spaces. -/
theorem coframePtPowerset_isInitial {X : Type*} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) :
    Function.Bijective (coframePtPowersetEquiv hX) ∧
      FilterConvergence.IsInitial (powersetCoframe hX.1).ptLimit L_X
        (coframePtPowersetEquiv hX) := by
  refine ⟨(coframePtPowersetEquiv hX).bijective, fun {F} {φ} ↦ ?_⟩
  by_cases hF : F.NeBot
  · have hmem : ∀ A : Set X,
        φ.1 A ↔ coframePtPowersetEquiv hX φ ∈ A := fun A ↦ by
      have hx₀ : φ.1 {coframePtPowersetEquiv hX φ} :=
        Classical.choose_spec (exists_singleton_of_coframeHom φ.1)
      refine ⟨fun hφA ↦ ?_, fun hxA ↦
        OrderHomClass.mono φ.1 (Set.singleton_subset_iff.mpr hxA) hx₀⟩
      by_contra hnA
      have hdisj : A ⊓ ({coframePtPowersetEquiv hX φ} : Set X) = ⊥ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.bot_eq_empty,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro hy rfl
        exact hnA hy
      have hbot : φ.1 (A ⊓ {coframePtPowersetEquiv hX φ}) := by
        rw [InfHomClass.map_inf]; exact ⟨hφA, hx₀⟩
      rw [hdisj, BotHomClass.map_bot] at hbot
      exact hbot
    have hcirc : ((powersetCoframe hX.1).circFilter F hF).toFilter =
        Filter.map (coframePtPowersetEquiv hX) F := by
      ext A
      change {ψ : Point (powersetCoframe hX.1) | ψ.1 A} ∈ F ↔
        (coframePtPowersetEquiv hX) ⁻¹' A ∈ F
      have hset : {ψ : Point (powersetCoframe hX.1) | ψ.1 A} =
          (coframePtPowersetEquiv hX) ⁻¹' A := by
        ext ψ
        change ψ.1 A ↔ coframePtPowersetEquiv hX ψ ∈ A
        have hx₀ : ψ.1 {coframePtPowersetEquiv hX ψ} :=
          Classical.choose_spec (exists_singleton_of_coframeHom ψ.1)
        refine ⟨fun hψA ↦ ?_, fun hxA ↦
          OrderHomClass.mono ψ.1 (Set.singleton_subset_iff.mpr hxA) hx₀⟩
        by_contra hnA
        have hdisj : A ⊓ ({coframePtPowersetEquiv hX ψ} : Set X) = ⊥ := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.bot_eq_empty,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro hy rfl
          exact hnA hy
        have hbot : ψ.1 (A ⊓ {coframePtPowersetEquiv hX ψ}) := by
          rw [InfHomClass.map_inf]; exact ⟨hψA, hx₀⟩
        rw [hdisj, BotHomClass.map_bot] at hbot
        exact hbot
      rw [hset]
    rw [mem_ptLimit_iff_of_neBot _ hF, hmem, powersetCoframe_lim, hcirc]
  · have hbot : F = ⊥ := Filter.not_neBot.mp hF
    subst hbot
    refine iff_of_true (fun hne ↦ absurd rfl hne.ne) ?_
    rw [Filter.map_bot, hX.apply_bot]
    trivial

/-- Constant-`⊥` convergence coframe on the atomless Boolean coframe `regularOpensSublocale ℚ`. -/
@[expose]
def constBotConvergenceCoframeRat :
    ConvergenceCoframe (TopologicalSpace.Opens.regularOpensSublocale ℚ) where
  lim _ := ⊥
  monotone_lim _ _ _ := le_rfl

/-- Evaluation formula for `constBotConvergenceCoframeRat`. -/
@[simp]
lemma constBotConvergenceCoframeRat_lim
    (F : Order.ProperPFilter (TopologicalSpace.Opens.regularOpensSublocale ℚ)) :
    constBotConvergenceCoframeRat.lim F = ⊥ := rfl

/-- `constBotConvergenceCoframeRat` has no coframe points. -/
theorem isEmpty_point_constBotConvergenceCoframeRat :
    IsEmpty constBotConvergenceCoframeRat.Point := by
  refine ⟨fun p ↦ ?_⟩
  let a : TopologicalSpace.Opens.regularOpensSublocale ℚ :=
    sInf {l : TopologicalSpace.Opens.regularOpensSublocale ℚ | p.1 l}
  have hpa : p.1 a := by
    change p.1 (sInf {l : TopologicalSpace.Opens.regularOpensSublocale ℚ | p.1 l})
    rw [sInfHomClass.map_sInf, prop_sInf_image_iff]
    exact fun _ h ↦ h
  have ha_ne : ⊥ < a := lt_of_le_of_ne bot_le fun hbot ↦ by
    have hpbot : p.1 ⊥ := hbot ▸ hpa
    rw [BotHomClass.map_bot] at hpbot
    exact hpbot
  obtain ⟨c, hc0, hca⟩ := TopologicalSpace.Opens.exists_lt_lt_regularOpensSublocale_rat a ha_ne
  have hsplit : a = c ⊔ (a ⊓ cᶜ) := by
    rw [sup_inf_left, sup_compl_eq_top, inf_top_eq, sup_of_le_right hca.le]
  rw [hsplit, SupHomClass.map_sup] at hpa
  rcases hpa with hpc | hpc'
  · exact not_lt_of_ge (sInf_le hpc : a ≤ c) hca
  · have hle : a ≤ a ⊓ cᶜ := sInf_le hpc'
    have hbot : c = ⊥ := by
      have hcc : c ≤ cᶜ := hca.le.trans (hle.trans inf_le_right)
      exact le_bot_iff.mp ((le_inf le_rfl hcc).trans inf_compl_eq_bot.le)
    exact hc0.ne' hbot

/-- Indicator coframe homomorphism `Set Bool → regularOpensSublocale ℚ`. -/
@[expose]
noncomputable def boolIndicatorCoframeHom (b : Bool) :
    CoframeHom (Set Bool) (TopologicalSpace.Opens.regularOpensSublocale ℚ) where
  toFun s := by
    classical
    exact if b ∈ s then ⊤ else ⊥
  map_sup' s t := by
    classical
    by_cases hs : b ∈ s <;> by_cases ht : b ∈ t
    · have hst : b ∈ s ⊔ t := Or.inl hs
      rw [ite_eq_left hst, ite_eq_left hs, ite_eq_left ht, top_sup_eq]
    · have hst : b ∈ s ⊔ t := Or.inl hs
      rw [ite_eq_left hst, ite_eq_left hs, ite_eq_right ht, sup_bot_eq]
    · have hst : b ∈ s ⊔ t := Or.inr ht
      rw [ite_eq_left hst, ite_eq_right hs, ite_eq_left ht, bot_sup_eq]
    · have hst : b ∉ s ⊔ t := fun h ↦ h.elim hs ht
      rw [ite_eq_right hst, ite_eq_right hs, ite_eq_right ht, bot_sup_eq]
  map_bot' := by
    classical
    exact ite_eq_right (Set.notMem_empty b)
  map_sInf' S := by
    classical
    by_cases hb : b ∈ sInf S
    · conv_lhs => rw [ite_eq_left hb]
      refine (top_unique (le_sInf ?_)).symm
      rintro _ ⟨s, hsS, rfl⟩
      exact (ite_eq_left (Set.mem_sInter.mp hb s hsS)).ge
    · rw [ite_eq_right hb]
      have hex : ∃ s ∈ S, b ∉ s := by
        by_contra hall
        push Not at hall
        exact hb (Set.mem_sInter.mpr hall)
      obtain ⟨s, hsS, hbs⟩ := hex
      have hle :
          sInf ((fun t : Set Bool ↦ if b ∈ t then
            (⊤ : TopologicalSpace.Opens.regularOpensSublocale ℚ) else ⊥) '' S) ≤ ⊥ :=
        sInf_le ⟨s, hsS, ite_eq_right hbs⟩
      exact (le_bot_iff.mp hle).symm

/-- Evaluation formula for `boolIndicatorCoframeHom`. -/
lemma boolIndicatorCoframeHom_apply (b : Bool) (s : Set Bool) :
    boolIndicatorCoframeHom b s =
      @ite (TopologicalSpace.Opens.regularOpensSublocale ℚ) (b ∈ s)
        (Classical.propDecidable _) ⊤ ⊥ := rfl

/-- Refutation of `pt ⊣ P` over coframes: there is no bijection between continuous coframe
homomorphisms `P(Bool) → constBotConvergenceCoframeRat` and continuous maps
`pt(constBotConvergenceCoframeRat) → Bool`. -/
theorem isEmpty_equiv_refuting_coframe_pt_left_adj_powerset :
    IsEmpty
      (ContinuousHom
        (powersetCoframe (FilterConvergence.isKentSpace_topologicalLimit (X := Bool)).1)
        constBotConvergenceCoframeRat ≃
        {f : constBotConvergenceCoframeRat.Point → Bool //
          FilterConvergence.IsContinuous constBotConvergenceCoframeRat.ptLimit
            (FilterConvergence.topologicalLimit Bool) f}) := by
  refine ⟨fun e ↦ ?_⟩
  let φ : Bool → ContinuousHom
      (powersetCoframe (FilterConvergence.isKentSpace_topologicalLimit (X := Bool)).1)
      constBotConvergenceCoframeRat := fun b ↦
    ⟨boolIndicatorCoframeHom b, fun _ ↦ bot_le⟩
  have hne : φ true ≠ φ false := fun h ↦ by
    have hval := congrArg
      (fun ψ : ContinuousHom
          (powersetCoframe (FilterConvergence.isKentSpace_topologicalLimit (X := Bool)).1)
          constBotConvergenceCoframeRat ↦ ψ ({true} : Set Bool)) h
    have htrue : (φ true) ({true} : Set Bool) = ⊤ := by
      classical
      exact ite_eq_left (Set.mem_singleton true)
    have hfalse : (φ false) ({true} : Set Bool) = ⊥ := by
      classical
      exact ite_eq_right (by decide : false ∉ ({true} : Set Bool))
    rw [htrue, hfalse] at hval
    exact (@bot_ne_top (TopologicalSpace.Opens.regularOpensSublocale ℚ) _ _
      TopologicalSpace.Opens.nontrivial_regularOpensSublocale_rat) hval.symm
  have hsub : Subsingleton
      {f : constBotConvergenceCoframeRat.Point → Bool //
        FilterConvergence.IsContinuous constBotConvergenceCoframeRat.ptLimit
          (FilterConvergence.topologicalLimit Bool) f} :=
    ⟨fun _ _ ↦ Subtype.ext (funext fun p ↦ isEmpty_point_constBotConvergenceCoframeRat.elim p)⟩
  exact hne (e.injective (hsub.elim (e (φ true)) (e (φ false))))

end Adjunction

end ConvergenceCoframe

end CoframePowersetAdjunction

end Papers.arxiv_2506_10951
