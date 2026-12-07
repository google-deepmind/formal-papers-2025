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

public import PaperLib.Topology.ApproachSpace.ConvergenceApproach
public import PaperLib.Topology.ApproachSpace.ConvergenceMetric
public import PaperLib.Topology.ApproachSpace.Pointfree
public import PaperLib.Topology.ApproachSpace.Quantale
public import Papers.arxiv_2506_10951.Defs
import Papers.arxiv_2506_10951.ApproachClosure
import Papers.arxiv_2506_10951.ClosureLattice
import Papers.arxiv_2506_10951.PointfreeAdjunction


/-!
# Pointfree Characterizations of `V^{(-)}-PrAp`, `V^{(-)}-Ap`, and Closed Elements

This module formalizes Section 3.2 (`V^{(-)}-PrAp` and `V^{(-)}-Ap` within `V^{(-)}-Cap`, plus
closed elements of `(V^X, lim_λ)`) of Frédéric Mynard, *"On (pre)-approach spaces within
convergence approach spaces"* (`arXiv:2506.10951v1`). All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Main declarations

- `Papers.arxiv_2506_10951.isPreApproachSpace_iff_pointfree_sInfOfNonempty`,
  `Papers.arxiv_2506_10951.isPreApproachSpace_approachOfPointfree`,
  `Papers.arxiv_2506_10951.characterization_V_prap`,
  `Papers.arxiv_2506_10951.isPreApproachSpace_pointfreeImage_iff`: pointfree characterization of
  `V^{(-)}-PrAp` within `V^{(-)}-Cap` via preservation of nonempty intersections `sInfOfNonempty`.
- `Papers.arxiv_2506_10951.mem_pushFilter_iff_exists`,
  `Papers.arxiv_2506_10951.isContraction_unitInterval_iff_pointfree`: existential description of
  the pushforward filter `pushFilter f G` and pointfree characterization of contractions
  `X → unitInterval`.
- `Papers.arxiv_2506_10951.isApproachSpace_iff_pointfree`,
  `Papers.arxiv_2506_10951.isApproachSpace_approachOfPointfree`,
  `Papers.arxiv_2506_10951.characterization_V_ap`,
  `Papers.arxiv_2506_10951.isApproachSpace_pointfreeImage_iff`: pointfree characterization of
  `V^{(-)}-Ap` via the pointfree diagonal inequality with `(adhElem f)⋆ G`.
- `Papers.arxiv_2506_10951.isContraction_of_isClosed_pointfreeLimit`,
  `Papers.arxiv_2506_10951.closedSubsetToContraction`,
  `Papers.arxiv_2506_10951.closedSubsetToContraction_apply_coe`,
  `Papers.arxiv_2506_10951.closedSubsetToContraction_injective`,
  `Papers.arxiv_2506_10951.image_closedSubsetToContraction_eq_isClosed`,
  `Papers.arxiv_2506_10951.exists_contraction_not_theta_real`: embedding of `r(λ)`-closed
  subsets as closed elements of `pointfreeLimit X` inside contractions `X → unitInterval`, and the
  Euclidean `ℝ` strictness witness `approachClosure (Set.Icc (1 : ℝ) 2)`.

## Source correspondence

- `APinCaprevisedApril25.tex` (`arXiv:2506.10951v1`), Section 3.2
  (lines 1420–1535):
  - `thm:VPrap` and `eq:Vprap`: `isPreApproachSpace_iff_pointfree_sInfOfNonempty`,
    `isPreApproachSpace_approachOfPointfree`, `characterization_V_prap`,
    `isPreApproachSpace_pointfreeImage_iff`.
  - `eq:fstarG` and `eq:adhVXtoX`: `mem_pushFilter_iff_exists`,
    `isContraction_unitInterval_iff_pointfree`, and
    `ConvergenceApproachSpace.adhElem_pointfreeLimit`.
  - `thm:VAp` and `eq:VAp`: `isApproachSpace_iff_pointfree`,
    `isApproachSpace_approachOfPointfree`, `characterization_V_ap`,
    `isApproachSpace_pointfreeImage_iff`.
  - Closed elements of `(V^X, lim_λ)` vs. `C(X, V)` and `exa:closurenonindicator`:
    `isContraction_of_isClosed_pointfreeLimit`, `closedSubsetToContraction`,
    `closedSubsetToContraction_apply_coe`, `closedSubsetToContraction_injective`,
    `image_closedSubsetToContraction_eq_isClosed`, `exists_contraction_not_theta_real`.

## Formalization notes

- Pointfree intersection characterizations (`thm:VPrap`, `thm:VAp`) carry `hD : D.Nonempty`
  because `Order.ProperPFilter` models proper lattice filters (`⊥ ∉ F`), excluding `sInf ∅ =
  Set.univ`.
-/

public section

namespace Papers.arxiv_2506_10951

open Filter Topology Topology.ConvergenceApproachSpace Order Order.ConvergenceFrame

universe u

section PreApproachAndPushFilter

/-- Pointfree characterization of pre-approach spaces: `X` is a pre-approach space iff
`pointfreeLimit X` sends nonempty intersections `sInfOfNonempty` to infima. -/
theorem isPreApproachSpace_iff_pointfree_sInfOfNonempty (X : Type u)
    [ConvergenceApproachSpace X] :
    IsPreApproachSpace X ↔
      ∀ (D : Set (Order.ProperPFilter (X → unitInterval))) (hD : D.Nonempty),
        (pointfreeLimit X).lim (Order.ProperPFilter.sInfOfNonempty D hD) =
          ⨅ G ∈ D, (pointfreeLimit X).lim G := by
  constructor
  · intro hpre D hD
    funext x
    rw [pointfreeLimit_lim, thetaPreimage_sInfOfNonempty D hD,
      IsPreApproachSpace.limit_sSup (hD.image thetaPreimage) x]
    simp only [iInf_apply, pointfreeLimit_lim]
    apply le_antisymm
    · refine le_iInf₂ fun G hGD ↦ ?_
      exact iInf₂_le (thetaPreimage G) ⟨G, hGD, rfl⟩
    · refine le_iInf₂ fun F hFD ↦ ?_
      rcases hFD with ⟨G, hGD, rfl⟩
      exact iInf₂_le G hGD
  · intro hinf
    refine ⟨fun {D₀} hD₀ x ↦ ?_⟩
    let D' : Set (Filter X) := {F ∈ D₀ | F.NeBot}
    by_cases hD' : D'.Nonempty
    · have hsSup_eq : sSup D₀ = sSup D' := by
        ext s
        simp only [Filter.mem_sSup]
        refine ⟨fun h F hF ↦ h F hF.1, fun h F hFD₀ ↦ ?_⟩
        by_cases hFne : F.NeBot
        · exact h F ⟨hFD₀, hFne⟩
        · have hbot : F = ⊥ := Filter.not_neBot.mp hFne
          subst hbot
          exact Filter.mem_bot
      let D : Set (Order.ProperPFilter (X → unitInterval)) :=
        {G | ∃ F ∈ D', ∃ hF : F.NeBot, G = @thetaImage X F hF}
      have hDne : D.Nonempty := by
        obtain ⟨F, hFD'⟩ := hD'
        exact ⟨@thetaImage X F hFD'.2, F, hFD', hFD'.2, rfl⟩
      have himg_eq : thetaPreimage '' D = D' := by
        ext F
        simp only [Set.mem_image]
        refine ⟨?_, fun hFD' ↦ ⟨@thetaImage X F hFD'.2, ⟨F, hFD', hFD'.2, rfl⟩,
          @thetaPreimage_thetaImage X F hFD'.2⟩⟩
        rintro ⟨G, ⟨F', hF'D', hF'ne, rfl⟩, rfl⟩
        rwa [@thetaPreimage_thetaImage X F' hF'ne]
      have hpoint := congrFun (hinf D hDne) x
      rw [pointfreeLimit_lim, thetaPreimage_sInfOfNonempty D hDne, himg_eq, ← hsSup_eq] at hpoint
      rw [hpoint]
      simp only [iInf_apply, pointfreeLimit_lim]
      apply le_antisymm
      · refine le_iInf₂ fun F hFD₀ ↦ ?_
        by_cases hFne : F.NeBot
        · refine (iInf₂_le (@thetaImage X F hFne) ⟨F, ⟨hFD₀, hFne⟩, hFne, rfl⟩).trans ?_
          rw [@thetaPreimage_thetaImage X F hFne]
        · have hbot : F = ⊥ := Filter.not_neBot.mp hFne
          subst hbot
          rw [limit_bot]
          exact le_top
      · refine le_iInf₂ fun G hGD ↦ ?_
        rcases hGD with ⟨F, hFD', hFne, rfl⟩
        rw [@thetaPreimage_thetaImage X F hFne]
        exact iInf₂_le F hFD'.1
    · have hall_bot : ∀ F ∈ D₀, F = ⊥ := fun F hFD₀ ↦
        Filter.not_neBot.mp fun hFne ↦ hD' ⟨F, hFD₀, hFne⟩
      have hsSup_bot : sSup D₀ = ⊥ := by
        apply le_antisymm _ bot_le
        refine sSup_le fun F hFD₀ ↦ (hall_bot F hFD₀).le
      rw [hsSup_bot, limit_bot]
      symm
      apply top_unique
      refine le_iInf₂ fun F hFD₀ ↦ ?_
      rw [hall_bot F hFD₀, limit_bot]
      exact le_rfl

/-- Converse pointfree characterization of pre-approach spaces: if a `**`-regular centered
convergence frame on `X → unitInterval` preserves nonempty intersections `sInfOfNonempty`, then
`approachOfPointfree` is a pre-approach space. -/
theorem isPreApproachSpace_approachOfPointfree {X : Type u}
    (C : ConvergenceFrame (X → unitInterval))
    (hreg : C.IsDoubleStarRegular) (hcent : C.IsCentered)
    (hsInf : ∀ (D : Set (Order.ProperPFilter (X → unitInterval))) (hD : D.Nonempty),
      C.lim (Order.ProperPFilter.sInfOfNonempty D hD) = ⨅ G ∈ D, C.lim G) :
    @IsPreApproachSpace X (approachOfPointfree C hreg hcent) := by
  rw [@isPreApproachSpace_iff_pointfree_sInfOfNonempty X (approachOfPointfree C hreg hcent),
    pointfreeLimit_approachOfPointfree]
  exact hsInf

/-- Pointfree characterization of `V^{(-)}-PrAp`: a `ConvergenceApproachSpace X` is a
pre-approach space iff `pointfreeLimit X` converts nonempty proper-filter intersections into
infima; conversely, any `**`-regular centered frame on `X → unitInterval` with this property
induces a pre-approach space. -/
theorem characterization_V_prap {X : Type u} :
    (∀ [ConvergenceApproachSpace X],
      IsPreApproachSpace X ↔
        ∀ (D : Set (Order.ProperPFilter (X → unitInterval))) (hD : D.Nonempty),
          (pointfreeLimit X).lim (Order.ProperPFilter.sInfOfNonempty D hD) =
            ⨅ G ∈ D, (pointfreeLimit X).lim G) ∧
    (∀ (C : ConvergenceFrame (X → unitInterval))
      (hreg : C.IsDoubleStarRegular) (hcent : C.IsCentered),
      (∀ (D : Set (Order.ProperPFilter (X → unitInterval))) (hD : D.Nonempty),
        C.lim (Order.ProperPFilter.sInfOfNonempty D hD) = ⨅ G ∈ D, C.lim G) →
      @IsPreApproachSpace X (approachOfPointfree C hreg hcent)) :=
  ⟨fun [ConvergenceApproachSpace X] ↦ isPreApproachSpace_iff_pointfree_sInfOfNonempty X,
    fun C hreg hcent hsInf ↦ isPreApproachSpace_approachOfPointfree C hreg hcent hsInf⟩

/-- Object characterization of `V^{(-)}-PrAp`: a convergence frame `C` on `X → unitInterval`
equals `pointfreeLimit` of a pre-approach space on `X` iff `C` is `**`-regular, centered, and
preserves nonempty intersections `sInfOfNonempty`. -/
theorem isPreApproachSpace_pointfreeImage_iff {X : Type u}
    (C : ConvergenceFrame (X → unitInterval)) :
    (C.IsDoubleStarRegular ∧ C.IsCentered ∧
      ∀ (D : Set (Order.ProperPFilter (X → unitInterval))) (hD : D.Nonempty),
        C.lim (Order.ProperPFilter.sInfOfNonempty D hD) = ⨅ G ∈ D, C.lim G) ↔
      ∃ inst : ConvergenceApproachSpace X,
        @IsPreApproachSpace X inst ∧ @pointfreeLimit X inst = C := by
  refine ⟨fun ⟨hreg, hcent, hsInf⟩ ↦ ?_, ?_⟩
  · exact ⟨approachOfPointfree C hreg hcent,
      isPreApproachSpace_approachOfPointfree C hreg hcent hsInf,
      pointfreeLimit_approachOfPointfree C hreg hcent⟩
  · rintro ⟨inst, hpre, rfl⟩
    exact ⟨@isDoubleStarRegular_pointfreeLimit X inst, @isCentered_pointfreeLimit X inst,
      (@isPreApproachSpace_iff_pointfree_sInfOfNonempty X inst).mp hpre⟩

/-- Alternative existential membership characterization of `pushFilter`:
`A ∈ f⋆G ↔ ∃ g ∈ G, f ⁻¹' Aᶜ ⊆ g ⁻¹' {0}`. -/
lemma mem_pushFilter_iff_exists {X : Type*} (f : X → unitInterval)
    (G : Order.ProperPFilter (X → unitInterval)) (A : Set unitInterval) :
    A ∈ pushFilter f G ↔ ∃ g ∈ G, f ⁻¹' Aᶜ ⊆ g ⁻¹' {0} := by
  rw [mem_pushFilter_iff]
  refine ⟨fun h ↦ ⟨theta A ∘ f, h, fun x hx ↦ ?_⟩, fun ⟨g, hg, hsub⟩ ↦ ?_⟩
  · have hnx : f x ∉ A := hx
    change (theta A ∘ f) x = 0
    rw [Function.comp_apply, theta_apply_notMem hnx]
  · refine G.mem_of_le (fun x ↦ ?_) hg
    by_cases hx : f x ∈ A
    · rw [Function.comp_apply, theta_apply_mem hx]
      exact le_top
    · have hx0 : x ∈ g ⁻¹' {0} := hsub hx
      have hgx : g x = 0 := hx0
      rw [hgx, Function.comp_apply, theta_apply_notMem hx]

end PreApproachAndPushFilter

section ApproachAndClosedElements

attribute [local instance] ConvergenceApproachSpace.instConvergenceApproachSpaceUnitInterval

/-- Pointfree characterization of contractions `X → unitInterval`:
`IsContraction f` iff `(pointfreeLimit X).lim G x ≤ (f x) ⊘ limsup_{f⋆G} id` for all `G` and `x`.
-/
theorem isContraction_unitInterval_iff_pointfree {X : Type u} [ConvergenceApproachSpace X]
    (f : X → unitInterval) :
    IsContraction f ↔
      ∀ (G : Order.ProperPFilter (X → unitInterval)) (x : X),
        (pointfreeLimit X).lim G x ≤
          unitInterval.res (f x) (Filter.unitLimsup (pushFilter f G) id) := by
  rw [isContraction_iff_isContinuous_compFrameHom, ConvergenceFrame.isContinuous_iff]
  refine ⟨fun h G x ↦ ?_, fun h G x ↦ ?_⟩
  · have hx := h G x
    rwa [pointfreeLimit_lim, compFrameHom_apply, Function.comp_apply, pointfreeLimit_lim,
      ← pushFilter_def, limit_unitInterval_def] at hx
  · rw [pointfreeLimit_lim, compFrameHom_apply, Function.comp_apply, pointfreeLimit_lim,
      ← pushFilter_def, limit_unitInterval_def]
    exact h G x

/-- Pointfree characterization of approach spaces: `X` is an approach space iff
`pointfreeLimit X` preserves nonempty intersections `sInfOfNonempty` and satisfies
`lim G x ≤ adhElem f x ⊘ limsup_{(adhElem f)⋆ G} id` for all `f : X → unitInterval` and `G`. -/
theorem isApproachSpace_iff_pointfree (X : Type u) [ConvergenceApproachSpace X] :
    IsApproachSpace X ↔
      (∀ (D : Set (Order.ProperPFilter (X → unitInterval))) (hD : D.Nonempty),
        (pointfreeLimit X).lim (Order.ProperPFilter.sInfOfNonempty D hD) =
          ⨅ G ∈ D, (pointfreeLimit X).lim G) ∧
      (∀ (f : X → unitInterval) (G : Order.ProperPFilter (X → unitInterval)) (x : X),
        (pointfreeLimit X).lim G x ≤
          unitInterval.res ((pointfreeLimit X).adhElem f x)
            (Filter.unitLimsup (pushFilter ((pointfreeLimit X).adhElem f) G) id)) := by
  rw [isApproachSpace_iff_adhSet_contraction, isPreApproachSpace_iff_pointfree_sInfOfNonempty]
  refine and_congr_right fun _ ↦ ⟨fun h f G x ↦ ?_, fun h A ↦ ?_⟩
  · rw [adhElem_pointfreeLimit]
    exact (isContraction_unitInterval_iff_pointfree _).mp (h {y : X | 0 < f y}) G x
  · rw [isContraction_unitInterval_iff_pointfree]
    intro G x
    have hpos : {y : X | 0 < theta A y} = A := by
      ext y
      by_cases hy : y ∈ A <;> simp [hy]
    have hadh : adhSet A = (pointfreeLimit X).adhElem (theta A) := by
      rw [adhElem_pointfreeLimit, hpos]
    rw [hadh]
    exact h (theta A) G x

/-- Converse pointfree characterization of approach spaces: if a `**`-regular centered convergence
frame `C` on `X → unitInterval` preserves nonempty intersections and satisfies the pointfree
diagonal inequality, then `approachOfPointfree C` is an approach space. -/
theorem isApproachSpace_approachOfPointfree {X : Type u}
    (C : ConvergenceFrame (X → unitInterval))
    (hreg : C.IsDoubleStarRegular) (hcent : C.IsCentered)
    (hsInf : ∀ (D : Set (Order.ProperPFilter (X → unitInterval))) (hD : D.Nonempty),
      C.lim (Order.ProperPFilter.sInfOfNonempty D hD) = ⨅ G ∈ D, C.lim G)
    (hdiag : ∀ (f : X → unitInterval) (G : Order.ProperPFilter (X → unitInterval)) (x : X),
      C.lim G x ≤
        unitInterval.res (C.adhElem f x) (Filter.unitLimsup (pushFilter (C.adhElem f) G) id)) :
    @IsApproachSpace X (approachOfPointfree C hreg hcent) := by
  rw [@isApproachSpace_iff_pointfree X (approachOfPointfree C hreg hcent),
    pointfreeLimit_approachOfPointfree]
  exact ⟨hsInf, hdiag⟩

/-- Pointfree characterization of `V^{(-)}-Ap`: a `ConvergenceApproachSpace X` is an approach
space iff `pointfreeLimit X` preserves nonempty intersections and satisfies the pointfree diagonal
inequality; conversely, any `**`-regular centered convergence frame on `X → unitInterval`
satisfying these two conditions induces an approach space. -/
theorem characterization_V_ap {X : Type u} :
    (∀ [ConvergenceApproachSpace X],
      IsApproachSpace X ↔
        (∀ (D : Set (Order.ProperPFilter (X → unitInterval))) (hD : D.Nonempty),
          (pointfreeLimit X).lim (Order.ProperPFilter.sInfOfNonempty D hD) =
            ⨅ G ∈ D, (pointfreeLimit X).lim G) ∧
        (∀ (f : X → unitInterval) (G : Order.ProperPFilter (X → unitInterval)) (x : X),
          (pointfreeLimit X).lim G x ≤
            unitInterval.res ((pointfreeLimit X).adhElem f x)
              (Filter.unitLimsup (pushFilter ((pointfreeLimit X).adhElem f) G) id))) ∧
    (∀ (C : ConvergenceFrame (X → unitInterval))
      (hreg : C.IsDoubleStarRegular) (hcent : C.IsCentered),
      (∀ (D : Set (Order.ProperPFilter (X → unitInterval))) (hD : D.Nonempty),
        C.lim (Order.ProperPFilter.sInfOfNonempty D hD) = ⨅ G ∈ D, C.lim G) →
      (∀ (f : X → unitInterval) (G : Order.ProperPFilter (X → unitInterval)) (x : X),
        C.lim G x ≤
          unitInterval.res (C.adhElem f x) (Filter.unitLimsup (pushFilter (C.adhElem f) G) id)) →
      @IsApproachSpace X (approachOfPointfree C hreg hcent)) :=
  ⟨fun [ConvergenceApproachSpace X] ↦ isApproachSpace_iff_pointfree X,
    fun C hreg hcent hsInf hdiag ↦ isApproachSpace_approachOfPointfree C hreg hcent hsInf hdiag⟩

/-- Object characterization of `V^{(-)}-Ap`: a convergence frame `C` on `X → unitInterval`
equals `pointfreeLimit` of an approach space on `X` iff `C` is `**`-regular, centered, preserves
nonempty intersections `sInfOfNonempty`, and satisfies the pointfree diagonal inequality. -/
theorem isApproachSpace_pointfreeImage_iff {X : Type u}
    (C : ConvergenceFrame (X → unitInterval)) :
    (C.IsDoubleStarRegular ∧ C.IsCentered ∧
      (∀ (D : Set (Order.ProperPFilter (X → unitInterval))) (hD : D.Nonempty),
        C.lim (Order.ProperPFilter.sInfOfNonempty D hD) = ⨅ G ∈ D, C.lim G) ∧
      (∀ (f : X → unitInterval) (G : Order.ProperPFilter (X → unitInterval)) (x : X),
        C.lim G x ≤
          unitInterval.res (C.adhElem f x)
            (Filter.unitLimsup (pushFilter (C.adhElem f) G) id))) ↔
      ∃ inst : ConvergenceApproachSpace X,
        @IsApproachSpace X inst ∧ @pointfreeLimit X inst = C := by
  refine ⟨fun ⟨hreg, hcent, hsInf, hdiag⟩ ↦ ?_, ?_⟩
  · exact ⟨approachOfPointfree C hreg hcent,
      isApproachSpace_approachOfPointfree C hreg hcent hsInf hdiag,
      pointfreeLimit_approachOfPointfree C hreg hcent⟩
  · rintro ⟨inst, hap, rfl⟩
    have hpt := (@isApproachSpace_iff_pointfree X inst).mp hap
    exact ⟨@isDoubleStarRegular_pointfreeLimit X inst, @isCentered_pointfreeLimit X inst,
      hpt.1, hpt.2⟩

/-- Every closed element of `pointfreeLimit X` is a contraction `X → unitInterval`. -/
theorem isContraction_of_isClosed_pointfreeLimit {X : Type u} [ConvergenceApproachSpace X]
    {f : X → unitInterval} (hf : (pointfreeLimit X).IsClosed f) :
    IsContraction f := by
  rcases (isClosed_pointfreeLimit_iff f).mp hf with ⟨A, hA, rfl⟩
  exact (isContraction_theta_iff_three A).2.2.mpr hA

/-- Canonical embedding of `r(λ)`-closed subsets of `X` into contractions `X → unitInterval` via
`theta`. -/
noncomputable def closedSubsetToContraction (X : Type u) [ConvergenceApproachSpace X] :
    {A : Set X // FilterConvergence.IsClosed (reflectLimit X) A} →
      {f : X → unitInterval // IsContraction f} :=
  fun A ↦ ⟨theta A.1, (isContraction_theta_iff_three A.1).2.2.mpr A.2⟩

/-- Evaluation formula for `closedSubsetToContraction`. -/
@[simp, grind =]
lemma closedSubsetToContraction_apply_coe (X : Type u) [ConvergenceApproachSpace X]
    (A : {A : Set X // FilterConvergence.IsClosed (reflectLimit X) A}) :
    (closedSubsetToContraction X A : X → unitInterval) = theta A.1 := by
  unfold closedSubsetToContraction
  rfl

/-- `closedSubsetToContraction X` is injective. -/
theorem closedSubsetToContraction_injective (X : Type u) [ConvergenceApproachSpace X] :
    Function.Injective (closedSubsetToContraction X) := by
  intro A B h
  exact Subtype.ext (theta_injective (congrArg Subtype.val h))

/-- The underlying functions in the image of `closedSubsetToContraction X` are precisely the
closed elements of `pointfreeLimit X`. -/
theorem image_closedSubsetToContraction_eq_isClosed (X : Type u) [ConvergenceApproachSpace X] :
    Subtype.val '' Set.range (closedSubsetToContraction X) =
      {f : X → unitInterval | (pointfreeLimit X).IsClosed f} := by
  ext f
  simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq, isClosed_pointfreeLimit_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, ⟨⟨A, hA⟩, rfl⟩, rfl⟩
    exact ⟨A, hA, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨closedSubsetToContraction X ⟨A, hA⟩, ⟨⟨A, hA⟩, rfl⟩, rfl⟩

/-- Strictness witness on Euclidean `ℝ`: `approachClosure (Set.Icc (1 : ℝ) 2)` is a contraction
`ℝ → unitInterval`, yet is neither an indicator `theta A` nor a closed element of
`pointfreeLimit ℝ`. -/
theorem exists_contraction_not_theta_real :
    ∃ f : ℝ → unitInterval,
      @IsContraction ℝ unitInterval (ofPseudoEMetricSpace ℝ)
        instConvergenceApproachSpaceUnitInterval f ∧
      (∀ A : Set ℝ, f ≠ theta A) ∧
      ¬ (@pointfreeLimit ℝ (ofPseudoEMetricSpace ℝ)).IsClosed f := by
  let f : ℝ → unitInterval := @approachClosure ℝ (ofPseudoEMetricSpace ℝ) (Set.Icc (1 : ℝ) 2)
  have hf_cont : @IsContraction ℝ unitInterval (ofPseudoEMetricSpace ℝ)
      instConvergenceApproachSpaceUnitInterval f :=
    @isContraction_approachClosure ℝ (ofPseudoEMetricSpace ℝ) (Set.Icc (1 : ℝ) 2)
  have hnot_theta : ∀ A : Set ℝ, f ≠ theta A := fun A hEq ↦
    approachClosure_Icc_real_not_theta ⟨A, hEq⟩
  refine ⟨f, hf_cont, hnot_theta, fun hcl ↦ ?_⟩
  rcases (@isClosed_pointfreeLimit_iff ℝ (ofPseudoEMetricSpace ℝ) f).mp hcl with ⟨A, _, hEq⟩
  exact hnot_theta A hEq

end ApproachAndClosedElements

end Papers.arxiv_2506_10951
