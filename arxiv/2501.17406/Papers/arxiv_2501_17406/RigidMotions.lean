module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M Johnson, "An analysis of Euclid's
   geometrical foundations", arXiv:2501.17406, https://arxiv.org/abs/2501.17406. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17406.RigidityAndAngles

/-!
# Coordinatization and Rigid Motions

This module formalizes the first part of Section 8 (`Coordinatization and rigid motion`,
`arXiv:2501.17406`, `Eucl.tex` lines 573--606) under standard Lean axioms: orthogonal systems of
axes, perpendicular feet and rectilinear coordinates in $T \times T$, injectivity of rectilinear
coordinates via uniqueness of erected perpendiculars, rigid motions of the plane and their
preservation of betweenness, lines, half-planes, right angles, and angle congruence, and polar
quadrant transport (`quadrantImagePt`). Theorem 5 and Proposition 1 follow in
`Papers.arxiv_2501_17406.CoordinateExtension`.

## Main declarations

- `AxisSystem`, `perpFoot`, `orderedLineCoord`, `rectilinearCoords`, `rectilinearCoords_injective`.
- `RigidMotion`, `IsAxisSystemMap`, `RigidMotion.preserves_between`, `RigidMotion.image_line_mem`,
  `RigidMotion.preserves_sameSide`, `RigidMotion.preserves_isRightAngle`,
  `RigidMotion.preserves_arePerpLines`, `RigidMotion.preserves_angleCong`,
  `RigidMotion.mapAxisSystem`.
- `angleCong_of_oppositeSide_add`, `quadrantImagePt`, `quadrantImagePt_spec`,
  `quadrantImagePt_unique`.

## Source correspondence

- `Eucl.tex` (`arXiv:2501.17406`, Section 8):
  - Systems of axes & rectilinear coordinates: `AxisSystem`, `perpFoot`, `rectilinearCoords`,
    `rectilinearCoords_injective`.
  - Rigid motions & polar quadrant transport: `RigidMotion`, `IsAxisSystemMap`,
    `RigidMotion.mapAxisSystem`, `quadrantImagePt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_17406

open BirkhoffGeometry

section AxesAndRectilinearCoords

variable {P : Type*} {L : Set (Set P)} {B : P → P → P → Prop} {cong : P → P → P → P → Prop}

local notation "lTh" => lineThrough L
local notation "lLeft" => mem_lineThrough_left L
local notation "lRight" => mem_lineThrough_right L
local notation "lComm" => lineThrough_comm L
local notation "lMem" => lineThrough_mem
local notation "exRay" => SegmentCongruenceAxioms.existsUnique_ray

private lemma raySub (hB : BetweennessAxioms L B) (hL : IsIncidenceGeometry L) (o a : P)
    (hoa : o ≠ a) : ray B o a ⊆ lTh o a := hB.ray_subset_lineThrough hL o a hoa

private lemma rayEq (hB : BetweennessAxioms L B) (hL : IsIncidenceGeometry L) {o a b : P}
    (hoa : o ≠ a) (hb : b ∈ ray B o a \ {o}) : ray B o b = ray B o a :=
  hB.ray_eq_of_mem hL hoa hb

private lemma not_mem_lineThrough_of_not_collinear (hL : IsIncidenceGeometry L) {a b c : P}
    (hnc : ¬ AreCollinear L a b c) : c ∉ lTh a b :=
  fun hc ↦ hnc ((areCollinear_iff_mem_lineThrough hL (ne₁₂_of_not_areCollinear hL hnc) c).mpr hc)

private lemma eq_lineThrough_of_mem_left (hL : IsIncidenceGeometry L) {o a b : P}
    (hoa : o ≠ a) (hob : o ≠ b) (hb : b ∈ lTh o a) : lTh o b = lTh o a :=
  (eq_lineThrough_of_mem hL hob (lMem hL hoa) (lLeft o a) hb).symm

/-- A **system of axes** (`Eucl.tex` Section 8): two perpendicular ordered lines sharing an
origin. -/
structure AxisSystem (L : Set (Set P)) (B : P → P → P → Prop)
    (cong : P → P → P → P → Prop) where
  /-- The first coordinate axis. -/
  xAxis : OrderedLine L B
  /-- The second coordinate axis. -/
  yAxis : OrderedLine L B
  /-- Perpendicularity of the two coordinate axes. -/
  perp : ArePerpLines L B cong xAxis.l yAxis.l
  /-- Common origin of both axes. -/
  origin_eq : xAxis.origin.1 = yAxis.origin.1

namespace AxisSystem

/-- The common origin point of an `AxisSystem`. -/
@[expose] def origin (ax : AxisSystem L B cong) : P := ax.xAxis.origin.1

@[simp] lemma origin_def (ax : AxisSystem L B cong) : ax.origin = ax.xAxis.origin.1 := rfl

lemma origin_mem_xAxis (ax : AxisSystem L B cong) : ax.origin ∈ ax.xAxis.l := ax.xAxis.origin.2

lemma origin_mem_yAxis (ax : AxisSystem L B cong) : ax.origin ∈ ax.yAxis.l := by
  rw [origin, ax.origin_eq]; exact ax.yAxis.origin.2

lemma xAxis_ne_yAxis (hF : EuclidFoundation L B cong) (ax : AxisSystem L B cong) :
    ax.xAxis.l ≠ ax.yAxis.l :=
  ax.perp.ne hF.incidence hF.betweenness hF.planeSep

lemma inter_eq_singleton (hF : EuclidFoundation L B cong) (ax : AxisSystem L B cong) :
    ax.xAxis.l ∩ ax.yAxis.l = {ax.origin} := by
  ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ subsingleton_inter_of_mem_ne hF.incidence ax.xAxis.mem_lines ax.yAxis.mem_lines
    (ax.xAxis_ne_yAxis hF) hz ⟨ax.origin_mem_xAxis, ax.origin_mem_yAxis⟩, ?_⟩
  rintro rfl; exact ⟨ax.origin_mem_xAxis, ax.origin_mem_yAxis⟩

lemma perp_rightAngle (hF : EuclidFoundation L B cong) (ax : AxisSystem L B cong)
    {x y : P} (hx : x ∈ ax.xAxis.l) (hxo : x ≠ ax.origin)
    (hy : y ∈ ax.yAxis.l) (hyo : y ≠ ax.origin) :
    IsRightAngle L B cong x ax.origin y := by
  obtain ⟨hl₁, hl₂, m, hm, hrt⟩ := ax.perp
  have hmo : m = ax.origin := subsingleton_inter_of_mem_ne hF.incidence hl₁ hl₂
    (ax.xAxis_ne_yAxis hF) hm ⟨ax.origin_mem_xAxis, ax.origin_mem_yAxis⟩
  rw [hmo] at hrt
  exact hrt x ⟨hx, hxo⟩ y ⟨hy, hyo⟩

lemma not_areCollinear_axes (hF : EuclidFoundation L B cong) (ax : AxisSystem L B cong)
    {x y : P} (hx : x ∈ ax.xAxis.l) (hxo : x ≠ ax.origin)
    (hy : y ∈ ax.yAxis.l) (hyo : y ≠ ax.origin) :
    ¬ AreCollinear L x ax.origin y :=
  (ax.perp_rightAngle hF hx hxo hy hyo).not_areCollinear

lemma origin_ne_unitPt_y (ax : AxisSystem L B cong) : ax.origin ≠ ax.yAxis.unitPt.1 := by
  rw [origin, ax.origin_eq]; exact ax.yAxis.origin_val_ne_unitPt_val

lemma unitPt_x_notMem_yAxis (hF : EuclidFoundation L B cong) (ax : AxisSystem L B cong) :
    ax.xAxis.unitPt.1 ∉ ax.yAxis.l := fun hmem ↦
  ax.xAxis.origin_val_ne_unitPt_val.symm (Set.mem_singleton_iff.mp
    ((ax.inter_eq_singleton hF) ▸ ⟨ax.xAxis.unitPt.2, hmem⟩))

lemma unitPt_y_notMem_xAxis (hF : EuclidFoundation L B cong) (ax : AxisSystem L B cong) :
    ax.yAxis.unitPt.1 ∉ ax.xAxis.l := fun hmem ↦
  (ax.origin_ne_unitPt_y).symm
    (Set.mem_singleton_iff.mp ((ax.inter_eq_singleton hF) ▸ ⟨hmem, ax.yAxis.unitPt.2⟩))

end AxisSystem

/-- The **perpendicular foot** of `p` on a line `l ∈ L`: `p` itself if `p ∈ l`, and otherwise the
unique point `f ∈ l` such that `pf` is perpendicular to `l` at `f`. -/
noncomputable def perpFoot (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) {l : Set P} (hl : l ∈ L) (p : P) : l :=
  @dite _ (p ∈ l) (Classical.propDecidable _)
    (fun hp ↦ ⟨p, hp⟩)
    (fun hp ↦
      let ex := existsUnique_perp_foot hF hDrop hl hp
      ⟨ex.choose, ex.choose_spec.1.1⟩)

lemma perpFoot_of_mem (hF : EuclidFoundation L B cong) (hDrop : HasDropPerpendicular L B cong)
    {l : Set P} (hl : l ∈ L) {p : P} (hp : p ∈ l) :
    perpFoot hF hDrop hl p = ⟨p, hp⟩ := by
  classical
  exact (dite_eq_left hp : perpFoot hF hDrop hl p = ⟨p, hp⟩)

lemma perpFoot_spec_of_notMem (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) {l : Set P} (hl : l ∈ L) {p : P} (hp : p ∉ l) :
    ∀ x ∈ l, x ≠ (perpFoot hF hDrop hl p).1 →
      IsRightAngle L B cong p (perpFoot hF hDrop hl p).1 x := by
  classical
  have hval : perpFoot hF hDrop hl p =
      let ex := existsUnique_perp_foot hF hDrop hl hp
      ⟨ex.choose, ex.choose_spec.1.1⟩ := dite_eq_right hp
  rw [hval]
  exact (existsUnique_perp_foot hF hDrop hl hp).choose_spec.1.2

lemma perpFoot_eq_of_perp (hF : EuclidFoundation L B cong) (hDrop : HasDropPerpendicular L B cong)
    {l : Set P} (hl : l ∈ L) {p f : P} (hf : f ∈ l)
    (h : p = f ∨ ∀ x ∈ l, x ≠ f → IsRightAngle L B cong p f x) :
    perpFoot hF hDrop hl p = ⟨f, hf⟩ := by
  by_cases hp : p ∈ l
  · rw [perpFoot_of_mem hF hDrop hl hp]
    rcases h with rfl | hrt
    · rfl
    · by_contra hne
      exact (hrt p hp (Subtype.coe_ne_coe.mpr hne)).not_areCollinear
        (hF.incidence.areCollinear_left_right p f)
  · rcases h with rfl | hrt
    · exact absurd hf hp
    · classical
      have hval : perpFoot hF hDrop hl p =
          let ex := existsUnique_perp_foot hF hDrop hl hp
          ⟨ex.choose, ex.choose_spec.1.1⟩ := dite_eq_right hp
      rw [hval]
      exact Subtype.ext ((existsUnique_perp_foot hF hDrop hl hp).unique
        (existsUnique_perp_foot hF hDrop hl hp).choose_spec.1 ⟨hf, hrt⟩)

lemma perpFoot_eq_self_iff (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) {l : Set P} (hl : l ∈ L) (p : P) :
    (perpFoot hF hDrop hl p).1 = p ↔ p ∈ l :=
  ⟨fun h ↦ h ▸ (perpFoot hF hDrop hl p).2,
   fun hp ↦ congrArg Subtype.val (perpFoot_of_mem hF hDrop hl hp)⟩

private lemma perpFoot_off_axis_ne_origin (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax : AxisSystem L B cong) {p : P}
    (hpx : p ∉ ax.xAxis.l) (hpy : p ∉ ax.yAxis.l) :
    (perpFoot hF hDrop ax.xAxis.mem_lines p).1 ≠ ax.origin := by
  intro heq
  have hL := hF.incidence
  have hpo : p ≠ ax.origin := fun h ↦ hpx (h ▸ ax.origin_mem_xAxis)
  have hrt := perpFoot_spec_of_notMem hF hDrop ax.xAxis.mem_lines hpx
  rw [heq] at hrt
  have hperp_op : ArePerpLines L B cong ax.xAxis.l (lTh ax.origin p) :=
    (arePerpLines_iff_exists_rightAngle hF ax.xAxis.mem_lines (lMem hL hpo.symm)
      ax.origin_mem_xAxis (lLeft ax.origin p)).mpr
      ⟨ax.xAxis.unitPt.1, ⟨ax.xAxis.unitPt.2, ax.xAxis.origin_val_ne_unitPt_val.symm⟩,
       p, ⟨lRight ax.origin p, hpo⟩,
       (hrt ax.xAxis.unitPt.1 ax.xAxis.unitPt.2 ax.xAxis.origin_val_ne_unitPt_val.symm).symm⟩
  have hline : lTh ax.origin p = ax.yAxis.l :=
    (corollary1_existsUnique_perp_line hF ax.xAxis.mem_lines ax.origin_mem_xAxis).unique
      ⟨lLeft ax.origin p, hperp_op⟩ ⟨ax.origin_mem_yAxis, ax.perp⟩
  exact hpy (hline ▸ lRight ax.origin p)

private lemma perpFoot_on_yAxis_of_mem_xAxis (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax : AxisSystem L B cong) {p : P}
    (hpx : p ∈ ax.xAxis.l) :
    (perpFoot hF hDrop ax.yAxis.mem_lines p).1 = ax.origin := by
  by_cases hpo : p = ax.origin
  · rw [hpo, perpFoot_of_mem hF hDrop ax.yAxis.mem_lines ax.origin_mem_yAxis]
  · have hpy : p ∉ ax.yAxis.l := fun hpy ↦ hpo (Set.mem_singleton_iff.mp
      ((ax.inter_eq_singleton hF) ▸ ⟨hpx, hpy⟩))
    set fy := perpFoot hF hDrop ax.yAxis.mem_lines p
    by_contra hfyo
    have hrt₁ : IsRightAngle L B cong p fy.1 ax.origin :=
      perpFoot_spec_of_notMem hF hDrop ax.yAxis.mem_lines hpy ax.origin ax.origin_mem_yAxis
        (Ne.symm hfyo)
    have hrt₂ : IsRightAngle L B cong fy.1 ax.origin p :=
      (ax.perp_rightAngle hF hpx hpo fy.2 hfyo).symm
    exact hF.axiomR2 (a := ax.origin) (b := fy.1) (c := p)
      (fun hcol ↦ hrt₁.not_areCollinear hcol.rot.perm₁₂) hrt₂ hrt₁.symm

/-- Canonical `T`-coordinate of a point `x : ol.l` relative to a reference ordered line `ol₀`. -/
noncomputable def orderedLineCoord (hF : EuclidFoundation L B cong)
    (ol₀ ol : OrderedLine L B) (x : ol.l) :
    LineTranslation hF.incidence hF.betweenness hF.congruence hF.midpoints ol₀ :=
  lineTranslationAddEquiv hF.incidence hF.betweenness hF.congruence hF.midpoints ol ol₀
    ((lineTranslationEquivPoint hF.incidence hF.betweenness hF.congruence hF.midpoints ol).symm x)

lemma orderedLineCoord_injective (hF : EuclidFoundation L B cong)
    (ol₀ ol : OrderedLine L B) : Function.Injective (orderedLineCoord hF ol₀ ol) :=
  (lineTranslationAddEquiv hF.incidence hF.betweenness hF.congruence
    hF.midpoints ol ol₀).injective.comp
    (lineTranslationEquivPoint hF.incidence hF.betweenness hF.congruence
      hF.midpoints ol).symm.injective

lemma orderedLineCoord_eq (hF : EuclidFoundation L B cong)
    (ol₀ ol : OrderedLine L B) (x : ol.l) :
    orderedLineCoord hF ol₀ ol x =
      (lineTranslationEquivPoint hF.incidence hF.betweenness hF.congruence hF.midpoints ol₀).symm
        (orderedLineEquiv hF.incidence hF.betweenness hF.congruence ol ol₀ x) := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  have hM : HasMidpoints B cong := hF.midpoints
  apply LineTranslation.eq_of_apply_origin_eq
  have h1 : (orderedLineCoord hF ol₀ ol x) ol₀.origin =
      orderedLineEquiv hL hB hC ol ol₀
        (((lineTranslationEquivPoint hL hB hC hM ol).symm x)
          ((orderedLineEquiv hL hB hC ol ol₀).symm ol₀.origin)) := rfl
  have h2 : ((lineTranslationEquivPoint hL hB hC hM ol₀).symm
      (orderedLineEquiv hL hB hC ol ol₀ x)) ol₀.origin =
      orderedLineEquiv hL hB hC ol ol₀ x :=
    (lineTranslationEquivPoint hL hB hC hM ol₀).apply_symm_apply _
  have h3 : ((lineTranslationEquivPoint hL hB hC hM ol).symm x) ol.origin = x :=
    (lineTranslationEquivPoint hL hB hC hM ol).apply_symm_apply x
  rw [h1, h2, orderedLineEquiv_symm, orderedLineEquiv_origin, h3]

/-- Uniqueness of order- and congruence-preserving maps between ordered lines fixing the origin. -/
lemma eq_orderedLineEquiv_of_cong_strictMono {ol₁ ol₂ : OrderedLine L B}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {f : ol₁.l → ol₂.l}
    (hfo : f ol₁.origin = ol₂.origin)
    (hfc : ∀ x y : ol₁.l, cong (f x).1 (f y).1 x.1 y.1)
    (hfmono : ∀ {x y : ol₁.l}, lineLt ol₁ x y → lineLt ol₂ (f x) (f y)) :
    f = orderedLineEquiv hL hB hC ol₁ ol₂ := by
  set ψ := orderedLineEquiv hL hB hC ol₁ ol₂
  have hψu_cong : cong ol₁.origin.1 ol₁.unitPt.1 ol₂.origin.1 (ψ ol₁.unitPt).1 := by
    have h' := hC.symm (orderedLineEquiv_cong hL hB hC ol₁ ol₂ ol₁.origin ol₁.unitPt)
    rwa [orderedLineEquiv_origin] at h'
  have hfu : f ol₁.unitPt = ψ ol₁.unitPt := Subtype.ext <|
    (exRay hC ol₂.origin_val_ne_unitPt_val ol₁.origin_val_ne_unitPt_val).unique
      ⟨(lineLt_origin_lt_iff hB ol₂ (f ol₁.unitPt)).mp (hfo ▸ hfmono (lineLt_origin_unitPt ol₁)),
       by have h := hfc ol₁.origin ol₁.unitPt; rwa [hfo] at h⟩
      ⟨(lineLt_origin_lt_iff hB ol₂ (ψ ol₁.unitPt)).mp
        ((orderedLineEquiv_origin hL hB hC ol₁ ol₂) ▸
          orderedLineEquiv_strictMono hL hB hC ol₁ ol₂ (lineLt_origin_unitPt ol₁)),
       hC.symm hψu_cong⟩
  let e₁ := ol₁.equivLineThrough hL
  have hψu_ne : ol₂.origin.1 ≠ (ψ ol₁.unitPt).1 := fun h ↦
    ol₁.origin_val_ne_unitPt_val ((hC.degen_iff (h ▸ hψu_cong)).mpr rfl)
  let e₂ : ol₂.l ≃ lTh ol₂.origin.1 (ψ ol₁.unitPt).1 :=
    setEquivOfEq (eq_lineThrough_of_mem hL hψu_ne ol₂.mem_lines ol₂.origin.2 (ψ ol₁.unitPt).2)
  have hfo_val : (e₂ (f (e₁.symm ⟨ol₁.origin.1, lLeft _ _⟩))).1 = ol₂.origin.1 :=
    congrArg Subtype.val hfo
  have hfu_val : (e₂ (f (e₁.symm ⟨ol₁.unitPt.1, lRight _ _⟩))).1 = (ψ ol₁.unitPt).1 :=
    congrArg Subtype.val hfu
  have hψo_val : (e₂ (ψ (e₁.symm ⟨ol₁.origin.1, lLeft _ _⟩))).1 = ol₂.origin.1 :=
    congrArg Subtype.val (orderedLineEquiv_origin hL hB hC ol₁ ol₂)
  have htr : (fun u ↦ e₂ (f (e₁.symm u))) = (fun u ↦ e₂ (ψ (e₁.symm u))) :=
    (eq_lineTransport_of_cong hL hB hC ol₁.origin_val_ne_unitPt_val hψu_ne hψu_cong
      (Subtype.ext hfo_val) (Subtype.ext hfu_val)
      (fun a b ↦ hfc (e₁.symm a) (e₁.symm b))).trans
     (eq_lineTransport_of_cong hL hB hC ol₁.origin_val_ne_unitPt_val hψu_ne hψu_cong
      (Subtype.ext hψo_val) (Subtype.ext rfl)
      (fun a b ↦ orderedLineEquiv_cong hL hB hC ol₁ ol₂ (e₁.symm a) (e₁.symm b))).symm
  ext x
  have hx := congrFun htr (e₁ x)
  rw [e₁.symm_apply_apply] at hx
  exact congrArg Subtype.val (e₂.injective hx)

lemma orderedLineEquiv_trans (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (ol₁ ol₂ ol₃ : OrderedLine L B) (x : ol₁.l) :
    orderedLineEquiv hL hB hC ol₂ ol₃ (orderedLineEquiv hL hB hC ol₁ ol₂ x) =
      orderedLineEquiv hL hB hC ol₁ ol₃ x :=
  congrFun (eq_orderedLineEquiv_of_cong_strictMono hL hB hC
    (by simp)
    (fun a b ↦ hC.trans (orderedLineEquiv_cong hL hB hC ol₂ ol₃ _ _)
      (orderedLineEquiv_cong hL hB hC ol₁ ol₂ a b))
    (fun h ↦ orderedLineEquiv_strictMono hL hB hC ol₂ ol₃
      (orderedLineEquiv_strictMono hL hB hC ol₁ ol₂ h))) x

lemma orderedLineCoord_orderedLineEquiv (hF : EuclidFoundation L B cong)
    (ol₀ ol₁ ol₂ : OrderedLine L B) (x : ol₁.l) :
    orderedLineCoord hF ol₀ ol₂
      (orderedLineEquiv hF.incidence hF.betweenness hF.congruence ol₁ ol₂ x) =
      orderedLineCoord hF ol₀ ol₁ x := by
  rw [orderedLineCoord_eq, orderedLineCoord_eq,
    orderedLineEquiv_trans hF.incidence hF.betweenness hF.congruence ol₁ ol₂ ol₀ x]

/-- **Rectilinear coordinates** in $T \times T$ of a point `p : P` relative to an `AxisSystem`
`ax` and a reference ordered line `ol₀` (`Eucl.tex` Section 8). -/
@[expose] noncomputable def rectilinearCoords (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ol₀ : OrderedLine L B)
    (ax : AxisSystem L B cong) (p : P) :
    LineTranslation hF.incidence hF.betweenness hF.congruence hF.midpoints ol₀ ×
      LineTranslation hF.incidence hF.betweenness hF.congruence hF.midpoints ol₀ :=
  (orderedLineCoord hF ol₀ ax.xAxis (perpFoot hF hDrop ax.xAxis.mem_lines p),
   orderedLineCoord hF ol₀ ax.yAxis (perpFoot hF hDrop ax.yAxis.mem_lines p))

@[simp] lemma rectilinearCoords_def (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ol₀ : OrderedLine L B)
    (ax : AxisSystem L B cong) (p : P) :
    rectilinearCoords hF hDrop ol₀ ax p =
      (orderedLineCoord hF ol₀ ax.xAxis (perpFoot hF hDrop ax.xAxis.mem_lines p),
       orderedLineCoord hF ol₀ ax.yAxis (perpFoot hF hDrop ax.yAxis.mem_lines p)) := rfl

/-- **Uniqueness of rectilinear coordinates** (`Eucl.tex` Section 8, via Corollary 1): points are
uniquely determined by their rectilinear coordinates in $T \times T$. -/
theorem rectilinearCoords_injective (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ol₀ : OrderedLine L B)
    (ax : AxisSystem L B cong) :
    Function.Injective (rectilinearCoords hF hDrop ol₀ ax) := by
  intro p q heq
  have hL := hF.incidence
  have hx : perpFoot hF hDrop ax.xAxis.mem_lines p = perpFoot hF hDrop ax.xAxis.mem_lines q :=
    orderedLineCoord_injective hF ol₀ ax.xAxis (congrArg Prod.fst heq)
  have hy : perpFoot hF hDrop ax.yAxis.mem_lines p = perpFoot hF hDrop ax.yAxis.mem_lines q :=
    orderedLineCoord_injective hF ol₀ ax.yAxis (congrArg Prod.snd heq)
  suffices hcase : ∀ (ax' : AxisSystem L B cong) {u v : P},
      perpFoot hF hDrop ax'.xAxis.mem_lines u = perpFoot hF hDrop ax'.xAxis.mem_lines v →
      perpFoot hF hDrop ax'.yAxis.mem_lines u = perpFoot hF hDrop ax'.yAxis.mem_lines v →
      u ∈ ax'.xAxis.l → u = v by
    by_cases hpx : p ∈ ax.xAxis.l
    · exact hcase ax hx hy hpx
    by_cases hqx : q ∈ ax.xAxis.l
    · exact (hcase ax hx.symm hy.symm hqx).symm
    let axSwap : AxisSystem L B cong :=
      ⟨ax.yAxis, ax.xAxis, ax.perp.symm, ax.origin_eq.symm⟩
    by_cases hpy : p ∈ ax.yAxis.l
    · exact hcase axSwap hy hx hpy
    by_cases hqy : q ∈ ax.yAxis.l
    · exact (hcase axSwap hy.symm hx.symm hqy).symm
    set fx := perpFoot hF hDrop ax.xAxis.mem_lines p
    set fy := perpFoot hF hDrop ax.yAxis.mem_lines p
    have hfxo : fx.1 ≠ ax.origin := perpFoot_off_axis_ne_origin hF hDrop ax hpx hpy
    have hfyo : fy.1 ≠ ax.origin := by
      have h := perpFoot_off_axis_ne_origin hF hDrop axSwap hpy hpx
      simpa [axSwap, AxisSystem.origin, ← ax.origin_eq] using h
    have hp_fx : p ≠ fx.1 := fun h ↦ hpx (h ▸ fx.2)
    have hq_fx : q ≠ fx.1 := fun h ↦ hqx (h ▸ fx.2)
    have hp_fy : p ≠ fy.1 := fun h ↦ hpy (h ▸ fy.2)
    have hq_fy : q ≠ fy.1 := fun h ↦ hqy (h ▸ fy.2)
    have hperp_px : ArePerpLines L B cong ax.xAxis.l (lTh fx.1 p) :=
      (arePerpLines_iff_exists_rightAngle hF ax.xAxis.mem_lines (lMem hL hp_fx.symm)
        fx.2 (lLeft fx.1 p)).mpr ⟨ax.origin, ⟨ax.origin_mem_xAxis, hfxo.symm⟩,
        p, ⟨lRight fx.1 p, hp_fx⟩,
        (perpFoot_spec_of_notMem hF hDrop ax.xAxis.mem_lines hpx ax.origin ax.origin_mem_xAxis
          hfxo.symm).symm⟩
    have hperp_qx : ArePerpLines L B cong ax.xAxis.l (lTh fx.1 q) :=
      (arePerpLines_iff_exists_rightAngle hF ax.xAxis.mem_lines (lMem hL hq_fx.symm)
        fx.2 (lLeft fx.1 q)).mpr ⟨ax.origin, ⟨ax.origin_mem_xAxis, hfxo.symm⟩,
        q, ⟨lRight fx.1 q, hq_fx⟩,
        (by
          have h := perpFoot_spec_of_notMem hF hDrop ax.xAxis.mem_lines hqx
            ax.origin ax.origin_mem_xAxis
          rw [← congrArg Subtype.val hx] at h
          exact (h hfxo.symm).symm)⟩
    have hline_x : lTh fx.1 p = lTh fx.1 q :=
      (corollary1_existsUnique_perp_line hF ax.xAxis.mem_lines fx.2).unique
        ⟨lLeft fx.1 p, hperp_px⟩ ⟨lLeft fx.1 q, hperp_qx⟩
    have hperp_py : ArePerpLines L B cong ax.yAxis.l (lTh fy.1 p) :=
      (arePerpLines_iff_exists_rightAngle hF ax.yAxis.mem_lines (lMem hL hp_fy.symm)
        fy.2 (lLeft fy.1 p)).mpr ⟨ax.origin, ⟨ax.origin_mem_yAxis, hfyo.symm⟩,
        p, ⟨lRight fy.1 p, hp_fy⟩,
        (perpFoot_spec_of_notMem hF hDrop ax.yAxis.mem_lines hpy ax.origin ax.origin_mem_yAxis
          hfyo.symm).symm⟩
    have hperp_qy : ArePerpLines L B cong ax.yAxis.l (lTh fy.1 q) :=
      (arePerpLines_iff_exists_rightAngle hF ax.yAxis.mem_lines (lMem hL hq_fy.symm)
        fy.2 (lLeft fy.1 q)).mpr ⟨ax.origin, ⟨ax.origin_mem_yAxis, hfyo.symm⟩,
        q, ⟨lRight fy.1 q, hq_fy⟩,
        (by
          have h := perpFoot_spec_of_notMem hF hDrop ax.yAxis.mem_lines hqy
            ax.origin ax.origin_mem_yAxis
          rw [← congrArg Subtype.val hy] at h
          exact (h hfyo.symm).symm)⟩
    have hline_y : lTh fy.1 p = lTh fy.1 q :=
      (corollary1_existsUnique_perp_line hF ax.yAxis.mem_lines fy.2).unique
        ⟨lLeft fy.1 p, hperp_py⟩ ⟨lLeft fy.1 q, hperp_qy⟩
    have hne_lines : lTh fx.1 p ≠ lTh fy.1 p := by
      intro heq_l
      have hfxy : fx.1 ≠ fy.1 := fun h ↦ hfxo (Set.mem_singleton_iff.mp
        ((ax.inter_eq_singleton hF) ▸ ⟨fx.2, h ▸ fy.2⟩))
      have hnc_oxy : ¬ AreCollinear L ax.origin fx.1 fy.1 := fun hcol ↦
        (ax.not_areCollinear_axes hF fx.2 hfxo fy.2 hfyo) hcol.perm₁₂
      have hfy_lpx : fy.1 ∈ lTh fx.1 p := heq_l ▸ lLeft fy.1 p
      have hfx_lpy : fx.1 ∈ lTh fy.1 p := heq_l.symm ▸ lLeft fx.1 p
      have hrt₁ : IsRightAngle L B cong ax.origin fx.1 fy.1 := by
        have ⟨hl₁, hl₂, m, hm, hrt⟩ := hperp_px
        have hmf : m = fx.1 := subsingleton_inter_of_mem_ne hL hl₁ hl₂
          (ArePerpLines.ne hL hF.betweenness hF.planeSep hperp_px) hm ⟨fx.2, lLeft fx.1 p⟩
        rw [hmf] at hrt
        exact hrt ax.origin ⟨ax.origin_mem_xAxis, hfxo.symm⟩ fy.1 ⟨hfy_lpx, hfxy.symm⟩
      have hrt₂ : IsRightAngle L B cong ax.origin fy.1 fx.1 := by
        have ⟨hl₁, hl₂, m, hm, hrt⟩ := hperp_py
        have hmf : m = fy.1 := subsingleton_inter_of_mem_ne hL hl₁ hl₂
          (ArePerpLines.ne hL hF.betweenness hF.planeSep hperp_py) hm ⟨fy.2, lLeft fy.1 p⟩
        rw [hmf] at hrt
        exact hrt ax.origin ⟨ax.origin_mem_yAxis, hfyo.symm⟩ fx.1 ⟨hfx_lpy, hfxy⟩
      exact hF.axiomR2 (a := fx.1) (b := fy.1) (c := ax.origin)
        (fun hcol ↦ hnc_oxy hcol.rot.rot) hrt₁.symm hrt₂.symm
    have hp_mem : p ∈ lTh fx.1 p ∩ lTh fy.1 p := ⟨lRight fx.1 p, lRight fy.1 p⟩
    have hq_mem : q ∈ lTh fx.1 p ∩ lTh fy.1 p :=
      ⟨hline_x ▸ lRight fx.1 q, hline_y ▸ lRight fy.1 q⟩
    exact subsingleton_inter_of_mem_ne hL (lMem hL hp_fx.symm) (lMem hL hp_fy.symm)
      hne_lines hp_mem hq_mem
  · intro ax' u v hxu hyu hux
    have hfv_x : (perpFoot hF hDrop ax'.xAxis.mem_lines v).1 = u := by
      rw [← hxu, perpFoot_of_mem hF hDrop ax'.xAxis.mem_lines hux]
    by_cases hvx : v ∈ ax'.xAxis.l
    · rw [perpFoot_of_mem hF hDrop ax'.xAxis.mem_lines hvx] at hfv_x
      exact hfv_x.symm
    · exfalso
      have hfy_u : (perpFoot hF hDrop ax'.yAxis.mem_lines u).1 = ax'.origin :=
        perpFoot_on_yAxis_of_mem_xAxis hF hDrop ax' hux
      have hfy_v : (perpFoot hF hDrop ax'.yAxis.mem_lines v).1 = ax'.origin := by
        rw [← hyu, hfy_u]
      have hvy : v ∉ ax'.yAxis.l := fun hvy ↦ by
        have hv_eq : v = ax'.origin := by
          rw [← hfy_v, perpFoot_of_mem hF hDrop ax'.yAxis.mem_lines hvy]
        exact hvx (hv_eq ▸ ax'.origin_mem_xAxis)
      have hvo : v ≠ ax'.origin := fun h ↦ hvy (h ▸ ax'.origin_mem_yAxis)
      have hrt_ov : IsRightAngle L B cong v ax'.origin ax'.yAxis.unitPt.1 := by
        have h := perpFoot_spec_of_notMem hF hDrop ax'.yAxis.mem_lines hvy
          ax'.yAxis.unitPt.1 ax'.yAxis.unitPt.2
        rw [hfy_v] at h
        exact h ax'.origin_ne_unitPt_y.symm
      have hperp_ov : ArePerpLines L B cong ax'.yAxis.l (lTh ax'.origin v) :=
        (arePerpLines_iff_exists_rightAngle hF ax'.yAxis.mem_lines (lMem hL hvo.symm)
          ax'.origin_mem_yAxis (lLeft ax'.origin v)).mpr
          ⟨ax'.yAxis.unitPt.1, ⟨ax'.yAxis.unitPt.2, ax'.origin_ne_unitPt_y.symm⟩,
           v, ⟨lRight ax'.origin v, hvo⟩, hrt_ov.symm⟩
      have hline : lTh ax'.origin v = ax'.xAxis.l :=
        (corollary1_existsUnique_perp_line hF ax'.yAxis.mem_lines ax'.origin_mem_yAxis).unique
          ⟨lLeft ax'.origin v, hperp_ov⟩ ⟨ax'.origin_mem_xAxis, ax'.perp.symm⟩
      exact hvx (hline ▸ lRight ax'.origin v)

end AxesAndRectilinearCoords

section RigidMotionsAndPreservation

variable {P : Type*} {L : Set (Set P)} {B : P → P → P → Prop} {cong : P → P → P → P → Prop}

local notation "lTh" => lineThrough L
local notation "lLeft" => mem_lineThrough_left L
local notation "lRight" => mem_lineThrough_right L
local notation "lComm" => lineThrough_comm L
local notation "lMem" => lineThrough_mem
local notation "exRay" => SegmentCongruenceAxioms.existsUnique_ray

private lemma exists_ne_mem_line (hF : EuclidFoundation L B cong) {l : Set P} (hl : l ∈ L) (m : P) :
    ∃ p ∈ l, p ≠ m := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep
  obtain ⟨H₁, H₂, hp⟩ := hPS l hl; obtain ⟨u, hu⟩ := hp.nonempty_left
  obtain ⟨v, hv⟩ := hp.nonempty_right
  have huv : u ≠ v := fun h ↦ Set.disjoint_left.mp hp.disjoint hu (h ▸ hv)
  by_cases hm_uv : m ∈ lTh u v
  · obtain ⟨w, hw_uv⟩ := hL.exists_notMem_of_mem (lMem hL huv); by_cases hwl : w ∈ l
    · exact ⟨w, hwl, fun h ↦ hw_uv (h ▸ hm_uv)⟩
    · rcases (show w ∈ H₁ ∪ H₂ by rw [hp.union_eq]; exact hwl) with hw1 | hw2
      · obtain ⟨z, hzwv, hzl⟩ := hp.cross_line hw1 hv
        have hwzv : B w z v := hzwv
        refine ⟨z, hzl, fun h ↦ hw_uv ?_⟩
        have hline_wv : lTh w v = lTh u v :=
          (eq_lineThrough_of_mem hL (hB.ne₂₃ hwzv)
            (@lineThrough_mem P L hL w v (hB.ne₁₃ hwzv))
            ((areCollinear_iff_mem_lineThrough hL (hB.ne₁₃ hwzv) z).mp
              (hB.areCollinear hwzv).perm₂₃)
            (lRight w v)).trans
            (eq_lineThrough_of_mem hL (hB.ne₂₃ hwzv) (lMem hL huv) (h ▸ hm_uv) (lRight u v)).symm
        exact hline_wv ▸ lLeft w v
      · obtain ⟨z, hzuw, hzl⟩ := hp.cross_line hu hw2
        have huzw : B u z w := hzuw
        refine ⟨z, hzl, fun h ↦ hw_uv ?_⟩
        have hline_uw : lTh u w = lTh u v :=
          (eq_lineThrough_of_mem hL (hB.ne₁₂ huzw)
            (@lineThrough_mem P L hL u w (hB.ne₁₃ huzw))
            (lLeft u w)
            ((areCollinear_iff_mem_lineThrough hL (hB.ne₁₃ huzw) z).mp
              (hB.areCollinear huzw).perm₂₃)).trans
            (eq_lineThrough_of_mem hL (hB.ne₁₂ huzw) (lMem hL huv) (lLeft u v) (h ▸ hm_uv)).symm
        exact hline_uw ▸ lRight u w
  · obtain ⟨z, hzuv, hzl⟩ := hp.cross_line hu hv
    exact ⟨z, hzl, fun h ↦ hm_uv (h ▸ (areCollinear_iff_mem_lineThrough hL huv z).mp
      (hB.areCollinear hzuv).perm₂₃)⟩

/-- A **rigid motion** of the plane (`Eucl.tex` Section 8): a bijection of `P` preserving
congruence of segments. -/
structure RigidMotion (cong : P → P → P → P → Prop) where
  /-- Underlying bijection of the plane. -/
  toEquiv : P ≃ P
  /-- Preservation of segment congruence. -/
  cong_apply : ∀ x y : P, cong (toEquiv x) (toEquiv y) x y

namespace RigidMotion

instance instCoeFun : CoeFun (RigidMotion cong) (fun _ ↦ P → P) where
  coe φ := φ.toEquiv

@[ext] theorem ext {φ₁ φ₂ : RigidMotion cong} (h : ∀ x : P, φ₁ x = φ₂ x) : φ₁ = φ₂ := by
  cases φ₁; cases φ₂; congr; exact Equiv.ext h

/-- The identity rigid motion. -/
def refl (hC : SegmentCongruenceAxioms L B cong) : RigidMotion cong where
  toEquiv := Equiv.refl P
  cong_apply x y := hC.refl x y

/-- The inverse of a rigid motion. -/
def symm (hC : SegmentCongruenceAxioms L B cong) (φ : RigidMotion cong) : RigidMotion cong where
  toEquiv := φ.toEquiv.symm
  cong_apply x y := by
    have h := hC.symm (φ.cong_apply (φ.toEquiv.symm x) (φ.toEquiv.symm y))
    simpa only [Equiv.apply_symm_apply] using h

/-- Composition of rigid motions. -/
def trans (hC : SegmentCongruenceAxioms L B cong) (φ₁ φ₂ : RigidMotion cong) :
    RigidMotion cong where
  toEquiv := φ₁.toEquiv.trans φ₂.toEquiv
  cong_apply x y := hC.trans (φ₂.cong_apply (φ₁ x) (φ₁ y)) (φ₁.cong_apply x y)

@[simp] lemma symm_apply_apply (hC : SegmentCongruenceAxioms L B cong)
    (φ : RigidMotion cong) (x : P) :
    (φ.symm hC) (φ x) = x := φ.toEquiv.symm_apply_apply x

@[simp] lemma apply_symm_apply (hC : SegmentCongruenceAxioms L B cong)
    (φ : RigidMotion cong) (x : P) :
    φ ((φ.symm hC) x) = x := φ.toEquiv.apply_symm_apply x

lemma symm_image_image (hC : SegmentCongruenceAxioms L B cong)
    (φ : RigidMotion cong) (s : Set P) :
    (φ.symm hC) '' (φ '' s) = s := by
  ext u
  refine ⟨?_, fun hu ↦ ⟨φ u, ⟨u, hu, rfl⟩, φ.symm_apply_apply hC u⟩⟩
  rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  rwa [φ.symm_apply_apply]

private lemma preserves_between_of_between (hF : EuclidFoundation L B cong)
    (φ : RigidMotion cong) {x y z : P} (hxyz : B x y z) : B (φ x) (φ y) (φ z) := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  have hxy : x ≠ y := hB.ne₁₂ hxyz
  have hxz : x ≠ z := hB.ne₁₃ hxyz
  have hφxy : φ x ≠ φ y := φ.toEquiv.injective.ne hxy
  have hφxz : φ x ≠ φ z := φ.toEquiv.injective.ne hxz
  have hy_xz : y ∈ lTh x z :=
    (areCollinear_iff_mem_lineThrough hL hxz y).mp (hB.areCollinear hxyz).perm₂₃
  have hcol_φ : AreCollinear L (φ x) (φ y) (φ z) := by
    by_contra hnc
    obtain ⟨s, hs⟩ := hL.exists_notMem_of_mem (lMem hL hxz)
    obtain ⟨y₀, hss_y₀, hxy₀_φ, hzy₀_φ⟩ :=
      hF.axiomT (fun hcol ↦ hnc hcol.perm₂₃) (hC.symm (φ.cong_apply x z)) hs
    have hy₀_xz : y₀ ∉ lTh x z := hss_y₀.2.1
    have hyy₀ : y ≠ y₀ := fun h ↦ hy₀_xz (h ▸ hy_xz)
    have hxy₀ : cong x y x y₀ := hC.symm (hC.trans hxy₀_φ (φ.cong_apply x y))
    have hzy₀ : cong z y z y₀ := hC.symm (hC.trans hzy₀_φ (φ.cong_apply z y))
    obtain ⟨m, hm_yy₀⟩ := hF.midpoints hyy₀
    have hm_on : m ∈ lTh y y₀ :=
      (areCollinear_iff_mem_lineThrough hL hyy₀ m).mp (hB.areCollinear hm_yy₀.1).perm₂₃
    obtain ⟨perp, ⟨hm_perp, hperp⟩, _⟩ :=
      corollary1_existsUnique_perp_line hF (lMem hL hyy₀) hm_on
    have hx_perp : x ∈ perp :=
      chord_perp_bisector_passes_through_center hF hyy₀ hxy₀ hm_yy₀ hm_perp hperp
    have hz_perp : z ∈ perp :=
      chord_perp_bisector_passes_through_center hF hyy₀ hzy₀ hm_yy₀ hm_perp hperp
    have hline_perp : lTh x z = perp :=
      (eq_lineThrough_of_mem hL hxz hperp.2.1 hx_perp hz_perp).symm
    have hm_xz : m ∈ lTh x z := hline_perp ▸ hm_perp
    have hym : y ≠ m := hB.ne₁₂ hm_yy₀.1
    have hline_ym : lTh y m = lTh x z :=
      (eq_lineThrough_of_mem hL hym (lMem hL hxz) hy_xz hm_xz).symm
    exact hy₀_xz (hline_ym ▸ (areCollinear_iff_mem_lineThrough hL hym y₀).mp
      (hB.areCollinear hm_yy₀.1))
  have hφy_xz : φ y ∈ lTh (φ x) (φ z) :=
    (areCollinear_iff_mem_lineThrough hL hφxz (φ y)).mp hcol_φ.perm₂₃
  let ψ := lineTransport hL hB hC hxz hφxz (hC.symm (φ.cong_apply x z))
  let y' := ψ ⟨y, hy_xz⟩
  have hy'_bet : B (φ x) y'.1 (φ z) := by
    have h := (lineTransportEquiv_between_iff hL hB hC hxz hφxz
      (hC.symm (φ.cong_apply x z)) ⟨x, lLeft x z⟩ ⟨y, hy_xz⟩ ⟨z, lRight x z⟩).mp hxyz
    change B (lineTransport hL hB hC hxz hφxz (hC.symm (φ.cong_apply x z)) ⟨x, lLeft x z⟩).1
      y'.1
      (lineTransport hL hB hC hxz hφxz (hC.symm (φ.cong_apply x z)) ⟨z, lRight x z⟩).1 at h
    rwa [lineTransport_left, lineTransport_right] at h
  have hφx_y' : cong (φ x) y'.1 x y := by
    have h := lineTransport_cong hL hB hC hxz hφxz (hC.symm (φ.cong_apply x z))
      ⟨x, lLeft x z⟩ ⟨y, hy_xz⟩
    rwa [lineTransport_left] at h
  have hφz_y' : cong (φ z) y'.1 z y := by
    have h := lineTransport_cong hL hB hC hxz hφxz (hC.symm (φ.cong_apply x z))
      ⟨z, lRight x z⟩ ⟨y, hy_xz⟩
    rwa [lineTransport_right] at h
  have hφy_ray : φ y ∈ ray B (φ x) (φ z) \ {φ x} := by
    rcases lineThrough_trichotomy hL hB hφxz hφy_xz with h1 | h2 | h3
    · exact absurd h1 hφxy.symm
    · exact h2
    · exfalso
      have hbet1 : B y'.1 (φ x) (φ y) :=
        hB.trans_inner_right (hB.symm hy'_bet) (hB.symm h3)
      have hbet' : B (φ z) y'.1 (φ y) :=
        hB.trans_of_between_left (hB.symm hy'_bet) hbet1
      exact not_cong_of_between_right hB hC hbet'
        (hC.trans hφz_y' (hC.symm (φ.cong_apply z y)))
  have hy'_eq : y'.1 = φ y := (exRay hC hφxz hxy).unique
    ⟨⟨Or.inr (Or.inr (Or.inl hy'_bet)), (hB.ne₁₂ hy'_bet).symm⟩, hφx_y'⟩
    ⟨hφy_ray, φ.cong_apply x y⟩
  rwa [← hy'_eq]

/-- A rigid motion preserves strict betweenness. -/
theorem preserves_between (hF : EuclidFoundation L B cong) (φ : RigidMotion cong)
    (x y z : P) : B x y z ↔ B (φ x) (φ y) (φ z) := by
  refine ⟨φ.preserves_between_of_between hF, fun h ↦ ?_⟩
  have h' := (φ.symm hF.congruence).preserves_between_of_between hF h
  simpa only [symm_apply_apply] using h'

/-- A rigid motion preserves collinearity of triples. -/
theorem preserves_areCollinear (hF : EuclidFoundation L B cong) (φ : RigidMotion cong)
    (x y z : P) : AreCollinear L x y z ↔ AreCollinear L (φ x) (φ y) (φ z) := by
  let hL := hF.incidence; let hB := hF.betweenness
  suffices hfwd : ∀ (ψ : RigidMotion cong) {a b c : P},
      AreCollinear L a b c → AreCollinear L (ψ a) (ψ b) (ψ c) from
    ⟨hfwd φ, fun h ↦ by
      have h' := hfwd (φ.symm hF.congruence) h
      simpa only [symm_apply_apply] using h'⟩
  intro ψ a b c hcol
  by_cases hab : a = b; · subst hab; exact hL.areCollinear_left_left (ψ a) (ψ c)
  by_cases hbc : b = c; · subst hbc; exact hL.areCollinear_right_right (ψ a) (ψ b)
  by_cases hac : a = c; · subst hac; exact hL.areCollinear_left_right (ψ a) (ψ b)
  rcases hB.trichotomy hab hbc hac hcol with h1 | h2 | h3
  · exact hB.areCollinear ((ψ.preserves_between hF a b c).mp h1)
  · exact (hB.areCollinear ((ψ.preserves_between hF b a c).mp h2)).perm₁₂
  · exact (hB.areCollinear ((ψ.preserves_between hF a c b).mp h3)).perm₂₃

/-- Image of `lineThrough L a b` under a rigid motion. -/
theorem lineThrough_image (hF : EuclidFoundation L B cong) (φ : RigidMotion cong)
    {a b : P} (hab : a ≠ b) : φ '' lTh a b = lTh (φ a) (φ b) := by
  let hL := hF.incidence
  have hφab : φ a ≠ φ b := φ.toEquiv.injective.ne hab
  ext y; simp only [Set.mem_image]; constructor
  · rintro ⟨x, hx, rfl⟩
    exact (areCollinear_iff_mem_lineThrough hL hφab (φ x)).mp
      ((φ.preserves_areCollinear hF a b x).mp ((areCollinear_iff_mem_lineThrough hL hab x).mpr hx))
  · intro hy
    refine ⟨(φ.symm hF.congruence) y, ?_, φ.apply_symm_apply hF.congruence y⟩
    have hcol := (φ.preserves_areCollinear hF a b ((φ.symm hF.congruence) y)).mpr
      (by rw [φ.apply_symm_apply]; exact (areCollinear_iff_mem_lineThrough hL hφab y).mpr hy)
    exact (areCollinear_iff_mem_lineThrough hL hab _).mp hcol

/-- A rigid motion maps lines in `L` to lines in `L`. -/
theorem image_line_mem (hF : EuclidFoundation L B cong) (φ : RigidMotion cong)
    {l : Set P} (hl : l ∈ L) : φ '' l ∈ L := by
  let hL := hF.incidence
  obtain ⟨a, hal⟩ := hL.1 l hl
  obtain ⟨b, hbl, hba⟩ := exists_ne_mem_line hF hl a
  have hline : l = lTh a b := eq_lineThrough_of_mem hL hba.symm hl hal hbl
  rw [hline, φ.lineThrough_image hF hba.symm]
  exact lMem hL (φ.toEquiv.injective.ne hba.symm)

/-- A rigid motion preserves `SameSide`. -/
theorem preserves_sameSide (hF : EuclidFoundation L B cong) (φ : RigidMotion cong)
    (l : Set P) (x y : P) :
    SameSide L B l x y ↔ SameSide L B (φ '' l) (φ x) (φ y) := by
  refine ⟨fun ⟨hl, hx, hy, hno⟩ ↦ ⟨φ.image_line_mem hF hl, ?_, ?_, ?_⟩,
    fun ⟨hl', hx', hy', hno'⟩ ↦ ?_⟩
  · rintro ⟨u, hul, hu⟩; exact hx (φ.toEquiv.injective hu ▸ hul)
  · rintro ⟨u, hul, hu⟩; exact hy (φ.toEquiv.injective hu ▸ hul)
  · rintro ⟨_, ⟨z, hzl, rfl⟩, hbet⟩
    exact hno ⟨z, hzl, (φ.preserves_between hF x z y).mpr hbet⟩
  · have hl : l ∈ L := by
      have h := (φ.symm hF.congruence).image_line_mem hF hl'
      rwa [φ.symm_image_image hF.congruence l] at h
    exact ⟨hl, fun hx ↦ hx' ⟨x, hx, rfl⟩, fun hy ↦ hy' ⟨y, hy, rfl⟩, fun ⟨z, hzl, hbet⟩ ↦
      hno' ⟨φ z, ⟨z, hzl, rfl⟩, (φ.preserves_between hF x z y).mp hbet⟩⟩

/-- A rigid motion preserves `OppositeSide`. -/
theorem preserves_oppositeSide (hF : EuclidFoundation L B cong) (φ : RigidMotion cong)
    (l : Set P) (x y : P) :
    OppositeSide L B l x y ↔ OppositeSide L B (φ '' l) (φ x) (φ y) := by
  refine ⟨fun ⟨hl, hx, hy, z, hzl, hbet⟩ ↦
      ⟨φ.image_line_mem hF hl, fun ⟨u, hul, hu⟩ ↦ hx (φ.toEquiv.injective hu ▸ hul),
       fun ⟨u, hul, hu⟩ ↦ hy (φ.toEquiv.injective hu ▸ hul),
       φ z, ⟨z, hzl, rfl⟩, (φ.preserves_between hF x z y).mp hbet⟩,
    fun ⟨hl', hx', hy', w, ⟨z, hzl, hw⟩, hbet⟩ ↦ ?_⟩
  subst hw
  have hl : l ∈ L := by
    have h := (φ.symm hF.congruence).image_line_mem hF hl'
    rwa [φ.symm_image_image hF.congruence l] at h
  exact ⟨hl, fun hx ↦ hx' ⟨x, hx, rfl⟩, fun hy ↦ hy' ⟨y, hy, rfl⟩,
    z, hzl, (φ.preserves_between hF x z y).mpr hbet⟩

/-- Image of `ray B o a` under a rigid motion. -/
theorem ray_image (hF : EuclidFoundation L B cong) (φ : RigidMotion cong) (o a : P) :
    φ '' ray B o a = ray B (φ o) (φ a) := by
  ext y; simp only [Set.mem_image, mem_ray_iff]; constructor
  · rintro ⟨x, rfl | rfl | h1 | h2, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ((φ.preserves_between hF o x a).mp h1)))
    · exact Or.inr (Or.inr (Or.inr ((φ.preserves_between hF o a x).mp h2)))
  · intro hy
    refine ⟨(φ.symm hF.congruence) y, ?_, φ.apply_symm_apply hF.congruence y⟩
    rcases hy with h1 | h2 | h3 | h4
    · exact Or.inl (by rw [h1, symm_apply_apply])
    · exact Or.inr (Or.inl (by rw [h2, symm_apply_apply]))
    · exact Or.inr (Or.inr (Or.inl ((φ.preserves_between hF o _ a).mpr
        (by rw [φ.apply_symm_apply]; exact h3))))
    · exact Or.inr (Or.inr (Or.inr ((φ.preserves_between hF o a _).mpr
        (by rw [φ.apply_symm_apply]; exact h4))))

/-- A rigid motion preserves right angles. -/
theorem preserves_isRightAngle (hF : EuclidFoundation L B cong) (φ : RigidMotion cong)
    (u v w : P) : IsRightAngle L B cong u v w ↔ IsRightAngle L B cong (φ u) (φ v) (φ w) := by
  let hC := hF.congruence
  suffices hfwd : ∀ (ψ : RigidMotion cong) {a b c : P},
      IsRightAngle L B cong a b c → IsRightAngle L B cong (ψ a) (ψ b) (ψ c) from
    ⟨hfwd φ, fun h ↦ by
      have h' := hfwd (φ.symm hC) h
      simpa only [symm_apply_apply] using h'⟩
  intro ψ a b c ⟨hnc, p, q, r, ⟨hpbq, hbpq, hr_pq, hrpq⟩, hray⟩
  have hpq : p ≠ q := hF.betweenness.ne₁₃ hpbq
  have hr_ψpq : ψ r ∉ lTh (ψ p) (ψ q) := by
    rw [← ψ.lineThrough_image hF hpq]
    rintro ⟨z, hz, hzr⟩
    exact hr_pq (ψ.toEquiv.injective hzr ▸ hz)
  refine ⟨fun hcol ↦ hnc ((ψ.preserves_areCollinear hF a b c).mpr hcol),
    ψ p, ψ q, ψ r,
    ⟨(ψ.preserves_between hF p b q).mp hpbq,
     hC.trans (ψ.cong_apply b p) (hC.trans hbpq (hC.symm (ψ.cong_apply b q))),
     hr_ψpq,
     hC.trans (ψ.cong_apply r p) (hC.trans hrpq (hC.symm (ψ.cong_apply r q)))⟩, ?_⟩
  rcases hray with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [← ψ.ray_image hF, ← ψ.ray_image hF, h1]
    · rw [← ψ.ray_image hF, ← ψ.ray_image hF, h2]
  · right
    refine ⟨?_, ?_⟩
    · rw [← ψ.ray_image hF, ← ψ.ray_image hF, h1]
    · rw [← ψ.ray_image hF, ← ψ.ray_image hF, h2]

/-- A rigid motion preserves perpendicularity of lines. -/
theorem preserves_arePerpLines (hF : EuclidFoundation L B cong) (φ : RigidMotion cong)
    (l₁ l₂ : Set P) :
    ArePerpLines L B cong l₁ l₂ ↔ ArePerpLines L B cong (φ '' l₁) (φ '' l₂) := by
  let hC := hF.congruence
  suffices hfwd : ∀ (ψ : RigidMotion cong) {m₁ m₂ : Set P},
      ArePerpLines L B cong m₁ m₂ → ArePerpLines L B cong (ψ '' m₁) (ψ '' m₂) from
    ⟨hfwd φ, fun h ↦ by
      have h' := hfwd (φ.symm hC) h
      rwa [φ.symm_image_image hC l₁, φ.symm_image_image hC l₂] at h'⟩
  intro ψ m₁ m₂ ⟨hm₁, hm₂, o, ⟨ho₁, ho₂⟩, hrt⟩
  refine ⟨ψ.image_line_mem hF hm₁, ψ.image_line_mem hF hm₂,
    ψ o, ⟨⟨o, ho₁, rfl⟩, ⟨o, ho₂, rfl⟩⟩, ?_⟩
  rintro _ ⟨⟨b, hb₁, rfl⟩, hbo⟩ _ ⟨⟨a, ha₂, rfl⟩, hao⟩
  exact (ψ.preserves_isRightAngle hF b o a).mp
    (hrt b ⟨hb₁, fun h ↦ hbo (congrArg ψ h)⟩ a ⟨ha₂, fun h ↦ hao (congrArg ψ h)⟩)

/-- A rigid motion preserves angle congruence. -/
theorem preserves_angleCong (hF : EuclidFoundation L B cong) (φ : RigidMotion cong)
    (a b c d e f : P) :
    AngleCong L B cong a b c d e f ↔
      AngleCong L B cong (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) := by
  let hC := hF.congruence
  suffices hfwd : ∀ (ψ : RigidMotion cong) {u₁ v₁ w₁ u₂ v₂ w₂ : P},
      AngleCong L B cong u₁ v₁ w₁ u₂ v₂ w₂ →
      AngleCong L B cong (ψ u₁) (ψ v₁) (ψ w₁) (ψ u₂) (ψ v₂) (ψ w₂) from
    ⟨hfwd φ, fun h ↦ by
      have h' := hfwd (φ.symm hC) h
      simpa only [symm_apply_apply] using h'⟩
  intro ψ u₁ v₁ w₁ u₂ v₂ w₂ ⟨hnc₁, hnc₂, a₁, ha₁, c₁, hc₁, a₂, ha₂, c₂, hc₂, hba, hbc, hac⟩
  refine ⟨fun h ↦ hnc₁ ((ψ.preserves_areCollinear hF u₁ v₁ w₁).mpr h),
    fun h ↦ hnc₂ ((ψ.preserves_areCollinear hF u₂ v₂ w₂).mpr h),
    ψ a₁, ⟨ψ.ray_image hF v₁ u₁ ▸ ⟨a₁, ha₁.1, rfl⟩, ψ.toEquiv.injective.ne ha₁.2⟩,
    ψ c₁, ⟨ψ.ray_image hF v₁ w₁ ▸ ⟨c₁, hc₁.1, rfl⟩, ψ.toEquiv.injective.ne hc₁.2⟩,
    ψ a₂, ⟨ψ.ray_image hF v₂ u₂ ▸ ⟨a₂, ha₂.1, rfl⟩, ψ.toEquiv.injective.ne ha₂.2⟩,
    ψ c₂, ⟨ψ.ray_image hF v₂ w₂ ▸ ⟨c₂, hc₂.1, rfl⟩, ψ.toEquiv.injective.ne hc₂.2⟩,
    hC.trans (ψ.cong_apply v₂ a₂) (hC.trans hba (hC.symm (ψ.cong_apply v₁ a₁))),
    hC.trans (ψ.cong_apply v₂ c₂) (hC.trans hbc (hC.symm (ψ.cong_apply v₁ c₁))),
    hC.trans (ψ.cong_apply a₂ c₂) (hC.trans hac (hC.symm (ψ.cong_apply a₁ c₁)))⟩

/-- Image of an ordered line under a rigid motion. -/
@[expose] def mapOrderedLine (hF : EuclidFoundation L B cong) (φ : RigidMotion cong)
    (ol : OrderedLine L B) : OrderedLine L B where
  l := φ '' ol.l
  mem_lines := φ.image_line_mem hF ol.mem_lines
  origin := ⟨φ ol.origin.1, ⟨ol.origin.1, ol.origin.2, rfl⟩⟩
  unitPt := ⟨φ ol.unitPt.1, ⟨ol.unitPt.1, ol.unitPt.2, rfl⟩⟩
  origin_ne_unitPt := Subtype.coe_ne_coe.mp (φ.toEquiv.injective.ne ol.origin_val_ne_unitPt_val)

/-- On an ordered line `ol`, a rigid motion agrees with `orderedLineEquiv` into
`φ.mapOrderedLine`. -/
lemma mapOrderedLine_apply_eq_orderedLineEquiv (hF : EuclidFoundation L B cong)
    (φ : RigidMotion cong) (ol : OrderedLine L B) (x : ol.l) :
    (⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩ : (φ.mapOrderedLine hF ol).l) =
      orderedLineEquiv hF.incidence hF.betweenness hF.congruence ol (φ.mapOrderedLine hF ol) x := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  let f : ol.l → (φ.mapOrderedLine hF ol).l := fun u ↦ ⟨φ u.1, ⟨u.1, u.2, rfl⟩⟩
  have hfc : ∀ u v : ol.l, cong (f u).1 (f v).1 u.1 v.1 := fun u v ↦ φ.cong_apply u.1 v.1
  have hfmono :
      ∀ {u v : ol.l}, lineLt ol u v → lineLt (φ.mapOrderedLine hF ol) (f u) (f v) := by
    intro u v huv
    rcases huv with ⟨rfl, hv⟩ | ⟨hu, rfl⟩ | ⟨hu, hv⟩ | ⟨hu, hv, huv⟩ | ⟨hu, hv, huv⟩
    · refine Or.inl ⟨rfl, ?_, φ.toEquiv.injective.ne hv.2⟩
      change φ v.1 ∈ ray B (φ ol.origin.1) (φ ol.unitPt.1)
      rw [← φ.ray_image hF]; exact ⟨v.1, hv.1, rfl⟩
    · exact Or.inr (Or.inl ⟨(φ.preserves_between hF u.1 ol.origin.1 ol.unitPt.1).mp hu, rfl⟩)
    · refine Or.inr (Or.inr (Or.inl
        ⟨(φ.preserves_between hF u.1 ol.origin.1 ol.unitPt.1).mp hu, ?_,
         φ.toEquiv.injective.ne hv.2⟩))
      change φ v.1 ∈ ray B (φ ol.origin.1) (φ ol.unitPt.1)
      rw [← φ.ray_image hF]; exact ⟨v.1, hv.1, rfl⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_,
        (φ.preserves_between hF ol.origin.1 u.1 v.1).mp huv⟩)))
      · refine ⟨?_, φ.toEquiv.injective.ne hu.2⟩
        change φ u.1 ∈ ray B (φ ol.origin.1) (φ ol.unitPt.1)
        rw [← φ.ray_image hF]; exact ⟨u.1, hu.1, rfl⟩
      · refine ⟨?_, φ.toEquiv.injective.ne hv.2⟩
        change φ v.1 ∈ ray B (φ ol.origin.1) (φ ol.unitPt.1)
        rw [← φ.ray_image hF]; exact ⟨v.1, hv.1, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨(φ.preserves_between hF u.1 ol.origin.1 ol.unitPt.1).mp hu,
         (φ.preserves_between hF v.1 ol.origin.1 ol.unitPt.1).mp hv,
         (φ.preserves_between hF u.1 v.1 ol.origin.1).mp huv⟩)))
  exact congrFun (eq_orderedLineEquiv_of_cong_strictMono hL hB hC rfl hfc hfmono) x

/-- Image of a system of axes under a rigid motion (`Eucl.tex` Section 8). -/
def mapAxisSystem (hF : EuclidFoundation L B cong) (φ : RigidMotion cong)
    (ax : AxisSystem L B cong) : AxisSystem L B cong where
  xAxis := φ.mapOrderedLine hF ax.xAxis
  yAxis := φ.mapOrderedLine hF ax.yAxis
  perp := (φ.preserves_arePerpLines hF ax.xAxis.l ax.yAxis.l).mp ax.perp
  origin_eq := congrArg φ ax.origin_eq

/-- A rigid motion preserves perpendicular feet. -/
theorem preserves_perpFoot (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (φ : RigidMotion cong)
    {l : Set P} (hl : l ∈ L) (p : P) :
    perpFoot hF hDrop (φ.image_line_mem hF hl) (φ p) =
      ⟨φ (perpFoot hF hDrop hl p).1, ⟨(perpFoot hF hDrop hl p).1,
        (perpFoot hF hDrop hl p).2, rfl⟩⟩ := by
  apply perpFoot_eq_of_perp
  by_cases hpl : p ∈ l
  · left; exact congrArg φ (congrArg Subtype.val (perpFoot_of_mem hF hDrop hl hpl)).symm
  · right
    rintro _ ⟨x, hxl, rfl⟩ hxne
    exact (φ.preserves_isRightAngle hF p (perpFoot hF hDrop hl p).1 x).mp
      (perpFoot_spec_of_notMem hF hDrop hl hpl x hxl (fun h ↦ hxne (congrArg φ h)))

end RigidMotion

/-- Predicate asserting that `f : P → P` maps the system of axes `ax` to `ax'` via the canonical
coordinate-preserving bijections `orderedLineEquiv` (`Eucl.tex` Section 8, lines 595--601). -/
@[expose] def IsAxisSystemMap (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (ax ax' : AxisSystem L B cong) (f : P → P) : Prop :=
  (∀ x : ax.xAxis.l, f x.1 = (orderedLineEquiv hL hB hC ax.xAxis ax'.xAxis x).1) ∧
    (∀ y : ax.yAxis.l, f y.1 = (orderedLineEquiv hL hB hC ax.yAxis ax'.yAxis y).1)

lemma RigidMotion.isAxisSystemMap_mapAxisSystem (hF : EuclidFoundation L B cong)
    (φ : RigidMotion cong) (ax : AxisSystem L B cong) :
    IsAxisSystemMap hF.incidence hF.betweenness hF.congruence ax (φ.mapAxisSystem hF ax) φ :=
  ⟨fun x ↦ congrArg Subtype.val (φ.mapOrderedLine_apply_eq_orderedLineEquiv hF ax.xAxis x),
   fun y ↦ congrArg Subtype.val (φ.mapOrderedLine_apply_eq_orderedLineEquiv hF ax.yAxis y)⟩

end RigidMotionsAndPreservation

section PolarExtensionAndTheorem5

variable {P : Type*} {L : Set (Set P)} {B : P → P → P → Prop} {cong : P → P → P → P → Prop}

local notation "lTh" => lineThrough L
local notation "lLeft" => mem_lineThrough_left L
local notation "lRight" => mem_lineThrough_right L
local notation "lComm" => lineThrough_comm L
local notation "lMem" => lineThrough_mem
local notation "exRay" => SegmentCongruenceAxioms.existsUnique_ray

private lemma raySub' (hB : BetweennessAxioms L B) (hL : IsIncidenceGeometry L) (o a : P)
    (hoa : o ≠ a) : ray B o a ⊆ lTh o a := hB.ray_subset_lineThrough hL o a hoa

private lemma rayEq' (hB : BetweennessAxioms L B) (hL : IsIncidenceGeometry L) {o a b : P}
    (hoa : o ≠ a) (hb : b ∈ ray B o a \ {o}) : ray B o b = ray B o a :=
  hB.ray_eq_of_mem hL hoa hb

private lemma target_mem_openRay' (B : P → P → P → Prop) {o a : P} (hoa : o ≠ a) :
    a ∈ ray B o a \ {o} := ⟨target_mem_ray B o a, hoa.symm⟩

private lemma not_mem_lineThrough' (hL : IsIncidenceGeometry L) {a b c : P}
    (hnc : ¬ AreCollinear L a b c) : c ∉ lTh a b :=
  fun hc ↦ hnc ((areCollinear_iff_mem_lineThrough hL (ne₁₂_of_not_areCollinear hL hnc) c).mpr hc)

private lemma sameSide_openRay_left' (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hPS : HasPlaneSeparation L B) {o e x s : P} (hoe : o ≠ e) (hss : SameSide L B (lTh o e) x s)
    {y : P} (hy : y ∈ ray B o x \ {o}) : SameSide L B (lTh o e) y s :=
  ((SameSide.of_mem_openRay hL hB (lMem hL hoe) (lLeft o e) hss.2.1 hy).symm hB).trans hB hPS hss

private lemma lineThrough_eq_of_between' (hL : IsIncidenceGeometry L)
    (hB : BetweennessAxioms L B) {a b c : P} (h : B a b c) :
    lTh a b = lTh a c ∧ lTh b c = lTh a c := by
  have hac := hB.ne₁₃ h
  have hb := (areCollinear_iff_mem_lineThrough hL hac b).mp (hB.areCollinear h).perm₂₃
  exact ⟨(eq_lineThrough_of_mem hL (hB.ne₁₂ h) (lMem hL hac) (lLeft a c) hb).symm,
    (eq_lineThrough_of_mem hL (hB.ne₂₃ h) (lMem hL hac) hb (lRight a c)).symm⟩

/-- Trichotomy of two rays lying on the same side of a base line `lTh o e`. -/
lemma sameSide_trichotomy (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hPS : HasPlaneSeparation L B) {o e x y : P} (hoe : o ≠ e)
    (hx_oe : x ∉ lTh o e) (hy_oe : y ∉ lTh o e) (hss_xy : SameSide L B (lTh o e) x y) :
    x ∈ angleInterior L B e o y ∨ ray B o x = ray B o y ∨ y ∈ angleInterior L B e o x := by
  have hoy : o ≠ y := fun h ↦ hy_oe (h ▸ lLeft o e)
  have hox : o ≠ x := fun h ↦ hx_oe (h ▸ lLeft o e)
  have hl_oy := lMem hL hoy
  have he_oy : e ∉ lTh o y := fun he_oy ↦ hy_oe
    ((eq_lineThrough_of_mem hL hoe (lMem hL hoy) (lLeft o y) he_oy).symm ▸ lRight o y)
  by_cases hx_oy : x ∈ lTh o y
  · right; left
    rcases lineThrough_trichotomy hL hB hoy hx_oy with hxo | hx_r | hxo_y
    · exact absurd hxo hox.symm
    · exact rayEq' hB hL hoy hx_r
    · exact absurd ⟨o, lLeft o e, hxo_y⟩ hss_xy.2.2.2
  · by_cases hss_oy_xe : SameSide L B (lTh o y) x e
    · exact Or.inl ⟨hss_xy, hss_oy_xe⟩
    · right; right
      obtain ⟨_, _, _, z, hz_oy, hxze⟩ :=
        (oppositeSide_iff_not_sameSide hl_oy hx_oy he_oy).mpr hss_oy_xe
      have hzo : z ≠ o :=
        fun h ↦ hx_oe ((areCollinear_iff_mem_lineThrough hL hoe x).mp
          (h ▸ (hB.areCollinear hxze).perm₁₂).perm₂₃)
      have hz_r : z ∈ ray B o y \ {o} := by
        refine ⟨?_, hzo⟩
        rcases lineThrough_trichotomy hL hB hoy hz_oy with hzo' | hz_r | hzoy
        · exact absurd hzo' hzo
        · exact hz_r.1
        · exfalso
          have hss_oe_xz : SameSide L B (lTh o e) x z := by
            refine ⟨lMem hL hoe, hx_oe, ?_, fun ⟨w, hw_oe, hxwz⟩ ↦ ?_⟩
            · intro hz_oe
              exact hy_oe (((eq_lineThrough_of_mem hL hzo.symm (lMem hL hoy)
                (lLeft o y) hz_oy).trans
                (eq_lineThrough_of_mem hL hzo.symm (lMem hL hoe)
                  (lLeft o e) hz_oe).symm) ▸ lRight o y)
            · have hxwe := hB.trans_outer_left hxwz hxze
              have hline_we : lTh w e = lTh o e :=
                (eq_lineThrough_of_mem hL (hB.ne₂₃ hxwe) (lMem hL hoe) hw_oe (lRight o e)).symm
              exact hx_oe (hline_we ▸ (lineThrough_eq_of_between' hL hB hxwe).2 ▸
                (lineThrough_eq_of_between' hL hB hxwe).1 ▸ lLeft x e)
          exact hss_xy.2.2.2 (hss_oe_xz.trans_oppositeSide hB hPS
            ⟨lMem hL hoe, hss_oe_xz.2.2.1, hy_oe, o, lLeft o e, hzoy⟩).2.2.2
      have hnc_eox : IsProperAngle L e o x :=
        fun hcol ↦ hx_oe ((areCollinear_iff_mem_lineThrough hL hoe x).mp hcol.perm₁₂)
      have hz_int := mem_angleInterior_of_between hL hB
        (fun hcol ↦ hnc_eox hcol.perm₁₃) hxze
      rw [angleInterior_comm] at hz_int
      exact ⟨sameSide_openRay_left' hL hB hPS hoe hz_int.1
          ⟨(rayEq' hB hL hoy hz_r) ▸ target_mem_ray B o y, hoy.symm⟩,
        sameSide_openRay_left' hL hB hPS (ne₂₃_of_not_areCollinear hL hnc_eox) hz_int.2
          ⟨(rayEq' hB hL hoy hz_r) ▸ target_mem_ray B o y, hoy.symm⟩⟩

private lemma angleLt_lt_supplement (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) {A C D S : AngleClass hF hDrop}
    (hsum : IsAngleSum hF hDrop A C D) (hsup : IsSupplement hF hDrop C S) :
    AngleLt hF hDrop A S := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep
  obtain ⟨a, o, c, x, hac, hx_int, rfl, hC_eq, rfl⟩ := hsum
  have hxoc := (properAngle_of_mem_angleInterior hL hac hx_int).2
  have haox := (properAngle_of_mem_angleInterior hL hac hx_int).1
  have hoc : o ≠ c := ne₂₃_of_not_areCollinear hL hac
  have hox : o ≠ x := ne₂₃_of_not_areCollinear hL haox
  obtain ⟨c', hc'oc⟩ := exists_between_left hB hoc
  obtain ⟨hl_c'o, hl_oc⟩ := lineThrough_eq_of_between' hL hB hc'oc
  have hx_oc : x ∉ lTh o c := hx_int.2.2.1
  have hxoc' : IsProperAngle L x o c' := fun hcol ↦
    hx_oc (hl_oc ▸ hl_c'o.symm ▸
      (areCollinear_iff_mem_lineThrough hL (hB.ne₁₂ hc'oc) x).mp hcol.perm₁₃)
  have hsup' : IsSupplement hF hDrop (AngleClass.mk' hF hDrop hxoc)
      (AngleClass.mk' hF hDrop hxoc') :=
    ⟨c, o, c', x, hB.symm hc'oc, lComm c' c ▸ hl_oc.symm ▸ hx_oc,
     fun hcol ↦ hxoc hcol.perm₁₃, hxoc',
     (AngleClass.sound hF hDrop (AngleCong.swap_sides hF hxoc)).symm, rfl⟩
  have hS_eq : AngleClass.mk' hF hDrop hxoc' = S :=
    (existsUnique_supplement hF hDrop C).unique (hC_eq ▸ hsup') hsup
  rw [← hS_eq]
  obtain ⟨z, hz_ray, hazc⟩ := crossbar_intersection hL hB hPS hac hx_int
  have hl_ox : lTh o x ∈ L := lMem hL hox
  have ha_ox : a ∉ lTh o x := fun hmem ↦ hx_int.1.2.1
    ((eq_lineThrough_of_mem hL (ne₁₂_of_not_areCollinear hL hac).symm hl_ox (lLeft o x) hmem) ▸
      lRight o x)
  have hc_ox : c ∉ lTh o x := fun hmem ↦ hx_int.2.2.1
    ((eq_lineThrough_of_mem hL hoc hl_ox (lLeft o x) hmem) ▸ lRight o x)
  have hc'_ox : c' ∉ lTh o x := fun hmem ↦ by
    have hline : lTh o c = lTh o x :=
      hl_oc.trans (hl_c'o.symm.trans ((lComm o c').symm.trans
        (eq_lineThrough_of_mem hL (hB.ne₁₂ hc'oc).symm hl_ox (lLeft o x) hmem).symm))
    exact hc_ox (hline ▸ lRight o c)
  have hopp_ac : OppositeSide L B (lTh o x) a c :=
    ⟨hl_ox, ha_ox, hc_ox, z, raySub' hB hL o x hox hz_ray, hazc⟩
  have hopp_cc' : OppositeSide L B (lTh o x) c c' :=
    ⟨hl_ox, hc_ox, hc'_ox, o, lLeft o x, hB.symm hc'oc⟩
  have hl_oc'_oc : lTh o c' = lTh o c := (lComm o c').trans (hl_c'o.trans hl_oc.symm)
  have ha_int : a ∈ angleInterior L B x o c' :=
    ⟨hopp_ac.trans_oppositeSide hB hPS hopp_cc', hl_oc'_oc ▸ (hx_int.2.symm hB)⟩
  exact ⟨a, ha_int, AngleCong.swap_sides hF haox⟩

/-- Angle addition across a separating ray (`Eucl.tex` Section 8). -/
lemma angleCong_of_oppositeSide_add (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) {o e p q o' e' p' q' : P}
    (he_int : e ∈ angleInterior L B p o q)
    (hopp' : OppositeSide L B (lTh o' e') p' q')
    (hang₁ : AngleCong L B cong p' o' e' p o e)
    (hang₂ : AngleCong L B cong e' o' q' e o q) :
    AngleCong L B cong p' o' q' p o q := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep
  have hnc_poq : IsProperAngle L p o q := by
    intro hcol
    have hpq : p ≠ q := fun h ↦ he_int.1.2.2.1 (h ▸ lRight o p)
    have hline : lTh o p = lTh p q :=
      (eq_lineThrough_of_mem hL (ne₁₂_of_not_areCollinear hL hang₁.2.1).symm
        (lMem hL (p := p) (q := q) hpq)
        ((areCollinear_iff_mem_lineThrough hL hpq o).mp hcol.perm₂₃) (lLeft p q)).symm
    exact he_int.1.2.2.1 (hline ▸ lRight p q)
  have hp_poe := (properAngle_of_mem_angleInterior hL hnc_poq he_int).1
  have hp_eoq := (properAngle_of_mem_angleInterior hL hnc_poq he_int).2
  have hp_p'o'e' := hang₁.1
  have hp_e'o'q' := hang₂.1
  have ⟨_, _, _, w, hw_o'e', hp'wq'⟩ := hopp'
  have hnc_p'o'q' : IsProperAngle L p' o' q' := by
    intro hcol
    have hp'q' : p' ≠ q' := hB.ne₁₃ hp'wq'
    have ho'_p'q' : o' ∈ lTh p' q' :=
      (areCollinear_iff_mem_lineThrough hL hp'q' o').mp hcol.perm₂₃
    have hw_p'q' : w ∈ lTh p' q' :=
      (areCollinear_iff_mem_lineThrough hL hp'q' w).mp (hB.areCollinear hp'wq').perm₂₃
    have hwo' : w = o' := by
      by_contra hne
      have hline : lTh o' e' = lTh p' q' :=
        (eq_lineThrough_of_mem hL (Ne.symm hne)
          (lMem hL (p := o') (q := e') (ne₂₃_of_not_areCollinear hL hp_p'o'e'))
          (lLeft o' e') hw_o'e').trans
          (eq_lineThrough_of_mem hL (Ne.symm hne)
            (lMem hL (p := p') (q := q') hp'q') ho'_p'q' hw_p'q').symm
      exact hopp'.2.1 (hline ▸ lLeft p' q')
    subst hwo'
    have hsup' : IsSupplement hF hDrop
        (AngleClass.mk' hF hDrop hp_p'o'e') (AngleClass.mk' hF hDrop hp_e'o'q') :=
      ⟨p', w, q', e', hp'wq',
       fun hmem ↦ hopp'.2.1 ((eq_lineThrough_of_mem hL
         (ne₂₃_of_not_areCollinear hL hp_p'o'e') (lMem hL (p := p') (q := q') hp'q')
         ho'_p'q' hmem).symm ▸ lLeft p' q'),
       hp_p'o'e', hp_e'o'q', rfl, rfl⟩
    have hsup : IsSupplement hF hDrop
        (AngleClass.mk' hF hDrop hp_poe) (AngleClass.mk' hF hDrop hp_eoq) := by
      rw [← AngleClass.sound hF hDrop hang₁, ← AngleClass.sound hF hDrop hang₂]; exact hsup'
    obtain ⟨r, hpor⟩ := hB.exists_extend (ne₁₂_of_not_areCollinear hL hnc_poq)
    obtain ⟨hl_po, hl_or⟩ := lineThrough_eq_of_between' hL hB hpor
    have hl_op_pr : lTh o p = lTh p r := (lComm o p).trans hl_po
    have hl_or_op : lTh o r = lTh o p := hl_or.trans hl_op_pr.symm
    have he_pr : e ∉ lTh p r := hl_op_pr ▸ he_int.1.2.1
    have hp_eor : IsProperAngle L e o r := fun hcol ↦
      he_int.1.2.1 (hl_or_op ▸
        (areCollinear_iff_mem_lineThrough hL (hB.ne₂₃ hpor) e).mp hcol.rot)
    have hsup_r : IsSupplement hF hDrop
        (AngleClass.mk' hF hDrop hp_poe) (AngleClass.mk' hF hDrop hp_eor) :=
      ⟨p, o, r, e, hpor, he_pr, hp_poe, hp_eor, rfl, rfl⟩
    have heq_cls : AngleClass.mk' hF hDrop hp_eoq = AngleClass.mk' hF hDrop hp_eor :=
      (existsUnique_supplement hF hDrop (AngleClass.mk' hF hDrop hp_poe)).unique hsup hsup_r
    have hopp_pq : OppositeSide L B (lTh o e) p q :=
      ⟨lMem hL (ne₂₃_of_not_areCollinear hL hp_poe),
       not_mem_lineThrough' hL (fun hcol ↦ hp_poe hcol.rot.rot),
       not_mem_lineThrough' hL (fun hcol ↦ hp_eoq hcol.perm₁₂),
       Classical.choose (crossbar_intersection hL hB hPS hnc_poq he_int),
       raySub' hB hL o e (ne₂₃_of_not_areCollinear hL hp_poe)
         (Classical.choose_spec (crossbar_intersection hL hB hPS hnc_poq he_int)).1,
       (Classical.choose_spec (crossbar_intersection hL hB hPS hnc_poq he_int)).2⟩
    have hopp_pr : OppositeSide L B (lTh o e) p r :=
      ⟨lMem hL (ne₂₃_of_not_areCollinear hL hp_poe),
       hopp_pq.2.1,
       not_mem_lineThrough' hL (fun hcol ↦ hp_eor hcol.perm₁₂),
       o, lLeft o e, hpor⟩
    have hss_qr : SameSide L B (lTh o e) q r :=
      (hopp_pq.symm hB).trans_oppositeSide hB hPS hopp_pr
    have hray_qr : ray B o q = ray B o r :=
      (existsUnique_angle_ray_on_side hF hDrop hp_eor
        (ne₂₃_of_not_areCollinear hL hp_poe) hss_qr.2.2.1).2
        hss_qr
        (AngleClass.exact hF hDrop (h := hp_eoq) (h' := hp_eor) heq_cls)
        (SameSide.refl hB (lMem hL (ne₂₃_of_not_areCollinear hL hp_poe)) hss_qr.2.2.1)
        (AngleCong.refl hF hp_eor)
    have hq_op : q ∈ lTh o p :=
      hl_or_op ▸ raySub' hB hL o r (hB.ne₂₃ hpor) (hray_qr ▸ target_mem_ray B o q)
    exact he_int.1.2.2.1 hq_op
  have hw_int : w ∈ angleInterior L B p' o' q' :=
    mem_angleInterior_of_between hL hB hnc_p'o'q' hp'wq'
  have hwo' : w ≠ o' := fun h ↦ hnc_p'o'q' (h ▸ hB.areCollinear hp'wq')
  have hw_ray : w ∈ ray B o' e' \ {o'} := by
    rcases lineThrough_trichotomy hL hB (ne₂₃_of_not_areCollinear hL hp_p'o'e') hw_o'e' with
      h1 | h2 | h3
    · exact absurd h1 hwo'
    · exact h2
    · exfalso
      have hp_p'o'w := (properAngle_of_mem_angleInterior hL hnc_p'o'q' hw_int).1
      have hp_wo'q' := (properAngle_of_mem_angleInterior hL hnc_p'o'q' hw_int).2
      obtain ⟨hl_wo', hl_o'e'⟩ := lineThrough_eq_of_between' hL hB h3
      have hsup₁ : IsSupplement hF hDrop
          (AngleClass.mk' hF hDrop hp_p'o'w) (AngleClass.mk' hF hDrop hp_p'o'e') :=
        ⟨w, o', e', p', h3,
         hl_o'e' ▸ hopp'.2.1,
         fun hcol ↦ hp_p'o'w hcol.perm₁₃, hp_p'o'e',
         AngleClass.sound hF hDrop (AngleCong.swap_sides hF (fun hcol ↦ hp_p'o'w hcol.perm₁₃)),
         rfl⟩
      have hsup₂ : IsSupplement hF hDrop
          (AngleClass.mk' hF hDrop hp_e'o'q') (AngleClass.mk' hF hDrop hp_wo'q') :=
        ⟨e', o', w, q', hB.symm h3,
         lComm w e' ▸ hl_o'e'.symm ▸ hopp'.2.2.1,
         hp_e'o'q', fun hcol ↦ hp_wo'q' hcol.perm₁₃, rfl,
         AngleClass.sound hF hDrop (AngleCong.swap_sides hF (fun hcol ↦ hp_wo'q' hcol.perm₁₃))⟩
      have hsum₁ : IsAngleSum hF hDrop (AngleClass.mk' hF hDrop hp_poe)
          (AngleClass.mk' hF hDrop hp_eoq) (AngleClass.mk' hF hDrop hnc_poq) :=
        ⟨p, o, q, e, hnc_poq, he_int, rfl, rfl, rfl⟩
      have hsum₂ : IsAngleSum hF hDrop (AngleClass.mk' hF hDrop hp_wo'q')
          (AngleClass.mk' hF hDrop hp_p'o'w) (AngleClass.mk' hF hDrop hnc_p'o'q') :=
        IsAngleSum.comm hF hDrop ⟨p', o', q', w, hnc_p'o'q', hw_int, rfl, rfl, rfl⟩
      have hlt₁ : AngleLt hF hDrop (AngleClass.mk' hF hDrop hp_poe)
          (AngleClass.mk' hF hDrop hp_wo'q') :=
        angleLt_lt_supplement hF hDrop hsum₁ ((AngleClass.sound hF hDrop hang₂) ▸ hsup₂)
      have hlt₂ : AngleLt hF hDrop (AngleClass.mk' hF hDrop hp_wo'q')
          (AngleClass.mk' hF hDrop hp_poe) :=
        angleLt_lt_supplement hF hDrop hsum₂ ((AngleClass.sound hF hDrop hang₁) ▸ hsup₁)
      exact AngleLt.irrefl hF hDrop _ (AngleLt.trans hF hDrop hlt₁ hlt₂)
  have he'_int : e' ∈ angleInterior L B p' o' q' :=
    ⟨sameSide_openRay_left' hL hB hPS (ne₁₂_of_not_areCollinear hL hnc_p'o'q').symm
        hw_int.1 ⟨(rayEq' hB hL (ne₂₃_of_not_areCollinear hL hp_p'o'e') hw_ray) ▸
          target_mem_ray B o' e', (ne₂₃_of_not_areCollinear hL hp_p'o'e').symm⟩,
     sameSide_openRay_left' hL hB hPS (ne₂₃_of_not_areCollinear hL hnc_p'o'q')
        hw_int.2 ⟨(rayEq' hB hL (ne₂₃_of_not_areCollinear hL hp_p'o'e') hw_ray) ▸
          target_mem_ray B o' e', (ne₂₃_of_not_areCollinear hL hp_p'o'e').symm⟩⟩
  have hsum₁ : IsAngleSum hF hDrop (AngleClass.mk' hF hDrop hp_poe)
      (AngleClass.mk' hF hDrop hp_eoq) (AngleClass.mk' hF hDrop hnc_poq) :=
    ⟨p, o, q, e, hnc_poq, he_int, rfl, rfl, rfl⟩
  have hsum₂ : IsAngleSum hF hDrop (AngleClass.mk' hF hDrop hp_poe)
      (AngleClass.mk' hF hDrop hp_eoq) (AngleClass.mk' hF hDrop hnc_p'o'q') :=
    ⟨p', o', q', e', hnc_p'o'q', he'_int,
     AngleClass.sound hF hDrop hang₁, AngleClass.sound hF hDrop hang₂, rfl⟩
  exact AngleClass.exact hF hDrop (IsAngleSum.unique hF hDrop hsum₂ hsum₁)

/-- Polar image of a point `p ∈ angleInterior L B a o b` in the target quadrant
`angleInterior L B a' o' b'`. -/
noncomputable def quadrantImagePt (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) {a o b a' o' b' p : P}
    (hnc : IsProperAngle L a o b) (hnc' : IsProperAngle L a' o' b')
    (hp : p ∈ angleInterior L B a o b) : P :=
  let hL := hF.incidence; let hC := hF.congruence
  let haop := (properAngle_of_mem_angleInterior hL hnc hp).1
  let hoa' : o' ≠ a' := (ne₁₂_of_not_areCollinear hL hnc').symm
  let hb'_oa' : b' ∉ lTh o' a' :=
    fun hb' ↦ hnc' ((areCollinear_iff_mem_lineThrough hL hoa' b').mpr hb').perm₁₂
  let exAng := (existsUnique_angle_ray_on_side hF hDrop haop hoa' hb'_oa').1
  let hor' : o' ≠ exAng.choose := ne₂₃_of_not_areCollinear hL exAng.choose_spec.2.1
  let hop : o ≠ p := ne₂₃_of_not_areCollinear hL haop
  (exRay hC hor' hop).choose

/-- Polar specification of `quadrantImagePt`: it lies in the target quadrant interior, preserves
radial distance from the origin, and preserves both bounding angles. -/
lemma quadrantImagePt_spec (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) {a o b a' o' b' p : P}
    (hrt : IsRightAngle L B cong a o b) (hrt' : IsRightAngle L B cong a' o' b')
    (hp : p ∈ angleInterior L B a o b) :
    let p' := quadrantImagePt hF hDrop hrt.not_areCollinear hrt'.not_areCollinear hp
    p' ∈ angleInterior L B a' o' b' ∧ cong o' p' o p ∧
      AngleCong L B cong a' o' p' a o p ∧ AngleCong L B cong p' o' b' p o b := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep; let hC := hF.congruence
  let hnc := hrt.not_areCollinear; let hnc' := hrt'.not_areCollinear
  have haop := (properAngle_of_mem_angleInterior hL hnc hp).1
  have hpob := (properAngle_of_mem_angleInterior hL hnc hp).2
  have hoa' : o' ≠ a' := (ne₁₂_of_not_areCollinear hL hnc').symm
  have hb'_oa' : b' ∉ lTh o' a' := not_mem_lineThrough' hL (fun h ↦ hnc' h.perm₁₂)
  let exAng := (existsUnique_angle_ray_on_side hF hDrop haop hoa' hb'_oa').1
  let r' := exAng.choose
  have hss_r' : SameSide L B (lTh o' a') r' b' := exAng.choose_spec.1
  have hang_r' : AngleCong L B cong a' o' r' a o p := exAng.choose_spec.2
  have hor' : o' ≠ r' := ne₂₃_of_not_areCollinear hL hang_r'.1
  have hop : o ≠ p := ne₂₃_of_not_areCollinear hL haop
  let p' := quadrantImagePt hF hDrop hnc hnc' hp
  have hp'_ray : p' ∈ ray B o' r' \ {o'} := (exRay hC hor' hop).choose_spec.1.1
  have ho'p' : cong o' p' o p := (exRay hC hor' hop).choose_spec.1.2
  have hray_eq : ray B o' p' = ray B o' r' := rayEq' hB hL hor' hp'_ray
  have hss_p' : SameSide L B (lTh o' a') p' b' :=
    sameSide_openRay_left' hL hB hPS hoa' hss_r' hp'_ray
  have hp'_oa' : p' ∉ lTh o' a' := hss_p'.2.1
  have hnc_a'o'p' : IsProperAngle L a' o' p' :=
    fun hcol ↦ hp'_oa' ((areCollinear_iff_mem_lineThrough hL hoa' p').mp hcol.perm₁₂)
  have hang_a : AngleCong L B cong a' o' p' a o p :=
    hang_r'.of_ray_eq hnc_a'o'p' haop rfl hray_eq rfl rfl
  have hp'_int : p' ∈ angleInterior L B a' o' b' := by
    rcases sameSide_trichotomy hL hB hPS hoa' hp'_oa' hb'_oa' hss_p' with h1 | h2 | h3
    · exact h1
    · exfalso
      have hang_eq : AngleCong L B cong a' o' b' a o p :=
        hang_a.of_ray_eq hnc' haop rfl h2.symm rfl rfl
      have hsum : IsAngleSum hF hDrop (AngleClass.mk' hF hDrop haop)
          (AngleClass.mk' hF hDrop hpob) (AngleClass.mk' hF hDrop hnc) :=
        ⟨a, o, b, p, hnc, hp, rfl, rfl, rfl⟩
      have hcls : AngleClass.mk' hF hDrop haop = AngleClass.mk' hF hDrop hnc :=
        (AngleClass.sound hF hDrop (h := hnc') (h' := haop) hang_eq).symm.trans
          (AngleClass.sound hF hDrop (h := hnc') (h' := hnc) (rightAngle_angleCong hF hrt' hrt))
      exact AngleLt.irrefl hF hDrop _ (hcls ▸ hsum.lt_left hF hDrop)
    · exfalso
      have hlt : AngleLt hF hDrop (AngleClass.mk' hF hDrop hnc')
          (AngleClass.mk' hF hDrop hnc_a'o'p') :=
        ⟨b', h3, AngleCong.refl hF hnc'⟩
      have hsum : IsAngleSum hF hDrop (AngleClass.mk' hF hDrop haop)
          (AngleClass.mk' hF hDrop hpob) (AngleClass.mk' hF hDrop hnc) :=
        ⟨a, o, b, p, hnc, hp, rfl, rfl, rfl⟩
      have hc1 := AngleClass.sound hF hDrop (h := hnc') (h' := hnc)
        (rightAngle_angleCong hF hrt' hrt)
      have hc2 := AngleClass.sound hF hDrop (h := hnc_a'o'p') (h' := haop) hang_a
      rw [hc1, hc2] at hlt
      exact AngleLt.irrefl hF hDrop _ (AngleLt.trans hF hDrop hlt (hsum.lt_left hF hDrop))
  have hp'_b : AngleCong L B cong p' o' b' p o b := by
    have hp'o'b' := (properAngle_of_mem_angleInterior hL hnc' hp'_int).2
    have hsum₁ : IsAngleSum hF hDrop (AngleClass.mk' hF hDrop haop)
        (AngleClass.mk' hF hDrop hpob) (AngleClass.mk' hF hDrop hnc) :=
      ⟨a, o, b, p, hnc, hp, rfl, rfl, rfl⟩
    have hsum₂ : IsAngleSum hF hDrop (AngleClass.mk' hF hDrop haop)
        (AngleClass.mk' hF hDrop hp'o'b') (AngleClass.mk' hF hDrop hnc) :=
      ⟨a', o', b', p', hnc', hp'_int, AngleClass.sound hF hDrop hang_a, rfl,
       AngleClass.sound hF hDrop (rightAngle_angleCong hF hrt' hrt)⟩
    exact AngleClass.exact hF hDrop
      ((existsUnique_angle_sub hF hDrop (hsum₁.lt_left hF hDrop)).unique hsum₂ hsum₁)
  exact ⟨hp'_int, ho'p', hang_a, hp'_b⟩

/-- Uniqueness of `quadrantImagePt`: any point in the target quadrant interior having the same
radial distance and bounding angle is equal to `quadrantImagePt`. -/
lemma quadrantImagePt_unique (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) {a o b a' o' b' p q' : P}
    (hnc : IsProperAngle L a o b) (hnc' : IsProperAngle L a' o' b')
    (hp : p ∈ angleInterior L B a o b) (hq' : q' ∈ angleInterior L B a' o' b')
    (ho'q' : cong o' q' o p) (hang_q' : AngleCong L B cong a' o' q' a o p) :
    q' = quadrantImagePt hF hDrop hnc hnc' hp := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  have haop := (properAngle_of_mem_angleInterior hL hnc hp).1
  have hoa' : o' ≠ a' := (ne₁₂_of_not_areCollinear hL hnc').symm
  have hb'_oa' : b' ∉ lTh o' a' := not_mem_lineThrough' hL (fun h ↦ hnc' h.perm₁₂)
  let exAng := (existsUnique_angle_ray_on_side hF hDrop haop hoa' hb'_oa').1
  let r' := exAng.choose
  have hor' : o' ≠ r' := ne₂₃_of_not_areCollinear hL exAng.choose_spec.2.1
  have hop : o ≠ p := ne₂₃_of_not_areCollinear hL haop
  have hray : ray B o' q' = ray B o' r' :=
    (existsUnique_angle_ray_on_side hF hDrop haop hoa' hb'_oa').2
      hq'.1 hang_q' exAng.choose_spec.1 exAng.choose_spec.2
  have ho'q'_ne : o' ≠ q' := ne₂₃_of_not_areCollinear hL hang_q'.1
  have hq'_ray : q' ∈ ray B o' r' \ {o'} :=
    ⟨hray ▸ target_mem_ray B o' q', ho'q'_ne.symm⟩
  exact (exRay hC hor' hop).unique ⟨hq'_ray, ho'q'⟩ (exRay hC hor' hop).choose_spec.1

end PolarExtensionAndTheorem5

end Papers.arxiv_2501_17406
