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

public import Papers.arxiv_2501_17406.RigidMotions

/-!
# Extension of Axis-System Maps and Axis-Independence of Coordinates

This module formalizes the concluding results of Section 8 (`Coordinatization and rigid motion`,
`arXiv:2501.17406`, `Eucl.tex` lines 600--628) under standard Lean axioms:
1. Polar extension `axisExtensionEquiv` of an axis-system map between two systems of axes
   `ax` and `ax'` across the four open quadrants and the two coordinate axes.
2. **Theorem 5** (`theorem5_existsUnique_rigidMotion_of_axisSystem`): any map between systems of
   axes `(l, m)` and `(l', m')` preserving axis coordinatizations extends uniquely to a rigid
   motion of the plane.
3. **Proposition 1** (`proposition1_rectilinearCoords_range_independent`): the subset of
   `T × T` realized as `rectilinearCoords` of points of the plane is independent of the choice of
   `AxisSystem`.

## Main declarations

- `axisExtensionFun`, `axisExtensionEquiv`.
- `theorem5_existsUnique_rigidMotion_of_axisSystem`.
- `proposition1_rectilinearCoords_range_independent`.

## Source correspondence

- `Eucl.tex` (`arXiv:2501.17406`, Section 8):
  - Theorem 5 (lines 600--610): `axisExtensionEquiv`,
    `theorem5_existsUnique_rigidMotion_of_axisSystem`.
  - Proposition 1 (lines 616--622): `proposition1_rectilinearCoords_range_independent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_17406

open BirkhoffGeometry

section Theorem5AndProposition1

variable {P : Type*} {L : Set (Set P)} {B : P → P → P → Prop} {cong : P → P → P → P → Prop}

local notation "lTh" => lineThrough L
local notation "lLeft" => mem_lineThrough_left L
local notation "lRight" => mem_lineThrough_right L
local notation "lComm" => lineThrough_comm L
local notation "lMem" => lineThrough_mem

/-- Opposite ray point on an ordered line `ol`: a point `q ∈ ol.l` with
`B ol.unitPt.1 ol.origin.1 q`. -/
private noncomputable def negRayPt (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (ol : OrderedLine L B) : ol.l :=
  let h_ext := hB.exists_extend ol.origin_val_ne_unitPt_val.symm
  ⟨h_ext.choose,
   by
     have hline : lTh ol.unitPt.1 ol.origin.1 = ol.l :=
       (eq_lineThrough_of_mem hL ol.origin_val_ne_unitPt_val.symm ol.mem_lines
         ol.unitPt.2 ol.origin.2).symm
     have hmem := (areCollinear_iff_mem_lineThrough hL ol.origin_val_ne_unitPt_val.symm
       h_ext.choose).mp (hB.areCollinear h_ext.choose_spec)
     rwa [hline] at hmem⟩

private lemma negRayPt_between (hB : BetweennessAxioms L B) (ol : OrderedLine L B)
    {hL : IsIncidenceGeometry L} : B ol.unitPt.1 ol.origin.1 (negRayPt hL hB ol).1 :=
  (hB.exists_extend ol.origin_val_ne_unitPt_val.symm).choose_spec

private lemma negRayPt_ne_origin (hB : BetweennessAxioms L B) (ol : OrderedLine L B)
    {hL : IsIncidenceGeometry L} : (negRayPt hL hB ol).1 ≠ ol.origin.1 :=
  (hB.ne₂₃ (negRayPt_between hB ol (hL := hL))).symm

private lemma ray_negRayPt_eq_of_lt_origin (hL : IsIncidenceGeometry L)
    (hB : BetweennessAxioms L B) (ol : OrderedLine L B) {q : ol.l}
    (hq : lineLt ol q ol.origin) :
    ray B ol.origin.1 q.1 = ray B ol.origin.1 (negRayPt hL hB ol).1 := by
  have hneg := negRayPt_between hB ol (hL := hL)
  have hneg_lt : lineLt ol (negRayPt hL hB ol) ol.origin :=
    (lineLt_lt_origin_iff ol (negRayPt hL hB ol)).mpr (hB.symm hneg)
  refine hB.ray_eq_of_mem hL (hB.ne₂₃ hneg)
    ⟨?_, hB.ne₁₂ ((lineLt_lt_origin_iff ol q).mp hq)⟩
  rcases lineLt_trichotomy hL hB ol q (negRayPt hL hB ol) with hlt | heq | hgt
  · exact Or.inr (Or.inr (Or.inr (hB.symm ((lineLt_between_iff hL hB ol _ _ _).mpr
      (Or.inl ⟨hlt, hneg_lt⟩)))))
  · rw [heq]; exact target_mem_ray B ol.origin.1 (negRayPt hL hB ol).1
  · exact Or.inr (Or.inr (Or.inl (hB.symm ((lineLt_between_iff hL hB ol _ _ _).mpr
      (Or.inl ⟨hgt, hq⟩)))))

private lemma ray_unitPt_eq_of_origin_lt (hL : IsIncidenceGeometry L)
    (hB : BetweennessAxioms L B) (ol : OrderedLine L B) {q : ol.l} (hq : lineLt ol ol.origin q) :
    ray B ol.origin.1 q.1 = ray B ol.origin.1 ol.unitPt.1 :=
  hB.ray_eq_of_mem hL ol.origin_val_ne_unitPt_val ((lineLt_origin_lt_iff hB ol q).mp hq)

/-- Signed ray representative along an ordered line (`true` = positive ray through `ol.unitPt`,
`false` = negative ray through `negRayPt`). -/
private noncomputable def signedDirPt (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (ol : OrderedLine L B) (pos : Bool) : ol.l :=
  if pos then ol.unitPt else negRayPt hL hB ol

private lemma signedDirPt_ne_origin (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (ol : OrderedLine L B) (pos : Bool) : (signedDirPt hL hB ol pos).1 ≠ ol.origin.1 := by
  cases pos
  · exact negRayPt_ne_origin hB ol (hL := hL)
  · exact ol.origin_val_ne_unitPt_val.symm

private lemma oppositeSide_signedDirPt (hF : EuclidFoundation L B cong)
    (ax : AxisSystem L B cong) (pos₁ pos₂ : Bool) :
    OppositeSide L B ax.xAxis.l
      (signedDirPt hF.incidence hF.betweenness ax.yAxis pos₁).1
      (signedDirPt hF.incidence hF.betweenness ax.yAxis pos₂).1 ↔
      pos₁ ≠ pos₂ := by
  let hL := hF.incidence; let hB := hF.betweenness
  set y₁ := signedDirPt hL hB ax.yAxis pos₁
  set y₂ := signedDirPt hL hB ax.yAxis pos₂
  have hy₁_ne : y₁.1 ≠ ax.origin := by
    rw [AxisSystem.origin_def, ax.origin_eq]
    exact signedDirPt_ne_origin hL hB ax.yAxis pos₁
  have hy₂_ne : y₂.1 ≠ ax.origin := by
    rw [AxisSystem.origin_def, ax.origin_eq]
    exact signedDirPt_ne_origin hL hB ax.yAxis pos₂
  rw [oppositeSide_line_iff_between hL hB ax.yAxis.mem_lines ax.xAxis.mem_lines
    (ax.xAxis_ne_yAxis hF).symm ax.origin_mem_yAxis ax.origin_mem_xAxis y₁.2 hy₁_ne y₂.2 hy₂_ne]
  constructor
  · intro hbet heq; subst heq; exact hB.ne₁₃ hbet rfl
  · intro hne
    rw [AxisSystem.origin_def, ax.origin_eq]
    rcases pos₁ with _ | _ <;> rcases pos₂ with _ | _
    · exact absurd rfl hne
    · exact hB.symm (negRayPt_between hB ax.yAxis (hL := hL))
    · exact negRayPt_between hB ax.yAxis (hL := hL)
    · exact absurd rfl hne

private lemma oppositeSide_signedDirPt_x (hF : EuclidFoundation L B cong)
    (ax : AxisSystem L B cong) (pos₁ pos₂ : Bool) :
    OppositeSide L B ax.yAxis.l
      (signedDirPt hF.incidence hF.betweenness ax.xAxis pos₁).1
      (signedDirPt hF.incidence hF.betweenness ax.xAxis pos₂).1 ↔
      pos₁ ≠ pos₂ := by
  let axSwap : AxisSystem L B cong :=
    ⟨ax.yAxis, ax.xAxis, ax.perp.symm, ax.origin_eq.symm⟩
  exact oppositeSide_signedDirPt hF axSwap pos₁ pos₂

private lemma not_mem_axes_iff_quadrant (hF : EuclidFoundation L B cong)
    (ax : AxisSystem L B cong) {p : P} (hpx : p ∉ ax.xAxis.l) (hpy : p ∉ ax.yAxis.l) :
    ∃ (sx sy : Bool), p ∈ angleInterior L B
      (signedDirPt hF.incidence hF.betweenness ax.xAxis sx).1 ax.origin
      (signedDirPt hF.incidence hF.betweenness ax.yAxis sy).1 := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep
  set xPos := (signedDirPt hL hB ax.xAxis true).1
  set yPos := (signedDirPt hL hB ax.yAxis true).1
  have hxy_x : OppositeSide L B ax.xAxis.l yPos (signedDirPt hL hB ax.yAxis false).1 :=
    (oppositeSide_signedDirPt hF ax true false).mpr Bool.noConfusion
  have hxy_y : OppositeSide L B ax.yAxis.l xPos (signedDirPt hL hB ax.xAxis false).1 :=
    (oppositeSide_signedDirPt_x hF ax true false).mpr Bool.noConfusion
  have hsx : ∃ sx : Bool, SameSide L B ax.yAxis.l p (signedDirPt hL hB ax.xAxis sx).1 := by
    by_cases h : SameSide L B ax.yAxis.l p xPos
    · exact ⟨true, h⟩
    · exact ⟨false, ((oppositeSide_iff_not_sameSide ax.yAxis.mem_lines hpy
        hxy_y.2.1).mpr h).trans_oppositeSide hB hPS hxy_y⟩
  have hsy : ∃ sy : Bool, SameSide L B ax.xAxis.l p (signedDirPt hL hB ax.yAxis sy).1 := by
    by_cases h : SameSide L B ax.xAxis.l p yPos
    · exact ⟨true, h⟩
    · exact ⟨false, ((oppositeSide_iff_not_sameSide ax.xAxis.mem_lines hpx
        hxy_x.2.1).mpr h).trans_oppositeSide hB hPS hxy_x⟩
  obtain ⟨sx, hss_x⟩ := hsx
  obtain ⟨sy, hss_y⟩ := hsy
  set ux := signedDirPt hL hB ax.xAxis sx
  set uy := signedDirPt hL hB ax.yAxis sy
  have hux_ne : ux.1 ≠ ax.origin :=
    signedDirPt_ne_origin hL hB ax.xAxis sx
  have huy_ne : uy.1 ≠ ax.origin := by
    rw [AxisSystem.origin_def, ax.origin_eq]; exact signedDirPt_ne_origin hL hB ax.yAxis sy
  have hl_ox : lTh ax.origin ux.1 = ax.xAxis.l :=
    (eq_lineThrough_of_mem hL hux_ne.symm ax.xAxis.mem_lines ax.origin_mem_xAxis ux.2).symm
  have hl_oy : lTh ax.origin uy.1 = ax.yAxis.l :=
    (eq_lineThrough_of_mem hL huy_ne.symm ax.yAxis.mem_lines ax.origin_mem_yAxis uy.2).symm
  exact ⟨sx, sy, hl_ox.symm ▸ hss_y, hl_oy.symm ▸ hss_x⟩

private lemma quadrant_unique_signs (hF : EuclidFoundation L B cong) (ax : AxisSystem L B cong)
    {sx₁ sy₁ sx₂ sy₂ : Bool} {p : P}
    (h1 : p ∈ angleInterior L B
      (signedDirPt hF.incidence hF.betweenness ax.xAxis sx₁).1 ax.origin
      (signedDirPt hF.incidence hF.betweenness ax.yAxis sy₁).1)
    (h2 : p ∈ angleInterior L B
      (signedDirPt hF.incidence hF.betweenness ax.xAxis sx₂).1 ax.origin
      (signedDirPt hF.incidence hF.betweenness ax.yAxis sy₂).1) :
    sx₁ = sx₂ ∧ sy₁ = sy₂ := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep
  set ux₁ := signedDirPt hL hB ax.xAxis sx₁
  set ux₂ := signedDirPt hL hB ax.xAxis sx₂
  set uy₁ := signedDirPt hL hB ax.yAxis sy₁
  set uy₂ := signedDirPt hL hB ax.yAxis sy₂
  have hux₁_ne : ux₁.1 ≠ ax.origin := signedDirPt_ne_origin hL hB ax.xAxis sx₁
  have hux₂_ne : ux₂.1 ≠ ax.origin := signedDirPt_ne_origin hL hB ax.xAxis sx₂
  have huy₁_ne : uy₁.1 ≠ ax.origin := by
    rw [AxisSystem.origin_def, ax.origin_eq]; exact signedDirPt_ne_origin hL hB ax.yAxis sy₁
  have huy₂_ne : uy₂.1 ≠ ax.origin := by
    rw [AxisSystem.origin_def, ax.origin_eq]; exact signedDirPt_ne_origin hL hB ax.yAxis sy₂
  have hl_ox₁ : lTh ax.origin ux₁.1 = ax.xAxis.l :=
    (eq_lineThrough_of_mem hL hux₁_ne.symm ax.xAxis.mem_lines ax.origin_mem_xAxis ux₁.2).symm
  have hl_ox₂ : lTh ax.origin ux₂.1 = ax.xAxis.l :=
    (eq_lineThrough_of_mem hL hux₂_ne.symm ax.xAxis.mem_lines ax.origin_mem_xAxis ux₂.2).symm
  have hl_oy₁ : lTh ax.origin uy₁.1 = ax.yAxis.l :=
    (eq_lineThrough_of_mem hL huy₁_ne.symm ax.yAxis.mem_lines ax.origin_mem_yAxis uy₁.2).symm
  have hl_oy₂ : lTh ax.origin uy₂.1 = ax.yAxis.l :=
    (eq_lineThrough_of_mem hL huy₂_ne.symm ax.yAxis.mem_lines ax.origin_mem_yAxis uy₂.2).symm
  have hss_x : SameSide L B ax.yAxis.l ux₁.1 ux₂.1 :=
    ((hl_oy₁ ▸ h1.2).symm hB).trans hB hPS (hl_oy₂ ▸ h2.2)
  have hss_y : SameSide L B ax.xAxis.l uy₁.1 uy₂.1 :=
    ((hl_ox₁ ▸ h1.1).symm hB).trans hB hPS (hl_ox₂ ▸ h2.1)
  refine ⟨?_, ?_⟩
  · by_contra hne
    exact ((oppositeSide_iff_not_sameSide ax.yAxis.mem_lines hss_x.2.1 hss_x.2.2.1).mp
      ((oppositeSide_signedDirPt_x hF ax sx₁ sx₂).mpr hne)) hss_x
  · by_contra hne
    exact ((oppositeSide_iff_not_sameSide ax.xAxis.mem_lines hss_y.2.1 hss_y.2.2.1).mp
      ((oppositeSide_signedDirPt hF ax sy₁ sy₂).mpr hne)) hss_y

private lemma quadrant_rightAngle (hF : EuclidFoundation L B cong) (ax : AxisSystem L B cong)
    (sx sy : Bool) :
    IsRightAngle L B cong
      (signedDirPt hF.incidence hF.betweenness ax.xAxis sx).1
      ax.origin
      (signedDirPt hF.incidence hF.betweenness ax.yAxis sy).1 := by
  let hL := hF.incidence; let hB := hF.betweenness
  refine ax.perp_rightAngle hF (signedDirPt hL hB ax.xAxis sx).2 ?_
    (signedDirPt hL hB ax.yAxis sy).2 ?_
  · exact signedDirPt_ne_origin hL hB ax.xAxis sx
  · rw [AxisSystem.origin_def, ax.origin_eq]; exact signedDirPt_ne_origin hL hB ax.yAxis sy

private lemma not_mem_axes_of_mem_quadrant (hF : EuclidFoundation L B cong)
    (ax : AxisSystem L B cong) {sx sy : Bool} {p : P}
    (hp : p ∈ angleInterior L B
      (signedDirPt hF.incidence hF.betweenness ax.xAxis sx).1 ax.origin
      (signedDirPt hF.incidence hF.betweenness ax.yAxis sy).1) :
    p ∉ ax.xAxis.l ∧ p ∉ ax.yAxis.l := by
  let hL := hF.incidence; let hB := hF.betweenness
  set ux := signedDirPt hL hB ax.xAxis sx
  set uy := signedDirPt hL hB ax.yAxis sy
  have hux_ne : ux.1 ≠ ax.origin := signedDirPt_ne_origin hL hB ax.xAxis sx
  have huy_ne : uy.1 ≠ ax.origin := by
    rw [AxisSystem.origin_def, ax.origin_eq]; exact signedDirPt_ne_origin hL hB ax.yAxis sy
  have hl_ox : lTh ax.origin ux.1 = ax.xAxis.l :=
    (eq_lineThrough_of_mem hL hux_ne.symm ax.xAxis.mem_lines ax.origin_mem_xAxis ux.2).symm
  have hl_oy : lTh ax.origin uy.1 = ax.yAxis.l :=
    (eq_lineThrough_of_mem hL huy_ne.symm ax.yAxis.mem_lines ax.origin_mem_yAxis uy.2).symm
  exact ⟨hl_ox ▸ hp.1.2.1, hl_oy ▸ hp.2.2.1⟩

/-- Canonical extension of an axis-system map `ax → ax'` to all points `p : P` of the plane via
polar coordinates in each open quadrant (`Eucl.tex` Section 8, lines 603--606). -/
noncomputable def axisExtensionFun (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong) (p : P) : P :=
  @dite _ (p ∈ ax.xAxis.l) (Classical.propDecidable _)
    (fun hpx ↦
      (orderedLineEquiv hF.incidence hF.betweenness hF.congruence ax.xAxis ax'.xAxis ⟨p, hpx⟩).1)
    (fun hpx ↦ @dite _ (p ∈ ax.yAxis.l) (Classical.propDecidable _)
      (fun hpy ↦
        (orderedLineEquiv hF.incidence hF.betweenness hF.congruence ax.yAxis ax'.yAxis ⟨p, hpy⟩).1)
      (fun hpy ↦
        let q := not_mem_axes_iff_quadrant hF ax hpx hpy
        quadrantImagePt hF hDrop
          (quadrant_rightAngle hF ax q.choose q.choose_spec.choose).not_areCollinear
          (quadrant_rightAngle hF ax' q.choose q.choose_spec.choose).not_areCollinear
          q.choose_spec.choose_spec))

private lemma axisExtensionFun_of_mem_xAxis (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong) {p : P}
    (hpx : p ∈ ax.xAxis.l) :
    axisExtensionFun hF hDrop ax ax' p =
      (orderedLineEquiv hF.incidence hF.betweenness hF.congruence
        ax.xAxis ax'.xAxis ⟨p, hpx⟩).1 := by
  classical
  exact dite_eq_left hpx

private lemma axisExtensionFun_of_mem_yAxis (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong) {p : P}
    (hpy : p ∈ ax.yAxis.l) :
    axisExtensionFun hF hDrop ax ax' p =
      (orderedLineEquiv hF.incidence hF.betweenness hF.congruence
        ax.yAxis ax'.yAxis ⟨p, hpy⟩).1 := by
  classical
  by_cases hpx : p ∈ ax.xAxis.l
  · have hpo : p = ax.origin := Set.mem_singleton_iff.mp ((ax.inter_eq_singleton hF) ▸ ⟨hpx, hpy⟩)
    rw [axisExtensionFun_of_mem_xAxis hF hDrop ax ax' hpx]
    have hx : (⟨p, hpx⟩ : ax.xAxis.l) = ax.xAxis.origin := Subtype.ext hpo
    have hy : (⟨p, hpy⟩ : ax.yAxis.l) = ax.yAxis.origin := Subtype.ext (hpo.trans ax.origin_eq)
    rw [hx, hy, orderedLineEquiv_origin, orderedLineEquiv_origin, ← ax'.origin_eq]
  · simp only [axisExtensionFun, dite_eq_right hpx, dite_eq_left hpy]

private lemma axisExtensionFun_origin (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong) :
    axisExtensionFun hF hDrop ax ax' ax.origin = ax'.origin := by
  rw [axisExtensionFun_of_mem_xAxis hF hDrop ax ax' ax.origin_mem_xAxis]
  exact congrArg Subtype.val (orderedLineEquiv_origin hF.incidence hF.betweenness hF.congruence
    ax.xAxis ax'.xAxis)

private lemma axisExtensionFun_quadrant (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong)
    {sx sy : Bool} {p : P}
    (hp : p ∈ angleInterior L B
      (signedDirPt hF.incidence hF.betweenness ax.xAxis sx).1 ax.origin
      (signedDirPt hF.incidence hF.betweenness ax.yAxis sy).1) :
    let ux := signedDirPt hF.incidence hF.betweenness ax.xAxis sx
    let uy := signedDirPt hF.incidence hF.betweenness ax.yAxis sy
    let ux' := signedDirPt hF.incidence hF.betweenness ax'.xAxis sx
    let uy' := signedDirPt hF.incidence hF.betweenness ax'.yAxis sy
    let p' := axisExtensionFun hF hDrop ax ax' p
    p' ∈ angleInterior L B ux'.1 ax'.origin uy'.1 ∧
      cong ax'.origin p' ax.origin p ∧
      AngleCong L B cong ux'.1 ax'.origin p' ux.1 ax.origin p ∧
      AngleCong L B cong p' ax'.origin uy'.1 p ax.origin uy.1 := by
  classical
  obtain ⟨hpx, hpy⟩ := not_mem_axes_of_mem_quadrant hF ax hp
  let q := not_mem_axes_iff_quadrant hF ax hpx hpy
  obtain ⟨hsx, hsy⟩ := quadrant_unique_signs hF ax q.choose_spec.choose_spec hp
  have hval : axisExtensionFun hF hDrop ax ax' p =
      quadrantImagePt hF hDrop
        (quadrant_rightAngle hF ax sx sy).not_areCollinear
        (quadrant_rightAngle hF ax' sx sy).not_areCollinear hp := by
    have hdef : axisExtensionFun hF hDrop ax ax' p =
        quadrantImagePt hF hDrop
          (quadrant_rightAngle hF ax q.choose q.choose_spec.choose).not_areCollinear
          (quadrant_rightAngle hF ax' q.choose q.choose_spec.choose).not_areCollinear
          q.choose_spec.choose_spec := by
      simp only [axisExtensionFun, dite_eq_right hpx, dite_eq_right hpy]
    rw [hdef]
    subst hsx hsy
    rfl
  rw [hval]
  exact quadrantImagePt_spec hF hDrop
    (quadrant_rightAngle hF ax sx sy) (quadrant_rightAngle hF ax' sx sy) hp

private lemma axisExtensionFun_comp_symm (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong) (p : P) :
    axisExtensionFun hF hDrop ax' ax (axisExtensionFun hF hDrop ax ax' p) = p := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  by_cases hpx : p ∈ ax.xAxis.l
  · have hmem : axisExtensionFun hF hDrop ax ax' p ∈ ax'.xAxis.l := by
      rw [axisExtensionFun_of_mem_xAxis hF hDrop ax ax' hpx]
      exact (orderedLineEquiv hL hB hC ax.xAxis ax'.xAxis ⟨p, hpx⟩).2
    rw [axisExtensionFun_of_mem_xAxis hF hDrop ax' ax hmem]
    have hsub : (⟨axisExtensionFun hF hDrop ax ax' p, hmem⟩ : ax'.xAxis.l) =
        orderedLineEquiv hL hB hC ax.xAxis ax'.xAxis ⟨p, hpx⟩ :=
      Subtype.ext (axisExtensionFun_of_mem_xAxis hF hDrop ax ax' hpx)
    rw [hsub, ← orderedLineEquiv_symm hL hB hC ax.xAxis ax'.xAxis, Equiv.symm_apply_apply]
  · by_cases hpy : p ∈ ax.yAxis.l
    · have hmem : axisExtensionFun hF hDrop ax ax' p ∈ ax'.yAxis.l := by
        rw [axisExtensionFun_of_mem_yAxis hF hDrop ax ax' hpy]
        exact (orderedLineEquiv hL hB hC ax.yAxis ax'.yAxis ⟨p, hpy⟩).2
      rw [axisExtensionFun_of_mem_yAxis hF hDrop ax' ax hmem]
      have hsub : (⟨axisExtensionFun hF hDrop ax ax' p, hmem⟩ : ax'.yAxis.l) =
          orderedLineEquiv hL hB hC ax.yAxis ax'.yAxis ⟨p, hpy⟩ :=
        Subtype.ext (axisExtensionFun_of_mem_yAxis hF hDrop ax ax' hpy)
      rw [hsub, ← orderedLineEquiv_symm hL hB hC ax.yAxis ax'.yAxis, Equiv.symm_apply_apply]
    · obtain ⟨sx, sy, hp_q⟩ := not_mem_axes_iff_quadrant hF ax hpx hpy
      obtain ⟨hp'_q, ho'p', hang_x', _⟩ := axisExtensionFun_quadrant hF hDrop ax ax' hp_q
      obtain ⟨_, _⟩ := not_mem_axes_of_mem_quadrant hF ax' hp'_q
      obtain ⟨hp''_q, ho''p'', hang_x'', _⟩ := axisExtensionFun_quadrant hF hDrop ax' ax hp'_q
      have hq₁ : axisExtensionFun hF hDrop ax' ax (axisExtensionFun hF hDrop ax ax' p) =
          quadrantImagePt hF hDrop
            (quadrant_rightAngle hF ax' sx sy).not_areCollinear
            (quadrant_rightAngle hF ax sx sy).not_areCollinear hp'_q :=
        quadrantImagePt_unique hF hDrop
          (quadrant_rightAngle hF ax' sx sy).not_areCollinear
          (quadrant_rightAngle hF ax sx sy).not_areCollinear hp'_q hp''_q
          ho''p'' hang_x''
      have hq₂ : p = quadrantImagePt hF hDrop
            (quadrant_rightAngle hF ax' sx sy).not_areCollinear
            (quadrant_rightAngle hF ax sx sy).not_areCollinear hp'_q :=
        quadrantImagePt_unique hF hDrop
          (quadrant_rightAngle hF ax' sx sy).not_areCollinear
          (quadrant_rightAngle hF ax sx sy).not_areCollinear hp'_q hp_q
          (hC.symm ho'p') (hang_x'.symm hF)
      exact hq₁.trans hq₂.symm

/-- Canonical polar extension equivalence `P ≃ P` induced by two systems of axes `ax` and `ax'`. -/
noncomputable def axisExtensionEquiv (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong) : P ≃ P where
  toFun := axisExtensionFun hF hDrop ax ax'
  invFun := axisExtensionFun hF hDrop ax' ax
  left_inv := axisExtensionFun_comp_symm hF hDrop ax ax'
  right_inv := axisExtensionFun_comp_symm hF hDrop ax' ax

/-- Radial distance and non-origin preservation for `axisExtensionFun`. -/
private lemma axisExtensionFun_origin_cong (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong)
    {p : P} (hpo : p ≠ ax.origin) :
    let f := axisExtensionFun hF hDrop ax ax'
    f p ≠ ax'.origin ∧ cong ax'.origin (f p) ax.origin p := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  by_cases hpx : p ∈ ax.xAxis.l
  · have hmem : axisExtensionFun hF hDrop ax ax' p =
        (orderedLineEquiv hL hB hC ax.xAxis ax'.xAxis ⟨p, hpx⟩).1 :=
      axisExtensionFun_of_mem_xAxis hF hDrop ax ax' hpx
    have hcong := orderedLineEquiv_cong hL hB hC ax.xAxis ax'.xAxis ax.xAxis.origin ⟨p, hpx⟩
    rw [orderedLineEquiv_origin] at hcong
    refine ⟨?_, ?_⟩
    · intro h0
      have h0' : (orderedLineEquiv hL hB hC ax.xAxis ax'.xAxis ⟨p, hpx⟩).1 =
          ax'.xAxis.origin.1 := hmem ▸ h0
      rw [h0'] at hcong
      exact hpo ((hC.degen_iff hcong).mp rfl).symm
    · rw [hmem]; exact hcong
  · by_cases hpy : p ∈ ax.yAxis.l
    · have hmem : axisExtensionFun hF hDrop ax ax' p =
          (orderedLineEquiv hL hB hC ax.yAxis ax'.yAxis ⟨p, hpy⟩).1 :=
        axisExtensionFun_of_mem_yAxis hF hDrop ax ax' hpy
      have hcong := orderedLineEquiv_cong hL hB hC ax.yAxis ax'.yAxis ax.yAxis.origin ⟨p, hpy⟩
      rw [orderedLineEquiv_origin] at hcong
      refine ⟨?_, ?_⟩
      · intro h0
        have h0' : (orderedLineEquiv hL hB hC ax.yAxis ax'.yAxis ⟨p, hpy⟩).1 =
            ax'.yAxis.origin.1 := by rw [← hmem, h0, AxisSystem.origin_def, ax'.origin_eq]
        rw [h0'] at hcong
        exact hpo ((AxisSystem.origin_eq ax ▸ rfl : ax.origin = ax.yAxis.origin.1) ▸
          ((hC.degen_iff hcong).mp rfl).symm)
      · rw [hmem, AxisSystem.origin_def, ax'.origin_eq, AxisSystem.origin_def, ax.origin_eq]
        exact hcong
    · obtain ⟨sx, sy, hp_q⟩ := not_mem_axes_iff_quadrant hF ax hpx hpy
      obtain ⟨hp'_q, ho'p', _, _⟩ := axisExtensionFun_quadrant hF hDrop ax ax' hp_q
      obtain ⟨hp'x, _⟩ := not_mem_axes_of_mem_quadrant hF ax' hp'_q
      exact ⟨fun h ↦ hp'x (h ▸ ax'.origin_mem_xAxis), ho'p'⟩

private lemma axisExtensionFun_dir_ray (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong)
    {p : P} (hpx : p ∈ ax.xAxis.l) (hpo : p ≠ ax.origin) :
    ∃ s : Bool,
      p ∈ ray B ax.origin (signedDirPt hF.incidence hF.betweenness ax.xAxis s).1 \
        {ax.origin} ∧
      axisExtensionFun hF hDrop ax ax' p ∈
        ray B ax'.origin
          (signedDirPt hF.incidence hF.betweenness ax'.xAxis s).1 \ {ax'.origin} := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  have hf_ne := (axisExtensionFun_origin_cong hF hDrop ax ax' hpo).1
  rw [axisExtensionFun_of_mem_xAxis hF hDrop ax ax' hpx]
  have hf_ne' : (orderedLineEquiv hL hB hC ax.xAxis ax'.xAxis ⟨p, hpx⟩).1 ≠ ax'.origin := by
    rwa [← axisExtensionFun_of_mem_xAxis hF hDrop ax ax' hpx]
  set xp : ax.xAxis.l := ⟨p, hpx⟩
  set xp' := orderedLineEquiv hL hB hC ax.xAxis ax'.xAxis xp
  rcases lineLt_trichotomy hL hB ax.xAxis ax.xAxis.origin xp with hpos | heq | hneg
  · have hpos' : lineLt ax'.xAxis ax'.xAxis.origin xp' := by
      rw [← orderedLineEquiv_origin hL hB hC ax.xAxis ax'.xAxis]
      exact orderedLineEquiv_strictMono hL hB hC ax.xAxis ax'.xAxis hpos
    refine ⟨true, ⟨((lineLt_origin_lt_iff hB ax.xAxis xp).mp hpos).1, hpo⟩, ⟨?_, hf_ne'⟩⟩
    exact (ray_unitPt_eq_of_origin_lt hL hB ax'.xAxis hpos').symm ▸ target_mem_ray B _ _
  · exact absurd (congrArg Subtype.val heq).symm hpo
  · have hneg' : lineLt ax'.xAxis xp' ax'.xAxis.origin := by
      rw [← orderedLineEquiv_origin hL hB hC ax.xAxis ax'.xAxis]
      exact orderedLineEquiv_strictMono hL hB hC ax.xAxis ax'.xAxis hneg
    refine ⟨false, ⟨?_, hpo⟩, ⟨?_, hf_ne'⟩⟩
    · exact (ray_negRayPt_eq_of_lt_origin hL hB ax.xAxis hneg).symm ▸ target_mem_ray B _ _
    · exact (ray_negRayPt_eq_of_lt_origin hL hB ax'.xAxis hneg').symm ▸ target_mem_ray B _ _

private lemma axisExtensionFun_dir_ray_y (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong)
    {p : P} (hpy : p ∈ ax.yAxis.l) (hpo : p ≠ ax.origin) :
    ∃ s : Bool,
      p ∈ ray B ax.origin (signedDirPt hF.incidence hF.betweenness ax.yAxis s).1 \
        {ax.origin} ∧
      axisExtensionFun hF hDrop ax ax' p ∈
        ray B ax'.origin
          (signedDirPt hF.incidence hF.betweenness ax'.yAxis s).1 \ {ax'.origin} := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  have hf_ne := (axisExtensionFun_origin_cong hF hDrop ax ax' hpo).1
  rw [axisExtensionFun_of_mem_yAxis hF hDrop ax ax' hpy]
  have hf_ne' : (orderedLineEquiv hL hB hC ax.yAxis ax'.yAxis ⟨p, hpy⟩).1 ≠ ax'.origin := by
    rwa [← axisExtensionFun_of_mem_yAxis hF hDrop ax ax' hpy]
  set yp : ax.yAxis.l := ⟨p, hpy⟩
  set yp' := orderedLineEquiv hL hB hC ax.yAxis ax'.yAxis yp
  have hpo' : yp ≠ ax.yAxis.origin :=
    fun h ↦ hpo ((congrArg Subtype.val h).trans ax.origin_eq.symm)
  rcases lineLt_trichotomy hL hB ax.yAxis ax.yAxis.origin yp with hpos | heq | hneg
  · have hpos' : lineLt ax'.yAxis ax'.yAxis.origin yp' := by
      rw [← orderedLineEquiv_origin hL hB hC ax.yAxis ax'.yAxis]
      exact orderedLineEquiv_strictMono hL hB hC ax.yAxis ax'.yAxis hpos
    refine ⟨true, ⟨?_, hpo⟩, ⟨?_, hf_ne'⟩⟩
    · rw [AxisSystem.origin_def, ax.origin_eq]
      exact ((lineLt_origin_lt_iff hB ax.yAxis yp).mp hpos).1
    · rw [AxisSystem.origin_def, ax'.origin_eq]
      exact (ray_unitPt_eq_of_origin_lt hL hB ax'.yAxis hpos').symm ▸ target_mem_ray B _ _
  · exact absurd heq.symm hpo'
  · have hneg' : lineLt ax'.yAxis yp' ax'.yAxis.origin := by
      rw [← orderedLineEquiv_origin hL hB hC ax.yAxis ax'.yAxis]
      exact orderedLineEquiv_strictMono hL hB hC ax.yAxis ax'.yAxis hneg
    refine ⟨false, ⟨?_, hpo⟩, ⟨?_, hf_ne'⟩⟩
    · rw [AxisSystem.origin_def, ax.origin_eq]
      exact (ray_negRayPt_eq_of_lt_origin hL hB ax.yAxis hneg).symm ▸ target_mem_ray B _ _
    · rw [AxisSystem.origin_def, ax'.origin_eq]
      exact (ray_negRayPt_eq_of_lt_origin hL hB ax'.yAxis hneg').symm ▸ target_mem_ray B _ _

private lemma isProperAngle_of_ray_eq (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    {a b c a₁ c₁ : P} (hnc : IsProperAngle L a b c) (ha₁ : b ≠ a₁) (hc₁ : b ≠ c₁)
    (hra : ray B b a₁ = ray B b a) (hrc : ray B b c₁ = ray B b c) :
    IsProperAngle L a₁ b c₁ := by
  have hba := (ne₁₂_of_not_areCollinear hL hnc).symm
  have hbc := ne₂₃_of_not_areCollinear hL hnc
  have hline_a : lTh b a₁ = lTh b a :=
    (eq_lineThrough_of_mem hL ha₁ (lMem hL hba) (lLeft b a)
      (hB.ray_subset_lineThrough hL b a hba (hra ▸ target_mem_ray B b a₁))).symm
  have hline_c : lTh b c₁ = lTh b c :=
    (eq_lineThrough_of_mem hL hc₁ (lMem hL hbc) (lLeft b c)
      (hB.ray_subset_lineThrough hL b c hbc (hrc ▸ target_mem_ray B b c₁))).symm
  intro hcol
  have hc₁_ba : c₁ ∈ lTh b a :=
    hline_a ▸ (areCollinear_iff_mem_lineThrough hL ha₁ c₁).mp hcol.perm₁₂
  have hline_ac : lTh b c₁ = lTh b a :=
    (eq_lineThrough_of_mem hL hc₁ (lMem hL hba) (lLeft b a) hc₁_ba).symm
  exact hnc ((areCollinear_iff_mem_lineThrough hL hba c).mpr
    ((hline_c.symm.trans hline_ac) ▸ lRight b c)).perm₁₂

private lemma angleCong_swap (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) {a b c a' b' c' : P}
    (h : AngleCong L B cong a b c a' b' c') :
    AngleCong L B cong c b a c' b' a' :=
  ((AngleCong.swap_sides hF h.1).symm hF).trans hF hDrop
    (h.trans hF hDrop (AngleCong.swap_sides hF h.2.1))

private lemma angleCong_axis_pts (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong)
    {u v : P} (hnc : IsProperAngle L u ax.origin v)
    (hu_axis : u ∈ ax.xAxis.l ∨ u ∈ ax.yAxis.l) (hv_axis : v ∈ ax.xAxis.l ∨ v ∈ ax.yAxis.l) :
    let f := axisExtensionFun hF hDrop ax ax'
    AngleCong L B cong (f u) ax'.origin (f v) u ax.origin v := by
  let hL := hF.incidence; let hB := hF.betweenness
  set f := axisExtensionFun hF hDrop ax ax'
  have huo : u ≠ ax.origin := ne₁₂_of_not_areCollinear hL hnc
  have hvo : v ≠ ax.origin := (ne₂₃_of_not_areCollinear hL hnc).symm
  rcases hu_axis with hux | huy <;> rcases hv_axis with hvx | hvy
  · exfalso
    have hl : lTh ax.origin u = ax.xAxis.l :=
      (eq_lineThrough_of_mem hL huo.symm ax.xAxis.mem_lines ax.origin_mem_xAxis hux).symm
    have hv_ou : v ∈ lTh ax.origin u := hl.symm ▸ hvx
    exact hnc ((areCollinear_iff_mem_lineThrough hL huo.symm v).mpr hv_ou).perm₁₂
  · obtain ⟨sx, hu_r, hfu_r⟩ := axisExtensionFun_dir_ray hF hDrop ax ax' hux huo
    obtain ⟨sy, hv_r, hfv_r⟩ := axisExtensionFun_dir_ray_y hF hDrop ax ax' hvy hvo
    have hrt := quadrant_rightAngle hF ax sx sy
    have hrt' := quadrant_rightAngle hF ax' sx sy
    have hux_ne : (signedDirPt hL hB ax.xAxis sx).1 ≠ ax.origin :=
      signedDirPt_ne_origin hL hB ax.xAxis sx
    have huy_ne : (signedDirPt hL hB ax.yAxis sy).1 ≠ ax.origin := by
      rw [AxisSystem.origin_def, ax.origin_eq]; exact signedDirPt_ne_origin hL hB ax.yAxis sy
    have hux'_ne : (signedDirPt hL hB ax'.xAxis sx).1 ≠ ax'.origin :=
      signedDirPt_ne_origin hL hB ax'.xAxis sx
    have huy'_ne : (signedDirPt hL hB ax'.yAxis sy).1 ≠ ax'.origin := by
      rw [AxisSystem.origin_def, ax'.origin_eq]; exact signedDirPt_ne_origin hL hB ax'.yAxis sy
    have hrt_uv : IsRightAngle L B cong u ax.origin v :=
      hrt.of_ray_eq hL hB hu_r.2 hv_r.2
        (hB.ray_eq_of_mem hL hux_ne.symm hu_r) (hB.ray_eq_of_mem hL huy_ne.symm hv_r)
    have hrt'_f : IsRightAngle L B cong (f u) ax'.origin (f v) :=
      hrt'.of_ray_eq hL hB hfu_r.2 hfv_r.2
        (hB.ray_eq_of_mem hL hux'_ne.symm hfu_r) (hB.ray_eq_of_mem hL huy'_ne.symm hfv_r)
    exact rightAngle_angleCong hF hrt'_f hrt_uv
  · obtain ⟨sy, hu_r, hfu_r⟩ := axisExtensionFun_dir_ray_y hF hDrop ax ax' huy huo
    obtain ⟨sx, hv_r, hfv_r⟩ := axisExtensionFun_dir_ray hF hDrop ax ax' hvx hvo
    have hrt := (quadrant_rightAngle hF ax sx sy).symm
    have hrt' := (quadrant_rightAngle hF ax' sx sy).symm
    have hux_ne : (signedDirPt hL hB ax.xAxis sx).1 ≠ ax.origin :=
      signedDirPt_ne_origin hL hB ax.xAxis sx
    have huy_ne : (signedDirPt hL hB ax.yAxis sy).1 ≠ ax.origin := by
      rw [AxisSystem.origin_def, ax.origin_eq]; exact signedDirPt_ne_origin hL hB ax.yAxis sy
    have hux'_ne : (signedDirPt hL hB ax'.xAxis sx).1 ≠ ax'.origin :=
      signedDirPt_ne_origin hL hB ax'.xAxis sx
    have huy'_ne : (signedDirPt hL hB ax'.yAxis sy).1 ≠ ax'.origin := by
      rw [AxisSystem.origin_def, ax'.origin_eq]; exact signedDirPt_ne_origin hL hB ax'.yAxis sy
    have hrt_uv : IsRightAngle L B cong u ax.origin v :=
      hrt.of_ray_eq hL hB hu_r.2 hv_r.2
        (hB.ray_eq_of_mem hL huy_ne.symm hu_r) (hB.ray_eq_of_mem hL hux_ne.symm hv_r)
    have hrt'_f : IsRightAngle L B cong (f u) ax'.origin (f v) :=
      hrt'.of_ray_eq hL hB hfu_r.2 hfv_r.2
        (hB.ray_eq_of_mem hL huy'_ne.symm hfu_r) (hB.ray_eq_of_mem hL hux'_ne.symm hfv_r)
    exact rightAngle_angleCong hF hrt'_f hrt_uv
  · exfalso
    have hl : lTh ax.origin u = ax.yAxis.l :=
      (eq_lineThrough_of_mem hL huo.symm ax.yAxis.mem_lines ax.origin_mem_yAxis huy).symm
    have hv_ou : v ∈ lTh ax.origin u := hl.symm ▸ hvy
    exact hnc ((areCollinear_iff_mem_lineThrough hL huo.symm v).mpr hv_ou).perm₁₂

private lemma angleCong_supplement_eq (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) {a o b c a' o' b' c' : P}
    (haob : B a o b) (hc : c ∉ lTh a b) (ha'o'b' : B a' o' b') (hc' : c' ∉ lTh a' b')
    (hcong : AngleCong L B cong c' o' b' c o b) :
    AngleCong L B cong a' o' c' a o c := by
  let hL := hF.incidence; let hB := hF.betweenness
  have hnc_aob : IsProperAngle L a o c ∧ IsProperAngle L c o b := by
    have h1 := lineThrough_eq_of_between_sub hL hB haob
    exact ⟨fun hcol ↦ hc (h1.1 ▸ (areCollinear_iff_mem_lineThrough hL (hB.ne₁₂ haob) c).mp hcol),
      fun hcol ↦ hc (h1.2 ▸ (areCollinear_iff_mem_lineThrough hL (hB.ne₂₃ haob) c).mp
        hcol.perm₁₂.perm₂₃)⟩
  have hnc_a'o'b' : IsProperAngle L a' o' c' ∧ IsProperAngle L c' o' b' := by
    have h1 := lineThrough_eq_of_between_sub hL hB ha'o'b'
    exact ⟨fun hcol ↦
        hc' (h1.1 ▸ (areCollinear_iff_mem_lineThrough hL (hB.ne₁₂ ha'o'b') c').mp hcol),
      fun hcol ↦
        hc' (h1.2 ▸ (areCollinear_iff_mem_lineThrough hL (hB.ne₂₃ ha'o'b') c').mp
          hcol.perm₁₂.perm₂₃)⟩
  have hsup₁ : IsSupplement hF hDrop (AngleClass.mk' hF hDrop hnc_aob.2)
      (AngleClass.mk' hF hDrop (fun h ↦ hnc_aob.1 h.perm₁₃)) :=
    ⟨b, o, a, c, hB.symm haob, lineThrough_comm L a b ▸ hc,
      fun h ↦ hnc_aob.2 h.perm₁₃, fun h ↦ hnc_aob.1 h.perm₁₃,
      AngleClass.sound hF hDrop (h := fun h ↦ hnc_aob.2 h.perm₁₃) (h' := hnc_aob.2)
        (AngleCong.swap_sides hF (fun h ↦ hnc_aob.2 h.perm₁₃)), rfl⟩
  have hsup₂ : IsSupplement hF hDrop (AngleClass.mk' hF hDrop hnc_aob.2)
      (AngleClass.mk' hF hDrop (fun h ↦ hnc_a'o'b'.1 h.perm₁₃)) :=
    ⟨b', o', a', c', hB.symm ha'o'b', lineThrough_comm L a' b' ▸ hc',
      fun h ↦ hnc_a'o'b'.2 h.perm₁₃, fun h ↦ hnc_a'o'b'.1 h.perm₁₃,
      (calc
        AngleClass.mk' hF hDrop (fun h ↦ hnc_a'o'b'.2 h.perm₁₃)
          = AngleClass.mk' hF hDrop hnc_a'o'b'.2 :=
              AngleClass.sound hF hDrop
                (AngleCong.swap_sides hF (fun h ↦ hnc_a'o'b'.2 h.perm₁₃))
        _ = AngleClass.mk' hF hDrop hnc_aob.2 :=
              AngleClass.sound hF hDrop hcong),
      rfl⟩
  have hcls :=
    (existsUnique_supplement hF hDrop (AngleClass.mk' hF hDrop hnc_aob.2)).unique hsup₂ hsup₁
  exact ((AngleCong.swap_sides hF hnc_a'o'b'.1).trans hF hDrop
    (AngleClass.exact hF hDrop hcls)).trans
    hF hDrop (AngleCong.swap_sides hF (fun h ↦ hnc_aob.1 h.perm₁₃))
where
  lineThrough_eq_of_between_sub (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
      {x y z : P} (h : B x y z) : lTh x y = lTh x z ∧ lTh y z = lTh x z := by
    have hxz := hB.ne₁₃ h
    have hy := (areCollinear_iff_mem_lineThrough hL hxz y).mp (hB.areCollinear h).perm₂₃
    exact ⟨(eq_lineThrough_of_mem hL (hB.ne₁₂ h) (lMem hL hxz) (lLeft x z) hy).symm,
      (eq_lineThrough_of_mem hL (hB.ne₂₃ h) (lMem hL hxz) hy (lRight x z)).symm⟩

private lemma angleCong_axis_and_quadrant (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong)
    {u v : P} (hnc : IsProperAngle L u ax.origin v)
    (hu_axis : u ∈ ax.xAxis.l ∨ u ∈ ax.yAxis.l) (hvx : v ∉ ax.xAxis.l) (hvy : v ∉ ax.yAxis.l) :
    let f := axisExtensionFun hF hDrop ax ax'
    AngleCong L B cong (f u) ax'.origin (f v) u ax.origin v := by
  let hL := hF.incidence; let hB := hF.betweenness
  set f := axisExtensionFun hF hDrop ax ax'
  have huo : u ≠ ax.origin := ne₁₂_of_not_areCollinear hL hnc
  have hvo : v ≠ ax.origin := (ne₂₃_of_not_areCollinear hL hnc).symm
  have hfvo : f v ≠ ax'.origin := (axisExtensionFun_origin_cong hF hDrop ax ax' hvo).1
  have hfuo : f u ≠ ax'.origin := (axisExtensionFun_origin_cong hF hDrop ax ax' huo).1
  obtain ⟨sxv, syv, hv_q⟩ := not_mem_axes_iff_quadrant hF ax hvx hvy
  obtain ⟨hfv_q, _, hang_vx, hang_vy⟩ := axisExtensionFun_quadrant hF hDrop ax ax' hv_q
  set ux := signedDirPt hL hB ax.xAxis sxv
  set uy := signedDirPt hL hB ax.yAxis syv
  set ux' := signedDirPt hL hB ax'.xAxis sxv
  set uy' := signedDirPt hL hB ax'.yAxis syv
  rcases hu_axis with hux | huy
  · obtain ⟨sx, hu_r, hfu_r⟩ := axisExtensionFun_dir_ray hF hDrop ax ax' hux huo
    set ux_u := signedDirPt hL hB ax.xAxis sx
    set ux_u' := signedDirPt hL hB ax'.xAxis sx
    have huxu_ne : ux_u.1 ≠ ax.origin := signedDirPt_ne_origin hL hB ax.xAxis sx
    have huxu'_ne : ux_u'.1 ≠ ax'.origin := signedDirPt_ne_origin hL hB ax'.xAxis sx
    have hray_u := hB.ray_eq_of_mem hL huxu_ne.symm hu_r
    have hray_fu := hB.ray_eq_of_mem hL huxu'_ne.symm hfu_r
    by_cases hs : sx = sxv
    · subst hs
      have hnc' := isProperAngle_of_ray_eq hL hB hang_vx.1 hfuo.symm hfvo.symm hray_fu rfl
      exact hang_vx.of_ray_eq hnc' hnc hray_fu rfl hray_u rfl
    · have h_op : B ux_u.1 ax.origin ux.1 := by
        cases sx <;> cases sxv
        · exact absurd rfl hs
        · exact hB.symm (negRayPt_between hB ax.xAxis (hL := hL))
        · exact negRayPt_between hB ax.xAxis (hL := hL)
        · exact absurd rfl hs
      have h_op' : B ux_u'.1 ax'.origin ux'.1 := by
        cases sx <;> cases sxv
        · exact absurd rfl hs
        · exact hB.symm (negRayPt_between hB ax'.xAxis (hL := hL))
        · exact negRayPt_between hB ax'.xAxis (hL := hL)
        · exact absurd rfl hs
      have hux_v_not : v ∉ lTh ux_u.1 ux.1 := by
        have hl : lTh ux_u.1 ux.1 = ax.xAxis.l :=
          (eq_lineThrough_of_mem hL (hB.ne₁₃ h_op) ax.xAxis.mem_lines ux_u.2 ux.2).symm
        rwa [hl]
      have hfv_not : f v ∉ lTh ux_u'.1 ux'.1 := by
        have hl : lTh ux_u'.1 ux'.1 = ax'.xAxis.l :=
          (eq_lineThrough_of_mem hL (hB.ne₁₃ h_op') ax'.xAxis.mem_lines ux_u'.2 ux'.2).symm
        rw [hl]; exact (not_mem_axes_of_mem_quadrant hF ax' hfv_q).1
      have hsupp_cong : AngleCong L B cong ux_u'.1 ax'.origin (f v) ux_u.1 ax.origin v :=
        angleCong_supplement_eq hF hDrop h_op hux_v_not h_op' hfv_not
          (angleCong_swap hF hDrop hang_vx)
      have hnc' := isProperAngle_of_ray_eq hL hB hsupp_cong.1 hfuo.symm hfvo.symm hray_fu rfl
      exact hsupp_cong.of_ray_eq hnc' hnc hray_fu rfl hray_u rfl
  · obtain ⟨sy, hu_r, hfu_r⟩ := axisExtensionFun_dir_ray_y hF hDrop ax ax' huy huo
    set uy_u := signedDirPt hL hB ax.yAxis sy
    set uy_u' := signedDirPt hL hB ax'.yAxis sy
    have huyu_ne : uy_u.1 ≠ ax.origin := by
      rw [AxisSystem.origin_def, ax.origin_eq]; exact signedDirPt_ne_origin hL hB ax.yAxis sy
    have huyu'_ne : uy_u'.1 ≠ ax'.origin := by
      rw [AxisSystem.origin_def, ax'.origin_eq]; exact signedDirPt_ne_origin hL hB ax'.yAxis sy
    have hray_u := hB.ray_eq_of_mem hL huyu_ne.symm hu_r
    have hray_fu := hB.ray_eq_of_mem hL huyu'_ne.symm hfu_r
    by_cases hs : sy = syv
    · subst hs
      have hsw := angleCong_swap hF hDrop hang_vy
      have hnc' := isProperAngle_of_ray_eq hL hB hsw.1 hfuo.symm hfvo.symm hray_fu rfl
      exact hsw.of_ray_eq hnc' hnc hray_fu rfl hray_u rfl
    · have h_op : B uy_u.1 ax.origin uy.1 := by
        rw [AxisSystem.origin_def, ax.origin_eq]
        cases sy <;> cases syv
        · exact absurd rfl hs
        · exact hB.symm (negRayPt_between hB ax.yAxis (hL := hL))
        · exact negRayPt_between hB ax.yAxis (hL := hL)
        · exact absurd rfl hs
      have h_op' : B uy_u'.1 ax'.origin uy'.1 := by
        rw [AxisSystem.origin_def, ax'.origin_eq]
        cases sy <;> cases syv
        · exact absurd rfl hs
        · exact hB.symm (negRayPt_between hB ax'.yAxis (hL := hL))
        · exact negRayPt_between hB ax'.yAxis (hL := hL)
        · exact absurd rfl hs
      have huy_v_not : v ∉ lTh uy_u.1 uy.1 := by
        have hl : lTh uy_u.1 uy.1 = ax.yAxis.l :=
          (eq_lineThrough_of_mem hL (hB.ne₁₃ h_op) ax.yAxis.mem_lines uy_u.2 uy.2).symm
        rwa [hl]
      have hfv_not : f v ∉ lTh uy_u'.1 uy'.1 := by
        have hl : lTh uy_u'.1 uy'.1 = ax'.yAxis.l :=
          (eq_lineThrough_of_mem hL (hB.ne₁₃ h_op') ax'.yAxis.mem_lines uy_u'.2 uy'.2).symm
        rw [hl]; exact (not_mem_axes_of_mem_quadrant hF ax' hfv_q).2
      have hsupp_cong : AngleCong L B cong uy_u'.1 ax'.origin (f v) uy_u.1 ax.origin v :=
        angleCong_supplement_eq hF hDrop h_op huy_v_not h_op' hfv_not hang_vy
      have hnc' := isProperAngle_of_ray_eq hL hB hsupp_cong.1 hfuo.symm hfvo.symm hray_fu rfl
      exact hsupp_cong.of_ray_eq hnc' hnc hray_fu rfl hray_u rfl

private lemma oppositeSide_quadrant_cross_x (hF : EuclidFoundation L B cong)
    (ax : AxisSystem L B cong) {sx sy₁ sy₂ : Bool} {p q : P}
    (hp : p ∈ angleInterior L B
      (signedDirPt hF.incidence hF.betweenness ax.xAxis sx).1 ax.origin
      (signedDirPt hF.incidence hF.betweenness ax.yAxis sy₁).1)
    (hq : q ∈ angleInterior L B
      (signedDirPt hF.incidence hF.betweenness ax.xAxis sx).1 ax.origin
      (signedDirPt hF.incidence hF.betweenness ax.yAxis sy₂).1)
    (hne : sy₁ ≠ sy₂) :
    OppositeSide L B
      (lTh ax.origin (signedDirPt hF.incidence hF.betweenness ax.xAxis sx).1) p q := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep
  set ux := signedDirPt hL hB ax.xAxis sx
  set uy₁ := signedDirPt hL hB ax.yAxis sy₁
  set uy₂ := signedDirPt hL hB ax.yAxis sy₂
  have hux_ne : ux.1 ≠ ax.origin := signedDirPt_ne_origin hL hB ax.xAxis sx
  have hl_ox : lTh ax.origin ux.1 = ax.xAxis.l :=
    (eq_lineThrough_of_mem hL hux_ne.symm ax.xAxis.mem_lines ax.origin_mem_xAxis ux.2).symm
  have hopp_y : OppositeSide L B (lTh ax.origin ux.1) uy₁.1 uy₂.1 :=
    hl_ox.symm ▸ (oppositeSide_signedDirPt hF ax sy₁ sy₂).mpr hne
  exact (hq.1.trans_oppositeSide hB hPS ((hp.1.trans_oppositeSide hB hPS hopp_y).symm hB)).symm hB

private lemma oppositeSide_quadrant_cross_y (hF : EuclidFoundation L B cong)
    (ax : AxisSystem L B cong) {sx₁ sx₂ sy : Bool} {p q : P}
    (hp : p ∈ angleInterior L B
      (signedDirPt hF.incidence hF.betweenness ax.xAxis sx₁).1 ax.origin
      (signedDirPt hF.incidence hF.betweenness ax.yAxis sy).1)
    (hq : q ∈ angleInterior L B
      (signedDirPt hF.incidence hF.betweenness ax.xAxis sx₂).1 ax.origin
      (signedDirPt hF.incidence hF.betweenness ax.yAxis sy).1)
    (hne : sx₁ ≠ sx₂) :
    OppositeSide L B
      (lTh ax.origin (signedDirPt hF.incidence hF.betweenness ax.yAxis sy).1) p q := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep
  set uy := signedDirPt hL hB ax.yAxis sy
  set ux₁ := signedDirPt hL hB ax.xAxis sx₁
  set ux₂ := signedDirPt hL hB ax.xAxis sx₂
  have huy_ne : uy.1 ≠ ax.origin := by
    rw [AxisSystem.origin_def, ax.origin_eq]; exact signedDirPt_ne_origin hL hB ax.yAxis sy
  have hl_oy : lTh ax.origin uy.1 = ax.yAxis.l :=
    (eq_lineThrough_of_mem hL huy_ne.symm ax.yAxis.mem_lines ax.origin_mem_yAxis uy.2).symm
  have hopp_x : OppositeSide L B (lTh ax.origin uy.1) ux₁.1 ux₂.1 :=
    hl_oy.symm ▸ (oppositeSide_signedDirPt_x hF ax sx₁ sx₂).mpr hne
  exact (hq.2.trans_oppositeSide hB hPS ((hp.2.trans_oppositeSide hB hPS hopp_x).symm hB)).symm hB

private lemma angleCong_same_quadrant_sub (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) {u o v u' o' v' a b a' b' : P}
    (hnc' : IsProperAngle L u' o' v')
    (_ha : a ∈ angleInterior L B u o v) (_hb : b ∈ angleInterior L B u o v)
    (ha' : a' ∈ angleInterior L B u' o' v') (hb' : b' ∈ angleInterior L B u' o' v')
    (hab_int : a ∈ angleInterior L B u o b)
    (hang_a : AngleCong L B cong u' o' a' u o a)
    (hang_b : AngleCong L B cong u' o' b' u o b)
    (hnc_ab : IsProperAngle L a o b) :
    AngleCong L B cong a' o' b' a o b := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep
  have hcls_a := AngleClass.sound hF hDrop (h := hang_a.1) (h' := hang_a.2.1) hang_a
  have hcls_b := AngleClass.sound hF hDrop (h := hang_b.1) (h' := hang_b.2.1) hang_b
  have hlt_ab : AngleLt hF hDrop (AngleClass.mk' hF hDrop hang_a.2.1)
      (AngleClass.mk' hF hDrop hang_b.2.1) := ⟨a, hab_int, AngleCong.refl hF hang_a.2.1⟩
  have hlt_a'b' : AngleLt hF hDrop (AngleClass.mk' hF hDrop hang_a.1)
      (AngleClass.mk' hF hDrop hang_b.1) := by rwa [hcls_a, hcls_b]
  obtain ⟨r', hr'_int, hr'_c⟩ := hlt_a'b'
  have hu'o' : o' ≠ u' := (ne₁₂_of_not_areCollinear hL hnc').symm
  have hss_r'b' : SameSide L B (lTh o' u') r' b' := hr'_int.1
  have hss_a'b' : SameSide L B (lTh o' u') a' b' := ha'.1.trans hB hPS (hb'.1.symm hB)
  have hray_r'a' : ray B o' r' = ray B o' a' :=
    (existsUnique_angle_ray_on_side hF hDrop hang_a.1 hu'o' hb'.1.2.1).2
      hss_r'b' (hr'_c.symm hF) hss_a'b' (AngleCong.refl hF hang_a.1)
  have hao' : o' ≠ a' := ne₂₃_of_not_areCollinear hL hang_a.1
  have ha'_int : a' ∈ angleInterior L B u' o' b' := by
    have ha'_ray : a' ∈ ray B o' r' \ {o'} :=
      ⟨hray_r'a' ▸ target_mem_ray B o' a', hao'.symm⟩
    refine ⟨((SameSide.of_mem_openRay hL hB (lMem hL hu'o') (lLeft o' u') hr'_int.1.2.1
        ha'_ray).symm hB).trans hB hPS hr'_int.1,
      ((SameSide.of_mem_openRay hL hB (lMem hL (ne₂₃_of_not_areCollinear hL hang_b.1))
        (lLeft o' b') hr'_int.2.2.1 ha'_ray).symm hB).trans hB hPS hr'_int.2⟩
  have hnc_a'b' := (properAngle_of_mem_angleInterior hL hang_b.1 ha'_int).2
  have hsum : IsAngleSum hF hDrop (AngleClass.mk' hF hDrop hang_a.2.1)
      (AngleClass.mk' hF hDrop hnc_ab) (AngleClass.mk' hF hDrop hang_b.2.1) :=
    ⟨u, o, b, a, hang_b.2.1, hab_int, rfl, rfl, rfl⟩
  have hsum' : IsAngleSum hF hDrop (AngleClass.mk' hF hDrop hang_a.2.1)
      (AngleClass.mk' hF hDrop hnc_a'b') (AngleClass.mk' hF hDrop hang_b.2.1) :=
    ⟨u', o', b', a', hang_b.1, ha'_int, AngleClass.sound hF hDrop hang_a, rfl,
     AngleClass.sound hF hDrop hang_b⟩
  exact AngleClass.exact hF hDrop
    ((existsUnique_angle_sub hF hDrop (hsum.lt_left hF hDrop)).unique hsum' hsum)

private lemma axisExtensionFun_preserves_angle_quadrant (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong)
    {p q : P} (hnc : IsProperAngle L p ax.origin q)
    (hpx : p ∉ ax.xAxis.l) (hpy : p ∉ ax.yAxis.l)
    (hqx : q ∉ ax.xAxis.l) (hqy : q ∉ ax.yAxis.l) :
    let f := axisExtensionFun hF hDrop ax ax'
    AngleCong L B cong (f p) ax'.origin (f q) p ax.origin q := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep
  set f := axisExtensionFun hF hDrop ax ax'
  set o := ax.origin; set o' := ax'.origin
  obtain ⟨sxp, syp, hp_q⟩ := not_mem_axes_iff_quadrant hF ax hpx hpy
  obtain ⟨sxq, syq, hq_q⟩ := not_mem_axes_iff_quadrant hF ax hqx hqy
  obtain ⟨hfp_q, _, hang_px, _⟩ := axisExtensionFun_quadrant hF hDrop ax ax' hp_q
  obtain ⟨hfq_q, _, hang_qx, _⟩ := axisExtensionFun_quadrant hF hDrop ax ax' hq_q
  have hqo : q ≠ o := (ne₂₃_of_not_areCollinear hL hnc).symm
  by_cases hsx : sxp = sxq <;> by_cases hsy : syp = syq
  · subst hsx hsy
    set ux := signedDirPt hL hB ax.xAxis sxp
    have hux_ne : ux.1 ≠ o := signedDirPt_ne_origin hL hB ax.xAxis sxp
    have hss_x : SameSide L B (lTh o ux.1) p q := hp_q.1.trans hB hPS (hq_q.1.symm hB)
    rcases sameSide_trichotomy hL hB hPS hux_ne.symm hp_q.1.2.1 hq_q.1.2.1 hss_x with
      hp_int | hray_eq | hq_int
    · exact angleCong_same_quadrant_sub hF hDrop
        (quadrant_rightAngle hF ax' sxp syp).not_areCollinear
        hp_q hq_q hfp_q hfq_q hp_int hang_px hang_qx hnc
    · exfalso
      exact hnc ((areCollinear_iff_mem_lineThrough hL hqo.symm p).mpr
        (hB.ray_subset_lineThrough hL o q hqo.symm
          (hray_eq ▸ target_mem_ray B o p))).perm₂₃.perm₁₂
    · have hsw := angleCong_same_quadrant_sub hF hDrop
        (quadrant_rightAngle hF ax' sxp syp).not_areCollinear
        hq_q hp_q hfq_q hfp_q hq_int hang_qx hang_px (fun h ↦ hnc h.perm₁₃)
      exact angleCong_swap hF hDrop hsw
  · subst hsx
    set ux := signedDirPt hL hB ax.xAxis sxp
    set ux' := signedDirPt hL hB ax'.xAxis sxp
    have hopp : OppositeSide L B (lTh o ux.1) p q :=
      oppositeSide_quadrant_cross_x hF ax hp_q hq_q hsy
    obtain ⟨_, _, _, z, hz_ox, hpzq⟩ := hopp
    have hz_int : z ∈ angleInterior L B p o q := mem_angleInterior_of_between hL hB hnc hpzq
    have hux_ne : ux.1 ≠ o := signedDirPt_ne_origin hL hB ax.xAxis sxp
    have hl_ox : lTh o ux.1 = ax.xAxis.l :=
      (eq_lineThrough_of_mem hL hux_ne.symm ax.xAxis.mem_lines ax.origin_mem_xAxis ux.2).symm
    have hz_ax : z ∈ ax.xAxis.l := hl_ox ▸ hz_ox
    have hzo : z ≠ o := fun h ↦ hnc (h ▸ hB.areCollinear hpzq)
    have hnc_pz := (properAngle_of_mem_angleInterior hL hnc hz_int).1
    have hnc_zq := (properAngle_of_mem_angleInterior hL hnc hz_int).2
    have hfz_ax : f z ∈ ax'.xAxis.l := by
      rw [show f z = (orderedLineEquiv hL hB hF.congruence ax.xAxis ax'.xAxis ⟨z, hz_ax⟩).1 from
        axisExtensionFun_of_mem_xAxis hF hDrop ax ax' hz_ax]
      exact (orderedLineEquiv hL hB hF.congruence ax.xAxis ax'.xAxis ⟨z, hz_ax⟩).2
    have hfzo : f z ≠ o' := (axisExtensionFun_origin_cong hF hDrop ax ax' hzo).1
    have hux'_ne : ux'.1 ≠ o' := signedDirPt_ne_origin hL hB ax'.xAxis sxp
    have hl_ox' : lTh o' ux'.1 = ax'.xAxis.l :=
      (eq_lineThrough_of_mem hL hux'_ne.symm ax'.xAxis.mem_lines ax'.origin_mem_xAxis ux'.2).symm
    have hfz_ox' : f z ∈ lTh o' ux'.1 := hl_ox'.symm ▸ hfz_ax
    have hl_fz : lTh o' (f z) = lTh o' ux'.1 :=
      (eq_lineThrough_of_mem hL hfzo.symm (lMem hL hux'_ne.symm) (lLeft o' ux'.1) hfz_ox').symm
    have hopp' : OppositeSide L B (lTh o' (f z)) (f p) (f q) :=
      hl_fz.symm ▸ oppositeSide_quadrant_cross_x hF ax' hfp_q hfq_q hsy
    have hang₁ : AngleCong L B cong (f p) o' (f z) p o z :=
      angleCong_swap hF hDrop (angleCong_axis_and_quadrant hF hDrop ax ax'
        (fun hcol ↦ hnc_pz hcol.perm₁₃) (Or.inl hz_ax) hpx hpy)
    have hang₂ := angleCong_axis_and_quadrant hF hDrop ax ax' hnc_zq (Or.inl hz_ax) hqx hqy
    exact angleCong_of_oppositeSide_add hF hDrop hz_int hopp' hang₁ hang₂
  · subst hsy
    set uy := signedDirPt hL hB ax.yAxis syp
    set uy' := signedDirPt hL hB ax'.yAxis syp
    have hopp : OppositeSide L B (lTh o uy.1) p q :=
      oppositeSide_quadrant_cross_y hF ax hp_q hq_q hsx
    obtain ⟨_, _, _, z, hz_oy, hpzq⟩ := hopp
    have hz_int : z ∈ angleInterior L B p o q := mem_angleInterior_of_between hL hB hnc hpzq
    have huy_ne : uy.1 ≠ o := by
      rw [show o = ax.yAxis.origin.1 from ax.origin_eq]
      exact signedDirPt_ne_origin hL hB ax.yAxis syp
    have hl_oy : lTh o uy.1 = ax.yAxis.l :=
      (eq_lineThrough_of_mem hL huy_ne.symm ax.yAxis.mem_lines ax.origin_mem_yAxis uy.2).symm
    have hz_ax : z ∈ ax.yAxis.l := hl_oy ▸ hz_oy
    have hzo : z ≠ o := fun h ↦ hnc (h ▸ hB.areCollinear hpzq)
    have hnc_pz := (properAngle_of_mem_angleInterior hL hnc hz_int).1
    have hnc_zq := (properAngle_of_mem_angleInterior hL hnc hz_int).2
    have hfz_ax : f z ∈ ax'.yAxis.l := by
      rw [show f z = (orderedLineEquiv hL hB hF.congruence ax.yAxis ax'.yAxis ⟨z, hz_ax⟩).1 from
        axisExtensionFun_of_mem_yAxis hF hDrop ax ax' hz_ax]
      exact (orderedLineEquiv hL hB hF.congruence ax.yAxis ax'.yAxis ⟨z, hz_ax⟩).2
    have hfzo : f z ≠ o' := (axisExtensionFun_origin_cong hF hDrop ax ax' hzo).1
    have huy'_ne : uy'.1 ≠ o' := by
      rw [show o' = ax'.yAxis.origin.1 from ax'.origin_eq]
      exact signedDirPt_ne_origin hL hB ax'.yAxis syp
    have hl_oy' : lTh o' uy'.1 = ax'.yAxis.l :=
      (eq_lineThrough_of_mem hL huy'_ne.symm ax'.yAxis.mem_lines ax'.origin_mem_yAxis uy'.2).symm
    have hfz_oy' : f z ∈ lTh o' uy'.1 := hl_oy'.symm ▸ hfz_ax
    have hl_fz : lTh o' (f z) = lTh o' uy'.1 :=
      (eq_lineThrough_of_mem hL hfzo.symm (lMem hL huy'_ne.symm) (lLeft o' uy'.1) hfz_oy').symm
    have hopp' : OppositeSide L B (lTh o' (f z)) (f p) (f q) :=
      hl_fz.symm ▸ oppositeSide_quadrant_cross_y hF ax' hfp_q hfq_q hsx
    have hang₁ : AngleCong L B cong (f p) o' (f z) p o z :=
      angleCong_swap hF hDrop (angleCong_axis_and_quadrant hF hDrop ax ax'
        (fun hcol ↦ hnc_pz hcol.perm₁₃) (Or.inr hz_ax) hpx hpy)
    have hang₂ := angleCong_axis_and_quadrant hF hDrop ax ax' hnc_zq (Or.inr hz_ax) hqx hqy
    exact angleCong_of_oppositeSide_add hF hDrop hz_int hopp' hang₁ hang₂
  · have hopp_x : OppositeSide L B ax.xAxis.l p q := by
      have hss_p : SameSide L B ax.xAxis.l p (signedDirPt hL hB ax.yAxis syp).1 := by
        have h1 := hp_q.1
        have hux_ne : (signedDirPt hL hB ax.xAxis sxp).1 ≠ o :=
          signedDirPt_ne_origin hL hB ax.xAxis sxp
        rwa [(eq_lineThrough_of_mem hL hux_ne.symm ax.xAxis.mem_lines ax.origin_mem_xAxis
          (signedDirPt hL hB ax.xAxis sxp).2).symm] at h1
      have hss_q : SameSide L B ax.xAxis.l q (signedDirPt hL hB ax.yAxis syq).1 := by
        have h1 := hq_q.1
        have hux_ne : (signedDirPt hL hB ax.xAxis sxq).1 ≠ o :=
          signedDirPt_ne_origin hL hB ax.xAxis sxq
        rwa [(eq_lineThrough_of_mem hL hux_ne.symm ax.xAxis.mem_lines ax.origin_mem_xAxis
          (signedDirPt hL hB ax.xAxis sxq).2).symm] at h1
      have hopp_y := (oppositeSide_signedDirPt hF ax syp syq).mpr hsy
      exact (hss_q.trans_oppositeSide hB hPS
        ((hss_p.trans_oppositeSide hB hPS hopp_y).symm hB)).symm hB
    obtain ⟨_, _, _, z, hz_x, hpzq⟩ := hopp_x
    have hz_int : z ∈ angleInterior L B p o q := mem_angleInterior_of_between hL hB hnc hpzq
    have hzo : z ≠ o := fun h ↦ hnc (h ▸ hB.areCollinear hpzq)
    have hnc_pz := (properAngle_of_mem_angleInterior hL hnc hz_int).1
    have hnc_zq := (properAngle_of_mem_angleInterior hL hnc hz_int).2
    have hfz_ax : f z ∈ ax'.xAxis.l := by
      rw [show f z = (orderedLineEquiv hL hB hF.congruence ax.xAxis ax'.xAxis ⟨z, hz_x⟩).1 from
        axisExtensionFun_of_mem_xAxis hF hDrop ax ax' hz_x]
      exact (orderedLineEquiv hL hB hF.congruence ax.xAxis ax'.xAxis ⟨z, hz_x⟩).2
    have hfzo : f z ≠ o' := (axisExtensionFun_origin_cong hF hDrop ax ax' hzo).1
    have hl_fz : lTh o' (f z) = ax'.xAxis.l :=
      (eq_lineThrough_of_mem hL hfzo.symm ax'.xAxis.mem_lines ax'.origin_mem_xAxis hfz_ax).symm
    have hopp' : OppositeSide L B (lTh o' (f z)) (f p) (f q) := by
      rw [hl_fz]
      have hss_fp : SameSide L B ax'.xAxis.l (f p) (signedDirPt hL hB ax'.yAxis syp).1 := by
        have h1 := hfp_q.1
        have hux'_ne : (signedDirPt hL hB ax'.xAxis sxp).1 ≠ o' :=
          signedDirPt_ne_origin hL hB ax'.xAxis sxp
        rwa [(eq_lineThrough_of_mem hL hux'_ne.symm ax'.xAxis.mem_lines ax'.origin_mem_xAxis
          (signedDirPt hL hB ax'.xAxis sxp).2).symm] at h1
      have hss_fq : SameSide L B ax'.xAxis.l (f q) (signedDirPt hL hB ax'.yAxis syq).1 := by
        have h1 := hfq_q.1
        have hux'_ne : (signedDirPt hL hB ax'.xAxis sxq).1 ≠ o' :=
          signedDirPt_ne_origin hL hB ax'.xAxis sxq
        rwa [(eq_lineThrough_of_mem hL hux'_ne.symm ax'.xAxis.mem_lines ax'.origin_mem_xAxis
          (signedDirPt hL hB ax'.xAxis sxq).2).symm] at h1
      have hopp_y' := (oppositeSide_signedDirPt hF ax' syp syq).mpr hsy
      exact (hss_fq.trans_oppositeSide hB hPS
        ((hss_fp.trans_oppositeSide hB hPS hopp_y').symm hB)).symm hB
    have hang₁ : AngleCong L B cong (f p) o' (f z) p o z :=
      angleCong_swap hF hDrop (angleCong_axis_and_quadrant hF hDrop ax ax'
        (fun hcol ↦ hnc_pz hcol.perm₁₃) (Or.inl hz_x) hpx hpy)
    have hang₂ := angleCong_axis_and_quadrant hF hDrop ax ax' hnc_zq (Or.inl hz_x) hqx hqy
    exact angleCong_of_oppositeSide_add hF hDrop hz_int hopp' hang₁ hang₂

private lemma axisExtensionFun_preserves_angle_origin (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong)
    {p q : P} (hnc : IsProperAngle L p ax.origin q) :
    let f := axisExtensionFun hF hDrop ax ax'
    AngleCong L B cong (f p) ax'.origin (f q) p ax.origin q := by
  by_cases hp_ax : p ∈ ax.xAxis.l ∨ p ∈ ax.yAxis.l
  · by_cases hq_ax : q ∈ ax.xAxis.l ∨ q ∈ ax.yAxis.l
    · exact angleCong_axis_pts hF hDrop ax ax' hnc hp_ax hq_ax
    · push Not at hq_ax
      exact angleCong_axis_and_quadrant hF hDrop ax ax' hnc hp_ax hq_ax.1 hq_ax.2
  · push Not at hp_ax
    by_cases hq_ax : q ∈ ax.xAxis.l ∨ q ∈ ax.yAxis.l
    · exact angleCong_swap hF hDrop (angleCong_axis_and_quadrant hF hDrop ax ax'
        (fun h ↦ hnc h.perm₁₃) hq_ax hp_ax.1 hp_ax.2)
    · push Not at hq_ax
      exact axisExtensionFun_preserves_angle_quadrant hF hDrop ax ax' hnc
        hp_ax.1 hp_ax.2 hq_ax.1 hq_ax.2

private lemma axisExtensionFun_between_origin_of_ray (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong)
    {p q : P} (hpx : p ∉ ax.xAxis.l) (hpy : p ∉ ax.yAxis.l)
    (hpq : B ax.origin p q) :
    let f := axisExtensionFun hF hDrop ax ax'
    B ax'.origin (f p) (f q) := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  set f := axisExtensionFun hF hDrop ax ax'
  set o := ax.origin; set o' := ax'.origin
  obtain ⟨sxp, syp, hp_q⟩ := not_mem_axes_iff_quadrant hF ax hpx hpy
  obtain ⟨hfp_q, ho'p, hang_px, _⟩ := axisExtensionFun_quadrant hF hDrop ax ax' hp_q
  set ux := signedDirPt hL hB ax.xAxis sxp
  set ux' := signedDirPt hL hB ax'.xAxis sxp
  have hux_ne : ux.1 ≠ o := signedDirPt_ne_origin hL hB ax.xAxis sxp
  have hux'_ne : ux'.1 ≠ o' := signedDirPt_ne_origin hL hB ax'.xAxis sxp
  have hq_ray : q ∈ ray B o p \ {o} := ⟨Or.inr (Or.inr (Or.inr hpq)), (hB.ne₁₃ hpq).symm⟩
  have hq_q : q ∈ angleInterior L B ux.1 o (signedDirPt hL hB ax.yAxis syp).1 := by
    have hq_oy_ne : (signedDirPt hL hB ax.yAxis syp).1 ≠ ax.origin := by
      rw [AxisSystem.origin_def, ax.origin_eq]; exact signedDirPt_ne_origin hL hB ax.yAxis syp
    exact ⟨((SameSide.of_mem_openRay hL hB (lMem hL hux_ne.symm) (lLeft o ux.1)
        hp_q.1.2.1 hq_ray).symm hB).trans hB hF.planeSep hp_q.1,
      ((SameSide.of_mem_openRay hL hB (lMem hL hq_oy_ne.symm)
        (lLeft o (signedDirPt hL hB ax.yAxis syp).1)
        hp_q.2.2.1 hq_ray).symm hB).trans hB hF.planeSep hp_q.2⟩
  obtain ⟨hfq_q, ho'q, hang_qx, _⟩ := axisExtensionFun_quadrant hF hDrop ax ax' hq_q
  have hang_eq : AngleCong L B cong ux'.1 o' (f q) ux.1 o p :=
    hang_qx.of_ray_eq hang_qx.1 hang_px.2.1 rfl rfl rfl
      (hB.ray_eq_of_mem hL (hB.ne₁₂ hpq) hq_ray).symm
  have hss_fq_fp : SameSide L B (lTh o' ux'.1) (f q) (f p) :=
    hfq_q.1.trans hB hF.planeSep (hfp_q.1.symm hB)
  have hray_f : ray B o' (f q) = ray B o' (f p) :=
    (existsUnique_angle_ray_on_side hF hDrop hang_px.2.1 hux'_ne.symm hfp_q.1.2.1).2
      hss_fq_fp hang_eq (SameSide.refl hB (lMem hL hux'_ne.symm) hfp_q.1.2.1) hang_px
  have hfq_ray : f q ∈ ray B o' (f p) \ {o'} :=
    ⟨hray_f ▸ target_mem_ray B o' (f q),
     (axisExtensionFun_origin_cong hF hDrop ax ax' (hB.ne₁₃ hpq).symm).1⟩
  have hp_ray : p ∈ ray B o p \ {o} := ⟨target_mem_ray B o p, (hB.ne₁₂ hpq).symm⟩
  have hfp_ray : f p ∈ ray B o' (f p) \ {o'} :=
    ⟨target_mem_ray B o' (f p),
     (axisExtensionFun_origin_cong hF hDrop ax ax' (hB.ne₁₂ hpq).symm).1⟩
  exact ((rayTransport_between_and_cong hL hB hC (a := o) (b := p) (a' := o') (b' := f p)
    (hB.ne₁₂ hpq)
    (axisExtensionFun_origin_cong hF hDrop ax ax' (hB.ne₁₂ hpq).symm).1.symm
    hp_ray hq_ray hfp_ray hfq_ray ho'p ho'q).2.1).mp hpq

private lemma axisExtensionFun_between_origin_opp (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong)
    {p q : P} (hpx : p ∉ ax.xAxis.l) (hpy : p ∉ ax.yAxis.l)
    (hqx : q ∉ ax.xAxis.l) (hqy : q ∉ ax.yAxis.l)
    (hpoq : B p ax.origin q) :
    let f := axisExtensionFun hF hDrop ax ax'
    B (f p) ax'.origin (f q) := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep
  set f := axisExtensionFun hF hDrop ax ax'
  set o := ax.origin; set o' := ax'.origin
  obtain ⟨sxp, syp, hp_q⟩ := not_mem_axes_iff_quadrant hF ax hpx hpy
  obtain ⟨sxq, syq, hq_q⟩ := not_mem_axes_iff_quadrant hF ax hqx hqy
  obtain ⟨hfp_q, _, hang_px, _⟩ := axisExtensionFun_quadrant hF hDrop ax ax' hp_q
  obtain ⟨hfq_q, _, hang_qx, _⟩ := axisExtensionFun_quadrant hF hDrop ax ax' hq_q
  have hopp_x : OppositeSide L B ax.xAxis.l p q :=
    (oppositeSide_line_iff_between hL hB (lMem hL (hB.ne₁₂ hpoq)) ax.xAxis.mem_lines
      (fun h ↦ hpx (h ▸ lLeft p o))
      ((areCollinear_iff_mem_lineThrough hL (hB.ne₁₂ hpoq) o).mp
        (hL.areCollinear_right_right p o))
      ax.origin_mem_xAxis (lLeft p o) (hB.ne₁₂ hpoq)
      ((areCollinear_iff_mem_lineThrough hL (hB.ne₁₂ hpoq) q).mp (hB.areCollinear hpoq))
      (hB.ne₂₃ hpoq).symm).mpr hpoq
  have hsyp_ne : syp ≠ syq := by
    intro h_eq; subst h_eq
    set ux₁ := signedDirPt hL hB ax.xAxis sxp
    set ux₂ := signedDirPt hL hB ax.xAxis sxq
    have hl₁ : lTh o ux₁.1 = ax.xAxis.l :=
      (eq_lineThrough_of_mem hL (signedDirPt_ne_origin hL hB ax.xAxis sxp).symm
        ax.xAxis.mem_lines ax.origin_mem_xAxis ux₁.2).symm
    have hl₂ : lTh o ux₂.1 = ax.xAxis.l :=
      (eq_lineThrough_of_mem hL (signedDirPt_ne_origin hL hB ax.xAxis sxq).symm
        ax.xAxis.mem_lines ax.origin_mem_xAxis ux₂.2).symm
    exact ((hl₁ ▸ hp_q.1).trans hB hPS ((hl₂ ▸ hq_q.1).symm hB)).2.2.2 hopp_x.2.2.2
  have hsxp_ne : sxp ≠ sxq := by
    intro h_eq; subst h_eq
    have hopp_y : OppositeSide L B ax.yAxis.l p q :=
      (oppositeSide_line_iff_between hL hB (lMem hL (hB.ne₁₂ hpoq)) ax.yAxis.mem_lines
        (fun h ↦ hpy (h ▸ lLeft p o))
        ((areCollinear_iff_mem_lineThrough hL (hB.ne₁₂ hpoq) o).mp
          (hL.areCollinear_right_right p o))
        ax.origin_mem_yAxis (lLeft p o) (hB.ne₁₂ hpoq)
        ((areCollinear_iff_mem_lineThrough hL (hB.ne₁₂ hpoq) q).mp (hB.areCollinear hpoq))
        (hB.ne₂₃ hpoq).symm).mpr hpoq
    set uy₁ := signedDirPt hL hB ax.yAxis syp
    set uy₂ := signedDirPt hL hB ax.yAxis syq
    have huy₁_ne : uy₁.1 ≠ ax.origin := by
      rw [AxisSystem.origin_def, ax.origin_eq]; exact signedDirPt_ne_origin hL hB ax.yAxis syp
    have huy₂_ne : uy₂.1 ≠ ax.origin := by
      rw [AxisSystem.origin_def, ax.origin_eq]; exact signedDirPt_ne_origin hL hB ax.yAxis syq
    have hl₁ : lTh o uy₁.1 = ax.yAxis.l :=
      (eq_lineThrough_of_mem hL huy₁_ne.symm ax.yAxis.mem_lines ax.origin_mem_yAxis uy₁.2).symm
    have hl₂ : lTh o uy₂.1 = ax.yAxis.l :=
      (eq_lineThrough_of_mem hL huy₂_ne.symm ax.yAxis.mem_lines ax.origin_mem_yAxis uy₂.2).symm
    exact ((hl₁ ▸ hp_q.2).trans hB hPS ((hl₂ ▸ hq_q.2).symm hB)).2.2.2 hopp_y.2.2.2
  set u₁ := signedDirPt hL hB ax.xAxis sxp
  set u₂ := signedDirPt hL hB ax.xAxis sxq
  set u'₁ := signedDirPt hL hB ax'.xAxis sxp
  set u'₂ := signedDirPt hL hB ax'.xAxis sxq
  have hu₁_ne : u₁.1 ≠ o := signedDirPt_ne_origin hL hB ax.xAxis sxp
  have hu₂_ne : u₂.1 ≠ o := signedDirPt_ne_origin hL hB ax.xAxis sxq
  have hu'₁_ne : u'₁.1 ≠ o' := signedDirPt_ne_origin hL hB ax'.xAxis sxp
  have hu'₂_ne : u'₂.1 ≠ o' := signedDirPt_ne_origin hL hB ax'.xAxis sxq
  have hu_bet : B u₁.1 o u₂.1 := by
    cases sxp <;> cases sxq
    · exact absurd rfl hsxp_ne
    · exact hB.symm (negRayPt_between hB ax.xAxis (hL := hL))
    · exact negRayPt_between hB ax.xAxis (hL := hL)
    · exact absurd rfl hsxp_ne
  have hu'_bet : B u'₁.1 o' u'₂.1 := by
    cases sxp <;> cases sxq
    · exact absurd rfl hsxp_ne
    · exact hB.symm (negRayPt_between hB ax'.xAxis (hL := hL))
    · exact negRayPt_between hB ax'.xAxis (hL := hL)
    · exact absurd rfl hsxp_ne
  have hl_u₁₂ : lTh u₁.1 u₂.1 = ax.xAxis.l :=
    (eq_lineThrough_of_mem hL (hB.ne₁₃ hu_bet) ax.xAxis.mem_lines u₁.2 u₂.2).symm
  have hl_u'₁₂ : lTh u'₁.1 u'₂.1 = ax'.xAxis.l :=
    (eq_lineThrough_of_mem hL (hB.ne₁₃ hu'_bet) ax'.xAxis.mem_lines u'₁.2 u'₂.2).symm
  have hang_u₂_fp : AngleCong L B cong u'₂.1 o' (f p) u₂.1 o p :=
    angleCong_supplement_eq hF hDrop (hB.symm hu_bet)
      (by rw [lComm u₂.1 u₁.1, hl_u₁₂]; exact hpx)
      (hB.symm hu'_bet)
      (by rw [lComm u'₂.1 u'₁.1, hl_u'₁₂]; exact (not_mem_axes_of_mem_quadrant hF ax' hfp_q).1)
      (angleCong_swap hF hDrop hang_px)
  have hang_vert : AngleCong L B cong u₂.1 o q u₁.1 o p := by
    have hq_not_u₁p : q ∉ lTh u₁.1 u₂.1 := by rw [hl_u₁₂]; exact hqx
    have hp_not_u₁₂ : p ∉ lTh u₁.1 u₂.1 := by rw [hl_u₁₂]; exact hpx
    have ho_u₁₂ : o ∈ lTh u₁.1 u₂.1 :=
      (areCollinear_iff_mem_lineThrough hL (hB.ne₁₃ hu_bet) o).mp (hB.areCollinear hu_bet).perm₂₃
    have h_u₂oq : IsProperAngle L u₂.1 o q := fun hcol ↦ hq_not_u₁p
      ((eq_lineThrough_of_mem hL hu₂_ne.symm (lMem hL (hB.ne₁₃ hu_bet))
        ho_u₁₂ (lRight u₁.1 u₂.1)).symm ▸
        (areCollinear_iff_mem_lineThrough hL hu₂_ne.symm q).mp hcol.perm₁₂)
    have h_u₁op : IsProperAngle L u₁.1 o p := hang_px.2.1
    have h_u₁oq : IsProperAngle L u₁.1 o q := fun hcol ↦ hq_not_u₁p
      ((eq_lineThrough_of_mem hL hu₁_ne.symm (lMem hL (hB.ne₁₃ hu_bet))
        ho_u₁₂ (lLeft u₁.1 u₂.1)).symm ▸
        (areCollinear_iff_mem_lineThrough hL hu₁_ne.symm q).mp hcol.perm₁₂)
    have hsup_a : IsSupplement hF hDrop (AngleClass.mk' hF hDrop h_u₁oq)
        (AngleClass.mk' hF hDrop (fun h ↦ h_u₂oq h.perm₁₃)) :=
      ⟨u₁.1, o, u₂.1, q, hu_bet, hq_not_u₁p, h_u₁oq, fun h ↦ h_u₂oq h.perm₁₃, rfl, rfl⟩
    have hsup_b : IsSupplement hF hDrop (AngleClass.mk' hF hDrop h_u₁oq)
        (AngleClass.mk' hF hDrop (fun h ↦ h_u₁op h.perm₁₃)) :=
      ⟨q, o, p, u₁.1, hB.symm hpoq,
       fun hmem ↦ hp_not_u₁₂ <| by
         have hl₁ : lTh o u₁.1 = lTh u₁.1 u₂.1 :=
           (eq_lineThrough_of_mem hL hu₁_ne.symm (lMem hL (hB.ne₁₃ hu_bet))
             ho_u₁₂ (lLeft u₁.1 u₂.1)).symm
         have hl₂ : lTh o u₁.1 = lTh q p :=
           (eq_lineThrough_of_mem hL hu₁_ne.symm (lMem hL (hB.ne₁₃ hpoq).symm)
             ((areCollinear_iff_mem_lineThrough hL (hB.ne₁₃ hpoq).symm o).mp
               (hB.areCollinear hpoq).perm₁₂.perm₁₃) hmem).symm
         exact (hl₁.symm.trans (hl₂.trans (lComm q p))) ▸ lLeft p q,
       fun h ↦ h_u₁oq h.perm₁₃, h_u₁op,
       AngleClass.sound hF hDrop
         (AngleCong.swap_sides hF (fun h ↦ h_u₁oq h.perm₁₃)),
       AngleClass.sound hF hDrop (AngleCong.swap_sides hF h_u₁op)⟩
    have hcls :=
      (existsUnique_supplement hF hDrop (AngleClass.mk' hF hDrop h_u₁oq)).unique hsup_a hsup_b
    exact (AngleCong.swap_sides hF h_u₂oq).trans hF hDrop
      ((AngleClass.exact hF hDrop hcls).trans hF hDrop
        (AngleCong.swap_sides hF (fun h ↦ h_u₁op h.perm₁₃)))
  have hang_fq_fp : AngleCong L B cong u'₂.1 o' (f q) u'₁.1 o' (f p) :=
    hang_qx.trans hF hDrop (hang_vert.trans hF hDrop (hang_px.symm hF))
  obtain ⟨r', hr'_bet⟩ := hB.exists_extend
    (axisExtensionFun_origin_cong hF hDrop ax ax' (hB.ne₁₂ hpoq)).1
  have hr'_u'₁₂ : r' ∉ lTh u'₁.1 u'₂.1 := by
    intro hmem
    have hline : lTh o' r' = lTh u'₁.1 u'₂.1 :=
      (eq_lineThrough_of_mem hL (hB.ne₂₃ hr'_bet) (lMem hL (hB.ne₁₃ hu'_bet))
        ((areCollinear_iff_mem_lineThrough hL (hB.ne₁₃ hu'_bet) o').mp
          (hB.areCollinear hu'_bet).perm₂₃) hmem).symm
    have hfp_mem : f p ∈ lTh u'₁.1 u'₂.1 :=
      hline ▸ (areCollinear_iff_mem_lineThrough hL (hB.ne₂₃ hr'_bet) (f p)).mp
        (hB.areCollinear hr'_bet).perm₁₂.perm₂₃
    exact (not_mem_axes_of_mem_quadrant hF ax' hfp_q).1 (hl_u'₁₂ ▸ hfp_mem)
  have hang_r' : AngleCong L B cong u'₂.1 o' r' u'₁.1 o' (f p) := by
    have hsupp := angleCong_supplement_eq hF hDrop hu'_bet
      (by rw [hl_u'₁₂]; exact (not_mem_axes_of_mem_quadrant hF ax' hfp_q).1)
      (hB.symm hr'_bet)
      (fun hmem ↦ hr'_u'₁₂ <| by
        have ho'_u'₁₂ : o' ∈ lTh u'₁.1 u'₂.1 :=
          (areCollinear_iff_mem_lineThrough hL (hB.ne₁₃ hu'_bet) o').mp
            (hB.areCollinear hu'_bet).perm₂₃
        have hl₁ : lTh o' u'₂.1 = lTh u'₁.1 u'₂.1 :=
          (eq_lineThrough_of_mem hL hu'₂_ne.symm (lMem hL (hB.ne₁₃ hu'_bet))
            ho'_u'₁₂ (lRight u'₁.1 u'₂.1)).symm
        have hl₂ : lTh o' u'₂.1 = lTh r' (f p) :=
          (eq_lineThrough_of_mem hL hu'₂_ne.symm (lMem hL (hB.ne₁₃ hr'_bet).symm)
            ((areCollinear_iff_mem_lineThrough hL (hB.ne₁₃ hr'_bet).symm o').mp
              (hB.areCollinear hr'_bet).perm₁₂.perm₁₃) hmem).symm
        exact (hl₁.symm.trans hl₂) ▸ lLeft r' (f p))
      (AngleCong.swap_sides hF hang_u₂_fp.1)
    exact (AngleCong.swap_sides hF (fun h ↦ hsupp.1 h.perm₁₃)).trans hF hDrop hsupp
  have hang_fq_r' : AngleCong L B cong u'₂.1 o' (f q) u'₂.1 o' r' :=
    hang_fq_fp.trans hF hDrop (hang_r'.symm hF)
  have hl_o'u'₁ : lTh o' u'₁.1 = ax'.xAxis.l :=
    (eq_lineThrough_of_mem hL hu'₁_ne.symm ax'.xAxis.mem_lines ax'.origin_mem_xAxis u'₁.2).symm
  have hl_o'u'₂ : lTh o' u'₂.1 = ax'.xAxis.l :=
    (eq_lineThrough_of_mem hL hu'₂_ne.symm ax'.xAxis.mem_lines ax'.origin_mem_xAxis u'₂.2).symm
  have hopp_fp_fq : OppositeSide L B ax'.xAxis.l (f p) (f q) := by
    have hss_fp : SameSide L B ax'.xAxis.l (f p) (signedDirPt hL hB ax'.yAxis syp).1 :=
      hl_o'u'₁ ▸ hfp_q.1
    have hss_fq : SameSide L B ax'.xAxis.l (f q) (signedDirPt hL hB ax'.yAxis syq).1 :=
      hl_o'u'₂ ▸ hfq_q.1
    have hopp_y' := (oppositeSide_signedDirPt hF ax' syp syq).mpr hsyp_ne
    exact (hss_fq.trans_oppositeSide hB hPS
      ((hss_fp.trans_oppositeSide hB hPS hopp_y').symm hB)).symm hB
  have hopp_fp_r' : OppositeSide L B ax'.xAxis.l (f p) r' :=
    (oppositeSide_line_iff_between hL hB (lMem hL (hB.ne₁₂ hr'_bet)) ax'.xAxis.mem_lines
      (fun h ↦ (not_mem_axes_of_mem_quadrant hF ax' hfp_q).1 (h ▸ lLeft (f p) o'))
      ((areCollinear_iff_mem_lineThrough hL (hB.ne₁₂ hr'_bet) o').mp
        (hL.areCollinear_right_right (f p) o'))
      ax'.origin_mem_xAxis (lLeft (f p) o') (hB.ne₁₂ hr'_bet)
      ((areCollinear_iff_mem_lineThrough hL (hB.ne₁₂ hr'_bet) r').mp (hB.areCollinear hr'_bet))
      (hB.ne₂₃ hr'_bet).symm).mpr hr'_bet
  have hss_fq_r' : SameSide L B (lTh o' u'₂.1) (f q) r' :=
    hl_o'u'₂.symm ▸ ((hopp_fp_fq.symm hB).trans_oppositeSide hB hPS hopp_fp_r')
  have hray_fq_r' : ray B o' (f q) = ray B o' r' :=
    (existsUnique_angle_ray_on_side hF hDrop hang_r'.1 hu'₂_ne.symm hss_fq_r'.2.2.1).2
      hss_fq_r' hang_fq_r'
      (SameSide.refl hB (lMem hL hu'₂_ne.symm) hss_fq_r'.2.2.1)
      (AngleCong.refl hF hang_r'.1)
  have hfq_ray : f q ∈ ray B o' r' \ {o'} :=
    ⟨hray_fq_r' ▸ target_mem_ray B o' (f q),
     (axisExtensionFun_origin_cong hF hDrop ax ax' (hB.ne₂₃ hpoq).symm).1⟩
  dsimp only
  rcases hfq_ray.1 with h1 | h2 | hbet | hbet
  · exact absurd h1 hfq_ray.2
  · rw [h2]; exact hr'_bet
  · exact hB.symm (hB.trans_inner_right (hB.symm hbet) (hB.symm hr'_bet))
  · exact hB.trans_of_between_left hr'_bet hbet

private lemma axisExtensionFun_cong (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong) (p q : P) :
    let f := axisExtensionFun hF hDrop ax ax'
    cong (f p) (f q) p q := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  set f := axisExtensionFun hF hDrop ax ax'
  set o := ax.origin; set o' := ax'.origin
  have hcol_axes : ∀ a b : P, a ≠ o → b ≠ o → AreCollinear L a o b →
      ((a ∈ ax.xAxis.l ∧ b ∈ ax.xAxis.l) ∨ (a ∈ ax.yAxis.l ∧ b ∈ ax.yAxis.l) ∨
       (a ∉ ax.xAxis.l ∧ a ∉ ax.yAxis.l ∧ b ∉ ax.xAxis.l ∧ b ∉ ax.yAxis.l)) := by
    intro a b hao hbo hab
    by_cases hax : a ∈ ax.xAxis.l
    · have hl : lTh a o = ax.xAxis.l :=
        (eq_lineThrough_of_mem hL hao ax.xAxis.mem_lines hax ax.origin_mem_xAxis).symm
      exact Or.inl ⟨hax, hl ▸ (areCollinear_iff_mem_lineThrough hL hao b).mp hab⟩
    by_cases hay : a ∈ ax.yAxis.l
    · have hl : lTh a o = ax.yAxis.l :=
        (eq_lineThrough_of_mem hL hao ax.yAxis.mem_lines hay ax.origin_mem_yAxis).symm
      exact Or.inr (Or.inl ⟨hay, hl ▸ (areCollinear_iff_mem_lineThrough hL hao b).mp hab⟩)
    · refine Or.inr (Or.inr ⟨hax, hay, fun hbx ↦ hax ?_, fun hby ↦ hay ?_⟩)
      · exact ((eq_lineThrough_of_mem hL hbo ax.xAxis.mem_lines hbx ax.origin_mem_xAxis).symm) ▸
          (areCollinear_iff_mem_lineThrough hL hbo a).mp hab.perm₁₃
      · exact ((eq_lineThrough_of_mem hL hbo ax.yAxis.mem_lines hby ax.origin_mem_yAxis).symm) ▸
          (areCollinear_iff_mem_lineThrough hL hbo a).mp hab.perm₁₃
  by_cases hpq : p = q
  · subst hpq; exact hC.zero_cong (f p) p
  by_cases hpo : p = o
  · subst hpo
    have h0 : axisExtensionFun hF hDrop ax ax' ax.origin = ax'.origin :=
      axisExtensionFun_origin hF hDrop ax ax'
    change cong (axisExtensionFun hF hDrop ax ax' ax.origin) _ _ _
    rw [h0]; exact (axisExtensionFun_origin_cong hF hDrop ax ax' (Ne.symm hpq)).2
  by_cases hqo : q = o
  · subst hqo
    have h0 : axisExtensionFun hF hDrop ax ax' ax.origin = ax'.origin :=
      axisExtensionFun_origin hF hDrop ax ax'
    change cong _ (axisExtensionFun hF hDrop ax ax' ax.origin) _ _
    rw [h0]; exact hC.cong_comm (axisExtensionFun_origin_cong hF hDrop ax ax' hpo).2
  by_cases hcol : AreCollinear L p o q
  · rcases hcol_axes p q hpo hqo hcol with ⟨hpx, hqx⟩ | ⟨hpy, hqy⟩ | ⟨hpx, hpy, hqx, hqy⟩
    · have hfp : axisExtensionFun hF hDrop ax ax' p =
          (orderedLineEquiv hL hB hC ax.xAxis ax'.xAxis ⟨p, hpx⟩).1 :=
        axisExtensionFun_of_mem_xAxis hF hDrop ax ax' hpx
      have hfq : axisExtensionFun hF hDrop ax ax' q =
          (orderedLineEquiv hL hB hC ax.xAxis ax'.xAxis ⟨q, hqx⟩).1 :=
        axisExtensionFun_of_mem_xAxis hF hDrop ax ax' hqx
      change cong (axisExtensionFun hF hDrop ax ax' p) (axisExtensionFun hF hDrop ax ax' q) p q
      rw [hfp, hfq]
      exact orderedLineEquiv_cong hL hB hC ax.xAxis ax'.xAxis ⟨p, hpx⟩ ⟨q, hqx⟩
    · have hfp : axisExtensionFun hF hDrop ax ax' p =
          (orderedLineEquiv hL hB hC ax.yAxis ax'.yAxis ⟨p, hpy⟩).1 :=
        axisExtensionFun_of_mem_yAxis hF hDrop ax ax' hpy
      have hfq : axisExtensionFun hF hDrop ax ax' q =
          (orderedLineEquiv hL hB hC ax.yAxis ax'.yAxis ⟨q, hqy⟩).1 :=
        axisExtensionFun_of_mem_yAxis hF hDrop ax ax' hqy
      change cong (axisExtensionFun hF hDrop ax ax' p) (axisExtensionFun hF hDrop ax ax' q) p q
      rw [hfp, hfq]
      exact orderedLineEquiv_cong hL hB hC ax.yAxis ax'.yAxis ⟨p, hpy⟩ ⟨q, hqy⟩
    · have hop := (axisExtensionFun_origin_cong hF hDrop ax ax' hpo).2
      have hoq := (axisExtensionFun_origin_cong hF hDrop ax ax' hqo).2
      rcases hB.trichotomy hpo (Ne.symm hqo) hpq hcol with hpoq | hopq | hpqo
      · exact hC.add_between
          (axisExtensionFun_between_origin_opp hF hDrop ax ax' hpx hpy hqx hqy hpoq)
          hpoq (hC.cong_comm hop) hoq
      · exact hC.sub_between
          (axisExtensionFun_between_origin_of_ray hF hDrop ax ax' hpx hpy hopq)
          hopq hoq hop
      · exact hC.cong_comm (hC.sub_between
          (axisExtensionFun_between_origin_of_ray hF hDrop ax ax' hqx hqy (hB.symm hpqo))
          (hB.symm hpqo) hop hoq)
  · have h_ang := axisExtensionFun_preserves_angle_origin hF hDrop ax ax' hcol
    have hop := (axisExtensionFun_origin_cong hF hDrop ax ax' hpo).2
    have hoq := (axisExtensionFun_origin_cong hF hDrop ax ax' hqo).2
    have h_sas := euclid_I_4_sas hF hDrop (hC.symm hop) (hC.symm hoq)
      (AngleCong.symm hF h_ang)
    exact hC.symm h_sas.1

/-- **Theorem 5** (`Eucl.tex` Section 8, lines 600--610): any map between systems of axes
`(l, m)` and `(l', m')` matching the axis coordinatizations extends uniquely to a rigid motion
of the plane. -/
theorem theorem5_existsUnique_rigidMotion_of_axisSystem (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ax ax' : AxisSystem L B cong) :
    ∃! φ : RigidMotion cong,
      IsAxisSystemMap hF.incidence hF.betweenness hF.congruence ax ax' φ := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  refine ⟨⟨axisExtensionEquiv hF hDrop ax ax', axisExtensionFun_cong hF hDrop ax ax'⟩,
    ⟨fun x ↦ axisExtensionFun_of_mem_xAxis hF hDrop ax ax' x.2,
     fun y ↦ axisExtensionFun_of_mem_yAxis hF hDrop ax ax' y.2⟩, ?_⟩
  intro φ hmap
  apply RigidMotion.ext
  intro p
  change φ p = axisExtensionFun hF hDrop ax ax' p
  by_cases hpx : p ∈ ax.xAxis.l
  · rw [hmap.1 ⟨p, hpx⟩]
    exact (axisExtensionFun_of_mem_xAxis hF hDrop ax ax' hpx).symm
  by_cases hpy : p ∈ ax.yAxis.l
  · rw [hmap.2 ⟨p, hpy⟩]
    exact (axisExtensionFun_of_mem_yAxis hF hDrop ax ax' hpy).symm
  obtain ⟨sx, sy, hp_q⟩ := not_mem_axes_iff_quadrant hF ax hpx hpy
  set ux := signedDirPt hL hB ax.xAxis sx
  set uy := signedDirPt hL hB ax.yAxis sy
  set ux' := signedDirPt hL hB ax'.xAxis sx
  set uy' := signedDirPt hL hB ax'.yAxis sy
  have hux_ne : ux.1 ≠ ax.origin := signedDirPt_ne_origin hL hB ax.xAxis sx
  have huy_ne : uy.1 ≠ ax.origin := by
    rw [AxisSystem.origin_def, ax.origin_eq]; exact signedDirPt_ne_origin hL hB ax.yAxis sy
  have hux'_ne : ux'.1 ≠ ax'.origin := signedDirPt_ne_origin hL hB ax'.xAxis sx
  have huy'_ne : uy'.1 ≠ ax'.origin := by
    rw [AxisSystem.origin_def, ax'.origin_eq]; exact signedDirPt_ne_origin hL hB ax'.yAxis sy
  have hφo : φ ax.origin = ax'.origin := by
    change φ ax.xAxis.origin.1 = ax'.xAxis.origin.1
    rw [hmap.1 ax.xAxis.origin, orderedLineEquiv_origin]
  have hφux_ray : φ ux.1 ∈ ray B ax'.origin ux'.1 \ {ax'.origin} := by
    have heq : φ ux.1 = axisExtensionFun hF hDrop ax ax' ux.1 :=
      (hmap.1 ux).trans (axisExtensionFun_of_mem_xAxis hF hDrop ax ax' ux.2).symm
    obtain ⟨s, hs_in, hs_out⟩ := axisExtensionFun_dir_ray hF hDrop ax ax' ux.2 hux_ne
    have hss : s = sx := by
      by_contra hne
      have hbet : B ux.1 ax.origin (signedDirPt hL hB ax.xAxis s).1 := by
        cases sx <;> cases s
        · exact absurd rfl hne
        · exact hB.symm (negRayPt_between hB ax.xAxis (hL := hL))
        · exact negRayPt_between hB ax.xAxis (hL := hL)
        · exact absurd rfl hne
      exact not_between_left_of_mem_openRay hB hs_in hbet
    subst hss
    rwa [heq]
  have hφuy_ray : φ uy.1 ∈ ray B ax'.origin uy'.1 \ {ax'.origin} := by
    have heq : φ uy.1 = axisExtensionFun hF hDrop ax ax' uy.1 :=
      (hmap.2 uy).trans (axisExtensionFun_of_mem_yAxis hF hDrop ax ax' uy.2).symm
    obtain ⟨s, hs_in, hs_out⟩ := axisExtensionFun_dir_ray_y hF hDrop ax ax' uy.2 huy_ne
    have hss : s = sy := by
      by_contra hne
      have hbet : B uy.1 ax.origin (signedDirPt hL hB ax.yAxis s).1 := by
        rw [AxisSystem.origin_def, ax.origin_eq]
        cases sy <;> cases s
        · exact absurd rfl hne
        · exact hB.symm (negRayPt_between hB ax.yAxis (hL := hL))
        · exact negRayPt_between hB ax.yAxis (hL := hL)
        · exact absurd rfl hne
      exact not_between_left_of_mem_openRay hB hs_in hbet
    subst hss
    rwa [heq]
  have hl_φx : lTh ax'.origin (φ ux.1) = lTh ax'.origin ux'.1 :=
    (eq_lineThrough_of_mem hL (Ne.symm hφux_ray.2) (lMem hL hux'_ne.symm) (lLeft ax'.origin ux'.1)
      (hB.ray_subset_lineThrough hL ax'.origin ux'.1 hux'_ne.symm hφux_ray.1)).symm
  have hl_φy : lTh ax'.origin (φ uy.1) = lTh ax'.origin uy'.1 :=
    (eq_lineThrough_of_mem hL (Ne.symm hφuy_ray.2) (lMem hL huy'_ne.symm) (lLeft ax'.origin uy'.1)
      (hB.ray_subset_lineThrough hL ax'.origin uy'.1 huy'_ne.symm hφuy_ray.1)).symm
  have hφp_q : φ p ∈ angleInterior L B ux'.1 ax'.origin uy'.1 := by
    have hss₁ : SameSide L B (lTh ax'.origin ux'.1) (φ p) (φ uy.1) := by
      have h := (φ.preserves_sameSide hF (lTh ax.origin ux.1) p uy.1).mp hp_q.1
      rwa [φ.lineThrough_image hF hux_ne.symm, hφo, hl_φx] at h
    have hss₂ : SameSide L B (lTh ax'.origin uy'.1) (φ p) (φ ux.1) := by
      have h := (φ.preserves_sameSide hF (lTh ax.origin uy.1) p ux.1).mp hp_q.2
      rwa [φ.lineThrough_image hF huy_ne.symm, hφo, hl_φy] at h
    exact ⟨hss₁.trans hB hF.planeSep
        ((SameSide.of_mem_openRay hL hB (lMem hL hux'_ne.symm) (lLeft ax'.origin ux'.1)
          (fun h ↦ (quadrant_rightAngle hF ax' sx sy).not_areCollinear
            ((areCollinear_iff_mem_lineThrough hL hux'_ne.symm uy'.1).mpr h).perm₁₂)
          hφuy_ray).symm hB),
      hss₂.trans hB hF.planeSep
        ((SameSide.of_mem_openRay hL hB (lMem hL huy'_ne.symm) (lLeft ax'.origin uy'.1)
          (fun h ↦ (quadrant_rightAngle hF ax' sx sy).not_areCollinear
            ((areCollinear_iff_mem_lineThrough hL huy'_ne.symm ux'.1).mpr h).perm₁₂.perm₁₃)
          hφux_ray).symm hB)⟩
  have hφp_ang : AngleCong L B cong ux'.1 ax'.origin (φ p) ux.1 ax.origin p := by
    have haop := (properAngle_of_mem_angleInterior hL
      (quadrant_rightAngle hF ax sx sy).not_areCollinear hp_q).1
    have h1 : AngleCong L B cong (φ ux.1) ax'.origin (φ p) ux.1 ax.origin p :=
      AngleCong.of_sss hF
        (fun hcol ↦ haop ((φ.preserves_areCollinear hF ux.1 ax.origin p).mpr (hφo ▸ hcol)))
        haop
        (hC.symm (hφo ▸ φ.cong_apply ax.origin ux.1))
        (hC.symm (hφo ▸ φ.cong_apply ax.origin p))
        (hC.symm (φ.cong_apply ux.1 p))
    have hray_eq := (hB.ray_eq_of_mem hL hux'_ne.symm hφux_ray).symm
    have hnc' := isProperAngle_of_ray_eq hL hB h1.1 hux'_ne.symm
      (ne₂₃_of_not_areCollinear hL h1.1) hray_eq rfl
    exact h1.of_ray_eq hnc' haop hray_eq rfl rfl rfl
  have hq_uniq := quadrantImagePt_unique hF hDrop
    (quadrant_rightAngle hF ax sx sy).not_areCollinear
    (quadrant_rightAngle hF ax' sx sy).not_areCollinear hp_q hφp_q
    (hφo ▸ φ.cong_apply ax.origin p) hφp_ang
  have hq_spec := quadrantImagePt_unique hF hDrop
    (quadrant_rightAngle hF ax sx sy).not_areCollinear
    (quadrant_rightAngle hF ax' sx sy).not_areCollinear hp_q
    (axisExtensionFun_quadrant hF hDrop ax ax' hp_q).1
    (axisExtensionFun_quadrant hF hDrop ax ax' hp_q).2.1
    (axisExtensionFun_quadrant hF hDrop ax ax' hp_q).2.2.1
  exact hq_uniq.trans hq_spec.symm

/-- **Proposition 1** (`Eucl.tex` Section 8, lines 616--622): the subset of $T \times T$ realized
as rectilinear coordinates of points is independent of the system of axes. -/
theorem proposition1_rectilinearCoords_range_independent (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) (ol₀ : OrderedLine L B)
    (ax ax' : AxisSystem L B cong) :
    Set.range (rectilinearCoords hF hDrop ol₀ ax) =
      Set.range (rectilinearCoords hF hDrop ol₀ ax') := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  let φ : RigidMotion cong :=
    ⟨axisExtensionEquiv hF hDrop ax ax', axisExtensionFun_cong hF hDrop ax ax'⟩
  have hcoord : ∀ p : P,
      rectilinearCoords hF hDrop ol₀ ax' (φ p) = rectilinearCoords hF hDrop ol₀ ax p := by
    intro p
    have hfoot_x : perpFoot hF hDrop ax'.xAxis.mem_lines (φ p) =
        orderedLineEquiv hL hB hC ax.xAxis ax'.xAxis
          (perpFoot hF hDrop ax.xAxis.mem_lines p) := by
      set fx := perpFoot hF hDrop ax.xAxis.mem_lines p
      set fx' := orderedLineEquiv hL hB hC ax.xAxis ax'.xAxis fx
      have hφfx : φ fx.1 = fx'.1 := axisExtensionFun_of_mem_xAxis hF hDrop ax ax' fx.2
      apply perpFoot_eq_of_perp hF hDrop ax'.xAxis.mem_lines fx'.2
      by_cases hpx : p ∈ ax.xAxis.l
      · left
        have hfx : fx = ⟨p, hpx⟩ := perpFoot_of_mem hF hDrop ax.xAxis.mem_lines hpx
        have hfx_val : fx.1 = p := congrArg Subtype.val hfx
        rw [← hφfx, hfx_val]
      · right
        intro x hx hxne
        let y : ax.xAxis.l := (orderedLineEquiv hL hB hC ax.xAxis ax'.xAxis).symm ⟨x, hx⟩
        have hφy : φ y.1 = x :=
          (axisExtensionFun_of_mem_xAxis hF hDrop ax ax' y.2).trans
            (congrArg Subtype.val
              ((orderedLineEquiv hL hB hC ax.xAxis ax'.xAxis).apply_symm_apply ⟨x, hx⟩))
        have hy_ne : y.1 ≠ fx.1 := fun heq ↦ hxne (hφy.symm.trans ((congrArg φ heq).trans hφfx))
        have hrt := perpFoot_spec_of_notMem hF hDrop ax.xAxis.mem_lines hpx y.1 y.2 hy_ne
        have hrt' := (φ.preserves_isRightAngle hF p fx.1 y.1).mp hrt
        rwa [hφfx, hφy] at hrt'
    have hfoot_y : perpFoot hF hDrop ax'.yAxis.mem_lines (φ p) =
        orderedLineEquiv hL hB hC ax.yAxis ax'.yAxis
          (perpFoot hF hDrop ax.yAxis.mem_lines p) := by
      set fy := perpFoot hF hDrop ax.yAxis.mem_lines p
      set fy' := orderedLineEquiv hL hB hC ax.yAxis ax'.yAxis fy
      have hφfy : φ fy.1 = fy'.1 := axisExtensionFun_of_mem_yAxis hF hDrop ax ax' fy.2
      apply perpFoot_eq_of_perp hF hDrop ax'.yAxis.mem_lines fy'.2
      by_cases hpy : p ∈ ax.yAxis.l
      · left
        have hfy : fy = ⟨p, hpy⟩ := perpFoot_of_mem hF hDrop ax.yAxis.mem_lines hpy
        have hfy_val : fy.1 = p := congrArg Subtype.val hfy
        rw [← hφfy, hfy_val]
      · right
        intro y hy hyne
        let x : ax.yAxis.l := (orderedLineEquiv hL hB hC ax.yAxis ax'.yAxis).symm ⟨y, hy⟩
        have hφx : φ x.1 = y :=
          (axisExtensionFun_of_mem_yAxis hF hDrop ax ax' x.2).trans
            (congrArg Subtype.val
              ((orderedLineEquiv hL hB hC ax.yAxis ax'.yAxis).apply_symm_apply ⟨y, hy⟩))
        have hx_ne : x.1 ≠ fy.1 := fun heq ↦ hyne (hφx.symm.trans ((congrArg φ heq).trans hφfy))
        have hrt := perpFoot_spec_of_notMem hF hDrop ax.yAxis.mem_lines hpy x.1 x.2 hx_ne
        have hrt' := (φ.preserves_isRightAngle hF p fy.1 x.1).mp hrt
        rwa [hφfy, hφx] at hrt'
    simp only [rectilinearCoords_def, hfoot_x, hfoot_y, orderedLineCoord_orderedLineEquiv]
  ext c
  simp only [Set.mem_range]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨φ p, (hcoord p).trans hp⟩, fun ⟨p', hp'⟩ ↦ ?_⟩
  obtain ⟨p, rfl⟩ := φ.toEquiv.surjective p'
  exact ⟨p, (hcoord p).symm.trans hp'⟩

end Theorem5AndProposition1

end Papers.arxiv_2501_17406
