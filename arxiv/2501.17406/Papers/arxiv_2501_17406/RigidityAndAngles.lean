module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M Johnson, "An analysis of Euclid's
   geometrical foundations", arXiv:2501.17406, https://arxiv.org/abs/2501.17406. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2501_17406.LineTransport
public import Papers.arxiv_2501_17406.RightAngles

/-!
# Triangle Rigidity, Perpendicular Feet, Angle Congruence, and Angle Order

This module formalizes the first part of Section 7 (`Rigidity and angle measure`,
`arXiv:2501.17406`, `Eucl.tex` lines 519--559) under standard Lean axioms: unique circle
centers (`circle_center_unique`), Theorem 3 / Euclid Prop. I.7 (`theorem3_same_side_rigidity`),
uniqueness of dropped perpendicular feet (`existsUnique_perp_foot`), Theorem 4 (`SideIndex`,
`sideLine`, `SideLinePoint`, `triangleSideTransport`, `theorem4_triangle_side_lines_cong`), Euclid
Props. I.4 and I.5 (`euclid_I_4_sas`, `euclid_I_5_isosceles`), angle congruence (`IsProperAngle`,
`AngleCong`, `angleCong_iff_forall_rays`, `existsUnique_angle_ray_on_side`), and the ordered
quotient of proper angles with partial addition, subtraction, and supplements (`ProperAngle`,
`AngleClass`, `AngleLt`, `AngleLe`, `IsAngleSum`, `existsUnique_angle_sub`, `rightAngleClass`,
`supplement`, `angleAdd`).

## Main declarations

- `circle_center_unique`, `theorem3_same_side_rigidity`, `existsUnique_perp_foot`.
- `SideIndex`, `sideLine`, `SideLinePoint`, `triangleSideTransport`,
  `theorem4_triangle_side_lines_cong`.
- `IsProperAngle`, `AngleCong`, `angleCong_iff_forall_rays`, `euclid_I_4_sas`,
  `euclid_I_5_isosceles`, `existsUnique_angle_ray_on_side`.
- `ProperAngle`, `AngleClass`, `AngleLt`, `AngleLe`, `IsAngleSum`, `existsUnique_angle_sub`,
  `rightAngleClass`, `IsSupplement`, `supplement`, `exists_angle_add`, `angleAdd`.

## Source correspondence

- `Eucl.tex` (`arXiv:2501.17406`, Section 7, lines 519--559):
  - Theorem 3 (Euclid Prop. I.7): `theorem3_same_side_rigidity`.
  - Uniqueness of perpendicular feet: `existsUnique_perp_foot`.
  - Theorem 4: `SideIndex`, `sideLine`, `SideLinePoint`, `triangleSideTransport`,
    `theorem4_triangle_side_lines_cong`.
  - Angle congruence, SAS (Prop. I.4), isosceles triangles (Prop. I.5), and ordered congruence
    classes of proper angles with partial sum/difference and supplements: `AngleCong`,
    `angleCong_iff_forall_rays`, `euclid_I_4_sas`, `euclid_I_5_isosceles`,
    `existsUnique_angle_ray_on_side`, `AngleClass`, `AngleLt`, `IsAngleSum`,
    `existsUnique_angle_sub`, `rightAngleClass`, `supplement`, `exists_angle_add`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2501_17406
open BirkhoffGeometry
section RigidityAndPerpendiculars
variable {P : Type*} {L : Set (Set P)} {B : P → P → P → Prop} {cong : P → P → P → P → Prop}
local notation "lTh" => lineThrough L
local notation "lLeft" => mem_lineThrough_left L
local notation "lRight" => mem_lineThrough_right L
local notation "lComm" => lineThrough_comm L
local notation "lMem" => lineThrough_mem
local notation "exRay" => SegmentCongruenceAxioms.existsUnique_ray
private lemma raySub (hB : BetweennessAxioms L B) (hL : IsIncidenceGeometry L) (o a : P)
    (hoa : o ≠ a) : ray B o a ⊆ lineThrough L o a := hB.ray_subset_lineThrough hL o a hoa
private lemma rayEq (hB : BetweennessAxioms L B) (hL : IsIncidenceGeometry L) {o a b : P}
    (hoa : o ≠ a) (hb : b ∈ ray B o a \ {o}) : ray B o b = ray B o a := hB.ray_eq_of_mem hL hoa hb
private abbrev n12 (hL : IsIncidenceGeometry L) := @ne₁₂_of_not_areCollinear _ L hL
private abbrev n23 (hL : IsIncidenceGeometry L) := @ne₂₃_of_not_areCollinear _ L hL
private abbrev n13 (hL : IsIncidenceGeometry L) := @ne₁₃_of_not_areCollinear _ L hL
private abbrev colMem (hL : IsIncidenceGeometry L) := @areCollinear_iff_mem_lineThrough _ L hL
private lemma not_mem_lineThrough_of_not_collinear (hL : IsIncidenceGeometry L) {a b c : P}
    (hnc : ¬ AreCollinear L a b c) : c ∉ lTh a b := fun hc ↦ hnc ((colMem hL (n12 hL hnc) c).mpr hc)
private lemma eq_lineThrough_of_mem_left (hL : IsIncidenceGeometry L) {o a b : P}
    (hoa : o ≠ a) (hob : o ≠ b) (hb : b ∈ lTh o a) : lTh o b = lTh o a :=
  (eq_lineThrough_of_mem hL hob (lMem hL hoa) (lLeft o a) hb).symm
private lemma target_mem_openRay (B : P → P → P → Prop) {o a : P} (hoa : o ≠ a) :
    a ∈ ray B o a \ {o} := ⟨target_mem_ray B o a, hoa.symm⟩
private lemma lineThrough_eq_of_between (hL : IsIncidenceGeometry L)
    (hB : BetweennessAxioms L B) {a b c : P} (h : B a b c) :
    lTh a b = lTh a c ∧ lTh b c = lTh a c := by
  have hac := hB.ne₁₃ h; have hb := (colMem hL hac b).mp (hB.areCollinear h).perm₂₃
  exact ⟨(eq_lineThrough_of_mem hL (hB.ne₁₂ h) (lMem hL hac) (lLeft a c) hb).symm,
    (eq_lineThrough_of_mem hL (hB.ne₂₃ h) (lMem hL hac) hb (lRight a c)).symm⟩
section WithFoundation
variable (hF : EuclidFoundation L B cong)
include hF
local notation "ltPt" => lineTransport hF.incidence hF.betweenness hF.congruence
local notation "ltCong" => lineTransport_cong hF.incidence hF.betweenness hF.congruence
local notation "ltLeft" => lineTransport_left hF.incidence hF.betweenness hF.congruence
local notation "ltRight" => lineTransport_right hF.incidence hF.betweenness hF.congruence
local notation "ltEq" => lineTransportEquiv hF.incidence hF.betweenness hF.congruence
local notation "ltBet" => lineTransportEquiv_between_iff hF.incidence hF.betweenness hF.congruence
private lemma lineTransport_between {a b a' b' x y z : P} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hcong : cong a b a' b') (hx : x ∈ lTh a b) (hy : y ∈ lTh a b) (hz : z ∈ lTh a b)
    (hbet : B x y z) : B (ltPt hab ha'b' hcong ⟨x, hx⟩).1 (ltPt hab ha'b' hcong ⟨y, hy⟩).1
      (ltPt hab ha'b' hcong ⟨z, hz⟩).1 := (ltBet hab ha'b' hcong ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩).mp hbet
private lemma lt_left_pt {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b') (hcong : cong a b a' b') :
    (ltPt hab ha'b' hcong ⟨a, lLeft a b⟩).1 = a' := congrArg Subtype.val (ltLeft hab ha'b' hcong)
private lemma lt_right_pt {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b') (hcong : cong a b a' b') :
    (ltPt hab ha'b' hcong ⟨b, lRight a b⟩).1 = b' := congrArg Subtype.val (ltRight hab ha'b' hcong)
private lemma lt_cong_left_pt {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hcong : cong a b a' b') (x : lTh a b) : cong a' (ltPt hab ha'b' hcong x).1 a x.1 := by
  have h := ltCong hab ha'b' hcong ⟨a, lLeft a b⟩ x; rwa [lt_left_pt hF hab ha'b' hcong] at h
private lemma lt_cong_right_pt {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hcong : cong a b a' b') (x : lTh a b) : cong b' (ltPt hab ha'b' hcong x).1 b x.1 := by
  have h := ltCong hab ha'b' hcong ⟨b, lRight a b⟩ x; rwa [lt_right_pt hF hab ha'b' hcong] at h
private lemma perp_rightAngle_at {l₁ l₂ : Set P} (hperp : ArePerpLines L B cong l₁ l₂)
    {f x y : P} (hfl₁ : f ∈ l₁) (hfl₂ : f ∈ l₂) (hxl₁ : x ∈ l₁) (hxf : x ≠ f)
    (hyl₂ : y ∈ l₂) (hyf : y ≠ f) : IsRightAngle L B cong x f y := by
  have ⟨hl₁, hl₂, m, hm, hrt⟩ := hperp; rw [subsingleton_inter_of_mem_ne hF.incidence hl₁ hl₂
    (ArePerpLines.ne hF.incidence hF.betweenness hF.planeSep hperp) hm ⟨hfl₁, hfl₂⟩] at hrt
  exact hrt x ⟨hxl₁, hxf⟩ y ⟨hyl₂, hyf⟩
private lemma exists_ne_mem_line {l : Set P} (hl : l ∈ L) (m : P) : ∃ p ∈ l, p ≠ m := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep
  obtain ⟨H₁, H₂, hp⟩ := hPS l hl; obtain ⟨u, hu⟩ := hp.nonempty_left
  obtain ⟨v, hv⟩ := hp.nonempty_right
  have huv : u ≠ v := fun h ↦ Set.disjoint_left.mp hp.disjoint hu (h ▸ hv)
  by_cases hm_uv : m ∈ lTh u v
  · obtain ⟨w, hw_uv⟩ := hL.exists_notMem_of_mem (lMem hL huv); by_cases hwl : w ∈ l
    · exact ⟨w, hwl, fun h ↦ hw_uv (h ▸ hm_uv)⟩
    · rcases (show w ∈ H₁ ∪ H₂ by rw [hp.union_eq]; exact hwl) with hw1 | hw2
      · obtain ⟨z, hzwv, hzl⟩ := hp.cross_line hw1 hv
        exact ⟨z, hzl, fun h ↦ hw_uv ((eq_lineThrough_of_mem hL (hB.ne₂₃ hzwv) (lMem hL huv)
          (h ▸ hm_uv) (lRight u v)).symm ▸ (lineThrough_eq_of_between hL hB hzwv).2.symm ▸
          lLeft w v)⟩
      · obtain ⟨z, hzuw, hzl⟩ := hp.cross_line hu hw2
        exact ⟨z, hzl, fun h ↦ hw_uv ((eq_lineThrough_of_mem hL (hB.ne₁₂ hzuw) (lMem hL huv)
          (lLeft u v) (h ▸ hm_uv)).symm ▸ (lineThrough_eq_of_between hL hB hzuw).1.symm ▸
          lRight u w)⟩
  · obtain ⟨z, hzuv, hzl⟩ := hp.cross_line hu hv
    exact ⟨z, hzl, fun h ↦ hm_uv (h ▸ (colMem hL huv z).mp (hB.areCollinear hzuv).perm₂₃)⟩
private lemma ne_of_lineThrough_mem {b c : P} (hl : lTh b c ∈ L) : b ≠ c := by
  let hL := hF.incidence; rintro rfl; obtain ⟨p, hp, hpb⟩ := exists_ne_mem_line hF hl b
  obtain ⟨q, hq⟩ := hL.exists_notMem_of_mem (lMem hL hpb)
  have hqb : q ≠ b := fun h ↦ hq (h ▸ lRight p b)
  exact hq ((eq_lineThrough_of_mem hL hpb (lMem hL hqb.symm)
    (mem_lineThrough_iff.mp hp (lTh b q) (lMem hL hqb.symm) (lLeft b q) (lLeft b q))
    (lLeft b q)).symm ▸ lRight b q)
/-- Two coinciding non-degenerate circles have the same center (`Eucl.tex` Section 6/7). -/
theorem circle_center_unique {o₁ r₁ o₂ r₂ : P}
    (hr₁ : o₁ ≠ r₁) (heq : circle cong o₁ r₁ = circle cong o₂ r₂) : o₁ = o₂ := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  obtain ⟨q₀, hr₁o₁q₀⟩ := hB.exists_extend hr₁.symm
  obtain ⟨q, ⟨hq_r, hq_c₁⟩, _⟩ := exRay hC (hB.ne₂₃ hr₁o₁q₀) hr₁; have hr₁o₁q : B r₁ o₁ q := by
    rcases hq_r.1 with rfl | rfl | h1 | h2; exacts [absurd rfl hq_r.2, hr₁o₁q₀,
      hB.symm (hB.trans_inner_right (hB.symm h1) (hB.symm hr₁o₁q₀)),
      hB.trans_of_between_left hr₁o₁q₀ h2]
  obtain ⟨s, hs⟩ := hL.exists_notMem_of_mem (lMem hL hr₁)
  have ho₁s : o₁ ≠ s := fun h ↦ hs (h ▸ lLeft o₁ r₁)
  obtain ⟨r, ⟨hr_r, hr_c₁⟩, _⟩ := exRay hC ho₁s hr₁
  have hr_not_l : r ∉ lTh o₁ r₁ := fun hrl ↦ hs <|
    ((eq_lineThrough_of_mem_left hL ho₁s (Ne.symm hr_r.2)
      (raySub hB hL o₁ s ho₁s hr_r.1)).symm.trans
      (eq_lineThrough_of_mem_left hL hr₁ (Ne.symm hr_r.2) hrl)) ▸ lRight o₁ s
  have hr₁q := hB.ne₁₃ hr₁o₁q; have hnc_r₁qr : ¬ AreCollinear L r₁ q r := fun hcol ↦ hr_not_l <|
    ((lineThrough_eq_of_between hL hB hr₁o₁q).1.symm.trans (lComm r₁ o₁)) ▸
      (colMem hL hr₁q r).mp hcol
  have hqr := n23 hL hnc_r₁qr; obtain ⟨m₁, hm₁_pq, hm₁_cong⟩ := hF.midpoints hr₁q
  obtain ⟨m₂, hm₂_qr, hm₂_cong⟩ := hF.midpoints hqr
  have hm₁_on_pq := (colMem hL hr₁q m₁).mp (hB.areCollinear hm₁_pq).perm₂₃
  have hm₂_on_qr := (colMem hL hqr m₂).mp (hB.areCollinear hm₂_qr).perm₂₃
  obtain ⟨perp₁, ⟨hm₁_p₁, hperp₁⟩, _⟩ :=
    corollary1_existsUnique_perp_line hF (lMem hL hr₁q) hm₁_on_pq
  obtain ⟨perp₂, ⟨hm₂_p₂, hperp₂⟩, _⟩ :=
    corollary1_existsUnique_perp_line hF (lMem hL hqr) hm₂_on_qr
  have hne_perp : perp₁ ≠ perp₂ := fun heq_perp ↦ by
    have hne_lines : lTh r₁ q ≠ lTh q r :=
      fun h ↦ hnc_r₁qr ((colMem hL hr₁q r).mpr (h ▸ lRight q r))
    have hm₁_q := hB.ne₂₃ hm₁_pq; have hm₂_q := (hB.ne₁₂ hm₂_qr).symm
    have hm₁_m₂ : m₁ ≠ m₂ := fun h ↦ hm₁_q (subsingleton_inter_of_mem_ne hL (lMem hL hr₁q)
      (lMem hL hqr) hne_lines ⟨hm₁_on_pq, h ▸ hm₂_on_qr⟩ ⟨lRight r₁ q, lLeft q r⟩)
    have hnc_qm₁m₂ : ¬ AreCollinear L q m₁ m₂ := fun hcol ↦ hne_lines <|
      (eq_lineThrough_of_mem hL hm₁_q.symm (lMem hL hr₁q) (lRight r₁ q) hm₁_on_pq).trans
        ((eq_lineThrough_of_mem_left hL hm₁_q.symm hm₂_q.symm
          ((colMem hL hm₁_q.symm m₂).mp hcol)).symm.trans
          (eq_lineThrough_of_mem_left hL hqr hm₂_q.symm hm₂_on_qr))
    exact hF.axiomR2 (fun h ↦ hnc_qm₁m₂ h.rot.rot)
      (perp_rightAngle_at hF hperp₁ hm₁_on_pq hm₁_p₁ (lRight r₁ q)
        hm₁_q.symm (heq_perp ▸ hm₂_p₂) hm₁_m₂.symm).symm
      (perp_rightAngle_at hF hperp₂ hm₂_on_qr hm₂_p₂ (lLeft q r)
        hm₂_q.symm (heq_perp ▸ hm₁_p₁) hm₁_m₂).symm
  have hmem_bis : ∀ o rad, cong o r₁ o rad → cong o q o rad → cong o r o rad → o ∈ perp₁ ∩ perp₂ :=
    fun o rad hpr hqr' hrr ↦ ⟨chord_perp_bisector_passes_through_center hF hr₁q
      (hC.trans hpr (hC.symm hqr')) ⟨hm₁_pq, hm₁_cong⟩ hm₁_p₁ hperp₁,
      chord_perp_bisector_passes_through_center hF hqr
        (hC.trans hqr' (hC.symm hrr)) ⟨hm₂_qr, hm₂_cong⟩ hm₂_p₂ hperp₂⟩
  exact subsingleton_inter_of_mem_ne hL hperp₁.2.1 hperp₂.2.1 hne_perp
    (hmem_bis o₁ r₁ (hC.refl o₁ r₁) hq_c₁ hr_c₁) (hmem_bis o₂ r₂
      (by change r₁ ∈ circle cong o₂ r₂; rw [← heq]; exact hC.refl o₁ r₁)
      (by change q ∈ circle cong o₂ r₂; rw [← heq]; exact hq_c₁)
      (by change r ∈ circle cong o₂ r₂; rw [← heq]; exact hr_c₁))
/-- **Theorem 3** (`Eucl.tex` Section 7, Euclid Prop. I.7): if `a b ≅ a' b`, `a c ≅ a' c`, and `a`
and `a'` lie on the same side of `lineThrough L b c`, then `a' = a`. -/
theorem theorem3_same_side_rigidity {a a' b c : P} (hab : cong a b a' b) (hac : cong a c a' c)
    (hss : SameSide L B (lineThrough L b c) a a') : a' = a := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep; let hC := hF.congruence
  by_contra hne; have ha_bc := hss.2.1; have hbc := ne_of_lineThrough_mem hF hss.1
  have hab_ne : b ≠ a := fun h ↦ ha_bc (h ▸ lLeft b c)
  obtain ⟨s, habs⟩ := hB.exists_extend hab_ne.symm; have hs_bc : s ∉ lTh b c := fun hs_in ↦ ha_bc <|
    (eq_lineThrough_of_mem_left hL hbc (hB.ne₂₃ habs) hs_in).symm ▸
      (lineThrough_eq_of_between hL hB habs).2.symm ▸
      (lineThrough_eq_of_between hL hB habs).1 ▸ lLeft a b
  obtain ⟨d, hss_ds, hbd, hcd⟩ := hF.axiomT (fun hcol ↦ ha_bc ((colMem hL hbc a).mp hcol))
    (hC.refl b c) hs_bc
  have hopp_ad := (hss_ds.trans_oppositeSide hB hPS
    (OppositeSide.symm hB ⟨hss.1, ha_bc, hs_bc, b, lLeft b c, habs⟩)).symm hB
  have hcirc_eq : circle cong b a = circle cong c a := by
    by_contra hcirc_ne
    rcases corollary2_circles_inter_at_most_two hF hcirc_ne a a' d (hC.refl b a) (hC.refl c a)
      (hC.cong_comm (hC.symm hab)) (hC.cong_comm (hC.symm hac)) hbd hcd with h1 | h2 | h3
    exacts [hne h1.symm, let ⟨_, _, _, z, _, hazd⟩ := hopp_ad; hB.ne₁₃ hazd h2,
      let ⟨_, _, _, z, _, ha'zd⟩ := (hss.symm hB).trans_oppositeSide hB hPS hopp_ad
      hB.ne₁₃ ha'zd h3]
  exact hbc (circle_center_unique hF hab_ne hcirc_eq)
/-- **Uniqueness of dropped perpendicular foot** (`Eucl.tex` Section 7). -/
theorem existsUnique_perp_foot (hDrop : HasDropPerpendicular L B cong) {l : Set P} (hl : l ∈ L)
    {p : P} (hp : p ∉ l) : ∃! f : P, f ∈ l ∧ ∀ x ∈ l, x ≠ f → IsRightAngle L B cong p f x := by
  obtain ⟨f, hfl, hrt_f⟩ := hDrop hl hp; refine ⟨f, ⟨hfl, hrt_f⟩, fun f' ⟨hf'l, hrt_f'⟩ ↦ ?_⟩
  by_contra hne; have hrt₁ := hrt_f f' hf'l hne; have hrt₂ := hrt_f' f hfl (Ne.symm hne)
  exact hF.axiomR2 (fun h ↦ hrt₁.not_areCollinear h.rot.rot) hrt₁.symm hrt₂.symm
end WithFoundation
/-- Index identifying one of the three sides (`AB`, `BC`, or `CA`) of a triangle `△abc`. -/
inductive SideIndex : Type | ab | bc | ca deriving DecidableEq, Repr
/-- The line formed by the `i`-th side of triangle `△abc`. -/
def sideLine (L : Set (Set P)) (a b c : P) : SideIndex → Set P
  | .ab => lineThrough L a b | .bc => lineThrough L b c | .ca => lineThrough L c a
/-- A point lying on one of the three side-lines of triangle `△abc`. -/
structure SideLinePoint (L : Set (Set P)) (a b c : P) where
  /-- Which side-line of triangle `△abc` contains the point. -/
  side : SideIndex
  /-- The underlying point in the plane. -/
  pt : P
  /-- Proof that `pt` lies on `sideLine L a b c side`. -/
  mem : pt ∈ sideLine L a b c side
/-- Canonical transport of points along the three side-lines of `△abc` to `△a'b'c'`. -/
noncomputable def triangleSideTransport (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b c a' b' c' : P} (hnc : ¬ AreCollinear L a b c)
    (hnc' : ¬ AreCollinear L a' b' c') (hab : cong a b a' b') (hbc : cong b c b' c')
    (hca : cong c a c' a') : SideLinePoint L a b c → SideLinePoint L a' b' c'
  | ⟨.ab, x, hx⟩ =>
      ⟨.ab, (lineTransport hL hB hC (ne₁₂_of_not_areCollinear hL hnc)
          (ne₁₂_of_not_areCollinear hL hnc') hab ⟨x, hx⟩).1,
        (lineTransport hL hB hC (ne₁₂_of_not_areCollinear hL hnc)
          (ne₁₂_of_not_areCollinear hL hnc') hab ⟨x, hx⟩).2⟩
  | ⟨.bc, x, hx⟩ =>
      ⟨.bc, (lineTransport hL hB hC (ne₂₃_of_not_areCollinear hL hnc)
          (ne₂₃_of_not_areCollinear hL hnc') hbc ⟨x, hx⟩).1,
        (lineTransport hL hB hC (ne₂₃_of_not_areCollinear hL hnc)
          (ne₂₃_of_not_areCollinear hL hnc') hbc ⟨x, hx⟩).2⟩
  | ⟨.ca, x, hx⟩ =>
      ⟨.ca, (lineTransport hL hB hC (ne₁₃_of_not_areCollinear hL hnc).symm
          (ne₁₃_of_not_areCollinear hL hnc').symm hca ⟨x, hx⟩).1,
        (lineTransport hL hB hC (ne₁₃_of_not_areCollinear hL hnc).symm
          (ne₁₃_of_not_areCollinear hL hnc').symm hca ⟨x, hx⟩).2⟩
section Theorem4
variable (hF : EuclidFoundation L B cong) (hDrop : HasDropPerpendicular L B cong)
include hF hDrop
local notation "ltPt" => lineTransport hF.incidence hF.betweenness hF.congruence
local notation "ltCong" => lineTransport_cong hF.incidence hF.betweenness hF.congruence
local notation "ltLeft" => lineTransport_left hF.incidence hF.betweenness hF.congruence
local notation "ltEq" => lineTransportEquiv hF.incidence hF.betweenness hF.congruence
private lemma vertex_to_opp_side_cong {a b c a' b' c' : P}
    (hnc : ¬ AreCollinear L a b c) (hnc' : ¬ AreCollinear L a' b' c')
    (hab : cong a b a' b') (hbc : cong b c b' c') (hca : cong c a c' a') (e : lTh b c) :
    cong a' (ltPt (n23 hF.incidence hnc) (n23 hF.incidence hnc') hbc e).1 a e.1 := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep; let hC := hF.congruence
  have hbc_ne := n23 hL hnc; have hb'c'_ne := n23 hL hnc'; have hl' := lMem hL hb'c'_ne
  have ha_l := not_mem_lineThrough_of_not_collinear hL (fun h ↦ hnc h.rot.rot)
  obtain ⟨f, hfl, hrt_f⟩ := hDrop (lMem hL hbc_ne) ha_l
  let φ := ltPt hbc_ne hb'c'_ne hbc; let f' := φ ⟨f, hfl⟩
  obtain ⟨u', _, s', hu'l', _, hss_s'a', hpair'⟩ := exists_pairedRightAngles hF hl' f'.2
    (not_mem_lineThrough_of_not_collinear hL (fun h ↦ hnc' h.rot.rot))
  have hs'_l' := hss_s'a'.2.1; have hf's' : f'.1 ≠ s' := fun h ↦ hs'_l' (h ▸ f'.2)
  obtain ⟨aStar, ⟨haStar_r, hf'aStar⟩, _⟩ := exRay hC hf's' (fun (h : a = f) ↦ ha_l (h ▸ hfl))
  have hrt_aStar : ∀ y ∈ lTh b' c', y ≠ f'.1 → IsRightAngle L B cong aStar f'.1 y :=
    fun y hyl' hyf' ↦ (perp_rightAngle_at hF
      ((arePerpLines_iff_exists_rightAngle hF hl' (lMem hL hf's') f'.2 (lLeft f'.1 s')).mpr
        ⟨u', ⟨hu'l', hB.ne₁₂ hpair'.1⟩, s', ⟨lRight f'.1 s', hf's'.symm⟩,
          hpair'.isRightAngle_left hL hB⟩)
      f'.2 (lLeft f'.1 s') hyl' hyf' (raySub hB hL f'.1 s' hf's' haStar_r.1) haStar_r.2).symm
  have h_all : ∀ x : lTh b c, cong aStar (φ x).1 a x.1 := fun x ↦ by
    by_cases hxf : x.1 = f
    · rw [hxf, congrArg (fun u : lTh b' c' ↦ u.1) (congrArg φ (Subtype.ext hxf : x = ⟨f, hfl⟩))]
      exact hC.trans (hC.swap_left aStar f'.1) hf'aStar
    · exact hF.axiomR1 (hrt_aStar (φ x).1 (φ x).2 (fun h ↦ hxf (congrArg Subtype.val
          ((ltEq hbc_ne hb'c'_ne hbc).injective (Subtype.ext h)))))
        (hrt_f x.1 x.2 hxf) (hC.trans hf'aStar (hC.swap_left a f))
        (ltCong hbc_ne hb'c'_ne hbc ⟨f, hfl⟩ x)
  exact (theorem3_same_side_rigidity hF
    (hC.trans (lt_left_pt hF hbc_ne hb'c'_ne hbc ▸ h_all ⟨b, lLeft b c⟩) hab)
    (hC.trans (lt_right_pt hF hbc_ne hb'c'_ne hbc ▸ h_all ⟨c, lRight b c⟩) (hC.cong_comm hca))
    (((SameSide.of_mem_openRay hL hB hl' f'.2 hs'_l' haStar_r).symm hB).trans
      hB hPS hss_s'a')).symm ▸ h_all e
private lemma theorem4_ab_bc {a b c a' b' c' : P} (hnc : ¬ AreCollinear L a b c)
    (hnc' : ¬ AreCollinear L a' b' c') (hab : cong a b a' b') (hbc : cong b c b' c')
    (hca : cong c a c' a') (d : lTh a b) (e : lTh b c) :
    cong (ltPt (n12 hF.incidence hnc) (n12 hF.incidence hnc') hab d).1
      (ltPt (n23 hF.incidence hnc) (n23 hF.incidence hnc') hbc e).1 d.1 e.1 := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  have hab_ne := n12 hL hnc; have ha'b'_ne := n12 hL hnc'
  have hbc_ne := n23 hL hnc; have hb'c'_ne := n23 hL hnc'
  let d' := ltPt hab_ne ha'b'_ne hab d; let e' := ltPt hbc_ne hb'c'_ne hbc e
  change cong d'.1 e'.1 d.1 e.1; by_cases heb : e.1 = b
  · have he'b' : e'.1 = b' := congrArg (fun u : lTh b' c' ↦ u.1)
      ((congrArg (ltPt hbc_ne hb'c'_ne hbc) (Subtype.ext heb : e = ⟨b, lLeft b c⟩)).trans
        (ltLeft hbc_ne hb'c'_ne hbc))
    rw [heb, he'b']; exact hC.cong_comm (lt_cong_right_pt hF hab_ne ha'b'_ne hab d)
  · have he'b' : e'.1 ≠ b' := fun h ↦ heb (congrArg Subtype.val
      ((ltEq hbc_ne hb'c'_ne hbc).injective
        ((Subtype.ext h).trans (ltLeft hbc_ne hb'c'_ne hbc).symm)))
    have hnc_eab : ¬ AreCollinear L e.1 a b := fun hcol ↦ hnc
      ((colMem hL hbc_ne a).mpr ((eq_lineThrough_of_mem hL heb (lMem hL hbc_ne)
        e.2 (lLeft b c)).symm ▸ (colMem hL heb a).mp hcol.perm₂₃)).rot.rot
    have hnc_e'a'b' : ¬ AreCollinear L e'.1 a' b' := fun hcol ↦ hnc'
      ((colMem hL hb'c'_ne a').mpr ((eq_lineThrough_of_mem hL he'b' (lMem hL hb'c'_ne)
        e'.2 (lLeft b' c')).symm ▸ (colMem hL he'b' a').mp hcol.perm₂₃)).rot.rot
    exact hC.cong_comm (vertex_to_opp_side_cong hF hDrop hnc_eab hnc_e'a'b'
      (hC.cong_comm (hC.symm (vertex_to_opp_side_cong hF hDrop hnc hnc' hab hbc hca e)))
      hab (hC.symm (lt_cong_left_pt hF hbc_ne hb'c'_ne hbc e)) d)
/-- **Theorem 4** (`Eucl.tex` Section 7): if `△abc ≅ △a'b'c'`, then `triangleSideTransport`
preserves distances between arbitrary points `d, e` on the side-lines of `△abc`. -/
theorem theorem4_triangle_side_lines_cong {a b c a' b' c' : P} (hnc : ¬ AreCollinear L a b c)
    (hnc' : ¬ AreCollinear L a' b' c') (hab : cong a b a' b') (hbc : cong b c b' c')
    (hca : cong c a c' a') (d e : SideLinePoint L a b c) :
    cong (triangleSideTransport hF.incidence hF.betweenness hF.congruence hnc hnc' hab hbc hca d).pt
      (triangleSideTransport hF.incidence hF.betweenness hF.congruence hnc hnc' hab hbc hca e).pt
      d.pt e.pt := by
  let hC := hF.congruence; rcases d with ⟨sd, xd, hxd⟩; rcases e with ⟨se, xe, hxe⟩
  cases sd <;> cases se <;> dsimp only [sideLine] at hxd hxe
  exacts [ltCong _ _ hab ⟨xd, hxd⟩ ⟨xe, hxe⟩,
    theorem4_ab_bc hF hDrop hnc hnc' hab hbc hca ⟨xd, hxd⟩ ⟨xe, hxe⟩,
    hC.cong_comm (theorem4_ab_bc hF hDrop
      (fun h ↦ hnc h.rot) (fun h ↦ hnc' h.rot) hca hab hbc ⟨xe, hxe⟩ ⟨xd, hxd⟩),
    hC.cong_comm (theorem4_ab_bc hF hDrop hnc hnc' hab hbc hca ⟨xe, hxe⟩ ⟨xd, hxd⟩),
    ltCong _ _ hbc ⟨xd, hxd⟩ ⟨xe, hxe⟩, theorem4_ab_bc hF hDrop
      (fun h ↦ hnc h.rot.rot) (fun h ↦ hnc' h.rot.rot) hbc hca hab ⟨xd, hxd⟩ ⟨xe, hxe⟩,
    theorem4_ab_bc hF hDrop
      (fun h ↦ hnc h.rot) (fun h ↦ hnc' h.rot) hca hab hbc ⟨xd, hxd⟩ ⟨xe, hxe⟩,
    hC.cong_comm (theorem4_ab_bc hF hDrop
      (fun h ↦ hnc h.rot.rot) (fun h ↦ hnc' h.rot.rot) hbc hca hab ⟨xe, hxe⟩ ⟨xd, hxd⟩),
    ltCong _ _ hca ⟨xd, hxd⟩ ⟨xe, hxe⟩]
end Theorem4
end RigidityAndPerpendiculars
section AngleCongruenceAndTransport
variable {P : Type*}
/-- A triple `(a, b, c)` forms a **proper angle** `∠abc` when `a, b, c` are non-collinear. -/
@[expose] def IsProperAngle (L : Set (Set P)) (a b c : P) : Prop := ¬ AreCollinear L a b c
lemma isProperAngle_def (L : Set (Set P)) (a b c : P) :
    IsProperAngle L a b c = (¬ AreCollinear L a b c) := rfl
@[simp, grind =] lemma isProperAngle_iff {L : Set (Set P)} {a b c : P} :
    IsProperAngle L a b c ↔ ¬ AreCollinear L a b c := Iff.rfl
/-- **Angle congruence** (`Eucl.tex` Section 7): two proper angles `∠abc` and `∠a'b'c'` are
congruent if points on their open rays form congruent triangles. -/
@[expose] def AngleCong (L : Set (Set P)) (B : P → P → P → Prop) (cong : P → P → P → P → Prop)
    (a b c a' b' c' : P) : Prop :=
  IsProperAngle L a b c ∧ IsProperAngle L a' b' c' ∧
    ∃ a₁ ∈ ray B b a \ {b}, ∃ c₁ ∈ ray B b c \ {b},
    ∃ a'₁ ∈ ray B b' a' \ {b'}, ∃ c'₁ ∈ ray B b' c' \ {b'},
      cong b' a'₁ b a₁ ∧ cong b' c'₁ b c₁ ∧ cong a'₁ c'₁ a₁ c₁
variable {L : Set (Set P)} {B : P → P → P → Prop} {cong : P → P → P → P → Prop}
local notation "tRay" => target_mem_openRay B
local notation "propAng" => IsProperAngle L
local notation "angCong" => AngleCong L B cong
local notation "lTh" => lineThrough L
local notation "lLeft" => mem_lineThrough_left L
local notation "lRight" => mem_lineThrough_right L
local notation "lComm" => lineThrough_comm L
local notation "lMem" => lineThrough_mem
local notation "exRay" => SegmentCongruenceAxioms.existsUnique_ray
private lemma properAngle_swap {a b c : P} (hnc : propAng a b c) : propAng c b a :=
  fun h ↦ hnc h.perm₁₃
lemma AngleCong.proper_left {a b c a' b' c' : P} (h : angCong a b c a' b' c') : propAng a b c := h.1
lemma AngleCong.proper_right {a b c a' b' c' : P}
    (h : angCong a b c a' b' c') : propAng a' b' c' := h.2.1
private lemma not_areCollinear_of_mem_openRays (hL : IsIncidenceGeometry L)
    (hB : BetweennessAxioms L B) {a b c a₁ c₁ : P} (hnc : ¬ AreCollinear L a b c)
    (ha₁ : a₁ ∈ ray B b a \ {b}) (hc₁ : c₁ ∈ ray B b c \ {b}) : ¬ AreCollinear L a₁ b c₁ := by
  have hba := (n12 hL hnc).symm; have hbc := n23 hL hnc
  have hline_a := eq_lineThrough_of_mem_left hL hba (Ne.symm ha₁.2) (raySub hB hL b a hba ha₁.1)
  have hline_c := eq_lineThrough_of_mem_left hL hbc (Ne.symm hc₁.2) (raySub hB hL b c hbc hc₁.1)
  intro hcol; have hc₁_ba : c₁ ∈ lTh b a := hline_a ▸ (colMem hL (Ne.symm ha₁.2) c₁).mp hcol.perm₁₂
  exact hnc ((colMem hL hba c).mpr ((hline_c.symm.trans
    (eq_lineThrough_of_mem_left hL hba (Ne.symm hc₁.2) hc₁_ba)) ▸ lRight b c)).perm₁₂
local notation "notColRay" => not_areCollinear_of_mem_openRays
/-- Independence of `AngleCong` from the choice of points along the bounding rays (`Eucl.tex`
Section 7, via Theorem 4). -/
theorem angleCong_iff_forall_rays
    (hF : EuclidFoundation L B cong) (hDrop : HasDropPerpendicular L B cong) {a b c a' b' c' : P}
    (hnc : propAng a b c) (hnc' : propAng a' b' c') :
    AngleCong L B cong a b c a' b' c' ↔ ∀ a₂ ∈ ray B b a \ {b}, ∀ c₂ ∈ ray B b c \ {b},
      ∀ a'₂ ∈ ray B b' a' \ {b'}, ∀ c'₂ ∈ ray B b' c' \ {b'},
        cong b' a'₂ b a₂ → cong b' c'₂ b c₂ → cong a'₂ c'₂ a₂ c₂ := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  refine ⟨fun ⟨_, _, a₁, ha₁, c₁, hc₁, a'₁, ha'₁, c'₁, hc'₁, hba₁, hbc₁, hac₁⟩
      a₂ ha₂ c₂ hc₂ a'₂ ha'₂ c'₂ hc'₂ hba₂ hbc₂ ↦ ?_, fun hall ↦ ?_⟩
  · have hnc₁ : ¬ AreCollinear L b a₁ c₁ := fun h ↦ notColRay hL hB hnc ha₁ hc₁ h.perm₁₂
    have hnc'₁ : ¬ AreCollinear L b' a'₁ c'₁ := fun h ↦ notColRay hL hB hnc' ha'₁ hc'₁ h.perm₁₂
    have ha₂_r : a₂ ∈ ray B b a₁ \ {b} := ⟨(rayEq hB hL (n12 hL hnc).symm ha₁) ▸ ha₂.1, ha₂.2⟩
    have hc₂_r : c₂ ∈ ray B b c₁ \ {b} := ⟨(rayEq hB hL (n23 hL hnc) hc₁) ▸ hc₂.1, hc₂.2⟩
    have ha'₂_r : a'₂ ∈ ray B b' a'₁ \ {b'} :=
      ⟨(rayEq hB hL (n12 hL hnc').symm ha'₁) ▸ ha'₂.1, ha'₂.2⟩
    have hc'₂_r : c'₂ ∈ ray B b' c'₁ \ {b'} := ⟨(rayEq hB hL (n23 hL hnc') hc'₁) ▸ hc'₂.1, hc'₂.2⟩
    have ha'₂_in := raySub hB hL b' a'₁ (Ne.symm ha'₁.2) ha'₂_r.1
    have hc'₂_in : c'₂ ∈ lTh c'₁ b' := lComm b' c'₁ ▸ raySub hB hL b' c'₁ (Ne.symm hc'₁.2) hc'₂_r.1
    have ha₂_in := raySub hB hL b a₁ (Ne.symm ha₁.2) ha₂_r.1
    have hc₂_in := raySub hB hL b c₁ (Ne.symm hc₁.2) hc₂_r.1
    have hφa : lineTransport hL hB hC (n12 hL hnc'₁) (n12 hL hnc₁) hba₁ ⟨a'₂, ha'₂_in⟩ =
        ⟨a₂, ha₂_in⟩ := Subtype.ext ((exRay hC (Ne.symm ha₁.2) (Ne.symm ha'₂.2)).unique
      (lineTransport_spec_openRay hL hB hC _ _ hba₁ ha'₂_r) ⟨ha₂_r, hC.symm hba₂⟩)
    let φc := lineTransport hL hB hC (n13 hL hnc'₁) (n13 hL hnc₁) hbc₁
    have hφc_val : (φc ⟨c'₂, lComm c'₁ b' ▸ hc'₂_in⟩).1 = c₂ :=
      (exRay hC (Ne.symm hc₁.2) (Ne.symm hc'₂.2)).unique
        (lineTransport_spec_openRay hL hB hC _ _ hbc₁ hc'₂_r) ⟨hc₂_r, hC.symm hbc₂⟩
    have h_eq := eq_lineTransport_of_cong hL hB hC (n13 hL hnc'₁).symm (n13 hL hnc₁).symm
      (hC.cong_comm hbc₁) (f := fun x : lTh c'₁ b' ↦ ⟨(φc ⟨x.1, lComm c'₁ b' ▸ x.2⟩).1,
         lComm b c₁ ▸ (φc ⟨x.1, lComm c'₁ b' ▸ x.2⟩).2⟩)
      (Subtype.ext (lt_right_pt hF _ _ hbc₁)) (Subtype.ext (lt_left_pt hF _ _ hbc₁))
      (fun u v ↦ lineTransport_cong hL hB hC _ _ hbc₁ _ _)
    have hφc : lineTransport hL hB hC (n13 hL hnc'₁).symm (n13 hL hnc₁).symm
        (hC.cong_comm hbc₁) ⟨c'₂, hc'₂_in⟩ = ⟨c₂, lComm b c₁ ▸ hc₂_in⟩ :=
      (congrFun h_eq.symm ⟨c'₂, hc'₂_in⟩).trans (Subtype.ext hφc_val)
    have h4 := theorem4_triangle_side_lines_cong hF hDrop hnc'₁ hnc₁
      hba₁ hac₁ (hC.cong_comm hbc₁) ⟨.ab, a'₂, ha'₂_in⟩ ⟨.ca, c'₂, hc'₂_in⟩
    dsimp only [triangleSideTransport] at h4; rw [hφa, hφc] at h4; exact hC.symm h4
  · have hba := (n12 hL hnc).symm; have hbc := n23 hL hnc
    obtain ⟨a'₂, ⟨ha'₂_r, hba'₂⟩, _⟩ := exRay hC (n12 hL hnc').symm hba
    obtain ⟨c'₂, ⟨hc'₂_r, hbc'₂⟩, _⟩ := exRay hC (n23 hL hnc') hbc
    exact ⟨hnc, hnc', a, tRay hba, c, tRay hbc, a'₂, ha'₂_r, c'₂, hc'₂_r, hba'₂, hbc'₂,
      hall a (tRay hba) c (tRay hbc) a'₂ ha'₂_r c'₂ hc'₂_r hba'₂ hbc'₂⟩
lemma AngleCong.of_sss (hF : EuclidFoundation L B cong) {a b c a' b' c' : P}
    (hnc : propAng a b c) (hnc' : propAng a' b' c') (hba : cong b' a' b a)
    (hbc : cong b' c' b c) (hac : cong a' c' a c) : angCong a b c a' b' c' :=
  ⟨hnc, hnc', a, tRay (n12 hF.incidence hnc).symm, c, tRay (n23 hF.incidence hnc),
    a', tRay (n12 hF.incidence hnc').symm, c', tRay (n23 hF.incidence hnc'), hba, hbc, hac⟩
lemma AngleCong.of_ray_eq {a b c a' b' c' a₂ c₂ a'₂ c'₂ : P} (h : angCong a b c a' b' c')
    (hnc : propAng a₂ b c₂) (hnc' : propAng a'₂ b' c'₂) (hra : ray B b a₂ = ray B b a)
    (hrc : ray B b c₂ = ray B b c) (hra' : ray B b' a'₂ = ray B b' a')
    (hrc' : ray B b' c'₂ = ray B b' c') : angCong a₂ b c₂ a'₂ b' c'₂ := by
  obtain ⟨_, _, w⟩ := h; refine ⟨hnc, hnc', ?_⟩; rwa [hra, hrc, hra', hrc']
lemma AngleCong.refl (hF : EuclidFoundation L B cong) {a b c : P} (hnc : propAng a b c) :
    angCong a b c a b c := AngleCong.of_sss hF hnc hnc
  (hF.congruence.refl b a) (hF.congruence.refl b c) (hF.congruence.refl a c)
lemma AngleCong.symm (hF : EuclidFoundation L B cong) {a b c a' b' c' : P}
    (h : angCong a b c a' b' c') : angCong a' b' c' a b c := by
  let hC := hF.congruence
  obtain ⟨hnc, hnc', a₁, ha₁, c₁, hc₁, a'₁, ha'₁, c'₁, hc'₁, hba, hbc, hac⟩ := h
  exact ⟨hnc', hnc, a'₁, ha'₁, c'₁, hc'₁, a₁, ha₁, c₁, hc₁, hC.symm hba, hC.symm hbc, hC.symm hac⟩
lemma AngleCong.trans (hF : EuclidFoundation L B cong) (hDrop : HasDropPerpendicular L B cong)
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : P} (h₁ : angCong a₁ b₁ c₁ a₂ b₂ c₂)
    (h₂ : angCong a₂ b₂ c₂ a₃ b₃ c₃) : angCong a₁ b₁ c₁ a₃ b₃ c₃ := by
  let hL := hF.incidence; let hC := hF.congruence
  obtain ⟨hnc₁, _, x₁, hx₁, y₁, hy₁, x₂, hx₂, y₂, hy₂, hbx₁₂, hby₁₂, hxy₁₂⟩ := h₁
  obtain ⟨x₃, ⟨hx₃, hbx₃⟩, _⟩ := exRay hC (n12 hL h₂.2.1).symm (Ne.symm hx₁.2)
  obtain ⟨y₃, ⟨hy₃, hby₃⟩, _⟩ := exRay hC (n23 hL h₂.2.1) (Ne.symm hy₁.2)
  exact ⟨hnc₁, h₂.2.1, x₁, hx₁, y₁, hy₁, x₃, hx₃, y₃, hy₃, hbx₃, hby₃,
    hC.trans ((angleCong_iff_forall_rays hF hDrop h₂.1 h₂.2.1).mp h₂ x₂ hx₂ y₂ hy₂
      x₃ hx₃ y₃ hy₃ (hC.trans hbx₃ (hC.symm hbx₁₂)) (hC.trans hby₃ (hC.symm hby₁₂))) hxy₁₂⟩
/-- Every proper angle is congruent to itself with its two bounding rays interchanged. -/
theorem AngleCong.swap_sides (hF : EuclidFoundation L B cong) {a b c : P}
    (hnc : propAng a b c) : AngleCong L B cong a b c c b a := by
  let hL := hF.incidence; let hC := hF.congruence; have hba := (n12 hL hnc).symm
  obtain ⟨c₁, ⟨hc₁_r, hbc₁⟩, _⟩ := exRay hC (n23 hL hnc) hba
  exact ⟨hnc, properAngle_swap hnc, a, tRay hba, c₁, hc₁_r,
    c₁, hc₁_r, a, tRay hba, hbc₁, hC.symm hbc₁, hC.swap_left c₁ a⟩
/-- **Euclid Prop. I.4 (SAS)** (`Eucl.tex` Section 7). -/
theorem euclid_I_4_sas (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) {a b c a' b' c' : P}
    (hab : cong a b a' b') (hac : cong a c a' c') (hang : AngleCong L B cong b a c b' a' c') :
    cong b c b' c' ∧ AngleCong L B cong a b c a' b' c' ∧ AngleCong L B cong a c b a' c' b' := by
  let hL := hF.incidence; let hC := hF.congruence
  have hbc : cong b c b' c' := hC.symm ((angleCong_iff_forall_rays hF hDrop hang.1 hang.2.1).mp hang
    b (tRay (n12 hL hang.1).symm) c (tRay (n23 hL hang.1))
    b' (tRay (n12 hL hang.2.1).symm) c' (tRay (n23 hL hang.2.1)) (hC.symm hab) (hC.symm hac))
  exact ⟨hbc, AngleCong.of_sss hF (fun h ↦ hang.1 h.perm₁₂) (fun h ↦ hang.2.1 h.perm₁₂)
      (hC.cong_comm (hC.symm hab)) (hC.symm hbc) (hC.symm hac),
    AngleCong.of_sss hF (fun h ↦ hang.1 h.rot.rot) (fun h ↦ hang.2.1 h.rot.rot)
      (hC.cong_comm (hC.symm hac)) (hC.cong_comm (hC.symm hbc)) (hC.symm hab)⟩
/-- **Euclid Prop. I.5 (Pons Asinorum)** (`Eucl.tex` Section 7). -/
theorem euclid_I_5_isosceles (hF : EuclidFoundation L B cong)
    {a b c : P} (hnc : ¬ AreCollinear L a b c) (habc : cong a b a c) :
    AngleCong L B cong a b c a c b := AngleCong.of_sss hF hnc (fun h ↦ hnc h.perm₂₃)
    (hF.congruence.cong_comm (hF.congruence.symm habc)) (hF.congruence.swap_left c b) habc
/-- **Unique angle construction on a given side** (`Eucl.tex` Section 7). -/
theorem existsUnique_angle_ray_on_side (hF : EuclidFoundation L B cong)
    (hDrop : HasDropPerpendicular L B cong) {a b c o e s : P} (hang : propAng a b c)
    (hoe : o ≠ e) (hs : s ∉ lTh o e) :
    (∃ x : P, SameSide L B (lTh o e) x s ∧ AngleCong L B cong e o x a b c) ∧
    ∀ {x₁ x₂ : P}, SameSide L B (lTh o e) x₁ s → AngleCong L B cong e o x₁ a b c →
      SameSide L B (lTh o e) x₂ s → AngleCong L B cong e o x₂ a b c →
      ray B o x₁ = ray B o x₂ := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep; let hC := hF.congruence
  have hba := (n12 hL hang).symm; have hbc := n23 hL hang
  refine ⟨?_, fun {x₁ x₂} hss₁ hcong₁ hss₂ hcong₂ ↦ ?_⟩
  · obtain ⟨e₁, ⟨he₁_r, hoe₁⟩, _⟩ := exRay hC hoe hba; have hline_oe :=
      eq_lineThrough_of_mem_left hL hoe (Ne.symm he₁_r.2) (raySub hB hL o e hoe he₁_r.1)
    obtain ⟨x, hss_xs, hox_bc, he₁x_ac⟩ :=
      hF.axiomT (fun h ↦ hang h.perm₁₂) hoe₁ (hline_oe.symm ▸ hs)
    have hss_xs' : SameSide L B (lTh o e) x s := hline_oe ▸ hss_xs
    have hnc_eox : propAng e o x := fun hcol ↦ hss_xs'.2.1 ((colMem hL hoe x).mp hcol.perm₁₂)
    exact ⟨x, hss_xs', hnc_eox, hang, e₁, he₁_r, x, tRay (n23 hL hnc_eox),
      a, tRay hba, c, tRay hbc, hC.symm hoe₁, hC.symm hox_bc, hC.symm he₁x_ac⟩
  · have hox₁ := n23 hL hcong₁.1; have hox₂ := n23 hL hcong₂.1
    obtain ⟨y₂, ⟨hy₂_r, hoy₂⟩, _⟩ := exRay hC hox₂ hox₁
    have hey₂_ex₁ := (angleCong_iff_forall_rays hF hDrop hcong₁.1 hcong₂.1).mp
      (hcong₁.trans hF hDrop (hcong₂.symm hF)) e (tRay hoe) x₁ (tRay hox₁)
      e (tRay hoe) y₂ hy₂_r (hC.refl o e) hoy₂
    exact rayEq hB hL hox₂ ((theorem3_same_side_rigidity hF
      (hC.cong_comm (hC.symm hoy₂)) (hC.cong_comm (hC.symm hey₂_ex₁))
      ((hss₁.trans hB hPS (hss₂.symm hB)).trans hB hPS
        (SameSide.of_mem_openRay hL hB (lMem hL hoe) (lLeft o e) hss₂.2.1 hy₂_r))) ▸ hy₂_r)
end AngleCongruenceAndTransport
section AngleOrderAdditionAndMagnitude
variable {P : Type*}
/-- A proper angle `∠abc` with vertex `b` and non-collinear side points `a, c`. -/
structure ProperAngle (L : Set (Set P)) where
  /-- Point on the first side ray (distinct from `vertex`). -/
  left : P
  /-- Vertex of the proper angle. -/
  vertex : P
  /-- Point on the second side ray (distinct from `vertex`). -/
  right : P
  /-- Non-collinearity witness ensuring the angle is proper. -/
  proper : IsProperAngle L left vertex right
/-- Representative-level strict order on `ProperAngle L`. -/
@[expose] def ProperAngleLt {L : Set (Set P)} (B : P → P → P → Prop) (cong : P → P → P → P → Prop)
    (α β : ProperAngle L) : Prop :=
  ∃ x ∈ angleInterior L B β.left β.vertex β.right,
    AngleCong L B cong α.left α.vertex α.right β.left β.vertex x
variable {L : Set (Set P)} {B : P → P → P → Prop} {cong : P → P → P → P → Prop}
  (hF : EuclidFoundation L B cong) (hDrop : HasDropPerpendicular L B cong)
local notation "angInt" => angleInterior L B
local notation "angCong" => AngleCong L B cong
local notation "notColLine" => not_mem_lineThrough_of_not_collinear
local notation "xbar" => crossbar_intersection
local notation "propAng" => IsProperAngle L
local notation "lTh" => lineThrough L
local notation "lLeft" => mem_lineThrough_left L
local notation "lRight" => mem_lineThrough_right L
local notation "lComm" => lineThrough_comm L
local notation "lMem" => lineThrough_mem
local notation "exRay" => SegmentCongruenceAxioms.existsUnique_ray
local notation "tRay" => target_mem_openRay B
local notation "notColRay" => not_areCollinear_of_mem_openRays
/-- Setoid of angle congruence on `ProperAngle L`. -/
@[expose] def angleSetoid : Setoid (ProperAngle L) where
  r α β := angCong α.left α.vertex α.right β.left β.vertex β.right
  iseqv := ⟨fun α ↦ AngleCong.refl hF α.proper, fun h ↦ h.symm hF, fun h₁ h₂ ↦ h₁.trans hF hDrop h₂⟩
/-- Quotient type of congruence classes of proper angles. -/
abbrev AngleClass (hF : EuclidFoundation L B cong) (hDrop : HasDropPerpendicular L B cong) :=
  Quotient (angleSetoid hF hDrop)
/-- Construct an angle congruence class from a proper triple `(a, b, c)`. -/
@[expose] def AngleClass.mk' {a b c : P} (h : IsProperAngle L a b c) : AngleClass hF hDrop :=
  Quotient.mk (angleSetoid hF hDrop) ⟨a, b, c, h⟩
lemma AngleClass.sound {a b c a' b' c' : P} {h : IsProperAngle L a b c}
    {h' : propAng a' b' c'} (hcong : angCong a b c a' b' c') :
    AngleClass.mk' hF hDrop h = AngleClass.mk' hF hDrop h' := Quotient.sound hcong
lemma AngleClass.exact {a b c a' b' c' : P} {h : IsProperAngle L a b c}
    {h' : propAng a' b' c'} (heq : AngleClass.mk' hF hDrop h = AngleClass.mk' hF hDrop h') :
    angCong a b c a' b' c' := Quotient.exact heq
local notation "AC" => AngleClass hF hDrop
local notation "mkA" => AngleClass.mk' hF hDrop
local notation "sndA" => AngleClass.sound hF hDrop
local notation "exA" => AngleClass.exact hF hDrop
lemma properAngle_of_mem_angleInterior (hL : IsIncidenceGeometry L) {a o c x : P}
    (hnc : propAng a o c) (hx : x ∈ angInt a o c) : propAng a o x ∧ propAng x o c :=
  ⟨fun hcol ↦ hx.1.2.1 ((colMem hL (n12 hL hnc).symm x).mp hcol.perm₁₂),
   fun hcol ↦ hx.2.2.1 ((colMem hL (n23 hL hnc) x).mp hcol.rot)⟩
local notation "propInt" => properAngle_of_mem_angleInterior
private lemma sameSide_openRay_left (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hPS : HasPlaneSeparation L B) {o e x s : P} (hoe : o ≠ e) (hss : SameSide L B (lTh o e) x s)
    {y : P} (hy : y ∈ ray B o x \ {o}) : SameSide L B (lTh o e) y s :=
  ((SameSide.of_mem_openRay hL hB (lMem hL hoe) (lLeft o e) hss.2.1 hy).symm hB).trans hB hPS hss
private lemma mem_angleInterior_of_openRay (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hPS : HasPlaneSeparation L B) {a o c x y : P} (hnc : propAng a o c) (hx : x ∈ angInt a o c)
    (hy : y ∈ ray B o x \ {o}) : y ∈ angInt a o c :=
  ⟨sameSide_openRay_left hL hB hPS (n12 hL hnc).symm hx.1 hy,
   sameSide_openRay_left hL hB hPS (n23 hL hnc) hx.2 hy⟩
private lemma angleInterior_nested (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hPS : HasPlaneSeparation L B) {a o c x y : P} (hnc : propAng a o c)
    (hy : y ∈ angInt a o c) (hx : x ∈ angInt a o y) : x ∈ angInt a o c ∧ y ∈ angInt x o c := by
  have hnc_aoy := (propInt hL hnc hy).1; have hnc_aox := (propInt hL hnc_aoy hx).1
  have hox := n23 hL hnc_aox; obtain ⟨z, hz_r, hazc⟩ := xbar hL hB hPS hnc hy
  have hzo : z ≠ o := fun hzo ↦ hnc (hB.areCollinear (hzo ▸ hazc))
  have hnc_aoz := (propInt hL hnc (mem_angleInterior_of_openRay hL hB hPS hnc hy ⟨hz_r, hzo⟩)).1
  obtain ⟨w, hw_r, hawz⟩ := xbar hL hB hPS hnc_aoz
    ((angleInterior_congr_rays hL hB hPS hnc_aoy (tRay (n12 hL hnc).symm) ⟨hz_r, hzo⟩).symm ▸ hx)
  have hwo : w ≠ o := fun hwo ↦ hnc_aoz (hB.areCollinear (hwo ▸ hawz))
  have hx_aoc : x ∈ angInt a o c := mem_angleInterior_of_openRay hL hB hPS hnc
    (mem_angleInterior_of_between hL hB hnc (hB.trans_outer_left hawz hazc))
    ⟨(rayEq hB hL hox ⟨hw_r, hwo⟩) ▸ target_mem_ray B o x, hox.symm⟩
  obtain ⟨u, hu_r, hauy⟩ := xbar hL hB hPS hnc_aoy hx
  have hl_ox := lMem hL hox; have ha_ox := notColLine hL (fun h ↦ hnc_aox h.rot.rot)
  have hy_ox : y ∉ lTh o x := fun hy_ox ↦ ha_ox ((eq_lineThrough_of_mem hL (hB.ne₂₃ hauy) hl_ox
      (raySub hB hL o x hox hu_r) hy_ox).symm ▸
      (colMem hL (hB.ne₂₃ hauy) a).mp (hB.areCollinear hauy).perm₁₂.perm₂₃)
  exact ⟨hx_aoc, (OppositeSide.symm hB
      ⟨hl_ox, ha_ox, hy_ox, u, raySub hB hL o x hox hu_r, hauy⟩).trans_oppositeSide
      hB hPS ⟨hl_ox, ha_ox, notColLine hL (fun h ↦ (propInt hL hnc hx_aoc).2 h.perm₁₂),
        w, raySub hB hL o x hox hw_r, hB.trans_outer_left hawz hazc⟩,
    hy.2.trans hB hPS (hx_aoc.2.symm hB)⟩
private lemma sameSide_angleInterior_trichotomy (hL : IsIncidenceGeometry L)
    (hB : BetweennessAxioms L B) (hPS : HasPlaneSeparation L B) {o e x y : P} (hoe : o ≠ e)
    (hx_oe : x ∉ lTh o e) (hy_oe : y ∉ lTh o e) (hss_xy : SameSide L B (lTh o e) x y) :
    x ∈ angInt e o y ∨ ray B o x = ray B o y ∨ y ∈ angInt e o x := by
  have hoy : o ≠ y := fun h ↦ hy_oe (h ▸ lLeft o e)
  have hox : o ≠ x := fun h ↦ hx_oe (h ▸ lLeft o e); have hl_oy := lMem hL hoy
  have he_oy : e ∉ lTh o y :=
    fun he_oy ↦ hy_oe ((eq_lineThrough_of_mem_left hL hoy hoe he_oy).symm ▸ lRight o y)
  by_cases hx_oy : x ∈ lTh o y
  · right; left; rcases lineThrough_trichotomy hL hB hoy hx_oy with hxo | hx_r | hxo_y
    exacts [absurd hxo hox.symm, rayEq hB hL hoy hx_r, absurd ⟨o, lLeft o e, hxo_y⟩ hss_xy.2.2.2]
  · by_cases hss_oy_xe : SameSide L B (lTh o y) x e
    · exact Or.inl ⟨hss_xy, hss_oy_xe⟩
    · right; right
      obtain ⟨_, _, _, z, hz_oy, hxze⟩ :=
        (oppositeSide_iff_not_sameSide hl_oy hx_oy he_oy).mpr hss_oy_xe
      have hzo : z ≠ o :=
        fun h ↦ hx_oe ((colMem hL hoe x).mp (h ▸ (hB.areCollinear hxze).perm₁₂).perm₂₃)
      have hz_r : z ∈ ray B o y \ {o} := by
        refine ⟨?_, hzo⟩; rcases lineThrough_trichotomy hL hB hoy hz_oy with hzo' | hz_r | hzoy
        · exact absurd hzo' hzo
        · exact hz_r.1
        · exfalso; have hss_oe_xz : SameSide L B (lTh o e) x z := by
            refine ⟨lMem hL hoe, hx_oe, ?_, fun ⟨w, hw_oe, hxwz⟩ ↦ ?_⟩
            · intro hz_oe; exact hy_oe
                (((eq_lineThrough_of_mem_left hL hoy hzo.symm hz_oy).symm.trans
                  (eq_lineThrough_of_mem_left hL hoe hzo.symm hz_oe)) ▸ lRight o y)
            · have hxwe := hB.trans_outer_left hxwz hxze
              exact hx_oe ((eq_lineThrough_of_mem hL (hB.ne₂₃ hxwe) (lMem hL hoe)
                hw_oe (lRight o e)).symm ▸ (lineThrough_eq_of_between hL hB hxwe).2 ▸ lLeft x e)
          exact hss_xy.2.2.2 (hss_oe_xz.trans_oppositeSide hB hPS
            ⟨lMem hL hoe, hss_oe_xz.2.2.1, hy_oe, o, lLeft o e, hzoy⟩).2.2.2
      have hnc_eox : propAng e o x := fun hcol ↦ hx_oe ((colMem hL hoe x).mp hcol.perm₁₂)
      exact mem_angleInterior_of_openRay hL hB hPS hnc_eox (angleInterior_comm L B x o e ▸
          mem_angleInterior_of_between hL hB (properAngle_swap hnc_eox) hxze)
        ⟨(rayEq hB hL hoy hz_r) ▸ target_mem_ray B o y, hoy.symm⟩
private lemma properAngles_of_between (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    {a o b c : P} (haob : B a o b) (hc : c ∉ lTh a b) : propAng a o c ∧ propAng c o b := by
  obtain ⟨hl_ao, hl_ob⟩ := lineThrough_eq_of_between hL hB haob
  exact ⟨fun hcol ↦ hc (hl_ao ▸ (colMem hL (hB.ne₁₂ haob) c).mp hcol),
    fun hcol ↦ hc (hl_ob ▸ (colMem hL (hB.ne₂₃ haob) c).mp hcol.perm₁₂.perm₂₃)⟩
private lemma between_of_mem_openRay_between (hB : BetweennessAxioms L B) {a o b a' : P}
    (haob : B a o b) (ha' : a' ∈ ray B o a \ {o}) : B a' o b := by
  rcases ha'.1 with rfl | rfl | h1 | h2
  exacts [absurd rfl ha'.2, haob, hB.trans_inner_right (hB.symm h1) haob,
    hB.trans_of_between_right (hB.symm h2) haob]
private lemma mem_openRay_opp_of_between (hF : EuclidFoundation L B cong) {a o b y : P}
    (haob : B a o b) (hy : y ∈ lTh o a) (hy_not : y ∉ ray B o a) : y ∈ ray B o b \ {o} :=
  ⟨((hF.betweenness.ray_union_opposite_eq_lineThrough hF.incidence haob).symm ▸ hy).resolve_left
    hy_not, fun h ↦ hy_not (h ▸ origin_mem_ray B o a)⟩
private lemma not_mem_ray_of_between (hF : EuclidFoundation L B cong) {a o b : P}
    (haob : B a o b) : a ∉ ray B o b := by
  rintro (h1 | h2 | h3 | h4); exacts [hF.betweenness.ne₁₂ haob h1, hF.betweenness.ne₁₃ haob h2,
    hF.betweenness.not_between_left haob h3,
    hF.betweenness.not_between_left (hF.betweenness.symm haob) h4]
include hF hDrop in
private lemma exists_triangle_copy_on_side {a₁ o₁ c₁ o₂ e s : P}
    (hang : propAng a₁ o₁ c₁) (hoe : o₂ ≠ e) (hs : s ∉ lTh o₂ e) :
    ∃ a'₂ c'₂ : P, a'₂ ∈ ray B o₂ e \ {o₂} ∧ SameSide L B (lTh o₂ e) c'₂ s ∧
      cong o₂ a'₂ o₁ a₁ ∧ cong o₂ c'₂ o₁ c₁ ∧ cong a₁ c₁ a'₂ c'₂ ∧ angCong a₁ o₁ c₁ a'₂ o₂ c'₂ := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  obtain ⟨a'₂, ⟨ha'₂_r, hoa'₂⟩, _⟩ := exRay hC hoe (n12 hL hang).symm
  obtain ⟨c'₂, hss_c'₂, hcong_c'₂⟩ := (existsUnique_angle_ray_on_side hF hDrop hang hoe hs).1
  obtain ⟨c''₂, ⟨hc''₂_r, hoc''₂⟩, _⟩ := exRay hC (n23 hL hcong_c'₂.1) (n23 hL hang)
  have hcong_tri : angCong a₁ o₁ c₁ a'₂ o₂ c''₂ := (hcong_c'₂.symm hF).of_ray_eq hang
      (notColRay hL hB hcong_c'₂.1 ha'₂_r hc''₂_r) rfl rfl
      (rayEq hB hL hoe ha'₂_r) (rayEq hB hL (n23 hL hcong_c'₂.1) hc''₂_r)
  obtain ⟨hac''₂, _, _⟩ := euclid_I_4_sas hF hDrop (hC.symm hoa'₂) (hC.symm hoc''₂) hcong_tri
  exact ⟨a'₂, c''₂, ha'₂_r, sameSide_openRay_left hL hB hF.planeSep hoe hss_c'₂ hc''₂_r,
    hoa'₂, hoc''₂, hac''₂, hcong_tri⟩
include hF hDrop in
private lemma exists_interior_copy {a₁ o₁ c₁ x₁ a₂ o₂ c₂ : P}
    (hx₁ : x₁ ∈ angInt a₁ o₁ c₁) (hcong : angCong a₁ o₁ c₁ a₂ o₂ c₂) :
    ∃ x₂ ∈ angInt a₂ o₂ c₂, angCong a₁ o₁ x₁ a₂ o₂ x₂ ∧ angCong x₁ o₁ c₁ x₂ o₂ c₂ := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep; let hC := hF.congruence
  obtain ⟨z, hz_r, ha₁zc₁⟩ := xbar hL hB hPS hcong.1 hx₁
  have hzo₁ : z ≠ o₁ := fun h ↦ hcong.1 (hB.areCollinear (h ▸ ha₁zc₁))
  obtain ⟨a'₂, ⟨ha'₂_r, hoa'₂⟩, _⟩ := exRay hC (n12 hL hcong.2.1).symm (n12 hL hcong.1).symm
  obtain ⟨c'₂, ⟨hc'₂_r, hoc'₂⟩, _⟩ := exRay hC (n23 hL hcong.2.1) (n23 hL hcong.1)
  have hac'₂ := (angleCong_iff_forall_rays hF hDrop hcong.1 hcong.2.1).mp hcong
    a₁ (tRay (n12 hL hcong.1).symm) c₁ (tRay (n23 hL hcong.1)) a'₂ ha'₂_r c'₂ hc'₂_r hoa'₂ hoc'₂
  have ha₁c₁ := n13 hL hcong.1
  have ha'₂c'₂ : a'₂ ≠ c'₂ := fun h ↦ ha₁c₁ ((hC.degen_iff (h ▸ hac'₂)).mp rfl)
  have hz_ac₁ := (colMem hL ha₁c₁ z).mp (hB.areCollinear ha₁zc₁).perm₂₃
  let z' := lineTransport hL hB hC ha₁c₁ ha'₂c'₂ (hC.symm hac'₂) ⟨z, hz_ac₁⟩
  have hz'_bet : B a'₂ z'.1 c'₂ := by
    have h := lineTransport_between hF ha₁c₁ ha'₂c'₂ (hC.symm hac'₂)
      (lLeft a₁ c₁) hz_ac₁ (lRight a₁ c₁) ha₁zc₁
    rwa [lineTransport_left, lineTransport_right] at h
  have hnc'₂ := notColRay hL hB hcong.2.1 ha'₂_r hc'₂_r
  have hz'_int : z'.1 ∈ angInt a₂ o₂ c₂ := angleInterior_congr_rays hL hB hPS
    hcong.2.1 ha'₂_r hc'₂_r ▸ mem_angleInterior_of_between hL hB hnc'₂ hz'_bet
  have hoz' : cong o₂ z'.1 o₁ z := by
    have h4 := theorem4_triangle_side_lines_cong hF hDrop (fun h ↦ hcong.1 h.perm₂₃)
      (fun h ↦ hnc'₂ h.perm₂₃) (hC.symm hac'₂) (hC.cong_comm (hC.symm hoc'₂)) (hC.symm hoa'₂)
      ⟨.ca, o₁, lLeft o₁ a₁⟩ ⟨.ab, z, hz_ac₁⟩
    dsimp only [triangleSideTransport] at h4; rwa [lineTransport_left] at h4
  have hp₁ := propInt hL hcong.1 (mem_angleInterior_of_openRay hL hB hPS hcong.1 hx₁ ⟨hz_r, hzo₁⟩)
  have hpa₁ := propInt hL hcong.1 hx₁; have hp₂ := propInt hL hcong.2.1 hz'_int
  have hray_zx₁ := rayEq hB hL (n23 hL hpa₁.1) ⟨hz_r, hzo₁⟩; exact ⟨z'.1, hz'_int,
    (AngleCong.of_sss hF hp₁.1 (notColRay hL hB hp₂.1 ha'₂_r (tRay (n23 hL hp₂.1))) hoa'₂ hoz'
      (lt_cong_left_pt hF ha₁c₁ ha'₂c'₂ (hC.symm hac'₂) ⟨z, hz_ac₁⟩)).of_ray_eq
      hpa₁.1 hp₂.1 rfl hray_zx₁.symm (rayEq hB hL (n12 hL hcong.2.1).symm ha'₂_r).symm rfl,
    (AngleCong.of_sss hF hp₁.2 (notColRay hL hB hp₂.2 (tRay (n12 hL hp₂.2).symm) hc'₂_r) hoz' hoc'₂
      (hC.cong_comm (lt_cong_right_pt hF ha₁c₁ ha'₂c'₂ (hC.symm hac'₂) ⟨z, hz_ac₁⟩))).of_ray_eq
      hpa₁.2 hp₂.2 hray_zx₁.symm rfl rfl (rayEq hB hL (n23 hL hcong.2.1) hc'₂_r).symm⟩
include hF hDrop in
private lemma unique_ray_on_side {a b c o e x₁ x₂ : P}
    (hang : propAng a b c) (hoe : o ≠ e) (hss₁ : SameSide L B (lTh o e) x₁ x₂)
    (hcong₁ : angCong e o x₁ a b c) (hcong₂ : angCong e o x₂ a b c) :
    ray B o x₁ = ray B o x₂ :=
  (existsUnique_angle_ray_on_side hF hDrop hang hoe hss₁.2.2.1).2 hss₁ hcong₁
    (SameSide.refl hF.betweenness (lMem hF.incidence hoe) hss₁.2.2.1) hcong₂
include hF hDrop in
lemma properAngleLt_congr {α₁ β₁ α₂ β₂ : ProperAngle L}
    (hα : angCong α₁.left α₁.vertex α₁.right α₂.left α₂.vertex α₂.right)
    (hβ : angCong β₁.left β₁.vertex β₁.right β₂.left β₂.vertex β₂.right) :
    ProperAngleLt B cong α₁ β₁ ↔ ProperAngleLt B cong α₂ β₂ := by
  suffices hfwd : ∀ {u₁ v₁ u₂ v₂ : ProperAngle L},
      angCong u₁.left u₁.vertex u₁.right u₂.left u₂.vertex u₂.right →
      angCong v₁.left v₁.vertex v₁.right v₂.left v₂.vertex v₂.right →
      ProperAngleLt B cong u₁ v₁ → ProperAngleLt B cong u₂ v₂ from
    ⟨hfwd hα hβ, hfwd (hα.symm hF) (hβ.symm hF)⟩
  intro u₁ v₁ u₂ v₂ hu hv ⟨x, hx_int, hux⟩
  obtain ⟨x', hx'_int, hvx', _⟩ := exists_interior_copy hF hDrop hx_int hv
  exact ⟨x', hx'_int, ((hu.symm hF).trans hF hDrop hux).trans hF hDrop hvx'⟩
/-- Strict order `A < B` on angle congruence classes (`Eucl.tex` Section 7). -/
@[expose] def AngleLt : AC → AC → Prop := Quotient.lift₂ (ProperAngleLt B cong)
  fun _ _ _ _ h₁ h₂ ↦ propext (properAngleLt_congr hF hDrop h₁ h₂)
/-- Non-strict order `A ≤ B` on angle congruence classes. -/
@[expose] def AngleLe (A C : AngleClass hF hDrop) : Prop := A = C ∨ AngleLt hF hDrop A C
local notation "ALt" => AngleLt hF hDrop
local notation "ALe" => AngleLe hF hDrop
lemma angleLt_mk'_iff {a b c d e f : P} (h₁ : IsProperAngle L a b c) (h₂ : IsProperAngle L d e f) :
    ALt (mkA h₁) (mkA h₂) ↔ ∃ x ∈ angInt d e f, angCong a b c d e x := Iff.rfl
theorem AngleLt.irrefl (A : AngleClass hF hDrop) : ¬ AngleLt hF hDrop A A := by
  refine Quotient.inductionOn A fun α ⟨x, hx_int, hcong⟩ ↦ ?_
  have hray := unique_ray_on_side hF hDrop α.proper (n12 hF.incidence α.proper).symm
    hx_int.1 (hcong.symm hF) (AngleCong.refl hF α.proper)
  exact hx_int.2.2.1 (raySub hF.betweenness hF.incidence α.vertex α.right
    (n23 hF.incidence α.proper) (hray ▸ target_mem_ray B α.vertex x))
theorem AngleLt.trans {A C D : AngleClass hF hDrop} (h₁ : ALt A C) (h₂ : ALt C D) : ALt A D := by
  refine Quotient.inductionOn₃ A C D (fun α β γ h₁ h₂ ↦ ?_) h₁ h₂; obtain ⟨y, hy_int, hβy⟩ := h₂
  obtain ⟨x, hx_int, hαx⟩ := (properAngleLt_congr hF hDrop (AngleCong.refl hF α.proper)
    (β₂ := ⟨γ.left, γ.vertex, y, (propInt hF.incidence γ.proper hy_int).1⟩) hβy).mp h₁
  exact ⟨x,
    (angleInterior_nested hF.incidence hF.betweenness hF.planeSep γ.proper hy_int hx_int).1, hαx⟩
theorem AngleLt.trichotomy (A C : AngleClass hF hDrop) : ALt A C ∨ A = C ∨ ALt C A := by
  refine Quotient.inductionOn₂ A C fun α β ↦ ?_
  obtain ⟨o, e, s, hoe, _, _, hnc_oes⟩ := hF.incidence.exists_noncollinear
  have hs_oe := notColLine hF.incidence hnc_oes
  obtain ⟨x, hss_xs, hcong_x⟩ := (existsUnique_angle_ray_on_side hF hDrop α.proper hoe hs_oe).1
  obtain ⟨y, hss_ys, hcong_y⟩ := (existsUnique_angle_ray_on_side hF hDrop β.proper hoe hs_oe).1
  rcases sameSide_angleInterior_trichotomy hF.incidence hF.betweenness hF.planeSep hoe hss_xs.2.1
      hss_ys.2.1 (hss_xs.trans hF.betweenness hF.planeSep (hss_ys.symm hF.betweenness))
      with hx_int | hray_eq | hy_int
  · obtain ⟨x', hx'_int, hcong_x', _⟩ := exists_interior_copy hF hDrop hx_int hcong_y
    exact Or.inl ⟨x', hx'_int, (hcong_x.symm hF).trans hF hDrop hcong_x'⟩
  · exact Or.inr (Or.inl (Quotient.sound ((hcong_x.symm hF).trans hF hDrop
      ((AngleCong.refl hF hcong_x.1).of_ray_eq hcong_x.1 hcong_y.1 rfl rfl
        rfl hray_eq.symm |>.trans hF hDrop hcong_y))))
  · obtain ⟨y', hy'_int, hcong_y', _⟩ := exists_interior_copy hF hDrop hy_int hcong_x
    exact Or.inr (Or.inr ⟨y', hy'_int, (hcong_y.symm hF).trans hF hDrop hcong_y'⟩)
local notation "ltTrans" => AngleLt.trans hF hDrop
local notation "ltIrrefl" => AngleLt.irrefl hF hDrop
local notation "ltTri" => AngleLt.trichotomy hF hDrop
/-- Ternary partial angle addition `IsAngleSum A B C` (`Eucl.tex` Section 7). -/
@[expose] def IsAngleSum (A C D : AC) : Prop :=
  ∃ (a o c x : P) (hac : propAng a o c) (hx : x ∈ angInt a o c),
    mkA (propInt hF.incidence hac hx).1 = A ∧ mkA (propInt hF.incidence hac hx).2 = C ∧ mkA hac = D
local notation "ASum" => IsAngleSum hF hDrop
lemma IsAngleSum.comm {A C D : AC} (h : ASum A C D) : ASum C A D := by
  obtain ⟨a, o, c, x, hac, hx, hA, hC_eq, hD⟩ := h
  have hx' : x ∈ angInt c o a := angleInterior_comm L B a o c ▸ hx
  have hca := properAngle_swap hac; have hp := propInt hF.incidence hca hx'
  exact ⟨c, o, a, x, hca, hx', (sndA (AngleCong.swap_sides hF hp.1)).trans hC_eq,
    (sndA (AngleCong.swap_sides hF hp.2)).trans hA, (sndA (AngleCong.swap_sides hF hca)).trans hD⟩
lemma IsAngleSum.lt_left {A C D : AC} (h : ASum A C D) : ALt A D := by
  obtain ⟨a, o, c, x, hac, hx, rfl, _, rfl⟩ := h
  exact ⟨x, hx, AngleCong.refl hF (propInt hF.incidence hac hx).1⟩
lemma IsAngleSum.lt_right {A C D : AngleClass hF hDrop} (h : IsAngleSum hF hDrop A C D) :
    ALt C D := (h.comm hF hDrop).lt_left hF hDrop
theorem IsAngleSum.assoc {A C D AC_sum ACD : AC} (h1 : ASum A C AC_sum) (h2 : ASum AC_sum D ACD) :
    ∃ CD : AC, ASum C D CD ∧ ASum A CD ACD := by
  obtain ⟨a, o, c, y, hac, hy, hAB_eq, rfl, rfl⟩ := h2
  obtain ⟨a', o', y', x', ha'y', hx', hA_eq, hC_eq, hAB_eq'⟩ := h1
  obtain ⟨x, hx_aoy, hcong_x, hcong_y⟩ :=
    exists_interior_copy hF hDrop hx' (exA (hAB_eq'.trans hAB_eq.symm))
  obtain ⟨hx_aoc, hy_xoc⟩ :=
    angleInterior_nested hF.incidence hF.betweenness hF.planeSep hac hy hx_aoy
  have hnc_xoc := (propInt hF.incidence hac hx_aoc).2
  exact ⟨mkA hnc_xoc, ⟨x, o, c, y, hnc_xoc, hy_xoc, (sndA (hcong_y.symm hF)).trans hC_eq, rfl, rfl⟩,
    ⟨a, o, c, x, hac, hx_aoc, (sndA (hcong_x.symm hF)).trans hA_eq, rfl, rfl⟩⟩
private lemma exists_angle_sub {A D : AC} (hlt : ALt A D) : ∃ C : AC, ASum A C D := by
  refine Quotient.inductionOn₂ A D (fun α δ ⟨x, hx_int, hcong⟩ ↦ ?_) hlt
  exact ⟨mkA (propInt hF.incidence δ.proper hx_int).2,
    δ.left, δ.vertex, δ.right, x, δ.proper, hx_int, Quotient.sound (hcong.symm hF), rfl, rfl⟩
theorem IsAngleSum.unique {A C D₁ D₂ : AC} (h₁ : ASum A C D₁) (h₂ : ASum A C D₂) : D₁ = D₂ := by
  suffices hnot_lt : ∀ {U V : AC}, ASum A C U → ASum A C V → ¬ ALt U V by
    rcases ltTri D₁ D₂ with hlt | heq | hgt
    exacts [absurd hlt (hnot_lt h₁ h₂), heq, absurd hgt (hnot_lt h₂ h₁)]
  intro U V hU hV hUV; let hL := hF.incidence; obtain ⟨a, o, c, x₂, hac, hx₂, hA₂, hC₂, rfl⟩ := hV
  obtain ⟨a', o', y', x', ha'y', hx', hA₁, hC₁, rfl⟩ := hU
  obtain ⟨y, hy_int, hUy⟩ : ProperAngleLt B cong ⟨a', o', y', ha'y'⟩ ⟨a, o, c, hac⟩ := hUV
  obtain ⟨x₁, hx₁_aoy, hcong_x, hcong_y⟩ := exists_interior_copy hF hDrop hx' hUy
  obtain ⟨hx₁_aoc, hy_x₁oc⟩ := angleInterior_nested hL hF.betweenness hF.planeSep hac hy_int hx₁_aoy
  have hray_x := unique_ray_on_side hF hDrop (propInt hL hac hx₂).1 (n12 hL hac).symm
    (hx₁_aoc.1.trans hF.betweenness hF.planeSep (hx₂.1.symm hF.betweenness))
    (((exA (hA₂.trans hA₁.symm)).trans hF hDrop hcong_x).symm hF)
    (AngleCong.refl hF (propInt hL hac hx₂).1)
  have hcong_x₁c : angCong x₁ o c x₂ o c := (AngleCong.refl hF (propInt hL hac hx₂).2).of_ray_eq
      (propInt hL hac hx₁_aoc).2 (propInt hL hac hx₂).2 hray_x rfl rfl rfl
  exact ltIrrefl (mkA (propInt hL hac hx₁_aoc).2)
    ⟨y, hy_x₁oc, (hcong_x₁c.trans hF hDrop (exA (hC₂.trans hC₁.symm))).trans hF hDrop hcong_y⟩
local notation "sComm" => IsAngleSum.comm hF hDrop
local notation "sUniq" => IsAngleSum.unique hF hDrop
local notation "sAssoc" => IsAngleSum.assoc hF hDrop
/-- Strict monotonicity of partial angle addition (`Eucl.tex` Section 7). -/
lemma isAngleSum_lt_of_lt {A₁ B₁ C₁ A₂ B₂ C₂ : AC} (h1 : ASum A₁ B₁ C₁) (h2 : ASum A₂ B₂ C₂)
    (hA : ALe A₁ A₂) (hB_le : ALe B₁ B₂) (hstrict : ALt A₁ A₂ ∨ ALt B₁ B₂) : ALt C₁ C₂ := by
  suffices hstep : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : AC}, ASum X₁ Y₁ Z₁ → ASum X₂ Y₂ Z₂ →
      ALt X₁ X₂ → ALe Y₁ Y₂ → ALt Z₁ Z₂ from
    hstrict.elim (fun h ↦ hstep h1 h2 h hB_le) (fun h ↦ hstep (sComm h1) (sComm h2) h hA)
  intro X₁ Y₁ Z₁ X₂ Y₂ Z₂ hs1 hs2 hltX hleY; obtain ⟨D, hD⟩ := exists_angle_sub hF hDrop hltX
  obtain ⟨E, hE, hX₁E⟩ := sAssoc hD hs2; have hltY : ALt Y₁ E := by
    rcases hleY with rfl | hltY; exacts [hE.lt_right hF hDrop, ltTrans hltY (hE.lt_right hF hDrop)]
  obtain ⟨F, hF_sum⟩ := exists_angle_sub hF hDrop hltY
  obtain ⟨Z'₁, hZ'₁, hZ'₁F⟩ := sAssoc (sComm hF_sum) (sComm hX₁E)
  rw [sUniq hs1 (sComm hZ'₁)]; exact (sComm hZ'₁F).lt_left hF hDrop
local notation "sumLt" => isAngleSum_lt_of_lt hF hDrop
/-- **Subtraction of angles** (`Eucl.tex` §7): unique `C` with `IsAngleSum A C D` for `A < D`. -/
theorem existsUnique_angle_sub {A D : AC} (hlt : ALt A D) : ∃! C : AC, ASum A C D := by
  obtain ⟨C₀, hC₀⟩ := exists_angle_sub hF hDrop hlt; refine ⟨C₀, hC₀, fun C₁ hC₁ ↦ ?_⟩
  rcases ltTri C₁ C₀ with h | heq | h
  exacts [absurd (sumLt hC₁ hC₀ (Or.inl rfl) (Or.inr h) (Or.inr h)) (ltIrrefl D), heq,
    absurd (sumLt hC₀ hC₁ (Or.inl rfl) (Or.inr h) (Or.inr h)) (ltIrrefl D)]
/-- All right angles are congruent (`Eucl.tex` Section 7). -/
theorem rightAngle_angleCong (hF : EuclidFoundation L B cong) {a b c a' b' c' : P}
    (hrt : IsRightAngle L B cong a b c) (hrt' : IsRightAngle L B cong a' b' c') :
    angCong a b c a' b' c' := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  have hnc := hrt.not_areCollinear; have hnc' := hrt'.not_areCollinear
  have hba := (n12 hL hnc).symm; have hbc := n23 hL hnc
  obtain ⟨a₁, ⟨ha₁_r, hba₁⟩, _⟩ := exRay hC hba (n12 hL hnc').symm
  obtain ⟨c₁, ⟨hc₁_r, hbc₁⟩, _⟩ := exRay hC hbc (n23 hL hnc')
  have hrt₁ := hrt.of_ray_eq hL hB ha₁_r.2 hc₁_r.2 (rayEq hB hL hba ha₁_r) (rayEq hB hL hbc hc₁_r)
  exact (AngleCong.of_sss hF hrt₁.not_areCollinear hnc'
    (hC.symm hba₁) (hC.symm hbc₁) (hC.symm (hF.axiomR1 hrt₁ hrt' hba₁ hbc₁))).of_ray_eq hnc hnc'
    (rayEq hB hL hba ha₁_r).symm (rayEq hB hL hbc hc₁_r).symm rfl rfl
/-- Existence of at least one right angle (`Eucl.tex` Section 6/7). -/
theorem exists_rightAngle (hF : EuclidFoundation L B cong) :
    ∃ a b c : P, IsRightAngle L B cong a b c := by
  let hL := hF.incidence; obtain ⟨o, e, s, hoe, _, _, hnc⟩ := hL.exists_noncollinear
  obtain ⟨u, _, p, _, _, _, hpair⟩ :=
    exists_pairedRightAngles hF (lMem hL hoe) (lLeft o e) (notColLine hL hnc)
  exact ⟨u, o, p, hpair.isRightAngle_left hL hF.betweenness⟩
/-- The canonical congruence class `R` of right angles (`Eucl.tex` Section 7). -/
noncomputable def rightAngleClass : AngleClass hF hDrop := AngleClass.mk' hF hDrop
  (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_rightAngle hF)))).not_areCollinear
local notation "RAng" => rightAngleClass hF hDrop
theorem mk'_eq_rightAngleClass_iff {a b c : P} (hnc : IsProperAngle L a b c) :
    AngleClass.mk' hF hDrop hnc = rightAngleClass hF hDrop ↔ IsRightAngle L B cong a b c := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  refine ⟨fun heq ↦ ?_, fun hrt ↦ ?_⟩
  · have hcong := exA heq; have hrt_uvw :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (exists_rightAngle hF)))
    have hba := (n12 hL hnc).symm; have hbc := n23 hL hnc
    obtain ⟨p, q, s, hpl, _, hss_sc, hpair⟩ :=
      exists_pairedRightAngles hF (lMem hL hba) (lLeft b a) (notColLine hL (fun h ↦ hnc h.perm₁₂))
    have hrt_p := hpair.isRightAngle_left hL hB; have hbs := n23 hL hrt_p.not_areCollinear
    have hrt_abs : IsRightAngle L B cong a b s := by
      rcases lineThrough_trichotomy hL hB hba hpl with hpb | hp_r | hpba
      · exact absurd hpb (hB.ne₁₂ hpair.1)
      · exact hrt_p.of_ray_eq hL hB hba.symm hbs.symm (rayEq hB hL hba hp_r).symm rfl
      · have ha_q := mem_openRay_opp_of_between hF hpair.1
          ((eq_lineThrough_of_mem_left hL hba (hB.ne₁₂ hpair.1).symm hpl).symm ▸ lRight b a)
          (not_mem_ray_of_between hF (hB.symm hpba))
        exact (hpair.isRightAngle_right hL hB hC).of_ray_eq hL hB hba.symm hbs.symm
          (rayEq hB hL (hB.ne₂₃ hpair.1) ha_q) rfl
    obtain ⟨c', ⟨hc'_r, hbc'⟩, _⟩ := exRay hC hbs hbc
    have hrt_abc' := hrt_abs.of_ray_eq hL hB hba.symm hc'_r.2 rfl (rayEq hB hL hbs hc'_r)
    obtain ⟨u₁, ⟨hu₁_r, hvu₁⟩, _⟩ := exRay hC (n12 hL hrt_uvw.not_areCollinear).symm hba
    obtain ⟨w₁, ⟨hw₁_r, hvw₁⟩, _⟩ := exRay hC (n23 hL hrt_uvw.not_areCollinear) hbc
    have hac_u₁w₁ := (angleCong_iff_forall_rays hF hDrop hnc hrt_uvw.not_areCollinear).mp hcong
      a (tRay hba) c (tRay hbc) u₁ hu₁_r w₁ hw₁_r hvu₁ hvw₁
    have hac'_u₁w₁ := (angleCong_iff_forall_rays hF hDrop hrt_abc'.not_areCollinear
      hrt_uvw.not_areCollinear).mp (rightAngle_angleCong hF hrt_abc' hrt_uvw)
      a (tRay hba) c' (tRay (Ne.symm hc'_r.2)) u₁ hu₁_r w₁ hw₁_r hvu₁ (hC.trans hvw₁ (hC.symm hbc'))
    exact (theorem3_same_side_rigidity hF (hC.cong_comm hbc')
      (hC.cong_comm (hC.trans (hC.symm hac'_u₁w₁) hac_u₁w₁))
      (sameSide_openRay_left hL hB hF.planeSep hba hss_sc hc'_r)) ▸ hrt_abc'
  · exact Quotient.sound (rightAngle_angleCong hF hrt (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (exists_rightAngle hF)))))
/-- `C` is the **supplement** of `A` (`Eucl.tex` Section 7). -/
@[expose] def IsSupplement (A C : AC) : Prop :=
  ∃ (a o b c : P) (_ : B a o b) (_ : c ∉ lTh a b) (haoc : propAng a o c) (hcob : propAng c o b),
    AngleClass.mk' hF hDrop haoc = A ∧ AngleClass.mk' hF hDrop hcob = C
theorem existsUnique_supplement (A : AC) : ∃! C : AC, IsSupplement hF hDrop A C := by
  let hL := hF.incidence; let hB := hF.betweenness; let hC := hF.congruence
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, IsSupplement hF hDrop A C₀ := by
    refine Quotient.inductionOn A fun α ↦ ?_; obtain ⟨b, haob⟩ := hB.exists_extend (n12 hL α.proper)
    have hc : α.right ∉ lTh α.left b := fun hmem ↦ α.proper <|
      (colMem hL (n12 hL α.proper) α.right).mpr ((lineThrough_eq_of_between hL hB haob).1 ▸ hmem)
    obtain ⟨haoc, hcob⟩ := properAngles_of_between hL hB haob hc
    exact ⟨mkA hcob, α.left, α.vertex, b, α.right, haob, hc, haoc, hcob, rfl, rfl⟩
  refine ⟨C₀, hC₀, fun C₁ hC₁ ↦ ?_⟩
  obtain ⟨a₁, o₁, b₁, c₁, haob₁, _, haoc₁, hcob₁, hA₁, rfl⟩ := hC₁
  obtain ⟨a₂, o₂, b₂, c₂, haob₂, hc₂, haoc₂, hcob₂, hA₂, rfl⟩ := hC₀
  have hoa₂ := (hB.ne₁₂ haob₂).symm; have hob₂ := hB.ne₂₃ haob₂; have hc₂_oa₂ : c₂ ∉ lTh o₂ a₂ :=
    (lComm a₂ o₂ ▸ (lineThrough_eq_of_between hL hB haob₂).1).symm ▸ hc₂
  obtain ⟨a'₂, c''₂, ha'₂_r, hss_c''₂, hoa'₂, hoc''₂, hac''₂, hcong_tri⟩ :=
    exists_triangle_copy_on_side hF hDrop haoc₁ hoa₂ hc₂_oa₂
  obtain ⟨b'₂, ⟨hb'₂_r, hob'₂⟩, _⟩ := exRay hC hob₂ (hB.ne₂₃ haob₁)
  have ha'₂_bet : B a'₂ o₂ b₂ := between_of_mem_openRay_between hB haob₂ ha'₂_r
  have ha'₂b'₂_bet : B a'₂ o₂ b'₂ :=
    hB.symm (between_of_mem_openRay_between hB (hB.symm ha'₂_bet) hb'₂_r)
  have hb₁_a₁o₁ := (colMem hL (hB.ne₁₂ haob₁) b₁).mp (hB.areCollinear haob₁)
  have hb'₂_a'₂o₂ := (colMem hL (hB.ne₁₂ ha'₂b'₂_bet) b'₂).mp (hB.areCollinear ha'₂b'₂_bet)
  have hφb : lineTransport hL hB hC (hB.ne₁₂ haob₁) (hB.ne₁₂ ha'₂b'₂_bet)
      (hC.cong_comm (hC.symm hoa'₂)) ⟨b₁, hb₁_a₁o₁⟩ = ⟨b'₂, hb'₂_a'₂o₂⟩ := by
    let y := lineTransport hL hB hC (hB.ne₁₂ haob₁) (hB.ne₁₂ ha'₂b'₂_bet)
      (hC.cong_comm (hC.symm hoa'₂)) ⟨b₁, hb₁_a₁o₁⟩
    have hy_bet : B a'₂ o₂ y.1 := by
      have h := lineTransport_between hF (hB.ne₁₂ haob₁) (hB.ne₁₂ ha'₂b'₂_bet)
        (hC.cong_comm (hC.symm hoa'₂)) (lLeft a₁ o₁) (lRight a₁ o₁) hb₁_a₁o₁ haob₁
      rwa [lineTransport_left, lineTransport_right] at h
    have hy_oa'₂ : y.1 ∈ lTh o₂ a'₂ := lComm a'₂ o₂ ▸ y.2
    have hy_r := mem_openRay_opp_of_between hF ha'₂_bet hy_oa'₂
      (not_mem_ray_of_between hF (hB.symm hy_bet))
    have hoy : cong o₂ y.1 o₁ b₁ := by
      have h := lineTransport_cong hL hB hC (hB.ne₁₂ haob₁) (hB.ne₁₂ ha'₂b'₂_bet)
        (hC.cong_comm (hC.symm hoa'₂)) ⟨o₁, lRight a₁ o₁⟩ ⟨b₁, hb₁_a₁o₁⟩
      rwa [lineTransport_right] at h
    exact Subtype.ext ((exRay hC hob₂ (hB.ne₂₃ haob₁)).unique ⟨hy_r, hoy⟩ ⟨hb'₂_r, hob'₂⟩)
  have hbc''₂ : cong b'₂ c''₂ b₁ c₁ := by
    have h4 := theorem4_triangle_side_lines_cong hF hDrop hcong_tri.1 hcong_tri.2.1
      (hC.cong_comm (hC.symm hoa'₂)) (hC.symm hoc''₂) (hC.cong_comm hac''₂)
      ⟨.ab, b₁, hb₁_a₁o₁⟩ ⟨.ca, c₁, lLeft c₁ a₁⟩
    dsimp only [triangleSideTransport] at h4; rwa [hφb, lineTransport_left] at h4
  have hray_c₂ :=
    unique_ray_on_side hF hDrop haoc₁ hoa₂ (hss_c''₂.symm hB) (exA (hA₂.trans hA₁.symm))
    ((hcong_tri.symm hF).of_ray_eq (fun h ↦ hss_c''₂.2.1 ((colMem hL hoa₂ c''₂).mp h.perm₁₂))
      haoc₁ (rayEq hB hL hoa₂ ha'₂_r).symm rfl rfl rfl)
  have hc''₂_r' : c''₂ ∈ ray B o₂ c₂ \ {o₂} :=
    ⟨hray_c₂ ▸ target_mem_ray B o₂ c''₂, (n23 hL hcong_tri.2.1).symm⟩
  exact Quotient.sound ((AngleCong.of_sss hF hcob₁
    (notColRay hL hB hcob₂ hc''₂_r' hb'₂_r) hoc''₂ hob'₂ (hC.cong_comm hbc''₂)).of_ray_eq
    hcob₁ hcob₂ rfl rfl (rayEq hB hL (n12 hL hcob₂).symm hc''₂_r').symm
    (rayEq hB hL hob₂ hb'₂_r).symm)
/-- The canonical supplement `180° - A` of an angle congruence class `A` (`Eucl.tex` Section 7). -/
noncomputable def supplement (A : AC) : AC :=
  Classical.choose (existsUnique_supplement hF hDrop A).exists
local notation "supp" => supplement hF hDrop
lemma supplement_spec (A : AC) : IsSupplement hF hDrop A (supp A) :=
  Classical.choose_spec (existsUnique_supplement hF hDrop A).exists
lemma supplement_unique {A C : AC} (h : IsSupplement hF hDrop A C) : supp A = C :=
  (existsUnique_supplement hF hDrop A).unique (supplement_spec hF hDrop A) h
local notation "suppUniq" => supplement_unique hF hDrop
@[simp] lemma supplement_supplement (A : AC) : supp (supp A) = A := by
  obtain ⟨a, o, b, c, haob, hc, haoc, hcob, hA, hS⟩ := supplement_spec hF hDrop A
  exact suppUniq ⟨b, o, a, c, hF.betweenness.symm haob, lComm a b ▸ hc, properAngle_swap hcob,
    properAngle_swap haoc, (sndA (AngleCong.swap_sides hF (properAngle_swap hcob))).trans hS,
    (sndA (AngleCong.swap_sides hF (properAngle_swap haoc))).trans hA⟩
@[simp] lemma supplement_rightAngleClass :
    supp (rightAngleClass hF hDrop) = rightAngleClass hF hDrop := by
  let hL := hF.incidence; let hB := hF.betweenness
  obtain ⟨o, e, s, hoe, _, _, hnc⟩ := hL.exists_noncollinear; obtain ⟨a, b, c, _, _, _, hpair⟩ :=
    exists_pairedRightAngles hF (lMem hL hoe) (lLeft o e) (notColLine hL hnc)
  have hcab : c ∉ lTh a b :=
    fun hc ↦ hpair.2.2.1 <| (lineThrough_eq_of_between hL hB hpair.1).1 ▸ hc
  obtain ⟨haoc, hcob⟩ := properAngles_of_between hL hB hpair.1 hcab
  exact suppUniq ⟨a, o, b, c, hpair.1, hcab, haoc, hcob,
    (mk'_eq_rightAngleClass_iff hF hDrop haoc).mpr (hpair.isRightAngle_left hL hB),
    (mk'_eq_rightAngleClass_iff hF hDrop hcob).mpr
      (hpair.isRightAngle_right hL hB hF.congruence).symm⟩
lemma isAngleSum_supplement_of_isAngleSum {A U D : AC} (h : ASum A U D) :
    ASum (supp D) U (supp A) := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep
  obtain ⟨a, o, b, x, haob_nc, hx, rfl, rfl, rfl⟩ := h
  obtain ⟨a', haoa'⟩ := hB.exists_extend (n12 hL haob_nc)
  obtain ⟨hl_ao, hl_oa'⟩ := lineThrough_eq_of_between hL hB haoa'
  have hb_aa' : b ∉ lTh a a' := fun hb ↦ haob_nc ((colMem hL (n12 hL haob_nc) b).mpr (hl_ao ▸ hb))
  have hx_aa' : x ∉ lTh a a' :=
    fun hx_in ↦ (propInt hL haob_nc hx).1 ((colMem hL (n12 hL haob_nc) x).mpr (hl_ao ▸ hx_in))
  obtain ⟨haob_p, hboa'⟩ := properAngles_of_between hL hB haoa' hb_aa'
  obtain ⟨haox_p, hxoa'⟩ := properAngles_of_between hL hB haoa' hx_aa'
  obtain ⟨u, hu_r, haxb⟩ := xbar hL hB hPS haob_nc hx; have hox := n23 hL haox_p
  have hxob_p := (propInt hL haob_nc hx).2; have hopp_ab : OppositeSide L B (lTh o x) a b :=
    ⟨lMem hL hox, notColLine hL (fun h ↦ haox_p h.rot.rot),
     notColLine hL (fun h ↦ hxob_p h.perm₁₂), u, raySub hB hL o x hox hu_r, haxb⟩
  have hb_int : b ∈ angInt a' o x := angleInterior_comm L B x o a' ▸
    ⟨(hopp_ab.symm hB).trans_oppositeSide hB hPS
       ⟨lMem hL hox, hopp_ab.2.1, notColLine hL (fun h ↦ hxoa' h.perm₁₂), o, lLeft o x, haoa'⟩,
     (hl_ao.trans hl_oa'.symm) ▸ lComm a o ▸ hx.1.symm hB⟩
  rw [suppUniq ⟨a, o, a', b, haoa', hb_aa', haob_p, hboa', rfl, rfl⟩,
    suppUniq ⟨a, o, a', x, haoa', hx_aa', haox_p, hxoa', rfl, rfl⟩]
  exact ⟨a', o, x, b, properAngle_swap hxoa', hb_int,
    sndA (AngleCong.swap_sides hF (properAngle_swap hboa')),
    sndA (AngleCong.swap_sides hF (properAngle_swap hxob_p)),
    sndA (AngleCong.swap_sides hF (properAngle_swap hxoa'))⟩
lemma supplement_lt_iff {A D : AC} : ALt (supp D) (supp A) ↔ ALt A D := by
  suffices hfwd : ∀ {U V : AC}, ALt U V → ALt (supp V) (supp U) from
    ⟨fun h ↦ by simpa [supplement_supplement] using hfwd h, hfwd⟩
  intro U V hlt; obtain ⟨W, hW, _⟩ := existsUnique_angle_sub hF hDrop hlt
  exact (isAngleSum_supplement_of_isAngleSum hF hDrop hW).lt_left hF hDrop
/-- **Existence of angle sums** (`Eucl.tex` Section 7): `A + C` exists whenever `C < 180° - A`. -/
theorem exists_angle_add {A C : AC} (hlt : ALt C (supp A)) : ∃ D : AC, ASum A C D := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep
  obtain ⟨a, o, b, c, haob, _, haoc, hcob, hA, hS⟩ := supplement_spec hF hDrop A
  refine Quotient.inductionOn C (fun γ hlt ↦ ?_) hlt; rw [← hS] at hlt
  obtain ⟨x, hx_int, hCx⟩ : ProperAngleLt B cong γ ⟨c, o, b, hcob⟩ := hlt
  obtain ⟨hl_ao, hl_ob⟩ := lineThrough_eq_of_between hL hB haob
  have hx_ab : x ∉ lTh a b := fun hx_mem ↦ hx_int.2.2.1 (hl_ob ▸ hx_mem)
  obtain ⟨haox_p, hxob_p⟩ := properAngles_of_between hL hB haob hx_ab
  have hcox_p := (propInt hL hcob hx_int).1; obtain ⟨u, hu_r, hcub⟩ := xbar hL hB hPS hcob hx_int
  have hox := n23 hL haox_p; have hb_ox := notColLine hL (fun h ↦ hxob_p h.perm₁₂)
  have hc_int : c ∈ angInt a o x := ⟨lComm o a ▸ hl_ao.symm ▸ hl_ob ▸ (hx_int.2.symm hB),
    OppositeSide.trans_oppositeSide hB hPS
      ⟨lMem hL hox, notColLine hL (fun h ↦ hcox_p h.rot.rot),
       hb_ox, u, raySub hB hL o x hox hu_r, hcub⟩
      ⟨lMem hL hox, hb_ox, notColLine hL (fun h ↦ haox_p h.rot.rot), o, lLeft o x, hB.symm haob⟩⟩
  exact ⟨mkA haox_p, a, o, x, c, haox_p, hc_int, hA, sndA (hCx.symm hF), rfl⟩
/-- Partial sum `A + C` defined whenever `C < supplement A`. -/
noncomputable def angleAdd (A C : AC) (hlt : ALt C (supp A)) : AC :=
  Classical.choose (exists_angle_add hF hDrop hlt)
lemma angleAdd_spec (A C : AC) (hlt : ALt C (supp A)) : ASum A C (angleAdd hF hDrop A C hlt) :=
  Classical.choose_spec (exists_angle_add hF hDrop hlt)

end AngleOrderAdditionAndMagnitude
end Papers.arxiv_2501_17406
