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

public import Papers.arxiv_2501_17406.Foundations

/-!
# Angle Interiors, Right Angles, Rhombus Diagonals, and Perpendiculars

This module formalizes Sections 5 and 6 of Peter M. Johnson, *An analysis of Euclid's geometrical
foundations* (`arXiv:2501.17406`) under standard Lean axioms: angle interiors and the Crossbar
Theorem from plane separation and segment convexity, symmetry and ray-invariance of right angles,
existence of paired right angles on either side of a line, rhombus diagonals (Theorem 2), pairing
of right-angled triangles into isosceles triangles via Axiom R1, uniqueness of perpendicular lines
through a point on a line (Corollary 1), perpendicular bisectors of chords, and the fact that two
distinct circles intersect in at most two points (Corollary 2 / Euclid III.10).

## Main declarations

- `angleInterior`, `mem_angleInterior_of_between`, `crossbar_intersection`, `crossbar_existsUnique`.
- `ArePairedRightAngles.symm`, `IsRightAngle.symm`, `IsRightAngle.of_ray_eq`,
  `exists_pairedRightAngles`, `IsRightAngle.paired_opposite`.
- `IsRhombus`, `ArePerpLines`, `ArePerpLines.symm`, `arePerpLines_iff_exists_rightAngle`.
- `theorem2_rhombus_diagonals`, `corollary1_existsUnique_perp_line`,
  `chord_perp_bisector_passes_through_center`, `corollary2_circles_inter_at_most_two`.

## Source correspondence

- `Eucl.tex` (`arXiv:2501.17406`, Sections 5--6):
  - Section 5 (`Angles in Euclidean geometry`): `angleInterior`, `mem_angleInterior_of_between`,
    `crossbar_intersection`, `crossbar_existsUnique`.
  - Section 6 (`Right angles`): `ArePairedRightAngles.symm`, `IsRightAngle.symm`,
    `IsRightAngle.of_ray_eq`, `exists_pairedRightAngles`, `IsRhombus`, `ArePerpLines`,
    `theorem2_rhombus_diagonals` (Theorem 2), `IsRightAngle.paired_opposite`,
    `corollary1_existsUnique_perp_line` (Corollary 1), `chord_perp_bisector_passes_through_center`,
    `corollary2_circles_inter_at_most_two` (Corollary 2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_17406

open BirkhoffGeometry

section PrivateHelpers

variable {P : Type*}

private lemma not_mem_lineThrough_of_not_areCollinear {L : Set (Set P)}
    (hL : IsIncidenceGeometry L) {a b c : P} (hnc : ¬ AreCollinear L a b c) :
    c ∉ lineThrough L a b := by
  have hab : a ≠ b := ne₁₂_of_not_areCollinear hL hnc
  intro hc
  exact hnc ((areCollinear_iff_mem_lineThrough hL hab c).mpr hc)

private lemma eq_lineThrough_of_mem_ray {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {o a b : P}
    (hoa : o ≠ a) (hb : b ∈ ray B o a \ {o}) : lineThrough L o b = lineThrough L o a :=
  (eq_lineThrough_of_mem hL (Ne.symm hb.2) (lineThrough_mem hL hoa)
    (mem_lineThrough_left L o a) (hB.ray_subset_lineThrough hL o a hoa hb.1)).symm

private lemma between_of_mem_openRay_of_between {L : Set (Set P)} {B : P → P → P → Prop}
    (hB : BetweennessAxioms L B) {o a b c : P} (hcoa : B c o a) (hb : b ∈ ray B o a \ {o}) :
    B c o b := by
  rcases hb.1 with rfl | rfl | hob | hba
  · exact absurd rfl hb.2
  · exact hcoa
  · exact hB.symm (hB.trans_inner_right (hB.symm hob) (hB.symm hcoa))
  · exact hB.trans_of_between_left hcoa hba

private lemma exists_ne_mem_of_mem_lines {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) (hPS : HasPlaneSeparation L B)
    {l : Set P} (hl : l ∈ L) {m : P} (hm : m ∈ l) : ∃ p ∈ l, p ≠ m := by
  obtain ⟨x, y, z, _, _, _, hnc⟩ := hL.exists_noncollinear
  have exists_pair : ∃ u v : P, ¬ AreCollinear L m u v := by
    by_cases hmx : m = x
    · subst hmx; exact ⟨y, z, hnc⟩
    · by_cases hmy : m = y
      · subst hmy; exact ⟨x, z, fun h ↦ hnc h.perm₁₂⟩
      · by_cases hcol : AreCollinear L m x y
        · refine ⟨x, z, fun hcol' ↦ hnc ?_⟩
          have hly : y ∈ lineThrough L m x :=
            (areCollinear_iff_mem_lineThrough hL hmx y).mp hcol
          have hlz : z ∈ lineThrough L m x :=
            (areCollinear_iff_mem_lineThrough hL hmx z).mp hcol'
          exact ⟨lineThrough L m x, lineThrough_mem hL hmx,
            mem_lineThrough_right L m x, hly, hlz⟩
        · exact ⟨x, y, hcol⟩
  obtain ⟨u, v, hnc_m⟩ := exists_pair
  have hum : u ≠ m := (ne₁₂_of_not_areCollinear hL hnc_m).symm
  have hvm : v ≠ m := (ne₁₃_of_not_areCollinear hL hnc_m).symm
  by_cases hul : u ∈ l
  · exact ⟨u, hul, hum⟩
  by_cases hvl : v ∈ l
  · exact ⟨v, hvl, hvm⟩
  have h_opp : ∃ w : P, OppositeSide L B l u w ∧ m ∉ lineThrough L u w := by
    by_cases hss : SameSide L B l u v
    · obtain ⟨w, hvmw⟩ := hB.exists_extend hvm
      have hwm : w ≠ m := (hB.ne₂₃ hvmw).symm
      have hwl : w ∉ l := fun hwl ↦ hvl
        ((eq_lineThrough_of_mem hL hwm hl hwl hm).symm ▸
          (areCollinear_iff_mem_lineThrough hL hwm v).mp (hB.areCollinear hvmw).perm₁₃)
      have hopp_vw : OppositeSide L B l v w := ⟨hl, hvl, hwl, m, hm, hvmw⟩
      refine ⟨w, hss.trans_oppositeSide hB hPS hopp_vw, fun hm_uw ↦ hnc_m ?_⟩
      have huw : u ≠ w := by
        rintro rfl
        obtain ⟨_, _, _, q, hql, hvqu⟩ := hopp_vw
        exact hss.2.2.2 ⟨q, hql, hB.symm hvqu⟩
      have hcol_uwm : AreCollinear L u w m :=
        (areCollinear_iff_mem_lineThrough hL huw m).mpr hm_uw
      have hcol_mwv : AreCollinear L m w v := (hB.areCollinear hvmw).perm₁₂.perm₂₃
      have hv_mw : v ∈ lineThrough L m w :=
        (areCollinear_iff_mem_lineThrough hL hwm.symm v).mp hcol_mwv
      have hu_mw : u ∈ lineThrough L m w :=
        (areCollinear_iff_mem_lineThrough hL hwm.symm u).mp hcol_uwm.perm₁₃
      exact ⟨lineThrough L m w, lineThrough_mem hL hwm.symm,
        mem_lineThrough_left L m w, hu_mw, hv_mw⟩
    · exact ⟨v, (oppositeSide_iff_not_sameSide hl hul hvl).mpr hss,
        not_mem_lineThrough_of_not_areCollinear hL (fun h ↦ hnc_m h.rot.rot)⟩
  obtain ⟨w, ⟨_, _, _, p, hpl, hupw⟩, hm_uw⟩ := h_opp
  refine ⟨p, hpl, fun hpm ↦ hm_uw ?_⟩
  subst hpm
  exact (areCollinear_iff_mem_lineThrough hL (hB.ne₁₃ hupw) p).mp
    (hB.areCollinear hupw).perm₂₃

end PrivateHelpers

section AngleInteriorsAndCrossbar

variable {P : Type*}

/-- The interior of the angle `∠aoc` (with non-collinear rays `ray B o a` and `ray B o c`):
points lying on the same side of `lineThrough L o a` as `c` and on the same side of
`lineThrough L o c` as `a`. -/
@[expose] def angleInterior (L : Set (Set P)) (B : P → P → P → Prop) (a o c : P) : Set P :=
  {x : P | SameSide L B (lineThrough L o a) x c ∧ SameSide L B (lineThrough L o c) x a}

lemma angleInterior_def (L : Set (Set P)) (B : P → P → P → Prop) (a o c : P) :
    angleInterior L B a o c =
      {x : P | SameSide L B (lineThrough L o a) x c ∧ SameSide L B (lineThrough L o c) x a} :=
  rfl

@[simp, grind =] lemma mem_angleInterior_iff {L : Set (Set P)} {B : P → P → P → Prop}
    {a o c x : P} :
    x ∈ angleInterior L B a o c ↔
      SameSide L B (lineThrough L o a) x c ∧ SameSide L B (lineThrough L o c) x a :=
  Iff.rfl

lemma angleInterior_comm (L : Set (Set P)) (B : P → P → P → Prop) (a o c : P) :
    angleInterior L B a o c = angleInterior L B c o a := by
  ext x; simp only [mem_angleInterior_iff]; tauto

lemma angleInterior_congr_rays {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) (hPS : HasPlaneSeparation L B)
    {a o c a' c' : P} (hnc : ¬ AreCollinear L a o c)
    (ha' : a' ∈ ray B o a \ {o}) (hc' : c' ∈ ray B o c \ {o}) :
    angleInterior L B a' o c' = angleInterior L B a o c := by
  have hoa : o ≠ a := (ne₁₂_of_not_areCollinear hL hnc).symm
  have hoc : o ≠ c := ne₂₃_of_not_areCollinear hL hnc
  have hc_oa : c ∉ lineThrough L o a :=
    not_mem_lineThrough_of_not_areCollinear hL (fun h ↦ hnc h.perm₁₂)
  have ha_oc : a ∉ lineThrough L o c :=
    not_mem_lineThrough_of_not_areCollinear hL (fun h ↦ hnc h.rot.rot)
  have hline_a : lineThrough L o a' = lineThrough L o a :=
    eq_lineThrough_of_mem_ray hL hB hoa ha'
  have hline_c : lineThrough L o c' = lineThrough L o c :=
    eq_lineThrough_of_mem_ray hL hB hoc hc'
  have hss_c : SameSide L B (lineThrough L o a) c c' :=
    SameSide.of_mem_openRay hL hB (lineThrough_mem hL hoa) (mem_lineThrough_left L o a) hc_oa hc'
  have hss_a : SameSide L B (lineThrough L o c) a a' :=
    SameSide.of_mem_openRay hL hB (lineThrough_mem hL hoc) (mem_lineThrough_left L o c) ha_oc ha'
  ext x
  simp only [mem_angleInterior_iff, hline_a, hline_c]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.trans hB hPS (hss_c.symm hB), h2.trans hB hPS (hss_a.symm hB)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.trans hB hPS hss_c, h2.trans hB hPS hss_a⟩⟩

private lemma sameSide_of_between_noncollinear {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {a o c x : P}
    (hnc : ¬ AreCollinear L a o c) (haxc : B a x c) :
    SameSide L B (lineThrough L o a) x c := by
  have hoa : o ≠ a := (ne₁₂_of_not_areCollinear hL hnc).symm
  have hac : a ≠ c := ne₁₃_of_not_areCollinear hL hnc
  have hc_oa : c ∉ lineThrough L o a :=
    not_mem_lineThrough_of_not_areCollinear hL (fun h ↦ hnc h.perm₁₂)
  have hl_oa : lineThrough L o a ∈ L := lineThrough_mem hL hoa
  have hl_ac : lineThrough L a c ∈ L := lineThrough_mem hL hac
  have hx_ac : x ∈ lineThrough L a c :=
    (areCollinear_iff_mem_lineThrough hL hac x).mp (hB.areCollinear haxc).perm₂₃
  have hx_oa : x ∉ lineThrough L o a := by
    intro hx_oa
    have hline : lineThrough L o a = lineThrough L a c :=
      (eq_lineThrough_of_mem hL (hB.ne₁₂ haxc) hl_oa
        (mem_lineThrough_right L o a) hx_oa).trans
        (eq_lineThrough_of_mem hL (hB.ne₁₂ haxc) hl_ac
          (mem_lineThrough_left L a c) hx_ac).symm
    exact hc_oa (hline ▸ mem_lineThrough_right L a c)
  refine ⟨hl_oa, hx_oa, hc_oa, fun ⟨z, hz_oa, hxzc⟩ ↦ ?_⟩
  have hazc : B a z c :=
    hB.symm (hB.trans_outer_left (hB.symm hxzc) (hB.symm haxc))
  have hz_ac : z ∈ lineThrough L a c :=
    (areCollinear_iff_mem_lineThrough hL hac z).mp (hB.areCollinear hazc).perm₂₃
  have hline : lineThrough L o a = lineThrough L a c :=
    (eq_lineThrough_of_mem hL (hB.ne₁₂ hazc) hl_oa
      (mem_lineThrough_right L o a) hz_oa).trans
      (eq_lineThrough_of_mem hL (hB.ne₁₂ hazc) hl_ac
        (mem_lineThrough_left L a c) hz_ac).symm
  exact hc_oa (hline ▸ mem_lineThrough_right L a c)

/-- Every point strictly between `a` and `c` lies in the interior of `∠aoc` whenever `a, o, c`
are non-collinear. -/
theorem mem_angleInterior_of_between {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {a o c x : P}
    (hnc : ¬ AreCollinear L a o c) (haxc : B a x c) :
    x ∈ angleInterior L B a o c :=
  ⟨sameSide_of_between_noncollinear hL hB hnc haxc,
   sameSide_of_between_noncollinear hL hB (fun h ↦ hnc h.perm₁₃) (hB.symm haxc)⟩

/-- **Crossbar Theorem** (`Eucl.tex` Section 5): if `a, o, c` are non-collinear and `p` lies in
the interior of `∠aoc`, then the ray `ray B o p` meets the open segment `openSeg B a c`. -/
theorem crossbar_intersection {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) (hPS : HasPlaneSeparation L B)
    {a o c p : P} (hnc : ¬ AreCollinear L a o c) (hp : p ∈ angleInterior L B a o c) :
    (ray B o p ∩ openSeg B a c).Nonempty := by
  have hoa : o ≠ a := (ne₁₂_of_not_areCollinear hL hnc).symm
  have hoc : o ≠ c := ne₂₃_of_not_areCollinear hL hnc
  have hac : a ≠ c := ne₁₃_of_not_areCollinear hL hnc
  have hc_oa : c ∉ lineThrough L o a :=
    not_mem_lineThrough_of_not_areCollinear hL (fun h ↦ hnc h.perm₁₂)
  have ha_oc : a ∉ lineThrough L o c :=
    not_mem_lineThrough_of_not_areCollinear hL (fun h ↦ hnc h.rot.rot)
  have hp_oa : p ∉ lineThrough L o a := hp.1.2.1
  have hp_oc : p ∉ lineThrough L o c := hp.2.2.1
  have hop : o ≠ p := fun h ↦ hp_oa (h ▸ mem_lineThrough_left L o a)
  set l_oa := lineThrough L o a
  set l_oc := lineThrough L o c
  set m := lineThrough L o p
  have hl_oa : l_oa ∈ L := lineThrough_mem hL hoa
  have hl_oc : l_oc ∈ L := lineThrough_mem hL hoc
  have hm : m ∈ L := lineThrough_mem hL hop
  have hne_oa_oc : l_oa ≠ l_oc := fun h ↦ hc_oa (h ▸ mem_lineThrough_right L o c)
  have hne_oa_m : l_oa ≠ m := fun h ↦ hp_oa (h ▸ mem_lineThrough_right L o p)
  have hne_oc_m : l_oc ≠ m := fun h ↦ hp_oc (h ▸ mem_lineThrough_right L o p)
  have ha_m : a ∉ m := fun ham ↦ hne_oa_m
    ((eq_lineThrough_of_mem hL hoa.symm hl_oa (mem_lineThrough_right L o a)
      (mem_lineThrough_left L o a)).trans
      (eq_lineThrough_of_mem hL hoa.symm hm ham (mem_lineThrough_left L o p)).symm)
  have hc_m : c ∉ m := fun hcm ↦ hne_oc_m
    ((eq_lineThrough_of_mem hL hoc.symm hl_oc (mem_lineThrough_right L o c)
      (mem_lineThrough_left L o c)).trans
      (eq_lineThrough_of_mem hL hoc.symm hm hcm (mem_lineThrough_left L o p)).symm)
  obtain ⟨q, hpoq⟩ := hB.exists_extend hop.symm
  have hqo : q ≠ o := (hB.ne₂₃ hpoq).symm
  have hqm : q ∈ m := by
    have hline_po : lineThrough L p o = m := lineThrough_comm L p o
    exact hline_po ▸ (areCollinear_iff_mem_lineThrough hL hop.symm q).mp (hB.areCollinear hpoq)
  have hopp_oa_pq : OppositeSide L B l_oa p q :=
    (oppositeSide_line_iff_between hL hB hm hl_oa hne_oa_m.symm
      (mem_lineThrough_left L o p) (mem_lineThrough_left L o a)
      (mem_lineThrough_right L o p) hop.symm hqm hqo).mpr hpoq
  have hopp_oc_pq : OppositeSide L B l_oc p q :=
    (oppositeSide_line_iff_between hL hB hm hl_oc hne_oc_m.symm
      (mem_lineThrough_left L o p) (mem_lineThrough_left L o c)
      (mem_lineThrough_right L o p) hop.symm hqm hqo).mpr hpoq
  have hopp_oc_aq : OppositeSide L B l_oc a q :=
    (hp.2.symm hB).trans_oppositeSide hB hPS hopp_oc_pq
  obtain ⟨_, _, _, r, hr_oc, harq⟩ := hopp_oc_aq
  have haq : a ≠ q := hB.ne₁₃ harq
  have hl_aq : lineThrough L a q ∈ L := lineThrough_mem hL haq
  have hr_aq : r ∈ lineThrough L a q :=
    (areCollinear_iff_mem_lineThrough hL haq r).mp (hB.areCollinear harq).perm₂₃
  have hro : r ≠ o := by
    rintro rfl
    have hrq : r ≠ q := hB.ne₂₃ harq
    have hline : lineThrough L r q = m :=
      (eq_lineThrough_of_mem hL hrq hm (mem_lineThrough_left L r p) hqm).symm
    exact ha_m (hline ▸ (areCollinear_iff_mem_lineThrough hL hrq a).mp
      (hB.areCollinear harq).perm₁₂.perm₂₃)
  have hr_m : r ∉ m := fun hrm ↦ hne_oc_m
    ((eq_lineThrough_of_mem hL hro hl_oc hr_oc (mem_lineThrough_left L o c)).trans
      (eq_lineThrough_of_mem hL hro hm hrm (mem_lineThrough_left L o p)).symm)
  have hss_m_ar : SameSide L B m a r := by
    refine ⟨hm, ha_m, hr_m, fun ⟨w, hwm, hawr⟩ ↦ ?_⟩
    have hawq : B a w q := hB.trans_outer_left hawr harq
    have hw_aq : w ∈ lineThrough L a q :=
      (areCollinear_iff_mem_lineThrough hL haq w).mp (hB.areCollinear hawq).perm₂₃
    have hline : lineThrough L a q = m :=
      (eq_lineThrough_of_mem hL (hB.ne₂₃ hawq) hl_aq hw_aq (mem_lineThrough_right L a q)).trans
        (eq_lineThrough_of_mem hL (hB.ne₂₃ hawq) hm hwm hqm).symm
    exact ha_m (hline ▸ mem_lineThrough_left L a q)
  have hopp_oa_cq : OppositeSide L B l_oa c q :=
    (hp.1.symm hB).trans_oppositeSide hB hPS hopp_oa_pq
  have hr_ray_aq : r ∈ ray B a q \ {a} :=
    ⟨Or.inr (Or.inr (Or.inl harq)), (hB.ne₁₂ harq).symm⟩
  have hss_oa_qr : SameSide L B l_oa q r :=
    SameSide.of_mem_openRay hL hB hl_oa (mem_lineThrough_right L o a) hopp_oa_cq.2.2.1 hr_ray_aq
  have hopp_oa_cr : OppositeSide L B l_oa c r :=
    ((hss_oa_qr.symm hB).trans_oppositeSide hB hPS (hopp_oa_cq.symm hB)).symm hB
  have hb_cor : B c o r :=
    (oppositeSide_line_iff_between hL hB hl_oc hl_oa hne_oa_oc.symm
      (mem_lineThrough_left L o c) (mem_lineThrough_left L o a)
      (mem_lineThrough_right L o c) hoc.symm hr_oc hro).mp hopp_oa_cr
  have hopp_m_cr : OppositeSide L B m c r :=
    (oppositeSide_line_iff_between hL hB hl_oc hm hne_oc_m
      (mem_lineThrough_left L o c) (mem_lineThrough_left L o p)
      (mem_lineThrough_right L o c) hoc.symm hr_oc hro).mpr hb_cor
  have hopp_m_ac : OppositeSide L B m a c :=
    hss_m_ar.trans_oppositeSide hB hPS (hopp_m_cr.symm hB)
  obtain ⟨_, _, _, z, hzm, hazc⟩ := hopp_m_ac
  have hz_int : z ∈ angleInterior L B a o c := mem_angleInterior_of_between hL hB hnc hazc
  have hss_oa_zp : SameSide L B l_oa z p := hz_int.1.trans hB hPS (hp.1.symm hB)
  have hzo : z ≠ o := fun hzo ↦ hss_oa_zp.2.1 (hzo ▸ mem_lineThrough_left L o a)
  have hcol_opz : AreCollinear L o p z :=
    (areCollinear_iff_mem_lineThrough hL hop z).mpr hzm
  have hnot_zop : ¬ B z o p := fun hzop ↦
    hss_oa_zp.2.2.2 ⟨o, mem_lineThrough_left L o a, hzop⟩
  have hz_ray : z ∈ ray B o p := by
    rcases eq_or_ne p z with rfl | hpz
    · exact target_mem_ray B o p
    · rcases hB.trichotomy hop hpz hzo.symm hcol_opz with hopz | hpoz | hozp
      · exact Or.inr (Or.inr (Or.inr hopz))
      · exact absurd (hB.symm hpoz) hnot_zop
      · exact Or.inr (Or.inr (Or.inl hozp))
  exact ⟨z, hz_ray, hazc⟩

/-- Uniqueness of the crossbar intersection point. -/
theorem crossbar_existsUnique {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) (hPS : HasPlaneSeparation L B)
    {a o c p : P} (hnc : ¬ AreCollinear L a o c) (hp : p ∈ angleInterior L B a o c) :
    ∃! z : P, z ∈ ray B o p ∩ openSeg B a c := by
  obtain ⟨z, hz_ray, hz_seg⟩ := crossbar_intersection hL hB hPS hnc hp
  refine ⟨z, ⟨hz_ray, hz_seg⟩, fun w ⟨hw_ray, hw_seg⟩ ↦ ?_⟩
  have hoa : o ≠ a := (ne₁₂_of_not_areCollinear hL hnc).symm
  have hac : a ≠ c := ne₁₃_of_not_areCollinear hL hnc
  have hop : o ≠ p := fun h ↦ hp.1.2.1 (h ▸ mem_lineThrough_left L o a)
  have hm : lineThrough L o p ∈ L := lineThrough_mem hL hop
  have hl_ac : lineThrough L a c ∈ L := lineThrough_mem hL hac
  have hne : lineThrough L o p ≠ lineThrough L a c := by
    intro heq
    have ho_ac : o ∈ lineThrough L a c := heq ▸ mem_lineThrough_left L o p
    exact hnc ((areCollinear_iff_mem_lineThrough hL hac o).mpr ho_ac).perm₂₃
  have hz_m : z ∈ lineThrough L o p := hB.ray_subset_lineThrough hL o p hop hz_ray
  have hw_m : w ∈ lineThrough L o p := hB.ray_subset_lineThrough hL o p hop hw_ray
  have hz_ac : z ∈ lineThrough L a c :=
    hB.seg_subset_lineThrough hL a c hac (openSeg_subset_seg B a c hz_seg)
  have hw_ac : w ∈ lineThrough L a c :=
    hB.seg_subset_lineThrough hL a c hac (openSeg_subset_seg B a c hw_seg)
  exact subsingleton_inter_of_mem_ne hL hm hl_ac hne ⟨hw_m, hw_ac⟩ ⟨hz_m, hz_ac⟩

end AngleInteriorsAndCrossbar

section RightAnglesAndRhombus

variable {P : Type*}

private lemma midpoint_not_between {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b m₁ m₂ : P}
    (h12 : B a m₁ m₂) (hm₁m₂b : B m₁ m₂ b)
    (hm₁ : IsMidpoint B cong m₁ a b) (hm₂ : IsMidpoint B cong m₂ a b) : False := by
  obtain ⟨_, hm₁ab⟩ := hm₁
  obtain ⟨_, hm₂ab⟩ := hm₂
  have hm₁a : m₁ ≠ a := (hB.ne₁₂ h12).symm
  have hm₂b : m₂ ≠ b := hB.ne₂₃ hm₁m₂b
  obtain ⟨c, ⟨hc_ray, hm₁c⟩, _⟩ := hC.existsUnique_ray hm₁a hm₂b
  have hm₂m₁c : B m₂ m₁ c := between_of_mem_openRay_of_between hB (hB.symm h12) hc_ray
  have hm₂c_m₁b : cong m₂ c m₁ b :=
    hC.add_between hm₂m₁c hm₁m₂b (hC.swap_left m₂ m₁) hm₁c
  have ha_ray : a ∈ ray B m₁ a \ {m₁} := ⟨target_mem_ray B m₁ a, hm₁a.symm⟩
  rcases eq_or_ne c a with rfl | hca
  · have hbm₁_bm₂ : cong b m₁ b m₂ :=
      hC.trans (hC.swap_left b m₁) (hC.trans (hC.symm hm₁ab)
        (hC.trans (hC.swap_left c m₁) (hC.trans hm₁c (hC.swap_left m₂ b))))
    have hm₁_ray_b : m₁ ∈ ray B b m₁ \ {b} := ⟨target_mem_ray B b m₁, hB.ne₁₃ hm₁m₂b⟩
    have hm₂_ray_b : m₂ ∈ ray B b m₁ \ {b} :=
      ⟨Or.inr (Or.inr (Or.inl (hB.symm hm₁m₂b))), hm₂b⟩
    exact hB.ne₁₂ hm₁m₂b ((hC.existsUnique_ray (hB.ne₁₃ hm₁m₂b).symm (hB.ne₁₃ hm₁m₂b).symm).unique
      ⟨hm₁_ray_b, hC.refl b m₁⟩ ⟨hm₂_ray_b, hC.symm hbm₁_bm₂⟩)
  · rcases hc_ray.1 with hcm₁ | hca' | hm₁ca | hm₁ac
    · exact absurd hcm₁ hc_ray.2
    · exact absurd hca' hca
    · have hm₂ca : B m₂ c a := hB.trans_of_between_right hm₂m₁c hm₁ca
      obtain ⟨e₀, hm₂ae₀⟩ := hB.exists_extend (hB.ne₁₃ hm₂ca)
      obtain ⟨e, ⟨he_ray, hae⟩, _⟩ := hC.existsUnique_ray (hB.ne₂₃ hm₂ae₀) (hB.ne₁₂ hm₁m₂b)
      have hm₂ae : B m₂ a e := between_of_mem_openRay_of_between hB hm₂ae₀ he_ray
      have hm₂e_m₁b : cong m₂ e m₁ b :=
        hC.trans (hC.add_between hm₂ae (hB.symm hm₁m₂b)
          (hC.trans (hC.swap_left m₂ a) (hC.trans hm₂ab (hC.swap_left m₂ b)))
          (hC.trans hae (hC.swap_left m₁ m₂)))
          (hC.swap_left b m₁)
      have hm₂ce : B m₂ c e := hB.trans_outer_left hm₂ca hm₂ae
      have hc_ray₂ : c ∈ ray B m₂ a \ {m₂} :=
        ⟨Or.inr (Or.inr (Or.inl hm₂ca)), (hB.ne₁₂ hm₂ca).symm⟩
      have he_ray₂ : e ∈ ray B m₂ a \ {m₂} :=
        ⟨Or.inr (Or.inr (Or.inr hm₂ae)), (hB.ne₁₃ hm₂ae).symm⟩
      exact hB.ne₂₃ hm₂ce ((hC.existsUnique_ray (hB.ne₁₃ hm₂ca) (hB.ne₁₃ hm₁m₂b)).unique
        ⟨hc_ray₂, hm₂c_m₁b⟩ ⟨he_ray₂, hm₂e_m₁b⟩)
    · obtain ⟨e₀, hm₁ce₀⟩ := hB.exists_extend (hB.ne₁₃ hm₁ac)
      obtain ⟨e, ⟨he_ray, hce⟩, _⟩ := hC.existsUnique_ray (hB.ne₂₃ hm₁ce₀) (hB.ne₁₂ hm₁m₂b).symm
      have hm₁ce : B m₁ c e := between_of_mem_openRay_of_between hB hm₁ce₀ he_ray
      have hm₁e_bm₁ : cong m₁ e b m₁ :=
        hC.add_between hm₁ce (hB.symm hm₁m₂b)
          (hC.trans hm₁c (hC.swap_left m₂ b)) hce
      have hm₁ae : B m₁ a e := hB.trans_outer_left hm₁ac hm₁ce
      have he_ray₁ : e ∈ ray B m₁ a \ {m₁} :=
        ⟨Or.inr (Or.inr (Or.inr hm₁ae)), (hB.ne₁₃ hm₁ae).symm⟩
      exact hB.ne₂₃ hm₁ae ((hC.existsUnique_ray hm₁a (hB.ne₁₃ hm₁m₂b).symm).unique
        ⟨ha_ray, hC.trans (hC.swap_left m₁ a) (hC.trans hm₁ab (hC.swap_left m₁ b))⟩
        ⟨he_ray₁, hm₁e_bm₁⟩)

/-- Uniqueness of the midpoint of a segment `a b`. -/
lemma IsMidpoint.unique {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b m₁ m₂ : P}
    (hm₁ : IsMidpoint B cong m₁ a b) (hm₂ : IsMidpoint B cong m₂ a b) : m₁ = m₂ := by
  by_contra hne
  rcases hB.between_or_between_of_between_same hL hm₁.1 hm₂.1 hne with h12 | h21
  · exact midpoint_not_between hB hC h12 (hB.trans_inner_right h12 hm₂.1) hm₁ hm₂
  · have hm₁' : IsMidpoint B cong m₁ b a :=
      ⟨hB.symm hm₁.1, hC.trans (hC.swap_left b m₁) (hC.trans (hC.symm hm₁.2) (hC.swap_left a m₁))⟩
    have hm₂' : IsMidpoint B cong m₂ b a :=
      ⟨hB.symm hm₂.1, hC.trans (hC.swap_left b m₂) (hC.trans (hC.symm hm₂.2) (hC.swap_left a m₂))⟩
    exact midpoint_not_between hB hC
      (hB.symm (hB.trans_inner_right h21 hm₁.1)) (hB.symm h21) hm₁' hm₂'

lemma ArePairedRightAngles.symm {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {m b a c : P}
    (h : ArePairedRightAngles L B cong m b a c) :
    ArePairedRightAngles L B cong m c a b := by
  obtain ⟨hbmc, hmbc, ha, habc⟩ := h
  exact ⟨hB.symm hbmc, hC.symm hmbc, lineThrough_comm L b c ▸ ha, hC.symm habc⟩

lemma ArePairedRightAngles.not_areCollinear_left {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    {m b a c : P} (h : ArePairedRightAngles L B cong m b a c) :
    ¬ AreCollinear L b m a := by
  obtain ⟨hbmc, _, ha, _⟩ := h
  have hbm : b ≠ m := hB.ne₁₂ hbmc
  have hbc : b ≠ c := hB.ne₁₃ hbmc
  have hm_bc : m ∈ lineThrough L b c :=
    (areCollinear_iff_mem_lineThrough hL hbc m).mp (hB.areCollinear hbmc).perm₂₃
  have hline : lineThrough L b m = lineThrough L b c :=
    (eq_lineThrough_of_mem hL hbm (lineThrough_mem hL hbc) (mem_lineThrough_left L b c) hm_bc).symm
  intro hcol
  exact ha (hline ▸ (areCollinear_iff_mem_lineThrough hL hbm a).mp hcol)

lemma ArePairedRightAngles.not_areCollinear_right {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {m b a c : P}
    (h : ArePairedRightAngles L B cong m b a c) :
    ¬ AreCollinear L c m a :=
  (h.symm hB hC).not_areCollinear_left hL hB

lemma ArePairedRightAngles.isRightAngle_left {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    {m b a c : P} (h : ArePairedRightAngles L B cong m b a c) :
    IsRightAngle L B cong b m a :=
  ⟨h.not_areCollinear_left hL hB, b, c, a, h, Or.inl ⟨rfl, rfl⟩⟩

lemma ArePairedRightAngles.isRightAngle_right {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {m b a c : P}
    (h : ArePairedRightAngles L B cong m b a c) :
    IsRightAngle L B cong c m a :=
  (h.symm hB hC).isRightAngle_left hL hB

lemma IsRightAngle.not_areCollinear {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} {u v w : P} (h : IsRightAngle L B cong u v w) :
    ¬ AreCollinear L u v w := h.1

/-- Right-angledness is symmetric in the two bounding rays (`∠uvw` is right iff `∠wvu` is). -/
theorem IsRightAngle.symm {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} {u v w : P} (h : IsRightAngle L B cong u v w) :
    IsRightAngle L B cong w v u := by
  obtain ⟨hnc, b, c, a, hp, hray⟩ := h
  refine ⟨fun h ↦ hnc h.perm₁₃, b, c, a, hp, ?_⟩
  rcases hray with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

/-- Right-angledness depends only on the bounding rays from the vertex. -/
theorem IsRightAngle.of_ray_eq {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    {u v w u' w' : P} (h : IsRightAngle L B cong u v w) (hu' : u' ≠ v) (hw' : w' ≠ v)
    (hru : ray B v u' = ray B v u) (hrw : ray B v w' = ray B v w) :
    IsRightAngle L B cong u' v w' := by
  obtain ⟨hnc, b, c, a, hp, hray⟩ := h
  have hvu : v ≠ u := (ne₁₂_of_not_areCollinear hL hnc).symm
  have hvw : v ≠ w := ne₂₃_of_not_areCollinear hL hnc
  have hu'_ray : u' ∈ ray B v u \ {v} := ⟨hru ▸ target_mem_ray B v u', hu'⟩
  have hw'_ray : w' ∈ ray B v w \ {v} := ⟨hrw ▸ target_mem_ray B v w', hw'⟩
  have hline_u : lineThrough L v u' = lineThrough L v u :=
    eq_lineThrough_of_mem_ray hL hB hvu hu'_ray
  have hline_w : lineThrough L v w' = lineThrough L v w :=
    eq_lineThrough_of_mem_ray hL hB hvw hw'_ray
  have hnc' : ¬ AreCollinear L u' v w' := by
    intro hcol
    have hw'_in : w' ∈ lineThrough L v u :=
      hline_u ▸ (areCollinear_iff_mem_lineThrough hL hu'.symm w').mp hcol.perm₁₂
    have hline_vu_vw : lineThrough L v u = lineThrough L v w :=
      (eq_lineThrough_of_mem hL hw'.symm (lineThrough_mem hL hvu)
        (mem_lineThrough_left L v u) hw'_in).trans hline_w
    have hw_in : w ∈ lineThrough L v u := hline_vu_vw.symm ▸ mem_lineThrough_right L v w
    exact hnc ((areCollinear_iff_mem_lineThrough hL hvu w).mpr hw_in).perm₁₂
  exact ⟨hnc', b, c, a, hp, by rw [hru, hrw]; exact hray⟩

/-- A **rhombus** `a b d c` (`Eucl.tex` Section 6): `a, b, c` are non-collinear, `a` and `d` lie
on opposite sides of the diagonal `lineThrough L b c`, and all four sides `ab, bd, dc, ca` are
congruent. -/
@[expose] def IsRhombus (L : Set (Set P)) (B : P → P → P → Prop)
    (cong : P → P → P → P → Prop) (a b d c : P) : Prop :=
  ¬ AreCollinear L a b c ∧ OppositeSide L B (lineThrough L b c) a d ∧
    cong a b b d ∧ cong b d d c ∧ cong d c c a

lemma isRhombus_def (L : Set (Set P)) (B : P → P → P → Prop)
    (cong : P → P → P → P → Prop) (a b d c : P) :
    IsRhombus L B cong a b d c =
      (¬ AreCollinear L a b c ∧ OppositeSide L B (lineThrough L b c) a d ∧
        cong a b b d ∧ cong b d d c ∧ cong d c c a) := rfl

@[simp, grind =] lemma isRhombus_iff {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} {a b d c : P} :
    IsRhombus L B cong a b d c ↔
      ¬ AreCollinear L a b c ∧ OppositeSide L B (lineThrough L b c) a d ∧
        cong a b b d ∧ cong b d d c ∧ cong d c c a := Iff.rfl

/-- Two lines `l₁, l₂ ∈ L` are **perpendicular** (`Eucl.tex` Section 6) if they intersect at a
point `m` and every angle `∠bma` formed by rays along `l₁` and `l₂` is a right angle. -/
@[expose] def ArePerpLines (L : Set (Set P)) (B : P → P → P → Prop)
    (cong : P → P → P → P → Prop) (l₁ l₂ : Set P) : Prop :=
  l₁ ∈ L ∧ l₂ ∈ L ∧ ∃ m ∈ l₁ ∩ l₂,
    ∀ b ∈ l₁ \ {m}, ∀ a ∈ l₂ \ {m}, IsRightAngle L B cong b m a

lemma arePerpLines_def (L : Set (Set P)) (B : P → P → P → Prop)
    (cong : P → P → P → P → Prop) (l₁ l₂ : Set P) :
    ArePerpLines L B cong l₁ l₂ =
      (l₁ ∈ L ∧ l₂ ∈ L ∧ ∃ m ∈ l₁ ∩ l₂,
        ∀ b ∈ l₁ \ {m}, ∀ a ∈ l₂ \ {m}, IsRightAngle L B cong b m a) := rfl

lemma ArePerpLines.symm {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} {l₁ l₂ : Set P} (h : ArePerpLines L B cong l₁ l₂) :
    ArePerpLines L B cong l₂ l₁ := by
  obtain ⟨hl₁, hl₂, m, ⟨hm₁, hm₂⟩, hrt⟩ := h
  exact ⟨hl₂, hl₁, m, ⟨hm₂, hm₁⟩, fun a ha b hb ↦ (hrt b hb a ha).symm⟩

lemma ArePerpLines.ne {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L)
    (hB : BetweennessAxioms L B) (hPS : HasPlaneSeparation L B) {l₁ l₂ : Set P}
    (h : ArePerpLines L B cong l₁ l₂) :
    l₁ ≠ l₂ := by
  obtain ⟨hl₁, _, m, ⟨hm₁, _⟩, hrt⟩ := h
  intro heq
  subst heq
  obtain ⟨b, hb₁, hbm⟩ := exists_ne_mem_of_mem_lines hL hB hPS hl₁ hm₁
  exact (hrt b ⟨hb₁, hbm⟩ b ⟨hb₁, hbm⟩).not_areCollinear (hL.areCollinear_left_right b m)

private lemma theorem2_diag_passes_through_midpoint {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hF : EuclidFoundation L B cong) {a b d c : P}
    (hrh : IsRhombus L B cong a b d c) :
    ∃ m : P, IsMidpoint B cong m b c ∧ m ∈ lineThrough L a d := by
  have hL := hF.incidence
  have hB := hF.betweenness
  have hPS := hF.planeSep
  have hC := hF.congruence
  obtain ⟨hnc_abc, hopp_bc_ad, hab_bd, hbd_dc, hdc_ca⟩ := hrh
  have hbc : b ≠ c := ne₂₃_of_not_areCollinear hL hnc_abc
  obtain ⟨m, hbmc, hmbc⟩ := hF.midpoints hbc
  have hl_bc : lineThrough L b c ∈ L := lineThrough_mem hL hbc
  have hm_bc : m ∈ lineThrough L b c :=
    (areCollinear_iff_mem_lineThrough hL hbc m).mp (hB.areCollinear hbmc).perm₂₃
  have ha_bc : a ∉ lineThrough L b c := hopp_bc_ad.2.1
  have hd_bc : d ∉ lineThrough L b c := hopp_bc_ad.2.2.1
  have habc : cong a b a c :=
    hC.trans hab_bd (hC.trans hbd_dc (hC.trans hdc_ca (hC.swap_left c a)))
  have hdbc : cong d b d c := hC.trans (hC.swap_left d b) hbd_dc
  have hmp_bc : cong m b m c := hC.trans (hC.swap_left m b) hmbc
  have hpair_a : ArePairedRightAngles L B cong m b a c := ⟨hbmc, hmp_bc, ha_bc, habc⟩
  have hpair_d : ArePairedRightAngles L B cong m b d c := ⟨hbmc, hmp_bc, hd_bc, hdbc⟩
  have hrt_amb : IsRightAngle L B cong a m b := (hpair_a.isRightAngle_left hL hB).symm
  have hrt_amc : IsRightAngle L B cong a m c := (hpair_a.isRightAngle_right hL hB hC).symm
  have hrt_dmb : IsRightAngle L B cong d m b := (hpair_d.isRightAngle_left hL hB).symm
  have hrt_dmc : IsRightAngle L B cong d m c := (hpair_d.isRightAngle_right hL hB hC).symm
  refine ⟨m, ⟨hbmc, hmbc⟩, ?_⟩
  by_contra hm_ad
  have had : a ≠ d := by
    obtain ⟨z, _, hazd⟩ := hopp_bc_ad.2.2.2
    exact hB.ne₁₃ hazd
  have hnc_amd : ¬ AreCollinear L a m d := fun hcol ↦
    hm_ad ((areCollinear_iff_mem_lineThrough hL had m).mp hcol.perm₂₃)
  have hma : m ≠ a := (ne₁₂_of_not_areCollinear hL hnc_amd).symm
  have hmd : m ≠ d := ne₂₃_of_not_areCollinear hL hnc_amd
  obtain ⟨d', ⟨hd'_ray, hmd'a⟩, _⟩ := hC.existsUnique_ray hmd hma
  have hd'm : d' ≠ m := hd'_ray.2
  have hrt_d'mb : IsRightAngle L B cong d' m b :=
    hrt_dmb.of_ray_eq hL hB hd'm (hB.ne₁₂ hbmc) (hB.ray_eq_of_mem hL hmd hd'_ray) rfl
  have hrt_d'mc : IsRightAngle L B cong d' m c :=
    hrt_dmc.of_ray_eq hL hB hd'm (hB.ne₂₃ hbmc).symm (hB.ray_eq_of_mem hL hmd hd'_ray) rfl
  have hss_bc_dd' : SameSide L B (lineThrough L b c) d d' :=
    SameSide.of_mem_openRay hL hB hl_bc hm_bc hd_bc hd'_ray
  obtain ⟨_, _, _, p, hp_bc, hapd'⟩ :=
    ((hss_bc_dd'.symm hB).trans_oppositeSide hB hPS (hopp_bc_ad.symm hB)).symm hB
  have hnc_amd' : ¬ AreCollinear L a m d' := by
    intro hcol
    have hline : lineThrough L m d' = lineThrough L m d :=
      eq_lineThrough_of_mem_ray hL hB hmd hd'_ray
    have ha_md : a ∈ lineThrough L m d :=
      hline ▸ (areCollinear_iff_mem_lineThrough hL hd'm.symm a).mp hcol.rot
    exact hnc_amd ((areCollinear_iff_mem_lineThrough hL hmd a).mpr ha_md).perm₁₃.perm₂₃
  have hpm : p ≠ m := fun hpm ↦ hnc_amd' (hpm ▸ hB.areCollinear hapd')
  have hline_mb : lineThrough L m b = lineThrough L b c :=
    (eq_lineThrough_of_mem hL (hB.ne₁₂ hbmc).symm hl_bc hm_bc (mem_lineThrough_left L b c)).symm
  have hp_rays : ray B m p = ray B m b ∨ ray B m p = ray B m c := by
    have hp_union : p ∈ ray B m b ∪ ray B m c :=
      (hB.ray_union_opposite_eq_lineThrough hL hbmc).symm ▸ hline_mb.symm ▸ hp_bc
    rcases hp_union with hp_b | hp_c
    · exact Or.inl (hB.ray_eq_of_mem hL (hB.ne₁₂ hbmc).symm ⟨hp_b, hpm⟩)
    · exact Or.inr (hB.ray_eq_of_mem hL (hB.ne₂₃ hbmc) ⟨hp_c, hpm⟩)
  have hrt_amp : IsRightAngle L B cong a m p := by
    rcases hp_rays with hrb | hrc
    · exact hrt_amb.of_ray_eq hL hB hma.symm hpm rfl hrb
    · exact hrt_amc.of_ray_eq hL hB hma.symm hpm rfl hrc
  have hrt_d'mp : IsRightAngle L B cong d' m p := by
    rcases hp_rays with hrb | hrc
    · exact hrt_d'mb.of_ray_eq hL hB hd'm hpm rfl hrb
    · exact hrt_d'mc.of_ray_eq hL hB hd'm hpm rfl hrc
  have hap_d'p : cong a p d' p :=
    hF.axiomR1 hrt_amp hrt_d'mp (hC.symm hmd'a) (hC.refl m p)
  have hm_ad' : m ∉ lineThrough L a d' :=
    not_mem_lineThrough_of_not_areCollinear hL (fun h ↦ hnc_amd' h.perm₂₃)
  have hpair_p : ArePairedRightAngles L B cong p a m d' :=
    ⟨hapd', hC.trans (hC.swap_left p a) (hC.trans hap_d'p (hC.swap_left d' p)), hm_ad',
      hC.symm hmd'a⟩
  have hrt_mpa : IsRightAngle L B cong m p a :=
    (hpair_p.isRightAngle_left hL hB).symm
  have hnc_amp : ¬ AreCollinear L a m p := by
    intro hcol
    have hd'_ap : d' ∈ lineThrough L a p :=
      (areCollinear_iff_mem_lineThrough hL (hB.ne₁₂ hapd') d').mp (hB.areCollinear hapd')
    have hm_ap : m ∈ lineThrough L a p :=
      (areCollinear_iff_mem_lineThrough hL (hB.ne₁₂ hapd') m).mp hcol.perm₂₃
    exact hnc_amd' ⟨lineThrough L a p, lineThrough_mem hL (hB.ne₁₂ hapd'),
      mem_lineThrough_left L a p, hm_ap, hd'_ap⟩
  exact hF.axiomR2 (fun h ↦ hnc_amp h.perm₁₃) hrt_mpa hrt_amp.symm

/-- **Theorem 2** (`Eucl.tex` Section 6): in every rhombus `a b d c`, there is a unique point `m`
where the diagonals `lineThrough L b c` and `lineThrough L a d` intersect; `m` is the midpoint of
both diagonals, and the diagonals are mutually perpendicular. -/
theorem theorem2_rhombus_diagonals {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hF : EuclidFoundation L B cong) {a b d c : P}
    (hrh : IsRhombus L B cong a b d c) :
    ∃! m : P, m ∈ lineThrough L b c ∩ lineThrough L a d ∧
      IsMidpoint B cong m b c ∧ IsMidpoint B cong m a d ∧
      ArePerpLines L B cong (lineThrough L b c) (lineThrough L a d) := by
  have hL := hF.incidence
  have hB := hF.betweenness
  have hC := hF.congruence
  obtain ⟨m, ⟨hbmc, hmbc⟩, hm_ad⟩ := theorem2_diag_passes_through_midpoint hF hrh
  obtain ⟨hnc_abc, hopp_bc_ad, hab_bd, hbd_dc, hdc_ca⟩ := hrh
  have hbc : b ≠ c := ne₂₃_of_not_areCollinear hL hnc_abc
  have had : a ≠ d := by
    obtain ⟨z, _, hazd⟩ := hopp_bc_ad.2.2.2
    exact hB.ne₁₃ hazd
  have hl_bc : lineThrough L b c ∈ L := lineThrough_mem hL hbc
  have hl_ad : lineThrough L a d ∈ L := lineThrough_mem hL had
  have hm_bc : m ∈ lineThrough L b c :=
    (areCollinear_iff_mem_lineThrough hL hbc m).mp (hB.areCollinear hbmc).perm₂₃
  have hne_bc_ad : lineThrough L b c ≠ lineThrough L a d := fun heq ↦
    hopp_bc_ad.2.1 (heq ▸ mem_lineThrough_left L a d)
  have hb_ad : b ∉ lineThrough L a d := by
    intro hb_ad
    have hline : lineThrough L a d = lineThrough L b c :=
      (eq_lineThrough_of_mem hL (hB.ne₁₂ hbmc) hl_ad hb_ad hm_ad).trans
        (eq_lineThrough_of_mem hL (hB.ne₁₂ hbmc) hl_bc (mem_lineThrough_left L b c) hm_bc).symm
    exact hne_bc_ad hline.symm
  have hc_ad : c ∉ lineThrough L a d := by
    intro hc_ad
    have hline : lineThrough L a d = lineThrough L b c :=
      (eq_lineThrough_of_mem hL (hB.ne₂₃ hbmc).symm hl_ad hc_ad hm_ad).trans
        (eq_lineThrough_of_mem hL (hB.ne₂₃ hbmc).symm hl_bc
          (mem_lineThrough_right L b c) hm_bc).symm
    exact hne_bc_ad hline.symm
  have hrh_swap : IsRhombus L B cong b a c d :=
    ⟨fun h ↦ hb_ad ((areCollinear_iff_mem_lineThrough hL had b).mp h.rot),
      ⟨hl_ad, hb_ad, hc_ad, m, hm_ad, hbmc⟩,
      hC.trans (hC.swap_left b a)
        (hC.trans hab_bd (hC.trans hbd_dc (hC.trans hdc_ca (hC.swap_left c a)))),
      hC.trans (hC.swap_left a c) (hC.trans (hC.symm hdc_ca) (hC.swap_left d c)),
      hC.trans (hC.swap_left c d) (hC.trans (hC.symm hbd_dc) (hC.swap_left b d))⟩
  obtain ⟨m', ⟨ham'd, hm'ad⟩, hm'_bc⟩ := theorem2_diag_passes_through_midpoint hF hrh_swap
  have hm'_ad : m' ∈ lineThrough L a d :=
    (areCollinear_iff_mem_lineThrough hL had m').mp (hB.areCollinear ham'd).perm₂₃
  have hm_eq : m' = m :=
    subsingleton_inter_of_mem_ne hL hl_bc hl_ad hne_bc_ad ⟨hm'_bc, hm'_ad⟩ ⟨hm_bc, hm_ad⟩
  rw [hm_eq] at ham'd hm'ad
  have habc : cong a b a c :=
    hC.trans hab_bd (hC.trans hbd_dc (hC.trans hdc_ca (hC.swap_left c a)))
  have hdbc : cong d b d c := hC.trans (hC.swap_left d b) hbd_dc
  have hmp_bc : cong m b m c := hC.trans (hC.swap_left m b) hmbc
  have hpair_a : ArePairedRightAngles L B cong m b a c := ⟨hbmc, hmp_bc, hopp_bc_ad.2.1, habc⟩
  have hpair_d : ArePairedRightAngles L B cong m b d c := ⟨hbmc, hmp_bc, hopp_bc_ad.2.2.1, hdbc⟩
  have hperp : ArePerpLines L B cong (lineThrough L b c) (lineThrough L a d) := by
    refine ⟨hl_bc, hl_ad, m, ⟨hm_bc, hm_ad⟩, fun x hx y hy ↦ ?_⟩
    have hline_mb : lineThrough L m b = lineThrough L b c :=
      (eq_lineThrough_of_mem hL (hB.ne₁₂ hbmc).symm hl_bc hm_bc (mem_lineThrough_left L b c)).symm
    have hline_ma : lineThrough L m a = lineThrough L a d :=
      (eq_lineThrough_of_mem hL (hB.ne₁₂ ham'd).symm hl_ad hm_ad (mem_lineThrough_left L a d)).symm
    have hx_rays : ray B m x = ray B m b ∨ ray B m x = ray B m c := by
      have hx_u : x ∈ ray B m b ∪ ray B m c :=
        (hB.ray_union_opposite_eq_lineThrough hL hbmc).symm ▸ hline_mb.symm ▸ hx.1
      rcases hx_u with hxb | hxc
      · exact Or.inl (hB.ray_eq_of_mem hL (hB.ne₁₂ hbmc).symm ⟨hxb, hx.2⟩)
      · exact Or.inr (hB.ray_eq_of_mem hL (hB.ne₂₃ hbmc) ⟨hxc, hx.2⟩)
    have hy_rays : ray B m y = ray B m a ∨ ray B m y = ray B m d := by
      have hy_u : y ∈ ray B m a ∪ ray B m d :=
        (hB.ray_union_opposite_eq_lineThrough hL ham'd).symm ▸ hline_ma.symm ▸ hy.1
      rcases hy_u with hya | hyd
      · exact Or.inl (hB.ray_eq_of_mem hL (hB.ne₁₂ ham'd).symm ⟨hya, hy.2⟩)
      · exact Or.inr (hB.ray_eq_of_mem hL (hB.ne₂₃ ham'd) ⟨hyd, hy.2⟩)
    rcases hx_rays with hxb | hxc <;> rcases hy_rays with hya | hyd
    · exact (hpair_a.isRightAngle_left hL hB).of_ray_eq hL hB hx.2 hy.2 hxb hya
    · exact (hpair_d.isRightAngle_left hL hB).of_ray_eq hL hB hx.2 hy.2 hxb hyd
    · exact (hpair_a.isRightAngle_right hL hB hC).of_ray_eq hL hB hx.2 hy.2 hxc hya
    · exact (hpair_d.isRightAngle_right hL hB hC).of_ray_eq hL hB hx.2 hy.2 hxc hyd
  exact ⟨m, ⟨⟨hm_bc, hm_ad⟩, ⟨hbmc, hmbc⟩, ⟨ham'd, hm'ad⟩, hperp⟩,
    fun z ⟨hz, _, _, _⟩ ↦ subsingleton_inter_of_mem_ne hL hl_bc hl_ad hne_bc_ad hz ⟨hm_bc, hm_ad⟩⟩

/-- **Corollary of Axiom R1** (`Eucl.tex` Section 6): every right-angled triangle `△amb` pairs
with its opposite congruent-leg extension `△amc` (`B b m c`, `m b ≅ m c`) to form an isosceles
triangle `△abc` (`a b ≅ a c`), with `∠amc` also a right angle. -/
theorem IsRightAngle.paired_opposite {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hF : EuclidFoundation L B cong) {a m b c : P}
    (hrt : IsRightAngle L B cong a m b) (hbmc : B b m c) (hmbc : cong m b m c) :
    IsRightAngle L B cong a m c ∧ cong a b a c := by
  have hL := hF.incidence
  have hB := hF.betweenness
  have hPS := hF.planeSep
  have hC := hF.congruence
  have hrt_orig := hrt
  obtain ⟨hnc_amb, b₀, c₀, a₀, ⟨hb₀mc₀, hmb₀c₀, ha₀_bc₀, ha₀b₀c₀⟩, hray⟩ := hrt
  have hpair₀ : ArePairedRightAngles L B cong m b₀ a₀ c₀ :=
    ⟨hb₀mc₀, hmb₀c₀, ha₀_bc₀, ha₀b₀c₀⟩
  have hma : m ≠ a := (ne₁₂_of_not_areCollinear hL hnc_amb).symm
  have hmb : m ≠ b := ne₂₃_of_not_areCollinear hL hnc_amb
  have hmc : m ≠ c := hB.ne₂₃ hbmc
  have hrt_amc : IsRightAngle L B cong a m c := by
    rcases hray with ⟨hra, hrb⟩ | ⟨hra, hrb⟩
    · have hma₀ : m ≠ a₀ := fun h ↦ ha₀_bc₀ (h ▸
        (areCollinear_iff_mem_lineThrough hL (hB.ne₁₃ hb₀mc₀) m).mp
          (hB.areCollinear hb₀mc₀).perm₂₃)
      obtain ⟨d₀, hd₀_ray, _⟩ : ∃ d₀ ∈ ray B m c \ {m}, cong m d₀ m a₀ := by
        obtain ⟨d₀, hd₀, _⟩ := hC.existsUnique_ray hmc hma₀
        exact ⟨d₀, hd₀.1, hd₀.2⟩
      have ha₀_ray : a₀ ∈ ray B m b \ {m} := ⟨hrb ▸ target_mem_ray B m a₀, hma₀.symm⟩
      have hbd₀_opp : B a₀ m d₀ := by
        have h_a₀mc : B a₀ m c :=
          hB.symm (between_of_mem_openRay_of_between hB (hB.symm hbmc) ha₀_ray)
        exact between_of_mem_openRay_of_between hB h_a₀mc hd₀_ray
      have hl_bc₀ : lineThrough L b₀ c₀ ∈ L := lineThrough_mem hL (hB.ne₁₃ hb₀mc₀)
      have hm_bc₀ : m ∈ lineThrough L b₀ c₀ :=
        (areCollinear_iff_mem_lineThrough hL (hB.ne₁₃ hb₀mc₀) m).mp
          (hB.areCollinear hb₀mc₀).perm₂₃
      have hd₀_bc₀ : d₀ ∉ lineThrough L b₀ c₀ := by
        intro hd₀_in
        have hline_mc : lineThrough L m c = lineThrough L b₀ c₀ :=
          (eq_lineThrough_of_mem_ray hL hB hmc hd₀_ray).symm.trans
            (eq_lineThrough_of_mem hL (Ne.symm hd₀_ray.2) hl_bc₀ hm_bc₀ hd₀_in).symm
        have hb_bc₀ : b ∈ lineThrough L b₀ c₀ :=
          hline_mc ▸ (areCollinear_iff_mem_lineThrough hL hmc b).mp
            (hB.areCollinear hbmc).rot
        have hline_mb : lineThrough L m b = lineThrough L b₀ c₀ :=
          (eq_lineThrough_of_mem hL hmb hl_bc₀ hm_bc₀ hb_bc₀).symm
        exact ha₀_bc₀ (hline_mb ▸ hB.ray_subset_lineThrough hL m b hmb ha₀_ray.1)
      have hopp_bc₀_a₀d₀ : OppositeSide L B (lineThrough L b₀ c₀) a₀ d₀ :=
        ⟨hl_bc₀, ha₀_bc₀, hd₀_bc₀, m, hm_bc₀, hbd₀_opp⟩
      have hnc_b₀c₀a₀ : ¬ AreCollinear L b₀ c₀ a₀ := fun hcol ↦
        ha₀_bc₀ ((areCollinear_iff_mem_lineThrough hL (hB.ne₁₃ hb₀mc₀) a₀).mp hcol)
      obtain ⟨d, hss_dd₀, hb₀d, hc₀d⟩ :=
        hF.axiomT hnc_b₀c₀a₀ (hC.refl b₀ c₀) hd₀_bc₀
      have hrh : IsRhombus L B cong a₀ b₀ d c₀ :=
        ⟨fun hcol ↦ hnc_b₀c₀a₀ hcol.rot,
          (hss_dd₀.trans_oppositeSide hB hPS (hopp_bc₀_a₀d₀.symm hB)).symm hB,
          hC.trans (hC.swap_left a₀ b₀) (hC.symm hb₀d),
          hC.trans hb₀d (hC.trans (hC.swap_left b₀ a₀)
            (hC.trans ha₀b₀c₀ (hC.trans (hC.swap_left a₀ c₀)
              (hC.trans (hC.symm hc₀d) (hC.swap_left c₀ d))))),
          hC.trans (hC.swap_left d c₀) hc₀d⟩
      obtain ⟨m', ⟨_, ⟨hb₀m'c₀, hm'b₀c₀⟩, ⟨ha₀m'd, _⟩, _⟩, _⟩ :=
        theorem2_rhombus_diagonals hF hrh
      have hm'_eq : m' = m :=
        IsMidpoint.unique hL hB hC ⟨hb₀m'c₀, hm'b₀c₀⟩
          ⟨hb₀mc₀, hC.trans (hC.swap_left b₀ m) hmb₀c₀⟩
      rw [hm'_eq] at ha₀m'd
      have hd_ray_c : ray B m d = ray B m c := by
        have hd_ray_d₀ : d ∈ ray B m d₀ \ {m} := by
          have hd_bc₀ : d ∉ lineThrough L b₀ c₀ := hss_dd₀.2.1
          have hdm : d ≠ m := fun h ↦ hd_bc₀ (h ▸ hm_bc₀)
          have hcol_dmd₀ : AreCollinear L d m d₀ := by
            have hd_a₀m : d ∈ lineThrough L a₀ m :=
              (areCollinear_iff_mem_lineThrough hL hma₀.symm d).mp (hB.areCollinear ha₀m'd)
            have hd₀_a₀m : d₀ ∈ lineThrough L a₀ m :=
              (areCollinear_iff_mem_lineThrough hL hma₀.symm d₀).mp (hB.areCollinear hbd₀_opp)
            exact ⟨lineThrough L a₀ m, lineThrough_mem hL hma₀.symm, hd_a₀m,
              mem_lineThrough_right L a₀ m, hd₀_a₀m⟩
          refine ⟨?_, hdm⟩
          rcases eq_or_ne d d₀ with rfl | hdd₀
          · exact target_mem_ray B m d
          · rcases hB.trichotomy hdm (Ne.symm hd₀_ray.2) hdd₀ hcol_dmd₀ with h1 | h2 | h3
            · exfalso
              have hcol_a₀d₀d : AreCollinear L a₀ d₀ d :=
                ⟨lineThrough L a₀ m, lineThrough_mem hL hma₀.symm,
                  mem_lineThrough_left L a₀ m,
                  (areCollinear_iff_mem_lineThrough hL hma₀.symm d₀).mp (hB.areCollinear hbd₀_opp),
                  (areCollinear_iff_mem_lineThrough hL hma₀.symm d).mp (hB.areCollinear ha₀m'd)⟩
              rcases hB.trichotomy (hB.ne₁₃ hbd₀_opp) (Ne.symm hdd₀) (hB.ne₁₃ ha₀m'd)
                hcol_a₀d₀d with ha₀d₀d | hd₀a₀d | ha₀dd₀
              · exact hB.not_between_left (hB.symm h1) (hB.trans_inner_right hbd₀_opp ha₀d₀d)
              · exact hB.not_between_left ha₀m'd
                  (hB.trans_inner_right (hB.symm hbd₀_opp) hd₀a₀d)
              · exact hB.not_between_left h1 (hB.trans_inner_right ha₀m'd ha₀dd₀)
            · exact Or.inr (Or.inr (Or.inl h2))
            · exact Or.inr (Or.inr (Or.inr (hB.symm h3)))
        exact (hB.ray_eq_of_mem hL (Ne.symm hd₀_ray.2) hd_ray_d₀).trans
          (hB.ray_eq_of_mem hL hmc hd₀_ray)
      have hpair_b₀ : ArePairedRightAngles L B cong m b₀ d c₀ :=
        ⟨hb₀mc₀, hmb₀c₀, hss_dd₀.2.1,
          hC.trans (hC.swap_left d b₀) (hC.trans hb₀d (hC.trans (hC.swap_left b₀ a₀)
            (hC.trans ha₀b₀c₀ (hC.trans (hC.swap_left a₀ c₀)
              (hC.trans (hC.symm hc₀d) (hC.swap_left c₀ d))))))⟩
      exact (hpair_b₀.isRightAngle_left hL hB).of_ray_eq
        hL hB hma.symm hmc.symm hra hd_ray_c.symm
    · have hrc : ray B m c = ray B m c₀ := by
        have hb₀_ray : b₀ ∈ ray B m b \ {m} :=
          ⟨hrb.symm ▸ target_mem_ray B m b₀, hB.ne₁₂ hb₀mc₀⟩
        have hb₀mc : B b₀ m c :=
          hB.symm (between_of_mem_openRay_of_between hB (hB.symm hbmc) hb₀_ray)
        have hc_ray : c ∈ ray B m c₀ \ {m} := by
          have hm_bc₀ : m ∈ lineThrough L b₀ c₀ :=
            (areCollinear_iff_mem_lineThrough hL (hB.ne₁₃ hb₀mc₀) m).mp
              (hB.areCollinear hb₀mc₀).perm₂₃
          refine ⟨?_, hmc.symm⟩
          rcases eq_or_ne c c₀ with rfl | hcc₀
          · exact target_mem_ray B m c
          · have hcol_b₀c₀c : AreCollinear L b₀ c₀ c := by
              have hline : lineThrough L m b₀ = lineThrough L b₀ c₀ :=
                (eq_lineThrough_of_mem hL (hB.ne₁₂ hb₀mc₀).symm
                  (lineThrough_mem hL (hB.ne₁₃ hb₀mc₀))
                  hm_bc₀ (mem_lineThrough_left L b₀ c₀)).symm
              have hc_in : c ∈ lineThrough L b₀ c₀ :=
                hline ▸ (areCollinear_iff_mem_lineThrough hL (hB.ne₁₂ hb₀mc₀).symm c).mp
                  (hB.areCollinear hb₀mc).perm₁₂
              exact ⟨lineThrough L b₀ c₀, lineThrough_mem hL (hB.ne₁₃ hb₀mc₀),
                mem_lineThrough_left L b₀ c₀, mem_lineThrough_right L b₀ c₀, hc_in⟩
            rcases hB.trichotomy (hB.ne₁₃ hb₀mc₀) hcc₀.symm (hB.ne₁₃ hb₀mc) hcol_b₀c₀c with
              h1 | h2 | h3
            · exact Or.inr (Or.inr (Or.inr (hB.trans_inner_right hb₀mc₀ h1)))
            · exfalso
              exact hB.not_between_left hb₀mc
                (hB.trans_inner_right (hB.symm hb₀mc₀) h2)
            · exact Or.inr (Or.inr (Or.inl (hB.trans_inner_right hb₀mc h3)))
        exact hB.ray_eq_of_mem hL (hB.ne₂₃ hb₀mc₀) hc_ray
      exact (hpair₀.isRightAngle_right hL hB hC).symm.of_ray_eq
        hL hB hma.symm hmc.symm hra hrc
  exact ⟨hrt_amc, hF.axiomR1 hrt_orig hrt_amc (hC.refl m a) hmbc⟩

/-- **Existence of paired right angles** (`Eucl.tex` Section 6): at any point `m` on a line `l`,
and on either side of `l` (specified by `s ∉ l`), there exist `b, c ∈ l` and `a` on the same side
of `l` as `s` such that `∠amb` and `∠amc` form paired right angles. -/
theorem exists_pairedRightAngles {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hF : EuclidFoundation L B cong)
    {l : Set P} (hl : l ∈ L) {m s : P} (hm : m ∈ l) (hs : s ∉ l) :
    ∃ b c a : P, b ∈ l ∧ c ∈ l ∧ SameSide L B l a s ∧ ArePairedRightAngles L B cong m b a c := by
  have hL := hF.incidence
  have hB := hF.betweenness
  have hPS := hF.planeSep
  have hC := hF.congruence
  -- Step 1: find `p ∈ l` with `p ≠ m`
  obtain ⟨p, hpl, hpm⟩ := exists_ne_mem_of_mem_lines hL hB hPS hl hm
  -- Step 2: construct `b, c ∈ l` with `B b m c` and `cong m b m c`
  obtain ⟨c, hpmc⟩ := hB.exists_extend hpm
  have hmc : m ≠ c := hB.ne₂₃ hpmc
  have hline_pm : lineThrough L p m = l := (eq_lineThrough_of_mem hL hpm hl hpl hm).symm
  have hcl : c ∈ l := hline_pm ▸
    (areCollinear_iff_mem_lineThrough hL hpm c).mp (hB.areCollinear hpmc)
  obtain ⟨b, ⟨hb_ray, hmbc⟩, _⟩ := hC.existsUnique_ray hpm.symm hmc
  have hbl : b ∈ l := hline_pm ▸ (lineThrough_comm L m p) ▸
    hB.ray_subset_lineThrough hL m p hpm.symm hb_ray.1
  have hbmc : B b m c := hB.symm (between_of_mem_openRay_of_between hB (hB.symm hpmc) hb_ray)
  have hbc : b ≠ c := hB.ne₁₃ hbmc
  have hline_bc : lineThrough L b c = l := (eq_lineThrough_of_mem hL hbc hl hbl hcl).symm
  have hmb : m ≠ b := (hB.ne₁₂ hbmc).symm
  -- Step 3: build an auxiliary right-angled triangle `△ s n x` from `s, b, c`
  have hsb : s ≠ b := fun h ↦ hs (h ▸ hbl)
  have hsc : s ≠ c := fun h ↦ hs (h ▸ hcl)
  obtain ⟨x, ⟨hx_ray, hsxc⟩, _⟩ := hC.existsUnique_ray hsb hsc
  have hnc_sbc : ¬ AreCollinear L b c s := by
    intro hcol
    exact hs (hline_bc ▸ (areCollinear_iff_mem_lineThrough hL hbc s).mp hcol)
  have hx_not_sc : x ∉ lineThrough L s c := by
    intro hx_sc
    have hline_sx : lineThrough L s x = lineThrough L s c :=
      (eq_lineThrough_of_mem hL (Ne.symm hx_ray.2) (lineThrough_mem hL hsc)
        (mem_lineThrough_left L s c) hx_sc).symm
    have hb_sc : b ∈ lineThrough L s c :=
      hline_sx ▸ (eq_lineThrough_of_mem_ray hL hB hsb hx_ray).symm ▸ mem_lineThrough_right L s b
    exact hnc_sbc ((areCollinear_iff_mem_lineThrough hL hsc b).mpr hb_sc).perm₁₃
  have hxc : x ≠ c := fun h ↦ hx_not_sc (h ▸ mem_lineThrough_right L s c)
  have hs_not_xc : s ∉ lineThrough L x c := by
    intro hs_xc
    have hline : lineThrough L x c = lineThrough L s c :=
      eq_lineThrough_of_mem hL hsc (lineThrough_mem hL hxc) hs_xc
        (mem_lineThrough_right L x c)
    exact hx_not_sc (hline ▸ mem_lineThrough_left L x c)
  obtain ⟨n, hxnc, hnxc⟩ := hF.midpoints hxc
  have hpair_n : ArePairedRightAngles L B cong n x s c :=
    ⟨hxnc, hC.trans (hC.swap_left n x) hnxc, hs_not_xc, hsxc⟩
  have hrt_snx : IsRightAngle L B cong s n x :=
    (hpair_n.isRightAngle_left hL hB).symm
  -- Step 4: scale legs on `ray B n s` and `ray B n x` to `m s` and `m b`, and extend `x' n` to `y'`
  have hns : n ≠ s := fun h ↦ hs_not_xc (h ▸
    (areCollinear_iff_mem_lineThrough hL hxc n).mp (hB.areCollinear hxnc).perm₂₃)
  have hnx : n ≠ x := (hB.ne₁₂ hxnc).symm
  have hms : m ≠ s := fun h ↦ hs (h ▸ hm)
  obtain ⟨s', ⟨hs'_ray, hns'⟩, _⟩ := hC.existsUnique_ray hns hms
  obtain ⟨x', ⟨hx'_ray, hnx'⟩, _⟩ := hC.existsUnique_ray hnx hmb
  obtain ⟨y₀', hx'ny₀⟩ := hB.exists_extend hx'_ray.2
  obtain ⟨y', ⟨hy'_ray, hny'⟩, _⟩ := hC.existsUnique_ray (hB.ne₂₃ hx'ny₀) hmc
  have hx'ny' : B x' n y' := between_of_mem_openRay_of_between hB hx'ny₀ hy'_ray
  have hrt_s'nx' : IsRightAngle L B cong s' n x' :=
    hrt_snx.of_ray_eq hL hB hs'_ray.2 hx'_ray.2
      (hB.ray_eq_of_mem hL hns hs'_ray) (hB.ray_eq_of_mem hL hnx hx'_ray)
  obtain ⟨hrt_s'ny', hs'x'y'⟩ :=
    hrt_s'nx'.paired_opposite hF hx'ny' (hC.trans hnx' (hC.trans hmbc (hC.symm hny')))
  have hx'y'_bc : cong x' y' b c :=
    hC.add_between hx'ny' hbmc (hC.trans (hC.swap_left x' n) (hC.trans hnx' (hC.swap_left m b)))
      hny'
  -- Step 5: transport isosceles triangle `(x', y', s')` onto `(b, c)` on the side of `s`
  have hnc_x'y's' : ¬ AreCollinear L x' y' s' := by
    have hnc_s'nx' := hrt_s'nx'.not_areCollinear
    intro hcol
    have hline : lineThrough L x' y' = lineThrough L n x' :=
      (eq_lineThrough_of_mem hL (hB.ne₁₃ hx'ny') (lineThrough_mem hL (Ne.symm hx'_ray.2))
        (mem_lineThrough_right L n x')
        ((areCollinear_iff_mem_lineThrough hL (Ne.symm hx'_ray.2) y').mp
          (hB.areCollinear hx'ny').perm₁₂)).symm
    have hs'_nx' : s' ∈ lineThrough L n x' :=
      hline ▸ (areCollinear_iff_mem_lineThrough hL (hB.ne₁₃ hx'ny') s').mp hcol
    exact hnc_s'nx'
      ((areCollinear_iff_mem_lineThrough hL (Ne.symm hx'_ray.2) s').mpr hs'_nx').rot.rot
  obtain ⟨a, hss_as, hba, hca⟩ :=
    hF.axiomT hnc_x'y's' (hC.symm hx'y'_bc) (hline_bc.symm ▸ hs)
  rw [hline_bc] at hss_as
  have habc : cong a b a c :=
    hC.trans (hC.swap_left a b)
      (hC.trans hba (hC.trans (hC.swap_left x' s')
        (hC.trans hs'x'y' (hC.trans (hC.swap_left s' y')
          (hC.trans (hC.symm hca) (hC.swap_left c a))))))
  exact ⟨b, c, a, hbl, hcl, hss_as, hbmc, hmbc, hline_bc.symm ▸ hss_as.2.1, habc⟩

/-- Characterization of perpendicular lines via a single right angle at their intersection point. -/
theorem arePerpLines_iff_exists_rightAngle {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hF : EuclidFoundation L B cong)
    {l₁ l₂ : Set P} (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) {m : P} (hm₁ : m ∈ l₁) (hm₂ : m ∈ l₂) :
    ArePerpLines L B cong l₁ l₂ ↔
      ∃ b ∈ l₁ \ {m}, ∃ a ∈ l₂ \ {m}, IsRightAngle L B cong b m a := by
  have hL := hF.incidence
  have hB := hF.betweenness
  have hPS := hF.planeSep
  have hC := hF.congruence
  refine ⟨fun hperp ↦ ?_, fun ⟨b, ⟨hb₁, hbm⟩, a, ⟨ha₂, ham⟩, hrt_bma⟩ ↦ ?_⟩
  · have hne : l₁ ≠ l₂ := ArePerpLines.ne hL hB hPS hperp
    obtain ⟨_, _, m', ⟨hm'₁, hm'₂⟩, hrt⟩ := hperp
    have hm'_eq : m' = m :=
      subsingleton_inter_of_mem_ne hL hl₁ hl₂ hne ⟨hm'₁, hm'₂⟩ ⟨hm₁, hm₂⟩
    rw [hm'_eq] at hrt
    obtain ⟨b, hb₁, hbm⟩ := exists_ne_mem_of_mem_lines hL hB hPS hl₁ hm₁
    obtain ⟨a, ha₂, ham⟩ := exists_ne_mem_of_mem_lines hL hB hPS hl₂ hm₂
    exact ⟨b, ⟨hb₁, hbm⟩, a, ⟨ha₂, ham⟩, hrt b ⟨hb₁, hbm⟩ a ⟨ha₂, ham⟩⟩
  · refine ⟨hl₁, hl₂, m, ⟨hm₁, hm₂⟩, fun b' hb' a' ha' ↦ ?_⟩
    have hbm' : b ≠ m := hbm
    have ham' : a ≠ m := ham
    obtain ⟨c₀, hbmc₀⟩ := hB.exists_extend hbm'
    obtain ⟨c, ⟨hc_ray, hmcb⟩, _⟩ := hC.existsUnique_ray (hB.ne₂₃ hbmc₀) hbm'.symm
    have hbmc : B b m c := between_of_mem_openRay_of_between hB hbmc₀ hc_ray
    have hmbc : cong m b m c := hC.symm hmcb
    obtain ⟨d₀, hamd₀⟩ := hB.exists_extend ham'
    obtain ⟨d, ⟨hd_ray, hmda⟩, _⟩ := hC.existsUnique_ray (hB.ne₂₃ hamd₀) ham'.symm
    have hamd : B a m d := between_of_mem_openRay_of_between hB hamd₀ hd_ray
    have hmad : cong m a m d := hC.symm hmda
    have hrt_amb : IsRightAngle L B cong a m b := hrt_bma.symm
    have hrt_amc : IsRightAngle L B cong a m c :=
      (hrt_amb.paired_opposite hF hbmc hmbc).1
    have hrt_bmd : IsRightAngle L B cong b m d :=
      (hrt_bma.paired_opposite hF hamd hmad).1
    have hrt_cmd : IsRightAngle L B cong c m d :=
      (hrt_amc.symm.paired_opposite hF hamd hmad).1
    have hline₁ : lineThrough L m b = l₁ :=
      (eq_lineThrough_of_mem hL hbm'.symm hl₁ hm₁ hb₁).symm
    have hline₂ : lineThrough L m a = l₂ :=
      (eq_lineThrough_of_mem hL ham'.symm hl₂ hm₂ ha₂).symm
    have hb'_rays : ray B m b' = ray B m b ∨ ray B m b' = ray B m c := by
      have hu : b' ∈ ray B m b ∪ ray B m c :=
        (hB.ray_union_opposite_eq_lineThrough hL hbmc).symm ▸ hline₁.symm ▸ hb'.1
      rcases hu with h1 | h2
      · exact Or.inl (hB.ray_eq_of_mem hL hbm'.symm ⟨h1, hb'.2⟩)
      · exact Or.inr (hB.ray_eq_of_mem hL (hB.ne₂₃ hbmc) ⟨h2, hb'.2⟩)
    have ha'_rays : ray B m a' = ray B m a ∨ ray B m a' = ray B m d := by
      have hu : a' ∈ ray B m a ∪ ray B m d :=
        (hB.ray_union_opposite_eq_lineThrough hL hamd).symm ▸ hline₂.symm ▸ ha'.1
      rcases hu with h1 | h2
      · exact Or.inl (hB.ray_eq_of_mem hL ham'.symm ⟨h1, ha'.2⟩)
      · exact Or.inr (hB.ray_eq_of_mem hL (hB.ne₂₃ hamd) ⟨h2, ha'.2⟩)
    rcases hb'_rays with hrb | hrc <;> rcases ha'_rays with hra | hrd
    · exact hrt_bma.of_ray_eq hL hB hb'.2 ha'.2 hrb hra
    · exact hrt_bmd.of_ray_eq hL hB hb'.2 ha'.2 hrb hrd
    · exact hrt_amc.symm.of_ray_eq hL hB hb'.2 ha'.2 hrc hra
    · exact hrt_cmd.of_ray_eq hL hB hb'.2 ha'.2 hrc hrd

/-- **Corollary 1** (`Eucl.tex` Section 6): through each point `m` on a line `l`, there passes a
unique line perpendicular to `l`. -/
theorem corollary1_existsUnique_perp_line {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hF : EuclidFoundation L B cong)
    {l : Set P} (hl : l ∈ L) {m : P} (hm : m ∈ l) :
    ∃! perp : Set P, m ∈ perp ∧ ArePerpLines L B cong l perp := by
  have hL := hF.incidence
  have hB := hF.betweenness
  have hPS := hF.planeSep
  have hC := hF.congruence
  obtain ⟨s, hs⟩ := hL.exists_notMem_of_mem hl
  obtain ⟨b, c, a, hbl, hcl, hss_as, hbmc, hmbc, _, habc⟩ :=
    exists_pairedRightAngles hF hl hm hs
  have hline_bc : lineThrough L b c = l := (eq_lineThrough_of_mem hL (hB.ne₁₃ hbmc) hl hbl hcl).symm
  have hpair : ArePairedRightAngles L B cong m b a c :=
    ⟨hbmc, hmbc, hline_bc.symm ▸ hss_as.2.1, habc⟩
  have ham : a ≠ m := fun h ↦ hss_as.2.1 (h ▸ hm)
  have hl_ma : lineThrough L m a ∈ L := lineThrough_mem hL ham.symm
  have hperp₀ : ArePerpLines L B cong l (lineThrough L m a) :=
    (arePerpLines_iff_exists_rightAngle hF hl hl_ma hm (mem_lineThrough_left L m a)).mpr
      ⟨b, ⟨hbl, hB.ne₁₂ hbmc⟩, a, ⟨mem_lineThrough_right L m a, ham⟩,
        hpair.isRightAngle_left hL hB⟩
  refine ⟨lineThrough L m a, ⟨mem_lineThrough_left L m a, hperp₀⟩,
    fun perp ⟨hm_p, hperp_p⟩ ↦ ?_⟩
  have hne_lp : l ≠ perp := hperp_p.ne hL hB hPS
  obtain ⟨p₀, hp₀_p, hp₀_m⟩ := exists_ne_mem_of_mem_lines hL hB hPS hperp_p.2.1 hm_p
  have hp₀_l : p₀ ∉ l := fun hp₀_l ↦ hp₀_m
    (subsingleton_inter_of_mem_ne hL hl hperp_p.2.1 hne_lp ⟨hp₀_l, hp₀_p⟩ ⟨hm, hm_p⟩)
  obtain ⟨a₁, ha₁_p, ha₁_m, hss_a₁s⟩ :
      ∃ a₁ ∈ perp, a₁ ≠ m ∧ SameSide L B l a₁ s := by
    by_cases hss : SameSide L B l p₀ s
    · exact ⟨p₀, hp₀_p, hp₀_m, hss⟩
    · obtain ⟨q₀, hp₀mq₀⟩ := hB.exists_extend hp₀_m
      have hq₀_m : q₀ ≠ m := (hB.ne₂₃ hp₀mq₀).symm
      have hline_pm : lineThrough L p₀ m = perp :=
        (eq_lineThrough_of_mem hL hp₀_m hperp_p.2.1 hp₀_p hm_p).symm
      have hq₀_p : q₀ ∈ perp := hline_pm ▸
        (areCollinear_iff_mem_lineThrough hL hp₀_m q₀).mp (hB.areCollinear hp₀mq₀)
      have hq₀_l : q₀ ∉ l := fun hq₀_l ↦ hq₀_m
        (subsingleton_inter_of_mem_ne hL hl hperp_p.2.1 hne_lp ⟨hq₀_l, hq₀_p⟩ ⟨hm, hm_p⟩)
      have hopp_pq : OppositeSide L B l p₀ q₀ := ⟨hl, hp₀_l, hq₀_l, m, hm, hp₀mq₀⟩
      have hopp_ps : OppositeSide L B l p₀ s :=
        (oppositeSide_iff_not_sameSide hl hp₀_l hs).mpr hss
      exact ⟨q₀, hq₀_p, hq₀_m, (hopp_pq.symm hB).trans_oppositeSide hB hPS hopp_ps⟩
  obtain ⟨a₂, ⟨ha₂_ray, hma₂a⟩, _⟩ := hC.existsUnique_ray ha₁_m.symm ham.symm
  have ha₂_m : a₂ ≠ m := ha₂_ray.2
  have hline_ma₁ : lineThrough L m a₁ = perp :=
    (eq_lineThrough_of_mem hL ha₁_m.symm hperp_p.2.1 hm_p ha₁_p).symm
  have ha₂_p : a₂ ∈ perp :=
    hline_ma₁ ▸ hB.ray_subset_lineThrough hL m a₁ ha₁_m.symm ha₂_ray.1
  have hss_a₂a : SameSide L B l a₂ a :=
    ((SameSide.of_mem_openRay hL hB hl hm hss_a₁s.2.1 ha₂_ray).symm hB).trans hB hPS
      (hss_a₁s.trans hB hPS (hss_as.symm hB))
  obtain ⟨d₀, hamd₀⟩ := hB.exists_extend ham
  obtain ⟨d, ⟨hd_ray, hmda⟩, _⟩ := hC.existsUnique_ray (hB.ne₂₃ hamd₀) ham.symm
  have hamd : B a m d := between_of_mem_openRay_of_between hB hamd₀ hd_ray
  have hmad : cong m a m d := hC.symm hmda
  have hd_m : d ≠ m := (hB.ne₂₃ hamd).symm
  have hd_l : d ∉ l := fun hd_l ↦ hd_m
    (subsingleton_inter_of_mem_ne hL hl hl_ma (hperp₀.ne hL hB hPS)
      ⟨hd_l, (areCollinear_iff_mem_lineThrough hL ham.symm d).mp
        (hB.areCollinear hamd).perm₁₂⟩
      ⟨hm, mem_lineThrough_left L m a⟩)
  have hopp_ad : OppositeSide L B l a d := ⟨hl, hss_as.2.1, hd_l, m, hm, hamd⟩
  obtain ⟨_, hl_p, m', ⟨hm'₁, hm'₂⟩, hrt_p⟩ := hperp_p
  have hm'_eq : m' = m :=
    subsingleton_inter_of_mem_ne hL hl hl_p hne_lp ⟨hm'₁, hm'₂⟩ ⟨hm, hm_p⟩
  rw [hm'_eq] at hrt_p
  have hrt_bma₂ : IsRightAngle L B cong b m a₂ :=
    hrt_p b ⟨hbl, hB.ne₁₂ hbmc⟩ a₂ ⟨ha₂_p, ha₂_m⟩
  have hrt_cma₂ : IsRightAngle L B cong c m a₂ :=
    hrt_p c ⟨hcl, (hB.ne₂₃ hbmc).symm⟩ a₂ ⟨ha₂_p, ha₂_m⟩
  have hrt_bma : IsRightAngle L B cong b m a := hpair.isRightAngle_left hL hB
  have hrt_cma : IsRightAngle L B cong c m a := hpair.isRightAngle_right hL hB hC
  have ha₂b_ab : cong a₂ b a b :=
    hF.axiomR1 hrt_bma₂.symm hrt_bma.symm hma₂a (hC.refl m b)
  have ha₂c_ac : cong a₂ c a c :=
    hF.axiomR1 hrt_cma₂.symm hrt_cma.symm hma₂a (hC.refl m c)
  have hdb_ab : cong d b a b :=
    have h := (hrt_bma.paired_opposite hF hamd hmad).2
    hC.trans (hC.swap_left d b) (hC.trans (hC.symm h) (hC.swap_left b a))
  have hdc_ac : cong d c a c :=
    have h := (hrt_cma.paired_opposite hF hamd hmad).2
    hC.trans (hC.swap_left d c) (hC.trans (hC.symm h) (hC.swap_left c a))
  have ha₂_bc : a₂ ∉ lineThrough L b c := by rw [hline_bc]; exact hss_a₂a.2.1
  have hnc_a₂bc : ¬ AreCollinear L a₂ b c := fun hcol ↦
    ha₂_bc ((areCollinear_iff_mem_lineThrough hL (hB.ne₁₃ hbmc) a₂).mp hcol.rot)
  have hopp_bc_a₂d : OppositeSide L B (lineThrough L b c) a₂ d := by
    rw [hline_bc]; exact hss_a₂a.trans_oppositeSide hB hPS hopp_ad
  have hrh : IsRhombus L B cong a₂ b d c :=
    ⟨hnc_a₂bc, hopp_bc_a₂d,
      hC.trans ha₂b_ab (hC.trans (hC.symm hdb_ab) (hC.swap_left d b)),
      hC.trans (hC.swap_left b d) (hC.trans hdb_ab (hC.trans habc (hC.symm hdc_ac))),
      hC.trans hdc_ac (hC.trans (hC.symm ha₂c_ac) (hC.swap_left a₂ c))⟩
  obtain ⟨m'', ⟨⟨_, hm''_a₂d⟩, ⟨hbm''c, hm''bc⟩, _, _⟩, _⟩ := theorem2_rhombus_diagonals hF hrh
  have hm''_eq : m'' = m :=
    IsMidpoint.unique hL hB hC ⟨hbm''c, hm''bc⟩ ⟨hbmc, hC.trans (hC.swap_left b m) hmbc⟩
  rw [hm''_eq] at hm''_a₂d
  have ha₂d : a₂ ≠ d := by
    obtain ⟨z, _, ha₂zd⟩ := hopp_bc_a₂d.2.2.2
    exact hB.ne₁₃ ha₂zd
  have hline_md : lineThrough L m d = lineThrough L m a :=
    (eq_lineThrough_of_mem hL hd_m.symm (lineThrough_mem hL ham.symm)
      (mem_lineThrough_left L m a)
      ((areCollinear_iff_mem_lineThrough hL ham.symm d).mp (hB.areCollinear hamd).perm₁₂)).symm
  have hline_ma₂ : lineThrough L m a₂ = lineThrough L m d :=
    (eq_lineThrough_of_mem hL ha₂_m.symm (lineThrough_mem hL ha₂d)
      hm''_a₂d (mem_lineThrough_left L a₂ d)).symm.trans
      (eq_lineThrough_of_mem hL hd_m.symm (lineThrough_mem hL ha₂d)
        hm''_a₂d (mem_lineThrough_right L a₂ d))
  exact ((eq_lineThrough_of_mem_ray hL hB ha₁_m.symm ha₂_ray).trans hline_ma₁).symm.trans
    (hline_ma₂.trans hline_md)

/-- The perpendicular bisector of any chord `p q` (`p ≠ q`, `cong o p o q`) of a circle centered at
`o` passes through the center `o`. -/
theorem chord_perp_bisector_passes_through_center {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hF : EuclidFoundation L B cong) {o p q m : P}
    {perp : Set P} (hpq : p ≠ q) (heq : cong o p o q) (hm : IsMidpoint B cong m p q)
    (hperp_m : m ∈ perp) (hperp : ArePerpLines L B cong (lineThrough L p q) perp) :
    o ∈ perp := by
  have hL := hF.incidence
  have hB := hF.betweenness
  have hC := hF.congruence
  by_cases hom : o = m
  · exact hom ▸ hperp_m
  obtain ⟨hpmq, hmpq⟩ := hm
  have hl_pq : lineThrough L p q ∈ L := lineThrough_mem hL hpq
  have hm_pq : m ∈ lineThrough L p q :=
    (areCollinear_iff_mem_lineThrough hL hpq m).mp (hB.areCollinear hpmq).perm₂₃
  have ho_pq : o ∉ lineThrough L p q := by
    intro ho_pq
    have hop : o ≠ p := fun hop ↦ hpq ((hC.degen_iff (hop ▸ heq)).mp rfl)
    have hoq : o ≠ q := fun hoq ↦ hpq ((hC.degen_iff (hoq ▸ heq)).mpr rfl).symm
    have hcol_pqo : AreCollinear L p q o :=
      (areCollinear_iff_mem_lineThrough hL hpq o).mpr ho_pq
    rcases hB.trichotomy hpq hoq.symm hop.symm hcol_pqo with hpqo | hqpo | hpoq
    · have hp_ray : p ∈ ray B o p \ {o} := ⟨target_mem_ray B o p, hop.symm⟩
      have hq_ray : q ∈ ray B o p \ {o} := ⟨Or.inr (Or.inr (Or.inl (hB.symm hpqo))), hoq.symm⟩
      exact hpq ((hC.existsUnique_ray hop hoq).unique
        ⟨hp_ray, heq⟩ ⟨hq_ray, hC.refl o q⟩)
    · have hp_ray : p ∈ ray B o q \ {o} := ⟨Or.inr (Or.inr (Or.inl (hB.symm hqpo))), hop.symm⟩
      have hq_ray : q ∈ ray B o q \ {o} := ⟨target_mem_ray B o q, hoq.symm⟩
      exact hpq ((hC.existsUnique_ray hoq hop).unique
        ⟨hp_ray, hC.refl o p⟩ ⟨hq_ray, hC.symm heq⟩)
    · rcases hB.between_or_between_of_between_same hL hpoq hpmq hom with hpom | hpmo
      · have homq : B o m q := hB.trans_inner_right hpom hpmq
        obtain ⟨r, ⟨hr_ray, hmr_mo⟩, _⟩ := hC.existsUnique_ray (hB.ne₂₃ hpmq) hom
        have hpmr : B p m r := between_of_mem_openRay_of_between hB hpmq hr_ray
        have homr : B o m r := hB.trans_inner_right hpom hpmr
        have hopr : B p o r := hB.trans_outer_left hpom hpmr
        have hadd : cong q o p r :=
          hC.add_between (hB.symm homq) hpmr
            (hC.trans (hC.swap_left q m) (hC.symm hmpq))
            (hC.trans (hC.swap_left m o) (hC.symm hmr_mo))
        have hpor : cong p o p r :=
          hC.trans (hC.swap_left p o) (hC.trans heq (hC.trans (hC.swap_left o q) hadd))
        have ho_ray : o ∈ ray B p r \ {p} := ⟨Or.inr (Or.inr (Or.inl hopr)), hop⟩
        have hr_ray' : r ∈ ray B p r \ {p} := ⟨target_mem_ray B p r, (hB.ne₁₃ hopr).symm⟩
        have hor_eq : o = r :=
          (hC.existsUnique_ray (hB.ne₁₃ hopr) hop.symm).unique
            ⟨ho_ray, hC.refl p o⟩ ⟨hr_ray', hC.symm hpor⟩
        exact hB.ne₁₃ homr hor_eq
      · have hqmp : B q m p := hB.symm hpmq
        obtain ⟨r, ⟨hr_ray, hmr_mo⟩, _⟩ := hC.existsUnique_ray (hB.ne₁₂ hpmq).symm hom
        have hqmr : B q m r := between_of_mem_openRay_of_between hB hqmp hr_ray
        have hadd : cong q r p o :=
          hC.add_between hqmr hpmo
            (hC.trans (hC.swap_left q m) (hC.symm hmpq))
            (hC.trans hmr_mo (hC.swap_left o m))
        have hqr_qo : cong q r q o :=
          hC.trans hadd (hC.trans (hC.swap_left p o) (hC.trans heq (hC.swap_left o q)))
        have hr_ray_qm : r ∈ ray B q m \ {q} :=
          ⟨Or.inr (Or.inr (Or.inr hqmr)), (hB.ne₁₃ hqmr).symm⟩
        have ho_ray_qm : o ∈ ray B q m \ {q} := by
          refine ⟨?_, hoq⟩
          rcases hB.between_or_between_of_between_same hL hpmq hpoq (Ne.symm hom) with
            hpmo' | hpom'
          · exact Or.inr (Or.inr (Or.inl (hB.symm (hB.trans_inner_right hpmo' hpoq))))
          · exact Or.inr (Or.inr (Or.inr (hB.symm (hB.trans_inner_right hpom' hpmq))))
        have hro_eq : r = o :=
          (hC.existsUnique_ray (hB.ne₂₃ hpmq).symm hoq.symm).unique
            ⟨hr_ray_qm, hqr_qo⟩ ⟨ho_ray_qm, hC.refl q o⟩
        exact hB.ne₁₃
          (hB.trans_inner_right (hB.symm (hB.trans_inner_right hpmo hpoq)) hqmr) hro_eq.symm
  have hpair : ArePairedRightAngles L B cong m p o q :=
    ⟨hpmq, hC.trans (hC.swap_left m p) hmpq, ho_pq, heq⟩
  have hl_mo : lineThrough L m o ∈ L := lineThrough_mem hL (Ne.symm hom)
  have hperp_mo : ArePerpLines L B cong (lineThrough L p q) (lineThrough L m o) :=
    (arePerpLines_iff_exists_rightAngle hF hl_pq hl_mo hm_pq (mem_lineThrough_left L m o)).mpr
      ⟨p, ⟨mem_lineThrough_left L p q, hB.ne₁₂ hpmq⟩,
        o, ⟨mem_lineThrough_right L m o, hom⟩, hpair.isRightAngle_left hL hB⟩
  have heq_perp : lineThrough L m o = perp :=
    (corollary1_existsUnique_perp_line hF hl_pq hm_pq).unique
      ⟨mem_lineThrough_left L m o, hperp_mo⟩ ⟨hperp_m, hperp⟩
  exact heq_perp ▸ mem_lineThrough_right L m o

/-- **Corollary 2** (`Eucl.tex` Section 6, Euclid III.10): two distinct non-degenerate circles
have at most two points in common. -/
theorem corollary2_circles_inter_at_most_two {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hF : EuclidFoundation L B cong) {o₁ r₁ o₂ r₂ : P}
    (hne_circ : circle cong o₁ r₁ ≠ circle cong o₂ r₂) :
    ∀ p q r : P,
      p ∈ circle cong o₁ r₁ → p ∈ circle cong o₂ r₂ →
      q ∈ circle cong o₁ r₁ → q ∈ circle cong o₂ r₂ →
      r ∈ circle cong o₁ r₁ → r ∈ circle cong o₂ r₂ →
      p = q ∨ p = r ∨ q = r := by
  have hL := hF.incidence
  have hB := hF.betweenness
  have hPS := hF.planeSep
  have hC := hF.congruence
  intro p q r hp₁ hp₂ hq₁ hq₂ hr₁ hr₂
  by_contra! hdist
  obtain ⟨hpq, hpr, hqr⟩ := hdist
  have ho₁_pq : cong o₁ p o₁ q := hC.trans hp₁ (hC.symm hq₁)
  have ho₁_qr : cong o₁ q o₁ r := hC.trans hq₁ (hC.symm hr₁)
  have ho₂_pq : cong o₂ p o₂ q := hC.trans hp₂ (hC.symm hq₂)
  have ho₂_qr : cong o₂ q o₂ r := hC.trans hq₂ (hC.symm hr₂)
  obtain ⟨m₁, hm₁_pq, hm₁_cong⟩ := hF.midpoints hpq
  obtain ⟨m₂, hm₂_qr, hm₂_cong⟩ := hF.midpoints hqr
  have hl_pq : lineThrough L p q ∈ L := lineThrough_mem hL hpq
  have hl_qr : lineThrough L q r ∈ L := lineThrough_mem hL hqr
  have hm₁_on_pq : m₁ ∈ lineThrough L p q :=
    (areCollinear_iff_mem_lineThrough hL hpq m₁).mp (hB.areCollinear hm₁_pq).perm₂₃
  have hm₂_on_qr : m₂ ∈ lineThrough L q r :=
    (areCollinear_iff_mem_lineThrough hL hqr m₂).mp (hB.areCollinear hm₂_qr).perm₂₃
  obtain ⟨perp₁, ⟨hm₁_p₁, hperp₁⟩, _⟩ := corollary1_existsUnique_perp_line hF hl_pq hm₁_on_pq
  obtain ⟨perp₂, ⟨hm₂_p₂, hperp₂⟩, _⟩ := corollary1_existsUnique_perp_line hF hl_qr hm₂_on_qr
  have ho₁_p₁ : o₁ ∈ perp₁ :=
    chord_perp_bisector_passes_through_center hF hpq ho₁_pq ⟨hm₁_pq, hm₁_cong⟩ hm₁_p₁ hperp₁
  have ho₁_p₂ : o₁ ∈ perp₂ :=
    chord_perp_bisector_passes_through_center hF hqr ho₁_qr ⟨hm₂_qr, hm₂_cong⟩ hm₂_p₂ hperp₂
  have ho₂_p₁ : o₂ ∈ perp₁ :=
    chord_perp_bisector_passes_through_center hF hpq ho₂_pq ⟨hm₁_pq, hm₁_cong⟩ hm₁_p₁ hperp₁
  have ho₂_p₂ : o₂ ∈ perp₂ :=
    chord_perp_bisector_passes_through_center hF hqr ho₂_qr ⟨hm₂_qr, hm₂_cong⟩ hm₂_p₂ hperp₂
  have hne_perp : perp₁ ≠ perp₂ := by
    intro heq_perp
    by_cases hcol_pqr : AreCollinear L p q r
    · have hline_eq : lineThrough L p q = lineThrough L q r :=
        eq_lineThrough_of_mem hL hqr hl_pq (mem_lineThrough_right L p q)
          ((areCollinear_iff_mem_lineThrough hL hpq r).mp hcol_pqr)
      have hm₂_on_pq : m₂ ∈ lineThrough L p q := hline_eq ▸ hm₂_on_qr
      have hm₁_eq_m₂ : m₁ = m₂ :=
        subsingleton_inter_of_mem_ne hL hl_pq hperp₁.2.1 (hperp₁.ne hL hB hPS)
          ⟨hm₁_on_pq, hm₁_p₁⟩ ⟨hm₂_on_pq, heq_perp ▸ hm₂_p₂⟩
      have hqm₁r : B q m₁ r := hm₁_eq_m₂ ▸ hm₂_qr
      have hray_pr : ray B m₁ p = ray B m₁ r := by
        have hcol_pmr : AreCollinear L m₁ p r :=
          ⟨lineThrough L p q, hl_pq, hm₁_on_pq, mem_lineThrough_left L p q,
            (areCollinear_iff_mem_lineThrough hL hpq r).mp hcol_pqr⟩
        have hm₁p : m₁ ≠ p := (hB.ne₁₂ hm₁_pq).symm
        have hm₁r : m₁ ≠ r := hB.ne₂₃ hqm₁r
        have hnot_pmr : ¬ B p m₁ r := by
          intro hpmr
          have hne_lp₁ : lineThrough L p q ≠ perp₁ := hperp₁.ne hL hB hPS
          have hopp₁ : OppositeSide L B perp₁ p q :=
            (oppositeSide_line_iff_between hL hB hl_pq hperp₁.2.1 hne_lp₁
              hm₁_on_pq hm₁_p₁ (mem_lineThrough_left L p q) hm₁p.symm
              (mem_lineThrough_right L p q) (hB.ne₂₃ hm₁_pq).symm).mpr hm₁_pq
          have hopp₂ : OppositeSide L B perp₁ q r :=
            (oppositeSide_line_iff_between hL hB hl_pq hperp₁.2.1 hne_lp₁
              hm₁_on_pq hm₁_p₁ (mem_lineThrough_right L p q) (hB.ne₂₃ hm₁_pq).symm
              ((areCollinear_iff_mem_lineThrough hL hpq r).mp hcol_pqr) hm₁r.symm).mpr hqm₁r
          have hopp₃ : OppositeSide L B perp₁ p r :=
            (oppositeSide_line_iff_between hL hB hl_pq hperp₁.2.1 hne_lp₁
              hm₁_on_pq hm₁_p₁ (mem_lineThrough_left L p q) hm₁p.symm
              ((areCollinear_iff_mem_lineThrough hL hpq r).mp hcol_pqr) hm₁r.symm).mpr hpmr
          exact (hopp₁.trans_oppositeSide hB hPS hopp₂).2.2.2 hopp₃.2.2.2
        refine hB.ray_eq_of_mem hL hm₁r ⟨?_, hm₁p.symm⟩
        rcases hB.trichotomy hm₁p hpr hm₁r hcol_pmr with h1 | h2 | h3
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact absurd h2 hnot_pmr
        · exact Or.inr (Or.inr (Or.inr h3))
      have hp_ray : p ∈ ray B m₁ r \ {m₁} :=
        ⟨hray_pr ▸ target_mem_ray B m₁ p, (hB.ne₁₂ hm₁_pq)⟩
      have hr_ray : r ∈ ray B m₁ r \ {m₁} :=
        ⟨target_mem_ray B m₁ r, (hB.ne₂₃ hqm₁r).symm⟩
      have hcong_pr : cong m₁ p m₁ r :=
        hC.trans (hC.swap_left m₁ p)
          (hC.trans hm₁_cong (hC.trans (hC.swap_left m₁ q) (hm₁_eq_m₂ ▸ hm₂_cong)))
      exact hpr ((hC.existsUnique_ray (hB.ne₂₃ hqm₁r) (hB.ne₁₂ hm₁_pq).symm).unique
        ⟨hp_ray, hC.refl m₁ p⟩ ⟨hr_ray, hC.symm hcong_pr⟩)
    · have hne_lines : lineThrough L p q ≠ lineThrough L q r := fun heq ↦
        hcol_pqr ((areCollinear_iff_mem_lineThrough hL hpq r).mpr
          (heq ▸ mem_lineThrough_right L q r))
      have hm₁_q : m₁ ≠ q := hB.ne₂₃ hm₁_pq
      have hm₂_q : m₂ ≠ q := (hB.ne₁₂ hm₂_qr).symm
      have hm₁_m₂ : m₁ ≠ m₂ := fun heq ↦ hm₁_q
        (subsingleton_inter_of_mem_ne hL hl_pq hl_qr hne_lines
          ⟨hm₁_on_pq, heq ▸ hm₂_on_qr⟩ ⟨mem_lineThrough_right L p q, mem_lineThrough_left L q r⟩)
      have hnc_qm₁m₂ : ¬ AreCollinear L q m₁ m₂ := by
        intro hcol
        have hline₁ : lineThrough L q m₁ = lineThrough L p q :=
          (eq_lineThrough_of_mem hL hm₁_q.symm hl_pq (mem_lineThrough_right L p q) hm₁_on_pq).symm
        have hline₂ : lineThrough L q m₂ = lineThrough L q r :=
          (eq_lineThrough_of_mem hL hm₂_q.symm hl_qr (mem_lineThrough_left L q r) hm₂_on_qr).symm
        have hm₂_in : m₂ ∈ lineThrough L q m₁ :=
          (areCollinear_iff_mem_lineThrough hL hm₁_q.symm m₂).mp hcol
        exact hne_lines (hline₁.symm.trans ((eq_lineThrough_of_mem hL hm₂_q.symm
          (lineThrough_mem hL hm₁_q.symm) (mem_lineThrough_left L q m₁) hm₂_in).trans hline₂))
      have hne_perp₁ : lineThrough L p q ≠ perp₁ := hperp₁.ne hL hB hPS
      have hne_perp₂ : lineThrough L q r ≠ perp₂ := hperp₂.ne hL hB hPS
      obtain ⟨_, hl_p₁, m₁', ⟨hm₁'₁, hm₁'₂⟩, hrt_p₁⟩ := hperp₁
      have hm₁'_eq : m₁' = m₁ :=
        subsingleton_inter_of_mem_ne hL hl_pq hl_p₁ hne_perp₁
          ⟨hm₁'₁, hm₁'₂⟩ ⟨hm₁_on_pq, hm₁_p₁⟩
      rw [hm₁'_eq] at hrt_p₁
      obtain ⟨_, hl_p₂, m₂', ⟨hm₂'₁, hm₂'₂⟩, hrt_p₂⟩ := hperp₂
      have hm₂'_eq : m₂' = m₂ :=
        subsingleton_inter_of_mem_ne hL hl_qr hl_p₂ hne_perp₂
          ⟨hm₂'₁, hm₂'₂⟩ ⟨hm₂_on_qr, hm₂_p₂⟩
      rw [hm₂'_eq] at hrt_p₂
      have hrt₁ : IsRightAngle L B cong q m₁ m₂ :=
        hrt_p₁ q ⟨mem_lineThrough_right L p q, hm₁_q.symm⟩
          m₂ ⟨heq_perp ▸ hm₂_p₂, hm₁_m₂.symm⟩
      have hrt₂ : IsRightAngle L B cong q m₂ m₁ :=
        hrt_p₂ q ⟨mem_lineThrough_left L q r, hm₂_q.symm⟩
          m₁ ⟨heq_perp ▸ hm₁_p₁, hm₁_m₂⟩
      exact hF.axiomR2 (fun h ↦ hnc_qm₁m₂ h.rot.rot) hrt₁.symm hrt₂.symm
  have ho_eq : o₁ = o₂ :=
    subsingleton_inter_of_mem_ne hL hperp₁.2.1 hperp₂.2.1 hne_perp ⟨ho₁_p₁, ho₁_p₂⟩ ⟨ho₂_p₁, ho₂_p₂⟩
  have hrad : cong o₁ r₁ o₂ r₂ :=
    hC.trans (hC.symm hp₁) (ho_eq ▸ hp₂)
  apply hne_circ
  ext x
  simp only [mem_circle_iff]
  exact ⟨fun hx ↦ hC.trans (ho_eq ▸ hx) hrad, fun hx ↦ hC.trans (ho_eq.symm ▸ hx) (hC.symm hrad)⟩

end RightAnglesAndRhombus

end Papers.arxiv_2501_17406
