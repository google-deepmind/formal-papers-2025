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
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Order.Group.Defs

/-!
# Line Transport, Ordered Lines, and the Translation Group

This module formalizes Section 4 of Peter M. Johnson, *An analysis of Euclid's geometrical
foundations* (`arXiv:2501.17406`): unique circle-ray intersection, strict monotonicity of
segments along betweenness, Theorem 1 (unique congruence-preserving bijection between lines
induced by transporting a non-degenerate segment), ordered lines, the regularly acting ordered
abelian translation group $T$, canonical translation-group isomorphisms between ordered lines,
and positive $T$-valued segment magnitudes.

## Main declarations

- `existsUnique_mem_ray_inter_circle`, `not_cong_of_between_left`, `not_cong_of_between_right`.
- `lineTransport`, `lineTransportEquiv`, `theorem1_line_transport`,
  `lineTransportEquiv_between_iff`, `lineTransportEquiv_mem_ray_iff`.
- `OrderedLine`, `lineLt`, `lineLe`, `lineLt_between_iff`.
- `LineTranslation`, `existsUnique_lineTranslation_apply`, `lineTranslationEquivPoint`,
  `orderedLineEquiv`, `lineTranslationAddEquiv`, `lineTranslationAddEquiv_strictMono`.
- `segMag`, `segMag_pos`, `existsUnique_segMag`, `segMag_eq_iff`, `segMag_add_of_between`.

## Source correspondence

- `arXiv:2501.17406`, Section 4 (`Equality and comparison of segments`):
  - Circle-ray intersection & whole-greater-than-part monotonicity:
    `existsUnique_mem_ray_inter_circle`, `not_cong_of_between_left`, `not_cong_of_between_right`.
  - Theorem 1: `lineTransport`, `lineTransportEquiv`, `theorem1_line_transport`.
  - Ordered lines, translation group $T$, and $T$-valued segment magnitudes:
    `OrderedLine`, `lineLt`, `lineLe`, `LineTranslation`, `existsUnique_lineTranslation_apply`,
    `lineTranslationEquivPoint`, `lineTranslationAddEquiv`, `segMag`, `segMag_eq_iff`,
    `segMag_add_of_between`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_17406

open BirkhoffGeometry

section CircleRayAndMonotonicity

variable {P : Type*}

/-- Every point on a circle of positive radius differs from the center. -/
lemma ne_origin_of_mem_circle {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hC : SegmentCongruenceAxioms L B cong) {o r x : P}
    (hor : o ≠ r) (hx : x ∈ circle cong o r) : x ≠ o := by
  intro hxo; subst hxo; exact hor ((hC.degen_iff hx).mp rfl)

/-- Every ray based at `o` intersects any non-degenerate circle centered at `o` in a unique
point. -/
theorem existsUnique_mem_ray_inter_circle {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hC : SegmentCongruenceAxioms L B cong) {o a r : P}
    (hoa : o ≠ a) (hor : o ≠ r) : ∃! x : P, x ∈ ray B o a ∩ circle cong o r := by
  obtain ⟨x, ⟨hx_ray, hx_cong⟩, huniq⟩ := hC.existsUnique_ray hoa hor
  exact ⟨x, ⟨hx_ray.1, hx_cong⟩, fun y ⟨hy_ray, hy_cong⟩ ↦
    huniq y ⟨⟨hy_ray, ne_origin_of_mem_circle hC hor hy_cong⟩, hy_cong⟩⟩

/-- If `q` lies strictly between `o` and `p`, then `o p` is not congruent to `o q`. -/
theorem not_cong_of_between_left {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {o q p : P} (h : B o q p) : ¬ cong o p o q := by
  intro hcong
  obtain ⟨_, hqp, hop, _⟩ := hB.strict h
  exact hqp ((hC.existsUnique_ray hop (hB.ne₁₂ h)).unique
    ⟨⟨target_mem_ray B o p, hop.symm⟩, hcong⟩
    ⟨⟨Or.inr (Or.inr (Or.inl h)), (hB.ne₁₂ h).symm⟩, hC.refl o q⟩).symm

/-- If `p` lies strictly between `o` and `q`, then `o p` is not congruent to `o q`. -/
theorem not_cong_of_between_right {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {o p q : P} (h : B o p q) : ¬ cong o p o q :=
  fun hcong ↦ not_cong_of_between_left hB hC h (hC.symm hcong)

end CircleRayAndMonotonicity

section RayDecomposition

variable {P : Type*}

/-- Every segment `a b` (`a ≠ b`) extends past `a` to a point `c` with `B c a b`. -/
lemma exists_between_left {L : Set (Set P)} {B : P → P → P → Prop}
    (hB : BetweennessAxioms L B) {a b : P} (hab : a ≠ b) : ∃ c : P, B c a b :=
  let ⟨c, h⟩ := hB.exists_extend hab.symm; ⟨c, hB.symm h⟩

/-- A point on the open ray `ray B a b \ {a}` never lies on the opposite side of `a` from `b`. -/
lemma not_between_left_of_mem_openRay {L : Set (Set P)} {B : P → P → P → Prop}
    (hB : BetweennessAxioms L B) {a b x : P} (hx : x ∈ ray B a b \ {a}) : ¬ B x a b := by
  intro hxab
  rcases hx.1 with rfl | rfl | haxb | habx
  · exact hx.2 rfl
  · exact hB.ne₁₃ hxab rfl
  · exact hB.not_between_left haxb hxab
  · exact hB.not_between_right (hB.symm habx) hxab

/-- Two points on the same open ray from `a` cannot have `a` strictly between them. -/
lemma not_between_origin_of_mem_openRay {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {a b x y : P} (hab : a ≠ b)
    (hx : x ∈ ray B a b \ {a}) (hy : y ∈ ray B a b \ {a}) : ¬ B x a y :=
  fun hxy ↦ not_between_left_of_mem_openRay hB (hB.ray_eq_of_mem hL hab hx ▸ hy) (hB.symm hxy)

/-- Two distinct points on an open ray from `a` are ordered by strict betweenness from `a`. -/
lemma between_or_between_of_mem_openRay {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {a b x y : P} (hab : a ≠ b)
    (hx : x ∈ ray B a b \ {a}) (hy : y ∈ ray B a b \ {a}) (hxy : x ≠ y) :
    B a x y ∨ B a y x := by
  have hcol : AreCollinear L a x y := ⟨lineThrough L a b, lineThrough_mem hL hab,
    mem_lineThrough_left L a b, hB.ray_subset_lineThrough hL a b hab hx.1,
    hB.ray_subset_lineThrough hL a b hab hy.1⟩
  rcases hB.trichotomy (Ne.symm hx.2) hxy (Ne.symm hy.2) hcol with h1 | h2 | h3
  · exact Or.inl h1
  · exact absurd h2 (not_between_origin_of_mem_openRay hL hB hab hx hy)
  · exact Or.inr h3

/-- If `B a y x` and `w ∈ ray B y x \ {y}`, then `B a y w`. -/
lemma between_of_between_mem_openRay {L : Set (Set P)} {B : P → P → P → Prop}
    (hB : BetweennessAxioms L B) {a y x w : P} (hayx : B a y x)
    (hw : w ∈ ray B y x \ {y}) : B a y w := by
  rcases hw.1 with rfl | rfl | hywx | hyxw
  · exact absurd rfl hw.2
  · exact hayx
  · exact hB.symm (hB.trans_inner_right (hB.symm hywx) (hB.symm hayx))
  · exact hB.trans_of_between_left hayx hyxw

/-- Any point on `lineThrough L a b` (`a ≠ b`) equals `a`, lies on `ray B a b \ {a}`, or lies on
the opposite open ray `{x | B x a b}`. -/
lemma lineThrough_trichotomy {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {a b x : P} (hab : a ≠ b)
    (hx : x ∈ lineThrough L a b) : x = a ∨ x ∈ ray B a b \ {a} ∨ B x a b := by
  by_cases hxa : x = a; · exact Or.inl hxa
  by_cases hxb : x = b; · exact Or.inr (Or.inl ⟨hxb ▸ target_mem_ray B a b, hxa⟩)
  rcases hB.trichotomy hab (Ne.symm hxb) (Ne.symm hxa)
      ((areCollinear_iff_mem_lineThrough hL hab x).mpr hx) with habx | hbax | haxb
  · exact Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr habx)), hxa⟩)
  · exact Or.inr (Or.inr (hB.symm hbax))
  · exact Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl haxb)), hxa⟩)

/-- If `B c a b`, then `x` satisfies `B x a b` iff `x ∈ ray B a c \ {a}`. -/
lemma between_left_iff_mem_opposite_openRay {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {c a b x : P}
    (hc : B c a b) : B x a b ↔ x ∈ ray B a c \ {a} := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hxa : x ≠ a := hB.ne₁₂ hx
    have hxl : x ∈ lineThrough L a c := by
      obtain ⟨l, hl, hcl, hal, hbl⟩ := hB.areCollinear hc
      obtain ⟨l', hl', hxl', hal', hbl'⟩ := hB.areCollinear hx
      rw [← eq_lineThrough_of_mem hL (hB.ne₁₂ hc).symm hl hal hcl,
        (hL.2.1 a b (hB.ne₂₃ hc)).unique ⟨hl, hal, hbl⟩ ⟨hl', hal', hbl'⟩]
      exact hxl'
    rcases (hB.ray_union_opposite_eq_lineThrough hL hc ▸ hxl : x ∈ ray B a c ∪ ray B a b) with
      hxc | hxb
    · exact ⟨hxc, hxa⟩
    · exact absurd hx (not_between_left_of_mem_openRay hB ⟨hxb, hxa⟩)
  · rcases hx.1 with rfl | rfl | hayc | hacy
    · exact absurd rfl hx.2
    · exact hc
    · exact hB.trans_inner_right (hB.symm hayc) hc
    · exact hB.trans_of_between_right (hB.symm hacy) hc

/-- Unique segment transport to the open ray opposite `ray B a' b'`. -/
lemma existsUnique_between_left_cong {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a' b' p q : P} (ha'b' : a' ≠ b') (hpq : p ≠ q) :
    ∃! y' : P, B y' a' b' ∧ cong a' y' p q := by
  obtain ⟨c', hc'⟩ := exists_between_left hB ha'b'
  obtain ⟨y', ⟨hy'_ray, hy'_cong⟩, huniq⟩ := hC.existsUnique_ray (hB.ne₁₂ hc').symm hpq
  exact ⟨y', ⟨(between_left_iff_mem_opposite_openRay hL hB hc').mpr hy'_ray, hy'_cong⟩,
    fun z' ⟨hz'b, hz'c⟩ ↦
      huniq z' ⟨(between_left_iff_mem_opposite_openRay hL hB hc').mp hz'b, hz'c⟩⟩

/-- Congruent ray transport preserves betweenness and pairwise distances along an open ray. -/
lemma rayTransport_between_and_cong {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b a' b' x y x' y' : P}
    (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hx : x ∈ ray B a b \ {a}) (hy : y ∈ ray B a b \ {a})
    (hx' : x' ∈ ray B a' b' \ {a'}) (hy' : y' ∈ ray B a' b' \ {a'})
    (hcong_x : cong a' x' a x) (hcong_y : cong a' y' a y) :
    (x = y ↔ x' = y') ∧ (B a x y ↔ B a' x' y') ∧ cong x' y' x y := by
  have heq_iff : x = y ↔ x' = y' :=
    ⟨fun h ↦ by
      subst h
      exact (hC.existsUnique_ray ha'b' (Ne.symm hx.2)).unique ⟨hx', hcong_x⟩ ⟨hy', hcong_y⟩,
     fun h ↦ by
      subst h; exact (hC.existsUnique_ray hab (Ne.symm hx'.2)).unique
        ⟨hx, hC.symm hcong_x⟩ ⟨hy, hC.symm hcong_y⟩⟩
  suffices hbet_imp : ∀ {u v u' v' : P},
      u ∈ ray B a b \ {a} → v ∈ ray B a b \ {a} →
      u' ∈ ray B a' b' \ {a'} → v' ∈ ray B a' b' \ {a'} →
      cong a' u' a u → cong a' v' a v → B a u v → B a' u' v' by
    have hbet_iff : B a x y ↔ B a' x' y' :=
      ⟨hbet_imp hx hy hx' hy' hcong_x hcong_y, fun h' ↦ by
        by_cases hxy : x = y
        · exact absurd (heq_iff.mp hxy) (hB.ne₂₃ h')
        · rcases between_or_between_of_mem_openRay hL hB hab hx hy hxy with h1 | h2
          · exact h1
          · exact absurd (hbet_imp hy hx hy' hx' hcong_y hcong_x h2) (hB.not_between_right h')⟩
    have hcong_xy : cong x' y' x y := by
      by_cases hxy : x = y
      · have hx'y' := heq_iff.mp hxy; subst hxy hx'y'; exact hC.zero_cong x' x
      · rcases between_or_between_of_mem_openRay hL hB hab hx hy hxy with h1 | h2
        · exact hC.sub_between (hbet_iff.mp h1) h1 hcong_y hcong_x
        · exact hC.cong_comm (hC.sub_between (hbet_imp hy hx hy' hx' hcong_y hcong_x h2)
            h2 hcong_x hcong_y)
    exact ⟨heq_iff, hbet_iff, hcong_xy⟩
  intro u v u' v' hu hv hu' hv' hcu hcv hauv
  have hu'v' : u' ≠ v' := fun h ↦ by
    subst h; exact hB.ne₂₃ hauv ((hC.existsUnique_ray hab (Ne.symm hu'.2)).unique
      ⟨hu, hC.symm hcu⟩ ⟨hv, hC.symm hcv⟩)
  rcases between_or_between_of_mem_openRay hL hB ha'b' hu' hv' hu'v' with h1 | h2
  · exact h1
  · exfalso
    obtain ⟨e, have_ext⟩ := hB.exists_extend (hB.ne₁₃ hauv)
    obtain ⟨w, ⟨hw_ray, hw_cong⟩, _⟩ := hC.existsUnique_ray (hB.ne₂₃ have_ext) (hB.ne₂₃ h2)
    have hauw : B a u w :=
      hB.trans_outer_left hauv (between_of_between_mem_openRay hB have_ext hw_ray)
    have hw_in_ray : w ∈ ray B a b \ {a} := by
      rw [← hB.ray_eq_of_mem hL hab hu]; exact ⟨Or.inr (Or.inr (Or.inr hauw)), (hB.ne₁₃ hauw).symm⟩
    have hw_eq_u : w = u := (hC.existsUnique_ray hab (hB.ne₁₂ hauv)).unique
      ⟨hw_in_ray, hC.trans (hC.add_between (between_of_between_mem_openRay hB have_ext hw_ray)
        h2 (hC.symm hcv) hw_cong) hcu⟩ ⟨hu, hC.refl a u⟩
    exact hB.ne₂₃ (hw_eq_u ▸ hauw) rfl

end RayDecomposition

section LineTransportTheorem

variable {P : Type*}

/-- Transport of points from `lineThrough L a b` to `lineThrough L a' b'` induced by transporting
segment `a b` (`a ≠ b`) to congruent segment `a' b'` (`a' ≠ b'`). -/
noncomputable def lineTransport {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b a' b' : P} (_hab : a ≠ b) (ha'b' : a' ≠ b')
    (_hcong : cong a b a' b') (x : lineThrough L a b) : lineThrough L a' b' :=
  @dite _ (x.1 = a) (Classical.propDecidable _)
    (fun _ ↦ ⟨a', mem_lineThrough_left L a' b'⟩)
    (fun hxa ↦ @dite _ (x.1 ∈ ray B a b \ {a}) (Classical.propDecidable _)
      (fun hx_ray ↦
        let ex := hC.existsUnique_ray ha'b' (Ne.symm hx_ray.2)
        ⟨ex.choose, hB.ray_subset_lineThrough hL a' b' ha'b' ex.choose_spec.1.1.1⟩)
      (fun _ ↦
        let ex := existsUnique_between_left_cong hL hB hC ha'b' (Ne.symm hxa)
        ⟨ex.choose, (areCollinear_iff_mem_lineThrough hL ha'b' ex.choose).mp
          (hB.areCollinear ex.choose_spec.1.1).perm₁₂.perm₂₃⟩))

private lemma lineTransport_apply {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hcong : cong a b a' b') (x : lineThrough L a b) :
    lineTransport hL hB hC hab ha'b' hcong x =
      @dite _ (x.1 = a) (Classical.propDecidable _)
        (fun _ ↦ ⟨a', mem_lineThrough_left L a' b'⟩)
        (fun hxa ↦ @dite _ (x.1 ∈ ray B a b \ {a}) (Classical.propDecidable _)
          (fun hx_ray ↦
            let ex := hC.existsUnique_ray ha'b' (Ne.symm hx_ray.2)
            ⟨ex.choose, hB.ray_subset_lineThrough hL a' b' ha'b' ex.choose_spec.1.1.1⟩)
          (fun _ ↦
            let ex := existsUnique_between_left_cong hL hB hC ha'b' (Ne.symm hxa)
            ⟨ex.choose, (areCollinear_iff_mem_lineThrough hL ha'b' ex.choose).mp
              (hB.areCollinear ex.choose_spec.1.1).perm₁₂.perm₂₃⟩)) := rfl

/-- `lineTransport` sends `a` to `a'`. -/
@[simp] lemma lineTransport_left {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hcong : cong a b a' b') :
    lineTransport hL hB hC hab ha'b' hcong ⟨a, mem_lineThrough_left L a b⟩ =
      ⟨a', mem_lineThrough_left L a' b'⟩ := by
  classical
  rw [lineTransport_apply hL hB hC hab ha'b' hcong]; split_ifs with h1 h2
  · rfl
  · exact absurd rfl h1
  · exact absurd rfl h1

/-- `lineTransport` sends `b` to `b'`. -/
@[simp] lemma lineTransport_right {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hcong : cong a b a' b') :
    lineTransport hL hB hC hab ha'b' hcong ⟨b, mem_lineThrough_right L a b⟩ =
      ⟨b', mem_lineThrough_right L a' b'⟩ := by
  classical
  have hb_ray : b ∈ ray B a b \ {a} := ⟨target_mem_ray B a b, hab.symm⟩
  rw [lineTransport_apply]; split_ifs with h1
  · exact absurd h1 hab.symm
  · exact Subtype.ext ((hC.existsUnique_ray ha'b' hab).unique
      (hC.existsUnique_ray ha'b' hab).choose_spec.1
      ⟨⟨target_mem_ray B a' b', ha'b'.symm⟩, hC.symm hcong⟩)

/-- For `x ∈ ray B a b \ {a}`, `lineTransport` maps `x` into `ray B a' b' \ {a'}` with
`cong a' (φ x).1 a x.1`. -/
lemma lineTransport_spec_openRay {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hcong : cong a b a' b') {x : lineThrough L a b} (hx : x.1 ∈ ray B a b \ {a}) :
    (lineTransport hL hB hC hab ha'b' hcong x).1 ∈ ray B a' b' \ {a'} ∧
      cong a' (lineTransport hL hB hC hab ha'b' hcong x).1 a x.1 := by
  classical
  rw [lineTransport_apply]; split_ifs with h1
  · exact absurd h1 hx.2
  · exact (hC.existsUnique_ray ha'b' (Ne.symm hx.2)).choose_spec.1

/-- For `B x.1 a b`, `lineTransport` maps `x` to a point `x'` with `B x' a' b'` and
`cong a' x' a x.1`. -/
lemma lineTransport_spec_between_left {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hcong : cong a b a' b') {x : lineThrough L a b} (hx : B x.1 a b) :
    B (lineTransport hL hB hC hab ha'b' hcong x).1 a' b' ∧
      cong a' (lineTransport hL hB hC hab ha'b' hcong x).1 a x.1 := by
  classical
  have hxa : x.1 ≠ a := hB.ne₁₂ hx
  have hnot_ray : ¬ x.1 ∈ ray B a b \ {a} := fun h ↦ not_between_left_of_mem_openRay hB h hx
  rw [lineTransport_apply]; split_ifs with h1
  · exact absurd h1 hxa
  · exact (existsUnique_between_left_cong hL hB hC ha'b' (Ne.symm hxa)).choose_spec.1

/-- `lineTransport` preserves distance from the basepoint `a` to `a'`. -/
lemma lineTransport_cong_left {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hcong : cong a b a' b') (x : lineThrough L a b) :
    cong a' (lineTransport hL hB hC hab ha'b' hcong x).1 a x.1 := by
  rcases lineThrough_trichotomy hL hB hab x.2 with hxa | hx_ray | hx_opp
  · rw [(Subtype.ext hxa : x = ⟨a, mem_lineThrough_left L a b⟩), lineTransport_left]
    exact hC.zero_cong a' a
  · exact (lineTransport_spec_openRay hL hB hC hab ha'b' hcong hx_ray).2
  · exact (lineTransport_spec_between_left hL hB hC hab ha'b' hcong hx_opp).2

/-- `lineTransport` preserves congruence between arbitrary pairs of points on
`lineThrough L a b`. -/
theorem lineTransport_cong {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hcong : cong a b a' b') (x y : lineThrough L a b) :
    cong (lineTransport hL hB hC hab ha'b' hcong x).1
      (lineTransport hL hB hC hab ha'b' hcong y).1 x.1 y.1 := by
  by_cases hxa : x.1 = a
  · rw [(Subtype.ext hxa : x = ⟨a, mem_lineThrough_left L a b⟩), lineTransport_left]
    exact lineTransport_cong_left hL hB hC hab ha'b' hcong y
  by_cases hya : y.1 = a
  · rw [(Subtype.ext hya : y = ⟨a, mem_lineThrough_left L a b⟩), lineTransport_left]
    exact hC.cong_comm (lineTransport_cong_left hL hB hC hab ha'b' hcong x)
  rcases lineThrough_trichotomy hL hB hab x.2 with h | hx_ray | hx_opp
  · exact absurd h hxa
  · obtain ⟨hx'_ray, hx'_c⟩ := lineTransport_spec_openRay hL hB hC hab ha'b' hcong hx_ray
    rcases lineThrough_trichotomy hL hB hab y.2 with h | hy_ray | hy_opp
    · exact absurd h hya
    · obtain ⟨hy'_ray, hy'_c⟩ := lineTransport_spec_openRay hL hB hC hab ha'b' hcong hy_ray
      exact (rayTransport_between_and_cong hL hB hC hab ha'b' hx_ray hy_ray hx'_ray hy'_ray
        hx'_c hy'_c).2.2
    · obtain ⟨hy'_opp, hy'_c⟩ := lineTransport_spec_between_left hL hB hC hab ha'b' hcong hy_opp
      exact hC.cong_comm (hC.add_between
        (hB.symm ((between_left_iff_mem_opposite_openRay hL hB (hB.symm hy'_opp)).mpr hx'_ray))
        (hB.symm ((between_left_iff_mem_opposite_openRay hL hB (hB.symm hy_opp)).mpr hx_ray))
        (hC.cong_comm hy'_c) hx'_c)
  · obtain ⟨hx'_opp, hx'_c⟩ := lineTransport_spec_between_left hL hB hC hab ha'b' hcong hx_opp
    rcases lineThrough_trichotomy hL hB hab y.2 with h | hy_ray | hy_opp
    · exact absurd h hya
    · obtain ⟨hy'_ray, hy'_c⟩ := lineTransport_spec_openRay hL hB hC hab ha'b' hcong hy_ray
      exact hC.add_between
        (hB.symm ((between_left_iff_mem_opposite_openRay hL hB (hB.symm hx'_opp)).mpr hy'_ray))
        (hB.symm ((between_left_iff_mem_opposite_openRay hL hB (hB.symm hx_opp)).mpr hy_ray))
        (hC.cong_comm hx'_c) hy'_c
    · obtain ⟨c, hc⟩ := exists_between_left hB hab
      obtain ⟨c', hc'⟩ := exists_between_left hB ha'b'
      obtain ⟨hy'_opp, hy'_c⟩ := lineTransport_spec_between_left hL hB hC hab ha'b' hcong hy_opp
      exact (rayTransport_between_and_cong hL hB hC (hB.ne₁₂ hc).symm (hB.ne₁₂ hc').symm
        ((between_left_iff_mem_opposite_openRay hL hB hc).mp hx_opp)
        ((between_left_iff_mem_opposite_openRay hL hB hc).mp hy_opp)
        ((between_left_iff_mem_opposite_openRay hL hB hc').mp hx'_opp)
        ((between_left_iff_mem_opposite_openRay hL hB hc').mp hy'_opp)
        hx'_c hy'_c).2.2

/-- Any congruence-preserving map `lineThrough L a b → lineThrough L a' b'` sending `a ↦ a'` and
`b ↦ b'` coincides with `lineTransport`. -/
theorem eq_lineTransport_of_cong {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hcong : cong a b a' b') {f : lineThrough L a b → lineThrough L a' b'}
    (hfa : f ⟨a, mem_lineThrough_left L a b⟩ = ⟨a', mem_lineThrough_left L a' b'⟩)
    (hfb : f ⟨b, mem_lineThrough_right L a b⟩ = ⟨b', mem_lineThrough_right L a' b'⟩)
    (hf_cong : ∀ x y : lineThrough L a b, cong (f x).1 (f y).1 x.1 y.1) :
    f = lineTransport hL hB hC hab ha'b' hcong := by
  ext x
  have hc_a : cong a' (f x).1 a x.1 := by
    have h := hf_cong ⟨a, mem_lineThrough_left L a b⟩ x; rwa [hfa] at h
  have hc_b : cong b' (f x).1 b x.1 := by
    have h := hf_cong ⟨b, mem_lineThrough_right L a b⟩ x; rwa [hfb] at h
  rcases lineThrough_trichotomy hL hB hab x.2 with hxa | hx_ray | hx_opp
  · rw [(Subtype.ext hxa : x = ⟨a, mem_lineThrough_left L a b⟩), hfa, lineTransport_left]
  · obtain ⟨hx'_ray, hx'_c⟩ := lineTransport_spec_openRay hL hB hC hab ha'b' hcong hx_ray
    suffices hfx'_ray : (f x).1 ∈ ray B a' b' \ {a'} from
      (hC.existsUnique_ray ha'b' (Ne.symm hx_ray.2)).unique ⟨hfx'_ray, hc_a⟩ ⟨hx'_ray, hx'_c⟩
    rcases lineThrough_trichotomy hL hB ha'b' (f x).2 with hfxa' | hfx_ray | hfx_opp
    · exfalso; exact hx_ray.2 ((hC.degen_iff (hfxa' ▸ hc_a)).mp rfl).symm
    · exact hfx_ray
    · exfalso
      have hb'fx : b' ≠ (f x).1 := (hB.ne₁₃ hfx_opp).symm
      rcases hx_ray.1 with hxa' | hxb | haxb | habx
      · exact hx_ray.2 hxa'
      · exact hb'fx ((hC.degen_iff (hxb ▸ hc_b)).mpr rfl)
      · exact hB.not_between_right (hB.symm hfx_opp)
          ((rayTransport_between_and_cong hL hB hC hab.symm hb'fx
            ⟨Or.inr (Or.inr (Or.inl (hB.symm haxb))), (hB.ne₁₂ (hB.symm haxb)).symm⟩
            ⟨target_mem_ray B b a, hab⟩ ⟨target_mem_ray B b' (f x).1, hb'fx.symm⟩
            ⟨Or.inr (Or.inr (Or.inl (hB.symm hfx_opp))), ha'b'⟩
            hc_b (hC.cong_comm (hC.symm hcong))).2.1.mp (hB.symm haxb))
      · exact hB.not_between_right hfx_opp
          ((rayTransport_between_and_cong hL hB hC (hB.ne₁₃ habx).symm hb'fx.symm
            ⟨Or.inr (Or.inr (Or.inl (hB.symm habx))), (hB.ne₁₂ (hB.symm habx)).symm⟩
            ⟨target_mem_ray B x.1 a, hB.ne₁₃ habx⟩ ⟨target_mem_ray B (f x).1 b', hb'fx⟩
            ⟨Or.inr (Or.inr (Or.inl hfx_opp)), (hB.ne₁₂ hfx_opp).symm⟩
            (hC.cong_comm hc_b) (hC.cong_comm hc_a)).2.1.mp (hB.symm habx))
  · obtain ⟨hx'_opp, hx'_c⟩ := lineTransport_spec_between_left hL hB hC hab ha'b' hcong hx_opp
    suffices hfx'_opp : B (f x).1 a' b' from
      (existsUnique_between_left_cong hL hB hC ha'b' (Ne.symm (hB.ne₁₂ hx_opp))).unique
        ⟨hfx'_opp, hc_a⟩ ⟨hx'_opp, hx'_c⟩
    rcases lineThrough_trichotomy hL hB ha'b' (f x).2 with hfxa' | hfx_ray | hfx_opp
    · exfalso; exact hB.ne₁₂ hx_opp ((hC.degen_iff (hfxa' ▸ hc_a)).mp rfl).symm
    · exfalso
      obtain ⟨z', ⟨hz'_ray, hz'_cong⟩, _⟩ := hC.existsUnique_ray hab (Ne.symm (hB.ne₁₂ hx_opp))
      have hbz_bx : cong b z' b x.1 := hC.trans (hC.symm
        (rayTransport_between_and_cong hL hB hC hab ha'b' ⟨target_mem_ray B a b, hab.symm⟩ hz'_ray
          ⟨target_mem_ray B a' b', ha'b'.symm⟩ hfx_ray
          (hC.symm hcong) (hC.trans hc_a (hC.symm hz'_cong))).2.2) hc_b
      have hzb_ne : z' ≠ b := fun hzb ↦
        hB.ne₁₃ hx_opp ((hC.degen_iff (hzb ▸ hbz_bx)).mp rfl).symm
      rcases hz'_ray.1 with rfl | rfl | hazb | habz
      · exact absurd rfl hz'_ray.2
      · exact absurd rfl hzb_ne
      · have hz'_in : z' ∈ ray B b x.1 \ {b} := by
          rw [← hB.ray_eq_of_mem hL (hB.ne₁₃ hx_opp).symm
            ⟨Or.inr (Or.inr (Or.inl (hB.symm hx_opp))), hab⟩]
          exact ⟨Or.inr (Or.inr (Or.inl (hB.symm hazb))), hzb_ne⟩
        have hz'_eq_x : z' = x.1 :=
          (hC.existsUnique_ray (hB.ne₁₃ hx_opp).symm (hB.ne₁₃ hx_opp).symm).unique
            ⟨hz'_in, hbz_bx⟩ ⟨⟨target_mem_ray B b x.1, hB.ne₁₃ hx_opp⟩, hC.refl b x.1⟩
        exact not_between_left_of_mem_openRay hB (hz'_eq_x ▸ hz'_ray) hx_opp
      · obtain ⟨u, ⟨hu_ray, hu_cong⟩, _⟩ :=
          hC.existsUnique_ray (hB.ne₁₂ hx_opp).symm (hB.ne₂₃ habz)
        have haux : B a u x.1 :=
          (rayTransport_between_and_cong hL hB hC (hB.ne₁₃ habz).symm (hB.ne₁₂ hx_opp).symm
            ⟨Or.inr (Or.inr (Or.inl (hB.symm habz))), hB.ne₂₃ habz⟩
            ⟨target_mem_ray B z' a, hB.ne₁₃ habz⟩ hu_ray
            ⟨target_mem_ray B a x.1, hB.ne₁₂ hx_opp⟩
            (hC.cong_comm_right hu_cong) (hC.cong_comm_right (hC.symm hz'_cong))).2.1.mp
            (hB.symm habz)
        obtain ⟨v, ⟨hv_ray, hv_cong⟩, _⟩ :=
          hC.existsUnique_ray (hB.ne₁₂ hx_opp) (hB.ne₂₃ habz)
        have hv_bet : B x.1 v a :=
          (rayTransport_between_and_cong hL hB hC (hB.ne₁₂ haux) (hB.ne₁₂ hx_opp)
            ⟨target_mem_ray B a u, (hB.ne₁₂ haux).symm⟩
            ⟨Or.inr (Or.inr (Or.inr haux)), (hB.ne₁₃ haux).symm⟩ hv_ray
            ⟨target_mem_ray B x.1 a, (hB.ne₁₂ hx_opp).symm⟩
            (hC.trans hv_cong (hC.symm hu_cong))
            (hC.cong_comm_left (hC.refl a x.1))).2.1.mp haux
        exact not_cong_of_between_right hB hC (hB.trans_outer_left hv_bet hx_opp)
          (hC.trans hv_cong (hC.cong_comm_right hbz_bx))
    · exact hfx_opp

lemma lineTransport_comp_symm {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hcong : cong a b a' b') (x : lineThrough L a b) :
    lineTransport hL hB hC ha'b' hab (hC.symm hcong)
      (lineTransport hL hB hC hab ha'b' hcong x) = x :=
  congrFun ((eq_lineTransport_of_cong hL hB hC hab hab (hC.refl a b) (by simp) (by simp)
    (fun u v ↦ hC.trans (lineTransport_cong hL hB hC ha'b' hab (hC.symm hcong) _ _)
      (lineTransport_cong hL hB hC hab ha'b' hcong u v))).trans
    (eq_lineTransport_of_cong hL hB hC hab hab (hC.refl a b) rfl rfl
      (fun u v ↦ hC.refl u.1 v.1)).symm) x

/-- Transporting `a b` (`a ≠ b`) to congruent `a' b'` (`a' ≠ b'`) induces a canonical
congruence-preserving bijection `lineThrough L a b ≃ lineThrough L a' b'`. -/
@[expose] noncomputable def lineTransportEquiv {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hcong : cong a b a' b') : lineThrough L a b ≃ lineThrough L a' b' where
  toFun := lineTransport hL hB hC hab ha'b' hcong
  invFun := lineTransport hL hB hC ha'b' hab (hC.symm hcong)
  left_inv := lineTransport_comp_symm hL hB hC hab ha'b' hcong
  right_inv := lineTransport_comp_symm hL hB hC ha'b' hab (hC.symm hcong)

/-- There exists a unique congruence-preserving bijection
`φ : lineThrough L a b ≃ lineThrough L a' b'` sending `a ↦ a'` and `b ↦ b'`. -/
theorem theorem1_line_transport {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hcong : cong a b a' b') :
    ∃! φ : lineThrough L a b ≃ lineThrough L a' b',
      φ ⟨a, mem_lineThrough_left L a b⟩ = ⟨a', mem_lineThrough_left L a' b'⟩ ∧
      φ ⟨b, mem_lineThrough_right L a b⟩ = ⟨b', mem_lineThrough_right L a' b'⟩ ∧
      ∀ x y : lineThrough L a b, cong (φ x).1 (φ y).1 x.1 y.1 :=
  ⟨lineTransportEquiv hL hB hC hab ha'b' hcong,
    ⟨lineTransport_left hL hB hC hab ha'b' hcong,
     lineTransport_right hL hB hC hab ha'b' hcong,
     lineTransport_cong hL hB hC hab ha'b' hcong⟩,
    fun _ ⟨hfa, hfb, hf_cong⟩ ↦ Equiv.ext fun x ↦
      congrFun (eq_lineTransport_of_cong hL hB hC hab ha'b' hcong hfa hfb hf_cong) x⟩

/-- Any congruence-preserving map between lines preserves strict betweenness. -/
private lemma cong_preserves_between {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {l₁ l₂ : Set P} (hl₂ : l₂ ∈ L)
    {φ : l₁ → l₂} (hφc : ∀ x y : l₁, cong (φ x).1 (φ y).1 x.1 y.1)
    {a b c : l₁} (habc : B a.1 b.1 c.1) : B (φ a).1 (φ b).1 (φ c).1 := by
  have hφ_inj : Function.Injective φ := fun u v huv ↦
    Subtype.ext ((hC.degen_iff (hφc u v)).mp (congrArg Subtype.val huv))
  have hnot_opp : ∀ {u v w : l₁}, B u.1 v.1 w.1 → ¬ B (φ v).1 (φ u).1 (φ w).1 :=
    fun {u v w} huvw h2 ↦ hB.not_between_right (hB.symm h2)
      ((rayTransport_between_and_cong hL hB hC (hB.ne₂₃ huvw).symm (hB.ne₁₃ h2).symm
        ⟨target_mem_ray B w.1 v.1, hB.ne₂₃ huvw⟩
        ⟨Or.inr (Or.inr (Or.inr (hB.symm huvw))), hB.ne₁₃ huvw⟩
        ⟨target_mem_ray B (φ w).1 (φ v).1, hB.ne₁₃ h2⟩
        ⟨Or.inr (Or.inr (Or.inl (hB.symm h2))), hB.ne₂₃ h2⟩
        (hC.cong_comm (hφc v w)) (hC.cong_comm (hφc u w))).2.1.mp (hB.symm huvw))
  rcases hB.trichotomy
      (Subtype.coe_ne_coe.mpr fun h ↦ hB.ne₁₂ habc (congrArg Subtype.val (hφ_inj h)))
      (Subtype.coe_ne_coe.mpr fun h ↦ hB.ne₂₃ habc (congrArg Subtype.val (hφ_inj h)))
      (Subtype.coe_ne_coe.mpr fun h ↦ hB.ne₁₃ habc (congrArg Subtype.val (hφ_inj h)))
      ⟨l₂, hl₂, (φ a).2, (φ b).2, (φ c).2⟩ with h1 | h2 | h3
  · exact h1
  · exact absurd h2 (hnot_opp habc)
  · exact absurd (hB.symm h3) (hnot_opp (hB.symm habc))

/-- `lineTransportEquiv` preserves strict betweenness along the line. -/
theorem lineTransportEquiv_between_iff {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hcong : cong a b a' b') (x y z : lineThrough L a b) :
    B x.1 y.1 z.1 ↔
      B (lineTransportEquiv hL hB hC hab ha'b' hcong x).1
        (lineTransportEquiv hL hB hC hab ha'b' hcong y).1
        (lineTransportEquiv hL hB hC hab ha'b' hcong z).1 := by
  set φ := lineTransportEquiv hL hB hC hab ha'b' hcong
  have hfwd : ∀ {p q r : lineThrough L a b}, B p.1 q.1 r.1 → B (φ p).1 (φ q).1 (φ r).1 :=
    cong_preserves_between hL hB hC (lineThrough_mem hL ha'b')
      (lineTransport_cong hL hB hC hab ha'b' hcong)
  refine ⟨hfwd, fun h' ↦ ?_⟩
  rcases hB.trichotomy
      (Subtype.coe_ne_coe.mpr fun h ↦ hB.ne₁₂ h' (congrArg (fun u ↦ (φ u).1) h))
      (Subtype.coe_ne_coe.mpr fun h ↦ hB.ne₂₃ h' (congrArg (fun u ↦ (φ u).1) h))
      (Subtype.coe_ne_coe.mpr fun h ↦ hB.ne₁₃ h' (congrArg (fun u ↦ (φ u).1) h))
      ⟨lineThrough L a b, lineThrough_mem hL hab, x.2, y.2, z.2⟩ with h1 | h2 | h3
  · exact h1
  · exact absurd (hfwd h2) (hB.not_between_left h')
  · exact absurd (hfwd h3) (hB.not_between_right h')

/-- `lineTransportEquiv` preserves membership in the positive ray `ray B a b`. -/
theorem lineTransportEquiv_mem_ray_iff {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {a b a' b' : P} (hab : a ≠ b) (ha'b' : a' ≠ b')
    (hcong : cong a b a' b') (x : lineThrough L a b) :
    x.1 ∈ ray B a b ↔ (lineTransportEquiv hL hB hC hab ha'b' hcong x).1 ∈ ray B a' b' := by
  have hbet := lineTransportEquiv_between_iff hL hB hC hab ha'b' hcong
    x ⟨a, mem_lineThrough_left L a b⟩ ⟨b, mem_lineThrough_right L a b⟩
  simp only [lineTransportEquiv, Equiv.coe_fn_mk, lineTransport_left, lineTransport_right] at hbet
  refine ⟨fun hx ↦ ?_, fun hx' ↦ ?_⟩
  · rcases lineThrough_trichotomy hL hB hab x.2 with hxa | hx_open | hx_opp
    · rw [(Subtype.ext hxa : x = ⟨a, mem_lineThrough_left L a b⟩)]
      simp only [lineTransportEquiv, Equiv.coe_fn_mk, lineTransport_left]
      exact origin_mem_ray B a' b'
    · exact (lineTransport_spec_openRay hL hB hC hab ha'b' hcong hx_open).1.1
    · exact absurd hx_opp (not_between_left_of_mem_openRay hB ⟨hx, hB.ne₁₂ hx_opp⟩)
  · rcases lineThrough_trichotomy hL hB hab x.2 with hxa | hx_open | hx_opp
    · rw [hxa]; exact origin_mem_ray B a b
    · exact hx_open.1
    · exfalso
      have hx'_opp : B (lineTransport hL hB hC hab ha'b' hcong x).1 a' b' := hbet.mp hx_opp
      exact not_between_left_of_mem_openRay hB ⟨hx', hB.ne₁₂ hx'_opp⟩ hx'_opp

end LineTransportTheorem

section OrderedLinesAndTranslations

variable {P : Type*}

/-- Canonical subtype equivalence induced by set equality, with definitional `Subtype.val`. -/
@[expose] def setEquivOfEq {s t : Set P} (h : s = t) : s ≃ t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma setEquivOfEq_val {s t : Set P} (h : s = t) (x : s) :
    (setEquivOfEq h x).1 = x.1 := rfl

/-- An **ordered line**: a line `l ∈ L` equipped with an origin `origin : l` and a distinct
unit/direction point `unitPt : l`. -/
structure OrderedLine (L : Set (Set P)) (B : P → P → P → Prop) where
  /-- The underlying line. -/
  l : Set P
  /-- Proof that `l` belongs to the incidence line family `L`. -/
  mem_lines : l ∈ L
  /-- Chosen origin `O ∈ l`. -/
  origin : l
  /-- Chosen point `U ∈ l` specifying the positive direction from `origin`. -/
  unitPt : l
  /-- The origin and unit point are distinct. -/
  origin_ne_unitPt : origin ≠ unitPt

namespace OrderedLine

lemma origin_val_ne_unitPt_val {L : Set (Set P)} {B : P → P → P → Prop}
    (ol : OrderedLine L B) : ol.origin.1 ≠ ol.unitPt.1 :=
  Subtype.coe_ne_coe.mpr ol.origin_ne_unitPt

lemma lineThrough_eq {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (ol : OrderedLine L B) :
    lineThrough L ol.origin.1 ol.unitPt.1 = ol.l :=
  (eq_lineThrough_of_mem hL ol.origin_val_ne_unitPt_val
    ol.mem_lines ol.origin.2 ol.unitPt.2).symm

/-- Canonical identification `ol.l ≃ lineThrough L ol.origin.1 ol.unitPt.1`. -/
@[expose] def equivLineThrough {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (ol : OrderedLine L B) :
    ol.l ≃ lineThrough L ol.origin.1 ol.unitPt.1 :=
  setEquivOfEq (ol.lineThrough_eq hL).symm

end OrderedLine

/-- Strict linear order `x < y` along an ordered line `ol` in the direction from `ol.origin`
through `ol.unitPt`. -/
@[expose] def lineLt {L : Set (Set P)} {B : P → P → P → Prop} (ol : OrderedLine L B)
    (x y : ol.l) : Prop :=
  (x = ol.origin ∧ y.1 ∈ ray B ol.origin.1 ol.unitPt.1 \ {ol.origin.1}) ∨
  (B x.1 ol.origin.1 ol.unitPt.1 ∧ y = ol.origin) ∨
  (B x.1 ol.origin.1 ol.unitPt.1 ∧ y.1 ∈ ray B ol.origin.1 ol.unitPt.1 \ {ol.origin.1}) ∨
  (x.1 ∈ ray B ol.origin.1 ol.unitPt.1 \ {ol.origin.1} ∧
    y.1 ∈ ray B ol.origin.1 ol.unitPt.1 \ {ol.origin.1} ∧ B ol.origin.1 x.1 y.1) ∨
  (B x.1 ol.origin.1 ol.unitPt.1 ∧ B y.1 ol.origin.1 ol.unitPt.1 ∧ B x.1 y.1 ol.origin.1)

/-- Non-strict linear order `x ≤ y` along an ordered line `ol`. -/
@[expose] def lineLe {L : Set (Set P)} {B : P → P → P → Prop} (ol : OrderedLine L B)
    (x y : ol.l) : Prop :=
  x = y ∨ lineLt ol x y

lemma lineLt_origin_unitPt {L : Set (Set P)} {B : P → P → P → Prop}
    (ol : OrderedLine L B) : lineLt ol ol.origin ol.unitPt :=
  Or.inl ⟨rfl, target_mem_ray B ol.origin.1 ol.unitPt.1, ol.origin_val_ne_unitPt_val.symm⟩

lemma lineLt_origin_lt_iff {L : Set (Set P)} {B : P → P → P → Prop}
    (hB : BetweennessAxioms L B) (ol : OrderedLine L B) (x : ol.l) :
    lineLt ol ol.origin x ↔ x.1 ∈ ray B ol.origin.1 ol.unitPt.1 \ {ol.origin.1} := by
  refine ⟨?_, fun hx ↦ Or.inl ⟨rfl, hx⟩⟩
  rintro (⟨_, hx⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨_, hx, _⟩ | ⟨hn, _, _⟩)
  all_goals first | exact hx | exact absurd rfl (hB.ne₁₂ hn)

lemma lineLt_lt_origin_iff {L : Set (Set P)} {B : P → P → P → Prop}
    (ol : OrderedLine L B) (x : ol.l) :
    lineLt ol x ol.origin ↔ B x.1 ol.origin.1 ol.unitPt.1 := by
  refine ⟨?_, fun hx ↦ Or.inr (Or.inl ⟨hx, rfl⟩)⟩
  rintro (⟨_, ho⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, ho, _⟩ | ⟨hx, _, _⟩)
  all_goals first | exact hx | exact absurd rfl ho.2

lemma lineLt_irrefl {L : Set (Set P)} {B : P → P → P → Prop}
    (hB : BetweennessAxioms L B) (ol : OrderedLine L B) (x : ol.l) : ¬ lineLt ol x x := by
  rintro (⟨rfl, hx⟩ | ⟨hx, rfl⟩ | ⟨hx1, hx2⟩ | ⟨_, _, hxx⟩ | ⟨_, _, hxx⟩)
  · exact hx.2 rfl
  · exact hB.ne₁₂ hx rfl
  · exact not_between_left_of_mem_openRay hB hx2 hx1
  · exact hB.ne₂₃ hxx rfl
  · exact hB.ne₁₂ hxx rfl

lemma lineLt_trichotomy {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) (ol : OrderedLine L B)
    (x y : ol.l) : lineLt ol x y ∨ x = y ∨ lineLt ol y x := by
  have hou := ol.origin_val_ne_unitPt_val
  rcases lineThrough_trichotomy hL hB hou (ol.equivLineThrough hL x).2 with
    hxo | hx_pos | hx_neg <;>
    rcases lineThrough_trichotomy hL hB hou (ol.equivLineThrough hL y).2 with
      hyo | hy_pos | hy_neg
  · exact Or.inr (Or.inl (Subtype.ext (hxo.trans hyo.symm)))
  · exact Or.inl (Or.inl ⟨Subtype.ext hxo, hy_pos⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hy_neg, Subtype.ext hxo⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨Subtype.ext hyo, hx_pos⟩))
  · by_cases hxy : x = y; · exact Or.inr (Or.inl hxy)
    rcases between_or_between_of_mem_openRay hL hB hou hx_pos hy_pos
      (Subtype.coe_ne_coe.mpr hxy : x.1 ≠ y.1) with h1 | h2
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx_pos, hy_pos, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hy_pos, hx_pos, h2⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hy_neg, hx_pos⟩))))
  · exact Or.inl (Or.inr (Or.inl ⟨hx_neg, Subtype.ext hyo⟩))
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hx_neg, hy_pos⟩)))
  · by_cases hxy : x = y; · exact Or.inr (Or.inl hxy)
    obtain ⟨c, hc⟩ := exists_between_left hB hou
    rcases between_or_between_of_mem_openRay hL hB (hB.ne₁₂ hc).symm
      ((between_left_iff_mem_opposite_openRay hL hB hc).mp hx_neg)
      ((between_left_iff_mem_opposite_openRay hL hB hc).mp hy_neg)
      (Subtype.coe_ne_coe.mpr hxy : x.1 ≠ y.1) with h1 | h2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hy_neg, hx_neg, hB.symm h1⟩)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx_neg, hy_neg, hB.symm h2⟩))))

lemma lineLt_trans {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) (ol : OrderedLine L B)
    {x y z : ol.l} (hxy : lineLt ol x y) (hyz : lineLt ol y z) : lineLt ol x z := by
  rcases lineThrough_trichotomy hL hB ol.origin_val_ne_unitPt_val (ol.equivLineThrough hL y).2 with
    hyo | hy_pos | hy_neg
  · have hy : y = ol.origin := Subtype.ext hyo; rw [hy] at hxy hyz
    exact Or.inr (Or.inr (Or.inl
      ⟨(lineLt_lt_origin_iff ol x).mp hxy, (lineLt_origin_lt_iff hB ol z).mp hyz⟩))
  · have ⟨hz_pos, hoyz⟩ : z.1 ∈ ray B ol.origin.1 ol.unitPt.1 \ {ol.origin.1} ∧
        B ol.origin.1 y.1 z.1 := by
      rcases hyz with ⟨rfl, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨_, hz, hb⟩ | ⟨hn, _, _⟩
      all_goals first | exact ⟨hz, hb⟩ | exact absurd rfl hy_pos.2
                      | exact absurd hn (not_between_left_of_mem_openRay hB hy_pos)
    rcases hxy with ⟨hxo, _⟩ | ⟨_, hyo⟩ | ⟨hx_neg, _⟩ | ⟨hx_pos, _, hoxy⟩ | ⟨_, hn, _⟩
    · exact Or.inl ⟨hxo, hz_pos⟩
    · exact absurd (congrArg Subtype.val hyo) hy_pos.2
    · exact Or.inr (Or.inr (Or.inl ⟨hx_neg, hz_pos⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx_pos, hz_pos, hB.trans_outer_left hoxy hoyz⟩)))
    · exact absurd hn (not_between_left_of_mem_openRay hB hy_pos)
  · have ⟨hx_neg, hxyo⟩ : B x.1 ol.origin.1 ol.unitPt.1 ∧ B x.1 y.1 ol.origin.1 := by
      rcases hxy with ⟨_, hp⟩ | ⟨_, rfl⟩ | ⟨_, hp⟩ | ⟨_, hp, _⟩ | ⟨hx, _, hb⟩
      all_goals first | exact ⟨hx, hb⟩ | exact absurd rfl (hB.ne₁₂ hy_neg)
                      | exact absurd hy_neg (not_between_left_of_mem_openRay hB hp)
    rcases hyz with ⟨hyo, _⟩ | ⟨_, hzo⟩ | ⟨_, hz_pos⟩ | ⟨hp, _, _⟩ | ⟨_, hz_neg, hyzo⟩
    · exact absurd (congrArg Subtype.val hyo) (hB.ne₁₂ hy_neg)
    · exact Or.inr (Or.inl ⟨hx_neg, hzo⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hx_neg, hz_pos⟩))
    · exact absurd hy_neg (not_between_left_of_mem_openRay hB hp)
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hx_neg, hz_neg, hB.symm (hB.trans_outer_left (hB.symm hyzo) (hB.symm hxyo))⟩)))

/-- Strict betweenness along an ordered line is equivalent to strict order monotonicity. -/
theorem lineLt_between_iff {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) (ol : OrderedLine L B)
    (x y z : ol.l) :
    B x.1 y.1 z.1 ↔ (lineLt ol x y ∧ lineLt ol y z) ∨ (lineLt ol z y ∧ lineLt ol y x) := by
  suffices hmono : ∀ {a b c : ol.l}, lineLt ol a b → lineLt ol b c → B a.1 b.1 c.1 by
    refine ⟨fun hxyz ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ hmono h1 h2)
      (fun ⟨h1, h2⟩ ↦ hB.symm (hmono h1 h2))⟩
    rcases lineLt_trichotomy hL hB ol x y with h1 | h | h1
    · rcases lineLt_trichotomy hL hB ol y z with h2 | h' | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact absurd (congrArg Subtype.val h') (hB.ne₂₃ hxyz)
      · exfalso; rcases lineLt_trichotomy hL hB ol x z with h3 | h'' | h3
        · exact hB.not_between_right hxyz (hmono h3 h2)
        · exact hB.ne₁₃ hxyz (congrArg Subtype.val h'')
        · exact hB.not_between_left hxyz (hB.symm (hmono h3 h1))
    · exact absurd (congrArg Subtype.val h) (hB.ne₁₂ hxyz)
    · rcases lineLt_trichotomy hL hB ol y z with h2 | h' | h2
      · exfalso; rcases lineLt_trichotomy hL hB ol x z with h3 | h'' | h3
        · exact hB.not_between_left hxyz (hmono h1 h3)
        · exact hB.ne₁₃ hxyz (congrArg Subtype.val h'')
        · exact hB.not_between_right hxyz (hB.symm (hmono h2 h3))
      · exact absurd (congrArg Subtype.val h') (hB.ne₂₃ hxyz)
      · exact Or.inr ⟨h2, h1⟩
  intro a b c hab hbc
  rcases lineThrough_trichotomy hL hB ol.origin_val_ne_unitPt_val (ol.equivLineThrough hL b).2 with
    hbo | hb_pos | hb_neg
  · have hb : b = ol.origin := Subtype.ext hbo; rw [hb] at hab hbc; rw [hb]
    exact hB.symm ((between_left_iff_mem_opposite_openRay hL hB
      (hB.symm ((lineLt_lt_origin_iff ol a).mp hab))).mpr
      ((lineLt_origin_lt_iff hB ol c).mp hbc))
  · have hobc : B ol.origin.1 b.1 c.1 := by
      rcases hbc with ⟨rfl, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨_, _, hb⟩ | ⟨hn, _, _⟩
      all_goals first | exact hb | exact absurd rfl hb_pos.2
                      | exact absurd hn (not_between_left_of_mem_openRay hB hb_pos)
    rcases hab with ⟨hao, _⟩ | ⟨_, hbo⟩ | ⟨ha_neg, _⟩ | ⟨_, _, hoab⟩ | ⟨_, hn, _⟩
    · rw [hao]; exact hobc
    · exact absurd (congrArg Subtype.val hbo) hb_pos.2
    · exact hB.trans_of_between_right
        (hB.symm ((between_left_iff_mem_opposite_openRay hL hB (hB.symm ha_neg)).mpr hb_pos)) hobc
    · exact hB.trans_inner_right hoab hobc
    · exact absurd hn (not_between_left_of_mem_openRay hB hb_pos)
  · have habo : B a.1 b.1 ol.origin.1 := by
      rcases hab with ⟨_, hp⟩ | ⟨_, rfl⟩ | ⟨_, hp⟩ | ⟨_, hp, _⟩ | ⟨_, _, hb⟩
      all_goals first | exact hb | exact absurd rfl (hB.ne₁₂ hb_neg)
                      | exact absurd hb_neg (not_between_left_of_mem_openRay hB hp)
    rcases hbc with ⟨hbo, _⟩ | ⟨_, hco⟩ | ⟨_, hc_pos⟩ | ⟨hp, _, _⟩ | ⟨_, _, hbco⟩
    · exact absurd (congrArg Subtype.val hbo) (hB.ne₁₂ hb_neg)
    · rw [hco]; exact habo
    · exact hB.trans_of_between_left habo
        (hB.symm ((between_left_iff_mem_opposite_openRay hL hB (hB.symm hb_neg)).mpr hc_pos))
    · exact absurd hb_neg (not_between_left_of_mem_openRay hB hp)
    · exact hB.symm (hB.trans_inner_right (hB.symm hbco) (hB.symm habo))

/-- Any map `φ : ol₁.l → ol₂.l` preserving segment congruence, sending `ol₁.origin ↦ ol₂.origin`,
and sending `ol₁.unitPt` to the positive side of `ol₂.origin` is strictly order-preserving. -/
lemma strictMono_of_cong_of_origin_lt {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) {ol₁ ol₂ : OrderedLine L B}
    {φ : ol₁.l → ol₂.l} (hφo : φ ol₁.origin = ol₂.origin)
    (hφu : lineLt ol₂ ol₂.origin (φ ol₁.unitPt))
    (hφc : ∀ x y : ol₁.l, cong (φ x).1 (φ y).1 x.1 y.1) {x y : ol₁.l}
    (hxy : lineLt ol₁ x y) : lineLt ol₂ (φ x) (φ y) := by
  have hφ_bet : ∀ {a b c : ol₁.l}, B a.1 b.1 c.1 → B (φ a).1 (φ b).1 (φ c).1 :=
    cong_preserves_between hL hB hC ol₂.mem_lines hφc
  have hpos_map : ∀ z : ol₁.l, lineLt ol₁ ol₁.origin z → lineLt ol₂ ol₂.origin (φ z) := by
    intro z hoz
    by_cases hzu : z = ol₁.unitPt; · exact hzu ▸ hφu
    rcases ((lineLt_origin_lt_iff hB ol₁ z).mp hoz).1 with h1 | h2 | h1 | h2
    · exact absurd h1 ((lineLt_origin_lt_iff hB ol₁ z).mp hoz).2
    · exact absurd (Subtype.ext h2) hzu
    · rcases (lineLt_between_iff hL hB ol₂ ol₂.origin (φ z) (φ ol₁.unitPt)).mp
          (hφo ▸ hφ_bet h1) with ⟨h1'', _⟩ | ⟨h1'', h2''⟩
      · exact h1''
      · exact absurd (lineLt_trans hL hB ol₂ hφu (lineLt_trans hL hB ol₂ h1'' h2''))
          (lineLt_irrefl hB ol₂ ol₂.origin)
    · rcases (lineLt_between_iff hL hB ol₂ ol₂.origin (φ ol₁.unitPt) (φ z)).mp
          (hφo ▸ hφ_bet h2) with ⟨_, h2''⟩ | ⟨_, h2''⟩
      · exact lineLt_trans hL hB ol₂ hφu h2''
      · exact absurd (lineLt_trans hL hB ol₂ hφu h2'') (lineLt_irrefl hB ol₂ ol₂.origin)
  have hneg_map : ∀ z : ol₁.l, lineLt ol₁ z ol₁.origin → lineLt ol₂ (φ z) ol₂.origin := by
    intro z hzo
    rcases (lineLt_between_iff hL hB ol₂ (φ z) ol₂.origin (φ ol₁.unitPt)).mp
        (hφo ▸ hφ_bet ((lineLt_between_iff hL hB ol₁ z ol₁.origin ol₁.unitPt).mpr
          (Or.inl ⟨hzo, lineLt_origin_unitPt ol₁⟩))) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact absurd (lineLt_trans hL hB ol₂ hφu h1) (lineLt_irrefl hB ol₂ ol₂.origin)
  rcases lineLt_trichotomy hL hB ol₁ ol₁.origin x with hox | hox | hxo <;>
    rcases lineLt_trichotomy hL hB ol₁ ol₁.origin y with hoy | hoy | hyo
  · rcases (lineLt_between_iff hL hB ol₂ ol₂.origin (φ x) (φ y)).mp
        (hφo ▸ hφ_bet ((lineLt_between_iff hL hB ol₁ ol₁.origin x y).mpr (Or.inl ⟨hox, hxy⟩)))
      with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2
    · exact absurd (lineLt_trans hL hB ol₂ (hpos_map x hox) h2) (lineLt_irrefl hB ol₂ ol₂.origin)
  · exact absurd (lineLt_trans hL hB ol₁ hox (hoy ▸ hxy)) (lineLt_irrefl hB ol₁ ol₁.origin)
  · exact absurd (lineLt_trans hL hB ol₁ hyo (lineLt_trans hL hB ol₁ hox hxy))
      (lineLt_irrefl hB ol₁ y)
  · rw [← hox, hφo]; exact hpos_map y (hox ▸ hxy)
  · exact absurd (hox.symm.trans hoy) fun h ↦ lineLt_irrefl hB ol₁ x (h ▸ hxy)
  · exact absurd (lineLt_trans hL hB ol₁ (hox ▸ hxy) hyo) (lineLt_irrefl hB ol₁ ol₁.origin)
  · exact lineLt_trans hL hB ol₂ (hneg_map x hxo) (hpos_map y hoy)
  · rw [← hoy, hφo]; exact hneg_map x (hoy ▸ hxy)
  · rcases (lineLt_between_iff hL hB ol₂ (φ x) (φ y) ol₂.origin).mp
        (hφo ▸ hφ_bet ((lineLt_between_iff hL hB ol₁ x y ol₁.origin).mpr (Or.inl ⟨hxy, hyo⟩)))
      with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact absurd (lineLt_trans hL hB ol₂ (hneg_map y hyo) h1) (lineLt_irrefl hB ol₂ (φ y))

/-- A **congruence-preserving translation** of an ordered line `ol`: an order-preserving,
congruence-preserving bijection `ol.l ≃ ol.l`. -/
structure LineTranslation {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (hM : HasMidpoints B cong)
    (ol : OrderedLine L B) where
  /-- Underlying permutation of `ol.l`. -/
  toEquiv : ol.l ≃ ol.l
  /-- Preservation of segment congruence. -/
  cong_toEquiv : ∀ x y : ol.l, cong (toEquiv x).1 (toEquiv y).1 x.1 y.1
  /-- Preservation of the strict line order. -/
  strictMono_toEquiv : ∀ {x y : ol.l}, lineLt ol x y → lineLt ol (toEquiv x) (toEquiv y)

namespace LineTranslation

variable {L : Set (Set P)} {B : P → P → P → Prop} {cong : P → P → P → P → Prop}
  {hL : IsIncidenceGeometry L} {hB : BetweennessAxioms L B}
  {hC : SegmentCongruenceAxioms L B cong} {hM : HasMidpoints B cong}
  {ol : OrderedLine L B}

instance instCoeFun : CoeFun (LineTranslation hL hB hC hM ol) (fun _ ↦ ol.l → ol.l) where
  coe τ := τ.toEquiv

@[ext] theorem ext {τ₁ τ₂ : LineTranslation hL hB hC hM ol}
    (h : ∀ x : ol.l, τ₁ x = τ₂ x) : τ₁ = τ₂ := by
  cases τ₁; cases τ₂; congr; exact Equiv.ext h

lemma cong_apply (τ : LineTranslation hL hB hC hM ol) (x y : ol.l) :
    cong (τ x).1 (τ y).1 x.1 y.1 := τ.cong_toEquiv x y

lemma strictMono (τ : LineTranslation hL hB hC hM ol) {x y : ol.l}
    (h : lineLt ol x y) : lineLt ol (τ x) (τ y) := τ.strictMono_toEquiv h

lemma strictMono_iff (τ : LineTranslation hL hB hC hM ol) {x y : ol.l} :
    lineLt ol (τ x) (τ y) ↔ lineLt ol x y := by
  refine ⟨fun h ↦ ?_, τ.strictMono⟩
  rcases lineLt_trichotomy hL hB ol x y with hlt | rfl | hgt
  · exact hlt
  · exact absurd h (lineLt_irrefl hB ol _)
  · exact absurd (lineLt_trans hL hB ol h (τ.strictMono hgt)) (lineLt_irrefl hB ol _)

/-- Two translations agreeing on `ol.origin` are identical. -/
theorem eq_of_apply_origin_eq {τ₁ τ₂ : LineTranslation hL hB hC hM ol}
    (h : τ₁ ol.origin = τ₂ ol.origin) : τ₁ = τ₂ := by
  set p := τ₁ ol.origin
  have hpu1 : lineLt ol p (τ₁ ol.unitPt) := by
    dsimp only [p]; exact τ₁.strictMono (lineLt_origin_unitPt ol)
  have hpu2 : lineLt ol p (τ₂ ol.unitPt) := h.symm ▸ τ₂.strictMono (lineLt_origin_unitPt ol)
  have hc1 : cong p.1 (τ₁ ol.unitPt).1 ol.origin.1 ol.unitPt.1 := τ₁.cong_apply ol.origin ol.unitPt
  have hc2 : cong p.1 (τ₂ ol.unitPt).1 ol.origin.1 ol.unitPt.1 :=
    h.symm ▸ τ₂.cong_apply ol.origin ol.unitPt
  have hu1_ne : p.1 ≠ (τ₁ ol.unitPt).1 := fun heq ↦ lineLt_irrefl hB ol p (Subtype.ext heq ▸ hpu1)
  have hu12 : τ₁ ol.unitPt = τ₂ ol.unitPt := by
    obtain ⟨w, hw⟩ := hB.exists_extend hu1_ne
    have h1_in : (τ₁ ol.unitPt).1 ∈ ray B p.1 w \ {p.1} :=
      ⟨Or.inr (Or.inr (Or.inl hw)), hu1_ne.symm⟩
    have h2_in : (τ₂ ol.unitPt).1 ∈ ray B p.1 w \ {p.1} := by
      rcases lineLt_trichotomy hL hB ol (τ₁ ol.unitPt) (τ₂ ol.unitPt) with hlt | heq | hgt
      · have hbet :=
          (lineLt_between_iff hL hB ol p (τ₁ ol.unitPt) (τ₂ ol.unitPt)).mpr (Or.inl ⟨hpu1, hlt⟩)
        rw [← hB.ray_eq_of_mem hL (hB.ne₁₃ hw) h1_in]
        exact ⟨Or.inr (Or.inr (Or.inr hbet)), (hB.ne₁₃ hbet).symm⟩
      · exact heq ▸ h1_in
      · have hbet :=
          (lineLt_between_iff hL hB ol p (τ₂ ol.unitPt) (τ₁ ol.unitPt)).mpr (Or.inl ⟨hpu2, hgt⟩)
        rw [← hB.ray_eq_of_mem hL (hB.ne₁₃ hw) h1_in]
        exact ⟨Or.inr (Or.inr (Or.inl hbet)), (hB.ne₁₂ hbet).symm⟩
    exact Subtype.ext ((hC.existsUnique_ray (hB.ne₁₃ hw) ol.origin_val_ne_unitPt_val).unique
      ⟨h1_in, hc1⟩ ⟨h2_in, hc2⟩)
  let e := ol.equivLineThrough hL
  let e_p : ol.l ≃ lineThrough L p.1 (τ₁ ol.unitPt).1 :=
    setEquivOfEq (eq_lineThrough_of_mem hL hu1_ne ol.mem_lines p.2 (τ₁ ol.unitPt).2)
  have hp2_val : (e_p (τ₂ (e.symm ⟨ol.origin.1, mem_lineThrough_left L _ _⟩))).1 = p.1 :=
    congrArg Subtype.val h.symm
  have hu12_val : (e_p (τ₂ (e.symm ⟨ol.unitPt.1, mem_lineThrough_right L _ _⟩))).1 =
      (τ₁ ol.unitPt).1 := congrArg Subtype.val hu12.symm
  have htr : (fun u ↦ e_p (τ₁ (e.symm u))) = (fun u ↦ e_p (τ₂ (e.symm u))) :=
    (eq_lineTransport_of_cong hL hB hC ol.origin_val_ne_unitPt_val hu1_ne (hC.symm hc1)
      (Subtype.ext rfl) (Subtype.ext rfl) (fun u v ↦ τ₁.cong_apply (e.symm u) (e.symm v))).trans
      (eq_lineTransport_of_cong hL hB hC ol.origin_val_ne_unitPt_val hu1_ne (hC.symm hc1)
        (Subtype.ext hp2_val) (Subtype.ext hu12_val)
        (fun u v ↦ τ₂.cong_apply (e.symm u) (e.symm v))).symm
  refine ext fun x ↦ ?_
  have hx := congrFun htr (e x); rw [e.symm_apply_apply] at hx; exact e_p.injective hx

end LineTranslation

/-- Construction of the unique translation on `ol` mapping `ol.origin` to `p : ol.l`. -/
noncomputable def translationOfPoint {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (hM : HasMidpoints B cong)
    (ol : OrderedLine L B) (p : ol.l) : LineTranslation hL hB hC hM ol := by
  classical
  by_cases hpo : p = ol.origin
  · exact ⟨Equiv.refl ol.l, fun x y ↦ hC.refl x.1 y.1, id⟩
  · have hop : ol.origin.1 ≠ p.1 := Subtype.coe_ne_coe.mpr (Ne.symm hpo)
    have hdir : ∃ q : ol.l, p.1 ≠ q.1 ∧ cong ol.origin.1 ol.unitPt.1 p.1 q.1 ∧ lineLt ol p q := by
      rcases lineLt_trichotomy hL hB ol ol.origin p with hpos | heq | hneg
      · obtain ⟨w, hw⟩ := hB.exists_extend hop
        obtain ⟨q, ⟨hq_ray, hq_cong⟩, _⟩ :=
          hC.existsUnique_ray (hB.ne₂₃ hw) ol.origin_val_ne_unitPt_val
        have hwl : w ∈ ol.l := by
          rw [eq_lineThrough_of_mem hL hop ol.mem_lines ol.origin.2 p.2]
          exact (areCollinear_iff_mem_lineThrough hL hop w).mp (hB.areCollinear hw)
        have hql : q ∈ ol.l := by
          rw [eq_lineThrough_of_mem hL (hB.ne₂₃ hw) ol.mem_lines p.2 hwl]
          exact hB.ray_subset_lineThrough hL p.1 w (hB.ne₂₃ hw) hq_ray.1
        have hopq : B ol.origin.1 p.1 q := between_of_between_mem_openRay hB hw hq_ray
        have hp_pos := (lineLt_origin_lt_iff hB ol p).mp hpos
        have hq_pos : q ∈ ray B ol.origin.1 ol.unitPt.1 \ {ol.origin.1} := by
          rw [← hB.ray_eq_of_mem hL ol.origin_val_ne_unitPt_val hp_pos]
          exact ⟨Or.inr (Or.inr (Or.inr hopq)), (hB.ne₁₃ hopq).symm⟩
        exact ⟨⟨q, hql⟩, Ne.symm hq_ray.2, hC.symm hq_cong,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨hp_pos, hq_pos, hopq⟩)))⟩
      · exact absurd heq.symm hpo
      · have hp_neg := (lineLt_lt_origin_iff ol p).mp hneg
        obtain ⟨q, ⟨hq_ray, hq_cong⟩, _⟩ :=
          hC.existsUnique_ray hop.symm ol.origin_val_ne_unitPt_val
        have hql : q ∈ ol.l := by
          rw [eq_lineThrough_of_mem hL hop.symm ol.mem_lines p.2 ol.origin.2]
          exact hB.ray_subset_lineThrough hL p.1 ol.origin.1 hop.symm hq_ray.1
        have hlt_pq : lineLt ol p ⟨q, hql⟩ := by
          rcases hq_ray.1 with rfl | rfl | hq_bet | hq_ext
          · exact absurd rfl hq_ray.2
          · exact Or.inr (Or.inl ⟨hp_neg, Subtype.ext rfl⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨hp_neg, hB.trans_inner_right hq_bet hp_neg, hq_bet⟩)))
          · have hu_ray : ol.unitPt.1 ∈ ray B ol.origin.1 q \ {ol.origin.1} :=
              (between_left_iff_mem_opposite_openRay hL hB (hB.symm hq_ext)).mp (hB.symm hp_neg)
            have hq_pos : q ∈ ray B ol.origin.1 ol.unitPt.1 \ {ol.origin.1} := by
              rw [hB.ray_eq_of_mem hL (hB.ne₂₃ hq_ext) hu_ray]
              exact ⟨target_mem_ray B ol.origin.1 q, (hB.ne₂₃ hq_ext).symm⟩
            exact Or.inr (Or.inr (Or.inl ⟨hp_neg, hq_pos⟩))
        exact ⟨⟨q, hql⟩, Ne.symm hq_ray.2, hC.symm hq_cong, hlt_pq⟩
    let q := hdir.choose
    obtain ⟨hpq, hcong_pq, hlt_pq⟩ := hdir.choose_spec
    let e := ol.equivLineThrough hL
    let φ := e.trans ((lineTransportEquiv hL hB hC ol.origin_val_ne_unitPt_val hpq hcong_pq).trans
      (setEquivOfEq (eq_lineThrough_of_mem hL hpq ol.mem_lines p.2 q.2).symm))
    have hφ_o : φ ol.origin = p := Subtype.ext <| by
      change (lineTransport hL hB hC _ _ _ ⟨ol.origin.1, mem_lineThrough_left L _ _⟩).1 = p.1
      rw [lineTransport_left]
    have hφ_u : φ ol.unitPt = q := Subtype.ext <| by
      change (lineTransport hL hB hC _ _ _ ⟨ol.unitPt.1, mem_lineThrough_right L _ _⟩).1 = q.1
      rw [lineTransport_right]
    have hφ_cong : ∀ x y : ol.l, cong (φ x).1 (φ y).1 x.1 y.1 := fun x y ↦
      lineTransport_cong hL hB hC ol.origin_val_ne_unitPt_val hpq hcong_pq (e x) (e y)
    let ol_p : OrderedLine L B := ⟨ol.l, ol.mem_lines, p, q, Subtype.coe_ne_coe.mp hpq⟩
    have hpos : ∀ {u : ol.l}, u.1 ∈ ray B p.1 q.1 \ {p.1} → lineLt ol p u := by
      intro u hu
      rcases hu.1 with h1 | h1 | h1 | h1
      · exact absurd h1 hu.2
      · exact (Subtype.ext h1 : u = q) ▸ hlt_pq
      · exact ((lineLt_between_iff hL hB ol p u q).mp h1).elim (fun h ↦ h.1)
          (fun h ↦ absurd (lineLt_trans hL hB ol (lineLt_trans hL hB ol hlt_pq h.1) h.2)
            (lineLt_irrefl hB ol p))
      · exact ((lineLt_between_iff hL hB ol p q u).mp h1).elim
          (fun h ↦ lineLt_trans hL hB ol hlt_pq h.2)
          (fun h ↦ absurd (lineLt_trans hL hB ol hlt_pq h.2) (lineLt_irrefl hB ol p))
    have hneg : ∀ {u : ol.l}, B u.1 p.1 q.1 → lineLt ol u p := fun {u} hu ↦
      ((lineLt_between_iff hL hB ol u p q).mp hu).elim (fun h ↦ h.1)
        (fun h ↦ absurd (lineLt_trans hL hB ol hlt_pq h.1) (lineLt_irrefl hB ol p))
    have hlt_same : ∀ {a b : ol.l}, lineLt ol_p a b → lineLt ol a b := by
      rintro a b (⟨rfl, hb⟩ | ⟨ha, rfl⟩ | ⟨ha, hb⟩ | ⟨ha, hb, hpab⟩ | ⟨ha, hb, habp⟩)
      · exact hpos hb
      · exact hneg ha
      · exact lineLt_trans hL hB ol (hneg ha) (hpos hb)
      · exact ((lineLt_between_iff hL hB ol p a b).mp hpab).elim (fun h ↦ h.2)
          (fun h ↦ absurd (lineLt_trans hL hB ol (hpos ha) h.2) (lineLt_irrefl hB ol p))
      · exact ((lineLt_between_iff hL hB ol a b p).mp habp).elim (fun h ↦ h.1)
          (fun h ↦ absurd (lineLt_trans hL hB ol (hneg hb) h.1) (lineLt_irrefl hB ol b))
    exact ⟨φ, hφ_cong, fun hxy ↦ hlt_same
      (strictMono_of_cong_of_origin_lt hL hB hC (ol₂ := ol_p) hφ_o
        (Eq.mp (congrArg (lineLt ol_p p) hφ_u.symm) (lineLt_origin_unitPt ol_p)) hφ_cong hxy)⟩

@[simp] lemma translationOfPoint_apply_origin {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (hM : HasMidpoints B cong)
    (ol : OrderedLine L B) (p : ol.l) :
    translationOfPoint hL hB hC hM ol p ol.origin = p := by
  classical
  simp only [translationOfPoint]; split_ifs with hpo
  · exact hpo.symm
  · apply Subtype.ext
    change (lineTransport hL hB hC _ _ _ ⟨ol.origin.1, mem_lineThrough_left L _ _⟩).1 = p.1
    rw [lineTransport_left]

/-- **Regularity of the translation group**: for every point `p : ol.l`, there exists a unique
congruence-preserving translation mapping `ol.origin` to `p`. -/
theorem existsUnique_lineTranslation_apply {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (hM : HasMidpoints B cong)
    (ol : OrderedLine L B) (p : ol.l) :
    ∃! τ : LineTranslation hL hB hC hM ol, τ ol.origin = p :=
  ⟨translationOfPoint hL hB hC hM ol p, translationOfPoint_apply_origin hL hB hC hM ol p,
   fun _ hτ ↦ LineTranslation.eq_of_apply_origin_eq
     (hτ.trans (translationOfPoint_apply_origin hL hB hC hM ol p).symm)⟩

/-- Canonical bijection `LineTranslation hL hB hC hM ol ≃ ol.l` sending `τ ↦ τ ol.origin`. -/
@[expose] noncomputable def lineTranslationEquivPoint {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (hM : HasMidpoints B cong)
    (ol : OrderedLine L B) : LineTranslation hL hB hC hM ol ≃ ol.l where
  toFun τ := τ ol.origin
  invFun := translationOfPoint hL hB hC hM ol
  left_inv τ := LineTranslation.eq_of_apply_origin_eq
    (translationOfPoint_apply_origin hL hB hC hM ol (τ ol.origin))
  right_inv := translationOfPoint_apply_origin hL hB hC hM ol

namespace LineTranslation

variable {L : Set (Set P)} {B : P → P → P → Prop} {cong : P → P → P → P → Prop}
  {hL : IsIncidenceGeometry L} {hB : BetweennessAxioms L B}
  {hC : SegmentCongruenceAxioms L B cong} {hM : HasMidpoints B cong}
  {ol : OrderedLine L B}

instance instZero : Zero (LineTranslation hL hB hC hM ol) where
  zero := ⟨Equiv.refl ol.l, fun x y ↦ hC.refl x.1 y.1, id⟩

instance instAdd : Add (LineTranslation hL hB hC hM ol) where
  add τ₁ τ₂ := ⟨τ₂.toEquiv.trans τ₁.toEquiv,
    fun x y ↦ hC.trans (τ₁.cong_apply (τ₂ x) (τ₂ y)) (τ₂.cong_apply x y),
    fun h ↦ τ₁.strictMono (τ₂.strictMono h)⟩

instance instNeg : Neg (LineTranslation hL hB hC hM ol) where
  neg τ := ⟨τ.toEquiv.symm,
    fun x y ↦ by
      simpa only [Equiv.apply_symm_apply] using
        hC.symm (τ.cong_apply (τ.toEquiv.symm x) (τ.toEquiv.symm y)),
    fun h ↦ by rw [← τ.strictMono_iff]; simpa only [Equiv.apply_symm_apply] using h⟩

@[simp, grind =] lemma zero_apply (x : ol.l) :
    (0 : LineTranslation hL hB hC hM ol) x = x := rfl

@[simp, grind =] lemma add_apply (τ₁ τ₂ : LineTranslation hL hB hC hM ol) (x : ol.l) :
    (τ₁ + τ₂) x = τ₁ (τ₂ x) := rfl

@[simp, grind =] lemma neg_apply (τ : LineTranslation hL hB hC hM ol) (x : ol.l) :
    (-τ) x = τ.toEquiv.symm x := rfl

/-- Commutativity of positive translations via midpoint reflection (`HasMidpoints`). -/
private lemma add_comm_of_pos {τ₁ τ₂ : LineTranslation hL hB hC hM ol}
    (h1 : lineLt ol ol.origin (τ₁ ol.origin)) (h2 : lineLt ol ol.origin (τ₂ ol.origin)) :
    τ₁ + τ₂ = τ₂ + τ₁ := by
  by_cases h12 : τ₁ = τ₂; · rw [h12]
  apply eq_of_apply_origin_eq; simp only [add_apply]
  set a := τ₁ ol.origin; set b := τ₂ ol.origin; set c := τ₁ b
  have hoc_lt : lineLt ol ol.origin c :=
    lineLt_trans hL hB ol h1 (by simpa [a, c] using τ₁.strictMono h2)
  have hoac : B ol.origin.1 a.1 c.1 := (lineLt_between_iff hL hB ol ol.origin a c).mpr
    (Or.inl ⟨h1, by simpa [a, c] using τ₁.strictMono h2⟩)
  obtain ⟨m, homc, hcong_mc⟩ := hM (hB.ne₁₃ hoac)
  have hml : m ∈ ol.l := by
    rw [eq_lineThrough_of_mem hL (hB.ne₁₃ hoac) ol.mem_lines ol.origin.2 c.2]
    exact hB.seg_subset_lineThrough hL ol.origin.1 c.1 (hB.ne₁₃ hoac) (Or.inr (Or.inr homc))
  let em_o := setEquivOfEq
    (eq_lineThrough_of_mem hL (hB.ne₁₂ homc).symm ol.mem_lines hml ol.origin.2)
  let em_c := setEquivOfEq (eq_lineThrough_of_mem hL (hB.ne₂₃ homc) ol.mem_lines hml c.2).symm
  let ρ := em_o.trans ((lineTransportEquiv hL hB hC
    (hB.ne₁₂ homc).symm (hB.ne₂₃ homc) (hC.cong_comm_left hcong_mc)).trans em_c)
  have hρ_o : ρ ol.origin = c := Subtype.ext <| by
    change (lineTransport hL hB hC _ _ _ ⟨ol.origin.1, _⟩).1 = c.1; rw [lineTransport_right]
  have hρ_c : ρ c = ol.origin := Subtype.ext <|
    (existsUnique_between_left_cong hL hB hC (hB.ne₂₃ homc)
      (Ne.symm (hB.ne₁₂ (hB.symm homc)))).unique
      (lineTransport_spec_between_left hL hB hC (hB.ne₁₂ homc).symm (hB.ne₂₃ homc)
        (hC.cong_comm_left hcong_mc) (hB.symm homc))
      ⟨homc, hC.cong_comm_left hcong_mc⟩
  have hρ_bet : B c.1 (ρ a).1 ol.origin.1 := by
    have h := (lineTransportEquiv_between_iff hL hB hC (hB.ne₁₂ homc).symm (hB.ne₂₃ homc)
      (hC.cong_comm_left hcong_mc) (em_o ol.origin) (em_o a) (em_o c)).mp hoac
    change B (ρ ol.origin).1 (ρ a).1 (ρ c).1 at h; rwa [hρ_o, hρ_c] at h
  have hρ_cong_o : cong ol.origin.1 (ρ a).1 ol.origin.1 b.1 := by
    have h := lineTransport_cong hL hB hC (hB.ne₁₂ homc).symm (hB.ne₂₃ homc)
      (hC.cong_comm_left hcong_mc) (em_o c) (em_o a)
    change cong (ρ c).1 (ρ a).1 c.1 a.1 at h; rw [hρ_c] at h
    exact hC.trans h (hC.cong_comm_right (τ₁.cong_apply b ol.origin))
  have hρ_cong_c : cong (ρ a).1 c.1 ol.origin.1 a.1 := by
    have h := lineTransport_cong hL hB hC (hB.ne₁₂ homc).symm (hB.ne₂₃ homc)
      (hC.cong_comm_left hcong_mc) (em_o a) (em_o ol.origin)
    change cong (ρ a).1 (ρ ol.origin).1 a.1 ol.origin.1 at h; rw [hρ_o] at h
    exact hC.cong_comm_right h
  have hc_pos := (lineLt_origin_lt_iff hB ol c).mp hoc_lt
  have hb_pos := (lineLt_origin_lt_iff hB ol b).mp h2
  have hρa_eq_b : ρ a = b := Subtype.ext
    ((hC.existsUnique_ray ol.origin_val_ne_unitPt_val (Ne.symm hb_pos.2)).unique
      ⟨by rw [← hB.ray_eq_of_mem hL ol.origin_val_ne_unitPt_val hc_pos]
          exact ⟨Or.inr (Or.inr (Or.inl (hB.symm hρ_bet))), hB.ne₂₃ hρ_bet⟩, hρ_cong_o⟩
      ⟨hb_pos, hC.refl ol.origin.1 b.1⟩)
  have hlt_b_τ2a : lineLt ol b (τ₂ a) := by simpa [b] using τ₂.strictMono h1
  exact Subtype.ext ((hC.existsUnique_ray ol.origin_val_ne_unitPt_val (hB.ne₁₃ hoac)).unique
    ⟨hc_pos, hC.refl ol.origin.1 c.1⟩
    ⟨(lineLt_origin_lt_iff hB ol (τ₂ a)).mp (lineLt_trans hL hB ol h2 hlt_b_τ2a),
     hC.symm (hC.add_between (hρa_eq_b ▸ hB.symm hρ_bet)
       ((lineLt_between_iff hL hB ol ol.origin b (τ₂ a)).mpr (Or.inl ⟨h2, hlt_b_τ2a⟩))
       (hC.refl ol.origin.1 b.1)
       (hC.trans (hρa_eq_b ▸ hρ_cong_c) (hC.symm (τ₂.cong_apply ol.origin a))))⟩)

instance instAddCommGroup : AddCommGroup (LineTranslation hL hB hC hM ol) where
  add_assoc _ _ _ := ext fun _ ↦ rfl
  zero_add _ := ext fun _ ↦ rfl
  add_zero _ := ext fun _ ↦ rfl
  neg_add_cancel τ := ext fun x ↦ τ.toEquiv.symm_apply_apply x
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm τ₁ τ₂ := by
    have hneg_pos (τ : LineTranslation hL hB hC hM ol)
        (h : lineLt ol (τ ol.origin) ol.origin) : lineLt ol ol.origin ((-τ) ol.origin) := by
      rw [← τ.strictMono_iff]; simpa only [neg_apply, Equiv.apply_symm_apply] using h
    rcases lineLt_trichotomy hL hB ol ol.origin (τ₁ ol.origin) with h1 | h1 | h1 <;>
      rcases lineLt_trichotomy hL hB ol ol.origin (τ₂ ol.origin) with h2 | h2 | h2
    · exact add_comm_of_pos h1 h2
    · have h0 : τ₂ = 0 := eq_of_apply_origin_eq h2.symm; subst h0; exact ext fun _ ↦ rfl
    · refine LineTranslation.ext fun x ↦ ?_
      have hx := congrArg (fun τ ↦ τ (τ₂ x)) (add_comm_of_pos h1 (hneg_pos τ₂ h2))
      simp only [add_apply, neg_apply, Equiv.symm_apply_apply] at hx
      exact ((congrArg τ₂ hx).trans (τ₂.toEquiv.apply_symm_apply (τ₁ (τ₂ x)))).symm
    · have h0 : τ₁ = 0 := eq_of_apply_origin_eq h1.symm; subst h0; exact ext fun _ ↦ rfl
    · have h0 : τ₁ = 0 := eq_of_apply_origin_eq h1.symm; subst h0; exact ext fun _ ↦ rfl
    · have h0 : τ₁ = 0 := eq_of_apply_origin_eq h1.symm; subst h0; exact ext fun _ ↦ rfl
    · refine LineTranslation.ext fun x ↦ ?_
      have hx := congrArg (fun τ ↦ τ (τ₁ x)) (add_comm_of_pos h2 (hneg_pos τ₁ h1))
      simp only [add_apply, neg_apply, Equiv.symm_apply_apply] at hx
      exact (congrArg τ₁ hx).trans (τ₁.toEquiv.apply_symm_apply (τ₂ (τ₁ x)))
    · have h0 : τ₂ = 0 := eq_of_apply_origin_eq h2.symm; subst h0; exact ext fun _ ↦ rfl
    · refine LineTranslation.ext fun x ↦ ?_
      have hx := congrArg (fun τ ↦ τ (τ₁ (τ₂ x)))
        (add_comm_of_pos (hneg_pos τ₂ h2) (hneg_pos τ₁ h1))
      simp only [add_apply, neg_apply, Equiv.symm_apply_apply] at hx
      have hinv : τ₁ (τ₂ x) = τ₂ (τ₁ (τ₁.toEquiv.symm (τ₂.toEquiv.symm (τ₁ (τ₂ x))))) := by
        simp only [Equiv.apply_symm_apply]
      exact hinv.trans (congrArg (fun z ↦ τ₂ (τ₁ z)) hx.symm)

instance instLE : LE (LineTranslation hL hB hC hM ol) where
  le τ₁ τ₂ := lineLe ol (τ₁ ol.origin) (τ₂ ol.origin)

instance instLT : LT (LineTranslation hL hB hC hM ol) where
  lt τ₁ τ₂ := lineLt ol (τ₁ ol.origin) (τ₂ ol.origin)

lemma le_iff {τ₁ τ₂ : LineTranslation hL hB hC hM ol} :
    τ₁ ≤ τ₂ ↔ lineLe ol (τ₁ ol.origin) (τ₂ ol.origin) := Iff.rfl

lemma lt_iff {τ₁ τ₂ : LineTranslation hL hB hC hM ol} :
    τ₁ < τ₂ ↔ lineLt ol (τ₁ ol.origin) (τ₂ ol.origin) := Iff.rfl

noncomputable instance instLinearOrder : LinearOrder (LineTranslation hL hB hC hM ol) where
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h12 h23 := h12.elim
    (fun h ↦ by dsimp [LE.le, lineLe] at h23 ⊢; rwa [h])
    fun h1 ↦ h23.elim
      (fun h ↦ by dsimp [LE.le, lineLe]; rw [← h]; exact Or.inr h1)
      fun h2 ↦ Or.inr (lineLt_trans hL hB ol h1 h2)
  le_antisymm _ _ h12 h21 := h12.elim eq_of_apply_origin_eq fun h1 ↦
    h21.elim (fun h ↦ eq_of_apply_origin_eq h.symm)
      fun h2 ↦ absurd (lineLt_trans hL hB ol h1 h2) (lineLt_irrefl hB ol _)
  le_total τ₁ τ₂ := by
    rcases lineLt_trichotomy hL hB ol (τ₁ ol.origin) (τ₂ ol.origin) with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
  lt_iff_le_not_ge τ₁ τ₂ := ⟨fun hlt ↦ ⟨Or.inr hlt, fun hle ↦ hle.elim
    (fun heq ↦ lineLt_irrefl hB ol _ (eq_of_apply_origin_eq heq ▸ hlt))
    (fun hgt ↦ lineLt_irrefl hB ol _ (lineLt_trans hL hB ol hlt hgt))⟩,
    fun ⟨hle, hnot⟩ ↦ hle.resolve_left fun heq ↦ hnot (Or.inl heq.symm)⟩
  toDecidableLE := Classical.decRel _

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (LineTranslation hL hB hC hM ol) where
  add_le_add_left τ₁ τ₂ hle τ₃ := by
    rw [add_comm τ₁ τ₃, add_comm τ₂ τ₃, le_iff, add_apply, add_apply]
    exact hle.elim (fun heq ↦ Or.inl (congrArg τ₃ heq)) fun hlt ↦ Or.inr (τ₃.strictMono hlt)

/-- Strict monotonicity of the canonical bijection `τ ↦ τ ol.origin`. -/
lemma lineTranslationEquivPoint_lt_iff {τ₁ τ₂ : LineTranslation hL hB hC hM ol} :
    τ₁ < τ₂ ↔ lineLt ol (lineTranslationEquivPoint hL hB hC hM ol τ₁)
      (lineTranslationEquivPoint hL hB hC hM ol τ₂) := Iff.rfl

end LineTranslation

/-- Canonical order- and congruence-preserving bijection `ol₁.l ≃ ol₂.l` between two ordered
lines sending `ol₁.origin ↦ ol₂.origin`. -/
@[expose] noncomputable def orderedLineEquiv {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (ol₁ ol₂ : OrderedLine L B) : ol₁.l ≃ ol₂.l :=
  let ex := hC.existsUnique_ray ol₂.origin_val_ne_unitPt_val ol₁.origin_val_ne_unitPt_val
  (ol₁.equivLineThrough hL).trans ((lineTransportEquiv hL hB hC ol₁.origin_val_ne_unitPt_val
    (Ne.symm ex.choose_spec.1.1.2) (hC.symm ex.choose_spec.1.2)).trans
    (setEquivOfEq ((eq_lineThrough_of_mem hL (Ne.symm ex.choose_spec.1.1.2)
      (lineThrough_mem hL ol₂.origin_val_ne_unitPt_val)
      (mem_lineThrough_left L ol₂.origin.1 ol₂.unitPt.1)
      (hB.ray_subset_lineThrough hL ol₂.origin.1 ol₂.unitPt.1
        ol₂.origin_val_ne_unitPt_val ex.choose_spec.1.1.1)).symm.trans (ol₂.lineThrough_eq hL))))

@[simp] lemma orderedLineEquiv_origin {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (ol₁ ol₂ : OrderedLine L B) :
    orderedLineEquiv hL hB hC ol₁ ol₂ ol₁.origin = ol₂.origin := Subtype.ext <| by
  change (lineTransport hL hB hC _ _ _ ⟨ol₁.origin.1, mem_lineThrough_left L _ _⟩).1 = ol₂.origin.1
  rw [lineTransport_left]

lemma orderedLineEquiv_cong {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (ol₁ ol₂ : OrderedLine L B) (x y : ol₁.l) :
    cong (orderedLineEquiv hL hB hC ol₁ ol₂ x).1
      (orderedLineEquiv hL hB hC ol₁ ol₂ y).1 x.1 y.1 :=
  let ex := hC.existsUnique_ray ol₂.origin_val_ne_unitPt_val ol₁.origin_val_ne_unitPt_val
  lineTransport_cong hL hB hC ol₁.origin_val_ne_unitPt_val
    (Ne.symm ex.choose_spec.1.1.2) (hC.symm ex.choose_spec.1.2)
    (ol₁.equivLineThrough hL x) (ol₁.equivLineThrough hL y)

lemma orderedLineEquiv_strictMono {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (ol₁ ol₂ : OrderedLine L B) {x y : ol₁.l}
    (hxy : lineLt ol₁ x y) :
    lineLt ol₂ (orderedLineEquiv hL hB hC ol₁ ol₂ x) (orderedLineEquiv hL hB hC ol₁ ol₂ y) := by
  let ex := hC.existsUnique_ray ol₂.origin_val_ne_unitPt_val ol₁.origin_val_ne_unitPt_val
  have hval : (orderedLineEquiv hL hB hC ol₁ ol₂ ol₁.unitPt).1 = ex.choose := by
    change (lineTransport hL hB hC _ _ _ ⟨ol₁.unitPt.1, mem_lineThrough_right L _ _⟩).1 = _
    rw [lineTransport_right]
  exact strictMono_of_cong_of_origin_lt hL hB hC (orderedLineEquiv_origin hL hB hC ol₁ ol₂)
    (Or.inl ⟨rfl, hval ▸ ex.choose_spec.1.1⟩) (orderedLineEquiv_cong hL hB hC ol₁ ol₂) hxy

lemma orderedLineEquiv_symm {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (ol₁ ol₂ : OrderedLine L B) :
    (orderedLineEquiv hL hB hC ol₁ ol₂).symm = orderedLineEquiv hL hB hC ol₂ ol₁ := by
  refine Equiv.ext fun x ↦ (orderedLineEquiv hL hB hC ol₁ ol₂).injective ?_
  rw [Equiv.apply_symm_apply]
  set ψ12 := orderedLineEquiv hL hB hC ol₁ ol₂
  set ψ21 := orderedLineEquiv hL hB hC ol₂ ol₁
  set f := ψ12 ∘ ψ21
  have hfo : f ol₂.origin = ol₂.origin := by simp [f, ψ21, ψ12]
  have hfc : ∀ u v : ol₂.l, cong (f u).1 (f v).1 u.1 v.1 := fun u v ↦
    hC.trans (orderedLineEquiv_cong hL hB hC ol₁ ol₂ (ψ21 u) (ψ21 v))
      (orderedLineEquiv_cong hL hB hC ol₂ ol₁ u v)
  have hfu_eq : f ol₂.unitPt = ol₂.unitPt := Subtype.ext <|
    (hC.existsUnique_ray ol₂.origin_val_ne_unitPt_val ol₂.origin_val_ne_unitPt_val).unique
      ⟨(lineLt_origin_lt_iff hB ol₂ (f ol₂.unitPt)).mp (hfo ▸ orderedLineEquiv_strictMono hL hB hC
        ol₁ ol₂ (orderedLineEquiv_strictMono hL hB hC ol₂ ol₁ (lineLt_origin_unitPt ol₂))),
       by have h := hfc ol₂.origin ol₂.unitPt; rwa [hfo] at h⟩
      ⟨⟨target_mem_ray B ol₂.origin.1 ol₂.unitPt.1, ol₂.origin_val_ne_unitPt_val.symm⟩,
       hC.refl _ _⟩
  let e := ol₂.equivLineThrough hL
  have hfo_val : (e (f (e.symm ⟨ol₂.origin.1, mem_lineThrough_left L _ _⟩))).1 = ol₂.origin.1 :=
    congrArg Subtype.val hfo
  have hfu_val : (e (f (e.symm ⟨ol₂.unitPt.1, mem_lineThrough_right L _ _⟩))).1 = ol₂.unitPt.1 :=
    congrArg Subtype.val hfu_eq
  have hid : (fun u ↦ e (f (e.symm u))) = id :=
    (eq_lineTransport_of_cong hL hB hC
      ol₂.origin_val_ne_unitPt_val ol₂.origin_val_ne_unitPt_val (hC.refl _ _)
      (Subtype.ext hfo_val) (Subtype.ext hfu_val)
      (fun u v ↦ hfc (e.symm u) (e.symm v))).trans
      (eq_lineTransport_of_cong hL hB hC
        ol₂.origin_val_ne_unitPt_val ol₂.origin_val_ne_unitPt_val (hC.refl _ _)
        rfl rfl (fun u v ↦ hC.refl u.1 v.1)).symm
  have hx := congrFun hid (e x); rw [e.symm_apply_apply] at hx; exact (e.injective hx).symm

/-- Conjugating a translation along `orderedLineEquiv`. -/
@[expose] noncomputable def conjLineTranslation {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (hM : HasMidpoints B cong)
    (ol₁ ol₂ : OrderedLine L B) (τ : LineTranslation hL hB hC hM ol₁) :
    LineTranslation hL hB hC hM ol₂ :=
  let ψ := orderedLineEquiv hL hB hC ol₁ ol₂
  { toEquiv := ψ.symm.trans (τ.toEquiv.trans ψ)
    cong_toEquiv := fun x y ↦ by
      simp only [Equiv.trans_apply]
      have h1 := orderedLineEquiv_cong hL hB hC ol₁ ol₂ (ψ.symm x) (ψ.symm y)
      rw [ψ.apply_symm_apply, ψ.apply_symm_apply] at h1
      exact hC.trans (orderedLineEquiv_cong hL hB hC ol₁ ol₂ (τ (ψ.symm x)) (τ (ψ.symm y)))
        (hC.trans (τ.cong_apply (ψ.symm x) (ψ.symm y)) (hC.symm h1))
    strictMono_toEquiv := fun {x y} hxy ↦ by
      simp only [Equiv.trans_apply]
      exact orderedLineEquiv_strictMono hL hB hC ol₁ ol₂ (τ.strictMono
        (orderedLineEquiv_symm hL hB hC ol₁ ol₂ ▸
          orderedLineEquiv_strictMono hL hB hC ol₂ ol₁ hxy)) }

/-- Canonical isomorphism of translation groups `LineTranslation ... ol₁ ≃+ LineTranslation ... ol₂`
induced by `orderedLineEquiv`. -/
@[expose] noncomputable def lineTranslationAddEquiv {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (hM : HasMidpoints B cong)
    (ol₁ ol₂ : OrderedLine L B) :
    LineTranslation hL hB hC hM ol₁ ≃+ LineTranslation hL hB hC hM ol₂ where
  toFun := conjLineTranslation hL hB hC hM ol₁ ol₂
  invFun := conjLineTranslation hL hB hC hM ol₂ ol₁
  left_inv _ := LineTranslation.ext fun _ ↦ by
    dsimp only [conjLineTranslation, Equiv.trans_apply]
    rw [orderedLineEquiv_symm hL hB hC ol₁ ol₂, orderedLineEquiv_symm hL hB hC ol₂ ol₁]
    simp only [← orderedLineEquiv_symm hL hB hC ol₁ ol₂, Equiv.symm_apply_apply]
  right_inv _ := LineTranslation.ext fun _ ↦ by
    dsimp only [conjLineTranslation, Equiv.trans_apply]
    rw [orderedLineEquiv_symm hL hB hC ol₂ ol₁, orderedLineEquiv_symm hL hB hC ol₁ ol₂]
    simp only [← orderedLineEquiv_symm hL hB hC ol₂ ol₁, Equiv.symm_apply_apply]
  map_add' _ _ := LineTranslation.ext fun _ ↦ by simp [conjLineTranslation]

/-- The canonical isomorphism `lineTranslationAddEquiv` preserves strict order (`<`). -/
theorem lineTranslationAddEquiv_strictMono {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (hM : HasMidpoints B cong)
    (ol₁ ol₂ : OrderedLine L B) :
    StrictMono (lineTranslationAddEquiv hL hB hC hM ol₁ ol₂) := by
  intro τ₁ τ₂ h12; rw [LineTranslation.lt_iff] at h12 ⊢
  dsimp only [lineTranslationAddEquiv, conjLineTranslation, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    Equiv.trans_apply]
  rw [orderedLineEquiv_symm, orderedLineEquiv_origin hL hB hC ol₂ ol₁]
  exact orderedLineEquiv_strictMono hL hB hC ol₁ ol₂ h12

/-- **Positive `T`-valued segment magnitude**: relative to a fixed reference ordered line `ol₀`,
every non-degenerate segment `a b` (`a ≠ b`) determines a unique strictly positive translation
`segMag ... ol₀ hab > 0` whose distance from `ol₀.origin` is congruent to `a b`. -/
noncomputable def segMag {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (hM : HasMidpoints B cong)
    (ol₀ : OrderedLine L B) {a b : P} (hab : a ≠ b) :
    LineTranslation hL hB hC hM ol₀ :=
  let ex := hC.existsUnique_ray ol₀.origin_val_ne_unitPt_val hab
  translationOfPoint hL hB hC hM ol₀ ⟨ex.choose,
    Eq.mp (congrArg (ex.choose ∈ ·) (ol₀.lineThrough_eq hL))
      (hB.ray_subset_lineThrough hL ol₀.origin.1 ol₀.unitPt.1
        ol₀.origin_val_ne_unitPt_val ex.choose_spec.1.1.1)⟩

/-- `segMag` is strictly positive in the ordered translation group `T`. -/
theorem segMag_pos {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (hM : HasMidpoints B cong)
    (ol₀ : OrderedLine L B) {a b : P} (hab : a ≠ b) :
    0 < segMag hL hB hC hM ol₀ hab := by
  rw [LineTranslation.lt_iff, LineTranslation.zero_apply]; dsimp only [segMag]
  rw [translationOfPoint_apply_origin]
  exact Or.inl ⟨rfl, (hC.existsUnique_ray ol₀.origin_val_ne_unitPt_val hab).choose_spec.1.1⟩

/-- The segment from `ol₀.origin` to `(segMag ... hab) ol₀.origin` is congruent to `a b`. -/
theorem cong_origin_segMag {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (hM : HasMidpoints B cong)
    (ol₀ : OrderedLine L B) {a b : P} (hab : a ≠ b) :
    cong ol₀.origin.1 ((segMag hL hB hC hM ol₀ hab) ol₀.origin).1 a b := by
  dsimp only [segMag]; rw [translationOfPoint_apply_origin]
  exact (hC.existsUnique_ray ol₀.origin_val_ne_unitPt_val hab).choose_spec.1.2

/-- Uniqueness characterization of `segMag`: `segMag ... hab` is the unique positive translation
`τ > 0` satisfying `cong ol₀.origin.1 (τ ol₀.origin).1 a b`. -/
theorem existsUnique_segMag {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (hM : HasMidpoints B cong)
    (ol₀ : OrderedLine L B) {a b : P} (hab : a ≠ b) :
    ∃! τ : LineTranslation hL hB hC hM ol₀, 0 < τ ∧ cong ol₀.origin.1 (τ ol₀.origin).1 a b :=
  ⟨segMag hL hB hC hM ol₀ hab,
   ⟨segMag_pos hL hB hC hM ol₀ hab, cong_origin_segMag hL hB hC hM ol₀ hab⟩, fun τ ⟨hp, hc⟩ ↦
    LineTranslation.eq_of_apply_origin_eq <| by
      dsimp only [segMag]; rw [translationOfPoint_apply_origin]
      exact Subtype.ext ((hC.existsUnique_ray ol₀.origin_val_ne_unitPt_val hab).unique
        ⟨(lineLt_origin_lt_iff hB ol₀ (τ ol₀.origin)).mp hp, hc⟩
        (hC.existsUnique_ray ol₀.origin_val_ne_unitPt_val hab).choose_spec.1)⟩

/-- `segMag` is invariant under reversing the endpoints of the segment. -/
theorem segMag_comm {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (hM : HasMidpoints B cong)
    (ol₀ : OrderedLine L B) {a b : P} (hab : a ≠ b) :
    segMag hL hB hC hM ol₀ hab = segMag hL hB hC hM ol₀ hab.symm :=
  (existsUnique_segMag hL hB hC hM ol₀ hab.symm).unique
    ⟨segMag_pos hL hB hC hM ol₀ hab,
     hC.trans (cong_origin_segMag hL hB hC hM ol₀ hab) (hC.swap_left a b)⟩
    ⟨segMag_pos hL hB hC hM ol₀ hab.symm, cong_origin_segMag hL hB hC hM ol₀ hab.symm⟩

/-- Two non-degenerate segments have equal `T`-magnitudes if and only if they are congruent. -/
theorem segMag_eq_iff {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (hM : HasMidpoints B cong)
    (ol₀ : OrderedLine L B) {a b c d : P} (hab : a ≠ b) (hcd : c ≠ d) :
    segMag hL hB hC hM ol₀ hab = segMag hL hB hC hM ol₀ hcd ↔ cong a b c d :=
  ⟨fun heq ↦ hC.trans (hC.symm (heq ▸ cong_origin_segMag hL hB hC hM ol₀ hab))
      (cong_origin_segMag hL hB hC hM ol₀ hcd),
   fun hcong ↦ (existsUnique_segMag hL hB hC hM ol₀ hcd).unique
      ⟨segMag_pos hL hB hC hM ol₀ hab, hC.trans (cong_origin_segMag hL hB hC hM ol₀ hab) hcong⟩
      ⟨segMag_pos hL hB hC hM ol₀ hcd, cong_origin_segMag hL hB hC hM ol₀ hcd⟩⟩

/-- Additivity of `segMag` along strict betweenness. -/
theorem segMag_add_of_between {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (hM : HasMidpoints B cong)
    (ol₀ : OrderedLine L B) {a b c : P} (habc : B a b c) :
    segMag hL hB hC hM ol₀ (hB.ne₁₂ habc) + segMag hL hB hC hM ol₀ (hB.ne₂₃ habc) =
      segMag hL hB hC hM ol₀ (hB.ne₁₃ habc) :=
  let τ₁ := segMag hL hB hC hM ol₀ (hB.ne₁₂ habc)
  let τ₂ := segMag hL hB hC hM ol₀ (hB.ne₂₃ habc)
  (existsUnique_segMag hL hB hC hM ol₀ (hB.ne₁₃ habc)).unique
    ⟨add_pos (segMag_pos hL hB hC hM ol₀ (hB.ne₁₂ habc))
        (segMag_pos hL hB hC hM ol₀ (hB.ne₂₃ habc)),
     hC.add_between
      ((lineLt_between_iff hL hB ol₀ ol₀.origin (τ₁ ol₀.origin) ((τ₁ + τ₂) ol₀.origin)).mpr
        (Or.inl ⟨segMag_pos hL hB hC hM ol₀ (hB.ne₁₂ habc),
          lt_add_of_pos_right τ₁ (segMag_pos hL hB hC hM ol₀ (hB.ne₂₃ habc))⟩))
      habc (cong_origin_segMag hL hB hC hM ol₀ (hB.ne₁₂ habc))
      (hC.trans (τ₁.cong_apply ol₀.origin (τ₂ ol₀.origin))
        (cong_origin_segMag hL hB hC hM ol₀ (hB.ne₂₃ habc)))⟩
    ⟨segMag_pos hL hB hC hM ol₀ (hB.ne₁₃ habc),
     cong_origin_segMag hL hB hC hM ol₀ (hB.ne₁₃ habc)⟩

/-- Along an ordered line `ol`, the positive segment magnitude between `p < q` equals the
difference of their canonical translation coordinates. -/
theorem translation_add_segMag_eq_of_lineLt {L : Set (Set P)} {B : P → P → P → Prop}
    {cong : P → P → P → P → Prop} (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B)
    (hC : SegmentCongruenceAxioms L B cong) (hM : HasMidpoints B cong)
    (ol : OrderedLine L B) {p q : ol.l} (hpq : lineLt ol p q) :
    (lineTranslationEquivPoint hL hB hC hM ol).symm p +
      segMag hL hB hC hM ol (fun h ↦ lineLt_irrefl hB ol p ((Subtype.ext h : p = q) ▸ hpq)) =
      (lineTranslationEquivPoint hL hB hC hM ol).symm q := by
  have hpq_ne : p.1 ≠ q.1 := fun h ↦ lineLt_irrefl hB ol p ((Subtype.ext h : p = q) ▸ hpq)
  set τp := (lineTranslationEquivPoint hL hB hC hM ol).symm p
  have hτp_o : τp ol.origin = p := translationOfPoint_apply_origin hL hB hC hM ol p
  apply LineTranslation.eq_of_apply_origin_eq
  rw [show (lineTranslationEquivPoint hL hB hC hM ol).symm q ol.origin = q from
    translationOfPoint_apply_origin hL hB hC hM ol q]
  have hlt_p_pδ : lineLt ol p ((τp + segMag hL hB hC hM ol hpq_ne) ol.origin) := by
    have h := lt_add_of_pos_right τp (segMag_pos hL hB hC hM ol hpq_ne)
    rwa [LineTranslation.lt_iff, hτp_o] at h
  have hcong_pδ : cong p.1 ((τp + segMag hL hB hC hM ol hpq_ne) ol.origin).1 p.1 q.1 := by
    rw [LineTranslation.add_apply]; nth_rw 1 [← hτp_o]
    exact hC.trans (τp.cong_apply ol.origin _) (cong_origin_segMag hL hB hC hM ol hpq_ne)
  rcases lineLt_trichotomy hL hB ol ((τp + segMag hL hB hC hM ol hpq_ne) ol.origin) q with
    hlt | heq | hgt
  · exact absurd hcong_pδ (not_cong_of_between_right hB hC
      ((lineLt_between_iff hL hB ol p _ q).mpr (Or.inl ⟨hlt_p_pδ, hlt⟩)))
  · exact heq
  · exact absurd hcong_pδ (not_cong_of_between_left hB hC
      ((lineLt_between_iff hL hB ol p q _).mpr (Or.inl ⟨hpq, hgt⟩)))

end OrderedLinesAndTranslations

end Papers.arxiv_2501_17406
