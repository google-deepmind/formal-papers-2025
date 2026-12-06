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

public import PaperLib.Geometry.Incidence.NeutralGeometry.Defs
public import PaperLib.Geometry.Euclidean.HilbertBetweenness.SegmentRayOrdering

/-!
# Axiomatic Foundations for Euclid's Plane Geometry

This module formalizes the synthetic plane geometry foundations developed in Sections 2--6 of
Peter M. Johnson, *An analysis of Euclid's geometrical foundations* (`arXiv:2501.17406`):
incidence lines, strict betweenness, segments, overlapping segments, rays, plane separation
(half-planes and Pasch's cross-line property), line separation by transversals, segment congruence,
circles, midpoints, Axiom T (triangle transport to either side of a line), paired right angles,
right angles, Axiom R1 (equality of right angles), Axiom R2 (at most one right angle in a
triangle), and the perpendicular-dropping assumption used in later sections.

The general synthetic strict betweenness, segment, ray ordering, and plane separation foundations
are imported from `PaperLib.Geometry.Euclidean.HilbertBetweenness.SegmentRayOrdering` and
re-exposed inside `namespace Papers.arxiv_2501_17406` via transparent aliases.

## Main declarations

- `BetweennessAxioms`, `openSeg`, `seg`, `SegmentsOverlap`, `ray`, `OppositeRays`.
- `IsHalfPlanePair`, `HasPlaneSeparation`, `SameSide`, `OppositeSide`.
- `SegmentCongruenceAxioms`, `circle`, `IsMidpoint`, `HasMidpoints`, `HasTriangleTransport`,
  `ArePairedRightAngles`, `IsRightAngle`, `HasRightAngleCong`, `HasAtMostOneRightAngle`,
  `HasDropPerpendicular`, `EuclidFoundation`.

## Source correspondence

- `Eucl.tex` (`arXiv:2501.17406`, Sections 2--6):
  - Section 2 (`Lines and their points`): `BetweennessAxioms`, `openSeg`, `seg`,
    `SegmentsOverlap`, `ray`, `OppositeRays`, `IsHalfPlanePair`, `HasPlaneSeparation`,
    `SameSide`, `OppositeSide`, `SameSide.refl`, `SameSide.symm`, `SameSide.trans`,
    `oppositeSide_iff_not_sameSide`, `oppositeSide_line_iff_between`.
  - Section 3 (`Magnitude, congruence and superposition`): `HasTriangleTransport` (Axiom T).
  - Section 4 (`Equality and comparison of segments`): `SegmentCongruenceAxioms`, `circle`,
    `IsMidpoint`, `HasMidpoints`.
  - Section 6 (`Right angles`): `ArePairedRightAngles`, `IsRightAngle`, `HasRightAngleCong`
    (Axiom R1), `HasAtMostOneRightAngle` (Axiom R2), `EuclidFoundation`.
  - Section 7 (`Rigidity and angle measure`): `HasDropPerpendicular`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_17406

open BirkhoffGeometry PaperLib

section BetweennessAndSegments

variable {P : Type*}

/-- Axioms for strict betweenness `B a b c` relative to an incidence line family `L`, reused from
`HilbertBetweenness.BetweennessAxioms`. -/
abbrev BetweennessAxioms (L : Set (Set P)) (B : P → P → P → Prop) : Prop :=
  HilbertBetweenness.BetweennessAxioms L B

/-- The open segment `(a, b)` of points strictly between `a` and `b`, reused from
`HilbertBetweenness.openSeg`. -/
abbrev openSeg (B : P → P → P → Prop) (a b : P) : Set P :=
  HilbertBetweenness.openSeg B a b

lemma openSeg_def (B : P → P → P → Prop) (a b : P) : openSeg B a b = {x : P | B a x b} :=
  HilbertBetweenness.openSeg_def B a b

/-- Characterization of membership in `openSeg`. -/
lemma mem_openSeg_iff {B : P → P → P → Prop} {a b x : P} :
    x ∈ openSeg B a b ↔ B a x b := HilbertBetweenness.mem_openSeg_iff

/-- The closed segment `[a, b]` consisting of `a`, `b`, and all points strictly between them,
reused from `HilbertBetweenness.seg`. -/
abbrev seg (B : P → P → P → Prop) (a b : P) : Set P :=
  HilbertBetweenness.seg B a b

lemma seg_def (B : P → P → P → Prop) (a b : P) :
    seg B a b = {x : P | x = a ∨ x = b ∨ B a x b} := HilbertBetweenness.seg_def B a b

/-- Characterization of membership in `seg`. -/
lemma mem_seg_iff {B : P → P → P → Prop} {a b x : P} :
    x ∈ seg B a b ↔ x = a ∨ x = b ∨ B a x b := HilbertBetweenness.mem_seg_iff

lemma left_mem_seg (B : P → P → P → Prop) (a b : P) : a ∈ seg B a b :=
  HilbertBetweenness.left_mem_seg B a b

lemma right_mem_seg (B : P → P → P → Prop) (a b : P) : b ∈ seg B a b :=
  HilbertBetweenness.right_mem_seg B a b

lemma openSeg_subset_seg (B : P → P → P → Prop) (a b : P) : openSeg B a b ⊆ seg B a b :=
  HilbertBetweenness.openSeg_subset_seg B a b

/-- Two segments `a b` and `c d` *overlap* if they have more than one point in common, reused from
`HilbertBetweenness.SegmentsOverlap`. -/
abbrev SegmentsOverlap (B : P → P → P → Prop) (a b c d : P) : Prop :=
  HilbertBetweenness.SegmentsOverlap B a b c d

lemma segmentsOverlap_def (B : P → P → P → Prop) (a b c d : P) :
    SegmentsOverlap B a b c d =
      (∃ x y : P, x ≠ y ∧ x ∈ seg B a b ∧ y ∈ seg B a b ∧ x ∈ seg B c d ∧ y ∈ seg B c d) :=
  HilbertBetweenness.segmentsOverlap_def B a b c d

/-- The ray (half-line) based at `o` passing through `a`, reused from `HilbertBetweenness.ray`. -/
abbrev ray (B : P → P → P → Prop) (o a : P) : Set P :=
  HilbertBetweenness.ray B o a

lemma ray_def (B : P → P → P → Prop) (o a : P) :
    ray B o a = {x : P | x = o ∨ x = a ∨ B o x a ∨ B o a x} := HilbertBetweenness.ray_def B o a

/-- Characterization of membership in `ray`. -/
lemma mem_ray_iff {B : P → P → P → Prop} {o a x : P} :
    x ∈ ray B o a ↔ x = o ∨ x = a ∨ B o x a ∨ B o a x := HilbertBetweenness.mem_ray_iff

lemma origin_mem_ray (B : P → P → P → Prop) (o a : P) : o ∈ ray B o a :=
  HilbertBetweenness.origin_mem_ray B o a

lemma target_mem_ray (B : P → P → P → Prop) (o a : P) : a ∈ ray B o a :=
  HilbertBetweenness.target_mem_ray B o a

/-- Two rays based at `o` through `a` and `b` are *opposite rays* when `o` lies strictly between
`a` and `b`, reused from `HilbertBetweenness.OppositeRays`. -/
abbrev OppositeRays (B : P → P → P → Prop) (o a b : P) : Prop :=
  HilbertBetweenness.OppositeRays B o a b

lemma oppositeRays_def (B : P → P → P → Prop) (o a b : P) : OppositeRays B o a b = B a o b :=
  HilbertBetweenness.oppositeRays_def B o a b

lemma oppositeRays_iff {B : P → P → P → Prop} {o a b : P} :
    OppositeRays B o a b ↔ B a o b := HilbertBetweenness.oppositeRays_iff

namespace BetweennessAxioms

lemma ne₁₂ {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B) {a b c : P}
    (h : B a b c) : a ≠ b :=
  HilbertBetweenness.BetweennessAxioms.ne₁₂ hB h

lemma ne₂₃ {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B) {a b c : P}
    (h : B a b c) : b ≠ c :=
  HilbertBetweenness.BetweennessAxioms.ne₂₃ hB h

lemma ne₁₃ {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B) {a b c : P}
    (h : B a b c) : a ≠ c :=
  HilbertBetweenness.BetweennessAxioms.ne₁₃ hB h

lemma areCollinear {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    {a b c : P} (h : B a b c) : AreCollinear L a b c :=
  HilbertBetweenness.BetweennessAxioms.areCollinear hB h

lemma comm {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B) {a b c : P} :
    B a b c ↔ B c b a :=
  HilbertBetweenness.BetweennessAxioms.comm hB

lemma not_between_right {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    {a b c : P} (h : B a b c) : ¬ B a c b :=
  HilbertBetweenness.BetweennessAxioms.not_between_right hB h

lemma trans_outer_left {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    {a b c d : P} (habc : B a b c) (hacd : B a c d) : B a b d :=
  HilbertBetweenness.BetweennessAxioms.trans_outer_left hB habc hacd

lemma trans_of_between_right {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    {a b c d : P} (habc : B a b c) (hbcd : B b c d) : B a c d :=
  HilbertBetweenness.BetweennessAxioms.trans_of_between_right hB habc hbcd

lemma between_or_between_of_between_same {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {a b c d : P}
    (habd : B a b d) (hacd : B a c d) (hbc : b ≠ c) : B a b c ∨ B a c b :=
  HilbertBetweenness.BetweennessAxioms.between_or_between_of_between_same hL hB habd hacd hbc

lemma seg_comm {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B) (a b : P) :
    seg B a b = seg B b a :=
  HilbertBetweenness.BetweennessAxioms.seg_comm hB a b

lemma openSeg_comm {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    (a b : P) : openSeg B a b = openSeg B b a :=
  HilbertBetweenness.BetweennessAxioms.openSeg_comm hB a b

lemma seg_subset_lineThrough {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) (a b : P) (hab : a ≠ b) :
    seg B a b ⊆ lineThrough L a b :=
  HilbertBetweenness.BetweennessAxioms.seg_subset_lineThrough hL hB a b hab

lemma ray_subset_lineThrough {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) (o a : P) (hoa : o ≠ a) :
    ray B o a ⊆ lineThrough L o a :=
  HilbertBetweenness.BetweennessAxioms.ray_subset_lineThrough hL hB o a hoa

lemma segmentsOverlap_same_line {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {a b c d : P}
    (hab : a ≠ b) (hcd : c ≠ d) (hov : SegmentsOverlap B a b c d) :
    lineThrough L a b = lineThrough L c d :=
  HilbertBetweenness.BetweennessAxioms.segmentsOverlap_same_line hL hB hab hcd hov

lemma ray_eq_of_mem {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {o a b : P}
    (hoa : o ≠ a) (hb : b ∈ ray B o a \ {o}) : ray B o b = ray B o a :=
  HilbertBetweenness.BetweennessAxioms.ray_eq_of_mem hL hB hoa hb

lemma ray_inter_opposite_eq_singleton {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {o a b : P}
    (hopp : B a o b) : ray B o a ∩ ray B o b = {o} :=
  HilbertBetweenness.BetweennessAxioms.ray_inter_opposite_eq_singleton hL hB hopp

lemma ray_union_opposite_eq_lineThrough {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {o a b : P}
    (hopp : B a o b) : ray B o a ∪ ray B o b = lineThrough L o a :=
  HilbertBetweenness.BetweennessAxioms.ray_union_opposite_eq_lineThrough hL hB hopp

end BetweennessAxioms

end BetweennessAndSegments

section PlaneSeparation

variable {P : Type*}

/-- A pair `(H₁, H₂)` of subsets of `P` is a *half-plane pair* for `l`, reused from
`HilbertBetweenness.IsHalfPlanePair`. -/
abbrev IsHalfPlanePair (L : Set (Set P)) (B : P → P → P → Prop)
    (l H₁ H₂ : Set P) : Prop :=
  HilbertBetweenness.IsHalfPlanePair L B l H₁ H₂

/-- The Plane Separation Axiom (`Eucl.tex` Section 2), reused from
`HilbertBetweenness.HasPlaneSeparation`. -/
abbrev HasPlaneSeparation (L : Set (Set P)) (B : P → P → P → Prop) : Prop :=
  HilbertBetweenness.HasPlaneSeparation L B

/-- Two points `x, y ∉ l` lie on the *same side* of `l`, reused from
`HilbertBetweenness.SameSide`. -/
abbrev SameSide (L : Set (Set P)) (B : P → P → P → Prop) (l : Set P) (x y : P) : Prop :=
  HilbertBetweenness.SameSide L B l x y

lemma sameSide_def (L : Set (Set P)) (B : P → P → P → Prop) (l : Set P) (x y : P) :
    SameSide L B l x y = (l ∈ L ∧ x ∉ l ∧ y ∉ l ∧ ¬ ∃ z ∈ l, B x z y) :=
  HilbertBetweenness.sameSide_def L B l x y

/-- Two points `x, y ∉ l` lie on *opposite sides* of `l`, reused from
`HilbertBetweenness.OppositeSide`. -/
abbrev OppositeSide (L : Set (Set P)) (B : P → P → P → Prop) (l : Set P) (x y : P) : Prop :=
  HilbertBetweenness.OppositeSide L B l x y

lemma oppositeSide_def (L : Set (Set P)) (B : P → P → P → Prop) (l : Set P) (x y : P) :
    OppositeSide L B l x y = (l ∈ L ∧ x ∉ l ∧ y ∉ l ∧ ∃ z ∈ l, B x z y) :=
  PaperLib.HilbertBetweenness.oppositeSide_def L B l x y

lemma IsHalfPlanePair.symm {L : Set (Set P)} {B : P → P → P → Prop}
    (hB : BetweennessAxioms L B) {l H₁ H₂ : Set P} (hp : IsHalfPlanePair L B l H₁ H₂) :
    IsHalfPlanePair L B l H₂ H₁ :=
  PaperLib.HilbertBetweenness.IsHalfPlanePair.symm hB hp

lemma IsHalfPlanePair.sameSide_iff {L : Set (Set P)} {B : P → P → P → Prop}
    (hB : BetweennessAxioms L B) {l H₁ H₂ : Set P} (hp : IsHalfPlanePair L B l H₁ H₂)
    {x y : P} (hx : x ∉ l) (hy : y ∉ l) :
    SameSide L B l x y ↔ (x ∈ H₁ ∧ y ∈ H₁) ∨ (x ∈ H₂ ∧ y ∈ H₂) :=
  PaperLib.HilbertBetweenness.IsHalfPlanePair.sameSide_iff hB hp hx hy

lemma SameSide.refl {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    {l : Set P} (hl : l ∈ L) {x : P} (hx : x ∉ l) : SameSide L B l x x :=
  PaperLib.HilbertBetweenness.SameSide.refl hB hl hx

lemma SameSide.symm {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    {l : Set P} {x y : P} (h : SameSide L B l x y) : SameSide L B l y x :=
  PaperLib.HilbertBetweenness.SameSide.symm hB h

lemma SameSide.trans {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    (hPS : HasPlaneSeparation L B) {l : Set P} {x y z : P}
    (hxy : SameSide L B l x y) (hyz : SameSide L B l y z) : SameSide L B l x z :=
  PaperLib.HilbertBetweenness.SameSide.trans hB hPS hxy hyz

lemma oppositeSide_iff_not_sameSide {L : Set (Set P)} {B : P → P → P → Prop}
    {l : Set P} {x y : P} (hl : l ∈ L) (hx : x ∉ l) (hy : y ∉ l) :
    OppositeSide L B l x y ↔ ¬ SameSide L B l x y :=
  PaperLib.HilbertBetweenness.oppositeSide_iff_not_sameSide hl hx hy

lemma OppositeSide.symm {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    {l : Set P} {x y : P} (h : OppositeSide L B l x y) : OppositeSide L B l y x :=
  PaperLib.HilbertBetweenness.OppositeSide.symm hB h

lemma OppositeSide.trans_oppositeSide {L : Set (Set P)} {B : P → P → P → Prop}
    (hB : BetweennessAxioms L B) (hPS : HasPlaneSeparation L B) {l : Set P} {x y z : P}
    (hxy : OppositeSide L B l x y) (hyz : OppositeSide L B l y z) : SameSide L B l x z :=
  PaperLib.HilbertBetweenness.OppositeSide.trans_oppositeSide hB hPS hxy hyz

lemma SameSide.trans_oppositeSide {L : Set (Set P)} {B : P → P → P → Prop}
    (hB : BetweennessAxioms L B) (hPS : HasPlaneSeparation L B) {l : Set P} {x y z : P}
    (hxy : SameSide L B l x y) (hyz : OppositeSide L B l y z) : OppositeSide L B l x z :=
  PaperLib.HilbertBetweenness.SameSide.trans_oppositeSide hB hPS hxy hyz

lemma SameSide.of_mem_openRay {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {l : Set P} (hl : l ∈ L)
    {o a b : P} (ho : o ∈ l) (ha : a ∉ l) (hb : b ∈ ray B o a \ {o}) :
    SameSide L B l a b :=
  PaperLib.HilbertBetweenness.SameSide.of_mem_openRay hL hB hl ho ha hb

/-- **Transversal line separation** (`Eucl.tex` lines 171--174): if `l` and `m` are distinct lines
intersecting at `o`, then two points `a, b ∈ l \ {o}` lie on opposite sides of `m` if and only if
`o` lies strictly between `a` and `b`. -/
theorem oppositeSide_line_iff_between {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {l m : Set P}
    (hl : l ∈ L) (hm : m ∈ L) (hlm : l ≠ m) {o a b : P}
    (hol : o ∈ l) (hom : o ∈ m) (hal : a ∈ l) (hao : a ≠ o) (hbl : b ∈ l) (hbo : b ≠ o) :
    OppositeSide L B m a b ↔ B a o b :=
  PaperLib.HilbertBetweenness.oppositeSide_line_iff_between
    hL hB hl hm hlm hol hom hal hao hbl hbo

end PlaneSeparation

section CongruenceAndRightAngles

variable {P : Type*}

/-- Axioms for segment congruence `cong a b c d` ("segment `ab` is congruent to segment `cd`")
on `(L, B)`: equivalence relation, undirected endpoint symmetry, non-degeneracy preservation,
unique ray segment transport, and segment addition/subtraction along betweenness. -/
structure SegmentCongruenceAxioms (L : Set (Set P)) (B : P → P → P → Prop)
    (cong : P → P → P → P → Prop) : Prop where
  /-- Every segment is congruent to itself. -/
  refl : ∀ a b : P, cong a b a b
  /-- Segment congruence is symmetric. -/
  symm : ∀ {a b c d : P}, cong a b c d → cong c d a b
  /-- Segment congruence is transitive. -/
  trans : ∀ {a b c d e f : P}, cong a b c d → cong c d e f → cong a b e f
  /-- Reversing the endpoints of a segment yields a congruent segment. -/
  swap_left : ∀ a b : P, cong a b b a
  /-- Congruence preserves non-degeneracy of point pairs. -/
  degen_iff : ∀ {a b c d : P}, cong a b c d → (a = b ↔ c = d)
  /-- All zero-length segments are congruent to one another. -/
  zero_cong : ∀ a b : P, cong a a b b
  /-- On any ray `ray B o a` (`o ≠ a`), there is a unique point `x ≠ o` such that `ox ≅ pq`
  for any `p ≠ q`. -/
  existsUnique_ray : ∀ {o a p q : P}, o ≠ a → p ≠ q →
    ∃! x : P, x ∈ ray B o a \ {o} ∧ cong o x p q
  /-- Segment addition along strict betweenness (Common Notion 2). -/
  add_between : ∀ {a b c a' b' c' : P}, B a b c → B a' b' c' →
    cong a b a' b' → cong b c b' c' → cong a c a' c'
  /-- Segment subtraction along strict betweenness (Common Notion 3). -/
  sub_between : ∀ {a b c a' b' c' : P}, B a b c → B a' b' c' →
    cong a c a' c' → cong a b a' b' → cong b c b' c'

/-- The circle with center `o` passing through `r`: `{x | cong o x o r}`. -/
@[expose] def circle (cong : P → P → P → P → Prop) (o r : P) : Set P := {x : P | cong o x o r}

lemma circle_def (cong : P → P → P → P → Prop) (o r : P) :
    circle cong o r = {x : P | cong o x o r} := rfl

@[simp, grind =] lemma mem_circle_iff {cong : P → P → P → P → Prop} {o r x : P} :
    x ∈ circle cong o r ↔ cong o x o r := Iff.rfl

/-- Point `m` is the *midpoint* of segment `a b` if `m` lies strictly between `a` and `b` and
`am ≅ mb`. -/
@[expose] def IsMidpoint (B : P → P → P → Prop) (cong : P → P → P → P → Prop) (m a b : P) : Prop :=
  B a m b ∧ cong a m m b

lemma isMidpoint_def (B : P → P → P → Prop) (cong : P → P → P → P → Prop) (m a b : P) :
    IsMidpoint B cong m a b = (B a m b ∧ cong a m m b) := rfl

@[simp, grind =] lemma isMidpoint_iff {B : P → P → P → Prop} {cong : P → P → P → P → Prop}
    {m a b : P} : IsMidpoint B cong m a b ↔ B a m b ∧ cong a m m b := Iff.rfl

/-- Existence of midpoints for all non-degenerate segments (`Eucl.tex` Section 4). -/
@[expose] def HasMidpoints (B : P → P → P → Prop) (cong : P → P → P → P → Prop) : Prop :=
  ∀ {a b : P}, a ≠ b → ∃ m : P, IsMidpoint B cong m a b

/-- **Axiom T** (`Eucl.tex` Section 3): if `a, b, c` are non-collinear and `a'b' ≅ ab`, then on
either side of the line `l = lineThrough L a' b'` (specified by `s ∉ l`), there exists `c'` on the
same side of `l` as `s` such that `a'c' ≅ ac` and `b'c' ≅ bc`. -/
@[expose] def HasTriangleTransport (L : Set (Set P)) (B : P → P → P → Prop)
    (cong : P → P → P → P → Prop) : Prop :=
  ∀ {a b c a' b' s : P}, ¬ AreCollinear L a b c → cong a' b' a b →
    s ∉ lineThrough L a' b' →
    ∃ c' : P, SameSide L B (lineThrough L a' b') c' s ∧ cong a' c' a c ∧ cong b' c' b c

/-- **Paired right angles** (`Eucl.tex` Section 6): `∠amb` and `∠amc` form paired right angles at
vertex `m` on the side of `lineThrough L b c` containing `a` when `m` is the midpoint of `bc` and
`abc` is an isosceles triangle with `ab ≅ ac`. -/
@[expose] def ArePairedRightAngles (L : Set (Set P)) (B : P → P → P → Prop)
    (cong : P → P → P → P → Prop) (m b a c : P) : Prop :=
  B b m c ∧ cong m b m c ∧ a ∉ lineThrough L b c ∧ cong a b a c

lemma arePairedRightAngles_def (L : Set (Set P)) (B : P → P → P → Prop)
    (cong : P → P → P → P → Prop) (m b a c : P) :
    ArePairedRightAngles L B cong m b a c =
      (B b m c ∧ cong m b m c ∧ a ∉ lineThrough L b c ∧ cong a b a c) := rfl

/-- A **right angle** (`Eucl.tex` Section 6): an angle `∠uvw` (with `u, v, w` non-collinear) is a
right angle if its vertex `v` and two bounding rays coincide with one of the two angles in a pair
of paired right angles. -/
@[expose] def IsRightAngle (L : Set (Set P)) (B : P → P → P → Prop)
    (cong : P → P → P → P → Prop) (u v w : P) : Prop :=
  ¬ AreCollinear L u v w ∧
    ∃ b c a : P, ArePairedRightAngles L B cong v b a c ∧
      ((ray B v u = ray B v b ∧ ray B v w = ray B v a) ∨
        (ray B v u = ray B v a ∧ ray B v w = ray B v b))

lemma isRightAngle_def (L : Set (Set P)) (B : P → P → P → Prop)
    (cong : P → P → P → P → Prop) (u v w : P) :
    IsRightAngle L B cong u v w =
      (¬ AreCollinear L u v w ∧
        ∃ b c a : P, ArePairedRightAngles L B cong v b a c ∧
          ((ray B v u = ray B v b ∧ ray B v w = ray B v a) ∨
            (ray B v u = ray B v a ∧ ray B v w = ray B v b))) := rfl

/-- **Axiom R1** (`Eucl.tex` Section 6): if `∠bac` and `∠edf` are right angles with `ab ≅ de` and
`ac ≅ df`, then `bc ≅ ef`. -/
@[expose] def HasRightAngleCong (L : Set (Set P)) (B : P → P → P → Prop)
    (cong : P → P → P → P → Prop) : Prop :=
  ∀ {a b c d e f : P}, IsRightAngle L B cong b a c → IsRightAngle L B cong e d f →
    cong a b d e → cong a c d f → cong b c e f

/-- **Axiom R2** (`Eucl.tex` Section 6): at most one angle of a non-collinear triangle is a right
angle. -/
@[expose] def HasAtMostOneRightAngle (L : Set (Set P)) (B : P → P → P → Prop)
    (cong : P → P → P → P → Prop) : Prop :=
  ∀ {a b c : P}, ¬ AreCollinear L a b c →
    IsRightAngle L B cong b a c → ¬ IsRightAngle L B cong a b c

/-- Assumption of dropping perpendiculars (`Eucl.tex` Section 7): from any point `p ∉ l` (`l ∈ L`)
there exists a foot `f ∈ l` such that `pf` is perpendicular to `l` at `f`. -/
@[expose] def HasDropPerpendicular (L : Set (Set P)) (B : P → P → P → Prop)
    (cong : P → P → P → P → Prop) : Prop :=
  ∀ {l : Set P} {p : P}, l ∈ L → p ∉ l →
    ∃ f ∈ l, ∀ x ∈ l, x ≠ f → IsRightAngle L B cong p f x

/-- Complete standing axiomatic foundation of Sections 2--6 of `arXiv:2501.17406` on `(P, L, B,
cong)`. -/
structure EuclidFoundation (L : Set (Set P)) (B : P → P → P → Prop)
    (cong : P → P → P → P → Prop) : Prop where
  incidence : IsIncidenceGeometry L
  betweenness : BetweennessAxioms L B
  planeSep : HasPlaneSeparation L B
  congruence : SegmentCongruenceAxioms L B cong
  midpoints : HasMidpoints B cong
  axiomT : HasTriangleTransport L B cong
  axiomR1 : HasRightAngleCong L B cong
  axiomR2 : HasAtMostOneRightAngle L B cong

namespace SegmentCongruenceAxioms

lemma swap_right {L : Set (Set P)} {B : P → P → P → Prop} {cong : P → P → P → P → Prop}
    (hC : SegmentCongruenceAxioms L B cong) (a b : P) : cong a b a b := hC.refl a b

lemma cong_comm_left {L : Set (Set P)} {B : P → P → P → Prop} {cong : P → P → P → P → Prop}
    (hC : SegmentCongruenceAxioms L B cong) {a b c d : P} (h : cong a b c d) : cong b a c d :=
  hC.trans (hC.swap_left b a) h

lemma cong_comm_right {L : Set (Set P)} {B : P → P → P → Prop} {cong : P → P → P → P → Prop}
    (hC : SegmentCongruenceAxioms L B cong) {a b c d : P} (h : cong a b c d) : cong a b d c :=
  hC.trans h (hC.swap_left c d)

lemma cong_comm {L : Set (Set P)} {B : P → P → P → Prop} {cong : P → P → P → P → Prop}
    (hC : SegmentCongruenceAxioms L B cong) {a b c d : P} (h : cong a b c d) : cong b a d c :=
  hC.cong_comm_right (hC.cong_comm_left h)

end SegmentCongruenceAxioms

end CongruenceAndRightAngles

end Papers.arxiv_2501_17406
