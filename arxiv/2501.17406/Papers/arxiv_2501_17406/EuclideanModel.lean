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
public import PaperLib.Geometry.Incidence.NeutralGeometry.Protractor

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Euclidean Plane Model of Johnson's Axiomatic Foundations

This module instantiates the synthetic plane geometry axiomatic framework of
`Papers.arxiv_2501_17406.Foundations` on the Cartesian Euclidean plane `ℝ × ℝ`, establishing
intended-domain joint non-vacuity of `EuclidFoundation` and `HasDropPerpendicular` under standard
Lean axioms.

## Main declarations

- `euclideanBetween`, `euclideanCong`: metric betweenness and distance-equality segment congruence
  on `(ℝ × ℝ, BirkhoffGeometry.euclideanPlaneLines, BirkhoffGeometry.euclideanPlaneDist)`.
- `betweennessAxioms_euclideanPlane`: verification of all eight strict betweenness axioms.
- `hasPlaneSeparation_euclideanPlane`: verification of plane separation via the two strict sign
  half-planes of `BirkhoffGeometry.planeCross`.
- `segmentCongruenceAxioms_euclideanPlane`: verification of all nine segment congruence axioms,
  including unique ray segment transport.
- `hasMidpoints_euclideanPlane`: existence of midpoints on
  `(ℝ × ℝ, euclideanBetween, euclideanCong)`.
- `hasTriangleTransport_euclideanPlane`: verification of Axiom T (triangle transport to either
  side of a line) by explicit orthogonal frame reflection/rotation.
- `isRightAngle_euclideanPlane_iff`: characterization of synthetic right angles in `ℝ × ℝ` via
  vanishing Euclidean dot product.
- `hasRightAngleCong_euclideanPlane`, `hasAtMostOneRightAngle_euclideanPlane`: verification of
  Axiom R1 (Pythagorean congruence of right-angled triangles) and Axiom R2 (at most one right
  angle in a triangle).
- `euclidFoundation_euclideanPlane`, `hasDropPerpendicular_euclideanPlane`: full model witnesses
  for `EuclidFoundation` and `HasDropPerpendicular`.

## Source correspondence

- `Eucl.tex` (`arXiv:2501.17406`, Sections 2--7):
  - Intended Euclidean plane interpretation of Sections 2--6 (`EuclidFoundation`) and Section 7
    (`HasDropPerpendicular`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_17406

open BirkhoffGeometry

section Definitions

/-- Strict betweenness on the Euclidean plane `ℝ × ℝ`, defined as metric betweenness with respect
to `BirkhoffGeometry.euclideanPlaneLines` and `BirkhoffGeometry.euclideanPlaneDist`. -/
@[expose] noncomputable def euclideanBetween (a b c : ℝ × ℝ) : Prop :=
  MetricBetween euclideanPlaneLines euclideanPlaneDist a b c

lemma euclideanBetween_def :
    euclideanBetween = MetricBetween euclideanPlaneLines euclideanPlaneDist := rfl

/-- Characterization of `euclideanBetween` as `BirkhoffGeometry.MetricBetween` on the Euclidean
plane. -/
@[simp, grind =] lemma euclideanBetween_iff {a b c : ℝ × ℝ} :
    euclideanBetween a b c ↔ MetricBetween euclideanPlaneLines euclideanPlaneDist a b c := Iff.rfl

/-- Segment congruence on the Euclidean plane `ℝ × ℝ`, defined as equality of Euclidean
distances `BirkhoffGeometry.euclideanPlaneDist`. -/
@[expose] noncomputable def euclideanCong (a b c d : ℝ × ℝ) : Prop :=
  euclideanPlaneDist a b = euclideanPlaneDist c d

lemma euclideanCong_def :
    euclideanCong = fun a b c d : ℝ × ℝ ↦ euclideanPlaneDist a b = euclideanPlaneDist c d := rfl

/-- Characterization of `euclideanCong` as equality of Euclidean distances. -/
@[simp, grind =] lemma euclideanCong_iff {a b c d : ℝ × ℝ} :
    euclideanCong a b c d ↔ euclideanPlaneDist a b = euclideanPlaneDist c d := Iff.rfl

end Definitions

section BetweennessAndSeparation

private lemma coord_sq_pos_of_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  by_contra! hle
  have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  exact hv (Prod.ext hv1 hv2)

private lemma planeCross_ne_zero_of_not_areCollinear {a b c : ℝ × ℝ}
    (hnc : ¬ AreCollinear euclideanPlaneLines a b c) : planeCross a b c ≠ 0 :=
  fun h0 ↦ hnc (planeCross_eq_zero_iff_areCollinear.mp (planeCross_apply a b c ▸ h0))

private lemma planeCross_ne_zero_of_notMem_lineThrough {a b s : ℝ × ℝ} (hab : a ≠ b)
    (hs : s ∉ lineThrough euclideanPlaneLines a b) : planeCross a b s ≠ 0 :=
  planeCross_ne_zero_of_not_areCollinear fun hcol ↦
    hs ((areCollinear_iff_mem_lineThrough isIncidenceGeometry_euclideanPlaneLines hab s).mp hcol)

private lemma ray_euclideanBetween_eq_metricRay (o a : ℝ × ℝ) :
    ray euclideanBetween o a = metricRay euclideanPlaneLines euclideanPlaneDist o a := rfl

/-- The Euclidean plane `(ℝ × ℝ, euclideanPlaneLines, euclideanBetween)` satisfies all eight
strict betweenness axioms of `BetweennessAxioms`. -/
theorem betweennessAxioms_euclideanPlane :
    BetweennessAxioms euclideanPlaneLines euclideanBetween where
  strict h := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  symm h := h.symm isDistanceFunction_euclideanPlaneDist
  not_between_left h := h.not_left isDistanceFunction_euclideanPlaneDist
  trichotomy hab hbc hac hcol := by
    rcases isMetricGeometry_euclideanPlane.metricBetween_trichotomy hab hbc hac hcol with
      h1 | h2 | h3
    · exact Or.inl h1.1
    · exact Or.inr (Or.inl h2.1)
    · exact Or.inr (Or.inr h3.1)
  trans_inner_right {a b c d} habc hacd := by
    have hL := isIncidenceGeometry_euclideanPlaneLines
    have had : a ≠ d := hacd.2.2.1
    have hl := lineThrough_mem hL had
    have ha := mem_lineThrough_left euclideanPlaneLines a d
    have hd := mem_lineThrough_right euclideanPlaneLines a d
    have hc : c ∈ lineThrough euclideanPlaneLines a d :=
      (areCollinear_iff_mem_lineThrough hL had c).mp hacd.2.2.2.1.perm₂₃
    have hb : b ∈ lineThrough euclideanPlaneLines a d :=
      metricSegment_subset_of_mem hL hl ha hc (openMetricSegment_subset_metricSegment a c habc)
    obtain ⟨f, hf⟩ := isMetricGeometry_euclideanPlane.hasRulerPostulate _ hl
    have h1 := (metricBetween_iff_ruler hl ha hb hc hf).mp habc
    have h2 := (metricBetween_iff_ruler hl ha hc hd hf).mp hacd
    apply (metricBetween_iff_ruler hl hb hc hd hf).mpr
    rcases h1 with ⟨_, hbc⟩ | ⟨hcb, _⟩ <;> rcases h2 with ⟨_, hcd⟩ | ⟨hdc, _⟩
    · exact Or.inl ⟨hbc, hcd⟩
    · linarith
    · linarith
    · exact Or.inr ⟨hdc, hcb⟩
  trans_of_between_left {a b c d} habc hbcd := by
    have hL := isIncidenceGeometry_euclideanPlaneLines
    have hbc : b ≠ c := habc.2.1
    have hl := lineThrough_mem hL hbc
    have hb := mem_lineThrough_left euclideanPlaneLines b c
    have hc := mem_lineThrough_right euclideanPlaneLines b c
    have ha : a ∈ lineThrough euclideanPlaneLines b c :=
      (areCollinear_iff_mem_lineThrough hL hbc a).mp habc.2.2.2.1.rot
    have hd : d ∈ lineThrough euclideanPlaneLines b c :=
      (areCollinear_iff_mem_lineThrough hL hbc d).mp hbcd.2.2.2.1
    obtain ⟨f, hf⟩ := isMetricGeometry_euclideanPlane.hasRulerPostulate _ hl
    have h1 := (metricBetween_iff_ruler hl ha hb hc hf).mp habc
    have h2 := (metricBetween_iff_ruler hl hb hc hd hf).mp hbcd
    apply (metricBetween_iff_ruler hl ha hb hd hf).mpr
    rcases h1 with ⟨hab, hbc'⟩ | ⟨hcb, hba⟩ <;> rcases h2 with ⟨_, hcd⟩ | ⟨hdc, hcb'⟩
    · exact Or.inl ⟨hab, hbc'.trans hcd⟩
    · linarith
    · linarith
    · exact Or.inr ⟨hdc.trans hcb', hba⟩
  exists_between {a b} hab :=
    ⟨a + (1 / 2 : ℝ) • (b - a),
      metricBetween_euclideanPlane_iff.mpr ⟨hab, 1 / 2, by norm_num, rfl⟩⟩
  exists_extend hab := isMetricGeometry_euclideanPlane.exists_metricBetween_ext hab

/-- The Euclidean plane `(ℝ × ℝ, euclideanPlaneLines, euclideanBetween)` satisfies the Plane
Separation Axiom via the two strict sign half-planes of `BirkhoffGeometry.planeCross`. -/
theorem hasPlaneSeparation_euclideanPlane :
    HasPlaneSeparation euclideanPlaneLines euclideanBetween := by
  intro l hl
  rcases mem_euclideanPlaneLines_iff.mp hl with ⟨p₀, v, hv, rfl⟩
  have hh := isHalfPlanePairFor_paramLine p₀ hv
  refine ⟨{p | 0 < planeCross p₀ (p₀ + v) p}, {p | planeCross p₀ (p₀ + v) p < 0},
    hl, hh.2.1, hh.1, hh.nonempty_left isMetricGeometry_euclideanPlane hl,
    hh.nonempty_right isMetricGeometry_euclideanPlane hl, ?_, ?_, ?_⟩
  · intro x y hx hy z hz
    rcases eq_or_ne x y with rfl | hxy
    · rcases hz with rfl | rfl | hxz
      · exact hx
      · exact hx
      · exact absurd rfl hxz.2.2.1
    · exact hh.2.2.1 x hx y hy hxy hz
  · intro x y hx hy z hz
    rcases eq_or_ne x y with rfl | hxy
    · rcases hz with rfl | rfl | hxz
      · exact hx
      · exact hx
      · exact absurd rfl hxz.2.2.1
    · exact hh.2.2.2.1 x hx y hy hxy hz
  · intro x y hx hy
    exact (isHalfPlanePairFor_iff_openMetricSegment.mp hh).2.2.2.2 x hx y hy

end BetweennessAndSeparation

section CongruenceMidpointsAndTransport

private lemma euclideanPlaneDist_add_smul_zero_right (o a : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    euclideanPlaneDist o (o + t • (a - o)) = t * euclideanPlaneDist o a := by
  have h := euclideanPlaneDist_add_smul o (a - o) 0 t
  simp only [zero_smul, add_zero, zero_sub, abs_neg, abs_of_nonneg ht] at h
  rw [h, euclideanPlaneDist_apply]
  congr 2
  simp only [Prod.fst_sub, Prod.snd_sub]; ring

/-- The Euclidean plane `(ℝ × ℝ, euclideanPlaneLines, euclideanBetween, euclideanCong)` satisfies
all nine segment congruence axioms of `SegmentCongruenceAxioms`. -/
theorem segmentCongruenceAxioms_euclideanPlane :
    SegmentCongruenceAxioms euclideanPlaneLines euclideanBetween euclideanCong where
  refl _ _ := rfl
  symm h := h.symm
  trans h1 h2 := h1.trans h2
  swap_left a b := isDistanceFunction_euclideanPlaneDist.comm a b
  degen_iff h := by
    have hd := isDistanceFunction_euclideanPlaneDist
    rw [← hd.eq_zero_iff, ← hd.eq_zero_iff, euclideanCong_iff.mp h]
  zero_cong a b := by
    have hd := isDistanceFunction_euclideanPlaneDist
    rw [euclideanCong_iff, hd.self, hd.self]
  existsUnique_ray {o a p q} hoa hpq := by
    have hd := isDistanceFunction_euclideanPlaneDist
    have hdoa : 0 < euclideanPlaneDist o a := hd.pos_of_ne hoa
    have hdpq : 0 < euclideanPlaneDist p q := hd.pos_of_ne hpq
    set t₀ : ℝ := euclideanPlaneDist p q / euclideanPlaneDist o a
    have ht₀ : 0 < t₀ := div_pos hdpq hdoa
    refine ⟨o + t₀ • (a - o), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [ray_euclideanBetween_eq_metricRay, metricRay_euclideanPlane_eq hoa]
      exact ⟨t₀, ht₀.le, rfl⟩
    · intro heq
      have hdist0 : euclideanPlaneDist o (o + t₀ • (a - o)) = 0 := hd.eq_zero_iff.mpr heq.symm
      rw [euclideanPlaneDist_add_smul_zero_right o a ht₀.le, div_mul_cancel₀ _ hdoa.ne'] at hdist0
      linarith
    · rw [euclideanCong_iff, euclideanPlaneDist_add_smul_zero_right o a ht₀.le]
      exact div_mul_cancel₀ _ hdoa.ne'
    · rintro y ⟨⟨hy_ray, _⟩, hycong⟩
      rw [ray_euclideanBetween_eq_metricRay, metricRay_euclideanPlane_eq hoa] at hy_ray
      obtain ⟨t, ht0, rfl⟩ := hy_ray
      rw [euclideanCong_iff, euclideanPlaneDist_add_smul_zero_right o a ht0] at hycong
      have ht_eq : t = t₀ := mul_right_cancel₀ hdoa.ne'
        (hycong.trans (div_mul_cancel₀ _ hdoa.ne').symm)
      rw [ht_eq]
  add_between habc ha'b'c' hab hc := by
    rw [euclideanCong_iff] at hab hc ⊢
    linarith [habc.2.2.2.2, ha'b'c'.2.2.2.2]
  sub_between habc ha'b'c' hac hab := by
    rw [euclideanCong_iff] at hac hab ⊢
    linarith [habc.2.2.2.2, ha'b'c'.2.2.2.2]

/-- Every non-degenerate segment in the Euclidean plane admits a midpoint. -/
theorem hasMidpoints_euclideanPlane :
    HasMidpoints euclideanBetween euclideanCong := by
  have hd := isDistanceFunction_euclideanPlaneDist
  intro a b hab
  refine ⟨((a.1 + b.1) / 2, (a.2 + b.2) / 2), ?_, ?_⟩
  · refine metricBetween_euclideanPlane_iff.mpr ⟨hab, 1 / 2, by norm_num, ?_⟩
    ext <;> simp <;> ring
  · apply (sq_eq_sq₀ (hd.nonneg _ _) (hd.nonneg _ _)).mp
    rw [sq_euclideanPlaneDist, sq_euclideanPlaneDist]; ring

/-- **Axiom T** holds on the Euclidean plane: any non-collinear triangle `a b c` can be transported
onto a congruent base `a' b'` on the side of `lineThrough euclideanPlaneLines a' b'` specified by
`s`. -/
theorem hasTriangleTransport_euclideanPlane :
    HasTriangleTransport euclideanPlaneLines euclideanBetween euclideanCong := by
  have hL := isIncidenceGeometry_euclideanPlaneLines
  have hd := isDistanceFunction_euclideanPlaneDist
  intro a b c a' b' s hnc hcong hs
  have hab : a ≠ b := ne₁₂_of_not_areCollinear hL hnc
  have ha'b' : a' ≠ b' :=
    fun h ↦ hab ((segmentCongruenceAxioms_euclideanPlane.degen_iff hcong).mp h)
  have hcross_abc : planeCross a b c ≠ 0 := planeCross_ne_zero_of_not_areCollinear hnc
  have hcross_a'b's : planeCross a' b' s ≠ 0 :=
    planeCross_ne_zero_of_notMem_lineThrough ha'b' hs
  set r : ℝ := euclideanPlaneDist a b
  have hr : 0 < r := hd.pos_of_ne hab
  have hr_ne : r ≠ 0 := hr.ne'
  have hru : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 = r ^ 2 := (sq_euclideanPlaneDist a b).symm
  have hru' : (b'.1 - a'.1) ^ 2 + (b'.2 - a'.2) ^ 2 = r ^ 2 := by
    rw [← sq_euclideanPlaneDist a' b', euclideanCong_iff.mp hcong]
  set σ : ℝ := if 0 < planeCross a' b' s then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by simp only [σ]; split_ifs <;> norm_num
  have hσ_pos : 0 < σ * planeCross a' b' s := by
    simp only [σ]
    split_ifs with hpos
    · linarith
    · have hneg : planeCross a' b' s < 0 := lt_of_le_of_ne (not_lt.mp hpos) hcross_a'b's
      linarith
  set α : ℝ := ((b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)) / r ^ 2
  set β : ℝ := |planeCross a b c| / r ^ 2
  have hαr : α * r ^ 2 = (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2) :=
    div_mul_cancel₀ _ (pow_ne_zero 2 hr_ne)
  have hβr : β * r ^ 2 = |planeCross a b c| := div_mul_cancel₀ _ (pow_ne_zero 2 hr_ne)
  have hlagrange : (α ^ 2 + β ^ 2) * r ^ 2 = (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2 := by
    have h1 : (α ^ 2 + β ^ 2) * r ^ 4 = (α * r ^ 2) ^ 2 + (β * r ^ 2) ^ 2 := by ring
    rw [hαr, hβr, sq_abs, planeCross_apply] at h1
    have h2 : ((b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)) ^ 2 +
        ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) ^ 2 =
        r ^ 2 * ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) := by
      rw [← hru]; ring
    have h3 : r ^ 2 * ((α ^ 2 + β ^ 2) * r ^ 2) =
        r ^ 2 * ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) := by
      have h4 : (α ^ 2 + β ^ 2) * r ^ 4 = r ^ 2 * ((α ^ 2 + β ^ 2) * r ^ 2) := by ring
      linarith
    exact mul_left_cancel₀ (pow_ne_zero 2 hr_ne) h3
  set c' : ℝ × ℝ :=
    a' + α • (b' - a') + (σ * β) • (-(b'.2 - a'.2), b'.1 - a'.1)
  have hc'_cross : planeCross a' b' c' = σ * |planeCross a b c| := by
    have hcalc : planeCross a' b' c' =
        σ * (β * ((b'.1 - a'.1) ^ 2 + (b'.2 - a'.2) ^ 2)) := by
      simp only [c', planeCross_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub,
        Prod.snd_add, Prod.smul_snd, Prod.snd_sub]; ring
    rw [hcalc, hru', hβr]
  have hss_birk : BirkhoffGeometry.SameSide euclideanPlaneLines euclideanPlaneDist
      (lineThrough euclideanPlaneLines a' b') c' s := by
    rw [sameSide_lineThrough_iff_planeCross_mul_pos ha'b']
    have hmul : planeCross a' b' c' * planeCross a' b' s =
        |planeCross a b c| * (σ * planeCross a' b' s) := by
      rw [hc'_cross]; ring
    rw [hmul]
    exact mul_pos (abs_pos.mpr hcross_abc) hσ_pos
  have hss_open := sameSide_iff_openMetricSegment.mp hss_birk
  refine ⟨c', ⟨lineThrough_mem hL ha'b', hss_open.1, hss_open.2.1, fun ⟨z, hzl, hczs⟩ ↦ ?_⟩,
    ?_, ?_⟩
  · exact Set.notMem_empty z (hss_open.2.2 ▸ ⟨hczs, hzl⟩)
  · apply (sq_eq_sq₀ (hd.nonneg _ _) (hd.nonneg _ _)).mp
    rw [sq_euclideanPlaneDist, sq_euclideanPlaneDist]
    have hcalc : (c'.1 - a'.1) ^ 2 + (c'.2 - a'.2) ^ 2 =
        (α ^ 2 + σ ^ 2 * β ^ 2) * ((b'.1 - a'.1) ^ 2 + (b'.2 - a'.2) ^ 2) := by
      simp only [c', Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub,
        Prod.snd_add, Prod.smul_snd, Prod.snd_sub]; ring
    rw [hcalc, hσ_sq, one_mul, hru', hlagrange]
  · apply (sq_eq_sq₀ (hd.nonneg _ _) (hd.nonneg _ _)).mp
    rw [sq_euclideanPlaneDist, sq_euclideanPlaneDist]
    have hcalc : (c'.1 - b'.1) ^ 2 + (c'.2 - b'.2) ^ 2 =
        ((α - 1) ^ 2 + σ ^ 2 * β ^ 2) * ((b'.1 - a'.1) ^ 2 + (b'.2 - a'.2) ^ 2) := by
      simp only [c', Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub,
        Prod.snd_add, Prod.smul_snd, Prod.snd_sub]; ring
    rw [hcalc, hσ_sq, one_mul, hru']
    have hexp : ((α - 1) ^ 2 + β ^ 2) * r ^ 2 =
        (α ^ 2 + β ^ 2) * r ^ 2 - 2 * (α * r ^ 2) + r ^ 2 := by ring
    rw [hexp, hlagrange, hαr, ← hru]; ring

end CongruenceMidpointsAndTransport

section RightAnglesAndFoundation

private lemma dot_eq_zero_of_arePairedRightAngles {v b a c : ℝ × ℝ}
    (hp : ArePairedRightAngles euclideanPlaneLines euclideanBetween euclideanCong v b a c) :
    (b.1 - v.1) * (a.1 - v.1) + (b.2 - v.2) * (a.2 - v.2) = 0 := by
  obtain ⟨hbvc, hvbc, _, habc⟩ := hp
  obtain ⟨hbc, t, ⟨ht0, ht1⟩, hv⟩ := metricBetween_euclideanPlane_iff.mp hbvc
  have hsq_v : euclideanPlaneDist v b ^ 2 = euclideanPlaneDist v c ^ 2 := by
    rw [euclideanCong_iff.mp hvbc]
  rw [sq_euclideanPlaneDist, sq_euclideanPlaneDist] at hsq_v
  have hvb_eq : (b.1 - v.1) ^ 2 + (b.2 - v.2) ^ 2 =
      t ^ 2 * ((c.1 - b.1) ^ 2 + (c.2 - b.2) ^ 2) := by
    simp only [hv, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub,
      Prod.snd_add, Prod.smul_snd, Prod.snd_sub]; ring
  have hvc_eq : (c.1 - v.1) ^ 2 + (c.2 - v.2) ^ 2 =
      (1 - t) ^ 2 * ((c.1 - b.1) ^ 2 + (c.2 - b.2) ^ 2) := by
    simp only [hv, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub,
      Prod.snd_add, Prod.smul_snd, Prod.snd_sub]; ring
  rw [hvb_eq, hvc_eq] at hsq_v
  have hbc_pos : 0 < (c.1 - b.1) ^ 2 + (c.2 - b.2) ^ 2 :=
    coord_sq_pos_of_ne_zero (sub_ne_zero.mpr hbc.symm)
  have ht_half : t = 1 / 2 := by
    have htsq : t ^ 2 = (1 - t) ^ 2 := mul_right_cancel₀ hbc_pos.ne' hsq_v
    linarith
  have hcv1 : c.1 - v.1 = -(b.1 - v.1) := by
    simp only [hv, ht_half, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]; ring
  have hcv2 : c.2 - v.2 = -(b.2 - v.2) := by
    simp only [hv, ht_half, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]; ring
  have hsq_a : euclideanPlaneDist a b ^ 2 = euclideanPlaneDist a c ^ 2 := by
    rw [euclideanCong_iff.mp habc]
  rw [sq_euclideanPlaneDist, sq_euclideanPlaneDist] at hsq_a
  have hrel1 : b.1 - a.1 = (b.1 - v.1) - (a.1 - v.1) := by ring
  have hrel2 : b.2 - a.2 = (b.2 - v.2) - (a.2 - v.2) := by ring
  have hrel3 : c.1 - a.1 = -(b.1 - v.1) - (a.1 - v.1) := by linarith
  have hrel4 : c.2 - a.2 = -(b.2 - v.2) - (a.2 - v.2) := by linarith
  rw [hrel1, hrel2, hrel3, hrel4] at hsq_a
  linarith

private lemma dot_eq_zero_of_ray_eq {v u w b a : ℝ × ℝ} (hvb : v ≠ b) (hva : v ≠ a)
    (hru : ray euclideanBetween v u = ray euclideanBetween v b)
    (hrw : ray euclideanBetween v w = ray euclideanBetween v a)
    (hdot : (b.1 - v.1) * (a.1 - v.1) + (b.2 - v.2) * (a.2 - v.2) = 0) :
    (u.1 - v.1) * (w.1 - v.1) + (u.2 - v.2) * (w.2 - v.2) = 0 := by
  have hu_mem : u ∈ metricRay euclideanPlaneLines euclideanPlaneDist v b := by
    have h : u ∈ ray euclideanBetween v u := target_mem_ray euclideanBetween v u
    rw [hru, ray_euclideanBetween_eq_metricRay] at h; exact h
  have hw_mem : w ∈ metricRay euclideanPlaneLines euclideanPlaneDist v a := by
    have h : w ∈ ray euclideanBetween v w := target_mem_ray euclideanBetween v w
    rw [hrw, ray_euclideanBetween_eq_metricRay] at h; exact h
  rw [metricRay_euclideanPlane_eq hvb] at hu_mem
  rw [metricRay_euclideanPlane_eq hva] at hw_mem
  obtain ⟨tu, _, rfl⟩ := hu_mem
  obtain ⟨tw, _, rfl⟩ := hw_mem
  have hcalc : ((v + tu • (b - v)).1 - v.1) * ((v + tw • (a - v)).1 - v.1) +
      ((v + tu • (b - v)).2 - v.2) * ((v + tw • (a - v)).2 - v.2) =
      tu * tw * ((b.1 - v.1) * (a.1 - v.1) + (b.2 - v.2) * (a.2 - v.2)) := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub,
      Prod.snd_add, Prod.smul_snd, Prod.snd_sub]; ring
  rw [hcalc, hdot, mul_zero]

/-- Characterization of synthetic right angles in the Euclidean plane: `∠uvw` is a right angle
if and only if `u ≠ v`, `w ≠ v`, and `(u - v) · (w - v) = 0`. -/
theorem isRightAngle_euclideanPlane_iff {u v w : ℝ × ℝ} :
    IsRightAngle euclideanPlaneLines euclideanBetween euclideanCong u v w ↔
      u ≠ v ∧ w ≠ v ∧ (u.1 - v.1) * (w.1 - v.1) + (u.2 - v.2) * (w.2 - v.2) = 0 := by
  have hL := isIncidenceGeometry_euclideanPlaneLines
  have hd := isDistanceFunction_euclideanPlaneDist
  refine ⟨fun ⟨hnc, b, c, a, hp, hrays⟩ ↦ ?_, fun ⟨huv, hwv, hdot⟩ ↦ ?_⟩
  · refine ⟨ne₁₂_of_not_areCollinear hL hnc, (ne₂₃_of_not_areCollinear hL hnc).symm, ?_⟩
    have hvb : v ≠ b := hp.1.1.symm
    have hva : v ≠ a := fun h ↦ hp.2.2.1 (h ▸
      metricSegment_subset_of_mem hL (lineThrough_mem hL hp.1.2.2.1)
        (mem_lineThrough_left euclideanPlaneLines b c)
        (mem_lineThrough_right euclideanPlaneLines b c)
        (openMetricSegment_subset_metricSegment b c hp.1))
    have hdot_ba := dot_eq_zero_of_arePairedRightAngles hp
    rcases hrays with ⟨hru, hrw⟩ | ⟨hru, hrw⟩
    · exact dot_eq_zero_of_ray_eq hvb hva hru hrw hdot_ba
    · refine dot_eq_zero_of_ray_eq hva hvb hru hrw ?_
      linarith
  · have hnc : ¬ AreCollinear euclideanPlaneLines u v w := by
      intro hcol
      have hcross : (v.1 - u.1) * (w.2 - u.2) - (v.2 - u.2) * (w.1 - u.1) = 0 :=
        planeCross_eq_zero_iff_areCollinear.mpr hcol
      have hid : ((u.1 - v.1) * (w.1 - v.1) + (u.2 - v.2) * (w.2 - v.2)) ^ 2 +
          ((v.1 - u.1) * (w.2 - u.2) - (v.2 - u.2) * (w.1 - u.1)) ^ 2 =
          ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) * ((w.1 - v.1) ^ 2 + (w.2 - v.2) ^ 2) := by ring
      rw [hdot, hcross] at hid
      have hu_pos := coord_sq_pos_of_ne_zero (sub_ne_zero.mpr huv)
      have hw_pos := coord_sq_pos_of_ne_zero (sub_ne_zero.mpr hwv)
      simp only [Prod.fst_sub, Prod.snd_sub] at hu_pos hw_pos
      nlinarith
    set c : ℝ × ℝ := (2 * v.1 - u.1, 2 * v.2 - u.2)
    have huc : u ≠ c := by
      intro heq
      have h1 : u.1 = v.1 := by have := congrArg Prod.fst heq; dsimp [c] at this; linarith
      have h2 : u.2 = v.2 := by have := congrArg Prod.snd heq; dsimp [c] at this; linarith
      exact huv (Prod.ext h1 h2)
    refine ⟨hnc, u, c, w, ⟨?_, ?_, ?_, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
    · refine metricBetween_euclideanPlane_iff.mpr ⟨huc, 1 / 2, by norm_num, ?_⟩
      ext <;> simp [c] <;> ring
    · apply (sq_eq_sq₀ (hd.nonneg _ _) (hd.nonneg _ _)).mp
      rw [sq_euclideanPlaneDist, sq_euclideanPlaneDist]; simp only [c]; ring
    · intro hwl
      have hcol_ucw := (areCollinear_iff_mem_lineThrough hL huc w).mpr hwl
      have hcross_ucw := planeCross_eq_zero_iff_areCollinear.mpr hcol_ucw
      have hcross_uvw : (v.1 - u.1) * (w.2 - u.2) - (v.2 - u.2) * (w.1 - u.1) = 0 := by
        simp only [c] at hcross_ucw; linarith
      exact hnc (planeCross_eq_zero_iff_areCollinear.mp hcross_uvw)
    · apply (sq_eq_sq₀ (hd.nonneg _ _) (hd.nonneg _ _)).mp
      rw [sq_euclideanPlaneDist, sq_euclideanPlaneDist]
      have hdiff : ((c.1 - w.1) ^ 2 + (c.2 - w.2) ^ 2) - ((u.1 - w.1) ^ 2 + (u.2 - w.2) ^ 2) =
          4 * ((u.1 - v.1) * (w.1 - v.1) + (u.2 - v.2) * (w.2 - v.2)) := by
        simp only [c]; ring
      linarith

/-- **Axiom R1** holds on the Euclidean plane: right-angled triangles with congruent legs have
congruent hypotenuses. -/
theorem hasRightAngleCong_euclideanPlane :
    HasRightAngleCong euclideanPlaneLines euclideanBetween euclideanCong := by
  have hd := isDistanceFunction_euclideanPlaneDist
  intro a b c d e f h1 h2 hab hac
  obtain ⟨_, _, hdot1⟩ := isRightAngle_euclideanPlane_iff.mp h1
  obtain ⟨_, _, hdot2⟩ := isRightAngle_euclideanPlane_iff.mp h2
  have hsq1 : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 = (e.1 - d.1) ^ 2 + (e.2 - d.2) ^ 2 := by
    rw [← sq_euclideanPlaneDist a b, ← sq_euclideanPlaneDist d e, euclideanCong_iff.mp hab]
  have hsq2 : (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2 = (f.1 - d.1) ^ 2 + (f.2 - d.2) ^ 2 := by
    rw [← sq_euclideanPlaneDist a c, ← sq_euclideanPlaneDist d f, euclideanCong_iff.mp hac]
  rw [euclideanCong_iff]
  apply (sq_eq_sq₀ (hd.nonneg _ _) (hd.nonneg _ _)).mp
  rw [sq_euclideanPlaneDist, sq_euclideanPlaneDist]
  have hp1 : (c.1 - b.1) ^ 2 + (c.2 - b.2) ^ 2 =
      ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) + ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) -
        2 * ((b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)) := by ring
  have hp2 : (f.1 - e.1) ^ 2 + (f.2 - e.2) ^ 2 =
      ((f.1 - d.1) ^ 2 + (f.2 - d.2) ^ 2) + ((e.1 - d.1) ^ 2 + (e.2 - d.2) ^ 2) -
        2 * ((e.1 - d.1) * (f.1 - d.1) + (e.2 - d.2) * (f.2 - d.2)) := by ring
  linarith

/-- **Axiom R2** holds on the Euclidean plane: a non-collinear triangle has at most one right
angle. -/
theorem hasAtMostOneRightAngle_euclideanPlane :
    HasAtMostOneRightAngle euclideanPlaneLines euclideanBetween euclideanCong := by
  intro a b c _ h1 h2
  obtain ⟨hba, _, hdot1⟩ := isRightAngle_euclideanPlane_iff.mp h1
  obtain ⟨_, _, hdot2⟩ := isRightAngle_euclideanPlane_iff.mp h2
  have hsum : ((b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)) +
      ((a.1 - b.1) * (c.1 - b.1) + (a.2 - b.2) * (c.2 - b.2)) =
      (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by ring
  have hpos := coord_sq_pos_of_ne_zero (sub_ne_zero.mpr hba)
  simp only [Prod.fst_sub, Prod.snd_sub] at hpos
  linarith

/-- The Euclidean plane `(ℝ × ℝ, euclideanPlaneLines, euclideanBetween, euclideanCong)` satisfies
the complete standing axiomatic foundation `EuclidFoundation`. -/
theorem euclidFoundation_euclideanPlane :
    EuclidFoundation euclideanPlaneLines euclideanBetween euclideanCong where
  incidence := isIncidenceGeometry_euclideanPlaneLines
  betweenness := betweennessAxioms_euclideanPlane
  planeSep := hasPlaneSeparation_euclideanPlane
  congruence := segmentCongruenceAxioms_euclideanPlane
  midpoints := hasMidpoints_euclideanPlane
  axiomT := hasTriangleTransport_euclideanPlane
  axiomR1 := hasRightAngleCong_euclideanPlane
  axiomR2 := hasAtMostOneRightAngle_euclideanPlane

/-- Perpendiculars can be dropped from any external point onto any line in the Euclidean plane via
orthogonal projection. -/
theorem hasDropPerpendicular_euclideanPlane :
    HasDropPerpendicular euclideanPlaneLines euclideanBetween euclideanCong := by
  intro l p hl hp
  rcases mem_euclideanPlaneLines_iff.mp hl with ⟨p₀, v, hv, rfl⟩
  have hD : 0 < v.1 ^ 2 + v.2 ^ 2 := coord_sq_pos_of_ne_zero hv
  set t₀ : ℝ := ((p.1 - p₀.1) * v.1 + (p.2 - p₀.2) * v.2) / (v.1 ^ 2 + v.2 ^ 2)
  set f : ℝ × ℝ := p₀ + t₀ • v
  have hfl : f ∈ {q : ℝ × ℝ | ∃ t : ℝ, q = p₀ + t • v} := ⟨t₀, rfl⟩
  have hpf : p ≠ f := fun h ↦ hp (h ▸ hfl)
  refine ⟨f, hfl, fun x hx hxf ↦ isRightAngle_euclideanPlane_iff.mpr ⟨hpf, hxf, ?_⟩⟩
  rcases hx with ⟨t, rfl⟩
  have horth : (p.1 - f.1) * v.1 + (p.2 - f.2) * v.2 = 0 := by
    have hcalc : (p.1 - f.1) * v.1 + (p.2 - f.2) * v.2 =
        ((p.1 - p₀.1) * v.1 + (p.2 - p₀.2) * v.2) - t₀ * (v.1 ^ 2 + v.2 ^ 2) := by
      simp only [f, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
        Prod.snd_add, Prod.smul_snd]; ring
    rw [hcalc, div_mul_cancel₀ _ hD.ne', sub_self]
  have hdiff : (p.1 - f.1) * ((p₀ + t • v).1 - f.1) + (p.2 - f.2) * ((p₀ + t • v).2 - f.2) =
      (t - t₀) * ((p.1 - f.1) * v.1 + (p.2 - f.2) * v.2) := by
    simp only [f, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
      Prod.snd_add, Prod.smul_snd]; ring
  rw [hdiff, horth, mul_zero]

end RightAnglesAndFoundation

end Papers.arxiv_2501_17406
