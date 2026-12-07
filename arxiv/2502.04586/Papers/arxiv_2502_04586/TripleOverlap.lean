module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Garner, Amir Mirzendehdel, "Automatic
   Ply Partitioning for Laminar Composite Process Planning", arXiv:2502.04586 (v1),
   https://arxiv.org/abs/2502.04586v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04586.SeamGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Non-Parallel Triple-Overlap Stacking, Sharp Repair, and Errata Witnesses

This module formalizes the non-parallel three-seam intersection geometry, exact linear-combination
centerline evaluation, overlap-rhombus projection half-width, sharp open and closed triple-overlap
avoidance theorems, cyclic invariance, and explicit unit-normal counterexamples to Eqs. (6), (7),
and (13) of Garner and Mirzendehdel (`arXiv:2502.04586v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_04586.seamIntersection`,
  `Papers.arxiv_2502_04586.mem_stdLine_inter_iff`,
  `Papers.arxiv_2502_04586.seamIntersection_snd_eq`.
* `Papers.arxiv_2502_04586.signedTripleEval`,
  `Papers.arxiv_2502_04586.tripleSeamDist`,
  `Papers.arxiv_2502_04586.signedTripleEval_eq_linear_comb`.
* `Papers.arxiv_2502_04586.rhombusProjHalfWidth`,
  `Papers.arxiv_2502_04586.isGreatest_abs_inner_rhombus`,
  `Papers.arxiv_2502_04586.repairedTripleMinDist`,
  `Papers.arxiv_2502_04586.openOverlapStrip_triple_inter_eq_empty_iff`,
  `Papers.arxiv_2502_04586.closedOverlapStrip_triple_inter_eq_empty_iff`,
  `Papers.arxiv_2502_04586.repairedTripleMinDist_le_tripleSeamDist_iff_symm`,
  `Papers.arxiv_2502_04586.repairedTripleMinDist_cyclic_231`,
  `Papers.arxiv_2502_04586.repairedTripleMinDist_cyclic_312`.
* `Papers.arxiv_2502_04586.acuteInteriorAngle`,
  `Papers.arxiv_2502_04586.rhombusAcuteDiagVec`,
  `Papers.arxiv_2502_04586.norm_rhombusAcuteDiagVec`,
  `Papers.arxiv_2502_04586.paperTripleMinDist`,
  `Papers.arxiv_2502_04586.reversed_triple_inequality_counterexample`,
  `Papers.arxiv_2502_04586.paperTripleMinDist_counterexamples`.

## Source correspondence

* `method.tex` (`arXiv:2502.04586v1`), lines 54–86 and 174 (Eqs. (5)–(7) and Eq. (13)).

## Formalization Notes

* **Triple-overlap inequality direction and minimum-distance threshold (`method.tex:66–83, 174`,
  Eqs. (6), (7), and (13) in `arXiv:2502.04586v1`)**: Eqs. (6) and (13) reverse the inequality
  direction (`d_{(ij)k} <= d_{(ij)k}^{min}` instead of `>=`), and Eq. (7) subtracts `w_l / 2`
  instead of adding `w_l / 2` and projects only one diagonal of the overlap rhombus. Both are
  refuted on rational unit normals `errataNormal₁`, `errataNormal₂`, `errataNormal₃` with positive
  seam offsets on `[-2, 2]^2` and sharply repaired by `repairedTripleMinDist`.
-/

public section

namespace Papers.arxiv_2502_04586

open MeasureTheory Set
open scoped RealInnerProductSpace

private lemma norm_sq_fin_two_triple (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma inner_fin_two_triple (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
/-! ### Section 6: Non-Parallel Triple-Overlap Stacking, Sharp Repair, and Errata Witnesses -/

/-- Cramér intersection point of two standard-form planar lines `stdLine n₁ c₁` and `stdLine n₂ c₂`.
-/
noncomputable def seamIntersection (n₁ : EuclideanSpace ℝ (Fin 2)) (c₁ : ℝ)
    (n₂ : EuclideanSpace ℝ (Fin 2)) (c₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(n₁ 1 * c₂ - n₂ 1 * c₁) / lineDet n₁ n₂, (n₂ 0 * c₁ - n₁ 0 * c₂) / lineDet n₁ n₂]

/-- Definitional expansion of `seamIntersection`. -/
theorem seamIntersection_def (n₁ : EuclideanSpace ℝ (Fin 2)) (c₁ : ℝ)
    (n₂ : EuclideanSpace ℝ (Fin 2)) (c₂ : ℝ) :
    seamIntersection n₁ c₁ n₂ c₂ =
      !₂[(n₁ 1 * c₂ - n₂ 1 * c₁) / lineDet n₁ n₂,
        (n₂ 0 * c₁ - n₁ 0 * c₂) / lineDet n₁ n₂] := by rfl

/-- Zeroth coordinate of `seamIntersection`. -/
@[simp, grind =] theorem seamIntersection_zero (n₁ : EuclideanSpace ℝ (Fin 2)) (c₁ : ℝ)
    (n₂ : EuclideanSpace ℝ (Fin 2)) (c₂ : ℝ) :
    seamIntersection n₁ c₁ n₂ c₂ 0 = (n₁ 1 * c₂ - n₂ 1 * c₁) / lineDet n₁ n₂ := by rfl

/-- First coordinate of `seamIntersection`. -/
@[simp, grind =] theorem seamIntersection_one (n₁ : EuclideanSpace ℝ (Fin 2)) (c₁ : ℝ)
    (n₂ : EuclideanSpace ℝ (Fin 2)) (c₂ : ℝ) :
    seamIntersection n₁ c₁ n₂ c₂ 1 = (n₂ 0 * c₁ - n₁ 0 * c₂) / lineDet n₁ n₂ := by rfl

/-- When `lineDet n₁ n₂ ≠ 0`, `stdLine n₁ c₁` and `stdLine n₂ c₂` intersect in the unique point
`seamIntersection n₁ c₁ n₂ c₂`. -/
theorem mem_stdLine_inter_iff {n₁ n₂ : EuclideanSpace ℝ (Fin 2)} (hdet : lineDet n₁ n₂ ≠ 0)
    (c₁ c₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ stdLine n₁ c₁ ∩ stdLine n₂ c₂ ↔ p = seamIntersection n₁ c₁ n₂ c₂ := by
  rw [mem_inter_iff, mem_stdLine_iff, mem_stdLine_iff, inner_fin_two_triple, inner_fin_two_triple]
  constructor
  · rintro ⟨h1, h2⟩
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, seamIntersection_zero,
        seamIntersection_one] <;>
      rw [eq_div_iff hdet, lineDet_def]
    · linear_combination n₂ 1 * h1 - n₁ 1 * h2
    · linear_combination -n₂ 0 * h1 + n₁ 0 * h2
  · rintro rfl
    have hinv := mul_inv_cancel₀ hdet
    simp only [seamIntersection_zero, seamIntersection_one, div_eq_mul_inv]
    constructor
    · have hnum : n₁ 0 * (n₁ 1 * c₂ - n₂ 1 * c₁) + n₁ 1 * (n₂ 0 * c₁ - n₁ 0 * c₂) =
          -(lineDet n₁ n₂ * c₁) := by rw [lineDet_def]; ring
      linear_combination -c₁ * hinv + hnum * (lineDet n₁ n₂)⁻¹
    · have hnum : n₂ 0 * (n₁ 1 * c₂ - n₂ 1 * c₁) + n₂ 1 * (n₂ 0 * c₁ - n₁ 0 * c₂) =
          -(lineDet n₁ n₂ * c₂) := by rw [lineDet_def]; ring
      linear_combination -c₂ * hinv + hnum * (lineDet n₁ n₂)⁻¹

/-- Elimination identity for the second coordinate of `seamIntersection` when `n₁ 1 ≠ 0` and
`lineDet n₁ n₂ ≠ 0`. -/
theorem seamIntersection_snd_eq {n₁ n₂ : EuclideanSpace ℝ (Fin 2)} (hdet : lineDet n₁ n₂ ≠ 0)
    (hb₁ : n₁ 1 ≠ 0) (c₁ c₂ : ℝ) :
    seamIntersection n₁ c₁ n₂ c₂ 1 = (-n₁ 0 * seamIntersection n₁ c₁ n₂ c₂ 0 - c₁) / n₁ 1 := by
  have hmem := ((mem_stdLine_inter_iff hdet c₁ c₂ (seamIntersection n₁ c₁ n₂ c₂)).mpr rfl).1
  rw [mem_stdLine_iff, inner_fin_two_triple] at hmem; rw [eq_div_iff hb₁]; linarith

/-- Signed evaluation `⟪n₃, seamIntersection n₁ c₁ n₂ c₂⟫ + c₃` at the `(1, 2)` seam intersection.
-/
noncomputable def signedTripleEval (n₁ : EuclideanSpace ℝ (Fin 2)) (c₁ : ℝ)
    (n₂ : EuclideanSpace ℝ (Fin 2)) (c₂ : ℝ) (n₃ : EuclideanSpace ℝ (Fin 2)) (c₃ : ℝ) : ℝ :=
  ⟪n₃, seamIntersection n₁ c₁ n₂ c₂⟫ + c₃

/-- Definitional expansion of `signedTripleEval`. -/
theorem signedTripleEval_def (n₁ : EuclideanSpace ℝ (Fin 2)) (c₁ : ℝ)
    (n₂ : EuclideanSpace ℝ (Fin 2)) (c₂ : ℝ) (n₃ : EuclideanSpace ℝ (Fin 2)) (c₃ : ℝ) :
    signedTripleEval n₁ c₁ n₂ c₂ n₃ c₃ = ⟪n₃, seamIntersection n₁ c₁ n₂ c₂⟫ + c₃ := by rfl

/-- Unsigned distance parameter `|signedTripleEval n₁ c₁ n₂ c₂ n₃ c₃|` from the `(1, 2)` seam
intersection to seam `3`. -/
noncomputable def tripleSeamDist (n₁ : EuclideanSpace ℝ (Fin 2)) (c₁ : ℝ)
    (n₂ : EuclideanSpace ℝ (Fin 2)) (c₂ : ℝ) (n₃ : EuclideanSpace ℝ (Fin 2)) (c₃ : ℝ) : ℝ :=
  |signedTripleEval n₁ c₁ n₂ c₂ n₃ c₃|

/-- Definitional expansion of `tripleSeamDist`. -/
theorem tripleSeamDist_def (n₁ : EuclideanSpace ℝ (Fin 2)) (c₁ : ℝ)
    (n₂ : EuclideanSpace ℝ (Fin 2)) (c₂ : ℝ) (n₃ : EuclideanSpace ℝ (Fin 2)) (c₃ : ℝ) :
    tripleSeamDist n₁ c₁ n₂ c₂ n₃ c₃ = |signedTripleEval n₁ c₁ n₂ c₂ n₃ c₃| := by rfl

/-- Evaluation of `tripleSeamDist`. -/
@[simp, grind =] theorem tripleSeamDist_apply (n₁ : EuclideanSpace ℝ (Fin 2)) (c₁ : ℝ)
    (n₂ : EuclideanSpace ℝ (Fin 2)) (c₂ : ℝ) (n₃ : EuclideanSpace ℝ (Fin 2)) (c₃ : ℝ) :
    tripleSeamDist n₁ c₁ n₂ c₂ n₃ c₃ = |signedTripleEval n₁ c₁ n₂ c₂ n₃ c₃| := by rfl

/-- Exact linear-combination identity expressing `signedTripleEval` in `(c₁, c₂, c₃)`. -/
theorem signedTripleEval_eq_linear_comb (n₁ n₂ : EuclideanSpace ℝ (Fin 2))
    (c₁ c₂ : ℝ) (n₃ : EuclideanSpace ℝ (Fin 2)) (c₃ : ℝ) :
    signedTripleEval n₁ c₁ n₂ c₂ n₃ c₃ =
      (lineDet n₂ n₃ / lineDet n₁ n₂) * c₁ + (lineDet n₃ n₁ / lineDet n₁ n₂) * c₂ + c₃ := by
  rw [signedTripleEval_def, inner_fin_two_triple, seamIntersection_zero, seamIntersection_one,
    lineDet_def n₂ n₃, lineDet_def n₃ n₁]; ring

/-- On the positive half-space `0 ≤ signedTripleEval`, `tripleSeamDist = signedTripleEval`. -/
theorem tripleSeamDist_of_nonneg {n₁ : EuclideanSpace ℝ (Fin 2)} {c₁ : ℝ}
    {n₂ : EuclideanSpace ℝ (Fin 2)} {c₂ : ℝ} {n₃ : EuclideanSpace ℝ (Fin 2)} {c₃ : ℝ}
    (h : 0 ≤ signedTripleEval n₁ c₁ n₂ c₂ n₃ c₃) :
    tripleSeamDist n₁ c₁ n₂ c₂ n₃ c₃ = signedTripleEval n₁ c₁ n₂ c₂ n₃ c₃ := by
  rw [tripleSeamDist_def, abs_of_nonneg h]

/-- On the negative half-space `signedTripleEval ≤ 0`, `tripleSeamDist = -signedTripleEval`. -/
theorem tripleSeamDist_of_nonpos {n₁ : EuclideanSpace ℝ (Fin 2)} {c₁ : ℝ}
    {n₂ : EuclideanSpace ℝ (Fin 2)} {c₂ : ℝ} {n₃ : EuclideanSpace ℝ (Fin 2)} {c₃ : ℝ}
    (h : signedTripleEval n₁ c₁ n₂ c₂ n₃ c₃ ≤ 0) :
    tripleSeamDist n₁ c₁ n₂ c₂ n₃ c₃ = -signedTripleEval n₁ c₁ n₂ c₂ n₃ c₃ := by
  rw [tripleSeamDist_def, abs_of_nonpos h]

/-- Exact support half-width `(wl / 2) * ((|lineDet n₂ n₃| + |lineDet n₃ n₁|) / |lineDet n₁ n₂|)`
of the `(1, 2)` double-overlap rhombus projected onto `n₃`. -/
noncomputable def rhombusProjHalfWidth (n₁ n₂ n₃ : EuclideanSpace ℝ (Fin 2)) (wl : ℝ) : ℝ :=
  (wl / 2) * ((|lineDet n₂ n₃| + |lineDet n₃ n₁|) / |lineDet n₁ n₂|)

/-- Definitional expansion of `rhombusProjHalfWidth`. -/
theorem rhombusProjHalfWidth_def (n₁ n₂ n₃ : EuclideanSpace ℝ (Fin 2)) (wl : ℝ) :
    rhombusProjHalfWidth n₁ n₂ n₃ wl =
      (wl / 2) * ((|lineDet n₂ n₃| + |lineDet n₃ n₁|) / |lineDet n₁ n₂|) := by rfl

/-- Evaluation of `rhombusProjHalfWidth`. -/
@[simp, grind =] theorem rhombusProjHalfWidth_apply (n₁ n₂ n₃ : EuclideanSpace ℝ (Fin 2)) (wl : ℝ) :
    rhombusProjHalfWidth n₁ n₂ n₃ wl =
      (wl / 2) * ((|lineDet n₂ n₃| + |lineDet n₃ n₁|) / |lineDet n₁ n₂|) := by rfl

private lemma inner_sub_seamIntersection_eq {n₁ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : lineDet n₁ n₂ ≠ 0) (c₁ c₂ : ℝ) (n₃ p : EuclideanSpace ℝ (Fin 2)) :
    ⟪n₃, p - seamIntersection n₁ c₁ n₂ c₂⟫ =
      -(lineDet n₂ n₃ / lineDet n₁ n₂) * (⟪n₁, p⟫ + c₁) +
        -(lineDet n₃ n₁ / lineDet n₁ n₂) * (⟪n₂, p⟫ + c₂) := by
  have hp_inter := ((mem_stdLine_inter_iff hdet c₁ c₂ (seamIntersection n₁ c₁ n₂ c₂)).mpr rfl)
  rw [mem_inter_iff, mem_stdLine_iff, mem_stdLine_iff] at hp_inter
  set q := p - seamIntersection n₁ c₁ n₂ c₂
  have hq1 : ⟪n₁, q⟫ = ⟪n₁, p⟫ + c₁ := by dsimp [q]; rw [inner_sub_right]; linarith [hp_inter.1]
  have hq2 : ⟪n₂, q⟫ = ⟪n₂, p⟫ + c₂ := by dsimp [q]; rw [inner_sub_right]; linarith [hp_inter.2]
  rw [← hq1, ← hq2, div_eq_mul_inv, div_eq_mul_inv]
  have hcramer : lineDet n₁ n₂ * ⟪n₃, q⟫ =
      -lineDet n₂ n₃ * ⟪n₁, q⟫ - lineDet n₃ n₁ * ⟪n₂, q⟫ := by
    rw [inner_fin_two_triple, inner_fin_two_triple, inner_fin_two_triple,
      lineDet_def, lineDet_def, lineDet_def]
    ring
  have hinv := mul_inv_cancel₀ hdet
  linear_combination (lineDet n₁ n₂)⁻¹ * hcramer - ⟪n₃, q⟫ * hinv

private noncomputable def rhombusOffsetPoint (n₁ : EuclideanSpace ℝ (Fin 2)) (c₁ : ℝ)
    (n₂ : EuclideanSpace ℝ (Fin 2)) (c₂ : ℝ) (u₁ u₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  seamIntersection n₁ c₁ n₂ c₂ +
    !₂[(n₂ 1 * u₁ - n₁ 1 * u₂) / lineDet n₁ n₂, (-n₂ 0 * u₁ + n₁ 0 * u₂) / lineDet n₁ n₂]

private lemma eval_rhombusOffsetPoint {n₁ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : lineDet n₁ n₂ ≠ 0) (c₁ c₂ u₁ u₂ : ℝ) :
    ⟪n₁, rhombusOffsetPoint n₁ c₁ n₂ c₂ u₁ u₂⟫ + c₁ = u₁ ∧
      ⟪n₂, rhombusOffsetPoint n₁ c₁ n₂ c₂ u₁ u₂⟫ + c₂ = u₂ := by
  have hp_inter := ((mem_stdLine_inter_iff hdet c₁ c₂ (seamIntersection n₁ c₁ n₂ c₂)).mpr rfl)
  rw [mem_inter_iff, mem_stdLine_iff, mem_stdLine_iff] at hp_inter
  dsimp [rhombusOffsetPoint]; rw [inner_add_right, inner_add_right]
  have hinv := mul_inv_cancel₀ hdet
  have hd1 : ⟪n₁, !₂[(n₂ 1 * u₁ - n₁ 1 * u₂) / lineDet n₁ n₂,
      (-n₂ 0 * u₁ + n₁ 0 * u₂) / lineDet n₁ n₂]⟫ = u₁ := by
    rw [inner_fin_two_triple]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv]
    have hnum : n₁ 0 * (n₂ 1 * u₁ - n₁ 1 * u₂) + n₁ 1 * (-n₂ 0 * u₁ + n₁ 0 * u₂) =
        lineDet n₁ n₂ * u₁ := by rw [lineDet_def]; ring
    linear_combination u₁ * hinv + hnum * (lineDet n₁ n₂)⁻¹
  have hd2 : ⟪n₂, !₂[(n₂ 1 * u₁ - n₁ 1 * u₂) / lineDet n₁ n₂,
      (-n₂ 0 * u₁ + n₁ 0 * u₂) / lineDet n₁ n₂]⟫ = u₂ := by
    rw [inner_fin_two_triple]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv]
    have hnum : n₂ 0 * (n₂ 1 * u₁ - n₁ 1 * u₂) + n₂ 1 * (-n₂ 0 * u₁ + n₁ 0 * u₂) =
        lineDet n₁ n₂ * u₂ := by rw [lineDet_def]; ring
    linear_combination u₂ * hinv + hnum * (lineDet n₁ n₂)⁻¹
  exact ⟨by linarith [hp_inter.1], by linarith [hp_inter.2]⟩

private lemma exists_rhombus_ray_point {n₁ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : lineDet n₁ n₂ ≠ 0) (c₁ c₂ : ℝ) (n₃ : EuclideanSpace ℝ (Fin 2)) (wl t : ℝ) :
    ∃ p₀ : EuclideanSpace ℝ (Fin 2),
      |⟪n₁, p₀⟫ + c₁| = |t| * |wl / 2| ∧ |⟪n₂, p₀⟫ + c₂| = |t| * |wl / 2| ∧
      ⟪n₃, p₀ - seamIntersection n₁ c₁ n₂ c₂⟫ = t * rhombusProjHalfWidth n₁ n₂ n₃ wl := by
  set α₁ : ℝ := -(lineDet n₂ n₃ / lineDet n₁ n₂)
  set α₂ : ℝ := -(lineDet n₃ n₁ / lineDet n₁ n₂)
  set s₁ : ℝ := if 0 ≤ α₁ then 1 else -1
  set s₂ : ℝ := if 0 ≤ α₂ then 1 else -1
  have hs₁_abs : |s₁| = 1 := by dsimp [s₁]; split_ifs <;> norm_num
  have hs₂_abs : |s₂| = 1 := by dsimp [s₂]; split_ifs <;> norm_num
  have hs₁_mul : α₁ * s₁ = |α₁| := by
    dsimp [s₁]; split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · push Not at h; rw [mul_neg_one, abs_of_neg h]
  have hs₂_mul : α₂ * s₂ = |α₂| := by
    dsimp [s₂]; split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · push Not at h; rw [mul_neg_one, abs_of_neg h]
  refine ⟨rhombusOffsetPoint n₁ c₁ n₂ c₂ (t * s₁ * (wl / 2)) (t * s₂ * (wl / 2)), ?_⟩
  obtain ⟨hu₁, hu₂⟩ := eval_rhombusOffsetPoint hdet c₁ c₂ (t * s₁ * (wl / 2)) (t * s₂ * (wl / 2))
  refine ⟨by rw [hu₁, abs_mul, abs_mul, hs₁_abs, mul_one],
    by rw [hu₂, abs_mul, abs_mul, hs₂_abs, mul_one], ?_⟩
  rw [inner_sub_seamIntersection_eq hdet c₁ c₂ n₃, hu₁, hu₂, rhombusProjHalfWidth_def]
  have hrw : (|lineDet n₂ n₃| + |lineDet n₃ n₁|) / |lineDet n₁ n₂| = |α₁| + |α₂| := by
    dsimp [α₁, α₂]; rw [abs_neg, abs_neg, abs_div, abs_div, add_div]
  rw [hrw]
  change α₁ * (t * s₁ * (wl / 2)) + α₂ * (t * s₂ * (wl / 2)) = t * ((wl / 2) * (|α₁| + |α₂|))
  rw [show α₁ * (t * s₁ * (wl / 2)) + α₂ * (t * s₂ * (wl / 2)) =
    t * ((wl / 2) * (α₁ * s₁ + α₂ * s₂)) by ring, hs₁_mul, hs₂_mul]

/-- `rhombusProjHalfWidth n₁ n₂ n₃ wl` is the exact maximum of `|⟪n₃, p - p₁₂⟫|` over the
closed double-overlap rhombus `closedOverlapStrip n₁ c₁ wl ∩ closedOverlapStrip n₂ c₂ wl`. -/
theorem isGreatest_abs_inner_rhombus {n₁ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : lineDet n₁ n₂ ≠ 0) (c₁ c₂ : ℝ) (n₃ : EuclideanSpace ℝ (Fin 2))
    {wl : ℝ} (hwl : 0 ≤ wl) :
    IsGreatest
      ((fun p ↦ |⟪n₃, p - seamIntersection n₁ c₁ n₂ c₂⟫|) ''
        (closedOverlapStrip n₁ c₁ wl ∩ closedOverlapStrip n₂ c₂ wl))
      (rhombusProjHalfWidth n₁ n₂ n₃ wl) := by
  have hnonneg : 0 ≤ rhombusProjHalfWidth n₁ n₂ n₃ wl := by
    rw [rhombusProjHalfWidth_def]; positivity
  refine ⟨?_, ?_⟩
  · obtain ⟨p₀, h1, h2, h3⟩ := exists_rhombus_ray_point hdet c₁ c₂ n₃ wl 1
    refine ⟨p₀, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_closedOverlapStrip_iff, h1, abs_one, one_mul, abs_of_nonneg (by linarith)]
    · rw [mem_closedOverlapStrip_iff, h2, abs_one, one_mul, abs_of_nonneg (by linarith)]
    · dsimp only; rw [h3, one_mul, abs_of_nonneg hnonneg]
  · rintro _ ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
    dsimp only; rw [mem_closedOverlapStrip_iff] at hp₁ hp₂
    set α₁ : ℝ := -(lineDet n₂ n₃ / lineDet n₁ n₂)
    set α₂ : ℝ := -(lineDet n₃ n₁ / lineDet n₁ n₂)
    rw [inner_sub_seamIntersection_eq hdet c₁ c₂ n₃ p, rhombusProjHalfWidth_def]
    have hrw : (|lineDet n₂ n₃| + |lineDet n₃ n₁|) / |lineDet n₁ n₂| = |α₁| + |α₂| := by
      dsimp [α₁, α₂]; rw [abs_neg, abs_neg, abs_div, abs_div, add_div]
    rw [hrw]
    change |α₁ * (⟪n₁, p⟫ + c₁) + α₂ * (⟪n₂, p⟫ + c₂)| ≤ (wl / 2) * (|α₁| + |α₂|)
    calc |α₁ * (⟪n₁, p⟫ + c₁) + α₂ * (⟪n₂, p⟫ + c₂)|
        ≤ |α₁ * (⟪n₁, p⟫ + c₁)| + |α₂ * (⟪n₂, p⟫ + c₂)| := abs_add_le _ _
      _ = |α₁| * |⟪n₁, p⟫ + c₁| + |α₂| * |⟪n₂, p⟫ + c₂| := by rw [abs_mul, abs_mul]
      _ ≤ |α₁| * (wl / 2) + |α₂| * (wl / 2) := by gcongr
      _ = (wl / 2) * (|α₁| + |α₂|) := by ring

/-- Sharp repaired triple-overlap minimum distance `rhombusProjHalfWidth n₁ n₂ n₃ wl + wl / 2`. -/
noncomputable def repairedTripleMinDist (n₁ n₂ n₃ : EuclideanSpace ℝ (Fin 2)) (wl : ℝ) : ℝ :=
  rhombusProjHalfWidth n₁ n₂ n₃ wl + wl / 2

/-- Definitional expansion of `repairedTripleMinDist`. -/
theorem repairedTripleMinDist_def (n₁ n₂ n₃ : EuclideanSpace ℝ (Fin 2)) (wl : ℝ) :
    repairedTripleMinDist n₁ n₂ n₃ wl = rhombusProjHalfWidth n₁ n₂ n₃ wl + wl / 2 := by rfl

/-- Evaluation of `repairedTripleMinDist`. -/
@[simp, grind =] theorem repairedTripleMinDist_apply (n₁ n₂ n₃ : EuclideanSpace ℝ (Fin 2))
    (wl : ℝ) : repairedTripleMinDist n₁ n₂ n₃ wl =
      (wl / 2) * ((|lineDet n₂ n₃| + |lineDet n₃ n₁|) / |lineDet n₁ n₂|) + wl / 2 := by rfl

/-- Sharp open triple-overlap avoidance theorem: for pairwise non-parallel `n₁, n₂, n₃` and
`wl > 0`, the three open overlap strips have empty triple intersection iff
`repairedTripleMinDist n₁ n₂ n₃ wl ≤ tripleSeamDist n₁ c₁ n₂ c₂ n₃ c₃`. -/
theorem openOverlapStrip_triple_inter_eq_empty_iff {n₁ n₂ n₃ : EuclideanSpace ℝ (Fin 2)}
    (h12 : lineDet n₁ n₂ ≠ 0) (h23 : lineDet n₂ n₃ ≠ 0) (h31 : lineDet n₃ n₁ ≠ 0)
    (c₁ c₂ c₃ : ℝ) {wl : ℝ} (hwl : 0 < wl) :
    openOverlapStrip n₁ c₁ wl ∩ openOverlapStrip n₂ c₂ wl ∩ openOverlapStrip n₃ c₃ wl = ∅ ↔
      repairedTripleMinDist n₁ n₂ n₃ wl ≤ tripleSeamDist n₁ c₁ n₂ c₂ n₃ c₃ := by
  have hwl2 : 0 < wl / 2 := half_pos hwl
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hempty
    by_contra hlt; push Not at hlt
    set S : ℝ := signedTripleEval n₁ c₁ n₂ c₂ n₃ c₃
    set M : ℝ := rhombusProjHalfWidth n₁ n₂ n₃ wl
    have hM_nonneg : 0 ≤ M := by dsimp [M]; rw [rhombusProjHalfWidth_def]; positivity
    have hdenom_pos : 0 < M + wl / 2 := by linarith
    rw [repairedTripleMinDist_def, tripleSeamDist_def] at hlt
    set t : ℝ := -S / (M + wl / 2)
    have ht_lt : |t| < 1 := by
      dsimp [t]; rw [abs_div, abs_neg, abs_of_pos hdenom_pos, div_lt_one hdenom_pos]; exact hlt
    obtain ⟨p₀, hu₁, hu₂, hproj⟩ := exists_rhombus_ray_point h12 c₁ c₂ n₃ wl t
    refine hempty p₀ ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_openOverlapStrip_iff, hu₁, abs_of_pos hwl2]; nlinarith
    · rw [mem_openOverlapStrip_iff, hu₂, abs_of_pos hwl2]; nlinarith
    · have hf_pos : 0 < (wl / 2) / (M + wl / 2) := div_pos hwl2 hdenom_pos
      rw [mem_openOverlapStrip_iff,
        show ⟪n₃, p₀⟫ + c₃ = S + ⟪n₃, p₀ - seamIntersection n₁ c₁ n₂ c₂⟫ by
          dsimp [S]; rw [signedTripleEval_def, inner_sub_right]; ring,
        hproj, show S + t * M = S * ((wl / 2) / (M + wl / 2)) by dsimp [t]; field_simp; ring,
        abs_mul, abs_of_pos hf_pos]
      have hlt' := mul_lt_mul_of_pos_right hlt hf_pos
      rwa [mul_div_cancel₀ (wl / 2) hdenom_pos.ne'] at hlt'
  · intro hle p ⟨⟨hp₁, hp₂⟩, hp₃⟩
    rw [mem_openOverlapStrip_iff] at hp₁ hp₂ hp₃
    set α₁ : ℝ := -(lineDet n₂ n₃ / lineDet n₁ n₂)
    set α₂ : ℝ := -(lineDet n₃ n₁ / lineDet n₁ n₂)
    have hproj : |⟪n₃, p - seamIntersection n₁ c₁ n₂ c₂⟫| < rhombusProjHalfWidth n₁ n₂ n₃ wl := by
      rw [inner_sub_seamIntersection_eq h12 c₁ c₂ n₃ p, rhombusProjHalfWidth_def]
      have hrw : (|lineDet n₂ n₃| + |lineDet n₃ n₁|) / |lineDet n₁ n₂| = |α₁| + |α₂| := by
        dsimp [α₁, α₂]; rw [abs_neg, abs_neg, abs_div, abs_div, add_div]
      rw [hrw]
      change |α₁ * (⟪n₁, p⟫ + c₁) + α₂ * (⟪n₂, p⟫ + c₂)| < (wl / 2) * (|α₁| + |α₂|)
      have h1 := mul_lt_mul_of_pos_left hp₁ (abs_pos.mpr (neg_ne_zero.mpr (div_ne_zero h23 h12)))
      have h2 := mul_lt_mul_of_pos_left hp₂ (abs_pos.mpr (neg_ne_zero.mpr (div_ne_zero h31 h12)))
      calc |α₁ * (⟪n₁, p⟫ + c₁) + α₂ * (⟪n₂, p⟫ + c₂)|
          ≤ |α₁ * (⟪n₁, p⟫ + c₁)| + |α₂ * (⟪n₂, p⟫ + c₂)| := abs_add_le _ _
        _ = |α₁| * |⟪n₁, p⟫ + c₁| + |α₂| * |⟪n₂, p⟫ + c₂| := by rw [abs_mul, abs_mul]
        _ < |α₁| * (wl / 2) + |α₂| * (wl / 2) := add_lt_add h1 h2
        _ = (wl / 2) * (|α₁| + |α₂|) := by ring
    have htri := abs_sub (⟪n₃, p⟫ + c₃) ⟪n₃, p - seamIntersection n₁ c₁ n₂ c₂⟫
    rw [show (⟪n₃, p⟫ + c₃) - ⟪n₃, p - seamIntersection n₁ c₁ n₂ c₂⟫ =
      signedTripleEval n₁ c₁ n₂ c₂ n₃ c₃ by rw [signedTripleEval_def, inner_sub_right]; ring,
      ← tripleSeamDist_def] at htri
    rw [repairedTripleMinDist_def] at hle; linarith

/-- Sharp closed triple-overlap avoidance theorem: for `lineDet n₁ n₂ ≠ 0` and `wl > 0`, the three
closed overlap strips have empty triple intersection iff
`repairedTripleMinDist n₁ n₂ n₃ wl < tripleSeamDist n₁ c₁ n₂ c₂ n₃ c₃`. -/
theorem closedOverlapStrip_triple_inter_eq_empty_iff {n₁ n₂ n₃ : EuclideanSpace ℝ (Fin 2)}
    (h12 : lineDet n₁ n₂ ≠ 0) (c₁ c₂ c₃ : ℝ) {wl : ℝ} (hwl : 0 < wl) :
    closedOverlapStrip n₁ c₁ wl ∩ closedOverlapStrip n₂ c₂ wl ∩ closedOverlapStrip n₃ c₃ wl = ∅ ↔
      repairedTripleMinDist n₁ n₂ n₃ wl < tripleSeamDist n₁ c₁ n₂ c₂ n₃ c₃ := by
  have hwl2 : 0 < wl / 2 := half_pos hwl
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hempty
    by_contra hle; push Not at hle
    set S : ℝ := signedTripleEval n₁ c₁ n₂ c₂ n₃ c₃
    set M : ℝ := rhombusProjHalfWidth n₁ n₂ n₃ wl
    have hM_nonneg : 0 ≤ M := by dsimp [M]; rw [rhombusProjHalfWidth_def]; positivity
    have hdenom_pos : 0 < M + wl / 2 := by linarith
    rw [repairedTripleMinDist_def, tripleSeamDist_def] at hle
    set t : ℝ := -S / (M + wl / 2)
    have ht_le : |t| ≤ 1 := by
      dsimp [t]; rw [abs_div, abs_neg, abs_of_pos hdenom_pos, div_le_one hdenom_pos]; exact hle
    obtain ⟨p₀, hu₁, hu₂, hproj⟩ := exists_rhombus_ray_point h12 c₁ c₂ n₃ wl t
    refine hempty p₀ ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_closedOverlapStrip_iff, hu₁, abs_of_pos hwl2]; nlinarith
    · rw [mem_closedOverlapStrip_iff, hu₂, abs_of_pos hwl2]; nlinarith
    · have hf_pos : 0 < (wl / 2) / (M + wl / 2) := div_pos hwl2 hdenom_pos
      rw [mem_closedOverlapStrip_iff,
        show ⟪n₃, p₀⟫ + c₃ = S + ⟪n₃, p₀ - seamIntersection n₁ c₁ n₂ c₂⟫ by
          dsimp [S]; rw [signedTripleEval_def, inner_sub_right]; ring,
        hproj, show S + t * M = S * ((wl / 2) / (M + wl / 2)) by dsimp [t]; field_simp; ring,
        abs_mul, abs_of_pos hf_pos]
      have hle' := mul_le_mul_of_nonneg_right hle hf_pos.le
      rwa [mul_div_cancel₀ (wl / 2) hdenom_pos.ne'] at hle'
  · intro hlt p ⟨⟨hp₁, hp₂⟩, hp₃⟩
    have hmax := (isGreatest_abs_inner_rhombus h12 c₁ c₂ n₃ hwl.le).2 ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
    rw [mem_closedOverlapStrip_iff] at hp₃
    have htri := abs_sub (⟪n₃, p⟫ + c₃) ⟪n₃, p - seamIntersection n₁ c₁ n₂ c₂⟫
    rw [show (⟪n₃, p⟫ + c₃) - ⟪n₃, p - seamIntersection n₁ c₁ n₂ c₂⟫ =
      signedTripleEval n₁ c₁ n₂ c₂ n₃ c₃ by rw [signedTripleEval_def, inner_sub_right]; ring,
      ← tripleSeamDist_def] at htri
    rw [repairedTripleMinDist_def] at hlt; linarith

/-- Symmetric determinant form of the repaired triple-overlap inequality. -/
theorem repairedTripleMinDist_le_tripleSeamDist_iff_symm {n₁ n₂ n₃ : EuclideanSpace ℝ (Fin 2)}
    (h12 : lineDet n₁ n₂ ≠ 0) (c₁ c₂ c₃ wl : ℝ) :
    repairedTripleMinDist n₁ n₂ n₃ wl ≤ tripleSeamDist n₁ c₁ n₂ c₂ n₃ c₃ ↔
      (wl / 2) * (|lineDet n₂ n₃| + |lineDet n₃ n₁| + |lineDet n₁ n₂|) ≤
        |lineDet n₂ n₃ * c₁ + lineDet n₃ n₁ * c₂ + lineDet n₁ n₂ * c₃| := by
  have habs_pos : 0 < |lineDet n₁ n₂| := abs_pos.mpr h12
  rw [repairedTripleMinDist_apply, tripleSeamDist_def, signedTripleEval_eq_linear_comb]
  have hlhs :
      ((wl / 2) * ((|lineDet n₂ n₃| + |lineDet n₃ n₁|) / |lineDet n₁ n₂|) + wl / 2) *
        |lineDet n₁ n₂| =
        (wl / 2) * (|lineDet n₂ n₃| + |lineDet n₃ n₁| + |lineDet n₁ n₂|) := by
    field_simp [habs_pos.ne']
  have hrhs :
      |(lineDet n₂ n₃ / lineDet n₁ n₂) * c₁ + (lineDet n₃ n₁ / lineDet n₁ n₂) * c₂ + c₃| *
        |lineDet n₁ n₂| =
        |lineDet n₂ n₃ * c₁ + lineDet n₃ n₁ * c₂ + lineDet n₁ n₂ * c₃| := by
    rw [← abs_mul]; congr 1; field_simp [h12]
  rw [← mul_le_mul_iff_left₀ habs_pos, hlhs, hrhs]

/-- Cyclic invariance `(12)3 ↔ (23)1` of the repaired triple-overlap inequality. -/
theorem repairedTripleMinDist_cyclic_231 {n₁ n₂ n₃ : EuclideanSpace ℝ (Fin 2)}
    (h12 : lineDet n₁ n₂ ≠ 0) (h23 : lineDet n₂ n₃ ≠ 0) (c₁ c₂ c₃ wl : ℝ) :
    repairedTripleMinDist n₁ n₂ n₃ wl ≤ tripleSeamDist n₁ c₁ n₂ c₂ n₃ c₃ ↔
      repairedTripleMinDist n₂ n₃ n₁ wl ≤ tripleSeamDist n₂ c₂ n₃ c₃ n₁ c₁ := by
  rw [repairedTripleMinDist_le_tripleSeamDist_iff_symm h12,
    repairedTripleMinDist_le_tripleSeamDist_iff_symm h23,
    show |lineDet n₂ n₃| + |lineDet n₃ n₁| + |lineDet n₁ n₂| =
      |lineDet n₃ n₁| + |lineDet n₁ n₂| + |lineDet n₂ n₃| by ring,
    show lineDet n₂ n₃ * c₁ + lineDet n₃ n₁ * c₂ + lineDet n₁ n₂ * c₃ =
      lineDet n₃ n₁ * c₂ + lineDet n₁ n₂ * c₃ + lineDet n₂ n₃ * c₁ by ring]

/-- Cyclic invariance `(12)3 ↔ (31)2` of the repaired triple-overlap inequality. -/
theorem repairedTripleMinDist_cyclic_312 {n₁ n₂ n₃ : EuclideanSpace ℝ (Fin 2)}
    (h12 : lineDet n₁ n₂ ≠ 0) (h31 : lineDet n₃ n₁ ≠ 0) (c₁ c₂ c₃ wl : ℝ) :
    repairedTripleMinDist n₁ n₂ n₃ wl ≤ tripleSeamDist n₁ c₁ n₂ c₂ n₃ c₃ ↔
      repairedTripleMinDist n₃ n₁ n₂ wl ≤ tripleSeamDist n₃ c₃ n₁ c₁ n₂ c₂ := by
  rw [repairedTripleMinDist_le_tripleSeamDist_iff_symm h12,
    repairedTripleMinDist_le_tripleSeamDist_iff_symm h31,
    show |lineDet n₂ n₃| + |lineDet n₃ n₁| + |lineDet n₁ n₂| =
      |lineDet n₁ n₂| + |lineDet n₂ n₃| + |lineDet n₃ n₁| by ring,
    show lineDet n₂ n₃ * c₁ + lineDet n₃ n₁ * c₂ + lineDet n₁ n₂ * c₃ =
      lineDet n₁ n₂ * c₃ + lineDet n₂ n₃ * c₁ + lineDet n₃ n₁ * c₂ by ring]

/-- Acute interior angle `Real.arccos |⟪n₁, n₂⟫| ∈ [0, π / 2]` between lines with normals `n₁, n₂`.
-/
noncomputable def acuteInteriorAngle (n₁ n₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arccos |⟪n₁, n₂⟫|

/-- Definitional expansion of `acuteInteriorAngle`. -/
theorem acuteInteriorAngle_def (n₁ n₂ : EuclideanSpace ℝ (Fin 2)) :
    acuteInteriorAngle n₁ n₂ = Real.arccos |⟪n₁, n₂⟫| := by rfl

/-- Major diagonal vector of the `(1, 2)` overlap rhombus bisecting the acute interior angle. -/
noncomputable def rhombusAcuteDiagVec (n₁ n₂ : EuclideanSpace ℝ (Fin 2)) (wl : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let s : ℝ := if 0 ≤ ⟪n₁, n₂⟫ then 1 else -1
  (-wl / lineDet n₁ (s • n₂)) • perpVec (n₁ + s • n₂)

/-- Definitional expansion of `rhombusAcuteDiagVec`. -/
theorem rhombusAcuteDiagVec_def (n₁ n₂ : EuclideanSpace ℝ (Fin 2)) (wl : ℝ) :
    rhombusAcuteDiagVec n₁ n₂ wl =
      (let s : ℝ := if 0 ≤ ⟪n₁, n₂⟫ then 1 else -1
      (-wl / lineDet n₁ (s • n₂)) • perpVec (n₁ + s • n₂)) := by rfl

/-- For non-parallel unit normals `n₁, n₂` and `0 ≤ wl`, `rhombusAcuteDiagVec n₁ n₂ wl` has
Euclidean norm `wl / Real.sin (acuteInteriorAngle n₁ n₂ / 2)`. -/
theorem norm_rhombusAcuteDiagVec {n₁ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (hdet : lineDet n₁ n₂ ≠ 0) {wl : ℝ} (hwl : 0 ≤ wl) :
    ‖rhombusAcuteDiagVec n₁ n₂ wl‖ = wl / Real.sin (acuteInteriorAngle n₁ n₂ / 2) := by
  set d12 : ℝ := ⟪n₁, n₂⟫
  set s : ℝ := if 0 ≤ d12 then 1 else -1
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_dot : ⟪n₁, s • n₂⟫ = |d12| := by
    rw [inner_smul_right]; dsimp [s]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [neg_one_mul, abs_of_neg h]
  have hdet_s : |lineDet n₁ (s • n₂)| = |lineDet n₁ n₂| := by
    rw [show lineDet n₁ (s • n₂) = s * lineDet n₁ n₂ by rw [lineDet_def, lineDet_def]; simp; ring,
      abs_mul, hs_abs, one_mul]
  have hlag : lineDet n₁ n₂ ^ 2 = 1 - |d12| ^ 2 := by
    have h := lineDet_sq_add_inner_sq n₁ n₂
    rw [hn₁, hn₂, ← sq_abs d12] at h; linarith
  have habs_lt1 : |d12| < 1 :=
    (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp (by linarith [sq_pos_of_ne_zero hdet])
  set θ := acuteInteriorAngle n₁ n₂
  have hθ_def : θ = Real.arccos |d12| := by dsimp [θ]; rw [acuteInteriorAngle_def]
  have hcosθ : Real.cos θ = |d12| := by
    rw [hθ_def]; exact Real.cos_arccos (by linarith [abs_nonneg d12]) habs_lt1.le
  have hθ_nonneg : 0 ≤ θ := hθ_def ▸ Real.arccos_nonneg |d12|
  have hθ_le_pi : θ ≤ Real.pi := hθ_def ▸ Real.arccos_le_pi |d12|
  have hsin_half_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_sq : Real.sin (θ / 2) ^ 2 = (1 - |d12|) / 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hcosθ] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin_pos : 0 < Real.sin (θ / 2) := by
    rcases hsin_half_nonneg.eq_or_lt with h0 | hpos
    · exfalso
      have : 0 < Real.sin (θ / 2) ^ 2 := by rw [hsin_sq]; linarith
      rw [← h0] at this; norm_num at this
    · exact hpos
  have hnorm_sum_sq : ‖n₁ + s • n₂‖ ^ 2 = 2 * (1 + |d12|) := by
    rw [norm_add_sq_real, hn₁, norm_smul, Real.norm_eq_abs, hs_abs, one_mul, hn₂, hs_dot]; ring
  rw [rhombusAcuteDiagVec_def]
  change ‖(-wl / lineDet n₁ (s • n₂)) • perpVec (n₁ + s • n₂)‖ = wl / Real.sin (θ / 2)
  rw [norm_smul, norm_perpVec, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hwl, hdet_s]
  refine (sq_eq_sq₀ (by positivity) (div_nonneg hwl hsin_pos.le)).mp ?_
  rw [mul_pow, div_pow, sq_abs, hnorm_sum_sq, hlag, div_mul_eq_mul_div, div_pow, hsin_sq,
    show 1 - |d12| ^ 2 = (1 - |d12|) * (1 + |d12|) by ring]
  have h1m : 1 - |d12| ≠ 0 := by linarith
  have h1p : 1 + |d12| ≠ 0 := by linarith [abs_nonneg d12]
  field_simp

/-- Source minimum-distance threshold `|⟪n₃, rhombusAcuteDiagVec n₁ n₂ wl⟫| - wl / 2`. -/
noncomputable def paperTripleMinDist (n₁ n₂ n₃ : EuclideanSpace ℝ (Fin 2)) (wl : ℝ) : ℝ :=
  |⟪n₃, rhombusAcuteDiagVec n₁ n₂ wl⟫| - wl / 2

/-- Definitional expansion of `paperTripleMinDist`. -/
theorem paperTripleMinDist_def (n₁ n₂ n₃ : EuclideanSpace ℝ (Fin 2)) (wl : ℝ) :
    paperTripleMinDist n₁ n₂ n₃ wl = |⟪n₃, rhombusAcuteDiagVec n₁ n₂ wl⟫| - wl / 2 := by rfl

/-- Evaluation of `paperTripleMinDist`. -/
@[simp, grind =] theorem paperTripleMinDist_apply (n₁ n₂ n₃ : EuclideanSpace ℝ (Fin 2)) (wl : ℝ) :
    paperTripleMinDist n₁ n₂ n₃ wl = |⟪n₃, rhombusAcuteDiagVec n₁ n₂ wl⟫| - wl / 2 := by rfl

/-- First rational unit normal `(3 / 5, 4 / 5)` for the triple-overlap counterexamples. -/
noncomputable def errataNormal₁ : EuclideanSpace ℝ (Fin 2) := !₂[3 / 5, 4 / 5]

private lemma errataNormal₁_def : errataNormal₁ = !₂[3 / 5, 4 / 5] := by rfl

/-- Second rational unit normal `(-3 / 5, 4 / 5)` for the triple-overlap counterexamples. -/
noncomputable def errataNormal₂ : EuclideanSpace ℝ (Fin 2) := !₂[-3 / 5, 4 / 5]

private lemma errataNormal₂_def : errataNormal₂ = !₂[-3 / 5, 4 / 5] := by rfl

/-- Third rational unit normal `(7 / 25, 24 / 25)` for the triple-overlap counterexamples. -/
noncomputable def errataNormal₃ : EuclideanSpace ℝ (Fin 2) := !₂[7 / 25, 24 / 25]

private lemma errataNormal₃_def : errataNormal₃ = !₂[7 / 25, 24 / 25] := by rfl

/-- Centered square ply domain `[-2, 2]²` in `EuclideanSpace ℝ (Fin 2)`. -/
def squarePlyRegion : Set (EuclideanSpace ℝ (Fin 2)) := {p | |p 0| ≤ 2 ∧ |p 1| ≤ 2}

/-- Definitional expansion of `squarePlyRegion`. -/
theorem squarePlyRegion_def : squarePlyRegion = {p | |p 0| ≤ 2 ∧ |p 1| ≤ 2} := by rfl

/-- Membership in `squarePlyRegion`. -/
@[simp, grind =] theorem mem_squarePlyRegion_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ squarePlyRegion ↔ |p 0| ≤ 2 ∧ |p 1| ≤ 2 := by rfl

/-- All three normals `errataNormal₁`, `errataNormal₂`, `errataNormal₃` have unit norm, nonzero
coordinates, pairwise nonzero determinants, and positive seam offsets from `O_k = (-2) • n_k`. -/
theorem errataNormals_standing_assumptions :
    ‖errataNormal₁‖ = 1 ∧ ‖errataNormal₂‖ = 1 ∧ ‖errataNormal₃‖ = 1 ∧
      errataNormal₁ 0 ≠ 0 ∧ errataNormal₁ 1 ≠ 0 ∧ errataNormal₂ 0 ≠ 0 ∧ errataNormal₂ 1 ≠ 0 ∧
      errataNormal₃ 0 ≠ 0 ∧ errataNormal₃ 1 ≠ 0 ∧
      lineDet errataNormal₁ errataNormal₂ = 24 / 25 ∧
      lineDet errataNormal₂ errataNormal₃ = -4 / 5 ∧
      lineDet errataNormal₃ errataNormal₁ = -44 / 125 ∧
      seamLineConst ((-2 : ℝ) • errataNormal₁) errataNormal₁ 2 = 0 ∧
      seamLineConst ((-2 : ℝ) • errataNormal₂) errataNormal₂ 2 = 0 ∧
      seamLineConst ((-2 : ℝ) • errataNormal₃) errataNormal₃ 2 = 0 := by
  have hn1 : ‖errataNormal₁‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [norm_sq_fin_two_triple, errataNormal₁_def]; simp; norm_num)
  have hn2 : ‖errataNormal₂‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [norm_sq_fin_two_triple, errataNormal₂_def]; simp; norm_num)
  have hn3 : ‖errataNormal₃‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [norm_sq_fin_two_triple, errataNormal₃_def]; simp; norm_num)
  have hc1 : seamLineConst ((-2 : ℝ) • errataNormal₁) errataNormal₁ 2 = 0 := by
    rw [seamLineConst_def, inner_smul_right, real_inner_self_eq_norm_sq, hn1]; norm_num
  have hc2 : seamLineConst ((-2 : ℝ) • errataNormal₂) errataNormal₂ 2 = 0 := by
    rw [seamLineConst_def, inner_smul_right, real_inner_self_eq_norm_sq, hn2]; norm_num
  have hc3 : seamLineConst ((-2 : ℝ) • errataNormal₃) errataNormal₃ 2 = 0 := by
    rw [seamLineConst_def, inner_smul_right, real_inner_self_eq_norm_sq, hn3]; norm_num
  refine ⟨hn1, hn2, hn3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc1, hc2, hc3⟩ <;>
    simp only [errataNormal₁_def, errataNormal₂_def, errataNormal₃_def, lineDet_def,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

/-- Counterexample to the reversed `≤` inequality direction: at `c₁ = c₂ = c₃ = 0` (`wl = 1 / 5`),
`tripleSeamDist = 0 ≤ repairedTripleMinDist` yet `Metric.ball 0 (1 / 10)` lies inside all three
`openOverlapStrip`s inside `squarePlyRegion`; conversely, at `c₁ = c₂ = 0, c₃ = -2` (`x₃ = 4 > 0`),
all three closed overlap strips are disjoint yet `tripleSeamDist ≤ repairedTripleMinDist` fails. -/
theorem reversed_triple_inequality_counterexample :
    let wl : ℝ := 1 / 5
    tripleSeamDist errataNormal₁ 0 errataNormal₂ 0 errataNormal₃ 0 ≤
        repairedTripleMinDist errataNormal₁ errataNormal₂ errataNormal₃ wl ∧
      (∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 10),
        p ∈ squarePlyRegion ∧ p ∈ openOverlapStrip errataNormal₁ 0 wl ∩
          openOverlapStrip errataNormal₂ 0 wl ∩ openOverlapStrip errataNormal₃ 0 wl) ∧
      closedOverlapStrip errataNormal₁ 0 wl ∩ closedOverlapStrip errataNormal₂ 0 wl ∩
          closedOverlapStrip errataNormal₃ (-2) wl = ∅ ∧
      seamLineConst ((-2 : ℝ) • errataNormal₃) errataNormal₃ 4 = -2 ∧
      ¬ (tripleSeamDist errataNormal₁ 0 errataNormal₂ 0 errataNormal₃ (-2) ≤
          repairedTripleMinDist errataNormal₁ errataNormal₂ errataNormal₃ wl) := by
  intro wl
  obtain ⟨hn1, hn2, hn3, _, _, _, _, _, _, h12, h23, h31, _, _, _⟩ :=
    errataNormals_standing_assumptions
  have h12_ne : lineDet errataNormal₁ errataNormal₂ ≠ 0 := by rw [h12]; norm_num
  have hmin_val : repairedTripleMinDist errataNormal₁ errataNormal₂ errataNormal₃ wl = 11 / 50 := by
    rw [repairedTripleMinDist_apply, h12, h23, h31]; dsimp [wl]; norm_num
  have hdist0 : tripleSeamDist errataNormal₁ 0 errataNormal₂ 0 errataNormal₃ 0 = 0 := by
    rw [tripleSeamDist_def, signedTripleEval_eq_linear_comb]; norm_num
  have hdist2 : tripleSeamDist errataNormal₁ 0 errataNormal₂ 0 errataNormal₃ (-2) = 2 := by
    rw [tripleSeamDist_def, signedTripleEval_eq_linear_comb]; norm_num
  have hball_strip : ∀ {n : EuclideanSpace ℝ (Fin 2)}, ‖n‖ = 1 →
      ∀ {p : EuclideanSpace ℝ (Fin 2)}, ‖p‖ < 1 / 10 → p ∈ openOverlapStrip n 0 wl := by
    intro n hn p hp; rw [mem_openOverlapStrip_iff, add_zero]
    have hle := abs_real_inner_le_norm n p; rw [hn, one_mul] at hle; dsimp [wl]; linarith
  refine ⟨by rw [hdist0, hmin_val]; norm_num, ?_, ?_, ?_, by rw [hdist2, hmin_val]; norm_num⟩
  · intro p hp; rw [Metric.mem_ball, dist_zero_right] at hp
    have hp0 : |p 0| ≤ ‖p‖ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
      (by rw [norm_sq_fin_two_triple, sq_abs]; nlinarith [sq_nonneg (p 1)])
    have hp1 : |p 1| ≤ ‖p‖ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
      (by rw [norm_sq_fin_two_triple, sq_abs]; nlinarith [sq_nonneg (p 0)])
    exact ⟨⟨by linarith, by linarith⟩,
      ⟨⟨hball_strip hn1 hp, hball_strip hn2 hp⟩, hball_strip hn3 hp⟩⟩
  · rw [closedOverlapStrip_triple_inter_eq_empty_iff h12_ne 0 0 (-2) (by dsimp [wl]; norm_num),
      hmin_val, hdist2]; norm_num
  · rw [seamLineConst_def, inner_smul_right, real_inner_self_eq_norm_sq, hn3]; norm_num

/-- Exact rational evaluations of `paperTripleMinDist` on the three cyclic permutations of
`errataNormal₁`, `errataNormal₂`, `errataNormal₃` for `wl ≥ 0`:
`-(1 / 30) * wl`, `(57 / 50) * wl`, and `(9 / 2) * wl`. -/
theorem paperTripleMinDist_errataNormals {wl : ℝ} (hwl : 0 ≤ wl) :
    paperTripleMinDist errataNormal₁ errataNormal₂ errataNormal₃ wl = -(1 / 30) * wl ∧
      paperTripleMinDist errataNormal₂ errataNormal₃ errataNormal₁ wl = (57 / 50) * wl ∧
      paperTripleMinDist errataNormal₃ errataNormal₁ errataNormal₂ wl = (9 / 2) * wl := by
  have hd12 : 0 ≤ ⟪errataNormal₁, errataNormal₂⟫ := by
    rw [inner_fin_two_triple, errataNormal₁_def, errataNormal₂_def]; simp; norm_num
  have hd23 : 0 ≤ ⟪errataNormal₂, errataNormal₃⟫ := by
    rw [inner_fin_two_triple, errataNormal₂_def, errataNormal₃_def]; simp; norm_num
  have hd31 : 0 ≤ ⟪errataNormal₃, errataNormal₁⟫ := by
    rw [inner_fin_two_triple, errataNormal₃_def, errataNormal₁_def]; simp; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [paperTripleMinDist_def, rhombusAcuteDiagVec_def]; simp only [hd12, ↓reduceIte, one_smul]
    rw [inner_smul_right, inner_fin_two_triple, lineDet_def, perpVec_def, errataNormal₁_def,
      errataNormal₂_def, errataNormal₃_def]
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (-wl / (3 / 5 * (4 / 5) - 4 / 5 * (-3 / 5))) *
        (7 / 25 * -(4 / 5 + 4 / 5) + 24 / 25 * (3 / 5 + -3 / 5)) = wl * (7 / 15) by ring,
      abs_mul, abs_of_nonneg hwl]; norm_num; ring
  · rw [paperTripleMinDist_def, rhombusAcuteDiagVec_def]; simp only [hd23, ↓reduceIte, one_smul]
    rw [inner_smul_right, inner_fin_two_triple, lineDet_def, perpVec_def, errataNormal₁_def,
      errataNormal₂_def, errataNormal₃_def]
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (-wl / (-3 / 5 * (24 / 25) - 4 / 5 * (7 / 25))) *
        (3 / 5 * -(4 / 5 + 24 / 25) + 4 / 5 * (-3 / 5 + 7 / 25)) = wl * (-41 / 25) by ring,
      abs_mul, abs_of_nonneg hwl]; norm_num; ring
  · rw [paperTripleMinDist_def, rhombusAcuteDiagVec_def]; simp only [hd31, ↓reduceIte, one_smul]
    rw [inner_smul_right, inner_fin_two_triple, lineDet_def, perpVec_def, errataNormal₁_def,
      errataNormal₂_def, errataNormal₃_def]
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (-wl / (7 / 25 * (4 / 5) - 24 / 25 * (3 / 5))) *
        (-3 / 5 * -(24 / 25 + 4 / 5) + 4 / 5 * (7 / 25 + 3 / 5)) = wl * 5 by ring,
      abs_mul, abs_of_nonneg hwl]; norm_num; ring

/-- Counterexamples to `paperTripleMinDist` for `wl = 1 / 5` on `squarePlyRegion`:
(1) `paperTripleMinDist errataNormal₁ errataNormal₂ errataNormal₃ wl = -(1 / 30) * wl < 0`;
(2) at `c₁ = 0, c₂ = 0, c₃ = -wl`, permutations `(12)3` and `(23)1` satisfy
`paperTripleMinDist ≤ tripleSeamDist` yet `!₂[0, (3 / 5) * wl]` lies in all three
`openOverlapStrip`s inside `squarePlyRegion`;
(3) at `c₁ = 0, c₂ = 0, c₃ = -(3 / 2) * wl`, all three `closedOverlapStrip`s are disjoint yet
permutation `(31)2` violates `paperTripleMinDist ≤ tripleSeamDist` (`45 / 11 * wl < 9 / 2 * wl`). -/
theorem paperTripleMinDist_counterexamples :
    let wl : ℝ := 1 / 5
    paperTripleMinDist errataNormal₁ errataNormal₂ errataNormal₃ wl = -(1 / 30) * wl ∧
      paperTripleMinDist errataNormal₁ errataNormal₂ errataNormal₃ wl < 0 ∧
      paperTripleMinDist errataNormal₁ errataNormal₂ errataNormal₃ wl ≤
        tripleSeamDist errataNormal₁ 0 errataNormal₂ 0 errataNormal₃ (-wl) ∧
      paperTripleMinDist errataNormal₂ errataNormal₃ errataNormal₁ wl ≤
        tripleSeamDist errataNormal₂ 0 errataNormal₃ (-wl) errataNormal₁ 0 ∧
      !₂[0, (3 / 5) * wl] ∈ squarePlyRegion ∧
      !₂[0, (3 / 5) * wl] ∈ openOverlapStrip errataNormal₁ 0 wl ∩
        openOverlapStrip errataNormal₂ 0 wl ∩ openOverlapStrip errataNormal₃ (-wl) wl ∧
      closedOverlapStrip errataNormal₁ 0 wl ∩ closedOverlapStrip errataNormal₂ 0 wl ∩
          closedOverlapStrip errataNormal₃ (-(3 / 2) * wl) wl = ∅ ∧
      tripleSeamDist errataNormal₃ (-(3 / 2) * wl) errataNormal₁ 0 errataNormal₂ 0 =
        (45 / 11) * wl ∧
      ¬ (paperTripleMinDist errataNormal₃ errataNormal₁ errataNormal₂ wl ≤
          tripleSeamDist errataNormal₃ (-(3 / 2) * wl) errataNormal₁ 0 errataNormal₂ 0) := by
  intro wl
  obtain ⟨hpm12, hpm23, hpm31⟩ :=
    paperTripleMinDist_errataNormals (wl := wl) (by dsimp [wl]; norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, _, h12, h23, h31, _, _, _⟩ := errataNormals_standing_assumptions
  have h12_ne : lineDet errataNormal₁ errataNormal₂ ≠ 0 := by rw [h12]; norm_num
  have htd12_1 : tripleSeamDist errataNormal₁ 0 errataNormal₂ 0 errataNormal₃ (-wl) = wl := by
    rw [tripleSeamDist_def, signedTripleEval_eq_linear_comb]; dsimp [wl]; norm_num
  have htd23_1 : tripleSeamDist errataNormal₂ 0 errataNormal₃ (-wl) errataNormal₁ 0 =
      (6 / 5) * wl := by
    rw [tripleSeamDist_def, signedTripleEval_eq_linear_comb, h23, h12]; dsimp [wl]; norm_num
  have htd12_32 :
      tripleSeamDist errataNormal₁ 0 errataNormal₂ 0 errataNormal₃ (-(3 / 2) * wl) =
        (3 / 2) * wl := by
    rw [tripleSeamDist_def, signedTripleEval_eq_linear_comb]; dsimp [wl]; norm_num
  have htd31_32 :
      tripleSeamDist errataNormal₃ (-(3 / 2) * wl) errataNormal₁ 0 errataNormal₂ 0 =
        (45 / 11) * wl := by
    rw [tripleSeamDist_def, signedTripleEval_eq_linear_comb, h31, h12]; dsimp [wl]; norm_num
  have hmin12 :
      repairedTripleMinDist errataNormal₁ errataNormal₂ errataNormal₃ wl = (11 / 10) * wl := by
    rw [repairedTripleMinDist_apply, h12, h23, h31]; dsimp [wl]; norm_num
  refine ⟨hpm12, by rw [hpm12]; dsimp [wl]; norm_num,
    by rw [hpm12, htd12_1]; dsimp [wl]; norm_num,
    by rw [hpm23, htd23_1]; dsimp [wl]; norm_num,
    by rw [mem_squarePlyRegion_iff]; simp [wl]; norm_num, ?_, ?_, htd31_32,
    by rw [hpm31, htd31_32]; dsimp [wl]; norm_num⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_openOverlapStrip_iff, inner_fin_two_triple, errataNormal₁_def]; simp [wl]; norm_num
    · rw [mem_openOverlapStrip_iff, inner_fin_two_triple, errataNormal₂_def]; simp [wl]; norm_num
    · rw [mem_openOverlapStrip_iff, inner_fin_two_triple, errataNormal₃_def]; simp [wl]; norm_num
  · rw [closedOverlapStrip_triple_inter_eq_empty_iff h12_ne 0 0 (-(3 / 2) * wl)
      (by dsimp [wl]; norm_num), hmin12, htd12_32]
    dsimp [wl]; norm_num

end Papers.arxiv_2502_04586
