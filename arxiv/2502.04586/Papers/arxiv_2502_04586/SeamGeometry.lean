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

public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Planar Seam Geometry and Overlap Stacking

This module formalizes the planar Euclidean geometry of straight fiber-aligned ply seams,
symmetric overlap strips, sub-ply width bounds, laminate thickness variation and bundle sizing,
parallel seam staggering, and double-overlap rhombus Lebesgue area from Garner and Mirzendehdel
(`arXiv:2502.04586v1`), proved under standard Lean axioms.

## Main declarations

* **Planar frames, seam lines, and overlap strips**: `perpVec`, `lineDet`,
  `lineDet_sq_add_inner_sq`, `transverseCoord`, `seamLineParametric`, `seamLineConst`, `stdLine`,
  `seamLineParametric_eq_stdLine`, `closedOverlapStrip`, `openOverlapStrip`,
  `abs_eval_le_dist_of_mem_stdLine`, `orthogonalProjStdLine`, `dist_orthogonalProjStdLine`.
* **Sub-ply slabs and spool-width bound**: `subPlySlab`, `subPlyWidth`, `subPlyWidth_le_iff`,
  `subPlySlab_inter_adjacent`, `subPlySlab_subset_union_adjacent`, `subPlySlab_union_adjacent`.
* **Laminate thickness variation and bundle sizing**: `thicknessVariation`,
  `thicknessVariation_uniform_plies`, `paperBundleSize`, `sharpBundleSize`,
  `paperBundleSize_eq_sharpBundleSize_of_dvd`, `ceil_div_sharpBundleSize_mul_le`,
  `tenPlyCounterexampleNormal`, `tenPlyCounterexampleOffset`,
  `paperBundleSize_counterexample_ten_five_two`.
* **Parallel overlap stacking and single-orientation staggering**:
  `disjoint_openOverlapStrip_iff`, `disjoint_openOverlapStrip_seamLineConst_iff`,
  `disjoint_closedOverlapStrip_iff`, `staggeredSeamOffset`,
  `subPlyWidth_staggeredSeamOffset_le`, `wl_le_abs_staggeredSeamOffset_sub`.
* **Double-overlap rhombus Lebesgue area and perpendicular optimality**:
  `measureReal_closedOverlapStrip_inter`, `measureReal_openOverlapStrip_inter`,
  `sq_le_measureReal_closedOverlapStrip_inter`, `measureReal_closedOverlapStrip_inter_eq_sq_iff`.

## Source correspondence

* `method.tex` (`arXiv:2502.04586v1`):
  - Lines 11–18, 65, 77 (Eq. (1)): parametric seam lines, ply-origin
    offsets, standard-form line parameters, sub-ply width $x_{i+1}^j - x_i^j + w_l \le w_s$, and
    adjacent slab overlap strips.
  - Lines 28–39 (Eqs. (2)–(3)): laminate thickness variation $\delta = (t_{\max} - t_{\min}) /
    t_{\min} = N / M$ and bundle size $m = \lceil M n / N \rceil$.
  - Lines 39–45, 85 (Eq. (4)): parallel overlap disjointness
    $|x_j^* - x_i^*| \ge w_l$ and single-orientation seam staggering across a bundle.
* `results.tex` (`arXiv:2502.04586v1`):
  - Line 26: double-overlap rhombus area $w_l^2 / |\det(n_1, n_2)|$ and minimization by
    perpendicular fiber orientations.

## Formalization Notes

* **Bundle-size formula (`method.tex:36–38`, Eq. (3) in `arXiv:2502.04586v1`)**: When $n \nmid N$,
  $m = \lceil M n / N \rceil$ allows $\lceil M / m \rceil$ bundles whose per-bundle $n$-overlap
  stacks can compound to $\lceil M / m \rceil n > N$. For $M = 10, N = 5, n = 2$, Eq. (3) gives
  $m = 4$ (`paperBundleSize 10 5 2 = 4`), requiring at least $3$ bundles (`[4, 4, 2]`). Assigning
  perpendicular unit normals `!₂[1, 0]` and `!₂[0, 1]` with positive offsets in `[1 / 5, 4 / 5]`,
  `wl = 1 / 10`, and `ws = 1` on `Polygon.unitSquarePolygon` satisfies every per-ply spool-width
  bound, parallel-seam separation (`3 / 10 ≥ 1 / 10`), and within-bundle triple-overlap avoidance
  (at most $2$ overlapping strips per bundle everywhere), yet $6 > 5$ open overlap strips intersect
  on `Metric.ball !₂[1 / 2, 1 / 2] (1 / 20) ⊆ Polygon.unitSquarePolygon.hull ℝ`, giving thickness
  variation `6 / 10 > 5 / 10`. When $n \mid N$, Eq. (3) agrees with
  `sharpBundleSize M N n = ⌈M / ⌊N / n⌋⌉`, which satisfies $\lceil M / m \rceil n \le N$ for all
  $1 \le n \le N$ and $1 \le M$.
-/

public section

namespace Papers.arxiv_2502_04586

open MeasureTheory Set
open scoped RealInnerProductSpace

/-! ### Section 1: Planar Coordinates, Frames, Seam Lines, and Overlap Strips -/

/-- Counterclockwise $90^\circ$ rotation `(-d 1, d 0)` of `d : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def perpVec (d : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[-d 1, d 0]

/-- Definitional expansion of `perpVec`. -/
theorem perpVec_def (d : EuclideanSpace ℝ (Fin 2)) : perpVec d = !₂[-d 1, d 0] := by rfl

/-- Zeroth coordinate of `perpVec d`. -/
@[simp, grind =] theorem perpVec_zero (d : EuclideanSpace ℝ (Fin 2)) : perpVec d 0 = -d 1 := by rfl

/-- First coordinate of `perpVec d`. -/
@[simp, grind =] theorem perpVec_one (d : EuclideanSpace ℝ (Fin 2)) : perpVec d 1 = d 0 := by rfl

private lemma inner_fin_two (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_fin_two (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- `perpVec d` is orthogonal to `d`. -/
@[simp, grind =] theorem inner_self_perpVec (d : EuclideanSpace ℝ (Fin 2)) :
    ⟪d, perpVec d⟫ = 0 := by rw [inner_fin_two]; simp; ring

/-- `perpVec d` is orthogonal to `d` on the left. -/
@[simp, grind =] theorem inner_perpVec_self (d : EuclideanSpace ℝ (Fin 2)) :
    ⟪perpVec d, d⟫ = 0 := by rw [real_inner_comm, inner_self_perpVec]

/-- `perpVec` preserves the Euclidean norm. -/
@[simp, grind =] theorem norm_perpVec (d : EuclideanSpace ℝ (Fin 2)) : ‖perpVec d‖ = ‖d‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_fin_two, norm_sq_fin_two]; simp; ring

/-- `perpVec` preserves unit vectors. -/
theorem norm_perpVec_eq_one {d : EuclideanSpace ℝ (Fin 2)} (hd : ‖d‖ = 1) : ‖perpVec d‖ = 1 := by
  rw [norm_perpVec, hd]

/-- Planar $2 \times 2$ determinant `n₁ 0 * n₂ 1 - n₁ 1 * n₂ 0` of `n₁, n₂`. -/
def lineDet (n₁ n₂ : EuclideanSpace ℝ (Fin 2)) : ℝ := n₁ 0 * n₂ 1 - n₁ 1 * n₂ 0

/-- Definitional expansion of `lineDet`. -/
theorem lineDet_def (n₁ n₂ : EuclideanSpace ℝ (Fin 2)) :
    lineDet n₁ n₂ = n₁ 0 * n₂ 1 - n₁ 1 * n₂ 0 := by rfl

/-- Evaluation of `lineDet`. -/
@[simp, grind =] theorem lineDet_apply (n₁ n₂ : EuclideanSpace ℝ (Fin 2)) :
    lineDet n₁ n₂ = n₁ 0 * n₂ 1 - n₁ 1 * n₂ 0 := by rfl

/-- Antisymmetry of `lineDet`. -/
theorem lineDet_swap (n₁ n₂ : EuclideanSpace ℝ (Fin 2)) : lineDet n₂ n₁ = -lineDet n₁ n₂ := by
  rw [lineDet_def, lineDet_def]; ring

/-- Vanishing of `lineDet` on equal vectors. -/
@[grind =] theorem lineDet_self (n : EuclideanSpace ℝ (Fin 2)) : lineDet n n = 0 := by
  rw [lineDet_def]; ring

/-- Lagrange's identity: `(lineDet n₁ n₂) ^ 2 + ⟪n₁, n₂⟫ ^ 2 = ‖n₁‖ ^ 2 * ‖n₂‖ ^ 2`. -/
theorem lineDet_sq_add_inner_sq (n₁ n₂ : EuclideanSpace ℝ (Fin 2)) :
    lineDet n₁ n₂ ^ 2 + ⟪n₁, n₂⟫ ^ 2 = ‖n₁‖ ^ 2 * ‖n₂‖ ^ 2 := by
  rw [lineDet_def, inner_fin_two, norm_sq_fin_two, norm_sq_fin_two]; ring

/-- Signed fiber-transverse coordinate `⟪p - O, dPerp⟫` of `p` relative to `O` and `dPerp`. -/
noncomputable def transverseCoord (O dPerp p : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪p - O, dPerp⟫

/-- Definitional expansion of `transverseCoord`. -/
theorem transverseCoord_def (O dPerp p : EuclideanSpace ℝ (Fin 2)) :
    transverseCoord O dPerp p = ⟪p - O, dPerp⟫ := by rfl

/-- Evaluation of `transverseCoord` as `⟪dPerp, p⟫ - ⟪dPerp, O⟫`. -/
@[simp, grind =] theorem transverseCoord_apply (O dPerp p : EuclideanSpace ℝ (Fin 2)) :
    transverseCoord O dPerp p = ⟪dPerp, p⟫ - ⟪dPerp, O⟫ := by
  rw [transverseCoord_def, real_inner_comm, inner_sub_right]

/-- Parametric straight seam line `{O + x • dPerp + t • d | t : ℝ}` at offset `x`. -/
def seamLineParametric (O d dPerp : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) := {p | ∃ t : ℝ, p = O + x • dPerp + t • d}

/-- Definitional expansion of `seamLineParametric`. -/
theorem seamLineParametric_def (O d dPerp : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    seamLineParametric O d dPerp x = {p | ∃ t : ℝ, p = O + x • dPerp + t • d} := by rfl

/-- Membership in `seamLineParametric`. -/
@[simp, grind =] theorem mem_seamLineParametric_iff {O d dPerp : EuclideanSpace ℝ (Fin 2)} {x : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ seamLineParametric O d dPerp x ↔ ∃ t : ℝ, p = O + x • dPerp + t • d := by rfl

/-- Standard-form line constant `-⟪dPerp, O⟫ - x` for a seam at offset `x` from `O`. -/
noncomputable def seamLineConst (O dPerp : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ := -⟪dPerp, O⟫ - x

/-- Definitional expansion of `seamLineConst`. -/
theorem seamLineConst_def (O dPerp : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    seamLineConst O dPerp x = -⟪dPerp, O⟫ - x := by rfl

/-- Evaluation of `seamLineConst`. -/
@[simp, grind =] theorem seamLineConst_apply (O dPerp : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    seamLineConst O dPerp x = -⟪dPerp, O⟫ - x := by rfl

/-- `seamLineConst O dPerp` is affine in the offset with slope `-1`. -/
@[grind =] theorem seamLineConst_sub_seamLineConst (O dPerp : EuclideanSpace ℝ (Fin 2))
    (x y : ℝ) : seamLineConst O dPerp y - seamLineConst O dPerp x = -(y - x) := by
  rw [seamLineConst_def, seamLineConst_def]; ring

/-- Standard-form planar line `{p | ⟪n, p⟫ + c = 0}` with normal `n` and constant `c`. -/
def stdLine (n : EuclideanSpace ℝ (Fin 2)) (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ⟪n, p⟫ + c = 0}

/-- Definitional expansion of `stdLine`. -/
theorem stdLine_def (n : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    stdLine n c = {p | ⟪n, p⟫ + c = 0} := by rfl

/-- Membership in `stdLine`. -/
@[simp, grind =] theorem mem_stdLine_iff {n : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} : p ∈ stdLine n c ↔ ⟪n, p⟫ + c = 0 := by rfl

private lemma eq_linear_comb_of_orthonormal {d dPerp : EuclideanSpace ℝ (Fin 2)}
    (hd : ‖d‖ = 1) (hp : ‖dPerp‖ = 1) (horth : ⟪d, dPerp⟫ = 0)
    (v : EuclideanSpace ℝ (Fin 2)) : v = ⟪v, dPerp⟫ • dPerp + ⟪v, d⟫ • d := by
  have hd2 : d 0 ^ 2 + d 1 ^ 2 = 1 := by rw [← norm_sq_fin_two, hd, one_pow]
  have hp2 : dPerp 0 ^ 2 + dPerp 1 ^ 2 = 1 := by rw [← norm_sq_fin_two, hp, one_pow]
  have hdp : d 0 * dPerp 0 + d 1 * dPerp 1 = 0 := by rwa [← inner_fin_two]
  set σ : ℝ := d 0 * dPerp 1 - d 1 * dPerp 0
  have hσ2 : σ ^ 2 = 1 := by
    calc σ ^ 2 = (d 0 ^ 2 + d 1 ^ 2) * (dPerp 0 ^ 2 + dPerp 1 ^ 2) -
          (d 0 * dPerp 0 + d 1 * dPerp 1) ^ 2 := by dsimp [σ]; ring
      _ = 1 := by rw [hd2, hp2, hdp]; ring
  have hdPerp0 : dPerp 0 = -σ * d 1 := by
    have h : σ * d 1 + dPerp 0 = 0 := by
      calc σ * d 1 + dPerp 0
          = (d 0 * dPerp 1 - d 1 * dPerp 0) * d 1 + dPerp 0 * 1 - d 0 * 0 := by
            dsimp [σ]; ring_nf
        _ = (d 0 * dPerp 1 - d 1 * dPerp 0) * d 1 + dPerp 0 * (d 0 ^ 2 + d 1 ^ 2) -
            d 0 * (d 0 * dPerp 0 + d 1 * dPerp 1) := by rw [hd2, hdp]
        _ = 0 := by ring
    linarith
  have hdPerp1 : dPerp 1 = σ * d 0 := by
    have h : dPerp 1 - σ * d 0 = 0 := by
      calc dPerp 1 - σ * d 0
          = dPerp 1 * 1 - (d 0 * dPerp 1 - d 1 * dPerp 0) * d 0 - d 1 * 0 := by
            dsimp [σ]; ring_nf
        _ = dPerp 1 * (d 0 ^ 2 + d 1 ^ 2) - (d 0 * dPerp 1 - d 1 * dPerp 0) * d 0 -
            d 1 * (d 0 * dPerp 0 + d 1 * dPerp 1) := by rw [hd2, hdp]
        _ = 0 := by ring
    linarith
  ext i
  fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_fin_two,
    Fin.zero_eta, Fin.isValue, Fin.mk_one] <;> rw [hdPerp0, hdPerp1]
  · calc v 0 = v 0 * (d 0 ^ 2 + d 1 ^ 2) := by rw [hd2, mul_one]
      _ = (v 0 * (-σ * d 1) + v 1 * (σ * d 0)) * (-σ * d 1) + (v 0 * d 0 + v 1 * d 1) * d 0 +
          (v 0 * d 1 ^ 2 - v 1 * d 0 * d 1) * (1 - σ ^ 2) := by ring
      _ = (v 0 * (-σ * d 1) + v 1 * (σ * d 0)) * (-σ * d 1) + (v 0 * d 0 + v 1 * d 1) * d 0 := by
          rw [hσ2]; ring
  · calc v 1 = v 1 * (d 0 ^ 2 + d 1 ^ 2) := by rw [hd2, mul_one]
      _ = (v 0 * (-σ * d 1) + v 1 * (σ * d 0)) * (σ * d 0) + (v 0 * d 0 + v 1 * d 1) * d 1 +
          (v 1 * d 0 ^ 2 - v 0 * d 0 * d 1) * (1 - σ ^ 2) := by ring
      _ = (v 0 * (-σ * d 1) + v 1 * (σ * d 0)) * (σ * d 0) + (v 0 * d 0 + v 1 * d 1) * d 1 := by
          rw [hσ2]; ring

/-- For an orthonormal frame `(d, dPerp)`, the parametric seam line at offset `x` coincides with
the standard-form line `stdLine dPerp (seamLineConst O dPerp x)`. -/
theorem seamLineParametric_eq_stdLine {O d dPerp : EuclideanSpace ℝ (Fin 2)}
    (hd : ‖d‖ = 1) (hp : ‖dPerp‖ = 1) (horth : ⟪d, dPerp⟫ = 0) (x : ℝ) :
    seamLineParametric O d dPerp x = stdLine dPerp (seamLineConst O dPerp x) := by
  ext p
  rw [mem_seamLineParametric_iff, mem_stdLine_iff, seamLineConst_def]
  have hpp : ⟪dPerp, dPerp⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hpd : ⟪dPerp, d⟫ = 0 := by rwa [real_inner_comm]
  constructor
  · rintro ⟨t, rfl⟩
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hpp, hpd]; ring
  · intro h
    set t₀ : ℝ := ⟪p - O, d⟫
    refine ⟨t₀, ?_⟩
    have hv : p - O = x • dPerp + t₀ • d := by
      have hv0 := eq_linear_comb_of_orthonormal hd hp horth (p - O)
      have hx : ⟪p - O, dPerp⟫ = x := by rw [real_inner_comm, inner_sub_right]; linarith
      rwa [hx] at hv0
    calc p = O + (p - O) := (add_sub_cancel O p).symm
      _ = O + x • dPerp + t₀ • d := by rw [hv, add_assoc]

/-- Closed symmetric overlap strip `{p | |⟪n, p⟫ + c| ≤ wl / 2}` of width `wl` around `stdLine n c`.
-/
def closedOverlapStrip (n : EuclideanSpace ℝ (Fin 2)) (c wl : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) := {p | |⟪n, p⟫ + c| ≤ wl / 2}

/-- Definitional expansion of `closedOverlapStrip`. -/
theorem closedOverlapStrip_def (n : EuclideanSpace ℝ (Fin 2)) (c wl : ℝ) :
    closedOverlapStrip n c wl = {p | |⟪n, p⟫ + c| ≤ wl / 2} := by rfl

/-- Membership in `closedOverlapStrip`. -/
@[simp, grind =] theorem mem_closedOverlapStrip_iff {n : EuclideanSpace ℝ (Fin 2)} {c wl : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ closedOverlapStrip n c wl ↔ |⟪n, p⟫ + c| ≤ wl / 2 := by rfl

/-- Open symmetric overlap strip `{p | |⟪n, p⟫ + c| < wl / 2}` of width `wl` around
`stdLine n c`. -/
def openOverlapStrip (n : EuclideanSpace ℝ (Fin 2)) (c wl : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) := {p | |⟪n, p⟫ + c| < wl / 2}

/-- Definitional expansion of `openOverlapStrip`. -/
theorem openOverlapStrip_def (n : EuclideanSpace ℝ (Fin 2)) (c wl : ℝ) :
    openOverlapStrip n c wl = {p | |⟪n, p⟫ + c| < wl / 2} := by rfl

/-- Membership in `openOverlapStrip`. -/
@[simp, grind =] theorem mem_openOverlapStrip_iff {n : EuclideanSpace ℝ (Fin 2)} {c wl : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} : p ∈ openOverlapStrip n c wl ↔ |⟪n, p⟫ + c| < wl / 2 := by rfl

/-- Every open overlap strip is contained in the corresponding closed overlap strip. -/
theorem openOverlapStrip_subset_closedOverlapStrip (n : EuclideanSpace ℝ (Fin 2)) (c wl : ℝ) :
    openOverlapStrip n c wl ⊆ closedOverlapStrip n c wl :=
  fun _ hp ↦ mem_closedOverlapStrip_iff.mpr (le_of_lt (mem_openOverlapStrip_iff.mp hp))

/-- Transverse-offset characterization of `closedOverlapStrip` when `c = seamLineConst O dPerp x`.
-/
theorem mem_closedOverlapStrip_seamLineConst_iff (O dPerp : EuclideanSpace ℝ (Fin 2))
    (x wl : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ closedOverlapStrip dPerp (seamLineConst O dPerp x) wl ↔
      |transverseCoord O dPerp p - x| ≤ wl / 2 := by
  rw [mem_closedOverlapStrip_iff, seamLineConst_def, transverseCoord_apply]; ring_nf

/-- Transverse-offset characterization of `openOverlapStrip` when `c = seamLineConst O dPerp x`. -/
theorem mem_openOverlapStrip_seamLineConst_iff (O dPerp : EuclideanSpace ℝ (Fin 2))
    (x wl : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ openOverlapStrip dPerp (seamLineConst O dPerp x) wl ↔
      |transverseCoord O dPerp p - x| < wl / 2 := by
  rw [mem_openOverlapStrip_iff, seamLineConst_def, transverseCoord_apply]; ring_nf

/-- `closedOverlapStrip n c wl` is convex. -/
theorem convex_closedOverlapStrip (n : EuclideanSpace ℝ (Fin 2)) (c wl : ℝ) :
    Convex ℝ (closedOverlapStrip n c wl) := by
  intro p hp q hq a b ha hb hab
  rw [mem_closedOverlapStrip_iff] at hp hq ⊢
  rw [show ⟪n, a • p + b • q⟫ + c = a * (⟪n, p⟫ + c) + b * (⟪n, q⟫ + c) by
    rw [inner_add_right, inner_smul_right, inner_smul_right]; linear_combination c * hab.symm]
  calc |a * (⟪n, p⟫ + c) + b * (⟪n, q⟫ + c)|
      ≤ |a * (⟪n, p⟫ + c)| + |b * (⟪n, q⟫ + c)| := abs_add_le _ _
    _ = a * |⟪n, p⟫ + c| + b * |⟪n, q⟫ + c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (wl / 2) + b * (wl / 2) := by gcongr
    _ = wl / 2 := by linear_combination (wl / 2) * hab

/-- `openOverlapStrip n c wl` is convex. -/
theorem convex_openOverlapStrip (n : EuclideanSpace ℝ (Fin 2)) (c wl : ℝ) :
    Convex ℝ (openOverlapStrip n c wl) := by
  intro p hp q hq a b ha hb hab
  rw [mem_openOverlapStrip_iff] at hp hq ⊢
  rw [show ⟪n, a • p + b • q⟫ + c = a * (⟪n, p⟫ + c) + b * (⟪n, q⟫ + c) by
    rw [inner_add_right, inner_smul_right, inner_smul_right]; linear_combination c * hab.symm]
  have hstrict : a * |⟪n, p⟫ + c| + b * |⟪n, q⟫ + c| < a * (wl / 2) + b * (wl / 2) := by
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hq]
    · linarith [mul_lt_mul_of_pos_left hp ha', mul_le_mul_of_nonneg_left hq.le hb]
  calc |a * (⟪n, p⟫ + c) + b * (⟪n, q⟫ + c)|
      ≤ |a * (⟪n, p⟫ + c)| + |b * (⟪n, q⟫ + c)| := abs_add_le _ _
    _ = a * |⟪n, p⟫ + c| + b * |⟪n, q⟫ + c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * (wl / 2) + b * (wl / 2) := hstrict
    _ = wl / 2 := by linear_combination (wl / 2) * hab

/-- `closedOverlapStrip n c wl` is topologically closed. -/
theorem isClosed_closedOverlapStrip (n : EuclideanSpace ℝ (Fin 2)) (c wl : ℝ) :
    IsClosed (closedOverlapStrip n c wl) := isClosed_le (by fun_prop) continuous_const

/-- `openOverlapStrip n c wl` is topologically open. -/
theorem isOpen_openOverlapStrip (n : EuclideanSpace ℝ (Fin 2)) (c wl : ℝ) :
    IsOpen (openOverlapStrip n c wl) := isOpen_lt (by fun_prop) continuous_const

/-- Orthogonal projection `p - (⟪n, p⟫ + c) • n` of `p` onto `stdLine n c` for unit `n`. -/
noncomputable def orthogonalProjStdLine (n : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := p - (⟪n, p⟫ + c) • n

/-- Definitional expansion of `orthogonalProjStdLine`. -/
theorem orthogonalProjStdLine_def (n : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : orthogonalProjStdLine n c p = p - (⟪n, p⟫ + c) • n := by rfl

/-- Evaluation of `orthogonalProjStdLine`. -/
@[simp, grind =] theorem orthogonalProjStdLine_apply (n : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : orthogonalProjStdLine n c p = p - (⟪n, p⟫ + c) • n := by rfl

/-- For unit normal `n`, `orthogonalProjStdLine n c p` lies on `stdLine n c`. -/
theorem orthogonalProjStdLine_mem_stdLine {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : orthogonalProjStdLine n c p ∈ stdLine n c := by
  rw [mem_stdLine_iff, orthogonalProjStdLine_def, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hn, one_pow]; ring

/-- For unit normal `n`, the distance from `p` to `orthogonalProjStdLine n c p` is `|⟪n, p⟫ + c|`.
-/
@[grind =] theorem dist_orthogonalProjStdLine {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    dist p (orthogonalProjStdLine n c p) = |⟪n, p⟫ + c| := by
  rw [orthogonalProjStdLine_def, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, hn,
    mul_one]

/-- For unit normal `n`, `|⟪n, p⟫ + c|` bounds the distance from `p` to any `q ∈ stdLine n c`. -/
theorem abs_eval_le_dist_of_mem_stdLine {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) {c : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ stdLine n c) :
    |⟪n, p⟫ + c| ≤ dist p q := by
  rw [mem_stdLine_iff] at hq
  rw [show ⟪n, p⟫ + c = ⟪n, p - q⟫ by rw [inner_sub_right]; linarith, dist_eq_norm]
  calc |⟪n, p - q⟫| ≤ ‖n‖ * ‖p - q‖ := abs_real_inner_le_norm n (p - q)
    _ = ‖p - q‖ := by rw [hn, one_mul]

/-! ### Section 2: Sub-Ply Slabs and the Spool-Width Constraint -/

/-- Sub-ply transverse slab `{p | xLeft - wl / 2 ≤ transverseCoord O dPerp p ≤ xRight + wl / 2}`. -/
def subPlySlab (O dPerp : EuclideanSpace ℝ (Fin 2)) (xLeft xRight wl : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | xLeft - wl / 2 ≤ transverseCoord O dPerp p ∧ transverseCoord O dPerp p ≤ xRight + wl / 2}

/-- Definitional expansion of `subPlySlab`. -/
theorem subPlySlab_def (O dPerp : EuclideanSpace ℝ (Fin 2)) (xLeft xRight wl : ℝ) :
    subPlySlab O dPerp xLeft xRight wl =
      {p | xLeft - wl / 2 ≤ transverseCoord O dPerp p ∧
        transverseCoord O dPerp p ≤ xRight + wl / 2} := by rfl

/-- Membership in `subPlySlab`. -/
@[simp, grind =] theorem mem_subPlySlab_iff {O dPerp : EuclideanSpace ℝ (Fin 2)}
    {xLeft xRight wl : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ subPlySlab O dPerp xLeft xRight wl ↔
      xLeft - wl / 2 ≤ transverseCoord O dPerp p ∧
        transverseCoord O dPerp p ≤ xRight + wl / 2 := by rfl

/-- Total transverse width `xRight - xLeft + wl` of a sub-ply between `xLeft` and `xRight`. -/
def subPlyWidth (xLeft xRight wl : ℝ) : ℝ := xRight - xLeft + wl

/-- Definitional expansion of `subPlyWidth`. -/
theorem subPlyWidth_def (xLeft xRight wl : ℝ) :
    subPlyWidth xLeft xRight wl = xRight - xLeft + wl := by rfl

/-- Evaluation of `subPlyWidth`. -/
@[simp, grind =] theorem subPlyWidth_apply (xLeft xRight wl : ℝ) :
    subPlyWidth xLeft xRight wl = xRight - xLeft + wl := by rfl

/-- The transverse span `(xRight + wl / 2) - (xLeft - wl / 2)` equals `subPlyWidth`. -/
theorem subPlySlab_span_eq_subPlyWidth (xLeft xRight wl : ℝ) :
    (xRight + wl / 2) - (xLeft - wl / 2) = subPlyWidth xLeft xRight wl := by
  rw [subPlyWidth_def]; ring

/-- Spool-width constraint equivalence:
`subPlyWidth xLeft xRight wl ≤ ws ↔ xRight - xLeft ≤ ws - wl`. -/
@[grind =] theorem subPlyWidth_le_iff (xLeft xRight wl ws : ℝ) :
    subPlyWidth xLeft xRight wl ≤ ws ↔ xRight - xLeft ≤ ws - wl := by
  rw [subPlyWidth_def]; constructor <;> intro h <;> linarith

/-- Consecutive sub-ply slabs on `[x₀, x₁]` and `[x₁, x₂]` (`x₀ ≤ x₁ ≤ x₂`) intersect in the closed
overlap strip centered at `x₁`. -/
theorem subPlySlab_inter_adjacent (O dPerp : EuclideanSpace ℝ (Fin 2))
    {x₀ x₁ x₂ : ℝ} (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂) (wl : ℝ) :
    subPlySlab O dPerp x₀ x₁ wl ∩ subPlySlab O dPerp x₁ x₂ wl =
      closedOverlapStrip dPerp (seamLineConst O dPerp x₁) wl := by
  ext p
  rw [mem_inter_iff, mem_subPlySlab_iff, mem_subPlySlab_iff,
    mem_closedOverlapStrip_seamLineConst_iff, abs_le]
  exact ⟨fun ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hlow, hhigh⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- Consecutive sub-ply slabs on `[x₀, x₁]` and `[x₁, x₂]` cover `subPlySlab O dPerp x₀ x₂ wl`
whenever `0 ≤ wl`. -/
theorem subPlySlab_subset_union_adjacent (O dPerp : EuclideanSpace ℝ (Fin 2))
    (x₀ x₁ x₂ : ℝ) {wl : ℝ} (hwl : 0 ≤ wl) :
    subPlySlab O dPerp x₀ x₂ wl ⊆
      subPlySlab O dPerp x₀ x₁ wl ∪ subPlySlab O dPerp x₁ x₂ wl := by
  intro p hp
  rw [mem_subPlySlab_iff] at hp
  rw [mem_union, mem_subPlySlab_iff, mem_subPlySlab_iff]
  rcases le_total (transverseCoord O dPerp p) x₁ with hle | hge
  · exact Or.inl ⟨hp.1, by linarith⟩
  · exact Or.inr ⟨by linarith, hp.2⟩

/-- Exact union identity for consecutive sub-ply slabs when `x₀ ≤ x₁ ≤ x₂` and `0 ≤ wl`. -/
theorem subPlySlab_union_adjacent (O dPerp : EuclideanSpace ℝ (Fin 2))
    {x₀ x₁ x₂ wl : ℝ} (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂) (hwl : 0 ≤ wl) :
    subPlySlab O dPerp x₀ x₁ wl ∪ subPlySlab O dPerp x₁ x₂ wl =
      subPlySlab O dPerp x₀ x₂ wl := by
  refine Subset.antisymm ?_ (subPlySlab_subset_union_adjacent O dPerp x₀ x₁ x₂ hwl)
  rintro p (hp | hp) <;> rw [mem_subPlySlab_iff] at hp ⊢
  · exact ⟨hp.1, by linarith⟩
  · exact ⟨by linarith, hp.2⟩

/-! ### Section 3: Laminate Thickness Variation and Ply Bundle Sizing -/

/-- Relative laminate thickness variation `(tMax - tMin) / tMin`. -/
noncomputable def thicknessVariation (tMin tMax : ℝ) : ℝ := (tMax - tMin) / tMin

/-- Definitional expansion of `thicknessVariation`. -/
theorem thicknessVariation_def (tMin tMax : ℝ) :
    thicknessVariation tMin tMax = (tMax - tMin) / tMin := by rfl

/-- Evaluation of `thicknessVariation`. -/
@[simp, grind =] theorem thicknessVariation_apply (tMin tMax : ℝ) :
    thicknessVariation tMin tMax = (tMax - tMin) / tMin := by rfl

/-- For `M ≥ 1` plies of positive uniform thickness `t₀ > 0` and `N` stacked overlaps,
`thicknessVariation (M * t₀) ((M + N) * t₀) = N / M`. -/
theorem thicknessVariation_uniform_plies {M : ℕ} (hM : 1 ≤ M) (N : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    thicknessVariation ((M : ℝ) * t₀) (((M + N : ℕ) : ℝ) * t₀) = (N : ℝ) / (M : ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht0 : t₀ ≠ 0 := ht₀.ne'
  rw [thicknessVariation_def, Nat.cast_add]; field_simp; ring

/-- Benchmark evaluation: a $50$-ply uniform laminate with $2$ stacked overlaps has thickness
variation $2 / 50 = 0.04$ ($4\%$). -/
theorem thicknessVariation_fifty_two {t₀ : ℝ} (ht₀ : 0 < t₀) :
    thicknessVariation ((50 : ℕ) * t₀) (((50 + 2 : ℕ) : ℝ) * t₀) = 4 / 100 := by
  rw [thicknessVariation_uniform_plies (by omega) 2 ht₀]; norm_num

/-- Source bundle-size formula `⌈(M * n : ℝ) / N⌉₊`. -/
noncomputable def paperBundleSize (M N n : ℕ) : ℕ := ⌈((M * n : ℝ) / (N : ℝ))⌉₊

/-- Definitional expansion of `paperBundleSize`. -/
theorem paperBundleSize_def (M N n : ℕ) :
    paperBundleSize M N n = ⌈((M * n : ℝ) / (N : ℝ))⌉₊ := by rfl

/-- Evaluation of `paperBundleSize`. -/
@[simp, grind =] theorem paperBundleSize_apply (M N n : ℕ) :
    paperBundleSize M N n = ⌈((M * n : ℝ) / (N : ℝ))⌉₊ := by rfl

/-- Sharp bundle-size formula `⌈(M : ℝ) / (N / n : ℕ)⌉₊` guaranteeing at most `N` stacked overlaps.
-/
noncomputable def sharpBundleSize (M N n : ℕ) : ℕ := ⌈((M : ℝ) / ((N / n : ℕ) : ℝ))⌉₊

/-- Definitional expansion of `sharpBundleSize`. -/
theorem sharpBundleSize_def (M N n : ℕ) :
    sharpBundleSize M N n = ⌈((M : ℝ) / ((N / n : ℕ) : ℝ))⌉₊ := by rfl

/-- Evaluation of `sharpBundleSize`. -/
@[simp, grind =] theorem sharpBundleSize_apply (M N n : ℕ) :
    sharpBundleSize M N n = ⌈((M : ℝ) / ((N / n : ℕ) : ℝ))⌉₊ := by rfl

/-- When `n ∣ N` and `1 ≤ n`, `paperBundleSize M N n` equals `sharpBundleSize M N n`. -/
theorem paperBundleSize_eq_sharpBundleSize_of_dvd (M : ℕ) {N n : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ N) :
    paperBundleSize M N n = sharpBundleSize M N n := by
  obtain ⟨k, rfl⟩ := hdvd
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [paperBundleSize_def, sharpBundleSize_def, Nat.mul_div_cancel_left k (by omega : 0 < n)]
  congr 1; push_cast
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    field_simp

/-- For all `1 ≤ n ≤ N` and `1 ≤ M`, partitioning `M` plies into bundles of size
`sharpBundleSize M N n` guarantees at most `N` total stacked overlaps across all bundles. -/
theorem ceil_div_sharpBundleSize_mul_le {M N n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (hnN : n ≤ N) :
    ⌈(M : ℝ) / (sharpBundleSize M N n : ℝ)⌉₊ * n ≤ N := by
  set k : ℕ := N / n
  have hk_pos : 1 ≤ k := Nat.div_pos hnN (by omega)
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge : (M : ℝ) / (k : ℝ) ≤ (sharpBundleSize M N n : ℝ) := by
    rw [sharpBundleSize_def]; exact Nat.le_ceil _
  have hm_pos : (0 : ℝ) < (sharpBundleSize M N n : ℝ) :=
    lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr (by omega)) hk_real) hm_ge
  have hdiv_le : (M : ℝ) / (sharpBundleSize M N n : ℝ) ≤ (k : ℝ) := by
    rw [div_le_iff₀ hm_pos]; linarith [(div_le_iff₀ hk_real).mp hm_ge]
  exact le_trans (Nat.mul_le_mul_right n (Nat.ceil_le.mpr hdiv_le)) (Nat.div_mul_le_self N n)

/-- When `1 ≤ n`, `n ∣ N`, `1 ≤ N`, and `1 ≤ M`, `paperBundleSize M N n` guarantees at most `N`
total stacked overlaps across `⌈(M : ℝ) / paperBundleSize M N n⌉₊` bundles. -/
theorem ceil_div_paperBundleSize_mul_le_of_dvd {M N n : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hn : 1 ≤ n) (hdvd : n ∣ N) :
    ⌈(M : ℝ) / (paperBundleSize M N n : ℝ)⌉₊ * n ≤ N := by
  rw [paperBundleSize_eq_sharpBundleSize_of_dvd M hn hdvd]
  exact ceil_div_sharpBundleSize_mul_le hM hn (Nat.le_of_dvd (by omega) hdvd)

/-- Consequent uniform-ply thickness variation bound `≤ N / M` under `sharpBundleSize`. -/
theorem thicknessVariation_sharpBundleSize_le {M N n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    (hnN : n ≤ N) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    thicknessVariation ((M : ℝ) * t₀)
      (((M + ⌈(M : ℝ) / (sharpBundleSize M N n : ℝ)⌉₊ * n : ℕ) : ℝ) * t₀) ≤
      (N : ℝ) / (M : ℝ) := by
  rw [thicknessVariation_uniform_plies hM _ ht₀]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast ceil_div_sharpBundleSize_mul_le hM hn hnN) (Nat.cast_nonneg M)

/-- For `M = 10, N = 5, n = 2`, `paperBundleSize 10 5 2 = 4`, whereas `sharpBundleSize 10 5 2 = 5`.
-/
theorem paperBundleSize_ten_five_two :
    paperBundleSize 10 5 2 = 4 ∧ sharpBundleSize 10 5 2 = 5 := by
  rw [paperBundleSize_def, sharpBundleSize_def]; norm_num

private lemma list_sum_le_four_mul_length :
    ∀ L : List ℕ, (∀ b ∈ L, b ≤ 4) → L.sum ≤ 4 * L.length
  | [], _ => by simp
  | hd :: tl, h => by
      simp only [List.sum_cons, List.length_cons]
      have hhd := h hd List.mem_cons_self
      have htl := list_sum_le_four_mul_length tl (fun b hb ↦ h b (List.mem_cons_of_mem hd hb))
      omega

/-- Every partition of `10` plies into bundles of size at most `4` requires at least `3` bundles,
attained by `[4, 4, 2]`. -/
theorem ten_ply_bundle_count_ge_three :
    ([4, 4, 2].sum = 10 ∧ ∀ b ∈ ([4, 4, 2] : List ℕ), b ≤ paperBundleSize 10 5 2) ∧
      ∀ L : List ℕ, L.sum = 10 → (∀ b ∈ L, b ≤ paperBundleSize 10 5 2) → 3 ≤ L.length := by
  have hp : paperBundleSize 10 5 2 = 4 := paperBundleSize_ten_five_two.1
  refine ⟨⟨by decide, fun b hb ↦ by rw [hp]; fin_cases hb <;> omega⟩, fun L hsum hbound ↦ ?_⟩
  rw [hp] at hbound
  have hle := list_sum_le_four_mul_length L hbound
  omega

/-- Perpendicular unit seam normals on `Fin 10` for the `[4, 4, 2]` bundle counterexample:
even plies (`0, 2, 4, 6, 8`) have normal `!₂[1, 0]` and odd plies (`1, 3, 5, 7, 9`) have
normal `!₂[0, 1]`. -/
noncomputable def tenPlyCounterexampleNormal (k : Fin 10) : EuclideanSpace ℝ (Fin 2) :=
  if k.val % 2 = 0 then !₂[1, 0] else !₂[0, 1]

/-- Definitional expansion of `tenPlyCounterexampleNormal`. -/
theorem tenPlyCounterexampleNormal_def (k : Fin 10) :
    tenPlyCounterexampleNormal k = if k.val % 2 = 0 then !₂[1, 0] else !₂[0, 1] := by rfl

/-- Ten-ply seam offsets on `Polygon.unitSquarePolygon` grouped into `[4, 4, 2]` bundles:
`1 / 5` on `{2, 6}`, `4 / 5` on `{3, 7}`, and `1 / 2` on `{0, 1, 4, 5, 8, 9}`. -/
noncomputable def tenPlyCounterexampleOffset (k : Fin 10) : ℝ :=
  if k.val = 2 ∨ k.val = 6 then 1 / 5 else if k.val = 3 ∨ k.val = 7 then 4 / 5 else 1 / 2

/-- Definitional expansion of `tenPlyCounterexampleOffset`. -/
theorem tenPlyCounterexampleOffset_def (k : Fin 10) :
    tenPlyCounterexampleOffset k =
      if k.val = 2 ∨ k.val = 6 then 1 / 5
      else if k.val = 3 ∨ k.val = 7 then 4 / 5 else 1 / 2 := by rfl

/-- Bundle index (`0`, `1`, or `2`) for the `[4, 4, 2]` partition of `Fin 10`. -/
def tenPlyBundleIndex (k : Fin 10) : Fin 3 :=
  if k.val < 4 then 0 else if k.val < 8 then 1 else 2

/-- Definitional expansion of `tenPlyBundleIndex`. -/
theorem tenPlyBundleIndex_def (k : Fin 10) :
    tenPlyBundleIndex k = if k.val < 4 then 0 else if k.val < 8 then 1 else 2 := by rfl

private lemma mem_hull_unitSquarePolygon_iff (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ Polygon.unitSquarePolygon.hull ℝ ↔ q 0 ∈ Icc 0 1 ∧ q 1 ∈ Icc 0 1 := by
  constructor
  · have hsub : Polygon.unitSquarePolygon.hull ℝ ⊆
        {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc 0 1 ∧ p 1 ∈ Icc 0 1} := by
      rw [Polygon.hull_def]
      refine convexHull_min ?_ ?_
      · rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] at hx hy ⊢
        exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    exact fun hq ↦ hsub hq
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    have hbot : !₂[q 0, 0] ∈ Polygon.unitSquarePolygon.hull ℝ := by
      rw [show !₂[q 0, (0 : ℝ)] =
          (1 - q 0) • Polygon.unitSquarePolygon 0 + q 0 • Polygon.unitSquarePolygon 1 by
        ext i; fin_cases i <;> simp]
      exact Polygon.unitSquarePolygon.convex_hull ℝ
        (Polygon.unitSquarePolygon.apply_mem_hull ℝ 0)
        (Polygon.unitSquarePolygon.apply_mem_hull ℝ 1) (by linarith) hx0 (by ring)
    have htop : !₂[q 0, 1] ∈ Polygon.unitSquarePolygon.hull ℝ := by
      rw [show !₂[q 0, (1 : ℝ)] =
          (1 - q 0) • Polygon.unitSquarePolygon 3 + q 0 • Polygon.unitSquarePolygon 2 by
        ext i; fin_cases i <;> simp [sub_add_cancel]]
      exact Polygon.unitSquarePolygon.convex_hull ℝ
        (Polygon.unitSquarePolygon.apply_mem_hull ℝ 3)
        (Polygon.unitSquarePolygon.apply_mem_hull ℝ 2) (by linarith) hx0 (by ring)
    rw [show q = (1 - q 1) • !₂[q 0, (0 : ℝ)] + q 1 • !₂[q 0, (1 : ℝ)] by
      ext i; fin_cases i <;> simp; ring]
    exact Polygon.unitSquarePolygon.convex_hull ℝ hbot htop (by linarith) hy0 (by ring)

private lemma norm_tenPlyCounterexampleNormal (k : Fin 10) :
    ‖tenPlyCounterexampleNormal k‖ = 1 := by
  rw [tenPlyCounterexampleNormal_def]
  split_ifs <;> exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_fin_two]; simp)

private lemma tenPlyCounterexampleNormal_eq_iff_lineDet_eq_zero (k₁ k₂ : Fin 10) :
    tenPlyCounterexampleNormal k₁ = tenPlyCounterexampleNormal k₂ ↔
      lineDet (tenPlyCounterexampleNormal k₁) (tenPlyCounterexampleNormal k₂) = 0 := by
  rw [tenPlyCounterexampleNormal_def, tenPlyCounterexampleNormal_def]
  split_ifs with h1 h2 h2
  · simp
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp at h0
    · simp at h
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp at h0
    · simp at h
  · simp

private lemma transverseCoord_tenPlyCounterexampleNormal (k : Fin 10)
    (q : EuclideanSpace ℝ (Fin 2)) :
    transverseCoord 0 (tenPlyCounterexampleNormal k) q =
      if k.val % 2 = 0 then q 0 else q 1 := by
  rw [transverseCoord_apply, inner_zero_right, sub_zero, tenPlyCounterexampleNormal_def]
  split_ifs <;> simp [inner_fin_two]

/-- Non-divisible bundle-sizing counterexample (`M = 10, N = 5, n = 2`) on
`Polygon.unitSquarePolygon` with perpendicular unit normals `tenPlyCounterexampleNormal`, positive
seam offsets `tenPlyCounterexampleOffset`, overlap width `wl = 1 / 10`, and spool width `ws = 1`:
partitioning `Fin 10` into `B₀ = {0, 1, 2, 3}`, `B₁ = {4, 5, 6, 7}`, and `B₂ = {8, 9}` yields
pairwise disjoint bundles of size `≤ paperBundleSize 10 5 2 = 4`, each satisfying the spool-width
bound, parallel-seam separation (`wl ≤ |x₂ - x₁|` and disjoint open overlap strips), and empty
triple overlap intersections (at most `n = 2` overlapping strips at every planar point per bundle),
while on `Metric.ball !₂[1 / 2, 1 / 2] (1 / 20) ⊆ Polygon.unitSquarePolygon.hull ℝ` six open
overlap strips (`{0, 1, 4, 5, 8, 9}`) intersect simultaneously (`6 > 5`), yielding thickness
variation `6 / 10 > 5 / 10` for every positive ply thickness `t₀ > 0`. -/
theorem paperBundleSize_counterexample_ten_five_two :
    let wl : ℝ := 1 / 10
    let ws : ℝ := 1
    let B₀ : Finset (Fin 10) := {0, 1, 2, 3}
    let B₁ : Finset (Fin 10) := {4, 5, 6, 7}
    let B₂ : Finset (Fin 10) := {8, 9}
    let bundles : Finset (Finset (Fin 10)) := {B₀, B₁, B₂}
    let strip (k : Fin 10) : Set (EuclideanSpace ℝ (Fin 2)) :=
      openOverlapStrip (tenPlyCounterexampleNormal k)
        (seamLineConst 0 (tenPlyCounterexampleNormal k) (tenPlyCounterexampleOffset k)) wl
    let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
    paperBundleSize 10 5 2 = 4 ∧
      (Disjoint B₀ B₁ ∧ Disjoint B₀ B₂ ∧ Disjoint B₁ B₂) ∧
      B₀ ∪ B₁ ∪ B₂ = Finset.univ ∧
      (∀ B ∈ bundles, B.card ≤ paperBundleSize 10 5 2) ∧
      (∀ k : Fin 10, ‖tenPlyCounterexampleNormal k‖ = 1 ∧ 0 < tenPlyCounterexampleOffset k ∧
        subPlyWidth 0 (tenPlyCounterexampleOffset k) wl ≤ ws ∧
        subPlyWidth (tenPlyCounterexampleOffset k) 1 wl ≤ ws ∧
        Polygon.unitSquarePolygon.hull ℝ ⊆
          subPlySlab 0 (tenPlyCounterexampleNormal k) 0 (tenPlyCounterexampleOffset k) wl ∪
            subPlySlab 0 (tenPlyCounterexampleNormal k) (tenPlyCounterexampleOffset k) 1 wl) ∧
      (∀ k₁ k₂ : Fin 10,
        (tenPlyCounterexampleNormal k₁ = tenPlyCounterexampleNormal k₂ ↔
          lineDet (tenPlyCounterexampleNormal k₁) (tenPlyCounterexampleNormal k₂) = 0)) ∧
      (∀ B ∈ bundles, ∀ k₁ ∈ B, ∀ k₂ ∈ B, k₁ ≠ k₂ →
        tenPlyCounterexampleNormal k₁ = tenPlyCounterexampleNormal k₂ →
        wl ≤ |tenPlyCounterexampleOffset k₂ - tenPlyCounterexampleOffset k₁| ∧
          Disjoint (strip k₁) (strip k₂)) ∧
      (∀ B ∈ bundles,
        (∀ k₁ ∈ B, ∀ k₂ ∈ B, ∀ k₃ ∈ B, k₁ ≠ k₂ → k₂ ≠ k₃ → k₁ ≠ k₃ →
          strip k₁ ∩ strip k₂ ∩ strip k₃ = ∅) ∧
        ∀ q : EuclideanSpace ℝ (Fin 2), {k : Fin 10 | k ∈ B ∧ q ∈ strip k}.ncard ≤ 2) ∧
      p₀ ∈ Polygon.unitSquarePolygon.hull ℝ ∧
      Metric.ball p₀ (1 / 20) ⊆ Polygon.unitSquarePolygon.hull ℝ ∧
      (∀ q ∈ Metric.ball p₀ (1 / 20),
        {k : Fin 10 | q ∈ strip k} = (({0, 1, 4, 5, 8, 9} : Finset (Fin 10)) : Set (Fin 10)) ∧
          {k : Fin 10 | q ∈ strip k}.ncard = 6) ∧
      {k : Fin 10 | p₀ ∈ strip k}.ncard = 6 ∧
      ∀ {t₀ : ℝ}, 0 < t₀ →
        thicknessVariation ((10 : ℕ) * t₀) (((10 + 6 : ℕ) : ℝ) * t₀) = 6 / 10 ∧
          (5 : ℝ) / 10 < thicknessVariation ((10 : ℕ) * t₀) (((10 + 6 : ℕ) : ℝ) * t₀) := by
  classical
  intro wl ws B₀ B₁ B₂ bundles strip p₀
  have hp4 : paperBundleSize 10 5 2 = 4 := paperBundleSize_ten_five_two.1
  have hmem_strip : ∀ (k : Fin 10) (q : EuclideanSpace ℝ (Fin 2)),
      q ∈ strip k ↔
        |(if k.val % 2 = 0 then q 0 else q 1) - tenPlyCounterexampleOffset k| < 1 / 20 := by
    intro k q
    dsimp only [strip, wl]
    rw [mem_openOverlapStrip_seamLineConst_iff, transverseCoord_tenPlyCounterexampleNormal]
    norm_num
  have hcard_le : ∀ (S : Set (Fin 10)) (F : Finset (Fin 10)),
      (∀ k ∈ S, k ∈ F) → S.ncard ≤ F.card := fun S F hSF ↦ by
    rw [Set.ncard_eq_toFinset_card']
    exact Finset.card_le_card fun k hk ↦ hSF k (Set.mem_toFinset.mp hk)
  have hncard_bundle : ∀ B ∈ bundles, ∀ q : EuclideanSpace ℝ (Fin 2),
      {k : Fin 10 | k ∈ B ∧ q ∈ strip k}.ncard ≤ 2 := by
    intro B hB q
    have hdisj_x : ¬ (|q 0 - 1 / 5| < 1 / 20 ∧ |q 0 - 1 / 2| < 1 / 20) := fun ⟨h1, h2⟩ ↦ by
      rw [abs_lt] at h1 h2; linarith
    have hdisj_y : ¬ (|q 1 - 1 / 2| < 1 / 20 ∧ |q 1 - 4 / 5| < 1 / 20) := fun ⟨h1, h2⟩ ↦ by
      rw [abs_lt] at h1 h2; linarith
    simp only [bundles, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl
    · let a : Fin 10 := if |q 0 - 1 / 5| < 1 / 20 then 2 else 0
      let b : Fin 10 := if |q 1 - 4 / 5| < 1 / 20 then 3 else 1
      refine le_trans (hcard_le _ {a, b} fun k hk ↦ ?_) (Finset.card_insert_le a {b})
      rcases hk with ⟨hkB, hkq⟩
      rw [hmem_strip] at hkq
      simp only [B₀, Finset.mem_insert, Finset.mem_singleton] at hkB
      rcases hkB with rfl | rfl | rfl | rfl <;> dsimp [tenPlyCounterexampleOffset] at hkq
      · refine Finset.mem_insert.mpr (Or.inl ?_)
        dsimp [a]; split_ifs with h
        · exact (hdisj_x ⟨h, hkq⟩).elim
        · rfl
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
        dsimp [b]; split_ifs with h
        · exact (hdisj_y ⟨hkq, h⟩).elim
        · rfl
      · refine Finset.mem_insert.mpr (Or.inl ?_)
        dsimp [a]; split_ifs with h
        · rfl
        · exact (h hkq).elim
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
        dsimp [b]; split_ifs with h
        · rfl
        · exact (h hkq).elim
    · let a : Fin 10 := if |q 0 - 1 / 5| < 1 / 20 then 6 else 4
      let b : Fin 10 := if |q 1 - 4 / 5| < 1 / 20 then 7 else 5
      refine le_trans (hcard_le _ {a, b} fun k hk ↦ ?_) (Finset.card_insert_le a {b})
      rcases hk with ⟨hkB, hkq⟩
      rw [hmem_strip] at hkq
      simp only [B₁, Finset.mem_insert, Finset.mem_singleton] at hkB
      rcases hkB with rfl | rfl | rfl | rfl <;> dsimp [tenPlyCounterexampleOffset] at hkq
      · refine Finset.mem_insert.mpr (Or.inl ?_)
        dsimp [a]; split_ifs with h
        · exact (hdisj_x ⟨h, hkq⟩).elim
        · rfl
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
        dsimp [b]; split_ifs with h
        · exact (hdisj_y ⟨hkq, h⟩).elim
        · rfl
      · refine Finset.mem_insert.mpr (Or.inl ?_)
        dsimp [a]; split_ifs with h
        · rfl
        · exact (h hkq).elim
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
        dsimp [b]; split_ifs with h
        · rfl
        · exact (h hkq).elim
    · refine le_trans (hcard_le _ B₂ fun k hk ↦ hk.1) (by decide)
  have hball_coords : ∀ {q : EuclideanSpace ℝ (Fin 2)}, q ∈ Metric.ball p₀ (1 / 20) →
      |q 0 - 1 / 2| < 1 / 20 ∧ |q 1 - 1 / 2| < 1 / 20 := by
    intro q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have hnorm_sq : (q 0 - 1 / 2) ^ 2 + (q 1 - 1 / 2) ^ 2 < (1 / 20) ^ 2 := by
      have hsq : ‖q - p₀‖ ^ 2 < (1 / 20 : ℝ) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; norm_num; exact hq)
      rwa [norm_sq_fin_two, PiLp.sub_apply, PiLp.sub_apply,
        show p₀ 0 = 1 / 2 by rfl, show p₀ 1 = 1 / 2 by rfl] at hsq
    exact ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩
  have hball_hull : Metric.ball p₀ (1 / 20) ⊆ Polygon.unitSquarePolygon.hull ℝ := by
    intro q hq
    obtain ⟨hx, hy⟩ := hball_coords hq
    rw [abs_lt] at hx hy
    rw [mem_hull_unitSquarePolygon_iff, mem_Icc, mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hball_strips : ∀ q ∈ Metric.ball p₀ (1 / 20),
      {k : Fin 10 | q ∈ strip k} = (({0, 1, 4, 5, 8, 9} : Finset (Fin 10)) : Set (Fin 10)) ∧
        {k : Fin 10 | q ∈ strip k}.ncard = 6 := by
    intro q hq
    obtain ⟨hx, hy⟩ := hball_coords hq
    have hx_not_15 : ¬ (|q 0 - 1 / 5| < 1 / 20) := fun h ↦ by rw [abs_lt] at hx h; linarith
    have hy_not_45 : ¬ (|q 1 - 4 / 5| < 1 / 20) := fun h ↦ by rw [abs_lt] at hy h; linarith
    have heq : {k : Fin 10 | q ∈ strip k} =
        (({0, 1, 4, 5, 8, 9} : Finset (Fin 10)) : Set (Fin 10)) := by
      ext k
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, hmem_strip]
      fin_cases k <;> dsimp [tenPlyCounterexampleOffset] <;>
        first
        | exact iff_of_true hx (by decide)
        | exact iff_of_true hy (by decide)
        | exact iff_of_false hx_not_15 (by decide)
        | exact iff_of_false hy_not_45 (by decide)
    refine ⟨heq, ?_⟩
    rw [heq, Set.ncard_coe_finset]; decide
  have hp₀_ball : p₀ ∈ Metric.ball p₀ (1 / 20) := Metric.mem_ball_self (by norm_num)
  refine ⟨hp4, by decide, by decide, ?_, ?_, tenPlyCounterexampleNormal_eq_iff_lineDet_eq_zero,
    ?_, ?_, hball_hull hp₀_ball, hball_hull, hball_strips, (hball_strips p₀ hp₀_ball).2, ?_⟩
  · intro B hB
    rw [hp4]
    simp only [bundles, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl <;> decide
  · intro k
    have hbounds : (1 / 5 : ℝ) ≤ tenPlyCounterexampleOffset k ∧
        tenPlyCounterexampleOffset k ≤ 4 / 5 := by
      fin_cases k <;> dsimp [tenPlyCounterexampleOffset] <;> norm_num
    refine ⟨norm_tenPlyCounterexampleNormal k, by linarith, ?_, ?_, ?_⟩
    · rw [subPlyWidth_def]; dsimp only [wl, ws]; linarith
    · rw [subPlyWidth_def]; dsimp only [wl, ws]; linarith
    · rw [subPlySlab_union_adjacent 0 (tenPlyCounterexampleNormal k) (by linarith) (by linarith)
        (by dsimp [wl]; norm_num)]
      intro q hq
      rw [mem_hull_unitSquarePolygon_iff, mem_Icc, mem_Icc] at hq
      rw [mem_subPlySlab_iff, transverseCoord_tenPlyCounterexampleNormal]
      dsimp only [wl]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
  · intro B hB k₁ hk₁ k₂ hk₂ hne hpar
    have hmod : k₁.val % 2 = k₂.val % 2 := by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpar
      simp only [tenPlyCounterexampleNormal_def] at h0
      split_ifs at h0 <;> simp at h0 <;> omega
    have hsep : wl ≤ |tenPlyCounterexampleOffset k₂ - tenPlyCounterexampleOffset k₁| := by
      dsimp only [wl]
      simp only [bundles, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · simp only [B₀, Finset.mem_insert, Finset.mem_singleton] at hk₁ hk₂
        rcases hk₁ with rfl | rfl | rfl | rfl <;> rcases hk₂ with rfl | rfl | rfl | rfl <;>
          first
          | (exfalso; simp at hne hmod; done)
          | (simp [tenPlyCounterexampleOffset_def]; norm_num)
      · simp only [B₁, Finset.mem_insert, Finset.mem_singleton] at hk₁ hk₂
        rcases hk₁ with rfl | rfl | rfl | rfl <;> rcases hk₂ with rfl | rfl | rfl | rfl <;>
          first
          | (exfalso; simp at hne hmod; done)
          | (simp [tenPlyCounterexampleOffset_def]; norm_num)
      · simp only [B₂, Finset.mem_insert, Finset.mem_singleton] at hk₁ hk₂
        rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl <;>
          (exfalso; simp at hne hmod)
    refine ⟨hsep, ?_⟩
    rw [Set.disjoint_left]
    intro q hq1 hq2
    rw [hmem_strip] at hq1 hq2
    rw [hmod] at hq1
    rw [abs_lt] at hq1 hq2
    have hsep' : (1 / 10 : ℝ) ≤
        |tenPlyCounterexampleOffset k₂ - tenPlyCounterexampleOffset k₁| := hsep
    rw [le_abs] at hsep'
    rcases hsep' with h | h <;> linarith
  · intro B hB
    refine ⟨fun k₁ hk₁ k₂ hk₂ k₃ hk₃ h12 h23 h13 ↦ ?_, hncard_bundle B hB⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro q ⟨⟨hq1, hq2⟩, hq3⟩
    have h3 : (({k₁, k₂, k₃} : Finset (Fin 10)).card) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hle3 : (({k₁, k₂, k₃} : Finset (Fin 10)).card) ≤
        {k : Fin 10 | k ∈ B ∧ q ∈ strip k}.ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_
      intro k hk
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact ⟨hk₁, hq1⟩
      · exact ⟨hk₂, hq2⟩
      · exact ⟨hk₃, hq3⟩
    have hle2 := hncard_bundle B hB q
    omega
  · intro t₀ ht₀
    have htv := thicknessVariation_uniform_plies (M := 10) (by omega) 6 ht₀
    rw [Nat.cast_ofNat] at htv
    refine ⟨by linarith, by linarith⟩

/-! ### Section 4: Parallel Overlap Stacking and Single-Orientation Seam Staggering -/

/-- Two parallel open overlap strips with unit normal `n` are disjoint iff `wl ≤ |c₂ - c₁|`. -/
theorem disjoint_openOverlapStrip_iff {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (c₁ c₂ wl : ℝ) :
    Disjoint (openOverlapStrip n c₁ wl) (openOverlapStrip n c₂ wl) ↔ wl ≤ |c₂ - c₁| := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  rw [Set.disjoint_left]
  constructor
  · intro hdisj
    by_contra hlt; push Not at hlt
    set t : ℝ := -(c₁ + c₂) / 2
    refine hdisj (a := t • n) ?_ ?_
    · rw [mem_openOverlapStrip_iff, inner_smul_right, hnn, mul_one,
        show t + c₁ = -(c₂ - c₁) / 2 by dsimp [t]; ring, abs_div, abs_neg, Nat.abs_ofNat]
      linarith
    · rw [mem_openOverlapStrip_iff, inner_smul_right, hnn, mul_one,
        show t + c₂ = (c₂ - c₁) / 2 by dsimp [t]; ring, abs_div, Nat.abs_ofNat]
      linarith
  · intro hle p hp1 hp2
    rw [mem_openOverlapStrip_iff] at hp1 hp2
    have htri := abs_sub (⟪n, p⟫ + c₂) (⟪n, p⟫ + c₁)
    rw [show (⟪n, p⟫ + c₂) - (⟪n, p⟫ + c₁) = c₂ - c₁ by ring] at htri
    linarith

/-- Shared-origin offset form of parallel open-strip disjointness for unit normal `n`. -/
theorem disjoint_openOverlapStrip_seamLineConst_iff (O : EuclideanSpace ℝ (Fin 2))
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (x₁ x₂ wl : ℝ) :
    Disjoint (openOverlapStrip n (seamLineConst O n x₁) wl)
      (openOverlapStrip n (seamLineConst O n x₂) wl) ↔ wl ≤ |x₂ - x₁| := by
  rw [disjoint_openOverlapStrip_iff hn, seamLineConst_sub_seamLineConst, abs_neg]

/-- Two parallel closed overlap strips with unit normal `n` are disjoint iff `wl < |c₂ - c₁|`. -/
theorem disjoint_closedOverlapStrip_iff {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (c₁ c₂ wl : ℝ) :
    Disjoint (closedOverlapStrip n c₁ wl) (closedOverlapStrip n c₂ wl) ↔ wl < |c₂ - c₁| := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  rw [Set.disjoint_left]
  constructor
  · intro hdisj
    by_contra hle; push Not at hle
    set t : ℝ := -(c₁ + c₂) / 2
    refine hdisj (a := t • n) ?_ ?_
    · rw [mem_closedOverlapStrip_iff, inner_smul_right, hnn, mul_one,
        show t + c₁ = -(c₂ - c₁) / 2 by dsimp [t]; ring, abs_div, abs_neg, Nat.abs_ofNat]
      linarith
    · rw [mem_closedOverlapStrip_iff, inner_smul_right, hnn, mul_one,
        show t + c₂ = (c₂ - c₁) / 2 by dsimp [t]; ring, abs_div, Nat.abs_ofNat]
      linarith
  · intro hlt p hp1 hp2
    rw [mem_closedOverlapStrip_iff] at hp1 hp2
    have htri := abs_sub (⟪n, p⟫ + c₂) (⟪n, p⟫ + c₁)
    rw [show (⟪n, p⟫ + c₂) - (⟪n, p⟫ + c₁) = c₂ - c₁ by ring] at htri
    linarith

/-- Staggered single-orientation seam offset `(j : ℝ) * wl + (i : ℝ) * (ws - wl)` for seam `i`
on ply `j : Fin m` in a single-orientation bundle of `m` plies. -/
def staggeredSeamOffset {m : ℕ} (wl ws : ℝ) (j : Fin m) (i : ℕ) : ℝ :=
  (j.val : ℝ) * wl + (i : ℝ) * (ws - wl)

/-- Definitional expansion of `staggeredSeamOffset`. -/
theorem staggeredSeamOffset_def {m : ℕ} (wl ws : ℝ) (j : Fin m) (i : ℕ) :
    staggeredSeamOffset wl ws j i = (j.val : ℝ) * wl + (i : ℝ) * (ws - wl) := by rfl

/-- Evaluation of `staggeredSeamOffset`. -/
@[simp, grind =] theorem staggeredSeamOffset_apply {m : ℕ} (wl ws : ℝ) (j : Fin m) (i : ℕ) :
    staggeredSeamOffset wl ws j i = (j.val : ℝ) * wl + (i : ℝ) * (ws - wl) := by rfl

/-- Adjacent staggered seams on each ply satisfy the spool-width bound `subPlyWidth ≤ ws`. -/
theorem subPlyWidth_staggeredSeamOffset_le {m : ℕ} (wl ws : ℝ) (j : Fin m) (i : ℕ) :
    subPlyWidth (staggeredSeamOffset wl ws j i) (staggeredSeamOffset wl ws j (i + 1)) wl ≤ ws := by
  rw [subPlyWidth_def, staggeredSeamOffset_def, staggeredSeamOffset_def, Nat.cast_add, Nat.cast_one]
  linarith

/-- Whenever `(m + 1 : ℝ) * wl ≤ ws` and `0 < wl`, distinct staggered seams across an `m`-ply
single-orientation bundle satisfy `wl ≤ |x j' i' - x j i|`. -/
theorem wl_le_abs_staggeredSeamOffset_sub {m : ℕ} {wl ws : ℝ} (hwl : 0 < wl)
    (hcap : ((m : ℝ) + 1) * wl ≤ ws) {j j' : Fin m} {i i' : ℕ} (hne : (j, i) ≠ (j', i')) :
    wl ≤ |staggeredSeamOffset wl ws j' i' - staggeredSeamOffset wl ws j i| := by
  have haux : ∀ (a b : Fin m) {p q : ℕ}, p < q →
      wl ≤ staggeredSeamOffset wl ws b q - staggeredSeamOffset wl ws a p := by
    intro a b p q hpq
    rw [staggeredSeamOffset_def, staggeredSeamOffset_def]
    have hpq1 : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hpq
    have ha_le : (a.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast a.isLt
    have hb_nonneg : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
    have hΔ_nonneg : 0 ≤ ws - wl := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  rcases lt_trichotomy i i' with hii' | rfl | hii'
  · exact le_trans (haux j j' hii') (le_abs_self _)
  · have hjj' : j.val ≠ j'.val := fun h ↦ hne (Prod.ext (Fin.ext h) rfl)
    rw [staggeredSeamOffset_def, staggeredSeamOffset_def,
      show (j'.val : ℝ) * wl + (i : ℝ) * (ws - wl) - ((j.val : ℝ) * wl + (i : ℝ) * (ws - wl)) =
        ((j'.val : ℝ) - (j.val : ℝ)) * wl by ring, abs_mul, abs_of_pos hwl]
    have h1 : (1 : ℝ) ≤ |(j'.val : ℝ) - (j.val : ℝ)| := by
      rcases lt_or_gt_of_ne hjj' with hlt | hgt
      · have hcast : (j.val : ℝ) + 1 ≤ (j'.val : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hcast : (j'.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonpos (by linarith)]; linarith
    nlinarith
  · rw [abs_sub_comm]; exact le_trans (haux j' j hii') (le_abs_self _)

/-! ### Section 5: Double-Overlap Rhombus Lebesgue Area and Perpendicular Optimality -/

private noncomputable def normalPairLinearMap (n₁ n₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv.conj
    (Matrix.toLin' !![n₁ 0, n₁ 1; n₂ 0, n₂ 1])

private lemma normalPairLinearMap_apply (n₁ n₂ p : EuclideanSpace ℝ (Fin 2)) :
    normalPairLinearMap n₁ n₂ p = !₂[⟪n₁, p⟫, ⟪n₂, p⟫] := by
  ext i
  fin_cases i <;> simp [normalPairLinearMap, LinearEquiv.conj_apply, dotProduct, inner_fin_two]

private lemma det_normalPairLinearMap (n₁ n₂ : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (normalPairLinearMap n₁ n₂) = lineDet n₁ n₂ := by
  dsimp [normalPairLinearMap]
  rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_toLin',
    Matrix.det_fin_two, lineDet_def]
  simp

private lemma volume_box_fin_two {s₀ s₁ : Set ℝ} (hs₀ : MeasurableSet s₀)
    (hs₁ : MeasurableSet s₁) :
    volume {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ s₀ ∧ p 1 ∈ s₁} = volume s₀ * volume s₁ := by
  have hpre : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ s₀ ∧ p 1 ∈ s₁} =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (Set.univ.pi ![s₀, s₁]) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> assumption).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi, Fin.prod_univ_two]; rfl

/-- Exact planar Lebesgue area `wl ^ 2 / |lineDet n₁ n₂|` of the closed double-overlap rhombus. -/
theorem measureReal_closedOverlapStrip_inter {n₁ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : lineDet n₁ n₂ ≠ 0) (c₁ c₂ : ℝ) {wl : ℝ} (hwl : 0 ≤ wl) :
    volume.real (closedOverlapStrip n₁ c₁ wl ∩ closedOverlapStrip n₂ c₂ wl) =
      wl ^ 2 / |lineDet n₁ n₂| := by
  let L := normalPairLinearMap n₁ n₂
  have hdetL : LinearMap.det L ≠ 0 := by rwa [det_normalPairLinearMap]
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | q 0 ∈ Icc (-c₁ - wl / 2) (-c₁ + wl / 2) ∧ q 1 ∈ Icc (-c₂ - wl / 2) (-c₂ + wl / 2)}
  have hpre : closedOverlapStrip n₁ c₁ wl ∩ closedOverlapStrip n₂ c₂ wl = L ⁻¹' B := by
    ext p
    simp only [mem_inter_iff, mem_closedOverlapStrip_iff, mem_preimage, B, Set.mem_ofPred_eq,
      mem_Icc]
    rw [normalPairLinearMap_apply, abs_le, abs_le]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      fun ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hvolB : volume B = ENNReal.ofReal (wl ^ 2) := by
    rw [volume_box_fin_two measurableSet_Icc measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
      show -c₁ + wl / 2 - (-c₁ - wl / 2) = wl by ring,
      show -c₂ + wl / 2 - (-c₂ - wl / 2) = wl by ring, ← ENNReal.ofReal_mul hwl, sq]
  rw [Measure.real, hpre, Measure.addHaar_preimage_linearMap volume hdetL,
    det_normalPairLinearMap, hvolB, abs_inv, ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (sq_nonneg wl)),
    div_eq_inv_mul]

/-- Exact planar Lebesgue area `wl ^ 2 / |lineDet n₁ n₂|` of the open double-overlap rhombus. -/
theorem measureReal_openOverlapStrip_inter {n₁ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : lineDet n₁ n₂ ≠ 0) (c₁ c₂ : ℝ) {wl : ℝ} (hwl : 0 ≤ wl) :
    volume.real (openOverlapStrip n₁ c₁ wl ∩ openOverlapStrip n₂ c₂ wl) =
      wl ^ 2 / |lineDet n₁ n₂| := by
  let L := normalPairLinearMap n₁ n₂
  have hdetL : LinearMap.det L ≠ 0 := by rwa [det_normalPairLinearMap]
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | q 0 ∈ Ioo (-c₁ - wl / 2) (-c₁ + wl / 2) ∧ q 1 ∈ Ioo (-c₂ - wl / 2) (-c₂ + wl / 2)}
  have hpre : openOverlapStrip n₁ c₁ wl ∩ openOverlapStrip n₂ c₂ wl = L ⁻¹' B := by
    ext p
    simp only [mem_inter_iff, mem_openOverlapStrip_iff, mem_preimage, B, Set.mem_ofPred_eq,
      mem_Ioo]
    rw [normalPairLinearMap_apply, abs_lt, abs_lt]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      fun ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hvolB : volume B = ENNReal.ofReal (wl ^ 2) := by
    rw [volume_box_fin_two measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
      show -c₁ + wl / 2 - (-c₁ - wl / 2) = wl by ring,
      show -c₂ + wl / 2 - (-c₂ - wl / 2) = wl by ring, ← ENNReal.ofReal_mul hwl, sq]
  rw [Measure.real, hpre, Measure.addHaar_preimage_linearMap volume hdetL,
    det_normalPairLinearMap, hvolB, abs_inv, ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (sq_nonneg wl)),
    div_eq_inv_mul]

/-- For unit normals `n₁, n₂` with `lineDet n₁ n₂ ≠ 0` and `wl > 0`, the double-overlap rhombus
has Lebesgue area at least `wl ^ 2`. -/
theorem sq_le_measureReal_closedOverlapStrip_inter {n₁ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (hdet : lineDet n₁ n₂ ≠ 0) (c₁ c₂ : ℝ)
    {wl : ℝ} (hwl : 0 < wl) :
    wl ^ 2 ≤ volume.real (closedOverlapStrip n₁ c₁ wl ∩ closedOverlapStrip n₂ c₂ wl) := by
  rw [measureReal_closedOverlapStrip_inter hdet c₁ c₂ hwl.le]
  have hlag := lineDet_sq_add_inner_sq n₁ n₂
  rw [hn₁, hn₂] at hlag
  have habs_le : |lineDet n₁ n₂| ≤ 1 :=
    (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs]; nlinarith [sq_nonneg ⟪n₁, n₂⟫])
  rw [le_div_iff₀ (abs_pos.mpr hdet)]
  nlinarith [sq_pos_of_pos hwl]

/-- Perpendicular optimality of double-overlap area: for non-parallel unit normals `n₁, n₂` and
`wl > 0`, the double-overlap rhombus attains minimum Lebesgue area `wl ^ 2` iff `⟪n₁, n₂⟫ = 0`. -/
theorem measureReal_closedOverlapStrip_inter_eq_sq_iff {n₁ n₂ : EuclideanSpace ℝ (Fin 2)}
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (hdet : lineDet n₁ n₂ ≠ 0) (c₁ c₂ : ℝ)
    {wl : ℝ} (hwl : 0 < wl) :
    volume.real (closedOverlapStrip n₁ c₁ wl ∩ closedOverlapStrip n₂ c₂ wl) = wl ^ 2 ↔
      ⟪n₁, n₂⟫ = 0 := by
  rw [measureReal_closedOverlapStrip_inter hdet c₁ c₂ hwl.le]
  have hlag := lineDet_sq_add_inner_sq n₁ n₂
  rw [hn₁, hn₂] at hlag
  rw [div_eq_iff (abs_pos.mpr hdet).ne']
  constructor
  · intro h
    have habs1 : |lineDet n₁ n₂| = 1 := mul_left_cancel₀ (pow_ne_zero 2 hwl.ne') (by linarith)
    have hsq1 : lineDet n₁ n₂ ^ 2 = 1 := by rw [← sq_abs, habs1, one_pow]
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  · intro horth
    rw [horth] at hlag
    have habs1 : |lineDet n₁ n₂| = 1 :=
      (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs]; linarith)
    rw [habs1, mul_one]

end Papers.arxiv_2502_04586
