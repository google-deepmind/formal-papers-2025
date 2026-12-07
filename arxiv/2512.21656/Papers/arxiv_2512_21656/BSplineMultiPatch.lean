module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Yu, Yashu Liu, Jiaxuan Li, Xin Li,
   Ye Ji, Chungang Zhu, "Regularity analysis and verification of Coons volume mappings",
   arXiv:2512.21656v1, https://arxiv.org/abs/2512.21656. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21656.BSplineExtraction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Multiplicity and Multi-Patch B-Spline Volume Regularity

Formalizes Section 3.3 of `arXiv:2512.21656v1` for general mixed-degree, arbitrary-interior-knot-
multiplicity B-spline patches and arbitrary-topology multi-patch B-spline volumes:
1. `BSplinePatch` with `BSpline.KnotVector.IsOpen` (allowing arbitrary interior knot
   multiplicities `1 ≤ mult ≤ degree`), `BSplinePatch.eval`, `BSplinePatch.clampedEval`,
   `BSplinePatch.faceEval`, exact span-wise Bézier extraction `BSplinePatch.extractedBezier`
   (`BSplinePatch.eval_eq_extractedBezier_on_openElement`), closed-element domain coverage
   (`BSplinePatch.closedElement_iUnion_eq_domain`), and patch-level open- and closed-element
   Jacobian positivity (`BSplinePatch.jacobianDet_pos_of_extracted_coeff_pos`).
2. Arbitrary-topology multi-patch B-spline volumes (`MultiPatchBSplineVol`) with general
   face-to-face interface gluings (`PatchInterface`) and global patch-and-element regularity
   verification (`jacobianDet_multiPatchBSpline_pos_of_extracted_coeff_pos`).
3. Concrete witness `multiPatch_mixedDegree_repeatedKnot_witness`: two joined patches of mixed
   degrees `(1, 2, 1)` and `(2, 1, 2)` meeting across `x = 1`, where patch `1` has a `C^0`
   repeated interior knot of multiplicity `2 = degree`.

## Main declarations

- `Papers.arxiv_2512_21656.BSplinePatch`, `Papers.arxiv_2512_21656.BSplinePatch.IsValid`,
  `Papers.arxiv_2512_21656.BSplinePatch.eval`,
  `Papers.arxiv_2512_21656.BSplinePatch.clampedEval`,
  `Papers.arxiv_2512_21656.BSplinePatch.faceEval`,
  `Papers.arxiv_2512_21656.BSplinePatch.extractedBezier`,
  `Papers.arxiv_2512_21656.BSplinePatch.eval_eq_extractedBezier_on_openElement`,
  `Papers.arxiv_2512_21656.BSplinePatch.closedElement_iUnion_eq_domain`,
  `Papers.arxiv_2512_21656.BSplinePatch.jacobianDet_pos_of_extracted_coeff_pos`
- `Papers.arxiv_2512_21656.PatchInterface`, `Papers.arxiv_2512_21656.MultiPatchBSplineVol`,
  `Papers.arxiv_2512_21656.MultiPatchBSplineVol.IsValid`,
  `Papers.arxiv_2512_21656.jacobianDet_multiPatchBSpline_pos_of_extracted_coeff_pos`,
  `Papers.arxiv_2512_21656.multiPatch_mixedDegree_repeatedKnot_witness`

## Source correspondence

From `manuscript_elsevier.tex` (`arXiv:2512.21656v1`):
- Section 3.3: exact Bézier extraction of arbitrary-degree, arbitrary-topology single- and
  multi-patch B-spline volumes into local mixed-degree Bézier elements and application of Theorem 4
  to verify element-level Jacobian positivity.

## Formalization Notes

None for Section 3.3.
-/

public section

namespace Papers.arxiv_2512_21656

open Bezier BSpline Matrix Polynomial

/-- A single trivariate tensor-product B-spline volume patch of arbitrary mixed degrees
`(n 0 + 1, n 1 + 1, n 2 + 1)` over arbitrary open knot vectors `Ξ : Fin 3 → BSpline.KnotVector`
(allowing repeated interior knots up to degree `n d + 1`). -/
structure BSplinePatch where
  /-- Degree parameters `n d` corresponding to coordinate degrees `p d = n d + 1 ≥ 1`. -/
  n : Fin 3 → ℕ
  /-- Univariate knot vectors with multiplicities in each parametric direction. -/
  Ξ : Fin 3 → KnotVector
  /-- Control point net indexed by `∀ d, Fin (Ξ d).numBasis`. -/
  Q : (∀ d : Fin 3, Fin (Ξ d).numBasis) → Vec3

/-- Validity predicate for a `BSplinePatch`: each directional knot vector is open (`IsOpen`) and
matches degree `n d + 1`. -/
def BSplinePatch.IsValid (P : BSplinePatch) : Prop :=
  ∀ d : Fin 3, (P.Ξ d).IsOpen ∧ (P.Ξ d).degree = P.n d + 1

/-- Definitional formula for `BSplinePatch.IsValid`. -/
theorem BSplinePatch.IsValid_def (P : BSplinePatch) :
    P.IsValid ↔ ∀ d : Fin 3, (P.Ξ d).IsOpen ∧ (P.Ξ d).degree = P.n d + 1 := by rfl

/-- Evaluate a `BSplinePatch` at parametric point `x : Vec3`. -/
noncomputable def BSplinePatch.eval (P : BSplinePatch) (x : Vec3) : Vec3 :=
  bsplineVolMixed (fun d ↦ P.n d + 1) (fun d ↦ (P.Ξ d).expandedKnot)
    (fun d ↦ (P.Ξ d).numBasis) P.Q x

/-- Definitional formula for `BSplinePatch.eval`. -/
theorem BSplinePatch.eval_def (P : BSplinePatch) (x : Vec3) :
    P.eval x = bsplineVolMixed (fun d ↦ P.n d + 1) (fun d ↦ (P.Ξ d).expandedKnot)
      (fun d ↦ (P.Ξ d).numBasis) P.Q x := by rfl

/-- Active expanded-knot span index `q d = cumMult (e d).castSucc - 1` for interval `e`. -/
def BSplinePatch.spanIdx (P : BSplinePatch)
    (e : ∀ d : Fin 3, Fin (P.Ξ d).numIntervals) (d : Fin 3) : ℕ :=
  (P.Ξ d).cumMult (e d).castSucc - 1

/-- Definitional formula for `BSplinePatch.spanIdx`. -/
theorem BSplinePatch.spanIdx_def (P : BSplinePatch)
    (e : ∀ d : Fin 3, Fin (P.Ξ d).numIntervals) (d : Fin 3) :
    P.spanIdx e d = (P.Ξ d).cumMult (e d).castSucc - 1 := by rfl

theorem BSplinePatch.spanIdx_le (P : BSplinePatch) (hP : P.IsValid)
    (e : ∀ d : Fin 3, Fin (P.Ξ d).numIntervals) (d : Fin 3) :
    P.n d + 1 ≤ P.spanIdx e d := by
  have hopen := (hP d).1
  have hdeg := (hP d).2
  have h0 : (P.Ξ d).degree + 1 = (P.Ξ d).cumMult 0 := by
    rw [KnotVector.cumMult_zero, hopen.mult_zero]
  have hmono : (P.Ξ d).cumMult 0 ≤ (P.Ξ d).cumMult (e d).castSucc :=
    (P.Ξ d).cumMult_mono (Fin.zero_le _)
  dsimp [BSplinePatch.spanIdx]
  omega

theorem BSplinePatch.spanIdx_lt (P : BSplinePatch) (hP : P.IsValid)
    (e : ∀ d : Fin 3, Fin (P.Ξ d).numIntervals) (d : Fin 3) :
    P.spanIdx e d < (P.Ξ d).numBasis := by
  have hopen := (hP d).1
  have hlt : (e d).castSucc < Fin.last (P.Ξ d).numIntervals := (e d).isLt
  have hle1 : (P.Ξ d).cumMult (e d).castSucc ≤
      (P.Ξ d).prevCumMult (Fin.last (P.Ξ d).numIntervals) :=
    (P.Ξ d).cumMult_le_prevCumMult_of_lt hlt
  have hprev : (P.Ξ d).prevCumMult (Fin.last (P.Ξ d).numIntervals) = (P.Ξ d).numBasis := by
    rw [KnotVector.prevCumMult_def, KnotVector.cumMult_last, hopen.mult_last,
      KnotVector.numBasis_def, Nat.sub_add_eq]
  have hpos : 0 < (P.Ξ d).cumMult (e d).castSucc :=
    lt_of_lt_of_le (Nat.succ_pos _) (by
      have h0 : (P.Ξ d).degree + 1 ≤ (P.Ξ d).cumMult (e d).castSucc := by
        rw [← hopen.mult_zero, ← KnotVector.cumMult_zero]
        exact (P.Ξ d).cumMult_mono (Fin.zero_le _)
      omega)
  dsimp [BSplinePatch.spanIdx]
  omega

theorem BSplinePatch.expandedKnot_spanIdx_eq (P : BSplinePatch) (hP : P.IsValid)
    (e : ∀ d : Fin 3, Fin (P.Ξ d).numIntervals) (d : Fin 3) :
    (P.Ξ d).expandedKnot (P.spanIdx e d) = (P.Ξ d).knot (e d).castSucc := by
  have hopen := (hP d).1
  have hlt := KnotVector.prevCumMult_lt_cumMult hopen.isAdmissible (e d).castSucc
  refine KnotVector.expandedKnot_eq_of_mem_block (P.Ξ d) ?_ ?_
  · dsimp [BSplinePatch.spanIdx]; omega
  · dsimp [BSplinePatch.spanIdx]; omega

theorem BSplinePatch.expandedKnot_spanIdx_succ_eq (P : BSplinePatch) (hP : P.IsValid)
    (e : ∀ d : Fin 3, Fin (P.Ξ d).numIntervals) (d : Fin 3) :
    (P.Ξ d).expandedKnot (P.spanIdx e d + 1) = (P.Ξ d).knot (e d).succ := by
  have hopen := (hP d).1
  have hpos : 0 < (P.Ξ d).cumMult (e d).castSucc :=
    lt_of_le_of_lt (Nat.zero_le _)
      (KnotVector.prevCumMult_lt_cumMult hopen.isAdmissible (e d).castSucc)
  have heq : P.spanIdx e d + 1 = (P.Ξ d).prevCumMult (e d).succ := by
    rw [KnotVector.prevCumMult_succ]
    dsimp [BSplinePatch.spanIdx]
    omega
  rw [heq]
  exact KnotVector.expandedKnot_eq_of_mem_block (P.Ξ d) le_rfl
    (KnotVector.prevCumMult_lt_cumMult hopen.isAdmissible (e d).succ)

theorem BSplinePatch.span_lt (P : BSplinePatch) (hP : P.IsValid)
    (e : ∀ d : Fin 3, Fin (P.Ξ d).numIntervals) (d : Fin 3) :
    (P.Ξ d).expandedKnot (P.spanIdx e d) < (P.Ξ d).expandedKnot (P.spanIdx e d + 1) := by
  rw [P.expandedKnot_spanIdx_eq hP e d, P.expandedKnot_spanIdx_succ_eq hP e d]
  exact (hP d).1.isAdmissible.strictMono_knot (e d).castSucc_lt_succ

/-- Extracted mixed-degree Bézier control net on element `e` of a valid `BSplinePatch`. -/
noncomputable def BSplinePatch.extractedBezier (P : BSplinePatch) (hP : P.IsValid)
    (e : ∀ d : Fin 3, Fin (P.Ξ d).numIntervals) :
    Fin (P.n 0 + 2) → Fin (P.n 1 + 2) → Fin (P.n 2 + 2) → Vec3 :=
  extractedBezierControlSpan P.n (fun d ↦ (P.Ξ d).expandedKnot)
    (fun d ↦ (P.Ξ d).numBasis) (P.spanIdx e)
    (P.spanIdx_le hP e) (P.spanIdx_lt hP e) P.Q

/-- Definitional formula for `BSplinePatch.extractedBezier`. -/
theorem BSplinePatch.extractedBezier_def (P : BSplinePatch) (hP : P.IsValid)
    (e : ∀ d : Fin 3, Fin (P.Ξ d).numIntervals) :
    P.extractedBezier hP e =
      extractedBezierControlSpan P.n (fun d ↦ (P.Ξ d).expandedKnot)
        (fun d ↦ (P.Ξ d).numBasis) (P.spanIdx e)
        (P.spanIdx_le hP e) (P.spanIdx_lt hP e) P.Q := by rfl

/-- Exact Bézier extraction on any open knot-span box `∏ d, ((Ξ d).knot (e d).castSucc,
(Ξ d).knot (e d).succ)` of a valid `BSplinePatch`. -/
theorem BSplinePatch.eval_eq_extractedBezier_on_openElement (P : BSplinePatch) (hP : P.IsValid)
    (e : ∀ d : Fin 3, Fin (P.Ξ d).numIntervals) {x : Vec3}
    (hx : ∀ d : Fin 3, x d ∈ Set.Ioo ((P.Ξ d).knot (e d).castSucc) ((P.Ξ d).knot (e d).succ)) :
    P.eval x =
      evalBezierVolMixed (P.n 0 + 1) (P.n 1 + 1) (P.n 2 + 1) (P.extractedBezier hP e)
        ((x 0 - (P.Ξ 0).knot (e 0).castSucc) /
          ((P.Ξ 0).knot (e 0).succ - (P.Ξ 0).knot (e 0).castSucc))
        ((x 1 - (P.Ξ 1).knot (e 1).castSucc) /
          ((P.Ξ 1).knot (e 1).succ - (P.Ξ 1).knot (e 1).castSucc))
        ((x 2 - (P.Ξ 2).knot (e 2).castSucc) /
          ((P.Ξ 2).knot (e 2).succ - (P.Ξ 2).knot (e 2).castSucc)) := by
  have hx' : x ∈ spanBoxOpen (fun d ↦ (P.Ξ d).expandedKnot) (P.spanIdx e) :=
    mem_spanBoxOpen.mpr fun d ↦ by
      rw [P.expandedKnot_spanIdx_eq hP e d, P.expandedKnot_spanIdx_succ_eq hP e d]
      exact hx d
  have heq := bsplineVolMixed_eq_evalBezierVolMixed_on_spanOpen P.n
    (fun d ↦ KnotVector.expandedKnot_monotone (hP d).1.isAdmissible)
    (P.spanIdx_le hP e) (P.spanIdx_lt hP e) (P.span_lt hP e) P.Q hx'
  rw [P.expandedKnot_spanIdx_eq hP e 0, P.expandedKnot_spanIdx_succ_eq hP e 0,
    P.expandedKnot_spanIdx_eq hP e 1, P.expandedKnot_spanIdx_succ_eq hP e 1,
    P.expandedKnot_spanIdx_eq hP e 2, P.expandedKnot_spanIdx_succ_eq hP e 2] at heq
  exact heq

/-- Closed knot-span elements cover the entire parametric domain `∏ d, (Ξ d).paramInterval`. -/
theorem BSplinePatch.closedElement_iUnion_eq_domain (P : BSplinePatch) (hP : P.IsValid) :
    (⋃ e : (∀ d : Fin 3, Fin (P.Ξ d).numIntervals),
        {x : Vec3 | ∀ d : Fin 3, x d ∈ (P.Ξ d).knotSpan (e d)}) =
      {x : Vec3 | ∀ d : Fin 3, x d ∈ (P.Ξ d).paramInterval} := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred]
  constructor
  · rintro ⟨e, he⟩ d
    have hmem : x d ∈ ⋃ i : Fin (P.Ξ d).numIntervals, (P.Ξ d).knotSpan i :=
      Set.mem_iUnion.mpr ⟨e d, he d⟩
    rwa [KnotVector.iUnion_knotSpan_eq_paramInterval (hP d).1.isAdmissible] at hmem
  · intro hx
    have hmem : ∀ d : Fin 3, ∃ i : Fin (P.Ξ d).numIntervals, x d ∈ (P.Ξ d).knotSpan i := fun d ↦ by
      have hd := hx d
      rw [← KnotVector.iUnion_knotSpan_eq_paramInterval (hP d).1.isAdmissible] at hd
      exact Set.mem_iUnion.mp hd
    exact ⟨fun d ↦ Classical.choose (hmem d), fun d ↦ Classical.choose_spec (hmem d)⟩

/-- **Patch-level regularity verification (open and closed elements)** for a mixed-degree,
arbitrary-interior-multiplicity `BSplinePatch`: if every extracted Bézier element `e` has
strictly positive `jacobianBezierCoeffMixed`, then `P.eval` has strictly positive Jacobian
determinant on every open element AND every extracted Bézier element has strictly positive
Jacobian determinant on its entire closed knot-span box `(P.Ξ d).knotSpan (e d)`. -/
theorem BSplinePatch.jacobianDet_pos_of_extracted_coeff_pos (P : BSplinePatch) (hP : P.IsValid)
    (hpos : ∀ (e : ∀ d : Fin 3, Fin (P.Ξ d).numIntervals)
      (p' : Fin (3 * P.n 0 + 3)) (q' : Fin (3 * P.n 1 + 3)) (r' : Fin (3 * P.n 2 + 3)),
      0 < jacobianBezierCoeffMixed (P.n 0) (P.n 1) (P.n 2) (P.extractedBezier hP e) p' q' r') :
    (∀ (e : ∀ d : Fin 3, Fin (P.Ξ d).numIntervals) {x : Vec3},
      (∀ d : Fin 3, x d ∈ Set.Ioo ((P.Ξ d).knot (e d).castSucc) ((P.Ξ d).knot (e d).succ)) →
        0 < jacobianDet (fun p' q' r' ↦ P.eval (mkVec3 p' q' r')) (x 0) (x 1) (x 2)) ∧
    (∀ (e : ∀ d : Fin 3, Fin (P.Ξ d).numIntervals) {x : Vec3},
      (∀ d : Fin 3, x d ∈ (P.Ξ d).knotSpan (e d)) →
        0 < jacobianDet
          (evalBezierVolMixed (P.n 0 + 1) (P.n 1 + 1) (P.n 2 + 1) (P.extractedBezier hP e))
          ((x 0 - (P.Ξ 0).knot (e 0).castSucc) /
            ((P.Ξ 0).knot (e 0).succ - (P.Ξ 0).knot (e 0).castSucc))
          ((x 1 - (P.Ξ 1).knot (e 1).castSucc) /
            ((P.Ξ 1).knot (e 1).succ - (P.Ξ 1).knot (e 1).castSucc))
          ((x 2 - (P.Ξ 2).knot (e 2).castSucc) /
            ((P.Ξ 2).knot (e 2).succ - (P.Ξ 2).knot (e 2).castSucc))) := by
  refine ⟨fun e {x} hx ↦ ?_, fun e {x} hx ↦ ?_⟩
  · have hx' : x ∈ spanBoxOpen (fun d ↦ (P.Ξ d).expandedKnot) (P.spanIdx e) :=
      mem_spanBoxOpen.mpr fun d ↦ by
        rw [P.expandedKnot_spanIdx_eq hP e d, P.expandedKnot_spanIdx_succ_eq hP e d]
        exact hx d
    exact jacobianDet_bsplineVolMixed_pos_of_extracted_coeff_pos P.n
      (fun d ↦ KnotVector.expandedKnot_monotone (hP d).1.isAdmissible)
      (P.spanIdx_le hP e) (P.spanIdx_lt hP e) (P.span_lt hP e) P.Q (hpos e) hx'
  · have hx' : x ∈ spanBoxClosed (fun d ↦ (P.Ξ d).expandedKnot) (P.spanIdx e) :=
      mem_spanBoxClosed.mpr fun d ↦ by
        rw [P.expandedKnot_spanIdx_eq hP e d, P.expandedKnot_spanIdx_succ_eq hP e d]
        exact hx d
    have hcl := jacobianDet_extractedBezierSpan_pos_on_closedElement P.n
      (P.spanIdx_le hP e) (P.spanIdx_lt hP e) (P.span_lt hP e) P.Q (hpos e) hx'
    rw [P.expandedKnot_spanIdx_eq hP e 0, P.expandedKnot_spanIdx_succ_eq hP e 0,
      P.expandedKnot_spanIdx_eq hP e 1, P.expandedKnot_spanIdx_succ_eq hP e 1,
      P.expandedKnot_spanIdx_eq hP e 2, P.expandedKnot_spanIdx_succ_eq hP e 2] at hcl
    exact hcl

/-- Topological face-to-face gluing record between two patches `src` and `dst` in an arbitrary
multi-patch assembly, identifying a pair of boundary faces `(d, isUpper)` via a parameter map
`faceMap : ℝ × ℝ → ℝ × ℝ` on `(0, 1)^2`. -/
structure PatchInterface (ι : Type*) where
  /-- Source patch index. -/
  src : ι
  /-- Target patch index. -/
  dst : ι
  /-- Source face `(coordinate_axis, upper_endpoint_flag)`. -/
  srcFace : Fin 3 × Bool
  /-- Target face `(coordinate_axis, upper_endpoint_flag)`. -/
  dstFace : Fin 3 × Bool
  /-- Parameter correspondence `(s, t) ↦ (s', t')` on `(0, 1)^2`. -/
  faceMap : ℝ × ℝ → ℝ × ℝ

/-- Clamped evaluation of a `BSplinePatch` extending `BSplinePatch.eval` continuously to the
upper boundary faces `x d = (P.Ξ d).lastKnot` via `BSpline.clampedBasis`. -/
noncomputable def BSplinePatch.clampedEval (P : BSplinePatch) (x : Vec3) : Vec3 :=
  ∑ j : (∀ d : Fin 3, Fin (P.Ξ d).numBasis),
    (∏ d : Fin 3, clampedBasis (P.Ξ d).expandedKnot (P.n d + 1)
      ((P.Ξ d).numBasis - 1) (j d).val (x d)) • P.Q j

/-- Definitional formula for `BSplinePatch.clampedEval`. -/
theorem BSplinePatch.clampedEval_def (P : BSplinePatch) (x : Vec3) :
    P.clampedEval x =
      ∑ j : (∀ d : Fin 3, Fin (P.Ξ d).numBasis),
        (∏ d : Fin 3, clampedBasis (P.Ξ d).expandedKnot (P.n d + 1)
          ((P.Ξ d).numBasis - 1) (j d).val (x d)) • P.Q j := by rfl

/-- On the open parameter box `∏ d, (firstKnot, lastKnot)`, `P.clampedEval` agrees identically
with `P.eval`. -/
theorem BSplinePatch.clampedEval_eq_eval_on_open (P : BSplinePatch) (hP : P.IsValid)
    {x : Vec3} (hx : ∀ d : Fin 3, x d ∈ Set.Ioo (P.Ξ d).firstKnot (P.Ξ d).lastKnot) :
    P.clampedEval x = P.eval x := by
  have hlt : ∀ d : Fin 3,
      x d < (P.Ξ d).expandedKnot (((P.Ξ d).numBasis - 1) + 1) := fun d ↦ by
    have hopen := (hP d).1
    have htot := hopen.totalKnots_eq_numBasis_add
    have hnb : 0 < (P.Ξ d).numBasis := by
      have := hopen.two_mul_degree_add_one_le_totalKnots
      omega
    have hlast : (P.Ξ d).expandedKnot (((P.Ξ d).numBasis - 1) + 1) = (P.Ξ d).lastKnot := by
      have hge : (P.Ξ d).degree + 1 ≤ ((P.Ξ d).numBasis - 1) + 1 := by
        have := hopen.two_mul_degree_add_one_le_totalKnots
        omega
      have hprev : (P.Ξ d).prevCumMult (Fin.last (P.Ξ d).numIntervals) ≤
          ((P.Ξ d).numBasis - 1) + 1 := by
        rw [KnotVector.prevCumMult_def, KnotVector.cumMult_last, hopen.mult_last,
          KnotVector.numBasis_def]
        omega
      have hle_tot : ((P.Ξ d).numBasis - 1) + 1 ≤ (P.Ξ d).totalKnots := by omega
      rcases lt_or_eq_of_le hle_tot with hlt' | heq'
      · exact KnotVector.expandedKnot_eq_of_mem_block (P.Ξ d) hprev (by
          rw [KnotVector.cumMult_last]; exact hlt')
      · exact KnotVector.expandedKnot_eq_last_of_ge (P.Ξ d) heq'.ge
    rw [hlast]
    exact (hx d).2
  simp only [BSplinePatch.clampedEval, BSplinePatch.eval, bsplineVolMixed_def,
    tensorBasisOn_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  exact clampedBasis_eq_basis_of_lt _ _ _ _ (hlt d)

/-- Map a normalized boundary parameter `(s, t) ∈ (0, 1)^2` onto face `(d, isUpper)` of patch
`P` via `clampedEval`. -/
noncomputable def BSplinePatch.faceEval (P : BSplinePatch) (face : Fin 3 × Bool) (s t : ℝ) :
    Vec3 :=
  let a : Fin 3 → ℝ := fun d ↦ (P.Ξ d).firstKnot
  let b : Fin 3 → ℝ := fun d ↦ (P.Ξ d).lastKnot
  let interp : Fin 3 → ℝ → ℝ := fun d r ↦ a d + r * (b d - a d)
  let x : Vec3 := match face.1 with
    | ⟨0, _⟩ => mkVec3 (if face.2 then b 0 else a 0) (interp 1 s) (interp 2 t)
    | ⟨1, _⟩ => mkVec3 (interp 0 s) (if face.2 then b 1 else a 1) (interp 2 t)
    | ⟨2, _⟩ => mkVec3 (interp 0 s) (interp 1 t) (if face.2 then b 2 else a 2)
  P.clampedEval x

/-- Definitional formula for `BSplinePatch.faceEval`. -/
theorem BSplinePatch.faceEval_def (P : BSplinePatch) (face : Fin 3 × Bool) (s t : ℝ) :
    P.faceEval face s t =
      let a : Fin 3 → ℝ := fun d ↦ (P.Ξ d).firstKnot
      let b : Fin 3 → ℝ := fun d ↦ (P.Ξ d).lastKnot
      let interp : Fin 3 → ℝ → ℝ := fun d r ↦ a d + r * (b d - a d)
      let x : Vec3 := match face.1 with
        | ⟨0, _⟩ => mkVec3 (if face.2 then b 0 else a 0) (interp 1 s) (interp 2 t)
        | ⟨1, _⟩ => mkVec3 (interp 0 s) (if face.2 then b 1 else a 1) (interp 2 t)
        | ⟨2, _⟩ => mkVec3 (interp 0 s) (interp 1 t) (if face.2 then b 2 else a 2)
      P.clampedEval x := by rfl

/-- Multi-patch B-spline volume of arbitrary topology indexed by `ι : Type*`: a family of
mixed-degree, arbitrary-knot-multiplicity patches `patches : ι → BSplinePatch` together with
a list of face-to-face topological interfaces `interfaces : List (PatchInterface ι)`. -/
structure MultiPatchBSplineVol (ι : Type*) where
  /-- Component B-spline volume patches. -/
  patches : ι → BSplinePatch
  /-- Inter-patch topological face gluings. -/
  interfaces : List (PatchInterface ι)

/-- Validity predicate for a `MultiPatchBSplineVol`: every patch is valid (`BSplinePatch.IsValid`)
and every interface gluing matches boundary surface values across `(0, 1)^2`. -/
def MultiPatchBSplineVol.IsValid {ι : Type*} (M : MultiPatchBSplineVol ι) : Prop :=
  (∀ α : ι, (M.patches α).IsValid) ∧
  (∀ ifc ∈ M.interfaces, ∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t < 1 →
    let (s', t') := ifc.faceMap (s, t)
    0 < s' ∧ s' < 1 ∧ 0 < t' ∧ t' < 1 ∧
    (M.patches ifc.src).faceEval ifc.srcFace s t =
      (M.patches ifc.dst).faceEval ifc.dstFace s' t')

/-- Definitional formula for `MultiPatchBSplineVol.IsValid`. -/
theorem MultiPatchBSplineVol.IsValid_def {ι : Type*} (M : MultiPatchBSplineVol ι) :
    M.IsValid ↔
      (∀ α : ι, (M.patches α).IsValid) ∧
      (∀ ifc ∈ M.interfaces, ∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t < 1 →
        let (s', t') := ifc.faceMap (s, t)
        0 < s' ∧ s' < 1 ∧ 0 < t' ∧ t' < 1 ∧
        (M.patches ifc.src).faceEval ifc.srcFace s t =
          (M.patches ifc.dst).faceEval ifc.dstFace s' t') := by rfl

/-- Component patch validity extracted from `MultiPatchBSplineVol.IsValid`. -/
theorem MultiPatchBSplineVol.IsValid.patches_valid {ι : Type*} {M : MultiPatchBSplineVol ι}
    (h : M.IsValid) : ∀ α : ι, (M.patches α).IsValid := h.1

/-- **Multi-patch B-spline regularity verification (Section 3.3)**:
for an arbitrary-topology multi-patch B-spline volume `M : MultiPatchBSplineVol ι` of arbitrary
mixed degrees `(n α 0 + 1, n α 1 + 1, n α 2 + 1)` and arbitrary open knot vectors with interior
multiplicities, if on every patch `α : ι` and every extracted Bézier element `e` all mixed-degree
Jacobian Bézier coefficients `jacobianBezierCoeffMixed` are strictly positive, then:
1. every patch `α` has strictly positive Jacobian determinant on every open knot-span box, and
2. every extracted Bézier element `(α, e)` has strictly positive Jacobian determinant on its entire
   closed knot-span box `∏ d, (Ξ d).knotSpan (e d)`. -/
theorem jacobianDet_multiPatchBSpline_pos_of_extracted_coeff_pos {ι : Type*}
    (M : MultiPatchBSplineVol ι) (hvalid : M.IsValid)
    (hpos : ∀ (α : ι) (e : ∀ d : Fin 3, Fin ((M.patches α).Ξ d).numIntervals)
      (p' : Fin (3 * (M.patches α).n 0 + 3))
      (q' : Fin (3 * (M.patches α).n 1 + 3))
      (r' : Fin (3 * (M.patches α).n 2 + 3)),
      0 < jacobianBezierCoeffMixed ((M.patches α).n 0) ((M.patches α).n 1) ((M.patches α).n 2)
        ((M.patches α).extractedBezier (hvalid.patches_valid α) e) p' q' r') :
    (∀ (α : ι) (e : ∀ d : Fin 3, Fin ((M.patches α).Ξ d).numIntervals) {x : Vec3},
      (∀ d : Fin 3,
        x d ∈ Set.Ioo (((M.patches α).Ξ d).knot (e d).castSucc)
          (((M.patches α).Ξ d).knot (e d).succ)) →
        0 < jacobianDet (fun p' q' r' ↦ (M.patches α).eval (mkVec3 p' q' r'))
          (x 0) (x 1) (x 2)) ∧
    (∀ (α : ι) (e : ∀ d : Fin 3, Fin ((M.patches α).Ξ d).numIntervals) {x : Vec3},
      (∀ d : Fin 3, x d ∈ ((M.patches α).Ξ d).knotSpan (e d)) →
        0 < jacobianDet
          (evalBezierVolMixed ((M.patches α).n 0 + 1) ((M.patches α).n 1 + 1)
            ((M.patches α).n 2 + 1)
            ((M.patches α).extractedBezier (hvalid.patches_valid α) e))
          ((x 0 - ((M.patches α).Ξ 0).knot (e 0).castSucc) /
            (((M.patches α).Ξ 0).knot (e 0).succ - ((M.patches α).Ξ 0).knot (e 0).castSucc))
          ((x 1 - ((M.patches α).Ξ 1).knot (e 1).castSucc) /
            (((M.patches α).Ξ 1).knot (e 1).succ - ((M.patches α).Ξ 1).knot (e 1).castSucc))
          ((x 2 - ((M.patches α).Ξ 2).knot (e 2).castSucc) /
            (((M.patches α).Ξ 2).knot (e 2).succ - ((M.patches α).Ξ 2).knot (e 2).castSucc))) :=
  ⟨fun α e {_} hx ↦
    ((M.patches α).jacobianDet_pos_of_extracted_coeff_pos
      (hvalid.patches_valid α) (hpos α)).1 e hx,
   fun α e {_} hx ↦
    ((M.patches α).jacobianDet_pos_of_extracted_coeff_pos
      (hvalid.patches_valid α) (hpos α)).2 e hx⟩

private lemma vec3_sum_apply_mp {ι : Type*} (s : Finset ι) (f : ι → Vec3) (c : Fin 3) :
    (∑ i ∈ s, f i) c = ∑ i ∈ s, f i c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_pi_prod_mul_coord {N : Fin 3 → ℕ} (B : ∀ d : Fin 3, Fin (N d) → ℝ)
    (f : Fin 3 → ℕ → ℝ) (c : Fin 3) :
    ∑ j : (∀ d : Fin 3, Fin (N d)), (∏ d : Fin 3, B d (j d)) * f c (j c).val =
      ∏ d : Fin 3, ∑ i : Fin (N d), B d i * (if d = c then f c i.val else 1) := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Fin.prod_univ_three]
  fin_cases c <;> simp

private lemma sum_basis_isOpen_eq_one {kv : KnotVector} (hkv : kv.IsOpen) {t : ℝ}
    (ht0 : kv.firstKnot ≤ t) (ht1 : t < kv.lastKnot) :
    ∑ j : Fin kv.numBasis, basis kv.expandedKnot kv.degree j.val t = 1 := by
  have hnb : 0 < kv.numBasis := by
    have := hkv.two_mul_degree_add_one_le_totalKnots
    have := hkv.totalKnots_eq_numBasis_add
    omega
  have hdeg : kv.degree ≤ kv.numBasis - 1 := by
    have := hkv.two_mul_degree_add_one_le_totalKnots
    have := hkv.totalKnots_eq_numBasis_add
    omega
  have hfirst : kv.expandedKnot kv.degree = kv.firstKnot := by
    refine KnotVector.expandedKnot_eq_of_mem_block kv (i := 0) ?_ ?_
    · rw [KnotVector.prevCumMult_zero]; exact Nat.zero_le _
    · rw [KnotVector.cumMult_zero, hkv.mult_zero]
      exact Nat.lt_succ_self _
  have hlast : kv.expandedKnot ((kv.numBasis - 1) + 1) = kv.lastKnot := by
    rw [show (kv.numBasis - 1) + 1 = kv.numBasis by omega]
    refine KnotVector.expandedKnot_eq_of_mem_block kv (i := Fin.last kv.numIntervals) ?_ ?_
    · rw [KnotVector.prevCumMult_def, KnotVector.cumMult_last, hkv.mult_last,
        KnotVector.numBasis_def]
      omega
    · rw [KnotVector.cumMult_last, hkv.totalKnots_eq_numBasis_add]
      omega
  have hsum := sum_basis_fin_eq_one (KnotVector.expandedKnot_monotone hkv.isAdmissible) hdeg
    (x := t) ⟨by rwa [hfirst], by rwa [hlast]⟩
  let eIdx : Fin ((kv.numBasis - 1) + 1) ≃ Fin kv.numBasis :=
    Fin.castOrderIso (by omega) |>.toEquiv
  rw [← Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl]
  exact hsum

private lemma sum_clampedBasis_isOpen_eq_one {kv : KnotVector} (hkv : kv.IsOpen) {t : ℝ}
    (ht0 : kv.firstKnot ≤ t) (ht1 : t ≤ kv.lastKnot) :
    ∑ j : Fin kv.numBasis,
      clampedBasis kv.expandedKnot kv.degree (kv.numBasis - 1) j.val t = 1 := by
  have hnb : 0 < kv.numBasis := by
    have := hkv.two_mul_degree_add_one_le_totalKnots
    have := hkv.totalKnots_eq_numBasis_add
    omega
  have hfirst : kv.expandedKnot kv.degree = kv.firstKnot := by
    refine KnotVector.expandedKnot_eq_of_mem_block kv (i := 0) ?_ ?_
    · rw [KnotVector.prevCumMult_zero]; exact Nat.zero_le _
    · rw [KnotVector.cumMult_zero, hkv.mult_zero]
      exact Nat.lt_succ_self _
  have hlast : kv.expandedKnot ((kv.numBasis - 1) + 1) = kv.lastKnot := by
    rw [show (kv.numBasis - 1) + 1 = kv.numBasis by omega]
    refine KnotVector.expandedKnot_eq_of_mem_block kv (i := Fin.last kv.numIntervals) ?_ ?_
    · rw [KnotVector.prevCumMult_def, KnotVector.cumMult_last, hkv.mult_last,
        KnotVector.numBasis_def]
      omega
    · rw [KnotVector.cumMult_last, hkv.totalKnots_eq_numBasis_add]
      omega
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · have hlt_kn : kv.expandedKnot kv.degree < kv.expandedKnot ((kv.numBasis - 1) + 1) := by
      rw [hfirst, hlast]
      have h0lt : (0 : Fin (kv.numIntervals + 1)) < Fin.last kv.numIntervals :=
        Fin.mk_lt_mk.mpr hkv.isAdmissible.numIntervals_pos
      exact hkv.isAdmissible.strictMono_knot h0lt
    have hcl : ∀ j : Fin kv.numBasis,
        clampedBasis kv.expandedKnot kv.degree (kv.numBasis - 1) j.val
          (kv.expandedKnot ((kv.numBasis - 1) + 1)) =
          if j.val = kv.numBasis - 1 then 1 else 0 := fun j ↦
      clampedBasis_right hlt_kn j.val
    rw [← hlast]
    simp_rw [hcl]
    rw [Finset.sum_eq_single ⟨kv.numBasis - 1, by omega⟩]
    · simp
    · intro j _ hj
      simp [show j.val ≠ kv.numBasis - 1 from fun h ↦ hj (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hlt' : t < kv.expandedKnot ((kv.numBasis - 1) + 1) := by rwa [hlast]
    simp_rw [clampedBasis_eq_basis_of_lt _ _ _ _ hlt']
    exact sum_basis_isOpen_eq_one hkv ht0 hlt

private lemma sum_filter_le_two (m₀ m₁ : ℕ) :
    (∑ x : Fin 2 with x ≤ 1, ![m₀, m₁] x) = m₀ + m₁ := by
  rw [Finset.sum_filter, Fin.sum_univ_two]
  simp

private lemma sum_filter_le_three_1 (m₀ m₁ m₂ : ℕ) :
    (∑ x : Fin 3 with x ≤ 1, ![m₀, m₁, m₂] x) = m₀ + m₁ := by
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp

private lemma sum_filter_le_three_2 (m₀ m₁ m₂ : ℕ) :
    (∑ x : Fin 3 with x ≤ 2, ![m₀, m₁, m₂] x) = m₀ + m₁ + m₂ := by
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp

private lemma greville_linear_deg1 (a b t : ℝ) (hab : a < b) (ht0 : a ≤ t) (ht1 : t < b) :
    let kv : KnotVector :=
      { numIntervals := 1
        knot := ![a, b]
        mult := ![2, 2]
        degree := 1 }
    ∑ j : Fin kv.numBasis,
      basis kv.expandedKnot 1 j.val t * (if j.val = 0 then a else b) = t := by
  intro kv
  have hnb : kv.numBasis = 2 := by
    simp [kv, KnotVector.numBasis_def, KnotVector.totalKnots_def, Fin.sum_univ_two]
  have hp0 : kv.prevCumMult 0 = 0 := KnotVector.prevCumMult_zero kv
  have hc0 : kv.cumMult 0 = 2 := by rw [KnotVector.cumMult_zero]; rfl
  have hc1 : kv.cumMult 1 = 4 := by
    rw [KnotVector.cumMult_def]; exact sum_filter_le_two 2 2
  have hp1 : kv.prevCumMult 1 = 2 := by rw [KnotVector.prevCumMult_def, hc1]; rfl
  have hexp0 : kv.expandedKnot 0 = a :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 0) (by rw [hp0]) (by rw [hc0]; omega)
  have hexp1 : kv.expandedKnot 1 = a :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 0) (by rw [hp0]; omega) (by rw [hc0]; omega)
  have hexp2 : kv.expandedKnot 2 = b :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 1) (by rw [hp1]) (by rw [hc1]; omega)
  have hexp3 : kv.expandedKnot 3 = b :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 1) (by rw [hp1]; omega) (by rw [hc1]; omega)
  have hb0 : basis kv.expandedKnot 1 0 t = (b - t) / (b - a) := by
    rw [basis_succ_apply]
    simp only [basis_zero_apply, hexp0, hexp1, hexp2, ↓reduceIte, zero_add]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hab.ne')]
    have h12 : a ≤ t ∧ t < b := ⟨ht0, ht1⟩
    simp [h12]
  have hb1 : basis kv.expandedKnot 1 1 t = (t - a) / (b - a) := by
    rw [basis_succ_apply]
    simp only [basis_zero_apply, hexp1, hexp2, hexp3, ↓reduceIte, add_zero]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hab.ne')]
    have h12 : a ≤ t ∧ t < b := ⟨ht0, ht1⟩
    simp [h12]
  let e2 : Fin 2 ≃ Fin kv.numBasis := Fin.castOrderIso hnb.symm |>.toEquiv
  have hs := Fintype.sum_equiv e2
    (fun i : Fin 2 ↦
      basis kv.expandedKnot 1 (e2 i).val t * (if (e2 i).val = 0 then a else b))
    (fun j : Fin kv.numBasis ↦
      basis kv.expandedKnot 1 j.val t * (if j.val = 0 then a else b))
    (fun _ ↦ rfl)
  rw [← hs, Fin.sum_univ_two]
  have hcoe : ∀ i : Fin 2, (e2 i).val = i.val := fun _ ↦ rfl
  simp only [hcoe, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
  rw [hb0, hb1]
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp [hne]; ring

private lemma greville_deg2_unit (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    let kv : KnotVector :=
      { numIntervals := 1
        knot := ![0, 1]
        mult := ![3, 3]
        degree := 2 }
    ∑ j : Fin kv.numBasis,
      basis kv.expandedKnot 2 j.val t * ((j.val : ℝ) / 2) = t := by
  intro kv
  have hnb : kv.numBasis = 3 := by
    simp [kv, KnotVector.numBasis_def, KnotVector.totalKnots_def, Fin.sum_univ_two]
  have hp0 : kv.prevCumMult 0 = 0 := KnotVector.prevCumMult_zero kv
  have hc0 : kv.cumMult 0 = 3 := by rw [KnotVector.cumMult_zero]; rfl
  have hc1 : kv.cumMult 1 = 6 := by
    rw [KnotVector.cumMult_def]; exact sum_filter_le_two 3 3
  have hp1 : kv.prevCumMult 1 = 3 := by rw [KnotVector.prevCumMult_def, hc1]; rfl
  have hexp0 : kv.expandedKnot 0 = 0 :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 0) (by rw [hp0]) (by rw [hc0]; omega)
  have hexp1 : kv.expandedKnot 1 = 0 :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 0) (by rw [hp0]; omega) (by rw [hc0]; omega)
  have hexp2 : kv.expandedKnot 2 = 0 :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 0) (by rw [hp0]; omega) (by rw [hc0]; omega)
  have hexp3 : kv.expandedKnot 3 = 1 :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 1) (by rw [hp1]) (by rw [hc1]; omega)
  have hexp4 : kv.expandedKnot 4 = 1 :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 1) (by rw [hp1]; omega) (by rw [hc1]; omega)
  have hexp5 : kv.expandedKnot 5 = 1 :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 1) (by rw [hp1]; omega) (by rw [hc1]; omega)
  have hb02 : basis kv.expandedKnot 0 2 t = 1 := by
    rw [basis_zero_apply, hexp2, hexp3]; simp [ht0, ht1]
  have hb01 : basis kv.expandedKnot 0 1 t = 0 := by
    rw [basis_zero_apply, hexp1, hexp2]; simp
  have hb03 : basis kv.expandedKnot 0 3 t = 0 := by
    rw [basis_zero_apply, hexp3, hexp4]; simp
  have hb04 : basis kv.expandedKnot 0 4 t = 0 := by
    rw [basis_zero_apply, hexp4, hexp5]; simp
  have hb11 : basis kv.expandedKnot 1 1 t = 1 - t := by
    rw [basis_succ_apply, hexp1, hexp2, hexp3, hb01, hb02]; norm_num
  have hb12 : basis kv.expandedKnot 1 2 t = t := by
    rw [basis_succ_apply, hexp2, hexp3, hexp4, hb02, hb03]; norm_num
  have hb10 : basis kv.expandedKnot 1 0 t = 0 := by
    rw [basis_succ_apply, hexp0, hexp1, hexp2, hb01]; simp
  have hb13 : basis kv.expandedKnot 1 3 t = 0 := by
    rw [basis_succ_apply, hexp3, hexp4, hexp5, hb03, hb04]; simp
  have hb20 : basis kv.expandedKnot 2 0 t = (1 - t) ^ 2 := by
    rw [basis_succ_apply, hexp0, hexp2, hexp1, hexp3, hb10, hb11]; simp; ring
  have hb21 : basis kv.expandedKnot 2 1 t = 2 * t * (1 - t) := by
    rw [basis_succ_apply, hexp1, hexp3, hexp2, hexp4, hb11, hb12]; simp; ring
  have hb22 : basis kv.expandedKnot 2 2 t = t ^ 2 := by
    rw [basis_succ_apply, hexp2, hexp4, hexp3, hexp5, hb12, hb13]; simp; ring
  let e3 : Fin 3 ≃ Fin kv.numBasis := Fin.castOrderIso hnb.symm |>.toEquiv
  have hs := Fintype.sum_equiv e3
    (fun i : Fin 3 ↦ basis kv.expandedKnot 2 (e3 i).val t * (((e3 i).val : ℝ) / 2))
    (fun j : Fin kv.numBasis ↦ basis kv.expandedKnot 2 j.val t * ((j.val : ℝ) / 2))
    (fun _ ↦ rfl)
  rw [← hs, Fin.sum_univ_three]
  have hcoe : ∀ i : Fin 3, (e3 i).val = i.val := fun _ ↦ rfl
  simp only [hcoe, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [hb20, hb21, hb22]
  ring

private lemma greville_deg2_repeated (t : ℝ) (ht0 : 1 ≤ t) (ht1 : t < 3) :
    let kv : KnotVector :=
      { numIntervals := 2
        knot := ![1, 2, 3]
        mult := ![3, 2, 3]
        degree := 2 }
    ∑ j : Fin kv.numBasis,
      basis kv.expandedKnot 2 j.val t * (1 + (j.val : ℝ) / 2) = t := by
  intro kv
  have hnb : kv.numBasis = 5 := by
    simp [kv, KnotVector.numBasis_def, KnotVector.totalKnots_def, Fin.sum_univ_three]
  have hp0 : kv.prevCumMult 0 = 0 := KnotVector.prevCumMult_zero kv
  have hc0 : kv.cumMult 0 = 3 := by rw [KnotVector.cumMult_zero]; rfl
  have hc1 : kv.cumMult 1 = 5 := by
    rw [KnotVector.cumMult_def]; exact sum_filter_le_three_1 3 2 3
  have hp1 : kv.prevCumMult 1 = 3 := by rw [KnotVector.prevCumMult_def, hc1]; rfl
  have hc2 : kv.cumMult 2 = 8 := by
    rw [KnotVector.cumMult_def]; exact sum_filter_le_three_2 3 2 3
  have hp2 : kv.prevCumMult 2 = 5 := by rw [KnotVector.prevCumMult_def, hc2]; rfl
  have h0 : kv.expandedKnot 0 = 1 :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 0) (by rw [hp0]) (by rw [hc0]; omega)
  have h1 : kv.expandedKnot 1 = 1 :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 0) (by rw [hp0]; omega) (by rw [hc0]; omega)
  have h2 : kv.expandedKnot 2 = 1 :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 0) (by rw [hp0]; omega) (by rw [hc0]; omega)
  have h3 : kv.expandedKnot 3 = 2 :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 1) (by rw [hp1]) (by rw [hc1]; omega)
  have h4 : kv.expandedKnot 4 = 2 :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 1) (by rw [hp1]; omega) (by rw [hc1]; omega)
  have h5 : kv.expandedKnot 5 = 3 :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 2) (by rw [hp2]) (by rw [hc2]; omega)
  have h6 : kv.expandedKnot 6 = 3 :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 2) (by rw [hp2]; omega) (by rw [hc2]; omega)
  have h7 : kv.expandedKnot 7 = 3 :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 2) (by rw [hp2]; omega) (by rw [hc2]; omega)
  let e5 : Fin 5 ≃ Fin kv.numBasis := Fin.castOrderIso hnb.symm |>.toEquiv
  have hs := Fintype.sum_equiv e5
    (fun i : Fin 5 ↦ basis kv.expandedKnot 2 (e5 i).val t * (1 + ((e5 i).val : ℝ) / 2))
    (fun j : Fin kv.numBasis ↦ basis kv.expandedKnot 2 j.val t * (1 + (j.val : ℝ) / 2))
    (fun _ ↦ rfl)
  rw [← hs, Fin.sum_univ_five]
  have hcoe : ∀ i : Fin 5, (e5 i).val = i.val := fun _ ↦ rfl
  simp only [hcoe, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
  rcases lt_or_ge t 2 with hlt2 | hge2
  · have hb00 : basis kv.expandedKnot 0 0 t = 0 := by rw [basis_zero_apply, h0, h1]; simp
    have hb01 : basis kv.expandedKnot 0 1 t = 0 := by rw [basis_zero_apply, h1, h2]; simp
    have hb02 : basis kv.expandedKnot 0 2 t = 1 := by
      rw [basis_zero_apply, h2, h3]; simp [ht0, hlt2]
    have hb03 : basis kv.expandedKnot 0 3 t = 0 := by rw [basis_zero_apply, h3, h4]; simp
    have hb04 : basis kv.expandedKnot 0 4 t = 0 := by
      rw [basis_zero_apply, h4, h5]; simp [show ¬ (2 ≤ t) by linarith]
    have hb05 : basis kv.expandedKnot 0 5 t = 0 := by
      rw [basis_zero_apply, h5, h6]; simp
    have hb06 : basis kv.expandedKnot 0 6 t = 0 := by
      rw [basis_zero_apply, h6, h7]; simp
    have hb10 : basis kv.expandedKnot 1 0 t = 0 := by
      rw [basis_succ_apply, h0, h1, h2, hb00, hb01]; simp
    have hb11 : basis kv.expandedKnot 1 1 t = 2 - t := by
      rw [basis_succ_apply, h1, h2, h3, hb01, hb02]; norm_num
    have hb12 : basis kv.expandedKnot 1 2 t = t - 1 := by
      rw [basis_succ_apply, h2, h3, h4, hb02, hb03]; norm_num
    have hb13 : basis kv.expandedKnot 1 3 t = 0 := by
      rw [basis_succ_apply, h3, h4, h5, hb03, hb04]; simp
    have hb14 : basis kv.expandedKnot 1 4 t = 0 := by
      rw [basis_succ_apply, h4, h5, h6, hb04, hb05]; simp
    have hb15 : basis kv.expandedKnot 1 5 t = 0 := by
      rw [basis_succ_apply, h5, h6, h7, hb05, hb06]; simp
    have hb20 : basis kv.expandedKnot 2 0 t = (2 - t) ^ 2 := by
      rw [basis_succ_apply, h0, h2, h1, h3, hb10, hb11]; norm_num; ring
    have hb21 : basis kv.expandedKnot 2 1 t = 2 * (t - 1) * (2 - t) := by
      rw [basis_succ_apply, h1, h3, h2, h4, hb11, hb12]; norm_num; ring
    have hb22 : basis kv.expandedKnot 2 2 t = (t - 1) ^ 2 := by
      rw [basis_succ_apply, h2, h4, h3, h5, hb12, hb13]; norm_num; ring
    have hb23 : basis kv.expandedKnot 2 3 t = 0 := by
      rw [basis_succ_apply, h3, h5, h4, h6, hb13, hb14]; simp
    have hb24 : basis kv.expandedKnot 2 4 t = 0 := by
      rw [basis_succ_apply, h4, h6, h5, h7, hb14, hb15]; simp
    rw [hb20, hb21, hb22, hb23, hb24]; norm_num; ring
  · have hb00 : basis kv.expandedKnot 0 0 t = 0 := by rw [basis_zero_apply, h0, h1]; simp
    have hb01 : basis kv.expandedKnot 0 1 t = 0 := by rw [basis_zero_apply, h1, h2]; simp
    have hb02 : basis kv.expandedKnot 0 2 t = 0 := by
      rw [basis_zero_apply, h2, h3]; simp [show ¬ (t < 2) by linarith]
    have hb03 : basis kv.expandedKnot 0 3 t = 0 := by rw [basis_zero_apply, h3, h4]; simp
    have hb04 : basis kv.expandedKnot 0 4 t = 1 := by
      rw [basis_zero_apply, h4, h5]; simp [hge2, ht1]
    have hb05 : basis kv.expandedKnot 0 5 t = 0 := by rw [basis_zero_apply, h5, h6]; simp
    have hb06 : basis kv.expandedKnot 0 6 t = 0 := by rw [basis_zero_apply, h6, h7]; simp
    have hb10 : basis kv.expandedKnot 1 0 t = 0 := by
      rw [basis_succ_apply, h0, h1, h2, hb00, hb01]; simp
    have hb11 : basis kv.expandedKnot 1 1 t = 0 := by
      rw [basis_succ_apply, h1, h2, h3, hb01, hb02]; simp
    have hb12 : basis kv.expandedKnot 1 2 t = 0 := by
      rw [basis_succ_apply, h2, h3, h4, hb02, hb03]; simp
    have hb13 : basis kv.expandedKnot 1 3 t = 3 - t := by
      rw [basis_succ_apply, h3, h4, h5, hb03, hb04]; norm_num
    have hb14 : basis kv.expandedKnot 1 4 t = t - 2 := by
      rw [basis_succ_apply, h4, h5, h6, hb04, hb05]; norm_num
    have hb15 : basis kv.expandedKnot 1 5 t = 0 := by
      rw [basis_succ_apply, h5, h6, h7, hb05, hb06]; simp
    have hb20 : basis kv.expandedKnot 2 0 t = 0 := by
      rw [basis_succ_apply, h0, h2, h1, h3, hb10, hb11]; simp
    have hb21 : basis kv.expandedKnot 2 1 t = 0 := by
      rw [basis_succ_apply, h1, h3, h2, h4, hb11, hb12]; simp
    have hb22 : basis kv.expandedKnot 2 2 t = (3 - t) ^ 2 := by
      rw [basis_succ_apply, h2, h4, h3, h5, hb12, hb13]; norm_num; ring
    have hb23 : basis kv.expandedKnot 2 3 t = 2 * (t - 2) * (3 - t) := by
      rw [basis_succ_apply, h3, h5, h4, h6, hb13, hb14]; norm_num; ring
    have hb24 : basis kv.expandedKnot 2 4 t = (t - 2) ^ 2 := by
      rw [basis_succ_apply, h4, h6, h5, h7, hb14, hb15]; norm_num; ring
    rw [hb20, hb21, hb22, hb23, hb24]; norm_num; ring

private lemma sum_clamped_deg1_face (a b t : ℝ) (hab : a < b) (ht0 : a ≤ t) (ht1 : t ≤ b) :
    let kv : KnotVector :=
      { numIntervals := 1
        knot := ![a, b]
        mult := ![2, 2]
        degree := 1 }
    ∑ j : Fin kv.numBasis,
      clampedBasis kv.expandedKnot 1 (kv.numBasis - 1) j.val t *
        (if j.val = 0 then a else b) = t := by
  intro kv
  have hnb : kv.numBasis = 2 := by
    simp [kv, KnotVector.numBasis_def, KnotVector.totalKnots_def, Fin.sum_univ_two]
  have hp0 : kv.prevCumMult 0 = 0 := KnotVector.prevCumMult_zero kv
  have hc0 : kv.cumMult 0 = 2 := by rw [KnotVector.cumMult_zero]; rfl
  have hc1 : kv.cumMult 1 = 4 := by
    rw [KnotVector.cumMult_def]; exact sum_filter_le_two 2 2
  have hp1 : kv.prevCumMult 1 = 2 := by rw [KnotVector.prevCumMult_def, hc1]; rfl
  have hexp2 : kv.expandedKnot 2 = b :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 1) (by rw [hp1]) (by rw [hc1]; omega)
  have hexp1 : kv.expandedKnot 1 = a :=
    KnotVector.expandedKnot_eq_of_mem_block kv (i := 0) (by rw [hp0]; omega) (by rw [hc0]; omega)
  rcases eq_or_lt_of_le ht1 with htb | ht_lt
  · subst htb
    have hlast : kv.expandedKnot ((kv.numBasis - 1) + 1) = t := by
      rw [show (kv.numBasis - 1) + 1 = 2 by omega, hexp2]
    have hlt' : kv.expandedKnot 1 < kv.expandedKnot ((kv.numBasis - 1) + 1) := by
      rw [hexp1, hlast]; exact hab
    let e2 : Fin 2 ≃ Fin kv.numBasis := Fin.castOrderIso hnb.symm |>.toEquiv
    have hs := Fintype.sum_equiv e2
      (fun i : Fin 2 ↦
        clampedBasis kv.expandedKnot 1 (kv.numBasis - 1) (e2 i).val t *
          (if (e2 i).val = 0 then a else t))
      (fun j : Fin kv.numBasis ↦
        clampedBasis kv.expandedKnot 1 (kv.numBasis - 1) j.val t *
          (if j.val = 0 then a else t))
      (fun _ ↦ rfl)
    rw [← hs, Fin.sum_univ_two]
    have hcoe : ∀ i : Fin 2, (e2 i).val = i.val := fun _ ↦ rfl
    simp only [hcoe, Fin.val_zero, Fin.val_one]
    rw [← hlast, clampedBasis_right hlt' 0, clampedBasis_right hlt' 1]
    simp [hnb]
  · have hlt' : t < kv.expandedKnot ((kv.numBasis - 1) + 1) := by
      rw [show (kv.numBasis - 1) + 1 = 2 by omega, hexp2]; exact ht_lt
    have hcl : ∀ j : Fin kv.numBasis,
        clampedBasis kv.expandedKnot 1 (kv.numBasis - 1) j.val t =
          basis kv.expandedKnot 1 j.val t := fun j ↦
      clampedBasis_eq_basis_of_lt _ _ _ _ hlt'
    simp_rw [hcl]
    exact greville_linear_deg1 a b t hab ht0 ht_lt

private lemma evalBezierVolMixed_affine_deg01 (a₀ a₁ a₂ : ℝ)
    (n₀ n₁ n₂ : ℕ) (hn₀ : n₀ = 0 ∨ n₀ = 1) (hn₁ : n₁ = 0 ∨ n₁ = 1) (hn₂ : n₂ = 0 ∨ n₂ = 1)
    (u v w : ℝ) :
    evalBezierVolMixed (n₀ + 1) (n₁ + 1) (n₂ + 1)
      (fun i j l ↦ mkVec3 (a₀ + (i : ℝ) / ((n₀ + 1 : ℕ) : ℝ))
        (a₁ + (j : ℝ) / ((n₁ + 1 : ℕ) : ℝ)) (a₂ + (l : ℝ) / ((n₂ + 1 : ℕ) : ℝ)))
      u v w = mkVec3 (a₀ + u) (a₁ + v) (a₂ + w) := by
  have hsum1 : ∀ (n : ℕ), n = 0 ∨ n = 1 → ∀ (a t : ℝ),
      ∑ i : Fin ((n + 1) + 1),
        bernsteinEval (n + 1) i t * (a + (i.val : ℝ) / ((n + 1 : ℕ) : ℝ)) = a + t := by
    rintro n (rfl | rfl) a t
    · simp [Fin.sum_univ_two, bernsteinEval_def]; ring
    · simp [Fin.sum_univ_three, bernsteinEval_def]; ring
  have hsum_pou : ∀ (n : ℕ) (t : ℝ), ∑ i : Fin ((n + 1) + 1), bernsteinEval (n + 1) i t = 1 :=
    fun n t ↦ sum_bernsteinEval (n + 1) t
  have hfactor3 : ∀ {d₀ d₁ d₂ : ℕ} (f₀ : Fin (d₀ + 1) → ℝ) (f₁ : Fin (d₁ + 1) → ℝ)
      (f₂ : Fin (d₂ + 1) → ℝ),
      (∑ i : Fin (d₀ + 1), ∑ j : Fin (d₁ + 1), ∑ l : Fin (d₂ + 1),
        f₀ i * f₁ j * f₂ l) =
        (∑ i : Fin (d₀ + 1), f₀ i) * (∑ j : Fin (d₁ + 1), f₁ j) * (∑ l : Fin (d₂ + 1), f₂ l) := by
    intro d₀ d₁ d₂ f₀ f₁ f₂
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  ext c
  rw [evalBezierVolMixed_def, vec3_sum_apply_mp]
  simp_rw [vec3_sum_apply_mp, PiLp.smul_apply, smul_eq_mul]
  fin_cases c
  · simp only [Fin.zero_eta, mkVec3_apply_zero]
    have hA : (∑ i : Fin ((n₀ + 1) + 1), bernsteinEval (n₀ + 1) i u *
        (a₀ + (i.val : ℝ) / ((n₀ + 1 : ℕ) : ℝ))) = a₀ + u := hsum1 n₀ hn₀ a₀ u
    simp_rw [show ∀ (i : Fin ((n₀ + 1) + 1)) (j : Fin ((n₁ + 1) + 1)) (l : Fin ((n₂ + 1) + 1)),
        bernsteinEval (n₀ + 1) i u * bernsteinEval (n₁ + 1) j v *
          bernsteinEval (n₂ + 1) l w * (a₀ + (i.val : ℝ) / ((n₀ + 1 : ℕ) : ℝ)) =
        (bernsteinEval (n₀ + 1) i u * (a₀ + (i.val : ℝ) / ((n₀ + 1 : ℕ) : ℝ))) *
          bernsteinEval (n₁ + 1) j v * bernsteinEval (n₂ + 1) l w by intros; ring]
    rw [hfactor3, hA, hsum_pou, hsum_pou]
    ring
  · simp only [Fin.mk_one, mkVec3_apply_one]
    have hB : (∑ j : Fin ((n₁ + 1) + 1), bernsteinEval (n₁ + 1) j v *
        (a₁ + (j.val : ℝ) / ((n₁ + 1 : ℕ) : ℝ))) = a₁ + v := hsum1 n₁ hn₁ a₁ v
    simp_rw [show ∀ (i : Fin ((n₀ + 1) + 1)) (j : Fin ((n₁ + 1) + 1)) (l : Fin ((n₂ + 1) + 1)),
        bernsteinEval (n₀ + 1) i u * bernsteinEval (n₁ + 1) j v *
          bernsteinEval (n₂ + 1) l w * (a₁ + (j.val : ℝ) / ((n₁ + 1 : ℕ) : ℝ)) =
        bernsteinEval (n₀ + 1) i u *
          (bernsteinEval (n₁ + 1) j v * (a₁ + (j.val : ℝ) / ((n₁ + 1 : ℕ) : ℝ))) *
          bernsteinEval (n₂ + 1) l w by intros; ring]
    rw [hfactor3, hB, hsum_pou, hsum_pou]
    ring
  · simp only [Fin.reduceFinMk, mkVec3_apply_two]
    have hC : (∑ l : Fin ((n₂ + 1) + 1), bernsteinEval (n₂ + 1) l w *
        (a₂ + (l.val : ℝ) / ((n₂ + 1 : ℕ) : ℝ))) = a₂ + w := hsum1 n₂ hn₂ a₂ w
    simp_rw [show ∀ (i : Fin ((n₀ + 1) + 1)) (j : Fin ((n₁ + 1) + 1)) (l : Fin ((n₂ + 1) + 1)),
        bernsteinEval (n₀ + 1) i u * bernsteinEval (n₁ + 1) j v *
          bernsteinEval (n₂ + 1) l w * (a₂ + (l.val : ℝ) / ((n₂ + 1 : ℕ) : ℝ)) =
        bernsteinEval (n₀ + 1) i u * bernsteinEval (n₁ + 1) j v *
          (bernsteinEval (n₂ + 1) l w * (a₂ + (l.val : ℝ) / ((n₂ + 1 : ℕ) : ℝ))) by intros; ring]
    rw [hfactor3, hC, hsum_pou, hsum_pou]
    ring

private lemma jacobianBezierCoeffMixed_affine_pos (n₀ n₁ n₂ : ℕ) (a₀ a₁ a₂ : ℝ)
    (P : Fin (n₀ + 2) → Fin (n₁ + 2) → Fin (n₂ + 2) → Vec3)
    (hP : ∀ i j l, P i j l = mkVec3 (a₀ + (i : ℝ) / ((n₀ + 1 : ℕ) : ℝ))
      (a₁ + (j : ℝ) / ((n₁ + 1 : ℕ) : ℝ)) (a₂ + (l : ℝ) / ((n₂ + 1 : ℕ) : ℝ)))
    (p' : Fin (3 * n₀ + 3)) (q' : Fin (3 * n₁ + 3)) (r' : Fin (3 * n₂ + 3)) :
    0 < jacobianBezierCoeffMixed n₀ n₁ n₂ P p' q' r' := by
  refine jacobianBezierCoeffMixed_pos_of_detDiffMixed_pos n₀ n₁ n₂ P ?_ p' q' r'
  intro i₁ j₁ k₁ i₂ j₂ k₂ i₃ j₃ k₃
  have h0 : ((n₀ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : ((n₁ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((n₂ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hu : P i₁.succ j₁ k₁ - P i₁.castSucc j₁ k₁ =
      mkVec3 (1 / ((n₀ + 1 : ℕ) : ℝ)) 0 0 := by
    ext c; fin_cases c <;> simp [hP]; field_simp [h0]; ring
  have hv : P i₂ j₂.succ k₂ - P i₂ j₂.castSucc k₂ =
      mkVec3 0 (1 / ((n₁ + 1 : ℕ) : ℝ)) 0 := by
    ext c; fin_cases c <;> simp [hP]; field_simp [h1]; ring
  have hw : P i₃ j₃ k₃.succ - P i₃ j₃ k₃.castSucc =
      mkVec3 0 0 (1 / ((n₂ + 1 : ℕ) : ℝ)) := by
    ext c; fin_cases c <;> simp [hP]; field_simp [h2]; ring
  rw [detDiffMixed_def, hu, hv, hw, det3_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
  field_simp [h0, h1, h2]
  norm_num

/-- **Concrete multi-patch, mixed-degree, repeated-interior-knot regularity witness**:
Two joined B-spline patches (`ι = Fin 2`) meeting along `x = 1`:
- Patch `0` has mixed degree `(1, 2, 1)` on `[0, 1] × [0, 1] × [0, 1]`,
- Patch `1` has mixed degree `(2, 1, 2)` on `[1, 3] × [0, 1] × [0, 1]` with a repeated interior
  knot `2` of multiplicity `2 = degree` (`C^0` interior knot, 2 spans `[1, 2]` and `[2, 3]`),
both patches agree identically across the interface `u₀ = 1 ↔ u₁ = 0`, and every extracted
mixed-degree Bézier element has strictly positive Jacobian Bézier coefficients and strictly
positive Jacobian determinant on both open and closed elements. -/
theorem multiPatch_mixedDegree_repeatedKnot_witness :
    let kv01 : KnotVector := ⟨1, ![0, 1], ![2, 2], 1⟩
    let kv02 : KnotVector := ⟨1, ![0, 1], ![3, 3], 2⟩
    let kv12 : KnotVector := ⟨2, ![1, 2, 3], ![3, 2, 3], 2⟩
    let P0 : BSplinePatch :=
      { n := ![0, 1, 0]
        Ξ := ![kv01, kv02, kv01]
        Q := fun j ↦ mkVec3 ((j 0).val : ℝ) (((j 1).val : ℝ) / 2) ((j 2).val : ℝ) }
    let P1 : BSplinePatch :=
      { n := ![1, 0, 1]
        Ξ := ![kv12, kv01, kv02]
        Q := fun j ↦ mkVec3 (1 + ((j 0).val : ℝ) / 2) ((j 1).val : ℝ) (((j 2).val : ℝ) / 2) }
    let ifc : PatchInterface (Fin 2) :=
      { src := 0, dst := 1, srcFace := (0, true), dstFace := (0, false), faceMap := id }
    let M : MultiPatchBSplineVol (Fin 2) :=
      { patches := ![P0, P1], interfaces := [ifc] }
    ∃ hvalid : M.IsValid,
      (∀ (α : Fin 2) (e : ∀ d : Fin 3, Fin ((M.patches α).Ξ d).numIntervals)
        (p' : Fin (3 * (M.patches α).n 0 + 3))
        (q' : Fin (3 * (M.patches α).n 1 + 3))
        (r' : Fin (3 * (M.patches α).n 2 + 3)),
        0 < jacobianBezierCoeffMixed ((M.patches α).n 0) ((M.patches α).n 1)
          ((M.patches α).n 2) ((M.patches α).extractedBezier (hvalid.patches_valid α) e)
          p' q' r') ∧
      (∀ (α : Fin 2) (e : ∀ d : Fin 3, Fin ((M.patches α).Ξ d).numIntervals) {x : Vec3},
        (∀ d : Fin 3,
          x d ∈ Set.Ioo (((M.patches α).Ξ d).knot (e d).castSucc)
            (((M.patches α).Ξ d).knot (e d).succ)) →
          0 < jacobianDet (fun p' q' r' ↦ (M.patches α).eval (mkVec3 p' q' r'))
            (x 0) (x 1) (x 2)) ∧
      (∀ (α : Fin 2) (e : ∀ d : Fin 3, Fin ((M.patches α).Ξ d).numIntervals) {x : Vec3},
        (∀ d : Fin 3, x d ∈ ((M.patches α).Ξ d).knotSpan (e d)) →
          0 < jacobianDet
            (evalBezierVolMixed ((M.patches α).n 0 + 1) ((M.patches α).n 1 + 1)
              ((M.patches α).n 2 + 1)
              ((M.patches α).extractedBezier (hvalid.patches_valid α) e))
            ((x 0 - ((M.patches α).Ξ 0).knot (e 0).castSucc) /
              (((M.patches α).Ξ 0).knot (e 0).succ - ((M.patches α).Ξ 0).knot (e 0).castSucc))
            ((x 1 - ((M.patches α).Ξ 1).knot (e 1).castSucc) /
              (((M.patches α).Ξ 1).knot (e 1).succ - ((M.patches α).Ξ 1).knot (e 1).castSucc))
            ((x 2 - ((M.patches α).Ξ 2).knot (e 2).castSucc) /
              (((M.patches α).Ξ 2).knot (e 2).succ -
                ((M.patches α).Ξ 2).knot (e 2).castSucc))) := by
  intro kv01 kv02 kv12 P0 P1 ifc M
  have hkv01 : kv01.IsOpen := by
    refine ⟨⟨by decide, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩,
      rfl, rfl, fun i h0 h1 ↦ by dsimp [kv01] at h1; omega⟩
    · fin_cases i <;> fin_cases j <;> simp_all [kv01]
    · fin_cases i <;> simp [kv01]
    · fin_cases i <;> simp [kv01]
  have hkv02 : kv02.IsOpen := by
    refine ⟨⟨by decide, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩,
      rfl, rfl, fun i h0 h1 ↦ by dsimp [kv02] at h1; omega⟩
    · fin_cases i <;> fin_cases j <;> simp_all [kv02]
    · fin_cases i <;> simp [kv02]
    · fin_cases i <;> simp [kv02]
  have hkv12 : kv12.IsOpen := by
    refine ⟨⟨by decide, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩,
      rfl, rfl, fun i h0 h1 ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [kv12]; norm_num
    · fin_cases i <;> simp [kv12]
    · fin_cases i <;> simp [kv12]
    · fin_cases i <;> simp [kv12] at h0 h1 ⊢
  have hP0 : P0.IsValid := fun d ↦ by
    fin_cases d <;> simp [P0, kv01, kv02, hkv01, hkv02]
  have hP1 : P1.IsValid := fun d ↦ by
    fin_cases d <;> simp [P1, kv01, kv02, kv12, hkv01, hkv02, hkv12]
  have hpatches : ∀ α : Fin 2, (M.patches α).IsValid := fun α ↦ by
    fin_cases α <;> simp [M, hP0, hP1]
  have hnb01 : kv01.numBasis = 2 := by
    simp [kv01, KnotVector.numBasis_def, KnotVector.totalKnots_def, Fin.sum_univ_two]
  have hnb02 : kv02.numBasis = 3 := by
    simp [kv02, KnotVector.numBasis_def, KnotVector.totalKnots_def, Fin.sum_univ_two]
  have hnb12 : kv12.numBasis = 5 := by
    simp [kv12, KnotVector.numBasis_def, KnotVector.totalKnots_def, Fin.sum_univ_three]
  have hgrev01_cast : ∀ t : ℝ, 0 ≤ t → t < 1 →
      ∑ j : Fin kv01.numBasis, basis kv01.expandedKnot 1 j.val t * (j.val : ℝ) = t := by
    intro t ht0 ht1
    have h1 := greville_linear_deg1 0 1 t (by norm_num) ht0 ht1
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h1
    have hj : j.val < 2 := lt_of_lt_of_eq j.isLt hnb01
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj0 | hj1
    · have : j.val = 0 := by omega
      simp [this, kv01]
    · have : j.val = 1 := by omega
      simp [this, kv01]
  have hgrev01_clamped : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∑ j : Fin kv01.numBasis,
        clampedBasis kv01.expandedKnot 1 (kv01.numBasis - 1) j.val t * (j.val : ℝ) = t := by
    intro t ht0 ht1
    have h1 := sum_clamped_deg1_face 0 1 t (by norm_num) ht0 ht1
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h1
    have hj : j.val < 2 := lt_of_lt_of_eq j.isLt hnb01
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj0 | hj1
    · have : j.val = 0 := by omega
      simp [this, kv01]
    · have : j.val = 1 := by omega
      simp [this, kv01]
  have hP0_eval : ∀ x : Vec3, (∀ d : Fin 3, 0 ≤ x d ∧ x d < 1) → P0.eval x = x := by
    intro x hx
    ext c
    rw [BSplinePatch.eval, bsplineVolMixed_def, vec3_sum_apply_mp]
    simp_rw [tensorBasisOn_apply, PiLp.smul_apply, smul_eq_mul]
    have hsum_pou : ∀ d : Fin 3,
        ∑ i : Fin (P0.Ξ d).numBasis,
          basis (P0.Ξ d).expandedKnot (P0.n d + 1) i.val (x d) = 1 := fun d ↦ by
      fin_cases d
      · exact sum_basis_isOpen_eq_one hkv01 (hx 0).1 (hx 0).2
      · exact sum_basis_isOpen_eq_one hkv02 (hx 1).1 (hx 1).2
      · exact sum_basis_isOpen_eq_one hkv01 (hx 2).1 (hx 2).2
    let B0 : ∀ d : Fin 3, Fin (P0.Ξ d).numBasis → ℝ :=
      fun d i ↦ basis (P0.Ξ d).expandedKnot (P0.n d + 1) i.val (x d)
    let f0 : Fin 3 → ℕ → ℝ := fun d k ↦
      match d.val with
      | 0 => (k : ℝ)
      | 1 => (k : ℝ) / 2
      | _ => (k : ℝ)
    have hQ : ∀ j (c : Fin 3), P0.Q j c = f0 c (j c).val := fun j c ↦ by
      fin_cases c <;> simp [P0, f0]
    simp_rw [hQ _ c]
    change (∑ j : (∀ d : Fin 3, Fin (P0.Ξ d).numBasis),
      (∏ d : Fin 3, B0 d (j d)) * f0 c (j c).val) = x c
    rw [sum_pi_prod_mul_coord B0 f0 c]
    fin_cases c
    · simp only [Fin.prod_univ_three, Fin.zero_eta, ↓reduceIte,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
      have f1 : ∑ i : Fin (P0.Ξ 1).numBasis, B0 1 i * 1 = 1 := by
        simpa [B0] using hsum_pou 1
      have f2 : ∑ i : Fin (P0.Ξ 2).numBasis, B0 2 i * 1 = 1 := by
        simpa [B0] using hsum_pou 2
      have f0' : ∑ i : Fin (P0.Ξ 0).numBasis, B0 0 i * f0 0 i.val = x 0 :=
        hgrev01_cast (x 0) (hx 0).1 (hx 0).2
      rw [f0', f1, f2]; ring
    · simp only [Fin.prod_univ_three, Fin.mk_one, ↓reduceIte,
        show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide]
      have f0' : ∑ i : Fin (P0.Ξ 0).numBasis, B0 0 i * 1 = 1 := by
        simpa [B0] using hsum_pou 0
      have f2 : ∑ i : Fin (P0.Ξ 2).numBasis, B0 2 i * 1 = 1 := by
        simpa [B0] using hsum_pou 2
      have f1 : ∑ i : Fin (P0.Ξ 1).numBasis, B0 1 i * f0 1 i.val = x 1 :=
        greville_deg2_unit (x 1) (hx 1).1 (hx 1).2
      rw [f0', f1, f2]; ring
    · simp only [Fin.prod_univ_three, Fin.reduceFinMk, ↓reduceIte,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
      have f0' : ∑ i : Fin (P0.Ξ 0).numBasis, B0 0 i * 1 = 1 := by
        simpa [B0] using hsum_pou 0
      have f1 : ∑ i : Fin (P0.Ξ 1).numBasis, B0 1 i * 1 = 1 := by
        simpa [B0] using hsum_pou 1
      have f2 : ∑ i : Fin (P0.Ξ 2).numBasis, B0 2 i * f0 2 i.val = x 2 :=
        hgrev01_cast (x 2) (hx 2).1 (hx 2).2
      rw [f0', f1, f2]; ring
  have hP1_eval : ∀ x : Vec3,
      (1 ≤ x 0 ∧ x 0 < 3) → (0 ≤ x 1 ∧ x 1 < 1) → (0 ≤ x 2 ∧ x 2 < 1) →
      P1.eval x = x := by
    intro x hx0 hx1 hx2
    ext c
    rw [BSplinePatch.eval, bsplineVolMixed_def, vec3_sum_apply_mp]
    simp_rw [tensorBasisOn_apply, PiLp.smul_apply, smul_eq_mul]
    have hsum_pou : ∀ d : Fin 3,
        ∑ i : Fin (P1.Ξ d).numBasis,
          basis (P1.Ξ d).expandedKnot (P1.n d + 1) i.val (x d) = 1 := fun d ↦ by
      fin_cases d
      · exact sum_basis_isOpen_eq_one hkv12 hx0.1 hx0.2
      · exact sum_basis_isOpen_eq_one hkv01 hx1.1 hx1.2
      · exact sum_basis_isOpen_eq_one hkv02 hx2.1 hx2.2
    let B1 : ∀ d : Fin 3, Fin (P1.Ξ d).numBasis → ℝ :=
      fun d i ↦ basis (P1.Ξ d).expandedKnot (P1.n d + 1) i.val (x d)
    let f1 : Fin 3 → ℕ → ℝ := fun d k ↦
      match d.val with
      | 0 => 1 + (k : ℝ) / 2
      | 1 => (k : ℝ)
      | _ => (k : ℝ) / 2
    have hQ : ∀ j (c : Fin 3), P1.Q j c = f1 c (j c).val := fun j c ↦ by
      fin_cases c <;> simp [P1, f1]
    simp_rw [hQ _ c]
    change (∑ j : (∀ d : Fin 3, Fin (P1.Ξ d).numBasis),
      (∏ d : Fin 3, B1 d (j d)) * f1 c (j c).val) = x c
    rw [sum_pi_prod_mul_coord B1 f1 c]
    fin_cases c
    · simp only [Fin.prod_univ_three, Fin.zero_eta, ↓reduceIte,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
      have g0 : ∑ i : Fin (P1.Ξ 0).numBasis, B1 0 i * f1 0 i.val = x 0 :=
        greville_deg2_repeated (x 0) hx0.1 hx0.2
      have g1 : ∑ i : Fin (P1.Ξ 1).numBasis, B1 1 i * 1 = 1 := by
        simpa [B1] using hsum_pou 1
      have g2 : ∑ i : Fin (P1.Ξ 2).numBasis, B1 2 i * 1 = 1 := by
        simpa [B1] using hsum_pou 2
      rw [g0, g1, g2]; ring
    · simp only [Fin.prod_univ_three, Fin.mk_one, ↓reduceIte,
        show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide]
      have g0 : ∑ i : Fin (P1.Ξ 0).numBasis, B1 0 i * 1 = 1 := by
        simpa [B1] using hsum_pou 0
      have g1 : ∑ i : Fin (P1.Ξ 1).numBasis, B1 1 i * f1 1 i.val = x 1 :=
        hgrev01_cast (x 1) hx1.1 hx1.2
      have g2 : ∑ i : Fin (P1.Ξ 2).numBasis, B1 2 i * 1 = 1 := by
        simpa [B1] using hsum_pou 2
      rw [g0, g1, g2]; ring
    · simp only [Fin.prod_univ_three, Fin.reduceFinMk, ↓reduceIte,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
      have g0 : ∑ i : Fin (P1.Ξ 0).numBasis, B1 0 i * 1 = 1 := by
        simpa [B1] using hsum_pou 0
      have g1 : ∑ i : Fin (P1.Ξ 1).numBasis, B1 1 i * 1 = 1 := by
        simpa [B1] using hsum_pou 1
      have g2 : ∑ i : Fin (P1.Ξ 2).numBasis, B1 2 i * f1 2 i.val = x 2 :=
        greville_deg2_unit (x 2) hx2.1 hx2.2
      rw [g0, g1, g2]; ring
  have hvalid : M.IsValid := by
    refine ⟨hpatches, ?_⟩
    intro ifc' hmem s t hs0 hs1 ht0 ht1
    simp only [M, List.mem_singleton] at hmem
    subst hmem
    refine ⟨hs0, hs1, ht0, ht1, ?_⟩
    have hface0 : P0.faceEval (0, true) s t = mkVec3 1 s t := by
      dsimp only [BSplinePatch.faceEval, BSplinePatch.clampedEval, ifc]
      have hfst : ∀ d : Fin 3, (P0.Ξ d).firstKnot = 0 := fun d ↦ by
        fin_cases d <;> rfl
      have hlst : ∀ d : Fin 3, (P0.Ξ d).lastKnot = 1 := fun d ↦ by
        fin_cases d <;> rfl
      simp only [hfst, hlst, ↓reduceIte, zero_add, sub_zero, mul_one]
      ext c
      rw [vec3_sum_apply_mp]
      simp_rw [PiLp.smul_apply, smul_eq_mul]
      let x := mkVec3 1 s t
      have hsum_pou : ∀ d : Fin 3,
          ∑ i : Fin (P0.Ξ d).numBasis,
            clampedBasis (P0.Ξ d).expandedKnot (P0.n d + 1) ((P0.Ξ d).numBasis - 1) i.val
              (x d) = 1 := fun d ↦ by
        fin_cases d
        · exact sum_clampedBasis_isOpen_eq_one hkv01
            (by simp [x, kv01, KnotVector.firstKnot_def])
            (by simp [x, kv01, KnotVector.lastKnot_def])
        · exact sum_clampedBasis_isOpen_eq_one hkv02
            (by simp [x, kv02, KnotVector.firstKnot_def]; linarith)
            (by simp [x, kv02, KnotVector.lastKnot_def]; linarith)
        · exact sum_clampedBasis_isOpen_eq_one hkv01
            (by simp [x, kv01, KnotVector.firstKnot_def]; linarith)
            (by simp [x, kv01, KnotVector.lastKnot_def]; linarith)
      let B0 : ∀ d : Fin 3, Fin (P0.Ξ d).numBasis → ℝ := fun d i ↦
        clampedBasis (P0.Ξ d).expandedKnot (P0.n d + 1) ((P0.Ξ d).numBasis - 1) i.val (x d)
      let f0 : Fin 3 → ℕ → ℝ := fun d k ↦
        match d.val with
        | 0 => (k : ℝ)
        | 1 => (k : ℝ) / 2
        | _ => (k : ℝ)
      have hQ : ∀ j (c : Fin 3), P0.Q j c = f0 c (j c).val := fun j c ↦ by
        fin_cases c <;> simp [P0, f0]
      simp_rw [hQ _ c]
      change (∑ j : (∀ d : Fin 3, Fin (P0.Ξ d).numBasis),
        (∏ d : Fin 3, B0 d (j d)) * f0 c (j c).val) = mkVec3 1 s t c
      rw [sum_pi_prod_mul_coord B0 f0 c]
      have hlt_1 : s < kv02.expandedKnot ((kv02.numBasis - 1) + 1) := by
        have hc1 : kv02.cumMult 1 = 6 := by
          rw [KnotVector.cumMult_def]; exact sum_filter_le_two 3 3
        have hp1 : kv02.prevCumMult 1 = 3 := by rw [KnotVector.prevCumMult_def, hc1]; rfl
        have : kv02.expandedKnot ((kv02.numBasis - 1) + 1) = 1 := by
          rw [show (kv02.numBasis - 1) + 1 = 3 by rw [hnb02]]
          exact KnotVector.expandedKnot_eq_of_mem_block kv02 (i := 1)
            (by rw [hp1]) (by rw [hc1]; omega)
        linarith
      have hlt_2 : t < kv01.expandedKnot ((kv01.numBasis - 1) + 1) := by
        have hc1 : kv01.cumMult 1 = 4 := by
          rw [KnotVector.cumMult_def]; exact sum_filter_le_two 2 2
        have hp1 : kv01.prevCumMult 1 = 2 := by rw [KnotVector.prevCumMult_def, hc1]; rfl
        have : kv01.expandedKnot ((kv01.numBasis - 1) + 1) = 1 := by
          rw [show (kv01.numBasis - 1) + 1 = 2 by rw [hnb01]]
          exact KnotVector.expandedKnot_eq_of_mem_block kv01 (i := 1)
            (by rw [hp1]) (by rw [hc1]; omega)
        linarith
      fin_cases c
      · simp only [Fin.prod_univ_three, Fin.zero_eta, ↓reduceIte,
          show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, mkVec3_apply_zero]
        have f0' : ∑ i : Fin (P0.Ξ 0).numBasis, B0 0 i * f0 0 i.val = 1 := by
          dsimp only [B0, x, f0, P0]
          simp only [Matrix.cons_val_zero, mkVec3_apply_zero]
          exact hgrev01_clamped 1 (by norm_num) (by norm_num)
        have f1' : ∑ i : Fin (P0.Ξ 1).numBasis, B0 1 i * 1 = 1 := by
          simpa [B0] using hsum_pou 1
        have f2' : ∑ i : Fin (P0.Ξ 2).numBasis, B0 2 i * 1 = 1 := by
          simpa [B0] using hsum_pou 2
        rw [f0', f1', f2']; ring
      · simp only [Fin.prod_univ_three, Fin.mk_one, ↓reduceIte,
          show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, mkVec3_apply_one]
        have f0' : ∑ i : Fin (P0.Ξ 0).numBasis, B0 0 i * 1 = 1 := by
          simpa [B0] using hsum_pou 0
        have f1' : ∑ i : Fin (P0.Ξ 1).numBasis, B0 1 i * f0 1 i.val = s := by
          have hcl : ∀ i : Fin kv02.numBasis,
              clampedBasis kv02.expandedKnot 2 (kv02.numBasis - 1) i.val s =
                basis kv02.expandedKnot 2 i.val s := fun i ↦
            clampedBasis_eq_basis_of_lt _ _ _ _ hlt_1
          dsimp only [B0, x, f0, P0]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mkVec3_apply_one]
          simp_rw [hcl]
          exact greville_deg2_unit s hs0.le hs1
        have f2' : ∑ i : Fin (P0.Ξ 2).numBasis, B0 2 i * 1 = 1 := by
          simpa [B0] using hsum_pou 2
        rw [f0', f1', f2']; ring
      · simp only [Fin.prod_univ_three, Fin.reduceFinMk, ↓reduceIte,
          show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, mkVec3_apply_two]
        have f0' : ∑ i : Fin (P0.Ξ 0).numBasis, B0 0 i * 1 = 1 := by
          simpa [B0] using hsum_pou 0
        have f1' : ∑ i : Fin (P0.Ξ 1).numBasis, B0 1 i * 1 = 1 := by
          simpa [B0] using hsum_pou 1
        have f2' : ∑ i : Fin (P0.Ξ 2).numBasis, B0 2 i * f0 2 i.val = t := by
          have h2_Ξ : P0.Ξ 2 = kv01 := rfl
          have h2_n : P0.n 2 = 0 := rfl
          dsimp only [B0, x, f0]
          simp only [h2_Ξ, h2_n, mkVec3_apply_two]
          exact hgrev01_clamped t ht0.le ht1.le
        rw [f0', f1', f2']; ring
    have hface1 : P1.faceEval (0, false) s t = mkVec3 1 s t := by
      dsimp only [BSplinePatch.faceEval, BSplinePatch.clampedEval, ifc]
      have hfst0 : (P1.Ξ 0).firstKnot = 1 := rfl
      have hfst1 : (P1.Ξ 1).firstKnot = 0 := rfl
      have hfst2 : (P1.Ξ 2).firstKnot = 0 := rfl
      have hlst1 : (P1.Ξ 1).lastKnot = 1 := rfl
      have hlst2 : (P1.Ξ 2).lastKnot = 1 := rfl
      simp only [hfst0, hfst1, hfst2, hlst1, hlst2, Bool.false_eq_true, ↓reduceIte,
        zero_add, sub_zero, mul_one]
      have hlt_0 : (1 : ℝ) < kv12.expandedKnot ((kv12.numBasis - 1) + 1) := by
        have hc2 : kv12.cumMult 2 = 8 := by
          rw [KnotVector.cumMult_def]; exact sum_filter_le_three_2 3 2 3
        have hp2 : kv12.prevCumMult 2 = 5 := by rw [KnotVector.prevCumMult_def, hc2]; rfl
        have : kv12.expandedKnot ((kv12.numBasis - 1) + 1) = 3 := by
          rw [show (kv12.numBasis - 1) + 1 = 5 by rw [hnb12]]
          exact KnotVector.expandedKnot_eq_of_mem_block kv12 (i := 2)
            (by rw [hp2]) (by rw [hc2]; omega)
        linarith
      have hlt_1 : s < kv01.expandedKnot ((kv01.numBasis - 1) + 1) := by
        have hc1 : kv01.cumMult 1 = 4 := by
          rw [KnotVector.cumMult_def]; exact sum_filter_le_two 2 2
        have hp1 : kv01.prevCumMult 1 = 2 := by rw [KnotVector.prevCumMult_def, hc1]; rfl
        have : kv01.expandedKnot ((kv01.numBasis - 1) + 1) = 1 := by
          rw [show (kv01.numBasis - 1) + 1 = 2 by rw [hnb01]]
          exact KnotVector.expandedKnot_eq_of_mem_block kv01 (i := 1)
            (by rw [hp1]) (by rw [hc1]; omega)
        linarith
      have hlt_2 : t < kv02.expandedKnot ((kv02.numBasis - 1) + 1) := by
        have hc1 : kv02.cumMult 1 = 6 := by
          rw [KnotVector.cumMult_def]; exact sum_filter_le_two 3 3
        have hp1 : kv02.prevCumMult 1 = 3 := by rw [KnotVector.prevCumMult_def, hc1]; rfl
        have : kv02.expandedKnot ((kv02.numBasis - 1) + 1) = 1 := by
          rw [show (kv02.numBasis - 1) + 1 = 3 by rw [hnb02]]
          exact KnotVector.expandedKnot_eq_of_mem_block kv02 (i := 1)
            (by rw [hp1]) (by rw [hc1]; omega)
        linarith
      ext c
      rw [vec3_sum_apply_mp]
      simp_rw [PiLp.smul_apply, smul_eq_mul]
      let x := mkVec3 1 s t
      have hsum_pou : ∀ d : Fin 3,
          ∑ i : Fin (P1.Ξ d).numBasis,
            clampedBasis (P1.Ξ d).expandedKnot (P1.n d + 1) ((P1.Ξ d).numBasis - 1) i.val
              (x d) = 1 := fun d ↦ by
        fin_cases d
        · exact sum_clampedBasis_isOpen_eq_one hkv12
            (by simp [x, kv12, KnotVector.firstKnot_def])
            (by simp [x, kv12, KnotVector.lastKnot_def])
        · exact sum_clampedBasis_isOpen_eq_one hkv01
            (by simp [x, kv01, KnotVector.firstKnot_def]; linarith)
            (by simp [x, kv01, KnotVector.lastKnot_def]; linarith)
        · exact sum_clampedBasis_isOpen_eq_one hkv02
            (by simp [x, kv02, KnotVector.firstKnot_def]; linarith)
            (by simp [x, kv02, KnotVector.lastKnot_def]; linarith)
      let B1 : ∀ d : Fin 3, Fin (P1.Ξ d).numBasis → ℝ := fun d i ↦
        clampedBasis (P1.Ξ d).expandedKnot (P1.n d + 1) ((P1.Ξ d).numBasis - 1) i.val (x d)
      let f1 : Fin 3 → ℕ → ℝ := fun d k ↦
        match d.val with
        | 0 => 1 + (k : ℝ) / 2
        | 1 => (k : ℝ)
        | _ => (k : ℝ) / 2
      have hQ : ∀ j (c : Fin 3), P1.Q j c = f1 c (j c).val := fun j c ↦ by
        fin_cases c <;> simp [P1, f1]
      simp_rw [hQ _ c]
      change (∑ j : (∀ d : Fin 3, Fin (P1.Ξ d).numBasis),
        (∏ d : Fin 3, B1 d (j d)) * f1 c (j c).val) = mkVec3 1 s t c
      rw [sum_pi_prod_mul_coord B1 f1 c]
      fin_cases c
      · simp only [Fin.prod_univ_three, Fin.zero_eta, ↓reduceIte,
          show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, mkVec3_apply_zero]
        have f0' : ∑ i : Fin (P1.Ξ 0).numBasis, B1 0 i * f1 0 i.val = 1 := by
          have hcl : ∀ i : Fin kv12.numBasis,
              clampedBasis kv12.expandedKnot 2 (kv12.numBasis - 1) i.val 1 =
                basis kv12.expandedKnot 2 i.val 1 := fun i ↦
            clampedBasis_eq_basis_of_lt _ _ _ _ hlt_0
          dsimp only [B1, x, f1, P1]
          simp only [Matrix.cons_val_zero, mkVec3_apply_zero]
          simp_rw [hcl]
          exact greville_deg2_repeated 1 (by norm_num) (by norm_num)
        have f1' : ∑ i : Fin (P1.Ξ 1).numBasis, B1 1 i * 1 = 1 := by
          simpa [B1] using hsum_pou 1
        have f2' : ∑ i : Fin (P1.Ξ 2).numBasis, B1 2 i * 1 = 1 := by
          simpa [B1] using hsum_pou 2
        rw [f0', f1', f2']; ring
      · simp only [Fin.prod_univ_three, Fin.mk_one, ↓reduceIte,
          show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, mkVec3_apply_one]
        have f0' : ∑ i : Fin (P1.Ξ 0).numBasis, B1 0 i * 1 = 1 := by
          simpa [B1] using hsum_pou 0
        have f1' : ∑ i : Fin (P1.Ξ 1).numBasis, B1 1 i * f1 1 i.val = s := by
          dsimp only [B1, x, f1, P1]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mkVec3_apply_one]
          exact hgrev01_clamped s hs0.le hs1.le
        have f2' : ∑ i : Fin (P1.Ξ 2).numBasis, B1 2 i * 1 = 1 := by
          simpa [B1] using hsum_pou 2
        rw [f0', f1', f2']; ring
      · simp only [Fin.prod_univ_three, Fin.reduceFinMk, ↓reduceIte,
          show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, mkVec3_apply_two]
        have f0' : ∑ i : Fin (P1.Ξ 0).numBasis, B1 0 i * 1 = 1 := by
          simpa [B1] using hsum_pou 0
        have f1' : ∑ i : Fin (P1.Ξ 1).numBasis, B1 1 i * 1 = 1 := by
          simpa [B1] using hsum_pou 1
        have f2' : ∑ i : Fin (P1.Ξ 2).numBasis, B1 2 i * f1 2 i.val = t := by
          have hf2_eq : ∑ i : Fin (P1.Ξ 2).numBasis, B1 2 i * f1 2 i.val =
              ∑ i : Fin (P1.Ξ 2).numBasis,
                basis kv02.expandedKnot 2 i.val t * ((i.val : ℝ) / 2) :=
            Finset.sum_congr rfl fun i _ ↦ by
              dsimp only [B1, x, f1, P1]
              rw [mkVec3_apply_two]
              change clampedBasis kv02.expandedKnot 2 (kv02.numBasis - 1) i.val t *
                  ((i.val : ℝ) / 2) = _
              rw [clampedBasis_eq_basis_of_lt _ _ _ _ hlt_2]
          rw [hf2_eq]
          exact greville_deg2_unit t ht0.le ht1
        rw [f0', f1', f2']; ring
    dsimp only [M, ifc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hface0, hface1]
  have hcoeff : ∀ (α : Fin 2) (e : ∀ d : Fin 3, Fin ((M.patches α).Ξ d).numIntervals)
      (p' : Fin (3 * (M.patches α).n 0 + 3))
      (q' : Fin (3 * (M.patches α).n 1 + 3))
      (r' : Fin (3 * (M.patches α).n 2 + 3)),
      0 < jacobianBezierCoeffMixed ((M.patches α).n 0) ((M.patches α).n 1)
        ((M.patches α).n 2) ((M.patches α).extractedBezier (hvalid.patches_valid α) e)
        p' q' r' := by
    intro α e
    rcases (by omega : α.val = 0 ∨ α.val = 1) with hα | hα
    · have : α = 0 := Fin.ext hα
      subst this
      dsimp only [M] at e ⊢
      simp only [Matrix.cons_val_zero] at e ⊢
      have hnet : P0.extractedBezier (hvalid.patches_valid 0) e =
          fun i j l ↦ mkVec3 (0 + (i.val : ℝ) / ((P0.n 0 + 1 : ℕ) : ℝ))
            (0 + (j.val : ℝ) / ((P0.n 1 + 1 : ℕ) : ℝ))
            (0 + (l.val : ℝ) / ((P0.n 2 + 1 : ℕ) : ℝ)) := by
        ext i j l c
        have heq_on : ∀ u v w : ℝ, 0 < u → u < 1 → 0 < v → v < 1 → 0 < w → w < 1 →
            evalVol (P0.n 0 + 1) (P0.n 1 + 1) (P0.n 2 + 1)
              (fun i' j' l' ↦ P0.extractedBezier (hvalid.patches_valid 0) e i' j' l' c)
              u v w =
            evalVol (P0.n 0 + 1) (P0.n 1 + 1) (P0.n 2 + 1)
              (fun i' j' l' ↦ mkVec3 (0 + (i'.val : ℝ) / ((P0.n 0 + 1 : ℕ) : ℝ))
                (0 + (j'.val : ℝ) / ((P0.n 1 + 1 : ℕ) : ℝ))
                (0 + (l'.val : ℝ) / ((P0.n 2 + 1 : ℕ) : ℝ)) c)
              u v w := by
          intro u v w hu0 hu1 hv0 hv1 hw0 hw1
          have he0 : e 0 = ⟨0, by dsimp [P0, kv01]; decide⟩ :=
            Fin.ext (by have := (e 0).isLt; dsimp [P0, kv01] at this; dsimp; omega)
          have he1 : e 1 = ⟨0, by dsimp [P0, kv02]; decide⟩ :=
            Fin.ext (by have := (e 1).isLt; dsimp [P0, kv02] at this; dsimp; omega)
          have he2 : e 2 = ⟨0, by dsimp [P0, kv01]; decide⟩ :=
            Fin.ext (by have := (e 2).isLt; dsimp [P0, kv01] at this; dsimp; omega)
          let y : Vec3 := mkVec3 u v w
          have hy_open : ∀ d : Fin 3, y d ∈ Set.Ioo ((P0.Ξ d).knot (e d).castSucc)
              ((P0.Ξ d).knot (e d).succ) := fun d ↦ by
            fin_cases d <;> simp [he0, he1, he2, P0, kv01, kv02, y, hu0, hu1, hv0, hv1, hw0, hw1]
          have hy_id : P0.eval y = y := hP0_eval y fun d ↦ by
            fin_cases d <;> simp [y] <;> constructor <;> linarith
          have hex := congrArg (fun p : Vec3 ↦ p c)
            (P0.eval_eq_extractedBezier_on_openElement hP0 e hy_open)
          have hc0 : (y 0 - (P0.Ξ 0).knot (e 0).castSucc) /
              ((P0.Ξ 0).knot (e 0).succ - (P0.Ξ 0).knot (e 0).castSucc) = u := by
            simp [he0, P0, kv01, y]
          have hc1 : (y 1 - (P0.Ξ 1).knot (e 1).castSucc) /
              ((P0.Ξ 1).knot (e 1).succ - (P0.Ξ 1).knot (e 1).castSucc) = v := by
            simp [he1, P0, kv02, y]
          have hc2 : (y 2 - (P0.Ξ 2).knot (e 2).castSucc) /
              ((P0.Ξ 2).knot (e 2).succ - (P0.Ξ 2).knot (e 2).castSucc) = w := by
            simp [he2, P0, kv01, y]
          rw [hy_id, hc0, hc1, hc2, evalBezierVolMixed_apply] at hex
          have hev := congrArg (fun p : Vec3 ↦ p c)
            (evalBezierVolMixed_affine_deg01 0 0 0 (P0.n 0) (P0.n 1) (P0.n 2)
              (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) u v w)
          rw [evalBezierVolMixed_apply] at hev
          have hproof : P0.extractedBezier (hvalid.patches_valid 0) e =
              P0.extractedBezier hP0 e := rfl
          rw [hproof, ← hex, hev]
          fin_cases c <;> simp [y]
        exact eq_of_evalVol_eq_on_Ioo _ _ heq_on i j l
      rw [hnet]
      exact jacobianBezierCoeffMixed_affine_pos _ _ _ 0 0 0 _ (fun _ _ _ ↦ rfl)
    · have : α = 1 := Fin.ext hα
      subst this
      dsimp only [M] at e ⊢
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at e ⊢
      let a₀ : ℝ := if (e 0).val = 0 then 1 else 2
      have hnet : P1.extractedBezier (hvalid.patches_valid 1) e =
          fun i j l ↦ mkVec3 (a₀ + (i.val : ℝ) / ((P1.n 0 + 1 : ℕ) : ℝ))
            (0 + (j.val : ℝ) / ((P1.n 1 + 1 : ℕ) : ℝ))
            (0 + (l.val : ℝ) / ((P1.n 2 + 1 : ℕ) : ℝ)) := by
        ext i j l c
        have heq_on : ∀ u v w : ℝ, 0 < u → u < 1 → 0 < v → v < 1 → 0 < w → w < 1 →
            evalVol (P1.n 0 + 1) (P1.n 1 + 1) (P1.n 2 + 1)
              (fun i' j' l' ↦ P1.extractedBezier (hvalid.patches_valid 1) e i' j' l' c)
              u v w =
            evalVol (P1.n 0 + 1) (P1.n 1 + 1) (P1.n 2 + 1)
              (fun i' j' l' ↦ mkVec3 (a₀ + (i'.val : ℝ) / ((P1.n 0 + 1 : ℕ) : ℝ))
                (0 + (j'.val : ℝ) / ((P1.n 1 + 1 : ℕ) : ℝ))
                (0 + (l'.val : ℝ) / ((P1.n 2 + 1 : ℕ) : ℝ)) c)
              u v w := by
          intro u v w hu0 hu1 hv0 hv1 hw0 hw1
          have he1 : e 1 = ⟨0, by dsimp [P1, kv01]; decide⟩ :=
            Fin.ext (by have := (e 1).isLt; dsimp [P1, kv01] at this; dsimp; omega)
          have he2 : e 2 = ⟨0, by dsimp [P1, kv02]; decide⟩ :=
            Fin.ext (by have := (e 2).isLt; dsimp [P1, kv02] at this; dsimp; omega)
          let y : Vec3 := mkVec3 (a₀ + u) v w
          have he0_cases : (e 0).val = 0 ∨ (e 0).val = 1 := by
            have := (e 0).isLt; dsimp [P1, kv12] at this; omega
          have hy_open : ∀ d : Fin 3, y d ∈ Set.Ioo ((P1.Ξ d).knot (e d).castSucc)
              ((P1.Ξ d).knot (e d).succ) := fun d ↦ by
            fin_cases d
            · rcases he0_cases with h0 | h1
              · have he0 : e 0 = ⟨0, by dsimp [P1, kv12]; decide⟩ := Fin.ext h0
                simp [he0, a₀, P1, kv12, y]; constructor <;> linarith
              · have he0 : e 0 = ⟨1, by dsimp [P1, kv12]; decide⟩ := Fin.ext h1
                simp [he0, a₀, P1, kv12, y]; constructor <;> linarith
            · simp [he1, P1, kv01, y, hv0, hv1]
            · simp [he2, P1, kv02, y, hw0, hw1]
          have hy_id : P1.eval y = y := by
            refine hP1_eval y ?_
              (by simp only [y, mkVec3_apply_one]; exact ⟨hv0.le, hv1⟩)
              (by simp only [y, mkVec3_apply_two]; exact ⟨hw0.le, hw1⟩)
            rcases he0_cases with h0 | h1
            · simp only [a₀, h0, y, mkVec3_apply_zero]; norm_num; constructor <;> linarith
            · simp only [a₀, h1, y, mkVec3_apply_zero]; norm_num; constructor <;> linarith
          have hex := congrArg (fun p : Vec3 ↦ p c)
            (P1.eval_eq_extractedBezier_on_openElement hP1 e hy_open)
          have hc0 : (y 0 - (P1.Ξ 0).knot (e 0).castSucc) /
              ((P1.Ξ 0).knot (e 0).succ - (P1.Ξ 0).knot (e 0).castSucc) = u := by
            rcases he0_cases with h0 | h1
            · have he0 : e 0 = ⟨0, by dsimp [P1, kv12]; decide⟩ := Fin.ext h0
              simp [he0, a₀, P1, kv12, y]; norm_num
            · have he0 : e 0 = ⟨1, by dsimp [P1, kv12]; decide⟩ := Fin.ext h1
              simp [he0, a₀, P1, kv12, y]; norm_num
          have hc1 : (y 1 - (P1.Ξ 1).knot (e 1).castSucc) /
              ((P1.Ξ 1).knot (e 1).succ - (P1.Ξ 1).knot (e 1).castSucc) = v := by
            simp [he1, P1, kv01, y]
          have hc2 : (y 2 - (P1.Ξ 2).knot (e 2).castSucc) /
              ((P1.Ξ 2).knot (e 2).succ - (P1.Ξ 2).knot (e 2).castSucc) = w := by
            simp [he2, P1, kv02, y]
          rw [hy_id, hc0, hc1, hc2, evalBezierVolMixed_apply] at hex
          have hev := congrArg (fun p : Vec3 ↦ p c)
            (evalBezierVolMixed_affine_deg01 a₀ 0 0 (P1.n 0) (P1.n 1) (P1.n 2)
              (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) u v w)
          rw [evalBezierVolMixed_apply] at hev
          have hproof : P1.extractedBezier (hvalid.patches_valid 1) e =
              P1.extractedBezier hP1 e := rfl
          rw [hproof, ← hex, hev]
          fin_cases c <;> simp [y]
        exact eq_of_evalVol_eq_on_Ioo _ _ heq_on i j l
      rw [hnet]
      exact jacobianBezierCoeffMixed_affine_pos _ _ _ a₀ 0 0 _ (fun _ _ _ ↦ rfl)
  have hmain :=
    jacobianDet_multiPatchBSpline_pos_of_extracted_coeff_pos M hvalid hcoeff
  exact ⟨hvalid, hcoeff, hmain.1, hmain.2⟩

end Papers.arxiv_2512_21656
