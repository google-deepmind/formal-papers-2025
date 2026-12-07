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

public import PaperLib.NumericalAnalysis.Approximation.BSplineRefinement.BezierProj
public import Papers.arxiv_2512_21656.BezierRegularity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Bézier Extraction and Regularity Verification for B-Spline Volumes

Formalizes Section 3.3 of `arXiv:2512.21656v1` for single-patch B-spline volumes (see
`BSplineMultiPatch.lean` for arbitrary-multiplicity `BSplinePatch` and arbitrary-topology
`MultiPatchBSplineVol`):
1. Equal-degree `(n + 1, n + 1, n + 1)` tensor-product B-spline volume parameterization
   `bsplineVol` over simple open knot vectors, exact element-level Bézier extraction
   `extractedBezierControl` (`bsplineVol_eq_evalBezierVol_on_meshElement`), and element-level
   Jacobian positivity (`jacobianDet_bsplineVol_pos_of_extracted_coeff_pos`), witnessed by
   `unitCube_bspline_regular_witness`.
2. General mixed-degree `(n₀ + 1, n₁ + 1, n₂ + 1)` B-spline volumes `bsplineVolMixed` over
   arbitrary monotone knot sequences (allowing arbitrary interior knot multiplicities), exact
   span-level Bézier extraction `extractedBezierControlSpan`
   (`bsplineVolMixed_eq_evalBezierVolMixed_on_spanOpen`), and open- and closed-element Jacobian
   positivity (`jacobianDet_bsplineVolMixed_pos_of_extracted_coeff_pos`,
   `jacobianDet_extractedBezierSpan_pos_on_closedElement`).

## Main declarations

- `Papers.arxiv_2512_21656.bsplineVol`, `Papers.arxiv_2512_21656.extractedBezierControl`,
  `Papers.arxiv_2512_21656.bsplineVol_eq_evalBezierVol_on_meshElement`,
  `Papers.arxiv_2512_21656.jacobianDet_bsplineVol_pos_of_extracted_coeff_pos`,
  `Papers.arxiv_2512_21656.unitCube_bspline_regular_witness`
- `Papers.arxiv_2512_21656.bsplineVolMixed`, `Papers.arxiv_2512_21656.extractedBezierControlSpan`,
  `Papers.arxiv_2512_21656.bsplineVolMixed_eq_evalBezierVolMixed_on_spanOpen`,
  `Papers.arxiv_2512_21656.jacobianDet_bsplineVolMixed_pos_of_extracted_coeff_pos`,
  `Papers.arxiv_2512_21656.jacobianDet_extractedBezierSpan_pos_on_closedElement`

## Source correspondence

From `manuscript_elsevier.tex` (`arXiv:2512.21656v1`):
- Section 3.3: exact Bézier extraction of arbitrary-degree B-spline volumes into local
  mixed-degree Bézier elements and application of Theorem 4 to verify element-level Jacobian
  positivity.

## Formalization Notes

None for Section 3.3.
-/

public section

namespace Papers.arxiv_2512_21656

open Bezier BSpline Matrix Polynomial

/-- Degree-`(n + 1, n + 1, n + 1)` tensor-product B-spline volume mapping on `ℝ³` (`Vec3`). -/
noncomputable def bsplineVol (n : ℕ) (k : Fin 3 → ℕ → ℝ) (m : Fin 3 → ℕ)
    (Q : TensorIndex (fun _ : Fin 3 ↦ n + 1) m → Vec3) (x : Vec3) : Vec3 :=
  ∑ j : TensorIndex (fun _ : Fin 3 ↦ n + 1) m,
    tensorBasisOn k (fun _ : Fin 3 ↦ n + 1) (fun d ↦ (j d).val) x • Q j

/-- Definitional formula for `bsplineVol`. -/
theorem bsplineVol_def (n : ℕ) (k : Fin 3 → ℕ → ℝ) (m : Fin 3 → ℕ)
    (Q : TensorIndex (fun _ : Fin 3 ↦ n + 1) m → Vec3) (x : Vec3) :
    bsplineVol n k m Q x =
      ∑ j : TensorIndex (fun _ : Fin 3 ↦ n + 1) m,
        tensorBasisOn k (fun _ : Fin 3 ↦ n + 1) (fun d ↦ (j d).val) x • Q j := by rfl

private def packLocal3 (n : ℕ) (i j l : Fin (n + 2)) :
    LocalIndex (fun _ : Fin 3 ↦ n + 1) :=
  fun d ↦ match d with
    | ⟨0, _⟩ => i
    | ⟨1, _⟩ => j
    | ⟨2, _⟩ => l

/-- Exact local Bézier control points extracted on mesh element `e` from the global B-spline
control net `Q` via the inverse of `BSpline.bezierInvExtractionMatrix` (Section 3.3). -/
noncomputable def extractedBezierControl {n : ℕ}
    {k : Fin 3 → ℕ → ℝ} {m : Fin 3 → ℕ} {a b : Fin 3 → ℝ}
    (hk : ∀ d : Fin 3, IsSimpleOpenKnot (k d) (n + 1) (m d) (a d) (b d))
    (Q : TensorIndex (fun _ : Fin 3 ↦ n + 1) m → Vec3)
    (e : CellIndex (fun _ : Fin 3 ↦ n + 1) m)
    (i j l : Fin (n + 2)) : Vec3 :=
  let s := packLocal3 n i j l
  ∑ r : LocalIndex (fun _ : Fin 3 ↦ n + 1),
    ((bezierInvExtractionMatrix k (fun _ : Fin 3 ↦ n + 1) m e)⁻¹ s r) •
      Q (fun d ↦ ⟨(e d).val + (r d).val, local_add_lt_numBasis hk e r d⟩)

/-- Definitional formula for `extractedBezierControl`. -/
theorem extractedBezierControl_def {n : ℕ}
    {k : Fin 3 → ℕ → ℝ} {m : Fin 3 → ℕ} {a b : Fin 3 → ℝ}
    (hk : ∀ d : Fin 3, IsSimpleOpenKnot (k d) (n + 1) (m d) (a d) (b d))
    (Q : TensorIndex (fun _ : Fin 3 ↦ n + 1) m → Vec3)
    (e : CellIndex (fun _ : Fin 3 ↦ n + 1) m)
    (i j l : Fin (n + 2)) :
    extractedBezierControl hk Q e i j l =
      ∑ r : LocalIndex (fun _ : Fin 3 ↦ n + 1),
        ((bezierInvExtractionMatrix k (fun _ : Fin 3 ↦ n + 1) m e)⁻¹
          (fun d : Fin 3 ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => l) r) •
          Q (fun d ↦ ⟨(e d).val + (r d).val, local_add_lt_numBasis hk e r d⟩) := by rfl

private lemma vec3_sum_apply_bs {ι : Type*} (s : Finset ι) (f : ι → Vec3) (c : Fin 3) :
    (∑ i ∈ s, f i) c = ∑ i ∈ s, f i c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma localBernstein1D_eq_bernsteinEval (p r : ℕ) (u₀ u₁ t : ℝ) :
    localBernstein1D p r u₀ u₁ t = bernsteinEval p r ((t - u₀) / (u₁ - u₀)) := by
  rw [localBernstein1D_apply, bernsteinEval_def, bernsteinPolynomial]
  simp only [eval_mul, eval_pow, eval_natCast, eval_sub, eval_one, eval_X]

/-- **Exact Bézier extraction identity** (Section 3.3): on every open mesh element
`BSpline.meshElement k (fun _ ↦ n + 1) m e`, the B-spline volume `bsplineVol` agrees identically
with the extracted trivariate Bézier volume `evalBezierVol (n + 1) (extractedBezierControl ...)`. -/
theorem bsplineVol_eq_evalBezierVol_on_meshElement (n : ℕ)
    {k : Fin 3 → ℕ → ℝ} {m : Fin 3 → ℕ} {a b : Fin 3 → ℝ}
    (hk : ∀ d : Fin 3, IsSimpleOpenKnot (k d) (n + 1) (m d) (a d) (b d))
    (Q : TensorIndex (fun _ : Fin 3 ↦ n + 1) m → Vec3)
    (e : CellIndex (fun _ : Fin 3 ↦ n + 1) m)
    {x : Vec3} (hx : x ∈ meshElement k (fun _ : Fin 3 ↦ n + 1) m e) :
    bsplineVol n k m Q x =
      evalBezierVol (n + 1) (extractedBezierControl hk Q e)
        ((x 0 - k 0 (n + 1 + (e 0).val)) /
          (k 0 (n + 1 + (e 0).val + 1) - k 0 (n + 1 + (e 0).val)))
        ((x 1 - k 1 (n + 1 + (e 1).val)) /
          (k 1 (n + 1 + (e 1).val + 1) - k 1 (n + 1 + (e 1).val)))
        ((x 2 - k 2 (n + 1 + (e 2).val)) /
          (k 2 (n + 1 + (e 2).val + 1) - k 2 (n + 1 + (e 2).val))) := by
  let pVec : Fin 3 → ℕ := fun _ ↦ n + 1
  let C_inv := bezierInvExtractionMatrix k (fun _ : Fin 3 ↦ n + 1) m e
  have hC_unit : IsUnit C_inv.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (bezierInvExtractionMatrix_isUnit hk e)
  ext c
  rw [bsplineVol_def, vec3_sum_apply_bs]
  have hloc : (∑ j : TensorIndex pVec m,
      tensorBasisOn k pVec (fun d ↦ (j d).val) x • Q j) c =
      ∑ r : LocalIndex pVec,
        tensorBasisOn k pVec (fun d ↦ (e d).val + (r d).val) x *
          Q (fun d ↦ ⟨(e d).val + (r d).val, local_add_lt_numBasis hk e r d⟩) c := by
    have h1 := sum_tensor_eq_local_on_meshElement hk e (fun j ↦ Q j c) hx
    simpa only [vec3_sum_apply_bs, PiLp.smul_apply, smul_eq_mul, mul_comm] using h1
  rw [vec3_sum_apply_bs] at hloc
  rw [hloc]
  let u := (x 0 - k 0 (n + 1 + (e 0).val)) /
    (k 0 (n + 1 + (e 0).val + 1) - k 0 (n + 1 + (e 0).val))
  let v := (x 1 - k 1 (n + 1 + (e 1).val)) /
    (k 1 (n + 1 + (e 1).val + 1) - k 1 (n + 1 + (e 1).val))
  let w := (x 2 - k 2 (n + 1 + (e 2).val)) /
    (k 2 (n + 1 + (e 2).val + 1) - k 2 (n + 1 + (e 2).val))
  have hbez : evalBezierVol (n + 1) (extractedBezierControl hk Q e) u v w c =
      ∑ s : LocalIndex pVec,
        localBernsteinOn k pVec m e s x * extractedBezierControl hk Q e (s 0) (s 1) (s 2) c := by
    rw [evalBezierVol_def, vec3_sum_apply_bs]
    let eIdx : (Fin (n + 2) × Fin (n + 2) × Fin (n + 2)) ≃ LocalIndex pVec :=
      { toFun := fun t ↦ packLocal3 n t.1 t.2.1 t.2.2
        invFun := fun s ↦ (s 0, s 1, s 2)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun s ↦ by
          ext d; fin_cases d <;> rfl }
    have hprod : (∑ i : Fin (n + 2), (∑ j : Fin (n + 2), ∑ l : Fin (n + 2),
        (bernsteinEval (n + 1) i u * bernsteinEval (n + 1) j v * bernsteinEval (n + 1) l w) •
          extractedBezierControl hk Q e i j l) c) =
        ∑ t : Fin (n + 2) × Fin (n + 2) × Fin (n + 2),
          localBernsteinOn k pVec m e (eIdx t) x *
            extractedBezierControl hk Q e ((eIdx t) 0) ((eIdx t) 1) ((eIdx t) 2) c := by
      simp only [Fintype.sum_prod_type, vec3_sum_apply_bs, PiLp.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun l _ ↦ ?_
      rw [localBernsteinOn_apply, Fin.prod_univ_three]
      simp only [eIdx, pVec, localBernstein1D_eq_bernsteinEval, u, v, w]
      rfl
    rw [hprod]
    exact Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl
  rw [hbez]
  dsimp only [pVec]
  have hpack : ∀ s : LocalIndex (fun _ : Fin 3 ↦ n + 1), packLocal3 n (s 0) (s 1) (s 2) = s :=
    fun s ↦ by ext d; fin_cases d <;> rfl
  simp_rw [localBernsteinOn_eq_sum_bezierInvExtraction hk e _ hx, extractedBezierControl,
    hpack, vec3_sum_apply_bs, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ i : LocalIndex (fun _ : Fin 3 ↦ n + 1),
      (∑ s : LocalIndex (fun _ : Fin 3 ↦ n + 1),
        C_inv r s * tensorBasisOn k (fun _ : Fin 3 ↦ n + 1) (fun d ↦ (e d).val + (r d).val) x *
          (C_inv⁻¹ s i * Q (fun d ↦ ⟨(e d).val + (i d).val, local_add_lt_numBasis hk e i d⟩) c)) =
        (if r = i then 1 else 0) *
          (tensorBasisOn k (fun _ : Fin 3 ↦ n + 1) (fun d ↦ (e d).val + (r d).val) x *
            Q (fun d ↦ ⟨(e d).val + (i d).val, local_add_lt_numBasis hk e i d⟩) c) := by
    intro i
    have hfactor : (∑ s : LocalIndex (fun _ : Fin 3 ↦ n + 1),
        C_inv r s * tensorBasisOn k (fun _ : Fin 3 ↦ n + 1) (fun d ↦ (e d).val + (r d).val) x *
          (C_inv⁻¹ s i * Q (fun d ↦ ⟨(e d).val + (i d).val, local_add_lt_numBasis hk e i d⟩) c)) =
        (∑ s : LocalIndex (fun _ : Fin 3 ↦ n + 1), C_inv r s * C_inv⁻¹ s i) *
          (tensorBasisOn k (fun _ : Fin 3 ↦ n + 1) (fun d ↦ (e d).val + (r d).val) x *
            Q (fun d ↦ ⟨(e d).val + (i d).val, local_add_lt_numBasis hk e i d⟩) c) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hfactor]
    have hid : (∑ s : LocalIndex (fun _ : Fin 3 ↦ n + 1), C_inv r s * C_inv⁻¹ s i) =
        if r = i then 1 else 0 := by
      have hmul : (C_inv * C_inv⁻¹) r i =
          (1 : Matrix (LocalIndex (fun _ : Fin 3 ↦ n + 1))
            (LocalIndex (fun _ : Fin 3 ↦ n + 1)) ℝ) r i :=
        congrFun (congrFun (Matrix.mul_nonsing_inv C_inv hC_unit) r) i
      simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
    rw [hid]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Exact element-level Jacobian determinant identity relating `bsplineVol` on `meshElement` to
the extracted trivariate Bézier volume. -/
theorem jacobianDet_bsplineVol_eq_on_meshElement (n : ℕ)
    {k : Fin 3 → ℕ → ℝ} {m : Fin 3 → ℕ} {a b : Fin 3 → ℝ}
    (hk : ∀ d : Fin 3, IsSimpleOpenKnot (k d) (n + 1) (m d) (a d) (b d))
    (Q : TensorIndex (fun _ : Fin 3 ↦ n + 1) m → Vec3)
    (e : CellIndex (fun _ : Fin 3 ↦ n + 1) m)
    {x : Vec3} (hx : x ∈ meshElement k (fun _ : Fin 3 ↦ n + 1) m e) :
    let u₀ := k 0 (n + 1 + (e 0).val)
    let u₁ := k 0 (n + 1 + (e 0).val + 1)
    let v₀ := k 1 (n + 1 + (e 1).val)
    let v₁ := k 1 (n + 1 + (e 1).val + 1)
    let w₀ := k 2 (n + 1 + (e 2).val)
    let w₁ := k 2 (n + 1 + (e 2).val + 1)
    jacobianDet (fun p q r ↦ bsplineVol n k m Q (mkVec3 p q r)) (x 0) (x 1) (x 2) =
      (1 / (u₁ - u₀)) * ((1 / (v₁ - v₀)) * ((1 / (w₁ - w₀)) *
        jacobianDet (evalBezierVol (n + 1) (extractedBezierControl hk Q e))
          ((x 0 - u₀) / (u₁ - u₀)) ((x 1 - v₀) / (v₁ - v₀)) ((x 2 - w₀) / (w₁ - w₀)))) := by
  intro u₀ u₁ v₀ v₁ w₀ w₁
  let P_e := extractedBezierControl hk Q e
  let u := (x 0 - u₀) / (u₁ - u₀)
  let v := (x 1 - v₀) / (v₁ - v₀)
  let w := (x 2 - w₀) / (w₁ - w₀)
  have hu_ne : u₁ - u₀ ≠ 0 := (sub_pos.mpr ((hk 0).strictMono_span (e 0).isLt)).ne'
  have hv_ne : v₁ - v₀ ≠ 0 := (sub_pos.mpr ((hk 1).strictMono_span (e 1).isLt)).ne'
  have hw_ne : w₁ - w₀ ≠ 0 := (sub_pos.mpr ((hk 2).strictMono_span (e 2).isLt)).ne'
  have hmk_x : mkVec3 (x 0) (x 1) (x 2) = x := by
    ext d; fin_cases d
    · simp only [Fin.zero_eta, mkVec3_apply_zero]
    · simp only [Fin.mk_one, mkVec3_apply_one]
    · simp only [Fin.reduceFinMk, mkVec3_apply_two]
  have hdu_bez := hasDerivAt_evalBezierVol_u n P_e u v w
  have hdv_bez := hasDerivAt_evalBezierVol_v n P_e u v w
  have hdw_bez := hasDerivAt_evalBezierVol_w n P_e u v w
  have haff_u : HasDerivAt (fun t ↦ (t - u₀) / (u₁ - u₀)) (1 / (u₁ - u₀)) (x 0) := by
    convert ((hasDerivAt_id' (x 0)).sub_const u₀).div_const (u₁ - u₀) using 1
  have haff_v : HasDerivAt (fun t ↦ (t - v₀) / (v₁ - v₀)) (1 / (v₁ - v₀)) (x 1) := by
    convert ((hasDerivAt_id' (x 1)).sub_const v₀).div_const (v₁ - v₀) using 1
  have haff_w : HasDerivAt (fun t ↦ (t - w₀) / (w₁ - w₀)) (1 / (w₁ - w₀)) (x 2) := by
    convert ((hasDerivAt_id' (x 2)).sub_const w₀).div_const (w₁ - w₀) using 1
  have hdu_comp : HasDerivAt
      (fun t ↦ evalBezierVol (n + 1) P_e ((t - u₀) / (u₁ - u₀)) v w)
      ((1 / (u₁ - u₀)) • deriv (fun s ↦ evalBezierVol (n + 1) P_e s v w) u) (x 0) := by
    rw [hdu_bez.deriv]
    exact hdu_bez.scomp (x 0) haff_u
  have hdv_comp : HasDerivAt
      (fun t ↦ evalBezierVol (n + 1) P_e u ((t - v₀) / (v₁ - v₀)) w)
      ((1 / (v₁ - v₀)) • deriv (fun s ↦ evalBezierVol (n + 1) P_e u s w) v) (x 1) := by
    rw [hdv_bez.deriv]
    exact hdv_bez.scomp (x 1) haff_v
  have hdw_comp : HasDerivAt
      (fun t ↦ evalBezierVol (n + 1) P_e u v ((t - w₀) / (w₁ - w₀)))
      ((1 / (w₁ - w₀)) • deriv (fun s ↦ evalBezierVol (n + 1) P_e u v s) w) (x 2) := by
    rw [hdw_bez.deriv]
    exact hdw_bez.scomp (x 2) haff_w
  have hev_u : (fun t ↦ bsplineVol n k m Q (mkVec3 t (x 1) (x 2))) =ᶠ[nhds (x 0)]
      fun t ↦ evalBezierVol (n + 1) P_e ((t - u₀) / (u₁ - u₀)) v w := by
    filter_upwards [Ioo_mem_nhds (hx 0).1 (hx 0).2] with t ht
    have hmem : mkVec3 t (x 1) (x 2) ∈ meshElement k (fun _ : Fin 3 ↦ n + 1) m e := fun d ↦ by
      fin_cases d
      · simpa [mkVec3_apply_zero, u₀, u₁] using ht
      · simpa [mkVec3_apply_one, v₀, v₁] using hx 1
      · simpa [mkVec3_apply_two, w₀, w₁] using hx 2
    have heq := bsplineVol_eq_evalBezierVol_on_meshElement n hk Q e hmem
    simpa only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two] using heq
  have hev_v : (fun t ↦ bsplineVol n k m Q (mkVec3 (x 0) t (x 2))) =ᶠ[nhds (x 1)]
      fun t ↦ evalBezierVol (n + 1) P_e u ((t - v₀) / (v₁ - v₀)) w := by
    filter_upwards [Ioo_mem_nhds (hx 1).1 (hx 1).2] with t ht
    have hmem : mkVec3 (x 0) t (x 2) ∈ meshElement k (fun _ : Fin 3 ↦ n + 1) m e := fun d ↦ by
      fin_cases d
      · simpa [mkVec3_apply_zero, u₀, u₁] using hx 0
      · simpa [mkVec3_apply_one, v₀, v₁] using ht
      · simpa [mkVec3_apply_two, w₀, w₁] using hx 2
    have heq := bsplineVol_eq_evalBezierVol_on_meshElement n hk Q e hmem
    simpa only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two] using heq
  have hev_w : (fun t ↦ bsplineVol n k m Q (mkVec3 (x 0) (x 1) t)) =ᶠ[nhds (x 2)]
      fun t ↦ evalBezierVol (n + 1) P_e u v ((t - w₀) / (w₁ - w₀)) := by
    filter_upwards [Ioo_mem_nhds (hx 2).1 (hx 2).2] with t ht
    have hmem : mkVec3 (x 0) (x 1) t ∈ meshElement k (fun _ : Fin 3 ↦ n + 1) m e := fun d ↦ by
      fin_cases d
      · simpa [mkVec3_apply_zero, u₀, u₁] using hx 0
      · simpa [mkVec3_apply_one, v₀, v₁] using hx 1
      · simpa [mkVec3_apply_two, w₀, w₁] using ht
    have heq := bsplineVol_eq_evalBezierVol_on_meshElement n hk Q e hmem
    simpa only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two] using heq
  have hdu_bs := hdu_comp.congr_of_eventuallyEq hev_u
  have hdv_bs := hdv_comp.congr_of_eventuallyEq hev_v
  have hdw_bs := hdw_comp.congr_of_eventuallyEq hev_w
  rw [jacobianDet_def, jacobianDet_def, hdu_bs.deriv, hdv_bs.deriv, hdw_bs.deriv,
    det3_smul_left, det3_smul_mid, det3_smul_right]

/-- **B-spline regularity verification via exact Bézier extraction** (Section 3.3):
if the extracted Bézier Jacobian determinant coefficients `jacobianBezierCoeff n
(extractedBezierControl hk Q e) p q r` are strictly positive on cell `e`, then the B-spline
volume mapping has strictly positive Jacobian determinant everywhere on `meshElement k _ m e`. -/
theorem jacobianDet_bsplineVol_pos_of_extracted_coeff_pos (n : ℕ)
    {k : Fin 3 → ℕ → ℝ} {m : Fin 3 → ℕ} {a b : Fin 3 → ℝ}
    (hk : ∀ d : Fin 3, IsSimpleOpenKnot (k d) (n + 1) (m d) (a d) (b d))
    (Q : TensorIndex (fun _ : Fin 3 ↦ n + 1) m → Vec3)
    (e : CellIndex (fun _ : Fin 3 ↦ n + 1) m)
    (hpos : ∀ p q r : Fin (3 * n + 3),
      0 < jacobianBezierCoeff n (extractedBezierControl hk Q e) p q r)
    {x : Vec3} (hx : x ∈ meshElement k (fun _ : Fin 3 ↦ n + 1) m e) :
    0 < jacobianDet (fun p q r ↦ bsplineVol n k m Q (mkVec3 p q r)) (x 0) (x 1) (x 2) := by
  rw [jacobianDet_bsplineVol_eq_on_meshElement n hk Q e hx]
  have hu_pos : 0 < k 0 (n + 1 + (e 0).val + 1) - k 0 (n + 1 + (e 0).val) :=
    sub_pos.mpr ((hk 0).strictMono_span (e 0).isLt)
  have hv_pos : 0 < k 1 (n + 1 + (e 1).val + 1) - k 1 (n + 1 + (e 1).val) :=
    sub_pos.mpr ((hk 1).strictMono_span (e 1).isLt)
  have hw_pos : 0 < k 2 (n + 1 + (e 2).val + 1) - k 2 (n + 1 + (e 2).val) :=
    sub_pos.mpr ((hk 2).strictMono_span (e 2).isLt)
  have hu0 : 0 ≤ (x 0 - k 0 (n + 1 + (e 0).val)) /
      (k 0 (n + 1 + (e 0).val + 1) - k 0 (n + 1 + (e 0).val)) :=
    div_nonneg (sub_nonneg.mpr (hx 0).1.le) hu_pos.le
  have hu1 : (x 0 - k 0 (n + 1 + (e 0).val)) /
      (k 0 (n + 1 + (e 0).val + 1) - k 0 (n + 1 + (e 0).val)) ≤ 1 := by
    rw [div_le_one hu_pos]; linarith [(hx 0).2]
  have hv0 : 0 ≤ (x 1 - k 1 (n + 1 + (e 1).val)) /
      (k 1 (n + 1 + (e 1).val + 1) - k 1 (n + 1 + (e 1).val)) :=
    div_nonneg (sub_nonneg.mpr (hx 1).1.le) hv_pos.le
  have hv1 : (x 1 - k 1 (n + 1 + (e 1).val)) /
      (k 1 (n + 1 + (e 1).val + 1) - k 1 (n + 1 + (e 1).val)) ≤ 1 := by
    rw [div_le_one hv_pos]; linarith [(hx 1).2]
  have hw0 : 0 ≤ (x 2 - k 2 (n + 1 + (e 2).val)) /
      (k 2 (n + 1 + (e 2).val + 1) - k 2 (n + 1 + (e 2).val)) :=
    div_nonneg (sub_nonneg.mpr (hx 2).1.le) hw_pos.le
  have hw1 : (x 2 - k 2 (n + 1 + (e 2).val)) /
      (k 2 (n + 1 + (e 2).val + 1) - k 2 (n + 1 + (e 2).val)) ≤ 1 := by
    rw [div_le_one hw_pos]; linarith [(hx 2).2]
  have hdet_pos := jacobianDet_evalBezierVol_pos_of_coeff_pos n
    (extractedBezierControl hk Q e) hpos hu0 hu1 hv0 hv1 hw0 hw1
  exact mul_pos (one_div_pos.mpr hu_pos)
    (mul_pos (one_div_pos.mpr hv_pos) (mul_pos (one_div_pos.mpr hw_pos) hdet_pos))

/-- Concrete open-knot B-spline volume witness: for the trilinear open-knot vector
`[0, 0, 1, 1]` on `[0, 1]^3` with control points `Q_{j₁ j₂ j₃} = (j₁, j₂, j₃)`, the B-spline
volume reproduces the identity map on `(0, 1)^3`, its extracted Bézier control net is the unit
cube, and `jacobianDet_bsplineVol_pos_of_extracted_coeff_pos` certifies `jacobianDet > 0`
throughout the open mesh element. -/
theorem unitCube_bspline_regular_witness :
    let k : Fin 3 → ℕ → ℝ := fun _ i ↦ if i ≤ 1 then 0 else 1
    let m : Fin 3 → ℕ := fun _ ↦ 4
    let a : Fin 3 → ℝ := fun _ ↦ 0
    let b : Fin 3 → ℝ := fun _ ↦ 1
    let Q : TensorIndex (fun _ : Fin 3 ↦ 1) m → Vec3 :=
      fun j ↦ mkVec3 ((j 0 : ℕ) : ℝ) ((j 1 : ℕ) : ℝ) ((j 2 : ℕ) : ℝ)
    ∃ hk : ∀ d : Fin 3, IsSimpleOpenKnot (k d) 1 (m d) (a d) (b d),
      ∀ (e : CellIndex (fun _ : Fin 3 ↦ 1) m) {x : Vec3},
        x ∈ meshElement k (fun _ : Fin 3 ↦ 1) m e →
        (∀ p q r : Fin 3,
          0 < jacobianBezierCoeff 0 (extractedBezierControl hk Q e) p q r) ∧
        0 < jacobianDet (fun p q r ↦ bsplineVol 0 k m Q (mkVec3 p q r)) (x 0) (x 1) (x 2) := by
  intro k m a b Q
  have hk : ∀ d : Fin 3, IsSimpleOpenKnot (k d) 1 (m d) (a d) (b d) := fun _ ↦
    ⟨by norm_num [m], by norm_num [a, b],
     fun i j hij ↦ by dsimp only [k]; split_ifs <;> linarith,
     fun j hj ↦ by simp only [k, a, hj, ↓reduceIte],
     fun i hi j hj hij ↦ by
       simp only [Set.mem_Icc, m] at hi hj
       have hi' : i = 1 := by omega
       have hj' : j = 2 := by omega
       subst hi' hj'
       norm_num [k],
     fun j hj ↦ by
       dsimp only [m] at hj
       have hgt : ¬ j ≤ 1 := by omega
       simp only [k, b, hgt, ↓reduceIte]⟩
  refine ⟨hk, fun e {x} hx ↦ ?_⟩
  have he0 : ∀ d : Fin 3, (e d).val = 0 := fun d ↦ by
    have hlt := (e d).isLt
    dsimp only [m] at hlt
    simp only [numSpans_def] at hlt
    omega
  have hbs_id : ∀ {z : Vec3}, z ∈ meshElement k (fun _ : Fin 3 ↦ 1) m e →
      bsplineVol 0 k m Q z = z := by
    intro z hz
    have hz01 : ∀ d : Fin 3, 0 < z d ∧ z d < 1 := fun d ↦ by
      have hzd := hz d
      simp only [he0 d, Nat.add_zero] at hzd
      norm_num [k] at hzd
      exact hzd
    have hbasis_eval : ∀ (d : Fin 3) (j : ℕ), j < 2 →
        basis (k d) 1 j (z d) = if j = 0 then 1 - z d else z d := fun d j hj ↦ by
      rcases hz01 d with ⟨hz0, hz1⟩
      interval_cases j <;>
        (simp only [basis_succ_apply, basis_zero_apply, k, ↓reduceIte, zero_add,
          Nat.reduceAdd, one_ne_zero, add_zero, Nat.reduceLeDiff, hz0.le, hz1, and_self];
         ring)
    ext c : 1
    rw [bsplineVol_def, vec3_sum_apply_bs]
    have hnum : ∀ d : Fin 3, numBasis 1 (m d) = 2 := fun _ ↦ by
      dsimp only [m]; simp only [numBasis_def]
    have hsum : (∑ j : TensorIndex (fun _ : Fin 3 ↦ 1) m,
        tensorBasisOn k (fun _ : Fin 3 ↦ 1) (fun d ↦ (j d).val) z * Q j c) = z c := by
      let e3 : (Fin 2 × Fin 2 × Fin 2) ≃ TensorIndex (fun _ : Fin 3 ↦ 1) m :=
        { toFun := fun t d ↦ match d with
            | ⟨0, _⟩ => ⟨t.1.val, lt_of_lt_of_eq t.1.isLt (hnum 0).symm⟩
            | ⟨1, _⟩ => ⟨t.2.1.val, lt_of_lt_of_eq t.2.1.isLt (hnum 1).symm⟩
            | ⟨2, _⟩ => ⟨t.2.2.val, lt_of_lt_of_eq t.2.2.isLt (hnum 2).symm⟩
          invFun := fun j ↦
            (⟨(j 0).val, lt_of_lt_of_eq (j 0).isLt (hnum 0)⟩,
             ⟨(j 1).val, lt_of_lt_of_eq (j 1).isLt (hnum 1)⟩,
             ⟨(j 2).val, lt_of_lt_of_eq (j 2).isLt (hnum 2)⟩)
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun j ↦ by ext d; fin_cases d <;> rfl }
      rw [← Fintype.sum_equiv e3
        (fun t ↦ tensorBasisOn k (fun _ : Fin 3 ↦ 1) (fun d ↦ (e3 t d).val) z * Q (e3 t) c)
        _ (fun _ ↦ rfl)]
      have he3_0 : ∀ t, (e3 t 0).val = t.1.val := fun _ ↦ rfl
      have he3_1 : ∀ t, (e3 t 1).val = t.2.1.val := fun _ ↦ rfl
      have he3_2 : ∀ t, (e3 t 2).val = t.2.2.val := fun _ ↦ rfl
      have he3_Q : ∀ t, Q (e3 t) = mkVec3 (t.1.val : ℝ) (t.2.1.val : ℝ) (t.2.2.val : ℝ) :=
        fun _ ↦ rfl
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, tensorBasisOn_apply, Fin.prod_univ_three,
        he3_0, he3_1, he3_2, he3_Q]
      simp only [Fin.val_zero, Fin.val_one]
      rw [hbasis_eval 0 0 (by omega), hbasis_eval 0 1 (by omega),
          hbasis_eval 1 0 (by omega), hbasis_eval 1 1 (by omega),
          hbasis_eval 2 0 (by omega), hbasis_eval 2 1 (by omega)]
      fin_cases c <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two];
         norm_num; ring)
    simpa only [PiLp.smul_apply, smul_eq_mul] using hsum
  have hP_eq : extractedBezierControl hk Q e =
      fun i j l : Fin 2 ↦ mkVec3 (i : ℝ) (j : ℝ) (l : ℝ) := by
    ext i j l c
    have heq_on : ∀ u v w : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 →
        w ∈ Set.Ioo (0 : ℝ) 1 →
        evalVol 1 1 1 (fun a' b' c' ↦ extractedBezierControl hk Q e a' b' c' c) u v w =
          evalVol 1 1 1 (fun a' b' c' : Fin 2 ↦ mkVec3 (a' : ℝ) (b' : ℝ) (c' : ℝ) c) u v w := by
      intro u v w hu hv hw
      let y : Vec3 := mkVec3 u v w
      have hy_mem : y ∈ meshElement k (fun _ : Fin 3 ↦ 1) m e := fun d ↦ by
        fin_cases d <;>
          (simp only [he0, Nat.add_zero, y, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two];
           norm_num [k]; first | exact hu | exact hv | exact hw)
      have hy_bs : bsplineVol 0 k m Q y = y := hbs_id hy_mem
      have hex := congrArg (fun p : Vec3 ↦ p c)
        (bsplineVol_eq_evalBezierVol_on_meshElement 0 hk Q e hy_mem)
      rw [hy_bs, evalBezierVol_apply] at hex
      have hcoord0 : (y 0 - k 0 (0 + 1 + (e 0).val)) /
          (k 0 (0 + 1 + (e 0).val + 1) - k 0 (0 + 1 + (e 0).val)) = u := by
        simp only [he0, y, mkVec3_apply_zero]; norm_num [k]
      have hcoord1 : (y 1 - k 1 (0 + 1 + (e 1).val)) /
          (k 1 (0 + 1 + (e 1).val + 1) - k 1 (0 + 1 + (e 1).val)) = v := by
        simp only [he0, y, mkVec3_apply_one]; norm_num [k]
      have hcoord2 : (y 2 - k 2 (0 + 1 + (e 2).val)) /
          (k 2 (0 + 1 + (e 2).val + 1) - k 2 (0 + 1 + (e 2).val)) = w := by
        simp only [he0, y, mkVec3_apply_two]; norm_num [k]
      rw [hcoord0, hcoord1, hcoord2] at hex
      rw [← hex, evalVol_def]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, bernsteinEval_def]
      fin_cases c <;>
        (simp only [y, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two];
         norm_num; ring)
    exact eq_of_evalVol_eq_on_Ioo _ _
      (fun u v w hu0 hu1 hv0 hv1 hw0 hw1 ↦ heq_on u v w ⟨hu0, hu1⟩ ⟨hv0, hv1⟩ ⟨hw0, hw1⟩) i j l
  have hcoeff : ∀ p q r : Fin 3,
      0 < jacobianBezierCoeff 0 (extractedBezierControl hk Q e) p q r := by
    rw [hP_eq]
    exact unitCube_bezier_regular_witness.1
  exact ⟨hcoeff, jacobianDet_bsplineVol_pos_of_extracted_coeff_pos 0 hk Q e hcoeff hx⟩

/-! ### Mixed-Degree, General-Knot-Multiplicity, and Multi-Patch B-Spline Extraction -/

/-- General mixed-degree tensor-product B-spline volume mapping of per-direction degrees
`p : Fin 3 → ℕ` over arbitrary knot sequences `k : Fin 3 → ℕ → ℝ` and basis counts
`N : Fin 3 → ℕ`. -/
noncomputable def bsplineVolMixed (p : Fin 3 → ℕ) (k : Fin 3 → ℕ → ℝ) (N : Fin 3 → ℕ)
    (Q : (∀ d : Fin 3, Fin (N d)) → Vec3) (x : Vec3) : Vec3 :=
  ∑ j : (∀ d : Fin 3, Fin (N d)), tensorBasisOn k p (fun d ↦ (j d).val) x • Q j

/-- Definitional formula for `bsplineVolMixed`. -/
theorem bsplineVolMixed_def (p : Fin 3 → ℕ) (k : Fin 3 → ℕ → ℝ) (N : Fin 3 → ℕ)
    (Q : (∀ d : Fin 3, Fin (N d)) → Vec3) (x : Vec3) :
    bsplineVolMixed p k N Q x =
      ∑ j : (∀ d : Fin 3, Fin (N d)), tensorBasisOn k p (fun d ↦ (j d).val) x • Q j := by rfl

/-- Open physical knot-span box `∏ d, (k d (q d), k d (q d + 1))`. -/
def spanBoxOpen (k : Fin 3 → ℕ → ℝ) (q : Fin 3 → ℕ) : Set Vec3 :=
  {x : Vec3 | ∀ d : Fin 3, k d (q d) < x d ∧ x d < k d (q d + 1)}

/-- Half-open physical knot-span box `∏ d, [k d (q d), k d (q d + 1))`. -/
def spanBoxHalfOpen (k : Fin 3 → ℕ → ℝ) (q : Fin 3 → ℕ) : Set Vec3 :=
  {x : Vec3 | ∀ d : Fin 3, k d (q d) ≤ x d ∧ x d < k d (q d + 1)}

/-- Closed physical knot-span box `∏ d, [k d (q d), k d (q d + 1)]`. -/
def spanBoxClosed (k : Fin 3 → ℕ → ℝ) (q : Fin 3 → ℕ) : Set Vec3 :=
  {x : Vec3 | ∀ d : Fin 3, k d (q d) ≤ x d ∧ x d ≤ k d (q d + 1)}

/-- Membership characterization for `spanBoxOpen`. -/
theorem mem_spanBoxOpen {k : Fin 3 → ℕ → ℝ} {q : Fin 3 → ℕ} {x : Vec3} :
    x ∈ spanBoxOpen k q ↔ ∀ d : Fin 3, k d (q d) < x d ∧ x d < k d (q d + 1) := by
  unfold spanBoxOpen; rfl

/-- Membership characterization for `spanBoxHalfOpen`. -/
theorem mem_spanBoxHalfOpen {k : Fin 3 → ℕ → ℝ} {q : Fin 3 → ℕ} {x : Vec3} :
    x ∈ spanBoxHalfOpen k q ↔ ∀ d : Fin 3, k d (q d) ≤ x d ∧ x d < k d (q d + 1) := by
  unfold spanBoxHalfOpen; rfl

/-- Membership characterization for `spanBoxClosed`. -/
theorem mem_spanBoxClosed {k : Fin 3 → ℕ → ℝ} {q : Fin 3 → ℕ} {x : Vec3} :
    x ∈ spanBoxClosed k q ↔ ∀ d : Fin 3, k d (q d) ≤ x d ∧ x d ≤ k d (q d + 1) := by
  unfold spanBoxClosed; rfl

private lemma natDegree_bernstein_comp_local (p r : ℕ) (u v : ℝ) :
    ((bernsteinPolynomial ℝ p r).comp
      (Polynomial.C (1 / (v - u)) * (Polynomial.X - Polynomial.C u))).natDegree ≤ p := by
  have hdegB : (bernsteinPolynomial ℝ p r).natDegree ≤ p := by
    rw [bernsteinPolynomial]
    by_cases hr : r ≤ p
    · have h1 : ((p.choose r : ℝ[X]) * X ^ r).natDegree ≤ r :=
        Polynomial.natDegree_mul_le.trans (by simp)
      have h2 : ((1 - X : ℝ[X]) ^ (p - r)).natDegree ≤ p - r :=
        Polynomial.natDegree_pow_le.trans (by
          have : (1 - X : ℝ[X]).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp)
          nlinarith)
      exact Polynomial.natDegree_mul_le.trans (by omega)
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hr)]; simp
  have hdegL : (Polynomial.C (1 / (v - u)) * (Polynomial.X - Polynomial.C u)).natDegree ≤ 1 :=
    Polynomial.natDegree_mul_le.trans (by simp)
  exact Polynomial.natDegree_comp_le.trans (by nlinarith)

/-- Kronecker-product inverse Bézier extraction matrix on an arbitrary non-degenerate knot span
`q : Fin 3 → ℕ` (with `p d ≤ q d` and `k d (q d) < k d (q d + 1)`). -/
noncomputable def spanInvExtractionMatrix (k : Fin 3 → ℕ → ℝ) (p q : Fin 3 → ℕ) :
    Matrix (LocalIndex p) (LocalIndex p) ℝ :=
  Matrix.of fun r s ↦ ∏ d : Fin 3, bezierInvExtraction1D (k d) (p d) (q d - p d) (r d) (s d)

theorem spanInvExtractionMatrix_def (k : Fin 3 → ℕ → ℝ) (p q : Fin 3 → ℕ)
    (r s : LocalIndex p) :
    spanInvExtractionMatrix k p q r s =
      ∏ d : Fin 3, bezierInvExtraction1D (k d) (p d) (q d - p d) (r d) (s d) := by
  unfold spanInvExtractionMatrix; rfl

private lemma localBernstein1D_span_eq {k : ℕ → ℝ} (hk : Monotone k) {p q : ℕ} (hpq : p ≤ q)
    (hspan : k q < k (q + 1)) (s : Fin (p + 1)) {t : ℝ} (ht : t ∈ Set.Ioo (k q) (k (q + 1))) :
    localBernstein1D p s.val (k q) (k (q + 1)) t =
      ∑ r : Fin (p + 1), bezierInvExtraction1D k p (q - p) r s *
        basis k p ((q - p) + r.val) t := by
  let u := k q
  let v := k (q + 1)
  let L : ℝ[X] := Polynomial.C (1 / (v - u)) * (Polynomial.X - Polynomial.C u)
  have hrepro := congrArg (Polynomial.eval t)
    (sum_deBoorFixDual_mul_basisPoly hk hpq hspan u (natDegree_bernstein_comp_local p s.val u v))
  simp only [eval_finsetSum, eval_mul, eval_C] at hrepro
  have hbij := sum_fin_eq_activeSpan (p := p) (q := q) hpq
    (fun idx ↦ deBoorFixDual k p idx u ((bernsteinPolynomial ℝ p s.val).comp L) * basis k p idx t)
  have hfree : ∀ j, k j ≤ u ∨ v ≤ k j := fun j ↦ (le_or_gt j q).imp (hk ·) (hk ·)
  have hadd : p + (q - p) = q := Nat.add_sub_of_le hpq
  calc
    localBernstein1D p s.val u v t
        = ((bernsteinPolynomial ℝ p s.val).comp L).eval t := by
          simp only [localBernstein1D_apply, Polynomial.eval_comp, L, eval_mul, eval_C, eval_sub,
            eval_X]
          congr 1; ring
    _ = ∑ idx ∈ activeSpanIndices p q,
          deBoorFixDual k p idx u ((bernsteinPolynomial ℝ p s.val).comp L) * basis k p idx t :=
        hrepro.symm.trans (Finset.sum_congr rfl fun idx _ ↦ by
          rw [basis_eq_eval_basisPoly hfree p idx ht])
    _ = ∑ r : Fin (p + 1), bezierInvExtraction1D k p (q - p) r s *
          basis k p ((q - p) + r.val) t :=
        hbij.symm.trans (Finset.sum_congr rfl fun r _ ↦ by
          rw [bezierInvExtraction1D_def, hadd])

private lemma localBernsteinOn_span_eq {k : Fin 3 → ℕ → ℝ} (hk : ∀ d, Monotone (k d))
    {p q : Fin 3 → ℕ} (hpq : ∀ d, p d ≤ q d) (hspan : ∀ d, k d (q d) < k d (q d + 1))
    (s : LocalIndex p) {x : Vec3} (hx : x ∈ spanBoxOpen k q) :
    (∏ d : Fin 3, localBernstein1D (p d) (s d).val (k d (q d)) (k d (q d + 1)) (x d)) =
      ∑ r : LocalIndex p,
        spanInvExtractionMatrix k p q r s *
          tensorBasisOn k p (fun d ↦ (q d - p d) + (r d).val) x := by
  calc
    (∏ d : Fin 3, localBernstein1D (p d) (s d).val (k d (q d)) (k d (q d + 1)) (x d))
        = ∏ d : Fin 3, ∑ r : Fin (p d + 1),
            bezierInvExtraction1D (k d) (p d) (q d - p d) r (s d) *
              basis (k d) (p d) ((q d - p d) + r.val) (x d) :=
          Finset.prod_congr rfl fun d _ ↦
            localBernstein1D_span_eq (hk d) (hpq d) (hspan d) (s d) (hx d)
    _ = ∑ r : LocalIndex p, ∏ d : Fin 3,
          (bezierInvExtraction1D (k d) (p d) (q d - p d) (r d) (s d) *
            basis (k d) (p d) ((q d - p d) + (r d).val) (x d)) :=
          Fintype.prod_sum _
    _ = ∑ r : LocalIndex p,
          spanInvExtractionMatrix k p q r s *
            tensorBasisOn k p (fun d ↦ (q d - p d) + (r d).val) x :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.prod_mul_distrib, spanInvExtractionMatrix_def, tensorBasisOn_apply]

/-- Invertibility of `spanInvExtractionMatrix` on any non-degenerate knot span of an arbitrary
monotone knot sequence. -/
theorem spanInvExtractionMatrix_isUnit {k : Fin 3 → ℕ → ℝ} (hk : ∀ d, Monotone (k d))
    {p q : Fin 3 → ℕ} (hpq : ∀ d, p d ≤ q d) (hspan : ∀ d, k d (q d) < k d (q d + 1)) :
    IsUnit (spanInvExtractionMatrix k p q) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hvan : ∀ x ∈ spanBoxOpen k q,
      ∑ s : LocalIndex p, v s *
        (∏ d : Fin 3, localBernstein1D (p d) (s d).val (k d (q d)) (k d (q d + 1)) (x d)) = 0 := by
    intro x hx
    calc
      ∑ s : LocalIndex p, v s *
          (∏ d : Fin 3, localBernstein1D (p d) (s d).val (k d (q d)) (k d (q d + 1)) (x d))
          = ∑ s : LocalIndex p, ∑ r : LocalIndex p,
              (spanInvExtractionMatrix k p q r s * v s) *
                tensorBasisOn k p (fun d ↦ (q d - p d) + (r d).val) x :=
            Finset.sum_congr rfl fun s _ ↦ by
              rw [localBernsteinOn_span_eq hk hpq hspan s hx, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ r : LocalIndex p, (spanInvExtractionMatrix k p q *ᵥ v) r *
            tensorBasisOn k p (fun d ↦ (q d - p d) + (r d).val) x := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [← Finset.sum_mul, Matrix.mulVec, dotProduct]
      _ = 0 := by simp [hv0]
  have hli : LinearIndependent ℝ (fun (s : LocalIndex p) (x : openBox (fun d ↦ k d (q d))
      (fun d ↦ k d (q d + 1))) ↦
      ∏ d : Fin 3, localBernstein1D (p d) (s d).val (k d (q d)) (k d (q d + 1)) (x.1 d)) := by
    refine linearIndependent_prod_openBox (I := fun d ↦ Fin (p d + 1))
      (u := fun d ↦ k d (q d)) (v := fun d ↦ k d (q d + 1))
      (φ := fun d r t ↦ localBernstein1D (p d) r.val (k d (q d)) (k d (q d + 1)) t) fun d ↦ ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hlt := hspan d
    refine eq_zero_of_sum_bernsteinEval_eq_zero_on_Ioo c fun τ hτ0 hτ1 ↦ ?_
    let t := k d (q d) + τ * (k d (q d + 1) - k d (q d))
    have ht_mem : t ∈ Set.Ioo (k d (q d)) (k d (q d + 1)) :=
      ⟨by nlinarith, by nlinarith⟩
    have hratio : (t - k d (q d)) / (k d (q d + 1) - k d (q d)) = τ := by
      dsimp [t]
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.mpr hlt).ne']
    have h0 := congr_fun hc ⟨t, ht_mem⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      localBernstein1D_apply, ← bernsteinEval_eq_eval_bernsteinPolynomial, hratio] at h0
    exact h0
  exact hv_ne (funext (Fintype.linearIndependent_iff.mp hli v (by
    ext ⟨x, hx⟩
    have hx_open : x ∈ spanBoxOpen k q := mem_openBox.mp hx
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hvan x hx_open)))

private lemma sum_tensor_eq_local_on_spanHalfOpen {k : Fin 3 → ℕ → ℝ} (hk : ∀ d, Monotone (k d))
    {p N q : Fin 3 → ℕ} (hpq : ∀ d, p d ≤ q d) (hqN : ∀ d, q d < N d)
    (c : (∀ d, Fin (N d)) → ℝ) {x : Vec3} (hx : x ∈ spanBoxHalfOpen k q) :
    ∑ s : (∀ d, Fin (N d)), c s * tensorBasisOn k p (fun d ↦ (s d).val) x =
      ∑ r : LocalIndex p,
        c (fun d ↦ ⟨(q d - p d) + (r d).val, (by
          have := hpq d; have := hqN d; have := (r d).isLt; omega)⟩) *
          tensorBasisOn k p (fun d ↦ (q d - p d) + (r d).val) x := by
  let emb : LocalIndex p → (∀ d, Fin (N d)) := fun r d ↦
    ⟨(q d - p d) + (r d).val, by have := hpq d; have := hqN d; have := (r d).isLt; omega⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ by
    ext d; have := congrArg (fun f ↦ (f d).val) h; dsimp [emb] at this; omega
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) (fun s _ hs ↦ by
      by_contra hne
      have htb := right_ne_zero_of_mul hne
      have hact (d : Fin 3) : q d - p d ≤ (s d).val ∧ (s d).val ≤ q d := by
        have hm := mem_activeSpanIndices_of_basis_ne_zero (hk d) (hx d)
          fun h0 ↦ htb (Finset.prod_eq_zero (Finset.mem_univ d) h0)
        rwa [mem_activeSpanIndices] at hm
      exact hs (Finset.mem_image.mpr ⟨fun d ↦ ⟨(s d).val - (q d - p d), by
          have := hact d; have := hpq d; omega⟩,
        Finset.mem_univ _, by ext d; dsimp [emb]; have := hact d; omega⟩)),
    Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]

private def packLocalMixed (n : Fin 3 → ℕ)
    (i : Fin (n 0 + 2)) (j : Fin (n 1 + 2)) (l : Fin (n 2 + 2)) :
    LocalIndex (fun d ↦ n d + 1) :=
  fun d ↦ match d with
    | ⟨0, _⟩ => i
    | ⟨1, _⟩ => j
    | ⟨2, _⟩ => l

/-- Exact local mixed-degree Bézier control net extracted on knot span `q : Fin 3 → ℕ` from a
global mixed-degree B-spline control net `Q` over arbitrary monotone knot vectors `k` (allowing
interior knot multiplicities). -/
noncomputable def extractedBezierControlSpan (n : Fin 3 → ℕ)
    (k : Fin 3 → ℕ → ℝ) (N q : Fin 3 → ℕ)
    (hpq : ∀ d, n d + 1 ≤ q d) (hqN : ∀ d, q d < N d)
    (Q : (∀ d : Fin 3, Fin (N d)) → Vec3)
    (i : Fin (n 0 + 2)) (j : Fin (n 1 + 2)) (l : Fin (n 2 + 2)) : Vec3 :=
  let p : Fin 3 → ℕ := fun d ↦ n d + 1
  let s := packLocalMixed n i j l
  ∑ r : LocalIndex p,
    ((spanInvExtractionMatrix k p q)⁻¹ s r) •
      Q (fun d ↦ ⟨(q d - p d) + (r d).val, by
        have := hpq d; have := hqN d; have := (r d).isLt; dsimp [p] at *; omega⟩)

/-- Definitional formula for `extractedBezierControlSpan`. -/
theorem extractedBezierControlSpan_def (n : Fin 3 → ℕ)
    (k : Fin 3 → ℕ → ℝ) (N q : Fin 3 → ℕ)
    (hpq : ∀ d, n d + 1 ≤ q d) (hqN : ∀ d, q d < N d)
    (Q : (∀ d : Fin 3, Fin (N d)) → Vec3)
    (i : Fin (n 0 + 2)) (j : Fin (n 1 + 2)) (l : Fin (n 2 + 2)) :
    extractedBezierControlSpan n k N q hpq hqN Q i j l =
      let p : Fin 3 → ℕ := fun d ↦ n d + 1
      let s : LocalIndex p := fun d ↦ match d with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => l
      ∑ r : LocalIndex p,
        ((spanInvExtractionMatrix k p q)⁻¹ s r) •
          Q (fun d ↦ ⟨(q d - p d) + (r d).val, by
            have := hpq d; have := hqN d; have := (r d).isLt; dsimp [p] at *; omega⟩) := by rfl

/-- **Exact Bézier extraction identity for mixed-degree arbitrary-knot B-spline volumes**:
on every open knot-span box `spanBoxOpen k q`, `bsplineVolMixed` agrees identically with the
extracted mixed-degree Bézier volume `evalBezierVolMixed (n 0 + 1) (n 1 + 1) (n 2 + 1)`. -/
theorem bsplineVolMixed_eq_evalBezierVolMixed_on_spanOpen (n : Fin 3 → ℕ)
    {k : Fin 3 → ℕ → ℝ} (hk : ∀ d, Monotone (k d))
    {N q : Fin 3 → ℕ} (hpq : ∀ d, n d + 1 ≤ q d) (hqN : ∀ d, q d < N d)
    (hspan : ∀ d, k d (q d) < k d (q d + 1))
    (Q : (∀ d : Fin 3, Fin (N d)) → Vec3)
    {x : Vec3} (hx : x ∈ spanBoxOpen k q) :
    bsplineVolMixed (fun d ↦ n d + 1) k N Q x =
      evalBezierVolMixed (n 0 + 1) (n 1 + 1) (n 2 + 1)
        (extractedBezierControlSpan n k N q hpq hqN Q)
        ((x 0 - k 0 (q 0)) / (k 0 (q 0 + 1) - k 0 (q 0)))
        ((x 1 - k 1 (q 1)) / (k 1 (q 1 + 1) - k 1 (q 1)))
        ((x 2 - k 2 (q 2)) / (k 2 (q 2 + 1) - k 2 (q 2))) := by
  let p : Fin 3 → ℕ := fun d ↦ n d + 1
  let C_inv := spanInvExtractionMatrix k p q
  have hC_unit : IsUnit C_inv.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (spanInvExtractionMatrix_isUnit hk hpq hspan)
  have hx_ho : x ∈ spanBoxHalfOpen k q := fun d ↦ ⟨(hx d).1.le, (hx d).2⟩
  ext c
  rw [bsplineVolMixed_def, vec3_sum_apply_bs]
  have hloc : (∑ j : (∀ d, Fin (N d)), tensorBasisOn k p (fun d ↦ (j d).val) x • Q j) c =
      ∑ r : LocalIndex p,
        tensorBasisOn k p (fun d ↦ (q d - p d) + (r d).val) x *
          Q (fun d ↦ ⟨(q d - p d) + (r d).val, by
            have := hpq d; have := hqN d; have := (r d).isLt; dsimp [p] at *; omega⟩) c := by
    have h1 := sum_tensor_eq_local_on_spanHalfOpen hk hpq hqN (fun j ↦ Q j c) hx_ho
    simpa only [vec3_sum_apply_bs, PiLp.smul_apply, smul_eq_mul, mul_comm] using h1
  rw [vec3_sum_apply_bs] at hloc
  rw [hloc]
  let u := (x 0 - k 0 (q 0)) / (k 0 (q 0 + 1) - k 0 (q 0))
  let v := (x 1 - k 1 (q 1)) / (k 1 (q 1 + 1) - k 1 (q 1))
  let w := (x 2 - k 2 (q 2)) / (k 2 (q 2 + 1) - k 2 (q 2))
  have hbez : evalBezierVolMixed (n 0 + 1) (n 1 + 1) (n 2 + 1)
      (extractedBezierControlSpan n k N q hpq hqN Q) u v w c =
      ∑ s : LocalIndex p,
        (∏ d : Fin 3, localBernstein1D (p d) (s d).val (k d (q d)) (k d (q d + 1)) (x d)) *
          extractedBezierControlSpan n k N q hpq hqN Q (s 0) (s 1) (s 2) c := by
    rw [evalBezierVolMixed_def]
    let eIdx : (Fin (n 0 + 2) × Fin (n 1 + 2) × Fin (n 2 + 2)) ≃ LocalIndex p :=
      { toFun := fun t ↦ packLocalMixed n t.1 t.2.1 t.2.2
        invFun := fun s ↦ (s 0, s 1, s 2)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun s ↦ by ext d; fin_cases d <;> rfl }
    have hprod : (∑ i : Fin (n 0 + 2), ∑ j : Fin (n 1 + 2), ∑ l : Fin (n 2 + 2),
        (bernsteinEval (n 0 + 1) i u * bernsteinEval (n 1 + 1) j v *
          bernsteinEval (n 2 + 1) l w) •
          extractedBezierControlSpan n k N q hpq hqN Q i j l) c =
        ∑ t : Fin (n 0 + 2) × Fin (n 1 + 2) × Fin (n 2 + 2),
          (∏ d : Fin 3,
            localBernstein1D (p d) (eIdx t d).val (k d (q d)) (k d (q d + 1)) (x d)) *
            extractedBezierControlSpan n k N q hpq hqN Q
              (eIdx t 0) (eIdx t 1) (eIdx t 2) c := by
      simp only [Fintype.sum_prod_type, vec3_sum_apply_bs, PiLp.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Fin.prod_univ_three]
      simp only [eIdx, p, localBernstein1D_eq_bernsteinEval, u, v, w]
      rfl
    rw [hprod]
    exact Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl
  rw [hbez]
  have hpack : ∀ s : LocalIndex p, packLocalMixed n (s 0) (s 1) (s 2) = s :=
    fun s ↦ by ext d; fin_cases d <;> rfl
  have hlb : ∀ s : LocalIndex p,
      (∏ d : Fin 3, localBernstein1D (p d) (s d).val (k d (q d)) (k d (q d + 1)) (x d)) =
        ∑ r : LocalIndex p,
          C_inv r s * tensorBasisOn k p (fun d ↦ (q d - p d) + (r d).val) x := fun s ↦
    localBernsteinOn_span_eq hk hpq hspan s hx
  simp_rw [hlb, extractedBezierControlSpan, hpack, vec3_sum_apply_bs, PiLp.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ i : LocalIndex p,
      (∑ s : LocalIndex p,
        C_inv r s * tensorBasisOn k p (fun d ↦ (q d - p d) + (r d).val) x *
          (C_inv⁻¹ s i * Q (fun d ↦ ⟨(q d - p d) + (i d).val, by
            have := hpq d; have := hqN d; have := (i d).isLt; dsimp [p] at *; omega⟩) c)) =
        (if r = i then 1 else 0) *
          (tensorBasisOn k p (fun d ↦ (q d - p d) + (r d).val) x *
            Q (fun d ↦ ⟨(q d - p d) + (i d).val, by
              have := hpq d; have := hqN d; have := (i d).isLt; dsimp [p] at *; omega⟩) c) := by
    intro i
    have hfactor : (∑ s : LocalIndex p,
        C_inv r s * tensorBasisOn k p (fun d ↦ (q d - p d) + (r d).val) x *
          (C_inv⁻¹ s i * Q (fun d ↦ ⟨(q d - p d) + (i d).val, by
            have := hpq d; have := hqN d; have := (i d).isLt; dsimp [p] at *; omega⟩) c)) =
        (∑ s : LocalIndex p, C_inv r s * C_inv⁻¹ s i) *
          (tensorBasisOn k p (fun d ↦ (q d - p d) + (r d).val) x *
            Q (fun d ↦ ⟨(q d - p d) + (i d).val, by
              have := hpq d; have := hqN d; have := (i d).isLt; dsimp [p] at *; omega⟩) c) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hfactor]
    have hid : (∑ s : LocalIndex p, C_inv r s * C_inv⁻¹ s i) = if r = i then 1 else 0 := by
      have hmul : (C_inv * C_inv⁻¹) r i =
          (1 : Matrix (LocalIndex p) (LocalIndex p) ℝ) r i :=
        congrFun (congrFun (Matrix.mul_nonsing_inv C_inv hC_unit) r) i
      simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
    rw [hid]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Exact element-level Jacobian determinant factorization for mixed-degree arbitrary-knot
B-spline volumes on any open knot span `spanBoxOpen k q`. -/
theorem jacobianDet_bsplineVolMixed_eq_on_spanOpen (n : Fin 3 → ℕ)
    {k : Fin 3 → ℕ → ℝ} (hk : ∀ d, Monotone (k d))
    {N q : Fin 3 → ℕ} (hpq : ∀ d, n d + 1 ≤ q d) (hqN : ∀ d, q d < N d)
    (hspan : ∀ d, k d (q d) < k d (q d + 1))
    (Q : (∀ d : Fin 3, Fin (N d)) → Vec3)
    {x : Vec3} (hx : x ∈ spanBoxOpen k q) :
    let u₀ := k 0 (q 0)
    let u₁ := k 0 (q 0 + 1)
    let v₀ := k 1 (q 1)
    let v₁ := k 1 (q 1 + 1)
    let w₀ := k 2 (q 2)
    let w₁ := k 2 (q 2 + 1)
    jacobianDet (fun p' q' r' ↦ bsplineVolMixed (fun d ↦ n d + 1) k N Q (mkVec3 p' q' r'))
        (x 0) (x 1) (x 2) =
      (1 / (u₁ - u₀)) * ((1 / (v₁ - v₀)) * ((1 / (w₁ - w₀)) *
        jacobianDet (evalBezierVolMixed (n 0 + 1) (n 1 + 1) (n 2 + 1)
            (extractedBezierControlSpan n k N q hpq hqN Q))
          ((x 0 - u₀) / (u₁ - u₀)) ((x 1 - v₀) / (v₁ - v₀)) ((x 2 - w₀) / (w₁ - w₀)))) := by
  intro u₀ u₁ v₀ v₁ w₀ w₁
  let P_e := extractedBezierControlSpan n k N q hpq hqN Q
  let u := (x 0 - u₀) / (u₁ - u₀)
  let v := (x 1 - v₀) / (v₁ - v₀)
  let w := (x 2 - w₀) / (w₁ - w₀)
  have hdu_bez := hasDerivAt_evalBezierVolMixed_u (n 0) (n 1 + 1) (n 2 + 1) P_e u v w
  have hdv_bez := hasDerivAt_evalBezierVolMixed_v (n 0 + 1) (n 1) (n 2 + 1) P_e u v w
  have hdw_bez := hasDerivAt_evalBezierVolMixed_w (n 0 + 1) (n 1 + 1) (n 2) P_e u v w
  have haff_u : HasDerivAt (fun t ↦ (t - u₀) / (u₁ - u₀)) (1 / (u₁ - u₀)) (x 0) := by
    convert ((hasDerivAt_id' (x 0)).sub_const u₀).div_const (u₁ - u₀) using 1
  have haff_v : HasDerivAt (fun t ↦ (t - v₀) / (v₁ - v₀)) (1 / (v₁ - v₀)) (x 1) := by
    convert ((hasDerivAt_id' (x 1)).sub_const v₀).div_const (v₁ - v₀) using 1
  have haff_w : HasDerivAt (fun t ↦ (t - w₀) / (w₁ - w₀)) (1 / (w₁ - w₀)) (x 2) := by
    convert ((hasDerivAt_id' (x 2)).sub_const w₀).div_const (w₁ - w₀) using 1
  have hdu_comp : HasDerivAt
      (fun t ↦ evalBezierVolMixed (n 0 + 1) (n 1 + 1) (n 2 + 1) P_e ((t - u₀) / (u₁ - u₀)) v w)
      ((1 / (u₁ - u₀)) •
        deriv (fun s ↦ evalBezierVolMixed (n 0 + 1) (n 1 + 1) (n 2 + 1) P_e s v w) u) (x 0) := by
    rw [hdu_bez.deriv]
    exact hdu_bez.scomp (x 0) haff_u
  have hdv_comp : HasDerivAt
      (fun t ↦ evalBezierVolMixed (n 0 + 1) (n 1 + 1) (n 2 + 1) P_e u ((t - v₀) / (v₁ - v₀)) w)
      ((1 / (v₁ - v₀)) •
        deriv (fun s ↦ evalBezierVolMixed (n 0 + 1) (n 1 + 1) (n 2 + 1) P_e u s w) v) (x 1) := by
    rw [hdv_bez.deriv]
    exact hdv_bez.scomp (x 1) haff_v
  have hdw_comp : HasDerivAt
      (fun t ↦ evalBezierVolMixed (n 0 + 1) (n 1 + 1) (n 2 + 1) P_e u v ((t - w₀) / (w₁ - w₀)))
      ((1 / (w₁ - w₀)) •
        deriv (fun s ↦ evalBezierVolMixed (n 0 + 1) (n 1 + 1) (n 2 + 1) P_e u v s) w) (x 2) := by
    rw [hdw_bez.deriv]
    exact hdw_bez.scomp (x 2) haff_w
  have hev_u :
      (fun t ↦ bsplineVolMixed (fun d ↦ n d + 1) k N Q (mkVec3 t (x 1) (x 2))) =ᶠ[nhds (x 0)]
      fun t ↦ evalBezierVolMixed (n 0 + 1) (n 1 + 1) (n 2 + 1) P_e ((t - u₀) / (u₁ - u₀)) v w := by
    filter_upwards [Ioo_mem_nhds (hx 0).1 (hx 0).2] with t ht
    have hmem : mkVec3 t (x 1) (x 2) ∈ spanBoxOpen k q := fun d ↦ by
      fin_cases d
      · simpa [mkVec3_apply_zero, u₀, u₁] using ht
      · simpa [mkVec3_apply_one, v₀, v₁] using hx 1
      · simpa [mkVec3_apply_two, w₀, w₁] using hx 2
    have heq := bsplineVolMixed_eq_evalBezierVolMixed_on_spanOpen n hk hpq hqN hspan Q hmem
    simpa only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two] using heq
  have hev_v :
      (fun t ↦ bsplineVolMixed (fun d ↦ n d + 1) k N Q (mkVec3 (x 0) t (x 2))) =ᶠ[nhds (x 1)]
      fun t ↦ evalBezierVolMixed (n 0 + 1) (n 1 + 1) (n 2 + 1) P_e u ((t - v₀) / (v₁ - v₀)) w := by
    filter_upwards [Ioo_mem_nhds (hx 1).1 (hx 1).2] with t ht
    have hmem : mkVec3 (x 0) t (x 2) ∈ spanBoxOpen k q := fun d ↦ by
      fin_cases d
      · simpa [mkVec3_apply_zero, u₀, u₁] using hx 0
      · simpa [mkVec3_apply_one, v₀, v₁] using ht
      · simpa [mkVec3_apply_two, w₀, w₁] using hx 2
    have heq := bsplineVolMixed_eq_evalBezierVolMixed_on_spanOpen n hk hpq hqN hspan Q hmem
    simpa only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two] using heq
  have hev_w :
      (fun t ↦ bsplineVolMixed (fun d ↦ n d + 1) k N Q (mkVec3 (x 0) (x 1) t)) =ᶠ[nhds (x 2)]
      fun t ↦ evalBezierVolMixed (n 0 + 1) (n 1 + 1) (n 2 + 1) P_e u v ((t - w₀) / (w₁ - w₀)) := by
    filter_upwards [Ioo_mem_nhds (hx 2).1 (hx 2).2] with t ht
    have hmem : mkVec3 (x 0) (x 1) t ∈ spanBoxOpen k q := fun d ↦ by
      fin_cases d
      · simpa [mkVec3_apply_zero, u₀, u₁] using hx 0
      · simpa [mkVec3_apply_one, v₀, v₁] using hx 1
      · simpa [mkVec3_apply_two, w₀, w₁] using ht
    have heq := bsplineVolMixed_eq_evalBezierVolMixed_on_spanOpen n hk hpq hqN hspan Q hmem
    simpa only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two] using heq
  have hdu_bs := hdu_comp.congr_of_eventuallyEq hev_u
  have hdv_bs := hdv_comp.congr_of_eventuallyEq hev_v
  have hdw_bs := hdw_comp.congr_of_eventuallyEq hev_w
  rw [jacobianDet_def, jacobianDet_def, hdu_bs.deriv, hdv_bs.deriv, hdw_bs.deriv,
    det3_smul_left, det3_smul_mid, det3_smul_right]

/-- **Open-element regularity for mixed-degree, arbitrary-knot B-spline volumes**:
strict positivity of `jacobianBezierCoeffMixed` on the extracted Bézier net implies strict
positivity of the Jacobian determinant of `bsplineVolMixed` on `spanBoxOpen k q`. -/
theorem jacobianDet_bsplineVolMixed_pos_of_extracted_coeff_pos (n : Fin 3 → ℕ)
    {k : Fin 3 → ℕ → ℝ} (hk : ∀ d, Monotone (k d))
    {N q : Fin 3 → ℕ} (hpq : ∀ d, n d + 1 ≤ q d) (hqN : ∀ d, q d < N d)
    (hspan : ∀ d, k d (q d) < k d (q d + 1))
    (Q : (∀ d : Fin 3, Fin (N d)) → Vec3)
    (hpos : ∀ (p' : Fin (3 * n 0 + 3)) (q' : Fin (3 * n 1 + 3)) (r' : Fin (3 * n 2 + 3)),
      0 < jacobianBezierCoeffMixed (n 0) (n 1) (n 2)
        (extractedBezierControlSpan n k N q hpq hqN Q) p' q' r')
    {x : Vec3} (hx : x ∈ spanBoxOpen k q) :
    0 < jacobianDet (fun p' q' r' ↦ bsplineVolMixed (fun d ↦ n d + 1) k N Q (mkVec3 p' q' r'))
      (x 0) (x 1) (x 2) := by
  rw [jacobianDet_bsplineVolMixed_eq_on_spanOpen n hk hpq hqN hspan Q hx]
  have hu_pos : 0 < k 0 (q 0 + 1) - k 0 (q 0) := sub_pos.mpr (hspan 0)
  have hv_pos : 0 < k 1 (q 1 + 1) - k 1 (q 1) := sub_pos.mpr (hspan 1)
  have hw_pos : 0 < k 2 (q 2 + 1) - k 2 (q 2) := sub_pos.mpr (hspan 2)
  have hu0 : 0 ≤ (x 0 - k 0 (q 0)) / (k 0 (q 0 + 1) - k 0 (q 0)) :=
    div_nonneg (sub_nonneg.mpr (hx 0).1.le) hu_pos.le
  have hu1 : (x 0 - k 0 (q 0)) / (k 0 (q 0 + 1) - k 0 (q 0)) ≤ 1 := by
    rw [div_le_one hu_pos]; linarith [(hx 0).2]
  have hv0 : 0 ≤ (x 1 - k 1 (q 1)) / (k 1 (q 1 + 1) - k 1 (q 1)) :=
    div_nonneg (sub_nonneg.mpr (hx 1).1.le) hv_pos.le
  have hv1 : (x 1 - k 1 (q 1)) / (k 1 (q 1 + 1) - k 1 (q 1)) ≤ 1 := by
    rw [div_le_one hv_pos]; linarith [(hx 1).2]
  have hw0 : 0 ≤ (x 2 - k 2 (q 2)) / (k 2 (q 2 + 1) - k 2 (q 2)) :=
    div_nonneg (sub_nonneg.mpr (hx 2).1.le) hw_pos.le
  have hw1 : (x 2 - k 2 (q 2)) / (k 2 (q 2 + 1) - k 2 (q 2)) ≤ 1 := by
    rw [div_le_one hw_pos]; linarith [(hx 2).2]
  have hdet_pos := jacobianDet_evalBezierVolMixed_pos_of_coeff_pos (n 0) (n 1) (n 2)
    (extractedBezierControlSpan n k N q hpq hqN Q) hpos hu0 hu1 hv0 hv1 hw0 hw1
  exact mul_pos (one_div_pos.mpr hu_pos)
    (mul_pos (one_div_pos.mpr hv_pos) (mul_pos (one_div_pos.mpr hw_pos) hdet_pos))

/-- **Closed-element regularity for extracted mixed-degree Bézier elements**:
on the entire closed knot-span box `spanBoxClosed k q` (including element boundaries and corners),
strict positivity of `jacobianBezierCoeffMixed` implies strict positivity of the Jacobian
determinant of the extracted Bézier element mapped over `[0, 1]^3`. -/
theorem jacobianDet_extractedBezierSpan_pos_on_closedElement (n : Fin 3 → ℕ)
    {k : Fin 3 → ℕ → ℝ} {N q : Fin 3 → ℕ}
    (hpq : ∀ d, n d + 1 ≤ q d) (hqN : ∀ d, q d < N d)
    (hspan : ∀ d, k d (q d) < k d (q d + 1))
    (Q : (∀ d : Fin 3, Fin (N d)) → Vec3)
    (hpos : ∀ (p' : Fin (3 * n 0 + 3)) (q' : Fin (3 * n 1 + 3)) (r' : Fin (3 * n 2 + 3)),
      0 < jacobianBezierCoeffMixed (n 0) (n 1) (n 2)
        (extractedBezierControlSpan n k N q hpq hqN Q) p' q' r')
    {x : Vec3} (hx : x ∈ spanBoxClosed k q) :
    0 < jacobianDet (evalBezierVolMixed (n 0 + 1) (n 1 + 1) (n 2 + 1)
        (extractedBezierControlSpan n k N q hpq hqN Q))
      ((x 0 - k 0 (q 0)) / (k 0 (q 0 + 1) - k 0 (q 0)))
      ((x 1 - k 1 (q 1)) / (k 1 (q 1 + 1) - k 1 (q 1)))
      ((x 2 - k 2 (q 2)) / (k 2 (q 2 + 1) - k 2 (q 2))) := by
  have hu_pos : 0 < k 0 (q 0 + 1) - k 0 (q 0) := sub_pos.mpr (hspan 0)
  have hv_pos : 0 < k 1 (q 1 + 1) - k 1 (q 1) := sub_pos.mpr (hspan 1)
  have hw_pos : 0 < k 2 (q 2 + 1) - k 2 (q 2) := sub_pos.mpr (hspan 2)
  have hu0 : 0 ≤ (x 0 - k 0 (q 0)) / (k 0 (q 0 + 1) - k 0 (q 0)) :=
    div_nonneg (sub_nonneg.mpr (hx 0).1) hu_pos.le
  have hu1 : (x 0 - k 0 (q 0)) / (k 0 (q 0 + 1) - k 0 (q 0)) ≤ 1 := by
    rw [div_le_one hu_pos]; linarith [(hx 0).2]
  have hv0 : 0 ≤ (x 1 - k 1 (q 1)) / (k 1 (q 1 + 1) - k 1 (q 1)) :=
    div_nonneg (sub_nonneg.mpr (hx 1).1) hv_pos.le
  have hv1 : (x 1 - k 1 (q 1)) / (k 1 (q 1 + 1) - k 1 (q 1)) ≤ 1 := by
    rw [div_le_one hv_pos]; linarith [(hx 1).2]
  have hw0 : 0 ≤ (x 2 - k 2 (q 2)) / (k 2 (q 2 + 1) - k 2 (q 2)) :=
    div_nonneg (sub_nonneg.mpr (hx 2).1) hw_pos.le
  have hw1 : (x 2 - k 2 (q 2)) / (k 2 (q 2 + 1) - k 2 (q 2)) ≤ 1 := by
    rw [div_le_one hw_pos]; linarith [(hx 2).2]
  exact jacobianDet_evalBezierVolMixed_pos_of_coeff_pos (n 0) (n 1) (n 2)
    (extractedBezierControlSpan n k N q hpq hqN Q) hpos hu0 hu1 hv0 hv1 hw0 hw1

end Papers.arxiv_2512_21656
