module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. B. Alkalaev, Semyon Mandrygin,
   "Multipoint conformal integrals in $D$ dimensions. Part II: Polygons and basis functions",
   arXiv:2507.01904 (v1), https://arxiv.org/abs/2507.01904. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01904.ConformalPolygon
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Zify

/-!
# Cross-Ratios, Bicolored Diagrams, Diagrammatic Algorithm, and Transianic Matrices

Formalizes Sections 3.2.1, 3.2.2, and 3.3 of Alkalaev and Mandrygin (`arXiv:2507.01904v2`) under
standard Lean axioms: cross-ratios, conformal invariance, bicolored diagrams and polygon/triangle
graphs, `algCrossRatios` (counts, prefix embedding, signature chords, `Nodup`, cyclic bijection,
functional independence for $n \le D$), and transianic matrix embedding.

## Main declarations

* `quadCrossRatio`, `cubicCrossRatio`, `CrossRatioDiagram`, `polygonGraph`, `triangleGraph`,
  `algCrossRatios`, `card_algCrossRatios_quad`, `card_algCrossRatios_cubic`, `sigEdge`,
  `length_algCrossRatios`, `algCrossRatios_prefix`, `algCrossRatios_cycAction_equiv`,
  `transianicVertexIndex`, `transianicEdgeIndex`, `crossRatioExponentVec_linearIndependent`,
  `functionalIndependence_algCrossRatios`, `transianicVertexMatrix`, `transianicTriangleMatrix`,
  `transianic_embed` (in `Papers.arxiv_2507_01904`).

## Source correspondence

* `Arxiv_1.tex` (`arXiv:2507.01904v2`), Sections 3.2.1–3.3,
  `\eqref{U_W}`, `\eqref{U_W_reduction}`, `\eqref{WUU}`, `\eqref{box_penta}`,
  `\eqref{U_cardinality}`, `\eqref{W_cardinality}`, `\eqref{Y_subset}`, `\eqref{funct_depend}`,
  `\eqref{U_depend}`, `\eqref{graph_polygon}`, `\eqref{vertices_cross}`, `\eqref{edges_cross}`,
  `\eqref{transianic}`, `\eqref{tr_mat}`, `\eqref{transianic_embed}`.
-/

public section

namespace Papers.arxiv_2507_01904

/-! ### 1. Quadratic and Cubic Cross-Ratios -/
section CrossRatios
/-- Quadratic conformal cross-ratio $U[i_1, i_2, i_3, i_4]$. -/
noncomputable def quadCrossRatio {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) (i₁ i₂ i₃ i₄ :
    Fin n) : ℝ := (sqDist x i₁ i₂ * sqDist x i₃ i₄) / (sqDist x i₁ i₃ * sqDist x i₂ i₄)
theorem quadCrossRatio_def {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) : quadCrossRatio x =
    fun a b c d ↦ (sqDist x a b * sqDist x c d) / (sqDist x a c * sqDist x b d) := by
  with_unfolding_all rfl
@[simp] theorem quadCrossRatio_apply {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    (i₁ i₂ i₃ i₄ : Fin n) : quadCrossRatio x i₁ i₂ i₃ i₄ = (sqDist x i₁ i₂ * sqDist x i₃ i₄) /
      (sqDist x i₁ i₃ * sqDist x i₂ i₄) := by with_unfolding_all rfl
/-- Cubic conformal cross-ratio $W[j_1, j_2, j_3, j_4, j_5]$. -/
noncomputable def cubicCrossRatio {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    (j₁ j₂ j₃ j₄ j₅ : Fin n) : ℝ := (sqDist x j₁ j₂ * sqDist x j₂ j₃ * sqDist x j₄ j₅) /
      (sqDist x j₁ j₃ * sqDist x j₂ j₄ * sqDist x j₂ j₅)
theorem cubicCrossRatio_def {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    cubicCrossRatio x = fun a b c d e ↦ (sqDist x a b * sqDist x b c * sqDist x d e) /
      (sqDist x a c * sqDist x b d * sqDist x b e) := by with_unfolding_all rfl
@[simp] theorem cubicCrossRatio_apply {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    (j₁ j₂ j₃ j₄ j₅ : Fin n) : cubicCrossRatio x j₁ j₂ j₃ j₄ j₅ = (sqDist x j₁ j₂ *
      sqDist x j₂ j₃ * sqDist x j₄ j₅) / (sqDist x j₁ j₃ * sqDist x j₂ j₄ * sqDist x j₂ j₅) := by
  with_unfolding_all rfl
/-- Symmetry $U[i_2, i_1, i_4, i_3] = U[i_1, i_2, i_3, i_4]$. -/
theorem quadCrossRatio_swap_12_34 {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    (i₁ i₂ i₃ i₄ : Fin n) : quadCrossRatio x i₂ i₁ i₄ i₃ = quadCrossRatio x i₁ i₂ i₃ i₄ := by
  simp only [quadCrossRatio_apply, sqDist_comm x i₂ i₁, sqDist_comm x i₄ i₃,
    sqDist_comm x i₂ i₄, sqDist_comm x i₁ i₃, mul_comm (sqDist x i₃ i₁)]
/-- Symmetry $U[i_3, i_4, i_1, i_2] = U[i_1, i_2, i_3, i_4]$. -/
theorem quadCrossRatio_swap_13_24 {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) (i₁ i₂ i₃ i₄ :
    Fin n) : quadCrossRatio x i₃ i₄ i₁ i₂ = quadCrossRatio x i₁ i₂ i₃ i₄ := by
  simp only [quadCrossRatio_apply, sqDist_comm x i₃ i₁, sqDist_comm x i₄ i₂, mul_comm]
/-- Symmetry $W[j_3, j_2, j_1, j_4, j_5] = W[j_1, j_2, j_3, j_4, j_5]$. -/
theorem cubicCrossRatio_swap_13 {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    (j₁ j₂ j₃ j₄ j₅ : Fin n) : cubicCrossRatio x j₃ j₂ j₁ j₄ j₅ =
      cubicCrossRatio x j₁ j₂ j₃ j₄ j₅ := by
  simp only [cubicCrossRatio_apply, sqDist_comm x j₃ j₂, sqDist_comm x j₂ j₁,
    sqDist_comm x j₃ j₁, mul_comm (sqDist x j₂ j₃) (sqDist x j₁ j₂)]
/-- Symmetry $W[j_1, j_2, j_3, j_5, j_4] = W[j_1, j_2, j_3, j_4, j_5]$. -/
theorem cubicCrossRatio_swap_45 {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) (j₁ j₂ j₃ j₄ j₅ :
    Fin n) : cubicCrossRatio x j₁ j₂ j₃ j₅ j₄ = cubicCrossRatio x j₁ j₂ j₃ j₄ j₅ := by
  rw [cubicCrossRatio_apply, cubicCrossRatio_apply, sqDist_comm x j₅ j₄]; ring
private theorem div_cancel_pos {a b c d t : ℝ} (ht : 0 < t) (h1 : a = c * t) (h2 : b = d * t) :
    a / b = c / d := by rw [h1, h2, mul_div_mul_right _ _ ht.ne']
private theorem sqDist_inv_cov {D n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin D)}
    (hx : ∀ i, x i ≠ 0) (i j : Fin n) : sqDist (fun r ↦ EuclideanSpace.inversion (x r)) i j =
      (‖x i‖ ^ 2)⁻¹ * (‖x j‖ ^ 2)⁻¹ * sqDist x i j := by
  rw [sqDist_apply, sqDist_apply, EuclideanSpace.norm_inversion_sub_inversion_sq (hx i) (hx j)]
  ring
private theorem sqDist_smul {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) {c : ℝ} (hc : 0 < c)
    (i j : Fin n) : sqDist (fun r ↦ c • x r) i j = c * c * sqDist x i j := by
  simp only [sqDist_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]; ring
private theorem quadCrossRatio_conformal_aux {D n : ℕ} {x x' : Fin n → EuclideanSpace ℝ (Fin D)}
    {Ω : Fin n → ℝ} (hΩ : ∀ i, 0 < Ω i) {i₁ i₂ i₃ i₄ : Fin n}
    (h12 : sqDist x' i₁ i₂ = Ω i₁ * Ω i₂ * sqDist x i₁ i₂)
    (h34 : sqDist x' i₃ i₄ = Ω i₃ * Ω i₄ * sqDist x i₃ i₄)
    (h13 : sqDist x' i₁ i₃ = Ω i₁ * Ω i₃ * sqDist x i₁ i₃)
    (h24 : sqDist x' i₂ i₄ = Ω i₂ * Ω i₄ * sqDist x i₂ i₄) :
    quadCrossRatio x' i₁ i₂ i₃ i₄ = quadCrossRatio x i₁ i₂ i₃ i₄ := by
  rw [quadCrossRatio_apply, quadCrossRatio_apply, h12, h34, h13, h24]
  exact div_cancel_pos (mul_pos (mul_pos (mul_pos (hΩ i₁) (hΩ i₂)) (hΩ i₃)) (hΩ i₄))
    (by ring) (by ring)
/-- General conformal invariance of `quadCrossRatio` under positive local rescalings. -/
theorem quadCrossRatio_conformal {D n : ℕ} {x x' : Fin n → EuclideanSpace ℝ (Fin D)}
    {Ω : Fin n → ℝ} (hΩ : ∀ i, 0 < Ω i) (hcov : ∀ i j, i ≠ j → sqDist x' i j = Ω i * Ω j *
      sqDist x i j) {i₁ i₂ i₃ i₄ : Fin n} (h13 : i₁ ≠ i₃) (h24 : i₂ ≠ i₄) (h12 : i₁ ≠ i₂)
    (h34 : i₃ ≠ i₄) : quadCrossRatio x' i₁ i₂ i₃ i₄ = quadCrossRatio x i₁ i₂ i₃ i₄ :=
  quadCrossRatio_conformal_aux hΩ (hcov _ _ h12) (hcov _ _ h34) (hcov _ _ h13) (hcov _ _ h24)
/-- Translation invariance of `quadCrossRatio`. -/
theorem quadCrossRatio_add {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) (v : EuclideanSpace ℝ
    (Fin D)) (i₁ i₂ i₃ i₄ : Fin n) : quadCrossRatio (fun i ↦ x i + v) i₁ i₂ i₃ i₄ =
      quadCrossRatio x i₁ i₂ i₃ i₄ := by simp [quadCrossRatio_apply, sqDist_apply]
/-- Orthogonal invariance of `quadCrossRatio`. -/
theorem quadCrossRatio_linearIsometry {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) (i₁ i₂ i₃ i₄ : Fin n) :
    quadCrossRatio (fun i ↦ U (x i)) i₁ i₂ i₃ i₄ = quadCrossRatio x i₁ i₂ i₃ i₄ := by
  simp [quadCrossRatio_apply, sqDist_apply, ← map_sub, U.norm_map]
/-- Dilation invariance of `quadCrossRatio`. -/
theorem quadCrossRatio_smul {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) {c : ℝ} (hc : 0 < c)
    (i₁ i₂ i₃ i₄ : Fin n) : quadCrossRatio (fun i ↦ c • x i) i₁ i₂ i₃ i₄ = quadCrossRatio x i₁
      i₂ i₃ i₄ := quadCrossRatio_conformal_aux (fun _ ↦ hc) (sqDist_smul x hc _ _)
  (sqDist_smul x hc _ _) (sqDist_smul x hc _ _) (sqDist_smul x hc _ _)
/-- Inversion invariance of `quadCrossRatio` for nonzero points. -/
theorem quadCrossRatio_inversion {D n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin D)}
    (hx : ∀ i, x i ≠ 0) (i₁ i₂ i₃ i₄ : Fin n) : quadCrossRatio (fun i ↦ EuclideanSpace.inversion
      (x i)) i₁ i₂ i₃ i₄ = quadCrossRatio x i₁ i₂ i₃ i₄ :=
  quadCrossRatio_conformal_aux (fun i ↦ inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hx i))))
    (sqDist_inv_cov hx _ _) (sqDist_inv_cov hx _ _) (sqDist_inv_cov hx _ _)
    (sqDist_inv_cov hx _ _)
private theorem cubicCrossRatio_conformal_aux {D n : ℕ} {x x' : Fin n → EuclideanSpace ℝ (Fin D)}
    {Ω : Fin n → ℝ} (hΩ : ∀ i, 0 < Ω i) {j₁ j₂ j₃ j₄ j₅ : Fin n}
    (h12 : sqDist x' j₁ j₂ = Ω j₁ * Ω j₂ * sqDist x j₁ j₂)
    (h23 : sqDist x' j₂ j₃ = Ω j₂ * Ω j₃ * sqDist x j₂ j₃)
    (h45 : sqDist x' j₄ j₅ = Ω j₄ * Ω j₅ * sqDist x j₄ j₅)
    (h13 : sqDist x' j₁ j₃ = Ω j₁ * Ω j₃ * sqDist x j₁ j₃)
    (h24 : sqDist x' j₂ j₄ = Ω j₂ * Ω j₄ * sqDist x j₂ j₄)
    (h25 : sqDist x' j₂ j₅ = Ω j₂ * Ω j₅ * sqDist x j₂ j₅) :
    cubicCrossRatio x' j₁ j₂ j₃ j₄ j₅ = cubicCrossRatio x j₁ j₂ j₃ j₄ j₅ := by
  rw [cubicCrossRatio_apply, cubicCrossRatio_apply, h12, h23, h45, h13, h24, h25]
  exact div_cancel_pos (mul_pos (mul_pos (mul_pos (mul_pos (hΩ j₁) (sq_pos_of_pos (hΩ j₂)))
    (hΩ j₃)) (hΩ j₄)) (hΩ j₅)) (by ring) (by ring)
/-- General conformal invariance of `cubicCrossRatio` under positive local rescalings. -/
theorem cubicCrossRatio_conformal {D n : ℕ} {x x' : Fin n → EuclideanSpace ℝ (Fin D)}
    {Ω : Fin n → ℝ} (hΩ : ∀ i, 0 < Ω i) (hcov : ∀ i j, i ≠ j → sqDist x' i j = Ω i * Ω j *
      sqDist x i j) {j₁ j₂ j₃ j₄ j₅ : Fin n} (h13 : j₁ ≠ j₃) (h24 : j₂ ≠ j₄) (h25 : j₂ ≠ j₅)
    (h12 : j₁ ≠ j₂) (h23 : j₂ ≠ j₃) (h45 : j₄ ≠ j₅) : cubicCrossRatio x' j₁ j₂ j₃ j₄ j₅ =
      cubicCrossRatio x j₁ j₂ j₃ j₄ j₅ := cubicCrossRatio_conformal_aux hΩ (hcov _ _ h12)
  (hcov _ _ h23) (hcov _ _ h45) (hcov _ _ h13) (hcov _ _ h24) (hcov _ _ h25)
/-- Translation invariance of `cubicCrossRatio`. -/
theorem cubicCrossRatio_add {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) (v : EuclideanSpace ℝ
    (Fin D)) (j₁ j₂ j₃ j₄ j₅ : Fin n) : cubicCrossRatio (fun i ↦ x i + v) j₁ j₂ j₃ j₄ j₅ =
      cubicCrossRatio x j₁ j₂ j₃ j₄ j₅ := by simp [cubicCrossRatio_apply, sqDist_apply]
/-- Orthogonal invariance of `cubicCrossRatio`. -/
theorem cubicCrossRatio_linearIsometry {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) (j₁ j₂ j₃ j₄ j₅ : Fin n) :
    cubicCrossRatio (fun i ↦ U (x i)) j₁ j₂ j₃ j₄ j₅ = cubicCrossRatio x j₁ j₂ j₃ j₄ j₅ := by
  simp [cubicCrossRatio_apply, sqDist_apply, ← map_sub, U.norm_map]
/-- Dilation invariance of `cubicCrossRatio`. -/
theorem cubicCrossRatio_smul {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) {c : ℝ}
    (hc : 0 < c) (j₁ j₂ j₃ j₄ j₅ : Fin n) : cubicCrossRatio (fun i ↦ c • x i) j₁ j₂ j₃ j₄ j₅ =
      cubicCrossRatio x j₁ j₂ j₃ j₄ j₅ := cubicCrossRatio_conformal_aux (fun _ ↦ hc)
  (sqDist_smul x hc _ _) (sqDist_smul x hc _ _) (sqDist_smul x hc _ _) (sqDist_smul x hc _ _)
  (sqDist_smul x hc _ _) (sqDist_smul x hc _ _)
/-- Inversion invariance of `cubicCrossRatio` for nonzero points. -/
theorem cubicCrossRatio_inversion {D n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin D)}
    (hx : ∀ i, x i ≠ 0) (j₁ j₂ j₃ j₄ j₅ : Fin n) : cubicCrossRatio (fun i ↦
      EuclideanSpace.inversion (x i)) j₁ j₂ j₃ j₄ j₅ = cubicCrossRatio x j₁ j₂ j₃ j₄ j₅ :=
  cubicCrossRatio_conformal_aux (fun i ↦ inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hx i))))
    (sqDist_inv_cov hx _ _) (sqDist_inv_cov hx _ _) (sqDist_inv_cov hx _ _)
    (sqDist_inv_cov hx _ _) (sqDist_inv_cov hx _ _) (sqDist_inv_cov hx _ _)
/-- Reduction $W[i_1, i_2, i_3, i_3, i_5] = U[i_1, i_2, i_3, i_5]$ when $x_{i_2} \ne x_{i_3}$. -/
theorem cubicCrossRatio_eq_quad_34 {D n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin D)}
    {i₁ i₂ i₃ i₅ : Fin n} (h23 : x i₂ ≠ x i₃) : cubicCrossRatio x i₁ i₂ i₃ i₃ i₅ =
      quadCrossRatio x i₁ i₂ i₃ i₅ := by
  rw [cubicCrossRatio_apply, quadCrossRatio_apply]
  exact div_cancel_pos (sqDist_pos_of_ne h23) (by ring) (by ring)
/-- Reduction $W[i_1, i_2, i_3, i_1, i_5] = U[i_5, i_1, i_2, i_3]$ when $x_{i_1} \ne x_{i_2}$. -/
theorem cubicCrossRatio_eq_quad_14 {D n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin D)}
    {i₁ i₂ i₃ i₅ : Fin n} (h12 : x i₁ ≠ x i₂) : cubicCrossRatio x i₁ i₂ i₃ i₁ i₅ =
      quadCrossRatio x i₅ i₁ i₂ i₃ := by
  rw [cubicCrossRatio_apply, quadCrossRatio_apply, sqDist_comm x i₂ i₁,
    sqDist_comm x i₅ i₁, sqDist_comm x i₅ i₂, sqDist_comm x i₁ i₃]
  exact div_cancel_pos (sqDist_pos_of_ne h12) (by ring) (by ring)
/-- Reduction $W[i_1, i_2, i_3, i_4, i_1] = U[i_4, i_1, i_2, i_3]$ when $x_{i_1} \ne x_{i_2}$. -/
theorem cubicCrossRatio_eq_quad_15 {D n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin D)} {i₁ i₂ i₃ i₄ :
    Fin n} (h12 : x i₁ ≠ x i₂) : cubicCrossRatio x i₁ i₂ i₃ i₄ i₁ = quadCrossRatio x i₄ i₁ i₂
      i₃ := by rw [← cubicCrossRatio_swap_45]; exact cubicCrossRatio_eq_quad_14 h12
/-- Reduction $W[i_1, i_2, i_3, i_4, i_3] = U[i_1, i_2, i_3, i_4]$ when $x_{i_2} \ne x_{i_3}$. -/
theorem cubicCrossRatio_eq_quad_35 {D n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin D)} {i₁ i₂ i₃ i₄ :
    Fin n} (h23 : x i₂ ≠ x i₃) : cubicCrossRatio x i₁ i₂ i₃ i₄ i₃ = quadCrossRatio x i₁ i₂ i₃
      i₄ := by rw [← cubicCrossRatio_swap_45]; exact cubicCrossRatio_eq_quad_34 h23
/-- First quadratic-product identity $U[j_4, j_5, j_1, j_2] U[j_2, j_3, j_4, j_1] = W$. -/
theorem quadCrossRatio_mul_quadCrossRatio_left {D n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin D)}
    {j₁ j₂ j₃ j₄ j₅ : Fin n} (h14 : x j₁ ≠ x j₄) : quadCrossRatio x j₄ j₅ j₁ j₂ *
      quadCrossRatio x j₂ j₃ j₄ j₁ = cubicCrossRatio x j₁ j₂ j₃ j₄ j₅ := by
  rw [quadCrossRatio_apply, quadCrossRatio_apply, cubicCrossRatio_apply, div_mul_div_comm,
    sqDist_comm x j₄ j₁, sqDist_comm x j₅ j₂, sqDist_comm x j₃ j₁]
  exact div_cancel_pos (sqDist_pos_of_ne h14) (by ring) (by ring)
/-- Second quadratic-product identity $U[j_3, j_5, j_1, j_2] U[j_2, j_3, j_4, j_5] = W$. -/
theorem quadCrossRatio_mul_quadCrossRatio_right {D n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin D)}
    {j₁ j₂ j₃ j₄ j₅ : Fin n} (h35 : x j₃ ≠ x j₅) : quadCrossRatio x j₃ j₅ j₁ j₂ *
      quadCrossRatio x j₂ j₃ j₄ j₅ = cubicCrossRatio x j₁ j₂ j₃ j₄ j₅ := by
  rw [quadCrossRatio_apply, quadCrossRatio_apply, cubicCrossRatio_apply, div_mul_div_comm,
    sqDist_comm x j₃ j₁, sqDist_comm x j₅ j₂]
  exact div_cancel_pos (sqDist_pos_of_ne h35) (by ring) (by ring)
end CrossRatios

/-! ### 2. Bicolored Cross-Ratio Diagrams and Polygon/Triangle Graphs -/
section Diagrams
/-- Bicolored cross-ratio diagram on $n$ vertices: quadratic $\Box_n$ or cubic $\pentagon_n$. -/
inductive CrossRatioDiagram (n : ℕ) where
  | quad (i₁ i₂ i₃ i₄ : Fin n) : CrossRatioDiagram n
  | cubic (j₁ j₂ j₃ j₄ j₅ : Fin n) : CrossRatioDiagram n deriving DecidableEq
namespace CrossRatioDiagram
/-- Predicate distinguishing quadratic diagrams from cubic diagrams. -/
def isQuad {n : ℕ} : CrossRatioDiagram n → Bool
  | .quad _ _ _ _ => true | .cubic _ _ _ _ _ => false
@[simp] theorem isQuad_quad {n : ℕ} (i₁ i₂ i₃ i₄ : Fin n) :
    (quad i₁ i₂ i₃ i₄).isQuad = true := by with_unfolding_all rfl
@[simp] theorem isQuad_cubic {n : ℕ} (j₁ j₂ j₃ j₄ j₅ : Fin n) :
    (cubic j₁ j₂ j₃ j₄ j₅).isQuad = false := by with_unfolding_all rfl
/-- Predicate distinguishing cubic diagrams from quadratic diagrams. -/
def isCubic {n : ℕ} : CrossRatioDiagram n → Bool
  | .quad _ _ _ _ => false | .cubic _ _ _ _ _ => true
@[simp] theorem isCubic_quad {n : ℕ} (i₁ i₂ i₃ i₄ : Fin n) :
    (quad i₁ i₂ i₃ i₄).isCubic = false := by with_unfolding_all rfl
@[simp] theorem isCubic_cubic {n : ℕ} (j₁ j₂ j₃ j₄ j₅ : Fin n) :
    (cubic j₁ j₂ j₃ j₄ j₅).isCubic = true := by with_unfolding_all rfl
/-- Evaluate a cross-ratio diagram on a configuration `x`. -/
noncomputable def eval {D n : ℕ} (d : CrossRatioDiagram n) (x : Fin n →
    EuclideanSpace ℝ (Fin D)) : ℝ := match d with
  | .quad a b c d => quadCrossRatio x a b c d | .cubic a b c d e => cubicCrossRatio x a b c d e
@[simp] theorem eval_quad {D n : ℕ} (i₁ i₂ i₃ i₄ : Fin n) (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    (quad i₁ i₂ i₃ i₄).eval x = quadCrossRatio x i₁ i₂ i₃ i₄ := by with_unfolding_all rfl
@[simp] theorem eval_cubic {D n : ℕ} (j₁ j₂ j₃ j₄ j₅ : Fin n) (x : Fin n →
    EuclideanSpace ℝ (Fin D)) : (cubic j₁ j₂ j₃ j₄ j₅).eval x =
      cubicCrossRatio x j₁ j₂ j₃ j₄ j₅ := by with_unfolding_all rfl
/-- Reindex the vertices of a cross-ratio diagram along `f : Fin m → Fin n`. -/
def map {m n : ℕ} (f : Fin m → Fin n) : CrossRatioDiagram m → CrossRatioDiagram n
  | .quad i₁ i₂ i₃ i₄ => .quad (f i₁) (f i₂) (f i₃) (f i₄)
  | .cubic j₁ j₂ j₃ j₄ j₅ => .cubic (f j₁) (f j₂) (f j₃) (f j₄) (f j₅)
@[simp] theorem map_quad {m n : ℕ} (f : Fin m → Fin n) (i₁ i₂ i₃ i₄ : Fin m) :
    (quad i₁ i₂ i₃ i₄).map f = quad (f i₁) (f i₂) (f i₃) (f i₄) := by with_unfolding_all rfl
@[simp] theorem map_cubic {m n : ℕ} (f : Fin m → Fin n) (j₁ j₂ j₃ j₄ j₅ : Fin m) : (cubic
    j₁ j₂ j₃ j₄ j₅).map f = cubic (f j₁) (f j₂) (f j₃) (f j₄) (f j₅) := by with_unfolding_all rfl
@[simp] theorem map_id {n : ℕ} (d : CrossRatioDiagram n) : d.map id = d := by cases d <;> simp
theorem map_comp {m n k : ℕ} (f : Fin m → Fin n) (g : Fin n → Fin k)
    (d : CrossRatioDiagram m) : d.map (g ∘ f) = (d.map f).map g := by cases d <;> simp
/-- Evaluating a reindexed diagram `d.map f` at `x` equals evaluating `d` at `x ∘ f`. -/
theorem eval_map {D m n : ℕ} (f : Fin m → Fin n) (d : CrossRatioDiagram m)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : (d.map f).eval x = d.eval (fun i ↦ x (f i)) := by
  cases d <;> simp [quadCrossRatio_apply, cubicCrossRatio_apply, sqDist_apply]
/-- Vertex set $V_{\mathrm{cross\text{-}ratio}}$ of a cross-ratio diagram. -/
def vertices {n : ℕ} : CrossRatioDiagram n → Finset (Fin n)
  | .quad i₁ i₂ i₃ i₄ => {i₁, i₂, i₃, i₄} | .cubic j₁ j₂ j₃ j₄ j₅ => {j₁, j₂, j₃, j₄, j₅}
@[simp] theorem vertices_quad {n : ℕ} (i₁ i₂ i₃ i₄ : Fin n) :
    (quad i₁ i₂ i₃ i₄).vertices = {i₁, i₂, i₃, i₄} := by with_unfolding_all rfl
@[simp] theorem vertices_cubic {n : ℕ} (j₁ j₂ j₃ j₄ j₅ : Fin n) :
    (cubic j₁ j₂ j₃ j₄ j₅).vertices = {j₁, j₂, j₃, j₄, j₅} := by with_unfolding_all rfl
@[simp] theorem vertices_map {m n : ℕ} (f : Fin m → Fin n) (d : CrossRatioDiagram m) :
    (d.map f).vertices = d.vertices.image f := by cases d <;> simp [Finset.image_insert]
/-- Numerator (green) edge set $E_{\mathrm{cross\text{-}ratio}}^{(\mathrm{green})}$. -/
def greenEdges {n : ℕ} : CrossRatioDiagram n → Finset (Sym2 (Fin n))
  | .quad a b c d => {s(a, b), s(c, d)} | .cubic a b c d e => {s(a, b), s(b, c), s(d, e)}
@[simp] theorem greenEdges_quad {n : ℕ} (i₁ i₂ i₃ i₄ : Fin n) :
    (quad i₁ i₂ i₃ i₄).greenEdges = {s(i₁, i₂), s(i₃, i₄)} := by with_unfolding_all rfl
@[simp] theorem greenEdges_cubic {n : ℕ} (j₁ j₂ j₃ j₄ j₅ : Fin n) : (cubic j₁ j₂ j₃ j₄
    j₅).greenEdges = {s(j₁, j₂), s(j₂, j₃), s(j₄, j₅)} := by with_unfolding_all rfl
@[simp] theorem greenEdges_map {m n : ℕ} (f : Fin m → Fin n) (d : CrossRatioDiagram m) : (d.map
    f).greenEdges = d.greenEdges.image (Sym2.map f) := by cases d <;> simp [Finset.image_insert]
/-- Denominator (orange) edge set $E_{\mathrm{cross\text{-}ratio}}^{(\mathrm{orange})}$. -/
def orangeEdges {n : ℕ} : CrossRatioDiagram n → Finset (Sym2 (Fin n))
  | .quad a b c d => {s(a, c), s(b, d)} | .cubic a b c d e => {s(a, c), s(b, d), s(b, e)}
@[simp] theorem orangeEdges_quad {n : ℕ} (i₁ i₂ i₃ i₄ : Fin n) :
    (quad i₁ i₂ i₃ i₄).orangeEdges = {s(i₁, i₃), s(i₂, i₄)} := by with_unfolding_all rfl
@[simp] theorem orangeEdges_cubic {n : ℕ} (j₁ j₂ j₃ j₄ j₅ : Fin n) : (cubic j₁ j₂ j₃ j₄
    j₅).orangeEdges = {s(j₁, j₃), s(j₂, j₄), s(j₂, j₅)} := by with_unfolding_all rfl
@[simp] theorem orangeEdges_map {m n : ℕ} (f : Fin m → Fin n) (d : CrossRatioDiagram m) : (d.map
    f).orangeEdges = d.orangeEdges.image (Sym2.map f) := by cases d <;> simp [Finset.image_insert]
/-- Green numerator simple graph of a cross-ratio diagram. -/
def greenGraph {n : ℕ} (d : CrossRatioDiagram n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (d.greenEdges : Set (Sym2 (Fin n)))
theorem greenGraph_def {n : ℕ} (d : CrossRatioDiagram n) : d.greenGraph =
    SimpleGraph.fromEdgeSet (d.greenEdges : Set (Sym2 (Fin n))) := by with_unfolding_all rfl
@[simp] theorem greenGraph_adj {n : ℕ} (d : CrossRatioDiagram n) (u v : Fin n) :
    d.greenGraph.Adj u v ↔ s(u, v) ∈ d.greenEdges ∧ u ≠ v := by
  rw [greenGraph_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
/-- Orange denominator simple graph of a cross-ratio diagram. -/
def orangeGraph {n : ℕ} (d : CrossRatioDiagram n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (d.orangeEdges : Set (Sym2 (Fin n)))
theorem orangeGraph_def {n : ℕ} (d : CrossRatioDiagram n) : d.orangeGraph =
    SimpleGraph.fromEdgeSet (d.orangeEdges : Set (Sym2 (Fin n))) := by with_unfolding_all rfl
@[simp] theorem orangeGraph_adj {n : ℕ} (d : CrossRatioDiagram n) (u v : Fin n) :
    d.orangeGraph.Adj u v ↔ s(u, v) ∈ d.orangeEdges ∧ u ≠ v := by
  rw [orangeGraph_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
/-- Colored edge pair `(greenEdges, orangeEdges)` identifying a diagram up to stabilizer. -/
def edgeSig {n : ℕ} (d : CrossRatioDiagram n) : Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n)) :=
  (d.greenEdges, d.orangeEdges)
theorem edgeSig_def {n : ℕ} (d : CrossRatioDiagram n) :
    d.edgeSig = (d.greenEdges, d.orangeEdges) := by with_unfolding_all rfl
@[simp] theorem edgeSig_apply {n : ℕ} (d : CrossRatioDiagram n) :
    d.edgeSig = (d.greenEdges, d.orangeEdges) := by with_unfolding_all rfl
theorem edgeSig_map {m n : ℕ} (f : Fin m → Fin n) (d : CrossRatioDiagram m) : (d.map
    f).edgeSig = (d.greenEdges.image (Sym2.map f), d.orangeEdges.image (Sym2.map f)) := by simp
/-- Every vertex of a cross-ratio diagram belongs to at least one green edge. -/
theorem vertices_eq_biUnion_greenEdges {n : ℕ} (d : CrossRatioDiagram n) : d.vertices =
    d.greenEdges.biUnion Sym2.toFinset := by
  cases d <;> ext x <;> simp [Sym2.mem_toFinset] <;> tauto
/-- Validity predicate for a cross-ratio diagram: all marked vertices are pairwise distinct. -/
def IsValid {n : ℕ} : CrossRatioDiagram n → Prop
  | .quad a b c d => [a, b, c, d].Nodup | .cubic a b c d e => [a, b, c, d, e].Nodup
@[simp] theorem isValid_quad_iff {n : ℕ} (i₁ i₂ i₃ i₄ : Fin n) : (quad i₁ i₂ i₃ i₄).IsValid ↔
    i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄ := by
  change [i₁, i₂, i₃, i₄].Nodup ↔ _; simp [List.nodup_cons]; tauto
@[simp] theorem isValid_cubic_iff {n : ℕ} (j₁ j₂ j₃ j₄ j₅ : Fin n) :
    (cubic j₁ j₂ j₃ j₄ j₅).IsValid ↔ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₁ ≠ j₄ ∧ j₁ ≠ j₅ ∧ j₂ ≠ j₃ ∧
      j₂ ≠ j₄ ∧ j₂ ≠ j₅ ∧ j₃ ≠ j₄ ∧ j₃ ≠ j₅ ∧ j₄ ≠ j₅ := by
  change [j₁, j₂, j₃, j₄, j₅].Nodup ↔ _; simp [List.nodup_cons]; tauto
/-- Reindexing along an injective map preserves `IsValid`. -/
theorem IsValid.map {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f)
    {d : CrossRatioDiagram m} (hd : d.IsValid) : (d.map f).IsValid := by
  cases d <;> simp_all [hf.ne_iff]
/-- For a valid diagram, green and orange edge sets are disjoint. -/
theorem disjoint_greenEdges_orangeEdges_of_isValid {n : ℕ} {d : CrossRatioDiagram n}
    (hd : d.IsValid) : Disjoint d.greenEdges d.orangeEdges := by
  rw [Finset.disjoint_left]; intro e he₁ he₂; cases d <;> simp only [isValid_quad_iff,
    isValid_cubic_iff, greenEdges_quad, orangeEdges_quad, greenEdges_cubic, orangeEdges_cubic,
    Finset.mem_insert, Finset.mem_singleton] at hd he₁ he₂ <;>
    [rcases he₁ with rfl | rfl <;> rcases he₂ with h | h;
     rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with h | h | h] <;>
    (rw [Sym2.eq_iff] at h; rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all)
/-- Every green edge of a valid diagram is loopless. -/
theorem not_isDiag_of_mem_greenEdges_of_isValid {n : ℕ} {d : CrossRatioDiagram n}
    (hd : d.IsValid) {e : Sym2 (Fin n)} (he : e ∈ d.greenEdges) : ¬ e.IsDiag := by
  cases d <;> simp only [isValid_quad_iff, isValid_cubic_iff, greenEdges_quad, greenEdges_cubic,
    Finset.mem_insert, Finset.mem_singleton] at hd he <;>
    [rcases he with rfl | rfl; rcases he with rfl | rfl | rfl] <;> simp_all
/-- Every orange edge of a valid diagram is loopless. -/
theorem not_isDiag_of_mem_orangeEdges_of_isValid {n : ℕ} {d : CrossRatioDiagram n}
    (hd : d.IsValid) {e : Sym2 (Fin n)} (he : e ∈ d.orangeEdges) : ¬ e.IsDiag := by
  cases d <;> simp only [isValid_quad_iff, isValid_cubic_iff, orangeEdges_quad, orangeEdges_cubic,
    Finset.mem_insert, Finset.mem_singleton] at hd he <;>
    [rcases he with rfl | rfl; rcases he with rfl | rfl | rfl] <;> simp_all
/-- For a valid diagram, `d.greenGraph.edgeSet = d.greenEdges`. -/
theorem edgeSet_greenGraph_of_isValid {n : ℕ} {d : CrossRatioDiagram n} (hd : d.IsValid) :
    d.greenGraph.edgeSet = (d.greenEdges : Set (Sym2 (Fin n))) := by
  rw [greenGraph_def, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  exact fun _ he ↦ not_isDiag_of_mem_greenEdges_of_isValid hd he
/-- For a valid diagram, `d.orangeGraph.edgeSet = d.orangeEdges`. -/
theorem edgeSet_orangeGraph_of_isValid {n : ℕ} {d : CrossRatioDiagram n} (hd : d.IsValid) :
    d.orangeGraph.edgeSet = (d.orangeEdges : Set (Sym2 (Fin n))) := by
  rw [orangeGraph_def, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  exact fun _ he ↦ not_isDiag_of_mem_orangeEdges_of_isValid hd he
private theorem sym2_pair_ne {α : Type*} {a b c d : α} (hac : a ≠ c) (had : a ≠ d) :
    s(a, b) ≠ s(c, d) := fun h ↦ by
  rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hac h1; exact had h1]
private theorem quad_distinct_edges {n : ℕ} {i₁ i₂ i₃ i₄ : Fin n}
    (hd : (quad i₁ i₂ i₃ i₄).IsValid) : s(i₁, i₂) ≠ s(i₃, i₄) ∧ s(i₁, i₃) ≠ s(i₂, i₄) := by
  obtain ⟨h12, h13, h14, _⟩ := (isValid_quad_iff _ _ _ _).mp hd
  exact ⟨sym2_pair_ne h13 h14, sym2_pair_ne h12 h14⟩
private theorem cubic_distinct_edges {n : ℕ} {j₁ j₂ j₃ j₄ j₅ : Fin n}
    (hd : (cubic j₁ j₂ j₃ j₄ j₅).IsValid) :
    s(j₁, j₂) ∉ ({s(j₂, j₃), s(j₄, j₅)} : Finset (Sym2 (Fin n))) ∧ s(j₂, j₃) ≠ s(j₄, j₅) ∧
      s(j₁, j₃) ∉ ({s(j₂, j₄), s(j₂, j₅)} : Finset (Sym2 (Fin n))) ∧ s(j₂, j₄) ≠ s(j₂, j₅) := by
  obtain ⟨h12, h13, h14, h15, _, h24, h25, _, _, h45⟩ := (isValid_cubic_iff _ _ _ _ _).mp hd
  refine ⟨by simp [sym2_pair_ne h12 h13, sym2_pair_ne h14 h15], sym2_pair_ne h24 h25,
    by simp [sym2_pair_ne h12 h14, sym2_pair_ne h12 h15],
    fun h ↦ by rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> simp_all⟩
private theorem card_edges_of_isValid {n : ℕ} {d : CrossRatioDiagram n} (hd : d.IsValid) :
    d.greenEdges.card = d.orangeEdges.card ∧ 1 ≤ d.greenEdges.card := by
  cases d
  · obtain ⟨hg, ho⟩ := quad_distinct_edges hd; simp [Finset.card_pair hg, Finset.card_pair ho]
  · obtain ⟨hg1, hg2, ho1, ho2⟩ := cubic_distinct_edges hd
    simp [Finset.card_insert_of_notMem hg1, Finset.card_pair hg2,
      Finset.card_insert_of_notMem ho1, Finset.card_pair ho2]
private noncomputable def sqDistSym2 {D n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    Sym2 (Fin n) → ℝ := Sym2.lift ⟨sqDist x, fun a b ↦ sqDist_comm x a b⟩
private theorem eval_eq_prod_of_isValid {D n : ℕ} {d : CrossRatioDiagram n} (hd : d.IsValid)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : d.eval x =
      (∏ e ∈ d.greenEdges, sqDistSym2 x e) / (∏ e ∈ d.orangeEdges, sqDistSym2 x e) := by
  cases d
  · obtain ⟨hg, ho⟩ := quad_distinct_edges hd
    simp [quadCrossRatio_apply, Finset.prod_pair hg, Finset.prod_pair ho, sqDistSym2]
  · obtain ⟨hg1, hg2, ho1, ho2⟩ := cubic_distinct_edges hd
    simp only [eval_cubic, cubicCrossRatio_apply, greenEdges_cubic, orangeEdges_cubic,
      Finset.prod_insert hg1, Finset.prod_pair hg2, Finset.prod_insert ho1,
      Finset.prod_pair ho2, sqDistSym2]; simp; ring
/-- Two valid diagrams with identical green and orange edge sets evaluate identically. -/
theorem eval_eq_of_edges_eq {D n : ℕ} {d₁ d₂ : CrossRatioDiagram n} (h₁ : d₁.IsValid)
    (h₂ : d₂.IsValid) (hg : d₁.greenEdges = d₂.greenEdges) (ho : d₁.orangeEdges = d₂.orangeEdges)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : d₁.eval x = d₂.eval x := by
  rw [eval_eq_prod_of_isValid h₁, eval_eq_prod_of_isValid h₂, hg, ho]
/-- Two valid diagrams with identical `edgeSig` evaluate identically on every `x`. -/
theorem eval_eq_of_edgeSig_eq {D n : ℕ} {d₁ d₂ : CrossRatioDiagram n} (h₁ : d₁.IsValid)
    (h₂ : d₂.IsValid) (hsig : d₁.edgeSig = d₂.edgeSig) (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    d₁.eval x = d₂.eval x :=
  eval_eq_of_edges_eq h₁ h₂ (congrArg Prod.fst hsig) (congrArg Prod.snd hsig) x
end CrossRatioDiagram
/-- Polygon boundary cycle graph $G_{\mathrm{polygon}}$ on `Fin n`. -/
def polygonGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((y : ℕ) = ((x : ℕ) + 1) % n ∨ (x : ℕ) = ((y : ℕ) + 1) % n)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩; loopless := ⟨fun _ h ↦ h.1 rfl⟩
theorem polygonGraph_adj_def (n : ℕ) (x y : Fin n) : (polygonGraph n).Adj x y ↔
    x ≠ y ∧ ((y : ℕ) = ((x : ℕ) + 1) % n ∨ (x : ℕ) = ((y : ℕ) + 1) % n) := Iff.rfl
@[simp] theorem polygonGraph_adj {n : ℕ} [NeZero n] (x y : Fin n) :
    (polygonGraph n).Adj x y ↔ x ≠ y ∧ (y = x + 1 ∨ x = y + 1) := by
  rw [polygonGraph_adj_def]; simp only [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
/-- Edge set of `polygonGraph n` as cyclic boundary chords `s(i, i + 1)` when `2 ≤ n`. -/
theorem edgeSet_polygonGraph {n : ℕ} (hn : 2 ≤ n) :
    (polygonGraph n).edgeSet = Set.range (fun i : Fin n ↦ s(i, i + ⟨1, by omega⟩)) := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (⟨1, by omega⟩ : Fin n) = (1 : Fin n) := Fin.ext (Nat.mod_eq_of_lt hn).symm
  simp_rw [h1]; ext e; induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeSet, polygonGraph_adj, Set.mem_range]; constructor
  · rintro ⟨_, rfl | rfl⟩ <;> [exact ⟨u, rfl⟩; exact ⟨v, Sym2.eq_swap⟩]
  · rintro ⟨i, hi⟩; have hne : i ≠ i + 1 := fun h ↦ by
      have hv := congrArg Fin.val (add_left_cancel (a := i) ((add_zero i).trans h))
      rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hn] at hv; exact Nat.zero_ne_one hv
    rw [Sym2.eq_iff] at hi; rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hne, hne.symm]
/-- Basis-triangle complete $K_3$ subgraph $G_{\mathrm{triangle}}$ on `t.toFinset`. -/
def triangleGraph {n : ℕ} (t : OrderedTriple n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ u ∈ t.toFinset ∧ v ∈ t.toFinset
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩; loopless := ⟨fun _ h ↦ h.1 rfl⟩
@[simp] theorem triangleGraph_adj {n : ℕ} (t : OrderedTriple n) (u v : Fin n) :
    (triangleGraph t).Adj u v ↔ u ≠ v ∧ u ∈ t.toFinset ∧ v ∈ t.toFinset := Iff.rfl
/-- Edge set of `triangleGraph t` equals `{s(t.i, t.j), s(t.j, t.k), s(t.i, t.k)}`. -/
theorem edgeSet_triangleGraph {n : ℕ} (t : OrderedTriple n) :
    (triangleGraph t).edgeSet = {s(t.i, t.j), s(t.j, t.k), s(t.i, t.k)} := by
  ext e; induction e using Sym2.ind with | _ u v =>
  simp only [SimpleGraph.mem_edgeSet, triangleGraph_adj, OrderedTriple.mem_toFinset,
    Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]; constructor
  · rintro ⟨huv, rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> simp_all
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
      simp [t.hij.ne, t.hij.ne.symm, t.hjk.ne, t.hjk.ne.symm, t.hik.ne, t.hik.ne.symm]
end Diagrams

/-! ### 3. Diagrammatic Cross-Ratio Algorithm, Cardinalities, and Prefix Embedding -/
section Algorithm
/-- Triangle vertex opposite open chamber `s : Fin 3`. -/
def vertexOfChamber {n : ℕ} (t : OrderedTriple n) (s : Fin 3) : Fin n :=
  if s = 0 then t.i else if s = 1 then t.j else t.k
theorem vertexOfChamber_def {n : ℕ} (t : OrderedTriple n) : vertexOfChamber t =
    fun s ↦ if s = 0 then t.i else if s = 1 then t.j else t.k := by with_unfolding_all rfl
@[simp] theorem vertexOfChamber_zero {n : ℕ} (t : OrderedTriple n) :
    vertexOfChamber t 0 = t.i := by rw [vertexOfChamber_def]; simp
@[simp] theorem vertexOfChamber_one {n : ℕ} (t : OrderedTriple n) :
    vertexOfChamber t 1 = t.j := by rw [vertexOfChamber_def]; simp
@[simp] theorem vertexOfChamber_two {n : ℕ} (t : OrderedTriple n) :
    vertexOfChamber t 2 = t.k := by rw [vertexOfChamber_def]; simp
/-- Membership of `vertexOfChamber t s` in `t.toFinset`. -/
theorem vertexOfChamber_mem_toFinset {n : ℕ} (t : OrderedTriple n) (s : Fin 3) :
    vertexOfChamber t s ∈ t.toFinset := by fin_cases s <;> simp
/-- Injectivity of `vertexOfChamber t`. -/
theorem vertexOfChamber_injective {n : ℕ} (t : OrderedTriple n) :
    Function.Injective (vertexOfChamber t) := fun a b hab ↦ by
  fin_cases a <;> fin_cases b <;> simp_all [t.hij.ne, t.hik.ne, t.hjk.ne,
    t.hij.ne.symm, t.hik.ne.symm, t.hjk.ne.symm]
/-- Relation between `openChamberAt` and `openChamber`. -/
theorem openChamberAt_vertexOfChamber {n : ℕ} (t : OrderedTriple n) (s : Fin 3) :
    openChamberAt t (vertexOfChamber t s) = openChamber t s := by fin_cases s <;> simp
/-- Open chamber index `Fin 3` containing a non-triangle vertex `p`. -/
def chamberOf {n : ℕ} (t : OrderedTriple n) (p : Fin n) : Fin 3 :=
  if p ∈ openChamber t 0 then 0 else if p ∈ openChamber t 1 then 1 else 2
theorem chamberOf_def {n : ℕ} (t : OrderedTriple n) (p : Fin n) : chamberOf t p = if p ∈
    openChamber t 0 then 0 else if p ∈ openChamber t 1 then 1 else 2 := by with_unfolding_all rfl
/-- Characterization of `p ∈ openChamber t s` via `chamberOf t p = s` for `p ∉ t.toFinset`. -/
theorem mem_openChamber_iff_chamberOf_eq {n : ℕ} {t : OrderedTriple n} {p : Fin n}
    (hp : p ∉ t.toFinset) (s : Fin 3) : p ∈ openChamber t s ↔ chamberOf t p = s := by
  have hun := openChamber_union_toFinset_eq_univ t ▸ Finset.mem_univ p
  have hd : ∀ a b : Fin 3, a ≠ b → p ∈ openChamber t a → p ∉ openChamber t b :=
    fun _ _ hab h1 h2 ↦ Finset.disjoint_left.mp (openChamber_pairwiseDisjoint t hab) h1 h2
  simp only [Finset.mem_union] at hun; rw [chamberOf_def]
  rcases hun with ((h | h) | h) | ht <;> [simp only [h, ↓reduceIte];
    simp only [hd 1 0 (by decide) h, h, ↓reduceIte];
    simp only [hd 2 0 (by decide) h, hd 2 1 (by decide) h, ↓reduceIte]; exact absurd ht hp] <;>
    fin_cases s <;>
      first | exact iff_of_true h rfl | exact iff_of_false (hd _ _ (by decide) h) (by decide)
theorem mem_openChamber_chamberOf {n : ℕ} {t : OrderedTriple n} {p : Fin n}
    (hp : p ∉ t.toFinset) : p ∈ openChamber t (chamberOf t p) :=
  (mem_openChamber_iff_chamberOf_eq hp _).mpr rfl
private theorem chamberOf_eq_of_mem_openChamber {n : ℕ} {t : OrderedTriple n} {s : Fin 3}
    {p : Fin n} (hp : p ∈ openChamber t s) : chamberOf t p = s :=
  (mem_openChamber_iff_chamberOf_eq
    (Finset.disjoint_left.mp (disjoint_openChamber_toFinset t s) hp) s).mp hp
/-- Cyclic vertex orientation `(u, v, w)` for open chamber `s : Fin 3`. -/
def chamberTriple {n : ℕ} (t : OrderedTriple n) (s : Fin 3) : Fin n × Fin n × Fin n :=
  if s = 0 then (t.k, t.i, t.j) else if s = 1 then (t.i, t.j, t.k) else (t.j, t.k, t.i)
theorem chamberTriple_def {n : ℕ} (t : OrderedTriple n) (s : Fin 3) : chamberTriple t s =
    if s = 0 then (t.k, t.i, t.j) else if s = 1 then (t.i, t.j, t.k) else (t.j, t.k, t.i) := by
  with_unfolding_all rfl
@[simp] theorem chamberTriple_zero {n : ℕ} (t : OrderedTriple n) :
    chamberTriple t 0 = (t.k, t.i, t.j) := by rw [chamberTriple_def]; simp
@[simp] theorem chamberTriple_one {n : ℕ} (t : OrderedTriple n) :
    chamberTriple t 1 = (t.i, t.j, t.k) := by rw [chamberTriple_def]; simp
@[simp] theorem chamberTriple_two {n : ℕ} (t : OrderedTriple n) :
    chamberTriple t 2 = (t.j, t.k, t.i) := by rw [chamberTriple_def]; simp
private theorem chamberTriple_spec {n : ℕ} (t : OrderedTriple n) (s : Fin 3) :
    let u := (chamberTriple t s).1; let v := (chamberTriple t s).2.1
    let w := (chamberTriple t s).2.2; v = vertexOfChamber t s ∧ u ∈ t.toFinset ∧
      v ∈ t.toFinset ∧ w ∈ t.toFinset ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  fin_cases s <;> simp [t.hij.ne, t.hik.ne, t.hjk.ne, t.hij.ne.symm, t.hik.ne.symm, t.hjk.ne.symm]
/-- Cross-ratio diagrams generated at vertex `m : Fin n` in the diagrammatic algorithm for `t`. -/
def algCrossRatiosFor (n : ℕ) (t : OrderedTriple n) (m : Fin n) : List (CrossRatioDiagram n) :=
  if m ∈ t.toFinset then [] else let uvw := chamberTriple t (chamberOf t m)
    [.quad uvw.1 uvw.2.1 uvw.2.2 m, .quad uvw.2.2 uvw.2.1 uvw.1 m] ++
      ((Finset.univ.filter (fun p : Fin n ↦ p ∉ t.toFinset ∧ p < m)).sort (· ≤ ·)).map
        (fun p ↦ if chamberOf t p = chamberOf t m then .cubic uvw.1 uvw.2.1 uvw.2.2 p m
          else .quad (vertexOfChamber t (chamberOf t p)) uvw.2.1 p m)
theorem algCrossRatiosFor_def (n : ℕ) (t : OrderedTriple n) (m : Fin n) :
    algCrossRatiosFor n t m = if m ∈ t.toFinset then [] else
      let uvw := chamberTriple t (chamberOf t m)
      [.quad uvw.1 uvw.2.1 uvw.2.2 m, .quad uvw.2.2 uvw.2.1 uvw.1 m] ++
        ((Finset.univ.filter (fun p : Fin n ↦ p ∉ t.toFinset ∧ p < m)).sort (· ≤ ·)).map
          (fun p ↦ if chamberOf t p = chamberOf t m then .cubic uvw.1 uvw.2.1 uvw.2.2 p m
            else .quad (vertexOfChamber t (chamberOf t p)) uvw.2.1 p m) := by
  with_unfolding_all rfl
@[simp] theorem algCrossRatiosFor_of_mem {n : ℕ} {t : OrderedTriple n} {m : Fin n} (hm : m ∈
    t.toFinset) : algCrossRatiosFor n t m = [] := by rw [algCrossRatiosFor_def]; simp [hm]
/-- Full ordered list of cross-ratio diagrams $\bm{\Upsilon}_n^{\langle ijk \rangle}$. -/
def algCrossRatios (n : ℕ) (t : OrderedTriple n) : List (CrossRatioDiagram n) :=
  (List.finRange n).flatMap (algCrossRatiosFor n t)
theorem algCrossRatios_def (n : ℕ) (t : OrderedTriple n) : algCrossRatios n t =
    (List.finRange n).flatMap (algCrossRatiosFor n t) := by with_unfolding_all rfl
private theorem mem_algCrossRatiosFor_iff {n : ℕ} {t : OrderedTriple n} {m : Fin n}
    {d : CrossRatioDiagram n} : d ∈ algCrossRatiosFor n t m ↔ m ∉ t.toFinset ∧
      let uvw := chamberTriple t (chamberOf t m)
      (d = .quad uvw.1 uvw.2.1 uvw.2.2 m ∨ d = .quad uvw.2.2 uvw.2.1 uvw.1 m ∨
        ∃ p < m, p ∉ t.toFinset ∧
          ((chamberOf t p = chamberOf t m ∧ d = .cubic uvw.1 uvw.2.1 uvw.2.2 p m) ∨
            (chamberOf t p ≠ chamberOf t m ∧
              d = .quad (vertexOfChamber t (chamberOf t p)) uvw.2.1 p m))) := by
  rw [algCrossRatiosFor_def]; split_ifs with hm
  · simp [hm]
  · simp only [hm, not_false_eq_true, true_and, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ((rfl | rfl) | ⟨p, ⟨hpn, hpm⟩, rfl⟩) <;> [exact Or.inl rfl;
        exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr ⟨p, hpm, hpn, by split_ifs <;> simp [*]⟩)]
    · rintro (rfl | rfl | ⟨p, hpm, hpn, ⟨hc, rfl⟩ | ⟨hc, rfl⟩⟩) <;>
        first | exact Or.inl (Or.inl rfl) | exact Or.inl (Or.inr rfl) |
          exact Or.inr ⟨p, ⟨hpn, hpm⟩, by simp [hc]⟩
private theorem mem_algCrossRatios_iff {n : ℕ} {t : OrderedTriple n} {d : CrossRatioDiagram n} :
    d ∈ algCrossRatios n t ↔ ∃ m : Fin n, m ∉ t.toFinset ∧ d ∈ algCrossRatiosFor n t m := by
  rw [algCrossRatios_def, List.mem_flatMap]
  exact ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, (mem_algCrossRatiosFor_iff.mp hm).1, hm⟩,
    fun ⟨m, _, hm⟩ ↦ ⟨m, List.mem_finRange m, hm⟩⟩
/-- Every diagram produced by `algCrossRatios n t` has pairwise distinct marked vertices. -/
theorem isValid_of_mem_algCrossRatios {n : ℕ} {t : OrderedTriple n} {d : CrossRatioDiagram n}
    (hd : d ∈ algCrossRatios n t) : d.IsValid := by
  rcases mem_algCrossRatios_iff.mp hd with ⟨m, hm, hm_mem⟩
  obtain ⟨hv, hu_in, hv_in, hw_in, huv, huw, hvw⟩ := chamberTriple_spec t (chamberOf t m)
  have hne : ∀ {x y : Fin n}, x ∈ t.toFinset → y ∉ t.toFinset → x ≠ y := fun hx hy h ↦ hy (h ▸ hx)
  rcases (mem_algCrossRatiosFor_iff.mp hm_mem).2 with
    rfl | rfl | ⟨p, hpm, hpn, ⟨_, rfl⟩ | ⟨hc, rfl⟩⟩
  · simp [huv, huw, hvw, hne hu_in hm, hne hv_in hm, hne hw_in hm]
  · simp [hvw.symm, huw.symm, huv.symm, hne hw_in hm, hne hv_in hm, hne hu_in hm]
  · simp [huv, huw, hvw, hpm.ne, hne hu_in hpn, hne hu_in hm, hne hv_in hpn, hne hv_in hm,
      hne hw_in hpn, hne hw_in hm]
  · have hvp := vertexOfChamber_mem_toFinset t (chamberOf t p)
    have hne2 : vertexOfChamber t (chamberOf t p) ≠ (chamberTriple t (chamberOf t m)).2.1 :=
      fun heq ↦ hc (vertexOfChamber_injective t (hv ▸ heq))
    simp [hne2, hpm.ne, hne hvp hpn, hne hvp hm, hne hv_in hpn, hne hv_in hm]
private theorem two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  obtain ⟨q, hq⟩ := (Nat.even_mul_pred_self k).two_dvd
  rw [Nat.choose_two_right, hq, Nat.mul_div_right _ (by decide : 0 < 2)]
private theorem card_ordered_pairs_same_chamber {n : ℕ} (s : Finset (Fin n)) :
    ((s ×ˢ s).filter (fun pm : Fin n × Fin n ↦ pm.1 < pm.2)).card = s.card.choose 2 := by
  let ltS := (s ×ˢ s).filter (fun pm : Fin n × Fin n ↦ pm.1 < pm.2)
  let gtS := (s ×ˢ s).filter (fun pm : Fin n × Fin n ↦ pm.2 < pm.1)
  have hswap : ltS.card = gtS.card := Finset.card_bij (fun pm _ ↦ pm.swap)
    (fun ⟨_, _⟩ h ↦ by simpa [ltS, gtS, and_comm] using h) (fun _ _ _ _ ↦ Prod.swap_inj.mp)
    (fun ⟨a, b⟩ h ↦ ⟨(b, a), by simpa [ltS, gtS, and_comm] using h, rfl⟩)
  have h2 : (ltS ∪ gtS).card = s.offDiag.card := congrArg Finset.card (by
    ext ⟨a, b⟩; simp only [ltS, gtS, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_offDiag]
    exact ⟨by rintro (⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩) <;> exact ⟨ha, hb, by omega⟩,
      fun ⟨ha, hb, hne⟩ ↦ by rcases lt_or_gt_of_ne hne with h | h <;> simp [ha, hb, h]⟩)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2), ← hswap, ← two_mul,
    Finset.offDiag_card] at h2
  have hch := two_mul_choose_two s.card; rw [Nat.mul_sub_left_distrib, mul_one] at hch; omega
private theorem algCrossRatiosFor_countP_eq {n : ℕ} (t : OrderedTriple n) (m : Fin n)
    (hm : m ∉ t.toFinset) (b : CrossRatioDiagram n → Bool) (b₀ : Bool)
    (hbq : ∀ a₁ a₂ a₃ a₄, b (.quad a₁ a₂ a₃ a₄) = b₀) (P : Fin n → Prop) [DecidablePred P]
    (hbm : ∀ p, b (if chamberOf t p = chamberOf t m then
        CrossRatioDiagram.cubic (chamberTriple t (chamberOf t m)).1
          (chamberTriple t (chamberOf t m)).2.1 (chamberTriple t (chamberOf t m)).2.2 p m
      else CrossRatioDiagram.quad (vertexOfChamber t (chamberOf t p))
        (chamberTriple t (chamberOf t m)).2.1 p m) = decide (P p)) :
    (algCrossRatiosFor n t m).countP b = (if b₀ then 2 else 0) +
      ((Finset.univ.filter (fun p : Fin n ↦ p ∉ t.toFinset ∧ p < m)).filter P).card := by
  have hsort (s : Finset (Fin n)) : ((s.sort (· ≤ ·)).countP (fun p ↦ decide (P p))) =
      (s.filter P).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((s.sort_nodup _).filter _)]
    congr 1; ext; simp
  rw [algCrossRatiosFor_def]; simp only [hm, ↓reduceIte, List.countP_append, List.countP_cons,
    List.countP_nil, hbq, List.countP_map, show b ∘ _ = (fun p ↦ decide (P p)) from funext hbm,
    hsort]; cases b₀ <;> simp
private theorem countP_algCrossRatios_eq (n : ℕ) (t : OrderedTriple n)
    (b : CrossRatioDiagram n → Bool) (c0 : ℕ) (P : Fin n → Fin n → Prop) [DecidableRel P]
    (hb : ∀ m ∉ t.toFinset, (algCrossRatiosFor n t m).countP b = c0 +
      ((Finset.univ.filter (fun p : Fin n ↦ p ∉ t.toFinset ∧ p < m)).filter
        (fun p ↦ P p m)).card) : let S := Finset.univ.filter (fun p : Fin n ↦ p ∉ t.toFinset)
    (algCrossRatios n t).countP b = c0 * S.card +
      ((S ×ˢ S).filter (fun pm : Fin n × Fin n ↦ pm.1 < pm.2 ∧ P pm.1 pm.2)).card := by
  intro S; rw [algCrossRatios_def, List.countP_flatMap, ← List.sum_toFinset
    (List.countP b ∘ algCrossRatiosFor n t) (List.nodup_finRange n), List.toFinset_finRange]
  have hfor (m : Fin n) : (List.countP b ∘ algCrossRatiosFor n t) m =
      if m ∈ S then c0 + (S.filter (fun p ↦ p < m ∧ P p m)).card else 0 := by
    by_cases hm : m ∈ t.toFinset
    · simp [algCrossRatiosFor_of_mem hm, show m ∉ S from fun h ↦ (Finset.mem_filter.mp h).2 hm]
    · have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
      simp only [Function.comp_apply, hmS, ↓reduceIte, hb m hm]; congr 2; ext; simp [S, and_assoc]
  rw [Finset.sum_congr rfl fun m _ ↦ hfor m]; simp_rw [Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm S.card c0]
  congr 1; rw [Finset.card_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.card_filter _ _
/-- Number of cubic cross-ratios generated by the algorithm. -/
theorem card_algCrossRatios_cubic (n : ℕ) (t : OrderedTriple n) :
    (algCrossRatios n t).countP (fun d ↦ d.isCubic) =
      (chamberCard t 0).choose 2 + (chamberCard t 1).choose 2 + (chamberCard t 2).choose 2 := by
  let S := Finset.univ.filter (fun p : Fin n ↦ p ∉ t.toFinset)
  rw [countP_algCrossRatios_eq n t (fun d ↦ d.isCubic) 0
    (fun p m ↦ chamberOf t p = chamberOf t m) fun m hm ↦ algCrossRatiosFor_countP_eq t m hm _
      false (fun _ _ _ _ ↦ rfl) _ fun p ↦ by split_ifs <;> simp_all, Nat.zero_mul, Nat.zero_add]
  let P (s : Fin 3) := (openChamber t s ×ˢ openChamber t s).filter (fun pm ↦ pm.1 < pm.2)
  rw [show ((S ×ˢ S).filter (fun pm : Fin n × Fin n ↦ pm.1 < pm.2 ∧
        chamberOf t pm.1 = chamberOf t pm.2)) = Finset.univ.biUnion P from by
      ext pm; simp only [P, S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_product]
      exact ⟨fun ⟨⟨h1, h2⟩, hlt, hc⟩ ↦ ⟨_, ⟨mem_openChamber_chamberOf h1,
          hc ▸ mem_openChamber_chamberOf h2⟩, hlt⟩,
        fun ⟨s, ⟨h1, h2⟩, hlt⟩ ↦ ⟨⟨Finset.disjoint_left.mp (disjoint_openChamber_toFinset t s) h1,
          Finset.disjoint_left.mp (disjoint_openChamber_toFinset t s) h2⟩, hlt,
          (chamberOf_eq_of_mem_openChamber h1).trans (chamberOf_eq_of_mem_openChamber h2).symm⟩⟩,
    Finset.card_biUnion fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      Finset.disjoint_left.mp (openChamber_pairwiseDisjoint t hab)
        (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
        (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1, Fin.sum_univ_three]
  simp only [card_ordered_pairs_same_chamber, ← chamberCard_apply, add_assoc]
private theorem two_mul_length_algCrossRatios (n : ℕ) (t : OrderedTriple n) :
    2 * (algCrossRatios n t).length = n * (n - 3) := by
  have hlen : (algCrossRatios n t).length = (algCrossRatios n t).countP (fun _ ↦ true) := by simp
  have hcnt := countP_algCrossRatios_eq n t (fun _ ↦ true) 2 (fun _ _ ↦ True) fun m hm ↦ by
    simpa using algCrossRatiosFor_countP_eq t m hm (fun _ ↦ true) true (fun _ _ _ _ ↦ rfl)
      (fun _ ↦ True) fun _ ↦ rfl
  simp only [and_true] at hcnt
  have hnt : (Finset.univ.filter (fun p : Fin n ↦ p ∉ t.toFinset)).card = n - 3 := by
    rw [show Finset.univ.filter (fun p : Fin n ↦ p ∉ t.toFinset) = Finset.univ \ t.toFinset from
      by ext; simp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      t.card_toFinset]
  rw [hlen, hcnt, card_ordered_pairs_same_chamber, hnt]
  have h3 : 3 ≤ n := by have := t.hij; have := t.hjk; have := t.k.isLt; omega
  rcases Nat.eq_or_lt_of_le h3 with rfl | hn4
  · simp
  · rw [mul_add, ← mul_assoc, two_mul_choose_two, show n - 3 - 1 = n - 4 by omega]
    zify [h3, show 4 ≤ n by omega]; ring
/-- Total count identity $|\bm{\Upsilon}_n^{\langle ijk\rangle}| = n(n - 3)/2$. -/
theorem length_algCrossRatios (n : ℕ) (t : OrderedTriple n) :
    (algCrossRatios n t).length = n * (n - 3) / 2 := by
  rw [← two_mul_length_algCrossRatios n t, Nat.mul_div_right _ (by decide : 0 < 2)]
/-- Number of quadratic cross-ratios generated by the algorithm. -/
theorem card_algCrossRatios_quad (n : ℕ) (t : OrderedTriple n) :
    (algCrossRatios n t).countP (fun d ↦ d.isQuad) =
      chamberCard t 0 * chamberCard t 1 + chamberCard t 0 + chamberCard t 1 +
        chamberCard t 1 * chamberCard t 2 + chamberCard t 1 + chamberCard t 2 +
        chamberCard t 2 * chamberCard t 0 + chamberCard t 2 + chamberCard t 0 := by
  have hsplit : (algCrossRatios n t).length = (algCrossRatios n t).countP (fun d ↦ d.isQuad) +
      (algCrossRatios n t).countP (fun d ↦ d.isCubic) := by
    simpa [show (fun d : CrossRatioDiagram n ↦ !d.isQuad) = fun d ↦ d.isCubic from
      funext fun d ↦ by cases d <;> rfl] using
      (algCrossRatios n t).length_eq_countP_add_countP (fun d ↦ d.isQuad)
  have h2 := two_mul_length_algCrossRatios n t; rw [hsplit, card_algCrossRatios_cubic] at h2
  set L0 := chamberCard t 0; set L1 := chamberCard t 1; set L2 := chamberCard t 2
  have hbal : L0 + L1 + L2 + 3 = n := chamber_balance t
  have h2z (k : ℕ) : 2 * ((k.choose 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    have hz : ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
      cases k <;> simp [Nat.cast_succ]
    rw [← hz]; exact_mod_cast two_mul_choose_two k
  rw [show n - 3 = L0 + L1 + L2 by omega, show n * (L0 + L1 + L2) =
      (L0 + L1 + L2 + 3) * (L0 + L1 + L2) by rw [hbal], mul_add, mul_add, mul_add] at h2
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  zify at h2 ⊢; have := h2z L0; have := h2z L1; have := h2z L2; linarith
/-- Embed an `OrderedTriple n` into `OrderedTriple (n + 1)` via `Fin.castSucc`. -/
def OrderedTriple.castSucc {n : ℕ} (t : OrderedTriple n) : OrderedTriple (n + 1) where
  i := t.i.castSucc; j := t.j.castSucc; k := t.k.castSucc
  hij := Fin.castSucc_lt_castSucc_iff.mpr t.hij; hjk := Fin.castSucc_lt_castSucc_iff.mpr t.hjk
@[simp] theorem OrderedTriple.castSucc_toFinset {n : ℕ} (t : OrderedTriple n) :
    t.castSucc.toFinset = t.toFinset.image Fin.castSucc := by
  ext x; simp only [OrderedTriple.mem_toFinset, OrderedTriple.castSucc, Finset.mem_image]
  exact ⟨by rintro (rfl | rfl | rfl) <;> [exact ⟨t.i, Or.inl rfl, rfl⟩;
      exact ⟨t.j, Or.inr (Or.inl rfl), rfl⟩; exact ⟨t.k, Or.inr (Or.inr rfl), rfl⟩],
    by rintro ⟨a, rfl | rfl | rfl, rfl⟩ <;> simp⟩
/-- Restrict an `OrderedTriple (n + 1)` avoiding `n` down to `OrderedTriple n`. -/
def OrderedTriple.castPred {n : ℕ} (t : OrderedTriple (n + 1)) (hk : (t.k : ℕ) + 1 < n + 1) :
    OrderedTriple n where
  i := ⟨t.i, lt_trans t.hik (by omega)⟩; j := ⟨t.j, lt_trans t.hjk (by omega)⟩
  k := ⟨t.k, by omega⟩; hij := t.hij; hjk := t.hjk
@[simp] theorem OrderedTriple.castSucc_castPred {n : ℕ} (t : OrderedTriple (n + 1))
    (hk : (t.k : ℕ) + 1 < n + 1) : (t.castPred hk).castSucc = t := by ext <;> rfl
private theorem openChamber_castSucc {n : ℕ} (t : OrderedTriple n) (s : Fin 3) (m : Fin n) :
    m.castSucc ∈ openChamber t.castSucc s ↔ m ∈ openChamber t s := by
  rcases (by fin_cases s <;> decide : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;>
    [rw [mem_openChamber_zero_iff, mem_openChamber_zero_iff];
     rw [mem_openChamber_one_iff, mem_openChamber_one_iff];
     rw [mem_openChamber_two_iff, mem_openChamber_two_iff]] <;> rfl
private theorem chamberOf_castSucc {n : ℕ} (t : OrderedTriple n) (m : Fin n) : chamberOf
    t.castSucc m.castSucc = chamberOf t m := by simp only [chamberOf_def, openChamber_castSucc]
private theorem algCrossRatiosFor_castSucc {n : ℕ} (t : OrderedTriple n) (m : Fin n) :
    algCrossRatiosFor (n + 1) t.castSucc m.castSucc =
      (algCrossRatiosFor n t m).map (CrossRatioDiagram.map Fin.castSucc) := by
  have hmem (x : Fin n) : x.castSucc ∈ t.castSucc.toFinset ↔ x ∈ t.toFinset := by
    simp [OrderedTriple.castSucc_toFinset, Fin.castSucc_inj]
  have hvc (s) : vertexOfChamber t.castSucc s = (vertexOfChamber t s).castSucc := by
    fin_cases s <;> simp [OrderedTriple.castSucc]
  have htc (s) : chamberTriple t.castSucc s = ((chamberTriple t s).1.castSucc,
      (chamberTriple t s).2.1.castSucc, (chamberTriple t s).2.2.castSucc) := by
    fin_cases s <;> simp [OrderedTriple.castSucc]
  rw [algCrossRatiosFor_def, algCrossRatiosFor_def]; by_cases hm : m ∈ t.toFinset
  · simp only [hm, ↓reduceIte, (hmem m).mpr hm, List.map_nil]
  · have hm' : m.castSucc ∉ t.castSucc.toFinset := by simpa [hmem m] using hm
    simp only [hm, ↓reduceIte, hm', List.map_append, List.map_cons, List.map_nil,
      chamberOf_castSucc, htc]; congr 1; rw [List.map_map]
    let S₁ := Finset.univ.filter (fun p : Fin n ↦ p ∉ t.toFinset ∧ p < m)
    let S₂ := Finset.univ.filter (fun p : Fin (n + 1) ↦ p ∉ t.castSucc.toFinset ∧ p < m.castSucc)
    have hsort : S₂.sort (· ≤ ·) = (S₁.sort (· ≤ ·)).map Fin.castSucc := by
      rw [← show ((S₁.sort (· ≤ ·)).map Fin.castSucc).toFinset = S₂ from by
        ext p; simp only [List.mem_toFinset, List.mem_map, Finset.mem_sort, S₁, S₂,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨q, ⟨hq1, hq2⟩, hqp⟩ ↦ hqp ▸ ⟨fun h ↦ hq1 ((hmem q).mp h),
            Fin.castSucc_lt_castSucc_iff.mpr hq2⟩,
          fun ⟨hp1, hp2⟩ ↦ ⟨⟨p, lt_trans hp2 m.isLt⟩, ⟨fun h ↦ hp1 ((hmem _).mpr h), hp2⟩,
            Fin.ext rfl⟩⟩, (List.toFinset_sort (· ≤ ·) ((S₁.sort_nodup (· ≤ ·)).map fun _ _ h ↦
          Fin.castSucc_inj.mp h)).mpr (List.pairwise_map.mpr
            ((Finset.pairwise_sort S₁ (· ≤ ·)).imp fun h ↦ Fin.castSucc_le_castSucc_iff.mpr h))]
    rw [hsort, List.map_map]; refine List.map_congr_left fun p _ ↦ ?_
    simp only [Function.comp_apply, chamberOf_castSucc, hvc]; split_ifs <;> simp
private theorem algCrossRatios_succ_eq {n : ℕ} (t : OrderedTriple n) :
    algCrossRatios (n + 1) t.castSucc =
      (algCrossRatios n t).map (CrossRatioDiagram.map Fin.castSucc) ++
        algCrossRatiosFor (n + 1) t.castSucc (Fin.last n) := by
  have hfr : List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
    refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using h1)) with hi | rfl
    · rw [List.getElem_append_left (by simp [hi])]; simp
    · rw [List.getElem_append_right (by simp)]; exact Fin.ext (by simp)
  rw [algCrossRatios_def (n + 1), hfr, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, algCrossRatios_def, List.map_flatMap]
  congr 1; exact List.flatMap_congr fun m _ ↦ algCrossRatiosFor_castSucc t m
/-- Prefix embedding of `algCrossRatios n t` in `n + 1` points. -/
theorem algCrossRatios_isPrefix {n : ℕ} (t : OrderedTriple n) : ((algCrossRatios n t).map
    (CrossRatioDiagram.map Fin.castSucc)) <+: algCrossRatios (n + 1) t.castSucc := by
  rw [algCrossRatios_succ_eq]; exact List.prefix_append _ _
/-- Index-wise prefix formula for `algCrossRatios`. -/
theorem algCrossRatios_prefix {n : ℕ} (t : OrderedTriple n) (p : ℕ) (hp : p <
    (algCrossRatios n t).length) : (algCrossRatios (n + 1) t.castSucc)[p]'(lt_of_lt_of_le
      (by simpa using hp) (algCrossRatios_isPrefix t).length_le) =
      (algCrossRatios n t)[p].map Fin.castSucc := by
  rw [← (algCrossRatios_isPrefix t).getElem (i := p) (by simpa using hp)]; simp
/-- Master-triple version of prefix embedding for `(t.k : ℕ) + 1 < n + 1`. -/
theorem algCrossRatios_castPred_isPrefix {n : ℕ} (t : OrderedTriple (n + 1))
    (hk : (t.k : ℕ) + 1 < n + 1) : ((algCrossRatios n (t.castPred hk)).map
      (CrossRatioDiagram.map Fin.castSucc)) <+: algCrossRatios (n + 1) t := by
  simpa only [OrderedTriple.castSucc_castPred] using algCrossRatios_isPrefix (t.castPred hk)
end Algorithm

/-! ### 4. Unique Signature Chords, Duplicate-Freeness, and Cyclic Equivariance -/
section SignatureAndCyclic
/-- Distinguishing green signature chord: `s(i₃, i₄)` for `.quad`, `s(j₄, j₅)` for `.cubic`. -/
def sigEdge {n : ℕ} : CrossRatioDiagram n → Sym2 (Fin n)
  | .quad _ _ i₃ i₄ => s(i₃, i₄) | .cubic _ _ _ j₄ j₅ => s(j₄, j₅)
@[simp] theorem sigEdge_quad {n : ℕ} (i₁ i₂ i₃ i₄ : Fin n) :
    sigEdge (CrossRatioDiagram.quad i₁ i₂ i₃ i₄) = s(i₃, i₄) := by with_unfolding_all rfl
@[simp] theorem sigEdge_cubic {n : ℕ} (j₁ j₂ j₃ j₄ j₅ : Fin n) :
    sigEdge (CrossRatioDiagram.cubic j₁ j₂ j₃ j₄ j₅) = s(j₄, j₅) := by with_unfolding_all rfl
/-- The signature chord `sigEdge d` is always a green edge of `d`. -/
theorem sigEdge_mem_greenEdges {n : ℕ} (d : CrossRatioDiagram n) : sigEdge d ∈ d.greenEdges := by
  cases d <;> simp
private theorem sym2_mem_toFinset_of_eq {n : ℕ} {t : OrderedTriple n} {a b x y : Fin n}
    (hx : x ∈ t.toFinset) (hy : y ∈ t.toFinset) (h : s(a, b) = s(x, y)) :
    a ∈ t.toFinset ∧ b ∈ t.toFinset := by
  rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
private theorem mem_orangeEdges_not_toFinset_char {n : ℕ} {t : OrderedTriple n}
    {d : CrossRatioDiagram n} (hd : d ∈ algCrossRatios n t) {a b : Fin n}
    (he : s(a, b) ∈ d.orangeEdges) : (a ∈ t.toFinset ∧ b ∈ t.toFinset) ∨
      (a ∈ t.toFinset ∧ b ∉ t.toFinset ∧ a = vertexOfChamber t (chamberOf t b)) ∨
      (b ∈ t.toFinset ∧ a ∉ t.toFinset ∧ b = vertexOfChamber t (chamberOf t a)) := by
  have h2 {v z : Fin n} (hv : v ∈ t.toFinset) (hz : z ∉ t.toFinset)
      (heq : v = vertexOfChamber t (chamberOf t z)) (h : s(a, b) = s(v, z)) :
      (a ∈ t.toFinset ∧ b ∉ t.toFinset ∧ a = vertexOfChamber t (chamberOf t b)) ∨
      (b ∈ t.toFinset ∧ a ∉ t.toFinset ∧ b = vertexOfChamber t (chamberOf t a)) := by
    rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  rcases mem_algCrossRatios_iff.mp hd with ⟨m, hm, hm_mem⟩
  obtain ⟨hv, hu_in, hv_in, hw_in, _⟩ := chamberTriple_spec t (chamberOf t m)
  rcases (mem_algCrossRatiosFor_iff.mp hm_mem).2 with
    rfl | rfl | ⟨p, _, hpn, ⟨hc, rfl⟩ | ⟨_, rfl⟩⟩ <;>
    simp only [CrossRatioDiagram.orangeEdges_quad, CrossRatioDiagram.orangeEdges_cubic,
      Finset.mem_insert, Finset.mem_singleton] at he
  · rcases he with h | h; exacts [Or.inl (sym2_mem_toFinset_of_eq hu_in hw_in h),
      Or.inr (h2 hv_in hm hv h)]
  · rcases he with h | h; exacts [Or.inl (sym2_mem_toFinset_of_eq hw_in hu_in h),
      Or.inr (h2 hv_in hm hv h)]
  · rcases he with h | h | h; exacts [Or.inl (sym2_mem_toFinset_of_eq hu_in hw_in h),
      Or.inr (h2 hv_in hpn (hc ▸ hv) h), Or.inr (h2 hv_in hm hv h)]
  · rcases he with h | h; exacts [Or.inr (h2 (vertexOfChamber_mem_toFinset t _) hpn rfl h),
      Or.inr (h2 hv_in hm hv h)]
/-- No signature chord of `d ∈ algCrossRatios n t` is an orange edge of any diagram in the set. -/
theorem sigEdge_notMem_orangeEdges {n : ℕ} {t : OrderedTriple n} {d d' : CrossRatioDiagram n}
    (hd : d ∈ algCrossRatios n t) (hd' : d' ∈ algCrossRatios n t) :
    sigEdge d ∉ d'.orangeEdges := by
  intro hmem; rcases mem_algCrossRatios_iff.mp hd with ⟨m, hm, hm_mem⟩
  obtain ⟨hv, _, _, _, huv, _, hvw⟩ := chamberTriple_spec t (chamberOf t m)
  rcases (mem_algCrossRatiosFor_iff.mp hm_mem).2 with
    rfl | rfl | ⟨p, _, hpn, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
    rcases mem_orangeEdges_not_toFinset_char hd' hmem with ⟨h1, h2⟩ | ⟨h1, _, heq⟩ | ⟨h1, _, _⟩
  all_goals first | exact hm h2 | exact hm h1 | exact hpn h1 |
    exact hvw (heq.trans hv.symm).symm | exact huv (heq.trans hv.symm)
private theorem mem_greenEdges_char {n : ℕ} {t : OrderedTriple n} {d : CrossRatioDiagram n}
    (hd : d ∈ algCrossRatios n t) {a b : Fin n} (hab : s(a, b) ∈ d.greenEdges) :
    (a ∈ t.toFinset ∧ b ∈ t.toFinset) ∨ s(a, b) = sigEdge d := by
  rcases mem_algCrossRatios_iff.mp hd with ⟨m, _, hm_mem⟩
  obtain ⟨_, hu_in, hv_in, hw_in, _⟩ := chamberTriple_spec t (chamberOf t m)
  rcases (mem_algCrossRatiosFor_iff.mp hm_mem).2 with
    rfl | rfl | ⟨p, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
    simp only [CrossRatioDiagram.greenEdges_quad, CrossRatioDiagram.greenEdges_cubic,
      Finset.mem_insert, Finset.mem_singleton] at hab
  · rcases hab with h | h; exacts [Or.inl (sym2_mem_toFinset_of_eq hu_in hv_in h), Or.inr h]
  · rcases hab with h | h; exacts [Or.inl (sym2_mem_toFinset_of_eq hw_in hv_in h), Or.inr h]
  · rcases hab with h | h | h; exacts [Or.inl (sym2_mem_toFinset_of_eq hu_in hv_in h),
      Or.inl (sym2_mem_toFinset_of_eq hv_in hw_in h), Or.inr h]
  · rcases hab with h | h; exacts [Or.inl (sym2_mem_toFinset_of_eq
      (vertexOfChamber_mem_toFinset t _) hv_in h), Or.inr h]
/-- Uniqueness of the green edge signature on `algCrossRatios n t`. -/
theorem eq_of_sigEdge_mem_greenEdges {n : ℕ} {t : OrderedTriple n} {d d' : CrossRatioDiagram n}
    (hd : d ∈ algCrossRatios n t) (hd' : d' ∈ algCrossRatios n t)
    (hmem : sigEdge d ∈ d'.greenEdges) : d' = d := by
  have heq_mn {s : Finset (Fin n)} {a b c d : Fin n} (ha : a ∈ s) (hd : d ∉ s)
      (h : s(a, b) = s(c, d)) : a = c ∧ b = d := by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩ <;> [exact ⟨h1, h2⟩; exact absurd (h1 ▸ ha) hd]
  have hne_mn {s : Finset (Fin n)} {a b c d : Fin n} (ha : a ∈ s) (hc : c ∉ s) (hd : d ∉ s)
      (h : s(a, b) = s(c, d)) : False := by
    rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hc ha; exact hd ha]
  have heq_lt {a b c d : Fin n} (hab : a < b) (hcd : c < d) (h : s(a, b) = s(c, d)) :
      a = c ∧ b = d := by rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    [exact ⟨rfl, rfl⟩; exact absurd (hab.trans hcd) (lt_irrefl _)]
  rcases mem_algCrossRatios_iff.mp hd with ⟨m, hm, hm_mem⟩
  rcases mem_algCrossRatios_iff.mp hd' with ⟨m', hm', hm'_mem⟩
  have hsig : sigEdge d = sigEdge d' := by
    rcases (mem_algCrossRatiosFor_iff.mp hm_mem).2 with rfl | rfl | ⟨p, _, _, ⟨_, rfl⟩ |
      ⟨_, rfl⟩⟩ <;> rcases mem_greenEdges_char hd' hmem with hbad | h <;>
        first | exact h | exact absurd hbad.2 hm
  obtain ⟨_, hu_in, _, hw_in, _, huw, _⟩ := chamberTriple_spec t (chamberOf t m)
  obtain ⟨_, hu'_in, _, hw'_in, _⟩ := chamberTriple_spec t (chamberOf t m')
  rcases (mem_algCrossRatiosFor_iff.mp hm_mem).2 with
    rfl | rfl | ⟨p, hpm, hpn, ⟨hc, rfl⟩ | ⟨hc, rfl⟩⟩ <;>
    rcases (mem_algCrossRatiosFor_iff.mp hm'_mem).2 with
      rfl | rfl | ⟨p', hp'm', hp'n, ⟨hc', rfl⟩ | ⟨hc', rfl⟩⟩ <;>
    simp only [sigEdge_quad, sigEdge_cubic] at hsig
  all_goals first
    | (obtain ⟨h1, rfl⟩ := heq_mn hw_in hm' hsig; first | rfl | exact absurd h1 huw.symm)
    | (obtain ⟨h1, rfl⟩ := heq_mn hu_in hm' hsig; first | rfl | exact absurd h1 huw)
    | exact absurd hsig (hne_mn hw_in hp'n hm') | exact absurd hsig (hne_mn hu_in hp'n hm')
    | exact absurd hsig.symm (hne_mn hw'_in hpn hm)
    | exact absurd hsig.symm (hne_mn hu'_in hpn hm)
    | (obtain ⟨rfl, rfl⟩ := heq_lt hpm hp'm' hsig
       first | rfl | exact absurd hc hc' | exact absurd hc' hc)
/-- Duplicate-freeness of `algCrossRatios n t`. -/
theorem algCrossRatios_nodup (n : ℕ) (t : OrderedTriple n) : (algCrossRatios n t).Nodup := by
  rw [algCrossRatios_def, List.nodup_flatMap]
  refine ⟨fun m _ ↦ ?_, (List.nodup_finRange n).imp fun {m₁ m₂} hne d hd1 hd2 ↦ ?_⟩
  · rw [algCrossRatiosFor_def]; split_ifs with hm
    · exact List.nodup_nil
    · obtain ⟨_, hu_in, _, hw_in, _, huw, _⟩ := chamberTriple_spec t (chamberOf t m)
      rw [List.nodup_append]; refine ⟨by simp [huw],
        (Finset.sort_nodup _ _).map fun _ _ h ↦ by split_ifs at h <;> simp_all,
        fun d hd1 d2 hd2 heq ↦ ?_⟩
      subst heq; rcases List.mem_map.mp hd2 with ⟨p, hp, hdp⟩
      simp only [Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false, ← hdp] at hd1; split_ifs at hd1
      · rcases hd1 with h | h <;> cases h
      · rcases hd1 with h | h <;> injection h with _ _ hpeq <;>
          [exact hp.1 (hpeq ▸ hw_in); exact hp.1 (hpeq ▸ hu_in)]
  · let lastV : CrossRatioDiagram n → Fin n | .quad _ _ _ a => a | .cubic _ _ _ _ a => a
    have hlast {a : Fin n} {x : CrossRatioDiagram n} (hx : x ∈ algCrossRatiosFor n t a) :
        lastV x = a := by rcases (mem_algCrossRatiosFor_iff.mp hx).2 with
      rfl | rfl | ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> rfl
    exact hne ((hlast hd1).symm.trans (hlast hd2))
/-- `CrossRatioDiagram.edgeSig` is injective on the diagrams in `algCrossRatios n t`. -/
theorem edgeSig_injOn_algCrossRatios (n : ℕ) (t : OrderedTriple n) :
    Set.InjOn CrossRatioDiagram.edgeSig {d | d ∈ algCrossRatios n t} := fun d₁ hd₁ d₂ hd₂ heq ↦ by
  have hg : d₁.greenEdges = d₂.greenEdges := by simpa using congrArg Prod.fst heq
  exact (eq_of_sigEdge_mem_greenEdges hd₁ hd₂ (hg ▸ sigEdge_mem_greenEdges d₁)).symm
private theorem fin_sub_val {n : ℕ} (a b : Fin n) : ((a - b : Fin n) : ℕ) =
    if (b : ℕ) ≤ (a : ℕ) then (a : ℕ) - (b : ℕ) else (a : ℕ) + n - (b : ℕ) := by
  have ha := a.isLt; have hb := b.isLt; have h := Fin.intCast_val_sub_eq_sub_add_ite a b
  split_ifs with hba <;> simp only [show b ≤ a ↔ (b : ℕ) ≤ (a : ℕ) from Iff.rfl, hba,
    ↓reduceIte] at h <;> omega
private theorem cycOrder_of_lt_lt' {n : ℕ} {x y z : Fin n} (hxy : x < y) (hyz : y < z) :
    ((y - x : Fin n) : ℕ) < ((z - x : Fin n) : ℕ) := by
  have : (x : ℕ) < y := hxy; have : (y : ℕ) < z := hyz; have := z.isLt
  simp only [fin_sub_val]; split_ifs <;> omega
private theorem cycAction_cases' {n : ℕ} (m : ℕ) (t : OrderedTriple n) :
    ((cycAction m t).i = (cycShift n ^ m) t.i ∧ (cycAction m t).j = (cycShift n ^ m) t.j ∧
      (cycAction m t).k = (cycShift n ^ m) t.k) ∨
    ((cycAction m t).i = (cycShift n ^ m) t.j ∧ (cycAction m t).j = (cycShift n ^ m) t.k ∧
      (cycAction m t).k = (cycShift n ^ m) t.i) ∨
    ((cycAction m t).i = (cycShift n ^ m) t.k ∧ (cycAction m t).j = (cycShift n ^ m) t.i ∧
      (cycAction m t).k = (cycShift n ^ m) t.j) := by
  have : NeZero n := t.i.neZero
  have hdiff (u v : Fin n) : (cycShift n ^ m) u - (cycShift n ^ m) v = u - v := by
    simp only [cycShift_pow_apply]; abel
  have hgs := cycOrder_of_lt_lt' (cycAction m t).hij (cycAction m t).hjk
  have hmem (w : Fin n) (hw : w ∈ (cycAction m t).toFinset) : w = (cycShift n ^ m) t.i ∨
      w = (cycShift n ^ m) t.j ∨ w = (cycShift n ^ m) t.k := by
    rw [cycAction_toFinset, Finset.mem_image] at hw
    rcases hw with ⟨y, hy, rfl⟩; rw [OrderedTriple.mem_toFinset] at hy; tauto
  rcases hmem _ ((OrderedTriple.mem_toFinset _ _).mpr (Or.inl rfl)) with hi | hi | hi <;>
    rcases hmem _ ((OrderedTriple.mem_toFinset _ _).mpr (Or.inr (Or.inl rfl))) with
      hj | hj | hj <;>
    rcases hmem _ ((OrderedTriple.mem_toFinset _ _).mpr (Or.inr (Or.inr rfl))) with hk | hk | hk
  all_goals first | exact absurd (hi.trans hj.symm) (cycAction m t).hij.ne |
    exact absurd (hi.trans hk.symm) (cycAction m t).hik.ne |
    exact absurd (hj.trans hk.symm) (cycAction m t).hjk.ne |
    exact Or.inl ⟨hi, hj, hk⟩ | exact Or.inr (Or.inl ⟨hi, hj, hk⟩) |
    exact Or.inr (Or.inr ⟨hi, hj, hk⟩) |
    (exfalso; rw [hi, hj, hk, hdiff, hdiff] at hgs
     exact absurd hgs (by simpa only [cycOrder_of_lt_lt'] using not_lt_of_gt (by
       have : (t.i : ℕ) < t.j := t.hij; have : (t.j : ℕ) < t.k := t.hjk; have := t.k.isLt
       simp only [fin_sub_val]; split_ifs <;> omega)))
private theorem notMem_cycAction_toFinset {n : ℕ} (r : ℕ) (t : OrderedTriple n) {p : Fin n}
    (hp : p ∉ t.toFinset) : (cycShift n ^ r) p ∉ (cycAction r t).toFinset := by
  rw [cycAction_toFinset, Finset.mem_image]; rintro ⟨q, hq, hqe⟩
  exact hp ((cycShift n ^ r).injective hqe ▸ hq)
private theorem chamberTriple_cycAction {n : ℕ} (r : ℕ) (t : OrderedTriple n) {p : Fin n}
    (hp : p ∉ t.toFinset) : chamberTriple (cycAction r t) (chamberOf (cycAction r t)
      ((cycShift n ^ r) p)) = ((cycShift n ^ r) (chamberTriple t (chamberOf t p)).1,
        (cycShift n ^ r) (chamberTriple t (chamberOf t p)).2.1,
        (cycShift n ^ r) (chamberTriple t (chamberOf t p)).2.2) := by
  have hv_eq : vertexOfChamber (cycAction r t) (chamberOf (cycAction r t) ((cycShift n ^ r) p)) =
      (cycShift n ^ r) (vertexOfChamber t (chamberOf t p)) := by
    by_contra hne
    have hdisj : Disjoint (openChamberAt (cycAction r t) (vertexOfChamber (cycAction r t)
          (chamberOf (cycAction r t) ((cycShift n ^ r) p)))) (openChamberAt (cycAction r t)
          ((cycShift n ^ r) (vertexOfChamber t (chamberOf t p)))) := by
      have hv1 := vertexOfChamber_mem_toFinset (cycAction r t)
        (chamberOf (cycAction r t) ((cycShift n ^ r) p))
      have hv2 : (cycShift n ^ r) (vertexOfChamber t (chamberOf t p)) ∈
          (cycAction r t).toFinset := by
        rw [cycAction_toFinset, Finset.mem_image]
        exact ⟨_, vertexOfChamber_mem_toFinset t _, rfl⟩
      rcases (OrderedTriple.mem_toFinset _ _).mp hv1 with h1 | h1 | h1 <;>
        rcases (OrderedTriple.mem_toFinset _ _).mp hv2 with h2 | h2 | h2 <;>
        rw [h1, h2] at hne ⊢ <;> simp only [openChamberAt_i, openChamberAt_j, openChamberAt_k,
          ← openChamber_zero, ← openChamber_one, ← openChamber_two]
      all_goals first | exact absurd rfl hne | exact openChamber_pairwiseDisjoint _ (by decide)
    exact Finset.disjoint_left.mp hdisj
      (openChamberAt_vertexOfChamber _ _ ▸
        mem_openChamber_chamberOf (notMem_cycAction_toFinset r t hp))
      (by rw [openChamberAt_cycAction r t, Finset.mem_image]
          exact ⟨p, openChamberAt_vertexOfChamber t _ ▸ mem_openChamber_chamberOf hp, rfl⟩)
  obtain ⟨c, c', hc, hc'⟩ : ∃ c c' : Fin 3,
      chamberOf t p = c ∧ chamberOf (cycAction r t) ((cycShift n ^ r) p) = c' := ⟨_, _, rfl, rfl⟩
  rw [hc, hc'] at hv_eq ⊢
  rcases (by fin_cases c <;> decide : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases c' <;> decide : c' = 0 ∨ c' = 1 ∨ c' = 2) with rfl | rfl | rfl <;>
    rcases cycAction_cases' r t with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ <;>
    simp only [chamberTriple_zero, chamberTriple_one, chamberTriple_two,
      vertexOfChamber_zero, vertexOfChamber_one, vertexOfChamber_two, hi, hj, hk] at hv_eq ⊢
  all_goals exact absurd ((cycShift n ^ r).injective hv_eq) (by
    first | exact t.hij.ne | exact t.hik.ne | exact t.hjk.ne |
      exact t.hij.ne.symm | exact t.hik.ne.symm | exact t.hjk.ne.symm)
private theorem exists_cycAction_match (r : ℕ) {n : ℕ} (t : OrderedTriple n)
    (p : Fin (algCrossRatios n t).length) : ∃ q : Fin (algCrossRatios n (cycAction r t)).length,
      (algCrossRatios n (cycAction r t))[q].edgeSig =
        ((algCrossRatios n t)[p].map (cycShift n ^ r)).edgeSig := by
  let g := cycShift n ^ r; let s := cycAction r t
  have hmk {a : Fin n} {d' : CrossRatioDiagram n} (ha : a ∉ s.toFinset)
      (hd' : d' ∈ algCrossRatiosFor n s a) := mem_algCrossRatios_iff.mpr ⟨a, ha, hd'⟩
  have hvc {a : Fin n} (ha : a ∉ t.toFinset) :
      vertexOfChamber s (chamberOf s (g a)) = g (vertexOfChamber t (chamberOf t a)) := by
    rw [← (chamberTriple_spec s _).1, chamberTriple_cycAction r t ha, (chamberTriple_spec t _).1]
  suffices h : ∃ d' ∈ algCrossRatios n s, d'.edgeSig = ((algCrossRatios n t)[p].map g).edgeSig by
    rcases h with ⟨d', hm, hs⟩; rcases List.mem_iff_getElem.mp hm with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, hs⟩
  rcases mem_algCrossRatios_iff.mp (List.getElem_mem p.isLt) with ⟨m, hm, hm_mem⟩
  have hm' := notMem_cycAction_toFinset r t hm; have htri_m := chamberTriple_cycAction r t hm
  rcases (mem_algCrossRatiosFor_iff.mp hm_mem).2 with
    hd_eq | hd_eq | ⟨p₀, hpm, hpn, ⟨hc, hd_eq⟩ | ⟨hc, hd_eq⟩⟩ <;>
    (simp only [Fin.getElem_fin]; rw [hd_eq])
  · exact ⟨_, hmk hm' (mem_algCrossRatiosFor_iff.mpr ⟨hm', Or.inl rfl⟩), by rw [htri_m]; rfl⟩
  · exact ⟨_, hmk hm' (mem_algCrossRatiosFor_iff.mpr ⟨hm', Or.inr (Or.inl rfl)⟩),
      by rw [htri_m]; rfl⟩
  · have hp₀' := notMem_cycAction_toFinset r t hpn
    have hc' : chamberOf s (g p₀) = chamberOf s (g m) :=
      vertexOfChamber_injective s (by rw [hvc hpn, hvc hm, hc])
    rcases lt_or_gt_of_ne (g.injective.ne hpm.ne) with hlt | hgt
    · exact ⟨_, hmk hm' (mem_algCrossRatiosFor_iff.mpr
          ⟨hm', Or.inr (Or.inr ⟨g p₀, hlt, hp₀', Or.inl ⟨hc', rfl⟩⟩)⟩), by rw [htri_m]; rfl⟩
    · exact ⟨_, hmk hp₀' (mem_algCrossRatiosFor_iff.mpr
          ⟨hp₀', Or.inr (Or.inr ⟨g m, hgt, hm', Or.inl ⟨hc'.symm, rfl⟩⟩)⟩),
        by rw [chamberTriple_cycAction r t hpn, hc]
           exact Prod.ext (by ext; simp [g, Sym2.eq_swap]) (by ext; simp [g]; tauto)⟩
  · have hp₀' := notMem_cycAction_toFinset r t hpn
    have hc' : chamberOf s (g p₀) ≠ chamberOf s (g m) := fun h ↦
      hc (vertexOfChamber_injective t (g.injective (by rw [← hvc hpn, h, hvc hm])))
    rcases lt_or_gt_of_ne (g.injective.ne hpm.ne) with hlt | hgt
    · exact ⟨_, hmk hm' (mem_algCrossRatiosFor_iff.mpr
          ⟨hm', Or.inr (Or.inr ⟨g p₀, hlt, hp₀', Or.inr ⟨hc', rfl⟩⟩)⟩),
        by rw [hvc hpn, htri_m]; rfl⟩
    · refine ⟨_, hmk hp₀' (mem_algCrossRatiosFor_iff.mpr
          ⟨hp₀', Or.inr (Or.inr ⟨g m, hgt, hm', Or.inr ⟨hc'.symm, rfl⟩⟩)⟩), ?_⟩
      rw [show vertexOfChamber s (chamberOf s (g m)) = g (chamberTriple t (chamberOf t m)).2.1
          from (hvc hm).trans (congrArg g (chamberTriple_spec t _).1.symm),
        show (chamberTriple s (chamberOf s (g p₀))).2.1 = g (vertexOfChamber t (chamberOf t p₀))
          from (chamberTriple_spec s _).1.trans (hvc hpn)]
      exact Prod.ext (by ext; simp [g, Sym2.eq_swap]) (by ext; simp [g]; tauto)
/-- Explicit cyclic bijection `algCrossRatios n t ≃ algCrossRatios n (cycAction r t)`
preserving `vertices`, `greenEdges`, `orangeEdges`, and `eval` unconditionally. -/
noncomputable def algCrossRatios_cycAction_equiv (r : ℕ) {n : ℕ} (t : OrderedTriple n) :
    Fin (algCrossRatios n t).length ≃ Fin (algCrossRatios n (cycAction r t)).length :=
  Equiv.ofBijective (fun p ↦ Classical.choose (exists_cycAction_match r t p)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p₁ p₂ heq ↦ ?_, by simp [length_algCrossRatios]⟩; dsimp only at heq
    have hmap' := (Classical.choose_spec (exists_cycAction_match r t p₁)).symm.trans
      (heq ▸ Classical.choose_spec (exists_cycAction_match r t p₂))
    have hinj := Sym2.map.injective (cycShift n ^ r).injective
    have hdeq := edgeSig_injOn_algCrossRatios n t (List.getElem_mem p₁.isLt)
      (List.getElem_mem p₂.isLt) (Prod.ext
        (Finset.image_injective hinj (by simpa using congrArg Prod.fst hmap'))
        (Finset.image_injective hinj (by simpa using congrArg Prod.snd hmap')))
    exact Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp
      (algCrossRatios_nodup n t)) (a₁ := ⟨p₁.1, p₁.2⟩) (a₂ := ⟨p₂.1, p₂.2⟩) hdeq)))
/-- `algCrossRatios_cycAction_equiv` preserves `edgeSig` up to `CrossRatioDiagram.map`. -/
theorem algCrossRatios_cycAction_equiv_edgeSig (r : ℕ) {n : ℕ} (t : OrderedTriple n)
    (p : Fin (algCrossRatios n t).length) :
    (algCrossRatios n (cycAction r t))[algCrossRatios_cycAction_equiv r t p].edgeSig =
      ((algCrossRatios n t)[p].map (cycShift n ^ r)).edgeSig :=
  Classical.choose_spec (exists_cycAction_match r t p)
/-- `algCrossRatios_cycAction_equiv` preserves `greenEdges` under `cycShift n ^ r`. -/
theorem algCrossRatios_cycAction_equiv_greenEdges (r : ℕ) {n : ℕ} (t : OrderedTriple n)
    (p : Fin (algCrossRatios n t).length) :
    (algCrossRatios n (cycAction r t))[algCrossRatios_cycAction_equiv r t p].greenEdges =
      (algCrossRatios n t)[p].greenEdges.image (Sym2.map (cycShift n ^ r)) := by
  simpa using congrArg Prod.fst (algCrossRatios_cycAction_equiv_edgeSig r t p)
/-- `algCrossRatios_cycAction_equiv` preserves `orangeEdges` under `cycShift n ^ r`. -/
theorem algCrossRatios_cycAction_equiv_orangeEdges (r : ℕ) {n : ℕ} (t : OrderedTriple n)
    (p : Fin (algCrossRatios n t).length) :
    (algCrossRatios n (cycAction r t))[algCrossRatios_cycAction_equiv r t p].orangeEdges =
      (algCrossRatios n t)[p].orangeEdges.image (Sym2.map (cycShift n ^ r)) := by
  simpa using congrArg Prod.snd (algCrossRatios_cycAction_equiv_edgeSig r t p)
/-- `algCrossRatios_cycAction_equiv` preserves `vertices` under `cycShift n ^ r`. -/
theorem algCrossRatios_cycAction_equiv_vertices (r : ℕ) {n : ℕ} (t : OrderedTriple n)
    (p : Fin (algCrossRatios n t).length) :
    (algCrossRatios n (cycAction r t))[algCrossRatios_cycAction_equiv r t p].vertices =
      (algCrossRatios n t)[p].vertices.image (cycShift n ^ r) := by
  rw [CrossRatioDiagram.vertices_eq_biUnion_greenEdges, algCrossRatios_cycAction_equiv_greenEdges,
    ← CrossRatioDiagram.greenEdges_map, ← CrossRatioDiagram.vertices_eq_biUnion_greenEdges,
    CrossRatioDiagram.vertices_map]
/-- Unconditional evaluation equivariance of `algCrossRatios_cycAction_equiv` for every `x`. -/
theorem algCrossRatios_cycAction_equiv_eval {D n : ℕ} (r : ℕ) (t : OrderedTriple n)
    (p : Fin (algCrossRatios n t).length) (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    (algCrossRatios n (cycAction r t))[algCrossRatios_cycAction_equiv r t p].eval x =
      (algCrossRatios n t)[p].eval (permConfig (cycShift n ^ r) x) := by
  refine (CrossRatioDiagram.eval_eq_of_edgeSig_eq
    (isValid_of_mem_algCrossRatios (List.getElem_mem _))
    ((isValid_of_mem_algCrossRatios (List.getElem_mem _)).map (cycShift n ^ r).injective)
    (algCrossRatios_cycAction_equiv_edgeSig r t p) x).trans ?_
  rw [CrossRatioDiagram.eval_map, permConfig_def, Fin.getElem_fin]
end SignatureAndCyclic

/-! ### 5. Transianic Indices, Functional Independence, and Matrix Embedding -/
section TransianicAndIndependence
/-- First transianic index $b_l \in \{0, 1\}$ indicating whether `l ∈ d.vertices`. -/
def transianicVertexIndex {n : ℕ} (d : CrossRatioDiagram n) (l : Fin n) : ℤ :=
  if l ∈ d.vertices then 1 else 0
theorem transianicVertexIndex_def {n : ℕ} (d : CrossRatioDiagram n) : transianicVertexIndex d =
    fun l ↦ if l ∈ d.vertices then 1 else 0 := by with_unfolding_all rfl
@[simp] theorem transianicVertexIndex_apply {n : ℕ} (d : CrossRatioDiagram n) (l : Fin n) :
    transianicVertexIndex d l = if l ∈ d.vertices then 1 else 0 := by with_unfolding_all rfl
/-- Second transianic index $b_e \in \{-1, 0, 1\}$: $+1$ on green, $-1$ on orange edges. -/
def transianicEdgeIndex {n : ℕ} (d : CrossRatioDiagram n) (e : Sym2 (Fin n)) : ℤ :=
  if e ∈ d.greenEdges then 1 else if e ∈ d.orangeEdges then -1 else 0
theorem transianicEdgeIndex_def {n : ℕ} (d : CrossRatioDiagram n) : transianicEdgeIndex d =
    fun e ↦ if e ∈ d.greenEdges then 1 else if e ∈ d.orangeEdges then -1 else 0 := by
  with_unfolding_all rfl
@[simp] theorem transianicEdgeIndex_apply {n : ℕ} (d : CrossRatioDiagram n) (e : Sym2 (Fin n)) :
    transianicEdgeIndex d e = if e ∈ d.greenEdges then 1 else
      if e ∈ d.orangeEdges then -1 else 0 := by with_unfolding_all rfl
/-- Endpoint-indexed second transianic index $b_{rs} = b_{s(r, s)}$. -/
def transianicEdgeIndex_of_sym2 {n : ℕ} (d : CrossRatioDiagram n) (r s : Fin n) : ℤ :=
  transianicEdgeIndex d s(r, s)
theorem transianicEdgeIndex_of_sym2_def {n : ℕ} (d : CrossRatioDiagram n) :
    transianicEdgeIndex_of_sym2 d = fun r s ↦ transianicEdgeIndex d s(r, s) := by
  with_unfolding_all rfl
@[simp] theorem transianicEdgeIndex_of_sym2_apply {n : ℕ} (d : CrossRatioDiagram n) (r s :
    Fin n) : transianicEdgeIndex_of_sym2 d r s = transianicEdgeIndex d s(r, s) := by
  with_unfolding_all rfl
/-- Linear independence over $\mathbb{Z}$ of the edge-exponent vectors of `algCrossRatios n t`. -/
theorem crossRatioExponentVec_linearIndependent (n : ℕ) (t : OrderedTriple n) :
    LinearIndependent ℤ (fun p : Fin (algCrossRatios n t).length ↦
      transianicEdgeIndex (algCrossRatios n t)[p]) := by
  rw [Fintype.linearIndependent_iff]; intro c hc p
  have heval := congrFun hc (sigEdge (algCrossRatios n t)[p])
  simp only [Finset.sum_apply, Pi.zero_apply] at heval
  rw [Finset.sum_eq_single p _ (fun h ↦ absurd (Finset.mem_univ p) h)] at heval
  · simpa [sigEdge_mem_greenEdges] using heval
  · intro q _ hqp; have hdp := List.getElem_mem p.isLt; have hdq := List.getElem_mem q.isLt
    have hg : sigEdge (algCrossRatios n t)[p] ∉ (algCrossRatios n t)[q].greenEdges :=
      fun h ↦ hqp (Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp
        (algCrossRatios_nodup n t)) (a₁ := ⟨q.1, q.2⟩) (a₂ := ⟨p.1, p.2⟩)
          (eq_of_sigEdge_mem_greenEdges hdp hdq h))))
    have ho := sigEdge_notMem_orangeEdges hdp hdq
    simp only [Fin.getElem_fin] at hg ho; simp [transianicEdgeIndex_apply, hg, ho]
private noncomputable def basisAt {D n : ℕ} (_ : n ≤ D) (r : Fin n) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun j : Fin D ↦ if (j : ℕ) = r.1 then (1 : ℝ) else 0)
private theorem inner_basisAt {D n : ℕ} (hn : n ≤ D) (r s : Fin n) :
    inner ℝ (basisAt hn r) (basisAt hn s) = if r = s then 1 else 0 := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, basisAt]; split_ifs with hrs
  · subst hrs; rw [Finset.sum_eq_single ⟨r.1, lt_of_lt_of_le r.isLt hn⟩] <;> simp [Fin.ext_iff]
  · exact Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with h1 h2 <;> [exact absurd (Fin.ext (h2.symm.trans h1)) hrs; simp; simp; simp]
private noncomputable def pythagoreanWitness {D n : ℕ} (hn : n ≤ D) (a b : Fin n) :
    Fin n → EuclideanSpace ℝ (Fin D) := fun r ↦
  if r = a then (3 / 5 : ℝ) • basisAt hn a + (4 / 5 : ℝ) • basisAt hn b
  else if r = b then (4 / 5 : ℝ) • basisAt hn a + (3 / 5 : ℝ) • basisAt hn b else basisAt hn r
private theorem pythagoreanWitness_sqDist {D n : ℕ} (hn : n ≤ D) {a b : Fin n} (hab : a ≠ b)
    {u v : Fin n} (huv : u ≠ v) :
    sqDist (pythagoreanWitness hn a b) u v = if s(u, v) = s(a, b) then (2 / 25 : ℝ) else 2 := by
  have hbn (r : Fin n) : ‖basisAt hn r‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_basisAt]; simp
  have hns (r : Fin n) : ‖pythagoreanWitness hn a b r‖ ^ 2 = 1 := by
    have hc (x y : ℝ) : ‖x • basisAt hn a + y • basisAt hn b‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs, hbn, hbn, real_inner_smul_left, real_inner_smul_right,
        inner_basisAt]; simp only [hab, ↓reduceIte]; ring
    rw [pythagoreanWitness]; split_ifs <;> first | (rw [hc]; norm_num) | exact hbn r
  rw [sqDist_apply, norm_sub_sq_real, hns, hns]; split_ifs with hs
  · rw [Sym2.eq_iff] at hs
    have hi : inner ℝ (pythagoreanWitness hn a b u) (pythagoreanWitness hn a b v) = 24 / 25 := by
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pythagoreanWitness, hab.symm,
        inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_basisAt, hbn, hab] <;> norm_num
    linarith
  · suffices h0 : inner ℝ (pythagoreanWitness hn a b u) (pythagoreanWitness hn a b v) = 0 by
      linarith
    have hor : (u ≠ a ∧ u ≠ b) ∨ (v ≠ a ∧ v ≠ b) := by
      by_contra h; push Not at h
      by_cases hua : u = a <;> by_cases hva : v = a <;> simp_all [Sym2.eq_swap]
    rcases hor with ⟨hua, hub⟩ | ⟨hva, hvb⟩
    · simp only [pythagoreanWitness, hua, hub, ↓reduceIte]; split_ifs <;>
        simp [inner_add_right, real_inner_smul_right, inner_basisAt, hua, hub, huv]
    · simp only [pythagoreanWitness, hva, hvb, ↓reduceIte]; split_ifs <;>
        simp [inner_add_left, real_inner_smul_left, inner_basisAt, hva.symm, hvb.symm, huv]
private theorem eval_pythagoreanWitness {D n : ℕ} (hn : n ≤ D) {a b : Fin n} (hab : a ≠ b)
    {d : CrossRatioDiagram n} (hd : d.IsValid) :
    d.eval (pythagoreanWitness hn a b) = (25 : ℝ) ^ (-transianicEdgeIndex d s(a, b)) := by
  rw [CrossRatioDiagram.eval_eq_prod_of_isValid hd]
  have hprod (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
      (∏ e ∈ E, CrossRatioDiagram.sqDistSym2 (pythagoreanWitness hn a b) e) =
        if s(a, b) ∈ E then (2 / 25 : ℝ) * (2 : ℝ) ^ (E.card - 1) else (2 : ℝ) ^ E.card := by
    have hc : ∀ e ∈ E, CrossRatioDiagram.sqDistSym2 (pythagoreanWitness hn a b) e =
        if e = s(a, b) then (2 / 25 : ℝ) else 2 := fun e he ↦ by
      induction e using Sym2.ind; exact pythagoreanWitness_sqDist hn hab (by simpa using hE _ he)
    rw [Finset.prod_congr rfl hc]; split_ifs with hm
    · rw [← Finset.mul_prod_erase _ _ hm, ← Finset.card_erase_of_mem hm, ← Finset.prod_const]
      simp only [↓reduceIte]; congr 1
      exact Finset.prod_congr rfl fun e he ↦ by simp [Finset.ne_of_mem_erase he]
    · rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun e he ↦ by simp [show e ≠ s(a, b) from fun h ↦ hm (h ▸ he)]
  rw [hprod _ (fun _ ↦ CrossRatioDiagram.not_isDiag_of_mem_greenEdges_of_isValid hd),
    hprod _ (fun _ ↦ CrossRatioDiagram.not_isDiag_of_mem_orangeEdges_of_isValid hd)]
  obtain ⟨hcard, _⟩ := CrossRatioDiagram.card_edges_of_isValid hd
  have hpow : (2 : ℝ) ^ d.greenEdges.card = 2 * (2 : ℝ) ^ (d.greenEdges.card - 1) := by
    cases h : d.greenEdges.card with | zero => omega | succ k => simp [pow_succ']
  have hdisj := CrossRatioDiagram.disjoint_greenEdges_orangeEdges_of_isValid hd
  rw [transianicEdgeIndex_apply, ← hcard]; by_cases hg : s(a, b) ∈ d.greenEdges
  · simp only [hg, Finset.disjoint_left.mp hdisj hg, ↓reduceIte, hpow]; field_simp
  · by_cases ho : s(a, b) ∈ d.orangeEdges
    · simp only [hg, ho, ↓reduceIte, hpow]; field_simp; norm_num
    · simp only [hg, ho, ↓reduceIte, neg_zero, zpow_zero]
      exact div_self (by positivity : (2 : ℝ) ^ d.greenEdges.card ≠ 0)
/-- Functional independence of `algCrossRatios n t` for $n \le D$ on injective configurations. -/
theorem functionalIndependence_algCrossRatios {D n : ℕ} (hn : n ≤ D) (t : OrderedTriple n)
    (α : Fin (algCrossRatios n t).length → ℤ)
    (hrel : ∀ x : Fin n → EuclideanSpace ℝ (Fin D), Function.Injective x →
      (∏ p : Fin (algCrossRatios n t).length, ((algCrossRatios n t)[p].eval x) ^ (α p)) = 1) :
    ∀ p, α p = 0 := by
  refine (Fintype.linearIndependent_iff.mp (crossRatioExponentVec_linearIndependent n t)) α ?_
  funext e; rw [Finset.sum_apply]; induction e using Sym2.ind with | _ a b =>
  by_cases hab : a = b
  · subst hab; refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hd := isValid_of_mem_algCrossRatios (List.getElem_mem p.isLt)
    have hng : s(a, a) ∉ (algCrossRatios n t)[p].greenEdges :=
      fun hg ↦ CrossRatioDiagram.not_isDiag_of_mem_greenEdges_of_isValid hd hg (by simp)
    have hno : s(a, a) ∉ (algCrossRatios n t)[p].orangeEdges :=
      fun ho ↦ CrossRatioDiagram.not_isDiag_of_mem_orangeEdges_of_isValid hd ho (by simp)
    simp only [Fin.getElem_fin] at hng hno; simp [transianicEdgeIndex_apply, hng, hno]
  · have hinj : Function.Injective (pythagoreanWitness hn a b) := fun u v huv ↦ by
      by_contra hne
      have h0 : sqDist (pythagoreanWitness hn a b) u v = 0 := by simp [sqDist_apply, huv]
      rw [pythagoreanWitness_sqDist hn hab hne] at h0; split_ifs at h0 <;> norm_num at h0
    have hw := hrel (pythagoreanWitness hn a b) hinj
    have hc (p : Fin (algCrossRatios n t).length) :
        ((algCrossRatios n t)[p].eval (pythagoreanWitness hn a b)) ^ (α p) =
          (25 : ℝ) ^ (-(α p * transianicEdgeIndex (algCrossRatios n t)[p] s(a, b))) := by
      have hd := isValid_of_mem_algCrossRatios (List.getElem_mem p.isLt)
      simp only [Fin.getElem_fin] at hd ⊢; rw [eval_pythagoreanWitness hn hab hd, ← zpow_mul]
      congr 1; ring
    have hsum : (25 : ℝ) ^ (∑ p, -(α p * transianicEdgeIndex (algCrossRatios n t)[p] s(a, b))) =
        ∏ p, (25 : ℝ) ^ (-(α p * transianicEdgeIndex (algCrossRatios n t)[p] s(a, b))) := by
      let U : Finset (Fin (algCrossRatios n t).length) := Finset.univ
      change (25 : ℝ) ^ (∑ p ∈ U, _) = ∏ p ∈ U, _
      induction U using Finset.cons_induction with | empty => simp | cons i s hi ih =>
        rw [Finset.sum_cons, Finset.prod_cons, zpow_add₀ (by norm_num), ih]
    rw [Finset.prod_congr rfl fun p _ ↦ hc p, ← hsum, Finset.sum_neg_distrib,
      zpow_eq_one_iff_right₀ (by norm_num) (by norm_num), neg_eq_zero] at hw
    simpa [Pi.smul_apply, smul_eq_mul] using hw
/-- Vertex rows of the transianic matrix $\mathcal{B}(\bm{\Upsilon}_n^{\langle ijk\rangle})$. -/
def transianicVertexMatrix (n : ℕ) (t : OrderedTriple n) : Matrix (Fin n)
    (Fin (algCrossRatios n t).length) ℤ := Matrix.of fun l p ↦
  transianicVertexIndex (algCrossRatios n t)[p] l
theorem transianicVertexMatrix_def (n : ℕ) (t : OrderedTriple n) : transianicVertexMatrix n t =
    Matrix.of fun l p ↦ transianicVertexIndex (algCrossRatios n t)[p] l := by
  with_unfolding_all rfl
@[simp] theorem transianicVertexMatrix_apply (n : ℕ) (t : OrderedTriple n) (l : Fin n)
    (p : Fin (algCrossRatios n t).length) : transianicVertexMatrix n t l p =
      transianicVertexIndex (algCrossRatios n t)[p] l := by with_unfolding_all rfl
/-- The three basis-triangle edge pairs `(ij, jk, ki)` indexed by `Fin 3`. -/
def transianicTriangleEdge {n : ℕ} (t : OrderedTriple n) : Fin 3 → Sym2 (Fin n)
  | 0 => s(t.i, t.j) | 1 => s(t.j, t.k) | 2 => s(t.k, t.i)
theorem transianicTriangleEdge_def {n : ℕ} (t : OrderedTriple n) : transianicTriangleEdge t =
    fun e : Fin 3 ↦ match e with | 0 => s(t.i, t.j) | 1 => s(t.j, t.k) | 2 => s(t.k, t.i) := by
  funext e; fin_cases e <;> rfl
@[simp] theorem transianicTriangleEdge_zero {n : ℕ} (t : OrderedTriple n) :
    transianicTriangleEdge t 0 = s(t.i, t.j) := by with_unfolding_all rfl
@[simp] theorem transianicTriangleEdge_one {n : ℕ} (t : OrderedTriple n) :
    transianicTriangleEdge t 1 = s(t.j, t.k) := by with_unfolding_all rfl
@[simp] theorem transianicTriangleEdge_two {n : ℕ} (t : OrderedTriple n) :
    transianicTriangleEdge t 2 = s(t.k, t.i) := by with_unfolding_all rfl
/-- Triangle-edge rows of $\mathcal{B}(\bm{\Upsilon}_n^{\langle ijk\rangle})$. -/
def transianicTriangleMatrix (n : ℕ) (t : OrderedTriple n) : Matrix (Fin 3)
    (Fin (algCrossRatios n t).length) ℤ := Matrix.of fun e p ↦
  transianicEdgeIndex (algCrossRatios n t)[p] (transianicTriangleEdge t e)
theorem transianicTriangleMatrix_def (n : ℕ) (t : OrderedTriple n) : transianicTriangleMatrix n
    t = Matrix.of fun e p ↦ transianicEdgeIndex (algCrossRatios n t)[p]
      (transianicTriangleEdge t e) := by with_unfolding_all rfl
@[simp] theorem transianicTriangleMatrix_apply (n : ℕ) (t : OrderedTriple n) (e : Fin 3)
    (p : Fin (algCrossRatios n t).length) : transianicTriangleMatrix n t e p =
      transianicEdgeIndex (algCrossRatios n t)[p] (transianicTriangleEdge t e) := by
  with_unfolding_all rfl
/-- Combined transianic matrix $\mathcal{B}(\bm{\Upsilon}_n^{\langle ijk\rangle})$ with
vertex rows `Fin n` and triangle-edge rows `Fin 3`. -/
def transianicMatrix (n : ℕ) (t : OrderedTriple n) : Matrix (Fin n ⊕ Fin 3)
    (Fin (algCrossRatios n t).length) ℤ := Matrix.of fun r p ↦ match r with
  | Sum.inl l => transianicVertexMatrix n t l p | Sum.inr e => transianicTriangleMatrix n t e p
@[simp] theorem transianicMatrix_inl (n : ℕ) (t : OrderedTriple n) (l : Fin n)
    (p : Fin (algCrossRatios n t).length) : transianicMatrix n t (Sum.inl l) p =
      transianicVertexMatrix n t l p := by with_unfolding_all rfl
@[simp] theorem transianicMatrix_inr (n : ℕ) (t : OrderedTriple n) (e : Fin 3)
    (p : Fin (algCrossRatios n t).length) : transianicMatrix n t (Sum.inr e) p =
      transianicTriangleMatrix n t e p := by with_unfolding_all rfl
/-- Transianic matrix embedding under $n \to n + 1$ with
`t.castSucc : OrderedTriple (n + 1)`. -/
theorem transianic_embed {n : ℕ} (t : OrderedTriple n) :
    (∀ p : Fin (algCrossRatios n t).length,
      let p' : Fin (algCrossRatios (n + 1) t.castSucc).length :=
        Fin.castLE (by simpa using (algCrossRatios_isPrefix t).length_le) p
      transianicVertexMatrix (n + 1) t.castSucc (Fin.last n) p' = 0) ∧
    (∀ p : Fin (algCrossRatios (n + 1) t.castSucc).length, n * (n - 3) / 2 ≤ p.1 →
      transianicVertexMatrix (n + 1) t.castSucc (Fin.last n) p = 1) ∧
    (∀ (l : Fin n) (p : Fin (algCrossRatios n t).length),
      let p' : Fin (algCrossRatios (n + 1) t.castSucc).length :=
        Fin.castLE (by simpa using (algCrossRatios_isPrefix t).length_le) p
      transianicVertexMatrix (n + 1) t.castSucc l.castSucc p' = transianicVertexMatrix n t l p) ∧
    (∀ (e : Fin 3) (p : Fin (algCrossRatios n t).length),
      let p' : Fin (algCrossRatios (n + 1) t.castSucc).length :=
        Fin.castLE (by simpa using (algCrossRatios_isPrefix t).length_le) p
      transianicTriangleMatrix (n + 1) t.castSucc e p' = transianicTriangleMatrix n t e p) := by
  have hpref (hle : (algCrossRatios n t).length ≤ (algCrossRatios (n + 1) t.castSucc).length)
      (p : Fin (algCrossRatios n t).length) : (algCrossRatios (n + 1) t.castSucc)[Fin.castLE
        hle p] = (algCrossRatios n t)[p].map Fin.castSucc := by
    simpa [Fin.getElem_fin] using algCrossRatios_prefix t p.1 p.isLt
  have hmap (d : CrossRatioDiagram n) (a b : Fin n) : transianicEdgeIndex (d.map Fin.castSucc)
      s(a.castSucc, b.castSucc) = transianicEdgeIndex d s(a, b) := by
    have hm (E : Finset (Sym2 (Fin n))) :
        s(a.castSucc, b.castSucc) ∈ E.image (Sym2.map Fin.castSucc) ↔ s(a, b) ∈ E := by
      rw [Finset.mem_image]; refine ⟨fun ⟨e, he, h⟩ ↦ ?_, fun h ↦ ⟨s(a, b), h, rfl⟩⟩
      have h' : Sym2.map (Fin.castSucc (n := n)) e = Sym2.map Fin.castSucc s(a, b) := h
      exact Sym2.map.injective (Fin.castSucc_injective (n := n)) h' ▸ he
    simp only [transianicEdgeIndex_apply, CrossRatioDiagram.greenEdges_map,
      CrossRatioDiagram.orangeEdges_map, hm]
  refine ⟨fun p ↦ by simp [transianicVertexMatrix_apply, hpref, transianicVertexIndex_apply,
      CrossRatioDiagram.vertices_map, Fin.castSucc_ne_last], ?_,
    fun l p ↦ by simp only [transianicVertexMatrix_apply, hpref, transianicVertexIndex_apply,
      CrossRatioDiagram.vertices_map, Finset.mem_image]; simp [Fin.castSucc_inj],
    fun e p ↦ by
      simp only [transianicTriangleMatrix_apply, hpref]; fin_cases e <;> exact hmap _ _ _⟩
  intro p hp; rw [transianicVertexMatrix_apply]
  let L := (algCrossRatios n t).map (CrossRatioDiagram.map Fin.castSucc)
  have hp_ge : L.length ≤ p.1 := by simpa [L, length_algCrossRatios n t] using hp
  have hlen : (algCrossRatios (n + 1) t.castSucc).length =
      L.length + (algCrossRatiosFor (n + 1) t.castSucc (Fin.last n)).length := by
    rw [algCrossRatios_succ_eq, List.length_append]
  have hmem_last : (algCrossRatios (n + 1) t.castSucc)[p.1] ∈
      algCrossRatiosFor (n + 1) t.castSucc (Fin.last n) := by
    simp_rw [algCrossRatios_succ_eq]; rw [List.getElem_append_right hp_ge]
    exact List.getElem_mem (Nat.sub_lt_left_of_lt_add hp_ge (hlen ▸ p.isLt))
  have hmem_v : Fin.last n ∈ (algCrossRatios (n + 1) t.castSucc)[p].vertices := by
    rw [Fin.getElem_fin]; rcases (mem_algCrossRatiosFor_iff.mp hmem_last).2 with
      h | h | ⟨_, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> simp [h]
  simp only [transianicVertexIndex_apply, hmem_v, ↓reduceIte]
/-- Master-triple version of `transianic_embed` (`t ∈ masterTripleSet (n + 1)`, `3 ≤ n`). -/
theorem transianic_embed_masterTriple {n : ℕ} (hn : 3 ≤ n) {t : OrderedTriple (n + 1)}
    (ht : t ∈ masterTripleSet (n + 1)) :
    let hk : (t.k : ℕ) + 1 < n + 1 := masterTripleSet_k_lt_pred (by omega) ht
    let t₀ := t.castPred hk
    (∀ p : Fin (algCrossRatios n t₀).length,
      let p' : Fin (algCrossRatios (n + 1) t).length :=
        Fin.castLE (by simpa using (algCrossRatios_castPred_isPrefix t hk).length_le) p
      transianicVertexMatrix (n + 1) t (Fin.last n) p' = 0) ∧
    (∀ p : Fin (algCrossRatios (n + 1) t).length, n * (n - 3) / 2 ≤ p.1 →
      transianicVertexMatrix (n + 1) t (Fin.last n) p = 1) := by
  intro hk t₀; have h := transianic_embed t₀; have hcast : t₀.castSucc = t :=
    OrderedTriple.castSucc_castPred t hk
  refine ⟨fun p ↦ ?_, fun p hp ↦ by simpa [hcast] using h.2.1 ⟨p.1, by simp [hcast]⟩ hp⟩
  have h1 := h.1 p; dsimp only at h1 ⊢
  convert h1 using 2 <;> [exact hcast.symm; exact Fin.heq_ext_iff (by simp [hcast]) |>.mpr rfl]
end TransianicAndIndependence
end Papers.arxiv_2507_01904
