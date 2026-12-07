module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20188.ExamplesVector

/-!
# Symmetry Assumptions Witness and Asymmetric Fortin–Soulie Counterexample

This module formalizes the paper's standing Section 2 symmetry assumptions on concrete elements
under standard Lean axioms: the contravariant Piola pushforward `contravariantPiolaEuclidean`
and vector Crouzeix–Raviart element `vecCR1TriangleElement` satisfying
`SatisfiesGeometricEntityEquivalence`, `SatisfiesEntityEquivalence`, and
`SatisfiesOrientationInvariance`, contrasted with the asymmetric Fortin–Soulie-type quadratic
element `fortinSoulieAsymmetricTriangle` refuting `SatisfiesEntityEquivalence`.

## Main declarations

* `Papers.arxiv_2506_20188.contravariantPiolaEuclidean`,
  `Papers.arxiv_2506_20188.vecCR1TriangleElement`,
  `Papers.arxiv_2506_20188.satisfiesGeometricEntityEquivalence_vecCR1Triangle`,
  `Papers.arxiv_2506_20188.satisfiesEntityEquivalence_vecCR1Triangle`,
  `Papers.arxiv_2506_20188.satisfiesOrientationInvariance_vecCR1Triangle`.
* `Papers.arxiv_2506_20188.fortinSoulieAsymmetricTriangle`,
  `Papers.arxiv_2506_20188.not_satisfiesEntityEquivalence_fortinSoulie`.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`):
  * ,  (lines 510–539; Fortin–Soulie lines 518–519):
    `contravariantPiolaEuclidean`, `vecCR1TriangleElement`, `fortinSoulieAsymmetricTriangle`,
    `satisfiesGeometricEntityEquivalence_vecCR1Triangle`,
    `satisfiesEntityEquivalence_vecCR1Triangle`, `satisfiesOrientationInvariance_vecCR1Triangle`,
    `not_satisfiesEntityEquivalence_fortinSoulie`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement
open scoped InnerProductSpace Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. Contravariant Piola Symmetry Witnesses on Vector Crouzeix–Raviart `[P_1]^2` -/

section SymmetryAssumptionWitnesses

/-- Contravariant Piola pushforward transported to `EuclideanSpace ℝ (Fin d)`-valued fields. -/
@[expose] noncomputable def contravariantPiolaEuclidean {d : ℕ}
    (Φ : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) :
    ((Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      ((Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) where
  toFun v y := WithLp.toLp 2 (contravariantPiolaPushforward Φ (fun x ↦ (v x).ofLp) y)
  map_add' _ _ := by
    ext y i; exact congrFun (congrFun (map_add (contravariantPiolaPushforward Φ) _ _) y) i
  map_smul' c _ := by
    ext y i; exact congrFun (congrFun (map_smul (contravariantPiolaPushforward Φ) c _) y) i

@[simp, grind =] theorem contravariantPiolaEuclidean_apply {d : ℕ}
    (Φ : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    (v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) (y : Fin d → ℝ) :
    contravariantPiolaEuclidean Φ v y =
      WithLp.toLp 2 ((LinearMap.toMatrix' Φ.linear.toLinearMap).det⁻¹ •
        Φ.linear ((v (Φ.symm y)).ofLp)) := rfl

/-- Scalar linear Crouzeix–Raviart basis functions on `triangleCell`. -/
def cr1Scalar : Fin 3 → (Fin 2 → ℝ) → ℝ
  | 0 => fun x ↦ 2 * x 0 + 2 * x 1 - 1 | 1 => fun x ↦ 1 - 2 * x 0 | 2 => fun x ↦ 1 - 2 * x 1

/-- Nodal basis functions of the 6-DOF vector Crouzeix–Raviart `[P_1]^2` element on
`triangleCell`. -/
def vecCR1Basis : Fin 6 → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun x ↦ vec2 (cr1Scalar 0 x) 0 | 1 => fun x ↦ vec2 0 (cr1Scalar 0 x)
  | 2 => fun x ↦ vec2 (cr1Scalar 1 x) 0 | 3 => fun x ↦ vec2 0 (cr1Scalar 1 x)
  | 4 => fun x ↦ vec2 (cr1Scalar 2 x) 0 | 5 => fun x ↦ vec2 0 (cr1Scalar 2 x)

/-- Edge-midpoint component evaluation degrees of freedom for `vecCR1TriangleElement`. -/
noncomputable def vecCR1DofFun : Fin 6 → ((Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ
  | 0 => mkDotDof ![1 / 2, 1 / 2] 1 0 | 1 => mkDotDof ![1 / 2, 1 / 2] 0 1
  | 2 => mkDotDof ![0, 1 / 2] 1 0     | 3 => mkDotDof ![0, 1 / 2] 0 1
  | 4 => mkDotDof ![1 / 2, 0] 1 0     | 5 => mkDotDof ![1 / 2, 0] 0 1

/-- Sub-entity association for `vecCR1TriangleElement` (`2` DOFs per edge `e0, e1, e2`). -/
def vecCR1EntityOf : Fin 6 → TriangleEntity | 0 | 1 => .e0 | 2 | 3 => .e1 | 4 | 5 => .e2

private lemma isNodalDualPair_vecCR1 : IsNodalDualPair vecCR1Basis vecCR1DofFun := by
  intro i j; fin_cases i <;> fin_cases j <;>
    simp [vecCR1DofFun, mkDotDof_apply, vecCR1Basis, cr1Scalar, vec2_def]

private lemma vecCR1_dof_local (i : Fin 6)
    (p q : Submodule.span ℝ (Set.range vecCR1Basis))
    (heq : Set.EqOn p.1 q.1 (triangleCell.entitySet (vecCR1EntityOf i))) :
    vecCR1DofFun i p.1 = vecCR1DofFun i q.1 := by
  have hpq : ∀ x ∈ triangleCell.entitySet (vecCR1EntityOf i), p.1 x = q.1 x := fun _ hx ↦ heq hx
  fin_cases i <;> simp only [vecCR1DofFun, mkDotDof_apply]
  · rw [hpq _ (mem_triangleEntitySet_e0.mpr (by norm_num))]
  · rw [hpq _ (mem_triangleEntitySet_e0.mpr (by norm_num))]
  · rw [hpq _ (mem_triangleEntitySet_e1.mpr (by norm_num))]
  · rw [hpq _ (mem_triangleEntitySet_e1.mpr (by norm_num))]
  · rw [hpq _ (mem_triangleEntitySet_e2.mpr (by norm_num))]
  · rw [hpq _ (mem_triangleEntitySet_e2.mpr (by norm_num))]

/-- Dual basis of `vecCR1TriangleElement` on `triangleCell`. -/
noncomputable def vecCR1Dual :
    CiarletDualBasis triangleCell (Submodule.span ℝ (Set.range vecCR1Basis)) :=
  CiarletDualBasis.ofIsUnisolvent (cell := triangleCell)
    isNodalDualPair_vecCR1.isUnisolvent_span vecCR1EntityOf vecCR1_dof_local

/-- Vector Crouzeix–Raviart `[P_1]^2` Ciarlet finite element on `triangleCell`. -/
@[expose] noncomputable def vecCR1TriangleElement :
    CiarletElement 2 (EuclideanSpace ℝ (Fin 2)) :=
  { cell := triangleCell, space := Submodule.span ℝ (Set.range vecCR1Basis), dual := vecCR1Dual }

private lemma vecCR1Dual_dim_aux : vecCR1Dual.dim = 6 := rfl
private lemma vecCR1EntityOf_4_aux : vecCR1EntityOf 4 = .e2 := rfl
private lemma vecCR1EntityOf_5_aux : vecCR1EntityOf 5 = .e2 := rfl
private lemma vecCR1Basis_4_aux (x : Fin 2 → ℝ) : vecCR1Basis 4 x = vec2 (1 - 2 * x 1) 0 := rfl
private lemma vecCR1Basis_5_aux (x : Fin 2 → ℝ) : vecCR1Basis 5 x = vec2 0 (1 - 2 * x 1) := rfl

/-- Number of degrees of freedom of `vecCR1Dual`. -/
theorem vecCR1Dual_dim : vecCR1Dual.dim = 6 := vecCR1Dual_dim_aux

private lemma vecCR1Dual_entityOf_aux (i : Fin vecCR1Dual.dim) :
    vecCR1Dual.entityOf i = vecCR1EntityOf (Fin.cast vecCR1Dual_dim i) := rfl

/-- Degrees of freedom `4` and `5` of `vecCR1Dual` belong to edge `e2`. -/
theorem vecCR1Dual_mem_entityDofIndices_e2 {j : Fin 6} (hj : j = 4 ∨ j = 5) :
    Fin.cast vecCR1Dual_dim.symm j ∈ vecCR1Dual.entityDofIndices (.e2 : triangleCell.Entity) := by
  let e : triangleCell.Entity := TriangleEntity.e2
  change _ ∈ vecCR1Dual.entityDofIndices e
  rw [CiarletDualBasis.mem_entityDofIndices_iff, vecCR1Dual_entityOf_aux, Fin.cast_cast,
    Fin.cast_eq_self]
  rcases hj with rfl | rfl
  · exact vecCR1EntityOf_4_aux
  · exact vecCR1EntityOf_5_aux

/-- The nodal basis functions of `vecCR1Dual` agree with `vecCR1Basis`. -/
theorem vecCR1_basisFun_eq (j : Fin 6) :
    (vecCR1Dual.basisFun (Fin.cast vecCR1Dual_dim.symm j)).1 = vecCR1Basis j := by
  have heq : vecCR1Dual.basisFun (Fin.cast vecCR1Dual_dim.symm j) =
      ⟨vecCR1Basis j, Submodule.subset_span ⟨j, rfl⟩⟩ := by
    apply vecCR1Dual.evalEquiv.injective; ext i
    rw [CiarletDualBasis.evalEquiv_apply, CiarletDualBasis.evalEquiv_apply]
    change vecCR1Dual.dofs i (vecCR1Dual.basisFun (Fin.cast vecCR1Dual_dim.symm j)) =
      vecCR1DofFun (Fin.cast vecCR1Dual_dim i) (vecCR1Basis j)
    rw [vecCR1Dual.dofs_basisFun]
    have h : (if i = Fin.cast vecCR1Dual_dim.symm j then (1 : ℝ) else 0) =
        if Fin.cast vecCR1Dual_dim i = j then 1 else 0 := by simp [Fin.ext_iff]
    exact h.trans (isNodalDualPair_vecCR1 (Fin.cast vecCR1Dual_dim i) j).symm
  exact congrArg Subtype.val heq

/-- Coordinate formula for `vecCR1Basis 4`. -/
theorem vecCR1Basis_4_apply (x : Fin 2 → ℝ) : vecCR1Basis 4 x = vec2 (1 - 2 * x 1) 0 :=
  vecCR1Basis_4_aux x

/-- Coordinate formula for `vecCR1Basis 5`. -/
theorem vecCR1Basis_5_apply (x : Fin 2 → ℝ) : vecCR1Basis 5 x = vec2 0 (1 - 2 * x 1) :=
  vecCR1Basis_5_aux x

/-- Every function in `vecCR1TriangleElement.space` is affine along edge `e2`, so its second
difference at `![0, 0]`, `![1/2, 0]`, `![1, 0]` vanishes. -/
theorem vecCR1_e2_second_diff {v : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ vecCR1TriangleElement.space) :
    v ![0, 0] - (2 : ℝ) • v ![1 / 2, 0] + v ![1, 0] = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by
      ext c
      have ha' := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w c) ha
      have hb' := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w c) hb
      simp only [Pi.add_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at ha' hb' ⊢
      linarith)
    (fun c a _ ha ↦ by
      simp only [Pi.smul_apply, smul_comm (2 : ℝ) c]
      rw [show c • a ![0, 0] - c • (2 : ℝ) • a ![1 / 2, 0] + c • a ![1, 0] =
          c • (a ![0, 0] - (2 : ℝ) • a ![1 / 2, 0] + a ![1, 0]) by
        simp only [smul_sub, smul_add], ha, smul_zero]) hv
  rintro _ ⟨k, rfl⟩
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [vecCR1Basis, cr1Scalar, vec2_def] <;> norm_num

/-- Any `e2`-DOF of `vecCR1Dual` annihilates a vector in `vecCR1TriangleElement.space` that
vanishes at the edge midpoint `![1/2, 0]`. -/
theorem vecCR1Dual_dofs_of_e2_midpoint_eq_zero (p : vecCR1TriangleElement.space)
    (hp : p.1 ![1 / 2, 0] = 0)
    (k : vecCR1Dual.entityDofIndices (.e2 : triangleCell.Entity)) :
    vecCR1Dual.dofs k.1 p = 0 := by
  have hk : vecCR1EntityOf (Fin.cast vecCR1Dual_dim k.1) = .e2 :=
    (CiarletDualBasis.mem_entityDofIndices_iff _).mp k.2
  obtain ⟨y, hy⟩ : ∃ y : Fin 6, Fin.cast vecCR1Dual_dim k.1 = y := ⟨_, rfl⟩
  rw [hy] at hk
  fin_cases y <;> try exact absurd hk (by decide)
  · change vecCR1DofFun (Fin.cast vecCR1Dual_dim k.1) p.1 = 0
    rw [hy]; simp only [vecCR1DofFun, mkDotDof_apply]
    simpa [one_div] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hp
  · change vecCR1DofFun (Fin.cast vecCR1Dual_dim k.1) p.1 = 0
    rw [hy]; simp only [vecCR1DofFun, mkDotDof_apply]
    simpa [one_div] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hp

private lemma contravariantPiolaEuclidean_mem_vecCR1
    (Φ : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) {v : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ Submodule.span ℝ (Set.range vecCR1Basis)) :
    contravariantPiolaEuclidean Φ v ∈ Submodule.span ℝ (Set.range vecCR1Basis) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun c _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h₁) hv
  rintro _ ⟨k, rfl⟩
  let A := LinearMap.toMatrix' Φ.linear.toLinearMap
  let B := LinearMap.toMatrix' Φ.linear.symm.toLinearMap
  have hsymm : ∀ y : Fin 2 → ℝ, Φ.symm y = B.mulVec y + Φ.symm 0 := fun y ↦ by
    simpa [B, LinearMap.toMatrix'_mulVec, vadd_eq_add, add_comm] using Φ.symm.map_vadd 0 y
  have hlin : ∀ u : Fin 2 → ℝ, Φ.linear u = A.mulVec u :=
    fun u ↦ (LinearMap.toMatrix'_mulVec _ u).symm
  let f := contravariantPiolaEuclidean Φ (vecCR1Basis k)
  obtain ⟨a₀, b₀, c₀, a₁, b₁, c₁, hf⟩ : ∃ a₀ b₀ c₀ a₁ b₁ c₁ : ℝ,
      f = fun y ↦ vec2 (a₀ + b₀ * y 0 + c₀ * y 1) (a₁ + b₁ * y 0 + c₁ * y 1) := by
    refine ⟨f 0 0, f ![1, 0] 0 - f 0 0, f ![0, 1] 0 - f 0 0,
            f 0 1, f ![1, 0] 1 - f 0 1, f ![0, 1] 1 - f 0 1, ?_⟩
    fin_cases k <;> (ext y j; fin_cases j <;>
      (simp only [f, contravariantPiolaEuclidean_apply, WithLp.ofLp_toLp, Pi.smul_apply,
          smul_eq_mul, hlin]
       rw [hsymm y, hsymm ![1, 0], hsymm ![0, 1]]
       simp [vecCR1Basis, cr1Scalar, vec2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
       ring))
  have hexp : f = (a₀ + b₀ / 2 + c₀ / 2) • vecCR1Basis 0 +
      (a₁ + b₁ / 2 + c₁ / 2) • vecCR1Basis 1 +
      (a₀ + c₀ / 2) • vecCR1Basis 2 + (a₁ + c₁ / 2) • vecCR1Basis 3 +
      (a₀ + b₀ / 2) • vecCR1Basis 4 + (a₁ + b₁ / 2) • vecCR1Basis 5 := by
    rw [hf]; ext x j; fin_cases j <;> simp [vecCR1Basis, cr1Scalar, vec2_def]; all_goals ring
  change f ∈ _; rw [hexp]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_
  all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

private lemma image_affine_eq {s t : Set (Fin 2 → ℝ)} (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
    (hfwd : ∀ x ∈ s, g x ∈ t) (hbwd : ∀ y ∈ t, g.symm y ∈ s) : g '' s = t := by
  ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; exact hfwd x hx,
    fun hy ↦ ⟨g.symm y, hbwd y hy, g.apply_symm_apply y⟩⟩

private def edgeEnt : Fin 3 → triangleCell.Entity | 0 => .e0 | 1 => .e1 | 2 => .e2
private def vertEnt : Fin 3 → triangleCell.Entity | 0 => .v0 | 1 => .v1 | 2 => .v2
private def rotStep : Fin 3 → (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)
  | 0 => AffineEquiv.refl ℝ (Fin 2 → ℝ) | 1 => triangleRot | 2 => triangleRot.symm

private def edgeDofIdx (k : Fin 3) (b : Fin 2) : Fin 6 := ⟨2 * k.1 + b.1, by omega⟩

private lemma vecCR1Dual_entityDofIndices_empty (e : triangleCell.Entity)
    (he : e = .v0 ∨ e = .v1 ∨ e = .v2 ∨ e = .f0) : vecCR1Dual.entityDofIndices e = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
  rw [CiarletDualBasis.mem_entityDofIndices_iff] at hi
  change vecCR1EntityOf (Fin.cast vecCR1Dual_dim i) = e at hi
  obtain ⟨y, hy⟩ : ∃ y : Fin 6, Fin.cast vecCR1Dual_dim i = y := ⟨_, rfl⟩
  rw [hy] at hi; fin_cases y <;> rcases he with rfl | rfl | rfl | rfl <;> contradiction

private noncomputable def edgeDofEquiv (k : Fin 3) :
    Fin 2 ≃ vecCR1Dual.entityDofIndices (edgeEnt k) where
  toFun b := ⟨Fin.cast vecCR1Dual_dim.symm (edgeDofIdx k b),
    (CiarletDualBasis.mem_entityDofIndices_iff _).mpr (by
      change vecCR1EntityOf (edgeDofIdx k b) = edgeEnt k
      fin_cases k <;> fin_cases b <;> rfl)⟩
  invFun u := if u.1.1 % 2 = 0 then 0 else 1
  left_inv b := by fin_cases k <;> fin_cases b <;> rfl
  right_inv := fun ⟨u, hu⟩ ↦ by
    have hel : vecCR1Dual.entityOf u = edgeEnt k :=
      (CiarletDualBasis.mem_entityDofIndices_iff _).mp hu
    change vecCR1EntityOf (Fin.cast vecCR1Dual_dim u) = edgeEnt k at hel
    ext; fin_cases k <;>
      (obtain ⟨y, hy⟩ : ∃ y : Fin 6, Fin.cast vecCR1Dual_dim u = y := ⟨_, rfl⟩;
       have hu_val : u.1 = y.1 := congrArg Fin.val hy;
       rw [hy] at hel; fin_cases y <;> simp_all [edgeEnt, vecCR1EntityOf, edgeDofIdx])

private lemma vecCR1Basis_edgeDofIdx (k : Fin 3) (b : Fin 2) (x : Fin 2 → ℝ) :
    vecCR1Basis (edgeDofIdx k b) x =
      if b = 0 then vec2 (cr1Scalar k x) 0 else vec2 0 (cr1Scalar k x) := by
  fin_cases k <;> fin_cases b <;> simp [edgeDofIdx, vecCR1Basis]

private lemma rotStep_edge_img (k : Fin 3) :
    rotStep k '' triangleCell.entitySet .e0 = triangleCell.entitySet (edgeEnt k) := by
  have hsymm_rot : ∀ y : Fin 2 → ℝ, triangleRot.symm.symm y = triangleRot y := fun _ ↦ rfl
  fin_cases k
  · simp [rotStep, edgeEnt]
  · refine image_affine_eq triangleRot (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · simp only [triangleCell_entitySet, mem_triangleEntitySet_e0] at hx
      simp only [triangleCell_entitySet, edgeEnt, mem_triangleEntitySet_e1, triangleRot_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith, by linarith, by linarith⟩
    · simp only [triangleCell_entitySet, edgeEnt, mem_triangleEntitySet_e1] at hx
      simp only [triangleCell_entitySet, mem_triangleEntitySet_e0, triangleRot_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith, by linarith, by linarith⟩
  · refine image_affine_eq triangleRot.symm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · simp only [triangleCell_entitySet, mem_triangleEntitySet_e0] at hx
      simp only [triangleCell_entitySet, edgeEnt, mem_triangleEntitySet_e2,
        triangleRot_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith, by linarith, by linarith⟩
    · simp only [triangleCell_entitySet, edgeEnt, mem_triangleEntitySet_e2] at hx
      rw [triangleCell_entitySet, mem_triangleEntitySet_e0, hsymm_rot]
      simp only [triangleRot_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith, by linarith, by linarith⟩

private lemma rotStep_vert_img (k : Fin 3) :
    rotStep k '' triangleCell.entitySet .v0 = triangleCell.entitySet (vertEnt k) := by
  have hsymm_rot : ∀ y : Fin 2 → ℝ, triangleRot.symm.symm y = triangleRot y := fun _ ↦ rfl
  fin_cases k
  · simp [rotStep, vertEnt]
  · refine image_affine_eq triangleRot (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · simp only [triangleCell_entitySet, mem_triangleEntitySet_v0] at hx
      simp only [triangleCell_entitySet, vertEnt, mem_triangleEntitySet_v1, triangleRot_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; exact ⟨by linarith, by linarith⟩
    · simp only [triangleCell_entitySet, vertEnt, mem_triangleEntitySet_v1] at hx
      simp only [triangleCell_entitySet, mem_triangleEntitySet_v0, triangleRot_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; exact ⟨by linarith, by linarith⟩
  · refine image_affine_eq triangleRot.symm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · simp only [triangleCell_entitySet, mem_triangleEntitySet_v0] at hx
      simp only [triangleCell_entitySet, vertEnt, mem_triangleEntitySet_v2,
        triangleRot_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith, by linarith⟩
    · simp only [triangleCell_entitySet, vertEnt, mem_triangleEntitySet_v2] at hx
      rw [triangleCell_entitySet, mem_triangleEntitySet_v0, hsymm_rot]
      simp only [triangleRot_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith, by linarith⟩

private lemma cr1Scalar_rotStep (k₁ k₂ : Fin 3) (y : Fin 2 → ℝ) :
    cr1Scalar k₁ (((rotStep k₁).symm.trans (rotStep k₂)).symm y) = cr1Scalar k₂ y := by
  have hss : ∀ z : Fin 2 → ℝ, triangleRot.symm.symm z = triangleRot z := fun _ ↦ rfl
  have hsymm : ∀ z, cr1Scalar k₁ (rotStep k₁ z) = cr1Scalar 0 z := fun z ↦ by
    fin_cases k₁ <;> simp [rotStep, cr1Scalar, triangleRot_apply, triangleRot_symm_apply] <;> ring
  have hfwd : ∀ z, cr1Scalar 0 ((rotStep k₂).symm z) = cr1Scalar k₂ z := fun z ↦ by
    fin_cases k₂ <;> simp [rotStep, cr1Scalar, hss, triangleRot_apply, triangleRot_symm_apply]
    all_goals ring
  have happ :
      ((rotStep k₁).symm.trans (rotStep k₂)).symm y = rotStep k₁ ((rotStep k₂).symm y) := rfl
  rw [happ]; exact (hsymm ((rotStep k₂).symm y)).trans (hfwd y)

/-- Positive geometric entity-equivalence witness: `vecCR1TriangleElement` satisfies
`SatisfiesGeometricEntityEquivalence` under `contravariantPiolaEuclidean`. -/
theorem satisfiesGeometricEntityEquivalence_vecCR1Triangle :
    SatisfiesGeometricEntityEquivalence vecCR1TriangleElement contravariantPiolaEuclidean
      (fun e₁ e₂ ↦ triangleCell.entityDim e₁ = triangleCell.entityDim e₂) := by
  let Goal (u₁ u₂ : triangleCell.Entity) : Prop :=
    ∃ (eqv : vecCR1Dual.entityDofIndices u₁ ≃ vecCR1Dual.entityDofIndices u₂)
      (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
      (M : Matrix (vecCR1Dual.entityDofIndices u₁) (vecCR1Dual.entityDofIndices u₁) ℝ)
      (hmem : ∀ j, contravariantPiolaEuclidean g
        (∑ m, M j m • (vecCR1Dual.basisFun m.1).1) ∈
          Submodule.span ℝ (Set.range vecCR1Basis)),
      g '' triangleCell.entitySet u₁ = triangleCell.entitySet u₂ ∧
        (∀ j, Set.EqOn
          (contravariantPiolaEuclidean g (∑ m, M j m • (vecCR1Dual.basisFun m.1).1))
          (vecCR1Dual.basisFun (eqv j).1).1 (triangleCell.entitySet u₂)) ∧
        ∀ i j, vecCR1Dual.dofs (eqv i).1
          ⟨contravariantPiolaEuclidean g (∑ m, M j m • (vecCR1Dual.basisFun m.1).1), hmem j⟩ =
          if i = j then 1 else 0
  have empty_step : ∀ {u₁ u₂ : triangleCell.Entity} (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)),
      g '' triangleCell.entitySet u₁ = triangleCell.entitySet u₂ →
      vecCR1Dual.entityDofIndices u₁ = ∅ → vecCR1Dual.entityDofIndices u₂ = ∅ → Goal u₁ u₂ :=
    fun g hg h1 h2 ↦
      ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, h1, h2]),
        g, 0, fun j ↦ False.elim (by simpa [h1] using j.2), hg,
        fun j ↦ False.elim (by simpa [h1] using j.2),
        fun i ↦ False.elim (by simpa [h1] using i.2)⟩
  have edge_step : ∀ k₁ k₂ : Fin 3, Goal (edgeEnt k₁) (edgeEnt k₂) := fun k₁ k₂ ↦ by
    let g := (rotStep k₁).symm.trans (rotStep k₂)
    have hg : g '' triangleCell.entitySet (edgeEnt k₁) = triangleCell.entitySet (edgeEnt k₂) := by
      rw [← rotStep_edge_img k₁, ← rotStep_edge_img k₂, AffineEquiv.coe_trans, Set.image_comp,
        ← Set.image_comp]
      ext y; simp
    let eqv := (edgeDofEquiv k₁).symm.trans (edgeDofEquiv k₂)
    let Jdet := (LinearMap.toMatrix' g.linear.toLinearMap).det
    have hdet : Jdet ≠ 0 := det_toMatrix'_linear_ne_zero g
    let stdB : Fin 2 → Fin 2 → ℝ := fun b ↦ if b = 0 then ![1, 0] else ![0, 1]
    let M := Matrix.of fun j m : vecCR1Dual.entityDofIndices (edgeEnt k₁) ↦
      Jdet * g.linear.symm (stdB ((edgeDofEquiv k₁).symm j)) ((edgeDofEquiv k₁).symm m)
    have hmem : ∀ j, contravariantPiolaEuclidean g
        (∑ m, M j m • (vecCR1Dual.basisFun m.1).1) ∈ Submodule.span ℝ (Set.range vecCR1Basis) :=
      fun j ↦ contravariantPiolaEuclidean_mem_vecCR1 g
        (Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (vecCR1Dual.basisFun m.1).2)
    have hpush : ∀ j, contravariantPiolaEuclidean g
        (∑ m, M j m • (vecCR1Dual.basisFun m.1).1) = (vecCR1Dual.basisFun (eqv j).1).1 :=
      fun j ↦ by
        set bj := (edgeDofEquiv k₁).symm j
        rw [← (edgeDofEquiv k₁).sum_comp, Fin.sum_univ_two]
        simp only [M, Matrix.of_apply, Equiv.symm_apply_apply, eqv, Equiv.trans_apply]
        change contravariantPiolaEuclidean g
            ((Jdet * g.linear.symm (stdB bj) 0) •
                (vecCR1Dual.basisFun (Fin.cast vecCR1Dual_dim.symm (edgeDofIdx k₁ 0))).1 +
              (Jdet * g.linear.symm (stdB bj) 1) •
                (vecCR1Dual.basisFun (Fin.cast vecCR1Dual_dim.symm (edgeDofIdx k₁ 1))).1) =
          (vecCR1Dual.basisFun (Fin.cast vecCR1Dual_dim.symm (edgeDofIdx k₂ bj))).1
        rw [vecCR1_basisFun_eq, vecCR1_basisFun_eq, vecCR1_basisFun_eq]
        ext y c
        have hcr_step : cr1Scalar k₁ (g.symm y) = cr1Scalar k₂ y := cr1Scalar_rotStep k₁ k₂ y
        have hvec : ((Jdet * g.linear.symm (stdB bj) 0) •
              vecCR1Basis (edgeDofIdx k₁ 0) (g.symm y) +
            (Jdet * g.linear.symm (stdB bj) 1) •
              vecCR1Basis (edgeDofIdx k₁ 1) (g.symm y)).ofLp =
            (Jdet * cr1Scalar k₂ y) • g.linear.symm (stdB bj) := by
          ext idx
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, vecCR1Basis_edgeDofIdx k₁ 0,
            vecCR1Basis_edgeDofIdx k₁ 1]
          fin_cases idx <;> simp [vec2_def, hcr_step]; all_goals ring
        have hsum_ofLp : (((Jdet * g.linear.symm (stdB bj) 0) • vecCR1Basis (edgeDofIdx k₁ 0) +
            (Jdet * g.linear.symm (stdB bj) 1) • vecCR1Basis (edgeDofIdx k₁ 1)) (g.symm y)).ofLp =
            (Jdet * cr1Scalar k₂ y) • g.linear.symm (stdB bj) := by
          simpa only [Pi.add_apply, Pi.smul_apply] using hvec
        rw [contravariantPiolaEuclidean_apply, WithLp.ofLp_toLp, hsum_ofLp, map_smul,
          LinearEquiv.apply_symm_apply, vecCR1Basis_edgeDofIdx k₂ bj]
        change (Jdet⁻¹ • (Jdet * cr1Scalar k₂ y) • stdB bj) c =
          (if bj = 0 then vec2 (cr1Scalar k₂ y) 0 else vec2 0 (cr1Scalar k₂ y)) c
        by_cases hbj : bj = 0
        · fin_cases c <;> simp [hbj, stdB, vec2_def, hdet]
        · have h1 : bj = 1 := Fin.ext (by omega); fin_cases c <;> simp [h1, stdB, vec2_def, hdet]
    refine ⟨eqv, g, M, hmem, hg, fun j _ _ ↦ congrFun (hpush j) _, fun i j ↦ ?_⟩
    rw [show (⟨_, hmem j⟩ : Submodule.span ℝ (Set.range vecCR1Basis)) =
        vecCR1Dual.basisFun (eqv j).1 from Subtype.ext (hpush j),
      CiarletDualBasis.dofs_basisFun]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun h ↦ hij (eqv.injective (Subtype.ext h))
  have vert_step : ∀ k₁ k₂ : Fin 3,
      (rotStep k₁).symm.trans (rotStep k₂) '' triangleCell.entitySet (vertEnt k₁) =
        triangleCell.entitySet (vertEnt k₂) := fun k₁ k₂ ↦ by
    rw [← rotStep_vert_img k₁, ← rotStep_vert_img k₂, AffineEquiv.coe_trans, Set.image_comp,
      ← Set.image_comp]
    ext y; simp
  intro e₁ e₂ hdim
  change Goal e₁ e₂; change TriangleEntity at e₁ e₂
  have hvert : ∀ k : Fin 3, vertEnt k = .v0 ∨ vertEnt k = .v1 ∨ vertEnt k = .v2 ∨
      vertEnt k = .f0 := fun k ↦ by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have h1 : ∀ k₁ k₂ : Fin 3, Goal (vertEnt k₁) (vertEnt k₂) := fun k₁ k₂ ↦
    empty_step _ (vert_step k₁ k₂)
      (vecCR1Dual_entityDofIndices_empty (vertEnt k₁) (hvert k₁))
      (vecCR1Dual_entityDofIndices_empty (vertEnt k₂) (hvert k₂))
  let es := edge_step
  have hf0 : Goal .f0 .f0 := empty_step (AffineEquiv.refl ℝ _) (by simp)
    (vecCR1Dual_entityDofIndices_empty .f0 (Or.inr (Or.inr (Or.inr rfl))))
    (vecCR1Dual_entityDofIndices_empty .f0 (Or.inr (Or.inr (Or.inr rfl))))
  cases e₁ <;> cases e₂ <;> simp [triangleCell_entityDim, triangleEntityDim_v0,
    triangleEntityDim_v1, triangleEntityDim_v2, triangleEntityDim_e0, triangleEntityDim_e1,
    triangleEntityDim_e2, triangleEntityDim_f0] at hdim
  all_goals first
    | exact h1 0 0 | exact h1 0 1 | exact h1 0 2 | exact h1 1 0 | exact h1 1 1 | exact h1 1 2
    | exact h1 2 0 | exact h1 2 1 | exact h1 2 2 | exact es 0 0 | exact es 0 1 | exact es 0 2
    | exact es 1 0 | exact es 1 1 | exact es 1 2 | exact es 2 0 | exact es 2 1 | exact es 2 2
    | exact hf0

/-- `vecCR1TriangleElement` satisfies `SatisfiesEntityEquivalence` across equal-dimension
sub-entities under `contravariantPiolaEuclidean`. -/
theorem satisfiesEntityEquivalence_vecCR1Triangle :
    SatisfiesEntityEquivalence vecCR1TriangleElement contravariantPiolaEuclidean
      (fun e₁ e₂ ↦ triangleCell.entityDim e₁ = triangleCell.entityDim e₂) :=
  satisfiesGeometricEntityEquivalence_vecCR1Triangle.to_satisfiesEntityEquivalence

/-- Positive orientation-invariance witness: `vecCR1TriangleElement` satisfies
`SatisfiesOrientationInvariance` under `contravariantPiolaEuclidean`. -/
theorem satisfiesOrientationInvariance_vecCR1Triangle :
    SatisfiesOrientationInvariance vecCR1TriangleElement contravariantPiolaEuclidean := by
  let Goal (e : triangleCell.Entity) (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) : Prop :=
    Submodule.span ℝ (Set.range fun j : vecCR1Dual.entityDofIndices e ↦
      (triangleCell.entitySet e).domRestrict
        (contravariantPiolaEuclidean g (vecCR1Dual.basisFun j.1).1)) =
    Submodule.span ℝ (Set.range fun j : vecCR1Dual.entityDofIndices e ↦
      (triangleCell.entitySet e).domRestrict (vecCR1Dual.basisFun j.1).1)
  have empty_case : ∀ {e : triangleCell.Entity} (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)),
      vecCR1Dual.entityDofIndices e = ∅ → Goal e g := fun {e} _ h ↦ by
    have _ : IsEmpty (vecCR1Dual.entityDofIndices e) := ⟨fun ⟨_, hx⟩ ↦ by simp [h] at hx⟩
    dsimp only [Goal]; simp [Set.range_eq_empty]
  have edge_case : ∀ (k : Fin 3) (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)),
      g '' triangleCell.entitySet (edgeEnt k) = triangleCell.entitySet (edgeEnt k) →
      Goal (edgeEnt k) g := fun k g hg ↦ by
    dsimp only [Goal]
    have hcr : ∀ x ∈ triangleCell.entitySet (edgeEnt k), cr1Scalar k x = 1 := fun x hx ↦ by
      fin_cases k <;>
        (simp only [edgeEnt, triangleCell_entitySet] at hx; rcases hx with ⟨_, _, _⟩;
         dsimp [cr1Scalar]; linarith)
    have hsymm : ∀ x : triangleCell.entitySet (edgeEnt k),
        g.symm x.1 ∈ triangleCell.entitySet (edgeEnt k) := fun x ↦ by
      have hx' : x.1 ∈ g '' triangleCell.entitySet (edgeEnt k) := by rw [hg]; exact x.2
      rcases hx' with ⟨z, hz, hgz⟩; simpa [← hgz] using hz
    let lhsFn : vecCR1Dual.entityDofIndices (edgeEnt k) →
        triangleCell.entitySet (edgeEnt k) → EuclideanSpace ℝ (Fin 2) := fun j ↦
      (triangleCell.entitySet (edgeEnt k)).domRestrict
        (contravariantPiolaEuclidean g (vecCR1Dual.basisFun j.1).1)
    let rhsFn : vecCR1Dual.entityDofIndices (edgeEnt k) →
        triangleCell.entitySet (edgeEnt k) → EuclideanSpace ℝ (Fin 2) := fun j ↦
      (triangleCell.entitySet (edgeEnt k)).domRestrict (vecCR1Dual.basisFun j.1).1
    change Submodule.span ℝ (Set.range lhsFn) = Submodule.span ℝ (Set.range rhsFn)
    rw [← (edgeDofEquiv k).surjective.range_comp, ← (edgeDofEquiv k).surjective.range_comp]
    let Jdet := (LinearMap.toMatrix' g.linear.toLinearMap).det
    have hdet : Jdet ≠ 0 := det_toMatrix'_linear_ne_zero g
    let stdB : Fin 2 → Fin 2 → ℝ := fun b ↦ if b = 0 then ![1, 0] else ![0, 1]
    have hlhs : (lhsFn ∘ edgeDofEquiv k) =
        fun b _ ↦ WithLp.toLp 2 (Jdet⁻¹ • g.linear (stdB b)) := by
      ext b x c
      dsimp only [Function.comp_apply, lhsFn]
      rw [Set.domRestrict_apply, edgeDofEquiv, Equiv.coe_fn_mk, vecCR1_basisFun_eq,
        contravariantPiolaEuclidean_apply, vecCR1Basis_edgeDofIdx, hcr _ (hsymm x)]
      fin_cases b <;> rfl
    have hrhs : (rhsFn ∘ edgeDofEquiv k) = fun b _ ↦ WithLp.toLp 2 (stdB b) := by
      ext b x c
      dsimp only [Function.comp_apply, rhsFn]
      rw [Set.domRestrict_apply, edgeDofEquiv, Equiv.coe_fn_mk, vecCR1_basisFun_eq,
        vecCR1Basis_edgeDofIdx, hcr x.1 x.2]
      fin_cases b <;> rfl
    change Submodule.span ℝ (Set.range (lhsFn ∘ edgeDofEquiv k)) =
      Submodule.span ℝ (Set.range (rhsFn ∘ edgeDofEquiv k))
    rw [hlhs, hrhs]
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨b, rfl⟩ <;> dsimp only
    · let u := Jdet⁻¹ • g.linear (stdB b)
      rw [show (fun _ : triangleCell.entitySet (edgeEnt k) ↦ WithLp.toLp 2 u) =
          u 0 • (fun _ ↦ WithLp.toLp 2 (stdB 0)) + u 1 • (fun _ ↦ WithLp.toLp 2 (stdB 1)) by
        ext x c; fin_cases c <;> simp [stdB]]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · let v := g.linear.symm (stdB b)
      have hv : v 0 • stdB 0 + v 1 • stdB 1 = v := by ext idx; fin_cases idx <;> simp [stdB]
      have hlin := congrArg g.linear hv
      rw [map_add, map_smul, map_smul, LinearEquiv.apply_symm_apply] at hlin
      rw [show (fun _ : triangleCell.entitySet (edgeEnt k) ↦ WithLp.toLp 2 (stdB b)) =
          (Jdet * v 0) • (fun _ ↦ WithLp.toLp 2 (Jdet⁻¹ • g.linear (stdB 0))) +
            (Jdet * v 1) • (fun _ ↦ WithLp.toLp 2 (Jdet⁻¹ • g.linear (stdB 1))) by
        ext x c; have hc := congrFun hlin c
        simp only [Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
          smul_eq_mul] at hc ⊢
        calc (stdB b) c = v 0 * g.linear (stdB 0) c + v 1 * g.linear (stdB 1) c := hc.symm
          _ = Jdet * v 0 * (Jdet⁻¹ * g.linear (stdB 0) c) +
                Jdet * v 1 * (Jdet⁻¹ * g.linear (stdB 1) c) := by field_simp [hdet]]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  intro e g hg; change Goal e g; change TriangleEntity at e
  match e with
  | .e0 => exact edge_case 0 g hg
  | .e1 => exact edge_case 1 g hg
  | .e2 => exact edge_case 2 g hg
  | .v0 => exact empty_case g (vecCR1Dual_entityDofIndices_empty .v0 (Or.inl rfl))
  | .v1 => exact empty_case g (vecCR1Dual_entityDofIndices_empty .v1 (Or.inr (Or.inl rfl)))
  | .v2 =>
    exact empty_case g (vecCR1Dual_entityDofIndices_empty .v2 (Or.inr (Or.inr (Or.inl rfl))))
  | .f0 =>
    exact empty_case g (vecCR1Dual_entityDofIndices_empty .f0 (Or.inr (Or.inr (Or.inr rfl))))

/-! ### 2. Asymmetric Fortin–Soulie Counterexample to Entity Equivalence -/

private noncomputable def fsNode : Fin 6 → Fin 2 → ℝ
  | 0 => ![2 / 3, 1 / 3] | 1 => ![1 / 3, 2 / 3] | 2 => ![0, 1 / 3]
  | 3 => ![0, 2 / 3]     | 4 => ![1 / 2, 0]     | 5 => ![1 / 3, 1 / 3]

private def fsEntityOf : Fin 6 → TriangleEntity
  | 0 | 1 => .e0 | 2 | 3 => .e1 | 4 => .e2 | 5 => .f0

private def p2Gen : Fin 6 → (Fin 2 → ℝ) → ℝ
  | 0 => fun _ ↦ 1 | 1 => fun x ↦ x 0 | 2 => fun x ↦ x 1
  | 3 => fun x ↦ x 0 ^ 2 | 4 => fun x ↦ x 0 * x 1 | 5 => fun x ↦ x 1 ^ 2

private lemma span_p2Gen_eq : Submodule.span ℝ (Set.range p2Gen) = trianglePolySpace 2 := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · simpa [p2Gen] using monomial_mem_trianglePolySpace (p₀ := 0) (p₁ := 0) (k := 2) (by omega)
    · simpa [p2Gen] using monomial_mem_trianglePolySpace (p₀ := 1) (p₁ := 0) (k := 2) (by omega)
    · simpa [p2Gen] using monomial_mem_trianglePolySpace (p₀ := 0) (p₁ := 1) (k := 2) (by omega)
    · simpa [p2Gen] using monomial_mem_trianglePolySpace (p₀ := 2) (p₁ := 0) (k := 2) (by omega)
    · simpa [p2Gen] using monomial_mem_trianglePolySpace (p₀ := 1) (p₁ := 1) (k := 2) (by omega)
    · simpa [p2Gen] using monomial_mem_trianglePolySpace (p₀ := 0) (p₁ := 2) (k := 2) (by omega)
  · rw [trianglePolySpace_def, Submodule.span_le]; rintro _ ⟨p₀, p₁, hp, rfl⟩
    rcases (by omega : (p₀ = 0 ∧ p₁ = 0) ∨ (p₀ = 1 ∧ p₁ = 0) ∨ (p₀ = 0 ∧ p₁ = 1) ∨
        (p₀ = 2 ∧ p₁ = 0) ∨ (p₀ = 1 ∧ p₁ = 1) ∨ (p₀ = 0 ∧ p₁ = 2)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Submodule.subset_span ⟨0, by ext x; simp [p2Gen]⟩
    · exact Submodule.subset_span ⟨1, by ext x; simp [p2Gen]⟩
    · exact Submodule.subset_span ⟨2, by ext x; simp [p2Gen]⟩
    · exact Submodule.subset_span ⟨3, by ext x; simp [p2Gen]⟩
    · exact Submodule.subset_span ⟨4, by ext x; simp [p2Gen]⟩
    · exact Submodule.subset_span ⟨5, by ext x; simp [p2Gen]⟩

/-- Dual basis of `fortinSoulieAsymmetricTriangle` on `triangleCell` and `trianglePolySpace 2`. -/
noncomputable def fsDual : CiarletDualBasis triangleCell (trianglePolySpace 2) where
  dim := 6
  dofs i := (LinearMap.proj (fsNode i)).comp (trianglePolySpace 2).subtype
  evalBijective := by
    let T : trianglePolySpace 2 →ₗ[ℝ] (Fin 6 → ℝ) :=
      { toFun := fun p i ↦ p.1 (fsNode i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro p hp
      have hmem : p.1 ∈ Submodule.span ℝ (Set.range p2Gen) := span_p2Gen_eq.symm ▸ p.2
      obtain ⟨c, hpc⟩ : ∃ c : Fin 6 → ℝ, p.1 = ∑ j : Fin 6, c j • p2Gen j := by
        refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hmem
        · rintro _ ⟨k, rfl⟩; exact ⟨Pi.single k 1, by simp [Pi.single_apply]⟩
        · rintro _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
          exact ⟨c₁ + c₂, by simp [h₁, h₂, add_smul, Finset.sum_add_distrib]⟩
        · rintro a _ _ ⟨c₁, h₁⟩; exact ⟨a • c₁, by simp [h₁, mul_smul, Finset.smul_sum]⟩
      have hz : ∀ i : Fin 6, (∑ j : Fin 6, c j • p2Gen j) (fsNode i) = 0 := fun i ↦ by
        rw [← hpc]; exact congrFun (LinearMap.mem_ker.mp hp) i
      have h0 := hz 0; have h1 := hz 1; have h2 := hz 2
      have h3 := hz 3; have h4 := hz 4; have h5 := hz 5
      simp [Fin.sum_univ_six, p2Gen, fsNode] at h0 h1 h2 h3 h4 h5
      norm_num at h0 h1 h2 h3 h4 h5
      have z0 : c 0 = 0 := (by linarith); have z1 : c 1 = 0 := (by linarith)
      have z2 : c 2 = 0 := (by linarith); have z3 : c 3 = 0 := (by linarith)
      have z4 : c 4 = 0 := (by linarith); have z5 : c 5 = 0 := (by linarith)
      have hc : ∀ j : Fin 6, c j = 0 := fun j ↦ by fin_cases j <;> assumption
      exact Subtype.ext (hpc.trans (Finset.sum_eq_zero fun j _ ↦ by rw [hc j, zero_smul]))
    have hdim : Module.finrank ℝ (trianglePolySpace 2) = Module.finrank ℝ (Fin 6 → ℝ) := by
      rw [show Module.finrank ℝ (trianglePolySpace 2) = 6 from
        finrank_completePolySpace .triangle 2, Module.finrank_fin_fun]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  entityOf := fsEntityOf
  dof_local i p q heq := by
    have hpq : ∀ x ∈ triangleCell.entitySet (fsEntityOf i), p.1 x = q.1 x := fun _ hx ↦ heq hx
    fin_cases i <;>
      dsimp only [LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_subtype, fsNode]
    · exact hpq _ (mem_triangleEntitySet_e0.mpr (by norm_num))
    · exact hpq _ (mem_triangleEntitySet_e0.mpr (by norm_num))
    · exact hpq _ (mem_triangleEntitySet_e1.mpr (by norm_num))
    · exact hpq _ (mem_triangleEntitySet_e1.mpr (by norm_num))
    · exact hpq _ (mem_triangleEntitySet_e2.mpr (by norm_num))
    · exact hpq _ (mem_triangleEntitySet_f0.mpr (mem_refTriangle_iff.mpr (by norm_num)))

/-- Asymmetric Fortin–Soulie-type quadratic Ciarlet finite element on `triangleCell` and
`trianglePolySpace 2` (`2` DOFs on `e0` and `e1`, `1` DOF on `e2`, `1` DOF on `f0`). -/
@[expose] noncomputable def fortinSoulieAsymmetricTriangle : CiarletElement 2 ℝ :=
  { cell := triangleCell, space := trianglePolySpace 2, dual := fsDual }

/-- `fortinSoulieAsymmetricTriangle` refutes `SatisfiesEntityEquivalence` for every pushforward
with respect to sub-entity dimension. -/
theorem not_satisfiesEntityEquivalence_fortinSoulie :
    ∀ pushforward, ¬ SatisfiesEntityEquivalence fortinSoulieAsymmetricTriangle pushforward
      (fun e₁ e₂ ↦ triangleCell.entityDim e₁ = triangleCell.entityDim e₂) := by
  intro pushforward h
  rcases h (.e0 : triangleCell.Entity) (.e2 : triangleCell.Entity) rfl with ⟨eqv, _, _⟩
  have hcard : Fintype.card (fsDual.entityDofIndices (.e0 : triangleCell.Entity)) =
      Fintype.card (fsDual.entityDofIndices (.e2 : triangleCell.Entity)) := Fintype.card_congr eqv
  have hdim : fsDual.dim = 6 := rfl
  have hmem : ∀ (e : TriangleEntity) (i : Fin fsDual.dim),
      i ∈ fsDual.entityDofIndices (e : triangleCell.Entity) ↔ fsEntityOf (Fin.cast hdim i) = e :=
    fun _ _ ↦ CiarletDualBasis.mem_entityDofIndices_iff _
  have he0 : fsDual.entityDofIndices (.e0 : triangleCell.Entity) =
      {Fin.cast hdim.symm 0, Fin.cast hdim.symm 1} := by
    ext i; rw [hmem]; obtain ⟨y, hy⟩ : ∃ y : Fin 6, Fin.cast hdim i = y := ⟨_, rfl⟩
    have hx : i.1 = y.1 := congrArg Fin.val hy
    rw [hy]; fin_cases y <;> simp [fsEntityOf, Fin.ext_iff, hx]
  have he2 : fsDual.entityDofIndices (.e2 : triangleCell.Entity) = {Fin.cast hdim.symm 4} := by
    ext i; rw [hmem]; obtain ⟨y, hy⟩ : ∃ y : Fin 6, Fin.cast hdim i = y := ⟨_, rfl⟩
    have hx : i.1 = y.1 := congrArg Fin.val hy
    rw [hy]; fin_cases y <;> simp [fsEntityOf, Fin.ext_iff, hx]
  rw [Fintype.card_coe, Fintype.card_coe, he0, he2,
    Finset.card_pair (by intro hk; have hv := congrArg Fin.val hk; simp at hv),
    Finset.card_singleton] at hcard
  omega

end SymmetryAssumptionWitnesses

end Papers.arxiv_2506_20188
