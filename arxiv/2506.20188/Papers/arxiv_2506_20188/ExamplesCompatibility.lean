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

public import Papers.arxiv_2506_20188.ExamplesAssumptions

/-!
# Orientation Invariance of `RT_1` and Incompatibility of `RT_1` with Vector `CR_1`

This module formalizes symmetry, equivalence, and compatibility results on `triangleCell` under
standard Lean axioms: `rt1PointElement` satisfies `SatisfiesCellOrientationInvariance` (while
refuting ambient-unconstrained `SatisfiesOrientationInvariance`) under
`contravariantPiolaEuclidean`, `rt1PointElement` and `rt1IntegralElement` have equivalent edge
functional sets (`AreEquivalentFunctionalSets`) despite differing uncontrolled tangential traces,
and `rt1PointElement` and `vecCR1TriangleElement` are incompatible (`¬ AreCompatibleElements`)
along edges under `contravariantPiolaEuclidean` and sub-entity dimension matching.

## Main declarations

* `Papers.arxiv_2506_20188.contravariantPiolaEuclidean_mem_rt1TriangleSpace`
* `Papers.arxiv_2506_20188.satisfiesOrientationInvariance_rt1Point`
* `Papers.arxiv_2506_20188.not_satisfiesOrientationInvariance_rt1Point`
* `Papers.arxiv_2506_20188.areEquivalentFunctionalSets_rt1Point_rt1Integral_e2`
* `Papers.arxiv_2506_20188.not_areCompatibleElements_rt1Point_vecCR1`

## Source correspondence

* `main.tex` (`arXiv:2506.20188`):
  * Assumption 2 (orientation invariance, lines 523–539):
    `contravariantPiolaEuclidean_mem_rt1TriangleSpace`, `satisfiesOrientationInvariance_rt1Point`,
    `not_satisfiesOrientationInvariance_rt1Point`.
  * Definition 5 (equivalent sets of functionals, lines 433–442):
    `areEquivalentFunctionalSets_rt1Point_rt1Integral_e2`.
  * Definition 7 (compatible elements, lines 898–907):
    `not_areCompatibleElements_rt1Point_vecCR1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement
open scoped InnerProductSpace Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. Affine Contravariant Piola Invariance of `rt1TriangleSpace` -/

section RaviartThomasOrientationInvariance

private lemma fin2_eq (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp
private lemma fin3_eq (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

private lemma mem_rt1TriangleSpace_of_coeffs (a₀ b₀ c₀ a₁ b₁ c₁ d₀ d₁ : ℝ) :
    (fun y : Fin 2 → ℝ ↦ vec2
      (a₀ + b₀ * y 0 + c₀ * y 1 + d₀ * y 0 ^ 2 + d₁ * (y 0 * y 1))
      (a₁ + b₁ * y 0 + c₁ * y 1 + d₀ * (y 0 * y 1) + d₁ * y 1 ^ 2)) ∈ rt1TriangleSpace := by
  rw [show (fun y : Fin 2 → ℝ ↦ vec2
        (a₀ + b₀ * y 0 + c₀ * y 1 + d₀ * y 0 ^ 2 + d₁ * (y 0 * y 1))
        (a₁ + b₁ * y 0 + c₁ * y 1 + d₀ * (y 0 * y 1) + d₁ * y 1 ^ 2)) =
      a₀ • rt1Gen 0 + b₀ • rt1Gen 1 + c₀ • rt1Gen 2 + a₁ • rt1Gen 3 +
        b₁ • rt1Gen 4 + c₁ • rt1Gen 5 + d₀ • rt1Gen 6 + d₁ • rt1Gen 7 by
    ext y j; rcases fin2_eq j with rfl | rfl <;> simp [rt1Gen_0, rt1Gen_1, rt1Gen_2, rt1Gen_3,
      rt1Gen_4, rt1Gen_5, rt1Gen_6, rt1Gen_7, vec2_def], rt1TriangleSpace_def]
  iterate 7 refine Submodule.add_mem _ ?_ ?_
  all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The contravariant Piola pushforward of any affine automorphism maps `rt1TriangleSpace` into
itself. -/
theorem contravariantPiolaEuclidean_mem_rt1TriangleSpace
    (Φ : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
    {v : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)} (hv : v ∈ rt1TriangleSpace) :
    contravariantPiolaEuclidean Φ v ∈ rt1TriangleSpace := by
  rw [rt1TriangleSpace_def] at hv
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
  have h0 : ∀ y : Fin 2 → ℝ, Φ.symm y = Φ.linear.symm y + Φ.symm 0 := fun y ↦ by
    simpa [vadd_eq_add, add_comm] using Φ.symm.map_vadd 0 y
  have hlin_symm : ∀ y : Fin 2 → ℝ, Φ.linear (Φ.symm y) = y + Φ.linear (Φ.symm 0) := fun y ↦ by
    rw [h0, map_add, LinearEquiv.apply_symm_apply]
  have hsymm_lin : ∀ (m : Fin 2) (y : Fin 2 → ℝ), Φ.symm y m = Φ.symm 0 m +
      (Φ.linear.symm ![1, 0] m) * y 0 + (Φ.linear.symm ![0, 1] m) * y 1 := fun m y ↦ by
    have hy : y = y 0 • ![1, 0] + y 1 • ![0, 1] := by
      ext j; rcases fin2_eq j with rfl | rfl <;> simp
    rw [h0]; conv_lhs => rw [hy, map_add, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have haff : ∀ a₀ b₀ c₀ a₁ b₁ c₁ : ℝ, contravariantPiolaEuclidean Φ (fun x ↦
      vec2 (a₀ + b₀ * x 0 + c₀ * x 1) (a₁ + b₁ * x 0 + c₁ * x 1)) ∈ rt1TriangleSpace := by
    intro a₀ b₀ c₀ a₁ b₁ c₁
    let g := contravariantPiolaEuclidean Φ
      (fun x ↦ vec2 (a₀ + b₀ * x 0 + c₀ * x 1) (a₁ + b₁ * x 0 + c₁ * x 1))
    change g ∈ _
    rw [show g = fun y ↦ vec2
        (g 0 0 + (g ![1, 0] 0 - g 0 0) * y 0 + (g ![0, 1] 0 - g 0 0) * y 1 +
          0 * y 0 ^ 2 + 0 * (y 0 * y 1))
        (g 0 1 + (g ![1, 0] 1 - g 0 1) * y 0 + (g ![0, 1] 1 - g 0 1) * y 1 +
          0 * (y 0 * y 1) + 0 * y 1 ^ 2) by
      ext y j; rcases fin2_eq j with rfl | rfl <;>
        (simp only [g, contravariantPiolaEuclidean_apply, WithLp.ofLp_toLp, Pi.smul_apply,
          smul_eq_mul, hlin]; rw [hsymm y, hsymm ![1, 0], hsymm ![0, 1]]
         simp only [vec2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, WithLp.ofLp_toLp]
         ring)]
    exact mem_rt1TriangleSpace_of_coeffs _ _ _ _ _ _ 0 0
  by_cases hk : k.1 < 6
  · fin_cases k <;> try contradiction
    · convert haff 1 0 0 0 0 0 using 2; ext x; simp [rt1Gen_0]
    · convert haff 0 1 0 0 0 0 using 2; ext x; simp [rt1Gen_1]
    · convert haff 0 0 1 0 0 0 using 2; ext x; simp [rt1Gen_2]
    · convert haff 0 0 0 1 0 0 using 2; ext x; simp [rt1Gen_3]
    · convert haff 0 0 0 0 1 0 using 2; ext x; simp [rt1Gen_4]
    · convert haff 0 0 0 0 0 1 using 2; ext x; simp [rt1Gen_5]
  · let v₀ := Φ.linear (Φ.symm 0); let d := A.det⁻¹; let sy := Φ.linear.symm
    have hquad : ∀ (m : Fin 2), (∀ x : Fin 2 → ℝ, (rt1Gen k x).ofLp = x m • x) →
        contravariantPiolaEuclidean Φ (rt1Gen k) ∈ rt1TriangleSpace := fun m hgen ↦ by
      rw [show contravariantPiolaEuclidean Φ (rt1Gen k) = fun y ↦ vec2
          ((d * Φ.symm 0 m * v₀ 0) + (d * Φ.symm 0 m + d * sy ![1, 0] m * v₀ 0) * y 0 +
            (d * sy ![0, 1] m * v₀ 0) * y 1 + (d * sy ![1, 0] m) * y 0 ^ 2 +
            (d * sy ![0, 1] m) * (y 0 * y 1))
          ((d * Φ.symm 0 m * v₀ 1) + (d * sy ![1, 0] m * v₀ 1) * y 0 +
            (d * Φ.symm 0 m + d * sy ![0, 1] m * v₀ 1) * y 1 +
            (d * sy ![1, 0] m) * (y 0 * y 1) + (d * sy ![0, 1] m) * y 1 ^ 2) by
        ext y j; change (contravariantPiolaEuclidean Φ (rt1Gen k) y) j = _
        rw [contravariantPiolaEuclidean_apply]
        change (d • Φ.linear ((rt1Gen k (Φ.symm y)).ofLp)) j = _
        rw [hgen (Φ.symm y), map_smul, hlin_symm y]; have hcoord := hsymm_lin m y
        rcases fin2_eq j with rfl | rfl <;>
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, vec2_apply_zero, vec2_apply_one,
            hcoord, v₀, sy] <;> ring]
      exact mem_rt1TriangleSpace_of_coeffs _ _ _ _ _ _ _ _
    rcases (by omega : k.1 = 6 ∨ k.1 = 7) with h6 | h7
    · obtain rfl : k = 6 := Fin.ext h6
      exact hquad 0 fun x ↦ by ext j; fin_cases j <;> simp [rt1Gen_6, vec2_def, sq]
    · obtain rfl : k = 7 := Fin.ext h7
      exact hquad 1 fun x ↦ by ext j; fin_cases j <;> simp [rt1Gen_7, vec2_def, sq, mul_comm]

/-! ### 2. Reference Triangle Geometry, Extreme Vertices, and Edge Normal Vanishing -/

private def triVert : Fin 3 → (Fin 2 → ℝ) | 0 => ![0, 0] | 1 => ![1, 0] | 2 => ![0, 1]
private def triEdgeEnt : Fin 3 → TriangleEntity | 0 => .e0 | 1 => .e1 | 2 => .e2
private def triEdgeU : Fin 3 → (Fin 2 → ℝ) | 0 => ![1, 0] | 1 => ![0, 0] | 2 => ![0, 0]
private def triEdgeW : Fin 3 → (Fin 2 → ℝ) | 0 => ![0, 1] | 1 => ![0, 1] | 2 => ![1, 0]
private def triEdgeN : Fin 3 → (Fin 2 → ℝ) | 0 => ![1, 1] | 1 => ![-1, 0] | 2 => ![0, -1]

private lemma mem_triEdge_iff (k : Fin 3) (x : Fin 2 → ℝ) :
    x ∈ triangleCell.entitySet (triEdgeEnt k) ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • triEdgeU k + t • triEdgeW k := by
  constructor <;> intro hx
  · rcases fin3_eq k with rfl | rfl | rfl <;> simp only [triEdgeEnt, triangleCell_entitySet,
      mem_triangleEntitySet_e0, mem_triangleEntitySet_e1, mem_triangleEntitySet_e2] at hx
    · exact ⟨x 1, hx.2.1, by linarith,
        by ext i; rcases fin2_eq i with rfl | rfl <;> simp [triEdgeU, triEdgeW]; linarith⟩
    · exact ⟨x 1, hx.2.1, hx.2.2,
        by ext i; rcases fin2_eq i with rfl | rfl <;> simp [triEdgeU, triEdgeW, hx.1]⟩
    · exact ⟨x 0, hx.1, hx.2.1,
        by ext i; rcases fin2_eq i with rfl | rfl <;> simp [triEdgeU, triEdgeW, hx.2.2]⟩
  · rcases hx with ⟨t, ht0, ht1, rfl⟩
    rcases fin3_eq k with rfl | rfl | rfl <;> simp only [triEdgeEnt, triEdgeU, triEdgeW,
      triangleCell_entitySet, mem_triangleEntitySet_e0, mem_triangleEntitySet_e1,
      mem_triangleEntitySet_e2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      exact ⟨by linarith, by linarith, by linarith⟩

private lemma triEdge_ortho (k : Fin 3) :
    (triEdgeW k - triEdgeU k) ⬝ᵥ triEdgeN k = 0 ∧
      triEdgeW k - triEdgeU k ≠ 0 ∧ triEdgeN k ≠ 0 := by
  rcases fin3_eq k with rfl | rfl | rfl <;> refine ⟨by simp [triEdgeU, triEdgeW, triEdgeN,
      dotProduct, Fin.sum_univ_two],
    fun h ↦ absurd (congrArg (fun f : Fin 2 → ℝ ↦ (f 0, f 1)) h)
      (by norm_num [triEdgeU, triEdgeW]),
    fun h ↦ absurd (congrArg (fun f : Fin 2 → ℝ ↦ (f 0, f 1)) h) (by norm_num [triEdgeN])⟩

private lemma image_symm_of_image_eq {A B : Set (Fin 2 → ℝ)} {g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)}
    (h : g '' A = B) : g.symm '' B = A := by rw [← h, ← Set.image_comp]; simp

private lemma affineEquiv_apply_eq_linear_add_zero (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
    (x : Fin 2 → ℝ) : g x = g.linear x + g 0 := by
  simpa [vadd_eq_add, add_comm] using g.toAffineMap.map_vadd 0 x

private lemma affineEquiv_map_affineComb₂ (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) {a b : ℝ}
    (hab : a + b = 1) (x y : Fin 2 → ℝ) : g (a • x + b • y) = a • g x + b • g y := by
  rw [affineEquiv_apply_eq_linear_add_zero, affineEquiv_apply_eq_linear_add_zero g x,
    affineEquiv_apply_eq_linear_add_zero g y]
  ext i; simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (g 0 i) * hab.symm

private lemma affineEquiv_symm_mid {g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)} {S : Set (Fin 2 → ℝ)}
    (hS : g.symm '' S = S) {a y w : Fin 2 → ℝ} (hy : g a = y)
    (hp : y + w ∈ S) (hm : y - w ∈ S) : a + g.symm.linear w ∈ S ∧ a - g.symm.linear w ∈ S := by
  have hp' : g.symm (y + w) ∈ S := hS ▸ ⟨y + w, hp, rfl⟩
  have hm' : g.symm (y - w) ∈ S := hS ▸ ⟨y - w, hm, rfl⟩
  refine ⟨?_, ?_⟩
  · rwa [affineEquiv_apply_eq_linear_add_zero g.symm (y + w), map_add,
      add_comm (g.symm.linear y), add_assoc, ← affineEquiv_apply_eq_linear_add_zero g.symm y,
      ← hy, g.symm_apply_apply, add_comm] at hp'
  · rwa [affineEquiv_apply_eq_linear_add_zero g.symm (y - w), map_sub, sub_add_eq_add_sub,
      ← affineEquiv_apply_eq_linear_add_zero g.symm y, ← hy, g.symm_apply_apply] at hm'

private lemma affine_refTriangle_maps_vert {g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)}
    (hg : g '' refTriangle = refTriangle) (a : Fin 3) :
    ∃ b : Fin 3, g (triVert a) = triVert b := by
  set y := g (triVert a)
  have ha : triVert a ∈ refTriangle := by fin_cases a <;> simp [triVert, mem_refTriangle_iff]
  rcases mem_refTriangle_iff.mp (hg ▸ ⟨triVert a, ha, rfl⟩ : y ∈ refTriangle) with ⟨hy0, hy1, hys⟩
  have hsymm := image_symm_of_image_eq hg
  have hpt : ∀ w : Fin 2 → ℝ, w ≠ 0 →
      0 ≤ y 0 + w 0 → 0 ≤ y 1 + w 1 → y 0 + w 0 + (y 1 + w 1) ≤ 1 →
      0 ≤ y 0 - w 0 → 0 ≤ y 1 - w 1 → y 0 - w 0 + (y 1 - w 1) ≤ 1 → False :=
    fun w hw h0p h1p hsp h0m h1m hsm ↦ by
      obtain ⟨hp, hm⟩ := affineEquiv_symm_mid hsymm (rfl : g (triVert a) = y)
        (mem_refTriangle_iff.mpr ⟨h0p, h1p, hsp⟩) (mem_refTriangle_iff.mpr ⟨h0m, h1m, hsm⟩)
      rcases mem_refTriangle_iff.mp hp with ⟨hp0, hp1, hps⟩
      rcases mem_refTriangle_iff.mp hm with ⟨hm0, hm1, hms⟩
      exact hw (g.symm.linear.injective ((by
        ext i; fin_cases a <;> simp only [triVert, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hp0 hp1 hps hm0 hm1 hms ⊢ <;>
          rcases fin2_eq i with rfl | rfl <;> linarith : g.symm.linear w = 0).trans
        (map_zero _).symm))
  by_cases hz0 : y 0 = 0
  · by_cases hz1 : y 1 = 0
    · exact ⟨0, by ext i; rcases fin2_eq i with rfl | rfl <;> simp [triVert, hz0, hz1]⟩
    · by_cases hs1 : y 1 = 1
      · exact ⟨2, by ext i; rcases fin2_eq i with rfl | rfl <;> simp [triVert, hz0, hs1]⟩
      · set ε := min (y 1) (1 - y 1)
        have hε : 0 < ε := lt_min (lt_of_le_of_ne hy1 (Ne.symm hz1))
          (sub_pos.mpr (lt_of_le_of_ne (by linarith) hs1))
        have hl := min_le_left (y 1) (1 - y 1); have hr := min_le_right (y 1) (1 - y 1)
        exact False.elim (hpt ![0, ε] (fun h ↦ hε.ne' (congrFun h 1)) (by simp [hz0])
          (by simp; linarith) (by simp [hz0]; linarith) (by simp [hz0])
          (by simp; linarith) (by simp [hz0]; linarith))
  · by_cases hz1 : y 1 = 0
    · by_cases hs0 : y 0 = 1
      · exact ⟨1, by ext i; rcases fin2_eq i with rfl | rfl <;> simp [triVert, hs0, hz1]⟩
      · set ε := min (y 0) (1 - y 0)
        have hε : 0 < ε := lt_min (lt_of_le_of_ne hy0 (Ne.symm hz0))
          (sub_pos.mpr (lt_of_le_of_ne (by linarith) hs0))
        have hl := min_le_left (y 0) (1 - y 0); have hr := min_le_right (y 0) (1 - y 0)
        exact False.elim (hpt ![ε, 0] (fun h ↦ hε.ne' (congrFun h 0)) (by simp; linarith)
          (by simp [hz1]) (by simp [hz1]; linarith) (by simp; linarith)
          (by simp [hz1]) (by simp [hz1]; linarith))
    · set ε := min (y 0) (y 1)
      have hε : 0 < ε :=
        lt_min (lt_of_le_of_ne hy0 (Ne.symm hz0)) (lt_of_le_of_ne hy1 (Ne.symm hz1))
      have hl := min_le_left (y 0) (y 1); have hr := min_le_right (y 0) (y 1)
      exact False.elim (hpt ![ε, -ε] (fun h ↦ hε.ne' (congrFun h 0)) (by simp; linarith)
        (by simp; linarith) (by simp; linarith) (by simp; linarith)
        (by simp; linarith) (by simp; linarith))

private lemma affine_refTriangle_perm {g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)}
    (hg : g '' refTriangle = refTriangle) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ a : Fin 3, g (triVert a) = triVert (τ a) := by
  let f : Fin 3 → Fin 3 := fun a ↦ Classical.choose (affine_refTriangle_maps_vert hg a)
  have hf : ∀ a, g (triVert a) = triVert (f a) :=
    fun a ↦ Classical.choose_spec (affine_refTriangle_maps_vert hg a)
  have hinj : Function.Injective f := fun a₁ a₂ h ↦ by
    have hv : triVert a₁ = triVert a₂ := g.injective ((hf a₁).trans (h ▸ (hf a₂).symm))
    have hc : triVert a₁ 0 = triVert a₂ 0 ∧ triVert a₁ 1 = triVert a₂ 1 :=
      ⟨congrFun hv 0, congrFun hv 1⟩
    fin_cases a₁ <;> fin_cases a₂ <;> first | rfl | norm_num [triVert] at hc
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

private lemma affine_refTriangle_fix_barycenter {g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)}
    (hg : g '' refTriangle = refTriangle) : g ![1 / 3, 1 / 3] = ![1 / 3, 1 / 3] := by
  obtain ⟨τ, hτ⟩ := affine_refTriangle_perm hg
  have hmid : (![1 / 3, 1 / 3] : Fin 2 → ℝ) = (1 / 3 : ℝ) • triVert 0 +
      (2 / 3 : ℝ) • ((1 / 2 : ℝ) • triVert 1 + (1 / 2 : ℝ) • triVert 2) := by
    ext i; rcases fin2_eq i with rfl | rfl <;> norm_num [triVert]
  rw [hmid, affineEquiv_map_affineComb₂ g (by norm_num),
    affineEquiv_map_affineComb₂ g (by norm_num), hτ 0, hτ 1, hτ 2,
    show (1 / 3 : ℝ) • triVert (τ 0) + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • triVert (τ 1) +
        (1 / 2 : ℝ) • triVert (τ 2)) = ∑ a : Fin 3, (1 / 3 : ℝ) • triVert (τ a) by
      ext i; simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
    Equiv.sum_comp τ (fun a ↦ (1 / 3 : ℝ) • triVert a)]
  ext i; rcases fin2_eq i with rfl | rfl <;> norm_num [Fin.sum_univ_three, triVert]

private lemma affine_refTriangle_edge_image {g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)}
    (hg : g '' refTriangle = refTriangle) (k : Fin 3) :
    ∃ k' : Fin 3,
      ((g (triEdgeU k) = triEdgeU k' ∧ g (triEdgeW k) = triEdgeW k') ∨
        (g (triEdgeU k) = triEdgeW k' ∧ g (triEdgeW k) = triEdgeU k')) ∧
      ∀ x ∈ triangleCell.entitySet (triEdgeEnt k),
        g x ∈ triangleCell.entitySet (triEdgeEnt k') := by
  obtain ⟨τ, hτ⟩ := affine_refTriangle_perm hg
  have hpair : ∀ k : Fin 3, ∃ a b : Fin 3, a ≠ b ∧ triEdgeU k = triVert a ∧
      triEdgeW k = triVert b
    | 0 => ⟨1, 2, by decide, rfl, rfl⟩ | 1 => ⟨0, 2, by decide, rfl, rfl⟩
    | 2 => ⟨0, 1, by decide, rfl, rfl⟩
  obtain ⟨a, b, hab, hu, hw⟩ := hpair k
  have hedge : ∀ u w : Fin 3, u ≠ w → ∃ k' : Fin 3,
      (triVert u = triEdgeU k' ∧ triVert w = triEdgeW k') ∨
        (triVert u = triEdgeW k' ∧ triVert w = triEdgeU k')
    | 1, 2, _ => ⟨0, .inl ⟨rfl, rfl⟩⟩ | 2, 1, _ => ⟨0, .inr ⟨rfl, rfl⟩⟩
    | 0, 2, _ => ⟨1, .inl ⟨rfl, rfl⟩⟩ | 2, 0, _ => ⟨1, .inr ⟨rfl, rfl⟩⟩
    | 0, 1, _ => ⟨2, .inl ⟨rfl, rfl⟩⟩ | 1, 0, _ => ⟨2, .inr ⟨rfl, rfl⟩⟩
    | 0, 0, h | 1, 1, h | 2, 2, h => absurd rfl h
  obtain ⟨k', hor⟩ := hedge (τ a) (τ b) fun h ↦ hab (τ.injective h)
  have huw : (g (triEdgeU k) = triEdgeU k' ∧ g (triEdgeW k) = triEdgeW k') ∨
      (g (triEdgeU k) = triEdgeW k' ∧ g (triEdgeW k) = triEdgeU k') := by
    rw [hu, hw, hτ a, hτ b]; exact hor
  refine ⟨k', huw, fun x hx ↦ ?_⟩
  rcases (mem_triEdge_iff k x).mp hx with ⟨t, ht0, ht1, rfl⟩
  rw [affineEquiv_map_affineComb₂ g (by ring)]
  rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (mem_triEdge_iff k' _).mpr ⟨t, ht0, ht1, by rw [h1, h2]⟩
  · refine (mem_triEdge_iff k' _).mpr ⟨1 - t, by linarith, by linarith, ?_⟩
    rw [h1, h2]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma rt1_edge_normal_affine (k : Fin 3)
    {q : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)} (hq : q ∈ rt1TriangleSpace) :
    ∃ α β : ℝ, ∀ t : ℝ,
      (q ((1 - t) • triEdgeU k + t • triEdgeW k)).ofLp ⬝ᵥ triEdgeN k = α + β * t := by
  rw [rt1TriangleSpace_def] at hq
  refine Submodule.span_induction ?_ ⟨0, 0, fun _ ↦ by simp⟩
    (fun _ _ _ _ ⟨α₁, β₁, h₁⟩ ⟨α₂, β₂, h₂⟩ ↦ ⟨α₁ + α₂, β₁ + β₂, fun t ↦ by
      simp only [Pi.add_apply, WithLp.ofLp_add, add_dotProduct]; rw [h₁ t, h₂ t]; ring⟩)
    (fun c _ _ ⟨α, β, h⟩ ↦ ⟨c * α, c * β, fun t ↦ by
      simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]; rw [h t]; ring⟩)
    hq
  rintro _ ⟨i, rfl⟩
  refine ⟨(rt1Gen i (triEdgeU k)).ofLp ⬝ᵥ triEdgeN k,
    (rt1Gen i (triEdgeW k)).ofLp ⬝ᵥ triEdgeN k - (rt1Gen i (triEdgeU k)).ofLp ⬝ᵥ triEdgeN k,
    fun t ↦ ?_⟩
  fin_cases k <;> fin_cases i <;>
    simp [rt1Gen_0, rt1Gen_1, rt1Gen_2, rt1Gen_3, rt1Gen_4, rt1Gen_5, rt1Gen_6, rt1Gen_7,
      triEdgeU, triEdgeW, triEdgeN, dotProduct, Fin.sum_univ_two, vec2_def] <;> ring

private lemma rt1_edge_nodes (k : Fin 3) (q : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :
    ((1 - (1 / 3 : ℝ)) • triEdgeU k + (1 / 3 : ℝ) • triEdgeW k ∈
        triangleCell.entitySet (triEdgeEnt k) ∧
      (1 - (2 / 3 : ℝ)) • triEdgeU k + (2 / 3 : ℝ) • triEdgeW k ∈
        triangleCell.entitySet (triEdgeEnt k)) ∧
    ((q ((1 - (1 / 3 : ℝ)) • triEdgeU k + (1 / 3 : ℝ) • triEdgeW k)).ofLp ⬝ᵥ triEdgeN k =
        rt1PointDofFun ⟨2 * k.1, by omega⟩ q ∧
      (q ((1 - (2 / 3 : ℝ)) • triEdgeU k + (2 / 3 : ℝ) • triEdgeW k)).ofLp ⬝ᵥ triEdgeN k =
        rt1PointDofFun ⟨2 * k.1 + 1, by omega⟩ q) := by
  refine ⟨⟨(mem_triEdge_iff k _).mpr ⟨1 / 3, by norm_num, by norm_num, rfl⟩,
    (mem_triEdge_iff k _).mpr ⟨2 / 3, by norm_num, by norm_num, rfl⟩⟩, ?_⟩
  have heq : ∀ (t : ℝ) (p : Fin 2 → ℝ),
      (∀ i : Fin 2, ((1 - t) • triEdgeU k + t • triEdgeW k) i = p i) →
      (1 - t) • triEdgeU k + t • triEdgeW k = p := fun _ _ ↦ funext
  rcases fin3_eq k with rfl | rfl | rfl
  · rw [heq (1 / 3) ![2 / 3, 1 / 3] (fun i ↦ by fin_cases i <;> norm_num [triEdgeU, triEdgeW]),
      heq (2 / 3) ![1 / 3, 2 / 3] (fun i ↦ by fin_cases i <;> norm_num [triEdgeU, triEdgeW])]
    exact ⟨by simp [rt1PointDofFun_0, triEdgeN, dotProduct, Fin.sum_univ_two],
      by simp [rt1PointDofFun_1, triEdgeN, dotProduct, Fin.sum_univ_two]⟩
  · rw [heq (1 / 3) ![0, 1 / 3] (fun i ↦ by fin_cases i <;> norm_num [triEdgeU, triEdgeW]),
      heq (2 / 3) ![0, 2 / 3] (fun i ↦ by fin_cases i <;> norm_num [triEdgeU, triEdgeW])]
    exact ⟨by simp [rt1PointDofFun_2, triEdgeN, dotProduct, Fin.sum_univ_two],
      by simp [rt1PointDofFun_3, triEdgeN, dotProduct, Fin.sum_univ_two]⟩
  · rw [heq (1 / 3) ![1 / 3, 0] (fun i ↦ by fin_cases i <;> norm_num [triEdgeU, triEdgeW]),
      heq (2 / 3) ![2 / 3, 0] (fun i ↦ by fin_cases i <;> norm_num [triEdgeU, triEdgeW])]
    exact ⟨by simp [rt1PointDofFun_4, triEdgeN, dotProduct, Fin.sum_univ_two],
      by simp [rt1PointDofFun_5, triEdgeN, dotProduct, Fin.sum_univ_two]⟩

private lemma rt1_edge_normal_eq_zero (k : Fin 3)
    {q : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)} (hq : q ∈ rt1TriangleSpace)
    (hd0 : rt1PointDofFun ⟨2 * k.1, by omega⟩ q = 0)
    (hd1 : rt1PointDofFun ⟨2 * k.1 + 1, by omega⟩ q = 0) :
    ∀ x ∈ triangleCell.entitySet (triEdgeEnt k), (q x).ofLp ⬝ᵥ triEdgeN k = 0 := by
  obtain ⟨α, β, haff⟩ := rt1_edge_normal_affine k hq
  obtain ⟨_, hp0, hp1⟩ := rt1_edge_nodes k q
  have h13 := haff (1 / 3); have h23 := haff (2 / 3)
  rw [hp0, hd0] at h13; rw [hp1, hd1] at h23
  have hα : α = 0 := by linarith
  have hβ : β = 0 := by linarith
  intro x hx; rcases (mem_triEdge_iff k x).mp hx with ⟨t, _, _, rfl⟩
  rw [haff t, hα, hβ]; ring

/-! ### 3. Positive Orientation Invariance Witness for `rt1PointElement` -/

private lemma ortho_prop_fin2 {t n z : Fin 2 → ℝ} (ht : t ≠ 0) (hn : n ≠ 0)
    (htn : t ⬝ᵥ n = 0) (htz : t ⬝ᵥ z = 0) : ∃ c : ℝ, z = c • n := by
  have hti : ∃ i : Fin 2, t i ≠ 0 := by by_contra h; push Not at h; exact ht (funext h)
  simp only [dotProduct, Fin.sum_univ_two] at htn htz
  have hdet : z 0 * n 1 - z 1 * n 0 = 0 := by
    rcases hti with ⟨i, hi⟩; rcases fin2_eq i with rfl | rfl
    · exact mul_left_cancel₀ hi (by linear_combination n 1 * htz - z 1 * htn)
    · exact mul_left_cancel₀ hi (by linear_combination z 0 * htn - n 0 * htz)
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, n j ≠ 0 := by by_contra h; push Not at h; exact hn (funext h)
  refine ⟨z j / n j, by
    ext c; rcases fin2_eq j with rfl | rfl <;> rcases fin2_eq c with rfl | rfl <;>
      simp only [Pi.smul_apply, smul_eq_mul] <;> field_simp [hj] <;> linarith⟩

private lemma contravariantPiolaEuclidean_edge_normal
    (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) (hg : g '' refTriangle = refTriangle) (k : Fin 3) :
    ∃ (k' : Fin 3) (c : ℝ),
      (∀ x ∈ triangleCell.entitySet (triEdgeEnt k),
        g.symm x ∈ triangleCell.entitySet (triEdgeEnt k')) ∧
      ((g.symm (triEdgeU k) = triEdgeU k' ∧ g.symm (triEdgeW k) = triEdgeW k') ∨
        (g.symm (triEdgeU k) = triEdgeW k' ∧ g.symm (triEdgeW k) = triEdgeU k')) ∧
      ∀ (q : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ),
        (contravariantPiolaEuclidean g q y).ofLp ⬝ᵥ triEdgeN k =
          c * ((q (g.symm y)).ofLp ⬝ᵥ triEdgeN k') := by
  obtain ⟨k', hor, hmem⟩ := affine_refTriangle_edge_image (image_symm_of_image_eq hg) k
  let J := LinearMap.toMatrix' g.linear.toLinearMap
  let t'' := g.symm (triEdgeW k) - g.symm (triEdgeU k)
  obtain ⟨htn', htne', hnne'⟩ := triEdge_ortho k'; obtain ⟨htnk, _, _⟩ := triEdge_ortho k
  have ht''_ortho : t'' ⬝ᵥ triEdgeN k' = 0 := hor.elim
    (fun ⟨h1, h2⟩ ↦ by simp [t'', h1, h2, htn']) fun ⟨h1, h2⟩ ↦ by
      rw [show t'' = -(triEdgeW k' - triEdgeU k') by simp [t'', h1, h2],
        neg_dotProduct, htn', neg_zero]
  have ht''_ne : t'' ≠ 0 := hor.elim (fun ⟨h1, h2⟩ ↦ by simpa [t'', h1, h2] using htne')
    fun ⟨h1, h2⟩ h ↦ htne' (neg_eq_zero.mp (by
      rwa [show t'' = -(triEdgeW k' - triEdgeU k') by simp [t'', h1, h2]] at h))
  have hlin_t : g.linear t'' = triEdgeW k - triEdgeU k := by
    have h1 := affineEquiv_apply_eq_linear_add_zero g.symm (triEdgeW k)
    have h2 := affineEquiv_apply_eq_linear_add_zero g.symm (triEdgeU k)
    rw [show t'' = g.linear.symm (triEdgeW k - triEdgeU k) by
      dsimp only [t'']; rw [h1, h2, map_sub]; abel, LinearEquiv.apply_symm_apply]
  have hdot_T : ∀ v w : Fin 2 → ℝ, J.mulVec v ⬝ᵥ w = v ⬝ᵥ Jᵀ.mulVec w := fun _ _ ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hJt_ortho : t'' ⬝ᵥ Jᵀ.mulVec (triEdgeN k) = 0 := by
    rw [← hdot_T, LinearMap.toMatrix'_mulVec]
    change g.linear t'' ⬝ᵥ triEdgeN k = 0; rw [hlin_t, htnk]
  obtain ⟨c, hc⟩ := ortho_prop_fin2 ht''_ne hnne' ht''_ortho hJt_ortho
  refine ⟨k', J.det⁻¹ * c, hmem, hor, fun q y ↦ ?_⟩
  rw [contravariantPiolaEuclidean_apply, WithLp.ofLp_toLp, smul_dotProduct, smul_eq_mul]
  change J.det⁻¹ * ((g.linear.toLinearMap ((q (g.symm y)).ofLp)) ⬝ᵥ triEdgeN k) = _
  rw [← LinearMap.toMatrix'_mulVec g.linear.toLinearMap]
  change J.det⁻¹ * (J.mulVec (q (g.symm y)).ofLp ⬝ᵥ triEdgeN k) = _
  rw [hdot_T, hc, dotProduct_smul, smul_eq_mul]; ring

private lemma triEdge_ne_of_endpoints_mem (k k' : Fin 3)
    (hu : triEdgeU k ∈ triangleCell.entitySet (triEdgeEnt k'))
    (hw : triEdgeW k ∈ triangleCell.entitySet (triEdgeEnt k')) : k = k' := by
  rcases fin3_eq k with rfl | rfl | rfl <;> rcases fin3_eq k' with rfl | rfl | rfl <;>
    simp only [triEdgeEnt, triEdgeU, triEdgeW, triangleCell_entitySet,
      mem_triangleEntitySet_e0, mem_triangleEntitySet_e1, mem_triangleEntitySet_e2,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hu hw <;> first | rfl | exfalso; linarith

private lemma rt1PointDual_entityOf (i : Fin rt1PointDual.dim) :
    rt1PointDual.entityOf i = rt1EntityOf (Fin.cast rt1PointDual_dim i) := rfl

private lemma rt1EntityOf_lt_six {i' : Fin 8} (hi : i'.1 < 6) :
    rt1EntityOf i' = triEdgeEnt ⟨i'.1 / 2, by omega⟩ := by
  fin_cases i' <;> first | exact absurd hi (by decide) | rfl

private lemma rt1Point_dof_basisFun_eq_zero {e : triangleCell.Entity}
    (j : rt1PointDual.entityDofIndices e) {idx : Fin 8} (hne : rt1EntityOf idx ≠ e) :
    rt1PointDofFun idx (rt1PointDual.basisFun j.1).1 = 0 := by
  have hj_ent : rt1EntityOf (Fin.cast rt1PointDual_dim j.1) = e :=
    (CiarletDualBasis.mem_entityDofIndices_iff _).mp j.2
  have hij : Fin.cast rt1PointDual_dim.symm idx ≠ j.1 := fun h ↦
    hne (by rw [← hj_ent, ← h, Fin.cast_cast, Fin.cast_eq_self])
  have hz := rt1PointDual.dofs_basisFun (Fin.cast rt1PointDual_dim.symm idx) j.1
  rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hij, rt1PointDual_dofs_apply,
    Fin.cast_cast, Fin.cast_eq_self] at hz

private lemma contravariantPiolaEuclidean_rt1_basisFun_mem (e : triangleCell.Entity)
    (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) (href : g '' refTriangle = refTriangle)
    (hg : g '' triangleCell.entitySet e = triangleCell.entitySet e)
    (j : rt1PointDual.entityDofIndices e) :
    contravariantPiolaEuclidean g (rt1PointDual.basisFun j.1).1 ∈
      Submodule.span ℝ (Set.range fun k : rt1PointDual.entityDofIndices e ↦
        (rt1PointDual.basisFun k.1).1) := by
  let p := contravariantPiolaEuclidean g (rt1PointDual.basisFun j.1).1
  have hp : p ∈ rt1TriangleSpace :=
    contravariantPiolaEuclidean_mem_rt1TriangleSpace g (rt1PointDual.basisFun j.1).2
  have hexp : p = ∑ i : Fin rt1PointDual.dim,
      rt1PointDual.dofs i ⟨p, hp⟩ • (rt1PointDual.basisFun i).1 := by
    simpa [Submodule.coe_sum, SetLike.val_smul] using
      congrArg Subtype.val (rt1PointDual.eq_sum_basisFun ⟨p, hp⟩)
  have hvan : ∀ i : Fin rt1PointDual.dim, i ∉ rt1PointDual.entityDofIndices e →
      rt1PointDual.dofs i ⟨p, hp⟩ = 0 := by
    intro i hi
    have hne : rt1EntityOf (Fin.cast rt1PointDual_dim i) ≠ e :=
      (CiarletDualBasis.mem_entityDofIndices_iff _).not.mp hi
    obtain ⟨i', hi'⟩ : ∃ i' : Fin 8, Fin.cast rt1PointDual_dim i = i' := ⟨_, rfl⟩
    rw [hi'] at hne
    by_cases hi6 : i'.1 < 6
    · let k : Fin 3 := ⟨i'.1 / 2, by omega⟩; have hk_val : k.1 = i'.1 / 2 := rfl
      have hke : (triEdgeEnt k : triangleCell.Entity) ≠ e := by rwa [← rt1EntityOf_lt_six hi6]
      obtain ⟨k', _, hmem_k, hor_k, hdot_k⟩ := contravariantPiolaEuclidean_edge_normal g href k
      have hk'e : (triEdgeEnt k' : triangleCell.Entity) ≠ e := fun heq ↦ by
        have hmem_of_symm : ∀ z, (g.symm z = triEdgeU k' ∨ g.symm z = triEdgeW k') →
            z ∈ triangleCell.entitySet (triEdgeEnt k') := fun z hz ↦ by
          have hz' : g.symm z ∈ triangleCell.entitySet (triEdgeEnt k') := hz.elim
            (fun h ↦ h ▸ (mem_triEdge_iff k' _).mpr ⟨0, le_rfl, zero_le_one, by simp⟩)
            (fun h ↦ h ▸ (mem_triEdge_iff k' _).mpr ⟨1, zero_le_one, le_rfl, by simp⟩)
          rw [← g.apply_symm_apply z, heq]; exact hg ▸ ⟨g.symm z, heq ▸ hz', rfl⟩
        exact hke ((congrArg (fun m ↦ (triEdgeEnt m : triangleCell.Entity))
          (triEdge_ne_of_endpoints_mem k k'
            (hmem_of_symm _ (hor_k.elim (fun h ↦ .inl h.1) (fun h ↦ .inr h.1)))
            (hmem_of_symm _ (hor_k.elim (fun h ↦ .inr h.2) (fun h ↦ .inl h.2))))).trans heq)
      have hne_k' : ∀ idx : Fin 8, rt1EntityOf idx = triEdgeEnt k' → rt1EntityOf idx ≠ e :=
        fun _ hidx h ↦ hk'e (hidx.symm.trans h)
      have hbas_zero := rt1_edge_normal_eq_zero k' (rt1PointDual.basisFun j.1).2
        (rt1Point_dof_basisFun_eq_zero j (hne_k' _ (by fin_cases k' <;> rfl)))
        (rt1Point_dof_basisFun_eq_zero j (hne_k' _ (by fin_cases k' <;> rfl)))
      have hy : ∀ y ∈ triangleCell.entitySet (triEdgeEnt k), (p y).ofLp ⬝ᵥ triEdgeN k = 0 :=
        fun y hy ↦ by dsimp only [p]; rw [hdot_k, hbas_zero (g.symm y) (hmem_k y hy), mul_zero]
      obtain ⟨⟨hm0, hm1⟩, ⟨hd0, hd1⟩⟩ := rt1_edge_nodes k p
      rw [rt1PointDual_dofs_apply, hi']; change rt1PointDofFun i' p = 0
      rcases (by omega : i'.1 = 2 * k.1 ∨ i'.1 = 2 * k.1 + 1) with h0 | h1
      · rw [show i' = ⟨2 * k.1, by omega⟩ from Fin.ext h0, ← hd0]; exact hy _ hm0
      · rw [show i' = ⟨2 * k.1 + 1, by omega⟩ from Fin.ext h1, ← hd1]; exact hy _ hm1
    · have hi67 : i' = 6 ∨ i' = 7 := by
        fin_cases i' <;> first | exact absurd hi6 (by decide) | simp
      have hef0 : e ≠ (.f0 : triangleCell.Entity) := fun heq ↦
        hne (by rcases hi67 with rfl | rfl <;> exact heq.symm)
      have hjb0 := rt1Point_dof_basisFun_eq_zero j (idx := 6) hef0.symm
      have hjb1 := rt1Point_dof_basisFun_eq_zero j (idx := 7) hef0.symm
      have hjbz : ((rt1PointDual.basisFun j.1).1 ![1 / 3, 1 / 3]).ofLp = 0 := by
        rw [rt1PointDofFun_6, mkDotDof_apply] at hjb0
        rw [rt1PointDofFun_7, mkDotDof_apply] at hjb1
        ext c; rcases fin2_eq c with rfl | rfl <;> simp only [Pi.zero_apply] <;> linarith
      have hp_bary : p ![1 / 3, 1 / 3] = 0 := by
        dsimp only [p]; rw [contravariantPiolaEuclidean_apply,
          affine_refTriangle_fix_barycenter (image_symm_of_image_eq href), hjbz, map_zero,
          smul_zero]; rfl
      rw [rt1PointDual_dofs_apply, hi']; change rt1PointDofFun i' p = 0
      rcases hi67 with rfl | rfl
      · rw [rt1PointDofFun_6, mkDotDof_apply, hp_bary]; simp
      · rw [rt1PointDofFun_7, mkDotDof_apply, hp_bary]; simp
  change p ∈ _
  rw [hexp, ← Finset.sum_subset (Finset.subset_univ (rt1PointDual.entityDofIndices e))
    fun i _ hi ↦ by rw [hvan i hi, zero_smul]]
  exact Submodule.sum_mem _ fun k hk ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)

private lemma contravariantPiolaEuclidean_comp_symm
    (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
    (v : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) (x : Fin 2 → ℝ) :
    contravariantPiolaEuclidean g (contravariantPiolaEuclidean g.symm v) x = v x := by
  have hx := congrFun (LinearMap.congr_fun
    (contravariantPiolaPushforward_comp_symm (K := ℝ) g) (fun z ↦ (v z).ofLp)) x
  ext i; exact congrFun hx i

/-- The point-evaluation degree-1 Raviart–Thomas element `rt1PointElement` satisfies
cell-preserving orientation invariance under `contravariantPiolaEuclidean`. -/
theorem satisfiesOrientationInvariance_rt1Point :
    SatisfiesCellOrientationInvariance rt1PointElement contravariantPiolaEuclidean := by
  rw [satisfiesCellOrientationInvariance_def]
  change ∀ (e : triangleCell.Entity) (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)),
    g '' refTriangle = refTriangle → g '' triangleCell.entitySet e = triangleCell.entitySet e →
    Submodule.span ℝ (Set.range fun j : rt1PointDual.entityDofIndices e ↦
      (triangleCell.entitySet e).domRestrict
        (contravariantPiolaEuclidean g (rt1PointDual.basisFun j.1).1)) =
    Submodule.span ℝ (Set.range fun j : rt1PointDual.entityDofIndices e ↦
      (triangleCell.entitySet e).domRestrict (rt1PointDual.basisFun j.1).1)
  intro e g href hg
  let res : ((Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
      (triangleCell.entitySet e → EuclideanSpace ℝ (Fin 2)) :=
    { toFun := (triangleCell.entitySet e).domRestrict, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨j, rfl⟩ <;> dsimp only
  · change res (contravariantPiolaEuclidean g (rt1PointDual.basisFun j.1).1) ∈
      Submodule.span ℝ (Set.range fun k : rt1PointDual.entityDofIndices e ↦
        res (rt1PointDual.basisFun k.1).1)
    rw [Set.range_comp', ← Submodule.map_span]
    exact Submodule.mem_map_of_mem (contravariantPiolaEuclidean_rt1_basisFun_mem e g href hg j)
  · have hid : (triangleCell.entitySet e).domRestrict (contravariantPiolaEuclidean g
        (contravariantPiolaEuclidean g.symm (rt1PointDual.basisFun j.1).1)) =
        (triangleCell.entitySet e).domRestrict (rt1PointDual.basisFun j.1).1 := by
      ext x i; exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
        (contravariantPiolaEuclidean_comp_symm g _ x.1)
    rw [← hid]
    change (res.comp (contravariantPiolaEuclidean g))
      (contravariantPiolaEuclidean g.symm (rt1PointDual.basisFun j.1).1) ∈
      Submodule.span ℝ (Set.range fun k : rt1PointDual.entityDofIndices e ↦
        (res.comp (contravariantPiolaEuclidean g)) (rt1PointDual.basisFun k.1).1)
    rw [Set.range_comp', ← Submodule.map_span]
    exact Submodule.mem_map_of_mem (contravariantPiolaEuclidean_rt1_basisFun_mem e g.symm
      (image_symm_of_image_eq href) (image_symm_of_image_eq hg) j)

private def rt1PointBasis4 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦ vec2 (2 * x 0 - 3 * x 0 ^ 2 - 3 * x 0 * x 1)
    (-2 + 3 * x 0 + 5 * x 1 - 3 * x 0 * x 1 - 3 * x 1 ^ 2)

private def rt1PointBasis5 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦ vec2 (-x 0 + 3 * x 0 ^ 2) (1 - 3 * x 0 - x 1 + 3 * x 0 * x 1)

private lemma rt1PointBasis4_mem : rt1PointBasis4 ∈ rt1TriangleSpace := by
  have h : rt1PointBasis4 = (2 : ℝ) • rt1Gen 1 + (-2 : ℝ) • rt1Gen 3 + (3 : ℝ) • rt1Gen 4 +
      (5 : ℝ) • rt1Gen 5 + (-3 : ℝ) • rt1Gen 6 + (-3 : ℝ) • rt1Gen 7 := by
    ext x c
    fin_cases c <;>
      simp [rt1PointBasis4, rt1Gen_1, rt1Gen_3, rt1Gen_4, rt1Gen_5, rt1Gen_6, rt1Gen_7] <;>
      ring
  rw [h]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_
  all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

private lemma rt1PointBasis5_mem : rt1PointBasis5 ∈ rt1TriangleSpace := by
  have h : rt1PointBasis5 = (-1 : ℝ) • rt1Gen 1 + (1 : ℝ) • rt1Gen 3 + (-3 : ℝ) • rt1Gen 4 +
      (-1 : ℝ) • rt1Gen 5 + (3 : ℝ) • rt1Gen 6 := by
    ext x c
    fin_cases c <;>
      simp [rt1PointBasis5, rt1Gen_1, rt1Gen_3, rt1Gen_4, rt1Gen_5, rt1Gen_6];
      ring
  rw [h]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_
  all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

private lemma rt1Point_basisFun_4_eq :
    (rt1PointDual.basisFun (Fin.cast rt1PointDual_dim.symm 4)).1 = rt1PointBasis4 := by
  have heq : rt1PointDual.basisFun (Fin.cast rt1PointDual_dim.symm 4) =
      ⟨rt1PointBasis4, rt1PointBasis4_mem⟩ := by
    apply rt1PointDual.evalEquiv.injective; ext i
    rw [CiarletDualBasis.evalEquiv_apply, CiarletDualBasis.evalEquiv_apply,
      rt1PointDual.dofs_basisFun, rt1PointDual_dofs_apply]
    obtain ⟨y, hy⟩ : ∃ y : Fin 8, Fin.cast rt1PointDual_dim i = y := ⟨_, rfl⟩
    have hi : i = Fin.cast rt1PointDual_dim.symm y := by rw [← hy, Fin.cast_cast, Fin.cast_eq_self]
    rw [hy, hi]
    fin_cases y <;>
      simp [rt1PointDofFun_0, rt1PointDofFun_1, rt1PointDofFun_2, rt1PointDofFun_3,
        rt1PointDofFun_4, rt1PointDofFun_5, rt1PointDofFun_6, rt1PointDofFun_7,
        mkDotDof_apply, rt1PointBasis4] <;> norm_num
  exact congrArg Subtype.val heq

private lemma rt1Point_basisFun_5_eq :
    (rt1PointDual.basisFun (Fin.cast rt1PointDual_dim.symm 5)).1 = rt1PointBasis5 := by
  have heq : rt1PointDual.basisFun (Fin.cast rt1PointDual_dim.symm 5) =
      ⟨rt1PointBasis5, rt1PointBasis5_mem⟩ := by
    apply rt1PointDual.evalEquiv.injective; ext i
    rw [CiarletDualBasis.evalEquiv_apply, CiarletDualBasis.evalEquiv_apply,
      rt1PointDual.dofs_basisFun, rt1PointDual_dofs_apply]
    obtain ⟨y, hy⟩ : ∃ y : Fin 8, Fin.cast rt1PointDual_dim i = y := ⟨_, rfl⟩
    have hi : i = Fin.cast rt1PointDual_dim.symm y := by rw [← hy, Fin.cast_cast, Fin.cast_eq_self]
    rw [hy, hi]
    fin_cases y <;>
      simp [rt1PointDofFun_0, rt1PointDofFun_1, rt1PointDofFun_2, rt1PointDofFun_3,
        rt1PointDofFun_4, rt1PointDofFun_5, rt1PointDofFun_6, rt1PointDofFun_7,
        mkDotDof_apply, rt1PointBasis5] <;> norm_num
  exact congrArg Subtype.val heq

private lemma rt1_e2_basis_vanish_endpoints
    (m : rt1PointDual.entityDofIndices (.e2 : triangleCell.Entity)) :
    (rt1PointDual.basisFun m.1).1 ![0, 0] 0 = 0 ∧
      ((rt1PointDual.basisFun m.1).1 ![1, 0] 0 +
        (rt1PointDual.basisFun m.1).1 ![1, 0] 1 = 0) := by
  have h1 := rt1_edge_normal_eq_zero 1 (rt1PointDual.basisFun m.1).2
    (rt1Point_dof_basisFun_eq_zero m (by decide)) (rt1Point_dof_basisFun_eq_zero m (by decide))
    ![0, 0] (mem_triangleEntitySet_e1.mpr (by norm_num))
  have h0 := rt1_edge_normal_eq_zero 0 (rt1PointDual.basisFun m.1).2
    (rt1Point_dof_basisFun_eq_zero m (by decide)) (rt1Point_dof_basisFun_eq_zero m (by decide))
    ![1, 0] (mem_triangleEntitySet_e0.mpr (by norm_num))
  simp only [triEdgeN, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1 h0; exact ⟨by linarith, by linarith⟩

private def e2ReflectAffine : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![1 - x 0, x 1]
  invFun x := ![1 - x 0, x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  linear :=
    { toFun := fun v ↦ ![-v 0, v 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      invFun := fun v ↦ ![-v 0, v 1]
      left_inv := fun _ ↦ by ext i; fin_cases i <;> simp
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp }
  map_vadd' p v := by ext i; fin_cases i <;> simp [vadd_eq_add]; ring

/-- Unconstrained ambient orientation invariance `SatisfiesOrientationInvariance` fails for
`rt1PointElement` under `contravariantPiolaEuclidean`, because an edge reflection such as
`(x, y) ↦ (1 - x, y)` that does not preserve `refTriangle` changes the uncontrolled tangential
component of edge basis functions. -/
theorem not_satisfiesOrientationInvariance_rt1Point :
    ¬ SatisfiesOrientationInvariance rt1PointElement contravariantPiolaEuclidean := by
  intro h
  have hg : e2ReflectAffine '' triangleCell.entitySet (.e2 : triangleCell.Entity) =
      triangleCell.entitySet (.e2 : triangleCell.Entity) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [triangleCell_entitySet, mem_triangleEntitySet_e2] at hx ⊢
      exact ⟨by simp [e2ReflectAffine]; linarith, by simp [e2ReflectAffine]; linarith,
        by simp [e2ReflectAffine, hx.2.2]⟩
    · intro hy
      refine ⟨e2ReflectAffine.symm y, ?_, e2ReflectAffine.apply_symm_apply y⟩
      have hsymm_eq : e2ReflectAffine.symm y = ![1 - y 0, y 1] := rfl
      simp only [triangleCell_entitySet, mem_triangleEntitySet_e2] at hy ⊢
      rw [hsymm_eq]
      exact ⟨by simp; linarith, by simp; linarith, by simp [hy.2.2]⟩
  have hspan := h (.e2 : triangleCell.Entity) e2ReflectAffine hg
  change Submodule.span ℝ
      (Set.range fun j : rt1PointDual.entityDofIndices (.e2 : triangleCell.Entity) ↦
        (triangleCell.entitySet (.e2 : triangleCell.Entity)).domRestrict
          (contravariantPiolaEuclidean e2ReflectAffine (rt1PointDual.basisFun j.1).1)) =
    Submodule.span ℝ
      (Set.range fun j : rt1PointDual.entityDofIndices (.e2 : triangleCell.Entity) ↦
        (triangleCell.entitySet (.e2 : triangleCell.Entity)).domRestrict
          (rt1PointDual.basisFun j.1).1) at hspan
  let idx4 : rt1PointDual.entityDofIndices (.e2 : triangleCell.Entity) :=
    ⟨Fin.cast rt1PointDual_dim.symm 4,
      (CiarletDualBasis.mem_entityDofIndices_iff _).mpr rfl⟩
  have hmem : (triangleCell.entitySet (.e2 : triangleCell.Entity)).domRestrict
      (contravariantPiolaEuclidean e2ReflectAffine (rt1PointDual.basisFun idx4.1).1) ∈
      Submodule.span ℝ
        (Set.range fun j : rt1PointDual.entityDofIndices (.e2 : triangleCell.Entity) ↦
          (triangleCell.entitySet (.e2 : triangleCell.Entity)).domRestrict
            (rt1PointDual.basisFun j.1).1) := by
    rw [← hspan]
    exact Submodule.subset_span ⟨idx4, rfl⟩
  have hzero : ∀ f ∈ Submodule.span ℝ
      (Set.range fun j : rt1PointDual.entityDofIndices (.e2 : triangleCell.Entity) ↦
        (triangleCell.entitySet (.e2 : triangleCell.Entity)).domRestrict
          (rt1PointDual.basisFun j.1).1),
      f ⟨![0, 0], mem_triangleEntitySet_e2.mpr (by norm_num)⟩ 0 = 0 := by
    intro f hf
    refine Submodule.span_induction ?_ rfl
      (fun _ _ _ _ h₁ h₂ ↦ by
        simp only [Pi.add_apply, WithLp.ofLp_add, h₁, h₂, add_zero])
      (fun _ _ _ h₁ ↦ by
        simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul, h₁, mul_zero]) hf
    rintro _ ⟨j, rfl⟩
    exact (rt1_e2_basis_vanish_endpoints j).1
  have h0 := hzero _ hmem
  have hdet : (LinearMap.toMatrix' e2ReflectAffine.linear.toLinearMap).det = -1 := by
    rw [Matrix.det_fin_two]
    simp [e2ReflectAffine, LinearMap.toMatrix'_apply]
  have hsymm0 : e2ReflectAffine.symm ![0, 0] = ![1, 0] :=
    e2ReflectAffine.symm_apply_eq.mpr (by ext i; fin_cases i <;> simp [e2ReflectAffine])
  have hlin : ∀ v : Fin 2 → ℝ, e2ReflectAffine.linear v = ![-v 0, v 1] := fun _ ↦ rfl
  have hval : (triangleCell.entitySet (.e2 : triangleCell.Entity)).domRestrict
      (contravariantPiolaEuclidean e2ReflectAffine (rt1PointDual.basisFun idx4.1).1)
      ⟨![0, 0], mem_triangleEntitySet_e2.mpr (by norm_num)⟩ 0 = -1 := by
    simp only [Set.domRestrict_apply, contravariantPiolaEuclidean_apply, hsymm0, hdet,
      WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul, idx4, rt1Point_basisFun_4_eq, rt1PointBasis4,
      vec2_def, hlin]
    norm_num
  exact absurd (h0.symm.trans hval) (by norm_num)

/-- Witness that `rt1PointElement` and `rt1IntegralElement` have equivalent functional sets on
edge `e2` under `contravariantPiolaEuclidean` despite differing uncontrolled tangential traces. -/
theorem areEquivalentFunctionalSets_rt1Point_rt1Integral_e2 :
    AreEquivalentFunctionalSets rt1PointElement rt1IntegralElement contravariantPiolaEuclidean
      .e2 .e2 := by
  have hrefl : contravariantPiolaEuclidean (AffineEquiv.refl ℝ (Fin 2 → ℝ)) = LinearMap.id := by
    ext v y c
    simp [contravariantPiolaEuclidean_apply, Matrix.det_one]
  exact areEquivalentFunctionalSets_of_areEquivalentSameEntity
    rt1PointDual rt1IntegralDual contravariantPiolaEuclidean hrefl .e2
    (isVariant_rt1_point_integral.2.2 .e2)

end RaviartThomasOrientationInvariance

/-! ### 4. Incompatibility Counterexample: `rt1PointElement` vs. `vecCR1TriangleElement` -/

section RT1VecCR1Incompatibility

private lemma affine_e2_symm_origin {g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)}
    (hg : g '' triangleCell.entitySet (.e2 : triangleCell.Entity) =
      triangleCell.entitySet (.e2 : triangleCell.Entity)) :
    g.symm ![0, 0] = ![0, 0] ∨ g.symm ![0, 0] = ![1, 0] := by
  have hsymm := image_symm_of_image_eq hg; set z := g.symm ![0, 0]
  have hz : z ∈ triangleCell.entitySet (.e2 : triangleCell.Entity) :=
    hsymm ▸ ⟨![0, 0], mem_triangleEntitySet_e2.mpr (by norm_num), rfl⟩
  simp only [triangleCell_entitySet, mem_triangleEntitySet_e2] at hz
  rcases hz with ⟨hz0, hz1, hzy⟩
  by_cases h0 : z 0 = 0
  · exact Or.inl (by ext i; fin_cases i <;> simp [h0, hzy])
  · by_cases h1 : z 0 = 1
    · exact Or.inr (by ext i; fin_cases i <;> simp [h1, hzy])
    · exfalso; set ε := min (z 0) (1 - z 0)
      have hε : 0 < ε :=
        lt_min (lt_of_le_of_ne hz0 (Ne.symm h0)) (sub_pos.mpr (lt_of_le_of_ne (by linarith) h1))
      have h1l := min_le_left (z 0) (1 - z 0); have h1r := min_le_right (z 0) (1 - z 0)
      have hsg : (g.symm : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)).symm = g := rfl
      have hmid := affineEquiv_symm_mid (g := g.symm) (y := z) (w := ![ε, 0])
        (by rw [hsg]; exact hg) rfl
        (mem_triangleEntitySet_e2.mpr ⟨by simp; linarith, by simp; linarith, by simp [hzy]⟩)
        (mem_triangleEntitySet_e2.mpr ⟨by simp; linarith, by simp; linarith, by simp [hzy]⟩)
      simp only [hsg, mem_triangleEntitySet_e2, Pi.add_apply, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, zero_sub] at hmid
      have hu : g.linear ![ε, 0] = 0 := by
        ext i; rcases fin2_eq i with rfl | rfl <;> simp only [Pi.zero_apply] <;> linarith
      exact hε.ne' (congrFun (g.linear.injective (hu.trans (map_zero _).symm)) 0)

private lemma affine_e2_symm_one {g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)}
    (hg : g '' triangleCell.entitySet (.e2 : triangleCell.Entity) =
      triangleCell.entitySet (.e2 : triangleCell.Entity)) :
    g.symm ![1, 0] = ![0, 0] ∨ g.symm ![1, 0] = ![1, 0] := by
  have hsymm := image_symm_of_image_eq hg; set z := g.symm ![1, 0]
  have hz : z ∈ triangleCell.entitySet (.e2 : triangleCell.Entity) :=
    hsymm ▸ ⟨![1, 0], mem_triangleEntitySet_e2.mpr (by norm_num), rfl⟩
  simp only [triangleCell_entitySet, mem_triangleEntitySet_e2] at hz
  rcases hz with ⟨hz0, hz1, hzy⟩
  by_cases h0 : z 0 = 0
  · exact Or.inl (by ext i; fin_cases i <;> simp [h0, hzy])
  · by_cases h1 : z 0 = 1
    · exact Or.inr (by ext i; fin_cases i <;> simp [h1, hzy])
    · exfalso; set ε := min (z 0) (1 - z 0)
      have hε : 0 < ε :=
        lt_min (lt_of_le_of_ne hz0 (Ne.symm h0)) (sub_pos.mpr (lt_of_le_of_ne (by linarith) h1))
      have h1l := min_le_left (z 0) (1 - z 0); have h1r := min_le_right (z 0) (1 - z 0)
      have hsg : (g.symm : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)).symm = g := rfl
      have hmid := affineEquiv_symm_mid (g := g.symm) (y := z) (w := ![ε, 0])
        (by rw [hsg]; exact hg) rfl
        (mem_triangleEntitySet_e2.mpr ⟨by simp; linarith, by simp; linarith, by simp [hzy]⟩)
        (mem_triangleEntitySet_e2.mpr ⟨by simp; linarith, by simp; linarith, by simp [hzy]⟩)
      simp only [hsg, mem_triangleEntitySet_e2, Pi.add_apply, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, zero_sub] at hmid
      have hu : g.linear ![ε, 0] = 0 := by
        ext i; rcases fin2_eq i with rfl | rfl <;> simp only [Pi.zero_apply] <;> linarith
      exact hε.ne' (congrFun (g.linear.injective (hu.trans (map_zero _).symm)) 0)

private lemma affine_e2_symm_endpoints {g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)}
    (hg : g '' triangleCell.entitySet (.e2 : triangleCell.Entity) =
      triangleCell.entitySet (.e2 : triangleCell.Entity)) :
    ((g.symm ![0, 0] = ![0, 0] ∧ g.symm ![1, 0] = ![1, 0]) ∨
      (g.symm ![0, 0] = ![1, 0] ∧ g.symm ![1, 0] = ![0, 0])) ∧
      g.symm ![1 / 2, 0] = ![1 / 2, 0] := by
  have hne : g.symm ![0, 0] ≠ g.symm ![1, 0] := fun h ↦ by
    have h01 := congrFun (g.symm.injective h) 0
    norm_num at h01
  have hend : (g.symm ![0, 0] = ![0, 0] ∧ g.symm ![1, 0] = ![1, 0]) ∨
      (g.symm ![0, 0] = ![1, 0] ∧ g.symm ![1, 0] = ![0, 0]) := by
    rcases affine_e2_symm_origin hg with h0 | h0 <;> rcases affine_e2_symm_one hg with h1 | h1
    · exact False.elim (hne (h0.trans h1.symm))
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1⟩
    · exact False.elim (hne (h0.trans h1.symm))
  have hmid_pt : (![1 / 2, 0] : Fin 2 → ℝ) =
      AffineMap.lineMap ![0, 0] ![1, 0] (1 / 2 : ℝ) := by
    ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module]
  have hmid : g.symm ![1 / 2, 0] = ![1 / 2, 0] := by
    rw [hmid_pt,
      show g.symm (AffineMap.lineMap ![0, 0] ![1, 0] (1 / 2 : ℝ)) =
        g.symm.toAffineMap (AffineMap.lineMap ![0, 0] ![1, 0] (1 / 2 : ℝ)) from rfl,
      AffineMap.apply_lineMap]
    dsimp only [AffineEquiv.coe_toAffineMap]
    rcases hend with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1]; ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module]; norm_num
  exact ⟨hend, hmid⟩

/-- Counterexample showing `rt1PointElement` (`H(div)`-conforming) and `vecCR1TriangleElement`
(`H^1`-nonconforming vector element) are not compatible along edges under
`contravariantPiolaEuclidean`. -/
theorem not_areCompatibleElements_rt1Point_vecCR1 :
    ¬ AreCompatibleElements rt1PointElement vecCR1TriangleElement contravariantPiolaEuclidean
      (fun e₁ e₂ ↦ triangleCell.entityDim e₁ = triangleCell.entityDim e₂) := by
  rw [areCompatibleElements_def]
  rintro ⟨_, hcomp⟩
  have hnc₁ : ¬ rt1PointElement.cell.IsCell (.e2 : triangleCell.Entity) :=
    (PolytopeCell.isCell_iff_entityDim_eq _ _).not.mpr (by decide)
  have hnc₂ : ¬ vecCR1TriangleElement.cell.IsCell (.e2 : triangleCell.Entity) :=
    (PolytopeCell.isCell_iff_entityDim_eq _ _).not.mpr (by decide)
  rcases (areEquivalentFunctionalSets_def rt1PointElement vecCR1TriangleElement
      contravariantPiolaEuclidean (.e2 : triangleCell.Entity) (.e2 : triangleCell.Entity)).mp
      (hcomp rfl (.e2 : triangleCell.Entity) (.e2 : triangleCell.Entity) hnc₁ hnc₂ rfl) with
    ⟨eqv, g, M, ψ, hg, hEq, hkron⟩
  change g '' triangleCell.entitySet (.e2 : triangleCell.Entity) =
    triangleCell.entitySet (.e2 : triangleCell.Entity) at hg
  obtain ⟨hend, hmid⟩ := affine_e2_symm_endpoints hg
  let i4 : rt1PointElement.dual.entityDofIndices (.e2 : triangleCell.Entity) :=
    ⟨Fin.cast rt1PointDual_dim.symm 4, (CiarletDualBasis.mem_entityDofIndices_iff _).mpr rfl⟩
  let i5 : rt1PointElement.dual.entityDofIndices (.e2 : triangleCell.Entity) :=
    ⟨Fin.cast rt1PointDual_dim.symm 5, (CiarletDualBasis.mem_entityDofIndices_iff _).mpr rfl⟩
  have he2_eq : ∀ m : rt1PointElement.dual.entityDofIndices (.e2 : triangleCell.Entity),
      m = i4 ∨ m = i5 := fun m ↦ by
    have hm : rt1EntityOf (Fin.cast rt1PointDual_dim m.1) = .e2 :=
      (CiarletDualBasis.mem_entityDofIndices_iff _).mp m.2
    obtain ⟨y, hy⟩ : ∃ y : Fin 8, Fin.cast rt1PointDual_dim m.1 = y := ⟨_, rfl⟩
    rw [hy] at hm
    fin_cases y <;> try exact absurd hm (by decide)
    · left; apply Subtype.ext; apply Fin.ext; simpa [i4] using congrArg Fin.val hy
    · right; apply Subtype.ext; apply Fin.ext; simpa [i5] using congrArg Fin.val hy
  have hi45 : i4 ≠ i5 := fun h ↦ by
    have := congrArg (fun x : rt1PointElement.dual.entityDofIndices (.e2 : triangleCell.Entity) ↦
      x.1.1) h
    simp [i4, i5] at this
  have hsum_e2 : ∀ j : rt1PointElement.dual.entityDofIndices (.e2 : triangleCell.Entity),
      (∑ m : rt1PointElement.dual.entityDofIndices (.e2 : triangleCell.Entity),
        M j m • (rt1PointElement.dual.basisFun m.1).1) =
      M j i4 • rt1PointBasis4 + M j i5 • rt1PointBasis5 := fun j ↦ by
    have huniv :
        (Finset.univ : Finset (rt1PointElement.dual.entityDofIndices (.e2 : triangleCell.Entity))) =
          {i4, i5} := by
      ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact he2_eq m
    rw [huniv, Finset.sum_pair hi45]
    change M j i4 • (rt1PointDual.basisFun i4.1).1 +
      M j i5 • (rt1PointDual.basisFun i5.1).1 = _
    rw [show i4.1 = Fin.cast rt1PointDual_dim.symm 4 from rfl,
      show i5.1 = Fin.cast rt1PointDual_dim.symm 5 from rfl,
      rt1Point_basisFun_4_eq, rt1Point_basisFun_5_eq]
  have hM_eq : ∀ j : rt1PointElement.dual.entityDofIndices (.e2 : triangleCell.Entity),
      M j i4 = M j i5 := fun j ↦ by
    let v := ∑ m : rt1PointElement.dual.entityDofIndices (.e2 : triangleCell.Entity),
      M j m • (rt1PointElement.dual.basisFun m.1).1
    have h0 := hEq j (show (![0, 0] : Fin 2 → ℝ) ∈ triangleCell.entitySet .e2 from
      mem_triangleEntitySet_e2.mpr (by norm_num))
    have h12 := hEq j (show (![1 / 2, 0] : Fin 2 → ℝ) ∈ triangleCell.entitySet .e2 from
      mem_triangleEntitySet_e2.mpr (by norm_num))
    have h1 := hEq j (show (![1, 0] : Fin 2 → ℝ) ∈ triangleCell.entitySet .e2 from
      mem_triangleEntitySet_e2.mpr (by norm_num))
    have hpsi := vecCR1_e2_second_diff (ψ j).2
    have hpush_diff : contravariantPiolaEuclidean g v ![0, 0] -
        (2 : ℝ) • contravariantPiolaEuclidean g v ![1 / 2, 0] +
        contravariantPiolaEuclidean g v ![1, 0] = 0 := by
      rw [h0, h12, h1]; exact hpsi
    have hdet : (LinearMap.toMatrix' g.linear.toLinearMap).det ≠ 0 := det_toMatrix'_linear_ne_zero g
    have hlin_zero : g.linear ((v (g.symm ![0, 0]) - (2 : ℝ) • v (g.symm ![1 / 2, 0]) +
        v (g.symm ![1, 0])).ofLp) = 0 := by
      have hcon := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦
        (LinearMap.toMatrix' g.linear.toLinearMap).det • w.ofLp) hpush_diff
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_zero,
        smul_zero, contravariantPiolaEuclidean_apply, smul_add, smul_sub,
        smul_comm _ (2 : ℝ), smul_inv_smul₀ hdet] at hcon
      simpa only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, map_add, map_sub, map_smul]
        using hcon
    have hv_diff : v (g.symm ![0, 0]) - (2 : ℝ) • v (g.symm ![1 / 2, 0]) +
        v (g.symm ![1, 0]) = 0 := by
      ext c
      exact congrFun (g.linear.injective (hlin_zero.trans (map_zero _).symm)) c
    have hv_unrot : v ![0, 0] - (2 : ℝ) • v ![1 / 2, 0] + v ![1, 0] = 0 := by
      rw [hmid] at hv_diff
      rcases hend with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
      · rwa [hs0, hs1] at hv_diff
      · rw [hs0, hs1] at hv_diff
        simpa only [add_comm (v ![1, 0]), add_sub_assoc] using
          (show v ![0, 0] - (2 : ℝ) • v ![1 / 2, 0] + v ![1, 0] =
            v ![1, 0] - (2 : ℝ) • v ![1 / 2, 0] + v ![0, 0] by abel).trans hv_diff
    have hc0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hv_unrot
    have hv_eq : v = M j i4 • rt1PointBasis4 + M j i5 • rt1PointBasis5 := hsum_e2 j
    rw [hv_eq] at hc0
    simp [rt1PointBasis4, rt1PointBasis5, vec2_def] at hc0
    linarith
  have hmid_collinear : ∀ j : rt1PointElement.dual.entityDofIndices (.e2 : triangleCell.Entity),
      (ψ j).1 ![1 / 2, 0] =
        M j i4 • contravariantPiolaEuclidean g (fun x ↦ vec2 (x 0) (-1)) ![1 / 2, 0] := by
    intro j
    have h12 : contravariantPiolaEuclidean g
        (∑ m : rt1PointElement.dual.entityDofIndices (.e2 : triangleCell.Entity),
          M j m • (rt1PointElement.dual.basisFun m.1).1) ![1 / 2, 0] = (ψ j).1 ![1 / 2, 0] :=
      hEq j (show (![1 / 2, 0] : Fin 2 → ℝ) ∈ triangleCell.entitySet .e2 from
        mem_triangleEntitySet_e2.mpr (by norm_num))
    have hsum_mid : (M j i5 • rt1PointBasis4 + M j i5 • rt1PointBasis5) ![1 / 2, 0] =
        M j i5 • vec2 (1 / 2 : ℝ) (-1) := by
      ext k; fin_cases k <;> simp [rt1PointBasis4, rt1PointBasis5, vec2_def] <;> ring
    have hvec_mid : (fun x : Fin 2 → ℝ ↦ vec2 (x 0) (-1)) ![1 / 2, 0] =
        vec2 (1 / 2 : ℝ) (-1) := rfl
    rw [← h12, hsum_e2 j, hM_eq j]
    ext c
    simp only [contravariantPiolaEuclidean_apply, hmid, hsum_mid, hvec_mid, WithLp.ofLp_smul,
      map_smul, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul]
    ring
  let p : vecCR1TriangleElement.space := M i5 i4 • ψ i4 - M i4 i4 • ψ i5
  have hp_mid : p.1 ![1 / 2, 0] = 0 := by
    change M i5 i4 • (ψ i4).1 ![1 / 2, 0] - M i4 i4 • (ψ i5).1 ![1 / 2, 0] = 0
    rw [hmid_collinear i4, hmid_collinear i5, smul_smul, smul_smul, mul_comm (M i5 i4) (M i4 i4),
      sub_self]
  have hp_dofs : ∀ k : vecCR1TriangleElement.dual.entityDofIndices (.e2 : triangleCell.Entity),
      vecCR1TriangleElement.dual.dofs k.1 p = 0 :=
    fun k ↦ vecCR1Dual_dofs_of_e2_midpoint_eq_zero p hp_mid k
  have hp_eqv := hp_dofs (eqv i4)
  have hlin : vecCR1TriangleElement.dual.dofs (eqv i4).1 p =
      M i5 i4 * vecCR1TriangleElement.dual.dofs (eqv i4).1 (ψ i4) -
        M i4 i4 * vecCR1TriangleElement.dual.dofs (eqv i4).1 (ψ i5) := by
    simp [p, map_sub, map_smul, smul_eq_mul]
  rw [hp_eqv, hkron i4 i4, hkron i4 i5] at hlin
  have hM54 : M i5 i4 = 0 := by
    split_ifs at hlin
    · linarith
    · exact absurd rfl ‹¬ i4 = i4›
  have hpsi5_mid : (ψ i5).1 ![1 / 2, 0] = 0 := by
    rw [hmid_collinear i5, hM54, zero_smul]
  have hk_zero : vecCR1TriangleElement.dual.dofs (eqv i5).1 (ψ i5) = 0 :=
    vecCR1Dual_dofs_of_e2_midpoint_eq_zero (ψ i5) hpsi5_mid (eqv i5)
  have hk_one := hkron i5 i5
  rw [hk_zero] at hk_one
  split_ifs at hk_one
  · norm_num at hk_one
  · exact absurd rfl ‹¬ i5 = i5›

end RT1VecCR1Incompatibility

end Papers.arxiv_2506_20188
