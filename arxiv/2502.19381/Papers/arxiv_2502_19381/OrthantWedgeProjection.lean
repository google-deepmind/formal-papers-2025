module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "On a
   geometric extremum problem for convex cones", arXiv:2502.19381,
   https://arxiv.org/abs/2502.19381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Affine.Isometry
public import Papers.arxiv_2502_19381.NonnegOrthant

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Two-Coordinate Wedge Projection and Planar Reduction in the Nonnegative Orthant

Two-coordinate halfspace/wedge infrastructure and orthogonal 2-plane projection reduction for
minimum-length line cuts of `ProperCone.nonnegOrthant (Fin n)`:

* `orthantCoordHalfspace`, `orthantTwoCoordWedge`, `orthantFirstTwoWedge`: coordinate halfspaces
  $L_k = \{x \mid x_k \ge 0\}$ and two-coordinate wedges $Q_{i,j} = \{x \mid x_i, x_j \ge 0\}$.
* `orthantCoordPlane`, `orthantCoordProj`, `orthantCoordProj_eq_starProjection_vadd`: affine
  coordinate 2-plane $\Pi_{i,j}(A)$ through $A$, orthogonal projection $\pi_{i,j}^A$, Pythagorean
  contraction `dist_orthantCoordProj_le`, and projection rigidity `dist_orthantCoordProj_eq_iff`.
* `orthantPlanarMinLine`, `min_segment_orthantTwoCoordWedge`, `orthantPlanarMinLine_comm`: exact
  two-coordinate wedge minimization reducing $\Pi_{i,j}(A) \cap Q_{i,j}$ to Corollary 7
  (`min_segment_nonnegOrthant_finTwo`).

## Source correspondence

* Section 3 (`cone.tex`, lines 434–456, `arXiv:2502.19381v2`):
  two-coordinate wedge projection reduction for Proposition 8 (`\label{dfl}`).
-/

public section

open Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2502_19381

/-! ### Coordinate halfspaces, two-coordinate wedges, and 2-plane orthogonal projection -/

section WedgeProjection

/-- Coordinate halfspace $L_k = \{x \in \mathbb{R}^n \mid 0 \le x_k\}$. -/
def orthantCoordHalfspace (n : ℕ) (k : Fin n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 ≤ x.ofLp k}

/-- Definitional unfolding of `orthantCoordHalfspace`. -/
lemma orthantCoordHalfspace_def (n : ℕ) (k : Fin n) :
    orthantCoordHalfspace n k = {x | 0 ≤ x.ofLp k} := by rfl

@[simp, grind =]
lemma mem_orthantCoordHalfspace_iff {n : ℕ} {k : Fin n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ orthantCoordHalfspace n k ↔ 0 ≤ x.ofLp k := by rw [orthantCoordHalfspace_def]; rfl

/-- Two-coordinate wedge $Q_{i,j} = \{x \in \mathbb{R}^n \mid 0 \le x_i \land 0 \le x_j\}$. -/
def orthantTwoCoordWedge (n : ℕ) (i j : Fin n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 ≤ x.ofLp i ∧ 0 ≤ x.ofLp j}

/-- Definitional unfolding of `orthantTwoCoordWedge`. -/
lemma orthantTwoCoordWedge_def (n : ℕ) (i j : Fin n) :
    orthantTwoCoordWedge n i j = {x | 0 ≤ x.ofLp i ∧ 0 ≤ x.ofLp j} := by rfl

@[simp, grind =]
lemma mem_orthantTwoCoordWedge_iff {n : ℕ} {i j : Fin n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ orthantTwoCoordWedge n i j ↔ 0 ≤ x.ofLp i ∧ 0 ≤ x.ofLp j := by
  rw [orthantTwoCoordWedge_def]; rfl

/-- Coordinate symmetry of `orthantTwoCoordWedge`. -/
lemma orthantTwoCoordWedge_comm (n : ℕ) (i j : Fin n) :
    orthantTwoCoordWedge n i j = orthantTwoCoordWedge n j i := by ext x; simp [and_comm]

/-- `ProperCone.nonnegOrthant (Fin n)` is contained in every `orthantTwoCoordWedge n i j`. -/
lemma nonnegOrthant_subset_orthantTwoCoordWedge (n : ℕ) (i j : Fin n) :
    (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) ⊆
      orthantTwoCoordWedge n i j := fun _ hx ↦
  ⟨ProperCone.mem_nonnegOrthant_iff.mp hx i, ProperCone.mem_nonnegOrthant_iff.mp hx j⟩

/-- The wedge $Q = (\mathbb{R}_0^+)^2 \times \mathbb{R}^{n-2}$ on the first two coordinates. -/
def orthantFirstTwoWedge (n : ℕ) (hn : 2 ≤ n) : Set (EuclideanSpace ℝ (Fin n)) :=
  orthantTwoCoordWedge n ⟨0, by omega⟩ ⟨1, by omega⟩

/-- Definitional unfolding of `orthantFirstTwoWedge`. -/
lemma orthantFirstTwoWedge_def (n : ℕ) (hn : 2 ≤ n) :
    orthantFirstTwoWedge n hn = orthantTwoCoordWedge n ⟨0, by omega⟩ ⟨1, by omega⟩ := by rfl

@[simp, grind =]
lemma mem_orthantFirstTwoWedge_iff {n : ℕ} (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ orthantFirstTwoWedge n hn ↔
      0 ≤ x.ofLp ⟨0, by omega⟩ ∧ 0 ≤ x.ofLp ⟨1, by omega⟩ := by
  rw [orthantFirstTwoWedge_def]; simp

/-- Direction submodule $\mathrm{span}\{e_i, e_j\}$ of the $(i, j)$-coordinate plane. -/
noncomputable def orthantCoordSpan (n : ℕ) (i j : Fin n) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ {stdBasis n i, stdBasis n j}

/-- Definitional unfolding of `orthantCoordSpan`. -/
lemma orthantCoordSpan_def (n : ℕ) (i j : Fin n) :
    orthantCoordSpan n i j = Submodule.span ℝ {stdBasis n i, stdBasis n j} := by rfl

@[simp, grind =]
lemma mem_orthantCoordSpan_iff {n : ℕ} {i j : Fin n} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ orthantCoordSpan n i j ↔ ∀ m : Fin n, m ≠ i → m ≠ j → v.ofLp m = 0 := by
  rw [orthantCoordSpan_def, Submodule.mem_span_pair]
  refine ⟨fun ⟨_, _, hEq⟩ m hmi hmj ↦ by subst hEq; simp [stdBasis_apply, hmi, hmj], fun hv ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; refine ⟨v.ofLp i, 0, WithLp.ofLp_injective 2 (funext fun m ↦ ?_)⟩
    by_cases hmi : m = i <;> simp [stdBasis_apply, hmi, hv m]
  · refine ⟨v.ofLp i, v.ofLp j, WithLp.ofLp_injective 2 (funext fun m ↦ ?_)⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasis_apply]
    split_ifs with h1 h2 <;> simp_all

/-- Membership characterization for the orthogonal complement of `orthantCoordSpan n i j`. -/
lemma mem_orthantCoordSpan_orthogonal_iff {n : ℕ} {i j : Fin n} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ (orthantCoordSpan n i j)ᗮ ↔ w.ofLp i = 0 ∧ w.ofLp j = 0 := by
  rw [Submodule.mem_orthogonal']; refine ⟨fun hw ↦ ?_, fun ⟨hwi, hwj⟩ u hu ↦ ?_⟩
  · have hi := hw (stdBasis n i)
      (by rw [orthantCoordSpan_def]; exact Submodule.subset_span (by simp))
    have hj := hw (stdBasis n j)
      (by rw [orthantCoordSpan_def]; exact Submodule.subset_span (by simp))
    rw [inner_stdBasis_right] at hi hj; exact ⟨hi, hj⟩
  · rw [orthantCoordSpan_def, Submodule.mem_span_pair] at hu; rcases hu with ⟨_, _, rfl⟩
    simp [inner_add_right, real_inner_smul_right, hwi, hwj]

/-- Affine coordinate 2-plane $\Pi_{i,j}(A)$ through $A$ with direction
$\mathrm{span}\{e_i, e_j\}$. -/
noncomputable def orthantCoordPlane (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
  AffineSubspace.mk' A (orthantCoordSpan n i j)

/-- Definitional unfolding of `orthantCoordPlane`. -/
lemma orthantCoordPlane_def (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    orthantCoordPlane n A i j = AffineSubspace.mk' A (orthantCoordSpan n i j) := by rfl

@[simp]
lemma direction_orthantCoordPlane (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    (orthantCoordPlane n A i j).direction = orthantCoordSpan n i j := by
  rw [orthantCoordPlane_def, AffineSubspace.direction_mk']

/-- Base point `A` belongs to `orthantCoordPlane n A i j`. -/
lemma self_mem_orthantCoordPlane (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    A ∈ orthantCoordPlane n A i j := by
  rw [orthantCoordPlane_def]; exact AffineSubspace.self_mem_mk' A (orthantCoordSpan n i j)

instance instNonemptyOrthantCoordPlane (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    Nonempty (orthantCoordPlane n A i j) := ⟨⟨A, self_mem_orthantCoordPlane n A i j⟩⟩

@[simp, grind =]
lemma mem_orthantCoordPlane_iff {n : ℕ} {A x : EuclideanSpace ℝ (Fin n)} {i j : Fin n} :
    x ∈ orthantCoordPlane n A i j ↔ ∀ m : Fin n, m ≠ i → m ≠ j → x.ofLp m = A.ofLp m := by
  rw [orthantCoordPlane_def, AffineSubspace.mem_mk', vsub_eq_sub, mem_orthantCoordSpan_iff]
  exact ⟨fun h m hmi hmj ↦ sub_eq_zero.mp (h m hmi hmj),
    fun h m hmi hmj ↦ sub_eq_zero.mpr (h m hmi hmj)⟩

/-- Orthogonal projection $\pi_{i,j}^A$ onto `orthantCoordPlane n A i j`. -/
noncomputable def orthantCoordProj (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun m ↦ if m = i ∨ m = j then x.ofLp m else A.ofLp m)

/-- Definitional unfolding of `orthantCoordProj`. -/
lemma orthantCoordProj_def (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    orthantCoordProj n A i j x =
      WithLp.toLp 2 (fun m ↦ if m = i ∨ m = j then x.ofLp m else A.ofLp m) := by rfl

@[simp, grind =]
lemma orthantCoordProj_apply (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (m : Fin n) :
    (orthantCoordProj n A i j x).ofLp m =
      if m = i ∨ m = j then x.ofLp m else A.ofLp m := by rw [orthantCoordProj_def]

@[simp]
lemma orthantCoordProj_self (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    orthantCoordProj n A i j A = A := by apply WithLp.ofLp_injective 2; ext m; simp

/-- `orthantCoordProj n A i j x` lies in `orthantCoordPlane n A i j`. -/
lemma orthantCoordProj_mem_plane (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    orthantCoordProj n A i j x ∈ orthantCoordPlane n A i j := by
  rw [mem_orthantCoordPlane_iff]; intro m hmi hmj; simp [hmi, hmj]

/-- Residual `x -ᵥ orthantCoordProj n A i j x` is orthogonal to `orthantCoordPlane n A i j`. -/
lemma orthantCoordProj_vsub_mem_orthogonal (n : ℕ) (A : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    x -ᵥ orthantCoordProj n A i j x ∈ (orthantCoordPlane n A i j).directionᗮ := by
  rw [direction_orthantCoordPlane, vsub_eq_sub, mem_orthantCoordSpan_orthogonal_iff]; simp

/-- `orthantCoordProj n A i j` agrees with the affine orthogonal projection onto
`orthantCoordPlane n A i j` expressed via `Submodule.starProjection`. -/
theorem orthantCoordProj_eq_starProjection_vadd (n : ℕ) (A : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    orthantCoordProj n A i j x =
      (orthantCoordPlane n A i j).direction.starProjection (x -ᵥ A) +ᵥ A := by
  let S := (orthantCoordPlane n A i j).direction
  have hmem : orthantCoordProj n A i j x -ᵥ A ∈ S :=
    (orthantCoordPlane n A i j).vsub_mem_direction
      (orthantCoordProj_mem_plane n A i j x) (self_mem_orthantCoordPlane n A i j)
  have horth : x - orthantCoordProj n A i j x ∈ Sᗮ :=
    orthantCoordProj_vsub_mem_orthogonal n A i j x
  have hstar_self : S.starProjection (orthantCoordProj n A i j x -ᵥ A) =
      orthantCoordProj n A i j x -ᵥ A :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  have hstar_zero : S.starProjection (x - orthantCoordProj n A i j x) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff S).mpr horth
  have hdiff : x -ᵥ A = (orthantCoordProj n A i j x -ᵥ A) +
      (x - orthantCoordProj n A i j x) := by
    rw [vsub_eq_sub, vsub_eq_sub]; abel
  rw [hdiff, map_add, hstar_self, hstar_zero, add_zero, vsub_vadd]

/-- Membership of `orthantCoordProj n A i j x` in `orthantTwoCoordWedge n i j`. -/
lemma mem_orthantTwoCoordWedge_orthantCoordProj (n : ℕ) (A : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    orthantCoordProj n A i j x ∈ orthantTwoCoordWedge n i j ↔
      x ∈ orthantTwoCoordWedge n i j := by simp

/-- Exact Pythagorean identity for `orthantCoordProj`. -/
theorem dist_sq_eq_dist_orthantCoordProj_sq_add (n : ℕ) (A : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) (B C : EuclideanSpace ℝ (Fin n)) :
    dist B C ^ 2 =
      dist (orthantCoordProj n A i j B) (orthantCoordProj n A i j C) ^ 2 +
        ‖(B - orthantCoordProj n A i j B) - (C - orthantCoordProj n A i j C)‖ ^ 2 := by
  set pB := orthantCoordProj n A i j B; set pC := orthantCoordProj n A i j C
  have hu : pB - pC ∈ orthantCoordSpan n i j := by
    rw [← direction_orthantCoordPlane n A i j]
    exact (orthantCoordPlane n A i j).vsub_mem_direction
      (orthantCoordProj_mem_plane n A i j B) (orthantCoordProj_mem_plane n A i j C)
  have horth : ⟪pB - pC, (B - pB) - (C - pC)⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).mp
      (mem_orthantCoordSpan_orthogonal_iff.mpr (by simp [pB, pC])) _ hu
  rw [dist_eq_norm, dist_eq_norm, show B - C = (pB - pC) + ((B - pB) - (C - pC)) by abel,
    norm_add_sq_real, horth]; ring

/-- Projection contraction: `dist (π B) (π C) ≤ dist B C`. -/
theorem dist_orthantCoordProj_le (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (B C : EuclideanSpace ℝ (Fin n)) :
    dist (orthantCoordProj n A i j B) (orthantCoordProj n A i j C) ≤ dist B C := by
  have hsq := dist_sq_eq_dist_orthantCoordProj_sq_add n A i j B C
  nlinarith [sq_nonneg ‖(B - orthantCoordProj n A i j B) - (C - orthantCoordProj n A i j C)‖,
    dist_nonneg (x := orthantCoordProj n A i j B) (y := orthantCoordProj n A i j C),
    dist_nonneg (x := B) (y := C)]

/-- Projection rigidity: for `A ∈ segment ℝ B C`, `dist (π B) (π C) = dist B C` iff
`π B = B ∧ π C = C`. -/
theorem dist_orthantCoordProj_eq_iff {n : ℕ} {A B C : EuclideanSpace ℝ (Fin n)} {i j : Fin n}
    (hA : A ∈ segment ℝ B C) :
    dist (orthantCoordProj n A i j B) (orthantCoordProj n A i j C) = dist B C ↔
      orthantCoordProj n A i j B = B ∧ orthantCoordProj n A i j C = C := by
  refine ⟨fun hdist ↦ ?_, fun ⟨hB, hC⟩ ↦ by rw [hB, hC]⟩
  have hsq := dist_sq_eq_dist_orthantCoordProj_sq_add n A i j B C; rw [hdist] at hsq
  have hsub : B - orthantCoordProj n A i j B = C - orthantCoordProj n A i j C :=
    sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith [norm_nonneg ((B - orthantCoordProj n A i j B) -
        (C - orthantCoordProj n A i j C))]))
  rcases segment_eq_image ℝ B C ▸ hA with ⟨t, _, htA⟩; dsimp only at htA
  have hproj_comb : orthantCoordProj n A i j ((1 - t) • B + t • C) =
      (1 - t) • orthantCoordProj n A i j B + t • orthantCoordProj n A i j C := by
    apply WithLp.ofLp_injective 2; ext m; by_cases h : m = i ∨ m = j <;> simp [h]; ring
  have hcomb : (0 : EuclideanSpace ℝ (Fin n)) = B - orthantCoordProj n A i j B := by
    calc (0 : EuclideanSpace ℝ (Fin n)) = A - orthantCoordProj n A i j A := by simp
      _ = ((1 - t) • B + t • C) - orthantCoordProj n A i j ((1 - t) • B + t • C) := by rw [htA]
      _ = (1 - t) • (B - orthantCoordProj n A i j B) + t • (C - orthantCoordProj n A i j C) := by
            rw [hproj_comb]; module
      _ = B - orthantCoordProj n A i j B := by rw [← hsub, ← add_smul, sub_add_cancel, one_smul]
  exact ⟨(sub_eq_zero.mp hcomb.symm).symm, (sub_eq_zero.mp (hsub.symm.trans hcomb.symm)).symm⟩

/-- Linear map extracting coordinates `(i, j)` of `x ∈ ℝⁿ` as a vector in `ℝ²`. -/
noncomputable def orthantPlaneToFinTwo (n : ℕ) (i j : Fin n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x.ofLp i, x.ofLp j]
  map_add' _ _ := by apply WithLp.ofLp_injective 2; ext k; fin_cases k <;> simp
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; ext k; fin_cases k <;> simp

@[simp, grind =]
lemma orthantPlaneToFinTwo_apply_zero (n : ℕ) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (orthantPlaneToFinTwo n i j x).ofLp 0 = x.ofLp i := by rfl

@[simp, grind =]
lemma orthantPlaneToFinTwo_apply_one (n : ℕ) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (orthantPlaneToFinTwo n i j x).ofLp 1 = x.ofLp j := by rfl

private noncomputable def orthantPlaneEmbedLinearIso (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearMap :=
    { toFun := fun y ↦ y.ofLp 0 • stdBasis n i + y.ofLp 1 • stdBasis n j
      map_add' := fun _ _ ↦ by simp [add_smul]; abel
      map_smul' := fun _ _ ↦ by simp [mul_smul, smul_add] }
  norm_map' y := by
    have horth := orthonormal_stdBasis n
    have hsq : ‖y.ofLp 0 • stdBasis n i + y.ofLp 1 • stdBasis n j‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
        horth.inner_eq_zero hij, mul_zero, mul_zero, mul_zero, add_zero,
        norm_smul, norm_smul, horth.norm_eq_one i, horth.norm_eq_one j, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity), Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
private lemma orthantPlaneEmbedLinearIso_apply (n : ℕ) {i j : Fin n} (hij : i ≠ j)
    (y : EuclideanSpace ℝ (Fin 2)) (m : Fin n) :
    (orthantPlaneEmbedLinearIso n hij y).ofLp m =
      if m = i then y.ofLp 0 else if m = j then y.ofLp 1 else 0 := by
  change (y.ofLp 0 • stdBasis n i + y.ofLp 1 • stdBasis n j).ofLp m = _
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasis_apply]
  split_ifs with h1 h2 <;> simp_all

/-- Isometric affine equivalence between `orthantCoordPlane n A i j` and
`EuclideanSpace ℝ (Fin 2)` sending `x` to `![x_i, x_j]`. -/
noncomputable def orthantCoordPlaneIso (n : ℕ) (A : EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    orthantCoordPlane n A i j ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  have hleft : ∀ v : orthantCoordSpan n i j,
      orthantPlaneEmbedLinearIso n hij (orthantPlaneToFinTwo n i j v.1) = v.1 := fun v ↦ by
    apply WithLp.ofLp_injective 2; ext m; simp only [orthantPlaneEmbedLinearIso_apply]
    split_ifs with h1 h2
    · subst h1; rfl
    · subst h2; rfl
    · exact ((mem_orthantCoordSpan_iff.mp v.2) m h1 h2).symm
  AffineIsometryEquiv.mk' (fun p ↦ orthantPlaneToFinTwo n i j p.1)
    ((LinearIsometryEquiv.ofEq _ _ (direction_orthantCoordPlane n A i j)).trans
      (LinearIsometryEquiv.ofBounds
        { toFun := fun v ↦ orthantPlaneToFinTwo n i j v.1
          map_add' := fun u v ↦ (orthantPlaneToFinTwo n i j).map_add u.1 v.1
          map_smul' := fun c v ↦ (orthantPlaneToFinTwo n i j).map_smul c v.1
          invFun := fun y ↦ ⟨orthantPlaneEmbedLinearIso n hij y, by
            rw [mem_orthantCoordSpan_iff]; intro m hmi hmj; simp [hmi, hmj]⟩
          left_inv := fun v ↦ Subtype.ext (hleft v)
          right_inv := fun y ↦ by
            apply WithLp.ofLp_injective 2; ext k; fin_cases k <;> simp [hij.symm] }
        (fun v ↦ ((orthantPlaneEmbedLinearIso n hij).norm_map _ |>.symm.trans
          (congrArg norm (hleft v))).le)
        (fun y ↦ (orthantPlaneEmbedLinearIso n hij).norm_map y |>.le)))
    ⟨A, self_mem_orthantCoordPlane n A i j⟩ fun p ↦ by
      change orthantPlaneToFinTwo n i j p.1 =
        orthantPlaneToFinTwo n i j (p.1 - A) + orthantPlaneToFinTwo n i j A
      rw [← map_add, sub_add_cancel]

@[simp]
lemma orthantCoordPlaneIso_apply (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) {i j : Fin n}
    (hij : i ≠ j) (p : orthantCoordPlane n A i j) :
    orthantCoordPlaneIso n A hij p = orthantPlaneToFinTwo n i j p.1 := by rfl

private noncomputable def orthantPlaneLiftIso (n : ℕ) (A : EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := A + orthantPlaneEmbedLinearIso n hij (y - orthantPlaneToFinTwo n i j A)
  linear := (orthantPlaneEmbedLinearIso n hij).toLinearMap
  map_vadd' y v := by
    change A + orthantPlaneEmbedLinearIso n hij ((v + y) - orthantPlaneToFinTwo n i j A) =
      orthantPlaneEmbedLinearIso n hij v +
        (A + orthantPlaneEmbedLinearIso n hij (y - orthantPlaneToFinTwo n i j A))
    rw [show (v + y) - orthantPlaneToFinTwo n i j A =
        v + (y - orthantPlaneToFinTwo n i j A) by abel, map_add]; abel
  norm_map := (orthantPlaneEmbedLinearIso n hij).norm_map

@[simp]
private lemma orthantPlaneLiftIso_apply (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) {i j : Fin n}
    (hij : i ≠ j) (y : EuclideanSpace ℝ (Fin 2)) (m : Fin n) :
    (orthantPlaneLiftIso n A hij y).ofLp m =
      if m = i then y.ofLp 0 else if m = j then y.ofLp 1 else A.ofLp m := by
  change (A + orthantPlaneEmbedLinearIso n hij (y - orthantPlaneToFinTwo n i j A)).ofLp m = _
  rw [PiLp.add_apply, orthantPlaneEmbedLinearIso_apply]
  split_ifs with h1 h2 <;> simp_all

@[simp]
private lemma orthantPlaneLiftIso_toFinTwo (n : ℕ) (A : EuclideanSpace ℝ (Fin n)) {i j : Fin n}
    (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin n)) :
    orthantPlaneLiftIso n A hij (orthantPlaneToFinTwo n i j x) = orthantCoordProj n A i j x := by
  apply WithLp.ofLp_injective 2; ext m
  simp only [orthantPlaneLiftIso_apply, orthantCoordProj_apply]
  split_ifs with h1 h2 <;> simp_all

/-- Lift of the unique planar minimum-length line through `![A_i, A_j]` into
`orthantCoordPlane n A i j`. -/
noncomputable def orthantPlanarMinLine (n : ℕ) (A : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) (hij : i ≠ j) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Convex.coneHyperplaneAffine
    (orthantStationaryNormal 2 (orthantPlaneToFinTwo n i j A))).map
    (orthantPlaneLiftIso n A hij).toAffineMap

private lemma orthantPlanarMinLine_def (n : ℕ) (A : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) (hij : i ≠ j) :
    orthantPlanarMinLine n A i j hij =
      (Convex.coneHyperplaneAffine
        (orthantStationaryNormal 2 (orthantPlaneToFinTwo n i j A))).map
        (orthantPlaneLiftIso n A hij).toAffineMap := by
  rfl

/-- Membership characterization for `orthantPlanarMinLine`. -/
@[simp]
lemma mem_orthantPlanarMinLine_iff {n : ℕ} {A x : EuclideanSpace ℝ (Fin n)} {i j : Fin n}
    (hij : i ≠ j) :
    x ∈ orthantPlanarMinLine n A i j hij ↔
      x ∈ orthantCoordPlane n A i j ∧
        orthantPlaneToFinTwo n i j x ∈
          Convex.coneHyperplaneAffine
            (orthantStationaryNormal 2 (orthantPlaneToFinTwo n i j A)) := by
  rw [orthantPlanarMinLine_def, AffineSubspace.mem_map]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun ⟨hxP, hxC⟩ ↦ ⟨orthantPlaneToFinTwo n i j x, hxC, ?_⟩⟩
  · subst hyx; refine ⟨?_, ?_⟩
    · rw [mem_orthantCoordPlane_iff]; intro m hmi hmj
      change (orthantPlaneLiftIso n A hij y).ofLp m = A.ofLp m; simp [hmi, hmj]
    · convert hy using 1
      apply WithLp.ofLp_injective 2; ext k; fin_cases k <;> simp [hij.symm]
  · change orthantPlaneLiftIso n A hij (orthantPlaneToFinTwo n i j x) = x
    rw [orthantPlaneLiftIso_toFinTwo]
    apply WithLp.ofLp_injective 2; ext m; simp only [orthantCoordProj_apply]
    split_ifs with hm
    · rfl
    · push Not at hm; exact (mem_orthantCoordPlane_iff.mp hxP m hm.1 hm.2).symm

/-- `orthantPlanarMinLine n A i j hij` lies in `orthantCoordPlane n A i j`. -/
lemma orthantPlanarMinLine_le_plane (n : ℕ) (A : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) (hij : i ≠ j) :
    orthantPlanarMinLine n A i j hij ≤ orthantCoordPlane n A i j := by
  rintro x ⟨y, _, rfl⟩; rw [mem_orthantCoordPlane_iff]; intro m hmi hmj
  change (orthantPlaneLiftIso n A hij y).ofLp m = A.ofLp m; simp [hmi, hmj]

private lemma affineMap_image_segment {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) (B C : E) :
    (f : E → F) '' segment ℝ B C = segment ℝ (f B) (f C) := by
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap, ← image_comp]
  exact image_congr fun t _ ↦ f.apply_lineMap B C t

private lemma mem_mk'_span_singleton_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P u x : E} : x ∈ AffineSubspace.mk' P (ℝ ∙ u) ↔ ∃ t : ℝ, P + t • u = x := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht]; abel⟩, fun ⟨t, ht⟩ ↦ ⟨t, by rw [← ht]; abel⟩⟩

/-- Any 1-dimensional affine subspace containing distinct points `B ≠ C` equals
`affineSpan ℝ {B, C}`. -/
lemma eq_affineSpan_pair_of_finrank_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {l : AffineSubspace ℝ E}
    (hl_dim : Module.finrank ℝ l.direction = 1) {B C : E} (hB : B ∈ l) (hC : C ∈ l)
    (hBC : B ≠ C) : l = affineSpan ℝ {B, C} := by
  have hle : affineSpan ℝ ({B, C} : Set E) ≤ l :=
    affineSpan_le.mpr (insert_subset hB (singleton_subset_iff.mpr hC))
  have hdir : (affineSpan ℝ ({B, C} : Set E)).direction = l.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
      (by rw [direction_affineSpan, vectorSpan_pair,
            finrank_span_singleton (vsub_ne_zero.mpr hBC), hl_dim])
  exact ((AffineSubspace.eq_iff_direction_eq_of_mem
    (mem_affineSpan ℝ (by simp)) hB).mpr hdir).symm

/-- Two equal closed segments `segment ℝ P Q = segment ℝ B C` share the same unordered
endpoints. -/
lemma eq_or_eq_swap_of_segment_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Q B C : E} (h : segment ℝ P Q = segment ℝ B C) :
    (B = P ∧ C = Q) ∨ (B = Q ∧ C = P) := by
  by_cases hPQ : P = Q
  · subst hPQ; exact Or.inl ⟨by simpa [segment_same] using h.symm.subset (left_mem_segment ℝ B C),
      by simpa [segment_same] using h.symm.subset (right_mem_segment ℝ B C)⟩
  · rcases segment_eq_image' ℝ P Q ▸ h.symm.subset (left_mem_segment ℝ B C) with ⟨s₁, hs₁, hB⟩
    rcases segment_eq_image' ℝ P Q ▸ h.symm.subset (right_mem_segment ℝ B C) with ⟨s₂, hs₂, hC⟩
    rcases segment_eq_image' ℝ B C ▸ h.subset (left_mem_segment ℝ P Q) with ⟨t₁, ht₁, hP⟩
    rcases segment_eq_image' ℝ B C ▸ h.subset (right_mem_segment ℝ P Q) with ⟨t₂, ht₂, hQ⟩
    dsimp only at hB hC hP hQ
    have hmul : ((t₂ - t₁) * (s₂ - s₁) - 1) • (Q - P) = 0 := by
      have hCB : C - B = (s₂ - s₁) • (Q - P) := by rw [← hB, ← hC]; module
      have hQP : Q - P = (t₂ - t₁) • (C - B) := by rw [← hP, ← hQ]; module
      rw [hCB, smul_smul] at hQP; rw [sub_smul, one_smul, ← hQP, sub_self]
    have hprod : (t₂ - t₁) * (s₂ - s₁) = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (Ne.symm hPQ)))
    rcases le_or_gt 0 (s₂ - s₁) with hnn | hneg
    · left; exact ⟨by rw [← hB, show s₁ = 0 by nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, ht₁.1,
          ht₁.2, ht₂.1, ht₂.2], zero_smul, add_zero],
        by rw [← hC, show s₂ = 1 by nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, ht₁.1,
          ht₁.2, ht₂.1, ht₂.2], one_smul]; abel⟩
    · right; exact ⟨by rw [← hB, show s₁ = 1 by nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, ht₁.1,
          ht₁.2, ht₂.1, ht₂.2], one_smul]; abel,
        by rw [← hC, show s₂ = 0 by nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, ht₁.1,
          ht₁.2, ht₂.1, ht₂.2], zero_smul, add_zero]⟩

/-- A nontrivial ray `{P + t • v | t ≥ 0}` (`v ≠ 0`) cannot be contained in a closed
segment. -/
lemma not_ray_subset_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P B C : E) {v : E} (hv : v ≠ 0)
    (hray : ∀ t : ℝ, 0 ≤ t → P + t • v ∈ segment ℝ B C) : False := by
  have hcomp : IsCompact (segment ℝ B C) :=
    segment_eq_image' ℝ B C ▸ isCompact_Icc.image (continuous_const.add (continuous_id.smul
      continuous_const))
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : E)
  have hR0 : 0 ≤ R := (norm_nonneg B).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR (left_mem_segment ℝ B C))
  let t : ℝ := (R + ‖P‖ + 1) / ‖v‖
  have ht : 0 < t := div_pos (by linarith [norm_nonneg P]) (norm_pos_iff.mpr hv)
  have hnorm := hR (hray t ht.le); rw [Metric.mem_closedBall, dist_zero_right] at hnorm
  have htv : ‖t • v‖ = R + ‖P‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]; dsimp only [t]
    field_simp [(norm_pos_iff.mpr hv).ne']
  have htri : ‖t • v‖ ≤ ‖P + t • v‖ + ‖P‖ := by
    simpa [show (P + t • v) - P = t • v by abel] using norm_sub_le (P + t • v) P
  linarith

/-- Parametric presentation `l = AffineSubspace.mk' A (ℝ ∙ u)` of a 1-dimensional affine
subspace through `A`. -/
lemma exists_dir_mk'_of_finrank_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {l : AffineSubspace ℝ E} {A : E}
    (hl_dim : Module.finrank ℝ l.direction = 1) (hA : A ∈ l) :
    ∃ u : E, u ∈ l.direction ∧ u ≠ 0 ∧ l = AffineSubspace.mk' A (ℝ ∙ u) := by
  obtain ⟨u, hu_dir, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot : l.direction = ⊥ ↦ by rw [hbot, finrank_bot] at hl_dim; omega)
  exact ⟨u, hu_dir, hu_ne, by
    rw [Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hu_dir)
      (by rw [finrank_span_singleton hu_ne, hl_dim]), AffineSubspace.mk'_eq hA]⟩

/-- Exact parameter interval and endpoint coordinate zeros for the cut of
`ProperCone.nonnegOrthant (Fin n)` by a line `AffineSubspace.mk' P (ℝ ∙ u)` through an interior
point `P` when `u` has both strictly positive and strictly negative coordinates. -/
lemma orthant_line_cut_interval {n : ℕ} {P u : EuclideanSpace ℝ (Fin n)}
    (hP : P ∈ interior (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))))
    (hS_pos : (Finset.univ.filter (fun k : Fin n ↦ 0 < u.ofLp k)).Nonempty)
    (hS_neg : (Finset.univ.filter (fun k : Fin n ↦ u.ofLp k < 0)).Nonempty) :
    let t₁ := (Finset.univ.filter (fun k : Fin n ↦ 0 < u.ofLp k)).sup' hS_pos
      (fun k ↦ -P.ofLp k / u.ofLp k)
    let t₂ := (Finset.univ.filter (fun k : Fin n ↦ u.ofLp k < 0)).inf' hS_neg
      (fun k ↦ -P.ofLp k / u.ofLp k)
    t₁ < 0 ∧ 0 < t₂ ∧
      (∃ i : Fin n, 0 < u.ofLp i ∧ t₁ = -P.ofLp i / u.ofLp i ∧ (P + t₁ • u).ofLp i = 0) ∧
      (∃ j : Fin n, u.ofLp j < 0 ∧ t₂ = -P.ofLp j / u.ofLp j ∧ (P + t₂ • u).ofLp j = 0) ∧
      (ProperCone.nonnegOrthant (Fin n) : Set _) ∩
        (AffineSubspace.mk' P (ℝ ∙ u) : Set _) = segment ℝ (P + t₁ • u) (P + t₂ • u) := by
  let S_pos := Finset.univ.filter (fun k : Fin n ↦ 0 < u.ofLp k)
  let S_neg := Finset.univ.filter (fun k : Fin n ↦ u.ofLp k < 0)
  let t₁ := S_pos.sup' hS_pos (fun k ↦ -P.ofLp k / u.ofLp k)
  let t₂ := S_neg.inf' hS_neg (fun k ↦ -P.ofLp k / u.ofLp k)
  have hP_pos := ProperCone.mem_interior_nonnegOrthant_iff.mp hP
  obtain ⟨i, hi_mem, hi_eq⟩ := S_pos.exists_mem_eq_sup' hS_pos (fun k ↦ -P.ofLp k / u.ofLp k)
  obtain ⟨j, hj_mem, hj_eq⟩ := S_neg.exists_mem_eq_inf' hS_neg (fun k ↦ -P.ofLp k / u.ofLp k)
  have hui : 0 < u.ofLp i := (Finset.mem_filter.mp hi_mem).2
  have huj : u.ofLp j < 0 := (Finset.mem_filter.mp hj_mem).2
  have ht₁_neg : t₁ < 0 := by
    change S_pos.sup' hS_pos _ < 0; rw [hi_eq]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hP_pos i)) hui
  have ht₂_pos : 0 < t₂ := by
    change 0 < S_neg.inf' hS_neg _; rw [hj_eq]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos (hP_pos j)) huj
  have hmem_K : ∀ t : ℝ, P + t • u ∈ ProperCone.nonnegOrthant (Fin n) ↔ t ∈ Icc t₁ t₂ := by
    intro t; rw [ProperCone.mem_nonnegOrthant_iff, mem_Icc]
    refine ⟨fun ht ↦ ⟨Finset.sup'_le_iff _ _ |>.mpr fun k hk ↦ (div_le_iff₀
        (Finset.mem_filter.mp hk).2).mpr (by have := ht k; simp only [PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul] at this; linarith),
      Finset.le_inf'_iff _ _ |>.mpr fun k hk ↦ (le_div_iff_of_neg
        (Finset.mem_filter.mp hk).2).mpr (by have := ht k; simp only [PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul] at this; linarith)⟩, fun ⟨ht₁, ht₂⟩ k ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases lt_trichotomy (u.ofLp k) 0 with hk_neg | hk0 | hk_pos
    · have := (le_div_iff_of_neg hk_neg).mp
        (ht₂.trans (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_neg⟩)))
      linarith
    · rw [hk0, mul_zero, add_zero]; exact (hP_pos k).le
    · have := (div_le_iff₀ hk_pos).mp ((Finset.le_sup' (f := fun m ↦ -P.ofLp m / u.ofLp m)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_pos⟩)).trans ht₁)
      linarith
  refine ⟨ht₁_neg, ht₂_pos,
    ⟨i, hui, hi_eq, by change P.ofLp i + S_pos.sup' hS_pos _ * u.ofLp i = 0
                       rw [hi_eq, div_mul_cancel₀ _ hui.ne']; ring⟩,
    ⟨j, huj, hj_eq, by change P.ofLp j + S_neg.inf' hS_neg _ * u.ofLp j = 0
                       rw [hj_eq, div_mul_cancel₀ _ huj.ne]; ring⟩, ?_⟩
  ext x; simp only [mem_inter_iff, SetLike.mem_coe, mem_mk'_span_singleton_iff, segment_eq_image]
  refine ⟨fun ⟨hxK, ⟨t, htx⟩⟩ ↦ ?_, fun ⟨s, hs, hsx⟩ ↦ ?_⟩
  · subst htx; have ht_mem := (hmem_K t).mp hxK; have hdiff : 0 < t₂ - t₁ := by linarith
    refine ⟨(t - t₁) / (t₂ - t₁), ⟨div_nonneg (by linarith [ht_mem.1]) hdiff.le,
      (div_le_one hdiff).mpr (by linarith [ht_mem.2])⟩, ?_⟩
    dsimp only
    calc (1 - (t - t₁) / (t₂ - t₁)) • (P + t₁ • u) + ((t - t₁) / (t₂ - t₁)) • (P + t₂ • u)
        = ((1 - (t - t₁) / (t₂ - t₁)) + (t - t₁) / (t₂ - t₁)) • P +
            ((1 - (t - t₁) / (t₂ - t₁)) * t₁ + ((t - t₁) / (t₂ - t₁)) * t₂) • u := by module
      _ = P + t • u := by
            rw [sub_add_cancel, one_smul,
              show (1 - (t - t₁) / (t₂ - t₁)) * t₁ + ((t - t₁) / (t₂ - t₁)) * t₂ = t by
                field_simp [hdiff.ne']; ring]
  · subst hsx; dsimp only; let t := (1 - s) * t₁ + s * t₂
    rw [show (1 - s) • (P + t₁ • u) + s • (P + t₂ • u) = P + t • u by dsimp [t]; module]
    exact ⟨(hmem_K t).mpr ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩, ⟨t, rfl⟩⟩

/-- **Minimum-length cut of a two-coordinate wedge**: for distinct indices `i ≠ j` in `Fin n`
and `A` with `0 < A_i` and `0 < A_j`, `orthantPlanarMinLine n A i j hij` uniquely minimizes the
length of a segment cut from `orthantTwoCoordWedge n i j` by a 1-dimensional affine line through
`A`, with minimal length `(A_i ^ (2 / 3) + A_j ^ (2 / 3)) ^ (3 / 2)`, and lies inside
`ProperCone.nonnegOrthant (Fin n)` whenever `A ∈ ProperCone.nonnegOrthant (Fin n)`. -/
theorem min_segment_orthantTwoCoordWedge {n : ℕ} {A : EuclideanSpace ℝ (Fin n)}
    {i j : Fin n} (hij : i ≠ j) (hi : 0 < A.ofLp i) (hj : 0 < A.ofLp j) :
    let L : ℝ := (A.ofLp i ^ (2 / 3 : ℝ) + A.ofLp j ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
    let l₀ := orthantPlanarMinLine n A i j hij
    (∀ (l : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (B C : EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ l.direction = 1 → A ∈ l →
      orthantTwoCoordWedge n i j ∩ (l : Set (EuclideanSpace ℝ (Fin n))) = segment ℝ B C →
      B ≠ C ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ l ∧
      L ≤ dist (orthantCoordProj n A i j B) (orthantCoordProj n A i j C) ∧
      dist (orthantCoordProj n A i j B) (orthantCoordProj n A i j C) ≤ dist B C ∧
      L ≤ dist B C ∧ (dist B C = L ↔ l = l₀)) ∧
    (Module.finrank ℝ l₀.direction = 1 ∧ A ∈ l₀ ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ l₀ ∧
      ∃ B₀ C₀ : EuclideanSpace ℝ (Fin n),
        orthantTwoCoordWedge n i j ∩ (l₀ : Set (EuclideanSpace ℝ (Fin n))) = segment ℝ B₀ C₀ ∧
        B₀ ≠ C₀ ∧ dist B₀ C₀ = L ∧
        (A ∈ ProperCone.nonnegOrthant (Fin n) →
          segment ℝ B₀ C₀ ⊆ (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) ∧
          (ProperCone.nonnegOrthant (Fin n) : Set (EuclideanSpace ℝ (Fin n))) ∩
            (l₀ : Set (EuclideanSpace ℝ (Fin n))) = segment ℝ B₀ C₀)) := by
  let L : ℝ := (A.ofLp i ^ (2 / 3 : ℝ) + A.ofLp j ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)
  let l₀ := orthantPlanarMinLine n A i j hij
  let A₂ := orthantPlaneToFinTwo n i j A; let lift := orthantPlaneLiftIso n A hij
  have hA₂ : A₂ ∈ interior (ProperCone.nonnegOrthant (Fin 2) : Set _) :=
    ProperCone.mem_interior_nonnegOrthant_iff.mpr fun k ↦ by fin_cases k <;> assumption
  have hplanar := min_segment_nonnegOrthant_finTwo hA₂
  have hL_eq : (A₂.ofLp 0 ^ (2 / 3 : ℝ) + A₂.ofLp 1 ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = L := rfl
  obtain ⟨l₂, B₂, C₂, hl₂_dim, hA₂_mem, h0_l₂, hseg₂, _, hl₂_coe, hdist₂, _⟩ := hplanar.2
  have hb₀_ne : orthantStationaryNormal 2 A₂ ≠ 0 := fun h0 ↦ by
    have hadm := (orthantStationaryNormal_mem_admissibleVectors (le_refl 2) hA₂).2
    rw [Convex.mem_coneHyperplane, h0, inner_zero_left] at hadm; norm_num at hadm
  have hcoe_eq : ∀ s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      (s : Set _) = Convex.coneHyperplane (orthantStationaryNormal 2 A₂) →
      s = Convex.coneHyperplaneAffine (orthantStationaryNormal 2 A₂) := fun s hs ↦ by
    ext y; change y ∈ (s : Set _) ↔
      y ∈ (Convex.coneHyperplaneAffine (orthantStationaryNormal 2 A₂) : Set _)
    rw [hs, Convex.coe_coneHyperplaneAffine hb₀_ne]
  have hl₂_eq := hcoe_eq l₂ hl₂_coe
  have hl₀_map : l₀ = l₂.map lift.toAffineMap := by
    dsimp only [l₀]; rw [orthantPlanarMinLine_def]
    exact congrArg (·.map lift.toAffineMap) hl₂_eq.symm
  have hl₀_dim : Module.finrank ℝ l₀.direction = 1 := by
    rw [hl₀_map, AffineSubspace.map_direction]
    change Module.finrank ℝ (l₂.direction.map (orthantPlaneEmbedLinearIso n hij).toLinearMap) = 1
    rw [(Submodule.equivMapOfInjective _ (orthantPlaneEmbedLinearIso n hij).injective
      l₂.direction).symm.finrank_eq, hl₂_dim]
  have hA_l₀ : A ∈ l₀ := by rw [hl₀_map]; exact ⟨A₂, hA₂_mem, by simp [lift, A₂]⟩
  have h0_l₀ : (0 : EuclideanSpace ℝ (Fin n)) ∉ l₀ := fun h0_mem ↦ by
    rw [hl₀_map] at h0_mem; rcases h0_mem with ⟨y, hy_mem, hy_eq⟩
    have hy0 : y = 0 := WithLp.ofLp_injective 2 (funext fun k ↦ by
      fin_cases k
      · simpa [lift] using congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hy_eq
      · simpa [lift, hij.symm] using
          congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp j) hy_eq)
    exact h0_l₂ (hy0 ▸ hy_mem)
  let B₀ := lift B₂; let C₀ := lift C₂
  have hseg₀ : orthantTwoCoordWedge n i j ∩ (l₀ : Set _) = segment ℝ B₀ C₀ := by
    have himg : (lift.toAffineMap : _ → _) ''
        ((ProperCone.nonnegOrthant (Fin 2) : Set _) ∩ (l₂ : Set _)) =
        orthantTwoCoordWedge n i j ∩ (l₀ : Set _) := by
      ext x; simp only [mem_image, mem_inter_iff, SetLike.mem_coe, hl₀_map,
        AffineSubspace.mem_map]
      refine ⟨fun ⟨y, ⟨hyK, hyl⟩, hEq⟩ ↦ ⟨?_, ⟨y, hyl, hEq⟩⟩,
        fun ⟨hxW, ⟨y, hyl, hEq⟩⟩ ↦ ⟨y, ⟨?_, hyl⟩, hEq⟩⟩
      · subst hEq; rw [mem_orthantTwoCoordWedge_iff]
        change 0 ≤ (lift y).ofLp i ∧ 0 ≤ (lift y).ofLp j
        simp [lift, hij.symm, ProperCone.mem_nonnegOrthant_iff.mp hyK 0,
          ProperCone.mem_nonnegOrthant_iff.mp hyK 1]
      subst hEq; change 0 ≤ (lift y).ofLp i ∧ 0 ≤ (lift y).ofLp j at hxW
      simp only [lift, orthantPlaneLiftIso_apply, ↓reduceIte, hij.symm] at hxW
      exact ProperCone.mem_nonnegOrthant_iff.mpr fun k ↦ by
        fin_cases k <;> [exact hxW.1; exact hxW.2]
    rw [← himg, hseg₂, affineMap_image_segment]; rfl
  have hdist₀ : dist B₀ C₀ = L := by dsimp only [B₀, C₀]; rw [lift.dist_map, hdist₂, hL_eq]
  have hBC₀ : B₀ ≠ C₀ := by rw [← dist_ne_zero, hdist₀]; exact (by positivity : (0 : ℝ) < L).ne'
  have hK_sub : A ∈ ProperCone.nonnegOrthant (Fin n) →
      segment ℝ B₀ C₀ ⊆ (ProperCone.nonnegOrthant (Fin n) : Set _) ∧
      (ProperCone.nonnegOrthant (Fin n) : Set _) ∩ (l₀ : Set _) = segment ℝ B₀ C₀ := fun hAK ↦ by
    have hsub : segment ℝ B₀ C₀ ⊆ (ProperCone.nonnegOrthant (Fin n) : Set _) := fun x hx ↦ by
      rcases (hseg₂ ▸ affineMap_image_segment lift.toAffineMap B₂ C₂ ▸ hx) with ⟨y, ⟨hyK, _⟩, rfl⟩
      refine ProperCone.mem_nonnegOrthant_iff.mpr fun m ↦ ?_
      change 0 ≤ (lift y).ofLp m; simp only [lift, orthantPlaneLiftIso_apply]
      split_ifs with h1 h2
      · exact ProperCone.mem_nonnegOrthant_iff.mp hyK 0
      · exact ProperCone.mem_nonnegOrthant_iff.mp hyK 1
      · exact ProperCone.mem_nonnegOrthant_iff.mp hAK m
    exact ⟨hsub, Subset.antisymm
      ((inter_subset_inter_left _ (nonnegOrthant_subset_orthantTwoCoordWedge n i j)).trans
        hseg₀.le) (subset_inter hsub (hseg₀ ▸ inter_subset_right))⟩
  refine ⟨?_, ⟨hl₀_dim, hA_l₀, h0_l₀, B₀, C₀, hseg₀, hBC₀, hdist₀, hK_sub⟩⟩
  intro l B C hl_dim hA_mem hseg
  obtain ⟨u, _, hu_ne, hl_mk⟩ := exists_dir_mk'_of_finrank_one hl_dim hA_mem
  have hnot_nonneg : ¬(0 ≤ u.ofLp i ∧ 0 ≤ u.ofLp j) := fun ⟨hui, huj⟩ ↦
    not_ray_subset_segment A B C hu_ne fun t ht ↦ hseg.subset
      ⟨⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith,
        by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith⟩,
        hl_mk ▸ mem_mk'_span_singleton_iff.mpr ⟨t, rfl⟩⟩
  let u₂ := orthantPlaneToFinTwo n i j u
  have hu₂_ne : u₂ ≠ 0 := fun hu₂0 ↦ by
    have hi0 : u.ofLp i = 0 := by
      simpa [u₂] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hu₂0
    have hj0 : u.ofLp j = 0 := by
      simpa [u₂] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hu₂0
    exact hnot_nonneg ⟨hi0.ge, hj0.ge⟩
  let l₂' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := AffineSubspace.mk' A₂ (ℝ ∙ u₂)
  have hl₂'_dim : Module.finrank ℝ l₂'.direction = 1 := by
    rw [AffineSubspace.direction_mk', finrank_span_singleton hu₂_ne]
  let f := (orthantPlaneToFinTwo n i j).toAffineMap
  have hseg₂' : (ProperCone.nonnegOrthant (Fin 2) : Set _) ∩ (l₂' : Set _) =
      segment ℝ (f B) (f C) := by
    have himg : (f : _ → _) '' (orthantTwoCoordWedge n i j ∩ (l : Set _)) =
        (ProperCone.nonnegOrthant (Fin 2) : Set _) ∩ (l₂' : Set _) := by
      ext y; simp only [mem_image, mem_inter_iff, SetLike.mem_coe]; refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨hxW, hxl⟩, rfl⟩
        rcases mem_mk'_span_singleton_iff.mp (hl_mk ▸ hxl) with ⟨t, rfl⟩
        exact ⟨ProperCone.mem_nonnegOrthant_iff.mpr fun k ↦ by
          fin_cases k <;> [exact hxW.1; exact hxW.2],
          mem_mk'_span_singleton_iff.mpr ⟨t, by simp [A₂, u₂, f]⟩⟩
      · rintro ⟨hyK, hyl₂⟩; rcases mem_mk'_span_singleton_iff.mp hyl₂ with ⟨t, rfl⟩
        refine ⟨A + t • u, ⟨?_, hl_mk ▸ mem_mk'_span_singleton_iff.mpr ⟨t, rfl⟩⟩,
          by simp [A₂, u₂, f]⟩
        simpa [A₂, u₂] using And.intro (ProperCone.mem_nonnegOrthant_iff.mp hyK 0)
          (ProperCone.mem_nonnegOrthant_iff.mp hyK 1)
    rw [← himg, hseg, affineMap_image_segment]
  have h2d := hplanar.1 l₂' (f B) (f C) hl₂'_dim (AffineSubspace.self_mem_mk' A₂ (ℝ ∙ u₂)) hseg₂'
  have hf_dist : dist (f B) (f C) =
      dist (orthantCoordProj n A i j B) (orthantCoordProj n A i j C) := by
    change dist (orthantPlaneToFinTwo n i j B) (orthantPlaneToFinTwo n i j C) = _
    rw [← orthantPlaneLiftIso_toFinTwo n A hij B, ← orthantPlaneLiftIso_toFinTwo n A hij C,
      (orthantPlaneLiftIso n A hij).dist_map]
  have hL_le_proj : L ≤ dist (orthantCoordProj n A i j B) (orthantCoordProj n A i j C) := by
    rw [← hf_dist, ← hL_eq]; exact h2d.2.2.1
  have hproj_le := dist_orthantCoordProj_le n A i j B C
  have hL_le : L ≤ dist B C := hL_le_proj.trans hproj_le
  have hL_pos : 0 < L := by positivity
  have hBC : B ≠ C := by rw [← dist_ne_zero]; exact (hL_pos.trans_le hL_le).ne'
  have hA_ne0 : A ≠ 0 := fun hA0 ↦ by rw [hA0] at hi; simp at hi
  have h0_not_l : (0 : EuclideanSpace ℝ (Fin n)) ∉ l := fun h0_mem ↦
    not_ray_subset_segment 0 B C hA_ne0 fun t ht ↦ by
      rw [zero_add, ← hseg]; refine ⟨⟨by simp only [PiLp.smul_apply, smul_eq_mul]; positivity,
        by simp only [PiLp.smul_apply, smul_eq_mul]; positivity⟩, ?_⟩
      simpa [AffineMap.lineMap_apply_module] using AffineMap.lineMap_mem (k := ℝ) t h0_mem hA_mem
  refine ⟨hBC, h0_not_l, hL_le_proj, hproj_le, hL_le, ⟨fun hdist_eq ↦ ?_, fun hl_eq ↦ ?_⟩⟩
  · have hproj_eq : dist (orthantCoordProj n A i j B) (orthantCoordProj n A i j C) = dist B C :=
      le_antisymm hproj_le (hdist_eq ▸ hL_le_proj)
    have hl₂'_eq := hcoe_eq l₂' (h2d.2.2.2.mp (by rw [hf_dist, hproj_eq, hdist_eq, hL_eq]))
    obtain ⟨hpB, hpC⟩ := (dist_orthantCoordProj_eq_iff (hseg.subset ⟨⟨hi.le, hj.le⟩, hA_mem⟩)).mp
      hproj_eq
    have hfBC : f B ≠ f C := fun hEq ↦ by
      have h0 : dist (f B) (f C) = 0 := by rw [hEq, dist_self]
      linarith [hf_dist]
    have hl_span := eq_affineSpan_pair_of_finrank_one hl_dim
      (hseg.symm.subset (left_mem_segment ℝ B C)).2
      (hseg.symm.subset (right_mem_segment ℝ B C)).2 hBC
    have hl₂'_span := eq_affineSpan_pair_of_finrank_one hl₂'_dim
      (hseg₂'.symm.subset (left_mem_segment ℝ (f B) (f C))).2
      (hseg₂'.symm.subset (right_mem_segment ℝ (f B) (f C))).2 hfBC
    have hlift_B : (lift.toAffineMap : _ → _) (f B) = B := by
      change orthantPlaneLiftIso n A hij (orthantPlaneToFinTwo n i j B) = B; simp [hpB]
    have hlift_C : (lift.toAffineMap : _ → _) (f C) = C := by
      change orthantPlaneLiftIso n A hij (orthantPlaneToFinTwo n i j C) = C; simp [hpC]
    change l = l₀
    rw [hl₀_map, hl₂_eq, ← hl₂'_eq, hl₂'_span, AffineSubspace.map_span, image_pair,
      hlift_B, hlift_C, ← hl_span]
  · rw [hl_eq] at hseg; change dist B C = L; rw [← hdist₀]
    rcases eq_or_eq_swap_of_segment_eq (hseg.symm.trans hseg₀) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact dist_comm _ _

/-- Symmetry of `orthantPlanarMinLine` under swapping `i` and `j` when `0 < A_i` and `0 < A_j`. -/
theorem orthantPlanarMinLine_comm {n : ℕ} {A : EuclideanSpace ℝ (Fin n)} {i j : Fin n}
    (hij : i ≠ j) (hi : 0 < A.ofLp i) (hj : 0 < A.ofLp j) :
    orthantPlanarMinLine n A i j hij = orthantPlanarMinLine n A j i hij.symm := by
  obtain ⟨hl₀_dim, hA_l₀, _, B₀, C₀, hseg₀, _, hdist₀, _⟩ :=
    (min_segment_orthantTwoCoordWedge hij hi hj).2
  rw [orthantTwoCoordWedge_comm] at hseg₀
  exact ((min_segment_orthantTwoCoordWedge hij.symm hj hi).1
    (orthantPlanarMinLine n A i j hij) B₀ C₀ hl₀_dim hA_l₀ hseg₀).2.2.2.2.2.mp
    (hdist₀.trans (by rw [add_comm]))

end WedgeProjection

end Papers.arxiv_2502_19381
