module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On the Largest Prime factor
   of the k-generalized Pell numbers", arXiv:2504.19052 (v1), https://arxiv.org/abs/2504.19052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction
public import PaperLib.NumberTheory.Transcendental.ApproximationLattice

/-!
# Euclidean Column Lattices, Lovász Reduction, and LLL Distance Lower Bounds

Formalization of the first half of Section 2.3 of Herbert Batte, *On the Largest Prime factor of
the $k$-generalized Pell numbers* (`arXiv:2504.19052v1`), built on
`PaperLib.NumberTheory.Analytic.FareyArcs.Defs`,
`PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction`, and
`PaperLib.NumberTheory.Transcendental.ApproximationLattice`:

1. Euclidean column lattices `euclidColLattice`, `GL (Fin k) ℤ` invariance, determinant
   invariance (`abs_det_mul_map_gl`, `abs_det_eq_of_euclidColLattice_eq`), and equivalence
   between projected Gram–Schmidt reduction and `ZLattice.IsLovaszReduced`.
2. Lattice distance `latticeDist` (piecewise characterizations and minimum attainment) and the
   LLL lower bound `lllC2_le_latticeDist` using `Real.distInt`.

## Main declarations

- **Euclidean column lattices, determinants, and reduced bases**: `euclidColVec`,
  `euclidColLattice`, `mem_euclidColLattice_iff`, `ofLp_mem_colLattice_iff`,
  `euclidColLattice_eq_toAddSubgroup_span`, `euclidColLattice_mul_map_gl_eq`,
  `abs_det_mul_map_gl`, `abs_det_pos_of_linearIndependent_euclidColVec`,
  `abs_det_eq_of_euclidColLattice_eq`, `isLovaszReduced_iff_norm_add_gsoMu_sq`,
  `isLovaszReduced_three_quarters_iff_norm_add_gsoMu_sq`,
  `isLovaszReduced_iff_isLLLReducedBasisWith`.
- **Lattice distance and LLL lower bound (via `Real.distInt`)**: `latticeDist`,
  `latticeDist_of_notMem`, `latticeDist_of_mem`, `isLeast_latticeDist_of_notMem`,
  `isLeast_latticeDist_of_mem`, `lllSigma`, `lllC1`, `lllC1_eq_div_inf_gsoVec`, `lllC1_pos`,
  `lllC2`, `lllC2_eq_sigma_mul_inf_gsoVec`, `lllC2_le_norm_sub`, `lllC2_le_latticeDist`.

## Source correspondence

Corresponds to Section 2.3 (lines 215–263) of `arXiv:2504.19052v1`:
- Lattices, determinants, Gram–Schmidt, and reduced bases (`main.tex` lines 215–240):
  `euclidColVec`, `euclidColLattice`, `euclidColLattice_mul_map_gl_eq`, `abs_det_mul_map_gl`,
  `abs_det_pos_of_linearIndependent_euclidColVec`, `abs_det_eq_of_euclidColLattice_eq`,
  `isLovaszReduced_iff_norm_add_gsoMu_sq`, `isLovaszReduced_three_quarters_iff_norm_add_gsoMu_sq`.
- Lemma 2.1, lattice distance $l(\mathcal{L}, y)$ and LLL lower bound (lines 241–263):
  `Real.distInt`, `latticeDist`, `latticeDist_of_notMem`, `latticeDist_of_mem`,
  `isLeast_latticeDist_of_notMem`, `isLeast_latticeDist_of_mem`, `lllSigma`, `lllC1`, `lllC2`,
  `lllC2_eq_sigma_mul_inf_gsoVec`, `lllC2_le_latticeDist`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_19052

open Finset Matrix ZLattice
open scoped Matrix

/-! ## Euclidean Column Lattices, Determinants, and Reduced Bases -/


/-- The `j`-th column of a square real matrix `B : Matrix (Fin k) (Fin k) ℝ` viewed in
`EuclideanSpace ℝ (Fin k)`. -/
@[expose] def euclidColVec {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (B.col j)

/-- Definitional expansion of `euclidColVec`. -/
theorem euclidColVec_def {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) :
    (euclidColVec B) j = WithLp.toLp 2 (B.col j) := rfl

@[simp, grind =]
theorem euclidColVec_apply {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (j i : Fin k) :
    (euclidColVec B) j i = B i j := rfl

@[simp, grind =]
theorem ofLp_euclidColVec {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) :
    ((euclidColVec B) j).ofLp = B.col j := rfl

/-- For a square integer matrix `A`, `euclidColVec` of its real cast coincides with `A.colVec`. -/
theorem euclidColVec_map_intCast {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) :
    euclidColVec (A.map (Int.cast : ℤ → ℝ)) = A.colVec := by ext j i; simp

/-- Linear combination of the Euclidean column vectors of `B` equals `WithLp.toLp 2 (B *ᵥ v)`. -/
theorem sum_smul_euclidColVec {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    ∑ j : Fin k, v j • (euclidColVec B) j = WithLp.toLp 2 (B *ᵥ v) := by
  ext i; simp [WithLp.ofLp_sum, Finset.sum_apply, mulVec, dotProduct, mul_comm]

/-- Right multiplication of square real matrices acts on `euclidColVec` by linear combinations. -/
theorem euclidColVec_mul {k : ℕ} (B C : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) :
    euclidColVec (B * C) j = ∑ r : Fin k, C r j • (euclidColVec B) r := by
  ext i; simp [WithLp.ofLp_sum, Finset.sum_apply, Matrix.mul_apply, mul_comm]

/-- The additive subgroup of `EuclideanSpace ℝ (Fin k)` generated over `ℤ` by the columns of `B`.
-/
@[expose] def euclidColLattice {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) :
    AddSubgroup (EuclideanSpace ℝ (Fin k)) where
  carrier := {x | ∃ z : Fin k → ℤ, ∑ j : Fin k, (z j : ℝ) • (euclidColVec B) j = x}
  add_mem' := fun ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ ↦ ⟨z₁ + z₂, by
    subst h₁ h₂; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Pi.add_apply, add_smul]⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨z, hz⟩ ↦ ⟨-z, by
    subst hz; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Pi.neg_apply, neg_smul]⟩

/-- Definitional characterization of the carrier of `euclidColLattice`. -/
theorem euclidColLattice_def {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) :
    ((euclidColLattice B) : Set (EuclideanSpace ℝ (Fin k))) =
      {x | ∃ z : Fin k → ℤ, ∑ j : Fin k, (z j : ℝ) • (euclidColVec B) j = x} := rfl

@[simp, grind =]
theorem mem_euclidColLattice_iff {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    x ∈ (euclidColLattice B) ↔ ∃ z : Fin k → ℤ, ∑ j : Fin k, (z j : ℝ) • (euclidColVec B) j = x :=
  Iff.rfl

/-- Membership in `(euclidColLattice B)` agrees with membership of `x.ofLp` in `B.colLattice`. -/
theorem ofLp_mem_colLattice_iff {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    x.ofLp ∈ B.colLattice ↔ x ∈ (euclidColLattice B) := by
  rw [mem_colLattice_iff, mem_euclidColLattice_iff]
  refine exists_congr fun z ↦ ?_
  rw [sum_smul_euclidColVec]
  exact ⟨fun h ↦ by ext i; exact congrFun h i, fun h ↦ by ext i; exact congrArg (fun v ↦ v i) h⟩

/-- `(euclidColLattice B)` coincides with the `ℤ`-submodule spanned by
`Set.range (euclidColVec B)` viewed as an additive subgroup. -/
theorem euclidColLattice_eq_toAddSubgroup_span {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) :
    (euclidColLattice B) = (Submodule.span ℤ (Set.range (euclidColVec B))).toAddSubgroup := by
  ext x; rw [mem_euclidColLattice_iff, Submodule.mem_toAddSubgroup]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨z, rfl⟩
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ (z j) (Submodule.subset_span ⟨j, rfl⟩)
  · induction hx using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨j, rfl⟩
      exact ⟨Pi.single j 1, by
        rw [Fintype.sum_eq_single j (fun r hr ↦ by simp [Pi.single_eq_of_ne hr])]; simp⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h₁ h₂ => exact (euclidColLattice B).add_mem h₁ h₂
    | smul a v _ hv =>
      rcases hv with ⟨z, rfl⟩
      exact ⟨a • z, by simp [Finset.smul_sum, mul_smul, Int.cast_smul_eq_zsmul]⟩

/-- Every column vector `(euclidColVec B) j` belongs to `(euclidColLattice B)`. -/
theorem euclidColVec_mem_euclidColLattice {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) :
    (euclidColVec B) j ∈ (euclidColLattice B) := by
  rw [euclidColLattice_eq_toAddSubgroup_span, Submodule.mem_toAddSubgroup]
  exact Submodule.subset_span ⟨j, rfl⟩

/-- Right multiplication by `U ∈ GL (Fin k) ℤ` preserves `euclidColLattice`. -/
theorem euclidColLattice_mul_map_gl_eq {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (U : GL (Fin k) ℤ) :
    euclidColLattice (B * (U : Matrix (Fin k) (Fin k) ℤ).map Int.cast) = (euclidColLattice B) := by
  ext x; rw [← ofLp_mem_colLattice_iff, ← ofLp_mem_colLattice_iff, colLattice_mul_gl_eq]

/-- Right multiplication by `U ∈ GL (Fin k) ℤ` preserves the absolute value of the determinant. -/
theorem abs_det_mul_map_gl {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (U : GL (Fin k) ℤ) :
    |(B * (U : Matrix (Fin k) (Fin k) ℤ).map Int.cast).det| = |B.det| := by
  have hcast : (U : Matrix (Fin k) (Fin k) ℤ).map (Int.cast : ℤ → ℝ) =
      (Int.castRingHom ℝ).mapMatrix (U : Matrix (Fin k) (Fin k) ℤ) := by ext i j; simp
  have hunit : IsUnit (U : Matrix (Fin k) (Fin k) ℤ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ⟨U, rfl⟩
  have habs : |((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ)| = 1 := by
    rcases Int.isUnit_iff.mp hunit with h1 | h1 <;> simp [h1]
  rw [Matrix.det_mul, hcast, ← RingHom.map_det, Int.coe_castRingHom, abs_mul, habs, mul_one]

/-- The Euclidean column vectors of `B` are `ℝ`-linearly independent iff `B.det ≠ 0`. -/
theorem linearIndependent_euclidColVec_iff_det_ne_zero {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} :
    LinearIndependent ℝ (euclidColVec B) ↔ B.det ≠ 0 := by
  rw [Fintype.linearIndependent_iff]; simp_rw [sum_smul_euclidColVec]
  refine ⟨fun hli hdet ↦ ?_, fun hdet v hv j ↦ ?_⟩
  · obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (funext fun j ↦ hli v (by ext i; exact congrFun hv0 i) j)
  · exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet
      (funext fun i ↦ congrArg (fun w : EuclideanSpace ℝ (Fin k) ↦ w i) hv)) j

/-- Every square real matrix with linearly independent Euclidean column vectors has `0 < |B.det|`.
-/
theorem abs_det_pos_of_linearIndependent_euclidColVec {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : LinearIndependent ℝ (euclidColVec B)) : 0 < |B.det| :=
  abs_pos.mpr (linearIndependent_euclidColVec_iff_det_ne_zero.mp hB)

/-- Any two square real matrices generating the same full-rank `euclidColLattice` differ on the
right by a unimodular transformation in `GL (Fin k) ℤ`. -/
theorem exists_gl_of_euclidColLattice_eq {k : ℕ} {B₁ B₂ : Matrix (Fin k) (Fin k) ℝ}
    (hB₁ : LinearIndependent ℝ (euclidColVec B₁))
    (hL : (euclidColLattice B₁) = (euclidColLattice B₂)) :
    ∃ U : GL (Fin k) ℤ, B₂ = B₁ * (U : Matrix (Fin k) (Fin k) ℤ).map Int.cast := by
  have hdet₁ : B₁.det ≠ 0 := linearIndependent_euclidColVec_iff_det_ne_zero.mp hB₁
  choose z₁ hz₁ using fun j : Fin k ↦ (mem_euclidColLattice_iff B₁ _).mp
    (by rw [hL]; exact euclidColVec_mem_euclidColLattice B₂ j)
  choose z₂ hz₂ using fun j : Fin k ↦ (mem_euclidColLattice_iff B₂ _).mp
    (by rw [← hL]; exact euclidColVec_mem_euclidColLattice B₁ j)
  let M : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun r j ↦ z₁ j r
  let N : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun r j ↦ z₂ j r
  have hB₂_eq : B₂ = B₁ * M.map Int.cast := by
    ext i j; simpa [M, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mul_apply, mul_comm] using
      (congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v i) (hz₁ j)).symm
  have hB₁_eq : B₁ = B₂ * N.map Int.cast := by
    ext i j; simpa [N, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mul_apply, mul_comm] using
      (congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v i) (hz₂ j)).symm
  have hMN_real : (M * N).map (Int.cast : ℤ → ℝ) = (1 : Matrix (Fin k) (Fin k) ℤ).map Int.cast := by
    have hmap : (M * N).map (Int.cast : ℤ → ℝ) = M.map Int.cast * N.map Int.cast :=
      Matrix.map_mul (f := Int.castRingHom ℝ)
    have h1 : (1 : Matrix (Fin k) (Fin k) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
      ext i j; simp [Matrix.one_apply]
    have hsub : B₁ * ((M * N).map (Int.cast : ℤ → ℝ) - 1) = 0 := by
      rw [Matrix.mul_sub, hmap, ← Matrix.mul_assoc, ← hB₂_eq, ← hB₁_eq, Matrix.mul_one, sub_self]
    rw [h1]; refine sub_eq_zero.mp (Matrix.ext fun i j ↦ ?_)
    have hcol : B₁ *ᵥ ((M * N).map (Int.cast : ℤ → ℝ) - 1).col j = 0 := by
      ext r; simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun (congrFun hsub r) j
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet₁ hcol) i
  have hMN : M * N = 1 := Matrix.ext fun i j ↦ Int.cast_injective (α := ℝ)
    (by simpa using congrFun (congrFun hMN_real i) j)
  exact ⟨⟨M, N, hMN, mul_eq_one_comm.mp hMN⟩, hB₂_eq⟩

/-- Basis-invariance of the lattice determinant: any two bases of the same rank-`k` lattice in
`EuclideanSpace ℝ (Fin k)` have equal absolute determinant. -/
theorem abs_det_eq_of_euclidColLattice_eq {k : ℕ} {B₁ B₂ : Matrix (Fin k) (Fin k) ℝ}
    (hB₁ : LinearIndependent ℝ (euclidColVec B₁))
    (hL : (euclidColLattice B₁) = (euclidColLattice B₂)) :
    |B₁.det| = |B₂.det| := by
  obtain ⟨U, rfl⟩ := exists_gl_of_euclidColLattice_eq hB₁ hL
  exact (abs_det_mul_map_gl B₁ U).symm



section ReducedEquivalence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- Pythagorean expansion of `‖bᵢ* + μᵢⱼ bⱼ*‖²` for distinct indices `i ≠ j`. -/
theorem norm_gsoVec_add_gsoMu_smul_sq (b : Fin n → E) {i j : Fin n} (hij : i ≠ j) :
    ‖gsoVec b i + gsoMu b i j • gsoVec b j‖ ^ 2 =
      ‖gsoVec b i‖ ^ 2 + gsoMu b i j ^ 2 * ‖gsoVec b j‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, gsoVec_orthogonal b hij, mul_zero, mul_zero,
    add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Equivalence between `IsLovaszReduced δ b` and the projected Gram–Schmidt condition
`|μᵢⱼ| ≤ 1/2` (`j < i`) together with `δ ‖b*_{i-1}‖² ≤ ‖b*_i + μ_{i,i-1} b*_{i-1}‖²` (`0 < i`). -/
theorem isLovaszReduced_iff_norm_add_gsoMu_sq (δ : ℝ) (b : Fin n → E) :
    IsLovaszReduced δ b ↔
      (∀ i j : Fin n, j < i → |gsoMu b i j| ≤ 1 / 2) ∧
        ∀ (i : Fin n) (hi : 0 < i.1),
          δ * ‖gsoVec b ⟨i.1 - 1, (Nat.sub_lt hi zero_lt_one).trans i.2⟩‖ ^ 2 ≤
            ‖gsoVec b i +
              gsoMu b i ⟨i.1 - 1, (Nat.sub_lt hi zero_lt_one).trans i.2⟩ •
                gsoVec b ⟨i.1 - 1, (Nat.sub_lt hi zero_lt_one).trans i.2⟩‖ ^ 2 := by
  rw [isLovaszReduced_iff, isSizeReduced_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · let j : Fin n := ⟨i.1 - 1, (Nat.sub_lt hi zero_lt_one).trans i.2⟩
    have hj : j.1 + 1 < n := by dsimp [j]; omega
    have hij_eq : (⟨j.1 + 1, hj⟩ : Fin n) = i := Fin.ext (by dsimp [j]; omega)
    rw [norm_gsoVec_add_gsoMu_smul_sq b (Fin.ne_of_val_ne (by dsimp [j]; omega))]
    have hstep := h j hj; rw [hij_eq] at hstep; linarith
  · let i' : Fin n := ⟨i.1 + 1, hi⟩
    have hi'_pos : 0 < i'.1 := Nat.succ_pos i.1
    have hpred : (⟨i'.1 - 1, (Nat.sub_lt hi'_pos zero_lt_one).trans i'.2⟩ : Fin n) = i :=
      Fin.ext (by dsimp [i'])
    have hstep := h i' hi'_pos
    rw [hpred, norm_gsoVec_add_gsoMu_smul_sq b (Fin.ne_of_val_ne (by dsimp [i']; omega))] at hstep
    linarith

/-- Equivalence between `IsLovaszReduced (3 / 4) b` and the standard `3 / 4` projected
Gram–Schmidt reduction conditions. -/
theorem isLovaszReduced_three_quarters_iff_norm_add_gsoMu_sq (b : Fin n → E) :
    IsLovaszReduced (3 / 4) b ↔
      (∀ i j : Fin n, j < i → |gsoMu b i j| ≤ 1 / 2) ∧
        ∀ (i : Fin n) (hi : 0 < i.1),
          (3 / 4 : ℝ) * ‖gsoVec b ⟨i.1 - 1, (Nat.sub_lt hi zero_lt_one).trans i.2⟩‖ ^ 2 ≤
            ‖gsoVec b i +
              gsoMu b i ⟨i.1 - 1, (Nat.sub_lt hi zero_lt_one).trans i.2⟩ •
                gsoVec b ⟨i.1 - 1, (Nat.sub_lt hi zero_lt_one).trans i.2⟩‖ ^ 2 :=
  isLovaszReduced_iff_norm_add_gsoMu_sq (3 / 4) b

/-- Equivalence between `IsLovaszReduced δ b` and
`InnerProductSpace.IsLLLReducedBasisWith δ b`. -/
theorem isLovaszReduced_iff_isLLLReducedBasisWith (δ : ℝ) (b : Fin n → E) :
    IsLovaszReduced δ b ↔ InnerProductSpace.IsLLLReducedBasisWith δ b := by
  rw [isLovaszReduced_iff, isSizeReduced_iff, InnerProductSpace.isLLLReducedBasisWith_iff,
    InnerProductSpace.isLLLReducedWith_iff]
  have hmu : ∀ i j : Fin n, InnerProductSpace.gramSchmidtCoeff b i j = gsoMu b i j := fun i j ↦ by
    rw [InnerProductSpace.gramSchmidtCoeff_def, gsoMu_def, gsoVec_def, real_inner_comm]
  refine and_congr (forall₃_congr fun i j _ ↦ by rw [hmu]) (forall₂_congr fun i hi ↦ ?_)
  rw [hmu, ← gsoVec_def, ← gsoVec_def,
    norm_gsoVec_add_gsoMu_smul_sq b (Fin.ne_of_val_ne (by dsimp; omega))]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end ReducedEquivalence


/-! ## Lattice Distance and LLL Distance Lower Bound -/

/-- The Euclidean distance `l(L, y)` from `y` to the nearest distinct point of an additive subgroup
`L` of `EuclideanSpace ℝ (Fin k)`. -/
@[expose] noncomputable def latticeDist {k : ℕ} (L : AddSubgroup (EuclideanSpace ℝ (Fin k)))
    (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  sInf ((fun x ↦ ‖x - y‖) '' {x : EuclideanSpace ℝ (Fin k) | x ∈ L ∧ x ≠ y})

/-- Definitional expansion of `latticeDist`. -/
theorem latticeDist_def {k : ℕ} (L : AddSubgroup (EuclideanSpace ℝ (Fin k)))
    (y : EuclideanSpace ℝ (Fin k)) :
    latticeDist L y =
      sInf ((fun x ↦ ‖x - y‖) '' {x : EuclideanSpace ℝ (Fin k) | x ∈ L ∧ x ≠ y}) := rfl

private lemma bddBelow_image_norm_sub {k : ℕ} (s : Set (EuclideanSpace ℝ (Fin k)))
    (y : EuclideanSpace ℝ (Fin k)) :
    BddBelow ((fun x ↦ ‖x - y‖) '' s) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _⟩

/-- Every lattice point `x ∈ L` distinct from `y` has distance `‖x - y‖` at least `latticeDist L y`.
-/
theorem latticeDist_le_norm_sub {k : ℕ} {L : AddSubgroup (EuclideanSpace ℝ (Fin k))}
    {x y : EuclideanSpace ℝ (Fin k)} (hx : x ∈ L) (hxy : x ≠ y) :
    latticeDist L y ≤ ‖x - y‖ :=
  csInf_le (bddBelow_image_norm_sub _ y) ⟨x, ⟨hx, hxy⟩, rfl⟩

/-- `latticeDist L y` is always nonnegative. -/
theorem latticeDist_nonneg {k : ℕ} (L : AddSubgroup (EuclideanSpace ℝ (Fin k)))
    (y : EuclideanSpace ℝ (Fin k)) : 0 ≤ latticeDist L y :=
  Real.sInf_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _)

/-- When `y ∉ L`, `latticeDist L y` equals the infimum of `‖x - y‖` over all `x ∈ L`. -/
theorem latticeDist_of_notMem {k : ℕ} {L : AddSubgroup (EuclideanSpace ℝ (Fin k))}
    {y : EuclideanSpace ℝ (Fin k)} (hy : y ∉ L) :
    latticeDist L y = sInf ((fun x ↦ ‖x - y‖) '' {x : EuclideanSpace ℝ (Fin k) | x ∈ L}) := by
  rw [latticeDist_def]; congr 2; ext x
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun hxy ↦ hy (hxy ▸ hx)⟩⟩

/-- When `y ∈ L`, `latticeDist L y` equals the infimum of `‖x‖` over all nonzero `x ∈ L`. -/
theorem latticeDist_of_mem {k : ℕ} {L : AddSubgroup (EuclideanSpace ℝ (Fin k))}
    {y : EuclideanSpace ℝ (Fin k)} (hy : y ∈ L) :
    latticeDist L y = sInf ((fun x ↦ ‖x‖) '' {x : EuclideanSpace ℝ (Fin k) | x ∈ L ∧ x ≠ 0}) := by
  rw [latticeDist_def]; congr 1; ext r
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx, hxy⟩, rfl⟩
    exact ⟨x - y, ⟨L.sub_mem hx hy, sub_ne_zero.mpr hxy⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
    exact ⟨z + y, ⟨L.add_mem hz hy, fun h ↦ hz0 (add_right_cancel (h.trans (zero_add y).symm))⟩,
      by dsimp; rw [add_sub_cancel_right]⟩

private lemma exists_mem_euclidColLattice_ne {k : ℕ} (hk : 1 ≤ k)
    {B : Matrix (Fin k) (Fin k) ℝ} (hB : LinearIndependent ℝ (euclidColVec B))
    (y : EuclideanSpace ℝ (Fin k)) :
    ∃ x ∈ (euclidColLattice B), x ≠ y := by
  by_cases hy : y ∈ (euclidColLattice B)
  · exact ⟨y + (euclidColVec B) ⟨0, hk⟩,
      (euclidColLattice B).add_mem hy (euclidColVec_mem_euclidColLattice B ⟨0, hk⟩),
      fun heq ↦ hB.ne_zero ⟨0, hk⟩ (add_left_cancel (heq.trans (add_zero y).symm))⟩
  · exact ⟨0, (euclidColLattice B).zero_mem, fun h0 ↦ hy (h0 ▸ (euclidColLattice B).zero_mem)⟩

private lemma isLeast_latticeDist_euclidColLattice {k : ℕ} (hk : 1 ≤ k)
    {B : Matrix (Fin k) (Fin k) ℝ} (hB : LinearIndependent ℝ (euclidColVec B))
    (y : EuclideanSpace ℝ (Fin k)) :
    IsLeast ((fun x ↦ ‖x - y‖) '' {x : EuclideanSpace ℝ (Fin k) | x ∈ (euclidColLattice B) ∧ x ≠ y})
      (latticeDist (euclidColLattice B) y) := by
  classical
  have hdet : IsUnit B.det :=
    isUnit_iff_ne_zero.mpr (linearIndependent_euclidColVec_iff_det_ne_zero.mp hB)
  obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := exists_mem_euclidColLattice_ne hk hB y
  let R : ℝ := ‖x₁ - y‖
  let C : ℝ := (∑ j : Fin k, ∑ i : Fin k, |B⁻¹ j i|) * (R + ‖y‖)
  let N : ℕ := Nat.ceil C
  let box : Finset (Fin k → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
  let vecOf : (Fin k → ℤ) → EuclideanSpace ℝ (Fin k) :=
    fun z ↦ ∑ j : Fin k, (z j : ℝ) • (euclidColVec B) j
  have hbox_mem : ∀ {x : EuclideanSpace ℝ (Fin k)},
      x ∈ (euclidColLattice B) → ‖x - y‖ ≤ R → ∃ z ∈ box, vecOf z = x := by
    intro x hx hnorm
    obtain ⟨z, rfl⟩ := (mem_euclidColLattice_iff B x).mp hx
    refine ⟨z, Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_, rfl⟩
    have hx_le : ‖vecOf z‖ ≤ R + ‖y‖ := by linarith [norm_le_insert' (vecOf z) y]
    have hmul : B⁻¹ *ᵥ (B *ᵥ fun r ↦ (z r : ℝ)) = fun r ↦ (z r : ℝ) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have hzj : (z j : ℝ) = ∑ i : Fin k, B⁻¹ j i * (vecOf z) i := by
      rw [← congrFun hmul j]; simp [Matrix.mulVec, dotProduct, vecOf, sum_smul_euclidColVec]
    have habs : |(z j : ℝ)| ≤ C := by
      rw [hzj]
      calc |∑ i : Fin k, B⁻¹ j i * (vecOf z) i|
          ≤ ∑ i : Fin k, |B⁻¹ j i * (vecOf z) i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin k, |B⁻¹ j i| * |(vecOf z) i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
        _ ≤ ∑ i : Fin k, |B⁻¹ j i| * (R + ‖y‖) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (vecOf z) i).trans hx_le) (abs_nonneg _)
        _ = (∑ i : Fin k, |B⁻¹ j i|) * (R + ‖y‖) := (Finset.sum_mul _ _ _).symm
        _ ≤ C := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun r : Fin k ↦ ∑ i : Fin k, |B⁻¹ r i|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
            (by positivity)
    exact abs_le.mp (by exact_mod_cast habs.trans (Nat.le_ceil C))
  obtain ⟨z₁, hz₁_box, hz₁_eq⟩ := hbox_mem hx₁_mem le_rfl
  let cand : Finset (Fin k → ℤ) := box.filter fun z ↦ vecOf z ≠ y
  have hcand_ne : cand.Nonempty := ⟨z₁, Finset.mem_filter.mpr ⟨hz₁_box, hz₁_eq.symm ▸ hx₁_ne⟩⟩
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := Finset.exists_min_image cand (fun z ↦ ‖vecOf z - y‖) hcand_ne
  have hz₀_ne : vecOf z₀ ≠ y := (Finset.mem_filter.mp hz₀_mem).2
  have hz₀_lat : vecOf z₀ ∈ (euclidColLattice B) := ⟨z₀, rfl⟩
  have hlb : ∀ d ∈ (fun x ↦ ‖x - y‖) ''
      {x : EuclideanSpace ℝ (Fin k) | x ∈ (euclidColLattice B) ∧ x ≠ y},
      ‖vecOf z₀ - y‖ ≤ d := by
    rintro _ ⟨x, ⟨hx_lat, hx_ne⟩, rfl⟩
    by_cases hle : ‖x - y‖ ≤ R
    · obtain ⟨z, hz_box, rfl⟩ := hbox_mem hx_lat hle
      exact hz₀_min z (Finset.mem_filter.mpr ⟨hz_box, hx_ne⟩)
    · push Not at hle
      have hz₀_le_R : ‖vecOf z₀ - y‖ ≤ R := by
        simpa [R, hz₁_eq] using
          hz₀_min z₁ (Finset.mem_filter.mpr ⟨hz₁_box, hz₁_eq.symm ▸ hx₁_ne⟩)
      exact hz₀_le_R.trans hle.le
  have heq : latticeDist (euclidColLattice B) y = ‖vecOf z₀ - y‖ :=
    le_antisymm (latticeDist_le_norm_sub hz₀_lat hz₀_ne)
      (le_csInf ⟨‖vecOf z₀ - y‖, ⟨vecOf z₀, ⟨hz₀_lat, hz₀_ne⟩, rfl⟩⟩ hlb)
  rw [heq]; exact ⟨⟨vecOf z₀, ⟨hz₀_lat, hz₀_ne⟩, rfl⟩, hlb⟩

/-- When `1 ≤ k`, `B` has linearly independent columns, and `y ∉ (euclidColLattice B)`,
`latticeDist (euclidColLattice B) y` is the minimum of `‖x - y‖` over `x ∈ (euclidColLattice B)`. -/
theorem isLeast_latticeDist_of_notMem {k : ℕ} (hk : 1 ≤ k) {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : LinearIndependent ℝ (euclidColVec B)) {y : EuclideanSpace ℝ (Fin k)}
    (hy : y ∉ (euclidColLattice B)) :
    IsLeast ((fun x ↦ ‖x - y‖) '' {x : EuclideanSpace ℝ (Fin k) | x ∈ (euclidColLattice B)})
      (latticeDist (euclidColLattice B) y) := by
  have heq : {x : EuclideanSpace ℝ (Fin k) | x ∈ (euclidColLattice B)} =
      {x : EuclideanSpace ℝ (Fin k) | x ∈ (euclidColLattice B) ∧ x ≠ y} := by
    ext x; exact ⟨fun hx ↦ ⟨hx, fun hxy ↦ hy (hxy ▸ hx)⟩, fun h ↦ h.1⟩
  rw [heq]; exact isLeast_latticeDist_euclidColLattice hk hB y

/-- When `1 ≤ k`, `B` has linearly independent columns, and `y ∈ (euclidColLattice B)`,
`latticeDist (euclidColLattice B) y` is the minimum of `‖x‖` over nonzero
`x ∈ (euclidColLattice B)`. -/
theorem isLeast_latticeDist_of_mem {k : ℕ} (hk : 1 ≤ k) {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : LinearIndependent ℝ (euclidColVec B)) {y : EuclideanSpace ℝ (Fin k)}
    (hy : y ∈ (euclidColLattice B)) :
    IsLeast ((fun x ↦ ‖x‖) '' {x : EuclideanSpace ℝ (Fin k) | x ∈ (euclidColLattice B) ∧ x ≠ 0})
      (latticeDist (euclidColLattice B) y) := by
  have himg : (fun x ↦ ‖x‖) '' {x : EuclideanSpace ℝ (Fin k) | x ∈ (euclidColLattice B) ∧ x ≠ 0} =
      (fun x ↦ ‖x - y‖) '' {x : EuclideanSpace ℝ (Fin k) | x ∈ (euclidColLattice B) ∧ x ≠ y} := by
    ext r; refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      exact ⟨z + y, ⟨(euclidColLattice B).add_mem hz hy,
        fun h ↦ hz0 (add_right_cancel (h.trans (zero_add y).symm))⟩,
        by dsimp; rw [add_sub_cancel_right]⟩
    · rintro ⟨x, ⟨hx, hxy⟩, rfl⟩
      exact ⟨x - y, ⟨(euclidColLattice B).sub_mem hx hy, sub_ne_zero.mpr hxy⟩, rfl⟩
  rw [himg]; exact isLeast_latticeDist_euclidColLattice hk hB y

/-- For any full-rank lattice `(euclidColLattice B)` in dimension `k ≥ 1`, `latticeDist` is strictly
positive at every target vector `y`. -/
theorem latticeDist_pos {k : ℕ} (hk : 1 ≤ k) {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : LinearIndependent ℝ (euclidColVec B)) (y : EuclideanSpace ℝ (Fin k)) :
    0 < latticeDist (euclidColLattice B) y := by
  obtain ⟨⟨x, ⟨_, hxy⟩, heq⟩, _⟩ := isLeast_latticeDist_euclidColLattice hk hB y
  rw [← heq]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hxy)

/-- The coefficient `σ` in the LLL lattice-distance lower bound: `1` if `y ∈ (euclidColLattice B)`,
and `Real.distInt (z i₀)` at the largest index `i₀` with `z i₀ ≠ 0` (where `z = B⁻¹ *ᵥ y.ofLp`) if
`y ∉ (euclidColLattice B)`. -/
noncomputable def lllSigma {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) : ℝ := by
  classical
  exact if y ∈ (euclidColLattice B) then 1
    else
      let z := B⁻¹ *ᵥ y.ofLp
      let s := Finset.univ.filter fun i : Fin k ↦ z i ≠ 0
      if hs : s.Nonempty then Real.distInt (z (s.max' hs)) else 0

@[simp]
theorem lllSigma_of_mem {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} {y : EuclideanSpace ℝ (Fin k)}
    (hy : y ∈ (euclidColLattice B)) : lllSigma B y = 1 := by
  classical
  unfold lllSigma
  simp only [hy, ↓reduceIte]

/-- When `B` has linearly independent columns and `y ∉ (euclidColLattice B)`, there is a greatest
index `i₀ : Fin k` such that `(B⁻¹ *ᵥ y.ofLp) i₀ ≠ 0`. -/
theorem exists_isGreatest_inv_mulVec_ne_zero {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : LinearIndependent ℝ (euclidColVec B)) {y : EuclideanSpace ℝ (Fin k)}
    (hy : y ∉ (euclidColLattice B)) :
    ∃ i₀ : Fin k, IsGreatest {i : Fin k | (B⁻¹ *ᵥ y.ofLp) i ≠ 0} i₀ := by
  classical
  have hdet : IsUnit B.det :=
    isUnit_iff_ne_zero.mpr (linearIndependent_euclidColVec_iff_det_ne_zero.mp hB)
  let s := Finset.univ.filter fun i : Fin k ↦ (B⁻¹ *ᵥ y.ofLp) i ≠ 0
  have hs : s.Nonempty := by
    by_contra hne; apply hy
    have hz0 : B⁻¹ *ᵥ y.ofLp = 0 := funext fun i ↦ by
      by_contra hi; exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hy0 : y = 0 := by
      ext i
      have hmul : B *ᵥ (B⁻¹ *ᵥ y.ofLp) = y.ofLp := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      rw [hz0, Matrix.mulVec_zero] at hmul; exact congrFun hmul.symm i
    rw [hy0]; exact (euclidColLattice B).zero_mem
  exact ⟨s.max' hs, (Finset.mem_filter.mp (Finset.max'_mem s hs)).2,
    fun j hj ↦ Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩

/-- Evaluation of `lllSigma` when `y ∉ (euclidColLattice B)` and `i₀` is the greatest index
with `(B⁻¹ *ᵥ y.ofLp) i₀ ≠ 0`. -/
theorem lllSigma_of_notMem {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ}
    {y : EuclideanSpace ℝ (Fin k)} (hy : y ∉ (euclidColLattice B)) {i₀ : Fin k}
    (hi₀ : IsGreatest {i : Fin k | (B⁻¹ *ᵥ y.ofLp) i ≠ 0} i₀) :
    lllSigma B y = Real.distInt ((B⁻¹ *ᵥ y.ofLp) i₀) := by
  classical
  have hs : (Finset.univ.filter fun i : Fin k ↦ (B⁻¹ *ᵥ y.ofLp) i ≠ 0).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.1⟩⟩
  dsimp only [lllSigma]
  simp only [hy, hs, ↓reduceIte, ↓reduceDIte]
  congr 2
  exact le_antisymm
    (hi₀.2 (Finset.mem_filter.mp (Finset.max'_mem _ hs)).2)
    (Finset.le_max' _ i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.1⟩))

/-- `lllSigma B y` is always nonnegative. -/
theorem lllSigma_nonneg {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) : 0 ≤ lllSigma B y := by
  classical
  dsimp [lllSigma]; split_ifs
  · norm_num
  · exact Real.distInt_nonneg _
  · norm_num

/-- The Gram–Schmidt norm ratio `c₁ = max_{j} (‖b₀‖ / ‖bⱼ*‖)` for `B` in dimension `k ≥ 1`. -/
@[expose] noncomputable def lllC1 {k : ℕ} (hk : 1 ≤ k) (B : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun j : Fin k ↦
    ‖(euclidColVec B) ⟨0, hk⟩‖ / ‖(gsoVec (euclidColVec B)) j‖

/-- Definitional expansion of `lllC1`. -/
theorem lllC1_def {k : ℕ} (hk : 1 ≤ k) (B : Matrix (Fin k) (Fin k) ℝ) :
    lllC1 hk B = Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun j : Fin k ↦
      ‖(euclidColVec B) ⟨0, hk⟩‖ / ‖(gsoVec (euclidColVec B)) j‖ := rfl

/-- Algebraic expression for `lllC1`: `lllC1 hk B = ‖b₀‖ / min_j ‖bⱼ*‖`. -/
theorem lllC1_eq_div_inf_gsoVec {k : ℕ} (hk : 1 ≤ k) {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : LinearIndependent ℝ (euclidColVec B)) :
    lllC1 hk B = ‖(euclidColVec B) ⟨0, hk⟩‖ / Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      (fun j : Fin k ↦ ‖(gsoVec (euclidColVec B)) j‖) := by
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hne (fun j : Fin k ↦ ‖(gsoVec (euclidColVec B)) j‖)
  let N₀ : ℝ := ‖(euclidColVec B) ⟨0, hk⟩‖
  have hN₀_pos : 0 < N₀ := norm_pos_iff.mpr (hB.ne_zero ⟨0, hk⟩)
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_mem_eq_inf' hne (fun j : Fin k ↦ ‖(gsoVec (euclidColVec B)) j‖)
  have hm_pos : 0 < m := by
    change 0 < Finset.univ.inf' hne _; rw [hj₀]; exact norm_pos_iff.mpr (gsoVec_ne_zero hB j₀)
  refine le_antisymm
    (Finset.sup'_le hne _ fun j _ ↦ div_le_div_of_nonneg_left hN₀_pos.le hm_pos
      (Finset.inf'_le (fun r : Fin k ↦ ‖(gsoVec (euclidColVec B)) r‖) (Finset.mem_univ j))) ?_
  have hmem : N₀ / m = N₀ / ‖(gsoVec (euclidColVec B)) j₀‖ := by rw [← hj₀]
  rw [hmem, lllC1_def]
  exact Finset.le_sup' (fun j : Fin k ↦ N₀ / ‖(gsoVec (euclidColVec B)) j‖) (Finset.mem_univ j₀)

/-- For a matrix `B` with linearly independent columns (`k ≥ 1`), `0 < lllC1 hk B`. -/
theorem lllC1_pos {k : ℕ} (hk : 1 ≤ k) {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : LinearIndependent ℝ (euclidColVec B)) : 0 < lllC1 hk B := by
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_mem_eq_inf' hne (fun j : Fin k ↦ ‖(gsoVec (euclidColVec B)) j‖)
  rw [lllC1_eq_div_inf_gsoVec hk hB, hj₀]
  exact div_pos (norm_pos_iff.mpr (hB.ne_zero ⟨0, hk⟩)) (norm_pos_iff.mpr (gsoVec_ne_zero hB j₀))

/-- The LLL lattice-distance lower bound quantity `c₂ = c₁⁻¹ σ ‖b₀‖`. -/
@[expose] noncomputable def lllC2 {k : ℕ} (hk : 1 ≤ k) (B : Matrix (Fin k) (Fin k) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (lllC1 hk B)⁻¹ * lllSigma B y * ‖(euclidColVec B) ⟨0, hk⟩‖

/-- Definitional expansion of `lllC2`. -/
theorem lllC2_def {k : ℕ} (hk : 1 ≤ k) (B : Matrix (Fin k) (Fin k) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    lllC2 hk B y = (lllC1 hk B)⁻¹ * lllSigma B y * ‖(euclidColVec B) ⟨0, hk⟩‖ := rfl

/-- Algebraic simplification of `lllC2`: when `B` has linearly independent columns,
`lllC2 hk B y = lllSigma B y * min_j ‖bⱼ*‖`. -/
theorem lllC2_eq_sigma_mul_inf_gsoVec {k : ℕ} (hk : 1 ≤ k) {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : LinearIndependent ℝ (euclidColVec B)) (y : EuclideanSpace ℝ (Fin k)) :
    lllC2 hk B y = lllSigma B y * Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      (fun j : Fin k ↦ ‖(gsoVec (euclidColVec B)) j‖) := by
  have hN₀ : ‖(euclidColVec B) ⟨0, hk⟩‖ ≠ 0 := norm_ne_zero_iff.mpr (hB.ne_zero ⟨0, hk⟩)
  rw [lllC2_def, lllC1_eq_div_inf_gsoVec hk hB, inv_div]; field_simp [hN₀]

/-- When `B` has linearly independent columns, `lllC2 hk B y` is nonnegative. -/
theorem lllC2_nonneg {k : ℕ} (hk : 1 ≤ k) {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : LinearIndependent ℝ (euclidColVec B)) (y : EuclideanSpace ℝ (Fin k)) :
    0 ≤ lllC2 hk B y := by
  rw [lllC2_eq_sigma_mul_inf_gsoVec hk hB y]
  exact mul_nonneg (lllSigma_nonneg B y) (Finset.le_inf' _ _ fun _ _ ↦ norm_nonneg _)

/-- Pointwise LLL lattice-distance lower bound: for any `B` with linearly independent columns and
any `x ∈ (euclidColLattice B)` with `x ≠ y`, `lllC2 hk B y ≤ ‖x - y‖`. -/
theorem lllC2_le_norm_sub {k : ℕ} (hk : 1 ≤ k) {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : LinearIndependent ℝ (euclidColVec B)) {x y : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ (euclidColLattice B)) (hxy : x ≠ y) :
    lllC2 hk B y ≤ ‖x - y‖ := by
  classical
  have hdet : IsUnit B.det :=
    isUnit_iff_ne_zero.mpr (linearIndependent_euclidColVec_iff_det_ne_zero.mp hB)
  obtain ⟨u, hu⟩ := (mem_euclidColLattice_iff B x).mp hx
  let z : Fin k → ℝ := B⁻¹ *ᵥ y.ofLp
  have hy_eq : ∑ j : Fin k, z j • (euclidColVec B) j = y := by
    rw [sum_smul_euclidColVec]
    have hmul : B *ᵥ z = y.ofLp := by
      dsimp [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    ext i; exact congrFun hmul i
  have hsub : x - y = ∑ j : Fin k, ((u j : ℝ) - z j) • (euclidColVec B) j := by
    rw [← hu, ← hy_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
  let t : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ (u j : ℝ) ≠ z j
  have ht : t.Nonempty := by
    by_contra hne; apply hxy; refine sub_eq_zero.mp (hsub.trans (Finset.sum_eq_zero fun j _ ↦ ?_))
    have hj : (u j : ℝ) = z j := by
      by_contra hne_j; exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩⟩
    rw [hj, sub_self, zero_smul]
  let m : Fin k := t.max' ht
  have hum_ne : (u m : ℝ) ≠ z m := (Finset.mem_filter.mp (Finset.max'_mem t ht)).2
  have hinner : inner ℝ (x - y) ((gsoVec (euclidColVec B)) m) =
      ((u m : ℝ) - z m) * ‖(gsoVec (euclidColVec B)) m‖ ^ 2 := by
    rw [hsub, sum_inner]; simp_rw [real_inner_smul_left]; rw [Finset.sum_eq_single m]
    · have hmu1 := gsoMu_self hB m
      rw [gsoMu_def, div_eq_one_iff_eq (gsoVec_norm_sq_pos hB m).ne'] at hmu1
      rw [hmu1]
    · intro j _ hjm
      rcases lt_or_gt_of_ne hjm with hlt | hgt
      · have hmu0 := gsoMu_eq_zero_of_lt (euclidColVec B) hlt
        rw [gsoMu_def, div_eq_zero_iff] at hmu0
        rw [hmu0.resolve_right (gsoVec_norm_sq_pos hB m).ne', mul_zero]
      · have hj_eq : (u j : ℝ) = z j := by
          by_contra hne_j
          exact not_lt_of_ge
            (Finset.le_max' t j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩)) hgt
        rw [hj_eq, sub_self, zero_mul]
    · intro hm_abs; exact absurd (Finset.mem_univ m) hm_abs
  have hgm_pos : 0 < ‖(gsoVec (euclidColVec B)) m‖ := norm_pos_iff.mpr (gsoVec_ne_zero hB m)
  have hcs : |(u m : ℝ) - z m| * ‖(gsoVec (euclidColVec B)) m‖ ≤ ‖x - y‖ :=
    le_of_mul_le_mul_right (by
      calc |(u m : ℝ) - z m| * ‖(gsoVec (euclidColVec B)) m‖ * ‖(gsoVec (euclidColVec B)) m‖
          = |(u m : ℝ) - z m| * ‖(gsoVec (euclidColVec B)) m‖ ^ 2 := by ring
        _ = |inner ℝ (x - y) ((gsoVec (euclidColVec B)) m)| := by
            rw [hinner, abs_mul, abs_of_nonneg (sq_nonneg ‖(gsoVec (euclidColVec B)) m‖)]
        _ ≤ ‖x - y‖ * ‖(gsoVec (euclidColVec B)) m‖ := abs_real_inner_le_norm _ _) hgm_pos
  have hsigma_le : lllSigma B y ≤ |(u m : ℝ) - z m| := by
    by_cases hy : y ∈ (euclidColLattice B)
    · rw [lllSigma_of_mem hy]
      obtain ⟨v, hv⟩ := (mem_euclidColLattice_iff B y).mp hy
      have hvz : ∀ j : Fin k, z j = (v j : ℝ) := fun j ↦ by
        have hlin_eq : ∑ r : Fin k, (z r - (v r : ℝ)) • (euclidColVec B) r = 0 := by
          simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, hy_eq, hv, sub_self]
        exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hB _ hlin_eq j)
      rw [hvz m, ← Int.cast_sub]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hum_ne (by rw [hvz m, h]))
    · obtain ⟨i₀, hi₀⟩ := exists_isGreatest_inv_mulVec_ne_zero hB hy
      rw [lllSigma_of_notMem hy hi₀]
      change Real.distInt (z i₀) ≤ |(u m : ℝ) - z m|
      rcases lt_trichotomy i₀ m with hlt | heq | hgt
      · have hzm0 : z m = 0 := by
          by_contra hzm; exact not_lt_of_ge (hi₀.2 hzm) hlt
        have hum0 : u m ≠ 0 := fun h0 ↦ hum_ne (by rw [h0, Int.cast_zero, hzm0])
        have h1 : (1 : ℝ) ≤ |(u m : ℝ) - z m| := by
          rw [hzm0, sub_zero]; exact_mod_cast Int.one_le_abs hum0
        exact (Real.distInt_le_half (z i₀)).trans (by linarith)
      · rw [heq, abs_sub_comm]; exact Real.distInt_le_abs_sub_int (z m) (u m)
      · have hui₀ : (u i₀ : ℝ) = z i₀ := by
          by_contra hne_i₀
          exact not_lt_of_ge
            (Finset.le_max' t i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hne_i₀⟩)) hgt
        rw [← hui₀, Real.distInt_intCast]; exact abs_nonneg _
  rw [lllC2_eq_sigma_mul_inf_gsoVec hk hB y]
  exact (mul_le_mul hsigma_le
    (Finset.inf'_le (fun j : Fin k ↦ ‖(gsoVec (euclidColVec B)) j‖) (Finset.mem_univ m))
    (Finset.le_inf' _ _ fun _ _ ↦ norm_nonneg _) (abs_nonneg _)).trans hcs

/-- **LLL Lattice-Distance Lower Bound**: for any full-rank basis matrix `B` in dimension `k ≥ 1`
and any target vector `y ∈ EuclideanSpace ℝ (Fin k)`,
`lllC2 hk B y ≤ latticeDist (euclidColLattice B) y`. -/
theorem lllC2_le_latticeDist {k : ℕ} (hk : 1 ≤ k) {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : LinearIndependent ℝ (euclidColVec B)) (y : EuclideanSpace ℝ (Fin k)) :
    lllC2 hk B y ≤ latticeDist (euclidColLattice B) y := by
  obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := exists_mem_euclidColLattice_ne hk hB y
  refine le_csInf ⟨‖x₁ - y‖, ⟨x₁, ⟨hx₁_mem, hx₁_ne⟩, rfl⟩⟩ ?_
  rintro _ ⟨x, ⟨hx_mem, hx_ne⟩, rfl⟩
  exact lllC2_le_norm_sub hk hB hx_mem hx_ne

end Papers.arxiv_2504_19052
