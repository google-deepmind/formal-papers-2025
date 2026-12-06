module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bich Van Nguyen, Nguyen Cao Manh Thang,
   "Representation Theory of $UT_3(\mathbb{F}_3)$ and its Applications to Equivariant
   Decomposition in Neural Architectures", arXiv:2507.08397, https://arxiv.org/abs/2507.08397.
   Original paper copyright (c) 2025 Bich Van Nguyen and Nguyen Cao Manh Thang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_08397.CharacterTable
public import Papers.arxiv_2507_08397.FilterPartition
public import Papers.arxiv_2507_08397.NestedSubrepresentations

/-!
# Irrep-Wise $\mathrm{UT}_3(\mathbb{F}_3)$ G-CNN Architecture and Unitary Norm Nonlinearities

This module formalizes Section 4.1 (`Paper-AMC2025-nbvan-v6.tex`, lines 923–967) of
Bich Van Nguyen and Nguyen Cao Manh Thang, *"Representation Theory of $UT_3(\mathbb{F}_3)$ and its
Applications to Equivariant Decomposition in Neural Architectures"* (`arXiv:2507.08397v1`).

Section 4.1 structures a $\mathrm{UT}_3(\mathbb{F}_3)$-equivariant G-CNN directly on the $11$
irreducible representations `ut3Irrep`: block-Kronecker filters
$\Psi_{i i}(g) = A^{(i)}(g) \otimes I_{d_i}$, irrep-wise group convolution, concatenation channel
dimension $C = \sum_{i=1}^9 C_i + 3 C_{10} + 3 C_{11}$, and norm nonlinearities
$\sigma(v) = \phi(\|v\|) \cdot v / \|v\|$ on the $3$-dimensional (and $1$-dimensional) branches.
Because every irreducible representation `ut3Irrep j` preserves the standard Hermitian $L^2$ norm on
`EuclideanSpace ℂ (Fin (ut3IrrepDim j))`, the norm nonlinearity is strictly
$\mathrm{UT}_3(\mathbb{F}_3)$-equivariant.

We conclude with an intended-domain joint non-vacuity verification instantiating both the
Kronecker filter-partition theorem and the nested subrepresentation-chain preservation theorem on
the $5$-dimensional mixed representation $\rho_{0,0} \oplus \rho_{1,0} \oplus \rho_1$ of
$\mathrm{UT}_3(\mathbb{F}_3)$.

## Main declarations

* **Irrep-wise G-CNN convolution and channel counts (§4.1)**:
  * `ut3IrrepFilter`, `ut3IrrepFilter_def`, `ut3IrrepFilter_apply`,
    `isEquivariantFilter_ut3IrrepFilter`, `toMatrix_ut3IrrepFilter_of_ne`,
    `toMatrix_ut3IrrepFilter_diag`: block-Kronecker equivariant filter
    $\bigoplus_i A^{(i)}(g) \otimes I_{d_i}$ on `directSumPow ut3Irrep`.
  * `ut3IrrepWiseConv`, `ut3IrrepWiseConv_def`, `ut3IrrepWiseConv_apply`,
    `ut3IrrepWiseConv_eq_steerableConv`, `ut3IrrepWiseConv_steerableFeatureRep`: irrep-wise
    group convolution and its exact $\mathrm{UT}_3(\mathbb{F}_3)$-equivariance.
  * `finrank_ut3IrrepFeatureSpace`, `finrank_equivariantFilterSubmodule_ut3`,
    `finrank_unconstrainedFilterSpace_ut3`: total concatenated channel dimension
    $\sum_{i < 9} C_i + 3 C_9 + 3 C_{10}$ and exact equivariant vs. unconstrained filter counts.
* **Unitarity and equivariant norm nonlinearity (§4.1)**:
  * `ut3IrrepEuclidean`, `ut3IrrepEuclidean_def`, `ut3IrrepEuclidean_apply`,
    `norm_ut3IrrepEuclidean`: Euclidean-space realization of `ut3Irrep j` on
    `EuclideanSpace ℂ (Fin (ut3IrrepDim j))` and exact preservation of the Hermitian $L^2$ norm.
  * `normNonlinearity`, `normNonlinearity_def`, `normNonlinearity_zero`,
    `normNonlinearity_of_ne_zero`, `normNonlinearity_ut3IrrepEuclidean`,
    `normNonlinearityFeatureMap`, `normNonlinearityFeatureMap_def`,
    `normNonlinearityFeatureMap_apply`, `normNonlinearityFeatureMap_steerableFeatureRep`,
    `pointwiseAct_leftTranslationRep`: zero-guarded norm nonlinearity and its exact equivariance
    on fiber vectors and steerable feature maps, plus scalar pointwise activations on
    `leftTranslationRep`.
* **Intended-domain joint non-vacuity check on $\mathrm{UT}_3(\mathbb{F}_3)$**:
  * `ut3MixedRep_kronecker_filter_partition_and_nested_chain`: instantiates both the Kronecker
    filter-partition theorem and the nested subrepresentation-chain preservation theorem on a
    strictly increasing $3$-step chain inside the $5$-dimensional mixed representation
    $\rho_{0,0} \oplus \rho_{1,0} \oplus \rho_1$ of $\mathrm{UT}_3(\mathbb{F}_3)$.

## Source correspondence

* **§4.1 (`Paper-AMC2025-nbvan-v6.tex`, lines 930–967)**: `ut3IrrepFilter`,
  `toMatrix_ut3IrrepFilter_diag`, `ut3IrrepWiseConv`, `ut3IrrepWiseConv_steerableFeatureRep`,
  `ut3IrrepEuclidean`, `norm_ut3IrrepEuclidean`, `normNonlinearity`,
  `normNonlinearity_ut3IrrepEuclidean`, `normNonlinearityFeatureMap_steerableFeatureRep`,
  `finrank_ut3IrrepFeatureSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_08397

open Matrix Subgroup Representation

/-! ### 1. Irrep-Wise $\mathrm{UT}_3(\mathbb{F}_3)$ G-CNN Convolution and Dimension Counts -/

section IrrepWiseGCNN

/-- Block-Kronecker equivariant filter on `directSumPow ut3Irrep C_in →ₗ[ℂ] directSumPow ut3Irrep
C_out` determined by irrep-wise channel matrices `A j g : Matrix (Fin (C_out j)) (Fin (C_in j)) ℂ`,
corresponding to $\Psi_{j j}(g) = A^{(j)}(g) \otimes I_{d_j}$. -/
@[nolint defsWithUnderscore]
noncomputable def ut3IrrepFilter {C_in C_out : Fin 11 → ℕ}
    (A : ∀ j : Fin 11, TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      Matrix (Fin (C_out j)) (Fin (C_in j)) ℂ)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    (∀ j : Fin 11, Fin (C_in j) → Fin (ut3IrrepDim j) → ℂ) →ₗ[ℂ]
      (∀ j : Fin 11, Fin (C_out j) → Fin (ut3IrrepDim j) → ℂ) :=
  ((intertwiningMapDirectSumPowEquivMatrix ut3Irrep pairwise_isEmpty_equiv_ut3Irrep
      C_in C_out).symm fun j ↦ A j g).toLinearMap

/-- Defining formula for `ut3IrrepFilter`. -/
theorem ut3IrrepFilter_def {C_in C_out : Fin 11 → ℕ}
    (A : ∀ j : Fin 11, TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      Matrix (Fin (C_out j)) (Fin (C_in j)) ℂ)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    ut3IrrepFilter A g =
      ((intertwiningMapDirectSumPowEquivMatrix ut3Irrep pairwise_isEmpty_equiv_ut3Irrep
        C_in C_out).symm fun j ↦ A j g).toLinearMap := (rfl)

@[simp, grind =]
theorem ut3IrrepFilter_apply {C_in C_out : Fin 11 → ℕ}
    (A : ∀ j : Fin 11, TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      Matrix (Fin (C_out j)) (Fin (C_in j)) ℂ)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
    (x : ∀ j : Fin 11, Fin (C_in j) → Fin (ut3IrrepDim j) → ℂ)
    (j : Fin 11) (r : Fin (C_out j)) (q : Fin (ut3IrrepDim j)) :
    ut3IrrepFilter A g x j r q = ∑ l : Fin (C_in j), A j g r l * x j l q :=
  intertwiningMapDirectSumPowEquivMatrix_symm_apply ut3Irrep pairwise_isEmpty_equiv_ut3Irrep
    C_in C_out (fun i ↦ A i g) x j r q

/-- Every block-Kronecker irrep filter `ut3IrrepFilter A` satisfies the steerable equivariance
constraint `IsEquivariantFilter`. -/
theorem isEquivariantFilter_ut3IrrepFilter {C_in C_out : Fin 11 → ℕ}
    (A : ∀ j : Fin 11, TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      Matrix (Fin (C_out j)) (Fin (C_in j)) ℂ) :
    IsEquivariantFilter (directSumPow ut3Irrep C_in) (directSumPow ut3Irrep C_out)
      (ut3IrrepFilter A) := by
  rw [isEquivariantFilter_iff]
  intro g u
  exact ((intertwiningMapDirectSumPowEquivMatrix ut3Irrep pairwise_isEmpty_equiv_ut3Irrep
    C_in C_out).symm fun j ↦ A j g).isIntertwining' u

/-- Off-diagonal isotypic matrix blocks (`j ≠ i`) of `ut3IrrepFilter A g` vanish identically. -/
theorem toMatrix_ut3IrrepFilter_of_ne {C_in C_out : Fin 11 → ℕ}
    (A : ∀ j : Fin 11, TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      Matrix (Fin (C_out j)) (Fin (C_in j)) ℂ)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
    {j i : Fin 11} (hij : j ≠ i)
    (kp : Fin (C_out j) × Fin (ut3IrrepDim j)) (lq : Fin (C_in i) × Fin (ut3IrrepDim i)) :
    LinearMap.toMatrix (directSumPowBasis ℂ C_in ut3IrrepDim)
        (directSumPowBasis ℂ C_out ut3IrrepDim) (ut3IrrepFilter A g) ⟨j, kp⟩ ⟨i, lq⟩ = 0 :=
  toMatrix_intertwiningMapDirectSumPow_of_ne ut3Irrep pairwise_isEmpty_equiv_ut3Irrep C_in C_out
    ((intertwiningMapDirectSumPowEquivMatrix ut3Irrep pairwise_isEmpty_equiv_ut3Irrep
      C_in C_out).symm fun l ↦ A l g) hij kp lq

/-- Diagonal isotypic matrix blocks of `ut3IrrepFilter A g` equal `A i g ⊗ I_{d_i}`. -/
theorem toMatrix_ut3IrrepFilter_diag {C_in C_out : Fin 11 → ℕ}
    (A : ∀ j : Fin 11, TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      Matrix (Fin (C_out j)) (Fin (C_in j)) ℂ)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) (i : Fin 11) :
    Matrix.of (fun kp lq ↦
        LinearMap.toMatrix (directSumPowBasis ℂ C_in ut3IrrepDim)
          (directSumPowBasis ℂ C_out ut3IrrepDim) (ut3IrrepFilter A g) ⟨i, kp⟩ ⟨i, lq⟩) =
      Matrix.kroneckerMap (· * ·) (A i g)
        (1 : Matrix (Fin (ut3IrrepDim i)) (Fin (ut3IrrepDim i)) ℂ) := by
  have hdiag := toMatrix_intertwiningMapDirectSumPow_diag ut3Irrep pairwise_isEmpty_equiv_ut3Irrep
    C_in C_out ((intertwiningMapDirectSumPowEquivMatrix ut3Irrep pairwise_isEmpty_equiv_ut3Irrep
      C_in C_out).symm fun l ↦ A l g) i
  simpa [ut3IrrepFilter_def] using hdiag

/-- Irrep-wise $\mathrm{UT}_3(\mathbb{F}_3)$ group convolution layer:
`[f_j^{(ℓ+1)}](x)_r = ∑_{y ∈ G} ∑_l A_j(x⁻¹ y)_{r l} f_j^{(ℓ)}(y)_l`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3IrrepWiseConv {C_in C_out : Fin 11 → ℕ}
    (f : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      ∀ j : Fin 11, Fin (C_in j) → Fin (ut3IrrepDim j) → ℂ)
    (A : ∀ j : Fin 11, TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      Matrix (Fin (C_out j)) (Fin (C_in j)) ℂ)
    (x : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
    (j : Fin 11) (r : Fin (C_out j)) (q : Fin (ut3IrrepDim j)) : ℂ :=
  ∑ y : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
    ∑ l : Fin (C_in j), A j (x⁻¹ * y) r l * f y j l q

/-- Defining formula for `ut3IrrepWiseConv`. -/
theorem ut3IrrepWiseConv_def {C_in C_out : Fin 11 → ℕ}
    (f : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      ∀ j : Fin 11, Fin (C_in j) → Fin (ut3IrrepDim j) → ℂ)
    (A : ∀ j : Fin 11, TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      Matrix (Fin (C_out j)) (Fin (C_in j)) ℂ) :
    ut3IrrepWiseConv f A = fun x j r q ↦
      ∑ y : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
        ∑ l : Fin (C_in j), A j (x⁻¹ * y) r l * f y j l q := (rfl)

@[simp, grind =]
theorem ut3IrrepWiseConv_apply {C_in C_out : Fin 11 → ℕ}
    (f : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      ∀ j : Fin 11, Fin (C_in j) → Fin (ut3IrrepDim j) → ℂ)
    (A : ∀ j : Fin 11, TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      Matrix (Fin (C_out j)) (Fin (C_in j)) ℂ)
    (x : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
    (j : Fin 11) (r : Fin (C_out j)) (q : Fin (ut3IrrepDim j)) :
    ut3IrrepWiseConv f A x j r q =
      ∑ y : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
        ∑ l : Fin (C_in j), A j (x⁻¹ * y) r l * f y j l q := (rfl)

/-- Irrep-wise convolution agrees identically with steerable convolution using
`ut3IrrepFilter A`. -/
theorem ut3IrrepWiseConv_eq_steerableConv {C_in C_out : Fin 11 → ℕ}
    (f : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      ∀ j : Fin 11, Fin (C_in j) → Fin (ut3IrrepDim j) → ℂ)
    (A : ∀ j : Fin 11, TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      Matrix (Fin (C_out j)) (Fin (C_in j)) ℂ) :
    ut3IrrepWiseConv f A = steerableConv f (ut3IrrepFilter A) := by
  ext x j r q
  simp [ut3IrrepWiseConv_apply, steerableConv_apply, Finset.sum_apply, ut3IrrepFilter_apply]

/-- **Equivariance of the irrep-wise $\mathrm{UT}_3(\mathbb{F}_3)$ G-CNN convolution layer**:
`ut3IrrepWiseConv` intertwines `steerableFeatureRep (directSumPow ut3Irrep C_in)` and
`steerableFeatureRep (directSumPow ut3Irrep C_out)`. -/
theorem ut3IrrepWiseConv_steerableFeatureRep {C_in C_out : Fin 11 → ℕ}
    (u : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
    (f : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      ∀ j : Fin 11, Fin (C_in j) → Fin (ut3IrrepDim j) → ℂ)
    (A : ∀ j : Fin 11, TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      Matrix (Fin (C_out j)) (Fin (C_in j)) ℂ) :
    ut3IrrepWiseConv (steerableFeatureRep (directSumPow ut3Irrep C_in) u f) A =
      steerableFeatureRep (directSumPow ut3Irrep C_out) u (ut3IrrepWiseConv f A) := by
  rw [ut3IrrepWiseConv_eq_steerableConv, ut3IrrepWiseConv_eq_steerableConv]
  funext x j r q
  exact congrFun (congrFun (congrFun
    (steerableConv_steerableFeatureRep (isEquivariantFilter_ut3IrrepFilter A) u f x) j) r) q

/-- **Concatenated irrep feature-channel dimension**:
$\dim\left(\bigoplus_{j=0}^{10} V_j^{\oplus C_j}\right) =
\sum_{i=0}^8 C_i + 3 C_9 + 3 C_{10}$. -/
theorem finrank_ut3IrrepFeatureSpace (C : Fin 11 → ℕ) :
    Module.finrank ℂ (∀ j : Fin 11, Fin (C j) → Fin (ut3IrrepDim j) → ℂ) =
      (∑ i : Fin 9, C ⟨i.1, by omega⟩) + 3 * C 9 + 3 * C 10 := by
  have hsum : Module.finrank ℂ (∀ j : Fin 11, Fin (C j) → Fin (ut3IrrepDim j) → ℂ) =
      ∑ j : Fin 11, C j * ut3IrrepDim j := by
    rw [Module.finrank_eq_card_basis (directSumPowBasis ℂ C ut3IrrepDim), Fintype.card_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hsum, Fin.sum_univ_succAbove _ (10 : Fin 11)]
  have h10 : ut3IrrepDim 10 = 3 := ut3IrrepDim_of_nine_le (by decide)
  have h9 : ut3IrrepDim 9 = 3 := ut3IrrepDim_of_nine_le (by decide)
  have hcast : ∀ i : Fin 10, (Fin.succAbove (10 : Fin 11) i) = ⟨i.1, by omega⟩ := fun i ↦ by
    apply Fin.ext
    change (Fin.succAbove (10 : Fin 11) i).val = i.val
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]
    exact Fin.val_castSucc i
  simp_rw [hcast]
  rw [Fin.sum_univ_succAbove _ (9 : Fin 10)]
  have hcast9 : ∀ i : Fin 9,
      (⟨(Fin.succAbove (9 : Fin 10) i).1, by omega⟩ : Fin 11) = ⟨i.1, by omega⟩ := fun i ↦ by
    apply Fin.ext
    change (Fin.succAbove (9 : Fin 10) i).val = i.val
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]
    exact Fin.val_castSucc i
  simp_rw [hcast9]
  have hlt9 : ∀ i : Fin 9, C ⟨i.1, by omega⟩ * ut3IrrepDim ⟨i.1, by omega⟩ = C ⟨i.1, by omega⟩ :=
    fun i ↦ by rw [ut3IrrepDim_of_lt_nine i.isLt, mul_one]
  simp_rw [hlt9]
  have hfin9 : (⟨(9 : Fin 10).1, by omega⟩ : Fin 11) = 9 := rfl
  rw [hfin9, h9, h10]
  ring

/-- **Equivariant filter dimension on $\mathrm{UT}_3(\mathbb{F}_3)$**: the complex dimension of
`equivariantFilterSubmodule (directSumPow ut3Irrep C_in) (directSumPow ut3Irrep C_out)` equals
`27 * ∑ j : Fin 11, C_in j * C_out j`. -/
theorem finrank_equivariantFilterSubmodule_ut3 (C_in C_out : Fin 11 → ℕ) :
    Module.finrank ℂ
        (equivariantFilterSubmodule (directSumPow ut3Irrep C_in) (directSumPow ut3Irrep C_out)) =
      27 * ∑ j : Fin 11, C_in j * C_out j := by
  let eInt := intertwiningMapDirectSumPowEquivMatrix ut3Irrep pairwise_isEmpty_equiv_ut3Irrep
    C_in C_out
  let eAll :=
    (equivariantFilterSubmoduleEquivFunIntertwiningMap
      (directSumPow ut3Irrep C_in) (directSumPow ut3Irrep C_out)).trans
      (LinearEquiv.piCongrRight fun _ ↦ eInt)
  rw [LinearEquiv.finrank_eq eAll, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    fintypeCard_ut3_zmod3, smul_eq_mul, Module.finrank_pi_fintype]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin,
    Nat.mul_comm]

/-- **Unconstrained filter dimension on $\mathrm{UT}_3(\mathbb{F}_3)$**: the full filter space
between `directSumPow ut3Irrep C_in` and `directSumPow ut3Irrep C_out` has complex dimension
`27 * (∑ j, C_in j * ut3IrrepDim j) * (∑ j, C_out j * ut3IrrepDim j)`. -/
theorem finrank_unconstrainedFilterSpace_ut3 (C_in C_out : Fin 11 → ℕ) :
    Module.finrank ℂ
        (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
          (∀ j : Fin 11, Fin (C_in j) → Fin (ut3IrrepDim j) → ℂ) →ₗ[ℂ]
            (∀ j : Fin 11, Fin (C_out j) → Fin (ut3IrrepDim j) → ℂ)) =
      27 * (∑ j : Fin 11, C_in j * ut3IrrepDim j) * (∑ j : Fin 11, C_out j * ut3IrrepDim j) := by
  have hdim : ∀ C : Fin 11 → ℕ,
      Module.finrank ℂ (∀ j : Fin 11, Fin (C j) → Fin (ut3IrrepDim j) → ℂ) =
        ∑ j : Fin 11, C j * ut3IrrepDim j := fun C ↦ by
    rw [Module.finrank_eq_card_basis (directSumPowBasis ℂ C ut3IrrepDim), Fintype.card_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hLin : Module.finrank ℂ
      ((∀ j : Fin 11, Fin (C_in j) → Fin (ut3IrrepDim j) → ℂ) →ₗ[ℂ]
        (∀ j : Fin 11, Fin (C_out j) → Fin (ut3IrrepDim j) → ℂ)) =
      (∑ j : Fin 11, C_in j * ut3IrrepDim j) * (∑ j : Fin 11, C_out j * ut3IrrepDim j) := by
    rw [(LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _)).finrank_eq,
      Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin,
      hdim C_in, hdim C_out, Nat.mul_comm]
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, fintypeCard_ut3_zmod3,
    smul_eq_mul, hLin, Nat.mul_assoc]

end IrrepWiseGCNN

/-! ### 2. Unitarity of $\mathrm{UT}_3(\mathbb{F}_3)$ Irreps and Norm Nonlinearity Equivariance -/

section UnitarityAndNormNonlinearity

/-- Realization of `ut3Irrep j` on the complex Hilbert space
`EuclideanSpace ℂ (Fin (ut3IrrepDim j))`. -/
@[nolint defsWithUnderscore]
noncomputable def ut3IrrepEuclidean (j : Fin 11) :
    Representation ℂ (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
      (EuclideanSpace ℂ (Fin (ut3IrrepDim j))) where
  toFun g :=
    (EuclideanSpace.equiv (Fin (ut3IrrepDim j)) ℂ).toLinearEquiv.symm.toLinearMap ∘ₗ
      ut3Irrep j g ∘ₗ
      (EuclideanSpace.equiv (Fin (ut3IrrepDim j)) ℂ).toLinearEquiv.toLinearMap
  map_one' := LinearMap.ext fun v ↦ by
    simp only [map_one, Module.End.one_eq_id, LinearMap.comp_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  map_mul' g₁ g₂ := LinearMap.ext fun v ↦ by
    simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]

/-- Defining formula for `ut3IrrepEuclidean`. -/
theorem ut3IrrepEuclidean_def (j : Fin 11)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    ut3IrrepEuclidean j g =
      (EuclideanSpace.equiv (Fin (ut3IrrepDim j)) ℂ).toLinearEquiv.symm.toLinearMap ∘ₗ
        ut3Irrep j g ∘ₗ
        (EuclideanSpace.equiv (Fin (ut3IrrepDim j)) ℂ).toLinearEquiv.toLinearMap := (rfl)

@[simp, grind =]
theorem ut3IrrepEuclidean_apply (j : Fin 11)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
    (v : EuclideanSpace ℂ (Fin (ut3IrrepDim j))) (q : Fin (ut3IrrepDim j)) :
    (ut3IrrepEuclidean j g v).ofLp q = ut3Irrep j g v.ofLp q := (rfl)

private lemma norm_cubeRootOmega_pow (n : ℕ) : ‖cubeRootOmega ^ n‖ = 1 := by
  rw [norm_pow, norm_cubeRootOmega, one_pow]

/-- **Unitarity of all $11$ irreducible representations of $\mathrm{UT}_3(\mathbb{F}_3)$**:
every `ut3IrrepEuclidean j g` preserves the Hermitian $L^2$ norm on
`EuclideanSpace ℂ (Fin (ut3IrrepDim j))`. -/
theorem norm_ut3IrrepEuclidean (j : Fin 11)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
    (v : EuclideanSpace ℂ (Fin (ut3IrrepDim j))) :
    ‖ut3IrrepEuclidean j g v‖ = ‖v‖ := by
  have hsq : ‖ut3IrrepEuclidean j g v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    by_cases hj : j.val < 9
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      change ‖(ut3IrrepEuclidean j g v).ofLp q‖ ^ 2 = ‖v.ofLp q‖ ^ 2
      rw [ut3IrrepEuclidean_apply, ut3Irrep_apply_of_lt_nine hj, norm_mul, norm_cubeRootOmega_pow,
        one_mul]
    · have hj9 : 9 ≤ j.val := Nat.le_of_not_lt hj
      let e : Fin (ut3IrrepDim j) ≃ ZMod 3 :=
        (finCongr (ut3IrrepDim_of_nine_le hj9)).trans
          { toFun i := (i.val : ZMod 3)
            invFun n := ⟨n.val, n.val_lt⟩
            left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
            right_inv n := ZMod.natCast_zmod_val n }
      let σ : Fin (ut3IrrepDim j) ≃ Fin (ut3IrrepDim j) :=
        e.trans ((Equiv.addLeft (ut3CoordA g)).trans e.symm)
      refine Fintype.sum_equiv σ _ _ fun q ↦ ?_
      change ‖(ut3IrrepEuclidean j g v).ofLp q‖ ^ 2 = ‖v.ofLp (σ q)‖ ^ 2
      rw [ut3IrrepEuclidean_apply, ut3Irrep_apply_of_nine_le hj9, norm_mul, norm_cubeRootOmega_pow,
        one_mul]
      congr 2
  have hnonneg₁ : 0 ≤ ‖ut3IrrepEuclidean j g v‖ := norm_nonneg _
  have hnonneg₂ : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith

/-- Zero-guarded norm nonlinearity $\sigma_\phi(v) = (\phi(\|v\|) / \|v\|) \cdot v$ (vanishing at
$v = 0$) on `EuclideanSpace ℂ (Fin d)` for a scalar activation function `φ : ℝ → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def normNonlinearity {d : ℕ} (φ : ℝ → ℝ)
    (v : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  if v = 0 then 0 else ((φ ‖v‖ / ‖v‖ : ℝ) : ℂ) • v

/-- Defining formula for `normNonlinearity`. -/
theorem normNonlinearity_def {d : ℕ} (φ : ℝ → ℝ) (v : EuclideanSpace ℂ (Fin d)) :
    normNonlinearity φ v = if v = 0 then 0 else ((φ ‖v‖ / ‖v‖ : ℝ) : ℂ) • v := (rfl)

@[simp]
theorem normNonlinearity_zero {d : ℕ} (φ : ℝ → ℝ) :
    normNonlinearity φ (0 : EuclideanSpace ℂ (Fin d)) = 0 := by
  simp [normNonlinearity_def]

/-- On any nonzero vector `v ≠ 0`, `normNonlinearity φ v` rescales `v` by `φ ‖v‖ / ‖v‖`. -/
theorem normNonlinearity_of_ne_zero {d : ℕ} (φ : ℝ → ℝ)
    {v : EuclideanSpace ℂ (Fin d)} (hv : v ≠ 0) :
    normNonlinearity φ v = ((φ ‖v‖ / ‖v‖ : ℝ) : ℂ) • v := by
  rw [normNonlinearity_def, ite_eq_right hv]

/-- **Equivariance of the norm nonlinearity on fiber vectors**: for every irrep `j : Fin 11` (in
particular both three-dimensional irreps `j = 9, 10`) and every scalar activation `φ : ℝ → ℝ`,
`normNonlinearity φ` commutes with `ut3IrrepEuclidean j g`. -/
theorem normNonlinearity_ut3IrrepEuclidean (j : Fin 11) (φ : ℝ → ℝ)
    (g : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
    (v : EuclideanSpace ℂ (Fin (ut3IrrepDim j))) :
    normNonlinearity φ (ut3IrrepEuclidean j g v) =
      ut3IrrepEuclidean j g (normNonlinearity φ v) := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have hgv : ut3IrrepEuclidean j g v ≠ 0 := fun h0 ↦ hv <| by
      have hn := norm_ut3IrrepEuclidean j g v
      rw [h0, norm_zero] at hn
      exact norm_eq_zero.mp hn.symm
    rw [normNonlinearity_of_ne_zero φ hgv, normNonlinearity_of_ne_zero φ hv,
      norm_ut3IrrepEuclidean, map_smul]

/-- Pointwise norm nonlinearity applied to a steerable feature map
`f : UT_3(𝔽_3) → EuclideanSpace ℂ (Fin d)`. -/
@[nolint defsWithUnderscore]
noncomputable def normNonlinearityFeatureMap {d : ℕ} (φ : ℝ → ℝ)
    (f : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) → EuclideanSpace ℂ (Fin d))
    (x : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) : EuclideanSpace ℂ (Fin d) :=
  normNonlinearity φ (f x)

/-- Defining formula for `normNonlinearityFeatureMap`. -/
theorem normNonlinearityFeatureMap_def {d : ℕ} (φ : ℝ → ℝ)
    (f : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) → EuclideanSpace ℂ (Fin d)) :
    normNonlinearityFeatureMap φ f = fun x ↦ normNonlinearity φ (f x) := (rfl)

@[simp, grind =]
theorem normNonlinearityFeatureMap_apply {d : ℕ} (φ : ℝ → ℝ)
    (f : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) → EuclideanSpace ℂ (Fin d))
    (x : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)) :
    normNonlinearityFeatureMap φ f x = normNonlinearity φ (f x) := (rfl)

/-- **Steerable equivariance of pointwise norm nonlinearity**: `normNonlinearityFeatureMap φ`
commutes with `steerableFeatureRep (ut3IrrepEuclidean j)` for every irrep `j : Fin 11`. -/
theorem normNonlinearityFeatureMap_steerableFeatureRep (j : Fin 11) (φ : ℝ → ℝ)
    (u : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3))
    (f : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      EuclideanSpace ℂ (Fin (ut3IrrepDim j))) :
    normNonlinearityFeatureMap φ (steerableFeatureRep (ut3IrrepEuclidean j) u f) =
      steerableFeatureRep (ut3IrrepEuclidean j) u (normNonlinearityFeatureMap φ f) := by
  funext x
  simp only [normNonlinearityFeatureMap_apply, steerableFeatureRep_apply]
  exact normNonlinearity_ut3IrrepEuclidean j φ u (f (u⁻¹ * x))

/-- Any pointwise activation function `σ : ℝ → ℝ` (in particular ReLU `fun x ↦ max 0 x`) commutes
with the left-translation representation `leftTranslationRep ℝ G ℝ`. -/
theorem pointwiseAct_leftTranslationRep {G : Type*} [Group G] (σ : ℝ → ℝ) (u : G) (f : G → ℝ) :
    (fun x ↦ σ (leftTranslationRep ℝ G ℝ u f x)) =
      leftTranslationRep ℝ G ℝ u (fun x ↦ σ (f x)) := by
  funext x
  simp

end UnitarityAndNormNonlinearity

/-! ### 3. Intended-Domain Joint Non-Vacuity Verification on $\mathrm{UT}_3(\mathbb{F}_3)$ -/

section IntendedDomainWitness

private def ut3MixedMult : Fin 11 → ℕ :=
  fun j ↦ if j = 0 ∨ j = 3 ∨ j = 9 then 1 else 0

private def ut3SupportSubrep (S : Finset (Fin 11)) :
    Subrepresentation (directSumPow ut3Irrep ut3MixedMult) where
  toSubmodule :=
    { carrier := {v | ∀ j, j ∉ S → v j = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hv hw j hj ↦ by simp [hv j hj, hw j hj]
      smul_mem' := fun c _ hv j hj ↦ by simp [hv j hj] }
  apply_mem_toSubmodule g _ hv j hj := by
    ext r q
    simp [directSumPow_apply, hv j hj]

/-- **Intended-domain joint witness on $\mathrm{UT}_3(\mathbb{F}_3)$**: instantiates both the
Kronecker filter-partition theorem and the nested subrepresentation-chain preservation theorem
jointly on the $5$-dimensional non-abelian mixed representation
$\rho = \rho_{0,0} \oplus \rho_{1,0} \oplus \rho_1$ of $\mathrm{UT}_3(\mathbb{F}_3)$, with
equivariant filter dimension `27 * 3 = 81` versus unconstrained filter dimension `27 * 25 = 675`,
and a strictly increasing $3$-step subrepresentation chain
`⊥ < V_1 < V_2 < V_3 = ⊤` preserved by a steerable convolution operator. -/
theorem ut3MixedRep_kronecker_filter_partition_and_nested_chain :
    let m : Fin 11 → ℕ := fun j ↦ if j = 0 ∨ j = 3 ∨ j = 9 then 1 else 0
    let ρ := directSumPow ut3Irrep m
    Module.finrank ℂ (∀ j : Fin 11, Fin (m j) → Fin (ut3IrrepDim j) → ℂ) = 5 ∧
      Module.finrank ℂ (equivariantFilterSubmodule ρ ρ) = 81 ∧
      Module.finrank ℂ
        (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
          (∀ j : Fin 11, Fin (m j) → Fin (ut3IrrepDim j) → ℂ) →ₗ[ℂ]
            (∀ j : Fin 11, Fin (m j) → Fin (ut3IrrepDim j) → ℂ)) = 675 ∧
      (∃ (m' : Fin (Nat.card (ConjClasses
          (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)))) → ℕ)
        (eV : (Σ i : Fin (Nat.card (ConjClasses
          (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)))),
          Fin (m' i) × Fin (TauCeti.characterDegree ℂ i)) ≃
            Fin (Module.finrank ℂ (∀ j : Fin 11, Fin (m j) → Fin (ut3IrrepDim j) → ℂ)))
        (Q : GL (Fin (Module.finrank ℂ (∀ j : Fin 11, Fin (m j) → Fin (ut3IrrepDim j) → ℂ))) ℂ),
        Nonempty (ρ.Equiv (directSumPow (TauCeti.irreducibleRepresentation ℂ) m')) ∧
        (∀ u : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3),
          (((Q⁻¹ : Matrix _ _ ℂ) *
            LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _) (ρ u) *
            (Q : Matrix _ _ ℂ)).submatrix eV eV) =
          Matrix.blockDiagonal' fun i ↦
            Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (m' i)) (Fin (m' i)) ℂ)
              (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (TauCeti.characterDegree ℂ i)))
                (Pi.basisFun ℂ (Fin (TauCeti.characterDegree ℂ i)))
                (TauCeti.irreducibleRepresentation ℂ i u))) ∧
        ∀ ψ, IsEquivariantFilter ρ ρ ψ →
          ∃! A : ∀ i : Fin (Nat.card (ConjClasses
            (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)))),
            TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
              Matrix (Fin (m' i)) (Fin (m' i)) ℂ,
            ∀ g,
              (((Q⁻¹ : Matrix _ _ ℂ) *
                LinearMap.toMatrix (Module.finBasis ℂ _) (Module.finBasis ℂ _) (ψ g) *
                (Q : Matrix _ _ ℂ)).submatrix eV eV) =
              Matrix.blockDiagonal' fun i ↦
                Matrix.kroneckerMap (· * ·) (A i g)
                  (1 : Matrix (Fin (TauCeti.characterDegree ℂ i))
                    (Fin (TauCeti.characterDegree ℂ i)) ℂ)) ∧
      (∃ (V_chain W_chain : Fin 4 → Subrepresentation ρ)
        (Ψ : IntertwiningMap (steerableFeatureRep ρ) (steerableFeatureRep ρ)),
        Ψ ≠ 0 ∧
        (∃ (ψ_conv : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
          (∀ j : Fin 11, Fin (m j) → Fin (ut3IrrepDim j) → ℂ) →ₗ[ℂ]
            (∀ j : Fin 11, Fin (m j) → Fin (ut3IrrepDim j) → ℂ))
          (hψ_conv : IsEquivariantFilter ρ ρ ψ_conv),
          Ψ = steerableConvIntertwiner hψ_conv) ∧
        StrictMono V_chain ∧ StrictMono W_chain ∧
        V_chain 0 = ⊥ ∧ V_chain 3 = ⊤ ∧ W_chain 0 = ⊥ ∧ W_chain 3 = ⊤ ∧
        (∀ i : Fin 3, W_chain i.castSucc = convImageSubrep Ψ (V_chain i.castSucc)) ∧
        ∀ i : Fin 4,
          (featureSubrep (V_chain i)).toSubmodule.map Ψ.toLinearMap ≤
            (featureSubrep (W_chain i)).toSubmodule) := by
  intro m ρ
  have hdim : Module.finrank ℂ (∀ j : Fin 11, Fin (m j) → Fin (ut3IrrepDim j) → ℂ) = 5 := by
    rw [finrank_ut3IrrepFeatureSpace]
    dsimp only [m]
    decide
  have heq : Module.finrank ℂ (equivariantFilterSubmodule ρ ρ) = 81 := by
    rw [finrank_equivariantFilterSubmodule_ut3]
    dsimp only [m]
    decide
  have hunc : Module.finrank ℂ
      (TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
        (∀ j : Fin 11, Fin (m j) → Fin (ut3IrrepDim j) → ℂ) →ₗ[ℂ]
          (∀ j : Fin 11, Fin (m j) → Fin (ut3IrrepDim j) → ℂ)) = 675 := by
    rw [finrank_unconstrainedFilterSpace_ut3]
    simp [m, Fin.sum_univ_succ, ut3IrrepDim_def]
  obtain ⟨m', eV, Q, _, hρ_eq, hρ_diag, hpart⟩ :=
    exists_invertible_matrix_self_kronecker_filter_partition ρ (Module.finBasis ℂ _)
  let S : Fin 4 → Finset (Fin 11) := ![∅, {0}, {0, 3}, {0, 3, 9}]
  let V_chain : Fin 4 → Subrepresentation ρ := fun i ↦ ut3SupportSubrep (S i)
  have hV0 : V_chain 0 = ⊥ := by
    apply Subrepresentation.toSubmodule_injective
    ext v
    rw [Subrepresentation.toSubmodule_bot, Submodule.mem_bot]
    change (∀ j, j ∉ S 0 → v j = 0) ↔ v = 0
    simp [S, funext_iff]
  have hV3 : V_chain 3 = ⊤ := by
    apply Subrepresentation.toSubmodule_injective
    ext v
    rw [Subrepresentation.toSubmodule_top]
    change (∀ j, j ∉ S 3 → v j = 0) ↔ v ∈ (⊤ : Submodule ℂ _)
    refine iff_true_intro (fun j hj ↦ ?_) |>.trans (iff_true_intro Submodule.mem_top).symm
    ext r q
    have hzero : m j = 0 := by
      have hne : ¬ (j = 0 ∨ j = 3 ∨ j = 9) := by simpa [S] using hj
      simp [m, hne]
    exact Fin.elim0 (hzero ▸ r)
  have hS_mono : Monotone S := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | simp [S]
  have hVmono : Monotone V_chain := fun a b hab v hv j hj ↦ hv j (fun hmem ↦ hj (hS_mono hab hmem))
  have hV_ne : ∀ {j : Fin 11} {a b : Fin 4}, j ∈ S b → j ∉ S a → m j = 1 →
      V_chain a ≠ V_chain b := by
    intro j a b hjb hja hmj hEq
    let v : ∀ l : Fin 11, Fin (m l) → Fin (ut3IrrepDim l) → ℂ :=
      fun l _ _ ↦ if l = j then 1 else 0
    have hvb : v ∈ (V_chain b).toSubmodule := fun l hl ↦ by
      have hne : l ≠ j := fun h ↦ hl (h ▸ hjb)
      funext r q
      change (if l = j then (1 : ℂ) else 0) = 0
      exact ite_eq_right hne
    have hva : v ∈ (V_chain a).toSubmodule := hEq ▸ hvb
    have hvj : v j = 0 := hva j hja
    have hq0 : 0 < ut3IrrepDim j := by
      rw [ut3IrrepDim_def]
      split_ifs <;> omega
    have h10 := congrFun (congrFun hvj ⟨0, by omega⟩) ⟨0, hq0⟩
    simp [v] at h10
  have hVstrict : StrictMono V_chain := by
    intro a b hab
    refine lt_of_le_of_ne (hVmono hab.le) ?_
    fin_cases a <;> fin_cases b
    all_goals first
      | exact absurd hab (by decide)
      | exact hV_ne (j := 0) (by decide) (by decide) (by simp [m])
      | exact hV_ne (j := 3) (by decide) (by decide) (by simp [m])
      | exact hV_ne (j := 9) (by decide) (by decide) (by simp [m])
  let A_id : ∀ j : Fin 11, TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
      Matrix (Fin (m j)) (Fin (m j)) ℂ := fun _ g ↦ if g = 1 then 1 else 0
  let Ψ : IntertwiningMap (steerableFeatureRep ρ) (steerableFeatureRep ρ) :=
    steerableConvIntertwiner (isEquivariantFilter_ut3IrrepFilter A_id)
  have hΨ_eq : ∀ f, Ψ f = f := fun f ↦ by
    rw [show Ψ f = steerableConv f (ut3IrrepFilter A_id) from
      steerableConvIntertwiner_apply (isEquivariantFilter_ut3IrrepFilter A_id) f]
    rw [← ut3IrrepWiseConv_eq_steerableConv]
    ext x j r q
    rw [ut3IrrepWiseConv_apply, Finset.sum_eq_single x]
    · simp [A_id, Matrix.one_apply]
    · intro y _ hyx
      have hne : x⁻¹ * y ≠ 1 := fun h1 ↦ hyx (inv_mul_eq_one.mp h1).symm
      simp [A_id, hne]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have hΨ_ne : Ψ ≠ 0 := by
    intro h0
    let f₀ : TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3) →
        ∀ j : Fin 11, Fin (m j) → Fin (ut3IrrepDim j) → ℂ := fun _ _ _ _ ↦ 1
    have hf0 := congrFun (LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap h0) f₀) 1
    rw [show Ψ.toLinearMap f₀ = f₀ from hΨ_eq f₀] at hf0
    have hm0 : (0 : ℕ) < m 0 := by simp [m]
    have hd0 : (0 : ℕ) < ut3IrrepDim 0 := by rw [ut3IrrepDim_of_lt_nine (by decide)]; decide
    have h10 := congrFun (congrFun (congrFun hf0 0) ⟨0, hm0⟩) ⟨0, hd0⟩
    simp [f₀] at h10
  have hconv_id : ∀ U : Subrepresentation ρ, convImageSubrep Ψ U = U := fun U ↦ by
    apply le_antisymm
    · rw [convImageSubrep_le_iff]
      rintro _ ⟨f, hf, rfl⟩
      simpa [hΨ_eq f] using hf
    · intro v hv
      rw [← Subrepresentation.mem_toSubmodule, convImageSubrep_def]
      refine Submodule.subset_span ?_
      rw [rawEvalSet_def]
      refine ⟨fun _ ↦ v, mem_featureSubrep_iff.mpr fun _ ↦ hv, 1, ?_⟩
      exact congrFun (hΨ_eq (fun _ ↦ v)) 1
  obtain ⟨W_chain, hW0, hW3, _, hW_eq, hW_map⟩ :=
    exists_nested_subrepresentation_chain (by decide : 1 ≤ 3) V_chain hV0 hVmono Ψ
  have hW_eq_V : W_chain = V_chain := by
    funext i
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · rw [hW3]
      exact hV3.symm
    · rw [hW_eq i', hconv_id]
  have hWstrict : StrictMono W_chain := hW_eq_V ▸ hVstrict
  exact ⟨hdim, heq, hunc, ⟨m', eV, Q, hρ_eq, hρ_diag, hpart⟩,
    ⟨V_chain, W_chain, Ψ, hΨ_ne,
      ⟨ut3IrrepFilter A_id, isEquivariantFilter_ut3IrrepFilter A_id, rfl⟩,
      hVstrict, hWstrict, hV0, hV3, hW0, hW3, hW_eq, hW_map⟩⟩

end IntendedDomainWitness

end Papers.arxiv_2507_08397
