module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio Dimola, Nicola Rares Franco, Paolo
   Zunino, "Numerical Solution of Mixed-Dimensional PDEs Using a Neural Preconditioner",
   arXiv:2505.08491 (v1), https://arxiv.org/abs/2505.08491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.FlexibleGMRES
public import Mathlib.Analysis.Normed.Module.Normalize
public import Papers.arxiv_2505_08491.MixedDimensionalModel
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Neural Preconditioner Training Sets and Nonlinear Flexible GMRES

Finite-dimensional training-set construction, Krylov and random unit-sphere data augmentation, and
iteration-dependent nonlinear preconditioning inside Flexible GMRES from Sections 4.0 and 4.1 of
Dimola, Franco, and Zunino (`arXiv:2505.08491v1`):

1. **AMG kernel decomposition (`HasKernelDecomposition`)**:
   algebraic multigrid coarse/fine kernel splitting
   $\ker(M) = (\ker(M) \cap V_c) + \sum_j (\ker(M) \cap V_j)$, elementwise characterization,
   sufficient subspace-inclusion criteria, and non-degenerate positive/negative `Fin 3` witnesses.
2. **Unit-sphere normalization and training-set ensembles (`NormedSpace.normalize`,
   `unitNormalizeSet`, `augmentedTrainingSet`, `ensembleTrainingSet`)**:
   projection onto $\mathbb{S}^{n-1}$, normalized right-hand-side set $\mathcal{B}/\|\mathcal{B}\|$,
   parameter-wise augmented training sets $\{b / \|b\|\} \cup \mathcal{D}$, and multi-parameter
   union training sets $\mathcal{K}^\mu = \bigcup_j \mathcal{K}^{\mu_j}$ on $\mathbb{S}^{n-1}$.
3. **Krylov subspace and random sphere data augmentation (`IsOrthonormalKrylovBasis`,
   `krylovAugmentSet`, `randomSphereAugmentSet`, `meshMaxFrequency`)**:
   order-`(m + 1)` orthonormal Krylov bases starting at $b / \|b\|$, dimension obstruction for
   order `m`, shifted Krylov augmentation sets $\{q_{p'}, \dots, q_{p'+p}\}$ with orthogonality to
   $q_0$ when $0 < p'$, random unit-sphere vector sets and Gaussian-to-uniform-sphere law, and mesh
   Nyquist frequency scale $|\Omega| / h$.
4. **Nonlinear preconditioning inside Flexible GMRES (`nonlinearPrecondBasis`,
   `nonlinearStepMatrix`, `isLeast_norm_linearResidual_nonlinearPrecond`)**:
   unit-sphere membership of orthonormal Arnoldi columns, rank-one step operators
   $B_j = P(v_j, d_h) v_j^\top$ realizing nonlinear preconditioners within `Matrix.varPrecondBasis`,
   unit-sphere congruence invariance, and global minimal-residual optimality of `fgmresUpdate`.

## Main declarations

- `HasKernelDecomposition`, `inf_add_iSup_inf_le_ker`,
  `hasKernelDecomposition_iff_forall_mem_ker`, `exists_hasKernelDecomposition_and_not_fin_three`.
- `normalize_mem_sphere`, `unitNormalizeSet`, `unitNormalizeSet_subset_sphere`,
  `augmentedTrainingSet`, `augmentedTrainingSet_subset_sphere`, `ensembleTrainingSet`,
  `ensembleTrainingSet_subset_sphere`, `ensembleTrainingSet_empty_eq_unitNormalizeSet_range`.
- `krylovSubspace_eq_span_image_pow`, `krylovSubspace_eq_span_range_fin`,
  `IsOrthonormalKrylovBasis`, `not_exists_orthonormal_mem_krylovSubspace`,
  `IsOrthonormalKrylovBasis.span_range_eq_krylovSubspace`, `krylovAugmentSet`,
  `IsOrthonormalKrylovBasis.krylovAugmentSet_subset_sphere`,
  `IsOrthonormalKrylovBasis.krylovAugmentSet_subset_krylovSubspace`,
  `IsOrthonormalKrylovBasis.linearIndependent_shifted`,
  `IsOrthonormalKrylovBasis.normalize_notMem_krylovAugmentSet`,
  `exists_isOrthonormalKrylovBasis_fin_three`.
- `randomSphereAugmentSet`, `randomSphereAugmentSet_subset_sphere`,
  `multivariateGaussian_map_normalize_eq_uniformSphereMeasure`, `meshMaxFrequency`,
  `meshMaxFrequency_lt_meshMaxFrequency`.
- `toLp_col_mem_sphere_of_isUnitaryCols`, `nonlinearPrecondBasis`,
  `nonlinearPrecondBasis_congr_sphere`, `nonlinearStepMatrix`,
  `varPrecondBasis_nonlinearStepMatrix`, `isLeast_norm_linearResidual_nonlinearPrecond`.

## Source correspondence

- `preprint.tex` (`arXiv:2505.08491v1`):
  - Section 4.0: `toLp_col_mem_sphere_of_isUnitaryCols`,
    `nonlinearPrecondBasis`, `nonlinearPrecondBasis_congr_sphere`, `nonlinearStepMatrix`,
    `nonlinearStepMatrix_mulVec_col`, `varPrecondBasis_nonlinearStepMatrix`,
    `isLeast_norm_linearResidual_nonlinearPrecond`.
  - Section 4.1 (Fig. 2):
    `HasKernelDecomposition`, `inf_add_iSup_inf_le_ker`,
    `hasKernelDecomposition_iff_forall_mem_ker`, `exists_hasKernelDecomposition_and_not_fin_three`,
    `normalize_mem_sphere`, `unitNormalizeSet`,
    `unitNormalizeSet_subset_sphere`, `augmentedTrainingSet`,
    `augmentedTrainingSet_subset_sphere`, `ensembleTrainingSet`,
    `ensembleTrainingSet_subset_sphere`, `ensembleTrainingSet_empty_eq_unitNormalizeSet_range`.
  - Section 4.1.1: `krylovSubspace_eq_span_image_pow`,
    `krylovSubspace_eq_span_range_fin`, `IsOrthonormalKrylovBasis`,
    `not_exists_orthonormal_mem_krylovSubspace`,
    `IsOrthonormalKrylovBasis.span_range_eq_krylovSubspace`, `krylovAugmentSet`,
    `IsOrthonormalKrylovBasis.krylovAugmentSet_subset_sphere`,
    `IsOrthonormalKrylovBasis.krylovAugmentSet_subset_krylovSubspace`,
    `IsOrthonormalKrylovBasis.linearIndependent_shifted`,
    `IsOrthonormalKrylovBasis.normalize_notMem_krylovAugmentSet`,
    `exists_isOrthonormalKrylovBasis_fin_three`.
  - Section 4.1.2: `randomSphereAugmentSet`,
    `randomSphereAugmentSet_subset_sphere`,
    `augmentedTrainingSet_randomSphereAugmentSet_subset_sphere`,
    `multivariateGaussian_map_normalize_eq_uniformSphereMeasure`, `meshMaxFrequency`,
    `meshMaxFrequency_pos`, `meshMaxFrequency_lt_meshMaxFrequency`.
-/

public section

namespace Papers.arxiv_2505_08491

open scoped Matrix InnerProductSpace

/-! ### 1. AMG Kernel Decomposition Condition (Section 4.1) -/

section KernelDecomposition
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {J : Type*}

/-- Algebraic multigrid kernel decomposition property for `M : V →ₗ[R] V` with respect to coarse
subspace `Vc` and fine subspaces `Vf`:
$\ker(M) = (\ker(M) \cap V_c) + \sum_j (\ker(M) \cap V_j)$. -/
def HasKernelDecomposition (M : V →ₗ[R] V) (Vc : Submodule R V) (Vf : J → Submodule R V) : Prop :=
  LinearMap.ker M = (LinearMap.ker M ⊓ Vc) + ⨆ j, (LinearMap.ker M ⊓ Vf j)

/-- Definitional expansion of `HasKernelDecomposition`. -/
theorem hasKernelDecomposition_def (M : V →ₗ[R] V) (Vc : Submodule R V)
    (Vf : J → Submodule R V) :
    HasKernelDecomposition M Vc Vf ↔
      LinearMap.ker M = (LinearMap.ker M ⊓ Vc) + ⨆ j, (LinearMap.ker M ⊓ Vf j) := by rfl

/-- Simp characterization of `HasKernelDecomposition`. -/
@[simp, grind =] theorem hasKernelDecomposition_iff {M : V →ₗ[R] V} {Vc : Submodule R V}
    {Vf : J → Submodule R V} :
    HasKernelDecomposition M Vc Vf ↔
      LinearMap.ker M = (LinearMap.ker M ⊓ Vc) + ⨆ j, (LinearMap.ker M ⊓ Vf j) := by rfl

/-- The sum of the coarse and fine kernel intersections is always contained in `LinearMap.ker M`. -/
theorem inf_add_iSup_inf_le_ker (M : V →ₗ[R] V) (Vc : Submodule R V) (Vf : J → Submodule R V) :
    (LinearMap.ker M ⊓ Vc) + (⨆ j, (LinearMap.ker M ⊓ Vf j)) ≤ LinearMap.ker M := by
  rw [Submodule.add_eq_sup]; exact sup_le inf_le_left (iSup_le fun _ ↦ inf_le_left)

/-- Elementwise characterization of `HasKernelDecomposition`: every `x ∈ LinearMap.ker M` splits
as `xc + xf` with `xc ∈ ker M ⊓ Vc` and `xf ∈ ⨆ j, (ker M ⊓ Vf j)`. -/
theorem hasKernelDecomposition_iff_forall_mem_ker (M : V →ₗ[R] V) (Vc : Submodule R V)
    (Vf : J → Submodule R V) :
    HasKernelDecomposition M Vc Vf ↔
      ∀ x ∈ LinearMap.ker M, ∃ xc ∈ LinearMap.ker M ⊓ Vc,
        ∃ xf ∈ ⨆ j, (LinearMap.ker M ⊓ Vf j), x = xc + xf := by
  rw [hasKernelDecomposition_def]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ le_antisymm (fun x hx ↦ ?_) (inf_add_iSup_inf_le_ker M Vc Vf)⟩
  · rw [h, Submodule.add_eq_sup, Submodule.mem_sup] at hx
    rcases hx with ⟨xc, hxc, xf, hxf, rfl⟩; exact ⟨xc, hxc, xf, hxf, rfl⟩
  · rcases h x hx with ⟨xc, hxc, xf, hxf, rfl⟩
    rw [Submodule.add_eq_sup]; exact Submodule.add_mem_sup hxc hxf

/-- Any injective endomorphism (`LinearMap.ker M = ⊥`) satisfies `HasKernelDecomposition` for
every coarse/fine subspace family. -/
theorem hasKernelDecomposition_of_ker_eq_bot {M : V →ₗ[R] V} (hM : LinearMap.ker M = ⊥)
    (Vc : Submodule R V) (Vf : J → Submodule R V) : HasKernelDecomposition M Vc Vf :=
  le_antisymm (by simp [hM]) (inf_add_iSup_inf_le_ker M Vc Vf)

end KernelDecomposition

/-- Non-degenerate positive and negative witnesses on `Fin 3 → ℝ`: for a rank-one endomorphism `M`
with two-dimensional kernel `{x | x 2 = 0}`, splitting into coarse constant mode `![1, 1, 0]` and
oscillatory fine mode `![1, -1, 0]` satisfies `HasKernelDecomposition`, whereas tilted subspaces
missing `ker M` fail `HasKernelDecomposition`. -/
theorem exists_hasKernelDecomposition_and_not_fin_three :
    ∃ (M : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)),
      LinearMap.ker M ≠ ⊥ ∧ LinearMap.ker M ≠ ⊤ ∧
      (∃ (Vc : Submodule ℝ (Fin 3 → ℝ)) (Vf : Fin 1 → Submodule ℝ (Fin 3 → ℝ)),
        HasKernelDecomposition M Vc Vf) ∧
      (∃ (Vc : Submodule ℝ (Fin 3 → ℝ)) (Vf : Fin 1 → Submodule ℝ (Fin 3 → ℝ)),
        ¬ HasKernelDecomposition M Vc Vf) := by
  let M : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x i ↦ if i = 2 then x 2 else 0
      map_add' := fun x y ↦ by ext i; by_cases h : i = 2 <;> simp [h]
      map_smul' := fun c x ↦ by ext i; by_cases h : i = 2 <;> simp [h] }
  have hker : ∀ x : Fin 3 → ℝ, x ∈ LinearMap.ker M ↔ x 2 = 0 := fun x ↦ by
    rw [LinearMap.mem_ker, funext_iff]
    exact ⟨fun h ↦ by simpa [M] using h 2, fun h2 i ↦ by by_cases hi : i = 2 <;> simp [M, hi, h2]⟩
  have hne_bot : LinearMap.ker M ≠ ⊥ := fun hbot ↦ by
    have hmem : (![1, 0, 0] : Fin 3 → ℝ) ∈ LinearMap.ker M := (hker _).mpr rfl
    rw [hbot, Submodule.mem_bot] at hmem; exact one_ne_zero (congr_fun hmem 0)
  have hne_top : LinearMap.ker M ≠ ⊤ := fun htop ↦ by
    have hmem : (![0, 0, 1] : Fin 3 → ℝ) ∈ LinearMap.ker M := htop ▸ Submodule.mem_top
    exact one_ne_zero ((hker _).mp hmem)
  refine ⟨M, hne_bot, hne_top, ?_, ?_⟩
  · let vc : Fin 3 → ℝ := ![1, 1, 0]
    let vf : Fin 3 → ℝ := ![1, -1, 0]
    refine ⟨ℝ ∙ vc, fun _ ↦ ℝ ∙ vf, (hasKernelDecomposition_iff_forall_mem_ker _ _ _).mpr ?_⟩
    intro x hx; have hx2 : x 2 = 0 := (hker x).mp hx
    let a : ℝ := (x 0 + x 1) / 2; let b : ℝ := (x 0 - x 1) / 2
    refine ⟨a • vc, ⟨(hker _).mpr (by simp [vc]), Submodule.mem_span_singleton.mpr ⟨a, rfl⟩⟩,
      b • vf, Submodule.mem_iSup_of_mem 0
        ⟨(hker _).mpr (by simp [vf]), Submodule.mem_span_singleton.mpr ⟨b, rfl⟩⟩, ?_⟩
    ext i; fin_cases i <;> simp [vc, vf, a, b, hx2] <;> ring
  · let vc' : Fin 3 → ℝ := ![1, 0, 1]; let vf' : Fin 3 → ℝ := ![0, 1, 1]
    refine ⟨ℝ ∙ vc', fun _ ↦ ℝ ∙ vf', fun hdec ↦ ?_⟩
    rcases (hasKernelDecomposition_iff_forall_mem_ker _ _ _).mp hdec ![1, 0, 0]
      ((hker _).mpr rfl) with ⟨xc, ⟨hxc_ker, hxc_sp⟩, xf, hxf, heq⟩
    rcases Submodule.mem_span_singleton.mp hxc_sp with ⟨a, rfl⟩
    have ha0 : a = 0 := by simpa [vc'] using (hker (a • vc')).mp hxc_ker
    have hsup_bot : (⨆ _ : Fin 1, LinearMap.ker M ⊓ (ℝ ∙ vf')) = ⊥ := by
      rw [iSup_eq_bot]; intro _; rw [eq_bot_iff]; intro y ⟨hy_ker, hy_sp⟩
      rcases Submodule.mem_span_singleton.mp hy_sp with ⟨b, rfl⟩
      have hb0 : b = 0 := by simpa [vf'] using (hker (b • vf')).mp hy_ker
      simp [hb0]
    rw [hsup_bot, Submodule.mem_bot] at hxf
    have h0 := congr_fun heq 0; simp [ha0, hxf] at h0

/-! ### 2. Unit-Sphere Normalization and Augmented Training Sets
(Section 4.1, Fig. 2) -/

section UnitSphereTraining

/-- Every nonzero vector normalizes via `NormedSpace.normalize` into `Metric.sphere 0 1`. -/
theorem normalize_mem_sphere {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    NormedSpace.normalize v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  exact NormedSpace.norm_normalize_eq_one_iff.mpr hv

/-- Vectors already on `Metric.sphere 0 1` are fixed by `NormedSpace.normalize`. -/
private theorem normalize_of_mem_sphere {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : NormedSpace.normalize v = v :=
  NormedSpace.normalize_eq_self_of_norm_eq_one
    (by simpa [Metric.mem_sphere, dist_zero_right] using hv)

/-- Set of unit-normalized forcing vectors
$\mathcal{B} / \|\mathcal{B}\| = \{b / \|b\| : b \in B\}$. -/
noncomputable def unitNormalizeSet {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  NormedSpace.normalize '' B
theorem unitNormalizeSet_def {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) :
    unitNormalizeSet B = NormedSpace.normalize '' B := by rfl
@[simp, grind =] theorem mem_unitNormalizeSet_iff {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitNormalizeSet B ↔ ∃ b ∈ B, NormedSpace.normalize b = x := by
  simp [unitNormalizeSet_def]
@[simp, grind =] theorem unitNormalizeSet_empty {n : ℕ} :
    unitNormalizeSet (∅ : Set (EuclideanSpace ℝ (Fin n))) = ∅ := by
  simp [unitNormalizeSet_def]
@[simp, grind =] theorem unitNormalizeSet_singleton {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) :
    unitNormalizeSet {b} = {NormedSpace.normalize b} := by
  simp [unitNormalizeSet_def]

/-- Whenever `0 ∉ B`, the normalized right-hand-side set `unitNormalizeSet B` lies on the unit
sphere `Metric.sphere 0 1`. -/
theorem unitNormalizeSet_subset_sphere {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : (0 : EuclideanSpace ℝ (Fin n)) ∉ B) :
    unitNormalizeSet B ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rintro _ ⟨b, hb, rfl⟩
  exact normalize_mem_sphere fun h0 ↦ hB (h0 ▸ hb)

/-- Parameter-wise augmented training set `{NormedSpace.normalize b} ∪ D`. -/
noncomputable def augmentedTrainingSet {n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {NormedSpace.normalize b} ∪ D
theorem augmentedTrainingSet_def {n : ℕ} (b : EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) :
    augmentedTrainingSet b D = {NormedSpace.normalize b} ∪ D := by rfl
@[simp, grind =] theorem mem_augmentedTrainingSet_iff {n : ℕ} {b x : EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} :
    x ∈ augmentedTrainingSet b D ↔ x = NormedSpace.normalize b ∨ x ∈ D := by
  simp [augmentedTrainingSet_def]
@[simp, grind =] theorem augmentedTrainingSet_empty {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) :
    augmentedTrainingSet b ∅ = {NormedSpace.normalize b} := by simp [augmentedTrainingSet_def]

/-- When `b ≠ 0` and `D ⊆ Metric.sphere 0 1`, `augmentedTrainingSet b D ⊆ Metric.sphere 0 1`. -/
theorem augmentedTrainingSet_subset_sphere {n : ℕ} {b : EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hb : b ≠ 0)
    (hD : D ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    augmentedTrainingSet b D ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [augmentedTrainingSet_def, Set.union_subset_iff, Set.singleton_subset_iff]
  exact ⟨normalize_mem_sphere hb, hD⟩

/-- Multi-parameter union training set $\bigcup_{j} \mathcal{K}^{\mu_j}$ across `m` instances. -/
noncomputable def ensembleTrainingSet {m n : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin n))
    (D : Fin m → Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ j : Fin m, augmentedTrainingSet (b j) (D j)

/-- Definitional expansion of `ensembleTrainingSet`. -/
theorem ensembleTrainingSet_def {m n : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin n))
    (D : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    ensembleTrainingSet b D = ⋃ j : Fin m, augmentedTrainingSet (b j) (D j) := by rfl

/-- Membership characterization for `ensembleTrainingSet`. -/
@[simp, grind =] theorem mem_ensembleTrainingSet_iff {m n : ℕ}
    {b : Fin m → EuclideanSpace ℝ (Fin n)} {D : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ensembleTrainingSet b D ↔ ∃ j : Fin m, x = NormedSpace.normalize (b j) ∨ x ∈ D j := by
  simp [ensembleTrainingSet_def]

/-- Unit-sphere inclusion for `ensembleTrainingSet`. -/
theorem ensembleTrainingSet_subset_sphere {m n : ℕ} {b : Fin m → EuclideanSpace ℝ (Fin n)}
    {D : Fin m → Set (EuclideanSpace ℝ (Fin n))} (hb : ∀ j, b j ≠ 0)
    (hD : ∀ j, D j ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ensembleTrainingSet b D ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  Set.iUnion_subset fun j ↦ augmentedTrainingSet_subset_sphere (hb j) (hD j)

/-- Without data augmentation (`D = fun _ ↦ ∅`), the ensemble training set coincides with
`unitNormalizeSet (Set.range b)`. -/
theorem ensembleTrainingSet_empty_eq_unitNormalizeSet_range {m n : ℕ}
    (b : Fin m → EuclideanSpace ℝ (Fin n)) :
    ensembleTrainingSet b (fun _ ↦ ∅) = unitNormalizeSet (Set.range b) := by
  ext x; simp [eq_comm]

/-- Normalized acceptable 3D right-hand sides `WithLp.toLp 2 '' acceptableRhsSet ...` lie on
`Metric.sphere 0 1` whenever `0 ∉ acceptableRhsSet S K11 M11 M01 f1 ε`. -/
theorem unitNormalizeSet_acceptableRhsSet_subset_sphere {n₀ n₁ : ℕ} {P : Type*} (S : Set P)
    (K11 M11 : P → Matrix (Fin n₁) (Fin n₁) ℝ) (M01 : P → Matrix (Fin n₀) (Fin n₁) ℝ)
    (f1 : P → Fin n₁ → ℝ) (ε : ℝ)
    (h0 : (0 : Fin n₀ → ℝ) ∉ acceptableRhsSet S K11 M11 M01 f1 ε) :
    unitNormalizeSet (WithLp.toLp 2 '' acceptableRhsSet S K11 M11 M01 f1 ε) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n₀)) 1 :=
  unitNormalizeSet_subset_sphere fun ⟨_, hb, hb0⟩ ↦ h0 ((WithLp.toLp_injective 2 hb0) ▸ hb)

end UnitSphereTraining

/-! ### 3. Krylov Subspace and Random Sphere Augmentation
(Sections 4.1.1–4.1.2) -/

section KrylovAndRandomAugmentation

/-- Bridge identifying `Module.End.krylovSubspace O x q` with
$\mathrm{span}\{O^k x \mid k < q\}$. -/
theorem krylovSubspace_eq_span_image_pow {R X : Type*} [Semiring R] [AddCommMonoid X]
    [Module R X] (O : Module.End R X) (x : X) (q : ℕ) :
    Module.End.krylovSubspace O x q =
      Submodule.span R ((fun k : ℕ ↦ (O ^ k) x) '' Set.Iio q) :=
  Module.End.krylovSubspace_def O x q

/-- Finite-tuple span form of `Module.End.krylovSubspace O x q` indexed by `Fin q`. -/
theorem krylovSubspace_eq_span_range_fin {R X : Type*} [Semiring R] [AddCommMonoid X]
    [Module R X] (O : Module.End R X) (x : X) (q : ℕ) :
    Module.End.krylovSubspace O x q =
      Submodule.span R (Set.range fun k : Fin q ↦ (O ^ (k : ℕ)) x) := by
  rw [Module.End.krylovSubspace_def]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
  exact ⟨fun ⟨k, hk, hy⟩ ↦ ⟨⟨k, hk⟩, hy⟩, fun ⟨k, hy⟩ ↦ ⟨k.1, k.2, hy⟩⟩

/-- An orthonormal Krylov basis of length `m + 1` associated with `C` and forcing vector `b`:
`q` is orthonormal, starts at `q 0 = NormedSpace.normalize b`, and lies in
`Module.End.krylovSubspace C.toEuclideanLin b (m + 1)`. -/
def IsOrthonormalKrylovBasis {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (q : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) : Prop :=
  Orthonormal ℝ q ∧ q 0 = NormedSpace.normalize b ∧
    ∀ i : Fin (m + 1), q i ∈ Module.End.krylovSubspace C.toEuclideanLin b (m + 1)

/-- Definitional expansion of `IsOrthonormalKrylovBasis`. -/
theorem isOrthonormalKrylovBasis_def {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (q : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) :
    IsOrthonormalKrylovBasis C b q ↔
      Orthonormal ℝ q ∧ q 0 = NormedSpace.normalize b ∧
        ∀ i : Fin (m + 1), q i ∈ Module.End.krylovSubspace C.toEuclideanLin b (m + 1) := by rfl

/-- Characterization of `IsOrthonormalKrylovBasis`. -/
@[grind =] theorem isOrthonormalKrylovBasis_iff {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {q : Fin (m + 1) → EuclideanSpace ℝ (Fin n)} :
    IsOrthonormalKrylovBasis C b q ↔
      Orthonormal ℝ q ∧ q 0 = NormedSpace.normalize b ∧
        ∀ i : Fin (m + 1), q i ∈ Module.End.krylovSubspace C.toEuclideanLin b (m + 1) := by rfl

private lemma finrank_krylovSubspace_le {n k : ℕ}
    (O : Module.End ℝ (EuclideanSpace ℝ (Fin n))) (b : EuclideanSpace ℝ (Fin n)) :
    Module.finrank ℝ (Module.End.krylovSubspace O b k) ≤ k := by
  classical
  rw [krylovSubspace_eq_span_range_fin]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_range]
  exact Finset.card_image_le.trans_eq (Finset.card_fin k)

/-- Dimension bound: no orthonormal family of `m + 1` vectors can lie inside the order-`m` Krylov
subspace $\mathcal{K}_m(O, b)$, since $\dim \mathcal{K}_m(O, b) \le m < m + 1$. -/
theorem not_exists_orthonormal_mem_krylovSubspace {n m : ℕ}
    (O : Module.End ℝ (EuclideanSpace ℝ (Fin n))) (b : EuclideanSpace ℝ (Fin n)) :
    ¬ ∃ q : Fin (m + 1) → EuclideanSpace ℝ (Fin n),
      Orthonormal ℝ q ∧ ∀ i : Fin (m + 1), q i ∈ Module.End.krylovSubspace O b m := by
  rintro ⟨q, horth, hmem⟩
  have hle_sub : Submodule.span ℝ (Set.range q) ≤ Module.End.krylovSubspace O b m :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ (Set.range q)) = m + 1 := by
    rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]
  have hle_rank := (Submodule.finrank_mono hle_sub).trans (finrank_krylovSubspace_le O b)
  omega

/-- Shifted Krylov data-augmentation set $\{q_{p'}, \dots, q_{p' + p}\}$ extracted from `q`. -/
def krylovAugmentSet {n : ℕ} (pPrime p : ℕ)
    (q : Fin (pPrime + p + 1) → EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun i : Fin (p + 1) ↦ q ⟨pPrime + i.1, by omega⟩) '' Set.univ

/-- Definitional expansion of `krylovAugmentSet`. -/
theorem krylovAugmentSet_def {n : ℕ} (pPrime p : ℕ)
    (q : Fin (pPrime + p + 1) → EuclideanSpace ℝ (Fin n)) :
    krylovAugmentSet pPrime p q =
      (fun i : Fin (p + 1) ↦ q ⟨pPrime + i.1, by omega⟩) '' Set.univ := by rfl

/-- Membership characterization for `krylovAugmentSet`. -/
@[simp, grind =] theorem mem_krylovAugmentSet_iff {n : ℕ} {pPrime p : ℕ}
    {q : Fin (pPrime + p + 1) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ krylovAugmentSet pPrime p q ↔ ∃ i : Fin (p + 1), q ⟨pPrime + i.1, by omega⟩ = x := by
  simp [krylovAugmentSet_def]

namespace IsOrthonormalKrylovBasis

/-- Existence of an orthonormal Krylov basis starting at `NormedSpace.normalize b` forces
`b ≠ 0`. -/
theorem ne_zero {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {q : Fin (m + 1) → EuclideanSpace ℝ (Fin n)}
    (hq : IsOrthonormalKrylovBasis C b q) : b ≠ 0 := by
  intro hb0; have h1 : ‖q 0‖ = 1 := hq.1.1 0
  rw [hq.2.1, hb0, NormedSpace.normalize_zero_eq_zero, norm_zero] at h1; exact zero_ne_one h1

/-- Any `IsOrthonormalKrylovBasis` of length `m + 1` automatically spans the entire order-`(m + 1)`
Krylov subspace $\mathcal{K}_{m+1}(C, b)$. -/
theorem span_range_eq_krylovSubspace {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {q : Fin (m + 1) → EuclideanSpace ℝ (Fin n)} (hq : IsOrthonormalKrylovBasis C b q) :
    Submodule.span ℝ (Set.range q) = Module.End.krylovSubspace C.toEuclideanLin b (m + 1) := by
  have hle : Submodule.span ℝ (Set.range q) ≤
      Module.End.krylovSubspace C.toEuclideanLin b (m + 1) :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hq.2.2 i)
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ (Set.range q)) = m + 1 := by
    rw [finrank_span_eq_card hq.1.linearIndependent, Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_le hle
    ((finrank_krylovSubspace_le C.toEuclideanLin b).trans_eq hfin_span.symm)

/-- Every vector in `krylovAugmentSet pPrime p q` belongs to `Metric.sphere 0 1` under
`IsOrthonormalKrylovBasis C b q`. -/
theorem krylovAugmentSet_subset_sphere {n pPrime p : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {q : Fin (pPrime + p + 1) → EuclideanSpace ℝ (Fin n)}
    (hq : IsOrthonormalKrylovBasis C b q) :
    krylovAugmentSet pPrime p q ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rintro _ ⟨i, -, rfl⟩; rw [Metric.mem_sphere, dist_zero_right]
  exact hq.1.1 ⟨pPrime + i.1, by omega⟩

/-- Every vector in `krylovAugmentSet pPrime p q` belongs to
`Module.End.krylovSubspace C.toEuclideanLin b (pPrime + p + 1)`. -/
theorem krylovAugmentSet_subset_krylovSubspace {n pPrime p : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {q : Fin (pPrime + p + 1) → EuclideanSpace ℝ (Fin n)}
    (hq : IsOrthonormalKrylovBasis C b q) :
    krylovAugmentSet pPrime p q ⊆
      (Module.End.krylovSubspace C.toEuclideanLin b (pPrime + p + 1) :
        Set (EuclideanSpace ℝ (Fin n))) := by
  rintro _ ⟨i, -, rfl⟩; exact hq.2.2 ⟨pPrime + i.1, by omega⟩

/-- Orthonormality of the shifted Krylov augmentation vectors `i ↦ q ⟨pPrime + i, _⟩`. -/
theorem orthonormal_shifted {n pPrime p : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {q : Fin (pPrime + p + 1) → EuclideanSpace ℝ (Fin n)}
    (hq : IsOrthonormalKrylovBasis C b q) :
    Orthonormal ℝ (fun i : Fin (p + 1) ↦ q ⟨pPrime + i.1, by omega⟩) :=
  hq.1.comp (fun i : Fin (p + 1) ↦ ⟨pPrime + i.1, by omega⟩) fun _ _ hij ↦
    Fin.ext (by simpa [Fin.ext_iff] using hij)

/-- Linear independence over `ℝ` of the shifted Krylov augmentation vectors. -/
theorem linearIndependent_shifted {n pPrime p : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {q : Fin (pPrime + p + 1) → EuclideanSpace ℝ (Fin n)}
    (hq : IsOrthonormalKrylovBasis C b q) :
    LinearIndependent ℝ (fun i : Fin (p + 1) ↦ q ⟨pPrime + i.1, by omega⟩) :=
  hq.orthonormal_shifted.linearIndependent

/-- For any positive shift `0 < pPrime`, every vector in `krylovAugmentSet pPrime p q` is
orthogonal to `NormedSpace.normalize b = q 0`, so
`NormedSpace.normalize b ∉ krylovAugmentSet pPrime p q`. -/
theorem normalize_notMem_krylovAugmentSet {n pPrime p : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {q : Fin (pPrime + p + 1) → EuclideanSpace ℝ (Fin n)}
    (hq : IsOrthonormalKrylovBasis C b q) (hp : 0 < pPrime) :
    NormedSpace.normalize b ∉ krylovAugmentSet pPrime p q := by
  rintro ⟨i, -, heq⟩
  dsimp only at heq
  have hne : (0 : Fin (pPrime + p + 1)) ≠ ⟨pPrime + i.1, by omega⟩ := fun h ↦ by
    have hval := congr_arg Fin.val h
    simp only [Fin.val_zero] at hval
    omega
  have horth : ⟪q 0, q ⟨pPrime + i.1, by omega⟩⟫_ℝ = 0 := hq.1.2 hne
  rw [hq.2.1, heq, real_inner_self_eq_norm_sq,
    NormedSpace.norm_normalize_eq_one_iff.mpr hq.ne_zero, one_pow] at horth
  exact one_ne_zero horth

/-- Unit-sphere inclusion for a Krylov-augmented training set. -/
theorem augmentedTrainingSet_subset_sphere {n pPrime p : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {q : Fin (pPrime + p + 1) → EuclideanSpace ℝ (Fin n)}
    (hq : IsOrthonormalKrylovBasis C b q) :
    augmentedTrainingSet b (krylovAugmentSet pPrime p q) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  Papers.arxiv_2505_08491.augmentedTrainingSet_subset_sphere
    hq.ne_zero hq.krylovAugmentSet_subset_sphere

end IsOrthonormalKrylovBasis

/-- Non-degenerate concrete witness on `EuclideanSpace ℝ (Fin 3)` for `IsOrthonormalKrylovBasis`
of order `2` (`m = 1`) with non-diagonal SPD matrix `C`. -/
theorem exists_isOrthonormalKrylovBasis_fin_three :
    ∃ (C : Matrix (Fin 3) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3))
      (q : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      C.PosDef ∧ IsOrthonormalKrylovBasis C b q := by
  let C : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else if i = j then 2 else 0
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let q : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![e0, e1]
  have hCsymm : C.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hCpd : C.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hCsymm, fun x hx ↦ by
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2.1, h0.2.2])
    have hquad : star x ⬝ᵥ (C *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 := by
      simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hquad]
    rcases hne with h0 | h1 | h2
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1), sq_nonneg (x 2)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 2)]
    · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  have hq_orth : Orthonormal ℝ q := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [q, e0, e1, EuclideanSpace.inner_single_right]
  have hCe0 : C.toEuclideanLin e0 = (2 : ℝ) • e0 + e1 := by
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;>
      simp [C, e0, e1, Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single, Function.swap]
  have he0_mem : e0 ∈ Module.End.krylovSubspace C.toEuclideanLin e0 2 :=
    Module.End.mem_krylovSubspace_self (by omega)
  have hCe0_mem : C.toEuclideanLin e0 ∈ Module.End.krylovSubspace C.toEuclideanLin e0 2 := by
    simpa using Module.End.pow_apply_mem_krylovSubspace C.toEuclideanLin e0 (j := 1) (by omega)
  have he0_norm : NormedSpace.normalize e0 = e0 :=
    NormedSpace.normalize_eq_self_of_norm_eq_one (by simp [e0])
  refine ⟨C, e0, q, hCpd, hq_orth, by simp [q, he0_norm], fun i ↦ ?_⟩
  fin_cases i
  · exact he0_mem
  · have he1 : e1 = C.toEuclideanLin e0 - (2 : ℝ) • e0 := by rw [hCe0, add_sub_cancel_left]
    simpa [q, he1] using Submodule.sub_mem _ hCe0_mem (Submodule.smul_mem _ 2 he0_mem)

/-- Random unit-sphere vector augmentation set `{NormedSpace.normalize (v i) | i : Fin k}`. -/
noncomputable def randomSphereAugmentSet {n k : ℕ}
    (v : Fin k → EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun i : Fin k ↦ NormedSpace.normalize (v i)) '' Set.univ
theorem randomSphereAugmentSet_def {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    randomSphereAugmentSet v = (fun i : Fin k ↦ NormedSpace.normalize (v i)) '' Set.univ := by rfl
@[simp, grind =] theorem mem_randomSphereAugmentSet_iff {n k : ℕ}
    {v : Fin k → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ randomSphereAugmentSet v ↔ ∃ i : Fin k, NormedSpace.normalize (v i) = x := by
  simp [randomSphereAugmentSet_def]
@[simp, grind =] theorem randomSphereAugmentSet_zero {n : ℕ}
    (v : Fin 0 → EuclideanSpace ℝ (Fin n)) :
    randomSphereAugmentSet v = ∅ := by simp [randomSphereAugmentSet_def]

/-- Whenever every sampled vector `v i` is nonzero, `randomSphereAugmentSet v` lies on the unit
sphere `Metric.sphere 0 1`. -/
theorem randomSphereAugmentSet_subset_sphere {n k : ℕ}
    {v : Fin k → EuclideanSpace ℝ (Fin n)} (hv : ∀ i : Fin k, v i ≠ 0) :
    randomSphereAugmentSet v ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rintro _ ⟨i, -, rfl⟩; exact normalize_mem_sphere (hv i)

/-- Unit-sphere inclusion for `augmentedTrainingSet b (randomSphereAugmentSet v)`. -/
theorem augmentedTrainingSet_randomSphereAugmentSet_subset_sphere {n k : ℕ}
    {b : EuclideanSpace ℝ (Fin n)} {v : Fin k → EuclideanSpace ℝ (Fin n)}
    (hb : b ≠ 0) (hv : ∀ i : Fin k, v i ≠ 0) :
    augmentedTrainingSet b (randomSphereAugmentSet v) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  augmentedTrainingSet_subset_sphere hb (randomSphereAugmentSet_subset_sphere hv)

/-- **Gaussian-to-uniform-sphere law**: for `0 < n`, normalizing a standard normal vector
$\mathbf{v} \sim \mathcal{N}(0, I_n)$ via `NormedSpace.normalize` induces the canonical uniform
probability distribution `TauCeti.Probability.uniformSphereMeasure` pushed forward to
`EuclideanSpace ℝ (Fin n)`. -/
theorem multivariateGaussian_map_normalize_eq_uniformSphereMeasure (n : ℕ) [NeZero n] :
    (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).map
        NormedSpace.normalize =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map Subtype.val := by
  let E := EuclideanSpace ℝ (Fin n)
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  let e₀ : Metric.sphere (0 : E) 1 := ⟨EuclideanSpace.single i₀ 1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [EuclideanSpace.single]⟩
  rw [ProbabilityTheory.multivariateGaussian_zero_one]
  have hzero : (ProbabilityTheory.stdGaussian E) ({0} : Set E) = 0 := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _ (MeasureTheory.measure_singleton 0)
  have hae : (Subtype.val ∘ TauCeti.sphereDirection e₀) =ᵐ[ProbabilityTheory.stdGaussian E]
      NormedSpace.normalize := by
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (by simpa using hzero)] with v hv
    exact TauCeti.coe_sphereDirection_of_ne_zero (e := e₀) hv
  rw [← MeasureTheory.Measure.map_congr hae,
    ← MeasureTheory.Measure.map_map measurable_subtype_coe (TauCeti.measurable_sphereDirection e₀),
    TauCeti.Probability.stdGaussian_map_sphereDirection e₀]

/-- Highest spatial frequency scale $|\Omega| / h$ resolvable on a finite-element mesh of domain
measure `volOmega` and characteristic mesh size `h`. -/
noncomputable def meshMaxFrequency (volOmega h : ℝ) : ℝ := volOmega / h
theorem meshMaxFrequency_def (volOmega h : ℝ) :
    meshMaxFrequency volOmega h = volOmega / h := by rfl

/-- Strict positivity of `meshMaxFrequency volOmega h` for `0 < volOmega` and `0 < h`. -/
theorem meshMaxFrequency_pos {volOmega h : ℝ} (hvol : 0 < volOmega) (hh : 0 < h) :
    0 < meshMaxFrequency volOmega h :=
  div_pos hvol hh

/-- Strict monotonicity of the mesh Nyquist scale as the characteristic element size refines: for
`0 < volOmega` and `0 < h₁ < h₂`, `meshMaxFrequency volOmega h₂ < meshMaxFrequency volOmega h₁`. -/
theorem meshMaxFrequency_lt_meshMaxFrequency {volOmega h₁ h₂ : ℝ}
    (hvol : 0 < volOmega) (hh₁ : 0 < h₁) (hh : h₁ < h₂) :
    meshMaxFrequency volOmega h₂ < meshMaxFrequency volOmega h₁ :=
  div_lt_div_of_pos_left hvol hh₁ hh

end KrylovAndRandomAugmentation

/-! ### 4. Nonlinear Preconditioning Inside Flexible GMRES (Section 4) -/

section NonlinearFGMRES
open Matrix

/-- Every Euclidean column `WithLp.toLp 2 (fun r ↦ V r j)` of an orthonormal-column matrix `V`
belongs to `Metric.sphere 0 1`. -/
theorem toLp_col_mem_sphere_of_isUnitaryCols {n c : ℕ} {V : Matrix (Fin n) (Fin c) ℝ}
    (hV : V.IsUnitaryCols) (j : Fin c) :
    WithLp.toLp 2 (fun r ↦ V r j) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  have hcol : WithLp.toLp 2 (fun r ↦ V r j) = V.toEuclideanLin (EuclideanSpace.single j 1) := by
    apply WithLp.ofLp_injective 2; ext r
    simp [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]
  rw [Metric.mem_sphere, dist_zero_right, hcol, hV.norm_toEuclideanLin]; simp

/-- Search-direction matrix $Z \in \mathbb{R}^{n \times m}$ generated inside FGMRES by applying a
nonlinear parameter-dependent preconditioner `P · d_h` to the first `m` columns of `V`. -/
def nonlinearPrecondBasis {n m : ℕ}
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d_h : EuclideanSpace ℝ (Fin n)) (V : Matrix (Fin n) (Fin (m + 1)) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun r j ↦ (P (WithLp.toLp 2 fun i ↦ V i j.castSucc) d_h).ofLp r

/-- Definitional expansion of `nonlinearPrecondBasis`. -/
theorem nonlinearPrecondBasis_def {n m : ℕ}
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d_h : EuclideanSpace ℝ (Fin n)) (V : Matrix (Fin n) (Fin (m + 1)) ℝ) :
    nonlinearPrecondBasis P d_h V =
      Matrix.of fun r j ↦ (P (WithLp.toLp 2 fun i ↦ V i j.castSucc) d_h).ofLp r := by rfl

/-- Entrywise evaluation of `nonlinearPrecondBasis`. -/
@[simp, grind =] theorem nonlinearPrecondBasis_apply {n m : ℕ}
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d_h : EuclideanSpace ℝ (Fin n)) (V : Matrix (Fin n) (Fin (m + 1)) ℝ) (r : Fin n) (j : Fin m) :
    nonlinearPrecondBasis P d_h V r j =
      (P (WithLp.toLp 2 fun i ↦ V i j.castSucc) d_h).ofLp r := by rfl

/-- Two nonlinear preconditioners agreeing on `Metric.sphere 0 1` generate identical FGMRES
search-direction matrices on any orthonormal-column Arnoldi basis `V`. -/
theorem nonlinearPrecondBasis_congr_sphere {n m : ℕ}
    {P P' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d_h : EuclideanSpace ℝ (Fin n)} {V : Matrix (Fin n) (Fin (m + 1)) ℝ} (hV : V.IsUnitaryCols)
    (hagree : ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, P v d_h = P' v d_h) :
    nonlinearPrecondBasis P d_h V = nonlinearPrecondBasis P' d_h V := by
  ext r j
  simp only [nonlinearPrecondBasis_apply,
    hagree _ (toLp_col_mem_sphere_of_isUnitaryCols hV j.castSucc)]

/-- Rank-one step-`j` linear operator $B_j = P(v_j, d_h) v_j^\top$ realizing the action of `P` on
the `j`-th unit Arnoldi column $v_j$. -/
def nonlinearStepMatrix {n m : ℕ}
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d_h : EuclideanSpace ℝ (Fin n)) (V : Matrix (Fin n) (Fin (m + 1)) ℝ)
    (j : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦ (P (WithLp.toLp 2 fun i ↦ V i j.castSucc) d_h).ofLp r * V s j.castSucc

/-- Definitional expansion of `nonlinearStepMatrix`. -/
theorem nonlinearStepMatrix_def {n m : ℕ}
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d_h : EuclideanSpace ℝ (Fin n)) (V : Matrix (Fin n) (Fin (m + 1)) ℝ) (j : Fin m) :
    nonlinearStepMatrix P d_h V j =
      Matrix.of fun r s ↦
        (P (WithLp.toLp 2 fun i ↦ V i j.castSucc) d_h).ofLp r * V s j.castSucc := by rfl

/-- Entrywise evaluation of `nonlinearStepMatrix`. -/
@[simp, grind =] theorem nonlinearStepMatrix_apply {n m : ℕ}
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d_h : EuclideanSpace ℝ (Fin n)) (V : Matrix (Fin n) (Fin (m + 1)) ℝ)
    (j : Fin m) (r s : Fin n) :
    nonlinearStepMatrix P d_h V j r s =
      (P (WithLp.toLp 2 fun i ↦ V i j.castSucc) d_h).ofLp r * V s j.castSucc := by rfl

/-- When `V` has orthonormal columns, `nonlinearStepMatrix P d_h V j` maps column `v_j` to
`P v_j d_h`. -/
theorem nonlinearStepMatrix_mulVec_col {n m : ℕ}
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d_h : EuclideanSpace ℝ (Fin n)) {V : Matrix (Fin n) (Fin (m + 1)) ℝ}
    (hV : V.IsUnitaryCols) (j : Fin m) :
    nonlinearStepMatrix P d_h V j *ᵥ (fun s ↦ V s j.castSucc) =
      (P (WithLp.toLp 2 fun i ↦ V i j.castSucc) d_h).ofLp := by
  have hjj := congr_fun (congr_fun (isUnitaryCols_iff.mp hV) j.castSucc) j.castSucc
  simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, Matrix.one_apply_eq] at hjj
  ext r; simp only [mulVec, dotProduct, nonlinearStepMatrix_apply, mul_assoc, ← Finset.mul_sum,
    hjj, mul_one]

/-- On any orthonormal-column Arnoldi basis `V`, `varPrecondBasis (nonlinearStepMatrix P d_h V) V`
equals `nonlinearPrecondBasis P d_h V`. -/
theorem varPrecondBasis_nonlinearStepMatrix {n m : ℕ}
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d_h : EuclideanSpace ℝ (Fin n)) {V : Matrix (Fin n) (Fin (m + 1)) ℝ}
    (hV : V.IsUnitaryCols) :
    varPrecondBasis (nonlinearStepMatrix P d_h V) V = nonlinearPrecondBasis P d_h V := by
  ext r j
  rw [varPrecondBasis_apply, nonlinearStepMatrix_mulVec_col P d_h hV j,
    nonlinearPrecondBasis_apply]

/-- **Nonlinearly preconditioned FGMRES unit-sphere action and minimal-residual optimality**:
every Arnoldi column passed to `P · d_h` lies on `Metric.sphere 0 1`, the search basis is realized
by `nonlinearStepMatrix P d_h V`, and `fgmresUpdate` attains the global minimum Euclidean residual
norm over `x₀ + range(nonlinearPrecondBasis P d_h V)`. -/
theorem isLeast_norm_linearResidual_nonlinearPrecond {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (d_h : EuclideanSpace ℝ (Fin n))
    {V : Matrix (Fin n) (Fin (m + 1)) ℝ} {H : Matrix (Fin (m + 1)) (Fin m) ℝ}
    (hflex : A.IsFlexibleArnoldi (nonlinearPrecondBasis P d_h V) V H)
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    (∀ j : Fin m,
      WithLp.toLp 2 (fun r ↦ V r j.castSucc) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
    varPrecondBasis (nonlinearStepMatrix P d_h V) V = nonlinearPrecondBasis P d_h V ∧
    IsLeast
      (Set.range fun y : EuclideanSpace ℝ (Fin m) ↦
        ‖A.linearResidual b (x₀ + (nonlinearPrecondBasis P d_h V).toEuclideanLin y)‖)
      ‖A.linearResidual b (fgmresUpdate x₀ (nonlinearPrecondBasis P d_h V) H β)‖ := by
  have hV : V.IsUnitaryCols := (isFlexibleArnoldi_iff.mp hflex).1
  exact ⟨fun j ↦ toLp_col_mem_sphere_of_isUnitaryCols hV j.castSucc,
    varPrecondBasis_nonlinearStepMatrix P d_h hV,
    hflex.isLeast_norm_linearResidual_fgmresUpdate hres₀⟩

end NonlinearFGMRES

end Papers.arxiv_2505_08491

end
