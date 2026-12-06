module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Ye-Chao Liu, Sebastian Pokutta,
   "Convex semidefinite tensor optimization and quantum entanglement", arXiv:2511.05258,
   https://arxiv.org/abs/2511.05258v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05258.PSDTensorDuality
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Best Separable State Scaling, Bipartite DPS Hierarchy, and Factorizable DPS Relaxations

Normalized Best Separable State `(BSS)` scaling equivalence, outer-approximation lower bounds
`(eq:PR)`, lifted density-product representation (`prop.state`), bipartite `DPS` hierarchy
(`dpsSet`, convexity, inclusion, antitonicity, `PPT` equivalence at level `1`), mode-bipartition
relaxations (`rmk.dps`), and factorizable `RMMR` (`eq.rmmr`) and `DDPS` (`eq.dmmr`) outer
approximations for `arXiv:2511.05258v2` under standard Lean axioms.

## Main declarations

- **Normalized BSS scaling and outer-relaxation bound (`eq.sep`, `eq:PR`)**:
  `Papers.arxiv_2511_05258.bssOptVal`,
  `Papers.arxiv_2511_05258.exists_min_separableStates_inner`,
  `Papers.arxiv_2511_05258.mem_innerDual_hermPsdtCone_iff_bssOptVal_nonneg`,
  `Papers.arxiv_2511_05258.bss_scaling_equivalence`,
  `Papers.arxiv_2511_05258.pr_optVal_le_separable_optVal`,
  `Papers.arxiv_2511_05258.pr_optVal_le_sdto_optVal_of_trace_one`.
- **Density-product hull (`prop.state`) and bipartite DPS hierarchy (`dpsSet`)**:
  `Papers.arxiv_2511_05258.separableStates_eq_convexHull_hermDensityProd`,
  `Papers.arxiv_2511_05258.dpsSet`, `Papers.arxiv_2511_05258.convex_dpsSet`,
  `Papers.arxiv_2511_05258.separableStates_subset_dpsSet`,
  `Papers.arxiv_2511_05258.dpsSet_antitone`, `Papers.arxiv_2511_05258.dpsSet_one_eq_ppt`,
  `Papers.arxiv_2511_05258.mixedProductExtCounterexample_perm_invariant`,
  `Papers.arxiv_2511_05258.mixedProductExtCounterexample_not_symProj_invariant`.
- **Bipartition, dichotomy DDPS (`eq.dmmr`), and recursive RMMR (`eq.rmmr`)**:
  `Papers.arxiv_2511_05258.bipartitionDpsSet`,
  `Papers.arxiv_2511_05258.separableStates_subset_bipartitionDpsSet`,
  `Papers.arxiv_2511_05258.TreeNode`, `Papers.arxiv_2511_05258.ddpsSet`,
  `Papers.arxiv_2511_05258.convex_ddpsSet`,
  `Papers.arxiv_2511_05258.separableStates_subset_ddpsSet`,
  `Papers.arxiv_2511_05258.rmmrSet`, `Papers.arxiv_2511_05258.mem_rmmrSet_iff_eq_rmmr`,
  `Papers.arxiv_2511_05258.convex_rmmrSet`,
  `Papers.arxiv_2511_05258.separableStates_subset_rmmrSet`.

## Source correspondence

Corresponds to `paperv2.tex` (`arXiv:2511.05258v2`, Sections 4
and 4.1–4.1.2):
- `(BSS)`, Eq. (10): `Papers.arxiv_2511_05258.bssOptVal`,
  `Papers.arxiv_2511_05258.bss_scaling_equivalence`,
  `Papers.arxiv_2511_05258.pr_optVal_le_sdto_optVal_of_trace_one`.
- Proposition 5: `Papers.arxiv_2511_05258.separableStates_eq_convexHull_hermDensityProd`.
- Section 4.1.1 & Remark 4: `Papers.arxiv_2511_05258.dpsSet`,
  `Papers.arxiv_2511_05258.dpsSet_one_eq_ppt`,
  `Papers.arxiv_2511_05258.bipartitionDpsSet`.
- Eq. (18a–g), Proposition 6 (`L958`): `Papers.arxiv_2511_05258.ddpsSet`,
  `Papers.arxiv_2511_05258.rmmrSet`,
  `Papers.arxiv_2511_05258.separableStates_subset_ddpsSet`,
  `Papers.arxiv_2511_05258.separableStates_subset_rmmrSet`.

## Formalization Notes

In `paperv2.tex` (Section 4.1.1), Eq. (12) and
Eq. (14) claim that for arbitrary density matrices $\rho_A, \rho_B$,
$\rho_A \otimes \rho_B^{\otimes \ell}$ satisfies $(\mathrm{Id} \otimes \Pi)\,\rho_{AB_{[\ell]}}\,
(\mathrm{Id} \otimes \Pi) = \rho_{AB_{[\ell]}}$. This fails whenever $\rho_B$ is mixed and
$\ell \ge 2$: for $(1, 2, 2)$, $\rho_A = 1$, $\rho_B = \frac{1}{2} I_2$, $\frac{1}{4} I_4$ is
permutation-invariant under all $I \otimes P_\pi$, yet symmetric projection has trace
$\frac{3}{4} \neq 1$.
-/

public section

open scoped ComplexOrder Kronecker

namespace Papers.arxiv_2511_05258

/-! ### Hermitian reindexing and partial trace helpers -/

/-- Linear isometric equivalence transporting `Matrix.HermFrobenius` along `e : α ≃ β`. -/
noncomputable def hermCongr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    Matrix.HermFrobenius α ≃ₗᵢ[ℝ] Matrix.HermFrobenius β where
  toFun X := Matrix.HermFrobenius.ofIsHermitian (X.toMatrix.submatrix e.symm e.symm)
    (X.isHermitian_toMatrix.submatrix e.symm)
  invFun Y := Matrix.HermFrobenius.ofIsHermitian (Y.toMatrix.submatrix e e)
    (Y.isHermitian_toMatrix.submatrix e)
  left_inv X := Matrix.HermFrobenius.ext fun i j ↦ by
    change X.toMatrix (e.symm (e i)) (e.symm (e j)) = X.toMatrix i j; simp
  right_inv Y := Matrix.HermFrobenius.ext fun a b ↦ by
    change Y.toMatrix (e (e.symm a)) (e (e.symm b)) = Y.toMatrix a b; simp
  map_add' _ _ := Matrix.HermFrobenius.ext fun _ _ ↦ rfl
  map_smul' _ _ := Matrix.HermFrobenius.ext fun _ _ ↦ rfl
  norm_map' X := by
    have hsq : ‖Matrix.HermFrobenius.ofIsHermitian (X.toMatrix.submatrix e.symm e.symm)
        (X.isHermitian_toMatrix.submatrix e.symm)‖ ^ 2 = ‖X‖ ^ 2 := by
      rw [Matrix.HermFrobenius.norm_sq_eq_sum_normSq, Matrix.HermFrobenius.norm_sq_eq_sum_normSq]
      simp only [Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.submatrix_apply]
      rw [Equiv.sum_comp e.symm fun a ↦ ∑ b : β, Complex.normSq (X.toMatrix a (e.symm b))]
      exact Finset.sum_congr rfl fun _ _ ↦ Equiv.sum_comp e.symm fun _ ↦ Complex.normSq _
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp, grind =] lemma toMatrix_hermCongr_apply {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (X : Matrix.HermFrobenius α) (a b : β) :
    (hermCongr e X).toMatrix a b = X.toMatrix (e.symm a) (e.symm b) := by simp [hermCongr]
@[simp, grind =] lemma toMatrix_hermCongr_symm_apply {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (Y : Matrix.HermFrobenius β) (i j : α) :
    ((hermCongr e).symm Y).toMatrix i j = Y.toMatrix (e i) (e j) := by
  have h := congrFun (congrFun (congrArg Matrix.HermFrobenius.toMatrix
    ((hermCongr e).apply_symm_apply Y)) (e i)) (e j)
  rwa [toMatrix_hermCongr_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
@[simp] theorem posSemidef_toMatrix_hermCongr_iff {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (X : Matrix.HermFrobenius α) :
    (hermCongr e X).toMatrix.PosSemidef ↔ X.toMatrix.PosSemidef := by
  rw [show (hermCongr e X).toMatrix = X.toMatrix.submatrix e.symm e.symm by ext; simp]
  exact Matrix.posSemidef_submatrix_equiv e.symm
@[simp] theorem trace_toMatrix_hermCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (X : Matrix.HermFrobenius α) :
    (hermCongr e X).toMatrix.trace = X.toMatrix.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, toMatrix_hermCongr_apply]
  exact Equiv.sum_comp e.symm fun i ↦ X.toMatrix i i
theorem hermCongr_mem_densitySet_iff {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (X : Matrix.HermFrobenius α) :
    hermCongr e X ∈ densitySet β ↔ X ∈ densitySet α := by simp [mem_densitySet_iff]

/-- Continuous `ℝ`-linear partial trace over the right subsystem on Hermitian matrices. -/
noncomputable def partialTraceRight {m n : Type*} [Fintype m] [Fintype n] :
    Matrix.HermFrobenius (m × n) →L[ℝ] Matrix.HermFrobenius m :=
  LinearMap.toContinuousLinearMap
    { toFun X := Matrix.HermFrobenius.ofIsHermitian (Matrix.partialTraceRight X.toMatrix) <| by
        rw [Matrix.IsHermitian, ← Matrix.partialTraceRight_conjTranspose,
          X.conjTranspose_toMatrix]
      map_add' _ _ := Matrix.HermFrobenius.ext fun _ _ ↦ by simp
      map_smul' _ _ := Matrix.HermFrobenius.ext fun _ _ ↦ by
        simp [Matrix.partialTraceRight_apply, Complex.real_smul, Finset.mul_sum] }
lemma toMatrix_partialTraceRight {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix.HermFrobenius (m × n)) :
    (partialTraceRight X).toMatrix = Matrix.partialTraceRight X.toMatrix := by
  simp [partialTraceRight]
@[simp, grind =] lemma toMatrix_partialTraceRight_apply {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix.HermFrobenius (m × n)) (i j : m) :
    (partialTraceRight X).toMatrix i j = ∑ k : n, X.toMatrix (i, k) (j, k) := by
  simp [toMatrix_partialTraceRight]

/-- Continuous `ℝ`-linear partial trace over the left subsystem on Hermitian matrices. -/
noncomputable def partialTraceLeft {m n : Type*} [Fintype m] [Fintype n] :
    Matrix.HermFrobenius (m × n) →L[ℝ] Matrix.HermFrobenius n :=
  LinearMap.toContinuousLinearMap
    { toFun X := Matrix.HermFrobenius.ofIsHermitian (Matrix.partialTraceLeft X.toMatrix) <| by
        rw [Matrix.IsHermitian, ← Matrix.partialTraceLeft_conjTranspose, X.conjTranspose_toMatrix]
      map_add' _ _ := Matrix.HermFrobenius.ext fun _ _ ↦ by simp
      map_smul' _ _ := Matrix.HermFrobenius.ext fun _ _ ↦ by
        simp [Matrix.partialTraceLeft_apply, Complex.real_smul, Finset.mul_sum] }
lemma toMatrix_partialTraceLeft {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix.HermFrobenius (m × n)) :
    (partialTraceLeft X).toMatrix = Matrix.partialTraceLeft X.toMatrix := by
  simp [partialTraceLeft]
@[simp, grind =] lemma toMatrix_partialTraceLeft_apply {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix.HermFrobenius (m × n)) (i j : n) :
    (partialTraceLeft X).toMatrix i j = ∑ k : m, X.toMatrix (k, i) (k, j) := by
  simp [toMatrix_partialTraceLeft]
@[simp] theorem trace_toMatrix_partialTraceLeft {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix.HermFrobenius (m × n)) :
    (partialTraceLeft X).toMatrix.trace = X.toMatrix.trace := by
  rw [toMatrix_partialTraceLeft, Matrix.trace_partialTraceLeft]
theorem posSemidef_partialTraceLeft {m n : Type*} [Fintype m] [Fintype n]
    {X : Matrix.HermFrobenius (m × n)} (hX : X.toMatrix.PosSemidef) :
    (partialTraceLeft X).toMatrix.PosSemidef := by
  rw [toMatrix_partialTraceLeft]; exact hX.partialTraceLeft

/-! ### 1. BSS scaling equivalence and outer-approximation lower bound -/

/-- Optimal value in `EReal` of the normalized Best Separable State (`BSS`) problem. -/
noncomputable def bssOptVal {m : ℕ} (d : Fin m → ℕ) (χ : HermTensorSpace d) : EReal :=
  sInf ((fun y ↦ (inner ℝ χ y : EReal)) '' separableStates d)
lemma bssOptVal_def {m : ℕ} (d : Fin m → ℕ) (χ : HermTensorSpace d) :
    bssOptVal d χ = sInf ((fun y ↦ (inner ℝ χ y : EReal)) '' separableStates d) := by
  simp [bssOptVal]
theorem le_bssOptVal_iff {m : ℕ} {d : Fin m → ℕ} {χ : HermTensorSpace d} {v : EReal} :
    v ≤ bssOptVal d χ ↔ ∀ y ∈ separableStates d, v ≤ (inner ℝ χ y : EReal) := by
  rw [bssOptVal_def, le_sInf_iff, Set.forall_mem_image]
theorem bssOptVal_le_of_mem {m : ℕ} {d : Fin m → ℕ} {χ y : HermTensorSpace d}
    (hy : y ∈ separableStates d) : bssOptVal d χ ≤ (inner ℝ χ y : EReal) := by
  rw [bssOptVal_def]; exact sInf_le ⟨y, hy, rfl⟩

/-- When all subsystem dimensions are positive, `bssOptVal d χ` is attained. -/
theorem exists_min_separableStates_inner {m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, 0 < d k)
    (χ : HermTensorSpace d) :
    ∃ y₀ ∈ separableStates d, (∀ y ∈ separableStates d, inner ℝ χ y₀ ≤ inner ℝ χ y) ∧
      bssOptVal d χ = (inner ℝ χ y₀ : EReal) := by
  have hc : Continuous (fun y : HermTensorSpace d ↦ inner ℝ χ y) :=
    continuous_const.inner continuous_id
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_separableStates d).exists_isMinOn
    ⟨maximallyMixedState d, maximallyMixedState_mem_separableStates hd⟩ hc.continuousOn
  exact ⟨y₀, hy₀, fun _ hy ↦ hmin hy, le_antisymm (bssOptVal_le_of_mem hy₀)
    (le_bssOptVal_iff.mpr fun _ hy ↦ EReal.coe_le_coe_iff.mpr (hmin hy))⟩

/-- `χ` belongs to the dual PSD tensor cone iff `bssOptVal d χ ≥ 0`. -/
theorem mem_innerDual_hermPsdtCone_iff_bssOptVal_nonneg {m : ℕ} {d : Fin m → ℕ}
    (χ : HermTensorSpace d) :
    χ ∈ ProperCone.innerDual (hermPsdtCone d : Set (HermTensorSpace d)) ↔ 0 ≤ bssOptVal d χ := by
  refine ⟨fun hχ ↦ le_bssOptVal_iff.mpr fun _ hy ↦ EReal.coe_nonneg.mpr ?_, fun hnn ↦ ?_⟩
  · rw [real_inner_comm]; exact ProperCone.mem_innerDual.mp hχ hy.1
  · rw [mem_innerDual_hermPsdtCone_iff]; intro x
    rcases hermProdTensor_eq_norm_smul x with ⟨_, h0⟩ | ⟨u, hu, hxu⟩
    · rw [h0, inner_zero_left]
    · have h0 : 0 ≤ inner ℝ χ (hermProdTensor u) := EReal.coe_nonneg.mp (hnn.trans
        (bssOptVal_le_of_mem
          ⟨hermProdTensor_mem_hermPsdtCone u, (hermProdTensor_mem_densitySet hu).2⟩))
      rw [hxu, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) h0

/-- Scaling equivalence between unnormalized minimization over `hermPsdtCone d` and `bssOptVal`.
-/
theorem bss_scaling_equivalence {m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, 0 < d k)
    (χ : HermTensorSpace d) :
    (χ ∈ ProperCone.innerDual (hermPsdtCone d : Set (HermTensorSpace d)) →
        sInf ((fun y ↦ (inner ℝ χ y : EReal)) '' (hermPsdtCone d : Set (HermTensorSpace d))) =
          0 ∧ 0 ≤ bssOptVal d χ) ∧
      (χ ∉ ProperCone.innerDual (hermPsdtCone d : Set (HermTensorSpace d)) →
        sInf ((fun y ↦ (inner ℝ χ y : EReal)) '' (hermPsdtCone d : Set (HermTensorSpace d))) =
          ⊥ ∧ ⊥ < bssOptVal d χ ∧ bssOptVal d χ < 0) := by
  refine ⟨fun hχ ↦ ⟨le_antisymm (sInf_le ⟨0, (hermPsdtCone d).zero_mem, by simp⟩)
      (le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun _ hy ↦ by
        rw [EReal.coe_nonneg, real_inner_comm]; exact ProperCone.mem_innerDual.mp hχ hy),
      (mem_innerDual_hermPsdtCone_iff_bssOptVal_nonneg χ).mp hχ⟩, fun hnot ↦ ?_⟩
  obtain ⟨_, _, _, hmin_eq⟩ := exists_min_separableStates_inner hd χ
  have hlt0 : bssOptVal d χ < 0 := by
    by_contra! hge; exact hnot ((mem_innerDual_hermPsdtCone_iff_bssOptVal_nonneg χ).mpr hge)
  obtain ⟨x, hx⟩ : ∃ x : ∀ k, EuclideanSpace ℂ (Fin (d k)), inner ℝ χ (hermProdTensor x) < 0 := by
    by_contra! hnn
    exact hnot (mem_innerDual_hermPsdtCone_iff.mpr fun x ↦ by rw [real_inner_comm]; exact hnn x)
  let Sset := (fun y ↦ (inner ℝ χ y : EReal)) '' (hermPsdtCone d : Set (HermTensorSpace d))
  have hall (r : ℝ) : sInf Sset ≤ (r : EReal) := by
    let t : ℝ := max 0 ((r - 1) / inner ℝ χ (hermProdTensor x))
    have hle := mul_le_mul_of_nonpos_right
      (le_max_right (0 : ℝ) ((r - 1) / inner ℝ χ (hermProdTensor x))) hx.le
    rw [div_mul_cancel₀ _ hx.ne] at hle
    have hmem : (inner ℝ χ (t • hermProdTensor x) : EReal) ∈ Sset := ⟨t • hermProdTensor x,
      (hermPsdtCone d).smul_mem (hermProdTensor_mem_hermPsdtCone x) (le_max_left _ _), rfl⟩
    refine (sInf_le hmem).trans ?_; rw [inner_smul_right, EReal.coe_le_coe_iff]; linarith
  have hbot : sInf Sset = ⊥ := by
    by_contra hne
    have h0 : (0 : EReal) ∈ Sset := ⟨0, (hermPsdtCone d).zero_mem, by simp⟩
    have hcoe : ((sInf Sset).toReal : EReal) = sInf Sset :=
      EReal.coe_toReal ((sInf_le h0).trans_lt (EReal.coe_lt_top 0)).ne hne
    have hle := hall ((sInf Sset).toReal - 1)
    nth_rw 1 [← hcoe] at hle; rw [EReal.coe_le_coe_iff] at hle; linarith
  exact ⟨hbot, hmin_eq ▸ EReal.bot_lt_coe _, hlt0⟩

/-- Any outer approximation `C ⊇ separableStates d` lower-bounds `(eq:PR)`. -/
theorem pr_optVal_le_separable_optVal {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {m : ℕ} {d : Fin m → ℕ}
    (P : ConicTensorProgram Z (HermTensorSpace d)) {C : Set (HermTensorSpace d)}
    (hC : separableStates d ⊆ C) :
    sInf ((fun z ↦ (inner ℝ P.cost z : EReal)) '' {z | z ∈ P.coneZ ∧ P.linMap z + P.offset ∈ C}) ≤
      sInf ((fun z ↦ (inner ℝ P.cost z : EReal)) ''
        {z | z ∈ P.coneZ ∧ P.linMap z + P.offset ∈ separableStates d}) :=
  sInf_le_sInf (Set.image_mono fun _ hz ↦ ⟨hz.1, hC hz.2⟩)

/-- Unit-trace `(SDTO)` feasibility lifts `(eq:PR)` lower bounds to `(SDTO)`. -/
theorem pr_optVal_le_sdto_optVal_of_trace_one {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {m : ℕ} {d : Fin m → ℕ}
    (P : ConicTensorProgram Z (HermTensorSpace d)) {C : Set (HermTensorSpace d)}
    (hC : separableStates d ⊆ C)
    (htr : ∀ z ∈ P.coneZ, P.linMap z + P.offset ∈ hermPsdtCone d →
      (P.linMap z + P.offset).toMatrix.trace = 1) :
    sInf ((fun z ↦ (inner ℝ P.cost z : EReal)) '' {z | z ∈ P.coneZ ∧ P.linMap z + P.offset ∈ C}) ≤
      sInf ((fun z ↦ (inner ℝ P.cost z : EReal)) ''
        {z | z ∈ P.coneZ ∧ P.linMap z + P.offset ∈ hermPsdtCone d}) :=
  (pr_optVal_le_separable_optVal P hC).trans
    (sInf_le_sInf (Set.image_mono fun z hz ↦ ⟨hz.1, hz.2, htr z hz.1 hz.2⟩))

/-! ### 2. Lifted representation of separable states (`prop.state`) -/

theorem trace_toMatrix_outerSelf {n : Type*} [Fintype n] (v : EuclideanSpace ℂ n) :
    (Matrix.HermFrobenius.outerSelf v).toMatrix.trace = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace, EuclideanSpace.norm_sq_eq]; push_cast
  simp only [Matrix.diag_apply, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply,
    Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

private lemma separableStates_eq_empty_of_zero_dim {m : ℕ} {d : Fin m → ℕ}
    (h : ¬ ∀ k, 0 < d k) : separableStates d = ∅ := by
  push Not at h; rcases h with ⟨k₀, hk₀⟩
  have : IsEmpty (Fin (d k₀)) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
  have : IsEmpty (TensorIdx d) := ⟨fun σ ↦ IsEmpty.false (σ k₀)⟩
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, htr⟩ ↦ by simp [Matrix.trace] at htr

/-- Lifted representation of separable states (`prop.state`) for all dimension vectors `d`. -/
theorem separableStates_eq_convexHull_hermDensityProd {m : ℕ} (d : Fin m → ℕ) :
    separableStates d =
      convexHull ℝ {y | ∃ X : ∀ k, Matrix.HermFrobenius (Fin (d k)),
        (∀ k, X k ∈ densitySet (Fin (d k))) ∧ y = hermDensityProd X} := by
  by_cases hd : ∀ k, 0 < d k
  · refine Set.Subset.antisymm ?_ (convexHull_min
      (fun _ ⟨_, hX, heq⟩ ↦ heq ▸ hermDensityProd_mem_separableStates hX)
      (convex_separableStates d))
    rw [separableStates_eq_convexHull_pure hd]; refine convexHull_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun k ↦ Matrix.HermFrobenius.outerSelf (x k), fun k ↦
      ⟨Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf (x k),
        by rw [trace_toMatrix_outerSelf, hx k]; norm_num⟩, ?_⟩
    ext; simp [toMatrix_hermDensityProd_apply, toMatrix_hermProdTensor_apply,
      Matrix.vecMulVec_apply]
  · have hL := separableStates_eq_empty_of_zero_dim hd
    push Not at hd; rcases hd with ⟨k₀, hk₀⟩
    have : IsEmpty (Fin (d k₀)) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
    have hR : {y : HermTensorSpace d | ∃ X : ∀ k, Matrix.HermFrobenius (Fin (d k)),
        (∀ k, X k ∈ densitySet (Fin (d k))) ∧ y = hermDensityProd X} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hX, _⟩ ↦ by
        have htr := (hX k₀).2; simp [Matrix.trace] at htr
    rw [hL, hR, convexHull_empty]

/-! ### 3. Bipartite DPS hierarchy (`dpsSet`), `PPT` equivalence, and erratum -/

theorem isHermitian_kroneckerPower {κ m : Type*} [Fintype κ] {B : Matrix m m ℂ}
    (hB : B.IsHermitian) : (B.kroneckerPower κ).IsHermitian := by
  rw [show B.kroneckerPower κ = Matrix.piKronecker (fun _ : κ ↦ B) by
    ext; simp [Matrix.kroneckerPower_apply]]
  exact Matrix.IsHermitian.piKronecker fun _ ↦ hB
theorem posSemidef_kroneckerPower {κ m : Type*} [Fintype κ] [Finite m]
    {B : Matrix m m ℂ} (hB : B.PosSemidef) : (B.kroneckerPower κ).PosSemidef := by
  let _ := Fintype.ofFinite m
  rw [show B.kroneckerPower κ = Matrix.piKronecker (fun _ : κ ↦ B) by
    ext; simp [Matrix.kroneckerPower_apply]]
  exact Matrix.PosSemidef.piKronecker fun _ ↦ hB

/-- Canonical index equivalence `TensorIdx ![d_A, d_B] ≃ Fin d_A × Fin d_B`. -/
def bipartiteIdxEquiv (d_A d_B : ℕ) : TensorIdx ![d_A, d_B] ≃ Fin d_A × Fin d_B where
  toFun σ := (σ 0, σ 1)
  invFun p k := match k with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
  left_inv σ := funext fun k ↦ by fin_cases k <;> rfl
  right_inv _ := rfl
@[simp, grind =] lemma bipartiteIdxEquiv_apply (d_A d_B : ℕ) (σ : TensorIdx ![d_A, d_B]) :
    bipartiteIdxEquiv d_A d_B σ = (σ 0, σ 1) := by simp [bipartiteIdxEquiv]
@[simp, grind =] lemma bipartiteIdxEquiv_symm_apply_zero (d_A d_B : ℕ) (p : Fin d_A × Fin d_B) :
    (bipartiteIdxEquiv d_A d_B).symm p 0 = p.1 := by simp [bipartiteIdxEquiv]
@[simp, grind =] lemma bipartiteIdxEquiv_symm_apply_one (d_A d_B : ℕ) (p : Fin d_A × Fin d_B) :
    (bipartiteIdxEquiv d_A d_B).symm p 1 = p.2 := by simp [bipartiteIdxEquiv]

/-- Linear isometric equivalence `HermTensorSpace ![d_A, d_B] ≃ₗᵢ[ℝ] HermFrobenius (d_A × d_B)`.
-/
noncomputable def bipartiteTensorEquiv (d_A d_B : ℕ) :
    HermTensorSpace ![d_A, d_B] ≃ₗᵢ[ℝ] Matrix.HermFrobenius (Fin d_A × Fin d_B) :=
  hermCongr (bipartiteIdxEquiv d_A d_B)
@[simp, grind =] lemma toMatrix_bipartiteTensorEquiv_apply (d_A d_B : ℕ)
    (w : HermTensorSpace ![d_A, d_B]) (p q : Fin d_A × Fin d_B) :
    (bipartiteTensorEquiv d_A d_B w).toMatrix p q =
      w.toMatrix ((bipartiteIdxEquiv d_A d_B).symm p) ((bipartiteIdxEquiv d_A d_B).symm q) := by
  simp [bipartiteTensorEquiv]
theorem bipartiteTensorEquiv_mem_densitySet_iff (d_A d_B : ℕ)
    (w : HermTensorSpace ![d_A, d_B]) :
    bipartiteTensorEquiv d_A d_B w ∈ densitySet (Fin d_A × Fin d_B) ↔
      w ∈ densitySet (TensorIdx ![d_A, d_B]) :=
  hermCongr_mem_densitySet_iff _ _

/-- Extended bipartite index type `Fin d_A × (Fin ℓ → Fin d_B)` for level-`ℓ` DPS extensions. -/
abbrev BipartiteExtIdx (d_A d_B ℓ : ℕ) : Type := Fin d_A × (Fin ℓ → Fin d_B)
/-- Extended bipartite Hermitian matrix space $\mathbb{H}^{d_A d_B^\ell}$. -/
abbrev BipartiteExtSpace (d_A d_B ℓ : ℕ) : Type :=
  Matrix.HermFrobenius (BipartiteExtIdx d_A d_B ℓ)

private def bipartiteExtSplitEquiv (d_A d_B ℓ : ℕ) (hℓ : 0 < ℓ) :
    BipartiteExtIdx d_A d_B ℓ ≃
      (({k : Fin ℓ // k ≠ ⟨0, hℓ⟩} → Fin d_B) × (Fin d_A × Fin d_B)) where
  toFun p := (fun k ↦ p.2 k.1, (p.1, p.2 ⟨0, hℓ⟩))
  invFun q := (q.2.1, fun k ↦ if hk : k = ⟨0, hℓ⟩ then q.2.2 else q.1 ⟨k, hk⟩)
  left_inv p := Prod.ext rfl (funext fun k ↦ by by_cases hk : k = ⟨0, hℓ⟩ <;> simp [hk])
  right_inv q := Prod.ext (funext fun k ↦ by simp [k.2]) (Prod.ext rfl (by simp))

/-- Partial trace $\mathrm{Tr}_{B_{[2:\ell]}}$ tracing out copies `k ≠ 0` of subsystem `B`. -/
noncomputable def extPartialTrace {d_A d_B ℓ : ℕ} (hℓ : 0 < ℓ) :
    BipartiteExtSpace d_A d_B ℓ →L[ℝ] Matrix.HermFrobenius (Fin d_A × Fin d_B) :=
  partialTraceLeft.comp (hermCongr (bipartiteExtSplitEquiv d_A d_B ℓ hℓ)).toContinuousLinearMap
theorem toMatrix_extPartialTrace_apply {d_A d_B ℓ : ℕ} (hℓ : 0 < ℓ)
    (ρ : BipartiteExtSpace d_A d_B ℓ) (p q : Fin d_A × Fin d_B) :
    (extPartialTrace hℓ ρ).toMatrix p q =
      ∑ g : {k : Fin ℓ // k ≠ ⟨0, hℓ⟩} → Fin d_B,
        ρ.toMatrix (p.1, fun k ↦ if hk : k = ⟨0, hℓ⟩ then p.2 else g ⟨k, hk⟩)
          (q.1, fun k ↦ if hk : k = ⟨0, hℓ⟩ then q.2 else g ⟨k, hk⟩) := by
  simp [extPartialTrace, bipartiteExtSplitEquiv]
@[simp] theorem trace_toMatrix_extPartialTrace {d_A d_B ℓ : ℕ} (hℓ : 0 < ℓ)
    (ρ : BipartiteExtSpace d_A d_B ℓ) :
    (extPartialTrace hℓ ρ).toMatrix.trace = ρ.toMatrix.trace := by simp [extPartialTrace]
theorem posSemidef_extPartialTrace {d_A d_B ℓ : ℕ} (hℓ : 0 < ℓ)
    {ρ : BipartiteExtSpace d_A d_B ℓ} (hρ : ρ.toMatrix.PosSemidef) :
    (extPartialTrace hℓ ρ).toMatrix.PosSemidef := by
  rw [show extPartialTrace hℓ ρ =
    partialTraceLeft (hermCongr (bipartiteExtSplitEquiv d_A d_B ℓ hℓ) ρ) by
      simp [extPartialTrace]]
  exact posSemidef_partialTraceLeft ((posSemidef_toMatrix_hermCongr_iff _ _).mpr hρ)

theorem toMatrix_extPartialTrace_kronecker_kroneckerPower {d_A d_B ℓ : ℕ} (hℓ : 0 < ℓ)
    {A : Matrix (Fin d_A) (Fin d_A) ℂ} {B : Matrix (Fin d_B) (Fin d_B) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBtr : B.trace = 1) :
    (extPartialTrace hℓ (Matrix.HermFrobenius.ofIsHermitian (A ⊗ₖ B.kroneckerPower (Fin ℓ))
      (Matrix.IsHermitian.kronecker hA (isHermitian_kroneckerPower hB)))).toMatrix = A ⊗ₖ B := by
  ext ⟨_, b₁⟩ ⟨_, b₂⟩; rw [toMatrix_extPartialTrace_apply]
  simp only [Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.kronecker_apply,
    Matrix.kroneckerPower_apply]
  have hterm (g : {k : Fin ℓ // k ≠ ⟨0, hℓ⟩} → Fin d_B) :
      (∏ i : Fin ℓ, B (if hi : i = ⟨0, hℓ⟩ then b₁ else g ⟨i, hi⟩)
          (if hi : i = ⟨0, hℓ⟩ then b₂ else g ⟨i, hi⟩)) =
        B b₁ b₂ * ∏ k : {k : Fin ℓ // k ≠ ⟨0, hℓ⟩}, B (g k) (g k) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ ⟨0, hℓ⟩]; simp only [↓reduceDIte]
    exact congrArg (B b₁ b₂ * ·) (Finset.prod_congr rfl fun k _ ↦ by simp [k.2])
  simp_rw [hterm, ← mul_assoc, ← Finset.mul_sum]
  rw [show (∑ g : {k : Fin ℓ // k ≠ ⟨0, hℓ⟩} → Fin d_B,
      ∏ k : {k : Fin ℓ // k ≠ ⟨0, hℓ⟩}, B (g k) (g k)) = 1 by
    rw [← Fintype.prod_sum fun _ b ↦ B b b]; exact Finset.prod_eq_one fun _ _ ↦ hBtr, mul_one]

/-- Permutation operator matrix on `(Fin ℓ → Fin d_B)` permuting the `ℓ` copies by `π`. -/
def symPermMatrix (d_B ℓ : ℕ) (π : Equiv.Perm (Fin ℓ)) :
    Matrix (Fin ℓ → Fin d_B) (Fin ℓ → Fin d_B) ℂ :=
  Matrix.of fun u v ↦ if u ∘ π = v then 1 else 0
@[simp, grind =] lemma symPermMatrix_apply (d_B ℓ : ℕ) (π : Equiv.Perm (Fin ℓ))
    (u v : Fin ℓ → Fin d_B) :
    symPermMatrix d_B ℓ π u v = if u ∘ π = v then 1 else 0 := by simp [symPermMatrix]
@[simp] theorem symPermMatrix_one (d_B ℓ : ℕ) : symPermMatrix d_B ℓ 1 = 1 := by
  ext; simp [Matrix.one_apply]
theorem symPermMatrix_mul (d_B ℓ : ℕ) (π₁ π₂ : Equiv.Perm (Fin ℓ)) :
    symPermMatrix d_B ℓ π₁ * symPermMatrix d_B ℓ π₂ = symPermMatrix d_B ℓ (π₁ * π₂) := by
  ext u _; simp only [Matrix.mul_apply, symPermMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (u ∘ π₁) (fun _ _ hne ↦ by simp [Ne.symm hne]) (by simp)]
  simp only [↓reduceIte, Equiv.Perm.coe_mul]; rfl
@[simp] theorem symPermMatrix_conjTranspose (d_B ℓ : ℕ) (π : Equiv.Perm (Fin ℓ)) :
    (symPermMatrix d_B ℓ π).conjTranspose = symPermMatrix d_B ℓ π⁻¹ := by
  ext u v
  have hiff : v ∘ π = u ↔ u ∘ (π⁻¹ : Equiv.Perm (Fin ℓ)) = v :=
    ⟨fun h ↦ by subst h; ext; simp, fun h ↦ by subst h; ext; simp⟩
  simp [Matrix.conjTranspose_apply, hiff, apply_ite star]

private lemma factorial_inv_smul_sum_const {ℓ : ℕ} {α : Type*} [AddCommMonoid α] [Module ℂ α]
    (x : α) : ((Nat.factorial ℓ : ℂ)⁻¹) • ∑ _ : Equiv.Perm (Fin ℓ), x = x := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)), one_smul]

/-- Orthogonal projector onto the symmetric subspace of `(ℂ^{d_B})^{⊗ ℓ}`. -/
noncomputable def symProj (d_B ℓ : ℕ) : Matrix (Fin ℓ → Fin d_B) (Fin ℓ → Fin d_B) ℂ :=
  ((Nat.factorial ℓ : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin ℓ), symPermMatrix d_B ℓ π
lemma symProj_def (d_B ℓ : ℕ) :
    symProj d_B ℓ =
      ((Nat.factorial ℓ : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin ℓ), symPermMatrix d_B ℓ π := by
  simp [symProj]
theorem isHermitian_symProj (d_B ℓ : ℕ) : (symProj d_B ℓ).IsHermitian := by
  rw [Matrix.IsHermitian, symProj_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    show star ((Nat.factorial ℓ : ℂ)⁻¹) = (Nat.factorial ℓ : ℂ)⁻¹ by simp]
  congr 1; simp_rw [symPermMatrix_conjTranspose]
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin ℓ))) fun π ↦ symPermMatrix d_B ℓ π
theorem symPermMatrix_mul_symProj (d_B ℓ : ℕ) (σ : Equiv.Perm (Fin ℓ)) :
    symPermMatrix d_B ℓ σ * symProj d_B ℓ = symProj d_B ℓ := by
  rw [symProj_def, Matrix.mul_smul, Matrix.mul_sum]; congr 1; simp_rw [symPermMatrix_mul]
  exact Equiv.sum_comp (Equiv.mulLeft σ) fun π ↦ symPermMatrix d_B ℓ π
theorem symProj_mul_symProj (d_B ℓ : ℕ) : symProj d_B ℓ * symProj d_B ℓ = symProj d_B ℓ := by
  nth_rw 1 [symProj_def]; rw [Matrix.smul_mul, Matrix.sum_mul]
  simp_rw [symPermMatrix_mul_symProj]; exact factorial_inv_smul_sum_const _
theorem posSemidef_symProj (d_B ℓ : ℕ) : (symProj d_B ℓ).PosSemidef := by
  rw [show symProj d_B ℓ = (symProj d_B ℓ).conjTranspose * symProj d_B ℓ by
    rw [(isHermitian_symProj d_B ℓ).eq, symProj_mul_symProj]]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem kronecker_symProj_sandwich_outerSelf {d_A d_B ℓ : ℕ}
    (A : Matrix (Fin d_A) (Fin d_A) ℂ) (v : EuclideanSpace ℂ (Fin d_B)) :
    ((1 : Matrix (Fin d_A) (Fin d_A) ℂ) ⊗ₖ symProj d_B ℓ) *
        (A ⊗ₖ (Matrix.HermFrobenius.outerSelf v).toMatrix.kroneckerPower (Fin ℓ)) *
        ((1 : Matrix (Fin d_A) (Fin d_A) ℂ) ⊗ₖ symProj d_B ℓ) =
      A ⊗ₖ (Matrix.HermFrobenius.outerSelf v).toMatrix.kroneckerPower (Fin ℓ) := by
  let P := (Matrix.HermFrobenius.outerSelf v).toMatrix.kroneckerPower (Fin ℓ)
  have hleft (π : Equiv.Perm (Fin ℓ)) : symPermMatrix d_B ℓ π * P = P := by
    ext u w; simp only [Matrix.mul_apply, symPermMatrix_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (u ∘ π) (fun _ _ hne ↦ by simp [Ne.symm hne]) (by simp)]
    simp only [↓reduceIte, P, Matrix.kroneckerPower_apply,
      Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply, Pi.star_apply,
      Finset.prod_mul_distrib]
    exact congrArg (· * ∏ k, star (v.ofLp (w k))) (Equiv.prod_comp π fun k ↦ v.ofLp (u k))
  have hP_left : symProj d_B ℓ * P = P := by
    rw [symProj_def, Matrix.smul_mul, Matrix.sum_mul]; simp_rw [hleft]
    exact factorial_inv_smul_sum_const _
  have hP_right : P * symProj d_B ℓ = P := by
    have hct := congrArg Matrix.conjTranspose hP_left
    rwa [Matrix.conjTranspose_mul, (isHermitian_symProj d_B ℓ).eq,
      (isHermitian_kroneckerPower (Matrix.HermFrobenius.outerSelf v).isHermitian_toMatrix).eq]
      at hct
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    hP_left, hP_right]

/-- Partial transpose on the right subsystem of `Matrix.HermFrobenius (m × n)`. -/
noncomputable def partialTransposeRight {m n : Type*} [Fintype m] [Fintype n] :
    Matrix.HermFrobenius (m × n) →L[ℝ] Matrix.HermFrobenius (m × n) :=
  LinearMap.toContinuousLinearMap
    { toFun X := Matrix.HermFrobenius.ofIsHermitian
        (Matrix.of fun p q ↦ X.toMatrix (p.1, q.2) (q.1, p.2)) <| by
          ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
          simpa only [Matrix.conjTranspose_apply] using
            congrFun (congrFun X.isHermitian_toMatrix.eq (i₁, j₂)) (i₂, j₁)
      map_add' _ _ := Matrix.HermFrobenius.ext fun _ _ ↦ rfl
      map_smul' _ _ := Matrix.HermFrobenius.ext fun _ _ ↦ rfl }
@[simp, grind =] lemma toMatrix_partialTransposeRight_apply {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix.HermFrobenius (m × n)) (p q : m × n) :
    (partialTransposeRight X).toMatrix p q = X.toMatrix (p.1, q.2) (q.1, p.2) := by rfl

/-- Partial transpose of a bipartite extended state on a subset `S : Finset (Fin ℓ)` of copies. -/
noncomputable def partialTransposeBipartiteExt {d_A d_B ℓ : ℕ} (S : Finset (Fin ℓ)) :
    BipartiteExtSpace d_A d_B ℓ →L[ℝ] BipartiteExtSpace d_A d_B ℓ :=
  LinearMap.toContinuousLinearMap
    { toFun ρ := Matrix.HermFrobenius.ofIsHermitian
        (Matrix.of fun p q ↦ ρ.toMatrix
          (p.1, fun k ↦ if k ∈ S then q.2 k else p.2 k)
          (q.1, fun k ↦ if k ∈ S then p.2 k else q.2 k)) <| by
          ext ⟨a₁, u₁⟩ ⟨a₂, u₂⟩; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
          simpa only [Matrix.conjTranspose_apply] using congrFun
            (congrFun ρ.isHermitian_toMatrix.eq (a₁, fun k ↦ if k ∈ S then u₂ k else u₁ k))
            (a₂, fun k ↦ if k ∈ S then u₁ k else u₂ k)
      map_add' _ _ := Matrix.HermFrobenius.ext fun _ _ ↦ rfl
      map_smul' _ _ := Matrix.HermFrobenius.ext fun _ _ ↦ rfl }
@[simp, grind =] lemma toMatrix_partialTransposeBipartiteExt_apply {d_A d_B ℓ : ℕ}
    (S : Finset (Fin ℓ)) (ρ : BipartiteExtSpace d_A d_B ℓ) (p q : BipartiteExtIdx d_A d_B ℓ) :
    (partialTransposeBipartiteExt S ρ).toMatrix p q =
      ρ.toMatrix (p.1, fun k ↦ if k ∈ S then q.2 k else p.2 k)
        (q.1, fun k ↦ if k ∈ S then p.2 k else q.2 k) := by rfl

theorem posSemidef_partialTransposeBipartiteExt_pure {d_A d_B ℓ : ℕ}
    (S : Finset (Fin ℓ)) (x_A : EuclideanSpace ℂ (Fin d_A)) (x_B : EuclideanSpace ℂ (Fin d_B)) :
    (partialTransposeBipartiteExt S (Matrix.HermFrobenius.ofIsHermitian
      ((Matrix.HermFrobenius.outerSelf x_A).toMatrix ⊗ₖ
        (Matrix.HermFrobenius.outerSelf x_B).toMatrix.kroneckerPower (Fin ℓ))
      (Matrix.IsHermitian.kronecker (Matrix.HermFrobenius.outerSelf x_A).isHermitian_toMatrix
        (isHermitian_kroneckerPower
          (Matrix.HermFrobenius.outerSelf x_B).isHermitian_toMatrix)))).toMatrix.PosSemidef := by
  let B := (Matrix.HermFrobenius.outerSelf x_B).toMatrix
  have hBpsd : B.PosSemidef := Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf x_B
  have hBt : B.transpose.PosSemidef := by
    rw [show B.transpose =
        (Matrix.HermFrobenius.outerSelf (WithLp.toLp 2 (star x_B.ofLp))).toMatrix by
      ext i j
      simp [B, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply, mul_comm]]
    exact Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf _
  rw [show (partialTransposeBipartiteExt S (Matrix.HermFrobenius.ofIsHermitian
      ((Matrix.HermFrobenius.outerSelf x_A).toMatrix ⊗ₖ B.kroneckerPower (Fin ℓ))
      (Matrix.IsHermitian.kronecker (Matrix.HermFrobenius.outerSelf x_A).isHermitian_toMatrix
        (isHermitian_kroneckerPower
          (Matrix.HermFrobenius.outerSelf x_B).isHermitian_toMatrix)))).toMatrix =
      (Matrix.HermFrobenius.outerSelf x_A).toMatrix ⊗ₖ
        Matrix.piKronecker (fun k : Fin ℓ ↦ if k ∈ S then B.transpose else B) by
    ext ⟨_, _⟩ ⟨_, _⟩
    simp only [toMatrix_partialTransposeBipartiteExt_apply,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.kronecker_apply,
      Matrix.kroneckerPower_apply, Matrix.piKronecker_apply]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun k _ ↦ by by_cases hk : k ∈ S <;> simp [hk])]
  refine (Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf x_A).kronecker
    (Matrix.PosSemidef.piKronecker fun k ↦ ?_)
  by_cases hk : k ∈ S <;> simp [hk, hBpsd, hBt]

/-- Level-`ℓ` bipartite Doherty–Parrilo–Spedalieri (`DPS`) outer approximation of
`separableStates ![d_A, d_B]`. For `ℓ = 0`, this is `densitySet (TensorIdx ![d_A, d_B])`. -/
def dpsSet (d_A d_B ℓ : ℕ) : Set (HermTensorSpace ![d_A, d_B]) :=
  if hℓ : 0 < ℓ then
    {w ∈ densitySet (TensorIdx ![d_A, d_B]) |
      ∃ ρ_ext : BipartiteExtSpace d_A d_B ℓ, ρ_ext.toMatrix.PosSemidef ∧
        extPartialTrace hℓ ρ_ext = bipartiteTensorEquiv d_A d_B w ∧
        (((1 : Matrix (Fin d_A) (Fin d_A) ℂ) ⊗ₖ symProj d_B ℓ) * ρ_ext.toMatrix *
          ((1 : Matrix (Fin d_A) (Fin d_A) ℂ) ⊗ₖ symProj d_B ℓ) = ρ_ext.toMatrix) ∧
        ∀ S : Finset (Fin ℓ), (partialTransposeBipartiteExt S ρ_ext).toMatrix.PosSemidef}
  else densitySet (TensorIdx ![d_A, d_B])
@[simp] lemma dpsSet_zero (d_A d_B : ℕ) :
    dpsSet d_A d_B 0 = densitySet (TensorIdx ![d_A, d_B]) := by simp [dpsSet]
lemma mem_dpsSet_of_pos_iff {d_A d_B ℓ : ℕ} (hℓ : 0 < ℓ) {w : HermTensorSpace ![d_A, d_B]} :
    w ∈ dpsSet d_A d_B ℓ ↔
      w ∈ densitySet (TensorIdx ![d_A, d_B]) ∧
        ∃ ρ_ext : BipartiteExtSpace d_A d_B ℓ, ρ_ext.toMatrix.PosSemidef ∧
          extPartialTrace hℓ ρ_ext = bipartiteTensorEquiv d_A d_B w ∧
          (((1 : Matrix (Fin d_A) (Fin d_A) ℂ) ⊗ₖ symProj d_B ℓ) * ρ_ext.toMatrix *
            ((1 : Matrix (Fin d_A) (Fin d_A) ℂ) ⊗ₖ symProj d_B ℓ) = ρ_ext.toMatrix) ∧
          ∀ S : Finset (Fin ℓ), (partialTransposeBipartiteExt S ρ_ext).toMatrix.PosSemidef := by
  simp [dpsSet, hℓ]

/-- Convexity of the level-`ℓ` bipartite DPS relaxation `dpsSet d_A d_B ℓ`. -/
theorem convex_dpsSet (d_A d_B ℓ : ℕ) : Convex ℝ (dpsSet d_A d_B ℓ) := by
  by_cases hℓ : 0 < ℓ
  · intro w₁ hw₁ w₂ hw₂ a b ha hb hab; rw [mem_dpsSet_of_pos_iff hℓ] at hw₁ hw₂ ⊢
    rcases hw₁ with ⟨hw₁d, ρ₁, hpsd₁, htr₁, hsym₁, hppt₁⟩
    rcases hw₂ with ⟨hw₂d, ρ₂, hpsd₂, htr₂, hsym₂, hppt₂⟩
    refine ⟨convex_densitySet _ hw₁d hw₂d ha hb hab, a • ρ₁ + b • ρ₂,
      by simpa [map_add, map_smul, Complex.coe_smul] using (hpsd₁.smul ha).add (hpsd₂.smul hb),
      by rw [map_add, map_smul, map_smul, htr₁, htr₂, map_add, map_smul, map_smul],
      by simp only [map_add, map_smul]
         rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
           Matrix.smul_mul, hsym₁, hsym₂],
      fun S ↦ by rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
                 exact ((hppt₁ S).smul ha).add ((hppt₂ S).smul hb)⟩
  · obtain rfl : ℓ = 0 := by omega
    rw [dpsSet_zero]; exact convex_densitySet _

/-- Every bipartite separable state lies in `dpsSet d_A d_B ℓ`. -/
theorem separableStates_subset_dpsSet (d_A d_B ℓ : ℕ) :
    separableStates ![d_A, d_B] ⊆ dpsSet d_A d_B ℓ := by
  by_cases hℓ : 0 < ℓ
  · by_cases hd : ∀ k : Fin 2, 0 < ![d_A, d_B] k
    · rw [separableStates_eq_convexHull_pure hd]
      refine convexHull_min ?_ (convex_dpsSet d_A d_B ℓ)
      rintro _ ⟨x, hx, rfl⟩; rw [mem_dpsSet_of_pos_iff hℓ]
      let A := (Matrix.HermFrobenius.outerSelf (x 0)).toMatrix
      let B := (Matrix.HermFrobenius.outerSelf (x 1)).toMatrix
      have hA := (Matrix.HermFrobenius.outerSelf (x 0)).isHermitian_toMatrix
      have hB := (Matrix.HermFrobenius.outerSelf (x 1)).isHermitian_toMatrix
      have hBtr : B.trace = 1 := by
        change (Matrix.HermFrobenius.outerSelf (x 1)).toMatrix.trace = 1
        rw [trace_toMatrix_outerSelf, hx 1]; norm_num
      have hprod : (bipartiteTensorEquiv d_A d_B (hermProdTensor x)).toMatrix = A ⊗ₖ B := by
        ext ⟨_, _⟩ ⟨_, _⟩; simp [Fin.prod_univ_two, A, B]; rfl
      refine ⟨hermProdTensor_mem_densitySet hx,
        Matrix.HermFrobenius.ofIsHermitian (A ⊗ₖ B.kroneckerPower (Fin ℓ))
          (Matrix.IsHermitian.kronecker hA (isHermitian_kroneckerPower hB)),
        (Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf (x 0)).kronecker
          (posSemidef_kroneckerPower (Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf (x 1))),
        Matrix.HermFrobenius.toMatrix_injective
          ((toMatrix_extPartialTrace_kronecker_kroneckerPower hℓ hA hB hBtr).trans hprod.symm),
        kronecker_symProj_sandwich_outerSelf A (x 1),
        fun S ↦ posSemidef_partialTransposeBipartiteExt_pure S (x 0) (x 1)⟩
    · rw [separableStates_eq_empty_of_zero_dim hd]; exact Set.empty_subset _
  · obtain rfl : ℓ = 0 := by omega
    rw [dpsSet_zero]; exact separableStates_subset_densitySet _

private def padIdx {d_B ℓ₁ ℓ₂ : ℕ} (u : Fin ℓ₁ → Fin d_B)
    (f : {k : Fin ℓ₂ // ℓ₁ ≤ k.1} → Fin d_B) (k : Fin ℓ₂) : Fin d_B :=
  if hk : k.1 < ℓ₁ then u ⟨k.1, hk⟩ else f ⟨k, by omega⟩
private def bipartiteExtDropEquiv {d_A d_B ℓ₁ ℓ₂ : ℕ} (hle : ℓ₁ ≤ ℓ₂) :
    BipartiteExtIdx d_A d_B ℓ₂ ≃
      (({k : Fin ℓ₂ // ℓ₁ ≤ k.1} → Fin d_B) × BipartiteExtIdx d_A d_B ℓ₁) where
  toFun p := (fun k ↦ p.2 k.1, (p.1, fun i ↦ p.2 (Fin.castLE hle i)))
  invFun q := (q.2.1, padIdx q.2.2 q.1)
  left_inv p := Prod.ext rfl
    (funext fun k ↦ by by_cases hk : k.1 < ℓ₁ <;> simp [padIdx, hk, Fin.castLE])
  right_inv q := Prod.ext (funext fun k ↦ by simp [padIdx, show ¬ k.1.1 < ℓ₁ by omega])
    (Prod.ext rfl (funext fun i ↦ by simp [padIdx, i.2]))
private noncomputable def dropCopiesExt {d_A d_B ℓ₁ ℓ₂ : ℕ} (hle : ℓ₁ ≤ ℓ₂) :
    BipartiteExtSpace d_A d_B ℓ₂ →L[ℝ] BipartiteExtSpace d_A d_B ℓ₁ :=
  partialTraceLeft.comp (hermCongr (bipartiteExtDropEquiv hle)).toContinuousLinearMap
private lemma toMatrix_dropCopiesExt_apply {d_A d_B ℓ₁ ℓ₂ : ℕ} (hle : ℓ₁ ≤ ℓ₂)
    (ρ : BipartiteExtSpace d_A d_B ℓ₂) (p q : BipartiteExtIdx d_A d_B ℓ₁) :
    (dropCopiesExt hle ρ).toMatrix p q =
      ∑ f : {k : Fin ℓ₂ // ℓ₁ ≤ k.1} → Fin d_B,
        ρ.toMatrix (p.1, padIdx p.2 f) (q.1, padIdx q.2 f) := by
  simp [dropCopiesExt, bipartiteExtDropEquiv]

/-- Antitonicity of the bipartite DPS hierarchy:
`ℓ₁ ≤ ℓ₂ → dpsSet d_A d_B ℓ₂ ⊆ dpsSet d_A d_B ℓ₁`. -/
theorem dpsSet_antitone {d_A d_B ℓ₁ ℓ₂ : ℕ} (hle : ℓ₁ ≤ ℓ₂) :
    dpsSet d_A d_B ℓ₂ ⊆ dpsSet d_A d_B ℓ₁ := by
  by_cases hℓ₁ : 0 < ℓ₁
  · have hℓ₂ : 0 < ℓ₂ := lt_of_lt_of_le hℓ₁ hle
    intro _ hw; rw [mem_dpsSet_of_pos_iff hℓ₂] at hw; rw [mem_dpsSet_of_pos_iff hℓ₁]
    rcases hw with ⟨hwd, ρ₂, hpsd₂, htr₂, hsym₂, hppt₂⟩
    have hdrop {X : BipartiteExtSpace d_A d_B ℓ₂} (hX : X.toMatrix.PosSemidef) :
        (dropCopiesExt hle X).toMatrix.PosSemidef := by
      rw [show dropCopiesExt hle X = partialTraceLeft (hermCongr (bipartiteExtDropEquiv hle) X) by
        simp [dropCopiesExt]]
      exact posSemidef_partialTraceLeft ((posSemidef_toMatrix_hermCongr_iff _ _).mpr hX)
    refine ⟨hwd, dropCopiesExt hle ρ₂, hdrop hpsd₂, ?_, ?_, fun S ↦ ?_⟩
    · rw [← htr₂]; ext ⟨_, b₁⟩ ⟨_, b₂⟩
      rw [toMatrix_extPartialTrace_apply, toMatrix_extPartialTrace_apply]
      simp_rw [toMatrix_dropCopiesExt_apply]
      let e : ({k : Fin ℓ₂ // k ≠ ⟨0, hℓ₂⟩} → Fin d_B) ≃
          ({k : Fin ℓ₁ // k ≠ ⟨0, hℓ₁⟩} → Fin d_B) × ({k : Fin ℓ₂ // ℓ₁ ≤ k.1} → Fin d_B) :=
        { toFun h := (fun k ↦ h ⟨Fin.castLE hle k.1, fun heq ↦ k.2 (Fin.ext (by
              simpa using congrArg Fin.val heq))⟩, fun k ↦ h ⟨k.1, fun heq ↦ by
                have := congrArg Fin.val heq; simp at this; omega⟩)
          invFun p k := if hk : k.1 < ℓ₁ then
              p.1 ⟨⟨k.1, hk⟩, fun heq ↦ k.2 (Fin.ext (by simpa using congrArg Fin.val heq))⟩
            else p.2 ⟨k.1, by omega⟩
          left_inv _ := funext fun k ↦ by by_cases hk : k.1 < ℓ₁ <;> simp [hk, Fin.castLE]
          right_inv _ := Prod.ext (funext fun k ↦ by simp [k.1.2])
            (funext fun k ↦ by simp [show ¬ k.1.1 < ℓ₁ by omega]) }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
      have hfn (b : Fin d_B) :
          (fun k : Fin ℓ₂ ↦ if hk : k = ⟨0, hℓ₂⟩ then b else (e.symm (g, f)) ⟨k, hk⟩) =
            padIdx (fun i ↦ if hi : i = ⟨0, hℓ₁⟩ then b else g ⟨i, hi⟩) f := by
        ext k; by_cases hk : k.1 < ℓ₁
        · by_cases hk0 : k = ⟨0, hℓ₂⟩
          · subst hk0; simp [padIdx, hℓ₁]
          · simp [padIdx, hk, hk0, e, show (⟨k.1, hk⟩ : Fin ℓ₁) ≠ ⟨0, hℓ₁⟩ from
              fun h ↦ hk0 (Fin.ext (by simpa using congrArg Fin.val h))]
        · simp [padIdx, hk, e, show k ≠ ⟨0, hℓ₂⟩ from fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega]
      rw [hfn b₁, hfn b₂]
    · have hkr {ℓ : ℕ} (π : Equiv.Perm (Fin ℓ))
          (M : Matrix (BipartiteExtIdx d_A d_B ℓ) (BipartiteExtIdx d_A d_B ℓ) ℂ) (a₁ a₂) (u₁ u₂) :
          (((1 : Matrix (Fin d_A) (Fin d_A) ℂ) ⊗ₖ symPermMatrix d_B ℓ π) * M) (a₁, u₁) (a₂, u₂) =
            M (a₁, u₁ ∘ π) (a₂, u₂) := by
        simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply,
          symPermMatrix_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a₁ (fun _ _ ha' ↦ by simp [Ne.symm ha']) (by simp),
          Finset.sum_eq_single (u₁ ∘ π) (fun _ _ hv ↦ by simp [Ne.symm hv]) (by simp)]; simp
      have hdrop_left (π : Equiv.Perm (Fin ℓ₁)) :
          ((1 : Matrix (Fin d_A) (Fin d_A) ℂ) ⊗ₖ symPermMatrix d_B ℓ₁ π) *
            (dropCopiesExt hle ρ₂).toMatrix = (dropCopiesExt hle ρ₂).toMatrix := by
        let σ : Equiv.Perm (Fin ℓ₂) :=
          { toFun k := if hk : k.1 < ℓ₁ then Fin.castLE hle (π ⟨k.1, hk⟩) else k
            invFun k := if hk : k.1 < ℓ₁ then Fin.castLE hle (π⁻¹ ⟨k.1, hk⟩) else k
            left_inv k := by
              by_cases hk : k.1 < ℓ₁
              · simp only [hk, ↓reduceDIte, Fin.val_castLE, (π _).isLt]; exact Fin.ext (by simp)
              · simp [hk]
            right_inv k := by
              by_cases hk : k.1 < ℓ₁
              · simp only [hk, ↓reduceDIte, Fin.val_castLE, (π⁻¹ _).isLt]; exact Fin.ext (by simp)
              · simp [hk] }
        have hperm₂ : ((1 : Matrix (Fin d_A) (Fin d_A) ℂ) ⊗ₖ symPermMatrix d_B ℓ₂ σ) *
            ρ₂.toMatrix = ρ₂.toMatrix := by
          conv_lhs => rhs; rw [← hsym₂]
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
            symPermMatrix_mul_symProj]; exact hsym₂
        ext ⟨a₁, u₁⟩ ⟨a₂, u₂⟩
        rw [hkr, toMatrix_dropCopiesExt_apply, toMatrix_dropCopiesExt_apply]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        have hcomp := congrFun (congrFun hperm₂ (a₁, padIdx u₁ f)) (a₂, padIdx u₂ f)
        rwa [hkr, show padIdx u₁ f ∘ σ = padIdx (u₁ ∘ π) f by
          ext k; by_cases hk : k.1 < ℓ₁ <;> simp [padIdx, σ, hk, Fin.is_lt]] at hcomp
      have havg_left : ((1 : Matrix (Fin d_A) (Fin d_A) ℂ) ⊗ₖ symProj d_B ℓ₁) *
          (dropCopiesExt hle ρ₂).toMatrix = (dropCopiesExt hle ρ₂).toMatrix := by
        rw [symProj_def, Matrix.kronecker_smul, show (1 : Matrix (Fin d_A) (Fin d_A) ℂ) ⊗ₖ
            (∑ π : Equiv.Perm (Fin ℓ₁), symPermMatrix d_B ℓ₁ π) =
            ∑ π : Equiv.Perm (Fin ℓ₁), (1 : Matrix (Fin d_A) (Fin d_A) ℂ) ⊗ₖ
              symPermMatrix d_B ℓ₁ π by
            ext ⟨_, _⟩ ⟨_, _⟩
            simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.mul_sum],
          Matrix.smul_mul, Matrix.sum_mul]
        simp_rw [hdrop_left]; exact factorial_inv_smul_sum_const _
      have hct := congrArg Matrix.conjTranspose havg_left
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        (isHermitian_symProj d_B ℓ₁).eq, (dropCopiesExt hle ρ₂).conjTranspose_toMatrix] at hct
      rw [havg_left, hct]
    · rw [show partialTransposeBipartiteExt S (dropCopiesExt hle ρ₂) =
          dropCopiesExt hle (partialTransposeBipartiteExt (S.map (Fin.castLEEmb hle)) ρ₂) by
        ext ⟨_, u₁⟩ ⟨_, u₂⟩
        rw [toMatrix_partialTransposeBipartiteExt_apply, toMatrix_dropCopiesExt_apply,
          toMatrix_dropCopiesExt_apply]
        refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [toMatrix_partialTransposeBipartiteExt_apply]
        have hfn (v₁ v₂ : Fin ℓ₁ → Fin d_B) :
            padIdx (fun i ↦ if i ∈ S then v₂ i else v₁ i) f = fun k : Fin ℓ₂ ↦
              if k ∈ S.map (Fin.castLEEmb hle) then padIdx v₂ f k else padIdx v₁ f k := by
          ext k; by_cases hk : k.1 < ℓ₁
          · have hmem : k ∈ S.map (Fin.castLEEmb hle) ↔ (⟨k.1, hk⟩ : Fin ℓ₁) ∈ S := by
              simp only [Finset.mem_map, Fin.castLEEmb_apply]
              exact ⟨fun ⟨j, hj, hjk⟩ ↦ (Fin.ext (by simpa using congrArg Fin.val hjk) :
                j = ⟨k.1, hk⟩) ▸ hj, fun h ↦ ⟨⟨k.1, hk⟩, h, Fin.ext rfl⟩⟩
            simp [padIdx, hk, hmem]
          · simp [padIdx, hk, show k ∉ S.map (Fin.castLEEmb hle) by
              simp only [Finset.mem_map, Fin.castLEEmb_apply]; rintro ⟨j, _, rfl⟩; exact hk j.2]
        rw [hfn u₁ u₂, hfn u₂ u₁]]
      exact hdrop (hppt₂ _)
  · obtain rfl : ℓ₁ = 0 := by omega
    rw [dpsSet_zero]; intro _ hw
    by_cases hℓ₂ : 0 < ℓ₂
    · exact ((mem_dpsSet_of_pos_iff hℓ₂).mp hw).1
    · obtain rfl : ℓ₂ = 0 := by omega
      simpa using hw

private def extOneEquiv (d_A d_B : ℕ) : BipartiteExtIdx d_A d_B 1 ≃ Fin d_A × Fin d_B where
  toFun p := (p.1, p.2 0)
  invFun q := (q.1, fun _ ↦ q.2)
  left_inv p := Prod.ext rfl (funext fun k ↦ by obtain rfl : k = 0 := Fin.eq_zero k; rfl)
  right_inv _ := rfl

/-- Level-`1` bipartite DPS set coincides with the Positive Partial Transpose (`PPT`) criterion.
-/
theorem dpsSet_one_eq_ppt (d_A d_B : ℕ) (w : HermTensorSpace ![d_A, d_B]) :
    w ∈ dpsSet d_A d_B 1 ↔
      w ∈ densitySet (TensorIdx ![d_A, d_B]) ∧
        (partialTransposeRight (bipartiteTensorEquiv d_A d_B w)).toMatrix.PosSemidef := by
  have h1 : (0 : ℕ) < 1 := Nat.one_pos
  have : Unique ({k : Fin 1 // k ≠ ⟨0, h1⟩} → Fin d_B) :=
    ⟨⟨fun k ↦ False.elim (k.2 (Fin.eq_zero k.1))⟩,
      fun _ ↦ funext fun k ↦ False.elim (k.2 (Fin.eq_zero k.1))⟩
  have hext1 (ρ : BipartiteExtSpace d_A d_B 1) :
      extPartialTrace h1 ρ = hermCongr (extOneEquiv d_A d_B) ρ := by
    ext ⟨_, _⟩ ⟨_, _⟩; rw [toMatrix_extPartialTrace_apply, Fintype.sum_unique]
    simp only [toMatrix_hermCongr_apply, extOneEquiv, Equiv.coe_fn_symm_mk]
    apply congrArg₂ ρ.toMatrix <;>
      exact Prod.ext rfl (funext fun k ↦ by obtain rfl : k = 0 := Fin.eq_zero k; rfl)
  have hpt1 (ρ : BipartiteExtSpace d_A d_B 1) :
      partialTransposeRight (hermCongr (extOneEquiv d_A d_B) ρ) =
        hermCongr (extOneEquiv d_A d_B) (partialTransposeBipartiteExt {0} ρ) := by
    ext ⟨_, _⟩ ⟨_, _⟩
    simp only [toMatrix_partialTransposeRight_apply, toMatrix_hermCongr_apply,
      toMatrix_partialTransposeBipartiteExt_apply, extOneEquiv, Equiv.coe_fn_symm_mk]
    apply congrArg₂ ρ.toMatrix <;>
      exact Prod.ext rfl (funext fun k ↦ by obtain rfl : k = 0 := Fin.eq_zero k; simp)
  have hsym1 : symProj d_B 1 = 1 := by
    rw [symProj_def, show (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} by
      ext π; simp [Subsingleton.elim π 1], Finset.sum_singleton, symPermMatrix_one]; simp
  rw [mem_dpsSet_of_pos_iff h1]
  refine ⟨fun ⟨hwd, _, _, htr, _, hppt⟩ ↦
      ⟨hwd, by rw [← htr, hext1, hpt1, posSemidef_toMatrix_hermCongr_iff]; exact hppt {0}⟩,
    fun ⟨hwd, hppt⟩ ↦ ⟨hwd, ?_⟩⟩
  let ρ_ext : BipartiteExtSpace d_A d_B 1 :=
    (hermCongr (extOneEquiv d_A d_B)).symm (bipartiteTensorEquiv d_A d_B w)
  have hρ_psd : ρ_ext.toMatrix.PosSemidef := by
    rw [← posSemidef_toMatrix_hermCongr_iff (extOneEquiv d_A d_B),
      LinearIsometryEquiv.apply_symm_apply]
    exact ((bipartiteTensorEquiv_mem_densitySet_iff d_A d_B w).mpr hwd).1
  refine ⟨ρ_ext, hρ_psd, by rw [hext1]; exact LinearIsometryEquiv.apply_symm_apply _ _,
    by rw [hsym1, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one], fun S ↦ ?_⟩
  by_cases h0 : (0 : Fin 1) ∈ S
  · obtain rfl : S = {0} := by ext k; obtain rfl : k = 0 := Fin.eq_zero k; simp [h0]
    rwa [← posSemidef_toMatrix_hermCongr_iff (extOneEquiv d_A d_B), ← hpt1,
      LinearIsometryEquiv.apply_symm_apply]
  · obtain rfl : S = ∅ := by ext k; obtain rfl : k = 0 := Fin.eq_zero k; simp [h0]
    rwa [show partialTransposeBipartiteExt ∅ ρ_ext = ρ_ext by ext ⟨_, _⟩ ⟨_, _⟩; simp]

/-- Matrix-order (`≥ 0`) form of the level-`1` DPS `= PPT` characterization. -/
theorem dpsSet_one_eq_ppt_order (d_A d_B : ℕ) (w : HermTensorSpace ![d_A, d_B]) :
    let _ := Matrix.instPartialOrder (𝕜 := ℂ) (n := Fin d_A × Fin d_B)
    w ∈ dpsSet d_A d_B 1 ↔
      w ∈ densitySet (TensorIdx ![d_A, d_B]) ∧
        (partialTransposeRight (bipartiteTensorEquiv d_A d_B w)).toMatrix ≥ 0 := by
  open scoped MatrixOrder in
  simpa [Matrix.nonneg_iff_posSemidef] using dpsSet_one_eq_ppt d_A d_B w

/-! ### Erratum: Mixed-product counterexample to symmetric-subspace projection -/

/-- Explicit mixed-product extension $\rho_A \otimes \rho_B^{\otimes 2}$ for
`(d_A, d_B, ℓ) = (1, 2, 2)`, $\rho_A = 1$, and $\rho_B = \frac{1}{2} I_2$. -/
noncomputable def mixedProductExtCounterexample : BipartiteExtSpace 1 2 2 :=
  Matrix.HermFrobenius.ofIsHermitian
    ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ
      (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).kroneckerPower (Fin 2)))
    (Matrix.IsHermitian.kronecker Matrix.isHermitian_one (isHermitian_kroneckerPower (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; simp)))

theorem toMatrix_mixedProductExtCounterexample :
    mixedProductExtCounterexample.toMatrix =
      ((1 / 4 : ℝ) • (1 : Matrix (BipartiteExtIdx 1 2 2) (BipartiteExtIdx 1 2 2) ℂ)) := by
  ext ⟨a₁, u₁⟩ ⟨a₂, u₂⟩; obtain rfl : a₁ = a₂ := Subsingleton.elim a₁ a₂
  simp only [mixedProductExtCounterexample, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
    Matrix.kronecker_apply, Matrix.kroneckerPower_apply, Matrix.smul_apply, Matrix.one_apply,
    Complex.real_smul, Fin.prod_univ_two]
  by_cases h0 : u₁ 0 = u₂ 0 <;> by_cases h1 : u₁ 1 = u₂ 1 <;>
    simp [h0, h1, funext_iff, Fin.forall_fin_two]
  norm_num

theorem mixedProductExtCounterexample_perm_invariant :
    mixedProductExtCounterexample.toMatrix.trace = 1 ∧
      ∀ π : Equiv.Perm (Fin 2),
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ symPermMatrix 2 2 π) *
            mixedProductExtCounterexample.toMatrix *
            ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ symPermMatrix 2 2 π).conjTranspose =
          mixedProductExtCounterexample.toMatrix := by
  rw [toMatrix_mixedProductExtCounterexample]
  refine ⟨by simp only [Matrix.trace_smul, Matrix.trace_one, Complex.real_smul]; norm_num,
    fun _ ↦ by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, symPermMatrix_conjTranspose, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, symPermMatrix_mul, mul_inv_cancel, symPermMatrix_one,
        Matrix.one_kronecker_one]⟩

theorem mixedProductExtCounterexample_not_symProj_invariant :
    (((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ symProj 2 2) *
        mixedProductExtCounterexample.toMatrix *
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ symProj 2 2)).trace = (3 / 4 : ℂ) ∧
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ symProj 2 2) *
          mixedProductExtCounterexample.toMatrix *
          ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ symProj 2 2) ≠
        mixedProductExtCounterexample.toMatrix := by
  have htr_proj : (symProj 2 2).trace = (3 : ℂ) := by
    rw [symProj_def, Matrix.trace_smul, Matrix.trace_sum,
      show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1), symPermMatrix_one,
      Matrix.trace_one, show (Fintype.card (Fin 2 → Fin 2) : ℂ) = 4 by norm_num,
      show (symPermMatrix 2 2 (Equiv.swap 0 1)).trace = (2 : ℂ) by
        simp only [Matrix.trace, Matrix.diag_apply, symPermMatrix_apply, Finset.sum_boole]
        rw [show (Finset.univ.filter fun u : Fin 2 → Fin 2 ↦ u ∘ Equiv.swap 0 1 = u).card = 2
          by decide]; norm_num]
    norm_num
  have htr : (((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ symProj 2 2) *
      mixedProductExtCounterexample.toMatrix *
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ symProj 2 2)).trace = (3 / 4 : ℂ) := by
    rw [show ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ symProj 2 2) *
        mixedProductExtCounterexample.toMatrix *
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ symProj 2 2) =
        ((1 / 4 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ symProj 2 2)) by
      rw [toMatrix_mixedProductExtCounterexample, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, symProj_mul_symProj],
      Matrix.trace_smul, Matrix.trace_kronecker, Matrix.trace_one, htr_proj]
    simp [Complex.real_smul]; norm_num
  refine ⟨htr, fun heq ↦ ?_⟩
  have htr_eq := congrArg Matrix.trace heq
  rw [htr, mixedProductExtCounterexample_perm_invariant.1] at htr_eq; norm_num at htr_eq

/-! ### 4. Mode bipartition (`rmk.dps`) and factorizable DPS (`(eq.rmmr)`, `(eq.dmmr)`) -/

private def bipartitionSplitEquiv {m : ℕ} (d : Fin m → ℕ) (S : Finset (Fin m)) :
    TensorIdx d ≃ (∀ k : S, Fin (d k.1)) × (∀ k : ↥(Sᶜ : Finset (Fin m)), Fin (d k.1)) where
  toFun σ := (fun k ↦ σ k.1, fun k ↦ σ k.1)
  invFun p k := if hk : k ∈ S then p.1 ⟨k, hk⟩ else p.2 ⟨k, Finset.mem_compl.mpr hk⟩
  left_inv _ := funext fun k ↦ by by_cases hk : k ∈ S <;> simp [hk]
  right_inv _ := Prod.ext (funext fun k ↦ by simp [k.2])
    (funext fun k ↦ by simp [Finset.mem_compl.mp k.2])
private lemma card_pi_subtype {m : ℕ} (d : Fin m → ℕ) (A : Finset (Fin m)) :
    Fintype.card (∀ k : A, Fin (d k.1)) = ∏ k ∈ A, d k := by
  simp only [Fintype.card_pi, Fintype.card_fin]; exact Finset.prod_coe_sort A d

/-- Canonical index equivalence grouping modes `S` and `Sᶜ` into a bipartite system. -/
noncomputable def bipartitionIdxEquiv {m : ℕ} (d : Fin m → ℕ) (S : Finset (Fin m)) :
    TensorIdx d ≃ TensorIdx ![∏ k ∈ S, d k, ∏ k ∈ Sᶜ, d k] :=
  (bipartitionSplitEquiv d S).trans
    (((Fintype.equivFinOfCardEq (card_pi_subtype d S)).prodCongr
      (Fintype.equivFinOfCardEq (card_pi_subtype d Sᶜ))).trans
      (bipartiteIdxEquiv (∏ k ∈ S, d k) (∏ k ∈ Sᶜ, d k)).symm)
/-- Linear isometric equivalence reshaping `HermTensorSpace d` along `(S, Sᶜ)`. -/
noncomputable def bipartitionGroupEquiv {m : ℕ} (d : Fin m → ℕ) (S : Finset (Fin m)) :
    HermTensorSpace d ≃ₗᵢ[ℝ] HermTensorSpace ![∏ k ∈ S, d k, ∏ k ∈ Sᶜ, d k] :=
  hermCongr (bipartitionIdxEquiv d S)
/-- Bipartitioned level-`ℓ` DPS outer approximation obtained by grouping modes `(S, Sᶜ)`. -/
noncomputable def bipartitionDpsSet {m : ℕ} (d : Fin m → ℕ) (S : Finset (Fin m)) (ℓ : ℕ) :
    Set (HermTensorSpace d) :=
  (bipartitionGroupEquiv d S) ⁻¹' dpsSet (∏ k ∈ S, d k) (∏ k ∈ Sᶜ, d k) ℓ
@[simp, grind =] lemma mem_bipartitionDpsSet_iff {m : ℕ} {d : Fin m → ℕ}
    {S : Finset (Fin m)} {ℓ : ℕ} {y : HermTensorSpace d} :
    y ∈ bipartitionDpsSet d S ℓ ↔
      bipartitionGroupEquiv d S y ∈ dpsSet (∏ k ∈ S, d k) (∏ k ∈ Sᶜ, d k) ℓ := by
  simp [bipartitionDpsSet]
/-- Convexity of the mode-bipartitioned DPS outer approximation `bipartitionDpsSet`. -/
theorem convex_bipartitionDpsSet {m : ℕ} (d : Fin m → ℕ) (S : Finset (Fin m)) (ℓ : ℕ) :
    Convex ℝ (bipartitionDpsSet d S ℓ) :=
  (convex_dpsSet _ _ ℓ).linear_preimage (bipartitionGroupEquiv d S).toLinearMap

/-- Remark `rmk.dps`: grouping modes into `(S, Sᶜ)` embeds `separableStates d` into
`dpsSet (∏ k ∈ S, d k) (∏ k ∈ Sᶜ, d k) ℓ`. -/
theorem separableStates_subset_bipartitionDpsSet {m : ℕ} (d : Fin m → ℕ)
    (S : Finset (Fin m)) (ℓ : ℕ) : separableStates d ⊆ bipartitionDpsSet d S ℓ := by
  rw [separableStates_eq_convexHull_hermDensityProd d]
  refine convexHull_min ?_ (convex_bipartitionDpsSet d S ℓ)
  rintro _ ⟨X, hX, rfl⟩; rw [mem_bipartitionDpsSet_iff]
  let eS := Fintype.equivFinOfCardEq (card_pi_subtype d S)
  let eSc := Fintype.equivFinOfCardEq (card_pi_subtype d Sᶜ)
  let Y : ∀ j : Fin 2, Matrix.HermFrobenius (Fin (![∏ k ∈ S, d k, ∏ k ∈ Sᶜ, d k] j))
    | ⟨0, _⟩ => hermCongr eS (Matrix.HermFrobenius.ofIsHermitian
        (Matrix.piKronecker fun k : S ↦ (X k.1).toMatrix)
        (Matrix.IsHermitian.piKronecker fun k ↦ (X k.1).isHermitian_toMatrix))
    | ⟨1, _⟩ => hermCongr eSc (Matrix.HermFrobenius.ofIsHermitian
        (Matrix.piKronecker fun k : ↥(Sᶜ : Finset (Fin m)) ↦ (X k.1).toMatrix)
        (Matrix.IsHermitian.piKronecker fun k ↦ (X k.1).isHermitian_toMatrix))
  have hY (j : Fin 2) : Y j ∈ densitySet _ := by
    fin_cases j <;> exact (hermCongr_mem_densitySet_iff _ _).mpr
      ⟨Matrix.PosSemidef.piKronecker fun k ↦ (hX k.1).1, by
        simp [Matrix.trace_piKronecker, fun k ↦ (hX k).2]⟩
  have hEq : bipartitionGroupEquiv d S (hermDensityProd X) = hermDensityProd Y := by
    ext α β
    rw [bipartitionGroupEquiv, toMatrix_hermCongr_apply, toMatrix_hermDensityProd_apply,
      toMatrix_hermDensityProd_apply, Fin.prod_univ_two,
      show ∀ f : Fin m → ℂ, (∏ k : Fin m, f k) =
        (∏ k : S, f k.1) * (∏ k : ↥(Sᶜ : Finset (Fin m)), f k.1) by
          intro f; rw [← Finset.prod_mul_prod_compl S f]
          congr 1 <;> exact (Finset.prod_coe_sort _ f).symm]
    have hsymm (γ : TensorIdx ![∏ k ∈ S, d k, ∏ k ∈ Sᶜ, d k]) :
        (bipartitionIdxEquiv d S).symm γ =
          (bipartitionSplitEquiv d S).symm (eS.symm (γ 0), eSc.symm (γ 1)) := by
      simp [bipartitionIdxEquiv, Equiv.prodCongr_apply, eS, eSc]; rfl
    rw [hsymm α, hsymm β]; congr 1
    · change (∏ k : S, (X k.1).toMatrix
          ((bipartitionSplitEquiv d S).symm (eS.symm (α 0), eSc.symm (α 1)) k.1)
          ((bipartitionSplitEquiv d S).symm (eS.symm (β 0), eSc.symm (β 1)) k.1)) =
        (Matrix.piKronecker fun k : S ↦ (X k.1).toMatrix) (eS.symm (α 0)) (eS.symm (β 0))
      rw [Matrix.piKronecker_apply]
      exact Finset.prod_congr rfl fun k _ ↦ by simp [bipartitionSplitEquiv, k.2]
    · change (∏ k : ↥(Sᶜ : Finset (Fin m)), (X k.1).toMatrix
          ((bipartitionSplitEquiv d S).symm (eS.symm (α 0), eSc.symm (α 1)) k.1)
          ((bipartitionSplitEquiv d S).symm (eS.symm (β 0), eSc.symm (β 1)) k.1)) =
        (Matrix.piKronecker fun k : ↥(Sᶜ : Finset (Fin m)) ↦ (X k.1).toMatrix)
          (eSc.symm (α 1)) (eSc.symm (β 1))
      rw [Matrix.piKronecker_apply]
      exact Finset.prod_congr rfl fun k _ ↦ by
        simp [bipartitionSplitEquiv, Finset.mem_compl.mp k.2]
  rw [hEq]; exact separableStates_subset_dpsSet _ _ _ (hermDensityProd_mem_separableStates hY)

theorem image_separableStates_bipartitionGroupEquiv_subset_dpsSet {m : ℕ} (d : Fin m → ℕ)
    (S : Finset (Fin m)) (ℓ : ℕ) :
    bipartitionGroupEquiv d S '' separableStates d ⊆ dpsSet (∏ k ∈ S, d k) (∏ k ∈ Sᶜ, d k) ℓ := by
  rintro _ ⟨_, hy, rfl⟩; exact separableStates_subset_bipartitionDpsSet d S ℓ hy

/-! #### Dichotomy trees, `DDPS`, and `RMMR` outer approximations -/

/-- Path index addressing a node in a binary `DichotomyTree m`. -/
inductive TreeNode {m : ℕ} : DichotomyTree m → Type
  | root (t : DichotomyTree m) : TreeNode t
  | left {l r : DichotomyTree m} (u : TreeNode l) : TreeNode (.node l r)
  | right {l r : DichotomyTree m} (u : TreeNode r) : TreeNode (.node l r)
  deriving DecidableEq

/-- Subtree rooted at node `u : TreeNode t`. -/
@[reducible, expose] def TreeNode.subtree {m : ℕ} :
    {t : DichotomyTree m} → TreeNode t → DichotomyTree m
  | t, .root _ => t
  | _, .left u => subtree u
  | _, .right u => subtree u
lemma TreeNode.subtree_root {m : ℕ} (t : DichotomyTree m) :
    TreeNode.subtree (.root t) = t := rfl
@[simp] lemma TreeNode.subtree_left {m : ℕ} {l r : DichotomyTree m} (u : TreeNode l) :
    TreeNode.subtree (.left (r := r) u) = TreeNode.subtree u := rfl
@[simp] lemma TreeNode.subtree_right {m : ℕ} {l r : DichotomyTree m} (u : TreeNode r) :
    TreeNode.subtree (.right (l := l) u) = TreeNode.subtree u := rfl

/-- Total Hilbert-space dimension `∏ k ∈ t.leafList, d k` associated with `t`. -/
def nodeDims {m : ℕ} (d : Fin m → ℕ) (t : DichotomyTree m) : ℕ := (t.leafList.map d).prod
@[simp] lemma nodeDims_leaf {m : ℕ} (d : Fin m → ℕ) (k : Fin m) :
    nodeDims d (.leaf k) = d k := by change (([k] : List (Fin m)).map d).prod = d k; simp
@[simp] lemma nodeDims_node {m : ℕ} (d : Fin m → ℕ) (l r : DichotomyTree m) :
    nodeDims d (.node l r) = nodeDims d l * nodeDims d r := by
  change ((l.leafList ++ r.leafList).map d).prod =
    (l.leafList.map d).prod * (r.leafList.map d).prod
  simp

theorem card_idx_eq_nodeDims {m : ℕ} (d : Fin m → ℕ) (t : DichotomyTree m) :
    Fintype.card (DichotomyTree.Idx d t) = nodeDims d t := by
  induction t with
  | leaf k =>
    rw [show Fintype.card (DichotomyTree.Idx d (.leaf k)) = Fintype.card (Fin (d k)) from
      Fintype.card_congr (Equiv.refl _), Fintype.card_fin, nodeDims_leaf]
  | node l r ihl ihr =>
    change Fintype.card (DichotomyTree.Idx d l × DichotomyTree.Idx d r) = _
    rw [Fintype.card_prod, ihl, ihr, nodeDims_node]

/-- Canonical flattening equivalence for indices at internal node `.node l r`. -/
noncomputable def nodeIdxEquiv {m : ℕ} (d : Fin m → ℕ) (l r : DichotomyTree m) :
    DichotomyTree.Idx d (.node l r) ≃
      Fin (Fintype.card (DichotomyTree.Idx d l)) × Fin (Fintype.card (DichotomyTree.Idx d r)) :=
  (Fintype.equivFin (DichotomyTree.Idx d l)).prodCongr (Fintype.equivFin (DichotomyTree.Idx d r))
/-- Isometric reshaping of an internal-node matrix into a bipartite `HermTensorSpace`. -/
noncomputable def nodeTensorEquiv {m : ℕ} (d : Fin m → ℕ) (l r : DichotomyTree m) :
    Matrix.HermFrobenius (DichotomyTree.Idx d (.node l r)) ≃ₗᵢ[ℝ]
      HermTensorSpace
        ![Fintype.card (DichotomyTree.Idx d l), Fintype.card (DichotomyTree.Idx d r)] :=
  hermCongr ((nodeIdxEquiv d l r).trans
    (bipartiteIdxEquiv (Fintype.card (DichotomyTree.Idx d l))
      (Fintype.card (DichotomyTree.Idx d r))).symm)

/-- Predicate stating that `t : DichotomyTree m` partitions all `m` modes without repetition. -/
def IsValidDichotomyTree {m : ℕ} (t : DichotomyTree m) : Prop :=
  t.leafList.Nodup ∧ ∀ k : Fin m, k ∈ t.leafList
lemma isValidDichotomyTree_iff {m : ℕ} (t : DichotomyTree m) :
    IsValidDichotomyTree t ↔ t.leafList.Nodup ∧ ∀ k : Fin m, k ∈ t.leafList := by
  simp [IsValidDichotomyTree]

private def subtreeIdxEquiv {m : ℕ} (d : Fin m → ℕ) :
    ∀ s : DichotomyTree m, s.leafList.Nodup →
      DichotomyTree.Idx d s ≃ ∀ k : {k : Fin m // k ∈ s.leafList}, Fin (d k.1)
  | .leaf k₀, _ =>
    { toFun i k := Fin.cast (congrArg d (List.mem_singleton.mp k.2).symm) i
      invFun f := f ⟨k₀, List.mem_singleton_self k₀⟩
      left_inv _ := rfl
      right_inv _ := funext fun ⟨k, hk⟩ ↦ by
        obtain rfl : k = k₀ := List.mem_singleton.mp hk; rfl }
  | .node l r, hnd =>
    let hl := (List.nodup_append.mp hnd).1; let hr := (List.nodup_append.mp hnd).2.1
    let hdisj : List.Disjoint l.leafList r.leafList :=
      fun _ ha hb ↦ (List.nodup_append.mp hnd).2.2 _ ha _ hb rfl
    let el := subtreeIdxEquiv d l hl; let er := subtreeIdxEquiv d r hr
    { toFun p k := if hk : k.1 ∈ l.leafList then el p.1 ⟨k.1, hk⟩
        else er p.2 ⟨k.1, (List.mem_append.mp k.2).resolve_left hk⟩
      invFun f := (el.symm fun k ↦ f ⟨k.1, List.mem_append_left _ k.2⟩,
        er.symm fun k ↦ f ⟨k.1, List.mem_append_right _ k.2⟩)
      left_inv _ := Prod.ext
        (el.injective (funext fun k ↦ by simp [el, er, Equiv.apply_symm_apply, k.2]))
        (er.injective (funext fun k ↦ by simp [el, er, Equiv.apply_symm_apply,
          show k.1 ∉ l.leafList from fun hkl ↦ hdisj hkl k.2]))
      right_inv _ := funext fun k ↦ by by_cases hk : k.1 ∈ l.leafList <;> simp [el, er, hk] }

/-- Canonical index equivalence between `TensorIdx d` and the root index of a valid tree. -/
def rootIdxEquiv {m : ℕ} (d : Fin m → ℕ) {t : DichotomyTree m} (ht : IsValidDichotomyTree t) :
    TensorIdx d ≃ DichotomyTree.Idx d t where
  toFun σ := (subtreeIdxEquiv d t ((isValidDichotomyTree_iff t).mp ht).1).symm fun k ↦ σ k.1
  invFun idx k := subtreeIdxEquiv d t ((isValidDichotomyTree_iff t).mp ht).1 idx
    ⟨k, ((isValidDichotomyTree_iff t).mp ht).2 k⟩
  left_inv _ := funext fun _ ↦ by simp
  right_inv _ := (subtreeIdxEquiv d t ((isValidDichotomyTree_iff t).mp ht).1).injective
    (funext fun _ ↦ by simp)
/-- Linear isometric equivalence identifying `HermTensorSpace d` with the root matrix space. -/
noncomputable def rootHermEquiv {m : ℕ} (d : Fin m → ℕ) {t : DichotomyTree m}
    (ht : IsValidDichotomyTree t) :
    HermTensorSpace d ≃ₗᵢ[ℝ] Matrix.HermFrobenius (DichotomyTree.Idx d t) :=
  hermCongr (rootIdxEquiv d ht)

/-- Internal-node `DDPS` constraints `(eq.dmmr)`. -/
def DDPSInternalCond {m : ℕ} (d : Fin m → ℕ) (ℓ : ℕ) :
    {t : DichotomyTree m} →
    ((u : TreeNode t) → Matrix.HermFrobenius (DichotomyTree.Idx d (TreeNode.subtree u))) → Prop
  | .leaf _, _ => True
  | .node l r, Z =>
      nodeTensorEquiv d l r (Z (.root (.node l r))) ∈
          dpsSet (Fintype.card (DichotomyTree.Idx d l))
            (Fintype.card (DichotomyTree.Idx d r)) ℓ ∧
        partialTraceRight (Z (.root (.node l r))) = Z (.left (.root l)) ∧
        partialTraceLeft (Z (.root (.node l r))) = Z (.right (.root r)) ∧
        DDPSInternalCond d ℓ (fun u ↦ Z (.left u)) ∧
        DDPSInternalCond d ℓ (fun u ↦ Z (.right u))
private lemma ddpsInternalCond_node_iff {m : ℕ} (d : Fin m → ℕ) (ℓ : ℕ) (l r : DichotomyTree m)
    (Z : (u : TreeNode (.node l r)) → Matrix.HermFrobenius (DichotomyTree.Idx d u.subtree)) :
    DDPSInternalCond d ℓ Z ↔
      nodeTensorEquiv d l r (Z (.root (.node l r))) ∈
          dpsSet (Fintype.card (DichotomyTree.Idx d l))
            (Fintype.card (DichotomyTree.Idx d r)) ℓ ∧
        partialTraceRight (Z (.root (.node l r))) = Z (.left (.root l)) ∧
        partialTraceLeft (Z (.root (.node l r))) = Z (.right (.root r)) ∧
        DDPSInternalCond d ℓ (fun u ↦ Z (.left u)) ∧
        DDPSInternalCond d ℓ (fun u ↦ Z (.right u)) := by simp [DDPSInternalCond]
private lemma ddpsInternalCond_convex {m : ℕ} (d : Fin m → ℕ) (ℓ : ℕ) :
    ∀ {t : DichotomyTree m}
      {Z₁ Z₂ : (u : TreeNode t) → Matrix.HermFrobenius (DichotomyTree.Idx d u.subtree)},
      DDPSInternalCond d ℓ Z₁ → DDPSInternalCond d ℓ Z₂ →
      ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
        DDPSInternalCond d ℓ (fun u ↦ a • Z₁ u + b • Z₂ u)
  | .leaf _, _, _, _, _, _, _, _, _, _ => trivial
  | .node l r, _, _, h₁, h₂, a, b, ha, hb, hab => by
    rw [ddpsInternalCond_node_iff] at h₁ h₂ ⊢
    rcases h₁ with ⟨hdps₁, hL₁, hR₁, hcL₁, hcR₁⟩
    rcases h₂ with ⟨hdps₂, hL₂, hR₂, hcL₂, hcR₂⟩
    have hptR (X Y : Matrix.HermFrobenius (DichotomyTree.Idx d l × DichotomyTree.Idx d r)) :
        partialTraceRight (a • X + b • Y) =
          a • partialTraceRight X + b • partialTraceRight Y := by simp [map_add, map_smul]
    have hptL (X Y : Matrix.HermFrobenius (DichotomyTree.Idx d l × DichotomyTree.Idx d r)) :
        partialTraceLeft (a • X + b • Y) =
          a • partialTraceLeft X + b • partialTraceLeft Y := by simp [map_add, map_smul]
    exact ⟨by rw [map_add, map_smul, map_smul]; exact convex_dpsSet _ _ ℓ hdps₁ hdps₂ ha hb hab,
      (hptR _ _).trans (by rw [hL₁, hL₂]), (hptL _ _).trans (by rw [hR₁, hR₂]),
      ddpsInternalCond_convex d ℓ hcL₁ hcL₂ ha hb hab,
      ddpsInternalCond_convex d ℓ hcR₁ hcR₂ ha hb hab⟩

/-- Predicate identifying leaf nodes `u` of `t` with subsystem states `X k` (`eq.dmmr`, (946)). -/
def DDPSLeafCond {m : ℕ} {d : Fin m → ℕ}
    (X : ∀ k : Fin m, Matrix.HermFrobenius (Fin (d k))) :
    {t : DichotomyTree m} →
    ((u : TreeNode t) → Matrix.HermFrobenius (DichotomyTree.Idx d (TreeNode.subtree u))) → Prop
  | .leaf k, Z => Z (.root (.leaf k)) = X k
  | .node _ _, Z =>
      DDPSLeafCond X (fun u ↦ Z (.left u)) ∧ DDPSLeafCond X (fun u ↦ Z (.right u))
private lemma ddpsLeafCond_convex {m : ℕ} {d : Fin m → ℕ}
    {X₁ X₂ : ∀ k : Fin m, Matrix.HermFrobenius (Fin (d k))} :
    ∀ {t : DichotomyTree m}
      {Z₁ Z₂ : (u : TreeNode t) → Matrix.HermFrobenius (DichotomyTree.Idx d u.subtree)},
      DDPSLeafCond X₁ Z₁ → DDPSLeafCond X₂ Z₂ →
      ∀ (a b : ℝ), DDPSLeafCond (fun k ↦ a • X₁ k + b • X₂ k) (fun u ↦ a • Z₁ u + b • Z₂ u)
  | .leaf _, _, _, h₁, h₂, a, b => by change a • _ + b • _ = a • _ + b • _; rw [h₁, h₂]; rfl
  | .node _ _, _, _, ⟨hL₁, hR₁⟩, ⟨hL₂, hR₂⟩, a, b =>
    ⟨ddpsLeafCond_convex hL₁ hL₂ a b, ddpsLeafCond_convex hR₁ hR₂ a b⟩

/-- Dichotomy DPS (`DDPS`) convex outer approximation `(eq.dmmr)` of `separableStates d`. -/
noncomputable def ddpsSet {m : ℕ} (d : Fin m → ℕ) (t : DichotomyTree m)
    (ht : IsValidDichotomyTree t) (ℓ : ℕ) : Set (HermTensorSpace d) :=
  {y | ∃ (X : ∀ k : Fin m, Matrix.HermFrobenius (Fin (d k)))
      (Z : (u : TreeNode t) → Matrix.HermFrobenius (DichotomyTree.Idx d (TreeNode.subtree u))),
    Z (.root t) = rootHermEquiv d ht y ∧ DDPSLeafCond X Z ∧
    (∀ u : TreeNode t, Z u ∈ densitySet (DichotomyTree.Idx d (TreeNode.subtree u))) ∧
    DDPSInternalCond d ℓ Z}
@[simp, grind =] lemma mem_ddpsSet_iff {m : ℕ} {d : Fin m → ℕ} {t : DichotomyTree m}
    {ht : IsValidDichotomyTree t} {ℓ : ℕ} {y : HermTensorSpace d} :
    y ∈ ddpsSet d t ht ℓ ↔
      ∃ (X : ∀ k : Fin m, Matrix.HermFrobenius (Fin (d k)))
        (Z : (u : TreeNode t) → Matrix.HermFrobenius (DichotomyTree.Idx d (TreeNode.subtree u))),
        Z (.root t) = rootHermEquiv d ht y ∧ DDPSLeafCond X Z ∧
        (∀ u : TreeNode t, Z u ∈ densitySet (DichotomyTree.Idx d (TreeNode.subtree u))) ∧
        DDPSInternalCond d ℓ Z := by simp [ddpsSet]

/-- Convexity of the dichotomy DPS relaxation `ddpsSet`. -/
theorem convex_ddpsSet {m : ℕ} (d : Fin m → ℕ) (t : DichotomyTree m)
    (ht : IsValidDichotomyTree t) (ℓ : ℕ) : Convex ℝ (ddpsSet d t ht ℓ) := by
  rintro _ hy₁ _ hy₂ a b ha hb hab; rw [mem_ddpsSet_iff] at hy₁ hy₂ ⊢
  rcases hy₁ with ⟨X₁, Z₁, hrt₁, hlf₁, hd₁, hc₁⟩; rcases hy₂ with ⟨X₂, Z₂, hrt₂, hlf₂, hd₂, hc₂⟩
  exact ⟨fun k ↦ a • X₁ k + b • X₂ k, fun u ↦ a • Z₁ u + b • Z₂ u,
    by dsimp only; rw [hrt₁, hrt₂, map_add, map_smul, map_smul],
    ddpsLeafCond_convex hlf₁ hlf₂ a b, fun u ↦ convex_densitySet _ (hd₁ u) (hd₂ u) ha hb hab,
    ddpsInternalCond_convex d ℓ hc₁ hc₂ ha hb hab⟩

private noncomputable def subtreeProdHerm {m : ℕ} {d : Fin m → ℕ}
    (X : ∀ k, Matrix.HermFrobenius (Fin (d k))) :
    ∀ s : DichotomyTree m, Matrix.HermFrobenius (DichotomyTree.Idx d s)
  | .leaf k => X k
  | .node l r => Matrix.HermFrobenius.ofIsHermitian
      ((subtreeProdHerm X l).toMatrix ⊗ₖ (subtreeProdHerm X r).toMatrix)
      (Matrix.IsHermitian.kronecker (subtreeProdHerm X l).isHermitian_toMatrix
        (subtreeProdHerm X r).isHermitian_toMatrix)
private lemma subtreeProdHerm_mem_densitySet {m : ℕ} {d : Fin m → ℕ}
    {X : ∀ k, Matrix.HermFrobenius (Fin (d k))} (hX : ∀ k, X k ∈ densitySet (Fin (d k))) :
    ∀ s : DichotomyTree m, subtreeProdHerm X s ∈ densitySet (DichotomyTree.Idx d s)
  | .leaf k => hX k
  | .node l r =>
    ⟨(subtreeProdHerm_mem_densitySet hX l).1.kronecker (subtreeProdHerm_mem_densitySet hX r).1, by
      change ((subtreeProdHerm X l).toMatrix ⊗ₖ (subtreeProdHerm X r).toMatrix).trace = 1
      simp [Matrix.trace_kronecker, (subtreeProdHerm_mem_densitySet hX l).2,
        (subtreeProdHerm_mem_densitySet hX r).2]⟩
private lemma toMatrix_subtreeProdHerm_eq {m : ℕ} {d : Fin m → ℕ}
    (X : ∀ k, Matrix.HermFrobenius (Fin (d k))) :
    ∀ (s : DichotomyTree m) (hs : s.leafList.Nodup) (p q : DichotomyTree.Idx d s),
      (subtreeProdHerm X s).toMatrix p q =
        ∏ k : {k : Fin m // k ∈ s.leafList},
          (X k.1).toMatrix (subtreeIdxEquiv d s hs p k) (subtreeIdxEquiv d s hs q k)
  | .leaf k₀, _, _, _ => by
    let _ : Unique {k : Fin m // k ∈ (DichotomyTree.leaf k₀).leafList} :=
      ⟨⟨⟨k₀, List.mem_singleton_self k₀⟩⟩, fun ⟨_, hk⟩ ↦ Subtype.ext (List.mem_singleton.mp hk)⟩
    rw [Fintype.prod_unique]; rfl
  | .node l r, hnd, (p₁, p₂), (q₁, q₂) => by
    have hl := (List.nodup_append.mp hnd).1; have hr := (List.nodup_append.mp hnd).2.1
    have hdisj : List.Disjoint l.leafList r.leafList :=
      fun _ ha hb ↦ (List.nodup_append.mp hnd).2.2 _ ha _ hb rfl
    let eLR : {k : Fin m // k ∈ (DichotomyTree.node l r).leafList} ≃
        {k : Fin m // k ∈ l.leafList} ⊕ {k : Fin m // k ∈ r.leafList} :=
      { toFun k := if hk : k.1 ∈ l.leafList then .inl ⟨k.1, hk⟩
          else .inr ⟨k.1, (List.mem_append.mp k.2).resolve_left hk⟩
        invFun | .inl k => ⟨k.1, List.mem_append_left _ k.2⟩
               | .inr k => ⟨k.1, List.mem_append_right _ k.2⟩
        left_inv k := by by_cases hk : k.1 ∈ l.leafList <;> simp [hk]
        right_inv | .inl k => by simp [k.2]
                  | .inr k => by simp [show k.1 ∉ l.leafList from fun h ↦ hdisj h k.2] }
    rw [← Equiv.prod_comp eLR.symm, Fintype.prod_sum_type]
    change (subtreeProdHerm X l).toMatrix p₁ q₁ * (subtreeProdHerm X r).toMatrix p₂ q₂ = _
    rw [toMatrix_subtreeProdHerm_eq X l hl p₁ q₁, toMatrix_subtreeProdHerm_eq X r hr p₂ q₂]
    congr 1
    · exact Finset.prod_congr rfl fun k _ ↦ by
        change _ = (X k.1).toMatrix (if hk : k.1 ∈ l.leafList then _ else _)
          (if hk : k.1 ∈ l.leafList then _ else _); simp [eLR, k.2]
    · exact Finset.prod_congr rfl fun k _ ↦ by
        have hk : k.1 ∉ l.leafList := fun hkl ↦ hdisj hkl k.2
        change _ = (X k.1).toMatrix (if hk : k.1 ∈ l.leafList then _ else _)
          (if hk : k.1 ∈ l.leafList then _ else _); simp [eLR, hk]
private lemma subtreeProdHerm_ddpsInternalCond {m : ℕ} {d : Fin m → ℕ} (ℓ : ℕ)
    {X : ∀ k, Matrix.HermFrobenius (Fin (d k))} (hX : ∀ k, X k ∈ densitySet (Fin (d k))) :
    ∀ s : DichotomyTree m,
      DDPSInternalCond d ℓ (fun u : TreeNode s ↦ subtreeProdHerm X u.subtree)
  | .leaf _ => trivial
  | .node l r => by
    have hl := subtreeProdHerm_mem_densitySet hX l
    have hr := subtreeProdHerm_mem_densitySet hX r
    rw [ddpsInternalCond_node_iff]
    refine ⟨?_, ?_, ?_, subtreeProdHerm_ddpsInternalCond ℓ hX l,
      subtreeProdHerm_ddpsInternalCond ℓ hX r⟩
    · let X_node : ∀ j : Fin 2, Matrix.HermFrobenius (Fin (![Fintype.card (DichotomyTree.Idx d l),
          Fintype.card (DichotomyTree.Idx d r)] j))
        | ⟨0, _⟩ => hermCongr (Fintype.equivFin _) (subtreeProdHerm X l)
        | ⟨1, _⟩ => hermCongr (Fintype.equivFin _) (subtreeProdHerm X r)
      have hXn (j : Fin 2) : X_node j ∈ densitySet _ := by
        fin_cases j <;> [exact (hermCongr_mem_densitySet_iff _ _).mpr hl;
          exact (hermCongr_mem_densitySet_iff _ _).mpr hr]
      rw [show nodeTensorEquiv d l r (subtreeProdHerm X (.node l r)) = hermDensityProd X_node by
        ext; simp [nodeTensorEquiv, nodeIdxEquiv, subtreeProdHerm, X_node]; rfl]
      exact separableStates_subset_dpsSet _ _ _ (hermDensityProd_mem_separableStates hXn)
    · apply Matrix.HermFrobenius.toMatrix_injective
      refine (toMatrix_partialTraceRight (m := DichotomyTree.Idx d l)
        (n := DichotomyTree.Idx d r) _).trans ?_
      change Matrix.partialTraceRight ((subtreeProdHerm X l).toMatrix ⊗ₖ
        (subtreeProdHerm X r).toMatrix) = (subtreeProdHerm X l).toMatrix
      simp [Matrix.partialTraceRight_kronecker, hr.2]
    · apply Matrix.HermFrobenius.toMatrix_injective
      refine (toMatrix_partialTraceLeft (m := DichotomyTree.Idx d l)
        (n := DichotomyTree.Idx d r) _).trans ?_
      change Matrix.partialTraceLeft ((subtreeProdHerm X l).toMatrix ⊗ₖ
        (subtreeProdHerm X r).toMatrix) = (subtreeProdHerm X r).toMatrix
      simp [Matrix.partialTraceLeft_kronecker, hl.2]
private lemma subtreeProdHerm_ddpsLeafCond {m : ℕ} {d : Fin m → ℕ}
    (X : ∀ k, Matrix.HermFrobenius (Fin (d k))) :
    ∀ s : DichotomyTree m, DDPSLeafCond X (fun u : TreeNode s ↦ subtreeProdHerm X u.subtree)
  | .leaf _ => rfl
  | .node l r => ⟨subtreeProdHerm_ddpsLeafCond X l, subtreeProdHerm_ddpsLeafCond X r⟩

/-- Every separable multipartite state belongs to `ddpsSet d t ht ℓ`. -/
theorem separableStates_subset_ddpsSet {m : ℕ} (d : Fin m → ℕ) (t : DichotomyTree m)
    (ht : IsValidDichotomyTree t) (ℓ : ℕ) : separableStates d ⊆ ddpsSet d t ht ℓ := by
  rw [separableStates_eq_convexHull_hermDensityProd d]
  refine convexHull_min ?_ (convex_ddpsSet d t ht ℓ)
  rintro _ ⟨X, hX, rfl⟩; rw [mem_ddpsSet_iff]
  refine ⟨X, fun u ↦ subtreeProdHerm X u.subtree, ?_, subtreeProdHerm_ddpsLeafCond X t,
    fun u ↦ subtreeProdHerm_mem_densitySet hX u.subtree, subtreeProdHerm_ddpsInternalCond ℓ hX t⟩
  dsimp only [TreeNode.subtree]; ext p q
  rw [toMatrix_subtreeProdHerm_eq X t ((isValidDichotomyTree_iff t).mp ht).1 p q,
    rootHermEquiv, toMatrix_hermCongr_apply, toMatrix_hermDensityProd_apply]
  let eRoot : {k : Fin m // k ∈ t.leafList} ≃ Fin m :=
    { toFun k := k.1, invFun k := ⟨k, ((isValidDichotomyTree_iff t).mp ht).2 k⟩,
      left_inv _ := rfl, right_inv _ := rfl }
  rw [← Equiv.prod_comp eRoot.symm]
  exact Finset.prod_congr rfl fun k _ ↦ by simp [rootIdxEquiv, eRoot]

/-- The left-associative spine `DichotomyTree.leftSpine (m - 1)` is a valid dichotomy tree. -/
theorem isValidDichotomyTree_leftSpine {m : ℕ} (hm : 0 < m) :
    IsValidDichotomyTree (DichotomyTree.leftSpine (m - 1) (Nat.sub_lt hm Nat.zero_lt_one)) := by
  have hleaf : (DichotomyTree.leftSpine (m - 1) (Nat.sub_lt hm Nat.zero_lt_one)).leafList =
      List.finRange m := by
    rw [DichotomyTree.leafList_leftSpine]
    refine List.ext_getElem (by simp [Nat.sub_add_cancel hm]) fun _ _ _ ↦ ?_
    simp only [List.getElem_ofFn, List.getElem_finRange]; rfl
  rw [isValidDichotomyTree_iff, hleaf]; exact ⟨List.nodup_finRange m, fun k ↦ List.mem_finRange k⟩

/-- Recursive left-associative DPS (`RMMR`) outer approximation `(eq.rmmr)`. -/
noncomputable def rmmrSet {m : ℕ} (hm : 0 < m) (d : Fin m → ℕ) (ℓ : ℕ) :
    Set (HermTensorSpace d) :=
  ddpsSet d (DichotomyTree.leftSpine (m - 1) (Nat.sub_lt hm Nat.zero_lt_one))
    (isValidDichotomyTree_leftSpine hm) ℓ
lemma rmmrSet_def {m : ℕ} (hm : 0 < m) (d : Fin m → ℕ) (ℓ : ℕ) :
    rmmrSet hm d ℓ = ddpsSet d (DichotomyTree.leftSpine (m - 1) (Nat.sub_lt hm Nat.zero_lt_one))
      (isValidDichotomyTree_leftSpine hm) ℓ := by simp [rmmrSet]

private abbrev SpineHerm {m : ℕ} (d : Fin m → ℕ) (j : Fin m) : Type :=
  Matrix.HermFrobenius (DichotomyTree.Idx d (DichotomyTree.leftSpine j.1 j.2))
private lemma ddps_leftSpine_iff {m : ℕ} (d : Fin m → ℕ) (ℓ : ℕ)
    (X : ∀ j : Fin m, Matrix.HermFrobenius (Fin (d j))) :
    ∀ (k : ℕ) (hk : k < m) (Y : SpineHerm d ⟨k, hk⟩),
      (∃ Z_tree : (u : TreeNode (DichotomyTree.leftSpine k hk)) →
          Matrix.HermFrobenius (DichotomyTree.Idx d u.subtree),
        Z_tree (.root _) = Y ∧ DDPSLeafCond X Z_tree ∧
          (∀ u, Z_tree u ∈ densitySet _) ∧ DDPSInternalCond d ℓ Z_tree) ↔
      ∃ Z : ∀ j : Fin m, SpineHerm d j,
        Z ⟨k, hk⟩ = Y ∧
        Z ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k) hk⟩ =
          X ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k) hk⟩ ∧
        (∀ j : Fin m, j.1 ≤ k → X j ∈ densitySet _) ∧
        (∀ j : Fin m, j.1 ≤ k → Z j ∈ densitySet _) ∧
        ∀ (j : ℕ) (hj : j + 1 ≤ k),
          nodeTensorEquiv d (DichotomyTree.leftSpine j (by omega)) (.leaf ⟨j + 1, by omega⟩)
              (Z ⟨j + 1, by omega⟩) ∈ dpsSet _ _ ℓ ∧
            partialTraceRight (Z ⟨j + 1, by omega⟩) = Z ⟨j, by omega⟩ ∧
            partialTraceLeft (Z ⟨j + 1, by omega⟩) = X ⟨j + 1, by omega⟩
  | 0, hk, Y => by
    have hlf (Z_tree : (u : TreeNode (DichotomyTree.leftSpine 0 hk)) →
        Matrix.HermFrobenius (DichotomyTree.Idx d u.subtree)) :
        DDPSLeafCond X Z_tree ↔ Z_tree (.root _) = X ⟨0, hk⟩ := Iff.rfl
    constructor
    · rintro ⟨Z_tree, hrt, hlf', hdZ, _⟩
      have hY : Y = X ⟨0, hk⟩ := hrt.symm.trans ((hlf Z_tree).mp hlf')
      have hupd0 (h₂ : 0 < m) : Function.update (0 : ∀ j : Fin m, SpineHerm d j)
          ⟨0, hk⟩ Y ⟨0, h₂⟩ = Y := by
        cases Subsingleton.elim hk h₂; exact Function.update_self _ _ _
      exact ⟨Function.update 0 ⟨0, hk⟩ Y, Function.update_self _ _ _, (hupd0 _).trans hY,
        fun j hj ↦ by obtain rfl : j = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
                      rw [← hY, ← hrt]; exact hdZ (.root _),
        fun j hj ↦ by obtain rfl : j = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
                      rw [Function.update_self, ← hrt]; exact hdZ (.root _),
        fun _ hj ↦ absurd hj (Nat.not_succ_le_zero _)⟩
    · rintro ⟨Z, hZk, hZ0, _, hZd, _⟩
      exact ⟨fun | .root _ => Y, rfl, hZk.symm.trans hZ0,
        fun | .root _ => hZk ▸ hZd ⟨0, hk⟩ le_rfl, trivial⟩
  | k + 1, hk, Y => by
    have hk' : k < m := Nat.lt_of_succ_lt hk
    have hiff (Z_tree : (u : TreeNode (DichotomyTree.leftSpine (k + 1) hk)) →
        Matrix.HermFrobenius (DichotomyTree.Idx d u.subtree)) :
        DDPSInternalCond d ℓ Z_tree ↔
          nodeTensorEquiv d (DichotomyTree.leftSpine k hk') (.leaf ⟨k + 1, hk⟩)
              (Z_tree (.root _)) ∈
              dpsSet (Fintype.card (DichotomyTree.Idx d (DichotomyTree.leftSpine k hk')))
                (Fintype.card (DichotomyTree.Idx d (.leaf ⟨k + 1, hk⟩))) ℓ ∧
            partialTraceRight (Z_tree (.root _)) = Z_tree (.left (.root _)) ∧
            partialTraceLeft (Z_tree (.root _)) = Z_tree (.right (.root _)) ∧
            DDPSInternalCond d ℓ (fun u ↦ Z_tree (.left u)) ∧
            DDPSInternalCond d ℓ (fun u ↦ Z_tree (.right u)) :=
      ddpsInternalCond_node_iff d ℓ _ _ Z_tree
    have hlf (Z_tree : (u : TreeNode (DichotomyTree.leftSpine (k + 1) hk)) →
        Matrix.HermFrobenius (DichotomyTree.Idx d u.subtree)) :
        DDPSLeafCond X Z_tree ↔
          DDPSLeafCond X (fun u ↦ Z_tree (.left u)) ∧ Z_tree (.right (.root _)) = X ⟨k + 1, hk⟩ :=
      Iff.rfl
    constructor
    · rintro ⟨Z_tree, hrt, hlf', hdZ, hcond⟩
      rcases (hlf Z_tree).mp hlf' with ⟨hlfL, hlfR⟩
      rcases (hiff Z_tree).mp hcond with ⟨hdps_top, hR_top, hL_top, hcL, _⟩
      obtain ⟨Z', hZ'k, hZ'0, hX'd, hZ'd, hrec'⟩ := (ddps_leftSpine_iff d ℓ X k hk'
        (Z_tree (.left (.root _)))).mp
          ⟨fun u ↦ Z_tree (.left u), rfl, hlfL, fun u ↦ hdZ (.left u), hcL⟩
      have mk_ne {a : ℕ} (ha : a < m) (hne : a ≠ k + 1) : (⟨a, ha⟩ : Fin m) ≠ ⟨k + 1, hk⟩ :=
        fun h ↦ hne (congrArg Fin.val h)
      refine ⟨Function.update Z' ⟨k + 1, hk⟩ Y, Function.update_self _ _ _,
        by rw [Function.update_of_ne (mk_ne _ (by omega))]; exact hZ'0,
        fun j hj ↦ by
          by_cases hjeq : j.1 = k + 1
          · obtain rfl : j = ⟨k + 1, hk⟩ := Fin.ext hjeq
            rw [← hlfR]; exact hdZ (.right (.root _))
          · exact hX'd j (by omega),
        fun j hj ↦ by
          by_cases hjeq : j.1 = k + 1
          · obtain rfl : j = ⟨k + 1, hk⟩ := Fin.ext hjeq
            rw [Function.update_self, ← hrt]; exact hdZ (.root _)
          · rw [Function.update_of_ne (fun h ↦ hjeq (congrArg Fin.val h))]
            exact hZ'd j (by omega),
        fun j hj ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hj with hjeq | hjlt
      · obtain rfl : j = k := by omega
        exact ⟨by rw [Function.update_self, ← hrt]; exact hdps_top,
          by rw [Function.update_self, Function.update_of_ne (mk_ne hk' (by omega)), hZ'k, ← hrt]
             exact hR_top,
          by rw [Function.update_self, ← hlfR, ← hrt]; exact hL_top⟩
      · rcases hrec' j (by omega) with ⟨h1, h2, h3⟩
        have hne1 := mk_ne (show j + 1 < m by omega) (by omega)
        have hne2 := mk_ne (show j < m by omega) (by omega)
        exact ⟨by rw [Function.update_of_ne hne1]; exact h1,
          by rw [Function.update_of_ne hne1, Function.update_of_ne hne2]; exact h2,
          by rw [Function.update_of_ne hne1]; exact h3⟩
    · rintro ⟨Z, hZk, hZ0, hXd, hZd, hrec⟩
      obtain ⟨Z_L, hLrt, hLlf, hLd, hLc⟩ := (ddps_leftSpine_iff d ℓ X k hk' (Z ⟨k, hk'⟩)).mpr
        ⟨Z, rfl, hZ0, fun j hj ↦ hXd j (by omega), fun j hj ↦ hZd j (by omega),
          fun j hj ↦ hrec j (by omega)⟩
      rcases hrec k le_rfl with ⟨hdps, hR, hL⟩
      let Z_tree : (u : TreeNode (DichotomyTree.leftSpine (k + 1) hk)) →
          Matrix.HermFrobenius (DichotomyTree.Idx d u.subtree)
        | .root _ => Y | .left u => Z_L u | .right (.root _) => X ⟨k + 1, hk⟩
      refine ⟨Z_tree, rfl, (hlf Z_tree).mpr ⟨hLlf, rfl⟩, fun u ↦ ?_,
        (hiff Z_tree).mpr ⟨?_, ?_, ?_, hLc, trivial⟩⟩
      · cases u with
        | root => change Y ∈ densitySet _; rw [← hZk]; exact hZd ⟨k + 1, hk⟩ le_rfl
        | left u => exact hLd u
        | right u => cases u; exact hXd ⟨k + 1, hk⟩ le_rfl
      · simpa only [Z_tree, ← hZk] using hdps
      · change partialTraceRight Y = Z_L (.root _); rw [hLrt, ← hZk]; exact hR
      · change partialTraceLeft Y = X ⟨k + 1, hk⟩; rw [← hZk]; exact hL

/-- Explicit recursive `(eq.rmmr)` characterization of `rmmrSet hm d ℓ`. -/
theorem mem_rmmrSet_iff_eq_rmmr {m : ℕ} (hm : 0 < m) (d : Fin m → ℕ) (ℓ : ℕ)
    (y : HermTensorSpace d) :
    y ∈ rmmrSet hm d ℓ ↔
      ∃ (X : ∀ k : Fin m, Matrix.HermFrobenius (Fin (d k)))
        (Z : ∀ k : Fin m,
          Matrix.HermFrobenius (DichotomyTree.Idx d (DichotomyTree.leftSpine k.1 k.2))),
        Z ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ =
          rootHermEquiv d (isValidDichotomyTree_leftSpine hm) y ∧
        Z ⟨0, hm⟩ = X ⟨0, hm⟩ ∧ (∀ k : Fin m, X k ∈ densitySet (Fin (d k))) ∧
        (∀ k : Fin m, Z k ∈ densitySet _) ∧
        ∀ (k : ℕ) (hk : k + 1 < m),
          nodeTensorEquiv d (DichotomyTree.leftSpine k (Nat.lt_of_succ_lt hk))
              (.leaf ⟨k + 1, hk⟩) (Z ⟨k + 1, hk⟩) ∈ dpsSet _ _ ℓ ∧
            partialTraceRight (Z ⟨k + 1, hk⟩) = Z ⟨k, Nat.lt_of_succ_lt hk⟩ ∧
            partialTraceLeft (Z ⟨k + 1, hk⟩) = X ⟨k + 1, hk⟩ := by
  rw [rmmrSet_def, mem_ddpsSet_iff]
  refine exists_congr fun X ↦ (ddps_leftSpine_iff d ℓ X (m - 1)
    (Nat.sub_lt hm Nat.zero_lt_one) _).trans ⟨?_, ?_⟩
  · rintro ⟨Z, h1, h2, h3, h4, h5⟩
    exact ⟨Z, h1, h2, fun k ↦ h3 k (by omega), fun k ↦ h4 k (by omega),
      fun k hk ↦ h5 k (by omega)⟩
  · rintro ⟨Z, h1, h2, h3, h4, h5⟩
    exact ⟨Z, h1, h2, fun k _ ↦ h3 k, fun k _ ↦ h4 k, fun k hk ↦ h5 k (by omega)⟩

/-- Convexity of the recursive `RMMR` outer approximation `rmmrSet`. -/
theorem convex_rmmrSet {m : ℕ} (hm : 0 < m) (d : Fin m → ℕ) (ℓ : ℕ) :
    Convex ℝ (rmmrSet hm d ℓ) := by
  rw [rmmrSet_def]; exact convex_ddpsSet d _ (isValidDichotomyTree_leftSpine hm) ℓ
/-- Every separable multipartite state belongs to `rmmrSet hm d ℓ`. -/
theorem separableStates_subset_rmmrSet {m : ℕ} (hm : 0 < m) (d : Fin m → ℕ) (ℓ : ℕ) :
    separableStates d ⊆ rmmrSet hm d ℓ := by
  rw [rmmrSet_def]; exact separableStates_subset_ddpsSet d _ (isValidDichotomyTree_leftSpine hm) ℓ

attribute [nolint defsWithUnderscore]
  hermCongr partialTraceRight partialTraceLeft bssOptVal bipartiteIdxEquiv bipartiteTensorEquiv
  BipartiteExtIdx BipartiteExtSpace extPartialTrace symPermMatrix symProj partialTransposeRight
  partialTransposeBipartiteExt dpsSet mixedProductExtCounterexample bipartitionIdxEquiv
  bipartitionGroupEquiv bipartitionDpsSet instDecidableEqTreeNode instDecidableEqTreeNode.decEq
  TreeNode.subtree nodeDims nodeIdxEquiv nodeTensorEquiv IsValidDichotomyTree rootIdxEquiv
  rootHermEquiv DDPSInternalCond DDPSLeafCond ddpsSet rmmrSet

end Papers.arxiv_2511_05258
