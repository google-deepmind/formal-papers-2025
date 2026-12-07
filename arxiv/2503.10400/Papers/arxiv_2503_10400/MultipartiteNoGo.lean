module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Sone, Akram Touil, Kenji Maeda, Paola
   Cappellaro, Sebastian Deffner, "No-go theorem for environment-assisted invariance in
   non-unitary dynamics", arXiv:2503.10400 (v3), https://arxiv.org/abs/2503.10400, DOI:
   https://doi.org/10.1088/1367-2630/ade46f. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10400.Defs
public import Papers.arxiv_2503_10400.UnitaryEnvariance
public import Papers.arxiv_2503_10400.PreliminaryLemma
public import Papers.arxiv_2503_10400.BipartiteNoGo

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Multipartite No-Go Theorem, Corollary 1 Repair, and Non-Uniqueness

Formalization of Section 3.2 (`\label{sec:multipartite}`, Eqs. `eq:entangle_nbody`–`eq:general_d`,
and `\label{corollary}`) of `arXiv:2503.10400v3` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), without external megatheorems:

1. Multipartite GHZ-like states `ghzLikeVec c V`, single-site isolation via `restCols` and
   `sitePermCStar`, Schmidt decomposition across any bipartition `{j // j ≠ i}` vs `i`, marginal
   fixed points, intermediate-state purity, and invariance of `multipartiteMutualInfo`.
2. Sharp repair of Corollary 1 (`corollary_repaired_subspace_unitary`): every envariance
   channel `Φ j` acts unitarily on `range (V j)` with block upper-triangular Kraus operators,
   collapsing to a global unitary and literal DFS operation when `d = Fintype.card (α j)`.
3. Explicit `Fin 4` (`1` system + `n = 3` environments, `d = 2`, local dimension `3`)
   counterexample refuting the literal direct-sum DFS claim of Corollary 1
   (`counterexample_literal_corollary_witness`, `counterexample_literal_corollary`).
4. Non-uniqueness of multipartite unitary envariance (`multipartite_unitary_envariance_nonunique`)
   on the 3-qubit GHZ state for `U_S = Z` via `(Z, I)` and `(I, Z)`.

## Main declarations

- `Papers.«arxiv-2503.10400».ghzLikeVec`, `Papers.«arxiv-2503.10400».restCols`,
  `Papers.«arxiv-2503.10400».isOrthonormalCols_restCols`,
  `Papers.«arxiv-2503.10400».isUnitVec_ghzLikeVec`,
  `Papers.«arxiv-2503.10400».isSchmidtDecomp_ghzLikeVec_piSplitRight`,
  `Papers.«arxiv-2503.10400».sitePermCStar`, `Papers.«arxiv-2503.10400».singleSiteChannel`,
  `Papers.«arxiv-2503.10400».sitePermCStar_multipartiteChannel`,
  `Papers.«arxiv-2503.10400».isMultipartiteEnvariance_iff_isEnvariancePair_sitePermCStar`,
  `Papers.«arxiv-2503.10400».marginal_fixed_of_isMultipartiteEnvariance`,
  `Papers.«arxiv-2503.10400».intermediate_pure_of_isMultipartiteEnvariance`,
  `Papers.«arxiv-2503.10400».multipartiteMutualInfo_intermediate_eq`,
  `Papers.«arxiv-2503.10400».isBlockUpperTriangularKraus_of_isMultipartiteEnvariance`,
  `Papers.«arxiv-2503.10400».corollary_repaired_subspace_unitary`,
  `Papers.«arxiv-2503.10400».counterexample_literal_corollary_witness`,
  `Papers.«arxiv-2503.10400».counterexample_literal_corollary`,
  `Papers.«arxiv-2503.10400».pauliZMat`, `Papers.«arxiv-2503.10400».pauliZ`,
  `Papers.«arxiv-2503.10400».ghz3Vec`,
  `Papers.«arxiv-2503.10400».multipartite_unitary_envariance_nonunique`.

## Source correspondence

Corresponds to `outputFinal.tex` (`arXiv:2503.10400v3`):
Section 3.2 (lines 430–481, `\label{sec:multipartite}`, `\label{eq:entangle_nbody}`,
`\label{eq:general_d}`, `\label{corollary}`).

## Formalization notes

Corollary 1 (`\label{corollary}`) inherits the strict-subspace direct-sum gap of Theorem 1 when
`d < Fintype.card (α j)`. Here `corollary_repaired_subspace_unitary` gives the sharp general
structure (`ActsUnitarilyOnSubspace` and `IsBlockUpperTriangularKraus`, plus full-rank collapse to
global unitarity and literal DFS), and `counterexample_literal_corollary` refutes the literal
direct-sum claim on `ι = Fin 4` (`1` system + `n = 3` environments), `α _ = Fin 3`, `d = 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_10400

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

open QuantumInformation

/-! ### Section 1: Multipartite GHZ-Like States and Site-Isolation Schmidt Decomposition -/

section GHZLikeState

/-- Multipartite GHZ-like state vector `∑ k, c k ⨂ j, |e_k^(j)⟩` (`eq:entangle_nbody`)
with local orthonormal column matrices `V j : Matrix (α j) (Fin d) ℂ`. -/
def ghzLikeVec {ι : Type*} [Fintype ι] {α : ι → Type*} {d : ℕ}
    (c : Fin d → ℂ) (V : ∀ j, Matrix (α j) (Fin d) ℂ) : (∀ j, α j) → ℂ :=
  fun σ ↦ ∑ k : Fin d, c k * ∏ j : ι, V j (σ j) k

/-- Definitional unfolding of `ghzLikeVec`. -/
theorem ghzLikeVec_def {ι : Type*} [Fintype ι] {α : ι → Type*} {d : ℕ}
    (c : Fin d → ℂ) (V : ∀ j, Matrix (α j) (Fin d) ℂ) :
    ghzLikeVec c V = fun σ ↦ ∑ k : Fin d, c k * ∏ j : ι, V j (σ j) k := by rfl

/-- Entrywise evaluation of `ghzLikeVec`. -/
@[simp, grind =]
theorem ghzLikeVec_apply {ι : Type*} [Fintype ι] {α : ι → Type*} {d : ℕ}
    (c : Fin d → ℂ) (V : ∀ j, Matrix (α j) (Fin d) ℂ) (σ : ∀ j, α j) :
    ghzLikeVec c V σ = ∑ k : Fin d, c k * ∏ j : ι, V j (σ j) k := by rfl

/-- Tensor-product basis matrix `⨂_{j ≠ i} V j` on the complementary subsystems `{j // j ≠ i}`
for isolating site `i`. -/
def restCols {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} {d : ℕ}
    (i : ι) (V : ∀ j, Matrix (α j) (Fin d) ℂ) :
    Matrix (∀ j : {j : ι // j ≠ i}, α j) (Fin d) ℂ :=
  Matrix.of fun τ k ↦ ∏ j : {j : ι // j ≠ i}, V j.1 (τ j) k

/-- Definitional unfolding of `restCols`. -/
theorem restCols_def {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} {d : ℕ}
    (i : ι) (V : ∀ j, Matrix (α j) (Fin d) ℂ) :
    restCols i V = Matrix.of fun τ k ↦ ∏ j : {j : ι // j ≠ i}, V j.1 (τ j) k := by rfl

/-- Entrywise evaluation of `restCols`. -/
@[simp, grind =]
theorem restCols_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} {d : ℕ}
    (i : ι) (V : ∀ j, Matrix (α j) (Fin d) ℂ) (τ : ∀ j : {j : ι // j ≠ i}, α j) (k : Fin d) :
    restCols i V τ k = ∏ j : {j : ι // j ≠ i}, V j.1 (τ j) k := by rfl

/-- When `Nontrivial ι` and every local basis `V j` has orthonormal columns, `restCols i V` has
orthonormal columns. -/
theorem isOrthonormalCols_restCols {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] {d : ℕ} (i : ι)
    {V : ∀ j, Matrix (α j) (Fin d) ℂ} (hV : ∀ j, IsOrthonormalCols (V j)) :
    IsOrthonormalCols (restCols i V) := by
  classical rw [isOrthonormalCols_iff]; ext k₁ k₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, restCols_apply, Matrix.one_apply,
    star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (j : {j : ι // j ≠ i}) (a : α j.1) ↦
    star (V j.1 a k₁) * V j.1 a k₂]
  have hfac (j : {j : ι // j ≠ i}) : (∑ a : α j.1, star (V j.1 a k₁) * V j.1 a k₂) =
      if k₁ = k₂ then (1 : ℂ) else 0 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M k₁ k₂) (isOrthonormalCols_iff.mp (hV j.1))
  simp_rw [hfac]; split_ifs with hk
  · simp
  · obtain ⟨j₀, hj₀⟩ := exists_ne i
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨j₀, hj₀⟩ : {j : ι // j ≠ i})) rfl

/-- Under `Nonempty ι` and `∀ j, IsOrthonormalCols (V j)`, `ghzLikeVec c V` is normalized when
`∑ k, ‖c k‖ ^ 2 = 1`. -/
theorem isUnitVec_ghzLikeVec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] {d : ℕ}
    {c : Fin d → ℂ} {V : ∀ j, Matrix (α j) (Fin d) ℂ}
    (hV : ∀ j, IsOrthonormalCols (V j)) (hc : ∑ k : Fin d, ‖c k‖ ^ 2 = 1) :
    IsUnitVec (ghzLikeVec c V) := by
  classical rw [isUnitVec_iff]; apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  have hterm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have horth (j : ι) (k₁ k₂ : Fin d) :
      (∑ a : α j, star (V j a k₂) * V j a k₁) = if k₂ = k₁ then (1 : ℂ) else 0 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M k₂ k₁) (isOrthonormalCols_iff.mp (hV j))
  have hσ (σ : ∀ j, α j) : ghzLikeVec c V σ * star (ghzLikeVec c V σ) =
      ∑ k₁ : Fin d, ∑ k₂ : Fin d,
        (c k₁ * star (c k₂)) * ∏ j : ι, star (V j (σ j) k₂) * V j (σ j) k₁ := by
    simp only [ghzLikeVec_apply, star_sum, star_mul', star_prod]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ mul_comm (V j (σ j) k₁) _
  calc ∑ σ : ∀ j, α j, ((‖ghzLikeVec c V σ‖ ^ 2 : ℝ) : ℂ)
      = ∑ k₁ : Fin d, ∑ σ : ∀ j, α j, ∑ k₂ : Fin d,
          (c k₁ * star (c k₂)) * ∏ j : ι, star (V j (σ j) k₂) * V j (σ j) k₁ := by
        simp_rw [hterm, hσ]; exact Finset.sum_comm
    _ = ∑ k₁ : Fin d, c k₁ * star (c k₁) := by
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
        simp_rw [show ∀ k₂ : Fin d, (∑ σ : ∀ j, α j, ∏ j, star (V j (σ j) k₂) * V j (σ j) k₁) =
            ∏ j, ∑ a : α j, star (V j a k₂) * V j a k₁ from fun k₂ ↦
          (Fintype.prod_sum fun j (a : α j) ↦ star (V j a k₂) * V j a k₁).symm, horth]
        obtain ⟨j₀⟩ := ‹Nonempty ι›
        rw [Finset.sum_eq_single k₁ (fun _ _ hk ↦ mul_eq_zero_of_right _ (Finset.prod_eq_zero
          (Finset.mem_univ j₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hk))) (by simp)]
        simp
    _ = 1 := by simp_rw [← hterm, ← Complex.ofReal_sum, hc, Complex.ofReal_one]

/-- The pure density matrix `CStarMatrix.pureState (ghzLikeVec c V)` is a valid density matrix. -/
theorem isDensityMatrix_pureState_ghzLikeVec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] {d : ℕ}
    {c : Fin d → ℂ} {V : ∀ j, Matrix (α j) (Fin d) ℂ}
    (hV : ∀ j, IsOrthonormalCols (V j)) (hc : ∑ k : Fin d, ‖c k‖ ^ 2 = 1) :
    CStarMatrix.IsDensityMatrix (CStarMatrix.pureState (ghzLikeVec c V)) :=
  (isUnitVec_ghzLikeVec hV hc).isDensityMatrix_pureState

/-- Reindexing `ghzLikeVec c V` along `Matrix.piSplitRight i α` preserves normalization. -/
theorem isUnitVec_ghzLikeVec_piSplitRight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] {d : ℕ} (i : ι)
    {c : Fin d → ℂ} {V : ∀ j, Matrix (α j) (Fin d) ℂ}
    (hV : ∀ j, IsOrthonormalCols (V j)) (hc : ∑ k : Fin d, ‖c k‖ ^ 2 = 1) :
    IsUnitVec (ghzLikeVec c V ∘ (Matrix.piSplitRight i α).symm) := by
  have : Nonempty ι := ⟨i⟩; rw [isUnitVec_iff]
  exact (Equiv.sum_comp (Matrix.piSplitRight i α).symm
    (fun σ ↦ ‖ghzLikeVec c V σ‖ ^ 2)).trans (isUnitVec_iff.mp (isUnitVec_ghzLikeVec hV hc))

/-- Bipartite coefficient matrix of `ghzLikeVec c V ∘ (Matrix.piSplitRight i α).symm` equals
`restCols i V * Matrix.diagonal c * (V i)ᵀ`. -/
theorem bipartiteMatrix_ghzLikeVec_piSplitRight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} {d : ℕ} (i : ι)
    (c : Fin d → ℂ) (V : ∀ j, Matrix (α j) (Fin d) ℂ) :
    bipartiteMatrix (ghzLikeVec c V ∘ (Matrix.piSplitRight i α).symm) =
      restCols i V * Matrix.diagonal c * (V i)ᵀ := by
  ext τ a
  simp only [bipartiteMatrix_apply, Function.comp_apply, ghzLikeVec_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, restCols_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ ↦ by
    rw [Fintype.prod_eq_mul_prod_subtype_ne
      (fun j ↦ V j ((Matrix.piSplitRight i α).symm (τ, a) j) k) i,
      Matrix.piSplitRight_symm_apply_self, Finset.prod_congr rfl fun j _ ↦
        congrArg (fun x ↦ V j.1 x k) (Matrix.piSplitRight_symm_apply_ne j.2 τ a)]
    ring

/-- Site-isolation Schmidt decomposition (`eq:entangle_nbody`): for any site `i : ι` in a
nontrivial multipartite system, `ghzLikeVec c V ∘ (Matrix.piSplitRight i α).symm` has Schmidt
decomposition `(c, restCols i V, V i)`. -/
theorem isSchmidtDecomp_ghzLikeVec_piSplitRight {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {α : ι → Type*} [∀ j, Fintype (α j)] {d : ℕ} (i : ι)
    {c : Fin d → ℂ} {V : ∀ j, Matrix (α j) (Fin d) ℂ}
    (hV : ∀ j, IsOrthonormalCols (V j)) (hc : ∀ k : Fin d, c k ≠ 0) :
    IsSchmidtDecomp (ghzLikeVec c V ∘ (Matrix.piSplitRight i α).symm) c (restCols i V) (V i) :=
  isSchmidtDecomp_iff.mpr ⟨isOrthonormalCols_restCols i hV, hV i, hc,
    bipartiteMatrix_ghzLikeVec_piSplitRight i c V⟩

private lemma mul_single_mul_conjTranspose_entry {n m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix n m ℂ) (k ℓ : m) (a b : n) :
    (M * Matrix.single k ℓ (1 : ℂ) * Mᴴ) a b = M a k * star (M b ℓ) := by
  rw [Matrix.mul_apply]
  have hL (x : m) : (M * Matrix.single k ℓ (1 : ℂ)) a x = if x = ℓ then M a k else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k (fun _ _ hy ↦ by simp [hy.symm]) (by simp)]
    by_cases hx : x = ℓ <;> simp [hx, Ne.symm]
  simp_rw [hL, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single ℓ (fun _ _ hx ↦ by simp [hx]) (by simp)]; simp

private lemma pureState_ghzLikeVec_eq_sum_piKronecker {ι : Type*} [Fintype ι]
    {α : ι → Type*} {d : ℕ} (c : Fin d → ℂ) (V : ∀ j, Matrix (α j) (Fin d) ℂ) :
    CStarMatrix.pureState (ghzLikeVec c V) =
      ∑ k : Fin d, ∑ ℓ : Fin d, (c k * star (c ℓ)) • CStarMatrix.ofMatrix
        (Matrix.piKronecker fun j ↦ V j * Matrix.single k ℓ (1 : ℂ) * (V j)ᴴ) := by
  ext σ τ
  simp only [CStarMatrix.pureState_apply, ghzLikeVec_apply, star_sum, star_mul', star_prod,
    CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.ofMatrix_apply,
    Matrix.piKronecker_apply, mul_single_mul_conjTranspose_entry]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]

end GHZLikeState

/-! ### Section 2: Site-Isolation Channel Bridge, Marginal Fixed Points, and Purity -/

section SiteIsolationAndMarginals

/-- C⋆-algebraic site-isolation permutation `X ↦ Matrix.sitePerm i X` bringing subsystem `i` to
the right factor of `(∀ j : {j // j ≠ i}, α j) × α i`. -/
def sitePermCStar {ι : Type*} [DecidableEq ι] {α : ι → Type*} (i : ι)
    (X : CStarMatrix (∀ j, α j) (∀ j, α j) ℂ) :
    CStarMatrix ((∀ j : {j : ι // j ≠ i}, α j) × α i)
      ((∀ j : {j : ι // j ≠ i}, α j) × α i) ℂ :=
  CStarMatrix.ofMatrix (Matrix.sitePerm i (CStarMatrix.ofMatrix.symm X))

/-- Definitional unfolding of `sitePermCStar`. -/
theorem sitePermCStar_def {ι : Type*} [DecidableEq ι] {α : ι → Type*} (i : ι)
    (X : CStarMatrix (∀ j, α j) (∀ j, α j) ℂ) :
    sitePermCStar i X =
      CStarMatrix.ofMatrix (Matrix.sitePerm i (CStarMatrix.ofMatrix.symm X)) := by rfl

/-- Entrywise evaluation of `sitePermCStar`. -/
@[simp, grind =]
theorem sitePermCStar_apply {ι : Type*} [DecidableEq ι] {α : ι → Type*} (i : ι)
    (X : CStarMatrix (∀ j, α j) (∀ j, α j) ℂ)
    (p q : (∀ j : {j : ι // j ≠ i}, α j) × α i) :
    sitePermCStar i X p q =
      X ((Matrix.piSplitRight i α).symm p) ((Matrix.piSplitRight i α).symm q) := by
  rw [sitePermCStar_def, CStarMatrix.ofMatrix_apply, Matrix.sitePerm_apply,
    CStarMatrix.ofMatrix_symm_apply]

/-- `sitePermCStar i` is injective. -/
theorem sitePermCStar_injective {ι : Type*} [DecidableEq ι] {α : ι → Type*} (i : ι) :
    Function.Injective (sitePermCStar (α := α) i) := fun _ _ h ↦ by
  ext σ τ
  simpa only [sitePermCStar_apply, Equiv.symm_apply_apply] using
    congrArg (fun Z ↦ Z (Matrix.piSplitRight i α σ) (Matrix.piSplitRight i α τ)) h

/-- Action of `sitePermCStar i` on `CStarMatrix.ofMatrix M`. -/
@[simp]
theorem sitePermCStar_ofMatrix {ι : Type*} [DecidableEq ι] {α : ι → Type*} (i : ι)
    (M : Matrix (∀ j, α j) (∀ j, α j) ℂ) :
    sitePermCStar i (CStarMatrix.ofMatrix M) =
      CStarMatrix.ofMatrix (Matrix.sitePerm i M) := by rfl

/-- Action of `sitePermCStar i` on a pure state `CStarMatrix.pureState ψ`. -/
@[simp]
theorem sitePermCStar_pureState {ι : Type*} [DecidableEq ι] {α : ι → Type*} (i : ι)
    (ψ : (∀ j, α j) → ℂ) :
    sitePermCStar i (CStarMatrix.pureState ψ) =
      CStarMatrix.pureState (ψ ∘ (Matrix.piSplitRight i α).symm) := by
  ext p q; rw [sitePermCStar_apply, CStarMatrix.pureState_apply, CStarMatrix.pureState_apply]; rfl

private lemma sitePermCStar_smul {ι : Type*} [DecidableEq ι] {α : ι → Type*} (i : ι)
    (c : ℂ) (X : CStarMatrix (∀ j, α j) (∀ j, α j) ℂ) :
    sitePermCStar i (c • X) = c • sitePermCStar i X := by ext p q; simp [sitePermCStar_apply]

private lemma sitePermCStar_sum {ι κ : Type*} [DecidableEq ι] {α : ι → Type*} (i : ι)
    (s : Finset κ) (F : κ → CStarMatrix (∀ j, α j) (∀ j, α j) ℂ) :
    sitePermCStar i (∑ k ∈ s, F k) = ∑ k ∈ s, sitePermCStar i (F k) := by
  ext p q; simp [sitePermCStar_apply, CStarMatrix.sum_apply]

/-- `reducedRight (sitePermCStar i X)` recovers the `i`-th marginal `Matrix.marginal i`. -/
theorem reducedRight_sitePermCStar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] (i : ι)
    (X : CStarMatrix (∀ j, α j) (∀ j, α j) ℂ) :
    reducedRight (sitePermCStar i X) =
      CStarMatrix.ofMatrix (Matrix.marginal i (CStarMatrix.ofMatrix.symm X)) := by
  rw [reducedRight_def, CStarMatrix.partialTraceLeftCP_def, sitePermCStar_def,
    Equiv.symm_apply_apply, ← Matrix.marginal_def]

private lemma stdBasis_pi_eq_piKronecker {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ j, DecidableEq (α j)] (σ τ : ∀ j, α j) :
    CStarMatrix.stdBasis σ τ =
      CStarMatrix.ofMatrix (Matrix.piKronecker fun j ↦ Matrix.single (σ j) (τ j) (1 : ℂ)) := by
  classical
  rw [CStarMatrix.stdBasis_def]; congr 1; ext σ' τ'
  simp only [Matrix.single_apply, Matrix.piKronecker_apply]
  by_cases h : σ = σ' ∧ τ = τ'
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]
    obtain ⟨j, hj⟩ : ∃ j, ¬ (σ j = σ' j ∧ τ j = τ' j) :=
      not_forall.mp fun hall ↦ h ⟨funext fun j ↦ (hall j).1, funext fun j ↦ (hall j).2⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm

section MultipartiteBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]

/-- Multipartite tensor product of identity channels equals the global identity channel. -/
@[simp]
theorem multipartiteChannel_id :
    multipartiteChannel (fun j : ι ↦ QuantumChannel.id (α j)) = QuantumChannel.id (∀ j, α j) := by
  refine QuantumChannel.ext fun X ↦ ?_
  rw [CStarMatrix.matrix_eq_sum_stdBasis X]
  simp only [map_sum, map_smul, stdBasis_pi_eq_piKronecker, multipartiteChannel_piKronecker,
    QuantumChannel.id_apply, Equiv.symm_apply_apply]

/-- Composition of multipartite tensor product channels acts componentwise. -/
theorem multipartiteChannel_comp (Ψ Φ : ∀ j, QuantumChannel (α j) (α j)) :
    (multipartiteChannel Ψ).comp (multipartiteChannel Φ) =
      multipartiteChannel (fun j ↦ (Ψ j).comp (Φ j)) := by
  refine QuantumChannel.ext fun X ↦ ?_
  rw [CStarMatrix.matrix_eq_sum_stdBasis X]
  simp only [map_sum, map_smul, stdBasis_pi_eq_piKronecker, QuantumChannel.comp_apply,
    multipartiteChannel_piKronecker, Equiv.apply_symm_apply]

/-- Site-isolation bridge: `sitePermCStar i` intertwines `multipartiteChannel Φ` with
`(multipartiteChannel (fun j : {j // j ≠ i} ↦ Φ j.1)).kronecker (Φ i)`. -/
theorem sitePermCStar_multipartiteChannel (i : ι) (Φ : ∀ j, QuantumChannel (α j) (α j))
    (X : CStarMatrix (∀ j, α j) (∀ j, α j) ℂ) :
    sitePermCStar i (multipartiteChannel Φ X) =
      ((multipartiteChannel (fun j : {j : ι // j ≠ i} ↦ Φ j.1)).kronecker (Φ i))
        (sitePermCStar i X) := by
  rw [CStarMatrix.matrix_eq_sum_stdBasis X]
  simp only [map_sum, map_smul, sitePermCStar_sum, sitePermCStar_smul, stdBasis_pi_eq_piKronecker,
    multipartiteChannel_piKronecker, sitePermCStar_ofMatrix, Matrix.sitePerm_piKronecker,
    QuantumChannel.kronecker_ofMatrix_kronecker, Equiv.symm_apply_apply]

/-- Multipartite envariance at any site `i` is equivalent to bipartite envariance of the
isolated state `sitePermCStar i ρ` under `(⨂_{j ≠ i} Φ j, Φ i)`. -/
theorem isMultipartiteEnvariance_iff_isEnvariancePair_sitePermCStar (i : ι)
    (ρ : CStarMatrix (∀ j, α j) (∀ j, α j) ℂ) (Φ : ∀ j, QuantumChannel (α j) (α j)) :
    IsMultipartiteEnvariance ρ Φ ↔
      IsEnvariancePair (sitePermCStar i ρ)
        (multipartiteChannel (fun j : {j : ι // j ≠ i} ↦ Φ j.1)) (Φ i) := by
  rw [isMultipartiteEnvariance_iff, isEnvariancePair_iff, ← sitePermCStar_multipartiteChannel]
  exact (sitePermCStar_injective i).eq_iff.symm

/-- Taking the `j`-th marginal after `multipartiteChannel Φ` equals applying `Φ j` to the `j`-th
marginal. -/
theorem marginal_multipartiteChannel (j : ι) (Φ : ∀ k, QuantumChannel (α k) (α k))
    (X : CStarMatrix (∀ k, α k) (∀ k, α k) ℂ) :
    CStarMatrix.ofMatrix
        (Matrix.marginal j (CStarMatrix.ofMatrix.symm (multipartiteChannel Φ X))) =
      Φ j (CStarMatrix.ofMatrix (Matrix.marginal j (CStarMatrix.ofMatrix.symm X))) := by
  rw [← reducedRight_sitePermCStar, sitePermCStar_multipartiteChannel, reducedRight_kronecker,
    reducedRight_sitePermCStar]

/-- Under multipartite envariance (`eq:463`–`eq:464`), every single-site marginal `ρ_j` is a
fixed point of `Φ j`. -/
theorem marginal_fixed_of_isMultipartiteEnvariance (j : ι)
    {ρ : CStarMatrix (∀ k, α k) (∀ k, α k) ℂ} {Φ : ∀ k, QuantumChannel (α k) (α k)}
    (henv : IsMultipartiteEnvariance ρ Φ) :
    Φ j (CStarMatrix.ofMatrix (Matrix.marginal j (CStarMatrix.ofMatrix.symm ρ))) =
      CStarMatrix.ofMatrix (Matrix.marginal j (CStarMatrix.ofMatrix.symm ρ)) := by
  rw [← marginal_multipartiteChannel j Φ ρ, isMultipartiteEnvariance_iff.mp henv]

/-- Single-site channel `I_{-i} ⊗ Ψ` acting as `Ψ` on site `i` and identity on all other sites. -/
def singleSiteChannel (i : ι) (Ψ : QuantumChannel (α i) (α i)) :
    QuantumChannel (∀ j, α j) (∀ j, α j) :=
  multipartiteChannel (Function.update (fun j ↦ QuantumChannel.id (α j)) i Ψ)

/-- Definitional unfolding of `singleSiteChannel`. -/
theorem singleSiteChannel_def (i : ι) (Ψ : QuantumChannel (α i) (α i)) :
    singleSiteChannel i Ψ =
      multipartiteChannel (Function.update (fun j ↦ QuantumChannel.id (α j)) i Ψ) := by rfl

/-- Site-isolation evaluation of `singleSiteChannel i Ψ` as `intermediateRight`. -/
theorem sitePermCStar_singleSiteChannel (i : ι) (Ψ : QuantumChannel (α i) (α i))
    (X : CStarMatrix (∀ j, α j) (∀ j, α j) ℂ) :
    sitePermCStar i (singleSiteChannel i Ψ X) =
      intermediateRight (sitePermCStar i X) Ψ := by
  rw [singleSiteChannel_def, sitePermCStar_multipartiteChannel, intermediateRight_def,
    show (fun j : {j : ι // j ≠ i} ↦
        Function.update (fun k ↦ QuantumChannel.id (α k)) i Ψ j.1) =
      fun j : {j : ι // j ≠ i} ↦ QuantumChannel.id (α j.1) from
      funext fun j ↦ Function.update_of_ne j.2 _ _,
    multipartiteChannel_id, Function.update_self]

/-- Under `IsMultipartiteEnvariance ρ Φ`, the single-site intermediate state
`singleSiteChannel i (Φ i) ρ` has the exact same single-site marginals as `ρ` at every site. -/
theorem marginal_singleSiteChannel_eq_of_isMultipartiteEnvariance (i j : ι)
    {ρ : CStarMatrix (∀ k, α k) (∀ k, α k) ℂ} {Φ : ∀ k, QuantumChannel (α k) (α k)}
    (henv : IsMultipartiteEnvariance ρ Φ) :
    Matrix.marginal j (CStarMatrix.ofMatrix.symm (singleSiteChannel i (Φ i) ρ)) =
      Matrix.marginal j (CStarMatrix.ofMatrix.symm ρ) := by
  apply CStarMatrix.ofMatrix.injective
  rw [singleSiteChannel_def, marginal_multipartiteChannel]
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact marginal_fixed_of_isMultipartiteEnvariance j henv
  · rw [Function.update_of_ne hj, QuantumChannel.id_apply]

/-- Intermediate-state purity (`eq:473`): for any normalized multipartite pure state `|ψ⟩` and
envariance family `Φ`, the single-site intermediate state `σ_i = (Φ_i ⊗ I_{-i})(|ψ⟩⟨ψ|)` is pure,
idempotent, of purity `1`, and of zero von Neumann entropy. -/
theorem intermediate_pure_of_isMultipartiteEnvariance (i : ι)
    {ψ : (∀ j, α j) → ℂ} (hψ : IsUnitVec ψ) {Φ : ∀ j, QuantumChannel (α j) (α j)}
    (henv : IsMultipartiteEnvariance (CStarMatrix.pureState ψ) Φ) :
    let σ := singleSiteChannel i (Φ i) (CStarMatrix.pureState ψ)
    (∃ φ : (∀ j, α j) → ℂ, IsUnitVec φ ∧ σ = CStarMatrix.pureState φ) ∧
    σ * σ = σ ∧
    (CStarMatrix.ofMatrix.symm σ).purity = 1 ∧
    (CStarMatrix.ofMatrix.symm σ).vonNeumannEntropy = 0 := by
  intro σ
  have hψ' : IsUnitVec (ψ ∘ (Matrix.piSplitRight i α).symm) :=
    isUnitVec_iff.mpr ((Equiv.sum_comp (Matrix.piSplitRight i α).symm
      (fun τ ↦ ‖ψ τ‖ ^ 2)).trans (isUnitVec_iff.mp hψ))
  obtain ⟨φ', hφ', hω_eq⟩ := lemma1_intermediateRight_pure hψ' <| by
    simpa only [sitePermCStar_pureState] using
      (isMultipartiteEnvariance_iff_isEnvariancePair_sitePermCStar i _ Φ).mp henv
  let φ : (∀ j, α j) → ℂ := φ' ∘ Matrix.piSplitRight i α
  have hφ : IsUnitVec φ := isUnitVec_iff.mpr ((Equiv.sum_comp (Matrix.piSplitRight i α)
    (fun p ↦ ‖φ' p‖ ^ 2)).trans (isUnitVec_iff.mp hφ'))
  have hσ_eq : σ = CStarMatrix.pureState φ := sitePermCStar_injective i <| by
    rw [show σ = singleSiteChannel i (Φ i) (CStarMatrix.pureState ψ) from rfl,
      sitePermCStar_singleSiteChannel, sitePermCStar_pureState, hω_eq, sitePermCStar_pureState]
    congr 1; funext p; simp [φ]
  refine ⟨⟨φ, hφ, hσ_eq⟩, CStarMatrix.ofMatrix.symm.injective (by
      rw [hσ_eq, CStarMatrix.ofMatrix_symm_mul, ofMatrix_symm_pureState]
      exact Matrix.pureVecDensity_mul_self_of_norm_eq_one (isUnitVec_iff.mp hφ)), ?_, ?_⟩ <;>
    rw [hσ_eq, ofMatrix_symm_pureState]
  · exact Matrix.purity_pureVecDensity_of_norm_eq_one (isUnitVec_iff.mp hφ)
  · exact Matrix.vonNeumannEntropy_pureVecDensity (isUnitVec_iff.mp hφ)

/-- Multipartite quantum mutual information invariance (`eq:469`): for any normalized multipartite
pure state `|ψ⟩` and envariance family `Φ`, `multipartiteMutualInfo` is preserved under every
single-site intermediate map `singleSiteChannel i (Φ i)`. -/
theorem multipartiteMutualInfo_intermediate_eq (i : ι)
    {ψ : (∀ j, α j) → ℂ} (hψ : IsUnitVec ψ) {Φ : ∀ j, QuantumChannel (α j) (α j)}
    (henv : IsMultipartiteEnvariance (CStarMatrix.pureState ψ) Φ) :
    multipartiteMutualInfo
        (CStarMatrix.ofMatrix.symm (singleSiteChannel i (Φ i) (CStarMatrix.pureState ψ))) =
      multipartiteMutualInfo (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ψ)) := by
  rw [multipartiteMutualInfo_def, multipartiteMutualInfo_def,
    (intermediate_pure_of_isMultipartiteEnvariance i hψ henv).2.2.2,
    show (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ψ)).vonNeumannEntropy = 0 from
      (ofMatrix_symm_pureState ψ).symm ▸
        Matrix.vonNeumannEntropy_pureVecDensity (isUnitVec_iff.mp hψ),
    sub_zero, sub_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [marginal_singleSiteChannel_eq_of_isMultipartiteEnvariance i j henv]

end MultipartiteBridge

end SiteIsolationAndMarginals

/-! ### Section 3: Repaired Multipartite Corollary and Subspace-Unitary Action -/

section RepairedCorollary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]

/-- **Block upper-triangular Kraus characterization for multipartite envariance**: for a
normalized GHZ-like state `ghzLikeVec c V` on a nontrivial system (`Nontrivial ι`) and any
envariance family `Φ`, every finite Kraus representation `Γ` of every `Φ j` is block
upper-triangular with respect to `range (V j)`. -/
theorem isBlockUpperTriangularKraus_of_isMultipartiteEnvariance [Nontrivial ι] {d : ℕ}
    {c : Fin d → ℂ} (hc_nz : ∀ k : Fin d, c k ≠ 0) (hc_norm : ∑ k : Fin d, ‖c k‖ ^ 2 = 1)
    {V : ∀ j, Matrix (α j) (Fin d) ℂ} (hV : ∀ j, IsOrthonormalCols (V j))
    {Φ : ∀ j, QuantumChannel (α j) (α j)}
    (henv : IsMultipartiteEnvariance (CStarMatrix.pureState (ghzLikeVec c V)) Φ)
    (j : ι) {κ : Type*} [Fintype κ] (Γ : κ → Matrix (α j) (α j) ℂ)
    (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1) (hΦ : Φ j = schrodingerKrausQuantumChannel Γ hΓ) :
    IsBlockUpperTriangularKraus (V j) Γ :=
  isBlockUpperTriangularKraus_right_of_isEnvariancePair
    (isUnitVec_ghzLikeVec_piSplitRight j hV hc_norm)
    (isSchmidtDecomp_ghzLikeVec_piSplitRight j hV hc_nz)
    (by simpa only [sitePermCStar_pureState] using
      (isMultipartiteEnvariance_iff_isEnvariancePair_sitePermCStar j _ Φ).mp henv) Γ hΓ hΦ

/-- Every local envariance channel `Φ j` acts unitarily on `range (V j)`. -/
theorem actsUnitarilyOnSubspace_of_isMultipartiteEnvariance [Nontrivial ι] {d : ℕ}
    {c : Fin d → ℂ} (hc_nz : ∀ k : Fin d, c k ≠ 0) (hc_norm : ∑ k : Fin d, ‖c k‖ ^ 2 = 1)
    {V : ∀ j, Matrix (α j) (Fin d) ℂ} (hV : ∀ j, IsOrthonormalCols (V j))
    {Φ : ∀ j, QuantumChannel (α j) (α j)}
    (henv : IsMultipartiteEnvariance (CStarMatrix.pureState (ghzLikeVec c V)) Φ)
    (j : ι) :
    ActsUnitarilyOnSubspace (Φ j) (V j) :=
  (theorem1_repaired_subspace_unitary
    (isUnitVec_ghzLikeVec_piSplitRight j hV hc_norm)
    (isSchmidtDecomp_ghzLikeVec_piSplitRight j hV hc_nz)
    (by simpa only [sitePermCStar_pureState] using
      (isMultipartiteEnvariance_iff_isEnvariancePair_sitePermCStar j _ Φ).mp henv)).2.1

/-- **Sharp Repair of Corollary 1 (`\label{corollary}`)**: under multipartite envariance for the
GHZ-like state `ghzLikeVec c V` (`Nontrivial ι`), every local operation `Φ j`:
1. acts unitarily on `range (V j)`,
2. has block upper-triangular Kraus operators in every finite Kraus representation, and
3. when `d = Fintype.card (α j)` (full support), is a global unitary channel and a literal DFS
   operation whose Kraus operators are scalar multiples of a single global unitary. -/
theorem corollary_repaired_subspace_unitary [Nontrivial ι] {d : ℕ}
    {c : Fin d → ℂ} (hc_nz : ∀ k : Fin d, c k ≠ 0) (hc_norm : ∑ k : Fin d, ‖c k‖ ^ 2 = 1)
    {V : ∀ j, Matrix (α j) (Fin d) ℂ} (hV : ∀ j, IsOrthonormalCols (V j))
    {Φ : ∀ j, QuantumChannel (α j) (α j)}
    (henv : IsMultipartiteEnvariance (CStarMatrix.pureState (ghzLikeVec c V)) Φ) :
    (∀ j, ActsUnitarilyOnSubspace (Φ j) (V j)) ∧
    (∀ j (M : ℕ) (Γ : Fin M → Matrix (α j) (α j) ℂ) (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1),
      Φ j = schrodingerKrausQuantumChannel Γ hΓ → IsBlockUpperTriangularKraus (V j) Γ) ∧
    (∀ j, d = Fintype.card (α j) →
      (∃ U_j : Matrix.unitaryGroup (α j) ℂ, Φ j = unitaryQuantumChannel U_j) ∧
      IsLiteralDFSOperation (Φ j) (V j) ∧
      ∀ (M : ℕ) (Γ : Fin M → Matrix (α j) (α j) ℂ) (hΓ : ∑ μ, (Γ μ)ᴴ * Γ μ = 1),
        Φ j = schrodingerKrausQuantumChannel Γ hΓ →
        ∃ (U_j : Matrix.unitaryGroup (α j) ℂ) (w : Fin M → ℂ),
          (∑ μ, ‖w μ‖ ^ 2 = 1) ∧ ∀ μ, Γ μ = w μ • (U_j : Matrix (α j) (α j) ℂ)) := by
  refine ⟨actsUnitarilyOnSubspace_of_isMultipartiteEnvariance hc_nz hc_norm hV henv,
    fun j _ Γ hΓ hΦ ↦
      isBlockUpperTriangularKraus_of_isMultipartiteEnvariance hc_nz hc_norm hV henv j Γ hΓ hΦ,
    fun j hd ↦ ?_⟩
  obtain ⟨hUj, hlit⟩ := (fullRank_actsUnitarilyOnSubspace_iff_unitary (hV j) hd (Φ j)).mp
    (actsUnitarilyOnSubspace_of_isMultipartiteEnvariance hc_nz hc_norm hV henv j)
  refine ⟨hUj, hlit, fun M Γ hΓ hΦ ↦ ?_⟩
  obtain ⟨U_d, w, hw_sum, hblocks, _, _⟩ := (isBlockUpperTriangularKraus_def (V j) Γ).mp
    (isBlockUpperTriangularKraus_of_isMultipartiteEnvariance hc_nz hc_norm hV henv j Γ hΓ hΦ)
  have hVVh : V j * (V j)ᴴ = 1 := by
    simpa only [subspaceProj_def] using
      (compProj_eq_zero_of_isOrthonormalCols_of_card_eq (hV j) hd).1
  let Um : Matrix (α j) (α j) ℂ := V j * (U_d : Matrix (Fin d) (Fin d) ℂ) * (V j)ᴴ
  have hUm : Um ∈ Matrix.unitaryGroup (α j) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp only [Um, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V j)ᴴ (V j), isOrthonormalCols_iff.mp (hV j), Matrix.one_mul,
      ← Matrix.mul_assoc (U_d : Matrix (Fin d) (Fin d) ℂ), ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp U_d.2, Matrix.one_mul, hVVh]
  refine ⟨⟨Um, hUm⟩, w, hw_sum, fun μ ↦ ?_⟩
  have hmid : V j * ((V j)ᴴ * Γ μ * V j) * (V j)ᴴ = Γ μ := by
    simp only [← Matrix.mul_assoc, hVVh, Matrix.one_mul]
    rw [Matrix.mul_assoc, hVVh, Matrix.mul_one]
  rw [← hmid, (hblocks μ).2]; simp only [Um, Matrix.mul_smul, Matrix.smul_mul]

/-- Action of a multipartite channel `Φ` on `ghzLikeVec c V` when every `Φ j` acts on
`range (V j)` by conjugation with `U_d j`. -/
theorem multipartiteChannel_pureState_ghzLikeVec_of_actsUnitarily {d : ℕ}
    (c : Fin d → ℂ) (V : ∀ j, Matrix (α j) (Fin d) ℂ)
    (Φ : ∀ j, QuantumChannel (α j) (α j)) (U_d : ι → Matrix (Fin d) (Fin d) ℂ)
    (hact : ∀ j (A : Matrix (Fin d) (Fin d) ℂ),
      Φ j (CStarMatrix.ofMatrix (V j * A * (V j)ᴴ)) =
        CStarMatrix.ofMatrix (V j * (U_d j * A * (U_d j)ᴴ) * (V j)ᴴ)) :
    multipartiteChannel Φ (CStarMatrix.pureState (ghzLikeVec c V)) =
      CStarMatrix.pureState (ghzLikeVec c fun j ↦ V j * U_d j) := by
  rw [pureState_ghzLikeVec_eq_sum_piKronecker c V, map_sum]
  simp_rw [map_sum, map_smul, multipartiteChannel_piKronecker, hact, Equiv.symm_apply_apply]
  rw [pureState_ghzLikeVec_eq_sum_piKronecker c fun j ↦ V j * U_d j]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  congr 3; funext j; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

end RepairedCorollary

/-! ### Section 4: Counterexample to Literal Corollary 1 (`\label{corollary}`) -/

section CounterexampleCorollary

/-- Constant local basis matrix `j ↦ ceBasis` on `Fin 4 → Matrix (Fin 3) (Fin 2) ℂ`. -/
def ceMultiBasis : Fin 4 → Matrix (Fin 3) (Fin 2) ℂ := fun _ ↦ ceBasis

/-- Definitional unfolding of `ceMultiBasis`. -/
theorem ceMultiBasis_def : ceMultiBasis = fun _ : Fin 4 ↦ ceBasis := by rfl

/-- Evaluation of `ceMultiBasis`. -/
@[simp, grind =]
theorem ceMultiBasis_apply (j : Fin 4) : ceMultiBasis j = ceBasis := by rfl

/-- Equal Schmidt coefficients `![1/√2, 1/√2]` for the 4-party counterexample state. -/
def ceMultiCoeffs : Fin 2 → ℂ := ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]

/-- Definitional unfolding of `ceMultiCoeffs`. -/
theorem ceMultiCoeffs_def :
    ceMultiCoeffs = ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹] := by rfl

/-- Four-qutrit (`1` system + `3` environments) rank-2 GHZ-like state `(1/√2)(|0000⟩ + |1111⟩)`
on `Fin 4 → Fin 3`. -/
def ceMultiVec : (Fin 4 → Fin 3) → ℂ := ghzLikeVec ceMultiCoeffs ceMultiBasis

/-- Definitional unfolding of `ceMultiVec`. -/
theorem ceMultiVec_def : ceMultiVec = ghzLikeVec ceMultiCoeffs ceMultiBasis := by rfl

/-- Multipartite channel placing `ceChannel` on site `0` and `QuantumChannel.id (Fin 3)` on sites
`1, 2, 3`. -/
def ceMultiChannel : ∀ _ : Fin 4, QuantumChannel (Fin 3) (Fin 3) :=
  fun j ↦ if j = 0 then ceChannel else QuantumChannel.id (Fin 3)

/-- Definitional unfolding of `ceMultiChannel`. -/
theorem ceMultiChannel_def :
    ceMultiChannel = fun j : Fin 4 ↦ if j = 0 then ceChannel else QuantumChannel.id (Fin 3) :=
  by rfl

private lemma ceChannel_subspace_id (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ceChannel (CStarMatrix.ofMatrix (ceBasis * A * ceBasisᴴ)) =
      CStarMatrix.ofMatrix (ceBasis * ((1 : Matrix (Fin 2) (Fin 2) ℂ) * A *
        (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) * ceBasisᴴ) := by
  have hKV (μ : Fin 2) : ceKraus μ * ceBasis = (Real.sqrt 2 : ℂ)⁻¹ • ceBasis := by
    fin_cases μ <;> { ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }
  have hVK (μ : Fin 2) : ceBasisᴴ * (ceKraus μ)ᴴ = (Real.sqrt 2 : ℂ)⁻¹ • ceBasisᴴ := by
    rw [← Matrix.conjTranspose_mul, hKV μ, Matrix.conjTranspose_smul]
    simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [ceChannel_apply, Equiv.symm_apply_apply]; congr 1
  have hterm (μ : Fin 2) : ceKraus μ * (ceBasis * A * ceBasisᴴ) * (ceKraus μ)ᴴ =
      (2 : ℂ)⁻¹ • (ceBasis * A * ceBasisᴴ) := by
    rw [show ceKraus μ * (ceBasis * A * ceBasisᴴ) * (ceKraus μ)ᴴ =
          (ceKraus μ * ceBasis) * A * (ceBasisᴴ * (ceKraus μ)ᴴ) by simp only [Matrix.mul_assoc],
      hKV μ, hVK μ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  simp_rw [hterm, Fin.sum_univ_two, ← add_smul]; norm_num

/-- **Counterexample witness to literal Corollary 1 (`\label{corollary}`)**: on `ι = Fin 4`
(`1` system + `n = 3` environments), `α _ = Fin 3`, `d = 2`, the state `ceMultiVec` and channel
family `ceMultiChannel` satisfy `IsMultipartiteEnvariance`, yet `ceMultiChannel 0` is not a literal
DFS operation on `ceMultiBasis 0`. -/
theorem counterexample_literal_corollary_witness :
    IsUnitVec ceMultiVec ∧
    (∀ j : Fin 4, IsOrthonormalCols (ceMultiBasis j)) ∧
    (∀ k : Fin 2, ceMultiCoeffs k ≠ 0) ∧
    (∑ k : Fin 2, ‖ceMultiCoeffs k‖ ^ 2 = 1) ∧
    IsMultipartiteEnvariance (CStarMatrix.pureState ceMultiVec) ceMultiChannel ∧
    IsBlockUpperTriangularKraus (ceMultiBasis 0) ceKraus ∧
    ¬ IsLiteralDFSOperation (ceMultiChannel 0) (ceMultiBasis 0) := by
  obtain ⟨_, _, hsch, _, hbut, hnot⟩ := counterexample_literal_theorem1_witness
  have hV : ∀ j : Fin 4, IsOrthonormalCols (ceMultiBasis j) :=
    fun _ ↦ (isSchmidtDecomp_iff.mp hsch).1
  have hc_nz : ∀ k : Fin 2, ceMultiCoeffs k ≠ 0 := fun k ↦ by
    fin_cases k <;> simp [ceMultiCoeffs_def]
  have hc_norm : ∑ k : Fin 2, ‖ceMultiCoeffs k‖ ^ 2 = 1 := by
    simp only [ceMultiCoeffs_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, @Real.sq_sqrt 2 (by norm_num)]
    norm_num
  have hact : ∀ j : Fin 4, ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      ceMultiChannel j (CStarMatrix.ofMatrix (ceMultiBasis j * A * (ceMultiBasis j)ᴴ)) =
        CStarMatrix.ofMatrix (ceMultiBasis j * ((1 : Matrix (Fin 2) (Fin 2) ℂ) * A *
          (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) * (ceMultiBasis j)ᴴ) := fun j A ↦ by
    fin_cases j
    · simpa [ceMultiChannel_def, ceMultiBasis_apply] using ceChannel_subspace_id A
    all_goals simp [ceMultiChannel_def, ceMultiBasis_apply]
  exact ⟨isUnitVec_ghzLikeVec hV hc_norm, hV, hc_nz, hc_norm, by
    rw [isMultipartiteEnvariance_iff, ceMultiVec_def,
      multipartiteChannel_pureState_ghzLikeVec_of_actsUnitarily _ _ _ _ hact]
    simp only [Matrix.mul_one], hbut, by
    simpa [ceMultiChannel_def, ceMultiBasis_apply] using hnot⟩

/-- **Refutation of Literal Corollary 1 (`\label{corollary}`)**: under all standing hypotheses
(`4 ≤ Fintype.card ι`, i.e., `1` system + `n ≥ 3` environments, `2 ≤ d`,
`∀ j, d ≤ Fintype.card (α j)`, orthonormal `V j`, nonzero normalized Schmidt coefficients `c`, and
`IsMultipartiteEnvariance`), local envariance channels need not be literal direct-sum DFS
operations. -/
theorem counterexample_literal_corollary :
    ¬ (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (_ : 4 ≤ Fintype.card ι)
        (α : ι → Type) [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
        (d : ℕ) (_ : 2 ≤ d) (_ : ∀ j, d ≤ Fintype.card (α j))
        (c : Fin d → ℂ) (_ : ∀ k, c k ≠ 0) (_ : ∑ k : Fin d, ‖c k‖ ^ 2 = 1)
        (V : ∀ j, Matrix (α j) (Fin d) ℂ) (_ : ∀ j, IsOrthonormalCols (V j))
        (Φ : ∀ j, QuantumChannel (α j) (α j))
        (_ : IsMultipartiteEnvariance (CStarMatrix.pureState (ghzLikeVec c V)) Φ),
        ∀ j, IsLiteralDFSOperation (Φ j) (V j)) := by
  intro h
  obtain ⟨_, hV, hc_nz, hc_norm, henv, _, hnot⟩ := counterexample_literal_corollary_witness
  exact hnot (h (Fin 4) (by simp) (fun _ ↦ Fin 3) 2 (by norm_num) (fun _ ↦ by simp)
    ceMultiCoeffs hc_nz hc_norm ceMultiBasis hV ceMultiChannel henv 0)

end CounterexampleCorollary

/-! ### Section 5: Non-Uniqueness of Multipartite Unitary Envariance (Zurek 2005) -/

section NonUniqueness

/-- Single-qubit Pauli-Z matrix `diag(1, -1)`. -/
def pauliZMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

/-- Definitional unfolding of `pauliZMat`. -/
theorem pauliZMat_def : pauliZMat = Matrix.diagonal ![1, -1] := by rfl

/-- Entrywise evaluation of `pauliZMat`. -/
@[simp, grind =]
theorem pauliZMat_apply (i j : Fin 2) :
    pauliZMat i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauliZMat_def]

/-- Pauli-Z as a unitary matrix in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
def pauliZ : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨pauliZMat, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

/-- Underlying matrix of `pauliZ`. -/
@[simp]
theorem pauliZ_coe : (pauliZ : Matrix (Fin 2) (Fin 2) ℂ) = pauliZMat := by rfl

/-- Three-qubit GHZ state `(|000⟩ + |111⟩) / √2` on `Fin 3 → Fin 2`. -/
def ghz3Vec : (Fin 3 → Fin 2) → ℂ :=
  ghzLikeVec ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]
    (fun _ : Fin 3 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Definitional unfolding of `ghz3Vec`. -/
theorem ghz3Vec_def :
    ghz3Vec = ghzLikeVec ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]
      (fun _ : Fin 3 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

/-- Entrywise evaluation of `ghz3Vec`. -/
@[simp, grind =]
theorem ghz3Vec_apply (σ : Fin 3 → Fin 2) :
    ghz3Vec σ = if (∀ j, σ j = 0) ∨ (∀ j, σ j = 1) then (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  rw [ghz3Vec_def, ghzLikeVec_apply, Fin.sum_univ_two]
  have hp (k : Fin 2) : (∏ j : Fin 3, (1 : Matrix (Fin 2) (Fin 2) ℂ) (σ j) k) =
      if ∀ j, σ j = k then 1 else 0 := by
    split_ifs with h
    · exact Finset.prod_eq_one fun j _ ↦ by rw [h j, Matrix.one_apply_eq]
    · obtain ⟨j, hj⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hp 0, hp 1]
  by_cases h0 : ∀ j, σ j = 0
  · simp [h0]
  · by_cases h1 : ∀ j, σ j = 1 <;> simp [h0, h1]

/-- Action of a multipartite tensor product of local unitary channels on
`CStarMatrix.pureState ψ`. -/
theorem multipartiteChannel_unitary_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (U : ∀ j, Matrix.unitaryGroup (α j) ℂ) (ψ : (∀ j, α j) → ℂ) :
    multipartiteChannel (fun j ↦ unitaryQuantumChannel (U j)) (CStarMatrix.pureState ψ) =
      CStarMatrix.pureState
        ((Matrix.piKronecker fun j ↦ (U j : Matrix (α j) (α j) ℂ)) *ᵥ ψ) := by
  conv_lhs =>
    rw [CStarMatrix.matrix_eq_sum_stdBasis (CStarMatrix.pureState ψ)]
    simp only [CStarMatrix.pureState_apply]
  simp only [map_sum, map_smul, stdBasis_pi_eq_piKronecker, multipartiteChannel_piKronecker]
  ext σ' τ'
  simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    CStarMatrix.ofMatrix_apply, Matrix.piKronecker_apply, CStarMatrix.pureState_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul', star_prod]
  have hsingle (j : ι) (a b c d : α j) :
      CStarMatrix.ofMatrix.symm (unitaryQuantumChannel (U j)
        (CStarMatrix.ofMatrix (Matrix.single a b (1 : ℂ)))) c d =
        (U j : Matrix (α j) (α j) ℂ) c a * star ((U j : Matrix (α j) (α j) ℂ) d b) := by
    rw [unitaryQuantumChannel_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact mul_single_mul_conjTranspose_entry (U j : Matrix (α j) (α j) ℂ) a b c d
  simp_rw [hsingle, Finset.prod_mul_distrib]
  symm; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_; ring

private lemma piKronecker_diagonal_mulVec {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ j, Fintype (α j)] [DecidableEq ι] [∀ j, DecidableEq (α j)]
    (d : ∀ j, α j → ℂ) (ψ : (∀ j, α j) → ℂ) (σ : ∀ j, α j) :
    ((Matrix.piKronecker fun j ↦ Matrix.diagonal (d j)) *ᵥ ψ) σ =
      (∏ j : ι, d j (σ j)) * ψ σ := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.piKronecker_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single σ (fun _ _ hτ ↦ by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hτ
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj.symm]), zero_mul]) (by simp)]
  simp

/-- **Non-uniqueness of multipartite unitary envariance** (`L480`, Zurek 2005): on the 3-qubit
GHZ state `ghz3Vec`, for `U_S = pauliZ`, both environment pairs `(pauliZ, 1)` and `(1, pauliZ)`
yield state-vector and channel-level multipartite envariance while being distinct both as unitary
pairs and as local quantum channels. -/
theorem multipartite_unitary_envariance_nonunique :
    ∃ (U_S : Matrix.unitaryGroup (Fin 2) ℂ)
      (U_E1 U_E2 U_E1' U_E2' : Matrix.unitaryGroup (Fin 2) ℂ),
      U_S = pauliZ ∧
      (U_E1, U_E2) ≠ (U_E1', U_E2') ∧
      unitaryQuantumChannel U_E1 ≠ unitaryQuantumChannel U_E1' ∧
      unitaryQuantumChannel U_E2 ≠ unitaryQuantumChannel U_E2' ∧
      (Matrix.piKronecker fun j : Fin 3 ↦ (![U_S, U_E1, U_E2] j : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
        ghz3Vec = ghz3Vec ∧
      (Matrix.piKronecker fun j : Fin 3 ↦ (![U_S, U_E1', U_E2'] j : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
        ghz3Vec = ghz3Vec ∧
      IsMultipartiteEnvariance (CStarMatrix.pureState ghz3Vec)
        (fun j : Fin 3 ↦ unitaryQuantumChannel (![U_S, U_E1, U_E2] j)) ∧
      IsMultipartiteEnvariance (CStarMatrix.pureState ghz3Vec)
        (fun j : Fin 3 ↦ unitaryQuantumChannel (![U_S, U_E1', U_E2'] j)) := by
  have hZ_ne_one : unitaryQuantumChannel pauliZ ≠
      unitaryQuantumChannel (1 : Matrix.unitaryGroup (Fin 2) ℂ) := fun h ↦ by
    have h01 : (-1 : ℂ) = 1 := by
      simpa [unitaryQuantumChannel_apply, CStarMatrix.stdBasis_def, Matrix.mul_apply] using
        congrArg (fun Φ : QuantumChannel _ _ ↦ Φ (CStarMatrix.stdBasis 0 1) 0 1) h
    norm_num at h01
  let diagZ : Fin 2 → ℂ := ![1, -1]
  let diagI : Fin 2 → ℂ := ![1, 1]
  have hZ_diag : (pauliZ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal diagZ := rfl
  have h1_diag : (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal diagI := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagI]
  have hfix (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) (d₁ d₂ : Fin 2 → ℂ)
      (hU₁ : (U₁ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal d₁)
      (hU₂ : (U₂ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal d₂)
      (h0 : diagZ 0 * d₁ 0 * d₂ 0 = 1) (h1 : diagZ 1 * d₁ 1 * d₂ 1 = 1) :
      (Matrix.piKronecker fun j : Fin 3 ↦ (![pauliZ, U₁, U₂] j : Matrix _ _ ℂ)) *ᵥ
        ghz3Vec = ghz3Vec := by
    rw [show (fun j : Fin 3 ↦ (![pauliZ, U₁, U₂] j : Matrix _ _ ℂ)) =
        fun j ↦ Matrix.diagonal (![diagZ, d₁, d₂] j) from
      funext fun j ↦ by fin_cases j <;> simp [pauliZMat_def, diagZ, hU₁, hU₂]]
    ext σ; rw [piKronecker_diagonal_mulVec, ghz3Vec_apply]
    split_ifs with h
    · rcases h with hσ | hσ <;> simp [Fin.prod_univ_three, hσ 0, hσ 1, hσ 2, h0, h1]
    · simp
  have hvec1 := hfix pauliZ 1 diagZ diagI hZ_diag h1_diag
    (by norm_num [diagZ, diagI]) (by norm_num [diagZ, diagI])
  have hvec2 := hfix 1 pauliZ diagI diagZ h1_diag hZ_diag
    (by norm_num [diagZ, diagI]) (by norm_num [diagZ, diagI])
  refine ⟨pauliZ, pauliZ, 1, 1, pauliZ, rfl,
    fun h ↦ hZ_ne_one (congrArg (fun p ↦ unitaryQuantumChannel p.1) h),
    hZ_ne_one, hZ_ne_one.symm, hvec1, hvec2, ?_, ?_⟩
  · rw [isMultipartiteEnvariance_iff, multipartiteChannel_unitary_pureState, hvec1]
  · rw [isMultipartiteEnvariance_iff, multipartiteChannel_unitary_pureState, hvec2]

end NonUniqueness

end Papers.arxiv_2503_10400
